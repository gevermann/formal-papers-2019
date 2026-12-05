module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_08635.OperatorPosMaps

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Korovkin and Weighted Korovkin Convergence for `P_n^{[β_n]}`

Formalizes the weighted monomial norm convergence estimates and Gadzhiev-type weighted
approximation theorem on $C_{x^2}^*[0, \infty)$ (Theorem 5, Section 4.3), together with uniform
Korovkin convergence on every compact subinterval $[a, b] \subseteq [0, \infty)$ (Theorem 1,
Section 4) for the positive linear operators $P_n^{[\beta_n]}$ of Prashantkumar Patel, *Some
Approximation Properties of New Families of Positive Linear Operators* (`arXiv:1904.08635v1`,
*FILOMAT*), under standard Lean axioms.

## Main declarations
- `Papers.arxiv_1904_08635.norm_patelPosLinearMap_id_sub_le`,
  `Papers.arxiv_1904_08635.norm_patelPosLinearMap_sq_sub_le`: explicit quadratic-weight norm
  error bounds on the test monomials `t` and `t^2`.
- `Papers.arxiv_1904_08635.tendsto_patelPosLinearMap_one`,
  `Papers.arxiv_1904_08635.tendsto_patelPosLinearMap_id`,
  `Papers.arxiv_1904_08635.tendsto_patelPosLinearMap_sq`: weighted norm convergence on the three
  Korovkin test monomials (Eq. `(4.15)`).
- `Papers.arxiv_1904_08635.tendsto_patelPosLinearMap_quadWeighted`: Theorem 5 (weighted
  approximation in $C_{x^2}^*[0, \infty)$).
- `Papers.arxiv_1904_08635.tendsto_patelOpIci_uniformOn_Icc`,
  `Papers.arxiv_1904_08635.tendsto_patelPosLinearMapIcc`: Theorem 1 (uniform convergence on
  compact subintervals `[a, b] ⊆ [0, ∞)`).

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Theorem 1 (Section 4) and Theorem 5 (Section 4.3, Weighted approximation).

## Formalization notes
- Theorem 1 states `f ∈ C[0, ∞)` without growth control; see `SubexponentialConvergence.lean` and
  `README.md` (`## Formalization Notes`, Note 6) for the `f(t) = exp(exp(t))` divergence
  counterexample and the extension of Theorem 1 to polynomial, subexponential, and exponential
  growth (covering polynomials of arbitrary degree such as `t^3`).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1904_08635

/-! ### Weighted monomial norm convergence bounds (Section 4.3) -/

/-- Exact reproduction of the constant function `1` by `patelPosLinearMap`. -/
theorem patelPosLinearMap_one_eq {β : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    patelPosLinearMap hn hβ0 hβ1 ContinuousMap.QuadWeightedSpace.one =
      ContinuousMap.QuadWeightedSpace.one := by
  refine ContinuousMap.QuadWeightedSpace.ext_apply fun x ↦ ?_
  rw [patelPosLinearMap_apply, ContinuousMap.QuadWeightedSpace.one_apply,
    patelOpIci_eq_patelOpEval]
  exact patelOpEval_one n x.2 hβ0 hβ1

/-- Convergence of `P_n^{[β_n]}(1)` to `1` in `QuadWeightedSpace` (`v = 0` in Eq. `(4.15)`). -/
theorem tendsto_patelPosLinearMap_one {β : ℕ → ℝ}
    (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) :
    Tendsto
      (fun n ↦ patelPosLinearMap (Nat.succ_pos n) (hβ0 n) (hβ1 n)
        ContinuousMap.QuadWeightedSpace.one)
      atTop (𝓝 ContinuousMap.QuadWeightedSpace.one) := by
  simp_rw [patelPosLinearMap_one_eq]
  exact tendsto_const_nhds

private lemma patelOpIci_id_eq {β : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (x : Set.Ici (0 : ℝ)) :
    patelOpIci β n ContinuousMap.QuadWeightedSpace.id x =
      (x : ℝ) / (1 - β) + β / ((n : ℝ) * (1 - β) ^ 2) := by
  rw [patelOpIci_eq_patelOpEval]
  have heq : patelOpEval β n
      (fun t ↦ ContinuousMap.QuadWeightedSpace.id ⟨max t 0, le_max_right t 0⟩) (x : ℝ) =
      patelOpEval β n id (x : ℝ) := by
    rw [patelOpEval_def, patelOpEval_def]
    congr 1; ext k
    simp only [ContinuousMap.QuadWeightedSpace.id_apply, id_eq]
    rw [max_eq_left (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))]
  rw [heq]
  exact patelOpEval_id hn x.2 hβ0 hβ1

/-- Explicit quadratic-weight norm error bound on `t` from Section 4.3:
`‖P_n^{[β]}(t) - t‖_{x^2} ≤ β / (1 - β) + β / (n (1 - β)^2)`. -/
theorem norm_patelPosLinearMap_id_sub_le {β : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ‖patelPosLinearMap hn hβ0 hβ1 ContinuousMap.QuadWeightedSpace.id -
        ContinuousMap.QuadWeightedSpace.id‖ ≤
      β / (1 - β) + β / ((n : ℝ) * (1 - β) ^ 2) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC0 : 0 ≤ β / (1 - β) + β / ((n : ℝ) * (1 - β) ^ 2) := by positivity
  refine (ContinuousMap.QuadWeightedSpace.norm_le_iff hC0).mpr fun x ↦ ?_
  rw [ContinuousMap.QuadWeightedSpace.sub_apply, patelPosLinearMap_apply,
    patelOpIci_id_eq hn hβ0 hβ1 x, ContinuousMap.QuadWeightedSpace.id_apply]
  have hdiff :
      (x : ℝ) / (1 - β) + β / ((n : ℝ) * (1 - β) ^ 2) - (x : ℝ) =
        (x : ℝ) * (β / (1 - β)) + β / ((n : ℝ) * (1 - β) ^ 2) := by
    field_simp [h1β.ne']
    ring
  have hx0 : 0 ≤ (x : ℝ) := x.2
  have hx_le : (x : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - 1)]
  have hone_le : (1 : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg (x : ℝ)]
  rw [hdiff, abs_of_nonneg (by positivity)]
  calc
    (x : ℝ) * (β / (1 - β)) + β / ((n : ℝ) * (1 - β) ^ 2)
      ≤ (1 + (x : ℝ) ^ 2) * (β / (1 - β)) +
          (1 + (x : ℝ) ^ 2) * (β / ((n : ℝ) * (1 - β) ^ 2)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right hx_le (by positivity))
          ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hone_le (by positivity)))
    _ = (β / (1 - β) + β / ((n : ℝ) * (1 - β) ^ 2)) * (1 + (x : ℝ) ^ 2) := by ring

private lemma tendsto_inv_natCast_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

/-- Convergence of `P_n^{[β_n]}(t)` to `t` in `QuadWeightedSpace` (`v = 1` in Eq. `(4.15)`). -/
theorem tendsto_patelPosLinearMap_id {β : ℕ → ℝ}
    (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) (hβ : Tendsto β atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ patelPosLinearMap (Nat.succ_pos n) (hβ0 n) (hβ1 n)
        ContinuousMap.QuadWeightedSpace.id)
      atTop (𝓝 ContinuousMap.QuadWeightedSpace.id) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_patelPosLinearMap_id_sub_le (Nat.succ_pos n) (hβ0 n) (hβ1 n)) ?_
  have h1β : Tendsto (fun n : ℕ ↦ 1 - β n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hβ
  have ht1 : Tendsto (fun n : ℕ ↦ β n / (1 - β n)) atTop (𝓝 0) := by
    simpa [Pi.div_def, zero_div] using hβ.div h1β one_ne_zero
  have ht2_fac : Tendsto (fun n : ℕ ↦ β n / (1 - β n) ^ 2) atTop (𝓝 0) := by
    simpa [Pi.div_def, zero_div] using hβ.div (h1β.pow 2) (by norm_num)
  have ht2 :
      Tendsto (fun n : ℕ ↦ β n / (((n + 1 : ℕ) : ℝ) * (1 - β n) ^ 2)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ β n / (((n + 1 : ℕ) : ℝ) * (1 - β n) ^ 2)) =
        fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (β n / (1 - β n) ^ 2) := by
      ext n; push_cast; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    rw [heq]
    simpa using tendsto_inv_natCast_add_one.mul ht2_fac
  simpa using ht1.add ht2

private lemma patelOpIci_sq_eq {β : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (x : Set.Ici (0 : ℝ)) :
    patelOpIci β n ContinuousMap.QuadWeightedSpace.sq x =
      (x : ℝ) ^ 2 / (1 - β) ^ 2 + (x : ℝ) * (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4) := by
  rw [patelOpIci_eq_patelOpEval]
  have heq : patelOpEval β n
      (fun t ↦ ContinuousMap.QuadWeightedSpace.sq ⟨max t 0, le_max_right t 0⟩) (x : ℝ) =
      patelOpEval β n (fun t ↦ t ^ 2) (x : ℝ) := by
    rw [patelOpEval_def, patelOpEval_def]
    congr 1; ext k
    simp only [ContinuousMap.QuadWeightedSpace.sq_apply]
    rw [max_eq_left (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))]
  rw [heq]
  exact patelOpEval_sq hn x.2 hβ0 hβ1

/-- Explicit quadratic-weight norm error bound on `t^2` from Section 4.3:
`‖P_n^{[β]}(t^2) - t^2‖_{x^2} ≤ (2 - β) β / (1 - β)^2 + (1 + 2 β) / (n (1 - β)^3) +
β (1 + 2 β) / (n^2 (1 - β)^4)`. -/
theorem norm_patelPosLinearMap_sq_sub_le {β : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ‖patelPosLinearMap hn hβ0 hβ1 ContinuousMap.QuadWeightedSpace.sq -
        ContinuousMap.QuadWeightedSpace.sq‖ ≤
      (2 - β) * β / (1 - β) ^ 2 + (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h2β : 0 ≤ 2 - β := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC0 : 0 ≤ (2 - β) * β / (1 - β) ^ 2 + (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
      β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4) := by positivity
  refine (ContinuousMap.QuadWeightedSpace.norm_le_iff hC0).mpr fun x ↦ ?_
  rw [ContinuousMap.QuadWeightedSpace.sub_apply, patelPosLinearMap_apply,
    patelOpIci_sq_eq hn hβ0 hβ1 x, ContinuousMap.QuadWeightedSpace.sq_apply]
  have hdiff :
      (x : ℝ) ^ 2 / (1 - β) ^ 2 + (x : ℝ) * (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4) - (x : ℝ) ^ 2 =
      (x : ℝ) ^ 2 * ((2 - β) * β / (1 - β) ^ 2) +
        (x : ℝ) * ((1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3)) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4) := by
    field_simp [h1β.ne']
    ring
  have hx0 : 0 ≤ (x : ℝ) := x.2
  have hx2_le : (x : ℝ) ^ 2 ≤ 1 + (x : ℝ) ^ 2 := by linarith
  have hx_le : (x : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - 1)]
  have hone_le : (1 : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg (x : ℝ)]
  rw [hdiff, abs_of_nonneg (by positivity)]
  calc
    (x : ℝ) ^ 2 * ((2 - β) * β / (1 - β) ^ 2) +
        (x : ℝ) * ((1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3)) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4)
      ≤ (1 + (x : ℝ) ^ 2) * ((2 - β) * β / (1 - β) ^ 2) +
          (1 + (x : ℝ) ^ 2) * ((1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3)) +
          (1 + (x : ℝ) ^ 2) * (β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4)) :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_right hx2_le (by positivity))
            (mul_le_mul_of_nonneg_right hx_le (by positivity)))
          ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hone_le (by positivity)))
    _ = ((2 - β) * β / (1 - β) ^ 2 + (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
          β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4)) * (1 + (x : ℝ) ^ 2) := by ring

/-- Convergence of `P_n^{[β_n]}(t^2)` to `t^2` in `QuadWeightedSpace`
(`v = 2` in Eq. `(4.15)`). -/
theorem tendsto_patelPosLinearMap_sq {β : ℕ → ℝ}
    (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) (hβ : Tendsto β atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ patelPosLinearMap (Nat.succ_pos n) (hβ0 n) (hβ1 n)
        ContinuousMap.QuadWeightedSpace.sq)
      atTop (𝓝 ContinuousMap.QuadWeightedSpace.sq) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_patelPosLinearMap_sq_sub_le (Nat.succ_pos n) (hβ0 n) (hβ1 n)) ?_
  have h1β : Tendsto (fun n : ℕ ↦ 1 - β n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hβ
  have ht1 : Tendsto (fun n : ℕ ↦ (2 - β n) * β n / (1 - β n) ^ 2) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ (2 - β n) * β n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.sub hβ).mul hβ
    simpa [Pi.div_def, zero_div] using hnum.div (h1β.pow 2) (by norm_num)
  have ht2_fac : Tendsto (fun n : ℕ ↦ (1 + 2 * β n) / (1 - β n) ^ 3) atTop (𝓝 1) := by
    have hnum : Tendsto (fun n : ℕ ↦ 1 + 2 * β n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hβ.const_mul 2)
    simpa [Pi.div_def, div_one] using hnum.div (h1β.pow 3) (by norm_num)
  have ht2 :
      Tendsto (fun n : ℕ ↦ (1 + 2 * β n) / (((n + 1 : ℕ) : ℝ) * (1 - β n) ^ 3)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (1 + 2 * β n) / (((n + 1 : ℕ) : ℝ) * (1 - β n) ^ 3)) =
        fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ((1 + 2 * β n) / (1 - β n) ^ 3) := by
      ext n; push_cast; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    rw [heq]
    simpa using tendsto_inv_natCast_add_one.mul ht2_fac
  have ht3_fac : Tendsto (fun n : ℕ ↦ β n * (1 + 2 * β n) / (1 - β n) ^ 4) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ β n * (1 + 2 * β n)) atTop (𝓝 0) := by
      simpa using hβ.mul (tendsto_const_nhds.add (hβ.const_mul 2))
    simpa [Pi.div_def, zero_div] using hnum.div (h1β.pow 4) (by norm_num)
  have ht3 : Tendsto
      (fun n : ℕ ↦ β n * (1 + 2 * β n) / (((n + 1 : ℕ) : ℝ) ^ 2 * (1 - β n) ^ 4)) atTop (𝓝 0) := by
    have heq :
        (fun n : ℕ ↦ β n * (1 + 2 * β n) / (((n + 1 : ℕ) : ℝ) ^ 2 * (1 - β n) ^ 4)) =
          fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2 * (β n * (1 + 2 * β n) / (1 - β n) ^ 4) := by
      ext n; push_cast; rw [div_eq_mul_inv, mul_inv, inv_pow, div_eq_mul_inv]; ring
    rw [heq]
    simpa using (tendsto_inv_natCast_add_one.pow 2).mul ht3_fac
  simpa using (ht1.add ht2).add ht3

/-! ### Theorem 5: Weighted Korovkin approximation in `C_{x^2}^*[0, ∞)` (Section 4.3) -/

/-- **Theorem 5 (Section 4.3, Weighted approximation)**: if `0 ≤ β n < 1` and `β n → 0`, then
`P_n^{[β_n]} f → f` in `ContinuousMap.QuadWeightedSpace` (`C_{x^2}[0, ∞)`) for every
`f ∈ ContinuousMap.QuadWeightedSpace.starSubmodule` (`C_{x^2}^*[0, ∞)`). -/
theorem tendsto_patelPosLinearMap_quadWeighted {β : ℕ → ℝ}
    (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) (hβ : Tendsto β atTop (𝓝 0))
    {f : ContinuousMap.QuadWeightedSpace}
    (hf : f ∈ ContinuousMap.QuadWeightedSpace.starSubmodule) :
    Tendsto (fun n ↦ patelPosLinearMap (Nat.succ_pos n) (hβ0 n) (hβ1 n) f) atTop (𝓝 f) :=
  PositiveLinearMap.tendsto_quadWeighted_of_mem_starSubmodule
    (fun n ↦ patelPosLinearMap (Nat.succ_pos n) (hβ0 n) (hβ1 n))
    (tendsto_patelPosLinearMap_one hβ0 hβ1)
    (tendsto_patelPosLinearMap_id hβ0 hβ1 hβ)
    (tendsto_patelPosLinearMap_sq hβ0 hβ1 hβ)
    hf

/-! ### Theorem 1: Uniform convergence on compact intervals `[a, b]` -/

/-- **Theorem 1**: if `0 ≤ β n < 1` and `β n → 0`, then `P_n^{[β_n]} f` converges
uniformly to `f` on every compact subinterval `[a, b] ⊆ [0, ∞)` for every
`f : ContinuousMap.QuadWeightedSpace`. -/
theorem tendsto_patelOpIci_uniformOn_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) (hβ : Tendsto β atTop (𝓝 0))
    (f : ContinuousMap.QuadWeightedSpace) :
    TendstoUniformlyOn (fun n x ↦ patelOpIci (β n) (n + 1) f x) (fun x ↦ f x) atTop
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b} :=
  PositiveLinearMap.tendsto_uniformOn_Icc_of_tendsto_quadWeighted
    (fun n ↦ patelPosLinearMap (Nat.succ_pos n) (hβ0 n) (hβ1 n))
    ha hab
    (tendsto_patelPosLinearMap_one hβ0 hβ1)
    (tendsto_patelPosLinearMap_id hβ0 hβ1 hβ)
    (tendsto_patelPosLinearMap_sq hβ0 hβ1 hβ)
    f

/-- **Theorem 1 (continuous quadratically bounded form)**: uniform convergence of
`P_n^{[β_n]} f` to `f` on `[a, b] ⊆ [0, ∞)` for any quadratically bounded continuous function
`f : C(Set.Ici (0 : ℝ), ℝ)`. -/
theorem tendsto_patelOpIci_uniformOn_Icc_of_isQuadBounded {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) (hβ : Tendsto β atTop (𝓝 0))
    (f : C(Set.Ici (0 : ℝ), ℝ)) (hf : ContinuousMap.IsQuadBounded f) :
    TendstoUniformlyOn (fun n x ↦ patelOpIci (β n) (n + 1) f x) (fun x ↦ f x) atTop
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b} :=
  tendsto_patelOpIci_uniformOn_Icc ha hab hβ0 hβ1 hβ ⟨f, hf⟩

/-- **Theorem 1 (`C(Set.Icc a b, ℝ)` norm form)**: for `0 ≤ a ≤ b` and `β n → 0`,
`patelPosLinearMapIcc` converges in `C(Set.Icc a b, ℝ)` to every `g : C(Set.Icc a b, ℝ)`. -/
theorem tendsto_patelPosLinearMapIcc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) (hβ : Tendsto β atTop (𝓝 0))
    (g : C(Set.Icc a b, ℝ)) :
    Tendsto (fun n ↦ patelPosLinearMapIcc ha hab (Nat.succ_pos n) (hβ0 n) (hβ1 n) g)
      atTop (𝓝 g) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendsto_patelOpIci_uniformOn_Icc ha hab hβ0 hβ1 hβ (extendIccToQuadWeighted hab g))
  intro ε hε
  filter_upwards [hunif ε hε] with n hn x
  have hpt := hn ⟨(x : ℝ), le_trans ha x.2.1⟩ x.2
  have hleft : extendIccToQuadWeighted hab g ⟨(x : ℝ), le_trans ha x.2.1⟩ = g x := by
    rw [extendIccToQuadWeighted_apply, clampToIcc_of_mem ha hab x]
  have hright :
      patelOpIci (β n) (n + 1) (extendIccToQuadWeighted hab g) ⟨(x : ℝ), le_trans ha x.2.1⟩ =
        patelPosLinearMapIcc ha hab (Nat.succ_pos n) (hβ0 n) (hβ1 n) g x :=
    (patelPosLinearMapIcc_apply ha hab (Nat.succ_pos n) (hβ0 n) (hβ1 n) g x).symm
  rwa [hleft, hright] at hpt

end Papers.arxiv_1904_08635
