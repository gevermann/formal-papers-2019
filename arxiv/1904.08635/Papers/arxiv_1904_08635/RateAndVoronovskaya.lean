module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.Analysis.Approximation.WeightedKorovkin
public import Papers.arxiv_1904_08635.MomentBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rate of Convergence on Compact Intervals and Voronovskaya Asymptotic Formula

Formalizes Theorem 4 (Section 4.2, quantitative rate of convergence on `[0, a]` in terms of the
modulus of continuity on `[0, a + 1]`) and Theorem 6 (Section 4.4, Voronovskaya second-order
asymptotic formula) from Prashantkumar Patel, *Some Approximation Properties of New Families of
Positive Linear Operators* (`arXiv:1904.08635v1`, *FILOMAT*).

## Main declarations
- `Papers.arxiv_1904_08635.patelOpEval_mul_sq_le`,
  `Papers.arxiv_1904_08635.patelOpEval_abs_sub_le_sqrt_central_two` (Cauchy–Schwarz bounds).
- `Papers.arxiv_1904_08635.abs_sub_le_of_gt_add_one`,
  `Papers.arxiv_1904_08635.abs_sub_le_of_le_add_one`,
  `Papers.arxiv_1904_08635.abs_patelOpIci_sub_le_rate`,
  `Papers.arxiv_1904_08635.abs_patelOpIci_sub_le_rate_of_one_le`,
  `Papers.arxiv_1904_08635.sSup_patelOpIci_sub_le_rate`,
  `Papers.arxiv_1904_08635.theorem4_small_norm_counterexample` (Theorem 4).
- `Papers.arxiv_1904_08635.tendsto_peano_remainder_of_hasDerivAt`,
  `Papers.arxiv_1904_08635.tendsto_patelOpEval_voronovskaya_of_tendsto_mul`,
  `Papers.arxiv_1904_08635.tendsto_patelOpEval_voronovskaya`,
  `Papers.arxiv_1904_08635.voronovskaya_beta_tendsto_zero_counterexample` (Theorem 6).

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Section 4.2 (Theorem 4, Eqs. `(4.10)`–`(4.14)`) and Section 4.4 (Theorem 6,
  Eqs. `(4.16)`–`(4.18)`).

## Formalization notes
- In Theorem 4 (Section 4.2), passing from `φ²(x) + 1/n ≤ 1 + a + a²` to
  `K = 6 M_f (1 + a²)(1 + a + a²)` inside `√(...)` requires `1 ≤ 6 M_f (1 + a²)`; we prove the
  unconditional rate bound with `max (1 + a + a²) K` inside `√(...)`, deduce the literal formula
  when `1 ≤ 6 ‖f‖ (1 + a²)`, and provide `theorem4_small_norm_counterexample`.
- In Theorem 6 (Section 4.4), assuming only `0 ≤ β_n < 1` and `lim_n β_n = 0` omits
  `lim_n n β_n = 0` needed for `n P_n^{[β_n]}(t - x, x) → 0` at `x > 0`, and `f, f', f'' ∈
  C[0, ∞)` omits growth control (with the proof asserting `r^2(·, x) ∈ C_{x^2}^*`); see
  `voronovskaya_beta_tendsto_zero_counterexample` here, `SubexponentialConvergence.lean`, and
  `README.md` (`## Formalization Notes`, Notes 4 and 6).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1904_08635

attribute [local irreducible] patelOpEval patelWeight

/-! ### Cauchy–Schwarz inequalities for `patelOpEval` -/

/-- Pointwise Cauchy–Schwarz inequality `(P_n^{[β]}(u * v, x))² ≤ P_n^{[β]}(u², x) P_n^{[β]}(v², x)`
for `0 ≤ x` and `0 ≤ β < 1`. -/
theorem patelOpEval_mul_sq_le {β x : ℝ} (n : ℕ) (hx : 0 ≤ x) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {u v : ℝ → ℝ}
    (hu : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * u ((k : ℝ) / (n : ℝ)) ^ 2)
    (hv : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * v ((k : ℝ) / (n : ℝ)) ^ 2) :
    (patelOpEval β n (fun t ↦ u t * v t) x) ^ 2 ≤
      patelOpEval β n (fun t ↦ u t ^ 2) x * patelOpEval β n (fun t ↦ v t ^ 2) x := by
  have hα : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have huv : Summable fun k : ℕ ↦
      patelWeight β ((n : ℝ) * x) k * (u ((k : ℝ) / (n : ℝ)) * v ((k : ℝ) / (n : ℝ))) := by
    have hdom : Summable fun k : ℕ ↦
        (1 / 2 : ℝ) * (patelWeight β ((n : ℝ) * x) k * u ((k : ℝ) / (n : ℝ)) ^ 2 +
          patelWeight β ((n : ℝ) * x) k * v ((k : ℝ) / (n : ℝ)) ^ 2) :=
      (hu.add hv).mul_left (1 / 2 : ℝ)
    refine Summable.of_norm_bounded hdom fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (patelWeight_nonneg hβ0 hβ1.le hα k)]
    have hab : |u ((k : ℝ) / (n : ℝ)) * v ((k : ℝ) / (n : ℝ))| ≤
        (1 / 2 : ℝ) * (u ((k : ℝ) / (n : ℝ)) ^ 2 + v ((k : ℝ) / (n : ℝ)) ^ 2) := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|u ((k : ℝ) / (n : ℝ))| - |v ((k : ℝ) / (n : ℝ))|),
        sq_abs (u ((k : ℝ) / (n : ℝ))), sq_abs (v ((k : ℝ) / (n : ℝ)))]
    calc
      patelWeight β ((n : ℝ) * x) k * |u ((k : ℝ) / (n : ℝ)) * v ((k : ℝ) / (n : ℝ))|
        ≤ patelWeight β ((n : ℝ) * x) k *
            ((1 / 2 : ℝ) * (u ((k : ℝ) / (n : ℝ)) ^ 2 + v ((k : ℝ) / (n : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hab (patelWeight_nonneg hβ0 hβ1.le hα k)
      _ = (1 / 2 : ℝ) * (patelWeight β ((n : ℝ) * x) k * u ((k : ℝ) / (n : ℝ)) ^ 2 +
            patelWeight β ((n : ℝ) * x) k * v ((k : ℝ) / (n : ℝ)) ^ 2) := by ring
  have hquad : ∀ α : ℝ,
      0 ≤ patelOpEval β n (fun t ↦ v t ^ 2) x * (α * α) +
        (2 * patelOpEval β n (fun t ↦ u t * v t) x) * α +
        patelOpEval β n (fun t ↦ u t ^ 2) x := fun α ↦ by
    have hnn : 0 ≤ patelOpEval β n (fun t ↦ (u t + α * v t) ^ 2) x :=
      patelOpEval_nonneg hx hβ0 hβ1.le fun t _ ↦ sq_nonneg _
    have hexp : patelOpEval β n (fun t ↦ (u t + α * v t) ^ 2) x =
        patelOpEval β n (fun t ↦ u t ^ 2) x +
          (2 * α) * patelOpEval β n (fun t ↦ u t * v t) x +
          α ^ 2 * patelOpEval β n (fun t ↦ v t ^ 2) x := by
      have s1 := huv.mul_left (2 * α)
      have s2 := hv.mul_left (α ^ 2)
      rw [patelOpEval_def, patelOpEval_def, patelOpEval_def, patelOpEval_def,
        ← Summable.tsum_mul_left (2 * α) huv, ← Summable.tsum_mul_left (α ^ 2) hv,
        ← Summable.tsum_add hu s1, ← Summable.tsum_add (hu.add s1) s2]
      congr 1; ext k; ring
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  nlinarith

private lemma sub_sq_le_two_mul_max_one_sq (x t : ℝ) :
    (t - x) ^ 2 ≤ 2 * max 1 (x ^ 2) * (1 + t ^ 2) := by
  have h1 : (t - x) ^ 2 ≤ 2 * t ^ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (t + x)]
  have h2 : (1 : ℝ) ≤ max 1 (x ^ 2) := le_max_left 1 (x ^ 2)
  have h3 : x ^ 2 ≤ max 1 (x ^ 2) := le_max_right 1 (x ^ 2)
  calc
    (t - x) ^ 2 ≤ 2 * t ^ 2 + 2 * x ^ 2 := h1
    _ ≤ 2 * max 1 (x ^ 2) * t ^ 2 + 2 * max 1 (x ^ 2) * 1 := by nlinarith [sq_nonneg t]
    _ = 2 * max 1 (x ^ 2) * (1 + t ^ 2) := by ring

private lemma summable_patelOpEval_smul {β x c : ℝ} {n : ℕ} (g : ℝ → ℝ)
    (hg : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * g ((k : ℝ) / (n : ℝ))) :
    Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * (c * g ((k : ℝ) / (n : ℝ))) :=
  (hg.mul_left c).congr fun _ ↦ mul_left_comm _ _ _

private lemma summable_patelOpEval_sub_sq {β x : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * (((k : ℝ) / (n : ℝ)) - x) ^ 2 :=
  summable_patelOpEval_of_quadBounded hx hβ0 hβ1
    (f := fun t ↦ (t - x) ^ 2) (M := 2 * max 1 (x ^ 2)) fun t _ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sub_sq_le_two_mul_max_one_sq x t

/-- First absolute central moment bound `P_n^{[β]}(|t - x|, x) ≤ √(P_n^{[β]}((t - x)², x))`. -/
theorem patelOpEval_abs_sub_le_sqrt_central_two {β x : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    patelOpEval β n (fun t ↦ |t - x|) x ≤
      Real.sqrt (patelOpEval β n (fun t ↦ (t - x) ^ 2) x) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hu : Summable fun k : ℕ ↦
      patelWeight β ((n : ℝ) * x) k * |((k : ℝ) / (n : ℝ)) - x| ^ 2 :=
    (summable_patelOpEval_sub_sq n hx hβ0 hβ1).congr fun k ↦ by rw [sq_abs]
  have hv : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * (1 : ℝ) ^ 2 :=
    (summable_patelWeight ((n : ℝ) * x) hβ0 hβ1).congr fun k ↦ by rw [one_pow, mul_one]
  have hcs := patelOpEval_mul_sq_le (u := fun t ↦ |t - x|) (v := fun _ ↦ 1) n hx hβ0 hβ1 hu hv
  have h1 : patelOpEval β n (fun _ ↦ (1 : ℝ) ^ 2) x = 1 := by
    rw [patelOpEval_def]
    have hsum : (∑' k : ℕ, patelWeight β ((n : ℝ) * x) k * (1 : ℝ) ^ 2) =
        ∑' k : ℕ, patelWeight β ((n : ℝ) * x) k := by
      congr 1; funext k; ring
    rw [hsum]
    exact tsum_patelWeight_eq_one (mul_nonneg (Nat.cast_nonneg n) hx) hβ0 hβ1
  have hsq : patelOpEval β n (fun t ↦ |t - x| ^ 2) x =
      patelOpEval β n (fun t ↦ (t - x) ^ 2) x := by
    rw [patelOpEval_def, patelOpEval_def]
    congr 1; funext k; rw [sq_abs]
  have hLHS : patelOpEval β n (fun t ↦ |t - x| * 1) x =
      patelOpEval β n (fun t ↦ |t - x|) x := by
    rw [patelOpEval_def, patelOpEval_def]
    congr 1; funext k; rw [mul_one]
  rw [hLHS, h1, hsq, mul_one] at hcs
  exact hcs

/-! ### Section 4.2: Quantitative rate of convergence on `[0, a]` (Theorem 4) -/

/-- Estimate Eq. `(4.10)` for `x ∈ [0, a]` and `t > a + 1`. -/
theorem abs_sub_le_of_gt_add_one (f : ContinuousMap.QuadWeightedSpace) {a : ℝ} (ha : 0 < a)
    {x t : Set.Ici (0 : ℝ)} (hx : (x : ℝ) ∈ Set.Icc 0 a) (ht : a + 1 < (t : ℝ)) :
    |f t - f x| ≤ 6 * ‖f‖ * (1 + a ^ 2) * ((t : ℝ) - x) ^ 2 := by
  have hx0 : 0 ≤ (x : ℝ) := hx.1
  have hxa : (x : ℝ) ≤ a := hx.2
  have hdiff : 1 < (t : ℝ) - (x : ℝ) := by linarith
  have hsq1 : 1 ≤ ((t : ℝ) - (x : ℝ)) ^ 2 := by nlinarith
  have hx2_le : (x : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hx0 hxa 2
  have ht2_le : (t : ℝ) ^ 2 ≤ 2 * (x : ℝ) ^ 2 + 2 * ((t : ℝ) - (x : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg ((t : ℝ) - 2 * (x : ℝ))]
  have hft : |f t| ≤ ‖f‖ * (1 + (t : ℝ) ^ 2) := f.abs_apply_le_norm_mul t
  have hfx : |f x| ≤ ‖f‖ * (1 + (x : ℝ) ^ 2) := f.abs_apply_le_norm_mul x
  have hpoly : 2 + (x : ℝ) ^ 2 + (t : ℝ) ^ 2 ≤ 6 * (1 + a ^ 2) * ((t : ℝ) - (x : ℝ)) ^ 2 := by
    have h1 :
        2 + (x : ℝ) ^ 2 + (t : ℝ) ^ 2 ≤ 2 + 3 * (x : ℝ) ^ 2 + 2 * ((t : ℝ) - (x : ℝ)) ^ 2 := by
      linarith
    have h2 : 2 ≤ 2 * ((t : ℝ) - (x : ℝ)) ^ 2 := by linarith
    have h3 : 3 * (x : ℝ) ^ 2 ≤ 3 * a ^ 2 * ((t : ℝ) - (x : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg a]
    have h4 : 0 ≤ (2 + 3 * a ^ 2) * ((t : ℝ) - (x : ℝ)) ^ 2 := by positivity
    linarith
  calc
    |f t - f x| ≤ |f t| + |f x| := abs_sub _ _
    _ ≤ ‖f‖ * (1 + (t : ℝ) ^ 2) + ‖f‖ * (1 + (x : ℝ) ^ 2) := add_le_add hft hfx
    _ = ‖f‖ * (2 + (x : ℝ) ^ 2 + (t : ℝ) ^ 2) := by ring
    _ ≤ ‖f‖ * (6 * (1 + a ^ 2) * ((t : ℝ) - (x : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hpoly (norm_nonneg f)
    _ = 6 * ‖f‖ * (1 + a ^ 2) * ((t : ℝ) - (x : ℝ)) ^ 2 := by ring

/-- Modulus-of-continuity estimate Eq. `(4.11)` for `x ∈ [0, a]` and `t ≤ a + 1`. -/
theorem abs_sub_le_of_le_add_one (f : ContinuousMap.QuadWeightedSpace) {a δ : ℝ}
    (hδ : 0 < δ) {x t : Set.Ici (0 : ℝ)} (hx : (x : ℝ) ∈ Set.Icc 0 a) (ht : (t : ℝ) ≤ a + 1) :
    |f t - f x| ≤ (1 + |(t : ℝ) - x| / δ) *
      Metric.modulusOfContinuityOn f {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)} δ := by
  let g : ℝ → ℝ := fun r ↦ f ⟨max r 0, le_max_right r 0⟩
  have hg_cont : Continuous g :=
    f.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)
  have hg_bdd : Bornology.IsBounded (g '' Set.Icc 0 (a + 1)) :=
    (isCompact_Icc.image hg_cont).isBounded
  have ht_mem : (t : ℝ) ∈ Set.Icc 0 (a + 1) := ⟨t.2, ht⟩
  have hx_mem : (x : ℝ) ∈ Set.Icc 0 (a + 1) := ⟨hx.1, by linarith [hx.2]⟩
  have hb := Metric.norm_sub_le_one_add_div_mul_modulusOfContinuityOn
    (convex_Icc 0 (a + 1)) hg_bdd ht_mem hx_mem hδ
  have hgt : g (t : ℝ) = f t := by
    dsimp [g]; congr 1; exact Subtype.ext (max_eq_left t.2)
  have hgx : g (x : ℝ) = f x := by
    dsimp [g]; congr 1; exact Subtype.ext (max_eq_left x.2)
  have hmod : Metric.modulusOfContinuityOn g (Set.Icc 0 (a + 1)) δ =
      Metric.modulusOfContinuityOn f {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)} δ := by
    rw [Metric.modulusOfContinuityOn_def, Metric.modulusOfContinuityOn_def]
    congr 1; ext r
    simp only [mem_image, mem_ofPred_eq, Prod.exists, Subtype.exists, Subtype.dist_eq]
    refine ⟨fun ⟨u, v, ⟨hu, hv, huv⟩, hr⟩ ↦
      ⟨u, hu.1, v, hv.1, ⟨hu, hv, huv⟩, ?_⟩,
      fun ⟨u, hu0, v, hv0, ⟨hu, hv, huv⟩, hr⟩ ↦ ⟨u, v, ⟨hu, hv, huv⟩, ?_⟩⟩
    · have hgu : g u = f ⟨u, hu.1⟩ := by dsimp [g]; congr 1; exact Subtype.ext (max_eq_left hu.1)
      have hgv : g v = f ⟨v, hv.1⟩ := by dsimp [g]; congr 1; exact Subtype.ext (max_eq_left hv.1)
      simpa [hgu, hgv] using hr
    · have hgu : g u = f ⟨u, hu0⟩ := by dsimp [g]; congr 1; exact Subtype.ext (max_eq_left hu0)
      have hgv : g v = f ⟨v, hv0⟩ := by dsimp [g]; congr 1; exact Subtype.ext (max_eq_left hv0)
      simpa [hgu, hgv] using hr
  simpa [hgt, hgx, hmod, Real.norm_eq_abs] using hb

private lemma abs_sub_le_quad_add_modulus (f : ContinuousMap.QuadWeightedSpace) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) {x : Set.Ici (0 : ℝ)} (hx : (x : ℝ) ∈ Set.Icc 0 a)
    (t : Set.Ici (0 : ℝ)) :
    |f t - f x| ≤ 6 * ‖f‖ * (1 + a ^ 2) * ((t : ℝ) - x) ^ 2 + (1 + |(t : ℝ) - x| / δ) *
      Metric.modulusOfContinuityOn f {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)} δ := by
  by_cases ht : a + 1 < (t : ℝ)
  · have h1 := abs_sub_le_of_gt_add_one f ha hx ht
    have h2 : 0 ≤ (1 + |(t : ℝ) - x| / δ) *
        Metric.modulusOfContinuityOn f {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)} δ :=
      mul_nonneg (by positivity) (Metric.modulusOfContinuityOn_nonneg _ _ _)
    linarith
  · push Not at ht
    have h1 := abs_sub_le_of_le_add_one f hδ hx ht
    have h2 : 0 ≤ 6 * ‖f‖ * (1 + a ^ 2) * ((t : ℝ) - x) ^ 2 := by positivity
    linarith

private lemma abs_patelOpIci_sub_le_of_pos (f : ContinuousMap.QuadWeightedSpace) {a β δ : ℝ}
    {n : ℕ} (ha : 0 < a) (hδ : 0 < δ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) {x : Set.Ici (0 : ℝ)}
    (hx : (x : ℝ) ∈ Set.Icc 0 a) :
    |patelOpIci β n f x - f x| ≤
      6 * ‖f‖ * (1 + a ^ 2) * patelOpEval β n (fun t ↦ (t - x) ^ 2) x +
        Metric.modulusOfContinuityOn f {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)} δ *
          (1 + (1 / δ) * Real.sqrt (patelOpEval β n (fun t ↦ (t - x) ^ 2) x)) := by
  let ω : ℝ :=
    Metric.modulusOfContinuityOn f {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)} δ
  have hω0 : 0 ≤ ω := Metric.modulusOfContinuityOn_nonneg _ _ _
  let g : ℝ → ℝ := fun t ↦ f ⟨max t 0, le_max_right t 0⟩ - f x
  have hrew : patelOpIci β n f x - f x = patelOpEval β n g (x : ℝ) := by
    have h1 : patelOpEval β n (fun _ ↦ f x) (x : ℝ) = f x := by
      rw [show (fun _ : ℝ ↦ f x) = fun _ : ℝ ↦ f x * 1 by ext; ring,
        patelOpEval_smul, patelOpEval_one n x.2 hβ0 hβ1, mul_one]
    have hs_f : Summable fun k : ℕ ↦
        patelWeight β ((n : ℝ) * (x : ℝ)) k * f ⟨max ((k : ℝ) / (n : ℝ)) 0, le_max_right _ 0⟩ :=
      summable_patelOpEval_of_quadBounded x.2 hβ0 hβ1
        (f := fun t ↦ f ⟨max t 0, le_max_right t 0⟩) (M := ‖f‖) fun t ht ↦ by
          simpa [max_eq_left ht] using f.abs_apply_le_norm_mul ⟨t, ht⟩
    have hs_c : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k * f x :=
      (summable_patelWeight ((n : ℝ) * (x : ℝ)) hβ0 hβ1).mul_right (f x)
    have hsub_op := patelOpEval_sub (f := fun t ↦ f ⟨max t 0, le_max_right t 0⟩)
      (g := fun _ ↦ f x) hs_f hs_c
    rw [patelOpIci_eq_patelOpEval, ← h1, ← hsub_op]
  have hs_abs_g : Summable fun k : ℕ ↦
      patelWeight β ((n : ℝ) * (x : ℝ)) k * |g ((k : ℝ) / (n : ℝ))| :=
    summable_patelOpEval_of_quadBounded x.2 hβ0 hβ1
      (f := fun t ↦ |g t|) (M := ‖f‖ + |f x|) fun t ht ↦ by
        rw [abs_abs]
        have hft : |f ⟨t, ht⟩| ≤ ‖f‖ * (1 + t ^ 2) := f.abs_apply_le_norm_mul ⟨t, ht⟩
        have hsub : (⟨max t 0, le_max_right t 0⟩ : Set.Ici (0 : ℝ)) = ⟨t, ht⟩ :=
          Subtype.ext (max_eq_left ht)
        have htri : |g t| ≤ |f ⟨t, ht⟩| + |f x| := by
          change |f ⟨max t 0, le_max_right t 0⟩ - f x| ≤ _
          rw [hsub]
          exact abs_sub _ _
        nlinarith [norm_nonneg f, abs_nonneg (f x), sq_nonneg t]
  let rhs : ℝ → ℝ := fun t ↦
    6 * ‖f‖ * (1 + a ^ 2) * (t - (x : ℝ)) ^ 2 + (1 + |t - (x : ℝ)| / δ) * ω
  have hs_sq := summable_patelOpEval_sub_sq (x := (x : ℝ)) n x.2 hβ0 hβ1
  have hs_abs_d : Summable fun k : ℕ ↦
      patelWeight β ((n : ℝ) * (x : ℝ)) k * |((k : ℝ) / (n : ℝ)) - (x : ℝ)| :=
    summable_patelOpEval_of_quadBounded x.2 hβ0 hβ1
      (f := fun t ↦ |t - (x : ℝ)|) (M := 1 + (x : ℝ)) fun t ht ↦ by
        rw [abs_abs]
        have htri : |t - (x : ℝ)| ≤ t + (x : ℝ) := by
          have h := abs_sub t (x : ℝ)
          rwa [abs_of_nonneg ht, abs_of_nonneg x.2] at h
        have ht_le : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
        nlinarith [x.2, sq_nonneg t, mul_nonneg x.2 (sq_nonneg t)]
  have hs_1 : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k * (1 : ℝ) :=
    (summable_patelWeight ((n : ℝ) * (x : ℝ)) hβ0 hβ1).congr fun _ ↦ (mul_one _).symm
  have hs_rhs : Summable fun k : ℕ ↦
      patelWeight β ((n : ℝ) * (x : ℝ)) k * rhs ((k : ℝ) / (n : ℝ)) := by
    have hA := hs_sq.mul_left (6 * ‖f‖ * (1 + a ^ 2))
    have hB := (hs_1.add (hs_abs_d.mul_left (1 / δ))).mul_left ω
    refine (hA.add hB).congr fun k ↦ ?_
    dsimp [rhs]; ring
  have hmono : patelOpEval β n (fun t ↦ |g t|) (x : ℝ) ≤ patelOpEval β n rhs (x : ℝ) := by
    refine patelOpEval_mono x.2 hβ0 hβ1.le hs_abs_g hs_rhs fun t ht ↦ ?_
    have hpt := abs_sub_le_quad_add_modulus f ha hδ hx ⟨t, ht⟩
    have hsub : (⟨max t 0, le_max_right t 0⟩ : Set.Ici (0 : ℝ)) = ⟨t, ht⟩ :=
      Subtype.ext (max_eq_left ht)
    dsimp [g, rhs]
    rw [hsub]
    exact hpt
  have hexp : patelOpEval β n rhs (x : ℝ) =
      6 * ‖f‖ * (1 + a ^ 2) * patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ) +
        ω * (1 + (1 / δ) * patelOpEval β n (fun t ↦ |t - (x : ℝ)|) (x : ℝ)) := by
    have hA : Summable fun k : ℕ ↦
        patelWeight β ((n : ℝ) * (x : ℝ)) k *
          (6 * ‖f‖ * (1 + a ^ 2) * (((k : ℝ) / (n : ℝ)) - (x : ℝ)) ^ 2) :=
      summable_patelOpEval_smul (fun t ↦ (t - (x : ℝ)) ^ 2) hs_sq
    have hs_1d : Summable fun k : ℕ ↦
        patelWeight β ((n : ℝ) * (x : ℝ)) k * (1 + (1 / δ) * |((k : ℝ) / (n : ℝ)) - (x : ℝ)|) :=
      (hs_1.add (summable_patelOpEval_smul (c := 1 / δ) (fun t ↦ |t - (x : ℝ)|) hs_abs_d)).congr
        fun _ ↦ (mul_add _ _ _).symm
    have hB : Summable fun k : ℕ ↦
        patelWeight β ((n : ℝ) * (x : ℝ)) k *
          (ω * (1 + (1 / δ) * |((k : ℝ) / (n : ℝ)) - (x : ℝ)|)) :=
      summable_patelOpEval_smul (fun t ↦ 1 + (1 / δ) * |t - (x : ℝ)|) hs_1d
    have hlin : patelOpEval β n rhs (x : ℝ) =
        patelOpEval β n (fun t ↦ 6 * ‖f‖ * (1 + a ^ 2) * (t - (x : ℝ)) ^ 2) (x : ℝ) +
          patelOpEval β n (fun t ↦ ω * (1 + (1 / δ) * |t - (x : ℝ)|)) (x : ℝ) := by
      rw [patelOpEval_def, patelOpEval_def, patelOpEval_def, ← Summable.tsum_add hA hB]
      congr 1; funext k; dsimp [rhs]; ring
    rw [hlin,
      patelOpEval_smul (c := 6 * ‖f‖ * (1 + a ^ 2)) (f := fun t ↦ (t - (x : ℝ)) ^ 2),
      patelOpEval_smul (c := ω) (f := fun t ↦ 1 + (1 / δ) * |t - (x : ℝ)|),
      patelOpEval_add (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ (1 / δ) * |t - (x : ℝ)|)
        hs_1 (summable_patelOpEval_smul (fun t ↦ |t - (x : ℝ)|) hs_abs_d),
      patelOpEval_one n x.2 hβ0 hβ1,
      patelOpEval_smul (c := 1 / δ) (f := fun t ↦ |t - (x : ℝ)|)]
  have hcs := patelOpEval_abs_sub_le_sqrt_central_two n x.2 hβ0 hβ1
  have h1 : |patelOpIci β n f x - f x| ≤ patelOpEval β n (fun t ↦ |g t|) (x : ℝ) := by
    rw [hrew]; exact abs_patelOpEval_le x.2 hβ0 hβ1.le hs_abs_g
  have h2 : patelOpEval β n rhs (x : ℝ) ≤
      6 * ‖f‖ * (1 + a ^ 2) * patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ) +
        ω * (1 + (1 / δ) * Real.sqrt (patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ))) := by
    rw [hexp]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hω0)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (by positivity))
  exact h1.trans (hmono.trans h2)

/-- **Theorem 4 (Section 4.2, pointwise rate on `[0, a]`)**: for `f ∈ C_{x^2}[0, ∞)`, `a > 0`,
`n ≥ 1`, `0 ≤ β < 1`, and `x ∈ [0, a]`,
`|P_n^{[β]}(f, x) - f(x)| ≤ (1 + (2 + n) β²) K / (n (1 - β)⁴) + 2 ω_{a+1}(f, δ)` where
`K = 6 ‖f‖ (1 + a²)(1 + a + a²)` and `δ = √((1 + (2 + n) β²) max (1 + a + a²) K / (n (1 - β)⁴))`. -/
theorem abs_patelOpIci_sub_le_rate (f : ContinuousMap.QuadWeightedSpace) {a β : ℝ} {n : ℕ}
    (ha : 0 < a) (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1) {x : Set.Ici (0 : ℝ)}
    (hx : (x : ℝ) ∈ Set.Icc 0 a) :
    |patelOpIci β n f x - f x| ≤
      (1 + (2 + (n : ℝ)) * β ^ 2) * (6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2)) /
          ((n : ℝ) * (1 - β) ^ 4) +
        2 * Metric.modulusOfContinuityOn f
          {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)}
          (Real.sqrt ((1 + (2 + (n : ℝ)) * β ^ 2) *
            max (1 + a + a ^ 2) (6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2)) /
              ((n : ℝ) * (1 - β) ^ 4))) := by
  let K : ℝ := 6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  rcases eq_or_lt_of_le hK0 with hK_eq | hK_pos
  · have hf_norm0 : ‖f‖ = 0 := by
      have hfac : 0 < 6 * (1 + a ^ 2) * (1 + a + a ^ 2) := by positivity
      have hprod : ‖f‖ * (6 * (1 + a ^ 2) * (1 + a + a ^ 2)) = 0 := by
        calc
          ‖f‖ * (6 * (1 + a ^ 2) * (1 + a + a ^ 2)) = K := by dsimp [K]; ring
          _ = 0 := hK_eq.symm
      exact (mul_eq_zero.mp hprod).resolve_right hfac.ne'
    have hf0 : f = 0 := norm_eq_zero.mp hf_norm0
    subst hf0
    simp [patelOpIci_def, Metric.modulusOfContinuityOn_nonneg]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    let K' : ℝ := max (1 + a + a ^ 2) K
    have hK'_pos : 0 < K' := lt_of_lt_of_le hK_pos (le_max_right _ _)
    let δ : ℝ := Real.sqrt ((1 + (2 + (n : ℝ)) * β ^ 2) * K' / ((n : ℝ) * (1 - β) ^ 4))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hδ_sq : δ ^ 2 = (1 + (2 + (n : ℝ)) * β ^ 2) * K' / ((n : ℝ) * (1 - β) ^ 4) :=
      Real.sq_sqrt (by positivity)
    let ω : ℝ :=
      Metric.modulusOfContinuityOn f {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)} δ
    have hω0 : 0 ≤ ω := Metric.modulusOfContinuityOn_nonneg _ _ _
    have hstep := abs_patelOpIci_sub_le_of_pos (n := n) f ha hδ_pos hβ0 hβ1 hx
    have hlem4 := patelOpEval_central_two_le_sharp hn x.2 hβ0 hβ1
    have hphi : (x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ) ≤ 1 + a + a ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hinv1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn1
      have hxx : (x : ℝ) * (1 + (x : ℝ)) ≤ a * (1 + a) := by nlinarith [hx.1, hx.2]
      linarith
    have hμ2_le : patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ) ≤
        (1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) * (1 + a + a ^ 2) :=
      hlem4.trans (mul_le_mul_of_nonneg_left hphi (by positivity))
    have hterm1 :
        6 * ‖f‖ * (1 + a ^ 2) * patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ) ≤
          (1 + (2 + (n : ℝ)) * β ^ 2) * K / ((n : ℝ) * (1 - β) ^ 4) := by
      calc
        6 * ‖f‖ * (1 + a ^ 2) * patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ)
          ≤ 6 * ‖f‖ * (1 + a ^ 2) *
              ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) * (1 + a + a ^ 2)) :=
            mul_le_mul_of_nonneg_left hμ2_le (by positivity)
        _ = (1 + (2 + (n : ℝ)) * β ^ 2) * K / ((n : ℝ) * (1 - β) ^ 4) := by
            dsimp [K]; ring
    have hμ2_le_δ2 : patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ) ≤ δ ^ 2 := by
      rw [hδ_sq]
      calc
        patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ)
          ≤ (1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) * (1 + a + a ^ 2) := hμ2_le
        _ ≤ (1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) * K' :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ = (1 + (2 + (n : ℝ)) * β ^ 2) * K' / ((n : ℝ) * (1 - β) ^ 4) := by ring
    have hsqrt_le : Real.sqrt (patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ)) ≤ δ :=
      (Real.sqrt_le_sqrt hμ2_le_δ2).trans_eq (Real.sqrt_sq hδ_pos.le)
    have hdiv1 : (1 / δ) * Real.sqrt (patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ)) ≤ 1 := by
      calc
        (1 / δ) * Real.sqrt (patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ))
          ≤ (1 / δ) * δ := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = 1 := one_div_mul_cancel hδ_pos.ne'
    have hterm2 :
        ω * (1 + (1 / δ) * Real.sqrt (patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ))) ≤
          2 * ω := by
      calc
        ω * (1 + (1 / δ) * Real.sqrt (patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ)))
          ≤ ω * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) hω0
        _ = 2 * ω := by ring
    dsimp [K, K', δ, ω] at hstep hterm1 hterm2
    linarith

/-- Literal Theorem 4 bound when `1 ≤ 6 ‖f‖ (1 + a²)`. -/
theorem abs_patelOpIci_sub_le_rate_of_one_le (f : ContinuousMap.QuadWeightedSpace) {a β : ℝ}
    {n : ℕ} (ha : 0 < a) (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfK : 1 ≤ 6 * ‖f‖ * (1 + a ^ 2)) {x : Set.Ici (0 : ℝ)} (hx : (x : ℝ) ∈ Set.Icc 0 a) :
    |patelOpIci β n f x - f x| ≤
      (1 + (2 + (n : ℝ)) * β ^ 2) * (6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2)) /
          ((n : ℝ) * (1 - β) ^ 4) +
        2 * Metric.modulusOfContinuityOn f
          {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)}
          (Real.sqrt ((1 + (2 + (n : ℝ)) * β ^ 2) *
            (6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2)) / ((n : ℝ) * (1 - β) ^ 4))) := by
  have hmax : max (1 + a + a ^ 2) (6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2)) =
      6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2) := by
    refine max_eq_right ?_
    calc
      1 + a + a ^ 2 = 1 * (1 + a + a ^ 2) := (one_mul _).symm
      _ ≤ 6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2) :=
          mul_le_mul_of_nonneg_right hfK (by positivity)
  simpa [hmax] using abs_patelOpIci_sub_le_rate f ha hn hβ0 hβ1 hx

/-- **Theorem 4 (Section 4.2, uniform `sSup` rate on `[0, a]`)**. -/
theorem sSup_patelOpIci_sub_le_rate (f : ContinuousMap.QuadWeightedSpace) {a β : ℝ} {n : ℕ}
    (ha : 0 < a) (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    sSup ((fun x : Set.Ici (0 : ℝ) ↦ |patelOpIci β n f x - f x|) ''
        {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc 0 a}) ≤
      (1 + (2 + (n : ℝ)) * β ^ 2) * (6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2)) /
          ((n : ℝ) * (1 - β) ^ 4) +
        2 * Metric.modulusOfContinuityOn f
          {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)}
          (Real.sqrt ((1 + (2 + (n : ℝ)) * β ^ 2) *
            max (1 + a + a ^ 2) (6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2)) /
              ((n : ℝ) * (1 - β) ^ 4))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hrhs0 : 0 ≤
      (1 + (2 + (n : ℝ)) * β ^ 2) * (6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2)) /
          ((n : ℝ) * (1 - β) ^ 4) +
        2 * Metric.modulusOfContinuityOn f
          {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)}
          (Real.sqrt ((1 + (2 + (n : ℝ)) * β ^ 2) *
            max (1 + a + a ^ 2) (6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2)) /
              ((n : ℝ) * (1 - β) ^ 4))) := by
    have hω := Metric.modulusOfContinuityOn_nonneg f
      {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 (a + 1)}
      (Real.sqrt ((1 + (2 + (n : ℝ)) * β ^ 2) *
        max (1 + a + a ^ 2) (6 * ‖f‖ * (1 + a ^ 2) * (1 + a + a ^ 2)) /
          ((n : ℝ) * (1 - β) ^ 4)))
    positivity
  refine Real.sSup_le ?_ hrhs0
  rintro _ ⟨x, hx, rfl⟩
  exact abs_patelOpIci_sub_le_rate f ha hn hβ0 hβ1 hx

/-- Counterexample showing that when `6 ‖f‖ (1 + a²) < 1`, placing `K = 6 ‖f‖ (1 + a²)(1 + a + a²)`
without `max (1 + a + a²) K` inside `√(...)` in Theorem 4 fails at `n = 100`, `β = 0`, `a = 1`,
`x = 1` for a narrow triangular spike of height `10⁻¹⁰`. -/
theorem theorem4_small_norm_counterexample :
    ∃ f : ContinuousMap.QuadWeightedSpace,
      ¬ (|patelOpIci 0 100 f ⟨1, zero_le_one⟩ - f ⟨1, zero_le_one⟩| ≤
        (1 + (2 + (100 : ℝ)) * 0 ^ 2) * (6 * ‖f‖ * (1 + (1 : ℝ) ^ 2) * (1 + 1 + (1 : ℝ) ^ 2)) /
            ((100 : ℝ) * (1 - 0) ^ 4) +
          2 * Metric.modulusOfContinuityOn f
            {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 ((1 : ℝ) + 1)}
            (Real.sqrt ((1 + (2 + (100 : ℝ)) * 0 ^ 2) *
              (6 * ‖f‖ * (1 + (1 : ℝ) ^ 2) * (1 + 1 + (1 : ℝ) ^ 2)) /
                ((100 : ℝ) * (1 - 0) ^ 4)))) := by
  let ε : ℝ := (10 : ℝ)⁻¹ ^ 10
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let φ : ℝ → ℝ := fun t ↦ ε * max 0 (1 - 200 * |t - 1|)
  have hφ0 : ∀ t : ℝ, 0 ≤ φ t := fun t ↦ mul_nonneg hε_pos.le (le_max_left 0 _)
  have hφ_le : ∀ t : ℝ, φ t ≤ ε := fun t ↦ by
    dsimp [φ]
    have h1 : max 0 (1 - 200 * |t - 1|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (t - 1)])
    nlinarith
  have hφ_lip : ∀ u v : ℝ, |φ u - φ v| ≤ 200 * ε * |u - v| := fun u v ↦ by
    dsimp [φ]
    rw [← mul_sub, abs_mul, abs_of_pos hε_pos]
    have hmax : |max (0 : ℝ) (1 - 200 * |u - 1|) - max 0 (1 - 200 * |v - 1|)| ≤
        |(1 - 200 * |u - 1|) - (1 - 200 * |v - 1|)| := by
      rcases le_total 0 (1 - 200 * |u - 1|) with hu | hu <;>
        rcases le_total 0 (1 - 200 * |v - 1|) with hv | hv
      · rw [max_eq_right hu, max_eq_right hv]
      · have hdiff_nn : 0 ≤ (1 - 200 * |u - 1|) - (1 - 200 * |v - 1|) := by linarith
        rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_of_nonneg hdiff_nn]
        linarith
      · have hdiff_np : (1 - 200 * |u - 1|) - (1 - 200 * |v - 1|) ≤ 0 := by linarith
        rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
          abs_of_nonpos hdiff_np]
        linarith
      · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
        exact abs_nonneg _
    have hinner : |(1 - 200 * |u - 1|) - (1 - 200 * |v - 1|)| ≤ 200 * |u - v| := by
      have heq : (1 - 200 * |u - 1|) - (1 - 200 * |v - 1|) = 200 * (|v - 1| - |u - 1|) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200)]
      have habs : |v - 1| - |u - 1| ≤ |u - v| := by
        have htri := abs_sub_abs_le_abs_sub (v - 1) (u - 1)
        simpa [sub_sub_sub_cancel_right, abs_sub_comm] using htri
      have habs' : |u - 1| - |v - 1| ≤ |u - v| := by
        have htri := abs_sub_abs_le_abs_sub (u - 1) (v - 1)
        simpa [sub_sub_sub_cancel_right] using htri
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, habs⟩) (by norm_num)
    nlinarith
  let f : ContinuousMap.QuadWeightedSpace :=
    { toContinuousMap := ⟨fun t : Set.Ici (0 : ℝ) ↦ φ (t : ℝ), by fun_prop⟩
      bounded' := ⟨ε, fun t ↦ by
        change |φ (t : ℝ)| ≤ ε * (1 + (t : ℝ) ^ 2)
        rw [abs_of_nonneg (hφ0 (t : ℝ))]
        nlinarith [hφ_le (t : ℝ), sq_nonneg (t : ℝ)]⟩ }
  refine ⟨f, fun hle ↦ ?_⟩
  have hnorm_le : ‖f‖ ≤ ε := (ContinuousMap.QuadWeightedSpace.norm_le_iff hε_pos.le).mpr fun t ↦ by
    change |φ (t : ℝ)| ≤ ε * (1 + (t : ℝ) ^ 2)
    rw [abs_of_nonneg (hφ0 (t : ℝ))]
    nlinarith [hφ_le (t : ℝ), sq_nonneg (t : ℝ)]
  have hterm0 : ∀ k : ℕ, k ≠ 100 → patelWeight 0 ((100 : ℝ) * 1) k * φ ((k : ℝ) / 100) = 0 := by
    intro k hk
    have hk_diff : (1 : ℝ) / 100 ≤ |(k : ℝ) / 100 - 1| := by
      have hnat : (1 : ℝ) ≤ |(k : ℝ) - 100| := by
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · have hk1 : (k : ℝ) ≤ 99 := by exact_mod_cast Nat.le_pred_of_lt hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hk1 : (101 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have heq : (k : ℝ) / 100 - 1 = ((k : ℝ) - 100) / 100 := by ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      linarith
    have hφ_zero : φ ((k : ℝ) / 100) = 0 := by
      dsimp [φ]
      rw [max_eq_left (by linarith), mul_zero]
    rw [hφ_zero, mul_zero]
  have hop : patelOpIci 0 100 f ⟨1, zero_le_one⟩ = patelWeight 0 100 100 * ε := by
    rw [patelOpIci_def]
    have h100 : patelWeight 0 ((100 : ℝ) * 1) 100 *
        f ⟨(100 : ℝ) / 100, div_nonneg (by norm_num) (by norm_num)⟩ =
        patelWeight 0 100 100 * ε := by
      have harg : ((100 : ℝ) / 100) = 1 := by norm_num
      change patelWeight 0 ((100 : ℝ) * 1) 100 * φ ((100 : ℝ) / 100) = _
      rw [mul_one, harg]
      dsimp [φ]; norm_num
    have hsingle : (∑' k : ℕ, patelWeight 0 ((100 : ℝ) * 1) k * φ ((k : ℝ) / 100)) =
        patelWeight 0 ((100 : ℝ) * 1) 100 * φ ((100 : ℝ) / 100) :=
      tsum_eq_single 100 fun k hk ↦ hterm0 k hk
    change (∑' k : ℕ, patelWeight 0 ((100 : ℝ) * 1) k * φ ((k : ℝ) / 100)) = _
    rw [hsingle]
    exact h100
  have hw_le : patelWeight 0 100 100 ≤ 1 / 2 := by
    have heq99 : patelWeight 0 100 99 = patelWeight 0 100 100 := by
      have hfact : ((100 : ℕ).factorial : ℝ) = 100 * ((99 : ℕ).factorial : ℝ) := by
        have h100 : (100 : ℕ) = 99 + 1 := by norm_num
        rw [h100, Nat.factorial_succ, Nat.cast_mul]
        push_cast; ring
      have hpow : (100 : ℝ) ^ 100 = 100 * (100 : ℝ) ^ 99 := by ring
      rw [patelWeight_def, patelWeight_def, hfact]
      simp only [zero_mul, add_zero, sub_zero, one_mul]
      rw [hpow]
      have hf99 : ((99 : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 99)
      field_simp [hf99]
    have hsum_le : ∑ k ∈ ({99, 100} : Finset ℕ), patelWeight 0 100 k ≤
        ∑' k : ℕ, patelWeight 0 100 k :=
      (summable_patelWeight (β := 0) 100 (by norm_num) (by norm_num)).sum_le_tsum
        {99, 100} fun k _ ↦
          patelWeight_nonneg (β := 0) (α := 100) (by norm_num) (by norm_num) (by norm_num) k
    rw [Finset.sum_pair (by norm_num),
      tsum_patelWeight_eq_one (α := 100) (β := 0) (by norm_num) (by norm_num) (by norm_num),
      heq99] at hsum_le
    linarith
  have hlhs : (1 / 2 : ℝ) * ε ≤ |patelOpIci 0 100 f ⟨1, zero_le_one⟩ - f ⟨1, zero_le_one⟩| := by
    have hfx1 : f ⟨1, zero_le_one⟩ = ε := by
      change φ 1 = ε; dsimp [φ]; norm_num
    have hw_nn : 0 ≤ patelWeight 0 100 100 :=
      patelWeight_nonneg (β := 0) (α := 100) (by norm_num) (by norm_num) (by norm_num) 100
    rw [hop, hfx1, abs_of_nonpos (by nlinarith)]
    nlinarith
  let K : ℝ := 6 * ‖f‖ * (1 + (1 : ℝ) ^ 2) * (1 + 1 + (1 : ℝ) ^ 2)
  have hK_le : K ≤ 36 * ε := by dsimp [K]; nlinarith
  let δ : ℝ := Real.sqrt
    ((1 + (2 + (100 : ℝ)) * 0 ^ 2) * K / ((100 : ℝ) * (1 - 0) ^ 4))
  have hδ_le : δ ≤ (6 / 10 : ℝ) * (10 : ℝ)⁻¹ ^ 5 := by
    have harg : (1 + (2 + (100 : ℝ)) * 0 ^ 2) * K / ((100 : ℝ) * (1 - 0) ^ 4) ≤
        ((6 / 10 : ℝ) * (10 : ℝ)⁻¹ ^ 5) ^ 2 := by
      dsimp [ε] at hK_le
      nlinarith
    exact (Real.sqrt_le_sqrt harg).trans_eq (Real.sqrt_sq (by positivity))
  have hmod_le : Metric.modulusOfContinuityOn f
      {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 ((1 : ℝ) + 1)} δ ≤ (1 / 100 : ℝ) * ε := by
    have hlip_mod : Metric.modulusOfContinuityOn f
        {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 ((1 : ℝ) + 1)} δ ≤
        (200 * ε) * max 0 δ ^ (1 : ℝ) := by
      refine Metric.modulusOfContinuityOn_le_of_holder (by positivity) zero_lt_one
        (fun u _ v _ ↦ ?_) δ
      rw [Real.rpow_one, Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq]
      exact hφ_lip (u : ℝ) (v : ℝ)
    rw [Real.rpow_one] at hlip_mod
    have hmax_le : max 0 δ ≤ (6 / 10 : ℝ) * (10 : ℝ)⁻¹ ^ 5 := max_le (by positivity) hδ_le
    have hprod : (200 * ε) * ((6 / 10 : ℝ) * (10 : ℝ)⁻¹ ^ 5) ≤ (1 / 100 : ℝ) * ε := by
      dsimp [ε]; norm_num
    exact hlip_mod.trans ((mul_le_mul_of_nonneg_left hmax_le (by positivity)).trans hprod)
  have hK_term :
      (1 + (2 + (100 : ℝ)) * 0 ^ 2) * K / ((100 : ℝ) * (1 - 0) ^ 4) ≤ (36 / 100 : ℝ) * ε := by
    dsimp [ε] at hK_le
    norm_num
    linarith
  have hrhs : (1 + (2 + (100 : ℝ)) * 0 ^ 2) * K / ((100 : ℝ) * (1 - 0) ^ 4) +
      2 * Metric.modulusOfContinuityOn f
        {u : Set.Ici (0 : ℝ) | (u : ℝ) ∈ Set.Icc 0 ((1 : ℝ) + 1)} δ ≤ (38 / 100 : ℝ) * ε := by
    linarith
  dsimp [K, δ] at hrhs
  linarith

/-! ### Section 4.4: Voronovskaya asymptotic formula (Theorem 6) -/

/-- Peano form of Taylor's theorem (Eq. `(4.16)`) for a function on `[0, ∞)` twice differentiable at
`x`: `r(t; x) → 0` as `t → x`. -/
theorem tendsto_peano_remainder_of_hasDerivAt (f : ContinuousMap.QuadWeightedSpace)
    {f' : ℝ → ℝ} {x : Set.Ici (0 : ℝ)} {d₁ d₂ : ℝ}
    (hf : ∀ᶠ t in 𝓝 (x : ℝ), HasDerivAt (fun u ↦ f ⟨max u 0, le_max_right u 0⟩) (f' t) t)
    (hf'x : f' (x : ℝ) = d₁) (hf'' : HasDerivAt f' d₂ (x : ℝ)) :
    Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0) := by
  let g : ℝ → ℝ := fun u ↦ f ⟨max u 0, le_max_right u 0⟩
  let h : ℝ → ℝ := fun u ↦ g u - g (x : ℝ) - d₁ * (u - (x : ℝ)) - d₂ / 2 * (u - (x : ℝ)) ^ 2
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hf
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := (Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hf'')) (ε / 2) (half_pos hε)
  refine ⟨min r₀ δ₀, lt_min hr₀_pos hδ₀_pos, fun t ht ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at ht
  rw [Real.dist_eq, sub_zero]
  by_cases htx : (t : ℝ) = (x : ℝ)
  · simp [htx, hε]
  · simp only [htx, ↓reduceIte]
    have hgt : g (t : ℝ) = f t := by dsimp [g]; congr 1; exact Subtype.ext (max_eq_left t.2)
    have hgx : g (x : ℝ) = f x := by dsimp [g]; congr 1; exact Subtype.ext (max_eq_left x.2)
    have hnum_eq : f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2 = h (t : ℝ) := by
      dsimp [h]; rw [hgt, hgx]
    rw [hnum_eq]
    have hh_deriv : ∀ u ∈ Metric.ball (x : ℝ) r₀,
        HasDerivAt h (f' u - d₁ - d₂ * (u - (x : ℝ))) u := fun u hu ↦ by
      have hgu := hr₀ hu
      have hlin : HasDerivAt (fun v ↦ g (x : ℝ) + d₁ * (v - (x : ℝ)) + d₂ / 2 * (v - (x : ℝ)) ^ 2)
          (d₁ + d₂ * (u - (x : ℝ))) u := by
        have h1 : HasDerivAt (fun v ↦ v - (x : ℝ)) 1 u := (hasDerivAt_id u).sub_const _
        have h2 : HasDerivAt (fun v ↦ d₁ * (v - (x : ℝ))) (d₁ * 1) u := h1.const_mul d₁
        have h3 : HasDerivAt (fun v ↦ (v - (x : ℝ)) ^ 2) (2 * (u - (x : ℝ)) ^ 1 * 1) u :=
          h1.pow 2
        have h4 : HasDerivAt (fun v ↦ d₂ / 2 * (v - (x : ℝ)) ^ 2)
            (d₂ / 2 * (2 * (u - (x : ℝ)) ^ 1 * 1)) u := h3.const_mul (d₂ / 2)
        have hsum := (h2.const_add (g (x : ℝ))).add h4
        have hd_eq : d₁ * 1 + d₂ / 2 * (2 * (u - (x : ℝ)) ^ 1 * 1) =
            d₁ + d₂ * (u - (x : ℝ)) := by ring
        rwa [hd_eq] at hsum
      have hsub_all := hgu.sub hlin
      have hsub_fn :
          ((fun u ↦ f ⟨max u 0, le_max_right u 0⟩) -
            fun v ↦ g (x : ℝ) + d₁ * (v - (x : ℝ)) + d₂ / 2 * (v - (x : ℝ)) ^ 2) = h := by
        funext v; dsimp [h, g]; ring
      have hsub_d : f' u - (d₁ + d₂ * (u - (x : ℝ))) = f' u - d₁ - d₂ * (u - (x : ℝ)) := by ring
      rwa [hsub_fn, hsub_d] at hsub_all
    have hbound_c : ∀ c : ℝ, |c - (x : ℝ)| < min r₀ δ₀ →
        |f' c - d₁ - d₂ * (c - (x : ℝ))| ≤ (ε / 2) * |c - (x : ℝ)| := fun c hc ↦ by
      by_cases hcx : c = (x : ℝ)
      · subst hcx; simp [hf'x]
      · have hcδ : dist c (x : ℝ) < δ₀ := by
          rw [Real.dist_eq]; exact lt_of_lt_of_le hc (min_le_right r₀ δ₀)
        have hslope := hδ₀ hcx hcδ
        rw [slope_def_field, hf'x, Real.dist_eq] at hslope
        have hsub_ne : c - (x : ℝ) ≠ 0 := sub_ne_zero.mpr hcx
        have hdiv : |(f' c - d₁ - d₂ * (c - (x : ℝ))) / (c - (x : ℝ))| < ε / 2 := by
          convert hslope using 2
          field_simp [hsub_ne]
        rw [abs_div] at hdiv
        exact ((div_lt_iff₀ (abs_pos.mpr hsub_ne)).mp hdiv).le
    have hht : |h (t : ℝ)| ≤ (ε / 2) * ((t : ℝ) - (x : ℝ)) ^ 2 := by
      rcases lt_or_gt_of_ne htx with hlt | hgt'
      · have hsub : Icc (t : ℝ) (x : ℝ) ⊆ Metric.ball (x : ℝ) r₀ := fun u hu ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]
          linarith [hu.1, lt_of_lt_of_le ht (min_le_left r₀ δ₀),
            neg_abs_le ((t : ℝ) - (x : ℝ))]
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
          (fun u ↦ f' u - d₁ - d₂ * (u - (x : ℝ)))
          hlt (fun u hu ↦ (hh_deriv u (hsub hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hh_deriv u (hsub (Ioo_subset_Icc_self hu)))
        have hx0 : h (x : ℝ) = 0 := by dsimp [h]; ring
        have hc_dist : |c - (x : ℝ)| < min r₀ δ₀ := by
          rw [abs_of_neg (by linarith [hc.2])]
          have ht_neg : (x : ℝ) - (t : ℝ) < min r₀ δ₀ := by
            simpa [abs_of_neg (by linarith : (t : ℝ) - (x : ℝ) < 0)] using ht
          linarith [hc.1]
        have hprod : h (t : ℝ) = (f' c - d₁ - d₂ * (c - (x : ℝ))) * ((t : ℝ) - (x : ℝ)) := by
          have hne : (x : ℝ) - (t : ℝ) ≠ 0 := by linarith
          rw [hx0, zero_sub] at hslope
          have h1 := (div_eq_iff hne).mp hslope.symm
          linarith
        rw [hprod, abs_mul]
        have h1 := hbound_c c hc_dist
        have h2 : |c - (x : ℝ)| ≤ |(t : ℝ) - (x : ℝ)| := by
          rw [abs_of_neg (by linarith [hc.2]), abs_of_neg (by linarith)]
          linarith [hc.1]
        calc
          |f' c - d₁ - d₂ * (c - (x : ℝ))| * |(t : ℝ) - (x : ℝ)|
            ≤ ((ε / 2) * |c - (x : ℝ)|) * |(t : ℝ) - (x : ℝ)| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ ((ε / 2) * |(t : ℝ) - (x : ℝ)|) * |(t : ℝ) - (x : ℝ)| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 (half_pos hε).le) (abs_nonneg _)
          _ = (ε / 2) * ((t : ℝ) - (x : ℝ)) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      · have hsub : Icc (x : ℝ) (t : ℝ) ⊆ Metric.ball (x : ℝ) r₀ := fun u hu ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
          have ht_pos : (t : ℝ) - (x : ℝ) < r₀ :=
            lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le ht (min_le_left r₀ δ₀))
          linarith [hu.2]
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
          (fun u ↦ f' u - d₁ - d₂ * (u - (x : ℝ)))
          hgt' (fun u hu ↦ (hh_deriv u (hsub hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hh_deriv u (hsub (Ioo_subset_Icc_self hu)))
        have hx0 : h (x : ℝ) = 0 := by dsimp [h]; ring
        have hc_dist : |c - (x : ℝ)| < min r₀ δ₀ := by
          rw [abs_of_pos (by linarith [hc.1])]
          have ht_pos : (t : ℝ) - (x : ℝ) < min r₀ δ₀ := lt_of_le_of_lt (le_abs_self _) ht
          linarith [hc.2]
        have hprod : h (t : ℝ) = (f' c - d₁ - d₂ * (c - (x : ℝ))) * ((t : ℝ) - (x : ℝ)) := by
          have hne : (t : ℝ) - (x : ℝ) ≠ 0 := by linarith
          rw [hx0, sub_zero] at hslope
          exact (div_eq_iff hne).mp hslope.symm
        rw [hprod, abs_mul]
        have h1 := hbound_c c hc_dist
        have h2 : |c - (x : ℝ)| ≤ |(t : ℝ) - (x : ℝ)| := by
          rw [abs_of_pos (by linarith [hc.1]), abs_of_pos (by linarith)]
          linarith [hc.2]
        calc
          |f' c - d₁ - d₂ * (c - (x : ℝ))| * |(t : ℝ) - (x : ℝ)|
            ≤ ((ε / 2) * |c - (x : ℝ)|) * |(t : ℝ) - (x : ℝ)| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ ((ε / 2) * |(t : ℝ) - (x : ℝ)|) * |(t : ℝ) - (x : ℝ)| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 (half_pos hε).le) (abs_nonneg _)
          _ = (ε / 2) * ((t : ℝ) - (x : ℝ)) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    have hden_pos : 0 < ((t : ℝ) - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htx)
    rw [abs_div, abs_of_pos hden_pos]
    have hle_half : |h (t : ℝ)| / ((t : ℝ) - x) ^ 2 ≤ ε / 2 := (div_le_iff₀ hden_pos).mpr hht
    linarith

private lemma tendsto_beta_zero_of_tendsto_mul {β : ℕ → ℝ} {ℓ : ℝ}
    (hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 ℓ)) :
    Tendsto β atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hprod := hnβ.mul hinv
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

private lemma tendsto_one_sub_beta_one {β : ℕ → ℝ} (hβ_lim : Tendsto β atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ 1 - β n) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub hβ_lim

private lemma tendsto_inv_nat_add_one_zero :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

private lemma tendsto_add_one_mul_beta {β : ℕ → ℝ} {ℓ : ℝ}
    (hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 ℓ))
    (hβ_lim : Tendsto β atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * β n) atTop (𝓝 ℓ) := by
  have h := hnβ.add hβ_lim
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  push_cast; ring

private lemma tendsto_sq_mul_central_fourth_of_tendsto_mul {β : ℕ → ℝ} {ℓ x : ℝ}
    (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1)
    (hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 ℓ)) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) ^ 2 * patelOpEval (β n) (n + 1) (fun t ↦ (t - x) ^ 4) x)
      atTop (𝓝 (3 * x ^ 2)) := by
  have hβ_lim := tendsto_beta_zero_of_tendsto_mul hnβ
  have hn1β := tendsto_add_one_mul_beta hnβ hβ_lim
  have h1β_lim := tendsto_one_sub_beta_one hβ_lim
  have hinv_lim := tendsto_inv_nat_add_one_zero
  have ht0 : Tendsto (fun n : ℕ ↦
      x ^ 4 * (((n + 1 : ℕ) : ℝ) * β n) ^ 2 * (β n) ^ 2 / (1 - β n) ^ 4)
      atTop (𝓝 0) := by
    have h := (((hn1β.pow 2).const_mul (x ^ 4)).mul (hβ_lim.pow 2)).div
      (h1β_lim.pow 4) (by norm_num)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      one_pow, zero_div] at h
    exact h
  have ht1 : Tendsto (fun n : ℕ ↦
      2 * x ^ 3 * (((n + 1 : ℕ) : ℝ) * β n) * β n * (3 + 2 * (β n) ^ 2) / (1 - β n) ^ 5)
      atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ ↦ 3 + 2 * (β n) ^ 2) atTop (𝓝 3) := by
      simpa using tendsto_const_nhds.add ((hβ_lim.pow 2).const_mul 2)
    have h := (((hn1β.const_mul (2 * x ^ 3)).mul hβ_lim).mul hpoly).div
      (h1β_lim.pow 5) (by norm_num)
    simp only [mul_zero, zero_mul, one_pow, zero_div] at h
    exact h
  have ht2 : Tendsto (fun n : ℕ ↦
      x ^ 2 * (3 + 4 * β n + 20 * (β n) ^ 2 + 6 * (β n) ^ 3 + 12 * (β n) ^ 4) / (1 - β n) ^ 6)
      atTop (𝓝 (3 * x ^ 2)) := by
    have hpoly : Tendsto (fun n : ℕ ↦
        3 + 4 * β n + 20 * (β n) ^ 2 + 6 * (β n) ^ 3 + 12 * (β n) ^ 4) atTop (𝓝 3) := by
      have p1 := (tendsto_const_nhds (x := (3 : ℝ))).add (hβ_lim.const_mul 4)
      have p2 := p1.add ((hβ_lim.pow 2).const_mul 20)
      have p3 := p2.add ((hβ_lim.pow 3).const_mul 6)
      have p4 := p3.add ((hβ_lim.pow 4).const_mul 12)
      simpa using p4
    have h := (hpoly.const_mul (x ^ 2)).div (h1β_lim.pow 6) (by norm_num)
    simp only [one_pow, div_one] at h
    rw [mul_comm] at h
    exact h
  have ht3 : Tendsto (fun n : ℕ ↦
      x * (((n + 1 : ℕ) : ℝ))⁻¹ *
        (1 + 18 * β n + 30 * (β n) ^ 2 + 32 * (β n) ^ 3 + 24 * (β n) ^ 4) / (1 - β n) ^ 7)
      atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ ↦
        1 + 18 * β n + 30 * (β n) ^ 2 + 32 * (β n) ^ 3 + 24 * (β n) ^ 4) atTop (𝓝 1) := by
      have p1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hβ_lim.const_mul 18)
      have p2 := p1.add ((hβ_lim.pow 2).const_mul 30)
      have p3 := p2.add ((hβ_lim.pow 3).const_mul 32)
      have p4 := p3.add ((hβ_lim.pow 4).const_mul 24)
      simpa using p4
    have h := ((hinv_lim.const_mul x).mul hpoly).div (h1β_lim.pow 7) (by norm_num)
    simp only [mul_zero, zero_mul, one_pow, zero_div] at h
    exact h
  have ht4 : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 * β n * (1 + 22 * β n + 58 * β n ^ 2 + 24 * β n ^ 3) /
        (1 - β n) ^ 8) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ ↦
        1 + 22 * β n + 58 * β n ^ 2 + 24 * β n ^ 3) atTop (𝓝 1) := by
      have p1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hβ_lim.const_mul 22)
      have p2 := p1.add ((hβ_lim.pow 2).const_mul 58)
      have p3 := p2.add ((hβ_lim.pow 3).const_mul 24)
      simpa using p3
    have h := (((hinv_lim.pow 2).mul hβ_lim).mul hpoly).div (h1β_lim.pow 8) (by norm_num)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      one_pow, zero_div] at h
    exact h.congr fun _ ↦ by simp [inv_pow]
  have hsum := (((ht0.add ht1).add ht2).add ht3).add ht4
  rw [zero_add, zero_add, add_zero, add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β_ne : 1 - β n ≠ 0 := sub_ne_zero.mpr (hβ1 n).ne'
  rw [patelOpEval_central_fourth (by omega) hx (hβ0 n) (hβ1 n)]
  field_simp [hn1_pos.ne', h1β_ne]

private lemma summable_patelOpEval_sub_fourth {β x : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * (((k : ℝ) / (n : ℝ)) - x) ^ 4 := by
  have hα : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  let N : ℝ := (n : ℝ)
  have h4 := (summable_patelWeight_mul_nat_pow 4 (N * x) hα hβ0 hβ1).mul_left (1 / N ^ 4)
  have h3 := (summable_patelWeight_mul_nat_pow 3 (N * x) hα hβ0 hβ1).mul_left (-4 * x / N ^ 3)
  have h2 := (summable_patelWeight_mul_nat_pow 2 (N * x) hα hβ0 hβ1).mul_left (6 * x ^ 2 / N ^ 2)
  have h1 := (summable_patelWeight_mul_nat_pow 1 (N * x) hα hβ0 hβ1).mul_left (-4 * x ^ 3 / N)
  have h0 := (summable_patelWeight (N * x) hβ0 hβ1).mul_left (x ^ 4)
  refine (((h4.add h3).add h2).add h1 |>.add h0).congr fun k ↦ ?_
  dsimp [N]
  ring

private lemma tendsto_central_two_zero_of_tendsto_beta {β : ℕ → ℝ} {x : ℝ}
    (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0)) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ patelOpEval (β n) (n + 1) (fun t ↦ (t - x) ^ 2) x) atTop (𝓝 0) := by
  have h1β_lim := tendsto_one_sub_beta_one hβ_lim
  have hinv_lim := tendsto_inv_nat_add_one_zero
  have ht1 : Tendsto (fun n : ℕ ↦ x ^ 2 * (β n) ^ 2 / (1 - β n) ^ 2) atTop (𝓝 0) := by
    have h := ((hβ_lim.pow 2).const_mul (x ^ 2)).div (h1β_lim.pow 2) (by norm_num)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      one_pow, zero_div] at h
    exact h
  have ht2 : Tendsto (fun n : ℕ ↦
      x * (1 + 2 * (β n) ^ 2) * (((n + 1 : ℕ) : ℝ))⁻¹ / (1 - β n) ^ 3) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ ↦ 1 + 2 * (β n) ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((hβ_lim.pow 2).const_mul 2)
    have h := ((hpoly.const_mul x).mul hinv_lim).div (h1β_lim.pow 3) (by norm_num)
    simp only [mul_zero, one_pow, zero_div] at h
    exact h
  have ht3 : Tendsto (fun n : ℕ ↦
      β n * (1 + 2 * β n) * (((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 / (1 - β n) ^ 4) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ ↦ 1 + 2 * β n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hβ_lim.const_mul 2)
    have h := ((hβ_lim.mul hpoly).mul (hinv_lim.pow 2)).div (h1β_lim.pow 4) (by norm_num)
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      one_pow, zero_div] at h
    exact h.congr fun _ ↦ by simp [inv_pow]
  have hsum := (ht1.add ht2).add ht3
  rw [zero_add, add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β_ne : 1 - β n ≠ 0 := sub_ne_zero.mpr (hβ1 n).ne'
  rw [patelOpEval_central_two (by omega) hx (hβ0 n) (hβ1 n)]
  field_simp [hn1_pos.ne', h1β_ne]

private noncomputable def peanoRemainder (f : ContinuousMap.QuadWeightedSpace)
    (x : Set.Ici (0 : ℝ)) (d₁ d₂ : ℝ) (t : ℝ) : ℝ :=
  if ht : 0 ≤ t then
    if t = (x : ℝ) then 0
    else (f ⟨t, ht⟩ - f x - d₁ * (t - (x : ℝ)) - d₂ / 2 * (t - (x : ℝ)) ^ 2) /
      (t - (x : ℝ)) ^ 2
  else 0

private lemma peanoRemainder_of_nonneg (f : ContinuousMap.QuadWeightedSpace)
    (x : Set.Ici (0 : ℝ)) (d₁ d₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    peanoRemainder f x d₁ d₂ t =
      if t = (x : ℝ) then 0
      else (f ⟨t, ht⟩ - f x - d₁ * (t - (x : ℝ)) - d₂ / 2 * (t - (x : ℝ)) ^ 2) /
        (t - (x : ℝ)) ^ 2 :=
  by simp only [peanoRemainder, ht, ↓reduceDIte]

private lemma exists_peano_remainder_bound (f : ContinuousMap.QuadWeightedSpace)
    {x : Set.Ici (0 : ℝ)} {d₁ d₂ : ℝ}
    (hf : Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, 0 ≤ t → |peanoRemainder f x d₁ d₂ t| ≤ R := by
  obtain ⟨η, hη_pos, hη⟩ := (Metric.tendsto_nhds_nhds.mp hf) 1 one_pos
  let C₀ : ℝ := ‖f‖ * (1 + 2 * (x : ℝ) ^ 2) + |f x| + |d₁| + |d₂| / 2 + 2 * ‖f‖
  let R : ℝ := max 1 (C₀ / η ^ 2 + C₀ / η + C₀)
  refine ⟨R, zero_le_one.trans (le_max_left _ _), fun t ht ↦ ?_⟩
  rw [peanoRemainder_of_nonneg f x d₁ d₂ ht]
  by_cases htx : |t - (x : ℝ)| < η
  · have hdist : dist (⟨t, ht⟩ : Set.Ici (0 : ℝ)) x < η := by
      simpa [Subtype.dist_eq, Real.dist_eq] using htx
    have h1 := hη hdist
    rw [Real.dist_eq, sub_zero] at h1
    exact h1.le.trans (le_max_left _ _)
  · push Not at htx
    have hne : t ≠ (x : ℝ) := fun heq ↦ by rw [heq, sub_self, abs_zero] at htx; linarith
    simp only [hne, ↓reduceIte]
    have h1η : 1 ≤ (t - (x : ℝ)) ^ 2 / η ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hη_pos), ← sq_abs (t - (x : ℝ))]
      exact pow_le_pow_left₀ hη_pos.le htx 2
    have h1η' : |t - (x : ℝ)| ≤ (t - (x : ℝ)) ^ 2 / η := by
      have hmul : η * |t - (x : ℝ)| ≤ |t - (x : ℝ)| ^ 2 := by
        have : η * |t - (x : ℝ)| ≤ |t - (x : ℝ)| * |t - (x : ℝ)| :=
          mul_le_mul_of_nonneg_right htx (abs_nonneg _)
        simpa [sq] using this
      rw [le_div_iff₀ hη_pos, ← sq_abs (t - (x : ℝ))]; linarith
    have ht2 : t ^ 2 ≤ 2 * (x : ℝ) ^ 2 + 2 * (t - (x : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (t - 2 * (x : ℝ))]
    have hft : |f ⟨t, ht⟩| ≤ ‖f‖ * (1 + t ^ 2) := f.abs_apply_le_norm_mul ⟨t, ht⟩
    have hC₀_nonneg : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hconst_le : ‖f‖ * (1 + 2 * (x : ℝ) ^ 2) + |f x| ≤ C₀ := by
      dsimp [C₀]; nlinarith [abs_nonneg d₁, abs_nonneg d₂, norm_nonneg f]
    have hd1_le : |d₁| ≤ C₀ := by
      dsimp [C₀]; nlinarith [abs_nonneg (f x), abs_nonneg d₂, norm_nonneg f, sq_nonneg (x : ℝ)]
    have hd2_le : 2 * ‖f‖ + |d₂| / 2 ≤ C₀ := by
      dsimp [C₀]; nlinarith [abs_nonneg (f x), abs_nonneg d₁, norm_nonneg f, sq_nonneg (x : ℝ)]
    have htri : |f ⟨t, ht⟩ - f x - d₁ * (t - (x : ℝ)) - d₂ / 2 * (t - (x : ℝ)) ^ 2| ≤
        |f ⟨t, ht⟩| + |f x| + |d₁| * |t - (x : ℝ)| + (|d₂| / 2) * (t - (x : ℝ)) ^ 2 := by
      calc
        |f ⟨t, ht⟩ - f x - d₁ * (t - (x : ℝ)) - d₂ / 2 * (t - (x : ℝ)) ^ 2|
          ≤ |f ⟨t, ht⟩ - f x - d₁ * (t - (x : ℝ))| + |d₂ / 2 * (t - (x : ℝ)) ^ 2| :=
            abs_sub _ _
        _ ≤ (|f ⟨t, ht⟩ - f x| + |d₁ * (t - (x : ℝ))|) + |d₂ / 2 * (t - (x : ℝ)) ^ 2| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ (|f ⟨t, ht⟩| + |f x| + |d₁| * |t - (x : ℝ)|) + (|d₂| / 2) * (t - (x : ℝ)) ^ 2 := by
            rw [abs_mul (d₁) (t - (x : ℝ)), abs_mul (d₂ / 2) ((t - (x : ℝ)) ^ 2),
              abs_div d₂ 2, abs_of_pos (two_pos : (0 : ℝ) < 2),
              abs_of_nonneg (sq_nonneg (t - (x : ℝ)))]
            linarith [abs_sub (f ⟨t, ht⟩) (f x)]
    have hft_exp : |f ⟨t, ht⟩| ≤ ‖f‖ * (1 + 2 * (x : ℝ) ^ 2) + 2 * ‖f‖ * (t - (x : ℝ)) ^ 2 := by
      nlinarith [norm_nonneg f]
    have h1 : ‖f‖ * (1 + 2 * (x : ℝ) ^ 2) + |f x| ≤
        (C₀ / η ^ 2) * (t - (x : ℝ)) ^ 2 := by
      calc
        ‖f‖ * (1 + 2 * (x : ℝ) ^ 2) + |f x| ≤ C₀ * 1 := by linarith
        _ ≤ C₀ * ((t - (x : ℝ)) ^ 2 / η ^ 2) := mul_le_mul_of_nonneg_left h1η hC₀_nonneg
        _ = (C₀ / η ^ 2) * (t - (x : ℝ)) ^ 2 :=
            (mul_div_assoc C₀ ((t - (x : ℝ)) ^ 2) (η ^ 2)).symm.trans
              (mul_div_right_comm C₀ ((t - (x : ℝ)) ^ 2) (η ^ 2))
    have h2 : |d₁| * |t - (x : ℝ)| ≤ (C₀ / η) * (t - (x : ℝ)) ^ 2 := by
      calc
        |d₁| * |t - (x : ℝ)| ≤ C₀ * ((t - (x : ℝ)) ^ 2 / η) :=
          mul_le_mul hd1_le h1η' (abs_nonneg _) hC₀_nonneg
        _ = (C₀ / η) * (t - (x : ℝ)) ^ 2 :=
            (mul_div_assoc C₀ ((t - (x : ℝ)) ^ 2) η).symm.trans
              (mul_div_right_comm C₀ ((t - (x : ℝ)) ^ 2) η)
    have h3 : (2 * ‖f‖ + |d₂| / 2) * (t - (x : ℝ)) ^ 2 ≤ C₀ * (t - (x : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hd2_le (sq_nonneg _)
    have hnum : |f ⟨t, ht⟩ - f x - d₁ * (t - (x : ℝ)) - d₂ / 2 * (t - (x : ℝ)) ^ 2| ≤
        (C₀ / η ^ 2 + C₀ / η + C₀) * (t - (x : ℝ)) ^ 2 := by
      linarith
    have hden_pos : 0 < (t - (x : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    rw [abs_div, abs_of_pos hden_pos]
    exact ((div_le_iff₀ hden_pos).mpr hnum).trans (le_max_right _ _)

private lemma tendsto_patelOpEval_remainder_sq_zero (f : ContinuousMap.QuadWeightedSpace)
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0)) {x : Set.Ici (0 : ℝ)} {d₁ d₂ : ℝ}
    (hf : Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      patelOpEval (β n) (n + 1) (fun t ↦ peanoRemainder f x d₁ d₂ t ^ 2) (x : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨R, hR0, hR⟩ := exists_peano_remainder_bound f hf
  have hμ2_lim := tendsto_central_two_zero_of_tendsto_beta hβ0 hβ1 hβ_lim x.2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhds_nhds.mp hf)
    (Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (half_pos hε))
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ε / 2 + (R ^ 2 / δ ^ 2) *
        patelOpEval (β n) (n + 1) (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ)) atTop (𝓝 (ε / 2)) := by
    simpa using tendsto_const_nhds.add (hμ2_lim.const_mul (R ^ 2 / δ ^ 2))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_rhs) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ patelOpEval (β n) (n + 1) (fun t ↦ peanoRemainder f x d₁ d₂ t ^ 2) (x : ℝ) :=
    patelOpEval_nonneg x.2 (hβ0 n) (hβ1 n).le fun _ _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hs_r2 : Summable fun k : ℕ ↦
      patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
        peanoRemainder f x d₁ d₂ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 :=
    summable_patelOpEval_of_quadBounded x.2 (hβ0 n) (hβ1 n)
      (f := fun t ↦ peanoRemainder f x d₁ d₂ t ^ 2) (M := R ^ 2) fun t ht ↦ by
        rw [abs_of_nonneg (sq_nonneg (peanoRemainder f x d₁ d₂ t))]
        have hr1 := pow_le_pow_left₀ (abs_nonneg _) (hR t ht) 2
        rw [sq_abs] at hr1
        nlinarith [sq_nonneg R, sq_nonneg t]
  have hs_1 : Summable fun k : ℕ ↦
      patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k * (1 : ℝ) :=
    (summable_patelWeight (((n + 1 : ℕ) : ℝ) * (x : ℝ)) (hβ0 n) (hβ1 n)).congr fun _ ↦
      (mul_one _).symm
  have hs_d2 := summable_patelOpEval_sub_sq (x := (x : ℝ)) (n + 1) x.2 (hβ0 n) (hβ1 n)
  have hs_dom : Summable fun k : ℕ ↦
      patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
        (ε / 2 + (R ^ 2 / δ ^ 2) * (((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - (x : ℝ)) ^ 2) := by
    refine ((hs_1.mul_left (ε / 2)).add (hs_d2.mul_left (R ^ 2 / δ ^ 2))).congr fun k ↦ ?_
    ring
  have hstep1 : patelOpEval (β n) (n + 1) (fun t ↦ peanoRemainder f x d₁ d₂ t ^ 2) (x : ℝ) ≤
      patelOpEval (β n) (n + 1)
        (fun t ↦ ε / 2 + (R ^ 2 / δ ^ 2) * (t - (x : ℝ)) ^ 2) (x : ℝ) := by
    refine patelOpEval_mono x.2 (hβ0 n) (hβ1 n).le hs_r2 hs_dom fun t ht ↦ ?_
    by_cases htx : |t - (x : ℝ)| < δ
    · have hdist : dist (⟨t, ht⟩ : Set.Ici (0 : ℝ)) x < δ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using htx
      have hlt := hδ hdist
      rw [Real.dist_eq, sub_zero, ← peanoRemainder_of_nonneg f x d₁ d₂ ht] at hlt
      have hsq : peanoRemainder f x d₁ d₂ t ^ 2 ≤ ε / 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
        rw [sq_abs, Real.sq_sqrt (half_pos hε).le] at h1
        exact h1
      have hpos2 : 0 ≤ (R ^ 2 / δ ^ 2) * (t - (x : ℝ)) ^ 2 := by positivity
      linarith
    · push Not at htx
      have h1 : 1 ≤ (t - (x : ℝ)) ^ 2 / δ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hδ_pos), ← sq_abs (t - (x : ℝ))]
        exact pow_le_pow_left₀ hδ_pos.le htx 2
      have hr1 := pow_le_pow_left₀ (abs_nonneg _) (hR t ht) 2
      rw [sq_abs] at hr1
      have h2 : R ^ 2 ≤ (R ^ 2 / δ ^ 2) * (t - (x : ℝ)) ^ 2 := by
        calc
          R ^ 2 = R ^ 2 * 1 := (mul_one _).symm
          _ ≤ R ^ 2 * ((t - (x : ℝ)) ^ 2 / δ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
          _ = (R ^ 2 / δ ^ 2) * (t - (x : ℝ)) ^ 2 :=
              (mul_div_assoc (R ^ 2) ((t - (x : ℝ)) ^ 2) (δ ^ 2)).symm.trans
                (mul_div_right_comm (R ^ 2) ((t - (x : ℝ)) ^ 2) (δ ^ 2))
      linarith [half_pos hε]
  have hstep2 : patelOpEval (β n) (n + 1)
      (fun t ↦ ε / 2 + (R ^ 2 / δ ^ 2) * (t - (x : ℝ)) ^ 2) (x : ℝ) =
      ε / 2 + (R ^ 2 / δ ^ 2) *
        patelOpEval (β n) (n + 1) (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ) := by
    have hs1' := summable_patelOpEval_smul (c := ε / 2) (fun _ ↦ (1 : ℝ)) hs_1
    have hsd2' := summable_patelOpEval_smul (c := R ^ 2 / δ ^ 2) (fun t ↦ (t - (x : ℝ)) ^ 2) hs_d2
    have hsplit : patelOpEval (β n) (n + 1)
        (fun t ↦ ε / 2 + (R ^ 2 / δ ^ 2) * (t - (x : ℝ)) ^ 2) (x : ℝ) =
        patelOpEval (β n) (n + 1) (fun _ ↦ (ε / 2) * 1) (x : ℝ) +
          patelOpEval (β n) (n + 1)
            (fun t ↦ (R ^ 2 / δ ^ 2) * (t - (x : ℝ)) ^ 2) (x : ℝ) := by
      rw [patelOpEval_def, patelOpEval_def, patelOpEval_def, ← Summable.tsum_add hs1' hsd2']
      congr 1; funext k; ring
    rw [hsplit,
      patelOpEval_smul (c := ε / 2) (f := fun _ ↦ (1 : ℝ)),
      patelOpEval_one (n + 1) x.2 (hβ0 n) (hβ1 n),
      patelOpEval_smul (c := R ^ 2 / δ ^ 2) (f := fun t ↦ (t - (x : ℝ)) ^ 2),
      mul_one]
  have hmono : patelOpEval (β n) (n + 1) (fun t ↦ peanoRemainder f x d₁ d₂ t ^ 2) (x : ℝ) ≤
      ε / 2 + (R ^ 2 / δ ^ 2) *
        patelOpEval (β n) (n + 1) (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ) :=
    hstep1.trans_eq hstep2
  have hNn := hN n hn
  rw [Real.dist_eq] at hNn
  linarith [(le_abs_self _).trans_lt hNn]

/-- **Theorem 6 (Section 4.4, general Voronovskaya asymptotic formula)**: for
`f ∈ C_{x^2}[0, ∞)` twice differentiable at `x ≥ 0` with first derivative `d₁` and second
derivative `d₂`, if `0 ≤ β_n < 1` and `n * β_n → ℓ`, then
`lim_{n → ∞} n (P_{n+1}^{[β_n]}(f, x) - f(x)) = ℓ x d₁ + (x / 2) d₂`. -/
theorem tendsto_patelOpEval_voronovskaya_of_tendsto_mul (f : ContinuousMap.QuadWeightedSpace)
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) {ℓ : ℝ}
    (hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 ℓ))
    {x : Set.Ici (0 : ℝ)} {d₁ d₂ : ℝ}
    (hf : Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (patelOpIci (β n) (n + 1) f x - f x))
      atTop (𝓝 (ℓ * (x : ℝ) * d₁ + (x : ℝ) / 2 * d₂)) := by
  have hβ_lim := tendsto_beta_zero_of_tendsto_mul hnβ
  have hn1β := tendsto_add_one_mul_beta hnβ hβ_lim
  have h1β_lim := tendsto_one_sub_beta_one hβ_lim
  have hinv_lim := tendsto_inv_nat_add_one_zero
  obtain ⟨R, hR0, hR⟩ := exists_peano_remainder_bound f hf
  have hr_eq : ∀ {t : ℝ}, 0 ≤ t →
      f ⟨max t 0, le_max_right t 0⟩ - f x =
        d₁ * (t - (x : ℝ)) + (d₂ / 2) * (t - (x : ℝ)) ^ 2 +
          peanoRemainder f x d₁ d₂ t * (t - (x : ℝ)) ^ 2 := by
    intro t ht
    have hmax : (⟨max t 0, le_max_right t 0⟩ : Set.Ici (0 : ℝ)) = ⟨t, ht⟩ :=
      Subtype.ext (max_eq_left ht)
    rw [hmax, peanoRemainder_of_nonneg f x d₁ d₂ ht]
    by_cases htx : t = (x : ℝ)
    · simp [htx]
    · simp only [htx, ↓reduceIte]
      have hne : t - (x : ℝ) ≠ 0 := sub_ne_zero.mpr htx
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
      ring
  have hr2_lim := tendsto_patelOpEval_remainder_sq_zero f hβ0 hβ1 hβ_lim hf
  have hrem_lim : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * patelOpEval (β n) (n + 1)
        (fun t ↦ peanoRemainder f x d₁ d₂ t * (t - (x : ℝ)) ^ 2) (x : ℝ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h4_lim := tendsto_sq_mul_central_fourth_of_tendsto_mul hβ0 hβ1 hnβ x.2
    have hprod_lim : Tendsto (fun n : ℕ ↦
        Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 *
          patelOpEval (β n) (n + 1) (fun t ↦ (t - (x : ℝ)) ^ 4) (x : ℝ)) *
        Real.sqrt (patelOpEval (β n) (n + 1)
          (fun t ↦ peanoRemainder f x d₁ d₂ t ^ 2) (x : ℝ))) atTop (𝓝 0) := by
      have h := (h4_lim.sqrt).mul (hr2_lim.sqrt)
      rw [Real.sqrt_zero, mul_zero] at h
      exact h
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hprod_lim
    have h4_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 *
        patelOpEval (β n) (n + 1) (fun t ↦ (t - (x : ℝ)) ^ 4) (x : ℝ) :=
      mul_nonneg (sq_nonneg _)
        (patelOpEval_nonneg x.2 (hβ0 n) (hβ1 n).le fun t _ ↦ by
          have : (t - (x : ℝ)) ^ 4 = ((t - (x : ℝ)) ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
      ← Real.sqrt_mul h4_nn]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]
    have hs_r2 : Summable fun k : ℕ ↦
        patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
          peanoRemainder f x d₁ d₂ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 :=
      summable_patelOpEval_of_quadBounded x.2 (hβ0 n) (hβ1 n)
        (f := fun t ↦ peanoRemainder f x d₁ d₂ t ^ 2) (M := R ^ 2) fun t ht ↦ by
          rw [abs_of_nonneg (sq_nonneg (peanoRemainder f x d₁ d₂ t))]
          have hr1 := pow_le_pow_left₀ (abs_nonneg _) (hR t ht) 2
          rw [sq_abs] at hr1
          nlinarith [sq_nonneg R, sq_nonneg t]
    have hs_d4 : Summable fun k : ℕ ↦
        patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
          ((((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - (x : ℝ)) ^ 2) ^ 2 := by
      refine (summable_patelOpEval_sub_fourth (x := (x : ℝ)) (n + 1) x.2 (hβ0 n) (hβ1 n)).congr
        fun k ↦ ?_
      ring
    have hcs := patelOpEval_mul_sq_le
      (u := fun t ↦ peanoRemainder f x d₁ d₂ t) (v := fun t ↦ (t - (x : ℝ)) ^ 2)
      (n + 1) x.2 (hβ0 n) (hβ1 n) hs_r2 hs_d4
    have hpow4 : patelOpEval (β n) (n + 1) (fun t ↦ ((t - (x : ℝ)) ^ 2) ^ 2) (x : ℝ) =
        patelOpEval (β n) (n + 1) (fun t ↦ (t - (x : ℝ)) ^ 4) (x : ℝ) := by
      rw [patelOpEval_def, patelOpEval_def]
      congr 1; funext k; ring
    have hcs' :
        patelOpEval (β n) (n + 1)
          (fun t ↦ peanoRemainder f x d₁ d₂ t * (t - (x : ℝ)) ^ 2) (x : ℝ) ^ 2 ≤
        patelOpEval (β n) (n + 1) (fun t ↦ peanoRemainder f x d₁ d₂ t ^ 2) (x : ℝ) *
          patelOpEval (β n) (n + 1) (fun t ↦ (t - (x : ℝ)) ^ 4) (x : ℝ) := by
      rw [← hpow4]
      exact hcs
    calc
      ((n + 1 : ℕ) : ℝ) ^ 2 *
          |patelOpEval (β n) (n + 1)
            (fun t ↦ peanoRemainder f x d₁ d₂ t * (t - (x : ℝ)) ^ 2) (x : ℝ)| ^ 2
        = ((n + 1 : ℕ) : ℝ) ^ 2 *
            patelOpEval (β n) (n + 1)
              (fun t ↦ peanoRemainder f x d₁ d₂ t * (t - (x : ℝ)) ^ 2) (x : ℝ) ^ 2 := by
          rw [sq_abs]
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 *
            (patelOpEval (β n) (n + 1) (fun t ↦ peanoRemainder f x d₁ d₂ t ^ 2) (x : ℝ) *
              patelOpEval (β n) (n + 1) (fun t ↦ (t - (x : ℝ)) ^ 4) (x : ℝ)) :=
          mul_le_mul_of_nonneg_left hcs' (sq_nonneg ((n + 1 : ℕ) : ℝ))
      _ = ((n + 1 : ℕ) : ℝ) ^ 2 *
            patelOpEval (β n) (n + 1) (fun t ↦ (t - (x : ℝ)) ^ 4) (x : ℝ) *
            patelOpEval (β n) (n + 1) (fun t ↦ peanoRemainder f x d₁ d₂ t ^ 2) (x : ℝ) := by
          rw [mul_assoc, mul_comm
            (patelOpEval (β n) (n + 1) (fun t ↦ peanoRemainder f x d₁ d₂ t ^ 2) (x : ℝ))]
  have hterm1_lim : Tendsto (fun n : ℕ ↦
      d₁ * (((n + 1 : ℕ) : ℝ) * patelOpEval (β n) (n + 1) (fun t ↦ t - (x : ℝ)) (x : ℝ)))
      atTop (𝓝 (ℓ * (x : ℝ) * d₁)) := by
    have h1 : Tendsto (fun n : ℕ ↦
        (x : ℝ) * (((n + 1 : ℕ) : ℝ) * β n) / (1 - β n) + β n / (1 - β n) ^ 2)
        atTop (𝓝 (ℓ * (x : ℝ))) := by
      have hA := ((hn1β.const_mul (x : ℝ)).div h1β_lim one_ne_zero)
      have hB := hβ_lim.div (h1β_lim.pow 2) (by norm_num)
      have hAB := hA.add hB
      have hlim_eq : (x : ℝ) * ℓ / 1 + 0 / 1 ^ 2 = ℓ * (x : ℝ) := by ring
      rwa [hlim_eq] at hAB
    have h2 := h1.const_mul d₁
    rw [show d₁ * (ℓ * (x : ℝ)) = ℓ * (x : ℝ) * d₁ by ring] at h2
    refine h2.congr fun n ↦ ?_
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1β_ne : 1 - β n ≠ 0 := sub_ne_zero.mpr (hβ1 n).ne'
    rw [patelOpEval_central_one (by omega) x.2 (hβ0 n) (hβ1 n)]
    congr 1
    field_simp [hn1_pos.ne', h1β_ne]
  have hterm2_lim : Tendsto (fun n : ℕ ↦
      (d₂ / 2) * (((n + 1 : ℕ) : ℝ) *
        patelOpEval (β n) (n + 1) (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ)))
      atTop (𝓝 ((x : ℝ) / 2 * d₂)) := by
    have hA : Tendsto (fun n : ℕ ↦
        (x : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) * β n) * β n / (1 - β n) ^ 2) atTop (𝓝 0) := by
      have h := (((hn1β.const_mul ((x : ℝ) ^ 2)).mul hβ_lim).div (h1β_lim.pow 2) (by norm_num))
      simp only [mul_zero, one_pow, zero_div] at h
      exact h
    have hB : Tendsto (fun n : ℕ ↦
        (x : ℝ) * (1 + 2 * (β n) ^ 2) / (1 - β n) ^ 3) atTop (𝓝 (x : ℝ)) := by
      have hpoly : Tendsto (fun n : ℕ ↦ 1 + 2 * (β n) ^ 2) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add ((hβ_lim.pow 2).const_mul 2)
      have h := (hpoly.const_mul (x : ℝ)).div (h1β_lim.pow 3) (by norm_num)
      simp only [mul_one, one_pow, div_one] at h
      exact h
    have hC : Tendsto (fun n : ℕ ↦
        β n * (1 + 2 * β n) * (((n + 1 : ℕ) : ℝ))⁻¹ / (1 - β n) ^ 4) atTop (𝓝 0) := by
      have hpoly : Tendsto (fun n : ℕ ↦ 1 + 2 * β n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (hβ_lim.const_mul 2)
      have h := ((hβ_lim.mul hpoly).mul hinv_lim).div (h1β_lim.pow 4) (by norm_num)
      simp only [zero_mul, one_pow, zero_div] at h
      exact h
    have hABC := (hA.add hB).add hC
    rw [zero_add, add_zero] at hABC
    have h2 := hABC.const_mul (d₂ / 2)
    rw [show d₂ / 2 * (x : ℝ) = (x : ℝ) / 2 * d₂ by ring] at h2
    refine h2.congr fun n ↦ ?_
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1β_ne : 1 - β n ≠ 0 := sub_ne_zero.mpr (hβ1 n).ne'
    rw [patelOpEval_central_two (by omega) x.2 (hβ0 n) (hβ1 n)]
    congr 1
    field_simp [hn1_pos.ne', h1β_ne]
  have hn1_lim : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * (patelOpIci (β n) (n + 1) f x - f x))
      atTop (𝓝 (ℓ * (x : ℝ) * d₁ + (x : ℝ) / 2 * d₂)) := by
    have hsum := (hterm1_lim.add hterm2_lim).add hrem_lim
    rw [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    have h1 : patelOpEval (β n) (n + 1) (fun _ ↦ f x) (x : ℝ) = f x := by
      rw [show (fun _ : ℝ ↦ f x) = fun _ : ℝ ↦ f x * 1 by funext _; ring,
        patelOpEval_smul (c := f x) (f := fun _ ↦ (1 : ℝ)),
        patelOpEval_one (n + 1) x.2 (hβ0 n) (hβ1 n), mul_one]
    have hs_f : Summable fun k : ℕ ↦
        patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
          f ⟨max ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) 0, le_max_right _ 0⟩ :=
      summable_patelOpEval_of_quadBounded x.2 (hβ0 n) (hβ1 n)
        (f := fun t ↦ f ⟨max t 0, le_max_right t 0⟩) (M := ‖f‖) fun t ht ↦ by
          simpa [max_eq_left ht] using f.abs_apply_le_norm_mul ⟨t, ht⟩
    have hs_c : Summable fun k : ℕ ↦
        patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k * f x :=
      (summable_patelWeight (((n + 1 : ℕ) : ℝ) * (x : ℝ)) (hβ0 n) (hβ1 n)).mul_right (f x)
    have hs_d1 : Summable fun k : ℕ ↦
        patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
          (((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - (x : ℝ)) :=
      summable_patelOpEval_of_quadBounded x.2 (hβ0 n) (hβ1 n)
        (f := fun t ↦ t - (x : ℝ)) (M := 1 + (x : ℝ)) fun t ht ↦ by
          have htri : |t - (x : ℝ)| ≤ t + (x : ℝ) := by
            have h := abs_sub t (x : ℝ)
            rwa [abs_of_nonneg ht, abs_of_nonneg x.2] at h
          have ht_le : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
          nlinarith [x.2, sq_nonneg t, mul_nonneg x.2 (sq_nonneg t)]
    have hs_d2 := summable_patelOpEval_sub_sq (x := (x : ℝ)) (n + 1) x.2 (hβ0 n) (hβ1 n)
    have hs_rem : Summable fun k : ℕ ↦
        patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
          (peanoRemainder f x d₁ d₂ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            (((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - (x : ℝ)) ^ 2) := by
      refine (hs_d2.mul_left R).of_norm_bounded fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (patelWeight_nonneg (hβ0 n) (hβ1 n).le
          (mul_nonneg (Nat.cast_nonneg _) x.2) k),
        abs_mul, abs_of_nonneg (sq_nonneg (((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - (x : ℝ)))]
      have hRk := hR ((k : ℝ) / ((n + 1 : ℕ) : ℝ))
        (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _))
      calc
        patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
            (|peanoRemainder f x d₁ d₂ ((k : ℝ) / ((n + 1 : ℕ) : ℝ))| *
              (((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - (x : ℝ)) ^ 2)
          ≤ patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
              (R * (((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - (x : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRk (sq_nonneg _))
              (patelWeight_nonneg (hβ0 n) (hβ1 n).le (mul_nonneg (Nat.cast_nonneg _) x.2) k)
        _ = R * (patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
              (((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - (x : ℝ)) ^ 2) := by ring
    have hsplit : patelOpIci (β n) (n + 1) f x - f x =
        d₁ * patelOpEval (β n) (n + 1) (fun t ↦ t - (x : ℝ)) (x : ℝ) +
          (d₂ / 2) * patelOpEval (β n) (n + 1) (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ) +
          patelOpEval (β n) (n + 1)
            (fun t ↦ peanoRemainder f x d₁ d₂ t * (t - (x : ℝ)) ^ 2) (x : ℝ) := by
      have hsub_op := patelOpEval_sub (f := fun t ↦ f ⟨max t 0, le_max_right t 0⟩)
        (g := fun _ ↦ f x) hs_f hs_c
      rw [patelOpIci_eq_patelOpEval, ← h1, ← hsub_op]
      have hlin : patelOpEval (β n) (n + 1)
          (fun t ↦ f ⟨max t 0, le_max_right t 0⟩ - f x) (x : ℝ) =
          patelOpEval (β n) (n + 1)
            (fun t ↦ (d₁ * (t - (x : ℝ)) + (d₂ / 2) * (t - (x : ℝ)) ^ 2) +
              peanoRemainder f x d₁ d₂ t * (t - (x : ℝ)) ^ 2) (x : ℝ) := by
        rw [patelOpEval_def, patelOpEval_def]
        congr 1; funext k
        rw [hr_eq (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _))]
      have hs1' := summable_patelOpEval_smul (c := d₁) (fun t ↦ t - (x : ℝ)) hs_d1
      have hs2' := summable_patelOpEval_smul (c := d₂ / 2) (fun t ↦ (t - (x : ℝ)) ^ 2) hs_d2
      rw [hlin,
        patelOpEval_add
          (f := fun t ↦ d₁ * (t - (x : ℝ)) + (d₂ / 2) * (t - (x : ℝ)) ^ 2)
          (g := fun t ↦ peanoRemainder f x d₁ d₂ t * (t - (x : ℝ)) ^ 2)
          ((hs1'.add hs2').congr fun _ ↦ (mul_add _ _ _).symm) hs_rem,
        patelOpEval_add
          (f := fun t ↦ d₁ * (t - (x : ℝ)))
          (g := fun t ↦ (d₂ / 2) * (t - (x : ℝ)) ^ 2)
          hs1' hs2',
        patelOpEval_smul (c := d₁) (f := fun t ↦ t - (x : ℝ)),
        patelOpEval_smul (c := d₂ / 2) (f := fun t ↦ (t - (x : ℝ)) ^ 2)]
    rw [hsplit]; ring
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv_lim
    refine h1.congr fun n ↦ ?_
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn1_ne]
    ring
  have hfinal := hratio.mul hn1_lim
  rw [one_mul] at hfinal
  refine hfinal.congr fun n ↦ ?_
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn1_ne]

/-- **Theorem 6 (Section 4.4, classical Voronovskaya asymptotic formula)**: when `0 ≤ β_n < 1` and
`n * β_n → 0`, `lim_{n → ∞} n (P_{n+1}^{[β_n]}(f, x) - f(x)) = (x / 2) d₂`. -/
theorem tendsto_patelOpEval_voronovskaya (f : ContinuousMap.QuadWeightedSpace)
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1)
    (hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 0))
    {x : Set.Ici (0 : ℝ)} {d₁ d₂ : ℝ}
    (hf : Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (patelOpIci (β n) (n + 1) f x - f x))
      atTop (𝓝 ((x : ℝ) / 2 * d₂)) := by
  simpa using tendsto_patelOpEval_voronovskaya_of_tendsto_mul f hβ0 hβ1 hnβ hf

/-- Compiling counterexample showing that assuming only `0 ≤ β_n < 1` and `lim_n β_n = 0` in
Theorem 6 (Section 4.4) does not yield `lim_n n (P_{n+1}^{[β_n]}(f, x) - f(x)) = (x / 2) f''(x)`
for `x > 0`: for `f(t) = t`, `x = 1`, and `β_n = 1 / (n + 2)`, `β_n → 0` yet
`n (P_{n+1}^{[β_n]}(f, 1) - f(1)) → 1 ≠ 0`. -/
theorem voronovskaya_beta_tendsto_zero_counterexample :
    let β : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let x : Set.Ici (0 : ℝ) := ⟨1, zero_le_one⟩
    (∀ n, 0 ≤ β n ∧ β n < 1) ∧
      Tendsto β atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (patelOpIci (β n) (n + 1)
        ContinuousMap.QuadWeightedSpace.id x - ContinuousMap.QuadWeightedSpace.id x))
        atTop (𝓝 1) ∧
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * (patelOpIci (β n) (n + 1)
        ContinuousMap.QuadWeightedSpace.id x - ContinuousMap.QuadWeightedSpace.id x))
        atTop (𝓝 0) := by
  dsimp only
  let β : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let x : Set.Ici (0 : ℝ) := ⟨1, zero_le_one⟩
  have hβ_bounds : ∀ n, 0 ≤ β n ∧ β n < 1 := fun n ↦ by
    dsimp [β]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hβ_lim : Tendsto β atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hden
  have hnβ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ ↦ 1 - 2 * β n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hβ_lim.const_mul 2)
    refine h2.congr fun n ↦ ?_
    dsimp [β]
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hf_peano : Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else (ContinuousMap.QuadWeightedSpace.id t - ContinuousMap.QuadWeightedSpace.id x -
        1 * ((t : ℝ) - x) - 0 / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2) (𝓝 x) (𝓝 0) := by
    have hzero : (fun t : Set.Ici (0 : ℝ) ↦
        if (t : ℝ) = x then 0
        else (ContinuousMap.QuadWeightedSpace.id t - ContinuousMap.QuadWeightedSpace.id x -
          1 * ((t : ℝ) - x) - 0 / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2) = fun _ ↦ 0 := by
      ext t
      simp only [ContinuousMap.QuadWeightedSpace.id_apply]
      split_ifs <;> ring
    rw [hzero]
    exact tendsto_const_nhds
  have hlim1 := tendsto_patelOpEval_voronovskaya_of_tendsto_mul
    ContinuousMap.QuadWeightedSpace.id (fun n ↦ (hβ_bounds n).1) (fun n ↦ (hβ_bounds n).2)
    hnβ_lim hf_peano
  have hval : (1 : ℝ) * (x : ℝ) * 1 + (x : ℝ) / 2 * 0 = 1 := by dsimp [x]; ring
  rw [hval] at hlim1
  refine ⟨hβ_bounds, hβ_lim, hlim1, fun hlim0 ↦ ?_⟩
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

end Papers.arxiv_1904_08635
