module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Alexey Glazyrin, Ryan
   Matzke, Josiah Park, Oleksandr Vlasiuk, "Energy on spheres and discreteness of minimizing
   measures", arXiv:1908.10354 (v1), https://arxiv.org/abs/1908.10354, DOI:
   https://doi.org/10.1016/j.jfa.2021.108995. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_1908_10354.VandermondeKernel

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import PaperLib.Geometry.Sphere.Cap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Great-Circle Kernel Indefiniteness for the $p$-Frame Energy

This module develops the finite-configuration great-circle construction used to rule out interior
points of minimizing measures for the $p$-frame kernel $|t|^p$ on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` when $p \in (0, \infty) \setminus 2\mathbb{N}$,
together with the FitzGerald–Horn lower bound on the configuration cardinality required to witness
indefiniteness.

Building on the alternating Vandermonde kernel and Pólya–Szegő sine-coefficient nonvanishing from
`Papers.arxiv_1908_10354.VandermondeKernel`, evaluating the $p$-frame quadratic form on $2k + 1$
equally spaced points at angular step $\varepsilon$ around a unit vector $z$ on the great circle
toward an orthogonal unit vector $y$, together with $y$ itself, yields a diagonal block of order
$O(\varepsilon^{4k})$ and a cross term $b_p \varepsilon^p + O(\varepsilon^{p + 2})$. Hence
whenever $p \in (0, \infty) \setminus 2\mathbb{N}$ and $2k > p$, the quadratic form attains
strictly negative values for all sufficiently small $\varepsilon > 0$. Conversely, by the
FitzGerald–Horn theorem on entrywise Hadamard powers, the $p$-frame Gram matrix of any $N$ unit
vectors is positive semidefinite whenever $N - 2 \le p / 2$.

## Main declarations

* `Papers.arxiv_1908_10354.exists_cos_rpow_vandermonde_bound`,
  `Papers.arxiv_1908_10354.exists_sin_rpow_vandermonde_asymp`: asymptotic cancellation estimates
  $O(\varepsilon^{4k})$ for the cosine block and $b_p \varepsilon^p + O(\varepsilon^{p + 2})$ for
  the sine cross term.
* `Papers.arxiv_1908_10354.exists_neg_pFrame_quadForm_greatCircle`: existence of a finite
  great-circle configuration near $z$ plus an orthogonal point $y$ with strictly negative $p$-frame
  quadratic form for every $p \in (0, \infty) \setminus 2\mathbb{N}$.
* `Papers.arxiv_1908_10354.posSemidef_pFrame_gram_of_card_le`: positive semidefiniteness of the
  $N \times N$ $p$-frame Gram matrix when $0 \le p$ and $N - 2 \le p / 2$, via the FitzGerald–Horn
  theorem.

## Source correspondence

Coverage of `arXiv:1908.10354v1` (Section 4):
- Eq. `(4.6)`: `Papers.arxiv_1908_10354.exists_cos_rpow_vandermonde_bound`.
- Eqs. `(4.7)`–`(4.8)`:
  `Papers.arxiv_1908_10354.exists_sin_rpow_vandermonde_asymp`.
- Eq. `(4.5)` (indefiniteness step of Proposition 4.2):
  `Papers.arxiv_1908_10354.exists_neg_pFrame_quadForm_greatCircle`.
- FitzGerald–Horn remark (Section 4):
  `Papers.arxiv_1908_10354.posSemidef_pFrame_gram_of_card_le`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace Matrix BigOperators Topology

namespace Papers.arxiv_1908_10354

/-! ### 1. Cosine and sine asymptotic cancellation estimates -/

section AsymptoticEstimates

private lemma sum_vandermonde_sub_pow_eq_zero {k n : ℕ} (hn : n < 4 * k) :
    ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
      vandermondeKernelVec k i * vandermondeKernelVec k j *
        (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ n = 0 := by
  have hexp (i j : Fin (2 * k + 1)) :
      vandermondeKernelVec k i * vandermondeKernelVec k j *
        (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ n =
      ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : ℝ) * (-1 : ℝ) ^ (n - l)) *
          ((((i : ℕ) : ℝ) ^ l * vandermondeKernelVec k i) *
            (((j : ℕ) : ℝ) ^ (n - l) * vandermondeKernelVec k j)) := by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show (-((j : ℕ) : ℝ)) ^ (n - l) = (-1 : ℝ) ^ (n - l) * ((j : ℕ) : ℝ) ^ (n - l) by
      rw [← mul_pow, neg_one_mul]]
    ring
  simp_rw [hexp]
  have hswap (i : Fin (2 * k + 1)) :
      ∑ j : Fin (2 * k + 1), ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : ℝ) * (-1 : ℝ) ^ (n - l)) *
            ((((i : ℕ) : ℝ) ^ l * vandermondeKernelVec k i) *
              (((j : ℕ) : ℝ) ^ (n - l) * vandermondeKernelVec k j)) =
      ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : ℝ) * (-1 : ℝ) ^ (n - l)) *
            ((((i : ℕ) : ℝ) ^ l * vandermondeKernelVec k i) *
              ∑ j : Fin (2 * k + 1), ((j : ℕ) : ℝ) ^ (n - l) * vandermondeKernelVec k j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hfac :
      ∑ i : Fin (2 * k + 1),
          ((n.choose l : ℝ) * (-1 : ℝ) ^ (n - l)) *
            ((((i : ℕ) : ℝ) ^ l * vandermondeKernelVec k i) *
              ∑ j : Fin (2 * k + 1), ((j : ℕ) : ℝ) ^ (n - l) * vandermondeKernelVec k j) =
        ((n.choose l : ℝ) * (-1 : ℝ) ^ (n - l)) *
          ((∑ i : Fin (2 * k + 1), ((i : ℕ) : ℝ) ^ l * vandermondeKernelVec k i) *
            ∑ j : Fin (2 * k + 1), ((j : ℕ) : ℝ) ^ (n - l) * vandermondeKernelVec k j) := by
    rw [Finset.sum_mul, Finset.mul_sum]
  rw [hfac]
  by_cases hlt : l < 2 * k
  · rw [sum_pow_mul_vandermondeKernelVec_eq_zero hlt, zero_mul, mul_zero]
  · rw [sum_pow_mul_vandermondeKernelVec_eq_zero (by omega : n - l < 2 * k), mul_zero, mul_zero]

private lemma exists_cos_rpow_taylor_bound (p : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (c : ℕ → ℝ) (M : ℝ), 0 ≤ M ∧ ∀ t ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4),
      |(Real.cos t) ^ p - ∑ m ∈ Finset.range N, c m * t ^ m| ≤ M * |t| ^ N := by
  let f : ℝ → ℝ := fun t ↦ (Real.cos t) ^ p
  let s : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let I : Set ℝ := Set.Icc (-(Real.pi / 4)) (Real.pi / 4)
  have hI_sub : I ⊆ s := fun t ht ↦
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  have hf_smooth : ContDiffOn ℝ ⊤ f s := by
    let g : ℝ → ℝ := fun t ↦ Real.exp (p * Real.log (Real.cos t))
    have hg : ContDiffOn ℝ ⊤ g s := fun t ht ↦ by
      have hcos_ne : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ht).ne'
      have hlog : ContDiffAt ℝ ⊤ (fun u ↦ Real.log (Real.cos u)) t :=
        (Real.contDiffAt_log.mpr hcos_ne).comp t Real.contDiff_cos.contDiffAt
      exact (Real.contDiff_exp.contDiffAt.comp t (contDiffAt_const.mul hlog)).contDiffWithinAt
    refine hg.congr fun t ht ↦ ?_
    simp only [f, g, Real.rpow_def_of_pos (Real.cos_pos_of_mem_Ioo ht), mul_comm]
  have hf_cont : ContinuousOn (iteratedDeriv N f) I := by
    have hcont_s : ContinuousOn (iteratedDerivWithin N f s) s :=
      (hf_smooth.of_le le_top).continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn
    refine (hcont_s.mono hI_sub).congr fun t ht ↦ ?_
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioo (hI_sub ht)).symm
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  let c : ℕ → ℝ := fun m ↦ (m.factorial : ℝ)⁻¹ * iteratedDeriv m f 0
  let M : ℝ := max K 0 / (N.factorial : ℝ)
  refine ⟨c, M, div_nonneg (le_max_right K 0) (Nat.cast_nonneg _), fun t ht ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · have hsum0 : ∑ m ∈ Finset.range N, c m * (0 : ℝ) ^ m = f 0 := by
      have h0mem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · simp [c]
      · intro m _ hm0
        rw [zero_pow hm0, mul_zero]
      · intro hnot
        exact (hnot h0mem).elim
    rw [hsum0, sub_self, abs_zero, zero_pow (by omega : N ≠ 0), mul_zero]
  · have h0I : (0 : ℝ) ∈ I := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have huIcc_sub : Set.uIcc (0 : ℝ) t ⊆ I := Set.uIcc_subset_Icc h0I ht
    have hf_uIcc : ContDiffOn ℝ ((N - 1 : ℕ) + 1) f (Set.uIcc (0 : ℝ) t) := by
      rw [show ((N - 1 : ℕ) + 1 : WithTop ℕ∞) = (N : WithTop ℕ∞) by
        norm_cast; omega]
      exact (hf_smooth.mono (huIcc_sub.trans hI_sub)).of_le le_top
    obtain ⟨t', ht'_mem, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := 0) (x := t) (n := N - 1) ht0.symm hf_uIcc
    have hN1 : N - 1 + 1 = N := by omega
    have htaylor :
        taylorWithinEval f (N - 1) (Set.uIcc (0 : ℝ) t) 0 t =
          ∑ m ∈ Finset.range N, c m * t ^ m := by
      rw [taylor_within_apply, hN1]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h0_smooth : ContDiffAt ℝ m f 0 :=
        (hf_smooth.contDiffAt (isOpen_Ioo.mem_nhds (hI_sub h0I))).of_le le_top
      have hider : iteratedDerivWithin m f (Set.uIcc (0 : ℝ) t) 0 = iteratedDeriv m f 0 := by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc ht0.symm) h0_smooth
            Set.left_mem_uIcc]
      rw [hider, sub_zero, smul_eq_mul]
      simp only [c]
      ring
    rw [htaylor, hN1, sub_zero] at hrem
    change |f t - ∑ m ∈ Finset.range N, c m * t ^ m| ≤ M * |t| ^ N
    rw [hrem, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have ht'I : t' ∈ I := huIcc_sub (Set.uIoo_subset_uIcc_self ht'_mem)
    have hder_le : |iteratedDeriv N f t'| ≤ max K 0 :=
      (by simpa [Real.norm_eq_abs] using hK t' ht'I : |iteratedDeriv N f t'| ≤ K).trans
        (le_max_left K 0)
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    simp only [M, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hder_le (pow_nonneg (abs_nonneg t) N)) hfac_pos.le

/-- Cosine-block asymptotic cancellation: for `1 ≤ k` and any `p : ℝ`, the quadratic form of
`Papers.arxiv_1908_10354.vandermondeKernelVec k` against `|cos ((i - j) * ε)| ^ p` is
`O(ε ^ (4 * k))` as `ε → 0⁺`. -/
theorem exists_cos_rpow_vandermonde_bound {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      |∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        vandermondeKernelVec k i * vandermondeKernelVec k j *
          |Real.cos (((i : ℕ) - (j : ℕ) : ℝ) * ε)| ^ p| ≤ C * ε ^ (4 * k) := by
  obtain ⟨c, M, hM, hbound⟩ := exists_cos_rpow_taylor_bound p (N := 4 * k) (by omega)
  let v := vandermondeKernelVec k
  let P : ℝ → ℝ := fun t ↦ ∑ m ∈ Finset.range (4 * k), c m * t ^ m
  let ε₀ : ℝ := (Real.pi / 4) / (2 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hε₀ : 0 < ε₀ := by positivity
  let C : ℝ := ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
    |v i| * |v j| * M * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ^ (4 * k)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  have hpoly_zero :
      ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        v i * v j * P ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * ε) = 0 := by
    have hsplit (i j : Fin (2 * k + 1)) :
        v i * v j * P ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * ε) =
        ∑ m ∈ Finset.range (4 * k),
          (c m * ε ^ m) * (v i * v j * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ m) := by
      simp only [P, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow]; ring
    simp_rw [hsplit]
    have hswap (i : Fin (2 * k + 1)) :
        ∑ j : Fin (2 * k + 1), ∑ m ∈ Finset.range (4 * k),
            (c m * ε ^ m) * (v i * v j * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ m) =
        ∑ m ∈ Finset.range (4 * k), ∑ j : Fin (2 * k + 1),
            (c m * ε ^ m) * (v i * v j * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ m) := Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp_rw [← Finset.mul_sum]
    rw [sum_vandermonde_sub_pow_eq_zero (Finset.mem_range.mp hm), mul_zero]
  have hdiff :
      ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        v i * v j * |Real.cos (((i : ℕ) - (j : ℕ) : ℝ) * ε)| ^ p =
      ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        v i * v j * (|Real.cos ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * ε)| ^ p -
          P ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * ε)) := by
    rw [← sub_zero (∑ i : Fin (2 * k + 1), _), ← hpoly_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change |∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
    v i * v j * |Real.cos (((i : ℕ) - (j : ℕ) : ℝ) * ε)| ^ p| ≤ C * ε ^ (4 * k)
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        |v i * v j * (|Real.cos ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * ε)| ^ p -
          P ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * ε))|
        ≤ ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
            (|v i| * |v j| * M * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ^ (4 * k)) * ε ^ (4 * k) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          let t : ℝ := (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * ε
          have hij_le : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ 2 * (k : ℝ) := by
            have hi : ((i : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
            have hj : ((j : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
            rw [abs_le]
            constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ),
              Nat.cast_nonneg (α := ℝ) (j : ℕ)]
          have ht_abs : |t| ≤ Real.pi / 4 := by
            have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
            calc
              |t| = |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * ε := by rw [abs_mul, abs_of_pos hε.1]
              _ ≤ (2 * (k : ℝ)) * ε := mul_le_mul_of_nonneg_right hij_le hε.1.le
              _ ≤ (2 * (k : ℝ)) * ε₀ := mul_le_mul_of_nonneg_left hε.2.le h2k_pos.le
              _ = Real.pi / 4 := mul_div_cancel₀ (Real.pi / 4) h2k_pos.ne'
          have ht_mem : t ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) := abs_le.mp ht_abs
          have hcos_pos : 0 < Real.cos t :=
            Real.cos_pos_of_mem_Ioo
              ⟨by linarith [ht_mem.1, Real.pi_pos], by linarith [ht_mem.2, Real.pi_pos]⟩
          rw [abs_mul, abs_mul, abs_of_pos hcos_pos]
          calc
            |v i| * |v j| * |(Real.cos t) ^ p - P t|
                ≤ |v i| * |v j| * (M * |t| ^ (4 * k)) :=
                  mul_le_mul_of_nonneg_left (hbound t ht_mem) (by positivity)
            _ = (|v i| * |v j| * M * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ^ (4 * k)) * ε ^ (4 * k) := by
                  simp only [t, abs_mul, abs_of_pos hε.1, mul_pow]; ring
    _ = C * ε ^ (4 * k) := by simp_rw [← Finset.sum_mul]; rfl

private lemma abs_rpow_sub_one_le {p x : ℝ} (hp : 0 < p) (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x ≤ 1) :
    |x ^ p - 1| ≤ (p * max 1 ((1 / 2 : ℝ) ^ (p - 1))) * (1 - x) := by
  rcases eq_or_lt_of_le hx2 with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun s : ℝ ↦ s ^ p) (Set.Icc x 1) := fun s hs ↦
      (Real.continuousAt_rpow_const s p (Or.inl (by linarith [hs.1]))).continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo x 1, HasDerivAt (fun t : ℝ ↦ t ^ p) (p * s ^ (p - 1)) s :=
      fun s hs ↦ by
        simpa using Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inl (by linarith [hs.1]))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t ↦ p * t ^ (p - 1)) hlt hcont hderiv
    have hsub : 1 - x ^ p = p * c ^ (p - 1) * (1 - x) := by
      have hne : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [Real.one_rpow] at hslope
      have := (eq_div_iff hne).mp hslope
      linarith
    have hc_pos : 0 < c := by linarith [hc.1]
    have hc_pow_le : c ^ (p - 1) ≤ max 1 ((1 / 2 : ℝ) ^ (p - 1)) := by
      rcases le_or_gt 0 (p - 1) with hpm | hpm
      · exact (Real.rpow_le_one hc_pos.le hc.2.le hpm).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
          (by linarith [hc.1]) hpm.le).trans (le_max_right _ _)
    rw [abs_sub_comm, hsub, abs_of_nonneg (mul_nonneg (mul_nonneg hp.le
      (Real.rpow_nonneg hc_pos.le _)) (sub_nonneg.mpr hx2))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_pow_le hp.le)
      (sub_nonneg.mpr hx2)

private lemma abs_sin_rpow_sub_rpow_le {p u : ℝ} (hp : 0 < p) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |(Real.sin u) ^ p - u ^ p| ≤
      (p * max 1 ((1 / 2 : ℝ) ^ (p - 1)) / 6) * u ^ (p + 2) := by
  have hsin_gt : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu0
  have hsin_le : Real.sin u ≤ u := Real.sin_le hu0.le
  have hdiv_ge : 1 - u ^ 2 / 6 ≤ Real.sin u / u := by
    rw [le_div_iff₀ hu0]
    linarith [show (1 - u ^ 2 / 6) * u = u - u ^ 3 / 6 by ring]
  have hdiv_le : Real.sin u / u ≤ 1 := (div_le_one hu0).mpr hsin_le
  have hdiv_half : (1 / 2 : ℝ) ≤ Real.sin u / u := by
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith
    linarith
  have hfactor : (Real.sin u) ^ p - u ^ p = u ^ p * ((Real.sin u / u) ^ p - 1) := by
    rw [mul_sub, mul_one, ← Real.mul_rpow hu0.le (by linarith : 0 ≤ Real.sin u / u),
      mul_div_cancel₀ _ hu0.ne']
  rw [hfactor, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 p)]
  have hstep := abs_rpow_sub_one_le hp hdiv_half hdiv_le
  have h1sub : 1 - Real.sin u / u ≤ u ^ 2 / 6 := by linarith
  have hL_nn : 0 ≤ p * max 1 ((1 / 2 : ℝ) ^ (p - 1)) :=
    mul_nonneg hp.le (le_trans zero_le_one (le_max_left _ _))
  calc
    u ^ p * |(Real.sin u / u) ^ p - 1|
        ≤ u ^ p * ((p * max 1 ((1 / 2 : ℝ) ^ (p - 1))) * (u ^ 2 / 6)) :=
          mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left h1sub hL_nn))
            (Real.rpow_pos_of_pos hu0 p).le
    _ = (p * max 1 ((1 / 2 : ℝ) ^ (p - 1)) / 6) * (u ^ p * u ^ (2 : ℝ)) := by
          rw [Real.rpow_two]
          ring
    _ = (p * max 1 ((1 / 2 : ℝ) ^ (p - 1)) / 6) * u ^ (p + 2) := by
          rw [← Real.rpow_add hu0]

/-- Sine cross-term asymptotic expansion: for `1 ≤ k` and `0 < p`,
`∑ j : Fin (2 * k + 1), vandermondeKernelVec k j * |sin ((j - k) * ε)| ^ p` equals
`pFrameSineCoeff k p * ε ^ p + O(ε ^ (p + 2))` as `ε → 0⁺`. -/
theorem exists_sin_rpow_vandermonde_asymp {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      |(∑ j : Fin (2 * k + 1),
          vandermondeKernelVec k j * |Real.sin (((j : ℕ) - (k : ℝ)) * ε)| ^ p) -
        pFrameSineCoeff k p * ε ^ p| ≤ C * ε ^ (p + 2) := by
  let L : ℝ := p * max 1 ((1 / 2 : ℝ) ^ (p - 1)) / 6
  have hL : 0 ≤ L := div_nonneg
    (mul_nonneg hp.le (le_trans zero_le_one (le_max_left _ _))) (by norm_num)
  let ε₀ : ℝ := 1 / (k : ℝ)
  have hε₀ : 0 < ε₀ := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  let C : ℝ := ∑ j : Fin (2 * k + 1),
    |vandermondeKernelVec k j| * L * |(k : ℝ) - (j : ℕ)| ^ (p + 2)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  have hdiff :
      (∑ j : Fin (2 * k + 1),
          vandermondeKernelVec k j * |Real.sin (((j : ℕ) - (k : ℝ)) * ε)| ^ p) -
        pFrameSineCoeff k p * ε ^ p =
      ∑ j : Fin (2 * k + 1),
        vandermondeKernelVec k j *
          (|Real.sin (((j : ℕ) - (k : ℝ)) * ε)| ^ p - |(k : ℝ) - (j : ℕ)| ^ p * ε ^ p) := by
    rw [pFrameSineCoeff_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  calc
    |∑ j : Fin (2 * k + 1),
        vandermondeKernelVec k j *
          (|Real.sin (((j : ℕ) - (k : ℝ)) * ε)| ^ p - |(k : ℝ) - (j : ℕ)| ^ p * ε ^ p)|
        ≤ ∑ j : Fin (2 * k + 1),
            |vandermondeKernelVec k j *
              (|Real.sin (((j : ℕ) - (k : ℝ)) * ε)| ^ p - |(k : ℝ) - (j : ℕ)| ^ p * ε ^ p)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (2 * k + 1),
          (|vandermondeKernelVec k j| * L * |(k : ℝ) - (j : ℕ)| ^ (p + 2)) * ε ^ (p + 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          by_cases hjk : (j : ℕ) = k
          · simp [hjk, Real.zero_rpow hp.ne', Real.zero_rpow (by linarith : p + 2 ≠ 0)]
          · let u : ℝ := |(k : ℝ) - (j : ℕ)| * ε
            have hkj_pos : 0 < |(k : ℝ) - (j : ℕ)| := by
              rw [abs_pos, sub_ne_zero]
              intro heq
              exact hjk (by exact_mod_cast heq.symm)
            have hu0 : 0 < u := mul_pos hkj_pos hε.1
            have hkj_le : |(k : ℝ) - (j : ℕ)| ≤ (k : ℝ) := by
              have hj2k : ((j : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
                exact_mod_cast Nat.le_of_lt_succ j.isLt
              rw [abs_le]
              constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
            have hu1 : u ≤ 1 := by
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
              calc
                u ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hkj_le hε.1.le
                _ ≤ (k : ℝ) * ε₀ := mul_le_mul_of_nonneg_left hε.2.le hk_pos.le
                _ = 1 := mul_one_div_cancel hk_pos.ne'
            have hsin_eq : |Real.sin (((j : ℕ) - (k : ℝ)) * ε)| = Real.sin u := by
              have hsin_pos : 0 < Real.sin u :=
                Real.sin_pos_of_pos_of_lt_pi hu0
                  (lt_of_le_of_lt hu1 (by linarith [Real.two_le_pi]))
              rcases le_or_gt (k : ℝ) (j : ℕ) with hle | hlt
              · have hu_eq : ((j : ℕ) - (k : ℝ)) * ε = u := by
                  simp only [u, abs_of_nonpos (sub_nonpos.mpr hle)]
                  ring
                rw [hu_eq, abs_of_pos hsin_pos]
              · have hu_eq : ((j : ℕ) - (k : ℝ)) * ε = -u := by
                  simp only [u, abs_of_pos (sub_pos.mpr hlt)]
                  ring
                rw [hu_eq, Real.sin_neg, abs_neg, abs_of_pos hsin_pos]
            rw [hsin_eq, ← Real.mul_rpow (abs_nonneg _) hε.1.le]
            calc
              |vandermondeKernelVec k j| * |(Real.sin u) ^ p - u ^ p|
                  ≤ |vandermondeKernelVec k j| * (L * u ^ (p + 2)) :=
                    mul_le_mul_of_nonneg_left (abs_sin_rpow_sub_rpow_le hp hu0 hu1) (abs_nonneg _)
              _ = (|vandermondeKernelVec k j| * L * |(k : ℝ) - (j : ℕ)| ^ (p + 2)) *
                    ε ^ (p + 2) := by
                    simp only [u, Real.mul_rpow (abs_nonneg _) hε.1.le]
                    ring
    _ = C * ε ^ (p + 2) := by rw [← Finset.sum_mul]

end AsymptoticEstimates

/-! ### 2. Main great-circle indefiniteness theorem -/

section GreatCircleIndefiniteness

private lemma greatCircle_pFrame_quadForm_eq {d k : ℕ} (p ε β : ℝ)
    {z y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hzy : ⟪(z : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0) :
    let x : Fin (2 * k + 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Fin.lastCases y (fun j : Fin (2 * k + 1) ↦
        TauCeti.greatCircle z y hzy (((j : ℕ) - (k : ℝ)) * ε))
    let u : Fin (2 * k + 2) → ℝ := Fin.lastCases β (vandermondeKernelVec k)
    ∑ i : Fin (2 * k + 2), ∑ j : Fin (2 * k + 2),
      u i * u j *
        |⟪(x i : EuclideanSpace ℝ (Fin d)), (x j : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p =
      (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        vandermondeKernelVec k i * vandermondeKernelVec k j *
          |Real.cos (((i : ℕ) - (j : ℕ) : ℝ) * ε)| ^ p) +
        2 * β * (∑ j : Fin (2 * k + 1),
          vandermondeKernelVec k j * |Real.sin (((j : ℕ) - (k : ℝ)) * ε)| ^ p) + β ^ 2 := by
  intro x u
  let F : Fin (2 * k + 2) → Fin (2 * k + 2) → ℝ := fun i j ↦
    u i * u j * |⟪(x i : EuclideanSpace ℝ (Fin d)), (x j : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p
  have hyy : ⟪(y : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow]
  have h1 : ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1), F i.castSucc j.castSucc =
      ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        vandermondeKernelVec k i * vandermondeKernelVec k j *
          |Real.cos (((i : ℕ) - (j : ℕ) : ℝ) * ε)| ^ p := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [F, x, u, Fin.lastCases_castSucc, TauCeti.inner_greatCircle]
    rw [show (((i : ℕ) - (k : ℝ)) * ε) - (((j : ℕ) - (k : ℝ)) * ε) =
      ((i : ℕ) - (j : ℕ) : ℝ) * ε by ring]
  have h2 : ∑ i : Fin (2 * k + 1), F i.castSucc (Fin.last (2 * k + 1)) =
      β * ∑ j : Fin (2 * k + 1),
        vandermondeKernelVec k j * |Real.sin (((j : ℕ) - (k : ℝ)) * ε)| ^ p := by
    simp only [F, x, u, Fin.lastCases_castSucc, Fin.lastCases_last, TauCeti.inner_greatCircle_right,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : ∑ j : Fin (2 * k + 1), F (Fin.last (2 * k + 1)) j.castSucc =
      β * ∑ j : Fin (2 * k + 1),
        vandermondeKernelVec k j * |Real.sin (((j : ℕ) - (k : ℝ)) * ε)| ^ p := by
    simp only [F, x, u, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm, TauCeti.inner_greatCircle_right]
    ring
  have h4 : F (Fin.last (2 * k + 1)) (Fin.last (2 * k + 1)) = β ^ 2 := by
    simp only [F, x, u, Fin.lastCases_last, hyy, abs_one, Real.one_rpow]
    ring
  have hsplit : ∑ i : Fin (2 * k + 2), ∑ j : Fin (2 * k + 2), F i j =
      (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1), F i.castSucc j.castSucc) +
      (∑ i : Fin (2 * k + 1), F i.castSucc (Fin.last (2 * k + 1))) +
      ((∑ j : Fin (2 * k + 1), F (Fin.last (2 * k + 1)) j.castSucc) +
        F (Fin.last (2 * k + 1)) (Fin.last (2 * k + 1))) := by
    rw [Fin.sum_univ_castSucc (n := 2 * k + 1)]
    conv_lhs =>
      arg 1; arg 2; ext i
      rw [Fin.sum_univ_castSucc (n := 2 * k + 1)]
    conv_lhs =>
      arg 2
      rw [Fin.sum_univ_castSucc (n := 2 * k + 1)]
    rw [Finset.sum_add_distrib]
  change ∑ i : Fin (2 * k + 2), ∑ j : Fin (2 * k + 2), F i j = _
  rw [hsplit, h1, h2, h3, h4]
  ring

/-- **Great-circle indefiniteness for the `p`-frame kernel**: for any `p > 0` that is not an even
natural number, any orthogonal pair of unit vectors `z, y` in `EuclideanSpace ℝ (Fin d)`, and any
radius `δ > 0`, there exists a finite configuration `x : Fin N → Metric.sphere 0 1` consisting of
`y` together with points within distance `δ` of `z` on the great circle joining `z` and `y`, and a
real weight vector `u : Fin N → ℝ`, such that the `p`-frame quadratic form
`∑ i, ∑ j, u i * u j * |⟪x i, x j⟫_ℝ| ^ p` is strictly negative. -/
theorem exists_neg_pFrame_quadForm_greatCircle {d : ℕ} {p : ℝ} (hp : 0 < p)
    (hp_not_even : ∀ m : ℕ, p ≠ 2 * (m : ℝ))
    {z y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hzy : ⟪(z : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (x : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (u : Fin N → ℝ),
      (∀ i, x i = y ∨ dist (x i) z < δ) ∧
      ∑ i : Fin N, ∑ j : Fin N,
        u i * u j * |⟪(x i : EuclideanSpace ℝ (Fin d)), (x j : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p <
          0 := by
  let k : ℕ := Nat.floor (p / 2) + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hpk : p < 2 * (k : ℝ) := by
    have hlt : p / 2 < (k : ℝ) := by
      simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (p / 2)
    linarith
  have hbp_ne : pFrameSineCoeff k p ≠ 0 :=
    pFrameSineCoeff_ne_zero hk hp fun m _ _ ↦ hp_not_even m
  obtain ⟨ε₁, hε₁, C₁, _, hcos_bound⟩ := exists_cos_rpow_vandermonde_bound hk p
  obtain ⟨ε₂, hε₂, C₂, _, hsin_asymp⟩ := exists_sin_rpow_vandermonde_asymp hk hp
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let εmax : ℝ := min (min ε₁ ε₂) (δ / (k : ℝ))
  have hεmax : 0 < εmax := lt_min (lt_min hε₁ hε₂) (div_pos hδ hk_pos)
  have hev_ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) εmax := Ioo_mem_nhdsGT hεmax
  have hev_sin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C₂ * ε ^ 2 ≤ |pFrameSineCoeff k p| / 2 := by
    have ht : Filter.Tendsto (fun ε : ℝ ↦ C₂ * ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun ε : ℝ ↦ C₂ * ε ^ 2) := continuous_const.mul (continuous_pow 2)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (ht.eventually (gt_mem_nhds (half_pos (abs_pos.mpr hbp_ne)))).mono fun _ h ↦ h.le
  have hexp_pos : 0 < (4 * (k : ℝ)) - 2 * p := by linarith
  have hev_cos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      C₁ * ε ^ ((4 * (k : ℝ)) - 2 * p) < pFrameSineCoeff k p ^ 2 / 4 := by
    have ht : Filter.Tendsto (fun ε : ℝ ↦ C₁ * ε ^ ((4 * (k : ℝ)) - 2 * p))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : ContinuousAt (fun ε : ℝ ↦ ε ^ ((4 * (k : ℝ)) - 2 * p)) 0 :=
        Real.continuousAt_rpow_const 0 _ (Or.inr hexp_pos.le)
      have h0' : Filter.Tendsto (fun ε : ℝ ↦ ε ^ ((4 * (k : ℝ)) - 2 * p))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow hexp_pos.ne'] using h0.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0'.const_mul C₁
    exact ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < pFrameSineCoeff k p ^ 2 / 4))
  obtain ⟨ε, ⟨hε_mem, hε_sin⟩, hε_cos⟩ := (hev_ioo.and hev_sin |>.and hev_cos).exists
  have hε_pos : 0 < ε := hε_mem.1
  have hε1 : ε ∈ Set.Ioo (0 : ℝ) ε₁ :=
    ⟨hε_pos, lt_of_lt_of_le hε_mem.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε2 : ε ∈ Set.Ioo (0 : ℝ) ε₂ :=
    ⟨hε_pos, lt_of_lt_of_le hε_mem.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hεδ : ε < δ / (k : ℝ) := lt_of_lt_of_le hε_mem.2 (min_le_right _ _)
  let A : ℝ := ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
    vandermondeKernelVec k i * vandermondeKernelVec k j *
      |Real.cos (((i : ℕ) - (j : ℕ) : ℝ) * ε)| ^ p
  let B : ℝ := ∑ j : Fin (2 * k + 1),
    vandermondeKernelVec k j * |Real.sin (((j : ℕ) - (k : ℝ)) * ε)| ^ p
  have hA_le : A ≤ C₁ * ε ^ (4 * k) := (le_abs_self A).trans (hcos_bound ε hε1)
  have hB_ge : |pFrameSineCoeff k p| / 2 * ε ^ p ≤ |B| := by
    have hdiff := hsin_asymp ε hε2
    have hpow2 : ε ^ (p + 2) = ε ^ 2 * ε ^ p := by
      rw [Real.rpow_add hε_pos, Real.rpow_two, mul_comm]
    have hbound2 : |B - pFrameSineCoeff k p * ε ^ p| ≤ |pFrameSineCoeff k p| / 2 * ε ^ p := by
      calc
        |B - pFrameSineCoeff k p * ε ^ p| ≤ C₂ * ε ^ (p + 2) := hdiff
        _ = (C₂ * ε ^ 2) * ε ^ p := by rw [hpow2]; ring
        _ ≤ (|pFrameSineCoeff k p| / 2) * ε ^ p :=
          mul_le_mul_of_nonneg_right hε_sin (Real.rpow_pos_of_pos hε_pos p).le
    have htri : |pFrameSineCoeff k p * ε ^ p| - |B| ≤ |B - pFrameSineCoeff k p * ε ^ p| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε_pos p)] at htri
    linarith
  have hB_sq : pFrameSineCoeff k p ^ 2 / 4 * ε ^ (2 * p) ≤ B ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |pFrameSineCoeff k p| / 2 * ε ^ p) hB_ge 2
    rw [sq_abs] at hsq
    calc
      pFrameSineCoeff k p ^ 2 / 4 * ε ^ (2 * p)
          = (|pFrameSineCoeff k p| / 2 * ε ^ p) ^ 2 := by
            rw [mul_pow, div_pow, sq_abs, ← Real.rpow_natCast (ε ^ p) 2,
              ← Real.rpow_mul hε_pos.le, show p * ((2 : ℕ) : ℝ) = 2 * p by push_cast; ring]
            ring
      _ ≤ B ^ 2 := hsq
  have hA_lt_Bsq : A < B ^ 2 := by
    have h4k_split : ε ^ (4 * k) = ε ^ ((4 * (k : ℝ)) - 2 * p) * ε ^ (2 * p) := by
      rw [← Real.rpow_natCast ε (4 * k), ← Real.rpow_add hε_pos]
      congr 1
      push_cast
      ring
    have hC₁_lt : C₁ * ε ^ (4 * k) < pFrameSineCoeff k p ^ 2 / 4 * ε ^ (2 * p) := by
      rw [h4k_split, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hε_cos (Real.rpow_pos_of_pos hε_pos (2 * p))
    linarith
  let x : Fin (2 * k + 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Fin.lastCases y (fun j : Fin (2 * k + 1) ↦
      TauCeti.greatCircle z y hzy (((j : ℕ) - (k : ℝ)) * ε))
  let u : Fin (2 * k + 2) → ℝ := Fin.lastCases (-B) (vandermondeKernelVec k)
  refine ⟨2 * k + 2, x, u, ?_, ?_⟩
  · intro i
    refine Fin.lastCases (Or.inl (by simp [x])) (fun j ↦ Or.inr ?_) i
    simp only [x, Fin.lastCases_castSucc]
    have hdist : dist (TauCeti.greatCircle z y hzy (((j : ℕ) - (k : ℝ)) * ε)) z =
        2 * |Real.sin ((((j : ℕ) - (k : ℝ)) * ε) / 2)| := by
      simpa [TauCeti.greatCircle_zero] using
        TauCeti.dist_greatCircle z y hzy (((j : ℕ) - (k : ℝ)) * ε) 0
    rw [hdist]
    have hjk_le : |(j : ℕ) - (k : ℝ)| ≤ (k : ℝ) := by
      have hj2k : ((j : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    calc
      2 * |Real.sin ((((j : ℕ) - (k : ℝ)) * ε) / 2)|
          ≤ 2 * |(((j : ℕ) - (k : ℝ)) * ε) / 2| :=
            mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
      _ = |(j : ℕ) - (k : ℝ)| * ε := by
            rw [abs_div, abs_mul, abs_two, abs_of_pos hε_pos]
            ring
      _ ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hjk_le hε_pos.le
      _ < (k : ℝ) * (δ / (k : ℝ)) := mul_lt_mul_of_pos_left hεδ hk_pos
      _ = δ := mul_div_cancel₀ δ hk_pos.ne'
  · have hquad := greatCircle_pFrame_quadForm_eq (k := k) p ε (-B) hzy
    change ∑ i : Fin (2 * k + 2), ∑ j : Fin (2 * k + 2),
      u i * u j *
        |⟪(x i : EuclideanSpace ℝ (Fin d)), (x j : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p =
      A + 2 * (-B) * B + (-B) ^ 2 at hquad
    linarith

end GreatCircleIndefiniteness

/-! ### 3. FitzGerald–Horn necessity remark -/

section FitzGeraldHornNecessity

/-- **FitzGerald–Horn lower bound on configuration cardinality**: for any `N` unit vectors
`x : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` and any real exponent `p ≥ 0`
satisfying `N - 2 ≤ p / 2`, the `p`-frame Gram matrix `(|⟪x i, x j⟫_ℝ|^p)_{i,j}` is positive
semidefinite. -/
theorem posSemidef_pFrame_gram_of_card_le {d N : ℕ}
    (x : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {p : ℝ} (hp : 0 ≤ p)
    (hN : (N : ℝ) - 2 ≤ p / 2) :
    (Matrix.of fun i j : Fin N ↦
      |⟪(x i : EuclideanSpace ℝ (Fin d)), (x j : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p).PosSemidef := by
  let A : Matrix (Fin d) (Fin N) ℝ := Matrix.of fun r i ↦ (x i : EuclideanSpace ℝ (Fin d)) r
  let G : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ ⟪(x i : EuclideanSpace ℝ (Fin d)), (x j : EuclideanSpace ℝ (Fin d))⟫_ℝ
  have hGA : G = Aᴴ * A := by
    ext i j
    simp only [G, A, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hG_psd : G.PosSemidef := by
    rw [hGA]
    exact Matrix.posSemidef_conjTranspose_mul_self A
  have hG2_psd : (G ⊙ G).PosSemidef := hG_psd.hadamard hG_psd
  have hG2_nn : ∀ i j : Fin N, 0 ≤ (G ⊙ G) i j := fun i j ↦ mul_self_nonneg (G i j)
  have hpow_psd : ((G ⊙ G).hadamardPow (p / 2)).PosSemidef :=
    hG2_psd.hadamardPow hG2_nn (div_nonneg hp zero_le_two) hN
  have hEq : (G ⊙ G).hadamardPow (p / 2) =
      Matrix.of fun i j : Fin N ↦
        |⟪(x i : EuclideanSpace ℝ (Fin d)), (x j : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p := by
    ext i j
    simp only [Matrix.hadamardPow_apply, Matrix.hadamard_apply, G, Matrix.of_apply]
    rw [← sq, ← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ p two_ne_zero]
  exact hEq ▸ hpow_psd

end FitzGeraldHornNecessity

end Papers.arxiv_1908_10354
