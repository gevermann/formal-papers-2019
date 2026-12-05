module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingkai Ouyang, David R. White, Earl T.
   Campbell, "Compilation by stochastic Hamiltonian sparsification", arXiv:1910.06255,
   https://arxiv.org/abs/1910.06255, DOI: https://doi.org/10.22331/q-2020-02-27-235. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated-integral power-series remainder (Appendix A.3, Lemma 6)

Formalizes Lemma 6 (`\label{lem:calculus trick}`, `main.tex:961-993`) of Ouyang, White, and
Campbell, *Compilation by stochastic Hamiltonian sparsification* (`arXiv:1910.06255`), expressing
the tail `∑_{k ≥ t} f_k s^k` of a convergent Banach-space (in particular, Banach-algebra) power
series `F_s = ∑_{k ≥ 0} f_k s^k` as the `t`-fold iterated integral of `(d^t / dθ^t) F_{sθ}` over
the simplex `0 ≤ θ_t ≤ ... ≤ θ_1 ≤ 1`.

## Main definitions

* `Papers.arxiv_1910_06255.iteratedIntegral`: the `n`-fold nested integral
  `∫_0^x dθ₁ ∫_0^{θ₁} dθ₂ ... ∫_0^{θ_{n-1}} g(θ_n) dθ_n`.

## Main results

* `Papers.arxiv_1910_06255.iteratedIntegral_iteratedDeriv_eq_sub_taylor`: general `C^n` Taylor
  remainder identity in iterated-integral form on any real Banach space.
* `Papers.arxiv_1910_06255.powerSeries_tail_eq_iteratedIntegral`: **Lemma 6**
  (`\label{lem:calculus trick}`, `main.tex:961-973`) for convergent power series in a real
  Banach space (and hence any Banach algebra).
-/

public section

namespace Papers.arxiv_1910_06255

section IteratedIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `n`-fold iterated integral `∫_0^x dθ₁ ∫_0^{θ₁} dθ₂ ... ∫_0^{θ_{n-1}} g(θ_n) dθ_n`. -/
noncomputable def iteratedIntegral : ℕ → (ℝ → E) → ℝ → E
  | 0, g, x => g x
  | n + 1, g, x => ∫ u in (0 : ℝ)..x, iteratedIntegral n g u

/-- Base case of `iteratedIntegral` at depth `0`. -/
@[simp]
theorem iteratedIntegral_zero (g : ℝ → E) (x : ℝ) :
    iteratedIntegral 0 g x = g x := by
  rfl

/-- Unfolding `iteratedIntegral (n + 1)` at the outermost variable. -/
theorem iteratedIntegral_succ (n : ℕ) (g : ℝ → E) (x : ℝ) :
    iteratedIntegral (n + 1) g x = ∫ u in (0 : ℝ)..x, iteratedIntegral n g u := by
  rfl

/-- Shifting one integration step to the innermost variable. -/
theorem iteratedIntegral_succ_right (n : ℕ) (g : ℝ → E) (x : ℝ) :
    iteratedIntegral (n + 1) g x = iteratedIntegral n (fun u ↦ ∫ v in (0 : ℝ)..u, g v) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iteratedIntegral_succ, iteratedIntegral_succ]
    exact intervalIntegral.integral_congr fun u _ ↦ ih u

/-- Congruence of `iteratedIntegral` on `[0, a]` for `0 ≤ a`. -/
theorem iteratedIntegral_congr_Icc (n : ℕ) {g h : ℝ → E} {a : ℝ} (_ha : 0 ≤ a)
    (heq : ∀ u ∈ Set.Icc 0 a, g u = h u) :
    ∀ x ∈ Set.Icc 0 a, iteratedIntegral n g x = iteratedIntegral n h x := by
  induction n with
  | zero => exact heq
  | succ n ih =>
    intro x hx
    rw [iteratedIntegral_succ, iteratedIntegral_succ]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hu
    exact ih u ⟨hu.1, hu.2.trans hx.2⟩

/-- Continuity of `iteratedIntegral n g` on `[0, a]` for `ContinuousOn g [0, a]`. -/
theorem continuousOn_iteratedIntegral (n : ℕ) {g : ℝ → E} {a : ℝ} (ha : 0 ≤ a)
    (hg : ContinuousOn g (Set.Icc 0 a)) :
    ContinuousOn (iteratedIntegral n g) (Set.Icc 0 a) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    have hint : MeasureTheory.IntegrableOn (iteratedIntegral n g) (Set.uIcc 0 a)
        MeasureTheory.volume := by
      rw [Set.uIcc_of_le ha]
      exact ih.integrableOn_Icc
    have hall := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := a) hint
    rw [Set.uIcc_of_le ha] at hall
    exact hall.congr fun x _ ↦ iteratedIntegral_succ n g x

/-- Additivity / subtractivity of `iteratedIntegral` on `[0, a]` for continuous functions. -/
theorem iteratedIntegral_sub_Icc (n : ℕ) {g h : ℝ → E} {a : ℝ} (ha : 0 ≤ a)
    (hg : ContinuousOn g (Set.Icc 0 a)) (hh : ContinuousOn h (Set.Icc 0 a)) :
    ∀ x ∈ Set.Icc 0 a,
      iteratedIntegral n (fun u ↦ g u - h u) x =
        iteratedIntegral n g x - iteratedIntegral n h x := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    rw [iteratedIntegral_succ, iteratedIntegral_succ, iteratedIntegral_succ]
    have hcongr : ∫ u in (0 : ℝ)..x, iteratedIntegral n (fun v ↦ g v - h v) u =
        ∫ u in (0 : ℝ)..x, (iteratedIntegral n g u - iteratedIntegral n h u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hx.1] at hu
      exact ih u ⟨hu.1, hu.2.trans hx.2⟩
    rw [hcongr]
    exact intervalIntegral.integral_sub
      ((continuousOn_iteratedIntegral n ha hg).mono
        (Set.Icc_subset_Icc_right hx.2) |>.intervalIntegrable_of_Icc hx.1)
      ((continuousOn_iteratedIntegral n ha hh).mono
        (Set.Icc_subset_Icc_right hx.2) |>.intervalIntegrable_of_Icc hx.1)

/-- The `n`-fold iterated integral of a constant `c` from `0` to `x` equals `(x^n / n!) • c`. -/
theorem iteratedIntegral_const [CompleteSpace E] (n : ℕ) (c : E) (x : ℝ) :
    iteratedIntegral n (fun _ ↦ c) x = (x ^ n / (n.factorial : ℝ)) • c := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedIntegral_succ]
    have hcongr : ∫ u in (0 : ℝ)..x, iteratedIntegral n (fun _ ↦ c) u =
        ∫ u in (0 : ℝ)..x, (u ^ n / (n.factorial : ℝ)) • c :=
      intervalIntegral.integral_congr fun u _ ↦ ih u
    rw [hcongr, intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow]
    congr 1
    rw [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp

/-- General `C^n` iterated-integral Taylor remainder identity on `[0, a]`:
for any function `g` that is `C^n` on an open set containing `[0, a]`,
`iteratedIntegral n (iteratedDeriv n g) x = g x - ∑ k < n, (x^k / k!) • iteratedDeriv k g 0`. -/
theorem iteratedIntegral_iteratedDeriv_eq_sub_taylor [CompleteSpace E] (n : ℕ)
    {g : ℝ → E} {U : Set ℝ} (hU : IsOpen U) {a : ℝ} (ha : 0 ≤ a) (hsub : Set.Icc 0 a ⊆ U)
    (hg : ContDiffOn ℝ n g U) :
    ∀ x ∈ Set.Icc 0 a,
      iteratedIntegral n (iteratedDeriv n g) x =
        g x - ∑ k ∈ Finset.range n, (x ^ k / (k.factorial : ℝ)) • iteratedDeriv k g 0 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have hg_n : ContDiffOn ℝ n g U := hg.of_le (by norm_cast; omega)
    have hcont_deriv_n1 : ContinuousOn (iteratedDeriv (n + 1) g) U := by
      have h1 : ContinuousOn (iteratedDerivWithin (n + 1) g U) U :=
        hg.continuousOn_iteratedDerivWithin (m := n + 1) le_rfl hU.uniqueDiffOn
      refine h1.congr fun y hy ↦ ?_
      exact (iteratedDerivWithin_of_isOpen hU hy).symm
    have hderiv_n : ∀ u ∈ U, HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g u) u := by
      intro u hu
      have hdiff_within : DifferentiableOn ℝ (iteratedDerivWithin n g U) U :=
        hg.differentiableOn_iteratedDerivWithin (m := n) (by norm_cast; omega) hU.uniqueDiffOn
      have hdiff_on : DifferentiableOn ℝ (iteratedDeriv n g) U :=
        hdiff_within.congr fun y hy ↦ (iteratedDerivWithin_of_isOpen hU hy).symm
      have hdiff : DifferentiableAt ℝ (iteratedDeriv n g) u :=
        hdiff_on.differentiableAt (hU.mem_nhds hu)
      rw [iteratedDeriv_succ]
      exact hdiff.hasDerivAt
    rw [iteratedIntegral_succ_right]
    have hftc : ∀ u ∈ Set.Icc 0 a,
        ∫ v in (0 : ℝ)..u, iteratedDeriv (n + 1) g v =
          iteratedDeriv n g u - iteratedDeriv n g 0 := fun u hu ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro v hv
        rw [Set.uIcc_of_le hu.1] at hv
        exact hderiv_n v (hsub ⟨hv.1, hv.2.trans hu.2⟩)
      · exact (hcont_deriv_n1.mono
          ((Set.Icc_subset_Icc_right hu.2).trans hsub)).intervalIntegrable_of_Icc hu.1
    rw [iteratedIntegral_congr_Icc n ha hftc x hx]
    have hcont_n : ContinuousOn (iteratedDeriv n g) (Set.Icc 0 a) := by
      intro u hu
      exact (hderiv_n u (hsub hu)).continuousAt.continuousWithinAt
    rw [iteratedIntegral_sub_Icc n ha hcont_n continuousOn_const x hx,
      ih hg_n x hx, iteratedIntegral_const, Finset.sum_range_succ]
    abel

end IteratedIntegral

section PowerSeriesLemma6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Lemma 6 (`\label{lem:calculus trick}`, `main.tex:961-973`)**:
Let `θ₀ = 1`, `s > 0`, and `F_s = ∑_{k ≥ 0} s^k • f k` be a convergent power series in a real
Banach space (in particular, any Banach algebra) with radius of convergence strictly exceeding
`s` (witnessed by `R > s` with `Summable (fun k ↦ ‖f k‖ * R ^ k)`). Then for every `t : ℕ`,
`∑' k, s ^ (k + t) • f (k + t)` equals the `t`-fold iterated integral of
`iteratedDeriv t (fun θ ↦ ∑' k, (s * θ) ^ k • f k)` on `[0, 1]`. -/
theorem powerSeries_tail_eq_iteratedIntegral {f : ℕ → E} {s R : ℝ}
    (hs : 0 < s) (hR : s < R) (hsum : Summable fun k : ℕ ↦ ‖f k‖ * R ^ k) (t : ℕ) :
    ∑' k : ℕ, s ^ (k + t) • f (k + t) =
      iteratedIntegral t (iteratedDeriv t fun θ : ℝ ↦ ∑' k : ℕ, (s * θ) ^ k • f k) 1 := by
  -- Construct the formal multilinear series `p k (θ, ..., θ) = (s * θ)^k • f k`.
  let p : FormalMultilinearSeries ℝ ℝ E := fun k ↦
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ).smulRight (s ^ k • f k)
  have hp_apply : ∀ (k : ℕ) (θ : ℝ), p k (fun _ ↦ θ) = (s * θ) ^ k • f k := fun k θ ↦ by
    simp only [p, ContinuousMultilinearMap.smulRight_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_smul]
    rw [mul_pow, mul_comm (θ ^ k)]
  have hp_norm : ∀ k : ℕ, ‖p k‖ ≤ s ^ k * ‖f k‖ := fun k ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (pow_nonneg hs.le k)
      (norm_nonneg _)) fun v ↦ ?_
    simp only [p, ContinuousMultilinearMap.smulRight_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, norm_smul,
      norm_prod, Real.norm_of_nonneg (pow_nonneg hs.le k)]
    ring_nf
    rfl
  let r : NNReal := ⟨R / s, div_nonneg (hs.le.trans hR.le) hs.le⟩
  have hr_gt_one : (1 : ℝ) < (r : ℝ) := by
    change 1 < R / s
    exact (one_lt_div hs).mpr hR
  have hr_pos : (0 : ENNReal) < (r : ENNReal) := by
    exact_mod_cast (zero_lt_one.trans hr_gt_one)
  have hr_le : (r : ENNReal) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_summable_nnNorm p ?_
    have hle : ∀ k : ℕ, ‖p k‖ * (r : ℝ) ^ k ≤ ‖f k‖ * R ^ k := fun k ↦ by
      calc
        ‖p k‖ * (r : ℝ) ^ k ≤ (s ^ k * ‖f k‖) * (R / s) ^ k :=
          mul_le_mul_of_nonneg_right (hp_norm k) (pow_nonneg r.2 k)
        _ = ‖f k‖ * R ^ k := by
          rw [div_pow]
          field_simp [hs.ne']
    have hsum_real : Summable fun k : ℕ ↦ ‖p k‖ * (r : ℝ) ^ k :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.2 k)) hle hsum
    exact NNReal.summable_coe.mp (by simpa only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm]
      using hsum_real)
  have hrad_pos : 0 < p.radius := lt_of_lt_of_le hr_pos hr_le
  have hfps : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    p.hasFPowerSeriesOnBall hrad_pos
  have hball_eq : ∀ θ ∈ Metric.eball (0 : ℝ) p.radius,
      p.sum θ = ∑' k : ℕ, (s * θ) ^ k • f k := fun θ _ ↦ by
    simp only [FormalMultilinearSeries.sum, hp_apply]
  let U : Set ℝ := Metric.eball (0 : ℝ) p.radius
  have hU_open : IsOpen U := Metric.isOpen_eball
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U := fun θ hθ ↦ by
    rw [Metric.mem_eball, edist_zero_right]
    have h1 : ‖θ‖ₑ ≤ (1 : ENNReal) := by
      rw [eNorm_eq_nnNorm]
      exact_mod_cast (show ‖θ‖ ≤ 1 by rw [Real.norm_of_nonneg hθ.1]; exact hθ.2)
    have h2 : (1 : ENNReal) < (r : ENNReal) := by exact_mod_cast hr_gt_one
    exact (h1.trans_lt h2).trans_le hr_le
  have hcd : ContDiffOn ℝ t p.sum U :=
    (hfps.analyticOnNhd.contDiffOn (n := ⊤) hU_open.uniqueDiffOn).of_le le_top
  have htail := iteratedIntegral_iteratedDeriv_eq_sub_taylor t hU_open zero_le_one hIcc_sub hcd
    1 ⟨zero_le_one, le_rfl⟩
  have hderiv_eq : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv t p.sum θ =
        iteratedDeriv t (fun u : ℝ ↦ ∑' k : ℕ, (s * u) ^ k • f k) θ := fun θ hθ ↦ by
    refine Filter.EventuallyEq.iteratedDeriv_eq t ?_
    exact Filter.eventually_of_mem (hU_open.mem_nhds (hIcc_sub hθ)) hball_eq
  rw [iteratedIntegral_congr_Icc t zero_le_one hderiv_eq 1 ⟨zero_le_one, le_rfl⟩] at htail
  have h0_deriv : ∀ k : ℕ, iteratedDeriv k p.sum 0 = (k.factorial : ℝ) • (s ^ k • f k) := fun k ↦ by
    rw [iteratedDeriv_eq_iteratedFDeriv, hfps.iteratedFDeriv_eq_sum_of_completeSpace]
    have h1 : ∀ σ : Equiv.Perm (Fin k), p k (fun _ ↦ (1 : ℝ)) = s ^ k • f k := fun _ ↦ by
      rw [hp_apply, mul_one]
    rw [Finset.sum_congr rfl fun σ _ ↦ h1 σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ k.factorial _).symm
  have hp_sum_1 : p.sum 1 = ∑' k : ℕ, s ^ k • f k := by
    rw [hball_eq 1 (hIcc_sub ⟨zero_le_one, le_rfl⟩)]
    simp only [mul_one]
  have hsum_s : Summable fun k : ℕ ↦ s ^ k • f k := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs.le k), mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hR.le k) (norm_nonneg _)
  rw [htail, hp_sum_1]
  have hsum_fin :
      ∑ k ∈ Finset.range t, ((1 : ℝ) ^ k / (k.factorial : ℝ)) • iteratedDeriv k p.sum 0 =
        ∑ k ∈ Finset.range t, s ^ k • f k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h0_deriv k, one_pow, smul_smul]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [one_div, inv_mul_cancel₀ hfac, one_smul]
  rw [hsum_fin]
  have hsplit := hsum_s.sum_add_tsum_nat_add t
  exact eq_sub_of_add_eq' hsplit

end PowerSeriesLemma6

end Papers.arxiv_1910_06255
