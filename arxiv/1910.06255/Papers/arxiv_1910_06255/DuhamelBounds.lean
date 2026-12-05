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

public import Papers.arxiv_1910_06255.SparStoDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Duhamel and single-factor diamond-norm bounds for SparSto and R1oTrott

Provides the two analytic engine bounds used in `ErrorBounds.lean`:
1. **Single-factor sparsification error** (`diamondNorm_expectedFactor_sub_exp_le_aux`):
   `‖q exp((s/q) L_H) + (1 - q) id - exp(s L_H)‖_◇ ≤ 2 s² (q⁻¹ - 1) a²` for Hermitian `H` with
   `‖H‖_∞ ≤ a`, `0 < q ≤ 1`, and `0 ≤ s`.
2. **Deterministic R1oTrott Duhamel error** (`diamondNorm_detR1oTrottStep_sub_exp_le`):
   `‖E_s^{det} - exp(s L)‖_◇ ≤ (2/3) s³ S(h², h) + (4/9) s³ S(h, h, h) + (1/2) s⁴ S(h, h)²`.

## Main results

* `Papers.arxiv_1910_06255.diamondNorm_expectedFactor_sub_exp_le_aux`: single-factor
  Bernoulli-sparsification diamond-norm error bound.
* `Papers.arxiv_1910_06255.diamondNorm_detR1oTrottStep_sub_exp_le`: deterministic
  symmetrized first-order Trotter (`R1oTrott`) single-step diamond-norm error bound.
-/

public section

namespace Papers.arxiv_1910_06255

open Matrix

section CalculusAndListHelpers

private lemma hasDerivAt_clm_apply_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T : ℝ → (F →L[ℂ] F)} {T' : F →L[ℂ] F} {g : ℝ → F} {g' : F} {τ : ℝ}
    (hT : HasDerivAt T T' τ) (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun x ↦ T x (g x)) (T' (g τ) + T τ g') τ := by
  let bil : IsBoundedBilinearMap ℝ (fun p : (F →L[ℂ] F) × F ↦ p.1 p.2) :=
    { add_left := fun _ _ _ ↦ rfl
      smul_left := fun _ _ _ ↦ rfl
      add_right := fun A x₁ x₂ ↦ A.map_add x₁ x₂
      smul_right := fun r A x ↦ A.map_smul_of_tower r x
      bound := ⟨1, zero_lt_one, fun A x ↦ by rw [one_mul]; exact A.le_opNorm x⟩ }
  have hcomp :=
    ((bil.hasFDerivAt (T τ, g τ)).comp τ (hT.hasFDerivAt.prodMk hg.hasFDerivAt)).hasDerivAt
  exact hcomp.congr_deriv (by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, IsBoundedBilinearMap.deriv_apply]
    exact add_comm _ _)

private lemma hasDerivAt_const_clm_apply_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : F →L[ℂ] F) {g : ℝ → F} {g' : F} {τ : ℝ} (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun x ↦ T (g x)) (T g') τ := by
  simpa using hasDerivAt_clm_apply_real (hasDerivAt_const τ T) hg

private lemma hasDerivAt_exp_clm_apply_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (A : F →L[ℂ] F) {g : ℝ → F} {g' : F} {τ : ℝ}
    (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • A) (g x))
      (NormedSpace.exp (τ • A) (A (g τ) + g')) τ := by
  have hexp : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • A))
      (NormedSpace.exp (τ • A) * A) τ :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) A τ
  have h := hasDerivAt_clm_apply_real hexp hg
  exact h.congr_deriv (by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_add])

private lemma hasDerivAt_exp_sub_smul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (L : A) (s τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((s - x) • L))
      (NormedSpace.exp ((s - τ) • L) * (-L)) τ := by
  have hfactor : ∀ x : ℝ, NormedSpace.exp ((s - x) • L) =
      NormedSpace.exp (s • L) * NormedSpace.exp (x • (-L)) := fun x ↦ by
    have hcomm : Commute (s • L) (x • (-L)) := by
      rw [smul_neg]
      exact (((Commute.refl L).smul_left s).smul_right x).neg_right
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)]
    congr 1
    rw [sub_smul, smul_neg, sub_eq_add_neg]
  have hfun : (fun x : ℝ ↦ NormedSpace.exp ((s - x) • L)) =
      fun x : ℝ ↦ NormedSpace.exp (s • L) * NormedSpace.exp (x • (-L)) := funext hfactor
  rw [hfun]
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-L) τ).const_mul (NormedSpace.exp (s • L))
  exact h.congr_deriv (by rw [← mul_assoc, ← hfactor τ])

private lemma continuous_exp_smul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (L : A) :
    Continuous (fun x : ℝ ↦ NormedSpace.exp (x • L)) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_exp_smul_const (𝕂 := ℝ) L τ).continuousAt

private lemma continuous_exp_sub_smul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (L : A) (s : ℝ) :
    Continuous (fun x : ℝ ↦ NormedSpace.exp ((s - x) • L)) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_exp_sub_smul L s τ).continuousAt

private lemma norm_le_of_first_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f f' : ℝ → E} {C s : ℝ} (hs : 0 ≤ s)
    (hf0 : f 0 = 0) (hderiv : ∀ τ : ℝ, HasDerivAt f (f' τ) τ) (hcont : Continuous f')
    (hbound : ∀ τ ∈ Set.Icc 0 s, ‖f' τ‖ ≤ C) :
    ‖f s‖ ≤ C * s := by
  have hftc : ∫ τ in (0 : ℝ)..s, f' τ = f s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hderiv τ) (hcont.intervalIntegrable 0 s)
    simpa [hf0] using h
  rw [← hftc]
  have hint : ‖∫ τ in (0 : ℝ)..s, f' τ‖ ≤ ∫ τ in (0 : ℝ)..s, C := by
    refine intervalIntegral.norm_integral_le_of_norm_le hs ?_
      (continuous_const.intervalIntegrable 0 s)
    exact Filter.Eventually.of_forall fun τ hτ ↦ hbound τ ⟨le_of_lt hτ.1, hτ.2⟩
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hint

private lemma norm_le_of_second_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f f' f'' : ℝ → E} {C s : ℝ} (hs : 0 ≤ s)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hderiv1 : ∀ τ : ℝ, HasDerivAt f (f' τ) τ)
    (hderiv2 : ∀ τ : ℝ, HasDerivAt f' (f'' τ) τ)
    (hcont1 : Continuous f') (hcont2 : Continuous f'')
    (hbound : ∀ τ ∈ Set.Icc 0 s, ‖f'' τ‖ ≤ C) :
    ‖f s‖ ≤ C * s ^ 2 / 2 := by
  have h1 : ∀ u ∈ Set.Icc 0 s, ‖f' u‖ ≤ C * u := fun u hu ↦
    norm_le_of_first_deriv_bound (C := C) (s := u) hu.1 hf'0 hderiv2 hcont2
      fun v hv ↦ hbound v ⟨hv.1, hv.2.trans hu.2⟩
  have hftc : ∫ u in (0 : ℝ)..s, f' u = f s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hderiv1 u) (hcont1.intervalIntegrable 0 s)
    simpa [hf0] using h
  rw [← hftc]
  have hint : ‖∫ u in (0 : ℝ)..s, f' u‖ ≤ ∫ u in (0 : ℝ)..s, C * u := by
    refine intervalIntegral.norm_integral_le_of_norm_le hs ?_
      ((continuous_const.mul continuous_id).intervalIntegrable 0 s)
    exact Filter.Eventually.of_forall fun u hu ↦ h1 u ⟨le_of_lt hu.1, hu.2⟩
  refine hint.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hpow : ∫ u in (0 : ℝ)..s, u = s ^ 2 / 2 := by
    simp
  rw [hpow]
  linarith

private def listPairSum : List ℝ → ℝ
  | [] => 0
  | a :: t => a * t.sum + listPairSum t

private def listSqPairSum : List ℝ → ℝ
  | [] => 0
  | a :: t => a ^ 2 * t.sum + listSqPairSum t

private def listTripleSum : List ℝ → ℝ
  | [] => 0
  | a :: t => a * listPairSum t + listTripleSum t

private lemma list_sum_nonneg {xs : List ℝ} (hxs : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons]
    exact add_nonneg (hxs a List.mem_cons_self)
      (ih fun x hx ↦ hxs x (List.mem_cons_of_mem a hx))

private lemma listPairSum_nonneg {xs : List ℝ} (hxs : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ listPairSum xs := by
  induction xs with
  | nil => simp [listPairSum]
  | cons a t ih =>
    simp only [listPairSum]
    exact add_nonneg
      (mul_nonneg (hxs a List.mem_cons_self)
        (list_sum_nonneg fun x hx ↦ hxs x (List.mem_cons_of_mem a hx)))
      (ih fun x hx ↦ hxs x (List.mem_cons_of_mem a hx))

private lemma list_forall₂_left_nonneg {xs ys : List ℝ}
    (h : List.Forall₂ (fun x y ↦ 0 ≤ x ∧ x ≤ y) xs ys) :
    ∀ x ∈ xs, 0 ≤ x := by
  induction h with
  | nil => intro x hx; cases hx
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hab.1
    · exact ih x hx'

private lemma list_forall₂_map {α : Type*} (l : List α) (f g : α → ℝ)
    (hfg : ∀ a ∈ l, 0 ≤ f a ∧ f a ≤ g a) :
    List.Forall₂ (fun x y ↦ 0 ≤ x ∧ x ≤ y) (l.map f) (l.map g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a t ih =>
    exact List.Forall₂.cons (hfg a List.mem_cons_self)
      (ih fun b hb ↦ hfg b (List.mem_cons_of_mem a hb))

private lemma list_sum_mono {xs ys : List ℝ} (h : List.Forall₂ (fun x y ↦ 0 ≤ x ∧ x ≤ y) xs ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.sum_cons]; linarith [hab.2]

private lemma listPairSum_mono {xs ys : List ℝ}
    (h : List.Forall₂ (fun x y ↦ 0 ≤ x ∧ x ≤ y) xs ys) :
    listPairSum xs ≤ listPairSum ys := by
  induction h with
  | nil => simp [listPairSum]
  | cons hab ht ih =>
    simp only [listPairSum]
    have ht_nonneg : (0 : ℝ) ≤ _ := list_sum_nonneg (list_forall₂_left_nonneg ht)
    have hmul : _ * _ ≤ _ * _ :=
      mul_le_mul hab.2 (list_sum_mono ht) ht_nonneg (hab.1.trans hab.2)
    linarith

private lemma listSqPairSum_mono {xs ys : List ℝ}
    (h : List.Forall₂ (fun x y ↦ 0 ≤ x ∧ x ≤ y) xs ys) :
    listSqPairSum xs ≤ listSqPairSum ys := by
  induction h with
  | nil => simp [listSqPairSum]
  | @cons a b l₁ l₂ hab ht ih =>
    simp only [listSqPairSum]
    have ht_nonneg : 0 ≤ l₁.sum := list_sum_nonneg (list_forall₂_left_nonneg ht)
    have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [hab.1, hab.2]
    have hmul : a ^ 2 * l₁.sum ≤ b ^ 2 * l₂.sum :=
      mul_le_mul hsq (list_sum_mono ht) ht_nonneg (sq_nonneg _)
    linarith

private lemma listTripleSum_mono {xs ys : List ℝ}
    (h : List.Forall₂ (fun x y ↦ 0 ≤ x ∧ x ≤ y) xs ys) :
    listTripleSum xs ≤ listTripleSum ys := by
  induction h with
  | nil => simp [listTripleSum]
  | cons hab ht ih =>
    simp only [listTripleSum]
    have htp : 0 ≤ listPairSum _ := listPairSum_nonneg (list_forall₂_left_nonneg ht)
    have hmul : _ * listPairSum _ ≤ _ * listPairSum _ :=
      mul_le_mul hab.2 (listPairSum_mono ht) htp (hab.1.trans hab.2)
    linarith

private lemma two_mul_listPairSum_eq (xs : List ℝ) :
    2 * listPairSum xs = xs.sum ^ 2 - (xs.map (· ^ 2)).sum := by
  induction xs with
  | nil => simp [listPairSum]
  | cons a t ih =>
    simp only [listPairSum, List.sum_cons, List.map_cons]
    linarith

private lemma listSqPairSum_append (u v : List ℝ) :
    listSqPairSum (u ++ v) = listSqPairSum u + listSqPairSum v + (u.map (· ^ 2)).sum * v.sum := by
  induction u with
  | nil => simp [listSqPairSum]
  | cons b u' ih =>
    simp only [List.cons_append, listSqPairSum, List.sum_append, List.map_cons, List.sum_cons, ih]
    ring

private lemma listSqPairSum_add_reverse (xs : List ℝ) :
    listSqPairSum xs + listSqPairSum xs.reverse =
      (xs.map (· ^ 2)).sum * xs.sum - (xs.map (· ^ 3)).sum := by
  induction xs with
  | nil => simp [listSqPairSum]
  | cons a t ih =>
    rw [List.reverse_cons, listSqPairSum_append]
    simp only [listSqPairSum, List.sum_cons, List.map_cons, List.sum_nil, mul_zero, add_zero]
    rw [List.map_reverse, List.sum_reverse]
    linarith

private lemma six_mul_listTripleSum_eq (xs : List ℝ) :
    6 * listTripleSum xs =
      xs.sum ^ 3 - 3 * (xs.map (· ^ 2)).sum * xs.sum + 2 * (xs.map (· ^ 3)).sum := by
  induction xs with
  | nil => simp [listTripleSum]
  | cons a t ih =>
    have hp := two_mul_listPairSum_eq t
    simp only [listTripleSum, List.sum_cons, List.map_cons]
    have hsplit : 6 * (a * listPairSum t + listTripleSum t) =
        3 * a * (2 * listPairSum t) + 6 * listTripleSum t := by ring
    rw [hsplit, hp, ih]
    ring

private lemma list_map_finRange_sum {L : ℕ} (f : Fin L → ℝ) :
    ((List.finRange L).map f).sum = ∑ j : Fin L, f j := by
  rw [← Fin.sum_univ_def]

private lemma two_mul_listPairSum_finRange {L : ℕ} (h : Fin L → ℝ) :
    2 * listPairSum ((List.finRange L).map h) = distinctSum2 h h := by
  rw [two_mul_listPairSum_eq, List.map_map, distinctSum2_eq_sub, powerSum_eq_sum,
    mixedPowerSum_eq_sum]
  simp only [pow_one, list_map_finRange_sum, Function.comp_def, sq]

private lemma listPairSum_reverse (xs : List ℝ) : listPairSum xs.reverse = listPairSum xs := by
  have h1 := two_mul_listPairSum_eq xs.reverse
  have h2 := two_mul_listPairSum_eq xs
  rw [List.sum_reverse, List.map_reverse, List.sum_reverse] at h1
  linarith

private lemma listSqPairSum_add_reverse_finRange {L : ℕ} (h : Fin L → ℝ) :
    listSqPairSum ((List.finRange L).map h) + listSqPairSum ((List.finRange L).map h).reverse =
      distinctSum2 (fun j ↦ h j ^ 2) h := by
  rw [listSqPairSum_add_reverse, List.map_map, List.map_map, distinctSum2_eq_sub, powerSum_eq_sum,
    powerSum_eq_sum, mixedPowerSum_eq_sum]
  simp only [pow_one, list_map_finRange_sum, Function.comp_def]
  congr 1

private lemma six_mul_listTripleSum_finRange {L : ℕ} (h : Fin L → ℝ) :
    6 * listTripleSum ((List.finRange L).map h) = distinctSum3 h h h := by
  rw [six_mul_listTripleSum_eq, List.map_map, List.map_map, distinctSum3_aaa_eq, powerSum_eq_sum,
    powerSum_eq_sum, powerSum_eq_sum]
  simp only [pow_one, list_map_finRange_sum, Function.comp_def]

private lemma listTripleSum_reverse (xs : List ℝ) :
    listTripleSum xs.reverse = listTripleSum xs := by
  have h1 := six_mul_listTripleSum_eq xs.reverse
  have h2 := six_mul_listTripleSum_eq xs
  rw [List.sum_reverse, List.map_reverse, List.sum_reverse, List.map_reverse,
    List.sum_reverse] at h1
  linarith

end CalculusAndListHelpers

section SingleFactorSparsification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Single-factor sparsification error**:
for Hermitian `H` with `‖H‖_∞ ≤ a`, `0 ≤ a`, `0 < q ≤ 1`, and `0 ≤ s`,
`‖q exp((s/q) L_H) + (1 - q) id - exp(s L_H)‖_◇ ≤ 2 s² (q⁻¹ - 1) a²`. -/
theorem diamondNorm_expectedFactor_sub_exp_le_aux {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {a q s : ℝ} (ha : 0 ≤ a) (hH_norm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ≤ a)
    (hq_pos : 0 < q) (hq_le : q ≤ 1) (hs : 0 ≤ s) :
    diamondNorm (q • superOpExp ((s / q) • liouvillian H) + (1 - q) • LinearMap.id -
        superOpExp (s • liouvillian H)) ≤
      2 * s ^ 2 * (q⁻¹ - 1) * a ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  set B : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := toCLM (liouvillian H)
  let f : ℝ → (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) := fun τ ↦
    q • NormedSpace.exp (τ • (q⁻¹ • B)) + (1 - q) • (1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) -
      NormedSpace.exp (τ • B)
  let f' : ℝ → (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) := fun τ ↦
    B * (NormedSpace.exp (τ • (q⁻¹ • B)) - NormedSpace.exp (τ • B))
  have hf_eq : (f s).toLinearMap =
      q • superOpExp ((s / q) • liouvillian H) + (1 - q) • LinearMap.id -
        superOpExp (s • liouvillian H) := by
    have h1 : s • (q⁻¹ • B) = toCLM ((s / q) • liouvillian H) := by
      rw [smul_smul, ← div_eq_mul_inv, toCLM_real_smul]
    have h2 : s • B = toCLM (s • liouvillian H) := (toCLM_real_smul s _).symm
    change (q • NormedSpace.exp (s • (q⁻¹ • B)) +
      (1 - q) • (1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) - NormedSpace.exp (s • B)).toLinearMap = _
    rw [h1, h2, ← toCLM_superOpExp, ← toCLM_superOpExp, ← toCLM_one, ← toCLM_real_smul,
      ← toCLM_real_smul, ← toCLM_add, ← toCLM_sub, toCLM_toLinearMap]
    rfl
  have hf0 : f 0 = 0 := by
    simp only [f, zero_smul, NormedSpace.exp_zero, ← add_smul, add_sub_cancel, one_smul, sub_self]
  have hf_deriv : ∀ τ : ℝ, HasDerivAt f (f' τ) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ q • NormedSpace.exp (x • (q⁻¹ • B)))
        (q • ((q⁻¹ • B) * NormedSpace.exp (τ • (q⁻¹ • B)))) τ :=
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (q⁻¹ • B) τ).const_smul q
    have h1' : q • ((q⁻¹ • B) * NormedSpace.exp (τ • (q⁻¹ • B))) =
        B * NormedSpace.exp (τ • (q⁻¹ • B)) := by
      rw [smul_mul_assoc, smul_smul, mul_inv_cancel₀ (ne_of_gt hq_pos), one_smul]
    rw [h1'] at h1
    have h2 : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • B))
        (B * NormedSpace.exp (τ • B)) τ :=
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) B τ
    have h3 : HasDerivAt (fun x : ℝ ↦ q • NormedSpace.exp (x • (q⁻¹ • B)) +
        (1 - q) • (1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) - NormedSpace.exp (x • B))
        (B * NormedSpace.exp (τ • (q⁻¹ • B)) + 0 - B * NormedSpace.exp (τ • B)) τ :=
      (h1.add (hasDerivAt_const τ _)).sub h2
    exact h3.congr_deriv (by rw [add_zero, ← mul_sub])
  have hf'_cont : Continuous f' :=
    continuous_const.mul ((continuous_exp_smul (q⁻¹ • B)).sub (continuous_exp_smul B))
  have hftc : ∫ τ in (0 : ℝ)..s, f' τ = f s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hf_deriv τ) (hf'_cont.intervalIntegrable 0 s)
    simpa [hf0] using h
  have hdn_L : diamondNorm (liouvillian H) ≤ 2 * a :=
    (diamondNorm_liouvillian_le H).trans (mul_le_mul_of_nonneg_left hH_norm zero_le_two)
  have hf'_bound : ∀ τ ∈ Set.Icc 0 s,
      diamondNorm (f' τ).toLinearMap ≤ 4 * a ^ 2 * (q⁻¹ - 1) * τ := fun τ hτ ↦ by
    have hτ_le : τ ≤ τ / q := by
      rw [le_div_iff₀ hq_pos]
      nlinarith [hτ.1, hq_le]
    have hinner_deriv : ∀ σ : ℝ,
        HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • B)) (B * NormedSpace.exp (σ • B)) σ :=
      fun σ ↦ hasDerivAt_exp_smul_const' (𝕂 := ℝ) B σ
    have hinner_cont : Continuous (fun σ : ℝ ↦ B * NormedSpace.exp (σ • B)) :=
      continuous_const.mul (continuous_exp_smul B)
    have hinner_ftc :
        ∫ σ in τ..(τ / q), B * NormedSpace.exp (σ • B) =
          NormedSpace.exp (τ • (q⁻¹ • B)) - NormedSpace.exp (τ • B) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun σ _ ↦ hinner_deriv σ) (hinner_cont.intervalIntegrable τ (τ / q))
      rwa [div_eq_mul_inv, ← smul_smul] at h
    have hinner_dn :
        diamondNorm (NormedSpace.exp (τ • (q⁻¹ • B)) - NormedSpace.exp (τ • B)).toLinearMap ≤
          2 * a * (q⁻¹ - 1) * τ := by
      rw [← hinner_ftc]
      refine (diamondNorm_intervalIntegral_le (fun σ ↦ B * NormedSpace.exp (σ • B)) hτ_le
        hinner_cont.continuousOn (M := fun _ ↦ 2 * a) continuousOn_const fun σ _ ↦ ?_).trans ?_
      · have hlin : (B * NormedSpace.exp (σ • B)).toLinearMap =
            liouvillian H * superOpExp (σ • liouvillian H) := by
          rw [← toCLM_real_smul, ← toCLM_superOpExp, ← toCLM_mul, toCLM_toLinearMap]
        rw [hlin]
        exact (diamondNorm_mul_le _ _).trans <|
          (mul_le_mul hdn_L (diamondNorm_superOpExp_smul_liouvillian_le_one hH σ)
            (diamondNorm_nonneg _) (by positivity)).trans (by linarith)
      · rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
        exact le_of_eq (by ring)
    have hmul_lin : (f' τ).toLinearMap =
        liouvillian H *
          (NormedSpace.exp (τ • (q⁻¹ • B)) - NormedSpace.exp (τ • B)).toLinearMap := by
      have h1 : τ • (q⁻¹ • B) = toCLM ((τ / q) • liouvillian H) := by
        rw [smul_smul, ← div_eq_mul_inv, toCLM_real_smul]
      have h2 : τ • B = toCLM (τ • liouvillian H) := (toCLM_real_smul τ _).symm
      change (B * (NormedSpace.exp (τ • (q⁻¹ • B)) - NormedSpace.exp (τ • B))).toLinearMap = _
      rw [h1, h2, ← toCLM_superOpExp, ← toCLM_superOpExp, ← toCLM_sub, ← toCLM_mul,
        toCLM_toLinearMap, toCLM_toLinearMap]
    rw [hmul_lin]
    refine (diamondNorm_mul_le _ _).trans ?_
    calc
      diamondNorm (liouvillian H) *
          diamondNorm (NormedSpace.exp (τ • (q⁻¹ • B)) - NormedSpace.exp (τ • B)).toLinearMap
          ≤ (2 * a) * (2 * a * (q⁻¹ - 1) * τ) :=
            mul_le_mul hdn_L hinner_dn (diamondNorm_nonneg _) (by positivity)
      _ = 4 * a ^ 2 * (q⁻¹ - 1) * τ := by ring
  rw [← hf_eq, ← hftc]
  refine (diamondNorm_intervalIntegral_le f' hs hf'_cont.continuousOn
    (M := fun τ ↦ 4 * a ^ 2 * (q⁻¹ - 1) * τ)
    (continuous_const.mul continuous_id).continuousOn hf'_bound).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hpow : ∫ τ in (0 : ℝ)..s, τ = s ^ 2 / 2 := by
    simp
  rw [hpow]
  exact le_of_eq (by ring)

end SingleFactorSparsification

section DeterministicR1oTrottDuhamel

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanCLM_real_smul (r : ℝ) (X : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (r • X) =
      r • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X := by
  ext v i
  simp [Complex.real_smul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Product of single-term exponentials `∏_{A ∈ l} exp(τ • L_A)`. -/
private noncomputable def expList (l : List (Matrix ι ι ℂ)) (τ : ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (l.map fun A ↦ superOpExp (τ • liouvillian A)).prod

/-- Effective generator `G_l(τ)` satisfying `(d/dτ) expList l τ = L_{G_l(τ)} * expList l τ`. -/
private noncomputable def genList : List (Matrix ι ι ℂ) → ℝ → Matrix ι ι ℂ
  | [], _ => 0
  | A :: t, τ => A + superOpExp (τ • liouvillian A) (genList t τ)

/-- First derivative `G_l'(τ)` of the effective generator. -/
private noncomputable def genListD1 : List (Matrix ι ι ℂ) → ℝ → Matrix ι ι ℂ
  | [], _ => 0
  | A :: t, τ => superOpExp (τ • liouvillian A) (liouvillian A (genList t τ) + genListD1 t τ)

/-- Second derivative `G_l''(τ)` of the effective generator. -/
private noncomputable def genListD2 : List (Matrix ι ι ℂ) → ℝ → Matrix ι ι ℂ
  | [], _ => 0
  | A :: t, τ =>
    superOpExp (τ • liouvillian A)
      (liouvillian A (liouvillian A (genList t τ)) +
        (2 : ℝ) • liouvillian A (genListD1 t τ) + genListD2 t τ)

private lemma expList_zero (l : List (Matrix ι ι ℂ)) : expList l 0 = 1 := by
  induction l with
  | nil => simp [expList]
  | cons A t ih =>
    change superOpExp ((0 : ℝ) • liouvillian A) * expList t 0 = 1
    rw [zero_smul, superOpExp_zero, ih]
    rfl

private lemma diamondNorm_expList_le_one {l : List (Matrix ι ι ℂ)}
    (hl : ∀ A ∈ l, A.IsHermitian) (τ : ℝ) :
    diamondNorm (expList l τ) ≤ 1 := by
  refine diamondNorm_listProd_le_one _ fun Φ hΦ ↦ ?_
  rcases List.mem_map.mp hΦ with ⟨A, hA, rfl⟩
  exact diamondNorm_superOpExp_smul_liouvillian_le_one (hl A hA) τ

private lemma genList_zero (l : List (Matrix ι ι ℂ)) : genList l 0 = l.sum := by
  induction l with
  | nil => simp [genList]
  | cons A t ih => simp [genList, ih]

private lemma genListD1_zero_append (u v : List (Matrix ι ι ℂ)) :
    genListD1 (u ++ v) 0 = genListD1 u 0 + genListD1 v 0 + liouvillian u.sum v.sum := by
  induction u with
  | nil =>
    have h0 : liouvillian (0 : Matrix ι ι ℂ) v.sum = 0 := by
      simp [liouvillian_apply]
    simp [genListD1, h0]
  | cons B u' ih =>
    simp only [List.cons_append, genListD1, zero_smul, superOpExp_zero, LinearMap.id_apply,
      genList_zero, List.sum_append, List.sum_cons, map_add, liouvillian_add,
      LinearMap.add_apply, ih]
    abel

private lemma genListD1_zero_add_reverse (l : List (Matrix ι ι ℂ)) :
    genListD1 l 0 + genListD1 l.reverse 0 = 0 := by
  induction l with
  | nil => simp [genListD1]
  | cons A t ih =>
    rw [List.reverse_cons, genListD1_zero_append]
    simp only [genListD1, zero_smul, superOpExp_zero, LinearMap.id_apply, genList_zero,
      List.sum_nil, map_zero, add_zero, List.sum_singleton, List.sum_reverse]
    have hanti : liouvillian A t.sum + liouvillian t.sum A = 0 := by
      ext i j
      simp only [Matrix.add_apply, liouvillian_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.zero_apply]
      ring
    calc
      (liouvillian A t.sum + genListD1 t 0) + (genListD1 t.reverse 0 + liouvillian t.sum A)
          = (liouvillian A t.sum + liouvillian t.sum A) + (genListD1 t 0 + genListD1 t.reverse 0) :=
            by abel
      _ = 0 + 0 := by rw [hanti, ih]
      _ = 0 := add_zero 0

private lemma hasDerivAt_genList (l : List (Matrix ι ι ℂ)) (τ : ℝ) :
    HasDerivAt (genList l) (genListD1 l τ) τ := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  induction l with
  | nil => simpa [genList, genListD1] using hasDerivAt_const τ (0 : Matrix ι ι ℂ)
  | cons A t ih =>
    have hgoal : genList (A :: t) =
        fun x : ℝ ↦ A + NormedSpace.exp (x • toCLM (liouvillian A)) (genList t x) := by
      funext x
      simp only [genList, superOpExp_apply, toCLM_real_smul]
    rw [hgoal]
    have hexp := hasDerivAt_exp_clm_apply_real (toCLM (liouvillian A)) ih
    have hadd := (hasDerivAt_const τ A).add hexp
    exact hadd.congr_deriv (by
      rw [zero_add]
      simp only [genListD1, superOpExp_apply, toCLM_real_smul, toCLM_apply])

private lemma hasDerivAt_genListD1 (l : List (Matrix ι ι ℂ)) (τ : ℝ) :
    HasDerivAt (genListD1 l) (genListD2 l τ) τ := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  induction l with
  | nil => simpa [genListD1, genListD2] using hasDerivAt_const τ (0 : Matrix ι ι ℂ)
  | cons A t ih =>
    have hg : HasDerivAt (genList t) (genListD1 t τ) τ := hasDerivAt_genList t τ
    have hinner : HasDerivAt (fun x : ℝ ↦ liouvillian A (genList t x) + genListD1 t x)
        (liouvillian A (genListD1 t τ) + genListD2 t τ) τ := by
      have h1 := hasDerivAt_const_clm_apply_real (toCLM (liouvillian A)) hg
      simp only [toCLM_apply] at h1
      exact h1.add ih
    have hexp := hasDerivAt_exp_clm_apply_real (toCLM (liouvillian A)) hinner
    have hgoal : genListD1 (A :: t) =
        fun x : ℝ ↦ NormedSpace.exp (x • toCLM (liouvillian A))
          (liouvillian A (genList t x) + genListD1 t x) := by
      funext x
      simp only [genListD1, superOpExp_apply, toCLM_real_smul]
    rw [hgoal]
    exact hexp.congr_deriv (by
      simp only [genListD2, superOpExp_apply, toCLM_real_smul, toCLM_apply]
      congr 1
      rw [map_add, show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      abel)

private lemma continuous_genListD1 (l : List (Matrix ι ι ℂ)) : Continuous (genListD1 l) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_genListD1 l τ).continuousAt

private lemma continuous_genListD2 (l : List (Matrix ι ι ℂ)) : Continuous (genListD2 l) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  induction l with
  | nil => simpa [genListD2] using continuous_const
  | cons A t ih =>
    have hg : Continuous (genList t) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_genList t τ).continuousAt
    have hg1 : Continuous (genListD1 t) := continuous_genListD1 t
    have hT : Continuous (fun x : ℝ ↦ NormedSpace.exp (x • toCLM (liouvillian A))) :=
      continuous_exp_smul (toCLM (liouvillian A))
    have hinner : Continuous (fun x : ℝ ↦
        (toCLM (liouvillian A)) ((toCLM (liouvillian A)) (genList t x)) +
          (2 : ℝ) • (toCLM (liouvillian A)) (genListD1 t x) + genListD2 t x) := by
      have hc1 : Continuous
          (fun x ↦ (toCLM (liouvillian A)) ((toCLM (liouvillian A)) (genList t x))) :=
        (toCLM (liouvillian A)).continuous.comp ((toCLM (liouvillian A)).continuous.comp hg)
      have hc2 : Continuous (fun x ↦ (2 : ℝ) • (toCLM (liouvillian A)) (genListD1 t x)) :=
        ((toCLM (liouvillian A)).continuous.comp hg1).const_smul (2 : ℝ)
      exact (hc1.add hc2).add ih
    have happly : Continuous (fun x : ℝ ↦
        NormedSpace.exp (x • toCLM (liouvillian A))
          ((toCLM (liouvillian A)) ((toCLM (liouvillian A)) (genList t x)) +
            (2 : ℝ) • (toCLM (liouvillian A)) (genListD1 t x) + genListD2 t x)) :=
      isBoundedBilinearMap_apply.continuous.comp (hT.prodMk hinner)
    have heq : genListD2 (A :: t) = fun x : ℝ ↦
        NormedSpace.exp (x • toCLM (liouvillian A))
          ((toCLM (liouvillian A)) ((toCLM (liouvillian A)) (genList t x)) +
            (2 : ℝ) • (toCLM (liouvillian A)) (genListD1 t x) + genListD2 t x) := by
      funext x
      simp only [genListD2, superOpExp_apply, toCLM_real_smul, toCLM_apply]
    rw [heq]
    exact happly

private lemma hasDerivAt_expList {l : List (Matrix ι ι ℂ)} (hl : ∀ A ∈ l, A.IsHermitian) (τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ toCLM (expList l x))
      (toCLM (liouvillian (genList l τ)) * toCLM (expList l τ)) τ := by
  induction l with
  | nil =>
    have hconst : (fun x : ℝ ↦ toCLM (expList ([] : List (Matrix ι ι ℂ)) x)) = fun _ ↦ 1 := by
      funext x; simp [expList, toCLM_one]
    have h0 : toCLM (liouvillian (genList ([] : List (Matrix ι ι ℂ)) τ)) = 0 := by
      ext ρ i j
      simp [genList, toCLM_apply, liouvillian_apply]
    rw [hconst, h0, zero_mul]
    exact hasDerivAt_const τ 1
  | cons A t ih =>
    have hA : A.IsHermitian := hl A List.mem_cons_self
    have ht : ∀ B ∈ t, B.IsHermitian := fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    have h1 : HasDerivAt (fun x : ℝ ↦ toCLM (superOpExp (x • liouvillian A)))
        (toCLM (liouvillian A) * toCLM (superOpExp (τ • liouvillian A))) τ := by
      have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (toCLM (liouvillian A)) τ
      convert h using 1
      · funext x; rw [toCLM_superOpExp, toCLM_real_smul]
      · rw [toCLM_superOpExp, toCLM_real_smul]
    have hprod := h1.mul (ih ht)
    have hfun : (fun x : ℝ ↦ toCLM (expList (A :: t) x)) =
        fun x : ℝ ↦ toCLM (superOpExp (x • liouvillian A)) * toCLM (expList t x) := by
      funext x
      simp only [expList, List.map_cons, List.prod_cons, toCLM_mul]
    rw [hfun]
    refine hprod.congr_deriv ?_
    rw [congrFun hfun τ]
    simp only [genList, liouvillian_add, toCLM_add, add_mul, mul_assoc]
    congr 1
    rw [← mul_assoc (toCLM (superOpExp (τ • liouvillian A))), ← toCLM_mul,
      superOpExp_conj_liouvillian hA τ (genList t τ), toCLM_mul, mul_assoc]

private lemma opNorm_genList_le {l : List (Matrix ι ι ℂ)} (hl : ∀ A ∈ l, A.IsHermitian) (τ : ℝ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (genList l τ)‖ ≤
      (l.map fun A ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖).sum := by
  induction l with
  | nil => simp [genList]
  | cons A t ih =>
    have hA : A.IsHermitian := hl A List.mem_cons_self
    have ht : ∀ B ∈ t, B.IsHermitian := fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    simp only [genList, List.map_cons, List.sum_cons, map_add]
    refine (norm_add_le _ _).trans ?_
    have hstep := (opNorm_superOpExp_smul_liouvillian_le hA τ (genList t τ)).trans (ih ht)
    linarith

private lemma opNorm_genListD1_le {l : List (Matrix ι ι ℂ)} (hl : ∀ A ∈ l, A.IsHermitian) (τ : ℝ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (genListD1 l τ)‖ ≤
      2 * listPairSum (l.map fun A ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖) := by
  induction l with
  | nil => simp [genListD1, listPairSum]
  | cons A t ih =>
    have hA : A.IsHermitian := hl A List.mem_cons_self
    have ht : ∀ B ∈ t, B.IsHermitian := fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    simp only [genListD1, List.map_cons, listPairSum]
    refine (opNorm_superOpExp_smul_liouvillian_le hA τ _).trans ?_
    rw [map_add]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (liouvillian A (genList t τ))‖ ≤
        2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
          (t.map fun B ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖).sum :=
      (opNorm_liouvillian_apply_le A (genList t τ)).trans <|
        mul_le_mul_of_nonneg_left (opNorm_genList_le ht τ) (by positivity)
    have h2 := ih ht
    linarith

private lemma opNorm_genListD2_le {l : List (Matrix ι ι ℂ)} (hl : ∀ A ∈ l, A.IsHermitian) (τ : ℝ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (genListD2 l τ)‖ ≤
      4 * listSqPairSum (l.map fun A ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖) +
        8 * listTripleSum (l.map fun A ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖) := by
  induction l with
  | nil => simp [genListD2, listSqPairSum, listTripleSum]
  | cons A t ih =>
    have hA : A.IsHermitian := hl A List.mem_cons_self
    have ht : ∀ B ∈ t, B.IsHermitian := fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    simp only [genListD2, List.map_cons, listSqPairSum, listTripleSum]
    refine (opNorm_superOpExp_smul_liouvillian_le hA τ _).trans ?_
    rw [map_add, map_add]
    refine (norm_add_le _ _).trans ?_
    have h12 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (liouvillian A (liouvillian A (genList t τ))) +
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          ((2 : ℝ) • liouvillian A (genListD1 t τ))‖ ≤
        4 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ ^ 2 *
          (t.map fun B ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖).sum +
        8 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
          listPairSum (t.map fun B ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖) := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (liouvillian A (liouvillian A (genList t τ)))‖ ≤
          4 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ ^ 2 *
            (t.map fun B ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖).sum := by
        calc
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (liouvillian A (liouvillian A (genList t τ)))‖
              ≤ 2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
                ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (liouvillian A (genList t τ))‖ :=
                opNorm_liouvillian_apply_le _ _
          _ ≤ 2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
                (2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
                  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (genList t τ)‖) :=
                mul_le_mul_of_nonneg_left (opNorm_liouvillian_apply_le _ _) (by positivity)
          _ ≤ 2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
                (2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
                  (t.map fun B ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖).sum) := by
                gcongr
                exact opNorm_genList_le ht τ
          _ = 4 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ ^ 2 *
                (t.map fun B ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖).sum := by ring
      have h2 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            ((2 : ℝ) • liouvillian A (genListD1 t τ))‖ ≤
          8 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
            listPairSum (t.map fun B ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖) := by
        rw [toEuclideanCLM_real_smul, norm_smul, Real.norm_of_nonneg zero_le_two]
        calc
          2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (liouvillian A (genListD1 t τ))‖
              ≤ 2 * (2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
                  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (genListD1 t τ)‖) :=
                mul_le_mul_of_nonneg_left (opNorm_liouvillian_apply_le _ _) zero_le_two
          _ ≤ 2 * (2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
                  (2 * listPairSum (t.map fun B ↦
                    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖))) := by
                gcongr
                exact opNorm_genListD1_le ht τ
          _ = 8 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
                listPairSum (t.map fun B ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖) := by ring
      linarith
    have h3 := ih ht
    linarith

private lemma diamondNorm_expList_sub_exp_sum_le {l : List (Matrix ι ι ℂ)}
    (hl : ∀ A ∈ l, A.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    diamondNorm (expList l s - superOpExp (s • liouvillian l.sum)) ≤
      2 * s ^ 2 * listPairSum (l.map fun A ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  set Hsum := l.sum
  have hHsum : Hsum.IsHermitian := by
    induction l with
    | nil => simp [Hsum, Matrix.IsHermitian]
    | cons A t ih =>
      simp only [Hsum, List.sum_cons]
      exact (hl A List.mem_cons_self).add (ih fun B hB ↦ hl B (List.mem_cons_of_mem A hB))
  set Ltot : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := toCLM (liouvillian Hsum)
  set P := listPairSum (l.map fun A ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖)
  have hgen_diff : ∀ τ ∈ Set.Icc 0 s,
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (genList l τ - Hsum)‖ ≤ 2 * P * τ := fun τ hτ ↦ by
    have h := norm_le_of_first_deriv_bound (f := fun x ↦ genList l x - Hsum) (f' := genListD1 l)
      (C := 2 * P) (s := τ) hτ.1 (by simp [genList_zero, Hsum])
      (fun x ↦ (hasDerivAt_genList l x).sub_const Hsum)
      (continuous_genListD1 l)
      (fun x _ ↦ by
        simpa only [Matrix.cstar_norm_def] using opNorm_genListD1_le hl x)
    simpa only [Matrix.cstar_norm_def] using h
  let F : ℝ → (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) := fun τ ↦
    NormedSpace.exp ((s - τ) • Ltot) *
      (toCLM (expList l τ) - NormedSpace.exp (τ • Ltot))
  let F' : ℝ → (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) := fun τ ↦
    NormedSpace.exp ((s - τ) • Ltot) *
      toCLM (liouvillian (genList l τ - Hsum)) * toCLM (expList l τ)
  have hF0 : F 0 = 0 := by simp [F, expList_zero, toCLM_one]
  have hFs : F s = toCLM (expList l s) - NormedSpace.exp (s • Ltot) := by simp [F]
  have hF_deriv : ∀ τ : ℝ, HasDerivAt F (F' τ) τ := fun τ ↦ by
    have hE1 := hasDerivAt_exp_sub_smul Ltot s τ
    have hE2 : HasDerivAt (fun x : ℝ ↦ toCLM (expList l x) - NormedSpace.exp (x • Ltot))
        (toCLM (liouvillian (genList l τ)) * toCLM (expList l τ) -
          Ltot * NormedSpace.exp (τ • Ltot)) τ :=
      (hasDerivAt_expList hl τ).sub (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Ltot τ)
    have hmul := hE1.mul hE2
    refine hmul.congr_deriv ?_
    simp only [F', liouvillian_sub, toCLM_sub, mul_neg, neg_mul, mul_sub, sub_mul, mul_assoc]
    abel
  have hF'_cont : Continuous F' := by
    have h1 : Continuous (fun τ : ℝ ↦ NormedSpace.exp ((s - τ) • Ltot)) :=
      continuous_exp_sub_smul Ltot s
    have h2 : Continuous (fun τ : ℝ ↦ toCLM (liouvillian (genList l τ - Hsum))) := by
      let Φ : Matrix ι ι ℂ →ₗ[ℂ] (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :=
        { toFun := fun X ↦ toCLM (liouvillian X)
          map_add' := fun X Y ↦ by rw [liouvillian_add, toCLM_add]
          map_smul' := fun c X ↦ by rw [liouvillian_smul, toCLM_smul]; rfl }
      have hgen_cont : Continuous (fun τ : ℝ ↦ genList l τ - Hsum) :=
        (continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_genList l τ).continuousAt).sub
          continuous_const
      exact Φ.toContinuousLinearMap.continuous.comp hgen_cont
    have h3 : Continuous (fun τ : ℝ ↦ toCLM (expList l τ)) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_expList hl τ).continuousAt
    exact (h1.mul h2).mul h3
  have hftc : ∫ τ in (0 : ℝ)..s, F' τ = F s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hF_deriv τ) (hF'_cont.intervalIntegrable 0 s)
    simpa [hF0] using h
  have hFs_lin : (F s).toLinearMap = expList l s - superOpExp (s • liouvillian Hsum) := by
    rw [hFs, ← toCLM_real_smul, ← toCLM_superOpExp, ← toCLM_sub, toCLM_toLinearMap]
  rw [← hFs_lin, ← hftc]
  refine (diamondNorm_intervalIntegral_le F' hs hF'_cont.continuousOn
    (M := fun τ ↦ (4 * P) * τ) (continuous_const.mul continuous_id).continuousOn
    fun τ hτ ↦ ?_).trans ?_
  · have hlin : (F' τ).toLinearMap =
        superOpExp ((s - τ) • liouvillian Hsum) *
          liouvillian (genList l τ - Hsum) * expList l τ := by
      simp only [F', Ltot, ← toCLM_real_smul, ← toCLM_superOpExp, ← toCLM_mul, toCLM_toLinearMap]
    rw [hlin]
    calc
      diamondNorm (superOpExp ((s - τ) • liouvillian Hsum) *
            liouvillian (genList l τ - Hsum) * expList l τ)
          ≤ diamondNorm (superOpExp ((s - τ) • liouvillian Hsum) *
              liouvillian (genList l τ - Hsum)) * diamondNorm (expList l τ) :=
            diamondNorm_mul_le _ _
      _ ≤ (diamondNorm (superOpExp ((s - τ) • liouvillian Hsum)) *
            diamondNorm (liouvillian (genList l τ - Hsum))) * 1 :=
            mul_le_mul (diamondNorm_mul_le _ _) (diamondNorm_expList_le_one hl τ)
              (diamondNorm_nonneg _) (mul_nonneg (diamondNorm_nonneg _) (diamondNorm_nonneg _))
      _ ≤ (1 * (2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (genList l τ - Hsum)‖)) * 1 := by
            gcongr
            · exact diamondNorm_nonneg _
            · exact diamondNorm_superOpExp_smul_liouvillian_le_one hHsum (s - τ)
            · exact diamondNorm_liouvillian_le _
      _ ≤ (1 * (2 * (2 * P * τ))) * 1 := by
            gcongr
            exact hgen_diff τ hτ
      _ = (4 * P) * τ := by ring
  · rw [intervalIntegral.integral_const_mul]
    have hpow : ∫ τ in (0 : ℝ)..s, τ = s ^ 2 / 2 := by
      simp
    rw [hpow]
    exact le_of_eq (by ring)

end DeterministicR1oTrottDuhamel

section PublicDeterministicBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Deterministic R1oTrott single-step diamond-norm error bound**:
for Hermitian `P_j` with `‖P_j‖_∞ ≤ 1`, `0 ≤ h_j`, and `0 ≤ s`,
`‖E_s^{det} - exp(s L)‖_◇ ≤ (2/3) s³ S(h², h) + (4/9) s³ S(h, h, h) + (1/2) s⁴ S(h, h)²`. -/
theorem diamondNorm_detR1oTrottStep_sub_exp_le {L : ℕ}
    {P : Fin L → Matrix ι ι ℂ} {h : Fin L → ℝ} {s : ℝ}
    (hP_herm : ∀ j, (P j).IsHermitian)
    (hP_norm : ∀ j, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P j)‖ ≤ 1)
    (hh : ∀ j, 0 ≤ h j) (hs : 0 ≤ s) :
    diamondNorm (detR1oTrottStep P h s - superOpExp (s • totalLiouvillian P h)) ≤
      (2 / 3) * s ^ 3 * distinctSum2 (fun j ↦ h j ^ 2) h +
        (4 / 9) * s ^ 3 * distinctSum3 h h h +
        (1 / 2) * s ^ 4 * distinctSum2 h h ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  set l : List (Matrix ι ι ℂ) := (List.finRange L).map (termHamiltonian P h)
  have hl_herm : ∀ A ∈ l, A.IsHermitian := fun A hA ↦ by
    rcases List.mem_map.mp hA with ⟨j, _, rfl⟩
    exact termHamiltonian_isHermitian hP_herm j
  have hl_rev_herm : ∀ A ∈ l.reverse, A.IsHermitian := fun A hA ↦
    hl_herm A (List.mem_reverse.mp hA)
  have hl_sum : l.sum = totalHamiltonian P h := by
    rw [totalHamiltonian_eq_sum]
    simp only [l, ← Fin.sum_univ_def]
  have hl_rev_sum : l.reverse.sum = totalHamiltonian P h := by
    rw [List.sum_reverse, hl_sum]
  have hH_herm : (totalHamiltonian P h).IsHermitian := totalHamiltonian_isHermitian hP_herm
  have hdet_eq : ∀ τ : ℝ, detR1oTrottStep P h τ =
      ((1 / 2 : ℝ)) • (expList l τ + expList l.reverse τ) := fun τ ↦ by
    rw [detR1oTrottStep_eq, detForward_eq, detBackward_eq]
    congr 1
    simp only [expList, l, List.map_reverse, List.map_map, Function.comp_def,
      ← termLiouvillian_eq_liouvillian]
  have hF2 : List.Forall₂ (fun x y ↦ 0 ≤ x ∧ x ≤ y)
      (l.map fun A ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖)
      ((List.finRange L).map h) := by
    simp only [l, List.map_map]
    exact list_forall₂_map (List.finRange L)
      (fun j ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (termHamiltonian P h j)‖) h
      fun j _ ↦ ⟨norm_nonneg _, opNorm_termHamiltonian_le hP_norm hh j⟩
  have hF2_rev : List.Forall₂ (fun x y ↦ 0 ≤ x ∧ x ≤ y)
      (l.reverse.map fun A ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖)
      ((List.finRange L).map h).reverse := by
    rw [List.map_reverse]
    exact List.forall₂_reverse_iff.mpr hF2
  have hpair_le :
      listPairSum (l.map fun A ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖) ≤
        distinctSum2 h h / 2 := by
    have h1 := listPairSum_mono hF2
    have h2 := two_mul_listPairSum_finRange h
    linarith
  have hpair_rev_le :
      listPairSum (l.reverse.map fun A ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖) ≤
        distinctSum2 h h / 2 := by
    rw [List.map_reverse, listPairSum_reverse]
    exact hpair_le
  set C2 : ℝ := 2 * distinctSum2 (fun j ↦ h j ^ 2) h + (4 / 3) * distinctSum3 h h h
  have hS2_nonneg : 0 ≤ distinctSum2 h h := distinctSum2_nonneg hh hh
  let gSym : ℝ → Matrix ι ι ℂ := fun τ ↦
    ((1 / 2 : ℝ)) • ((genList l τ - totalHamiltonian P h) +
      (genList l.reverse τ - totalHamiltonian P h))
  let gSym1 : ℝ → Matrix ι ι ℂ := fun τ ↦
    ((1 / 2 : ℝ)) • (genListD1 l τ + genListD1 l.reverse τ)
  let gSym2 : ℝ → Matrix ι ι ℂ := fun τ ↦
    ((1 / 2 : ℝ)) • (genListD2 l τ + genListD2 l.reverse τ)
  have hgSym_bound : ∀ τ ∈ Set.Icc 0 s,
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (gSym τ)‖ ≤ C2 * τ ^ 2 / 2 := fun τ hτ ↦ by
    have hbound2 : ∀ u ∈ Set.Icc 0 τ, ‖gSym2 u‖ ≤ C2 := fun u _ ↦ by
      change ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (gSym2 u)‖ ≤ C2
      simp only [gSym2, toEuclideanCLM_real_smul, map_add, norm_smul]
      have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
      have hd1 := opNorm_genListD2_le hl_herm u
      have hd2 := opNorm_genListD2_le hl_rev_herm u
      have hsq1 := listSqPairSum_mono hF2
      have hsq2 := listSqPairSum_mono hF2_rev
      have htr1 := listTripleSum_mono hF2
      have htr2 := listTripleSum_mono hF2_rev
      have hsq_eq := listSqPairSum_add_reverse_finRange h
      have htr_eq := six_mul_listTripleSum_finRange h
      have htr_rev := listTripleSum_reverse ((List.finRange L).map h)
      simp only [C2]
      linarith
    have h := norm_le_of_second_deriv_bound (f := gSym) (f' := gSym1) (f'' := gSym2)
      (C := C2) (s := τ) hτ.1
      (by simp [gSym, genList_zero, hl_sum, hl_rev_sum])
      (by simp only [gSym1, genListD1_zero_add_reverse, smul_zero])
      (fun x ↦ (((hasDerivAt_genList l x).sub_const _).add
        ((hasDerivAt_genList l.reverse x).sub_const _)).const_smul (1 / 2 : ℝ))
      (fun x ↦ ((hasDerivAt_genListD1 l x).add
        (hasDerivAt_genListD1 l.reverse x)).const_smul (1 / 2 : ℝ))
      (((continuous_genListD1 l).add (continuous_genListD1 l.reverse)).const_smul (1 / 2 : ℝ))
      (((continuous_genListD2 l).add (continuous_genListD2 l.reverse)).const_smul (1 / 2 : ℝ))
      hbound2
    simpa only [Matrix.cstar_norm_def] using h
  have hgen_fwd : ∀ τ ∈ Set.Icc 0 s,
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (genList l τ - totalHamiltonian P h)‖ ≤
        distinctSum2 h h * τ := fun τ hτ ↦ by
    have h := norm_le_of_first_deriv_bound (f := fun x ↦ genList l x - totalHamiltonian P h)
      (f' := genListD1 l) (C := distinctSum2 h h) (s := τ) hτ.1 (by simp [genList_zero, hl_sum])
      (fun x ↦ (hasDerivAt_genList l x).sub_const _) (continuous_genListD1 l)
      (fun x _ ↦ by
        change ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (genListD1 l x)‖ ≤ distinctSum2 h h
        exact (opNorm_genListD1_le hl_herm x).trans (by linarith))
    simpa only [Matrix.cstar_norm_def] using h
  have hgen_bwd : ∀ τ ∈ Set.Icc 0 s,
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (genList l.reverse τ - totalHamiltonian P h)‖ ≤
        distinctSum2 h h * τ := fun τ hτ ↦ by
    have h := norm_le_of_first_deriv_bound
      (f := fun x ↦ genList l.reverse x - totalHamiltonian P h)
      (f' := genListD1 l.reverse) (C := distinctSum2 h h) (s := τ) hτ.1
      (by simp [genList_zero, hl_rev_sum])
      (fun x ↦ (hasDerivAt_genList l.reverse x).sub_const _) (continuous_genListD1 l.reverse)
      (fun x _ ↦ by
        change ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (genListD1 l.reverse x)‖ ≤ distinctSum2 h h
        exact (opNorm_genListD1_le hl_rev_herm x).trans (by linarith))
    simpa only [Matrix.cstar_norm_def] using h
  set Ltot : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := toCLM (totalLiouvillian P h)
  have hLtot_eq : totalLiouvillian P h = liouvillian (totalHamiltonian P h) :=
    totalLiouvillian_eq_liouvillian_totalHamiltonian P h
  let D : ℝ → (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) := fun τ ↦
    ((1 / 2 : ℝ)) • (toCLM (expList l τ) + toCLM (expList l.reverse τ)) -
      NormedSpace.exp (τ • Ltot)
  let F : ℝ → (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) := fun τ ↦
    NormedSpace.exp ((s - τ) • Ltot) * D τ
  let F' : ℝ → (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) := fun τ ↦
    NormedSpace.exp ((s - τ) • Ltot) *
      (toCLM (liouvillian (gSym τ)) * NormedSpace.exp (τ • Ltot) +
        ((1 / 2 : ℝ)) •
          (toCLM (liouvillian (genList l τ - totalHamiltonian P h)) *
            (toCLM (expList l τ) - NormedSpace.exp (τ • Ltot))) +
        ((1 / 2 : ℝ)) •
          (toCLM (liouvillian (genList l.reverse τ - totalHamiltonian P h)) *
            (toCLM (expList l.reverse τ) - NormedSpace.exp (τ • Ltot))))
  have hF0 : F 0 = 0 := by
    simp only [F, D, expList_zero, toCLM_one, zero_smul, NormedSpace.exp_zero]
    rw [show ((1 / 2 : ℝ)) • ((1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) + 1) = 1 by
      rw [← two_smul ℝ (1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ), smul_smul]; norm_num]
    simp
  have hFs : (F s).toLinearMap =
      detR1oTrottStep P h s - superOpExp (s • totalLiouvillian P h) := by
    simp only [F, D, sub_self, zero_smul, NormedSpace.exp_zero, one_mul, hdet_eq]
    rw [← toCLM_real_smul, ← toCLM_superOpExp, ← toCLM_add, ← toCLM_real_smul, ← toCLM_sub,
      toCLM_toLinearMap]
  have hF_deriv : ∀ τ : ℝ, HasDerivAt F (F' τ) τ := fun τ ↦ by
    have hE1 := hasDerivAt_exp_sub_smul Ltot s τ
    have hD : HasDerivAt D
        (((1 / 2 : ℝ)) • (toCLM (liouvillian (genList l τ)) * toCLM (expList l τ) +
            toCLM (liouvillian (genList l.reverse τ)) * toCLM (expList l.reverse τ)) -
          Ltot * NormedSpace.exp (τ • Ltot)) τ :=
      (((hasDerivAt_expList hl_herm τ).add (hasDerivAt_expList hl_rev_herm τ)).const_smul
        (1 / 2 : ℝ)).sub (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Ltot τ)
    have hmul := hE1.mul hD
    refine hmul.congr_deriv ?_
    have hinner_eq :
        (-Ltot) * D τ +
          (((1 / 2 : ℝ)) • (toCLM (liouvillian (genList l τ)) * toCLM (expList l τ) +
              toCLM (liouvillian (genList l.reverse τ)) * toCLM (expList l.reverse τ)) -
            Ltot * NormedSpace.exp (τ • Ltot)) =
        toCLM (liouvillian (gSym τ)) * NormedSpace.exp (τ • Ltot) +
          ((1 / 2 : ℝ)) •
            (toCLM (liouvillian (genList l τ - totalHamiltonian P h)) *
              (toCLM (expList l τ) - NormedSpace.exp (τ • Ltot))) +
          ((1 / 2 : ℝ)) •
            (toCLM (liouvillian (genList l.reverse τ - totalHamiltonian P h)) *
              (toCLM (expList l.reverse τ) - NormedSpace.exp (τ • Ltot))) := by
      set A1 := toCLM (liouvillian (genList l τ - totalHamiltonian P h))
      set A2 := toCLM (liouvillian (genList l.reverse τ - totalHamiltonian P h))
      set E1 := toCLM (expList l τ)
      set E2 := toCLM (expList l.reverse τ)
      set U := NormedSpace.exp (τ • Ltot)
      have hG1 : toCLM (liouvillian (genList l τ)) = A1 + Ltot := by
        simp only [A1, Ltot, hLtot_eq, liouvillian_sub, toCLM_sub, sub_add_cancel]
      have hG2 : toCLM (liouvillian (genList l.reverse τ)) = A2 + Ltot := by
        simp only [A2, Ltot, hLtot_eq, liouvillian_sub, toCLM_sub, sub_add_cancel]
      have hSym : toCLM (liouvillian (gSym τ)) = ((1 / 2 : ℝ)) • (A1 + A2) := by
        simp only [gSym, A1, A2, liouvillian_real_smul, liouvillian_add, toCLM_real_smul, toCLM_add]
      have hD_eq : D τ = ((1 / 2 : ℝ)) • (E1 + E2) - U := rfl
      rw [hD_eq, hG1, hG2, hSym]
      simp only [neg_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
        smul_add, smul_sub, smul_neg]
      abel
    calc
      NormedSpace.exp ((s - τ) • Ltot) * (-Ltot) * D τ +
          NormedSpace.exp ((s - τ) • Ltot) *
            (((1 / 2 : ℝ)) • (toCLM (liouvillian (genList l τ)) * toCLM (expList l τ) +
                toCLM (liouvillian (genList l.reverse τ)) * toCLM (expList l.reverse τ)) -
              Ltot * NormedSpace.exp (τ • Ltot))
          = NormedSpace.exp ((s - τ) • Ltot) *
              ((-Ltot) * D τ +
                (((1 / 2 : ℝ)) • (toCLM (liouvillian (genList l τ)) * toCLM (expList l τ) +
                    toCLM (liouvillian (genList l.reverse τ)) * toCLM (expList l.reverse τ)) -
                  Ltot * NormedSpace.exp (τ • Ltot))) := by rw [mul_assoc, ← mul_add]
      _ = F' τ := by rw [hinner_eq]
  have hF'_cont : Continuous F' := by
    let Φ : Matrix ι ι ℂ →ₗ[ℂ] (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :=
      { toFun := fun X ↦ toCLM (liouvillian X)
        map_add' := fun X Y ↦ by rw [liouvillian_add, toCLM_add]
        map_smul' := fun c X ↦ by rw [liouvillian_smul, toCLM_smul]; rfl }
    have hΦ : Continuous Φ.toContinuousLinearMap := Φ.toContinuousLinearMap.continuous
    have hg1 : Continuous (genList l) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_genList l τ).continuousAt
    have hg2 : Continuous (genList l.reverse) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_genList l.reverse τ).continuousAt
    have hE1 : Continuous (fun τ : ℝ ↦ toCLM (expList l τ)) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_expList hl_herm τ).continuousAt
    have hE2 : Continuous (fun τ : ℝ ↦ toCLM (expList l.reverse τ)) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_expList hl_rev_herm τ).continuousAt
    have hU : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • Ltot)) :=
      continuous_exp_smul Ltot
    have hUs : Continuous (fun τ : ℝ ↦ NormedSpace.exp ((s - τ) • Ltot)) :=
      continuous_exp_sub_smul Ltot s
    have hA0 : Continuous (fun τ : ℝ ↦ toCLM (liouvillian (gSym τ))) :=
      hΦ.comp (((hg1.sub continuous_const).add (hg2.sub continuous_const)).const_smul (1 / 2 : ℝ))
    have hA1 : Continuous (fun τ : ℝ ↦ toCLM (liouvillian (genList l τ - totalHamiltonian P h))) :=
      hΦ.comp (hg1.sub continuous_const)
    have hA2 : Continuous (fun τ : ℝ ↦
        toCLM (liouvillian (genList l.reverse τ - totalHamiltonian P h))) :=
      hΦ.comp (hg2.sub continuous_const)
    exact hUs.mul (((hA0.mul hU).add ((hA1.mul (hE1.sub hU)).const_smul (1 / 2 : ℝ))).add
      ((hA2.mul (hE2.sub hU)).const_smul (1 / 2 : ℝ)))
  have hftc : ∫ τ in (0 : ℝ)..s, F' τ = F s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hF_deriv τ) (hF'_cont.intervalIntegrable 0 s)
    simpa [hF0] using h
  rw [← hFs, ← hftc]
  let M : ℝ → ℝ := fun τ ↦ C2 * τ ^ 2 + 2 * distinctSum2 h h ^ 2 * τ ^ 3
  have hM_cont : ContinuousOn M (Set.Icc 0 s) :=
    ((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul (continuous_pow 3))).continuousOn
  refine (diamondNorm_intervalIntegral_le F' hs hF'_cont.continuousOn hM_cont fun τ hτ ↦ ?_).trans
    ?_
  · have hlin : (F' τ).toLinearMap =
        superOpExp ((s - τ) • totalLiouvillian P h) *
          (liouvillian (gSym τ) * superOpExp (τ • totalLiouvillian P h) +
            ((1 / 2 : ℝ)) • (liouvillian (genList l τ - totalHamiltonian P h) *
              (expList l τ - superOpExp (τ • totalLiouvillian P h))) +
            ((1 / 2 : ℝ)) • (liouvillian (genList l.reverse τ - totalHamiltonian P h) *
              (expList l.reverse τ - superOpExp (τ • totalLiouvillian P h)))) := by
      simp only [F', Ltot, ← toCLM_real_smul, ← toCLM_superOpExp, ← toCLM_sub, ← toCLM_mul,
        ← toCLM_add, toCLM_toLinearMap]
    rw [hlin]
    have hUs_le : diamondNorm (superOpExp ((s - τ) • totalLiouvillian P h)) ≤ 1 := by
      rw [hLtot_eq]; exact diamondNorm_superOpExp_smul_liouvillian_le_one hH_herm (s - τ)
    have hU_le : diamondNorm (superOpExp (τ • totalLiouvillian P h)) ≤ 1 := by
      rw [hLtot_eq]; exact diamondNorm_superOpExp_smul_liouvillian_le_one hH_herm τ
    have hterm0 : diamondNorm (liouvillian (gSym τ) * superOpExp (τ • totalLiouvillian P h)) ≤
        C2 * τ ^ 2 := by
      calc
        diamondNorm (liouvillian (gSym τ) * superOpExp (τ • totalLiouvillian P h))
            ≤ diamondNorm (liouvillian (gSym τ)) *
              diamondNorm (superOpExp (τ • totalLiouvillian P h)) := diamondNorm_mul_le _ _
        _ ≤ (2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (gSym τ)‖) * 1 :=
              mul_le_mul (diamondNorm_liouvillian_le _) hU_le (diamondNorm_nonneg _)
                (by positivity)
        _ ≤ (2 * (C2 * τ ^ 2 / 2)) * 1 := by
              gcongr
              exact hgSym_bound τ hτ
        _ = C2 * τ ^ 2 := by ring
    have hdiff_fwd : diamondNorm (expList l τ - superOpExp (τ • totalLiouvillian P h)) ≤
        τ ^ 2 * distinctSum2 h h := by
      rw [hLtot_eq, ← hl_sum]
      refine (diamondNorm_expList_sub_exp_sum_le hl_herm hτ.1).trans ?_
      have h1 : 0 ≤ τ ^ 2 := sq_nonneg τ
      nlinarith [hpair_le]
    have hdiff_bwd : diamondNorm (expList l.reverse τ - superOpExp (τ • totalLiouvillian P h)) ≤
        τ ^ 2 * distinctSum2 h h := by
      rw [hLtot_eq, ← hl_rev_sum]
      refine (diamondNorm_expList_sub_exp_sum_le hl_rev_herm hτ.1).trans ?_
      have h1 : 0 ≤ τ ^ 2 := sq_nonneg τ
      nlinarith [hpair_rev_le]
    have hterm1 :
        diamondNorm (liouvillian (genList l τ - totalHamiltonian P h) *
            (expList l τ - superOpExp (τ • totalLiouvillian P h))) ≤
          2 * distinctSum2 h h ^ 2 * τ ^ 3 := by
      have h1 : diamondNorm (liouvillian (genList l τ - totalHamiltonian P h)) ≤
          2 * (distinctSum2 h h * τ) :=
        (diamondNorm_liouvillian_le _).trans (mul_le_mul_of_nonneg_left (hgen_fwd τ hτ) zero_le_two)
      calc
        diamondNorm (liouvillian (genList l τ - totalHamiltonian P h) *
              (expList l τ - superOpExp (τ • totalLiouvillian P h)))
            ≤ diamondNorm (liouvillian (genList l τ - totalHamiltonian P h)) *
              diamondNorm (expList l τ - superOpExp (τ • totalLiouvillian P h)) :=
              diamondNorm_mul_le _ _
        _ ≤ (2 * (distinctSum2 h h * τ)) * (τ ^ 2 * distinctSum2 h h) :=
              mul_le_mul h1 hdiff_fwd (diamondNorm_nonneg _)
                (mul_nonneg zero_le_two (mul_nonneg hS2_nonneg hτ.1))
        _ = 2 * distinctSum2 h h ^ 2 * τ ^ 3 := by ring
    have hterm2 :
        diamondNorm (liouvillian (genList l.reverse τ - totalHamiltonian P h) *
            (expList l.reverse τ - superOpExp (τ • totalLiouvillian P h))) ≤
          2 * distinctSum2 h h ^ 2 * τ ^ 3 := by
      have h1 : diamondNorm (liouvillian (genList l.reverse τ - totalHamiltonian P h)) ≤
          2 * (distinctSum2 h h * τ) :=
        (diamondNorm_liouvillian_le _).trans (mul_le_mul_of_nonneg_left (hgen_bwd τ hτ) zero_le_two)
      calc
        diamondNorm (liouvillian (genList l.reverse τ - totalHamiltonian P h) *
              (expList l.reverse τ - superOpExp (τ • totalLiouvillian P h)))
            ≤ diamondNorm (liouvillian (genList l.reverse τ - totalHamiltonian P h)) *
              diamondNorm (expList l.reverse τ - superOpExp (τ • totalLiouvillian P h)) :=
              diamondNorm_mul_le _ _
        _ ≤ (2 * (distinctSum2 h h * τ)) * (τ ^ 2 * distinctSum2 h h) :=
              mul_le_mul h1 hdiff_bwd (diamondNorm_nonneg _)
                (mul_nonneg zero_le_two (mul_nonneg hS2_nonneg hτ.1))
        _ = 2 * distinctSum2 h h ^ 2 * τ ^ 3 := by ring
    refine (diamondNorm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right hUs_le (diamondNorm_nonneg _)).trans ?_
    rw [one_mul]
    refine (diamondNorm_add_le _ _).trans ?_
    have hadd1 := diamondNorm_add_le
      (liouvillian (gSym τ) * superOpExp (τ • totalLiouvillian P h))
      (((1 / 2 : ℝ)) • (liouvillian (genList l τ - totalHamiltonian P h) *
        (expList l τ - superOpExp (τ • totalLiouvillian P h))))
    rw [diamondNorm_real_smul, abs_of_nonneg (by positivity)] at hadd1
    rw [diamondNorm_real_smul, abs_of_nonneg (by positivity)]
    change _ ≤ C2 * τ ^ 2 + 2 * distinctSum2 h h ^ 2 * τ ^ 3
    linarith
  · simp only [M]
    have hi1 : IntervalIntegrable (fun τ : ℝ ↦ C2 * τ ^ 2) MeasureTheory.volume 0 s :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 s
    have hi2 : IntervalIntegrable (fun τ : ℝ ↦ 2 * distinctSum2 h h ^ 2 * τ ^ 3)
        MeasureTheory.volume 0 s :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 s
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hp2 : ∫ τ in (0 : ℝ)..s, τ ^ 2 = s ^ 3 / 3 := by
      rw [integral_pow]; norm_num
    have hp3 : ∫ τ in (0 : ℝ)..s, τ ^ 3 = s ^ 4 / 4 := by
      rw [integral_pow]; norm_num
    rw [hp2, hp3]
    simp only [C2]
    exact le_of_eq (by ring)

end PublicDeterministicBound

end Papers.arxiv_1910_06255
