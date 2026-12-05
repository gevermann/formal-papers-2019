module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mongkhon Tuntapthai, "Bounds to the Normal
   Approximation for Linear Recursions with Two Effects", arXiv:1911.06444v1,
   https://arxiv.org/abs/1911.06444. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_06444.Defs

import Papers.arxiv_1911_06444.AuxiliaryBounds
import Papers.arxiv_1911_06444.GoldsteinSingle
import Papers.arxiv_1911_06444.SteinZeroBiasBridge
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Normal Approximation Bounds for Linear Recursions with Two Effects

Main theorem (Theorem 1.4) and Lemma 2.2 of `arXiv:1911.06444v1` under standard Lean axioms. For
`Z_n = X_n + Y_n` formed from two independent approximately linear hierarchical recursions
satisfying Conditions 1.1 and 1.2, the cross-effect contraction conditions `ψ_{X,Y,Λ} < 1` and
`ψ_{Y,X,Δ} < 1`, and the variance balance condition, the standardized iterates `\widetilde{Z}_n`
converge geometrically to the standard normal distribution in `1`-Wasserstein zero-bias distance,
`1`-Wasserstein Gaussian distance, and `L¹(ℝ)` CDF distance.

## Main declarations

* `Papers.arxiv_1911_06444.bound_uNext_zeroBias`: Lemma 2.2 zero-bias `W₁` bound for `U_{n+1}`.
* `Papers.arxiv_1911_06444.bound_betaTerm`: geometric decay of the Stein remainder `β_n`.
* `Papers.arxiv_1911_06444.two_effect_normal_approx_zeroBias`: geometric decay of
  `W₁(ℒ(\widetilde{Z}_n), ℒ(\widetilde{Z}_n*))`.
* `Papers.arxiv_1911_06444.two_effect_normal_approx_wasserstein`: geometric decay of
  `W₁(ℒ(\widetilde{Z}_n), N(0, 1))`.
* `Papers.arxiv_1911_06444.two_effect_normal_approx_cdf`: Theorem 1.4 geometric decay of
  `∫ |F_{\widetilde{Z}_n}(t) - Φ(t)| dt`.

## Source correspondence

* Section 1 (`arXiv:1911.06444v1`): Theorem 1.4.
* Section 2 (`arXiv:1911.06444v1`): Lemma 2.2.
* Section 3 (`arXiv:1911.06444v1`): Proof of Theorem 1.4 and geometric decay of `β_n`.

## Formalization notes

* Line 836 in the proof of Theorem 1.4 writes `Δ_n - E Δ_n` in the formula for `Γ_{Y,Λ,n}` where
  `Λ_n - E Λ_n` is intended; `gammaTermY` defines the intended `Λ_n` term (see `README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_06444

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma iIndepFun_sumElim {k l : ℕ}
    {ξX : Fin k → Ω → ℝ} {ξY : Fin l → Ω → ℝ}
    (hXind : iIndepFun ξX P) (hYind : iIndepFun ξY P)
    (hind : IndepFun (fun ω (i : Fin k) ↦ ξX i ω) (fun ω (j : Fin l) ↦ ξY j ω) P) :
    iIndepFun (Sum.elim ξX ξY) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset (Fin k) := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset (Fin l) := S.preimage Sum.inr Sum.inr_injective.injOn
  let A : Set (Fin k → ℝ) := {x | ∀ i ∈ S₁, x i ∈ sets (Sum.inl i)}
  let B : Set (Fin l → ℝ) := {y | ∀ j ∈ S₂, y j ∈ sets (Sum.inr j)}
  have hAm : MeasurableSet A := by
    rw [show A = ⋂ i ∈ S₁, (fun x : Fin k → ℝ ↦ x i) ⁻¹' sets (Sum.inl i) by ext; simp [A]]
    exact MeasurableSet.biInter S₁.countable_toSet fun i hi ↦
      (measurable_pi_apply i) (hsets _ (Finset.mem_preimage.mp hi))
  have hBm : MeasurableSet B := by
    rw [show B = ⋂ j ∈ S₂, (fun y : Fin l → ℝ ↦ y j) ⁻¹' sets (Sum.inr j) by ext; simp [B]]
    exact MeasurableSet.biInter S₂.countable_toSet fun j hj ↦
      (measurable_pi_apply j) (hsets _ (Finset.mem_preimage.mp hj))
  have hinter_eq : (⋂ z ∈ S, Sum.elim ξX ξY z ⁻¹' sets z) =
      ((fun ω (i : Fin k) ↦ ξX i ω) ⁻¹' A) ∩ ((fun ω (j : Fin l) ↦ ξY j ω) ⁻¹' B) := by
    ext ω; simp only [mem_iInter, mem_preimage, mem_inter_iff, A, B, S₁, S₂, Finset.mem_preimage,
      mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩,
      fun ⟨h1, h2⟩ z hz ↦ by cases z with | inl i => exact h1 i hz | inr j => exact h2 j hz⟩
  have hpreA : ((fun ω (i : Fin k) ↦ ξX i ω) ⁻¹' A) = ⋂ i ∈ S₁, ξX i ⁻¹' sets (Sum.inl i) := by
    ext; simp [A]
  have hpreB : ((fun ω (j : Fin l) ↦ ξY j ω) ⁻¹' B) = ⋂ j ∈ S₂, ξY j ⁻¹' sets (Sum.inr j) := by
    ext; simp [B]
  rw [hinter_eq, hind.measure_inter_preimage_eq_mul A B hAm hBm, hpreA, hpreB,
    hXind.measure_inter_preimage_eq_mul S₁ fun i hi ↦ hsets _ (Finset.mem_preimage.mp hi),
    hYind.measure_inter_preimage_eq_mul S₂ fun j hj ↦ hsets _ (Finset.mem_preimage.mp hj),
    (Finset.prod_filter_mul_prod_filter_not S (fun z : Fin k ⊕ Fin l ↦ z.isLeft) _).symm]
  congr 1
  · refine Finset.prod_bij (fun i _ ↦ Sum.inl i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hi, rfl⟩)
      (fun _ _ _ _ h ↦ Sum.inl.inj h) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
    rcases Finset.mem_filter.mp hz with ⟨hzS, hzL⟩
    cases z with | inl i => exact ⟨i, Finset.mem_preimage.mpr hzS, rfl⟩ | inr _ => simp at hzL
  · refine Finset.prod_bij (fun j _ ↦ Sum.inr j)
      (fun j hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hi, by simp⟩)
      (fun _ _ _ _ h ↦ Sum.inr.inj h) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
    rcases Finset.mem_filter.mp hz with ⟨hzS, hzR⟩
    cases z with | inl _ => simp at hzR | inr j => exact ⟨j, Finset.mem_preimage.mpr hzS, rfl⟩

private lemma sum_abs_div_cube_le_one {m : ℕ} (v : Fin m → ℝ) {L : ℝ}
    (hv_le : lambdaSq v ≤ L ^ 2) : ∑ i : Fin m, |v i / L| ^ 3 ≤ 1 := by
  have hle2 : ∀ i : Fin m, |v i / L| ^ 3 ≤ (v i / L) ^ 2 := fun i ↦ by
    have hsq1 : (v i / L) ^ 2 ≤ 1 := by
      rw [div_pow]; refine div_le_one_of_le₀ ?_ (sq_nonneg L)
      have hi : v i ^ 2 ≤ lambdaSq v := by
        rw [lambdaSq_def]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      linarith
    have habs1 : |v i / L| ≤ 1 := by nlinarith [sq_abs (v i / L), abs_nonneg (v i / L)]
    calc |v i / L| ^ 3 = |v i / L| * (v i / L) ^ 2 := by rw [← sq_abs]; ring
      _ ≤ 1 * (v i / L) ^ 2 := mul_le_mul_of_nonneg_right habs1 (sq_nonneg _)
      _ = (v i / L) ^ 2 := one_mul _
  calc ∑ i : Fin m, |v i / L| ^ 3
      ≤ ∑ i : Fin m, (v i / L) ^ 2 := Finset.sum_le_sum fun i _ ↦ hle2 i
    _ = lambdaSq v / L ^ 2 := by simp_rw [div_pow, ← Finset.sum_div, ← lambdaSq_def]
    _ ≤ 1 := div_le_one_of_le₀ hv_le (sq_nonneg L)

private lemma uNext_properties (P : Measure Ω) [IsProbabilityMeasure P] {k l : ℕ}
    {X Y : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ) (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    {n : ℕ} (hXm : MemLp (X n) 3 P) (hYm : MemLp (Y n) 3 P)
    (hσX : 0 < variance (X n) P) (hσY : 0 < variance (Y n) P)
    (hlam : twoEffectLambda a b n ≠ 0) :
    MemLp (uNext P Xcopy Ycopy a b n) 3 P ∧ (∫ ω, uNext P Xcopy Ycopy a b n ω ∂P = 0) ∧
      (∫ ω, uNext P Xcopy Ycopy a b n ω ^ 2 ∂P = 1) ∧
      (TauCeti.wassersteinEDist 1 (P.map (uNext P Xcopy Ycopy a b n))
          (zeroBiasMeasure (P.map (uNext P Xcopy Ycopy a b n))) ≤
        TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
            (zeroBiasMeasure (P.map (stdize P (X n)))) +
          TauCeti.wassersteinEDist 1 (P.map (stdize P (Y n)))
            (zeroBiasMeasure (P.map (stdize P (Y n))))) := by
  have hlamSq_ne : twoEffectLambdaSq a b n ≠ 0 := by
    rw [← twoEffectLambda_sq]; exact pow_ne_zero 2 hlam
  let ξX : Fin k → Ω → ℝ := fun i ↦ stdize P (Xcopy n i)
  let ξY : Fin l → Ω → ℝ := fun j ↦ stdize P (Ycopy n j)
  let ξ : Fin k ⊕ Fin l → Ω → ℝ := Sum.elim ξX ξY
  let c : Fin k ⊕ Fin l → ℝ :=
    Sum.elim (fun i ↦ a n i / twoEffectLambda a b n) (fun j ↦ b n j / twoEffectLambda a b n)
  have hξX_id : ∀ i, IdentDistrib (ξX i) (stdize P (X n)) P P := fun i ↦
    IdentDistrib.stdize_eq ((isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.2 n i)
  have hξY_id : ∀ j, IdentDistrib (ξY j) (stdize P (Y n)) P P := fun j ↦
    IdentDistrib.stdize_eq ((isApproxLinearRecursion_iff.mp hY).2.2.2.2.2.2 n j)
  have hXm2 : MemLp (X n) 2 P := hXm.mono_exponent (by norm_num)
  have hYm2 : MemLp (Y n) 2 P := hYm.mono_exponent (by norm_num)
  have hξ_mem3 : ∀ z, MemLp (ξ z) 3 P := fun z ↦ by
    cases z with
    | inl i => exact ((hξX_id i).memLp_iff (p := 3)).2 (memLp_stdize P hXm)
    | inr j => exact ((hξY_id j).memLp_iff (p := 3)).2 (memLp_stdize P hYm)
  have hξ_mem2 : ∀ z, MemLp (ξ z) 2 P := fun z ↦ (hξ_mem3 z).mono_exponent (by norm_num)
  have hξ_int : ∀ z, ∫ ω, ξ z ω ∂P = 0 := fun z ↦ by
    cases z with
    | inl i => simp only [ξ, Sum.elim_inl]; rw [(hξX_id i).integral_eq, integral_stdize P hXm2]
    | inr j => simp only [ξ, Sum.elim_inr]; rw [(hξY_id j).integral_eq, integral_stdize P hYm2]
  have hξ_sq : ∀ z, ∫ ω, ξ z ω ^ 2 ∂P = 1 := fun z ↦ by
    cases z with
    | inl i =>
      simp only [ξ, Sum.elim_inl]
      simpa using ((hξX_id i).comp (measurable_id.pow_const 2)).integral_eq.trans
        (integral_sq_stdize P hXm2 hσX)
    | inr j =>
      simp only [ξ, Sum.elim_inr]
      simpa using ((hξY_id j).comp (measurable_id.pow_const 2)).integral_eq.trans
        (integral_sq_stdize P hYm2 hσY)
  have hξ_var : ∀ z, variance (ξ z) P = 1 := fun z ↦ by
    rw [variance_eq_sub (hξ_mem2 z)]; change (∫ ω, ξ z ω ^ 2 ∂P) - (∫ ω, ξ z ω ∂P) ^ 2 = 1
    rw [hξ_sq z, hξ_int z]; norm_num
  have hξX_ind : iIndepFun ξX P := by
    rw [show ξX = fun i ↦ (fun x : ℝ ↦ (x - ∫ ω', Xcopy n i ω' ∂P) / √(variance (Xcopy n i) P)) ∘
        (Option.elim · (X n) (Xcopy n)) (some i) by ext; simp [ξX, stdize_def]]
    exact ((isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.1 n |>.precomp
      (Option.some_injective (Fin k))).comp _ fun _ ↦ by fun_prop
  have hξY_ind : iIndepFun ξY P := by
    rw [show ξY = fun j ↦ (fun y : ℝ ↦ (y - ∫ ω', Ycopy n j ω' ∂P) / √(variance (Ycopy n j) P)) ∘
        (Option.elim · (Y n) (Ycopy n)) (some j) by ext; simp [ξY, stdize_def]]
    exact ((isApproxLinearRecursion_iff.mp hY).2.2.2.2.2.1 n |>.precomp
      (Option.some_injective (Fin l))).comp _ fun _ ↦ by fun_prop
  have hindXY : IndepFun (fun ω (i : Fin k) ↦ ξX i ω) (fun ω (j : Fin l) ↦ ξY j ω) P := by
    let fX : ℝ × (Fin k → ℝ) × ℝ → Fin k → ℝ := fun t i ↦
      (t.2.1 i - ∫ ω', Xcopy n i ω' ∂P) / √(variance (Xcopy n i) P)
    let fY : ℝ × (Fin l → ℝ) × ℝ → Fin l → ℝ := fun t j ↦
      (t.2.1 j - ∫ ω', Ycopy n j ω' ∂P) / √(variance (Ycopy n j) P)
    rw [show (fun ω (i : Fin k) ↦ ξX i ω) =
          fX ∘ (fun ω ↦ (X n ω, (fun i ↦ Xcopy n i ω), Δ n ω)) by ext; simp [fX, ξX, stdize_def],
        show (fun ω (j : Fin l) ↦ ξY j ω) =
          fY ∘ (fun ω ↦ (Y n ω, (fun j ↦ Ycopy n j ω), Λ n ω)) by ext; simp [fY, ξY, stdize_def]]
    exact (indepTwoRecursions_iff.mp hindep n).comp
      (Measurable.of_eval fun i ↦ (((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_snd)).sub measurable_const).div_const _)
      (Measurable.of_eval fun j ↦ (((measurable_pi_apply j).comp
        (measurable_fst.comp measurable_snd)).sub measurable_const).div_const _)
  have hξ_ind : iIndepFun ξ P := iIndepFun_sumElim hξX_ind hξY_ind hindXY
  have hc_sq : ∑ z : Fin k ⊕ Fin l, c z ^ 2 = 1 := by
    rw [Fintype.sum_sum_type]; simp only [c, Sum.elim_inl, Sum.elim_inr, div_pow,
      twoEffectLambda_sq, ← Finset.sum_div, ← lambdaSq_def, ← add_div, ← twoEffectLambdaSq_def]
    exact div_self hlamSq_ne
  have hu_eq : uNext P Xcopy Ycopy a b n = ∑ z ∈ Finset.univ, fun ω ↦ c z * ξ z ω := by
    ext ω; simp [uNext_def, uTermX_def, uTermY_def, Fintype.sum_sum_type, c, ξ, ξX, ξY]
  have hu_mem3 : MemLp (uNext P Xcopy Ycopy a b n) 3 P := by
    rw [hu_eq]; exact Finset.sum_induction _ (fun g ↦ MemLp g 3 P)
      (fun _ _ h1 h2 ↦ h1.add h2) (by simp) (fun z _ ↦ (hξ_mem3 z).const_mul _)
  have hu_mem2 : MemLp (uNext P Xcopy Ycopy a b n) 2 P := hu_mem3.mono_exponent (by norm_num)
  have hu_int : ∫ ω, uNext P Xcopy Ycopy a b n ω ∂P = 0 := by
    rw [hu_eq]; simp_rw [Finset.sum_apply]
    rw [integral_finsetSum Finset.univ fun z _ ↦ ((hξ_mem2 z).const_mul _).integrable one_le_two]
    simp [integral_const_mul, hξ_int]
  have hu_sq : ∫ ω, uNext P Xcopy Ycopy a b n ω ^ 2 ∂P = 1 := by
    rw [show ∫ ω, uNext P Xcopy Ycopy a b n ω ^ 2 ∂P = variance (uNext P Xcopy Ycopy a b n) P by
      rw [variance_eq_sub hu_mem2, hu_int]; simp, hu_eq,
      IndepFun.variance_sum (fun z _ ↦ (hξ_mem2 z).const_mul _) fun z₁ _ z₂ _ hz ↦
        (hξ_ind.indepFun hz).comp (measurable_const_mul _) (measurable_const_mul _)]
    simp_rw [variance_const_mul, hξ_var, mul_one]; exact hc_sq
  refine ⟨hu_mem3, hu_int, hu_sq, ?_⟩
  have hcomb := wassersteinEDist_one_linear_comb_zeroBiasMeasure_le
    hξ_ind hξ_mem3 hξ_int hξ_sq hc_sq
  rw [show (fun ω ↦ ∑ z, c z * ξ z ω) = uNext P Xcopy Ycopy a b n by
    ext ω; rw [hu_eq]; simp [Finset.sum_apply], Fintype.sum_sum_type] at hcomb
  simp only [c, ξ, Sum.elim_inl, Sum.elim_inr] at hcomb
  have hmapX : ∀ i, P.map (ξX i) = P.map (stdize P (X n)) := fun i ↦ (hξX_id i).map_eq
  have hmapY : ∀ j, P.map (ξY j) = P.map (stdize P (Y n)) := fun j ↦ (hξY_id j).map_eq
  simp_rw [hmapX, hmapY, ← Finset.sum_mul] at hcomb
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ pow_nonneg (abs_nonneg _) 3),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ pow_nonneg (abs_nonneg _) 3)] at hcomb
  have h1 : ENNReal.ofReal (∑ i : Fin k, |a n i / twoEffectLambda a b n| ^ 3) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (sum_abs_div_cube_le_one (a n) (by
      rw [twoEffectLambda_sq, twoEffectLambdaSq_def]; linarith [lambdaSq_nonneg (b n)]))
  have h2 : ENNReal.ofReal (∑ j : Fin l, |b n j / twoEffectLambda a b n| ^ 3) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (sum_abs_div_cube_le_one (b n) (by
      rw [twoEffectLambda_sq, twoEffectLambdaSq_def]; linarith [lambdaSq_nonneg (a n)]))
  refine hcomb.trans ?_
  calc ENNReal.ofReal (∑ i : Fin k, |a n i / twoEffectLambda a b n| ^ 3) *
          TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
            (zeroBiasMeasure (P.map (stdize P (X n)))) +
        ENNReal.ofReal (∑ j : Fin l, |b n j / twoEffectLambda a b n| ^ 3) *
          TauCeti.wassersteinEDist 1 (P.map (stdize P (Y n)))
            (zeroBiasMeasure (P.map (stdize P (Y n))))
      ≤ 1 * TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
            (zeroBiasMeasure (P.map (stdize P (X n)))) +
          1 * TauCeti.wassersteinEDist 1 (P.map (stdize P (Y n)))
            (zeroBiasMeasure (P.map (stdize P (Y n)))) := by gcongr
    _ = TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
          (zeroBiasMeasure (P.map (stdize P (X n)))) +
        TauCeti.wassersteinEDist 1 (P.map (stdize P (Y n)))
          (zeroBiasMeasure (P.map (stdize P (Y n)))) := by simp

private lemma stdize_twoEffectSum_succ_eq_all (P : Measure Ω) [IsProbabilityMeasure P]
    {k l : ℕ} {X Y : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ) (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hXm : ∀ n, MemLp (X n) 2 P) (hYm : ∀ n, MemLp (Y n) 2 P)
    (hΔm : ∀ n, MemLp (Δ n) 2 P) (hΛm : ∀ n, MemLp (Λ n) 2 P)
    (n : ℕ) (hσX : 0 < variance (X n) P) (hσY : 0 < variance (Y n) P) (ω : Ω) :
    stdize P (twoEffectSum X Y (n + 1)) ω =
      rRatioX P X Y a b n * uTermX P Xcopy a b n ω +
        rRatioY P X Y a b n * uTermY P Ycopy a b n ω + gammaSum P X Y Δ Λ n ω := by
  by_cases hlam : twoEffectLambda a b n ≠ 0
  · exact stdize_twoEffectSum_succ_eq P hX hY hXm hYm hΔm hΛm hlam hσX hσY ω
  · push Not at hlam
    have hsq0 : lambdaSq (a n) + lambdaSq (b n) = 0 := by
      rw [← twoEffectLambdaSq_def, ← twoEffectLambda_sq, hlam]; norm_num
    have ha_sq0 : lambdaSq (a n) = 0 := by linarith [lambdaSq_nonneg (a n), lambdaSq_nonneg (b n)]
    have hb_sq0 : lambdaSq (b n) = 0 := by linarith [lambdaSq_nonneg (a n), lambdaSq_nonneg (b n)]
    have ha0 : ∀ i : Fin k, a n i = 0 := fun i ↦ by
      have hi : a n i ^ 2 ≤ 0 := by
        rw [← ha_sq0, lambdaSq_def]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_nonneg (a n i)]
    have hb0 : ∀ j : Fin l, b n j = 0 := fun j ↦ by
      have hj : b n j ^ 2 ≤ 0 := by
        rw [← hb_sq0, lambdaSq_def]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_nonneg (b n j)]
    have hX1 : X (n + 1) = Δ n := by
      ext ω'; simp [(isApproxLinearRecursion_iff.mp hX).2.2.2.2.1 n ω', ha0]
    have hY1 : Y (n + 1) = Λ n := by
      ext ω'; simp [(isApproxLinearRecursion_iff.mp hY).2.2.2.2.1 n ω', hb0]
    have hZint : ∫ ω', twoEffectSum X Y (n + 1) ω' ∂P = (∫ ω', Δ n ω' ∂P) + ∫ ω', Λ n ω' ∂P := by
      rw [show twoEffectSum X Y (n + 1) = fun ω' ↦ Δ n ω' + Λ n ω' by
        ext; simp [twoEffectSum_def, hX1, hY1]]
      exact integral_add ((hΔm n).integrable one_le_two) ((hΛm n).integrable one_le_two)
    rw [show rRatioX P X Y a b n = 0 by simp [rRatioX_def, hlam],
      show rRatioY P X Y a b n = 0 by simp [rRatioY_def, hlam],
      zero_mul, zero_mul, zero_add, zero_add, stdize_def, gammaSum_def,
      gammaTermX_def, gammaTermY_def, hZint, twoEffectSum_def, hX1, hY1, sub_div, add_div]
    ring

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num⟩

private lemma integrable_abs_cube_of_memLp4 [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 4 P) : Integrable (fun ω ↦ |f ω| ^ 3) P := by
  have hf3 : MemLp f 3 P := hf.mono_exponent (by norm_num)
  simpa [Real.norm_eq_abs] using hf3.integrable_norm_rpow (by simp) (by simp)

private lemma integrable_sq_mul_abs [IsFiniteMeasure P] {f g : Ω → ℝ}
    (hf : MemLp f 4 P) (hg : MemLp g 2 P) : Integrable (fun ω ↦ f ω ^ 2 * |g ω|) P := by
  have := holderTriple_four_four_two
  have hf2 : MemLp (fun ω ↦ f ω ^ 2) 2 P := by
    rw [show (fun ω ↦ f ω ^ 2) = fun ω ↦ f ω * f ω by ext; ring]; exact hf.fun_mul hf
  exact (hf2.fun_mul hg.norm).integrable le_rfl

private lemma integral_abs_le_sqrt_sq [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 2 P) : ∫ ω, |f ω| ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ)) hf.norm
  simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul,
    Real.norm_eq_abs, sq_abs] at hcs
  exact Real.le_sqrt_of_sq_le hcs

private lemma integral_sq_mul_abs_le {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω ^ 2 * |g ω| ∂P ≤ √(∫ ω, f ω ^ 4 ∂P) * √(∫ ω, g ω ^ 2 ∂P) := by
  have := holderTriple_four_four_two
  have hf2 : MemLp (fun ω ↦ f ω ^ 2) 2 P := by
    rw [show (fun ω ↦ f ω ^ 2) = fun ω ↦ f ω * f ω by ext; ring]; exact hf.fun_mul hf
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf2 hg.norm
  simp only [Real.norm_eq_abs] at hcs
  rw [integral_congr_ae (ae_of_all _ fun ω ↦ by ring : ∀ᵐ ω ∂P, (f ω ^ 2) ^ 2 = f ω ^ 4),
    integral_congr_ae (ae_of_all _ fun ω ↦ sq_abs _ : ∀ᵐ ω ∂P, |g ω| ^ 2 = g ω ^ 2)] at hcs
  rw [← sqrt_mul (integral_nonneg fun _ ↦ by positivity)]
  exact Real.le_sqrt_of_sq_le hcs

private lemma sqrt_integral_sq_le {f : Ω → ℝ} {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (n : ℕ)
    (hb : ∫ ω, f ω ^ 2 ∂P ≤ C ^ 2 * q ^ (2 * n)) : √(∫ ω, f ω ^ 2 ∂P) ≤ C * q ^ n :=
  (Real.sqrt_le_sqrt hb).trans_eq (by
    rw [show C ^ 2 * q ^ (2 * n) = (C * q ^ n) ^ 2 by rw [mul_pow, ← pow_mul]; ring,
      sqrt_sq (mul_nonneg hC (pow_nonneg hq n))])

private lemma sqrt_integral_pow4_le {f : Ω → ℝ} {C p : ℝ} (hp : 0 ≤ p) (n : ℕ)
    (hb : ∫ ω, f ω ^ 4 ∂P ≤ C ^ 4 * p ^ (2 * n)) : √(∫ ω, f ω ^ 4 ∂P) ≤ C ^ 2 * p ^ n :=
  (Real.sqrt_le_sqrt hb).trans_eq (by
    rw [show C ^ 4 * p ^ (2 * n) = (C ^ 2 * p ^ n) ^ 2 by simp only [mul_pow, ← pow_mul]; ring,
      sqrt_sq (mul_nonneg (sq_nonneg C) (pow_nonneg hp n))])

private lemma integral_abs_cube_bound [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P)
    {C2 C4 q p γβ : ℝ} (hC2 : 0 ≤ C2) (hq : 0 ≤ q) (hp : 0 ≤ p) (hq1 : q ≤ 1) (hpγ : p ≤ γβ)
    (n : ℕ) (hb2 : ∫ ω, f ω ^ 2 ∂P ≤ C2 ^ 2 * q ^ (2 * n))
    (hb4 : ∫ ω, f ω ^ 4 ∂P ≤ C4 ^ 4 * p ^ (2 * n)) :
    ∫ ω, |f ω| ^ 3 ∂P ≤ (C2 * C4 ^ 2) * γβ ^ n := by
  have h2 := sqrt_integral_sq_le hC2 hq n hb2
  have h4 := sqrt_integral_pow4_le hp n hb4
  have hqn : q ^ n ≤ 1 := pow_le_one₀ hq hq1
  have hpn : p ^ n ≤ γβ ^ n := pow_le_pow_left₀ hp hpγ n
  have h3 : ∫ ω, |f ω| ^ 3 ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) * √(∫ ω, f ω ^ 4 ∂P) := by
    rw [show (fun ω ↦ |f ω| ^ 3) = fun ω ↦ f ω ^ 2 * |f ω| by ext ω; rw [← sq_abs]; ring,
      mul_comm]
    exact integral_sq_mul_abs_le hf (hf.mono_exponent (by norm_num))
  calc ∫ ω, |f ω| ^ 3 ∂P ≤ (C2 * q ^ n) * (C4 ^ 2 * p ^ n) :=
        h3.trans (mul_le_mul h2 h4 (sqrt_nonneg _) (by positivity))
    _ ≤ (C2 * 1) * (C4 ^ 2 * γβ ^ n) := by gcongr
    _ = (C2 * C4 ^ 2) * γβ ^ n := by ring

private lemma abs_le_one_add_of_sub_one_le {r c γβ : ℝ} {n : ℕ}
    (hc : 0 ≤ c) (hγβ : γβ ∈ Ioo (0 : ℝ) 1) (hr : |r - 1| ≤ c * γβ ^ n) : |r| ≤ 1 + c := by
  have htri : |r| ≤ |r - 1| + 1 := by simpa [sub_add_cancel] using abs_add_le (r - 1) 1
  have hmul : c * γβ ^ n ≤ c :=
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hγβ.1.le hγβ.2.le) hc).trans_eq (mul_one _)
  linarith

private lemma memLp_weighted_sum_stdize [IsProbabilityMeasure P] {m : ℕ}
    {X : Ω → ℝ} {Xcopy : Fin m → Ω → ℝ} (w : Fin m → ℝ) (hXm : MemLp X 4 P)
    (hid : ∀ i, IdentDistrib (Xcopy i) X P P) :
    MemLp (fun ω ↦ ∑ i : Fin m, w i * stdize P (Xcopy i) ω) 4 P := by
  rw [show (fun ω ↦ ∑ i : Fin m, w i * stdize P (Xcopy i) ω) =
      ∑ i ∈ Finset.univ, fun ω ↦ w i * stdize P (Xcopy i) ω by ext; simp]
  exact Finset.sum_induction _ (fun g ↦ MemLp g 4 P) (fun _ _ h1 h2 ↦ h1.add h2) (by simp)
    fun i _ ↦ (((IdentDistrib.stdize_eq (hid i)).memLp_iff (p := 4)).2
      (memLp_stdize P hXm)).const_mul _

private lemma exists_beta_rate_bounds {δX2 δΔ2 δX4 δΔ4 δY2 δΛ2 δY4 δΛ4 : ℝ}
    (hδX2 : 0 < δX2) (hδXΔ : δX2 < δΔ2) (hδΔ1 : δΔ2 < 1) (hδX4 : 0 ≤ δX4)
    (hphiX2 : phi2 δX2 δΔ2 δX4 < 1) (hphiX4 : phi4 δX2 δΔ4 < 1)
    (hδY2 : 0 < δY2) (hδYΛ : δY2 < δΛ2) (hδΛ1 : δΛ2 < 1) (hδY4 : 0 ≤ δY4)
    (hphiY2 : phi2 δY2 δΛ2 δY4 < 1) (hphiY4 : phi4 δY2 δΛ4 < 1)
    (hpsiX : psiCoeff δY2 δX2 δX4 δΛ2 < 1) (hpsiY : psiCoeff δX2 δY2 δY4 δΔ2 < 1) :
    ∃ γβ ∈ Ioo (0 : ℝ) 1,
      (1 - δΔ2) / (1 - δX2) ≤ γβ ∧ (1 - δΛ2) / (1 - δY2) ≤ γβ ∧
      ((1 - δΔ2) / (1 - δX2)) * ((1 + δX4) / (1 - δX2)) ^ 2 ≤ γβ ∧
      ((1 - δΛ2) / (1 - δY2)) * ((1 + δX4) / (1 - δX2)) ^ 2 ≤ γβ ∧
      ((1 - δΔ2) / (1 - δX2)) * ((1 + δY4) / (1 - δY2)) ^ 2 ≤ γβ ∧
      ((1 - δΛ2) / (1 - δY2)) * ((1 + δY4) / (1 - δY2)) ^ 2 ≤ γβ ∧
      ((1 - δΔ4) / (1 - δX2)) ^ 2 ≤ γβ ∧ ((1 - δΛ4) / (1 - δY2)) ^ 2 ≤ γβ := by
  have h1mX : 0 < 1 - δX2 := by linarith
  have h1mY : 0 < 1 - δY2 := by linarith
  let qX : ℝ := (1 - δΔ2) / (1 - δX2); let qY : ℝ := (1 - δΛ2) / (1 - δY2)
  let bX : ℝ := (1 + δX4) / (1 - δX2); let bY : ℝ := (1 + δY4) / (1 - δY2)
  have hqX0 : 0 ≤ qX := div_nonneg (by linarith) h1mX.le
  have hqY0 : 0 ≤ qY := div_nonneg (by linarith) h1mY.le
  have hbX1 : 1 ≤ bX := (one_le_div h1mX).mpr (by linarith)
  have hbY1 : 1 ≤ bY := (one_le_div h1mY).mpr (by linarith)
  let γβ : ℝ :=
    max (max (max (max (phi2 δX2 δΔ2 δX4) (phi2 δY2 δΛ2 δY4))
      (max (phi4 δX2 δΔ4) (phi4 δY2 δΛ4)))
      (max (psiCoeff δY2 δX2 δX4 δΛ2) (psiCoeff δX2 δY2 δY4 δΔ2))) (1 / 2)
  have hpX2_le : qX * bX ^ 3 ≤ γβ := by
    rw [show qX * bX ^ 3 = phi2 δX2 δΔ2 δX4 by
      dsimp only [qX, bX]; rw [phi2_def, div_pow]; field_simp [h1mX.ne']]
    exact le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hpY2_le : qY * bY ^ 3 ≤ γβ := by
    rw [show qY * bY ^ 3 = phi2 δY2 δΛ2 δY4 by
      dsimp only [qY, bY]; rw [phi2_def, div_pow]; field_simp [h1mY.ne']]
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hpX4_le : ((1 - δΔ4) / (1 - δX2)) ^ 2 ≤ γβ := by
    rw [← phi4_def]; exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hpY4_le : ((1 - δΛ4) / (1 - δY2)) ^ 2 ≤ γβ := by
    rw [← phi4_def]; exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hψX_le : qY * bX ^ 3 ≤ γβ := by
    rw [show qY * bX ^ 3 = psiCoeff δY2 δX2 δX4 δΛ2 by
      dsimp only [qY, bX]; rw [psiCoeff_def, div_pow]; field_simp [h1mY.ne', h1mX.ne']]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hψY_le : qX * bY ^ 3 ≤ γβ := by
    rw [show qX * bY ^ 3 = psiCoeff δX2 δY2 δY4 δΔ2 by
      dsimp only [qX, bY]; rw [psiCoeff_def, div_pow]; field_simp [h1mX.ne', h1mY.ne']]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  exact ⟨γβ, ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      max_lt (max_lt (max_lt (max_lt hphiX2 hphiY2) (max_lt hphiX4 hphiY4))
        (max_lt hpsiX hpsiY)) (by norm_num)⟩,
    (le_mul_of_one_le_right hqX0 (one_le_pow₀ hbX1)).trans hpX2_le,
    (le_mul_of_one_le_right hqY0 (one_le_pow₀ hbY1)).trans hpY2_le,
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbX1 (by decide)) hqX0).trans hpX2_le,
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbX1 (by decide)) hqY0).trans hψX_le,
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbY1 (by decide)) hqX0).trans hψY_le,
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbY1 (by decide)) hqY0).trans hpY2_le,
    hpX4_le, hpY4_le⟩

private lemma cubic_twoEffect_pointwise (rX rY ux uy gx gy : ℝ) :
    |(rX * ux + rY * uy + (gx + gy)) ^ 3 - (ux + uy) ^ 3| ≤
      (|rX ^ 3 - 1| * |ux| ^ 3 +
        (3 * |rX ^ 2 - 1| * |rY| + 3 * |rY - 1|) * (ux ^ 2 * |uy|) +
        (6 * rX ^ 2) * (ux ^ 2 * |gx| + ux ^ 2 * |gy|) +
        (6 * |rX|) * (gx ^ 2 * |ux| + gy ^ 2 * |ux|)) +
      (|rY ^ 3 - 1| * |uy| ^ 3 +
        (3 * |rY ^ 2 - 1| * |rX| + 3 * |rX - 1|) * (uy ^ 2 * |ux|) +
        (6 * rY ^ 2) * (uy ^ 2 * |gx| + uy ^ 2 * |gy|) +
        (6 * |rY|) * (gx ^ 2 * |uy| + gy ^ 2 * |uy|)) +
      (4 * |gx| ^ 3 + 4 * |gy| ^ 3) := by
  set s : ℝ := rX * ux + rY * uy; set g : ℝ := gx + gy
  have h3m : ∀ a b : ℝ, |3 * a * b| = 3 * |a| * |b| := fun a b ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3)]
  have hs3_le : |s ^ 3 - (ux + uy) ^ 3| ≤
      |rX ^ 3 - 1| * |ux| ^ 3 + |rY ^ 3 - 1| * |uy| ^ 3 +
        (3 * |rX ^ 2 - 1| * |rY| + 3 * |rY - 1|) * (ux ^ 2 * |uy|) +
        (3 * |rY ^ 2 - 1| * |rX| + 3 * |rX - 1|) * (uy ^ 2 * |ux|) := by
    rw [show s ^ 3 - (ux + uy) ^ 3 = ((rX ^ 3 - 1) * ux ^ 3 + (rY ^ 3 - 1) * uy ^ 3) +
        (3 * ((rX ^ 2 - 1) * rY) * (ux ^ 2 * uy) + 3 * (rY - 1) * (ux ^ 2 * uy)) +
        (3 * ((rY ^ 2 - 1) * rX) * (uy ^ 2 * ux) + 3 * (rX - 1) * (uy ^ 2 * ux)) by
      dsimp only [s]; ring]
    have htri := abs_add_le
      (((rX ^ 3 - 1) * ux ^ 3 + (rY ^ 3 - 1) * uy ^ 3) +
        (3 * ((rX ^ 2 - 1) * rY) * (ux ^ 2 * uy) + 3 * (rY - 1) * (ux ^ 2 * uy)))
      (3 * ((rY ^ 2 - 1) * rX) * (uy ^ 2 * ux) + 3 * (rX - 1) * (uy ^ 2 * ux))
    have htri' := abs_add_le ((rX ^ 3 - 1) * ux ^ 3 + (rY ^ 3 - 1) * uy ^ 3)
      (3 * ((rX ^ 2 - 1) * rY) * (ux ^ 2 * uy) + 3 * (rY - 1) * (ux ^ 2 * uy))
    have ha1 := abs_add_le ((rX ^ 3 - 1) * ux ^ 3) ((rY ^ 3 - 1) * uy ^ 3)
    have ha2 := abs_add_le (3 * ((rX ^ 2 - 1) * rY) * (ux ^ 2 * uy))
      (3 * (rY - 1) * (ux ^ 2 * uy))
    have ha3 := abs_add_le (3 * ((rY ^ 2 - 1) * rX) * (uy ^ 2 * ux))
      (3 * (rX - 1) * (uy ^ 2 * ux))
    simp only [abs_mul, abs_pow, sq_abs, h3m] at ha1 ha2 ha3
    linarith [show (3 * |rX ^ 2 - 1| * |rY|) * (ux ^ 2 * |uy|) +
        (3 * |rY - 1|) * (ux ^ 2 * |uy|) =
        (3 * |rX ^ 2 - 1| * |rY| + 3 * |rY - 1|) * (ux ^ 2 * |uy|) by ring,
      show (3 * |rY ^ 2 - 1| * |rX|) * (uy ^ 2 * |ux|) +
        (3 * |rX - 1|) * (uy ^ 2 * |ux|) =
        (3 * |rY ^ 2 - 1| * |rX| + 3 * |rX - 1|) * (uy ^ 2 * |ux|) by ring]
  have hs_sq : s ^ 2 ≤ 2 * rX ^ 2 * ux ^ 2 + 2 * rY ^ 2 * uy ^ 2 := by
    dsimp only [s]; nlinarith [sq_nonneg (rX * ux - rY * uy)]
  have hg_sq : g ^ 2 ≤ 2 * gx ^ 2 + 2 * gy ^ 2 := by
    dsimp only [g]; nlinarith [sq_nonneg (gx - gy)]
  have hs_abs : |s| ≤ |rX| * |ux| + |rY| * |uy| := by
    dsimp only [s]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  have hg_abs : |g| ≤ |gx| + |gy| := abs_add_le gx gy
  have hterm2 : |3 * s ^ 2 * g| ≤
      (6 * rX ^ 2) * (ux ^ 2 * |gx| + ux ^ 2 * |gy|) +
        (6 * rY ^ 2) * (uy ^ 2 * |gx| + uy ^ 2 * |gy|) := by
    rw [h3m, abs_of_nonneg (sq_nonneg s)]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left hs_sq zero_le_three) hg_abs
        (abs_nonneg g) (by positivity),
      show 3 * (2 * rX ^ 2 * ux ^ 2 + 2 * rY ^ 2 * uy ^ 2) * (|gx| + |gy|) =
        (6 * rX ^ 2) * (ux ^ 2 * |gx| + ux ^ 2 * |gy|) +
          (6 * rY ^ 2) * (uy ^ 2 * |gx| + uy ^ 2 * |gy|) by ring]
  have hterm3 : |3 * s * g ^ 2| ≤
      (6 * |rX|) * (gx ^ 2 * |ux| + gy ^ 2 * |ux|) +
        (6 * |rY|) * (gx ^ 2 * |uy| + gy ^ 2 * |uy|) := by
    rw [h3m, abs_of_nonneg (sq_nonneg g)]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left hs_abs zero_le_three) hg_sq
        (sq_nonneg g) (by positivity),
      show 3 * (|rX| * |ux| + |rY| * |uy|) * (2 * gx ^ 2 + 2 * gy ^ 2) =
        (6 * |rX|) * (gx ^ 2 * |ux| + gy ^ 2 * |ux|) +
          (6 * |rY|) * (gx ^ 2 * |uy| + gy ^ 2 * |uy|) by ring]
  have hterm4 : |g ^ 3| ≤ 4 * |gx| ^ 3 + 4 * |gy| ^ 3 := by
    rw [abs_pow]; have h1 := pow_le_pow_left₀ (abs_nonneg g) hg_abs 3
    have h2 : (|gx| + |gy|) ^ 3 ≤ 4 * |gx| ^ 3 + 4 * |gy| ^ 3 := by
      nlinarith [sq_nonneg (|gx| - |gy|),
        mul_nonneg (add_nonneg (abs_nonneg gx) (abs_nonneg gy)) (sq_nonneg (|gx| - |gy|))]
    linarith
  change |(s + g) ^ 3 - (ux + uy) ^ 3| ≤ _
  rw [show (s + g) ^ 3 - (ux + uy) ^ 3 =
    (s ^ 3 - (ux + uy) ^ 3) + 3 * s ^ 2 * g + 3 * s * g ^ 2 + g ^ 3 by ring]
  linarith [abs_add_le ((s ^ 3 - (ux + uy) ^ 3) + 3 * s ^ 2 * g + 3 * s * g ^ 2) (g ^ 3),
    abs_add_le ((s ^ 3 - (ux + uy) ^ 3) + 3 * s ^ 2 * g) (3 * s * g ^ 2),
    abs_add_le (s ^ 3 - (ux + uy) ^ 3) (3 * s ^ 2 * g)]

private lemma integral_cubic_half_le [IsProbabilityMeasure P] {U₁ U₂ ΓX ΓY : Ω → ℝ}
    (hU₁4 : MemLp U₁ 4 P) (hU₂4 : MemLp U₂ 4 P) (hΓX4 : MemLp ΓX 4 P) (hΓY4 : MemLp ΓY 4 P)
    {r₁ r₂ qX qY b₁ R₁ R₂ Cr₁2 Cr₁3 Cr₂1 CU₁ CγX2 CγY2 CγX4 CγY4 pX4 pY4 γβ : ℝ} (n : ℕ)
    (hCr₁2 : 0 < Cr₁2) (hCr₁3 : 0 < Cr₁3) (hCr₂1 : 0 < Cr₂1)
    (hCU₁ : 0 < CU₁) (hCγX2 : 0 < CγX2) (hCγY2 : 0 < CγY2)
    (hqX : 0 ≤ qX) (hqY : 0 ≤ qY) (hb₁ : 0 ≤ b₁) (hpX4 : 0 ≤ pX4) (hpY4 : 0 ≤ pY4)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hr₁_abs : |r₁| ≤ R₁) (hr₂_abs : |r₂| ≤ R₂)
    (hr₂1 : |r₂ - 1| ≤ Cr₂1 * (qX ^ n + qY ^ n))
    (hr₁2 : |r₁ ^ 2 - 1| ≤ Cr₁2 * (qX ^ n + qY ^ n))
    (hr₁3 : |r₁ ^ 3 - 1| ≤ Cr₁3 * (qX ^ n + qY ^ n))
    (hpX4_le : pX4 ≤ γβ) (hpY4_le : pY4 ≤ γβ)
    (hqXb₁2 : qX * b₁ ^ 2 ≤ γβ) (hqYb₁2 : qY * b₁ ^ 2 ≤ γβ)
    (hU₁2 : ∫ ω, U₁ ω ^ 2 ∂P ≤ 1) (hU₂2 : ∫ ω, U₂ ω ^ 2 ∂P ≤ 1)
    (hU₁4_b : ∫ ω, U₁ ω ^ 4 ∂P ≤ CU₁ ^ 4 * b₁ ^ (4 * n))
    (hΓX2_b : ∫ ω, ΓX ω ^ 2 ∂P ≤ CγX2 ^ 2 * qX ^ (2 * n))
    (hΓY2_b : ∫ ω, ΓY ω ^ 2 ∂P ≤ CγY2 ^ 2 * qY ^ (2 * n))
    (hΓX4_b : ∫ ω, ΓX ω ^ 4 ∂P ≤ CγX4 ^ 4 * pX4 ^ (2 * n))
    (hΓY4_b : ∫ ω, ΓY ω ^ 4 ∂P ≤ CγY4 ^ 4 * pY4 ^ (2 * n)) :
    Integrable (fun ω ↦
      |r₁ ^ 3 - 1| * |U₁ ω| ^ 3 +
        (3 * |r₁ ^ 2 - 1| * |r₂| + 3 * |r₂ - 1|) * (U₁ ω ^ 2 * |U₂ ω|) +
        (6 * r₁ ^ 2) * (U₁ ω ^ 2 * |ΓX ω| + U₁ ω ^ 2 * |ΓY ω|) +
        (6 * |r₁|) * (ΓX ω ^ 2 * |U₁ ω| + ΓY ω ^ 2 * |U₁ ω|)) P ∧
    ∫ ω, (|r₁ ^ 3 - 1| * |U₁ ω| ^ 3 +
        (3 * |r₁ ^ 2 - 1| * |r₂| + 3 * |r₂ - 1|) * (U₁ ω ^ 2 * |U₂ ω|) +
        (6 * r₁ ^ 2) * (U₁ ω ^ 2 * |ΓX ω| + U₁ ω ^ 2 * |ΓY ω|) +
        (6 * |r₁|) * (ΓX ω ^ 2 * |U₁ ω| + ΓY ω ^ 2 * |U₁ ω|)) ∂P ≤
      (2 * Cr₁3 * CU₁ ^ 2 + 2 * (3 * Cr₁2 * R₂ + 3 * Cr₂1) * CU₁ ^ 2 +
        (6 * R₁ ^ 2) * (CU₁ ^ 2 * CγX2 + CU₁ ^ 2 * CγY2) +
        (6 * R₁) * (CγX4 ^ 2 + CγY4 ^ 2)) * γβ ^ n := by
  have hU₁2m := hU₁4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hU₂2m := hU₂4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hΓX2m := hΓX4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hΓY2m := hΓY4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hi1 : Integrable (fun ω ↦ |r₁ ^ 3 - 1| * |U₁ ω| ^ 3) P :=
    (integrable_abs_cube_of_memLp4 hU₁4).const_mul _
  have hi2 : Integrable (fun ω ↦
      (3 * |r₁ ^ 2 - 1| * |r₂| + 3 * |r₂ - 1|) * (U₁ ω ^ 2 * |U₂ ω|)) P :=
    (integrable_sq_mul_abs hU₁4 hU₂2m).const_mul _
  have hi3a := integrable_sq_mul_abs hU₁4 hΓX2m; have hi3b := integrable_sq_mul_abs hU₁4 hΓY2m
  have hi3 : Integrable (fun ω ↦ (6 * r₁ ^ 2) * (U₁ ω ^ 2 * |ΓX ω| + U₁ ω ^ 2 * |ΓY ω|)) P :=
    (hi3a.add hi3b).const_mul _
  have hi4a := integrable_sq_mul_abs hΓX4 hU₁2m; have hi4b := integrable_sq_mul_abs hΓY4 hU₁2m
  have hi4 : Integrable (fun ω ↦ (6 * |r₁|) * (ΓX ω ^ 2 * |U₁ ω| + ΓY ω ^ 2 * |U₁ ω|)) P :=
    (hi4a.add hi4b).const_mul _
  refine ⟨((hi1.add hi2).add hi3).add hi4, ?_⟩
  have hU₁2_sq : √(∫ ω, U₁ ω ^ 2 ∂P) ≤ 1 := by rw [← sqrt_one]; exact Real.sqrt_le_sqrt hU₁2
  have hU₂2_sq : √(∫ ω, U₂ ω ^ 2 ∂P) ≤ 1 := by rw [← sqrt_one]; exact Real.sqrt_le_sqrt hU₂2
  have hU₁4_sq : √(∫ ω, U₁ ω ^ 4 ∂P) ≤ CU₁ ^ 2 * b₁ ^ (2 * n) := by
    have h := sqrt_integral_pow4_le (sq_nonneg b₁) n (by
      simpa only [show b₁ ^ (4 * n) = (b₁ ^ 2) ^ (2 * n) by rw [← pow_mul]; ring] using hU₁4_b)
    rwa [← pow_mul] at h
  have hqb : (qX ^ n + qY ^ n) * b₁ ^ (2 * n) ≤ 2 * γβ ^ n := by
    have hrew : (qX ^ n + qY ^ n) * b₁ ^ (2 * n) = (qX * b₁ ^ 2) ^ n + (qY * b₁ ^ 2) ^ n := by
      simp only [mul_pow, ← pow_mul]; ring
    linarith [pow_le_pow_left₀ (by positivity) hqXb₁2 n,
      pow_le_pow_left₀ (by positivity) hqYb₁2 n]
  have hU₁3 : ∫ ω, |U₁ ω| ^ 3 ∂P ≤ CU₁ ^ 2 * b₁ ^ (2 * n) := by
    rw [show (fun ω ↦ |U₁ ω| ^ 3) = fun ω ↦ U₁ ω ^ 2 * |U₁ ω| by
      ext ω; rw [← sq_abs]; ring, mul_comm]
    exact (integral_sq_mul_abs_le hU₁4 hU₁2m).trans
      ((mul_le_mul hU₁4_sq hU₁2_sq (sqrt_nonneg _) (by positivity)).trans_eq (by ring))
  have hU₁2U₂ : ∫ ω, U₁ ω ^ 2 * |U₂ ω| ∂P ≤ CU₁ ^ 2 * b₁ ^ (2 * n) :=
    (integral_sq_mul_abs_le hU₁4 hU₂2m).trans
      ((mul_le_mul hU₁4_sq hU₂2_sq (sqrt_nonneg _) (by positivity)).trans_eq (mul_one _))
  have ht1 : |r₁ ^ 3 - 1| * (∫ ω, |U₁ ω| ^ 3 ∂P) ≤ (2 * Cr₁3 * CU₁ ^ 2) * γβ ^ n := by
    calc |r₁ ^ 3 - 1| * (∫ ω, |U₁ ω| ^ 3 ∂P)
        ≤ (Cr₁3 * (qX ^ n + qY ^ n)) * (CU₁ ^ 2 * b₁ ^ (2 * n)) :=
          mul_le_mul hr₁3 hU₁3 (integral_nonneg fun _ ↦ by positivity) (by positivity)
      _ = Cr₁3 * CU₁ ^ 2 * ((qX ^ n + qY ^ n) * b₁ ^ (2 * n)) := by ring
      _ ≤ Cr₁3 * CU₁ ^ 2 * (2 * γβ ^ n) := mul_le_mul_of_nonneg_left hqb (by positivity)
      _ = (2 * Cr₁3 * CU₁ ^ 2) * γβ ^ n := by ring
  have ht2 : (3 * |r₁ ^ 2 - 1| * |r₂| + 3 * |r₂ - 1|) * (∫ ω, U₁ ω ^ 2 * |U₂ ω| ∂P) ≤
      (2 * (3 * Cr₁2 * R₂ + 3 * Cr₂1) * CU₁ ^ 2) * γβ ^ n := by
    have hc : 3 * |r₁ ^ 2 - 1| * |r₂| + 3 * |r₂ - 1| ≤
        (3 * Cr₁2 * R₂ + 3 * Cr₂1) * (qX ^ n + qY ^ n) := by
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hr₁2 zero_le_three) hr₂_abs
        (abs_nonneg r₂) (by positivity)
      linarith [show 3 * (Cr₁2 * (qX ^ n + qY ^ n)) * R₂ + 3 * (Cr₂1 * (qX ^ n + qY ^ n)) =
        (3 * Cr₁2 * R₂ + 3 * Cr₂1) * (qX ^ n + qY ^ n) by ring]
    calc (3 * |r₁ ^ 2 - 1| * |r₂| + 3 * |r₂ - 1|) * (∫ ω, U₁ ω ^ 2 * |U₂ ω| ∂P)
        ≤ ((3 * Cr₁2 * R₂ + 3 * Cr₂1) * (qX ^ n + qY ^ n)) * (CU₁ ^ 2 * b₁ ^ (2 * n)) :=
          mul_le_mul hc hU₁2U₂ (integral_nonneg fun _ ↦ by positivity) (by positivity)
      _ = (3 * Cr₁2 * R₂ + 3 * Cr₂1) * CU₁ ^ 2 * ((qX ^ n + qY ^ n) * b₁ ^ (2 * n)) := by ring
      _ ≤ (3 * Cr₁2 * R₂ + 3 * Cr₂1) * CU₁ ^ 2 * (2 * γβ ^ n) :=
          mul_le_mul_of_nonneg_left hqb (by positivity)
      _ = (2 * (3 * Cr₁2 * R₂ + 3 * Cr₂1) * CU₁ ^ 2) * γβ ^ n := by ring
  have hUΓ : ∀ {Γ : Ω → ℝ} {C q : ℝ}, 0 ≤ C → 0 ≤ q → q * b₁ ^ 2 ≤ γβ → MemLp Γ 2 P →
      (∫ ω, Γ ω ^ 2 ∂P ≤ C ^ 2 * q ^ (2 * n)) →
      ∫ ω, U₁ ω ^ 2 * |Γ ω| ∂P ≤ (CU₁ ^ 2 * C) * γβ ^ n := fun {Γ C q} hC hq hqb' hΓ2 hb ↦ by
    calc ∫ ω, U₁ ω ^ 2 * |Γ ω| ∂P
        ≤ √(∫ ω, U₁ ω ^ 4 ∂P) * √(∫ ω, Γ ω ^ 2 ∂P) := integral_sq_mul_abs_le hU₁4 hΓ2
      _ ≤ (CU₁ ^ 2 * b₁ ^ (2 * n)) * (C * q ^ n) :=
          mul_le_mul hU₁4_sq (sqrt_integral_sq_le hC hq n hb) (sqrt_nonneg _) (by positivity)
      _ = (CU₁ ^ 2 * C) * (q * b₁ ^ 2) ^ n := by simp only [mul_pow, ← pow_mul]; ring
      _ ≤ (CU₁ ^ 2 * C) * γβ ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqb' n) (by positivity)
  have hΓU : ∀ {Γ : Ω → ℝ} {C p : ℝ}, 0 ≤ p → p ≤ γβ → MemLp Γ 4 P →
      (∫ ω, Γ ω ^ 4 ∂P ≤ C ^ 4 * p ^ (2 * n)) →
      ∫ ω, Γ ω ^ 2 * |U₁ ω| ∂P ≤ C ^ 2 * γβ ^ n := fun {Γ C p} hp hpγ hΓ4 hb ↦
    (integral_sq_mul_abs_le hΓ4 hU₁2m).trans
      ((mul_le_mul (sqrt_integral_pow4_le hp n hb) hU₁2_sq (sqrt_nonneg _)
        (mul_nonneg (sq_nonneg _) (pow_nonneg hp n))).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpγ n) (sq_nonneg C)).trans_eq'
          (mul_one _).symm))
  have ht3 : (6 * r₁ ^ 2) * ((∫ ω, U₁ ω ^ 2 * |ΓX ω| ∂P) + ∫ ω, U₁ ω ^ 2 * |ΓY ω| ∂P) ≤
      ((6 * R₁ ^ 2) * (CU₁ ^ 2 * CγX2 + CU₁ ^ 2 * CγY2)) * γβ ^ n := by
    have hX := hUΓ hCγX2.le hqX hqXb₁2 hΓX2m hΓX2_b
    have hY := hUΓ hCγY2.le hqY hqYb₁2 hΓY2m hΓY2_b
    have hr1sq : r₁ ^ 2 ≤ R₁ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg r₁) hr₁_abs 2
    calc (6 * r₁ ^ 2) * ((∫ ω, U₁ ω ^ 2 * |ΓX ω| ∂P) + ∫ ω, U₁ ω ^ 2 * |ΓY ω| ∂P)
        ≤ (6 * R₁ ^ 2) * ((CU₁ ^ 2 * CγX2 + CU₁ ^ 2 * CγY2) * γβ ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr1sq (by norm_num)) (by linarith)
            (add_nonneg (integral_nonneg fun _ ↦ by positivity)
              (integral_nonneg fun _ ↦ by positivity)) (by positivity)
      _ = ((6 * R₁ ^ 2) * (CU₁ ^ 2 * CγX2 + CU₁ ^ 2 * CγY2)) * γβ ^ n := by ring
  have ht4 : (6 * |r₁|) * ((∫ ω, ΓX ω ^ 2 * |U₁ ω| ∂P) + ∫ ω, ΓY ω ^ 2 * |U₁ ω| ∂P) ≤
      ((6 * R₁) * (CγX4 ^ 2 + CγY4 ^ 2)) * γβ ^ n := by
    have hX := hΓU hpX4 hpX4_le hΓX4 hΓX4_b; have hY := hΓU hpY4 hpY4_le hΓY4 hΓY4_b
    calc (6 * |r₁|) * ((∫ ω, ΓX ω ^ 2 * |U₁ ω| ∂P) + ∫ ω, ΓY ω ^ 2 * |U₁ ω| ∂P)
        ≤ (6 * R₁) * ((CγX4 ^ 2 + CγY4 ^ 2) * γβ ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr₁_abs (by norm_num)) (by linarith)
            (add_nonneg (integral_nonneg fun _ ↦ by positivity)
              (integral_nonneg fun _ ↦ by positivity)) (by positivity)
      _ = ((6 * R₁) * (CγX4 ^ 2 + CγY4 ^ 2)) * γβ ^ n := by ring
  have ha1 := integral_add ((hi1.add hi2).add hi3) hi4
  have ha2 := integral_add (hi1.add hi2) hi3; have ha3 := integral_add hi1 hi2
  have ha4 := integral_add hi3a hi3b; have ha5 := integral_add hi4a hi4b
  dsimp only [Pi.add_apply] at ha1 ha2 ha3 ha4 ha5
  rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, ha4, ha5]
  linarith

private lemma variance_twoEffectSum_pos_all {k l : ℕ}
    {X Y : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ} {δX2 δΔ2 CX2 CΔ2 δY2 δΛ2 CY2 CΛ2 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ) (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2) (n : ℕ) :
    0 < variance (twoEffectSum X Y n) P := by
  obtain ⟨_, _, _, _, _, _, hb1X⟩ := linearRecursionCond1_iff.mp hc1X
  obtain ⟨_, _, _, _, _, _, hb1Y⟩ := linearRecursionCond1_iff.mp hc1Y
  cases n with
  | zero =>
    rw [show twoEffectSum X Y 0 = X 0 + Y 0 from funext (twoEffectSum_def X Y 0),
      (indepTwoRecursions_iff.mp hindep 0 |>.comp (φ := fun t : ℝ × (Fin k → ℝ) × ℝ ↦ t.1)
        (ψ := fun t : ℝ × (Fin l → ℝ) × ℝ ↦ t.1) (by fun_prop) (by fun_prop)).variance_add
        (hb1X 0).1 (hb1Y 0).1]
    exact add_pos (variance_pos_of_cond1 hc1X 0) (variance_pos_of_cond1 hc1Y 0)
  | succ m => exact variance_twoEffectSum_pos_of_cond1 hX hY hindep hc1X hc1Y m

private lemma twoEffect_stdize_props [IsProbabilityMeasure P] {k l : ℕ}
    {X Y : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 δY2 δΛ2 CY2 CΛ2 δY4 δΛ4 CY4 CΛ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ) (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2X : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hc2Y : LinearRecursionCond2 P Y Λ bLim δY2 δΛ2 δY4 δΛ4 CY4 CΛ4) (n : ℕ) :
    IsProbabilityMeasure (P.map (stdize P (twoEffectSum X Y n))) ∧
      MemLp id 3 (P.map (stdize P (twoEffectSum X Y n))) ∧
      MemLp id 2 (P.map (stdize P (twoEffectSum X Y n))) ∧
      (∫ x, x ∂P.map (stdize P (twoEffectSum X Y n)) = 0) ∧
      (∫ x, x ^ 2 ∂P.map (stdize P (twoEffectSum X Y n)) = 1) := by
  obtain ⟨_, _, _, _, _, _, hb1X⟩ := linearRecursionCond1_iff.mp hc1X
  obtain ⟨_, _, _, _, _, _, hb2X⟩ := linearRecursionCond2_iff.mp hc2X
  obtain ⟨_, _, _, _, _, _, hb1Y⟩ := linearRecursionCond1_iff.mp hc1Y
  obtain ⟨_, _, _, _, _, _, hb2Y⟩ := linearRecursionCond2_iff.mp hc2Y
  have hZeq : twoEffectSum X Y n = X n + Y n := funext (twoEffectSum_def X Y n)
  have hZm2 : MemLp (twoEffectSum X Y n) 2 P := by rw [hZeq]; exact (hb1X n).1.add (hb1Y n).1
  have hZm4 : MemLp (twoEffectSum X Y n) 4 P := by rw [hZeq]; exact (hb2X n).1.add (hb2Y n).1
  have hstd3 : MemLp (stdize P (twoEffectSum X Y n)) 3 P :=
    (memLp_stdize P hZm4).mono_exponent (by norm_num)
  have hμ3 : MemLp id 3 (P.map (stdize P (twoEffectSum X Y n))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hstd3.aemeasurable).mpr hstd3
  refine ⟨⟨by rw [Measure.map_apply_of_aemeasurable hstd3.aemeasurable MeasurableSet.univ]; simp⟩,
    hμ3, hμ3.mono_exponent (by norm_num), ?_, ?_⟩
  · rw [integral_map hstd3.aemeasurable (by fun_prop)]; exact integral_stdize P hZm2
  · rw [integral_map hstd3.aemeasurable (by fun_prop)]
    exact integral_sq_stdize P hZm2 (variance_twoEffectSum_pos_all hX hY hindep hc1X hc1Y n)

private lemma wassersteinEDist_twoEffect_zeroBias_ne_top [IsProbabilityMeasure P] {k l : ℕ}
    {X Y : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 δY2 δΛ2 CY2 CΛ2 δY4 δΛ4 CY4 CΛ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ) (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2X : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hc2Y : LinearRecursionCond2 P Y Λ bLim δY2 δΛ2 δY4 δΛ4 CY4 CΛ4) (n : ℕ) :
    TauCeti.wassersteinEDist 1 (P.map (stdize P (twoEffectSum X Y n)))
      (zeroBiasMeasure (P.map (stdize P (twoEffectSum X Y n)))) ≠ ⊤ := by
  let μ : Measure ℝ := P.map (stdize P (twoEffectSum X Y n))
  obtain ⟨hμP, hμ3, hμ2, hμm, hμv⟩ := twoEffect_stdize_props hX hY hindep hc1X hc2X hc1Y hc2Y n
  have _ : IsProbabilityMeasure μ := hμP
  have _ : IsProbabilityMeasure (zeroBiasMeasure μ) :=
    isProbabilityMeasure_zeroBiasMeasure hμ2 hμm (by rw [hμv]; positivity)
  have hfin1 : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ ↦ |x|) ν → TauCeti.HasFiniteMoment 1 ν := fun {ν} _ hint ↦ by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm (by fun_prop) measurable_edist_right.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [eDist_eq_eNorm_sub])).mp (memLp_one_iff_integrable.mpr hint)
  have h3abs : Integrable (fun x : ℝ ↦ |x| ^ 3) μ := by
    simpa [Real.norm_eq_abs] using hμ3.integrable_norm_rpow (by simp) (by simp)
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    (hfin1 (hμ2.integrable one_le_two).norm)).mp
      (hfin1 (by simpa using integrable_abs_pow_zeroBiasMeasure (m := 1) h3abs))

end Helpers

section PublicTheorems

/-- **Zero-Bias `W₁` Inequality for `U_{n+1}` (`arXiv:1911.06444v1`, Lemma 2.2)**:
`W₁(ℒ(U_{n+1}), ℒ(U_{n+1}*)) ≤ W₁(ℒ(\widetilde{X}_n), ℒ(\widetilde{X}_n*)) +`
`W₁(ℒ(\widetilde{Y}_n), ℒ(\widetilde{Y}_n*))`. -/
theorem bound_uNext_zeroBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    {n : ℕ} (hXm : MemLp (X n) 3 P) (hYm : MemLp (Y n) 3 P)
    (hσX : 0 < variance (X n) P) (hσY : 0 < variance (Y n) P)
    (hlam : twoEffectLambda a b n ≠ 0) :
    TauCeti.wassersteinEDist 1 (P.map (uNext P Xcopy Ycopy a b n))
        (zeroBiasMeasure (P.map (uNext P Xcopy Ycopy a b n))) ≤
      TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
          (zeroBiasMeasure (P.map (stdize P (X n)))) +
        TauCeti.wassersteinEDist 1 (P.map (stdize P (Y n)))
          (zeroBiasMeasure (P.map (stdize P (Y n)))) :=
  (uNext_properties P hX hY hindep hXm hYm hσX hσY hlam).2.2.2

/-- **Geometric Decay of the Stein Remainder `β_n` (`arXiv:1911.06444v1`, Section 3)**:
`β_n ≤ C_β γ_β^n` for some `C_β > 0` and `γ_β ∈ (0, 1)`. -/
theorem bound_betaTerm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 δY2 δΛ2 CY2 CΛ2 δY4 δΛ4 CY4 CΛ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2X : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hc2Y : LinearRecursionCond2 P Y Λ bLim δY2 δΛ2 δY4 δΛ4 CY4 CΛ4)
    (hpsiX : psiCoeff δY2 δX2 δX4 δΛ2 < 1)
    (hpsiY : psiCoeff δX2 δY2 δY4 δΔ2 < 1)
    (hbal : ∀ n, |variance (X n) P - variance (Y n) P| ≤
      (variance (Δ n) P + variance (Λ n) P) / max (lambdaSq (a n)) (lambdaSq (b n))) :
    ∃ Cβ > 0, ∃ γβ ∈ Ioo (0 : ℝ) 1, ∀ n, betaTerm P X Y Xcopy Ycopy a b n ≤ Cβ * γβ ^ n := by
  obtain ⟨_, hδX2, hδXΔ, hδΔ1, _, _, hb1X⟩ := linearRecursionCond1_iff.mp hc1X
  obtain ⟨hδX4, _, hphiX2, hphiX4, _, _, hb2X⟩ := linearRecursionCond2_iff.mp hc2X
  obtain ⟨_, hδY2, hδYΛ, hδΛ1, _, _, hb1Y⟩ := linearRecursionCond1_iff.mp hc1Y
  obtain ⟨hδY4, _, hphiY2, hphiY4, _, _, hb2Y⟩ := linearRecursionCond2_iff.mp hc2Y
  obtain ⟨CrX1, hCrX1, hrX1⟩ :=
    bound_rRatioX_pow_sub_one hX hY hindep hc1X hc1Y hbal (p := 1) le_rfl
  obtain ⟨CrX2, hCrX2, hrX2⟩ :=
    bound_rRatioX_pow_sub_one hX hY hindep hc1X hc1Y hbal (p := 2) (by decide)
  obtain ⟨CrX3, hCrX3, hrX3⟩ :=
    bound_rRatioX_pow_sub_one hX hY hindep hc1X hc1Y hbal (p := 3) (by decide)
  obtain ⟨CrY1, hCrY1, hrY1⟩ :=
    bound_rRatioY_pow_sub_one hX hY hindep hc1X hc1Y hbal (p := 1) le_rfl
  obtain ⟨CrY2, hCrY2, hrY2⟩ :=
    bound_rRatioY_pow_sub_one hX hY hindep hc1X hc1Y hbal (p := 2) (by decide)
  obtain ⟨CrY3, hCrY3, hrY3⟩ :=
    bound_rRatioY_pow_sub_one hX hY hindep hc1X hc1Y hbal (p := 3) (by decide)
  obtain ⟨CγX2, hCγX2, hγX2⟩ := bound_gammaTermX_sq hX hY hindep hc1X hc1Y
  obtain ⟨CγY2, hCγY2, hγY2⟩ := bound_gammaTermY_sq hX hY hindep hc1X hc1Y
  obtain ⟨CγX4, hCγX4, hγX4⟩ := bound_gammaTermX_fourth hX hY hindep hc1X hc2X hc1Y
  obtain ⟨CγY4, hCγY4, hγY4⟩ := bound_gammaTermY_fourth hX hY hindep hc1X hc1Y hc2Y
  obtain ⟨CUX, hCUX, hUX4⟩ := bound_uTermX_fourth hX hc1X hc2X
  obtain ⟨CUY, hCUY, hUY4⟩ := bound_uTermY_fourth hY hc1Y hc2Y
  obtain ⟨γβ, hγβ, hqX_le, hqY_le, hqXbX2, hqYbX2, hqXbY2, hqYbY2, hpX4_le, hpY4_le⟩ :=
    exists_beta_rate_bounds hδX2 hδXΔ hδΔ1 hδX4 hphiX2 hphiX4
      hδY2 hδYΛ hδΛ1 hδY4 hphiY2 hphiY4 hpsiX hpsiY
  have h1mX : 0 < 1 - δX2 := by linarith
  have h1mY : 0 < 1 - δY2 := by linarith
  have hqX0 : 0 ≤ (1 - δΔ2) / (1 - δX2) := div_nonneg (by linarith) h1mX.le
  have hqY0 : 0 ≤ (1 - δΛ2) / (1 - δY2) := div_nonneg (by linarith) h1mY.le
  let RX : ℝ := 1 + 2 * CrX1; let RY : ℝ := 1 + 2 * CrY1
  let K1 : ℝ := 2 * CrX1 + 2 * CrY1 + CγX2 + CγY2
  let KX3 : ℝ := 2 * CrX3 * CUX ^ 2 + 2 * (3 * CrX2 * RY + 3 * CrY1) * CUX ^ 2 +
    (6 * RX ^ 2) * (CUX ^ 2 * CγX2 + CUX ^ 2 * CγY2) + (6 * RX) * (CγX4 ^ 2 + CγY4 ^ 2)
  let KY3 : ℝ := 2 * CrY3 * CUY ^ 2 + 2 * (3 * CrY2 * RX + 3 * CrX1) * CUY ^ 2 +
    (6 * RY ^ 2) * (CUY ^ 2 * CγX2 + CUY ^ 2 * CγY2) + (6 * RY) * (CγX4 ^ 2 + CγY4 ^ 2)
  let K3 : ℝ := KX3 + KY3 + 4 * (CγX2 * CγX4 ^ 2) + 4 * (CγY2 * CγY4 ^ 2)
  refine ⟨K1 + (1 / 2 : ℝ) * K3, by positivity, γβ, hγβ, fun n ↦ ?_⟩
  let W : Ω → ℝ := stdize P (twoEffectSum X Y (n + 1))
  let UX : Ω → ℝ := uTermX P Xcopy a b n; let UY : Ω → ℝ := uTermY P Ycopy a b n
  let ΓX : Ω → ℝ := gammaTermX P X Y Δ n; let ΓY : Ω → ℝ := gammaTermY P X Y Λ n
  have hUX_mem4 : MemLp UX 4 P := by
    rw [show UX = fun ω ↦ ∑ i, (a n i / twoEffectLambda a b n) * stdize P (Xcopy n i) ω by
      ext; simp [UX, uTermX_def]]
    exact memLp_weighted_sum_stdize _ (hb2X n).1
      ((isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.2 n)
  have hUY_mem4 : MemLp UY 4 P := by
    rw [show UY = fun ω ↦ ∑ j, (b n j / twoEffectLambda a b n) * stdize P (Ycopy n j) ω by
      ext; simp [UY, uTermY_def]]
    exact memLp_weighted_sum_stdize _ (hb2Y n).1
      ((isApproxLinearRecursion_iff.mp hY).2.2.2.2.2.2 n)
  have hΓX_mem4 : MemLp ΓX 4 P := by
    rw [show ΓX = fun ω ↦ (√(variance (twoEffectSum X Y (n + 1)) P))⁻¹ *
        (Δ n ω - ∫ ω', Δ n ω' ∂P) by
      ext; dsimp only [ΓX]; rw [gammaTermX_def, div_eq_mul_inv, mul_comm]]
    exact ((hb2X n).2.1.sub (memLp_const _)).const_mul _
  have hΓY_mem4 : MemLp ΓY 4 P := by
    rw [show ΓY = fun ω ↦ (√(variance (twoEffectSum X Y (n + 1)) P))⁻¹ *
        (Λ n ω - ∫ ω', Λ n ω' ∂P) by
      ext; dsimp only [ΓY]; rw [gammaTermY_def, div_eq_mul_inv, mul_comm]]
    exact ((hb2Y n).2.1.sub (memLp_const _)).const_mul _
  have hW_mem4 : MemLp W 4 P := by
    dsimp only [W]; rw [show twoEffectSum X Y (n + 1) = X (n + 1) + Y (n + 1) by
      ext; exact twoEffectSum_def X Y (n + 1) _]
    exact memLp_stdize P ((hb2X (n + 1)).1.add (hb2Y (n + 1)).1)
  have hq_sum_le : ((1 - δΔ2) / (1 - δX2)) ^ n + ((1 - δΛ2) / (1 - δY2)) ^ n ≤ 2 * γβ ^ n := by
    linarith [pow_le_pow_left₀ hqX0 hqX_le n, pow_le_pow_left₀ hqY0 hqY_le n]
  have hrX1_le : |rRatioX P X Y a b n - 1| ≤ 2 * CrX1 * γβ ^ n := by
    have hb := hrX1 n; simp only [pow_one] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left hq_sum_le hCrX1.le).trans_eq (by ring))
  have hrY1_le : |rRatioY P X Y a b n - 1| ≤ 2 * CrY1 * γβ ^ n := by
    have hb := hrY1 n; simp only [pow_one] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left hq_sum_le hCrY1.le).trans_eq (by ring))
  have hdecomp : ∀ ω, W ω =
      rRatioX P X Y a b n * UX ω + rRatioY P X Y a b n * UY ω + (ΓX ω + ΓY ω) := fun ω ↦ by
    simpa only [W, UX, UY, gammaSum_def, ΓX, ΓY] using
      stdize_twoEffectSum_succ_eq_all P hX hY (fun m ↦ (hb1X m).1) (fun m ↦ (hb1Y m).1)
        (fun m ↦ (hb1X m).2.1) (fun m ↦ (hb1Y m).2.1) n
        (variance_pos_of_cond1 hc1X n) (variance_pos_of_cond1 hc1Y n) ω
  have hdiff1_le : ∫ ω, |W ω - uNext P Xcopy Ycopy a b n ω| ∂P ≤ K1 * γβ ^ n := by
    have hUX2m := hUX_mem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    have hUY2m := hUY_mem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    have hΓX2m := hΓX_mem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    have hΓY2m := hΓY_mem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    have hpt : ∀ ω, |W ω - uNext P Xcopy Ycopy a b n ω| ≤
        |rRatioX P X Y a b n - 1| * |UX ω| + |rRatioY P X Y a b n - 1| * |UY ω| +
          |ΓX ω| + |ΓY ω| := fun ω ↦ by
      rw [show W ω - uNext P Xcopy Ycopy a b n ω =
          (rRatioX P X Y a b n - 1) * UX ω + (rRatioY P X Y a b n - 1) * UY ω +
            ΓX ω + ΓY ω by rw [hdecomp ω, uNext_def]; dsimp only [UX, UY]; ring]
      have h3 := abs_add_le ((rRatioX P X Y a b n - 1) * UX ω) ((rRatioY P X Y a b n - 1) * UY ω)
      rw [abs_mul, abs_mul] at h3
      linarith [abs_add_le ((rRatioX P X Y a b n - 1) * UX ω +
          (rRatioY P X Y a b n - 1) * UY ω + ΓX ω) (ΓY ω),
        abs_add_le ((rRatioX P X Y a b n - 1) * UX ω +
          (rRatioY P X Y a b n - 1) * UY ω) (ΓX ω)]
    have hiUX : Integrable (fun ω ↦ |rRatioX P X Y a b n - 1| * |UX ω|) P := by
      simpa [Real.norm_eq_abs] using (hUX2m.integrable one_le_two).norm.const_mul _
    have hiUY : Integrable (fun ω ↦ |rRatioY P X Y a b n - 1| * |UY ω|) P := by
      simpa [Real.norm_eq_abs] using (hUY2m.integrable one_le_two).norm.const_mul _
    have hiΓX : Integrable (fun ω ↦ |ΓX ω|) P := by
      simpa [Real.norm_eq_abs] using (hΓX2m.integrable one_le_two).norm
    have hiΓY : Integrable (fun ω ↦ |ΓY ω|) P := by
      simpa [Real.norm_eq_abs] using (hΓY2m.integrable one_le_two).norm
    have hlhs_int : Integrable (fun ω ↦ |W ω - uNext P Xcopy Ycopy a b n ω|) P := by
      rw [show uNext P Xcopy Ycopy a b n = UX + UY from funext (uNext_def P Xcopy Ycopy a b n)]
      simpa [Real.norm_eq_abs] using
        (((hW_mem4.mono_exponent (by norm_num)).integrable one_le_two).sub
          (((hUX_mem4.add hUY_mem4).mono_exponent (by norm_num)).integrable one_le_two)).norm
    have ha1 := integral_add ((hiUX.add hiUY).add hiΓX) hiΓY
    have ha2 := integral_add (hiUX.add hiUY) hiΓX; have ha3 := integral_add hiUX hiUY
    dsimp only [Pi.add_apply] at ha1 ha2 ha3
    calc ∫ ω, |W ω - uNext P Xcopy Ycopy a b n ω| ∂P
        ≤ ∫ ω, (|rRatioX P X Y a b n - 1| * |UX ω| + |rRatioY P X Y a b n - 1| * |UY ω| +
            |ΓX ω| + |ΓY ω|) ∂P :=
          integral_mono hlhs_int (((hiUX.add hiUY).add hiΓX).add hiΓY) hpt
      _ = |rRatioX P X Y a b n - 1| * (∫ ω, |UX ω| ∂P) +
            |rRatioY P X Y a b n - 1| * (∫ ω, |UY ω| ∂P) +
            (∫ ω, |ΓX ω| ∂P) + ∫ ω, |ΓY ω| ∂P := by
          rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul]
      _ ≤ (2 * CrX1 * γβ ^ n) * 1 + (2 * CrY1 * γβ ^ n) * 1 +
            CγX2 * γβ ^ n + CγY2 * γβ ^ n :=
          add_le_add (add_le_add (add_le_add
            (mul_le_mul hrX1_le ((integral_abs_le_sqrt_sq hUX2m).trans (by
                rw [← sqrt_one]; exact Real.sqrt_le_sqrt (integral_uTermX_sq_le_one hX hc1X n)))
              (integral_nonneg fun _ ↦ abs_nonneg _)
              (mul_nonneg (by positivity) (pow_nonneg hγβ.1.le n)))
            (mul_le_mul hrY1_le ((integral_abs_le_sqrt_sq hUY2m).trans (by
                rw [← sqrt_one]; exact Real.sqrt_le_sqrt (integral_uTermY_sq_le_one hY hc1Y n)))
              (integral_nonneg fun _ ↦ abs_nonneg _)
              (mul_nonneg (by positivity) (pow_nonneg hγβ.1.le n))))
            ((integral_abs_le_sqrt_sq hΓX2m).trans
              ((sqrt_integral_sq_le hCγX2.le hqX0 n (hγX2 n)).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqX0 hqX_le n) hCγX2.le))))
            ((integral_abs_le_sqrt_sq hΓY2m).trans
              ((sqrt_integral_sq_le hCγY2.le hqY0 n (hγY2 n)).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqY0 hqY_le n) hCγY2.le)))
      _ = K1 * γβ ^ n := by dsimp only [K1]; ring
  have hΓX4_p : ∫ ω, ΓX ω ^ 4 ∂P ≤ CγX4 ^ 4 * (((1 - δΔ4) / (1 - δX2)) ^ 2) ^ (2 * n) := by
    rw [show (((1 - δΔ4) / (1 - δX2)) ^ 2) ^ (2 * n) = ((1 - δΔ4) / (1 - δX2)) ^ (4 * n) by
      rw [← pow_mul]; ring]; exact hγX4 n
  have hΓY4_p : ∫ ω, ΓY ω ^ 4 ∂P ≤ CγY4 ^ 4 * (((1 - δΛ4) / (1 - δY2)) ^ 2) ^ (2 * n) := by
    rw [show (((1 - δΛ4) / (1 - δY2)) ^ 2) ^ (2 * n) = ((1 - δΛ4) / (1 - δY2)) ^ (4 * n) by
      rw [← pow_mul]; ring]; exact hγY4 n
  obtain ⟨hiHX, hHX_le⟩ := integral_cubic_half_le hUX_mem4 hUY_mem4 hΓX_mem4 hΓY_mem4 n
    hCrX2 hCrX3 hCrY1 hCUX hCγX2 hCγY2 hqX0 hqY0 (by positivity) (sq_nonneg _) (sq_nonneg _)
    (by positivity) (by positivity) (abs_le_one_add_of_sub_one_le (by positivity) hγβ hrX1_le)
    (abs_le_one_add_of_sub_one_le (by positivity) hγβ hrY1_le)
    (by simpa using hrY1 n) (hrX2 n) (hrX3 n) hpX4_le hpY4_le hqXbX2 hqYbX2
    (integral_uTermX_sq_le_one hX hc1X n) (integral_uTermY_sq_le_one hY hc1Y n)
    (hUX4 n) (hγX2 n) (hγY2 n) hΓX4_p hΓY4_p
  obtain ⟨hiHY, hHY_le⟩ := integral_cubic_half_le hUY_mem4 hUX_mem4 hΓX_mem4 hΓY_mem4 n
    hCrY2 hCrY3 hCrX1 hCUY hCγX2 hCγY2 hqX0 hqY0 (by positivity) (sq_nonneg _) (sq_nonneg _)
    (by positivity) (by positivity) (abs_le_one_add_of_sub_one_le (by positivity) hγβ hrY1_le)
    (abs_le_one_add_of_sub_one_le (by positivity) hγβ hrX1_le)
    (by simpa using hrX1 n) (hrY2 n) (hrY3 n) hpX4_le hpY4_le hqXbY2 hqYbY2
    (integral_uTermY_sq_le_one hY hc1Y n) (integral_uTermX_sq_le_one hX hc1X n)
    (hUY4 n) (hγX2 n) (hγY2 n) hΓX4_p hΓY4_p
  have hiΓX3 : Integrable (fun ω ↦ 4 * |ΓX ω| ^ 3) P :=
    (integrable_abs_cube_of_memLp4 hΓX_mem4).const_mul (4 : ℝ)
  have hiΓY3 : Integrable (fun ω ↦ 4 * |ΓY ω| ^ 3) P :=
    (integrable_abs_cube_of_memLp4 hΓY_mem4).const_mul (4 : ℝ)
  have hΓX3_le := integral_abs_cube_bound hΓX_mem4 hCγX2.le hqX0 (sq_nonneg _)
    (hqX_le.trans hγβ.2.le) hpX4_le n (hγX2 n) hΓX4_p
  have hΓY3_le := integral_abs_cube_bound hΓY_mem4 hCγY2.le hqY0 (sq_nonneg _)
    (hqY_le.trans hγβ.2.le) hpY4_le n (hγY2 n) hΓY4_p
  have hlhs3 : Integrable (fun ω ↦ |W ω ^ 3 - uNext P Xcopy Ycopy a b n ω ^ 3|) P := by
    have hU4 : MemLp (uNext P Xcopy Ycopy a b n) 4 P := by
      rw [show uNext P Xcopy Ycopy a b n = UX + UY from funext (uNext_def P Xcopy Ycopy a b n)]
      exact hUX_mem4.add hUY_mem4
    exact (((integrable_abs_cube_of_memLp4 hW_mem4).mono' (hW_mem4.aestronglyMeasurable.pow 3)
        (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])).sub
      ((integrable_abs_cube_of_memLp4 hU4).mono' (hU4.aestronglyMeasurable.pow 3)
        (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs]))).norm
  have hdiff3_le : ∫ ω, |W ω ^ 3 - uNext P Xcopy Ycopy a b n ω ^ 3| ∂P ≤ K3 * γβ ^ n := by
    let fX : Ω → ℝ := fun ω ↦
      |rRatioX P X Y a b n ^ 3 - 1| * |UX ω| ^ 3 +
        (3 * |rRatioX P X Y a b n ^ 2 - 1| * |rRatioY P X Y a b n| +
          3 * |rRatioY P X Y a b n - 1|) * (UX ω ^ 2 * |UY ω|) +
        (6 * rRatioX P X Y a b n ^ 2) * (UX ω ^ 2 * |ΓX ω| + UX ω ^ 2 * |ΓY ω|) +
        (6 * |rRatioX P X Y a b n|) * (ΓX ω ^ 2 * |UX ω| + ΓY ω ^ 2 * |UX ω|)
    let fY : Ω → ℝ := fun ω ↦
      |rRatioY P X Y a b n ^ 3 - 1| * |UY ω| ^ 3 +
        (3 * |rRatioY P X Y a b n ^ 2 - 1| * |rRatioX P X Y a b n| +
          3 * |rRatioX P X Y a b n - 1|) * (UY ω ^ 2 * |UX ω|) +
        (6 * rRatioY P X Y a b n ^ 2) * (UY ω ^ 2 * |ΓX ω| + UY ω ^ 2 * |ΓY ω|) +
        (6 * |rRatioY P X Y a b n|) * (ΓX ω ^ 2 * |UY ω| + ΓY ω ^ 2 * |UY ω|)
    have hmono := integral_mono hlhs3 ((hiHX.add hiHY).add (hiΓX3.add hiΓY3)) fun ω ↦ by
      rw [hdecomp ω, uNext_def]; dsimp only [UX, UY, fX, fY]
      exact cubic_twoEffect_pointwise (rRatioX P X Y a b n) (rRatioY P X Y a b n)
        (uTermX P Xcopy a b n ω) (uTermY P Ycopy a b n ω) (ΓX ω) (ΓY ω)
    have ha1 := integral_add (hiHX.add hiHY) (hiΓX3.add hiΓY3)
    have ha2 := integral_add hiHX hiHY; have ha3 := integral_add hiΓX3 hiΓY3
    dsimp only [Pi.add_apply] at ha1 ha2 ha3
    have hint_eq : ∫ ω, ((fX ω + fY ω) + (4 * |ΓX ω| ^ 3 + 4 * |ΓY ω| ^ 3)) ∂P =
        (∫ ω, fX ω ∂P) + (∫ ω, fY ω ∂P) +
          (4 * (∫ ω, |ΓX ω| ^ 3 ∂P) + 4 * (∫ ω, |ΓY ω| ^ 3 ∂P)) := by
      rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul]
    linarith [hmono.trans_eq hint_eq, hHX_le, hHY_le, hΓX3_le, hΓY3_le,
      show (KX3 * γβ ^ n + KY3 * γβ ^ n) +
          (4 * ((CγX2 * CγX4 ^ 2) * γβ ^ n) + 4 * ((CγY2 * CγY4 ^ 2) * γβ ^ n)) =
        K3 * γβ ^ n by dsimp only [K3]; ring]
  rw [betaTerm_def]; dsimp only [W] at hdiff1_le hdiff3_le
  linarith [show K1 * γβ ^ n + (1 / 2 : ℝ) * (K3 * γβ ^ n) =
    (K1 + (1 / 2 : ℝ) * K3) * γβ ^ n by ring]

/-- **Two-Effect Zero-Bias Geometric Convergence (`arXiv:1911.06444v1`, Section 3)**:
under Conditions 1.1 and 1.2, `ψ_{X,Y,Λ} < 1`, `ψ_{Y,X,Δ} < 1`, and variance balance,
`W₁(ℒ(\widetilde{Z}_n), ℒ(\widetilde{Z}_n*)) ≤ C γ^n`. -/
theorem two_effect_normal_approx_zeroBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 δY2 δΛ2 CY2 CΛ2 δY4 δΛ4 CY4 CΛ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2X : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hc2Y : LinearRecursionCond2 P Y Λ bLim δY2 δΛ2 δY4 δΛ4 CY4 CΛ4)
    (hpsiX : psiCoeff δY2 δX2 δX4 δΛ2 < 1)
    (hpsiY : psiCoeff δX2 δY2 δY4 δΔ2 < 1)
    (hbal : ∀ n, |variance (X n) P - variance (Y n) P| ≤
      (variance (Δ n) P + variance (Λ n) P) / max (lambdaSq (a n)) (lambdaSq (b n))) :
    ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ,
      TauCeti.wassersteinEDist 1 (P.map (stdize P (twoEffectSum X Y n)))
          (zeroBiasMeasure (P.map (stdize P (twoEffectSum X Y n)))) ≤
        ENNReal.ofReal (C * γ ^ n) := by
  obtain ⟨hlimX, _, _, _, _, _, hb1X⟩ := linearRecursionCond1_iff.mp hc1X
  obtain ⟨_, _, _, _, _, _, hb2X⟩ := linearRecursionCond2_iff.mp hc2X
  obtain ⟨_, _, _, _, _, _, hb1Y⟩ := linearRecursionCond1_iff.mp hc1Y
  obtain ⟨_, _, _, _, _, _, hb2Y⟩ := linearRecursionCond2_iff.mp hc2Y
  obtain ⟨CX, hCX, γX, hγX, hzbX⟩ := goldstein_single_effect_zeroBias hX hc1X hc2X
  obtain ⟨CY, hCY, γY, hγY, hzbY⟩ := goldstein_single_effect_zeroBias hY hc1Y hc2Y
  obtain ⟨Cβ, hCβ, γβ, hγβ, hbeta⟩ :=
    bound_betaTerm P hX hY hindep hc1X hc2X hc1Y hc2Y hpsiX hpsiY hbal
  have htend_sq : Tendsto (fun n ↦ lambdaSq (a n)) atTop (𝓝 (lambdaSq aLim)) := by
    simp only [lambdaSq_def]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]; exact (((hasLinearLimit_iff.mp hlimX).1 i).pow 2).add ih
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (htend_sq (Ioi_mem_nhds (lambdaSq_pos_of_cond1 hc1X)))
  let C₀ : ℝ := CX + CY + Cβ; let α : ℝ := max (max γX γY) γβ
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; linarith
  have hα0 : 0 ≤ α := le_trans hγβ.1.le (le_max_right _ _)
  have hα1 : α < 1 := max_lt (max_lt hγX.2 hγY.2) hγβ.2
  let d : ℕ → ℝ := fun n ↦
    (TauCeti.wassersteinEDist 1 (P.map (stdize P (twoEffectSum X Y n)))
      (zeroBiasMeasure (P.map (stdize P (twoEffectSum X Y n))))).toReal
  have hstep : ∀ n ≥ N₀, d (n + 1) ≤ 0 * d n + C₀ * α ^ n := by
    intro n hn
    have ha_pos : 0 < lambdaSq (a n) := hN₀ n hn
    have hlam_pos : 0 < twoEffectLambda a b n := by
      rw [twoEffectLambda_def]; refine sqrt_pos.mpr ?_
      rw [twoEffectLambdaSq_def]; linarith [lambdaSq_nonneg (b n)]
    obtain ⟨hU_mem3, hU_int, hU_sq, hU_zb⟩ := uNext_properties P hX hY hindep
      ((hb2X n).1.mono_exponent (by norm_num)) ((hb2Y n).1.mono_exponent (by norm_num))
      (variance_pos_of_cond1 hc1X n) (variance_pos_of_cond1 hc1Y n) hlam_pos.ne'
    have hZeq : twoEffectSum X Y (n + 1) = X (n + 1) + Y (n + 1) :=
      funext (twoEffectSum_def X Y (n + 1))
    have hZm2 : MemLp (twoEffectSum X Y (n + 1)) 2 P := by
      rw [hZeq]; exact (hb1X (n + 1)).1.add (hb1Y (n + 1)).1
    have hZm3 : MemLp (twoEffectSum X Y (n + 1)) 3 P := by
      rw [hZeq]; exact ((hb2X (n + 1)).1.add (hb2Y (n + 1)).1).mono_exponent (by norm_num)
    have hcub := wassersteinEDist_one_zeroBiasMeasure_cubic_perturbation
      (memLp_stdize P hZm3) hU_mem3 (integral_stdize P hZm2)
      (integral_sq_stdize P hZm2 (variance_twoEffectSum_pos_of_cond1 hX hY hindep hc1X hc1Y n))
      hU_int hU_sq
    have hfin :=
      wassersteinEDist_twoEffect_zeroBias_ne_top hX hY hindep hc1X hc2X hc1Y hc2Y (n + 1)
    have hrhs_nn : 0 ≤ 0 * d n + C₀ * α ^ n := by positivity
    have hcomb : ENNReal.ofReal (d (n + 1)) ≤ ENNReal.ofReal (0 * d n + C₀ * α ^ n) := by
      dsimp only [d]; rw [ENNReal.ofReal_toReal hfin, zero_mul, zero_add]
      have hγX_α : γX ^ n ≤ α ^ n :=
        pow_le_pow_left₀ hγX.1.le (le_trans (le_max_left γX γY) (le_max_left _ γβ)) n
      have hγY_α : γY ^ n ≤ α ^ n :=
        pow_le_pow_left₀ hγY.1.le (le_trans (le_max_right γX γY) (le_max_left _ γβ)) n
      have hγβ_α : γβ ^ n ≤ α ^ n := pow_le_pow_left₀ hγβ.1.le (le_max_right _ _) n
      calc TauCeti.wassersteinEDist 1 (P.map (stdize P (twoEffectSum X Y (n + 1))))
              (zeroBiasMeasure (P.map (stdize P (twoEffectSum X Y (n + 1)))))
          ≤ TauCeti.wassersteinEDist 1 (P.map (uNext P Xcopy Ycopy a b n))
                (zeroBiasMeasure (P.map (uNext P Xcopy Ycopy a b n))) +
              ENNReal.ofReal (betaTerm P X Y Xcopy Ycopy a b n) := by
            rw [betaTerm_def]; exact hcub
        _ ≤ (TauCeti.wassersteinEDist 1 (P.map (stdize P (X n)))
                (zeroBiasMeasure (P.map (stdize P (X n)))) +
              TauCeti.wassersteinEDist 1 (P.map (stdize P (Y n)))
                (zeroBiasMeasure (P.map (stdize P (Y n))))) +
              ENNReal.ofReal (Cβ * γβ ^ n) :=
            add_le_add hU_zb (ENNReal.ofReal_le_ofReal (hbeta n))
        _ ≤ (ENNReal.ofReal (CX * γX ^ n) + ENNReal.ofReal (CY * γY ^ n)) +
              ENNReal.ofReal (Cβ * γβ ^ n) := add_le_add (add_le_add (hzbX n) (hzbY n)) le_rfl
        _ ≤ (ENNReal.ofReal (CX * α ^ n) + ENNReal.ofReal (CY * α ^ n)) +
              ENNReal.ofReal (Cβ * α ^ n) := add_le_add
            (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hγX_α hCX.le))
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hγY_α hCY.le)))
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hγβ_α hCβ.le))
        _ = ENNReal.ofReal (C₀ * α ^ n) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp only [C₀]; ring
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hcomb
  obtain ⟨C, hC, γ, hγ, hbnd⟩ := geometric_recurrence_bound (d := d)
    (fun _ ↦ ENNReal.toReal_nonneg) le_rfl zero_lt_one hα0 hα1 hC₀.le hstep
  refine ⟨C, hC, γ, hγ, fun n ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal
    (wassersteinEDist_twoEffect_zeroBias_ne_top hX hY hindep hc1X hc2X hc1Y hc2Y n)]
  exact ENNReal.ofReal_le_ofReal (hbnd n)

/-- **Two-Effect `1`-Wasserstein Normal Approximation (`arXiv:1911.06444v1`, Theorem 1.4)**:
`W₁(ℒ(\widetilde{Z}_n), N(0, 1)) ≤ C γ^n`. -/
theorem two_effect_normal_approx_wasserstein {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 δY2 δΛ2 CY2 CΛ2 δY4 δΛ4 CY4 CΛ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2X : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hc2Y : LinearRecursionCond2 P Y Λ bLim δY2 δΛ2 δY4 δΛ4 CY4 CΛ4)
    (hpsiX : psiCoeff δY2 δX2 δX4 δΛ2 < 1)
    (hpsiY : psiCoeff δX2 δY2 δY4 δΔ2 < 1)
    (hbal : ∀ n, |variance (X n) P - variance (Y n) P| ≤
      (variance (Δ n) P + variance (Λ n) P) / max (lambdaSq (a n)) (lambdaSq (b n))) :
    ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ,
      TauCeti.wassersteinEDist 1 (P.map (stdize P (twoEffectSum X Y n))) (gaussianReal 0 1) ≤
        ENNReal.ofReal (C * γ ^ n) := by
  obtain ⟨C₀, hC₀, γ, hγ, hzb⟩ :=
    two_effect_normal_approx_zeroBias P hX hY hindep hc1X hc2X hc1Y hc2Y hpsiX hpsiY hbal
  refine ⟨2 * C₀, by positivity, γ, hγ, fun n ↦ ?_⟩
  let μ : Measure ℝ := P.map (stdize P (twoEffectSum X Y n))
  obtain ⟨hμP, _, hμ2, hμm, hμv⟩ := twoEffect_stdize_props hX hY hindep hc1X hc2X hc1Y hc2Y n
  have _ : IsProbabilityMeasure μ := hμP
  calc TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)
      ≤ 2 * TauCeti.wassersteinEDist 1 μ (zeroBiasMeasure μ) :=
        wassersteinEDist_one_gaussianReal_zero_one_le_two_mul_zeroBiasMeasure hμ2 hμm hμv
    _ ≤ 2 * ENNReal.ofReal (C₀ * γ ^ n) := by gcongr; exact hzb n
    _ = ENNReal.ofReal ((2 * C₀) * γ ^ n) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring

/-- **Two-Effect `L¹` CDF Normal Approximation (`arXiv:1911.06444v1`, Theorem 1.4)**:
`∫ t, |F_{\widetilde{Z}_n}(t) - Φ(t)| dt ≤ C γ^n`. -/
theorem two_effect_normal_approx_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 δY2 δΛ2 CY2 CΛ2 δY4 δΛ4 CY4 CΛ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2X : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hc2Y : LinearRecursionCond2 P Y Λ bLim δY2 δΛ2 δY4 δΛ4 CY4 CΛ4)
    (hpsiX : psiCoeff δY2 δX2 δX4 δΛ2 < 1)
    (hpsiY : psiCoeff δX2 δY2 δY4 δΔ2 < 1)
    (hbal : ∀ n, |variance (X n) P - variance (Y n) P| ≤
      (variance (Δ n) P + variance (Λ n) P) / max (lambdaSq (a n)) (lambdaSq (b n))) :
    ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ,
      ∫ t, |cdf (P.map (stdize P (twoEffectSum X Y n))) t - cdf (gaussianReal 0 1) t| ≤
        C * γ ^ n := by
  obtain ⟨C, hC, γ, hγ, hw⟩ :=
    two_effect_normal_approx_wasserstein P hX hY hindep hc1X hc2X hc1Y hc2Y hpsiX hpsiY hbal
  refine ⟨C, hC, γ, hγ, fun n ↦ ?_⟩
  have _ : IsProbabilityMeasure (P.map (stdize P (twoEffectSum X Y n))) :=
    (twoEffect_stdize_props hX hY hindep hc1X hc2X hc1Y hc2Y n).1
  exact integral_abs_cdf_sub_le_of_wassersteinEDist_one_le
    (mul_nonneg hC.le (pow_nonneg hγ.1.le n)) (hw n)

end PublicTheorems

end Papers.arxiv_1911_06444
