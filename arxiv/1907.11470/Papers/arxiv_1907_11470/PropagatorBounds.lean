module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Jaiswal, D. Bahuguna, "Study of
   fractional evolution equations involving Hilfer fractional derivative of order $1<\gamma<2$
   and type $0 \leq \delta \leq 1$", arXiv:1907.11470, https://arxiv.org/abs/1907.11470.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_11470.Defs
public import PaperLib.Analysis.Noncompactness.BochnerIntegral

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Slice Noncompactness Estimates and Fractional Sine and Propagator Operator Bounds

Hausdorff measure of noncompactness estimates on $I = [0, T]$ together with the bundled continuous
linear sine family $S_{\gamma, \delta}(t)$ and semilinear propagator family $P_{\gamma, \delta}(t)$,
their singular power norm bounds, and their strong continuity on $(0, \infty)$ for
`arXiv:1907.11470` (Anjali Jaiswal and D. Bahuguna, *Study of fractional evolution equations
involving Hilfer fractional derivative of order $1 < \gamma < 2$ and type $0 \leq \delta \leq 1$*),
proved under standard Lean axioms.

## Main declarations

- `continuous_mnc_evalSlice`, `mnc_integralSlice_le`, `mnc_eq_sSup_evalSlice`,
  `isGreatest_mnc_evalSlice`, `prop2_8_separable`, `prop2_8_majorant`, `prop2_9_exists_seq`:
  Section 2.1 Hausdorff measure-of-noncompactness slice and Bochner integral estimates.
- `HasCosineGrowthBound`, `associatedSineCLM`, `propagatorPCLM`, `norm_associatedSineCLM_le`,
  `norm_propagatorPCLM_le`, `continuousOn_associatedSineCLM`, `continuousOn_propagatorPCLM`:
  Hypothesis `(H1)`, bundled operators $S_{\gamma, \delta}$ and $P_{\gamma, \delta}$, and Lemmas 5
  and 6.

## Source correspondence

`main.tex` (`arXiv:1907.11470`): Section 2.1 Propositions 1–3 (lines 162–186) and Section 5
Hypothesis `(H1)` (line 601), bundled operator families $S_{\gamma, \delta}$ and
$P_{\gamma, \delta}$, Lemma 5 (lines 609–621), and Lemma 6 (lines 654–680).
-/

@[expose] public section

namespace Papers.arxiv_1907_11470

open Filter MeasureTheory Set
open scoped Pointwise Topology

/-! ### Noncompactness Estimates for Equicontinuous Slices and Bochner Integrals -/

section NoncompactnessEstimates

/-- Continuity of $t \mapsto \psi(\Phi(t))$ on $[0, T]$ for bounded equicontinuous $\Phi$. -/
theorem continuous_mnc_evalSlice {T : ℝ} {X : Type*} [PseudoMetricSpace X] {Φ : Set C(Icc 0 T, X)}
    (hΦ_bdd : Bornology.IsBounded Φ) (hΦ_equi : Equicontinuous ((↑) : Φ → Icc 0 T → X)) :
    Continuous (fun t : Icc 0 T ↦ Metric.hausdorffNoncompactness (evalSlice Φ t)) := by
  simpa only [evalSlice_def] using Metric.continuous_hausdorffNoncompactness_eval_Icc hΦ_bdd hΦ_equi

/-- Interval-integral noncompactness bound on $[0, T]$ ($0 \le T$). -/
theorem mnc_integralSlice_le {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (h0T : 0 ≤ T) {Φ : Set C(Icc 0 T, X)} (hΦ_bdd : Bornology.IsBounded Φ)
    (hΦ_equi : Equicontinuous ((↑) : Φ → Icc 0 T → X)) (t : Icc 0 T) :
    Metric.hausdorffNoncompactness (integralSlice Φ h0T t) ≤
      ∫ s in (0 : ℝ)..(t : ℝ),
        Metric.hausdorffNoncompactness (evalSlice Φ (projIcc 0 T h0T s)) := by
  simpa only [integralSlice_def, evalSlice_def, IccExtend, Function.comp_apply] using
    Metric.hausdorffNoncompactness_intervalIntegral_image_le h0T t.2 hΦ_bdd hΦ_equi

/-- Ambrosetti supremum formula $\psi(\Phi) = \sup_{s \in [0, T]} \psi(\Phi(s))$ ($0 \le T$). -/
theorem mnc_eq_sSup_evalSlice {T : ℝ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (h0T : 0 ≤ T) {Φ : Set C(Icc 0 T, X)} (hΦ_bdd : Bornology.IsBounded Φ)
    (hΦ_equi : Equicontinuous ((↑) : Φ → Icc 0 T → X)) :
    Metric.hausdorffNoncompactness Φ =
      ⨆ s : Icc 0 T, Metric.hausdorffNoncompactness (evalSlice Φ s) := by
  simpa only [evalSlice_def] using
    Metric.hausdorffNoncompactness_continuousMap_Icc_eq_sSup h0T hΦ_bdd hΦ_equi

/-- Maximum attainment $\psi(\Phi) = \max_{s \in [0, T]} \psi(\Phi(s))$ ($0 \le T$). -/
theorem isGreatest_mnc_evalSlice {T : ℝ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (h0T : 0 ≤ T) {Φ : Set C(Icc 0 T, X)} (hΦ_bdd : Bornology.IsBounded Φ)
    (hΦ_equi : Equicontinuous ((↑) : Φ → Icc 0 T → X)) :
    IsGreatest (range fun s : Icc 0 T ↦ Metric.hausdorffNoncompactness (evalSlice Φ s))
      (Metric.hausdorffNoncompactness Φ) := by
  simpa only [evalSlice_def] using
    Metric.isGreatest_hausdorffNoncompactness_eval_Icc h0T hΦ_bdd hΦ_equi

/-- Sharp factor-$1$ Bochner-integral noncompactness bound on a separable real Banach space. -/
theorem prop2_8_separable_sharp {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] {ω : ℕ → ℝ → X} {m : ℝ → ℝ}
    (hω_meas : ∀ n, AEStronglyMeasurable (ω n) (volume.restrict (Ioc 0 T)))
    (hm_int : IntegrableOn m (Ioc 0 T))
    (hω_bound : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖ω n t‖ ≤ m t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Metric.hausdorffNoncompactness (range fun n ↦ ∫ τ in (0 : ℝ)..t, ω n τ) ≤
      ∫ τ in (0 : ℝ)..t, Metric.hausdorffNoncompactness (range fun n ↦ ω n τ) :=
  let hsub := Ioc_subset_Ioc_right ht.2
  Metric.hausdorffNoncompactness_range_intervalIntegral_le_of_separableSpace ht.1
    (fun n ↦ (hω_meas n).mono_set hsub) (hm_int.mono_set hsub)
    (fun n ↦ ae_restrict_of_ae_restrict_of_subset hsub (hω_bound n))

/-- Bochner-integral noncompactness integrability and factor-$2$ bound on separable $X$. -/
theorem prop2_8_separable {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] {ω : ℕ → ℝ → X} {m : ℝ → ℝ}
    (hω_meas : ∀ n, AEStronglyMeasurable (ω n) (volume.restrict (Ioc 0 T)))
    (hm_int : IntegrableOn m (Ioc 0 T))
    (hω_bound : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖ω n t‖ ≤ m t) :
    IntegrableOn (fun τ ↦ Metric.hausdorffNoncompactness (range fun n ↦ ω n τ)) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, Metric.hausdorffNoncompactness (range fun n ↦ ∫ τ in (0 : ℝ)..t, ω n τ) ≤
        2 * ∫ τ in (0 : ℝ)..t, Metric.hausdorffNoncompactness (range fun n ↦ ω n τ) := by
  refine ⟨Metric.integrableOn_hausdorffNoncompactness_range_of_separableSpace
    hω_meas hm_int hω_bound, fun t ht ↦ ?_⟩
  have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, Metric.hausdorffNoncompactness (range fun n ↦ ω n τ) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ Metric.hausdorffNoncompactness_nonneg _
  linarith [prop2_8_separable_sharp hω_meas hm_int hω_bound ht]

/-- Separable-subspace integrable witness $\varphi_0 \in L^1(0, t)$ on any Banach space $X$. -/
theorem prop2_8_exists_integrable_witness {T : ℝ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {ω : ℕ → ℝ → X} {m : ℝ → ℝ}
    (hω_meas : ∀ n, AEStronglyMeasurable (ω n) (volume.restrict (Ioc 0 T)))
    (hm_int : IntegrableOn m (Ioc 0 T))
    (hω_bound : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖ω n t‖ ≤ m t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ φ₀ : ℝ → ℝ, IntegrableOn φ₀ (Ioc 0 t) ∧
      (∀ᵐ τ ∂(volume.restrict (Ioc 0 t)),
        Metric.hausdorffNoncompactness (range fun n ↦ ω n τ) ≤ φ₀ τ ∧
          φ₀ τ ≤ 2 * Metric.hausdorffNoncompactness (range fun n ↦ ω n τ)) ∧
      Metric.hausdorffNoncompactness (range fun n ↦ ∫ τ in (0 : ℝ)..t, ω n τ) ≤
        ∫ τ in (0 : ℝ)..t, φ₀ τ :=
  let hsub := Ioc_subset_Ioc_right ht.2
  Metric.exists_integrableOn_hausdorffNoncompactness_intervalIntegral_le ht.1
    (fun n ↦ (hω_meas n).mono_set hsub) (hm_int.mono_set hsub)
    (fun n ↦ ae_restrict_of_ae_restrict_of_subset hsub (hω_bound n))

/-- Factor-$2$ Bochner-integral noncompactness majorant inequality on an arbitrary Banach space. -/
theorem prop2_8_majorant {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {ω : ℕ → ℝ → X} {m : ℝ → ℝ}
    (hω_meas : ∀ n, AEStronglyMeasurable (ω n) (volume.restrict (Ioc 0 T)))
    (hm_int : IntegrableOn m (Ioc 0 T))
    (hω_bound : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖ω n t‖ ≤ m t)
    {t : ℝ} (ht : t ∈ Icc 0 T) {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioc 0 t))
    (hg_bound : ∀ᵐ τ ∂(volume.restrict (Ioc 0 t)),
      Metric.hausdorffNoncompactness (range fun n ↦ ω n τ) ≤ g τ) :
    Metric.hausdorffNoncompactness (range fun n ↦ ∫ τ in (0 : ℝ)..t, ω n τ) ≤
      2 * ∫ τ in (0 : ℝ)..t, g τ :=
  let hsub := Ioc_subset_Ioc_right ht.2
  Metric.hausdorffNoncompactness_range_intervalIntegral_le_two_mul ht.1
    (fun n ↦ (hω_meas n).mono_set hsub) (hm_int.mono_set hsub)
    (fun n ↦ ae_restrict_of_ae_restrict_of_subset hsub (hω_bound n)) hg_int hg_bound

/-- Sharp separable sequence extraction $\psi(\Phi) \le 2 \psi(\{w_n\})$. -/
theorem prop2_9_exists_seq_sharp {X : Type*} [PseudoMetricSpace X] {Φ : Set X}
    (hΦ : Bornology.IsBounded Φ) (hne : Φ.Nonempty) :
    ∃ w : ℕ → X, range w ⊆ Φ ∧
      Metric.hausdorffNoncompactness Φ ≤ 2 * Metric.hausdorffNoncompactness (range w) :=
  Metric.exists_seq_hausdorffNoncompactness_le_two_mul hΦ hne

/-- Quantitative $+\varepsilon$ separable sequence extraction for bounded nonempty $\Phi$. -/
theorem prop2_9_exists_seq {X : Type*} [PseudoMetricSpace X] {Φ : Set X}
    (hΦ : Bornology.IsBounded Φ) (hne : Φ.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℕ → X, range w ⊆ Φ ∧
      Metric.hausdorffNoncompactness Φ ≤ 2 * Metric.hausdorffNoncompactness (range w) + ε :=
  Metric.exists_seq_hausdorffNoncompactness_le_two_mul_add hΦ hne hε

end NoncompactnessEstimates

/-! ### Cosine Singular Growth Bound and Bundled Sine and Propagator Operator Families -/

section BundledOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Singular operator-norm growth bound $\|C(t)\| \le M t^{\gamma + \delta(2 - \gamma) - 2}$ for
$t > 0$ with $M > 0$. -/
def HasCosineGrowthBound (γ δ M : ℝ) (C : ℝ → (X →L[ℝ] X)) : Prop :=
  0 < M ∧ ∀ t > 0, ‖C t‖ ≤ M * t ^ (γ + δ * (2 - γ) - 2)

lemma hasCosineGrowthBound_def (γ δ M : ℝ) (C : ℝ → (X →L[ℝ] X)) :
    HasCosineGrowthBound γ δ M C = (0 < M ∧ ∀ t > 0, ‖C t‖ ≤ M * t ^ (γ + δ * (2 - γ) - 2)) := rfl
@[simp, grind =] theorem hasCosineGrowthBound_iff {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)} :
    HasCosineGrowthBound γ δ M C ↔ 0 < M ∧ ∀ t > 0, ‖C t‖ ≤ M * t ^ (γ + δ * (2 - γ) - 2) :=
  Iff.rfl
theorem HasCosineGrowthBound.pos {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (h : HasCosineGrowthBound γ δ M C) : 0 < M := h.1
theorem HasCosineGrowthBound.norm_le {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (h : HasCosineGrowthBound γ δ M C) {t : ℝ} (ht : 0 < t) :
    ‖C t‖ ≤ M * t ^ (γ + δ * (2 - γ) - 2) := h.2 t ht
theorem HasCosineGrowthBound.norm_apply_le {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (h : HasCosineGrowthBound γ δ M C) {t : ℝ} (ht : 0 < t) (x : X) :
    ‖C t x‖ ≤ M * t ^ (γ + δ * (2 - γ) - 2) * ‖x‖ :=
  (C t).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (h.norm_le ht) (norm_nonneg x))

/-- Weighted norm bound $\|t^{(1 - \delta)(2 - \gamma)} C(t) x\| \le M \|x\|$ for $t > 0$. -/
theorem HasCosineGrowthBound.norm_rpow_smul_le {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (h : HasCosineGrowthBound γ δ M C) {t : ℝ} (ht : 0 < t) (x : X) :
    ‖t ^ ((1 - δ) * (2 - γ)) • C t x‖ ≤ M * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  calc t ^ ((1 - δ) * (2 - γ)) * ‖C t x‖
      ≤ t ^ ((1 - δ) * (2 - γ)) * (M * t ^ (γ + δ * (2 - γ) - 2) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (h.norm_apply_le ht x) (Real.rpow_nonneg ht.le _)
    _ = M * (t ^ ((1 - δ) * (2 - γ)) * t ^ (γ + δ * (2 - γ) - 2)) * ‖x‖ := by ring
    _ = M * ‖x‖ := by
        rw [← Real.rpow_add ht, show (1 - δ) * (2 - γ) + (γ + δ * (2 - γ) - 2) = 0 by ring,
          Real.rpow_zero, mul_one]

/-- Bundled continuous linear sine operator family $S_{\gamma, \delta}(t) \in \mathcal{L}(X)$. -/
noncomputable def associatedSineCLM (C : ℝ → (X →L[ℝ] X)) (t : ℝ) : X →L[ℝ] X := by
  classical
  exact if h : 0 < t ∧ (∀ x : X, IntegrableOn (fun s ↦ C s x) (Ioc 0 t)) ∧
      ∃ K : ℝ, ∀ x : X, ‖associatedSineFamilyVal C t x‖ ≤ K * ‖x‖ then
    LinearMap.mkContinuousOfExistsBound
      { toFun := associatedSineFamilyVal C t
        map_add' := fun x y ↦ by
          simp only [associatedSineFamilyVal_def, map_add]; exact integral_add (h.2.1 x) (h.2.1 y)
        map_smul' := fun c x ↦ by
          simp only [associatedSineFamilyVal_def, map_smul, RingHom.id_apply]
          exact integral_smul c _ } h.2.2
  else 0

/-- Bundled continuous linear propagator family $P_{\gamma, \delta}(t) \in \mathcal{L}(X)$. -/
noncomputable def propagatorPCLM (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) (t : ℝ) : X →L[ℝ] X := by
  classical
  exact if h : 0 < t ∧
      (∀ x : X, RiemannLiouvilleIntegrable (1 - δ * (2 - γ)) 0 (fun s ↦ C s x) t) ∧
      ∃ K : ℝ, ∀ x : X, ‖propagatorPVal γ δ C t x‖ ≤ K * ‖x‖ then
    LinearMap.mkContinuousOfExistsBound
      { toFun := propagatorPVal γ δ C t
        map_add' := fun x y ↦ opRLIntegralVal_map_add (h.2.1 x) (h.2.1 y)
        map_smul' := fun c x ↦ by
          simpa only [propagatorPVal_def, RingHom.id_apply] using
            opRLIntegralVal_map_smul (1 - δ * (2 - γ)) C t c x } h.2.2
  else 0

@[simp, grind =] theorem associatedSineCLM_of_nonpos (C : ℝ → (X →L[ℝ] X)) {t : ℝ} (ht : t ≤ 0) :
    associatedSineCLM C t = 0 := by simp [associatedSineCLM, not_lt.mpr ht]
@[grind =] theorem associatedSineCLM_zero (C : ℝ → (X →L[ℝ] X)) : associatedSineCLM C 0 = 0 :=
  associatedSineCLM_of_nonpos C le_rfl
@[simp, grind =] theorem propagatorPCLM_of_nonpos (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) {t : ℝ}
    (ht : t ≤ 0) : propagatorPCLM γ δ C t = 0 := by simp [propagatorPCLM, not_lt.mpr ht]
@[grind =] theorem propagatorPCLM_zero (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) :
    propagatorPCLM γ δ C 0 = 0 := propagatorPCLM_of_nonpos γ δ C le_rfl

/-- Locality of `associatedSineCLM` on $(0, t]$. -/
theorem associatedSineCLM_congr_Ioc {C₁ C₂ : ℝ → (X →L[ℝ] X)} {t : ℝ}
    (h : EqOn C₁ C₂ (Ioc 0 t)) : associatedSineCLM C₁ t = associatedSineCLM C₂ t := by
  have hval : ∀ y : X, associatedSineFamilyVal C₁ t y = associatedSineFamilyVal C₂ t y :=
    fun y ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [h hs]
  have hint : (∀ y : X, IntegrableOn (fun s ↦ C₁ s y) (Ioc 0 t)) ↔
      (∀ y : X, IntegrableOn (fun s ↦ C₂ s y) (Ioc 0 t)) :=
    forall_congr' fun y ↦ integrableOn_congr_fun (fun s hs ↦ by rw [h hs]) measurableSet_Ioc
  have hiff := and_congr_right' (a := 0 < t)
    (and_congr hint (exists_congr fun K : ℝ ↦ forall_congr' fun y ↦
      show (‖associatedSineFamilyVal C₁ t y‖ ≤ K * ‖y‖) ↔ _ by rw [hval y]))
  by_cases hc : 0 < t ∧ (∀ y : X, IntegrableOn (fun s ↦ C₁ s y) (Ioc 0 t)) ∧
      ∃ K : ℝ, ∀ y : X, ‖associatedSineFamilyVal C₁ t y‖ ≤ K * ‖y‖
  · ext x; simp only [associatedSineCLM, dite_eq_left_of_eq_true (eq_true hc),
      dite_eq_left_of_eq_true (eq_true (hiff.mp hc)), LinearMap.mkContinuousOfExistsBound_apply]
    exact hval x
  · simp only [associatedSineCLM, dite_eq_right_of_eq_false (eq_false hc),
      dite_eq_right_of_eq_false (eq_false (hc ∘ hiff.mpr))]

/-- Locality of `propagatorPCLM` on $(0, t)$. -/
theorem propagatorPCLM_congr_Ioo {γ δ : ℝ} {C₁ C₂ : ℝ → (X →L[ℝ] X)} {t : ℝ}
    (h : EqOn C₁ C₂ (Ioo 0 t)) : propagatorPCLM γ δ C₁ t = propagatorPCLM γ δ C₂ t := by
  have hval : ∀ y : X, propagatorPVal γ δ C₁ t y = propagatorPVal γ δ C₂ t y := fun y ↦ by
    simp only [propagatorPVal_def, opRLIntegralVal_def]
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by rw [h hs]
  have hint : (∀ y : X, RiemannLiouvilleIntegrable (1 - δ * (2 - γ)) 0 (fun s ↦ C₁ s y) t) ↔
      (∀ y : X, RiemannLiouvilleIntegrable (1 - δ * (2 - γ)) 0 (fun s ↦ C₂ s y) t) :=
    forall_congr' fun y ↦ by
      simp only [riemannLiouvilleIntegrable_iff]
      exact integrableOn_congr_fun (fun s hs ↦ by rw [h hs]) measurableSet_Ioo
  have hiff := and_congr_right' (a := 0 < t)
    (and_congr hint (exists_congr fun K : ℝ ↦ forall_congr' fun y ↦
      show (‖propagatorPVal γ δ C₁ t y‖ ≤ K * ‖y‖) ↔ _ by rw [hval y]))
  by_cases hc : 0 < t ∧
      (∀ y : X, RiemannLiouvilleIntegrable (1 - δ * (2 - γ)) 0 (fun s ↦ C₁ s y) t) ∧
      ∃ K : ℝ, ∀ y : X, ‖propagatorPVal γ δ C₁ t y‖ ≤ K * ‖y‖
  · ext x; simp only [propagatorPCLM, dite_eq_left_of_eq_true (eq_true hc),
      dite_eq_left_of_eq_true (eq_true (hiff.mp hc)), LinearMap.mkContinuousOfExistsBound_apply]
    exact hval x
  · simp only [propagatorPCLM, dite_eq_right_of_eq_false (eq_false hc),
      dite_eq_right_of_eq_false (eq_false (hc ∘ hiff.mpr))]

private lemma sinExp_pos {γ δ : ℝ} (h1 : 1 < γ) (h2 : γ < 2) (h0 : 0 ≤ δ) :
    0 < γ + δ * (2 - γ) - 1 := by simpa only [hilferSinExp_def] using hilferSinExp_pos h1 h2 h0

/-- Bochner integrability of $s \mapsto C(s) x$ on $(0, t]$ under `HasCosineGrowthBound`. -/
theorem integrableOn_cosine_of_growth {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hcont : ∀ x : X, ContinuousOn (fun s ↦ C s x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    IntegrableOn (fun s ↦ C s x) (Ioc 0 t) := by
  rcases ht.eq_or_lt with rfl | ht_pos; · simp
  have hcos : -1 < γ + δ * (2 - γ) - 2 := by linarith [sinExp_pos hγ₁ hγ₂ hδ₀]
  refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hcos)).const_mul (M * ‖x‖)).mono'
    (((hcont x).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (hH1.norm_apply_le hs.1 x).trans_eq (by ring)

private lemma norm_associatedSineFamilyVal_le_of_growth {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hH1 : HasCosineGrowthBound γ δ M C)
    {t : ℝ} (ht : 0 < t) (x : X) : ‖associatedSineFamilyVal C t x‖ ≤
      (M / (γ + δ * (2 - γ) - 1) * t ^ (γ + δ * (2 - γ) - 1)) * ‖x‖ := by
  have hsin := sinExp_pos hγ₁ hγ₂ hδ₀; have hcos : -1 < γ + δ * (2 - γ) - 2 := by linarith
  rw [associatedSineFamilyVal_def]
  refine (norm_integral_le_of_norm_le (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hcos)).const_mul (M * ‖x‖)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hH1.norm_apply_le hs.1 x).trans_eq (by ring)
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl hcos),
      show γ + δ * (2 - γ) - 2 + 1 = γ + δ * (2 - γ) - 1 by ring, Real.zero_rpow hsin.ne', sub_zero]
    ring

/-- Evaluation of `associatedSineCLM` at $t > 0$ under `HasCosineGrowthBound`. -/
theorem associatedSineCLM_apply_of_growth {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hcont : ∀ x : X, ContinuousOn (fun s ↦ C s x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) {t : ℝ} (ht : 0 < t) (x : X) :
    associatedSineCLM C t x = associatedSineFamilyVal C t x := by
  have hc : 0 < t ∧ (∀ y : X, IntegrableOn (fun s ↦ C s y) (Ioc 0 t)) ∧
      ∃ K : ℝ, ∀ y : X, ‖associatedSineFamilyVal C t y‖ ≤ K * ‖y‖ :=
    ⟨ht, integrableOn_cosine_of_growth hγ₁ hγ₂ hδ₀ hcont hH1 ht.le,
      _, norm_associatedSineFamilyVal_le_of_growth hγ₁ hγ₂ hδ₀ hH1 ht⟩
  simp only [associatedSineCLM, dite_eq_left_of_eq_true (eq_true hc),
    LinearMap.mkContinuousOfExistsBound_apply]; rfl

/-- Evaluation of `associatedSineCLM` across $t \ge 0$ under `HasCosineGrowthBound`. -/
theorem associatedSineCLM_apply_nonneg_of_growth {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hcont : ∀ x : X, ContinuousOn (fun s ↦ C s x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    associatedSineCLM C t x = associatedSineFamilyVal C t x :=
  ht.eq_or_lt.elim (fun h ↦ by subst h; simp) fun h ↦
    associatedSineCLM_apply_of_growth hγ₁ hγ₂ hδ₀ hcont hH1 h x

private lemma norm_rl_cosine_integrand_le {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1) (hH1 : HasCosineGrowthBound γ δ M C)
    {t s : ℝ} (hs : s ∈ Ioo 0 t) (x : X) :
    ‖((t - s) ^ ((1 - δ * (2 - γ)) - 1) / Real.Gamma (1 - δ * (2 - γ))) • C s x‖ ≤
      (M * ‖x‖ / Real.Gamma (1 - δ * (2 - γ))) *
        ((s - 0) ^ ((γ + δ * (2 - γ) - 1) - 1) * (t - s) ^ ((1 - δ * (2 - γ)) - 1)) := by
  have hG := Real.Gamma_pos_of_pos (one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁)
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hts.le _) hG.le)]
  refine (mul_le_mul_of_nonneg_left (hH1.norm_apply_le hs.1 x)
    (div_nonneg (Real.rpow_nonneg hts.le _) hG.le)).trans_eq ?_
  rw [sub_zero, show γ + δ * (2 - γ) - 1 - 1 = γ + δ * (2 - γ) - 2 by ring]; ring

/-- Riemann–Liouville integrability of $s \mapsto C(s) x$ under `HasCosineGrowthBound`. -/
theorem riemannLiouvilleIntegrable_cosine_of_growth {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcont : ∀ x : X, ContinuousOn (fun s ↦ C s x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) (t : ℝ) (x : X) :
    RiemannLiouvilleIntegrable (1 - δ * (2 - γ)) 0 (fun s ↦ C s x) t := by
  rcases le_or_gt t 0 with ht | ht; · exact riemannLiouvilleIntegrable_of_le ht _
  let α := 1 - δ * (2 - γ); have hα : 0 < α := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
  rw [riemannLiouvilleIntegrable_iff]
  refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
    (intervalIntegrable_sub_rpow_mul_sub_rpow (sinExp_pos hγ₁ hγ₂ hδ₀) hα ht.le)).const_mul
      (M * ‖x‖ / Real.Gamma α)).mono'
    (((((continuousOn_const (s := Ioo 0 t)).sub continuousOn_id).rpow_const
      fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _).smul
      ((hcont x).mono Ioo_subset_Ioi_self) |>.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact norm_rl_cosine_integrand_le hγ₁ hγ₂ hδ₁ hH1 hs x

private lemma norm_propagatorPVal_le_of_growth {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hH1 : HasCosineGrowthBound γ δ M C)
    {t : ℝ} (ht : 0 < t) (x : X) : ‖propagatorPVal γ δ C t x‖ ≤
      (M * Real.Gamma (γ + δ * (2 - γ) - 1) / Real.Gamma γ * t ^ (γ - 1)) * ‖x‖ := by
  let α := 1 - δ * (2 - γ); have hα : 0 < α := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
  have hsin := sinExp_pos hγ₁ hγ₂ hδ₀
  rw [propagatorPVal_def, opRLIntegralVal_def, riemannLiouvilleIntegral_def]
  refine (norm_integral_le_of_norm_le (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
    (intervalIntegrable_sub_rpow_mul_sub_rpow hsin hα ht.le)).const_mul
      (M * ‖x‖ / Real.Gamma α)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact norm_rl_cosine_integrand_le hγ₁ hγ₂ hδ₁ hH1 hs x
  · have hpull : (∫ s in Ioo 0 t, (M * ‖x‖ / Real.Gamma α) *
        ((s - 0) ^ ((γ + δ * (2 - γ) - 1) - 1) * (t - s) ^ (α - 1))) =
        (M * ‖x‖) * riemannLiouvilleIntegral α 0 (fun s ↦ (s - 0) ^ (γ + δ * (2 - γ) - 2)) t := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        rw [smul_eq_mul, show γ + δ * (2 - γ) - 1 - 1 = γ + δ * (2 - γ) - 2 by ring]; ring
    rw [hpull, riemannLiouvilleIntegral_sub_rpow hα (by linarith) ht]; dsimp only [α]
    rw [sub_zero, show γ + δ * (2 - γ) - 2 + 1 = γ + δ * (2 - γ) - 1 by ring,
      show 1 - δ * (2 - γ) + (γ + δ * (2 - γ) - 2) + 1 = γ by ring,
      show 1 - δ * (2 - γ) + (γ + δ * (2 - γ) - 2) = γ - 1 by ring]; ring

/-- Evaluation of `propagatorPCLM` at $t > 0$ under `HasCosineGrowthBound`. -/
theorem propagatorPCLM_apply_of_growth {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcont : ∀ x : X, ContinuousOn (fun s ↦ C s x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) {t : ℝ} (ht : 0 < t) (x : X) :
    propagatorPCLM γ δ C t x = propagatorPVal γ δ C t x := by
  have hc : 0 < t ∧ (∀ y : X, RiemannLiouvilleIntegrable (1 - δ * (2 - γ)) 0 (fun s ↦ C s y) t) ∧
      ∃ K : ℝ, ∀ y : X, ‖propagatorPVal γ δ C t y‖ ≤ K * ‖y‖ :=
    ⟨ht, riemannLiouvilleIntegrable_cosine_of_growth hγ₁ hγ₂ hδ₀ hδ₁ hcont hH1 t,
      _, norm_propagatorPVal_le_of_growth hγ₁ hγ₂ hδ₀ hδ₁ hH1 ht⟩
  simp only [propagatorPCLM, dite_eq_left_of_eq_true (eq_true hc),
    LinearMap.mkContinuousOfExistsBound_apply]; rfl

end BundledOperators

/-! ### Local Banach–Steinhaus Growth and Evaluation for Fractional Cosine Families -/

section CosineFamilyEvaluation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def truncCosine (γ δ T : ℝ) (C : ℝ → (X →L[ℝ] X)) (s : ℝ) : X →L[ℝ] X :=
  if s ≤ T then C s else (s / T) ^ (γ + δ * (2 - γ) - 2) • C T
private lemma truncCosine_of_le {γ δ T : ℝ} (C : ℝ → (X →L[ℝ] X)) {s : ℝ} (hs : s ≤ T) :
    truncCosine γ δ T C s = C s := by simp [truncCosine, hs]

private lemma continuousOn_truncCosine {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)} (hT : 0 < T)
    (hcont : ∀ x : X, ContinuousOn (fun s ↦ C s x) (Ioi 0)) (x : X) :
    ContinuousOn (fun s ↦ truncCosine γ δ T C s x) (Ioi 0) := by
  intro s₀ hs₀; rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hs₀)]
  have hbranch₂ : ∀ ⦃u : ℝ⦄, 0 < u →
      ContinuousAt (fun s : ℝ ↦ (s / T) ^ (γ + δ * (2 - γ) - 2) • C T x) u := fun u hu ↦
    (((continuousAt_id.div_const T).rpow_const (Or.inl (div_pos hu hT).ne')).smul
      continuousAt_const)
  rcases lt_trichotomy s₀ T with hlt | rfl | hgt
  · refine ((hcont x).continuousAt (Ioi_mem_nhds hs₀)).congr ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs; simp [truncCosine, (mem_Iio.mp hs).le]
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨(((hcont x).continuousAt (Ioi_mem_nhds hs₀)).continuousWithinAt).congr
      (fun s hs ↦ by simp [truncCosine, mem_Iic.mp hs]) (by simp [truncCosine]), ?_⟩
    have hgT : truncCosine γ δ s₀ C s₀ x = (s₀ / s₀) ^ (γ + δ * (2 - γ) - 2) • C s₀ x := by
      simp [truncCosine, div_self hs₀.ne', Real.one_rpow]
    refine ((hbranch₂ hs₀).continuousWithinAt).congr (fun s hs ↦ ?_) hgT
    rcases (mem_Ici.mp hs).eq_or_lt with rfl | hgt; · exact hgT
    simp [truncCosine, not_le.mpr hgt]
  · refine (hbranch₂ hs₀).congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [truncCosine, not_le.mpr (mem_Ioi.mp hs)]

/-- Uniform boundedness on $(0, T]$ ($T > 0$) for any fractional cosine family. -/
theorem IsFractionalCosineFamily.exists_norm_le_on_Ioc [CompleteSpace X] {γ δ : ℝ}
    {C : ℝ → (X →L[ℝ] X)} (hC : IsFractionalCosineFamily γ δ C) {T : ℝ} (hT : 0 < T) :
    ∃ M > 0, ∀ t ∈ Ioc 0 T, ‖C t‖ ≤ M * t ^ (γ + δ * (2 - γ) - 2) := by
  let q := 2 - γ - δ * (2 - γ); let g : Ioc 0 T → (X →L[ℝ] X) := fun s ↦ (s.1 ^ q) • C s.1
  have hpt : ∀ x : X, ∃ Kx : ℝ, ∀ s : Ioc 0 T, ‖g s x‖ ≤ Kx := fun x ↦ by
    let L : X := (Real.Gamma (γ + δ * (2 - γ) - 1))⁻¹ • x
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp
      (Metric.tendsto_nhds.mp (hC.initLimit x) 1 zero_lt_one)
    let r₀ := min (r / 2) T; have hr₀_pos : 0 < r₀ := lt_min (half_pos hr_pos) hT
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((((continuousOn_id (s := Icc r₀ T)).rpow_const
        fun s hs ↦ Or.inl (hr₀_pos.trans_le hs.1).ne').smul
        ((hC.strongCont x).mono fun _ hs ↦ hr₀_pos.trans_le hs.1)))
    refine ⟨max (‖L‖ + 1) B, fun ⟨s, hs⟩ ↦ ?_⟩
    by_cases hsr : s < r₀
    · have hdist : dist s 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        linarith [min_le_left (r / 2) T, half_lt_self hr_pos]
      have hlt1 : ‖s ^ q • C s x - L‖ < 1 := by
        simpa [dist_eq_norm] using hr ⟨Metric.mem_ball.mpr hdist, hs.1⟩
      exact (by linarith [norm_sub_norm_le (s ^ q • C s x) L] : ‖s ^ q • C s x‖ ≤ ‖L‖ + 1).trans
        (le_max_left _ _)
    · exact (hB s ⟨not_lt.mp hsr, hs.2⟩).trans (le_max_right _ _)
  obtain ⟨K', hK'⟩ := banach_steinhaus (g := g) hpt
  refine ⟨max K' 1, lt_of_lt_of_le zero_lt_one (le_max_right K' 1), fun t ht ↦ ?_⟩
  have hid : C t = t ^ (γ + δ * (2 - γ) - 2) • g ⟨t, ht⟩ := by
    dsimp only [g, q]; rw [smul_smul, ← Real.rpow_add ht.1,
      show (γ + δ * (2 - γ) - 2) + (2 - γ - δ * (2 - γ)) = 0 by ring, Real.rpow_zero, one_smul]
  rw [hid, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hK' ⟨t, ht⟩).trans (le_max_left K' 1))
    (Real.rpow_nonneg ht.1.le _)

private lemma exists_truncCosine_growth [CompleteSpace X] {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hC : IsFractionalCosineFamily γ δ C) {T : ℝ} (hT : 0 < T) :
    ∃ M : ℝ, HasCosineGrowthBound γ δ M (truncCosine γ δ T C) := by
  obtain ⟨M, hM_pos, hM⟩ := hC.exists_norm_le_on_Ioc hT; refine ⟨M, hM_pos, fun s hs ↦ ?_⟩
  by_cases hsT : s ≤ T; · rw [truncCosine_of_le C hsT]; exact hM s ⟨hs, hsT⟩
  have hdiv : 0 ≤ s / T := (div_pos hs hT).le
  simp only [truncCosine, hsT, ↓reduceIte, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hdiv _)]
  refine (mul_le_mul_of_nonneg_left (hM T ⟨hT, le_rfl⟩) (Real.rpow_nonneg hdiv _)).trans_eq ?_
  rw [← mul_assoc, mul_comm _ M, mul_assoc, ← Real.mul_rpow hdiv hT.le, div_mul_cancel₀ s hT.ne']

/-- Evaluation of `associatedSineCLM` at $t > 0$ for any fractional cosine family $C$. -/
theorem associatedSineCLM_apply_of_isFractionalCosineFamily [CompleteSpace X] {γ δ : ℝ}
    {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hC : IsFractionalCosineFamily γ δ C) {t : ℝ} (ht : 0 < t) (x : X) :
    associatedSineCLM C t x = associatedSineFamilyVal C t x := by
  obtain ⟨M, hM⟩ := exists_truncCosine_growth hC ht
  rw [associatedSineCLM_congr_Ioc fun _ hs ↦ (truncCosine_of_le C hs.2).symm,
    associatedSineCLM_apply_of_growth hγ₁ hγ₂ hδ₀
      (continuousOn_truncCosine ht hC.strongCont) hM ht x]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [truncCosine_of_le C hs.2]

/-- Evaluation of `propagatorPCLM` at $t > 0$ for any fractional cosine family $C$. -/
theorem propagatorPCLM_apply_of_isFractionalCosineFamily [CompleteSpace X] {γ δ : ℝ}
    {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) {t : ℝ} (ht : 0 < t) (x : X) :
    propagatorPCLM γ δ C t x = propagatorPVal γ δ C t x := by
  obtain ⟨M, hM⟩ := exists_truncCosine_growth hC ht
  rw [propagatorPCLM_congr_Ioo fun _ hs ↦ (truncCosine_of_le C hs.2.le).symm,
    propagatorPCLM_apply_of_growth hγ₁ hγ₂ hδ₀ hδ₁
      (continuousOn_truncCosine ht hC.strongCont) hM ht x]
  simp only [propagatorPVal_def, opRLIntegralVal_def]
  exact riemannLiouvilleIntegral_congr fun s hs ↦ by rw [truncCosine_of_le C hs.2.le]

end CosineFamilyEvaluation

/-! ### Operator Norm Estimates for $S_{\gamma, \delta}(t)$ and $P_{\gamma, \delta}(t)$ -/

section NormBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Operator-norm bound $\|S_{\gamma, \delta}(t)\| \le
\frac{M}{\gamma + \delta(2 - \gamma) - 1} t^{\gamma + \delta(2 - \gamma) - 1}$ for $t > 0$. -/
theorem norm_associatedSineCLM_le {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hcont : ∀ x : X, ContinuousOn (fun t ↦ C t x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) {t : ℝ} (ht : 0 < t) :
    ‖associatedSineCLM C t‖ ≤ M / (γ + δ * (2 - γ) - 1) * t ^ (γ + δ * (2 - γ) - 1) := by
  have hsin := sinExp_pos hγ₁ hγ₂ hδ₀; have hM := hH1.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [associatedSineCLM_apply_of_growth hγ₁ hγ₂ hδ₀ hcont hH1 ht x]
  exact norm_associatedSineFamilyVal_le_of_growth hγ₁ hγ₂ hδ₀ hH1 ht x

/-- Pointwise norm bound for $S_{\gamma, \delta}(t) x$ across $t \ge 0$. -/
theorem norm_associatedSineCLM_apply_le {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hcont : ∀ x : X, ContinuousOn (fun t ↦ C t x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖associatedSineCLM C t x‖ ≤ M / (γ + δ * (2 - γ) - 1) * t ^ (γ + δ * (2 - γ) - 1) * ‖x‖ := by
  rcases ht.eq_or_lt with rfl | ht_pos; · simp [Real.zero_rpow (sinExp_pos hγ₁ hγ₂ hδ₀).ne']
  exact (associatedSineCLM C t).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right (norm_associatedSineCLM_le hγ₁ hγ₂ hδ₀ hcont hH1 ht_pos)
      (norm_nonneg x))

/-- Operator-norm bound $\|P_{\gamma, \delta}(t)\| \le
\frac{M \Gamma(\gamma + \delta(2 - \gamma) - 1)}{\Gamma(\gamma)} t^{\gamma - 1}$ for $t > 0$. -/
theorem norm_propagatorPCLM_le {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcont : ∀ x : X, ContinuousOn (fun t ↦ C t x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) {t : ℝ} (ht : 0 < t) :
    ‖propagatorPCLM γ δ C t‖ ≤
      M * Real.Gamma (γ + δ * (2 - γ) - 1) / Real.Gamma γ * t ^ (γ - 1) := by
  have hG₁ := Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hG₂ := Real.Gamma_pos_of_pos (zero_lt_one.trans hγ₁); have hM := hH1.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [propagatorPCLM_apply_of_growth hγ₁ hγ₂ hδ₀ hδ₁ hcont hH1 ht x]
  exact norm_propagatorPVal_le_of_growth hγ₁ hγ₂ hδ₀ hδ₁ hH1 ht x

/-- Pointwise norm bound for $P_{\gamma, \delta}(t) x$ at $t > 0$. -/
theorem norm_propagatorPCLM_apply_le {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcont : ∀ x : X, ContinuousOn (fun t ↦ C t x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) {t : ℝ} (ht : 0 < t) (x : X) :
    ‖propagatorPCLM γ δ C t x‖ ≤
      M * Real.Gamma (γ + δ * (2 - γ) - 1) / Real.Gamma γ * t ^ (γ - 1) * ‖x‖ :=
  (propagatorPCLM γ δ C t).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right
    (norm_propagatorPCLM_le hγ₁ hγ₂ hδ₀ hδ₁ hcont hH1 ht) (norm_nonneg x))

/-- Joint non-vacuity and sharpness witness on the scalar Riemann–Liouville kernel family. -/
theorem hasCosineGrowthBound_rlKernel_id {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) :
    (∀ x : X, ContinuousOn
      (fun t ↦ (rlKernel (γ + δ * (2 - γ) - 1) t • ContinuousLinearMap.id ℝ X) x) (Ioi 0)) ∧
      HasCosineGrowthBound γ δ (Real.Gamma (γ + δ * (2 - γ) - 1))⁻¹
        (fun t ↦ rlKernel (γ + δ * (2 - γ) - 1) t • ContinuousLinearMap.id ℝ X) := by
  have hG := Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀
  refine ⟨fun _ ↦ ?_, inv_pos.mpr hG, fun t ht ↦ ?_⟩
  · simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, rlKernel_def]
    exact (((continuousOn_id (s := Ioi 0)).rpow_const
      fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').div_const _).smul continuousOn_const
  · have hpos := rlKernel_pos (sinExp_pos hγ₁ hγ₂ hδ₀) ht
    rw [norm_smul, Real.norm_of_nonneg hpos.le, rlKernel_def,
      show γ + δ * (2 - γ) - 1 - 1 = γ + δ * (2 - γ) - 2 by ring, div_eq_inv_mul]
    exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr hG.le) (Real.rpow_nonneg ht.le _))
      ContinuousLinearMap.norm_id_le

end NormBounds

/-! ### Strong Continuity of $S_{\gamma, \delta}(t)$ and $P_{\gamma, \delta}(t)$ -/

section StrongContinuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Quantitative Hölder-type difference bound for $S_{\gamma, \delta}$ across $t_1, t_2 \ge 0$. -/
theorem norm_associatedSineCLM_sub_le {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hcont : ∀ x : X, ContinuousOn (fun t ↦ C t x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (x : X) :
    ‖associatedSineCLM C t₂ x - associatedSineCLM C t₁ x‖ ≤
      M * ‖x‖ / (γ + δ * (2 - γ) - 1) *
        |t₂ ^ (γ + δ * (2 - γ) - 1) - t₁ ^ (γ + δ * (2 - γ) - 1)| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [norm_sub_rev, abs_sub_comm]; exact this ht₂ ht₁ (le_of_not_ge hle)
  have hsin := sinExp_pos hγ₁ hγ₂ hδ₀; have hcos : -1 < γ + δ * (2 - γ) - 2 := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht₁ hle hsin.le))]
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · rw [associatedSineCLM_zero, FunLike.coe_zero, Pi.zero_apply, sub_zero,
      Real.zero_rpow hsin.ne', sub_zero]
    exact (norm_associatedSineCLM_apply_le hγ₁ hγ₂ hδ₀ hcont hH1 ht₂ x).trans_eq (by ring)
  · have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le hle
    have hint₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁_pos.le).mpr
      (integrableOn_cosine_of_growth hγ₁ hγ₂ hδ₀ hcont hH1 ht₁_pos.le x)
    have hint₁₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      ((integrableOn_cosine_of_growth hγ₁ hγ₂ hδ₀ hcont hH1 ht₂_pos.le x).mono_set
        (Ioc_subset_Ioc_left ht₁_pos.le))
    rw [associatedSineCLM_apply_of_growth hγ₁ hγ₂ hδ₀ hcont hH1 ht₁_pos x,
      associatedSineCLM_apply_of_growth hγ₁ hγ₂ hδ₀ hcont hH1 ht₂_pos x,
      associatedSineFamilyVal_eq_intervalIntegral ht₁_pos.le,
      associatedSineFamilyVal_eq_intervalIntegral ht₂_pos.le,
      ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₁₂, add_sub_cancel_left,
      intervalIntegral.integral_of_le hle]
    refine (norm_integral_le_of_norm_le (((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      (intervalIntegral.intervalIntegrable_rpow' hcos)).const_mul (M * ‖x‖)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hH1.norm_apply_le (ht₁_pos.trans hs.1) x).trans_eq (by ring)
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hle, integral_rpow (Or.inl hcos),
        show γ + δ * (2 - γ) - 2 + 1 = γ + δ * (2 - γ) - 1 by ring]; ring

/-- Strong continuity of $S_{\gamma, \delta}(t)$ on $[0, \infty)$ under `HasCosineGrowthBound`. -/
theorem continuousOn_Ici_associatedSineCLM {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hcont : ∀ x : X, ContinuousOn (fun t ↦ C t x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) (x : X) :
    ContinuousOn (fun t ↦ associatedSineCLM C t x) (Ici 0) := by
  let q := γ + δ * (2 - γ) - 1; have hq : 0 < q := sinExp_pos hγ₁ hγ₂ hδ₀
  have hpow : ContinuousOn (fun t : ℝ ↦ t ^ q) (Ici 0) :=
    (continuousOn_id (s := Ici 0)).rpow_const fun _ _ ↦ Or.inr hq.le
  intro t₀ ht₀; rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t ↦ M * ‖x‖ / q * |t ^ q - t₀ ^ q|)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact norm_associatedSineCLM_sub_le hγ₁ hγ₂ hδ₀ hcont hH1 (mem_Ici.mp ht₀) (mem_Ici.mp ht) x
  · simpa [Real.norm_eq_abs] using (((hpow t₀ ht₀).sub
      (continuousWithinAt_const (b := t₀ ^ q))).norm.const_mul (M * ‖x‖ / q)).tendsto

/-- Strong continuity of $S_{\gamma, \delta}(t)$ on $(0, \infty)$ under `HasCosineGrowthBound`. -/
theorem continuousOn_associatedSineCLM {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hcont : ∀ x : X, ContinuousOn (fun t ↦ C t x) (Ioi 0))
    (hH1 : HasCosineGrowthBound γ δ M C) :
    ∀ x : X, ContinuousOn (fun t ↦ associatedSineCLM C t x) (Ioi 0) :=
  fun x ↦ (continuousOn_Ici_associatedSineCLM hγ₁ hγ₂ hδ₀ hcont hH1 x).mono Ioi_subset_Ici_self

/-- Strong continuity of $P_{\gamma, \delta}(t)$ on $(0, \infty)$ under `HasCosineGrowthBound`. -/
theorem continuousOn_propagatorPCLM {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcont : ∀ x : X, ContinuousOn (fun t ↦ C t x) (Ioi 0)) (hH1 : HasCosineGrowthBound γ δ M C) :
    ∀ x : X, ContinuousOn (fun t ↦ propagatorPCLM γ δ C t x) (Ioi 0) := by
  intro x t₀ ht₀; rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds ht₀)]
  let α := 1 - δ * (2 - γ); let p := γ + δ * (2 - γ) - 2
  have hα : 0 < α := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁; have hsin := sinExp_pos hγ₁ hγ₂ hδ₀
  have hp_le : p ≤ 0 := by simpa [p, hilferCosExp_def] using hilferCosExp_nonpos hγ₂ hδ₁
  let μ := volume.restrict (Ioo (0 : ℝ) 1); let C₀ := M * ‖x‖ * (t₀ / 2) ^ p
  let F : ℝ → ℝ → X := fun t u ↦ (1 - u) ^ (α - 1) • C (t * u) x
  let b : ℝ → ℝ := fun u ↦ C₀ * ((u - 0) ^ ((γ + δ * (2 - γ) - 1) - 1) * (1 - u) ^ (α - 1))
  have hdom : Integrable b μ := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegrable_sub_rpow_mul_sub_rpow hsin hα zero_le_one)).const_mul C₀
  have hF_cont : ContinuousAt (fun t ↦ ∫ u, F t u ∂μ) t₀ := by
    refine continuousAt_of_dominated (bound := b) ?_ ?_ hdom ?_
    · filter_upwards [Ioo_mem_nhds (half_lt_self ht₀) (lt_two_mul_self ht₀)] with t ht
      exact ((((continuousOn_const (s := Ioo 0 1)).sub continuousOn_id).rpow_const
        fun u hu ↦ Or.inl (sub_pos.mpr hu.2).ne').smul
        ((hcont x).comp (continuousOn_const.mul continuousOn_id)
          fun u hu ↦ mul_pos ((half_pos ht₀).trans ht.1) hu.1)).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhds (half_lt_self ht₀) (lt_two_mul_self ht₀)] with t ht
      have ht_pos : 0 < t := (half_pos ht₀).trans ht.1
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _)]
      calc (1 - u) ^ (α - 1) * ‖C (t * u) x‖
          ≤ (1 - u) ^ (α - 1) * (M * (t * u) ^ p * ‖x‖) :=
            mul_le_mul_of_nonneg_left (hH1.norm_apply_le (mul_pos ht_pos hu.1) x)
              (Real.rpow_nonneg hu1.le _)
        _ = M * ‖x‖ * t ^ p * (u ^ p * (1 - u) ^ (α - 1)) := by
            rw [Real.mul_rpow ht_pos.le hu.1.le]; ring
        _ ≤ b u := by
            dsimp only [b]; rw [sub_zero, show γ + δ * (2 - γ) - 1 - 1 = p by dsimp [p]; ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (half_pos ht₀) ht.1.le hp_le)
              (mul_nonneg hH1.pos.le (norm_nonneg x)))
              (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg hu1.le _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact continuousAt_const.smul (ContinuousAt.comp (f := fun t : ℝ ↦ t * u) (x := t₀)
        ((hcont x).continuousAt (Ioi_mem_nhds (mul_pos ht₀ hu.1)))
        (continuousAt_id.mul continuousAt_const))
  have hscale_cont : ContinuousAt (fun t : ℝ ↦ ((Real.Gamma α)⁻¹ * t ^ α) • ∫ u, F t u ∂μ) t₀ :=
    (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht₀.ne'))).smul hF_cont
  refine hscale_cont.congr ?_; filter_upwards [Ioi_mem_nhds ht₀] with t ht; symm
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [propagatorPCLM_apply_of_growth hγ₁ hγ₂ hδ₀ hδ₁ hcont hH1 ht_pos x, propagatorPVal_def,
    opRLIntegralVal_def, riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral _ ht_pos.le]
  have hmul := intervalIntegral.integral_comp_mul_left
    (fun s ↦ (t - s) ^ (α - 1) • C s x) (a := (0 : ℝ)) (b := 1) ht_pos.ne'
  simp only [mul_zero, mul_one] at hmul
  have hscale : ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) • C s x =
      t • ∫ u in Ioo (0 : ℝ) 1, (t - t * u) ^ (α - 1) • C (t * u) x := by
    symm; rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hmul,
      smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  have hfactor : ∫ u in Ioo (0 : ℝ) 1, (t - t * u) ^ (α - 1) • C (t * u) x =
      t ^ (α - 1) • ∫ u, F t u ∂μ := by
    dsimp only [F, μ]; rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [show t - t * u = t * (1 - u) by ring,
      Real.mul_rpow ht_pos.le (sub_pos.mpr hu.2).le, mul_smul]
  rw [hscale, hfactor, smul_smul, smul_smul]; congr 1
  rw [show t ^ α = t ^ (1 : ℝ) * t ^ (α - 1) by rw [← Real.rpow_add ht_pos, add_sub_cancel],
    Real.rpow_one]; ring

/-- Strong continuity of $S_{\gamma, \delta}(t)$ on $[0, \infty)$ for a fractional cosine family. -/
theorem continuousOn_Ici_associatedSineCLM_of_isFractionalCosineFamily [CompleteSpace X]
    {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hC : IsFractionalCosineFamily γ δ C) (x : X) :
    ContinuousOn (fun t ↦ associatedSineCLM C t x) (Ici 0) := by
  intro t₀ ht₀; let T := t₀ + 1; have hT : 0 < T := by linarith [mem_Ici.mp ht₀]
  obtain ⟨M, hM⟩ := exists_truncCosine_growth hC hT
  have hpt : ∀ ⦃t : ℝ⦄, t ≤ T →
      associatedSineCLM C t x = associatedSineCLM (truncCosine γ δ T C) t x := fun t ht ↦ by
    rw [associatedSineCLM_congr_Ioc fun _ hs ↦ (truncCosine_of_le C (hs.2.trans ht)).symm]
  refine (continuousOn_Ici_associatedSineCLM hγ₁ hγ₂ hδ₀
    (continuousOn_truncCosine hT hC.strongCont) hM x t₀ ht₀).congr_of_eventuallyEq
    ?_ (hpt (lt_add_one t₀).le)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀))] with t ht
  exact hpt (mem_Iio.mp ht).le

/-- Strong continuity of $S_{\gamma, \delta}(t)$ on $(0, \infty)$ for a fractional cosine family. -/
theorem continuousOn_associatedSineCLM_of_isFractionalCosineFamily [CompleteSpace X]
    {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hC : IsFractionalCosineFamily γ δ C) :
    ∀ x : X, ContinuousOn (fun t ↦ associatedSineCLM C t x) (Ioi 0) :=
  fun x ↦ (continuousOn_Ici_associatedSineCLM_of_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hC x).mono
    Ioi_subset_Ici_self

/-- Strong continuity of $P_{\gamma, \delta}(t)$ on $(0, \infty)$ for a fractional cosine family. -/
theorem continuousOn_propagatorPCLM_of_isFractionalCosineFamily [CompleteSpace X]
    {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) :
    ∀ x : X, ContinuousOn (fun t ↦ propagatorPCLM γ δ C t x) (Ioi 0) := by
  intro x t₀ ht₀; let T := t₀ + 1; have hT : 0 < T := by linarith [mem_Ioi.mp ht₀]
  obtain ⟨M, hM⟩ := exists_truncCosine_growth hC hT
  have hpt : ∀ ⦃t : ℝ⦄, t ≤ T →
      propagatorPCLM γ δ C t x = propagatorPCLM γ δ (truncCosine γ δ T C) t x := fun t ht ↦ by
    rw [propagatorPCLM_congr_Ioo fun _ hs ↦ (truncCosine_of_le C (hs.2.le.trans ht)).symm]
  refine (continuousOn_propagatorPCLM hγ₁ hγ₂ hδ₀ hδ₁
    (continuousOn_truncCosine hT hC.strongCont) hM x t₀ ht₀).congr_of_eventuallyEq
    ?_ (hpt (lt_add_one t₀).le)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀))] with t ht
  exact hpt (mem_Iio.mp ht).le

end StrongContinuity

end Papers.arxiv_1907_11470
