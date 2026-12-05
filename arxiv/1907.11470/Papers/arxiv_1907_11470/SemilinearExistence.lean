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

public import Papers.arxiv_1907_11470.PropagatorBounds
public import PaperLib.Analysis.Noncompactness.Darbo
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Existence and Uniqueness of Mild Solutions for Semilinear Order-$2$ Hilfer Evolution Equations

Semilinear abstract Hilfer Cauchy problem ($1 < \gamma < 2$, $0 \leq \delta \leq 1$) on real Banach
spaces from `arXiv:1907.11470` (`main.tex`, Section 5, lines 599–825: Hypotheses `(H1)`–`(H7)`,
operator $\mathfrak{S}$, Lemmas 7–8, Theorems 5–6), proved under standard Lean axioms.

## Main declarations

- `IsCaratheodoryNonlinear`, `HasMajorantOnWeightedBall`, `HasRadiusBound`,
  `hasRadiusBound_of_literal_eq_of_le_one`, `HasMncBound`, `HasWeightedLipschitzOnBall`:
  Hypotheses `(H3)`–`(H7)` on the weighted ball $B_r^Y((0, T])$.
- `rescaledMildVal`, `rescaledMildOp`, `isSemilinearMildSolution_fromContinuousIcc_iff_isFixedPt`,
  `equicontinuous_rescaledMildOp_closedBall`, `mapsTo_rescaledMildOp_closedBall`,
  `continuousOn_rescaledMildOp_closedBall`: rescaled mild operator $\mathfrak{S}$ and Lemmas 7–8.
- `exists_semilinearMildSolution_of_mnc`,
  `existsUnique_semilinearMildSolution_of_banach_contraction`,
  `existsUnique_semilinearMildSolution_of_lipschitz`: mild existence under `(H1)`–`(H6)` (Theorem 5)
  and mild existence and uniqueness under `(H7)` (Theorem 6).

## Source correspondence

`main.tex` (`arXiv:1907.11470`, Section 5, lines 599–825): Hypotheses `(H1)`–`(H7)`, Lemma 7
(lines 681–721), Lemma 8 (lines 722–742), Theorem 5 (lines 746–807), and Theorem 6 (lines 813–825).
-/

@[expose] public section
namespace Papers.arxiv_1907_11470
open Bornology Filter MeasureTheory Metric Set
open scoped NNReal Pointwise Topology
section NormedGroupOnly
variable {X : Type*} [NormedAddCommGroup X]
/-- Carathéodory nonlinearity condition on $(0, T] \times X$. -/
def IsCaratheodoryNonlinear (T : ℝ) (η : ℝ → X → X) : Prop := (∀ t ∈ Ioc 0 T, Continuous (η t)) ∧ ∀
  x : X, AEStronglyMeasurable (fun t ↦ η t x) (volume.restrict (Ioc 0 T))
lemma isCaratheodoryNonlinear_def (T : ℝ) (η : ℝ → X → X) : IsCaratheodoryNonlinear T η = ((∀ t ∈
  Ioc 0 T, Continuous (η t)) ∧ ∀ x : X, AEStronglyMeasurable (fun t ↦ η t x) (volume.restrict (Ioc 0
  T))) := rfl
@[simp, grind =] theorem isCaratheodoryNonlinear_iff {T : ℝ} {η : ℝ → X → X} :
  IsCaratheodoryNonlinear T η ↔ (∀ t ∈ Ioc 0 T, Continuous (η t)) ∧ ∀ x : X, AEStronglyMeasurable
  (fun t ↦ η t x) (volume.restrict (Ioc 0 T)) := Iff.rfl
/-- Sharp radius compatibility bound ensuring $\mathfrak{S}$ maps $B_r([0, T])$ into itself. -/
def HasRadiusBound (γ δ T M r : ℝ) (ω₁ ω₂ : X) (m : ℝ → ℝ) : Prop := 0 < r ∧ M * ‖ω₁‖ + M * T / (γ +
  δ * (2 - γ) - 1) * ‖ω₂‖ + M * Real.Gamma (γ + δ * (2 - γ) - 1) * T ^ (1 - δ * (2 - γ)) /
  Real.Gamma γ * (∫ s in Ioc 0 T, m s) ≤ r
lemma hasRadiusBound_def (γ δ T M r : ℝ) (ω₁ ω₂ : X) (m : ℝ → ℝ) : HasRadiusBound γ δ T M r ω₁ ω₂ m
  = (0 < r ∧ M * ‖ω₁‖ + M * T / (γ + δ * (2 - γ) - 1) * ‖ω₂‖ + M * Real.Gamma (γ + δ * (2 - γ) - 1)
  * T ^ (1 - δ * (2 - γ)) / Real.Gamma γ * (∫ s in Ioc 0 T, m s) ≤ r) := rfl
@[simp, grind =] theorem hasRadiusBound_iff {γ δ T M r : ℝ} {ω₁ ω₂ : X} {m : ℝ → ℝ} : HasRadiusBound
  γ δ T M r ω₁ ω₂ m ↔ 0 < r ∧ M * ‖ω₁‖ + M * T / (γ + δ * (2 - γ) - 1) * ‖ω₂‖ + M * Real.Gamma (γ +
  δ * (2 - γ) - 1) * T ^ (1 - δ * (2 - γ)) / Real.Gamma γ * (∫ s in Ioc 0 T, m s) ≤ r := Iff.rfl
/-- Hausdorff measure-of-noncompactness linear growth condition on $(0, T]$. -/
def HasMncBound (T k : ℝ) (η : ℝ → X → X) : Prop := 0 ≤ k ∧ ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ D :
  Set X, IsBounded D → hausdorffNoncompactness ((η t) '' D) ≤ k * hausdorffNoncompactness D
lemma hasMncBound_def (T k : ℝ) (η : ℝ → X → X) : HasMncBound T k η = (0 ≤ k ∧ ∀ᵐ t
  ∂(volume.restrict (Ioc 0 T)), ∀ D : Set X, IsBounded D → hausdorffNoncompactness ((η t) '' D) ≤ k
  * hausdorffNoncompactness D) := rfl
@[simp, grind =] theorem hasMncBound_iff {T k : ℝ} {η : ℝ → X → X} : HasMncBound T k η ↔ 0 ≤ k ∧ ∀ᵐ
  t ∂(volume.restrict (Ioc 0 T)), ∀ D : Set X, IsBounded D → hausdorffNoncompactness ((η t) '' D) ≤
  k * hausdorffNoncompactness D := Iff.rfl
/-- Whenever $T \le 1$ or $\omega_2 = 0$, the unscaled radius identity implies `HasRadiusBound`. -/
theorem hasRadiusBound_of_literal_eq_of_le_one {γ δ T M r : ℝ} {ω₁ ω₂ : X} {m : ℝ → ℝ} (hγ₁ : 1 < γ)
  (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hM : 0 < M) (hr : 0 < r) (hT_or : T ≤ 1 ∨ ω₂ = 0) (heq : M * ‖ω₁‖ + M
  / (γ + δ * (2 - γ) - 1) * ‖ω₂‖ + M * Real.Gamma (γ + δ * (2 - γ) - 1) * T ^ (1 - δ * (2 - γ)) /
  Real.Gamma γ * (∫ s in Ioc 0 T, m s) = r) : HasRadiusBound γ δ T M r ω₁ ω₂ m := by
  have hsin : 0 < γ + δ * (2 - γ) - 1 := (by
      simpa only [hilferSinExp_def] using hilferSinExp_pos hγ₁ hγ₂ hδ₀); refine ⟨hr, heq ▸
    add_le_add (add_le_add le_rfl ?_) le_rfl⟩; rcases hT_or with hT1 | rfl
  · rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (div_nonneg
      hM.le hsin.le) hT1) (norm_nonneg ω₂)
  · simp
private lemma aestronglyMeasurable_caratheodory {α Y Z : Type*} [MeasurableSpace α] {μ : Measure α}
  [TopologicalSpace Y] [NormedAddCommGroup Z] {F : α → Y → Z} {g : α → Y} (hF_cont : ∀ᵐ s ∂μ,
  Continuous (F s)) (hF_meas : ∀ y : Y, AEStronglyMeasurable (F · y) μ) (hg : AEStronglyMeasurable g
  μ) : AEStronglyMeasurable (fun s ↦ F s (g s)) μ := by
  classical obtain ⟨g', ⟨fs, hfs⟩, hgg'⟩ := hg
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ Finset.aestronglyMeasurable_sum (fs
    n).range fun y _ ↦ (hF_meas y).indicator ((fs n).measurableSet_fiber y)) ?_
  filter_upwards [hF_cont, hgg'] with s hs_cont hs_eq; rw [hs_eq]; refine ((hs_cont.tendsto (g'
    s)).comp (hfs s)).congr fun n ↦ ?_
  dsimp; rw [Finset.sum_apply, Finset.sum_eq_single (fs n s) (fun y _ hy ↦ indicator_of_notMem (fun
    (h : s ∈ (fs n) ⁻¹' {y}) ↦ hy (mem_singleton_iff.mp h).symm) _) (fun h ↦ False.elim (h ((fs
    n).mem_range_self s))), indicator_of_mem (mem_preimage.mpr rfl)]
/-- Superposition measurability on an arbitrary normed space $X$ without separability. -/
theorem aestronglyMeasurable_caratheodory_comp {T : ℝ} {η : ℝ → X → X} (hH3 :
  IsCaratheodoryNonlinear T η) {ω : ℝ → X} (hω : ContinuousOn ω (Ioc 0 T)) : AEStronglyMeasurable
  (fun s ↦ η s (ω s)) (volume.restrict (Ioc 0 T)) := aestronglyMeasurable_caratheodory (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hH3.1 s hs) hH3.2
  (hω.aestronglyMeasurable measurableSet_Ioc)
private lemma eval_lip {T : ℝ} (t : Icc 0 T) : LipschitzWith 1 (fun f : C(Icc 0 T, X) ↦ f t) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by simpa using ContinuousMap.dist_apply_le_dist t
private lemma integrable_ind_Ioc {T t : ℝ} (ht : t ∈ Icc 0 T) {g : ℝ → X} (hg : IntegrableOn g (Ioc
  0 t)) : Integrable ((Ioo 0 t).indicator g) (volume.restrict (Ioc 0 T)) := by
  rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, Measure.restrict_restrict
    measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hg
private lemma tendsto_rpow_zero {T C₀ α : ℝ} (hT : 0 < T) (hα : 0 < α) {g : ℝ → X} (hbd : ∀ t ∈ Ioc
  0 T, ‖g t‖ ≤ C₀ * t ^ α) : Tendsto g (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) (by filter_upwards [Ioc_mem_nhdsGT hT] with t ht; simpa using hbd t ht) ?_)
  simpa [Real.zero_rpow hα.ne'] using ((((continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr
    hα.le)).tendsto.mono_left nhdsWithin_le_nhds).const_mul C₀)
end NormedGroupOnly
section NormedSpacePart
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- Integrable majorant condition on the weighted closed ball $B_r^Y((0, T])$. -/
def HasMajorantOnWeightedBall (γ δ T r : ℝ) (m : ℝ → ℝ) (η : ℝ → X → X) : Prop := IntegrableOn m
  (Ioc 0 T) ∧ (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), 0 ≤ m t) ∧ ∀ ω ∈ hilferWeightedBall (X := X) γ δ T
  r, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖η t (ω t)‖ ≤ m t
lemma hasMajorantOnWeightedBall_def (γ δ T r : ℝ) (m : ℝ → ℝ) (η : ℝ → X → X) :
  HasMajorantOnWeightedBall γ δ T r m η = (IntegrableOn m (Ioc 0 T) ∧ (∀ᵐ t ∂(volume.restrict (Ioc 0
  T)), 0 ≤ m t) ∧ ∀ ω ∈ hilferWeightedBall (X := X) γ δ T r, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖η t
  (ω t)‖ ≤ m t) := rfl
@[simp, grind =] theorem hasMajorantOnWeightedBall_iff {γ δ T r : ℝ} {m : ℝ → ℝ} {η : ℝ → X → X} :
  HasMajorantOnWeightedBall γ δ T r m η ↔ IntegrableOn m (Ioc 0 T) ∧ (∀ᵐ t ∂(volume.restrict (Ioc 0
  T)), 0 ≤ m t) ∧ ∀ ω ∈ hilferWeightedBall (X := X) γ δ T r, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖η t
  (ω t)‖ ≤ m t := Iff.rfl
/-- Weighted Lipschitz condition on $B_r^Y((0, T])$ across $t \in (0, T]$. -/
def HasWeightedLipschitzOnBall (γ δ T r k : ℝ) (η : ℝ → X → X) : Prop := 0 < k ∧ ∀ ω ∈
  hilferWeightedBall (X := X) γ δ T r, ∀ v ∈ hilferWeightedBall (X := X) γ δ T r, ∀ t ∈ Ioc 0 T, ‖η
  t (ω t) - η t (v t)‖ ≤ k * hilferWeightedNorm γ δ T (ω - v)
lemma hasWeightedLipschitzOnBall_def (γ δ T r k : ℝ) (η : ℝ → X → X) : HasWeightedLipschitzOnBall γ
  δ T r k η = (0 < k ∧ ∀ ω ∈ hilferWeightedBall (X := X) γ δ T r, ∀ v ∈ hilferWeightedBall (X := X)
  γ δ T r, ∀ t ∈ Ioc 0 T, ‖η t (ω t) - η t (v t)‖ ≤ k * hilferWeightedNorm γ δ T (ω - v)) := rfl
@[simp, grind =] theorem hasWeightedLipschitzOnBall_iff {γ δ T r k : ℝ} {η : ℝ → X → X} :
  HasWeightedLipschitzOnBall γ δ T r k η ↔ 0 < k ∧ ∀ ω ∈ hilferWeightedBall (X := X) γ δ T r, ∀ v ∈
  hilferWeightedBall (X := X) γ δ T r, ∀ t ∈ Ioc 0 T, ‖η t (ω t) - η t (v t)‖ ≤ k *
  hilferWeightedNorm γ δ T (ω - v) := Iff.rfl
/-- Convolution-integrand measurability on an arbitrary normed space $X$ without separability. -/
theorem aestronglyMeasurable_propagator_comp {γ δ M : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ :
  γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hcont : ∀ x : X, ContinuousOn (fun s ↦ C s x) (Ioi 0)) (hH1 :
  HasCosineGrowthBound γ δ M C) {t : ℝ} {g : ℝ → X} (hg : AEStronglyMeasurable g (volume.restrict
  (Ioc 0 t))) : AEStronglyMeasurable (fun s ↦ propagatorPCLM γ δ C (t - s) (g s)) (volume.restrict
  (Ioc 0 t)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioc_eq_empty (not_lt.mpr ht), Measure.restrict_empty]; exact
      aestronglyMeasurable_zero_measure _
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hg ⊢; exact aestronglyMeasurable_caratheodory
      (Eventually.of_forall fun s ↦ (propagatorPCLM γ δ C (t - s)).continuous) (fun x ↦
      ((continuousOn_propagatorPCLM hγ₁ hγ₂ hδ₀ hδ₁ hcont hH1 x).comp ((continuousOn_const (s := Ioo
      0 t)).sub continuousOn_id) fun _ hs ↦ sub_pos.mpr hs.2).aestronglyMeasurable
      measurableSet_Ioo) hg
private abbrev rExp (γ δ : ℝ) : ℝ := 2 - γ - δ * (2 - γ)
private abbrev sExp (γ δ : ℝ) : ℝ := γ + δ * (2 - γ) - 1
private noncomputable abbrev propConst (γ δ M : ℝ) : ℝ := M * Real.Gamma (sExp γ δ) / Real.Gamma γ
private structure KM (γ δ T M r : ℝ) (C : ℝ → (X →L[ℝ] X)) (m : ℝ → ℝ) (η : ℝ → X → X) : Prop where
  (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T)
  (hC : IsFractionalCosineFamily γ δ C) (hH1 : HasCosineGrowthBound γ δ M C)
  (hH3 : IsCaratheodoryNonlinear T η) (hH4 : HasMajorantOnWeightedBall γ δ T r m η)
/-- Pointwise value of the rescaled mild-solution operator $\mathfrak{S}$ on $[0, T]$. -/
noncomputable def rescaledMildVal (γ δ T : ℝ) (C : ℝ → (X →L[ℝ] X)) (ω₁ ω₂ : X) (η : ℝ → X → X) (y :
  C(Icc 0 T, X)) (t : Icc 0 T) : X := if (t : ℝ) = 0 then (Real.Gamma (γ + δ * (2 - γ) - 1))⁻¹ • ω₁
  else (t : ℝ) ^ (2 - γ - δ * (2 - γ)) • (C (t : ℝ) ω₁ + associatedSineCLM C (t : ℝ) ω₂ + ∫ s in (0
  : ℝ)..(t : ℝ), propagatorPCLM γ δ C ((t : ℝ) - s) (η s (fromContinuousIcc γ δ T y s)))
/-- Bundled rescaled mild-solution operator $\mathfrak{S} : C([0, T], X) \to C([0, T], X)$. -/
noncomputable def rescaledMildOp (γ δ T : ℝ) (C : ℝ → (X →L[ℝ] X)) (ω₁ ω₂ : X) (η : ℝ → X → X) (y :
  C(Icc 0 T, X)) : C(Icc 0 T, X) := by
  classical exact if h : Continuous (rescaledMildVal γ δ T C ω₁ ω₂ η y) then ⟨rescaledMildVal γ δ T
    C ω₁ ω₂ η y, h⟩ else 0
lemma rescaledMildVal_def (γ δ T : ℝ) (C : ℝ → (X →L[ℝ] X)) (ω₁ ω₂ : X) (η : ℝ → X → X) (y : C(Icc 0
  T, X)) (t : Icc 0 T) : rescaledMildVal γ δ T C ω₁ ω₂ η y t = if (t : ℝ) = 0 then (Real.Gamma (γ +
  δ * (2 - γ) - 1))⁻¹ • ω₁ else (t : ℝ) ^ (2 - γ - δ * (2 - γ)) • (C (t : ℝ) ω₁ + associatedSineCLM
  C (t : ℝ) ω₂ + ∫ s in (0 : ℝ)..(t : ℝ), propagatorPCLM γ δ C ((t : ℝ) - s) (η s (fromContinuousIcc
  γ δ T y s))) := rfl
@[simp, grind =] theorem rescaledMildVal_of_eq_zero {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)} {ω₁ ω₂ : X} {η
  : ℝ → X → X} {y : C(Icc 0 T, X)} {t : Icc 0 T} (ht : (t : ℝ) = 0) : rescaledMildVal γ δ T C ω₁ ω₂
  η y t = (Real.Gamma (γ + δ * (2 - γ) - 1))⁻¹ • ω₁ := by simp [rescaledMildVal, ht]
theorem rescaledMildVal_of_pos {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)} {ω₁ ω₂ : X} {η : ℝ → X → X} {y :
  C(Icc 0 T, X)} {t : Icc 0 T} (ht : 0 < (t : ℝ)) : rescaledMildVal γ δ T C ω₁ ω₂ η y t = (t : ℝ) ^
  (2 - γ - δ * (2 - γ)) • (C (t : ℝ) ω₁ + associatedSineCLM C (t : ℝ) ω₂ + ∫ s in (0 : ℝ)..(t : ℝ),
  propagatorPCLM γ δ C ((t : ℝ) - s) (η s (fromContinuousIcc γ δ T y s))) := by
  simp [rescaledMildVal, ht.ne']
theorem rescaledMildOp_apply_of_continuous {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)} {ω₁ ω₂ : X} {η : ℝ → X
  → X} {y : C(Icc 0 T, X)} (h : Continuous (rescaledMildVal γ δ T C ω₁ ω₂ η y)) (t : Icc 0 T) :
  rescaledMildOp γ δ T C ω₁ ω₂ η y t = rescaledMildVal γ δ T C ω₁ ω₂ η y t :=
  (by simp [rescaledMildOp, h])
private lemma ae_Ioo_Ioc {a b : ℝ} : ∀ᵐ s ∂(volume.restrict (Ioc a b)), s ∈ Ioo a b := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioo
private lemma beta_intOn {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 ≤ t) : IntegrableOn (fun s :
  ℝ ↦ s ^ (p - 1) * (t - s) ^ (q - 1)) (Ioc 0 t) := by
  simpa only [IntegrableOn, sub_zero] using (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (intervalIntegrable_sub_rpow_mul_sub_rpow hp hq ht)
private lemma beta_int {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) : (∫ s in (0 : ℝ)..t, s ^
  (p - 1) * (t - s) ^ (q - 1)) = Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) * t ^ (p + q - 1)
  := by
  have hGq := Real.Gamma_pos_of_pos hq; rw [intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo, show (∫ s in Ioo 0 t, s ^ (p - 1) * (t - s) ^ (q - 1)) =
    Real.Gamma q * riemannLiouvilleIntegral q 0 (fun s ↦ (s - 0) ^ (p - 1)) t by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        rw [sub_zero, smul_eq_mul]; field_simp [hGq.ne'],
    riemannLiouvilleIntegral_sub_rpow hq (by linarith) ht, sub_zero, show p - 1 + 1 = p by ring,
    show q + (p - 1) + 1 = p + q by ring, show q + (p - 1) = p + q - 1 by ring]; ring
private lemma forall_Icc_of_pos {T : ℝ} (hT : 0 < T) {P : Icc 0 T → Prop} (hP : IsClosed {t | P t})
  (hpos : ∀ t : Icc 0 T, 0 < (t : ℝ) → P t) (t : Icc 0 T) : P t := by
  rcases t.2.1.eq_or_lt with ht0 | ht_pos; swap; · exact hpos t ht_pos
  rw [show t = ⟨0, left_mem_Icc.mpr hT.le⟩ from Subtype.ext ht0.symm]; refine closure_minimal (s :=
    {s : Icc 0 T | 0 < (s : ℝ)}) (fun s hs ↦ hpos s hs) hP (mem_closure_iff.mpr fun ε hε ↦ ⟨⟨min (ε
    / 2) T, (lt_min (half_pos hε) hT).le, min_le_right _ _⟩, lt_min (half_pos hε) hT, ?_⟩)
  rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (lt_min (half_pos hε) hT)]; exact
    (min_le_left _ _).trans_lt (half_lt_self hε)
private lemma lift_ball {γ δ T r : ℝ} (hT : 0 < T) {y : C(Icc 0 T, X)} (hy : y ∈ closedBall (0 :
  C(Icc 0 T, X)) r) : fromContinuousIcc γ δ T y ∈ hilferWeightedBall γ δ T r :=
  ⟨memHilferWeightedSpace_fromContinuousIcc γ δ T y, (hilferWeightedNorm_fromContinuousIcc hT
  y).trans_le (mem_closedBall_zero_iff.mp hy)⟩
private lemma contOn_Icc_of_tendsto {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 < T) {g : ℝ →
  E} (hg : ContinuousOn g (Ioc 0 T)) (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0))) : ContinuousOn g (Icc 0 T)
  := fun t ht ↦ ht.1.eq_or_lt.elim (fun h ↦ by
    subst h; rw [← insert_left_Ioc hT.le, continuousWithinAt_insert_self]; exact h0.mono_left
      (nhdsWithin_mono 0 Ioc_subset_Ioi_self)) fun ht_pos ↦
    (hg t ⟨ht_pos, ht.2⟩).mono_of_mem_nhdsWithin (mem_of_superset (inter_mem (nhdsWithin_le_nhds
      (Ioi_mem_nhds ht_pos)) self_mem_nhdsWithin) fun _ hs ↦ ⟨hs.1, hs.2.2⟩)
private lemma integral_ind_Ioc {T t : ℝ} (ht : t ∈ Icc 0 T) (g : ℝ → X) : (∫ s in (0 : ℝ)..t, g s) =
  ∫ s in Ioc 0 T, (Ioo 0 t).indicator g s := by
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]; symm
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))]
private lemma tendsto_Ioo_indicator_ae {E : Type*} [NormedAddCommGroup E] {T t₀ : ℝ} {K : ℝ → ℝ → E}
  (hK : ∀ s ∈ Ioc 0 T, s < t₀ → ContinuousAt (K · s) t₀) : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
  Tendsto (fun t ↦ (Ioo 0 t).indicator (K t) s) (𝓝 t₀) (𝓝 ((Ioo 0 t₀).indicator (K t₀) s)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (mem_ae_iff.mpr (by simp) :
    ∀ᵐ s, s ≠ t₀)] with s hs hs_ne; rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · rw [indicator_of_mem (s := Ioo 0 t₀) ⟨hs.1, hlt⟩]; exact (hK s hs hlt).tendsto.congr'
      (eventuallyEq_of_mem (Ioi_mem_nhds hlt) fun t (ht : s < t) ↦ (indicator_of_mem (s := Ioo 0 t)
      ⟨hs.1, ht⟩ _).symm)
  · rw [indicator_of_notMem (s := Ioo 0 t₀) fun h ↦ hgt.not_gt h.2]; exact tendsto_const_nhds.congr'
      (eventuallyEq_of_mem (Iio_mem_nhds hgt) fun t (ht : t < s) ↦ (indicator_of_notMem (s := Ioo 0
      t) (fun h ↦ ht.not_gt h.2) _).symm)
private lemma norm_rpow_smul_sine_le {γ δ M t : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
  (hδ₀ : 0 ≤ δ) (hcont : ∀ x : X, ContinuousOn (fun s ↦ C s x) (Ioi 0)) (hH1 : HasCosineGrowthBound
  γ δ M C) (ht : 0 < t) (ω₂ : X) : ‖t ^ rExp γ δ • associatedSineCLM C t ω₂‖ ≤ M / sExp γ δ * ‖ω₂‖ *
  t := by
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]; have hexp : t ^ rExp γ δ * t ^
    sExp γ δ = t := (by
      rw [← Real.rpow_add ht, show rExp γ δ + sExp γ δ = 1 by ring, Real.rpow_one]); exact
    (mul_le_mul_of_nonneg_left (norm_associatedSineCLM_apply_le hγ₁ hγ₂ hδ₀ hcont hH1 ht.le ω₂)
    (Real.rpow_nonneg ht.le _)).trans_eq (by linear_combination (M / sExp γ δ * ‖ω₂‖) * hexp)
private lemma rpow_nat_mul_le_pow {T γ : ℝ} (hT : 0 < T) (hγ₁ : 1 < γ) (n : ℕ) (t : Icc 0 T) : (t :
  ℝ) ^ ((n : ℝ) * γ) ≤ (T ^ γ) ^ n := (Real.rpow_le_rpow t.2.1 t.2.2 (by positivity)).trans_eq (by
    rw [mul_comm, Real.rpow_mul hT.le, Real.rpow_natCast])
private lemma tendsto_pow_div_Gamma {γ b a : ℝ} (hγ₁ : 1 < γ) (hb : 0 < b) (ha : 0 ≤ a) : Tendsto
  (fun n : ℕ ↦ a ^ n / Real.Gamma ((n : ℝ) * γ + b)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (pow_nonneg ha n)
    (Real.Gamma_pos_of_pos (by positivity)).le) ?_ (by
      simpa only [mul_zero, Function.comp_def] using ((Real.summable_pow_div_factorial
        a).tendsto_atTop_zero.comp (tendsto_sub_atTop_nat 1)).const_mul a)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  have hn_cast : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + 1 := by rw [h1]; exact_mod_cast hn
  have hle_arg : ((n - 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) * γ + b := (by
      rw [h1]; nlinarith [show (0 : ℝ) ≤ n by positivity])
  rw [show a ^ n = a * a ^ (n - 1) by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ'], ← mul_div_assoc]
  refine div_le_div_of_nonneg_left (mul_nonneg ha (pow_nonneg ha _)) (Nat.cast_pos.mpr
    (Nat.factorial_pos _)) ?_
  rw [← Real.Gamma_nat_eq_factorial (n - 1)]; exact Real.Gamma_strictMonoOn_Ici.monotoneOn hn_cast
    (hn_cast.trans hle_arg) hle_arg
private lemma equicontinuous_closure_convexHull {T : ℝ} {A S : Set C(Icc 0 T, X)} (hA :
  Equicontinuous ((↑) : A → Icc 0 T → X)) (hS : S ⊆ closure (convexHull ℝ A)) : Equicontinuous ((↑)
  : S → Icc 0 T → X) := by
  intro t₀; rw [equicontinuousAt_iff_right]; intro ε hε; filter_upwards
    [equicontinuousAt_iff_right.mp (hA t₀) (ε / 2) (half_pos hε)] with t ht ⟨g, hgS⟩; let L : C(Icc
    0 T, X) →ₗ[ℝ] X := ⟨⟨fun f ↦ f t₀ - f t, fun _ _ ↦ by
    simp only [ContinuousMap.add_apply]; abel⟩, fun _ _ ↦ by simp [smul_sub]⟩
  have hgH := closure_minimal (s := convexHull ℝ A) (t := L ⁻¹' closedBall 0 (ε / 2))
    (convexHull_min (fun f hf ↦ by
      change L f ∈ closedBall 0 (ε / 2); rw [mem_closedBall_zero_iff]; simpa [L, dist_eq_norm] using
        (ht ⟨f, hf⟩).le)
      ((convex_closedBall (0 : X) (ε / 2)).linear_preimage L))
    (isClosed_closedBall.preimage ((eval_lip t₀).continuous.sub (eval_lip t).continuous)) (hS hgS)
  rw [dist_eq_norm]; exact (mem_closedBall_zero_iff.mp hgH).trans_lt (half_lt_self hε)
private lemma mnc_slice_closure_convexHull_le {T : ℝ} {A : Set C(Icc 0 T, X)} (hA_bdd : IsBounded A)
  (t : Icc 0 T) : hausdorffNoncompactness (evalSlice (closure (convexHull ℝ A)) t) ≤
  hausdorffNoncompactness (evalSlice A t) := by
  let evL : C(Icc 0 T, X) →ₗ[ℝ] X := ⟨⟨fun f ↦ f t, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩; have hev_lip :
    LipschitzWith 1 evL := eval_lip t; have hslice_bdd : IsBounded (evalSlice A t) :=
    hev_lip.isBounded_image hA_bdd
  have hsub : evalSlice (closure (convexHull ℝ A)) t ⊆ closure (convexHull ℝ (evalSlice A t)) := by
    change evL '' closure (convexHull ℝ A) ⊆ closure (convexHull ℝ (evL '' A)); rw [←
      evL.image_convexHull A]; exact image_closure_subset_closure_image hev_lip.continuous
  have hch_bdd := isBounded_convexHull.mpr hslice_bdd; exact (hausdorffNoncompactness_mono hsub
    hch_bdd.closure).trans_eq ((hausdorffNoncompactness_closure hch_bdd).trans
    (hausdorffNoncompactness_convexHull hslice_bdd))
variable {γ δ T M r k : ℝ} {C : ℝ → (X →L[ℝ] X)} {ω₁ ω₂ : X} {m : ℝ → ℝ} {η : ℝ → X → X}
/-- Pointwise Lipschitz bound on $(0, T]$ deduced from `HasWeightedLipschitzOnBall`. -/
theorem norm_eta_sub_le_pointwise_of_weightedLipschitz (hT : 0 < T) (hH7 :
  HasWeightedLipschitzOnBall γ δ T r k η) {y₁ y₂ : C(Icc 0 T, X)} (hy₁ : y₁ ∈ closedBall 0 r) (hy₂ :
  y₂ ∈ closedBall 0 r) {s : ℝ} (hs : s ∈ Ioc 0 T) : ‖η s (fromContinuousIcc γ δ T y₁ s) - η s
  (fromContinuousIcc γ δ T y₂ s)‖ ≤ k * ‖y₁ ⟨s, Ioc_subset_Icc_self hs⟩ - y₂ ⟨s, Ioc_subset_Icc_self
  hs⟩‖ := by
  let s' : Icc 0 T := ⟨s, Ioc_subset_Icc_self hs⟩; have hcb {y : C(Icc 0 T, X)} (hy : y ∈ closedBall
    0 r) : ContinuousMap.const (Icc 0 T) (y s') ∈ closedBall 0 r := mem_closedBall_zero_iff.mpr
    ((ContinuousMap.norm_le _ ((norm_nonneg y).trans (mem_closedBall_zero_iff.mp hy))).mpr fun _ ↦
    (ContinuousMap.norm_coe_le_norm y s').trans (mem_closedBall_zero_iff.mp hy)); let c₁ :=
    ContinuousMap.const (Icc 0 T) (y₁ s'); let c₂ := ContinuousMap.const (Icc 0 T) (y₂ s'); let u₁
    := fromContinuousIcc γ δ T c₁; let u₂ := fromContinuousIcc γ δ T c₂
  have hwnorm : hilferWeightedNorm γ δ T (u₁ - u₂) ≤ ‖y₁ s' - y₂ s'‖ := by
    rw [hilferWeightedNorm_def, weightedContinuousNorm_congr (f₂ := fromContinuousIcc γ δ T (c₁ -
      c₂)) (fun u hu ↦ by
        simp [u₁, u₂, fromContinuousIcc_of_mem _ hu, smul_sub]),
      ← hilferWeightedNorm_def, hilferWeightedNorm_fromContinuousIcc hT (c₁ - c₂)]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ ↦ le_rfl
  rw [show fromContinuousIcc γ δ T y₁ s = u₁ s by simp [u₁, c₁, s', fromContinuousIcc_of_mem _ hs],
    show fromContinuousIcc γ δ T y₂ s = u₂ s by simp [u₂, c₂, s', fromContinuousIcc_of_mem _ hs]];
    exact (hH7.2 u₁ (lift_ball hT (hcb hy₁)) u₂ (lift_ball hT (hcb hy₂)) s hs).trans
    (mul_le_mul_of_nonneg_left hwnorm hH7.1.le)
private lemma KM.propPos (H : KM γ δ T M r C m η) : 0 < propConst γ δ M := div_pos (mul_pos
  H.hH1.pos (Gamma_hilferSinExp_pos H.hγ₁ H.hγ₂ H.hδ₀)) (Real.Gamma_pos_of_pos (zero_lt_one.trans
  H.hγ₁))
private lemma KM.norm_prop_le (H : KM γ δ T M r C m η) {t b s : ℝ} {x : X} (hs : s ∈ Ioo 0 t) (htb :
  t ≤ b) (hm0 : 0 ≤ m s) (hx : ‖x‖ ≤ m s) : ‖propagatorPCLM γ δ C (t - s) x‖ ≤ (propConst γ δ M * b
  ^ (γ - 1)) * m s := by
  have hγ := H.hγ₁; exact ((norm_propagatorPCLM_apply_le hγ H.hγ₂ H.hδ₀ H.hδ₁ H.hC.strongCont H.hH1
    (sub_pos.mpr hs.2) x).trans (mul_le_mul_of_nonneg_left hx (mul_nonneg H.propPos.le
    (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)))).trans (by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (sub_pos.mpr hs.2).le (by linarith [hs.1]) (by linarith)) hm0)
      H.propPos.le)
private lemma KM.intOn (H : KM γ δ T M r C m η) {ω : ℝ → X} (hω : ω ∈ hilferWeightedBall γ δ T r) {t
  : ℝ} (ht : t ∈ Icc 0 T) : IntegrableOn (fun s ↦ propagatorPCLM γ δ C (t - s) (η s (ω s))) (Ioc 0
  t) ∧ ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), ‖propagatorPCLM γ δ C (t - s) (η s (ω s))‖ ≤ (propConst γ
  δ M * t ^ (γ - 1)) * m s := by
  rcases ht.1.eq_or_lt with rfl | _ht_pos; · simp
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hae : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), ‖propagatorPCLM γ δ C (t - s) (η s (ω s))‖ ≤
    (propConst γ δ M * t ^ (γ - 1)) * m s := by
    filter_upwards [ae_Ioo_Ioc, ae_restrict_of_ae_restrict_of_subset hsub H.hH4.2.1,
      ae_restrict_of_ae_restrict_of_subset hsub (H.hH4.2.2 ω hω)] with s hs hm0 hη using
      H.norm_prop_le hs le_rfl hm0 hη
  exact ⟨((H.hH4.1.mono_set hsub).const_mul _).mono' (aestronglyMeasurable_propagator_comp H.hγ₁
    H.hγ₂ H.hδ₀ H.hδ₁ H.hC.strongCont H.hH1 ((aestronglyMeasurable_caratheodory_comp H.hH3
    hω.1.continuousOn_Ioc).mono_set hsub)) hae, hae⟩
private lemma KM.norm_int_le (H : KM γ δ T M r C m η) {ω : ℝ → X} (hω : ω ∈ hilferWeightedBall γ δ T
  r) {t : ℝ} (ht : t ∈ Ioc 0 T) : ‖∫ s in (0 : ℝ)..t, propagatorPCLM γ δ C (t - s) (η s (ω s))‖ ≤
  propConst γ δ M * t ^ (γ - 1) * ∫ s in Ioc 0 T, m s := by
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2; rw [intervalIntegral.integral_of_le
    ht.1.le]; refine (norm_integral_le_of_norm_le ((H.hH4.1.mono_set hsub).const_mul _) (H.intOn hω
    (Ioc_subset_Icc_self ht)).2).trans ?_
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (setIntegral_mono_set H.hH4.1 H.hH4.2.1
    (Eventually.of_forall hsub)) (mul_nonneg H.propPos.le (Real.rpow_nonneg ht.1.le _))
private lemma KM.norm_conv_le (H : KM γ δ T M r C m η) {ω : ℝ → X} (hω : ω ∈ hilferWeightedBall γ δ
  T r) {t : ℝ} (ht : t ∈ Ioc 0 T) : ‖t ^ rExp γ δ • ∫ s in (0 : ℝ)..t, propagatorPCLM γ δ C (t - s)
  (η s (ω s))‖ ≤ (propConst γ δ M * ∫ s in Ioc 0 T, m s) * t ^ (1 - δ * (2 - γ)) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]; have hexp : t ^ rExp γ δ * t ^
    (γ - 1) = t ^ (1 - δ * (2 - γ)) := (by
      rw [← Real.rpow_add ht.1, show rExp γ δ + (γ - 1) = 1 - δ * (2 - γ) by ring]); exact
    (mul_le_mul_of_nonneg_left (H.norm_int_le hω ht) (Real.rpow_nonneg ht.1.le _)).trans_eq (by
      linear_combination (propConst γ δ M * ∫ s in Ioc 0 T, m s) * hexp)
private lemma KM.cont_lin (H : KM γ δ T M r C m η) (ω₁ ω₂ : X) : Continuous (fun t : Icc 0 T ↦ if (t
  : ℝ) = 0 then (Real.Gamma (sExp γ δ))⁻¹ • ω₁ else (t : ℝ) ^ rExp γ δ • (C (t : ℝ) ω₁ +
  associatedSineCLM C (t : ℝ) ω₂)) := by
  let g : ℝ → X := fun t ↦ if t = 0 then (Real.Gamma (sExp γ δ))⁻¹ • ω₁ else t ^ rExp γ δ • (C t ω₁
    + associatedSineCLM C t ω₂)
  have hsum : Tendsto (fun t : ℝ ↦ t ^ rExp γ δ • C t ω₁ + t ^ rExp γ δ • associatedSineCLM C t ω₂)
      (𝓝[>] 0) (𝓝 (g 0)) := by
    simpa [g] using (H.hC.initLimit ω₁).add (tendsto_rpow_zero H.hT zero_lt_one fun t ht ↦ by
      simpa [Real.rpow_one] using norm_rpow_smul_sine_le H.hγ₁ H.hγ₂ H.hδ₀ H.hC.strongCont H.hH1
        ht.1 ω₂)
  exact (contOn_Icc_of_tendsto H.hT ((((continuousOn_id (s := Ioc 0 T)).rpow_const (p := rExp γ δ)
    fun _ ht ↦ Or.inl ht.1.ne').smul (((H.hC.strongCont ω₁).mono Ioc_subset_Ioi_self).add
    ((continuousOn_associatedSineCLM H.hγ₁ H.hγ₂ H.hδ₀ H.hC.strongCont H.hH1 ω₂).mono
    Ioc_subset_Ioi_self))).congr fun _ ht ↦ by simp only [g, ht.1.ne', ↓reduceIte]; rfl)
    (hsum.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun _ ht ↦ by
      simp [g, (mem_Ioi.mp ht).ne', smul_add]))).domRestrict
private lemma KM.contOn_conv (H : KM γ δ T M r C m η) {ω : ℝ → X} (hω : ω ∈ hilferWeightedBall γ δ T
  r) : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, propagatorPCLM γ δ C (t - s) (η s (ω s))) (Ioc 0
  T) := by
  intro t₀ ht₀; rw [ContinuousWithinAt, integral_ind_Ioc (Ioc_subset_Icc_self ht₀)]; have hP_cont :=
    continuousOn_propagatorPCLM H.hγ₁ H.hγ₂ H.hδ₀ H.hδ₁ H.hC.strongCont H.hH1; refine
    (tendsto_integral_filter_of_dominated_convergence (bound := fun s ↦ (propConst γ δ M * T ^ (γ -
    1)) * m s) ?_ ?_ (H.hH4.1.const_mul _) ?_).congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t
    ht ↦ (integral_ind_Ioc (Ioc_subset_Icc_self ht) _).symm)
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact (integrable_ind_Ioc (Ioc_subset_Icc_self
      ht) (H.intOn hω (Ioc_subset_Icc_self ht)).1).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht; filter_upwards [H.hH4.2.1, H.hH4.2.2 ω hω] with
      s hm0 hηs; by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs]; exact H.norm_prop_le hs ht.2 hm0 hηs
    · rw [indicator_of_notMem hs, norm_zero]; exact mul_nonneg (mul_nonneg H.propPos.le
        (Real.rpow_nonneg (ht.1.trans_le ht.2).le _)) hm0
  · filter_upwards [tendsto_Ioo_indicator_ae (T := T) (t₀ := t₀) fun s _ hlt ↦ ((hP_cont (η s (ω
      s))).continuousAt (Ioi_mem_nhds (sub_pos.mpr hlt))).comp (f := (· - s)) (continuousAt_id.sub
      continuousAt_const)] with s hs using hs.mono_left nhdsWithin_le_nhds
private lemma KM.cont_val (H : KM γ δ T M r C m η) {y : C(Icc 0 T, X)} (hy : y ∈ closedBall 0 r) :
  Continuous (rescaledMildVal γ δ T C ω₁ ω₂ η y) := by
  have hω := lift_ball (γ := γ) (δ := δ) H.hT hy; let g₂ : ℝ → X := fun t ↦ if t = 0 then 0 else t ^
    rExp γ δ • ∫ s in (0 : ℝ)..t, propagatorPCLM γ δ C (t - s) (η s (fromContinuousIcc γ δ T y s))
  refine ((H.cont_lin ω₁ ω₂).add (contOn_Icc_of_tendsto (g := g₂) H.hT ((((continuousOn_id (s :=
    Ioc 0 T)).rpow_const (p := rExp γ δ) fun _ ht ↦ Or.inl ht.1.ne').smul (H.contOn_conv hω)).congr
    fun _ ht ↦ by simp only [g₂, ht.1.ne', ↓reduceIte]; rfl) (by
      rw [show g₂ 0 = 0 by simp [g₂]]
      exact tendsto_rpow_zero H.hT (one_sub_mul_two_sub_pos H.hγ₁ H.hγ₂ H.hδ₁) fun t ht ↦ by
        simpa only [g₂, ht.1.ne', ↓reduceIte] using H.norm_conv_le hω ht)).domRestrict).congr
    fun t ↦ by by_cases ht0 : (t : ℝ) = 0 <;> simp [g₂, rescaledMildVal, ht0, smul_add]
private lemma KM.op_apply (H : KM γ δ T M r C m η) {y : C(Icc 0 T, X)} (hy : y ∈ closedBall 0 r) (t
  : Icc 0 T) : rescaledMildOp γ δ T C ω₁ ω₂ η y t = rescaledMildVal γ δ T C ω₁ ω₂ η y t :=
  rescaledMildOp_apply_of_continuous (H.cont_val hy) t
private lemma KM.exists_conv_modulus (H : KM γ δ T M r C m η) (hH2 : ContinuousOn (propagatorPCLM γ
  δ C) (Ioi 0)) (t₀ : Icc 0 T) : ∃ φ : Icc 0 T → ℝ, Tendsto φ (𝓝 t₀) (𝓝 0) ∧ ∀ (t : Icc 0 T), ∀ y ∈
  closedBall (0 : C(Icc 0 T, X)) r, ‖(∫ s in (0 : ℝ)..(t : ℝ), propagatorPCLM γ δ C ((t : ℝ) - s) (η
  s (fromContinuousIcc γ δ T y s))) - (∫ s in (0 : ℝ)..(t₀ : ℝ), propagatorPCLM γ δ C ((t₀ : ℝ) - s)
  (η s (fromContinuousIcc γ δ T y s)))‖ ≤ φ t := by
  let μ := volume.restrict (Ioc 0 T); let Ψ : Icc 0 T → ℝ → (X →L[ℝ] X) := fun t s ↦ (Ioo 0 (t :
    ℝ)).indicator (fun u ↦ propagatorPCLM γ δ C ((t : ℝ) - u)) s
  have hΨ_meas (t : Icc 0 T) : AEStronglyMeasurable (Ψ t) μ := by
    dsimp only [Ψ, μ]; rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioc_self.trans
      (Ioc_subset_Ioc_right t.2.2))]; exact (hH2.comp ((continuousOn_const (s := Ioo 0 (t : ℝ))).sub
      continuousOn_id) fun _ hs ↦ sub_pos.mpr hs.2).aestronglyMeasurable measurableSet_Ioo
  have hΨ_bd (t : Icc 0 T) (s : ℝ) : ‖Ψ t s‖ ≤ propConst γ δ M * T ^ (γ - 1) := by
    dsimp only [Ψ]; by_cases hs : s ∈ Ioo 0 (t : ℝ)
    · rw [indicator_of_mem hs]; exact (norm_propagatorPCLM_le H.hγ₁ H.hγ₂ H.hδ₀ H.hδ₁
        H.hC.strongCont H.hH1 (sub_pos.mpr hs.2)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_pos.mpr hs.2).le (by linarith [hs.1, t.2.2]) (by linarith [H.hγ₁]))
        H.propPos.le)
    · rw [indicator_of_notMem hs, norm_zero]; exact mul_nonneg H.propPos.le (Real.rpow_nonneg
        H.hT.le _)
  have hdom (t : Icc 0 T) : ∀ᵐ s ∂μ, ‖‖Ψ t s - Ψ t₀ s‖ * m s‖ ≤ (2 * propConst γ δ M * T ^ (γ - 1))
    * m s := by
    filter_upwards [H.hH4.2.1] with s hm0; rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      hm0)]; exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (by linarith [hΨ_bd t s, hΨ_bd t₀ s])) hm0
  have hdiff_int (t : Icc 0 T) : Integrable (fun s ↦ ‖Ψ t s - Ψ t₀ s‖ * m s) μ := (H.hH4.1.const_mul
    _).mono' (((hΨ_meas t).sub (hΨ_meas t₀)).norm.mul H.hH4.1.aestronglyMeasurable) (hdom t); refine
    ⟨fun t ↦ ∫ s, ‖Ψ t s - Ψ t₀ s‖ * m s ∂μ, ?_, fun t y hy ↦ ?_⟩
  · simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence (bound := fun
      s ↦ (2 * propConst γ δ M * T ^ (γ - 1)) * m s) (f := fun _ ↦ (0 : ℝ)) (Eventually.of_forall
      fun t ↦ (hdiff_int t).aestronglyMeasurable) (Eventually.of_forall hdom) (H.hH4.1.const_mul _)
      (by
        filter_upwards [tendsto_Ioo_indicator_ae (T := T) (t₀ := (t₀ : ℝ)) (K := fun x u ↦
          propagatorPCLM γ δ C (x - u)) fun s _ hlt ↦ (hH2.continuousAt (Ioi_mem_nhds (sub_pos.mpr
          hlt))).comp (f := (· - s)) (continuousAt_id.sub continuousAt_const)] with s hs; simpa only
          [Function.comp_def, Ψ, sub_self, norm_zero, zero_mul] using (((hs.comp
          continuous_subtype_val.continuousAt).sub (tendsto_const_nhds (x := Ψ t₀
          s))).norm.mul_const (m s)))
  · let ω := fromContinuousIcc γ δ T y; have hω := lift_ball (γ := γ) (δ := δ) H.hT hy
    have hind (u : Icc 0 T) : (Ioo 0 (u : ℝ)).indicator (fun v ↦ propagatorPCLM γ δ C ((u : ℝ) - v)
      (η v (ω v))) = fun s ↦ Ψ u s (η s (ω s)) := by
      ext s; by_cases hs : s ∈ Ioo 0 (u : ℝ) <;> simp [Ψ, hs]
    have hint_u (u : Icc 0 T) := hind u ▸ integrable_ind_Ioc u.2 (H.intOn hω u.2).1; rw
      [integral_ind_Ioc t.2, integral_ind_Ioc t₀.2, hind t, hind t₀, ← integral_sub (hint_u t)
      (hint_u t₀)]; refine norm_integral_le_of_norm_le (hdiff_int t) ?_
    filter_upwards [H.hH4.2.2 ω hω] with s hηs; rw [← sub_apply]; exact ((Ψ t s - Ψ t₀ s).le_opNorm
      _).trans (mul_le_mul_of_nonneg_left hηs (norm_nonneg _))
private lemma KM.norm_op_sub_beta_le {p C₀ : ℝ} (H : KM γ δ T M r C m η) (hp : 0 < p) {y₁ y₂ : C(Icc
  0 T, X)} (hy₁ : y₁ ∈ closedBall 0 r) (hy₂ : y₂ ∈ closedBall 0 r) {t : Icc 0 T} (ht_pos : 0 < (t :
  ℝ)) (hpt : ∀ s ∈ Ioc 0 (t : ℝ), ‖η s (fromContinuousIcc γ δ T y₁ s) - η s (fromContinuousIcc γ δ T
  y₂ s)‖ ≤ C₀ * s ^ (p - 1)) : ‖rescaledMildOp γ δ T C ω₁ ω₂ η y₁ t - rescaledMildOp γ δ T C ω₁ ω₂ η
  y₂ t‖ ≤ (t : ℝ) ^ rExp γ δ * (propConst γ δ M * C₀ * (Real.Gamma p * Real.Gamma γ / Real.Gamma (p
  + γ) * (t : ℝ) ^ (p + γ - 1))) := by
  rw [H.op_apply hy₁ t, H.op_apply hy₂ t, rescaledMildVal_of_pos ht_pos, rescaledMildVal_of_pos
    ht_pos, ← smul_sub, add_sub_add_left_eq_sub, intervalIntegral.integral_of_le ht_pos.le,
    intervalIntegral.integral_of_le ht_pos.le, ← integral_sub (H.intOn (lift_ball H.hT hy₁) t.2).1
    (H.intOn (lift_ball H.hT hy₂) t.2).1, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le
    _)]; refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le ((beta_intOn hp
    (zero_lt_one.trans H.hγ₁) ht_pos.le).const_mul (propConst γ δ M * C₀)) ?_) (Real.rpow_nonneg
    ht_pos.le _)).trans_eq ?_
  · filter_upwards [ae_Ioo_Ioc] with s hs; rw [← map_sub]; exact ((norm_propagatorPCLM_apply_le
      H.hγ₁ H.hγ₂ H.hδ₀ H.hδ₁ H.hC.strongCont H.hH1 (sub_pos.mpr hs.2) _).trans
      (mul_le_mul_of_nonneg_left (hpt s (Ioo_subset_Ioc_self hs)) (mul_nonneg H.propPos.le
      (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)))).trans_eq (by ring)
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le ht_pos.le, beta_int hp
      (zero_lt_one.trans H.hγ₁) ht_pos]
variable (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T) (hC :
  IsFractionalCosineFamily γ δ C) (hH1 : HasCosineGrowthBound γ δ M C)
section WithoutH2
variable (hH3 : IsCaratheodoryNonlinear T η) (hH4 : HasMajorantOnWeightedBall γ δ T r m η)
include hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH3 hH4
/-- Continuity of `rescaledMildVal` on $[0, T]$ for every $y \in B_r([0, T])$. -/
theorem continuous_rescaledMildVal {y : C(Icc 0 T, X)} (hy : y ∈ closedBall 0 r) : Continuous
  (rescaledMildVal γ δ T C ω₁ ω₂ η y) := KM.cont_val ⟨hγ₁, hγ₂, hδ₀, hδ₁, hT, hC, hH1, hH3, hH4⟩ hy
/-- Pointwise evaluation of `rescaledMildOp` on $B_r([0, T])$. -/
theorem rescaledMildOp_apply_of_mem_closedBall {y : C(Icc 0 T, X)} (hy : y ∈ closedBall 0 r) (t :
  Icc 0 T) : rescaledMildOp γ δ T C ω₁ ω₂ η y t = rescaledMildVal γ δ T C ω₁ ω₂ η y t :=
  rescaledMildOp_apply_of_continuous (continuous_rescaledMildVal hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH3 hH4
  hy) t
/-- Fixed-point characterization on $B_r([0, T])$ for mild solutions in $B_r^Y((0, T])$. -/
theorem isSemilinearMildSolution_fromContinuousIcc_iff_isFixedPt {y : C(Icc 0 T, X)} (hy : y ∈
  closedBall 0 r) : Function.IsFixedPt (rescaledMildOp γ δ T C ω₁ ω₂ η) y ↔ IsSemilinearMildSolution
  T C (associatedSineCLM C) (propagatorPCLM γ δ C) ω₁ ω₂ η (fromContinuousIcc γ δ T y) := by
  have H : KM γ δ T M r C m η := ⟨hγ₁, hγ₂, hδ₀, hδ₁, hT, hC, hH1, hH3, hH4⟩; have hω_ball :=
    lift_ball (γ := γ) (δ := δ) hT hy; constructor
  · intro hfix; refine ⟨hω_ball.1.continuousOn_Ioc, fun t ht ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr (H.intOn hω_ball
      (Ioc_subset_Icc_self ht)).1, fun t ht ↦ ?_⟩
    have heval : rescaledMildVal γ δ T C ω₁ ω₂ η y ⟨t, Ioc_subset_Icc_self ht⟩ = y ⟨t,
      Ioc_subset_Icc_self ht⟩ := by rw [← H.op_apply hy, hfix.eq]
    rw [rescaledMildVal_of_pos ht.1] at heval; rw [fromContinuousIcc_of_mem y ht, ← heval,
      smul_smul, ← Real.rpow_add ht.1, show (γ + δ * (2 - γ) - 2) + rExp γ δ = 0 by
        ring, Real.rpow_zero, one_smul]
  · rintro ⟨-, -, heq⟩; ext t; refine forall_Icc_of_pos hT (isClosed_eq (rescaledMildOp γ δ T C ω₁
      ω₂ η y).continuous y.continuous) (fun s hs ↦ ?_) t
    have hs_Ioc : (s : ℝ) ∈ Ioc 0 T := ⟨hs, s.2.2⟩; rw [H.op_apply hy, rescaledMildVal_of_pos hs, ←
      heq (s : ℝ) hs_Ioc, fromContinuousIcc_of_mem y hs_Ioc, smul_smul, ← Real.rpow_add hs, show
      rExp γ δ + (γ + δ * (2 - γ) - 2) = 0 by ring, Real.rpow_zero, one_smul]
/-- Inverse lifting from mild solutions in $B_r^Y((0, T])$ to fixed points in $B_r([0, T])$. -/
theorem exists_fixedPt_rescaledMildOp_of_isSemilinearMildSolution {ω : ℝ → X} (hω_ball : ω ∈
  hilferWeightedBall γ δ T r) (hω_sol : IsSemilinearMildSolution T C (associatedSineCLM C)
  (propagatorPCLM γ δ C) ω₁ ω₂ η ω) : ∃ y ∈ closedBall (0 : C(Icc 0 T, X)) r, Function.IsFixedPt
  (rescaledMildOp γ δ T C ω₁ ω₂ η) y ∧ EqOn (fromContinuousIcc γ δ T y) ω (Ioc 0 T) := by
  obtain ⟨⟨g, hg_cont, hg_eq⟩, hω_norm⟩ := hω_ball; let y : C(Icc 0 T, X) := ⟨_,
    hg_cont.domRestrict⟩
  have heq_Ioc : EqOn (fromContinuousIcc γ δ T y) ω (Ioc 0 T) := fun t ht ↦ by
    rw [fromContinuousIcc_of_mem y ht]; change t ^ (γ + δ * (2 - γ) - 2) • g t = ω t; rw [hg_eq t
      ht, sub_zero, smul_smul, ← Real.rpow_add ht.1, show (γ + δ * (2 - γ) - 2) + (1 - δ) * (2 - γ)
      = 0 by ring, Real.rpow_zero, one_smul]
  have hy_ball : y ∈ closedBall (0 : C(Icc 0 T, X)) r := mem_closedBall_zero_iff.mpr (by
    rw [← hilferWeightedNorm_fromContinuousIcc hT y, hilferWeightedNorm_def,
      weightedContinuousNorm_congr heq_Ioc, ← hilferWeightedNorm_def]; exact hω_norm)
  rcases hω_sol with ⟨hcont, hint, hsol⟩
  refine ⟨y, hy_ball, (isSemilinearMildSolution_fromContinuousIcc_iff_isFixedPt hγ₁ hγ₂ hδ₀ hδ₁ hT
    hC hH1 hH3 hH4 hy_ball).mpr ⟨hcont.congr fun _ ht ↦ heq_Ioc ht, fun t ht ↦ (hint t ht).congr fun
    s hs ↦ ?_, fun t ht ↦ ?_⟩, heq_Ioc⟩
  · rw [uIoc_of_le ht.1.le] at hs; rw [heq_Ioc ⟨hs.1, hs.2.trans ht.2⟩]
  · rw [heq_Ioc ht, hsol t ht]; congr 1; rw [intervalIntegral.integral_of_le ht.1.le,
      intervalIntegral.integral_of_le ht.1.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [heq_Ioc ⟨hs.1, hs.2.trans ht.2⟩]
/-- Self-map property: under `HasRadiusBound`, `rescaledMildOp` maps $B_r([0, T])$ into itself. -/
theorem mapsTo_rescaledMildOp_closedBall (hH5 : HasRadiusBound γ δ T M r ω₁ ω₂ m) : MapsTo
  (rescaledMildOp γ δ T C ω₁ ω₂ η) (closedBall 0 r) (closedBall 0 r) := by
  have H : KM γ δ T M r C m η := ⟨hγ₁, hγ₂, hδ₀, hδ₁, hT, hC, hH1, hH3, hH4⟩; intro y hy; rw
    [mem_closedBall_zero_iff]; refine (ContinuousMap.norm_le _ hH5.1.le).mpr fun t ↦
    forall_Icc_of_pos hT (isClosed_le (rescaledMildOp γ δ T C ω₁ ω₂ η y).continuous.norm
    continuous_const) (fun s hs_pos ↦ ?_) t
  have hω := lift_ball (γ := γ) (δ := δ) hT hy
  have hsin : 0 < sExp γ δ := by simpa only [hilferSinExp_def] using hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hm_nn : 0 ≤ ∫ u in Ioc 0 T, m u := setIntegral_nonneg_of_ae_restrict hH4.2.1; rw [H.op_apply
    hy s, rescaledMildVal_of_pos hs_pos, smul_add, smul_add]; refine ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)).trans ((add_le_add (add_le_add ?_ ?_) ?_).trans hH5.2)
  · simpa only [show rExp γ δ = (1 - δ) * (2 - γ) by ring] using hH1.norm_rpow_smul_le hs_pos ω₁
  · exact (norm_rpow_smul_sine_le hγ₁ hγ₂ hδ₀ hC.strongCont hH1 hs_pos ω₂).trans
      ((mul_le_mul_of_nonneg_left s.2.2 (mul_nonneg (div_nonneg hH1.pos.le hsin.le) (norm_nonneg
      ω₂))).trans_eq (by ring))
  · exact (H.norm_conv_le hω ⟨hs_pos, s.2.2⟩).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      hs_pos.le s.2.2 (one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁).le) (mul_nonneg H.propPos.le
      hm_nn)).trans_eq (by ring))
/-- Pointwise Volterra iterate contraction estimate for $\mathfrak{S}^{[n]}$ on $B_r([0, T])$. -/
theorem norm_iterate_rescaledMildOp_sub_le (hH5 : HasRadiusBound γ δ T M r ω₁ ω₂ m) (hH7 :
  HasWeightedLipschitzOnBall γ δ T r k η) {y₁ y₂ : C(Icc 0 T, X)} (hy₁ : y₁ ∈ closedBall 0 r) (hy₂ :
  y₂ ∈ closedBall 0 r) (n : ℕ) (t : Icc 0 T) : ‖((rescaledMildOp γ δ T C ω₁ ω₂ η)^[n] y₁) t -
  ((rescaledMildOp γ δ T C ω₁ ω₂ η)^[n] y₂) t‖ ≤ (T ^ ((1 - δ) * (2 - γ)) * (M * Real.Gamma (γ + δ *
  (2 - γ) - 1) / Real.Gamma γ) * k * Real.Gamma γ) ^ n / Real.Gamma ((n : ℝ) * γ + 1) * (t : ℝ) ^
  ((n : ℝ) * γ) * ‖y₁ - y₂‖ := by
  have H : KM γ δ T M r C m η := ⟨hγ₁, hγ₂, hδ₀, hδ₁, hT, hC, hH1, hH3, hH4⟩; have hM_P :=
    H.propPos; have hk := hH7.1; have hGγ := Real.Gamma_pos_of_pos (zero_lt_one.trans hγ₁)
  let L := T ^ ((1 - δ) * (2 - γ)) * propConst γ δ M * k; have hL_nn : 0 ≤ L := by positivity
  have hmaps := mapsTo_rescaledMildOp_closedBall hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH3 hH4 hH5
  induction n generalizing t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, Nat.cast_zero, zero_mul, zero_add,
      Real.Gamma_one, div_one, Real.rpow_zero, one_mul]; exact ContinuousMap.norm_coe_le_norm (y₁ -
      y₂) t
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; have hz₁ := hmaps.iterate n
      hy₁; have hz₂ := hmaps.iterate n hy₂; have hGn1 : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) * γ + 1)
      := Real.Gamma_pos_of_pos (by positivity); rcases t.2.1.eq_or_lt with ht0 | ht_pos
    · rw [H.op_apply hz₁ t, H.op_apply hz₂ t, rescaledMildVal_of_eq_zero ht0.symm,
        rescaledMildVal_of_eq_zero ht0.symm, sub_self, norm_zero]; have := t.2.1; positivity
    · let C_n := (L * Real.Gamma γ) ^ n / Real.Gamma ((n : ℝ) * γ + 1) * ‖y₁ - y₂‖; have hGn : 0 <
        Real.Gamma ((n : ℝ) * γ + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hCn_nn : 0 ≤ C_n := by positivity
      have hstep := H.norm_op_sub_beta_le (by positivity : 0 < (n : ℝ) * γ + 1) hz₁ hz₂ ht_pos (C₀
        := k * C_n) (ω₁ := ω₁) (ω₂ := ω₂) fun s hs ↦ by
          have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩; rw [add_sub_cancel_right]; exact
            ((norm_eta_sub_le_pointwise_of_weightedLipschitz hT hH7 hz₁ hz₂ hsT).trans
            (mul_le_mul_of_nonneg_left ((ih ⟨s, Ioc_subset_Icc_self hsT⟩).trans_eq
            (by dsimp only [C_n, L])) hk.le)).trans_eq (by ring)
      have ht_pow_le : (t : ℝ) ^ rExp γ δ ≤ T ^ ((1 - δ) * (2 - γ)) := (show (1 - δ) * (2 - γ) =
        rExp γ δ by ring) ▸ Real.rpow_le_rpow ht_pos.le t.2.2 (hilferCompExp_nonneg hγ₂ hδ₁); rw
        [show (n : ℝ) * γ + 1 + γ - 1 = ((n + 1 : ℕ) : ℝ) * γ by push_cast; ring, show (n : ℝ) * γ +
        1 + γ = ((n + 1 : ℕ) : ℝ) * γ + 1 by push_cast; ring] at hstep
      refine (hstep.trans (mul_le_mul_of_nonneg_right ht_pow_le (by positivity))).trans_eq ?_
      dsimp only [C_n, L]; field_simp [hGn.ne', hGn1.ne']; rw [← pow_succ']; ring
/-- Sharp $1$-step Banach contraction of `rescaledMildOp` on $B_r([0, T])$. -/
theorem contractingWith_rescaledMildOp (hH5 : HasRadiusBound γ δ T M r ω₁ ω₂ m) (hH7 :
  HasWeightedLipschitzOnBall γ δ T r k η) (hq : M * Real.Gamma (γ + δ * (2 - γ) - 1) / Real.Gamma (γ
  + 1) * T ^ (2 - δ * (2 - γ)) * k < 1) : ContractingWith ⟨M * Real.Gamma (γ + δ * (2 - γ) - 1) /
  Real.Gamma (γ + 1) * T ^ (2 - δ * (2 - γ)) * k, mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg
  hH1.pos.le (Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀).le) (Real.Gamma_pos_of_pos (add_pos
  (zero_lt_one.trans hγ₁) zero_lt_one)).le) (Real.rpow_nonneg hT.le _)) hH7.1.le⟩
  ((mapsTo_rescaledMildOp_closedBall hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH3 hH4 hH5).restrict (rescaledMildOp
  γ δ T C ω₁ ω₂ η) (closedBall 0 r) (closedBall 0 r)) := by
  have hM := hH1.pos; have hGs := Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀; have hk := hH7.1; have hGγ :=
    Real.Gamma_pos_of_pos (zero_lt_one.trans hγ₁); have hGγ1 := Real.Gamma_pos_of_pos
    (by positivity : 0 < γ + 1); let q := M * Real.Gamma (γ + δ * (2 - γ) - 1) / Real.Gamma (γ + 1)
    * T ^ (2 - δ * (2 - γ)) * k; refine ⟨by exact_mod_cast hq, LipschitzWith.of_dist_le_mul fun y₁
    y₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; change ‖rescaledMildOp γ δ T C
    ω₁ ω₂ η y₁.1 - rescaledMildOp γ δ T C ω₁ ω₂ η y₂.1‖ ≤ q * ‖y₁.1 - y₂.1‖; refine
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have h1 := norm_iterate_rescaledMildOp_sub_le hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH3 hH4 hH5 hH7 y₁.2 y₂.2
    1 t; simp only [Function.iterate_one, pow_one, Nat.cast_one, one_mul] at h1; have hT_pow : T ^
    ((1 - δ) * (2 - γ)) * T ^ γ = T ^ (2 - δ * (2 - γ)) := (by
      rw [← Real.rpow_add hT]; congr 1; ring)
  exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.2.1
    t.2.2 (by positivity)) (by positivity)) (norm_nonneg _))).trans_eq (by
      dsimp only [q]; rw [← hT_pow]; field_simp [hGγ.ne', hGγ1.ne'])
end WithoutH2
section WithH2
variable (hH2 : ContinuousOn (propagatorPCLM γ δ C) (Ioi 0)) (hH3 : IsCaratheodoryNonlinear T η)
  (hH4 : HasMajorantOnWeightedBall γ δ T r m η)
include hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH2 hH3 hH4
/-- Equicontinuity of $\mathfrak{S}(B_r([0, T]))$ on $[0, T]$. -/
theorem equicontinuous_rescaledMildOp_closedBall : Equicontinuous ((↑) : (rescaledMildOp γ δ T C ω₁
  ω₂ η '' closedBall 0 r) → Icc 0 T → X) := by
  have H : KM γ δ T M r C m η := ⟨hγ₁, hγ₂, hδ₀, hδ₁, hT, hC, hH1, hH3, hH4⟩; let f₁ : Icc 0 T → X
    := fun t ↦ if (t : ℝ) = 0 then (Real.Gamma (sExp γ δ))⁻¹ • ω₁ else (t : ℝ) ^ rExp γ δ • (C (t :
    ℝ) ω₁ + associatedSineCLM C (t : ℝ) ω₂); have hf₁ : Continuous f₁ := H.cont_lin ω₁ ω₂; have
    hcomp_nn : 0 ≤ rExp γ δ := (show (1 - δ) * (2 - γ) = rExp γ δ by ring) ▸ hilferCompExp_nonneg
    hγ₂ hδ₁; let w : Icc 0 T → ℝ := fun t ↦ (t : ℝ) ^ rExp γ δ; have hw_cont : Continuous w :=
    continuous_subtype_val.rpow_const fun _ ↦ Or.inr hcomp_nn; let F : C(Icc 0 T, X) → Icc 0 T → X
    := fun y t ↦ ∫ s in (0 : ℝ)..(t : ℝ), propagatorPCLM γ δ C ((t : ℝ) - s) (η s (fromContinuousIcc
    γ δ T y s)); let B_F := propConst γ δ M * T ^ (γ - 1) * ∫ s in Ioc 0 T, m s; have hm_nn : 0 ≤ ∫
    s in Ioc 0 T, m s := setIntegral_nonneg_of_ae_restrict hH4.2.1
  have hF_bdd {y : C(Icc 0 T, X)} (hy : y ∈ closedBall 0 r) (t : Icc 0 T) : ‖F y t‖ ≤ B_F := by
    rcases t.2.1.eq_or_lt with ht0 | ht_pos
    · simpa [F, ← ht0] using mul_nonneg (mul_nonneg H.propPos.le (Real.rpow_nonneg hT.le _)) hm_nn
    · exact (H.norm_int_le (lift_ball hT hy) ⟨ht_pos, t.2.2⟩).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le t.2.2 (by linarith)) H.propPos.le)
        hm_nn)
  intro t₀; obtain ⟨φ, hφ_lim, hφ_bd⟩ := H.exists_conv_modulus hH2 t₀; refine
    equicontinuousAt_of_continuity_modulus (fun t : Icc 0 T ↦ ‖f₁ t - f₁ t₀‖ + |w t - w t₀| * B_F +
    w t₀ * φ t) ?_ _ ?_
  · simpa only [sub_self, norm_zero, abs_zero, zero_mul, mul_zero, add_zero] using ((((hf₁.tendsto
      t₀).sub (tendsto_const_nhds (x := f₁ t₀))).norm).add ((((hw_cont.tendsto t₀).sub
      (tendsto_const_nhds (x := w t₀))).abs).mul_const B_F)).add (hφ_lim.const_mul (w t₀))
  · refine Eventually.of_forall fun t ⟨_, ⟨y, hy, rfl⟩⟩ ↦ ?_
    have heq (s : Icc 0 T) : rescaledMildOp γ δ T C ω₁ ω₂ η y s = f₁ s + w s • F y s := by
      rw [H.op_apply hy s]; by_cases hs0 : (s : ℝ) = 0 <;>
        simp [rescaledMildVal, f₁, w, F, hs0, smul_add]
    change dist (rescaledMildOp γ δ T C ω₁ ω₂ η y t₀) (rescaledMildOp γ δ T C ω₁ ω₂ η y t) ≤ _; rw
      [dist_comm, heq t, heq t₀, dist_eq_norm, show (f₁ t + w t • F y t) - (f₁ t₀ + w t₀ • F y t₀) =
      (f₁ t - f₁ t₀) + (w t - w t₀) • F y t + w t₀ • (F y t - F y t₀) by
        simp [sub_smul, smul_sub]; abel]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (add_le_add
      (add_le_add le_rfl ?_) ?_)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hF_bdd hy t) (by simp)
    · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg t₀.2.1 _)]; exact
        mul_le_mul_of_nonneg_left (hφ_bd t y hy) (Real.rpow_nonneg t₀.2.1 _)
/-- Continuity of `rescaledMildOp` on $B_r([0, T])$. -/
theorem continuousOn_rescaledMildOp_closedBall : ContinuousOn (rescaledMildOp γ δ T C ω₁ ω₂ η)
  (closedBall 0 r) := by
  have H : KM γ δ T M r C m η := ⟨hγ₁, hγ₂, hδ₀, hδ₁, hT, hC, hH1, hH3, hH4⟩; let B_r : Set C(Icc 0
    T, X) := closedBall 0 r; let 𝔖 := rescaledMildOp γ δ T C ω₁ ω₂ η; have hequi : Equicontinuous
    (fun y : B_r ↦ ⇑(𝔖 y.1)) := (equicontinuous_rescaledMildOp_closedBall hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1
    hH2 hH3 hH4 (ω₁ := ω₁) (ω₂ := ω₂) (η := η)).comp fun y : B_r ↦ ⟨𝔖 y.1, mem_image_of_mem 𝔖 y.2⟩;
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]; intro y₀; refine
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr (tendstoUniformlyOn_univ.mp
    ((hequi.equicontinuousOn univ).tendstoUniformlyOn_of_tendsto isCompact_univ fun t _ ↦ ?_))
  dsimp only [Set.domRestrict]; rcases t.2.1.eq_or_lt with ht0 | ht_pos
  · refine tendsto_const_nhds.congr fun y ↦ ?_
    rw [H.op_apply y₀.2 t, H.op_apply y.2 t, rescaledMildVal_of_eq_zero ht0.symm,
      rescaledMildVal_of_eq_zero ht0.symm]
  · have hsub_t : Ioc 0 (t : ℝ) ⊆ Ioc 0 T := Ioc_subset_Ioc_right t.2.2; rw [H.op_apply y₀.2 t,
      rescaledMildVal_of_pos ht_pos, intervalIntegral.integral_of_le ht_pos.le]; exact
      ((tendsto_const_nhds.add (tendsto_integral_filter_of_dominated_convergence (bound := fun s ↦
      (propConst γ δ M * (t : ℝ) ^ (γ - 1)) * m s) (Eventually.of_forall fun y : B_r ↦ (H.intOn
      (lift_ball hT y.2) t.2).1.aestronglyMeasurable) (Eventually.of_forall fun y : B_r ↦ (H.intOn
      (lift_ball hT y.2) t.2).2) ((hH4.1.mono_set hsub_t).const_mul _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; simp only
          [fromContinuousIcc_of_mem _ (hsub_t hs)]; exact (((propagatorPCLM γ δ C ((t : ℝ) -
          s)).continuous.comp ((hH3.1 s (hsub_t hs)).comp ((continuous_const_smul _).comp ((eval_lip
          _).continuous.comp continuous_subtype_val)))).tendsto y₀)))).const_smul
      _).congr fun y ↦ by
        rw [H.op_apply y.2 t, rescaledMildVal_of_pos ht_pos, intervalIntegral.integral_of_le
          ht_pos.le]
end WithH2
end NormedSpacePart
section BanachSpacePart
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {γ δ T M r k : ℝ} {C
  : ℝ → (X →L[ℝ] X)} {ω₁ ω₂ : X} {m : ℝ → ℝ} {η : ℝ → X → X}
private lemma KM.existsUnique_iter (H : KM γ δ T M r C m η) (hH5 : HasRadiusBound γ δ T M r ω₁ ω₂ m)
  {n : ℕ} {q : ℝ≥0} (hcontr : ContractingWith q (((mapsTo_rescaledMildOp_closedBall H.hγ₁ H.hγ₂
  H.hδ₀ H.hδ₁ H.hT H.hC H.hH1 H.hH3 H.hH4 hH5).restrict (rescaledMildOp γ δ T C ω₁ ω₂ η) (closedBall
  0 r) (closedBall 0 r))^[n])) : ∃ ω ∈ hilferWeightedBall γ δ T r, IsSemilinearMildSolution T C
  (associatedSineCLM C) (propagatorPCLM γ δ C) ω₁ ω₂ η ω ∧ ∀ v ∈ hilferWeightedBall γ δ T r,
  IsSemilinearMildSolution T C (associatedSineCLM C) (propagatorPCLM γ δ C) ω₁ ω₂ η v → EqOn v ω
  (Ioc 0 T) := by
  let B_r := closedBall (0 : C(Icc 0 T, X)) r; let f_res := (mapsTo_rescaledMildOp_closedBall H.hγ₁
    H.hγ₂ H.hδ₀ H.hδ₁ H.hT H.hC H.hH1 H.hH3 H.hH4 hH5).restrict (rescaledMildOp γ δ T C ω₁ ω₂ η) B_r
    B_r; have : Nonempty B_r := ⟨⟨0, mem_closedBall_zero_iff.mpr (by simpa using hH5.1.le)⟩⟩; have :
    CompleteSpace B_r := isClosed_closedBall.completeSpace_coe; let yStar := hcontr.fixedPoint
    (f_res^[n]); refine ⟨fromContinuousIcc γ δ T yStar.1, lift_ball H.hT yStar.2,
    (isSemilinearMildSolution_fromContinuousIcc_iff_isFixedPt H.hγ₁ H.hγ₂ H.hδ₀ H.hδ₁ H.hT H.hC
    H.hH1 H.hH3 H.hH4 yStar.2).mp (congr_arg Subtype.val hcontr.isFixedPt_fixedPoint_iterate), fun v
    hv_ball hv_sol ↦ ?_⟩
  obtain ⟨y_v, hyv_Br, hyv_fix, hyv_eq⟩ := exists_fixedPt_rescaledMildOp_of_isSemilinearMildSolution
    H.hγ₁ H.hγ₂ H.hδ₀ H.hδ₁ H.hT H.hC H.hH1 H.hH3 H.hH4 hv_ball hv_sol; exact (congr_arg Subtype.val
    (hcontr.fixedPoint_unique (Function.IsFixedPt.iterate (f := f_res) (x := ⟨y_v, hyv_Br⟩)
    (Subtype.ext hyv_fix.eq) n))) ▸ hyv_eq.symm
variable (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T) (hC :
  IsFractionalCosineFamily γ δ C) (hH1 : HasCosineGrowthBound γ δ M C)
section CompleteWithoutH2
variable (hH3 : IsCaratheodoryNonlinear T η) (hH4 : HasMajorantOnWeightedBall γ δ T r m η)
include hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH3 hH4
/-- Inductive slice Hausdorff noncompactness estimate across Darbo hull iterates $K_n$. -/
theorem mnc_evalSlice_darboIteratedSet_le (hH5 : HasRadiusBound γ δ T M r ω₁ ω₂ m) (hH6 :
  HasMncBound T k η) (n : ℕ) (t : Icc 0 T) : hausdorffNoncompactness (evalSlice (darboIteratedSet
  (closedBall 0 r) (rescaledMildOp γ δ T C ω₁ ω₂ η) n) t) ≤ (4 * k * (M * Real.Gamma (γ + δ * (2 -
  γ) - 1) / Real.Gamma γ)) ^ n * (t : ℝ) ^ ((n : ℝ) * γ) * (Real.Gamma γ) ^ n * Real.Gamma (γ + δ *
  (2 - γ) - 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) * γ + δ * (2 - γ) - 1) * hausdorffNoncompactness
  (closedBall (0 : C(Icc 0 T, X)) r) := by
  have H : KM γ δ T M r C m η := ⟨hγ₁, hγ₂, hδ₀, hδ₁, hT, hC, hH1, hH3, hH4⟩; set M_P := propConst γ
    δ M; let B_r := closedBall (0 : C(Icc 0 T, X)) r; let 𝔖 := rescaledMildOp γ δ T C ω₁ ω₂ η; let K
    := darboIteratedSet B_r 𝔖; have hM_P := H.propPos; have hk_nn := hH6.1; have hGsin :=
    Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀; have hmaps := mapsTo_rescaledMildOp_closedBall hγ₁ hγ₂ hδ₀
    hδ₁ hT hC hH1 hH3 hH4 hH5; have hB_ne : B_r.Nonempty := ⟨0, mem_closedBall_zero_iff.mpr
    (by simpa using hH5.1.le)⟩; have hK_sub := darboIteratedSet_subset isClosed_closedBall
    (convex_closedBall 0 r) hmaps; have hK_ne := nonempty_darboIteratedSet hB_ne 𝔖; have hK_bdd :=
    isBounded_darboIteratedSet isClosed_closedBall (convex_closedBall 0 r) isBounded_closedBall
    hmaps
  induction n generalizing t with
  | zero =>
    simp only [darboIteratedSet_zero, pow_zero, Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul,
      Nat.zero_add, Nat.cast_one]; rw [div_self hGsin.ne', one_mul]; simpa [evalSlice_def] using
      hausdorffNoncompactness_image_le_of_lipschitz (eval_lip t) isBounded_closedBall
  | succ n ih =>
    have hstep₀ := mnc_slice_closure_convexHull_le (isBounded_closedBall.subset ((image_mono (hK_sub
      n)).trans (image_subset_iff.mpr hmaps))) t; rw [← darboIteratedSet_succ] at hstep₀; let p :=
      ((n + 1 : ℕ) : ℝ) * γ + δ * (2 - γ) - 1
    have hp_pos : 0 < p := by
      have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      dsimp [p]; nlinarith [mul_nonneg hδ₀ (sub_pos.mpr hγ₂).le]
    have hGp := Real.Gamma_pos_of_pos hp_pos; have hGp1 := Real.Gamma_pos_of_pos (add_pos hp_pos
      (zero_lt_one.trans hγ₁)); rcases t.2.1.eq_or_lt with ht0 | ht_pos
    · refine (hstep₀.trans ((hausdorffNoncompactness_mono (Q₁ := evalSlice (𝔖 '' K n) t) (Q₂ :=
        {(Real.Gamma (sExp γ δ))⁻¹ • ω₁}) (fun _ ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ h ▸ by
          change 𝔖 z t ∈ _; rw [H.op_apply (hK_sub n hz) t, rescaledMildVal_of_eq_zero ht0.symm]
          rfl) isBounded_singleton).trans_eq (hausdorffNoncompactness_singleton _))).trans ?_
      have := t.2.1; have := hausdorffNoncompactness_nonneg B_r; have : 0 < Real.Gamma (((n + 1 + 1
        : ℕ) : ℝ) * γ + δ * (2 - γ) - 1) := Real.Gamma_pos_of_pos (by
          dsimp [p] at hp_pos; push_cast at hp_pos ⊢; linarith)
      positivity
    · let I_t : C(Icc 0 T, X) → X := fun z ↦ ∫ s in (0 : ℝ)..(t : ℝ), propagatorPCLM γ δ C ((t : ℝ)
        - s) (η s (fromContinuousIcc γ δ T z s)); let c₁ : X := (t : ℝ) ^ rExp γ δ • (C (t : ℝ) ω₁ +
        associatedSineCLM C (t : ℝ) ω₂); let Φ : Set X := I_t '' K n; have hΦ_bdd : IsBounded Φ :=
        (isBounded_closedBall (x := (0 : X)) (r := M_P * (t : ℝ) ^ (γ - 1) * ∫ s in Ioc 0 T, m
        s)).subset fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ mem_closedBall_zero_iff.mpr (H.norm_int_le (lift_ball
        hT (hK_sub n hz)) ⟨ht_pos, t.2.2⟩)
      have heval_z (z) (hz : z ∈ K n) : c₁ +ᵥ (t : ℝ) ^ rExp γ δ • I_t z = 𝔖 z t := by
        rw [vadd_eq_add, H.op_apply (hK_sub n hz) t, rescaledMildVal_of_pos ht_pos, smul_add]
      have hslice_eq : evalSlice (𝔖 '' K n) t = c₁ +ᵥ ((t : ℝ) ^ rExp γ δ • Φ) := by
        ext x; simp only [evalSlice_def, mem_image, mem_vadd_set, mem_smul_set, Φ]; exact ⟨fun ⟨_,
          ⟨z, hz, rfl⟩, h⟩ ↦ ⟨_, ⟨I_t z, ⟨z, hz, rfl⟩, rfl⟩, h ▸ heval_z z hz⟩, fun ⟨_, ⟨_, ⟨z, hz,
          rfl⟩, rfl⟩, h⟩ ↦ ⟨𝔖 z, ⟨z, hz, rfl⟩, h ▸ (heval_z z hz).symm⟩⟩
      obtain ⟨w, hw_sub, hw_mnc⟩ := prop2_9_exists_seq_sharp hΦ_bdd ((hK_ne n).image I_t); choose y
        hy_Kn hy_eq using fun j ↦ hw_sub (mem_range_self j); let u : ℕ → ℝ → X := fun j s ↦
        propagatorPCLM γ δ C ((t : ℝ) - s) (η s (fromContinuousIcc γ δ T (y j) s)); rw [show range w
        = range (fun j ↦ ∫ s in (0 : ℝ)..(t : ℝ), u j s) by
        ext x; simp only [mem_range, u, ← hy_eq]; rfl] at hw_mnc
      let C_n := (4 * k * M_P) ^ n * (Real.Gamma γ) ^ n * Real.Gamma (sExp γ δ) / Real.Gamma p; let
        K_const := M_P * k * C_n * hausdorffNoncompactness B_r; let g : ℝ → ℝ := fun s ↦ K_const *
        (s ^ (p - 1) * ((t : ℝ) - s) ^ (γ - 1)); have hsub_t : Ioc 0 (t : ℝ) ⊆ Ioc 0 T :=
        Ioc_subset_Ioc_right t.2.2;
        have hu_pack := fun j ↦ H.intOn (lift_ball hT (hK_sub n (hy_Kn j))) t.2
      have hmonch : hausdorffNoncompactness (range fun j ↦ ∫ s in (0 : ℝ)..(t : ℝ), u j s) ≤ 2 * ∫ s
        in (0 : ℝ)..(t : ℝ), g s := by
        refine prop2_8_majorant (T := (t : ℝ)) (m := fun s ↦ (M_P * (t : ℝ) ^ (γ - 1)) * m s) (fun j
          ↦ (hu_pack j).1.aestronglyMeasurable) ((hH4.1.mono_set hsub_t).const_mul _) (fun j ↦
          (hu_pack j).2) ⟨ht_pos.le, le_rfl⟩ ((beta_intOn hp_pos (zero_lt_one.trans hγ₁)
          ht_pos.le).const_mul _) ?_
        filter_upwards [ae_Ioo_Ioc, ae_restrict_of_ae_restrict_of_subset hsub_t hH6.2,
          ae_all_iff.mpr fun j ↦ ae_restrict_of_ae_restrict_of_subset hsub_t (hH4.2.2 _ (lift_ball
          hT (hK_sub n (hy_Kn j))))] with s hs hmnc_s hη_s; have hsT : s ∈ Ioc 0 T := ⟨hs.1,
          hs.2.le.trans t.2.2⟩; let s_cc : Icc 0 T := ⟨s, Ioc_subset_Icc_self hsT⟩; let D_s : Set X
          := range fun j ↦ fromContinuousIcc γ δ T (y j) s; have hηD_bdd : IsBounded ((η s) '' D_s)
          := (isBounded_closedBall (x := (0 : X)) (r := m s)).subset fun _ ⟨_, ⟨j, rfl⟩, h⟩ ↦ h ▸
          mem_closedBall_zero_iff.mpr (hη_s j)
        have hslice_bdd : IsBounded (evalSlice (K n) s_cc) :=
          (eval_lip s_cc).isBounded_image (hK_bdd n)
        have hD_sub : D_s ⊆ s ^ (γ + δ * (2 - γ) - 2) • evalSlice (K n) s_cc := by
          rintro _ ⟨j, rfl⟩; dsimp only; rw [fromContinuousIcc_of_mem _ hsT]
          exact ⟨_, ⟨y j, hy_Kn j, rfl⟩, rfl⟩
        have hstep1 : hausdorffNoncompactness (range fun j ↦ u j s) ≤ (M_P * ((t : ℝ) - s) ^ (γ -
          1)) * hausdorffNoncompactness ((η s) '' D_s) := by
          rw [show (range fun j ↦ u j s) = propagatorPCLM γ δ C ((t : ℝ) - s) '' ((η s) '' D_s) by
              ext; simp [u, D_s]]
          exact (hausdorffNoncompactness_image_le_of_lipschitz (propagatorPCLM γ δ C ((t : ℝ) -
            s)).lipschitzWith hηD_bdd).trans (mul_le_mul_of_nonneg_right (norm_propagatorPCLM_le hγ₁
            hγ₂ hδ₀ hδ₁ hC.strongCont hH1 (sub_pos.mpr hs.2)) (hausdorffNoncompactness_nonneg _))
        have hstep3 := (hausdorffNoncompactness_mono hD_sub (hslice_bdd.smul₀ _)).trans_eq (by
          rw [hausdorffNoncompactness_smul _ hslice_bdd,
            Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)])
        have hstep4 : hausdorffNoncompactness (evalSlice (K n) s_cc) ≤ C_n * s ^ ((n : ℝ) * γ) *
          hausdorffNoncompactness B_r := by
          have := ih s_cc; dsimp only [C_n, p, K, B_r, 𝔖]; convert this using 1; ring
        have hexp_s : s ^ (γ + δ * (2 - γ) - 2) * s ^ ((n : ℝ) * γ) = s ^ (p - 1) := (by
            rw [← Real.rpow_add hs.1]; congr 1; dsimp [p]; push_cast; ring)
        exact (hstep1.trans (mul_le_mul_of_nonneg_left ((hmnc_s D_s ((hslice_bdd.smul₀ _).subset
          hD_sub)).trans (mul_le_mul_of_nonneg_left (hstep3.trans (mul_le_mul_of_nonneg_left hstep4
          (Real.rpow_nonneg hs.1.le _))) hk_nn)) (mul_nonneg hM_P.le (Real.rpow_nonneg (sub_pos.mpr
          hs.2).le _)))).trans_eq (by dsimp only [g, K_const]; rw [← hexp_s]; ring)
      have hstep2 : hausdorffNoncompactness (evalSlice (𝔖 '' K n) t) ≤
          (t : ℝ) ^ rExp γ δ * (2 * (2 * ∫ s in (0 : ℝ)..(t : ℝ), g s)) := by
        rw [hslice_eq, hausdorffNoncompactness_vadd, hausdorffNoncompactness_smul _ hΦ_bdd,
          Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]; exact mul_le_mul_of_nonneg_left
          (hw_mnc.trans (mul_le_mul_of_nonneg_left hmonch zero_le_two)) (Real.rpow_nonneg ht_pos.le
          _)
      refine (hstep₀.trans hstep2).trans_eq ?_; dsimp only [g]
      rw [intervalIntegral.integral_const_mul, beta_int hp_pos (zero_lt_one.trans hγ₁) ht_pos]
      trans ((t : ℝ) ^ rExp γ δ * (t : ℝ) ^ (p + γ - 1)) * ((4 * k * M_P) ^ (n + 1) * (Real.Gamma
        γ) ^ (n + 1) * Real.Gamma (sExp γ δ) / Real.Gamma (p + γ) * hausdorffNoncompactness B_r)
      · dsimp only [K_const, C_n]; field_simp [hGp.ne', hGp1.ne']; ring
      · rw [← Real.rpow_add ht_pos, show rExp γ δ + (p + γ - 1) = ((n + 1 : ℕ) : ℝ) * γ by
          dsimp [p]; push_cast; ring,
          show p + γ = ((n + 1 + 1 : ℕ) : ℝ) * γ + δ * (2 - γ) - 1 by dsimp [p]; push_cast; ring]
        dsimp only [M_P, B_r]; ring
/-- **Existence and uniqueness via $1$-step Banach contraction** on $B_r^Y((0, T])$. -/
theorem existsUnique_semilinearMildSolution_of_banach_contraction (hH5 : HasRadiusBound γ δ T M r ω₁
  ω₂ m) (hH7 : HasWeightedLipschitzOnBall γ δ T r k η) (hq : M * Real.Gamma (γ + δ * (2 - γ) - 1) /
  Real.Gamma (γ + 1) * T ^ (2 - δ * (2 - γ)) * k < 1) : ∃ ω ∈ hilferWeightedBall γ δ T r,
  IsSemilinearMildSolution T C (associatedSineCLM C) (propagatorPCLM γ δ C) ω₁ ω₂ η ω ∧ ∀ v ∈
  hilferWeightedBall γ δ T r, IsSemilinearMildSolution T C (associatedSineCLM C) (propagatorPCLM γ δ
  C) ω₁ ω₂ η v → EqOn v ω (Ioc 0 T) := KM.existsUnique_iter ⟨hγ₁, hγ₂, hδ₀, hδ₁, hT, hC, hH1, hH3,
  hH4⟩ hH5 (n := 1) (by
    simpa only [Function.iterate_one] using
      contractingWith_rescaledMildOp hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH3 hH4 hH5 hH7 hq)
/-- **Unconditional Lipschitz existence and uniqueness** on $B_r^Y((0, T])$ for every $k > 0$. -/
theorem existsUnique_semilinearMildSolution_of_lipschitz (hH5 : HasRadiusBound γ δ T M r ω₁ ω₂ m)
  (hH7 : HasWeightedLipschitzOnBall γ δ T r k η) : ∃ ω ∈ hilferWeightedBall γ δ T r,
  IsSemilinearMildSolution T C (associatedSineCLM C) (propagatorPCLM γ δ C) ω₁ ω₂ η ω ∧ ∀ v ∈
  hilferWeightedBall γ δ T r, IsSemilinearMildSolution T C (associatedSineCLM C) (propagatorPCLM γ δ
  C) ω₁ ω₂ η v → EqOn v ω (Ioc 0 T) := by
  have H : KM γ δ T M r C m η := ⟨hγ₁, hγ₂, hδ₀, hδ₁, hT, hC, hH1, hH3, hH4⟩; let B_r := closedBall
    (0 : C(Icc 0 T, X)) r; let 𝔖 := rescaledMildOp γ δ T C ω₁ ω₂ η; let f_res :=
    (mapsTo_rescaledMildOp_closedBall hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH3 hH4 hH5).restrict 𝔖 B_r B_r;
    have hM_P := H.propPos; have hk := hH7.1; have hGγ := Real.Gamma_pos_of_pos (zero_lt_one.trans
    hγ₁); let a := T ^ ((1 - δ) * (2 - γ)) * propConst γ δ M * k * Real.Gamma γ * T ^ γ
  have ha_nn : 0 ≤ a := by positivity
  obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp (tendsto_pow_div_Gamma hγ₁ zero_lt_one ha_nn)).2 1
    zero_lt_one).exists; let q := a ^ n₀ / Real.Gamma ((n₀ : ℝ) * γ + 1); have hGn₀ : 0 < Real.Gamma
    ((n₀ : ℝ) * γ + 1) := Real.Gamma_pos_of_pos (by positivity); have hval_iter (n : ℕ) (y : B_r) :
    (f_res^[n] y).1 = 𝔖^[n] y.1 := (by
      induction n generalizing y <;> simp [f_res, Function.iterate_succ_apply, *])
  refine H.existsUnique_iter hH5 (n := n₀) (q := ⟨q, by positivity⟩) ⟨by exact_mod_cast hn₀,
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hval_iter, hval_iter]; change
    ‖𝔖^[n₀] y₁.1 - 𝔖^[n₀] y₂.1‖ ≤ q * ‖y₁.1 - y₂.1‖; refine (ContinuousMap.norm_le _
    (by positivity)).mpr fun t ↦ (norm_iterate_rescaledMildOp_sub_le hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH3
    hH4 hH5 hH7 y₁.2 y₂.2 n₀ t).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_nat_mul_le_pow hT hγ₁ n₀ t) (by positivity)) (norm_nonneg _)).trans_eq ?_)
  dsimp [q, a, propConst]; rw [mul_pow]; ring
end CompleteWithoutH2
section CompleteWithH2
variable (hH2 : ContinuousOn (propagatorPCLM γ δ C) (Ioi 0)) (hH3 : IsCaratheodoryNonlinear T η)
  (hH4 : HasMajorantOnWeightedBall γ δ T r m η)
include hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH2 hH3 hH4
/-- **Existence of mild solutions under measure-of-noncompactness growth** under `(H1)`–`(H6)`. -/
theorem exists_semilinearMildSolution_of_mnc (hH5 : HasRadiusBound γ δ T M r ω₁ ω₂ m) (hH6 :
  HasMncBound T k η) : ∃ ω ∈ hilferWeightedBall γ δ T r, IsSemilinearMildSolution T C
  (associatedSineCLM C) (propagatorPCLM γ δ C) ω₁ ω₂ η ω := by
  have H : KM γ δ T M r C m η := ⟨hγ₁, hγ₂, hδ₀, hδ₁, hT, hC, hH1, hH3, hH4⟩; let B_r := closedBall
    (0 : C(Icc 0 T, X)) r; let 𝔖 := rescaledMildOp γ δ T C ω₁ ω₂ η; have hM_P := H.propPos; have
    hGsin := Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀; have hGγ := Real.Gamma_pos_of_pos
    (zero_lt_one.trans hγ₁);
    have hB_ne : B_r.Nonempty := ⟨0, mem_closedBall_zero_iff.mpr (by simpa using hH5.1.le)⟩; have
    hmaps := mapsTo_rescaledMildOp_closedBall hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH3 hH4 hH5; have hcont :=
    continuousOn_rescaledMildOp_closedBall hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH2 hH3 hH4 (ω₁ := ω₁) (ω₂ :=
    ω₂) (η := η); have hequi := equicontinuous_rescaledMildOp_closedBall hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1
    hH2 hH3 hH4 (ω₁ := ω₁) (ω₂ := ω₂) (η := η); have hK_sub := darboIteratedSet_subset
    isClosed_closedBall (convex_closedBall 0 r) hmaps; have hK_bdd := isBounded_darboIteratedSet
    isClosed_closedBall (convex_closedBall 0 r) isBounded_closedBall hmaps; let a := 4 * k *
    propConst γ δ M * T ^ γ * Real.Gamma γ
  have ha_nn : 0 ≤ a := by have := hH6.1; positivity
  have hb_pos : 0 < sExp γ δ := by simpa only [hilferSinExp_def] using hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hK_succ_le (n : ℕ) : hausdorffNoncompactness (darboIteratedSet B_r 𝔖 (n + 1)) ≤ a ^ (n + 1) /
    Real.Gamma (((n + 1 : ℕ) : ℝ) * γ + sExp γ δ) * (Real.Gamma (sExp γ δ) * hausdorffNoncompactness
    B_r) := by
    rw [mnc_eq_sSup_evalSlice hT.le (hK_bdd (n + 1)) (equicontinuous_closure_convexHull hequi
      (closure_mono (convexHull_mono (image_mono (hK_sub n)))))]; have : Nonempty (Icc 0 T) := ⟨⟨0,
      left_mem_Icc.mpr hT.le⟩⟩; refine ciSup_le fun t ↦ (mnc_evalSlice_darboIteratedSet_le hγ₁ hγ₂
      hδ₀ hδ₁ hT hC hH1 hH3 hH4 hH5 hH6 (n + 1) t).trans ?_
    rw [show ((n + 1 + 1 : ℕ) : ℝ) * γ + δ * (2 - γ) - 1 = ((n + 1 : ℕ) : ℝ) * γ + sExp γ δ by
      dsimp [sExp]; push_cast; ring]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_nat_mul_le_pow hT hγ₁ (n + 1) t)
      (by have := hH6.1; positivity)) (by positivity)) hGsin.le) (Real.Gamma_pos_of_pos
      (by positivity)).le) (hausdorffNoncompactness_nonneg B_r)).trans_eq ?_
    dsimp [a]; rw [mul_pow, mul_pow]; ring
  obtain ⟨y, hy_Br, hy_fix⟩ := exists_fixedPoint_of_tendsto_hausdorffNoncompactness_darboIteratedSet
    isClosed_closedBall (convex_closedBall 0 r) hB_ne isBounded_closedBall hcont hmaps
    ((tendsto_add_atTop_iff_nat 1).mp (squeeze_zero (fun _ ↦ hausdorffNoncompactness_nonneg _)
    hK_succ_le (by
      simpa only [Function.comp_def, zero_mul] using (((tendsto_pow_div_Gamma hγ₁ hb_pos ha_nn).comp
        (tendsto_add_atTop_nat 1)).mul_const (Real.Gamma (sExp γ δ) *
        hausdorffNoncompactness B_r)))))
  exact ⟨fromContinuousIcc γ δ T y, lift_ball hT hy_Br,
    (isSemilinearMildSolution_fromContinuousIcc_iff_isFixedPt hγ₁ hγ₂ hδ₀ hδ₁ hT hC hH1 hH3 hH4
      hy_Br).mp hy_fix⟩
end CompleteWithH2
end BanachSpacePart
end Papers.arxiv_1907_11470
