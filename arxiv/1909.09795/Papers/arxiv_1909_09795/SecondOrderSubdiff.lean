module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nguyen Quang Huy, Bui Trong Kien, Gue Myung Lee,
and Nguyen Van Tuyen, "Second-order optimality conditions for multiobjective optimization problems
with constraints", arXiv:1909.09795 (v1), https://arxiv.org/abs/1909.09795. Original paper
copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import PaperLib.Optimization.VariationalAnalysis.WeakStarCone
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Second-Order Clarke Subdifferentials and Weak Directional Derivatives

Section 2.1 of `arXiv:1909.09795v1`: Gâteaux-$C^{1,1}$ regularity (`IsGateauxC11On`), Banach-space
Clarke sum rule and weak-$*$ compactness/graph closedness, second-order Clarke subdifferentials
(`clarkeSecondOrderSubdiff`), nonsmooth second-order MVT, and Páles–Zeidan second-order weak
directional derivatives (`secondOrderWeakDirDeriv`).

## Main declarations
- `IsGateauxC11On`, `IsGateauxC11On.hasStrictFDerivAt`, `IsGateauxC11On.of_contDiffOn_two`.
- `isSeqCompact_preimage_closedBall_of_unit`, `isCompact_preimage_toStrongDual_clarkeSubdiff`,
  `mem_clarkeSubdiff_of_tendsto_weakDual`, `clarkeSubdiff_add_subset`.
- `clarkeSecondOrderSubdiff`, `nonempty_clarkeSecondOrderSubdiff`,
  `exists_mem_clarkeSecondOrderSubdiff_isGreatest`,
  `exists_nhds_norm_le_of_mem_clarkeSecondOrderSubdiff`,
  `mem_clarkeSecondOrderSubdiff_of_tendsto_weakDual`,
  `clarkeSecondOrderSubdiff_eq_singleton_of_continuousAt_gateauxDeriv`,
  `clarkeSecondOrderSubdiff_smul_right`, `clarkeSecondOrderSubdiff_add_subset`.
- `planarC11Example`, `clarkeSecondOrderSubdiff_planarC11Example_zero`,
  `exists_mem_Ioo_clarkeSubdiff_deriv_second_order`,
  `exists_mem_openSegment_clarkeSecondOrderSubdiff_eq`.
- `secondOrderWeakDirDeriv`, `nonempty_secondOrderWeakDirDeriv_of_isGateauxC11On`,
  `secondOrderWeakDirDeriv_subset_image_clarkeSecondOrderSubdiff`,
  `nonempty_secondOrderWeakDirDeriv_pi_of_isGateauxC11On`,
  `nonempty_secondOrderWeakDirDeriv_euclideanSpace_of_isGateauxC11On`.

## Source correspondence
Anchored to `main.tex` (`arXiv:1909.09795v1`, Section 2.1):
- `lines 94–95, 113–115`: `IsGateauxC11On`, `IsGateauxC11On.hasStrictFDerivAt`,
  `IsGateauxC11On.fderiv_eq`, `IsGateauxC11On.of_contDiffOn_two`,
  `isSeqCompact_preimage_closedBall_of_unit`, `isCompact_preimage_toStrongDual_clarkeSubdiff`,
  `mem_clarkeSubdiff_of_tendsto_weakDual`, `clarkeSubdiff_add_subset`.
- Definition 2.1 & Proposition 2.2 (`lines 179–246`):
  `clarkeSecondOrderSubdiff`, `nonempty_clarkeSecondOrderSubdiff`,
  `convex_clarkeSecondOrderSubdiff`, `isCompact_preimage_toStrongDual_clarkeSecondOrderSubdiff`,
  `bddAbove_image_clarkeSecondOrderSubdiff_apply`, `exists_mem_clarkeSecondOrderSubdiff_isGreatest`,
  `exists_nhds_norm_le_of_mem_clarkeSecondOrderSubdiff`,
  `mem_clarkeSecondOrderSubdiff_of_tendsto_weakDual`,
  `clarkeSecondOrderSubdiff_eq_singleton_of_hasGateauxDerivAt_flip`,
  `clarkeSecondOrderSubdiff_eq_singleton_of_continuousAt_gateauxDeriv`,
  `clarkeSecondOrderSubdiff_eq_singleton_of_contDiffAt_two`,
  `clarkeSecondOrderSubdiff_smul_right`, `clarkeSecondOrderSubdiff_add_subset`.
- Example 2.3 (`lines 252–279`), Theorem 2.4 & Lemma 2.5 (`lines 284–313`): `planarC11Example`,
  `planarC11Example_eq_half_mul_abs_add_sq`, `isGateauxC11On_planarC11Example`,
  `clarkeSecondOrderSubdiff_planarC11Example_zero`,
  `exists_mem_Ioo_clarkeSubdiff_deriv_second_order`,
  `exists_mem_openSegment_clarkeSecondOrderSubdiff_eq`.
- Proposition 2.6 & Corollary 2.7 (`lines 324–357`):
  `secondOrderWeakDirDeriv`, `mem_secondOrderWeakDirDeriv_iff_exists_seq`,
  `secondOrderWeakDirDeriv_eq_singleton_of_contDiffAt_two`,
  `nonempty_secondOrderWeakDirDeriv_of_isGateauxC11On`,
  `secondOrderWeakDirDeriv_subset_image_clarkeSecondOrderSubdiff`,
  `nonempty_secondOrderWeakDirDeriv_pi_of_isGateauxC11On`, `secondOrderWeakDirDeriv_pi_subset`,
  `pi_secondOrderWeakDirDeriv_subset_pi_clarkeSecondOrderSubdiff`,
  `nonempty_secondOrderWeakDirDeriv_euclideanSpace_of_isGateauxC11On`,
  `secondOrderWeakDirDeriv_euclideanSpace_subset`,
  `euclideanSpace_secondOrderWeakDirDeriv_subset_clarkeSecondOrderSubdiff`.
-/

@[expose] public section
open Filter Set Asymptotics ContinuousLinearMap VariationalAnalysis
open scoped Topology NNReal Pointwise
namespace Papers.arxiv_1909_09795

private lemma locallyLipschitzOn_congr {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {s : Set α} {f g : α → β} (hfg : EqOn f g s) (hf : LocallyLipschitzOn s f) :
    LocallyLipschitzOn s g := fun _ hx ↦ let ⟨K, t, ht, hlip⟩ := hf hx
  ⟨K, t ∩ s, inter_mem ht self_mem_nhdsWithin, fun _ hy _ hz ↦ hfg hy.2 ▸ hfg hz.2 ▸ hlip hy.1 hz.1⟩
private lemma clarkeDirDeriv_congr_nhds {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {g₁ g₂ : X → ℝ} {x : X} (h : g₁ =ᶠ[𝓝 x] g₂) (v : X) :
    clarkeDirDeriv g₁ x v = clarkeDirDeriv g₂ x v := by
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]; refine Filter.limsup_congr ?_
  have hq : Continuous (fun p : X × ℝ ↦ p.1 + p.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have ht : Tendsto (fun p : X × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) :=
    (by simpa using hq.tendsto (x, (0 : ℝ)) : Tendsto _ (𝓝 (x, (0 : ℝ))) (𝓝 x)).mono_left
      ((nhds_prod_eq (x := x) (y := (0 : ℝ))) ▸ Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  filter_upwards [tendsto_fst.eventually h, ht.eventually h] with p hp₁ hp₂
  change g₁ p.1 = g₂ p.1 at hp₁; change g₁ (p.1 + p.2 • v) = g₂ (p.1 + p.2 • v) at hp₂
  rw [hp₁, hp₂]
private lemma clarkeSubdiff_congr_nhds {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {g₁ g₂ : X → ℝ} {x : X} (h : g₁ =ᶠ[𝓝 x] g₂) : clarkeSubdiff g₁ x = clarkeSubdiff g₂ x := by
  ext ξ; simp only [mem_clarkeSubdiff_iff, clarkeDirDeriv_congr_nhds h]
section Seminormed
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
/-- Gâteaux-$C^{1,1}$ regularity on `D`: Gâteaux differentiability with locally Lipschitz `f'`. -/
def IsGateauxC11On (D : Set X) (f : X → ℝ) : Prop :=
  (∀ x ∈ D, GateauxDifferentiableAt ℝ f x) ∧ LocallyLipschitzOn D (gateauxDeriv ℝ f)
theorem isGateauxC11On_def (D : Set X) (f : X → ℝ) : IsGateauxC11On D f ↔
    (∀ x ∈ D, GateauxDifferentiableAt ℝ f x) ∧ LocallyLipschitzOn D (gateauxDeriv ℝ f) := Iff.rfl
@[simp, grind =] theorem isGateauxC11On_iff {D : Set X} {f : X → ℝ} : IsGateauxC11On D f ↔
    (∀ x ∈ D, GateauxDifferentiableAt ℝ f x) ∧ LocallyLipschitzOn D (gateauxDeriv ℝ f) := Iff.rfl

section GateauxC11API
variable {D : Set X} {f : X → ℝ} {x : X}
/-- Pointwise Gâteaux differentiability of an `IsGateauxC11On D f` function on `D`. -/
theorem IsGateauxC11On.gateauxDifferentiableAt (hf : IsGateauxC11On D f) (hx : x ∈ D) :
    GateauxDifferentiableAt ℝ f x := hf.1 x hx
/-- Local Lipschitz continuity of `gateauxDeriv ℝ f` on `D` under `IsGateauxC11On D f`. -/
theorem IsGateauxC11On.locallyLipschitzOn_gateauxDeriv (hf : IsGateauxC11On D f) :
    LocallyLipschitzOn D (gateauxDeriv ℝ f) := hf.2
/-- Monotonicity of `IsGateauxC11On` with respect to domain inclusion. -/
theorem IsGateauxC11On.mono {D₁ : Set X} (hf : IsGateauxC11On D f) (hsub : D₁ ⊆ D) :
    IsGateauxC11On D₁ f := ⟨fun y hy ↦ hf.1 y (hsub hy), hf.2.mono hsub⟩
/-- On open `D`, `IsGateauxC11On D f` makes `z ↦ gateauxDeriv ℝ f z d` locally Lipschitz at `x`. -/
theorem IsGateauxC11On.isLocallyLipschitzAt_gateauxDeriv_apply (hf : IsGateauxC11On D f)
    (hD : IsOpen D) (hx : x ∈ D) (d : X) :
    IsLocallyLipschitzAt (fun z ↦ gateauxDeriv ℝ f z d) x := by
  obtain ⟨K, U, hU, hlip⟩ := hf.2 hx; rw [hD.nhdsWithin_eq hx] at hU
  refine isLocallyLipschitzAt_iff.mpr ⟨(K : ℝ) * ‖d‖, isLocallyLipschitzWithAt_iff.mpr
    ⟨mul_nonneg K.coe_nonneg (norm_nonneg d), U, hU, fun y hy z hz ↦ ?_⟩⟩
  have hdist : ‖gateauxDeriv ℝ f y - gateauxDeriv ℝ f z‖ ≤ (K : ℝ) * ‖y - z‖ := by
    simpa [dist_eq_norm] using hlip.dist_le_mul y hy z hz
  rw [← sub_apply, ← Real.norm_eq_abs]
  exact ((gateauxDeriv ℝ f y - gateauxDeriv ℝ f z).le_opNorm d).trans
    ((mul_le_mul_of_nonneg_right hdist (norm_nonneg d)).trans_eq (by ring))
/-- Every `IsGateauxC11On D f` function on an open `D` is strictly Fréchet differentiable on `D`. -/
theorem IsGateauxC11On.hasStrictFDerivAt (hf : IsGateauxC11On D f) (hD : IsOpen D) (hx : x ∈ D) :
    HasStrictFDerivAt f (gateauxDeriv ℝ f x) x :=
  hasStrictFDerivAt_of_hasGateauxDerivAt_of_continuousAt
    (Filter.Eventually.mono (hD.mem_nhds hx) fun y hy ↦ (hf.1 y hy).hasGateauxDerivAt)
    (hf.2.continuousOn.continuousAt (hD.mem_nhds hx))
/-- At any `x` in an open `D`, `IsGateauxC11On D f` implies `fderiv ℝ f x = gateauxDeriv ℝ f x`. -/
theorem IsGateauxC11On.fderiv_eq (hf : IsGateauxC11On D f) (hD : IsOpen D) (hx : x ∈ D) :
    fderiv ℝ f x = gateauxDeriv ℝ f x := (hf.hasStrictFDerivAt hD hx).hasFDerivAt.fderiv
/-- `IsGateauxC11On D` is closed under addition. -/
theorem IsGateauxC11On.add {g : X → ℝ} (hf : IsGateauxC11On D f) (hg : IsGateauxC11On D g) :
    IsGateauxC11On D (f + g) := ⟨fun y hy ↦ (hf.1 y hy).add (hg.1 y hy),
  locallyLipschitzOn_congr (fun y hy ↦ (gateauxDeriv_add (hf.1 y hy) (hg.1 y hy)).symm)
    (hf.2.add hg.2)⟩
/-- `IsGateauxC11On D` is closed under negation. -/
theorem IsGateauxC11On.neg (hf : IsGateauxC11On D f) : IsGateauxC11On D (-f) :=
  ⟨fun y hy ↦ (hf.1 y hy).neg,
    locallyLipschitzOn_congr (fun y _ ↦ (gateauxDeriv_neg f y).symm) hf.2.neg⟩
/-- `IsGateauxC11On D` is closed under real scalar multiplication. -/
theorem IsGateauxC11On.smul (c : ℝ) (hf : IsGateauxC11On D f) : IsGateauxC11On D (c • f) := by
  refine ⟨fun y hy ↦ (hf.1 y hy).const_smul c, locallyLipschitzOn_congr
    (fun y hy ↦ (gateauxDeriv_const_smul (hf.1 y hy) c).symm) fun y hy ↦ ?_⟩
  obtain ⟨K, U, hU, hlip⟩ := hf.2 hy
  have hc_lip : LipschitzWith ‖c‖₊ (fun L : X →L[ℝ] ℝ ↦ c • L) := LipschitzWith.of_dist_le_mul
    fun L₁ L₂ ↦ by simp only [dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]; exact le_rfl
  exact ⟨‖c‖₊ * K, U, hU, hc_lip.lipschitzOnWith.comp hlip (mapsTo_univ _ _)⟩
end GateauxC11API
/-- Weak-$*$ sequential compactness of the closed unit dual ball scales to arbitrary radii `r`. -/
theorem isSeqCompact_preimage_closedBall_of_unit
    (hB : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1))
    (r : ℝ) : IsSeqCompact
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) r) := by
  have hsc : ∀ {c d : ℝ} {η : WeakDual ℝ X}, 0 ≤ c →
      η ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) d →
      c • η ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) (c * d) :=
    fun hc hη ↦ by
      simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, map_smul, norm_smul,
        Real.norm_of_nonneg hc] at hη ⊢
      exact mul_le_mul_of_nonneg_left hη hc
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · intro u hu; have h0 : ‖WeakDual.toStrongDual (u 0)‖ ≤ r := by
      simpa [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hu 0
    linarith [norm_nonneg (WeakDual.toStrongDual (u 0))]
  · intro u hu; refine ⟨0, by simp, id, strictMono_id, tendsto_const_nhds.congr fun n ↦ ?_⟩
    apply (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)).injective
    have hn : ‖WeakDual.toStrongDual (u n)‖ ≤ 0 := by
      simpa [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hu n
    ext x; change 0 = (WeakDual.toStrongDual (u n)) x
    have hop : |(WeakDual.toStrongDual (u n)) x| ≤ ‖WeakDual.toStrongDual (u n)‖ * ‖x‖ := by
      simpa [Real.norm_eq_abs] using (WeakDual.toStrongDual (u n)).le_opNorm x
    exact (abs_nonpos_iff.mp (hop.trans
      ((mul_le_mul_of_nonneg_right hn (norm_nonneg x)).trans_eq (zero_mul _)))).symm
  · intro u hu; let _ : ContinuousSMul ℝ (WeakDual ℝ X) := WeakDual.instContinuousSMul ℝ
    obtain ⟨η₀, hη₀, φ, hφ_mono, htend⟩ := hB (x := fun n ↦ r⁻¹ • u n) fun n ↦ by
      simpa [inv_mul_cancel₀ hr.ne'] using hsc (inv_nonneg.mpr hr.le) (hu n)
    exact ⟨r • η₀, by simpa using hsc hr.le hη₀, φ, hφ_mono,
      (((continuous_const_smul r).tendsto η₀).comp htend).congr
        fun n ↦ smul_inv_smul₀ hr.ne' (u (φ n))⟩
private lemma isClosed_preimage_toStrongDual_clarkeSubdiff (g : X → ℝ) (x : X) :
    IsClosed (WeakDual.toStrongDual ⁻¹' clarkeSubdiff g x) := by
  have heq : WeakDual.toStrongDual ⁻¹' clarkeSubdiff g x =
      ⋂ v : X, {η : WeakDual ℝ X | ((η v : ℝ) : EReal) ≤ clarkeDirDeriv g x v} := by
    ext η; simp [WeakDual.toStrongDual_apply]
  rw [heq]; exact isClosed_iInter fun v ↦
    isClosed_le (continuous_coe_real_ereal.comp (WeakDual.eval_continuous v)) continuous_const
/-- Under `IsLocallyLipschitzAt g x`, `clarkeSubdiff g x` is weak-$*$ compact in `WeakDual ℝ X`. -/
theorem isCompact_preimage_toStrongDual_clarkeSubdiff {g : X → ℝ} {x : X}
    (hg : IsLocallyLipschitzAt g x) : IsCompact (WeakDual.toStrongDual ⁻¹' clarkeSubdiff g x) := by
  rcases isLocallyLipschitzAt_iff.mp hg with ⟨K, hK⟩
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) K).of_isClosed_subset
    (isClosed_preimage_toStrongDual_clarkeSubdiff g x) fun η hη ↦ ?_
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  exact hK.norm_le_of_mem_clarkeSubdiff hη
/-- Norm-to-weak-$*$ sequential graph closedness of `clarkeSubdiff` under `IsLocallyLipschitzAt`. -/
theorem mem_clarkeSubdiff_of_tendsto_weakDual {g : X → ℝ} {x : X} {xseq : ℕ → X}
    {Lseq : ℕ → X →L[ℝ] ℝ} {L : X →L[ℝ] ℝ} (hg : IsLocallyLipschitzAt g x)
    (hxseq : Tendsto xseq atTop (𝓝 x)) (hLseq : ∀ n, Lseq n ∈ clarkeSubdiff g (xseq n))
    (htend : Tendsto (fun n ↦ StrongDual.toWeakDual (Lseq n)) atTop
      (𝓝 (StrongDual.toWeakDual L))) : L ∈ clarkeSubdiff g x := by
  rcases isLocallyLipschitzAt_iff.mp hg with ⟨K, hK⟩; rw [mem_clarkeSubdiff_iff]; intro v
  rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt
  let c : ℝ := (L v + (clarkeDirDeriv g x v).toReal) / 2
  have hsup_lt : clarkeDirDeriv g x v < (c : EReal) := by
    rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]; dsimp [c]; linarith
  rw [clarkeDirDeriv_def, Filter.limsup_eq] at hsup_lt
  obtain ⟨a, ha_mem, ha_lt⟩ := sInf_lt_iff.mp hsup_lt
  obtain ⟨U, hU_nhds, T, hT_nhds, hUT⟩ := Filter.mem_prod_iff.mp
    ((Set.mem_ofPred_eq.mp ha_mem).mono fun _ hp ↦ hp.trans ha_lt.le)
  have hn_le : ∀ᶠ n in atTop, Lseq n v ≤ c := by
    filter_upwards [hxseq.eventually (interior_mem_nhds.mpr hU_nhds)] with n hn
    have hevt_n := Filter.mem_of_superset
      (Filter.prod_mem_prod (isOpen_interior.mem_nhds hn) hT_nhds)
      fun p hp ↦ hUT ⟨interior_subset hp.1, hp.2⟩
    have hdir_le : clarkeDirDeriv g (xseq n) v ≤ (c : EReal) := by
      rw [clarkeDirDeriv_def]; exact Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ hevt_n
    exact EReal.coe_le_coe_iff.mp (((mem_clarkeSubdiff_iff.mp (hLseq n)) v).trans hdir_le)
  have heval : Tendsto (fun n ↦ Lseq n v) atTop (𝓝 (L v)) :=
    (WeakDual.eval_continuous (𝕜 := ℝ) v).continuousAt.tendsto.comp htend
  have hc_lt : c < L v := by dsimp [c]; linarith
  linarith [le_of_tendsto heval hn_le]
/-- **Clarke subdifferential sum rule**: `∂(g₁ + g₂)(x) ⊆ ∂g₁(x) + ∂g₂(x)`. -/
theorem clarkeSubdiff_add_subset {g₁ g₂ : X → ℝ} {x : X} (hg₁ : IsLocallyLipschitzAt g₁ x)
    (hg₂ : IsLocallyLipschitzAt g₂ x) :
    clarkeSubdiff (g₁ + g₂) x ⊆ clarkeSubdiff g₁ x + clarkeSubdiff g₂ x := by
  intro ξ hξ; by_contra hnot
  have hpre_eq : WeakDual.toStrongDual ⁻¹' (clarkeSubdiff g₁ x + clarkeSubdiff g₂ x) =
      WeakDual.toStrongDual ⁻¹' clarkeSubdiff g₁ x +
        WeakDual.toStrongDual ⁻¹' clarkeSubdiff g₂ x := by
    rw [← LinearEquiv.image_symm_eq_preimage, ← LinearEquiv.image_symm_eq_preimage,
      ← LinearEquiv.image_symm_eq_preimage, Set.image_add]
  have hcomp_sum : IsCompact
      (WeakDual.toStrongDual ⁻¹' (clarkeSubdiff g₁ x + clarkeSubdiff g₂ x)) := hpre_eq ▸
    (isCompact_preimage_toStrongDual_clarkeSubdiff hg₁).add
      (isCompact_preimage_toStrongDual_clarkeSubdiff hg₂)
  have hnot_cl : ξ ∉ weakStarClosure (clarkeSubdiff g₁ x + clarkeSubdiff g₂ x) := by
    rwa [weakStarClosure_eq_self_of_isClosed hcomp_sum.isClosed]
  obtain ⟨v, u, hlt, hgt⟩ := exists_weakStar_sep_of_notMem_weakStarClosure
    ((convex_clarkeSubdiff g₁ x).add (convex_clarkeSubdiff g₂ x)) hnot_cl
  rcases isLocallyLipschitzAt_iff.mp hg₁ with ⟨K₁, hK₁⟩
  rcases isLocallyLipschitzAt_iff.mp hg₂ with ⟨K₂, hK₂⟩
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := hK₁.exists_mem_clarkeSubdiff_apply_eq v
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := hK₂.exists_mem_clarkeSubdiff_apply_eq v
  have hlt_u : ξ₁ v + ξ₂ v < u := by
    simpa using hlt (ξ₁ + ξ₂) (subset_weakStarClosure ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩)
  have hv₁ : ξ₁ v = (clarkeDirDeriv g₁ x v).toReal := by rw [← heq₁, EReal.toReal_coe]
  have hv₂ : ξ₂ v = (clarkeDirDeriv g₂ x v).toReal := by rw [← heq₂, EReal.toReal_coe]
  have hξ_le : ξ v ≤ (clarkeDirDeriv (g₁ + g₂) x v).toReal := EReal.coe_le_coe_iff.mp <|
    ((mem_clarkeSubdiff_iff.mp hξ) v).trans_eq ((hK₁.add hK₂).coe_toReal_clarkeDirDeriv v).symm
  linarith [toReal_clarkeDirDeriv_add_le_add hg₁ hg₂ v]
/-- Second-order Clarke subdifferential `∂²f(x)(d) := ∂(z ↦ f'(z) d)(x)`. -/
noncomputable def clarkeSecondOrderSubdiff (f : X → ℝ) (x d : X) : Set (X →L[ℝ] ℝ) :=
  clarkeSubdiff (fun z ↦ gateauxDeriv ℝ f z d) x
theorem clarkeSecondOrderSubdiff_def (f : X → ℝ) (x d : X) :
    clarkeSecondOrderSubdiff f x d = clarkeSubdiff (fun z ↦ gateauxDeriv ℝ f z d) x := rfl
@[simp, grind =] theorem mem_clarkeSecondOrderSubdiff_iff {f : X → ℝ} {x d : X} {L : X →L[ℝ] ℝ} :
    L ∈ clarkeSecondOrderSubdiff f x d ↔
      ∀ v : X, (L v : EReal) ≤ clarkeDirDeriv (fun z ↦ gateauxDeriv ℝ f z d) x v := Iff.rfl
/-- The second-order Clarke subdifferential `clarkeSecondOrderSubdiff f x d` is convex. -/
theorem convex_clarkeSecondOrderSubdiff (f : X → ℝ) (x d : X) :
    Convex ℝ (clarkeSecondOrderSubdiff f x d) :=
  convex_clarkeSubdiff (fun z ↦ gateauxDeriv ℝ f z d) x
section OpenC11
variable {D : Set X} {f : X → ℝ} {x : X} (hD : IsOpen D) (hf : IsGateauxC11On D f)
include hD hf
/-- Nonemptiness of `clarkeSecondOrderSubdiff f x d` for `IsGateauxC11On D f` on open `D`. -/
theorem nonempty_clarkeSecondOrderSubdiff (hx : x ∈ D) (d : X) :
    (clarkeSecondOrderSubdiff f x d).Nonempty :=
  (hf.isLocallyLipschitzAt_gateauxDeriv_apply hD hx d).nonempty_clarkeSubdiff
/-- Weak-$*$ compactness of `clarkeSecondOrderSubdiff f x d` on open `D`. -/
theorem isCompact_preimage_toStrongDual_clarkeSecondOrderSubdiff (hx : x ∈ D) (d : X) :
    IsCompact (WeakDual.toStrongDual ⁻¹' clarkeSecondOrderSubdiff f x d) :=
  isCompact_preimage_toStrongDual_clarkeSubdiff (hf.isLocallyLipschitzAt_gateauxDeriv_apply hD hx d)
/-- Upper boundedness of `{L v | L ∈ clarkeSecondOrderSubdiff f x d}` for `IsGateauxC11On D f`. -/
theorem bddAbove_image_clarkeSecondOrderSubdiff_apply (hx : x ∈ D) (d v : X) :
    BddAbove ((fun L : X →L[ℝ] ℝ ↦ L v) '' clarkeSecondOrderSubdiff f x d) := by
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_iff.mp (hf.isLocallyLipschitzAt_gateauxDeriv_apply hD hx d)
  refine ⟨K * ‖v‖, ?_⟩; rintro _ ⟨L, hL, rfl⟩
  have hop : |L v| ≤ ‖L‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm v
  exact (le_abs_self (L v)).trans
    (hop.trans (mul_le_mul_of_nonneg_right (hK.norm_le_of_mem_clarkeSubdiff hL) (norm_nonneg v)))
/-- Attainment of `sSup {L v | L ∈ clarkeSecondOrderSubdiff f x d}` for `IsGateauxC11On D f`. -/
theorem exists_mem_clarkeSecondOrderSubdiff_isGreatest (hx : x ∈ D) (d v : X) :
    ∃ L₀ ∈ clarkeSecondOrderSubdiff f x d, (∀ L ∈ clarkeSecondOrderSubdiff f x d, L v ≤ L₀ v) ∧
      L₀ v = sSup ((fun L : X →L[ℝ] ℝ ↦ L v) '' clarkeSecondOrderSubdiff f x d) := by
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_iff.mp (hf.isLocallyLipschitzAt_gateauxDeriv_apply hD hx d)
  obtain ⟨L₀, hL₀, heq⟩ := hK.exists_mem_clarkeSubdiff_apply_eq v
  have hval : L₀ v = (clarkeDirDeriv (fun z ↦ gateauxDeriv ℝ f z d) x v).toReal := by
    rw [← heq, EReal.toReal_coe]
  refine ⟨L₀, hL₀, fun L hL ↦
    EReal.coe_le_coe_iff.mp (((mem_clarkeSecondOrderSubdiff_iff.mp hL) v).trans_eq heq.symm), ?_⟩
  rw [hval, hK.toReal_clarkeDirDeriv_eq_sSup v, clarkeSecondOrderSubdiff_def]
/-- Local boundedness of `y ↦ clarkeSecondOrderSubdiff f y d` near `x ∈ D` on open `D`. -/
theorem exists_nhds_norm_le_of_mem_clarkeSecondOrderSubdiff (hx : x ∈ D) (d : X) :
    ∃ U ∈ 𝓝 x, ∃ C ≥ (0 : ℝ), ∀ y ∈ U, ∀ L ∈ clarkeSecondOrderSubdiff f y d, ‖L‖ ≤ C := by
  obtain ⟨C, hC⟩ := isLocallyLipschitzAt_iff.mp (hf.isLocallyLipschitzAt_gateauxDeriv_apply hD hx d)
  rcases isLocallyLipschitzWithAt_iff.mp hC with ⟨hC0, V, hV, hlip⟩
  exact ⟨interior V, interior_mem_nhds.mpr hV, C, hC0, fun y hy L hL ↦
    (isLocallyLipschitzWithAt_iff.mpr ⟨hC0, V,
      Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset,
      hlip⟩).norm_le_of_mem_clarkeSubdiff hL⟩
/-- Norm-to-weak-$*$ upper semicontinuity of `y ↦ clarkeSecondOrderSubdiff f y d` at `x ∈ D`. -/
theorem mem_clarkeSecondOrderSubdiff_of_tendsto_weakDual {d : X} {xseq : ℕ → X}
    {Lseq : ℕ → X →L[ℝ] ℝ} {L : X →L[ℝ] ℝ} (hx : x ∈ D) (hxseq : Tendsto xseq atTop (𝓝 x))
    (hLseq : ∀ n, Lseq n ∈ clarkeSecondOrderSubdiff f (xseq n) d)
    (htend : Tendsto (fun n ↦ StrongDual.toWeakDual (Lseq n)) atTop
      (𝓝 (StrongDual.toWeakDual L))) : L ∈ clarkeSecondOrderSubdiff f x d :=
  mem_clarkeSubdiff_of_tendsto_weakDual (hf.isLocallyLipschitzAt_gateauxDeriv_apply hD hx d)
    hxseq hLseq htend
/-- Scalar homogeneity in the direction argument of `clarkeSecondOrderSubdiff`. -/
theorem clarkeSecondOrderSubdiff_smul_right (hx : x ∈ D) (s : ℝ) (d : X) :
    clarkeSecondOrderSubdiff f x (s • d) = s • clarkeSecondOrderSubdiff f x d := by
  have hfun : (fun z ↦ gateauxDeriv ℝ f z (s • d)) = s • (fun z ↦ gateauxDeriv ℝ f z d) := by
    ext z; simp [map_smul]
  rw [clarkeSecondOrderSubdiff_def, clarkeSecondOrderSubdiff_def, hfun]
  exact clarkeSubdiff_smul (hf.isLocallyLipschitzAt_gateauxDeriv_apply hD hx d) s
/-- Subadditivity of `clarkeSecondOrderSubdiff` in the function argument on an open set `D`. -/
theorem clarkeSecondOrderSubdiff_add_subset {g : X → ℝ} (hg : IsGateauxC11On D g) (hx : x ∈ D)
    (d : X) : clarkeSecondOrderSubdiff (f + g) x d ⊆
      clarkeSecondOrderSubdiff f x d + clarkeSecondOrderSubdiff g x d := by
  have heq : (fun z ↦ gateauxDeriv ℝ (f + g) z d) =ᶠ[𝓝 x]
      (fun z ↦ gateauxDeriv ℝ f z d) + (fun z ↦ gateauxDeriv ℝ g z d) := by
    filter_upwards [hD.mem_nhds hx] with z hz
    change gateauxDeriv ℝ (fun y ↦ f y + g y) z d = gateauxDeriv ℝ f z d + gateauxDeriv ℝ g z d
    rw [gateauxDeriv_add (hf.1 z hz) (hg.1 z hz), add_apply]
  rw [clarkeSecondOrderSubdiff_def, clarkeSubdiff_congr_nhds heq,
    clarkeSecondOrderSubdiff_def, clarkeSecondOrderSubdiff_def]
  exact clarkeSubdiff_add_subset (hf.isLocallyLipschitzAt_gateauxDeriv_apply hD hx d)
    (hg.isLocallyLipschitzAt_gateauxDeriv_apply hD hx d)
end OpenC11
end Seminormed
section NormedBridges
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- Every `C^2` function on an open set `D` in a real normed space satisfies `IsGateauxC11On D`. -/
theorem IsGateauxC11On.of_contDiffOn_two {D : Set X} {f : X → ℝ} (hD : IsOpen D)
    (hf : ContDiffOn ℝ 2 f D) : IsGateauxC11On D f := by
  have hdiff : ∀ x ∈ D, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.contDiffAt (hD.mem_nhds hx)).differentiableAt (by norm_num)
  refine ⟨fun x hx ↦ (hdiff x hx).gateauxDifferentiableAt,
    locallyLipschitzOn_congr (fun x hx ↦ ((hdiff x hx).gateauxDeriv_eq_fderiv).symm) fun x hx ↦ ?_⟩
  obtain ⟨K, U, hU, hlip⟩ :=
    ((hf.contDiffAt (hD.mem_nhds hx)).fderiv_right (m := 1) le_rfl).exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hlip⟩
/-- Continuous Gâteaux derivative `f''` of `gateauxDeriv ℝ f` gives `{(f'' x).flip d}`. -/
theorem clarkeSecondOrderSubdiff_eq_singleton_of_hasGateauxDerivAt_flip {f : X → ℝ}
    {f'' : X → X →L[ℝ] X →L[ℝ] ℝ} {x : X}
    (hf'' : ∀ᶠ z in 𝓝 x, HasGateauxDerivAt (gateauxDeriv ℝ f) (f'' z) z)
    (hcont : ContinuousAt f'' x) (d : X) : clarkeSecondOrderSubdiff f x d = {(f'' x).flip d} := by
  have heval : HasStrictFDerivAt (fun z ↦ gateauxDeriv ℝ f z d)
      ((ContinuousLinearMap.apply ℝ ℝ d).comp (f'' x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ d).hasStrictFDerivAt.comp x
      (hasStrictFDerivAt_of_hasGateauxDerivAt_of_continuousAt hf'' hcont)
  have hflip : (ContinuousLinearMap.apply ℝ ℝ d).comp (f'' x) = (f'' x).flip d := by ext; rfl
  rw [hflip] at heval; rw [clarkeSecondOrderSubdiff_def, heval.clarkeSubdiff_eq_singleton]
/-- Twice continuous Gâteaux differentiability at `x` gives `∂²f(x)(d) = {f'' x d}`. -/
theorem clarkeSecondOrderSubdiff_eq_singleton_of_continuousAt_gateauxDeriv {f : X → ℝ}
    {f'' : X → X →L[ℝ] X →L[ℝ] ℝ} {x : X} (hf : ∀ᶠ z in 𝓝 x, GateauxDifferentiableAt ℝ f z)
    (hf'' : ∀ᶠ z in 𝓝 x, HasGateauxDerivAt (gateauxDeriv ℝ f) (f'' z) z)
    (hcont : ContinuousAt f'' x) (d : X) : clarkeSecondOrderSubdiff f x d = {f'' x d} := by
  have hflip := clarkeSecondOrderSubdiff_eq_singleton_of_hasGateauxDerivAt_flip hf'' hcont d
  have hbd_evt : ∀ᶠ z in 𝓝 x, ‖f'' z‖ ≤ ‖f'' x‖ + 1 :=
    (hcont.norm.eventually (gt_mem_nhds (lt_add_one ‖f'' x‖))).mono fun _ hz ↦ hz.le
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((hf.and hf'').and hbd_evt)
  have hc11 : IsGateauxC11On (Metric.ball x r) f :=
    ⟨fun z hz ↦ (hball (Metric.mem_ball.mp hz)).1.1, fun _ _ ↦
      ⟨Real.toNNReal (‖f'' x‖ + 1), Metric.ball x r, self_mem_nhdsWithin,
        LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
          rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
          exact (convex_ball x r).norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le hz hy
            (fun w hw ↦ ((hball (Metric.mem_ball.mp
              ((convex_ball x r).segment_subset hz hy hw))).1.2).hasGateauxDerivWithinAt _)
            (fun w hw ↦ (hball (Metric.mem_ball.mp
              ((convex_ball x r).segment_subset hz hy hw))).2)⟩⟩
  have hf_fderiv : ∀ᶠ z in 𝓝 x, HasFDerivAt f (gateauxDeriv ℝ f z) z :=
    Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun z hz ↦
      (hc11.hasStrictFDerivAt Metric.isOpen_ball hz).hasFDerivAt
  have hf''_fderiv := hasFDerivAt_of_hasGateauxDerivAt_of_continuousAt hf'' hcont
  have hsymm : (f'' x).flip d = f'' x d := by
    ext h; exact second_derivative_symmetric_of_eventually hf_fderiv hf''_fderiv h d
  rwa [hsymm] at hflip
/-- For `ContDiffAt ℝ 2 f x`, `clarkeSecondOrderSubdiff f x d = {fderiv ℝ (fderiv ℝ f) x d}`. -/
theorem clarkeSecondOrderSubdiff_eq_singleton_of_contDiffAt_two {f : X → ℝ} {x : X}
    (hf : ContDiffAt ℝ 2 f x) (d : X) :
    clarkeSecondOrderSubdiff f x d = {fderiv ℝ (fderiv ℝ f) x d} := by
  have heq : (fun z ↦ gateauxDeriv ℝ f z d) =ᶠ[𝓝 x] (fun z ↦ fderiv ℝ f z d) := by
    filter_upwards [hf.eventually (by simp)] with z hz
    rw [(hz.differentiableAt (by norm_num)).gateauxDeriv_eq_fderiv]
  have heval : HasStrictFDerivAt (fun z ↦ fderiv ℝ f z d)
      ((ContinuousLinearMap.apply ℝ ℝ d).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ d).hasStrictFDerivAt.comp x
      ((hf.fderiv_right (m := 1) le_rfl).hasStrictFDerivAt_fderiv one_ne_zero)
  have hsymm : (ContinuousLinearMap.apply ℝ ℝ d).comp (fderiv ℝ (fderiv ℝ f) x) =
      fderiv ℝ (fderiv ℝ f) x d := by ext h; exact (hf.isSymmSndFDerivAt (by simp)).eq h d
  rw [hsymm] at heval; rw [clarkeSecondOrderSubdiff_def, clarkeSubdiff_congr_nhds heq,
    heval.clarkeSubdiff_eq_singleton]
end NormedBridges
/-- Planar $C^{1,1}$ example `(∫ s in 0..p 0, |s|) + (p 1) ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarC11Example (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ s in (0 : ℝ)..p 0, |s|) + (p 1) ^ 2
theorem planarC11Example_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarC11Example p = (∫ s in (0 : ℝ)..p 0, |s|) + (p 1) ^ 2 := rfl
/-- Closed-form evaluation `planarC11Example p = (1 / 2) * p 0 * |p 0| + (p 1) ^ 2`. -/
theorem planarC11Example_eq_half_mul_abs_add_sq (p : EuclideanSpace ℝ (Fin 2)) :
    planarC11Example p = (1 / 2 : ℝ) * p 0 * |p 0| + (p 1) ^ 2 := by
  rw [planarC11Example_def]; congr 1; rcases le_or_gt 0 (p 0) with hp | hp
  · rw [intervalIntegral.integral_congr (g := fun s ↦ s) (fun s hs ↦ by
        rw [Set.uIcc_of_le hp] at hs; exact abs_of_nonneg hs.1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2 / 2)
        (f' := fun s : ℝ ↦ s) (fun s _ ↦ by convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring)
        (continuous_id.intervalIntegrable 0 (p 0)), abs_of_nonneg hp]; ring
  · rw [intervalIntegral.integral_congr (g := fun s ↦ -s) (fun s hs ↦ by
        rw [Set.uIcc_of_ge hp.le] at hs; exact abs_of_nonpos hs.2),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -(s ^ 2 / 2))
        (f' := fun s : ℝ ↦ -s) (fun s _ ↦ by
          convert ((hasDerivAt_pow 2 s).div_const 2).neg using 1; ring)
        (continuous_id.neg.intervalIntegrable 0 (p 0)), abs_of_neg hp]; ring
private lemma hasFDerivAt_planarC11Example (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt planarC11Example (|p 0| • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ∫ s in (0 : ℝ)..q 0, |s|)
      (|p 0| • p₀) p := by
    have hd := (intervalIntegral.integral_hasStrictDerivAt_right
      (continuous_abs.intervalIntegrable 0 (p 0)) (continuous_abs.stronglyMeasurableAtFilter _ _)
      continuous_abs.continuousAt).hasDerivAt.comp_hasFDerivAt p p₀.hasFDerivAt
    exact hd.congr_fderiv (by ext; simp [p₀])
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 1) ^ 2) ((2 * p 1) • p₁) p := by
    have hd := (hasDerivAt_pow 2 (p 1)).comp_hasFDerivAt p p₁.hasFDerivAt
    exact hd.congr_fderiv (by ext; simp [p₁])
  exact h0.add h1
/-- `planarC11Example` belongs to `IsGateauxC11On Set.univ`. -/
theorem isGateauxC11On_planarC11Example : IsGateauxC11On Set.univ planarC11Example := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  refine ⟨fun p _ ↦ (hasFDerivAt_planarC11Example p).differentiableAt.gateauxDifferentiableAt, ?_⟩
  have hab : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b
  have hlip0 := (((ContinuousLinearMap.id ℝ ℝ).smulRight p₀).lipschitzWith).comp
    (hab.comp p₀.lipschitzWith)
  have hlip1 := (((2 : ℝ) • p₁).smulRight p₁).lipschitzWith
  refine locallyLipschitzOn_congr (fun p _ ↦ ?_)
    (hlip0.locallyLipschitz.locallyLipschitzOn.add hlip1.locallyLipschitz.locallyLipschitzOn)
  rw [(hasFDerivAt_planarC11Example p).hasGateauxDerivAt.gateauxDeriv]; rfl
/-- Explicit formula for `clarkeSecondOrderSubdiff planarC11Example 0 d`. -/
theorem clarkeSecondOrderSubdiff_planarC11Example_zero (d : EuclideanSpace ℝ (Fin 2)) :
    clarkeSecondOrderSubdiff planarC11Example 0 d =
      {L | ∃ a ∈ Set.Icc (-1 : ℝ) 1, ∀ h, L h = a * d 0 * h 0 + 2 * d 1 * h 1} := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then 1 else 0)
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 1 then 1 else 0)
  let M : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun a ↦
    (a * d 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (2 * d 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hgd : ∀ z, gateauxDeriv ℝ planarC11Example z d = |z 0| * d 0 + 2 * z 1 * d 1 := fun z ↦ by
    rw [(hasFDerivAt_planarC11Example z).hasGateauxDerivAt.gateauxDeriv]; simp
  have hsign_mem : ∀ s : ℝ, s = 1 ∨ s = -1 →
      M s ∈ clarkeSecondOrderSubdiff planarC11Example 0 d := fun s hs ↦ by
    let zseq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (s / ((n : ℝ) + 1)) • e₀
    have hz_tend : Tendsto zseq atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ s * (1 / ((n : ℝ) + 1))) atTop (𝓝 (s * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [zseq, div_eq_mul_inv, mul_zero, zero_smul] using h0.smul_const e₀
    have hmem_n : ∀ n, M s ∈ clarkeSecondOrderSubdiff planarC11Example (zseq n) d := fun n ↦ by
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hz_s : 0 < s * (zseq n) 0 := by
        have hval : s * (zseq n) 0 = ((n : ℝ) + 1)⁻¹ := by
          simp [zseq, e₀, div_eq_mul_inv, ← mul_assoc, hs2]
        rw [hval]; positivity
      have heq_n : (fun z ↦ gateauxDeriv ℝ planarC11Example z d) =ᶠ[𝓝 (zseq n)] M s := by
        filter_upwards [(isOpen_lt continuous_const (continuous_const.mul
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).mem_nhds hz_s] with z hz
        change 0 < s * z 0 at hz; rw [hgd z]
        have habs : |z 0| = s * z 0 := by
          rcases hs with rfl | rfl
          · rw [one_mul] at hz ⊢; exact abs_of_pos hz
          · rw [neg_one_mul, neg_pos] at hz; rw [abs_of_neg hz, neg_one_mul]
        rw [habs]; simp [M]; ring
      rw [clarkeSecondOrderSubdiff_def, clarkeSubdiff_congr_nhds heq_n,
        (M s).hasStrictFDerivAt.clarkeSubdiff_eq_singleton]; rfl
    exact mem_clarkeSecondOrderSubdiff_of_tendsto_weakDual isOpen_univ
      isGateauxC11On_planarC11Example (mem_univ 0) hz_tend hmem_n tendsto_const_nhds
  ext L; rw [Set.mem_ofPred_eq]; refine ⟨fun hL ↦ ?_, ?_⟩
  · have hbound : ∀ h : EuclideanSpace ℝ (Fin 2), L h ≤ |d 0| * |h 0| + 2 * d 1 * h 1 := fun h ↦ by
      have hdir : clarkeDirDeriv (fun z ↦ gateauxDeriv ℝ planarC11Example z d) 0 h ≤
          ((|d 0| * |h 0| + 2 * d 1 * h 1 : ℝ) : EReal) := by
        rw [clarkeDirDeriv_def]; refine Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ ?_
        filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with r hr
        have ht : 0 < r.2 := hr.2
        rw [EReal.coe_le_coe_iff, hgd (r.1 + r.2 • h), hgd r.1, div_le_iff₀ ht]
        have h1_eq : (r.1 + r.2 • h) 1 = r.1 1 + r.2 * h 1 := rfl
        have h0_le : |(|((r.1 + r.2 • h) 0)| - |r.1 0|)| ≤ |h 0| * r.2 :=
          (abs_abs_sub_abs_le_abs_sub _ _).trans_eq <| by
            change |r.1 0 + r.2 * h 0 - r.1 0| = |h 0| * r.2
            rw [add_sub_cancel_left, abs_mul, abs_of_pos ht, mul_comm]
        have hprod := (le_abs_self ((|((r.1 + r.2 • h) 0)| - |r.1 0|) * d 0)).trans
          ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right h0_le (abs_nonneg _)))
        rw [h1_eq]; nlinarith
      exact EReal.coe_le_coe_iff.mp (((mem_clarkeSecondOrderSubdiff_iff.mp hL) h).trans hdir)
    have hLe₁ : L e₁ = 2 * d 1 := by
      have hp := hbound e₁; have hn := hbound (-e₁); simp [e₁] at hp hn; linarith
    have hLe₀_abs : |L e₀| ≤ |d 0| := by
      rw [abs_le]; refine ⟨?_, ?_⟩
      · have hn := hbound (-e₀); simp [e₀] at hn; linarith
      · have hp := hbound e₀; simp [e₀] at hp; linarith
    obtain ⟨a, ha_mem, ha_eq⟩ : ∃ a ∈ Set.Icc (-1 : ℝ) 1, L e₀ = a * d 0 := by
      by_cases hd0 : d 0 = 0
      · rw [hd0, abs_zero] at hLe₀_abs
        exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [hd0, abs_nonpos_iff.mp hLe₀_abs]⟩
      · exact ⟨L e₀ / d 0, abs_le.mp (by rwa [abs_div, div_le_one (abs_pos.mpr hd0)]),
          (div_mul_cancel₀ _ hd0).symm⟩
    refine ⟨a, ha_mem, fun h ↦ ?_⟩
    have hdecomp : h = h 0 • e₀ + h 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, ha_eq, hLe₁, smul_eq_mul, smul_eq_mul]; ring
  · rintro ⟨a, ⟨ha_lo, ha_hi⟩, hL⟩
    have hLa : L = ((1 + a) / 2) • M 1 + ((1 - a) / 2) • M (-1) := by
      ext h; rw [hL h]
      simp only [M, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
    rw [hLa]; exact convex_clarkeSecondOrderSubdiff planarC11Example 0 d (hsign_mem 1 (Or.inl rfl))
      (hsign_mem (-1) (Or.inr rfl)) (by linarith) (by linarith) (by ring)
/-- One-dimensional $C^{1,1}$ Clarke second-order remainder on `[0, 1] ⊆ I`. -/
theorem exists_mem_Ioo_clarkeSubdiff_deriv_second_order {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hsub : Set.Icc (0 : ℝ) 1 ⊆ I) (hφ : IsGateauxC11On I φ) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ ξ ∈ clarkeSubdiff (deriv φ) t₀,
      φ 1 - φ 0 - deriv φ 0 = (1 / 2 : ℝ) * ξ 1 := by
  have h0I : (0 : ℝ) ∈ I := hsub ⟨le_rfl, zero_le_one⟩
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hI 0 h0I
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hI 1 (hsub ⟨zero_le_one, le_rfl⟩)
  let δ : ℝ := min δ₀ δ₁ / 2; have hδ_pos : 0 < δ := half_pos (lt_min hδ₀ hδ₁)
  have hJ_sub : Set.Icc (-δ) (1 + δ) ⊆ I := fun u hu ↦ by
    by_cases hu0 : u < 0
    · refine hball₀ ?_; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hu0]
      have hu_lo : -δ ≤ u := hu.1; dsimp [δ] at hu_lo; linarith [min_le_left δ₀ δ₁]
    · by_cases hu1 : u ≤ 1
      · exact hsub ⟨not_lt.mp hu0, hu1⟩
      · refine hball₁ ?_; push Not at hu1
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu1)]
        have hu_hi : u ≤ 1 + δ := hu.2; dsimp [δ] at hu_hi; linarith [min_le_right δ₀ δ₁]
  let clamp : ℝ → ℝ := fun s ↦ max (-δ) (min (1 + δ) s)
  have hclamp_mem : ∀ s, clamp s ∈ Set.Icc (-δ) (1 + δ) := fun s ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_id : ∀ s ∈ Set.Icc (-δ) (1 + δ), clamp s = s := fun s hs ↦ by
    dsimp [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hclamp_lip : LipschitzWith 1 clamp := (LipschitzWith.id.const_min (1 + δ)).const_max (-δ)
  obtain ⟨K, hK_lip⟩ := (hφ.2.mono hJ_sub).exists_lipschitzOnWith_of_compact isCompact_Icc
  let g_ext : ℝ → ℝ := fun s ↦ gateauxDeriv ℝ φ (clamp s) 1
  have hg_ext_lip : LipschitzWith (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).lipschitzWith |>
      fun _ ↦ ‖ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)‖₊) * K * 1) g_ext :=
    lipschitzOnWith_univ.mp <| ((ContinuousLinearMap.apply ℝ ℝ
      (1 : ℝ)).lipschitzWith.lipschitzOnWith.comp hK_lip (mapsTo_univ _ _)).comp
        hclamp_lip.lipschitzOnWith fun s _ ↦ hclamp_mem s
  let f_ext : ℝ → ℝ := fun s ↦ φ 0 + ∫ u in (0 : ℝ)..s, g_ext u
  have hf_ext_deriv : ∀ s, HasDerivAt f_ext (g_ext s) s := fun s ↦ by
    simpa [f_ext] using (intervalIntegral.integral_hasStrictDerivAt_right
      (hg_ext_lip.continuous.intervalIntegrable 0 s)
      (hg_ext_lip.continuous.stronglyMeasurableAtFilter _ _)
      hg_ext_lip.continuous.continuousAt).hasDerivAt.const_add (φ 0)
  have hφ_deriv_I : ∀ s ∈ I, HasDerivAt φ (gateauxDeriv ℝ φ s 1) s := fun s hs ↦ by
    simpa using (hφ.hasStrictFDerivAt hI hs).hasFDerivAt.hasDerivAt
  have hf_ext_one : f_ext 1 = φ 1 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ) (f' := g_ext)
      (fun u hu ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hu
        have huJ : u ∈ Set.Icc (-δ) (1 + δ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [show g_ext u = gateauxDeriv ℝ φ u 1 by dsimp [g_ext]; rw [hclamp_id u huJ]]
        exact hφ_deriv_I u (hJ_sub huJ)) (hg_ext_lip.continuous.intervalIntegrable 0 1)
    dsimp [f_ext]; linarith
  obtain ⟨t₀, ht₀_seg, ξ, hξ_mem, hrem⟩ := exists_clarkeSubdiff_second_order_remainder hf_ext_deriv
    (fun _ _ ↦ isLocallyLipschitzAt_iff.mpr ⟨_,
      isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
        ⟨Set.univ, univ_mem, hg_ext_lip.lipschitzOnWith⟩⟩) (by norm_num : (1 : ℝ) ≠ 0)
  have ht₀_ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 := by rwa [openSegment_eq_Ioo zero_lt_one] at ht₀_seg
  have hnhds_eq : g_ext =ᶠ[𝓝 t₀] deriv φ := by
    filter_upwards [Ioo_mem_nhds (by linarith [ht₀_ioo.1] : -δ < t₀)
      (by linarith [ht₀_ioo.2] : t₀ < 1 + δ)] with s hs
    have hsJ : s ∈ Set.Icc (-δ) (1 + δ) := ⟨hs.1.le, hs.2.le⟩
    dsimp [g_ext]; rw [hclamp_id s hsJ, (hφ_deriv_I s (hJ_sub hsJ)).deriv]
  rw [clarkeSubdiff_congr_nhds hnhds_eq] at hξ_mem
  have hg_ext_zero : g_ext 0 = deriv φ 0 := by
    dsimp [g_ext]; rw [hclamp_id 0 ⟨by linarith, by linarith⟩, (hφ_deriv_I 0 h0I).deriv]
  have hf_ext_zero : f_ext 0 = φ 0 := by simp [f_ext]
  refine ⟨t₀, ht₀_ioo, ξ, hξ_mem, ?_⟩; rw [hf_ext_one, hf_ext_zero, hg_ext_zero] at hrem; linarith
/-- **Second-order nonsmooth mean value theorem** along `segment ℝ a b ⊆ D`. -/
theorem exists_mem_openSegment_clarkeSecondOrderSubdiff_eq {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {D : Set X} {f : X → ℝ} (hD : IsOpen D)
    (hf : IsGateauxC11On D f) {a b : X} (ha : a ∈ D) (hb : b ∈ D) (hseg : segment ℝ a b ⊆ D) :
    ∃ ξ ∈ openSegment ℝ a b, ∃ L ∈ clarkeSecondOrderSubdiff f ξ (b - a),
      f b - f a - gateauxDeriv ℝ f a (b - a) = (1 / 2 : ℝ) * L (b - a) := by
  let h : X := b - a; let γ : ℝ → X := fun t ↦ a + t • h
  have hγ_lip : LipschitzWith ‖h‖₊ γ := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [dist_eq_norm, Real.dist_eq]; change ‖(a + t₁ • h) - (a + t₂ • h)‖ ≤ ↑‖h‖₊ * |t₁ - t₂|
    rw [show (a + t₁ • h) - (a + t₂ • h) = (t₁ - t₂) • h by rw [sub_smul]; abel,
      norm_smul, Real.norm_eq_abs, coe_nnNorm, mul_comm]
  have hγ_cont : Continuous γ := hγ_lip.continuous
  let I : Set ℝ := γ ⁻¹' D; have hI_open : IsOpen I := hD.preimage hγ_cont
  have hI_sub : Set.Icc (0 : ℝ) 1 ⊆ I := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [I, γ] using ha
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa [I, γ, h] using hb
      · exact hseg (by rw [segment_eq_image']; exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩)
  let φ : ℝ → ℝ := fun t ↦ f (γ t)
  have hφ_deriv : ∀ t ∈ I, HasDerivAt φ (gateauxDeriv ℝ f (γ t) h) t := fun t ht ↦ by
    have hline : HasDerivAt (fun u : ℝ ↦ f (γ t + u • h)) (gateauxDeriv ℝ f (γ t) h) 0 :=
      (hf.1 (γ t) ht).hasGateauxDerivAt h
    have hshift : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    refine ((HasDerivAt.scomp_of_eq t hline hshift (sub_self t).symm).congr_deriv
      (one_smul ℝ _)).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
    dsimp [φ, γ, Function.comp_def]; congr 1; rw [sub_smul]; abel
  have hφ_c11 : IsGateauxC11On I φ := by
    refine ⟨fun t ht ↦ (hφ_deriv t ht).differentiableAt.gateauxDifferentiableAt, ?_⟩
    let evL := (ContinuousLinearMap.apply ℝ ℝ h).smulRight (ContinuousLinearMap.id ℝ ℝ)
    refine locallyLipschitzOn_congr (f := fun t ↦ evL (gateauxDeriv ℝ f (γ t)))
      (fun t ht ↦ ?_) fun t ht ↦ ?_
    · symm; rw [(hφ_deriv t ht).differentiableAt.gateauxDeriv_eq_fderiv,
        (hφ_deriv t ht).hasFDerivAt.fderiv]; ext; simp [evL]
    · obtain ⟨K, U, hU, hlip⟩ := hf.2 ht; rw [hD.nhdsWithin_eq ht] at hU
      exact ⟨‖evL‖₊ * (K * ‖h‖₊), γ ⁻¹' U, nhdsWithin_le_nhds (hγ_cont.continuousAt hU),
        evL.lipschitzWith.lipschitzOnWith.comp
          (hlip.comp hγ_lip.lipschitzOnWith (mapsTo_preimage γ U)) (mapsTo_univ _ _)⟩
  obtain ⟨t₀, ht₀_ioo, ξ₀, hξ₀_mem, hrem⟩ :=
    exists_mem_Ioo_clarkeSubdiff_deriv_second_order hI_open hI_sub hφ_c11
  let z₀ : X := γ t₀; let ψ : X → ℝ := fun z ↦ gateauxDeriv ℝ f z h
  have hz₀_open : z₀ ∈ openSegment ℝ a b := by rw [openSegment_eq_image']; exact ⟨t₀, ht₀_ioo, rfl⟩
  have ht₀_I : t₀ ∈ I := hI_sub ⟨ht₀_ioo.1.le, ht₀_ioo.2.le⟩
  rw [clarkeSubdiff_congr_nhds (Filter.Eventually.mono (hI_open.mem_nhds ht₀_I)
    fun t ht ↦ (hφ_deriv t ht).deriv)] at hξ₀_mem
  have hdir_le : ∀ s : ℝ, clarkeDirDeriv (fun t ↦ ψ (γ t)) t₀ s ≤
      clarkeDirDeriv ψ z₀ (s • h) := fun s ↦ by
    have htend : Tendsto (fun p : ℝ × ℝ ↦ (γ p.1, p.2))
        (𝓝 t₀ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ)) :=
      (hγ_cont.continuousAt.tendsto.comp tendsto_fst).prodMk tendsto_snd
    have hcomp : Filter.limsup (fun p : ℝ × ℝ ↦ (((ψ (γ p.1 + p.2 • (s • h)) - ψ (γ p.1)) / p.2 :
        ℝ) : EReal)) (𝓝 t₀ ×ˢ 𝓝[>] (0 : ℝ)) ≤ clarkeDirDeriv ψ z₀ (s • h) := by
      rw [clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun _ ha ↦ htend.eventually ha
    rw [clarkeDirDeriv_def]; refine le_of_eq_of_le ?_ hcomp
    congr 1; ext p; rw [show γ (p.1 + p.2 • s) = γ p.1 + p.2 • (s • h) by
      dsimp [γ]; rw [add_smul, mul_smul, add_assoc]]
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_iff.mp
    (hf.isLocallyLipschitzAt_gateauxDeriv_apply hD ht₀_I h)
  obtain ⟨Lpos, hLpos, heq_pos⟩ := hK.exists_mem_clarkeSubdiff_apply_eq h
  obtain ⟨Lneg, hLneg, heq_neg⟩ := hK.exists_mem_clarkeSubdiff_apply_eq (-h)
  have hle_pos : ξ₀ 1 ≤ Lpos h := EReal.coe_le_coe_iff.mp <| ((mem_clarkeSubdiff_iff.mp hξ₀_mem)
    1).trans ((hdir_le 1).trans_eq (by simpa using heq_pos.symm))
  have hle_neg : Lneg h ≤ ξ₀ 1 := by
    have h1 := ((mem_clarkeSubdiff_iff.mp hξ₀_mem) (-1)).trans
      (by simpa [neg_one_smul] using hdir_le (-1))
    rw [← heq_neg] at h1; have hm := EReal.coe_le_coe_iff.mp h1; simp only [map_neg] at hm; linarith
  obtain ⟨L, hL_mem, hL_val⟩ : ∃ L ∈ clarkeSecondOrderSubdiff f z₀ h, L h = ξ₀ 1 := by
    rcases eq_or_lt_of_le (hle_neg.trans hle_pos) with heq_LH | hlt_LH
    · exact ⟨Lneg, hLneg, le_antisymm hle_neg (heq_LH ▸ hle_pos)⟩
    · let θ : ℝ := (ξ₀ 1 - Lneg h) / (Lpos h - Lneg h)
      have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hle_neg) (sub_pos.mpr hlt_LH).le
      have hθ₁ : 0 ≤ 1 - θ := by
        dsimp [θ]; rw [one_sub_div (sub_pos.mpr hlt_LH).ne',
          show Lpos h - Lneg h - (ξ₀ 1 - Lneg h) = Lpos h - ξ₀ 1 by ring]
        exact div_nonneg (sub_nonneg.mpr hle_pos) (sub_pos.mpr hlt_LH).le
      refine ⟨θ • Lpos + (1 - θ) • Lneg,
        convex_clarkeSecondOrderSubdiff f z₀ h hLpos hLneg hθ₀ hθ₁ (add_sub_cancel θ 1), ?_⟩
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hne : Lpos h - Lneg h ≠ 0 := (sub_pos.mpr hlt_LH).ne'; dsimp [θ]; field_simp [hne]; ring
  refine ⟨z₀, hz₀_open, L, hL_mem, ?_⟩; have hφ1 : φ 1 = f b := by simp [φ, γ, h]
  have hφ0 : φ 0 = f a := by simp [φ, γ]
  have hdφ0 : deriv φ 0 = gateauxDeriv ℝ f a h := by
    simpa [γ] using (hφ_deriv 0 (by simpa [I, γ] using ha)).deriv
  rw [hφ1, hφ0, hdφ0, ← hL_val] at hrem; exact hrem
section SecondOrderWeakDirDerivSeminormed
variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Páles–Zeidan second-order weak directional derivative `H''(x; d)` of `H : X → Y`. -/
def secondOrderWeakDirDeriv (H : X → Y) (x d : X) : Set Y := {y : Y | Filter.liminf
  (fun ε : ℝ ↦ ((‖y - (2 / ε ^ 2) • (H (x + ε • d) - H x - ε • fderiv ℝ H x d)‖ : ℝ) : EReal))
  (𝓝[>] (0 : ℝ)) = 0}
theorem secondOrderWeakDirDeriv_def (H : X → Y) (x d : X) : secondOrderWeakDirDeriv H x d =
  {y : Y | Filter.liminf
    (fun ε : ℝ ↦ ((‖y - (2 / ε ^ 2) • (H (x + ε • d) - H x - ε • fderiv ℝ H x d)‖ : ℝ) : EReal))
    (𝓝[>] (0 : ℝ)) = 0} := rfl
@[simp, grind =] theorem mem_secondOrderWeakDirDeriv_iff {H : X → Y} {x d : X} {y : Y} :
    y ∈ secondOrderWeakDirDeriv H x d ↔ Filter.liminf
      (fun ε : ℝ ↦ ((‖y - (2 / ε ^ 2) • (H (x + ε • d) - H x - ε • fderiv ℝ H x d)‖ : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) = 0 := Iff.rfl
/-- Sequential Painlevé–Kuratowski characterization of `secondOrderWeakDirDeriv`. -/
theorem mem_secondOrderWeakDirDeriv_iff_exists_seq {H : X → Y} {x d : X} {y : Y} :
    y ∈ secondOrderWeakDirDeriv H x d ↔ ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (2 / (ε n) ^ 2) • (H (x + ε n • d) - H x - ε n • fderiv ℝ H x d))
        atTop (𝓝 y) := by
  let Q : ℝ → Y := fun r ↦ (2 / r ^ 2) • (H (x + r • d) - H x - r • fderiv ℝ H x d)
  let u : ℝ → EReal := fun r ↦ ((‖y - Q r‖ : ℝ) : EReal)
  change Filter.liminf u (𝓝[>] (0 : ℝ)) = 0 ↔
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto (fun n ↦ Q (ε n)) atTop (𝓝 y)
  refine ⟨fun hlim ↦ ?_, ?_⟩
  · have hex : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 / ((n : ℝ) + 1) ∧
        ‖y - Q r‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
      let δ : ℝ := 1 / ((n : ℝ) + 1); have hδ : 0 < δ := by positivity
      have hfreq : ∃ᶠ r in 𝓝[>] (0 : ℝ), u r < (δ : EReal) := by
        by_contra hnot; rw [Filter.not_frequently] at hnot; push Not at hnot
        have hle : (δ : EReal) ≤ Filter.liminf u (𝓝[>] (0 : ℝ)) := by
          rw [Filter.liminf_eq]; exact le_sSup (Set.mem_ofPred_eq.mpr hnot)
        rw [hlim] at hle; exact not_lt_of_ge hle (EReal.coe_pos.mpr hδ)
      obtain ⟨r, hr_lt, ⟨hr_pos, hr_hi⟩⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hδ)).exists
      exact ⟨r, hr_pos, hr_hi, EReal.coe_lt_coe_iff.mp hr_lt⟩
    choose ε hε_pos hε_lt hQ_lt using hex
    exact ⟨ε, hε_pos, squeeze_zero (fun n ↦ (hε_pos n).le) (fun n ↦ (hε_lt n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat,
      tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_sub_rev y (Q (ε n)) ▸ (hQ_lt n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  · rintro ⟨ε, hε_pos, hε0, hQ⟩
    have hlim_nonneg : (0 : EReal) ≤ Filter.liminf u (𝓝[>] (0 : ℝ)) := by
      rw [Filter.liminf_eq]; exact le_sSup (Set.mem_ofPred_eq.mpr
        (Eventually.of_forall fun _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _)))
    refine le_antisymm ?_ hlim_nonneg; by_contra hgt; push Not at hgt; rw [Filter.liminf_eq] at hgt
    obtain ⟨a, ha_evt, ha_pos⟩ := lt_sSup_iff.mp hgt
    obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ (δ : EReal) ≤ a := by
      induction a with
      | bot => exact False.elim (not_lt_bot ha_pos)
      | top => exact ⟨1, zero_lt_one, le_top⟩
      | coe r => exact ⟨r, EReal.coe_pos.mp ha_pos, le_rfl⟩
    have hε_gt : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hε0, Eventually.of_forall hε_pos⟩
    have hbd : ∀ᶠ n in atTop, δ ≤ ‖Q (ε n) - y‖ :=
      (hε_gt.eventually (Set.mem_ofPred_eq.mp ha_evt)).mono fun n hn ↦ by
        rw [norm_sub_rev]; exact EReal.coe_le_coe_iff.mp (hδ_le.trans hn)
    linarith [ge_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mp hQ) hbd]
end SecondOrderWeakDirDerivSeminormed
/-- At direction `0`, `secondOrderWeakDirDeriv H x 0 = {0}` whenever `Y` is a normed space. -/
@[simp] theorem secondOrderWeakDirDeriv_zero_right {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : X → Y) (x : X) : secondOrderWeakDirDeriv H x 0 = {0} := by
  ext y; rw [mem_secondOrderWeakDirDeriv_iff, Set.mem_singleton_iff]
  simp only [smul_zero, add_zero, sub_self, map_zero, sub_zero]
  rw [Filter.liminf_const, EReal.coe_eq_zero, norm_eq_zero]
section ComparisonNormed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private lemma image_secondOrderWeakDirDeriv_subset {Y₁ Y₂ : Type*}
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (e : Y₁ ≃L[ℝ] Y₂) (H : X → Y₁) (x d : X) :
    e '' secondOrderWeakDirDeriv H x d ⊆ secondOrderWeakDirDeriv (fun z ↦ e (H z)) x d := by
  have hfderiv : fderiv ℝ (fun z ↦ e (H z)) x d = e (fderiv ℝ H x d) := by
    by_cases hdiff : DifferentiableAt ℝ H x
    · have hc := (e : Y₁ →L[ℝ] Y₂).hasFDerivAt.comp x hdiff.hasFDerivAt
      rw [show (fun z ↦ e (H z)) = (e : Y₁ →L[ℝ] Y₂) ∘ H from rfl, hc.fderiv]; rfl
    · have hndiff : ¬ DifferentiableAt ℝ (fun z ↦ e (H z)) x := fun hcomp ↦ hdiff
        (by simpa [Function.comp_def] using ((e.symm : Y₂ →L[ℝ] Y₁).differentiableAt.comp x hcomp))
      simp [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hndiff]
  rintro _ ⟨y₁, hy₁, rfl⟩
  obtain ⟨ε, hε_pos, hε0, htend⟩ := mem_secondOrderWeakDirDeriv_iff_exists_seq.mp hy₁
  refine mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr
    ⟨ε, hε_pos, hε0, ((e : Y₁ →L[ℝ] Y₂).continuous.tendsto y₁ |>.comp htend).congr fun n ↦ ?_⟩
  dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe]
  rw [hfderiv, map_smul, map_sub, map_sub, map_smul]
/-- Post-composing `H : X → Y₁` with `e : Y₁ ≃L[ℝ] Y₂` maps `secondOrderWeakDirDeriv` by `e`. -/
theorem secondOrderWeakDirDeriv_comp_continuousLinearEquiv
    {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] (e : Y₁ ≃L[ℝ] Y₂) (H : X → Y₁) (x d : X) :
    secondOrderWeakDirDeriv (fun z ↦ e (H z)) x d = e '' secondOrderWeakDirDeriv H x d := by
  refine Subset.antisymm (fun y₂ hy₂ ↦ ?_) (image_secondOrderWeakDirDeriv_subset e H x d)
  have hmem := image_secondOrderWeakDirDeriv_subset e.symm (fun z ↦ e (H z)) x d ⟨y₂, hy₂, rfl⟩
  simp only [e.symm_apply_apply] at hmem; exact ⟨e.symm y₂, hmem, e.apply_symm_apply y₂⟩
/-- For `ContDiffAt ℝ 2 H x`, `secondOrderWeakDirDeriv H x d = {fderiv ℝ (fderiv ℝ H) x d d}`. -/
theorem secondOrderWeakDirDeriv_eq_singleton_of_contDiffAt_two {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : X → Y} {x : X} (hH : ContDiffAt ℝ 2 H x)
    (d : X) : secondOrderWeakDirDeriv H x d = {fderiv ℝ (fderiv ℝ H) x d d} := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hH.eventually (by simp))
  have hf_d2 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) x) x :=
    ((hH.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  let Φ : ℝ → Y := fun s ↦
    H (x + s • d) - H x - s • fderiv ℝ H x d - (s ^ 2 / 2) • fderiv ℝ (fderiv ℝ H) x d d
  have hΦ_deriv : ∀ s : ℝ, ‖s • d‖ < r → HasDerivAt Φ
      ((fderiv ℝ H (x + s • d) - fderiv ℝ H x - s • fderiv ℝ (fderiv ℝ H) x d) d) s := fun s hs ↦ by
    have hxs : dist (x + s • d) x < r := by rwa [dist_eq_norm, add_sub_cancel_left]
    have h1 : HasDerivAt (fun u : ℝ ↦ H (x + u • d)) (fderiv ℝ H (x + s • d) d) s := by
      simpa [Function.comp_def] using ((hball hxs).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt s (((hasDerivAt_id s).smul_const d).const_add x)
    have h2 : HasDerivAt (fun u : ℝ ↦ u • fderiv ℝ H x d) (fderiv ℝ H x d) s := by
      simpa using (hasDerivAt_id s).smul_const (fderiv ℝ H x d)
    have h3 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2) • fderiv ℝ (fderiv ℝ H) x d d)
        (s • fderiv ℝ (fderiv ℝ H) x d d) s := by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
        convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
      simpa using hp.smul_const (fderiv ℝ (fderiv ℝ H) x d d)
    exact (((h1.sub_const (H x)).sub h2).sub h3).congr_deriv (by simp [sub_apply, smul_apply])
  have htend_Q : Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (H (x + t • d) - H x - t • fderiv ℝ H x d))
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (fderiv ℝ H) x d d)) := Metric.tendsto_nhds.mpr fun δ hδ ↦ by
    let η : ℝ := δ / (4 * (‖d‖ + 1) ^ 2)
    obtain ⟨ρ, hρ, hρ_bd⟩ := Metric.eventually_nhds_iff.mp
      (hf_d2.isLittleO.bound (by positivity : 0 < η))
    filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hr hρ) (by positivity : 0 < ‖d‖ + 1))] with t
      ⟨ht0, ht_hi⟩
    have ht_mul : t * (‖d‖ + 1) < min r ρ := (lt_div_iff₀ (by positivity : 0 < ‖d‖ + 1)).mp ht_hi
    have htd : ∀ s ∈ Set.Icc 0 t, ‖s • d‖ < min r ρ := fun s hs ↦ by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_mul hs.2 (by linarith : ‖d‖ ≤ ‖d‖ + 1) (norm_nonneg d) ht0.le).trans_lt ht_mul
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hΦ_deriv s ((htd s hs).trans_le (min_le_left _ _))).hasDerivWithinAt)
      (C := (δ / 4) * t) (fun s hs ↦ by
        have hs' : s ∈ Set.Icc 0 t := ⟨hs.1, hs.2.le⟩
        have hsd_ρ : dist (x + s • d) x < ρ := by
          simpa [dist_eq_norm, add_sub_cancel_left] using (htd s hs').trans_le (min_le_right _ _)
        have hbd_s := hρ_bd hsd_ρ; rw [add_sub_cancel_left, map_smul] at hbd_s
        calc ‖(fderiv ℝ H (x + s • d) - fderiv ℝ H x - s • fderiv ℝ (fderiv ℝ H) x d) d‖
            ≤ (η * ‖s • d‖) * ‖d‖ :=
              ((fderiv ℝ H (x + s • d) - fderiv ℝ H x - s • fderiv ℝ (fderiv ℝ H) x d).le_opNorm
                d).trans (mul_le_mul_of_nonneg_right hbd_s (norm_nonneg d))
          _ = s * (η * ‖d‖ ^ 2) := by rw [norm_smul, Real.norm_of_nonneg hs.1]; ring
          _ ≤ t * (δ / 4) := mul_le_mul hs.2.le (by
              dsimp [η]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [norm_nonneg d]) (by positivity) ht0.le
          _ = (δ / 4) * t := mul_comm _ _) t ⟨ht0.le, le_rfl⟩
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    rw [hΦ0, sub_zero, sub_zero] at hmvt
    have hid : (2 / t ^ 2) • (H (x + t • d) - H x - t • fderiv ℝ H x d) -
        fderiv ℝ (fderiv ℝ H) x d d = (2 / t ^ 2) • Φ t := by
      symm; dsimp [Φ]; rw [smul_sub, smul_smul,
        show (2 / t ^ 2) * (t ^ 2 / 2) = (1 : ℝ) by field_simp [ht0.ne'], one_smul]
    rw [dist_eq_norm, hid, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / t ^ 2)]
    exact ((mul_le_mul_of_nonneg_left hmvt (by positivity)).trans_eq
      (by field_simp [ht0.ne']; ring)).trans_lt (half_lt_self hδ)
  ext y; rw [mem_secondOrderWeakDirDeriv_iff_exists_seq, Set.mem_singleton_iff]
  refine ⟨fun ⟨ε, hε_pos, hε0, htend_y⟩ ↦ tendsto_nhds_unique htend_y
      (htend_Q.comp (tendsto_nhdsWithin_iff.mpr ⟨hε0, Eventually.of_forall hε_pos⟩)), ?_⟩
  rintro rfl; have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  exact ⟨fun n ↦ 1 / ((n : ℝ) + 1), hpos, tendsto_one_div_add_atTop_nhds_zero_nat, htend_Q.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ hpos n⟩)⟩
private lemma fderiv_pi_apply_of_isGateauxC11On {p : ℕ} {D : Set X} {h : Fin p → X → ℝ} {x : X}
    (hD : IsOpen D) (hh : ∀ i, IsGateauxC11On D (h i)) (hx : x ∈ D) (d : X) (i : Fin p) :
    fderiv ℝ (fun z j ↦ h j z) x d i = fderiv ℝ (h i) x d := by
  rw [(hasFDerivAt_pi.mpr fun j ↦
    ((hh j).hasStrictFDerivAt hD hx).differentiableAt.hasFDerivAt).fderiv]; rfl
/-- Coordinatewise inclusion `secondOrderWeakDirDeriv (fun z i ↦ h i z) x d ⊆ ∏ᵢ hᵢ''(x; d)`. -/
theorem secondOrderWeakDirDeriv_pi_subset {p : ℕ} {D : Set X} {h : Fin p → X → ℝ} {x : X}
    (hD : IsOpen D) (hh : ∀ i, IsGateauxC11On D (h i)) (hx : x ∈ D) (d : X) :
    secondOrderWeakDirDeriv (fun z i ↦ h i z) x d ⊆
      Set.pi Set.univ (fun i ↦ secondOrderWeakDirDeriv (h i) x d) := fun y hy i _ ↦ by
  obtain ⟨ε, hε_pos, hε0, htend⟩ := mem_secondOrderWeakDirDeriv_iff_exists_seq.mp hy
  refine mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr
    ⟨ε, hε_pos, hε0, ((tendsto_pi_nhds.mp htend) i).congr fun n ↦ ?_⟩
  simp only [Pi.smul_apply, Pi.sub_apply, fderiv_pi_apply_of_isGateauxC11On hD hh hx d i]
/-- `EuclideanSpace ℝ (Fin p)` coordinatewise inclusion of `secondOrderWeakDirDeriv`. -/
theorem secondOrderWeakDirDeriv_euclideanSpace_subset {p : ℕ} {D : Set X} {h : Fin p → X → ℝ}
    {x : X} (hD : IsOpen D) (hh : ∀ i, IsGateauxC11On D (h i)) (hx : x ∈ D) (d : X) :
    secondOrderWeakDirDeriv (fun z ↦ (EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ h i z)) x d ⊆
      (EuclideanSpace.equiv (Fin p) ℝ) ⁻¹'
        Set.pi Set.univ (fun i ↦ secondOrderWeakDirDeriv (h i) x d) := by
  rw [secondOrderWeakDirDeriv_comp_continuousLinearEquiv
    (EuclideanSpace.equiv (Fin p) ℝ).symm (fun z i ↦ h i z) x d]
  rintro _ ⟨y, hy, rfl⟩; rw [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
  exact secondOrderWeakDirDeriv_pi_subset hD hh hx d hy
section SeqCompactBall
variable (hB : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1))
include hB
private lemma exists_subseq_tendsto_clarkeSecondOrderSubdiff {D : Set X} {H : X → ℝ} {x : X}
    (hD : IsOpen D) (hH : IsGateauxC11On D H) (hx : x ∈ D) (d : X)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (L : X →L[ℝ] ℝ), StrictMono φ ∧ L ∈ clarkeSecondOrderSubdiff H x d ∧
      Tendsto (fun k ↦ (2 / (ε (φ k)) ^ 2) •
        (H (x + ε (φ k) • d) - H x - ε (φ k) • fderiv ℝ H x d)) atTop (𝓝 (L d)) := by
  obtain ⟨U, hU_nhds, C, _, hC_bd⟩ := exists_nhds_norm_le_of_mem_clarkeSecondOrderSubdiff hD hH hx d
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hD.mem_nhds hx) hU_nhds)
  have hnorm_tend : Tendsto (fun n ↦ ‖ε n • d‖) atTop (𝓝 0) := by
    simpa [norm_smul] using (hε0.abs.mul tendsto_const_nhds :
      Tendsto (fun n ↦ |ε n| * ‖d‖) atTop (𝓝 (|0| * ‖d‖)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hnorm_tend.eventually (gt_mem_nhds hr))
  have hstep : ∀ m : ℕ, ∃ ξ ∈ Metric.ball x r, ‖ξ - x‖ ≤ ‖ε (m + N₀) • d‖ ∧
      ∃ L ∈ clarkeSecondOrderSubdiff H ξ d, (2 / (ε (m + N₀)) ^ 2) •
        (H (x + ε (m + N₀) • d) - H x - ε (m + N₀) • fderiv ℝ H x d) = L d := fun m ↦ by
    let e : ℝ := ε (m + N₀); have he_pos : 0 < e := hε_pos (m + N₀)
    have hb_ball : x + e • d ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hN₀ (m + N₀) (Nat.le_add_left N₀ m)
    have hseg_ball := (convex_ball x r).segment_subset (Metric.mem_ball_self hr) hb_ball
    obtain ⟨ξ, hξ_open, M, hM_mem, hrem⟩ := exists_mem_openSegment_clarkeSecondOrderSubdiff_eq hD
      hH hx (hball hb_ball).1 fun z hz ↦ (hball (hseg_ball hz)).1
    rw [add_sub_cancel_left] at hM_mem hrem
    have hξ_ball : ξ ∈ Metric.ball x r := hseg_ball (openSegment_subset_segment ℝ _ _ hξ_open)
    have hξ_norm : ‖ξ - x‖ ≤ ‖e • d‖ := by
      rw [openSegment_eq_image'] at hξ_open; rcases hξ_open with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      exact (mul_le_mul_of_nonneg_right ht1.le (norm_nonneg _)).trans_eq (one_mul _)
    rw [clarkeSecondOrderSubdiff_smul_right hD hH (hball hξ_ball).1 e d] at hM_mem
    rcases hM_mem with ⟨L, hL_mem, rfl⟩; refine ⟨ξ, hξ_ball, hξ_norm, L, hL_mem, ?_⟩
    rw [hH.fderiv_eq hD hx, show e • gateauxDeriv ℝ H x d = gateauxDeriv ℝ H x (e • d) by
      rw [map_smul], hrem]
    change (2 / e ^ 2) * ((1 / 2 : ℝ) * (e * L (e • d))) = L d
    rw [map_smul, smul_eq_mul]; field_simp [he_pos.ne']
  choose ξ hξ_ball hξ_norm Lseq hLseq hquot using hstep
  have hξ_tend : Tendsto ξ atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hξ_norm (hnorm_tend.comp (tendsto_add_atTop_nat N₀))
  obtain ⟨η₀, _, ψ, hψ_mono, hψ_tend⟩ := (isSeqCompact_preimage_closedBall_of_unit hB C)
    (x := fun m ↦ StrongDual.toWeakDual (Lseq m)) fun m ↦ by
      simpa [mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
        dist_zero_right] using hC_bd (ξ m) (hball (hξ_ball m)).2 (Lseq m) (hLseq m)
  let L₀ : X →L[ℝ] ℝ := WeakDual.toStrongDual η₀
  rw [← (WeakDual.toWeakDual_toStrongDual η₀ : StrongDual.toWeakDual L₀ = η₀)] at hψ_tend
  have hL₀_mem := mem_clarkeSecondOrderSubdiff_of_tendsto_weakDual hD hH hx
    (hξ_tend.comp hψ_mono.tendsto_atTop) (fun k ↦ hLseq (ψ k)) hψ_tend
  exact ⟨fun k ↦ ψ k + N₀, L₀, fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) N₀, hL₀_mem,
    ((WeakDual.eval_continuous (𝕜 := ℝ) d).continuousAt.tendsto.comp hψ_tend).congr
      fun k ↦ (hquot (ψ k)).symm⟩
/-- Nonemptiness of `secondOrderWeakDirDeriv H x d` for `IsGateauxC11On D H` on open `D`. -/
theorem nonempty_secondOrderWeakDirDeriv_of_isGateauxC11On {D : Set X} {H : X → ℝ} {x : X}
    (hD : IsOpen D) (hH : IsGateauxC11On D H) (hx : x ∈ D) (d : X) :
    (secondOrderWeakDirDeriv H x d).Nonempty := by
  obtain ⟨φ, L, hφ_mono, _, htend⟩ := exists_subseq_tendsto_clarkeSecondOrderSubdiff hB hD hH hx d
    (ε := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun n ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨L d, mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr
    ⟨fun k ↦ 1 / (((φ k : ℕ) : ℝ) + 1), fun k ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop, htend⟩⟩
/-- Inclusion `secondOrderWeakDirDeriv H x d ⊆ (fun L ↦ L d) '' clarkeSecondOrderSubdiff H x d`. -/
theorem secondOrderWeakDirDeriv_subset_image_clarkeSecondOrderSubdiff {D : Set X} {H : X → ℝ}
    {x : X} (hD : IsOpen D) (hH : IsGateauxC11On D H) (hx : x ∈ D) (d : X) :
    secondOrderWeakDirDeriv H x d ⊆ (fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff H x d :=
  fun y hy ↦ by
    obtain ⟨ε, hε_pos, hε0, htend_y⟩ := mem_secondOrderWeakDirDeriv_iff_exists_seq.mp hy
    obtain ⟨φ, L, hφ_mono, hL_mem, htend_L⟩ :=
      exists_subseq_tendsto_clarkeSecondOrderSubdiff hB hD hH hx d hε_pos hε0
    exact ⟨L, hL_mem, (tendsto_nhds_unique (htend_y.comp hφ_mono.tendsto_atTop) htend_L).symm⟩
/-- Nonemptiness of `secondOrderWeakDirDeriv (fun z i ↦ h i z) x d` on open `D`. -/
theorem nonempty_secondOrderWeakDirDeriv_pi_of_isGateauxC11On {p : ℕ} {D : Set X}
    {h : Fin p → X → ℝ} {x : X} (hD : IsOpen D) (hh : ∀ i, IsGateauxC11On D (h i)) (hx : x ∈ D)
    (d : X) : (secondOrderWeakDirDeriv (fun z i ↦ h i z) x d).Nonempty := by
  have hdiag : ∀ k ≤ p, ∃ (ε : ℕ → ℝ) (y : Fin p → ℝ), (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ i : Fin p, i.1 < k → Tendsto (fun n ↦ (2 / (ε n) ^ 2) •
        (h i (x + ε n • d) - h i x - ε n • fderiv ℝ (h i) x d)) atTop (𝓝 (y i)) := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ ⟨fun n ↦ 1 / ((n : ℝ) + 1), 0, fun n ↦ by positivity,
        tendsto_one_div_add_atTop_nhds_zero_nat, fun i hi ↦ False.elim (Nat.not_lt_zero i.1 hi)⟩
    | succ k ih =>
      intro hkp; obtain ⟨ε, y, hε_pos, hε0, hy⟩ := ih (Nat.le_of_succ_le hkp)
      let i₀ : Fin p := ⟨k, hkp⟩; obtain ⟨φ, L, hφ_mono, _, htend_L⟩ :=
        exists_subseq_tendsto_clarkeSecondOrderSubdiff hB hD (hh i₀) hx d hε_pos hε0
      refine ⟨fun n ↦ ε (φ n), Function.update y i₀ (L d),
        fun n ↦ hε_pos (φ n), hε0.comp hφ_mono.tendsto_atTop, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [Function.update_of_ne (fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h))]
        exact (hy i hlt).comp hφ_mono.tendsto_atTop
      · subst i₀; have hi_eq : i = ⟨k, hkp⟩ := Fin.ext heq
        subst hi_eq; rw [Function.update_self]; exact htend_L
  obtain ⟨ε, y, hε_pos, hε0, hy⟩ := hdiag p le_rfl
  refine ⟨y, mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr ⟨ε, hε_pos, hε0,
    tendsto_pi_nhds.mpr fun i ↦ (hy i i.2).congr fun n ↦ ?_⟩⟩
  simp only [Pi.smul_apply, Pi.sub_apply, fderiv_pi_apply_of_isGateauxC11On hD hh hx d i]
/-- Product inclusion `∏ᵢ hᵢ''(x; d) ⊆ ∏ᵢ ∂²hᵢ(x)(d)(d)`. -/
theorem pi_secondOrderWeakDirDeriv_subset_pi_clarkeSecondOrderSubdiff {p : ℕ} {D : Set X}
    {h : Fin p → X → ℝ} {x : X} (hD : IsOpen D) (hh : ∀ i, IsGateauxC11On D (h i)) (hx : x ∈ D)
    (d : X) : Set.pi Set.univ (fun i ↦ secondOrderWeakDirDeriv (h i) x d) ⊆
      Set.pi Set.univ (fun i ↦ (fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff (h i) x d) :=
  fun _ hy i hi ↦
    secondOrderWeakDirDeriv_subset_image_clarkeSecondOrderSubdiff hB hD (hh i) hx d (hy i hi)
/-- `EuclideanSpace ℝ (Fin p)` nonemptiness of `secondOrderWeakDirDeriv` on open `D`. -/
theorem nonempty_secondOrderWeakDirDeriv_euclideanSpace_of_isGateauxC11On {p : ℕ} {D : Set X}
    {h : Fin p → X → ℝ} {x : X} (hD : IsOpen D) (hh : ∀ i, IsGateauxC11On D (h i)) (hx : x ∈ D)
    (d : X) : (secondOrderWeakDirDeriv (fun z ↦
      (EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ h i z)) x d).Nonempty := by
  rw [secondOrderWeakDirDeriv_comp_continuousLinearEquiv
    (EuclideanSpace.equiv (Fin p) ℝ).symm (fun z i ↦ h i z) x d]
  exact (nonempty_secondOrderWeakDirDeriv_pi_of_isGateauxC11On hB hD hh hx d).image _
/-- `EuclideanSpace ℝ (Fin p)` inclusion into the product of `clarkeSecondOrderSubdiff` values. -/
theorem euclideanSpace_secondOrderWeakDirDeriv_subset_clarkeSecondOrderSubdiff {p : ℕ} {D : Set X}
    {h : Fin p → X → ℝ} {x : X} (hD : IsOpen D) (hh : ∀ i, IsGateauxC11On D (h i)) (hx : x ∈ D)
    (d : X) : (EuclideanSpace.equiv (Fin p) ℝ) ⁻¹'
      Set.pi Set.univ (fun i ↦ secondOrderWeakDirDeriv (h i) x d) ⊆
      (EuclideanSpace.equiv (Fin p) ℝ) ⁻¹' Set.pi Set.univ
        (fun i ↦ (fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff (h i) x d) :=
  Set.preimage_mono (pi_secondOrderWeakDirDeriv_subset_pi_clarkeSecondOrderSubdiff hB hD hh hx d)
end SeqCompactBall
end ComparisonNormed
end Papers.arxiv_1909_09795
