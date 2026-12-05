module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Noii, Fadi Aldakheel, Thomas Wick,
   Peter Wriggers, "An Adaptive Global-Local Approach for Phase-Field Modeling of Anisotropic
   Brittle Fracture", arXiv:1905.07519, https://arxiv.org/abs/1905.07519, DOI:
   https://doi.org/10.1016/j.cma.2019.112744. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainTrace
public import Papers.arxiv_1905_07519.Constitutive
public import Papers.arxiv_1905_07519.EulerLagrange
public import Papers.arxiv_1905_07519.StrongFormPDE
public import Papers.arxiv_1905_07519.Variational

import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Crack Driving Force and KKT Complementarity Extraction

Formalization of the constrained KKT / Rice strong-form extraction from Formulation 2.3 and the
Section 2.5 modular crack driving force `D̃` (`eq28`–`eq29_H3`) of `arXiv:1905.07519`:

1. **Constrained KKT / Rice extraction (Section 2.3–2.4, Formulations 2.3–2.4)**:
   From the constrained variational inequality `ℰ_d(u, d; vd - d) ≥ 0` on `W_in` (`d ∈ W_in`),
   extract `-δ_d w ≥ 0` (`strongPhaseResidual ≤ 0`) on `{x ∈ Ω | 0 < d(x)}`, exact equilibrium
   `strongPhaseResidual = 0` on `{x ∈ Ω | 0 < d(x) < d_old(x)}` (Rice complementarity),
   homogeneous conormal Neumann flux `conormalPhaseFlux = 0` on strict interior-obstacle boundary
   regions and under unconstrained weak stationarity, and combine directly with
   `eulerLagrangePhase_nonneg_of_isMin` for local minimizers (`strongForm_kkt_of_isMin`).
2. **Modular crack driving force & irreversibility sign (Section 2.5, Eqs. (28)–(32c))**:
   `crackDrivingForce` (`D̃ = l (Ψ^{iso,+} + Ψ^{aniso}) / G_c`), `negDeltaW` (`-δ_d w`), exact
   modular identity `negDeltaW_eq_modular`, gap formula `negDeltaW_eq_history_gap`, and
   nonnegativity `0 ≤ -δ_d w` under the history-driven PDE (`negDeltaW_nonneg_of_historyPDE`).

## Main declarations

- **KKT / Rice variational extraction**:
  `Papers.arxiv_1905_07519.strongPhaseResidual_nonpos_on_pos_of_variationalIneq`,
  `Papers.arxiv_1905_07519.strongPhaseResidual_eq_zero_on_strict_of_variationalIneq`,
  `Papers.arxiv_1905_07519.conormalPhaseFlux_eq_zero_of_strict_variationalIneq`,
  `Papers.arxiv_1905_07519.strongForm_of_eulerLagrangePhase_eq_zero`,
  `Papers.arxiv_1905_07519.strongForm_kkt_of_isMin`.
- **Modular crack driving force & `-δ_d w` positivity**:
  `Papers.arxiv_1905_07519.crackDrivingForce`,
  `Papers.arxiv_1905_07519.crackDrivingForce_nonneg`,
  `Papers.arxiv_1905_07519.crackDrivingForce_nonneg_of_posSemidef`,
  `Papers.arxiv_1905_07519.crackDrivingForce_mul_scale`,
  `Papers.arxiv_1905_07519.negDeltaW`, `Papers.arxiv_1905_07519.negDeltaW_eq_modular`,
  `Papers.arxiv_1905_07519.negDeltaW_eq_history_gap`,
  `Papers.arxiv_1905_07519.negDeltaW_nonneg_of_historyPDE`,
  `Papers.arxiv_1905_07519.negDeltaW_eq_zero_of_historyPDE_eq`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_1905_07519

/-! ### 1. Regularity, Bump Helpers, and KKT / Rice Variational Extraction -/

section VariationalExtraction

variable {dim : ℕ}

private lemma continuous_symGrad_pi
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hu : ContDiff ℝ 1 u) :
    Continuous (symGrad u) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hdm : ∀ a b : Fin dim, Continuous (fun x ↦ Matrix.deformationMatrix u x a b) := fun a b ↦ by
    have heq : (fun x ↦ Matrix.deformationMatrix u x a b) = fun x ↦
        (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ)
          (fderiv ℝ u x (EuclideanSpace.single b (1 : ℝ))) := by
      ext x
      have hm := congrArg (fun w : EuclideanSpace ℝ (Fin dim) ↦ w.ofLp a)
        (Matrix.deformationMatrix_mulVec u x (EuclideanSpace.single b (1 : ℝ)))
      simpa [Matrix.toLpLin_apply, mulVec, dotProduct, PiLp.ofLp_single] using hm
    rw [heq]
    exact (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).continuous.comp
      ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  simp_rw [symGrad_def, Matrix.infinitesimalStrain_apply]
  exact continuous_const.mul ((hdm i j).add (hdm j i))

private lemma continuous_psiIsoPos_symGrad (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hu : ContDiff ℝ 1 u) :
    Continuous (fun x ↦ psiIsoPos lam mu (isHermitian_symGrad u x)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (Fin dim) (Fin dim) ℝ) := Matrix.l2OpNormedAlgebraReal
  let f : (EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim)) →ₗ[ℝ]
      Matrix (Fin dim) (Fin dim) ℝ :=
    { toFun := fun L ↦ Matrix.of fun i j ↦ (1 / 2 : ℝ) *
        ((L (EuclideanSpace.single i (1 : ℝ))).ofLp j +
          (L (EuclideanSpace.single j (1 : ℝ))).ofLp i)
      map_add' := fun L₁ L₂ ↦ by
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply, add_apply, PiLp.add_apply]
        ring
      map_smul' := fun c L ↦ by
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply, FunLike.coe_smul, Pi.smul_apply,
          PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hf_eq : ∀ x, symGrad u x = f (fderiv ℝ u x) := fun x ↦ by
    ext i j
    have hm₁ := congrArg (fun w : EuclideanSpace ℝ (Fin dim) ↦ w.ofLp j)
      (Matrix.deformationMatrix_mulVec u x (EuclideanSpace.single i (1 : ℝ)))
    have hm₂ := congrArg (fun w : EuclideanSpace ℝ (Fin dim) ↦ w.ofLp i)
      (Matrix.deformationMatrix_mulVec u x (EuclideanSpace.single j (1 : ℝ)))
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, symGrad_def,
      Matrix.infinitesimalStrain_apply]
    have h₁ : (fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))).ofLp j =
        Matrix.deformationMatrix u x j i := by
      simpa [Matrix.toLpLin_apply, mulVec, dotProduct, PiLp.ofLp_single] using hm₁.symm
    have h₂ : (fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))).ofLp i =
        Matrix.deformationMatrix u x i j := by
      simpa [Matrix.toLpLin_apply, mulVec, dotProduct, PiLp.ofLp_single] using hm₂.symm
    rw [h₁, h₂]
    ring
  have hsym_cont : Continuous (symGrad u) := by
    rw [show symGrad u = fun x ↦ f (fderiv ℝ u x) from funext hf_eq]
    exact f.continuous_of_finiteDimensional.comp (hu.continuous_fderiv (by norm_num))
  have hsa_cont : Continuous (fun x ↦ (⟨symGrad u x, isHermitian_symGrad u x⟩ :
      selfAdjoint (Matrix (Fin dim) (Fin dim) ℝ))) :=
    Continuous.subtype_mk hsym_cont _
  have htr : Continuous fun x ↦ (symGrad u x).trace :=
    (Matrix.traceLinearMap (Fin dim) ℝ ℝ).continuous_of_finiteDimensional.comp hsym_cont
  have hspecCont : Continuous fun ε : selfAdjoint (Matrix (Fin dim) (Fin dim) ℝ) ↦
      traceSpectralFun (fun s : ℝ ↦ (macaulayPos s) ^ 2) ε :=
    continuous_iff_continuousAt.mpr fun ε ↦
      (hasFDerivAt_traceSpectralFun (ι := Fin dim) (𝕜 := ℝ) contDiff_sq_macaulayPos ε).continuousAt
  have heq : (fun x ↦ psiIsoPos lam mu (isHermitian_symGrad u x)) = fun x ↦
      (lam / 2) * (macaulayPos (symGrad u x).trace) ^ 2 +
        mu * traceSpectralFun (fun s : ℝ ↦ (macaulayPos s) ^ 2)
          ⟨symGrad u x, isHermitian_symGrad u x⟩ := by
    ext x
    rw [psiIsoPos_def, inv1Pos_def, inv1_def,
      inv2Pos_eq_traceSpectralFun ⟨symGrad u x, isHermitian_symGrad u x⟩]
  rw [heq]
  have hmcont : Continuous macaulayPos := by
    rw [show macaulayPos = fun t : ℝ ↦ max t 0 from funext macaulayPos_eq_max]
    exact continuous_id.max continuous_const
  exact ((continuous_const (y := lam / 2)).mul ((hmcont.comp htr).pow 2)).add
    ((continuous_const (y := mu)).mul (hspecCont.comp hsa_cont))

private lemma continuous_psiAniso_symGrad (chi xi : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hu : ContDiff ℝ 1 u) :
    Continuous (fun x ↦ psiAniso chi xi (symGrad u x) M) := by
  have hsym := continuous_symGrad_pi hu
  have hi4 : Continuous fun x ↦ inv4 (symGrad u x) M := by
    simp_rw [inv4_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hsym)).mul continuous_const
  have hi5 : Continuous fun x ↦ inv5 (symGrad u x) M := by
    simp_rw [inv5_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_finsetSum _ fun k _ ↦
        ((continuous_apply k).comp ((continuous_apply i).comp hsym)).mul
          ((continuous_apply j).comp ((continuous_apply k).comp hsym))).mul continuous_const
  simp_rw [psiAniso_def]
  exact ((continuous_const (y := (1 / 2) * chi)).mul (hi4.pow 2)).add
    ((continuous_const (y := 2 * xi)).mul hi5)

private lemma continuous_psiIsoNeg_symGrad (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hu : ContDiff ℝ 1 u) :
    Continuous (fun x ↦ psiIsoNeg lam mu (isHermitian_symGrad u x)) := by
  have hsym := continuous_symGrad_pi hu
  have htot : Continuous fun x ↦ psiIso lam mu (symGrad u x) := by
    have hi1 : Continuous fun x ↦ inv1 (symGrad u x) := by
      simp_rw [inv1_def, Matrix.trace, Matrix.diag_apply]
      exact continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).comp ((continuous_apply i).comp hsym)
    have hi2 : Continuous fun x ↦ inv2 (symGrad u x) := by
      simp_rw [inv2_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp ((continuous_apply i).comp hsym)).mul
          ((continuous_apply i).comp ((continuous_apply j).comp hsym))
    simp_rw [psiIso_def]
    exact ((continuous_const (y := lam / 2)).mul (hi1.pow 2)).add
      ((continuous_const (y := mu)).mul hi2)
  have heq : (fun x ↦ psiIsoNeg lam mu (isHermitian_symGrad u x)) =
      fun x ↦ psiIso lam mu (symGrad u x) - psiIsoPos lam mu (isHermitian_symGrad u x) := by
    ext x
    linarith [psiIsoPos_add_psiIsoNeg lam mu (isHermitian_symGrad u x)]
  rw [heq]
  exact htot.sub (continuous_psiIsoPos_symGrad lam mu hu)

private lemma continuous_strongPhaseResidual (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hu : ContDiff ℝ 1 u)
    {dFun : EuclideanSpace ℝ (Fin dim) → ℝ} (hdFun : ContDiff ℝ 2 dFun) :
    Continuous (strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun) := by
  have hmCont : Continuous fun x ↦ macaulayPos (dFun x) := by
    rw [show (fun x ↦ macaulayPos (dFun x)) = fun x ↦ max (dFun x) 0 from
      funext fun x ↦ macaulayPos_eq_max (dFun x)]
    exact hdFun.continuous.sup continuous_const
  have hgrad_cd : ContDiff ℝ 1 (gradient dFun) := by
    have heq : gradient dFun =
        fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dim))).symm
          (fderiv ℝ dFun y) := rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ _).symm.contDiff.comp
      (hdFun.fderiv_right (m := 1) (by norm_num))
  let L : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
    ((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin.toContinuousLinearMap
  have hdiv : Continuous (divAnisoGrad alpha M dFun) := by
    rw [show divAnisoGrad alpha M dFun =
      fun x ↦ TauCeti.PDE.divVec (fun y ↦ L (gradient dFun y)) x from
      funext fun x ↦ divAnisoGrad_def alpha M dFun x]
    exact TauCeti.PDE.continuous_divVec (L.contDiff.comp hgrad_cd)
  have hdelta : Continuous (deltaGammaL l alpha M dFun) := by
    rw [show deltaGammaL l alpha M dFun =
      fun x ↦ (1 / l) * ((dFun x - 1) - l ^ 2 * divAnisoGrad alpha M dFun x) from
      funext fun x ↦ deltaGammaL_def l alpha M dFun x]
    exact (continuous_const (y := 1 / l)).mul
      ((hdFun.continuous.sub continuous_const).sub ((continuous_const (y := l ^ 2)).mul hdiv))
  rw [show strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun = fun x ↦
    2 * (1 - kappa) * macaulayPos (dFun x) *
        (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) +
      Gc * deltaGammaL l alpha M dFun x from
    funext fun x ↦ strongPhaseResidual_def lam mu chi xi kappa alpha l Gc M u dFun x]
  exact (((continuous_const (y := 2 * (1 - kappa))).mul hmCont).mul
    ((continuous_psiIsoPos_symGrad lam mu hu).add (continuous_psiAniso_symGrad chi xi M hu))).add
    ((continuous_const (y := Gc)).mul hdelta)

private lemma continuous_conormalPhaseFlux (alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ρ dFun : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hdFun : ContDiff ℝ 2 dFun) :
    Continuous (conormalPhaseFlux alpha M ρ dFun) := by
  let L : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
    ((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin.toContinuousLinearMap
  have hgradρ : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by norm_num))
  have hgradd : Continuous (gradient dFun) := by
    have heq : gradient dFun =
        fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dim))).symm
          (fderiv ℝ dFun y) := rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (hdFun.continuous_fderiv (by norm_num))
  rw [show conormalPhaseFlux alpha M ρ dFun = fun x ↦ ⟪L (gradient dFun x), -gradient ρ x⟫_ℝ from
    funext fun x ↦ conormalPhaseFlux_def alpha M ρ dFun x]
  exact (L.continuous.comp hgradd).inner hgradρ.neg

private lemma w1p_of_contDiff {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {f : EuclideanSpace ℝ (Fin dim) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ v : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict (Ω : Set _)] f ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (Ω : Set _)] gradient f :=
  TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ hf.contDiffOn
    hΩ.isCompact_closure subset_closure (Set.subset_univ _)

private lemma nonpos_on_open_of_integral_bump_nonpos {U Ω : Set (EuclideanSpace ℝ (Fin dim))}
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) {R : EuclideanSpace ℝ (Fin dim) → ℝ} (hRc : ContinuousOn R U)
    (hInt : ∀ x₀ ∈ U, ∃ r₀ > 0, ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
      let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
      ∫ x in Ω, R x * (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume ≤ 0) :
    ∀ x₀ ∈ U, R x₀ ≤ 0 := by
  intro x₀ hx₀
  by_contra hlt
  have hpos : 0 < R x₀ := lt_of_not_ge hlt
  set c : ℝ := R x₀ / 2
  have hc_pos : 0 < c := half_pos hpos
  obtain ⟨r₀, hr₀, hInt₀⟩ := hInt x₀ hx₀
  obtain ⟨rU, hrU, hrU_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hR_at : ContinuousAt R x₀ := hRc.continuousAt (hU.mem_nhds hx₀)
  obtain ⟨rc, hrc, hrc_lt⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((Metric.tendsto_nhds.mp hR_at.tendsto) c hc_pos)
  set r : ℝ := min r₀ (min rU rc)
  have hr : 0 < r := lt_min hr₀ (lt_min hrU hrc)
  have hr_r0 : r ≤ r₀ := min_le_left _ _
  have hr_ball : Metric.ball x₀ r ⊆ U :=
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hrU_sub
  have hRc_ball : ∀ x ∈ Metric.ball x₀ r, c < R x := fun x hx ↦ by
    have hlt' := hrc_lt (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) hx)
    change dist (R x) (R x₀) < c at hlt'
    rw [Real.dist_eq] at hlt'
    dsimp only [c] at hlt' ⊢
    linarith [(abs_sub_lt_iff.mp hlt').2]
  let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
  have hnonpos : ∫ x in Ω, R x * (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume ≤ 0 :=
    hInt₀ r hr hr_r0
  have htsupp : tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) ⊆ Metric.ball x₀ r := by
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change 3 * r / 4 < r; linarith)
  have hcont_prod : Continuous fun x ↦ R x * b x := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact (hRc.continuousAt (hU.mem_nhds (hr_ball hx))).mul b.continuous.continuousAt
    · have h0 : x ∉ Metric.closedBall x₀ (3 * r / 4) :=
        fun h ↦ hx (Metric.closedBall_subset_ball (by linarith) h)
      have hev : ∀ᶠ y in 𝓝 x, y ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds h0] with y hy hyt
        exact hy (b.tsupport_eq ▸ hyt)
      exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun y hy ↦ by
        have hb0 : b y = 0 := image_eq_zero_of_notMem_tsupport hy
        dsimp only
        rw [hb0, mul_zero])
  have hcs_prod : HasCompactSupport fun x ↦ R x * b x := b.hasCompactSupport.mul_left
  have hint_prod : IntegrableOn (fun x ↦ R x * b x) Ω volume :=
    (hcont_prod.integrable_of_hasCompactSupport hcs_prod).integrableOn
  have hnonneg : ∀ x, 0 ≤ R x * b x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact mul_nonneg (hc_pos.trans (hRc_ball x hx)).le b.nonneg
    · have hnot : x ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := fun h ↦ hx (htsupp h)
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hball_sub : Metric.ball x₀ (r / 2) ⊆ Ω :=
    (Metric.ball_subset_ball (half_le_self hr.le)).trans (hr_ball.trans hUΩ)
  have hlower : ∫ x in Metric.ball x₀ (r / 2), c ∂volume ≤ ∫ x in Ω, R x * b x ∂volume := by
    calc ∫ x in Metric.ball x₀ (r / 2), c ∂volume
        ≤ ∫ x in Metric.ball x₀ (r / 2), R x * b x ∂volume := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (hint_prod.mono_set hball_sub) Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
          rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), mul_one]
          exact (hRc_ball x (Metric.ball_subset_ball (half_le_self hr.le) hx)).le
      _ ≤ ∫ x in Ω, R x * b x ∂volume :=
          setIntegral_mono_set hint_prod (ae_of_all _ hnonneg) hball_sub.eventuallySubset
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hlower
  have hvol_pos : 0 < (volume (Metric.ball x₀ (r / 2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (half_pos hr)).ne' measure_ball_lt_top.ne
  nlinarith

private lemma boundary_nonpos_of_integral_bump_nonpos (hdim : 2 ≤ dim)
    {Ω : Set (EuclideanSpace ℝ (Fin dim))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin dim) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin dim)} (hx₀ : x₀ ∈ frontier Ω)
    (hInt : ∃ r₀ > 0, ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
      let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
      ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x * g x ∂(TauCeti.PDE.surfaceMeasure Ω) ≤ 0) :
    g x₀ ≤ 0 := by
  by_contra hlt
  have hpos : 0 < g x₀ := lt_of_not_ge hlt
  set c : ℝ := g x₀ / 2
  have hc_pos : 0 < c := half_pos hpos
  obtain ⟨r₀, hr₀, hInt₀⟩ := hInt
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hg) x₀
    (by change c < g x₀; simp only [c]; linarith)
  set r : ℝ := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
  have hnonpos : ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x * g x ∂(TauCeti.PDE.surfaceMeasure Ω) ≤
      0 := hInt₀ r hr (min_le_left _ _)
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    TauCeti.PDE.isFiniteMeasure_surfaceMeasure hdim hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcont : Continuous fun x ↦ b x * g x := b.continuous.mul hg
  obtain ⟨M, hM⟩ := hfr_cpt.exists_bound_of_continuousOn hcont.continuousOn
  have hint : Integrable (fun x ↦ b x * g x) (TauCeti.PDE.surfaceMeasure Ω) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    exact hM x hx
  have hnonneg : ∀ x, 0 ≤ b x * g x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact mul_nonneg b.nonneg
        (hc_pos.trans (hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hx))).le
    · have hnot : x ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := by
        rw [b.tsupport_eq]
        intro hm
        change x ∈ Metric.closedBall x₀ (3 * r / 4) at hm
        exact hx (Metric.closedBall_subset_ball (by linarith) hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hlower : ∫ x in Metric.ball x₀ (r / 2), c ∂(TauCeti.PDE.surfaceMeasure Ω) ≤
      ∫ x, b x * g x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    calc ∫ x in Metric.ball x₀ (r / 2), c ∂(TauCeti.PDE.surfaceMeasure Ω)
        ≤ ∫ x in Metric.ball x₀ (r / 2), b x * g x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
          refine setIntegral_mono_on (integrableOn_const (measure_lt_top _ _).ne)
            hint.integrableOn Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
          rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]
          exact (hr₁_sub (Metric.ball_subset_ball
            ((half_le_self hr.le).trans (min_le_right _ _)) hx)).le
      _ ≤ ∫ x, b x * g x ∂(TauCeti.PDE.surfaceMeasure Ω) :=
          setIntegral_le_integral hint (Eventually.of_forall hnonneg)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hlower
  have hpos_m : 0 < (TauCeti.PDE.surfaceMeasure Ω (Metric.ball x₀ (r / 2))).toReal :=
    ENNReal.toReal_pos (TauCeti.PDE.surfaceMeasure_ball_pos hdim hΩ hx₀ (half_pos hr)).ne'
      (measure_lt_top _ _).ne
  nlinarith

private lemma integrability_drive_bump {lam mu chi xi : ℝ} {M : Matrix (Fin dim) (Fin dim) ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hu : ContDiff ℝ 1 u)
    {dFun : EuclideanSpace ℝ (Fin dim) → ℝ} (hdFun : ContDiff ℝ 2 dFun)
    (v : TauCeti.W1p volume Ω 2) (vFun : EuclideanSpace ℝ (Fin dim) → ℝ) (hvCont : Continuous vFun)
    (hvVal : TauCeti.W1p.value v =ᵐ[volume.restrict (Ω : Set _)] vFun) :
    IntegrableOn (fun x ↦ macaulayPos (dFun x) *
      (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) *
      TauCeti.W1p.value v x) Ω volume := by
  have hmCont : Continuous fun x ↦ macaulayPos (dFun x) := by
    rw [show (fun x ↦ macaulayPos (dFun x)) = fun x ↦ max (dFun x) 0 from
      funext fun x ↦ macaulayPos_eq_max (dFun x)]
    exact hdFun.continuous.sup continuous_const
  have hc : Continuous fun x ↦ macaulayPos (dFun x) *
      (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) * vFun x :=
    (hmCont.mul ((continuous_psiIsoPos_symGrad lam mu hu).add
      (continuous_psiAniso_symGrad chi xi M hu))).mul hvCont
  have hint : IntegrableOn (fun x ↦ macaulayPos (dFun x) *
      (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) *
      vFun x) Ω volume :=
    (hc.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  refine hint.congr ?_
  filter_upwards [hvVal] with x hx
  rw [hx]

private lemma surfaceIntegral_bump_eq_zero (hdim : 2 ≤ dim)
    (alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    (ρ dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin dim)} {r : ℝ} (b : ContDiffBump x₀)
    (hb_r : b.rOut < r) (hr_sub : Metric.ball x₀ r ⊆ (Ω : Set _))
    (c : ℝ) (v : TauCeti.W1p volume Ω 2)
    (hvVal : TauCeti.W1p.value v =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ c * b x)
    (hvCont : Continuous fun x ↦ c * b x) :
    ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ v x *
      conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
  have htr := TauCeti.PDE.smoothDomainTrace_ae_eq_of_continuousOn hdim hΩ hvCont.continuousOn hvVal
  refine integral_eq_zero_of_ae ?_
  filter_upwards [htr, TauCeti.PDE.ae_surfaceMeasure_frontier
    (Ω : Set (EuclideanSpace ℝ (Fin dim)))] with x htx hxfr
  have hnot : x ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := fun hm ↦ by
    rw [b.tsupport_eq] at hm
    exact hxfr.2 (Ω.isOpen.interior_eq.symm ▸ hr_sub (Metric.closedBall_subset_ball hb_r hm))
  rw [htx]
  change (c * (b : EuclideanSpace ℝ (Fin dim) → ℝ) x) * conormalPhaseFlux alpha M ρ dFun x = 0
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul]

/-- **KKT inequality extraction from Formulation 2.3**: if `d ∈ W_in` is a `C²` solution of the
constrained Euler–Lagrange variational inequality `ℰ_d(u, d; vd - d) ≥ 0` for all bounded
`vd ∈ W_in = admissiblePhaseFieldSet dOld`, then `-δ_d w ≥ 0` (`strongPhaseResidual ≤ 0`) holds
at every interior point `x ∈ Ω` where `0 < d(x)`. -/
theorem strongPhaseResidual_nonpos_on_pos_of_variationalIneq (hdim : 2 ≤ dim)
    (lam mu chi xi kappa alpha l Gc : ℝ) {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    (hl : l ≠ 0) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hu : ContDiff ℝ 1 u)
    (dOld d : TauCeti.W1p volume Ω 2) (hd : d ∈ admissiblePhaseFieldSet dOld)
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (hdFun : ContDiff ℝ 2 dFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun)
    (hVI : ∀ vd ∈ admissiblePhaseFieldSet dOld,
      (∃ Mvd : ℝ, ∀ᵐ x ∂(volume.restrict (Ω : Set _)), |TauCeti.W1p.value vd x| ≤ Mvd) →
      0 ≤ eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d (vd - d)) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), 0 < dFun x →
      strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x ≤ 0 := by
  let U : Set (EuclideanSpace ℝ (Fin dim)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin dim))) ∩ {x | 0 < dFun x}
  have hU : IsOpen U := Ω.isOpen.inter (isOpen_lt continuous_const hdFun.continuous)
  have hRc : ContinuousOn (strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun) U :=
    (continuous_strongPhaseResidual lam mu chi xi kappa alpha l Gc M hu hdFun).continuousOn
  have hInt : ∀ x₀ ∈ U, ∃ r₀ > 0, ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
      let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
          (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume ≤ 0 := by
    intro x₀ hx₀
    obtain ⟨rU, hrU, hrU_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    let c : ℝ := dFun x₀ / 2
    have hc_pos : 0 < c := half_pos hx₀.2
    obtain ⟨rc, hrc, hrc_lt⟩ := Metric.nhds_basis_ball.mem_iff.mp
      ((Metric.tendsto_nhds.mp hdFun.continuous.continuousAt.tendsto) c hc_pos)
    refine ⟨min rU rc, lt_min hrU hrc, fun r hr hrr₀ ↦ ?_⟩
    let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
    let f : EuclideanSpace ℝ (Fin dim) → ℝ := fun x ↦ c * b x
    have hf_cd : ContDiff ℝ 1 f := contDiff_const.mul (b.contDiff (n := 1))
    obtain ⟨vf, hvf_val, _⟩ := w1p_of_contDiff hΩ hf_cd
    let vd : TauCeti.W1p volume Ω 2 := d - vf
    have hvd_val : TauCeti.W1p.value vd =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ dFun x - f x := by
      filter_upwards [TauCeti.W1p.value_sub_ae d vf, hdVal, hvf_val] with x hsub hdx hfx
      rw [hsub, Pi.sub_apply, hdx, hfx]
    have hvd_mem : vd ∈ admissiblePhaseFieldSet dOld := by
      obtain ⟨hd0, hdOld⟩ := (mem_admissiblePhaseFieldSet_iff dOld d).mp hd
      rw [mem_admissiblePhaseFieldSet_iff]
      have h0 : ∀ᵐ x ∂(volume.restrict (Ω : Set _)), 0 ≤ TauCeti.W1p.value vd x := by
        filter_upwards [hvd_val, hdVal, hd0] with x hx hdx hdx0
        rw [hx]
        by_cases hbx : x ∈ Metric.ball x₀ r
        · have hlt' := hrc_lt (Metric.ball_subset_ball (hrr₀.trans (min_le_right _ _)) hbx)
          change dist (dFun x) (dFun x₀) < c at hlt'
          rw [Real.dist_eq] at hlt'
          have hc_le_d : c ≤ dFun x := by
            dsimp only [c] at hlt' ⊢
            linarith [(abs_sub_lt_iff.mp hlt').2]
          have hc_le_f : f x ≤ c := mul_le_of_le_one_right hc_pos.le b.le_one
          linarith
        · have hnot : x ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := by
            rw [b.tsupport_eq]
            intro hm
            change x ∈ Metric.closedBall x₀ (3 * r / 4) at hm
            exact hbx (Metric.closedBall_subset_ball (by linarith) hm)
          rw [show f x = 0 from by dsimp only [f]; rw [image_eq_zero_of_notMem_tsupport hnot,
            mul_zero], sub_zero, ← hdx]
          exact hdx0
      have h1 : ∀ᵐ x ∂(volume.restrict (Ω : Set _)),
          TauCeti.W1p.value vd x ≤ TauCeti.W1p.value dOld x := by
        filter_upwards [hvd_val, hdVal, hdOld] with x hx hdx hdxOld
        rw [hx, ← hdx]
        have hf_nonneg : 0 ≤ f x := mul_nonneg hc_pos.le b.nonneg
        linarith
      exact ⟨h0, h1⟩
    have hvd_bdd : ∃ Mvd : ℝ,
        ∀ᵐ x ∂(volume.restrict (Ω : Set _)), |TauCeti.W1p.value vd x| ≤ Mvd := by
      obtain ⟨Mvd, hMvd⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
        (hdFun.continuous.sub hf_cd.continuous).continuousOn
      refine ⟨Mvd, ?_⟩
      filter_upwards [hvd_val, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [hx]
      exact hMvd x (subset_closure hxΩ)
    have hvi := hVI vd hvd_mem hvd_bdd
    have hdiff_eq : vd - d = -vf := by dsimp only [vd]; abel
    rw [hdiff_eq] at hvi
    have hnegvf_val : TauCeti.W1p.value (-vf) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ -f x := by
      filter_upwards [TauCeti.W1p.value_neg_ae vf, hvf_val] with x h1 h2
      rw [h1, Pi.neg_apply, h2]
    have hibp := eulerLagrangePhase_eq_strongForm_ibp hdim lam mu chi xi kappa alpha l Gc hM hl hΩ
      hρ_cd hρ_pos hρ_zero hρ_norm u d dFun hdFun hdVal (-vf)
      (integrability_drive_bump hΩ hu hdFun (-vf) (-f) hf_cd.continuous.neg hnegvf_val)
    rw [hibp] at hvi
    have hsurf0 : ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ (-vf) x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 :=
      surfaceIntegral_bump_eq_zero hdim alpha M hΩ ρ dFun b (by change 3 * r / 4 < r; linarith)
        ((Metric.ball_subset_ball (hrr₀.trans (min_le_left _ _))).trans
          (hrU_sub.trans Set.inter_subset_left)) (-c) (-vf)
        (by filter_upwards [hnegvf_val] with x hx; rw [hx]; dsimp only [f]; ring)
        (continuous_const.mul b.continuous)
    rw [hsurf0, mul_zero, add_zero] at hvi
    have hvol : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
          TauCeti.W1p.value (-vf) x ∂volume) =
        (-c) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
          strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
            (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume := by
      rw [← integral_const_mul (-c)]
      refine integral_congr_ae ?_
      filter_upwards [hnegvf_val] with x hx
      rw [hx]
      dsimp only [f]
      ring
    rw [hvol] at hvi
    nlinarith
  intro x hx hpos
  exact nonpos_on_open_of_integral_bump_nonpos hU Set.inter_subset_left hRc hInt x ⟨hx, hpos⟩

/-- **Interior upper-obstacle variational inequality (`d < d_old → -δ_d w ≤ 0`)**:
at every interior point `x ∈ Ω` where `d(x) < d_old(x)`, upward perturbations `d + c b ∈ W_in`
yield `0 ≤ strongPhaseResidual` (even where `d(x) = 0`). -/
private lemma strongPhaseResidual_nonneg_on_lt_of_variationalIneq (hdim : 2 ≤ dim)
    (lam mu chi xi kappa alpha l Gc : ℝ) {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    (hl : l ≠ 0) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hu : ContDiff ℝ 1 u)
    (dOld d : TauCeti.W1p volume Ω 2) (hd : d ∈ admissiblePhaseFieldSet dOld)
    (dOldFun dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    (hdOldCont : ContinuousOn dOldFun (Ω : Set _)) (hdFun : ContDiff ℝ 2 dFun)
    (hdOldVal : TauCeti.W1p.value dOld =ᵐ[volume.restrict (Ω : Set _)] dOldFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun)
    (hVI : ∀ vd ∈ admissiblePhaseFieldSet dOld,
      (∃ Mvd : ℝ, ∀ᵐ x ∂(volume.restrict (Ω : Set _)), |TauCeti.W1p.value vd x| ≤ Mvd) →
      0 ≤ eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d (vd - d)) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), dFun x < dOldFun x →
      0 ≤ strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x := by
  let U : Set (EuclideanSpace ℝ (Fin dim)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin dim))) ∩ {x | dFun x < dOldFun x}
  have hDiffCont : ContinuousOn (fun x ↦ dOldFun x - dFun x) (Ω : Set _) :=
    hdOldCont.sub hdFun.continuous.continuousOn
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxΩ, hxlt⟩
    have hAt : ContinuousAt (fun y ↦ dOldFun y - dFun y) x :=
      hDiffCont.continuousAt (Ω.isOpen.mem_nhds hxΩ)
    have h2 : {y | 0 < dOldFun y - dFun y} ∈ 𝓝 x :=
      hAt.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hxlt))
    filter_upwards [Ω.isOpen.mem_nhds hxΩ, h2] with y hyΩ hydiff
    exact ⟨hyΩ, sub_pos.mp hydiff⟩
  have hRc : ContinuousOn (fun x ↦
      -strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x) U :=
    (continuous_strongPhaseResidual lam mu chi xi kappa alpha l Gc M hu hdFun).neg.continuousOn
  have hInt : ∀ x₀ ∈ U, ∃ r₀ > 0, ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
      let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        (-strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x) *
          (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume ≤ 0 := by
    intro x₀ hx₀
    obtain ⟨rU, hrU, hrU_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    let c : ℝ := (dOldFun x₀ - dFun x₀) / 2
    have hc_pos : 0 < c := half_pos (sub_pos.mpr hx₀.2)
    have hAt : ContinuousAt (fun y ↦ dOldFun y - dFun y) x₀ :=
      hDiffCont.continuousAt (Ω.isOpen.mem_nhds hx₀.1)
    obtain ⟨rc, hrc, hrc_lt⟩ := Metric.nhds_basis_ball.mem_iff.mp
      ((Metric.tendsto_nhds.mp hAt.tendsto) c hc_pos)
    refine ⟨min rU rc, lt_min hrU hrc, fun r hr hrr₀ ↦ ?_⟩
    let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
    let f : EuclideanSpace ℝ (Fin dim) → ℝ := fun x ↦ c * b x
    have hf_cd : ContDiff ℝ 1 f := contDiff_const.mul (b.contDiff (n := 1))
    obtain ⟨vf, hvf_val, _⟩ := w1p_of_contDiff hΩ hf_cd
    let vd : TauCeti.W1p volume Ω 2 := d + vf
    have hvd_val : TauCeti.W1p.value vd =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ dFun x + f x := by
      filter_upwards [TauCeti.W1p.value_add_ae d vf, hdVal, hvf_val] with x hadd hdx hfx
      rw [hadd, Pi.add_apply, hdx, hfx]
    have hvd_mem : vd ∈ admissiblePhaseFieldSet dOld := by
      obtain ⟨hd0, hdOld⟩ := (mem_admissiblePhaseFieldSet_iff dOld d).mp hd
      rw [mem_admissiblePhaseFieldSet_iff]
      have h0 : ∀ᵐ x ∂(volume.restrict (Ω : Set _)), 0 ≤ TauCeti.W1p.value vd x := by
        filter_upwards [hvd_val, hdVal, hd0] with x hx hdx hdx0
        rw [hx, ← hdx]
        have hf_nonneg : 0 ≤ f x := mul_nonneg hc_pos.le b.nonneg
        linarith
      have h1 : ∀ᵐ x ∂(volume.restrict (Ω : Set _)),
          TauCeti.W1p.value vd x ≤ TauCeti.W1p.value dOld x := by
        filter_upwards [hvd_val, hdOldVal, hdVal, hdOld] with x hx hdox hdx hdxOld
        rw [hx]
        by_cases hbx : x ∈ Metric.ball x₀ r
        · have hlt' := hrc_lt (Metric.ball_subset_ball (hrr₀.trans (min_le_right _ _)) hbx)
          change dist (dOldFun x - dFun x) (dOldFun x₀ - dFun x₀) < c at hlt'
          rw [Real.dist_eq] at hlt'
          have hc_le_gap : c ≤ dOldFun x - dFun x := by
            dsimp only [c] at hlt' ⊢
            linarith [(abs_sub_lt_iff.mp hlt').2]
          have hf_le_c : f x ≤ c := mul_le_of_le_one_right hc_pos.le b.le_one
          rw [hdox]
          linarith
        · have hnot : x ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := by
            rw [b.tsupport_eq]
            intro hm
            change x ∈ Metric.closedBall x₀ (3 * r / 4) at hm
            exact hbx (Metric.closedBall_subset_ball (by linarith) hm)
          rw [show f x = 0 from by dsimp only [f]; rw [image_eq_zero_of_notMem_tsupport hnot,
            mul_zero], add_zero, ← hdx]
          exact hdxOld
      exact ⟨h0, h1⟩
    have hvd_bdd : ∃ Mvd : ℝ,
        ∀ᵐ x ∂(volume.restrict (Ω : Set _)), |TauCeti.W1p.value vd x| ≤ Mvd := by
      obtain ⟨Mvd, hMvd⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
        (hdFun.continuous.add hf_cd.continuous).continuousOn
      refine ⟨Mvd, ?_⟩
      filter_upwards [hvd_val, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [hx]
      exact hMvd x (subset_closure hxΩ)
    have hvi := hVI vd hvd_mem hvd_bdd
    have hdiff_eq : vd - d = vf := by dsimp only [vd]; abel
    rw [hdiff_eq] at hvi
    have hibp := eulerLagrangePhase_eq_strongForm_ibp hdim lam mu chi xi kappa alpha l Gc hM hl hΩ
      hρ_cd hρ_pos hρ_zero hρ_norm u d dFun hdFun hdVal vf
      (integrability_drive_bump hΩ hu hdFun vf f hf_cd.continuous hvf_val)
    rw [hibp] at hvi
    have hsurf0 : ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vf x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 :=
      surfaceIntegral_bump_eq_zero hdim alpha M hΩ ρ dFun b (by change 3 * r / 4 < r; linarith)
        ((Metric.ball_subset_ball (hrr₀.trans (min_le_left _ _))).trans
          (hrU_sub.trans Set.inter_subset_left)) c vf hvf_val hf_cd.continuous
    rw [hsurf0, mul_zero, add_zero] at hvi
    have hvol : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        (-strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x) *
          (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume) =
        -(1 / c) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
          strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
            TauCeti.W1p.value vf x ∂volume := by
      rw [← integral_const_mul (-(1 / c))]
      refine integral_congr_ae ?_
      filter_upwards [hvf_val] with x hx
      rw [hx]
      dsimp only [f]
      have hcn : c ≠ 0 := hc_pos.ne'
      field_simp [hcn]
    dsimp only at hvol ⊢; rw [hvol]
    have hinv_pos : 0 < 1 / c := one_div_pos.mpr hc_pos
    nlinarith
  have hge := nonpos_on_open_of_integral_bump_nonpos hU Set.inter_subset_left hRc hInt
  exact fun x hx hlt ↦ neg_nonpos.mp (hge x ⟨hx, hlt⟩)

/-- **Rice complementarity equilibrium extraction (Formulation 2.3 → Formulation 2.4)**:
at every interior point `x ∈ Ω` where `0 < d(x) < d_old(x)`, the constrained variational
inequality forces the exact equality `strongPhaseResidual = 0` (`-δ_d w = 0`). -/
theorem strongPhaseResidual_eq_zero_on_strict_of_variationalIneq (hdim : 2 ≤ dim)
    (lam mu chi xi kappa alpha l Gc : ℝ) {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    (hl : l ≠ 0) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hu : ContDiff ℝ 1 u)
    (dOld d : TauCeti.W1p volume Ω 2) (hd : d ∈ admissiblePhaseFieldSet dOld)
    (dOldFun dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    (hdOldCont : ContinuousOn dOldFun (Ω : Set _)) (hdFun : ContDiff ℝ 2 dFun)
    (hdOldVal : TauCeti.W1p.value dOld =ᵐ[volume.restrict (Ω : Set _)] dOldFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun)
    (hVI : ∀ vd ∈ admissiblePhaseFieldSet dOld,
      (∃ Mvd : ℝ, ∀ᵐ x ∂(volume.restrict (Ω : Set _)), |TauCeti.W1p.value vd x| ≤ Mvd) →
      0 ≤ eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d (vd - d)) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), 0 < dFun x → dFun x < dOldFun x →
      strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x = 0 := by
  have hle := strongPhaseResidual_nonpos_on_pos_of_variationalIneq hdim lam mu chi xi kappa alpha l
    Gc hM hl hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu dOld d hd dFun hdFun hdVal hVI
  have hge := strongPhaseResidual_nonneg_on_lt_of_variationalIneq hdim lam mu chi xi kappa alpha l
    Gc hM hl hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu dOld d hd dOldFun dFun hdOldCont hdFun hdOldVal
    hdVal hVI
  exact fun x hx hpos hlt ↦ le_antisymm (hle x hx hpos) (hge x hx hlt)

/-- **Boundary conormal Neumann condition on strict interior-obstacle boundary points**:
at any boundary point `x₀ ∈ ∂Ω` where `0 < d(x₀) < d_old(x₀)` (with `d_old` continuous on
`closure Ω`, `0 < G_c`, and `0 < l`), two-sided boundary perturbations in `W_in` yield
`conormalPhaseFlux = 0` (`(I + α M) ∇d · n = 0`, Eq. (30)). -/
theorem conormalPhaseFlux_eq_zero_of_strict_variationalIneq (hdim : 2 ≤ dim)
    (lam mu chi xi kappa alpha l Gc : ℝ) {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    (hl : 0 < l) (hGc : 0 < Gc) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hu : ContDiff ℝ 1 u)
    (dOld d : TauCeti.W1p volume Ω 2) (hd : d ∈ admissiblePhaseFieldSet dOld)
    (dOldFun dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    (hdOldCont : ContinuousOn dOldFun (closure (Ω : Set _))) (hdFun : ContDiff ℝ 2 dFun)
    (hdOldVal : TauCeti.W1p.value dOld =ᵐ[volume.restrict (Ω : Set _)] dOldFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun)
    (hVI : ∀ vd ∈ admissiblePhaseFieldSet dOld,
      (∃ Mvd : ℝ, ∀ᵐ x ∂(volume.restrict (Ω : Set _)), |TauCeti.W1p.value vd x| ≤ Mvd) →
      0 ≤ eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d (vd - d)) :
    ∀ x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin dim))),
      0 < dFun x₀ → dFun x₀ < dOldFun x₀ → conormalPhaseFlux alpha M ρ dFun x₀ = 0 := by
  have hpde := strongPhaseResidual_eq_zero_on_strict_of_variationalIneq hdim lam mu chi xi kappa
    alpha l Gc hM hl.ne' hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu dOld d hd dOldFun dFun
    (hdOldCont.mono subset_closure) hdFun hdOldVal hdVal hVI
  intro x₀ hx₀ hpos₀ hlt₀
  let c : ℝ := min (dFun x₀) (dOldFun x₀ - dFun x₀) / 2
  have hc_pos : 0 < c := half_pos (lt_min hpos₀ (sub_pos.mpr hlt₀))
  have hd_at : ContinuousAt dFun x₀ := hdFun.continuous.continuousAt
  obtain ⟨r₁, hr₁, hr₁_lt⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((Metric.tendsto_nhds.mp hd_at.tendsto) c hc_pos)
  have hgap_at : ContinuousWithinAt (fun y ↦ dOldFun y - dFun y) (closure (Ω : Set _)) x₀ :=
    (hdOldCont.sub hdFun.continuous.continuousOn).continuousWithinAt (frontier_subset_closure hx₀)
  obtain ⟨r₂, hr₂, hr₂_lt⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
    ((Metric.tendsto_nhds.mp hgap_at.tendsto) c hc_pos)
  let r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have hstrict_ball : ∀ x ∈ (Ω : Set _), x ∈ Metric.ball x₀ r₀ →
      c < dFun x ∧ dFun x + c < dOldFun x := fun x hxΩ hbx ↦ by
    have hlt₁ := hr₁_lt (Metric.ball_subset_ball (min_le_left _ _) hbx)
    change dist (dFun x) (dFun x₀) < c at hlt₁
    rw [Real.dist_eq] at hlt₁
    have hc₁ : c ≤ min (dFun x₀) (dOldFun x₀ - dFun x₀) - c := by
      dsimp only [c]; linarith
    have hd_gt : c < dFun x := by
      have h1 : dFun x₀ - c < dFun x := by linarith [(abs_sub_lt_iff.mp hlt₁).2]
      have h2 : c ≤ dFun x₀ - c := by
        dsimp only [c]; linarith [min_le_left (dFun x₀) (dOldFun x₀ - dFun x₀)]
      linarith
    have hlt₂ := hr₂_lt ⟨Metric.ball_subset_ball (min_le_right _ _) hbx, subset_closure hxΩ⟩
    change dist (dOldFun x - dFun x) (dOldFun x₀ - dFun x₀) < c at hlt₂
    rw [Real.dist_eq] at hlt₂
    have hgap_gt : dFun x + c < dOldFun x := by
      have h1 : dOldFun x₀ - dFun x₀ - c < dOldFun x - dFun x := by
        linarith [(abs_sub_lt_iff.mp hlt₂).2]
      have h2 : c ≤ dOldFun x₀ - dFun x₀ - c := by
        dsimp only [c]; linarith [min_le_right (dFun x₀) (dOldFun x₀ - dFun x₀)]
      linarith
    exact ⟨hd_gt, hgap_gt⟩
  have hflux_zero_int : ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
      let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
      ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    intro r hr hrr₀
    let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
    let f : EuclideanSpace ℝ (Fin dim) → ℝ := fun x ↦ c * b x
    have hf_cd : ContDiff ℝ 1 f := contDiff_const.mul (b.contDiff (n := 1))
    obtain ⟨vf, hvf_val, _⟩ := w1p_of_contDiff hΩ hf_cd
    have hvol0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x * f x ∂volume = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hxΩ ↦ ?_
      by_cases hbx : x ∈ Metric.ball x₀ r
      · obtain ⟨hd_gt, hgap_gt⟩ :=
          hstrict_ball x hxΩ (Metric.ball_subset_ball hrr₀ hbx)
        rw [hpde x hxΩ (hc_pos.trans hd_gt) (by linarith), zero_mul]
      · have hnot : x ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := by
          rw [b.tsupport_eq]
          intro hm
          change x ∈ Metric.closedBall x₀ (3 * r / 4) at hm
          exact hbx (Metric.closedBall_subset_ball (by linarith) hm)
        dsimp only [f]
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero]
    have hflux_sign : ∀ (s : ℝ), s = -1 ∨ s = 1 →
        0 ≤ s * ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
          conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
      intro s hs
      let vd : TauCeti.W1p volume Ω 2 := d + s • vf
      have hvd_val : TauCeti.W1p.value vd =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ dFun x + s * f x := by
        filter_upwards [TauCeti.W1p.value_add_ae d (s • vf),
          TauCeti.W1p.value_smul_ae s vf, hdVal, hvf_val] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
      have hvd_mem : vd ∈ admissiblePhaseFieldSet dOld := by
        obtain ⟨hd0, hdOld⟩ := (mem_admissiblePhaseFieldSet_iff dOld d).mp hd
        rw [mem_admissiblePhaseFieldSet_iff]
        refine ⟨?_, ?_⟩
        · filter_upwards [hvd_val, hdVal, hd0, ae_restrict_mem Ω.isOpen.measurableSet] with
            x hx hdx hdx0 hxΩ
          rw [hx]
          rcases hs with rfl | rfl
          · by_cases hbx : x ∈ Metric.ball x₀ r
            · obtain ⟨hd_gt, _⟩ := hstrict_ball x hxΩ (Metric.ball_subset_ball hrr₀ hbx)
              have hf_le : f x ≤ c := mul_le_of_le_one_right hc_pos.le b.le_one
              linarith
            · have hnot : x ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := by
                rw [b.tsupport_eq]
                intro hm
                change x ∈ Metric.closedBall x₀ (3 * r / 4) at hm
                exact hbx (Metric.closedBall_subset_ball (by linarith) hm)
              rw [show f x = 0 from by dsimp only [f]; rw [image_eq_zero_of_notMem_tsupport hnot,
                mul_zero], mul_zero, add_zero, ← hdx]
              exact hdx0
          · rw [one_mul, ← hdx]; have hf_nonneg : 0 ≤ f x := mul_nonneg hc_pos.le b.nonneg; linarith
        · filter_upwards [hvd_val, hdOldVal, hdVal, hdOld,
            ae_restrict_mem Ω.isOpen.measurableSet] with x hx hdox hdx hdxOld hxΩ
          rw [hx]
          rcases hs with rfl | rfl
          · rw [← hdx]; have hf_nonneg : 0 ≤ f x := mul_nonneg hc_pos.le b.nonneg; linarith
          · by_cases hbx : x ∈ Metric.ball x₀ r
            · obtain ⟨_, hgap_gt⟩ := hstrict_ball x hxΩ (Metric.ball_subset_ball hrr₀ hbx)
              have hf_le : f x ≤ c := mul_le_of_le_one_right hc_pos.le b.le_one
              rw [hdox]; linarith
            · have hnot : x ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := by
                rw [b.tsupport_eq]
                intro hm
                change x ∈ Metric.closedBall x₀ (3 * r / 4) at hm
                exact hbx (Metric.closedBall_subset_ball (by linarith) hm)
              rw [show f x = 0 from by dsimp only [f]; rw [image_eq_zero_of_notMem_tsupport hnot,
                mul_zero], mul_zero, add_zero, ← hdx]
              exact hdxOld
      have hvd_bdd : ∃ Mvd : ℝ,
          ∀ᵐ x ∂(volume.restrict (Ω : Set _)), |TauCeti.W1p.value vd x| ≤ Mvd := by
        obtain ⟨Mvd, hMvd⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
          (hdFun.continuous.add (continuous_const.mul hf_cd.continuous)).continuousOn
        refine ⟨Mvd, ?_⟩
        filter_upwards [hvd_val, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
        rw [hx]; exact hMvd x (subset_closure hxΩ)
      have hvi := hVI vd hvd_mem hvd_bdd
      have hdiff_eq : vd - d = s • vf := by dsimp only [vd]; abel
      rw [hdiff_eq] at hvi
      have hsvf_val : TauCeti.W1p.value (s • vf) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ s * f x := by
        filter_upwards [TauCeti.W1p.value_smul_ae s vf, hvf_val] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      rw [eulerLagrangePhase_eq_strongForm_ibp hdim lam mu chi xi kappa alpha l Gc hM hl.ne' hΩ
        hρ_cd hρ_pos hρ_zero hρ_norm u d dFun hdFun hdVal (s • vf)
        (integrability_drive_bump hΩ hu hdFun (s • vf) (fun x ↦ s * f x)
          (continuous_const.mul hf_cd.continuous) hsvf_val)] at hvi
      have hvol' : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
          strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
            TauCeti.W1p.value (s • vf) x ∂volume) = 0 := by
        calc (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
            strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
              TauCeti.W1p.value (s • vf) x ∂volume)
            = s * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
                strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x * f x ∂volume := by
              rw [← integral_const_mul s]
              refine integral_congr_ae ?_
              filter_upwards [hsvf_val] with x hx; rw [hx]; ring
          _ = 0 := by rw [hvol0, mul_zero]
      have htr := TauCeti.PDE.smoothDomainTrace_ae_eq_of_continuousOn hdim hΩ
        (continuous_const.mul hf_cd.continuous).continuousOn hsvf_val
      have hsurf' : ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ (s • vf) x *
          conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) =
          c * (s * ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
            conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
        rw [← integral_const_mul s, ← integral_const_mul c]
        refine integral_congr_ae ?_
        filter_upwards [htr] with x hx; rw [hx, Pi.mul_apply]; dsimp only [f]; ring
      rw [hvol', zero_add, hsurf'] at hvi
      have hGcl_pos : 0 < Gc * l * c := by positivity
      nlinarith
    have hneg := hflux_sign (-1) (Or.inl rfl)
    have hpos := hflux_sign 1 (Or.inr rfl)
    linarith
  have hflux_cont := continuous_conormalPhaseFlux alpha M hρ_cd hdFun
  have hle : conormalPhaseFlux alpha M ρ dFun x₀ ≤ 0 :=
    boundary_nonpos_of_integral_bump_nonpos hdim hΩ hflux_cont hx₀
      ⟨r₀, hr₀, fun r hr hrr₀ ↦ (hflux_zero_int r hr hrr₀).le⟩
  have hge : -conormalPhaseFlux alpha M ρ dFun x₀ ≤ 0 :=
    boundary_nonpos_of_integral_bump_nonpos hdim hΩ hflux_cont.neg hx₀
      ⟨r₀, hr₀, fun r hr hrr₀ ↦ by
        let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
        have heq : (∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
            (-conormalPhaseFlux alpha M ρ dFun) x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
            -(∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
              conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
          rw [← integral_neg]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Pi.neg_apply]; ring)
        dsimp only at heq ⊢; rw [heq, hflux_zero_int r hr hrr₀, neg_zero]⟩
  exact le_antisymm hle (neg_nonpos.mp hge)

/-- **Unconstrained phase-field weak-to-strong equivalence**: if `d ∈ C²` solves the
unconstrained Euler–Lagrange equality `ℰ_d(u, d; vd) = 0` for all `vd ∈ H¹(Ω)` (with
`l ≠ 0`, `G_c ≠ 0`, `M.IsSymm`, `u ∈ C¹`), then `strongPhaseResidual = 0` on `Ω` and
`conormalPhaseFlux = 0` on `frontier Ω`. -/
theorem strongForm_of_eulerLagrangePhase_eq_zero (hdim : 2 ≤ dim)
    (lam mu chi xi kappa alpha l Gc : ℝ) {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    (hl : l ≠ 0) (hGc : Gc ≠ 0) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hu : ContDiff ℝ 1 u)
    (d : TauCeti.W1p volume Ω 2) (dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    (hdFun : ContDiff ℝ 2 dFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun)
    (hSol : ∀ vd : TauCeti.W1p volume Ω 2,
      eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d vd = 0) :
    (∀ x ∈ (Ω : Set _), strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x = 0) ∧
      (∀ x ∈ frontier (Ω : Set _), conormalPhaseFlux alpha M ρ dFun x = 0) := by
  have hRc : ContinuousOn (strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun)
      (Ω : Set _) :=
    (continuous_strongPhaseResidual lam mu chi xi kappa alpha l Gc M hu hdFun).continuousOn
  have hint_eq : ∀ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), ∃ r₀ > 0,
      ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
        let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
          strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
            (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume = 0 := by
    intro x₀ hx₀
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
    refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ?_⟩
    let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
    obtain ⟨vb, hvb_val, _⟩ := w1p_of_contDiff hΩ (b.contDiff (n := 1))
    have hibp := eulerLagrangePhase_eq_strongForm_ibp hdim lam mu chi xi kappa alpha l Gc hM hl hΩ
      hρ_cd hρ_pos hρ_zero hρ_norm u d dFun hdFun hdVal vb
      (integrability_drive_bump hΩ hu hdFun vb b b.continuous hvb_val)
    rw [hSol vb] at hibp
    have hsurf0 : ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vb x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 :=
      surfaceIntegral_bump_eq_zero hdim alpha M hΩ ρ dFun b (by change 3 * r / 4 < r; linarith)
        ((Metric.ball_subset_ball hrr₀).trans hr₀_sub) 1 vb
        (by filter_upwards [hvb_val] with x hx; rw [hx, one_mul])
        (continuous_const.mul b.continuous)
    rw [hsurf0, mul_zero, add_zero] at hibp
    have hvol : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
          TauCeti.W1p.value vb x ∂volume =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
          strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
            (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hvb_val] with x hx
      rw [hx]
    linarith
  have hpde : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))),
      strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x = 0 := by
    have hle := nonpos_on_open_of_integral_bump_nonpos Ω.isOpen Subset.rfl hRc fun x₀ hx₀ ↦ by
      obtain ⟨r₀, hr₀, h⟩ := hint_eq x₀ hx₀
      exact ⟨r₀, hr₀, fun r hr hr0 ↦ (h r hr hr0).le⟩
    have hge := nonpos_on_open_of_integral_bump_nonpos Ω.isOpen Subset.rfl hRc.neg
      fun x₀ hx₀ ↦ by
        obtain ⟨r₀, hr₀, h⟩ := hint_eq x₀ hx₀
        refine ⟨r₀, hr₀, fun r hr hr0 ↦ ?_⟩
        let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
        have heq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
            (-strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x) *
              (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume) =
            -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
              strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
                (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume) := by
          rw [← integral_neg]
          exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by ring
        dsimp only [Pi.neg_apply] at heq ⊢; rw [heq, h r hr hr0, neg_zero]
    exact fun x hx ↦ le_antisymm (hle x hx) (neg_nonpos.mp (hge x hx))
  refine ⟨hpde, fun x₀ hx₀ ↦ ?_⟩
  have hflux_int : ∃ r₀ > 0, ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
      let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
      ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    refine ⟨1, one_pos, fun r hr _ ↦ ?_⟩
    let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
    obtain ⟨vb, hvb_val, _⟩ := w1p_of_contDiff hΩ (b.contDiff (n := 1))
    have hibp := eulerLagrangePhase_eq_strongForm_ibp hdim lam mu chi xi kappa alpha l Gc hM hl hΩ
      hρ_cd hρ_pos hρ_zero hρ_norm u d dFun hdFun hdVal vb
      (integrability_drive_bump hΩ hu hdFun vb b b.continuous hvb_val)
    rw [hSol vb] at hibp
    have hvol0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
          TauCeti.W1p.value vb x ∂volume = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [hpde x hx, zero_mul]
    rw [hvol0, zero_add] at hibp
    have hGcl : Gc * l ≠ 0 := mul_ne_zero hGc hl
    have hsurf0 : ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vb x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 :=
      (mul_eq_zero.mp hibp.symm).resolve_left hGcl
    have htr := TauCeti.PDE.smoothDomainTrace_ae_eq_of_continuousOn hdim hΩ
      b.continuous.continuousOn hvb_val
    have hcongr : ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vb x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) =
        ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
          conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
      refine integral_congr_ae ?_
      filter_upwards [htr] with x hx
      rw [hx]
    linarith
  have hflux_cont := continuous_conormalPhaseFlux alpha M hρ_cd hdFun
  have hle : conormalPhaseFlux alpha M ρ dFun x₀ ≤ 0 :=
    boundary_nonpos_of_integral_bump_nonpos hdim hΩ hflux_cont hx₀ (by
      obtain ⟨r₀, hr₀, h⟩ := hflux_int
      exact ⟨r₀, hr₀, fun r hr hr0 ↦ (h r hr hr0).le⟩)
  have hge : -conormalPhaseFlux alpha M ρ dFun x₀ ≤ 0 :=
    boundary_nonpos_of_integral_bump_nonpos hdim hΩ hflux_cont.neg hx₀ (by
      obtain ⟨r₀, hr₀, h⟩ := hflux_int
      refine ⟨r₀, hr₀, fun r hr hr0 ↦ ?_⟩
      let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
      have heq : (∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
          (-conormalPhaseFlux alpha M ρ dFun) x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
          -(∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
            conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
        rw [← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Pi.neg_apply]; ring)
      dsimp only at heq ⊢; rw [heq, h r hr hr0, neg_zero])
  exact le_antisymm hle (neg_nonpos.mp hge)

private lemma deriv_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hmin : IsLocalMin g 0) : 0 ≤ deriv (deriv g) 0 := by
  by_contra hneg
  push Not at hneg
  have hg1 : ContDiff ℝ 1 (deriv g) := by
    rw [show deriv g = fun t ↦ fderiv ℝ g t 1 from funext fun t ↦
      ((hg.differentiable (by decide)).differentiableAt.hasFDerivAt.hasDerivAt).deriv]
    exact (hg.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hg2 : Continuous (deriv (deriv g)) := by
    rw [show deriv (deriv g) = fun t ↦ fderiv ℝ (deriv g) t 1 from funext fun t ↦
      ((hg1.differentiable (by decide)).differentiableAt.hasFDerivAt.hasDerivAt).deriv]
    exact ((hg1.continuous_fderiv (by decide)).clm_apply continuous_const)
  have hd0 : deriv g 0 = 0 :=
    hmin.hasDerivAt_eq_zero ((hg.differentiable (by decide)).differentiableAt.hasDerivAt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((Metric.tendsto_nhds.mp hg2.continuousAt.tendsto) (-deriv (deriv g) 0 / 2)
      (by linarith))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.nhds_basis_ball.mem_iff.mp hmin
  set r : ℝ := min δ ε
  have hr_pos : 0 < r := lt_min hδ_pos hε_pos
  have hanti : StrictAntiOn (deriv g) (Metric.ball 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_ball 0 r) hg1.continuous.continuousOn fun t ht ↦ ?_
    have hlt : dist (deriv (deriv g) t) (deriv (deriv g) 0) < -deriv (deriv g) 0 / 2 :=
      hδ (Metric.ball_subset_ball (min_le_left _ _)
        ((Metric.isOpen_ball (x := (0 : ℝ)) (ε := r)).interior_eq ▸ ht))
    rw [Real.dist_eq] at hlt
    linarith [(abs_sub_lt_iff.mp hlt).1]
  have hanti_g : StrictAntiOn g (Set.Ico 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 r) hg.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Ico] at ht
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
    linarith [hanti (Metric.mem_ball_self hr_pos) ht_ball ht.1]
  have hlt_g : g (r / 2) < g 0 :=
    hanti_g ⟨le_rfl, hr_pos⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hle_g : g 0 ≤ g (r / 2) := hε (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith [min_le_right δ ε])
  linarith

private lemma divAnisoGrad_nonneg_of_isLocalMin {alpha : ℝ} (halpha : 0 ≤ alpha)
    {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.PosSemidef)
    {dFun : EuclideanSpace ℝ (Fin dim) → ℝ} (hd : ContDiff ℝ 2 dFun)
    {x₀ : EuclideanSpace ℝ (Fin dim)} (hmin : IsLocalMin dFun x₀) :
    0 ≤ divAnisoGrad alpha M dFun x₀ := by
  have hM_herm : M.IsHermitian := hM.isHermitian
  have hsym : (1 + alpha • M).IsSymm := by
    rw [IsSymm, transpose_add, transpose_one, transpose_smul,
      (isHermitian_iff_isSymm.mp hM_herm).eq]
  let b := hM_herm.eigenvectorBasis
  let ev := hM_herm.eigenvalues
  have hfd_cd : ∀ v : EuclideanSpace ℝ (Fin dim),
      ContDiff ℝ 1 (fun y ↦ fderiv ℝ dFun y v) := fun v ↦
    (hd.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hrow : ∀ i : Fin dim,
      (fun y ↦ ((1 + alpha • M).toEuclideanLin (gradient dFun y)).ofLp i) =
      fun y ↦ ∑ k : Fin dim, (1 + alpha * ev k) * (b k).ofLp i * fderiv ℝ dFun y (b k) := by
    intro i; ext y
    let wi : EuclideanSpace ℝ (Fin dim) :=
      (1 + alpha • M).toEuclideanLin (EuclideanSpace.single i (1 : ℝ))
    have h1 : ((1 + alpha • M).toEuclideanLin (gradient dFun y)).ofLp i =
        ⟪gradient dFun y, wi⟫_ℝ := by
      simp only [wi, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [hsym.apply i j]
    have h2 : ⟪gradient dFun y, wi⟫_ℝ = fderiv ℝ dFun y wi := InnerProductSpace.toDual_symm_apply
    have hwi : wi = ∑ k : Fin dim, ((1 + alpha * ev k) * (b k).ofLp i) • b k := by
      rw [← b.sum_repr wi]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [b.repr_apply_apply]
      have hev : (1 + alpha • M).toEuclideanLin (b k) = (1 + alpha * ev k) • b k := by
        have hMbk : M *ᵥ (b k).ofLp = ev k • (b k).ofLp := hM_herm.mulVec_eigenvectorBasis k
        apply WithLp.ofLp_injective 2; ext j
        have hj : (M *ᵥ (b k).ofLp) j = ev k * (b k).ofLp j := congrFun hMbk j
        simp only [Matrix.toLpLin_apply, mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply] at hj ⊢
        calc ∑ l : Fin dim, ((if j = l then (1 : ℝ) else 0) + alpha * M j l) * (b k).ofLp l
            = (∑ l : Fin dim, (if j = l then (1 : ℝ) else 0) * (b k).ofLp l) +
                alpha * ∑ l : Fin dim, M j l * (b k).ofLp l := by
              simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
          _ = (b k).ofLp j + alpha * (ev k * (b k).ofLp j) := by simp [hj]
          _ = (1 + alpha * ev k) * (b k).ofLp j := by ring
      have hsym_ip : ⟪b k, wi⟫_ℝ = ⟪(1 + alpha • M).toEuclideanLin (b k),
          EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
        simp only [wi, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
        rw [dotProduct_mulVec, ← mulVec_transpose, hsym.eq, dotProduct_comm]
      rw [hsym_ip, hev, real_inner_smul_left]
      simp [PiLp.inner_apply]
    rw [h1, h2, hwi, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hvec_diff : DifferentiableAt ℝ
      (fun y ↦ (1 + alpha • M).toEuclideanLin (gradient dFun y)) x₀ := by
    let L : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
      (1 + alpha • M).toEuclideanLin.toContinuousLinearMap
    exact (L.differentiable.comp ((InnerProductSpace.toDual ℝ _).symm.differentiable.comp
      ((hd.fderiv_right (m := 1) (by decide)).differentiable (by decide)))).differentiableAt
  rw [divAnisoGrad_def, TauCeti.PDE.divVec_eq_sum_single hvec_diff]
  have hterm : ∀ i : Fin dim,
      (fderiv ℝ (fun y ↦ ((1 + alpha • M).toEuclideanLin (gradient dFun y)).ofLp i) x₀)
        (EuclideanSpace.single i (1 : ℝ)) =
      ∑ k : Fin dim, (1 + alpha * ev k) * (b k).ofLp i *
        (fderiv ℝ (fun y ↦ fderiv ℝ dFun y (b k)) x₀) (EuclideanSpace.single i (1 : ℝ)) := by
    intro i; rw [hrow i]
    have hfd_sum := fderiv_fun_sum (u := Finset.univ)
      (A := fun k y ↦ (1 + alpha * ev k) * (b k).ofLp i * fderiv ℝ dFun y (b k)) (x := x₀)
      fun k _ ↦ ((hfd_cd (b k)).differentiable (by decide)).differentiableAt.const_mul _
    rw [hfd_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_const_mul (((hfd_cd (b k)).differentiable (by decide)).differentiableAt),
      smul_apply, smul_eq_mul]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hcol : ∑ i : Fin dim, (1 + alpha * ev k) * (b k).ofLp i *
      (fderiv ℝ (fun y ↦ fderiv ℝ dFun y (b k)) x₀) (EuclideanSpace.single i (1 : ℝ)) =
      (1 + alpha * ev k) * (fderiv ℝ (fun y ↦ fderiv ℝ dFun y (b k)) x₀) (b k) := by
    have hbk_eq : b k = ∑ i : Fin dim, (b k).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      apply WithLp.ofLp_injective 2; ext j
      simp [PiLp.ofLp_single, Pi.single_apply]
    calc ∑ i : Fin dim, (1 + alpha * ev k) * (b k).ofLp i *
          (fderiv ℝ (fun y ↦ fderiv ℝ dFun y (b k)) x₀) (EuclideanSpace.single i (1 : ℝ))
        = (1 + alpha * ev k) * ∑ i : Fin dim, (b k).ofLp i *
            (fderiv ℝ (fun y ↦ fderiv ℝ dFun y (b k)) x₀) (EuclideanSpace.single i (1 : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (1 + alpha * ev k) * (fderiv ℝ (fun y ↦ fderiv ℝ dFun y (b k)) x₀)
            (∑ i : Fin dim, (b k).ofLp i • EuclideanSpace.single i (1 : ℝ)) := by
          rw [map_sum]; refine congrArg ((1 + alpha * ev k) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [map_smul, smul_eq_mul]
      _ = (1 + alpha * ev k) * (fderiv ℝ (fun y ↦ fderiv ℝ dFun y (b k)) x₀) (b k) := by
          rw [← hbk_eq]
  rw [hcol]
  have hcoeff : 0 ≤ 1 + alpha * ev k := by
    have hevk : 0 ≤ ev k := hM.eigenvalues_nonneg k
    nlinarith
  have h2nd : 0 ≤ (fderiv ℝ (fun y ↦ fderiv ℝ dFun y (b k)) x₀) (b k) := by
    let g : ℝ → ℝ := fun t ↦ dFun (x₀ + t • b k)
    have hg_cd : ContDiff ℝ 2 g := hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hg_min : IsLocalMin g 0 := by
      have hcont : ContinuousAt (fun t : ℝ ↦ x₀ + t • b k) (0 : ℝ) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have ht0 : Tendsto (fun t : ℝ ↦ x₀ + t • b k) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
        simpa only [zero_smul, add_zero] using hcont.tendsto
      have hmin' : ∀ᶠ y in 𝓝 x₀, dFun x₀ ≤ dFun y := hmin
      simpa [IsLocalMin, IsMinFilter, g] using ht0.eventually hmin'
    have hdg1 : deriv g = fun t ↦ fderiv ℝ dFun (x₀ + t • b k) (b k) := by
      ext t
      have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • b k) (b k) t := by
        simpa using ((hasDerivAt_id t).smul_const (b k)).const_add x₀
      have hfd := ((hd.differentiable (by decide)).differentiableAt (x := x₀ + t • b k)).hasFDerivAt
      exact (hfd.comp_hasDerivAt t h1).deriv
    have hdg2 : deriv (deriv g) 0 = (fderiv ℝ (fun y ↦ fderiv ℝ dFun y (b k)) x₀) (b k) := by
      have hcomp : ((fun y ↦ fderiv ℝ dFun y (b k)) ∘ fun s : ℝ ↦ x₀ + s • b k) =
          fun s : ℝ ↦ fderiv ℝ dFun (x₀ + s • b k) (b k) := rfl
      rw [hdg1, ← hcomp]
      have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • b k) (b k) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b k)).const_add x₀
      have hfd := (((hfd_cd (b k)).differentiable (by decide)).differentiableAt
        (x := x₀ + (0 : ℝ) • b k)).hasFDerivAt
      simpa using (hfd.comp_hasDerivAt (0 : ℝ) h1).deriv
    rw [← hdg2]
    exact deriv_deriv_nonneg_of_isLocalMin hg_cd hg_min
  exact mul_nonneg hcoeff h2nd

/-- **End-to-end KKT strong-form derivation from energy minimization (Formulation 2.2 → 2.4)**:
any `C²` local minimizer `d ∈ W_in` of `w ↦ ℰ(u, w; M)` within `W_in = admissiblePhaseFieldSet dOld`
(with `α ≥ 0`, `M ≽ 0`, `l > 0`, `G_c > 0`) satisfies the complete elliptic KKT system on all of
`Ω` (including `{d = 0}`): `0 ≤ d ≤ d_old`, `-δ_d w ≥ 0` (`strongPhaseResidual ≤ 0`), Rice
complementarity `(-δ_d w)(d - d_old) = 0` (`d < d_old → strongPhaseResidual = 0`), and
homogeneous conormal flux `(I + α M) ∇d · n = 0` on `{x₀ ∈ ∂Ω | 0 < d(x₀) < d_old(x₀)}`. -/
theorem strongForm_kkt_of_isMin (hdim : 2 ≤ dim)
    (lam mu chi xi kappa alpha l Gc : ℝ) (halpha : 0 ≤ alpha)
    {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.PosSemidef)
    (hl : 0 < l) (hGc : 0 < Gc) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) (hu : ContDiff ℝ 1 u)
    (dOld d : TauCeti.W1p volume Ω 2) (hd : d ∈ admissiblePhaseFieldSet dOld)
    (hMin : IsLocalMinOn
      (fun w : TauCeti.W1p volume Ω 2 ↦
        coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau u w)
      (admissiblePhaseFieldSet dOld) d)
    (dOldFun dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    (hdOldCont : ContinuousOn dOldFun (closure (Ω : Set _))) (hdFun : ContDiff ℝ 2 dFun)
    (hdOldVal : TauCeti.W1p.value dOld =ᵐ[volume.restrict (Ω : Set _)] dOldFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun) :
    (∀ x ∈ (Ω : Set _), 0 ≤ dFun x ∧ dFun x ≤ dOldFun x) ∧
    (∀ x ∈ (Ω : Set _), strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x ≤ 0) ∧
    (∀ x ∈ (Ω : Set _),
      strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x * (dFun x - dOldFun x) = 0) ∧
    (∀ x ∈ (Ω : Set _), dFun x < dOldFun x →
      strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x = 0) ∧
    (∀ x₀ ∈ frontier (Ω : Set _), 0 < dFun x₀ → dFun x₀ < dOldFun x₀ →
      conormalPhaseFlux alpha M ρ dFun x₀ = 0) := by
  have hMsymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  obtain ⟨hd0_ae, hdOld_ae⟩ := (mem_admissiblePhaseFieldSet_iff dOld d).mp hd
  have h0_fun : ∀ᵐ x ∂(volume.restrict (Ω : Set _)), 0 ≤ dFun x := by
    filter_upwards [hd0_ae, hdVal] with x h1 h2; rwa [← h2]
  have hle_fun : ∀ᵐ x ∂(volume.restrict (Ω : Set _)), dFun x ≤ dOldFun x := by
    filter_upwards [hdOld_ae, hdVal, hdOldVal] with x h1 h2 h3; rwa [← h2, ← h3]
  have hd_bounds : ∀ x ∈ (Ω : Set _), 0 ≤ dFun x ∧ dFun x ≤ dOldFun x := by
    intro x hxΩ
    constructor
    · by_contra hlt; push Not at hlt
      let U0 : Set (EuclideanSpace ℝ (Fin dim)) := (Ω : Set _) ∩ {y | dFun y < 0}
      have hU0 : IsOpen U0 := Ω.isOpen.inter (isOpen_lt hdFun.continuous continuous_const)
      have hnull0 : volume U0 = 0 := by
        have hr : volume.restrict (Ω : Set _) U0 = 0 :=
          measure_mono_null (fun y hy ↦ not_le.mpr hy.2) (ae_iff.mp h0_fun)
        rwa [Measure.restrict_apply hU0.measurableSet,
          Set.inter_eq_left.mpr Set.inter_subset_left] at hr
      exact (hU0.measure_pos volume ⟨x, hxΩ, hlt⟩).ne' hnull0
    · by_contra hgt; push Not at hgt
      let U1 : Set (EuclideanSpace ℝ (Fin dim)) := (Ω : Set _) ∩ {y | dOldFun y < dFun y}
      have hU1 : IsOpen U1 := by
        rw [isOpen_iff_mem_nhds]
        intro y ⟨hyΩ, hygt⟩
        have hAt : ContinuousAt (fun z ↦ dFun z - dOldFun z) y :=
          (hdFun.continuous.continuousOn.sub (hdOldCont.mono subset_closure)).continuousAt
            (Ω.isOpen.mem_nhds hyΩ)
        filter_upwards [Ω.isOpen.mem_nhds hyΩ,
          hAt.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hygt))] with z hzΩ hzgt
        exact ⟨hzΩ, sub_pos.mp hzgt⟩
      have hnull1 : volume U1 = 0 := by
        have hr : volume.restrict (Ω : Set _) U1 = 0 :=
          measure_mono_null (fun y hy ↦ not_le.mpr hy.2) (ae_iff.mp hle_fun)
        rwa [Measure.restrict_apply hU1.measurableSet,
          Set.inter_eq_left.mpr Set.inter_subset_left] at hr
      exact (hU1.measure_pos volume ⟨x, hxΩ, hgt⟩).ne' hnull1
  have hPsiInt : IntegrableOn (fun x ↦
      psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) Ω volume :=
    ((((continuous_psiIsoPos_symGrad lam mu hu).add
      (continuous_psiAniso_symGrad chi xi M hu)).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure)
  have hPsiNegInt : IntegrableOn (fun x ↦ psiIsoNeg lam mu (isHermitian_symGrad u x)) Ω volume :=
    (((continuous_psiIsoNeg_symGrad lam mu hu).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure)
  obtain ⟨Md, hMd⟩ :=
    hΩ.isCompact_closure.exists_bound_of_continuousOn hdFun.continuous.continuousOn
  have hdBdd : ∀ᵐ x ∂(volume.restrict (Ω : Set _)), |TauCeti.W1p.value d x| ≤ Md := by
    filter_upwards [hdVal, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx]; exact hMd x (subset_closure hxΩ)
  have hVI : ∀ vd ∈ admissiblePhaseFieldSet dOld,
      (∃ Mvd : ℝ, ∀ᵐ x ∂(volume.restrict (Ω : Set _)), |TauCeti.W1p.value vd x| ≤ Mvd) →
      0 ≤ eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d (vd - d) :=
    fun vd hvd ⟨Mvd, hMvd⟩ ↦ eulerLagrangePhase_nonneg_of_isMin lam mu chi xi kappa alpha l Gc Md
      Mvd hMsymm hΩ.isBounded.measure_lt_top hl.ne' μN tau u dOld d vd hd hvd hMin hPsiInt
      hPsiNegInt hdBdd hMvd
  have hpos_nonpos := strongPhaseResidual_nonpos_on_pos_of_variationalIneq hdim lam mu chi xi kappa
    alpha l Gc hMsymm hl.ne' hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu dOld d hd dFun hdFun hdVal hVI
  have hlt_nonneg := strongPhaseResidual_nonneg_on_lt_of_variationalIneq hdim lam mu chi xi kappa
    alpha l Gc hMsymm hl.ne' hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu dOld d hd dOldFun dFun
    (hdOldCont.mono subset_closure) hdFun hdOldVal hdVal hVI
  have hall_nonpos : ∀ x ∈ (Ω : Set _),
      strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x ≤ 0 := by
    intro x hxΩ
    rcases lt_or_eq_of_le (hd_bounds x hxΩ).1 with hpos | hz
    · exact hpos_nonpos x hxΩ hpos
    · have hmin_x : IsLocalMin dFun x := by
        filter_upwards [Ω.isOpen.mem_nhds hxΩ] with y hyΩ
        rw [← hz]; exact (hd_bounds y hyΩ).1
      have hdiv := divAnisoGrad_nonneg_of_isLocalMin halpha hM hdFun hmin_x
      rw [strongPhaseResidual_def, ← hz, macaulayPos_eq_max, max_self, mul_zero, zero_mul,
        zero_add, deltaGammaL_def]
      have hnum : (dFun x - 1) - l ^ 2 * divAnisoGrad alpha M dFun x ≤ 0 := by
        nlinarith [sq_nonneg l]
      exact mul_nonpos_of_nonneg_of_nonpos hGc.le
        (mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hl.le) hnum)
  have hall_lt : ∀ x ∈ (Ω : Set _), dFun x < dOldFun x →
      strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x = 0 :=
    fun x hxΩ hlt ↦ le_antisymm (hall_nonpos x hxΩ) (hlt_nonneg x hxΩ hlt)
  have hcomp : ∀ x ∈ (Ω : Set _),
      strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x * (dFun x - dOldFun x) = 0 := by
    intro x hxΩ
    rcases lt_or_eq_of_le (hd_bounds x hxΩ).2 with hlt | heq
    · rw [hall_lt x hxΩ hlt, zero_mul]
    · rw [heq, sub_self, mul_zero]
  refine ⟨hd_bounds, hall_nonpos, hcomp, hall_lt,
    conormalPhaseFlux_eq_zero_of_strict_variationalIneq hdim lam mu chi xi kappa alpha l Gc
      hMsymm hl hGc hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu dOld d hd dOldFun dFun hdOldCont hdFun
      hdOldVal hdVal hVI⟩

end VariationalExtraction

/-! ### 2. Modular Crack Driving Force `D̃` and Irreversibility Sign (Section 2.5) -/

section ModularCrackDrivingForce

variable {dim : ℕ}

/-- Modular crack driving state function without threshold
`D̃(u; M)(x) = l * (Ψ^{iso,+}(ε(u)(x)) + Ψ^{aniso}(ε(u)(x); M)) / G_c`
(Section 2.5, Eq. (29)). -/
def crackDrivingForce (lam mu chi xi l Gc : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (x : EuclideanSpace ℝ (Fin dim)) : ℝ :=
  l * (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) / Gc

theorem crackDrivingForce_def (lam mu chi xi l Gc : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (x : EuclideanSpace ℝ (Fin dim)) :
    crackDrivingForce lam mu chi xi l Gc M u x =
      l * (psiIsoPos lam mu (isHermitian_symGrad u x) +
        psiAniso chi xi (symGrad u x) M) / Gc := by rfl

/-- Nonnegativity of `crackDrivingForce` for structural tensors `M = a ⊗ a` under standard
nonnegative constitutive parameters `λ, μ, χ, Ξ, l, G_c ≥ 0`. -/
theorem crackDrivingForce_nonneg {lam mu chi xi l Gc : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hchi : 0 ≤ chi) (hxi : 0 ≤ xi) (hl : 0 ≤ l) (hGc : 0 ≤ Gc) (a : Fin dim → ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (x : EuclideanSpace ℝ (Fin dim)) :
    0 ≤ crackDrivingForce lam mu chi xi l Gc (structuralTensor a) u x := by
  rw [crackDrivingForce_def]
  have h1 := psiIsoPos_nonneg hlam hmu (isHermitian_symGrad u x)
  have h2 := psiAniso_structuralTensor_nonneg hchi hxi (isSymm_symGrad u x) a
  positivity

private lemma inv5_nonneg_of_isSymm_posSemidef {ε M : Matrix (Fin dim) (Fin dim) ℝ}
    (hε : ε.IsSymm) (hM : M.PosSemidef) : 0 ≤ inv5 ε M := by
  rw [inv5_def]
  have hM_symm : ∀ a b, M b a = M a b := fun a b ↦
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).1.apply b a).symm
  have hsum : (ε * ε * M).trace =
      ∑ k : Fin dim, dotProduct (fun i ↦ ε k i) (M.mulVec (fun j ↦ ε k j)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, mulVec,
      Finset.sum_mul, Finset.mul_sum]
    calc (∑ i : Fin dim, ∑ j : Fin dim, ∑ k : Fin dim, ε i k * ε k j * M j i)
        = ∑ i : Fin dim, ∑ k : Fin dim, ∑ j : Fin dim, ε i k * ε k j * M j i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin dim, ∑ i : Fin dim, ∑ j : Fin dim, ε i k * ε k j * M j i := Finset.sum_comm
      _ = ∑ k : Fin dim, ∑ i : Fin dim, ∑ j : Fin dim, ε k i * (M i j * ε k j) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hε.apply i k, hM_symm j i]; ring
  rw [hsum]
  exact Finset.sum_nonneg fun k _ ↦ (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 _

/-- Nonnegativity of `crackDrivingForce` for any positive semidefinite structural tensor `M`. -/
theorem crackDrivingForce_nonneg_of_posSemidef {lam mu chi xi l Gc : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hchi : 0 ≤ chi) (hxi : 0 ≤ xi) (hl : 0 ≤ l) (hGc : 0 ≤ Gc)
    {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.PosSemidef)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (x : EuclideanSpace ℝ (Fin dim)) :
    0 ≤ crackDrivingForce lam mu chi xi l Gc M u x := by
  rw [crackDrivingForce_def]
  have h1 := psiIsoPos_nonneg hlam hmu (isHermitian_symGrad u x)
  have h5 := inv5_nonneg_of_isSymm_posSemidef (isSymm_symGrad u x) hM
  have h2 : 0 ≤ psiAniso chi xi (symGrad u x) M := by
    rw [psiAniso_def]; have h4sq : 0 ≤ inv4 (symGrad u x) M ^ 2 := sq_nonneg _; nlinarith
  positivity

/-- Scaling identity relating `crackDrivingForce` to the energetic crack driving sum
`Ψ^{iso,+} + Ψ^{aniso}` (Section 2.5, Eq. (29)). -/
theorem crackDrivingForce_mul_scale {lam mu chi xi l Gc : ℝ} (hGc : Gc ≠ 0)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (x : EuclideanSpace ℝ (Fin dim)) :
    Gc * crackDrivingForce lam mu chi xi l Gc M u x =
      l * (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) := by
  rw [crackDrivingForce_def]; field_simp [hGc]

/-- Negative functional derivative `-δ_d w = -(2 (1 - κ) d_+ (Ψ^{iso,+} + Ψ^{aniso}) + G_c δ_d γ_l)`
appearing in the KKT complementarity conditions (Formulation 2.4, Eqs. (30)–(32b), and
`\label{29_H1}`). -/
def negDeltaW (lam mu chi xi kappa alpha l Gc : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) : ℝ :=
  -strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x

theorem negDeltaW_def (lam mu chi xi kappa alpha l Gc : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) :
    negDeltaW lam mu chi xi kappa alpha l Gc M u dFun x =
      -strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x := by rfl

/-- Expanded form `-δ_d w = (κ - 1) 2 d_+ (Ψ^{iso,+} + Ψ^{aniso}) - G_c δ_d γ_l`. -/
theorem negDeltaW_eq_expanded (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) :
    negDeltaW lam mu chi xi kappa alpha l Gc M u dFun x =
      (kappa - 1) * 2 * macaulayPos (dFun x) *
          (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) -
        Gc * deltaGammaL l alpha M dFun x := by
  rw [negDeltaW_def, strongPhaseResidual_def]; ring

/-- Modular form `(l / G_c) (-δ_d w) = -2 (1 - κ) d_+ D̃ - l δ_d γ_l` linking Formulation 2.4 to
the modular crack driving force `D̃` (Section 2.5, Eqs. (28), (29)). -/
theorem negDeltaW_eq_modular {lam mu chi xi kappa alpha l Gc : ℝ} (hGc : Gc ≠ 0)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) :
    (l / Gc) * negDeltaW lam mu chi xi kappa alpha l Gc M u dFun x =
      -2 * (1 - kappa) * macaulayPos (dFun x) * crackDrivingForce lam mu chi xi l Gc M u x -
        l * deltaGammaL l alpha M dFun x := by
  rw [negDeltaW_def, strongPhaseResidual_def, crackDrivingForce_def]; field_simp [hGc]; ring

/-- Exact irreversibility gap formula under the history-driven PDE `strongPhaseHistoryResidual = 0`:
`-δ_d w = 2 (1 - κ) (G_c / l) d_+ (H - D̃)` (Section 2.5, Eqs. (29)–(31)). -/
theorem negDeltaW_eq_history_gap {lam mu chi xi kappa alpha l Gc : ℝ} (hl : l ≠ 0) (hGc : Gc ≠ 0)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (H dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim))
    (hPDE : strongPhaseHistoryResidual l alpha kappa M H dFun x = 0) :
    negDeltaW lam mu chi xi kappa alpha l Gc M u dFun x =
      2 * (1 - kappa) * (Gc / l) * macaulayPos (dFun x) *
        (H x - crackDrivingForce lam mu chi xi l Gc M u x) := by
  have h1 := strongPhaseHistoryResidual_eq_deltaGammaL l alpha kappa hl M H dFun x
  rw [hPDE] at h1
  have hdelta : deltaGammaL l alpha M dFun x =
      -(2 * (1 - kappa) * H x * macaulayPos (dFun x)) / l := by field_simp [hl]; linarith
  rw [negDeltaW_eq_expanded, hdelta, crackDrivingForce_def]; field_simp [hl, hGc]; ring

/-- **Thermodynamic irreversibility sign under the history PDE (Eq. (31))**:
when `0 < l`, `0 < G_c`, `κ ≤ 1`, and `d` solves the history PDE with `D̃ ≤ H`, then `-δ_d w ≥ 0`
(strictly positive on `{d > 0}` whenever `κ < 1` and `D̃ < H`, and zero when `H = D̃`). -/
theorem negDeltaW_nonneg_of_historyPDE {lam mu chi xi kappa alpha l Gc : ℝ} (hl : 0 < l)
    (hGc : 0 < Gc) (hkappa : kappa ≤ 1) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (H dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim))
    (hPDE : strongPhaseHistoryResidual l alpha kappa M H dFun x = 0)
    (hDom : crackDrivingForce lam mu chi xi l Gc M u x ≤ H x) :
    0 ≤ negDeltaW lam mu chi xi kappa alpha l Gc M u dFun x := by
  rw [negDeltaW_eq_history_gap hl.ne' hGc.ne' M u H dFun x hPDE]
  have h1 : 0 ≤ 1 - kappa := sub_nonneg.mpr hkappa
  have h2 : 0 ≤ Gc / l := div_nonneg hGc.le hl.le
  have h3 : 0 ≤ macaulayPos (dFun x) := macaulayPos_nonneg (dFun x)
  have h4 : 0 ≤ H x - crackDrivingForce lam mu chi xi l Gc M u x := sub_nonneg.mpr hDom
  positivity

/-- When the history variable equals the current crack driving force (`H = D̃`), the history PDE
yields exact energetic equilibrium `-δ_d w = 0`. -/
theorem negDeltaW_eq_zero_of_historyPDE_eq {lam mu chi xi kappa alpha l Gc : ℝ}
    (hl : l ≠ 0) (hGc : Gc ≠ 0) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (H dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim))
    (hPDE : strongPhaseHistoryResidual l alpha kappa M H dFun x = 0)
    (hEq : H x = crackDrivingForce lam mu chi xi l Gc M u x) :
    negDeltaW lam mu chi xi kappa alpha l Gc M u dFun x = 0 := by
  rw [negDeltaW_eq_history_gap hl hGc M u H dFun x hPDE, hEq, sub_self, mul_zero]

end ModularCrackDrivingForce

end Papers.arxiv_1905_07519
