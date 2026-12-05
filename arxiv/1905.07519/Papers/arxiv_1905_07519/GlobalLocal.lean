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
public import Papers.arxiv_1905_07519.RobinCoupling
public import Papers.arxiv_1905_07519.StrongFormPDE
public import Papers.arxiv_1905_07519.Variational
public import TauCeti.Analysis.Sobolev.W1p.Gluing
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Domain Decomposition and Global-Local Variational Formulation

Formalization of the non-overlapping domain decomposition and Global-Local variational formulation
from Section 3.1–3.3 of `arXiv:1905.07519` (`sec3.tex`):

1. **Non-overlapping domain decomposition (Section 3.1, Eqs. `\label{uLC}`–`\label{compact_gl0}`)**:
   complementary intact energy `complementaryEnergy` (`\widehat{ℰ}_C`), literal printed variant
   `complementaryEnergyWithUnitGrad` (`w(ε, 1, 1; M)`), local fracture energy `localEnergy`
   (`\widehat{ℰ}_L`), additive partition equivalence `coupledEnergy_eq_domainDecompEnergy` via
   `TauCeti.W1p.restrictL`, Sobolev collar gluing `exists_glued_phaseField_of_collar` via
   `TauCeti.W1p.exists_glue`, and the Localized Lagrange Multipliers saddle-point functional
   `saddlePointDecompEnergy` with `L²(Γ)` stationarity equivalent to `(C₁)`–`(C₃)`.
2. **Global-Local formulation & fictitious reduction (Sections 3.2–3.3, Eqs. `\label{ugfc}`–
   `\label{lambdaF1}`)**: global/fictitious elastic energies, `globalLocalEnergy` (`\widetilde{ℰ}`),
   prolongation energy equivalence `prolongation_elastic_energy_eq`, Global-Local vs single-scale
   equivalence `globalLocalEnergy_eq_coupledEnergy`, weak forms `(G)`, `(L)`, `(G₁)`, `(G₂)`, and
   Gauss–Green boundary reduction `fictitious_gaussGreen_boundary` of the fictitious integral.

## Main declarations

- **Domain decomposition & Sobolev gluing**:
  `Papers.arxiv_1905_07519.complementaryEnergy`,
  `Papers.arxiv_1905_07519.complementaryEnergyWithUnitGrad`,
  `Papers.arxiv_1905_07519.localEnergy`, `Papers.arxiv_1905_07519.domainDecompEnergy`,
  `Papers.arxiv_1905_07519.coupledEnergy_eq_domainDecompEnergy`,
  `Papers.arxiv_1905_07519.exists_glued_phaseField_of_collar`.
- **Localized Lagrange multipliers**: `Papers.arxiv_1905_07519.complementaryLagrangian`,
  `Papers.arxiv_1905_07519.localLagrangian`, `Papers.arxiv_1905_07519.interfaceEnergy`,
  `Papers.arxiv_1905_07519.saddlePointDecompEnergy`,
  `Papers.arxiv_1905_07519.saddlePointDecompEnergy_eq_domainDecompEnergy_of_isCoupledState`,
  `Papers.arxiv_1905_07519.saddlePoint_stationarity_iff_isCoupledState`.
- **Global-Local energy & weak forms**: `Papers.arxiv_1905_07519.globalElasticEnergy`,
  `Papers.arxiv_1905_07519.fictitiousElasticEnergy`,
  `Papers.arxiv_1905_07519.globalLocalEnergy`,
  `Papers.arxiv_1905_07519.prolongation_elastic_energy_eq`,
  `Papers.arxiv_1905_07519.globalLocalEnergy_eq_domainDecompEnergy`,
  `Papers.arxiv_1905_07519.globalLocalEnergy_eq_coupledEnergy`,
  `Papers.arxiv_1905_07519.globalWeakForm`, `Papers.arxiv_1905_07519.localMechWeakForm`,
  `Papers.arxiv_1905_07519.localPhaseWeakForm`,
  `Papers.arxiv_1905_07519.localPhaseWeakForm_eq_phaseFieldResidualPos`,
  `Papers.arxiv_1905_07519.globalPartitionedWeakForm`,
  `Papers.arxiv_1905_07519.fictitiousMultiplierWeakForm`,
  `Papers.arxiv_1905_07519.fictitious_gaussGreen_boundary`,
  `Papers.arxiv_1905_07519.globalWeakForm_iff_globalPartitionedWeakForm`.

## Source correspondence

Formalizes Sections 3.1–3.3 of `arXiv:1905.07519` (`sec3.tex`):
- Section 3.1 (`\label{E1}`–`\label{compact_gl0}`): non-overlapping domain decomposition and
  Localized Lagrange Multipliers saddle-point formulation.
- Section 3.2 (`\label{ugfc}`, `\label{EGL}`, `\label{form_5}`, `\label{GL}`): Global-Local
  prolongation energy identity and five-part Global-Local functional.
- Section 3.3 (`\label{Global}`, `\label{alLoc}`, `\label{Coupl1}`–`\label{Coupl3}`,
  `\label{OmegaF}`–`\label{lambdaF1}`): global, local, and coupling weak forms plus divergence
  theorem transformation of the fictitious domain integral.

## Formalization notes

See `Papers/arxiv-1905.07519/README.md` (`## Formalization Notes`) and
`Papers.arxiv_1905_07519.GlobalLocalAnalysis`: `sec3.tex` (`\label{E1}`, `\label{E11}`,
`\label{E11pE21pE3}`, `\label{ugfc}`, `\label{EGL}`) evaluates the intact energy density with
`∇d = 1` (`w(ε, 1, 1; M)`, modeled in `complementaryEnergyWithUnitGrad`) rather than `∇d = 0`
(`complementaryEnergy`, matching Formulation `\label{form_5}`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_1905_07519

/-! ### 1. Non-Overlapping Domain Decomposition and Sobolev Gluing (Section 3.1) -/

section DomainDecomposition

variable {dim : ℕ}

private lemma symGrad_eqOn_of_eqOn {u v : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    {V : Opens (EuclideanSpace ℝ (Fin dim))} (huv : Set.EqOn u v (V : Set _)) :
    Set.EqOn (symGrad u) (symGrad v) (V : Set _) := by
  intro x hx
  have hev : u =ᶠ[𝓝 x] v := eventually_of_mem (V.isOpen.mem_nhds hx) huv
  have hfd : fderiv ℝ u x = fderiv ℝ v x := hev.fderiv_eq
  rw [symGrad_def, symGrad_def, Matrix.deformationMatrix_def, Matrix.deformationMatrix_def, hfd]

private lemma wBulk_congr_symGrad (lam mu chi xi kappa d₁ d₂ : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {ε₁ ε₂ : Matrix (Fin dim) (Fin dim) ℝ}
    (h₁ : ε₁.IsHermitian) (h₂ : ε₂.IsHermitian) (hd : d₁ = d₂) (hε : ε₁ = ε₂) :
    wBulk lam mu chi xi kappa d₁ h₁ M = wBulk lam mu chi xi kappa d₂ h₂ M := by
  subst hd hε
  rfl

private lemma gradient_ae_eq_zero_of_value_ae_eq_const
    {Ω V : Opens (EuclideanSpace ℝ (Fin dim))} (hV : V ≤ Ω) (c : ℝ)
    {d : TauCeti.W1p volume Ω 2}
    (hd : ∀ᵐ x ∂(volume.restrict (V : Set _)), TauCeti.W1p.value d x = c) :
    ∀ᵐ x ∂(volume.restrict (V : Set _)), TauCeti.W1p.gradient d x = 0 := by
  have hconst : TauCeti.HasWeakFDerivOn volume V (TauCeti.W1p.value d) 0 :=
    (TauCeti.hasWeakFDerivOn_iff.2 fun _ ↦
      TauCeti.hasWeakLineDerivOn_const c).congr_ae (EventuallyEq.symm hd)
  filter_upwards [((TauCeti.W1p.hasWeakFDerivOn d).mono hV).ae_eq hconst] with x hx
  have hself : ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient d x⟫_ℝ = 0 := by
    have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ ↦
      L (TauCeti.W1p.gradient d x)) hx
    simpa [innerSL_apply_apply] using h0
  exact inner_self_eq_zero.mp hself

private lemma setIntegral_partition_open {Ω Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin dim))}
    (h₁ : Ω₁ ≤ Ω) (h₂ : Ω₂ ≤ Ω)
    (hDisj : Disjoint (Ω₁ : Set (EuclideanSpace ℝ (Fin dim)))
      (Ω₂ : Set (EuclideanSpace ℝ (Fin dim))))
    (hNull : volume ((Ω : Set (EuclideanSpace ℝ (Fin dim))) \
      ((Ω₁ : Set (EuclideanSpace ℝ (Fin dim))) ∪ (Ω₂ : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    {f : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hf₁ : IntegrableOn f (Ω₁ : Set _) volume) (hf₂ : IntegrableOn f (Ω₂ : Set _) volume) :
    ∫ x in (Ω : Set _), f x ∂volume =
      (∫ x in (Ω₁ : Set _), f x ∂volume) + ∫ x in (Ω₂ : Set _), f x ∂volume := by
  have hAe : (Ω : Set (EuclideanSpace ℝ (Fin dim))) =ᵐ[volume]
      (Ω₁ : Set (EuclideanSpace ℝ (Fin dim))) ∪ (Ω₂ : Set (EuclideanSpace ℝ (Fin dim))) := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨hNull, ?_⟩
    rw [Set.sdiff_eq_empty.mpr (Set.union_subset h₁ h₂), measure_empty]
  rw [setIntegral_congr_set hAe, setIntegral_union hDisj Ω₂.isOpen.measurableSet hf₁ hf₂]

/-- Intact complementary-domain elastic energy `\widehat{ℰ}_C(u_C; M)` with `d ≡ 1, ∇d = 0`,
matching Formulation 3.1 (`\label{form_5}`):
`∫_{Ω_C} w_bulk(ε(u_C), 1; M) dx - ∫ ⟨τ̄, u_C⟩ dμ_{NC}`. -/
def complementaryEnergy (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩC : Opens (EuclideanSpace ℝ (Fin dim))) (μNC : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) : ℝ :=
  ∫ x in (ΩC : Set _), wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uC x) M ∂volume -
    ∫ x, ⟪tau x, uC x⟫_ℝ ∂μNC

theorem complementaryEnergy_def (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩC : Opens (EuclideanSpace ℝ (Fin dim))) (μNC : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) :
    complementaryEnergy lam mu chi xi kappa M ΩC μNC tau uC =
      ∫ x in (ΩC : Set _), wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uC x) M ∂volume -
        ∫ x, ⟪tau x, uC x⟫_ℝ ∂μNC := by rfl

/-- Intact rewriting of `complementaryEnergy` using undegraded isotropic and anisotropic
elastic energies `Ψ^{iso}(ε(u_C)) + Ψ^{aniso}(ε(u_C); M)`. -/
theorem complementaryEnergy_eq_intact (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin dim)))
    (μNC : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) :
    complementaryEnergy lam mu chi xi kappa M ΩC μNC tau uC =
      ∫ x in (ΩC : Set _), (psiIso lam mu (symGrad uC x) +
        psiAniso chi xi (symGrad uC x) M) ∂volume - ∫ x, ⟪tau x, uC x⟫_ℝ ∂μNC := by
  rw [complementaryEnergy_def]
  congr 1
  refine setIntegral_congr_fun ΩC.isOpen.measurableSet fun x _ ↦ ?_
  rw [wBulk_one, psiTotal_def]

/-- When `Ω_C` has finite measure, `complementaryEnergy` equals `coupledEnergy` evaluated at
the intact constant phase field `d ≡ 1`. -/
theorem complementaryEnergy_eq_coupledEnergy_const_one (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin dim)))
    (hΩC : volume (ΩC : Set (EuclideanSpace ℝ (Fin dim))) < ⊤)
    (μNC : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) :
    have : Fact (volume (ΩC : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) := ⟨hΩC⟩
    complementaryEnergy lam mu chi xi kappa M ΩC μNC tau uC =
      coupledEnergy lam mu chi xi kappa alpha l Gc M ΩC μNC tau uC (TauCeti.W1p.const 1) := by
  intro _
  have h1Val : TauCeti.W1p.value (TauCeti.W1p.const 1 : TauCeti.W1p volume ΩC 2) =ᵐ[
      volume.restrict (ΩC : Set _)] fun _ ↦ (1 : ℝ) := by
    rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
  have h1Grad : TauCeti.W1p.gradient (TauCeti.W1p.const 1 : TauCeti.W1p volume ΩC 2) =ᵐ[
      volume.restrict (ΩC : Set _)] 0 := by
    rw [TauCeti.W1p.gradient_const]; exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin dim)) 2 _
  rw [coupledEnergy_def, complementaryEnergy_def]
  have hB : (∫ x in (ΩC : Set _), wBulk lam mu chi xi kappa
        (TauCeti.W1p.value (TauCeti.W1p.const 1 : TauCeti.W1p volume ΩC 2) x)
        (isHermitian_symGrad uC x) M ∂volume) =
      ∫ x in (ΩC : Set _), wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uC x) M ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [h1Val] with x hx
    rw [hx]
  have hG : (∫ x in (ΩC : Set _), gammaTotal alpha l
        (TauCeti.W1p.value (TauCeti.W1p.const 1 : TauCeti.W1p volume ΩC 2) x)
        (TauCeti.W1p.gradient (TauCeti.W1p.const 1 : TauCeti.W1p volume ΩC 2) x).ofLp M ∂volume) =
      0 := by
    have h0 : (fun x ↦ gammaTotal alpha l
        (TauCeti.W1p.value (TauCeti.W1p.const 1 : TauCeti.W1p volume ΩC 2) x)
        (TauCeti.W1p.gradient (TauCeti.W1p.const 1 : TauCeti.W1p volume ΩC 2) x).ofLp M) =ᵐ[
        volume.restrict (ΩC : Set _)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h1Val, h1Grad] with x hv hg
      rw [hv, hg, Pi.zero_apply, WithLp.ofLp_zero, gammaTotal_def, gammaIso_def, gammaAniso_def]
      simp
    rw [integral_congr_ae h0, integral_zero]
  rw [hB, hG, mul_zero, add_zero]

/-- Literal printed complementary energy `\int_{Ω_C} w(ε_C, 1, 1; M) dx - ∫ ⟨τ̄, u_C⟩ dμ_{NC}`
from `sec3.tex:72,119,146` evaluating `∇d` at `1` instead of `0`. -/
def complementaryEnergyWithUnitGrad (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin dim)))
    (μNC : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) : ℝ :=
  ∫ x in (ΩC : Set _), totalPseudoEnergyDensity lam mu chi xi kappa alpha l Gc M
      (symGrad uC x) (isHermitian_symGrad uC x) 1 (fun _ ↦ 1) ∂volume -
    ∫ x, ⟪tau x, uC x⟫_ℝ ∂μNC

theorem complementaryEnergyWithUnitGrad_def (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin dim)))
    (μNC : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) :
    complementaryEnergyWithUnitGrad lam mu chi xi kappa alpha l Gc M ΩC μNC tau uC =
      ∫ x in (ΩC : Set _), totalPseudoEnergyDensity lam mu chi xi kappa alpha l Gc M
          (symGrad uC x) (isHermitian_symGrad uC x) 1 (fun _ ↦ 1) ∂volume -
        ∫ x, ⟪tau x, uC x⟫_ℝ ∂μNC := by rfl

/-- Local fracture energy `\widehat{ℰ}_L(u_L, d_L; M) = ∫_{Ω_L} w(ε(u_L), d_L, ∇d_L; M) dx`
with zero external body/traction load (Section 3.1, Eq. `\label{E2}`). -/
def localEnergy (lam mu chi xi kappa alpha l Gc : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩL : Opens (EuclideanSpace ℝ (Fin dim)))
    (uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2) : ℝ :=
  coupledEnergy lam mu chi xi kappa alpha l Gc M ΩL 0 0 uL dL

theorem localEnergy_def (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩL : Opens (EuclideanSpace ℝ (Fin dim)))
    (uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2) :
    localEnergy lam mu chi xi kappa alpha l Gc M ΩL uL dL =
      coupledEnergy lam mu chi xi kappa alpha l Gc M ΩL 0 0 uL dL := by rfl

/-- Non-overlapping domain-decomposition energy functional
`\widehat{ℰ}(u_C, u_L, d_L; M) = \widehat{ℰ}_C(u_C; M) + \widehat{ℰ}_L(u_L, d_L; M)`
(Section 3.1, Eq. `\label{E1pE2}`). -/
def domainDecompEnergy (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩC ΩL : Opens (EuclideanSpace ℝ (Fin dim)))
    (μNC : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2) : ℝ :=
  complementaryEnergy lam mu chi xi kappa M ΩC μNC tau uC +
    localEnergy lam mu chi xi kappa alpha l Gc M ΩL uL dL

theorem domainDecompEnergy_def (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩC ΩL : Opens (EuclideanSpace ℝ (Fin dim)))
    (μNC : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2) :
    domainDecompEnergy lam mu chi xi kappa alpha l Gc M ΩC ΩL μNC tau uC uL dL =
      complementaryEnergy lam mu chi xi kappa M ΩC μNC tau uC +
        localEnergy lam mu chi xi kappa alpha l Gc M ΩL uL dL := by rfl

/-- **Exact single-scale ↔ domain-decomposition energy equivalence (`\label{uLC}`, `\label{dLC}`,
`\label{E1pE2}`)**: if `Ω = Ω_C ∪ Γ ∪ Ω_L` up to Lebesgue-null `Γ`, `u` matches `u_C` on `Ω_C`
(and `μ_{NC}`-a.e.) and `u_L` on `Ω_L`, and `d ∈ H¹(Ω)` satisfies `d ≡ 1` a.e. on intact `Ω_C` with
restriction `d_L = d|_{Ω_L}`, then `ℰ(u, d; M) = \widehat{ℰ}(u_C, u_L, d_L; M)`. -/
theorem coupledEnergy_eq_domainDecompEnergy (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {Ω ΩC ΩL : Opens (EuclideanSpace ℝ (Fin dim))} (hΩC : ΩC ≤ Ω) (hΩL : ΩL ≤ Ω)
    (hDisj : Disjoint (ΩC : Set (EuclideanSpace ℝ (Fin dim)))
      (ΩL : Set (EuclideanSpace ℝ (Fin dim))))
    (hNull : volume ((Ω : Set (EuclideanSpace ℝ (Fin dim))) \
      ((ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪ (ΩL : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    (μNC : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u uC uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (huC : Set.EqOn u uC (ΩC : Set _)) (huL : Set.EqOn u uL (ΩL : Set _))
    (huN : u =ᵐ[μNC] uC) (d : TauCeti.W1p volume Ω 2)
    (hdIntact : ∀ᵐ x ∂(volume.restrict (ΩC : Set _)), TauCeti.W1p.value d x = 1)
    (hBulkC : IntegrableOn (fun x ↦ wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
      (isHermitian_symGrad u x) M) (ΩC : Set _) volume)
    (hBulkL : IntegrableOn (fun x ↦ wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
      (isHermitian_symGrad u x) M) (ΩL : Set _) volume)
    (hFracC : IntegrableOn (fun x ↦ gammaTotal alpha l (TauCeti.W1p.value d x)
      (TauCeti.W1p.gradient d x).ofLp M) (ΩC : Set _) volume)
    (hFracL : IntegrableOn (fun x ↦ gammaTotal alpha l (TauCeti.W1p.value d x)
      (TauCeti.W1p.gradient d x).ofLp M) (ΩL : Set _) volume) :
    coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μNC tau u d =
      domainDecompEnergy lam mu chi xi kappa alpha l Gc M ΩC ΩL μNC tau uC uL
        (TauCeti.W1p.restrictL hΩL d) := by
  let dL : TauCeti.W1p volume ΩL 2 := TauCeti.W1p.restrictL hΩL d
  have hGradC : ∀ᵐ x ∂(volume.restrict (ΩC : Set _)), TauCeti.W1p.gradient d x = 0 :=
    gradient_ae_eq_zero_of_value_ae_eq_const hΩC 1 hdIntact
  have hValL : TauCeti.W1p.value dL =ᵐ[volume.restrict (ΩL : Set _)] TauCeti.W1p.value d :=
    TauCeti.W1p.value_restrictL_ae hΩL d
  have hGradL : TauCeti.W1p.gradient dL =ᵐ[volume.restrict (ΩL : Set _)] TauCeti.W1p.gradient d :=
    TauCeti.W1p.gradient_restrictL_ae hΩL d
  have hBulkSplit := setIntegral_partition_open hΩC hΩL hDisj hNull hBulkC hBulkL
  have hFracSplit := setIntegral_partition_open hΩC hΩL hDisj hNull hFracC hFracL
  have hBulkC_eq : (∫ x in (ΩC : Set _), wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
        (isHermitian_symGrad u x) M ∂volume) =
      ∫ x in (ΩC : Set _), wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uC x) M ∂volume := by
    refine setIntegral_congr_ae ΩC.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' ΩC.isOpen.measurableSet).mp hdIntact] with x hx hxC
    exact wBulk_congr_symGrad lam mu chi xi kappa _ _ M _ _ (hx hxC)
      (symGrad_eqOn_of_eqOn huC hxC)
  have hBulkL_eq : (∫ x in (ΩL : Set _), wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
        (isHermitian_symGrad u x) M ∂volume) =
      ∫ x in (ΩL : Set _), wBulk lam mu chi xi kappa (TauCeti.W1p.value dL x)
        (isHermitian_symGrad uL x) M ∂volume := by
    refine setIntegral_congr_ae ΩL.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' ΩL.isOpen.measurableSet).mp hValL] with x hx hxL
    exact wBulk_congr_symGrad lam mu chi xi kappa _ _ M _ _ (hx hxL).symm
      (symGrad_eqOn_of_eqOn huL hxL)
  have hFracC0 : (∫ x in (ΩC : Set _), gammaTotal alpha l (TauCeti.W1p.value d x)
        (TauCeti.W1p.gradient d x).ofLp M ∂volume) = 0 := by
    have h0 : (fun x ↦ gammaTotal alpha l (TauCeti.W1p.value d x)
        (TauCeti.W1p.gradient d x).ofLp M) =ᵐ[volume.restrict (ΩC : Set _)] fun _ ↦ 0 := by
      filter_upwards [hdIntact, hGradC] with x hv hg
      rw [hv, hg, WithLp.ofLp_zero, gammaTotal_def, gammaIso_def, gammaAniso_def]
      simp
    rw [integral_congr_ae h0, integral_zero]
  have hFracL_eq : (∫ x in (ΩL : Set _), gammaTotal alpha l (TauCeti.W1p.value d x)
        (TauCeti.W1p.gradient d x).ofLp M ∂volume) =
      ∫ x in (ΩL : Set _), gammaTotal alpha l (TauCeti.W1p.value dL x)
        (TauCeti.W1p.gradient dL x).ofLp M ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hValL, hGradL] with x hv hg
    rw [hv, hg]
  have hLoad : ∫ x, ⟪tau x, u x⟫_ℝ ∂μNC = ∫ x, ⟪tau x, uC x⟫_ℝ ∂μNC := by
    refine integral_congr_ae ?_
    filter_upwards [huN] with x hx
    rw [hx]
  rw [coupledEnergy_def, hBulkSplit, hFracSplit, hBulkC_eq, hBulkL_eq, hFracC0, zero_add,
    hFracL_eq, hLoad, domainDecompEnergy_def, complementaryEnergy_def, localEnergy_def,
    coupledEnergy_def]
  simp only [integral_zero_measure, sub_zero]
  ring

/-- **Sobolev gluing for the domain-decomposition equivalence (`\label{DD0}`)**:
if `{Ω_C, Ω_{col}}` is an open cover of `Ω` containing `Ω_L ⊆ Ω_{col}` and a local admissible
phase field `d_{col} ∈ H¹(Ω_{col})` is intact (`d_{col} = 1` a.e.) on the overlap collar
`Ω_C ∩ Ω_{col}`, then `TauCeti.W1p.exists_glue` extends `d_{col}` by `1` to a global phase field
`d ∈ admissiblePhaseFieldSet d_old ⊆ H¹(Ω)` matching `1` on `Ω_C` and restricting to
`d_L = d_{col}|_{Ω_L}` on `Ω_L`. -/
theorem exists_glued_phaseField_of_collar
    {Ω ΩC ΩL ΩCol : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩC : ΩC ≤ Ω) (hΩL : ΩL ≤ Ω) (hLCol : ΩL ≤ ΩCol) (hCol : ΩCol ≤ Ω)
    (hCov : Ω ≤ ΩC ⊔ ΩCol)
    (hΩCfin : volume (ΩC : Set (EuclideanSpace ℝ (Fin dim))) < ⊤)
    (dOld : TauCeti.W1p volume Ω 2) (dCol : TauCeti.W1p volume ΩCol 2)
    (hdColOv : TauCeti.W1p.value dCol =ᵐ[volume.restrict ((ΩC ⊓ ΩCol : Opens _) : Set _)]
      fun _ ↦ (1 : ℝ))
    (hdOldC : TauCeti.W1p.value dOld =ᵐ[volume.restrict (ΩC : Set _)] fun _ ↦ (1 : ℝ))
    (hdColAdm : ∀ᵐ x ∂(volume.restrict (ΩCol : Set _)),
      0 ≤ TauCeti.W1p.value dCol x ∧ TauCeti.W1p.value dCol x ≤ TauCeti.W1p.value dOld x) :
    ∃ d : TauCeti.W1p volume Ω 2,
      d ∈ admissiblePhaseFieldSet dOld ∧
      (TauCeti.W1p.value d =ᵐ[volume.restrict (ΩC : Set _)] fun _ ↦ (1 : ℝ)) ∧
      TauCeti.W1p.restrictL hΩL d = TauCeti.W1p.restrictL hLCol dCol := by
  have : Fact (volume (ΩC : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) := ⟨hΩCfin⟩
  classical
  let V : Bool → Opens (EuclideanSpace ℝ (Fin dim)) := fun b ↦ cond b ΩC ΩCol
  have hV : ∀ b, V b ≤ Ω := fun b ↦ by cases b <;> assumption
  have hCovV : Ω ≤ ⨆ b, V b := by
    refine hCov.trans (sup_le ?_ ?_)
    · exact le_iSup V true
    · exact le_iSup V false
  let dC : TauCeti.W1p volume ΩC 2 := TauCeti.W1p.const 1
  let w : ∀ b, TauCeti.W1p volume (V b) 2 := fun b ↦
    Bool.rec (motive := fun b ↦ TauCeti.W1p volume (V b) 2) dCol dC b
  let u : EuclideanSpace ℝ (Fin dim) → ℝ := fun x ↦
    if x ∈ (ΩC : Set _) then 1 else TauCeti.W1p.value dCol x
  have hu_mem : ∀ {x}, x ∈ (ΩC : Set _) → u x = 1 := fun {x} hx ↦ by
    dsimp only [u]; split_ifs; rfl
  have hu_nmem : ∀ {x}, x ∉ (ΩC : Set _) → u x = TauCeti.W1p.value dCol x := fun {x} hx ↦ by
    dsimp only [u]; split_ifs; rfl
  have hw : ∀ b, TauCeti.W1p.value (w b) =ᵐ[volume.restrict (V b : Set _)] u := fun b ↦ by
    cases b
    · change TauCeti.W1p.value dCol =ᵐ[volume.restrict (ΩCol : Set _)] u
      have hov : ∀ᵐ x ∂volume, x ∈ ((ΩC ⊓ ΩCol : Opens _) : Set _) →
          TauCeti.W1p.value dCol x = 1 :=
        (ae_restrict_iff' (ΩC ⊓ ΩCol).isOpen.measurableSet).mp hdColOv
      rw [EventuallyEq, ae_restrict_iff' ΩCol.isOpen.measurableSet]
      filter_upwards [hov] with x hxOv hxCol
      by_cases hxC : x ∈ (ΩC : Set _)
      · rw [hu_mem hxC]
        exact hxOv ⟨hxC, hxCol⟩
      · rw [hu_nmem hxC]
    · change TauCeti.W1p.value dC =ᵐ[volume.restrict (ΩC : Set _)] u
      have h1 : TauCeti.W1p.value dC =ᵐ[volume.restrict (ΩC : Set _)] fun _ ↦ (1 : ℝ) := by
        dsimp only [dC]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
      rw [EventuallyEq, ae_restrict_iff' ΩC.isOpen.measurableSet] at h1 ⊢
      filter_upwards [h1] with x hx hxC
      rw [hu_mem hxC, hx hxC]
  obtain ⟨d, hd_val, hd_restr, _⟩ := TauCeti.W1p.exists_glue hV hCovV w hw
  have hd_C : TauCeti.W1p.value d =ᵐ[volume.restrict (ΩC : Set _)] fun _ ↦ (1 : ℝ) := by
    have ha := (ae_restrict_iff' Ω.isOpen.measurableSet).mp hd_val
    rw [EventuallyEq, ae_restrict_iff' ΩC.isOpen.measurableSet]
    filter_upwards [ha] with x hx hxC
    exact (hx (hΩC hxC)).trans (hu_mem hxC)
  have hd_L : TauCeti.W1p.restrictL hΩL d = TauCeti.W1p.restrictL hLCol dCol := by
    have hfalse := hd_restr false
    change TauCeti.W1p.restrictL hCol d = dCol at hfalse
    rw [← hfalse, TauCeti.W1p.restrictL_restrictL]
  have hd_adm : d ∈ admissiblePhaseFieldSet dOld := by
    rw [mem_admissiblePhaseFieldSet_iff]
    have ha_d := (ae_restrict_iff' Ω.isOpen.measurableSet).mp hd_val
    have ha_old := (ae_restrict_iff' ΩC.isOpen.measurableSet).mp hdOldC
    have ha_col := (ae_restrict_iff' ΩCol.isOpen.measurableSet).mp hdColAdm
    refine ⟨?_, ?_⟩
    · rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      filter_upwards [ha_d, ha_col] with x hxd hxCol hxΩ
      rw [hxd hxΩ]
      rcases hCov hxΩ with hxC | hxCol'
      · rw [hu_mem hxC]; norm_num
      · by_cases hxC' : x ∈ (ΩC : Set _)
        · rw [hu_mem hxC']; norm_num
        · rw [hu_nmem hxC']; exact (hxCol hxCol').1
    · rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      filter_upwards [ha_d, ha_old, ha_col] with x hxd hxOld hxCol hxΩ
      rw [hxd hxΩ]
      rcases hCov hxΩ with hxC | hxCol'
      · rw [hu_mem hxC, hxOld hxC]
      · by_cases hxC' : x ∈ (ΩC : Set _)
        · rw [hu_mem hxC', hxOld hxC']
        · rw [hu_nmem hxC']; exact (hxCol hxCol').2
  exact ⟨d, hd_adm, hd_C, hd_L⟩

/-- Complementary augmented Lagrangian energy
`\widehat{ℰ}_C(u_C, λ_C; M) = \widehat{ℰ}_C(u_C; M) - ∫_Γ ⟨λ_C, u_C⟩ dμ_Γ`
(Section 3.1, Eq. `\label{E11}`). -/
def complementaryLagrangian (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩC : Opens (EuclideanSpace ℝ (Fin dim))) (μNC μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (uCΓ lamC : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) : ℝ :=
  complementaryEnergy lam mu chi xi kappa M ΩC μNC tau uC -
    ∫ x, ⟪lamC x, uCΓ x⟫_ℝ ∂μΓ

theorem complementaryLagrangian_def (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩC : Opens (EuclideanSpace ℝ (Fin dim))) (μNC μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (uCΓ lamC : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) :
    complementaryLagrangian lam mu chi xi kappa M ΩC μNC μΓ tau uC uCΓ lamC =
      complementaryEnergy lam mu chi xi kappa M ΩC μNC tau uC -
        ∫ x, ⟪lamC x, uCΓ x⟫_ℝ ∂μΓ := by rfl

/-- Local augmented Lagrangian energy
`\widehat{ℰ}_L(u_L, d_L, λ_L; M) = \widehat{ℰ}_L(u_L, d_L; M) - ∫_Γ ⟨λ_L, u_L⟩ dμ_Γ`
(Section 3.1, Eq. `\label{E21}`). -/
def localLagrangian (lam mu chi xi kappa alpha l Gc : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩL : Opens (EuclideanSpace ℝ (Fin dim))) (μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2) (uLΓ lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) : ℝ :=
  localEnergy lam mu chi xi kappa alpha l Gc M ΩL uL dL -
    ∫ x, ⟪lamL x, uLΓ x⟫_ℝ ∂μΓ

theorem localLagrangian_def (lam mu chi xi kappa alpha l Gc : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩL : Opens (EuclideanSpace ℝ (Fin dim))) (μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2) (uLΓ lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) :
    localLagrangian lam mu chi xi kappa alpha l Gc M ΩL μΓ uL dL uLΓ lamL =
      localEnergy lam mu chi xi kappa alpha l Gc M ΩL uL dL -
        ∫ x, ⟪lamL x, uLΓ x⟫_ℝ ∂μΓ := by rfl

/-- Interface Lagrange multiplier coupling functional
`\widehat{ℰ}_Γ(u_Γ, λ_C, λ_L) = ∫_Γ ⟨u_Γ, λ_L + λ_C⟩ dμ_Γ` (Section 3.1, Eq. `\label{E3}`). -/
def interfaceEnergy (μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) : ℝ :=
  ∫ x, ⟪uΓ x, lamL x + lamC x⟫_ℝ ∂μΓ

theorem interfaceEnergy_def (μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) :
    interfaceEnergy μΓ uΓ lamC lamL = ∫ x, ⟪uΓ x, lamL x + lamC x⟫_ℝ ∂μΓ := by rfl

/-- Combined Localized Lagrange Multipliers domain-decomposition functional
`\widehat{ℰ}(u_C, u_L, d_L, u_Γ, λ_C, λ_L; M) = \widehat{ℰ}_C + \widehat{ℰ}_L + \widehat{ℰ}_Γ`
(Section 3.1, Eqs. `\label{E11pE21pE3}`, `\label{compact_gl0}`). -/
def saddlePointDecompEnergy (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩC ΩL : Opens (EuclideanSpace ℝ (Fin dim)))
    (μNC μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    (uCΓ uLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) : ℝ :=
  complementaryLagrangian lam mu chi xi kappa M ΩC μNC μΓ tau uC uCΓ lamC +
    localLagrangian lam mu chi xi kappa alpha l Gc M ΩL μΓ uL dL uLΓ lamL +
    interfaceEnergy μΓ uΓ lamC lamL

theorem saddlePointDecompEnergy_def (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩC ΩL : Opens (EuclideanSpace ℝ (Fin dim)))
    (μNC μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    (uCΓ uLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) :
    saddlePointDecompEnergy lam mu chi xi kappa alpha l Gc M ΩC ΩL μNC μΓ
        tau uC uL dL uCΓ uLΓ uΓ lamC lamL =
      complementaryLagrangian lam mu chi xi kappa M ΩC μNC μΓ tau uC uCΓ lamC +
        localLagrangian lam mu chi xi kappa alpha l Gc M ΩL μΓ uL dL uLΓ lamL +
        interfaceEnergy μΓ uΓ lamC lamL := by rfl

/-- Algebraic rearrangement of `saddlePointDecompEnergy` matching Eq. `\label{E11pE21pE3}`:
`\widehat{ℰ}_C(u_C) + \widehat{ℰ}_L(u_L, d_L) + ∫_Γ (⟨λ_C, u_Γ - u_C⟩ + ⟨λ_L, u_Γ - u_L⟩) dμ_Γ`. -/
theorem saddlePointDecompEnergy_eq_interface_diff (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩC ΩL : Opens (EuclideanSpace ℝ (Fin dim)))
    (μNC μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    (uCΓ uLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) :
    saddlePointDecompEnergy lam mu chi xi kappa alpha l Gc M ΩC ΩL μNC μΓ
        tau uC uL dL uCΓ uLΓ uΓ lamC lamL =
      domainDecompEnergy lam mu chi xi kappa alpha l Gc M ΩC ΩL μNC tau uC uL dL +
        ∫ x, (⟪lamC x, uΓ x - uCΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ := by
  have hiC : Integrable (fun x ↦ ⟪lamC x, uCΓ x⟫_ℝ) μΓ :=
    (Lp.memLp lamC).integrable_inner (Lp.memLp uCΓ)
  have hiL : Integrable (fun x ↦ ⟪lamL x, uLΓ x⟫_ℝ) μΓ :=
    (Lp.memLp lamL).integrable_inner (Lp.memLp uLΓ)
  have hiG : Integrable (fun x ↦ ⟪uΓ x, (lamL + lamC : Lp _ 2 μΓ) x⟫_ℝ) μΓ :=
    (Lp.memLp uΓ).integrable_inner (Lp.memLp (lamL + lamC))
  have hiG' : Integrable (fun x ↦ ⟪uΓ x, lamL x + lamC x⟫_ℝ) μΓ := by
    refine hiG.congr ?_
    filter_upwards [Lp.coeFn_add lamL lamC] with x hx
    rw [hx, Pi.add_apply]
  have hcomb : -(∫ x, ⟪lamC x, uCΓ x⟫_ℝ ∂μΓ) - (∫ x, ⟪lamL x, uLΓ x⟫_ℝ ∂μΓ) +
        (∫ x, ⟪uΓ x, lamL x + lamC x⟫_ℝ ∂μΓ) =
      ∫ x, (⟪lamC x, uΓ x - uCΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ := by
    have hNegC : -(∫ x, ⟪lamC x, uCΓ x⟫_ℝ ∂μΓ) = ∫ x, -⟪lamC x, uCΓ x⟫_ℝ ∂μΓ :=
      (integral_neg (fun x ↦ ⟪lamC x, uCΓ x⟫_ℝ)).symm
    have hNegL : -(∫ x, ⟪lamL x, uLΓ x⟫_ℝ ∂μΓ) = ∫ x, -⟪lamL x, uLΓ x⟫_ℝ ∂μΓ :=
      (integral_neg (fun x ↦ ⟪lamL x, uLΓ x⟫_ℝ)).symm
    have hiCn : Integrable (fun x ↦ -⟪lamC x, uCΓ x⟫_ℝ) μΓ := hiC.neg
    have hiLn : Integrable (fun x ↦ -⟪lamL x, uLΓ x⟫_ℝ) μΓ := hiL.neg
    have h12 : (∫ x, -⟪lamC x, uCΓ x⟫_ℝ ∂μΓ) + ∫ x, -⟪lamL x, uLΓ x⟫_ℝ ∂μΓ =
        ∫ x, (-⟪lamC x, uCΓ x⟫_ℝ + -⟪lamL x, uLΓ x⟫_ℝ) ∂μΓ :=
      (integral_add hiCn hiLn).symm
    have h123 : (∫ x, (-⟪lamC x, uCΓ x⟫_ℝ + -⟪lamL x, uLΓ x⟫_ℝ) ∂μΓ) +
          ∫ x, ⟪uΓ x, lamL x + lamC x⟫_ℝ ∂μΓ =
        ∫ x, ((-⟪lamC x, uCΓ x⟫_ℝ + -⟪lamL x, uLΓ x⟫_ℝ) + ⟪uΓ x, lamL x + lamC x⟫_ℝ) ∂μΓ :=
      (integral_add (hiCn.add hiLn) hiG').symm
    rw [sub_eq_add_neg, hNegC, hNegL, h12, h123]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [inner_add_right, inner_sub_right, inner_sub_right, real_inner_comm (uΓ x) (lamL x),
      real_inner_comm (uΓ x) (lamC x)]
    ring
  rw [saddlePointDecompEnergy, complementaryLagrangian, localLagrangian, interfaceEnergy,
    domainDecompEnergy_def]
  linarith

/-- Stationarity of the interface saddle-point terms with respect to `(δu_Γ, δλ_C, δλ_L) ∈ L²(Γ)`
is equivalent to the Global-Local coupling system `IsCoupledState` `(C₁)`–`(C₃)`. -/
theorem saddlePoint_stationarity_iff_isCoupledState
    (μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (uCΓ uLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) :
    ((∀ duΓ : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ,
        ∫ x, ⟪lamC x + lamL x, duΓ x⟫_ℝ ∂μΓ = 0) ∧
      (∀ dlamC : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ,
        ∫ x, ⟪uΓ x - uCΓ x, dlamC x⟫_ℝ ∂μΓ = 0) ∧
      (∀ dlamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ,
        ∫ x, ⟪uΓ x - uLΓ x, dlamL x⟫_ℝ ∂μΓ = 0)) ↔
      IsCoupledState uCΓ uLΓ uΓ lamC lamL := by
  rw [isCoupledState_def]
  have h1 : (∀ duΓ : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ,
        ∫ x, ⟪lamC x + lamL x, duΓ x⟫_ℝ ∂μΓ = 0) ↔
      (∀ v : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ, ⟪lamC + lamL, v⟫_ℝ = 0) := by
    refine ⟨fun h v ↦ ?_, fun h duΓ ↦ ?_⟩
    · rw [MeasureTheory.L2.inner_def]
      refine (integral_congr_ae ?_).trans (h v)
      filter_upwards [Lp.coeFn_add lamC lamL] with x hx
      rw [hx, Pi.add_apply]
    · have := h duΓ
      rw [MeasureTheory.L2.inner_def] at this
      refine (integral_congr_ae ?_).symm.trans this
      filter_upwards [Lp.coeFn_add lamC lamL] with x hx
      rw [hx, Pi.add_apply]
  have h2 : (∀ dlamC : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ,
        ∫ x, ⟪uΓ x - uCΓ x, dlamC x⟫_ℝ ∂μΓ = 0) ↔
      (∀ v : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ, ⟪uΓ - uCΓ, v⟫_ℝ = 0) := by
    refine ⟨fun h v ↦ ?_, fun h dlamC ↦ ?_⟩
    · rw [MeasureTheory.L2.inner_def]
      refine (integral_congr_ae ?_).trans (h v)
      filter_upwards [Lp.coeFn_sub uΓ uCΓ] with x hx
      rw [hx, Pi.sub_apply]
    · have := h dlamC
      rw [MeasureTheory.L2.inner_def] at this
      refine (integral_congr_ae ?_).symm.trans this
      filter_upwards [Lp.coeFn_sub uΓ uCΓ] with x hx
      rw [hx, Pi.sub_apply]
  have h3 : (∀ dlamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ,
        ∫ x, ⟪uΓ x - uLΓ x, dlamL x⟫_ℝ ∂μΓ = 0) ↔
      (∀ v : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ, ⟪uΓ - uLΓ, v⟫_ℝ = 0) := by
    refine ⟨fun h v ↦ ?_, fun h dlamL ↦ ?_⟩
    · rw [MeasureTheory.L2.inner_def]
      refine (integral_congr_ae ?_).trans (h v)
      filter_upwards [Lp.coeFn_sub uΓ uLΓ] with x hx
      rw [hx, Pi.sub_apply]
    · have := h dlamL
      rw [MeasureTheory.L2.inner_def] at this
      refine (integral_congr_ae ?_).symm.trans this
      filter_upwards [Lp.coeFn_sub uΓ uLΓ] with x hx
      rw [hx, Pi.sub_apply]
  exact and_congr h1 (and_congr h2 h3)

/-- Under the converged coupling conditions `(C₁)`–`(C₃)`, `saddlePointDecompEnergy` reduces
identically to `domainDecompEnergy`. -/
theorem saddlePointDecompEnergy_eq_domainDecompEnergy_of_isCoupledState
    (lam mu chi xi kappa alpha l Gc : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩC ΩL : Opens (EuclideanSpace ℝ (Fin dim))) (μNC μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uC uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    {uCΓ uLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ}
    (hCoup : IsCoupledState uCΓ uLΓ uΓ lamC lamL) :
    saddlePointDecompEnergy lam mu chi xi kappa alpha l Gc M ΩC ΩL μNC μΓ
        tau uC uL dL uCΓ uLΓ uΓ lamC lamL =
      domainDecompEnergy lam mu chi xi kappa alpha l Gc M ΩC ΩL μNC tau uC uL dL := by
  obtain ⟨_, h2, h3⟩ := (isCoupledState_iff_eq uCΓ uLΓ uΓ lamC lamL).mp hCoup
  rw [saddlePointDecompEnergy_eq_interface_diff, ← h2, ← h3]
  have h0 : (fun x ↦ ⟪lamC x, uΓ x - uΓ x⟫_ℝ + ⟪lamL x, uΓ x - uΓ x⟫_ℝ) = fun _ ↦ 0 := by
    ext x; simp
  rw [h0, integral_zero, add_zero]

end DomainDecomposition

/-! ### 2. Global-Local Formulation, Weak Forms, and Fictitious Reduction (Sections 3.2–3.3) -/

section GlobalLocalFormulation

variable {dim : ℕ}

/-- Global intact elastic energy `∫_{Ω_G} w_bulk(ε(u_G), 1; M) dx - ∫ ⟨τ̄, u_G⟩ dμ_{NG}`
(Section 3.2, Eqs. `\label{EGL}`, `\label{form_5}`). -/
def globalElasticEnergy (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩG : Opens (EuclideanSpace ℝ (Fin dim))) (μNG : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) : ℝ :=
  complementaryEnergy lam mu chi xi kappa M ΩG μNG tau uG

theorem globalElasticEnergy_def (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩG : Opens (EuclideanSpace ℝ (Fin dim))) (μNG : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) :
    globalElasticEnergy lam mu chi xi kappa M ΩG μNG tau uG =
      complementaryEnergy lam mu chi xi kappa M ΩG μNG tau uG := by rfl

/-- Fictitious-domain intact elastic energy `∫_{Ω_F} w_bulk(ε(u_G), 1; M) dx` subtracted to avoid
double-counting the fictitious region (Section 3.2, Eqs. `\label{ugfc}`, `\label{form_5}`). -/
def fictitiousElasticEnergy (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩF : Opens (EuclideanSpace ℝ (Fin dim)))
    (uG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) : ℝ :=
  ∫ x in (ΩF : Set _), wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M ∂volume

theorem fictitiousElasticEnergy_def (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩF : Opens (EuclideanSpace ℝ (Fin dim)))
    (uG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) :
    fictitiousElasticEnergy lam mu chi xi kappa M ΩF uG =
      ∫ x in (ΩF : Set _), wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M ∂volume := by
  rfl

/-- Full Global-Local energy functional `\widetilde{ℰ}(u_G, u_L, d_L, u_Γ, λ_C, λ_L; M)`
combining global, fictitious, local, and interface coupling terms (Section 3.2, Eq. `\label{EGL}`,
Formulation 3.1 `\label{form_5}`). -/
def globalLocalEnergy (lam mu chi xi kappa alpha l Gc : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩG ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim)))
    (μNG μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uG uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    (uGΓ uLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) : ℝ :=
  globalElasticEnergy lam mu chi xi kappa M ΩG μNG tau uG -
    fictitiousElasticEnergy lam mu chi xi kappa M ΩF uG +
    localEnergy lam mu chi xi kappa alpha l Gc M ΩL uL dL +
    ∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ

theorem globalLocalEnergy_def (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩG ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim)))
    (μNG μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uG uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    (uGΓ uLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) :
    globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μNG μΓ
        tau uG uL dL uGΓ uLΓ uΓ lamC lamL =
      globalElasticEnergy lam mu chi xi kappa M ΩG μNG tau uG -
        fictitiousElasticEnergy lam mu chi xi kappa M ΩF uG +
        localEnergy lam mu chi xi kappa alpha l Gc M ΩL uL dL +
        ∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ := by rfl

/-- **Prolongation elastic energy identity (`\label{ugfc}`)**: when `Ω_G = Ω_C ∪ Γ ∪ Ω_F` up to
Lebesgue-null `Γ` and `u_G` prolongs `u_C` across `Ω_C`, subtracting the fictitious-domain
integral cancels the fictitious part and recovers the complementary-domain elastic energy:
`∫_{Ω_C} w_bulk(ε(u_C), 1; M) = ∫_{Ω_G} w_bulk(ε(u_G), 1; M) - ∫_{Ω_F} w_bulk(ε(u_G), 1; M)`. -/
theorem prolongation_elastic_energy_eq (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ΩG ΩC ΩF : Opens (EuclideanSpace ℝ (Fin dim))} (hΩC : ΩC ≤ ΩG) (hΩF : ΩF ≤ ΩG)
    (hDisj : Disjoint (ΩC : Set (EuclideanSpace ℝ (Fin dim)))
      (ΩF : Set (EuclideanSpace ℝ (Fin dim))))
    (hNull : volume ((ΩG : Set (EuclideanSpace ℝ (Fin dim))) \
      ((ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪
        (ΩF : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    {uG uC : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    (huC : Set.EqOn uG uC (ΩC : Set _))
    (hIntC : IntegrableOn (fun x ↦
      wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M) (ΩC : Set _) volume)
    (hIntF : IntegrableOn (fun x ↦
      wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M) (ΩF : Set _) volume) :
    ∫ x in (ΩC : Set _), wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uC x) M ∂volume =
      (∫ x in (ΩG : Set _), wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M ∂volume) -
        ∫ x in (ΩF : Set _), wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M ∂volume := by
  have hPart := setIntegral_partition_open hΩC hΩF hDisj hNull hIntC hIntF
  have hC : (∫ x in (ΩC : Set _), wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M
        ∂volume) =
      ∫ x in (ΩC : Set _), wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uC x) M ∂volume := by
    refine setIntegral_congr_fun ΩC.isOpen.measurableSet fun x hxC ↦ ?_
    exact wBulk_congr_symGrad lam mu chi xi kappa 1 1 M _ _ rfl (symGrad_eqOn_of_eqOn huC hxC)
  linarith

/-- **Global-Local vs Domain-Decomposition energy equivalence (`\label{EGL}` = `\label{E1pE2}`)**:
under prolongation `u_G|_{Ω_C} = u_C` (and `u_G = u_C` on `μ_{NG}`) and coupling continuity
`(C₂)`–`(C₃)`, `\widetilde{ℰ} = \widehat{ℰ}`. -/
theorem globalLocalEnergy_eq_domainDecompEnergy (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ΩG ΩC ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim))} (hΩC : ΩC ≤ ΩG) (hΩF : ΩF ≤ ΩG)
    (hDisj : Disjoint (ΩC : Set (EuclideanSpace ℝ (Fin dim)))
      (ΩF : Set (EuclideanSpace ℝ (Fin dim))))
    (hNull : volume ((ΩG : Set (EuclideanSpace ℝ (Fin dim))) \
      ((ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪
        (ΩF : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    (μNG μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uG uC uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (huC : Set.EqOn uG uC (ΩC : Set _)) (huN : uG =ᵐ[μNG] uC)
    (dL : TauCeti.W1p volume ΩL 2)
    {uGΓ uLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ}
    (hCoup : IsCoupledState uGΓ uLΓ uΓ lamC lamL)
    (hIntC : IntegrableOn (fun x ↦
      wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M) (ΩC : Set _) volume)
    (hIntF : IntegrableOn (fun x ↦
      wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M) (ΩF : Set _) volume) :
    globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μNG μΓ
        tau uG uL dL uGΓ uLΓ uΓ lamC lamL =
      domainDecompEnergy lam mu chi xi kappa alpha l Gc M ΩC ΩL μNG tau uC uL dL := by
  have hProl := prolongation_elastic_energy_eq lam mu chi xi kappa M hΩC hΩF hDisj hNull huC
    hIntC hIntF
  have hLoad : ∫ x, ⟪tau x, uG x⟫_ℝ ∂μNG = ∫ x, ⟪tau x, uC x⟫_ℝ ∂μNG := by
    refine integral_congr_ae ?_
    filter_upwards [huN] with x hx
    rw [hx]
  obtain ⟨_, h2, h3⟩ := (isCoupledState_iff_eq uGΓ uLΓ uΓ lamC lamL).mp hCoup
  have hIface : ∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ = 0 := by
    rw [← h2, ← h3]
    have h0 : (fun x ↦ ⟪lamC x, uΓ x - uΓ x⟫_ℝ + ⟪lamL x, uΓ x - uΓ x⟫_ℝ) = fun _ ↦ 0 := by
      ext x; simp
    rw [h0, integral_zero]
  rw [globalLocalEnergy, globalElasticEnergy, complementaryEnergy_def, fictitiousElasticEnergy,
    domainDecompEnergy_def, complementaryEnergy_def, hProl, hLoad, hIface, add_zero]
  ring

/-- **End-to-end Global-Local ↔ single-scale energy identity (`ℰ ≡ \widetilde{ℰ}`, `sec3.tex`)**:
combining `globalLocalEnergy_eq_domainDecompEnergy` and `coupledEnergy_eq_domainDecompEnergy` on a
single-scale partition `Ω = Ω_C ∪ Γ ∪ Ω_L` (`Ω_G = Ω_C ∪ Γ_F ∪ Ω_F`) recovers `ℰ(u, d; M)`
verbatim. -/
theorem globalLocalEnergy_eq_coupledEnergy (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {Ω ΩG ΩC ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩCG : ΩC ≤ ΩG) (hΩFG : ΩF ≤ ΩG)
    (hDisjCF : Disjoint (ΩC : Set (EuclideanSpace ℝ (Fin dim)))
      (ΩF : Set (EuclideanSpace ℝ (Fin dim))))
    (hNullCF : volume ((ΩG : Set (EuclideanSpace ℝ (Fin dim))) \
      ((ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪
        (ΩF : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    (hΩC : ΩC ≤ Ω) (hΩL : ΩL ≤ Ω)
    (hDisjCL : Disjoint (ΩC : Set (EuclideanSpace ℝ (Fin dim)))
      (ΩL : Set (EuclideanSpace ℝ (Fin dim))))
    (hNullCL : volume ((Ω : Set (EuclideanSpace ℝ (Fin dim))) \
      ((ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪
        (ΩL : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    (μN μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u uG uC uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (huGC : Set.EqOn uG uC (ΩC : Set _)) (huGN : uG =ᵐ[μN] uC)
    (huC : Set.EqOn u uC (ΩC : Set _)) (huL : Set.EqOn u uL (ΩL : Set _))
    (huN : u =ᵐ[μN] uC) (d : TauCeti.W1p volume Ω 2)
    (hdIntact : ∀ᵐ x ∂(volume.restrict (ΩC : Set _)), TauCeti.W1p.value d x = 1)
    {uGΓ uLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ}
    (hCoup : IsCoupledState uGΓ uLΓ uΓ lamC lamL)
    (hIntC : IntegrableOn (fun x ↦
      wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M) (ΩC : Set _) volume)
    (hIntF : IntegrableOn (fun x ↦
      wBulk lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M) (ΩF : Set _) volume)
    (hBulkC : IntegrableOn (fun x ↦ wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
      (isHermitian_symGrad u x) M) (ΩC : Set _) volume)
    (hBulkL : IntegrableOn (fun x ↦ wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
      (isHermitian_symGrad u x) M) (ΩL : Set _) volume)
    (hFracC : IntegrableOn (fun x ↦ gammaTotal alpha l (TauCeti.W1p.value d x)
      (TauCeti.W1p.gradient d x).ofLp M) (ΩC : Set _) volume)
    (hFracL : IntegrableOn (fun x ↦ gammaTotal alpha l (TauCeti.W1p.value d x)
      (TauCeti.W1p.gradient d x).ofLp M) (ΩL : Set _) volume) :
    globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μN μΓ
        tau uG uL (TauCeti.W1p.restrictL hΩL d) uGΓ uLΓ uΓ lamC lamL =
      coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau u d := by
  rw [globalLocalEnergy_eq_domainDecompEnergy lam mu chi xi kappa alpha l Gc M hΩCG hΩFG hDisjCF
      hNullCF μN μΓ tau uG uC uL huGC huGN (TauCeti.W1p.restrictL hΩL d) hCoup hIntC hIntF,
    coupledEnergy_eq_domainDecompEnergy lam mu chi xi kappa alpha l Gc M hΩC hΩL hDisjCL hNullCL
      μN tau u uC uL huC huL huN d hdIntact hBulkC hBulkL hFracC hFracL]

/-- Global mechanical weak form residual `(G)` (`\label{Global}`, `sec3.tex:287–293`):
`∫_{Ω_G} (σ(u_G) : ε(δu_G)) - ∫_{Ω_F} (σ(u_G) : ε(δu_G)) - ∫_{Γ_G} ⟨λ_C, δu_G⟩` minus
`∫_{Γ_{N,G}} ⟨τ̄, δu_G⟩`. -/
def globalWeakForm (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩG ΩF : Opens (EuclideanSpace ℝ (Fin dim))) (μΓG μNG : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau lamC uG duG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) : ℝ :=
  (∫ x in (ΩG : Set _), (sigmaTotal lam mu chi xi kappa 1
      (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume) -
    (∫ x in (ΩF : Set _), (sigmaTotal lam mu chi xi kappa 1
      (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume) -
    (∫ x, ⟪lamC x, duG x⟫_ℝ ∂μΓG) -
    ∫ x, ⟪tau x, duG x⟫_ℝ ∂μNG

theorem globalWeakForm_def (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩG ΩF : Opens (EuclideanSpace ℝ (Fin dim))) (μΓG μNG : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau lamC uG duG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) :
    globalWeakForm lam mu chi xi kappa M ΩG ΩF μΓG μNG tau lamC uG duG =
      (∫ x in (ΩG : Set _), (sigmaTotal lam mu chi xi kappa 1
          (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume) -
        (∫ x in (ΩF : Set _), (sigmaTotal lam mu chi xi kappa 1
          (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume) -
        (∫ x, ⟪lamC x, duG x⟫_ℝ ∂μΓG) -
        ∫ x, ⟪tau x, duG x⟫_ℝ ∂μNG := by rfl

/-- Local mechanical weak form residual `(L)₁` (`\label{alLoc}`, `sec3.tex:299`):
`∫_{Ω_L} (σ(u_L, d_L; M) : ε(δu_L)) - ∫_{Γ_L} ⟨λ_L, δu_L⟩`. -/
def localMechWeakForm (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩL : Opens (EuclideanSpace ℝ (Fin dim))) (μΓL : Measure (EuclideanSpace ℝ (Fin dim)))
    (lamL uL duL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2) : ℝ :=
  (∫ x in (ΩL : Set _), (sigmaTotal lam mu chi xi kappa (TauCeti.W1p.value dL x)
      (isHermitian_symGrad uL x) M * symGrad duL x).trace ∂volume) -
    ∫ x, ⟪lamL x, duL x⟫_ℝ ∂μΓL

theorem localMechWeakForm_def (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩL : Opens (EuclideanSpace ℝ (Fin dim))) (μΓL : Measure (EuclideanSpace ℝ (Fin dim)))
    (lamL uL duL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2) :
    localMechWeakForm lam mu chi xi kappa M ΩL μΓL lamL uL duL dL =
      (∫ x in (ΩL : Set _), (sigmaTotal lam mu chi xi kappa (TauCeti.W1p.value dL x)
          (isHermitian_symGrad uL x) M * symGrad duL x).trace ∂volume) -
        ∫ x, ⟪lamL x, duL x⟫_ℝ ∂μΓL := by rfl

/-- Local phase-field weak form residual `(L)₂` (`\label{alLoc}`, `sec3.tex:301–302`):
`(1 - κ) ∫_{Ω_L} 2 d_{L+} H δd_L + ∫_{Ω_L} (d_L - 1) δd_L + ∫_{Ω_L} l² ∇d_L·∇δd_L` plus
`∫_{Ω_L} α l² ∇d_L·M∇δd_L`. -/
def localPhaseWeakForm (l alpha kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (H : EuclideanSpace ℝ (Fin dim) → ℝ) (dL vdL : TauCeti.W1p volume ΩL 2) : ℝ :=
  (1 - kappa) * ∫ x in (ΩL : Set _),
      2 * macaulayPos (TauCeti.W1p.value dL x) * H x * TauCeti.W1p.value vdL x ∂volume +
    ∫ x in (ΩL : Set _), (TauCeti.W1p.value dL x - 1) * TauCeti.W1p.value vdL x ∂volume +
    ∫ x in (ΩL : Set _), l ^ 2 * ⟪TauCeti.W1p.gradient dL x, TauCeti.W1p.gradient vdL x⟫_ℝ ∂volume +
    ∫ x in (ΩL : Set _), alpha * l ^ 2 *
      ⟪TauCeti.W1p.gradient dL x, M.toEuclideanLin (TauCeti.W1p.gradient vdL x)⟫_ℝ ∂volume

theorem localPhaseWeakForm_def (l alpha kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (H : EuclideanSpace ℝ (Fin dim) → ℝ) (dL vdL : TauCeti.W1p volume ΩL 2) :
    localPhaseWeakForm l alpha kappa M H dL vdL =
      (1 - kappa) * ∫ x in (ΩL : Set _),
          2 * macaulayPos (TauCeti.W1p.value dL x) * H x * TauCeti.W1p.value vdL x ∂volume +
        ∫ x in (ΩL : Set _), (TauCeti.W1p.value dL x - 1) * TauCeti.W1p.value vdL x ∂volume +
        ∫ x in (ΩL : Set _),
          l ^ 2 * ⟪TauCeti.W1p.gradient dL x, TauCeti.W1p.gradient vdL x⟫_ℝ ∂volume +
        ∫ x in (ΩL : Set _), alpha * l ^ 2 *
          ⟪TauCeti.W1p.gradient dL x, M.toEuclideanLin (TauCeti.W1p.gradient vdL x)⟫_ℝ
            ∂volume := by rfl

/-- Exact identification of `localPhaseWeakForm` `(L)₂` (`sec3.tex:301–302`) with the
single-scale history weak residual `phaseFieldResidualPos` (`sec2.tex:578`) on finite-measure
`Ω_L`. -/
theorem localPhaseWeakForm_eq_phaseFieldResidualPos (l alpha kappa Hmax : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩL : volume (ΩL : Set (EuclideanSpace ℝ (Fin dim))) < ⊤)
    {H : EuclideanSpace ℝ (Fin dim) → ℝ} (hHm : AEStronglyMeasurable H (volume.restrict ΩL))
    (hHle : ∀ᵐ x ∂(volume.restrict (ΩL : Set _)), |H x| ≤ Hmax)
    (dL vdL : TauCeti.W1p volume ΩL 2) :
    localPhaseWeakForm l alpha kappa M H dL vdL =
      phaseFieldResidualPos l alpha kappa M H dL vdL := by
  have : Fact (volume (ΩL : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) := ⟨hΩL⟩
  have hmMem : MemLp (fun x ↦ macaulayPos (TauCeti.W1p.value dL x)) 2
      (volume.restrict (ΩL : Set _)) :=
    (Lp.memLp (TauCeti.W1p.value dL)).norm.mono'
      (((continuous_id.max continuous_const).comp_aestronglyMeasurable
        (Lp.memLp _).aestronglyMeasurable).congr
        (ae_of_all _ fun _ ↦ (macaulayPos_eq_max _).symm)) (by
        filter_upwards with x
        rw [Real.norm_eq_abs, Real.norm_eq_abs, macaulayPos_eq_max]
        rcases le_total (TauCeti.W1p.value dL x) 0 with h | h <;> simp [h])
  have h1 : Integrable (fun x ↦ (1 - kappa) * (2 * macaulayPos (TauCeti.W1p.value dL x) * H x *
      TauCeti.W1p.value vdL x)) (volume.restrict (ΩL : Set _)) := by
    have hmv : Integrable (fun x ↦ macaulayPos (TauCeti.W1p.value dL x) * TauCeti.W1p.value vdL x)
        (volume.restrict (ΩL : Set _)) := hmMem.integrable_mul (Lp.memLp (TauCeti.W1p.value vdL))
    have hbm := hmv.bdd_mul (c := Hmax) hHm (by filter_upwards [hHle] with x hx; exact hx)
    refine (hbm.const_mul (2 * (1 - kappa))).congr ?_
    filter_upwards with x
    ring
  have h2 : Integrable (fun x ↦ (TauCeti.W1p.value dL x - 1) * TauCeti.W1p.value vdL x)
      (volume.restrict (ΩL : Set _)) := by
    have hdv := (Lp.memLp (TauCeti.W1p.value dL)).integrable_mul (Lp.memLp (TauCeti.W1p.value vdL))
    have hv : Integrable (fun x ↦ (1 : ℝ) * TauCeti.W1p.value vdL x)
        (volume.restrict (ΩL : Set _)) :=
      (memLp_const (p := (2 : ENNReal)) (1 : ℝ)).integrable_mul (Lp.memLp (TauCeti.W1p.value vdL))
    refine (hdv.sub hv).congr ?_
    filter_upwards with x
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have h3 : Integrable (fun x ↦
      l ^ 2 * ⟪TauCeti.W1p.gradient dL x, TauCeti.W1p.gradient vdL x⟫_ℝ)
      (volume.restrict (ΩL : Set _)) :=
    ((Lp.memLp (TauCeti.W1p.gradient dL)).integrable_inner
      (Lp.memLp (TauCeti.W1p.gradient vdL))).const_mul (l ^ 2)
  have h4 : Integrable (fun x ↦
      alpha * l ^ 2 * ⟪TauCeti.W1p.gradient dL x, M.toEuclideanLin (TauCeti.W1p.gradient vdL x)⟫_ℝ)
      (volume.restrict (ΩL : Set _)) := by
    let LM : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
      M.toEuclideanLin.toContinuousLinearMap
    exact ((Lp.memLp (TauCeti.W1p.gradient dL)).integrable_inner
      (LM.comp_memLp (TauCeti.W1p.gradient vdL))).const_mul (alpha * l ^ 2)
  have h12 : (∫ x in (ΩL : Set _), (1 - kappa) * (2 * macaulayPos (TauCeti.W1p.value dL x) *
        H x * TauCeti.W1p.value vdL x) ∂volume) +
      (∫ x in (ΩL : Set _), (TauCeti.W1p.value dL x - 1) * TauCeti.W1p.value vdL x ∂volume) =
      ∫ x in (ΩL : Set _), ((1 - kappa) * (2 * macaulayPos (TauCeti.W1p.value dL x) *
        H x * TauCeti.W1p.value vdL x) +
        (TauCeti.W1p.value dL x - 1) * TauCeti.W1p.value vdL x) ∂volume :=
    (integral_add h1 h2).symm
  have h123 : (∫ x in (ΩL : Set _), ((1 - kappa) * (2 * macaulayPos (TauCeti.W1p.value dL x) *
        H x * TauCeti.W1p.value vdL x) +
        (TauCeti.W1p.value dL x - 1) * TauCeti.W1p.value vdL x) ∂volume) +
      (∫ x in (ΩL : Set _), l ^ 2 * ⟪TauCeti.W1p.gradient dL x,
        TauCeti.W1p.gradient vdL x⟫_ℝ ∂volume) =
      ∫ x in (ΩL : Set _), (((1 - kappa) * (2 * macaulayPos (TauCeti.W1p.value dL x) *
        H x * TauCeti.W1p.value vdL x) +
        (TauCeti.W1p.value dL x - 1) * TauCeti.W1p.value vdL x) +
        l ^ 2 * ⟪TauCeti.W1p.gradient dL x, TauCeti.W1p.gradient vdL x⟫_ℝ) ∂volume :=
    (integral_add (h1.add h2) h3).symm
  have h1234 : (∫ x in (ΩL : Set _), (((1 - kappa) * (2 * macaulayPos (TauCeti.W1p.value dL x) *
        H x * TauCeti.W1p.value vdL x) +
        (TauCeti.W1p.value dL x - 1) * TauCeti.W1p.value vdL x) +
        l ^ 2 * ⟪TauCeti.W1p.gradient dL x, TauCeti.W1p.gradient vdL x⟫_ℝ) ∂volume) +
      (∫ x in (ΩL : Set _), alpha * l ^ 2 * ⟪TauCeti.W1p.gradient dL x,
        M.toEuclideanLin (TauCeti.W1p.gradient vdL x)⟫_ℝ ∂volume) =
      ∫ x in (ΩL : Set _), ((((1 - kappa) * (2 * macaulayPos (TauCeti.W1p.value dL x) *
        H x * TauCeti.W1p.value vdL x) +
        (TauCeti.W1p.value dL x - 1) * TauCeti.W1p.value vdL x) +
        l ^ 2 * ⟪TauCeti.W1p.gradient dL x, TauCeti.W1p.gradient vdL x⟫_ℝ) +
        alpha * l ^ 2 * ⟪TauCeti.W1p.gradient dL x,
          M.toEuclideanLin (TauCeti.W1p.gradient vdL x)⟫_ℝ) ∂volume :=
    (integral_add ((h1.add h2).add h3) h4).symm
  rw [localPhaseWeakForm_def, phaseFieldResidualPos_def, ← integral_const_mul (1 - kappa),
    h12, h123, h1234]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

/-- Partitioned global mechanical weak form `(G₁)` (`\label{Global1}`, `sec3.tex:376–381`):
`∫_{Ω_G} (σ(u_G) : ε(δu_G)) - ∫_{Γ_G} ⟨λ_F, δu_G⟩ - ∫_{Γ_G} ⟨λ_C, δu_G⟩` minus
`∫_{Γ_{N,G}} ⟨τ̄, δu_G⟩`. -/
def globalPartitionedWeakForm (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩG : Opens (EuclideanSpace ℝ (Fin dim))) (μΓG μNG : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau lamF lamC uG duG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) : ℝ :=
  (∫ x in (ΩG : Set _), (sigmaTotal lam mu chi xi kappa 1
      (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume) -
    (∫ x, ⟪lamF x, duG x⟫_ℝ ∂μΓG) -
    (∫ x, ⟪lamC x, duG x⟫_ℝ ∂μΓG) -
    ∫ x, ⟪tau x, duG x⟫_ℝ ∂μNG

theorem globalPartitionedWeakForm_def (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩG : Opens (EuclideanSpace ℝ (Fin dim))) (μΓG μNG : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau lamF lamC uG duG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) :
    globalPartitionedWeakForm lam mu chi xi kappa M ΩG μΓG μNG tau lamF lamC uG duG =
      (∫ x in (ΩG : Set _), (sigmaTotal lam mu chi xi kappa 1
          (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume) -
        (∫ x, ⟪lamF x, duG x⟫_ℝ ∂μΓG) -
        (∫ x, ⟪lamC x, duG x⟫_ℝ ∂μΓG) -
        ∫ x, ⟪tau x, duG x⟫_ℝ ∂μNG := by rfl

/-- Fictitious Lagrange-multiplier characterization `(G₂)` (`\label{lambdaF1}`, `sec3.tex:385–388`):
`∫_{Γ_G} ⟨λ_F, δu_G⟩ - ∫_{Ω_F} (σ(u_G) : ε(δu_G))`. -/
def fictitiousMultiplierWeakForm (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ΩF : Opens (EuclideanSpace ℝ (Fin dim))) (μΓG : Measure (EuclideanSpace ℝ (Fin dim)))
    (lamF uG duG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) : ℝ :=
  (∫ x, ⟪lamF x, duG x⟫_ℝ ∂μΓG) -
    ∫ x in (ΩF : Set _), (sigmaTotal lam mu chi xi kappa 1
      (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume

theorem fictitiousMultiplierWeakForm_def (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩF : Opens (EuclideanSpace ℝ (Fin dim)))
    (μΓG : Measure (EuclideanSpace ℝ (Fin dim)))
    (lamF uG duG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) :
    fictitiousMultiplierWeakForm lam mu chi xi kappa M ΩF μΓG lamF uG duG =
      (∫ x, ⟪lamF x, duG x⟫_ℝ ∂μΓG) -
        ∫ x in (ΩF : Set _), (sigmaTotal lam mu chi xi kappa 1
          (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume := by rfl

/-- Equivalence `(G) = (G₁)` whenever the fictitious multiplier characterization `(G₂)` holds. -/
theorem globalWeakForm_iff_globalPartitionedWeakForm (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ΩG ΩF : Opens (EuclideanSpace ℝ (Fin dim)))
    (μΓG μNG : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau lamF lamC uG duG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (hG2 : fictitiousMultiplierWeakForm lam mu chi xi kappa M ΩF μΓG lamF uG duG = 0) :
    globalWeakForm lam mu chi xi kappa M ΩG ΩF μΓG μNG tau lamC uG duG = 0 ↔
      globalPartitionedWeakForm lam mu chi xi kappa M ΩG μΓG μNG tau lamF lamC uG duG = 0 := by
  have hEq : ∫ x, ⟪lamF x, duG x⟫_ℝ ∂μΓG =
      ∫ x in (ΩF : Set _), (sigmaTotal lam mu chi xi kappa 1
        (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume :=
    sub_eq_zero.mp hG2
  rw [globalPartitionedWeakForm, hEq, globalWeakForm]

/-- **Gauss–Green transformation of the fictitious domain integral (`\label{OmegaF}`,
`\label{OmegaF1}`, `\label{lambdaF}`)**: on a smooth bounded fictitious domain `Ω_F` (`dim ≥ 2`)
with defining function `ρ_F`, if `σ(u_G)` is `C¹` and divergence-free in `Ω_F` (`-div(σ) = 0`)
and `du_G` vanishes on `∂Ω_F \ Γ_G`, then the fictitious volume work collapses to the interface
traction integral over `Γ_G`, making `λ_F = σ(u_G) · (-∇ρ_F)` satisfy `(G₂)`. -/
theorem fictitious_gaussGreen_boundary (hdim : 2 ≤ dim)
    (lam mu chi xi kappa : ℝ) {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    {ΩF : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩF : TauCeti.PDE.IsSmoothBoundedDomain (ΩF : Set (EuclideanSpace ℝ (Fin dim))))
    {ρF : EuclideanSpace ℝ (Fin dim) → ℝ} (hρF_cd : ContDiff ℝ ∞ ρF)
    (hρF_pos : ∀ x ∈ (ΩF : Set _), 0 < ρF x)
    (hρF_zero : ∀ x ∈ frontier (ΩF : Set _), ρF x = 0)
    (hρF_norm : ∀ x ∈ frontier (ΩF : Set _), ‖gradient ρF x‖ = 1)
    {ΓG : Set (EuclideanSpace ℝ (Fin dim))} (hΓG : MeasurableSet ΓG)
    {uG duG : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hduG : ContDiff ℝ 1 duG)
    (hduG_dir : ∀ x ∈ frontier (ΩF : Set _) \ ΓG, duG x = 0)
    (hσ_cd : ∀ i j, ContDiff ℝ 1 fun x ↦
      sigmaTotal lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M i j)
    (hdiv0 : ∀ x ∈ (ΩF : Set _), -divSigma (fun y ↦
      sigmaTotal lam mu chi xi kappa 1 (isHermitian_symGrad uG y) M) x = 0) :
    let lamF : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim) := fun x ↦
      (sigmaTotal lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M).toEuclideanLin
        (-gradient ρF x)
    fictitiousMultiplierWeakForm lam mu chi xi kappa M ΩF
      ((TauCeti.PDE.surfaceMeasure (ΩF : Set _)).restrict ΓG) lamF uG duG = 0 := by
  intro lamF
  let σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ :=
    fun x ↦ sigmaTotal lam mu chi xi kappa 1 (isHermitian_symGrad uG x) M
  have hgg := gaussGreen_stress_symGrad hdim hΩF hρF_cd hρF_pos hρF_zero hρF_norm hσ_cd
    (fun x ↦ isSymm_sigmaTotal lam mu chi xi kappa 1 (isHermitian_symGrad uG x) hM) hduG
  have hvol0 : (∫ x in (ΩF : Set _), ⟪-divSigma σ x, duG x⟫_ℝ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hdiv0 x hx, inner_zero_left]
  rw [hvol0, zero_add] at hgg
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure (ΩF : Set _)) :=
    TauCeti.PDE.isFiniteMeasure_surfaceMeasure hdim hΩF
  have hfrCpt : IsCompact (frontier (ΩF : Set _)) :=
    hΩF.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hgradρ : Continuous (gradient ρF) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρF_cd.continuous_fderiv (by simp))
  have hCont : Continuous fun x ↦ ⟪lamF x, duG x⟫_ℝ := by
    have he : ∀ i j, Continuous (fun x ↦ σ x i j) := fun i j ↦ (hσ_cd i j).continuous
    have hc : Continuous fun x ↦ (σ x).toEuclideanLin (-gradient ρF x) := by
      have heq : (fun x ↦ (σ x).toEuclideanLin (-gradient ρF x)) =
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dim ↦ ℝ)).symm ∘
            fun x i ↦ ∑ j : Fin dim, σ x i j * (-gradient ρF x).ofLp j := by
        funext x; apply WithLp.ofLp_injective 2; ext i
        simp [Matrix.toLpLin_apply, mulVec, dotProduct]
      rw [heq]
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dim ↦ ℝ)).symm.continuous.comp ?_
      exact continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
        (he i j).mul ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).continuous.comp
          hgradρ.neg)
    exact hc.inner hduG.continuous
  have hfr := TauCeti.PDE.ae_surfaceMeasure_frontier (ΩF : Set (EuclideanSpace ℝ (Fin dim)))
  have hInt : Integrable (fun x ↦ ⟪lamF x, duG x⟫_ℝ) (TauCeti.PDE.surfaceMeasure (ΩF : Set _)) := by
    obtain ⟨C, hC⟩ := hfrCpt.exists_bound_of_continuousOn hCont.continuousOn
    refine Integrable.of_bound hCont.aestronglyMeasurable C ?_
    filter_upwards [hfr] with x hx
    exact hC x hx
  have hInd : ∫ x, ⟪lamF x, duG x⟫_ℝ ∂((TauCeti.PDE.surfaceMeasure (ΩF : Set _)).restrict ΓG) =
      ∫ x, ⟪lamF x, duG x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure (ΩF : Set _)) := by
    rw [← integral_indicator hΓG]
    refine integral_congr_ae ?_
    filter_upwards [hfr] with x hxfr
    by_cases hxG : x ∈ ΓG
    · exact Set.indicator_of_mem hxG _
    · rw [Set.indicator_of_notMem hxG, hduG_dir x ⟨hxfr, hxG⟩, inner_zero_right]
  rw [fictitiousMultiplierWeakForm, hInd]
  change (∫ x, ⟪(σ x).toEuclideanLin (-gradient ρF x), duG x⟫_ℝ
      ∂(TauCeti.PDE.surfaceMeasure (ΩF : Set _))) -
      ∫ x in (ΩF : Set _), (σ x * symGrad duG x).trace ∂volume = 0
  linarith

private lemma elasticEnergy_eq_coupledEnergy_const_one (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤)
    (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) :
    have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) := ⟨hΩ⟩
    complementaryEnergy lam mu chi xi kappa M Ω μN tau u =
      coupledEnergy lam mu chi xi kappa 0 1 0 M Ω μN tau u (TauCeti.W1p.const 1) := by
  intro hF
  have hd1 : TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω 2) =ᵐ[
      volume.restrict (Ω : Set _)] fun _ ↦ (1 : ℝ) := by
    rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
  rw [complementaryEnergy_def, coupledEnergy_def, zero_mul, add_zero]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hd1] with x hx
  rw [hx]

private lemma eulerLagrangeMech_const_one (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤)
    (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (hPos : IntegrableOn (fun x ↦
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace) Ω volume)
    (hNeg : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace) Ω volume)
    (hAniso : IntegrableOn (fun x ↦
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace) Ω volume) :
    have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) := ⟨hΩ⟩
    eulerLagrangeMech lam mu chi xi kappa M Ω μN tau u du (TauCeti.W1p.const 1) =
      (∫ x in (Ω : Set _), (sigmaTotal lam mu chi xi kappa 1
        (isHermitian_symGrad u x) M * symGrad du x).trace ∂volume) -
        ∫ x, ⟪tau x, du x⟫_ℝ ∂μN := by
  intro hF
  have hd1 : TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω 2) =ᵐ[
      volume.restrict (Ω : Set _)] fun _ ↦ (1 : ℝ) := by
    rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
  have hdeg1 : degradation kappa 1 = 1 := by
    rw [degradation_def, macaulayPos_eq_max]; norm_num
  have hPos' : IntegrableOn (fun x ↦ degradation kappa
      (TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω 2) x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace) Ω volume := by
    refine hPos.congr ?_
    filter_upwards [hd1] with x hx; rw [hx, hdeg1, one_mul]
  have hAniso' : IntegrableOn (fun x ↦ degradation kappa
      (TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω 2) x) *
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace) Ω volume := by
    refine hAniso.congr ?_
    filter_upwards [hd1] with x hx; rw [hx, hdeg1, one_mul]
  rw [eulerLagrangeMech_eq_sigmaTotal lam mu chi xi kappa M Ω μN tau u du
    (TauCeti.W1p.const 1) hPos' hNeg hAniso']
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hd1] with x hx; rw [hx]

/-- **Directional variational derivative of `\widetilde{ℰ}` with respect to the global state
`(u_G, u_{G,Γ})` (Formulation 3.1, `\label{Global}`)**: differentiating `globalLocalEnergy` along
`(u_G + t δu_G, u_{G,Γ} + t δu_{G,Γ})` at `t = 0` yields `globalWeakForm` `(G)`. -/
theorem hasDerivAt_globalLocalEnergy_global (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ΩG ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩG : volume (ΩG : Set (EuclideanSpace ℝ (Fin dim))) < ⊤)
    (hΩF : volume (ΩF : Set (EuclideanSpace ℝ (Fin dim))) < ⊤)
    (μNG μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uG duG uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    (uGΓ duGΓ uLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ)
    (hduGΓ : (duGΓ : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) =ᵐ[μΓ] duG)
    (huGDiff : ∀ x ∈ (ΩG : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ uG x)
    (hduGDiff : ∀ x ∈ (ΩG : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ duG x)
    (huGCont : ContinuousOn (fderiv ℝ uG) ΩG) (hduGCont : ContinuousOn (fderiv ℝ duG) ΩG)
    (huFDiff : ∀ x ∈ (ΩF : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ uG x)
    (hduFDiff : ∀ x ∈ (ΩF : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ duG x)
    (huFCont : ContinuousOn (fderiv ℝ uG) ΩF) (hduFCont : ContinuousOn (fderiv ℝ duG) ΩF)
    (hIntUG : IntegrableOn (fun x ↦ inv2 (symGrad uG x)) ΩG volume)
    (hIntDuG : IntegrableOn (fun x ↦ inv2 (symGrad duG x)) ΩG volume)
    (hIntUF : IntegrableOn (fun x ↦ inv2 (symGrad uG x)) ΩF volume)
    (hIntDuF : IntegrableOn (fun x ↦ inv2 (symGrad duG x)) ΩF volume)
    (hPosG : IntegrableOn (fun x ↦
      (sigmaIsoPos lam mu (isHermitian_symGrad uG x) * symGrad duG x).trace) ΩG volume)
    (hNegG : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad uG x) * symGrad duG x).trace) ΩG volume)
    (hAnisoG : IntegrableOn (fun x ↦
      (sigmaAniso chi xi (symGrad uG x) M * symGrad duG x).trace) ΩG volume)
    (hPosF : IntegrableOn (fun x ↦
      (sigmaIsoPos lam mu (isHermitian_symGrad uG x) * symGrad duG x).trace) ΩF volume)
    (hNegF : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad uG x) * symGrad duG x).trace) ΩF volume)
    (hAnisoF : IntegrableOn (fun x ↦
      (sigmaAniso chi xi (symGrad uG x) M * symGrad duG x).trace) ΩF volume)
    (hN1 : Integrable (fun x ↦ ⟪tau x, uG x⟫_ℝ) μNG)
    (hN2 : Integrable (fun x ↦ ⟪tau x, duG x⟫_ℝ) μNG) :
    HasDerivAt
      (fun t : ℝ ↦ globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μNG μΓ
        tau (uG + t • duG) uL dL (uGΓ + t • duGΓ) uLΓ uΓ lamC lamL)
      (globalWeakForm lam mu chi xi kappa M ΩG ΩF μΓ μNG tau lamC uG duG) 0 := by
  have hFG : Fact (volume (ΩG : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) := ⟨hΩG⟩
  have hFF : Fact (volume (ΩF : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) := ⟨hΩF⟩
  let dG1 : TauCeti.W1p volume ΩG 2 := TauCeti.W1p.const 1
  let dF1 : TauCeti.W1p volume ΩF 2 := TauCeti.W1p.const 1
  have hdG1_bdd : ∀ᵐ x ∂(volume.restrict ΩG), |TauCeti.W1p.value dG1 x| ≤ 1 := by
    have h1 : TauCeti.W1p.value dG1 =ᵐ[volume.restrict (ΩG : Set _)] fun _ ↦ (1 : ℝ) := by
      dsimp only [dG1]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
    filter_upwards [h1] with x hx; rw [hx]; norm_num
  have hdF1_bdd : ∀ᵐ x ∂(volume.restrict ΩF), |TauCeti.W1p.value dF1 x| ≤ 1 := by
    have h1 : TauCeti.W1p.value dF1 =ᵐ[volume.restrict (ΩF : Set _)] fun _ ↦ (1 : ℝ) := by
      dsimp only [dF1]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
    filter_upwards [h1] with x hx; rw [hx]; norm_num
  have hG : HasDerivAt
      (fun t : ℝ ↦ globalElasticEnergy lam mu chi xi kappa M ΩG μNG tau (uG + t • duG))
      ((∫ x in (ΩG : Set _), (sigmaTotal lam mu chi xi kappa 1
        (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume) -
        ∫ x, ⟪tau x, duG x⟫_ℝ ∂μNG) 0 := by
    have h1 := hasDerivAt_coupledEnergy_disp lam mu chi xi kappa 0 1 0 1 M dG1
      huGDiff hduGDiff huGCont hduGCont hIntUG hIntDuG hdG1_bdd hN1 hN2
    have heq : (fun t : ℝ ↦ globalElasticEnergy lam mu chi xi kappa M ΩG μNG tau (uG + t • duG)) =
        fun t : ℝ ↦ coupledEnergy lam mu chi xi kappa 0 1 0 M ΩG μNG tau (uG + t • duG) dG1 :=
      funext fun t ↦ elasticEnergy_eq_coupledEnergy_const_one lam mu chi xi kappa M hΩG μNG tau
        (uG + t • duG)
    rw [heq]
    exact h1.congr_deriv (eulerLagrangeMech_const_one lam mu chi xi kappa M hΩG μNG tau uG duG
      hPosG hNegG hAnisoG)
  have hF : HasDerivAt
      (fun t : ℝ ↦ fictitiousElasticEnergy lam mu chi xi kappa M ΩF (uG + t • duG))
      (∫ x in (ΩF : Set _), (sigmaTotal lam mu chi xi kappa 1
        (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume) 0 := by
    have h1 := hasDerivAt_coupledEnergy_disp lam mu chi xi kappa 0 1 0 1 M (μN := 0) (tau := 0)
      dF1 huFDiff hduFDiff huFCont hduFCont hIntUF hIntDuF hdF1_bdd (by simp) (by simp)
    have heq : (fun t : ℝ ↦ fictitiousElasticEnergy lam mu chi xi kappa M ΩF (uG + t • duG)) =
        fun t : ℝ ↦ coupledEnergy lam mu chi xi kappa 0 1 0 M ΩF 0 0 (uG + t • duG) dF1 := by
      ext t
      have h0 := elasticEnergy_eq_coupledEnergy_const_one lam mu chi xi kappa M hΩF 0 0
        (uG + t • duG)
      rw [complementaryEnergy_def, integral_zero_measure, sub_zero] at h0; exact h0
    rw [heq]
    have hder := eulerLagrangeMech_const_one lam mu chi xi kappa M hΩF 0 0 uG duG
      hPosF hNegF hAnisoF
    rw [integral_zero_measure, sub_zero] at hder
    exact h1.congr_deriv hder
  have hLocC : HasDerivAt
      (fun _ : ℝ ↦ localEnergy lam mu chi xi kappa alpha l Gc M ΩL uL dL) 0 0 :=
    hasDerivAt_const 0 _
  have hIntA : Integrable (fun x ↦ ⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) μΓ :=
    ((Lp.memLp lamC).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uGΓ))).add
      ((Lp.memLp lamL).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uLΓ)))
  have hIntB : Integrable (fun x ↦ ⟪lamC x, duGΓ x⟫_ℝ) μΓ :=
    (Lp.memLp lamC).integrable_inner (Lp.memLp duGΓ)
  have hCoupEq : (fun t : ℝ ↦ ∫ x, (⟪lamC x, uΓ x - (uGΓ + t • duGΓ) x⟫_ℝ +
        ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ) =
      fun t : ℝ ↦ (∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ) -
        t * ∫ x, ⟪lamC x, duG x⟫_ℝ ∂μΓ := by
    ext t
    have hpw : (fun x ↦ ⟪lamC x, uΓ x - (uGΓ + t • duGΓ) x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) =ᵐ[μΓ]
        fun x ↦ (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) -
          t * ⟪lamC x, duGΓ x⟫_ℝ := by
      filter_upwards [Lp.coeFn_add uGΓ (t • duGΓ), Lp.coeFn_smul t duGΓ] with x ha hs
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, sub_add_eq_sub_sub, inner_sub_right,
        real_inner_smul_right]; ring
    have hcongr : ∫ x, ⟪lamC x, duGΓ x⟫_ℝ ∂μΓ = ∫ x, ⟪lamC x, duG x⟫_ℝ ∂μΓ := by
      refine integral_congr_ae ?_; filter_upwards [hduGΓ] with x hx; rw [hx]
    rw [integral_congr_ae hpw, integral_sub hIntA (hIntB.const_mul t), integral_const_mul, hcongr]
  have hCoup : HasDerivAt
      (fun t : ℝ ↦ ∫ x, (⟪lamC x, uΓ x - (uGΓ + t • duGΓ) x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ)
      (-∫ x, ⟪lamC x, duG x⟫_ℝ ∂μΓ) 0 := by
    rw [hCoupEq]
    simpa only [zero_sub, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, ⟪lamC x, duG x⟫_ℝ ∂μΓ)).const_sub
        (∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ)
  have hComb := ((hG.sub hF).add hLocC).add hCoup
  have hFun : (fun t : ℝ ↦ globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μNG μΓ
        tau (uG + t • duG) uL dL (uGΓ + t • duGΓ) uLΓ uΓ lamC lamL) =
      fun t : ℝ ↦ globalElasticEnergy lam mu chi xi kappa M ΩG μNG tau (uG + t • duG) -
        fictitiousElasticEnergy lam mu chi xi kappa M ΩF (uG + t • duG) +
        localEnergy lam mu chi xi kappa alpha l Gc M ΩL uL dL +
        ∫ x, (⟪lamC x, uΓ x - (uGΓ + t • duGΓ) x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ :=
    funext fun t ↦ globalLocalEnergy_def ..
  rw [hFun]
  refine hComb.congr_deriv ?_
  rw [globalWeakForm_def]; ring

/-- **Directional variational derivative of `\widetilde{ℰ}` with respect to the local mechanical
state `(u_L, u_{L,Γ})` (Formulation 3.1, `\label{alLoc}`)**: differentiating `globalLocalEnergy`
along `(u_L + t δu_L, u_{L,Γ} + t δu_{L,Γ})` at `t = 0` yields `localMechWeakForm` `(L)₁`. -/
theorem hasDerivAt_globalLocalEnergy_localMech (lam mu chi xi kappa alpha l Gc Dmax : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ΩG ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (μNG μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uG uL duL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    (uGΓ uLΓ duLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ)
    (hduLΓ : (duLΓ : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) =ᵐ[μΓ] duL)
    (huLDiff : ∀ x ∈ (ΩL : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ uL x)
    (hduLDiff : ∀ x ∈ (ΩL : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ duL x)
    (huLCont : ContinuousOn (fderiv ℝ uL) ΩL) (hduLCont : ContinuousOn (fderiv ℝ duL) ΩL)
    (hIntUL : IntegrableOn (fun x ↦ inv2 (symGrad uL x)) ΩL volume)
    (hIntDuL : IntegrableOn (fun x ↦ inv2 (symGrad duL x)) ΩL volume)
    (hdLBdd : ∀ᵐ x ∂(volume.restrict ΩL), |TauCeti.W1p.value dL x| ≤ Dmax)
    (hPosL : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value dL x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad uL x) * symGrad duL x).trace) ΩL volume)
    (hNegL : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad uL x) * symGrad duL x).trace) ΩL volume)
    (hAnisoL : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value dL x) *
      (sigmaAniso chi xi (symGrad uL x) M * symGrad duL x).trace) ΩL volume) :
    HasDerivAt
      (fun t : ℝ ↦ globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μNG μΓ
        tau uG (uL + t • duL) dL uGΓ (uLΓ + t • duLΓ) uΓ lamC lamL)
      (localMechWeakForm lam mu chi xi kappa M ΩL μΓ lamL uL duL dL) 0 := by
  have hGFConst : HasDerivAt
      (fun _ : ℝ ↦ globalElasticEnergy lam mu chi xi kappa M ΩG μNG tau uG -
        fictitiousElasticEnergy lam mu chi xi kappa M ΩF uG) 0 0 := hasDerivAt_const 0 _
  have hLoc : HasDerivAt
      (fun t : ℝ ↦ localEnergy lam mu chi xi kappa alpha l Gc M ΩL (uL + t • duL) dL)
      (∫ x in (ΩL : Set _), (sigmaTotal lam mu chi xi kappa (TauCeti.W1p.value dL x)
        (isHermitian_symGrad uL x) M * symGrad duL x).trace ∂volume) 0 := by
    have h1 := hasDerivAt_coupledEnergy_disp lam mu chi xi kappa alpha l Gc Dmax M (μN := 0)
      (tau := 0) dL huLDiff hduLDiff huLCont hduLCont hIntUL hIntDuL hdLBdd (by simp) (by simp)
    have heq : (fun t : ℝ ↦ localEnergy lam mu chi xi kappa alpha l Gc M ΩL (uL + t • duL) dL) =
        fun t : ℝ ↦ coupledEnergy lam mu chi xi kappa alpha l Gc M ΩL 0 0 (uL + t • duL) dL := by
      ext t; rw [localEnergy_def, coupledEnergy_def, integral_zero_measure, sub_zero]
    rw [heq]
    have hder := eulerLagrangeMech_eq_sigmaTotal lam mu chi xi kappa M ΩL 0 0 uL duL dL
      hPosL hNegL hAnisoL
    rw [integral_zero_measure, sub_zero] at hder
    exact h1.congr_deriv hder
  have hIntA : Integrable (fun x ↦ ⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) μΓ :=
    ((Lp.memLp lamC).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uGΓ))).add
      ((Lp.memLp lamL).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uLΓ)))
  have hIntB : Integrable (fun x ↦ ⟪lamL x, duLΓ x⟫_ℝ) μΓ :=
    (Lp.memLp lamL).integrable_inner (Lp.memLp duLΓ)
  have hCoupEq : (fun t : ℝ ↦ ∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ +
        ⟪lamL x, uΓ x - (uLΓ + t • duLΓ) x⟫_ℝ) ∂μΓ) =
      fun t : ℝ ↦ (∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ) -
        t * ∫ x, ⟪lamL x, duL x⟫_ℝ ∂μΓ := by
    ext t
    have hpw : (fun x ↦ ⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - (uLΓ + t • duLΓ) x⟫_ℝ) =ᵐ[μΓ]
        fun x ↦ (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) -
          t * ⟪lamL x, duLΓ x⟫_ℝ := by
      filter_upwards [Lp.coeFn_add uLΓ (t • duLΓ), Lp.coeFn_smul t duLΓ] with x ha hs
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, sub_add_eq_sub_sub, inner_sub_right,
        inner_sub_right, real_inner_smul_right]; ring
    have hcongr : ∫ x, ⟪lamL x, duLΓ x⟫_ℝ ∂μΓ = ∫ x, ⟪lamL x, duL x⟫_ℝ ∂μΓ := by
      refine integral_congr_ae ?_; filter_upwards [hduLΓ] with x hx; rw [hx]
    rw [integral_congr_ae hpw, integral_sub hIntA (hIntB.const_mul t), integral_const_mul, hcongr]
  have hCoup : HasDerivAt
      (fun t : ℝ ↦ ∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - (uLΓ + t • duLΓ) x⟫_ℝ) ∂μΓ)
      (-∫ x, ⟪lamL x, duL x⟫_ℝ ∂μΓ) 0 := by
    rw [hCoupEq]
    simpa only [zero_sub, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, ⟪lamL x, duL x⟫_ℝ ∂μΓ)).const_sub
        (∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ)
  have hComb := (hGFConst.add hLoc).add hCoup
  have hFun : (fun t : ℝ ↦ globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μNG μΓ
        tau uG (uL + t • duL) dL uGΓ (uLΓ + t • duLΓ) uΓ lamC lamL) =
      fun t : ℝ ↦ (globalElasticEnergy lam mu chi xi kappa M ΩG μNG tau uG -
        fictitiousElasticEnergy lam mu chi xi kappa M ΩF uG) +
        localEnergy lam mu chi xi kappa alpha l Gc M ΩL (uL + t • duL) dL +
        ∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - (uLΓ + t • duLΓ) x⟫_ℝ) ∂μΓ :=
    funext fun t ↦ globalLocalEnergy_def ..
  rw [hFun]
  refine hComb.congr_deriv ?_
  rw [localMechWeakForm_def]; ring

private lemma hasDerivAt_globalLocalEnergy_coupling (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ΩG ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (μNG μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uG uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    (uGΓ uLΓ uΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ × Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ ×
      Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ)
    (D : ℝ)
    (hLin : ∀ t : ℝ,
      (∫ x, (⟪(f t).2.1 x, (f t).1 x - uGΓ x⟫_ℝ + ⟪(f t).2.2 x, (f t).1 x - uLΓ x⟫_ℝ) ∂μΓ) =
      (∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ) + t * D) :
    HasDerivAt
      (fun t : ℝ ↦ globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μNG μΓ
        tau uG uL dL uGΓ uLΓ (f t).1 (f t).2.1 (f t).2.2) D 0 := by
  have hBulkC : HasDerivAt
      (fun _ : ℝ ↦ globalElasticEnergy lam mu chi xi kappa M ΩG μNG tau uG -
        fictitiousElasticEnergy lam mu chi xi kappa M ΩF uG +
        localEnergy lam mu chi xi kappa alpha l Gc M ΩL uL dL) 0 0 := hasDerivAt_const 0 _
  have hCoup : HasDerivAt
      (fun t : ℝ ↦ ∫ x, (⟪(f t).2.1 x, (f t).1 x - uGΓ x⟫_ℝ +
        ⟪(f t).2.2 x, (f t).1 x - uLΓ x⟫_ℝ) ∂μΓ) D 0 := by
    rw [funext hLin]
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const D).const_add
      (∫ x, (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) ∂μΓ)
  have hFun : (fun t : ℝ ↦ globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μNG μΓ
        tau uG uL dL uGΓ uLΓ (f t).1 (f t).2.1 (f t).2.2) =
      fun t : ℝ ↦ (globalElasticEnergy lam mu chi xi kappa M ΩG μNG tau uG -
        fictitiousElasticEnergy lam mu chi xi kappa M ΩF uG +
        localEnergy lam mu chi xi kappa alpha l Gc M ΩL uL dL) +
        ∫ x, (⟪(f t).2.1 x, (f t).1 x - uGΓ x⟫_ℝ + ⟪(f t).2.2 x, (f t).1 x - uLΓ x⟫_ℝ) ∂μΓ :=
    funext fun t ↦ globalLocalEnergy_def ..
  rw [hFun]
  exact (hBulkC.add hCoup).congr_deriv (zero_add D)

/-- **Directional variational derivative of `\widetilde{ℰ}` with respect to interface displacement
`u_Γ` (`(C₁)`)**: differentiating along `u_Γ + t δu_Γ` at `t = 0` yields
`∫_Γ ⟨λ_C + λ_L, δu_Γ⟩ dμ_Γ`. -/
theorem hasDerivAt_globalLocalEnergy_interface (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ΩG ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (μNG μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uG uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    (uGΓ uLΓ uΓ duΓ lamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) :
    HasDerivAt
      (fun t : ℝ ↦ globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μNG μΓ
        tau uG uL dL uGΓ uLΓ (uΓ + t • duΓ) lamC lamL)
      (∫ x, ⟪lamC x + lamL x, duΓ x⟫_ℝ ∂μΓ) 0 := by
  have hIntA : Integrable (fun x ↦ ⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) μΓ :=
    ((Lp.memLp lamC).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uGΓ))).add
      ((Lp.memLp lamL).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uLΓ)))
  have hIntB : Integrable (fun x ↦ ⟪lamC x + lamL x, duΓ x⟫_ℝ) μΓ :=
    ((Lp.memLp lamC).add (Lp.memLp lamL)).integrable_inner (Lp.memLp duΓ)
  refine hasDerivAt_globalLocalEnergy_coupling lam mu chi xi kappa alpha l Gc M μNG μΓ
    tau uG uL dL uGΓ uLΓ uΓ lamC lamL (fun t ↦ (uΓ + t • duΓ, lamC, lamL))
    (∫ x, ⟪lamC x + lamL x, duΓ x⟫_ℝ ∂μΓ) fun t ↦ ?_
  have hpw : (fun x ↦ ⟪lamC x, (uΓ + t • duΓ) x - uGΓ x⟫_ℝ +
        ⟪lamL x, (uΓ + t • duΓ) x - uLΓ x⟫_ℝ) =ᵐ[μΓ]
      fun x ↦ (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) +
        t * ⟪lamC x + lamL x, duΓ x⟫_ℝ := by
    filter_upwards [Lp.coeFn_add uΓ (t • duΓ), Lp.coeFn_smul t duΓ] with x ha hs
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, add_sub_right_comm, add_sub_right_comm,
      inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_add_left]; ring
  rw [integral_congr_ae hpw, integral_add hIntA (hIntB.const_mul t), integral_const_mul]

/-- **Directional variational derivative of `\widetilde{ℰ}` with respect to global multiplier
`λ_C` (`(C₂)`)**: differentiating along `λ_C + t δλ_C` at `t = 0` yields
`∫_Γ ⟨δλ_C, u_Γ - u_{G,Γ}⟩ dμ_Γ`. -/
theorem hasDerivAt_globalLocalEnergy_lamC (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ΩG ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (μNG μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uG uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    (uGΓ uLΓ uΓ lamC dlamC lamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) :
    HasDerivAt
      (fun t : ℝ ↦ globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μNG μΓ
        tau uG uL dL uGΓ uLΓ uΓ (lamC + t • dlamC) lamL)
      (∫ x, ⟪dlamC x, uΓ x - uGΓ x⟫_ℝ ∂μΓ) 0 := by
  have hIntA : Integrable (fun x ↦ ⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) μΓ :=
    ((Lp.memLp lamC).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uGΓ))).add
      ((Lp.memLp lamL).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uLΓ)))
  have hIntB : Integrable (fun x ↦ ⟪dlamC x, uΓ x - uGΓ x⟫_ℝ) μΓ :=
    (Lp.memLp dlamC).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uGΓ))
  refine hasDerivAt_globalLocalEnergy_coupling lam mu chi xi kappa alpha l Gc M μNG μΓ
    tau uG uL dL uGΓ uLΓ uΓ lamC lamL (fun t ↦ (uΓ, lamC + t • dlamC, lamL))
    (∫ x, ⟪dlamC x, uΓ x - uGΓ x⟫_ℝ ∂μΓ) fun t ↦ ?_
  have hpw : (fun x ↦ ⟪(lamC + t • dlamC) x, uΓ x - uGΓ x⟫_ℝ +
        ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) =ᵐ[μΓ]
      fun x ↦ (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) +
        t * ⟪dlamC x, uΓ x - uGΓ x⟫_ℝ := by
    filter_upwards [Lp.coeFn_add lamC (t • dlamC), Lp.coeFn_smul t dlamC] with x ha hs
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, inner_add_left, real_inner_smul_left]; ring
  rw [integral_congr_ae hpw, integral_add hIntA (hIntB.const_mul t), integral_const_mul]

/-- **Directional variational derivative of `\widetilde{ℰ}` with respect to local multiplier
`λ_L` (`(C₃)`)**: differentiating along `λ_L + t δλ_L` at `t = 0` yields
`∫_Γ ⟨δλ_L, u_Γ - u_{L,Γ}⟩ dμ_Γ`. -/
theorem hasDerivAt_globalLocalEnergy_lamL (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ΩG ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (μNG μΓ : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau uG uL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dL : TauCeti.W1p volume ΩL 2)
    (uGΓ uLΓ uΓ lamC lamL dlamL : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) :
    HasDerivAt
      (fun t : ℝ ↦ globalLocalEnergy lam mu chi xi kappa alpha l Gc M ΩG ΩF ΩL μNG μΓ
        tau uG uL dL uGΓ uLΓ uΓ lamC (lamL + t • dlamL))
      (∫ x, ⟪dlamL x, uΓ x - uLΓ x⟫_ℝ ∂μΓ) 0 := by
  have hIntA : Integrable (fun x ↦ ⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) μΓ :=
    ((Lp.memLp lamC).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uGΓ))).add
      ((Lp.memLp lamL).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uLΓ)))
  have hIntB : Integrable (fun x ↦ ⟪dlamL x, uΓ x - uLΓ x⟫_ℝ) μΓ :=
    (Lp.memLp dlamL).integrable_inner ((Lp.memLp uΓ).sub (Lp.memLp uLΓ))
  refine hasDerivAt_globalLocalEnergy_coupling lam mu chi xi kappa alpha l Gc M μNG μΓ
    tau uG uL dL uGΓ uLΓ uΓ lamC lamL (fun t ↦ (uΓ, lamC, lamL + t • dlamL))
    (∫ x, ⟪dlamL x, uΓ x - uLΓ x⟫_ℝ ∂μΓ) fun t ↦ ?_
  have hpw : (fun x ↦ ⟪lamC x, uΓ x - uGΓ x⟫_ℝ +
        ⟪(lamL + t • dlamL) x, uΓ x - uLΓ x⟫_ℝ) =ᵐ[μΓ]
      fun x ↦ (⟪lamC x, uΓ x - uGΓ x⟫_ℝ + ⟪lamL x, uΓ x - uLΓ x⟫_ℝ) +
        t * ⟪dlamL x, uΓ x - uLΓ x⟫_ℝ := by
    filter_upwards [Lp.coeFn_add lamL (t • dlamL), Lp.coeFn_smul t dlamL] with x ha hs
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, inner_add_left, real_inner_smul_left]; ring
  rw [integral_congr_ae hpw, integral_add hIntA (hIntB.const_mul t), integral_const_mul]

end GlobalLocalFormulation

end Papers.arxiv_1905_07519
