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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1905_07519.Constitutive
public import Papers.arxiv_1905_07519.Variational
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Coupled Fracture Energy and Euler–Lagrange Variational Inequalities

Formalization of the coupled anisotropic phase-field brittle fracture variational principle and
its directional Euler–Lagrange equations and variational inequalities:

1. **Coupled energy functional and four-term split (Section 2.2–2.3, Formulations 2.1–2.2)**:
   `totalPseudoEnergyDensity` and `coupledEnergy` combining bulk work density
   `w_bulk(ε(u), d; M)`, fracture dissipation `G_c γ_l(d, ∇d; M)`, and boundary traction work,
   with exact additive decomposition (`coupledEnergy_eq_split`).
2. **Directional Euler–Lagrange derivatives and optimality conditions (Section 2.3, Formulation
   2.3)**: `eulerLagrangeMech`, `eulerLagrangePhase`, rigorous differentiation under the integral
   sign (`hasDerivAt_coupledEnergy_disp`, `hasDerivAt_coupledEnergy_phase`), displacement
   stationarity `ℰ_u(u, d; δu) = 0`, and the constrained `W_in` variational inequality
   `ℰ_d(u, d; δd - d) ≥ 0` (`eulerLagrangePhase_nonneg_of_isMin`).

## Main declarations

- **Coupled energy & four-term split**: `Papers.arxiv_1905_07519.totalPseudoEnergyDensity`,
  `Papers.arxiv_1905_07519.coupledEnergy`, `Papers.arxiv_1905_07519.coupledEnergy_eq_split`,
  `Papers.arxiv_1905_07519.coupledEnergy_eq_totalPseudoEnergyDensity`.
- **Euler–Lagrange forms & variational derivatives**:
  `Papers.arxiv_1905_07519.eulerLagrangeMech`,
  `Papers.arxiv_1905_07519.eulerLagrangeMech_eq_sigmaTotal`,
  `Papers.arxiv_1905_07519.eulerLagrangePhase`,
  `Papers.arxiv_1905_07519.eulerLagrangePhase_eq_sigma_form`,
  `Papers.arxiv_1905_07519.hasDerivAt_coupledEnergy_disp`,
  `Papers.arxiv_1905_07519.hasDerivAt_coupledEnergy_phase`,
  `Papers.arxiv_1905_07519.eulerLagrangeMech_eq_zero_of_isLocalMin`,
  `Papers.arxiv_1905_07519.eulerLagrangeMech_eq_zero_of_min_dirichlet`,
  `Papers.arxiv_1905_07519.eulerLagrangePhase_nonneg_of_isMin`.

## Source correspondence

Formalizes Section 2.2–2.3 of `arXiv:1905.07519` (`sec2.tex`):
- Formulations `\label{form_1}` and `\label{form_2}`: total pseudo-energy density and four-term
  coupled energy decomposition.
- Formulation `\label{form_3}`: directional derivatives `ℰ_u(u, d; δu) = 0` and
  `ℰ_d(u, d; δd - d) ≥ 0` (repaired on the constrained irreversibility cone `W_in`).

## Formalization notes

See `Papers/arxiv-1905.07519/README.md` (`## Formalization Notes`): Formulation 2.3
(`\label{form_3}`, line 398 of `sec2.tex`) writes `∀ δd ∈ W ∩ L^∞` for the variational inequality
test function rather than `δd ∈ W_in` (explicitly disproved and repaired in
`Papers.arxiv_1905_07519.PhaseFieldErrata` and `eulerLagrangePhase_nonneg_of_isMin`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_1905_07519

/-! ### 1. Coupled Energy Functional and Four-Term Decomposition -/

section CoupledEnergy

variable {dim : ℕ}

/-- Total pseudo-energy density `w(ε, d, ∇d; M) = w_bulk(ε, d; M) + G_c γ_l(d, ∇d; M)`
(Section 2.2, Formulation 2.1). -/
def totalPseudoEnergyDensity (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ε : Matrix (Fin dim) (Fin dim) ℝ)
    (hε : ε.IsHermitian) (dVal : ℝ) (gradD : Fin dim → ℝ) : ℝ :=
  wBulk lam mu chi xi kappa dVal hε M + Gc * gammaTotal alpha l dVal gradD M

theorem totalPseudoEnergyDensity_def (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (ε : Matrix (Fin dim) (Fin dim) ℝ)
    (hε : ε.IsHermitian) (dVal : ℝ) (gradD : Fin dim → ℝ) :
    totalPseudoEnergyDensity lam mu chi xi kappa alpha l Gc M ε hε dVal gradD =
      wBulk lam mu chi xi kappa dVal hε M + Gc * gammaTotal alpha l dVal gradD M := by rfl

/-- Coupled anisotropic phase-field brittle fracture energy functional
`ℰ(u, d; M) = ∫_Ω w_bulk(ε(u), d; M) dx + G_c ∫_Ω γ_l(d, ∇d; M) dx - ∫ ⟨τ, u⟩ dμ_N`
(Section 2.2–2.3, Formulations 2.1–2.2). -/
def coupledEnergy (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin dim)))
    (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d : TauCeti.W1p volume Ω 2) : ℝ :=
  ∫ x in Ω, wBulk lam mu chi xi kappa (TauCeti.W1p.value d x) (isHermitian_symGrad u x) M ∂volume +
    Gc * ∫ x in Ω,
      gammaTotal alpha l (TauCeti.W1p.value d x) (TauCeti.W1p.gradient d x).ofLp M ∂volume -
    ∫ x, ⟪tau x, u x⟫_ℝ ∂μN

theorem coupledEnergy_def (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin dim)))
    (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d : TauCeti.W1p volume Ω 2) :
    coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau u d =
      ∫ x in Ω, wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
          (isHermitian_symGrad u x) M ∂volume +
        Gc * ∫ x in Ω,
          gammaTotal alpha l (TauCeti.W1p.value d x) (TauCeti.W1p.gradient d x).ofLp M ∂volume -
        ∫ x, ⟪tau x, u x⟫_ℝ ∂μN := by rfl

/-- Rewrites `coupledEnergy` in terms of the combined density `totalPseudoEnergyDensity` when bulk
and fracture energy densities are integrable on `Ω`. -/
theorem coupledEnergy_eq_totalPseudoEnergyDensity (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin dim)))
    (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d : TauCeti.W1p volume Ω 2)
    (hBulk : IntegrableOn (fun x ↦
      wBulk lam mu chi xi kappa (TauCeti.W1p.value d x) (isHermitian_symGrad u x) M) Ω volume)
    (hFrac : IntegrableOn (fun x ↦
      gammaTotal alpha l (TauCeti.W1p.value d x) (TauCeti.W1p.gradient d x).ofLp M) Ω volume) :
    coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau u d =
      ∫ x in Ω, totalPseudoEnergyDensity lam mu chi xi kappa alpha l Gc M (symGrad u x)
          (isHermitian_symGrad u x) (TauCeti.W1p.value d x)
          (TauCeti.W1p.gradient d x).ofLp ∂volume -
        ∫ x, ⟪tau x, u x⟫_ℝ ∂μN := by
  rw [coupledEnergy_def, ← integral_const_mul Gc, ← integral_add hBulk (hFrac.const_mul Gc)]
  rfl

/-- Four-term decomposition of `coupledEnergy` into matrix deformation, fiber deformation,
matrix fracture, fiber fracture, and external load work (Section 2.3, Formulation 2.2). -/
theorem coupledEnergy_eq_split (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin dim)))
    (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d : TauCeti.W1p volume Ω 2)
    (hIso : IntegrableOn (fun x ↦
      degradation kappa (TauCeti.W1p.value d x) *
          psiIsoPos lam mu (isHermitian_symGrad u x) +
        psiIsoNeg lam mu (isHermitian_symGrad u x)) Ω volume)
    (hAniso : IntegrableOn (fun x ↦
      degradation kappa (TauCeti.W1p.value d x) * psiAniso chi xi (symGrad u x) M) Ω volume)
    (hFracIso : IntegrableOn (fun x ↦
      gammaIso l (TauCeti.W1p.value d x) (TauCeti.W1p.gradient d x).ofLp) Ω volume)
    (hFracAniso : IntegrableOn (fun x ↦
      gammaAniso alpha l (TauCeti.W1p.gradient d x).ofLp M) Ω volume) :
    coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau u d =
      ∫ x in Ω, (degradation kappa (TauCeti.W1p.value d x) *
          psiIsoPos lam mu (isHermitian_symGrad u x) +
        psiIsoNeg lam mu (isHermitian_symGrad u x)) ∂volume +
        ∫ x in Ω, degradation kappa (TauCeti.W1p.value d x) *
          psiAniso chi xi (symGrad u x) M ∂volume +
        Gc * ∫ x in Ω,
          gammaIso l (TauCeti.W1p.value d x) (TauCeti.W1p.gradient d x).ofLp ∂volume +
        Gc * ∫ x in Ω,
          gammaAniso alpha l (TauCeti.W1p.gradient d x).ofLp M ∂volume -
        ∫ x, ⟪tau x, u x⟫_ℝ ∂μN := by
  have hB : ∫ x in Ω, wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
        (isHermitian_symGrad u x) M ∂volume =
      ∫ x in Ω, (degradation kappa (TauCeti.W1p.value d x) *
          psiIsoPos lam mu (isHermitian_symGrad u x) +
        psiIsoNeg lam mu (isHermitian_symGrad u x)) ∂volume +
      ∫ x in Ω, degradation kappa (TauCeti.W1p.value d x) *
        psiAniso chi xi (symGrad u x) M ∂volume := by
    rw [← integral_add hIso hAniso]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [wBulk_def]; ring
  have hF : ∫ x in Ω,
        gammaTotal alpha l (TauCeti.W1p.value d x) (TauCeti.W1p.gradient d x).ofLp M ∂volume =
      ∫ x in Ω, gammaIso l (TauCeti.W1p.value d x) (TauCeti.W1p.gradient d x).ofLp ∂volume +
        ∫ x in Ω, gammaAniso alpha l (TauCeti.W1p.gradient d x).ofLp M ∂volume := by
    rw [← integral_add hFracIso hFracAniso]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ gammaTotal_def ..
  rw [coupledEnergy_def, hB, hF]; ring

end CoupledEnergy

/-! ### 2. Euler–Lagrange Forms and Variational Derivatives -/

section EulerLagrangeForms

variable {dim : ℕ}

/-- Mechanical directional Euler–Lagrange residual `ℰ_u(u, d; δu)` (Section 2.3, Formulation 2.3):
`∫_Ω g(d_+)(σ^{iso,+}:ε(δu)) + ∫_Ω (σ^{iso,-}:ε(δu)) + ∫_Ω g(d_+)(σ^{aniso}:ε(δu)) - ∫ ⟨τ, δu⟩`. -/
def eulerLagrangeMech (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin dim))) (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d : TauCeti.W1p volume Ω 2) : ℝ :=
  ∫ x in Ω, degradation kappa (TauCeti.W1p.value d x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace ∂volume +
    ∫ x in Ω, (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace ∂volume +
    ∫ x in Ω, degradation kappa (TauCeti.W1p.value d x) *
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace ∂volume -
    ∫ x, ⟪tau x, du x⟫_ℝ ∂μN

theorem eulerLagrangeMech_def (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin dim))) (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d : TauCeti.W1p volume Ω 2) :
    eulerLagrangeMech lam mu chi xi kappa M Ω μN tau u du d =
      ∫ x in Ω, degradation kappa (TauCeti.W1p.value d x) *
          (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace ∂volume +
        ∫ x in Ω, (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace ∂volume +
        ∫ x in Ω, degradation kappa (TauCeti.W1p.value d x) *
          (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace ∂volume -
        ∫ x, ⟪tau x, du x⟫_ℝ ∂μN := by rfl

/-- Equivalent total-stress form of `eulerLagrangeMech`: `∫_Ω (σ(ε(u), d; M) : ε(δu)) - ∫ ⟨τ, δu⟩`.
-/
theorem eulerLagrangeMech_eq_sigmaTotal (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin dim)))
    (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d : TauCeti.W1p volume Ω 2)
    (hPos : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace) Ω volume)
    (hNeg : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace) Ω volume)
    (hAniso : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace) Ω volume) :
    eulerLagrangeMech lam mu chi xi kappa M Ω μN tau u du d =
      ∫ x in Ω, (sigmaTotal lam mu chi xi kappa (TauCeti.W1p.value d x)
          (isHermitian_symGrad u x) M * symGrad du x).trace ∂volume -
        ∫ x, ⟪tau x, du x⟫_ℝ ∂μN := by
  rw [eulerLagrangeMech_def, ← integral_add hPos hNeg]
  have h12 : IntegrableOn (fun x ↦
      degradation kappa (TauCeti.W1p.value d x) *
          (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace +
        (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace) Ω volume :=
    hPos.add hNeg
  rw [← integral_add h12 hAniso]
  congr 1
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  rw [sigmaTotal_def, add_mul, smul_mul_assoc, add_mul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_add, smul_eq_mul]
  ring

/-- Phase-field directional Euler–Lagrange residual `ℰ_d(u, d; vd)` (Section 2.3, Formulation 2.3):
`2 (1 - κ) ∫_Ω d_+ (Ψ^{iso,+} + Ψ^{aniso}) vd + G_c ∫_Ω ((1/l)(d - 1) vd + l ⟨∇d, (I + α M) ∇vd⟩)`.
-/
def eulerLagrangePhase (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin dim)))
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d vd : TauCeti.W1p volume Ω 2) : ℝ :=
  2 * (1 - kappa) * ∫ x in Ω, macaulayPos (TauCeti.W1p.value d x) *
      (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) *
      TauCeti.W1p.value vd x ∂volume +
    Gc * ∫ x in Ω, ((1 / l) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x +
      l * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
      alpha * l * ⟪TauCeti.W1p.gradient d x,
        M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ) ∂volume

theorem eulerLagrangePhase_def (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin dim)))
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d vd : TauCeti.W1p volume Ω 2) :
    eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d vd =
      2 * (1 - kappa) * ∫ x in Ω, macaulayPos (TauCeti.W1p.value d x) *
          (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) *
          TauCeti.W1p.value vd x ∂volume +
        Gc * ∫ x in Ω, ((1 / l) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x +
          l * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
          alpha * l * ⟪TauCeti.W1p.gradient d x,
            M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ) ∂volume := by rfl

/-- Stress-contraction identity equating `2 (Ψ^{iso,+} + Ψ^{aniso})` in `eulerLagrangePhase` with
`((σ^{iso,+} + σ^{aniso}) : ε(u))` from Formulation 2.3 on a finite-measure domain `Ω` (Section
2.3). -/
theorem eulerLagrangePhase_eq_sigma_form (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d vd : TauCeti.W1p volume Ω 2) :
    eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d vd =
      (1 - kappa) * ∫ x in Ω, macaulayPos (TauCeti.W1p.value d x) *
          ((sigmaIsoPos lam mu (isHermitian_symGrad u x) +
            sigmaAniso chi xi (symGrad u x) M) * symGrad u x).trace *
          TauCeti.W1p.value vd x ∂volume +
        Gc * ∫ x in Ω, ((1 / l) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x +
          l * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ) ∂volume +
        Gc * ∫ x in Ω, alpha * l * ⟪TauCeti.W1p.gradient d x,
          M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ ∂volume := by
  rw [eulerLagrangePhase_def]
  have h1 : 2 * (1 - kappa) * ∫ x in Ω, macaulayPos (TauCeti.W1p.value d x) *
        (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) *
        TauCeti.W1p.value vd x ∂volume =
      (1 - kappa) * ∫ x in Ω, macaulayPos (TauCeti.W1p.value d x) *
        ((sigmaIsoPos lam mu (isHermitian_symGrad u x) +
          sigmaAniso chi xi (symGrad u x) M) * symGrad u x).trace *
        TauCeti.W1p.value vd x ∂volume := by
    rw [mul_comm (2 : ℝ) (1 - kappa), mul_assoc (1 - kappa) (2 : ℝ), ← integral_const_mul (2 : ℝ)]
    congr 1
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [trace_sigmaPos_add_sigmaAniso_mul lam mu chi xi (isHermitian_symGrad u x) M]
    ring
  have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) := ⟨hΩ⟩
  have h1Mem : MemLp (fun _ : EuclideanSpace ℝ (Fin dim) ↦ (1 : ℝ)) 2 (volume.restrict Ω) :=
    memLp_const 1
  have hVdInt : IntegrableOn (fun x ↦ TauCeti.W1p.value vd x) Ω volume :=
    (h1Mem.integrable_mul (Lp.memLp (TauCeti.W1p.value vd))).congr
      (ae_of_all _ fun _ ↦ one_mul _)
  have hIntA : IntegrableOn (fun x ↦
      (1 / l) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x +
      l * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ) Ω volume := by
    have hdv := (Lp.memLp (TauCeti.W1p.value d)).integrable_mul (Lp.memLp (TauCeti.W1p.value vd))
    have hlin : IntegrableOn
        (fun x ↦ (1 / l) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x) Ω volume :=
      ((hdv.sub hVdInt).const_mul (1 / l)).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, Pi.mul_apply]; ring)
    have hg := ((Lp.memLp (TauCeti.W1p.gradient d)).integrable_inner
      (Lp.memLp (TauCeti.W1p.gradient vd))).const_mul l
    exact hlin.add hg
  have hIntB : IntegrableOn (fun x ↦ alpha * l *
      ⟪TauCeti.W1p.gradient d x, M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ) Ω volume := by
    let L : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
      M.toEuclideanLin.toContinuousLinearMap
    exact ((Lp.memLp (TauCeti.W1p.gradient d)).integrable_inner
      (L.comp_memLp (TauCeti.W1p.gradient vd))).const_mul (alpha * l)
  rw [h1, integral_add hIntA hIntB, mul_add]
  ring

section FrobeniusHelpers

open scoped Matrix.Norms.Frobenius

private lemma inv2_eq_frobenius_norm_sq {dim : ℕ} {ε : Matrix (Fin dim) (Fin dim) ℝ}
    (hε : ε.IsSymm) : inv2 ε = ‖ε‖ ^ 2 := by
  rw [inv2_def, Matrix.trace, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hε.apply j i]

private lemma abs_trace_mul_le_frobenius {dim : ℕ} (A B : Matrix (Fin dim) (Fin dim) ℝ) :
    |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have h1 : (A * B).trace = ⟪Aᴴ, B⟫_ℝ := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h1, ← frobenius_norm_conjTranspose A]
  exact abs_real_inner_le_norm Aᴴ B

private lemma abs_trace_le_frobenius {dim : ℕ} (A : Matrix (Fin dim) (Fin dim) ℝ) :
    |A.trace| ≤ ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ * ‖A‖ := by
  simpa only [Matrix.one_mul] using
    abs_trace_mul_le_frobenius (1 : Matrix (Fin dim) (Fin dim) ℝ) A

private lemma frobenius_norm_strainPos_le {dim : ℕ} {ε : Matrix (Fin dim) (Fin dim) ℝ}
    (hε : ε.IsHermitian) : ‖strainPos hε‖ ≤ ‖ε‖ := by
  rw [strainPos_def]
  simpa only [sub_zero] using
    hε.frobenius_norm_posSemidefPart_sub_le_of_posSemidef PosSemidef.zero

private lemma frobenius_norm_strainNeg_le {dim : ℕ} {ε : Matrix (Fin dim) (Fin dim) ℝ}
    (hε : ε.IsHermitian) : ‖strainNeg hε‖ ≤ ‖ε‖ := by
  rw [strainNeg_def, norm_neg]
  simpa only [sub_zero, norm_neg] using
    hε.neg.frobenius_norm_posSemidefPart_sub_le_of_posSemidef PosSemidef.zero

private lemma abs_macaulayPos_le (x : ℝ) : |macaulayPos x| ≤ |x| := by
  rw [macaulayPos_eq_max]; rcases le_total x 0 with h | h <;> simp [h]

private lemma abs_macaulayNeg_le (x : ℝ) : |macaulayNeg x| ≤ |x| := by
  rw [macaulayNeg_eq_min]; rcases le_total x 0 with h | h <;> simp [h]

private lemma abs_degradation_le {kappa dVal Dmax : ℝ} (hd : |dVal| ≤ Dmax) :
    |degradation kappa dVal| ≤ |1 - kappa| * max Dmax 0 ^ 2 + |kappa| := by
  have hD : 0 ≤ max Dmax 0 := le_max_right Dmax 0
  have hdD : |macaulayPos dVal| ≤ max Dmax 0 :=
    (abs_macaulayPos_le dVal).trans (hd.trans (le_max_left _ _))
  have hsq : |macaulayPos dVal| ^ 2 ≤ max Dmax 0 ^ 2 := by
    nlinarith [abs_nonneg (macaulayPos dVal)]
  rw [degradation_def]
  calc |(1 - kappa) * (macaulayPos dVal) ^ 2 + kappa|
      ≤ |1 - kappa| * |macaulayPos dVal| ^ 2 + |kappa| := by
          rw [← abs_pow, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |1 - kappa| * max Dmax 0 ^ 2 + |kappa| := by nlinarith [abs_nonneg (1 - kappa)]

private lemma frobenius_norm_sigmaIsoPos_le {dim : ℕ} (lam mu : ℝ)
    {ε : Matrix (Fin dim) (Fin dim) ℝ} (hε : ε.IsHermitian) :
    ‖sigmaIsoPos lam mu hε‖ ≤
      (|lam| * ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ ^ 2 + 2 * |mu|) * ‖ε‖ := by
  rw [sigmaIsoPos_def]
  have h1 : |inv1Pos ε| ≤ ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ * ‖ε‖ :=
    inv1Pos_def ε ▸ inv1_def ε ▸ (abs_macaulayPos_le _).trans (abs_trace_le_frobenius ε)
  have h2 := frobenius_norm_strainPos_le hε
  have ha := norm_add_le ((lam * inv1Pos ε) • (1 : Matrix (Fin dim) (Fin dim) ℝ))
    ((2 * mu) • strainPos hε)
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha
  have hlam : 0 ≤ |lam| := abs_nonneg _
  have hmu : 0 ≤ 2 * |mu| := by positivity
  have hI : 0 ≤ ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ := norm_nonneg _
  exact ha.trans (by calc |lam| * |inv1Pos ε| * ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ +
        2 * |mu| * ‖strainPos hε‖
      ≤ |lam| * (‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ * ‖ε‖) *
          ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ + 2 * |mu| * ‖ε‖ := by gcongr
    _ = (|lam| * ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ ^ 2 + 2 * |mu|) * ‖ε‖ := by ring)

private lemma frobenius_norm_sigmaIsoNeg_le {dim : ℕ} (lam mu : ℝ)
    {ε : Matrix (Fin dim) (Fin dim) ℝ} (hε : ε.IsHermitian) :
    ‖sigmaIsoNeg lam mu hε‖ ≤
      (|lam| * ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ ^ 2 + 2 * |mu|) * ‖ε‖ := by
  rw [sigmaIsoNeg_def]
  have h1 : |inv1Neg ε| ≤ ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ * ‖ε‖ :=
    inv1Neg_def ε ▸ inv1_def ε ▸ (abs_macaulayNeg_le _).trans (abs_trace_le_frobenius ε)
  have h2 := frobenius_norm_strainNeg_le hε
  have ha := norm_add_le ((lam * inv1Neg ε) • (1 : Matrix (Fin dim) (Fin dim) ℝ))
    ((2 * mu) • strainNeg hε)
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha
  have hlam : 0 ≤ |lam| := abs_nonneg _
  have hmu : 0 ≤ 2 * |mu| := by positivity
  have hI : 0 ≤ ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ := norm_nonneg _
  exact ha.trans (by calc |lam| * |inv1Neg ε| * ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ +
        2 * |mu| * ‖strainNeg hε‖
      ≤ |lam| * (‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ * ‖ε‖) *
          ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ + 2 * |mu| * ‖ε‖ := by gcongr
    _ = (|lam| * ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ ^ 2 + 2 * |mu|) * ‖ε‖ := by ring)

private lemma frobenius_norm_sigmaAniso_le {dim : ℕ} (chi xi : ℝ)
    (ε M : Matrix (Fin dim) (Fin dim) ℝ) :
    ‖sigmaAniso chi xi ε M‖ ≤ (|chi| * ‖M‖ ^ 2 + 4 * |xi| * ‖M‖) * ‖ε‖ := by
  rw [sigmaAniso_def]
  have h4 : |inv4 ε M| ≤ ‖ε‖ * ‖M‖ := by
    rw [inv4_def]; exact abs_trace_mul_le_frobenius ε M
  have h5 : ‖ε * M + M * ε‖ ≤ 2 * ‖M‖ * ‖ε‖ := by
    calc ‖ε * M + M * ε‖ ≤ ‖ε‖ * ‖M‖ + ‖M‖ * ‖ε‖ :=
          (norm_add_le _ _).trans (add_le_add (frobenius_norm_mul ε M) (frobenius_norm_mul M ε))
      _ = 2 * ‖M‖ * ‖ε‖ := by ring
  calc ‖(chi * inv4 ε M) • M + (2 * xi) • (ε * M + M * ε)‖
      ≤ |chi| * |inv4 ε M| * ‖M‖ + 2 * |xi| * ‖ε * M + M * ε‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs, abs_mul]
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ |chi| * (‖ε‖ * ‖M‖) * ‖M‖ + 2 * |xi| * (2 * ‖M‖ * ‖ε‖) := by
          have hchi : 0 ≤ |chi| := abs_nonneg _
          have hxi : 0 ≤ 2 * |xi| := by positivity
          have hM : 0 ≤ ‖M‖ := norm_nonneg _
          gcongr
    _ = (|chi| * ‖M‖ ^ 2 + 4 * |xi| * ‖M‖) * ‖ε‖ := by ring

private lemma abs_trace_sigmaTotal_mul_le {dim : ℕ} (lam mu chi xi kappa Dmax : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ dVal : ℝ, |dVal| ≤ Dmax →
      ∀ (ε δ : Matrix (Fin dim) (Fin dim) ℝ) (hε : ε.IsHermitian),
        |(sigmaTotal lam mu chi xi kappa dVal hε M * δ).trace| ≤ C * ‖ε‖ * ‖δ‖ := by
  let cg : ℝ := |1 - kappa| * max Dmax 0 ^ 2 + |kappa|
  let cIso : ℝ := |lam| * ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ ^ 2 + 2 * |mu|
  let cAniso : ℝ := |chi| * ‖M‖ ^ 2 + 4 * |xi| * ‖M‖
  refine ⟨cg * (cIso + cAniso) + cIso, by positivity, fun dVal hd ε δ hε ↦ ?_⟩
  have hSig : ‖sigmaTotal lam mu chi xi kappa dVal hε M‖ ≤
      (cg * (cIso + cAniso) + cIso) * ‖ε‖ := by
    rw [sigmaTotal_def]
    have hD := abs_degradation_le (kappa := kappa) hd
    have hP := frobenius_norm_sigmaIsoPos_le lam mu hε
    have hA := frobenius_norm_sigmaAniso_le chi xi ε M
    have hN := frobenius_norm_sigmaIsoNeg_le lam mu hε
    calc ‖degradation kappa dVal • (sigmaIsoPos lam mu hε + sigmaAniso chi xi ε M) +
            sigmaIsoNeg lam mu hε‖
        ≤ |degradation kappa dVal| * (‖sigmaIsoPos lam mu hε‖ + ‖sigmaAniso chi xi ε M‖) +
            ‖sigmaIsoNeg lam mu hε‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
      _ ≤ cg * (cIso * ‖ε‖ + cAniso * ‖ε‖) + cIso * ‖ε‖ := by
          have hcg : 0 ≤ cg := by positivity
          gcongr
      _ = (cg * (cIso + cAniso) + cIso) * ‖ε‖ := by ring
  calc |(sigmaTotal lam mu chi xi kappa dVal hε M * δ).trace|
      ≤ ‖sigmaTotal lam mu chi xi kappa dVal hε M‖ * ‖δ‖ := abs_trace_mul_le_frobenius _ _
    _ ≤ ((cg * (cIso + cAniso) + cIso) * ‖ε‖) * ‖δ‖ :=
        mul_le_mul_of_nonneg_right hSig (norm_nonneg δ)
    _ = (cg * (cIso + cAniso) + cIso) * ‖ε‖ * ‖δ‖ := by ring

private lemma abs_wBulk_le {dim : ℕ} (lam mu chi xi kappa Dmax : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ dVal : ℝ, |dVal| ≤ Dmax →
      ∀ (ε : Matrix (Fin dim) (Fin dim) ℝ) (hε : ε.IsHermitian),
        |wBulk lam mu chi xi kappa dVal hε M| ≤ C * ‖ε‖ ^ 2 := by
  let cg : ℝ := |1 - kappa| * max Dmax 0 ^ 2 + |kappa|
  let cI : ℝ := ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖
  let cPsi : ℝ := (|lam| / 2) * cI ^ 2 + |mu|
  let cAniso : ℝ := (1 / 2) * |chi| * ‖M‖ ^ 2 + 2 * |xi| * ‖M‖
  refine ⟨cg * (cPsi + cAniso) + cPsi, by positivity, fun dVal hd ε hε ↦ ?_⟩
  have h1p : |inv1Pos ε| ≤ cI * ‖ε‖ :=
    inv1Pos_def ε ▸ inv1_def ε ▸ (abs_macaulayPos_le _).trans (abs_trace_le_frobenius ε)
  have h1n : |inv1Neg ε| ≤ cI * ‖ε‖ :=
    inv1Neg_def ε ▸ inv1_def ε ▸ (abs_macaulayNeg_le _).trans (abs_trace_le_frobenius ε)
  have h2p : |inv2Pos hε| ≤ ‖ε‖ ^ 2 := by
    rw [inv2Pos_def,
      inv2_eq_frobenius_norm_sq (isHermitian_iff_isSymm.mp (isHermitian_strainPos hε)),
      abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_strainPos_le hε) 2
  have h2n : |inv2Neg hε| ≤ ‖ε‖ ^ 2 := by
    rw [inv2Neg_def,
      inv2_eq_frobenius_norm_sq (isHermitian_iff_isSymm.mp (isHermitian_strainNeg hε)),
      abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_strainNeg_le hε) 2
  have hpPos : |psiIsoPos lam mu hε| ≤ cPsi * ‖ε‖ ^ 2 := by
    rw [psiIsoPos_def]
    have hlam : 0 ≤ |lam| / 2 := by positivity
    have hmu : 0 ≤ |mu| := abs_nonneg _
    calc |(lam / 2) * (inv1Pos ε) ^ 2 + mu * inv2Pos hε|
        ≤ (|lam| / 2) * |inv1Pos ε| ^ 2 + |mu| * |inv2Pos hε| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (abs_mul _ _).le)
          rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
      _ ≤ (|lam| / 2) * (cI * ‖ε‖) ^ 2 + |mu| * ‖ε‖ ^ 2 := by gcongr
      _ = cPsi * ‖ε‖ ^ 2 := by dsimp only [cPsi]; ring
  have hpNeg : |psiIsoNeg lam mu hε| ≤ cPsi * ‖ε‖ ^ 2 := by
    rw [psiIsoNeg_def]
    have hlam : 0 ≤ |lam| / 2 := by positivity
    have hmu : 0 ≤ |mu| := abs_nonneg _
    calc |(lam / 2) * (inv1Neg ε) ^ 2 + mu * inv2Neg hε|
        ≤ (|lam| / 2) * |inv1Neg ε| ^ 2 + |mu| * |inv2Neg hε| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (abs_mul _ _).le)
          rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
      _ ≤ (|lam| / 2) * (cI * ‖ε‖) ^ 2 + |mu| * ‖ε‖ ^ 2 := by gcongr
      _ = cPsi * ‖ε‖ ^ 2 := by dsimp only [cPsi]; ring
  have hpAniso : |psiAniso chi xi ε M| ≤ cAniso * ‖ε‖ ^ 2 := by
    rw [psiAniso_def]
    have h4 : |inv4 ε M| ≤ ‖ε‖ * ‖M‖ := inv4_def ε M ▸ abs_trace_mul_le_frobenius ε M
    have h5 : |inv5 ε M| ≤ ‖ε‖ ^ 2 * ‖M‖ := by
      rw [inv5_def]
      calc |((ε * ε) * M).trace| ≤ ‖ε * ε‖ * ‖M‖ := abs_trace_mul_le_frobenius _ _
        _ ≤ (‖ε‖ * ‖ε‖) * ‖M‖ := mul_le_mul_of_nonneg_right (frobenius_norm_mul ε ε) (norm_nonneg M)
        _ = ‖ε‖ ^ 2 * ‖M‖ := by ring
    have hc : 0 ≤ (1 / 2) * |chi| := by positivity
    have hx : 0 ≤ 2 * |xi| := by positivity
    calc |(1 / 2) * chi * (inv4 ε M) ^ 2 + 2 * xi * inv5 ε M|
        ≤ (1 / 2) * |chi| * |inv4 ε M| ^ 2 + 2 * |xi| * |inv5 ε M| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
          · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (1 / 2) * |chi| * (‖ε‖ * ‖M‖) ^ 2 + 2 * |xi| * (‖ε‖ ^ 2 * ‖M‖) := by gcongr
      _ = cAniso * ‖ε‖ ^ 2 := by dsimp only [cAniso]; ring
  rw [wBulk_def]
  have hD := abs_degradation_le (kappa := kappa) hd
  have hcg : 0 ≤ cg := by positivity
  calc |degradation kappa dVal * (psiIsoPos lam mu hε + psiAniso chi xi ε M) +
          psiIsoNeg lam mu hε|
      ≤ |degradation kappa dVal| * (|psiIsoPos lam mu hε| + |psiAniso chi xi ε M|) +
          |psiIsoNeg lam mu hε| :=
        (abs_add_le _ _).trans (add_le_add ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _))) le_rfl)
    _ ≤ cg * (cPsi * ‖ε‖ ^ 2 + cAniso * ‖ε‖ ^ 2) + cPsi * ‖ε‖ ^ 2 := by gcongr
    _ = (cg * (cPsi + cAniso) + cPsi) * ‖ε‖ ^ 2 := by ring

private lemma continuousOn_entry_symGrad {dim : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    (hu : ContinuousOn (fderiv ℝ u) Ω) (i j : Fin dim) :
    ContinuousOn (fun x ↦ symGrad u x i j) Ω := by
  let ei := EuclideanSpace.basisFun (Fin dim) ℝ i
  let ej := EuclideanSpace.basisFun (Fin dim) ℝ j
  have hdef : ∀ x (a b : Fin dim),
      Matrix.deformationMatrix u x a b =
        ⟪EuclideanSpace.basisFun (Fin dim) ℝ a,
          fderiv ℝ u x (EuclideanSpace.basisFun (Fin dim) ℝ b)⟫_ℝ := by
    intro x a b
    rw [← Matrix.deformationMatrix_mulVec u x (EuclideanSpace.basisFun (Fin dim) ℝ b),
      EuclideanSpace.basisFun_inner]
    simp only [Matrix.toLpLin_apply, mulVec, dotProduct, EuclideanSpace.basisFun_apply]
    simp
  have hEq : (fun x ↦ symGrad u x i j) = fun x ↦
      (1 / 2 : ℝ) * (⟪ei, fderiv ℝ u x ej⟫_ℝ + ⟪ej, fderiv ℝ u x ei⟫_ℝ) := by
    ext x
    rw [symGrad_def, Matrix.infinitesimalStrain_apply, hdef x i j, hdef x j i]
  rw [hEq]
  exact continuousOn_const.mul ((continuousOn_const.inner (hu.clm_apply continuousOn_const)).add
    (continuousOn_const.inner (hu.clm_apply continuousOn_const)))

private lemma continuousOn_strainPos_entry {dim : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {A : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) Ω)
    (hHerm : ∀ x, (A x).IsHermitian) (i j : Fin dim) :
    ContinuousOn (fun x ↦ strainPos (hHerm x) i j) Ω := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨x₀, hx₀⟩ ↦ ?_
  have hnorm : Tendsto (fun x : Ω ↦ ‖A x - A x₀‖) (𝓝 ⟨x₀, hx₀⟩) (𝓝 0) := by
    have hsq : Tendsto (fun x : Ω ↦ ∑ a : Fin dim, ∑ b : Fin dim, (A x a b - A x₀ a b) ^ 2)
        (𝓝 ⟨x₀, hx₀⟩) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _a : Fin dim, ∑ _b : Fin dim, (0 : ℝ) ^ 2 := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ ?_
      have hcont : ContinuousAt (fun x : Ω ↦ A x.1 a b) ⟨x₀, hx₀⟩ :=
        (continuousOn_iff_continuous_domRestrict.mp (hA a b)).continuousAt
      simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hcont.tendsto.sub (tendsto_const_nhds (x := A x₀ a b))).pow 2
    have hsqrt : Tendsto (fun x : Ω ↦
        Real.sqrt (∑ a : Fin dim, ∑ b : Fin dim, (A x a b - A x₀ a b) ^ 2))
        (𝓝 ⟨x₀, hx₀⟩) (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun x ↦ ?_
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp [Matrix.sub_apply]
  have hle : ∀ x : Ω, ‖strainPos (hHerm x) i j - strainPos (hHerm x₀) i j‖ ≤ ‖A x - A x₀‖ := by
    intro x; simp only [strainPos_def]
    exact (norm_apply_le_frobenius_norm
      ((hHerm x).posSemidefPart - (hHerm x₀).posSemidefPart) i j).trans
      ((hHerm x).frobenius_norm_posSemidefPart_sub_le (hHerm x₀))
  have hlim := squeeze_zero_norm hle hnorm
  change Tendsto (fun x : Ω ↦ strainPos (hHerm x.1) i j) (𝓝 ⟨x₀, hx₀⟩)
    (𝓝 (strainPos (hHerm x₀) i j))
  simpa only [sub_add_cancel, zero_add] using
    hlim.add (tendsto_const_nhds (x := strainPos (hHerm x₀) i j))

private lemma continuousOn_strainNeg_entry {dim : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {A : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) Ω)
    (hHerm : ∀ x, (A x).IsHermitian) (i j : Fin dim) :
    ContinuousOn (fun x ↦ strainNeg (hHerm x) i j) Ω := by
  have hc := continuousOn_strainPos_entry (fun a b ↦ (hA a b).neg) (fun x ↦ (hHerm x).neg) i j
  have hEq : (fun x ↦ strainNeg (hHerm x) i j) =
      fun x ↦ -(strainPos (hHerm x).neg i j) := by
    ext x; rw [strainNeg_def, strainPos_def, Matrix.neg_apply]
  rw [hEq]
  exact hc.neg

private lemma continuous_degradation (kappa : ℝ) : Continuous (degradation kappa) := by
  have hEq : degradation kappa = fun d : ℝ ↦ (1 - kappa) * (max d 0) ^ 2 + kappa := by
    ext d; rw [degradation_def, macaulayPos_eq_max]
  rw [hEq]
  fun_prop

private lemma continuousOn_inv1_of_entries {dim : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {A : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) Ω) :
    ContinuousOn (fun x ↦ inv1 (A x)) Ω := by
  have hEq : (fun x ↦ inv1 (A x)) = fun x ↦ ∑ i : Fin dim, A x i i := by
    ext x; simp only [inv1_def, Matrix.trace, Matrix.diag_apply]
  rw [hEq]
  exact continuousOn_finsetSum _ fun i _ ↦ hA i i

private lemma continuousOn_inv4_of_entries {dim : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {A : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) Ω) (M : Matrix (Fin dim) (Fin dim) ℝ) :
    ContinuousOn (fun x ↦ inv4 (A x) M) Ω := by
  have hEq : (fun x ↦ inv4 (A x) M) = fun x ↦ ∑ i : Fin dim, ∑ j : Fin dim, A x i j * M j i := by
    ext x; simp only [inv4_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [hEq]
  exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
    (hA i j).mul continuousOn_const

private lemma continuousOn_sigmaIsoPos_entry {dim : ℕ} (lam mu : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {A : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) Ω)
    (hHerm : ∀ x, (A x).IsHermitian) (i j : Fin dim) :
    ContinuousOn (fun x ↦ sigmaIsoPos lam mu (hHerm x) i j) Ω := by
  have hcPos := continuousOn_strainPos_entry hA hHerm i j
  have hInv1 := continuousOn_inv1_of_entries hA
  have hEq : (fun x ↦ sigmaIsoPos lam mu (hHerm x) i j) = fun x ↦
      lam * max (inv1 (A x)) 0 * (1 : Matrix (Fin dim) (Fin dim) ℝ) i j +
        2 * mu * strainPos (hHerm x) i j := by
    ext x; simp only [sigmaIsoPos_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      inv1Pos_def, macaulayPos_eq_max]
  rw [hEq]
  exact ((continuousOn_const.mul (hInv1.sup continuousOn_const)).mul continuousOn_const).add
    (continuousOn_const.mul hcPos)

private lemma continuousOn_sigmaIsoNeg_entry {dim : ℕ} (lam mu : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {A : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) Ω)
    (hHerm : ∀ x, (A x).IsHermitian) (i j : Fin dim) :
    ContinuousOn (fun x ↦ sigmaIsoNeg lam mu (hHerm x) i j) Ω := by
  have hcNeg := continuousOn_strainNeg_entry hA hHerm i j
  have hInv1 := continuousOn_inv1_of_entries hA
  have hEq : (fun x ↦ sigmaIsoNeg lam mu (hHerm x) i j) = fun x ↦
      lam * min (inv1 (A x)) 0 * (1 : Matrix (Fin dim) (Fin dim) ℝ) i j +
        2 * mu * strainNeg (hHerm x) i j := by
    ext x; simp only [sigmaIsoNeg_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      inv1Neg_def, macaulayNeg_eq_min]
  rw [hEq]
  exact ((continuousOn_const.mul (hInv1.inf continuousOn_const)).mul continuousOn_const).add
    (continuousOn_const.mul hcNeg)

private lemma continuousOn_sigmaAniso_entry {dim : ℕ} (chi xi : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {A : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) Ω) (i j : Fin dim) :
    ContinuousOn (fun x ↦ sigmaAniso chi xi (A x) M i j) Ω := by
  have hInv4 := continuousOn_inv4_of_entries hA M
  have hEq : (fun x ↦ sigmaAniso chi xi (A x) M i j) = fun x ↦
      chi * inv4 (A x) M * M i j + 2 * xi *
        (∑ k : Fin dim, A x i k * M k j + ∑ k : Fin dim, M i k * A x k j) := by
    ext x
    simp only [sigmaAniso_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  rw [hEq]
  exact ((continuousOn_const.mul hInv4).mul continuousOn_const).add
    (continuousOn_const.mul
      ((continuousOn_finsetSum _ fun k _ ↦ (hA i k).mul continuousOn_const).add
        (continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul (hA k j))))

private lemma continuousOn_trace_matrix_mul {dim : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {S B : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hS : ∀ i j, ContinuousOn (fun x ↦ S x i j) Ω)
    (hB : ∀ i j, ContinuousOn (fun x ↦ B x i j) Ω) :
    ContinuousOn (fun x ↦ (S x * B x).trace) Ω := by
  have hEq : (fun x ↦ (S x * B x).trace) =
      fun x ↦ ∑ i : Fin dim, ∑ k : Fin dim, S x i k * B x k i := by
    ext x; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [hEq]
  exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun k _ ↦
    (hS i k).mul (hB k i)

private lemma continuousOn_wBulk_of_symGrad {dim : ℕ} (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {A : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) Ω) (hHerm : ∀ x, (A x).IsHermitian)
    {dVal : EuclideanSpace ℝ (Fin dim) → ℝ} (hΩ : IsOpen Ω)
    (hd : AEStronglyMeasurable dVal (volume.restrict Ω)) :
    AEStronglyMeasurable (fun x ↦ wBulk lam mu chi xi kappa (dVal x) (hHerm x) M)
      (volume.restrict Ω) := by
  have hcPos := continuousOn_strainPos_entry hA hHerm
  have hcNeg := continuousOn_strainNeg_entry hA hHerm
  have hInv1 := continuousOn_inv1_of_entries hA
  have hInv4 := continuousOn_inv4_of_entries hA M
  have hInv2p : ContinuousOn (fun x ↦ inv2Pos (hHerm x)) Ω := by
    rw [show (fun x ↦ inv2Pos (hHerm x)) = fun x ↦
        ∑ i : Fin dim, ∑ j : Fin dim, strainPos (hHerm x) i j * strainPos (hHerm x) j i from
      funext fun x ↦ by simp only [inv2Pos_def, inv2_def, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply]]
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (hcPos i j).mul (hcPos j i)
  have hInv2n : ContinuousOn (fun x ↦ inv2Neg (hHerm x)) Ω := by
    rw [show (fun x ↦ inv2Neg (hHerm x)) = fun x ↦
        ∑ i : Fin dim, ∑ j : Fin dim, strainNeg (hHerm x) i j * strainNeg (hHerm x) j i from
      funext fun x ↦ by simp only [inv2Neg_def, inv2_def, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply]]
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (hcNeg i j).mul (hcNeg j i)
  have hInv5 : ContinuousOn (fun x ↦ inv5 (A x) M) Ω := by
    rw [show (fun x ↦ inv5 (A x) M) = fun x ↦
        ∑ i : Fin dim, ∑ k : Fin dim, (∑ j : Fin dim, A x i j * A x j k) * M k i from
      funext fun x ↦ by simp only [inv5_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]]
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun k _ ↦
      (continuousOn_finsetSum _ fun j _ ↦ (hA i j).mul (hA j k)).mul continuousOn_const
  have hPsiPos : ContinuousOn (fun x ↦ psiIsoPos lam mu (hHerm x)) Ω := by
    rw [show (fun x ↦ psiIsoPos lam mu (hHerm x)) =
        fun x ↦ (lam / 2) * (max (inv1 (A x)) 0) ^ 2 + mu * inv2Pos (hHerm x) from
      funext fun x ↦ by simp only [psiIsoPos_def, inv1Pos_def, macaulayPos_eq_max]]
    exact (continuousOn_const.mul ((hInv1.sup continuousOn_const).pow 2)).add
      (continuousOn_const.mul hInv2p)
  have hPsiNeg : ContinuousOn (fun x ↦ psiIsoNeg lam mu (hHerm x)) Ω := by
    rw [show (fun x ↦ psiIsoNeg lam mu (hHerm x)) =
        fun x ↦ (lam / 2) * (min (inv1 (A x)) 0) ^ 2 + mu * inv2Neg (hHerm x) from
      funext fun x ↦ by simp only [psiIsoNeg_def, inv1Neg_def, macaulayNeg_eq_min]]
    exact (continuousOn_const.mul ((hInv1.inf continuousOn_const).pow 2)).add
      (continuousOn_const.mul hInv2n)
  have hPsiAniso : ContinuousOn (fun x ↦ psiAniso chi xi (A x) M) Ω := by
    rw [show (fun x ↦ psiAniso chi xi (A x) M) =
        fun x ↦ (1 / 2) * chi * (inv4 (A x) M) ^ 2 + 2 * xi * inv5 (A x) M from
      funext fun x ↦ by simp only [psiAniso_def]]
    exact (continuousOn_const.mul (hInv4.pow 2)).add (continuousOn_const.mul hInv5)
  have hgMeas := (continuous_degradation kappa).comp_aestronglyMeasurable hd
  have hmPos := hPsiPos.aestronglyMeasurable (μ := volume) hΩ.measurableSet
  have hmNeg := hPsiNeg.aestronglyMeasurable (μ := volume) hΩ.measurableSet
  have hmAn := hPsiAniso.aestronglyMeasurable (μ := volume) hΩ.measurableSet
  have hEq : (fun x ↦ wBulk lam mu chi xi kappa (dVal x) (hHerm x) M) = fun x ↦
      degradation kappa (dVal x) * (psiIsoPos lam mu (hHerm x) + psiAniso chi xi (A x) M) +
        psiIsoNeg lam mu (hHerm x) := by ext x; exact wBulk_def ..
  rw [hEq]
  exact (hgMeas.mul (hmPos.add hmAn)).add hmNeg

private lemma aestronglyMeasurable_trace_sigmaTotal_mul {dim : ℕ} (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {A B : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) Ω)
    (hB : ∀ i j, ContinuousOn (fun x ↦ B x i j) Ω) (hHerm : ∀ x, (A x).IsHermitian)
    {dVal : EuclideanSpace ℝ (Fin dim) → ℝ} (hΩ : IsOpen Ω)
    (hd : AEStronglyMeasurable dVal (volume.restrict Ω)) :
    AEStronglyMeasurable
      (fun x ↦ (sigmaTotal lam mu chi xi kappa (dVal x) (hHerm x) M * B x).trace)
      (volume.restrict Ω) := by
  have hsPos := continuousOn_sigmaIsoPos_entry lam mu hA hHerm
  have hsNeg := continuousOn_sigmaIsoNeg_entry lam mu hA hHerm
  have hsAn := continuousOn_sigmaAniso_entry chi xi M hA
  have hc1 := continuousOn_trace_matrix_mul (fun i j ↦ (hsPos i j).add (hsAn i j)) hB
  have hc2 := continuousOn_trace_matrix_mul hsNeg hB
  have hgMeas := (continuous_degradation kappa).comp_aestronglyMeasurable hd
  have hEq : (fun x ↦ (sigmaTotal lam mu chi xi kappa (dVal x) (hHerm x) M * B x).trace) =
      fun x ↦ degradation kappa (dVal x) *
        ((sigmaIsoPos lam mu (hHerm x) + sigmaAniso chi xi (A x) M) * B x).trace +
        (sigmaIsoNeg lam mu (hHerm x) * B x).trace := by
    ext x; rw [sigmaTotal_def, add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
  rw [hEq]
  exact (hgMeas.mul (hc1.aestronglyMeasurable (μ := volume) hΩ.measurableSet)).add
    (hc2.aestronglyMeasurable (μ := volume) hΩ.measurableSet)

private lemma wBulk_congr_matrix {dim : ℕ} (lam mu chi xi kappa dVal : ℝ)
    {ε₁ ε₂ M : Matrix (Fin dim) (Fin dim) ℝ} (h₁ : ε₁.IsHermitian) (h₂ : ε₂.IsHermitian)
    (heq : ε₁ = ε₂) :
    wBulk lam mu chi xi kappa dVal h₁ M = wBulk lam mu chi xi kappa dVal h₂ M := by
  subst heq; rfl

private lemma trace_sigmaTotal_congr_matrix {dim : ℕ} (lam mu chi xi kappa dVal : ℝ)
    {ε₁ ε₂ δ M : Matrix (Fin dim) (Fin dim) ℝ} (h₁ : ε₁.IsHermitian) (h₂ : ε₂.IsHermitian)
    (heq : ε₁ = ε₂) :
    (sigmaTotal lam mu chi xi kappa dVal h₁ M * δ).trace =
      (sigmaTotal lam mu chi xi kappa dVal h₂ M * δ).trace := by
  subst heq; rfl

private lemma norm_symGrad_mul_le_inv2 {dim : ℕ}
    (u du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (x : EuclideanSpace ℝ (Fin dim)) :
    ‖symGrad u x‖ * ‖symGrad du x‖ ≤ inv2 (symGrad u x) + inv2 (symGrad du x) := by
  rw [inv2_eq_frobenius_norm_sq (isSymm_symGrad u x),
    inv2_eq_frobenius_norm_sq (isSymm_symGrad du x)]
  nlinarith [sq_nonneg (‖symGrad u x‖ - ‖symGrad du x‖)]

private lemma integrableOn_degraded_trace_symGrad {dim : ℕ} (kappa Dmax cS : ℝ) (hcS0 : 0 ≤ cS)
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    {u du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    (d : TauCeti.W1p volume Ω 2)
    (hIntU : IntegrableOn (fun x ↦ inv2 (symGrad u x)) Ω volume)
    (hIntDu : IntegrableOn (fun x ↦ inv2 (symGrad du x)) Ω volume)
    (hdBdd : ∀ᵐ x ∂(volume.restrict Ω), |TauCeti.W1p.value d x| ≤ Dmax)
    {S : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hSc : ∀ i j, ContinuousOn (fun x ↦ S x i j) Ω)
    (hduC : ∀ i j, ContinuousOn (fun x ↦ symGrad du x i j) Ω)
    (hSnorm : ∀ x, ‖S x‖ ≤ cS * ‖symGrad u x‖) :
    IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (S x * symGrad du x).trace) Ω volume := by
  let cg : ℝ := |1 - kappa| * max Dmax 0 ^ 2 + |kappa|
  have hgMeas := (continuous_degradation kappa).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (TauCeti.W1p.value d))
  have hcTr := continuousOn_trace_matrix_mul hSc hduC
  refine ((hIntU.add hIntDu).const_mul (cg * cS)).mono'
    (hgMeas.mul (hcTr.aestronglyMeasurable (μ := volume) Ω.isOpen.measurableSet)) ?_
  filter_upwards [hdBdd] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  have htr : |(S x * symGrad du x).trace| ≤ cS * (inv2 (symGrad u x) + inv2 (symGrad du x)) := by
    have h1 := (abs_trace_mul_le_frobenius (S x) (symGrad du x)).trans
      (mul_le_mul_of_nonneg_right (hSnorm x) (norm_nonneg _))
    have h2 := norm_symGrad_mul_le_inv2 u du x
    calc |(S x * symGrad du x).trace| ≤ cS * (‖symGrad u x‖ * ‖symGrad du x‖) := by linarith
      _ ≤ cS * (inv2 (symGrad u x) + inv2 (symGrad du x)) := mul_le_mul_of_nonneg_left h2 hcS0
  calc |degradation kappa (TauCeti.W1p.value d x)| * |(S x * symGrad du x).trace|
      ≤ cg * (cS * (inv2 (symGrad u x) + inv2 (symGrad du x))) :=
        mul_le_mul (abs_degradation_le hx) htr (abs_nonneg _) (by positivity)
    _ = cg * cS * (inv2 (symGrad u x) + inv2 (symGrad du x)) := by ring

private lemma integrableOn_inv2_symGrad_add_smul {dim : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    {u du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    (huDiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ u x)
    (hduDiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ du x)
    (huCont : ContinuousOn (fderiv ℝ u) Ω) (hduCont : ContinuousOn (fderiv ℝ du) Ω)
    (hIntU : IntegrableOn (fun x ↦ inv2 (symGrad u x)) Ω volume)
    (hIntDu : IntegrableOn (fun x ↦ inv2 (symGrad du x)) Ω volume) (t : ℝ) :
    IntegrableOn (fun x ↦ inv2 (symGrad (u + t • du) x)) Ω volume := by
  have hContU := continuousOn_entry_symGrad huCont
  have hContDu := continuousOn_entry_symGrad hduCont
  have hContT : ∀ i j, ContinuousOn (fun x ↦ symGrad (u + t • du) x i j) Ω := fun i j ↦ by
    have hEq : EqOn (fun x ↦ symGrad (u + t • du) x i j)
        (fun x ↦ symGrad u x i j + t * symGrad du x i j) Ω := fun x hx ↦ by
      dsimp only
      rw [symGrad_add (huDiff x hx) ((hduDiff x hx).const_smul t), symGrad_smul t (hduDiff x hx),
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((hContU i j).add (continuousOn_const.mul (hContDu i j))).congr hEq
  have hMeas : AEStronglyMeasurable (fun x ↦ inv2 (symGrad (u + t • du) x))
      (volume.restrict Ω) := by
    have hEq : (fun x ↦ inv2 (symGrad (u + t • du) x)) = fun x ↦
        ∑ i : Fin dim, ∑ j : Fin dim,
          symGrad (u + t • du) x i j * symGrad (u + t • du) x j i := by
      ext x; simp only [inv2_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hEq]
    exact (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (hContT i j).mul (hContT j i)).aestronglyMeasurable (μ := volume) Ω.isOpen.measurableSet
  refine ((hIntU.const_mul 2).add (hIntDu.const_mul (2 * t ^ 2))).mono' hMeas ?_
  refine ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (inv2_nonneg_of_isSymm (isSymm_symGrad _ x)),
    inv2_eq_frobenius_norm_sq (isSymm_symGrad _ x),
    symGrad_add (huDiff x hx) ((hduDiff x hx).const_smul t), symGrad_smul t (hduDiff x hx)]
  have hnorm : ‖symGrad u x + t • symGrad du x‖ ^ 2 ≤
      2 * ‖symGrad u x‖ ^ 2 + 2 * t ^ 2 * ‖symGrad du x‖ ^ 2 := by
    have htri : ‖symGrad u x + t • symGrad du x‖ ≤ ‖symGrad u x‖ + |t| * ‖symGrad du x‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
    have hsq : (‖symGrad u x‖ + |t| * ‖symGrad du x‖) ^ 2 ≤
        2 * ‖symGrad u x‖ ^ 2 + 2 * t ^ 2 * ‖symGrad du x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖symGrad u x‖ - |t| * ‖symGrad du x‖), sq_abs t]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  rwa [← inv2_eq_frobenius_norm_sq (isSymm_symGrad u x),
    ← inv2_eq_frobenius_norm_sq (isSymm_symGrad du x)] at hnorm

end FrobeniusHelpers

/-- **Directional displacement Euler–Lagrange derivative (Formulation 2.3)**: for `C¹` displacement
`u` and variation `du` with `L²`-integrable symmetric strain (`inv2 (symGrad ·)` integrable on `Ω`),
essentially bounded phase field `|d| ≤ D_max` a.e., and integrable boundary traction work,
`d/dt|_{t=0} ℰ(u + t δu, d; M) = ℰ_u(u, d; δu)`. -/
theorem hasDerivAt_coupledEnergy_disp {dim : ℕ} (lam mu chi xi kappa alpha l Gc Dmax : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    {μN : Measure (EuclideanSpace ℝ (Fin dim))}
    {tau u du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    (d : TauCeti.W1p volume Ω 2)
    (huDiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ u x)
    (hduDiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ du x)
    (huCont : ContinuousOn (fderiv ℝ u) Ω)
    (hduCont : ContinuousOn (fderiv ℝ du) Ω)
    (hIntU : IntegrableOn (fun x ↦ inv2 (symGrad u x)) Ω volume)
    (hIntDu : IntegrableOn (fun x ↦ inv2 (symGrad du x)) Ω volume)
    (hdBdd : ∀ᵐ x ∂(volume.restrict Ω), |TauCeti.W1p.value d x| ≤ Dmax)
    (hN1 : Integrable (fun x ↦ ⟪tau x, u x⟫_ℝ) μN)
    (hN2 : Integrable (fun x ↦ ⟪tau x, du x⟫_ℝ) μN) :
    HasDerivAt
      (fun t : ℝ ↦ coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau (u + t • du) d)
      (eulerLagrangeMech lam mu chi xi kappa M Ω μN tau u du d) 0 := by
  open scoped Matrix.Norms.Frobenius in
  let eps0 : EuclideanSpace ℝ (Fin dim) → selfAdjoint (Matrix (Fin dim) (Fin dim) ℝ) :=
    fun x ↦ ⟨symGrad u x, isHermitian_iff_isSelfAdjoint.mpr (isHermitian_symGrad u x)⟩
  let del0 : EuclideanSpace ℝ (Fin dim) → selfAdjoint (Matrix (Fin dim) (Fin dim) ℝ) :=
    fun x ↦ ⟨symGrad du x, isHermitian_iff_isSelfAdjoint.mpr (isHermitian_symGrad du x)⟩
  let F : ℝ → EuclideanSpace ℝ (Fin dim) → ℝ := fun t x ↦
    wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
      (isHermitian_iff_isSelfAdjoint.mpr (eps0 x + t • del0 x).2) M
  let F' : ℝ → EuclideanSpace ℝ (Fin dim) → ℝ := fun t x ↦
    (sigmaTotal lam mu chi xi kappa (TauCeti.W1p.value d x)
      (isHermitian_iff_isSelfAdjoint.mpr (eps0 x + t • del0 x).2) M *
      (del0 x : Matrix (Fin dim) (Fin dim) ℝ)).trace
  have hContU := continuousOn_entry_symGrad huCont
  have hContDu := continuousOn_entry_symGrad hduCont
  have hContT : ∀ t : ℝ, ∀ i j, ContinuousOn
      (fun x ↦ ((eps0 x + t • del0 x : selfAdjoint (Matrix (Fin dim) (Fin dim) ℝ)) :
        Matrix (Fin dim) (Fin dim) ℝ) i j) Ω := fun t i j ↦ by
    simp only [AddSubgroup.coe_add, selfAdjoint.val_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, eps0, del0]
    exact (hContU i j).add (continuousOn_const.mul (hContDu i j))
  have hMeasF : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.restrict Ω) := fun t ↦
    continuousOn_wBulk_of_symGrad lam mu chi xi kappa M (hContT t)
      (fun x ↦ isHermitian_iff_isSelfAdjoint.mpr (eps0 x + t • del0 x).2)
      Ω.isOpen (Lp.aestronglyMeasurable _)
  have hMeasF'0 : AEStronglyMeasurable (F' 0) (volume.restrict Ω) :=
    aestronglyMeasurable_trace_sigmaTotal_mul lam mu chi xi kappa M (hContT 0) hContDu
      (fun x ↦ isHermitian_iff_isSelfAdjoint.mpr (eps0 x + (0 : ℝ) • del0 x).2)
      Ω.isOpen (Lp.aestronglyMeasurable _)
  obtain ⟨Cw, hCw, hWle⟩ := abs_wBulk_le lam mu chi xi kappa Dmax M (dim := dim)
  have hIntF0 : Integrable (F 0) (volume.restrict Ω) := by
    refine (hIntU.const_mul Cw).mono' (hMeasF 0) ?_
    filter_upwards [hdBdd] with x hx
    rw [Real.norm_eq_abs]
    have h0 : ((eps0 x + (0 : ℝ) • del0 x : selfAdjoint (Matrix (Fin dim) (Fin dim) ℝ)) :
        Matrix (Fin dim) (Fin dim) ℝ) = symGrad u x := by simp [eps0]
    have hF0 : F 0 x = wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
        (isHermitian_symGrad u x) M :=
      wBulk_congr_matrix lam mu chi xi kappa (TauCeti.W1p.value d x) _ _ h0
    have hle := hWle (TauCeti.W1p.value d x) hx (symGrad u x) (isHermitian_symGrad u x)
    rw [← inv2_eq_frobenius_norm_sq (isSymm_symGrad u x)] at hle
    rwa [hF0]
  obtain ⟨Cd, hCd, hDle⟩ := abs_trace_sigmaTotal_mul_le lam mu chi xi kappa Dmax M (dim := dim)
  let bound : EuclideanSpace ℝ (Fin dim) → ℝ :=
    fun x ↦ Cd * (inv2 (symGrad u x) + 2 * inv2 (symGrad du x))
  have hBound : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x := by
    filter_upwards [hdBdd] with x hx t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [Real.norm_eq_abs]
    let mtx : Matrix (Fin dim) (Fin dim) ℝ :=
      ((eps0 x + t • del0 x : selfAdjoint (Matrix (Fin dim) (Fin dim) ℝ)) :
        Matrix (Fin dim) (Fin dim) ℝ)
    have h1 := hDle (TauCeti.W1p.value d x) hx mtx (del0 x : Matrix (Fin dim) (Fin dim) ℝ)
      (isHermitian_iff_isSelfAdjoint.mpr (eps0 x + t • del0 x).2)
    have hnorm : ‖mtx‖ ≤ ‖symGrad u x‖ + ‖symGrad du x‖ := by
      change ‖((eps0 x + t • del0 x : selfAdjoint (Matrix (Fin dim) (Fin dim) ℝ)) :
          Matrix (Fin dim) (Fin dim) ℝ)‖ ≤ ‖symGrad u x‖ + ‖symGrad du x‖
      simp only [AddSubgroup.coe_add, selfAdjoint.val_smul, eps0, del0]
      calc ‖symGrad u x + t • symGrad du x‖ ≤ ‖symGrad u x‖ + |t| * ‖symGrad du x‖ := by
            rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
        _ ≤ ‖symGrad u x‖ + 1 * ‖symGrad du x‖ := by have := ht.le; gcongr
        _ = ‖symGrad u x‖ + ‖symGrad du x‖ := by rw [one_mul]
    have hsq : (‖symGrad u x‖ + ‖symGrad du x‖) * ‖symGrad du x‖ ≤
        inv2 (symGrad u x) + 2 * inv2 (symGrad du x) := by
      rw [inv2_eq_frobenius_norm_sq (isSymm_symGrad u x),
        inv2_eq_frobenius_norm_sq (isSymm_symGrad du x)]
      nlinarith [sq_nonneg (‖symGrad u x‖ - ‖symGrad du x‖), sq_nonneg ‖symGrad du x‖]
    have hdel : (del0 x : Matrix (Fin dim) (Fin dim) ℝ) = symGrad du x := rfl
    calc |F' t x| ≤ Cd * ‖mtx‖ * ‖symGrad du x‖ := by simpa only [F', mtx, hdel] using h1
      _ ≤ Cd * ((‖symGrad u x‖ + ‖symGrad du x‖) * ‖symGrad du x‖) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm
            (norm_nonneg _)) hCd
      _ ≤ Cd * (inv2 (symGrad u x) + 2 * inv2 (symGrad du x)) := by gcongr
  have hDiff : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ F s x) (F' t x) t := by
    refine ae_of_all _ fun x t _ ↦ ?_
    have hd0 := hasDerivAt_wBulk_strain lam mu chi xi kappa (TauCeti.W1p.value d x)
      (eps0 x + t • del0 x) (del0 x) M
    have hshift : (fun s : ℝ ↦ wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
        (isHermitian_iff_isSelfAdjoint.mpr ((eps0 x + t • del0 x) + s • del0 x).2) M) =
        fun s : ℝ ↦ F (t + s) x := by
      ext s
      refine wBulk_congr_matrix lam mu chi xi kappa (TauCeti.W1p.value d x) _ _ ?_
      simp only [AddSubgroup.coe_add, selfAdjoint.val_smul, add_smul]
      abel
    rw [hshift] at hd0
    have hcomp := hd0.comp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    have hfun : (fun s : ℝ ↦ F (t + s) x) ∘ (fun y : ℝ ↦ id y - t) = fun s : ℝ ↦ F s x := by
      ext s; simp [add_sub_cancel]
    have hder : F' t x * 1 = F' t x := mul_one _
    rw [hfun, hder] at hcomp
    exact hcomp
  have hBulkDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) (Eventually.of_forall hMeasF)
    hIntF0 hMeasF'0 hBound ((hIntU.add (hIntDu.const_mul 2)).const_mul Cd) hDiff).2
  have hBulkEq : (fun t : ℝ ↦ ∫ x in Ω, wBulk lam mu chi xi kappa (TauCeti.W1p.value d x)
        (isHermitian_symGrad (u + t • du) x) M ∂volume) =
      fun t : ℝ ↦ ∫ x in Ω, F t x ∂volume := by
    ext t
    refine setIntegral_congr_ae Ω.isOpen.measurableSet (ae_of_all _ fun x hx ↦ ?_)
    refine wBulk_congr_matrix lam mu chi xi kappa (TauCeti.W1p.value d x) _ _ ?_
    rw [symGrad_add (huDiff x hx) ((hduDiff x hx).const_smul t), symGrad_smul t (hduDiff x hx)]
    rfl
  have hExtEq : (fun t : ℝ ↦ ∫ x, ⟪tau x, (u + t • du) x⟫_ℝ ∂μN) =
      fun t : ℝ ↦ (∫ x, ⟪tau x, u x⟫_ℝ ∂μN) + t * ∫ x, ⟪tau x, du x⟫_ℝ ∂μN := by
    ext t
    have hpw : (fun x ↦ ⟪tau x, (u + t • du) x⟫_ℝ) =
        fun x ↦ ⟪tau x, u x⟫_ℝ + t * ⟪tau x, du x⟫_ℝ := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right]
    rw [hpw, integral_add hN1 (hN2.const_mul t), integral_const_mul]
  have hExtDeriv : HasDerivAt (fun t : ℝ ↦ ∫ x, ⟪tau x, (u + t • du) x⟫_ℝ ∂μN)
      (∫ x, ⟪tau x, du x⟫_ℝ ∂μN) 0 := by
    rw [hExtEq]
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const
      (∫ x, ⟪tau x, du x⟫_ℝ ∂μN)).const_add (∫ x, ⟪tau x, u x⟫_ℝ ∂μN)
  have hFracConst : HasDerivAt
      (fun _ : ℝ ↦ Gc * ∫ x in Ω,
        gammaTotal alpha l (TauCeti.W1p.value d x) (TauCeti.W1p.gradient d x).ofLp M ∂volume)
      0 0 := hasDerivAt_const (0 : ℝ) _
  have hFun : (fun t : ℝ ↦ coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau (u + t • du) d) =
      fun t : ℝ ↦ (∫ x in Ω, F t x ∂volume + Gc * ∫ x in Ω,
        gammaTotal alpha l (TauCeti.W1p.value d x) (TauCeti.W1p.gradient d x).ofLp M ∂volume) -
        ∫ x, ⟪tau x, (u + t • du) x⟫_ℝ ∂μN := by
    ext t; rw [coupledEnergy_def, congrFun hBulkEq t]
  have hComb := (hBulkDeriv.add hFracConst).sub hExtDeriv
  let cIso : ℝ := |lam| * ‖(1 : Matrix (Fin dim) (Fin dim) ℝ)‖ ^ 2 + 2 * |mu|
  let cAniso : ℝ := |chi| * ‖M‖ ^ 2 + 4 * |xi| * ‖M‖
  have hPos := integrableOn_degraded_trace_symGrad kappa Dmax cIso (by positivity) d hIntU hIntDu
    hdBdd (continuousOn_sigmaIsoPos_entry lam mu hContU (fun x ↦ isHermitian_symGrad u x))
    hContDu (fun x ↦ frobenius_norm_sigmaIsoPos_le lam mu (isHermitian_symGrad u x))
  have hNeg : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace) Ω volume := by
    have hcTr := continuousOn_trace_matrix_mul
      (continuousOn_sigmaIsoNeg_entry lam mu hContU (fun x ↦ isHermitian_symGrad u x)) hContDu
    refine ((hIntU.add hIntDu).const_mul cIso).mono'
      (hcTr.aestronglyMeasurable (μ := volume) Ω.isOpen.measurableSet) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := (abs_trace_mul_le_frobenius (sigmaIsoNeg lam mu (isHermitian_symGrad u x))
        (symGrad du x)).trans
      (mul_le_mul_of_nonneg_right (frobenius_norm_sigmaIsoNeg_le lam mu (isHermitian_symGrad u x))
        (norm_nonneg (symGrad du x)))
    have h2 := norm_symGrad_mul_le_inv2 u du x
    calc |(sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace|
        ≤ cIso * (‖symGrad u x‖ * ‖symGrad du x‖) := by linarith
      _ ≤ cIso * (inv2 (symGrad u x) + inv2 (symGrad du x)) := by gcongr
  have hAniso := integrableOn_degraded_trace_symGrad kappa Dmax cAniso (by positivity) d hIntU
    hIntDu hdBdd (continuousOn_sigmaAniso_entry chi xi M hContU) hContDu
    (fun x ↦ frobenius_norm_sigmaAniso_le chi xi (symGrad u x) M)
  have hDerivVal : (∫ x in Ω, F' 0 x ∂volume + 0) - ∫ x, ⟪tau x, du x⟫_ℝ ∂μN =
      eulerLagrangeMech lam mu chi xi kappa M Ω μN tau u du d := by
    rw [add_zero, eulerLagrangeMech_eq_sigmaTotal lam mu chi xi kappa M Ω μN tau u du d
      hPos hNeg hAniso]
    congr 1
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    exact trace_sigmaTotal_congr_matrix lam mu chi xi kappa (TauCeti.W1p.value d x) _ _
      (by simp [eps0])
  rw [hFun]
  exact hComb.congr_deriv hDerivVal

private lemma dotProduct_mulVec_symm {dim : ℕ} {M : Matrix (Fin dim) (Fin dim) ℝ}
    (hM : M.IsSymm) (v w : EuclideanSpace ℝ (Fin dim)) :
    ⟪v, M.toEuclideanLin w⟫_ℝ = ⟪w, M.toEuclideanLin v⟫_ℝ := by
  have h1 : ⟪v, M.toEuclideanLin w⟫_ℝ = v.ofLp ⬝ᵥ M.mulVec w.ofLp := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      dotProduct_comm v.ofLp]
  have h2 : ⟪w, M.toEuclideanLin v⟫_ℝ = w.ofLp ⬝ᵥ M.mulVec v.ofLp := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      dotProduct_comm w.ofLp]
  rw [h1, h2, dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma hasDerivAt_gammaTotal_integral {dim : ℕ} (alpha l : ℝ) (hl : l ≠ 0)
    {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤)
    (d vd : TauCeti.W1p volume Ω 2) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x in Ω, gammaTotal alpha l (TauCeti.W1p.value (d + t • vd) x)
        (TauCeti.W1p.gradient (d + t • vd) x).ofLp M ∂volume)
      (∫ x in Ω, ((1 / l) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x +
        l * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
        alpha * l * ⟪TauCeti.W1p.gradient d x,
          M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ) ∂volume) 0 := by
  have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) := ⟨hΩ⟩
  let A : EuclideanSpace ℝ (Fin dim) → ℝ := fun x ↦
    gammaTotal alpha l (TauCeti.W1p.value d x) (TauCeti.W1p.gradient d x).ofLp M
  let B : EuclideanSpace ℝ (Fin dim) → ℝ := fun x ↦
    (1 / l) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x +
      l * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
      alpha * l * ⟪TauCeti.W1p.gradient d x, M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ
  let Cq : EuclideanSpace ℝ (Fin dim) → ℝ := fun x ↦
    (1 / (2 * l)) * (TauCeti.W1p.value vd x) ^ 2 +
      (l / 2) * ⟪TauCeti.W1p.gradient vd x, TauCeti.W1p.gradient vd x⟫_ℝ +
      alpha * (l / 2) * ⟪TauCeti.W1p.gradient vd x, M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ
  have h1Mem : MemLp (fun _ : EuclideanSpace ℝ (Fin dim) ↦ (1 : ℝ)) 2 (volume.restrict Ω) :=
    memLp_const 1
  have h1dMem : MemLp (fun x ↦ 1 - TauCeti.W1p.value d x) 2 (volume.restrict Ω) :=
    h1Mem.sub (Lp.memLp (TauCeti.W1p.value d))
  let hL : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
    M.toEuclideanLin.toContinuousLinearMap
  have hLMd : MemLp (fun x ↦ hL (TauCeti.W1p.gradient d x)) 2 (volume.restrict Ω) :=
    hL.comp_memLp (TauCeti.W1p.gradient d)
  have hLMvd : MemLp (fun x ↦ hL (TauCeti.W1p.gradient vd x)) 2 (volume.restrict Ω) :=
    hL.comp_memLp (TauCeti.W1p.gradient vd)
  have hIntA : Integrable A (volume.restrict Ω) := by
    have h1 := (h1dMem.integrable_mul h1dMem).const_mul (1 / (2 * l))
    have h2 := ((Lp.memLp (TauCeti.W1p.gradient d)).integrable_inner
      (Lp.memLp (TauCeti.W1p.gradient d))).const_mul (l / 2)
    have h3 := ((Lp.memLp (TauCeti.W1p.gradient d)).integrable_inner hLMd).const_mul
      (alpha * (l / 2))
    refine ((h1.add h2).add h3).congr (ae_of_all _ fun x ↦ ?_)
    change (1 / (2 * l)) * ((1 - TauCeti.W1p.value d x) * (1 - TauCeti.W1p.value d x)) +
        (l / 2) * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient d x⟫_ℝ +
        alpha * (l / 2) *
          ⟪TauCeti.W1p.gradient d x, M.toEuclideanLin (TauCeti.W1p.gradient d x)⟫_ℝ = A x
    simp only [A, gammaTotal_def, gammaIso_def, gammaAniso_def,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      dotProduct_comm, sq]
  have hIntB : Integrable B (volume.restrict Ω) := by
    have hd1v := (((Lp.memLp (TauCeti.W1p.value d)).sub h1Mem).integrable_mul
      (Lp.memLp (TauCeti.W1p.value vd))).const_mul (1 / l)
    have hg1 := ((Lp.memLp (TauCeti.W1p.gradient d)).integrable_inner
      (Lp.memLp (TauCeti.W1p.gradient vd))).const_mul l
    have hg2 := ((Lp.memLp (TauCeti.W1p.gradient d)).integrable_inner hLMvd).const_mul (alpha * l)
    exact ((hd1v.add hg1).add hg2).congr (ae_of_all _ fun _ ↦ by dsimp [B, hL]; ring)
  have hIntC : Integrable Cq (volume.restrict Ω) := by
    have hv2 := ((Lp.memLp (TauCeti.W1p.value vd)).integrable_mul
      (Lp.memLp (TauCeti.W1p.value vd))).const_mul (1 / (2 * l))
    have hg1 := ((Lp.memLp (TauCeti.W1p.gradient vd)).integrable_inner
      (Lp.memLp (TauCeti.W1p.gradient vd))).const_mul (l / 2)
    have hg2 := ((Lp.memLp (TauCeti.W1p.gradient vd)).integrable_inner hLMvd).const_mul
      (alpha * (l / 2))
    exact ((hv2.add hg1).add hg2).congr (ae_of_all _ fun _ ↦ by dsimp [Cq, hL]; ring)
  have hFracEq : (fun t : ℝ ↦ ∫ x in Ω, gammaTotal alpha l (TauCeti.W1p.value (d + t • vd) x)
        (TauCeti.W1p.gradient (d + t • vd) x).ofLp M ∂volume) =
      fun t : ℝ ↦ (∫ x in Ω, A x ∂volume) + t * (∫ x in Ω, B x ∂volume) +
        t ^ 2 * ∫ x in Ω, Cq x ∂volume := by
    ext t
    have hpw : (fun x ↦ gammaTotal alpha l (TauCeti.W1p.value (d + t • vd) x)
        (TauCeti.W1p.gradient (d + t • vd) x).ofLp M) =ᵐ[volume.restrict Ω]
        fun x ↦ A x + t * B x + t ^ 2 * Cq x := by
      have hgadd : ⇑(TauCeti.W1p.gradient (d + t • vd)) =ᵐ[volume.restrict Ω]
          ⇑(TauCeti.W1p.gradient d) + t • ⇑(TauCeti.W1p.gradient vd) := by
        have h1 : TauCeti.W1p.gradient (d + t • vd) =
            TauCeti.W1p.gradient d + t • TauCeti.W1p.gradient vd := by
          rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, TauCeti.W1p.gradientL_apply,
            TauCeti.W1p.gradientL_apply]
        filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient d) (t • TauCeti.W1p.gradient vd),
          Lp.coeFn_smul t (TauCeti.W1p.gradient vd)] with x ha hs
        rw [h1, ha, Pi.add_apply, Pi.add_apply, hs, Pi.smul_apply]
      filter_upwards [TauCeti.W1p.value_add_ae d (t • vd), TauCeti.W1p.value_smul_ae t vd,
        hgadd] with x hv1 hv2 hg
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv1 hv2 hg
      have hg_ofLp : (TauCeti.W1p.gradient (d + t • vd) x).ofLp =
          (TauCeti.W1p.gradient d x).ofLp + t • (TauCeti.W1p.gradient vd x).ofLp := by
        rw [hg]; rfl
      rw [hv1, hv2, hg_ofLp]
      simp only [A, B, Cq, gammaTotal_def, gammaIso_def, gammaAniso_def,
        dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        mulVec_add, mulVec_smul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.toLpLin_apply]
      have hdM := dotProduct_mulVec_symm hM (TauCeti.W1p.gradient d x)
        (TauCeti.W1p.gradient vd x)
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply] at hdM
      have hcM : (TauCeti.W1p.gradient vd x).ofLp ⬝ᵥ M.mulVec (TauCeti.W1p.gradient d x).ofLp =
          (TauCeti.W1p.gradient d x).ofLp ⬝ᵥ M.mulVec (TauCeti.W1p.gradient vd x).ofLp := by
        simpa only [dotProduct_comm] using hdM.symm
      rw [hcM, dotProduct_comm (TauCeti.W1p.gradient vd x).ofLp (TauCeti.W1p.gradient d x).ofLp]
      have hl' : (1 / (2 * l)) * 2 = 1 / l := by field_simp [hl]
      have hstep : (1 / (2 * l)) * (1 - (TauCeti.W1p.value d x + t * TauCeti.W1p.value vd x)) ^ 2 =
          (1 / (2 * l)) * (1 - TauCeti.W1p.value d x) ^ 2 +
          t * ((1 / l) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x) +
          t ^ 2 * ((1 / (2 * l)) * (TauCeti.W1p.value vd x) ^ 2) := by
        rw [← hl']; ring
      rw [hstep,
        dotProduct_comm (TauCeti.W1p.gradient d x).ofLp (M.mulVec (TauCeti.W1p.gradient vd x).ofLp),
        dotProduct_comm (TauCeti.W1p.gradient vd x).ofLp
          (M.mulVec (TauCeti.W1p.gradient vd x).ofLp),
        dotProduct_comm (TauCeti.W1p.gradient d x).ofLp (M.mulVec (TauCeti.W1p.gradient d x).ofLp)]
      ring
    have hAB : (∫ x in Ω, A x + t * B x ∂volume) =
        (∫ x in Ω, A x ∂volume) + t * ∫ x in Ω, B x ∂volume := by
      rw [← integral_const_mul t]; exact integral_add hIntA (hIntB.const_mul t)
    have hABC : (∫ x in Ω, A x + t * B x + t ^ 2 * Cq x ∂volume) =
        (∫ x in Ω, A x + t * B x ∂volume) + t ^ 2 * ∫ x in Ω, Cq x ∂volume := by
      rw [← integral_const_mul (t ^ 2)]
      exact integral_add (hIntA.add (hIntB.const_mul t)) (hIntC.const_mul (t ^ 2))
    rw [integral_congr_ae hpw, hABC, hAB]
  rw [hFracEq]
  have hdPoly : HasDerivAt (fun t : ℝ ↦ (∫ x in Ω, A x ∂volume) +
      t * (∫ x in Ω, B x ∂volume) + t ^ 2 * ∫ x in Ω, Cq x ∂volume)
      ((0 + 1 * ∫ x in Ω, B x ∂volume) + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) *
        ∫ x in Ω, Cq x ∂volume) 0 :=
    ((hasDerivAt_const 0 _).add ((hasDerivAt_id 0).mul_const _)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
  have hdVal : (0 + 1 * ∫ x in Ω, B x ∂volume) +
      ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * ∫ x in Ω, Cq x ∂volume =
      ∫ x in Ω, B x ∂volume := by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul, add_zero, zero_add,
      one_mul]
  rwa [hdVal] at hdPoly

/-- **Directional phase-field Euler–Lagrange derivative (Formulation 2.3)**: on finite-measure `Ω`
with `l ≠ 0`, symmetric structural tensor `M`, essentially bounded `d, vd ∈ H¹(Ω) ∩ L^∞(Ω)`, and
integrable elastic driving and compressive strain-energy densities on `Ω`,
`d/dt|_{t=0} ℰ(u, d + t vd; M) = ℰ_d(u, d; vd)`. -/
theorem hasDerivAt_coupledEnergy_phase {dim : ℕ} (lam mu chi xi kappa alpha l Gc Md Mvd : ℝ)
    {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) (hl : l ≠ 0)
    (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d vd : TauCeti.W1p volume Ω 2)
    (hPsiInt : IntegrableOn (fun x ↦
      psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) Ω volume)
    (hPsiNegInt : IntegrableOn (fun x ↦ psiIsoNeg lam mu (isHermitian_symGrad u x)) Ω volume)
    (hdBdd : ∀ᵐ x ∂(volume.restrict Ω), |TauCeti.W1p.value d x| ≤ Md)
    (hvdBdd : ∀ᵐ x ∂(volume.restrict Ω), |TauCeti.W1p.value vd x| ≤ Mvd) :
    HasDerivAt
      (fun t : ℝ ↦ coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau u (d + t • vd))
      (eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d vd) 0 := by
  let ψ : EuclideanSpace ℝ (Fin dim) → ℝ :=
    fun x ↦ psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M
  let F : ℝ → EuclideanSpace ℝ (Fin dim) → ℝ := fun t x ↦
    wBulk lam mu chi xi kappa (TauCeti.W1p.value d x + t * TauCeti.W1p.value vd x)
      (isHermitian_symGrad u x) M
  let F' : ℝ → EuclideanSpace ℝ (Fin dim) → ℝ := fun t x ↦
    2 * (1 - kappa) * macaulayPos (TauCeti.W1p.value d x + t * TauCeti.W1p.value vd x) *
      ψ x * TauCeti.W1p.value vd x
  have hMeasF : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.restrict Ω) := fun t ↦ by
    have hVal : AEStronglyMeasurable
        (fun x ↦ TauCeti.W1p.value d x + t * TauCeti.W1p.value vd x) (volume.restrict Ω) :=
      (Lp.aestronglyMeasurable (TauCeti.W1p.value d)).add
        ((Lp.aestronglyMeasurable (TauCeti.W1p.value vd)).const_mul t)
    have hdeg := (continuous_degradation kappa).comp_aestronglyMeasurable hVal
    have hEq : F t = fun x ↦
        degradation kappa (TauCeti.W1p.value d x + t * TauCeti.W1p.value vd x) * ψ x +
          psiIsoNeg lam mu (isHermitian_symGrad u x) := by
      ext x; exact wBulk_def ..
    rw [hEq]
    exact (hdeg.mul hPsiInt.aestronglyMeasurable).add hPsiNegInt.aestronglyMeasurable
  have hMeasF'0 : AEStronglyMeasurable (F' 0) (volume.restrict Ω) := by
    have hmc : Continuous macaulayPos := by
      rw [show macaulayPos = fun s : ℝ ↦ max s 0 from funext macaulayPos_eq_max]; fun_prop
    have hm := hmc.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (TauCeti.W1p.value d)).add
        ((Lp.aestronglyMeasurable (TauCeti.W1p.value vd)).const_mul 0))
    exact (((hm.const_mul (2 * (1 - kappa))).mul hPsiInt.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (TauCeti.W1p.value vd)))
  have hIntF0 : Integrable (F 0) (volume.restrict Ω) := by
    let cg : ℝ := |1 - kappa| * max Md 0 ^ 2 + |kappa|
    refine ((hPsiInt.norm.const_mul cg).add hPsiNegInt.norm).mono' (hMeasF 0) ?_
    filter_upwards [hdBdd] with x hx
    rw [Real.norm_eq_abs]
    have hdeg : |degradation kappa (TauCeti.W1p.value d x + 0 * TauCeti.W1p.value vd x)| ≤ cg :=
      abs_degradation_le (by simpa only [zero_mul, add_zero] using hx)
    have hw : F 0 x = degradation kappa (TauCeti.W1p.value d x + 0 * TauCeti.W1p.value vd x) *
        ψ x + psiIsoNeg lam mu (isHermitian_symGrad u x) := wBulk_def ..
    rw [hw]
    calc |degradation kappa _ * ψ x + psiIsoNeg lam mu (isHermitian_symGrad u x)|
        ≤ |degradation kappa _| * |ψ x| + |psiIsoNeg lam mu (isHermitian_symGrad u x)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ cg * ‖ψ x‖ + ‖psiIsoNeg lam mu (isHermitian_symGrad u x)‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]; gcongr
  let Cbd : ℝ := 2 * |1 - kappa| * max (Md + max Mvd 0) 0 * max Mvd 0
  have hBound : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖F' t x‖ ≤ Cbd * ‖ψ x‖ := by
    filter_upwards [hdBdd, hvdBdd] with x hx hxv t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have hvle : |TauCeti.W1p.value vd x| ≤ max Mvd 0 := hxv.trans (le_max_left Mvd 0)
    have hsum_le : |TauCeti.W1p.value d x + t * TauCeti.W1p.value vd x| ≤ Md + max Mvd 0 :=
      (abs_add_le _ _).trans (by
        rw [abs_mul]; nlinarith [ht.le, abs_nonneg (TauCeti.W1p.value vd x)])
    have hmpos_le : |macaulayPos (TauCeti.W1p.value d x + t * TauCeti.W1p.value vd x)| ≤
        max (Md + max Mvd 0) 0 :=
      (abs_macaulayPos_le _).trans (hsum_le.trans (le_max_left _ _))
    have hcoeff :
        |2 * (1 - kappa) * macaulayPos (TauCeti.W1p.value d x + t * TauCeti.W1p.value vd x) *
            TauCeti.W1p.value vd x| ≤ Cbd := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h0 : 0 ≤ 2 * |1 - kappa| := by positivity
      calc 2 * |1 - kappa| * |macaulayPos _| * |TauCeti.W1p.value vd x|
          ≤ 2 * |1 - kappa| * max (Md + max Mvd 0) 0 * max Mvd 0 := by gcongr
        _ = Cbd := rfl
    have hF'eq : ‖F' t x‖ =
        |2 * (1 - kappa) * macaulayPos (TauCeti.W1p.value d x + t * TauCeti.W1p.value vd x) *
          TauCeti.W1p.value vd x| * ‖ψ x‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]; congr 1; dsimp only [F']; ring
    rw [hF'eq]
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  have hDiff : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ F s x) (F' t x) t := by
    refine ae_of_all _ fun x t _ ↦ ?_
    have houter := hasDerivAt_wBulk_d lam mu chi xi kappa
      (TauCeti.W1p.value d x + t * TauCeti.W1p.value vd x) (isHermitian_symGrad u x) M
    have hinner : HasDerivAt (fun s : ℝ ↦ TauCeti.W1p.value d x + s * TauCeti.W1p.value vd x)
        (TauCeti.W1p.value vd x) t := by
      simpa only [one_mul] using
        ((hasDerivAt_id' t).mul_const (TauCeti.W1p.value vd x)).const_add (TauCeti.W1p.value d x)
    exact houter.comp t hinner
  have hBulkDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) (Eventually.of_forall hMeasF)
    hIntF0 hMeasF'0 hBound (hPsiInt.norm.const_mul Cbd) hDiff).2
  have hBulkEq : (fun t : ℝ ↦ ∫ x in Ω, wBulk lam mu chi xi kappa
        (TauCeti.W1p.value (d + t • vd) x) (isHermitian_symGrad u x) M ∂volume) =
      fun t : ℝ ↦ ∫ x in Ω, F t x ∂volume := by
    ext t
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_add_ae d (t • vd), TauCeti.W1p.value_smul_ae t vd] with
      x h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
  have hFracDeriv := (hasDerivAt_gammaTotal_integral alpha l hl hM hΩ d vd).const_mul Gc
  have hExtConst : HasDerivAt (fun _ : ℝ ↦ ∫ x, ⟪tau x, u x⟫_ℝ ∂μN) 0 0 :=
    hasDerivAt_const (0 : ℝ) _
  have hFun : (fun t : ℝ ↦ coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau u (d + t • vd)) =
      fun t : ℝ ↦ ((∫ x in Ω, F t x ∂volume) + Gc * ∫ x in Ω, gammaTotal alpha l
        (TauCeti.W1p.value (d + t • vd) x) (TauCeti.W1p.gradient (d + t • vd) x).ofLp M ∂volume) -
        ∫ x, ⟪tau x, u x⟫_ℝ ∂μN := by
    ext t; rw [coupledEnergy_def, congrFun hBulkEq t]
  have hComb := (hBulkDeriv.add hFracDeriv).sub hExtConst
  have hDerivEq : (∫ x in Ω, F' 0 x ∂volume + Gc * ∫ x in Ω,
      ((1 / l) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x +
        l * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
        alpha * l * ⟪TauCeti.W1p.gradient d x,
          M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ) ∂volume) - 0 =
      eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d vd := by
    rw [sub_zero, eulerLagrangePhase_def]
    congr 1
    rw [← integral_const_mul (2 * (1 - kappa))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [F', zero_mul, add_zero, ψ]
    ring
  rw [hFun]
  exact hComb.congr_deriv hDerivEq

/-- **Mechanical Euler–Lagrange stationarity (Formulation 2.3)**: if `u` is a local minimizer of
`t ↦ coupledEnergy ... (u + t • du) d` at `0` under the differentiability and integrability
hypotheses of `hasDerivAt_coupledEnergy_disp`, then `ℰ_u(u, d; du) = 0`. -/
theorem eulerLagrangeMech_eq_zero_of_isLocalMin {dim : ℕ}
    (lam mu chi xi kappa alpha l Gc Dmax : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))} {μN : Measure (EuclideanSpace ℝ (Fin dim))}
    {tau u du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    (d : TauCeti.W1p volume Ω 2)
    (hMin : IsLocalMin
      (fun t : ℝ ↦ coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau (u + t • du) d) 0)
    (huDiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ u x)
    (hduDiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ du x)
    (huCont : ContinuousOn (fderiv ℝ u) Ω) (hduCont : ContinuousOn (fderiv ℝ du) Ω)
    (hIntU : IntegrableOn (fun x ↦ inv2 (symGrad u x)) Ω volume)
    (hIntDu : IntegrableOn (fun x ↦ inv2 (symGrad du x)) Ω volume)
    (hdBdd : ∀ᵐ x ∂(volume.restrict Ω), |TauCeti.W1p.value d x| ≤ Dmax)
    (hN1 : Integrable (fun x ↦ ⟪tau x, u x⟫_ℝ) μN)
    (hN2 : Integrable (fun x ↦ ⟪tau x, du x⟫_ℝ) μN) :
    eulerLagrangeMech lam mu chi xi kappa M Ω μN tau u du d = 0 :=
  hMin.hasDerivAt_eq_zero (hasDerivAt_coupledEnergy_disp lam mu chi xi kappa alpha l Gc Dmax M d
    huDiff hduDiff huCont hduCont hIntU hIntDu hdBdd hN1 hN2)

/-- **Mechanical Euler–Lagrange stationarity on Dirichlet displacement space (Formulation 2.3)**:
if `u` minimizes `coupledEnergy` among all admissible `C¹` displacements matching `uBar` on `Γ_D`,
then `ℰ_u(u, d; du) = 0` for every admissible variation `du` vanishing on `Γ_D`. -/
theorem eulerLagrangeMech_eq_zero_of_min_dirichlet {dim : ℕ}
    (lam mu chi xi kappa alpha l Gc Dmax : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))} (ΓD : Set (EuclideanSpace ℝ (Fin dim)))
    {μN : Measure (EuclideanSpace ℝ (Fin dim))}
    {tau uBar u du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    (d : TauCeti.W1p volume Ω 2)
    (huBC : ∀ x ∈ ΓD, u x = uBar x) (hduBC : ∀ x ∈ ΓD, du x = 0)
    (hMin : ∀ v : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim),
      (∀ x ∈ ΓD, v x = uBar x) →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ v x) →
      ContinuousOn (fderiv ℝ v) Ω →
      IntegrableOn (fun x ↦ inv2 (symGrad v x)) Ω volume →
      Integrable (fun x ↦ ⟪tau x, v x⟫_ℝ) μN →
      coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau u d ≤
        coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau v d)
    (huDiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ u x)
    (hduDiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), DifferentiableAt ℝ du x)
    (huCont : ContinuousOn (fderiv ℝ u) Ω) (hduCont : ContinuousOn (fderiv ℝ du) Ω)
    (hIntU : IntegrableOn (fun x ↦ inv2 (symGrad u x)) Ω volume)
    (hIntDu : IntegrableOn (fun x ↦ inv2 (symGrad du x)) Ω volume)
    (hdBdd : ∀ᵐ x ∂(volume.restrict Ω), |TauCeti.W1p.value d x| ≤ Dmax)
    (hN1 : Integrable (fun x ↦ ⟪tau x, u x⟫_ℝ) μN)
    (hN2 : Integrable (fun x ↦ ⟪tau x, du x⟫_ℝ) μN) :
    eulerLagrangeMech lam mu chi xi kappa M Ω μN tau u du d = 0 := by
  have hMin0 : IsLocalMin
      (fun t : ℝ ↦ coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau (u + t • du) d) 0 := by
    refine Eventually.of_forall fun t ↦ ?_
    simp only [zero_smul, add_zero]
    have hBC : ∀ x ∈ ΓD, (u + t • du) x = uBar x := fun x hx ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, huBC x hx, hduBC x hx, smul_zero, add_zero]
    have hDiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        DifferentiableAt ℝ (u + t • du) x :=
      fun x hx ↦ (huDiff x hx).add ((hduDiff x hx).const_smul t)
    have hCont : ContinuousOn (fderiv ℝ (u + t • du)) Ω := by
      refine (huCont.add ((continuousOn_const (c := t)).smul hduCont)).congr fun x hx ↦ ?_
      rw [fderiv_add (huDiff x hx) ((hduDiff x hx).const_smul t), fderiv_const_smul (hduDiff x hx)]
      rfl
    have hIntT := integrableOn_inv2_symGrad_add_smul huDiff hduDiff huCont hduCont hIntU hIntDu t
    have hIntN : Integrable (fun x ↦ ⟪tau x, (u + t • du) x⟫_ℝ) μN := by
      have hpw : (fun x ↦ ⟪tau x, (u + t • du) x⟫_ℝ) =
          fun x ↦ ⟪tau x, u x⟫_ℝ + t * ⟪tau x, du x⟫_ℝ := by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right]
      exact hpw ▸ hN1.add (hN2.const_mul t)
    exact hMin (u + t • du) hBC hDiff hCont hIntT hIntN
  exact eulerLagrangeMech_eq_zero_of_isLocalMin lam mu chi xi kappa alpha l Gc Dmax M d hMin0
    huDiff hduDiff huCont hduCont hIntU hIntDu hdBdd hN1 hN2

/-- **Constrained phase-field Euler–Lagrange variational inequality (repaired Formulation 2.3)**:
if `d ∈ W_in` is a local minimizer of `w ↦ ℰ(u, w; M)` within `W_in = admissiblePhaseFieldSet dOld`,
then `ℰ_d(u, d; vd - d) ≥ 0` for every admissible `vd ∈ W_in` satisfying `|vd| ≤ M_vd` a.e. -/
theorem eulerLagrangePhase_nonneg_of_isMin {dim : ℕ}
    (lam mu chi xi kappa alpha l Gc Md Mvd : ℝ)
    {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) (hl : l ≠ 0)
    (μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dOld d vd : TauCeti.W1p volume Ω 2)
    (hd : d ∈ admissiblePhaseFieldSet dOld) (hvd : vd ∈ admissiblePhaseFieldSet dOld)
    (hMin : IsLocalMinOn
      (fun w : TauCeti.W1p volume Ω 2 ↦
        coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau u w)
      (admissiblePhaseFieldSet dOld) d)
    (hPsiInt : IntegrableOn (fun x ↦
      psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) Ω volume)
    (hPsiNegInt : IntegrableOn (fun x ↦ psiIsoNeg lam mu (isHermitian_symGrad u x)) Ω volume)
    (hdBdd : ∀ᵐ x ∂(volume.restrict Ω), |TauCeti.W1p.value d x| ≤ Md)
    (hvdBdd : ∀ᵐ x ∂(volume.restrict Ω), |TauCeti.W1p.value vd x| ≤ Mvd) :
    0 ≤ eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d (vd - d) := by
  let g : ℝ → TauCeti.W1p volume Ω 2 := fun t ↦ d + t • (vd - d)
  let φ : ℝ → ℝ := fun t ↦ coupledEnergy lam mu chi xi kappa alpha l Gc M Ω μN tau u (g t)
  have hgMem : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ admissiblePhaseFieldSet dOld := fun t ht ↦ by
    have heq : g t = (1 - t) • d + t • vd := by dsimp [g]; module
    exact heq ▸ convex_admissiblePhaseFieldSet dOld hd hvd (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hgCont : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hg0 : g 0 = d := by simp [g]
  have hMinReal : IsLocalMinOn φ (Set.Icc (0 : ℝ) 1) 0 := by
    have htend : Tendsto g (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝[admissiblePhaseFieldSet dOld] d) := by
      rw [← hg0]
      exact tendsto_nhdsWithin_iff.mpr ⟨(hgCont.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall hgMem⟩
    exact (hg0 ▸ hMin).comp_of_tendsto (hg0 ▸ htend)
  have hdiff_bdd : ∀ᵐ x ∂(volume.restrict Ω), |TauCeti.W1p.value (vd - d) x| ≤ Mvd + Md := by
    filter_upwards [TauCeti.W1p.value_sub_ae vd d, hvdBdd, hdBdd] with x hsub h1 h2
    rw [hsub, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hDeriv := hasDerivAt_coupledEnergy_phase lam mu chi xi kappa alpha l Gc Md (Mvd + Md)
    hM hΩ hl μN tau u d (vd - d) hPsiInt hPsiNegInt hdBdd hdiff_bdd
  have hCone : (1 : ℝ) ∈ posTangentConeAt (Set.Icc (0 : ℝ) 1) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    exact (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun _ hx ↦
      ⟨hx.1.le, hx.2.le⟩).frequently
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    hMinReal.hasFDerivWithinAt_nonneg hDeriv.hasFDerivAt.hasFDerivWithinAt hCone

end EulerLagrangeForms

end Papers.arxiv_1905_07519
