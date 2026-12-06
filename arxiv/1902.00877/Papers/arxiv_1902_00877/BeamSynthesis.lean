module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vittorio Latorre, "Topology Optimization with Bilevel Knapsack: An Efficient 51 Lines MATLAB Code",
arXiv:1902.00877 (v1), https://arxiv.org/abs/1902.00877v1. Original paper copyright (c) 2019
Vittorio Latorre, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1902_00877.BeamModels
public import Papers.arxiv_1902_00877.BeamModels3D
public import Papers.arxiv_1902_00877.BilevelFormulation

/-!
# End-to-End Beam Synthesis: Bilevel Optimality, Symmetry Analysis, and 2D/3D `TOSSE` Guarantees

This module connects the continuum-to-discrete finite-element discretization, unit-weight 0–1
knapsack solver, coupled bilevel variational formulation, adjoint sensitivity derivatives, and
iterative `TOSSE` trajectory guarantees directly to the three concrete structural families in
Vittorio Latorre, *"Topology Optimization with Bilevel Knapsack: An Efficient 51 Lines MATLAB
Code"*, `arXiv:1902.00877v1`: the 2D plane-stress $Q_1$ cantilever beam (including even-`nely`
equilibrium reflection anti-symmetry, sensitivity symmetry, and step-2 odd-budget `28227` symmetry
breaking on `300 × 100`), the 2D half-MBB beam (`180 × 60` benchmark), the 3D trilinear hexahedral
cantilever `TOSSE3D` (`60 × 20 × 4` benchmark), and the virtual-work positivity and sign-convention
counterexample on the `2 × 1` 2D plane-stress $Q_1$ cantilever beam.

## Main declarations

- **Continuum bridge**:
  `Papers.arxiv_1902_00877.isUnitKnapsackFeasible_iff_integral_piecewiseDensity2D`.
- **2D cantilever beam**: `Papers.arxiv_1902_00877.cantileverStiffness2D`,
  `Papers.arxiv_1902_00877.sum_q1Strain_integral_eq_cantilever2D_potentialEnergy`,
  `Papers.arxiv_1902_00877.isPosDefOnAdmissible_cantilever2D`,
  `Papers.arxiv_1902_00877.isPosDefOnAdmissible_cantilever2D_ersatz`,
  `Papers.arxiv_1902_00877.structuralCompliance_cantilever2D_pos`,
  `Papers.arxiv_1902_00877.equilibriumDisp_cantilever2D_ne_zero`,
  `Papers.arxiv_1902_00877.reflectDofSigned2D_mulVec_equilibriumDisp_cantilever2D`,
  `Papers.arxiv_1902_00877.elemStrainEnergy_cantilever2D_reflectElemY`,
  `Papers.arxiv_1902_00877.quadSensitivity_cantilever2D_reflectElemY`,
  `Papers.arxiv_1902_00877.tosseSensitivity_cantilever2D_reflectElemY`,
  `Papers.arxiv_1902_00877.hasDerivAt_cantilever2D_equilibriumPotentialEnergy`,
  `Papers.arxiv_1902_00877.hasDerivAt_cantilever2D_structuralCompliance`,
  `Papers.arxiv_1902_00877.exists_cantilever2D_bilevelOptimal`,
  `Papers.arxiv_1902_00877.cantilever2D_tosseTrajectory_guarantees`,
  `Papers.arxiv_1902_00877.cantileverFig2_tosseTrajectory_symmetry`.
- **2D half-MBB beam**: `Papers.arxiv_1902_00877.mbbStiffness2D`,
  `Papers.arxiv_1902_00877.isPosDefOnAdmissible_mbb2D`,
  `Papers.arxiv_1902_00877.isPosDefOnAdmissible_mbb2D_ersatz`,
  `Papers.arxiv_1902_00877.structuralCompliance_mbb2D_pos`,
  `Papers.arxiv_1902_00877.equilibriumDisp_mbb2D_ne_zero`,
  `Papers.arxiv_1902_00877.hasDerivAt_mbb2D_equilibriumPotentialEnergy`,
  `Papers.arxiv_1902_00877.hasDerivAt_mbb2D_structuralCompliance`,
  `Papers.arxiv_1902_00877.exists_mbb2D_bilevelOptimal`,
  `Papers.arxiv_1902_00877.mbb2D_tosseTrajectory_guarantees`,
  `Papers.arxiv_1902_00877.mbbTable1_tosseTrajectory_benchmark`.
- **3D hexahedral cantilever (`TOSSE3D`)**: `Papers.arxiv_1902_00877.cantileverStiffness3D`,
  `Papers.arxiv_1902_00877.isPosDefOnAdmissible_cantilever3D`,
  `Papers.arxiv_1902_00877.isPosDefOnAdmissible_cantilever3D_ersatz`,
  `Papers.arxiv_1902_00877.structuralCompliance_cantilever3D_pos`,
  `Papers.arxiv_1902_00877.equilibriumDisp_cantilever3D_ne_zero`,
  `Papers.arxiv_1902_00877.hasDerivAt_cantilever3D_equilibriumPotentialEnergy`,
  `Papers.arxiv_1902_00877.exists_cantilever3D_bilevelOptimal`,
  `Papers.arxiv_1902_00877.cantilever3D_tosseTrajectory_guarantees`,
  `Papers.arxiv_1902_00877.cantileverFig3_tosse3D_benchmark`.
- **`2 × 1` 2D cantilever witness & sign counterexample**:
  `Papers.arxiv_1902_00877.forall_elemStrainEnergy_cantilever2x1_pos`,
  `Papers.arxiv_1902_00877.cantilever2x1EquilibriumDisp`,
  `Papers.arxiv_1902_00877.cantilever2x1PrintedSensitivity`,
  `Papers.arxiv_1902_00877.cantilever2x1PrintedSensitivity_lt_zero`,
  `Papers.arxiv_1902_00877.erratum1_cantilever2x1_printed_biles_counterexample`.

## Source correspondence

- `TOSSE1.tex` (`arXiv:1902.00877v1`):
  - **Sections 2–3 (Eqs. (1)–(6), lines 93–200)**:
    `isUnitKnapsackFeasible_iff_integral_piecewiseDensity2D`,
    `sum_q1Strain_integral_eq_cantilever2D_potentialEnergy`,
    `forall_elemStrainEnergy_cantilever2x1_pos`, `cantilever2x1PrintedSensitivity`,
    `erratum1_cantilever2x1_printed_biles_counterexample`.
  - **Section 4 (Figure 1(a), Table 1, lines 201–255)**:
    `mbbStiffness2D`, `isPosDefOnAdmissible_mbb2D`, `isPosDefOnAdmissible_mbb2D_ersatz`,
    `structuralCompliance_mbb2D_pos`, `hasDerivAt_mbb2D_equilibriumPotentialEnergy`,
    `exists_mbb2D_bilevelOptimal`, `mbb2D_tosseTrajectory_guarantees`,
    `mbbTable1_tosseTrajectory_benchmark`.
  - **Section 5.1 (Figure 1(b), Table 4, Figure 2, lines 372–428)**:
    `cantileverStiffness2D`, `isPosDefOnAdmissible_cantilever2D`,
    `isPosDefOnAdmissible_cantilever2D_ersatz`, `structuralCompliance_cantilever2D_pos`,
    `reflectDofSigned2D_mulVec_equilibriumDisp_cantilever2D`,
    `quadSensitivity_cantilever2D_reflectElemY`, `tosseSensitivity_cantilever2D_reflectElemY`,
    `hasDerivAt_cantilever2D_equilibriumPotentialEnergy`, `exists_cantilever2D_bilevelOptimal`,
    `cantilever2D_tosseTrajectory_guarantees`, `cantileverFig2_tosseTrajectory_symmetry`.
  - **Section 5.2 (Figure 3, lines 429–447)**:
    `cantileverStiffness3D`, `isPosDefOnAdmissible_cantilever3D`,
    `isPosDefOnAdmissible_cantilever3D_ersatz`, `structuralCompliance_cantilever3D_pos`,
    `hasDerivAt_cantilever3D_equilibriumPotentialEnergy`, `exists_cantilever3D_bilevelOptimal`,
    `cantilever3D_tosseTrajectory_guarantees`, `cantileverFig3_tosse3D_benchmark`.

## Formalization Notes

- **Section 2, Eq. (6) (lines 160–169) and Section 3 (line 196, `arXiv:1902.00877v1`)**:
  At true finite-element equilibrium of the all-solid `2 × 1` 2D plane-stress $Q_1$ cantilever beam
  (`E₀ = 1`, `ν = 3 / 10`), every element has strictly positive strain energy
  (`forall_elemStrainEnergy_cantilever2x1_pos`), so $c_e = -\rho_e \mathbf{u}_e^T \mathbf{K}_e
  \mathbf{u}_e < 0$ holds on every element (`cantilever2x1PrintedSensitivity_lt_zero`). Under budget
  $V = 1$, literal maximization of $\sum_e c_e \rho_e$ in Eq. (6) is uniquely maximized
  by $\boldsymbol\rho = \mathbf{0}$, whereas descending-sort greedy selection is strictly suboptimal
  for $\sum_e c_e \rho_e$ and globally optimizes $\sum_e (-c_e) \rho_e$
  (`erratum1_cantilever2x1_printed_biles_counterexample`).
- **Section 5.1, lines 412 and 428 (`arXiv:1902.00877v1`)**:
  For even `nely` (including `nely = 100`), the cantilever load is anti-symmetric and exact
  equilibrium sensitivities at any symmetric design are strictly symmetric
  (`quadSensitivity_cantilever2D_reflectElemY`, `tosseSensitivity_cantilever2D_reflectElemY`); at
  step $k = 2$ on `300 × 100` with $\mu = 97 / 100$, the odd knapsack budget `28227` forces the
  `TOSSE` iterate to break vertical symmetry even in exact arithmetic, while `symmetrizeDesignY`
  restores symmetry and preserves binarity (`cantileverFig2_tosseTrajectory_symmetry`).
-/

public section

namespace Papers.arxiv_1902_00877

open Matrix MeasureTheory
open scoped BigOperators

/-! ### Continuum-to-Discrete Bridge and Shared Synthesis Helpers -/

section SharedHelpers

/-- On a structured 2D unit-square mesh (`hx = hy = 1`), unit-weight 0–1 knapsack feasibility of a
design vector `ρ : Fin nelx × Fin nely → ℝ` is equivalent to binarity together with the continuum
Lebesgue integral bound `∫ x in meshDomain2D nelx nely 1 1, piecewiseDensity2D 1 1 ρ x ≤ V`. -/
theorem isUnitKnapsackFeasible_iff_integral_piecewiseDensity2D {nelx nely : ℕ} {V : ℝ}
    {ρ : Fin nelx × Fin nely → ℝ} :
    IsUnitKnapsackFeasible V ρ ↔
      Optimization.IsBinaryVec ρ ∧
        (∫ x in meshDomain2D nelx nely 1 1, piecewiseDensity2D 1 1 ρ x) ≤ V := by
  rw [isUnitKnapsackFeasible_iff, integral_piecewiseDensity2D_eq_sum zero_le_one zero_le_one,
    mul_one, one_mul]

private lemma card_elem2D_cast (nelx nely : ℕ) :
    (Fintype.card (Fin nelx × Fin nely) : ℝ) = (elemCount2D nelx nely : ℝ) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← elemCount2D_def]

private lemma card_elem3D_cast (nelx nely nelz : ℕ) :
    (Fintype.card (Fin nelx × Fin nely × Fin nelz) : ℝ) = (elemCount3D nelx nely nelz : ℝ) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← mul_assoc, ← elemCount3D_def]

private lemma isPosDefOnAdmissible_constElem {E : Type*} [Fintype E] {dLoc m : ℕ}
    {fixed : Finset (Fin m)} {L : E → Matrix (Fin dLoc) (Fin m) ℝ}
    {Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ} {w : E → ℝ} (hSymm : Ke.IsSymm)
    (hPos : ∀ u : Fin m → ℝ, (∀ g ∈ fixed, u g = 0) → u ≠ 0 →
      0 < dotProduct u ((assembledStiffness L (fun _ ↦ Ke) w).mulVec u)) :
    IsPosDefOnAdmissible fixed (assembledStiffness L (fun _ ↦ Ke) w) := by
  rw [isPosDefOnAdmissible_iff]
  exact ⟨isSymm_assembledStiffness L (fun _ ↦ hSymm) w,
    fun u hu huNe ↦ hPos u ((mem_admissibleSubspace_iff fixed).mp hu) huNe⟩

private lemma isPosDefOnAdmissible_ersatz_constElem {E : Type*} [Fintype E] {dLoc m : ℕ}
    {fixed : Finset (Fin m)} {L : E → Matrix (Fin dLoc) (Fin m) ℝ}
    {Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ} (hSymm : Ke.IsSymm) (hPsd : Ke.PosSemidef)
    {Emin : ℝ} (hEmin : 0 < Emin) {ρ : E → ℝ} (hρ : Optimization.IsBinaryVec ρ)
    (hSolid : IsPosDefOnAdmissible fixed (assembledStiffness L (fun _ ↦ Ke) (fun _ ↦ 1))) :
    IsPosDefOnAdmissible fixed (assembledStiffness L (fun _ ↦ Ke) (fun p ↦ ρ p + Emin)) :=
  isPosDefOnAdmissible_ersatz_of_isBinaryVec fixed L (fun _ ↦ Ke) hEmin hρ
    (fun _ ↦ hSymm) (fun _ ↦ hPsd) hSolid

private lemma equilibriumDisp_ne_zero_of_compliance_pos {m : ℕ} {fixed : Finset (Fin m)}
    {K : Matrix (Fin m) (Fin m) ℝ} {f : Fin m → ℝ} (hPos : 0 < structuralCompliance fixed K f) :
    equilibriumDisp fixed K f ≠ 0 := fun hZero ↦ by
  rw [structuralCompliance_def, hZero, dotProduct_zero] at hPos
  exact lt_irrefl 0 hPos

private lemma compliance_pos_of_admissible_pair {m : ℕ} {fixed : Finset (Fin m)}
    {K : Matrix (Fin m) (Fin m) ℝ} {f : Fin m → ℝ} (hK : IsPosDefOnAdmissible fixed K)
    (hPair : ∃ v : Fin m → ℝ, (∀ g ∈ fixed, v g = 0) ∧ dotProduct v f ≠ 0) :
    0 < structuralCompliance fixed K f := by
  rw [structuralCompliance_pos_iff fixed hK]
  obtain ⟨v, hvFix, hvDot⟩ := hPair
  exact ⟨v, (mem_admissibleSubspace_iff fixed).mpr hvFix, hvDot⟩

private lemma hasDerivAt_potentialEnergy_constElem {E : Type*} [Fintype E] [DecidableEq E]
    {dLoc m : ℕ} (fixed : Finset (Fin m)) (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ) (f : Fin m → ℝ) (hSymm : Ke.IsSymm)
    (hPsd : Ke.PosSemidef) (p : ℝ) {ρ : E → ℝ} (hρ : ∀ q, 0 < ρ q) (e : E)
    (hCoerc : IsPosDefOnAdmissible fixed (simpAssembledStiffness L (fun _ ↦ Ke) p ρ)) :
    let K_t := fun r : ℝ ↦ simpAssembledStiffness L (fun _ ↦ Ke) p (Function.update ρ e r)
    let uStar := equilibriumDisp fixed (simpAssembledStiffness L (fun _ ↦ Ke) p ρ) f
    HasDerivAt (fun r : ℝ ↦ discretePotentialEnergy (K_t r) f (equilibriumDisp fixed (K_t r) f))
      (simpSensitivity p (fun q ↦ elemStrainEnergy Ke (elemDisp L uStar q)) ρ e) (ρ e) :=
  hasDerivAt_equilibriumPotentialEnergy_simpDensity fixed L (fun _ ↦ Ke) f (fun _ ↦ hSymm)
    (fun _ ↦ hPsd) (fun q ↦ (hρ q).le) (hρ e) hCoerc

private lemma hasDerivAt_compliance_constElem {E : Type*} [Fintype E] [DecidableEq E]
    {dLoc m : ℕ} (fixed : Finset (Fin m)) (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ) (f : Fin m → ℝ) (hSymm : Ke.IsSymm)
    (hPsd : Ke.PosSemidef) (p : ℝ) {ρ : E → ℝ} (hρ : ∀ q, 0 < ρ q) (e : E)
    (hCoerc : IsPosDefOnAdmissible fixed (simpAssembledStiffness L (fun _ ↦ Ke) p ρ)) :
    let K_t := fun r : ℝ ↦ simpAssembledStiffness L (fun _ ↦ Ke) p (Function.update ρ e r)
    let uStar := equilibriumDisp fixed (simpAssembledStiffness L (fun _ ↦ Ke) p ρ) f
    HasDerivAt (fun r : ℝ ↦ structuralCompliance fixed (K_t r) f)
      (-p * (ρ e) ^ (p - 1) * elemStrainEnergy Ke (elemDisp L uStar e)) (ρ e) :=
  hasDerivAt_structuralCompliance_simpDensity fixed L (fun _ ↦ Ke) f (fun _ ↦ hSymm)
    (fun _ ↦ hPsd) (fun q ↦ (hρ q).le) (hρ e) hCoerc

private lemma exists_unitBilevelOptimal_aux {E : Type*} [Fintype E] {m : ℕ}
    (fixed : Finset (Fin m)) (K : (E → ℝ) → Matrix (Fin m) (Fin m) ℝ) (f : Fin m → ℝ)
    {V : ℝ} (hV : 0 ≤ V)
    (hPos : ∀ ρ' : E → ℝ, Optimization.IsBinaryVec ρ' → IsPosDefOnAdmissible fixed (K ρ')) :
    ∃ ρ : E → ℝ, IsUnitKnapsackFeasible V ρ ∧
      IsBilevelKnapsackOptimal fixed (fun _ ρ' ↦ structuralCompliance fixed (K ρ') f)
        (fun _ ↦ 1) V K f ρ (equilibriumDisp fixed (K ρ) f) ∧
      IsBilevelKnapsackOptimal fixed (fun u' ρ' ↦ -discretePotentialEnergy (K ρ') f u')
        (fun _ ↦ 1) V K f ρ (equilibriumDisp fixed (K ρ) f) := by
  have hPosFeas : ∀ ρ' : E → ℝ, IsWeightedKnapsackFeasible (fun _ ↦ 1) V ρ' →
      IsPosDefOnAdmissible fixed (K ρ') :=
    fun ρ' hρ' ↦ hPos ρ' (isWeightedKnapsackFeasible_iff.mp hρ').1
  obtain ⟨ρ, hOptC⟩ := exists_isBilevelKnapsackOptimal fixed
    (fun _ ρ' ↦ structuralCompliance fixed (K ρ') f) (fun _ ↦ 1) hV K f hPosFeas
  exact ⟨ρ, isWeightedKnapsackFeasible_const_one_iff.mp (isBilevelKnapsackOptimal_iff.mp hOptC).1,
    hOptC, (isBilevelKnapsackOptimal_neg_energy_iff_compliance fixed (fun _ ↦ 1) V K f
      hPosFeas ρ _).mpr hOptC⟩

private lemma tosseTrajectory_guarantees_aux {E : Type*} [Fintype E] {dLoc m : ℕ}
    (fixed : Finset (Fin m)) (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ) (f : Fin m → ℝ) (hSymm : Ke.IsSymm)
    (hPsd : Ke.PosSemidef)
    (hSolid : IsPosDefOnAdmissible fixed (assembledStiffness L (fun _ ↦ Ke) (fun _ ↦ 1)))
    {Emin volfrac mu : ℝ} (hEmin : 0 < Emin) (hVolPos : 0 < volfrac) (hVol1 : volfrac ≤ 1)
    (hMu0 : 0 ≤ mu) (hMu1 : mu < 1) {nElem : ℕ} (hCard : (Fintype.card E : ℝ) = (nElem : ℝ)) :
    let traj := tosseTrajectory fixed L (fun _ ↦ Ke) f Emin volfrac mu
    (∀ k : ℕ, Optimization.IsBinaryVec (traj k) ∧ Optimization.lpFractionalityRate (traj k) = 0) ∧
      (∀ k : ℕ, 1 ≤ k → IsUnitKnapsackFeasible ((nElem : ℝ) * tosseVolFrac volfrac mu k)
        (traj k)) ∧
      (∀ k : ℕ,
        let Kk := assembledStiffness L (fun _ ↦ Ke) (fun p ↦ traj k p + Emin)
        let uStar := equilibriumDisp fixed Kk f
        let c := tosseSensitivity L (fun _ ↦ Ke) Emin uStar (traj k)
        IsPosDefOnAdmissible fixed Kk ∧
          IsMinOn (discretePotentialEnergy Kk f) (admissibleSubspace fixed : Set (Fin m → ℝ))
            uStar ∧
          IsMaxOn (knapsackLinearObj c)
            {ρ' | IsUnitKnapsackFeasible ((nElem : ℝ) * tosseVolFrac volfrac mu (k + 1)) ρ'}
            (traj (k + 1))) ∧
      (∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀, IsUnitKnapsackFeasible ((nElem : ℝ) * volfrac) (traj k)) := by
  intro traj
  refine ⟨fun k ↦ ⟨isBinaryVec_tosseTrajectory _ _ _ _ _ _ _ k,
      lpFractionalityRate_tosseTrajectory_eq_zero _ _ _ _ _ _ _ k⟩,
    fun k hk ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [← hCard]; exact isUnitKnapsackFeasible_tosseTrajectory _ _ _ _ _ hVolPos.le k hk
  · rw [← hCard]
    exact isMaxOn_tosseTrajectory fixed L (fun _ ↦ Ke) f hEmin hVolPos.le (fun _ ↦ hSymm)
      (fun _ ↦ hPsd) hSolid k
  · rw [← hCard]
    exact isUnitKnapsackFeasible_tosseTrajectory_target _ _ _ _ _ hVolPos hVol1 hMu0 hMu1

end SharedHelpers

/-! ### Section 5.1: 2D Plane-Stress $Q_1$ Cantilever Beam Synthesis and Symmetry Analysis -/

section Cantilever2DSynthesis

/-- Global assembled plane-stress $Q_1$ stiffness matrix on a structured `nelx × nely` 2D
cantilever mesh with element weights `w`. -/
noncomputable def cantileverStiffness2D (nelx nely : ℕ) (E₀ ν : ℝ)
    (w : Fin nelx × Fin nely → ℝ) :
    Matrix (Fin (dofCount2D nelx nely)) (Fin (dofCount2D nelx nely)) ℝ :=
  assembledStiffness (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) w

theorem cantileverStiffness2D_def (nelx nely : ℕ) (E₀ ν : ℝ) (w : Fin nelx × Fin nely → ℝ) :
    cantileverStiffness2D nelx nely E₀ ν w =
      assembledStiffness (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) w := by rfl

@[simp, grind =]
theorem cantileverStiffness2D_zero_weights (nelx nely : ℕ) (E₀ ν : ℝ) :
    cantileverStiffness2D nelx nely E₀ ν 0 = 0 := by
  rw [cantileverStiffness2D_def, assembledStiffness_zero_weights]

/-- Continuum-to-discrete total potential energy reduction for the 2D plane-stress $Q_1$ cantilever
beam. -/
theorem sum_q1Strain_integral_eq_cantilever2D_potentialEnergy (nelx nely : ℕ) (E₀ ν : ℝ)
    (ρ : Fin nelx × Fin nely → ℝ) (u : Fin (dofCount2D nelx nely) → ℝ) :
    (∑ p : Fin nelx × Fin nely, (1 / 2 : ℝ) * ρ p *
        ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
          dotProduct ((q1StrainMatrix ξ η).mulVec (elemDisp (q1LocalToGlobal2D nelx nely) u p))
            ((planeStressMatrix E₀ ν).mulVec
              ((q1StrainMatrix ξ η).mulVec (elemDisp (q1LocalToGlobal2D nelx nely) u p)))) -
      dotProduct u (cantileverLoad2D nelx nely) =
    discretePotentialEnergy (cantileverStiffness2D nelx nely E₀ ν ρ)
      (cantileverLoad2D nelx nely) u := by
  rw [cantileverStiffness2D_def]
  exact sum_q1Strain_integral_eq_discretePotentialEnergy nelx nely E₀ ν ρ
    (cantileverLoad2D nelx nely) u

/-- Symmetry and strict positive definiteness of `cantileverStiffness2D nelx nely E₀ ν w` on the
kinematically admissible subspace of the 2D cantilever beam for `1 ≤ nely`, `0 < E₀`,
`-1 < ν < 1`, and strictly positive element weights `∀ p, 0 < w p`. -/
theorem isPosDefOnAdmissible_cantilever2D {nelx nely : ℕ} (hnely : 1 ≤ nely) {E₀ ν : ℝ}
    (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) {w : Fin nelx × Fin nely → ℝ}
    (hw : ∀ p, 0 < w p) :
    IsPosDefOnAdmissible (cantileverFixedDofs2D nelx nely)
      (cantileverStiffness2D nelx nely E₀ ν w) := by
  rw [cantileverStiffness2D_def]
  exact isPosDefOnAdmissible_constElem (isSymm_q1ElemStiffness E₀ ν)
    fun _ ↦ pos_quad_cantilever2D hnely hE₀ hν_gt hν_lt hw

/-- Ersatz coercivity of `cantileverStiffness2D` on
`admissibleSubspace (cantileverFixedDofs2D nelx nely)` for any binary design `ρ` and `0 < Emin`. -/
theorem isPosDefOnAdmissible_cantilever2D_ersatz {nelx nely : ℕ} (hnely : 1 ≤ nely)
    {E₀ ν Emin : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) (hEmin : 0 < Emin)
    {ρ : Fin nelx × Fin nely → ℝ} (hρ : Optimization.IsBinaryVec ρ) :
    IsPosDefOnAdmissible (cantileverFixedDofs2D nelx nely)
      (cantileverStiffness2D nelx nely E₀ ν (fun p ↦ ρ p + Emin)) := by
  rw [cantileverStiffness2D_def]
  exact isPosDefOnAdmissible_ersatz_constElem (isSymm_q1ElemStiffness E₀ ν)
    (posSemidef_q1ElemStiffness hE₀ hν_gt hν_lt) hEmin hρ
    (by rw [← cantileverStiffness2D_def]
        exact isPosDefOnAdmissible_cantilever2D hnely hE₀ hν_gt hν_lt fun _ ↦ zero_lt_one)

/-- Strict positivity of structural compliance for the 2D plane-stress $Q_1$ cantilever beam
whenever `1 ≤ nelx`, `1 ≤ nely`, `0 < E₀`, `-1 < ν < 1`, and `∀ p, 0 < w p`. -/
theorem structuralCompliance_cantilever2D_pos {nelx nely : ℕ} (hnelx : 1 ≤ nelx)
    (hnely : 1 ≤ nely) {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1)
    {w : Fin nelx × Fin nely → ℝ} (hw : ∀ p, 0 < w p) :
    0 < structuralCompliance (cantileverFixedDofs2D nelx nely)
      (cantileverStiffness2D nelx nely E₀ ν w) (cantileverLoad2D nelx nely) :=
  compliance_pos_of_admissible_pair (isPosDefOnAdmissible_cantilever2D hnely hE₀ hν_gt hν_lt hw)
    (exists_admissible_dotProduct_cantileverLoad2D_ne_zero hnelx nely)

/-- Nonvanishing of the 2D cantilever equilibrium displacement whenever `1 ≤ nelx`, `1 ≤ nely`,
`0 < E₀`, `-1 < ν < 1`, and `∀ p, 0 < w p`. -/
theorem equilibriumDisp_cantilever2D_ne_zero {nelx nely : ℕ} (hnelx : 1 ≤ nelx)
    (hnely : 1 ≤ nely) {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1)
    {w : Fin nelx × Fin nely → ℝ} (hw : ∀ p, 0 < w p) :
    equilibriumDisp (cantileverFixedDofs2D nelx nely)
      (cantileverStiffness2D nelx nely E₀ ν w) (cantileverLoad2D nelx nely) ≠ 0 :=
  equilibriumDisp_ne_zero_of_compliance_pos
    (structuralCompliance_cantilever2D_pos hnelx hnely hE₀ hν_gt hν_lt hw)

/-- **Exact Equilibrium Reflection Anti-Symmetry**: on a 2D cantilever mesh with `1 ≤ nely` and
`Even nely`, for any strictly positive vertically symmetric weight field
(`∀ p, w (reflectElemY p) = w p`), the unique elastic equilibrium displacement is strictly
anti-symmetric under `reflectDofSigned2D nelx nely`. -/
theorem reflectDofSigned2D_mulVec_equilibriumDisp_cantilever2D {nelx nely : ℕ}
    (hnely : 1 ≤ nely) (heven : Even nely) {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν)
    (hν_lt : ν < 1) {w : Fin nelx × Fin nely → ℝ} (hw : ∀ p, 0 < w p)
    (hsymm : ∀ p, w (reflectElemY p) = w p) :
    (reflectDofSigned2D nelx nely).mulVec
        (equilibriumDisp (cantileverFixedDofs2D nelx nely)
          (cantileverStiffness2D nelx nely E₀ ν w) (cantileverLoad2D nelx nely)) =
      -equilibriumDisp (cantileverFixedDofs2D nelx nely)
        (cantileverStiffness2D nelx nely E₀ ν w) (cantileverLoad2D nelx nely) := by
  let fixed := cantileverFixedDofs2D nelx nely
  let K := cantileverStiffness2D nelx nely E₀ ν w
  let f := cantileverLoad2D nelx nely
  let R := reflectDofSigned2D nelx nely
  let uStar := equilibriumDisp fixed K f
  have hK : IsPosDefOnAdmissible fixed K :=
    isPosDefOnAdmissible_cantilever2D hnely hE₀ hν_gt hν_lt hw
  have huMem : uStar ∈ admissibleSubspace fixed := equilibriumDisp_mem_admissibleSubspace fixed K f
  have hRuMem : -(R.mulVec uStar) ∈ admissibleSubspace fixed := by
    refine (admissibleSubspace fixed).neg_mem ?_
    rw [mem_admissibleSubspace_iff] at huMem ⊢
    exact (cantileverFixedDofs2D_mulVec_reflectDofSigned2D_iff nelx nely uStar).mpr huMem
  have hKR : K * R = R * K := calc
    K * R = (R * R) * K * R := by dsimp [R]; rw [reflectDofSigned2D_mul_self, Matrix.one_mul]
    _ = R * (Rᵀ * K * R) := by
      dsimp [R]; rw [reflectDofSigned2D_transpose]; simp only [Matrix.mul_assoc]
    _ = R * K := by
      dsimp [K, R]
      rw [cantileverStiffness2D_def, reflectDofSigned2D_conj_assembledStiffness E₀ ν hsymm]
  have hGal : ∀ w' ∈ admissibleSubspace fixed,
      dotProduct w' (K.mulVec (-(R.mulVec uStar))) = dotProduct w' f := by
    intro v hv
    have hRvMem : R.mulVec v ∈ admissibleSubspace fixed := by
      rw [mem_admissibleSubspace_iff] at hv ⊢
      exact (cantileverFixedDofs2D_mulVec_reflectDofSigned2D_iff nelx nely v).mpr hv
    have hGalR : dotProduct (R.mulVec v) (K.mulVec uStar) = dotProduct (R.mulVec v) f :=
      equilibriumDisp_galerkin_eq fixed hK f hRvMem
    have hDotR : ∀ y : Fin (dofCount2D nelx nely) → ℝ,
        dotProduct v (R.mulVec y) = dotProduct (R.mulVec v) y := fun y ↦ by
      dsimp [R]; rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, reflectDofSigned2D_transpose]
    rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_mulVec, hKR, ← Matrix.mulVec_mulVec,
      hDotR, hGalR, ← hDotR]
    dsimp [R, f]
    rw [reflectDofSigned2D_mulVec_cantileverLoad2D_of_even nelx heven, dotProduct_neg, neg_neg]
  exact neg_eq_iff_eq_neg.mp (((admissible_equilibrium_tfae fixed hK f hRuMem).out 3 2).mp hGal)

/-- For `Even nely` and any strictly positive `reflectElemY`-symmetric weight `w`, element strain
energy at the 2D cantilever equilibrium displacement is strictly invariant under `reflectElemY`. -/
theorem elemStrainEnergy_cantilever2D_reflectElemY {nelx nely : ℕ} (hnely : 1 ≤ nely)
    (heven : Even nely) {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1)
    {w : Fin nelx × Fin nely → ℝ} (hw : ∀ p, 0 < w p) (hsymm : ∀ p, w (reflectElemY p) = w p)
    (p : Fin nelx × Fin nely) :
    let uStar := equilibriumDisp (cantileverFixedDofs2D nelx nely)
      (cantileverStiffness2D nelx nely E₀ ν w) (cantileverLoad2D nelx nely)
    elemStrainEnergy (q1ElemStiffness E₀ ν)
        (elemDisp (q1LocalToGlobal2D nelx nely) uStar (reflectElemY p)) =
      elemStrainEnergy (q1ElemStiffness E₀ ν)
        (elemDisp (q1LocalToGlobal2D nelx nely) uStar p) :=
  elemStrainEnergy_reflectElemY_of_mulVec_eq_neg E₀ ν
    (reflectDofSigned2D_mulVec_equilibriumDisp_cantilever2D hnely heven hE₀ hν_gt hν_lt hw hsymm) p

/-- **Exact Quadratic Sensitivity Symmetry (`Even nely`)**: for any nonnegative
`reflectElemY`-symmetric design `ρ` and `0 < Emin`, `quadSensitivity` at the ersatz 2D cantilever
equilibrium displacement is strictly invariant under `reflectElemY`. -/
theorem quadSensitivity_cantilever2D_reflectElemY {nelx nely : ℕ} (hnely : 1 ≤ nely)
    (heven : Even nely) {E₀ ν Emin : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1)
    (hEmin : 0 < Emin) {ρ : Fin nelx × Fin nely → ℝ} (hρ : ∀ p, 0 ≤ ρ p)
    (hsymm : ∀ p, ρ (reflectElemY p) = ρ p) (p : Fin nelx × Fin nely) :
    let uStar := equilibriumDisp (cantileverFixedDofs2D nelx nely)
      (cantileverStiffness2D nelx nely E₀ ν (fun q ↦ ρ q + Emin)) (cantileverLoad2D nelx nely)
    quadSensitivity (fun q ↦ elemStrainEnergy (q1ElemStiffness E₀ ν)
        (elemDisp (q1LocalToGlobal2D nelx nely) uStar q)) ρ (reflectElemY p) =
      quadSensitivity (fun q ↦ elemStrainEnergy (q1ElemStiffness E₀ ν)
        (elemDisp (q1LocalToGlobal2D nelx nely) uStar q)) ρ p := by
  intro uStar
  have hStrain := elemStrainEnergy_cantilever2D_reflectElemY hnely heven hE₀ hν_gt hν_lt
    (w := fun q ↦ ρ q + Emin) (fun q ↦ by linarith [hρ q]) (fun q ↦ by rw [hsymm q]) p
  dsimp at hStrain; rw [quadSensitivity_apply, quadSensitivity_apply, hsymm p, hStrain]

/-- **Exact `TOSSE` Ersatz Sensitivity Symmetry (`Even nely`)**: for any nonnegative
`reflectElemY`-symmetric design `ρ` and `0 < Emin`, `tosseSensitivity` at the ersatz 2D cantilever
equilibrium displacement is strictly invariant under `reflectElemY`. -/
theorem tosseSensitivity_cantilever2D_reflectElemY {nelx nely : ℕ} (hnely : 1 ≤ nely)
    (heven : Even nely) {E₀ ν Emin : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1)
    (hEmin : 0 < Emin) {ρ : Fin nelx × Fin nely → ℝ} (hρ : ∀ p, 0 ≤ ρ p)
    (hsymm : ∀ p, ρ (reflectElemY p) = ρ p) (p : Fin nelx × Fin nely) :
    let uStar := equilibriumDisp (cantileverFixedDofs2D nelx nely)
      (cantileverStiffness2D nelx nely E₀ ν (fun q ↦ ρ q + Emin)) (cantileverLoad2D nelx nely)
    tosseSensitivity (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) Emin uStar ρ
        (reflectElemY p) =
      tosseSensitivity (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) Emin uStar ρ
        p := by
  intro uStar
  have hStrain := elemStrainEnergy_cantilever2D_reflectElemY hnely heven hE₀ hν_gt hν_lt
    (w := fun q ↦ ρ q + Emin) (fun q ↦ by linarith [hρ q]) (fun q ↦ by rw [hsymm q]) p
  dsimp at hStrain; rw [tosseSensitivity_apply, tosseSensitivity_apply, hsymm p, hStrain]

/-- Adjoint sensitivity derivative of equilibrium discrete potential energy along SIMP density
coordinate `e` for the 2D plane-stress $Q_1$ cantilever beam. -/
theorem hasDerivAt_cantilever2D_equilibriumPotentialEnergy {nelx nely : ℕ} (hnely : 1 ≤ nely)
    {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) (p : ℝ)
    {ρ : Fin nelx × Fin nely → ℝ} (hρ : ∀ q, 0 < ρ q) (e : Fin nelx × Fin nely) :
    let K_t := fun r : ℝ ↦ simpAssembledStiffness (q1LocalToGlobal2D nelx nely)
      (fun _ ↦ q1ElemStiffness E₀ ν) p (Function.update ρ e r)
    let uStar := equilibriumDisp (cantileverFixedDofs2D nelx nely)
      (simpAssembledStiffness (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) p ρ)
      (cantileverLoad2D nelx nely)
    HasDerivAt (fun r : ℝ ↦ discretePotentialEnergy (K_t r) (cantileverLoad2D nelx nely)
        (equilibriumDisp (cantileverFixedDofs2D nelx nely) (K_t r) (cantileverLoad2D nelx nely)))
      (simpSensitivity p (fun q ↦ elemStrainEnergy (q1ElemStiffness E₀ ν)
        (elemDisp (q1LocalToGlobal2D nelx nely) uStar q)) ρ e) (ρ e) := by
  refine hasDerivAt_potentialEnergy_constElem _ _ _ _ (isSymm_q1ElemStiffness E₀ ν)
    (posSemidef_q1ElemStiffness hE₀ hν_gt hν_lt) p hρ e ?_
  rw [simpAssembledStiffness_def, ← cantileverStiffness2D_def]
  exact isPosDefOnAdmissible_cantilever2D hnely hE₀ hν_gt hν_lt
    fun q ↦ Real.rpow_pos_of_pos (hρ q) p

/-- Adjoint sensitivity derivative of structural compliance along SIMP density coordinate `e` for
the 2D plane-stress $Q_1$ cantilever beam. -/
theorem hasDerivAt_cantilever2D_structuralCompliance {nelx nely : ℕ} (hnely : 1 ≤ nely)
    {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) (p : ℝ)
    {ρ : Fin nelx × Fin nely → ℝ} (hρ : ∀ q, 0 < ρ q) (e : Fin nelx × Fin nely) :
    let K_t := fun r : ℝ ↦ simpAssembledStiffness (q1LocalToGlobal2D nelx nely)
      (fun _ ↦ q1ElemStiffness E₀ ν) p (Function.update ρ e r)
    let uStar := equilibriumDisp (cantileverFixedDofs2D nelx nely)
      (simpAssembledStiffness (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) p ρ)
      (cantileverLoad2D nelx nely)
    HasDerivAt (fun r : ℝ ↦ structuralCompliance (cantileverFixedDofs2D nelx nely) (K_t r)
        (cantileverLoad2D nelx nely))
      (-p * (ρ e) ^ (p - 1) * elemStrainEnergy (q1ElemStiffness E₀ ν)
        (elemDisp (q1LocalToGlobal2D nelx nely) uStar e)) (ρ e) := by
  refine hasDerivAt_compliance_constElem _ _ _ _ (isSymm_q1ElemStiffness E₀ ν)
    (posSemidef_q1ElemStiffness hE₀ hν_gt hν_lt) p hρ e ?_
  rw [simpAssembledStiffness_def, ← cantileverStiffness2D_def]
  exact isPosDefOnAdmissible_cantilever2D hnely hE₀ hν_gt hν_lt
    fun q ↦ Real.rpow_pos_of_pos (hρ q) p

/-- Global attainment of a coupled bilevel 0–1 knapsack optimal design for the 2D plane-stress
$Q_1$ cantilever beam simultaneously minimizing structural compliance and `-Π_r` at equilibrium. -/
theorem exists_cantilever2D_bilevelOptimal {nelx nely : ℕ} (hnely : 1 ≤ nely)
    {E₀ ν Emin V : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) (hEmin : 0 < Emin)
    (hV : 0 ≤ V) :
    let K := fun ρ' : Fin nelx × Fin nely → ℝ ↦
      cantileverStiffness2D nelx nely E₀ ν (fun p ↦ ρ' p + Emin)
    ∃ ρ : Fin nelx × Fin nely → ℝ, IsUnitKnapsackFeasible V ρ ∧
      IsBilevelKnapsackOptimal (cantileverFixedDofs2D nelx nely)
        (fun _ ρ' ↦ structuralCompliance (cantileverFixedDofs2D nelx nely) (K ρ')
          (cantileverLoad2D nelx nely))
        (fun _ ↦ 1) V K (cantileverLoad2D nelx nely) ρ
        (equilibriumDisp (cantileverFixedDofs2D nelx nely) (K ρ) (cantileverLoad2D nelx nely)) ∧
      IsBilevelKnapsackOptimal (cantileverFixedDofs2D nelx nely)
        (fun u' ρ' ↦ -discretePotentialEnergy (K ρ') (cantileverLoad2D nelx nely) u')
        (fun _ ↦ 1) V K (cantileverLoad2D nelx nely) ρ
        (equilibriumDisp (cantileverFixedDofs2D nelx nely) (K ρ) (cantileverLoad2D nelx nely)) :=
  exists_unitBilevelOptimal_aux (cantileverFixedDofs2D nelx nely) _ (cantileverLoad2D nelx nely) hV
    fun _ hρ' ↦ isPosDefOnAdmissible_cantilever2D_ersatz hnely hE₀ hν_gt hν_lt hEmin hρ'

/-- End-to-end `TOSSE` trajectory guarantees for the 2D plane-stress $Q_1$ cantilever beam: pure
void-solid `{0, 1}` iterates (`lpFractionalityRate = 0`), stagewise unit-knapsack feasibility,
ersatz coercivity, variational lower-level equilibrium, global linearized sensitivity maximization,
and finite-time target volume attainment. -/
theorem cantilever2D_tosseTrajectory_guarantees (nelx : ℕ) {nely : ℕ} (hnely : 1 ≤ nely)
    {E₀ ν Emin volfrac mu : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1)
    (hEmin : 0 < Emin) (hVolPos : 0 < volfrac) (hVol1 : volfrac ≤ 1)
    (hMu0 : 0 ≤ mu) (hMu1 : mu < 1) :
    let traj := tosseTrajectory (cantileverFixedDofs2D nelx nely) (q1LocalToGlobal2D nelx nely)
      (fun _ ↦ q1ElemStiffness E₀ ν) (cantileverLoad2D nelx nely) Emin volfrac mu
    (∀ k : ℕ, Optimization.IsBinaryVec (traj k) ∧ Optimization.lpFractionalityRate (traj k) = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        IsUnitKnapsackFeasible ((elemCount2D nelx nely : ℝ) * tosseVolFrac volfrac mu k)
          (traj k)) ∧
      (∀ k : ℕ,
        let Kk := cantileverStiffness2D nelx nely E₀ ν (fun p ↦ traj k p + Emin)
        let uStar :=
          equilibriumDisp (cantileverFixedDofs2D nelx nely) Kk (cantileverLoad2D nelx nely)
        let c := tosseSensitivity (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν)
          Emin uStar (traj k)
        IsPosDefOnAdmissible (cantileverFixedDofs2D nelx nely) Kk ∧
          IsMinOn (discretePotentialEnergy Kk (cantileverLoad2D nelx nely))
            (admissibleSubspace (cantileverFixedDofs2D nelx nely) : Set _) uStar ∧
          IsMaxOn (knapsackLinearObj c)
            {ρ' | IsUnitKnapsackFeasible
              ((elemCount2D nelx nely : ℝ) * tosseVolFrac volfrac mu (k + 1)) ρ'}
            (traj (k + 1))) ∧
      (∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀,
        IsUnitKnapsackFeasible ((elemCount2D nelx nely : ℝ) * volfrac) (traj k)) := by
  simpa only [cantileverStiffness2D_def] using
    tosseTrajectory_guarantees_aux (cantileverFixedDofs2D nelx nely) (q1LocalToGlobal2D nelx nely)
      (q1ElemStiffness E₀ ν) (cantileverLoad2D nelx nely) (isSymm_q1ElemStiffness E₀ ν)
      (posSemidef_q1ElemStiffness hE₀ hν_gt hν_lt)
      (isPosDefOnAdmissible_cantilever2D hnely hE₀ hν_gt hν_lt fun _ ↦ zero_lt_one)
      hEmin hVolPos hVol1 hMu0 hMu1 (card_elem2D_cast nelx nely)

/-- **Benchmark `300 × 100` Cantilever Step-1 Symmetry vs. Step-2 Odd-Budget Symmetry Breaking**:
on the `300 × 100` 2D cantilever mesh with `mu = 97 / 100` and any `volfrac ≤ 9409 / 10000`
(covering `volfrac = 1 / 5` and `volfrac = 3 / 10`), at step `k = 1` the `tosseSensitivity` vector
at `ρ⁰ = 1` is strictly `reflectElemY`-symmetric in exact arithmetic, whereas at step `k = 2`
(`tosseVolFrac volfrac (97 / 100) 2 = 9409 / 10000`) the `TOSSE` iterate has odd solid-element
count `28227` and therefore cannot be `reflectElemY`-symmetric, while applying `symmetrizeDesignY`
yields a binary `reflectElemY`-symmetric design. -/
theorem cantileverFig2_tosseTrajectory_symmetry {E₀ ν Emin volfrac : ℝ} (hE₀ : 0 < E₀)
    (hν_gt : -1 < ν) (hν_lt : ν < 1) (hEmin : 0 < Emin) (hVolHi : volfrac ≤ 9409 / 10000) :
    let traj := tosseTrajectory (cantileverFixedDofs2D 300 100) (q1LocalToGlobal2D 300 100)
      (fun _ ↦ q1ElemStiffness E₀ ν) (cantileverLoad2D 300 100) Emin volfrac (97 / 100)
    let u0 := equilibriumDisp (cantileverFixedDofs2D 300 100)
      (cantileverStiffness2D 300 100 E₀ ν (fun p ↦ traj 0 p + Emin)) (cantileverLoad2D 300 100)
    (∀ p : Fin 300 × Fin 100,
        tosseSensitivity (q1LocalToGlobal2D 300 100) (fun _ ↦ q1ElemStiffness E₀ ν) Emin u0
          (traj 0) (reflectElemY p) =
        tosseSensitivity (q1LocalToGlobal2D 300 100) (fun _ ↦ q1ElemStiffness E₀ ν) Emin u0
          (traj 0) p) ∧
      tosseVolFrac volfrac (97 / 100) 2 = 9409 / 10000 ∧
      (solidSupport (traj 2)).card = 28227 ∧ Odd 28227 ∧
      (¬ ∀ p : Fin 300 × Fin 100, traj 2 (reflectElemY p) = traj 2 p) ∧
      Optimization.IsBinaryVec (symmetrizeDesignY (traj 2)) ∧
      (∀ p : Fin 300 × Fin 100,
        symmetrizeDesignY (traj 2) (reflectElemY p) = symmetrizeDesignY (traj 2) p) := by
  intro traj u0
  have htraj0 : traj 0 = 1 := tosseTrajectory_zero _ _ _ _ _ _ _
  have hSymm1 : ∀ p : Fin 300 × Fin 100,
      tosseSensitivity (q1LocalToGlobal2D 300 100) (fun _ ↦ q1ElemStiffness E₀ ν) Emin u0
        (traj 0) (reflectElemY p) =
      tosseSensitivity (q1LocalToGlobal2D 300 100) (fun _ ↦ q1ElemStiffness E₀ ν) Emin u0
        (traj 0) p := fun p ↦
    tosseSensitivity_cantilever2D_reflectElemY (by decide : 1 ≤ 100) (⟨50, by norm_num⟩ : Even 100)
      hE₀ hν_gt hν_lt hEmin (fun q ↦ by rw [htraj0]; exact zero_le_one)
      (fun q ↦ by rw [htraj0]; rfl) p
  have hVol2 : tosseVolFrac volfrac (97 / 100) 2 = 9409 / 10000 := by
    rw [tosseVolFrac_eq_max_pow (by linarith) (by norm_num) (by norm_num) 2]
    have hpow : (97 / 100 : ℝ) ^ 2 = 9409 / 10000 := by norm_num
    rw [hpow]; exact max_eq_right hVolHi
  have hCard30k : Fintype.card (Fin 300 × Fin 100) = 30000 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hFloor : ⌊(Fintype.card (Fin 300 × Fin 100) : ℝ) * tosseVolFrac volfrac (97 / 100) 2⌋₊ =
      28227 := by
    rw [hCard30k, hVol2]
    have hval : ((30000 : ℕ) : ℝ) * (9409 / 10000 : ℝ) = ((28227 : ℕ) : ℝ) := by norm_num
    rw [hval, Nat.floor_natCast]
  have htraj2 : traj 2 = tosseStep (cantileverFixedDofs2D 300 100) (q1LocalToGlobal2D 300 100)
      (fun _ ↦ q1ElemStiffness E₀ ν) (cantileverLoad2D 300 100) Emin
      (tosseVolFrac volfrac (97 / 100) 2) (traj 1) := tosseTrajectory_succ _ _ _ _ _ _ _ 1
  have hCard2 : (solidSupport (traj 2)).card = 28227 := by
    rw [htraj2, tosseStep_def, greedyUnitKnapsackDesign_def, card_solidSupport_greedyTopKDesign,
      hFloor, hCard30k]; norm_num
  have hOdd : Odd 28227 := ⟨14113, by norm_num⟩
  exact ⟨hSymm1, hVol2, hCard2, hOdd,
    not_forall_reflectElemY_eq_of_odd_card_solidSupport (⟨50, by norm_num⟩ : Even 100) hOdd hCard2,
    isBinaryVec_symmetrizeDesignY (isBinaryVec_tosseTrajectory _ _ _ _ _ _ _ 2),
    symmetrizeDesignY_reflectElemY (traj 2)⟩

end Cantilever2DSynthesis

/-! ### Section 4: 2D Half-MBB Beam End-to-End Bilevel and `TOSSE` Synthesis -/

section HalfMBB2DSynthesis

/-- Global assembled plane-stress $Q_1$ stiffness matrix on a structured `nelx × nely` 2D half-MBB
mesh with element weights `w`. -/
noncomputable def mbbStiffness2D (nelx nely : ℕ) (E₀ ν : ℝ)
    (w : Fin nelx × Fin nely → ℝ) :
    Matrix (Fin (dofCount2D nelx nely)) (Fin (dofCount2D nelx nely)) ℝ :=
  assembledStiffness (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) w

theorem mbbStiffness2D_def (nelx nely : ℕ) (E₀ ν : ℝ) (w : Fin nelx × Fin nely → ℝ) :
    mbbStiffness2D nelx nely E₀ ν w =
      assembledStiffness (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) w := by rfl

@[simp, grind =]
theorem mbbStiffness2D_zero_weights (nelx nely : ℕ) (E₀ ν : ℝ) :
    mbbStiffness2D nelx nely E₀ ν 0 = 0 := by
  rw [mbbStiffness2D_def, assembledStiffness_zero_weights]

/-- Before imposing boundary conditions, `mbbStiffness2D` and `cantileverStiffness2D` assemble the
same global plane-stress $Q_1$ stiffness matrix. -/
theorem mbbStiffness2D_eq_cantileverStiffness2D (nelx nely : ℕ) (E₀ ν : ℝ)
    (w : Fin nelx × Fin nely → ℝ) :
    mbbStiffness2D nelx nely E₀ ν w = cantileverStiffness2D nelx nely E₀ ν w := by
  rw [mbbStiffness2D_def, cantileverStiffness2D_def]

/-- Symmetry and strict positive definiteness of `mbbStiffness2D nelx nely E₀ ν w` on the
kinematically admissible subspace of the 2D half-MBB beam for `1 ≤ nelx`, `1 ≤ nely`, `0 < E₀`,
`-1 < ν < 1`, and `∀ p, 0 < w p`. -/
theorem isPosDefOnAdmissible_mbb2D {nelx nely : ℕ} (hnelx : 1 ≤ nelx) (hnely : 1 ≤ nely)
    {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) {w : Fin nelx × Fin nely → ℝ}
    (hw : ∀ p, 0 < w p) :
    IsPosDefOnAdmissible (mbbFixedDofs2D nelx nely) (mbbStiffness2D nelx nely E₀ ν w) := by
  rw [mbbStiffness2D_def]
  exact isPosDefOnAdmissible_constElem (isSymm_q1ElemStiffness E₀ ν)
    fun _ ↦ pos_quad_mbb2D hnelx hnely hE₀ hν_gt hν_lt hw

/-- Ersatz coercivity of `mbbStiffness2D` on `admissibleSubspace (mbbFixedDofs2D nelx nely)` for
any binary design `ρ` and `0 < Emin`. -/
theorem isPosDefOnAdmissible_mbb2D_ersatz {nelx nely : ℕ} (hnelx : 1 ≤ nelx) (hnely : 1 ≤ nely)
    {E₀ ν Emin : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) (hEmin : 0 < Emin)
    {ρ : Fin nelx × Fin nely → ℝ} (hρ : Optimization.IsBinaryVec ρ) :
    IsPosDefOnAdmissible (mbbFixedDofs2D nelx nely)
      (mbbStiffness2D nelx nely E₀ ν (fun p ↦ ρ p + Emin)) := by
  rw [mbbStiffness2D_def]
  exact isPosDefOnAdmissible_ersatz_constElem (isSymm_q1ElemStiffness E₀ ν)
    (posSemidef_q1ElemStiffness hE₀ hν_gt hν_lt) hEmin hρ
    (by rw [← mbbStiffness2D_def]
        exact isPosDefOnAdmissible_mbb2D hnelx hnely hE₀ hν_gt hν_lt fun _ ↦ zero_lt_one)

/-- Strict positivity of structural compliance for the 2D half-MBB beam whenever `1 ≤ nelx`,
`1 ≤ nely`, `0 < E₀`, `-1 < ν < 1`, and `∀ p, 0 < w p`. -/
theorem structuralCompliance_mbb2D_pos {nelx nely : ℕ} (hnelx : 1 ≤ nelx) (hnely : 1 ≤ nely)
    {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) {w : Fin nelx × Fin nely → ℝ}
    (hw : ∀ p, 0 < w p) :
    0 < structuralCompliance (mbbFixedDofs2D nelx nely)
      (mbbStiffness2D nelx nely E₀ ν w) (mbbLoad2D nelx nely) :=
  compliance_pos_of_admissible_pair (isPosDefOnAdmissible_mbb2D hnelx hnely hE₀ hν_gt hν_lt hw)
    (exists_admissible_dotProduct_mbbLoad2D_ne_zero (nely := nely) (Or.inl hnelx))

/-- Nonvanishing of the 2D half-MBB equilibrium displacement whenever `1 ≤ nelx`, `1 ≤ nely`,
`0 < E₀`, `-1 < ν < 1`, and `∀ p, 0 < w p`. -/
theorem equilibriumDisp_mbb2D_ne_zero {nelx nely : ℕ} (hnelx : 1 ≤ nelx) (hnely : 1 ≤ nely)
    {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) {w : Fin nelx × Fin nely → ℝ}
    (hw : ∀ p, 0 < w p) :
    equilibriumDisp (mbbFixedDofs2D nelx nely)
      (mbbStiffness2D nelx nely E₀ ν w) (mbbLoad2D nelx nely) ≠ 0 :=
  equilibriumDisp_ne_zero_of_compliance_pos
    (structuralCompliance_mbb2D_pos hnelx hnely hE₀ hν_gt hν_lt hw)

/-- Adjoint sensitivity derivative of equilibrium discrete potential energy along SIMP density
coordinate `e` for the 2D half-MBB beam. -/
theorem hasDerivAt_mbb2D_equilibriumPotentialEnergy {nelx nely : ℕ} (hnelx : 1 ≤ nelx)
    (hnely : 1 ≤ nely) {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) (p : ℝ)
    {ρ : Fin nelx × Fin nely → ℝ} (hρ : ∀ q, 0 < ρ q) (e : Fin nelx × Fin nely) :
    let K_t := fun r : ℝ ↦ simpAssembledStiffness (q1LocalToGlobal2D nelx nely)
      (fun _ ↦ q1ElemStiffness E₀ ν) p (Function.update ρ e r)
    let uStar := equilibriumDisp (mbbFixedDofs2D nelx nely)
      (simpAssembledStiffness (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) p ρ)
      (mbbLoad2D nelx nely)
    HasDerivAt (fun r : ℝ ↦ discretePotentialEnergy (K_t r) (mbbLoad2D nelx nely)
        (equilibriumDisp (mbbFixedDofs2D nelx nely) (K_t r) (mbbLoad2D nelx nely)))
      (simpSensitivity p (fun q ↦ elemStrainEnergy (q1ElemStiffness E₀ ν)
        (elemDisp (q1LocalToGlobal2D nelx nely) uStar q)) ρ e) (ρ e) := by
  refine hasDerivAt_potentialEnergy_constElem _ _ _ _ (isSymm_q1ElemStiffness E₀ ν)
    (posSemidef_q1ElemStiffness hE₀ hν_gt hν_lt) p hρ e ?_
  rw [simpAssembledStiffness_def, ← mbbStiffness2D_def]
  exact isPosDefOnAdmissible_mbb2D hnelx hnely hE₀ hν_gt hν_lt
    fun q ↦ Real.rpow_pos_of_pos (hρ q) p

/-- Adjoint sensitivity derivative of structural compliance along SIMP density coordinate `e` for
the 2D half-MBB beam. -/
theorem hasDerivAt_mbb2D_structuralCompliance {nelx nely : ℕ} (hnelx : 1 ≤ nelx)
    (hnely : 1 ≤ nely) {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) (p : ℝ)
    {ρ : Fin nelx × Fin nely → ℝ} (hρ : ∀ q, 0 < ρ q) (e : Fin nelx × Fin nely) :
    let K_t := fun r : ℝ ↦ simpAssembledStiffness (q1LocalToGlobal2D nelx nely)
      (fun _ ↦ q1ElemStiffness E₀ ν) p (Function.update ρ e r)
    let uStar := equilibriumDisp (mbbFixedDofs2D nelx nely)
      (simpAssembledStiffness (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) p ρ)
      (mbbLoad2D nelx nely)
    HasDerivAt (fun r : ℝ ↦ structuralCompliance (mbbFixedDofs2D nelx nely) (K_t r)
        (mbbLoad2D nelx nely))
      (-p * (ρ e) ^ (p - 1) * elemStrainEnergy (q1ElemStiffness E₀ ν)
        (elemDisp (q1LocalToGlobal2D nelx nely) uStar e)) (ρ e) := by
  refine hasDerivAt_compliance_constElem _ _ _ _ (isSymm_q1ElemStiffness E₀ ν)
    (posSemidef_q1ElemStiffness hE₀ hν_gt hν_lt) p hρ e ?_
  rw [simpAssembledStiffness_def, ← mbbStiffness2D_def]
  exact isPosDefOnAdmissible_mbb2D hnelx hnely hE₀ hν_gt hν_lt
    fun q ↦ Real.rpow_pos_of_pos (hρ q) p

/-- Global attainment of a coupled bilevel 0–1 knapsack optimal design for the 2D half-MBB beam
simultaneously minimizing structural compliance and `-Π_r` at equilibrium. -/
theorem exists_mbb2D_bilevelOptimal {nelx nely : ℕ} (hnelx : 1 ≤ nelx) (hnely : 1 ≤ nely)
    {E₀ ν Emin V : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) (hEmin : 0 < Emin)
    (hV : 0 ≤ V) :
    let K := fun ρ' : Fin nelx × Fin nely → ℝ ↦
      mbbStiffness2D nelx nely E₀ ν (fun p ↦ ρ' p + Emin)
    ∃ ρ : Fin nelx × Fin nely → ℝ, IsUnitKnapsackFeasible V ρ ∧
      IsBilevelKnapsackOptimal (mbbFixedDofs2D nelx nely)
        (fun _ ρ' ↦ structuralCompliance (mbbFixedDofs2D nelx nely) (K ρ') (mbbLoad2D nelx nely))
        (fun _ ↦ 1) V K (mbbLoad2D nelx nely) ρ
        (equilibriumDisp (mbbFixedDofs2D nelx nely) (K ρ) (mbbLoad2D nelx nely)) ∧
      IsBilevelKnapsackOptimal (mbbFixedDofs2D nelx nely)
        (fun u' ρ' ↦ -discretePotentialEnergy (K ρ') (mbbLoad2D nelx nely) u')
        (fun _ ↦ 1) V K (mbbLoad2D nelx nely) ρ
        (equilibriumDisp (mbbFixedDofs2D nelx nely) (K ρ) (mbbLoad2D nelx nely)) :=
  exists_unitBilevelOptimal_aux (mbbFixedDofs2D nelx nely) _ (mbbLoad2D nelx nely) hV
    fun _ hρ' ↦ isPosDefOnAdmissible_mbb2D_ersatz hnelx hnely hE₀ hν_gt hν_lt hEmin hρ'

/-- End-to-end `TOSSE` trajectory guarantees for the 2D half-MBB beam: pure void-solid `{0, 1}`
iterates (`lpFractionalityRate = 0`), stagewise unit-knapsack feasibility, ersatz coercivity,
variational lower-level equilibrium, global linearized sensitivity maximization, and finite-time
target volume attainment. -/
theorem mbb2D_tosseTrajectory_guarantees {nelx nely : ℕ} (hnelx : 1 ≤ nelx) (hnely : 1 ≤ nely)
    {E₀ ν Emin volfrac mu : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1)
    (hEmin : 0 < Emin) (hVolPos : 0 < volfrac) (hVol1 : volfrac ≤ 1)
    (hMu0 : 0 ≤ mu) (hMu1 : mu < 1) :
    let traj := tosseTrajectory (mbbFixedDofs2D nelx nely) (q1LocalToGlobal2D nelx nely)
      (fun _ ↦ q1ElemStiffness E₀ ν) (mbbLoad2D nelx nely) Emin volfrac mu
    (∀ k : ℕ, Optimization.IsBinaryVec (traj k) ∧ Optimization.lpFractionalityRate (traj k) = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        IsUnitKnapsackFeasible ((elemCount2D nelx nely : ℝ) * tosseVolFrac volfrac mu k)
          (traj k)) ∧
      (∀ k : ℕ,
        let Kk := mbbStiffness2D nelx nely E₀ ν (fun p ↦ traj k p + Emin)
        let uStar := equilibriumDisp (mbbFixedDofs2D nelx nely) Kk (mbbLoad2D nelx nely)
        let c := tosseSensitivity (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν)
          Emin uStar (traj k)
        IsPosDefOnAdmissible (mbbFixedDofs2D nelx nely) Kk ∧
          IsMinOn (discretePotentialEnergy Kk (mbbLoad2D nelx nely))
            (admissibleSubspace (mbbFixedDofs2D nelx nely) : Set _) uStar ∧
          IsMaxOn (knapsackLinearObj c)
            {ρ' | IsUnitKnapsackFeasible
              ((elemCount2D nelx nely : ℝ) * tosseVolFrac volfrac mu (k + 1)) ρ'}
            (traj (k + 1))) ∧
      (∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀,
        IsUnitKnapsackFeasible ((elemCount2D nelx nely : ℝ) * volfrac) (traj k)) := by
  simpa only [mbbStiffness2D_def] using
    tosseTrajectory_guarantees_aux (mbbFixedDofs2D nelx nely) (q1LocalToGlobal2D nelx nely)
      (q1ElemStiffness E₀ ν) (mbbLoad2D nelx nely) (isSymm_q1ElemStiffness E₀ ν)
      (posSemidef_q1ElemStiffness hE₀ hν_gt hν_lt)
      (isPosDefOnAdmissible_mbb2D hnelx hnely hE₀ hν_gt hν_lt fun _ ↦ zero_lt_one)
      hEmin hVolPos hVol1 hMu0 hMu1 (card_elem2D_cast nelx nely)

/-- Concrete instantiation on the `180 × 60` half-MBB benchmark mesh with `volfrac = 1 / 2` and
`mu = 97 / 100`: `elemCount2D 180 60 = 10800`, the volume schedule first reaches `1 / 2` at step
`23` (`tosseVolFrac (1 / 2) (97 / 100) 22 > 1 / 2` and `tosseVolFrac (1 / 2) (97 / 100) k = 1 / 2`
for all `k ≥ 23`, including iteration `24`), and every iterate `k ≥ 23` is void-solid with at most
`5400` solid elements and strictly positive compliance. -/
theorem mbbTable1_tosseTrajectory_benchmark {E₀ ν Emin : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν)
    (hν_lt : ν < 1) (hEmin : 0 < Emin) :
    let traj := tosseTrajectory (mbbFixedDofs2D 180 60) (q1LocalToGlobal2D 180 60)
      (fun _ ↦ q1ElemStiffness E₀ ν) (mbbLoad2D 180 60) Emin (1 / 2) (97 / 100)
    elemCount2D 180 60 = 10800 ∧ 1 / 2 < tosseVolFrac (1 / 2) (97 / 100) 22 ∧
      (∀ k ≥ 23, tosseVolFrac (1 / 2) (97 / 100) k = 1 / 2 ∧
        Optimization.lpFractionalityRate (traj k) = 0 ∧ IsUnitKnapsackFeasible 5400 (traj k) ∧
        0 < structuralCompliance (mbbFixedDofs2D 180 60)
          (mbbStiffness2D 180 60 E₀ ν (fun p ↦ traj k p + Emin)) (mbbLoad2D 180 60)) := by
  intro traj
  have hElem : elemCount2D 180 60 = 10800 := by rw [elemCount2D_def]
  have hGt22 : 1 / 2 < tosseVolFrac (1 / 2) (97 / 100) 22 := by
    rw [tosseVolFrac_eq_max_pow (by norm_num) (by norm_num) (by norm_num) 22]
    exact lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < (97 / 100 : ℝ) ^ 22) (le_max_right _ _)
  refine ⟨hElem, hGt22, fun k hk ↦ ?_⟩
  have hVolK : tosseVolFrac (1 / 2) (97 / 100) k = 1 / 2 := by
    rw [tosseVolFrac_eq_max_pow (by norm_num) (by norm_num) (by norm_num) k]
    have hPowLe : (97 / 100 : ℝ) ^ k ≤ (97 / 100 : ℝ) ^ 23 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    exact max_eq_left (hPowLe.trans (by norm_num : (97 / 100 : ℝ) ^ 23 ≤ 1 / 2))
  have hBinK : Optimization.IsBinaryVec (traj k) := isBinaryVec_tosseTrajectory _ _ _ _ _ _ _ k
  have hFeasK : IsUnitKnapsackFeasible 5400 (traj k) := by
    have h1 := isUnitKnapsackFeasible_tosseTrajectory (mbbFixedDofs2D 180 60)
      (q1LocalToGlobal2D 180 60) (fun _ ↦ q1ElemStiffness E₀ ν) (mbbLoad2D 180 60) Emin
      (volfrac := 1 / 2) (mu := 97 / 100) (by norm_num) k (by omega)
    have h5400 : ((10800 : ℕ) : ℝ) * (1 / 2 : ℝ) = 5400 := by norm_num
    rwa [card_elem2D_cast, hElem, hVolK, h5400] at h1
  refine ⟨hVolK, lpFractionalityRate_tosseTrajectory_eq_zero _ _ _ _ _ _ _ k, hFeasK, ?_⟩
  refine structuralCompliance_mbb2D_pos (by decide) (by decide) hE₀ hν_gt hν_lt fun p ↦ ?_
  have h0 : 0 ≤ traj k p := (hBinK.isUnitIntervalVec p).1
  linarith

end HalfMBB2DSynthesis

/-! ### Section 5.2: 3D Trilinear Hexahedral Cantilever (`TOSSE3D`) Synthesis -/

section Cantilever3DSynthesis

/-- Global assembled trilinear hexahedral $Q_1$ stiffness matrix on a structured
`nelx × nely × nelz` 3D cantilever mesh with element weights `w`. -/
noncomputable def cantileverStiffness3D (nelx nely nelz : ℕ) (E₀ ν : ℝ)
    (w : Fin nelx × Fin nely × Fin nelz → ℝ) :
    Matrix (Fin (dofCount3D nelx nely nelz)) (Fin (dofCount3D nelx nely nelz)) ℝ :=
  assembledStiffness (hexQ1LocalToGlobal3D nelx nely nelz) (fun _ ↦ hexQ1ElemStiffness E₀ ν) w

theorem cantileverStiffness3D_def (nelx nely nelz : ℕ) (E₀ ν : ℝ)
    (w : Fin nelx × Fin nely × Fin nelz → ℝ) :
    cantileverStiffness3D nelx nely nelz E₀ ν w =
      assembledStiffness (hexQ1LocalToGlobal3D nelx nely nelz)
        (fun _ ↦ hexQ1ElemStiffness E₀ ν) w := by rfl

@[simp, grind =]
theorem cantileverStiffness3D_zero_weights (nelx nely nelz : ℕ) (E₀ ν : ℝ) :
    cantileverStiffness3D nelx nely nelz E₀ ν 0 = 0 := by
  rw [cantileverStiffness3D_def, assembledStiffness_zero_weights]

/-- Symmetry and strict positive definiteness of `cantileverStiffness3D nelx nely nelz E₀ ν w` on
the kinematically admissible subspace of the 3D cantilever beam (`TOSSE3D`) for `1 ≤ nely`,
`1 ≤ nelz`, `0 < E₀`, `-1 < ν < 1 / 2`, and `∀ p, 0 < w p`. -/
theorem isPosDefOnAdmissible_cantilever3D {nelx nely nelz : ℕ} (hnely : 1 ≤ nely)
    (hnelz : 1 ≤ nelz) {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1 / 2)
    {w : Fin nelx × Fin nely × Fin nelz → ℝ} (hw : ∀ p, 0 < w p) :
    IsPosDefOnAdmissible (cantileverFixedDofs3D nelx nely nelz)
      (cantileverStiffness3D nelx nely nelz E₀ ν w) := by
  rw [cantileverStiffness3D_def]
  exact isPosDefOnAdmissible_constElem (isSymm_hexQ1ElemStiffness E₀ ν)
    fun _ ↦ pos_quad_cantilever3D hnely hnelz hE₀ hν_gt hν_lt hw

/-- Ersatz coercivity of `cantileverStiffness3D` on
`admissibleSubspace (cantileverFixedDofs3D nelx nely nelz)` for any binary design `ρ` and
`0 < Emin`. -/
theorem isPosDefOnAdmissible_cantilever3D_ersatz {nelx nely nelz : ℕ} (hnely : 1 ≤ nely)
    (hnelz : 1 ≤ nelz) {E₀ ν Emin : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1 / 2)
    (hEmin : 0 < Emin) {ρ : Fin nelx × Fin nely × Fin nelz → ℝ}
    (hρ : Optimization.IsBinaryVec ρ) :
    IsPosDefOnAdmissible (cantileverFixedDofs3D nelx nely nelz)
      (cantileverStiffness3D nelx nely nelz E₀ ν (fun p ↦ ρ p + Emin)) := by
  rw [cantileverStiffness3D_def]
  exact isPosDefOnAdmissible_ersatz_constElem (isSymm_hexQ1ElemStiffness E₀ ν)
    (posSemidef_hexQ1ElemStiffness hE₀ hν_gt hν_lt) hEmin hρ
    (by rw [← cantileverStiffness3D_def]
        exact isPosDefOnAdmissible_cantilever3D hnely hnelz hE₀ hν_gt hν_lt fun _ ↦ zero_lt_one)

/-- Strict positivity of structural compliance for the 3D trilinear hexahedral cantilever beam
(`TOSSE3D`) whenever `1 ≤ nelx`, `1 ≤ nely`, `1 ≤ nelz`, `0 < E₀`, `-1 < ν < 1 / 2`, and
`∀ p, 0 < w p`. -/
theorem structuralCompliance_cantilever3D_pos {nelx nely nelz : ℕ} (hnelx : 1 ≤ nelx)
    (hnely : 1 ≤ nely) (hnelz : 1 ≤ nelz) {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν)
    (hν_lt : ν < 1 / 2) {w : Fin nelx × Fin nely × Fin nelz → ℝ} (hw : ∀ p, 0 < w p) :
    0 < structuralCompliance (cantileverFixedDofs3D nelx nely nelz)
      (cantileverStiffness3D nelx nely nelz E₀ ν w) (cantileverLoad3D nelx nely nelz) :=
  compliance_pos_of_admissible_pair
    (isPosDefOnAdmissible_cantilever3D hnely hnelz hE₀ hν_gt hν_lt hw)
    (exists_admissible_dotProduct_cantileverLoad3D_ne_zero hnelx nely nelz)

/-- Nonvanishing of the 3D cantilever (`TOSSE3D`) equilibrium displacement whenever `1 ≤ nelx`,
`1 ≤ nely`, `1 ≤ nelz`, `0 < E₀`, `-1 < ν < 1 / 2`, and `∀ p, 0 < w p`. -/
theorem equilibriumDisp_cantilever3D_ne_zero {nelx nely nelz : ℕ} (hnelx : 1 ≤ nelx)
    (hnely : 1 ≤ nely) (hnelz : 1 ≤ nelz) {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν)
    (hν_lt : ν < 1 / 2) {w : Fin nelx × Fin nely × Fin nelz → ℝ} (hw : ∀ p, 0 < w p) :
    equilibriumDisp (cantileverFixedDofs3D nelx nely nelz)
      (cantileverStiffness3D nelx nely nelz E₀ ν w) (cantileverLoad3D nelx nely nelz) ≠ 0 :=
  equilibriumDisp_ne_zero_of_compliance_pos
    (structuralCompliance_cantilever3D_pos hnelx hnely hnelz hE₀ hν_gt hν_lt hw)

/-- Adjoint sensitivity derivative of equilibrium discrete potential energy along SIMP density
coordinate `e` for the 3D trilinear hexahedral cantilever beam (`TOSSE3D`). -/
theorem hasDerivAt_cantilever3D_equilibriumPotentialEnergy {nelx nely nelz : ℕ}
    (hnely : 1 ≤ nely) (hnelz : 1 ≤ nelz) {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν)
    (hν_lt : ν < 1 / 2) (p : ℝ) {ρ : Fin nelx × Fin nely × Fin nelz → ℝ} (hρ : ∀ q, 0 < ρ q)
    (e : Fin nelx × Fin nely × Fin nelz) :
    let K_t := fun r : ℝ ↦ simpAssembledStiffness (hexQ1LocalToGlobal3D nelx nely nelz)
      (fun _ ↦ hexQ1ElemStiffness E₀ ν) p (Function.update ρ e r)
    let uStar := equilibriumDisp (cantileverFixedDofs3D nelx nely nelz)
      (simpAssembledStiffness (hexQ1LocalToGlobal3D nelx nely nelz)
        (fun _ ↦ hexQ1ElemStiffness E₀ ν) p ρ)
      (cantileverLoad3D nelx nely nelz)
    HasDerivAt (fun r : ℝ ↦ discretePotentialEnergy (K_t r) (cantileverLoad3D nelx nely nelz)
        (equilibriumDisp (cantileverFixedDofs3D nelx nely nelz) (K_t r)
          (cantileverLoad3D nelx nely nelz)))
      (simpSensitivity p (fun q ↦ elemStrainEnergy (hexQ1ElemStiffness E₀ ν)
        (elemDisp (hexQ1LocalToGlobal3D nelx nely nelz) uStar q)) ρ e) (ρ e) := by
  refine hasDerivAt_potentialEnergy_constElem _ _ _ _ (isSymm_hexQ1ElemStiffness E₀ ν)
    (posSemidef_hexQ1ElemStiffness hE₀ hν_gt hν_lt) p hρ e ?_
  rw [simpAssembledStiffness_def, ← cantileverStiffness3D_def]
  exact isPosDefOnAdmissible_cantilever3D hnely hnelz hE₀ hν_gt hν_lt
    fun q ↦ Real.rpow_pos_of_pos (hρ q) p

/-- Global attainment of a coupled bilevel 0–1 knapsack optimal design for the 3D trilinear
hexahedral cantilever beam (`TOSSE3D`) simultaneously minimizing structural compliance and `-Π_r`
at equilibrium. -/
theorem exists_cantilever3D_bilevelOptimal {nelx nely nelz : ℕ} (hnely : 1 ≤ nely)
    (hnelz : 1 ≤ nelz) {E₀ ν Emin V : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1 / 2)
    (hEmin : 0 < Emin) (hV : 0 ≤ V) :
    let K := fun ρ' : Fin nelx × Fin nely × Fin nelz → ℝ ↦
      cantileverStiffness3D nelx nely nelz E₀ ν (fun p ↦ ρ' p + Emin)
    ∃ ρ : Fin nelx × Fin nely × Fin nelz → ℝ, IsUnitKnapsackFeasible V ρ ∧
      IsBilevelKnapsackOptimal (cantileverFixedDofs3D nelx nely nelz)
        (fun _ ρ' ↦ structuralCompliance (cantileverFixedDofs3D nelx nely nelz) (K ρ')
          (cantileverLoad3D nelx nely nelz))
        (fun _ ↦ 1) V K (cantileverLoad3D nelx nely nelz) ρ
        (equilibriumDisp (cantileverFixedDofs3D nelx nely nelz) (K ρ)
          (cantileverLoad3D nelx nely nelz)) ∧
      IsBilevelKnapsackOptimal (cantileverFixedDofs3D nelx nely nelz)
        (fun u' ρ' ↦ -discretePotentialEnergy (K ρ') (cantileverLoad3D nelx nely nelz) u')
        (fun _ ↦ 1) V K (cantileverLoad3D nelx nely nelz) ρ
        (equilibriumDisp (cantileverFixedDofs3D nelx nely nelz) (K ρ)
          (cantileverLoad3D nelx nely nelz)) :=
  exists_unitBilevelOptimal_aux (cantileverFixedDofs3D nelx nely nelz) _
    (cantileverLoad3D nelx nely nelz) hV
    fun _ hρ' ↦ isPosDefOnAdmissible_cantilever3D_ersatz hnely hnelz hE₀ hν_gt hν_lt hEmin hρ'

/-- End-to-end `TOSSE3D` trajectory guarantees for the 3D trilinear hexahedral cantilever beam:
pure void-solid `{0, 1}` iterates (`lpFractionalityRate = 0` without filtering), stagewise
unit-knapsack feasibility, ersatz coercivity, variational lower-level equilibrium, global
linearized sensitivity maximization, and finite-time target volume attainment. -/
theorem cantilever3D_tosseTrajectory_guarantees (nelx : ℕ) {nely nelz : ℕ} (hnely : 1 ≤ nely)
    (hnelz : 1 ≤ nelz) {E₀ ν Emin volfrac mu : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν)
    (hν_lt : ν < 1 / 2) (hEmin : 0 < Emin) (hVolPos : 0 < volfrac) (hVol1 : volfrac ≤ 1)
    (hMu0 : 0 ≤ mu) (hMu1 : mu < 1) :
    let traj := tosseTrajectory (cantileverFixedDofs3D nelx nely nelz)
      (hexQ1LocalToGlobal3D nelx nely nelz) (fun _ ↦ hexQ1ElemStiffness E₀ ν)
      (cantileverLoad3D nelx nely nelz) Emin volfrac mu
    (∀ k : ℕ, Optimization.IsBinaryVec (traj k) ∧ Optimization.lpFractionalityRate (traj k) = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        IsUnitKnapsackFeasible ((elemCount3D nelx nely nelz : ℝ) * tosseVolFrac volfrac mu k)
          (traj k)) ∧
      (∀ k : ℕ,
        let Kk := cantileverStiffness3D nelx nely nelz E₀ ν (fun p ↦ traj k p + Emin)
        let uStar := equilibriumDisp (cantileverFixedDofs3D nelx nely nelz) Kk
          (cantileverLoad3D nelx nely nelz)
        let c := tosseSensitivity (hexQ1LocalToGlobal3D nelx nely nelz)
          (fun _ ↦ hexQ1ElemStiffness E₀ ν) Emin uStar (traj k)
        IsPosDefOnAdmissible (cantileverFixedDofs3D nelx nely nelz) Kk ∧
          IsMinOn (discretePotentialEnergy Kk (cantileverLoad3D nelx nely nelz))
            (admissibleSubspace (cantileverFixedDofs3D nelx nely nelz) : Set _) uStar ∧
          IsMaxOn (knapsackLinearObj c)
            {ρ' | IsUnitKnapsackFeasible
              ((elemCount3D nelx nely nelz : ℝ) * tosseVolFrac volfrac mu (k + 1)) ρ'}
            (traj (k + 1))) ∧
      (∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀,
        IsUnitKnapsackFeasible ((elemCount3D nelx nely nelz : ℝ) * volfrac) (traj k)) := by
  simpa only [cantileverStiffness3D_def] using
    tosseTrajectory_guarantees_aux (cantileverFixedDofs3D nelx nely nelz)
      (hexQ1LocalToGlobal3D nelx nely nelz) (hexQ1ElemStiffness E₀ ν)
      (cantileverLoad3D nelx nely nelz) (isSymm_hexQ1ElemStiffness E₀ ν)
      (posSemidef_hexQ1ElemStiffness hE₀ hν_gt hν_lt)
      (isPosDefOnAdmissible_cantilever3D hnely hnelz hE₀ hν_gt hν_lt fun _ ↦ zero_lt_one)
      hEmin hVolPos hVol1 hMu0 hMu1 (card_elem3D_cast nelx nely nelz)

/-- Concrete instantiation on the `60 × 20 × 4` 3D cantilever benchmark mesh (`4800` elements,
`19215` nodal DOFs) with target volume fraction `volfrac = 3 / 10`: every `TOSSE3D` iterate is
purely void-solid (`lpFractionalityRate = 0`) and eventually satisfies the exact integer solid
budget `IsUnitKnapsackFeasible 1440`. -/
theorem cantileverFig3_tosse3D_benchmark {E₀ ν Emin mu : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν)
    (hν_lt : ν < 1 / 2) (hEmin : 0 < Emin) (hMu0 : 0 ≤ mu) (hMu1 : mu < 1) :
    let traj := tosseTrajectory (cantileverFixedDofs3D 60 20 4) (hexQ1LocalToGlobal3D 60 20 4)
      (fun _ ↦ hexQ1ElemStiffness E₀ ν) (cantileverLoad3D 60 20 4) Emin (3 / 10) mu
    elemCount3D 60 20 4 = 4800 ∧ dofCount3D 60 20 4 = 19215 ∧
      (∀ k : ℕ, Optimization.IsBinaryVec (traj k) ∧
        Optimization.lpFractionalityRate (traj k) = 0 ∧
        0 < structuralCompliance (cantileverFixedDofs3D 60 20 4)
          (cantileverStiffness3D 60 20 4 E₀ ν (fun p ↦ traj k p + Emin))
          (cantileverLoad3D 60 20 4)) ∧
      (∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀, IsUnitKnapsackFeasible 1440 (traj k)) := by
  intro traj
  have hGuar := cantilever3D_tosseTrajectory_guarantees 60 (by decide : 1 ≤ 20)
    (by decide : 1 ≤ 4) hE₀ hν_gt hν_lt hEmin (volfrac := 3 / 10) (by norm_num) (by norm_num) hMu0
    hMu1
  refine ⟨elemCount3D_cantileverBenchmark, dofCount3D_cantileverBenchmark, fun k ↦ ?_, ?_⟩
  · have hBin := (hGuar.1 k).1
    refine ⟨hBin, (hGuar.1 k).2,
      structuralCompliance_cantilever3D_pos (by decide) (by decide) (by decide) hE₀ hν_gt hν_lt
        fun p ↦ ?_⟩
    have h0 : 0 ≤ traj k p := (hBin.isUnitIntervalVec p).1
    linarith
  · obtain ⟨K₀, hK₀, hTarget⟩ := hGuar.2.2.2
    refine ⟨K₀, hK₀, fun k hk ↦ ?_⟩
    have hFeas := hTarget k hk
    have h1440 : ((4800 : ℕ) : ℝ) * (3 / 10 : ℝ) = 1440 := by norm_num
    rwa [elemCount3D_cantileverBenchmark, h1440] at hFeas

end Cantilever3DSynthesis

/-! ### Non-Degenerate `2 × 1` 2D Cantilever Equilibrium Witness and Sign Counterexample -/

section Cantilever2x1Counterexample

private lemma dotProduct_cantilever2x1_eq_sum {E₀ ν : ℝ} (w u : Fin (dofCount2D 2 1) → ℝ) :
    dotProduct w ((cantileverStiffness2D 2 1 E₀ ν (fun _ ↦ 1)).mulVec u) =
      dotProduct (elemDisp (q1LocalToGlobal2D 2 1) w (0, 0))
        ((q1ElemStiffness E₀ ν).mulVec (elemDisp (q1LocalToGlobal2D 2 1) u (0, 0))) +
      dotProduct (elemDisp (q1LocalToGlobal2D 2 1) w (1, 0))
        ((q1ElemStiffness E₀ ν).mulVec (elemDisp (q1LocalToGlobal2D 2 1) u (1, 0))) := by
  rw [cantileverStiffness2D_def, dotProduct_assembledStiffness_mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, one_mul, one_mul]

/-- **Virtual-Work Strict Strain-Energy Positivity on the `2 × 1` 2D Cantilever Beam**: for any
`0 < E₀` and `-1 < ν < 1`, at the true finite-element equilibrium displacement of the all-solid
`2 × 1` plane-stress $Q_1$ cantilever beam, both the clamped root element `(0, 0)` and the loaded
tip element `(1, 0)` store strictly positive elastic strain energy. -/
theorem forall_elemStrainEnergy_cantilever2x1_pos {E₀ ν : ℝ} (hE₀ : 0 < E₀)
    (hν_gt : -1 < ν) (hν_lt : ν < 1) (p : Fin 2 × Fin 1) :
    0 < elemStrainEnergy (q1ElemStiffness E₀ ν)
      (elemDisp (q1LocalToGlobal2D 2 1)
        (equilibriumDisp (cantileverFixedDofs2D 2 1)
          (cantileverStiffness2D 2 1 E₀ ν (fun _ ↦ 1)) (cantileverLoad2D 2 1)) p) := by
  let fixed := cantileverFixedDofs2D 2 1
  let K := cantileverStiffness2D 2 1 E₀ ν (fun _ ↦ 1)
  let f := cantileverLoad2D 2 1; let Ke := q1ElemStiffness E₀ ν
  let L := q1LocalToGlobal2D 2 1; let uStar := equilibriumDisp fixed K f
  have hPsd : Ke.PosSemidef := posSemidef_q1ElemStiffness hE₀ hν_gt hν_lt
  have hK : IsPosDefOnAdmissible fixed K :=
    isPosDefOnAdmissible_cantilever2D (by decide) hE₀ hν_gt hν_lt fun _ ↦ zero_lt_one
  refine lt_of_le_of_ne (elemStrainEnergy_nonneg hPsd (elemDisp L uStar p)) fun hZero ↦ ?_
  have hKeZero : Ke.mulVec (elemDisp L uStar p) = 0 :=
    (elemStrainEnergy_eq_zero_iff hPsd (elemDisp L uStar p)).mp hZero.symm
  rcases p with ⟨ix, iy⟩; fin_cases iy; fin_cases ix
  · -- Clamped root element `(0, 0)`: test with unit vertical translation of columns `ix ∈ {1, 2}`
    dsimp at hKeZero
    let w : Fin (dofCount2D 2 1) → ℝ :=
      fun g ↦ if g.val < 4 then 0 else if g.val % 2 = 1 then 1 else 0
    have hwMem : w ∈ admissibleSubspace fixed := by
      rw [mem_admissibleSubspace_iff]; intro g hg
      have hlt : g.val < 4 := by simpa using (mem_cantileverFixedDofs2D_iff.mp hg)
      simp [w, hlt]
    have hwStrain1 : elemStrainEnergy Ke (elemDisp L w (1, 0)) = 0 := by
      refine (elemStrainEnergy_q1ElemStiffness_eq_zero_iff hE₀ hν_gt hν_lt
        (elemDisp L w (1, 0))).mpr ⟨0, 1, 0, ?_⟩
      simp only [L, elemDisp_q1LocalToGlobal2D_apply, q1LocalDof2D_def, q1CornerNode2D_def,
        nodeDof2D_val, w]; norm_num
    have hwKe1 : Ke.mulVec (elemDisp L w (1, 0)) = 0 :=
      (elemStrainEnergy_eq_zero_iff hPsd (elemDisp L w (1, 0))).mp hwStrain1
    have hTerm1 : dotProduct (elemDisp L w (1, 0)) (Ke.mulVec (elemDisp L uStar (1, 0))) = 0 := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_q1ElemStiffness E₀ ν).eq, hwKe1,
        zero_dotProduct]
    have hGal := equilibriumDisp_galerkin_eq fixed hK f hwMem
    rw [dotProduct_cantilever2x1_eq_sum] at hGal
    change dotProduct (elemDisp L w (0, 0)) (Ke.mulVec (elemDisp L uStar (0, 0))) +
        dotProduct (elemDisp L w (1, 0)) (Ke.mulVec (elemDisp L uStar (1, 0))) =
      dotProduct w f at hGal
    rw [hKeZero, dotProduct_zero, hTerm1, add_zero] at hGal
    have hLoadVal : (cantileverLoadDof2D 2 1).val = 11 := by
      rw [cantileverLoadDof2D_def, nodeDof2D_val, Fin.val_last, cantileverLoadNodeY_val]; norm_num
    have hRhs : dotProduct w f = -1 := by
      rw [dotProduct, Finset.sum_eq_single (cantileverLoadDof2D 2 1)
        (fun g _ hg ↦ by simp [f, cantileverLoad2D_apply, hg])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [w, f, cantileverLoad2D_apply, hLoadVal]
    linarith
  · -- Loaded tip element `(1, 0)`: test with unit impulse at `cantileverLoadDof2D 2 1`
    dsimp at hKeZero
    let w : Fin (dofCount2D 2 1) → ℝ := fun g ↦ if g = cantileverLoadDof2D 2 1 then 1 else 0
    have hwMem : w ∈ admissibleSubspace fixed := by
      rw [mem_admissibleSubspace_iff]; intro g hg
      have hne : g ≠ cantileverLoadDof2D 2 1 := fun hEq ↦
        cantileverLoadDof2D_notMem_cantileverFixedDofs2D (by decide : 1 ≤ 2) 1 (hEq ▸ hg)
      simp [w, hne]
    have hwDisp0 : elemDisp L w (0, 0) = 0 := by
      ext i; rw [Pi.zero_apply, elemDisp_q1LocalToGlobal2D_apply]
      have hne : q1LocalDof2D 2 1 (0, 0) i ≠ cantileverLoadDof2D 2 1 := by
        intro hEq; have hVal := congrArg Fin.val hEq
        rw [q1LocalDof2D_def, nodeDof2D_val, cantileverLoadDof2D_def, nodeDof2D_val, Fin.val_last,
          cantileverLoadNodeY_val] at hVal
        fin_cases i <;> simp [q1CornerNode2D_def] at hVal
      simp [w, hne]
    have hGal := equilibriumDisp_galerkin_eq fixed hK f hwMem
    rw [dotProduct_cantilever2x1_eq_sum] at hGal
    change dotProduct (elemDisp L w (0, 0)) (Ke.mulVec (elemDisp L uStar (0, 0))) +
        dotProduct (elemDisp L w (1, 0)) (Ke.mulVec (elemDisp L uStar (1, 0))) =
      dotProduct w f at hGal
    rw [hwDisp0, zero_dotProduct, hKeZero, dotProduct_zero, add_zero] at hGal
    have hRhs : dotProduct w f = -1 := by
      rw [dotProduct, Finset.sum_eq_single (cantileverLoadDof2D 2 1)
        (fun g _ hg ↦ by simp [f, cantileverLoad2D_apply, hg])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [w, f, cantileverLoad2D_apply]
    linarith

/-- Equilibrium displacement of the all-solid `2 × 1` 2D plane-stress $Q_1$ cantilever beam at
standard isotropic parameters `E₀ = 1` and `ν = 3 / 10`. -/
noncomputable def cantilever2x1EquilibriumDisp : Fin (dofCount2D 2 1) → ℝ :=
  equilibriumDisp (cantileverFixedDofs2D 2 1)
    (cantileverStiffness2D 2 1 1 (3 / 10) (fun _ ↦ 1)) (cantileverLoad2D 2 1)

theorem cantilever2x1EquilibriumDisp_def :
    cantilever2x1EquilibriumDisp =
      equilibriumDisp (cantileverFixedDofs2D 2 1)
        (cantileverStiffness2D 2 1 1 (3 / 10) (fun _ ↦ 1)) (cantileverLoad2D 2 1) := by rfl

/-- Literal negative quadratic sensitivity vector
`c_e = -quadSensitivity (u*_e^T K_e u*_e) 1 e = -u*_e^T K_e u*_e` on the all-solid `2 × 1` 2D
plane-stress $Q_1$ cantilever beam at `E₀ = 1`, `ν = 3 / 10`. -/
noncomputable def cantilever2x1PrintedSensitivity (p : Fin 2 × Fin 1) : ℝ :=
  -quadSensitivity
    (fun q ↦ elemStrainEnergy (q1ElemStiffness 1 (3 / 10))
      (elemDisp (q1LocalToGlobal2D 2 1) cantilever2x1EquilibriumDisp q)) (fun _ ↦ 1) p

theorem cantilever2x1PrintedSensitivity_def (p : Fin 2 × Fin 1) :
    cantilever2x1PrintedSensitivity p =
      -quadSensitivity
        (fun q ↦ elemStrainEnergy (q1ElemStiffness 1 (3 / 10))
          (elemDisp (q1LocalToGlobal2D 2 1) cantilever2x1EquilibriumDisp q)) (fun _ ↦ 1) p := by rfl

@[simp, grind =]
theorem cantilever2x1PrintedSensitivity_apply (p : Fin 2 × Fin 1) :
    cantilever2x1PrintedSensitivity p =
      -elemStrainEnergy (q1ElemStiffness 1 (3 / 10))
        (elemDisp (q1LocalToGlobal2D 2 1) cantilever2x1EquilibriumDisp p) := by
  rw [cantilever2x1PrintedSensitivity_def, quadSensitivity_apply, one_mul]

/-- Every coordinate of `cantilever2x1PrintedSensitivity` is strictly negative at the true 2D
plane-stress $Q_1$ finite-element equilibrium. -/
theorem cantilever2x1PrintedSensitivity_lt_zero (p : Fin 2 × Fin 1) :
    cantilever2x1PrintedSensitivity p < 0 := by
  rw [cantilever2x1PrintedSensitivity_apply, cantilever2x1EquilibriumDisp_def, neg_lt_zero]
  exact forall_elemStrainEnergy_cantilever2x1_pos zero_lt_one (by norm_num) (by norm_num) p

/-- **Genuine-Carrier Counterexample and Repaired Optimality on the `2 × 1` 2D Cantilever Beam**:
at the true finite-element equilibrium of the all-solid `2 × 1` plane-stress $Q_1$ cantilever beam
(`E₀ = 1`, `ν = 3 / 10`) with literal negative sensitivities `cantilever2x1PrintedSensitivity` and
unit-knapsack budget `V = 1` (`V_perc = 1 / 2` on `n = 2` elements):
1. `cantilever2x1PrintedSensitivity p < 0` holds for every element `p : Fin 2 × Fin 1`;
2. `(0 : Fin 2 × Fin 1 → ℝ)` is the unique global maximizer of
   `knapsackLinearObj cantilever2x1PrintedSensitivity` over `{ρ' | IsUnitKnapsackFeasible 1 ρ'}`;
3. Descending enumerations `Antitone (cantilever2x1PrintedSensitivity ∘ σ)` exist, yet for every
   enumeration `σ : Fin 2 ≃ Fin 2 × Fin 1`, `greedyUnitKnapsackDesign σ 1` has strictly smaller
   `knapsackLinearObj cantilever2x1PrintedSensitivity` value than `0` and is not a maximizer;
4. Descending enumerations `Antitone ((-cantilever2x1PrintedSensitivity) ∘ σPos)` exist, and for
   every such `σPos`, `greedyUnitKnapsackDesign σPos 1` is feasible, globally maximizes
   `knapsackLinearObj (-cantilever2x1PrintedSensitivity)`, and globally minimizes
   `knapsackLinearObj cantilever2x1PrintedSensitivity` over `{ρ' | IsUnitKnapsackFeasible 1 ρ'}`. -/
theorem erratum1_cantilever2x1_printed_biles_counterexample :
    let cLit := cantilever2x1PrintedSensitivity
    (∀ p : Fin 2 × Fin 1, cLit p < 0) ∧
      (IsUnitKnapsackFeasible 1 (0 : Fin 2 × Fin 1 → ℝ) ∧
        ∀ ρ' : Fin 2 × Fin 1 → ℝ, IsUnitKnapsackFeasible 1 ρ' →
          (IsMaxOn (knapsackLinearObj cLit) {ρ'' | IsUnitKnapsackFeasible 1 ρ''} ρ' ↔ ρ' = 0)) ∧
      ((∃ σ : Fin 2 ≃ Fin 2 × Fin 1, Antitone (cLit ∘ σ)) ∧
        ∀ σ : Fin 2 ≃ Fin 2 × Fin 1,
          knapsackLinearObj cLit (greedyUnitKnapsackDesign σ 1) < knapsackLinearObj cLit 0 ∧
            ¬ IsMaxOn (knapsackLinearObj cLit) {ρ' | IsUnitKnapsackFeasible 1 ρ'}
              (greedyUnitKnapsackDesign σ 1)) ∧
      ((∃ σPos : Fin 2 ≃ Fin 2 × Fin 1, Antitone ((-cLit) ∘ σPos)) ∧
        ∀ σPos : Fin 2 ≃ Fin 2 × Fin 1, Antitone ((-cLit) ∘ σPos) →
          IsUnitKnapsackFeasible 1 (greedyUnitKnapsackDesign σPos 1) ∧
            IsMaxOn (knapsackLinearObj (-cLit)) {ρ' | IsUnitKnapsackFeasible 1 ρ'}
              (greedyUnitKnapsackDesign σPos 1) ∧
            IsMinOn (knapsackLinearObj cLit) {ρ' | IsUnitKnapsackFeasible 1 ρ'}
              (greedyUnitKnapsackDesign σPos 1)) := by
  intro cLit
  have hcNeg : ∀ p : Fin 2 × Fin 1, cLit p < 0 := cantilever2x1PrintedSensitivity_lt_zero
  obtain ⟨hFeas0, -, hUniq⟩ := unique_zero_maximizer_of_neg_coeff hcNeg (V := 1) zero_le_one
  have hCard2 : 2 = Fintype.card (Fin 2 × Fin 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hExSort : ∀ w : Fin 2 × Fin 1 → ℝ, ∃ σ : Fin 2 ≃ Fin 2 × Fin 1, Antitone (w ∘ σ) :=
    fun w ↦ ⟨(finCongr hCard2).trans (tosseSortEquiv w), fun _ _ hij ↦
      antitone_comp_tosseSortEquiv w (Fin.le_def.mpr (Fin.le_def.mp hij))⟩
  refine ⟨hcNeg, ⟨hFeas0, fun ρ' hρ' ↦ (hUniq ρ' hρ').2.2⟩, ⟨hExSort cLit, fun σ ↦ ?_⟩,
    ⟨hExSort (-cLit), fun σPos hσPos ↦ ?_⟩⟩
  · have hLt : knapsackLinearObj cLit (greedyUnitKnapsackDesign σ 1) < knapsackLinearObj cLit 0 :=
      greedyUnitKnapsackDesign_lt_zero_of_neg_coeff σ hcNeg (by decide) le_rfl
    refine ⟨hLt, fun hMax ↦ ?_⟩
    have hGe : knapsackLinearObj cLit 0 ≤ knapsackLinearObj cLit (greedyUnitKnapsackDesign σ 1) :=
      isMaxOn_iff.mp hMax 0 hFeas0
    linarith
  · refine ⟨isUnitKnapsackFeasible_greedyUnitKnapsackDesign σPos zero_le_one,
      isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign hσPos
        (fun p ↦ neg_nonneg.mpr (hcNeg p).le) zero_le_one,
      isMinOn_knapsackLinearObj_greedyUnitKnapsackDesign_of_nonpos
        (fun p ↦ (hcNeg p).le) hσPos zero_le_one⟩

end Cantilever2x1Counterexample

end Papers.arxiv_1902_00877
