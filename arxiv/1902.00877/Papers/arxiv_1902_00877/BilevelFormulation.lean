module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vittorio Latorre, "Topology Optimization with Bilevel Knapsack: An Efficient 51 Lines MATLAB Code",
arXiv:1902.00877 (v1), https://arxiv.org/abs/1902.00877v1. Original paper copyright (c) 2019
Vittorio Latorre, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1902_00877.ElasticDiscretization
public import Papers.arxiv_1902_00877.UnitKnapsack

import PaperLib.Optimization.Bilevel.Hypograph
import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bilevel Knapsack Formulation, Adjoint Sensitivity Analysis, and Iterative `TOSSE` Algorithm

This module formalizes the coupled discrete-continuous bilevel formulation, variational equilibrium
and compliance identities, rigorous adjoint sensitivity analysis for SIMP and quadratic densities,
and the iterative `TOSSE` volume-reduction algorithm for Vittorio Latorre, *"Topology Optimization
with Bilevel Knapsack: An Efficient 51 Lines MATLAB Code"*, `arXiv:1902.00877v1`.

## Main declarations

- **Kinematically admissible subspace and reduced free-DOF linear system**:
  `Papers.arxiv_1902_00877.admissibleSubspace`,
  `Papers.arxiv_1902_00877.admissibleEquivFreeDofs`,
  `Papers.arxiv_1902_00877.reducedStiffness`, `Papers.arxiv_1902_00877.reducedLoad`,
  `Papers.arxiv_1902_00877.IsPosDefOnAdmissible`,
  `Papers.arxiv_1902_00877.isPosDefOnAdmissible_iff_posDef_reducedStiffness`,
  `Papers.arxiv_1902_00877.isPosDefOnAdmissible_ersatz`,
  `Papers.arxiv_1902_00877.isPosDefOnAdmissible_ersatz_of_isBinaryVec`.
- **Variational lower-level equilibrium, uniqueness, and Clapeyron compliance**:
  `Papers.arxiv_1902_00877.equilibriumDisp`,
  `Papers.arxiv_1902_00877.equilibriumDisp_mem_admissibleSubspace`,
  `Papers.arxiv_1902_00877.equilibriumDisp_galerkin_eq`,
  `Papers.arxiv_1902_00877.reducedStiffness_mulVec_equilibriumDisp`,
  `Papers.arxiv_1902_00877.discretePotentialEnergy_sub_equilibriumDisp`,
  `Papers.arxiv_1902_00877.isMinOn_discretePotentialEnergy_equilibriumDisp`,
  `Papers.arxiv_1902_00877.bddBelow_image_discretePotentialEnergy_admissibleSubspace`,
  `Papers.arxiv_1902_00877.sInf_discretePotentialEnergy_eq_equilibriumDisp`,
  `Papers.arxiv_1902_00877.isMinOn_discretePotentialEnergy_admissibleSubspace_iff`,
  `Papers.arxiv_1902_00877.admissible_equilibrium_tfae`,
  `Papers.arxiv_1902_00877.structuralCompliance`,
  `Papers.arxiv_1902_00877.structuralCompliance_eq_quad`,
  `Papers.arxiv_1902_00877.structuralCompliance_nonneg`,
  `Papers.arxiv_1902_00877.structuralCompliance_pos_iff`,
  `Papers.arxiv_1902_00877.discretePotentialEnergy_equilibriumDisp_eq_neg_half_compliance`.
- **SIMP and adjoint sensitivity analysis along equilibrium**:
  `Papers.arxiv_1902_00877.simpAssembledStiffness`,
  `Papers.arxiv_1902_00877.simpAssembledStiffness_of_isBinaryVec`,
  `Papers.arxiv_1902_00877.hasDerivAt_discretePotentialEnergy_simpDensity`,
  `Papers.arxiv_1902_00877.hasDerivAt_equilibriumPotentialEnergy_simpDensity`,
  `Papers.arxiv_1902_00877.hasDerivAt_equilibriumPotentialEnergy_quadDensity`,
  `Papers.arxiv_1902_00877.hasDerivAt_structuralCompliance_simpDensity`.
- **Coupled bilevel knapsack formulations and global attainment**:
  `Papers.arxiv_1902_00877.IsBilevelKnapsackOptimal`,
  `Papers.arxiv_1902_00877.exists_isBilevelKnapsackOptimal`,
  `Papers.arxiv_1902_00877.isBilevelKnapsackOptimal_neg_energy_iff_compliance`.
- **Iterative `TOSSE` volume-reduction schedule and trajectory**:
  `Papers.arxiv_1902_00877.tosseVolFrac`, `Papers.arxiv_1902_00877.tosseVolFrac_antitone`,
  `Papers.arxiv_1902_00877.volfrac_le_tosseVolFrac`,
  `Papers.arxiv_1902_00877.tosseVolFrac_eq_max_pow`,
  `Papers.arxiv_1902_00877.tosseVolFrac_nonneg`,
  `Papers.arxiv_1902_00877.exists_tosseVolFrac_eq_volfrac`,
  `Papers.arxiv_1902_00877.tosseSensitivity`,
  `Papers.arxiv_1902_00877.tosseSensitivity_nonneg`, `Papers.arxiv_1902_00877.tosseSortEquiv`,
  `Papers.arxiv_1902_00877.antitone_comp_tosseSortEquiv`,
  `Papers.arxiv_1902_00877.tosseStep`, `Papers.arxiv_1902_00877.tosseTrajectory`,
  `Papers.arxiv_1902_00877.isBinaryVec_tosseTrajectory`,
  `Papers.arxiv_1902_00877.lpFractionalityRate_tosseTrajectory_eq_zero`,
  `Papers.arxiv_1902_00877.isUnitKnapsackFeasible_tosseTrajectory`,
  `Papers.arxiv_1902_00877.isMaxOn_tosseTrajectory`,
  `Papers.arxiv_1902_00877.isUnitKnapsackFeasible_tosseTrajectory_target`,
  `Papers.arxiv_1902_00877.tosseStep_eq_self_iff`,
  `Papers.arxiv_1902_00877.isMaxOn_of_tosseStep_eq_self`.

## Source correspondence

- **Section 2, Eq. (2) (lines 117–128)**:
  `admissibleSubspace`, `IsBilevelKnapsackOptimal`, `exists_isBilevelKnapsackOptimal`,
  `isBilevelKnapsackOptimal_neg_energy_iff_compliance`.
- **Section 2, Eq. (3) (lines 138–140) and Section 3 (line 186)**:
  `admissibleEquivFreeDofs`, `reducedStiffness`, `reducedLoad`, `IsPosDefOnAdmissible`,
  `isPosDefOnAdmissible_iff_posDef_reducedStiffness`, `isPosDefOnAdmissible_ersatz`,
  `equilibriumDisp`, `discretePotentialEnergy_sub_equilibriumDisp`,
  `isMinOn_discretePotentialEnergy_admissibleSubspace_iff`, `structuralCompliance`,
  `discretePotentialEnergy_equilibriumDisp_eq_neg_half_compliance`.
- **Section 2, Eq. (4) & Eq. (5) (lines 146–155)**:
  `simpAssembledStiffness`, `hasDerivAt_discretePotentialEnergy_simpDensity`,
  `hasDerivAt_equilibriumPotentialEnergy_simpDensity`,
  `hasDerivAt_equilibriumPotentialEnergy_quadDensity`,
  `hasDerivAt_structuralCompliance_simpDensity`.
- **Section 2, Eq. (6) and iterative loop (lines 163–175), Section 3 (lines 180–198)**:
  `tosseVolFrac`, `tosseSensitivity`, `tosseStep`, `tosseTrajectory`,
  `isBinaryVec_tosseTrajectory`, `isUnitKnapsackFeasible_tosseTrajectory`,
  `isMaxOn_tosseTrajectory`, `isUnitKnapsackFeasible_tosseTrajectory_target`,
  `tosseStep_eq_self_iff`.

## Formalization Notes

- Section 2, Eq. (2) (line 127) and Eq. (6) (lines 160–169, `arXiv:1902.00877v1`):
  line 127 writes $\Phi(\mathbf{u}, \boldsymbol\rho) = -\Pi_r(\mathbf{v}, \boldsymbol\rho)$ (with
  dummy variable $\mathbf{v}$ instead of $\mathbf{u}$), while Eq. (6) maximizes
  $\sum_e c_e(\mathbf{u})\rho_e$ with $c_e < 0$. Here the repaired minimization of $-\Pi_r$ at
  equilibrium $\mathbf{u}^*(\boldsymbol\rho)$ (equivalently minimizing compliance
  $C(\boldsymbol\rho) = \mathbf{f}^T \mathbf{u}^*(\boldsymbol\rho)$) and the positive ersatz
  sensitivities `tosseSensitivity` matching Section 3 (lines 186–196) are formalized.
-/

public section

namespace Papers.arxiv_1902_00877

open Filter Matrix
open scoped BigOperators Topology

/-! ### Kinematically Admissible Subspace and Reduced Free-DOF Linear System -/

section AdmissibleSubspace

variable {m : ℕ} (fixedDofs : Finset (Fin m))

/-- Kinematically admissible displacement subspace $\mathcal{U}_a \subseteq \mathbb{R}^m$
consisting of displacement vectors vanishing on `fixedDofs`. -/
def admissibleSubspace : Submodule ℝ (Fin m → ℝ) where
  carrier := {v | ∀ i ∈ fixedDofs, v i = 0}
  zero_mem' _ _ := by rfl
  add_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' c {a} ha i hi := by simp [ha i hi]

lemma admissibleSubspace_def :
    (admissibleSubspace fixedDofs : Set (Fin m → ℝ)) = {v | ∀ i ∈ fixedDofs, v i = 0} := by rfl

@[simp, grind =]
lemma mem_admissibleSubspace_iff {v : Fin m → ℝ} :
    v ∈ admissibleSubspace fixedDofs ↔ ∀ i ∈ fixedDofs, v i = 0 := Iff.rfl

/-- Linear isomorphism between `admissibleSubspace fixedDofs` and the free-DOF vector space
`{i : Fin m // i ∉ fixedDofs} → ℝ`, restricting to free coordinates and extending by zero on
`fixedDofs`. -/
noncomputable def admissibleEquivFreeDofs :
    admissibleSubspace fixedDofs ≃ₗ[ℝ] ({i : Fin m // i ∉ fixedDofs} → ℝ) where
  toFun v i := v.1 i.1
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun w := ⟨fun i ↦ @dite ℝ (i ∈ fixedDofs) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun hi ↦ w ⟨i, hi⟩), fun i hi ↦ by simp [hi]⟩
  left_inv v := by
    ext i
    by_cases hi : i ∈ fixedDofs
    · simp [hi, v.2 i hi]
    · simp [hi]
  right_inv w := by
    ext ⟨i, hi⟩
    simp [hi]

@[simp, grind =]
lemma admissibleEquivFreeDofs_apply (v : admissibleSubspace fixedDofs)
    (i : {i : Fin m // i ∉ fixedDofs}) :
    admissibleEquivFreeDofs fixedDofs v i = v.1 i.1 := by rfl

@[simp, grind =]
lemma admissibleEquivFreeDofs_symm_apply (w : {i : Fin m // i ∉ fixedDofs} → ℝ) (i : Fin m) :
    ((admissibleEquivFreeDofs fixedDofs).symm w).1 i =
      @dite ℝ (i ∈ fixedDofs) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun hi ↦ w ⟨i, hi⟩) := by rfl

lemma admissibleEquivFreeDofs_symm_of_notMem (w : {i : Fin m // i ∉ fixedDofs} → ℝ)
    {i : Fin m} (hi : i ∉ fixedDofs) :
    ((admissibleEquivFreeDofs fixedDofs).symm w).1 i = w ⟨i, hi⟩ := by simp [hi]

lemma admissibleEquivFreeDofs_symm_of_mem (w : {i : Fin m // i ∉ fixedDofs} → ℝ)
    {i : Fin m} (hi : i ∈ fixedDofs) :
    ((admissibleEquivFreeDofs fixedDofs).symm w).1 i = 0 := by simp [hi]

/-- Submatrix of global stiffness matrix `K` restricted to free DOFs `{i : Fin m // i ∉ fixedDofs}`.
-/
def reducedStiffness (K : Matrix (Fin m) (Fin m) ℝ) :
    Matrix {i : Fin m // i ∉ fixedDofs} {i : Fin m // i ∉ fixedDofs} ℝ :=
  Matrix.of fun i j ↦ K i.1 j.1

lemma reducedStiffness_def (K : Matrix (Fin m) (Fin m) ℝ) :
    reducedStiffness fixedDofs K = Matrix.of fun i j ↦ K i.1 j.1 := by rfl

@[simp, grind =]
lemma reducedStiffness_apply (K : Matrix (Fin m) (Fin m) ℝ)
    (i j : {i : Fin m // i ∉ fixedDofs}) :
    reducedStiffness fixedDofs K i j = K i.1 j.1 := by rfl

/-- Restriction of global load vector `f` to free DOFs `{i : Fin m // i ∉ fixedDofs}`. -/
def reducedLoad (f : Fin m → ℝ) : {i : Fin m // i ∉ fixedDofs} → ℝ :=
  fun i ↦ f i.1

lemma reducedLoad_def (f : Fin m → ℝ) :
    reducedLoad fixedDofs f = fun i ↦ f i.1 := by rfl

@[simp, grind =]
lemma reducedLoad_apply (f : Fin m → ℝ) (i : {i : Fin m // i ∉ fixedDofs}) :
    reducedLoad fixedDofs f i = f i.1 := by rfl

private lemma sum_subtype_of_mem_admissible (g : Fin m → ℝ)
    (hg : ∀ i ∈ fixedDofs, g i = 0) :
    ∑ i : Fin m, g i = ∑ i : {i : Fin m // i ∉ fixedDofs}, g i.1 := by
  classical
  exact Finset.sum_congr_set {i : Fin m | i ∉ fixedDofs} g (fun i ↦ g i.1) (fun _ _ ↦ rfl)
    fun i hi ↦ hg i (by simpa using hi)

private lemma dotProduct_mulVec_admissible_eq_reduced (K : Matrix (Fin m) (Fin m) ℝ)
    (u v : admissibleSubspace fixedDofs) :
    dotProduct u.1 (K.mulVec v.1) =
      dotProduct (admissibleEquivFreeDofs fixedDofs u)
        ((reducedStiffness fixedDofs K).mulVec (admissibleEquivFreeDofs fixedDofs v)) := by
  simp only [dotProduct, Matrix.mulVec, reducedStiffness_apply, admissibleEquivFreeDofs_apply]
  rw [sum_subtype_of_mem_admissible fixedDofs _ fun i hi ↦ by simp [u.2 i hi]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact sum_subtype_of_mem_admissible fixedDofs _ fun j hj ↦ by simp [v.2 j hj]

private lemma dotProduct_admissible_eq_reduced (w f : Fin m → ℝ)
    (hw : w ∈ admissibleSubspace fixedDofs) :
    dotProduct w f =
      dotProduct (admissibleEquivFreeDofs fixedDofs ⟨w, hw⟩) (reducedLoad fixedDofs f) := by
  simp only [dotProduct, admissibleEquivFreeDofs_apply, reducedLoad_apply]
  exact sum_subtype_of_mem_admissible fixedDofs _ fun i hi ↦ by simp [hw i hi]

/-- Symmetry and strict positivity of quadratic form `u ↦ uᵀ K u` on nonzero vectors in
`admissibleSubspace fixedDofs`. -/
def IsPosDefOnAdmissible (K : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  K.IsSymm ∧ ∀ u ∈ admissibleSubspace fixedDofs, u ≠ 0 → 0 < dotProduct u (K.mulVec u)

lemma isPosDefOnAdmissible_def (K : Matrix (Fin m) (Fin m) ℝ) :
    IsPosDefOnAdmissible fixedDofs K =
      (K.IsSymm ∧ ∀ u ∈ admissibleSubspace fixedDofs, u ≠ 0 →
        0 < dotProduct u (K.mulVec u)) := by rfl

@[simp, grind =]
lemma isPosDefOnAdmissible_iff {K : Matrix (Fin m) (Fin m) ℝ} :
    IsPosDefOnAdmissible fixedDofs K ↔
      K.IsSymm ∧ ∀ u ∈ admissibleSubspace fixedDofs, u ≠ 0 → 0 < dotProduct u (K.mulVec u) :=
  Iff.rfl

/-- `K` is symmetric and positive definite on `admissibleSubspace fixedDofs` if and only if
`K.IsSymm` and the free-DOF reduced stiffness matrix `reducedStiffness fixedDofs K` is positive
definite. -/
theorem isPosDefOnAdmissible_iff_posDef_reducedStiffness (K : Matrix (Fin m) (Fin m) ℝ) :
    IsPosDefOnAdmissible fixedDofs K ↔ K.IsSymm ∧ (reducedStiffness fixedDofs K).PosDef := by
  rw [isPosDefOnAdmissible_iff]
  constructor
  · rintro ⟨hSymm, hPos⟩
    refine ⟨hSymm, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; exact hSymm.apply i.1 j.1
    · let u : admissibleSubspace fixedDofs := (admissibleEquivFreeDofs fixedDofs).symm x
      have huNe : u.1 ≠ 0 := fun hZero ↦ hx <| by
        simpa [u] using congrArg (admissibleEquivFreeDofs fixedDofs) (Subtype.ext hZero : u = 0)
      have hQuad := hPos u.1 u.2 huNe
      rw [dotProduct_mulVec_admissible_eq_reduced fixedDofs K u u] at hQuad
      simpa [u] using hQuad
  · rintro ⟨hSymm, hPosDef⟩
    refine ⟨hSymm, fun u hu huNe ↦ ?_⟩
    let uSub : admissibleSubspace fixedDofs := ⟨u, hu⟩
    have hxNe : admissibleEquivFreeDofs fixedDofs uSub ≠ 0 := fun hZero ↦ huNe <| by
      have hSubZero : uSub = 0 := (admissibleEquivFreeDofs fixedDofs).map_eq_zero_iff.mp hZero
      exact congrArg Subtype.val hSubZero
    have hQuad := hPosDef.dotProduct_mulVec_pos hxNe
    simp only [star_trivial] at hQuad
    rw [← dotProduct_mulVec_admissible_eq_reduced fixedDofs K uSub uSub] at hQuad
    simpa [uSub] using hQuad

/-- **Ersatz positive-offset coercivity**: if the full-solid stiffness matrix
`assembledStiffness L Ke (fun _ ↦ 1)` is positive definite on `admissibleSubspace fixedDofs`, all
element matrices `Ke e` are symmetric and positive semidefinite, `0 < Emin`, and `∀ e, 0 ≤ ρ e`,
then the ersatz-interpolated stiffness matrix `assembledStiffness L Ke (fun e ↦ ρ e + Emin)` is
also positive definite on `admissibleSubspace fixedDofs`. -/
theorem isPosDefOnAdmissible_ersatz {E : Type*} [Fintype E] {dLoc : ℕ}
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    {Emin : ℝ} (hEmin : 0 < Emin) {ρ : E → ℝ} (hρ : ∀ e : E, 0 ≤ ρ e)
    (hKeSymm : ∀ e : E, (Ke e).IsSymm) (hKePsd : ∀ e : E, (Ke e).PosSemidef)
    (hSolid : IsPosDefOnAdmissible fixedDofs (assembledStiffness L Ke (fun _ ↦ 1))) :
    IsPosDefOnAdmissible fixedDofs (assembledStiffness L Ke (fun e ↦ ρ e + Emin)) := by
  rw [isPosDefOnAdmissible_iff] at hSolid ⊢
  refine ⟨isSymm_assembledStiffness L hKeSymm _, fun u hu huNe ↦ ?_⟩
  have hSolidPos : 0 < dotProduct u ((assembledStiffness L Ke (fun _ ↦ 1)).mulVec u) :=
    hSolid.2 u hu huNe
  rw [quad_assembledStiffness_eq_sum] at hSolidPos ⊢
  have hScaled : 0 < Emin * ∑ e : E, (1 : ℝ) * elemStrainEnergy (Ke e) (elemDisp L u e) :=
    mul_pos hEmin hSolidPos
  rw [Finset.mul_sum] at hScaled
  refine lt_of_lt_of_le hScaled (Finset.sum_le_sum fun e _ ↦ ?_)
  have hEn : 0 ≤ elemStrainEnergy (Ke e) (elemDisp L u e) :=
    elemStrainEnergy_nonneg (hKePsd e) (elemDisp L u e)
  have hWeight : Emin * (1 : ℝ) ≤ ρ e + Emin := by linarith [hρ e]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hWeight hEn

/-- Specialization of `isPosDefOnAdmissible_ersatz` to binary density vectors `ρ`. -/
theorem isPosDefOnAdmissible_ersatz_of_isBinaryVec {E : Type*} [Fintype E] {dLoc : ℕ}
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    {Emin : ℝ} (hEmin : 0 < Emin) {ρ : E → ℝ} (hρ : Optimization.IsBinaryVec ρ)
    (hKeSymm : ∀ e : E, (Ke e).IsSymm) (hKePsd : ∀ e : E, (Ke e).PosSemidef)
    (hSolid : IsPosDefOnAdmissible fixedDofs (assembledStiffness L Ke (fun _ ↦ 1))) :
    IsPosDefOnAdmissible fixedDofs (assembledStiffness L Ke (fun e ↦ ρ e + Emin)) :=
  isPosDefOnAdmissible_ersatz fixedDofs L Ke hEmin
    (fun e ↦ (hρ.isUnitIntervalVec e).1) hKeSymm hKePsd hSolid

end AdmissibleSubspace

/-! ### Lower-Level Variational Principle, Unique Equilibrium, and Structural Compliance -/

section EquilibriumAndCompliance

variable {m : ℕ} (fixedDofs : Finset (Fin m))

/-- Canonical lower-level equilibrium displacement vector obtained by solving the reduced free-DOF
linear system `(reducedStiffness fixedDofs K)⁻¹ *ᵥ (reducedLoad fixedDofs f)` and extending by `0`
on `fixedDofs`. -/
noncomputable def equilibriumDisp (K : Matrix (Fin m) (Fin m) ℝ) (f : Fin m → ℝ) : Fin m → ℝ :=
  ((admissibleEquivFreeDofs fixedDofs).symm
    ((reducedStiffness fixedDofs K)⁻¹.mulVec (reducedLoad fixedDofs f))).1

lemma equilibriumDisp_def (K : Matrix (Fin m) (Fin m) ℝ) (f : Fin m → ℝ) :
    equilibriumDisp fixedDofs K f =
      ((admissibleEquivFreeDofs fixedDofs).symm
        ((reducedStiffness fixedDofs K)⁻¹.mulVec (reducedLoad fixedDofs f))).1 := by rfl

/-- `equilibriumDisp fixedDofs K f` lies in `admissibleSubspace fixedDofs`. -/
theorem equilibriumDisp_mem_admissibleSubspace (K : Matrix (Fin m) (Fin m) ℝ) (f : Fin m → ℝ) :
    equilibriumDisp fixedDofs K f ∈ admissibleSubspace fixedDofs :=
  ((admissibleEquivFreeDofs fixedDofs).symm _).2

private lemma dotProduct_mulVec_comm_isSymm {k : ℕ} {K : Matrix (Fin k) (Fin k) ℝ}
    (hK : K.IsSymm) (x y : Fin k → ℝ) : dotProduct x (K.mulVec y) = dotProduct y (K.mulVec x) := by
  calc
    dotProduct x (K.mulVec y) = dotProduct (vecMul x K) y := dotProduct_mulVec x K y
    _ = dotProduct (Kᵀ.mulVec x) y := by rw [← Matrix.mulVec_transpose]
    _ = dotProduct (K.mulVec x) y := by rw [hK.eq]
    _ = dotProduct y (K.mulVec x) := dotProduct_comm _ _

/-- At `equilibriumDisp fixedDofs K f`, the reduced free-DOF system is satisfied whenever
`IsPosDefOnAdmissible fixedDofs K`. -/
theorem reducedStiffness_mulVec_equilibriumDisp {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ) :
    (reducedStiffness fixedDofs K).mulVec
        (admissibleEquivFreeDofs fixedDofs
          ⟨equilibriumDisp fixedDofs K f, equilibriumDisp_mem_admissibleSubspace fixedDofs K f⟩) =
      reducedLoad fixedDofs f := by
  classical
  have hPosRed : (reducedStiffness fixedDofs K).PosDef :=
    ((isPosDefOnAdmissible_iff_posDef_reducedStiffness fixedDofs K).mp hK).2
  have hSub : (⟨equilibriumDisp fixedDofs K f,
      equilibriumDisp_mem_admissibleSubspace fixedDofs K f⟩ :
      admissibleSubspace fixedDofs) =
      (admissibleEquivFreeDofs fixedDofs).symm
        ((reducedStiffness fixedDofs K)⁻¹.mulVec (reducedLoad fixedDofs f)) := by ext i; rfl
  rw [hSub, (admissibleEquivFreeDofs fixedDofs).apply_symm_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((reducedStiffness fixedDofs K).isUnit_iff_isUnit_det.mp
      hPosRed.isUnit), Matrix.one_mulVec]

/-- Galerkin orthogonality / weak equilibrium equation `wᵀ K u* = wᵀ f` for all admissible test
vectors `w ∈ admissibleSubspace fixedDofs`. -/
theorem equilibriumDisp_galerkin_eq {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ)
    {w : Fin m → ℝ} (hw : w ∈ admissibleSubspace fixedDofs) :
    dotProduct w (K.mulVec (equilibriumDisp fixedDofs K f)) = dotProduct w f := by
  let wSub : admissibleSubspace fixedDofs := ⟨w, hw⟩
  let uSub : admissibleSubspace fixedDofs :=
    ⟨equilibriumDisp fixedDofs K f, equilibriumDisp_mem_admissibleSubspace fixedDofs K f⟩
  change dotProduct wSub.1 (K.mulVec uSub.1) = dotProduct w f
  rw [dotProduct_mulVec_admissible_eq_reduced fixedDofs K wSub uSub,
    reducedStiffness_mulVec_equilibriumDisp fixedDofs hK f,
    ← dotProduct_admissible_eq_reduced fixedDofs w f hw]

/-- Exact Pythagorean energy identity for any `v ∈ admissibleSubspace fixedDofs` around
`equilibriumDisp fixedDofs K f`. -/
theorem discretePotentialEnergy_sub_equilibriumDisp {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ)
    {v : Fin m → ℝ} (hv : v ∈ admissibleSubspace fixedDofs) :
    discretePotentialEnergy K f v -
        discretePotentialEnergy K f (equilibriumDisp fixedDofs K f) =
      (1 / 2 : ℝ) * dotProduct (v - equilibriumDisp fixedDofs K f)
        (K.mulVec (v - equilibriumDisp fixedDofs K f)) := by
  have hSymm : K.IsSymm := (isPosDefOnAdmissible_iff fixedDofs).mp hK |>.1
  let uStar := equilibriumDisp fixedDofs K f
  have huMem := equilibriumDisp_mem_admissibleSubspace fixedDofs K f
  have hdMem : v - uStar ∈ admissibleSubspace fixedDofs :=
    (admissibleSubspace fixedDofs).sub_mem hv huMem
  have hGal : dotProduct (v - uStar) (K.mulVec uStar) = dotProduct (v - uStar) f :=
    equilibriumDisp_galerkin_eq fixedDofs hK f hdMem
  have hCross : dotProduct (v - uStar) (K.mulVec uStar) =
      dotProduct uStar (K.mulVec (v - uStar)) :=
    dotProduct_mulVec_comm_isSymm hSymm (v - uStar) uStar
  have hvEq : v = uStar + (v - uStar) := by abel
  rw [discretePotentialEnergy_def, discretePotentialEnergy_def]
  have hQuad : dotProduct (uStar + (v - uStar)) (K.mulVec (uStar + (v - uStar))) =
      dotProduct uStar (K.mulVec uStar) + dotProduct uStar (K.mulVec (v - uStar)) +
        dotProduct (v - uStar) (K.mulVec uStar) +
          dotProduct (v - uStar) (K.mulVec (v - uStar)) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]; ring
  have hLin :
      dotProduct (uStar + (v - uStar)) f = dotProduct uStar f + dotProduct (v - uStar) f :=
    add_dotProduct uStar (v - uStar) f
  conv_lhs => lhs; rw [hvEq, hQuad, hLin]
  rw [hCross] at hGal; linarith

/-- `equilibriumDisp fixedDofs K f` minimizes `discretePotentialEnergy K f` over
`admissibleSubspace fixedDofs`. -/
theorem isMinOn_discretePotentialEnergy_equilibriumDisp {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ) :
    IsMinOn (discretePotentialEnergy K f) (admissibleSubspace fixedDofs : Set (Fin m → ℝ))
      (equilibriumDisp fixedDofs K f) := by
  intro v hv
  change discretePotentialEnergy K f (equilibriumDisp fixedDofs K f) ≤
    discretePotentialEnergy K f v
  have hDiff := discretePotentialEnergy_sub_equilibriumDisp fixedDofs hK f hv
  have hdMem : v - equilibriumDisp fixedDofs K f ∈ admissibleSubspace fixedDofs :=
    (admissibleSubspace fixedDofs).sub_mem hv (equilibriumDisp_mem_admissibleSubspace fixedDofs K f)
  have hQuadNonneg : 0 ≤ dotProduct (v - equilibriumDisp fixedDofs K f)
      (K.mulVec (v - equilibriumDisp fixedDofs K f)) := by
    by_cases hZero : v - equilibriumDisp fixedDofs K f = 0
    · simp [hZero]
    · exact ((isPosDefOnAdmissible_iff fixedDofs).mp hK |>.2 _ hdMem hZero).le
  linarith

/-- Boundedness below of the image of `admissibleSubspace fixedDofs` under
`discretePotentialEnergy K f`. -/
theorem bddBelow_image_discretePotentialEnergy_admissibleSubspace {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ) :
    BddBelow ((discretePotentialEnergy K f) '' (admissibleSubspace fixedDofs : Set (Fin m → ℝ))) :=
  ⟨discretePotentialEnergy K f (equilibriumDisp fixedDofs K f), by
    rintro y ⟨v, hv, rfl⟩
    exact isMinOn_discretePotentialEnergy_equilibriumDisp fixedDofs hK f hv⟩

/-- The infimum of `discretePotentialEnergy K f` on `admissibleSubspace fixedDofs` equals its value
at `equilibriumDisp fixedDofs K f`. -/
theorem sInf_discretePotentialEnergy_eq_equilibriumDisp {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ) :
    sInf ((discretePotentialEnergy K f) '' (admissibleSubspace fixedDofs : Set (Fin m → ℝ))) =
      discretePotentialEnergy K f (equilibriumDisp fixedDofs K f) :=
  le_antisymm
    (csInf_le (bddBelow_image_discretePotentialEnergy_admissibleSubspace fixedDofs hK f)
      ⟨equilibriumDisp fixedDofs K f, equilibriumDisp_mem_admissibleSubspace fixedDofs K f, rfl⟩)
    (le_csInf ⟨_, ⟨0, (admissibleSubspace fixedDofs).zero_mem, rfl⟩⟩ fun _ ⟨_, hv, hy⟩ ↦
      hy ▸ isMinOn_discretePotentialEnergy_equilibriumDisp fixedDofs hK f hv)

/-- Equivalence of four characterizations of the unique admissible equilibrium displacement:
global minimizer of `discretePotentialEnergy K f` on `admissibleSubspace fixedDofs`, equality with
`equilibriumDisp fixedDofs K f`, Galerkin orthogonality, and the reduced free-DOF linear system. -/
theorem isMinOn_discretePotentialEnergy_admissibleSubspace_iff {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ) {v : Fin m → ℝ}
    (hv : v ∈ admissibleSubspace fixedDofs) :
    IsMinOn (discretePotentialEnergy K f) (admissibleSubspace fixedDofs : Set (Fin m → ℝ)) v ↔
      v = equilibriumDisp fixedDofs K f := by
  constructor
  · intro hvMin
    have hLe1 := hvMin (equilibriumDisp_mem_admissibleSubspace fixedDofs K f)
    have hLe2 := isMinOn_discretePotentialEnergy_equilibriumDisp fixedDofs hK f hv
    have hSubZero : discretePotentialEnergy K f v -
        discretePotentialEnergy K f (equilibriumDisp fixedDofs K f) = 0 := by
      change discretePotentialEnergy K f v ≤
        discretePotentialEnergy K f (equilibriumDisp fixedDofs K f) at hLe1
      change discretePotentialEnergy K f (equilibriumDisp fixedDofs K f) ≤
        discretePotentialEnergy K f v at hLe2
      linarith
    rw [discretePotentialEnergy_sub_equilibriumDisp fixedDofs hK f hv] at hSubZero
    have hQuadZero : dotProduct (v - equilibriumDisp fixedDofs K f)
        (K.mulVec (v - equilibriumDisp fixedDofs K f)) = 0 := by linarith
    by_contra hNe
    have hDiffNe : v - equilibriumDisp fixedDofs K f ≠ 0 := sub_ne_zero.mpr hNe
    have hdMem : v - equilibriumDisp fixedDofs K f ∈ admissibleSubspace fixedDofs :=
      (admissibleSubspace fixedDofs).sub_mem hv
        (equilibriumDisp_mem_admissibleSubspace fixedDofs K f)
    have hPos := (isPosDefOnAdmissible_iff fixedDofs).mp hK |>.2 _ hdMem hDiffNe
    linarith
  · intro hEq
    subst hEq
    exact isMinOn_discretePotentialEnergy_equilibriumDisp fixedDofs hK f

/-- Four-way equivalence linking energy minimization, `equilibriumDisp`, Galerkin orthogonality,
and the reduced free-DOF linear system `(reducedStiffness fixedDofs K) *ᵥ u_free = f_free`. -/
theorem admissible_equilibrium_tfae {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ) {v : Fin m → ℝ}
    (hv : v ∈ admissibleSubspace fixedDofs) :
    [IsMinOn (discretePotentialEnergy K f) (admissibleSubspace fixedDofs : Set (Fin m → ℝ)) v,
      v = equilibriumDisp fixedDofs K f,
      ∀ w ∈ admissibleSubspace fixedDofs, dotProduct w (K.mulVec v) = dotProduct w f,
      (reducedStiffness fixedDofs K).mulVec (fun i : {i : Fin m // i ∉ fixedDofs} ↦ v i.1) =
        reducedLoad fixedDofs f].TFAE := by
  tfae_have 1 ↔ 2 := isMinOn_discretePotentialEnergy_admissibleSubspace_iff fixedDofs hK f hv
  tfae_have 2 → 3 := fun hEq w hw ↦ by
    subst hEq
    exact equilibriumDisp_galerkin_eq fixedDofs hK f hw
  tfae_have 3 → 4 := fun hGal ↦ by
    ext i
    let eiSub : admissibleSubspace fixedDofs :=
      (admissibleEquivFreeDofs fixedDofs).symm (Pi.single i (1 : ℝ))
    have hEi := hGal eiSub.1 eiSub.2
    let vSub : admissibleSubspace fixedDofs := ⟨v, hv⟩
    change dotProduct eiSub.1 (K.mulVec vSub.1) = dotProduct eiSub.1 f at hEi
    rw [dotProduct_mulVec_admissible_eq_reduced fixedDofs K eiSub vSub,
      dotProduct_admissible_eq_reduced fixedDofs eiSub.1 f eiSub.2] at hEi
    have hSingle : admissibleEquivFreeDofs fixedDofs eiSub = Pi.single i (1 : ℝ) := by
      simp [eiSub]
    rw [hSingle] at hEi
    have hVFree : admissibleEquivFreeDofs fixedDofs vSub =
        (fun j : {j : Fin m // j ∉ fixedDofs} ↦ v j.1) := by rfl
    rw [hVFree] at hEi
    simpa [reducedLoad_apply] using hEi
  tfae_have 4 → 2 := fun hSys ↦ by
    classical
    have hPosRed : (reducedStiffness fixedDofs K).PosDef :=
      ((isPosDefOnAdmissible_iff_posDef_reducedStiffness fixedDofs K).mp hK).2
    have hEqFree : (fun i : {i : Fin m // i ∉ fixedDofs} ↦ v i.1) =
        (reducedStiffness fixedDofs K)⁻¹.mulVec (reducedLoad fixedDofs f) := by
      calc
        (fun i : {i : Fin m // i ∉ fixedDofs} ↦ v i.1)
            = (1 : Matrix {i : Fin m // i ∉ fixedDofs} {i : Fin m // i ∉ fixedDofs} ℝ).mulVec
                (fun i ↦ v i.1) := by simp
        _ = ((reducedStiffness fixedDofs K)⁻¹ * reducedStiffness fixedDofs K).mulVec
              (fun i ↦ v i.1) := by
            rw [Matrix.nonsing_inv_mul _
              ((reducedStiffness fixedDofs K).isUnit_iff_isUnit_det.mp hPosRed.isUnit)]
        _ = (reducedStiffness fixedDofs K)⁻¹.mulVec (reducedLoad fixedDofs f) := by
            rw [← Matrix.mulVec_mulVec, hSys]
    have hvSub : (⟨v, hv⟩ : admissibleSubspace fixedDofs) =
        (admissibleEquivFreeDofs fixedDofs).symm
          ((reducedStiffness fixedDofs K)⁻¹.mulVec (reducedLoad fixedDofs f)) := by
      apply (admissibleEquivFreeDofs fixedDofs).injective
      rw [(admissibleEquivFreeDofs fixedDofs).apply_symm_apply]
      exact hEqFree
    simpa [equilibriumDisp_def] using congrArg Subtype.val hvSub
  tfae_finish

/-- Structural compliance $C(K, f) = f^T u^*(K, f)$ at the unique equilibrium displacement
`equilibriumDisp fixedDofs K f`. -/
noncomputable def structuralCompliance (K : Matrix (Fin m) (Fin m) ℝ) (f : Fin m → ℝ) : ℝ :=
  dotProduct f (equilibriumDisp fixedDofs K f)

lemma structuralCompliance_def (K : Matrix (Fin m) (Fin m) ℝ) (f : Fin m → ℝ) :
    structuralCompliance fixedDofs K f = dotProduct f (equilibriumDisp fixedDofs K f) := by rfl

/-- Clapeyron work-energy identity: at equilibrium, `structuralCompliance fixedDofs K f` equals
the quadratic strain energy `(u*)ᵀ K u*`. -/
theorem structuralCompliance_eq_quad {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ) :
    structuralCompliance fixedDofs K f =
      dotProduct (equilibriumDisp fixedDofs K f) (K.mulVec (equilibriumDisp fixedDofs K f)) := by
  rw [structuralCompliance_def, dotProduct_comm,
    equilibriumDisp_galerkin_eq fixedDofs hK f
      (equilibriumDisp_mem_admissibleSubspace fixedDofs K f)]

/-- Structural compliance is nonnegative whenever `IsPosDefOnAdmissible fixedDofs K`. -/
theorem structuralCompliance_nonneg {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ) :
    0 ≤ structuralCompliance fixedDofs K f := by
  rw [structuralCompliance_eq_quad fixedDofs hK f]
  by_cases hZero : equilibriumDisp fixedDofs K f = 0
  · simp [hZero]
  · exact ((isPosDefOnAdmissible_iff fixedDofs).mp hK |>.2 _
      (equilibriumDisp_mem_admissibleSubspace fixedDofs K f) hZero).le

/-- Structural compliance is strictly positive if and only if some kinematically admissible
displacement does nonzero virtual work against `f`. -/
theorem structuralCompliance_pos_iff {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ) :
    0 < structuralCompliance fixedDofs K f ↔
      ∃ w ∈ admissibleSubspace fixedDofs, dotProduct w f ≠ 0 := by
  constructor
  · intro hPos
    refine ⟨equilibriumDisp fixedDofs K f, equilibriumDisp_mem_admissibleSubspace fixedDofs K f, ?_⟩
    rw [dotProduct_comm]
    exact hPos.ne'
  · rintro ⟨w, hw, hwNe⟩
    have huNe : equilibriumDisp fixedDofs K f ≠ 0 := fun hZero ↦ hwNe <| by
      rw [← equilibriumDisp_galerkin_eq fixedDofs hK f hw, hZero, Matrix.mulVec_zero,
        dotProduct_zero]
    rw [structuralCompliance_eq_quad fixedDofs hK f]
    exact (isPosDefOnAdmissible_iff fixedDofs).mp hK |>.2 _
      (equilibriumDisp_mem_admissibleSubspace fixedDofs K f) huNe

/-- Clapeyron equilibrium potential energy identity:
`discretePotentialEnergy K f (equilibriumDisp fixedDofs K f) = -(1 / 2) * structuralCompliance`.
Consequently, minimizing `-Π_r(u*(ρ), ρ)` equals minimizing `(1 / 2) * C(ρ)`. -/
theorem discretePotentialEnergy_equilibriumDisp_eq_neg_half_compliance
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : IsPosDefOnAdmissible fixedDofs K) (f : Fin m → ℝ) :
    discretePotentialEnergy K f (equilibriumDisp fixedDofs K f) =
      -(1 / 2 : ℝ) * structuralCompliance fixedDofs K f := by
  rw [discretePotentialEnergy_def, ← structuralCompliance_eq_quad fixedDofs hK f,
    structuralCompliance_def, dotProduct_comm (equilibriumDisp fixedDofs K f) f]
  ring

end EquilibriumAndCompliance

/-! ### SIMP Stiffness and Full Adjoint Sensitivity Analysis Along Equilibrium -/

section AdjointSensitivity

variable {E : Type*} [Fintype E] {dLoc m : ℕ}

/-- SIMP-penalized assembled global stiffness matrix $K_{\mathrm{SIMP}}(\rho) = K(\rho^p)$ with
element stiffness factors $(\rho_e)^p$. -/
noncomputable def simpAssembledStiffness (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (p : ℝ) (ρ : E → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  assembledStiffness L Ke (fun e ↦ (ρ e) ^ p)

lemma simpAssembledStiffness_def (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (p : ℝ) (ρ : E → ℝ) :
    simpAssembledStiffness L Ke p ρ = assembledStiffness L Ke (fun e ↦ (ρ e) ^ p) := by rfl

/-- On any binary design `ρ` and positive exponent `0 < p`, `simpAssembledStiffness L Ke p ρ`
coincides with `assembledStiffness L Ke ρ`. -/
theorem simpAssembledStiffness_of_isBinaryVec (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) {p : ℝ} (hp : 0 < p) {ρ : E → ℝ}
    (hρ : Optimization.IsBinaryVec ρ) :
    simpAssembledStiffness L Ke p ρ = assembledStiffness L Ke ρ := by
  rw [simpAssembledStiffness_def]
  congr 1
  ext e
  exact rpow_eq_self_of_isBinary (Optimization.isBinaryVec_iff.mp hρ e) hp

/-- Partial derivative of `discretePotentialEnergy (simpAssembledStiffness L Ke p ρ) f u` with
respect to a single density coordinate `ρ e` while holding the displacement `u` fixed. -/
theorem hasDerivAt_discretePotentialEnergy_simpDensity [DecidableEq E]
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f u : Fin m → ℝ) {p : ℝ} {ρ : E → ℝ} {e : E} (hpe : ρ e ≠ 0 ∨ 1 ≤ p) :
    HasDerivAt
      (fun r : ℝ ↦ discretePotentialEnergy (simpAssembledStiffness L Ke p (Function.update ρ e r))
        f u)
      (simpSensitivity p (fun e' ↦ elemStrainEnergy (Ke e') (elemDisp L u e')) ρ e) (ρ e) := by
  have heq : (fun r : ℝ ↦
      discretePotentialEnergy (simpAssembledStiffness L Ke p (Function.update ρ e r)) f u) =
      fun r : ℝ ↦ (1 / 2 : ℝ) * (r ^ p * elemStrainEnergy (Ke e) (elemDisp L u e) +
        ∑ e' ∈ Finset.univ.erase e,
          (ρ e') ^ p * elemStrainEnergy (Ke e') (elemDisp L u e')) - dotProduct u f := by
    ext r
    rw [discretePotentialEnergy_def, simpAssembledStiffness_def, quad_assembledStiffness_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self]
    congr 3
    exact Finset.sum_congr rfl fun e' he' ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp he').1]
  rw [heq]
  have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ p) (p * (ρ e) ^ (p - 1)) (ρ e) :=
    Real.hasDerivAt_rpow_const hpe
  have h1 := ((hrpow.mul_const (elemStrainEnergy (Ke e) (elemDisp L u e))).add_const
    (∑ e' ∈ Finset.univ.erase e, (ρ e') ^ p * elemStrainEnergy (Ke e') (elemDisp L u e')))
  convert (h1.const_mul (1 / 2 : ℝ)).sub_const (dotProduct u f) using 1
  rw [simpSensitivity_apply]; ring

private lemma isPosDefOnAdmissible_simpAssembledStiffness_of_pos (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (hKeSymm : ∀ e', (Ke e').IsSymm) (hKePsd : ∀ e', (Ke e').PosSemidef)
    {p : ℝ} {ρ₁ ρ₂ : E → ℝ} (hc : ∃ c > 0, ∀ e', c * (ρ₁ e') ^ p ≤ (ρ₂ e') ^ p)
    (hPos₁ : IsPosDefOnAdmissible fixedDofs (simpAssembledStiffness L Ke p ρ₁)) :
    IsPosDefOnAdmissible fixedDofs (simpAssembledStiffness L Ke p ρ₂) := by
  rcases hc with ⟨c, hcPos, hcBound⟩
  rw [isPosDefOnAdmissible_iff] at hPos₁ ⊢
  refine ⟨by rw [simpAssembledStiffness_def]; exact isSymm_assembledStiffness L hKeSymm _,
    fun w hw hwNe ↦ ?_⟩
  have hScaled : 0 < c * dotProduct w ((simpAssembledStiffness L Ke p ρ₁).mulVec w) :=
    mul_pos hcPos (hPos₁.2 w hw hwNe)
  rw [simpAssembledStiffness_def, quad_assembledStiffness_eq_sum, Finset.mul_sum] at hScaled
  rw [simpAssembledStiffness_def, quad_assembledStiffness_eq_sum]
  refine lt_of_lt_of_le hScaled (Finset.sum_le_sum fun e' _ ↦ ?_)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hcBound e')
    (elemStrainEnergy_nonneg (hKePsd e') (elemDisp L w e'))

private lemma isPosDefOnAdmissible_simpAssembledStiffness_update_half [DecidableEq E]
    (fixedDofs : Finset (Fin m)) (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) {p : ℝ} {ρ : E → ℝ} {e : E}
    (hKeSymm : ∀ e', (Ke e').IsSymm) (hKePsd : ∀ e', (Ke e').PosSemidef)
    (hρNonneg : ∀ e', 0 ≤ ρ e')
    (hPos : IsPosDefOnAdmissible fixedDofs (simpAssembledStiffness L Ke p ρ))
    {r : ℝ} (hrHalf : (1 / 2 : ℝ) * (ρ e) ^ p ≤ r ^ p) :
    IsPosDefOnAdmissible fixedDofs (simpAssembledStiffness L Ke p (Function.update ρ e r)) := by
  refine isPosDefOnAdmissible_simpAssembledStiffness_of_pos fixedDofs L Ke hKeSymm hKePsd
    ⟨1 / 2, by norm_num, fun e' ↦ ?_⟩ hPos
  by_cases he' : e' = e
  · subst he'; simpa [Function.update_self] using hrHalf
  · rw [Function.update_of_ne he']
    have hnn : 0 ≤ (ρ e') ^ p := Real.rpow_nonneg (hρNonneg e') p
    linarith

private lemma eventually_half_rpow_le (p x : ℝ) (hx : 0 < x) :
    ∀ᶠ r in 𝓝 x, 0 < r ∧ (1 / 2 : ℝ) * x ^ p ≤ r ^ p := by
  have hContRpow : ContinuousAt (fun r : ℝ ↦ r ^ p) x :=
    Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')
  have hPowPos : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hHalfLt : (1 / 2 : ℝ) * x ^ p < x ^ p := by linarith
  exact (lt_mem_nhds hx).and (hContRpow.eventually_mem (Ici_mem_nhds hHalfLt))

private lemma dotProduct_simpAssembledStiffness_update_sub [DecidableEq E]
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (p : ℝ) (ρ : E → ℝ) (e : E) (r : ℝ) (u v : Fin m → ℝ) :
    dotProduct u ((simpAssembledStiffness L Ke p (Function.update ρ e r)).mulVec v) -
        dotProduct u ((simpAssembledStiffness L Ke p (Function.update ρ e (ρ e))).mulVec v) =
      (r ^ p - (ρ e) ^ p) * dotProduct (elemDisp L u e) ((Ke e).mulVec (elemDisp L v e)) := by
  simp only [simpAssembledStiffness_def, dotProduct_assembledStiffness_mulVec,
    ← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single e (fun e' _ he' ↦ ?_) fun hMem ↦
    absurd (Finset.mem_univ e) hMem).trans (by simp [Function.update_self]; ring)
  rw [Function.update_of_ne he', Function.update_of_ne he', sub_self]

private lemma elemDisp_norm_sq_le_C {m : ℕ} {dLoc : ℕ} (L0 : Matrix (Fin dLoc) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    dotProduct (L0.mulVec v) (L0.mulVec v) ≤
      (∑ a : Fin dLoc, ∑ b : Fin m, (L0 a b) ^ 2) * dotProduct v v := by
  simp only [dotProduct, Matrix.mulVec]
  calc
    ∑ a : Fin dLoc, (∑ b : Fin m, L0 a b * v b) * ∑ b : Fin m, L0 a b * v b
        = ∑ a : Fin dLoc, (∑ b : Fin m, L0 a b * v b) ^ 2 :=
          Finset.sum_congr rfl fun a _ ↦ (sq _).symm
    _ ≤ ∑ a : Fin dLoc, (∑ b : Fin m, (L0 a b) ^ 2) * ∑ b : Fin m, v b * v b := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ L0 a b) v
    _ = (∑ a : Fin dLoc, ∑ b : Fin m, (L0 a b) ^ 2) * ∑ b : Fin m, v b * v b :=
          (Finset.sum_mul Finset.univ _ _).symm

private lemma norm_sub_equilibrium_tendsto_zero [DecidableEq E]
    (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) {p : ℝ} {ρ : E → ℝ} {e : E}
    (hKeSymm : ∀ e', (Ke e').IsSymm) (hKePsd : ∀ e', (Ke e').PosSemidef)
    (hρNonneg : ∀ e', 0 ≤ ρ e') (hρePos : 0 < ρ e)
    (hPos : IsPosDefOnAdmissible fixedDofs (simpAssembledStiffness L Ke p ρ)) :
    let K_t : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦
      simpAssembledStiffness L Ke p (Function.update ρ e r)
    let uStar := equilibriumDisp fixedDofs (K_t (ρ e)) f
    Tendsto (fun r ↦ equilibriumDisp fixedDofs (K_t r) f) (𝓝 (ρ e)) (𝓝 uStar) := by
  classical
  intro K_t uStar
  have hKeq : K_t (ρ e) = simpAssembledStiffness L Ke p ρ := by
    simp [K_t, Function.update_eq_self]
  have hPos0 : IsPosDefOnAdmissible fixedDofs (K_t (ρ e)) := hKeq ▸ hPos
  have hPosRed0 : (reducedStiffness fixedDofs (K_t (ρ e))).PosDef :=
    ((isPosDefOnAdmissible_iff_posDef_reducedStiffness fixedDofs (K_t (ρ e))).mp hPos0).2
  obtain ⟨μ, hμPos, hRayleigh⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hPosRed0
  have hCoercive0 : ∀ w ∈ admissibleSubspace fixedDofs,
      μ * dotProduct w w ≤ dotProduct w ((K_t (ρ e)).mulVec w) := fun w hw ↦ by
    let wSub : admissibleSubspace fixedDofs := ⟨w, hw⟩
    have hDotEq : dotProduct w w =
        dotProduct (admissibleEquivFreeDofs fixedDofs wSub)
          (admissibleEquivFreeDofs fixedDofs wSub) := by
      have hId := dotProduct_admissible_eq_reduced fixedDofs w w hw
      have hEqLoad : reducedLoad fixedDofs w = admissibleEquivFreeDofs fixedDofs wSub := by rfl
      rw [hEqLoad] at hId
      exact hId
    rw [hDotEq]
    change μ * dotProduct (admissibleEquivFreeDofs fixedDofs wSub)
        (admissibleEquivFreeDofs fixedDofs wSub) ≤
      dotProduct wSub.1 ((K_t (ρ e)).mulVec wSub.1)
    rw [dotProduct_mulVec_admissible_eq_reduced fixedDofs (K_t (ρ e)) wSub wSub]
    exact hRayleigh (admissibleEquivFreeDofs fixedDofs wSub)
  have hContRpow : ContinuousAt (fun r : ℝ ↦ r ^ p) (ρ e) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hρePos.ne'))
  have hEvPos := eventually_half_rpow_le p (ρ e) hρePos
  let CL : ℝ := ∑ a : Fin dLoc, ∑ b : Fin m, (L e a b) ^ 2
  let KuStar : ℝ := Real.sqrt (dotProduct ((Ke e).mulVec (elemDisp L uStar e))
    ((Ke e).mulVec (elemDisp L uStar e)))
  have hCauchyKe : ∀ v : Fin m → ℝ,
      |dotProduct (elemDisp L v e) ((Ke e).mulVec (elemDisp L uStar e))| ≤
        Real.sqrt (CL * dotProduct v v) * KuStar := fun v ↦ by
    have h1 : (dotProduct (elemDisp L v e) ((Ke e).mulVec (elemDisp L uStar e))) ^ 2 ≤
        dotProduct (elemDisp L v e) (elemDisp L v e) *
          dotProduct ((Ke e).mulVec (elemDisp L uStar e))
            ((Ke e).mulVec (elemDisp L uStar e)) := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (elemDisp L v e) ((Ke e).mulVec (elemDisp L uStar e))
    have h2 : dotProduct (elemDisp L v e) (elemDisp L v e) ≤ CL * dotProduct v v := by
      rw [elemDisp_def]
      exact elemDisp_norm_sq_le_C (L e) v
    have h3 : 0 ≤ dotProduct ((Ke e).mulVec (elemDisp L uStar e))
        ((Ke e).mulVec (elemDisp L uStar e)) := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have h4 : (dotProduct (elemDisp L v e) ((Ke e).mulVec (elemDisp L uStar e))) ^ 2 ≤
        (CL * dotProduct v v) * (KuStar ^ 2) := by
      have hSqK : KuStar ^ 2 = dotProduct ((Ke e).mulVec (elemDisp L uStar e))
          ((Ke e).mulVec (elemDisp L uStar e)) := Real.sq_sqrt h3
      rw [hSqK]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 h3)
    have hCLvNonneg : 0 ≤ CL * dotProduct v v := mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hKuNonneg : 0 ≤ KuStar := Real.sqrt_nonneg _
    rw [← Real.sqrt_sq_eq_abs]
    calc
      Real.sqrt ((dotProduct (elemDisp L v e) ((Ke e).mulVec (elemDisp L uStar e))) ^ 2)
          ≤ Real.sqrt ((CL * dotProduct v v) * (KuStar ^ 2)) := Real.sqrt_le_sqrt h4
      _ = Real.sqrt (CL * dotProduct v v) * Real.sqrt (KuStar ^ 2) :=
          Real.sqrt_mul hCLvNonneg (KuStar ^ 2)
      _ = Real.sqrt (CL * dotProduct v v) * KuStar := by rw [Real.sqrt_sq hKuNonneg]
  have hTendstoZero : Tendsto (fun r ↦ dotProduct (equilibriumDisp fixedDofs (K_t r) f - uStar)
      (equilibriumDisp fixedDofs (K_t r) f - uStar)) (𝓝 (ρ e)) (𝓝 0) := by
    have hBound : ∀ᶠ r in 𝓝 (ρ e),
        0 ≤ dotProduct (equilibriumDisp fixedDofs (K_t r) f - uStar)
            (equilibriumDisp fixedDofs (K_t r) f - uStar) ∧
        dotProduct (equilibriumDisp fixedDofs (K_t r) f - uStar)
            (equilibriumDisp fixedDofs (K_t r) f - uStar) ≤
          (4 / μ ^ 2) * CL * KuStar ^ 2 * (r ^ p - (ρ e) ^ p) ^ 2 := by
      filter_upwards [hEvPos] with r ⟨_, hrHalf⟩
      refine ⟨Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _, ?_⟩
      have hPosR : IsPosDefOnAdmissible fixedDofs (K_t r) :=
        isPosDefOnAdmissible_simpAssembledStiffness_update_half fixedDofs L Ke hKeSymm hKePsd
          hρNonneg hPos hrHalf
      let uR := equilibriumDisp fixedDofs (K_t r) f
      let δ := uR - uStar
      have huRMem : uR ∈ admissibleSubspace fixedDofs :=
        equilibriumDisp_mem_admissibleSubspace fixedDofs (K_t r) f
      have huStarMem : uStar ∈ admissibleSubspace fixedDofs :=
        equilibriumDisp_mem_admissibleSubspace fixedDofs (K_t (ρ e)) f
      have hδMem : δ ∈ admissibleSubspace fixedDofs :=
        (admissibleSubspace fixedDofs).sub_mem huRMem huStarMem
      have hGalR := equilibriumDisp_galerkin_eq fixedDofs hPosR f hδMem
      have hGal0 := equilibriumDisp_galerkin_eq fixedDofs hPos0 f hδMem
      have hDiffK : dotProduct δ ((K_t r).mulVec uR) - dotProduct δ ((K_t (ρ e)).mulVec uStar) =
          0 := by linarith
      have hDecomp : dotProduct δ ((K_t r).mulVec δ) =
          -(r ^ p - (ρ e) ^ p) *
            dotProduct (elemDisp L δ e) ((Ke e).mulVec (elemDisp L uStar e)) := by
        have hSub : dotProduct δ ((K_t r).mulVec δ) =
            dotProduct δ ((K_t r).mulVec uR) - dotProduct δ ((K_t r).mulVec uStar) := by
          change dotProduct δ ((K_t r).mulVec (uR - uStar)) = _
          rw [Matrix.mulVec_sub, dotProduct_sub]
        have hKDiff := dotProduct_simpAssembledStiffness_update_sub L Ke p ρ e r δ uStar
        linarith
      have hLower : (1 / 2 : ℝ) * μ * dotProduct δ δ ≤ dotProduct δ ((K_t r).mulVec δ) := by
        have hLower0 : (1 / 2 : ℝ) * dotProduct δ ((K_t (ρ e)).mulVec δ) ≤
            dotProduct δ ((K_t r).mulVec δ) := by
          simp only [K_t, simpAssembledStiffness_def, quad_assembledStiffness_eq_sum,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun e' _ ↦ ?_
          have hEn : 0 ≤ elemStrainEnergy (Ke e') (elemDisp L δ e') :=
            elemStrainEnergy_nonneg (hKePsd e') (elemDisp L δ e')
          have hw : (1 / 2 : ℝ) * (Function.update ρ e (ρ e) e') ^ p ≤
              (Function.update ρ e r e') ^ p := by
            by_cases he' : e' = e
            · subst he'; simpa [Function.update_self] using hrHalf
            · simp only [Function.update_of_ne he']
              have hnn : 0 ≤ (ρ e') ^ p := Real.rpow_nonneg (hρNonneg e') p
              linarith
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hw hEn
        have hCoerc := hCoercive0 δ hδMem
        linarith
      have hUpper : dotProduct δ ((K_t r).mulVec δ) ≤
          |r ^ p - (ρ e) ^ p| * (Real.sqrt (CL * dotProduct δ δ) * KuStar) := by
        rw [hDecomp]
        calc
          -(r ^ p - (ρ e) ^ p) * dotProduct (elemDisp L δ e) ((Ke e).mulVec (elemDisp L uStar e))
              ≤ |-(r ^ p - (ρ e) ^ p) *
                  dotProduct (elemDisp L δ e) ((Ke e).mulVec (elemDisp L uStar e))| :=
                le_abs_self _
          _ = |r ^ p - (ρ e) ^ p| *
                |dotProduct (elemDisp L δ e) ((Ke e).mulVec (elemDisp L uStar e))| := by
                rw [abs_mul, abs_neg]
          _ ≤ |r ^ p - (ρ e) ^ p| * (Real.sqrt (CL * dotProduct δ δ) * KuStar) :=
                mul_le_mul_of_nonneg_left (hCauchyKe δ) (abs_nonneg _)
      have hIneq : (1 / 2 : ℝ) * μ * dotProduct δ δ ≤
          |r ^ p - (ρ e) ^ p| * (Real.sqrt (CL * dotProduct δ δ) * KuStar) :=
        hLower.trans hUpper
      by_cases hδZero : dotProduct δ δ = 0
      · rw [hδZero]
        positivity
      · have hδNonneg : 0 ≤ dotProduct δ δ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have hδPos : 0 < dotProduct δ δ := lt_of_le_of_ne hδNonneg (Ne.symm hδZero)
        have hSqrtPos : 0 < Real.sqrt (dotProduct δ δ) := Real.sqrt_pos.mpr hδPos
        have hCLNonneg : 0 ≤ CL :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hSplitSqrt : Real.sqrt (CL * dotProduct δ δ) =
            Real.sqrt CL * Real.sqrt (dotProduct δ δ) := Real.sqrt_mul hCLNonneg _
        have hIneq2 :
            (1 / 2 : ℝ) * μ * (Real.sqrt (dotProduct δ δ) * Real.sqrt (dotProduct δ δ)) ≤
              (|r ^ p - (ρ e) ^ p| * Real.sqrt CL * KuStar) * Real.sqrt (dotProduct δ δ) := by
          calc
            (1 / 2 : ℝ) * μ * (Real.sqrt (dotProduct δ δ) * Real.sqrt (dotProduct δ δ))
                = (1 / 2 : ℝ) * μ * dotProduct δ δ := by
                  rw [Real.mul_self_sqrt hδNonneg]
            _ ≤ |r ^ p - (ρ e) ^ p| * (Real.sqrt (CL * dotProduct δ δ) * KuStar) := hIneq
            _ = (|r ^ p - (ρ e) ^ p| * Real.sqrt CL * KuStar) * Real.sqrt (dotProduct δ δ) := by
                  rw [hSplitSqrt]; ring
        have hDiv : (1 / 2 : ℝ) * μ * Real.sqrt (dotProduct δ δ) ≤
            |r ^ p - (ρ e) ^ p| * Real.sqrt CL * KuStar :=
          le_of_mul_le_mul_right (by simpa [mul_assoc] using hIneq2) hSqrtPos
        have hNormBound : Real.sqrt (dotProduct δ δ) ≤
            (2 / μ) * |r ^ p - (ρ e) ^ p| * Real.sqrt CL * KuStar := by
          have hMul : (1 / 2 : ℝ) * μ * Real.sqrt (dotProduct δ δ) * (2 / μ) ≤
              |r ^ p - (ρ e) ^ p| * Real.sqrt CL * KuStar * (2 / μ) :=
            mul_le_mul_of_nonneg_right hDiv (by positivity)
          have hEqL : (1 / 2 : ℝ) * μ * Real.sqrt (dotProduct δ δ) * (2 / μ) =
              Real.sqrt (dotProduct δ δ) := by
            field_simp [hμPos.ne']
          linarith
        have hSqBound : (Real.sqrt (dotProduct δ δ)) ^ 2 ≤
            ((2 / μ) * |r ^ p - (ρ e) ^ p| * Real.sqrt CL * KuStar) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hNormBound 2
        rw [Real.sq_sqrt hδNonneg] at hSqBound
        have hSqRhs : ((2 / μ) * |r ^ p - (ρ e) ^ p| * Real.sqrt CL * KuStar) ^ 2 =
            (4 / μ ^ 2) * CL * KuStar ^ 2 * (r ^ p - (ρ e) ^ p) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCLNonneg, sq_abs]
          ring
        linarith
    have hLimRhs : Tendsto (fun r : ℝ ↦ (4 / μ ^ 2) * CL * KuStar ^ 2 * (r ^ p - (ρ e) ^ p) ^ 2)
        (𝓝 (ρ e)) (𝓝 0) := by
      have hSub : Tendsto (fun r : ℝ ↦ r ^ p - (ρ e) ^ p) (𝓝 (ρ e)) (𝓝 ((ρ e) ^ p - (ρ e) ^ p)) :=
        hContRpow.tendsto.sub tendsto_const_nhds
      rw [sub_self] at hSub
      have hSq := hSub.pow 2
      rw [zero_pow (by decide)] at hSq
      simpa using hSq.const_mul ((4 / μ ^ 2) * CL * KuStar ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimRhs
      (hBound.mono fun _ h ↦ h.1) (hBound.mono fun _ h ↦ h.2)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hLe : ∀ r : ℝ, ‖equilibriumDisp fixedDofs (K_t r) f i - uStar i‖ ≤
      Real.sqrt (dotProduct (equilibriumDisp fixedDofs (K_t r) f - uStar)
        (equilibriumDisp fixedDofs (K_t r) f - uStar)) := fun r ↦ by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simpa [dotProduct, sq] using Finset.single_le_sum
      (f := fun j : Fin m ↦ (equilibriumDisp fixedDofs (K_t r) f j - uStar j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hLimSqrt : Tendsto (fun r ↦ Real.sqrt
      (dotProduct (equilibriumDisp fixedDofs (K_t r) f - uStar)
        (equilibriumDisp fixedDofs (K_t r) f - uStar))) (𝓝 (ρ e)) (𝓝 0) := by
    simpa using hTendstoZero.sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimSqrt
    (fun r ↦ norm_nonneg _) hLe

/-- **True Adjoint / Envelope Derivative Along Equilibrium**: for SIMP-assembled stiffness
`K(ρ) = simpAssembledStiffness L Ke p ρ`, differentiating `r ↦ Π_r(u*(ρ[e := r]), ρ[e := r])` at
`ρ e` (including the implicit dependence of `u*` on `r`) produces the exact sensitivity
`(1 / 2) * p * (ρ e) ^ (p - 1) * (u*_e)ᵀ K_e u*_e`, matching Eq. (4) without
requiring differentiation of `u*(r)`. -/
theorem hasDerivAt_equilibriumPotentialEnergy_simpDensity [DecidableEq E]
    (fixedDofs : Finset (Fin m)) (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (f : Fin m → ℝ) {p : ℝ} {ρ : E → ℝ} {e : E}
    (hKeSymm : ∀ e', (Ke e').IsSymm) (hKePsd : ∀ e', (Ke e').PosSemidef)
    (hρNonneg : ∀ e', 0 ≤ ρ e') (hρePos : 0 < ρ e)
    (hPos : IsPosDefOnAdmissible fixedDofs (simpAssembledStiffness L Ke p ρ)) :
    let K_t : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦
      simpAssembledStiffness L Ke p (Function.update ρ e r)
    let uStar := equilibriumDisp fixedDofs (simpAssembledStiffness L Ke p ρ) f
    HasDerivAt
      (fun r : ℝ ↦ discretePotentialEnergy (K_t r) f (equilibriumDisp fixedDofs (K_t r) f))
      (simpSensitivity p (fun e' ↦ elemStrainEnergy (Ke e') (elemDisp L uStar e')) ρ e)
      (ρ e) := by
  classical
  intro K_t uStar
  have hKeq : K_t (ρ e) = simpAssembledStiffness L Ke p ρ := by
    simp [K_t, Function.update_eq_self]
  have hPos0 : IsPosDefOnAdmissible fixedDofs (K_t (ρ e)) := hKeq ▸ hPos
  have huStarEq : equilibriumDisp fixedDofs (K_t (ρ e)) f = uStar := by rw [hKeq]
  have hEvPos := eventually_half_rpow_le p (ρ e) hρePos
  have hTendstoU : Tendsto (fun r ↦ equilibriumDisp fixedDofs (K_t r) f) (𝓝 (ρ e))
      (𝓝 uStar) := by
    simpa [huStarEq] using norm_sub_equilibrium_tendsto_zero fixedDofs L Ke f hKeSymm hKePsd
      hρNonneg hρePos hPos
  have hTendstoQuad : Tendsto (fun r ↦
      dotProduct (elemDisp L (equilibriumDisp fixedDofs (K_t r) f) e)
        ((Ke e).mulVec (elemDisp L uStar e))) (𝓝 (ρ e))
      (𝓝 (elemStrainEnergy (Ke e) (elemDisp L uStar e))) := by
    have hDotCont : Continuous (fun u : Fin m → ℝ ↦
        dotProduct (elemDisp L u e) ((Ke e).mulVec (elemDisp L uStar e))) := by
      simp only [dotProduct, elemDisp_def, Matrix.mulVec]
      exact continuous_finsetSum _ fun a _ ↦
        (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (continuous_apply b)).mul
          continuous_const
    rw [elemStrainEnergy_def]
    exact (hDotCont.tendsto uStar).comp hTendstoU
  have hRpowDeriv : HasDerivAt (fun r : ℝ ↦ r ^ p) (p * (ρ e) ^ (p - 1)) (ρ e) :=
    Real.hasDerivAt_rpow_const (Or.inl hρePos.ne')
  have hSlopeRpow : Tendsto (slope (fun r : ℝ ↦ r ^ p) (ρ e)) (𝓝[≠] (ρ e))
      (𝓝 (p * (ρ e) ^ (p - 1))) :=
    hasDerivAt_iff_tendsto_slope.mp hRpowDeriv
  have hEvDiff :
      (fun r ↦ (1 / 2 : ℝ) * slope (fun s : ℝ ↦ s ^ p) (ρ e) r *
        dotProduct (elemDisp L (equilibriumDisp fixedDofs (K_t r) f) e)
          ((Ke e).mulVec (elemDisp L uStar e))) =ᶠ[𝓝[≠] (ρ e)]
      slope (fun s ↦ discretePotentialEnergy (K_t s) f (equilibriumDisp fixedDofs (K_t s) f))
        (ρ e) := by
    filter_upwards [nhdsWithin_le_nhds hEvPos] with r ⟨_, hrHalf⟩
    have hPosR : IsPosDefOnAdmissible fixedDofs (K_t r) :=
      isPosDefOnAdmissible_simpAssembledStiffness_update_half fixedDofs L Ke hKeSymm hKePsd
        hρNonneg hPos hrHalf
    let uR := equilibriumDisp fixedDofs (K_t r) f
    have huRMem : uR ∈ admissibleSubspace fixedDofs :=
      equilibriumDisp_mem_admissibleSubspace fixedDofs (K_t r) f
    have hu0Mem : uStar ∈ admissibleSubspace fixedDofs :=
      huStarEq ▸ equilibriumDisp_mem_admissibleSubspace fixedDofs (K_t (ρ e)) f
    have hEnergyR : discretePotentialEnergy (K_t r) f uR = -(1 / 2 : ℝ) * dotProduct f uR := by
      rw [discretePotentialEnergy_equilibriumDisp_eq_neg_half_compliance fixedDofs hPosR f,
        structuralCompliance_def]
    have hEnergy0 : discretePotentialEnergy (K_t (ρ e)) f uStar =
        -(1 / 2 : ℝ) * dotProduct f uStar := by
      rw [← huStarEq,
        discretePotentialEnergy_equilibriumDisp_eq_neg_half_compliance fixedDofs hPos0 f,
        structuralCompliance_def]
    have hWork1 : dotProduct f uR = dotProduct uR ((K_t (ρ e)).mulVec uStar) := by
      rw [dotProduct_comm, ← huStarEq, equilibriumDisp_galerkin_eq fixedDofs hPos0 f huRMem]
    have hWork2 : dotProduct f uStar = dotProduct uR ((K_t r).mulVec uStar) := by
      rw [dotProduct_comm, ← equilibriumDisp_galerkin_eq fixedDofs hPosR f hu0Mem,
        dotProduct_mulVec_comm_isSymm ((isPosDefOnAdmissible_iff fixedDofs).mp hPosR).1]
    have hDiffE : discretePotentialEnergy (K_t r) f uR -
        discretePotentialEnergy (K_t (ρ e)) f uStar =
        (1 / 2 : ℝ) * (r ^ p - (ρ e) ^ p) *
          dotProduct (elemDisp L uR e) ((Ke e).mulVec (elemDisp L uStar e)) := by
      rw [hEnergyR, hEnergy0, hWork1, hWork2]
      have hSub := dotProduct_simpAssembledStiffness_update_sub L Ke p ρ e r uR uStar
      linarith
    simp only [slope_def_field, huStarEq] at *
    rw [hDiffE]; ring
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr' hEvDiff ?_
  have hQuadLim : Tendsto (fun r ↦
      dotProduct (elemDisp L (equilibriumDisp fixedDofs (K_t r) f) e)
        ((Ke e).mulVec (elemDisp L uStar e))) (𝓝[≠] (ρ e))
      (𝓝 (elemStrainEnergy (Ke e) (elemDisp L uStar e))) :=
    hTendstoQuad.mono_left nhdsWithin_le_nhds
  have hProd := ((hSlopeRpow.const_mul (1 / 2 : ℝ)).mul hQuadLim)
  convert hProd using 2
  rw [simpSensitivity_apply]
  ring

/-- Quadratic specialization `p = 2` (Eq. (5), line 154) of
`hasDerivAt_equilibriumPotentialEnergy_simpDensity`: the equilibrium derivative equals
`quadSensitivity (fun e' ↦ elemStrainEnergy (Ke e') (elemDisp L uStar e')) ρ e`. -/
theorem hasDerivAt_equilibriumPotentialEnergy_quadDensity [DecidableEq E]
    (fixedDofs : Finset (Fin m)) (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (f : Fin m → ℝ) {ρ : E → ℝ} {e : E}
    (hKeSymm : ∀ e', (Ke e').IsSymm) (hKePsd : ∀ e', (Ke e').PosSemidef)
    (hρNonneg : ∀ e', 0 ≤ ρ e') (hρePos : 0 < ρ e)
    (hPos : IsPosDefOnAdmissible fixedDofs (simpAssembledStiffness L Ke 2 ρ)) :
    let K_t : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦
      simpAssembledStiffness L Ke 2 (Function.update ρ e r)
    let uStar := equilibriumDisp fixedDofs (simpAssembledStiffness L Ke 2 ρ) f
    HasDerivAt
      (fun r : ℝ ↦ discretePotentialEnergy (K_t r) f (equilibriumDisp fixedDofs (K_t r) f))
      (quadSensitivity (fun e' ↦ elemStrainEnergy (Ke e') (elemDisp L uStar e')) ρ e)
      (ρ e) := by
  simpa only [← simpSensitivity_two_eq_quadSensitivity] using
    hasDerivAt_equilibriumPotentialEnergy_simpDensity fixedDofs L Ke f hKeSymm hKePsd hρNonneg
      hρePos hPos

/-- **Structural Compliance Adjoint Sensitivity**: under the same hypotheses, differentiating
`r ↦ structuralCompliance fixedDofs (K_t r) f` at `ρ e` yields
`-p * (ρ e) ^ (p - 1) * (u*_e)ᵀ K_e u*_e = -2 * simpSensitivity`. -/
theorem hasDerivAt_structuralCompliance_simpDensity [DecidableEq E]
    (fixedDofs : Finset (Fin m)) (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (f : Fin m → ℝ) {p : ℝ} {ρ : E → ℝ} {e : E}
    (hKeSymm : ∀ e', (Ke e').IsSymm) (hKePsd : ∀ e', (Ke e').PosSemidef)
    (hρNonneg : ∀ e', 0 ≤ ρ e') (hρePos : 0 < ρ e)
    (hPos : IsPosDefOnAdmissible fixedDofs (simpAssembledStiffness L Ke p ρ)) :
    let K_t : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦
      simpAssembledStiffness L Ke p (Function.update ρ e r)
    let uStar := equilibriumDisp fixedDofs (simpAssembledStiffness L Ke p ρ) f
    HasDerivAt (fun r : ℝ ↦ structuralCompliance fixedDofs (K_t r) f)
      (-p * (ρ e) ^ (p - 1) * elemStrainEnergy (Ke e) (elemDisp L uStar e)) (ρ e) := by
  intro K_t uStar
  have hEvPos := eventually_half_rpow_le p (ρ e) hρePos
  have hDerivPi : HasDerivAt
      (fun r : ℝ ↦ discretePotentialEnergy (K_t r) f (equilibriumDisp fixedDofs (K_t r) f))
      (simpSensitivity p (fun e' ↦ elemStrainEnergy (Ke e') (elemDisp L uStar e')) ρ e) (ρ e) :=
    hasDerivAt_equilibriumPotentialEnergy_simpDensity fixedDofs L Ke f hKeSymm
      hKePsd hρNonneg hρePos hPos
  have hDerivNegTwo := hDerivPi.const_mul (-2 : ℝ)
  have hEqEv : (fun r : ℝ ↦ structuralCompliance fixedDofs (K_t r) f) =ᶠ[𝓝 (ρ e)]
      (fun r : ℝ ↦ (-2 : ℝ) * discretePotentialEnergy (K_t r) f
        (equilibriumDisp fixedDofs (K_t r) f)) := by
    filter_upwards [hEvPos] with r ⟨_, hrHalf⟩
    have hPosR : IsPosDefOnAdmissible fixedDofs (K_t r) :=
      isPosDefOnAdmissible_simpAssembledStiffness_update_half fixedDofs L Ke hKeSymm hKePsd
        hρNonneg hPos hrHalf
    rw [discretePotentialEnergy_equilibriumDisp_eq_neg_half_compliance fixedDofs hPosR f]
    ring
  refine (hDerivNegTwo.congr_of_eventuallyEq hEqEv).congr_deriv ?_
  rw [simpSensitivity_apply]
  ring

end AdjointSensitivity

/-! ### Coupled Bilevel Knapsack Formulations and Global Attainment -/

section BilevelFormulation

variable {E : Type*} [Fintype E] {m : ℕ}

/-- Coupled bilevel 0–1 knapsack optimality: `ρ` is feasible for `IsWeightedKnapsackFeasible v V`,
`K ρ` is positive definite on `admissibleSubspace fixedDofs`,
`u = equilibriumDisp fixedDofs (K ρ) f` is the unique variational minimizer of
`discretePotentialEnergy (K ρ) f` on `admissibleSubspace fixedDofs`, and `ρ` minimizes
`ρ' ↦ Φ (equilibriumDisp fixedDofs (K ρ') f) ρ'` over feasible coercive designs. -/
def IsBilevelKnapsackOptimal (fixedDofs : Finset (Fin m))
    (Φ : (Fin m → ℝ) → (E → ℝ) → ℝ) (v : E → ℝ) (V : ℝ)
    (K : (E → ℝ) → Matrix (Fin m) (Fin m) ℝ) (f : Fin m → ℝ)
    (ρ : E → ℝ) (u : Fin m → ℝ) : Prop :=
  IsWeightedKnapsackFeasible v V ρ ∧
    IsPosDefOnAdmissible fixedDofs (K ρ) ∧
    u ∈ admissibleSubspace fixedDofs ∧
    IsMinOn (discretePotentialEnergy (K ρ) f)
      (admissibleSubspace fixedDofs : Set (Fin m → ℝ)) u ∧
    u = equilibriumDisp fixedDofs (K ρ) f ∧
    IsMinOn (fun ρ' ↦ Φ (equilibriumDisp fixedDofs (K ρ') f) ρ')
      {ρ' | IsWeightedKnapsackFeasible v V ρ' ∧ IsPosDefOnAdmissible fixedDofs (K ρ')} ρ

lemma isBilevelKnapsackOptimal_def (fixedDofs : Finset (Fin m))
    (Φ : (Fin m → ℝ) → (E → ℝ) → ℝ) (v : E → ℝ) (V : ℝ)
    (K : (E → ℝ) → Matrix (Fin m) (Fin m) ℝ) (f : Fin m → ℝ)
    (ρ : E → ℝ) (u : Fin m → ℝ) :
    IsBilevelKnapsackOptimal fixedDofs Φ v V K f ρ u =
      (IsWeightedKnapsackFeasible v V ρ ∧
        IsPosDefOnAdmissible fixedDofs (K ρ) ∧
        u ∈ admissibleSubspace fixedDofs ∧
        IsMinOn (discretePotentialEnergy (K ρ) f)
          (admissibleSubspace fixedDofs : Set (Fin m → ℝ)) u ∧
        u = equilibriumDisp fixedDofs (K ρ) f ∧
        IsMinOn (fun ρ' ↦ Φ (equilibriumDisp fixedDofs (K ρ') f) ρ')
          {ρ' | IsWeightedKnapsackFeasible v V ρ' ∧ IsPosDefOnAdmissible fixedDofs (K ρ')} ρ) :=
  by rfl

@[simp, grind =]
lemma isBilevelKnapsackOptimal_iff {fixedDofs : Finset (Fin m)}
    {Φ : (Fin m → ℝ) → (E → ℝ) → ℝ} {v : E → ℝ} {V : ℝ}
    {K : (E → ℝ) → Matrix (Fin m) (Fin m) ℝ} {f : Fin m → ℝ}
    {ρ : E → ℝ} {u : Fin m → ℝ} :
    IsBilevelKnapsackOptimal fixedDofs Φ v V K f ρ u ↔
      IsWeightedKnapsackFeasible v V ρ ∧
        IsPosDefOnAdmissible fixedDofs (K ρ) ∧
        u ∈ admissibleSubspace fixedDofs ∧
        IsMinOn (discretePotentialEnergy (K ρ) f)
          (admissibleSubspace fixedDofs : Set (Fin m → ℝ)) u ∧
        u = equilibriumDisp fixedDofs (K ρ) f ∧
        IsMinOn (fun ρ' ↦ Φ (equilibriumDisp fixedDofs (K ρ') f) ρ')
          {ρ' | IsWeightedKnapsackFeasible v V ρ' ∧ IsPosDefOnAdmissible fixedDofs (K ρ')} ρ :=
  by rfl

/-- Global existence of a coupled bilevel 0–1 knapsack optimum whenever `0 ≤ V` and `K` is
coercive on `admissibleSubspace fixedDofs` for every feasible binary design. -/
theorem exists_isBilevelKnapsackOptimal (fixedDofs : Finset (Fin m))
    (Φ : (Fin m → ℝ) → (E → ℝ) → ℝ) (v : E → ℝ) {V : ℝ} (hV : 0 ≤ V)
    (K : (E → ℝ) → Matrix (Fin m) (Fin m) ℝ) (f : Fin m → ℝ)
    (hPos : ∀ ρ' : E → ℝ, IsWeightedKnapsackFeasible v V ρ' →
      IsPosDefOnAdmissible fixedDofs (K ρ')) :
    ∃ ρ : E → ℝ, IsBilevelKnapsackOptimal fixedDofs Φ v V K f
      ρ (equilibriumDisp fixedDofs (K ρ) f) := by
  classical
  let Fset : Set (E → ℝ) := {ρ | IsWeightedKnapsackFeasible v V ρ}
  have hFin : Fset.Finite := (Optimization.Bilevel.finite_isBinaryVec (ι := E)).subset
    fun _ h ↦ (isWeightedKnapsackFeasible_iff.mp h).1
  have hZeroMem : (0 : E → ℝ) ∈ Fset :=
    isWeightedKnapsackFeasible_iff.mpr ⟨Optimization.isBinaryVec_zero, by simpa using hV⟩
  have hNe : hFin.toFinset.Nonempty := ⟨0, hFin.mem_toFinset.mpr hZeroMem⟩
  obtain ⟨ρStar, hρStarMem, hρStarMin⟩ := Finset.exists_min_image hFin.toFinset
    (fun ρ' ↦ Φ (equilibriumDisp fixedDofs (K ρ') f) ρ') hNe
  have hFeas : IsWeightedKnapsackFeasible v V ρStar := hFin.mem_toFinset.mp hρStarMem
  have hPosStar : IsPosDefOnAdmissible fixedDofs (K ρStar) := hPos ρStar hFeas
  refine ⟨ρStar, hFeas, hPosStar, equilibriumDisp_mem_admissibleSubspace fixedDofs (K ρStar) f,
    isMinOn_discretePotentialEnergy_equilibriumDisp fixedDofs hPosStar f, rfl, fun ρ' hρ' ↦ ?_⟩
  exact hρStarMin ρ' (hFin.mem_toFinset.mpr hρ'.1)

/-- Equivalence of minimizing `-Π_r(u*(ρ), ρ)` at equilibrium (line 127) and minimizing
`structuralCompliance fixedDofs (K ρ) f` over all knapsack-feasible binary designs. -/
theorem isBilevelKnapsackOptimal_neg_energy_iff_compliance
    (fixedDofs : Finset (Fin m)) (v : E → ℝ) (V : ℝ)
    (K : (E → ℝ) → Matrix (Fin m) (Fin m) ℝ) (f : Fin m → ℝ)
    (hPos : ∀ ρ : E → ℝ, IsWeightedKnapsackFeasible v V ρ →
      IsPosDefOnAdmissible fixedDofs (K ρ))
    (ρ : E → ℝ) (u : Fin m → ℝ) :
    IsBilevelKnapsackOptimal fixedDofs
        (fun u' ρ' ↦ -discretePotentialEnergy (K ρ') f u') v V K f ρ u ↔
      IsBilevelKnapsackOptimal fixedDofs
        (fun _ ρ' ↦ structuralCompliance fixedDofs (K ρ') f) v V K f ρ u := by
  simp only [isBilevelKnapsackOptimal_iff]
  refine and_congr_right fun hFeas ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h ρ' hρ' ↦ ?_, fun h ρ' hρ' ↦ ?_⟩
  · have hMin := h hρ'
    simp only [Set.mem_ofPred_eq] at hMin ⊢
    rw [discretePotentialEnergy_equilibriumDisp_eq_neg_half_compliance fixedDofs (hPos ρ hFeas) f,
      discretePotentialEnergy_equilibriumDisp_eq_neg_half_compliance fixedDofs (hPos ρ' hρ'.1) f]
      at hMin
    linarith
  · have hMin := h hρ'
    simp only [Set.mem_ofPred_eq] at hMin ⊢
    rw [discretePotentialEnergy_equilibriumDisp_eq_neg_half_compliance fixedDofs (hPos ρ hFeas) f,
      discretePotentialEnergy_equilibriumDisp_eq_neg_half_compliance fixedDofs (hPos ρ' hρ'.1) f]
    linarith

end BilevelFormulation

/-! ### Iterative `TOSSE` Volume-Reduction Algorithm and Trajectory Properties -/

section TosseAlgorithm

/-- Target volume-fraction schedule `V_k` of `TOSSE` starting at `V_0 = 1` and reducing by factor
`mu` bounded below by `volfrac`: `V_{k+1} = max volfrac (mu * V_k)`. -/
def tosseVolFrac (volfrac mu : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => max volfrac (mu * tosseVolFrac volfrac mu k)

lemma tosseVolFrac_def (volfrac mu : ℝ) :
    tosseVolFrac volfrac mu 0 = 1 ∧
      ∀ k : ℕ, tosseVolFrac volfrac mu (k + 1) = max volfrac (mu * tosseVolFrac volfrac mu k) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma tosseVolFrac_zero (volfrac mu : ℝ) : tosseVolFrac volfrac mu 0 = 1 := by rfl

@[simp, grind =]
lemma tosseVolFrac_succ (volfrac mu : ℝ) (k : ℕ) :
    tosseVolFrac volfrac mu (k + 1) = max volfrac (mu * tosseVolFrac volfrac mu k) := by rfl

/-- Lower bound: for `volfrac ≤ 1`, every iterate satisfies `volfrac ≤ tosseVolFrac volfrac mu k`.
-/
theorem volfrac_le_tosseVolFrac {volfrac mu : ℝ} (hVol : volfrac ≤ 1) (k : ℕ) :
    volfrac ≤ tosseVolFrac volfrac mu k := by
  cases k with
  | zero => exact hVol
  | succ k => exact le_max_left _ _

/-- Closed-form power formula `tosseVolFrac volfrac mu k = max volfrac (mu ^ k)` when
`volfrac ≤ 1` and `0 ≤ mu ≤ 1`. -/
theorem tosseVolFrac_eq_max_pow {volfrac mu : ℝ} (hVol : volfrac ≤ 1)
    (hMu0 : 0 ≤ mu) (hMu1 : mu ≤ 1) (k : ℕ) :
    tosseVolFrac volfrac mu k = max volfrac (mu ^ k) := by
  induction k with
  | zero => simp [hVol]
  | succ k ih =>
    rw [tosseVolFrac_succ, ih, mul_max_of_nonneg _ _ hMu0, pow_succ']
    refine le_antisymm ?_ ?_
    · refine max_le (le_max_left _ _) (max_le ?_ (le_max_right _ _))
      rcases le_total 0 volfrac with hVolNonneg | hVolNeg
      · exact le_trans (mul_le_of_le_one_left hVolNonneg hMu1) (le_max_left _ _)
      · have hNonpos : mu * volfrac ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMu0 hVolNeg
        have hPowNonneg : 0 ≤ mu * mu ^ k := mul_nonneg hMu0 (pow_nonneg hMu0 k)
        exact le_trans (hNonpos.trans hPowNonneg) (le_max_right volfrac (mu * mu ^ k))
    · exact max_le (le_max_left _ _)
        ((le_max_right (mu * volfrac) (mu * mu ^ k)).trans (le_max_right _ _))

/-- Monotone decrease of `tosseVolFrac volfrac mu` when `volfrac ≤ 1` and `0 ≤ mu ≤ 1`. -/
theorem tosseVolFrac_antitone {volfrac mu : ℝ} (hVol : volfrac ≤ 1)
    (hMu0 : 0 ≤ mu) (hMu1 : mu ≤ 1) :
    Antitone (tosseVolFrac volfrac mu) := by
  intro j k hjk
  rw [tosseVolFrac_eq_max_pow hVol hMu0 hMu1 j, tosseVolFrac_eq_max_pow hVol hMu0 hMu1 k]
  exact max_le_max_left volfrac (pow_le_pow_of_le_one hMu0 hMu1 hjk)

/-- Nonnegativity of `tosseVolFrac volfrac mu` when `0 ≤ volfrac`. -/
theorem tosseVolFrac_nonneg {volfrac mu : ℝ} (hVol0 : 0 ≤ volfrac) (k : ℕ) :
    0 ≤ tosseVolFrac volfrac mu k := by
  cases k with
  | zero => exact zero_le_one
  | succ k => exact le_trans hVol0 (le_max_left _ _)

/-- Finite-time hitting of the target volume fraction: whenever `0 < volfrac ≤ 1` and
`0 ≤ mu < 1`, `tosseVolFrac volfrac mu k = volfrac` for all sufficiently large `k`. -/
theorem exists_tosseVolFrac_eq_volfrac {volfrac mu : ℝ} (hVolPos : 0 < volfrac)
    (hVol1 : volfrac ≤ 1) (hMu0 : 0 ≤ mu) (hMu1 : mu < 1) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, tosseVolFrac volfrac mu k = volfrac := by
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one hVolPos hMu1
  refine ⟨K₀, fun k hk ↦ ?_⟩
  rw [tosseVolFrac_eq_max_pow hVol1 hMu0 hMu1.le k]
  exact max_eq_left ((pow_le_pow_of_le_one hMu0 hMu1.le hk).trans hK₀.le)

section TosseSensitivity

variable {E : Type*} {dLoc m : ℕ}

/-- Positive ersatz quadratic sensitivity vector of Section 3 (line 186):
`c_e(u, ρ) = (ρ e + Emin) * elemStrainEnergy (Ke e) (elemDisp L u e)`. -/
def tosseSensitivity (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (Emin : ℝ) (u : Fin m → ℝ) (ρ : E → ℝ) (e : E) :
    ℝ :=
  (ρ e + Emin) * elemStrainEnergy (Ke e) (elemDisp L u e)

lemma tosseSensitivity_def (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (Emin : ℝ) (u : Fin m → ℝ) (ρ : E → ℝ) (e : E) :
    tosseSensitivity L Ke Emin u ρ e =
      (ρ e + Emin) * elemStrainEnergy (Ke e) (elemDisp L u e) := by rfl

@[simp, grind =]
lemma tosseSensitivity_apply (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (Emin : ℝ) (u : Fin m → ℝ) (ρ : E → ℝ) (e : E) :
    tosseSensitivity L Ke Emin u ρ e =
      (ρ e + Emin) * elemStrainEnergy (Ke e) (elemDisp L u e) := by rfl

/-- Nonnegativity of `tosseSensitivity` whenever all element stiffness matrices are positive
semidefinite, `0 ≤ Emin`, and `∀ e, 0 ≤ ρ e`. -/
theorem tosseSensitivity_nonneg (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) {Emin : ℝ} (hEmin : 0 ≤ Emin)
    (u : Fin m → ℝ) {ρ : E → ℝ} (hρ : ∀ e : E, 0 ≤ ρ e)
    (hKePsd : ∀ e : E, (Ke e).PosSemidef) (e : E) :
    0 ≤ tosseSensitivity L Ke Emin u ρ e := by
  rw [tosseSensitivity_apply]
  exact mul_nonneg (by linarith [hρ e]) (elemStrainEnergy_nonneg (hKePsd e) (elemDisp L u e))

end TosseSensitivity

section TosseIterates

variable {E : Type*} [Fintype E] {dLoc m : ℕ}

/-- Canonical nonincreasing sensitivity enumeration `Fin (Fintype.card E) ≃ E` for any weight
vector `w : E → ℝ`. -/
noncomputable def tosseSortEquiv (w : E → ℝ) : Fin (Fintype.card E) ≃ E :=
  (exists_equiv_antitone w).choose

lemma tosseSortEquiv_def (w : E → ℝ) :
    tosseSortEquiv w = (exists_equiv_antitone w).choose := by rfl

/-- `tosseSortEquiv w` orders `w` nonincreasingly. -/
theorem antitone_comp_tosseSortEquiv (w : E → ℝ) : Antitone (w ∘ tosseSortEquiv w) :=
  (exists_equiv_antitone w).choose_spec

/-- Single `TOSSE` iteration step: given current design `ρ` and target volume fraction `Vk`,
solve the lower-level equilibrium problem with ersatz stiffness `K(ρ + Emin)`, evaluate the
positive ersatz sensitivities `tosseSensitivity L Ke Emin uStar ρ`, sort them in descending order,
and return the greedy unit-weight 0–1 knapsack design for capacity `(Fintype.card E : ℝ) * Vk`. -/
noncomputable def tosseStep (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) (Emin : ℝ) (Vk : ℝ) (ρ : E → ℝ) : E → ℝ :=
  let uStar := equilibriumDisp fixedDofs (assembledStiffness L Ke (fun e ↦ ρ e + Emin)) f
  let c := tosseSensitivity L Ke Emin uStar ρ
  greedyUnitKnapsackDesign (tosseSortEquiv c) ((Fintype.card E : ℝ) * Vk)

lemma tosseStep_def (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) (Emin : ℝ) (Vk : ℝ) (ρ : E → ℝ) :
    tosseStep fixedDofs L Ke f Emin Vk ρ =
      greedyUnitKnapsackDesign
        (tosseSortEquiv (tosseSensitivity L Ke Emin
          (equilibriumDisp fixedDofs (assembledStiffness L Ke (fun e ↦ ρ e + Emin)) f) ρ))
        ((Fintype.card E : ℝ) * Vk) := by rfl

/-- Full `TOSSE` design trajectory `(ρ^k)_{k ∈ ℕ}` initialized at the all-solid design `ρ^0 = 1`
with step `(k + 1)` using volume fraction `tosseVolFrac volfrac mu (k + 1)`. -/
noncomputable def tosseTrajectory (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) (Emin volfrac mu : ℝ) : ℕ → (E → ℝ)
  | 0 => 1
  | k + 1 =>
    tosseStep fixedDofs L Ke f Emin (tosseVolFrac volfrac mu (k + 1))
      (tosseTrajectory fixedDofs L Ke f Emin volfrac mu k)

lemma tosseTrajectory_def (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) (Emin volfrac mu : ℝ) :
    tosseTrajectory fixedDofs L Ke f Emin volfrac mu 0 = 1 ∧
      ∀ k : ℕ, tosseTrajectory fixedDofs L Ke f Emin volfrac mu (k + 1) =
        tosseStep fixedDofs L Ke f Emin (tosseVolFrac volfrac mu (k + 1))
          (tosseTrajectory fixedDofs L Ke f Emin volfrac mu k) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma tosseTrajectory_zero (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) (Emin volfrac mu : ℝ) :
    tosseTrajectory fixedDofs L Ke f Emin volfrac mu 0 = 1 := by rfl

@[simp, grind =]
lemma tosseTrajectory_succ (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) (Emin volfrac mu : ℝ) (k : ℕ) :
    tosseTrajectory fixedDofs L Ke f Emin volfrac mu (k + 1) =
      tosseStep fixedDofs L Ke f Emin (tosseVolFrac volfrac mu (k + 1))
        (tosseTrajectory fixedDofs L Ke f Emin volfrac mu k) := by rfl

/-- Every iterate of `tosseTrajectory` is a pure `{0, 1}` binary design vector. -/
theorem isBinaryVec_tosseTrajectory (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) (Emin volfrac mu : ℝ) (k : ℕ) :
    Optimization.IsBinaryVec (tosseTrajectory fixedDofs L Ke f Emin volfrac mu k) := by
  cases k with
  | zero => exact Optimization.isBinaryVec_one
  | succ k =>
    rw [tosseTrajectory_succ, tosseStep_def]
    exact isBinaryVec_greedyUnitKnapsackDesign _ _

/-- Every iterate of `tosseTrajectory` has zero LP fractionality rate (`lpFractionalityRate = 0`),
eliminating intermediate gray elements without filtering. -/
theorem lpFractionalityRate_tosseTrajectory_eq_zero (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) (Emin volfrac mu : ℝ) (k : ℕ) :
    Optimization.lpFractionalityRate (tosseTrajectory fixedDofs L Ke f Emin volfrac mu k) = 0 := by
  rcases isEmpty_or_nonempty E with _ | _
  · simp [Optimization.lpFractionalityRate_apply, Fintype.card_eq_zero]
  · exact Optimization.lpFractionalityRate_eq_zero_iff_isBinaryVec.mpr
      (isBinaryVec_tosseTrajectory fixedDofs L Ke f Emin volfrac mu k)

/-- Every iterate `k ≥ 1` of `tosseTrajectory` is feasible for the iteration-`k` unit-weight
0–1 knapsack constraint at volume budget `(Fintype.card E : ℝ) * tosseVolFrac volfrac mu k`. -/
theorem isUnitKnapsackFeasible_tosseTrajectory (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) (Emin : ℝ) {volfrac mu : ℝ} (hVol0 : 0 ≤ volfrac) :
    ∀ k : ℕ, 1 ≤ k →
      IsUnitKnapsackFeasible ((Fintype.card E : ℝ) * tosseVolFrac volfrac mu k)
        (tosseTrajectory fixedDofs L Ke f Emin volfrac mu k) := by
  intro k hk
  cases k with
  | zero => omega
  | succ k' =>
    rw [tosseTrajectory_succ, tosseStep_def]
    exact isUnitKnapsackFeasible_greedyUnitKnapsackDesign _
      (mul_nonneg (Nat.cast_nonneg _) (tosseVolFrac_nonneg hVol0 (k' + 1)))

/-- Every iterate `k + 1` of `tosseTrajectory` is backed by coercive ersatz stiffness, variational
lower-level equilibrium `uStar`, and globally maximizes `knapsackLinearObj (tosseSensitivity ...)`
over the stage-`(k + 1)` unit-weight 0–1 knapsack feasible set. -/
theorem isMaxOn_tosseTrajectory (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) {Emin volfrac mu : ℝ} (hEmin : 0 < Emin) (hVol0 : 0 ≤ volfrac)
    (hKeSymm : ∀ e : E, (Ke e).IsSymm) (hKePsd : ∀ e : E, (Ke e).PosSemidef)
    (hSolid : IsPosDefOnAdmissible fixedDofs (assembledStiffness L Ke (fun _ ↦ 1))) (k : ℕ) :
    let ρPrev := tosseTrajectory fixedDofs L Ke f Emin volfrac mu k
    let KPrev := assembledStiffness L Ke (fun e ↦ ρPrev e + Emin)
    let uStar := equilibriumDisp fixedDofs KPrev f
    let c := tosseSensitivity L Ke Emin uStar ρPrev
    IsPosDefOnAdmissible fixedDofs KPrev ∧
      IsMinOn (discretePotentialEnergy KPrev f)
        (admissibleSubspace fixedDofs : Set (Fin m → ℝ)) uStar ∧
      IsMaxOn (knapsackLinearObj c)
        {ρ' | IsUnitKnapsackFeasible ((Fintype.card E : ℝ) * tosseVolFrac volfrac mu (k + 1)) ρ'}
        (tosseTrajectory fixedDofs L Ke f Emin volfrac mu (k + 1)) := by
  intro ρPrev KPrev uStar c
  have hBin := isBinaryVec_tosseTrajectory fixedDofs L Ke f Emin volfrac mu k
  have hPos := isPosDefOnAdmissible_ersatz_of_isBinaryVec fixedDofs L Ke hEmin hBin hKeSymm hKePsd
    hSolid
  refine ⟨hPos, isMinOn_discretePotentialEnergy_equilibriumDisp fixedDofs hPos f, ?_⟩
  rw [tosseTrajectory_succ, tosseStep_def]
  exact isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign (antitone_comp_tosseSortEquiv c)
    (tosseSensitivity_nonneg L Ke hEmin.le uStar (fun e ↦ (hBin.isUnitIntervalVec e).1) hKePsd)
    (mul_nonneg (Nat.cast_nonneg _) (tosseVolFrac_nonneg hVol0 (k + 1)))

/-- Once `tosseVolFrac volfrac mu k` reaches `volfrac` (`k ≥ K₀ ≥ 1`), every `tosseTrajectory`
iterate satisfies `IsUnitKnapsackFeasible ((Fintype.card E : ℝ) * volfrac)`. -/
theorem isUnitKnapsackFeasible_tosseTrajectory_target (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) (Emin : ℝ) {volfrac mu : ℝ}
    (hVolPos : 0 < volfrac) (hVol1 : volfrac ≤ 1) (hMu0 : 0 ≤ mu) (hMu1 : mu < 1) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀,
      IsUnitKnapsackFeasible ((Fintype.card E : ℝ) * volfrac)
        (tosseTrajectory fixedDofs L Ke f Emin volfrac mu k) := by
  obtain ⟨K₁, hK₁⟩ := exists_tosseVolFrac_eq_volfrac hVolPos hVol1 hMu0 hMu1
  refine ⟨max 1 K₁, le_max_left _ _, fun k hk ↦ ?_⟩
  have hFeas := isUnitKnapsackFeasible_tosseTrajectory (mu := mu) fixedDofs L Ke f Emin hVolPos.le
    k (le_trans (le_max_left _ _) hk)
  rwa [hK₁ k (le_trans (le_max_right _ _) hk)] at hFeas

/-- Pointwise fixed-point halting characterization (Section 3, line 197). -/
theorem tosseStep_eq_self_iff (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) (Emin Vk : ℝ) (ρ : E → ℝ) :
    tosseStep fixedDofs L Ke f Emin Vk ρ = ρ ↔
      let uStar := equilibriumDisp fixedDofs (assembledStiffness L Ke (fun e ↦ ρ e + Emin)) f
      let c := tosseSensitivity L Ke Emin uStar ρ
      ∀ e : E, ρ e =
        if ((tosseSortEquiv c).symm e).val <
            min (Fintype.card E) ⌊(Fintype.card E : ℝ) * Vk⌋₊ then 1 else 0 := by
  rw [tosseStep_def, funext_iff]
  exact forall_congr' fun e ↦ by rw [greedyUnitKnapsackDesign_apply, eq_comm]

/-- Self-consistency of any halting fixed point `tosseStep fixedDofs L Ke f Emin Vk ρ = ρ` for
`0 < Emin`, `0 ≤ Vk`, and coercive element matrices. -/
theorem isMaxOn_of_tosseStep_eq_self (fixedDofs : Finset (Fin m))
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (f : Fin m → ℝ) {Emin Vk : ℝ} (hEmin : 0 < Emin) (hVk : 0 ≤ Vk)
    (hKeSymm : ∀ e : E, (Ke e).IsSymm) (hKePsd : ∀ e : E, (Ke e).PosSemidef)
    (hSolid : IsPosDefOnAdmissible fixedDofs (assembledStiffness L Ke (fun _ ↦ 1)))
    {ρ : E → ℝ} (hFix : tosseStep fixedDofs L Ke f Emin Vk ρ = ρ) :
    let Kρ := assembledStiffness L Ke (fun e ↦ ρ e + Emin)
    let uStar := equilibriumDisp fixedDofs Kρ f
    Optimization.IsBinaryVec ρ ∧ IsUnitKnapsackFeasible ((Fintype.card E : ℝ) * Vk) ρ ∧
      IsPosDefOnAdmissible fixedDofs Kρ ∧
      IsMinOn (discretePotentialEnergy Kρ f)
        (admissibleSubspace fixedDofs : Set (Fin m → ℝ)) uStar ∧
      IsMaxOn (knapsackLinearObj (tosseSensitivity L Ke Emin uStar ρ))
        {ρ' | IsUnitKnapsackFeasible ((Fintype.card E : ℝ) * Vk) ρ'} ρ := by
  rw [tosseStep_def] at hFix
  have hBin : Optimization.IsBinaryVec ρ := hFix ▸ isBinaryVec_greedyUnitKnapsackDesign _ _
  have hFeas : IsUnitKnapsackFeasible ((Fintype.card E : ℝ) * Vk) ρ :=
    hFix ▸ isUnitKnapsackFeasible_greedyUnitKnapsackDesign _ (mul_nonneg (Nat.cast_nonneg _) hVk)
  have hPos := isPosDefOnAdmissible_ersatz_of_isBinaryVec fixedDofs L Ke hEmin hBin hKeSymm hKePsd
    hSolid
  refine ⟨hBin, hFeas, hPos, isMinOn_discretePotentialEnergy_equilibriumDisp fixedDofs hPos f, ?_⟩
  let uStar := equilibriumDisp fixedDofs (assembledStiffness L Ke (fun e ↦ ρ e + Emin)) f
  let c := tosseSensitivity L Ke Emin uStar ρ
  have hMax := isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign (antitone_comp_tosseSortEquiv c)
    (tosseSensitivity_nonneg L Ke hEmin.le uStar (fun e ↦ (hBin.isUnitIntervalVec e).1) hKePsd)
    (mul_nonneg (Nat.cast_nonneg _) hVk) (V := (Fintype.card E : ℝ) * Vk)
  change greedyUnitKnapsackDesign (tosseSortEquiv c) ((Fintype.card E : ℝ) * Vk) = ρ at hFix
  rwa [hFix] at hMax

end TosseIterates

end TosseAlgorithm

end Papers.arxiv_1902_00877
