module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Sekine, Kazuaki Tanaka, Shin'ichi
   Oishi, "Inverse norm estimation of perturbed Laplace operators and corresponding eigenvalue
   problems", arXiv:1910.02200, https://arxiv.org/abs/1910.02200, DOI:
   https://doi.org/10.1016/j.camwa.2021.12.002. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_02200.Defs
public import PaperLib.Analysis.Spectral.RitzSpectrum
public import PaperLib.Analysis.Spectral.LiuBounds

/-!
# Guaranteed Lower Eigenvalue Bounds via Liu's Method and Shifted Bilinear Forms

Formalizes Section 3 of Sekine, Tanaka, and Oishi (`arXiv:1910.02200`, 2021-03-30 revision):

* **Ritz projection `R_h` and approximate bilinear form**: defines `ritzProjV V_h : V →L[ℝ] V_h`
  and the finite-rank-projected bilinear form `approxBilinForm J Q V_h : V →L[ℝ] V →L[ℝ] ℝ`
  obtained by replacing `(A⁻¹ Q^* u, Q^* v)_X` with `(R_h A⁻¹ Q^* u, Q^* v)_X`, proving symmetry
  and nonnegativity of the projected inverse term.
* **Lemma 3.1 (`transform_infinit_eigenvalue`)**: shows
  `(A⁻¹ x, x)_X = (R_h A⁻¹ x, x)_X + ‖(I - R_h) A⁻¹ x‖_V^2`, deduces
  `approxBilinForm J Q V_h u u ≤ ‖T u‖_X^2`, and concludes `λ_min ≤ λ'_min`.
* **Matrix pencil equivalence**: defines the stiffness, mass, and perturbation matrices
  `stiffnessMatD`, `massMatL`, and `perturbMatQ` in a finite-element basis `φ` of `V_h`, proves
  positive definiteness of `stiffnessMatD`, establishes the Schur-complement representation
  `D - (Q + Qᵀ) + Q D⁻¹ Qᵀ` of `approxBilinForm` on `V_h`, and proves equivalence between the
  discrete variational problem and the matrix generalized eigenvalue problem
  `(D - (Q + Qᵀ) + Q D⁻¹ Qᵀ) x = λ_h L x`.
* **Theorem 3.2 (`computed_eigenvalue_inclusion`)**: introduces `shiftedBilinForm J Q V_h σ` for
  `σ > ‖Q + Q^*‖`, proves coercivity with constant `1` (Step 1), proves the explicit Ritz
  projection error bound `‖J (I - R_{M_σ}) u‖_X^2 ≤ C_{M_σ}^2 M_σ((I - R_{M_σ}) u, (I - R_{M_σ}) u)`
  (Step 2), and applies Liu's verified eigenvalue inclusion theorem to deduce
  `(λ_h^{(i)} + σ) / (1 + C_{M_σ}^2 (λ_h^{(i)} + σ)) - σ ≤ λ^{(i)} ≤ λ_h^{(i)}`.
* **Remark 3.3 (`pos_lowerBound_of_computed_theorem` and `temple_lower_bound_shifted`)**: deduces
  a positive coercivity lower bound for `‖T u‖_X^2` whenever the `i = 0` lower bound is positive,
  and derives the Temple–Lehmann–Goerisch spectral-gap refinement bound for `approxBilinForm` and
  `‖T u‖_X^2`.

## Main declarations

* `Papers.arxiv_1910_02200.ritzProjV`, `Papers.arxiv_1910_02200.approxBilinForm`,
  `Papers.arxiv_1910_02200.approxBilinForm_symm`.
* `Papers.arxiv_1910_02200.inner_laplaceSolOp_eq_ritzProjV_add`,
  `Papers.arxiv_1910_02200.approxBilinForm_self_le_inner_opT`,
  `Papers.arxiv_1910_02200.transform_infinit_eigenvalue`.
* `Papers.arxiv_1910_02200.stiffnessMatD`, `Papers.arxiv_1910_02200.massMatL`,
  `Papers.arxiv_1910_02200.perturbMatQ`, `Papers.arxiv_1910_02200.posDef_stiffnessMatD`,
  `Papers.arxiv_1910_02200.approxBilinForm_basis_eq_matrix`,
  `Papers.arxiv_1910_02200.forall_approxBilinForm_eq_iff_matrix_pencil`.
* `Papers.arxiv_1910_02200.shiftedBilinForm`,
  `Papers.arxiv_1910_02200.isCoercive_shiftedBilinForm`, `Papers.arxiv_1910_02200.constantCMs`,
  `Papers.arxiv_1910_02200.norm_sub_ritzProj_shiftedBilinForm_le`,
  `Papers.arxiv_1910_02200.computed_eigenvalue_inclusion`.
* `Papers.arxiv_1910_02200.pos_lowerBound_of_computed_theorem`,
  `Papers.arxiv_1910_02200.temple_lower_bound_shifted`,
  `Papers.arxiv_1910_02200.temple_opT_lower_bound`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1910.02200`, 2021-03-30 revision), Section 3 (lines 417–664):
* Ritz projection `R_h` (equation (9)) and approximate problem (equation (10)): `ritzProjV`,
  `approxBilinForm`, `approxBilinForm_symm`.
* Lemma 3.1: `inner_laplaceSolOp_eq_ritzProjV_add`, `approxBilinForm_self_le_inner_opT`,
  `transform_infinit_eigenvalue`.
* Matrix pencil equivalence (equations (11) and (12)): `stiffnessMatD`, `massMatL`, `perturbMatQ`,
  `approxBilinForm_basis_eq_matrix`, `forall_approxBilinForm_eq_iff_matrix_pencil`.
* Theorem 3.2 (equations (13)–(14)) and Subsections 3.1–3.2: `shiftedBilinForm`,
  `isCoercive_shiftedBilinForm`, `constantCMs`, `norm_sub_ritzProj_shiftedBilinForm_le`,
  `computed_eigenvalue_inclusion`.
* Remark 3.3: `pos_lowerBound_of_computed_theorem`, `temple_lower_bound_shifted`,
  `temple_opT_lower_bound`.
-/

public section

noncomputable section

open Filter Module Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1910_02200

/-! ### 1. Ritz Projection `R_h` and Approximate Bilinear Form -/

section RitzAndApproxForm

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace V] [CompleteSpace X] in
/-- Coercivity of the standard inner product `innerSL ℝ` on `V` with constant `1`. -/
theorem isCoercive_innerSL_V : IsCoercive (innerSL ℝ (E := V)) :=
  ⟨1, zero_lt_one, fun u ↦ by
    rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, sq]⟩

omit [CompleteSpace X] in
/-- Orthogonal Ritz projection `R_h : V →L[ℝ] V_h` onto a finite-dimensional subspace `V_h ⊆ V`
characterized by `⟪u - R_h u, v_h⟫_V = 0` for all `v_h ∈ V_h`. -/
def ritzProjV (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] : V →L[ℝ] V_h :=
  isCoercive_innerSL_V.ritzProj V_h

omit [CompleteSpace X] in
theorem ritzProjV_def (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] :
    ritzProjV V_h = isCoercive_innerSL_V.ritzProj V_h := by
  unfold ritzProjV
  rfl

omit [CompleteSpace X] in
/-- Galerkin orthogonality identity `⟪R_h u, v_h⟫_V = ⟪u, v_h⟫_V` for `v_h : V_h`. -/
theorem inner_ritzProjV_eq (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (u : V) (v_h : V_h) :
    ⟪(ritzProjV V_h u : V), (v_h : V)⟫_ℝ = ⟪u, (v_h : V)⟫_ℝ := by
  rw [ritzProjV_def]
  exact isCoercive_innerSL_V.apply_ritzProj_eq V_h u v_h

omit [CompleteSpace X] in
/-- Residual orthogonality `⟪u - R_h u, v_h⟫_V = 0` for `v_h ∈ V_h`. -/
theorem inner_sub_ritzProjV_ortho (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (u : V) {v_h : V} (hv_h : v_h ∈ V_h) :
    ⟪u - (ritzProjV V_h u : V), v_h⟫_ℝ = 0 := by
  rw [ritzProjV_def]
  exact isCoercive_innerSL_V.sub_ritzProj_ortho V_h u hv_h

omit [CompleteSpace X] in
/-- Symmetry of the `V`-orthogonal Ritz projection `R_h`. -/
theorem inner_ritzProjV_symm (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] (u v : V) :
    ⟪(ritzProjV V_h u : V), v⟫_ℝ = ⟪u, (ritzProjV V_h v : V)⟫_ℝ := by
  calc
    ⟪(ritzProjV V_h u : V), v⟫_ℝ
      = ⟪v, (ritzProjV V_h u : V)⟫_ℝ := real_inner_comm _ _
    _ = ⟪(ritzProjV V_h v : V), (ritzProjV V_h u : V)⟫_ℝ :=
        (inner_ritzProjV_eq V_h v (ritzProjV V_h u)).symm
    _ = ⟪(ritzProjV V_h u : V), (ritzProjV V_h v : V)⟫_ℝ := real_inner_comm _ _
    _ = ⟪u, (ritzProjV V_h v : V)⟫_ℝ := inner_ritzProjV_eq V_h u (ritzProjV V_h v)

omit [CompleteSpace X] in
/-- Pythagorean norm identity `‖u‖^2 = ‖R_h u‖^2 + ‖u - R_h u‖^2`. -/
theorem norm_sq_eq_ritzProjV_add_sub (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] (u : V) :
    ‖u‖ ^ 2 = ‖(ritzProjV V_h u : V)‖ ^ 2 + ‖u - (ritzProjV V_h u : V)‖ ^ 2 := by
  have h := isCoercive_innerSL_V.ritzProj_pythagoras (fun x y ↦ real_inner_comm y x) V_h u
  rw [ritzProjV_def, ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  exact h

omit [CompleteSpace X] in
/-- Nonexpansiveness `‖R_h u‖ ≤ ‖u‖` of the orthogonal Ritz projection. -/
theorem norm_ritzProjV_le (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] (u : V) :
    ‖(ritzProjV V_h u : V)‖ ≤ ‖u‖ := by
  have hpyth := norm_sq_eq_ritzProjV_add_sub V_h u
  have hsq : ‖(ritzProjV V_h u : V)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg ‖u - (ritzProjV V_h u : V)‖]
  exact le_of_sq_le_sq hsq (norm_nonneg u)

omit [CompleteSpace X] in
private lemma norm_sub_ritzProjV_le_of_mem (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (u : V) {v_h : V} (hv_h : v_h ∈ V_h) :
    ‖u - (ritzProjV V_h u : V)‖ ≤ ‖u - v_h‖ := by
  let e : V := u - (ritzProjV V_h u : V)
  let d : V := (ritzProjV V_h u : V) - v_h
  have hd_mem : d ∈ V_h := V_h.sub_mem (ritzProjV V_h u).2 hv_h
  have horth : ⟪e, d⟫_ℝ = 0 := inner_sub_ritzProjV_ortho V_h u hd_mem
  have hed : u - v_h = e + d := by simp [e, d]
  have hsq : ‖e‖ ^ 2 ≤ ‖u - v_h‖ ^ 2 := by
    rw [hed, ← real_inner_self_eq_norm_sq (e + d), inner_add_add_self, horth,
      real_inner_comm e d, horth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖d‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Approximate bilinear form on `V` obtained by replacing `(A⁻¹ Q^* u, Q^* v)_X` with
`(R_h A⁻¹ Q^* u, Q^* v)_X`:
`a_h(u, v) = ⟪u, v⟫_V - ⟪(Q + Q^*) J u, J v⟫_X + ⟪J (R_h (S_𝒜 (Q^* (J u)))), Q^* (J v)⟫_X`. -/
def approxBilinForm (J : V →L[ℝ] X) (Q : X →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] : V →L[ℝ] V →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp ((Q + Q.adjoint).comp J) J +
    (innerSL ℝ).bilinearComp
      (J.comp (V_h.subtypeL.comp
        ((ritzProjV V_h).comp ((laplaceSolMap J).comp (Q.adjoint.comp J)))))
      (Q.adjoint.comp J)

@[simp]
theorem approxBilinForm_apply (J : V →L[ℝ] X) (Q : X →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] (u v : V) :
    approxBilinForm J Q V_h u v =
      ⟪u, v⟫_ℝ - ⟪(Q + Q.adjoint) (J u), J v⟫_ℝ +
        ⟪J (ritzProjV V_h (laplaceSolMap J (Q.adjoint (J u))) : V), Q.adjoint (J v)⟫_ℝ := by
  simp only [approxBilinForm, sub_apply, add_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
  rfl

omit [CompleteSpace X] in
/-- Exact quadratic identity `⟪J (R_h (S_𝒜 x)), x⟫_X = ‖R_h (S_𝒜 x)‖_V^2`. -/
theorem inner_J_ritzProjV_laplaceSolMap_eq_norm_sq (J : V →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] (x : X) :
    ⟪J (ritzProjV V_h (laplaceSolMap J x) : V), x⟫_ℝ =
      ‖(ritzProjV V_h (laplaceSolMap J x) : V)‖ ^ 2 := by
  calc
    ⟪J (ritzProjV V_h (laplaceSolMap J x) : V), x⟫_ℝ
      = ⟪x, J (ritzProjV V_h (laplaceSolMap J x) : V)⟫_ℝ := real_inner_comm _ _
    _ = ⟪laplaceSolMap J x, (ritzProjV V_h (laplaceSolMap J x) : V)⟫_ℝ :=
        (apply_laplaceSolMap J x _).symm
    _ = ⟪(ritzProjV V_h (laplaceSolMap J x) : V),
          (ritzProjV V_h (laplaceSolMap J x) : V)⟫_ℝ :=
        (inner_ritzProjV_eq V_h (laplaceSolMap J x) (ritzProjV V_h (laplaceSolMap J x))).symm
    _ = ‖(ritzProjV V_h (laplaceSolMap J x) : V)‖ ^ 2 := real_inner_self_eq_norm_sq _

omit [CompleteSpace X] in
/-- Nonnegativity of the projected inverse quadratic form `0 ≤ ⟪J (R_h (S_𝒜 x)), x⟫_X`. -/
theorem inner_J_ritzProjV_laplaceSolMap_nonneg (J : V →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] (x : X) :
    0 ≤ ⟪J (ritzProjV V_h (laplaceSolMap J x) : V), x⟫_ℝ := by
  rw [inner_J_ritzProjV_laplaceSolMap_eq_norm_sq]
  exact sq_nonneg _

omit [CompleteSpace X] in
/-- Symmetry `⟪J (R_h (S_𝒜 x)), y⟫_X = ⟪J (R_h (S_𝒜 y)), x⟫_X` of the projected inverse term. -/
theorem inner_J_ritzProjV_laplaceSolMap_symm (J : V →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] (x y : X) :
    ⟪J (ritzProjV V_h (laplaceSolMap J x) : V), y⟫_ℝ =
      ⟪J (ritzProjV V_h (laplaceSolMap J y) : V), x⟫_ℝ := by
  calc
    ⟪J (ritzProjV V_h (laplaceSolMap J x) : V), y⟫_ℝ
      = ⟪y, J (ritzProjV V_h (laplaceSolMap J x) : V)⟫_ℝ := real_inner_comm _ _
    _ = ⟪laplaceSolMap J y, (ritzProjV V_h (laplaceSolMap J x) : V)⟫_ℝ :=
        (apply_laplaceSolMap J y _).symm
    _ = ⟪(ritzProjV V_h (laplaceSolMap J y) : V), laplaceSolMap J x⟫_ℝ :=
        (inner_ritzProjV_symm V_h (laplaceSolMap J y) (laplaceSolMap J x)).symm
    _ = ⟪laplaceSolMap J x, (ritzProjV V_h (laplaceSolMap J y) : V)⟫_ℝ := real_inner_comm _ _
    _ = ⟪x, J (ritzProjV V_h (laplaceSolMap J y) : V)⟫_ℝ := apply_laplaceSolMap J x _
    _ = ⟪J (ritzProjV V_h (laplaceSolMap J y) : V), x⟫_ℝ := real_inner_comm _ _

/-- Symmetry of the approximate bilinear form `approxBilinForm J Q V_h`. -/
theorem approxBilinForm_symm (J : V →L[ℝ] X) (Q : X →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] (u v : V) :
    approxBilinForm J Q V_h u v = approxBilinForm J Q V_h v u := by
  have hQ : ⟪(Q + Q.adjoint) (J u), J v⟫_ℝ = ⟪(Q + Q.adjoint) (J v), J u⟫_ℝ := by
    calc
      ⟪(Q + Q.adjoint) (J u), J v⟫_ℝ
        = ⟪Q (J u), J v⟫_ℝ + ⟪Q.adjoint (J u), J v⟫_ℝ := by simp [add_apply, inner_add_left]
      _ = ⟪J u, Q.adjoint (J v)⟫_ℝ + ⟪J u, Q (J v)⟫_ℝ := by
          rw [← ContinuousLinearMap.adjoint_inner_right Q,
            ContinuousLinearMap.adjoint_inner_left Q]
      _ = ⟪Q.adjoint (J v), J u⟫_ℝ + ⟪Q (J v), J u⟫_ℝ := by
          rw [real_inner_comm (Q.adjoint (J v)) (J u), real_inner_comm (Q (J v)) (J u)]
      _ = ⟪(Q + Q.adjoint) (J v), J u⟫_ℝ := by simp [add_apply, inner_add_left, add_comm]
  simp only [approxBilinForm_apply]
  rw [real_inner_comm u v, hQ, inner_J_ritzProjV_laplaceSolMap_symm]

end RitzAndApproxForm

/-! ### 2. Lemma 3.1: Lower Bound Between Minimal Eigenvalues -/

section Lemma31

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Decomposition `(A⁻¹ x, x)_X = (R_h A⁻¹ x, x)_X + ‖(I - R_h) A⁻¹ x‖_V^2` from the proof of
Lemma 3.1. -/
theorem inner_laplaceSolOp_eq_ritzProjV_add (J : V →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] (x : X) :
    ⟪laplaceSolOp J x, x⟫_ℝ =
      ⟪J (ritzProjV V_h (laplaceSolMap J x) : V), x⟫_ℝ +
        ‖laplaceSolMap J x - (ritzProjV V_h (laplaceSolMap J x) : V)‖ ^ 2 := by
  rw [real_inner_comm, inner_laplaceSolOp_self J x, norm_sq_eq_ritzProjV_add_sub V_h,
    inner_J_ritzProjV_laplaceSolMap_eq_norm_sq]

/-- Pointwise quadratic form inequality `a_h(u, u) ≤ ‖T u‖_X^2` for all `u ∈ V`. -/
theorem approxBilinForm_self_le_inner_opT (J : V →L[ℝ] X) (hJ : IsCompactOperator J)
    (hdense : DenseRange J) (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    (Q : X →L[ℝ] X) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] (u : V) :
    approxBilinForm J Q V_h u u ≤ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_opT_apply J hJ hdense hinf hJinj Q u u,
    inner_laplaceSolOp_eq_ritzProjV_add J V_h (Q.adjoint (J u)), approxBilinForm_apply]
  linarith [sq_nonneg ‖laplaceSolMap J (Q.adjoint (J u)) -
    (ritzProjV V_h (laplaceSolMap J (Q.adjoint (J u))) : V)‖]

/-- **Lemma 3.1**: the minimal eigenvalue `λ_min` of the projected problem (10) is a lower bound
for the minimal eigenvalue `λ'_min` of equation (4). -/
theorem transform_infinit_eigenvalue (J : V →L[ℝ] X) (hJ : IsCompactOperator J)
    (hdense : DenseRange J) (hinf : ¬ FiniteDimensional ℝ X) (hJinj : Function.Injective J)
    (Q : X →L[ℝ] X) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    {lamMin lamMin' : ℝ}
    (hlow : ∀ u : V, lamMin * ‖J u‖ ^ 2 ≤ approxBilinForm J Q V_h u u)
    (hglb : IsGLB ((fun u : V ↦ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2 / ‖J u‖ ^ 2) ''
      {u : V | u ≠ 0}) lamMin') :
    lamMin ≤ lamMin' := by
  refine hglb.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  have hJu_ne : J u ≠ 0 := fun h0 ↦ hu (hJinj (h0.trans (map_zero J).symm))
  have hJu_pos : 0 < ‖J u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hJu_ne)
  exact (le_div_iff₀ hJu_pos).mpr
    ((hlow u).trans (approxBilinForm_self_le_inner_opT J hJ hdense hinf hJinj Q V_h u))

end Lemma31

/-! ### 3. Matrix Pencil Equivalence for the Discretized Eigenvalue Problem -/

section MatrixPencil

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace V] [CompleteSpace X] in
/-- Stiffness matrix `D_{ij} = ⟪φ_j, φ_i⟫_V` in a basis `φ` of `V_h`. -/
def stiffnessMatD {V_h : Submodule ℝ V} {N : ℕ} (φ : Module.Basis (Fin N) ℝ V_h) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪(φ j : V), (φ i : V)⟫_ℝ

omit [CompleteSpace V] [CompleteSpace X] in
@[simp]
theorem stiffnessMatD_apply {V_h : Submodule ℝ V} {N : ℕ} (φ : Module.Basis (Fin N) ℝ V_h)
    (i j : Fin N) :
    stiffnessMatD φ i j = ⟪(φ j : V), (φ i : V)⟫_ℝ := by
  unfold stiffnessMatD
  rfl

omit [CompleteSpace V] [CompleteSpace X] in
/-- Mass matrix `L_{ij} = ⟪J φ_j, J φ_i⟫_X` in a basis `φ` of `V_h`. -/
def massMatL (J : V →L[ℝ] X) {V_h : Submodule ℝ V} {N : ℕ} (φ : Module.Basis (Fin N) ℝ V_h) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪J (φ j : V), J (φ i : V)⟫_ℝ

omit [CompleteSpace V] [CompleteSpace X] in
@[simp]
theorem massMatL_apply (J : V →L[ℝ] X) {V_h : Submodule ℝ V} {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V_h) (i j : Fin N) :
    massMatL J φ i j = ⟪J (φ j : V), J (φ i : V)⟫_ℝ := by
  unfold massMatL
  rfl

omit [CompleteSpace V] [CompleteSpace X] in
/-- Perturbation matrix `Q_{ij} = ⟪Q J φ_j, J φ_i⟫_X` in a basis `φ` of `V_h`. -/
def perturbMatQ (J : V →L[ℝ] X) (Q : X →L[ℝ] X) {V_h : Submodule ℝ V} {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V_h) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪Q (J (φ j : V)), J (φ i : V)⟫_ℝ

omit [CompleteSpace V] [CompleteSpace X] in
@[simp]
theorem perturbMatQ_apply (J : V →L[ℝ] X) (Q : X →L[ℝ] X) {V_h : Submodule ℝ V} {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V_h) (i j : Fin N) :
    perturbMatQ J Q φ i j = ⟪Q (J (φ j : V)), J (φ i : V)⟫_ℝ := by
  unfold perturbMatQ
  rfl

omit [CompleteSpace V] [CompleteSpace X] in
/-- The stiffness matrix `D` is symmetric positive definite. -/
theorem posDef_stiffnessMatD {V_h : Submodule ℝ V} {N : ℕ} (φ : Module.Basis (Fin N) ℝ V_h) :
    (stiffnessMatD φ).PosDef := by
  have h : IsCoercive.ritzStiffnessMatrix (innerSL ℝ (E := V)) φ = stiffnessMatD φ := by
    ext i j
    simp only [IsCoercive.ritzStiffnessMatrix_apply, stiffnessMatD_apply]
    rfl
  rw [← h]
  exact IsCoercive.posDef_ritzStiffnessMatrix isCoercive_innerSL_V
    (fun u v ↦ real_inner_comm v u) φ

/-- Basis matrix entry identity `a_h(φ_j, φ_i) = (D - (Q + Qᵀ) + Q D⁻¹ Qᵀ)_{ij}` relating
equation (11) to equation (12). -/
theorem approxBilinForm_basis_eq_matrix (J : V →L[ℝ] X) (Q : X →L[ℝ] X)
    {V_h : Submodule ℝ V} [FiniteDimensional ℝ V_h] {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V_h) (i j : Fin N) :
    approxBilinForm J Q V_h (φ j : V) (φ i : V) =
      (stiffnessMatD φ - (perturbMatQ J Q φ + (perturbMatQ J Q φ)ᵀ) +
        perturbMatQ J Q φ * (stiffnessMatD φ)⁻¹ * (perturbMatQ J Q φ)ᵀ) i j := by
  let D := stiffnessMatD φ
  let Qm := perturbMatQ J Q φ
  let wj : V_h := ritzProjV V_h (laplaceSolMap J (Q.adjoint (J (φ j : V))))
  let c : Fin N → ℝ := fun k ↦ φ.repr wj k
  have hwj_coe : (wj : V) = ∑ k : Fin N, c k • (φ k : V) := by
    have h1 := (congrArg Subtype.val (φ.sum_repr wj)).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1
  have hDc : ∀ m : Fin N, (D *ᵥ c) m = Qmᵀ m j := fun m ↦ by
    calc
      (D *ᵥ c) m = ∑ k : Fin N, ⟪(φ k : V), (φ m : V)⟫_ℝ * c k := by
          simp [D, Matrix.mulVec, dotProduct]
      _ = ⟪∑ k : Fin N, c k • (φ k : V), (φ m : V)⟫_ℝ := by
          simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
          exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = ⟪(wj : V), (φ m : V)⟫_ℝ := by rw [← hwj_coe]
      _ = ⟪laplaceSolMap J (Q.adjoint (J (φ j : V))), (φ m : V)⟫_ℝ :=
          inner_ritzProjV_eq V_h _ (φ m)
      _ = ⟪Q.adjoint (J (φ j : V)), J (φ m : V)⟫_ℝ := apply_laplaceSolMap J _ _
      _ = ⟪J (φ j : V), Q (J (φ m : V))⟫_ℝ := ContinuousLinearMap.adjoint_inner_left Q _ _
      _ = ⟪Q (J (φ m : V)), J (φ j : V)⟫_ℝ := real_inner_comm _ _
      _ = Qmᵀ m j := by simp [Qm]
  have hD_unit : IsUnit D.det := (posDef_stiffnessMatD φ).det_pos.ne'.isUnit
  have hc_eq : c = D⁻¹ *ᵥ (fun m ↦ Qmᵀ m j) := by
    calc
      c = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = (D⁻¹ * D) *ᵥ c := by rw [Matrix.nonsing_inv_mul D hD_unit]
      _ = D⁻¹ *ᵥ (D *ᵥ c) := (Matrix.mulVec_mulVec c D⁻¹ D).symm
      _ = D⁻¹ *ᵥ (fun m ↦ Qmᵀ m j) := congrArg (D⁻¹ *ᵥ ·) (funext hDc)
  have hterm2 : ⟪(Q + Q.adjoint) (J (φ j : V)), J (φ i : V)⟫_ℝ = (Qm + Qmᵀ) i j := by
    simp only [Matrix.add_apply, Matrix.transpose_apply, add_apply,
      inner_add_left, perturbMatQ_apply, Qm]
    congr 1
    rw [ContinuousLinearMap.adjoint_inner_left Q,
      real_inner_comm (Q (J (φ i : V))) (J (φ j : V))]
  have hterm3 :
      ⟪J (wj : V), Q.adjoint (J (φ i : V))⟫_ℝ = (Qm * D⁻¹ * Qmᵀ) i j := by
    calc
      ⟪J (wj : V), Q.adjoint (J (φ i : V))⟫_ℝ
        = ⟪J (∑ k : Fin N, c k • (φ k : V)), Q.adjoint (J (φ i : V))⟫_ℝ := by rw [hwj_coe]
      _ = ∑ k : Fin N, c k * ⟪J (φ k : V), Q.adjoint (J (φ i : V))⟫_ℝ := by
          simp only [map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real]
      _ = ∑ k : Fin N, Qm i k * c k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ContinuousLinearMap.adjoint_inner_right Q (J (φ k : V)) (J (φ i : V)), mul_comm]
          simp [Qm]
      _ = ∑ k : Fin N, Qm i k * (∑ m : Fin N, D⁻¹ k m * Qmᵀ m j) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [congrFun hc_eq k]
          simp [Matrix.mulVec, dotProduct]
      _ = ∑ k : Fin N, ∑ m : Fin N, Qm i k * D⁻¹ k m * Qmᵀ m j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ m : Fin N, (∑ k : Fin N, Qm i k * D⁻¹ k m) * Qmᵀ m j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul]
      _ = (Qm * D⁻¹ * Qmᵀ) i j := by
          simp only [Matrix.mul_apply]
  simp only [approxBilinForm_apply, Matrix.add_apply, Matrix.sub_apply]
  rw [hterm2, hterm3]
  rfl

/-- Equivalence between the discrete variational eigenvalue problem (11) on `V_h` and the matrix
pencil equation `(D - (Q + Qᵀ) + Q D⁻¹ Qᵀ) x = λ_h L x` (equation (12)). -/
theorem forall_approxBilinForm_eq_iff_matrix_pencil (J : V →L[ℝ] X) (Q : X →L[ℝ] X)
    {V_h : Submodule ℝ V} [FiniteDimensional ℝ V_h] {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V_h) (x : Fin N → ℝ) (lam_h : ℝ) :
    (∀ v_h ∈ V_h,
      approxBilinForm J Q V_h (∑ j, x j • (φ j : V)) v_h =
        lam_h * ⟪J (∑ j, x j • (φ j : V)), J v_h⟫_ℝ) ↔
      ((stiffnessMatD φ - (perturbMatQ J Q φ + (perturbMatQ J Q φ)ᵀ) +
        perturbMatQ J Q φ * (stiffnessMatD φ)⁻¹ * (perturbMatQ J Q φ)ᵀ) *ᵥ x =
        lam_h • (massMatL J φ *ᵥ x)) := by
  have hstiff :
      IsCoercive.ritzStiffnessMatrix (approxBilinForm J Q V_h) φ =
        stiffnessMatD φ - (perturbMatQ J Q φ + (perturbMatQ J Q φ)ᵀ) +
          perturbMatQ J Q φ * (stiffnessMatD φ)⁻¹ * (perturbMatQ J Q φ)ᵀ := by
    ext i j
    rw [IsCoercive.ritzStiffnessMatrix_apply]
    exact approxBilinForm_basis_eq_matrix J Q φ i j
  have hmass : IsCoercive.ritzMassMatrix J φ = massMatL J φ := by
    ext i j
    simp [IsCoercive.ritzMassMatrix_apply, massMatL_apply]
  rw [IsCoercive.forall_apply_eq_iff_ritzStiffnessMatrix_mulVec
    (approxBilinForm J Q V_h) J φ x lam_h, hstiff, hmass]

end MatrixPencil

/-! ### 4. Theorem 3.2: Verified Eigenvalue Inclusion via Shifted Bilinear Form -/

section Theorem32

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Shifted bilinear form `M_σ(u, v) = a_h(u, v) + σ ⟪J u, J v⟫_X` (equation (16)). -/
def shiftedBilinForm (J : V →L[ℝ] X) (Q : X →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] (σ : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  approxBilinForm J Q V_h + σ • ((innerSL ℝ (E := X)).bilinearComp J J : V →L[ℝ] V →L[ℝ] ℝ)

@[simp]
theorem shiftedBilinForm_apply (J : V →L[ℝ] X) (Q : X →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] (σ : ℝ) (u v : V) :
    shiftedBilinForm J Q V_h σ u v = approxBilinForm J Q V_h u v + σ * ⟪J u, J v⟫_ℝ := by
  simp [shiftedBilinForm]

/-- Symmetry of the shifted bilinear form `shiftedBilinForm J Q V_h σ`. -/
theorem shiftedBilinForm_symm (J : V →L[ℝ] X) (Q : X →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] (σ : ℝ) (u v : V) :
    shiftedBilinForm J Q V_h σ u v = shiftedBilinForm J Q V_h σ v u := by
  simp only [shiftedBilinForm_apply]
  rw [approxBilinForm_symm, real_inner_comm (J u) (J v)]

private lemma norm_sq_le_shiftedBilinForm_self (J : V →L[ℝ] X) (Q : X →L[ℝ] X)
    (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] {σ : ℝ} (hσ : ‖Q + Q.adjoint‖ < σ) (u : V) :
    ‖u‖ ^ 2 ≤ shiftedBilinForm J Q V_h σ u u := by
  have hQ_bound : ⟪(Q + Q.adjoint) (J u), J u⟫_ℝ ≤ ‖Q + Q.adjoint‖ * ⟪J u, J u⟫_ℝ := by
    calc
      ⟪(Q + Q.adjoint) (J u), J u⟫_ℝ
        ≤ ‖(Q + Q.adjoint) (J u)‖ * ‖J u‖ := real_inner_le_norm _ _
      _ ≤ (‖Q + Q.adjoint‖ * ‖J u‖) * ‖J u‖ :=
          mul_le_mul_of_nonneg_right ((Q + Q.adjoint).le_opNorm (J u)) (norm_nonneg _)
      _ = ‖Q + Q.adjoint‖ * ⟪J u, J u⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq]; ring
  have hJu_nonneg : 0 ≤ ⟪J u, J u⟫_ℝ := real_inner_self_nonneg
  have hshift_nonneg : 0 ≤ σ * ⟪J u, J u⟫_ℝ - ⟪(Q + Q.adjoint) (J u), J u⟫_ℝ := by
    nlinarith
  have hproj_nonneg :
      0 ≤ ⟪J (ritzProjV V_h (laplaceSolMap J (Q.adjoint (J u))) : V), Q.adjoint (J u)⟫_ℝ :=
    inner_J_ritzProjV_laplaceSolMap_nonneg J V_h (Q.adjoint (J u))
  rw [shiftedBilinForm_apply, approxBilinForm_apply, real_inner_self_eq_norm_sq]
  linarith

/-- **Theorem 3.2, Step 1**: whenever `‖Q + Q^*‖ < σ`, the shifted bilinear form
`shiftedBilinForm J Q V_h σ` is coercive on `V` with coercivity constant `1`. -/
theorem isCoercive_shiftedBilinForm (J : V →L[ℝ] X) (Q : X →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] {σ : ℝ} (hσ : ‖Q + Q.adjoint‖ < σ) :
    IsCoercive (shiftedBilinForm J Q V_h σ) :=
  ⟨1, zero_lt_one, fun u ↦ by
    rw [one_mul, ← sq]
    exact norm_sq_le_shiftedBilinForm_self J Q V_h hσ u⟩

/-- Explicit Liu projection constant `C_{M_σ}` defined in equation (13):
`C_{M_σ} := C_h * (1 + (‖σ I - (Q + Q^*)‖ + C_p^2 ‖Q‖^2) / (λ_h^{(1)} + σ))`. -/
def constantCMs (C_h C_p σ : ℝ) (Q : X →L[ℝ] X) (lam_h1 : ℝ) : ℝ :=
  C_h * (1 + (‖σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)‖ + C_p ^ 2 * ‖Q‖ ^ 2) /
    (lam_h1 + σ))

theorem constantCMs_def (C_h C_p σ : ℝ) (Q : X →L[ℝ] X) (lam_h1 : ℝ) :
    constantCMs C_h C_p σ Q lam_h1 =
      C_h * (1 + (‖σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)‖ + C_p ^ 2 * ‖Q‖ ^ 2) /
        (lam_h1 + σ)) := by
  unfold constantCMs
  rfl

omit [CompleteSpace X] in
private lemma norm_laplaceSolMap_le (J : V →L[ℝ] X) {C_p : ℝ} (hCp_nonneg : 0 ≤ C_p)
    (hCp : ∀ u : V, ‖J u‖ ≤ C_p * ‖u‖) (z : X) :
    ‖laplaceSolMap J z‖ ≤ C_p * ‖z‖ := by
  have hsq : ‖laplaceSolMap J z‖ ^ 2 ≤ (C_p * ‖z‖) * ‖laplaceSolMap J z‖ := by
    calc
      ‖laplaceSolMap J z‖ ^ 2
        = ⟪laplaceSolMap J z, laplaceSolMap J z⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪z, J (laplaceSolMap J z)⟫_ℝ := apply_laplaceSolMap J z _
      _ ≤ ‖z‖ * ‖J (laplaceSolMap J z)‖ := real_inner_le_norm _ _
      _ ≤ ‖z‖ * (C_p * ‖laplaceSolMap J z‖) :=
          mul_le_mul_of_nonneg_left (hCp _) (norm_nonneg z)
      _ = (C_p * ‖z‖) * ‖laplaceSolMap J z‖ := by ring
  rcases eq_or_ne ‖laplaceSolMap J z‖ 0 with h0 | hne
  · rw [h0]
    exact mul_nonneg hCp_nonneg (norm_nonneg z)
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) hne.symm)

/-- **Theorem 3.2, Step 2** (equation (19)): explicit `X`-norm error estimate
`‖J (I - R_{M_σ}) u‖_X^2 ≤ C_{M_σ}^2 M_σ((I - R_{M_σ}) u, (I - R_{M_σ}) u)` for the
`M_σ`-orthogonal Ritz projection `R_{M_σ}`. -/
theorem norm_sub_ritzProj_shiftedBilinForm_le (J : V →L[ℝ] X) (hJinj : Function.Injective J)
    (Q : X →L[ℝ] X) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (hN : 0 < Module.finrank ℝ V_h) {σ : ℝ} (hσ : ‖Q + Q.adjoint‖ < σ)
    {C_p C_h : ℝ} (hCp_nonneg : 0 ≤ C_p) (hCp : ∀ u : V, ‖J u‖ ≤ C_p * ‖u‖)
    (hCh_nonneg : 0 ≤ C_h)
    (hCh : ∀ u : V, ‖J (u - (ritzProjV V_h u : V))‖ ≤ C_h * ‖u - (ritzProjV V_h u : V)‖) :
    let hM := isCoercive_shiftedBilinForm J Q V_h hσ
    let hsymm := shiftedBilinForm_symm J Q V_h σ
    let lam_h1 := hM.ritzEigval hsymm J hJinj V_h ⟨0, hN⟩ - σ
    let C_Ms := constantCMs C_h C_p σ Q lam_h1
    ∀ u : V,
      ‖J (u - (hM.ritzProj V_h u : V))‖ ^ 2 ≤
        C_Ms ^ 2 *
          shiftedBilinForm J Q V_h σ (u - (hM.ritzProj V_h u : V))
            (u - (hM.ritzProj V_h u : V)) := by
  intro hM hsymm lam_h1 C_Ms u
  let μ1 : ℝ := hM.ritzEigval hsymm J hJinj V_h ⟨0, hN⟩
  have hμ1_pos : 0 < μ1 := hM.ritzEigval_zero_pos hsymm J hJinj V_h hN
  have hlam_eq : lam_h1 + σ = μ1 := sub_add_cancel μ1 σ
  let e : V := u - (ritzProjV V_h u : V)
  let wh : V_h := hM.ritzProj V_h e
  let ψ : X :=
    (σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)) (J e) +
      Q (J (ritzProjV V_h (laplaceSolMap J (Q.adjoint (J e))) : V))
  have hMwh : ∀ v_h : V_h, shiftedBilinForm J Q V_h σ (wh : V) (v_h : V) = ⟪ψ, J (v_h : V)⟫_ℝ := by
    intro v_h
    have he_ortho : ⟪e, (v_h : V)⟫_ℝ = 0 := inner_sub_ritzProjV_ortho V_h u v_h.2
    calc
      shiftedBilinForm J Q V_h σ (wh : V) (v_h : V)
        = shiftedBilinForm J Q V_h σ e (v_h : V) := hM.apply_ritzProj_eq V_h e v_h
      _ = ⟪e, (v_h : V)⟫_ℝ - ⟪(Q + Q.adjoint) (J e), J (v_h : V)⟫_ℝ +
            ⟪J (ritzProjV V_h (laplaceSolMap J (Q.adjoint (J e))) : V),
              Q.adjoint (J (v_h : V))⟫_ℝ + σ * ⟪J e, J (v_h : V)⟫_ℝ := by
          simp only [shiftedBilinForm_apply, approxBilinForm_apply]
      _ = (σ * ⟪J e, J (v_h : V)⟫_ℝ - ⟪(Q + Q.adjoint) (J e), J (v_h : V)⟫_ℝ) +
            ⟪Q (J (ritzProjV V_h (laplaceSolMap J (Q.adjoint (J e))) : V)), J (v_h : V)⟫_ℝ := by
          rw [he_ortho, ContinuousLinearMap.adjoint_inner_right Q]
          ring
      _ = ⟪ψ, J (v_h : V)⟫_ℝ := by
          simp only [ψ, inner_add_left, inner_sub_left, inner_smul_left,
            sub_apply, smul_apply, ContinuousLinearMap.id_apply, RCLike.conj_to_real]
  have hψ_bound :
      ‖ψ‖ ≤ (‖σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)‖ + C_p ^ 2 * ‖Q‖ ^ 2) * ‖J e‖ := by
    have h1 :
        ‖(σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)) (J e)‖ ≤
          ‖σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)‖ * ‖J e‖ :=
      (σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)).le_opNorm (J e)
    have h2 :
        ‖Q (J (ritzProjV V_h (laplaceSolMap J (Q.adjoint (J e))) : V))‖ ≤
          C_p ^ 2 * ‖Q‖ ^ 2 * ‖J e‖ := by
      calc
        ‖Q (J (ritzProjV V_h (laplaceSolMap J (Q.adjoint (J e))) : V))‖
          ≤ ‖Q‖ * ‖J (ritzProjV V_h (laplaceSolMap J (Q.adjoint (J e))) : V)‖ :=
            Q.le_opNorm _
        _ ≤ ‖Q‖ * (C_p * ‖(ritzProjV V_h (laplaceSolMap J (Q.adjoint (J e))) : V)‖) :=
            mul_le_mul_of_nonneg_left (hCp _) (norm_nonneg Q)
        _ ≤ ‖Q‖ * (C_p * ‖laplaceSolMap J (Q.adjoint (J e))‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_ritzProjV_le V_h _) hCp_nonneg) (norm_nonneg Q)
        _ ≤ ‖Q‖ * (C_p * (C_p * ‖Q.adjoint (J e)‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_laplaceSolMap_le J hCp_nonneg hCp _) hCp_nonneg)
              (norm_nonneg Q)
        _ ≤ ‖Q‖ * (C_p * (C_p * (‖Q.adjoint‖ * ‖J e‖))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Q.adjoint.le_opNorm (J e)) hCp_nonneg) hCp_nonneg)
              (norm_nonneg Q)
        _ = C_p ^ 2 * ‖Q‖ ^ 2 * ‖J e‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]; ring
    calc
      ‖ψ‖ ≤ ‖(σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)) (J e)‖ +
              ‖Q (J (ritzProjV V_h (laplaceSolMap J (Q.adjoint (J e))) : V))‖ :=
          norm_add_le _ _
      _ ≤ (‖σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)‖ + C_p ^ 2 * ‖Q‖ ^ 2) * ‖J e‖ := by
          linarith
  have hJwh_bound :
      ‖J (wh : V)‖ ≤
        ((‖σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)‖ + C_p ^ 2 * ‖Q‖ ^ 2) /
          (lam_h1 + σ)) * ‖J e‖ := by
    have hritz := hM.ritzEigval_mul_sq_le_apply_self hsymm J hJinj V_h ⟨0, hN⟩ wh.2
      (fun k hk ↦ absurd (show k.1 < 0 from hk) (Nat.not_lt_zero k.1))
    have hcs : μ1 * ‖J (wh : V)‖ ^ 2 ≤ ‖ψ‖ * ‖J (wh : V)‖ := by
      calc
        μ1 * ‖J (wh : V)‖ ^ 2 ≤ shiftedBilinForm J Q V_h σ (wh : V) (wh : V) := hritz
        _ = ⟪ψ, J (wh : V)⟫_ℝ := hMwh wh
        _ ≤ ‖ψ‖ * ‖J (wh : V)‖ := real_inner_le_norm _ _
    have hJwh_le_ψ : ‖J (wh : V)‖ ≤ ‖ψ‖ / μ1 := by
      rw [le_div_iff₀' hμ1_pos]
      rcases eq_or_ne ‖J (wh : V)‖ 0 with h0 | hne
      · rw [h0, mul_zero]
        exact norm_nonneg ψ
      · exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs)
          (lt_of_le_of_ne (norm_nonneg _) hne.symm)
    rw [hlam_eq, div_mul_eq_mul_div]
    exact hJwh_le_ψ.trans (div_le_div_of_nonneg_right hψ_bound hμ1_pos.le)
  have hsplit : u - (hM.ritzProj V_h u : V) = e - (wh : V) := by
    have hfix : (hM.ritzProj V_h (ritzProjV V_h u : V) : V) = (ritzProjV V_h u : V) :=
      hM.ritzProj_mem_eq_self V_h (ritzProjV V_h u).2
    have hlin : (wh : V) = (hM.ritzProj V_h u : V) - (ritzProjV V_h u : V) := by
      change (hM.ritzProj V_h (u - (ritzProjV V_h u : V)) : V) = _
      rw [map_sub, Submodule.coe_sub, hfix]
    rw [hlin]
    simp [e]
  have hCMs_nonneg : 0 ≤ C_Ms := by
    dsimp only [C_Ms, constantCMs]
    rw [hlam_eq]
    have hnum : 0 ≤ ‖σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)‖ + C_p ^ 2 * ‖Q‖ ^ 2 := by
      positivity
    exact mul_nonneg hCh_nonneg (by linarith [div_nonneg hnum hμ1_pos.le])
  have hnorm_le : ‖J (u - (hM.ritzProj V_h u : V))‖ ≤ C_Ms * ‖u - (hM.ritzProj V_h u : V)‖ := by
    have h1 : ‖J (u - (hM.ritzProj V_h u : V))‖ ≤ C_Ms * ‖e‖ := by
      calc
        ‖J (u - (hM.ritzProj V_h u : V))‖ = ‖J e - J (wh : V)‖ := by rw [hsplit, map_sub]
        _ ≤ ‖J e‖ + ‖J (wh : V)‖ := norm_sub_le _ _
        _ ≤ (1 + (‖σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)‖ + C_p ^ 2 * ‖Q‖ ^ 2) /
              (lam_h1 + σ)) * ‖J e‖ := by linarith
        _ ≤ (1 + (‖σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)‖ + C_p ^ 2 * ‖Q‖ ^ 2) /
              (lam_h1 + σ)) * (C_h * ‖e‖) := by
            refine mul_le_mul_of_nonneg_left (hCh u) ?_
            rw [hlam_eq]
            have hnum :
                0 ≤ ‖σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)‖ + C_p ^ 2 * ‖Q‖ ^ 2 := by
              positivity
            linarith [div_nonneg hnum hμ1_pos.le]
        _ = C_Ms * ‖e‖ := by dsimp only [C_Ms, constantCMs]; ring
    exact h1.trans (mul_le_mul_of_nonneg_left
      (norm_sub_ritzProjV_le_of_mem V_h u (hM.ritzProj V_h u).2) hCMs_nonneg)
  calc
    ‖J (u - (hM.ritzProj V_h u : V))‖ ^ 2
      ≤ (C_Ms * ‖u - (hM.ritzProj V_h u : V)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = C_Ms ^ 2 * ‖u - (hM.ritzProj V_h u : V)‖ ^ 2 := by ring
    _ ≤ C_Ms ^ 2 *
          shiftedBilinForm J Q V_h σ (u - (hM.ritzProj V_h u : V))
            (u - (hM.ritzProj V_h u : V)) :=
        mul_le_mul_of_nonneg_left (norm_sq_le_shiftedBilinForm_self J Q V_h hσ _) (sq_nonneg C_Ms)

/-- **Theorem 3.2** (equation (14)): verified two-sided eigenvalue inclusion
`(λ_h^{(i)} + σ) / (1 + C_{M_σ}^2 (λ_h^{(i)} + σ)) - σ ≤ λ^{(i)} ≤ λ_h^{(i)}`
for every `i : Fin (finrank ℝ V_h)`. -/
theorem computed_eigenvalue_inclusion (J : V →L[ℝ] X) (hJ : IsCompactOperator J)
    (hJinj : Function.Injective J) (hdense : DenseRange J) (hinf : ¬ FiniteDimensional ℝ X)
    (Q : X →L[ℝ] X) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (hN : 0 < Module.finrank ℝ V_h) {σ : ℝ} (hσ : ‖Q + Q.adjoint‖ < σ)
    {C_p C_h : ℝ} (hCp_nonneg : 0 ≤ C_p) (hCp : ∀ u : V, ‖J u‖ ≤ C_p * ‖u‖)
    (hCh_nonneg : 0 ≤ C_h)
    (hCh : ∀ u : V, ‖J (u - (ritzProjV V_h u : V))‖ ≤ C_h * ‖u - (ritzProjV V_h u : V)‖)
    (i : Fin (Module.finrank ℝ V_h)) :
    let hM := isCoercive_shiftedBilinForm J Q V_h hσ
    let hsymm := shiftedBilinForm_symm J Q V_h σ
    let lam_h1 := hM.ritzEigval hsymm J hJinj V_h ⟨0, hN⟩ - σ
    let C_Ms := constantCMs C_h C_p σ Q lam_h1
    let lam_i := hM.variationalEigval hsymm J hJ hdense hinf (i : ℕ) - σ
    let lam_hi := hM.ritzEigval hsymm J hJinj V_h i - σ
    (lam_hi + σ) / (1 + C_Ms ^ 2 * (lam_hi + σ)) - σ ≤ lam_i ∧ lam_i ≤ lam_hi := by
  intro hM hsymm lam_h1 C_Ms lam_i lam_hi
  have hμ1_pos : 0 < hM.ritzEigval hsymm J hJinj V_h ⟨0, hN⟩ :=
    hM.ritzEigval_zero_pos hsymm J hJinj V_h hN
  have hCMs_nonneg : 0 ≤ C_Ms := by
    dsimp only [C_Ms, constantCMs]
    rw [sub_add_cancel]
    have hnum : 0 ≤ ‖σ • ContinuousLinearMap.id ℝ X - (Q + Q.adjoint)‖ + C_p ^ 2 * ‖Q‖ ^ 2 := by
      positivity
    exact mul_nonneg hCh_nonneg (by linarith [div_nonneg hnum hμ1_pos.le])
  have hliu := hM.liu_eigenvalue_inclusion hsymm J hJ hJinj hdense hinf V_h hCMs_nonneg
    (norm_sub_ritzProj_shiftedBilinForm_le J hJinj Q V_h hN hσ hCp_nonneg hCp hCh_nonneg hCh) i
  have hlam_hi_eq : lam_hi + σ = hM.ritzEigval hsymm J hJinj V_h i := sub_add_cancel _ σ
  rw [hlam_hi_eq]
  dsimp only [lam_i, lam_hi]
  exact ⟨sub_le_sub_right hliu.1 σ, sub_le_sub_right hliu.2 σ⟩

end Theorem32

/-! ### 5. Remark 3.3: Positive Lower Bound and Temple–Lehmann–Goerisch Refinement -/

section Remark33

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma variationalEigval_sub_shift_mul_sq_le_approxBilinForm
    (J : V →L[ℝ] X) (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (Q : X →L[ℝ] X) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] {σ : ℝ} (hσ : ‖Q + Q.adjoint‖ < σ) (u : V) :
    ((isCoercive_shiftedBilinForm J Q V_h hσ).variationalEigval
      (shiftedBilinForm_symm J Q V_h σ) J hJ hdense hinf 0 - σ) * ‖J u‖ ^ 2 ≤
      approxBilinForm J Q V_h u u := by
  have h0 := (isCoercive_shiftedBilinForm J Q V_h hσ).variationalEigval_mul_sq_le_apply_self
    (shiftedBilinForm_symm J Q V_h σ) J hJ hdense hinf (i := 0) (v := u)
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
  rw [shiftedBilinForm_apply, real_inner_self_eq_norm_sq] at h0
  linarith

/-- **Remark 3.3, Part 1**: when the Theorem 3.2 lower bound for `i = 0` is strictly positive, it
yields a positive coercivity lower bound for `‖T u‖_X^2` on `V`. -/
theorem pos_lowerBound_of_computed_theorem (J : V →L[ℝ] X) (hJ : IsCompactOperator J)
    (hJinj : Function.Injective J) (hdense : DenseRange J) (hinf : ¬ FiniteDimensional ℝ X)
    (Q : X →L[ℝ] X) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (hN : 0 < Module.finrank ℝ V_h) {σ : ℝ} (hσ : ‖Q + Q.adjoint‖ < σ)
    {C_p C_h : ℝ} (hCp_nonneg : 0 ≤ C_p) (hCp : ∀ u : V, ‖J u‖ ≤ C_p * ‖u‖)
    (hCh_nonneg : 0 ≤ C_h)
    (hCh : ∀ u : V, ‖J (u - (ritzProjV V_h u : V))‖ ≤ C_h * ‖u - (ritzProjV V_h u : V)‖)
    (_hpos :
      let hM := isCoercive_shiftedBilinForm J Q V_h hσ
      let hsymm := shiftedBilinForm_symm J Q V_h σ
      let lam_h0 := hM.ritzEigval hsymm J hJinj V_h ⟨0, hN⟩ - σ
      let C_Ms := constantCMs C_h C_p σ Q lam_h0
      0 < (lam_h0 + σ) / (1 + C_Ms ^ 2 * (lam_h0 + σ)) - σ) (u : V) :
    let hM := isCoercive_shiftedBilinForm J Q V_h hσ
    let hsymm := shiftedBilinForm_symm J Q V_h σ
    let lam_h0 := hM.ritzEigval hsymm J hJinj V_h ⟨0, hN⟩ - σ
    let C_Ms := constantCMs C_h C_p σ Q lam_h0
    ((lam_h0 + σ) / (1 + C_Ms ^ 2 * (lam_h0 + σ)) - σ) * ‖J u‖ ^ 2 ≤
      ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2 := by
  intro hM hsymm lam_h0 C_Ms
  have hcomp := (computed_eigenvalue_inclusion J hJ hJinj hdense hinf Q V_h hN hσ
    hCp_nonneg hCp hCh_nonneg hCh ⟨0, hN⟩).1
  calc
    ((lam_h0 + σ) / (1 + C_Ms ^ 2 * (lam_h0 + σ)) - σ) * ‖J u‖ ^ 2
      ≤ (hM.variationalEigval hsymm J hJ hdense hinf 0 - σ) * ‖J u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcomp (sq_nonneg ‖J u‖)
    _ ≤ approxBilinForm J Q V_h u u :=
        variationalEigval_sub_shift_mul_sq_le_approxBilinForm J hJ hdense hinf Q V_h hσ u
    _ ≤ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2 :=
        approxBilinForm_self_le_inner_opT J hJ hdense hinf hJinj Q V_h u

/-- For `w ∈ 𝒟(A)`, `approxBilinForm J Q V_h w v` is represented in `X` by
`r = A w - (Q + Q^*) J w + Q (J (R_h (S_𝒜 (Q^* (J w)))))`. -/
theorem approxBilinForm_domA_eq_inner (J : V →L[ℝ] X) (Q : X →L[ℝ] X)
    (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] (w : domA J) (v : V) :
    approxBilinForm J Q V_h (w : V) v =
      ⟪applyA J w - (Q + Q.adjoint) (J (w : V)) +
        Q (J (ritzProjV V_h (laplaceSolMap J (Q.adjoint (J (w : V)))) : V)), J v⟫_ℝ := by
  simp only [approxBilinForm_apply, inner_add_left, inner_sub_left]
  rw [applyA_spec J w v, ContinuousLinearMap.adjoint_inner_right Q]

/-- **Remark 3.3, Part 2**: Temple–Lehmann–Goerisch spectral-gap refinement bound for the minimal
eigenvalue `λ^{(0)} = μ_{σ,0} - σ` of `approxBilinForm`. -/
theorem temple_lower_bound_shifted (J : V →L[ℝ] X) (hJ : IsCompactOperator J)
    (hdense : DenseRange J) (hinf : ¬ FiniteDimensional ℝ X) (Q : X →L[ℝ] X)
    (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] {σ : ℝ} (hσ : ‖Q + Q.adjoint‖ < σ)
    {w : V} (hw : J w ≠ 0) {r : X}
    (hr : ∀ v : V, approxBilinForm J Q V_h w v = ⟪r, J v⟫_ℝ)
    {ν : ℝ} (hην : approxBilinForm J Q V_h w w / ‖J w‖ ^ 2 < ν)
    (hν :
      ν + σ ≤
        (isCoercive_shiftedBilinForm J Q V_h hσ).variationalEigval
          (shiftedBilinForm_symm J Q V_h σ) J hJ hdense hinf 1) :
    approxBilinForm J Q V_h w w / ‖J w‖ ^ 2 -
        ‖r - (approxBilinForm J Q V_h w w / ‖J w‖ ^ 2) • J w‖ ^ 2 /
          (‖J w‖ ^ 2 * (ν - approxBilinForm J Q V_h w w / ‖J w‖ ^ 2)) ≤
      (isCoercive_shiftedBilinForm J Q V_h hσ).variationalEigval
        (shiftedBilinForm_symm J Q V_h σ) J hJ hdense hinf 0 - σ := by
  let hM := isCoercive_shiftedBilinForm J Q V_h hσ
  let hsymm := shiftedBilinForm_symm J Q V_h σ
  let η : ℝ := approxBilinForm J Q V_h w w / ‖J w‖ ^ 2
  have hJw_pos : 0 < ‖J w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)
  have hησ : shiftedBilinForm J Q V_h σ w w / ‖J w‖ ^ 2 = η + σ := by
    rw [shiftedBilinForm_apply, real_inner_self_eq_norm_sq, add_div,
      mul_div_cancel_right₀ σ hJw_pos.ne']
  have hrσ : ∀ v : V, shiftedBilinForm J Q V_h σ w v = ⟪r + σ • J w, J v⟫_ℝ := fun v ↦ by
    rw [shiftedBilinForm_apply, hr v, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hres :
      r + σ • J w - (shiftedBilinForm J Q V_h σ w w / ‖J w‖ ^ 2) • J w = r - η • J w := by
    rw [hησ, add_smul]
    abel
  have hησ_lt : shiftedBilinForm J Q V_h σ w w / ‖J w‖ ^ 2 < ν + σ := by
    have hη_lt : η < ν := hην
    linarith
  have htemple := hM.temple_lower_bound hsymm J hJ hdense hinf hw hrσ hησ_lt hν
  rw [hres, hησ] at htemple
  have hgap : ν + σ - (η + σ) = ν - η := by ring
  rw [hgap] at htemple
  change η + σ - ‖r - η • J w‖ ^ 2 / (‖J w‖ ^ 2 * (ν - η)) ≤
    hM.variationalEigval hsymm J hJ hdense hinf 0 at htemple
  change η - ‖r - η • J w‖ ^ 2 / (‖J w‖ ^ 2 * (ν - η)) ≤
    hM.variationalEigval hsymm J hJ hdense hinf 0 - σ
  linarith

/-- Consequence of `temple_lower_bound_shifted` and Lemma 3.1 (`approxBilinForm_self_le_inner_opT`):
Temple–Lehmann–Goerisch quadratic lower bound for `‖T u‖_X^2` on `V`. -/
theorem temple_opT_lower_bound (J : V →L[ℝ] X) (hJ : IsCompactOperator J)
    (hJinj : Function.Injective J) (hdense : DenseRange J) (hinf : ¬ FiniteDimensional ℝ X)
    (Q : X →L[ℝ] X) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    {σ : ℝ} (hσ : ‖Q + Q.adjoint‖ < σ) {w : V} (hw : J w ≠ 0) {r : X}
    (hr : ∀ v : V, approxBilinForm J Q V_h w v = ⟪r, J v⟫_ℝ)
    {ν : ℝ} (hην : approxBilinForm J Q V_h w w / ‖J w‖ ^ 2 < ν)
    (hν :
      ν + σ ≤
        (isCoercive_shiftedBilinForm J Q V_h hσ).variationalEigval
          (shiftedBilinForm_symm J Q V_h σ) J hJ hdense hinf 1) (u : V) :
    (approxBilinForm J Q V_h w w / ‖J w‖ ^ 2 -
        ‖r - (approxBilinForm J Q V_h w w / ‖J w‖ ^ 2) • J w‖ ^ 2 /
          (‖J w‖ ^ 2 * (ν - approxBilinForm J Q V_h w w / ‖J w‖ ^ 2))) * ‖J u‖ ^ 2 ≤
      ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2 := by
  have htemple := temple_lower_bound_shifted J hJ hdense hinf Q V_h hσ hw hr hην hν
  calc
    (approxBilinForm J Q V_h w w / ‖J w‖ ^ 2 -
        ‖r - (approxBilinForm J Q V_h w w / ‖J w‖ ^ 2) • J w‖ ^ 2 /
          (‖J w‖ ^ 2 * (ν - approxBilinForm J Q V_h w w / ‖J w‖ ^ 2))) * ‖J u‖ ^ 2
      ≤ ((isCoercive_shiftedBilinForm J Q V_h hσ).variationalEigval
          (shiftedBilinForm_symm J Q V_h σ) J hJ hdense hinf 0 - σ) * ‖J u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right htemple (sq_nonneg ‖J u‖)
    _ ≤ approxBilinForm J Q V_h u u :=
        variationalEigval_sub_shift_mul_sq_le_approxBilinForm J hJ hdense hinf Q V_h hσ u
    _ ≤ ‖opT J hJ hdense hinf hJinj Q u‖ ^ 2 :=
        approxBilinForm_self_le_inner_opT J hJ hdense hinf hJinj Q V_h u

end Remark33

end Papers.arxiv_1910_02200

end
