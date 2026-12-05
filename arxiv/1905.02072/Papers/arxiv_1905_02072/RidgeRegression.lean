module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth D. Harris, "Characterizing the
   invariances of learning algorithms using category theory", arXiv:1905.02072 (v1),
   https://arxiv.org/abs/1905.02072. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_02072.LinearRegression

/-!
# Invariances of Ridge Regression and Categorical Comparison

This module formalizes Section 3.1 (`main.tex:176–196`) and Section 4 (`main.tex:197–204`) of
Kenneth D. Harris's categorical characterization of learning-algorithm invariances
(`arXiv:1905.02072v1`).

## Main declarations

* `ridgeGram`, `ridgeGramEquiv`, and `ridgePredictor`: coordinate-free ridge operator
  `y ∘ₗ x† ∘ₗ (x ∘ₗ x† + λ • id)⁻¹` well-defined for all `λ > 0` without any rank assumption on
  `x` (`main.tex:188–191`).
* `frobeniusNormSq`, `frobeniusNormSq_indep_basis`, and `ridgeError`: basis-independent squared
  Frobenius norm `‖g‖_{Fro}^2` and penalized sum-squared objective
  `E_λ(g) = ∑ i, ‖y_i - g(x_i)‖^2 + λ ‖g‖_{Fro}^2` (`eq:ridregerr`, `main.tex:182`).
* `ridgeError_eq_add`, `ridgePredictor_le_ridgeError`, and `ridgePredictor_unique_minimizer`:
  quadratic decomposition and unconditional unique global optimality of `ridgePredictor` for
  every `λ > 0` (`main.tex:180–191`).
* `ridgeMatrixSol` and `ridgePredictor_eq_ridgeMatrixSol`: exact equivalence between
  `ridgePredictor` and the closed-form matrix solution `(Xᵀ X + λ 1_p)⁻¹ Xᵀ Y`
  (`eq:ridregsol`, `main.tex:189`).
* `ridgeAlgorithm` and `ridgeAlgorithm_isInvariant`: proof that ridge regression (`λ > 0`) is an
  invariant learning algorithm (`IsInvariantAlgorithm`) for predictor category `FinEucMono`,
  target category `FinVecCat`, and contravariant index category `FinEucEpi` (equivalently
  covariant `FinEucMono` via `ridgeAlgorithmCovariant_isInvariant`, `main.tex:193–199`).
* `ridge1DScalar`, `ridgePredictor_std1_apply`, `ridge1DScalar_scaling_eq_iff`, and
  `ridge_not_dinatural_finVecIso`: 1D single-sample scaling analysis (`main.tex:193`) proving
  that ridge regression (`λ > 0`) is not invariant under arbitrary invertible linear maps of `X`.
* `learning_invariance_characterization_summary`: complete Section 4 synthesis theorem comparing
  ordinary least squares and ridge regression (`main.tex:199–202`).
-/

public section

namespace Papers.arxiv_1905_02072

open CategoryTheory
open scoped CategoryTheory.Prod Matrix RealInnerProductSpace

universe w

section CoordinateFreeRidge

variable {I : Type w} [NormedAddCommGroup I] [InnerProductSpace ℝ I] [FiniteDimensional ℝ I]
variable {X : Type w} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable {Y : Type w} [AddCommGroup Y] [Module ℝ Y]

/-- Regularized Gram operator `x ∘ₗ x† + λ • id : X →ₗ[ℝ] X` (`main.tex:189`). -/
@[expose]
noncomputable def ridgeGram (lam : ℝ) (x : I →ₗ[ℝ] X) : X →ₗ[ℝ] X :=
  x ∘ₗ x.adjoint + lam • LinearMap.id

theorem ridgeGram_def (lam : ℝ) (x : I →ₗ[ℝ] X) :
    ridgeGram lam x = x ∘ₗ x.adjoint + lam • LinearMap.id :=
  rfl

theorem ridgeGram_inner_self (lam : ℝ) (x : I →ₗ[ℝ] X) (u : X) :
    ⟪u, ridgeGram lam x u⟫ = ‖x.adjoint u‖ ^ 2 + lam * ‖u‖ ^ 2 := by
  rw [ridgeGram, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_add_right, real_inner_smul_right, ← LinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- For every `λ > 0`, `ridgeGram λ x` is bijective on finite-dimensional `X` with no rank
assumption on `x` (`main.tex:191`). -/
theorem ridgeGram_bijective {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) :
    Function.Bijective (ridgeGram lam x) := by
  have hinj : Function.Injective (ridgeGram lam x) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hinner := ridgeGram_inner_self lam x u
    rw [hu, inner_zero_right] at hinner
    have ha_nn : 0 ≤ ‖x.adjoint u‖ ^ 2 := sq_nonneg _
    have hu_nn : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    have hu_sq : ‖u‖ ^ 2 = 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu_sq)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Linear equivalence `X ≃ₗ[ℝ] X` induced by `ridgeGram λ x` for `λ > 0`. -/
@[expose]
noncomputable def ridgeGramEquiv {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) : X ≃ₗ[ℝ] X :=
  LinearEquiv.ofBijective (ridgeGram lam x) (ridgeGram_bijective hlam x)

@[simp]
theorem ridgeGram_comp_symm {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) :
    ridgeGram lam x ∘ₗ (ridgeGramEquiv hlam x).symm.toLinearMap = LinearMap.id := by
  ext u
  exact (ridgeGramEquiv hlam x).apply_symm_apply u

@[simp]
theorem symm_comp_ridgeGram {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) :
    (ridgeGramEquiv hlam x).symm.toLinearMap ∘ₗ ridgeGram lam x = LinearMap.id := by
  ext u
  exact (ridgeGramEquiv hlam x).symm_apply_apply u

/-- Coordinate-free regularized right operator `x† ∘ₗ (x ∘ₗ x† + λ • id)⁻¹ : X →ₗ[ℝ] I`. -/
@[expose]
noncomputable def ridgeRightOperator {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) : X →ₗ[ℝ] I :=
  x.adjoint ∘ₗ (ridgeGramEquiv hlam x).symm.toLinearMap

theorem ridgeRightOperator_def {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) :
    ridgeRightOperator hlam x = x.adjoint ∘ₗ (ridgeGramEquiv hlam x).symm.toLinearMap :=
  rfl

/-- Coordinate-free ridge regression predictor `y ∘ₗ x† ∘ₗ (x ∘ₗ x† + λ • id)⁻¹ : X →ₗ[ℝ] Y`
(`eq:ridregsol`, `main.tex:189`). -/
@[expose]
noncomputable def ridgePredictor {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y) :
    X →ₗ[ℝ] Y :=
  y ∘ₗ ridgeRightOperator hlam x

theorem ridgePredictor_def {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y) :
    ridgePredictor hlam x y = y ∘ₗ ridgeRightOperator hlam x :=
  rfl

@[simp]
theorem ridgePredictor_apply {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y)
    (u : X) :
    ridgePredictor hlam x y u = y (ridgeRightOperator hlam x u) :=
  rfl

/-- Normal equation for ridge regression: `(y - f ∘ x) ∘ x† = λ • f` (`main.tex:182–190`). -/
theorem ridgePredictor_normal_eq {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y) :
    (y - ridgePredictor hlam x y ∘ₗ x) ∘ₗ x.adjoint = lam • ridgePredictor hlam x y := by
  ext u
  let S := (ridgeGramEquiv hlam x).symm.toLinearMap
  have hS := LinearMap.congr_fun (symm_comp_ridgeGram hlam x) u
  simp only [ridgeGram, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul] at hS
  have hdiff : u - S (x (x.adjoint u)) = lam • S u := by
    have hS' : S (x (x.adjoint u)) + lam • S u = u := hS
    calc
      u - S (x (x.adjoint u)) = (S (x (x.adjoint u)) + lam • S u) - S (x (x.adjoint u)) := by
        rw [hS']
      _ = lam • S u := add_sub_cancel_left _ _
  change y (x.adjoint u) - y (x.adjoint (S (x (x.adjoint u)))) = lam • y (x.adjoint (S u))
  calc
    y (x.adjoint u) - y (x.adjoint (S (x (x.adjoint u))))
      = y (x.adjoint (u - S (x (x.adjoint u)))) := by rw [map_sub, map_sub]
    _ = y (x.adjoint (lam • S u)) := by rw [hdiff]
    _ = lam • y (x.adjoint (S u)) := by rw [map_smul, map_smul]

end CoordinateFreeRidge

section FrobeniusAndOptimality

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
variable {I : Type w} [NormedAddCommGroup I] [InnerProductSpace ℝ I] [FiniteDimensional ℝ I]
variable {X : Type w} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable {Y : Type w} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Squared Frobenius (Hilbert–Schmidt) norm `‖g‖_{Fro}^2 = ∑ j, ‖g (bX j)‖ ^ 2` of a linear map
`g : X →ₗ[ℝ] Y` (`main.tex:182–185`). -/
@[expose]
noncomputable def frobeniusNormSq (bX : OrthonormalBasis κ ℝ X) (g : X →ₗ[ℝ] Y) : ℝ :=
  ∑ j : κ, ‖g (bX j)‖ ^ 2

omit [FiniteDimensional ℝ X] in
theorem frobeniusNormSq_nonneg (bX : OrthonormalBasis κ ℝ X) (g : X →ₗ[ℝ] Y) :
    0 ≤ frobeniusNormSq bX g :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [FiniteDimensional ℝ X] in
/-- `frobeniusNormSq` is independent of the choice of orthonormal basis of `X`. -/
theorem frobeniusNormSq_indep_basis (b₁ : OrthonormalBasis κ ℝ X)
    (b₂ : OrthonormalBasis κ' ℝ X) (g : X →ₗ[ℝ] Y) :
    frobeniusNormSq b₁ g = frobeniusNormSq b₂ g := by
  unfold frobeniusNormSq
  have hexp : ∀ j : κ,
      ‖g (b₁ j)‖ ^ 2 =
        ∑ k₁ : κ', ∑ k₂ : κ',
          ⟪b₂ k₁, b₁ j⟫ * ⟪b₂ k₂, b₁ j⟫ * ⟪g (b₂ k₁), g (b₂ k₂)⟫ := by
    intro j
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← b₂.sum_repr' (b₁ j)]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [map_smul, real_inner_smul_right]
    ring
  calc
    ∑ j : κ, ‖g (b₁ j)‖ ^ 2
      = ∑ j : κ, ∑ k₁ : κ', ∑ k₂ : κ',
          ⟪b₂ k₁, b₁ j⟫ * ⟪b₂ k₂, b₁ j⟫ * ⟪g (b₂ k₁), g (b₂ k₂)⟫ :=
          Finset.sum_congr rfl fun j _ ↦ hexp j
    _ = ∑ k₁ : κ', ∑ j : κ, ∑ k₂ : κ',
          ⟪b₂ k₁, b₁ j⟫ * ⟪b₂ k₂, b₁ j⟫ * ⟪g (b₂ k₁), g (b₂ k₂)⟫ := Finset.sum_comm
    _ = ∑ k₁ : κ', ∑ k₂ : κ',
          (∑ j : κ, ⟪b₂ k₁, b₁ j⟫ * ⟪b₂ k₂, b₁ j⟫) * ⟪g (b₂ k₁), g (b₂ k₂)⟫ := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [← Finset.sum_mul]
    _ = ∑ k₁ : κ', ∑ k₂ : κ', ⟪b₂ k₁, b₂ k₂⟫ * ⟪g (b₂ k₁), g (b₂ k₂)⟫ := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
          congr 1
          have hparseval :
              ∑ j : κ, ⟪b₂ k₁, b₁ j⟫ * ⟪b₂ k₂, b₁ j⟫ =
                ⟪b₂ k₁, ∑ j : κ, ⟪b₁ j, b₂ k₂⟫ • b₁ j⟫ := by
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_smul_right, real_inner_comm (b₁ j) (b₂ k₂)]
            ring
          rw [hparseval, b₁.sum_repr' (b₂ k₂)]
    _ = ∑ k₁ : κ', ‖g (b₂ k₁)‖ ^ 2 := by
          classical
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_eq_single k₁]
          · have h1 : ⟪b₂ k₁, b₂ k₁⟫ = 1 := by
              rw [real_inner_self_eq_norm_sq, b₂.orthonormal.1 k₁, one_pow]
            rw [h1, one_mul, real_inner_self_eq_norm_sq]
          · intro k₂ _ hk₂
            rw [b₂.orthonormal.2 (Ne.symm hk₂), zero_mul]
          · intro hk₁
            exact False.elim (hk₁ (Finset.mem_univ k₁))

/-- Penalized sum-squared objective `E_λ(g) = ∑ i, ‖y_i - g(x_i)‖ ^ 2 + λ ‖g‖_{Fro} ^ 2`
(`eq:ridregerr`, `main.tex:182`). -/
@[expose]
noncomputable def ridgeError (bI : OrthonormalBasis ι ℝ I) (bX : OrthonormalBasis κ ℝ X)
    (lam : ℝ) (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y) (g : X →ₗ[ℝ] Y) : ℝ :=
  olsSumSqError bI x y g + lam * frobeniusNormSq bX g

/-- Cross-term cancellation identity for `ridgePredictor` (`main.tex:182–191`). -/
theorem ridgeResidual_inner_eq (bI : OrthonormalBasis ι ℝ I) (bX : OrthonormalBasis κ ℝ X)
    {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y) (h : X →ₗ[ℝ] Y) :
    ∑ i : ι, ⟪y (bI i) - ridgePredictor hlam x y (x (bI i)), h (x (bI i))⟫ =
      lam * ∑ j : κ, ⟪ridgePredictor hlam x y (bX j), h (bX j)⟫ := by
  let f := ridgePredictor hlam x y
  let r : I →ₗ[ℝ] Y := y - f ∘ₗ x
  have hnorm_eq := ridgePredictor_normal_eq hlam x y
  have step1 : ∀ i : ι,
      ⟪r (bI i), h (x (bI i))⟫ =
        ∑ j : κ, ⟪bI i, x.adjoint (bX j)⟫ * ⟪r (bI i), h (bX j)⟫ := by
    intro i
    conv_lhs => rw [← bX.sum_repr' (x (bI i))]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_right, ← LinearMap.adjoint_inner_left x (bI i) (bX j),
      real_inner_comm (x.adjoint (bX j)) (bI i)]
  have hsum :
      ∑ i : ι, ⟪y (bI i) - f (x (bI i)), h (x (bI i))⟫ =
        ∑ i : ι, ∑ j : κ, ⟪bI i, x.adjoint (bX j)⟫ * ⟪r (bI i), h (bX j)⟫ :=
    Finset.sum_congr rfl fun i _ ↦ step1 i
  rw [hsum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have step2 :
      ∑ i : ι, ⟪bI i, x.adjoint (bX j)⟫ * ⟪r (bI i), h (bX j)⟫ =
        ⟪r (∑ i : ι, ⟪bI i, x.adjoint (bX j)⟫ • bI i), h (bX j)⟫ := by
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left]
  rw [step2, bI.sum_repr' (x.adjoint (bX j))]
  have hrj := LinearMap.congr_fun hnorm_eq (bX j)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hrj
  change ⟪(y - f ∘ₗ x) (x.adjoint (bX j)), h (bX j)⟫ = lam * ⟪f (bX j), h (bX j)⟫
  rw [hrj, real_inner_smul_left]

/-- Exact quadratic decomposition of `ridgeError` around `ridgePredictor` (`main.tex:182–191`). -/
theorem ridgeError_eq_add (bI : OrthonormalBasis ι ℝ I) (bX : OrthonormalBasis κ ℝ X)
    {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y) (g : X →ₗ[ℝ] Y) :
    ridgeError bI bX lam x y g =
      ridgeError bI bX lam x y (ridgePredictor hlam x y) +
        ∑ i : ι, ‖(ridgePredictor hlam x y - g) (x (bI i))‖ ^ 2 +
        lam * frobeniusNormSq bX (ridgePredictor hlam x y - g) := by
  let f := ridgePredictor hlam x y
  let h := f - g
  have hdata :
      olsSumSqError bI x y g =
        olsSumSqError bI x y f + ∑ i : ι, ‖h (x (bI i))‖ ^ 2 +
          2 * ∑ i : ι, ⟪y (bI i) - f (x (bI i)), h (x (bI i))⟫ := by
    rw [olsSumSqError_def, olsSumSqError_def]
    have hp : ∀ i : ι,
        ‖y (bI i) - g (x (bI i))‖ ^ 2 =
          (‖y (bI i) - f (x (bI i))‖ ^ 2 + ‖h (x (bI i))‖ ^ 2) +
            2 * ⟪y (bI i) - f (x (bI i)), h (x (bI i))⟫ := by
      intro i
      have hsp : y (bI i) - g (x (bI i)) = (y (bI i) - f (x (bI i))) + h (x (bI i)) := by
        simp only [h, LinearMap.sub_apply]
        abel
      rw [hsp, norm_add_sq_real]
      ring
    calc
      ∑ i : ι, ‖y (bI i) - g (x (bI i))‖ ^ 2
        = ∑ i : ι, ((‖y (bI i) - f (x (bI i))‖ ^ 2 + ‖h (x (bI i))‖ ^ 2) +
            2 * ⟪y (bI i) - f (x (bI i)), h (x (bI i))⟫) :=
            Finset.sum_congr rfl fun i _ ↦ hp i
      _ = (∑ i : ι, ‖y (bI i) - f (x (bI i))‖ ^ 2 + ∑ i : ι, ‖h (x (bI i))‖ ^ 2) +
            2 * ∑ i : ι, ⟪y (bI i) - f (x (bI i)), h (x (bI i))⟫ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfrob :
      frobeniusNormSq bX g =
        frobeniusNormSq bX f + frobeniusNormSq bX h -
          2 * ∑ j : κ, ⟪f (bX j), h (bX j)⟫ := by
    unfold frobeniusNormSq
    have hp : ∀ j : κ,
        ‖g (bX j)‖ ^ 2 =
          (‖f (bX j)‖ ^ 2 + ‖h (bX j)‖ ^ 2) - 2 * ⟪f (bX j), h (bX j)⟫ := by
      intro j
      have hsp : g (bX j) = f (bX j) - h (bX j) := by
        simp only [h, LinearMap.sub_apply]
        abel
      rw [hsp, norm_sub_sq_real]
      ring
    calc
      ∑ j : κ, ‖g (bX j)‖ ^ 2
        = ∑ j : κ, ((‖f (bX j)‖ ^ 2 + ‖h (bX j)‖ ^ 2) - 2 * ⟪f (bX j), h (bX j)⟫) :=
            Finset.sum_congr rfl fun j _ ↦ hp j
      _ = (∑ j : κ, ‖f (bX j)‖ ^ 2 + ∑ j : κ, ‖h (bX j)‖ ^ 2) -
            2 * ∑ j : κ, ⟪f (bX j), h (bX j)⟫ := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold ridgeError
  rw [hdata, hfrob, ridgeResidual_inner_eq bI bX hlam x y h]
  ring

/-- `ridgePredictor` globally minimizes `ridgeError` for every `λ > 0` (`main.tex:182–191`). -/
theorem ridgePredictor_le_ridgeError (bI : OrthonormalBasis ι ℝ I) (bX : OrthonormalBasis κ ℝ X)
    {lam : ℝ} (hlam : 0 < lam) (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y) (g : X →ₗ[ℝ] Y) :
    ridgeError bI bX lam x y (ridgePredictor hlam x y) ≤ ridgeError bI bX lam x y g := by
  rw [ridgeError_eq_add bI bX hlam x y g]
  have hd_nn : 0 ≤ ∑ i : ι, ‖(ridgePredictor hlam x y - g) (x (bI i))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hf_nn : 0 ≤ frobeniusNormSq bX (ridgePredictor hlam x y - g) :=
    frobeniusNormSq_nonneg bX _
  nlinarith

/-- For every `λ > 0`, `ridgePredictor` is the unique global minimizer of `ridgeError` without any
rank requirement on `x` (`main.tex:191`). -/
theorem ridgePredictor_unique_minimizer (bI : OrthonormalBasis ι ℝ I)
    (bX : OrthonormalBasis κ ℝ X) {lam : ℝ} (hlam : 0 < lam)
    (x : I →ₗ[ℝ] X) (y : I →ₗ[ℝ] Y) (g : X →ₗ[ℝ] Y) :
    ridgeError bI bX lam x y g ≤ ridgeError bI bX lam x y (ridgePredictor hlam x y) ↔
      g = ridgePredictor hlam x y := by
  constructor
  · intro hle
    rw [ridgeError_eq_add bI bX hlam x y g] at hle
    have hd_nn : 0 ≤ ∑ i : ι, ‖(ridgePredictor hlam x y - g) (x (bI i))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hf_nn : 0 ≤ frobeniusNormSq bX (ridgePredictor hlam x y - g) :=
      frobeniusNormSq_nonneg bX _
    have hf_zero : frobeniusNormSq bX (ridgePredictor hlam x y - g) = 0 := by
      nlinarith
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset κ),
        0 ≤ ‖(ridgePredictor hlam x y - g) (bX j)‖ ^ 2 :=
      fun _ _ ↦ sq_nonneg _
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hf_zero
    have hbasis : ∀ j : κ, (ridgePredictor hlam x y - g) (bX j) = 0 := by
      intro j
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall0 j (Finset.mem_univ j)))
    ext u
    have hu : (ridgePredictor hlam x y - g) u = 0 := by
      rw [← bX.sum_repr' u, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, hbasis j, smul_zero]
    rw [LinearMap.sub_apply] at hu
    exact (sub_eq_zero.mp hu).symm
  · rintro rfl
    exact le_rfl

end FrobeniusAndOptimality

section MatrixClosedForm

/-- The Hilbert-space adjoint of `rowMatrixLinearMap M` is `rowMatrixLinearMap Mᵀ`. -/
@[simp]
theorem rowMatrixLinearMap_adjoint {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (rowMatrixLinearMap M).adjoint = rowMatrixLinearMap Mᵀ := by
  ext u i
  have hadj : ∀ v : EuclideanSpace ℝ (Fin m),
      ⟪v, (rowMatrixLinearMap M).adjoint u⟫ = ⟪v, rowMatrixLinearMap Mᵀ u⟫ := by
    intro v
    rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    have h1 : (∑ k : Fin n, ⟪(rowMatrixLinearMap M v) k, u k⟫) =
        dotProduct (M.vecMul v.ofLp) u.ofLp := by
      simp [dotProduct, mul_comm]
    have h2 : (∑ k : Fin m, ⟪v k, (rowMatrixLinearMap Mᵀ u) k⟫) =
        dotProduct v.ofLp (Mᵀ.vecMul u.ofLp) := by
      simp [dotProduct, mul_comm]
    rw [h1, h2, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
  have heq := ext_inner_left ℝ hadj
  exact congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) heq

/-- Closed-form matrix solution `(Xᵀ X + λ 1_p)⁻¹ Xᵀ Y` of ridge regression
(`eq:ridregsol`, `main.tex:189`). -/
@[expose]
noncomputable def ridgeMatrixSol (lam : ℝ) {N p q : ℕ} (Xmat : Matrix (Fin N) (Fin p) ℝ)
    (Ymat : Matrix (Fin N) (Fin q) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  (Xmatᵀ * Xmat + lam • 1)⁻¹ * Xmatᵀ * Ymat

/-- Equivalence between `ridgePredictor` and the closed-form matrix solution
`(Xmatᵀ * Xmat + lam • 1)⁻¹ * Xmatᵀ * Ymat` for every `lam > 0` (`eq:ridregsol`,
`main.tex:189`). -/
theorem ridgePredictor_eq_ridgeMatrixSol {lam : ℝ} (hlam : 0 < lam) {N p q : ℕ}
    (Xmat : Matrix (Fin N) (Fin p) ℝ) (Ymat : Matrix (Fin N) (Fin q) ℝ) :
    ridgePredictor hlam (rowMatrixLinearMap Xmat) (rowMatrixLinearMap Ymat) =
      rowMatrixLinearMap (ridgeMatrixSol lam Xmat Ymat) := by
  let A : Matrix (Fin p) (Fin p) ℝ := Xmatᵀ * Xmat + lam • 1
  have hgram : ridgeGram lam (rowMatrixLinearMap Xmat) = rowMatrixLinearMap A := by
    rw [ridgeGram, rowMatrixLinearMap_adjoint, rowMatrixLinearMap_comp]
    ext u j
    simp [A, Matrix.vecMul_add, Matrix.vecMul_smul]
  have hbij : Function.Bijective (rowMatrixLinearMap A) := by
    rw [← hgram]
    exact ridgeGram_bijective hlam (rowMatrixLinearMap Xmat)
  let B : Matrix (Fin p) (Fin p) ℝ := fun i ↦
    (Classical.choose (hbij.2 (WithLp.toLp 2 ((1 : Matrix (Fin p) (Fin p) ℝ) i)))).ofLp
  have hBA : B * A = 1 := by
    ext i j
    have hi := Classical.choose_spec
      (hbij.2 (WithLp.toLp 2 ((1 : Matrix (Fin p) (Fin p) ℝ) i)))
    have hi_ofLp := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp j) hi
    change ∑ k : Fin p, B i k * A k j = (1 : Matrix (Fin p) (Fin p) ℝ) i j
    simpa [B, Matrix.vecMul, dotProduct] using hi_ofLp
  have hdetA : IsUnit A.det := by
    have hdet_mul : A.det * B.det = 1 := by
      rw [mul_comm, ← Matrix.det_mul, hBA, Matrix.det_one]
    exact (Units.mkOfMulEqOne A.det B.det hdet_mul).isUnit
  have hsymm : (ridgeGramEquiv hlam (rowMatrixLinearMap Xmat)).symm.toLinearMap =
      rowMatrixLinearMap A⁻¹ := by
    ext u j
    refine congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v j)
      ((ridgeGramEquiv hlam (rowMatrixLinearMap Xmat)).injective ?_)
    have hlhs : ridgeGramEquiv hlam (rowMatrixLinearMap Xmat)
        ((ridgeGramEquiv hlam (rowMatrixLinearMap Xmat)).symm u) = u :=
      (ridgeGramEquiv hlam (rowMatrixLinearMap Xmat)).apply_symm_apply u
    have hrhs : ridgeGramEquiv hlam (rowMatrixLinearMap Xmat) (rowMatrixLinearMap A⁻¹ u) = u := by
      change ridgeGram lam (rowMatrixLinearMap Xmat) (rowMatrixLinearMap A⁻¹ u) = u
      rw [hgram]
      change (rowMatrixLinearMap A ∘ₗ rowMatrixLinearMap A⁻¹) u = u
      rw [rowMatrixLinearMap_comp, Matrix.nonsing_inv_mul A hdetA, rowMatrixLinearMap_one,
        LinearMap.id_apply]
    exact hlhs.trans hrhs.symm
  unfold ridgePredictor ridgeRightOperator ridgeMatrixSol
  rw [hsymm, rowMatrixLinearMap_adjoint, rowMatrixLinearMap_comp, rowMatrixLinearMap_comp]

end MatrixClosedForm

section CategoricalInvariance

/-- Ridge regression (`λ > 0`) as a categorical learning algorithm on `linDatasetFunctor`
(`main.tex:188–199`). -/
@[expose]
noncomputable def ridgeAlgorithm {lam : ℝ} (hlam : 0 < lam) :
    LearningAlgorithm
      (linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
        FinEucEpi.toFinVec.{w})
      (outputLinFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w}) FinEucEpi.{w}) :=
  fun X Y I d ↦
    let x : I.of →ₗ[ℝ] X.of := d.1
    let y : I.of →ₗ[ℝ] Y := d.2
    let r : X.of →ₗ[ℝ] Y := ridgePredictor hlam x y
    r

@[simp]
theorem ridgeAlgorithm_apply {lam : ℝ} (hlam : 0 < lam) (X : FinEucMono.{w})
    (Y : FinVecCat.{w}) (I : FinEucEpi.{w})
    (d : (I.of →ₗ[ℝ] X.of) × (I.of →ₗ[ℝ] Y)) :
    ridgeAlgorithm hlam X Y I d = ridgePredictor hlam d.1 d.2 :=
  rfl

/-- Intertwining of `ridgeRightOperator` under an isometric embedding `ξ : X' ⟶ X` in `FinEucMono`
(`main.tex:195`). -/
theorem ridgeRightOperator_comp_finEucMono {lam : ℝ} (hlam : 0 < lam)
    {I : Type w} [NormedAddCommGroup I] [InnerProductSpace ℝ I] [FiniteDimensional ℝ I]
    {X' X : FinEucMono.{w}} (ξ : X' ⟶ X) (x' : I →ₗ[ℝ] X'.of) :
    ridgeRightOperator hlam (ξ.toLinearMap ∘ₗ x') ∘ₗ ξ.toLinearMap =
      ridgeRightOperator hlam x' := by
  have hξ : ξ.toLinearMap.adjoint ∘ₗ ξ.toLinearMap = LinearMap.id :=
    FinEucMono.adjoint_comp_self ξ
  have hgram_intertwine :
      ridgeGram lam (ξ.toLinearMap ∘ₗ x') ∘ₗ ξ.toLinearMap =
        ξ.toLinearMap ∘ₗ ridgeGram lam x' := by
    ext u'
    have hξu : ξ.toLinearMap.adjoint (ξ.toLinearMap u') = u' :=
      LinearMap.congr_fun hξ u'
    simp only [ridgeGram, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.adjoint_comp, map_add, map_smul]
    rw [hξu]
  have hsymm_intertwine :
      (ridgeGramEquiv hlam (ξ.toLinearMap ∘ₗ x')).symm.toLinearMap ∘ₗ ξ.toLinearMap =
        ξ.toLinearMap ∘ₗ (ridgeGramEquiv hlam x').symm.toLinearMap := by
    ext u'
    refine (ridgeGramEquiv hlam (ξ.toLinearMap ∘ₗ x')).injective ?_
    have hlhs :
        ridgeGramEquiv hlam (ξ.toLinearMap ∘ₗ x')
          ((ridgeGramEquiv hlam (ξ.toLinearMap ∘ₗ x')).symm (ξ.toLinearMap u')) =
          ξ.toLinearMap u' :=
      (ridgeGramEquiv hlam (ξ.toLinearMap ∘ₗ x')).apply_symm_apply _
    have hrhs :
        ridgeGram lam (ξ.toLinearMap ∘ₗ x')
          (ξ.toLinearMap ((ridgeGramEquiv hlam x').symm u')) = ξ.toLinearMap u' := by
      have h1 := LinearMap.congr_fun hgram_intertwine ((ridgeGramEquiv hlam x').symm u')
      simp only [LinearMap.comp_apply] at h1
      rw [h1]
      exact congrArg ξ.toLinearMap ((ridgeGramEquiv hlam x').apply_symm_apply u')
    exact hlhs.trans hrhs.symm
  unfold ridgeRightOperator
  calc
    ((ξ.toLinearMap ∘ₗ x').adjoint ∘ₗ
        (ridgeGramEquiv hlam (ξ.toLinearMap ∘ₗ x')).symm.toLinearMap) ∘ₗ ξ.toLinearMap
      = (x'.adjoint ∘ₗ ξ.toLinearMap.adjoint) ∘ₗ
          ((ridgeGramEquiv hlam (ξ.toLinearMap ∘ₗ x')).symm.toLinearMap ∘ₗ ξ.toLinearMap) := by
        rw [LinearMap.adjoint_comp]
        ext u'
        rfl
    _ = x'.adjoint ∘ₗ (ξ.toLinearMap.adjoint ∘ₗ ξ.toLinearMap) ∘ₗ
          (ridgeGramEquiv hlam x').symm.toLinearMap := by
        rw [hsymm_intertwine]
        ext u'
        rfl
    _ = x'.adjoint ∘ₗ (ridgeGramEquiv hlam x').symm.toLinearMap := by
        rw [hξ, LinearMap.id_comp]

/-- Invariance of `ridgePredictor` under precomposition with a coisometry `a : I' ⟶ I` in
`FinEucEpi` (`main.tex:193`). -/
theorem ridgePredictor_comp_finEucEpi {lam : ℝ} (hlam : 0 < lam)
    {I' I : FinEucEpi.{w}} {X : FinEucMono.{w}} {Y : FinVecCat.{w}}
    (a : I' ⟶ I) (x : I.of →ₗ[ℝ] X.of) (y : I.of →ₗ[ℝ] Y) :
    ridgePredictor hlam (x ∘ₗ a.toLinearMap) (y ∘ₗ a.toLinearMap) =
      ridgePredictor hlam x y := by
  have ha : a.toLinearMap ∘ₗ a.toLinearMap.adjoint = LinearMap.id :=
    FinEucEpi.self_comp_adjoint a
  have hgram : ridgeGram lam (x ∘ₗ a.toLinearMap) = ridgeGram lam x := by
    ext u
    have hau : a.toLinearMap (a.toLinearMap.adjoint (x.adjoint u)) = x.adjoint u :=
      LinearMap.congr_fun ha (x.adjoint u)
    simp [ridgeGram, LinearMap.adjoint_comp, hau]
  have hsymm :
      (ridgeGramEquiv hlam (x ∘ₗ a.toLinearMap)).symm.toLinearMap =
        (ridgeGramEquiv hlam x).symm.toLinearMap := by
    ext u
    refine (ridgeGramEquiv hlam x).injective ?_
    have h1 : ridgeGram lam x ((ridgeGramEquiv hlam (x ∘ₗ a.toLinearMap)).symm u) = u := by
      rw [← hgram]
      exact (ridgeGramEquiv hlam (x ∘ₗ a.toLinearMap)).apply_symm_apply u
    have h2 : ridgeGram lam x ((ridgeGramEquiv hlam x).symm u) = u :=
      (ridgeGramEquiv hlam x).apply_symm_apply u
    exact h1.trans h2.symm
  unfold ridgePredictor ridgeRightOperator
  rw [hsymm, LinearMap.adjoint_comp]
  ext u
  have hau := LinearMap.congr_fun ha (x.adjoint ((ridgeGramEquiv hlam x).symm u))
  simpa using congrArg y hau

/-- Main invariance theorem for ridge regression (`main.tex:193–199`):
for every `λ > 0`, ridge regression is natural in target category `FinVecCat`, dinatural in
predictor category `FinEucMono`, and natural in contravariant index category `FinEucEpi`. -/
theorem ridgeAlgorithm_isInvariant {lam : ℝ} (hlam : 0 < lam) :
    IsInvariantAlgorithm (ridgeAlgorithm.{w} hlam) where
  natural_target {X Y Y' I} η d := by
    let x : I.of →ₗ[ℝ] X.of := d.1
    let y : I.of →ₗ[ℝ] Y := d.2
    have hx_eq :
        (show I.of →ₗ[ℝ] X.of from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) d).1) = x := by
      ext v
      rfl
    have hy_eq :
        (show I.of →ₗ[ℝ] Y' from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) d).2) =
        η.hom.hom ∘ₗ y := by
      ext v
      rfl
    have hgoal : ridgePredictor hlam x (η.hom.hom ∘ₗ y) = η.hom.hom ∘ₗ ridgePredictor hlam x y :=
      rfl
    apply LinearMap.ext
    intro (u : X.of)
    change ridgePredictor hlam
        (show I.of →ₗ[ℝ] X.of from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) d).1)
        (show I.of →ₗ[ℝ] Y' from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) d).2) u =
      η.hom.hom (ridgePredictor hlam x y u)
    rw [hx_eq, hy_eq]
    rfl
  dinatural_predictor {X' X Y I} ξ d' := by
    let x' : I.of →ₗ[ℝ] X'.of := d'.1
    let y : I.of →ₗ[ℝ] Y := d'.2
    have hx_eq :
        (show I.of →ₗ[ℝ] X.of from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d').1) =
        ξ.toLinearMap ∘ₗ x' := by
      ext v
      rfl
    have hy_eq :
        (show I.of →ₗ[ℝ] Y from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d').2) = y := by
      ext v
      rfl
    have hro := ridgeRightOperator_comp_finEucMono hlam ξ x'
    apply LinearMap.ext
    intro (u' : X'.of)
    change ridgePredictor hlam
        (show I.of →ₗ[ℝ] X.of from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d').1)
        (show I.of →ₗ[ℝ] Y from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d').2)
        (ξ.toLinearMap u') =
      ridgePredictor hlam x' y u'
    rw [hx_eq, hy_eq]
    exact congrArg y (LinearMap.congr_fun hro u')
  natural_index {X Y I' I} σ d := by
    let x : I.of →ₗ[ℝ] X.of := d.1
    let y : I.of →ₗ[ℝ] Y := d.2
    have hx_eq :
        (show I'.of →ₗ[ℝ] X.of from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (𝟙 X ×ₘ (𝟙 Y ×ₘ σ.op)) d).1) =
        x ∘ₗ σ.toLinearMap := by
      ext v
      rfl
    have hy_eq :
        (show I'.of →ₗ[ℝ] Y from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (𝟙 X ×ₘ (𝟙 Y ×ₘ σ.op)) d).2) =
        y ∘ₗ σ.toLinearMap := by
      ext v
      rfl
    have hcomp := ridgePredictor_comp_finEucEpi hlam σ x y
    apply LinearMap.ext
    intro (u : X.of)
    change ridgePredictor hlam
        (show I'.of →ₗ[ℝ] X.of from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (𝟙 X ×ₘ (𝟙 Y ×ₘ σ.op)) d).1)
        (show I'.of →ₗ[ℝ] Y from
          ((linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
            FinEucEpi.toFinVec.{w}).map (𝟙 X ×ₘ (𝟙 Y ×ₘ σ.op)) d).2) u =
      ridgePredictor hlam x y u
    rw [hx_eq, hy_eq]
    exact LinearMap.congr_fun hcomp u

/-- Covariant-index formulation of ridge regression invariance on
`FinEucMono × FinVecCat × FinEucMono` acting by `(x, y) ↦ (x ∘ a†, y ∘ a†)`
(`main.tex:193, 199`). -/
theorem ridgeAlgorithmCovariant_isInvariant {lam : ℝ} (hlam : 0 < lam) :
    IsInvariantAlgorithmCovariant FinEucMono.toFinVec (Functor.id FinVecCat.{w})
      (linDatasetCovariantFunctor FinEucMono.toFinVec (Functor.id FinVecCat.{w}))
      (fun X Y I d ↦ ridgeAlgorithm hlam X Y (finEucMonoOpToFinEucEpi.obj (Opposite.op I)) d) :=
  (ridgeAlgorithm_isInvariant hlam).toCovariantFinEucMono

/-- Set-valued output invariance of ridge regression (`main.tex:81, 199`). -/
theorem ridgeAlgorithmSet_isInvariant {lam : ℝ} (hlam : 0 < lam) :
    IsInvariantAlgorithm
      (D := linDatasetFunctor FinEucMono.toFinVec.{w} (Functor.id FinVecCat.{w})
        FinEucEpi.toFinVec.{w})
      (P := outputFunFunctor
        (FinEucMono.toFinVec ⋙ CategoryTheory.forget (FGModuleCat.{w} ℝ))
        (Functor.id FinVecCat.{w} ⋙ CategoryTheory.forget (FGModuleCat.{w} ℝ))
        FinEucEpi.{w})
      (fun X Y I d x ↦ (show X.of →ₗ[ℝ] Y from ridgeAlgorithm hlam X Y I d) x) :=
  (ridgeAlgorithm_isInvariant hlam).toOutputFun

end CategoricalInvariance

section ScalingNonNaturalityAndSummary

/-- 1D single-sample ridge regression scalar coefficient `b / (b ^ 2 + λ)` for predictor `x₁ = b`
and target `y₁ = 1` (`main.tex:193`). -/
@[expose]
noncomputable def ridge1DScalar (lam b : ℝ) : ℝ :=
  b / (b ^ 2 + lam)

theorem ridge1DScalar_def (lam b : ℝ) :
    ridge1DScalar lam b = b / (b ^ 2 + lam) :=
  rfl

/-- On 1-dimensional predictor, target, and index spaces `ℝ^1` with single training example
`x₁ = b, y₁ = 1`, `ridgePredictor` evaluates to scalar multiplication by `b / (b ^ 2 + λ)`
(`main.tex:193`). -/
theorem ridgePredictor_std1_apply {lam : ℝ} (hlam : 0 < lam) (b : ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    ridgePredictor hlam (rowMatrixLinearMap !![b]) (rowMatrixLinearMap !![(1 : ℝ)]) u =
      WithLp.toLp 2 ![ridge1DScalar lam b * u 0] := by
  rw [ridgePredictor_eq_ridgeMatrixSol hlam !![b] !![(1 : ℝ)]]
  ext j
  fin_cases j
  let A : Matrix (Fin 1) (Fin 1) ℝ := !![b]ᵀ * !![b] + lam • 1
  have hA00 : A 0 0 = b ^ 2 + lam := by
    simp [A, Matrix.mul_apply]
    ring
  change (A⁻¹ * !![b]ᵀ * !![(1 : ℝ)]).vecMul u.ofLp 0 = ridge1DScalar lam b * u 0
  simp [ridge1DScalar, Matrix.vecMul, dotProduct, Matrix.mul_apply, hA00, div_eq_mul_inv]
  ring

/-- Exact algebraic characterization of 1D ridge scaling (`main.tex:193`): for a nonzero sample
`b ≠ 0`, a non-orthogonal invertible scale factor `c ≠ 0` with `c ≠ 1` and `c ≠ -1`, and
`0 ≤ λ`, the rescaled ridge coefficient `b c / (b^2 c^2 + λ)` equals `(b / (b^2 + λ)) / c` if and
only if `λ = 0`. -/
theorem ridge1DScalar_scaling_eq_iff {lam b c : ℝ} (hlam : 0 ≤ lam) (hb : b ≠ 0) (hc : c ≠ 0)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1) :
    ridge1DScalar lam (b * c) = ridge1DScalar lam b / c ↔ lam = 0 := by
  unfold ridge1DScalar
  have hden1 : b ^ 2 + lam ≠ 0 := by
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    linarith
  have hden2 : (b * c) ^ 2 + lam ≠ 0 := by
    have hbc2 : 0 < (b * c) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hb hc)
    linarith
  constructor
  · intro heq
    have hcross : b * c * ((b ^ 2 + lam) * c) = b * ((b * c) ^ 2 + lam) := by
      rw [div_div] at heq
      exact (div_eq_div_iff hden2 (mul_ne_zero hden1 hc)).mp heq
    have hfac : b * lam * (c - 1) * (c + 1) = 0 := by
      linear_combination hcross
    rcases mul_eq_zero.mp hfac with h1 | hcp1
    · rcases mul_eq_zero.mp h1 with h2 | hcm1'
      · rcases mul_eq_zero.mp h2 with hb0 | hlam0
        · exact False.elim (hb hb0)
        · exact hlam0
      · exact False.elim (hc1 (sub_eq_zero.mp hcm1'))
    · exact False.elim (hcm1 (eq_neg_of_add_eq_zero_left hcp1))
  · rintro rfl
    field_simp [hb, hc]
    ring

/-- For every `λ > 0`, ridge regression fails predictor dinaturality under invertible linear
scalings in `FinVecIsoCat`: no `FinVecIsoCat`-invariant learning algorithm can agree with
`ridgePredictor` even on 1-dimensional space `ℝ^1` (`main.tex:193`). -/
theorem ridge_not_dinatural_finVecIso {lam : ℝ} (hlam : 0 < lam) :
    ¬ ∃ α : LearningAlgorithm
        (linDatasetFunctor finVecIsoToFinVec.{0} (Functor.id FinVecCat.{0}) FinEucEpi.toFinVec.{0})
        (outputLinFunctor finVecIsoToFinVec.{0} (Functor.id FinVecCat.{0}) FinEucEpi.{0}),
      IsInvariantAlgorithm α ∧
        ∀ (x y : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)),
          (show EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) from
            α (Core.mk (FGModuleCat.of ℝ (EuclideanSpace ℝ (Fin 1))))
              (FGModuleCat.of ℝ (EuclideanSpace ℝ (Fin 1)))
              (FinEucEpi.mkOf (EuclideanSpace ℝ (Fin 1))) (x, y)) =
            ridgePredictor hlam x y := by
  rintro ⟨α, hα, hagree⟩
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let D := linDatasetFunctor finVecIsoToFinVec.{0} (Functor.id FinVecCat.{0}) FinEucEpi.toFinVec.{0}
  let X₁ : FinVecIsoCat.{0} := Core.mk (FGModuleCat.of ℝ E₁)
  let Y₁ : FinVecCat.{0} := FGModuleCat.of ℝ E₁
  let I₁ : FinEucEpi.{0} := FinEucEpi.mkOf E₁
  let x₁ : E₁ →ₗ[ℝ] E₁ := rowMatrixLinearMap !![(1 : ℝ)]
  let x₂ : E₁ →ₗ[ℝ] E₁ := rowMatrixLinearMap !![(2 : ℝ)]
  let y₁ : E₁ →ₗ[ℝ] E₁ := rowMatrixLinearMap !![(1 : ℝ)]
  let d : D.obj (X₁, Y₁, Opposite.op I₁) := (x₁, y₁)
  let d_scaled : D.obj (X₁, Y₁, Opposite.op I₁) := (x₂, y₁)
  let scale2 : E₁ ≃ₗ[ℝ] E₁ := LinearEquiv.smulOfNeZero ℝ E₁ (2 : ℝ) two_ne_zero
  let ξ : X₁ ⟶ X₁ := CoreHom.mk scale2.toFGModuleCatIso
  have hd2 : D.map (ξ ×ₘ (𝟙 Y₁ ×ₘ 𝟙 (Opposite.op I₁))) d = d_scaled := by
    refine Prod.ext ?_ ?_
    · apply LinearMap.ext
      intro (v : E₁)
      apply PiLp.ext
      intro j
      fin_cases j
      change 2 * ((rowMatrixLinearMap !![(1 : ℝ)] v) 0) = (rowMatrixLinearMap !![(2 : ℝ)] v) 0
      simp
      ring
    · apply LinearMap.ext
      intro (v : E₁)
      rfl
  have hdinat := hα.dinatural_predictor ξ d
  rw [hd2] at hdinat
  have heq_lin :
      ridgePredictor hlam x₂ y₁ ∘ₗ scale2.toLinearMap = ridgePredictor hlam x₁ y₁ := by
    have h0 :
        (𝟙 Y₁ : Y₁ ⟶ Y₁).hom.hom ∘ₗ
          (show E₁ →ₗ[ℝ] E₁ from α X₁ Y₁ I₁ d_scaled) ∘ₗ
          scale2.toLinearMap =
        (show E₁ →ₗ[ℝ] E₁ from α X₁ Y₁ I₁ d) :=
      hdinat
    rw [FGModuleCat.hom_hom_id, LinearMap.id_comp, hagree x₂ y₁, hagree x₁ y₁] at h0
    exact h0
  let e₀ : E₁ := WithLp.toLp 2 ![(1 : ℝ)]
  have hval := congrArg (fun u : E₁ ↦ u 0) (LinearMap.congr_fun heq_lin e₀)
  have hlhs : (ridgePredictor hlam x₂ y₁ (scale2 e₀)) 0 = ridge1DScalar lam (1 * 2) * 2 := by
    have h2 : scale2 e₀ = WithLp.toLp 2 ![(2 : ℝ)] := by
      apply PiLp.ext
      intro j
      fin_cases j
      change 2 * e₀.ofLp 0 = 2
      simp [e₀]
    rw [h2]
    change (ridgePredictor hlam (rowMatrixLinearMap !![(2 : ℝ)])
      (rowMatrixLinearMap !![(1 : ℝ)]) (WithLp.toLp 2 ![(2 : ℝ)])) 0 =
      ridge1DScalar lam (1 * 2) * 2
    rw [ridgePredictor_std1_apply hlam 2]
    norm_num
  have hrhs : (ridgePredictor hlam x₁ y₁ e₀) 0 = ridge1DScalar lam 1 := by
    change (ridgePredictor hlam (rowMatrixLinearMap !![(1 : ℝ)])
      (rowMatrixLinearMap !![(1 : ℝ)]) e₀) 0 = ridge1DScalar lam 1
    rw [ridgePredictor_std1_apply hlam 1]
    simp [e₀]
  have hscalar_eq : ridge1DScalar lam (1 * 2) = ridge1DScalar lam 1 / 2 := by
    have hcomb : ridge1DScalar lam (1 * 2) * 2 = ridge1DScalar lam 1 := by
      calc
        ridge1DScalar lam (1 * 2) * 2
          = (ridgePredictor hlam x₂ y₁ (scale2 e₀)) 0 := hlhs.symm
        _ = (ridgePredictor hlam x₁ y₁ e₀) 0 := hval
        _ = ridge1DScalar lam 1 := hrhs
    exact (eq_div_iff two_ne_zero).mpr hcomb
  have hlam0 := (ridge1DScalar_scaling_eq_iff (le_of_lt hlam) one_ne_zero two_ne_zero
    (by norm_num) (by norm_num)).mp hscalar_eq
  linarith

/-- Complete categorical invariance comparison between ordinary least squares and ridge regression
from Section 4 (`main.tex:199–202`), together with concrete joint non-vacuity witnesses. -/
theorem learning_invariance_characterization_summary {lam : ℝ} (hlam : 0 < lam) :
    IsInvariantAlgorithm olsAlgorithm.{0} ∧
    IsInvariantAlgorithm (ridgeAlgorithm.{0} hlam) ∧
    IsInvariantAlgorithmCovariant finVecIsoToFinVec (Functor.id FinVecCat.{0})
      fullRankDatasetCovariantFunctor.{0}
      (fun X Y I d ↦ olsAlgorithm X Y (finEucMonoOpToFinEucEpi.obj (Opposite.op I)) d) ∧
    IsInvariantAlgorithmCovariant FinEucMono.toFinVec (Functor.id FinVecCat.{0})
      (linDatasetCovariantFunctor FinEucMono.toFinVec (Functor.id FinVecCat.{0}))
      (fun X Y I d ↦ ridgeAlgorithm hlam X Y (finEucMonoOpToFinEucEpi.obj (Opposite.op I)) d) ∧
    (∃ (X : FinEuc.{0}) (e : X.toFinVec ≅ X.toFinVec),
      ¬ ∀ v : X, ‖(FGModuleCat.isoToLinearEquiv e v : X)‖ = ‖v‖) ∧
    (∃ (X Y : FinEucMono.{0}) (f : X ⟶ Y), ¬ Function.Bijective (f : X.of → Y.of)) :=
  ⟨olsAlgorithm_isInvariant,
   ridgeAlgorithm_isInvariant hlam,
   olsAlgorithmCovariant_isInvariant,
   ridgeAlgorithmCovariant_isInvariant hlam,
   finVecIso_not_subset_finEucMono,
   finEucMono_not_subset_finVecIso⟩

end ScalingNonNaturalityAndSummary

end Papers.arxiv_1905_02072
