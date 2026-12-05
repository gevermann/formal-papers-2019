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

public import Papers.arxiv_1905_02072.RidgeRegression

/-!
# Counterexamples for Literal Source Discrepancies

This module provides concrete shared-carrier counterexamples for the three literal mathematical
discrepancies/typos in `arXiv:1905.02072v1`, paired with the sharp repaired theorems proved in
`Framework.lean`, `LinearRegression.lean`, and `RidgeRegression.lean` and documented in
`Papers/arxiv-1905.02072/README.md` (`## Formalization Notes`).

## Main declarations

* `counterexample_contravariant_finEucMono_not_surjective`,
  `counterexample_contravariant_finEucMono_index_ols`, and
  `counterexample_contravariant_finEucMono_index_ridge`: concrete counterexamples on `ℝ^1` and
  `ℝ^2` showing that literal contravariant precomposition `(x, y) ↦ (x ∘ a, y ∘ a)` along an
  isometric embedding `a : ℝ^1 →ₗᵢ[ℝ] ℝ^2` in `FinEucMono` (`main.tex:170`) neither preserves
  predictor surjectivity nor leaves ordinary least squares or ridge regression invariant, even
  between two full-rank datasets (`x₁ = 1, y₁ = 0; x₂ = 1, y₂ = 2`).
* `counterexample_literal_dinatural_prose_ols_and_ridge`: concrete counterexample on `X = ℝ^2`
  under a 90-degree orthogonal rotation `ξ ∈ FinEucIso` refuting the inline prose equation
  `f'(ξ(x)) = f(x)` (`main.tex:103`) for both ordinary least squares and ridge regression while
  confirming the diagram equation `f(ξ(x')) = f'(x')` (`main.tex:83, 106–110`).
* `counterexample_ridge_1d_scaling_unit_or_zero`: concrete counterexample on `ℝ` showing that for
  `λ = 1 > 0`, `ridge1DScalar λ (b * c) = ridge1DScalar λ b / c` holds at `c = -1` (`b = 1`,
  orthogonal reflection) and at `b = 0` (`c = 2`), clarifying the literal unqualified phrase in
  `main.tex:193` alongside the sharp characterization `ridge1DScalar_scaling_eq_iff`.
-/

public section

namespace Papers.arxiv_1905_02072

open scoped Matrix RealInnerProductSpace

/-- Canonical isometric embedding `a : ℝ^1 →ₗᵢ[ℝ] ℝ^2` sending `t ↦ ![t 0, 0]`, a morphism in
`FinEucMono`. -/
@[expose]
def firstCoordIsometry : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap := olsRankDefX
  norm_map' u := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_one]
    simp

/-- Concrete non-square coisometry witness `f : ℝ^2 ⟶ ℝ^1` in `FinEucEpiHom` (adjoint to
`firstCoordIsometry`), demonstrating a surjective non-injective morphism in `FinEucEpi`
(`main.tex:168`, `M = 2 > 1 = N`). -/
theorem finEucEpiHom_nonempty_nonbijective :
    ∃ f : FinEucEpiHom (FinEucEpi.mkOf (EuclideanSpace ℝ (Fin 2)))
      (FinEucEpi.mkOf (EuclideanSpace ℝ (Fin 1))),
      Function.Surjective f.toLinearMap ∧ ¬ Function.Injective f.toLinearMap := by
  let X₂ : FinEucEpi.{0} := FinEucEpi.mkOf (EuclideanSpace ℝ (Fin 2))
  let X₁ : FinEucEpi.{0} := FinEucEpi.mkOf (EuclideanSpace ℝ (Fin 1))
  let f : FinEucEpiHom X₂ X₁ :=
    FinEucEpi.ofAdjointIsometry (X := X₂) (Y := X₁) firstCoordIsometry
  refine ⟨f, FinEucEpi.surjective f, fun hinj ↦ ?_⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hadj : firstCoordIsometry.toLinearMap.adjoint e₁ = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_zero_left, LinearMap.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₁, firstCoordIsometry]
  have hf_e1 : f.toLinearMap e₁ = f.toLinearMap 0 := by
    rw [map_zero]
    exact hadj
  have he1_zero : (e₁ : EuclideanSpace ℝ (Fin 2)) = 0 := hinj hf_e1
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) he1_zero
  simp [e₁] at h1

/-- Counterexample to literal contravariant `FinEucMono` closure of full-rank datasets
(`main.tex:170`): precomposing the surjective identity predictor `id : ℝ^2 →ₗ[ℝ] ℝ^2` with the
isometric embedding `firstCoordIsometry : ℝ^1 →ₗᵢ[ℝ] ℝ^2` produces a non-surjective map. -/
theorem counterexample_contravariant_finEucMono_not_surjective :
    Function.Surjective (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      ¬ Function.Surjective
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
          firstCoordIsometry.toLinearMap) := by
  refine ⟨Function.surjective_id, fun hsurj ↦ ?_⟩
  obtain ⟨t, ht⟩ := hsurj (WithLp.toLp 2 ![0, 1])
  have ht1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ht
  simp [firstCoordIsometry] at ht1

/-- Counterexample to literal contravariant `FinEucMono` index invariance for ordinary least
squares (`main.tex:170`): on the two-sample full-rank dataset `(x₁, y₁) = (1, 0)`,
`(x₂, y₂) = (1, 2)` in `X = Y = ℝ^1, I = ℝ^2`, precomposing with
`firstCoordIsometry : ℝ^1 →ₗᵢ[ℝ] ℝ^2` yields another full-rank dataset `(x₁, y₁) = (1, 0)`,
changing the OLS predictor from `1` to `0`. -/
theorem counterexample_contravariant_finEucMono_index_ols :
    ∃ (Xmat : Matrix (Fin 2) (Fin 1) ℝ) (Ymat : Matrix (Fin 2) (Fin 1) ℝ)
      (hx : Function.Surjective (rowMatrixLinearMap Xmat))
      (hxa : Function.Surjective
        (rowMatrixLinearMap Xmat ∘ₗ firstCoordIsometry.toLinearMap)),
      olsPredictor (rowMatrixLinearMap Xmat ∘ₗ firstCoordIsometry.toLinearMap)
        (rowMatrixLinearMap Ymat ∘ₗ firstCoordIsometry.toLinearMap) hxa ≠
        olsPredictor (rowMatrixLinearMap Xmat) (rowMatrixLinearMap Ymat) hx := by
  let Xmat : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  let Ymat : Matrix (Fin 2) (Fin 1) ℝ := !![0; 2]
  have hdet2 : IsUnit (Xmatᵀ * Xmat).det := by
    have h2 : Xmatᵀ * Xmat = !![(2 : ℝ)] := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Xmat, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [h2, Matrix.det_fin_one]
    exact Ne.isUnit two_ne_zero
  have hx : Function.Surjective (rowMatrixLinearMap Xmat) :=
    rowMatrixLinearMap_surjective_of_isUnit_det Xmat hdet2
  have hxa_eq : rowMatrixLinearMap Xmat ∘ₗ firstCoordIsometry.toLinearMap =
      rowMatrixLinearMap !![(1 : ℝ)] := by
    ext t j
    fin_cases j
    simp [Xmat, firstCoordIsometry]
    rfl
  have hya_zero : rowMatrixLinearMap Ymat ∘ₗ firstCoordIsometry.toLinearMap = 0 := by
    ext t j
    fin_cases j
    simp [Ymat, firstCoordIsometry]
  have hdet1 : IsUnit (!![(1 : ℝ)]ᵀ * !![(1 : ℝ)]).det := by
    have h1 : !![(1 : ℝ)]ᵀ * !![(1 : ℝ)] = !![(1 : ℝ)] := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply]
    rw [h1, Matrix.det_fin_one]
    exact isUnit_one
  have hxa : Function.Surjective
      (rowMatrixLinearMap Xmat ∘ₗ firstCoordIsometry.toLinearMap) := by
    rw [hxa_eq]
    exact rowMatrixLinearMap_surjective_of_isUnit_det !![(1 : ℝ)] hdet1
  refine ⟨Xmat, Ymat, hx, hxa, fun heq ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  have hlhs :
      (olsPredictor (rowMatrixLinearMap Xmat ∘ₗ firstCoordIsometry.toLinearMap)
        (rowMatrixLinearMap Ymat ∘ₗ firstCoordIsometry.toLinearMap) hxa e₀) 0 = 0 := by
    rw [olsPredictor_def, hya_zero]
    rfl
  have hrhs :
      (olsPredictor (rowMatrixLinearMap Xmat) (rowMatrixLinearMap Ymat) hx e₀) 0 = 1 := by
    have hp := olsPredictor_eq_olsMatrixSol Xmat Ymat hdet2
    have hx_irrel : olsPredictor (rowMatrixLinearMap Xmat) (rowMatrixLinearMap Ymat) hx =
        rowMatrixLinearMap (olsMatrixSol Xmat Ymat) := hp
    rw [hx_irrel]
    have hGram : Xmatᵀ * Xmat = !![(2 : ℝ)] := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Xmat, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    change ((Xmatᵀ * Xmat)⁻¹ * Xmatᵀ * Ymat).vecMul e₀.ofLp 0 = 1
    rw [hGram]
    simp [e₀, Xmat, Ymat, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (0 : ℝ) = 1 := by
    rw [← hlhs, ← hrhs]
    exact congrArg (fun f : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) ↦ (f e₀) 0) heq
  norm_num at h01

/-- Counterexample to literal contravariant `FinEucMono` index invariance for ridge regression
(`main.tex:170, 193`): for every `λ > 0`, precomposing the two-sample dataset `(1, 0), (1, 2)`
with `firstCoordIsometry` changes `ridgePredictor` from `2 / (2 + λ)` to `0`. -/
theorem counterexample_contravariant_finEucMono_index_ridge {lam : ℝ} (hlam : 0 < lam) :
    ∃ (Xmat : Matrix (Fin 2) (Fin 1) ℝ) (Ymat : Matrix (Fin 2) (Fin 1) ℝ),
      ridgePredictor hlam (rowMatrixLinearMap Xmat ∘ₗ firstCoordIsometry.toLinearMap)
        (rowMatrixLinearMap Ymat ∘ₗ firstCoordIsometry.toLinearMap) ≠
        ridgePredictor hlam (rowMatrixLinearMap Xmat) (rowMatrixLinearMap Ymat) := by
  let Xmat : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  let Ymat : Matrix (Fin 2) (Fin 1) ℝ := !![0; 2]
  refine ⟨Xmat, Ymat, fun heq ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  have hya_zero : rowMatrixLinearMap Ymat ∘ₗ firstCoordIsometry.toLinearMap = 0 := by
    ext t j
    fin_cases j
    simp [Ymat, firstCoordIsometry]
  have hlhs :
      (ridgePredictor hlam (rowMatrixLinearMap Xmat ∘ₗ firstCoordIsometry.toLinearMap)
        (rowMatrixLinearMap Ymat ∘ₗ firstCoordIsometry.toLinearMap) e₀) 0 = 0 := by
    rw [ridgePredictor_def, hya_zero]
    rfl
  have hrhs :
      (ridgePredictor hlam (rowMatrixLinearMap Xmat) (rowMatrixLinearMap Ymat) e₀) 0 =
        2 / (2 + lam) := by
    rw [ridgePredictor_eq_ridgeMatrixSol hlam Xmat Ymat]
    let A : Matrix (Fin 1) (Fin 1) ℝ := Xmatᵀ * Xmat + lam • 1
    have hA00 : A 0 0 = 2 + lam := by
      simp [A, Xmat, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    change (A⁻¹ * Xmatᵀ * Ymat).vecMul e₀.ofLp 0 = 2 / (2 + lam)
    simp [e₀, Xmat, Ymat, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hA00,
      div_eq_mul_inv]
    ring
  have hval := congrArg
    (fun f : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) ↦ (f e₀) 0) heq
  rw [hlhs, hrhs] at hval
  have hpos : 0 < 2 / (2 + lam) := div_pos two_pos (by linarith)
  linarith

/-- Orthogonal 90-degree rotation `(u₀, u₁) ↦ (-u₁, u₀)` on `ℝ^2` as a `LinearIsometryEquiv`
(hence a morphism in `FinEucIso`, `FinEucMono`, and `FinVecIsoCat`). -/
@[expose]
def rot90Equiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![-u 1, u 0]
  map_add' u₁ u₂ := by
    ext j
    fin_cases j
    · simp
      ring
    · simp
  map_smul' c u := by
    ext j
    fin_cases j
    · simp
    · simp
  invFun u := WithLp.toLp 2 ![u 1, -u 0]
  left_inv u := by
    ext j
    fin_cases j
    · simp
    · simp
  right_inv u := by
    ext j
    fin_cases j
    · simp
    · simp
  norm_map' u := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_comm]

/-- Counterexample to the literal inline prose formula `f'(ξ(x)) = f(x)` (`main.tex:103`) on
`X' = X = ℝ^2` under `rot90Equiv`: both ordinary least squares and ridge regression (`λ > 0`)
satisfy the diagram equation `f(ξ(u)) = f'(u)` (`main.tex:83, 106–110`) while refuting
`f'(ξ(u)) = f(u)`. -/
theorem counterexample_literal_dinatural_prose_ols_and_ridge {lam : ℝ} (hlam : 0 < lam) :
    ∃ (x' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (y : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (hx' : Function.Surjective x')
      (hx : Function.Surjective (rot90Equiv.toLinearIsometry.toLinearMap ∘ₗ x'))
      (u : EuclideanSpace ℝ (Fin 2)),
      let f'_ols := olsPredictor x' y hx'
      let f_ols := olsPredictor (rot90Equiv.toLinearIsometry.toLinearMap ∘ₗ x') y hx
      let f'_ridge := ridgePredictor hlam x' y
      let f_ridge := ridgePredictor hlam (rot90Equiv.toLinearIsometry.toLinearMap ∘ₗ x') y
      f_ols (rot90Equiv u) = f'_ols u ∧
        f'_ols (rot90Equiv u) ≠ f_ols u ∧
        f_ridge (rot90Equiv u) = f'_ridge u ∧
        f'_ridge (rot90Equiv u) ≠ f_ridge u := by
  let x' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
  let y : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    rowMatrixLinearMap !![1; 0]
  have hx' : Function.Surjective x' := Function.surjective_id
  have hx : Function.Surjective (rot90Equiv.toLinearIsometry.toLinearMap ∘ₗ x') :=
    rot90Equiv.surjective
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  refine ⟨x', y, hx', hx, e₁, ?_, ?_, ?_, ?_⟩
  · have hri := olsRightInverse_comp_linearEquiv rot90Equiv.toLinearEquiv x' hx' hx
    change y (olsRightInverse (rot90Equiv.toLinearEquiv.toLinearMap ∘ₗ x') hx (rot90Equiv e₁)) =
      y (olsRightInverse x' hx' e₁)
    rw [hri]
    exact congrArg (fun v ↦ y (olsRightInverse x' hx' v)) (rot90Equiv.symm_apply_apply e₁)
  · have hri1 : olsRightInverse x' hx' = LinearMap.id := by
      symm
      refine olsRightInverse_unique hx' rfl ?_
      intro w
      rw [LinearMap.ker_id, Submodule.bot_orthogonal_eq_top]
      trivial
    have hri2 := olsRightInverse_comp_linearEquiv rot90Equiv.toLinearEquiv x' hx' hx
    intro heq
    have hlhs : olsPredictor x' y hx' (rot90Equiv e₁) = y (rot90Equiv e₁) := by
      rw [olsPredictor_apply, hri1]
      rfl
    have hrhs :
        olsPredictor (rot90Equiv.toLinearIsometry.toLinearMap ∘ₗ x') y hx e₁ =
          y (rot90Equiv.symm e₁) := by
      change y (olsRightInverse (rot90Equiv.toLinearEquiv.toLinearMap ∘ₗ x') hx e₁) =
        y (rot90Equiv.symm e₁)
      rw [hri2, hri1]
      rfl
    rw [hlhs, hrhs] at heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    have hsym_e1 : rot90Equiv.symm e₁ = WithLp.toLp 2 ![1, 0] := by
      rw [rot90Equiv.symm_apply_eq]
      ext j
      fin_cases j
      · simp [rot90Equiv, e₁]
      · simp [rot90Equiv, e₁]
    rw [hsym_e1] at h0
    simp [rot90Equiv, e₁, y] at h0
    norm_num at h0
  · have hro := ridgeRightOperator_comp_finEucMono hlam
      (X' := FinEucMono.mkOf (EuclideanSpace ℝ (Fin 2)))
      (X := FinEucMono.mkOf (EuclideanSpace ℝ (Fin 2)))
      rot90Equiv.toLinearIsometry x'
    exact congrArg y (LinearMap.congr_fun hro e₁)
  · have hg : ridgeGram lam x' = (1 + lam) • LinearMap.id := by
      rw [ridgeGram_def]
      ext v j
      simp [x', add_smul, one_smul]
    have hpos : 0 < 1 + lam := by linarith
    have hne : 1 + lam ≠ 0 := ne_of_gt hpos
    have hsymm : (ridgeGramEquiv hlam x').symm.toLinearMap = (1 + lam)⁻¹ • LinearMap.id := by
      ext v j
      refine congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w j)
        ((ridgeGramEquiv hlam x').injective ?_)
      change ridgeGramEquiv hlam x' ((ridgeGramEquiv hlam x').symm v) =
        ridgeGram lam x' ((1 + lam)⁻¹ • v)
      rw [(ridgeGramEquiv hlam x').apply_symm_apply, hg, LinearMap.smul_apply,
        LinearMap.id_apply, smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hf'_e1 : (ridgePredictor hlam x' y (rot90Equiv e₁)) 0 = -(1 / (1 + lam)) := by
      rw [ridgePredictor_def, ridgeRightOperator_def, hsymm]
      simp [x', rot90Equiv, e₁, y, div_eq_mul_inv]
    have hf_e1 :
        (ridgePredictor hlam (rot90Equiv.toLinearIsometry.toLinearMap ∘ₗ x') y e₁) 0 =
          1 / (1 + lam) := by
      have hro := ridgeRightOperator_comp_finEucMono hlam
        (X' := FinEucMono.mkOf (EuclideanSpace ℝ (Fin 2)))
        (X := FinEucMono.mkOf (EuclideanSpace ℝ (Fin 2)))
        rot90Equiv.toLinearIsometry x'
      have he0 : rot90Equiv (WithLp.toLp 2 ![1, 0]) = e₁ := by
        ext j
        fin_cases j
        · simp [rot90Equiv, e₁]
        · simp [rot90Equiv, e₁]
      have hcongr := congrArg y (LinearMap.congr_fun hro (WithLp.toLp 2 ![1, 0]))
      have hlhs_eq :
          ridgePredictor hlam (rot90Equiv.toLinearIsometry.toLinearMap ∘ₗ x') y e₁ =
            ridgePredictor hlam x' y (WithLp.toLp 2 ![1, 0]) := by
        rw [← he0]
        exact hcongr
      rw [hlhs_eq, ridgePredictor_def, ridgeRightOperator_def, hsymm]
      simp [x', y, div_eq_mul_inv]
    intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    rw [hf'_e1, hf_e1] at h0
    have hpos_div : 0 < 1 / (1 + lam) := div_pos one_pos hpos
    linarith

/-- Counterexample clarifying the edge cases of the 1D ridge scaling equality (`main.tex:193`):
for `λ = 1 > 0`, `ridge1DScalar λ (b * c) = ridge1DScalar λ b / c` holds at the orthogonal
reflection `c = -1` (`b = 1`) and at `b = 0` (`c = 2`), so non-orthogonality (`|c| ≠ 1`) and
`b ≠ 0` in `ridge1DScalar_scaling_eq_iff` are both sharp. -/
theorem counterexample_ridge_1d_scaling_unit_or_zero :
    (1 : ℝ) ≠ 0 ∧
      ridge1DScalar 1 (1 * (-1)) = ridge1DScalar 1 1 / (-1) ∧
      ridge1DScalar 1 (0 * 2) = ridge1DScalar 1 0 / 2 := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · rw [ridge1DScalar_def, ridge1DScalar_def]
    norm_num
  · rw [ridge1DScalar_def, ridge1DScalar_def]
    norm_num

end Papers.arxiv_1905_02072
