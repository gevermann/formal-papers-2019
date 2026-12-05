module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "From Kontsevich Graphs to
   Feynman graphs, a Viewpoint from the Star Products of Scalar Fields", arXiv:1908.09666 (v4),
   https://arxiv.org/abs/1908.09666. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_09666.FieldFunctional
public import Papers.arxiv_1908_09666.WickExpectation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Field-Level Wick Theorem, Wick Powers, and Expectations

Formalizes Remark 5.1(2) and Section 5 (Part B: Theorem 5.1 through Remark 5.2, Eqs. (5.5)–(5.9))
of `arXiv:1908.09666v4` under standard Lean axioms:
- Remark 5.1(2) (`main.tex`, lines 1815–1843): commutativity equivalence
  (`fieldStarPointwise_comm_iff_isSymm`, `fieldStar_comm_iff_isSymm`), propagator change
  (`fieldStarPointwise_change_propagator`, `seriesCoeff_fieldStarPointwise_change_propagator`),
  nested bracket & Jacobi identity (`nestedFieldPoissonBracketPointwise`,
  `fieldPoissonBracket_jacobi`), and `fieldCoordStar` (`fieldCoordStar_eq_multiTensorStar`,
  `contMDiff_fieldCoordStarCoeff`, `fieldCoordStarSmooth`).
- Theorem 5.1 (Eq. (5.5), `main.tex`, lines 1853–1873): `fieldWickTheorem`,
  `fieldWickTheorem_coeff`, `fieldWickTheorem_coeff_zero_right`.
- Field Wick powers (Eqs. (5.6)–(5.7), `main.tex`, lines 1876–1892): `fieldWickPow`,
  `seriesCoeff_fieldWickPow`, `fieldWickPow_eq_evalAt_wickPow`, `fieldWickPow_eval_eq_hermiteℝ`,
  `contMDiff_fieldWickPowCoeff`, `fieldWickPowSmooth`, `fieldWickPow_inversion`.
- Corollary 5.1 (Eq. (5.8), `main.tex`, lines 1894–1925): `fieldWickMonomialStar`,
  `fieldWickMonomialStar_coeff` (repaired with descending factorials),
  `contMDiff_fieldWickMonomialStarCoeff`, `fieldWickMonomialStarSmooth`, and
  `cor5_1_source_formula_false` refuting `sourceFieldCor5_1Rhs` (using `Nat.choose`).
- Definition 5.3 (Eq. (5.9), `main.tex`, lines 1931–1949) & Remark 5.2 (`main.tex`,
  lines 1951–1958): `fieldWickMonomialStar_coeff_eq_zero_of_gt`,
  `fieldWickMonomialStar_top_coeff`, `fieldWickExpectation`, `fieldWickExpectation_zero_eq`
  (repaired with `∏ i, (n i)!`), `contMDiff_fieldWickExpectation`, `fieldWickExpectationSmooth`,
  `fieldWickExpectation_ne_zero_iff_isAdmissibleSeq`, and counterexamples
  `def5_3_source_formula_ne_fieldWickExpectation` and `def5_3_nonzero_of_nonadmissible_diag`.
  Remark 5.2 notes wavefront-set conditions on distributional propagators.
-/

public section

namespace Papers.arxiv_1908_09666

open scoped Manifold ContDiff TensorProduct Papers.arxiv_1908_09666
open TopologicalSpace

section FieldRemark51

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] {d : ℕ}

/-! ### Commutativity Criterion and Change of Propagator (Remark 5.1(2)) -/

/-- For `d ≠ 0`, pointwise commutativity of `fieldStarPointwise K` is equivalent to symmetry of
`K`. -/
theorem fieldStarPointwise_comm_iff_isSymm [NeZero d] (K : FieldPropagator I X) :
    (∀ (φ : ScalarField I X) (f g : SmoothFun d) (x y : Fin d → X),
      fieldStarPointwise K φ f g x y = fieldStarPointwise K φ g f y x) ↔
      ∀ a b : X, K (a, b) = K (b, a) := by
  refine ⟨fun hcomm a b ↦ ?_, fun hK φ f g x y ↦ powerSeries_ext_seriesCoeff fun k ↦
    fieldStarPointwise_comm_of_symm K hK φ f g x y k⟩
  let φ₀ : ScalarField I X := ⟨fun _ ↦ 0, contMDiff_const⟩
  have h1 := congrArg (seriesCoeff 1)
    (hcomm φ₀ (coordFun 0) (coordFun 0) (fun _ ↦ a) (fun _ ↦ b))
  rw [seriesCoeff_one_fieldStarPointwise, seriesCoeff_one_fieldStarPointwise] at h1
  have hcol (u v : X) : (∑ i : Fin d, ∑ j : Fin d, K (u, v) *
      partialDerivSmooth i (coordFun 0) ⟨fieldEval φ₀ (fun _ ↦ u), trivial⟩ *
      partialDerivSmooth j (coordFun 0) ⟨fieldEval φ₀ (fun _ ↦ v), trivial⟩) = K (u, v) := by
    rw [Finset.sum_eq_single 0 _ (fun h ↦ (h (Finset.mem_univ 0)).elim),
      Finset.sum_eq_single 0 _ (fun h ↦ (h (Finset.mem_univ 0)).elim)]
    · simp
    · intro j _ hj; simp [partialDerivSmooth_coordFun, hj]
    · intro i _ hi; exact Finset.sum_eq_zero fun _ _ ↦ by simp [partialDerivSmooth_coordFun, hi]
  simpa only [hcol] using h1

/-- For `d ≠ 0`, commutativity of `fieldStar K` at all orders `k` is equivalent to symmetry of
`K` (Remark 5.1(2)). -/
theorem fieldStar_comm_iff_isSymm [NeZero d] (K : FieldPropagator I X) :
    (∀ (φ : ScalarField I X) (f g : SmoothFun d) (k : ℕ) (x y : Fin d → X),
      seriesCoeff k (fieldStar K φ f g) (x, y) =
        seriesCoeff k (fieldStar K φ g f) (y, x)) ↔
      ∀ a b : X, K (a, b) = K (b, a) :=
  ⟨fun hcomm ↦ (fieldStarPointwise_comm_iff_isSymm (d := d) K).mp fun φ f g x y ↦
    powerSeries_ext_seriesCoeff fun k ↦ by
      simpa only [seriesCoeff_fieldStar_apply] using hcomm φ f g k x y,
    fun hK φ f g k x y ↦ fieldStar_comm_of_symm K hK φ f g k x y⟩

private lemma tensorSplit_symm_comp_id (n : ℕ) :
    (tensorSplitEquiv (d := n) (𝒜 := ℝ) 1 1).symm.toLinearMap.comp
      (tensorSplitEquiv 1 1).toLinearMap = LinearMap.id := by ext T; simp

/-- Tensor-form change-of-propagator identity for `fieldStarPointwise` (Remark 5.1(2)). -/
theorem fieldStarPointwise_change_propagator (K K' : FieldPropagator I X)
    (φ : ScalarField I X) (f g : SmoothFun d) (x y : Fin d → X) :
    fieldStarPointwise K φ f g x y =
      mapSeries (tensorBivectorEvalPair (fieldEval φ x) (fieldEval φ y))
        (formalExpSeries
          (bivectorOp (d := d) (𝒜 := ℝ) (m := 1) (n := 1)
            (evalPropagatorMatrix K x y - evalPropagatorMatrix K' x y))
          (mapSeries (tensorSplitEquiv (d := d) (𝒜 := ℝ) 1 1).symm.toLinearMap
            (tensorStar (evalPropagatorMatrix K' x y)
              (ofTensor1 (ofSmoothFun f)) (ofTensor1 (ofSmoothFun g))))) := by
  rw [tensorStar_apply, mapSeries_comp, tensorSplit_symm_comp_id, mapSeries_id, bivectorOp_sub,
    ← formalExp_sub_factor (commute_bivectorOp _ _), fieldStarPointwise_def]

/-- Coefficientwise change-of-propagator expansion of `fieldStarPointwise` in powers of
`K(x_i, y_j) - K'(x_i, y_j)`. -/
theorem seriesCoeff_fieldStarPointwise_change_propagator (K K' : FieldPropagator I X)
    (φ : ScalarField I X) (f g : SmoothFun d) (x y : Fin d → X) (k : ℕ) :
    seriesCoeff k (fieldStarPointwise K φ f g x y) =
      ∑ q ∈ Finset.antidiagonal k, (q.1.factorial : ℝ)⁻¹ *
        ∑ p : Fin q.1 → Fin d × Fin d,
          (∏ r : Fin q.1, (K (x (p r).1, y (p r).2) - K' (x (p r).1, y (p r).2))) *
            seriesCoeff q.2 (fieldStarPointwise K' φ
              (partialDerivSmoothList (List.ofFn fun r ↦ (p r).1) f)
              (partialDerivSmoothList (List.ofFn fun r ↦ (p r).2) g) x y) := by
  rw [fieldStarPointwise_change_propagator K K' φ f g x y, tensorStar_apply, mapSeries_comp,
    tensorSplit_symm_comp_id, mapSeries_id, seriesCoeff_mapSeries, seriesCoeff_formalExpSeries,
    map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [seriesCoeff_formalExp, map_smul, Algebra.algebraMap_self, RingHom.id_apply,
    smul_eq_mul]
  congr 1
  have hcomm := (((commute_bivectorOp (d := d) (𝒜 := ℝ) (m := 1) (n := 1)
    (evalPropagatorMatrix K x y - evalPropagatorMatrix K' x y)
    (evalPropagatorMatrix K' x y)).pow_left q.1).pow_right q.2).eq
  rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp, bivectorOp_pow_ofTensor1, map_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, seriesCoeff_fieldStarPointwise]
  simp only [Matrix.sub_apply, evalPropagatorMatrix_apply]; ring

/-! ### Nested Three-Point Field Poisson Bracket and Jacobi Identity (Remark 5.1(2)) -/

/-- Three-point nested field Poisson bracket `{{f(φ(x)), g(φ(y))}_K, h(φ(z))}_K` on
`(Fin d → X)^3` (Remark 5.1(2)). -/
noncomputable def nestedFieldPoissonBracketPointwise (K : FieldPropagator I X)
    (φ : ScalarField I X) (f g h : SmoothFun d) (x y z : Fin d → X) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d, ∑ u : Fin d, ∑ v : Fin d,
    (K (x i, y j) - K (y j, x i)) * (K (x u, z v) - K (z v, x u)) *
      partialDerivSmooth u (partialDerivSmooth i f) ⟨fieldEval φ x, trivial⟩ *
      partialDerivSmooth j g ⟨fieldEval φ y, trivial⟩ *
      partialDerivSmooth v h ⟨fieldEval φ z, trivial⟩) +
  (∑ i : Fin d, ∑ j : Fin d, ∑ u : Fin d, ∑ v : Fin d,
    (K (x i, y j) - K (y j, x i)) * (K (y u, z v) - K (z v, y u)) *
      partialDerivSmooth i f ⟨fieldEval φ x, trivial⟩ *
      partialDerivSmooth u (partialDerivSmooth j g) ⟨fieldEval φ y, trivial⟩ *
      partialDerivSmooth v h ⟨fieldEval φ z, trivial⟩)
theorem nestedFieldPoissonBracketPointwise_def (K : FieldPropagator I X)
    (φ : ScalarField I X) (f g h : SmoothFun d) (x y z : Fin d → X) :
    nestedFieldPoissonBracketPointwise K φ f g h x y z =
      (∑ i : Fin d, ∑ j : Fin d, ∑ u : Fin d, ∑ v : Fin d,
        (K (x i, y j) - K (y j, x i)) * (K (x u, z v) - K (z v, x u)) *
          partialDerivSmooth u (partialDerivSmooth i f) ⟨fieldEval φ x, trivial⟩ *
          partialDerivSmooth j g ⟨fieldEval φ y, trivial⟩ *
          partialDerivSmooth v h ⟨fieldEval φ z, trivial⟩) +
      (∑ i : Fin d, ∑ j : Fin d, ∑ u : Fin d, ∑ v : Fin d,
        (K (x i, y j) - K (y j, x i)) * (K (y u, z v) - K (z v, y u)) *
          partialDerivSmooth i f ⟨fieldEval φ x, trivial⟩ *
          partialDerivSmooth u (partialDerivSmooth j g) ⟨fieldEval φ y, trivial⟩ *
          partialDerivSmooth v h ⟨fieldEval φ z, trivial⟩) := by rfl

/-- Three-variable Jacobi identity for the pointwise field Poisson bracket on `(Fin d → X)^3`
(Remark 5.1(2)). -/
theorem fieldPoissonBracket_jacobi (K : FieldPropagator I X) (φ : ScalarField I X)
    (f g h : SmoothFun d) (x y z : Fin d → X) :
    nestedFieldPoissonBracketPointwise K φ f g h x y z +
      nestedFieldPoissonBracketPointwise K φ g h f y z x +
      nestedFieldPoissonBracketPointwise K φ h f g z x y = 0 := by
  let A (a b c : SmoothFun d) (p q r : Fin d → X) : ℝ :=
    ∑ i : Fin d, ∑ j : Fin d, ∑ u : Fin d, ∑ v : Fin d,
      (K (p i, q j) - K (q j, p i)) * (K (p u, r v) - K (r v, p u)) *
        partialDerivSmooth u (partialDerivSmooth i a) ⟨fieldEval φ p, trivial⟩ *
        partialDerivSmooth j b ⟨fieldEval φ q, trivial⟩ *
        partialDerivSmooth v c ⟨fieldEval φ r, trivial⟩
  let B (a b c : SmoothFun d) (p q r : Fin d → X) : ℝ :=
    ∑ i : Fin d, ∑ j : Fin d, ∑ u : Fin d, ∑ v : Fin d,
      (K (p i, q j) - K (q j, p i)) * (K (q u, r v) - K (r v, q u)) *
        partialDerivSmooth i a ⟨fieldEval φ p, trivial⟩ *
        partialDerivSmooth u (partialDerivSmooth j b) ⟨fieldEval φ q, trivial⟩ *
        partialDerivSmooth v c ⟨fieldEval φ r, trivial⟩
  have hp (F : Fin d → Fin d → Fin d → Fin d → ℝ) : (∑ i, ∑ j, ∑ u, ∑ v, F i j u v) =
      ∑ w : (Fin d × Fin d) × (Fin d × Fin d), F w.1.1 w.1.2 w.2.1 w.2.2 := by
    simp only [Fintype.sum_prod_type]
  have hB (a b c : SmoothFun d) (p q r : Fin d → X) : B a b c p q r = -A b c a q r p := by
    dsimp only [A, B]; rw [hp, hp, ← Finset.sum_neg_distrib]
    let e : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ ((Fin d × Fin d) × (Fin d × Fin d)) :=
      ⟨fun w ↦ ((w.2.1, w.2.2), (w.1.2, w.1.1)), fun w ↦ ((w.2.2, w.2.1), (w.1.1, w.1.2)),
        fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
    refine Fintype.sum_equiv e _ _ fun ⟨⟨i, j⟩, ⟨u, v⟩⟩ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]; rw [partialDerivSmooth_comm u j b]; ring
  change (A f g h x y z + B f g h x y z) + (A g h f y z x + B g h f y z x) +
    (A h f g z x y + B h f g z x y) = 0
  rw [hB f g h x y z, hB g h f y z x, hB h f g z x y]; ring

/-! ### Multi-Factor Field Star Product `fieldCoordStar` (Remark 5.1(2)) -/

/-- The `d`-fold field star product `f₁(φ(x₁)) ★_K ⋯ ★_K f_d(φ(x_d))` in `PowerSeries ℝ`. -/
noncomputable def fieldCoordStar (K : FieldPropagator I X) (φ : ScalarField I X)
    (f : Fin d → SmoothFun1) (x : Fin d → X) : PowerSeries ℝ :=
  mapSeries (evalAt (fieldEval φ x)).toLinearMap
    (coordStarProd (evalPropagatorMatrix K x x) f).toPowerSeries
theorem fieldCoordStar_def (K : FieldPropagator I X) (φ : ScalarField I X)
    (f : Fin d → SmoothFun1) (x : Fin d → X) :
    fieldCoordStar K φ f x = mapSeries (evalAt (fieldEval φ x)).toLinearMap
      (coordStarProd (evalPropagatorMatrix K x x) f).toPowerSeries := by rfl
@[simp] theorem seriesCoeff_fieldCoordStar (K : FieldPropagator I X) (φ : ScalarField I X)
    (f : Fin d → SmoothFun1) (x : Fin d → X) (k : ℕ) :
    seriesCoeff k (fieldCoordStar K φ f x) = evalAt (fieldEval φ x)
      (seriesCoeff k (coordStarProd (evalPropagatorMatrix K x x) f).toPowerSeries) := by
  simp [fieldCoordStar_def]

/-- `fieldCoordStar` equals `multiTensorStar (evalPropagatorMatrix K x x)` evaluated via
`evalAt (fieldEval φ x) ∘ tensorMul` (Remark 5.1(2)). -/
theorem fieldCoordStar_eq_multiTensorStar (K : FieldPropagator I X) (φ : ScalarField I X)
    (f : Fin d → SmoothFun1) (x : Fin d → X) :
    fieldCoordStar K φ f x =
      mapSeries ((evalAt (fieldEval φ x)).toLinearMap.comp tensorMul)
        (multiTensorStar (evalPropagatorMatrix K x x)
          (fun i ↦ ofSmoothFun (coordEmbed i (f i)))) := by
  rw [← mapSeries_comp, mapSeries_tensorMul_multiTensorStar, ← coordStarProd_def,
    fieldCoordStar_def]

private lemma contMDiff_evalSmoothFun1 (φ : ScalarField I X) (g : SmoothFun1) (i : Fin d) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ I) 𝓘(ℝ, ℝ) ∞
      (fun x : Fin d → X ↦ g ⟨φ (x i), trivial⟩) := by
  simpa only [Function.comp_def, g.extend_apply_of_mem trivial] using
    (contDiffOn_univ.mp g.contDiffOn_extend).comp_contMDiff (φ.contMDiff.comp contMDiff_apply)

private lemma contMDiff_diagProp_entry (K : FieldPropagator I X) (i j : Fin d) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ I) 𝓘(ℝ, ℝ) ∞
      (fun x : Fin d → X ↦ K (x i, x j)) :=
  K.contMDiff.comp ((contMDiff_apply (i := i)).prodMk (contMDiff_apply (i := j)))

/-- Smoothness of each `ℏ^k` coefficient of `fieldCoordStar K φ f` on `Fin d → X`. -/
theorem contMDiff_fieldCoordStarCoeff (K : FieldPropagator I X) (φ : ScalarField I X)
    (f : Fin d → SmoothFun1) (k : ℕ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ I) 𝓘(ℝ, ℝ) ∞
      (fun x : Fin d → X ↦ seriesCoeff k (fieldCoordStar K φ f x)) := by
  have hexp (x : Fin d → X) : seriesCoeff k (fieldCoordStar K φ f x) =
      (k.factorial : ℝ)⁻¹ * ∑ M ∈ adjMatricesOfDeg d k, (M.multinomialCoeff : ℝ) *
        ((∏ p ∈ upperPairs d, K (x p.1, x p.2) ^ M.val p.1 p.2) *
          ∏ i : Fin d, (derivSmooth^[M.rowSum i] (f i)) ⟨φ (x i), trivial⟩) := by
    rw [seriesCoeff_fieldCoordStar, coordStarProd_coeff]
    simp only [map_smul, map_sum, map_prod, Algebra.algebraMap_self, RingHom.id_apply,
      smul_eq_mul, evalAt_ofSmoothFun, coordEmbed_apply, fieldEval_apply,
      evalPropagatorMatrix_apply]
  simp_rw [hexp]
  exact contMDiff_const.mul (ContMDiff.sum fun M _ ↦ contMDiff_const.mul
    ((ContMDiff.prod fun p _ ↦ (contMDiff_diagProp_entry K p.1 p.2).pow _).mul
      (ContMDiff.prod fun i _ ↦ contMDiff_evalSmoothFun1 φ _ i)))

/-- The `d`-fold field star product as a formal power series of smooth functions on `Fin d → X`. -/
noncomputable def fieldCoordStarSmooth (K : FieldPropagator I X) (φ : ScalarField I X)
    (f : Fin d → SmoothFun1) :
    PowerSeries C^∞⟮ModelWithCorners.pi fun _ : Fin d ↦ I, Fin d → X; ℝ⟯ :=
  PowerSeries.mk fun k ↦
    ⟨fun x ↦ seriesCoeff k (fieldCoordStar K φ f x), contMDiff_fieldCoordStarCoeff K φ f k⟩
@[simp] theorem seriesCoeff_fieldCoordStarSmooth_apply (K : FieldPropagator I X)
    (φ : ScalarField I X) (f : Fin d → SmoothFun1) (k : ℕ) (x : Fin d → X) :
    seriesCoeff k (fieldCoordStarSmooth K φ f) x = seriesCoeff k (fieldCoordStar K φ f x) :=
  DFunLike.congr_fun (seriesCoeff_mk k _) x

end FieldRemark51

/-! ### Theorem 5.1: Field-Level Wick Theorem (Eq. 5.5) -/

section FieldWickTheorem

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] {d : ℕ}

/-- Theorem 5.1 (series form): change-of-propagator identity for `fieldCoordStar`. -/
theorem fieldWickTheorem (K K' : FieldPropagator I X) (φ : ScalarField I X)
    (f : Fin d → SmoothFun1) (x : Fin d → X) :
    fieldCoordStar K φ f x =
      mapSeries (evalAt (fieldEval φ x)).toLinearMap
        (formalExpSeries
          (diagBivectorOp (evalPropagatorMatrix K x x - evalPropagatorMatrix K' x x))
          (coordStarProd (evalPropagatorMatrix K' x x) f).toPowerSeries) := by
  rw [fieldCoordStar_def, wick_theorem]

/-- Theorem 5.1 (Eq. (5.5), `main.tex`, lines 1853–1873): explicit `ℏ^n` coefficient comparing
`★_K` and `★_{K'}` for scalar fields. -/
theorem fieldWickTheorem_coeff (K K' : FieldPropagator I X) (φ : ScalarField I X)
    (f : Fin d → SmoothFun1) (x : Fin d → X) (n : ℕ) :
    seriesCoeff n (fieldCoordStar K φ f x) =
      ∑ p ∈ Finset.antidiagonal n, (p.1.factorial : ℝ)⁻¹ *
        ∑ M ∈ adjMatricesOfDeg d p.1, (M.multinomialCoeff : ℝ) *
          ((∏ q ∈ upperPairs d, (K (x q.1, x q.2) - K' (x q.1, x q.2)) ^ M.val q.1 q.2) *
            seriesCoeff p.2
              (fieldCoordStar K' φ (fun i ↦ derivSmooth^[M.rowSum i] (f i)) x)) := by
  rw [seriesCoeff_fieldCoordStar, wick_theorem_coeff _ (evalPropagatorMatrix K' x x)]
  simp only [map_sum, map_smul, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
    evalPropagatorMatrix_apply, seriesCoeff_fieldCoordStar]

/-- Specialization of Theorem 5.1 to `K' = 0`. -/
theorem fieldWickTheorem_coeff_zero_right (K : FieldPropagator I X) (φ : ScalarField I X)
    (f : Fin d → SmoothFun1) (x : Fin d → X) (n : ℕ) :
    seriesCoeff n (fieldCoordStar K φ f x) =
      (n.factorial : ℝ)⁻¹ * ∑ M ∈ adjMatricesOfDeg d n, (M.multinomialCoeff : ℝ) *
        ((∏ p ∈ upperPairs d, K (x p.1, x p.2) ^ M.val p.1 p.2) *
          ∏ i : Fin d, (derivSmooth^[M.rowSum i] (f i)) ⟨φ (x i), trivial⟩) := by
  rw [seriesCoeff_fieldCoordStar, wick_theorem_coeff_zero_right]
  simp only [map_smul, map_sum, map_prod, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
    evalAt_ofSmoothFun, coordEmbed_apply, fieldEval_apply, evalPropagatorMatrix_apply]

end FieldWickTheorem

/-! ### Field Wick Powers (Eqs. 5.6–5.7) -/

section FieldWickPowers

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- Field Wick power `:φ^l(x):_K` defined as `l`-fold star product `φ(x) ★_K ⋯ ★_K φ(x)`
(Eq. (5.6), `main.tex`, lines 1876–1882). -/
noncomputable def fieldWickPow (K : FieldPropagator I X) (φ : ScalarField I X)
    (l : ℕ) (x : X) : PowerSeries ℝ :=
  fieldCoordStar (d := l) K φ (fun _ ↦ idSmooth1) (fun _ ↦ x)
theorem fieldWickPow_def (K : FieldPropagator I X) (φ : ScalarField I X) (l : ℕ) (x : X) :
    fieldWickPow K φ l x = fieldCoordStar (d := l) K φ (fun _ ↦ idSmooth1) (fun _ ↦ x) := by rfl

/-- Explicit `ℏ^k` coefficient expansion of `:φ^l(x):_K` (Eq. (5.7), `main.tex`, lines
1885–1892). -/
theorem seriesCoeff_fieldWickPow (K : FieldPropagator I X) (φ : ScalarField I X)
    (l k : ℕ) (x : X) :
    seriesCoeff k (fieldWickPow K φ l x) =
      if 2 * k ≤ l then
        (l.factorial : ℝ) / ((2 ^ k * k.factorial * (l - 2 * k).factorial : ℕ) : ℝ) *
          (K (x, x)) ^ k * (φ x) ^ (l - 2 * k)
      else 0 := by
  rw [fieldWickPow_def, seriesCoeff_fieldCoordStar, seriesCoeff_eq_coeff,
    ← FormalStarSeries.coeff_def, coordStarProd_idSmooth1_coeff, map_sum]
  have hterm (M : AdjacencyMatrix l) (hM : M ∈ matchingAdjMatrices l k) :
      evalAt (fieldEval φ (fun _ : Fin l ↦ x))
        ((∏ p ∈ edgeSupport M, evalPropagatorMatrix (d := l) K (fun _ ↦ x) (fun _ ↦ x) p.1 p.2) •
          ∏ r ∈ Finset.univ \ vertexSupport M, ofSmoothFun (𝒜 := ℝ) (coordFun r)) =
        (K (x, x)) ^ k * (φ x) ^ (l - 2 * k) := by
    rw [map_smul, smul_eq_mul, map_prod]; congr 1
    · simp only [evalPropagatorMatrix_apply, Finset.prod_const, edgeSupport_card hM]
    · simp only [evalAt_ofSmoothFun, Algebra.algebraMap_self, RingHom.id_apply, coordFun_apply,
        fieldEval_apply, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, vertexSupport_card hM]
  split_ifs with hk
  · rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hmul : ((matchingAdjMatrices l k).card : ℝ) *
        ((2 ^ k * k.factorial * (l - 2 * k).factorial : ℕ) : ℝ) = (l.factorial : ℝ) := by
      exact_mod_cast card_matchingAdjMatrices_mul hk
    rw [eq_div_of_mul_eq (by positivity) hmul]
  · simp [matchingAdjMatrices_eq_empty_of_lt (Nat.lt_of_not_ge hk)]

/-- Equivalence between `fieldWickPow K φ l x` and one-variable `wickPow` evaluated at `φ(x)`. -/
theorem fieldWickPow_eq_evalAt_wickPow (K : FieldPropagator I X) (φ : ScalarField I X)
    (l : ℕ) (x : X) :
    fieldWickPow K φ l x =
      mapSeries (evalAt (WithLp.toLp 2 (fun _ : Fin 1 ↦ φ x))).toLinearMap
        (wickPow (d := 1) (Matrix.of fun _ _ ↦ K (x, x)) 0 l).toPowerSeries := by
  refine powerSeries_ext_seriesCoeff fun k ↦ ?_
  rw [seriesCoeff_fieldWickPow, seriesCoeff_mapSeries, seriesCoeff_eq_coeff,
    ← FormalStarSeries.coeff_def, wickPow_coeff]
  split_ifs
  · simp only [map_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, Matrix.of_apply,
      AlgHom.toLinearMap_apply, map_pow, evalAt_ofSmoothFun, coordFun_apply]; ring
  · rw [map_zero]

/-- Specialization `K(x, x) = -1` expresses `fieldWickPow` at `ℏ = 1` via `TauCeti.hermiteℝ l`
(Eq. (5.7), `main.tex`, lines 1885–1892). -/
theorem fieldWickPow_eval_eq_hermiteℝ (K : FieldPropagator I X) (φ : ScalarField I X)
    (l : ℕ) (x : X) (hK : K (x, x) = -1) :
    ∑ k ∈ Finset.range (l / 2 + 1), seriesCoeff k (fieldWickPow K φ l x) =
      (TauCeti.hermiteℝ l).eval (φ x) := by
  have h := wickPow_evalAt_eq_hermiteℝ (Matrix.of fun _ _ : Fin 1 ↦ K (x, x)) 0
    (by simp [hK]) l (WithLp.toLp 2 fun _ : Fin 1 ↦ φ x)
  rw [fieldWickPow_eq_evalAt_wickPow]
  simp_rw [seriesCoeff_mapSeries, seriesCoeff_eq_coeff, ← FormalStarSeries.coeff_def,
    AlgHom.toLinearMap_apply]
  exact h

/-- Smoothness of each `ℏ^k` coefficient of `fieldWickPow K φ l` on `X`. -/
theorem contMDiff_fieldWickPowCoeff (K : FieldPropagator I X) (φ : ScalarField I X) (l k : ℕ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : X ↦ seriesCoeff k (fieldWickPow K φ l x)) := by
  simp_rw [seriesCoeff_fieldWickPow]; split_ifs
  · exact (contMDiff_const.mul ((K.contMDiff.comp (contMDiff_id.prodMk contMDiff_id)).pow k)).mul
      (φ.contMDiff.pow (l - 2 * k))
  · exact contMDiff_const

/-- The field Wick power `:φ^l:_K` as a formal power series of smooth functions on `X`. -/
noncomputable def fieldWickPowSmooth (K : FieldPropagator I X) (φ : ScalarField I X) (l : ℕ) :
    PowerSeries C^∞⟮I, X; ℝ⟯ :=
  PowerSeries.mk fun k ↦
    ⟨fun x ↦ seriesCoeff k (fieldWickPow K φ l x), contMDiff_fieldWickPowCoeff K φ l k⟩
@[simp] theorem seriesCoeff_fieldWickPowSmooth_apply (K : FieldPropagator I X)
    (φ : ScalarField I X) (l k : ℕ) (x : X) :
    seriesCoeff k (fieldWickPowSmooth K φ l) x = seriesCoeff k (fieldWickPow K φ l x) :=
  DFunLike.congr_fun (seriesCoeff_mk k _) x

/-- Wick-power inversion formula for fields expressing `φ(x)^l` via `fieldWickPow`. -/
theorem fieldWickPow_inversion (K : FieldPropagator I X) (φ : ScalarField I X)
    (l n : ℕ) (x : X) :
    (if n = 0 then (φ x) ^ l else 0) =
      ∑ p ∈ Finset.antidiagonal n,
        if 2 * p.1 ≤ l then
          (-1 : ℝ) ^ p.1 * (l.factorial : ℝ) /
              ((2 ^ p.1 * p.1.factorial * (l - 2 * p.1).factorial : ℕ) : ℝ) *
            (K (x, x)) ^ p.1 * seriesCoeff p.2 (fieldWickPow K φ (l - 2 * p.1) x)
        else 0 := by
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ φ x
  have h := congrArg (evalAt u) (wickPow_inversion (Matrix.of fun _ _ : Fin 1 ↦ K (x, x)) 0 l n)
  have hlhs : evalAt u (if n = 0 then ofSmoothFun (𝒜 := ℝ) (coordFun 0 ^ l) else 0) =
      if n = 0 then (φ x) ^ l else 0 := by
    split_ifs <;> [ (rw [map_pow, map_pow, evalAt_ofSmoothFun]; simp [u]) ; exact map_zero _ ]
  rw [map_sum, hlhs] at h; rw [h]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs
  · rw [fieldWickPow_eq_evalAt_wickPow, seriesCoeff_mapSeries, seriesCoeff_eq_coeff,
      ← FormalStarSeries.coeff_def, AlgHom.toLinearMap_apply]
    simp only [map_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, Matrix.of_apply]
    ring
  · exact map_zero _

end FieldWickPowers

/-! ### Corollary 5.1: Field Wick Monomial Star Products (Eq. (5.8)) -/

section FieldWickMonomialStar

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] {d : ℕ}

/-- Pointwise evaluation at `φ(x)` of `:φ^{n_1}(x_1):_K ★_{K_1} ⋯ ★_{K_1} :φ^{n_d}(x_d):_K`. -/
noncomputable def fieldWickMonomialStar (K K₁ : FieldPropagator I X) (φ : ScalarField I X)
    (n : Fin d → ℕ) (x : Fin d → X) : PowerSeries ℝ :=
  mapSeries (evalAt (fieldEval φ x)).toLinearMap
    (wickMonomialProd (evalPropagatorMatrix K x x) (evalPropagatorMatrix K₁ x x) n).toPowerSeries
theorem fieldWickMonomialStar_def (K K₁ : FieldPropagator I X) (φ : ScalarField I X)
    (n : Fin d → ℕ) (x : Fin d → X) :
    fieldWickMonomialStar K K₁ φ n x = mapSeries (evalAt (fieldEval φ x)).toLinearMap
      (wickMonomialProd (evalPropagatorMatrix K x x)
        (evalPropagatorMatrix K₁ x x) n).toPowerSeries := by rfl
@[simp] theorem seriesCoeff_fieldWickMonomialStar (K K₁ : FieldPropagator I X)
    (φ : ScalarField I X) (n : Fin d → ℕ) (x : Fin d → X) (m : ℕ) :
    seriesCoeff m (fieldWickMonomialStar K K₁ φ n x) = evalAt (fieldEval φ x)
      ((wickMonomialProd (evalPropagatorMatrix K x x)
        (evalPropagatorMatrix K₁ x x) n).coeff m) := by
  rw [fieldWickMonomialStar_def, seriesCoeff_mapSeries, seriesCoeff_eq_coeff,
    ← FormalStarSeries.coeff_def, AlgHom.toLinearMap_apply]

/-- Corollary 5.1 (repaired Eq. 5.8): `ℏ^m` coefficient of
`:φ^{n_1}(x_1):_K ★_{K_1} ⋯ ★_{K_1} :φ^{n_d}(x_d):_K` expanded via `★_{K_2}` with descending
factorials `∏ i, (n i).descFactorial (M.rowSum i)`. -/
theorem fieldWickMonomialStar_coeff (K K₁ K₂ : FieldPropagator I X) (φ : ScalarField I X)
    (n : Fin d → ℕ) (x : Fin d → X) (m : ℕ) :
    seriesCoeff m (fieldWickMonomialStar K K₁ φ n x) =
      ∑ p ∈ Finset.antidiagonal m, (p.1.factorial : ℝ)⁻¹ *
        ∑ M ∈ (adjMatricesOfDeg d p.1).filter fun M ↦ ∀ i, M.rowSum i ≤ n i,
          (M.multinomialCoeff : ℝ) *
            ((∏ i : Fin d, ((n i).descFactorial (M.rowSum i) : ℝ)) *
              ((∏ q ∈ upperPairs d,
                  (K₁ (x q.1, x q.2) - K₂ (x q.1, x q.2)) ^ M.val q.1 q.2) *
                seriesCoeff p.2
                  (fieldWickMonomialStar K K₂ φ (fun i ↦ n i - M.rowSum i) x))) := by
  rw [seriesCoeff_fieldWickMonomialStar, wick_theorem_wickPow_coeff _ _
    (evalPropagatorMatrix K₂ x x) n m]
  simp only [map_sum, map_smul, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
    evalPropagatorMatrix_apply, seriesCoeff_fieldWickMonomialStar]

private lemma contMDiff_evalAt_wickPow_coeff (K : FieldPropagator I X) (φ : ScalarField I X)
    (i : Fin d) (r k : ℕ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ I) 𝓘(ℝ, ℝ) ∞
      (fun x : Fin d → X ↦ evalAt (fieldEval φ x)
        ((wickPow (evalPropagatorMatrix K x x) i r).coeff k)) := by
  simp_rw [wickPow_coeff]; split_ifs
  · simp only [map_smul, map_pow, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      evalPropagatorMatrix_apply, evalAt_ofSmoothFun, coordFun_apply, fieldEval_apply]
    exact contMDiff_const.mul (((contMDiff_diagProp_entry K i i).pow k).mul
      ((φ.contMDiff.comp contMDiff_apply).pow (r - 2 * k)))
  · simp only [map_zero]; exact contMDiff_const

/-- Smoothness of each `ℏ^m` coefficient of `fieldWickMonomialStar K K₁ φ n` on `Fin d → X`. -/
theorem contMDiff_fieldWickMonomialStarCoeff (K K₁ : FieldPropagator I X) (φ : ScalarField I X)
    (n : Fin d → ℕ) (m : ℕ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ I) 𝓘(ℝ, ℝ) ∞
      (fun x : Fin d → X ↦ seriesCoeff m (fieldWickMonomialStar K K₁ φ n x)) := by
  have hexp (x : Fin d → X) : seriesCoeff m (fieldWickMonomialStar K K₁ φ n x) =
      ∑ p ∈ Finset.antidiagonal m, (p.1.factorial : ℝ)⁻¹ *
        ∑ M ∈ (adjMatricesOfDeg d p.1).filter fun M ↦ ∀ i, M.rowSum i ≤ n i,
          (M.multinomialCoeff : ℝ) *
            ((∏ i : Fin d, ((n i).descFactorial (M.rowSum i) : ℝ)) *
              ((∏ q ∈ upperPairs d, K₁ (x q.1, x q.2) ^ M.val q.1 q.2) *
                evalAt (fieldEval φ x) (PowerSeries.coeff p.2
                  (∏ i : Fin d, (wickPow (evalPropagatorMatrix K x x) i
                    (n i - M.rowSum i)).toPowerSeries)))) := by
    rw [seriesCoeff_fieldWickMonomialStar, wick_theorem_wickPow_coeff_zero_right]
    simp only [map_sum, map_smul, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
      evalPropagatorMatrix_apply]
  simp_rw [hexp, PowerSeries.coeff_prod, map_sum, map_prod, ← FormalStarSeries.coeff_def]
  exact ContMDiff.sum fun p _ ↦ contMDiff_const.mul (ContMDiff.sum fun M _ ↦
    contMDiff_const.mul (contMDiff_const.mul
      ((ContMDiff.prod fun q _ ↦ (contMDiff_diagProp_entry K₁ q.1 q.2).pow _).mul
        (ContMDiff.sum fun l _ ↦ ContMDiff.prod fun i _ ↦
          contMDiff_evalAt_wickPow_coeff K φ i _ (l i)))))

/-- The Wick monomial star product as a formal power series of smooth functions on `Fin d → X`. -/
noncomputable def fieldWickMonomialStarSmooth (K K₁ : FieldPropagator I X)
    (φ : ScalarField I X) (n : Fin d → ℕ) :
    PowerSeries C^∞⟮ModelWithCorners.pi fun _ : Fin d ↦ I, Fin d → X; ℝ⟯ :=
  PowerSeries.mk fun m ↦ ⟨fun x ↦ seriesCoeff m (fieldWickMonomialStar K K₁ φ n x),
    contMDiff_fieldWickMonomialStarCoeff K K₁ φ n m⟩
@[simp] theorem seriesCoeff_fieldWickMonomialStarSmooth_apply (K K₁ : FieldPropagator I X)
    (φ : ScalarField I X) (n : Fin d → ℕ) (m : ℕ) (x : Fin d → X) :
    seriesCoeff m (fieldWickMonomialStarSmooth K K₁ φ n) x =
      seriesCoeff m (fieldWickMonomialStar K K₁ φ n x) :=
  DFunLike.congr_fun (seriesCoeff_mk m _) x

/-- The uncorrected right-hand side of Eq. (5.8) in `arXiv:1908.09666v4` (`main.tex`, lines
1898–1924), using `Nat.choose (n i) (M.rowSum i)` without `(M.rowSum i)!`. -/
noncomputable def sourceFieldCor5_1Rhs (K K₁ K₂ : FieldPropagator I X) (φ : ScalarField I X)
    (n : Fin d → ℕ) (x : Fin d → X) (m : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal m, (p.1.factorial : ℝ)⁻¹ *
    ∑ M ∈ (adjMatricesOfDeg d p.1).filter fun M ↦ ∀ i, M.rowSum i ≤ n i,
      (M.multinomialCoeff : ℝ) * ((∏ i : Fin d, ((n i).choose (M.rowSum i) : ℝ)) *
        ((∏ q ∈ upperPairs d, (K₁ (x q.1, x q.2) - K₂ (x q.1, x q.2)) ^ M.val q.1 q.2) *
          seriesCoeff p.2 (fieldWickMonomialStar K K₂ φ (fun i ↦ n i - M.rowSum i) x)))
theorem sourceFieldCor5_1Rhs_def (K K₁ K₂ : FieldPropagator I X) (φ : ScalarField I X)
    (n : Fin d → ℕ) (x : Fin d → X) (m : ℕ) :
    sourceFieldCor5_1Rhs K K₁ K₂ φ n x m =
      ∑ p ∈ Finset.antidiagonal m, (p.1.factorial : ℝ)⁻¹ *
        ∑ M ∈ (adjMatricesOfDeg d p.1).filter fun M ↦ ∀ i, M.rowSum i ≤ n i,
          (M.multinomialCoeff : ℝ) * ((∏ i : Fin d, ((n i).choose (M.rowSum i) : ℝ)) *
            ((∏ q ∈ upperPairs d, (K₁ (x q.1, x q.2) - K₂ (x q.1, x q.2)) ^ M.val q.1 q.2) *
              seriesCoeff p.2 (fieldWickMonomialStar K K₂ φ (fun i ↦ n i - M.rowSum i) x))) :=
  by rfl

end FieldWickMonomialStar

/-! ### Definition 5.3: Field Wick Expectations (Eq. (5.9)) -/

section FieldWickExpectation

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] {d : ℕ}

/-- Definition 5.3: the field-level Wick expectation
`⟨:φ^{n_1}(x_1):_K ★_{K'} ⋯ ★_{K'} :φ^{n_d}(x_d):_K⟩` at `x : Fin d → X`. -/
noncomputable def fieldWickExpectation (K K' : FieldPropagator I X) (n : Fin d → ℕ)
    (x : Fin d → X) : ℝ :=
  wickExpectation (evalPropagatorMatrix K x x) (evalPropagatorMatrix K' x x) n
theorem fieldWickExpectation_def (K K' : FieldPropagator I X) (n : Fin d → ℕ)
    (x : Fin d → X) :
    fieldWickExpectation K K' n x =
      wickExpectation (evalPropagatorMatrix K x x) (evalPropagatorMatrix K' x x) n := by rfl

/-- Polynomial degree bound in `ℏ`: `seriesCoeff m (fieldWickMonomialStar K K₁ φ n x) = 0`
whenever `∑ i, n i < 2 * m`. -/
theorem fieldWickMonomialStar_coeff_eq_zero_of_gt (K K₁ : FieldPropagator I X)
    (φ : ScalarField I X) (n : Fin d → ℕ) (x : Fin d → X) {m : ℕ}
    (h : ∑ i : Fin d, n i < 2 * m) :
    seriesCoeff m (fieldWickMonomialStar K K₁ φ n x) = 0 := by
  rw [seriesCoeff_fieldWickMonomialStar, wickMonomialProd_coeff_eq_zero_of_gt _ _ _ h, map_zero]

/-- When `∑ i, n i = 2 * m`, the top `ℏ^m` coefficient of `fieldWickMonomialStar K K₁ φ n x`
equals `fieldWickExpectation K K₁ n x`, independent of the field `φ`. -/
theorem fieldWickMonomialStar_top_coeff (K K₁ : FieldPropagator I X) (φ : ScalarField I X)
    (n : Fin d → ℕ) (x : Fin d → X) {m : ℕ} (hm : ∑ i : Fin d, n i = 2 * m) :
    seriesCoeff m (fieldWickMonomialStar K K₁ φ n x) = fieldWickExpectation K K₁ n x := by
  rw [seriesCoeff_fieldWickMonomialStar, wickMonomialProd_top_coeff_eq_algebraMap _ _ _ hm,
    AlgHom.commutes]; rfl

/-- Definition 5.3 (repaired Eq. 5.9 for `K = 0` with `∏ i, (n i)!`). -/
theorem fieldWickExpectation_zero_eq (K' : FieldPropagator I X) (n : Fin d → ℕ)
    (x : Fin d → X) {m : ℕ} (hm : ∑ i : Fin d, n i = 2 * m) :
    fieldWickExpectation (0 : FieldPropagator I X) K' n x = (m.factorial : ℝ)⁻¹ *
      ∑ M ∈ (adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i = n i,
        (M.multinomialCoeff : ℝ) * ((∏ i : Fin d, (n i).factorial : ℕ) : ℝ) *
          ∏ p ∈ upperPairs d, K' (x p.1, x p.2) ^ M.val p.1 p.2 := by
  have hz : evalPropagatorMatrix (d := d) (0 : FieldPropagator I X) x x = 0 := by ext i j; simp
  rw [fieldWickExpectation_def, hz, wickExpectation_zero_eq _ n hm]
  simp [evalPropagatorMatrix_apply]

/-- Smoothness of `x ↦ fieldWickExpectation K K' n x` on `Fin d → X`. -/
theorem contMDiff_fieldWickExpectation (K K' : FieldPropagator I X) (n : Fin d → ℕ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ I) 𝓘(ℝ, ℝ) ∞
      (fieldWickExpectation K K' n) := by
  by_cases hev : Even (∑ i : Fin d, n i)
  · let φ₀ : ScalarField I X := ⟨fun _ ↦ 0, contMDiff_const⟩
    have heq : fieldWickExpectation K K' n = fun x ↦
        seriesCoeff ((∑ i : Fin d, n i) / 2)
          (fieldWickMonomialStar K K' φ₀ n x) := funext fun x ↦ by
      have h0 : fieldEval φ₀ x = 0 := by rw [fieldEval_def]; ext i; simp [φ₀]
      rw [fieldWickExpectation_def, wickExpectation_def,
        ite_eq_left_iff.mpr (fun h ↦ (h hev).elim), seriesCoeff_fieldWickMonomialStar, h0]
    rw [heq]; exact contMDiff_fieldWickMonomialStarCoeff K K' φ₀ n ((∑ i : Fin d, n i) / 2)
  · rw [show fieldWickExpectation K K' n = fun _ ↦ 0 from funext fun x ↦ by
      rw [fieldWickExpectation_def, wickExpectation_def,
        ite_eq_right_iff.mpr (fun h ↦ (hev h).elim)]]
    exact contMDiff_const

/-- The field-level Wick expectation as a smooth function on `Fin d → X`. -/
noncomputable def fieldWickExpectationSmooth (K K' : FieldPropagator I X) (n : Fin d → ℕ) :
    C^∞⟮ModelWithCorners.pi fun _ : Fin d ↦ I, Fin d → X; ℝ⟯ :=
  ⟨fieldWickExpectation K K' n, contMDiff_fieldWickExpectation K K' n⟩
@[simp] theorem fieldWickExpectationSmooth_apply (K K' : FieldPropagator I X) (n : Fin d → ℕ)
    (x : Fin d → X) :
    fieldWickExpectationSmooth K K' n x = fieldWickExpectation K K' n x := by rfl

/-- Admissibility characterization for field Wick expectations when `K = 0` and
`0 < K'(x_i, x_j)` for all `i < j`. -/
theorem fieldWickExpectation_ne_zero_iff_isAdmissibleSeq (K' : FieldPropagator I X)
    (x : Fin d → X) (hK' : ∀ i j : Fin d, i < j → 0 < K' (x i, x j)) (n : Fin d → ℕ) :
    fieldWickExpectation (0 : FieldPropagator I X) K' n x ≠ 0 ↔ IsAdmissibleSeq n := by
  have hz : evalPropagatorMatrix (d := d) (0 : FieldPropagator I X) x x = 0 := by ext i j; simp
  rw [fieldWickExpectation_def, hz]
  exact wickExpectation_ne_zero_iff_isAdmissibleSeq (evalPropagatorMatrix K' x x)
    (fun i j hij ↦ by simpa only [evalPropagatorMatrix_apply] using hK' i j hij) n

/-- The uncorrected Eq. (5.9) formula of `arXiv:1908.09666v4` (`main.tex`, lines 1936–1949),
omitting `∏ i, (n i)!` and diagonal `K(x_i, x_i)` contractions. -/
noncomputable def sourceFieldDef5_3Formula (K' : FieldPropagator I X) (n : Fin d → ℕ)
    (x : Fin d → X) : ℝ :=
  if Even (∑ i : Fin d, n i) then
    let m := (∑ i : Fin d, n i) / 2
    (m.factorial : ℝ)⁻¹ *
      ∑ M ∈ (adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i = n i,
        (M.multinomialCoeff : ℝ) * ∏ p ∈ upperPairs d, K' (x p.1, x p.2) ^ M.val p.1 p.2
  else 0
theorem sourceFieldDef5_3Formula_def (K' : FieldPropagator I X) (n : Fin d → ℕ)
    (x : Fin d → X) :
    sourceFieldDef5_3Formula K' n x =
      if Even (∑ i : Fin d, n i) then
        let m := (∑ i : Fin d, n i) / 2
        (m.factorial : ℝ)⁻¹ *
          ∑ M ∈ (adjMatricesOfDeg d m).filter fun M ↦ ∀ i, M.rowSum i = n i,
            (M.multinomialCoeff : ℝ) * ∏ p ∈ upperPairs d, K' (x p.1, x p.2) ^ M.val p.1 p.2
      else 0 := by rfl

/-- When `n` is not admissible, `sourceFieldDef5_3Formula K' n x` vanishes identically. -/
theorem sourceFieldDef5_3Formula_eq_zero_of_not_admissible (K' : FieldPropagator I X)
    (n : Fin d → ℕ) (x : Fin d → X) (h : ¬ IsAdmissibleSeq n) :
    sourceFieldDef5_3Formula K' n x = 0 := by
  rw [sourceFieldDef5_3Formula_def]; split_ifs
  · dsimp only
    rw [Finset.eq_empty_iff_forall_notMem.mpr fun M hM ↦
      h (isAdmissibleSeq_iff.mpr ⟨M, (Finset.mem_filter.mp hM).2⟩)]; simp
  · rfl

end FieldWickExpectation

/-! ### Counterexamples to Source Equations (5.8) and (5.9) on `X = ℝ` -/

section Counterexamples

private lemma wickExpectation_congr_upper {d : ℕ} (K K₁ K₁' : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ i j : Fin d, i < j → K₁ i j = K₁' i j) (n : Fin d → ℕ) :
    wickExpectation K K₁ n = wickExpectation K K₁' n := by
  rw [wickExpectation_def, wickExpectation_def]; split_ifs
  · congr 1; rw [wick_theorem_wickPow_coeff_zero_right, wick_theorem_wickPow_coeff_zero_right]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg _ (Finset.sum_congr rfl fun M _ ↦ ?_)
    have hprod : (∏ q ∈ upperPairs d, K₁ q.1 q.2 ^ M.val q.1 q.2) =
        ∏ q ∈ upperPairs d, K₁' q.1 q.2 ^ M.val q.1 q.2 :=
      Finset.prod_congr rfl fun q hq ↦ by rw [h q.1 q.2 (mem_upperPairs.mp hq)]
    rw [hprod]
  · rfl

private lemma upperPairs_two_ffw : upperPairs 2 = {(0, 1)} := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [mem_upperPairs]

private lemma rowSum_two_ffw (M : AdjacencyMatrix 2) (i : Fin 2) : M.rowSum i = M.val 0 1 := by
  rw [M.rowSum_eq_sum_upper, upperPairs_two_ffw, Finset.sum_singleton, Finset.sum_singleton]
  fin_cases i <;> simp

private lemma upperSum_two_ffw (M : AdjacencyMatrix 2) : M.upperSum = M.val 0 1 := by
  have := M.deg_eq_two_mul_upperSum
  have : M.deg = 2 * M.val 0 1 := by
    rw [M.deg_eq_sum_rowSum, Fin.sum_univ_two, rowSum_two_ffw, rowSum_two_ffw]; omega
  omega

private lemma rowSum_ofUpper_two (k : ℕ) (i : Fin 2) :
    (AdjacencyMatrix.ofUpper (m := 2) fun _ ↦ k).rowSum i = k := by
  rw [rowSum_two_ffw, AdjacencyMatrix.ofUpper_val_of_lt _ (by decide : (0 : Fin 2) < 1)]

private lemma adjMatricesOfDeg_two_ffw (k : ℕ) :
    adjMatricesOfDeg 2 k = {AdjacencyMatrix.ofUpper fun _ ↦ k} := by
  let M₀ : AdjacencyMatrix 2 := AdjacencyMatrix.ofUpper fun _ ↦ k
  ext M; simp only [mem_adjMatricesOfDeg, Finset.mem_singleton]
  refine ⟨fun hdeg ↦ ?_, ?_⟩
  · have hval : M.val 0 1 = k := by
      have := M.deg_eq_two_mul_upperSum; have := upperSum_two_ffw M; omega
    have h01 := AdjacencyMatrix.ofUpper_val_of_lt (fun _ : Fin 2 × Fin 2 ↦ k)
      (by decide : (0 : Fin 2) < 1)
    ext a b; fin_cases a <;> fin_cases b <;>
      first | rw [M.diag_zero, M₀.diag_zero] | exact hval.trans h01.symm |
        (rw [M.isSymm, M₀.isSymm]; exact hval.trans h01.symm)
  · rintro rfl; rw [M₀.deg_eq_two_mul_upperSum, upperSum_two_ffw M₀,
      AdjacencyMatrix.ofUpper_val_of_lt _ (by decide : (0 : Fin 2) < 1)]

private lemma multinomialCoeff_two_ffw (M : AdjacencyMatrix 2) : M.multinomialCoeff = 1 := by
  have hspec := M.multinomialCoeff_spec
  rw [upperPairs_two_ffw, Finset.prod_singleton, upperSum_two_ffw M] at hspec
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (by simpa [mul_one] using hspec)

private lemma fieldWickMonomialStar_zero_zero_coeff_succ
    (φ : ScalarField 𝓘(ℝ, ℝ) ℝ) (n' : Fin 2 → ℕ) (x : Fin 2 → ℝ) (k : ℕ) :
    seriesCoeff (k + 1)
      (fieldWickMonomialStar (0 : FieldPropagator 𝓘(ℝ, ℝ) ℝ) 0 φ n' x) = 0 := by
  rw [seriesCoeff_fieldWickMonomialStar, wick_theorem_wickPow_coeff_zero_right]
  simp only [map_sum, map_smul, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun p hp ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun M hM ↦ ?_)
  have hp_eq := Finset.mem_antidiagonal.mp hp
  rcases Nat.eq_zero_or_pos p.1 with hp1 | hp1
  · rw [PowerSeries.coeff_prod, map_sum]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun l hl ↦ ?_)))
    have hsum := (Finset.mem_finsuppAntidiag.mp hl).1; rw [Fin.sum_univ_two] at hsum
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, 0 < l i := by
      rcases (show 0 < l 0 ∨ 0 < l 1 by omega) with h0 | h1 <;> exact ⟨_, ‹_›⟩
    refine (map_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [← FormalStarSeries.coeff_def, wickPow_coeff]; split_ifs
    · simp [Nat.ne_of_gt hi]
    · simp
  · have hdeg := mem_adjMatricesOfDeg.mp (Finset.mem_filter.mp hM).1
    have hm_pos : 0 < M.val 0 1 := by
      have := M.deg_eq_two_mul_upperSum; have := upperSum_two_ffw M; omega
    simp [upperPairs_two_ffw, zero_pow (Nat.ne_of_gt hm_pos)]

/-- Counterexample to Eq. (5.9) (`main.tex`, lines 1936–1949) on `X = ℝ`: for `d = 2`, `K = 0`,
symmetric constant `K' = 1`, `n = ![2, 2]`, and `x = ![0, 0]`, the true expectation is `2`
whereas `sourceFieldDef5_3Formula` yields `1 / 2`. -/
theorem def5_3_source_formula_ne_fieldWickExpectation :
    let K : FieldPropagator 𝓘(ℝ, ℝ) ℝ := 0
    let K' : FieldPropagator 𝓘(ℝ, ℝ) ℝ := ⟨fun _ ↦ 1, contMDiff_const⟩
    let n : Fin 2 → ℕ := ![2, 2]
    let x : Fin 2 → ℝ := ![0, 0]
    (∀ a b : ℝ, K' (a, b) = K' (b, a)) ∧ fieldWickExpectation K K' n x = 2 ∧
      sourceFieldDef5_3Formula K' n x = 1 / 2 ∧
      sourceFieldDef5_3Formula K' n x ≠ fieldWickExpectation K K' n x := by
  intro K K' n x
  have hw : fieldWickExpectation K K' n x = 2 := by
    rw [fieldWickExpectation_def, show evalPropagatorMatrix K x x = 0 by ext i j; simp [K],
      wickExpectation_congr_upper 0 (evalPropagatorMatrix K' x x)
        (Matrix.of fun a b ↦ if a = b then 0 else 1)
        (fun i j hij ↦ by rw [evalPropagatorMatrix_apply]; simp [K', ne_of_lt hij]) n]
    exact def4_2_source_formula_ne_wickExpectation.1
  have hs : sourceFieldDef5_3Formula K' n x = 1 / 2 := by
    have hrow : ∀ i : Fin 2, (AdjacencyMatrix.ofUpper (m := 2) fun _ ↦ 2).rowSum i = n i :=
      fun i ↦ by rw [rowSum_ofUpper_two]; fin_cases i <;> decide
    rw [sourceFieldDef5_3Formula_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨2, by decide⟩).elim)]
    dsimp only; rw [show (∑ i : Fin 2, n i) / 2 = 2 by decide, adjMatricesOfDeg_two_ffw,
      Finset.filter_singleton, ite_eq_left_iff.mpr (fun h ↦ (h hrow).elim), Finset.sum_singleton,
      multinomialCoeff_two_ffw, upperPairs_two_ffw, Finset.prod_singleton,
      AdjacencyMatrix.ofUpper_val_of_lt _ (by decide : (0 : Fin 2) < 1)]
    simp [K']
  exact ⟨fun _ _ ↦ rfl, hw, hs, by linarith⟩

/-- Counterexample to Eq. (5.8) (`main.tex`, lines 1898–1924) on `X = ℝ`: for `d = 2`, `K = 0`,
constant `K₁ = 1`, `K₂ = 0`, `n = ![2, 2]`, `φ = witnessField`, `x = ![0, 0]`, and `m = 2`, the
true `ℏ^2` coefficient is `2`, whereas `sourceFieldCor5_1Rhs` yields `1 / 2`. -/
theorem cor5_1_source_formula_false :
    let K : FieldPropagator 𝓘(ℝ, ℝ) ℝ := 0
    let K₁ : FieldPropagator 𝓘(ℝ, ℝ) ℝ := ⟨fun _ ↦ 1, contMDiff_const⟩
    let K₂ : FieldPropagator 𝓘(ℝ, ℝ) ℝ := 0
    let n : Fin 2 → ℕ := ![2, 2]
    let x : Fin 2 → ℝ := ![0, 0]
    seriesCoeff 2 (fieldWickMonomialStar K K₁ witnessField n x) = 2 ∧
      sourceFieldCor5_1Rhs K K₁ K₂ witnessField n x 2 = 1 / 2 ∧
      seriesCoeff 2 (fieldWickMonomialStar K K₁ witnessField n x) ≠
        sourceFieldCor5_1Rhs K K₁ K₂ witnessField n x 2 := by
  intro K K₁ K₂ n x
  have htrue : seriesCoeff 2 (fieldWickMonomialStar K K₁ witnessField n x) = 2 := by
    rw [fieldWickMonomialStar_top_coeff K K₁ witnessField n x (m := 2) (by decide)]
    exact def5_3_source_formula_ne_fieldWickExpectation.2.1
  have hrhs : sourceFieldCor5_1Rhs K K₁ K₂ witnessField n x 2 = 1 / 2 := by
    rw [sourceFieldCor5_1Rhs_def, Finset.sum_eq_single (2, 0)]
    · have h00 : seriesCoeff 0 (fieldWickMonomialStar K K₂ witnessField (fun _ ↦ 0) x) = 1 := by
        rw [fieldWickMonomialStar_top_coeff K K₂ witnessField (fun _ ↦ 0) x (m := 0) (by simp),
          fieldWickExpectation_zero_eq K₂ (fun _ ↦ 0) x (m := 0) (by simp),
          adjMatricesOfDeg_two_ffw, Finset.filter_singleton,
          ite_eq_left_iff.mpr (fun h ↦ (h fun i ↦ rowSum_ofUpper_two 0 i).elim),
          Finset.sum_singleton, multinomialCoeff_two_ffw, upperPairs_two_ffw, Finset.prod_singleton,
          AdjacencyMatrix.ofUpper_val_of_lt _ (by decide : (0 : Fin 2) < 1)]
        simp
      have hle : ∀ i : Fin 2, (AdjacencyMatrix.ofUpper (m := 2) fun _ ↦ 2).rowSum i ≤ n i :=
        fun i ↦ by rw [rowSum_ofUpper_two]; fin_cases i <;> decide
      rw [adjMatricesOfDeg_two_ffw, Finset.filter_singleton,
        ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), Finset.sum_singleton, multinomialCoeff_two_ffw,
        upperPairs_two_ffw, Finset.prod_singleton,
        AdjacencyMatrix.ofUpper_val_of_lt _ (by decide : (0 : Fin 2) < 1)]
      simp_rw [rowSum_ofUpper_two]
      rw [show (fun i : Fin 2 ↦ n i - 2) = fun _ ↦ 0 from funext fun i ↦ by fin_cases i <;> decide,
        h00]; simp [K₁, K₂, n]
    · rintro ⟨a, b⟩ hab hne; rcases b with _ | b
      · exact (hne (Prod.ext (by have := Finset.mem_antidiagonal.mp hab; omega) rfl)).elim
      · simp [K, K₂, fieldWickMonomialStar_zero_zero_coeff_succ witnessField _ x b]
    · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
  exact ⟨htrue, hrhs, by linarith⟩

/-- Counterexample to the zero-expectation clause of Definition 5.3 (`main.tex`, lines 1931–1949)
when `K(x_i, x_i) ≠ 0`: for `X = ℝ`, `d = 2`, symmetric `K = 1` and symmetric nonzero `K' = 1`,
`n = ![3, 1]` (positive, non-admissible), and `x = ![0, 0]`, `fieldWickExpectation K K' n x = 3 ≠ 0`
while `sourceFieldDef5_3Formula K' n x = 0`. -/
theorem def5_3_nonzero_of_nonadmissible_diag :
    let K : FieldPropagator 𝓘(ℝ, ℝ) ℝ := ⟨fun _ ↦ 1, contMDiff_const⟩
    let K' : FieldPropagator 𝓘(ℝ, ℝ) ℝ := ⟨fun _ ↦ 1, contMDiff_const⟩
    let n : Fin 2 → ℕ := ![3, 1]
    let x : Fin 2 → ℝ := ![0, 0]
    (∀ i, 0 < n i) ∧ (∀ a b : ℝ, K (a, b) = K (b, a)) ∧
      (∀ a b : ℝ, K' (a, b) = K' (b, a)) ∧ (∀ a b : ℝ, K' (a, b) ≠ 0) ∧
      ¬ IsAdmissibleSeq n ∧ sourceFieldDef5_3Formula K' n x = 0 ∧
      fieldWickExpectation K K' n x = 3 ∧ fieldWickExpectation K K' n x ≠ 0 := by
  intro K K' n x
  have hprop := prop4_3_nonzero_of_nonadmissible_diag
  have hKeq : evalPropagatorMatrix K x x = constPropMatrix 1 2 := by
    ext i j; rw [evalPropagatorMatrix_apply, constPropMatrix_apply]; rfl
  have hw : fieldWickExpectation K K' n x = 3 := by
    rw [fieldWickExpectation_def, hKeq, wickExpectation_congr_upper (constPropMatrix 1 2)
      (constPropMatrix 1 2) (Matrix.of fun a b ↦ if a = b then 0 else 1)
      (fun i j hij ↦ by simp [ne_of_lt hij]) n]
    exact hprop.2.2.2.2.2.1
  exact ⟨hprop.1, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ one_ne_zero,
    hprop.2.2.2.2.1, sourceFieldDef5_3Formula_eq_zero_of_not_admissible K' n x hprop.2.2.2.2.1,
    hw, by linarith⟩

end Counterexamples

end Papers.arxiv_1908_09666
