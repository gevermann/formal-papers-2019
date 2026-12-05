module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahed Shahmoradi, Taewoo Lee, "Quantile
   Inverse Optimization: Improving Stability in Inverse Linear Programming", arXiv:1908.02376
   (v2), https://arxiv.org/abs/1908.02376, DOI: https://doi.org/10.1287/opre.2021.2143. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Conic.FinitelyGenerated
public import PaperLib.Optimization.LinearProgramming.FreeVariableDuality
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantile Inverse Optimization: Core Formulations, Stability Measures, and MIP/Biclique Models

Formalizes the foundational mathematical objects, optimization models, stability measures, and
mixed-integer / LP-relaxation / biclique formulations from Zahed Shahmoradi and Taewoo Lee,
*Quantile Inverse Optimization: Improving Stability in Inverse Linear Programming*
(`arXiv:1908.02376v2`, `DOI:10.1287/opre.2021.2143`):

1. **Forward LP, active facets, regularity, and conic hulls**: `facetSet`,
   `IsNonredundantConstraints`, `IsNormalizedRows`, `IsRegularForwardLP`, `conicHullOfSet`.
2. **Previous inverse LP (`IO_prev`) and quantile inverse optimization (`QIO`)**:
   `IsIOPrevFeasible`, `ioPrevObj`, `IsIOPrevOptimal`, `ioPrevCostSet`, `ioPrevOptCostSet`,
   `IsQIOFeasible`, `qioCostSet`, `IsQIOMinTauFeasible`, `IsQIOMinTauOptimal`.
3. **Inverse and forward stability measures**: `invStabOfSet`, `invStab`, `datasetL1Dist`,
   `datasetMaxDist`, `forStabAt`, `forStab`.
4. **Big-M MIP reformulation (`IO_mip`) and `MQIO`**: `IsValidBigM1`, `IsValidBigM2`,
   `IsIOMipFeasible`, `ioMipConicSet`, `ioMipCostSet`, `IsMQIOOptimal`.
5. **Single-point MIP, LP relaxation, bi-adjacency matrices, and `Clique`**:
   `IsReducedMipFeasible`, `IsDbarMatrix`, `IsBicliqueFeasible`, `IsBicliqueOptimal`,
   `IsAllOneSubmatrix`, `IsAlphaLPFeasible`, `IsDtildeMatrix`.

## Main declarations

- `Papers.arxiv_1908_02376.facetSet`, `Papers.arxiv_1908_02376.IsNonredundantConstraints`,
  `Papers.arxiv_1908_02376.IsNormalizedRows`, `Papers.arxiv_1908_02376.IsRegularForwardLP`,
  `Papers.arxiv_1908_02376.conicHullOfSet`.
- `Papers.arxiv_1908_02376.IsIOPrevFeasible`, `Papers.arxiv_1908_02376.IsIOPrevOptimal`,
  `Papers.arxiv_1908_02376.IsQIOFeasible`, `Papers.arxiv_1908_02376.qioCostSet`,
  `Papers.arxiv_1908_02376.IsQIOMinTauOptimal`.
- `Papers.arxiv_1908_02376.invStabOfSet`, `Papers.arxiv_1908_02376.invStab`,
  `Papers.arxiv_1908_02376.datasetL1Dist`, `Papers.arxiv_1908_02376.datasetMaxDist`,
  `Papers.arxiv_1908_02376.forStabAt`, `Papers.arxiv_1908_02376.forStab`.
- `Papers.arxiv_1908_02376.IsValidBigM1`, `Papers.arxiv_1908_02376.IsValidBigM2`,
  `Papers.arxiv_1908_02376.IsIOMipFeasible`, `Papers.arxiv_1908_02376.ioMipConicSet`,
  `Papers.arxiv_1908_02376.ioMipCostSet`, `Papers.arxiv_1908_02376.IsMQIOOptimal`.
- `Papers.arxiv_1908_02376.IsReducedMipFeasible`, `Papers.arxiv_1908_02376.IsDbarMatrix`,
  `Papers.arxiv_1908_02376.IsBicliqueFeasible`, `Papers.arxiv_1908_02376.IsBicliqueOptimal`,
  `Papers.arxiv_1908_02376.IsAllOneSubmatrix`, `Papers.arxiv_1908_02376.IsAlphaLPFeasible`,
  `Papers.arxiv_1908_02376.IsDtildeMatrix`.

## Source correspondence

- `main.tex` (`arXiv:1908.02376v2`):
  - Forward LP `FO(c)` and facets `\cX_i` (Eq. (1), `eq:FO`, L280–285)
  - Previous inverse LP `IO_prev` (Eq. (2), `eq:IO_prev`, L290–301)
  - Stability measures (Eqs. (3)–(4), `eq:inv_stab`, L555–558; `eq:for_stab`, L563–566; L732)
  - Quantile inverse optimization `QIO(K, τ, θ)` (Eq. (5), `eq:IO1`, L600–613)
  - MIP reformulation (Eq. (6), `eq:IO_mip`, L686–697) and `MQIO` (Eq. (7), L775–777)
  - Single-point reduced MIP (Eq. (8), `eq:IO_MIP_Reduced`, L827–835) and `Dbar` (Eq. (9))
  - Minimum threshold formulation (Eq. (10), `eq:IO1_minE`, L1349–1351)
  - Biclique MIP `Clique(Dbar, θ)` (Eq. (14), `eq:Biclique`, L1483–1496)
  - LP relaxation (Eq. (15), `eq:IO_Alpha`, L1506–1523) and `Dtilde` (Eq. (16), L1525–1530)

## Formalization notes

Definitions match `main.tex` directly; model discrepancies, counterexamples, and repairs are
developed in `MipStructure.lean`, `Alg2Exactness.lean`, `Alg2TieBreakCounterexample.lean`, and
`Examples.lean` (summarized in `README.md`).
-/

public section

namespace Papers.arxiv_1908_02376

open scoped Matrix
open LinearProgramming

/-! ### Forward LP facets, standing regularity assumptions, and conic hulls -/

section ForwardAndConic

private def dotCLM {n : Type*} [Fintype n] (v : n → ℝ) : StrongDual ℝ (n → ℝ) :=
  ∑ j : n, v j • ContinuousLinearMap.proj j

private lemma dotCLM_apply {n : Type*} [Fintype n] (v x : n → ℝ) : dotCLM v x = v ⬝ᵥ x := by
  simp [dotCLM, dotProduct]

private lemma continuous_dotProduct {n : Type*} [Fintype n] (v : n → ℝ) :
    Continuous fun x : n → ℝ ↦ v ⬝ᵥ x := by
  have heq : (fun x : n → ℝ ↦ v ⬝ᵥ x) = ⇑(dotCLM v) := funext fun x ↦ (dotCLM_apply v x).symm
  rw [heq]
  exact (dotCLM v).continuous

/-- Active facet `X_i = {x ∈ X | (A *ᵥ x) i = b i}` for row `i` of the forward LP `FO(c)`. -/
def facetSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (i : m) :
    Set (n → ℝ) :=
  {x ∈ freeIneqFeasibleSet A b | (A *ᵥ x) i = b i}

lemma facetSet_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (i : m) :
    facetSet A b i = {x ∈ freeIneqFeasibleSet A b | (A *ᵥ x) i = b i} := by rfl

@[simp]
lemma mem_facetSet_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {i : m}
    {x : n → ℝ} :
    x ∈ facetSet A b i ↔ IsFreeIneqPrimalFeasible A b x ∧ (A *ᵥ x) i = b i := by rfl

/-- Every point on facet `facetSet A b i` belongs to `freeIneqFeasibleSet A b`. -/
theorem facetSet_subset_freeIneqFeasibleSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (i : m) :
    facetSet A b i ⊆ freeIneqFeasibleSet A b := fun _ hx ↦ hx.1

/-- The feasible set `facetSet A b i` of a single active facet is closed. -/
theorem isClosed_facetSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (i : m) :
    IsClosed (facetSet A b i) := by
  have heq : facetSet A b i = freeIneqFeasibleSet A b ∩ {x : n → ℝ | A i ⬝ᵥ x = b i} := by
    ext x
    simp [Matrix.mulVec]
  rw [heq]
  exact (isClosed_freeIneqFeasibleSet A b).inter
    (isClosed_eq (continuous_dotProduct (A i)) continuous_const)

/-- The feasible set `facetSet A b i` is convex. -/
theorem convex_facetSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (i : m) :
    Convex ℝ (facetSet A b i) := by
  intro x hx y hy u v hu hv huv
  refine ⟨convex_freeIneqFeasibleSet A b hx.1 hy.1 hu hv huv, ?_⟩
  have hmul : (A *ᵥ (u • x + v • y)) i = u * (A *ᵥ x) i + v * (A *ᵥ y) i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hmul, hx.2, hy.2, ← add_mul, huv, one_mul]

/-- The constraint system `A *ᵥ x ≥ b` is free of redundant constraints: for every `i`, there
exists `x` satisfying all constraints `j ≠ i` while strictly violating row `i`. -/
def IsNonredundantConstraints {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Prop :=
  ∀ i : m, ∃ x : n → ℝ, (∀ j, j ≠ i → b j ≤ (A *ᵥ x) j) ∧ (A *ᵥ x) i < b i

lemma isNonredundantConstraints_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsNonredundantConstraints A b =
      (∀ i : m, ∃ x : n → ℝ, (∀ j, j ≠ i → b j ≤ (A *ᵥ x) j) ∧ (A *ᵥ x) i < b i) := by rfl

lemma isNonredundantConstraints_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} :
    IsNonredundantConstraints A b ↔
      ∀ i : m, ∃ x : n → ℝ, (∀ j, j ≠ i → b j ≤ (A *ᵥ x) j) ∧ (A *ᵥ x) i < b i := by rfl

/-- Every constraint row `A i` is `ℓ_p`-normalized: `‖WithLp.toLp p (A i)‖ = 1`. -/
def IsNormalizedRows {m n : Type*} [Fintype n] (p : ENNReal) (A : Matrix m n ℝ) : Prop :=
  ∀ i : m, ‖WithLp.toLp p (A i)‖ = 1

lemma isNormalizedRows_def {m n : Type*} [Fintype n] (p : ENNReal) (A : Matrix m n ℝ) :
    IsNormalizedRows p A = (∀ i : m, ‖WithLp.toLp p (A i)‖ = 1) := by rfl

lemma isNormalizedRows_iff {m n : Type*} [Fintype n] {p : ENNReal} {A : Matrix m n ℝ} :
    IsNormalizedRows p A ↔ ∀ i : m, ‖WithLp.toLp p (A i)‖ = 1 := by rfl

/-- Standing regularity assumptions on the forward LP feasible set `X = freeIneqFeasibleSet A b`:
bounded, full-dimensional (`(interior X).Nonempty`), free of redundant constraints, and with
`ℓ_p`-normalized rows. -/
def IsRegularForwardLP {m n : Type*} [Fintype n] (p : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) :
    Prop :=
  Bornology.IsBounded (freeIneqFeasibleSet A b) ∧
    (interior (freeIneqFeasibleSet A b)).Nonempty ∧
    IsNonredundantConstraints A b ∧
    IsNormalizedRows p A

lemma isRegularForwardLP_def {m n : Type*} [Fintype n] (p : ENNReal) (A : Matrix m n ℝ)
    (b : m → ℝ) :
    IsRegularForwardLP p A b =
      (Bornology.IsBounded (freeIneqFeasibleSet A b) ∧
        (interior (freeIneqFeasibleSet A b)).Nonempty ∧
        IsNonredundantConstraints A b ∧
        IsNormalizedRows p A) := by rfl

lemma isRegularForwardLP_iff {m n : Type*} [Fintype n] {p : ENNReal} {A : Matrix m n ℝ}
    {b : m → ℝ} :
    IsRegularForwardLP p A b ↔
      Bornology.IsBounded (freeIneqFeasibleSet A b) ∧
        (interior (freeIneqFeasibleSet A b)).Nonempty ∧
        IsNonredundantConstraints A b ∧
        IsNormalizedRows p A := by rfl

/-- Boundedness extracted from `IsRegularForwardLP`. -/
theorem IsRegularForwardLP.isBounded {m n : Type*} [Fintype n] {p : ENNReal} {A : Matrix m n ℝ}
    {b : m → ℝ} (h : IsRegularForwardLP p A b) :
    Bornology.IsBounded (freeIneqFeasibleSet A b) := h.1

/-- Nonempty interior extracted from `IsRegularForwardLP`. -/
theorem IsRegularForwardLP.nonempty_interior {m n : Type*} [Fintype n] {p : ENNReal}
    {A : Matrix m n ℝ} {b : m → ℝ} (h : IsRegularForwardLP p A b) :
    (interior (freeIneqFeasibleSet A b)).Nonempty := h.2.1

/-- Nonemptiness of the feasible set extracted from `IsRegularForwardLP`. -/
theorem IsRegularForwardLP.nonempty {m n : Type*} [Fintype n] {p : ENNReal} {A : Matrix m n ℝ}
    {b : m → ℝ} (h : IsRegularForwardLP p A b) :
    (freeIneqFeasibleSet A b).Nonempty :=
  h.2.1.mono interior_subset

/-- Non-redundancy of constraints extracted from `IsRegularForwardLP`. -/
theorem IsRegularForwardLP.isNonredundant {m n : Type*} [Fintype n] {p : ENNReal}
    {A : Matrix m n ℝ} {b : m → ℝ} (h : IsRegularForwardLP p A b) :
    IsNonredundantConstraints A b := h.2.2.1

/-- Row `ℓ_p`-normalization extracted from `IsRegularForwardLP`. -/
theorem IsRegularForwardLP.isNormalized {m n : Type*} [Fintype n] {p : ENNReal}
    {A : Matrix m n ℝ} {b : m → ℝ} (h : IsRegularForwardLP p A b) :
    IsNormalizedRows p A := h.2.2.2

/-- Conic hull `cone({a^i : i ∈ I})` of a subset `I` of rows of `A`, expressed via Mathlib's
`PointedCone.hull`. -/
def conicHullOfSet {m n : Type*} (A : Matrix m n ℝ) (I : Set m) : Set (n → ℝ) :=
  (PointedCone.hull ℝ (A '' I) : Set (n → ℝ))

lemma conicHullOfSet_def {m n : Type*} (A : Matrix m n ℝ) (I : Set m) :
    conicHullOfSet A I = (PointedCone.hull ℝ (A '' I) : Set (n → ℝ)) := by rfl

/-- Characterization of `conicHullOfSet A I` as nonnegative transpose matrix-vector products
`Aᵀ *ᵥ lam` supported on `I`. -/
theorem mem_conicHullOfSet_iff {m n : Type*} [Fintype m] {A : Matrix m n ℝ}
    {I : Set m} {c : n → ℝ} :
    c ∈ conicHullOfSet A I ↔
      ∃ lam : m → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i ∉ I, lam i = 0) ∧ Aᵀ *ᵥ lam = c := by
  classical
  have himg : A '' I = Set.range (fun i : I ↦ A i.1) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  rw [conicHullOfSet_def, himg, SetLike.mem_coe, PointedCone.hull,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨lam', hsum⟩
    refine ⟨fun i ↦ if hi : i ∈ I then (lam' ⟨i, hi⟩ : ℝ) else 0,
      fun i ↦ by
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceDIte]; exact (lam' ⟨i, hi⟩).2
        · simp [hi],
      fun i hi ↦ by simp [hi], ?_⟩
    rw [← hsum]
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply]
    let f : m → ℝ := fun i ↦ A i j * (if hi : i ∈ I then (lam' ⟨i, hi⟩ : ℝ) else 0)
    have hsplit :
        ∑ i : m, f i = ∑ i ∈ Finset.univ.filter (· ∈ I), f i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ I <;> simp [f, hi]
    change ∑ i : m, f i = ∑ i : I, lam' i • A i.1 j
    rw [hsplit]
    refine Finset.sum_bij (fun i _ ↦ ⟨i, (Finset.mem_filter.mp ‹_›).2⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ _
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
    · intro i hi
      have hiI : i ∈ I := (Finset.mem_filter.mp hi).2
      change A i j * (if hi : i ∈ I then (lam' ⟨i, hi⟩ : ℝ) else 0) =
        (lam' ⟨i, hiI⟩ : ℝ) * A i j
      simp only [hiI, ↓reduceDIte]
      exact mul_comm _ _
  · rintro ⟨lam, hlam0, hlamOut, rfl⟩
    refine ⟨fun i ↦ ⟨lam i.1, hlam0 i.1⟩, ?_⟩
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    let g : m → ℝ := fun i ↦ A i j * lam i
    have hsplit : ∑ i : m, g i = ∑ i ∈ Finset.univ.filter (· ∈ I), g i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · simp [g, hi]
      · simp [g, hi, hlamOut i hi]
    change ∑ i : I, (lam i.1 : ℝ) * A i.1 j = ∑ i : m, g i
    rw [hsplit]
    refine (Finset.sum_bij (fun i _ ↦ ⟨i, (Finset.mem_filter.mp ‹_›).2⟩) ?_ ?_ ?_ ?_).symm
    · intro i _; exact Finset.mem_univ _
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ _
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
    · intro i hi
      simp [g, mul_comm]

/-- Monotonicity of `conicHullOfSet` under index-set inclusion. -/
theorem conicHullOfSet_mono {m n : Type*} (A : Matrix m n ℝ) {I₁ I₂ : Set m} (h : I₁ ⊆ I₂) :
    conicHullOfSet A I₁ ⊆ conicHullOfSet A I₂ := by
  intro c hc
  exact Submodule.span_mono (Set.image_mono h) hc

/-- Every generator row `A i` with `i ∈ I` belongs to `conicHullOfSet A I`. -/
theorem row_mem_conicHullOfSet {m n : Type*} (A : Matrix m n ℝ) {I : Set m} {i : m} (hi : i ∈ I) :
    A i ∈ conicHullOfSet A I :=
  PointedCone.subset_hull ⟨i, hi, rfl⟩

/-- `LinearProgramming.strictConicHull` over a finite row subset `I` lies inside
`conicHullOfSet A (I : Set m)`. -/
theorem strictConicHull_subset_conicHullOfSet {m n : Type*} (A : Matrix m n ℝ) (I : Finset m) :
    strictConicHull ℝ (fun i : I ↦ A i.1) ⊆ conicHullOfSet A (I : Set m) := by
  intro c hc
  have hsub := strictConicHull_subset_hull (fun i : I ↦ A i.1) hc
  have hrng : Set.range (fun i : I ↦ A i.1) = A '' (I : Set m) := by
    ext v
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  simpa [conicHullOfSet_def, hrng] using hsub

end ForwardAndConic

/-! ### Previous inverse LP (`IO_prev`) and quantile inverse optimization (`QIO`) -/

section Models

/-- Feasibility predicate for the previous inverse LP model `IO_prev` (`eq:IO_prev`). -/
def IsIOPrevFeasible {m n kIdx : Type*} [Fintype m] [Fintype n]
    (p : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (c : n → ℝ) (eps : kIdx → n → ℝ) (y : m → ℝ) : Prop :=
  IsFreeIneqDualFeasible A c y ∧
    (∀ k, IsFreeIneqPrimalFeasible A b (xhat k - eps k)) ∧
    (∀ k, c ⬝ᵥ (xhat k - eps k) = b ⬝ᵥ y) ∧
    ‖WithLp.toLp p c‖ = 1

lemma isIOPrevFeasible_def {m n kIdx : Type*} [Fintype m] [Fintype n]
    (p : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (c : n → ℝ) (eps : kIdx → n → ℝ) (y : m → ℝ) :
    IsIOPrevFeasible p A b xhat c eps y =
      (IsFreeIneqDualFeasible A c y ∧
        (∀ k, IsFreeIneqPrimalFeasible A b (xhat k - eps k)) ∧
        (∀ k, c ⬝ᵥ (xhat k - eps k) = b ⬝ᵥ y) ∧
        ‖WithLp.toLp p c‖ = 1) := by rfl

@[simp]
lemma isIOPrevFeasible_iff {m n kIdx : Type*} [Fintype m] [Fintype n]
    {p : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {c : n → ℝ} {eps : kIdx → n → ℝ} {y : m → ℝ} :
    IsIOPrevFeasible p A b xhat c eps y ↔
      IsFreeIneqDualFeasible A c y ∧
        (∀ k, IsFreeIneqPrimalFeasible A b (xhat k - eps k)) ∧
        (∀ k, c ⬝ᵥ (xhat k - eps k) = b ⬝ᵥ y) ∧
        ‖WithLp.toLp p c‖ = 1 := by rfl

/-- Objective function `∑ k, ‖ε^k‖_ℓ` of the previous inverse LP model `IO_prev`. -/
noncomputable def ioPrevObj {n kIdx : Type*} [Fintype n] [Fintype kIdx] (l : ENNReal)
    (eps : kIdx → n → ℝ) : ℝ :=
  ∑ k : kIdx, ‖WithLp.toLp l (eps k)‖

lemma ioPrevObj_def {n kIdx : Type*} [Fintype n] [Fintype kIdx] (l : ENNReal)
    (eps : kIdx → n → ℝ) :
    ioPrevObj l eps = ∑ k : kIdx, ‖WithLp.toLp l (eps k)‖ := by rfl

/-- Optimality predicate for the previous inverse LP model `IO_prev`. -/
def IsIOPrevOptimal {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (c : n → ℝ) (eps : kIdx → n → ℝ) (y : m → ℝ) : Prop :=
  IsIOPrevFeasible p A b xhat c eps y ∧
    ∀ c' eps' y', IsIOPrevFeasible p A b xhat c' eps' y' →
      ioPrevObj l eps ≤ ioPrevObj l eps'

lemma isIOPrevOptimal_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (c : n → ℝ) (eps : kIdx → n → ℝ) (y : m → ℝ) :
    IsIOPrevOptimal p l A b xhat c eps y =
      (IsIOPrevFeasible p A b xhat c eps y ∧
        ∀ c' eps' y', IsIOPrevFeasible p A b xhat c' eps' y' →
          ioPrevObj l eps ≤ ioPrevObj l eps') := by rfl

lemma isIOPrevOptimal_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {c : n → ℝ} {eps : kIdx → n → ℝ} {y : m → ℝ} :
    IsIOPrevOptimal p l A b xhat c eps y ↔
      IsIOPrevFeasible p A b xhat c eps y ∧
        ∀ c' eps' y', IsIOPrevFeasible p A b xhat c' eps' y' →
          ioPrevObj l eps ≤ ioPrevObj l eps' := by rfl

/-- Set of cost vectors feasible for `IO_prev`. -/
def ioPrevCostSet {m n kIdx : Type*} [Fintype m] [Fintype n]
    (p : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) : Set (n → ℝ) :=
  {c | ∃ eps y, IsIOPrevFeasible p A b xhat c eps y}

lemma ioPrevCostSet_def {m n kIdx : Type*} [Fintype m] [Fintype n]
    (p : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) :
    ioPrevCostSet p A b xhat = {c | ∃ eps y, IsIOPrevFeasible p A b xhat c eps y} := by rfl

@[simp]
lemma mem_ioPrevCostSet_iff {m n kIdx : Type*} [Fintype m] [Fintype n]
    {p : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {c : n → ℝ} :
    c ∈ ioPrevCostSet p A b xhat ↔ ∃ eps y, IsIOPrevFeasible p A b xhat c eps y := by rfl

/-- Set of cost vectors optimal for `IO_prev`. -/
def ioPrevOptCostSet {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) : Set (n → ℝ) :=
  {c | ∃ eps y, IsIOPrevOptimal p l A b xhat c eps y}

lemma ioPrevOptCostSet_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) :
    ioPrevOptCostSet p l A b xhat =
      {c | ∃ eps y, IsIOPrevOptimal p l A b xhat c eps y} := by rfl

@[simp]
lemma mem_ioPrevOptCostSet_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {c : n → ℝ} :
    c ∈ ioPrevOptCostSet p l A b xhat ↔
      ∃ eps y, IsIOPrevOptimal p l A b xhat c eps y := by rfl

/-- Feasibility predicate for `QIO(K, τ, θ)` (`eq:IO1`), parameterized by norms `p` and `l`. -/
def IsQIOFeasible {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ : ℝ) (c : n → ℝ) (eps : kIdx → n → ℝ) (y : m → ℝ) (S : Finset kIdx) : Prop :=
  IsFreeIneqDualFeasible A c y ∧
    (∀ k ∈ S, IsFreeIneqPrimalFeasible A b (xhat k - eps k)) ∧
    (∀ k ∈ S, c ⬝ᵥ (xhat k - eps k) = b ⬝ᵥ y) ∧
    (∀ k ∈ S, ‖WithLp.toLp l (eps k)‖ ≤ τ) ∧
    θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ) ∧
    ‖WithLp.toLp p c‖ = 1

lemma isQIOFeasible_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ : ℝ) (c : n → ℝ) (eps : kIdx → n → ℝ) (y : m → ℝ) (S : Finset kIdx) :
    IsQIOFeasible p l A b xhat τ θ c eps y S =
      (IsFreeIneqDualFeasible A c y ∧
        (∀ k ∈ S, IsFreeIneqPrimalFeasible A b (xhat k - eps k)) ∧
        (∀ k ∈ S, c ⬝ᵥ (xhat k - eps k) = b ⬝ᵥ y) ∧
        (∀ k ∈ S, ‖WithLp.toLp l (eps k)‖ ≤ τ) ∧
        θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ) ∧
        ‖WithLp.toLp p c‖ = 1) := by rfl

@[simp]
lemma isQIOFeasible_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ : ℝ} {c : n → ℝ} {eps : kIdx → n → ℝ} {y : m → ℝ} {S : Finset kIdx} :
    IsQIOFeasible p l A b xhat τ θ c eps y S ↔
      IsFreeIneqDualFeasible A c y ∧
        (∀ k ∈ S, IsFreeIneqPrimalFeasible A b (xhat k - eps k)) ∧
        (∀ k ∈ S, c ⬝ᵥ (xhat k - eps k) = b ⬝ᵥ y) ∧
        (∀ k ∈ S, ‖WithLp.toLp l (eps k)‖ ≤ τ) ∧
        θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ) ∧
        ‖WithLp.toLp p c‖ = 1 := by rfl

/-- Inverse-feasible cost vectors `C(θ)` for `QIO(xhat, τ, θ)`. -/
def qioCostSet {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ : ℝ) : Set (n → ℝ) :=
  {c | ∃ eps y S, IsQIOFeasible p l A b xhat τ θ c eps y S}

lemma qioCostSet_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ : ℝ) :
    qioCostSet p l A b xhat τ θ =
      {c | ∃ eps y S, IsQIOFeasible p l A b xhat τ θ c eps y S} := by rfl

@[simp]
lemma mem_qioCostSet_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ : ℝ} {c : n → ℝ} :
    c ∈ qioCostSet p l A b xhat τ θ ↔
      ∃ eps y S, IsQIOFeasible p l A b xhat τ θ c eps y S := by rfl

/-- `qioCostSet` is antitone in `θ` and monotone in `τ`. -/
theorem qioCostSet_mono {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    {τ₁ τ₂ θ₁ θ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (hθ : θ₂ ≤ θ₁) :
    qioCostSet p l A b xhat τ₁ θ₁ ⊆ qioCostSet p l A b xhat τ₂ θ₂ := by
  rintro c ⟨eps, y, S, hy, hprimal, hdual, heps, hcard, hnorm⟩
  have hθcard : θ₂ * (Fintype.card kIdx : ℝ) ≤ θ₁ * (Fintype.card kIdx : ℝ) :=
    mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)
  exact ⟨eps, y, S, hy, hprimal, hdual, fun k hk ↦ (heps k hk).trans hτ,
    hθcard.trans hcard, hnorm⟩

/-- Existence of a feasible cost vector for `QIO(xhat, τ, θ)`. -/
def IsQIOProblemFeasible {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ : ℝ) : Prop :=
  (qioCostSet p l A b xhat τ θ).Nonempty

lemma isQIOProblemFeasible_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ : ℝ) :
    IsQIOProblemFeasible p l A b xhat τ θ =
      (qioCostSet p l A b xhat τ θ).Nonempty := by rfl

/-- Feasibility predicate for minimum-threshold problem `(10)` (`eq:IO1_minE`). -/
def IsQIOMinTauFeasible {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (θ : ℝ) (τ : ℝ) (c : n → ℝ) (eps : kIdx → n → ℝ) (y : m → ℝ) (S : Finset kIdx) : Prop :=
  IsQIOFeasible p l A b xhat τ θ c eps y S

lemma isQIOMinTauFeasible_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (θ : ℝ) (τ : ℝ) (c : n → ℝ) (eps : kIdx → n → ℝ) (y : m → ℝ) (S : Finset kIdx) :
    IsQIOMinTauFeasible p l A b xhat θ τ c eps y S =
      IsQIOFeasible p l A b xhat τ θ c eps y S := by rfl

@[simp]
lemma isQIOMinTauFeasible_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {θ τ : ℝ} {c : n → ℝ} {eps : kIdx → n → ℝ} {y : m → ℝ} {S : Finset kIdx} :
    IsQIOMinTauFeasible p l A b xhat θ τ c eps y S ↔
      IsQIOFeasible p l A b xhat τ θ c eps y S := by rfl

/-- Optimality predicate for minimum-threshold problem `(10)` (`eq:IO1_minE`). -/
def IsQIOMinTauOptimal {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (θ : ℝ) (τ : ℝ) (c : n → ℝ) (eps : kIdx → n → ℝ) (y : m → ℝ) (S : Finset kIdx) : Prop :=
  IsQIOMinTauFeasible p l A b xhat θ τ c eps y S ∧
    ∀ τ' c' eps' y' S', IsQIOMinTauFeasible p l A b xhat θ τ' c' eps' y' S' → τ ≤ τ'

lemma isQIOMinTauOptimal_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (θ : ℝ) (τ : ℝ) (c : n → ℝ) (eps : kIdx → n → ℝ) (y : m → ℝ) (S : Finset kIdx) :
    IsQIOMinTauOptimal p l A b xhat θ τ c eps y S =
      (IsQIOMinTauFeasible p l A b xhat θ τ c eps y S ∧
        ∀ τ' c' eps' y' S',
          IsQIOMinTauFeasible p l A b xhat θ τ' c' eps' y' S' → τ ≤ τ') := by rfl

lemma isQIOMinTauOptimal_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {θ τ : ℝ} {c : n → ℝ} {eps : kIdx → n → ℝ} {y : m → ℝ} {S : Finset kIdx} :
    IsQIOMinTauOptimal p l A b xhat θ τ c eps y S ↔
      IsQIOMinTauFeasible p l A b xhat θ τ c eps y S ∧
        ∀ τ' c' eps' y' S',
          IsQIOMinTauFeasible p l A b xhat θ τ' c' eps' y' S' → τ ≤ τ' := by rfl

end Models

/-! ### Inverse and forward stability measures -/

section StabilityMeasures

/-- Inverse stability measure (`eq:inv_stab`) of a fixed candidate cost set `C₀` relative to the
inverse-feasible cost-vector map `M : xtilde ↦ C(xtilde)` under dataset distance `d`. -/
noncomputable def invStabOfSet {n kIdx : Type*}
    (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ)
    (C₀ : Set (n → ℝ)) (M : (kIdx → n → ℝ) → Set (n → ℝ))
    (xhat : kIdx → n → ℝ) : ℝ :=
  sInf (d xhat '' {xtilde | Disjoint C₀ (M xtilde)})

lemma invStabOfSet_def {n kIdx : Type*}
    (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ)
    (C₀ : Set (n → ℝ)) (M : (kIdx → n → ℝ) → Set (n → ℝ))
    (xhat : kIdx → n → ℝ) :
    invStabOfSet d C₀ M xhat =
      sInf (d xhat '' {xtilde | Disjoint C₀ (M xtilde)}) := by rfl

/-- Inverse stability measure (`eq:inv_stab`) of the inverse model `M` at dataset `xhat`: the
infimum data-shift distance until `M xhat` and `M xtilde` share no cost vector. -/
noncomputable def invStab {n kIdx : Type*}
    (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ)
    (M : (kIdx → n → ℝ) → Set (n → ℝ)) (xhat : kIdx → n → ℝ) : ℝ :=
  invStabOfSet d (M xhat) M xhat

lemma invStab_def {n kIdx : Type*}
    (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ)
    (M : (kIdx → n → ℝ) → Set (n → ℝ)) (xhat : kIdx → n → ℝ) :
    invStab d M xhat = invStabOfSet d (M xhat) M xhat := by rfl

/-- Pointwise `ℓ_l` dataset shift distance `∑ k, ‖xhat^k - xtilde^k‖_ℓ` (Section 3.1.2). -/
noncomputable def datasetL1Dist {n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (l : ENNReal) (xhat xtilde : kIdx → n → ℝ) : ℝ :=
  ∑ k : kIdx, ‖WithLp.toLp l (xhat k - xtilde k)‖

lemma datasetL1Dist_def {n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (l : ENNReal) (xhat xtilde : kIdx → n → ℝ) :
    datasetL1Dist l xhat xtilde = ∑ k : kIdx, ‖WithLp.toLp l (xhat k - xtilde k)‖ := by rfl

@[simp]
lemma datasetL1Dist_self {n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (l : ENNReal) [Fact (1 ≤ l)] (xhat : kIdx → n → ℝ) :
    datasetL1Dist l xhat xhat = 0 := by
  simp [datasetL1Dist_def]

theorem datasetL1Dist_nonneg {n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (l : ENNReal) [Fact (1 ≤ l)] (xhat xtilde : kIdx → n → ℝ) :
    0 ≤ datasetL1Dist l xhat xtilde :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Supremum pointwise `ℓ_l` distance `⨆ k, ‖xhat^k - xtilde^k‖_ℓ` (`0` if `kIdx` is empty). -/
noncomputable def datasetMaxDist {n kIdx : Type*} [Fintype n]
    (l : ENNReal) (xhat xtilde : kIdx → n → ℝ) : ℝ :=
  ⨆ k : kIdx, ‖WithLp.toLp l (xhat k - xtilde k)‖

lemma datasetMaxDist_def {n kIdx : Type*} [Fintype n]
    (l : ENNReal) (xhat xtilde : kIdx → n → ℝ) :
    datasetMaxDist l xhat xtilde = ⨆ k : kIdx, ‖WithLp.toLp l (xhat k - xtilde k)‖ := by rfl

theorem datasetMaxDist_nonneg {n kIdx : Type*} [Fintype n] [Finite kIdx]
    (l : ENNReal) [Fact (1 ≤ l)] (xhat xtilde : kIdx → n → ℝ) :
    0 ≤ datasetMaxDist l xhat xtilde := by
  rw [datasetMaxDist_def]
  rcases isEmpty_or_nonempty kIdx with h | ⟨⟨k⟩⟩
  · simp
  · exact (norm_nonneg (WithLp.toLp l (xhat k - xtilde k))).trans
      (le_ciSup (f := fun k ↦ ‖WithLp.toLp l (xhat k - xtilde k)‖)
        (Set.Finite.bddAbove (Set.finite_range _)) k)

/-- Observation-wise forward stability `sup_{x ∈ X^*(c)} ‖xhat^k - x‖_ℓ` (`eq:for_stab`). -/
noncomputable def forStabAt {m n kIdx : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (c : n → ℝ) (k : kIdx) : ℝ :=
  sSup ((fun x : n → ℝ ↦ ‖WithLp.toLp l (xhat k - x)‖) '' freeIneqOptSet A b c)

lemma forStabAt_def {m n kIdx : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (c : n → ℝ) (k : kIdx) :
    forStabAt l A b xhat c k =
      sSup ((fun x : n → ℝ ↦ ‖WithLp.toLp l (xhat k - x)‖) '' freeIneqOptSet A b c) := by rfl

/-- Worst-case forward stability `sup_{k, x ∈ X^*(c)} ‖xhat^k - x‖_ℓ` (`eq:for_stab`). -/
noncomputable def forStab {m n kIdx : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (c : n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k : kIdx, ∃ x ∈ freeIneqOptSet A b c, r = ‖WithLp.toLp l (xhat k - x)‖}

lemma forStab_def {m n kIdx : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (c : n → ℝ) :
    forStab l A b xhat c =
      sSup {r : ℝ | ∃ k : kIdx, ∃ x ∈ freeIneqOptSet A b c,
        r = ‖WithLp.toLp l (xhat k - x)‖} := by rfl

/-- When `X` is bounded and `1 ≤ l`, the image of `freeIneqOptSet A b c` under
`x ↦ ‖WithLp.toLp l (xhat k - x)‖` is bounded above. -/
theorem forStabAt_bddAbove {m n kIdx : Type*} [Fintype n]
    (l : ENNReal) [Fact (1 ≤ l)] (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (c : n → ℝ) (k : kIdx) (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    BddAbove ((fun x : n → ℝ ↦ ‖WithLp.toLp l (xhat k - x)‖) '' freeIneqOptSet A b c) := by
  have hbdOpt : Bornology.IsBounded (freeIneqOptSet A b c) :=
    hbd.subset (freeIneqOptSet_subset_freeIneqFeasibleSet A b c)
  have hsub : Bornology.IsBounded ((fun x : n → ℝ ↦ xhat k - x) '' freeIneqOptSet A b c) := by
    have hiso : Isometry (fun x : n → ℝ ↦ xhat k - x) := fun x y ↦ by simp
    exact hiso.lipschitzWith.isBounded_image hbdOpt
  have hmap : Bornology.IsBounded
      ((fun x : n → ℝ ↦ WithLp.toLp l (xhat k - x)) '' freeIneqOptSet A b c) := by
    have hcomp :
        (fun x : n → ℝ ↦ WithLp.toLp l (xhat k - x)) '' freeIneqOptSet A b c =
          WithLp.toLp l '' ((fun x : n → ℝ ↦ xhat k - x) '' freeIneqOptSet A b c) := by
      ext y; simp
    rw [hcomp]
    exact (PiLp.lipschitzWith_toLp l (fun _ : n ↦ ℝ)).isBounded_image hsub
  obtain ⟨R, hR⟩ := hmap.subset_closedBall (0 : PiLp l (fun _ : n ↦ ℝ))
  refine ⟨R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR := hR ⟨x, hx, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hxR

/-- On a nonempty bounded feasible set with `1 ≤ l`, `forStabAt` bounds `‖xhat^k - x‖_ℓ`
for all optimal `x`. -/
theorem norm_sub_le_forStabAt {m n kIdx : Type*} [Fintype n]
    {l : ENNReal} [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {c x : n → ℝ} {k : kIdx} (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hx : x ∈ freeIneqOptSet A b c) :
    ‖WithLp.toLp l (xhat k - x)‖ ≤ forStabAt l A b xhat c k :=
  le_csSup (forStabAt_bddAbove l A b xhat c k hbd) ⟨x, hx, rfl⟩

/-- On a nonempty bounded feasible set with `1 ≤ l`, `forStabAt` is attained at some
`x ∈ freeIneqOptSet A b c`. -/
theorem exists_mem_freeIneqOptSet_eq_forStabAt {m n kIdx : Type*} [Finite m] [Fintype n]
    {l : ENNReal} [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {c : n → ℝ} {k : kIdx} (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hopt : (freeIneqOptSet A b c).Nonempty) :
    ∃ x ∈ freeIneqOptSet A b c, ‖WithLp.toLp l (xhat k - x)‖ = forStabAt l A b xhat c k := by
  have hcomp : IsCompact (freeIneqOptSet A b c) :=
    (isCompactPolyhedron_freeIneqOptSet hopt hbd).isCompact
  have hcont : Continuous fun x : n → ℝ ↦ ‖WithLp.toLp l (xhat k - x)‖ :=
    ((PiLp.lipschitzWith_toLp l (fun _ : n ↦ ℝ)).continuous.comp
      (continuous_const.sub continuous_id)).norm
  obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn hopt hcont.continuousOn
  refine ⟨x, hx, le_antisymm (norm_sub_le_forStabAt hbd hx) ?_⟩
  exact csSup_le (hopt.image _) fun _ ⟨x', hx', hEq⟩ ↦ hEq ▸ hmax hx'

/-- Characterization `forStabAt ... ≤ r` under nonemptiness, boundedness, and `1 ≤ l`. -/
theorem forStabAt_le_iff {m n kIdx : Type*} [Fintype n]
    {l : ENNReal} [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {c : n → ℝ} {k : kIdx} {r : ℝ} (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hopt : (freeIneqOptSet A b c).Nonempty) :
    forStabAt l A b xhat c k ≤ r ↔
      ∀ x ∈ freeIneqOptSet A b c, ‖WithLp.toLp l (xhat k - x)‖ ≤ r := by
  refine ⟨fun h x hx ↦ (norm_sub_le_forStabAt hbd hx).trans h, fun h ↦ ?_⟩
  exact csSup_le (hopt.image _) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h x hx

end StabilityMeasures

/-! ### Big-M MIP reformulation (`IO_mip`) and `MQIO` -/

section MipFormulations

/-- Validity of Big-M constant `M₁` for constraint `(6b)`: `0 ≤ M₁` and `(A *ᵥ x) i - b i ≤ M₁`
for all `x ∈ freeIneqFeasibleSet A b` and `i : m`. -/
def IsValidBigM1 {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (M1 : ℝ) : Prop :=
  0 ≤ M1 ∧ ∀ x ∈ freeIneqFeasibleSet A b, ∀ i : m, (A *ᵥ x) i - b i ≤ M1

lemma isValidBigM1_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (M1 : ℝ) :
    IsValidBigM1 A b M1 =
      (0 ≤ M1 ∧ ∀ x ∈ freeIneqFeasibleSet A b, ∀ i : m, (A *ᵥ x) i - b i ≤ M1) := by rfl

lemma isValidBigM1_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {M1 : ℝ} :
    IsValidBigM1 A b M1 ↔
      0 ≤ M1 ∧ ∀ x ∈ freeIneqFeasibleSet A b, ∀ i : m, (A *ᵥ x) i - b i ≤ M1 := by rfl

/-- Validity of Big-M constant `M₂` for constraint `(6c)`: `0 ≤ M₂` and
`‖WithLp.toLp l (xhat k - x)‖ ≤ τ + M₂` for all `x ∈ freeIneqFeasibleSet A b` and `k : kIdx`. -/
def IsValidBigM2 {m n kIdx : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ M2 : ℝ) : Prop :=
  0 ≤ M2 ∧ ∀ x ∈ freeIneqFeasibleSet A b, ∀ k : kIdx, ‖WithLp.toLp l (xhat k - x)‖ ≤ τ + M2

lemma isValidBigM2_def {m n kIdx : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ M2 : ℝ) :
    IsValidBigM2 l A b xhat τ M2 =
      (0 ≤ M2 ∧
        ∀ x ∈ freeIneqFeasibleSet A b, ∀ k : kIdx,
          ‖WithLp.toLp l (xhat k - x)‖ ≤ τ + M2) := by rfl

lemma isValidBigM2_iff {m n kIdx : Type*} [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ M2 : ℝ} :
    IsValidBigM2 l A b xhat τ M2 ↔
      0 ≤ M2 ∧
        ∀ x ∈ freeIneqFeasibleSet A b, ∀ k : kIdx, ‖WithLp.toLp l (xhat k - x)‖ ≤ τ + M2 := by
  rfl

/-- Feasibility predicate for MIP reformulation `(6)` (`eq:IO_mip`). -/
def IsIOMipFeasible {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) (v : m → ℝ) (u : kIdx → ℝ) (eps : kIdx → n → ℝ) : Prop :=
  (∀ i, Optimization.IsBinary (v i)) ∧
    (∀ k, Optimization.IsBinary (u k)) ∧
    (∀ i k, b i ≤ (A *ᵥ (xhat k - eps k)) i ∧
      (A *ᵥ (xhat k - eps k)) i ≤ b i + M1 * (1 - v i)) ∧
    (∀ k, ‖WithLp.toLp l (eps k)‖ ≤ τ + M2 * (1 - u k)) ∧
    θ * (Fintype.card kIdx : ℝ) ≤ ∑ k : kIdx, u k

lemma isIOMipFeasible_def {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) (v : m → ℝ) (u : kIdx → ℝ) (eps : kIdx → n → ℝ) :
    IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps =
      ((∀ i, Optimization.IsBinary (v i)) ∧
        (∀ k, Optimization.IsBinary (u k)) ∧
        (∀ i k, b i ≤ (A *ᵥ (xhat k - eps k)) i ∧
          (A *ᵥ (xhat k - eps k)) i ≤ b i + M1 * (1 - v i)) ∧
        (∀ k, ‖WithLp.toLp l (eps k)‖ ≤ τ + M2 * (1 - u k)) ∧
        θ * (Fintype.card kIdx : ℝ) ≤ ∑ k : kIdx, u k) := by rfl

@[simp]
lemma isIOMipFeasible_iff {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {v : m → ℝ} {u : kIdx → ℝ} {eps : kIdx → n → ℝ} :
    IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ↔
      (∀ i, Optimization.IsBinary (v i)) ∧
        (∀ k, Optimization.IsBinary (u k)) ∧
        (∀ i k, b i ≤ (A *ᵥ (xhat k - eps k)) i ∧
          (A *ᵥ (xhat k - eps k)) i ≤ b i + M1 * (1 - v i)) ∧
        (∀ k, ‖WithLp.toLp l (eps k)‖ ≤ τ + M2 * (1 - u k)) ∧
        θ * (Fintype.card kIdx : ℝ) ≤ ∑ k : kIdx, u k := by rfl

/-- Unnormalized conic union `C_{MIP} = ⋃_{v ∈ V̂} cone({a^i : v_i = 1})` associated with nonzero
`v`-projections of feasible solutions to `(6)` (Section 3.1.1, L720). -/
def ioMipConicSet {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) : Set (n → ℝ) :=
  {c | ∃ v u eps, IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧
    (∃ i, v i = 1) ∧ c ∈ conicHullOfSet A {i | v i = 1}}

lemma ioMipConicSet_def {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) :
    ioMipConicSet l A b xhat τ θ M1 M2 =
      {c | ∃ v u eps, IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧
        (∃ i, v i = 1) ∧ c ∈ conicHullOfSet A {i | v i = 1}} := by rfl

@[simp]
lemma mem_ioMipConicSet_iff {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {c : n → ℝ} :
    c ∈ ioMipConicSet l A b xhat τ θ M1 M2 ↔
      ∃ v u eps, IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧
        (∃ i, v i = 1) ∧ c ∈ conicHullOfSet A {i | v i = 1} := by rfl

/-- `ℓ_p`-normalized conic union `{c ∈ ioMipConicSet ... | ‖WithLp.toLp p c‖ = 1}` (Theorem 1 and
repaired Corollary 1). -/
def ioMipCostSet {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) : Set (n → ℝ) :=
  {c ∈ ioMipConicSet l A b xhat τ θ M1 M2 | ‖WithLp.toLp p c‖ = 1}

lemma ioMipCostSet_def {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) :
    ioMipCostSet p l A b xhat τ θ M1 M2 =
      {c ∈ ioMipConicSet l A b xhat τ θ M1 M2 | ‖WithLp.toLp p c‖ = 1} := by rfl

@[simp]
lemma mem_ioMipCostSet_iff {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {c : n → ℝ} :
    c ∈ ioMipCostSet p l A b xhat τ θ M1 M2 ↔
      c ∈ ioMipConicSet l A b xhat τ θ M1 M2 ∧ ‖WithLp.toLp p c‖ = 1 := by rfl

/-- Optimality predicate for `MQIO(K, τ, θ)` (`eq:IO_mip_maxV`), maximizing `∑ i, v i`. -/
def IsMQIOOptimal {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) (v : m → ℝ) (u : kIdx → ℝ) (eps : kIdx → n → ℝ) : Prop :=
  IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧
    ∀ v' u' eps', IsIOMipFeasible l A b xhat τ θ M1 M2 v' u' eps' →
      ∑ i : m, v' i ≤ ∑ i : m, v i

lemma isMQIOOptimal_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ M1 M2 : ℝ) (v : m → ℝ) (u : kIdx → ℝ) (eps : kIdx → n → ℝ) :
    IsMQIOOptimal l A b xhat τ θ M1 M2 v u eps =
      (IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧
        ∀ v' u' eps', IsIOMipFeasible l A b xhat τ θ M1 M2 v' u' eps' →
          ∑ i : m, v' i ≤ ∑ i : m, v i) := by rfl

lemma isMQIOOptimal_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {v : m → ℝ} {u : kIdx → ℝ} {eps : kIdx → n → ℝ} :
    IsMQIOOptimal l A b xhat τ θ M1 M2 v u eps ↔
      IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧
        ∀ v' u' eps', IsIOMipFeasible l A b xhat τ θ M1 M2 v' u' eps' →
          ∑ i : m, v' i ≤ ∑ i : m, v i := by rfl

end MipFormulations

/-! ### Reduced single-point MIP, LP relaxation, bi-adjacency matrices, and `Clique` -/

section BicliqueFormulations

/-- Feasibility predicate for reduced single-point MIP `(8)` (`eq:IO_MIP_Reduced`) at `xk`. -/
def IsReducedMipFeasible {m n : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xk : n → ℝ)
    (τ M : ℝ) (v : m → ℝ) (eps : n → ℝ) : Prop :=
  (∀ i, Optimization.IsBinary (v i)) ∧
    (∀ i, b i ≤ (A *ᵥ (xk - eps)) i ∧ (A *ᵥ (xk - eps)) i ≤ b i + M * (1 - v i)) ∧
    ‖WithLp.toLp l eps‖ ≤ τ

lemma isReducedMipFeasible_def {m n : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xk : n → ℝ)
    (τ M : ℝ) (v : m → ℝ) (eps : n → ℝ) :
    IsReducedMipFeasible l A b xk τ M v eps =
      ((∀ i, Optimization.IsBinary (v i)) ∧
        (∀ i, b i ≤ (A *ᵥ (xk - eps)) i ∧ (A *ᵥ (xk - eps)) i ≤ b i + M * (1 - v i)) ∧
        ‖WithLp.toLp l eps‖ ≤ τ) := by rfl

@[simp]
lemma isReducedMipFeasible_iff {m n : Type*} [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xk : n → ℝ}
    {τ M : ℝ} {v : m → ℝ} {eps : n → ℝ} :
    IsReducedMipFeasible l A b xk τ M v eps ↔
      (∀ i, Optimization.IsBinary (v i)) ∧
        (∀ i, b i ≤ (A *ᵥ (xk - eps)) i ∧ (A *ᵥ (xk - eps)) i ≤ b i + M * (1 - v i)) ∧
        ‖WithLp.toLp l eps‖ ≤ τ := by rfl

/-- Bi-adjacency matrix `Dbar` (`eq:D_bar`): each row `k` is a `v`-vector of some feasible solution
to reduced MIP `(8)` at observation `xhat k`. -/
def IsDbarMatrix {m n kIdx : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ M : ℝ) (Dbar : Matrix kIdx m ℝ) : Prop :=
  ∀ k : kIdx, ∃ eps : n → ℝ, IsReducedMipFeasible l A b (xhat k) τ M (Dbar k) eps

lemma isDbarMatrix_def {m n kIdx : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ M : ℝ) (Dbar : Matrix kIdx m ℝ) :
    IsDbarMatrix l A b xhat τ M Dbar =
      (∀ k : kIdx, ∃ eps : n → ℝ,
        IsReducedMipFeasible l A b (xhat k) τ M (Dbar k) eps) := by rfl

@[simp]
lemma isDbarMatrix_iff {m n kIdx : Type*} [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ M : ℝ} {Dbar : Matrix kIdx m ℝ} :
    IsDbarMatrix l A b xhat τ M Dbar ↔
      ∀ k : kIdx, ∃ eps : n → ℝ, IsReducedMipFeasible l A b (xhat k) τ M (Dbar k) eps := by rfl

/-- Submatrix predicate: `D k i = 1` for all `k ∈ S` and `i ∈ I`. -/
def IsAllOneSubmatrix {kIdx m : Type*} (D : Matrix kIdx m ℝ) (S : Finset kIdx) (I : Finset m) :
    Prop :=
  ∀ k ∈ S, ∀ i ∈ I, D k i = 1

lemma isAllOneSubmatrix_def {kIdx m : Type*} (D : Matrix kIdx m ℝ) (S : Finset kIdx)
    (I : Finset m) :
    IsAllOneSubmatrix D S I = (∀ k ∈ S, ∀ i ∈ I, D k i = 1) := by rfl

@[simp]
lemma isAllOneSubmatrix_iff {kIdx m : Type*} {D : Matrix kIdx m ℝ} {S : Finset kIdx}
    {I : Finset m} :
    IsAllOneSubmatrix D S I ↔ ∀ k ∈ S, ∀ i ∈ I, D k i = 1 := by rfl

/-- Feasibility predicate for `Clique(D, θ)` (`eq:Biclique`). -/
def IsBicliqueFeasible {kIdx m : Type*} [Fintype kIdx]
    (D : Matrix kIdx m ℝ) (θ : ℝ) (v : m → ℝ) (u : kIdx → ℝ) : Prop :=
  (∀ i, Optimization.IsBinary (v i)) ∧
    (∀ k, Optimization.IsBinary (u k)) ∧
    (∀ k i, D k i = 0 → u k + v i ≤ 1) ∧
    θ * (Fintype.card kIdx : ℝ) ≤ ∑ k : kIdx, u k

lemma isBicliqueFeasible_def {kIdx m : Type*} [Fintype kIdx]
    (D : Matrix kIdx m ℝ) (θ : ℝ) (v : m → ℝ) (u : kIdx → ℝ) :
    IsBicliqueFeasible D θ v u =
      ((∀ i, Optimization.IsBinary (v i)) ∧
        (∀ k, Optimization.IsBinary (u k)) ∧
        (∀ k i, D k i = 0 → u k + v i ≤ 1) ∧
        θ * (Fintype.card kIdx : ℝ) ≤ ∑ k : kIdx, u k) := by rfl

@[simp]
lemma isBicliqueFeasible_iff {kIdx m : Type*} [Fintype kIdx]
    {D : Matrix kIdx m ℝ} {θ : ℝ} {v : m → ℝ} {u : kIdx → ℝ} :
    IsBicliqueFeasible D θ v u ↔
      (∀ i, Optimization.IsBinary (v i)) ∧
        (∀ k, Optimization.IsBinary (u k)) ∧
        (∀ k i, D k i = 0 → u k + v i ≤ 1) ∧
        θ * (Fintype.card kIdx : ℝ) ≤ ∑ k : kIdx, u k := by rfl

/-- Optimality predicate for `Clique(D, θ)` (`eq:Biclique`), maximizing `∑ i, v i`. -/
def IsBicliqueOptimal {kIdx m : Type*} [Fintype kIdx] [Fintype m]
    (D : Matrix kIdx m ℝ) (θ : ℝ) (v : m → ℝ) (u : kIdx → ℝ) : Prop :=
  IsBicliqueFeasible D θ v u ∧
    ∀ v' u', IsBicliqueFeasible D θ v' u' → ∑ i : m, v' i ≤ ∑ i : m, v i

lemma isBicliqueOptimal_def {kIdx m : Type*} [Fintype kIdx] [Fintype m]
    (D : Matrix kIdx m ℝ) (θ : ℝ) (v : m → ℝ) (u : kIdx → ℝ) :
    IsBicliqueOptimal D θ v u =
      (IsBicliqueFeasible D θ v u ∧
        ∀ v' u', IsBicliqueFeasible D θ v' u' → ∑ i : m, v' i ≤ ∑ i : m, v i) := by rfl

lemma isBicliqueOptimal_iff {kIdx m : Type*} [Fintype kIdx] [Fintype m]
    {D : Matrix kIdx m ℝ} {θ : ℝ} {v : m → ℝ} {u : kIdx → ℝ} :
    IsBicliqueOptimal D θ v u ↔
      IsBicliqueFeasible D θ v u ∧
        ∀ v' u', IsBicliqueFeasible D θ v' u' → ∑ i : m, v' i ≤ ∑ i : m, v i := by rfl

/-- Feasibility predicate for LP relaxation `(15)` (`eq:IO_Alpha`) at observation `xk`. -/
def IsAlphaLPFeasible {m n : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xk : n → ℝ)
    (τ M : ℝ) (alpha : m → ℝ) (eps : n → ℝ) : Prop :=
  (∀ i, 0 ≤ alpha i) ∧
    (∀ i, b i ≤ (A *ᵥ (xk - eps)) i ∧ (A *ᵥ (xk - eps)) i ≤ b i + M * alpha i) ∧
    ‖WithLp.toLp l eps‖ ≤ τ

lemma isAlphaLPFeasible_def {m n : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xk : n → ℝ)
    (τ M : ℝ) (alpha : m → ℝ) (eps : n → ℝ) :
    IsAlphaLPFeasible l A b xk τ M alpha eps =
      ((∀ i, 0 ≤ alpha i) ∧
        (∀ i, b i ≤ (A *ᵥ (xk - eps)) i ∧ (A *ᵥ (xk - eps)) i ≤ b i + M * alpha i) ∧
        ‖WithLp.toLp l eps‖ ≤ τ) := by rfl

@[simp]
lemma isAlphaLPFeasible_iff {m n : Type*} [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xk : n → ℝ}
    {τ M : ℝ} {alpha : m → ℝ} {eps : n → ℝ} :
    IsAlphaLPFeasible l A b xk τ M alpha eps ↔
      (∀ i, 0 ≤ alpha i) ∧
        (∀ i, b i ≤ (A *ᵥ (xk - eps)) i ∧ (A *ᵥ (xk - eps)) i ≤ b i + M * alpha i) ∧
        ‖WithLp.toLp l eps‖ ≤ τ := by rfl

/-- Bi-adjacency matrix `Dtilde` (`D_tilde`, L1525–1530) generated from LP relaxation `(15)`:
entry `(k, i)` is `1` iff `alpha^k_i = 0` for a feasible `(alpha^k, eps^k)`. -/
def IsDtildeMatrix {m n kIdx : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ M : ℝ) (Dtilde : Matrix kIdx m ℝ) : Prop :=
  ∀ k : kIdx, ∃ alpha eps, IsAlphaLPFeasible l A b (xhat k) τ M alpha eps ∧
    ∀ i, Dtilde k i = if alpha i = 0 then 1 else 0

lemma isDtildeMatrix_def {m n kIdx : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ M : ℝ) (Dtilde : Matrix kIdx m ℝ) :
    IsDtildeMatrix l A b xhat τ M Dtilde =
      (∀ k : kIdx, ∃ alpha eps, IsAlphaLPFeasible l A b (xhat k) τ M alpha eps ∧
        ∀ i, Dtilde k i = if alpha i = 0 then 1 else 0) := by rfl

@[simp]
lemma isDtildeMatrix_iff {m n kIdx : Type*} [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ M : ℝ} {Dtilde : Matrix kIdx m ℝ} :
    IsDtildeMatrix l A b xhat τ M Dtilde ↔
      ∀ k : kIdx, ∃ alpha eps, IsAlphaLPFeasible l A b (xhat k) τ M alpha eps ∧
        ∀ i, Dtilde k i = if alpha i = 0 then 1 else 0 := by rfl

end BicliqueFormulations

/-! ### Non-vacuity and regularity witnesses on `Fin 2 → ℝ` -/

section NonVacuity

private def boxAFin2 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => -1
    | 1, 1 => 0
    | 2, 0 => 0
    | 2, 1 => 1
    | 3, 0 => 1
    | 3, 1 => 0

private def boxbFin2 : Fin 4 → ℝ := ![-2.5, -2.5, 0, 0]

private lemma boxAFin2_feasible_iff {x : Fin 2 → ℝ} :
    IsFreeIneqPrimalFeasible boxAFin2 boxbFin2 x ↔
      0 ≤ x 0 ∧ x 0 ≤ 2.5 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2.5 := by
  simp only [isFreeIneqPrimalFeasible_iff, Fin.forall_fin_succ, Fin.isValue]
  norm_num [boxAFin2, boxbFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Positive and negative non-vacuity witness: the paper's `2.5`-box forward LP in `Fin 2 → ℝ`
satisfies `IsRegularForwardLP ⊤` (bounded, nonempty interior, non-redundant constraints, normalized
rows) and jointly admits feasible `QIO` and `IO_mip` solutions as well as infeasible candidates. -/
theorem exists_regularForwardLP_and_qio_witness_fin2 :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ) (xhat : Fin 1 → Fin 2 → ℝ)
      (c : Fin 2 → ℝ) (eps : Fin 1 → Fin 2 → ℝ) (y : Fin 4 → ℝ) (S : Finset (Fin 1))
      (v : Fin 4 → ℝ) (u : Fin 1 → ℝ),
      IsRegularForwardLP ⊤ A b ∧
      IsQIOFeasible ⊤ ⊤ A b xhat 0.5 1 c eps y S ∧
      IsIOMipFeasible ⊤ A b xhat 0.5 1 3 3 v u eps ∧
      ¬ IsQIOFeasible ⊤ ⊤ A b xhat 0.5 1 (fun _ ↦ 0) eps y S := by
  have hbd : Bornology.IsBounded (freeIneqFeasibleSet boxAFin2 boxbFin2) := by
    rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ))]
    refine ⟨2.5, fun x hx ↦ ?_⟩
    obtain ⟨hx0, hx0u, hx1, hx1u⟩ := boxAFin2_feasible_iff.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    fin_cases j <;> dsimp <;> rw [abs_of_nonneg (by assumption)] <;> assumption
  have hint : (interior (freeIneqFeasibleSet boxAFin2 boxbFin2)).Nonempty := by
    refine ⟨fun _ ↦ 1, mem_interior.mpr ⟨Metric.ball (fun _ ↦ 1) 0.5, fun x hx ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    have h0 := abs_lt.mp (by simpa [Real.dist_eq] using hx 0)
    have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hx 1)
    exact boxAFin2_feasible_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hnr : IsNonredundantConstraints boxAFin2 boxbFin2 := by
    intro i
    fin_cases i
    · refine ⟨![1, 3], fun j hj ↦ ?_, ?_⟩
      · fin_cases j <;> simp at hj ⊢ <;> norm_num [boxAFin2, boxbFin2, Matrix.mulVec, dotProduct]
      · norm_num [boxAFin2, boxbFin2, Matrix.mulVec, dotProduct]
    · refine ⟨![3, 1], fun j hj ↦ ?_, ?_⟩
      · fin_cases j <;> simp at hj ⊢ <;> norm_num [boxAFin2, boxbFin2, Matrix.mulVec, dotProduct]
      · norm_num [boxAFin2, boxbFin2, Matrix.mulVec, dotProduct]
    · refine ⟨![1, -1], fun j hj ↦ ?_, ?_⟩
      · fin_cases j <;> simp at hj ⊢ <;> norm_num [boxAFin2, boxbFin2, Matrix.mulVec, dotProduct]
      · norm_num [boxAFin2, boxbFin2, Matrix.mulVec, dotProduct]
    · refine ⟨![-1, 1], fun j hj ↦ ?_, ?_⟩
      · fin_cases j <;> simp at hj ⊢ <;> norm_num [boxAFin2, boxbFin2, Matrix.mulVec, dotProduct]
      · norm_num [boxAFin2, boxbFin2, Matrix.mulVec, dotProduct]
  have hnormRows : IsNormalizedRows ⊤ boxAFin2 := by
    intro i
    rw [PiLp.norm_eq_ciSup]
    fin_cases i <;>
      refine le_antisymm (ciSup_le fun j ↦ by fin_cases j <;> norm_num [boxAFin2]) ?_
    · exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) 1
        (by norm_num [boxAFin2])
    · exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) 0
        (by norm_num [boxAFin2])
    · exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) 1
        (by norm_num [boxAFin2])
    · exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) 0
        (by norm_num [boxAFin2])
  let xhat : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![2, 2.3]
  let c : Fin 2 → ℝ := ![0, -1]
  let eps : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, -0.2]
  let y : Fin 4 → ℝ := ![1, 0, 0, 0]
  let S : Finset (Fin 1) := {0}
  let v : Fin 4 → ℝ := ![1, 0, 0, 0]
  let u : Fin 1 → ℝ := fun _ ↦ 1
  have hqio : IsQIOFeasible ⊤ ⊤ boxAFin2 boxbFin2 xhat 0.5 1 c eps y S := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · ext j; fin_cases j <;>
        norm_num [boxAFin2, y, c, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · intro i; fin_cases i <;> norm_num [y]
    · intro k hk
      rw [boxAFin2_feasible_iff]
      simp [xhat, eps]
      norm_num
    · intro k hk
      norm_num [c, xhat, eps, boxbFin2, y, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
    · intro k hk
      rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun j ↦ by fin_cases j <;> norm_num [eps]
    · simp [S]
    · rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun j ↦ by fin_cases j <;> norm_num [c]) ?_
      exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) 1 (by norm_num [c])
  have hmip : IsIOMipFeasible ⊤ boxAFin2 boxbFin2 xhat 0.5 1 3 3 v u eps := by
    refine ⟨fun i ↦ ?_, fun k ↦ Or.inr rfl, fun i k ↦ ?_, fun k ↦ ?_, by simp [u]⟩
    · fin_cases i <;> simp [v, Optimization.isBinary_iff]
    · fin_cases i <;> norm_num [boxAFin2, boxbFin2, xhat, eps, v, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    · rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun j ↦ ?_
      fin_cases j <;> norm_num [eps, u]
  have hnot : ¬ IsQIOFeasible ⊤ ⊤ boxAFin2 boxbFin2 xhat 0.5 1 (fun _ ↦ 0) eps y S := by
    intro h
    have hn := h.2.2.2.2.2
    simp at hn
  exact ⟨boxAFin2, boxbFin2, xhat, c, eps, y, S, v, u,
    ⟨hbd, hint, hnr, hnormRows⟩, hqio, hmip, hnot⟩

end NonVacuity

end Papers.arxiv_1908_02376
