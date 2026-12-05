module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoran Zhu, "The k-aggregation Closure for Covering Sets", arXiv:1911.12943v4,
https://arxiv.org/abs/1911.12943. Original paper copyright (c) 2019 the author, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Optimization.LatticeFree.Polyhedron
public import Papers.arxiv_1911_12943.CuttingPlaneClosure
public import Papers.arxiv_1911_12943.WellQuasiOrderSets

/-!
# $k$-Aggregation Closure of Covering Sets, Facet-Cut Representation, and Projection

This module develops the $k$-aggregation closure for covering sets and covering polyhedra in
$\mathbb{R}^n_+$, its facet-cut cutting-plane presentation, and its coordinate-projection
properties:

1. **Polyhedral and generalized $k$-aggregation closures**: `polyhedralKAggClosure`,
   `boundedDirections`, `kAggPolyhedron`, `kAggFamily`, and `kAggClosure`, together with their
   equivalence `kAggClosure_eq_polyhedralKAggClosure` for nonempty covering polyhedra via
   `Matrix.farkas_affine`.
2. **Observation 1, facet-cut family, and $\Omega_Q$**: nonpositivity of bounded directions
   (`boundedDirections_eq_nonpos_of_isCoveringSet`), covering polyhedrality of members of
   `kAggFamily` (`isCoveringPolyhedron_of_mem_kAggFamily`), the bridge between `IsFacetDefining`
   and irredundant half-space representations (`isFacetDefining_halfspaceInter_iff`), the
   normalized facet-cut family `unitFacetSet` (`unitFacetSet_finite`), the aggregate inequality
   family `omegaAgg`, nonpositivity of facet cuts (`unitFacetSet_subset_nonpos`),
   `cuttingPlaneClosure_omegaAgg_eq_kAggClosure`, and full-dimensionality of the $k$-aggregation
   closure (`interior_kAggClosure_nonempty`).
3. **Coordinate projection, hyperbola counterexample, and repaired projection lemma**:
   `projFirst`, `hyperbolaCoveringSet`, `erratum_lemma7_counterexample`, and
   `exists_coveringPolyhedron_projFirst_kAggClosure`.

## Main declarations

- `polyhedralKAggClosure`, `boundedDirections`, `kAggPolyhedron`, `kAggFamily`, `kAggClosure`,
  `kAggClosure_eq_polyhedralKAggClosure`.
- `boundedDirections_subset_nonpos_of_isCoveringSet`,
  `boundedDirections_eq_nonpos_of_isCoveringSet`, `isCoveringPolyhedron_of_mem_kAggFamily`,
  `unitFacetSet`, `unitFacetSet_finite`, `omegaAgg`, `isFacetDefining_halfspaceInter_iff`,
  `eq_cuttingPlaneClosure_unitFacetDefining_of_isConvexPolyhedron`,
  `integerHull_eq_cuttingPlaneClosure_unitFacetSet`, `unitFacetSet_subset_nonpos`,
  `zero_one_mem_omegaAgg`, `zero_notMem_omegaAgg`, `cuttingPlaneClosure_omegaAgg_eq_kAggClosure`,
  `integerHull_subset_kAggClosure`, `kAggClosure_nonempty`, `interior_kAggClosure_nonempty`.
- `projFirst`, `projFirstLinear`, `projFirst_image_convexHull`, `hyperbolaCoveringSet`,
  `isCoveringSet_hyperbolaCoveringSet`, `hyperbolaCoveringSet_nonempty`,
  `not_isClosed_projFirst_hyperbolaCoveringSet`, `kAggClosure_hyperbolaCoveringSet`,
  `zero_mem_projFirst_integerHull_of_mem_kAggFamily_hyperbola`, `erratum_lemma7_counterexample`,
  `exists_coveringPolyhedron_projFirst_kAggClosure`.

## Source correspondence

Read against `elsarticle_closure.tex` (`arXiv:1911.12943v4`):
- Eq. (2)–(4) & polyhedral equivalence (lines 288–304): `polyhedralKAggClosure`,
  `boundedDirections`, `kAggPolyhedron`, `kAggFamily`, `kAggClosure`,
  `kAggClosure_eq_polyhedralKAggClosure` (adding `Q.Nonempty` so the support supremum in Eq. (4)
  is well-defined).
- Observation 1 (lines 687–689): `boundedDirections_subset_nonpos_of_isCoveringSet`,
  `boundedDirections_eq_nonpos_of_isCoveringSet` (adding `Q.Nonempty`).
- $\mathcal{C}(Q)$, $\mathscr{F}_C$, Eq. (5) $\Omega_Q$
  (`\label{eq: Omega_k_aggregation_covering}`, lines 691–710, 725):
  `isCoveringPolyhedron_of_mem_kAggFamily`, `unitFacetSet`,
  `unitFacetSet_finite`, `omegaAgg`, `unitFacetSet_subset_nonpos`,
  `cuttingPlaneClosure_omegaAgg_eq_kAggClosure`, `interior_kAggClosure_nonempty`.
- Lem. 7 (`\label{lem: projection}`, lines 735–763): `projFirst`, `hyperbolaCoveringSet`,
  `erratum_lemma7_counterexample` (refuting the unguarded non-polyhedral claim on `Q = {x | 1 ≤
  x_0 x_1}`, where `projFirst 1 _ '' Q = (0, ∞)` is not closed and line 743 maximizes over an
  unbounded infinite family), and `exists_coveringPolyhedron_projFirst_kAggClosure` (proving the
  lemma in full for covering polyhedra via a uniform lifting bound).
-/

public section

open Set Filter Topology
open scoped Matrix

namespace Papers.arxiv_1911_12943

/-! ### Section 1: Polyhedral and generalized $k$-aggregation closures -/

section KAggDefs

/-- The polyhedral $k$-aggregation closure of a covering polyhedron
$\{x \in \mathbb{R}^n_+ \mid d \le M x\}$, defined as the intersection of the integer hulls of all
$k$-constraint nonnegative row aggregations. -/
@[expose] def polyhedralKAggClosure {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin m → ℝ) : Set (Fin n → ℝ) :=
  ⋂ (lam : Fin k → Fin m → ℝ) (_ : ∀ j, 0 ≤ lam j),
    integerHull {x : Fin n → ℝ | 0 ≤ x ∧ ∀ j, lam j ⬝ᵥ d ≤ (lam j ᵥ* M) ⬝ᵥ x}

lemma polyhedralKAggClosure_def {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin m → ℝ) :
    polyhedralKAggClosure k M d = ⋂ (lam : Fin k → Fin m → ℝ) (_ : ∀ j, 0 ≤ lam j),
      integerHull {x : Fin n → ℝ | 0 ≤ x ∧ ∀ j, lam j ⬝ᵥ d ≤ (lam j ᵥ* M) ⬝ᵥ x} := rfl

@[simp, grind =]
lemma mem_polyhedralKAggClosure_iff {m n k : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {d : Fin m → ℝ}
    {x : Fin n → ℝ} :
    x ∈ polyhedralKAggClosure k M d ↔ ∀ lam : Fin k → Fin m → ℝ, (∀ j, 0 ≤ lam j) →
      x ∈ integerHull {y : Fin n → ℝ | 0 ≤ y ∧ ∀ j, lam j ⬝ᵥ d ≤ (lam j ᵥ* M) ⬝ᵥ y} := by
  simp [polyhedralKAggClosure_def]

/-- The set of linear directions `f : Fin n → ℝ` bounded above on `S ⊆ Fin n → ℝ`. -/
@[expose] def boundedDirections {n : ℕ} (S : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {f | BddAbove ((fun x ↦ f ⬝ᵥ x) '' S)}

lemma boundedDirections_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    boundedDirections S = {f | BddAbove ((fun x ↦ f ⬝ᵥ x) '' S)} := rfl

@[simp, grind =]
lemma mem_boundedDirections_iff {n : ℕ} {S : Set (Fin n → ℝ)} {f : Fin n → ℝ} :
    f ∈ boundedDirections S ↔ BddAbove ((fun x ↦ f ⬝ᵥ x) '' S) := Iff.rfl

/-- The polyhedron in $\mathbb{R}^n_+$ cut out by $k$ supporting half-spaces
$f_j \cdot x \le \sup_{s \in S} f_j \cdot s$. -/
@[expose] def kAggPolyhedron {n k : ℕ} (S : Set (Fin n → ℝ)) (f : Fin k → Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | 0 ≤ x ∧ ∀ j, f j ⬝ᵥ x ≤ sSup ((fun s ↦ f j ⬝ᵥ s) '' S)}

lemma kAggPolyhedron_def {n k : ℕ} (S : Set (Fin n → ℝ)) (f : Fin k → Fin n → ℝ) :
    kAggPolyhedron S f =
      {x : Fin n → ℝ | 0 ≤ x ∧ ∀ j, f j ⬝ᵥ x ≤ sSup ((fun s ↦ f j ⬝ᵥ s) '' S)} := rfl

@[simp, grind =]
lemma mem_kAggPolyhedron_iff {n k : ℕ} {S : Set (Fin n → ℝ)} {f : Fin k → Fin n → ℝ}
    {x : Fin n → ℝ} :
    x ∈ kAggPolyhedron S f ↔ 0 ≤ x ∧ ∀ j, f j ⬝ᵥ x ≤ sSup ((fun s ↦ f j ⬝ᵥ s) '' S) := Iff.rfl

/-- Every `kAggPolyhedron S f` is convex. -/
theorem convex_kAggPolyhedron {n k : ℕ} (S : Set (Fin n → ℝ)) (f : Fin k → Fin n → ℝ) :
    Convex ℝ (kAggPolyhedron S f) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), fun j ↦ ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc a * (f j ⬝ᵥ x) + b * (f j ⬝ᵥ y)
      ≤ a * sSup ((fun s ↦ f j ⬝ᵥ s) '' S) + b * sSup ((fun s ↦ f j ⬝ᵥ s) '' S) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) ha)
          (mul_le_mul_of_nonneg_left (hy.2 j) hb)
    _ = sSup ((fun s ↦ f j ⬝ᵥ s) '' S) := by rw [← add_mul, hab, one_mul]

/-- The family $\mathcal{C}_k(S)$ of all `kAggPolyhedron S f` formed from $k$ directions in
`boundedDirections S`. -/
@[expose] def kAggFamily {n : ℕ} (k : ℕ) (S : Set (Fin n → ℝ)) : Set (Set (Fin n → ℝ)) :=
  {C | ∃ f : Fin k → Fin n → ℝ, (∀ j, f j ∈ boundedDirections S) ∧ C = kAggPolyhedron S f}

lemma kAggFamily_def {n : ℕ} (k : ℕ) (S : Set (Fin n → ℝ)) :
    kAggFamily k S = {C | ∃ f : Fin k → Fin n → ℝ,
      (∀ j, f j ∈ boundedDirections S) ∧ C = kAggPolyhedron S f} := rfl

@[simp, grind =]
lemma mem_kAggFamily_iff {n k : ℕ} {S C : Set (Fin n → ℝ)} :
    C ∈ kAggFamily k S ↔
      ∃ f : Fin k → Fin n → ℝ, (∀ j, f j ∈ boundedDirections S) ∧ C = kAggPolyhedron S f := Iff.rfl

/-- The generalized $k$-aggregation closure $\tilde{\mathcal{A}}_k(S)$ of $S \subseteq \mathbb{R}^n$
as the intersection of integer hulls over all $C \in \mathcal{C}_k(S)$. -/
@[expose] def kAggClosure {n : ℕ} (k : ℕ) (S : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋂ C ∈ kAggFamily k S, integerHull C

lemma kAggClosure_def {n : ℕ} (k : ℕ) (S : Set (Fin n → ℝ)) :
    kAggClosure k S = ⋂ C ∈ kAggFamily k S, integerHull C := rfl

@[simp, grind =]
lemma mem_kAggClosure_iff {n k : ℕ} {S : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ kAggClosure k S ↔ ∀ C ∈ kAggFamily k S, x ∈ integerHull C := by
  simp only [kAggClosure_def, Set.mem_iInter]

end KAggDefs

section PolyhedralEquivalence

/-- For any nonempty covering polyhedron $\{x \in \mathbb{R}^n_+ \mid d \le M x\}$, the
generalized $k$-aggregation closure coincides with the polyhedral $k$-aggregation closure. -/
theorem kAggClosure_eq_polyhedralKAggClosure {m n : ℕ} (k : ℕ)
    {M : Matrix (Fin m) (Fin n) ℝ} {d : Fin m → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hd : ∀ i, 0 ≤ d i)
    (hne : {x : Fin n → ℝ | 0 ≤ x ∧ d ≤ M *ᵥ x}.Nonempty) :
    kAggClosure k {x : Fin n → ℝ | 0 ≤ x ∧ d ≤ M *ᵥ x} = polyhedralKAggClosure k M d := by
  classical
  set Q : Set (Fin n → ℝ) := {x : Fin n → ℝ | 0 ≤ x ∧ d ≤ M *ᵥ x}
  apply Set.Subset.antisymm
  · intro x hx; rw [mem_polyhedralKAggClosure_iff]; intro lam hlam
    let f : Fin k → Fin n → ℝ := fun j ↦ -(lam j ᵥ* M)
    have hQ : IsCoveringPolyhedron Q := ⟨m, M, d, hM, hd, rfl⟩
    have hf_bdd : ∀ j, f j ∈ boundedDirections Q := fun j ↦ ⟨0, fun _ hx ↦ by
      rcases hx with ⟨s, hsQ, rfl⟩
      exact Finset.sum_nonpos fun c _ ↦ by
        have hvc : (0 : ℝ) ≤ (lam j ᵥ* M) c := by
          rw [Matrix.vecMul, dotProduct]
          exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam j i) (hM i c)
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hvc)
          (hQ.isCoveringSet.subset_nonneg hsQ c)⟩
    have hCsub : kAggPolyhedron Q f ⊆
        {y : Fin n → ℝ | 0 ≤ y ∧ ∀ j, lam j ⬝ᵥ d ≤ (lam j ᵥ* M) ⬝ᵥ y} := by
      rintro y ⟨hy0, hyf⟩; refine ⟨hy0, fun j ↦ ?_⟩; obtain ⟨s₀, hs₀⟩ := hne
      have hsup : sSup ((fun s ↦ f j ⬝ᵥ s) '' Q) ≤ -(lam j ⬝ᵥ d) :=
        csSup_le ⟨f j ⬝ᵥ s₀, s₀, hs₀, rfl⟩ fun _ ⟨s, hsQ, hseq⟩ ↦ by
          rw [← hseq]; change -(lam j ᵥ* M) ⬝ᵥ s ≤ -(lam j ⬝ᵥ d)
          rw [neg_dotProduct, neg_le_neg_iff, ← Matrix.dotProduct_mulVec]
          exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsQ.2 i) (hlam j i)
      have hyj : -(lam j ᵥ* M) ⬝ᵥ y ≤ -(lam j ⬝ᵥ d) := (hyf j).trans hsup
      rwa [neg_dotProduct, neg_le_neg_iff] at hyj
    exact integerHull_mono hCsub (mem_kAggClosure_iff.mp hx _ ⟨f, hf_bdd, rfl⟩)
  · intro x hx; rw [mem_kAggClosure_iff]; rintro C ⟨f, hf_bdd, rfl⟩
    let A : Matrix (Fin n ⊕ Fin m) (Fin n) ℝ := Matrix.of fun r c ↦ match r with
      | Sum.inl i => if c = i then -1 else 0
      | Sum.inr i => -M i c
    let b : Fin n ⊕ Fin m → ℝ := Sum.elim 0 (fun i ↦ -d i)
    have hA_inl (s : Fin n → ℝ) (i : Fin n) : (A *ᵥ s) (Sum.inl i) = -s i := by
      simp [A, Matrix.mulVec, dotProduct]
    have hA_inr (s : Fin n → ℝ) (i : Fin m) : (A *ᵥ s) (Sum.inr i) = -(M i ⬝ᵥ s) := by
      simp [A, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
    have hQ_eq (s : Fin n → ℝ) : s ∈ Q ↔ A *ᵥ s ≤ b := by
      simp only [Q, Set.mem_ofPred_eq, Pi.le_def, Sum.forall, b, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, hA_inl, hA_inr, neg_nonpos, neg_le_neg_iff]; rfl
    have hA_ne : ∃ s : Fin n → ℝ, A *ᵥ s ≤ b := let ⟨s₀, hs₀⟩ := hne; ⟨s₀, (hQ_eq s₀).mp hs₀⟩
    have hf_farkas (j : Fin k) : ∃ u : Fin n ⊕ Fin m → ℝ,
        0 ≤ u ∧ Aᵀ *ᵥ u = f j ∧ u ⬝ᵥ b ≤ sSup ((fun s ↦ f j ⬝ᵥ s) '' Q) :=
      (Matrix.farkas_affine hA_ne (f j) (sSup ((fun s ↦ f j ⬝ᵥ s) '' Q))).mp fun s hsA ↦
        le_csSup (hf_bdd j) ⟨s, (hQ_eq s).mpr hsA, rfl⟩
    choose u hu_nn hu_eq hu_bd using hf_farkas
    let lam : Fin k → Fin m → ℝ := fun j i ↦ u j (Sum.inr i)
    have hx_lam := mem_polyhedralKAggClosure_iff.mp hx lam fun j i ↦ hu_nn j (Sum.inr i)
    have hsub : {y : Fin n → ℝ | 0 ≤ y ∧ ∀ j, lam j ⬝ᵥ d ≤ (lam j ᵥ* M) ⬝ᵥ y} ⊆
        kAggPolyhedron Q f := by
      rintro y ⟨hy0, hylam⟩; refine ⟨hy0, fun j ↦ ?_⟩
      have hrow (c : Fin n) : (Aᵀ *ᵥ u j) c = -u j (Sum.inl c) - (lam j ᵥ* M) c := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          A, Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib, Matrix.vecMul, lam]
        rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, sub_eq_add_neg]
      have hdecomp : f j ⬝ᵥ y = -((fun i ↦ u j (Sum.inl i)) ⬝ᵥ y) - (lam j ᵥ* M) ⬝ᵥ y := by
        rw [← hu_eq j]; simp only [dotProduct, hrow, sub_mul, Finset.sum_sub_distrib, neg_mul,
          Finset.sum_neg_distrib]
      have hu_inl_nn : 0 ≤ (fun i ↦ u j (Sum.inl i)) ⬝ᵥ y :=
        Finset.sum_nonneg fun c _ ↦ mul_nonneg (hu_nn j (Sum.inl c)) (hy0 c)
      have hub_eq : u j ⬝ᵥ b = -(lam j ⬝ᵥ d) := by
        simp [dotProduct, Fintype.sum_sum_type, b, lam, Finset.sum_neg_distrib]
      linarith [hylam j, hu_bd j]
    exact integerHull_mono hsub hx_lam

end PolyhedralEquivalence

/-! ### Section 2: Observation 1, facet-cut family, and $\Omega_Q$ -/

section ObservationAndOmega

/-- Every bounded direction on a nonempty covering set is coordinatewise nonpositive. -/
theorem boundedDirections_subset_nonpos_of_isCoveringSet {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) :
    boundedDirections Q ⊆ {f : Fin n → ℝ | f ≤ 0} := by
  intro f ⟨B, hB⟩ j; by_contra hj; push Not at hj; obtain ⟨x₀, hx₀⟩ := hne
  let t : ℝ := max 0 ((B - f ⬝ᵥ x₀ + 1) / f j); have ht0 : 0 ≤ t := le_max_left _ _
  have hle : x₀ ≤ x₀ + t • Pi.single j (1 : ℝ) := fun c ↦ by
    simpa only [Pi.add_apply] using le_add_of_nonneg_right (show 0 ≤ (t • Pi.single j (1 : ℝ)) c
      by by_cases hcj : c = j <;> simp [hcj, ht0])
  have hbd : f ⬝ᵥ (x₀ + t • Pi.single j (1 : ℝ)) ≤ B :=
    hB (Set.mem_image_of_mem _ (hQ.upward_closed hx₀ hle))
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one] at hbd
  linarith [(div_le_iff₀ hj).mp (le_max_right 0 ((B - f ⬝ᵥ x₀ + 1) / f j))]

/-- For a nonempty covering set `Q`, `boundedDirections Q` is precisely `{f | f ≤ 0}`. -/
theorem boundedDirections_eq_nonpos_of_isCoveringSet {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) :
    boundedDirections Q = {f : Fin n → ℝ | f ≤ 0} := by
  apply Set.Subset.antisymm (boundedDirections_subset_nonpos_of_isCoveringSet hQ hne)
  rintro f hf; refine ⟨0, fun _ hx ↦ ?_⟩; rcases hx with ⟨x, hxQ, rfl⟩
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hf j) (hQ.subset_nonneg hxQ j)

/-- Every member of `kAggFamily k Q` for a nonempty covering set `Q` is a nonempty covering
polyhedron containing `Q`. -/
theorem isCoveringPolyhedron_of_mem_kAggFamily {n k : ℕ} {Q C : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) (hC : C ∈ kAggFamily k Q) :
    IsCoveringPolyhedron C ∧ Q ⊆ C ∧ C.Nonempty := by
  rcases hC with ⟨f, hfbdd, rfl⟩
  have hf_le : ∀ j, f j ≤ 0 := fun j ↦
    boundedDirections_subset_nonpos_of_isCoveringSet hQ hne (hfbdd j)
  have hQsub : Q ⊆ kAggPolyhedron Q f := fun x hxQ ↦
    ⟨hQ.subset_nonneg hxQ, fun j ↦ le_csSup (hfbdd j) ⟨x, hxQ, rfl⟩⟩
  refine ⟨?_, hQsub, hne.mono hQsub⟩
  let M : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun j c ↦ -f j c
  let d : Fin k → ℝ := fun j ↦ -sSup ((fun s ↦ f j ⬝ᵥ s) '' Q)
  have hd : ∀ j, 0 ≤ d j := fun j ↦ by
    obtain ⟨x₀, hx₀⟩ := hne
    refine neg_nonneg.mpr (csSup_le ⟨f j ⬝ᵥ x₀, x₀, hx₀, rfl⟩ fun _ ⟨s, hsQ, hseq⟩ ↦ ?_)
    rw [← hseq]; exact Finset.sum_nonpos fun c _ ↦
      mul_nonpos_of_nonpos_of_nonneg (hf_le j c) (hQ.subset_nonneg hsQ c : (0 : ℝ) ≤ s c)
  refine ⟨k, M, d, fun j c ↦ neg_nonneg.mpr (hf_le j c), hd, ?_⟩
  ext x; simp only [mem_kAggPolyhedron_iff, Set.mem_ofPred_eq, Pi.le_def]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  have hneg : (M *ᵥ x) j = -(f j ⬝ᵥ x) := by
    change ∑ c : Fin n, -f j c * x c = -∑ c : Fin n, f j c * x c
    simp only [neg_mul, Finset.sum_neg_distrib]
  change f j ⬝ᵥ x ≤ sSup ((fun s ↦ f j ⬝ᵥ s) '' Q) ↔ d j ≤ (M *ᵥ x) j
  rw [hneg]; exact neg_le_neg_iff.symm

/-- The set of unit-norm facet-defining inequalities `(α, β)` of `integerHull C` (with respect
to the standard product supremum `ℓ_∞` norm on `(Fin n → ℝ) × ℝ`; the generated cone, its
closure, and its extreme rays are norm-invariant vs. the Euclidean `ℓ₂` norm in the paper). -/
@[expose] def unitFacetSet {n : ℕ} (C : Set (Fin n → ℝ)) : Set ((Fin n → ℝ) × ℝ) :=
  {p | IsFacetDefining (integerHull C) p.1 p.2 ∧ ‖p‖ = 1}

lemma unitFacetSet_def {n : ℕ} (C : Set (Fin n → ℝ)) :
    unitFacetSet C = {p | IsFacetDefining (integerHull C) p.1 p.2 ∧ ‖p‖ = 1} := rfl

@[simp, grind =]
lemma mem_unitFacetSet_iff {n : ℕ} {C : Set (Fin n → ℝ)} {p : (Fin n → ℝ) × ℝ} :
    p ∈ unitFacetSet C ↔ IsFacetDefining (integerHull C) p.1 p.2 ∧ ‖p‖ = 1 := Iff.rfl

/-- The $k$-aggregation cut family $\Omega_Q$ associated with $Q \subseteq \mathbb{R}^n$, combining
coordinate nonnegativity bounds, `(0, 1)`, and all unit-norm facet-defining cuts of
`integerHull C` for `C ∈ kAggFamily k Q`. -/
@[expose] def omegaAgg {n : ℕ} (k : ℕ) (Q : Set (Fin n → ℝ)) : Set ((Fin n → ℝ) × ℝ) :=
  (Set.range fun j : Fin n ↦ (-Pi.single j (1 : ℝ), (0 : ℝ))) ∪
    {((0 : Fin n → ℝ), (1 : ℝ))} ∪ ⋃ C ∈ kAggFamily k Q, unitFacetSet C

lemma omegaAgg_def {n : ℕ} (k : ℕ) (Q : Set (Fin n → ℝ)) :
    omegaAgg k Q = (Set.range fun j : Fin n ↦ (-Pi.single j (1 : ℝ), (0 : ℝ))) ∪
      {((0 : Fin n → ℝ), (1 : ℝ))} ∪ ⋃ C ∈ kAggFamily k Q, unitFacetSet C := rfl

@[simp, grind =]
lemma mem_omegaAgg_iff {n k : ℕ} {Q : Set (Fin n → ℝ)} {p : (Fin n → ℝ) × ℝ} :
    p ∈ omegaAgg k Q ↔ (∃ j : Fin n, (-Pi.single j (1 : ℝ), (0 : ℝ)) = p) ∨
      p = ((0 : Fin n → ℝ), (1 : ℝ)) ∨ ∃ C ∈ kAggFamily k Q, p ∈ unitFacetSet C := by
  simp only [omegaAgg_def, Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_iUnion]
  tauto

end ObservationAndOmega

section PolyhedralFacetBridge

private lemma dotProduct_eq_zero_imp_eq_smul {n : ℕ} {u α : Fin n → ℝ} (hu : u ≠ 0)
    (hperp : ∀ v : Fin n → ℝ, u ⬝ᵥ v = 0 → α ⬝ᵥ v = 0) : ∃ c : ℝ, α = c • u := by
  have hu_pos : 0 < u ⬝ᵥ u := by
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (u j))
      ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
  refine ⟨(α ⬝ᵥ u) / (u ⬝ᵥ u), funext fun k ↦ ?_⟩
  let v : Fin n → ℝ := Pi.single k (1 : ℝ) - ((u k) / (u ⬝ᵥ u)) • u
  have huv : u ⬝ᵥ v = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
      div_mul_cancel₀ _ hu_pos.ne', sub_self]
  have hαv := hperp v huv
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one, sub_eq_zero] at hαv
  rw [Pi.smul_apply, smul_eq_mul, hαv]; ring

private lemma isMaximalProperFace_halfspaceFacet {m n : ℕ} {a : Fin m → Fin n → ℝ}
    {b : Fin m → ℝ} (hirr : Optimization.LatticeFree.IsIrredundantHalfspaceRep a b) (i : Fin m) :
    Set.IsMaximalProperFace (Optimization.LatticeFree.halfspaceInter a b)
      (Optimization.LatticeFree.halfspaceFacet a b i) := by
  have hfac := Optimization.LatticeFree.halfspaceFacet_isFacet hirr i
  rw [Set.isMaximalProperFace_iff]
  refine ⟨hfac.1.isConvexFace (Optimization.LatticeFree.convex_halfspaceInter a b), hfac.2.2.1,
    fun G hG hGP hsub ↦ Set.Subset.antisymm (fun q hqG ↦ ?_) hsub⟩
  by_contra hqnot
  have hqP : q ∈ Optimization.LatticeFree.halfspaceInter a b := hG.subset hqG
  have hq_lt : a i ⬝ᵥ q < b i := lt_of_le_of_ne
    ((Optimization.LatticeFree.mem_halfspaceInter_iff).mp hqP i) fun heq ↦
      hqnot ((Optimization.LatticeFree.mem_halfspaceFacet_iff).mpr
        ⟨(Optimization.LatticeFree.mem_halfspaceInter_iff).mp hqP, heq⟩)
  obtain ⟨p, hpi, hpj⟩ := hirr.2.2 i
  have hpF : p ∈ Optimization.LatticeFree.halfspaceFacet a b i :=
    (Optimization.LatticeFree.mem_halfspaceFacet_iff).mpr
      ⟨fun j ↦ if hj : j = i then hj ▸ hpi.le else (hpj j hj).le, hpi⟩
  let mid : Fin n → ℝ := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hmidG : mid ∈ G := hG.convex (hsub hpF) hqG (by norm_num) (by norm_num) (by norm_num)
  have hmid_int : mid ∈ interior (Optimization.LatticeFree.halfspaceInter a b) := by
    rw [Optimization.LatticeFree.interior_halfspaceInter_eq hirr.2.1]; intro j
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; linarith
    · linarith [hpj j hji, (Optimization.LatticeFree.mem_halfspaceInter_iff).mp hqP j]
  exact hGP (hG.eq_self_of_inter_interior_nonempty ⟨mid, hmidG, hmid_int⟩)

private lemma exists_halfspaceFacet_eq_of_isMaximalProperFace {m n : ℕ}
    {a : Fin m → Fin n → ℝ} {b : Fin m → ℝ}
    (hirr : Optimization.LatticeFree.IsIrredundantHalfspaceRep a b)
    (hm : Nonempty (Fin m)) {F : Set (Fin n → ℝ)}
    (hfacet : Set.IsMaximalProperFace (Optimization.LatticeFree.halfspaceInter a b) F) :
    ∃ i : Fin m, F = Optimization.LatticeFree.halfspaceFacet a b i := by
  classical
  set P := Optimization.LatticeFree.halfspaceInter a b
  have hface_i (i : Fin m) := Optimization.LatticeFree.halfspaceFacet_isFacet hirr i
  have hFne : F.Nonempty := by
    by_contra hFe; rw [Set.not_nonempty_iff_eq_empty] at hFe
    obtain ⟨i₀⟩ := hm; obtain ⟨p, hpi, hpj⟩ := hirr.2.2 i₀
    have hpF : p ∈ Optimization.LatticeFree.halfspaceFacet a b i₀ :=
      (Optimization.LatticeFree.mem_halfspaceFacet_iff).mpr
        ⟨fun j ↦ if hj : j = i₀ then hj ▸ hpi.le else (hpj j hj).le, hpi⟩
    have heq := hfacet.eq_of_subset
      ((hface_i i₀).1.isConvexFace (Optimization.LatticeFree.convex_halfspaceInter a b))
      (hface_i i₀).2.2.1 (hFe ▸ Set.empty_subset _)
    rw [heq, hFe] at hpF; exact hpF
  have hex : ∃ i : Fin m, F ⊆ Optimization.LatticeFree.halfspaceFacet a b i := by
    by_contra hnone; push Not at hnone
    have hstrict : ∀ i : Fin m, ∃ p ∈ F, a i ⬝ᵥ p < b i := fun i ↦ by
      obtain ⟨p, hpF, hpnot⟩ := Set.not_subset.mp (hnone i)
      exact ⟨p, hpF, lt_of_le_of_ne
        ((Optimization.LatticeFree.mem_halfspaceInter_iff).mp (hfacet.isConvexFace.subset hpF) i)
        fun heq ↦ hpnot ((Optimization.LatticeFree.mem_halfspaceFacet_iff).mpr
          ⟨(Optimization.LatticeFree.mem_halfspaceInter_iff).mp (hfacet.isConvexFace.subset hpF),
            heq⟩)⟩
    choose p hpF hplt using hstrict
    obtain ⟨i₀⟩ := hm; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr i₀.pos
    let q : Fin n → ℝ := ∑ i : Fin m, (m : ℝ)⁻¹ • p i
    have hqF : q ∈ F := hfacet.isConvexFace.convex.sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_inv_cancel₀ hm_pos.ne']) fun i _ ↦ hpF i
    have hq_int : q ∈ interior P := by
      rw [Optimization.LatticeFree.interior_halfspaceInter_eq hirr.2.1]; intro j
      rw [show a j ⬝ᵥ q = (m : ℝ)⁻¹ * ∑ i : Fin m, a j ⬝ᵥ p i by
        simp [q, dotProduct_sum, dotProduct_smul, Finset.mul_sum], inv_mul_lt_iff₀ hm_pos]
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_lt_sum (f := fun i : Fin m ↦ a j ⬝ᵥ p i) (g := fun _ ↦ b j)
          (fun i _ ↦ (Optimization.LatticeFree.mem_halfspaceInter_iff).mp
            (hfacet.isConvexFace.subset (hpF i)) j) ⟨j, Finset.mem_univ j, hplt j⟩
    exact hfacet.ne_self (hfacet.isConvexFace.eq_self_of_inter_interior_nonempty ⟨q, hqF, hq_int⟩)
  obtain ⟨i, hFsub⟩ := hex
  exact ⟨i, (hfacet.eq_of_subset ((hface_i i).1.isConvexFace
    (Optimization.LatticeFree.convex_halfspaceInter a b)) (hface_i i).2.2.1 hFsub).symm⟩

/-- For any irredundant finite half-space representation `P = halfspaceInter a b`, an inequality
`α ⬝ᵥ x ≤ β` is facet-defining for `P` if and only if `(α, β)` is a positive scalar multiple of
some defining row `(a i, b i)`. -/
theorem isFacetDefining_halfspaceInter_iff {m n : ℕ} {a : Fin m → Fin n → ℝ} {b : Fin m → ℝ}
    (hirr : Optimization.LatticeFree.IsIrredundantHalfspaceRep a b)
    {α : Fin n → ℝ} {β : ℝ} :
    IsFacetDefining (Optimization.LatticeFree.halfspaceInter a b) α β ↔
      ∃ i : Fin m, ∃ c : ℝ, 0 < c ∧ (α, β) = c • (a i, b i) := by
  classical
  set P := Optimization.LatticeFree.halfspaceInter a b
  constructor
  · rintro ⟨hvalid, hα, hfacet⟩
    rw [isFacet_iff] at hfacet
    have hm : Nonempty (Fin m) := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have hPunv : P = Set.univ := by
        ext x; simp only [P, Optimization.LatticeFree.mem_halfspaceInter_iff, Set.mem_univ,
          iff_true]
        exact fun i ↦ (hempty.false i).elim
      apply hα; by_contra hne0
      obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, α j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne0 (funext hall)
      have hpos : 0 < α ⬝ᵥ α := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (α j))
        ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
      have hval := hvalid (((max β 0 + 1) / (α ⬝ᵥ α)) • α) (hPunv ▸ Set.mem_univ _)
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hval
      linarith [le_max_left β 0]
    obtain ⟨i, hFeq⟩ := exists_halfspaceFacet_eq_of_isMaximalProperFace hirr hm hfacet
    obtain ⟨p, hpi, hpj⟩ := hirr.2.2 i
    have hpF : p ∈ P ∩ {x | α ⬝ᵥ x = β} := by
      rw [hFeq, Optimization.LatticeFree.mem_halfspaceFacet_iff]
      exact ⟨fun j ↦ if hj : j = i then hj ▸ hpi.le else (hpj j hj).le, hpi⟩
    have hperp : ∀ v : Fin n → ℝ, a i ⬝ᵥ v = 0 → α ⬝ᵥ v = 0 := fun v hav ↦ by
      let term : Fin m → ℝ := fun k ↦ if k = i then 0 else |a k ⬝ᵥ v| / (b k - a k ⬝ᵥ p)
      have hterm_nn (k : Fin m) : 0 ≤ term k := by
        dsimp only [term]; split_ifs with hk
        · exact le_rfl
        · exact div_nonneg (abs_nonneg _) (sub_pos.mpr (hpj k hk)).le
      let denom : ℝ := 1 + ∑ j : Fin m, term j
      have hd_pos : 0 < denom := add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun k _ ↦ hterm_nn k)
      let eps : ℝ := (2 * denom)⁻¹
      have heps_pos : 0 < eps := inv_pos.mpr (mul_pos two_pos hd_pos)
      have hstep : ∀ j ≠ i, eps * |a j ⬝ᵥ v| < b j - a j ⬝ᵥ p := fun j hji ↦ by
        have hsingle : term j ≤ denom := by
          have hs := Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ j)
          dsimp only [denom]; linarith
        have hlt_inv : |a j ⬝ᵥ v| / (b j - a j ⬝ᵥ p) < eps⁻¹ := by
          have hterm_j : term j = |a j ⬝ᵥ v| / (b j - a j ⬝ᵥ p) := by simp [term, hji]
          simpa [eps, inv_inv, hterm_j] using (show term j < 2 * denom by linarith)
        rw [div_lt_iff₀ (sub_pos.mpr (hpj j hji))] at hlt_inv
        simpa [mul_inv_cancel_left₀ heps_pos.ne'] using mul_lt_mul_of_pos_left hlt_inv heps_pos
      have hpv : p + eps • v ∈ P ∩ {x | α ⬝ᵥ x = β} := by
        rw [hFeq, Optimization.LatticeFree.mem_halfspaceFacet_iff]
        have hact : a i ⬝ᵥ (p + eps • v) = b i := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpi, hav, mul_zero, add_zero]
        refine ⟨fun j ↦ ?_, hact⟩
        by_cases hji : j = i
        · exact hji ▸ hact.le
        · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          linarith [hstep j hji, mul_le_mul_of_nonneg_left (le_abs_self (a j ⬝ᵥ v)) heps_pos.le]
      have hα_pv : α ⬝ᵥ (p + eps • v) = β := hpv.2
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpF.2] at hα_pv
      exact (mul_eq_zero.mp (by linarith : eps * (α ⬝ᵥ v) = 0)).resolve_left heps_pos.ne'
    obtain ⟨c, rfl⟩ := dotProduct_eq_zero_imp_eq_smul (hirr.1 i) hperp
    have hc_ne : c ≠ 0 := fun hc0 ↦ hα (by rw [hc0, zero_smul])
    have hβ_eq : β = c * b i := by
      have hp_eq : (c • a i) ⬝ᵥ p = β := hpF.2
      rw [smul_dotProduct, smul_eq_mul, hpi] at hp_eq; exact hp_eq.symm
    obtain ⟨x₀, hx₀⟩ := hirr.2.1
    have hx₀_le : (c • a i) ⬝ᵥ x₀ ≤ β :=
      hvalid x₀ ((Optimization.LatticeFree.mem_halfspaceInter_iff).mpr fun j ↦ (hx₀ j).le)
    rw [smul_dotProduct, smul_eq_mul, hβ_eq] at hx₀_le
    have hc_pos : 0 < c := by
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · linarith [mul_lt_mul_of_neg_left (hx₀ i) hc_neg]
      · exact hc_pos
    exact ⟨i, c, hc_pos, Prod.ext rfl (by simp [hβ_eq])⟩
  · rintro ⟨i, c, hc, hEq⟩
    have hα : α = c • a i := congrArg Prod.fst hEq
    have hβ : β = c * b i := congrArg Prod.snd hEq
    subst hα hβ
    refine ⟨fun x hx ↦ ?_, smul_ne_zero hc.ne' (hirr.1 i), ?_⟩
    · rw [smul_dotProduct, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        ((Optimization.LatticeFree.mem_halfspaceInter_iff).mp hx i) hc.le
    · have hface_eq : P ∩ {x | (c • a i) ⬝ᵥ x = c * b i} =
          Optimization.LatticeFree.halfspaceFacet a b i := by
        ext x
        simp only [P, Set.mem_inter_iff, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul,
          mul_eq_mul_left_iff, hc.ne', or_false, Optimization.LatticeFree.mem_halfspaceFacet_iff,
          Optimization.LatticeFree.mem_halfspaceInter_iff]
      rw [isFacet_iff, hface_eq]; exact isMaximalProperFace_halfspaceFacet hirr i

/-- Every full-dimensional convex polyhedron `P` equals the cutting-plane closure of its unit-norm
facet-defining inequalities. -/
theorem eq_cuttingPlaneClosure_unitFacetDefining_of_isConvexPolyhedron {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : TauCeti.IsConvexPolyhedron P) (hint : (interior P).Nonempty) :
    P = cuttingPlaneClosure {p | IsFacetDefining P p.1 p.2 ∧ ‖p‖ = 1} := by
  obtain ⟨m, a, b, hirr, hPeq⟩ :=
    Optimization.LatticeFree.exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron hP hint
  subst hPeq
  apply Set.Subset.antisymm
  · intro x hx; rw [mem_cuttingPlaneClosure_iff]; rintro ⟨α, β⟩ ⟨hfd, _⟩; exact hfd.1 x hx
  · intro x hx; rw [Optimization.LatticeFree.mem_halfspaceInter_iff]; intro i
    have hne0 : (a i, b i) ≠ (0 : (Fin n → ℝ) × ℝ) := fun h0 ↦ hirr.1 i (congrArg Prod.fst h0)
    have hnorm_pos : 0 < ‖(a i, b i)‖ := norm_pos_iff.mpr hne0
    let p : (Fin n → ℝ) × ℝ := ‖(a i, b i)‖⁻¹ • (a i, b i)
    have hp_norm : ‖p‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hp_fd : IsFacetDefining (Optimization.LatticeFree.halfspaceInter a b) p.1 p.2 :=
      (isFacetDefining_halfspaceInter_iff hirr).mpr ⟨i, ‖(a i, b i)‖⁻¹, inv_pos.mpr hnorm_pos, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left
      (mem_cuttingPlaneClosure_iff.mp hx p ⟨hp_fd, hp_norm⟩) hnorm_pos.le
    have hleft : ‖(a i, b i)‖ * (p.1 ⬝ᵥ x) = a i ⬝ᵥ x := by
      change ‖(a i, b i)‖ * ((‖(a i, b i)‖⁻¹ • a i) ⬝ᵥ x) = a i ⬝ᵥ x
      rw [smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ hnorm_pos.ne']
    have hright : ‖(a i, b i)‖ * p.2 = b i := by
      change ‖(a i, b i)‖ * (‖(a i, b i)‖⁻¹ * b i) = b i; rw [mul_inv_cancel_left₀ hnorm_pos.ne']
    rwa [hleft, hright] at hmul

/-- For any nonempty covering polyhedron `C`, its integer hull equals the cutting-plane closure of
`unitFacetSet C`. -/
theorem integerHull_eq_cuttingPlaneClosure_unitFacetSet {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsCoveringPolyhedron C) (hne : C.Nonempty) :
    integerHull C = cuttingPlaneClosure (unitFacetSet C) := by
  have hP := isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron hC
  have hPne : (integerHull C).Nonempty :=
    (hC.isCoveringSet.integerPoints_nonempty hne).mono (inter_intPoints_subset_integerHull C)
  exact eq_cuttingPlaneClosure_unitFacetDefining_of_isConvexPolyhedron hP.isConvexPolyhedron
    (hP.isCoveringSet.interior_nonempty hPne)

/-- For any nonempty covering polyhedron `C`, `unitFacetSet C` is finite. -/
theorem unitFacetSet_finite {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsCoveringPolyhedron C) (hne : C.Nonempty) : (unitFacetSet C).Finite := by
  have hP := isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron hC
  have hPne : (integerHull C).Nonempty :=
    (hC.isCoveringSet.integerPoints_nonempty hne).mono (inter_intPoints_subset_integerHull C)
  obtain ⟨m, a, b, hirr, hPeq⟩ :=
    Optimization.LatticeFree.exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron
      hP.isConvexPolyhedron (hP.isCoveringSet.interior_nonempty hPne)
  let r : Fin m → (Fin n → ℝ) × ℝ := fun i ↦ ‖(a i, b i)‖⁻¹ • (a i, b i)
  refine (Set.finite_range r).subset fun p hp ↦ ?_
  rcases hp with ⟨hfd, hpnorm⟩
  rw [hPeq] at hfd
  obtain ⟨i, c, hc, hEq⟩ := (isFacetDefining_halfspaceInter_iff hirr).mp hfd
  have hne0 : (a i, b i) ≠ (0 : (Fin n → ℝ) × ℝ) := fun h0 ↦ hirr.1 i (congrArg Prod.fst h0)
  have hnorm_pos : 0 < ‖(a i, b i)‖ := norm_pos_iff.mpr hne0
  have hEq_norm : c * ‖(a i, b i)‖ = 1 := by
    rw [← Real.norm_of_nonneg hc.le, ← norm_smul, ← hEq, hpnorm]
  have hc_eq : c = ‖(a i, b i)‖⁻¹ := by field_simp [hnorm_pos.ne']; exact hEq_norm
  exact ⟨i, by dsimp only [r]; rw [← hc_eq, ← hEq]⟩

/-- Every normalized facet-defining inequality `(α, β) ∈ unitFacetSet C` for a member `C` of
`kAggFamily k Q` has `α ≤ 0` and `β ≤ 0`. -/
theorem unitFacetSet_subset_nonpos {n k : ℕ} {Q C : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) (hC : C ∈ kAggFamily k Q) :
    ∀ p ∈ unitFacetSet C, p.1 ≤ 0 ∧ p.2 ≤ 0 := by
  obtain ⟨hCpoly, -, hCne⟩ := isCoveringPolyhedron_of_mem_kAggFamily hQ hne hC
  have hPpoly := isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron hCpoly
  have hPcov := hPpoly.isCoveringSet
  have hPne : (integerHull C).Nonempty :=
    (hCpoly.isCoveringSet.integerPoints_nonempty hCne).mono (inter_intPoints_subset_integerHull C)
  obtain ⟨m, a, b, hirr, hPeq⟩ :=
    Optimization.LatticeFree.exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron
      hPpoly.isConvexPolyhedron (hPcov.interior_nonempty hPne)
  intro p hp; rcases p with ⟨α, β⟩; obtain ⟨hfd, _⟩ := mem_unitFacetSet_iff.mp hp
  dsimp only at hfd; rw [hPeq] at hfd
  obtain ⟨i, c, _, hEq⟩ := (isFacetDefining_halfspaceInter_iff hirr).mp hfd
  rw [← hPeq] at hfd
  have hα_nonpos : α ≤ 0 := fun j ↦ by
    by_contra hj; push Not at hj; obtain ⟨x₀, hx₀⟩ := hPne
    let t : ℝ := max 0 ((β - α ⬝ᵥ x₀ + 1) / α j); have ht0 : 0 ≤ t := le_max_left _ _
    have hle : x₀ ≤ x₀ + t • Pi.single j (1 : ℝ) := fun r ↦ by
      simpa only [Pi.add_apply] using le_add_of_nonneg_right (show 0 ≤ (t • Pi.single j (1 : ℝ)) r
        by by_cases hrj : r = j <;> simp [hrj, ht0])
    have hvalid := hfd.1 _ (hPcov.upward_closed hx₀ hle)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one] at hvalid
    linarith [(div_le_iff₀ hj).mp (le_max_right 0 ((β - α ⬝ᵥ x₀ + 1) / α j))]
  obtain ⟨y, hyi, hyj⟩ := hirr.2.2 i
  have hyP : y ∈ integerHull C := by
    rw [hPeq, Optimization.LatticeFree.mem_halfspaceInter_iff]
    exact fun j ↦ if hj : j = i then hj ▸ hyi.le else (hyj j hj).le
  have hαy : α ⬝ᵥ y = β := by
    rw [show α = c • a i from congrArg Prod.fst hEq, show β = c * b i from congrArg Prod.snd hEq,
      smul_dotProduct, smul_eq_mul, hyi]
  refine ⟨hα_nonpos, ?_⟩; change β ≤ 0; rw [← hαy]
  exact Finset.sum_nonpos fun j _ ↦
    mul_nonpos_of_nonpos_of_nonneg (hα_nonpos j) (hPcov.subset_nonneg hyP j : (0 : ℝ) ≤ y j)

/-- The trivial inequality `(0, 1)` belongs to `omegaAgg k Q`. -/
lemma zero_one_mem_omegaAgg {n : ℕ} (k : ℕ) (Q : Set (Fin n → ℝ)) :
    ((0 : Fin n → ℝ), (1 : ℝ)) ∈ omegaAgg k Q := mem_omegaAgg_iff.mpr (Or.inr (Or.inl rfl))

/-- The zero vector `(0, 0)` does not belong to `omegaAgg k Q`. -/
lemma zero_notMem_omegaAgg {n : ℕ} (k : ℕ) (Q : Set (Fin n → ℝ)) :
    (0 : (Fin n → ℝ) × ℝ) ∉ omegaAgg k Q := by
  rw [mem_omegaAgg_iff]; rintro (⟨j, hj⟩ | h01 | ⟨C, -, hunit⟩)
  · have h := congrFun (congrArg Prod.fst hj) j; simp at h
  · have h := congrArg Prod.snd h01; norm_num at h
  · have hn := (mem_unitFacetSet_iff.mp hunit).2; rw [norm_zero] at hn; norm_num at hn

/-- For any nonempty covering set `Q`, the cutting-plane closure of `omegaAgg k Q` coincides with
the generalized $k$-aggregation closure `kAggClosure k Q`. -/
theorem cuttingPlaneClosure_omegaAgg_eq_kAggClosure {n : ℕ} (k : ℕ) {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) :
    cuttingPlaneClosure (omegaAgg k Q) = kAggClosure k Q := by
  apply Set.Subset.antisymm
  · intro x hx; rw [mem_kAggClosure_iff]; intro C hC
    obtain ⟨hCpoly, -, hCne⟩ := isCoveringPolyhedron_of_mem_kAggFamily hQ hne hC
    rw [integerHull_eq_cuttingPlaneClosure_unitFacetSet hCpoly hCne]
    exact cuttingPlaneClosure_anti
      (fun p hp ↦ mem_omegaAgg_iff.mpr (Or.inr (Or.inr ⟨C, hC, hp⟩))) hx
  · intro x hx; rw [mem_cuttingPlaneClosure_iff]; intro p hp
    rcases mem_omegaAgg_iff.mp hp with ⟨j, rfl⟩ | rfl | ⟨C, hC, hp_unit⟩
    · let f0 : Fin k → Fin n → ℝ := fun _ ↦ 0
      have hf0 : ∀ r, f0 r ∈ boundedDirections Q := fun r ↦
        ⟨0, fun _ hx ↦ by rcases hx with ⟨s, -, rfl⟩; simp [f0]⟩
      have hx0 : 0 ≤ x := (integerHull_subset_of_convex (convex_kAggPolyhedron Q f0)
        (mem_kAggClosure_iff.mp hx _ ⟨f0, hf0, rfl⟩)).1
      simpa [neg_dotProduct, dotProduct_single] using hx0 j
    · simp
    · exact (mem_unitFacetSet_iff.mp hp_unit).1.1 x (mem_kAggClosure_iff.mp hx C hC)

/-- For any covering set `Q`, its integer hull is contained in `kAggClosure k Q`. -/
theorem integerHull_subset_kAggClosure {n : ℕ} (k : ℕ) {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) : integerHull Q ⊆ kAggClosure k Q := by
  intro x hx; rw [mem_kAggClosure_iff]; rintro C ⟨f, hfbdd, rfl⟩
  exact integerHull_mono (fun y hyQ ↦ mem_kAggPolyhedron_iff.mpr
    ⟨hQ.subset_nonneg hyQ, fun j ↦ le_csSup (hfbdd j) ⟨y, hyQ, rfl⟩⟩) hx

/-- For any nonempty covering set `Q`, `kAggClosure k Q` is nonempty. -/
theorem kAggClosure_nonempty {n : ℕ} (k : ℕ) {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) : (kAggClosure k Q).Nonempty :=
  ((hQ.integerPoints_nonempty hne).mono (inter_intPoints_subset_integerHull Q)).mono
    (integerHull_subset_kAggClosure k hQ)

/-- For any nonempty covering set `Q`, `kAggClosure k Q` is full-dimensional (has nonempty
interior). -/
theorem interior_kAggClosure_nonempty {n : ℕ} (k : ℕ) {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) : (interior (kAggClosure k Q)).Nonempty := by
  have hIpoly := isCoveringPolyhedron_integerHull_of_isCoveringSet hQ
  have hIne : (integerHull Q).Nonempty :=
    (hQ.integerPoints_nonempty hne).mono (inter_intPoints_subset_integerHull Q)
  exact (hIpoly.isCoveringSet.interior_nonempty hIne).mono
    (interior_mono (integerHull_subset_kAggClosure k hQ))

end PolyhedralFacetBridge

/-! ### Section 3: Coordinate projection, hyperbola counterexample, and repaired Lemma -/

section ProjectionAndHyperbola

/-- Orthogonal projection of a vector `x : Fin n → ℝ` onto its first `t` coordinates
(`ht : t ≤ n`). -/
@[expose] def projFirst {n : ℕ} (t : ℕ) (ht : t ≤ n) (x : Fin n → ℝ) : Fin t → ℝ :=
  fun i ↦ x (Fin.castLE ht i)

lemma projFirst_def {n : ℕ} (t : ℕ) (ht : t ≤ n) (x : Fin n → ℝ) :
    projFirst t ht x = fun i ↦ x (Fin.castLE ht i) := rfl

@[simp, grind =]
lemma projFirst_apply {n : ℕ} (t : ℕ) (ht : t ≤ n) (x : Fin n → ℝ) (i : Fin t) :
    projFirst t ht x i = x (Fin.castLE ht i) := rfl

/-- `projFirst t ht` packaged as a linear map `(Fin n → ℝ) →ₗ[ℝ] (Fin t → ℝ)`. -/
@[expose] def projFirstLinear {n : ℕ} (t : ℕ) (ht : t ≤ n) : (Fin n → ℝ) →ₗ[ℝ] (Fin t → ℝ) where
  toFun := projFirst t ht
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
lemma projFirstLinear_apply {n : ℕ} (t : ℕ) (ht : t ≤ n) (x : Fin n → ℝ) :
    projFirstLinear t ht x = projFirst t ht x := rfl

/-- Coordinate projection commutes with taking convex hulls. -/
theorem projFirst_image_convexHull {n : ℕ} (t : ℕ) (ht : t ≤ n) (S : Set (Fin n → ℝ)) :
    projFirst t ht '' convexHull ℝ S = convexHull ℝ (projFirst t ht '' S) := by
  change (projFirstLinear t ht) '' convexHull ℝ S = convexHull ℝ ((projFirstLinear t ht) '' S)
  exact LinearMap.image_convexHull (projFirstLinear t ht) S

private lemma projFirst_mem_intPoints {n : ℕ} (t : ℕ) (ht : t ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ intPoints (Fin n)) : projFirst t ht x ∈ intPoints (Fin t) := by
  rw [mem_intPoints_iff] at hx ⊢; exact fun i ↦ hx (Fin.castLE ht i)

private lemma projFirst_image_inter_intPoints_of_isCoveringSet {n : ℕ} (t : ℕ) (ht : t ≤ n)
    {C : Set (Fin n → ℝ)} (hC : IsCoveringSet C) :
    projFirst t ht '' (C ∩ intPoints (Fin n)) = (projFirst t ht '' C) ∩ intPoints (Fin t) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨hxC, hxint⟩, rfl⟩; exact ⟨⟨x, hxC, rfl⟩, projFirst_mem_intPoints t ht hxint⟩
  · rintro y ⟨⟨x, hxC, rfl⟩, hyint⟩
    let x' : Fin n → ℝ := fun j ↦ if h : j.1 < t then x j else (⌈x j⌉₊ : ℝ)
    have hx'C : x' ∈ C := hC.upward_closed hxC fun j ↦ by
      dsimp only [x']; split_ifs <;> [exact le_rfl; exact Nat.le_ceil (x j)]
    have hx'int : x' ∈ intPoints (Fin n) := by
      rw [mem_intPoints_iff] at hyint ⊢; intro j; dsimp only [x']
      split_ifs with hj <;> [exact hyint ⟨j.1, hj⟩; exact ⟨(⌈x j⌉₊ : ℤ), by simp⟩]
    refine ⟨x', ⟨hx'C, hx'int⟩, funext fun i ↦ ?_⟩; simp [x', i.2]

private lemma projFirst_image_integerHull_of_isCoveringSet {n : ℕ} (t : ℕ) (ht : t ≤ n)
    {C : Set (Fin n → ℝ)} (hC : IsCoveringSet C) :
    projFirst t ht '' integerHull C = integerHull (projFirst t ht '' C) := by
  rw [integerHull_def, projFirst_image_convexHull,
    projFirst_image_inter_intPoints_of_isCoveringSet t ht hC, integerHull_def]

/-- The hyperbola covering set $\{x \in \mathbb{R}^2_+ \mid 1 \le x_0 x_1\}$. -/
@[expose] def hyperbolaCoveringSet : Set (Fin 2 → ℝ) := {x | 0 ≤ x ∧ 1 ≤ x 0 * x 1}

lemma hyperbolaCoveringSet_def :
    hyperbolaCoveringSet = {x : Fin 2 → ℝ | 0 ≤ x ∧ 1 ≤ x 0 * x 1} := rfl

@[simp, grind =]
lemma mem_hyperbolaCoveringSet_iff {x : Fin 2 → ℝ} :
    x ∈ hyperbolaCoveringSet ↔ 0 ≤ x ∧ 1 ≤ x 0 * x 1 := Iff.rfl

/-- `hyperbolaCoveringSet` is a covering set in $\mathbb{R}^2_+$, witnessed by tangent half-spaces
$\{(![1 / a, a], 2) \mid a > 0\}$. -/
theorem isCoveringSet_hyperbolaCoveringSet : IsCoveringSet hyperbolaCoveringSet := by
  rw [isCoveringSet_iff]
  let Ω : Set ((Fin 2 → ℝ) × ℝ) := {p | ∃ a : ℝ, 0 < a ∧ p = (![1 / a, a], 2)}
  refine ⟨Ω, ?_, ?_⟩
  · rintro p ⟨a, ha, rfl⟩
    refine ⟨fun i ↦ ?_, by norm_num⟩
    fin_cases i <;> [exact div_nonneg zero_le_one ha.le; exact ha.le]
  · ext x; simp only [mem_hyperbolaCoveringSet_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hx0 ↦ ⟨fun hmul p hp ↦ ?_, fun hall ↦ ?_⟩
    · rcases hp with ⟨a, ha, rfl⟩
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_div, inv_mul_eq_div]
      have hdiv : (x 0 / a) * (a * x 1) = x 0 * x 1 := by field_simp
      have hsq : 0 ≤ (x 0 / a - a * x 1) ^ 2 := sq_nonneg _
      have h4 : 4 ≤ (x 0 / a + a * x 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x 0 / a + a * x 1 - 2),
        add_nonneg (div_nonneg (hx0 0) ha.le) (mul_nonneg ha.le (hx0 1))]
    · have hx00 : (0 : ℝ) ≤ x 0 := hx0 0; have hx01 : (0 : ℝ) ≤ x 1 := hx0 1
      rcases eq_or_lt_of_le hx00 with hx_eq | hx_pos
      · exfalso; let a : ℝ := (x 1 + 1)⁻¹
        have h := hall (![1 / a, a], 2) ⟨a, inv_pos.mpr (by linarith), rfl⟩
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ← hx_eq] at h
        have hlt : a * x 1 < 1 := by dsimp only [a]; rw [inv_mul_lt_iff₀ (by linarith)]; linarith
        linarith
      · have h := hall (![1 / x 0, x 0], 2) ⟨x 0, hx_pos, rfl⟩
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, one_div, inv_mul_cancel₀ hx_pos.ne'] at h
        linarith

/-- `hyperbolaCoveringSet` is nonempty (witnessed by `(1, 1)`). -/
theorem hyperbolaCoveringSet_nonempty : hyperbolaCoveringSet.Nonempty :=
  ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩

/-- The projection of `hyperbolaCoveringSet` onto the first coordinate is `(0, ∞)` and is not
closed. -/
theorem not_isClosed_projFirst_hyperbolaCoveringSet :
    ¬ IsClosed (projFirst 1 (by omega) '' hyperbolaCoveringSet) := by
  intro hclosed
  let u : ℕ → Fin 1 → ℝ := fun m _ ↦ ((m + 1 : ℝ))⁻¹
  have hu_mem : ∀ m : ℕ, u m ∈ projFirst 1 (by omega) '' hyperbolaCoveringSet := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    refine ⟨![(m + 1 : ℝ)⁻¹, (m + 1 : ℝ)], ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i <;> dsimp <;> positivity
    · simp [inv_mul_cancel₀ hm_pos.ne']
    · ext i; fin_cases i; rfl
  have htend : Tendsto u atTop (𝓝 (0 : Fin 1 → ℝ)) := by
    rw [tendsto_pi_nhds]; intro i; simpa [u] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  rcases hclosed.mem_of_tendsto htend (Eventually.of_forall hu_mem) with ⟨x, hx, hx0⟩
  have hx00 : x 0 = 0 := by simpa using congrFun hx0 0
  have h1 : 1 ≤ x 0 * x 1 := hx.2; rw [hx00, zero_mul] at h1; linarith

private lemma hyperbola_first_coord_ge_one {k : ℕ} (hk : 1 ≤ k) {x : Fin 2 → ℝ}
    (hx : x ∈ kAggClosure k hyperbolaCoveringSet) : 1 ≤ x 0 := by
  have hcoord (m : ℕ) : 4 * (m + 1 : ℝ) ≤ 4 * (m + 1 : ℝ) * x 0 + x 1 := by
    let M : ℝ := m + 1; have hM_pos : 0 < M := by positivity
    let f0 : Fin 2 → ℝ := ![-1, -(4 * M ^ 2)⁻¹]
    have hf0_bdd : f0 ∈ boundedDirections hyperbolaCoveringSet := by
      rw [boundedDirections_eq_nonpos_of_isCoveringSet isCoveringSet_hyperbolaCoveringSet
        hyperbolaCoveringSet_nonempty]
      intro i; fin_cases i
      · change (-1 : ℝ) ≤ 0; norm_num
      · change -(4 * M ^ 2)⁻¹ ≤ 0; exact neg_nonpos.mpr (by positivity)
    have hsup0 : sSup ((fun s ↦ f0 ⬝ᵥ s) '' hyperbolaCoveringSet) ≤ -M⁻¹ := by
      refine csSup_le ⟨f0 ⬝ᵥ ![1, 1], ![1, 1],
        ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩, rfl⟩ fun _ ⟨s, hs, hseq⟩ ↦ by
        rw [← hseq]; simp only [f0, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul]
        have hs0 : (0 : ℝ) ≤ s 0 := hs.1 0; have hs1 : (0 : ℝ) ≤ s 1 := hs.1 1
        have hsq : (M⁻¹) ^ 2 ≤ (s 0 + (4 * M ^ 2)⁻¹ * s 1) ^ 2 := by
          have h1 : 0 ≤ (s 0 - (4 * M ^ 2)⁻¹ * s 1) ^ 2 := sq_nonneg _
          have h2 : M⁻¹ ^ 2 ≤ 4 * (4 * M ^ 2)⁻¹ * (s 0 * s 1) := by
            rw [show 4 * (4 * M ^ 2)⁻¹ = M⁻¹ ^ 2 by field_simp]
            exact le_mul_of_one_le_right (sq_nonneg _) hs.2
          nlinarith
        nlinarith [sq_nonneg (s 0 + (4 * M ^ 2)⁻¹ * s 1 - M⁻¹),
          add_nonneg hs0 (mul_nonneg (by positivity : 0 ≤ (4 * M ^ 2)⁻¹) hs1)]
    have hconv : Convex ℝ {y : Fin 2 → ℝ | 4 * M ≤ 4 * M * y 0 + y 1} := by
      intro u hu v hv a b ha hb hab
      change 4 * M ≤ 4 * M * (a * u 0 + b * v 0) + (a * u 1 + b * v 1)
      have hu' : 4 * M ≤ 4 * M * u 0 + u 1 := hu; have hv' : 4 * M ≤ 4 * M * v 0 + v 1 := hv
      calc 4 * M = a * (4 * M) + b * (4 * M) := by rw [← add_mul, hab, one_mul]
        _ ≤ a * (4 * M * u 0 + u 1) + b * (4 * M * v 0 + v 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
        _ = 4 * M * (a * u 0 + b * v 0) + (a * u 1 + b * v 1) := by ring
    have hx_hull : x ∈ integerHull (kAggPolyhedron hyperbolaCoveringSet (fun _ ↦ f0)) :=
      mem_kAggClosure_iff.mp hx _ ⟨fun _ ↦ f0, fun _ ↦ hf0_bdd, rfl⟩
    rw [integerHull_def] at hx_hull
    refine convexHull_min (fun z hz ↦ ?_) hconv hx_hull
    rcases hz with ⟨hzC, hzint⟩
    obtain ⟨w, rfl⟩ := mem_intPoints_and_nonneg_iff.mp ⟨hzint, hzC.1⟩
    have hfz : f0 ⬝ᵥ natVecCast w ≤ -M⁻¹ := (hzC.2 ⟨0, hk⟩).trans hsup0
    simp only [f0, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, natVecCast_apply, neg_mul] at hfz
    rcases Nat.eq_zero_or_pos (w 0) with hw0 | hw0
    · have hw1_ge : 4 * M ≤ (w 1 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left (show M⁻¹ ≤ (4 * M ^ 2)⁻¹ * (w 1 : ℝ) by
          simpa [hw0] using hfz) (by positivity : 0 ≤ 4 * M ^ 2)
        have hl : 4 * M ^ 2 * M⁻¹ = 4 * M := by field_simp
        have hr : 4 * M ^ 2 * ((4 * M ^ 2)⁻¹ * (w 1 : ℝ)) = (w 1 : ℝ) := by field_simp
        linarith
      change 4 * M ≤ 4 * M * (w 0 : ℝ) + (w 1 : ℝ); rw [hw0]; simpa using hw1_ge
    · have hw0_ge : (1 : ℝ) ≤ (w 0 : ℝ) := by exact_mod_cast hw0
      have hw1_nn : (0 : ℝ) ≤ (w 1 : ℝ) := Nat.cast_nonneg (w 1)
      change 4 * M ≤ 4 * M * (w 0 : ℝ) + (w 1 : ℝ); nlinarith
  by_contra hlt; push Not at hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (x 1 / (4 * (1 - x 0)))
  have h4m := hcoord m
  have hm' : x 1 / (4 * (1 - x 0)) < (m + 1 : ℝ) := lt_trans hm (by linarith)
  rw [div_lt_iff₀ (by linarith)] at hm'; linarith

private lemma hyperbola_swap_mem {k : ℕ} {x : Fin 2 → ℝ}
    (hx : x ∈ kAggClosure k hyperbolaCoveringSet) :
    ![x 1, x 0] ∈ kAggClosure k hyperbolaCoveringSet := by
  let swap : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v 1, v 0], invFun := fun v ↦ ![v 1, v 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  have hswap_inv : ∀ v : Fin 2 → ℝ, swap (swap v) = v := fun v ↦ swap.left_inv v
  have hswap_dot : ∀ u v : Fin 2 → ℝ, swap u ⬝ᵥ v = u ⬝ᵥ swap v := fun u v ↦ by
    simp [swap, dotProduct, Fin.sum_univ_two]; ring
  have hswap_hyp : ∀ s : Fin 2 → ℝ, swap s ∈ hyperbolaCoveringSet ↔ s ∈ hyperbolaCoveringSet :=
    fun s ↦ by
      simp only [mem_hyperbolaCoveringSet_iff, swap, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      constructor <;> rintro ⟨hs0, hmul⟩ <;>
        exact ⟨fun i ↦ by fin_cases i; exacts [hs0 1, hs0 0], by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmul ⊢; linarith⟩
  rw [mem_kAggClosure_iff]; rintro C ⟨f, hfbdd, rfl⟩
  let g : Fin k → Fin 2 → ℝ := fun j ↦ swap (f j)
  have himg (j : Fin k) :
      (fun s ↦ g j ⬝ᵥ s) '' hyperbolaCoveringSet =
        (fun s ↦ f j ⬝ᵥ s) '' hyperbolaCoveringSet := by
    ext r; simp only [Set.mem_image, g, hswap_dot]
    exact ⟨fun ⟨s, hs, hrs⟩ ↦ ⟨swap s, (hswap_hyp s).mpr hs, hrs⟩,
      fun ⟨s, hs, hrs⟩ ↦ ⟨swap s, (hswap_hyp s).mpr hs, by rw [hswap_inv]; exact hrs⟩⟩
  have hgbdd : ∀ j, g j ∈ boundedDirections hyperbolaCoveringSet := fun j ↦ by
    rw [mem_boundedDirections_iff, himg j]; exact hfbdd j
  have himg_hull : swap.toLinearMap '' integerHull (kAggPolyhedron hyperbolaCoveringSet g) ⊆
      integerHull (kAggPolyhedron hyperbolaCoveringSet f) := by
    rw [integerHull_def, integerHull_def, LinearMap.image_convexHull]
    refine convexHull_mono ?_
    rintro _ ⟨z, ⟨⟨hz0, hzg⟩, hzint⟩, rfl⟩
    refine ⟨⟨fun i ↦ by fin_cases i; exacts [hz0 1, hz0 0], fun j ↦ ?_⟩, ?_⟩
    · rw [← himg j]; change f j ⬝ᵥ swap z ≤ _; rw [← hswap_dot]; exact hzg j
    · rw [mem_intPoints_iff] at hzint ⊢; intro i; fin_cases i; exacts [hzint 1, hzint 0]
  exact himg_hull ⟨x, mem_kAggClosure_iff.mp hx _ ⟨g, hgbdd, rfl⟩, rfl⟩

/-- For any $k \ge 1$, the $k$-aggregation closure of `hyperbolaCoveringSet` is
$\{x \in \mathbb{R}^2 \mid 1 \le x_0 \land 1 \le x_1\}$. -/
theorem kAggClosure_hyperbolaCoveringSet {k : ℕ} (hk : 1 ≤ k) :
    kAggClosure k hyperbolaCoveringSet = {x : Fin 2 → ℝ | 1 ≤ x 0 ∧ 1 ≤ x 1} := by
  apply Set.Subset.antisymm
  · exact fun _ hx ↦
      ⟨hyperbola_first_coord_ge_one hk hx, hyperbola_first_coord_ge_one hk (hyperbola_swap_mem hx)⟩
  · rintro x ⟨hx0, hx1⟩
    let X : Set (Fin 2 → ℕ) := {z | natVecCast z ∈ hyperbolaCoveringSet}
    have hX : IsUpperSet X := fun _ _ hle hz ↦
      isCoveringSet_hyperbolaCoveringSet.upward_closed hz (natVecCast_mono hle)
    have hpts : hyperbolaCoveringSet ∩ intPoints (Fin 2) = natVecCast '' X := by
      ext y; constructor
      · rintro ⟨hyQ, hyint⟩
        obtain ⟨z, rfl⟩ := mem_intPoints_and_nonneg_iff.mp
          ⟨hyint, isCoveringSet_hyperbolaCoveringSet.subset_nonneg hyQ⟩
        exact ⟨z, hyQ, rfl⟩
      · rintro ⟨z, hzQ, rfl⟩; exact ⟨hzQ, natVecCast_mem_intPoints z⟩
    have h1_mem : (fun _ : Fin 2 ↦ 1) ∈ X := ⟨natVecCast_nonneg _, by simp [natVecCast_apply]⟩
    have hx_hull : x ∈ integerHull hyperbolaCoveringSet := by
      rw [integerHull_def, hpts, ← convexHull_natVecCast_add_nonneg_eq hX]
      refine ⟨natVecCast (fun _ ↦ 1), subset_convexHull ℝ _ ⟨fun _ ↦ 1, h1_mem, rfl⟩,
        x - natVecCast (fun _ ↦ 1), fun i ↦ ?_, add_sub_cancel _ _⟩
      fin_cases i <;> [simpa [natVecCast_apply] using hx0; simpa [natVecCast_apply] using hx1]
    exact integerHull_subset_kAggClosure k isCoveringSet_hyperbolaCoveringSet hx_hull

/-- For every `C ∈ kAggFamily k hyperbolaCoveringSet`, `0 : Fin 1 → ℝ` belongs to
`projFirst 1 _ '' integerHull C`. -/
theorem zero_mem_projFirst_integerHull_of_mem_kAggFamily_hyperbola {k : ℕ}
    {C : Set (Fin 2 → ℝ)} (hC : C ∈ kAggFamily k hyperbolaCoveringSet) :
    (0 : Fin 1 → ℝ) ∈ projFirst 1 (by omega) '' integerHull C := by
  classical
  rcases hC with ⟨f, hfbdd, rfl⟩
  have hf_le : ∀ j, f j ≤ 0 := fun j ↦
    boundedDirections_subset_nonpos_of_isCoveringSet isCoveringSet_hyperbolaCoveringSet
      hyperbolaCoveringSet_nonempty (hfbdd j)
  let bound : Fin k → ℕ := fun j ↦ if f j 1 = 0 then 0 else ⌈(f j 0 + f j 1) / f j 1⌉₊
  let M : ℕ := Finset.univ.sup bound; let z : Fin 2 → ℝ := ![0, (M : ℝ)]
  have hzC : z ∈ kAggPolyhedron hyperbolaCoveringSet f := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [z], fun j ↦ ?_⟩
    have h11 : ![1, 1] ∈ hyperbolaCoveringSet := ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
    rw [show f j ⬝ᵥ z = f j 1 * (M : ℝ) by simp [z, dotProduct, Fin.sum_univ_two]]
    by_cases hj1 : f j 1 = 0
    · rw [hj1, zero_mul]; by_contra hneg; push Not at hneg
      set s := sSup ((fun u ↦ f j ⬝ᵥ u) '' hyperbolaCoveringSet)
      let eps : ℝ := (-s) / (2 * (1 + |f j 0|))
      have heps_pos : 0 < eps := div_pos (neg_pos.mpr hneg) (by positivity)
      have hpt : ![eps, eps⁻¹] ∈ hyperbolaCoveringSet :=
        ⟨fun i ↦ by fin_cases i <;> simp [heps_pos.le, inv_nonneg.mpr heps_pos.le],
          by simp [mul_inv_cancel₀ heps_pos.ne']⟩
      have hle := le_csSup (hfbdd j) ⟨![eps, eps⁻¹], hpt, rfl⟩; dsimp only at hle
      rw [show f j ⬝ᵥ ![eps, eps⁻¹] = f j 0 * eps by simp [dotProduct, Fin.sum_univ_two, hj1]]
        at hle
      have hlt : |f j 0| / (1 + |f j 0|) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hfj0_abs : |f j 0| * eps < -s := by
        have heq : |f j 0| * eps = (-s) / 2 * (|f j 0| / (1 + |f j 0|)) := by
          dsimp only [eps]; field_simp
        rw [heq]; linarith [mul_lt_mul_of_pos_left hlt (by linarith : 0 < (-s) / 2)]
      have hle_abs : -(f j 0 * eps) ≤ |f j 0| * eps := by
        simpa [abs_neg, abs_mul, abs_of_pos heps_pos] using le_abs_self (-(f j 0 * eps))
      linarith
    · have hfj1_neg : f j 1 < 0 := lt_of_le_of_ne (hf_le j 1) hj1
      have hbound_ge : (f j 0 + f j 1) / f j 1 ≤ (M : ℝ) :=
        (show (f j 0 + f j 1) / f j 1 ≤ (bound j : ℝ) by
          simp only [bound, hj1, ↓reduceIte]; exact Nat.le_ceil _).trans
          (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ j)))
      have hmul : f j 1 * (M : ℝ) ≤ f j 0 + f j 1 := by
        simpa [mul_div_cancel₀ _ hfj1_neg.ne] using mul_le_mul_of_nonpos_left hbound_ge hfj1_neg.le
      have h11_le := le_csSup (hfbdd j) ⟨![1, 1], h11, rfl⟩
      have h11_dot : f j ⬝ᵥ ![1, 1] = f j 0 + f j 1 := by simp [dotProduct, Fin.sum_univ_two]
      linarith
  have hzint : z ∈ intPoints (Fin 2) := by
    rw [mem_intPoints_iff]; intro i
    fin_cases i <;> [exact ⟨0, by simp [z]⟩; exact ⟨(M : ℤ), by simp [z]⟩]
  refine ⟨z, inter_intPoints_subset_integerHull _ ⟨hzC, hzint⟩, ?_⟩; ext i; fin_cases i; rfl

/-- Counterexample refuting the unguarded projection lemma on `hyperbolaCoveringSet`: for every
$k \ge 1$, no covering set $Q' \subseteq \mathbb{R}^1_+$ satisfies both
$\mathrm{proj}_{[1]} \mathcal{A}_k(Q) = \mathcal{A}_k(Q')$ and the lifting property for
$\mathcal{C}_k(Q')$. -/
theorem erratum_lemma7_counterexample {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ Q' : Set (Fin 1 → ℝ),
      IsCoveringSet Q' ∧
      projFirst 1 (by omega) '' kAggClosure k hyperbolaCoveringSet = kAggClosure k Q' ∧
      ∀ C' ∈ kAggFamily k Q',
        ∃ C ∈ kAggFamily k hyperbolaCoveringSet,
          projFirst 1 (by omega) '' integerHull C = integerHull C' := by
  rintro ⟨Q', hQ', hproj, hlift⟩
  have hclosure_eq : kAggClosure k Q' = {y : Fin 1 → ℝ | 1 ≤ y 0} := by
    rw [← hproj, kAggClosure_hyperbolaCoveringSet hk]; ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, ⟨hx0, _⟩, hxy⟩ ↦ hxy ▸ hx0, fun hy0 ↦ ⟨![y 0, 1], ⟨hy0, le_rfl⟩, ?_⟩⟩
    ext i; fin_cases i; rfl
  have hQ'ne : Q'.Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0_mem : (0 : Fin 1 → ℝ) ∈ kAggClosure k Q' := by
      rw [mem_kAggClosure_iff]; rintro C ⟨f', -, rfl⟩
      refine inter_intPoints_subset_integerHull _ ⟨⟨le_rfl, fun j ↦ ?_⟩, zero_mem_intPoints⟩
      have himg : (fun s ↦ f' j ⬝ᵥ s) '' Q' = ∅ := by rw [hne, Set.image_empty]
      rw [himg, Real.sSup_empty, dotProduct_zero]
    rw [hclosure_eq] at h0_mem
    have hbad : (1 : ℝ) ≤ (0 : Fin 1 → ℝ) 0 := h0_mem; simp at hbad; linarith
  have h0_notMem : (0 : Fin 1 → ℝ) ∉ Q' := fun h0Q' ↦ by
    have h0_cl := integerHull_subset_kAggClosure k hQ'
      (inter_intPoints_subset_integerHull Q' ⟨h0Q', zero_mem_intPoints⟩)
    rw [hclosure_eq] at h0_cl
    have hbad : (1 : ℝ) ≤ (0 : Fin 1 → ℝ) 0 := h0_cl; simp at hbad; linarith
  obtain ⟨Ω, -, hQ'eq⟩ := isCoveringSet_iff.mp hQ'
  have h0_viol : ∃ p ∈ Ω, ¬ p.2 ≤ p.1 ⬝ᵥ (0 : Fin 1 → ℝ) := by
    by_contra hall; push Not at hall; exact h0_notMem (hQ'eq.symm ▸ ⟨le_rfl, hall⟩)
  obtain ⟨p, hpΩ, hp_viol⟩ := h0_viol; rw [dotProduct_zero, not_le] at hp_viol
  have hbdd : -p.1 ∈ boundedDirections Q' := ⟨-p.2, by
    rintro _ ⟨y, hyQ', rfl⟩; dsimp only; rw [neg_dotProduct, neg_le_neg_iff]
    exact (hQ'eq ▸ hyQ').2 p hpΩ⟩
  have hsup_lt : sSup ((fun s ↦ (-p.1) ⬝ᵥ s) '' Q') < 0 := by
    obtain ⟨y₀, hy₀⟩ := hQ'ne
    have hle : sSup ((fun s ↦ (-p.1) ⬝ᵥ s) '' Q') ≤ -p.2 :=
      csSup_le ⟨(-p.1) ⬝ᵥ y₀, y₀, hy₀, rfl⟩ fun _ ⟨y, hyQ', hy_eq⟩ ↦ by
        dsimp only at hy_eq; rw [← hy_eq, neg_dotProduct, neg_le_neg_iff]
        exact (hQ'eq ▸ hyQ').2 p hpΩ
    linarith
  let C' : Set (Fin 1 → ℝ) := kAggPolyhedron Q' (fun _ : Fin k ↦ -p.1)
  have h0_notMem_hull : (0 : Fin 1 → ℝ) ∉ integerHull C' := fun h0_hull ↦ by
    have h0j := (integerHull_subset_of_convex (convex_kAggPolyhedron Q' _) h0_hull).2 ⟨0, hk⟩
    rw [dotProduct_zero] at h0j; linarith
  obtain ⟨C, hC, hCeq⟩ := hlift C' ⟨fun _ : Fin k ↦ -p.1, fun _ ↦ hbdd, rfl⟩
  exact h0_notMem_hull (hCeq ▸ zero_mem_projFirst_integerHull_of_mem_kAggFamily_hyperbola hC)

private lemma sum_fin_eq_sum_castLE {n t : ℕ} (ht : t ≤ n) {g : Fin n → ℝ}
    (hg : ∀ j : Fin n, t ≤ j.1 → g j = 0) :
    ∑ j : Fin n, g j = ∑ c : Fin t, g (Fin.castLE ht c) := by
  let f : Fin t → Fin n := Fin.castLE ht
  have himg : ∑ c : Fin t, g (f c) = ∑ j ∈ Finset.univ.image f, g j :=
    (Finset.sum_image fun _ _ _ _ hab ↦ Fin.castLE_injective ht hab).symm
  rw [himg]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  exact hg j (Nat.le_of_not_lt fun hlt ↦
    hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))

private def padZero (n t : ℕ) (y : Fin t → ℝ) : Fin n → ℝ :=
  fun j ↦ if h : j.1 < t then y ⟨j.1, h⟩ else 0

private lemma padZero_dotProduct {n t : ℕ} (ht : t ≤ n) (y : Fin t → ℝ) (x : Fin n → ℝ) :
    padZero n t y ⬝ᵥ x = y ⬝ᵥ projFirst t ht x := by
  have hg : ∀ j : Fin n, t ≤ j.1 → padZero n t y j * x j = 0 := fun j hj ↦ by
    simp [padZero, Nat.not_lt_of_ge hj]
  rw [dotProduct, sum_fin_eq_sum_castLE ht hg]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [padZero, c.2]

private def liftVec (n t : ℕ) (y : Fin t → ℝ) (z : ℝ) : Fin n → ℝ :=
  fun j ↦ if h : j.1 < t then y ⟨j.1, h⟩ else z

private lemma projFirst_liftVec {n t : ℕ} (ht : t ≤ n) (y : Fin t → ℝ) (z : ℝ) :
    projFirst t ht (liftVec n t y z) = y := by ext c; simp [liftVec, c.2]

private lemma liftVec_nonneg (n t : ℕ) {y : Fin t → ℝ} (hy : 0 ≤ y) {z : ℝ}
    (hz : 0 ≤ z) : 0 ≤ liftVec n t y z := fun j ↦ by
  dsimp only [liftVec]; split_ifs with h <;> [exact hy ⟨j.1, h⟩; exact hz]

private def liftAffine (n t : ℕ) (z : ℝ) : (Fin t → ℝ) →ᵃ[ℝ] (Fin n → ℝ) where
  toFun y := liftVec n t y z
  linear :=
    { toFun := padZero n t
      map_add' := fun u v ↦ funext fun j ↦ by
        simp only [Pi.add_apply, padZero]; split_ifs <;> simp
      map_smul' := fun r u ↦ funext fun j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, padZero]; split_ifs <;> simp }
  map_vadd' y v := funext fun j ↦ by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, liftVec, padZero]
    split_ifs <;> simp

private lemma sum_filter_equiv {m : ℕ} (I₀ : Finset (Fin m)) (e : Fin I₀.card ≃ I₀)
    (g : Fin m → ℝ) :
    ∑ i ∈ Finset.univ.filter (· ∈ I₀), g i = ∑ r : Fin I₀.card, g (e r).1 := by
  have heq : Finset.univ.filter (· ∈ I₀) = I₀ := by ext i; simp
  rw [heq, ← Finset.sum_coe_sort I₀ g]
  exact (Equiv.sum_comp e fun i : I₀ ↦ g i.1).symm

/-- **Repaired projection lemma for covering polyhedra**: for any nonempty covering polyhedron
`Q ⊆ Fin n → ℝ`, `k : ℕ`, and `t ≤ n`, the projection `Q' := projFirst t ht '' Q` is a nonempty
covering polyhedron satisfying both `projFirst t ht '' kAggClosure k Q = kAggClosure k Q'` and the
lifting property for every `C' ∈ kAggFamily k Q'`. -/
theorem exists_coveringPolyhedron_projFirst_kAggClosure {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringPolyhedron Q) (hne : Q.Nonempty) (k t : ℕ) (ht : t ≤ n) :
    IsCoveringPolyhedron (projFirst t ht '' Q) ∧
      (projFirst t ht '' Q).Nonempty ∧
      projFirst t ht '' kAggClosure k Q = kAggClosure k (projFirst t ht '' Q) ∧
      ∀ C' ∈ kAggFamily k (projFirst t ht '' Q),
        ∃ C ∈ kAggFamily k Q, projFirst t ht '' integerHull C = integerHull C' := by
  classical
  rcases hQ with ⟨m, M, d, hM, hd, rfl⟩
  set Q : Set (Fin n → ℝ) := {x | 0 ≤ x ∧ d ≤ M *ᵥ x}
  set Q' : Set (Fin t → ℝ) := projFirst t ht '' Q
  let I₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ ∀ j : Fin n, t ≤ j.1 → M i j = 0
  let m' : ℕ := I₀.card; let e : Fin m' ≃ I₀ := I₀.equivFin.symm
  let M' : Matrix (Fin m') (Fin t) ℝ := Matrix.of fun r c ↦ M (e r).1 (Fin.castLE ht c)
  let d' : Fin m' → ℝ := fun r ↦ d (e r).1
  have hM' : ∀ r c, 0 ≤ M' r c := fun r c ↦ hM (e r).1 (Fin.castLE ht c)
  have hd' : ∀ r, 0 ≤ d' r := fun r ↦ hd (e r).1
  let rowBound : Fin m → ℕ := fun i ↦
    if h : ∃ j : Fin n, t ≤ j.1 ∧ 0 < M i j then ⌈d i / M i (Classical.choose h)⌉₊ else 0
  let N₀ : ℕ := Finset.univ.sup rowBound
  have hrow_I₀ : ∀ i ∈ I₀, ∀ (y : Fin t → ℝ) (z : ℝ),
      (M *ᵥ liftVec n t y z) i = (fun c : Fin t ↦ M i (Fin.castLE ht c)) ⬝ᵥ y := fun i hi y z ↦ by
    have hg : ∀ j : Fin n, t ≤ j.1 → M i j * liftVec n t y z j = 0 := fun j hj ↦ by
      rw [(Finset.mem_filter.mp hi).2 j hj, zero_mul]
    change ∑ j : Fin n, M i j * liftVec n t y z j = _
    rw [sum_fin_eq_sum_castLE ht hg]; exact Finset.sum_congr rfl fun c _ ↦ by simp [liftVec, c.2]
  have hrow_I₁ : ∀ i ∉ I₀, ∀ {y : Fin t → ℝ}, 0 ≤ y →
      d i ≤ (M *ᵥ liftVec n t y (N₀ : ℝ)) i := fun i hi y hy0 ↦ by
    have hex : ∃ j : Fin n, t ≤ j.1 ∧ 0 < M i j := by
      by_contra hno; push Not at hno
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j hj ↦
        le_antisymm (hno j hj) (hM i j)⟩)
    let j₀ := Classical.choose hex; have hj₀ : t ≤ j₀.1 ∧ 0 < M i j₀ := Classical.choose_spec hex
    have hbound : ⌈d i / M i j₀⌉₊ ≤ N₀ :=
      (by dsimp only [rowBound]; split_ifs; rfl : rowBound i = ⌈d i / M i j₀⌉₊).symm ▸
        Finset.le_sup (Finset.mem_univ i)
    have hmul : d i ≤ M i j₀ * (N₀ : ℝ) := by
      have := (div_le_iff₀ hj₀.2).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hbound)); linarith
    have hval : liftVec n t y (N₀ : ℝ) j₀ = (N₀ : ℝ) := by simp [liftVec, Nat.not_lt_of_ge hj₀.1]
    refine hmul.trans ?_; conv_lhs => rw [← hval]
    exact Finset.single_le_sum (f := fun j : Fin n ↦ M i j * liftVec n t y (N₀ : ℝ) j)
      (fun j _ ↦ mul_nonneg (hM i j) (liftVec_nonneg n t hy0 (Nat.cast_nonneg N₀) j))
      (Finset.mem_univ j₀)
  have hQ'_eq : Q' = {y : Fin t → ℝ | 0 ≤ y ∧ d' ≤ M' *ᵥ y} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hxQ, rfl⟩; refine ⟨fun c ↦ hxQ.1 (Fin.castLE ht c), fun r ↦ ?_⟩
      have hg : ∀ j : Fin n, t ≤ j.1 → M (e r).1 j * x j = 0 := fun j hj ↦ by
        rw [(Finset.mem_filter.mp (e r).2).2 j hj, zero_mul]
      have hrow : (M *ᵥ x) (e r).1 = (M' *ᵥ projFirst t ht x) r := by
        change ∑ j : Fin n, M (e r).1 j * x j = ∑ c : Fin t, M' r c * projFirst t ht x c
        rw [sum_fin_eq_sum_castLE ht hg]; exact Finset.sum_congr rfl fun c _ ↦ by simp [M']
      rw [← hrow]; exact hxQ.2 (e r).1
    · rintro y ⟨hy0, hyM'⟩
      refine ⟨liftVec n t y (N₀ : ℝ), ⟨liftVec_nonneg n t hy0 (Nat.cast_nonneg N₀), fun i ↦ ?_⟩,
        projFirst_liftVec ht y (N₀ : ℝ)⟩
      by_cases hi : i ∈ I₀
      · have hr_eq : (M *ᵥ liftVec n t y (N₀ : ℝ)) i = (M' *ᵥ y) (e.symm ⟨i, hi⟩) := by
          rw [hrow_I₀ i hi y (N₀ : ℝ)]; exact Finset.sum_congr rfl fun c _ ↦ by simp [M']
        rw [hr_eq]; simpa [d'] using hyM' (e.symm ⟨i, hi⟩)
      · exact hrow_I₁ i hi hy0
  have hQ'poly : IsCoveringPolyhedron Q' := ⟨m', M', d', hM', hd', hQ'_eq⟩
  have hQ'ne : Q'.Nonempty := hne.image (projFirst t ht)
  have hlift : ∀ C' ∈ kAggFamily k Q',
      ∃ C ∈ kAggFamily k Q, projFirst t ht '' integerHull C = integerHull C' := by
    rintro C' ⟨f', hf'bdd, rfl⟩; let f : Fin k → Fin n → ℝ := fun j ↦ padZero n t (f' j)
    have himg (j : Fin k) : (fun s ↦ f j ⬝ᵥ s) '' Q = (fun s' ↦ f' j ⬝ᵥ s') '' Q' := by
      ext r; simp only [Set.mem_image, f, padZero_dotProduct ht]
      exact ⟨fun ⟨s, hsQ, hrs⟩ ↦ ⟨projFirst t ht s, ⟨s, hsQ, rfl⟩, hrs⟩,
        fun ⟨_, ⟨s, hsQ, rfl⟩, hrs⟩ ↦ ⟨s, hsQ, hrs⟩⟩
    have hfbdd : ∀ j, f j ∈ boundedDirections Q := fun j ↦ by
      rw [mem_boundedDirections_iff, himg j]; exact hf'bdd j
    have hCpoly : IsCoveringPolyhedron (kAggPolyhedron Q f) :=
      (isCoveringPolyhedron_of_mem_kAggFamily ⟨Set.range fun i ↦ (M i, d i),
        fun _ ⟨i, h⟩ ↦ h ▸ ⟨fun j ↦ hM i j, hd i⟩, by ext x; simp [Q, Pi.le_def, Matrix.mulVec]⟩
        hne ⟨f, hfbdd, rfl⟩).1
    have hC_proj : projFirst t ht '' kAggPolyhedron Q f = kAggPolyhedron Q' f' := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hxC, rfl⟩; refine ⟨fun c ↦ hxC.1 (Fin.castLE ht c), fun j ↦ ?_⟩
        rw [← himg j, ← padZero_dotProduct ht (f' j) x]; exact hxC.2 j
      · rintro y ⟨hy0, hyf'⟩
        refine ⟨liftVec n t y 0, ⟨liftVec_nonneg n t hy0 le_rfl, fun j ↦ ?_⟩,
          projFirst_liftVec ht y 0⟩
        rw [himg j]; dsimp only [f]; rw [padZero_dotProduct ht, projFirst_liftVec]; exact hyf' j
    refine ⟨kAggPolyhedron Q f, ⟨f, hfbdd, rfl⟩, ?_⟩
    rw [projFirst_image_integerHull_of_isCoveringSet t ht hCpoly.isCoveringSet, hC_proj]
  refine ⟨hQ'poly, hQ'ne, Set.Subset.antisymm ?_ fun x' hx' ↦ ?_, hlift⟩
  · rintro _ ⟨x, hx, rfl⟩; rw [mem_kAggClosure_iff]; intro C' hC'
    obtain ⟨C, hC, hCeq⟩ := hlift C' hC'
    rw [← hCeq]; exact ⟨x, mem_kAggClosure_iff.mp hx C hC, rfl⟩
  · have hx'eq : x' ∈ polyhedralKAggClosure k M' d' := by
      have hQ'ne' : {y : Fin t → ℝ | 0 ≤ y ∧ d' ≤ M' *ᵥ y}.Nonempty := hQ'_eq ▸ hQ'ne
      rw [← kAggClosure_eq_polyhedralKAggClosure k hM' hd' hQ'ne', ← hQ'_eq]; exact hx'
    refine ⟨liftVec n t x' (N₀ : ℝ), ?_, projFirst_liftVec ht x' (N₀ : ℝ)⟩
    rw [kAggClosure_eq_polyhedralKAggClosure k hM hd hne, mem_polyhedralKAggClosure_iff]
    intro lam hlam; let lam' : Fin k → Fin m' → ℝ := fun j r ↦ lam j (e r).1
    have hx'_hull := mem_polyhedralKAggClosure_iff.mp hx'eq lam' fun j r ↦ hlam j (e r).1
    let P_lam : Set (Fin n → ℝ) := {y | 0 ≤ y ∧ ∀ j, lam j ⬝ᵥ d ≤ (lam j ᵥ* M) ⬝ᵥ y}
    let P'_lam : Set (Fin t → ℝ) := {y' | 0 ≤ y' ∧ ∀ j, lam' j ⬝ᵥ d' ≤ (lam' j ᵥ* M') ⬝ᵥ y'}
    have himg_sub : liftAffine n t (N₀ : ℝ) '' (P'_lam ∩ intPoints (Fin t)) ⊆
        P_lam ∩ intPoints (Fin n) := by
      rintro _ ⟨z', ⟨hz'P, hz'int⟩, rfl⟩
      change liftVec n t z' (N₀ : ℝ) ∈ P_lam ∩ intPoints (Fin n)
      refine ⟨⟨liftVec_nonneg n t hz'P.1 (Nat.cast_nonneg N₀), fun j ↦ ?_⟩, ?_⟩
      · rw [← Matrix.dotProduct_mulVec]
        change ∑ i : Fin m, lam j i * d i ≤
          ∑ i : Fin m, lam j i * (M *ᵥ liftVec n t z' (N₀ : ℝ)) i
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I₀) (fun i ↦ lam j i * d i),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I₀)
            (fun i ↦ lam j i * (M *ᵥ liftVec n t z' (N₀ : ℝ)) i)]
        refine add_le_add ?_ ?_
        · have hI₀_lhs : ∑ i ∈ Finset.univ.filter (· ∈ I₀), lam j i * d i = lam' j ⬝ᵥ d' :=
            sum_filter_equiv I₀ e (fun i ↦ lam j i * d i)
          have hI₀_rhs : ∑ i ∈ Finset.univ.filter (· ∈ I₀),
              lam j i * (M *ᵥ liftVec n t z' (N₀ : ℝ)) i = (lam' j ᵥ* M') ⬝ᵥ z' := by
            rw [← Matrix.dotProduct_mulVec, sum_filter_equiv I₀ e]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            change lam' j r * (M *ᵥ liftVec n t z' (N₀ : ℝ)) (e r).1 = lam' j r * (M' *ᵥ z') r
            congr 1; rw [hrow_I₀ (e r).1 (e r).2 z' (N₀ : ℝ)]
            exact Finset.sum_congr rfl fun c _ ↦ by simp [M']
          rw [hI₀_lhs, hI₀_rhs]; exact hz'P.2 j
        · exact Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hrow_I₁ i (Finset.mem_filter.mp hi).2 hz'P.1) (hlam j i)
      · rw [mem_intPoints_iff] at hz'int ⊢; intro j; dsimp only [liftVec]
        split_ifs with hj <;> [exact hz'int ⟨j.1, hj⟩; exact ⟨(N₀ : ℤ), by simp⟩]
    exact convexHull_mono himg_sub (by
      rw [← AffineMap.image_convexHull]; exact ⟨x', hx'_hull, rfl⟩)

end ProjectionAndHyperbola

end Papers.arxiv_1911_12943
