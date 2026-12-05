module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Dubrovin, "Topological linear
   spaces of formal linear sums and continuous linear operators", arXiv:1907.00404 (v1),
   https://arxiv.org/abs/1907.00404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_00404.Filters
public import Papers.arxiv_1907_00404.Spaces
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Constructions

/-!
# Filter Sums and Matrix Notations

Formalization of Section 6 (`𝔊`-sums: `FilterHasSum`, `FilterSummable`, `filterSum`, Tychonoff
equivalence, `Theorem sum`) and Section 7 (matrix rows/columns, Kronecker vectors, `*`-twisted
unit and partial multiplication `matMul`, finite ring isomorphism `StarMatrix`, infinite
non-associativity counterexample via `IdStar ℕ`, `Proposition dist`, and coordinate expansions)
from Nikolay Dubrovin, `arXiv:1907.00404v1`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_00404

open Filter TopologicalSpace
open scoped Topology

/-! ### Section 6: Topological sums and `𝔊`-sums -/

/-- In any topological additive group, a summable family tends to `0` along `Filter.cofinite`. -/
theorem hasSum_tendsto_cofinite_zero {I X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {x : I → X} {a : X} (hx : HasSum x a) :
    Filter.Tendsto x Filter.cofinite (𝓝 0) := hx.summable.tendsto_cofinite_zero

/-- Continuous additive monoid homomorphisms preserve topological sums. -/
theorem hasSum_map_addMonoidHom {I X Y : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [AddCommMonoid Y] [TopologicalSpace Y] {x : I → X} {a : X} (φ : X →+ Y) (hφ : Continuous φ)
    (hx : HasSum x a) : HasSum (fun i ↦ φ (x i)) (φ a) := hx.map φ hφ

/-- Definition `deff`: `f` is a `𝔊`-sum of `h : J → G → K` if `j ↦ h j g` has finite support
and sums to `f g` at each `g : G`, and `⋂ j : J, zeroSet (h j) ∈ 𝔊`. -/
def FilterHasSum {J G K : Type*} [AddCommMonoid K] (𝔊 : Filter G) (h : J → G → K)
    (f : G → K) : Prop :=
  (∀ g : G, (Function.support (fun j ↦ h j g)).Finite ∧ f g = ∑ᶠ j : J, h j g) ∧
    (⋂ j : J, zeroSet (h j)) ∈ 𝔊

theorem filterHasSum_def {J G K : Type*} [AddCommMonoid K] :
    (FilterHasSum : Filter G → (J → G → K) → (G → K) → Prop) = fun 𝔊 h f ↦
      (∀ g : G, (Function.support (fun j ↦ h j g)).Finite ∧ f g = ∑ᶠ j : J, h j g) ∧
        (⋂ j : J, zeroSet (h j)) ∈ 𝔊 := by rfl
@[simp] theorem filterHasSum_iff {J G K : Type*} [AddCommMonoid K] {𝔊 : Filter G}
    {h : J → G → K} {f : G → K} :
    FilterHasSum 𝔊 h f ↔
      (∀ g : G, (Function.support (fun j ↦ h j g)).Finite ∧ f g = ∑ᶠ j : J, h j g) ∧
        (⋂ j : J, zeroSet (h j)) ∈ 𝔊 := Iff.rfl

private theorem iInter_zeroSet_subset_of_filterHasSum {J G K : Type*} [AddCommMonoid K]
    {𝔊 : Filter G} {h : J → G → K} {f : G → K} (hh : FilterHasSum 𝔊 h f) :
    (⋂ j : J, zeroSet (h j)) ⊆ zeroSet f := fun g hg ↦ by
  rw [mem_zeroSet_iff, (hh.1 g).2,
    show (fun j : J ↦ h j g) = fun _ ↦ 0 from
      funext fun j ↦ mem_zeroSet_iff.mp (Set.mem_iInter.mp hg j), finsum_zero]

/-- If `FilterHasSum 𝔊 h f`, then `zeroSet f ∈ 𝔊`. -/
theorem FilterHasSum.zeroSet_mem {J G K : Type*} [AddCommMonoid K] {𝔊 : Filter G}
    {h : J → G → K} {f : G → K} (hh : FilterHasSum 𝔊 h f) : zeroSet f ∈ 𝔊 :=
  Filter.mem_of_superset hh.2 (iInter_zeroSet_subset_of_filterHasSum hh)
/-- If `FilterHasSum 𝔊 h f`, then every term `h j` satisfies `zeroSet (h j) ∈ 𝔊`. -/
theorem FilterHasSum.zeroSet_mem_term {J G K : Type*} [AddCommMonoid K] {𝔊 : Filter G}
    {h : J → G → K} {f : G → K} (hh : FilterHasSum 𝔊 h f) (j : J) : zeroSet (h j) ∈ 𝔊 :=
  Filter.mem_of_superset hh.2 (Set.iInter_subset (fun i ↦ zeroSet (h i)) j)
/-- Uniqueness of the `𝔊`-sum of a family `h`. -/
theorem FilterHasSum.unique {J G K : Type*} [AddCommMonoid K] {𝔊 : Filter G}
    {h : J → G → K} {f₁ f₂ : G → K} (h₁ : FilterHasSum 𝔊 h f₁) (h₂ : FilterHasSum 𝔊 h f₂) :
    f₁ = f₂ := by ext g; rw [(h₁.1 g).2, (h₂.1 g).2]

/-- A family `h : J → G → K` is `𝔊`-summable if it admits a `𝔊`-sum. -/
def FilterSummable {J G K : Type*} [AddCommMonoid K] (𝔊 : Filter G) (h : J → G → K) : Prop :=
  ∃ f : G → K, FilterHasSum 𝔊 h f
theorem filterSummable_def {J G K : Type*} [AddCommMonoid K] :
    (FilterSummable : Filter G → (J → G → K) → Prop) =
      fun 𝔊 h ↦ ∃ f : G → K, FilterHasSum 𝔊 h f := by rfl
@[simp] theorem filterSummable_iff {J G K : Type*} [AddCommMonoid K] {𝔊 : Filter G}
    {h : J → G → K} : FilterSummable 𝔊 h ↔ ∃ f : G → K, FilterHasSum 𝔊 h f := Iff.rfl

/-- The `𝔊`-sum of a `𝔊`-summable family (and `0` otherwise). -/
noncomputable def filterSum {J G K : Type*} [AddCommMonoid K] (𝔊 : Filter G)
    (h : J → G → K) : G → K :=
  let _ := Classical.propDecidable
  if FilterSummable 𝔊 h then fun g ↦ ∑ᶠ j : J, h j g else 0
theorem filterSum_eq_ite {J G K : Type*} [AddCommMonoid K] (𝔊 : Filter G) (h : J → G → K)
    [Decidable (FilterSummable 𝔊 h)] :
    filterSum 𝔊 h = if FilterSummable 𝔊 h then fun g ↦ ∑ᶠ j : J, h j g else 0 := by
  rw [filterSum]; split_ifs <;> rfl
theorem filterSum_apply {J G K : Type*} [AddCommMonoid K] {𝔊 : Filter G}
    {h : J → G → K} (hs : FilterSummable 𝔊 h) (g : G) :
    filterSum 𝔊 h g = ∑ᶠ j : J, h j g := by rw [filterSum]; split_ifs; rfl
/-- If `h` is not `𝔊`-summable, then `filterSum 𝔊 h = 0`. -/
theorem filterSum_eq_zero_of_not_filterSummable {J G K : Type*} [AddCommMonoid K]
    {𝔊 : Filter G} {h : J → G → K} (hns : ¬ FilterSummable 𝔊 h) : filterSum 𝔊 h = 0 := by
  rw [filterSum]; split_ifs; rfl
/-- A `𝔊`-summable family has `filterSum 𝔊 h` as its `𝔊`-sum. -/
theorem FilterSummable.filterHasSum {J G K : Type*} [AddCommMonoid K] {𝔊 : Filter G}
    {h : J → G → K} (hs : FilterSummable 𝔊 h) : FilterHasSum 𝔊 h (filterSum 𝔊 h) := by
  rcases hs with ⟨f, hf⟩
  rwa [show filterSum 𝔊 h = f from by ext g; rw [filterSum_apply ⟨f, hf⟩ g, (hf.1 g).2]]
/-- If `FilterHasSum 𝔊 h f`, then `filterSum 𝔊 h = f`. -/
theorem FilterHasSum.filterSum_eq {J G K : Type*} [AddCommMonoid K] {𝔊 : Filter G}
    {h : J → G → K} {f : G → K} (hh : FilterHasSum 𝔊 h f) : filterSum 𝔊 h = f :=
  (FilterSummable.filterHasSum ⟨f, hh⟩).unique hh

/-- Condition 1) of Definition `deff` is equivalent to `HasSum h f` in `G → K` with
`Pi.topologicalSpace` when `K` is discrete. -/
theorem filterHasSum_condition1_iff_hasSum_pi {J G K : Type*} [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {h : J → G → K} {f : G → K} :
    (∀ g : G, (Function.support (fun j ↦ h j g)).Finite ∧ f g = ∑ᶠ j : J, h j g) ↔
      HasSum h f := by
  rw [Pi.hasSum]
  refine forall_congr' fun g ↦ ⟨fun ⟨hfin, hfg⟩ ↦ ?_, fun hg ↦ ?_⟩
  · rw [hfg, finsum_eq_sum _ hfin]
    exact hasSum_sum_of_ne_finset_zero fun j hj ↦ by
      by_contra hne; exact hj (hfin.mem_toFinset.mpr hne)
  · have hfin := hg.summable.hasFiniteSupport_of_discreteTopology
    exact ⟨hfin, by rw [← hg.tsum_eq, tsum_eq_finsum hfin]⟩

private theorem functSpace_sum_apply {J G K : Type*} [Ring K] {𝔊 : Filter G}
    (s : Finset J) (h : J → FunctSpace G K 𝔊) (g : G) :
    (∑ j ∈ s, h j) g = ∑ j ∈ s, h j g :=
  map_sum ({ toFun := fun f ↦ f g, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    FunctSpace G K 𝔊 →+ K) h s

/-- Theorem `sum`, part 1: `FilterHasSum 𝔊 h f` yields `HasSum` in `FunctSpace G K 𝔊`. -/
theorem FilterHasSum.hasSum_functSpace {J G K : Type*} [Ring K] {𝔊 : Filter G}
    {h : J → G → K} {f : G → K} (hh : FilterHasSum 𝔊 h f) :
    HasSum (fun j : J ↦ (⟨h j, hh.zeroSet_mem_term j⟩ : FunctSpace G K 𝔊))
      ⟨f, hh.zeroSet_mem⟩ := by
  classical
  let hF : J → FunctSpace G K 𝔊 := fun j ↦ ⟨h j, hh.zeroSet_mem_term j⟩
  let fF : FunctSpace G K 𝔊 := ⟨f, hh.zeroSet_mem⟩
  have h0 : Filter.Tendsto (fun s : Finset J ↦ fF - ∑ j ∈ s, hF j) Filter.atTop (𝓝 0) := by
    rw [nhds_zero_hasBasis_functSpace.tendsto_right_iff]; intro A' hA'
    have hS : (A' ∪ ⋂ j : J, zeroSet (h j))ᶜ.Finite := mem_filterPerp_iff.mp hA' _ hh.2
    refine Filter.eventually_atTop.mpr
      ⟨hS.toFinset.biUnion fun g ↦ (hh.1 g).1.toFinset, fun J' hJ' ↦
        mem_uSubspace_iff.mpr fun g hgA' ↦ ?_⟩
    rw [mem_zeroSet_iff, FunctSpace.sub_apply, FunctSpace.coe_mk, functSpace_sum_apply]
    by_cases hgA : g ∈ ⋂ j : J, zeroSet (h j)
    · have hfg : f g = 0 := mem_zeroSet_iff.mp (iInter_zeroSet_subset_of_filterHasSum hh hgA)
      rw [Set.mem_iInter] at hgA; simp [hF, fun j ↦ mem_zeroSet_iff.mp (hgA j), hfg]
    · have hgS : g ∈ hS.toFinset := hS.mem_toFinset.mpr
        (by simp only [Set.mem_compl_iff, Set.mem_union, not_or]; exact ⟨hgA', hgA⟩)
      have hsupp : Function.support (fun j ↦ h j g) ⊆ ↑J' := fun j hj ↦
        hJ' (Finset.mem_biUnion.mpr ⟨g, hgS, (hh.1 g).1.mem_toFinset.mpr hj⟩)
      have hsum_eq : ∑ j ∈ J', hF j g = ∑ᶠ j : J, h j g := by
        simpa [hF] using (finsum_eq_sum_of_support_subset (fun j ↦ h j g) hsupp).symm
      rw [hsum_eq, ← (hh.1 g).2, sub_self]
  exact (by simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := fF)).sub h0 :
    Filter.Tendsto (fun s : Finset J ↦ ∑ j ∈ s, hF j) Filter.atTop (𝓝 fF))

/-- Bundled-domain form of Theorem `sum`, part 1 for `h : J → FunctSpace G K 𝔊`. -/
theorem hasSum_functSpace_of_filterHasSum {J G K : Type*} [Ring K] {𝔊 : Filter G}
    {h : J → FunctSpace G K 𝔊} {f : FunctSpace G K 𝔊}
    (hh : FilterHasSum 𝔊 (fun j ↦ (h j : G → K)) (f : G → K)) : HasSum h f := by
  have hfun : (fun j : J ↦ (⟨(h j : G → K), hh.zeroSet_mem_term j⟩ : FunctSpace G K 𝔊)) = h :=
    funext fun j ↦ FunctSpace.ext fun _ ↦ rfl
  have hf : (⟨(f : G → K), hh.zeroSet_mem⟩ : FunctSpace G K 𝔊) = f := FunctSpace.ext fun _ ↦ rfl
  simpa only [hfun, hf] using hh.hasSum_functSpace

/-- Theorem `sum`, part 2: when `𝔊` is balanced, any `HasSum` in `FunctSpace G K 𝔊` is a
`𝔊`-sum. -/
theorem hasSum_functSpace_implies_filterHasSum {J G K : Type*} [Ring K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) {h : J → FunctSpace G K 𝔊} {f : FunctSpace G K 𝔊}
    (hh : HasSum h f) : FilterHasSum 𝔊 (fun j ↦ (h j : G → K)) (f : G → K) := by
  classical
  have hlim0 := hasSum_tendsto_cofinite_zero hh
  refine ⟨fun g ↦ ?_, ?_⟩
  · have hA' : ({g}ᶜ : Set G) ∈ filterPerp 𝔊 := filterPerp_le_cofinite 𝔊
      (by simp only [Filter.mem_cofinite, _root_.compl_compl, Set.finite_singleton])
    have hnhds : (uSubspace (K := K) (𝔊 := 𝔊) ({g}ᶜ : Set G) : Set (FunctSpace G K 𝔊)) ∈
        𝓝 (0 : FunctSpace G K 𝔊) := mem_nhds_zero_functSpace_iff.mpr ⟨{g}ᶜ, hA', Set.Subset.rfl⟩
    have hfin : (Function.support (fun j ↦ (h j : G → K) g)).Finite :=
      (Filter.mem_cofinite.mp (hlim0 hnhds)).subset fun j hj ↦ by
        simpa [SetLike.mem_coe, mem_uSubspace_iff, mem_zeroSet_iff] using hj
    have hh_tend : Filter.Tendsto (fun s : Finset J ↦ ∑ j ∈ s, h j) Filter.atTop (𝓝 f) := hh
    obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp
      ((by simpa [sub_self] using hh_tend.sub (tendsto_const_nhds (x := f)) :
        Filter.Tendsto (fun s : Finset J ↦ ∑ j ∈ s, h j - f) Filter.atTop (𝓝 0)) hnhds)
    let J' : Finset J := hfin.toFinset ∪ J₁
    have hfg : (∑ j ∈ J', h j) g = f g := sub_eq_zero.mp <| by
      simpa [FunctSpace.sub_apply] using
        mem_zeroSet_iff.mp ((mem_uSubspace_iff.mp (hJ₁ J' Finset.subset_union_right)) (by simp))
    refine ⟨hfin, ?_⟩
    rw [finsum_eq_sum_of_support_subset _ fun j hj ↦
      Finset.mem_coe.mpr (Finset.mem_union_left J₁ (hfin.mem_toFinset.mpr hj)),
      ← functSpace_sum_apply J' h g, hfg]
  · suffices hmem : (⋂ j : J, zeroSet (h j : G → K)) ∈ filterPerp (filterPerp 𝔊) by
      rwa [isBalanced_iff.mp h𝔊] at hmem
    rw [mem_filterPerp_iff]; intro A' hA'
    have hnhds : (uSubspace (K := K) (𝔊 := 𝔊) A' : Set (FunctSpace G K 𝔊)) ∈
        𝓝 (0 : FunctSpace G K 𝔊) := mem_nhds_zero_functSpace_iff.mpr ⟨A', hA', Set.Subset.rfl⟩
    let F : Set J := (h ⁻¹' (uSubspace (K := K) (𝔊 := 𝔊) A' : Set (FunctSpace G K 𝔊)))ᶜ
    have hA₁ : (⋂ j ∈ F, zeroSet (h j : G → K)) ∈ 𝔊 :=
      (Filter.biInter_mem (Filter.mem_cofinite.mp (hlim0 hnhds))).mpr fun j _ ↦ (h j).zeroSet_mem
    refine (mem_filterPerp_iff.mp hA' _ hA₁).subset fun g hg ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_iInter] at hg ⊢
    refine ⟨hg.2, fun hmem ↦ hg.1 fun j ↦ ?_⟩
    by_cases hjF : j ∈ F
    · exact hmem j hjF
    · exact mem_uSubspace_iff.mp (by by_contra h'; exact hjF h' :
        h j ∈ uSubspace (K := K) (𝔊 := 𝔊) A') hg.2

/-- Equivalence between `FilterHasSum` and `HasSum` in `FunctSpace G K 𝔊` when `𝔊` is
balanced (Theorem `sum`). -/
theorem filterHasSum_iff_hasSum_functSpace_of_isBalanced {J G K : Type*} [Ring K]
    {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) {h : J → FunctSpace G K 𝔊} {f : FunctSpace G K 𝔊} :
    FilterHasSum 𝔊 (fun j ↦ (h j : G → K)) (f : G → K) ↔ HasSum h f :=
  ⟨hasSum_functSpace_of_filterHasSum, hasSum_functSpace_implies_filterHasSum h𝔊⟩

/-! ### Section 7: Matrix notations, `*`-twisted multiplication, and expansions -/

/-- The `h`-th row `Φ_h : G → K` of a matrix `Φ : Matrix H G K`. -/
def matRow {H G K : Type*} (Φ : Matrix H G K) (h : H) : G → K := Φ h
theorem matRow_def {H G K : Type*} :
    (matRow : Matrix H G K → H → G → K) = fun Φ h ↦ Φ h := by rfl
@[simp] theorem matRow_apply {H G K : Type*} (Φ : Matrix H G K) (h : H) (g : G) :
    matRow Φ h g = Φ h g := by rfl

/-- The `g`-th column `Φ^g : H → K` of a matrix `Φ : Matrix H G K`. -/
def matCol {H G K : Type*} (Φ : Matrix H G K) (g : G) : H → K := fun h ↦ Φ h g
theorem matCol_def {H G K : Type*} :
    (matCol : Matrix H G K → G → H → K) = fun Φ g h ↦ Φ h g := by rfl
@[simp] theorem matCol_apply {H G K : Type*} (Φ : Matrix H G K) (g : G) (h : H) :
    matCol Φ g h = Φ h g := by rfl

/-- Kronecker row vector `δ_g : G → K` with `1` at `g` and `0` elsewhere. -/
noncomputable def rowDelta {G K : Type*} [Zero K] [One K] (g : G) : G → K :=
  let _ := Classical.propDecidable; fun x ↦ if x = g then 1 else 0
theorem rowDelta_def {G K : Type*} [Zero K] [One K] [DecidableEq G] :
    (rowDelta : G → G → K) = fun g x ↦ if x = g then 1 else 0 := by
  funext g x; rw [rowDelta]; dsimp only; split_ifs <;> rfl
@[simp] theorem rowDelta_apply {G K : Type*} [Zero K] [One K] [DecidableEq G] (g x : G) :
    rowDelta (K := K) g x = if x = g then 1 else 0 := by rw [rowDelta_def]
theorem rowDelta_apply_self {G K : Type*} [Zero K] [One K] (g : G) :
    rowDelta (K := K) g g = 1 := by
  rw [rowDelta]; dsimp only; split_ifs with h; { rfl }; exact absurd rfl h
theorem rowDelta_apply_ne {G K : Type*} [Zero K] [One K] {g x : G} (h : x ≠ g) :
    rowDelta (K := K) g x = 0 := by
  rw [rowDelta]; dsimp only; split_ifs with h'; { exact absurd h' h }; rfl

/-- Kronecker column vector `δ^g : G → K` with `1` at `g` and `0` elsewhere. -/
noncomputable def colDelta {G K : Type*} [Zero K] [One K] (g : G) : G → K := rowDelta g
theorem colDelta_def {G K : Type*} [Zero K] [One K] [DecidableEq G] :
    (colDelta : G → G → K) = fun g x ↦ if x = g then 1 else 0 := by
  rw [show (colDelta : G → G → K) = rowDelta from rfl, rowDelta_def]
@[simp] theorem colDelta_apply {G K : Type*} [Zero K] [One K] [DecidableEq G] (g x : G) :
    colDelta (K := K) g x = if x = g then 1 else 0 := by rw [colDelta_def]
theorem colDelta_apply_self {G K : Type*} [Zero K] [One K] (g : G) :
    colDelta (K := K) g g = 1 := rowDelta_apply_self g
theorem colDelta_apply_ne {G K : Type*} [Zero K] [One K] {g x : G} (h : x ≠ g) :
    colDelta (K := K) g x = 0 := rowDelta_apply_ne h

/-- The `*`-twisted unit matrix `E : Matrix G G K` (`E g h = 1` iff `g = star h`). -/
noncomputable def matUnit (G K : Type*) [Star G] [Zero K] [One K] : Matrix G G K :=
  let _ := Classical.propDecidable; Matrix.of fun g h ↦ if g = Star.star h then 1 else 0
theorem matUnit_def (G K : Type*) [Star G] [Zero K] [One K] [DecidableEq G] :
    matUnit G K = Matrix.of fun g h ↦ if g = Star.star h then 1 else 0 := by
  ext g h; rw [matUnit, Matrix.of_apply, Matrix.of_apply]; split_ifs <;> rfl
@[simp] theorem matUnit_apply {G K : Type*} [Star G] [Zero K] [One K] [DecidableEq G]
    (g h : G) : matUnit G K g h = if g = Star.star h then 1 else 0 := by rw [matUnit_def]; rfl
theorem matUnit_apply_star {G K : Type*} [Star G] [Zero K] [One K] {g h : G}
    (hg : g = Star.star h) : matUnit G K g h = 1 := by
  rw [matUnit, Matrix.of_apply]; split_ifs; rfl
theorem matUnit_apply_ne_star {G K : Type*} [Star G] [Zero K] [One K] {g h : G}
    (hg : g ≠ Star.star h) : matUnit G K g h = 0 := by
  rw [matUnit, Matrix.of_apply]; split_ifs with h'; { exact absurd h' hg }; rfl

/-- Definedness predicate for the `*`-twisted matrix product `Φ · Ψ`. -/
def MatMulDefined {J H G K : Type*} [Star H] [Mul K] [Zero K]
    (Φ : Matrix J H K) (Ψ : Matrix H G K) : Prop :=
  ∀ j g, (Function.support (fun h ↦ Φ j (Star.star h) * Ψ h g)).Finite
theorem matMulDefined_def {J H G K : Type*} [Star H] [Mul K] [Zero K] :
    (MatMulDefined : Matrix J H K → Matrix H G K → Prop) =
      fun Φ Ψ ↦ ∀ j g, (Function.support (fun h ↦ Φ j (Star.star h) * Ψ h g)).Finite := by rfl
@[simp] theorem matMulDefined_iff {J H G K : Type*} [Star H] [Mul K] [Zero K]
    {Φ : Matrix J H K} {Ψ : Matrix H G K} :
    MatMulDefined Φ Ψ ↔ ∀ j g, (Function.support (fun h ↦ Φ j (Star.star h) * Ψ h g)).Finite :=
  Iff.rfl

/-- Symmetric form of `MatMulDefined` under an involutive star on `H`. -/
theorem matMulDefined_iff_star_right {J H G K : Type*} [InvolutiveStar H] [Mul K] [Zero K]
    {Φ : Matrix J H K} {Ψ : Matrix H G K} :
    MatMulDefined Φ Ψ ↔ ∀ j g, (Function.support (fun h ↦ Φ j h * Ψ (Star.star h) g)).Finite := by
  refine forall₂_congr fun j g ↦ ?_
  have hcomp : (fun h ↦ Φ j h * Ψ (Star.star h) g) =
      (fun h ↦ Φ j (Star.star h) * Ψ h g) ∘ Equiv.Perm.star := by ext h; simp [star_star]
  rw [hcomp, Function.support_comp_eq_preimage]
  exact ⟨fun h ↦ h.preimage Equiv.Perm.star.injective.injOn,
    fun h ↦ h.of_preimage Equiv.Perm.star.surjective⟩

/-- Matrix multiplication is always defined when the middle index set `H` is finite. -/
theorem matMulDefined_of_finite {J H G K : Type*} [Finite H] [Star H] [Mul K] [Zero K]
    (Φ : Matrix J H K) (Ψ : Matrix H G K) : MatMulDefined Φ Ψ := fun _ _ ↦ Set.toFinite _

/-- The `*`-twisted matrix product `(Φ · Ψ)^g_j = ∑ᶠ h, Φ^{h*}_j * Ψ^g_h`. -/
noncomputable def matMul {J H G K : Type*} [Star H] [AddCommMonoid K] [Mul K]
    (Φ : Matrix J H K) (Ψ : Matrix H G K) : Matrix J G K :=
  Matrix.of fun j g ↦ ∑ᶠ h : H, Φ j (Star.star h) * Ψ h g
theorem matMul_def {J H G K : Type*} [Star H] [AddCommMonoid K] [Mul K] :
    (matMul : Matrix J H K → Matrix H G K → Matrix J G K) =
      fun Φ Ψ ↦ Matrix.of fun j g ↦ ∑ᶠ h : H, Φ j (Star.star h) * Ψ h g := by rfl
@[simp] theorem matMul_apply {J H G K : Type*} [Star H] [AddCommMonoid K] [Mul K]
    (Φ : Matrix J H K) (Ψ : Matrix H G K) (j : J) (g : G) :
    matMul Φ Ψ j g = ∑ᶠ h : H, Φ j (Star.star h) * Ψ h g := by rfl

/-- Symmetric entrywise formula for `matMul` under an involutive star on `H`. -/
theorem matMul_apply_star_right {J H G K : Type*} [InvolutiveStar H] [AddCommMonoid K] [Mul K]
    (Φ : Matrix J H K) (Ψ : Matrix H G K) (j : J) (g : G) :
    matMul Φ Ψ j g = ∑ᶠ h : H, Φ j h * Ψ (Star.star h) g := by
  rw [matMul_apply]
  exact finsum_eq_of_bijective Star.star star_involutive.bijective fun h ↦ by simp [star_star]

/-- Definedness predicate for matrix-column multiplication `Φ · a`. -/
def MatMulVecDefined {H G K : Type*} [Star G] [Mul K] [Zero K]
    (Φ : Matrix H G K) (a : G → K) : Prop :=
  ∀ h : H, (Function.support (fun g ↦ Φ h (Star.star g) * a g)).Finite
theorem matMulVecDefined_def {H G K : Type*} [Star G] [Mul K] [Zero K] :
    (MatMulVecDefined : Matrix H G K → (G → K) → Prop) =
      fun Φ a ↦ ∀ h : H, (Function.support (fun g ↦ Φ h (Star.star g) * a g)).Finite := by rfl
@[simp] theorem matMulVecDefined_iff {H G K : Type*} [Star G] [Mul K] [Zero K]
    {Φ : Matrix H G K} {a : G → K} :
    MatMulVecDefined Φ a ↔ ∀ h : H, (Function.support (fun g ↦ Φ h (Star.star g) * a g)).Finite :=
  Iff.rfl

/-- Matrix-column product `Φ · a : H → K`. -/
noncomputable def matMulVec {H G K : Type*} [Star G] [AddCommMonoid K] [Mul K]
    (Φ : Matrix H G K) (a : G → K) : H → K := fun h ↦ ∑ᶠ g : G, Φ h (Star.star g) * a g
theorem matMulVec_def {H G K : Type*} [Star G] [AddCommMonoid K] [Mul K] :
    (matMulVec : Matrix H G K → (G → K) → H → K) =
      fun Φ a h ↦ ∑ᶠ g : G, Φ h (Star.star g) * a g := by rfl
@[simp] theorem matMulVec_apply {H G K : Type*} [Star G] [AddCommMonoid K] [Mul K]
    (Φ : Matrix H G K) (a : G → K) (h : H) :
    matMulVec Φ a h = ∑ᶠ g : G, Φ h (Star.star g) * a g := by rfl

/-- Definedness predicate for row-matrix multiplication `γ · Φ`. -/
def VecMulMatDefined {H G K : Type*} [Star H] [Mul K] [Zero K]
    (γ : H → K) (Φ : Matrix H G K) : Prop :=
  ∀ g : G, (Function.support (fun h ↦ γ (Star.star h) * Φ h g)).Finite
theorem vecMulMatDefined_def {H G K : Type*} [Star H] [Mul K] [Zero K] :
    (VecMulMatDefined : (H → K) → Matrix H G K → Prop) =
      fun γ Φ ↦ ∀ g : G, (Function.support (fun h ↦ γ (Star.star h) * Φ h g)).Finite := by rfl
@[simp] theorem vecMulMatDefined_iff {H G K : Type*} [Star H] [Mul K] [Zero K]
    {γ : H → K} {Φ : Matrix H G K} :
    VecMulMatDefined γ Φ ↔ ∀ g : G, (Function.support (fun h ↦ γ (Star.star h) * Φ h g)).Finite :=
  Iff.rfl

/-- Row-matrix product `γ · Φ : G → K`. -/
noncomputable def vecMulMat {H G K : Type*} [Star H] [AddCommMonoid K] [Mul K]
    (γ : H → K) (Φ : Matrix H G K) : G → K := fun g ↦ ∑ᶠ h : H, γ (Star.star h) * Φ h g
theorem vecMulMat_def {H G K : Type*} [Star H] [AddCommMonoid K] [Mul K] :
    (vecMulMat : (H → K) → Matrix H G K → G → K) =
      fun γ Φ g ↦ ∑ᶠ h : H, γ (Star.star h) * Φ h g := by rfl
@[simp] theorem vecMulMat_apply {H G K : Type*} [Star H] [AddCommMonoid K] [Mul K]
    (γ : H → K) (Φ : Matrix H G K) (g : G) :
    vecMulMat γ Φ g = ∑ᶠ h : H, γ (Star.star h) * Φ h g := by rfl

/-- Outer product `b · β : Matrix H G K` of a column `b : H → K` and a row `β : G → K`. -/
def colMulRow {H G K : Type*} [Mul K] (b : H → K) (β : G → K) : Matrix H G K :=
  Matrix.of fun h g ↦ b h * β g
theorem colMulRow_def {H G K : Type*} [Mul K] :
    (colMulRow : (H → K) → (G → K) → Matrix H G K) =
      fun b β ↦ Matrix.of fun h g ↦ b h * β g := by rfl
@[simp] theorem colMulRow_apply {H G K : Type*} [Mul K] (b : H → K) (β : G → K) (h : H) (g : G) :
    colMulRow b β h g = b h * β g := by rfl

/-- Rows of a matrix product equal row-matrix products: `(Φ · Ψ)_j = Φ_j · Ψ`. -/
theorem matRow_matMul {J H G K : Type*} [Star H] [AddCommMonoid K] [Mul K]
    (Φ : Matrix J H K) (Ψ : Matrix H G K) (j : J) :
    matRow (matMul Φ Ψ) j = vecMulMat (matRow Φ j) Ψ := by rfl
/-- Columns of a matrix product equal matrix-column products: `(Φ · Ψ)^g = Φ · Ψ^g`. -/
theorem matCol_matMul {J H G K : Type*} [Star H] [AddCommMonoid K] [Mul K]
    (Φ : Matrix J H K) (Ψ : Matrix H G K) (g : G) :
    matCol (matMul Φ Ψ) g = matMulVec Φ (matCol Ψ g) := by rfl
/-- `MatMulDefined` with a `Unit`-indexed column reduces to `MatMulVecDefined`. -/
theorem matMulDefined_col_iff {H G K : Type*} [Star G] [Mul K] [Zero K]
    (Φ : Matrix H G K) (a : G → K) :
    MatMulDefined Φ (Matrix.of fun g (_ : Unit) ↦ a g) ↔ MatMulVecDefined Φ a :=
  ⟨fun h j ↦ h j (), fun h j _ ↦ h j⟩
/-- The column of `matMul Φ (Matrix.of fun g _ ↦ a g)` equals `matMulVec Φ a`. -/
theorem matCol_matMul_col {H G K : Type*} [Star G] [AddCommMonoid K] [Mul K]
    (Φ : Matrix H G K) (a : G → K) :
    matCol (matMul Φ (Matrix.of fun g (_ : Unit) ↦ a g)) () = matMulVec Φ a := by rfl
/-- `MatMulDefined` with a `Unit`-indexed row reduces to `VecMulMatDefined`. -/
theorem matMulDefined_row_iff {H G K : Type*} [Star H] [Mul K] [Zero K]
    (γ : H → K) (Φ : Matrix H G K) :
    MatMulDefined (Matrix.of fun (_ : Unit) h ↦ γ h) Φ ↔ VecMulMatDefined γ Φ :=
  ⟨fun h g ↦ h () g, fun h _ g ↦ h g⟩
/-- The row of `matMul (Matrix.of fun _ h ↦ γ h) Φ` equals `vecMulMat γ Φ`. -/
theorem matRow_matMul_row {H G K : Type*} [Star H] [AddCommMonoid K] [Mul K]
    (γ : H → K) (Φ : Matrix H G K) :
    matRow (matMul (Matrix.of fun (_ : Unit) h ↦ γ h) Φ) () = vecMulMat γ Φ := by rfl
/-- Column-by-row multiplication over any singleton type with star is always defined. -/
theorem matMulDefined_col_row {H G K ι : Type*} [Unique ι] [Star ι] [Mul K] [Zero K]
    (b : H → K) (β : G → K) :
    MatMulDefined (Matrix.of fun h (_ : ι) ↦ b h) (Matrix.of fun (_ : ι) g ↦ β g) :=
  fun _ _ ↦ Set.toFinite _
/-- Outer product `colMulRow b β` equals `matMul` over any singleton type with star. -/
theorem colMulRow_eq_matMul {H G K ι : Type*} [Unique ι] [Star ι] [AddCommMonoid K] [Mul K]
    (b : H → K) (β : G → K) :
    colMulRow b β = matMul (Matrix.of fun h (_ : ι) ↦ b h) (Matrix.of fun (_ : ι) g ↦ β g) := by
  ext h g; rw [colMulRow_apply, matMul_apply, finsum_unique]; rfl

/-- Multiplication on the left by `matUnit H K` is always defined under `InvolutiveStar H`. -/
theorem matMulDefined_matUnit_left {H G K : Type*} [InvolutiveStar H] [MulZeroOneClass K]
    (Φ : Matrix H G K) : MatMulDefined (matUnit H K) Φ := fun j g ↦
  (Set.finite_singleton j).subset fun h hh ↦ by
    by_contra hne; simp [matUnit_apply_ne_star (by rw [star_star h]; exact Ne.symm hne)] at hh

/-- `matUnit H K` is a left identity for `matMul` under `InvolutiveStar H`. -/
theorem matMul_matUnit_left {H G K : Type*} [InvolutiveStar H] [NonAssocSemiring K]
    (Φ : Matrix H G K) : matMul (matUnit H K) Φ = Φ := by
  ext j g; rw [matMul_apply, finsum_eq_single _ j]
  · simp [matUnit_apply_star (star_star j).symm]
  · intro h hh; simp [matUnit_apply_ne_star (by rw [star_star h]; exact hh.symm)]

/-- Multiplication on the right by `matUnit G K` is always defined. -/
theorem matMulDefined_matUnit_right {H G K : Type*} [Star G] [MulZeroOneClass K]
    (Φ : Matrix H G K) : MatMulDefined Φ (matUnit G K) := fun j g ↦
  (Set.finite_singleton (Star.star g)).subset fun h hh ↦ by
    by_contra hne; simp [matUnit_apply_ne_star hne] at hh

/-- `matUnit G K` is a right identity for `matMul` under `InvolutiveStar G`. -/
theorem matMul_matUnit_right {H G K : Type*} [InvolutiveStar G] [NonAssocSemiring K]
    (Φ : Matrix H G K) : matMul Φ (matUnit G K) = Φ := by
  ext j g; rw [matMul_apply, finsum_eq_single _ (Star.star g)]
  · simp [matUnit_apply_star (rfl : Star.star g = Star.star g), star_star]
  · intro h hh; simp [matUnit_apply_ne_star hh]

/-- Type wrapper equipping any type with the identity involution `star x = x`. -/
@[ext] structure IdStar (α : Type*) where
  /-- Underlying element. -/
  val : α

instance instStarIdStar {α : Type*} : Star (IdStar α) := ⟨id⟩
instance instInvolutiveStarIdStar {α : Type*} : InvolutiveStar (IdStar α) := ⟨fun _ ↦ rfl⟩
instance instTrivialStarIdStar {α : Type*} : TrivialStar (IdStar α) := ⟨fun _ ↦ rfl⟩
instance instInhabitedIdStar {α : Type*} [Inhabited α] : Inhabited (IdStar α) := ⟨⟨default⟩⟩
instance instUniqueIdStar {α : Type*} [Unique α] : Unique (IdStar α) :=
  { instInhabitedIdStar with uniq := fun a ↦ IdStar.ext (Unique.uniq _ a.val) }
instance instFintypeIdStar {α : Type*} [Fintype α] : Fintype (IdStar α) :=
  Fintype.ofEquiv α ⟨IdStar.mk, IdStar.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instDecidableEqIdStar {α : Type*} [DecidableEq α] : DecidableEq (IdStar α) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨IdStar.ext, congrArg IdStar.val⟩

/-- Square `G × G` matrices over `K` endowed with `*`-twisted product `matMul` and unit
`matUnit G K`. -/
@[ext] structure StarMatrix (G K : Type*) where
  /-- Underlying `Matrix G G K`. -/
  toMatrix : Matrix G G K

/-- Injectivity of `StarMatrix.toMatrix`. -/
theorem StarMatrix.toMatrix_injective {G K : Type*} :
    Function.Injective (StarMatrix.toMatrix : StarMatrix G K → Matrix G G K) :=
  fun _ _ h ↦ StarMatrix.ext h

instance instZeroStarMatrix {G K : Type*} [Zero K] : Zero (StarMatrix G K) := ⟨⟨0⟩⟩
instance instInhabitedStarMatrix {G K : Type*} [Zero K] : Inhabited (StarMatrix G K) := ⟨0⟩
noncomputable instance instOneStarMatrix {G K : Type*} [Star G] [Zero K] [One K] :
    One (StarMatrix G K) := ⟨⟨matUnit G K⟩⟩
instance instAddStarMatrix {G K : Type*} [Add K] : Add (StarMatrix G K) :=
  ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩
instance instNegStarMatrix {G K : Type*} [Neg K] : Neg (StarMatrix G K) := ⟨fun A ↦ ⟨-A.toMatrix⟩⟩
instance instSubStarMatrix {G K : Type*} [Sub K] : Sub (StarMatrix G K) :=
  ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩
noncomputable instance instMulStarMatrix {G K : Type*} [Star G] [AddCommMonoid K] [Mul K] :
    Mul (StarMatrix G K) := ⟨fun A B ↦ ⟨matMul A.toMatrix B.toMatrix⟩⟩
instance instSMulNatStarMatrix {G K : Type*} [AddMonoid K] : SMul ℕ (StarMatrix G K) :=
  ⟨fun n A ↦ ⟨n • A.toMatrix⟩⟩
instance instSMulIntStarMatrix {G K : Type*} [AddGroup K] : SMul ℤ (StarMatrix G K) :=
  ⟨fun n A ↦ ⟨n • A.toMatrix⟩⟩

@[simp] theorem StarMatrix.toMatrix_zero {G K : Type*} [Zero K] :
    (0 : StarMatrix G K).toMatrix = 0 := by rfl
@[simp] theorem StarMatrix.toMatrix_one {G K : Type*} [Star G] [Zero K] [One K] :
    (1 : StarMatrix G K).toMatrix = matUnit G K := by rfl
@[simp] theorem StarMatrix.toMatrix_add {G K : Type*} [Add K] (A B : StarMatrix G K) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := by rfl
@[simp] theorem StarMatrix.toMatrix_neg {G K : Type*} [Neg K] (A : StarMatrix G K) :
    (-A).toMatrix = -A.toMatrix := by rfl
@[simp] theorem StarMatrix.toMatrix_sub {G K : Type*} [Sub K] (A B : StarMatrix G K) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := by rfl
@[simp] theorem StarMatrix.toMatrix_mul {G K : Type*} [Star G] [AddCommMonoid K] [Mul K]
    (A B : StarMatrix G K) : (A * B).toMatrix = matMul A.toMatrix B.toMatrix := by rfl

instance instAddCommGroupStarMatrix {G K : Type*} [AddCommGroup K] :
    AddCommGroup (StarMatrix G K) :=
  StarMatrix.toMatrix_injective.addCommGroup _ StarMatrix.toMatrix_zero StarMatrix.toMatrix_add
    StarMatrix.toMatrix_neg StarMatrix.toMatrix_sub (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

private def toStd {G K : Type*} [Star G] (Φ : StarMatrix G K) : Matrix G G K :=
  Matrix.of fun i j ↦ Φ.toMatrix i (Star.star j)
private theorem toStd_inj {G K : Type*} [InvolutiveStar G] :
    Function.Injective (toStd : StarMatrix G K → Matrix G G K) := fun A B h ↦ by
  ext i j; simpa [toStd, star_star] using congrFun (congrFun h i) (Star.star j)
private theorem toStd_zero {G K : Type*} [Star G] [Zero K] :
    toStd (0 : StarMatrix G K) = 0 := rfl
private theorem toStd_add {G K : Type*} [Star G] [Add K] (A B : StarMatrix G K) :
    toStd (A + B) = toStd A + toStd B := rfl
private theorem toStd_mul {G K : Type*} [Fintype G] [InvolutiveStar G]
    [NonUnitalNonAssocSemiring K] (A B : StarMatrix G K) :
    toStd (A * B) = toStd A * toStd B := by
  ext i j
  simp only [toStd, Matrix.of_apply, StarMatrix.toMatrix_mul, matMul_apply,
    Matrix.mul_apply, finsum_eq_sum_of_fintype]
private theorem toStd_one {G K : Type*} [InvolutiveStar G] [DecidableEq G] [Zero K] [One K] :
    toStd (1 : StarMatrix G K) = (1 : Matrix G G K) := by
  ext i j
  simp only [toStd, Matrix.of_apply, StarMatrix.toMatrix_one, matUnit_apply,
    Matrix.one_apply, star_star]

noncomputable instance instRingStarMatrix {G K : Type*} [Fintype G] [InvolutiveStar G]
    [Ring K] : Ring (StarMatrix G K) where
  mul_assoc _ _ _ := by exact toStd_inj (by simp [toStd_mul, Matrix.mul_assoc])
  zero_mul _ := by exact toStd_inj (by simp [toStd_mul, toStd_zero])
  mul_zero _ := by exact toStd_inj (by simp [toStd_mul, toStd_zero])
  one_mul _ := by let _ := Classical.decEq G; exact toStd_inj (by simp [toStd_mul, toStd_one])
  mul_one _ := by let _ := Classical.decEq G; exact toStd_inj (by simp [toStd_mul, toStd_one])
  left_distrib _ _ _ := by exact toStd_inj (by simp [toStd_mul, toStd_add, Matrix.mul_add])
  right_distrib _ _ _ := by exact toStd_inj (by simp [toStd_mul, toStd_add, Matrix.add_mul])
  natCast n := n • (1 : StarMatrix G K)
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast z := z • (1 : StarMatrix G K)
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc n := by
    change Int.negSucc n • (1 : StarMatrix G K) = -((n + 1 : ℕ) • (1 : StarMatrix G K))
    rw [← natCast_zsmul, ← neg_zsmul, Int.negSucc_eq, Nat.cast_succ]

/-- For finite `G` with involutive `*`, `StarMatrix G K` is ring-isomorphic to `Matrix G G K`. -/
noncomputable def starMatrixRingEquiv (G K : Type*) [Fintype G]
    [InvolutiveStar G] [Ring K] : StarMatrix G K ≃+* Matrix G G K where
  toFun Φ := Matrix.of fun i j ↦ Φ.toMatrix i (Star.star j)
  invFun M := ⟨Matrix.of fun i j ↦ M i (Star.star j)⟩
  left_inv Φ := by ext i j; simp [star_star]
  right_inv M := by ext i j; simp [star_star]
  map_mul' A B := toStd_mul A B
  map_add' _ _ := by ext i j; rfl
@[simp] theorem starMatrixRingEquiv_apply {G K : Type*} [Fintype G]
    [InvolutiveStar G] [Ring K] (Φ : StarMatrix G K) (i j : G) :
    starMatrixRingEquiv G K Φ i j = Φ.toMatrix i (Star.star j) := by rfl
@[simp] theorem starMatrixRingEquiv_symm_apply {G K : Type*} [Fintype G]
    [InvolutiveStar G] [Ring K] (M : Matrix G G K) (i j : G) :
    ((starMatrixRingEquiv G K).symm M).toMatrix i j = M i (Star.star j) := by rfl

/-- For any one-element set `G` with involution, `StarMatrix G K` is ring-isomorphic to `K`. -/
noncomputable def starMatrixUniqueEquiv (G K : Type*) [Unique G] [InvolutiveStar G] [Ring K] :
    StarMatrix G K ≃+* K where
  toFun Φ := Φ.toMatrix default default
  invFun k := ⟨Matrix.of fun _ _ ↦ k⟩
  left_inv Φ := by ext i j; simp [Unique.eq_default i, Unique.eq_default j]
  right_inv k := by simp
  map_mul' A B := by
    simp [StarMatrix.toMatrix_mul, matMul_apply, finsum_unique, Unique.eq_default]
  map_add' _ _ := by simp
@[simp] theorem starMatrixUniqueEquiv_apply {G K : Type*} [Unique G] [InvolutiveStar G] [Ring K]
    (Φ : StarMatrix G K) : starMatrixUniqueEquiv G K Φ = Φ.toMatrix default default := by rfl
@[simp] theorem starMatrixUniqueEquiv_symm_apply {G K : Type*} [Unique G] [InvolutiveStar G]
    [Ring K] (k : K) (i j : G) : ((starMatrixUniqueEquiv G K).symm k).toMatrix i j = k := by rfl

/-- Specialization of `starMatrixUniqueEquiv` to `IdStar Unit`. -/
noncomputable def starMatrixUnitEquiv (K : Type*) [Ring K] : StarMatrix (IdStar Unit) K ≃+* K :=
  starMatrixUniqueEquiv (IdStar Unit) K
@[simp] theorem starMatrixUnitEquiv_apply {K : Type*} [Ring K] (Φ : StarMatrix (IdStar Unit) K) :
    starMatrixUnitEquiv K Φ = Φ.toMatrix default default := by rfl
@[simp] theorem starMatrixUnitEquiv_symm_apply {K : Type*} [Ring K] (k : K)
    (i j : IdStar Unit) : ((starMatrixUnitEquiv K).symm k).toMatrix i j = k := by rfl

/-! ### Non-associativity counterexample, distributivity, and coordinate expansions -/

/-- Row matrix `(1, 1, 1, …)` from Dubrovin's non-associativity counterexample. -/
def nonAssocPhi : Matrix Unit (IdStar ℕ) ℤ := Matrix.of fun _ _ ↦ 1
@[simp] theorem nonAssocPhi_apply (u : Unit) (n : IdStar ℕ) : nonAssocPhi u n = 1 := by rfl
/-- Upper-bidiagonal matrix `Ψ` from Dubrovin's non-associativity counterexample. -/
def nonAssocPsi : Matrix (IdStar ℕ) (IdStar ℕ) ℤ :=
  Matrix.of fun m n ↦ if m.val = n.val then 1 else if m.val + 1 = n.val then -1 else 0
@[simp] theorem nonAssocPsi_apply (m n : IdStar ℕ) :
    nonAssocPsi m n = if m.val = n.val then 1 else if m.val + 1 = n.val then -1 else 0 := by rfl
/-- Column matrix `(1, 1, 1, …)ᵀ` from Dubrovin's non-associativity counterexample. -/
def nonAssocTheta : Matrix (IdStar ℕ) Unit ℤ := Matrix.of fun _ _ ↦ 1
@[simp] theorem nonAssocTheta_apply (n : IdStar ℕ) (u : Unit) : nonAssocTheta n u = 1 := by rfl

private theorem nonAssoc_phi_psi_supp (u : Unit) (n : IdStar ℕ) :
    Function.support (fun h : IdStar ℕ ↦ nonAssocPhi u (Star.star h) * nonAssocPsi h n) ⊆
      ({n, ⟨n.val - 1⟩} : Finset (IdStar ℕ)) := fun h hh ↦ by
  simp only [Function.mem_support, ne_eq, nonAssocPhi_apply, one_mul, nonAssocPsi_apply] at hh
  by_cases h1 : h.val = n.val
  · simp [IdStar.ext h1]
  · by_cases h2 : h.val + 1 = n.val
    · simp [IdStar.ext (Nat.eq_sub_of_add_eq h2)]
    · simp [h1, h2] at hh

private theorem nonAssoc_psi_theta_supp (m : IdStar ℕ) (u : Unit) :
    Function.support (fun h : IdStar ℕ ↦ nonAssocPsi m (Star.star h) * nonAssocTheta h u) ⊆
      ({m, ⟨m.val + 1⟩} : Finset (IdStar ℕ)) := fun h hh ↦ by
  simp only [Function.mem_support, ne_eq, star_trivial, nonAssocPsi_apply, nonAssocTheta_apply,
    mul_one] at hh
  by_cases h1 : m.val = h.val
  · simp [IdStar.ext h1.symm]
  · by_cases h2 : m.val + 1 = h.val
    · simp [IdStar.ext h2.symm]
    · simp [h1, h2] at hh

/-- `nonAssocPhi · nonAssocPsi` is defined everywhere. -/
theorem matMulDefined_nonAssocPhi_nonAssocPsi : MatMulDefined nonAssocPhi nonAssocPsi :=
  fun u n ↦ (({n, ⟨n.val - 1⟩} : Finset (IdStar ℕ)).finite_toSet).subset
    (nonAssoc_phi_psi_supp u n)
/-- Explicit formula for `matMul nonAssocPhi nonAssocPsi`. -/
theorem matMul_nonAssocPhi_nonAssocPsi_apply (u : Unit) (n : IdStar ℕ) :
    matMul nonAssocPhi nonAssocPsi u n = if n.val = 0 then 1 else 0 := by
  rw [matMul_apply]; cases hn : n.val with
  | zero =>
      rw [finsum_eq_single _ ⟨0⟩]
      · simp [hn]
      · intro h hh; have hv : h.val ≠ 0 := fun h0 ↦ hh (IdStar.ext h0); simp [hn, hv]
  | succ k =>
      have hsupp : Function.support (fun h : IdStar ℕ ↦ nonAssocPhi u (Star.star h) *
          nonAssocPsi h n) ⊆ ({⟨k + 1⟩, ⟨k⟩} : Finset (IdStar ℕ)) := by
        simpa [show n = ⟨k + 1⟩ from IdStar.ext hn, hn] using nonAssoc_phi_psi_supp u n
      rw [finsum_eq_sum_of_support_subset _ hsupp,
        Finset.sum_pair (fun h ↦ Nat.ne_of_gt (Nat.lt_succ_self k) (congrArg IdStar.val h))]
      simp [hn]
/-- `(nonAssocPhi · nonAssocPsi) · nonAssocTheta` is defined. -/
theorem matMulDefined_nonAssoc_left_assoc :
    MatMulDefined (matMul nonAssocPhi nonAssocPsi) nonAssocTheta := fun _ _ ↦
  (Set.finite_singleton (⟨0⟩ : IdStar ℕ)).subset fun h hh ↦ by
    rw [Function.mem_support, star_trivial, matMul_nonAssocPhi_nonAssocPsi_apply] at hh
    by_contra hne; have hv : h.val ≠ 0 := fun h0 ↦ hne (IdStar.ext h0); simp [hv] at hh
/-- `((nonAssocPhi · nonAssocPsi) · nonAssocTheta) () () = 1`. -/
theorem matMul_nonAssoc_left_assoc_apply :
    matMul (matMul nonAssocPhi nonAssocPsi) nonAssocTheta () () = 1 := by
  rw [matMul_apply, finsum_eq_single _ ⟨0⟩]
  · rw [star_trivial, matMul_nonAssocPhi_nonAssocPsi_apply]; simp
  · intro h hh; have hv : h.val ≠ 0 := fun h0 ↦ hh (IdStar.ext h0)
    rw [star_trivial, matMul_nonAssocPhi_nonAssocPsi_apply]; simp [hv]
/-- `nonAssocPsi · nonAssocTheta` is defined everywhere. -/
theorem matMulDefined_nonAssocPsi_nonAssocTheta : MatMulDefined nonAssocPsi nonAssocTheta :=
  fun m u ↦ (({m, ⟨m.val + 1⟩} : Finset (IdStar ℕ)).finite_toSet).subset
    (nonAssoc_psi_theta_supp m u)
/-- `nonAssocPsi · nonAssocTheta = 0`. -/
theorem matMul_nonAssocPsi_nonAssocTheta_apply (m : IdStar ℕ) (u : Unit) :
    matMul nonAssocPsi nonAssocTheta m u = 0 := by
  rw [matMul_apply, finsum_eq_sum_of_support_subset _ (nonAssoc_psi_theta_supp m u),
    Finset.sum_pair (fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self m.val) (congrArg IdStar.val h))]
  simp
/-- `nonAssocPhi · (nonAssocPsi · nonAssocTheta)` is defined. -/
theorem matMulDefined_nonAssoc_right_assoc :
    MatMulDefined nonAssocPhi (matMul nonAssocPsi nonAssocTheta) := by
  intro u v; simp_rw [matMul_nonAssocPsi_nonAssocTheta_apply, mul_zero]; simp
/-- `(nonAssocPhi · (nonAssocPsi · nonAssocTheta)) () () = 0`. -/
theorem matMul_nonAssoc_right_assoc_apply :
    matMul nonAssocPhi (matMul nonAssocPsi nonAssocTheta) () () = 0 := by
  rw [matMul_apply]; simp_rw [matMul_nonAssocPsi_nonAssocTheta_apply, mul_zero]; exact finsum_zero
/-- Dubrovin's counterexample showing partial `*`-twisted matrix multiplication is not associative
on infinite index sets. -/
theorem matMul_not_assoc :
    matMul (matMul nonAssocPhi nonAssocPsi) nonAssocTheta ≠
      matMul nonAssocPhi (matMul nonAssocPsi nonAssocTheta) := by
  intro heq; have h := congrFun (congrFun heq ()) ()
  rw [matMul_nonAssoc_left_assoc_apply, matMul_nonAssoc_right_assoc_apply] at h
  exact one_ne_zero h

/-- Proposition `dist` (definedness, right): `Φ · (Ψ + Θ)` is defined when `Φ · Ψ` and `Φ · Θ`
are defined. -/
theorem matMulDefined_add_right {J H G K : Type*} [Star H] [NonUnitalNonAssocSemiring K]
    {Φ : Matrix J H K} {Ψ Θ : Matrix H G K} (hΨ : MatMulDefined Φ Ψ)
    (hΘ : MatMulDefined Φ Θ) : MatMulDefined Φ (Ψ + Θ) := fun j g ↦
  ((hΨ j g).union (hΘ j g)).subset fun h hh ↦ by
    by_contra hne; simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not]
      at hne hh; simp [Matrix.add_apply, mul_add, hne.1, hne.2] at hh
/-- Proposition `dist` (right distributivity): `Φ · (Ψ + Θ) = Φ · Ψ + Φ · Θ`. -/
theorem matMul_add_right {J H G K : Type*} [Star H] [NonUnitalNonAssocSemiring K]
    {Φ : Matrix J H K} {Ψ Θ : Matrix H G K} (hΨ : MatMulDefined Φ Ψ)
    (hΘ : MatMulDefined Φ Θ) : matMul Φ (Ψ + Θ) = matMul Φ Ψ + matMul Φ Θ := by
  ext j g; simp only [matMul_apply, Matrix.add_apply, mul_add]
  exact finsum_add_distrib (hΨ j g) (hΘ j g)
/-- Definedness of left addition in `matMul`. -/
theorem matMulDefined_add_left {J H G K : Type*} [Star H] [NonUnitalNonAssocSemiring K]
    {Φ Ψ : Matrix J H K} {Θ : Matrix H G K} (hΦ : MatMulDefined Φ Θ)
    (hΨ : MatMulDefined Ψ Θ) : MatMulDefined (Φ + Ψ) Θ := fun j g ↦
  ((hΦ j g).union (hΨ j g)).subset fun h hh ↦ by
    by_contra hne; simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not]
      at hne hh; simp [Matrix.add_apply, add_mul, hne.1, hne.2] at hh
/-- Left distributivity of `matMul` over addition when both products are defined. -/
theorem matMul_add_left {J H G K : Type*} [Star H] [NonUnitalNonAssocSemiring K]
    {Φ Ψ : Matrix J H K} {Θ : Matrix H G K} (hΦ : MatMulDefined Φ Θ)
    (hΨ : MatMulDefined Ψ Θ) : matMul (Φ + Ψ) Θ = matMul Φ Θ + matMul Ψ Θ := by
  ext j g; simp only [matMul_apply, Matrix.add_apply, add_mul]
  exact finsum_add_distrib (hΦ j g) (hΨ j g)
/-- Definedness of `matMulVec Φ (a + b)` when `Φ · a` and `Φ · b` are defined. -/
theorem matMulVecDefined_add {H G K : Type*} [Star G] [NonUnitalNonAssocSemiring K]
    {Φ : Matrix H G K} {a b : G → K} (ha : MatMulVecDefined Φ a) (hb : MatMulVecDefined Φ b) :
    MatMulVecDefined Φ (a + b) :=
  (matMulDefined_col_iff Φ (a + b)).mp (matMulDefined_add_right
    ((matMulDefined_col_iff Φ a).mpr ha) ((matMulDefined_col_iff Φ b).mpr hb))
/-- Distributivity `Φ · (a + b) = Φ · a + Φ · b`. -/
theorem matMulVec_add {H G K : Type*} [Star G] [NonUnitalNonAssocSemiring K]
    {Φ : Matrix H G K} {a b : G → K} (ha : MatMulVecDefined Φ a) (hb : MatMulVecDefined Φ b) :
    matMulVec Φ (a + b) = matMulVec Φ a + matMulVec Φ b := by
  ext h; simp only [matMulVec_apply, Pi.add_apply, mul_add]
  exact finsum_add_distrib (ha h) (hb h)
/-- Definedness of `vecMulMat (γ + δ) Φ` when `γ · Φ` and `δ · Φ` are defined. -/
theorem vecMulMatDefined_add {H G K : Type*} [Star H] [NonUnitalNonAssocSemiring K]
    {γ δ : H → K} {Φ : Matrix H G K} (hγ : VecMulMatDefined γ Φ) (hδ : VecMulMatDefined δ Φ) :
    VecMulMatDefined (γ + δ) Φ :=
  (matMulDefined_row_iff (γ + δ) Φ).mp (matMulDefined_add_left
    ((matMulDefined_row_iff γ Φ).mpr hγ) ((matMulDefined_row_iff δ Φ).mpr hδ))
/-- Distributivity `(γ + δ) · Φ = γ · Φ + δ · Φ`. -/
theorem vecMulMat_add {H G K : Type*} [Star H] [NonUnitalNonAssocSemiring K]
    {γ δ : H → K} {Φ : Matrix H G K} (hγ : VecMulMatDefined γ Φ) (hδ : VecMulMatDefined δ Φ) :
    vecMulMat (γ + δ) Φ = vecMulMat γ Φ + vecMulMat δ Φ := by
  ext g; simp only [vecMulMat_apply, Pi.add_apply, add_mul]
  exact finsum_add_distrib (hγ g) (hδ g)

private theorem row_coord_condition1 {G K : Type*} [Ring K] (γ : G → K) (x : G) :
    (Function.support (fun g : G ↦ (γ g • rowDelta (K := K) g) x)).Finite ∧
      γ x = ∑ᶠ g : G, (γ g • rowDelta (K := K) g) x :=
  ⟨(Set.finite_singleton x).subset fun _ hg ↦ by
      by_contra hne; simp [rowDelta_apply_ne (Ne.symm hne)] at hg, by
    rw [finsum_eq_single _ x fun _ hg ↦ by simp [rowDelta_apply_ne hg.symm]]
    simp [rowDelta_apply_self]⟩

/-- Coordinate expansion for rows in the Tychonoff topology on `G → K` over discrete `K`. -/
theorem row_hasSum_pi {G K : Type*} [Ring K] [TopologicalSpace K] [DiscreteTopology K]
    (γ : G → K) : HasSum (fun g : G ↦ γ g • rowDelta (K := K) g) γ :=
  filterHasSum_condition1_iff_hasSum_pi.mp (row_coord_condition1 γ)
/-- Coordinate expansion for rows in `FunctSpace G K 𝔊` as a `𝔊`-sum. -/
theorem row_filterHasSum {G K : Type*} [Ring K] {𝔊 : Filter G} (γ : FunctSpace G K 𝔊) :
    FilterHasSum 𝔊 (fun g : G ↦ γ g • rowDelta (K := K) g) (γ : G → K) := by
  refine ⟨row_coord_condition1 (γ : G → K), Filter.mem_of_superset γ.zeroSet_mem fun x hx ↦ ?_⟩
  rw [Set.mem_iInter]; intro g; dsimp only; rw [mem_zeroSet_iff, Pi.smul_apply, smul_eq_mul]
  by_cases hxg : x = g
  · subst hxg; rw [mem_zeroSet_iff.mp hx, zero_mul]
  · rw [rowDelta_apply_ne hxg, mul_zero]
/-- Coordinate expansion for rows in `FunctSpace G K 𝔊` with the linear topology `T(𝔊)`. -/
theorem row_hasSum_functSpace {G K : Type*} [Ring K] {𝔊 : Filter G} (γ : FunctSpace G K 𝔊) :
    HasSum (fun g : G ↦
      (⟨γ g • rowDelta (K := K) g, (row_filterHasSum γ).zeroSet_mem_term g⟩ :
        FunctSpace G K 𝔊)) γ := by
  have hγ : (⟨(γ : G → K), (row_filterHasSum γ).zeroSet_mem⟩ : FunctSpace G K 𝔊) = γ :=
    FunctSpace.ext fun _ ↦ rfl
  simpa only [hγ] using (row_filterHasSum γ).hasSum_functSpace

private theorem col_coord_condition1 {H K : Type*} [Ring K] (a : H → K) (x : H) :
    (Function.support (fun h : H ↦ (MulOpposite.op (a h) • colDelta (K := K) h) x)).Finite ∧
      a x = ∑ᶠ h : H, (MulOpposite.op (a h) • colDelta (K := K) h) x :=
  ⟨(Set.finite_singleton x).subset fun _ hh ↦ by
      by_contra hne; simp [colDelta_apply_ne (Ne.symm hne)] at hh, by
    rw [finsum_eq_single _ x fun _ hh ↦ by simp [colDelta_apply_ne hh.symm]]
    simp [colDelta_apply_self]⟩

/-- Coordinate expansion for columns in the Tychonoff topology on `H → K` over discrete `K`. -/
theorem col_hasSum_pi {H K : Type*} [Ring K] [TopologicalSpace K] [DiscreteTopology K]
    (a : H → K) : HasSum (fun h : H ↦ MulOpposite.op (a h) • colDelta (K := K) h) a :=
  filterHasSum_condition1_iff_hasSum_pi.mp (col_coord_condition1 a)
/-- Coordinate expansion for columns in `FunctSpace H K ℌ` as an `ℌ`-sum. -/
theorem col_filterHasSum {H K : Type*} [Ring K] {ℌ : Filter H} (a : FunctSpace H K ℌ) :
    FilterHasSum ℌ (fun h : H ↦ MulOpposite.op (a h) • colDelta (K := K) h) (a : H → K) := by
  refine ⟨col_coord_condition1 (a : H → K), Filter.mem_of_superset a.zeroSet_mem fun x hx ↦ ?_⟩
  rw [Set.mem_iInter]; intro h; dsimp only
  rw [mem_zeroSet_iff, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  by_cases hxh : x = h
  · subst hxh; rw [mem_zeroSet_iff.mp hx, mul_zero]
  · rw [colDelta_apply_ne hxh, zero_mul]
/-- Coordinate expansion for columns in `FunctSpace H K ℌ` with the linear topology `T(ℌ)`. -/
theorem col_hasSum_functSpace {H K : Type*} [Ring K] {ℌ : Filter H} (a : FunctSpace H K ℌ) :
    HasSum (fun h : H ↦
      (⟨MulOpposite.op (a h) • colDelta (K := K) h, (col_filterHasSum a).zeroSet_mem_term h⟩ :
        FunctSpace H K ℌ)) a := by
  have ha : (⟨(a : H → K), (col_filterHasSum a).zeroSet_mem⟩ : FunctSpace H K ℌ) = a :=
    FunctSpace.ext fun _ ↦ rfl
  simpa only [ha] using (col_filterHasSum a).hasSum_functSpace

end Papers.arxiv_1907_00404

end
