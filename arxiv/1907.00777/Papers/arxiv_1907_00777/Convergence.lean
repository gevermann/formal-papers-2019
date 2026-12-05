module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AR. Murugan, J. Dianavinnarasi, C. Ganesa
   Moorthy, "Statistical convergence of nets through directed sets", arXiv:1907.00777,
   https://arxiv.org/abs/1907.00777, DOI: https://doi.org/10.32323/ujma.539127. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.UniformSpace.StatCauchy
public import Papers.arxiv_1907_00777.Density
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Statistical Convergence of Nets (Murugan–Dianavinnarasi–Moorthy, Section 3)

Formalization of Section 3 of AR. Murugan, J. Dianavinnarasi, and C. Ganesa Moorthy,
*Statistical convergence of nets through directed sets* (`arXiv:1907.00777`), covering
statistical convergence of nets in topological spaces, uniqueness of statistical limits in
Hausdorff spaces, binary and finite product criteria over distinct or common directed sets,
continuity preservation, linearity in topological vector spaces over `ℝ` or `ℂ`, extensions to
topological groups, rings, and algebras, and concrete witnesses over `DivPNat` and `ℕ+`.

## Source correspondence (`main.tex`)

- Definition 3.1 (`ll. 183–185`): `IsStatConvergent`, `isStatConvergent_iff_open`,
  `isStatConvergent_iff_nhds`, `isStatConvergent_of_tendsto`,
  `isStatConvergent_of_tendsto_linearOrder`, `ordinary_not_implies_stat_witness`.
- Proposition 3.2 (`ll. 187–197`): `hasDensity_union_zero`, `isStatConvergent_unique`.
- Proposition 3.3 (`ll. 198–223`): `isStatConvergent_prod_iff`.
- Proposition 3.4 (`ll. 224–242`): `isStatConvergent_common_prod_iff`.
- Remark 3.5 (`ll. 243–245`): `isStatConvergent_pi_prod_iff`, `isStatConvergent_pi_iff`.
- Proposition 3.6 (`ll. 246–250`): `isStatConvergent_comp_continuousAt`.
- Proposition 3.7 (`ll. 251–255`): `isStatConvergent_add_prod`, `isStatConvergent_smul_prod`.
- Proposition 3.8 (`ll. 256–260`): `isStatConvergent_add`, `isStatConvergent_smul`.
- Remark 3.9 (`ll. 261–263`): `isStatConvergent_group_mul_prod`, `isStatConvergent_group_mul`,
  `isStatConvergent_group_inv`, `isStatConvergent_group_div`, `isStatConvergent_ring_mul_prod`,
  `isStatConvergent_ring_mul`, `isStatConvergent_ring_neg`, `isStatConvergent_ring_sub`,
  `isStatConvergent_alg_smul_prod`, `isStatConvergent_alg_smul`.
- Concrete domain witnesses: `divPNat_statConvergent_witness`,
  `pnat_statConvergent_add_smul_witness`.
-/

public section

open Filter PaperLib.Order Set
open scoped Topology PaperLib.Order

namespace Papers.arxiv_1907_00777

/-! ### Definition 3.1: Statistical convergence of nets and ordinary convergence comparison -/

section Definition31

/-- A net `x : D → X` converges statistically to `l : X` if for every open neighborhood `U` of
`l`, the set `{α : D | x α ∉ U}` has asymptotic density `0` in `D` (equivalently
`PaperLib.Filter.TendstoStat x l`). -/
abbrev IsStatConvergent {D X : Type*} [Preorder D] [HasFiniteIic D] [TopologicalSpace X]
    (x : D → X) (l : X) : Prop :=
  PaperLib.Filter.TendstoStat x l

/-- Open-neighborhood criterion for statistical convergence of nets. -/
theorem isStatConvergent_iff_open {D X : Type*} [Preorder D] [HasFiniteIic D]
    [TopologicalSpace X] (x : D → X) (l : X) :
    IsStatConvergent x l ↔
      ∀ U : Set X, IsOpen U → l ∈ U → HasDensity D {α : D | x α ∉ U} 0 :=
  PaperLib.Filter.tendstoStat_iff_forall_isOpen x l

/-- Neighborhood-filter criterion for statistical convergence of nets. -/
theorem isStatConvergent_iff_nhds {D X : Type*} [Preorder D] [HasFiniteIic D]
    [TopologicalSpace X] (x : D → X) (l : X) :
    IsStatConvergent x l ↔ ∀ U ∈ 𝓝 l, HasDensity D {α : D | x α ∉ U} 0 :=
  PaperLib.Filter.tendstoStat_iff_forall_nhds x l

/-- Ordinary net convergence implies statistical convergence whenever every principal upset has
asymptotic density `1`. -/
theorem isStatConvergent_of_tendsto {D X : Type*} [Preorder D] [IsDirectedOrder D]
    [HasFiniteIic D] [TopologicalSpace X] {x : D → X} {l : X}
    (hIci : ∀ γ : D, HasDensity D (Set.Ici γ) 1)
    (hx : Filter.Tendsto x Filter.atTop (𝓝 l)) : IsStatConvergent x l :=
  PaperLib.Filter.TendstoStat.of_tendsto hIci hx

/-- On any linear order with finite downsets and infinite upsets (such as `ℕ+`), ordinary
convergence implies statistical convergence. -/
theorem isStatConvergent_of_tendsto_linearOrder {D X : Type*} [LinearOrder D] [HasFiniteIic D]
    [HasInfiniteIci D] [TopologicalSpace X] {x : D → X} {l : X}
    (hx : Filter.Tendsto x Filter.atTop (𝓝 l)) : IsStatConvergent x l :=
  PaperLib.Filter.TendstoStat.of_tendsto_of_linearOrder hx

/-- Sharpness contrast for directed density bases: on `PaperLib.Order.SpineWithLeaves`, which
satisfies the directed density-base conditions, a net can converge ordinarily to `0` while
converging statistically to `1` and failing to converge statistically to `0`. -/
theorem ordinary_not_implies_stat_witness :
    IsDirectedDensityBase SpineWithLeaves ∧
      let x : SpineWithLeaves → ℝ := fun
        | .spine _ => 0
        | .leaf _ _ => 1
      Filter.Tendsto x Filter.atTop (𝓝 0) ∧
        IsStatConvergent x 1 ∧ ¬ IsStatConvergent x 0 :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    spineWithLeaves_tendsto_not_tendstoStat⟩

end Definition31

/-! ### Proposition 3.2: Density-zero unions and Hausdorff uniqueness -/

section Proposition32

/-- Finite union closure for density-zero sets. -/
theorem hasDensity_union_zero {D : Type*} [Preorder D] [HasFiniteIic D] {A B : Set D}
    (hA : HasDensity D A 0) (hB : HasDensity D B 0) : HasDensity D (A ∪ B) 0 :=
  hA.union_zero hB

/-- Uniqueness of statistical limits in Hausdorff spaces. -/
theorem isStatConvergent_unique {D X : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    [HasFiniteIic D] [TopologicalSpace X] [T2Space X] {x : D → X} {l₁ l₂ : X}
    (h₁ : IsStatConvergent x l₁) (h₂ : IsStatConvergent x l₂) : l₁ = l₂ := by
  by_contra hne
  obtain ⟨U, V, hUo, hVo, hl₁, hl₂, hUV⟩ := t2_separation hne
  have hA : HasDensity D {α : D | x α ∉ U} 0 :=
    (isStatConvergent_iff_open x l₁).mp h₁ U hUo hl₁
  have hB : HasDensity D {α : D | x α ∉ V} 0 :=
    (isStatConvergent_iff_open x l₂).mp h₂ V hVo hl₂
  have hunion : {α : D | x α ∉ U} ∪ {α : D | x α ∉ V} = (Set.univ : Set D) := by
    ext α
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_contra! hnot
    exact hUV.le_bot ⟨hnot.1, hnot.2⟩
  have hzero : HasDensity D (Set.univ : Set D) 0 := by
    rw [← hunion]
    exact hasDensity_union_zero hA hB
  have h01 : (0 : ℝ) = 1 := hzero.unique PaperLib.Order.hasAsymptoticDensity_univ
  norm_num at h01

end Proposition32

/-! ### Propositions 3.3–3.4 and Remark 3.5: Product criteria -/

section ProductTheorems

/-- Statistical convergence of `((x α, y β))` over the product directed set `D₁ × D₂` is
equivalent to coordinatewise statistical convergence. -/
theorem isStatConvergent_prod_iff {D₁ D₂ X Y : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [TopologicalSpace X] [TopologicalSpace Y]
    (x : D₁ → X) (y : D₂ → Y) (lx : X) (ly : Y) :
    IsStatConvergent (fun p : D₁ × D₂ ↦ (x p.1, y p.2)) (lx, ly) ↔
      IsStatConvergent x lx ∧ IsStatConvergent y ly := by
  constructor
  · intro h
    rw [isStatConvergent_iff_open] at h
    refine ⟨(isStatConvergent_iff_open x lx).2 fun U hUo hxU ↦ ?_,
      (isStatConvergent_iff_open y ly).2 fun V hVo hyV ↦ ?_⟩
    · have hprod : HasDensity (D₁ × D₂) ({α : D₁ | x α ∉ U} ×ˢ Set.univ) 0 := by
        simpa [Set.prod_univ] using h (U ×ˢ Set.univ) (hUo.prod isOpen_univ) ⟨hxU, trivial⟩
      exact hprod.of_prod_univ
    · have hprod : HasDensity (D₁ × D₂) (Set.univ ×ˢ {β : D₂ | y β ∉ V}) 0 := by
        simpa [Set.univ_prod] using h (Set.univ ×ˢ V) (isOpen_univ.prod hVo) ⟨trivial, hyV⟩
      exact hprod.of_univ_prod
  · rintro ⟨hx, hy⟩
    rw [isStatConvergent_iff_open]
    intro W hWo hWmem
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hWo lx ly hWmem
    have hA : HasDensity (D₁ × D₂) ({α : D₁ | x α ∉ U} ×ˢ Set.univ) 0 :=
      hasDensity_prod_univ ((isStatConvergent_iff_open x lx).mp hx U hUo hxU)
    have hB : HasDensity (D₁ × D₂) (Set.univ ×ˢ {β : D₂ | y β ∉ V}) 0 :=
      ((isStatConvergent_iff_open y ly).mp hy V hVo hyV).univ_prod
    have hsub : {p : D₁ × D₂ | (x p.1, y p.2) ∉ W} ⊆
        {α : D₁ | x α ∉ U} ×ˢ Set.univ ∪ Set.univ ×ˢ {β : D₂ | y β ∉ V} := by
      rintro ⟨α, β⟩ hp
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
        true_and]
      by_contra! hnot
      exact hp (hUV ⟨hnot.1, hnot.2⟩)
    exact (hasDensity_union_zero hA hB).mono_zero hsub

/-- Statistical convergence of a paired net `(x α, y α)` over a common directed set `D` is
equivalent to coordinatewise statistical convergence. -/
theorem isStatConvergent_common_prod_iff {D X Y : Type*} [Preorder D] [HasFiniteIic D]
    [TopologicalSpace X] [TopologicalSpace Y] (x : D → X) (y : D → Y) (lx : X) (ly : Y) :
    IsStatConvergent (fun α ↦ (x α, y α)) (lx, ly) ↔
      IsStatConvergent x lx ∧ IsStatConvergent y ly := by
  constructor
  · intro h
    rw [isStatConvergent_iff_open] at h
    refine ⟨(isStatConvergent_iff_open x lx).2 fun U hUo hxU ↦ ?_,
      (isStatConvergent_iff_open y ly).2 fun V hVo hyV ↦ ?_⟩
    · simpa [Set.mem_prod] using h (U ×ˢ Set.univ) (hUo.prod isOpen_univ) ⟨hxU, trivial⟩
    · simpa [Set.mem_prod] using h (Set.univ ×ˢ V) (isOpen_univ.prod hVo) ⟨trivial, hyV⟩
  · rintro ⟨hx, hy⟩
    rw [isStatConvergent_iff_open]
    intro W hWo hWmem
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hWo lx ly hWmem
    have hA : HasDensity D {α : D | x α ∉ U} 0 :=
      (isStatConvergent_iff_open x lx).mp hx U hUo hxU
    have hB : HasDensity D {α : D | y α ∉ V} 0 :=
      (isStatConvergent_iff_open y ly).mp hy V hVo hyV
    have hsub : {α : D | (x α, y α) ∉ W} ⊆
        {α : D | x α ∉ U} ∪ {α : D | y α ∉ V} := by
      intro α hα
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      by_contra! hnot
      exact hα (hUV ⟨hnot.1, hnot.2⟩)
    exact (hasDensity_union_zero hA hB).mono_zero hsub

/-- Statistical convergence of a finite dependent product of nets over `∀ i, D i` is equivalent
to coordinatewise statistical convergence. -/
theorem isStatConvergent_pi_prod_iff {ι : Type*} [Finite ι] {D : ι → Type*}
    [∀ i, Preorder (D i)] [∀ i, Nonempty (D i)] [∀ i, IsDirectedOrder (D i)]
    [∀ i, HasFiniteIic (D i)] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (x : ∀ i, D i → X i) (l : ∀ i, X i) :
    IsStatConvergent (fun f : ∀ i, D i ↦ fun i ↦ x i (f i)) l ↔
      ∀ i, IsStatConvergent (x i) (l i) :=
  PaperLib.Filter.tendstoStat_pi_prod_iff x l

/-- Statistical convergence of a finite family of nets indexed by a common directed set `D` is
equivalent to coordinatewise statistical convergence. -/
theorem isStatConvergent_pi_iff {ι D : Type*} [Finite ι] [Preorder D] [HasFiniteIic D]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (x : ∀ i, D → X i) (l : ∀ i, X i) :
    IsStatConvergent (fun α i ↦ x i α) l ↔ ∀ i, IsStatConvergent (x i) (l i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro h i
    rw [isStatConvergent_iff_open] at h ⊢
    intro U hUo hlU
    simpa using h (Function.eval i ⁻¹' U) (hUo.preimage (continuous_apply i)) hlU
  · intro h
    rw [isStatConvergent_iff_open]
    intro W hWo hlW
    rw [isOpen_pi_iff] at hWo
    obtain ⟨s, u, hsu, hsl⟩ := hWo l hlW
    have hden : ∀ i ∈ s, HasDensity D {α : D | x i α ∉ u i} 0 := fun i hi ↦
      (isStatConvergent_iff_open (x i) (l i)).mp (h i) (u i) (hsu i hi).1 (hsu i hi).2
    have hsub : {α : D | (fun i ↦ x i α) ∉ W} ⊆ ⋃ i ∈ s, {α : D | x i α ∉ u i} := by
      intro α hα
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      by_contra! hnot
      exact hα (hsl fun i hi ↦ hnot i hi)
    exact (HasAsymptoticDensity.biUnion_zero s hden).mono_zero hsub

end ProductTheorems

/-! ### Propositions 3.6–3.8: Continuity and topological vector spaces -/

section ContinuityAndTVS

/-- Continuity at the statistical limit preserves statistical convergence. -/
theorem isStatConvergent_comp_continuousAt {D X Y : Type*} [Preorder D] [HasFiniteIic D]
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {x : D → X} {l : X}
    (hf : ContinuousAt f l) (hx : IsStatConvergent x l) :
    IsStatConvergent (fun α ↦ f (x α)) (f l) := by
  rw [isStatConvergent_iff_open]
  intro U hUo hflU
  have hpre : f ⁻¹' U ∈ 𝓝 l := hf.preimage_mem_nhds (hUo.mem_nhds hflU)
  obtain ⟨V, hVU, hVo, hlV⟩ := mem_nhds_iff.mp hpre
  have hsub : {α : D | f (x α) ∉ U} ⊆ {α : D | x α ∉ V} := fun α hα hxV ↦ hα (hVU hxV)
  exact ((isStatConvergent_iff_open x l).mp hx V hVo hlV).mono_zero hsub

/-- Product-net addition preserves statistical convergence in a topological vector space. -/
theorem isStatConvergent_add_prod {D₁ D₂ X : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [AddCommGroup X] [TopologicalSpace X] [ContinuousAdd X]
    {x : D₁ → X} {y : D₂ → X} {lx ly : X}
    (hx : IsStatConvergent x lx) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun p : D₁ × D₂ ↦ x p.1 + y p.2) (lx + ly) :=
  PaperLib.Filter.TendstoStat.add_prod hx hy

/-- Product-net scalar multiplication preserves statistical convergence in a topological vector
space over `ℝ` or `ℂ`. -/
theorem isStatConvergent_smul_prod {D₁ D₂ 𝕜 X : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    {a : D₁ → 𝕜} {y : D₂ → X} {la : 𝕜} {ly : X}
    (ha : IsStatConvergent a la) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun p : D₁ × D₂ ↦ a p.1 • y p.2) (la • ly) :=
  PaperLib.Filter.TendstoStat.smul_prod ha hy

/-- Common-index addition preserves statistical convergence in a topological vector space. -/
theorem isStatConvergent_add {D X : Type*} [Preorder D] [HasFiniteIic D]
    [AddCommGroup X] [TopologicalSpace X] [ContinuousAdd X]
    {x y : D → X} {lx ly : X}
    (hx : IsStatConvergent x lx) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun α ↦ x α + y α) (lx + ly) :=
  PaperLib.Filter.TendstoStat.add hx hy

/-- Common-index scalar multiplication preserves statistical convergence in a topological vector
space over `ℝ` or `ℂ`. -/
theorem isStatConvergent_smul {D 𝕜 X : Type*} [Preorder D] [HasFiniteIic D]
    [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    {a : D → 𝕜} {y : D → X} {la : 𝕜} {ly : X}
    (ha : IsStatConvergent a la) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun α ↦ a α • y α) (la • ly) :=
  PaperLib.Filter.TendstoStat.smul ha hy

end ContinuityAndTVS

/-! ### Remark 3.9: Topological groups, topological rings, and topological algebras -/

section Remark39

/-- Product-net multiplication preserves statistical convergence in a topological group. -/
theorem isStatConvergent_group_mul_prod {D₁ D₂ G : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {x : D₁ → G} {y : D₂ → G} {lx ly : G}
    (hx : IsStatConvergent x lx) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun p : D₁ × D₂ ↦ x p.1 * y p.2) (lx * ly) :=
  PaperLib.Filter.TendstoStat.mul_prod hx hy

/-- Common-index multiplication preserves statistical convergence in a topological group. -/
theorem isStatConvergent_group_mul {D G : Type*} [Preorder D] [HasFiniteIic D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {x y : D → G} {lx ly : G}
    (hx : IsStatConvergent x lx) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun α ↦ x α * y α) (lx * ly) :=
  PaperLib.Filter.TendstoStat.mul hx hy

/-- Inversion preserves statistical convergence in a topological group. -/
theorem isStatConvergent_group_inv {D G : Type*} [Preorder D] [HasFiniteIic D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {x : D → G} {lx : G} (hx : IsStatConvergent x lx) :
    IsStatConvergent (fun α ↦ (x α)⁻¹) lx⁻¹ :=
  PaperLib.Filter.TendstoStat.inv hx

/-- Common-index division preserves statistical convergence in a topological group. -/
theorem isStatConvergent_group_div {D G : Type*} [Preorder D] [HasFiniteIic D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {x y : D → G} {lx ly : G}
    (hx : IsStatConvergent x lx) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun α ↦ x α / y α) (lx / ly) :=
  PaperLib.Filter.TendstoStat.div hx hy

/-- Product-net multiplication preserves statistical convergence in a topological ring. -/
theorem isStatConvergent_ring_mul_prod {D₁ D₂ R : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    {x : D₁ → R} {y : D₂ → R} {lx ly : R}
    (hx : IsStatConvergent x lx) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun p : D₁ × D₂ ↦ x p.1 * y p.2) (lx * ly) :=
  PaperLib.Filter.TendstoStat.mul_prod hx hy

/-- Common-index multiplication preserves statistical convergence in a topological ring. -/
theorem isStatConvergent_ring_mul {D R : Type*} [Preorder D] [HasFiniteIic D]
    [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    {x y : D → R} {lx ly : R}
    (hx : IsStatConvergent x lx) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun α ↦ x α * y α) (lx * ly) :=
  PaperLib.Filter.TendstoStat.mul hx hy

/-- Negation preserves statistical convergence in a topological ring. -/
theorem isStatConvergent_ring_neg {D R : Type*} [Preorder D] [HasFiniteIic D]
    [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    {x : D → R} {lx : R} (hx : IsStatConvergent x lx) :
    IsStatConvergent (fun α ↦ -x α) (-lx) :=
  PaperLib.Filter.TendstoStat.neg hx

/-- Common-index subtraction preserves statistical convergence in a topological ring. -/
theorem isStatConvergent_ring_sub {D R : Type*} [Preorder D] [HasFiniteIic D]
    [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    {x y : D → R} {lx ly : R}
    (hx : IsStatConvergent x lx) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun α ↦ x α - y α) (lx - ly) :=
  PaperLib.Filter.TendstoStat.sub hx hy

/-- Product-net scalar multiplication preserves statistical convergence in a topological
algebra. -/
theorem isStatConvergent_alg_smul_prod {D₁ D₂ R A : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [CommRing R] [Ring A] [Algebra R A]
    [TopologicalSpace R] [TopologicalSpace A] [ContinuousSMul R A]
    {a : D₁ → R} {y : D₂ → A} {la : R} {ly : A}
    (ha : IsStatConvergent a la) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun p : D₁ × D₂ ↦ a p.1 • y p.2) (la • ly) :=
  PaperLib.Filter.TendstoStat.smul_prod ha hy

/-- Common-index scalar multiplication preserves statistical convergence in a topological
algebra. -/
theorem isStatConvergent_alg_smul {D R A : Type*} [Preorder D] [HasFiniteIic D]
    [CommRing R] [Ring A] [Algebra R A]
    [TopologicalSpace R] [TopologicalSpace A] [ContinuousSMul R A]
    {a : D → R} {y : D → A} {la : R} {ly : A}
    (ha : IsStatConvergent a la) (hy : IsStatConvergent y ly) :
    IsStatConvergent (fun α ↦ a α • y α) (la • ly) :=
  PaperLib.Filter.TendstoStat.smul ha hy

end Remark39

/-! ### Non-degenerate intended-domain witnesses (`DivPNat → ℝ` and `ℕ+ → ℝ`) -/

section Witnesses

/-- Concrete non-constant nets on `DivPNat → ℝ` converging statistically to `0` and `1`
respectively, together with their product-net scalar-multiplication limit. -/
theorem divPNat_statConvergent_witness :
    let x : DivPNat → ℝ := fun d ↦ if 2 ∣ (d.val : ℕ) then 1 else 0
    let y : DivPNat → ℝ := fun d ↦ if d = ⟨1⟩ then 1 else 0
    x ⟨1⟩ ≠ x ⟨2⟩ ∧ y ⟨1⟩ ≠ y ⟨2⟩ ∧
      IsStatConvergent x 1 ∧ IsStatConvergent y 0 ∧
        IsStatConvergent (fun p : DivPNat × DivPNat ↦ y p.1 • x p.2) 0 := by
  intro x y
  have hy2 : y ⟨2⟩ = 0 := by
    have hne : (⟨2⟩ : DivPNat) ≠ ⟨1⟩ := by
      intro h; have hv := congrArg (fun d : DivPNat ↦ (d.val : ℕ)) h; norm_num at hv
    simp [y, hne]
  have hx_conv : IsStatConvergent x 1 := by
    rw [isStatConvergent_iff_open]
    intro U _ h1U
    have hcompl : HasDensity DivPNat (Set.Ici (⟨2⟩ : DivPNat))ᶜ 0 := by
      simpa only [sub_self] using (divPNat_hasDensity_Ici_one ⟨2⟩).compl
    refine hcompl.mono_zero fun d hd hd_mem ↦ ?_
    have hxd : x d = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ((DivPNat.le_iff ⟨2⟩ d).mp hd_mem) h
    exact hd (hxd ▸ h1U)
  have hy_conv : IsStatConvergent y 0 := by
    rw [isStatConvergent_iff_open]
    intro U _ h0U
    have hfin : HasDensity DivPNat ({⟨1⟩} : Set DivPNat) 0 :=
      hasAsymptoticDensity_zero_of_finite (Set.finite_singleton (⟨1⟩ : DivPNat))
    refine hfin.mono_zero fun d hd ↦ ?_
    by_contra hne
    have hyd : y d = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
    exact hd (hyd ▸ h0U)
  refine ⟨by simp [x], by simp [y, hy2], hx_conv, hy_conv, ?_⟩
  simpa only [zero_smul] using isStatConvergent_smul_prod hy_conv hx_conv

private lemma hasDensity_isSquare_pnat_zero :
    HasDensity ℕ+ {n : ℕ+ | IsSquare (n : ℕ)} 0 := by
  let S : Set ℕ+ := {n : ℕ+ | IsSquare (n : ℕ)}
  change HasAsymptoticDensity ℕ+ S 0
  rw [hasAsymptoticDensity_iff]
  refine squeeze_zero (empiricalDensity_nonneg ℕ+ S)
    (g := fun m : ℕ+ ↦ 1 / ((Nat.sqrt (m : ℕ) : ℝ))) (fun m ↦ ?_) ?_
  · let f : ℕ → ℕ+ := fun k ↦ if hk : 0 < k * k then ⟨k * k, hk⟩ else 1
    have hsub : S ∩ Set.Iic m ⊆ ((Finset.Icc 1 (Nat.sqrt (m : ℕ))).image f : Finset ℕ+) := by
      intro n ⟨⟨k, hk⟩, hnm⟩
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        subst hk_eq; simp at hk
      have hnm_nat : (n : ℕ) ≤ (m : ℕ) := hnm
      have hk_le : k ≤ Nat.sqrt (m : ℕ) := Nat.le_sqrt.mpr (by simpa [hk] using hnm_nat)
      have hfn : f k = n := by
        have hkk : 0 < k * k := Nat.mul_pos hk_pos hk_pos
        apply PNat.coe_injective; simp [f, hkk, hk]
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hfn⟩)
    have hcard_le : (S ∩ Set.Iic m).ncard ≤ Nat.sqrt (m : ℕ) := by
      calc (S ∩ Set.Iic m).ncard
          ≤ (((Finset.Icc 1 (Nat.sqrt (m : ℕ))).image f : Finset ℕ+) : Set ℕ+).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = ((Finset.Icc 1 (Nat.sqrt (m : ℕ))).image f).card := Set.ncard_coe_finset _
        _ ≤ (Finset.Icc 1 (Nat.sqrt (m : ℕ))).card := Finset.card_image_le
        _ = Nat.sqrt (m : ℕ) := by rw [Nat.card_Icc]; omega
    have hsqrt_pos : (0 : ℝ) < (Nat.sqrt (m : ℕ) : ℝ) := by
      rw [Nat.cast_pos, Nat.sqrt_pos]; exact m.pos
    rw [empiricalDensity_def, ncard_Iic_pnat]
    have hnum : ((S ∩ Set.Iic m).ncard : ℝ) ≤ (Nat.sqrt (m : ℕ) : ℝ) := by exact_mod_cast hcard_le
    have hden : (Nat.sqrt (m : ℕ) : ℝ) * (Nat.sqrt (m : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.sqrt_le (m : ℕ)
    calc ((S ∩ Set.Iic m).ncard : ℝ) / (m : ℝ)
        ≤ (Nat.sqrt (m : ℕ) : ℝ) / (m : ℝ) := by gcongr
      _ ≤ (Nat.sqrt (m : ℕ) : ℝ) / ((Nat.sqrt (m : ℕ) : ℝ) * (Nat.sqrt (m : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left hsqrt_pos.le (mul_pos hsqrt_pos hsqrt_pos) hden
      _ = 1 / (Nat.sqrt (m : ℕ) : ℝ) := by field_simp [hsqrt_pos.ne']
  · refine (tendsto_const_div_atTop_nhds_zero_nat 1).comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨⟨b * b + 1, Nat.succ_pos _⟩, fun m hm ↦
      Nat.le_sqrt.mpr (Nat.le_trans (Nat.le_succ _) (hm : b * b + 1 ≤ (m : ℕ)))⟩

private lemma exists_ge_square_pnat (N : ℕ+) : ∃ m : ℕ+, N ≤ m ∧ IsSquare (m : ℕ) := by
  let m : ℕ+ := ⟨((N : ℕ) + 1) * ((N : ℕ) + 1), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
  exact ⟨m, by change (N : ℕ) ≤ ((N : ℕ) + 1) * ((N : ℕ) + 1); nlinarith, ⟨(N : ℕ) + 1, rfl⟩⟩

/-- Concrete non-degenerate `ℕ+ → ℝ` witness exercising statistical addition and scalar
multiplication: the indicator net of squares converges statistically to `0` without converging
ordinarily, yielding a linear combination that converges statistically to `1` without converging
ordinarily. -/
theorem pnat_statConvergent_add_smul_witness :
    let s : ℕ+ → ℝ := fun n ↦ if IsSquare (n : ℕ) then 1 else 0
    let a : ℕ+ → ℝ := fun n ↦ 2 + 1 / (n : ℝ)
    let y : ℕ+ → ℝ := fun n ↦ 1 - 1 / (n : ℝ)
    let z : ℕ+ → ℝ := fun n ↦ a n • s n + y n
    IsStatConvergent s 0 ∧ ¬ Filter.Tendsto s Filter.atTop (𝓝 0) ∧
      IsStatConvergent z 1 ∧ ¬ Filter.Tendsto z Filter.atTop (𝓝 1) := by
  intro s a y z
  have hs_stat : IsStatConvergent s 0 := by
    rw [isStatConvergent_iff_open]
    intro U _ h0U
    refine hasDensity_isSquare_pnat_zero.mono_zero fun n hn ↦ ?_
    by_contra hnsq
    have hsn : s n = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnsq
    exact hn (hsn ▸ h0U)
  have hs_not_ord : ¬ Filter.Tendsto s Filter.atTop (𝓝 0) := by
    intro hord
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hord (Metric.ball_mem_nhds 0 one_pos))
    obtain ⟨m, hm_ge, hsq⟩ := exists_ge_square_pnat N
    have hsm : s m = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hsq h
    have hlt := hN m hm_ge
    rw [hsm, Metric.mem_ball, Real.dist_eq, sub_zero, abs_one] at hlt
    exact lt_irrefl (1 : ℝ) hlt
  have hinv_tend : Filter.Tendsto (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨b + 1, Nat.succ_pos _⟩, fun n hn ↦
        Nat.le_trans (Nat.le_succ b) hn⟩)
  have ha_tend : Filter.Tendsto a Filter.atTop (𝓝 2) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv_tend
  have hy_tend : Filter.Tendsto y Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv_tend
  have hz_stat : IsStatConvergent z 1 := by
    simpa only [smul_zero, zero_add] using
      isStatConvergent_add (isStatConvergent_smul
        (isStatConvergent_of_tendsto_linearOrder ha_tend) hs_stat)
        (isStatConvergent_of_tendsto_linearOrder hy_tend)
  have hz_not_ord : ¬ Filter.Tendsto z Filter.atTop (𝓝 1) := by
    intro hord
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hord (Metric.ball_mem_nhds 1 one_pos))
    obtain ⟨m, hm_ge, hsq⟩ := exists_ge_square_pnat N
    have hsm : s m = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hsq h
    have hzm : z m = 3 := by simp only [z, a, y, hsm, smul_eq_mul, mul_one]; ring
    have hlt := hN m hm_ge
    rw [hzm, Metric.mem_ball, Real.dist_eq] at hlt
    norm_num at hlt
  exact ⟨hs_stat, hs_not_ord, hz_stat, hz_not_ord⟩

end Witnesses

end Papers.arxiv_1907_00777
