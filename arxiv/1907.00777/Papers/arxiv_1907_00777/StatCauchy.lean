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
public import Papers.arxiv_1907_00777.Convergence
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Statistically Cauchy Nets (Murugan–Dianavinnarasi–Moorthy, Section 4)

Formalization of Section 4 of AR. Murugan, J. Dianavinnarasi, and C. Ganesa Moorthy,
*Statistical convergence of nets through directed sets* (`arXiv:1907.00777`), covering
statistically Cauchy nets in uniform spaces, comparison with Cauchy and (statistically)
convergent nets, the `D × D` diagonal characterization, product criteria over distinct directed
sets (including condition `(*)` and its sharpness witness on `ℕ+ × SpineWithLeaves`) and over a
common directed set, uniform-continuity preservation, neighborhood-of-zero characterizations in
uniform and topological additive groups, algebraic closure in topological vector spaces over `ℝ`
or `ℂ`, and concrete witnesses on `DivPNat → ℝ` and `ℕ+ → ℝ`.

## Source correspondence (`main.tex`)

- Definition 4.1 (`ll. 266–272`): `IsStatCauchyNet`, `isStatCauchyNet_iff`.
- Unnumbered Remark (`l. 273`): `isStatCauchyNet_of_cauchy`, `isStatCauchyNet_of_tendsto`.
- Proposition 4.2 (`ll. 274–279`): `isStatCauchyNet_of_isStatConvergent`.
- Proposition 4.3 (`ll. 281–297`): `isStatCauchyNet_prod_diag`, `isStatCauchyNet_iff_prod`.
- Proposition 4.4 (`ll. 298–308`): `isStatCauchyNet_prod`, `isStatCauchyNet_fst_of_prod`,
  `isStatCauchyNet_snd_of_prod`, `isStatCauchyNet_prod_iff`, `isStatCauchyNet_pi_prod_iff`,
  `isStatCauchyNet_prod_sharpness`.
- Proposition 4.5 (`ll. 309–322`): `isStatCauchyNet_common_prod_iff`.
- Proposition 4.6 (`ll. 323–327`): `isStatCauchyNet_comp_uniformContinuous`.
- Remark 4.7 (`ll. 328–335`): `isStatCauchyNet_iff_nhds_zero`,
  `isStatCauchyNet_iff_nhds_zero_tvs`.
- Proposition 4.8 (`ll. 336–340`): `isStatCauchyNet_add_prod`, `isStatCauchyNet_smul_const`,
  `isStatCauchyNet_const_smul`.
- Proposition 4.9 (`ll. 341–345`): `isStatCauchyNet_add`, `isStatCauchyNet_neg`,
  `isStatCauchyNet_sub`.
- Concrete domain witnesses: `divPNat_statCauchy_witness`,
  `pnat_negOnePow_not_isStatCauchyNet`, `pnat_square_statCauchy_not_cauchy_witness`.

## Source wording note

In Remark 4.7 (`main.tex:329`), the compiled text writes "is Cauchy in `X`" as a minor wording
typo for "is statistically Cauchy in `X`", as shown by the asymptotic-density zero condition on
`l. 332` and its application in Propositions 4.8 and 4.9.
-/

public section

namespace Papers.arxiv_1907_00777

open Filter PaperLib.Order Set
open scoped Topology Uniformity PaperLib.Order

/-! ### Definition 4.1, Unnumbered Remark & Proposition 4.2: Statistically Cauchy nets -/

section Definition41AndProp42

/-- A net `x : D → X` in a uniform space `X` is statistically Cauchy if for every entourage
`U ∈ 𝓤 X`, there exists `γ : D` such that `{α : D | γ ≤ α ∧ (x α, x γ) ∉ U}` has asymptotic
density `0` in `D`. -/
abbrev IsStatCauchyNet {D X : Type*} [Preorder D] [HasFiniteIic D] [UniformSpace X]
    (x : D → X) : Prop :=
  PaperLib.UniformSpace.IsStatCauchy x

/-- Unfolding characterization of `IsStatCauchyNet` in terms of `HasDensity`. -/
theorem isStatCauchyNet_iff {D X : Type*} [Preorder D] [HasFiniteIic D] [UniformSpace X]
    (x : D → X) :
    IsStatCauchyNet x ↔
      ∀ U ∈ 𝓤 X, ∃ γ : D, HasDensity D {α : D | γ ≤ α ∧ (x α, x γ) ∉ U} 0 :=
  PaperLib.UniformSpace.isStatCauchy_iff x

/-- Every Cauchy net in a uniform space is statistically Cauchy. -/
theorem isStatCauchyNet_of_cauchy {D X : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    [HasFiniteIic D] [UniformSpace X] {x : D → X}
    (hx : Cauchy (Filter.map x Filter.atTop)) :
    IsStatCauchyNet x :=
  PaperLib.UniformSpace.IsStatCauchy.of_cauchy hx

/-- Every ordinarily convergent net in a uniform space is statistically Cauchy. -/
theorem isStatCauchyNet_of_tendsto {D X : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    [HasFiniteIic D] [UniformSpace X] {x : D → X} {l : X}
    (hx : Filter.Tendsto x Filter.atTop (𝓝 l)) :
    IsStatCauchyNet x :=
  PaperLib.UniformSpace.IsStatCauchy.of_tendsto hx

/-- Every statistically convergent net in a uniform space is statistically Cauchy. -/
theorem isStatCauchyNet_of_isStatConvergent {D X : Type*} [Preorder D] [Nonempty D]
    [IsDirectedOrder D] [HasFiniteIic D] [UniformSpace X] {x : D → X} {l : X}
    (hx : IsStatConvergent x l) : IsStatCauchyNet x :=
  hx.isStatCauchy

end Definition41AndProp42

/-! ### Proposition 4.3: Diagonal product characterization -/

section Proposition43

/-- If `x : D → X` is statistically Cauchy, then for every entourage `U ∈ 𝓤 X`, there exists
`γ : D` such that `{(α, β) ∈ D × D | γ ≤ α ∧ γ ≤ β ∧ (x α, x β) ∉ U}` has asymptotic density
`0` in `D × D`. -/
theorem isStatCauchyNet_prod_diag {D X : Type*} [Preorder D] [HasFiniteIic D] [UniformSpace X]
    {x : D → X} (hx : IsStatCauchyNet x) :
    ∀ U ∈ 𝓤 X, ∃ γ : D,
      HasDensity (D × D) {p : D × D | γ ≤ p.1 ∧ γ ≤ p.2 ∧ (x p.1, x p.2) ∉ U} 0 := by
  intro U hU
  obtain ⟨V, hV, hVsym, hVcomp⟩ := comp_symm_mem_uniformity_sets hU
  obtain ⟨γ, hγ⟩ := hx V hV
  let E : Set D := {α : D | γ ≤ α ∧ (x α, x γ) ∉ V}
  refine ⟨γ, ?_⟩
  have hsub : {p : D × D | γ ≤ p.1 ∧ γ ≤ p.2 ∧ (x p.1, x p.2) ∉ U} ⊆
      (E ×ˢ Set.univ) ∪ (Set.univ ×ˢ E) := by
    rintro ⟨α, β⟩ ⟨hγα, hγβ, hnot⟩
    by_cases hα : (x α, x γ) ∈ V
    · right
      refine ⟨trivial, hγβ, fun hβ ↦ hnot ?_⟩
      exact hVcomp (SetRel.prodMk_mem_comp hα (hVsym.symm _ _ hβ))
    · left
      exact ⟨⟨hγα, hα⟩, trivial⟩
  exact ((hasDensity_prod_univ hγ).union_zero hγ.univ_prod).mono_zero hsub

/-- Full bidirectional `D × D` diagonal characterization of statistically Cauchy nets. -/
theorem isStatCauchyNet_iff_prod {D X : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    [HasFiniteIic D] [UniformSpace X] (x : D → X) :
    IsStatCauchyNet x ↔
      ∀ U ∈ 𝓤 X, ∃ γ : D,
        HasDensity (D × D) {p : D × D | γ ≤ p.1 ∧ γ ≤ p.2 ∧ (x p.1, x p.2) ∉ U} 0 :=
  PaperLib.UniformSpace.isStatCauchy_iff_prod x

end Proposition43

/-! ### Propositions 4.4–4.5: Product criteria and sharpness -/

section ProductCriteria

/-- Unconditional sufficiency: if `x : D₁ → X` and `y : D₂ → Y` are statistically Cauchy, then
the paired net `(p ↦ (x p.1, y p.2))` over `D₁ × D₂` is statistically Cauchy. -/
theorem isStatCauchyNet_prod {D₁ D₂ X Y : Type*}
    [Preorder D₁] [HasFiniteIic D₁] [Preorder D₂] [HasFiniteIic D₂]
    [UniformSpace X] [UniformSpace Y] {x : D₁ → X} {y : D₂ → Y}
    (hx : IsStatCauchyNet x) (hy : IsStatCauchyNet y) :
    IsStatCauchyNet (fun p : D₁ × D₂ ↦ (x p.1, y p.2)) :=
  hx.prodMk_prod hy

/-- Necessity for the first factor: if `(p ↦ (x p.1, y p.2))` is statistically Cauchy over
`D₁ × D₂` and `D₂` satisfies condition `(*)`, then `x` is statistically Cauchy. -/
theorem isStatCauchyNet_fst_of_prod {D₁ D₂ X Y : Type*}
    [Preorder D₁] [HasFiniteIic D₁] [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂]
    [HasFiniteIic D₂] [SatisfiesConditionStar D₂]
    [UniformSpace X] [UniformSpace Y] {x : D₁ → X} {y : D₂ → Y}
    (hxy : IsStatCauchyNet (fun p : D₁ × D₂ ↦ (x p.1, y p.2))) :
    IsStatCauchyNet x :=
  hxy.fst_of_prodMk_prod

/-- Necessity for the second factor: if `(p ↦ (x p.1, y p.2))` is statistically Cauchy over
`D₁ × D₂` and `D₁` satisfies condition `(*)`, then `y` is statistically Cauchy. -/
theorem isStatCauchyNet_snd_of_prod {D₁ D₂ X Y : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [SatisfiesConditionStar D₁] [Preorder D₂] [HasFiniteIic D₂]
    [UniformSpace X] [UniformSpace Y] {x : D₁ → X} {y : D₂ → Y}
    (hxy : IsStatCauchyNet (fun p : D₁ × D₂ ↦ (x p.1, y p.2))) :
    IsStatCauchyNet y :=
  hxy.snd_of_prodMk_prod

/-- Binary product equivalence when both directed sets `D₁` and `D₂` satisfy condition `(*)`. -/
theorem isStatCauchyNet_prod_iff {D₁ D₂ X Y : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [SatisfiesConditionStar D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [SatisfiesConditionStar D₂]
    [UniformSpace X] [UniformSpace Y] (x : D₁ → X) (y : D₂ → Y) :
    IsStatCauchyNet (fun p : D₁ × D₂ ↦ (x p.1, y p.2)) ↔
      IsStatCauchyNet x ∧ IsStatCauchyNet y :=
  PaperLib.UniformSpace.isStatCauchy_prodMk_prod_iff x y

/-- Finite Cartesian product equivalence when every factor directed set satisfies condition
`(*)`. -/
theorem isStatCauchyNet_pi_prod_iff {ι : Type*} [Finite ι]
    {D : ι → Type*} [∀ i, Preorder (D i)] [∀ i, Nonempty (D i)]
    [∀ i, IsDirectedOrder (D i)] [∀ i, HasFiniteIic (D i)]
    [∀ i, SatisfiesConditionStar (D i)]
    {X : ι → Type*} [∀ i, UniformSpace (X i)] (x : ∀ i, D i → X i) :
    IsStatCauchyNet (fun f : ∀ i, D i ↦ fun i ↦ x i (f i)) ↔
      ∀ i, IsStatCauchyNet (x i) :=
  PaperLib.UniformSpace.isStatCauchy_pi_prod_iff x

/-- Sharpness witness for the necessity direction of the product criterion: both `ℕ+` and
`SpineWithLeaves` satisfy the standing directed density-base conditions, `SpineWithLeaves` fails
condition `(*)`, the product net `(((-1 : ℝ) ^ (n : ℕ), 0))` on `ℕ+ × SpineWithLeaves` is
statistically Cauchy, yet its first marginal `n ↦ (-1 : ℝ) ^ (n : ℕ)` is not statistically
Cauchy. -/
theorem isStatCauchyNet_prod_sharpness :
    IsDirectedDensityBase ℕ+ ∧ IsDirectedDensityBase SpineWithLeaves ∧
      ¬ SatisfiesConditionStar SpineWithLeaves ∧
      let x : ℕ+ → ℝ := fun n ↦ (-1 : ℝ) ^ (n : ℕ)
      let y : SpineWithLeaves → ℝ := fun _ ↦ 0
      IsStatCauchyNet (fun p : ℕ+ × SpineWithLeaves ↦ (x p.1, y p.2)) ∧
        ¬ IsStatCauchyNet x :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    not_hasPosUpperUpsetDensity_spineWithLeaves,
    PaperLib.UniformSpace.isStatCauchy_prodMk_pnat_spineWithLeaves_and_not_fst⟩

/-- Unconditional equivalence for a paired net `(α ↦ (x α, y α))` over a common directed set
`D`. -/
theorem isStatCauchyNet_common_prod_iff {D X Y : Type*}
    [Preorder D] [Nonempty D] [IsDirectedOrder D] [HasFiniteIic D]
    [UniformSpace X] [UniformSpace Y] (x : D → X) (y : D → Y) :
    IsStatCauchyNet (fun α ↦ (x α, y α)) ↔ IsStatCauchyNet x ∧ IsStatCauchyNet y :=
  PaperLib.UniformSpace.isStatCauchy_prodMk_iff x y

end ProductCriteria

/-! ### Propositions 4.6, Remark 4.7, Propositions 4.8–4.9: Uniform continuity & TVS closure -/

section UniformAndTVS

/-- Uniformly continuous maps preserve statistically Cauchy nets. -/
theorem isStatCauchyNet_comp_uniformContinuous {D X Y : Type*} [Preorder D] [HasFiniteIic D]
    [UniformSpace X] [UniformSpace Y] {f : X → Y} (hf : UniformContinuous f) {x : D → X}
    (hx : IsStatCauchyNet x) : IsStatCauchyNet (fun α ↦ f (x α)) :=
  PaperLib.UniformContinuous.isStatCauchy hf hx

/-- Neighborhood-of-zero characterization of statistically Cauchy nets in a uniform additive
group. -/
theorem isStatCauchyNet_iff_nhds_zero {D X : Type*} [Preorder D] [HasFiniteIic D]
    [AddGroup X] [UniformSpace X] [IsUniformAddGroup X] (x : D → X) :
    IsStatCauchyNet x ↔
      ∀ U ∈ 𝓝 (0 : X), ∃ γ : D, HasDensity D {α : D | γ ≤ α ∧ x α - x γ ∉ U} 0 :=
  PaperLib.UniformSpace.isStatCauchy_iff_nhds_zero x

/-- Neighborhood-of-zero characterization of statistically Cauchy nets in a topological additive
group equipped with its canonical right uniformity `IsTopologicalAddGroup.rightUniformSpace`.
(This formalizes the intended "statistically Cauchy" statement corresponding to the minor
"Cauchy" wording slip in the source remark.) -/
theorem isStatCauchyNet_iff_nhds_zero_tvs {D X : Type*} [Preorder D] [HasFiniteIic D]
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] (x : D → X) :
    @IsStatCauchyNet D X _ _ (IsTopologicalAddGroup.rightUniformSpace X) x ↔
      ∀ U ∈ 𝓝 (0 : X), ∃ γ : D, HasDensity D {α : D | γ ≤ α ∧ x α - x γ ∉ U} 0 := by
  simpa only [sub_eq_add_neg] using
    PaperLib.UniformSpace.isStatCauchy_iff_nhds_zero_of_isTopologicalAddGroup x

/-- Product-net addition preserves statistical Cauchyness in a uniform additive group (in
particular, in a topological vector space). -/
theorem isStatCauchyNet_add_prod {D₁ D₂ X : Type*}
    [Preorder D₁] [HasFiniteIic D₁] [Preorder D₂] [HasFiniteIic D₂]
    [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    {x : D₁ → X} {y : D₂ → X}
    (hx : IsStatCauchyNet x) (hy : IsStatCauchyNet y) :
    IsStatCauchyNet (fun p : D₁ × D₂ ↦ x p.1 + y p.2) :=
  hx.add_prod hy

/-- Scaling a fixed vector by a statistically Cauchy net of scalars is statistically Cauchy in a
topological vector space over `ℝ` or `ℂ`. -/
theorem isStatCauchyNet_smul_const {D₁ 𝕜 X : Type*} [Preorder D₁] [HasFiniteIic D₁]
    [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    {a : D₁ → 𝕜} (ha : IsStatCauchyNet a) (x : X) :
    IsStatCauchyNet (fun α ↦ a α • x) :=
  ha.smul_const x

/-- Scaling a statistically Cauchy net by a fixed scalar is statistically Cauchy in a
topological vector space over `ℝ` or `ℂ`. -/
theorem isStatCauchyNet_const_smul {D₁ 𝕜 X : Type*} [Preorder D₁] [HasFiniteIic D₁]
    [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    (a : 𝕜) {x : D₁ → X} (hx : IsStatCauchyNet x) :
    IsStatCauchyNet (fun α ↦ a • x α) :=
  hx.const_smul a

/-- Common-index addition preserves statistical Cauchyness in a uniform additive group (in
particular, in a topological vector space). -/
theorem isStatCauchyNet_add {D X : Type*}
    [Preorder D] [Nonempty D] [IsDirectedOrder D] [HasFiniteIic D]
    [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    {x y : D → X} (hx : IsStatCauchyNet x) (hy : IsStatCauchyNet y) :
    IsStatCauchyNet (fun α ↦ x α + y α) :=
  hx.add hy

/-- Negation preserves statistical Cauchyness in a uniform additive group. -/
theorem isStatCauchyNet_neg {D X : Type*} [Preorder D] [HasFiniteIic D]
    [AddGroup X] [UniformSpace X] [IsUniformAddGroup X]
    {x : D → X} (hx : IsStatCauchyNet x) :
    IsStatCauchyNet (fun α ↦ -x α) :=
  hx.neg

/-- Common-index subtraction preserves statistical Cauchyness in a uniform additive group. -/
theorem isStatCauchyNet_sub {D X : Type*}
    [Preorder D] [Nonempty D] [IsDirectedOrder D] [HasFiniteIic D]
    [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    {x y : D → X} (hx : IsStatCauchyNet x) (hy : IsStatCauchyNet y) :
    IsStatCauchyNet (fun α ↦ x α - y α) :=
  hx.sub hy

end UniformAndTVS

/-! ### Non-degenerate intended-domain witnesses (`DivPNat → ℝ` and `ℕ+ → ℝ`) -/

section Witnesses

/-- Concrete non-constant nets on `DivPNat → ℝ` that are statistically Cauchy, together with
closure under product addition, scalar multiplication, and common-index subtraction. -/
theorem divPNat_statCauchy_witness :
    let x : DivPNat → ℝ := fun d ↦ if 2 ∣ (d.val : ℕ) then 1 else 0
    let y : DivPNat → ℝ := fun d ↦ if d = ⟨1⟩ then 1 else 0
    x ⟨1⟩ ≠ x ⟨2⟩ ∧ y ⟨1⟩ ≠ y ⟨2⟩ ∧
      IsStatCauchyNet x ∧ IsStatCauchyNet y ∧
        IsStatCauchyNet (fun p : DivPNat × DivPNat ↦ x p.1 + y p.2) ∧
        IsStatCauchyNet (fun d : DivPNat ↦ (2 : ℝ) • x d - y d) := by
  intro x y
  rcases divPNat_statConvergent_witness with ⟨hx_ne, hy_ne, hx_conv, hy_conv, _⟩
  have hx_cauchy : IsStatCauchyNet x := isStatCauchyNet_of_isStatConvergent hx_conv
  have hy_cauchy : IsStatCauchyNet y := isStatCauchyNet_of_isStatConvergent hy_conv
  refine ⟨hx_ne, hy_ne, hx_cauchy, hy_cauchy, isStatCauchyNet_add_prod hx_cauchy hy_cauchy, ?_⟩
  exact isStatCauchyNet_sub (isStatCauchyNet_const_smul (2 : ℝ) hx_cauchy) hy_cauchy

/-- Concrete non-statistically-Cauchy net on `ℕ+ → ℝ`: the alternating sequence
`n ↦ (-1 : ℝ) ^ (n : ℕ)` fails to be statistically Cauchy. -/
theorem pnat_negOnePow_not_isStatCauchyNet :
    ¬ IsStatCauchyNet (fun n : ℕ+ ↦ (-1 : ℝ) ^ (n : ℕ)) :=
  PaperLib.UniformSpace.isStatCauchy_prodMk_pnat_spineWithLeaves_and_not_fst.2

/-- Concrete separation on `ℕ+ → ℝ`: the indicator net of squares is statistically Cauchy
without being ordinarily Cauchy. -/
theorem pnat_square_statCauchy_not_cauchy_witness :
    let s : ℕ+ → ℝ := fun n ↦ if IsSquare (n : ℕ) then 1 else 0
    IsStatCauchyNet s ∧ ¬ Cauchy (Filter.map s Filter.atTop) := by
  intro s
  have hs_stat : IsStatCauchyNet s :=
    isStatCauchyNet_of_isStatConvergent pnat_statConvergent_add_smul_witness.1
  refine ⟨hs_stat, fun hcauchy ↦ ?_⟩
  rw [cauchy_map_iff, Filter.tendsto_def] at hcauchy
  have hmem : {p : ℕ+ × ℕ+ | (s p.1, s p.2) ∈ {q : ℝ × ℝ | dist q.1 q.2 < 1}} ∈
      (Filter.atTop : Filter ℕ+) ×ˢ Filter.atTop :=
    hcauchy.2 {q : ℝ × ℝ | dist q.1 q.2 < 1} (Metric.dist_mem_uniformity zero_lt_one)
  rw [Filter.prod_atTop_atTop_eq, Filter.mem_atTop_sets] at hmem
  obtain ⟨⟨N₁, N₂⟩, hN⟩ := hmem
  let k : ℕ := max (N₁ : ℕ) (N₂ : ℕ) + 2
  have hN1_le_k : (N₁ : ℕ) ≤ k := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  have hN2_le_k : (N₂ : ℕ) ≤ k := le_trans (le_max_right _ _) (Nat.le_add_right _ _)
  let m : ℕ+ := ⟨k * k, Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
  let n : ℕ+ := ⟨k * k + 1, Nat.succ_pos _⟩
  have hm_ge : N₁ ≤ m := by
    change (N₁ : ℕ) ≤ k * k
    exact hN1_le_k.trans (Nat.le_mul_self k)
  have hn_ge : N₂ ≤ n := by
    change (N₂ : ℕ) ≤ k * k + 1
    exact hN2_le_k.trans ((Nat.le_mul_self k).trans (Nat.le_succ _))
  have hsm : s m = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h
  have hnsq : ¬ IsSquare (n : ℕ) := by
    rintro ⟨r, hr⟩
    have hr_nat : k * k + 1 = r * r := hr
    rcases le_or_gt r k with hr_le | hr_lt
    · have : r * r ≤ k * k := Nat.mul_le_mul hr_le hr_le
      omega
    · have hk1 : k + 1 ≤ r := hr_lt
      have hk_pos : 1 ≤ k := by omega
      have : (k + 1) * (k + 1) ≤ r * r := Nat.mul_le_mul hk1 hk1
      nlinarith
  have hsn : s n = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnsq
  have hdist := hN (m, n) ⟨hm_ge, hn_ge⟩
  simp only [Set.mem_ofPred_eq, hsm, hsn, Real.dist_eq] at hdist
  norm_num at hdist

end Witnesses

end Papers.arxiv_1907_00777
