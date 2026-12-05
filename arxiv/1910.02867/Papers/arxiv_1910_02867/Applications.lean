module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Hamada and Shunsuke Ichiki,
   "Characterization of the equality of weak efficiency and efficiency on convex free disposal
   hulls", arXiv:1910.02867 (arXiv math.OC, submitted 2019-10-07, updated 2021-03-05; staged
   TeX main.tex), https://arxiv.org/abs/1910.02867. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_02867.MainCharacterization

/-!
# Applications of the Weak-Efficiency / Efficiency Characterization

This module formalizes Sections 5 and 6 of `main.tex` (`arXiv:1910.02867`, submitted 2019-10-07,
updated 2021-03-05), developing strictly efficient solutions, the auxiliary convexity and
subproblem-injectivity lemmas (Lemmas 5.1–5.3), and the four mathematical applications to convex
and strongly convex multi-objective optimization problems (Corollaries 6.1–6.4):

- **Strictly efficient solutions (Section 6)**: `IsStrictlyEfficient`, `strictlyParetoSet`,
  `IsStrictlyEfficient.isEfficient`, `IsEfficient.isStrictlyEfficient_of_injOn`,
  `strictlyParetoSet_subset_paretoSet`, and `strictlyParetoSet_eq_paretoSet_of_injOn`.
- **Convexity of free disposal hulls and injectivity criteria (Lemmas 5.1–5.3)**:
  `IsStronglyConvexMap`, `convex_upperImage_of_convexOn`, `convex_upperImage_image_of_convexOn`,
  `paretoSet_subproblemObj_subset_of_injOn`, `paretoSet_orderedSubproblemObj_subset_of_injOn`,
  `injOn_paretoSet_of_forall_strongConvexOn`, and `injOn_paretoSet_of_isStronglyConvexMap`.
- **Applications to convex and strongly convex optimization (Corollaries 6.1–6.4)**:
  `weakParetoSet_eq_paretoSet_iff_of_convex_image`,
  `weakParetoSet_eq_paretoSet_iff_of_convexOn`,
  `weakParetoSet_eq_paretoSet_iff_of_convex_constrained`, and
  `weakParetoSet_eq_paretoSet_eq_strictlyParetoSet_of_isStronglyConvexMap`.

## Main declarations

- `Papers.arxiv_1910_02867.IsStrictlyEfficient`, `Papers.arxiv_1910_02867.strictlyParetoSet`,
  `Papers.arxiv_1910_02867.strictlyParetoSet_eq_paretoSet_of_injOn`,
  `Papers.arxiv_1910_02867.IsStronglyConvexMap`.
- `Papers.arxiv_1910_02867.convex_upperImage_of_convexOn`,
  `Papers.arxiv_1910_02867.paretoSet_subproblemObj_subset_of_injOn`,
  `Papers.arxiv_1910_02867.injOn_paretoSet_of_forall_strongConvexOn`,
  `Papers.arxiv_1910_02867.injOn_paretoSet_of_isStronglyConvexMap`.
- `Papers.arxiv_1910_02867.weakParetoSet_eq_paretoSet_iff_of_convex_image`,
  `Papers.arxiv_1910_02867.weakParetoSet_eq_paretoSet_iff_of_convexOn`,
  `Papers.arxiv_1910_02867.weakParetoSet_eq_paretoSet_iff_of_convex_constrained`,
  `Papers.arxiv_1910_02867.weakParetoSet_eq_paretoSet_eq_strictlyParetoSet_of_isStronglyConvexMap`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1910.02867`, submitted 2019-10-07, updated 2021-03-05):

- Section 5:
  - Lemma 5.1: `convex_upperImage_of_convexOn`, `convex_upperImage_image_of_convexOn`.
  - Lemma 5.2: `paretoSet_subproblemObj_subset_of_injOn`,
    `paretoSet_orderedSubproblemObj_subset_of_injOn`.
  - Lemma 5.3: `IsStronglyConvexMap`, `injOn_paretoSet_of_forall_strongConvexOn`,
    `injOn_paretoSet_of_isStronglyConvexMap`.
- Section 6:
  - Corollary 6.1: `weakParetoSet_eq_paretoSet_iff_of_convex_image`.
  - Corollary 6.2: `weakParetoSet_eq_paretoSet_iff_of_convexOn`.
  - Corollary 6.3: `weakParetoSet_eq_paretoSet_iff_of_convex_constrained`.
  - Strictly efficient solutions (Section 6): `IsStrictlyEfficient`, `strictlyParetoSet`,
    `strictlyParetoSet_subset_paretoSet`, `strictlyParetoSet_eq_paretoSet_of_injOn`.
  - Corollary 6.4: `weakParetoSet_eq_paretoSet_eq_strictlyParetoSet_of_isStronglyConvexMap`.
-/

public section

namespace Papers.arxiv_1910_02867

open Multiobjective

/-! ### Strictly efficient solutions -/

section StrictlyEfficient

section LE

variable {U ι α : Type*} [LE α]

/-- `uStar` is strictly Pareto efficient on `S` for `J` if `uStar ∈ S` and no distinct
`u ∈ S` (`u ≠ uStar`) satisfies `J u ≤ J uStar` coordinatewise. -/
@[expose] def IsStrictlyEfficient (S : Set U) (J : U → ι → α) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∀ u ∈ S, u ≠ uStar → ¬ J u ≤ J uStar

/-- Definitional equality for `IsStrictlyEfficient`. -/
theorem isStrictlyEfficient_def (S : Set U) (J : U → ι → α) (uStar : U) :
    IsStrictlyEfficient S J uStar =
      (uStar ∈ S ∧ ∀ u ∈ S, u ≠ uStar → ¬ J u ≤ J uStar) := rfl

/-- Logical characterization of `IsStrictlyEfficient`. -/
theorem isStrictlyEfficient_iff {S : Set U} {J : U → ι → α} {uStar : U} :
    IsStrictlyEfficient S J uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S, u ≠ uStar → ¬ J u ≤ J uStar := Iff.rfl

/-- Feasibility projection for `IsStrictlyEfficient`. -/
theorem IsStrictlyEfficient.mem {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsStrictlyEfficient S J uStar) : uStar ∈ S := h.1

/-- Non-dominance projection for `IsStrictlyEfficient`. -/
theorem IsStrictlyEfficient.not_le {S : Set U} {J : U → ι → α} {uStar u : U}
    (h : IsStrictlyEfficient S J uStar) (hu : u ∈ S) (hne : u ≠ uStar) :
    ¬ J u ≤ J uStar := h.2 u hu hne

/-- The strictly Pareto-efficient set `{u | IsStrictlyEfficient S J u}` of decisions on `S`
minimizing `J`. -/
@[expose] def strictlyParetoSet (S : Set U) (J : U → ι → α) : Set U :=
  {u | IsStrictlyEfficient S J u}

/-- Definitional equality for `strictlyParetoSet`. -/
theorem strictlyParetoSet_def (S : Set U) (J : U → ι → α) :
    strictlyParetoSet S J = {u | IsStrictlyEfficient S J u} := rfl

/-- Membership characterization for `strictlyParetoSet`. -/
@[simp, grind =]
theorem mem_strictlyParetoSet_iff {S : Set U} {J : U → ι → α} {u : U} :
    u ∈ strictlyParetoSet S J ↔ IsStrictlyEfficient S J u := Iff.rfl

/-- Every point of `strictlyParetoSet S J` belongs to the feasible set `S`. -/
theorem strictlyParetoSet_subset (S : Set U) (J : U → ι → α) :
    strictlyParetoSet S J ⊆ S := fun _ hu ↦ hu.mem

end LE

section Preorder

variable {U ι α : Type*} [Preorder α]

/-- Over `[Preorder α]`, every strictly Pareto-efficient decision is Pareto efficient. -/
theorem IsStrictlyEfficient.isEfficient {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsStrictlyEfficient S J uStar) : IsEfficient S J uStar := by
  refine isEfficient_iff.mpr ⟨h.mem, fun u hu hlt ↦ ?_⟩
  have hne : u ≠ uStar := fun heq ↦ lt_irrefl (J uStar) (heq ▸ hlt)
  exact h.not_le hu hne hlt.le

end Preorder

section PartialOrder

variable {U ι α : Type*} [PartialOrder α]

/-- Over `[PartialOrder α]`, if `J` is injective on the Pareto-efficient set
`{u | IsEfficient S J u}`, then every Pareto-efficient decision is strictly Pareto efficient. -/
theorem IsEfficient.isStrictlyEfficient_of_injOn {S : Set U} {J : U → ι → α} {uStar : U}
    (hEff : IsEfficient S J uStar) (hinj : Set.InjOn J {u | IsEfficient S J u}) :
    IsStrictlyEfficient S J uStar := by
  refine isStrictlyEfficient_iff.mpr ⟨hEff.mem, fun u hu hne hle ↦ ?_⟩
  have heq : J u = J uStar := (isEfficient_iff_eq_of_le.mp hEff).2 u hu hle
  have huEff : IsEfficient S J u :=
    isEfficient_iff.mpr ⟨hu, fun v hv hlt ↦ hEff.not_lt hv (heq ▸ hlt)⟩
  exact hne (hinj huEff hEff heq)

end PartialOrder

section RealPareto

variable {U ι : Type*}

/-- Every strictly Pareto-efficient decision for `J : U → ι → ℝ` is Pareto efficient. -/
theorem strictlyParetoSet_subset_paretoSet (S : Set U) (J : U → ι → ℝ) :
    strictlyParetoSet S J ⊆ paretoSet S J := fun _ hu ↦ hu.isEfficient

/-- When `J : U → ι → ℝ` is injective on `paretoSet S J`, the strictly Pareto-efficient set
coincides with `paretoSet S J`. -/
theorem strictlyParetoSet_eq_paretoSet_of_injOn {S : Set U} {J : U → ι → ℝ}
    (hinj : Set.InjOn J (paretoSet S J)) :
    strictlyParetoSet S J = paretoSet S J := by
  refine Set.Subset.antisymm (strictlyParetoSet_subset_paretoSet S J) fun u hu ↦ ?_
  rw [mem_strictlyParetoSet_iff]
  rw [mem_paretoSet_iff] at hu
  rw [paretoSet_def] at hinj
  exact IsEfficient.isStrictlyEfficient_of_injOn hu hinj

end RealPareto

end StrictlyEfficient

/-! ### Convexity of free disposal hulls and subproblem injectivity -/

section ConvexAndInjectivityLemmas

/-- For a convex set `X ⊆ EuclideanSpace ℝ (Fin n)` and a componentwise convex objective map
`f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ`, the free disposal hull `upperImage X f` is convex. -/
theorem convex_upperImage_of_convexOn {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hX : Convex ℝ X)
    (hf : ∀ i, ConvexOn ℝ X (fun x ↦ f x i)) :
    Convex ℝ (upperImage X f) :=
  convex_upperImage hX hf

/-- Image free-disposal-hull form: for a convex set `X ⊆ EuclideanSpace ℝ (Fin n)` and a
componentwise convex objective map `f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ`,
`upperImage (f '' X) id` is convex. -/
theorem convex_upperImage_image_of_convexOn {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hX : Convex ℝ X)
    (hf : ∀ i, ConvexOn ℝ X (fun x ↦ f x i)) :
    Convex ℝ (upperImage (f '' X) id) := by
  rw [upperImage_image_id_eq]
  exact convex_upperImage_of_convexOn hX hf

/-- If `subproblemObj f I` is injective on `paretoSet S (subproblemObj f I)`, then every
efficient solution of the `I`-subproblem is efficient for `f` on `S`. -/
theorem paretoSet_subproblemObj_subset_of_injOn {U : Type*} {m : ℕ} {S : Set U}
    {f : U → Fin m → ℝ} {I : Finset (Fin m)}
    (hinj : Set.InjOn (subproblemObj f I) (paretoSet S (subproblemObj f I))) :
    paretoSet S (subproblemObj f I) ⊆ paretoSet S f := by
  intro x hx
  rw [mem_paretoSet_iff]
  by_contra hx_not
  have hxI : IsEfficient S (subproblemObj f I) x := mem_paretoSet_iff.mp hx
  rw [isEfficient_iff] at hx_not
  push Not at hx_not
  obtain ⟨y, hyS, hy_lt⟩ := hx_not hxI.mem
  have hyI_le : subproblemObj f I y ≤ subproblemObj f I x := fun i ↦ by
    simp only [subproblemObj_apply]
    exact hy_lt.le i.1
  have hyI_eq : subproblemObj f I y = subproblemObj f I x :=
    (isEfficient_iff_eq_of_le.mp hxI).2 y hyS hyI_le
  have hyI_mem : y ∈ paretoSet S (subproblemObj f I) := by
    rw [mem_paretoSet_iff, isEfficient_iff]
    refine ⟨hyS, fun z hz hlt ↦ hxI.not_lt hz (hyI_eq ▸ hlt)⟩
  have hyx : y = x := hinj hyI_mem hx hyI_eq
  exact lt_irrefl (f x) (hyx ▸ hy_lt)

/-- Ordered subproblem variant: if `orderedSubproblemObj f I` is injective on
`paretoSet S (orderedSubproblemObj f I)`, then
`paretoSet S (orderedSubproblemObj f I) ⊆ paretoSet S f`. -/
theorem paretoSet_orderedSubproblemObj_subset_of_injOn {U : Type*} {m : ℕ} {S : Set U}
    {f : U → Fin m → ℝ} {I : Finset (Fin m)}
    (hinj : Set.InjOn (orderedSubproblemObj f I) (paretoSet S (orderedSubproblemObj f I))) :
    paretoSet S (orderedSubproblemObj f I) ⊆ paretoSet S f := by
  rw [paretoSet_orderedSubproblemObj_eq] at hinj ⊢
  refine paretoSet_subproblemObj_subset_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
  refine hinj hx₁ hx₂ ?_
  ext j
  simpa only [orderedSubproblemObj_apply, subproblemObj_apply] using
    congrFun heq ⟨I.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem I rfl j⟩

/-- Any objective map `f : E → ι → ℝ` (`[Nonempty ι]`) whose coordinate functions are each
strongly convex on `X` is injective on `paretoSet X f`. Note that `StrongConvexOn` already
bundles `Convex ℝ X`. -/
theorem injOn_paretoSet_of_forall_strongConvexOn {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nonempty ι] {X : Set E} {f : E → ι → ℝ}
    (hf : ∀ i, ∃ α > 0, StrongConvexOn X α (fun x ↦ f x i)) :
    Set.InjOn f (paretoSet X f) := by
  intro x hx y hy heq
  by_contra hne
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨_, _, hsc₀⟩ := hf i₀
  have hxEff : IsEfficient X f x := mem_paretoSet_iff.mp hx
  have hyEff : IsEfficient X f y := mem_paretoSet_iff.mp hy
  let z : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hzX : z ∈ X :=
    hsc₀.1 hxEff.mem hyEff.mem one_half_pos.le one_half_pos.le (add_halves 1)
  have hz_lt : ∀ i, f z i < f x i := fun i ↦ by
    obtain ⟨α, hα, hsc⟩ := hf i
    have hstrict := (hsc.strictConvexOn hα).2 hxEff.mem hyEff.mem hne
      one_half_pos one_half_pos (add_halves 1)
    have hfi : f y i = f x i := congrFun heq.symm i
    simpa only [z, smul_eq_mul, hfi, ← add_mul, add_halves, one_mul] using hstrict
  exact hxEff.not_lt hzX (Pi.lt_def.mpr ⟨fun i ↦ (hz_lt i).le, i₀, hz_lt i₀⟩)

/-- A vector-valued map `f : E → Fin m → ℝ` is strongly convex on `X : Set E` if every
coordinate `x ↦ f x i` is `α`-strongly convex on `X` for some `α > 0`. -/
@[expose] def IsStronglyConvexMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (X : Set E) (f : E → Fin m → ℝ) : Prop :=
  ∀ i, ∃ α > 0, StrongConvexOn X α (fun x ↦ f x i)

/-- Definitional equality for `IsStronglyConvexMap`. -/
theorem isStronglyConvexMap_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (X : Set E) (f : E → Fin m → ℝ) :
    IsStronglyConvexMap X f = ∀ i, ∃ α > 0, StrongConvexOn X α (fun x ↦ f x i) := rfl

/-- Coordinatewise characterization of `IsStronglyConvexMap`. -/
theorem isStronglyConvexMap_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {X : Set E} {f : E → Fin m → ℝ} :
    IsStronglyConvexMap X f ↔ ∀ i, ∃ α > 0, StrongConvexOn X α (fun x ↦ f x i) := Iff.rfl

/-- A strongly convex mapping `f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ` (`[NeZero m]`) is
injective on `paretoSet X f`. Note that `IsStronglyConvexMap X f` already bundles
`Convex ℝ X`. -/
theorem injOn_paretoSet_of_isStronglyConvexMap {n m : ℕ} [NeZero m]
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hf : IsStronglyConvexMap X f) :
    Set.InjOn f (paretoSet X f) :=
  injOn_paretoSet_of_forall_strongConvexOn (isStronglyConvexMap_iff.mp hf)

end ConvexAndInjectivityLemmas

/-! ### Applications to convex and strongly convex optimization -/

section Applications

/-- For any map `f : U → Fin m → ℝ` (`[NeZero m]`) with convex image `f '' S`,
`weakParetoSet S f = paretoSet S f` if and only if every nonempty subproblem Pareto set is
contained in `paretoSet S f`. -/
theorem weakParetoSet_eq_paretoSet_iff_of_convex_image {U : Type*} {m : ℕ} [NeZero m]
    {S : Set U} {f : U → Fin m → ℝ} (hconv : Convex ℝ (f '' S)) :
    weakParetoSet S f = paretoSet S f ↔
      (⋃ (I : Finset (Fin m)) (_ : I.Nonempty), paretoSet S (subproblemObj f I)) ⊆
        paretoSet S f :=
  weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_image (convex_upperImage_id hconv)

/-- For a convex set `X ⊆ EuclideanSpace ℝ (Fin n)` and componentwise convex map
`f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ` (`[NeZero m]`), `weakParetoSet X f = paretoSet X f`
if and only if every nonempty subproblem Pareto set is contained in `paretoSet X f`. -/
theorem weakParetoSet_eq_paretoSet_iff_of_convexOn {n m : ℕ} [NeZero m]
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hX : Convex ℝ X) (hf : ∀ i, ConvexOn ℝ X (fun x ↦ f x i)) :
    weakParetoSet X f = paretoSet X f ↔
      (⋃ (I : Finset (Fin m)) (_ : I.Nonempty), paretoSet X (subproblemObj f I)) ⊆
        paretoSet X f :=
  weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_fun (convex_upperImage_of_convexOn hX hf)

/-- For a convex programming problem with convex feasible base `X ⊆ EuclideanSpace ℝ (Fin n)`,
componentwise convex objective `f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ` (`[NeZero m]`), and
convex inequality constraints `g : Fin ℓ → EuclideanSpace ℝ (Fin n) → ℝ` on `X`, setting
`Ω := {x ∈ X | ∀ j, g j x ≤ 0}`, we have `weakParetoSet Ω f = paretoSet Ω f` if and only if
every nonempty subproblem Pareto set is contained in `paretoSet Ω f`. -/
theorem weakParetoSet_eq_paretoSet_iff_of_convex_constrained {n m ℓ : ℕ} [NeZero m]
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {g : Fin ℓ → EuclideanSpace ℝ (Fin n) → ℝ} (hX : Convex ℝ X)
    (hf : ∀ i, ConvexOn ℝ X (fun x ↦ f x i)) (hg : ∀ j, ConvexOn ℝ X (g j)) :
    let Ω := {x ∈ X | ∀ j, g j x ≤ 0}
    weakParetoSet Ω f = paretoSet Ω f ↔
      (⋃ (I : Finset (Fin m)) (_ : I.Nonempty), paretoSet Ω (subproblemObj f I)) ⊆
        paretoSet Ω f := by
  intro Ω
  have hΩ : Convex ℝ Ω := by
    rintro x ⟨hxX, hxg⟩ y ⟨hyX, hyg⟩ a b ha hb hab
    refine ⟨hX hxX hyX ha hb hab, fun j ↦ ?_⟩
    have hle : g j (a • x + b • y) ≤ a * g j x + b * g j y :=
      (hg j).2 hxX hyX ha hb hab
    have hnonpos : a * g j x + b * g j y ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hxg j))
        (mul_nonpos_of_nonneg_of_nonpos hb (hyg j))
    exact hle.trans hnonpos
  exact weakParetoSet_eq_paretoSet_iff_of_convexOn hΩ
    (fun i ↦ (hf i).subset (Set.sep_subset _ _) hΩ)

/-- For a strongly convex mapping `f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ` (`[NeZero m]`) on
`X`, the weakly efficient set, efficient set, and strictly efficient set all coincide:
`weakParetoSet X f = paretoSet X f ∧ paretoSet X f = strictlyParetoSet X f`. Note that
`IsStronglyConvexMap X f` already bundles `Convex ℝ X`. -/
theorem weakParetoSet_eq_paretoSet_eq_strictlyParetoSet_of_isStronglyConvexMap
    {n m : ℕ} [NeZero m] {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hf : IsStronglyConvexMap X f) :
    weakParetoSet X f = paretoSet X f ∧ paretoSet X f = strictlyParetoSet X f := by
  have hf_sc : ∀ i, ∃ α > 0, StrongConvexOn X α (fun x ↦ f x i) :=
    isStronglyConvexMap_iff.mp hf
  obtain ⟨_, _, hsc₀⟩ := hf_sc 0
  have hX : Convex ℝ X := hsc₀.1
  have hf_conv : ∀ i, ConvexOn ℝ X (fun x ↦ f x i) := fun i ↦ by
    obtain ⟨α, hα, hsc⟩ := hf_sc i
    exact hsc.convexOn fun _ ↦ mul_nonneg (half_pos hα).le (sq_nonneg _)
  refine ⟨(weakParetoSet_eq_paretoSet_iff_of_convexOn hX hf_conv).mpr ?_,
    (strictlyParetoSet_eq_paretoSet_of_injOn
      (injOn_paretoSet_of_isStronglyConvexMap hf)).symm⟩
  intro x hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨I, hI, hxI⟩ := hx
  have : Nonempty ↥I := hI.to_subtype
  have hsub_sc : ∀ i : ↥I, ∃ α > 0, StrongConvexOn X α (fun y ↦ subproblemObj f I y i) :=
    fun i ↦ by simpa only [subproblemObj_apply] using hf_sc i.1
  exact paretoSet_subproblemObj_subset_of_injOn
    (injOn_paretoSet_of_forall_strongConvexOn hsub_sc) hxI

end Applications

end Papers.arxiv_1910_02867
