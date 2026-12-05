module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Layth M. Alabdulsada,
   "On the class of weakly almost contra-T*-continuous functions",
   arXiv:1901.09204 (v1), https://arxiv.org/abs/1901.09204. Original paper
   copyright (c) 2019 Layth M. Alabdulsada, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Topology.ExtremallyDisconnected
public import Papers.arxiv_1901_09204.Defs

/-!
# Compactness, Graph Separation, and Irresoluteness of Weakly Almost Contra-$T^*$-Continuous Maps

Mapping properties, graph separation theorems, generalized $T^*$-regular irresoluteness bridges,
and joint non-vacuity witnesses for weakly almost contra-$T^*$-continuous functions from Section 3
of Layth M. Alabdulsada, *On the class of weakly almost contra-$T^*$-continuous functions*
(`arXiv:1901.09204v1`), proved under standard Lean axioms.

## Main declarations

- Compactness image theorem (`Papers.arxiv_1901_09204`):
  `IsWeaklyAlmostContraTStarContinuous.isRCompactSpace`.
- Urysohn ($T_{2\frac{1}{2}}$) graph separation (`Papers.arxiv_1901_09204`):
  `IsWeaklyAlmostContraTStarContinuous.hasTStarRegularGraph`,
  `IsWeaklyAlmostContraTStarContinuous.hasContraTStarRegularGraph`,
  `IsWeaklyAlmostContraTStarContinuous.hasTStarRegularGraph_and_hasContraTStarRegularGraph`.
- Generalized $T^*$-regular irresoluteness and continuity bridges (`Papers.arxiv_1901_09204`):
  `IsWeaklyAlmostContraTStarContinuous.isATStarRIrresolute`,
  `IsAlmostGTStarRContinuous.isWeaklyAlmostContraTStarContinuous`.
- Joint non-vacuity and sharpness witnesses (`Papers.arxiv_1901_09204`):
  `ThreeRegionReal`, `ThreeRegionReal.equivReal`, `threeRegionProj`,
  `instTopologicalSpaceThreeRegionReal`, `threeRegionInteriorOp`, `threeRegionProj_joint_witness`,
  `addRight_one_real_interiorClosure_witness`,
  `propWitness_not_forall_isGTStarRClosed_image_addRight_one`.

## Source correspondence

- Section 3, Proposition 8 (`main.tex` lines 276–283, Main result (7)):
  `IsWeaklyAlmostContraTStarContinuous.isRCompactSpace`.
- Section 3, Proposition 9 (`main.tex` lines 299–311, Main result (8)):
  `IsWeaklyAlmostContraTStarContinuous.hasTStarRegularGraph`,
  `IsWeaklyAlmostContraTStarContinuous.hasContraTStarRegularGraph`,
  `IsWeaklyAlmostContraTStarContinuous.hasTStarRegularGraph_and_hasContraTStarRegularGraph`.
- Section 3, Proposition 10 (`main.tex` lines 313–318, Main result (9)):
  `IsWeaklyAlmostContraTStarContinuous.isATStarRIrresolute`.
- Section 3, Proposition 11 (`main.tex` lines 320–325, Main result (10)):
  `IsAlmostGTStarRContinuous.isWeaklyAlmostContraTStarContinuous`.

## Formalization notes

- Propositions 8 and 9 (`main.tex` lines 281, 306, 309) treat $T^*\mathrm{Cl}(A)$ as $T^*$-closed;
  intersection stability of $T^*$-closed sets is guaranteed when $T$ is monotone
  (`Monotone T`, `isTStarClosed_tStarClosure_of_monotone`), which holds for every concrete
  operator considered in the paper (`id`, `interiorClosure`, `closureInterior`, `interior`).
- In the proof of the contra-$T^*$-regular graph half of Proposition 9 (`main.tex` line 309), the
  printed proof swaps $V$ and $W$ and writes $X \setminus T^*\mathrm{Cl}(f^{-1}(\mathrm{Cl}(V)))$
  (which is $T^*$-open rather than $T^*$-closed); the stated conclusion holds directly using the
  $T^*$-closed neighborhood $U = T^*\mathrm{Cl}(f^{-1}(\mathrm{Cl}(W))) \ni x$ and the regular
  closed neighborhood $\mathrm{Cl}(V) \ni y$ (`hasContraTStarRegularGraph`).
-/

public section

open Filter Function Set Topology TopologicalSpace

namespace Papers.arxiv_1901_09204

section Compactness

/-- Under a monotone topology operator $T$, the image of a contra-$T^*$-compact space under a
weakly almost contra-$T^*$-continuous surjection into a $\Sigma$-space $Y$ is $R$-compact. -/
theorem IsWeaklyAlmostContraTStarContinuous.isRCompactSpace
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : TopologyOperator X} {f : X → Y} (hT : Monotone T)
    (hf : IsWeaklyAlmostContraTStarContinuous T f) (hsurj : Surjective f)
    (hY : IsSigmaSpace Y) (hX : IsContraTStarCompact T) : IsRCompactSpace Y := by
  classical
  rw [isRCompactSpace_iff]
  intro 𝒞 h𝒞 hcov
  have hmem : ∀ y : Y, ∃ V ∈ 𝒞, ∃ S : Set Y, IsRegularClosed S ∧ y ∈ S ∧ S ⊆ V := by
    intro y
    have hy : y ∈ ⋃₀ 𝒞 := hcov ▸ mem_univ y
    rcases mem_sUnion.mp hy with ⟨V, hV𝒞, hyV⟩
    rcases isSigmaSpace_iff_forall_mem_isOpen.mp hY V (h𝒞 V hV𝒞).isOpen y hyV with
      ⟨S, hS_rc, hyS, hSV⟩
    exact ⟨V, hV𝒞, S, hS_rc, hyS, hSV⟩
  choose V hV𝒞 S hS_rc hyS hSV using hmem
  have hU_closed : ∀ y : Y, IsTStarClosed T (tStarClosure T (f ⁻¹' S y)) :=
    fun y ↦ isTStarClosed_tStarClosure_of_monotone hT (f ⁻¹' S y)
  have hU_cov : (⋃ y : Y, tStarClosure T (f ⁻¹' S y)) = Set.univ := by
    refine Subset.antisymm (subset_univ _) fun x _ ↦ mem_iUnion.mpr ⟨f x, ?_⟩
    exact subset_tStarClosure T (f ⁻¹' S (f x)) (hyS (f x))
  obtain ⟨s, hs_cov⟩ :=
    hX.elim_finite_subcover (fun y ↦ tStarClosure T (f ⁻¹' S y)) hU_closed hU_cov
  refine ⟨s.image V, ?_, Subset.antisymm (subset_univ _) fun y _ ↦ ?_⟩
  · intro W hW
    rcases Finset.mem_image.mp hW with ⟨y, _, rfl⟩
    exact hV𝒞 y
  · rcases hsurj y with ⟨x, rfl⟩
    have hx : x ∈ ⋃ z ∈ s, tStarClosure T (f ⁻¹' S z) := hs_cov ▸ mem_univ x
    rcases mem_iUnion₂.mp hx with ⟨z, hzs, hxz⟩
    have hsub : tStarClosure T (f ⁻¹' S z) ⊆ f ⁻¹' V z :=
      isWeaklyAlmostContraTStarContinuous_iff.mp hf (S z) (V z) (hS_rc z) (h𝒞 (V z) (hV𝒞 z))
        (hSV z)
    exact mem_iUnion₂.mpr ⟨V z, Finset.mem_image_of_mem V hzs, hsub hxz⟩

end Compactness

section GraphSeparation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T25Space Y]
  {T : TopologyOperator X} {f : X → Y}

private lemma exists_tStarClosed_disjoint_closure_of_notMem_graphOn
    (hT : Monotone T) (hf : IsWeaklyAlmostContraTStarContinuous T f) {p : X × Y}
    (hp : p ∉ Set.univ.graphOn f) :
    ∃ U V, IsTStarClosed T U ∧ IsOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧ f '' U ∩ closure V = ∅ := by
  have hne : p.2 ≠ f p.1 := fun h ↦ hp ⟨p.1, mem_univ p.1, Prod.ext rfl h.symm⟩
  rcases exists_open_nhds_disjoint_closure hne with ⟨V, hyV, hV, W, hfxW, hW, hdisj⟩
  have hVW : closure W ⊆ (closure V)ᶜ := fun _ hzW hzV ↦ disjoint_left.mp hdisj hzV hzW
  have hsub : tStarClosure T (f ⁻¹' closure W) ⊆ f ⁻¹' (closure V)ᶜ :=
    isWeaklyAlmostContraTStarContinuous_iff.mp hf (closure W) (closure V)ᶜ
      (isRegularClosed_closure_of_isOpen hW) (isRegularOpen_compl_closure_of_isOpen hV) hVW
  refine ⟨tStarClosure T (f ⁻¹' closure W), V,
    isTStarClosed_tStarClosure_of_monotone hT (f ⁻¹' closure W), hV,
    subset_tStarClosure T (f ⁻¹' closure W) (subset_closure hfxW), hyV, ?_⟩
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨⟨x, hxU, rfl⟩, hfxV⟩
  exact hsub hxU hfxV

/-- Under a monotone topology operator $T$, every weakly almost contra-$T^*$-continuous map into a
Urysohn ($T_{2\frac{1}{2}}$) space has a $T^*$-regular graph. -/
theorem IsWeaklyAlmostContraTStarContinuous.hasTStarRegularGraph
    (hT : Monotone T) (hf : IsWeaklyAlmostContraTStarContinuous T f) :
    HasTStarRegularGraph T f := by
  rw [hasTStarRegularGraph_iff_image]
  intro p hp
  rcases exists_tStarClosed_disjoint_closure_of_notMem_graphOn hT hf hp with
    ⟨U, V, hU, hV, hpU, hpV, hdisj⟩
  refine ⟨U, interior (closure V), hU, isRegularOpen_interior_closure V, hpU,
    hV.subset_interior_closure hpV, subset_empty_iff.mp ?_⟩
  rw [← hdisj]
  exact inter_subset_inter_right _ interior_subset

/-- Under a monotone topology operator $T$, every weakly almost contra-$T^*$-continuous map into a
Urysohn ($T_{2\frac{1}{2}}$) space has a contra-$T^*$-regular graph. -/
theorem IsWeaklyAlmostContraTStarContinuous.hasContraTStarRegularGraph
    (hT : Monotone T) (hf : IsWeaklyAlmostContraTStarContinuous T f) :
    HasContraTStarRegularGraph T f := by
  rw [hasContraTStarRegularGraph_iff_image]
  intro p hp
  rcases exists_tStarClosed_disjoint_closure_of_notMem_graphOn hT hf hp with
    ⟨U, V, hU, hV, hpU, hpV, hdisj⟩
  exact ⟨U, closure V, hU, isRegularClosed_closure_of_isOpen hV, hpU, subset_closure hpV, hdisj⟩

/-- Under a monotone topology operator $T$, every weakly almost contra-$T^*$-continuous map into a
Urysohn ($T_{2\frac{1}{2}}$) space simultaneously has a $T^*$-regular graph and a
contra-$T^*$-regular graph. -/
theorem IsWeaklyAlmostContraTStarContinuous.hasTStarRegularGraph_and_hasContraTStarRegularGraph
    (hT : Monotone T) (hf : IsWeaklyAlmostContraTStarContinuous T f) :
    HasTStarRegularGraph T f ∧ HasContraTStarRegularGraph T f :=
  ⟨hf.hasTStarRegularGraph hT, hf.hasContraTStarRegularGraph hT⟩

end GraphSeparation

section Irresoluteness

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {T : TopologyOperator X} {f : X → Y}

/-- If $f : X \to Y$ is weakly almost contra-$T^*$-continuous and sends every g$T^*$r-closed subset
of $X$ to a regular closed subset of $Y$, then $f$ is approximately $T^*$-regular irresolute
(a$T^*$r-irresolute). -/
theorem IsWeaklyAlmostContraTStarContinuous.isATStarRIrresolute
    (hf : IsWeaklyAlmostContraTStarContinuous T f)
    (himg : ∀ S : Set X, IsGTStarRClosed T S → IsRegularClosed (f '' S)) :
    IsATStarRIrresolute T f := by
  rw [isATStarRIrresolute_iff]
  intro V S hV hS hSV
  have hcl : tStarClosure T (f ⁻¹' (f '' S)) ⊆ f ⁻¹' V :=
    isWeaklyAlmostContraTStarContinuous_iff.mp hf (f '' S) V (himg S hS) hV
      (image_subset_iff.mpr hSV)
  exact (tStarClosure_mono (subset_preimage_image f S)).trans hcl

/-- Every map $f : X \to Y$ that is both almost g$T^*$r-continuous and approximately $T^*$-regular
irresolute (a$T^*$r-irresolute) is weakly almost contra-$T^*$-continuous. -/
theorem IsAlmostGTStarRContinuous.isWeaklyAlmostContraTStarContinuous
    (hf_cont : IsAlmostGTStarRContinuous T f) (hf_irr : IsATStarRIrresolute T f) :
    IsWeaklyAlmostContraTStarContinuous T f := by
  rw [isWeaklyAlmostContraTStarContinuous_iff]
  intro S V hS hV hSV
  exact isATStarRIrresolute_iff.mp hf_irr V (f ⁻¹' S) hV
    (isAlmostGTStarRContinuous_iff.mp hf_cont S hS) (preimage_mono hSV)

end Irresoluteness

section JointWitnesses

/-- Copy of $\mathbb{R}$ equipped with the three-region partition topology induced from discrete
`Fin 3` along `threeRegionProj`. -/
@[expose] def ThreeRegionReal : Type := ℝ

/-- `ThreeRegionReal` is inhabited by $0 \in \mathbb{R}$. -/
instance instInhabitedThreeRegionReal : Inhabited ThreeRegionReal := inferInstanceAs (Inhabited ℝ)

/-- `ThreeRegionReal` is infinite because its underlying carrier is $\mathbb{R}$. -/
instance instInfiniteThreeRegionReal : Infinite ThreeRegionReal := inferInstanceAs (Infinite ℝ)

/-- Canonical equivalence identifying `ThreeRegionReal` with $\mathbb{R}$. -/
@[expose] def ThreeRegionReal.equivReal : ThreeRegionReal ≃ ℝ := Equiv.refl ℝ

lemma ThreeRegionReal.equivReal_def : ThreeRegionReal.equivReal = Equiv.refl ℝ := rfl

/-- Three-region surjection partitioning `ThreeRegionReal` ($\mathbb{R}$) into $(-\infty, -1)$,
$[-1, 1]$, and $(1, \infty)$, mapped to `0`, `1`, and `2` in `Fin 3`. -/
@[expose] noncomputable def threeRegionProj (x : ThreeRegionReal) : Fin 3 :=
  if ThreeRegionReal.equivReal x < -1 then 0
  else if ThreeRegionReal.equivReal x ≤ 1 then 1
  else 2

lemma threeRegionProj_def (x : ThreeRegionReal) :
    threeRegionProj x =
      if ThreeRegionReal.equivReal x < -1 then 0
      else if ThreeRegionReal.equivReal x ≤ 1 then 1
      else 2 :=
  rfl

@[simp, grind =]
lemma threeRegionProj_symm_apply (r : ℝ) :
    threeRegionProj (ThreeRegionReal.equivReal.symm r) =
      if r < -1 then 0 else if r ≤ 1 then 1 else 2 :=
  rfl

/-- Topology on `ThreeRegionReal` induced from the discrete topology on `Fin 3` by
`threeRegionProj`. -/
noncomputable instance instTopologicalSpaceThreeRegionReal : TopologicalSpace ThreeRegionReal :=
  TopologicalSpace.induced threeRegionProj inferInstance

/-- The topological interior operator $S \mapsto \mathrm{int}(S)$ on `ThreeRegionReal` as a
bundled `TopologyOperator`. -/
noncomputable def threeRegionInteriorOp : TopologyOperator ThreeRegionReal where
  toFun := interior
  subset_apply_of_isOpen' _ hU := hU.interior_eq.symm.subset

lemma threeRegionInteriorOp_def :
    threeRegionInteriorOp = ⟨interior, fun _ hU ↦ hU.interior_eq.symm.subset⟩ := by
  rfl

@[simp, grind =]
lemma threeRegionInteriorOp_apply (S : Set ThreeRegionReal) :
    threeRegionInteriorOp S = interior S := by
  rfl

/-- Joint non-vacuity witness on the uncountable three-fiber surjection
`threeRegionProj : ThreeRegionReal → Fin 3`, simultaneously inhabiting all hypotheses and
conclusions of the compactness, Urysohn graph separation, and a$T^*$r-irresoluteness theorems. -/
theorem threeRegionProj_joint_witness :
    Monotone threeRegionInteriorOp ∧
    Surjective threeRegionProj ∧
    ExtremallyDisconnected (Fin 3) ∧
    T25Space (Fin 3) ∧
    IsSigmaSpace (Fin 3) ∧
    IsContraTStarCompact threeRegionInteriorOp ∧
    IsAlmostTStarContinuous threeRegionInteriorOp threeRegionProj ∧
    IsAlmostContraTStarContinuous threeRegionInteriorOp threeRegionProj ∧
    IsWeaklyAlmostContraTStarContinuous threeRegionInteriorOp threeRegionProj ∧
    IsAlmostGTStarRContinuous threeRegionInteriorOp threeRegionProj ∧
    IsATStarRIrresolute threeRegionInteriorOp threeRegionProj ∧
    (∀ S : Set ThreeRegionReal,
      IsGTStarRClosed threeRegionInteriorOp S → IsRegularClosed (threeRegionProj '' S)) ∧
    IsRCompactSpace (Fin 3) ∧
    HasTStarRegularGraph threeRegionInteriorOp threeRegionProj ∧
    HasContraTStarRegularGraph threeRegionInteriorOp threeRegionProj := by
  classical
  have hmono : Monotone threeRegionInteriorOp := fun _ _ h ↦ by simpa using interior_mono h
  have hcont : Continuous threeRegionProj := continuous_iff_le_induced.mpr le_rfl
  have hsurj : Surjective threeRegionProj := by
    intro y
    fin_cases y
    · exact ⟨ThreeRegionReal.equivReal.symm (-2), by norm_num⟩
    · exact ⟨ThreeRegionReal.equivReal.symm 0, by norm_num⟩
    · exact ⟨ThreeRegionReal.equivReal.symm 2, by norm_num⟩
  have hext : ExtremallyDisconnected (Fin 3) := ⟨fun _ _ ↦ isOpen_discrete _⟩
  have ht25 : T25Space (Fin 3) := inferInstance
  have hsigma : IsSigmaSpace (Fin 3) := IsSigmaSpace.of_regularSpace
  have hcompact : IsContraTStarCompact threeRegionInteriorOp := by
    rw [isContraTStarCompact_iff]
    intro 𝒞 h𝒞 hcov
    choose g hg using hsurj
    have hmem : ∀ i : Fin 3, ∃ U ∈ 𝒞, g i ∈ U := fun i ↦ mem_sUnion.mp (hcov ▸ mem_univ (g i))
    choose U hU𝒞 hgU using hmem
    refine ⟨Finset.univ.image U, ?_, Subset.antisymm (subset_univ _) fun x _ ↦ ?_⟩
    · intro W hW
      rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩
      exact hU𝒞 i
    · let i : Fin 3 := threeRegionProj x
      have hU_open_compl : IsOpen (U i)ᶜ := by
        have hsub : (U i)ᶜ ⊆ interior (U i)ᶜ := by
          simpa using isTStarClosed_iff.mp (h𝒞 (U i) (hU𝒞 i))
        exact (Subset.antisymm interior_subset hsub) ▸ isOpen_interior
      have hU_closed : IsClosed (U i) := isOpen_compl_iff.mp hU_open_compl
      rcases isClosed_induced_iff.mp hU_closed with ⟨B, _, hB_eq⟩
      have hgiB : i ∈ B := by
        have hgi : g i ∈ threeRegionProj ⁻¹' B := hB_eq.symm ▸ hgU i
        rwa [mem_preimage, hg i] at hgi
      have hxU : x ∈ U i := hB_eq ▸ hgiB
      exact mem_iUnion₂.mpr ⟨U i, Finset.mem_image_of_mem U (Finset.mem_univ i), hxU⟩
  have halmost : IsAlmostTStarContinuous threeRegionInteriorOp threeRegionProj :=
    isAlmostTStarContinuous_iff.mpr fun V _ ↦
      isTStarOpen_of_isOpen ((isOpen_discrete V).preimage hcont) threeRegionInteriorOp
  have hcontra : IsAlmostContraTStarContinuous threeRegionInteriorOp threeRegionProj :=
    isAlmostContraTStarContinuous_iff.mpr fun V _ ↦
      isTStarClosed_of_isClosed ((isClosed_discrete V).preimage hcont) threeRegionInteriorOp
  have hagt : IsAlmostGTStarRContinuous threeRegionInteriorOp threeRegionProj := by
    rw [isAlmostGTStarRContinuous_iff]
    intro S _
    rw [isGTStarRClosed_iff]
    intro U _ hSU
    have hcl : IsTStarClosed threeRegionInteriorOp (threeRegionProj ⁻¹' S) :=
      isTStarClosed_of_isClosed ((isClosed_discrete S).preimage hcont) threeRegionInteriorOp
    rwa [hcl.tStarClosure_eq]
  have himg : ∀ S : Set ThreeRegionReal,
      IsGTStarRClosed threeRegionInteriorOp S → IsRegularClosed (threeRegionProj '' S) :=
    fun S _ ↦ isRegularClosed_of_discreteTopology (threeRegionProj '' S)
  have hwac : IsWeaklyAlmostContraTStarContinuous threeRegionInteriorOp threeRegionProj := by
    rw [isWeaklyAlmostContraTStarContinuous_iff]
    intro S V _ _ hSV
    exact tStarClosure_subset_of_isTStarClosed
      (isTStarClosed_of_isClosed ((isClosed_discrete V).preimage hcont) threeRegionInteriorOp)
      (preimage_mono hSV)
  have hirr : IsATStarRIrresolute threeRegionInteriorOp threeRegionProj :=
    hwac.isATStarRIrresolute himg
  exact ⟨hmono, hsurj, hext, ht25, hsigma, hcompact, halmost, hcontra, hwac, hagt, hirr, himg,
    hwac.isRCompactSpace hmono hsurj hsigma hcompact,
    hwac.hasTStarRegularGraph hmono, hwac.hasContraTStarRegularGraph hmono⟩

/-- Connected Euclidean witness: the translation homeomorphism $x \mapsto x + 1$ on $\mathbb{R}$
with $T = \mathrm{int} \circ \mathrm{cl}$ is almost $T^*$-continuous, almost g$T^*$r-continuous,
a$T^*$r-irresolute, and weakly almost contra-$T^*$-continuous, with both $T^*$-regular and
contra-$T^*$-regular graphs on a Urysohn $\Sigma$-space. -/
theorem addRight_one_real_interiorClosure_witness :
    Monotone (TopologyOperator.interiorClosure (X := ℝ)) ∧
    T25Space ℝ ∧
    IsSigmaSpace ℝ ∧
    IsAlmostTStarContinuous (TopologyOperator.interiorClosure (X := ℝ))
      (Homeomorph.addRight (1 : ℝ)) ∧
    IsWeaklyAlmostContraTStarContinuous (TopologyOperator.interiorClosure (X := ℝ))
      (Homeomorph.addRight (1 : ℝ)) ∧
    IsAlmostGTStarRContinuous (TopologyOperator.interiorClosure (X := ℝ))
      (Homeomorph.addRight (1 : ℝ)) ∧
    IsATStarRIrresolute (TopologyOperator.interiorClosure (X := ℝ))
      (Homeomorph.addRight (1 : ℝ)) ∧
    HasTStarRegularGraph (TopologyOperator.interiorClosure (X := ℝ))
      (Homeomorph.addRight (1 : ℝ)) ∧
    HasContraTStarRegularGraph (TopologyOperator.interiorClosure (X := ℝ))
      (Homeomorph.addRight (1 : ℝ)) := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.addRight (1 : ℝ)
  let T : TopologyOperator ℝ := TopologyOperator.interiorClosure
  have hmono : Monotone T := TopologyOperator.monotone_interiorClosure
  have ht25 : T25Space ℝ := inferInstance
  have hsigma : IsSigmaSpace ℝ := IsSigmaSpace.of_regularSpace
  have halmost : IsAlmostTStarContinuous T e :=
    isAlmostTStarContinuous_iff.mpr fun _ hV ↦
      isTStarOpen_of_isOpen (hV.isOpen.preimage e.continuous) T
  have hagt : IsAlmostGTStarRContinuous T e := by
    rw [isAlmostGTStarRContinuous_iff]
    intro S hS
    rw [isGTStarRClosed_iff]
    intro U _ hSU
    have hcl : IsTStarClosed T (e ⁻¹' S) :=
      isTStarClosed_of_isClosed (hS.isClosed.preimage e.continuous) T
    rwa [hcl.tStarClosure_eq]
  have hirr : IsATStarRIrresolute T e := by
    rw [isATStarRIrresolute_iff]
    intro V S hV hS hSV
    exact isGTStarRClosed_iff.mp hS (e ⁻¹' V) (e.isRegularOpen_preimage.mpr hV) hSV
  have hwac : IsWeaklyAlmostContraTStarContinuous T e :=
    hagt.isWeaklyAlmostContraTStarContinuous hirr
  exact ⟨hmono, ht25, hsigma, halmost, hwac, hagt, hirr,
    hwac.hasTStarRegularGraph hmono, hwac.hasContraTStarRegularGraph hmono⟩

/-- Non-redundancy witness on Euclidean $\mathbb{R}$: although $x \mapsto x + 1$ is
a$T^*$r-irresolute with respect to $T = \mathrm{int} \circ \mathrm{cl}$, it does not send every
g$T^*$r-closed subset to a regular closed subset because $\{-1\}$ is g$T^*$r-closed while its image
$\{0\}$ is not regular closed. -/
theorem propWitness_not_forall_isGTStarRClosed_image_addRight_one :
    ¬ ∀ S : Set ℝ,
      IsGTStarRClosed (TopologyOperator.interiorClosure (X := ℝ)) S →
        IsRegularClosed ((Homeomorph.addRight (1 : ℝ)) '' S) := by
  intro h
  have hS : IsGTStarRClosed (TopologyOperator.interiorClosure (X := ℝ)) ({(-1 : ℝ)} : Set ℝ) := by
    rw [isGTStarRClosed_iff]
    intro U _ hSU
    have hcl : IsTStarClosed (TopologyOperator.interiorClosure (X := ℝ)) ({(-1 : ℝ)} : Set ℝ) :=
      isTStarClosed_of_isClosed isClosed_singleton _
    rwa [hcl.tStarClosure_eq]
  have himg : (Homeomorph.addRight (1 : ℝ)) '' ({(-1 : ℝ)} : Set ℝ) = {0} := by
    rw [image_singleton]
    simp
  have hrc : IsRegularClosed ({(0 : ℝ)} : Set ℝ) := himg ▸ h ({(-1 : ℝ)} : Set ℝ) hS
  exact isClosed_singleton_not_isRegularClosed.2 hrc

end JointWitnesses

end Papers.arxiv_1901_09204
