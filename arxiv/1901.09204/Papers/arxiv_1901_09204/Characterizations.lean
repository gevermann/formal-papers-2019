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
# Characterizations and Hierarchy of Weakly Almost Contra-$T^*$-Continuous Functions

Operator specializations and continuity implications for weakly almost contra-$T^*$-continuous
functions from Sections 2 and 3 of Layth M. Alabdulsada, *On the class of weakly almost
contra-$T^*$-continuous functions* (`arXiv:1901.09204v1`).

We establish the specializations of $T^*$-continuity, contra-$T^*$-continuity, almost
contra-$T^*$-continuity, weakly contra-$T^*$-continuity, and weakly almost
contra-$T^*$-continuity under the interior-closure and closure-interior operators, prove the
unconditional implications from contra-$T^*$-continuity, weakly contra-continuity, weakly
contra-$T^*$-continuity, almost $T^*$-continuity, and almost contra-$T^*$-continuity, prove the
equivalence between weakly almost contra-$T^*$-continuity and almost $T^*$-continuity into
extremally disconnected codomains under monotone operators, derive slight
contra-$T^*$-continuity under monotone operators, and exhibit a counterexample showing that
monotonicity of $T$ is essential for the latter converses and clopen-preimage consequences.

## Main declarations

- Pre-open and semi-open continuity bridges (`Papers.arxiv_1901_09204`):
  `isTStarContinuous_interiorClosure_iff_isPrecontinuous`,
  `isTStarContinuous_closureInterior_iff_isSemicontinuous`,
  `isContraTStarContinuous_interiorClosure_iff_isContraPrecontinuous`,
  `isContraTStarContinuous_closureInterior_iff_isContraSemicontinuous`,
  `isAlmostContraTStarContinuous_interiorClosure_iff_isAlmostContraPrecontinuous`,
  `isAlmostContraTStarContinuous_closureInterior_iff_isAlmostContraSemicontinuous`,
  `isWeaklyContraTStarContinuous_interiorClosure_iff_isWeaklyContraPrecontinuous`.
- Interior-closure characterization of weakly almost contra-$T^*$-continuity
  (`Papers.arxiv_1901_09204`):
  `isWeaklyAlmostContraTStarContinuous_interiorClosure_iff`.
- Unconditional continuity implications (`Papers.arxiv_1901_09204`):
  `IsContraTStarContinuous.isWeaklyContraTStarContinuous`,
  `IsWeaklyContraTStarContinuous.isWeaklyAlmostContraTStarContinuous`,
  `IsContraTStarContinuous.isWeaklyAlmostContraTStarContinuous`,
  `IsWeaklyContraContinuous.isWeaklyContraTStarContinuous`,
  `IsAlmostTStarContinuous.isWeaklyAlmostContraTStarContinuous`,
  `IsAlmostContraTStarContinuous.isWeaklyAlmostContraTStarContinuous`.
- Extremally disconnected codomains and slight contra-$T^*$-continuity
  (`Papers.arxiv_1901_09204`):
  `isClopen_of_isRegularClosed_of_extremallyDisconnected`,
  `IsWeaklyAlmostContraTStarContinuous.isAlmostTStarContinuous`,
  `isWeaklyAlmostContraTStarContinuous_iff_isAlmostTStarContinuous`,
  `IsWeaklyAlmostContraTStarContinuous.isTStarClosed_preimage_of_isClopen`,
  `IsWeaklyAlmostContraTStarContinuous.isSlightlyContraTStarContinuous`,
  `IsWeaklyContraTStarContinuous.isTStarClosed_preimage_of_isClopen`,
  `IsWeaklyContraTStarContinuous.isSlightlyContraTStarContinuous`,
  `exists_not_monotone_not_isAlmost_and_not_isSlightlyContraTStarContinuous`.

## Source correspondence

- Section 2, Definitions 2–5 & Remark 1 (`main.tex` lines 103–117, 143–145):
  `isTStarContinuous_interiorClosure_iff_isPrecontinuous` through
  `isWeaklyContraTStarContinuous_interiorClosure_iff_isWeaklyContraPrecontinuous`.
- Section 3, Lemma 1 (`main.tex` lines 176–184; Main result (1)):
  `isWeaklyAlmostContraTStarContinuous_interiorClosure_iff`.
- Section 3, Remark 2 (`main.tex` lines 186–194) and implication diagram top arrow
  (`main.tex` line 239):
  `IsContraTStarContinuous.isWeaklyContraTStarContinuous`,
  `IsWeaklyContraTStarContinuous.isWeaklyAlmostContraTStarContinuous`,
  `IsContraTStarContinuous.isWeaklyAlmostContraTStarContinuous`,
  `IsWeaklyContraContinuous.isWeaklyContraTStarContinuous`.
- Section 3, Proposition 2 (`main.tex` lines 196–201; Main result (2)):
  `IsAlmostTStarContinuous.isWeaklyAlmostContraTStarContinuous`.
- Section 3, Proposition 3 (`main.tex` lines 203–208; Main result (3)):
  `isClopen_of_isRegularClosed_of_extremallyDisconnected`,
  `IsWeaklyAlmostContraTStarContinuous.isAlmostTStarContinuous`.
- Section 3, Corollary 4 (`main.tex` lines 212–214; Main result (4)):
  `isWeaklyAlmostContraTStarContinuous_iff_isAlmostTStarContinuous`.
- Section 3, Proposition 5 (`main.tex` lines 217–222; Main result (5)):
  `IsAlmostContraTStarContinuous.isWeaklyAlmostContraTStarContinuous`.
- Section 3, Proposition 6 (`main.tex` lines 224–228; Main result (6)):
  `IsWeaklyAlmostContraTStarContinuous.isTStarClosed_preimage_of_isClopen`,
  `IsWeaklyAlmostContraTStarContinuous.isSlightlyContraTStarContinuous`.
- Section 3, Corollary 7 (`main.tex` lines 230–232):
  `IsWeaklyContraTStarContinuous.isTStarClosed_preimage_of_isClopen`,
  `IsWeaklyContraTStarContinuous.isSlightlyContraTStarContinuous`.

## Formalization notes

- In the proof of Lemma 1 (`main.tex` line 183), the final sentence writes
  $\mathrm{Int}(\mathrm{Cl}(f^{-1}(S)))$ in place of $\mathrm{Cl}(\mathrm{Int}(f^{-1}(S)))$; the
  statement of Lemma 1 (`isWeaklyAlmostContraTStarContinuous_interiorClosure_iff`) holds
  unconditionally as stated.
- Propositions 3 and 6 and Corollaries 4 and 7 (`main.tex` lines 203–214, 224–232) conclude that
  $f^{-1}(V)$ is $T^*$-closed from $T^*\mathrm{Cl}(f^{-1}(V)) \subseteq f^{-1}(V)$. Stability of
  $T^*$-closed sets under arbitrary intersections requires `Monotone T`
  (`isTStarClosed_iff_tStarClosure_subset_of_monotone`); without monotonicity of $T$, all four
  implications admit counterexamples
  (`exists_not_monotone_not_isAlmost_and_not_isSlightlyContraTStarContinuous`).
-/

public section

open Set Topology TopologicalSpace

namespace Papers.arxiv_1901_09204

section OperatorBridges
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For the interior-closure operator $T(S) = \mathrm{int}(\overline{S})$, $T^*$-continuity
coincides with pre-continuity. -/
theorem isTStarContinuous_interiorClosure_iff_isPrecontinuous {f : X → Y} :
    IsTStarContinuous (TopologyOperator.interiorClosure (X := X)) f ↔ IsPrecontinuous f := by
  simp_rw [isTStarContinuous_iff, isPrecontinuous_iff, isTStarOpen_interiorClosure_iff_isPreopen]

/-- For the closure-interior operator $T(S) = \overline{\mathrm{int}(S)}$, $T^*$-continuity
coincides with semi-continuity. -/
theorem isTStarContinuous_closureInterior_iff_isSemicontinuous {f : X → Y} :
    IsTStarContinuous (TopologyOperator.closureInterior (X := X)) f ↔ IsSemicontinuous f := by
  simp_rw [isTStarContinuous_iff, isSemicontinuous_iff, isTStarOpen_closureInterior_iff_isSemiopen]

/-- For the interior-closure operator $T(S) = \mathrm{int}(\overline{S})$, contra-$T^*$-continuity
coincides with contra-pre-continuity. -/
theorem isContraTStarContinuous_interiorClosure_iff_isContraPrecontinuous {f : X → Y} :
    IsContraTStarContinuous (TopologyOperator.interiorClosure (X := X)) f ↔
      IsContraPrecontinuous f := by
  simp_rw [isContraTStarContinuous_iff, isContraPrecontinuous_iff,
    isTStarClosed_interiorClosure_iff_isPreclosed]

/-- For the closure-interior operator $T(S) = \overline{\mathrm{int}(S)}$, contra-$T^*$-continuity
coincides with contra-semi-continuity. -/
theorem isContraTStarContinuous_closureInterior_iff_isContraSemicontinuous {f : X → Y} :
    IsContraTStarContinuous (TopologyOperator.closureInterior (X := X)) f ↔
      IsContraSemicontinuous f := by
  simp_rw [isContraTStarContinuous_iff, isContraSemicontinuous_iff,
    isTStarClosed_closureInterior_iff_isSemiclosed]

/-- For the interior-closure operator $T(S) = \mathrm{int}(\overline{S})$, almost
contra-$T^*$-continuity coincides with almost contra-pre-continuity. -/
theorem isAlmostContraTStarContinuous_interiorClosure_iff_isAlmostContraPrecontinuous {f : X → Y} :
    IsAlmostContraTStarContinuous (TopologyOperator.interiorClosure (X := X)) f ↔
      IsAlmostContraPrecontinuous f := by
  simp_rw [isAlmostContraTStarContinuous_iff, isAlmostContraPrecontinuous_iff,
    isTStarClosed_interiorClosure_iff_isPreclosed]

/-- For the closure-interior operator $T(S) = \overline{\mathrm{int}(S)}$, almost
contra-$T^*$-continuity coincides with almost contra-semi-continuity. -/
theorem isAlmostContraTStarContinuous_closureInterior_iff_isAlmostContraSemicontinuous
    {f : X → Y} :
    IsAlmostContraTStarContinuous (TopologyOperator.closureInterior (X := X)) f ↔
      IsAlmostContraSemicontinuous f := by
  simp_rw [isAlmostContraTStarContinuous_iff, isAlmostContraSemicontinuous_iff,
    isTStarClosed_closureInterior_iff_isSemiclosed]

/-- For the interior-closure operator $T(S) = \mathrm{int}(\overline{S})$, weakly
contra-$T^*$-continuity coincides with weakly contra-pre-continuity. -/
theorem isWeaklyContraTStarContinuous_interiorClosure_iff_isWeaklyContraPrecontinuous {f : X → Y} :
    IsWeaklyContraTStarContinuous (TopologyOperator.interiorClosure (X := X)) f ↔
      IsWeaklyContraPrecontinuous f := by
  simp_rw [isWeaklyContraTStarContinuous_iff, isWeaklyContraPrecontinuous_iff,
    tStarClosure_interiorClosure_eq_preclosure]

end OperatorBridges

section InteriorClosureCharacterization
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For the interior-closure operator $T(S) = \mathrm{int}(\overline{S})$, a map $f : X \to Y$ is
weakly almost contra-$T^*$-continuous if and only if
$\overline{\mathrm{int}(f^{-1}(S))} \subseteq f^{-1}(V)$ whenever $S \subseteq Y$ is regular
closed, $V \subseteq Y$ is regular open, and $S \subseteq V$. -/
theorem isWeaklyAlmostContraTStarContinuous_interiorClosure_iff {f : X → Y} :
    IsWeaklyAlmostContraTStarContinuous (TopologyOperator.interiorClosure (X := X)) f ↔
      ∀ S V : Set Y, IsRegularClosed S → IsRegularOpen V → S ⊆ V →
        closure (interior (f ⁻¹' S)) ⊆ f ⁻¹' V := by
  simp_rw [isWeaklyAlmostContraTStarContinuous_iff,
    tStarClosure_interiorClosure_eq_union_closure_interior, union_subset_iff]
  exact ⟨fun hf S V hS hV hSV ↦ (hf S V hS hV hSV).2,
    fun hf S V hS hV hSV ↦ ⟨preimage_mono hSV, hf S V hS hV hSV⟩⟩

end InteriorClosureCharacterization

section UnconditionalImplications
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every contra-$T^*$-continuous map is weakly contra-$T^*$-continuous. -/
theorem IsContraTStarContinuous.isWeaklyContraTStarContinuous {T : TopologyOperator X} {f : X → Y}
    (hf : IsContraTStarContinuous T f) : IsWeaklyContraTStarContinuous T f :=
  isWeaklyContraTStarContinuous_iff.mpr fun _ V _ hV hSV ↦
    tStarClosure_subset_of_isTStarClosed (isContraTStarContinuous_iff.mp hf V hV)
      (preimage_mono hSV)

/-- Every weakly contra-$T^*$-continuous map is weakly almost contra-$T^*$-continuous. -/
theorem IsWeaklyContraTStarContinuous.isWeaklyAlmostContraTStarContinuous {T : TopologyOperator X}
    {f : X → Y} (hf : IsWeaklyContraTStarContinuous T f) :
    IsWeaklyAlmostContraTStarContinuous T f :=
  isWeaklyAlmostContraTStarContinuous_iff.mpr fun S V hS hV hSV ↦
    isWeaklyContraTStarContinuous_iff.mp hf S V hS.isClosed hV.isOpen hSV

/-- Every contra-$T^*$-continuous map is weakly almost contra-$T^*$-continuous. -/
theorem IsContraTStarContinuous.isWeaklyAlmostContraTStarContinuous {T : TopologyOperator X}
    {f : X → Y} (hf : IsContraTStarContinuous T f) :
    IsWeaklyAlmostContraTStarContinuous T f :=
  hf.isWeaklyContraTStarContinuous.isWeaklyAlmostContraTStarContinuous

/-- Every weakly contra-continuous map is weakly contra-$T^*$-continuous with respect to any
topology operator $T$ on the domain. -/
theorem IsWeaklyContraContinuous.isWeaklyContraTStarContinuous {T : TopologyOperator X} {f : X → Y}
    (hf : IsWeaklyContraContinuous f) : IsWeaklyContraTStarContinuous T f :=
  isWeaklyContraTStarContinuous_iff.mpr fun S V hS hV hSV ↦
    (tStarClosure_subset_closure T (f ⁻¹' S)).trans
      (isWeaklyContraContinuous_iff.mp hf S V hS hV hSV)

/-- Every almost $T^*$-continuous map is weakly almost contra-$T^*$-continuous. -/
theorem IsAlmostTStarContinuous.isWeaklyAlmostContraTStarContinuous {T : TopologyOperator X}
    {f : X → Y} (hf : IsAlmostTStarContinuous T f) :
    IsWeaklyAlmostContraTStarContinuous T f :=
  isWeaklyAlmostContraTStarContinuous_iff.mpr fun S _ hS _ hSV ↦
    (isAlmostTStarContinuous_iff_isRegularClosed.mp hf S hS).tStarClosure_eq.subset.trans
      (preimage_mono hSV)

/-- Every almost contra-$T^*$-continuous map is weakly almost contra-$T^*$-continuous. -/
theorem IsAlmostContraTStarContinuous.isWeaklyAlmostContraTStarContinuous {T : TopologyOperator X}
    {f : X → Y} (hf : IsAlmostContraTStarContinuous T f) :
    IsWeaklyAlmostContraTStarContinuous T f :=
  isWeaklyAlmostContraTStarContinuous_iff.mpr fun _ V _ hV hSV ↦
    tStarClosure_subset_of_isTStarClosed (isAlmostContraTStarContinuous_iff.mp hf V hV)
      (preimage_mono hSV)

end UnconditionalImplications

section ExtremallyDisconnectedCodomain

/-- In an extremally disconnected space, every regular closed subset is clopen. -/
theorem isClopen_of_isRegularClosed_of_extremallyDisconnected {Y : Type*} [TopologicalSpace Y]
    [ExtremallyDisconnected Y] {S : Set Y} (hS : IsRegularClosed S) : IsClopen S :=
  ⟨hS.isClosed,
    isRegularClosed_iff.mp hS ▸ ExtremallyDisconnected.open_closure (interior S) isOpen_interior⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ExtremallyDisconnected Y]

/-- Under a monotone topology operator $T$, every weakly almost contra-$T^*$-continuous map into an
extremally disconnected space is almost $T^*$-continuous. -/
theorem IsWeaklyAlmostContraTStarContinuous.isAlmostTStarContinuous {T : TopologyOperator X}
    {f : X → Y} (hT : Monotone T) (hf : IsWeaklyAlmostContraTStarContinuous T f) :
    IsAlmostTStarContinuous T f := by
  rw [isAlmostTStarContinuous_iff_isRegularClosed]
  intro V hV
  have hclopen : IsClopen V := isClopen_of_isRegularClosed_of_extremallyDisconnected hV
  exact (isTStarClosed_iff_tStarClosure_subset_of_monotone hT).mpr
    (isWeaklyAlmostContraTStarContinuous_iff.mp hf V V hV hclopen.isRegularOpen Subset.rfl)

/-- Under a monotone topology operator $T$, weakly almost contra-$T^*$-continuity and almost
$T^*$-continuity are equivalent for maps into an extremally disconnected space. -/
theorem isWeaklyAlmostContraTStarContinuous_iff_isAlmostTStarContinuous {T : TopologyOperator X}
    {f : X → Y} (hT : Monotone T) :
    IsWeaklyAlmostContraTStarContinuous T f ↔ IsAlmostTStarContinuous T f :=
  ⟨fun hf ↦ hf.isAlmostTStarContinuous hT, fun hf ↦ hf.isWeaklyAlmostContraTStarContinuous⟩

end ExtremallyDisconnectedCodomain

section SlightContraContinuity
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Under a monotone topology operator $T$, preimages of clopen sets under a weakly almost
contra-$T^*$-continuous map are $T^*$-closed. -/
theorem IsWeaklyAlmostContraTStarContinuous.isTStarClosed_preimage_of_isClopen
    {T : TopologyOperator X} {f : X → Y} (hT : Monotone T)
    (hf : IsWeaklyAlmostContraTStarContinuous T f) {V : Set Y} (hV : IsClopen V) :
    IsTStarClosed T (f ⁻¹' V) :=
  (isTStarClosed_iff_tStarClosure_subset_of_monotone hT).mpr
    (isWeaklyAlmostContraTStarContinuous_iff.mp hf V V (IsClopen.isRegularClosed hV)
      hV.isRegularOpen Subset.rfl)

/-- Under a monotone topology operator $T$, every weakly almost contra-$T^*$-continuous map is
slightly contra-$T^*$-continuous. -/
theorem IsWeaklyAlmostContraTStarContinuous.isSlightlyContraTStarContinuous {T : TopologyOperator X}
    {f : X → Y} (hT : Monotone T) (hf : IsWeaklyAlmostContraTStarContinuous T f) :
    IsSlightlyContraTStarContinuous T f :=
  isSlightlyContraTStarContinuous_of_forall_isClopen_preimage fun _ hV ↦
    hf.isTStarClosed_preimage_of_isClopen hT hV

/-- Under a monotone topology operator $T$, preimages of clopen sets under a weakly
contra-$T^*$-continuous map are $T^*$-closed. -/
theorem IsWeaklyContraTStarContinuous.isTStarClosed_preimage_of_isClopen {T : TopologyOperator X}
    {f : X → Y} (hT : Monotone T) (hf : IsWeaklyContraTStarContinuous T f) {V : Set Y}
    (hV : IsClopen V) : IsTStarClosed T (f ⁻¹' V) :=
  hf.isWeaklyAlmostContraTStarContinuous.isTStarClosed_preimage_of_isClopen hT hV

/-- Under a monotone topology operator $T$, every weakly contra-$T^*$-continuous map is slightly
contra-$T^*$-continuous. -/
theorem IsWeaklyContraTStarContinuous.isSlightlyContraTStarContinuous {T : TopologyOperator X}
    {f : X → Y} (hT : Monotone T) (hf : IsWeaklyContraTStarContinuous T f) :
    IsSlightlyContraTStarContinuous T f :=
  hf.isWeaklyAlmostContraTStarContinuous.isSlightlyContraTStarContinuous hT

end SlightContraContinuity

section MonotoneSharpness

/-- Without monotonicity of the topology operator $T$, a map from the $T_0$ space
`Prop × Prop` into the extremally disconnected space `Σ _ : Bool, Unit` can be both weakly
contra-$T^*$-continuous and weakly almost contra-$T^*$-continuous while failing to be either
almost $T^*$-continuous or slightly contra-$T^*$-continuous. -/
theorem exists_not_monotone_not_isAlmost_and_not_isSlightlyContraTStarContinuous :
    ∃ (T : TopologyOperator (Prop × Prop)) (f : Prop × Prop → Σ _ : Bool, Unit),
      ExtremallyDisconnected (Σ _ : Bool, Unit) ∧
      ¬ Monotone T ∧
      IsWeaklyContraTStarContinuous T f ∧
      IsWeaklyAlmostContraTStarContinuous T f ∧
      ¬ IsAlmostTStarContinuous T f ∧
      ¬ IsSlightlyContraTStarContinuous T f := by
  classical
  let p₀ : Prop × Prop := (True, True)
  have hnot_open : ¬ IsOpen ({p₀}ᶜ : Set (Prop × Prop)) := by
    intro hopen
    have hmem : ({p₀}ᶜ : Set (Prop × Prop)) ∈ 𝓝 (False, False) :=
      hopen.mem_nhds (by simp [p₀])
    rw [nhds_prod_eq, nhds_false, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨s, hs, t, ht, hsub⟩
    rw [Filter.mem_top] at hs ht
    have hp₀ : p₀ ∈ ({p₀}ᶜ : Set (Prop × Prop)) :=
      hsub ⟨hs.symm ▸ mem_univ True, ht.symm ▸ mem_univ True⟩
    exact hp₀ rfl
  let T : TopologyOperator (Prop × Prop) :=
    ⟨fun S ↦ if S = {p₀}ᶜ then ∅ else Set.univ, fun U hU ↦ by
      have hne : U ≠ {p₀}ᶜ := fun h ↦ hnot_open (h ▸ hU)
      simp [hne]⟩
  have htcl : ∀ S : Set (Prop × Prop), tStarClosure T S = S := fun S ↦ by
    refine Subset.antisymm ?_ (subset_tStarClosure T S)
    by_cases hS : S = {p₀}
    · subst hS
      let U₁ : Set (Prop × Prop) := {p | p.1}
      let U₂ : Set (Prop × Prop) := {p | p.2}
      have hU₁_ne : U₁ᶜ ≠ {p₀}ᶜ := fun h ↦ by
        have h' : U₁ = {p₀} := compl_inj_iff.mp h
        have hmem : (True, False) ∈ ({p₀} : Set (Prop × Prop)) := h' ▸ trivial
        simp [p₀] at hmem
      have hU₂_ne : U₂ᶜ ≠ {p₀}ᶜ := fun h ↦ by
        have h' : U₂ = {p₀} := compl_inj_iff.mp h
        have hmem : (False, True) ∈ ({p₀} : Set (Prop × Prop)) := h' ▸ trivial
        simp [p₀] at hmem
      have hU₁ : IsTStarClosed T U₁ := by simp [T, hU₁_ne]
      have hU₂ : IsTStarClosed T U₂ := by simp [T, hU₂_ne]
      intro p hp
      have hp₁ : p.1 :=
        tStarClosure_subset_of_isTStarClosed hU₁ (by simp [U₁, p₀]) hp
      have hp₂ : p.2 :=
        tStarClosure_subset_of_isTStarClosed hU₂ (by simp [U₂, p₀]) hp
      exact mem_singleton_iff.mpr (Prod.ext (eq_true hp₁) (eq_true hp₂))
    · have hSc : Sᶜ ≠ {p₀}ᶜ := mt compl_inj_iff.mp hS
      have hclosed : IsTStarClosed T S := by simp [T, hSc]
      exact hclosed.tStarClosure_eq.subset
  let f : Prop × Prop → Σ _ : Bool, Unit := fun p ↦ ⟨decide (p.1 ∧ p.2), ()⟩
  have hwc : IsWeaklyContraTStarContinuous T f :=
    isWeaklyContraTStarContinuous_iff.mpr fun S V _ _ hSV ↦ by
      rw [htcl]
      exact preimage_mono hSV
  refine ⟨T, f, inferInstance, ?_, hwc, hwc.isWeaklyAlmostContraTStarContinuous, ?_, ?_⟩
  · intro hmono
    have hsub : ({(False, False)} : Set (Prop × Prop)) ⊆ {p₀}ᶜ := by simp [p₀]
    have hne : ({(False, False)} : Set (Prop × Prop)) ≠ {p₀}ᶜ := fun h ↦ by
      have hmem : (True, False) ∈ ({(False, False)} : Set (Prop × Prop)) :=
        h.symm ▸ by simp [p₀]
      simp at hmem
    have hle := hmono hsub
    simp [T, hne] at hle
  · intro halm
    let V : Set (Σ _ : Bool, Unit) := range (Sigma.mk false)
    have hV_clopen : IsClopen V := ⟨isClosed_range_sigmaMk, isOpen_range_sigmaMk⟩
    have hpre : f ⁻¹' V = {p₀}ᶜ := by
      ext ⟨a, b⟩
      simp [f, V, p₀]
    have hopen := isAlmostTStarContinuous_iff.mp halm V hV_clopen.isRegularOpen
    rw [isTStarOpen_iff, hpre] at hopen
    have hmem : (False, False) ∈ T {p₀}ᶜ := hopen (by simp [p₀])
    simp [T] at hmem
  · intro hsl
    let W : Set (Σ _ : Bool, Unit) := range (Sigma.mk true)
    have hW_clopen : IsClopen W := ⟨isClosed_range_sigmaMk, isOpen_range_sigmaMk⟩
    have hfp₀ : f p₀ ∈ W := ⟨(), by simp [f, p₀]⟩
    obtain ⟨U, hU_closed, hp₀U, hfUW⟩ :=
      isSlightlyContraTStarContinuous_iff.mp hsl p₀ W hW_clopen hfp₀
    have hU_eq : U = {p₀} := by
      refine Subset.antisymm (fun p hp ↦ ?_) (singleton_subset_iff.mpr hp₀U)
      obtain ⟨⟨⟩, hpW⟩ := hfUW (mem_image_of_mem f hp)
      have hdec : decide (p.1 ∧ p.2) = true := congrArg Sigma.fst hpW.symm
      rcases of_decide_eq_true hdec with ⟨hp1, hp2⟩
      exact mem_singleton_iff.mpr (Prod.ext (eq_true hp1) (eq_true hp2))
    rw [hU_eq, isTStarClosed_iff] at hU_closed
    have hmem : (False, False) ∈ T {p₀}ᶜ := hU_closed (by simp [p₀])
    simp [T] at hmem

end MonotoneSharpness

end Papers.arxiv_1901_09204
