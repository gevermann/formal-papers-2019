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

public import PaperLib.Topology.Separation.Semiregular
public import PaperLib.Topology.Sets.RegularClosed

/-!
# Generalized Open Sets, Topology Operators, and Weakly Almost Contra-$T^*$-Continuity

Definitions, generalized closure/interior operators, topology operators, $T^*$-open/$T^*$-closed
sets, $T^*$-closure calculus, generalized continuity classes, compactness variants, and
graph/irresoluteness notions from Sections 2 and 3 of Layth M. Alabdulsada, *On the class of
weakly almost contra-$T^*$-continuous functions* (`arXiv:1901.09204v1`), building on
`TopologicalSpace.IsRegularOpen`, `TopologicalSpace.IsRegularClosed`, `ExtremallyDisconnected`,
and `T25Space`.

## Main declarations

- Regular open/closed complement bridges (`Papers.arxiv_1901_09204`):
  `isRegularOpen_compl_of_isRegularClosed`, `isRegularClosed_compl_of_isRegularOpen`,
  `isRegularOpen_compl_iff`, `isRegularClosed_compl_iff`.
- Generalized open/closed sets and closures/interiors (`Papers.arxiv_1901_09204`):
  `IsPreopen`, `IsPreclosed`, `IsSemiopen`, `IsSemiclosed`, `IsAlphaOpen`, `IsAlphaClosed`,
  `IsBetaOpen`, `IsBetaClosed`, `preclosure`, `preinterior`, `semiclosure`, `semiinterior`,
  `alphaClosure`, `alphaInterior`, `betaClosure`, `betaInterior`,
  `preclosure_eq_union_closure_interior`, `semiclosure_eq_union_interior_closure`,
  `semiinterior_eq_inter_closure_interior`.
- Classical generalized and contra-continuity (`Papers.arxiv_1901_09204`):
  `IsPrecontinuous`, `IsSemicontinuous`, `IsAlphaContinuous`, `IsBetaContinuous`,
  `IsContraContinuous`, `IsContraPrecontinuous`, `IsContraSemicontinuous`,
  `IsContraAlphaContinuous`, `IsContraBetaContinuous`, `IsAlmostContraContinuous`,
  `IsAlmostContraPrecontinuous`, `IsAlmostContraSemicontinuous`, `IsAlmostContraAlphaContinuous`,
  `IsAlmostContraBetaContinuous`, `IsWeaklyContraContinuous`, `IsWeaklyContraPrecontinuous`,
  `IsWeaklyContraBetaContinuous`.
- Topology operators, $T^*$-calculus, compactness, and graphs (`Papers.arxiv_1901_09204`):
  `IsTopologyOperator`, `TopologyOperator`, `TopologyOperator.mk_apply`, `TopologyOperator.id`,
  `TopologyOperator.interiorClosure`, `TopologyOperator.closureInterior`, `IsTStarOpen`,
  `IsTStarClosed`, `tStarClosure`, `IsTStarContinuous`, `IsAlmostTStarContinuous`,
  `IsContraTStarContinuous`, `IsAlmostContraTStarContinuous`, `IsSlightlyContraTStarContinuous`,
  `IsWeaklyContraTStarContinuous`, `IsWeaklyAlmostContraTStarContinuous`, `IsSigmaSpace`,
  `IsRCompactSpace`, `IsContraTStarCompact`, `prod_inter_graphOn_univ_eq_empty_iff`,
  `HasTStarRegularGraph`, `HasContraTStarRegularGraph`, `IsGTStarRClosed`,
  `IsATStarRIrresolute`, `IsAlmostGTStarRContinuous`.

## Source correspondence

- Section 2, Definitions 1–5 (`main.tex` lines 88–117): `IsPreopen` through
  `IsWeaklyContraBetaContinuous`.
- Section 2, Definitions 6–10 & Remark 1 (`main.tex` lines 119–170): `IsTopologyOperator` through
  `IsWeaklyAlmostContraTStarContinuous`, and `ExtremallyDisconnected`.
- Section 3, Definitions 11–14 (`main.tex` lines 264–296): `IsSigmaSpace`, `IsRCompactSpace`,
  `IsContraTStarCompact`, `T25Space`, `HasTStarRegularGraph`, `HasContraTStarRegularGraph`,
  `IsGTStarRClosed`, `IsATStarRIrresolute`, `IsAlmostGTStarRContinuous`.

## Formalization notes

- Remark 1, bullet 3 (`main.tex` line 144) writes $T^*\mathrm{Cl}(S) \equiv \mathrm{sInt}(S)$ for
  $T(S) = \mathrm{Cl}(\mathrm{Int}(S))$; since $T^*$-closed sets here are semi-closed,
  $T^*\mathrm{Cl}(S) = \mathrm{sCl}(S)$ (`tStarClosure_closureInterior_eq_semiclosure`).
- Definition 9, bullet 1 (`main.tex` lines 159–160) prints the existential $T^*$-closed witness as
  $f^{-1}(V)$; `IsSlightlyContraTStarContinuous` quantifies over a $T^*$-closed $U \ni x$ with
  $f '' U \subseteq V$ (`isSlightlyContraTStarContinuous_of_forall_isClopen_preimage`).
- Union/intersection stability of $T^*$-open/$T^*$-closed sets records `Monotone T`
  (`isTStarClosed_tStarClosure_of_monotone`).
-/

public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_1901_09204

section RegularComplement
variable {X : Type*} [TopologicalSpace X]

/-- The complement of a regular closed subset is regular open. -/
theorem isRegularOpen_compl_of_isRegularClosed {S : Set X} (hS : IsRegularClosed S) :
    IsRegularOpen Sᶜ := by
  rw [isRegularOpen_iff, closure_compl, interior_compl, isRegularClosed_iff.mp hS]
/-- The complement of a regular open subset is regular closed. -/
theorem isRegularClosed_compl_of_isRegularOpen {S : Set X} (hS : IsRegularOpen S) :
    IsRegularClosed Sᶜ := by
  rw [isRegularClosed_iff, interior_compl, closure_compl, isRegularOpen_iff.mp hS]
/-- The complement $S^c$ is regular open if and only if $S$ is regular closed. -/
@[grind =] theorem isRegularOpen_compl_iff {S : Set X} : IsRegularOpen Sᶜ ↔ IsRegularClosed S :=
  ⟨fun h ↦ compl_compl S ▸ isRegularClosed_compl_of_isRegularOpen h,
    fun h ↦ isRegularOpen_compl_of_isRegularClosed h⟩
/-- The complement $S^c$ is regular closed if and only if $S$ is regular open. -/
@[grind =] theorem isRegularClosed_compl_iff {S : Set X} : IsRegularClosed Sᶜ ↔ IsRegularOpen S :=
  ⟨fun h ↦ compl_compl S ▸ isRegularOpen_compl_of_isRegularClosed h,
    fun h ↦ isRegularClosed_compl_of_isRegularOpen h⟩

end RegularComplement

private lemma sInter_sup {α : Type*} {P : Set α → Prop} (S : Set α) :
    S ⊆ ⋂₀ {U | P U ∧ S ⊆ U} := subset_sInter fun _ h ↦ h.2
private lemma sInter_mono {α : Type*} {P : Set α → Prop} ⦃S₁ S₂ : Set α⦄ (h : S₁ ⊆ S₂) :
    ⋂₀ {U | P U ∧ S₁ ⊆ U} ⊆ ⋂₀ {U | P U ∧ S₂ ⊆ U} :=
  sInter_subset_sInter fun _ ⟨hU, h₂⟩ ↦ ⟨hU, h.trans h₂⟩
private lemma sUnion_sub {α : Type*} {P : Set α → Prop} (S : Set α) :
    ⋃₀ {U | P U ∧ U ⊆ S} ⊆ S := sUnion_subset fun _ h ↦ h.2
private lemma sUnion_mono {α : Type*} {P : Set α → Prop} ⦃S₁ S₂ : Set α⦄ (h : S₁ ⊆ S₂) :
    ⋃₀ {U | P U ∧ U ⊆ S₁} ⊆ ⋃₀ {U | P U ∧ U ⊆ S₂} :=
  sUnion_subset_sUnion fun _ ⟨hU, h₁⟩ ↦ ⟨hU, h₁.trans h⟩

section GeneralizedOpenSets
variable {X : Type*} [TopologicalSpace X]

/-- A subset $S \subseteq X$ is *pre-open* if $S \subseteq \mathrm{int}(\overline{S})$. -/
def IsPreopen (S : Set X) : Prop := S ⊆ interior (closure S)
lemma isPreopen_def (S : Set X) : IsPreopen S = (S ⊆ interior (closure S)) := by rfl
@[simp, grind =] lemma isPreopen_iff {S : Set X} : IsPreopen S ↔ S ⊆ interior (closure S) := by rfl
/-- Every open subset of a topological space is pre-open. -/
theorem isPreopen_of_isOpen {S : Set X} (hS : IsOpen S) : IsPreopen S :=
  isPreopen_iff.mpr hS.subset_interior_closure

/-- A subset $S \subseteq X$ is *pre-closed* if its complement $S^c$ is pre-open. -/
def IsPreclosed (S : Set X) : Prop := IsPreopen Sᶜ
lemma isPreclosed_def (S : Set X) : IsPreclosed S = IsPreopen Sᶜ := by rfl
lemma isPreclosed_iff {S : Set X} : IsPreclosed S ↔ IsPreopen Sᶜ := by rfl
/-- A subset $S \subseteq X$ is pre-closed iff $\overline{\mathrm{int}(S)} \subseteq S$. -/
@[simp, grind =] theorem isPreclosed_iff_closure_interior_subset {S : Set X} :
    IsPreclosed S ↔ closure (interior S) ⊆ S := by
  rw [isPreclosed_iff, isPreopen_iff, closure_compl, interior_compl, compl_subset_compl]
/-- Every closed subset of a topological space is pre-closed. -/
theorem isPreclosed_of_isClosed {S : Set X} (hS : IsClosed S) : IsPreclosed S :=
  isPreclosed_iff.mpr (isPreopen_of_isOpen hS.isOpen_compl)

/-- A subset $S \subseteq X$ is *semi-open* if $S \subseteq \overline{\mathrm{int}(S)}$. -/
def IsSemiopen (S : Set X) : Prop := S ⊆ closure (interior S)
lemma isSemiopen_def (S : Set X) : IsSemiopen S = (S ⊆ closure (interior S)) := by rfl
@[simp, grind =]
lemma isSemiopen_iff {S : Set X} : IsSemiopen S ↔ S ⊆ closure (interior S) := by rfl
/-- Every open subset of a topological space is semi-open. -/
theorem isSemiopen_of_isOpen {S : Set X} (hS : IsOpen S) : IsSemiopen S := by
  rw [isSemiopen_iff, hS.interior_eq]; exact subset_closure

/-- A subset $S \subseteq X$ is *semi-closed* if its complement $S^c$ is semi-open. -/
def IsSemiclosed (S : Set X) : Prop := IsSemiopen Sᶜ
lemma isSemiclosed_def (S : Set X) : IsSemiclosed S = IsSemiopen Sᶜ := by rfl
lemma isSemiclosed_iff {S : Set X} : IsSemiclosed S ↔ IsSemiopen Sᶜ := by rfl
/-- A subset $S \subseteq X$ is semi-closed iff $\mathrm{int}(\overline{S}) \subseteq S$. -/
@[simp, grind =] theorem isSemiclosed_iff_interior_closure_subset {S : Set X} :
    IsSemiclosed S ↔ interior (closure S) ⊆ S := by
  rw [isSemiclosed_iff, isSemiopen_iff, interior_compl, closure_compl, compl_subset_compl]
/-- Every closed subset of a topological space is semi-closed. -/
theorem isSemiclosed_of_isClosed {S : Set X} (hS : IsClosed S) : IsSemiclosed S :=
  isSemiclosed_iff.mpr (isSemiopen_of_isOpen hS.isOpen_compl)

/-- $S \subseteq X$ is *$\alpha$-open* if $S \subseteq \mathrm{int}(\overline{\mathrm{int}(S)})$. -/
def IsAlphaOpen (S : Set X) : Prop := S ⊆ interior (closure (interior S))
lemma isAlphaOpen_def (S : Set X) : IsAlphaOpen S = (S ⊆ interior (closure (interior S))) := by rfl
@[simp, grind =]
lemma isAlphaOpen_iff {S : Set X} : IsAlphaOpen S ↔ S ⊆ interior (closure (interior S)) := by rfl
/-- Every open subset of a topological space is $\alpha$-open. -/
theorem isAlphaOpen_of_isOpen {S : Set X} (hS : IsOpen S) : IsAlphaOpen S := by
  rw [isAlphaOpen_iff, hS.interior_eq]; exact hS.subset_interior_closure
/-- A subset $S \subseteq X$ is *$\alpha$-closed* if its complement $S^c$ is $\alpha$-open. -/
def IsAlphaClosed (S : Set X) : Prop := IsAlphaOpen Sᶜ
lemma isAlphaClosed_def (S : Set X) : IsAlphaClosed S = IsAlphaOpen Sᶜ := by rfl
lemma isAlphaClosed_iff {S : Set X} : IsAlphaClosed S ↔ IsAlphaOpen Sᶜ := by rfl
/-- $S \subseteq X$ is $\alpha$-closed iff $\overline{\mathrm{int}(\overline{S})} \subseteq S$. -/
@[simp, grind =] theorem isAlphaClosed_iff_closure_interior_closure_subset {S : Set X} :
    IsAlphaClosed S ↔ closure (interior (closure S)) ⊆ S := by
  rw [isAlphaClosed_iff, isAlphaOpen_iff, interior_compl, closure_compl, interior_compl,
    compl_subset_compl]
/-- Every closed subset of a topological space is $\alpha$-closed. -/
theorem isAlphaClosed_of_isClosed {S : Set X} (hS : IsClosed S) : IsAlphaClosed S :=
  isAlphaClosed_iff.mpr (isAlphaOpen_of_isOpen hS.isOpen_compl)
/-- $S \subseteq X$ is *$\beta$-open* if $S \subseteq \overline{\mathrm{int}(\overline{S})}$. -/
def IsBetaOpen (S : Set X) : Prop := S ⊆ closure (interior (closure S))
lemma isBetaOpen_def (S : Set X) : IsBetaOpen S = (S ⊆ closure (interior (closure S))) := by rfl
@[simp, grind =]
lemma isBetaOpen_iff {S : Set X} : IsBetaOpen S ↔ S ⊆ closure (interior (closure S)) := by rfl
/-- Every open subset of a topological space is $\beta$-open. -/
theorem isBetaOpen_of_isOpen {S : Set X} (hS : IsOpen S) : IsBetaOpen S :=
  isBetaOpen_iff.mpr (hS.subset_interior_closure.trans subset_closure)
/-- A subset $S \subseteq X$ is *$\beta$-closed* if its complement $S^c$ is $\beta$-open. -/
def IsBetaClosed (S : Set X) : Prop := IsBetaOpen Sᶜ
lemma isBetaClosed_def (S : Set X) : IsBetaClosed S = IsBetaOpen Sᶜ := by rfl
lemma isBetaClosed_iff {S : Set X} : IsBetaClosed S ↔ IsBetaOpen Sᶜ := by rfl
/-- $S \subseteq X$ is $\beta$-closed iff $\mathrm{int}(\overline{\mathrm{int}(S)}) \subseteq S$. -/
@[simp, grind =] theorem isBetaClosed_iff_interior_closure_interior_subset {S : Set X} :
    IsBetaClosed S ↔ interior (closure (interior S)) ⊆ S := by
  rw [isBetaClosed_iff, isBetaOpen_iff, closure_compl, interior_compl, closure_compl,
    compl_subset_compl]
/-- Every closed subset of a topological space is $\beta$-closed. -/
theorem isBetaClosed_of_isClosed {S : Set X} (hS : IsClosed S) : IsBetaClosed S :=
  isBetaClosed_iff.mpr (isBetaOpen_of_isOpen hS.isOpen_compl)
/-- The *preclosure* $\mathrm{pCl}(S)$ is the intersection of all pre-closed supersets of $S$. -/
def preclosure (S : Set X) : Set X := ⋂₀ {U | IsPreclosed U ∧ S ⊆ U}
lemma preclosure_def (S : Set X) : preclosure S = ⋂₀ {U | IsPreclosed U ∧ S ⊆ U} := by rfl
theorem subset_preclosure (S : Set X) : S ⊆ preclosure S := (preclosure_def S).symm ▸ sInter_sup S
theorem preclosure_subset {S U : Set X} (hU : IsPreclosed U) (hSU : S ⊆ U) : preclosure S ⊆ U :=
  (preclosure_def S).symm ▸ sInter_subset_of_mem ⟨hU, hSU⟩
theorem preclosure_mono ⦃S₁ S₂ : Set X⦄ (h : S₁ ⊆ S₂) : preclosure S₁ ⊆ preclosure S₂ := by
  rw [preclosure_def, preclosure_def]; exact sInter_mono h
/-- The *preinterior* $\mathrm{pInt}(S)$ is the union of all pre-open subsets of $S$. -/
def preinterior (S : Set X) : Set X := ⋃₀ {U | IsPreopen U ∧ U ⊆ S}
lemma preinterior_def (S : Set X) : preinterior S = ⋃₀ {U | IsPreopen U ∧ U ⊆ S} := by rfl
theorem subset_preinterior {S U : Set X} (hU : IsPreopen U) (hUS : U ⊆ S) : U ⊆ preinterior S :=
  (preinterior_def S).symm ▸ subset_sUnion_of_mem ⟨hU, hUS⟩
theorem preinterior_subset (S : Set X) : preinterior S ⊆ S :=
  (preinterior_def S).symm ▸ sUnion_sub S
theorem preinterior_mono ⦃S₁ S₂ : Set X⦄ (h : S₁ ⊆ S₂) : preinterior S₁ ⊆ preinterior S₂ := by
  rw [preinterior_def, preinterior_def]; exact sUnion_mono h
/-- The *semiclosure* $\mathrm{sCl}(S)$ is the intersection of all semi-closed supersets of $S$. -/
def semiclosure (S : Set X) : Set X := ⋂₀ {U | IsSemiclosed U ∧ S ⊆ U}
lemma semiclosure_def (S : Set X) : semiclosure S = ⋂₀ {U | IsSemiclosed U ∧ S ⊆ U} := by rfl
theorem subset_semiclosure (S : Set X) : S ⊆ semiclosure S :=
  (semiclosure_def S).symm ▸ sInter_sup S
theorem semiclosure_subset {S U : Set X} (hU : IsSemiclosed U) (hSU : S ⊆ U) : semiclosure S ⊆ U :=
  (semiclosure_def S).symm ▸ sInter_subset_of_mem ⟨hU, hSU⟩
theorem semiclosure_mono ⦃S₁ S₂ : Set X⦄ (h : S₁ ⊆ S₂) : semiclosure S₁ ⊆ semiclosure S₂ := by
  rw [semiclosure_def, semiclosure_def]; exact sInter_mono h
/-- The *semiinterior* $\mathrm{sInt}(S)$ is the union of all semi-open subsets of $S$. -/
def semiinterior (S : Set X) : Set X := ⋃₀ {U | IsSemiopen U ∧ U ⊆ S}
lemma semiinterior_def (S : Set X) : semiinterior S = ⋃₀ {U | IsSemiopen U ∧ U ⊆ S} := by rfl
theorem subset_semiinterior {S U : Set X} (hU : IsSemiopen U) (hUS : U ⊆ S) : U ⊆ semiinterior S :=
  (semiinterior_def S).symm ▸ subset_sUnion_of_mem ⟨hU, hUS⟩
theorem semiinterior_subset (S : Set X) : semiinterior S ⊆ S :=
  (semiinterior_def S).symm ▸ sUnion_sub S
theorem semiinterior_mono ⦃S₁ S₂ : Set X⦄ (h : S₁ ⊆ S₂) : semiinterior S₁ ⊆ semiinterior S₂ := by
  rw [semiinterior_def, semiinterior_def]; exact sUnion_mono h
/-- The *$\alpha$-closure* $\alpha\mathrm{Cl}(S)$ of $S \subseteq X$. -/
def alphaClosure (S : Set X) : Set X := ⋂₀ {U | IsAlphaClosed U ∧ S ⊆ U}
lemma alphaClosure_def (S : Set X) : alphaClosure S = ⋂₀ {U | IsAlphaClosed U ∧ S ⊆ U} := by rfl
theorem subset_alphaClosure (S : Set X) : S ⊆ alphaClosure S :=
  (alphaClosure_def S).symm ▸ sInter_sup S
theorem alphaClosure_subset {S U : Set X} (hU : IsAlphaClosed U) (hSU : S ⊆ U) :
    alphaClosure S ⊆ U := (alphaClosure_def S).symm ▸ sInter_subset_of_mem ⟨hU, hSU⟩
theorem alphaClosure_mono ⦃S₁ S₂ : Set X⦄ (h : S₁ ⊆ S₂) : alphaClosure S₁ ⊆ alphaClosure S₂ := by
  rw [alphaClosure_def, alphaClosure_def]; exact sInter_mono h
/-- The *$\alpha$-interior* $\alpha\mathrm{Int}(S)$ of $S \subseteq X$. -/
def alphaInterior (S : Set X) : Set X := ⋃₀ {U | IsAlphaOpen U ∧ U ⊆ S}
lemma alphaInterior_def (S : Set X) : alphaInterior S = ⋃₀ {U | IsAlphaOpen U ∧ U ⊆ S} := by rfl
theorem subset_alphaInterior {S U : Set X} (hU : IsAlphaOpen U) (hUS : U ⊆ S) :
    U ⊆ alphaInterior S := (alphaInterior_def S).symm ▸ subset_sUnion_of_mem ⟨hU, hUS⟩
theorem alphaInterior_subset (S : Set X) : alphaInterior S ⊆ S :=
  (alphaInterior_def S).symm ▸ sUnion_sub S
theorem alphaInterior_mono ⦃S₁ S₂ : Set X⦄ (h : S₁ ⊆ S₂) :
    alphaInterior S₁ ⊆ alphaInterior S₂ := by
  rw [alphaInterior_def, alphaInterior_def]; exact sUnion_mono h
/-- The *$\beta$-closure* $\beta\mathrm{Cl}(S)$ of $S \subseteq X$. -/
def betaClosure (S : Set X) : Set X := ⋂₀ {U | IsBetaClosed U ∧ S ⊆ U}
lemma betaClosure_def (S : Set X) : betaClosure S = ⋂₀ {U | IsBetaClosed U ∧ S ⊆ U} := by rfl
theorem subset_betaClosure (S : Set X) : S ⊆ betaClosure S :=
  (betaClosure_def S).symm ▸ sInter_sup S
theorem betaClosure_subset {S U : Set X} (hU : IsBetaClosed U) (hSU : S ⊆ U) : betaClosure S ⊆ U :=
  (betaClosure_def S).symm ▸ sInter_subset_of_mem ⟨hU, hSU⟩
theorem betaClosure_mono ⦃S₁ S₂ : Set X⦄ (h : S₁ ⊆ S₂) : betaClosure S₁ ⊆ betaClosure S₂ := by
  rw [betaClosure_def, betaClosure_def]; exact sInter_mono h
/-- The *$\beta$-interior* $\beta\mathrm{Int}(S)$ of $S \subseteq X$. -/
def betaInterior (S : Set X) : Set X := ⋃₀ {U | IsBetaOpen U ∧ U ⊆ S}
lemma betaInterior_def (S : Set X) : betaInterior S = ⋃₀ {U | IsBetaOpen U ∧ U ⊆ S} := by rfl
theorem subset_betaInterior {S U : Set X} (hU : IsBetaOpen U) (hUS : U ⊆ S) : U ⊆ betaInterior S :=
  (betaInterior_def S).symm ▸ subset_sUnion_of_mem ⟨hU, hUS⟩
theorem betaInterior_subset (S : Set X) : betaInterior S ⊆ S :=
  (betaInterior_def S).symm ▸ sUnion_sub S
theorem betaInterior_mono ⦃S₁ S₂ : Set X⦄ (h : S₁ ⊆ S₂) : betaInterior S₁ ⊆ betaInterior S₂ := by
  rw [betaInterior_def, betaInterior_def]; exact sUnion_mono h

/-- For every subset $S \subseteq X$, $\mathrm{pCl}(S) = S \cup \overline{\mathrm{int}(S)}$. -/
theorem preclosure_eq_union_closure_interior (S : Set X) :
    preclosure S = S ∪ closure (interior S) := by
  refine Subset.antisymm (preclosure_subset ?_ subset_union_left) ?_
  · rw [isPreclosed_iff_closure_interior_subset]
    have hint : interior (S ∪ closure (interior S)) ⊆ closure (interior S) := fun y hy ↦ by
      by_contra hy_not
      have hG_open : IsOpen (interior (S ∪ closure (interior S)) \ closure (interior S)) :=
        isOpen_interior.sdiff isClosed_closure
      have hG_sub : interior (S ∪ closure (interior S)) \ closure (interior S) ⊆ S :=
        fun z ⟨hz, hz_not⟩ ↦ (interior_subset hz).resolve_right hz_not
      exact hy_not (subset_closure (interior_maximal hG_sub hG_open ⟨hy, hy_not⟩))
    exact (closure_minimal hint isClosed_closure).trans subset_union_right
  · rw [preclosure_def]
    refine union_subset (sInter_sup S) (subset_sInter fun U ⟨hU, hSU⟩ ↦ ?_)
    exact (closure_mono (interior_mono hSU)).trans (isPreclosed_iff_closure_interior_subset.mp hU)

/-- For every subset $S \subseteq X$, $\mathrm{sCl}(S) = S \cup \mathrm{int}(\overline{S})$. -/
theorem semiclosure_eq_union_interior_closure (S : Set X) :
    semiclosure S = S ∪ interior (closure S) := by
  refine Subset.antisymm (semiclosure_subset ?_ subset_union_left) ?_
  · rw [isSemiclosed_iff_interior_closure_subset]
    exact (interior_mono (closure_minimal (union_subset subset_closure interior_subset)
      isClosed_closure)).trans subset_union_right
  · rw [semiclosure_def]
    refine union_subset (sInter_sup S) (subset_sInter fun U ⟨hU, hSU⟩ ↦ ?_)
    exact (interior_mono (closure_mono hSU)).trans (isSemiclosed_iff_interior_closure_subset.mp hU)

/-- For every subset $S \subseteq X$, $\mathrm{sInt}(S) = S \cap \overline{\mathrm{int}(S)}$. -/
theorem semiinterior_eq_inter_closure_interior (S : Set X) :
    semiinterior S = S ∩ closure (interior S) := by
  refine Subset.antisymm ?_ (subset_semiinterior ?_ inter_subset_left)
  · rw [semiinterior_def]
    exact sUnion_subset fun U ⟨hU, hUS⟩ ↦
      subset_inter hUS ((isSemiopen_iff.mp hU).trans (closure_mono (interior_mono hUS)))
  · rw [isSemiopen_iff]
    exact inter_subset_right.trans <|
      closure_mono (interior_maximal (subset_inter interior_subset subset_closure) isOpen_interior)

end GeneralizedOpenSets

section ClassicalContinuity
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map $f : X \to Y$ is *pre-continuous* if preimages of open sets are pre-open. -/
def IsPrecontinuous (f : X → Y) : Prop := ∀ V, IsOpen V → IsPreopen (f ⁻¹' V)
lemma isPrecontinuous_def (f : X → Y) :
    IsPrecontinuous f = (∀ V, IsOpen V → IsPreopen (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isPrecontinuous_iff {f : X → Y} :
    IsPrecontinuous f ↔ ∀ V, IsOpen V → IsPreopen (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *semi-continuous* if preimages of open sets are semi-open. -/
def IsSemicontinuous (f : X → Y) : Prop := ∀ V, IsOpen V → IsSemiopen (f ⁻¹' V)
lemma isSemicontinuous_def (f : X → Y) :
    IsSemicontinuous f = (∀ V, IsOpen V → IsSemiopen (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isSemicontinuous_iff {f : X → Y} :
    IsSemicontinuous f ↔ ∀ V, IsOpen V → IsSemiopen (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *$\alpha$-continuous* if preimages of open sets are $\alpha$-open. -/
def IsAlphaContinuous (f : X → Y) : Prop := ∀ V, IsOpen V → IsAlphaOpen (f ⁻¹' V)
lemma isAlphaContinuous_def (f : X → Y) :
    IsAlphaContinuous f = (∀ V, IsOpen V → IsAlphaOpen (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isAlphaContinuous_iff {f : X → Y} :
    IsAlphaContinuous f ↔ ∀ V, IsOpen V → IsAlphaOpen (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *$\beta$-continuous* if preimages of open sets are $\beta$-open. -/
def IsBetaContinuous (f : X → Y) : Prop := ∀ V, IsOpen V → IsBetaOpen (f ⁻¹' V)
lemma isBetaContinuous_def (f : X → Y) :
    IsBetaContinuous f = (∀ V, IsOpen V → IsBetaOpen (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isBetaContinuous_iff {f : X → Y} :
    IsBetaContinuous f ↔ ∀ V, IsOpen V → IsBetaOpen (f ⁻¹' V) := by rfl

/-- A map $f : X \to Y$ is *contra-continuous* if preimages of open sets are closed. -/
def IsContraContinuous (f : X → Y) : Prop := ∀ V, IsOpen V → IsClosed (f ⁻¹' V)
lemma isContraContinuous_def (f : X → Y) :
    IsContraContinuous f = (∀ V, IsOpen V → IsClosed (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isContraContinuous_iff {f : X → Y} :
    IsContraContinuous f ↔ ∀ V, IsOpen V → IsClosed (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *contra-pre-continuous* if preimages of open sets are pre-closed. -/
def IsContraPrecontinuous (f : X → Y) : Prop := ∀ V, IsOpen V → IsPreclosed (f ⁻¹' V)
lemma isContraPrecontinuous_def (f : X → Y) :
    IsContraPrecontinuous f = (∀ V, IsOpen V → IsPreclosed (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isContraPrecontinuous_iff {f : X → Y} :
    IsContraPrecontinuous f ↔ ∀ V, IsOpen V → IsPreclosed (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *contra-semi-continuous* if preimages of open sets are semi-closed. -/
def IsContraSemicontinuous (f : X → Y) : Prop := ∀ V, IsOpen V → IsSemiclosed (f ⁻¹' V)
lemma isContraSemicontinuous_def (f : X → Y) :
    IsContraSemicontinuous f = (∀ V, IsOpen V → IsSemiclosed (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isContraSemicontinuous_iff {f : X → Y} :
    IsContraSemicontinuous f ↔ ∀ V, IsOpen V → IsSemiclosed (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *contra-$\alpha$-continuous* if open preimages are $\alpha$-closed. -/
def IsContraAlphaContinuous (f : X → Y) : Prop := ∀ V, IsOpen V → IsAlphaClosed (f ⁻¹' V)
lemma isContraAlphaContinuous_def (f : X → Y) :
    IsContraAlphaContinuous f = (∀ V, IsOpen V → IsAlphaClosed (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isContraAlphaContinuous_iff {f : X → Y} :
    IsContraAlphaContinuous f ↔ ∀ V, IsOpen V → IsAlphaClosed (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *contra-$\beta$-continuous* if open preimages are $\beta$-closed. -/
def IsContraBetaContinuous (f : X → Y) : Prop := ∀ V, IsOpen V → IsBetaClosed (f ⁻¹' V)
lemma isContraBetaContinuous_def (f : X → Y) :
    IsContraBetaContinuous f = (∀ V, IsOpen V → IsBetaClosed (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isContraBetaContinuous_iff {f : X → Y} :
    IsContraBetaContinuous f ↔ ∀ V, IsOpen V → IsBetaClosed (f ⁻¹' V) := by rfl

/-- A map $f : X \to Y$ is *almost contra-continuous* if regular open preimages are closed. -/
def IsAlmostContraContinuous (f : X → Y) : Prop := ∀ V, IsRegularOpen V → IsClosed (f ⁻¹' V)
lemma isAlmostContraContinuous_def (f : X → Y) :
    IsAlmostContraContinuous f = (∀ V, IsRegularOpen V → IsClosed (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isAlmostContraContinuous_iff {f : X → Y} :
    IsAlmostContraContinuous f ↔ ∀ V, IsRegularOpen V → IsClosed (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *almost contra-pre-continuous* if regular open preimages are
pre-closed. -/
def IsAlmostContraPrecontinuous (f : X → Y) : Prop := ∀ V, IsRegularOpen V → IsPreclosed (f ⁻¹' V)
lemma isAlmostContraPrecontinuous_def (f : X → Y) :
    IsAlmostContraPrecontinuous f = (∀ V, IsRegularOpen V → IsPreclosed (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isAlmostContraPrecontinuous_iff {f : X → Y} :
    IsAlmostContraPrecontinuous f ↔ ∀ V, IsRegularOpen V → IsPreclosed (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *almost contra-semi-continuous* if regular open preimages are
semi-closed. -/
def IsAlmostContraSemicontinuous (f : X → Y) : Prop := ∀ V, IsRegularOpen V → IsSemiclosed (f ⁻¹' V)
lemma isAlmostContraSemicontinuous_def (f : X → Y) :
    IsAlmostContraSemicontinuous f = (∀ V, IsRegularOpen V → IsSemiclosed (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isAlmostContraSemicontinuous_iff {f : X → Y} :
    IsAlmostContraSemicontinuous f ↔ ∀ V, IsRegularOpen V → IsSemiclosed (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *almost contra-$\alpha$-continuous* if regular open preimages are
$\alpha$-closed. -/
def IsAlmostContraAlphaContinuous (f : X → Y) : Prop :=
  ∀ V, IsRegularOpen V → IsAlphaClosed (f ⁻¹' V)
lemma isAlmostContraAlphaContinuous_def (f : X → Y) :
    IsAlmostContraAlphaContinuous f = (∀ V, IsRegularOpen V → IsAlphaClosed (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isAlmostContraAlphaContinuous_iff {f : X → Y} :
    IsAlmostContraAlphaContinuous f ↔ ∀ V, IsRegularOpen V → IsAlphaClosed (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *almost contra-$\beta$-continuous* if regular open preimages are
$\beta$-closed. -/
def IsAlmostContraBetaContinuous (f : X → Y) : Prop := ∀ V, IsRegularOpen V → IsBetaClosed (f ⁻¹' V)
lemma isAlmostContraBetaContinuous_def (f : X → Y) :
    IsAlmostContraBetaContinuous f = (∀ V, IsRegularOpen V → IsBetaClosed (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isAlmostContraBetaContinuous_iff {f : X → Y} :
    IsAlmostContraBetaContinuous f ↔ ∀ V, IsRegularOpen V → IsBetaClosed (f ⁻¹' V) := by rfl

/-- A map $f : X \to Y$ is *weakly contra-continuous* if $\overline{f^{-1}(S)} \subseteq f^{-1}(V)$
whenever $S$ is closed, $V$ is open, and $S \subseteq V$. -/
def IsWeaklyContraContinuous (f : X → Y) : Prop :=
  ∀ S V, IsClosed S → IsOpen V → S ⊆ V → closure (f ⁻¹' S) ⊆ f ⁻¹' V
lemma isWeaklyContraContinuous_def (f : X → Y) :
    IsWeaklyContraContinuous f =
      (∀ S V, IsClosed S → IsOpen V → S ⊆ V → closure (f ⁻¹' S) ⊆ f ⁻¹' V) := by rfl
@[simp, grind =] lemma isWeaklyContraContinuous_iff {f : X → Y} :
    IsWeaklyContraContinuous f ↔
      ∀ S V, IsClosed S → IsOpen V → S ⊆ V → closure (f ⁻¹' S) ⊆ f ⁻¹' V := by rfl
/-- A map $f : X \to Y$ is *weakly contra-pre-continuous* if
$\mathrm{pCl}(f^{-1}(S)) \subseteq f^{-1}(V)$ for closed $S$, open $V$, and $S \subseteq V$. -/
def IsWeaklyContraPrecontinuous (f : X → Y) : Prop :=
  ∀ S V, IsClosed S → IsOpen V → S ⊆ V → preclosure (f ⁻¹' S) ⊆ f ⁻¹' V
lemma isWeaklyContraPrecontinuous_def (f : X → Y) :
    IsWeaklyContraPrecontinuous f =
      (∀ S V, IsClosed S → IsOpen V → S ⊆ V → preclosure (f ⁻¹' S) ⊆ f ⁻¹' V) := by rfl
@[simp, grind =] lemma isWeaklyContraPrecontinuous_iff {f : X → Y} :
    IsWeaklyContraPrecontinuous f ↔
      ∀ S V, IsClosed S → IsOpen V → S ⊆ V → preclosure (f ⁻¹' S) ⊆ f ⁻¹' V := by rfl
/-- A map $f : X \to Y$ is *weakly contra-$\beta$-continuous* if
$\beta\mathrm{Cl}(f^{-1}(S)) \subseteq f^{-1}(V)$ for closed $S$, open $V$, and $S \subseteq V$. -/
def IsWeaklyContraBetaContinuous (f : X → Y) : Prop :=
  ∀ S V, IsClosed S → IsOpen V → S ⊆ V → betaClosure (f ⁻¹' S) ⊆ f ⁻¹' V
lemma isWeaklyContraBetaContinuous_def (f : X → Y) :
    IsWeaklyContraBetaContinuous f =
      (∀ S V, IsClosed S → IsOpen V → S ⊆ V → betaClosure (f ⁻¹' S) ⊆ f ⁻¹' V) := by rfl
@[simp, grind =] lemma isWeaklyContraBetaContinuous_iff {f : X → Y} :
    IsWeaklyContraBetaContinuous f ↔
      ∀ S V, IsClosed S → IsOpen V → S ⊆ V → betaClosure (f ⁻¹' S) ⊆ f ⁻¹' V := by rfl

end ClassicalContinuity

section TopologyOperatorDefs
variable {X : Type*} [TopologicalSpace X]

/-- A set operator $T : \mathcal{P}(X) \to \mathcal{P}(X)$ is *associated with the topology* on $X$
if $U \subseteq T(U)$ for every open subset $U \subseteq X$. -/
def IsTopologyOperator (T : Set X → Set X) : Prop := ∀ U, IsOpen U → U ⊆ T U
lemma isTopologyOperator_def (T : Set X → Set X) :
    IsTopologyOperator T = (∀ U, IsOpen U → U ⊆ T U) := by rfl
@[simp, grind =] lemma isTopologyOperator_iff {T : Set X → Set X} :
    IsTopologyOperator T ↔ ∀ U, IsOpen U → U ⊆ T U := by rfl
/-- The interior-closure map $S \mapsto \mathrm{int}(\overline{S})$ is a topology operator. -/
theorem isTopologyOperator_interior_closure :
    IsTopologyOperator (fun S : Set X ↦ interior (closure S)) :=
  isTopologyOperator_iff.mpr fun _ hU ↦ hU.subset_interior_closure
/-- The closure-interior map $S \mapsto \overline{\mathrm{int}(S)}$ is a topology operator. -/
theorem isTopologyOperator_closure_interior :
    IsTopologyOperator (fun S : Set X ↦ closure (interior S)) :=
  isTopologyOperator_iff.mpr fun _ hU ↦ isSemiopen_iff.mp (isSemiopen_of_isOpen hU)

end TopologyOperatorDefs

/-- Bundled operator $T : \mathcal{P}(X) \to \mathcal{P}(X)$ associated with the topology on $X$,
satisfying $U \subseteq T(U)$ for every open subset $U \subseteq X$. -/
structure TopologyOperator (X : Type*) [TopologicalSpace X] where
  /-- The underlying set operator $\mathcal{P}(X) \to \mathcal{P}(X)$. -/
  toFun : Set X → Set X
  /-- Every open subset $U \subseteq X$ satisfies $U \subseteq T(U)$. -/
  subset_apply_of_isOpen' : ∀ U : Set X, IsOpen U → U ⊆ toFun U

namespace TopologyOperator
section Basic
variable {X : Type*} [TopologicalSpace X]

/-- `FunLike` coercion viewing a `TopologyOperator X` as a function `Set X → Set X`. -/
instance instFunLike : FunLike (TopologyOperator X) (Set X) (Set X) where
  coe := TopologyOperator.toFun
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr

/-- Pointwise extensionality for topology operators. -/
@[ext] theorem ext {T₁ T₂ : TopologyOperator X} (h : ∀ S : Set X, T₁ S = T₂ S) : T₁ = T₂ :=
  DFunLike.ext T₁ T₂ h
@[simp, grind =] lemma coe_mk (f : Set X → Set X) (hf : ∀ U : Set X, IsOpen U → U ⊆ f U) :
    ⇑(TopologyOperator.mk f hf) = f := by rfl
lemma mk_apply (f : Set X → Set X) (hf : ∀ U : Set X, IsOpen U → U ⊆ f U) (S : Set X) :
    (TopologyOperator.mk f hf) S = f S := by rfl
/-- Every open subset $U \subseteq X$ is contained in $T(U)$. -/
theorem subset_apply_of_isOpen (T : TopologyOperator X) {U : Set X} (hU : IsOpen U) : U ⊆ T U :=
  T.subset_apply_of_isOpen' U hU
/-- The underlying map of a bundled `TopologyOperator` satisfies `IsTopologyOperator`. -/
theorem isTopologyOperator (T : TopologyOperator X) : IsTopologyOperator T :=
  isTopologyOperator_iff.mpr T.subset_apply_of_isOpen'

/-- The identity topology operator $T(S) = S$ on $X$. -/
def id : TopologyOperator X := ⟨fun S ↦ S, fun _ _ ↦ Subset.rfl⟩
lemma id_def : (TopologyOperator.id : TopologyOperator X) = ⟨fun S ↦ S, fun _ _ ↦ Subset.rfl⟩ := by
  rfl
@[simp, grind =] lemma id_apply (S : Set X) : (TopologyOperator.id : TopologyOperator X) S = S := by
  rfl
/-- The identity topology operator is monotone. -/
theorem monotone_id : Monotone (TopologyOperator.id : TopologyOperator X) := fun _ _ h ↦ by
  simpa using h
/-- `TopologyOperator X` is inhabited via the identity operator `TopologyOperator.id`. -/
instance instInhabited : Inhabited (TopologyOperator X) := ⟨TopologyOperator.id⟩
/-- The interior-closure topology operator $T(S) = \mathrm{int}(\overline{S})$. -/
def interiorClosure : TopologyOperator X :=
  ⟨fun S ↦ interior (closure S), fun _ hU ↦ hU.subset_interior_closure⟩
lemma interiorClosure_def :
    (interiorClosure : TopologyOperator X) =
      ⟨fun S ↦ interior (closure S), fun _ hU ↦ hU.subset_interior_closure⟩ := by rfl
@[simp, grind =] lemma interiorClosure_apply (S : Set X) :
    (interiorClosure : TopologyOperator X) S = interior (closure S) := by rfl
/-- The interior-closure topology operator is monotone. -/
theorem monotone_interiorClosure : Monotone (interiorClosure : TopologyOperator X) :=
  fun _ _ h ↦ by simpa using interior_mono (closure_mono h)
/-- The closure-interior topology operator $T(S) = \overline{\mathrm{int}(S)}$. -/
def closureInterior : TopologyOperator X :=
  ⟨fun S ↦ closure (interior S), fun _ hU ↦ isSemiopen_iff.mp (isSemiopen_of_isOpen hU)⟩
lemma closureInterior_def :
    (closureInterior : TopologyOperator X) =
      ⟨fun S ↦ closure (interior S), fun _ hU ↦ isSemiopen_iff.mp (isSemiopen_of_isOpen hU)⟩ := by
  rfl
@[simp, grind =] lemma closureInterior_apply (S : Set X) :
    (closureInterior : TopologyOperator X) S = closure (interior S) := by rfl
/-- The closure-interior topology operator is monotone. -/
theorem monotone_closureInterior : Monotone (closureInterior : TopologyOperator X) :=
  fun _ _ h ↦ by simpa using closure_mono (interior_mono h)

end Basic
end TopologyOperator

section TStarCalculus
variable {X : Type*} [TopologicalSpace X]

/-- A subset $S \subseteq X$ is *$T^*$-open* with respect to $T$ if $S \subseteq T(S)$. -/
def IsTStarOpen (T : TopologyOperator X) (S : Set X) : Prop := S ⊆ T S
lemma isTStarOpen_def (T : TopologyOperator X) (S : Set X) : IsTStarOpen T S = (S ⊆ T S) := by rfl
@[simp, grind =]
lemma isTStarOpen_iff {T : TopologyOperator X} {S : Set X} : IsTStarOpen T S ↔ S ⊆ T S := by rfl
/-- Every open subset of $X$ is $T^*$-open for any topology operator $T$. -/
theorem isTStarOpen_of_isOpen {S : Set X} (hS : IsOpen S) (T : TopologyOperator X) :
    IsTStarOpen T S := isTStarOpen_iff.mpr (T.subset_apply_of_isOpen hS)
theorem isTStarOpen_empty (T : TopologyOperator X) : IsTStarOpen T ∅ :=
  isTStarOpen_of_isOpen isOpen_empty T
theorem isTStarOpen_univ (T : TopologyOperator X) : IsTStarOpen T Set.univ :=
  isTStarOpen_of_isOpen isOpen_univ T

/-- A subset $S \subseteq X$ is *$T^*$-closed* with respect to $T$ if $S^c$ is $T^*$-open. -/
def IsTStarClosed (T : TopologyOperator X) (S : Set X) : Prop := IsTStarOpen T Sᶜ
lemma isTStarClosed_def (T : TopologyOperator X) (S : Set X) :
    IsTStarClosed T S = IsTStarOpen T Sᶜ := by rfl
theorem isTStarClosed_iff_isTStarOpen_compl {T : TopologyOperator X} {S : Set X} :
    IsTStarClosed T S ↔ IsTStarOpen T Sᶜ := by rfl
@[simp, grind =] lemma isTStarClosed_iff {T : TopologyOperator X} {S : Set X} :
    IsTStarClosed T S ↔ Sᶜ ⊆ T Sᶜ := by rw [isTStarClosed_iff_isTStarOpen_compl, isTStarOpen_iff]
@[grind =] theorem isTStarClosed_compl_iff {T : TopologyOperator X} {S : Set X} :
    IsTStarClosed T Sᶜ ↔ IsTStarOpen T S := by rw [isTStarClosed_iff, compl_compl, isTStarOpen_iff]
@[grind =] theorem isTStarOpen_compl_iff {T : TopologyOperator X} {S : Set X} :
    IsTStarOpen T Sᶜ ↔ IsTStarClosed T S := isTStarClosed_iff_isTStarOpen_compl.symm
/-- Every closed subset of $X$ is $T^*$-closed for any topology operator $T$. -/
theorem isTStarClosed_of_isClosed {S : Set X} (hS : IsClosed S) (T : TopologyOperator X) :
    IsTStarClosed T S :=
  isTStarClosed_iff_isTStarOpen_compl.mpr (isTStarOpen_of_isOpen hS.isOpen_compl T)
theorem isTStarClosed_empty (T : TopologyOperator X) : IsTStarClosed T ∅ :=
  isTStarClosed_of_isClosed isClosed_empty T
theorem isTStarClosed_univ (T : TopologyOperator X) : IsTStarClosed T Set.univ :=
  isTStarClosed_of_isClosed isClosed_univ T

/-- The *$T^*$-closure* $T^*\mathrm{Cl}(S)$ is the intersection of all $T^*$-closed supersets. -/
def tStarClosure (T : TopologyOperator X) (S : Set X) : Set X := ⋂₀ {U | IsTStarClosed T U ∧ S ⊆ U}
lemma tStarClosure_def (T : TopologyOperator X) (S : Set X) :
    tStarClosure T S = ⋂₀ {U | IsTStarClosed T U ∧ S ⊆ U} := by rfl
theorem mem_tStarClosure_iff {T : TopologyOperator X} {S : Set X} {x : X} :
    x ∈ tStarClosure T S ↔ ∀ U : Set X, IsTStarClosed T U → S ⊆ U → x ∈ U := by
  rw [tStarClosure_def]; exact ⟨fun hx U hU hSU ↦ hx U ⟨hU, hSU⟩, fun h _ ⟨hU, hSU⟩ ↦ h _ hU hSU⟩
theorem subset_tStarClosure (T : TopologyOperator X) (S : Set X) : S ⊆ tStarClosure T S :=
  (tStarClosure_def T S).symm ▸ sInter_sup S
theorem tStarClosure_subset_of_isTStarClosed {T : TopologyOperator X} {S U : Set X}
    (hU : IsTStarClosed T U) (hSU : S ⊆ U) : tStarClosure T S ⊆ U :=
  (tStarClosure_def T S).symm ▸ sInter_subset_of_mem ⟨hU, hSU⟩
theorem tStarClosure_mono {T : TopologyOperator X} ⦃S₁ S₂ : Set X⦄ (h : S₁ ⊆ S₂) :
    tStarClosure T S₁ ⊆ tStarClosure T S₂ := by
  rw [tStarClosure_def, tStarClosure_def]; exact sInter_mono h
/-- For any $T^*$-closed subset $S \subseteq X$, $T^*\mathrm{Cl}(S) = S$. -/
theorem IsTStarClosed.tStarClosure_eq {T : TopologyOperator X} {S : Set X}
    (hS : IsTStarClosed T S) : tStarClosure T S = S :=
  Subset.antisymm (tStarClosure_subset_of_isTStarClosed hS Subset.rfl) (subset_tStarClosure T S)
@[simp, grind =] theorem tStarClosure_empty (T : TopologyOperator X) : tStarClosure T ∅ = ∅ :=
  (isTStarClosed_empty T).tStarClosure_eq
@[simp, grind =]
theorem tStarClosure_univ (T : TopologyOperator X) : tStarClosure T Set.univ = Set.univ :=
  (isTStarClosed_univ T).tStarClosure_eq
theorem tStarClosure_subset_closure (T : TopologyOperator X) (S : Set X) :
    tStarClosure T S ⊆ closure S :=
  tStarClosure_subset_of_isTStarClosed (isTStarClosed_of_isClosed isClosed_closure T) subset_closure

/-- Under a monotone topology operator $T$, arbitrary unions of $T^*$-open sets are $T^*$-open. -/
theorem isTStarOpen_sUnion_of_monotone {T : TopologyOperator X} (hT : Monotone T)
    {ℱ : Set (Set X)} (hℱ : ∀ U ∈ ℱ, IsTStarOpen T U) : IsTStarOpen T (⋃₀ ℱ) :=
  isTStarOpen_iff.mpr <| sUnion_subset fun U hU ↦
    (isTStarOpen_iff.mp (hℱ U hU)).trans (hT (subset_sUnion_of_mem hU))
/-- Under a monotone topology operator $T$, intersections of $T^*$-closed sets are $T^*$-closed. -/
theorem isTStarClosed_sInter_of_monotone {T : TopologyOperator X} (hT : Monotone T)
    {ℱ : Set (Set X)} (hℱ : ∀ U ∈ ℱ, IsTStarClosed T U) : IsTStarClosed T (⋂₀ ℱ) := by
  rw [isTStarClosed_iff_isTStarOpen_compl, compl_sInter]
  refine isTStarOpen_sUnion_of_monotone hT ?_
  rintro _ ⟨U, hU, rfl⟩; exact isTStarClosed_iff_isTStarOpen_compl.mp (hℱ U hU)
/-- Under a monotone topology operator $T$, $T^*\mathrm{Cl}(S)$ is $T^*$-closed. -/
theorem isTStarClosed_tStarClosure_of_monotone {T : TopologyOperator X} (hT : Monotone T)
    (S : Set X) : IsTStarClosed T (tStarClosure T S) := by
  rw [tStarClosure_def]; exact isTStarClosed_sInter_of_monotone hT fun _ hU ↦ hU.1
/-- Under a monotone topology operator $T$, $S$ is $T^*$-closed iff
$T^*\mathrm{Cl}(S) \subseteq S$. -/
theorem isTStarClosed_iff_tStarClosure_subset_of_monotone {T : TopologyOperator X}
    (hT : Monotone T) {S : Set X} : IsTStarClosed T S ↔ tStarClosure T S ⊆ S :=
  ⟨fun hS ↦ hS.tStarClosure_eq.subset, fun hsub ↦
    Subset.antisymm hsub (subset_tStarClosure T S) ▸ isTStarClosed_tStarClosure_of_monotone hT S⟩
/-- Under a monotone topology operator $T$, $T^*$-closure is idempotent. -/
theorem tStarClosure_idem_of_monotone {T : TopologyOperator X} (hT : Monotone T) (S : Set X) :
    tStarClosure T (tStarClosure T S) = tStarClosure T S :=
  (isTStarClosed_tStarClosure_of_monotone hT S).tStarClosure_eq

/-- For $T = \mathrm{int} \circ \mathrm{cl}$, $T^*$-openness coincides with pre-openness. -/
theorem isTStarOpen_interiorClosure_iff_isPreopen {S : Set X} :
    IsTStarOpen TopologyOperator.interiorClosure S ↔ IsPreopen S := by simp
/-- For $T = \mathrm{int} \circ \mathrm{cl}$, $T^*$-closedness coincides with pre-closedness. -/
theorem isTStarClosed_interiorClosure_iff_isPreclosed {S : Set X} :
    IsTStarClosed TopologyOperator.interiorClosure S ↔ IsPreclosed S := by
  rw [isTStarClosed_iff_isTStarOpen_compl, isPreclosed_iff,
    isTStarOpen_interiorClosure_iff_isPreopen]
/-- For $T = \mathrm{int} \circ \mathrm{cl}$, $T^*$-closure coincides with preclosure. -/
theorem tStarClosure_interiorClosure_eq_preclosure (S : Set X) :
    tStarClosure TopologyOperator.interiorClosure S = preclosure S := by
  simp_rw [tStarClosure_def, preclosure_def, isTStarClosed_interiorClosure_iff_isPreclosed]
/-- For $T = \mathrm{int} \circ \mathrm{cl}$,
$T^*\mathrm{Cl}(S) = S \cup \overline{\mathrm{int}(S)}$. -/
theorem tStarClosure_interiorClosure_eq_union_closure_interior (S : Set X) :
    tStarClosure TopologyOperator.interiorClosure S = S ∪ closure (interior S) :=
  (tStarClosure_interiorClosure_eq_preclosure S).trans (preclosure_eq_union_closure_interior S)

/-- For $T = \mathrm{cl} \circ \mathrm{int}$, $T^*$-openness coincides with semi-openness. -/
theorem isTStarOpen_closureInterior_iff_isSemiopen {S : Set X} :
    IsTStarOpen TopologyOperator.closureInterior S ↔ IsSemiopen S := by simp
/-- For $T = \mathrm{cl} \circ \mathrm{int}$, $T^*$-closedness coincides with semi-closedness. -/
theorem isTStarClosed_closureInterior_iff_isSemiclosed {S : Set X} :
    IsTStarClosed TopologyOperator.closureInterior S ↔ IsSemiclosed S := by
  rw [isTStarClosed_iff_isTStarOpen_compl, isSemiclosed_iff,
    isTStarOpen_closureInterior_iff_isSemiopen]
/-- For $T = \mathrm{cl} \circ \mathrm{int}$, $T^*$-closure coincides with semiclosure. -/
theorem tStarClosure_closureInterior_eq_semiclosure (S : Set X) :
    tStarClosure TopologyOperator.closureInterior S = semiclosure S := by
  simp_rw [tStarClosure_def, semiclosure_def, isTStarClosed_closureInterior_iff_isSemiclosed]

end TStarCalculus

section TStarContinuity
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map $f : X \to Y$ is *$T^*$-continuous* if preimages of open sets are $T^*$-open. -/
def IsTStarContinuous (T : TopologyOperator X) (f : X → Y) : Prop :=
  ∀ V, IsOpen V → IsTStarOpen T (f ⁻¹' V)
lemma isTStarContinuous_def (T : TopologyOperator X) (f : X → Y) :
    IsTStarContinuous T f = (∀ V, IsOpen V → IsTStarOpen T (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isTStarContinuous_iff {T : TopologyOperator X} {f : X → Y} :
    IsTStarContinuous T f ↔ ∀ V, IsOpen V → IsTStarOpen T (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is $T^*$-continuous iff preimages of closed sets are $T^*$-closed. -/
theorem isTStarContinuous_iff_isClosed {T : TopologyOperator X} {f : X → Y} :
    IsTStarContinuous T f ↔ ∀ S, IsClosed S → IsTStarClosed T (f ⁻¹' S) := by
  rw [isTStarContinuous_iff]
  exact ⟨fun hf S hS ↦ isTStarClosed_iff_isTStarOpen_compl.mpr (hf Sᶜ hS.isOpen_compl),
    fun hf V hV ↦ isTStarClosed_compl_iff.mp (hf Vᶜ hV.isClosed_compl)⟩
/-- A map $f : X \to Y$ is *almost $T^*$-continuous* if regular open preimages are $T^*$-open. -/
def IsAlmostTStarContinuous (T : TopologyOperator X) (f : X → Y) : Prop :=
  ∀ V, IsRegularOpen V → IsTStarOpen T (f ⁻¹' V)
lemma isAlmostTStarContinuous_def (T : TopologyOperator X) (f : X → Y) :
    IsAlmostTStarContinuous T f = (∀ V, IsRegularOpen V → IsTStarOpen T (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isAlmostTStarContinuous_iff {T : TopologyOperator X} {f : X → Y} :
    IsAlmostTStarContinuous T f ↔ ∀ V, IsRegularOpen V → IsTStarOpen T (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is almost $T^*$-continuous iff regular closed preimages are $T^*$-closed. -/
theorem isAlmostTStarContinuous_iff_isRegularClosed {T : TopologyOperator X} {f : X → Y} :
    IsAlmostTStarContinuous T f ↔ ∀ S, IsRegularClosed S → IsTStarClosed T (f ⁻¹' S) := by
  rw [isAlmostTStarContinuous_iff]
  exact ⟨fun hf S hS ↦
      isTStarClosed_iff_isTStarOpen_compl.mpr (hf Sᶜ (isRegularOpen_compl_of_isRegularClosed hS)),
    fun hf V hV ↦
      isTStarClosed_compl_iff.mp (hf Vᶜ (isRegularClosed_compl_of_isRegularOpen hV))⟩
/-- A map $f : X \to Y$ is *contra-$T^*$-continuous* if preimages of open sets are $T^*$-closed. -/
def IsContraTStarContinuous (T : TopologyOperator X) (f : X → Y) : Prop :=
  ∀ V, IsOpen V → IsTStarClosed T (f ⁻¹' V)
lemma isContraTStarContinuous_def (T : TopologyOperator X) (f : X → Y) :
    IsContraTStarContinuous T f = (∀ V, IsOpen V → IsTStarClosed T (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isContraTStarContinuous_iff {T : TopologyOperator X} {f : X → Y} :
    IsContraTStarContinuous T f ↔ ∀ V, IsOpen V → IsTStarClosed T (f ⁻¹' V) := by rfl
/-- A map $f : X \to Y$ is *almost contra-$T^*$-continuous* if regular open preimages are
$T^*$-closed. -/
def IsAlmostContraTStarContinuous (T : TopologyOperator X) (f : X → Y) : Prop :=
  ∀ V, IsRegularOpen V → IsTStarClosed T (f ⁻¹' V)
lemma isAlmostContraTStarContinuous_def (T : TopologyOperator X) (f : X → Y) :
    IsAlmostContraTStarContinuous T f = (∀ V, IsRegularOpen V → IsTStarClosed T (f ⁻¹' V)) := by rfl
@[simp, grind =] lemma isAlmostContraTStarContinuous_iff {T : TopologyOperator X} {f : X → Y} :
    IsAlmostContraTStarContinuous T f ↔ ∀ V, IsRegularOpen V → IsTStarClosed T (f ⁻¹' V) := by rfl

/-- A map $f : X \to Y$ is *slightly contra-$T^*$-continuous* if for every $x \in X$ and clopen
$V \ni f(x)$, there exists a $T^*$-closed $U \ni x$ with $f(U) \subseteq V$. -/
def IsSlightlyContraTStarContinuous (T : TopologyOperator X) (f : X → Y) : Prop :=
  ∀ x V, IsClopen V → f x ∈ V → ∃ U, IsTStarClosed T U ∧ x ∈ U ∧ f '' U ⊆ V
lemma isSlightlyContraTStarContinuous_def (T : TopologyOperator X) (f : X → Y) :
    IsSlightlyContraTStarContinuous T f =
      (∀ x V, IsClopen V → f x ∈ V → ∃ U, IsTStarClosed T U ∧ x ∈ U ∧ f '' U ⊆ V) := by rfl
@[simp, grind =] lemma isSlightlyContraTStarContinuous_iff {T : TopologyOperator X} {f : X → Y} :
    IsSlightlyContraTStarContinuous T f ↔
      ∀ x V, IsClopen V → f x ∈ V → ∃ U, IsTStarClosed T U ∧ x ∈ U ∧ f '' U ⊆ V := by rfl
/-- If preimages of clopen sets are $T^*$-closed, then $f$ is slightly contra-$T^*$-continuous. -/
theorem isSlightlyContraTStarContinuous_of_forall_isClopen_preimage
    {T : TopologyOperator X} {f : X → Y}
    (h : ∀ V : Set Y, IsClopen V → IsTStarClosed T (f ⁻¹' V)) :
    IsSlightlyContraTStarContinuous T f :=
  isSlightlyContraTStarContinuous_iff.mpr fun _ V hV hfx ↦
    ⟨f ⁻¹' V, h V hV, hfx, image_preimage_subset f V⟩
/-- A map $f : X \to Y$ is *weakly contra-$T^*$-continuous* if
$T^*\mathrm{Cl}(f^{-1}(S)) \subseteq f^{-1}(V)$ for closed $S$, open $V$, and $S \subseteq V$. -/
def IsWeaklyContraTStarContinuous (T : TopologyOperator X) (f : X → Y) : Prop :=
  ∀ S V, IsClosed S → IsOpen V → S ⊆ V → tStarClosure T (f ⁻¹' S) ⊆ f ⁻¹' V
lemma isWeaklyContraTStarContinuous_def (T : TopologyOperator X) (f : X → Y) :
    IsWeaklyContraTStarContinuous T f =
      (∀ S V, IsClosed S → IsOpen V → S ⊆ V → tStarClosure T (f ⁻¹' S) ⊆ f ⁻¹' V) := by rfl
@[simp, grind =] lemma isWeaklyContraTStarContinuous_iff {T : TopologyOperator X} {f : X → Y} :
    IsWeaklyContraTStarContinuous T f ↔
      ∀ S V, IsClosed S → IsOpen V → S ⊆ V → tStarClosure T (f ⁻¹' S) ⊆ f ⁻¹' V := by rfl
/-- A map $f : X \to Y$ is *weakly almost contra-$T^*$-continuous* if
$T^*\mathrm{Cl}(f^{-1}(S)) \subseteq f^{-1}(V)$ for regular closed $S$, regular open $V$,
$S \subseteq V$. -/
def IsWeaklyAlmostContraTStarContinuous (T : TopologyOperator X) (f : X → Y) : Prop :=
  ∀ S V, IsRegularClosed S → IsRegularOpen V → S ⊆ V → tStarClosure T (f ⁻¹' S) ⊆ f ⁻¹' V
lemma isWeaklyAlmostContraTStarContinuous_def (T : TopologyOperator X) (f : X → Y) :
    IsWeaklyAlmostContraTStarContinuous T f =
      (∀ S V, IsRegularClosed S → IsRegularOpen V → S ⊆ V →
        tStarClosure T (f ⁻¹' S) ⊆ f ⁻¹' V) := by rfl
@[simp, grind =]
lemma isWeaklyAlmostContraTStarContinuous_iff {T : TopologyOperator X} {f : X → Y} :
    IsWeaklyAlmostContraTStarContinuous T f ↔
      ∀ S V, IsRegularClosed S → IsRegularOpen V → S ⊆ V →
        tStarClosure T (f ⁻¹' S) ⊆ f ⁻¹' V := by rfl

end TStarContinuity

section CompactnessVariants
universe u

private lemma elim_finite_subcover_of_forall {X : Type*} {P : Set X → Prop}
    (hX : ∀ 𝒞 : Set (Set X), (∀ W ∈ 𝒞, P W) → ⋃₀ 𝒞 = Set.univ →
      ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒞 ∧ (⋃ W ∈ ℱ, W) = Set.univ)
    {ι : Type*} (V : ι → Set X) (hV : ∀ i, P (V i)) (hcov : (⋃ i, V i) = Set.univ) :
    ∃ s : Finset ι, (⋃ i ∈ s, V i) = Set.univ := by
  classical
  have hrange : ∀ W ∈ range V, P W := by rintro _ ⟨i, rfl⟩; exact hV i
  obtain ⟨ℱ, hℱ_sub, hℱ_cov⟩ := hX (range V) hrange ((sUnion_range V).trans hcov)
  have hex : ∀ W : ℱ, ∃ i : ι, V i = W.1 := fun W ↦ hℱ_sub W.2
  choose g hg using hex
  refine ⟨ℱ.attach.image g, Subset.antisymm (subset_univ _) ?_⟩
  rw [← hℱ_cov]; intro x hx; rcases mem_iUnion₂.mp hx with ⟨W, hW_mem, hxW⟩
  exact mem_iUnion₂.mpr ⟨g ⟨W, hW_mem⟩, Finset.mem_image_of_mem g (Finset.mem_attach _ _),
    (hg ⟨W, hW_mem⟩).symm ▸ hxW⟩

private lemma forall_cover_iff_indexed {X : Type u} {P : Set X → Prop} :
    (∀ 𝒞 : Set (Set X), (∀ W ∈ 𝒞, P W) → ⋃₀ 𝒞 = Set.univ →
      ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒞 ∧ (⋃ W ∈ ℱ, W) = Set.univ) ↔
      ∀ {ι : Type u} (V : ι → Set X), (∀ i, P (V i)) →
        (⋃ i, V i) = Set.univ → ∃ s : Finset ι, (⋃ i ∈ s, V i) = Set.univ := by
  refine ⟨fun hX _ V hV hcov ↦ elim_finite_subcover_of_forall hX V hV hcov, fun h 𝒞 h𝒞 hcov ↦ ?_⟩
  classical
  obtain ⟨s, hs⟩ := h (fun W : 𝒞 ↦ (W : Set X)) (fun W ↦ h𝒞 W.1 W.2)
    (sUnion_eq_iUnion.symm.trans hcov)
  refine ⟨s.image Subtype.val, ?_, Subset.antisymm (subset_univ _) ?_⟩
  · rintro _ hx; rcases Finset.mem_image.mp hx with ⟨W, _, rfl⟩; exact W.2
  · rw [← hs]; intro x hx; rcases mem_iUnion₂.mp hx with ⟨W, hWs, hxW⟩
    exact mem_iUnion₂.mpr ⟨W.1, Finset.mem_image_of_mem Subtype.val hWs, hxW⟩

/-- A space $X$ is a *$\Sigma$-space* if every open set is a union of regular closed sets. -/
def IsSigmaSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∃ 𝒮 : Set (Set X), (∀ S ∈ 𝒮, IsRegularClosed S) ∧ U = ⋃₀ 𝒮
lemma isSigmaSpace_def (X : Type*) [TopologicalSpace X] :
    IsSigmaSpace X =
      (∀ U : Set X, IsOpen U → ∃ 𝒮, (∀ S ∈ 𝒮, IsRegularClosed S) ∧ U = ⋃₀ 𝒮) := by rfl
@[simp, grind =] lemma isSigmaSpace_iff {X : Type*} [TopologicalSpace X] :
    IsSigmaSpace X ↔ ∀ U : Set X, IsOpen U → ∃ 𝒮, (∀ S ∈ 𝒮, IsRegularClosed S) ∧ U = ⋃₀ 𝒮 := by rfl
/-- Pointwise characterization of `Papers.arxiv_1901_09204.IsSigmaSpace`. -/
theorem isSigmaSpace_iff_forall_mem_isOpen {X : Type*} [TopologicalSpace X] :
    IsSigmaSpace X ↔
      ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ S : Set X, IsRegularClosed S ∧ x ∈ S ∧ S ⊆ U := by
  rw [isSigmaSpace_iff]; refine ⟨fun hX U hU x hxU ↦ ?_, fun h U hU ↦ ?_⟩
  · rcases hX U hU with ⟨𝒮, h𝒮, hU_eq⟩
    rcases mem_sUnion.mp (hU_eq ▸ hxU) with ⟨S, hS_mem, hxS⟩
    exact ⟨S, h𝒮 S hS_mem, hxS, hU_eq ▸ subset_sUnion_of_mem hS_mem⟩
  · refine ⟨{S | IsRegularClosed S ∧ S ⊆ U}, fun _ hS ↦ hS.1, Subset.antisymm (fun x hxU ↦ ?_)
      (sUnion_subset fun _ hS ↦ hS.2)⟩
    rcases h U hU x hxU with ⟨S, hS_reg, hxS, hSU⟩; exact mem_sUnion_of_mem hxS ⟨hS_reg, hSU⟩
/-- Every regular topological space is a $\Sigma$-space. -/
theorem IsSigmaSpace.of_regularSpace {X : Type*} [TopologicalSpace X] [RegularSpace X] :
    IsSigmaSpace X := by
  rw [isSigmaSpace_iff_forall_mem_isOpen]; intro U hU x hxU
  rcases exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU) with ⟨W, hW_nhds, hW_closed, hWU⟩
  rcases mem_nhds_iff.mp hW_nhds with ⟨G, hGW, hG_open, hxG⟩
  exact ⟨closure G, isRegularClosed_closure_of_isOpen hG_open, subset_closure hxG,
    (closure_minimal hGW hW_closed).trans hWU⟩

/-- A space $X$ is *$R$-compact* if every regular open cover admits a finite subcover. -/
def IsRCompactSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒞 : Set (Set X), (∀ V ∈ 𝒞, IsRegularOpen V) → ⋃₀ 𝒞 = Set.univ →
    ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒞 ∧ (⋃ V ∈ ℱ, V) = Set.univ
lemma isRCompactSpace_def (X : Type*) [TopologicalSpace X] :
    IsRCompactSpace X =
      (∀ 𝒞 : Set (Set X), (∀ V ∈ 𝒞, IsRegularOpen V) → ⋃₀ 𝒞 = Set.univ →
        ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒞 ∧ (⋃ V ∈ ℱ, V) = Set.univ) := by rfl
@[simp, grind =] lemma isRCompactSpace_iff {X : Type*} [TopologicalSpace X] :
    IsRCompactSpace X ↔
      ∀ 𝒞 : Set (Set X), (∀ V ∈ 𝒞, IsRegularOpen V) → ⋃₀ 𝒞 = Set.univ →
        ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒞 ∧ (⋃ V ∈ ℱ, V) = Set.univ := by rfl
/-- Elimination of a finite subcover from any indexed regular open cover. -/
theorem IsRCompactSpace.elim_finite_subcover {X : Type*} [TopologicalSpace X]
    (hX : IsRCompactSpace X) {ι : Type*} (V : ι → Set X) (hV : ∀ i, IsRegularOpen (V i))
    (hcov : (⋃ i, V i) = Set.univ) : ∃ s : Finset ι, (⋃ i ∈ s, V i) = Set.univ :=
  elim_finite_subcover_of_forall (isRCompactSpace_iff.mp hX) V hV hcov
/-- Indexed-family characterization of `Papers.arxiv_1901_09204.IsRCompactSpace`. -/
theorem isRCompactSpace_iff_indexed {X : Type u} [TopologicalSpace X] :
    IsRCompactSpace X ↔ ∀ {ι : Type u} (V : ι → Set X), (∀ i, IsRegularOpen (V i)) →
      (⋃ i, V i) = Set.univ → ∃ s : Finset ι, (⋃ i ∈ s, V i) = Set.univ :=
  isRCompactSpace_iff.trans forall_cover_iff_indexed
/-- Every compact topological space is $R$-compact. -/
theorem isRCompactSpace_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    IsRCompactSpace X := by
  rw [isRCompactSpace_iff_indexed]; intro ι V hV hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V (fun i ↦ (hV i).isOpen) hcov.symm.subset
  exact ⟨s, Subset.antisymm (subset_univ _) hs⟩

/-- $(X, \tau, T)$ is *contra-$T^*$-compact* if every $T^*$-closed cover has a finite subcover. -/
def IsContraTStarCompact {X : Type*} [TopologicalSpace X] (T : TopologyOperator X) : Prop :=
  ∀ 𝒞 : Set (Set X), (∀ U ∈ 𝒞, IsTStarClosed T U) → ⋃₀ 𝒞 = Set.univ →
    ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒞 ∧ (⋃ U ∈ ℱ, U) = Set.univ
lemma isContraTStarCompact_def {X : Type*} [TopologicalSpace X] (T : TopologyOperator X) :
    IsContraTStarCompact T =
      (∀ 𝒞 : Set (Set X), (∀ U ∈ 𝒞, IsTStarClosed T U) → ⋃₀ 𝒞 = Set.univ →
        ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒞 ∧ (⋃ U ∈ ℱ, U) = Set.univ) := by rfl
@[simp, grind =] lemma isContraTStarCompact_iff {X : Type*} [TopologicalSpace X]
    {T : TopologyOperator X} :
    IsContraTStarCompact T ↔
      ∀ 𝒞 : Set (Set X), (∀ U ∈ 𝒞, IsTStarClosed T U) → ⋃₀ 𝒞 = Set.univ →
        ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒞 ∧ (⋃ U ∈ ℱ, U) = Set.univ := by rfl
/-- Elimination of a finite subcover from any indexed $T^*$-closed cover. -/
theorem IsContraTStarCompact.elim_finite_subcover {X : Type*} [TopologicalSpace X]
    {T : TopologyOperator X} (hX : IsContraTStarCompact T) {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsTStarClosed T (U i)) (hcov : (⋃ i, U i) = Set.univ) :
    ∃ s : Finset ι, (⋃ i ∈ s, U i) = Set.univ :=
  elim_finite_subcover_of_forall (isContraTStarCompact_iff.mp hX) U hU hcov
/-- Indexed-family characterization of `Papers.arxiv_1901_09204.IsContraTStarCompact`. -/
theorem isContraTStarCompact_iff_indexed {X : Type u} [TopologicalSpace X]
    {T : TopologyOperator X} :
    IsContraTStarCompact T ↔ ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsTStarClosed T (U i)) →
      (⋃ i, U i) = Set.univ → ∃ s : Finset ι, (⋃ i ∈ s, U i) = Set.univ :=
  isContraTStarCompact_iff.trans forall_cover_iff_indexed

end CompactnessVariants

section GraphInter
/-- For any map $f : X \to Y$ and subsets $U \subseteq X$, $V \subseteq Y$, $(U \times V)$ is
disjoint from $G(f)$ iff $f(U) \cap V = \emptyset$. -/
theorem prod_inter_graphOn_univ_eq_empty_iff {X Y : Type*} {f : X → Y} {U : Set X} {V : Set Y} :
    (U ×ˢ V) ∩ Set.univ.graphOn f = ∅ ↔ f '' U ∩ V = ∅ := by
  simp only [eq_empty_iff_forall_notMem, mem_inter_iff, mem_prod, mem_graphOn, mem_univ, true_and,
    mem_image, Prod.forall]
  exact ⟨fun h y ⟨⟨x, hxU, hfx⟩, hyV⟩ ↦ h x y ⟨⟨hxU, hyV⟩, hfx⟩,
    fun h x y ⟨⟨hxU, hyV⟩, hfx⟩ ↦ h y ⟨⟨x, hxU, hfx⟩, hyV⟩⟩
end GraphInter

section GTStarRClosed
variable {X : Type*} [TopologicalSpace X]

/-- A subset $S \subseteq X$ is *generalized $T^*$-regular closed* (*g$T^*$r-closed*) if
$T^*\mathrm{Cl}(S) \subseteq U$ whenever $U \subseteq X$ is regular open and $S \subseteq U$. -/
def IsGTStarRClosed (T : TopologyOperator X) (S : Set X) : Prop :=
  ∀ U, IsRegularOpen U → S ⊆ U → tStarClosure T S ⊆ U
lemma isGTStarRClosed_def (T : TopologyOperator X) (S : Set X) :
    IsGTStarRClosed T S = (∀ U, IsRegularOpen U → S ⊆ U → tStarClosure T S ⊆ U) := by rfl
@[simp, grind =] lemma isGTStarRClosed_iff {T : TopologyOperator X} {S : Set X} :
    IsGTStarRClosed T S ↔ ∀ U, IsRegularOpen U → S ⊆ U → tStarClosure T S ⊆ U := by rfl

end GTStarRClosed

section GraphsAndIrresolute
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map $f : X \to Y$ has a *$T^*$-regular graph* if every $p \notin G(f)$ admits a $T^*$-closed
$U \ni p.1$ and a regular open $V \ni p.2$ with $(U \times V) \cap G(f) = \emptyset$. -/
def HasTStarRegularGraph (T : TopologyOperator X) (f : X → Y) : Prop :=
  ∀ p : X × Y, p ∉ Set.univ.graphOn f →
    ∃ U V, IsTStarClosed T U ∧ IsRegularOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧
      (U ×ˢ V) ∩ Set.univ.graphOn f = ∅
lemma hasTStarRegularGraph_def (T : TopologyOperator X) (f : X → Y) :
    HasTStarRegularGraph T f =
      (∀ p : X × Y, p ∉ Set.univ.graphOn f → ∃ U V, IsTStarClosed T U ∧ IsRegularOpen V ∧
        p.1 ∈ U ∧ p.2 ∈ V ∧ (U ×ˢ V) ∩ Set.univ.graphOn f = ∅) := by rfl
@[simp, grind =] lemma hasTStarRegularGraph_iff {T : TopologyOperator X} {f : X → Y} :
    HasTStarRegularGraph T f ↔
      ∀ p : X × Y, p ∉ Set.univ.graphOn f → ∃ U V, IsTStarClosed T U ∧ IsRegularOpen V ∧
        p.1 ∈ U ∧ p.2 ∈ V ∧ (U ×ˢ V) ∩ Set.univ.graphOn f = ∅ := by rfl
/-- Characterization of `Papers.arxiv_1901_09204.HasTStarRegularGraph` via
$f(U) \cap V = \emptyset$. -/
theorem hasTStarRegularGraph_iff_image {T : TopologyOperator X} {f : X → Y} :
    HasTStarRegularGraph T f ↔ ∀ p : X × Y, p ∉ Set.univ.graphOn f →
      ∃ U V, IsTStarClosed T U ∧ IsRegularOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧ f '' U ∩ V = ∅ := by
  simp only [hasTStarRegularGraph_iff, prod_inter_graphOn_univ_eq_empty_iff]

/-- A map $f : X \to Y$ has a *contra-$T^*$-regular graph* if every $p \notin G(f)$ admits a
$T^*$-closed $U \ni p.1$ and regular closed $V \ni p.2$ disjoint from $G(f)$. -/
def HasContraTStarRegularGraph (T : TopologyOperator X) (f : X → Y) : Prop :=
  ∀ p : X × Y, p ∉ Set.univ.graphOn f →
    ∃ U V, IsTStarClosed T U ∧ IsRegularClosed V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧
      (U ×ˢ V) ∩ Set.univ.graphOn f = ∅
lemma hasContraTStarRegularGraph_def (T : TopologyOperator X) (f : X → Y) :
    HasContraTStarRegularGraph T f =
      (∀ p : X × Y, p ∉ Set.univ.graphOn f → ∃ U V, IsTStarClosed T U ∧ IsRegularClosed V ∧
        p.1 ∈ U ∧ p.2 ∈ V ∧ (U ×ˢ V) ∩ Set.univ.graphOn f = ∅) := by rfl
@[simp, grind =] lemma hasContraTStarRegularGraph_iff {T : TopologyOperator X} {f : X → Y} :
    HasContraTStarRegularGraph T f ↔
      ∀ p : X × Y, p ∉ Set.univ.graphOn f → ∃ U V, IsTStarClosed T U ∧ IsRegularClosed V ∧
        p.1 ∈ U ∧ p.2 ∈ V ∧ (U ×ˢ V) ∩ Set.univ.graphOn f = ∅ := by rfl
/-- Characterization of `HasContraTStarRegularGraph` via $f(U) \cap V = \emptyset$. -/
theorem hasContraTStarRegularGraph_iff_image {T : TopologyOperator X} {f : X → Y} :
    HasContraTStarRegularGraph T f ↔ ∀ p : X × Y, p ∉ Set.univ.graphOn f →
      ∃ U V, IsTStarClosed T U ∧ IsRegularClosed V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧ f '' U ∩ V = ∅ := by
  simp only [hasContraTStarRegularGraph_iff, prod_inter_graphOn_univ_eq_empty_iff]

/-- A map $f : X \to Y$ is *approximately $T^*$-regular irresolute* (*a$T^*$r-irresolute*) if
$T^*\mathrm{Cl}(S) \subseteq f^{-1}(V)$ for regular open $V$ and g$T^*$r-closed
$S \subseteq f^{-1}(V)$. -/
def IsATStarRIrresolute (T : TopologyOperator X) (f : X → Y) : Prop :=
  ∀ V S, IsRegularOpen V → IsGTStarRClosed T S → S ⊆ f ⁻¹' V → tStarClosure T S ⊆ f ⁻¹' V
lemma isATStarRIrresolute_def (T : TopologyOperator X) (f : X → Y) :
    IsATStarRIrresolute T f =
      (∀ V S, IsRegularOpen V → IsGTStarRClosed T S → S ⊆ f ⁻¹' V →
        tStarClosure T S ⊆ f ⁻¹' V) := by rfl
@[simp, grind =] lemma isATStarRIrresolute_iff {T : TopologyOperator X} {f : X → Y} :
    IsATStarRIrresolute T f ↔
      ∀ V S, IsRegularOpen V → IsGTStarRClosed T S → S ⊆ f ⁻¹' V →
        tStarClosure T S ⊆ f ⁻¹' V := by rfl
/-- $f : X \to Y$ is *almost g$T^*$r-continuous* if regular closed preimages are g$T^*$r-closed. -/
def IsAlmostGTStarRContinuous (T : TopologyOperator X) (f : X → Y) : Prop :=
  ∀ S, IsRegularClosed S → IsGTStarRClosed T (f ⁻¹' S)
lemma isAlmostGTStarRContinuous_def (T : TopologyOperator X) (f : X → Y) :
    IsAlmostGTStarRContinuous T f = (∀ S, IsRegularClosed S → IsGTStarRClosed T (f ⁻¹' S)) := by rfl
@[simp, grind =] lemma isAlmostGTStarRContinuous_iff {T : TopologyOperator X} {f : X → Y} :
    IsAlmostGTStarRContinuous T f ↔ ∀ S, IsRegularClosed S → IsGTStarRClosed T (f ⁻¹' S) := by rfl

end GraphsAndIrresolute
end Papers.arxiv_1901_09204
