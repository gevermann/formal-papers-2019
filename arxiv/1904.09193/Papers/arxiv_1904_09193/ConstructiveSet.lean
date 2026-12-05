module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cécilia Pradic, Chad E. Brown,
   "Cantor-Bernstein implies Excluded Middle", arXiv:1904.09193 (v3),
   https://arxiv.org/abs/1904.09193. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.ZFC.Basic
import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Constructive Set-Theoretic Foundations on `ZFSet`

Constructive set-theoretic infrastructure on Mathlib's `ZFSet.{u}` for formalizing
Pradic and Brown's proof that the Cantor–Bernstein theorem implies the law of excluded middle
(`arXiv:1904.09193v3`). All theorems and lemmas in this module are tagged `@[constructive_zf]`
and avoid `Classical.choice` entirely (relying only on `propext` and `Quot.sound`, within
standard Lean axioms).

In particular, Mathlib's `ZFSet.mem_pairSep` (and hence `ZFSet.mem_prod` and
`ZFSet.pair_mem_prod`) uses `Classical.choice` via `grind`, so this module proves a
constructive replacement `mem_pairSep_iff` directly from `ZFSet.mem_sep`, `ZFSet.mem_powerset`,
`ZFSet.mem_union`, `ZFSet.mem_singleton`, and `ZFSet.mem_pair`.

## Main declarations

* `mem_pairSep_iff`, `mem_prod_iff`, `pair_mem_prod_iff`: constructive membership APIs for
  `ZFSet.pairSep` and `ZFSet.prod`.
* `zeroSet`, `oneSet`, `twoSet`, `omegaProp`, `propSubsingleton`: canonical ZF truth-value
  carrier `Ω = 𝒫(1)`, booleans `2 = {0, 1}`, and subsingleton encodings `{0 | P}`.
* `excludedMiddleZF`, `excludedMiddleZF_iff_forall_prop`,
  `excludedMiddleZF_iff_omegaProp_bij_twoSet`: internal ZF formulation of excluded middle
  and its equivalences with `∀ P : Prop, P ∨ ¬ P` and `Ω ≅ 2`.
* `inlSet`, `inrSet`, `sumSet`: Kuratowski-pair disjoint union `A + B`.
* `IsInjFunc`, `IsSurjFunc`, `IsBijFunc`, `idFunc`, `invFunc`, `compFunc`: injective,
  surjective, and bijective ZF set functions and their basic constructions.
* `InjSurjPrinciple`, `CantorBernsteinBB`, `CantorBernstein`, `cantorBernstein_of_cbbb`:
  set-theoretic choice-like surjection principle, Banaschewski–Brümmer–Cantor–Bernstein
  (Definition 2.1), and Cantor–Bernstein.
* `natToZF`, `natToZF_eq_mk_ofNat`, `natToZF_mem_omega`, `mem_omega_iff`, `mem_natToZF_iff`,
  `natToZF_injective`, `omega_induction`: constructive interface for finite von Neumann
  ordinals inside `ZFSet.omega`.

## Source correspondence

Corresponds to the section "Foundational and notational preliminaries" and Definition 2.1
(`CBBB`), together with `CB` and `EM`, in `arXiv:1904.09193v3` (`cbemf.tex`).
-/

@[expose] public section

namespace Papers.arxiv_1904_09193

universe u

/-! ### Constructive `pairSep` and `prod` membership -/

/-- Constructive membership characterization for `ZFSet.pairSep`. -/
@[constructive_zf]
theorem mem_pairSep_iff {p : ZFSet.{u} → ZFSet.{u} → Prop} {x y z : ZFSet.{u}} :
    z ∈ ZFSet.pairSep p x y ↔ ∃ a ∈ x, ∃ b ∈ y, z = ZFSet.pair a b ∧ p a b := by
  refine ZFSet.mem_sep.trans ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨a, ha, b, hb, rfl, _⟩
  refine ZFSet.mem_powerset.mpr fun w hw => ?_
  change w ∈ ({{a}, {a, b}} : ZFSet.{u}) at hw
  rcases ZFSet.mem_pair.mp hw with rfl | rfl
  · refine ZFSet.mem_powerset.mpr fun t ht => ?_
    rw [ZFSet.mem_singleton.mp ht]
    exact ZFSet.mem_union.mpr (Or.inl ha)
  · refine ZFSet.mem_powerset.mpr fun t ht => ?_
    rcases ZFSet.mem_pair.mp ht with rfl | rfl
    · exact ZFSet.mem_union.mpr (Or.inl ha)
    · exact ZFSet.mem_union.mpr (Or.inr hb)

/-- Constructive membership characterization for `ZFSet.prod`. -/
@[constructive_zf]
theorem mem_prod_iff {x y z : ZFSet.{u}} :
    z ∈ ZFSet.prod x y ↔ ∃ a ∈ x, ∃ b ∈ y, z = ZFSet.pair a b := by
  change z ∈ ZFSet.pairSep (fun _ _ => True) x y ↔ _
  refine mem_pairSep_iff.trans ?_
  constructor
  · rintro ⟨a, ha, b, hb, hz, _⟩
    exact ⟨a, ha, b, hb, hz⟩
  · rintro ⟨a, ha, b, hb, hz⟩
    exact ⟨a, ha, b, hb, hz, trivial⟩

/-- Constructive characterization of when a Kuratowski pair belongs to `ZFSet.prod x y`. -/
@[constructive_zf]
theorem pair_mem_prod_iff {x y a b : ZFSet.{u}} :
    ZFSet.pair a b ∈ ZFSet.prod x y ↔ a ∈ x ∧ b ∈ y := by
  refine mem_prod_iff.trans ?_
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    rcases ZFSet.pair_inj.mp h with ⟨rfl, rfl⟩
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-! ### Finite sets, truth values `Ω`, and subsingletons -/

/-- The empty set `0 = ∅` as a `ZFSet`. -/
def zeroSet : ZFSet.{u} := ∅

/-- Unfolding lemma for `zeroSet`. -/
@[constructive_zf]
theorem zeroSet_def : zeroSet.{u} = ∅ := rfl

/-- The singleton set `1 = {∅}` as a `ZFSet`. -/
def oneSet : ZFSet.{u} := {∅}

/-- Unfolding lemma for `oneSet`. -/
@[constructive_zf]
theorem oneSet_def : oneSet.{u} = {zeroSet.{u}} := rfl

/-- The two-element set `2 = {∅, {∅}}` as a `ZFSet`. -/
def twoSet : ZFSet.{u} := {∅, {∅}}

/-- Unfolding lemma for `twoSet`. -/
@[constructive_zf]
theorem twoSet_def : twoSet.{u} = {zeroSet.{u}, oneSet.{u}} := rfl

/-- The set of truth values `Ω = 𝒫(1)` as a `ZFSet`. -/
def omegaProp : ZFSet.{u} := ZFSet.powerset oneSet

/-- Unfolding lemma for `omegaProp`. -/
@[constructive_zf]
theorem omegaProp_def : omegaProp.{u} = ZFSet.powerset oneSet.{u} := rfl

/-- The subsingleton `{0 | P} = {x ∈ 1 | P}` representing a proposition `P : Prop`. -/
def propSubsingleton (P : Prop) : ZFSet.{u} := oneSet.sep (fun _ => P)

/-- Unfolding lemma for `propSubsingleton`. -/
@[constructive_zf]
theorem propSubsingleton_def (P : Prop) :
    propSubsingleton.{u} P = oneSet.{u}.sep (fun _ => P) := rfl

/-- The sets `0` and `1` are distinct. -/
@[simp, constructive_zf]
theorem zeroSet_ne_oneSet : zeroSet.{u} ≠ oneSet.{u} := by
  intro h
  have h0 : zeroSet.{u} ∈ oneSet.{u} := by
    rw [oneSet_def]
    exact ZFSet.mem_singleton.mpr rfl
  rw [← h] at h0
  exact ZFSet.notMem_empty zeroSet.{u} h0

/-- The sets `1` and `0` are distinct. -/
@[constructive_zf]
theorem oneSet_ne_zeroSet : oneSet.{u} ≠ zeroSet.{u} :=
  zeroSet_ne_oneSet.symm

/-- Membership in `oneSet` characterizes equality with `zeroSet`. -/
@[simp, constructive_zf]
theorem mem_oneSet_iff {x : ZFSet.{u}} : x ∈ oneSet.{u} ↔ x = zeroSet.{u} :=
  ZFSet.mem_singleton

/-- `zeroSet` belongs to `oneSet`. -/
@[constructive_zf]
theorem zeroSet_mem_oneSet : zeroSet.{u} ∈ oneSet.{u} :=
  mem_oneSet_iff.mpr rfl

/-- Membership in `twoSet` characterizes equality with `zeroSet` or `oneSet`. -/
@[simp, constructive_zf]
theorem mem_twoSet_iff {x : ZFSet.{u}} :
    x ∈ twoSet.{u} ↔ x = zeroSet.{u} ∨ x = oneSet.{u} :=
  ZFSet.mem_pair

/-- `zeroSet` belongs to `twoSet`. -/
@[constructive_zf]
theorem zeroSet_mem_twoSet : zeroSet.{u} ∈ twoSet.{u} :=
  mem_twoSet_iff.mpr (Or.inl rfl)

/-- `oneSet` belongs to `twoSet`. -/
@[constructive_zf]
theorem oneSet_mem_twoSet : oneSet.{u} ∈ twoSet.{u} :=
  mem_twoSet_iff.mpr (Or.inr rfl)

/-- Membership in `omegaProp` characterizes subsets of `oneSet`. -/
@[simp, constructive_zf]
theorem mem_omegaProp_iff {p : ZFSet.{u}} : p ∈ omegaProp.{u} ↔ p ⊆ oneSet.{u} :=
  ZFSet.mem_powerset

/-- Membership characterization for `propSubsingleton P`. -/
@[constructive_zf]
theorem mem_propSubsingleton_iff {x : ZFSet.{u}} {P : Prop} :
    x ∈ propSubsingleton.{u} P ↔ x = zeroSet.{u} ∧ P :=
  ZFSet.mem_sep.trans (and_congr_left' mem_oneSet_iff)

/-- Every `propSubsingleton P` is a subset of `oneSet`. -/
@[simp, constructive_zf]
theorem propSubsingleton_subset_oneSet (P : Prop) : propSubsingleton.{u} P ⊆ oneSet.{u} :=
  fun _ hx => mem_oneSet_iff.mpr (mem_propSubsingleton_iff.mp hx).1

/-- Every `propSubsingleton P` belongs to `omegaProp`. -/
@[constructive_zf]
theorem propSubsingleton_mem_omegaProp (P : Prop) :
    propSubsingleton.{u} P ∈ omegaProp.{u} :=
  mem_omegaProp_iff.mpr (propSubsingleton_subset_oneSet P)

/-- `zeroSet` belongs to `propSubsingleton P` if and only if `P` holds. -/
@[simp, constructive_zf]
theorem zeroSet_mem_propSubsingleton_iff (P : Prop) :
    zeroSet.{u} ∈ propSubsingleton.{u} P ↔ P :=
  ⟨fun h => (mem_propSubsingleton_iff.mp h).2, fun h => mem_propSubsingleton_iff.mpr ⟨rfl, h⟩⟩

/-- Any element of `propSubsingleton P` is equal to `zeroSet`. -/
@[constructive_zf]
theorem eq_zeroSet_of_mem_propSubsingleton {x : ZFSet.{u}} {P : Prop}
    (h : x ∈ propSubsingleton.{u} P) : x = zeroSet.{u} :=
  (mem_propSubsingleton_iff.mp h).1

/-- `propSubsingleton P` equals `oneSet` if and only if `P` holds. -/
@[constructive_zf]
theorem propSubsingleton_eq_oneSet_iff {P : Prop} :
    propSubsingleton.{u} P = oneSet.{u} ↔ P := by
  constructor
  · intro h
    have hz : zeroSet.{u} ∈ propSubsingleton.{u} P := by
      rw [h]
      exact zeroSet_mem_oneSet
    exact (zeroSet_mem_propSubsingleton_iff P).mp hz
  · intro h
    apply ZFSet.ext
    intro x
    rw [mem_propSubsingleton_iff, mem_oneSet_iff]
    exact ⟨And.left, fun hx => ⟨hx, h⟩⟩

/-- `propSubsingleton P` is nonempty if and only if `P` holds. -/
@[constructive_zf]
theorem propSubsingleton_nonempty_iff {P : Prop} :
    (propSubsingleton.{u} P).Nonempty ↔ P :=
  ⟨fun ⟨_, hx⟩ => (mem_propSubsingleton_iff.mp hx).2,
   fun h => ⟨zeroSet.{u}, (zeroSet_mem_propSubsingleton_iff P).mpr h⟩⟩

/-- `propSubsingleton P` equals `zeroSet` if and only if `¬ P` holds. -/
@[constructive_zf]
theorem propSubsingleton_eq_zeroSet_iff {P : Prop} :
    propSubsingleton.{u} P = zeroSet.{u} ↔ ¬ P := by
  constructor
  · intro h hp
    have hz : zeroSet.{u} ∈ propSubsingleton.{u} P :=
      (zeroSet_mem_propSubsingleton_iff P).mpr hp
    rw [h] at hz
    exact ZFSet.notMem_empty zeroSet.{u} hz
  · intro hnp
    apply ZFSet.ext
    intro x
    refine ⟨fun hx => False.elim (hnp (mem_propSubsingleton_iff.mp hx).2), ?_⟩
    intro hx
    exact False.elim (ZFSet.notMem_empty x hx)

/-- Any element of `omegaProp` not equal to `oneSet` is `zeroSet`. -/
@[constructive_zf]
theorem eq_zeroSet_of_mem_omegaProp_of_ne_oneSet {p : ZFSet.{u}}
    (hp : p ∈ omegaProp.{u}) (hne : p ≠ oneSet.{u}) : p = zeroSet.{u} := by
  have hsub : p ⊆ oneSet.{u} := mem_omegaProp_iff.mp hp
  apply ZFSet.ext
  intro x
  refine ⟨fun hx => ?_, fun hx => False.elim (ZFSet.notMem_empty x hx)⟩
  have hxz : x = zeroSet.{u} := mem_oneSet_iff.mp (hsub hx)
  apply False.elim
  apply hne
  apply ZFSet.ext
  intro y
  refine ⟨fun hy => hsub hy, fun hy => ?_⟩
  rw [mem_oneSet_iff.mp hy, ← hxz]
  exact hx

/-! ### Internal ZF Excluded Middle -/

/-- Excluded middle internal to `ZFSet`: every `p ∈ Ω` satisfies `p = 1 ∨ p ≠ 1`. -/
def excludedMiddleZF : Prop :=
  ∀ p ∈ omegaProp.{u}, p = oneSet.{u} ∨ p ≠ oneSet.{u}

/-- Unfolding lemma for `excludedMiddleZF`. -/
@[constructive_zf]
theorem excludedMiddleZF_def :
    excludedMiddleZF.{u} ↔ ∀ p ∈ omegaProp.{u}, p = oneSet.{u} ∨ p ≠ oneSet.{u} :=
  Iff.rfl

/-- Internal ZF excluded middle is equivalent to `∀ P : Prop, P ∨ ¬ P`. -/
@[constructive_zf]
theorem excludedMiddleZF_iff_forall_prop :
    excludedMiddleZF.{u} ↔ ∀ P : Prop, P ∨ ¬ P := by
  constructor
  · intro hem P
    rcases hem (propSubsingleton.{u} P) (propSubsingleton_mem_omegaProp P) with h1 | hne
    · exact Or.inl (propSubsingleton_eq_oneSet_iff.mp h1)
    · exact Or.inr fun hp => hne (propSubsingleton_eq_oneSet_iff.mpr hp)
  · intro hprop p _
    exact hprop (p = oneSet.{u})

/-! ### Disjoint unions -/

/-- Left injection `a ↦ (0, a)` into `sumSet A B`. -/
def inlSet (a : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair zeroSet a

/-- Unfolding lemma for `inlSet`. -/
@[constructive_zf]
theorem inlSet_def (a : ZFSet.{u}) : inlSet a = ZFSet.pair zeroSet a := rfl

/-- Right injection `b ↦ (1, b)` into `sumSet A B`. -/
def inrSet (b : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair oneSet b

/-- Unfolding lemma for `inrSet`. -/
@[constructive_zf]
theorem inrSet_def (b : ZFSet.{u}) : inrSet b = ZFSet.pair oneSet b := rfl

/-- Disjoint union `A + B` realized inside `ZFSet` via tagged Kuratowski pairs. -/
def sumSet (A B : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun t x => t = zeroSet ∧ x ∈ A) {zeroSet} A ∪
    ZFSet.pairSep (fun t y => t = oneSet ∧ y ∈ B) {oneSet} B

/-- Unfolding lemma for `sumSet`. -/
@[constructive_zf]
theorem sumSet_def (A B : ZFSet.{u}) :
    sumSet A B =
      ZFSet.pairSep (fun t x => t = zeroSet ∧ x ∈ A) {zeroSet} A ∪
        ZFSet.pairSep (fun t y => t = oneSet ∧ y ∈ B) {oneSet} B :=
  rfl

/-- Injectivity of `inlSet`. -/
@[simp, constructive_zf]
theorem inlSet_inj {a₁ a₂ : ZFSet.{u}} : inlSet a₁ = inlSet a₂ ↔ a₁ = a₂ := by
  constructor
  · intro h
    exact (ZFSet.pair_inj.mp h).2
  · intro h
    rw [h]

/-- Injectivity of `inrSet`. -/
@[simp, constructive_zf]
theorem inrSet_inj {b₁ b₂ : ZFSet.{u}} : inrSet b₁ = inrSet b₂ ↔ b₁ = b₂ := by
  constructor
  · intro h
    exact (ZFSet.pair_inj.mp h).2
  · intro h
    rw [h]

/-- Left and right tagged elements are always distinct. -/
@[simp, constructive_zf]
theorem inlSet_ne_inrSet (a b : ZFSet.{u}) : inlSet a ≠ inrSet b := by
  intro h
  exact zeroSet_ne_oneSet (ZFSet.pair_inj.mp h).1

/-- Right and left tagged elements are always distinct. -/
@[constructive_zf]
theorem inrSet_ne_inlSet (b a : ZFSet.{u}) : inrSet b ≠ inlSet a :=
  (inlSet_ne_inrSet a b).symm

/-- Constructive membership characterization for `sumSet A B`. -/
@[constructive_zf]
theorem mem_sumSet_iff {A B z : ZFSet.{u}} :
    z ∈ sumSet A B ↔ (∃ a ∈ A, z = inlSet a) ∨ (∃ b ∈ B, z = inrSet b) := by
  change z ∈ ZFSet.pairSep _ {zeroSet} A ∪ ZFSet.pairSep _ {oneSet} B ↔ _
  rw [ZFSet.mem_union]
  constructor
  · rintro (hl | hr)
    · rcases mem_pairSep_iff.mp hl with ⟨t, _, a, ha, hz, rfl, _⟩
      exact Or.inl ⟨a, ha, hz⟩
    · rcases mem_pairSep_iff.mp hr with ⟨t, _, b, hb, hz, rfl, _⟩
      exact Or.inr ⟨b, hb, hz⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · refine Or.inl (mem_pairSep_iff.mpr ?_)
      exact ⟨zeroSet.{u}, ZFSet.mem_singleton.mpr rfl, a, ha, rfl, rfl, ha⟩
    · refine Or.inr (mem_pairSep_iff.mpr ?_)
      exact ⟨oneSet.{u}, ZFSet.mem_singleton.mpr rfl, b, hb, rfl, rfl, hb⟩

/-- Left tagged membership in `sumSet A B`. -/
@[simp, constructive_zf]
theorem inlSet_mem_sumSet {A B a : ZFSet.{u}} : inlSet a ∈ sumSet A B ↔ a ∈ A := by
  rw [mem_sumSet_iff]
  constructor
  · rintro (⟨a', ha', h⟩ | ⟨b, _, h⟩)
    · rw [inlSet_inj.mp h]
      exact ha'
    · exact False.elim (inlSet_ne_inrSet a b h)
  · intro ha
    exact Or.inl ⟨a, ha, rfl⟩

/-- Right tagged membership in `sumSet A B`. -/
@[simp, constructive_zf]
theorem inrSet_mem_sumSet {A B b : ZFSet.{u}} : inrSet b ∈ sumSet A B ↔ b ∈ B := by
  rw [mem_sumSet_iff]
  constructor
  · rintro (⟨a, _, h⟩ | ⟨b', hb', h⟩)
    · exact False.elim (inrSet_ne_inlSet b a h)
    · rw [inrSet_inj.mp h]
      exact hb'
  · intro hb
    exact Or.inr ⟨b, hb, rfl⟩

/-- If `A` is nonempty, then `sumSet A B` is nonempty. -/
@[constructive_zf]
theorem sumSet_nonempty_left {A B : ZFSet.{u}} (hA : A.Nonempty) :
    (sumSet A B).Nonempty := by
  rcases hA with ⟨a, ha⟩
  exact ⟨inlSet a, inlSet_mem_sumSet.mpr ha⟩

/-- If `B` is nonempty, then `sumSet A B` is nonempty. -/
@[constructive_zf]
theorem sumSet_nonempty_right {A B : ZFSet.{u}} (hB : B.Nonempty) :
    (sumSet A B).Nonempty := by
  rcases hB with ⟨b, hb⟩
  exact ⟨inrSet b, inrSet_mem_sumSet.mpr hb⟩

/-! ### Constructive `ZFSet.IsFunc`, injections, surjections, bijections, and principles -/

/-- Constructive characterization of `ZFSet.IsFunc` avoiding `ZFSet.mem_prod`. -/
@[constructive_zf]
theorem isFunc_iff {A B f : ZFSet.{u}} :
    ZFSet.IsFunc A B f ↔
      (∀ z ∈ f, ∃ a ∈ A, ∃ b ∈ B, z = ZFSet.pair a b) ∧
        (∀ a ∈ A, ∃! b, ZFSet.pair a b ∈ f) := by
  constructor
  · rintro ⟨hsub, huniq⟩
    exact ⟨fun z hz => mem_prod_iff.mp (hsub hz), huniq⟩
  · rintro ⟨hsub, huniq⟩
    exact ⟨fun z hz => mem_prod_iff.mpr (hsub z hz), huniq⟩

/-- Constructive criterion for a `ZFSet.pairSep` graph to be a function `A → B`. -/
@[constructive_zf]
theorem isFunc_of_pairSep {A B : ZFSet.{u}} {p : ZFSet.{u} → ZFSet.{u} → Prop}
    (huniq : ∀ a ∈ A, ∃ b ∈ B, p a b ∧ ∀ b' ∈ B, p a b' → b' = b) :
    ZFSet.IsFunc A B (ZFSet.pairSep p A B) := by
  refine isFunc_iff.mpr ⟨?_, ?_⟩
  · intro z hz
    rcases mem_pairSep_iff.mp hz with ⟨a, ha, b, hb, rfl, _⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · intro a ha
    rcases huniq a ha with ⟨b, hb, hpab, hbu⟩
    refine ⟨b, mem_pairSep_iff.mpr ⟨a, ha, b, hb, rfl, hpab⟩, ?_⟩
    intro b' hb'
    rcases mem_pairSep_iff.mp hb' with ⟨a', _, b'', hb'', heq, hp'⟩
    rcases ZFSet.pair_inj.mp heq with ⟨haa, rfl⟩
    rw [← haa] at hp'
    exact hbu b' hb'' hp'

/-- Any pair belonging to a function `f : A → B` has coordinates in `A` and `B`. -/
@[constructive_zf]
theorem pair_mem_of_isFunc {A B f a b : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (hab : ZFSet.pair a b ∈ f) : a ∈ A ∧ b ∈ B :=
  pair_mem_prod_iff.mp (hf.1 hab)

/-- Every element of the domain of `f : A → B` has an image in `B`. -/
@[constructive_zf]
theorem exists_of_isFunc {A B f a : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (ha : a ∈ A) : ∃ b ∈ B, ZFSet.pair a b ∈ f := by
  rcases hf.2 a ha with ⟨b, hab, _⟩
  exact ⟨b, (pair_mem_of_isFunc hf hab).2, hab⟩

/-- Functionality (single-valuedness) of a `ZFSet.IsFunc`. -/
@[constructive_zf]
theorem eq_of_pair_mem_isFunc {A B f a b₁ b₂ : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (h₁ : ZFSet.pair a b₁ ∈ f) (h₂ : ZFSet.pair a b₂ ∈ f) :
    b₁ = b₂ := by
  have ha : a ∈ A := (pair_mem_of_isFunc hf h₁).1
  rcases hf.2 a ha with ⟨b, _, huniq⟩
  exact (huniq b₁ h₁).trans (huniq b₂ h₂).symm

/-- Predicate expressing that `f` is an injective ZF function `A → B`. -/
def IsInjFunc (A B f : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc A B f ∧
    ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ y, ZFSet.pair x₁ y ∈ f → ZFSet.pair x₂ y ∈ f → x₁ = x₂

/-- Unfolding lemma for `IsInjFunc`. -/
@[constructive_zf]
theorem isInjFunc_def {A B f : ZFSet.{u}} :
    IsInjFunc A B f ↔
      ZFSet.IsFunc A B f ∧
        ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ y, ZFSet.pair x₁ y ∈ f → ZFSet.pair x₂ y ∈ f → x₁ = x₂ :=
  Iff.rfl

/-- Extract `ZFSet.IsFunc` from `IsInjFunc`. -/
@[constructive_zf]
theorem IsInjFunc.isFunc {A B f : ZFSet.{u}} (hf : IsInjFunc A B f) : ZFSet.IsFunc A B f :=
  hf.1

/-- Injectivity elimination for `IsInjFunc` without needing explicit domain proofs. -/
@[constructive_zf]
theorem IsInjFunc.inj {A B f x₁ x₂ y : ZFSet.{u}} (hf : IsInjFunc A B f)
    (h₁ : ZFSet.pair x₁ y ∈ f) (h₂ : ZFSet.pair x₂ y ∈ f) : x₁ = x₂ :=
  hf.2 x₁ (pair_mem_of_isFunc hf.1 h₁).1 x₂ (pair_mem_of_isFunc hf.1 h₂).1 y h₁ h₂

/-- Predicate expressing that `f` is a surjective ZF function `A → B`. -/
def IsSurjFunc (A B f : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc A B f ∧ ∀ y ∈ B, ∃ x ∈ A, ZFSet.pair x y ∈ f

/-- Unfolding lemma for `IsSurjFunc`. -/
@[constructive_zf]
theorem isSurjFunc_def {A B f : ZFSet.{u}} :
    IsSurjFunc A B f ↔ ZFSet.IsFunc A B f ∧ ∀ y ∈ B, ∃ x ∈ A, ZFSet.pair x y ∈ f :=
  Iff.rfl

/-- Extract `ZFSet.IsFunc` from `IsSurjFunc`. -/
@[constructive_zf]
theorem IsSurjFunc.isFunc {A B f : ZFSet.{u}} (hf : IsSurjFunc A B f) : ZFSet.IsFunc A B f :=
  hf.1

/-- Surjectivity elimination for `IsSurjFunc`. -/
@[constructive_zf]
theorem IsSurjFunc.surj {A B f y : ZFSet.{u}} (hf : IsSurjFunc A B f) (hy : y ∈ B) :
    ∃ x ∈ A, ZFSet.pair x y ∈ f :=
  hf.2 y hy

/-- Predicate expressing that `f` is a bijective ZF function `A → B`. -/
def IsBijFunc (A B f : ZFSet.{u}) : Prop :=
  IsInjFunc A B f ∧ IsSurjFunc A B f

/-- Unfolding lemma for `IsBijFunc`. -/
@[constructive_zf]
theorem isBijFunc_def {A B f : ZFSet.{u}} :
    IsBijFunc A B f ↔ IsInjFunc A B f ∧ IsSurjFunc A B f :=
  Iff.rfl

/-- Extract `IsInjFunc` from `IsBijFunc`. -/
@[constructive_zf]
theorem IsBijFunc.isInjFunc {A B f : ZFSet.{u}} (hf : IsBijFunc A B f) : IsInjFunc A B f :=
  hf.1

/-- Extract `IsSurjFunc` from `IsBijFunc`. -/
@[constructive_zf]
theorem IsBijFunc.isSurjFunc {A B f : ZFSet.{u}} (hf : IsBijFunc A B f) :
    IsSurjFunc A B f :=
  hf.2

/-- Extract `ZFSet.IsFunc` from `IsBijFunc`. -/
@[constructive_zf]
theorem IsBijFunc.isFunc {A B f : ZFSet.{u}} (hf : IsBijFunc A B f) : ZFSet.IsFunc A B f :=
  hf.1.1

/-- Membership in `ZFSet.funs` from `IsBijFunc`. -/
@[constructive_zf]
theorem IsBijFunc.mem_funs {A B f : ZFSet.{u}} (hf : IsBijFunc A B f) :
    f ∈ ZFSet.funs A B :=
  ZFSet.mem_funs.mpr hf.isFunc

/-- Equivalence between `excludedMiddleZF` and the existence of a ZF bijection `Ω ≅ 2`. -/
@[constructive_zf]
theorem excludedMiddleZF_iff_omegaProp_bij_twoSet :
    excludedMiddleZF.{u} ↔ ∃ h, IsBijFunc omegaProp.{u} twoSet.{u} h := by
  constructor
  · intro hem
    let rel : ZFSet.{u} → ZFSet.{u} → Prop :=
      fun p y => (p = oneSet.{u} ∧ y = oneSet.{u}) ∨ (p ≠ oneSet.{u} ∧ y = zeroSet.{u})
    let h : ZFSet.{u} := ZFSet.pairSep rel omegaProp.{u} twoSet.{u}
    have hfunc : ZFSet.IsFunc omegaProp.{u} twoSet.{u} h := by
      refine isFunc_of_pairSep fun p hp => ?_
      rcases hem p hp with rfl | hpne
      · refine ⟨oneSet.{u}, oneSet_mem_twoSet, Or.inl ⟨rfl, rfl⟩, ?_⟩
        rintro y _ (⟨_, rfl⟩ | ⟨hne, _⟩)
        · rfl
        · exact False.elim (hne rfl)
      · refine ⟨zeroSet.{u}, zeroSet_mem_twoSet, Or.inr ⟨hpne, rfl⟩, ?_⟩
        rintro y _ (⟨heq, _⟩ | ⟨_, rfl⟩)
        · exact False.elim (hpne heq)
        · rfl
    have hinj : IsInjFunc omegaProp.{u} twoSet.{u} h := by
      refine ⟨hfunc, fun p₁ hp₁ p₂ hp₂ y h₁ h₂ => ?_⟩
      rcases mem_pairSep_iff.mp h₁ with ⟨_, _, _, _, heq₁, hrel₁⟩
      rcases ZFSet.pair_inj.mp heq₁ with ⟨rfl, rfl⟩
      rcases mem_pairSep_iff.mp h₂ with ⟨_, _, _, _, heq₂, hrel₂⟩
      rcases ZFSet.pair_inj.mp heq₂ with ⟨rfl, hy⟩
      rcases hrel₁ with ⟨rfl, rfl⟩ | ⟨hp₁ne, rfl⟩
      · rcases hrel₂ with ⟨rfl, _⟩ | ⟨_, hyz⟩
        · rfl
        · exact False.elim (zeroSet_ne_oneSet (hy.trans hyz).symm)
      · rcases hrel₂ with ⟨_, hyo⟩ | ⟨hp₂ne, _⟩
        · exact False.elim (zeroSet_ne_oneSet (hy.trans hyo))
        · exact (eq_zeroSet_of_mem_omegaProp_of_ne_oneSet hp₁ hp₁ne).trans
            (eq_zeroSet_of_mem_omegaProp_of_ne_oneSet hp₂ hp₂ne).symm
    have hsurj : IsSurjFunc omegaProp.{u} twoSet.{u} h := by
      refine ⟨hfunc, fun y hy => ?_⟩
      rcases mem_twoSet_iff.mp hy with rfl | rfl
      · have hz0 : zeroSet.{u} ∈ omegaProp.{u} :=
          mem_omegaProp_iff.mpr fun z hz => False.elim (ZFSet.notMem_empty z hz)
        refine ⟨zeroSet.{u}, hz0, mem_pairSep_iff.mpr ?_⟩
        exact ⟨zeroSet.{u}, hz0, zeroSet.{u}, zeroSet_mem_twoSet, rfl,
          Or.inr ⟨zeroSet_ne_oneSet, rfl⟩⟩
      · refine ⟨oneSet.{u}, mem_omegaProp_iff.mpr (fun _ hz => hz), ?_⟩
        refine mem_pairSep_iff.mpr ⟨oneSet.{u}, mem_omegaProp_iff.mpr (fun _ hz => hz),
          oneSet.{u}, oneSet_mem_twoSet, rfl, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨h, hinj, hsurj⟩
  · rintro ⟨h, hbij⟩ p hp
    have h1 : oneSet.{u} ∈ omegaProp.{u} := mem_omegaProp_iff.mpr fun _ hz => hz
    rcases exists_of_isFunc hbij.isFunc h1 with ⟨y₁, hy₁, hpair₁⟩
    rcases exists_of_isFunc hbij.isFunc hp with ⟨y₂, hy₂, hpair₂⟩
    rcases mem_twoSet_iff.mp hy₁ with rfl | rfl <;>
      rcases mem_twoSet_iff.mp hy₂ with rfl | rfl
    · exact Or.inl (hbij.isInjFunc.inj hpair₂ hpair₁)
    · refine Or.inr fun hpeq => ?_
      rw [hpeq] at hpair₂
      exact zeroSet_ne_oneSet (eq_of_pair_mem_isFunc hbij.isFunc hpair₁ hpair₂)
    · refine Or.inr fun hpeq => ?_
      rw [hpeq] at hpair₂
      exact zeroSet_ne_oneSet (eq_of_pair_mem_isFunc hbij.isFunc hpair₂ hpair₁)
    · exact Or.inl (hbij.isInjFunc.inj hpair₂ hpair₁)

/-- Companion equivalence using `ZFSet.funs` membership explicitly. -/
@[constructive_zf]
theorem excludedMiddleZF_iff_exists_mem_funs_bij :
    excludedMiddleZF.{u} ↔
      ∃ h ∈ ZFSet.funs omegaProp.{u} twoSet.{u}, IsBijFunc omegaProp.{u} twoSet.{u} h := by
  refine excludedMiddleZF_iff_omegaProp_bij_twoSet.trans ?_
  exact ⟨fun ⟨h, hh⟩ => ⟨h, hh.mem_funs, hh⟩, fun ⟨h, _, hh⟩ => ⟨h, hh⟩⟩

/-- Identity ZF function on a set `A`. -/
def idFunc (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun x y => x = y) A A

/-- Unfolding lemma for `idFunc`. -/
@[constructive_zf]
theorem idFunc_def (A : ZFSet.{u}) :
    idFunc A = ZFSet.pairSep (fun x y => x = y) A A := rfl

/-- Pair membership characterization for `idFunc A`. -/
@[constructive_zf]
theorem pair_mem_idFunc_iff {A x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ idFunc A ↔ x ∈ A ∧ x = y := by
  change ZFSet.pair x y ∈ ZFSet.pairSep (fun a b => a = b) A A ↔ _
  rw [mem_pairSep_iff]
  constructor
  · rintro ⟨a, ha, b, _, heq, rfl⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, x, hx, rfl, rfl⟩

/-- `idFunc A` is a ZF bijection `A → A`. -/
@[constructive_zf]
theorem isBijFunc_idFunc (A : ZFSet.{u}) : IsBijFunc A A (idFunc A) := by
  have hfunc : ZFSet.IsFunc A A (idFunc A) :=
    isFunc_of_pairSep fun a ha => ⟨a, ha, rfl, fun _ _ hb => hb.symm⟩
  refine ⟨⟨hfunc, fun x₁ _ x₂ _ y h₁ h₂ => ?_⟩, ⟨hfunc, fun y hy => ?_⟩⟩
  · rcases pair_mem_idFunc_iff.mp h₁ with ⟨_, rfl⟩
    rcases pair_mem_idFunc_iff.mp h₂ with ⟨_, hxy⟩
    exact hxy.symm
  · exact ⟨y, hy, pair_mem_idFunc_iff.mpr ⟨hy, rfl⟩⟩

/-- Inverse relation / function `invFunc A B f : B → A` of a relation `f ⊆ A × B`. -/
def invFunc (A B f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun y x => ZFSet.pair x y ∈ f) B A

/-- Unfolding lemma for `invFunc`. -/
@[constructive_zf]
theorem invFunc_def (A B f : ZFSet.{u}) :
    invFunc A B f = ZFSet.pairSep (fun y x => ZFSet.pair x y ∈ f) B A := rfl

/-- Pair membership characterization for `invFunc A B f`. -/
@[constructive_zf]
theorem pair_mem_invFunc_iff {A B f y x : ZFSet.{u}} :
    ZFSet.pair y x ∈ invFunc A B f ↔ y ∈ B ∧ x ∈ A ∧ ZFSet.pair x y ∈ f := by
  change ZFSet.pair y x ∈ ZFSet.pairSep (fun b a => ZFSet.pair a b ∈ f) B A ↔ _
  rw [mem_pairSep_iff]
  constructor
  · rintro ⟨b, hb, a, ha, heq, hfab⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨hb, ha, hfab⟩
  · rintro ⟨hy, hx, hxy⟩
    exact ⟨y, hy, x, hx, rfl, hxy⟩

/-- The inverse of a ZF bijection `f : A → B` is a ZF bijection `B → A`. -/
@[constructive_zf]
theorem isBijFunc_invFunc {A B f : ZFSet.{u}} (hf : IsBijFunc A B f) :
    IsBijFunc B A (invFunc A B f) := by
  have hfunc : ZFSet.IsFunc B A (invFunc A B f) := by
    refine isFunc_of_pairSep fun y hy => ?_
    rcases hf.isSurjFunc.surj hy with ⟨x, hx, hxy⟩
    exact ⟨x, hx, hxy, fun x' _ hx' => hf.isInjFunc.inj hx' hxy⟩
  refine ⟨⟨hfunc, fun y₁ _ y₂ _ x h₁ h₂ => ?_⟩, ⟨hfunc, fun x hx => ?_⟩⟩
  · have h₁' := (pair_mem_invFunc_iff.mp h₁).2.2
    have h₂' := (pair_mem_invFunc_iff.mp h₂).2.2
    exact eq_of_pair_mem_isFunc hf.isFunc h₁' h₂'
  · rcases exists_of_isFunc hf.isFunc hx with ⟨y, hy, hxy⟩
    exact ⟨y, hy, pair_mem_invFunc_iff.mpr ⟨hy, hx, hxy⟩⟩

/-- Composition `compFunc A B C f g : A → C` of `f : A → B` followed by `g : B → C`. -/
def compFunc (A B C f g : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun a c => ∃ b ∈ B, ZFSet.pair a b ∈ f ∧ ZFSet.pair b c ∈ g) A C

/-- Unfolding lemma for `compFunc`. -/
@[constructive_zf]
theorem compFunc_def (A B C f g : ZFSet.{u}) :
    compFunc A B C f g =
      ZFSet.pairSep (fun a c => ∃ b ∈ B, ZFSet.pair a b ∈ f ∧ ZFSet.pair b c ∈ g) A C :=
  rfl

/-- Pair membership characterization for `compFunc A B C f g`. -/
@[constructive_zf]
theorem pair_mem_compFunc_iff {A B C f g a c : ZFSet.{u}} :
    ZFSet.pair a c ∈ compFunc A B C f g ↔
      a ∈ A ∧ c ∈ C ∧ ∃ b ∈ B, ZFSet.pair a b ∈ f ∧ ZFSet.pair b c ∈ g := by
  change ZFSet.pair a c ∈ ZFSet.pairSep _ A C ↔ _
  rw [mem_pairSep_iff]
  constructor
  · rintro ⟨a', ha', c', hc', heq, hcomp⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨ha', hc', hcomp⟩
  · rintro ⟨ha, hc, hcomp⟩
    exact ⟨a, ha, c, hc, rfl, hcomp⟩

/-- Composition of ZF functions is a ZF function. -/
@[constructive_zf]
theorem isFunc_compFunc {A B C f g : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (hg : ZFSet.IsFunc B C g) :
    ZFSet.IsFunc A C (compFunc A B C f g) := by
  refine isFunc_of_pairSep fun a ha => ?_
  rcases exists_of_isFunc hf ha with ⟨b, hb, hab⟩
  rcases exists_of_isFunc hg hb with ⟨c, hc, hbc⟩
  refine ⟨c, hc, ⟨b, hb, hab, hbc⟩, ?_⟩
  rintro c' _ ⟨b', _, hab', hb'c'⟩
  have hbb : b' = b := eq_of_pair_mem_isFunc hf hab' hab
  rw [hbb] at hb'c'
  exact eq_of_pair_mem_isFunc hg hb'c' hbc

/-- Composition of injective ZF functions is injective. -/
@[constructive_zf]
theorem isInjFunc_compFunc {A B C f g : ZFSet.{u}}
    (hf : IsInjFunc A B f) (hg : IsInjFunc B C g) :
    IsInjFunc A C (compFunc A B C f g) := by
  refine ⟨isFunc_compFunc hf.isFunc hg.isFunc, fun a₁ _ a₂ _ c h₁ h₂ => ?_⟩
  rcases (pair_mem_compFunc_iff.mp h₁).2.2 with ⟨b₁, _, ha₁b₁, hb₁c⟩
  rcases (pair_mem_compFunc_iff.mp h₂).2.2 with ⟨b₂, _, ha₂b₂, hb₂c⟩
  have hbb : b₁ = b₂ := hg.inj hb₁c hb₂c
  rw [hbb] at ha₁b₁
  exact hf.inj ha₁b₁ ha₂b₂

/-- Composition of surjective ZF functions is surjective. -/
@[constructive_zf]
theorem isSurjFunc_compFunc {A B C f g : ZFSet.{u}}
    (hf : IsSurjFunc A B f) (hg : IsSurjFunc B C g) :
    IsSurjFunc A C (compFunc A B C f g) := by
  refine ⟨isFunc_compFunc hf.isFunc hg.isFunc, fun c hc => ?_⟩
  rcases hg.surj hc with ⟨b, hb, hbc⟩
  rcases hf.surj hb with ⟨a, ha, hab⟩
  exact ⟨a, ha, pair_mem_compFunc_iff.mpr ⟨ha, hc, b, hb, hab, hbc⟩⟩

/-- Composition of bijective ZF functions is bijective. -/
@[constructive_zf]
theorem isBijFunc_compFunc {A B C f g : ZFSet.{u}}
    (hf : IsBijFunc A B f) (hg : IsBijFunc B C g) :
    IsBijFunc A C (compFunc A B C f g) :=
  ⟨isInjFunc_compFunc hf.isInjFunc hg.isInjFunc,
   isSurjFunc_compFunc hf.isSurjFunc hg.isSurjFunc⟩

/-- Injection-to-surjection principle on `ZFSet`: every injection from a nonempty `A` into
`B` gives rise to a surjection `B → A`. -/
def InjSurjPrinciple : Prop :=
  ∀ A B : ZFSet.{u}, A.Nonempty → (∃ f, IsInjFunc A B f) → ∃ g, IsSurjFunc B A g

/-- Unfolding lemma for `InjSurjPrinciple`. -/
@[constructive_zf]
theorem injSurjPrinciple_def :
    InjSurjPrinciple.{u} ↔
      ∀ A B : ZFSet.{u}, A.Nonempty → (∃ f, IsInjFunc A B f) → ∃ g, IsSurjFunc B A g :=
  Iff.rfl

/-- Banaschewski–Brümmer strengthened Cantor–Bernstein principle on `ZFSet`, retaining the
graph inclusion `h ⊆ f ∪ g⁻¹`. -/
def CantorBernsteinBB : Prop :=
  ∀ A B f g : ZFSet.{u}, IsInjFunc A B f → IsInjFunc B A g →
    ∃ h, IsBijFunc A B h ∧
      ∀ x ∈ A, ∀ y ∈ B, ZFSet.pair x y ∈ h → ZFSet.pair x y ∈ f ∨ ZFSet.pair y x ∈ g

/-- Unfolding lemma for `CantorBernsteinBB`. -/
@[constructive_zf]
theorem cantorBernsteinBB_def :
    CantorBernsteinBB.{u} ↔
      ∀ A B f g : ZFSet.{u}, IsInjFunc A B f → IsInjFunc B A g →
        ∃ h, IsBijFunc A B h ∧
          ∀ x ∈ A, ∀ y ∈ B, ZFSet.pair x y ∈ h → ZFSet.pair x y ∈ f ∨ ZFSet.pair y x ∈ g :=
  Iff.rfl

/-- Standard Cantor–Bernstein statement on `ZFSet`. -/
def CantorBernstein : Prop :=
  ∀ A B f g : ZFSet.{u}, IsInjFunc A B f → IsInjFunc B A g → ∃ h, IsBijFunc A B h

/-- Unfolding lemma for `CantorBernstein`. -/
@[constructive_zf]
theorem cantorBernstein_def :
    CantorBernstein.{u} ↔
      ∀ A B f g : ZFSet.{u}, IsInjFunc A B f → IsInjFunc B A g → ∃ h, IsBijFunc A B h :=
  Iff.rfl

/-- Strengthened Cantor–Bernstein implies standard Cantor–Bernstein. -/
@[constructive_zf]
theorem cantorBernstein_of_cbbb : CantorBernsteinBB.{u} → CantorBernstein.{u} :=
  fun hcbbb A B f g hf hg =>
    let ⟨h, hbij, _⟩ := hcbbb A B f g hf hg
    ⟨h, hbij⟩

/-! ### Finite von Neumann ordinals in `ZFSet.omega` -/

/-- Embedding of `ℕ` into `ZFSet` as finite von Neumann ordinals. -/
def natToZF : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (natToZF n) (natToZF n)

/-- `natToZF 0` is the empty set. -/
@[simp, constructive_zf]
theorem natToZF_zero : natToZF.{u} 0 = ∅ := rfl

/-- `natToZF (n + 1)` is the von Neumann successor `insert (natToZF n) (natToZF n)`. -/
@[simp, constructive_zf]
theorem natToZF_succ (n : ℕ) :
    natToZF.{u} (n + 1) = insert (natToZF.{u} n) (natToZF.{u} n) := rfl

/-- `natToZF n` agrees with `ZFSet.mk (PSet.ofNat n)`. -/
@[constructive_zf]
theorem natToZF_eq_mk_ofNat (n : ℕ) : natToZF.{u} n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natToZF_succ, ih]
    rfl

/-- Every finite von Neumann ordinal belongs to `ZFSet.omega`. -/
@[constructive_zf]
theorem natToZF_mem_omega (n : ℕ) : natToZF.{u} n ∈ ZFSet.omega.{u} := by
  induction n with
  | zero => exact ZFSet.omega_zero
  | succ n ih => exact ZFSet.omega_succ ih

/-- Elements of `ZFSet.omega` are precisely the finite von Neumann ordinals `natToZF n`. -/
@[constructive_zf]
theorem mem_omega_iff {x : ZFSet.{u}} :
    x ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, x = natToZF.{u} n := by
  constructor
  · intro hx
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases hx with ⟨⟨n⟩, hn⟩
      refine ⟨n, ?_⟩
      exact (ZFSet.sound hn).trans (natToZF_eq_mk_ofNat n).symm
  · rintro ⟨n, rfl⟩
    exact natToZF_mem_omega n

@[constructive_zf]
private theorem mem_natToZF_iff_exists {x : ZFSet.{u}} {n : ℕ} :
    x ∈ natToZF.{u} n ↔ ∃ m < n, x = natToZF.{u} m := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro hx
      exact False.elim (ZFSet.notMem_empty x hx)
    · rintro ⟨m, hm, _⟩
      exact False.elim (Nat.not_lt_zero m hm)
  | succ n ih =>
    rw [natToZF_succ, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨m, Nat.lt_succ_of_lt hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm' | rfl
      · exact Or.inr ⟨m, hm', rfl⟩
      · exact Or.inl rfl

/-- The embedding `natToZF` is injective. -/
@[constructive_zf]
theorem natToZF_injective : Function.Injective (natToZF.{u}) := by
  intro m n hmn
  rcases Nat.lt_trichotomy m n with h | rfl | h
  · have hmem : natToZF.{u} m ∈ natToZF.{u} n :=
      mem_natToZF_iff_exists.mpr ⟨m, h, rfl⟩
    rw [hmn] at hmem
    exact False.elim (ZFSet.mem_irrefl (natToZF.{u} n) hmem)
  · rfl
  · have hmem : natToZF.{u} n ∈ natToZF.{u} m :=
      mem_natToZF_iff_exists.mpr ⟨n, h, rfl⟩
    rw [← hmn] at hmem
    exact False.elim (ZFSet.mem_irrefl (natToZF.{u} m) hmem)

/-- Membership between finite von Neumann ordinals matches strict inequality on `ℕ`. -/
@[constructive_zf]
theorem mem_natToZF_iff {m n : ℕ} : natToZF.{u} m ∈ natToZF.{u} n ↔ m < n := by
  refine mem_natToZF_iff_exists.trans ?_
  constructor
  · rintro ⟨k, hk, heq⟩
    rw [natToZF_injective heq]
    exact hk
  · intro h
    exact ⟨m, h, rfl⟩

/-- Induction principle on `ZFSet.omega`. -/
@[constructive_zf]
theorem omega_induction {P : ZFSet.{u} → Prop}
    (h0 : P ∅)
    (hs : ∀ n ∈ ZFSet.omega.{u}, P n → P (insert n n)) :
    ∀ n ∈ ZFSet.omega.{u}, P n := by
  intro n hn
  rcases mem_omega_iff.mp hn with ⟨k, rfl⟩
  suffices h : ∀ m : ℕ, P (natToZF.{u} m) from h k
  intro m
  induction m with
  | zero => exact h0
  | succ m ih => exact hs (natToZF.{u} m) (natToZF_mem_omega m) ih

/-- Von Neumann successor `insert x x` is never empty. -/
@[constructive_zf]
theorem insert_self_ne_empty (x : ZFSet.{u}) : insert x x ≠ ∅ := by
  intro h
  have hx : x ∈ insert x x := ZFSet.mem_insert x x
  rw [h] at hx
  exact ZFSet.notMem_empty x hx

/-- Von Neumann successor `x ↦ insert x x` is injective on all `ZFSet`. -/
@[constructive_zf]
theorem insert_self_inj {x y : ZFSet.{u}} (h : insert x x = insert y y) : x = y := by
  have hx : x ∈ insert y y := by
    rw [← h]
    exact ZFSet.mem_insert x x
  have hy : y ∈ insert x x := by
    rw [h]
    exact ZFSet.mem_insert y y
  rcases ZFSet.mem_insert_iff.mp hx with rfl | hxy
  · rfl
  · rcases ZFSet.mem_insert_iff.mp hy with rfl | hyx
    · rfl
    · exact False.elim (ZFSet.mem_asymm hxy hyx)

/-- Case analysis on elements of `ZFSet.omega`. -/
@[constructive_zf]
theorem omega_cases {n : ZFSet.{u}} (hn : n ∈ ZFSet.omega.{u}) :
    n = ∅ ∨ ∃ m ∈ ZFSet.omega.{u}, n = insert m m := by
  rcases mem_omega_iff.mp hn with ⟨k, rfl⟩
  cases k with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr ⟨natToZF.{u} k, natToZF_mem_omega k, rfl⟩

end Papers.arxiv_1904_09193

end
