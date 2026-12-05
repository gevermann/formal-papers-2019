module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "k-stretchability of
   entanglement, and the duality of k-separability and k-producibility", Quantum 3, 204 (2019)
   (accepted 2019-11-05; DOI: https://doi.org/10.22331/q-2019-12-02-204; arXiv:1906.10798,
   https://arxiv.org/abs/1906.10798). Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.UpperLower.Closure

/-!
# Poset Coarsening, Down-Sets, Up-Sets, and Order Embeddings

This module formalizes Appendix A.1–A.3 of Szilárd Szalay, *"k-stretchability of entanglement,
and the duality of k-separability and k-producibility"* (*Quantum* 3, 204 (2019);
`arXiv:1906.10798`), together with
machine-checked counterexamples establishing the sharp density hypotheses for down-set and up-set
pushforwards and pullbacks:

1. **Coarsening a poset**: Given $(P, \le)$ and $f : P \to P'$, `coarsenRel f b' a'` holds when
   $\exists a \in f^{-1}(a'),\, \exists b \in f^{-1}(b'),\, b \le a$. Under surjectivity of $f$
   and `(DensD f ∧ Sol f) ∨ (DensU f ∧ Sol f)`, `coarsenPartialOrder` constructs a `PartialOrder P'`
   whose order is `coarsenRel f`, making $f$ monotone (`coarsen_monotone`). Counterexamples show
   that neither `DensD` nor `DensU` is necessary (`necessity_counterexample_threeElem`,
   `necessity_counterexample_fourElem`) and that coarsening a finite lattice satisfying
   `DensD f ∧ DensU f ∧ Sol f` need not yield a lattice (`lattice_nonpreservation_counterexample`).
2. **Nonempty down-sets and up-sets**: `NonemptyLowerSet P` and `NonemptyUpperSet P` model
   nonempty down-sets and nonempty up-sets ordered by inclusion ($\subseteq$), forming complete
   lattices under `[OrderBot P]` and `[OrderTop P]`. Under `DensD f`, `downSetPushforward` is
   surjective, identifies `coarsenRel` with inclusion (`coarsenRel_downSetPushforward_iff`), and
   inherits `DensD`, `DensU`, and `Sol`; dually, under `DensU f`, `upSetPushforward` enjoys the
   corresponding properties on `NonemptyUpperSet`.
3. **Order embeddings into down-set and up-set lattices**: For surjective monotone $f$,
   `downSetEmbed` maps $s' \in \mathrm{NonemptyLowerSet}\, P'$ to $\{a \in P \mid f(a) \in s'\}$,
   giving an order embedding `downSetOrderEmbedding : NonemptyLowerSet P' ↪o NonemptyLowerSet P`
   and principal-ideal identities under `DensD f` (`image_principalLower`) and `DensU f`
   (`downSetEmbed_principalLower`), together with the dual theory for `upSetEmbed`.
4. **Sharpness counterexamples**: Explicit 5-element bounded posets `ErratumPoset1` and
   `ErratumPoset2` with quotients onto `Fin 4` show that `DensU ∧ Sol` alone fails down-set image
   closure and principal down-set image preservation, while `DensD ∧ Sol` alone fails principal
   down-set pullback closure and up-set image closure.

## Main declarations

- `coarsenRel`, `DensD`, `DensU`, `Sol`, `coarsenPartialOrderOfDensD`,
  `coarsenPartialOrderOfDensU`, `coarsenPartialOrder`, `coarsen_monotone`,
  `sol_of_coarsen_antisymm`, `necessity_counterexample_threeElem`,
  `necessity_counterexample_threeElem_dual`, `necessity_counterexample_fourElem`,
  `LatticeCounterexamplePoset`, `latticeQuotMap`, `lattice_nonpreservation_counterexample`
- `NonemptyLowerSet`, `NonemptyUpperSet`, `principalLower`, `lowerClosureSet`, `principalUpper`,
  `upperClosureSet`, `nonemptyUpperSetOrderIsoLowerSetDual`, `image_biUnion_preimage`,
  `lowerPreimage`, `biUnion_preimage_mem_lower`, `upperPreimage`, `biUnion_preimage_mem_upper`,
  `downSetPushforward`, `range_downSetPushforward`, `downSetPushforward_surjective`,
  `coarsenRel_downSetPushforward_iff`, `downSetPushforward_densD`, `downSetPushforward_densU`,
  `downSetPushforward_sol`, `upSetPushforward`, `range_upSetPushforward`,
  `upSetPushforward_surjective`, `coarsenRel_upSetPushforward_iff`, `upSetPushforward_densD`,
  `upSetPushforward_densU`, `upSetPushforward_sol`
- `downSetEmbed`, `downSetEmbed_eq_sSup`, `mem_downSetEmbed_iff`,
  `downSetEmbed_eq_biUnion_preimage`, `image_downSetEmbed`, `downSetPushforward_downSetEmbed`,
  `downSetOrderEmbedding`, `downSetRangeOrderIso`, `image_principalLower`,
  `downSetPushforward_principalLower`, `downSetEmbed_principalLower`,
  `le_iff_downSetEmbed_principalLower`, `downSetEmbed_eq_iSup_principalback`, `upSetEmbed`,
  `upSetEmbed_eq_sSup`, `mem_upSetEmbed_iff`, `upSetEmbed_eq_biInter_or_biUnion`,
  `image_upSetEmbed`, `upSetPushforward_upSetEmbed`, `upSetOrderEmbedding`, `upSetRangeOrderIso`,
  `image_principalUpper`, `upSetPushforward_principalUpper`, `upSetEmbed_principalUpper`,
  `le_iff_upSetEmbed_principalUpper`, `upSetEmbed_eq_iSup`
- `ErratumPoset1`, `erratumMap1`, `erratum_densU_not_densD_comSet`,
  `erratum_densU_not_densD_principal`, `ErratumPoset2`, `erratumMap2`,
  `erratum_densD_not_densU_principalBack`, `erratum_densD_not_densU_downup`

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Appendix A.1: Eq. (62)–Eq. (64),
    Lemma 1, necessity and lattice non-preservation counterexamples.
  - Appendix A.2: Eq. (65a)–Eq. (68c),
    Lemma 2, Lemma 3, Lemma 4, Lemma 5,
    Lemma 6, Lemma 7.
  - Appendix A.3: Eq. (69)–Eq. (71),
    Lemma 8, Lemma 9, Lemma 10, Lemma 11,
    Lemma 12, Lemma 13, Lemma 14, Lemma 15.

## Formalization notes

- In `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`),
  Appendix A.2–A.3 states
  `(DensD f ∧ Sol f) ∨ (DensU f ∧ Sol f)` uniformly across down-set and up-set lemmas:
  1. Down-set image closure (Lemma 4) and principal down-set image preservation
     (Lemma 11) require `DensD f` and fail under `DensU f ∧ Sol f` alone
     (`erratum_densU_not_densD_comSet`, `erratum_densU_not_densD_principal`).
  2. Principal down-set pullback closure (Lemma 12) and up-set image closure
     (Lemma 7) require `DensU f` and fail under `DensD f ∧ Sol f` alone
     (`erratum_densD_not_densU_principalBack`, `erratum_densD_not_densU_downup`).
  3. On the 3-element poset $\{a_1, a_2, b\}$ with $b \prec a_1$ and $f(a_1) = f(a_2) \neq f(b)$,
     `DensD f` fails while `DensU f` holds; simultaneous failure `¬ DensD f ∧ ¬ DensU f` occurs
     on a 4-element poset (`necessity_counterexample_fourElem`).
-/

@[expose] public section

namespace Papers.arxiv_1906_10798

/-! ### Appendix A.1: Coarsening a poset -/

section Coarsening

/-- The coarsened relation induced on $P'$ by a map $f : P \to P'$ from an ordered set $(P, \le)$:
$b' \le' a'$ iff there exist $a \in f^{-1}(a')$ and $b \in f^{-1}(b')$ with $b \le a$. -/
def coarsenRel {P P' : Type*} [LE P] (f : P → P') (b' a' : P') : Prop :=
  ∃ a, f a = a' ∧ ∃ b, f b = b' ∧ b ≤ a

@[simp, grind =]
theorem coarsenRel_iff {P P' : Type*} [LE P] (f : P → P') (b' a' : P') :
    coarsenRel f b' a' ↔ ∃ a, f a = a' ∧ ∃ b, f b = b' ∧ b ≤ a :=
  Iff.rfl

/-- Downward fiber-density condition on $f : P \to P'$: whenever $b' \le' a'$ in `coarsenRel f`,
every $a \in f^{-1}(a')$ lies above some $b \in f^{-1}(b')$. -/
def DensD {P P' : Type*} [LE P] (f : P → P') : Prop :=
  ∀ a' b', coarsenRel f b' a' → ∀ a, f a = a' → ∃ b, f b = b' ∧ b ≤ a

@[simp, grind =]
theorem densD_iff {P P' : Type*} [LE P] (f : P → P') :
    DensD f ↔ ∀ a' b', coarsenRel f b' a' → ∀ a, f a = a' → ∃ b, f b = b' ∧ b ≤ a :=
  Iff.rfl

/-- Upward fiber-density condition on $f : P \to P'$: whenever $b' \le' a'$ in `coarsenRel f`,
every $b \in f^{-1}(b')$ lies below some $a \in f^{-1}(a')$. -/
def DensU {P P' : Type*} [LE P] (f : P → P') : Prop :=
  ∀ a' b', coarsenRel f b' a' → ∀ b, f b = b' → ∃ a, f a = a' ∧ b ≤ a

@[simp, grind =]
theorem densU_iff {P P' : Type*} [LE P] (f : P → P') :
    DensU f ↔ ∀ a' b', coarsenRel f b' a' → ∀ b, f b = b' → ∃ a, f a = a' ∧ b ≤ a :=
  Iff.rfl

/-- Convexity (solidity) of fibers of $f : P \to P'$: if $c \le b \le a$ and $f(c) = f(a)$,
then $f(b) = f(a)$. -/
def Sol {P P' : Type*} [LE P] (f : P → P') : Prop :=
  ∀ a b c : P, c ≤ b → b ≤ a → f c = f a → f b = f a

@[simp, grind =]
theorem sol_iff {P P' : Type*} [LE P] (f : P → P') :
    Sol f ↔ ∀ a b c : P, c ≤ b → b ≤ a → f c = f a → f b = f a :=
  Iff.rfl

instance instDecidableCoarsenRel {P P' : Type*} [LE P] [Fintype P]
    [DecidableRel (· ≤ · : P → P → Prop)] [DecidableEq P'] (f : P → P') :
    DecidableRel (coarsenRel f) :=
  fun b' a' => decidable_of_iff (∃ a : P, f a = a' ∧ ∃ b : P, f b = b' ∧ b ≤ a) Iff.rfl

instance instDecidableDensD {P P' : Type*} [LE P] [Fintype P] [Fintype P']
    [DecidableRel (· ≤ · : P → P → Prop)] [DecidableEq P'] (f : P → P') :
    Decidable (DensD f) :=
  decidable_of_iff
    (∀ a' b' : P', coarsenRel f b' a' → ∀ a : P, f a = a' → ∃ b : P, f b = b' ∧ b ≤ a) Iff.rfl

instance instDecidableDensU {P P' : Type*} [LE P] [Fintype P] [Fintype P']
    [DecidableRel (· ≤ · : P → P → Prop)] [DecidableEq P'] (f : P → P') :
    Decidable (DensU f) :=
  decidable_of_iff
    (∀ a' b' : P', coarsenRel f b' a' → ∀ b : P, f b = b' → ∃ a : P, f a = a' ∧ b ≤ a) Iff.rfl

instance instDecidableSol {P P' : Type*} [LE P] [Fintype P]
    [DecidableRel (· ≤ · : P → P → Prop)] [DecidableEq P'] (f : P → P') :
    Decidable (Sol f) :=
  decidable_of_iff (∀ a b c : P, c ≤ b → b ≤ a → f c = f a → f b = f a) Iff.rfl

/-- Any map $f : P \to P'$ is monotone into `coarsenRel f`. -/
theorem coarsen_monotone {P P' : Type*} [LE P] (f : P → P') {a b : P} (hba : b ≤ a) :
    coarsenRel f (f b) (f a) :=
  ⟨a, rfl, b, rfl, hba⟩

/-- Monotonicity of $f : P \to P'$ into any preorder whose order agrees with `coarsenRel f`. -/
theorem coarsen_monotone_of_iff {P P' : Type*} [Preorder P] [Preorder P'] (f : P → P')
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') : Monotone f :=
  fun _ _ hba => (hcoars _ _).mpr (coarsen_monotone f hba)

/-- Construct a `PartialOrder` on $P'$ with order relation `coarsenRel f` from surjectivity of $f$,
`DensD f`, and `Sol f`. -/
@[instance_reducible]
def coarsenPartialOrderOfDensD {P P' : Type*} [PartialOrder P] (f : P → P')
    (hsurj : Function.Surjective f) (hd : DensD f) (hs : Sol f) : PartialOrder P' where
  le := coarsenRel f
  lt a' b' := coarsenRel f a' b' ∧ ¬ coarsenRel f b' a'
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a' := by obtain ⟨a, rfl⟩ := hsurj a'; exact ⟨a, rfl, a, rfl, le_rfl⟩
  le_trans c' b' a' hcb hba := by
    obtain ⟨a, rfl, b, rfl, hba'⟩ := hba
    obtain ⟨c, rfc, hcb'⟩ := hd (f b) c' hcb b rfl
    exact ⟨a, rfl, c, rfc, hcb'.trans hba'⟩
  le_antisymm a' b' hab hba := by
    obtain ⟨a, rfl, b, rfl, hba'⟩ := hba
    obtain ⟨c, hfc, hcb'⟩ := hd (f b) (f a) hab b rfl
    exact (hs a b c hcb' hba' hfc).symm

/-- Construct a `PartialOrder` on $P'$ with order relation `coarsenRel f` from surjectivity of $f$,
`DensU f`, and `Sol f`. -/
@[instance_reducible]
def coarsenPartialOrderOfDensU {P P' : Type*} [PartialOrder P] (f : P → P')
    (hsurj : Function.Surjective f) (hu : DensU f) (hs : Sol f) : PartialOrder P' where
  le := coarsenRel f
  lt a' b' := coarsenRel f a' b' ∧ ¬ coarsenRel f b' a'
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a' := by obtain ⟨a, rfl⟩ := hsurj a'; exact ⟨a, rfl, a, rfl, le_rfl⟩
  le_trans c' b' a' hcb hba := by
    obtain ⟨b, rfl, c, rfc, hcb'⟩ := hcb
    obtain ⟨a, hfa, hba'⟩ := hu a' (f b) hba b rfl
    exact ⟨a, hfa, c, rfc, hcb'.trans hba'⟩
  le_antisymm a' b' hab hba := by
    obtain ⟨b, rfl, a, rfl, hab'⟩ := hab
    obtain ⟨c, hfc, hbc'⟩ := hu (f a) (f b) hba b rfl
    exact ((hs c b a hab' hbc' hfc.symm).trans hfc).symm

/-- Construct a `PartialOrder` on $P'$ with order relation `coarsenRel f` when $f$ is surjective
and satisfies either `DensD f ∧ Sol f` or `DensU f ∧ Sol f`. -/
@[instance_reducible]
def coarsenPartialOrder {P P' : Type*} [PartialOrder P] (f : P → P')
    (hsurj : Function.Surjective f)
    (h : (DensD f ∧ Sol f) ∨ (DensU f ∧ Sol f)) : PartialOrder P' where
  le := coarsenRel f
  lt a' b' := coarsenRel f a' b' ∧ ¬ coarsenRel f b' a'
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a' := by obtain ⟨a, rfl⟩ := hsurj a'; exact ⟨a, rfl, a, rfl, le_rfl⟩
  le_trans c' b' a' hcb hba := by
    rcases h with ⟨hd, hs⟩ | ⟨hu, hs⟩
    · exact (coarsenPartialOrderOfDensD f hsurj hd hs).le_trans _ _ _ hcb hba
    · exact (coarsenPartialOrderOfDensU f hsurj hu hs).le_trans _ _ _ hcb hba
  le_antisymm a' b' hab hba := by
    rcases h with ⟨hd, hs⟩ | ⟨hu, hs⟩
    · exact (coarsenPartialOrderOfDensD f hsurj hd hs).le_antisymm _ _ hab hba
    · exact (coarsenPartialOrderOfDensU f hsurj hu hs).le_antisymm _ _ hab hba

/-- Whenever `coarsenRel f` is antisymmetric, the fiber-solidity condition `Sol f` holds. -/
theorem sol_of_coarsen_antisymm {P P' : Type*} [LE P] (f : P → P')
    (hanti : ∀ a' b' : P', coarsenRel f a' b' → coarsenRel f b' a' → a' = b') : Sol f :=
  fun _ b _ hcb hba hca =>
    hanti (f b) (f _) (coarsen_monotone f hba) (hca ▸ coarsen_monotone f hcb)

/-! #### Necessity and lattice non-preservation counterexamples -/

@[instance_reducible]
private def boolCoarsenOrder {P : Type*} [LE P] (f : P → Bool)
    (hrefl : ∀ a', coarsenRel f a' a')
    (htrans : ∀ a' b' c', coarsenRel f a' b' → coarsenRel f b' c' → coarsenRel f a' c')
    (hanti : ∀ a' b', coarsenRel f a' b' → coarsenRel f b' a' → a' = b') : PartialOrder Bool where
  le := coarsenRel f
  lt a' b' := coarsenRel f a' b' ∧ ¬ coarsenRel f b' a'
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl := hrefl
  le_trans := htrans
  le_antisymm := hanti

/-- Three-element poset on `Fin 3` with `0 < 2` and `1` incomparable to both `0` and `2`. -/
@[ext]
structure NecessityPoset3 where
  /-- Underlying `Fin 3` index. -/
  val : Fin 3
  deriving DecidableEq

instance : Fintype NecessityPoset3 :=
  Fintype.ofEquiv (Fin 3)
    { toFun := NecessityPoset3.mk, invFun := NecessityPoset3.val,
      left_inv := fun x => by cases x; rfl, right_inv := fun _ => rfl }

/-- Boolean decision procedure for `≤` on `NecessityPoset3`. -/
def necessityLe3 (x y : NecessityPoset3) : Bool :=
  x.val == y.val || (x.val == 0 && y.val == 2)

instance : PartialOrder NecessityPoset3 where
  le x y := necessityLe3 x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (· ≤ · : NecessityPoset3 → NecessityPoset3 → Prop) :=
  fun x y => inferInstanceAs (Decidable (necessityLe3 x y = true))

/-- Surjective map `NecessityPoset3 → Bool` sending `0 ↦ false` and `1, 2 ↦ true`. -/
def necessityMap3 (x : NecessityPoset3) : Bool := x.val != 0

/-- Dual surjective map `NecessityPoset3 → Bool` sending `0, 1 ↦ false` and `2 ↦ true`. -/
def necessityMap3Dual (x : NecessityPoset3) : Bool := x.val == 2

/-- On the 3-element poset (`0 < 2`, `1` incomparable) with `0 ↦ false` and `1, 2 ↦ true`,
`coarsenRel necessityMap3` is a `PartialOrder` on `Bool` and `Sol necessityMap3` holds, while
`DensD necessityMap3` fails. -/
theorem necessity_counterexample_threeElem :
    Function.Surjective necessityMap3 ∧
      (∃ po : PartialOrder Bool, ∀ x y : Bool, po.le x y ↔ coarsenRel necessityMap3 x y) ∧
        Sol necessityMap3 ∧ ¬ DensD necessityMap3 :=
  ⟨by decide, ⟨boolCoarsenOrder necessityMap3 (by decide) (by decide) (by decide),
    fun _ _ => Iff.rfl⟩, by decide, by decide⟩

/-- On the 3-element poset (`0 < 2`, `1` incomparable) with `0, 1 ↦ false` and `2 ↦ true`,
`coarsenRel necessityMap3Dual` is a `PartialOrder` on `Bool` and `Sol necessityMap3Dual` holds,
while `DensU necessityMap3Dual` fails. -/
theorem necessity_counterexample_threeElem_dual :
    Function.Surjective necessityMap3Dual ∧
      (∃ po : PartialOrder Bool,
        ∀ x y : Bool, po.le x y ↔ coarsenRel necessityMap3Dual x y) ∧
        Sol necessityMap3Dual ∧ ¬ DensU necessityMap3Dual :=
  ⟨by decide, ⟨boolCoarsenOrder necessityMap3Dual (by decide) (by decide) (by decide),
    fun _ _ => Iff.rfl⟩, by decide, by decide⟩

/-- Four-element poset on `Fin 4` with `0 < 2` and `1, 3` isolated. -/
@[ext]
structure NecessityPoset4 where
  /-- Underlying `Fin 4` index. -/
  val : Fin 4
  deriving DecidableEq

instance : Fintype NecessityPoset4 :=
  Fintype.ofEquiv (Fin 4)
    { toFun := NecessityPoset4.mk, invFun := NecessityPoset4.val,
      left_inv := fun x => by cases x; rfl, right_inv := fun _ => rfl }

/-- Boolean decision procedure for `≤` on `NecessityPoset4`. -/
def necessityLe4 (x y : NecessityPoset4) : Bool :=
  x.val == y.val || (x.val == 0 && y.val == 2)

instance : PartialOrder NecessityPoset4 where
  le x y := necessityLe4 x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (· ≤ · : NecessityPoset4 → NecessityPoset4 → Prop) :=
  fun x y => inferInstanceAs (Decidable (necessityLe4 x y = true))

/-- Surjective map `NecessityPoset4 → Bool` sending `0, 1 ↦ false` and `2, 3 ↦ true`. -/
def necessityMap4 (x : NecessityPoset4) : Bool := decide (x.val.1 ≥ 2)

/-- On the 4-element poset (`0 < 2`, `1, 3` isolated) with `0, 1 ↦ false` and `2, 3 ↦ true`,
`coarsenRel necessityMap4` is a `PartialOrder` on `Bool` and `Sol necessityMap4` holds, yet
both `¬ DensD necessityMap4` and `¬ DensU necessityMap4` hold simultaneously. -/
theorem necessity_counterexample_fourElem :
    Function.Surjective necessityMap4 ∧
      (∃ po : PartialOrder Bool, ∀ x y : Bool, po.le x y ↔ coarsenRel necessityMap4 x y) ∧
        Sol necessityMap4 ∧ ¬ DensD necessityMap4 ∧ ¬ DensU necessityMap4 :=
  ⟨by decide, ⟨boolCoarsenOrder necessityMap4 (by decide) (by decide) (by decide),
    fun _ _ => Iff.rfl⟩, by decide, by decide, by decide⟩

/-- Ten-element bounded lattice on `Fin 10` (face lattice of a square: bottom `0`, four atoms
`1, 2, 3, 4`, four coatoms `5 = 1 ⊔ 3`, `6 = 2 ⊔ 4`, `7 = 1 ⊔ 4`, `8 = 2 ⊔ 3`, top `9`). -/
@[ext]
structure LatticeCounterexamplePoset where
  /-- Underlying `Fin 10` index. -/
  val : Fin 10
  deriving DecidableEq

instance : Fintype LatticeCounterexamplePoset :=
  Fintype.ofEquiv (Fin 10)
    { toFun := LatticeCounterexamplePoset.mk, invFun := LatticeCounterexamplePoset.val,
      left_inv := fun x => by cases x; rfl, right_inv := fun _ => rfl }

/-- Boolean decision procedure for `≤` on `LatticeCounterexamplePoset`. -/
def latticeCounterexampleLe (x y : LatticeCounterexamplePoset) : Bool :=
  x.val == y.val || x.val == 0 || y.val == 9 ||
    ((x.val == 1 || x.val == 3) && y.val == 5) ||
    ((x.val == 2 || x.val == 4) && y.val == 6) ||
    ((x.val == 1 || x.val == 4) && y.val == 7) ||
    ((x.val == 2 || x.val == 3) && y.val == 8)

instance : PartialOrder LatticeCounterexamplePoset where
  le x y := latticeCounterexampleLe x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel
    (· ≤ · : LatticeCounterexamplePoset → LatticeCounterexamplePoset → Prop) :=
  fun x y => inferInstanceAs (Decidable (latticeCounterexampleLe x y = true))

/-- Join operation on `LatticeCounterexamplePoset`. -/
def latticeCounterexampleSup (x y : LatticeCounterexamplePoset) : LatticeCounterexamplePoset :=
  if latticeCounterexampleLe x y then y
  else if latticeCounterexampleLe y x then x
  else if (x.val == 1 && y.val == 3) || (x.val == 3 && y.val == 1) then ⟨5⟩
  else if (x.val == 2 && y.val == 4) || (x.val == 4 && y.val == 2) then ⟨6⟩
  else if (x.val == 1 && y.val == 4) || (x.val == 4 && y.val == 1) then ⟨7⟩
  else if (x.val == 2 && y.val == 3) || (x.val == 3 && y.val == 2) then ⟨8⟩
  else ⟨9⟩

/-- Meet operation on `LatticeCounterexamplePoset`. -/
def latticeCounterexampleInf (x y : LatticeCounterexamplePoset) : LatticeCounterexamplePoset :=
  if latticeCounterexampleLe x y then x
  else if latticeCounterexampleLe y x then y
  else if (x.val == 5 && y.val == 7) || (x.val == 7 && y.val == 5) then ⟨1⟩
  else if (x.val == 6 && y.val == 8) || (x.val == 8 && y.val == 6) then ⟨2⟩
  else if (x.val == 5 && y.val == 8) || (x.val == 8 && y.val == 5) then ⟨3⟩
  else if (x.val == 6 && y.val == 7) || (x.val == 7 && y.val == 6) then ⟨4⟩
  else ⟨0⟩

instance : Lattice LatticeCounterexamplePoset where
  sup := latticeCounterexampleSup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := latticeCounterexampleInf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- Surjective quotient map from the 10-element lattice `LatticeCounterexamplePoset` onto `Fin 6`
identifying antipodal pairs `{1, 2} ↦ 1`, `{3, 4} ↦ 2`, `{5, 6} ↦ 3`, `{7, 8} ↦ 4`. -/
def latticeQuotMap (x : LatticeCounterexamplePoset) : Fin 6 :=
  match x.val.1 with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2
  | 5 => 3 | 6 => 3 | 7 => 4 | 8 => 4 | _ => 5

/-- Quotient of the finite lattice `LatticeCounterexamplePoset` onto `Fin 6` satisfying
`DensD`, `DensU`, and `Sol`, whose induced partial order admits no least upper bound for
`{1, 2}` and hence carries no `Lattice` structure. -/
theorem lattice_nonpreservation_counterexample :
    Function.Surjective latticeQuotMap ∧
      DensD latticeQuotMap ∧ DensU latticeQuotMap ∧ Sol latticeQuotMap ∧
        (∀ u : Fin 6, ¬ @IsLUB (Fin 6)
          (coarsenPartialOrder latticeQuotMap (by decide) (Or.inl ⟨by decide, by decide⟩)).toLE
          {1, 2} u) ∧
        ¬ ∃ L : Lattice (Fin 6), ∀ x y : Fin 6, L.le x y ↔ coarsenRel latticeQuotMap x y := by
  have hnolub : ∀ u : Fin 6, ¬ ((coarsenRel latticeQuotMap 1 u ∧ coarsenRel latticeQuotMap 2 u) ∧
      ∀ v : Fin 6, (coarsenRel latticeQuotMap 1 v ∧ coarsenRel latticeQuotMap 2 v) →
        coarsenRel latticeQuotMap u v) := by decide
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro u hub
    apply hnolub u
    refine ⟨⟨hub.1 (by simp), hub.1 (by simp)⟩, fun v hv => hub.2 ?_⟩
    rintro x (rfl | rfl)
    · exact hv.1
    · exact hv.2
  · rintro ⟨L, hL⟩
    apply hnolub (@Max.max (Fin 6) L.toMax 1 2)
    refine ⟨⟨(hL _ _).mp (@L.le_sup_left 1 2), (hL _ _).mp (@L.le_sup_right 1 2)⟩,
      fun v hv => (hL _ _).mp (@L.sup_le 1 2 v ((hL 1 v).mpr hv.1) ((hL 2 v).mpr hv.2))⟩

end Coarsening

/-! ### Appendix A.2: Nonempty down-sets and up-sets -/

section DownUpSets

/-- A nonempty down-set (order ideal) in a preorder $P$. -/
@[ext]
structure NonemptyLowerSet (P : Type*) [Preorder P] where
  /-- Underlying `LowerSet P`. -/
  toLowerSet : LowerSet P
  /-- Proof that the underlying set is nonempty. -/
  nonempty' : (toLowerSet : Set P).Nonempty

/-- A nonempty up-set (order filter) in a preorder $P$. -/
@[ext]
structure NonemptyUpperSet (P : Type*) [Preorder P] where
  /-- Underlying `UpperSet P`. -/
  toUpperSet : UpperSet P
  /-- Proof that the underlying set is nonempty. -/
  nonempty' : (toUpperSet : Set P).Nonempty

namespace NonemptyLowerSet

section Preorder

variable {P : Type*} [Preorder P]

instance : SetLike (NonemptyLowerSet P) P where
  coe s := (s.toLowerSet : Set P)
  coe_injective s t h := by cases s; cases t; congr; exact SetLike.coe_injective h

/-- Extensionality via equality of underlying sets. -/
@[ext]
theorem ext_set {s t : NonemptyLowerSet P} (h : (s : Set P) = (t : Set P)) : s = t :=
  SetLike.coe_injective h

/-- Inclusion partial order on `NonemptyLowerSet P`. -/
instance instPartialOrder : PartialOrder (NonemptyLowerSet P) :=
  .ofSetLike (NonemptyLowerSet P)

theorem le_iff_subset {s t : NonemptyLowerSet P} : s ≤ t ↔ (s : Set P) ⊆ (t : Set P) :=
  Iff.rfl

/-- Downward closure property of a `NonemptyLowerSet P`. -/
theorem lower (s : NonemptyLowerSet P) : IsLowerSet (s : Set P) := s.toLowerSet.lower

/-- Nonemptiness of a `NonemptyLowerSet P`. -/
theorem nonempty (s : NonemptyLowerSet P) : (s : Set P).Nonempty := s.nonempty'

/-- Principal nonempty down-set $\downarrow\{a\}$ generated by $a \in P$. -/
def principalLower (a : P) : NonemptyLowerSet P where
  toLowerSet := LowerSet.Iic a
  nonempty' := ⟨a, le_rfl⟩

@[simp]
theorem coe_principalLower (a : P) : (principalLower a : Set P) = Set.Iic a := rfl

@[simp, grind =]
theorem mem_principalLower_iff {a b : P} : b ∈ principalLower a ↔ b ≤ a := Iff.rfl

/-- Nonempty down-set $\downarrow S$ generated by a nonempty subset $S \subseteq P$. -/
def lowerClosureSet (S : Set P) (hS : S.Nonempty) : NonemptyLowerSet P where
  toLowerSet := lowerClosure S
  nonempty' := hS.mono subset_lowerClosure

@[simp]
theorem coe_lowerClosureSet (S : Set P) (hS : S.Nonempty) :
    (lowerClosureSet S hS : Set P) = (lowerClosure S : Set P) := rfl

@[simp, grind =]
theorem mem_lowerClosureSet_iff (S : Set P) (hS : S.Nonempty) {b : P} :
    b ∈ lowerClosureSet S hS ↔ ∃ a ∈ S, b ≤ a := Iff.rfl

/-- Supremum of a nonempty family of nonempty down-sets in any preorder. -/
def supNonempty (S : Set (NonemptyLowerSet P)) (hS : S.Nonempty) : NonemptyLowerSet P where
  toLowerSet := ⟨⋃ s ∈ S, (s : Set P), isLowerSet_iUnion₂ fun s _ => s.lower⟩
  nonempty' := by
    obtain ⟨s, hs⟩ := hS
    obtain ⟨x, hx⟩ := s.nonempty
    exact ⟨x, Set.mem_biUnion hs hx⟩

@[simp]
theorem coe_supNonempty (S : Set (NonemptyLowerSet P)) (hS : S.Nonempty) :
    (supNonempty S hS : Set P) = ⋃ s ∈ S, (s : Set P) := rfl

end Preorder

/-- Every nonempty down-set contains `⊥`. -/
theorem bot_mem {P : Type*} [Preorder P] [OrderBot P] (s : NonemptyLowerSet P) : (⊥ : P) ∈ s :=
  s.lower bot_le s.nonempty.some_mem

instance instLattice {P : Type*} [Preorder P] [OrderBot P] : Lattice (NonemptyLowerSet P) :=
  { instPartialOrder with
    sup := fun s t => ⟨⟨(s : Set P) ∪ (t : Set P), s.lower.union t.lower⟩,
      s.nonempty.mono Set.subset_union_left⟩
    le_sup_left := fun _ _ => Set.subset_union_left
    le_sup_right := fun _ _ => Set.subset_union_right
    sup_le := fun _ _ _ h₁ h₂ => Set.union_subset h₁ h₂
    inf := fun s t => ⟨⟨(s : Set P) ∩ (t : Set P), s.lower.inter t.lower⟩,
      ⟨⊥, bot_mem s, bot_mem t⟩⟩
    inf_le_left := fun _ _ => Set.inter_subset_left
    inf_le_right := fun _ _ => Set.inter_subset_right
    le_inf := fun _ _ _ h₁ h₂ => Set.subset_inter h₁ h₂ }

instance instBoundedOrder {P : Type*} [Preorder P] [OrderBot P] :
    BoundedOrder (NonemptyLowerSet P) where
  top := ⟨⟨Set.univ, isLowerSet_univ⟩, ⟨⊥, Set.mem_univ _⟩⟩
  le_top := fun _ _ _ => Set.mem_univ _
  bot := principalLower ⊥
  bot_le := fun s _ hx => s.lower hx (bot_mem s)

/-- Complete lattice (and hence lattice) structure on `NonemptyLowerSet P` when `P` has `⊥`. -/
instance instCompleteLattice {P : Type*} [Preorder P] [OrderBot P] :
    CompleteLattice (NonemptyLowerSet P) :=
  { instLattice, instBoundedOrder with
    sSup := fun S => ⟨⟨(principalLower (⊥ : P) : Set P) ∪ ⋃ s ∈ S, (s : Set P),
      (principalLower (⊥ : P)).lower.union (isLowerSet_iUnion₂ fun s _ => s.lower)⟩,
      ⟨⊥, Set.mem_union_left _ le_rfl⟩⟩
    isLUB_sSup := fun _ => ⟨fun _ hs _ hx => Set.mem_union_right _ (Set.mem_biUnion hs hx),
      fun t ht _ hx => by
        rcases hx with hx | hx
        · exact t.lower hx (bot_mem t)
        · rw [Set.mem_iUnion₂] at hx; obtain ⟨_, hsin, hxs⟩ := hx; exact ht hsin hxs⟩
    sInf := fun S => ⟨⟨⋂ s ∈ S, (s : Set P), isLowerSet_iInter₂ fun s _ => s.lower⟩,
      ⟨⊥, Set.mem_biInter fun s _ => bot_mem s⟩⟩
    isGLB_sInf := fun _ => ⟨fun _ hs => Set.biInter_subset_of_mem hs,
      fun _ ht => Set.subset_iInter₂ ht⟩ }

@[simp]
theorem coe_sup {P : Type*} [Preorder P] [OrderBot P] (s t : NonemptyLowerSet P) :
    ((s ⊔ t : NonemptyLowerSet P) : Set P) = (s : Set P) ∪ (t : Set P) := rfl

@[simp]
theorem coe_inf {P : Type*} [Preorder P] [OrderBot P] (s t : NonemptyLowerSet P) :
    ((s ⊓ t : NonemptyLowerSet P) : Set P) = (s : Set P) ∩ (t : Set P) := rfl

theorem coe_sSup_of_nonempty {P : Type*} [Preorder P] [OrderBot P]
    {S : Set (NonemptyLowerSet P)} (hS : S.Nonempty) :
    ((sSup S : NonemptyLowerSet P) : Set P) = ⋃ s ∈ S, (s : Set P) := by
  ext x
  change x ∈ (principalLower (⊥ : P) : Set P) ∪ ⋃ s ∈ S, (s : Set P) ↔ x ∈ ⋃ s ∈ S, (s : Set P)
  refine ⟨fun hx => ?_, Set.mem_union_right _⟩
  rcases hx with hx | hx
  · obtain ⟨s, hs⟩ := hS; exact Set.mem_biUnion hs (s.lower hx (bot_mem s))
  · exact hx

end NonemptyLowerSet

namespace NonemptyUpperSet

section Preorder

variable {P : Type*} [Preorder P]

instance : SetLike (NonemptyUpperSet P) P where
  coe s := (s.toUpperSet : Set P)
  coe_injective s t h := by cases s; cases t; congr; exact SetLike.coe_injective h

/-- Extensionality via equality of underlying sets. -/
@[ext]
theorem ext_set {s t : NonemptyUpperSet P} (h : (s : Set P) = (t : Set P)) : s = t :=
  SetLike.coe_injective h

/-- Inclusion partial order on `NonemptyUpperSet P`. -/
instance instPartialOrder : PartialOrder (NonemptyUpperSet P) :=
  .ofSetLike (NonemptyUpperSet P)

theorem le_iff_subset {s t : NonemptyUpperSet P} : s ≤ t ↔ (s : Set P) ⊆ (t : Set P) := Iff.rfl

/-- Upward closure property of a `NonemptyUpperSet P`. -/
theorem upper (s : NonemptyUpperSet P) : IsUpperSet (s : Set P) := s.toUpperSet.upper

/-- Nonemptiness of a `NonemptyUpperSet P`. -/
theorem nonempty (s : NonemptyUpperSet P) : (s : Set P).Nonempty := s.nonempty'

/-- Principal nonempty up-set $\uparrow\{a\}$ generated by $a \in P$. -/
def principalUpper (a : P) : NonemptyUpperSet P where
  toUpperSet := UpperSet.Ici a
  nonempty' := ⟨a, le_rfl⟩

@[simp]
theorem coe_principalUpper (a : P) : (principalUpper a : Set P) = Set.Ici a := rfl

@[simp, grind =]
theorem mem_principalUpper_iff {a b : P} : b ∈ principalUpper a ↔ a ≤ b := Iff.rfl

/-- Nonempty up-set $\uparrow S$ generated by a nonempty subset $S \subseteq P$. -/
def upperClosureSet (S : Set P) (hS : S.Nonempty) : NonemptyUpperSet P where
  toUpperSet := upperClosure S
  nonempty' := hS.mono subset_upperClosure

@[simp]
theorem coe_upperClosureSet (S : Set P) (hS : S.Nonempty) :
    (upperClosureSet S hS : Set P) = (upperClosure S : Set P) := rfl

@[simp, grind =]
theorem mem_upperClosureSet_iff (S : Set P) (hS : S.Nonempty) {b : P} :
    b ∈ upperClosureSet S hS ↔ ∃ a ∈ S, a ≤ b := Iff.rfl

/-- Supremum of a nonempty family of nonempty up-sets in any preorder. -/
def supNonempty (S : Set (NonemptyUpperSet P)) (hS : S.Nonempty) : NonemptyUpperSet P where
  toUpperSet := ⟨⋃ s ∈ S, (s : Set P), isUpperSet_iUnion₂ fun s _ => s.upper⟩
  nonempty' := by
    obtain ⟨s, hs⟩ := hS
    obtain ⟨x, hx⟩ := s.nonempty
    exact ⟨x, Set.mem_biUnion hs hx⟩

@[simp]
theorem coe_supNonempty (S : Set (NonemptyUpperSet P)) (hS : S.Nonempty) :
    (supNonempty S hS : Set P) = ⋃ s ∈ S, (s : Set P) := rfl

end Preorder

/-- Every nonempty up-set contains `⊤`. -/
theorem top_mem {P : Type*} [Preorder P] [OrderTop P] (s : NonemptyUpperSet P) : (⊤ : P) ∈ s :=
  s.upper le_top s.nonempty.some_mem

instance instLattice {P : Type*} [Preorder P] [OrderTop P] : Lattice (NonemptyUpperSet P) :=
  { instPartialOrder with
    sup := fun s t => ⟨⟨(s : Set P) ∪ (t : Set P), s.upper.union t.upper⟩,
      s.nonempty.mono Set.subset_union_left⟩
    le_sup_left := fun _ _ => Set.subset_union_left
    le_sup_right := fun _ _ => Set.subset_union_right
    sup_le := fun _ _ _ h₁ h₂ => Set.union_subset h₁ h₂
    inf := fun s t => ⟨⟨(s : Set P) ∩ (t : Set P), s.upper.inter t.upper⟩,
      ⟨⊤, top_mem s, top_mem t⟩⟩
    inf_le_left := fun _ _ => Set.inter_subset_left
    inf_le_right := fun _ _ => Set.inter_subset_right
    le_inf := fun _ _ _ h₁ h₂ => Set.subset_inter h₁ h₂ }

instance instBoundedOrder {P : Type*} [Preorder P] [OrderTop P] :
    BoundedOrder (NonemptyUpperSet P) where
  top := ⟨⟨Set.univ, isUpperSet_univ⟩, ⟨⊤, Set.mem_univ _⟩⟩
  le_top := fun _ _ _ => Set.mem_univ _
  bot := principalUpper ⊤
  bot_le := fun s _ hx => s.upper hx (top_mem s)

/-- Complete lattice (and hence lattice) structure on `NonemptyUpperSet P` ordered by inclusion
when `P` has `⊤`. -/
instance instCompleteLattice {P : Type*} [Preorder P] [OrderTop P] :
    CompleteLattice (NonemptyUpperSet P) :=
  { instLattice, instBoundedOrder with
    sSup := fun S => ⟨⟨(principalUpper (⊤ : P) : Set P) ∪ ⋃ s ∈ S, (s : Set P),
      (principalUpper (⊤ : P)).upper.union (isUpperSet_iUnion₂ fun s _ => s.upper)⟩,
      ⟨⊤, Set.mem_union_left _ le_rfl⟩⟩
    isLUB_sSup := fun _ => ⟨fun _ hs _ hx => Set.mem_union_right _ (Set.mem_biUnion hs hx),
      fun t ht _ hx => by
        rcases hx with hx | hx
        · exact t.upper hx (top_mem t)
        · rw [Set.mem_iUnion₂] at hx; obtain ⟨_, hsin, hxs⟩ := hx; exact ht hsin hxs⟩
    sInf := fun S => ⟨⟨⋂ s ∈ S, (s : Set P), isUpperSet_iInter₂ fun s _ => s.upper⟩,
      ⟨⊤, Set.mem_biInter fun s _ => top_mem s⟩⟩
    isGLB_sInf := fun _ => ⟨fun _ hs => Set.biInter_subset_of_mem hs,
      fun _ ht => Set.subset_iInter₂ ht⟩ }

@[simp]
theorem coe_sup {P : Type*} [Preorder P] [OrderTop P] (s t : NonemptyUpperSet P) :
    ((s ⊔ t : NonemptyUpperSet P) : Set P) = (s : Set P) ∪ (t : Set P) := rfl

@[simp]
theorem coe_inf {P : Type*} [Preorder P] [OrderTop P] (s t : NonemptyUpperSet P) :
    ((s ⊓ t : NonemptyUpperSet P) : Set P) = (s : Set P) ∩ (t : Set P) := rfl

theorem coe_sSup_of_nonempty {P : Type*} [Preorder P] [OrderTop P]
    {S : Set (NonemptyUpperSet P)} (hS : S.Nonempty) :
    ((sSup S : NonemptyUpperSet P) : Set P) = ⋃ s ∈ S, (s : Set P) := by
  ext x
  change x ∈ (principalUpper (⊤ : P) : Set P) ∪ ⋃ s ∈ S, (s : Set P) ↔ x ∈ ⋃ s ∈ S, (s : Set P)
  refine ⟨fun hx => ?_, Set.mem_union_right _⟩
  rcases hx with hx | hx
  · obtain ⟨s, hs⟩ := hS; exact Set.mem_biUnion hs (s.upper hx (top_mem s))
  · exact hx

end NonemptyUpperSet

export NonemptyLowerSet (principalLower lowerClosureSet)
export NonemptyUpperSet (principalUpper upperClosureSet)

/-- Order isomorphism identifying nonempty up-sets of $P$ (ordered by inclusion) with nonempty
down-sets of $P^{\mathrm{op}}$ (ordered by inclusion). -/
def nonemptyUpperSetOrderIsoLowerSetDual (P : Type*) [Preorder P] :
    NonemptyUpperSet P ≃o NonemptyLowerSet Pᵒᵈ where
  toFun s := ⟨⟨OrderDual.ofDual ⁻¹' (s : Set P), fun _ _ h ha => s.upper h ha⟩, s.nonempty⟩
  invFun s := ⟨⟨OrderDual.toDual ⁻¹' (s : Set Pᵒᵈ), fun _ _ h ha => s.lower h ha⟩, s.nonempty⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-! #### Technical preimage lemmas and pushforward maps -/

/-- For any surjective map $f : P \to P'$ and subset $S' \subseteq P'$, the direct image of
$\bigcup_{a' \in S'} f^{-1}(a')$ under $f$ equals $S'$. -/
theorem image_biUnion_preimage {P P' : Type*} (f : P → P')
    (hsurj : Function.Surjective f) (S' : Set P') :
    f '' (⋃ a' ∈ S', f ⁻¹' {a'}) = S' := by
  ext x'
  simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨x, ⟨a', ha', rfl⟩, rfl⟩; exact ha'
  · intro hx'; obtain ⟨x, rfl⟩ := hsurj x'; exact ⟨x, ⟨f x, hx', rfl⟩, rfl⟩

section PreorderMap

variable {P P' : Type*} [Preorder P] [Preorder P']

/-- For a surjective monotone map $f : P \to P'$ and $s' \in \mathrm{NonemptyLowerSet}\, P'$, the
preimage union $\bigcup_{a' \in s'} f^{-1}(a')$ is a nonempty down-set in $P$. -/
theorem biUnion_preimage_mem_lower (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) (s' : NonemptyLowerSet P') :
    IsLowerSet (⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'}) ∧
      (⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'}).Nonempty := by
  refine ⟨fun a b hba ha => ?_, ?_⟩
  · simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop] at ha ⊢
    obtain ⟨a', ha', rfl⟩ := ha
    exact ⟨f b, s'.lower (hmon hba) ha', rfl⟩
  · obtain ⟨a', ha'⟩ := s'.nonempty; obtain ⟨a, rfl⟩ := hsurj a'; exact ⟨a, Set.mem_biUnion ha' rfl⟩

/-- Bundle $\bigcup_{a' \in s'} f^{-1}(a')$ as a `NonemptyLowerSet P` for surjective monotone
$f : P \to P'$. -/
def lowerPreimage (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyLowerSet P') : NonemptyLowerSet P where
  toLowerSet := ⟨⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'}, (biUnion_preimage_mem_lower f hsurj hmon s').1⟩
  nonempty' := (biUnion_preimage_mem_lower f hsurj hmon s').2

@[simp]
theorem coe_lowerPreimage (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyLowerSet P') :
    (lowerPreimage f hsurj hmon s' : Set P) = ⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'} := rfl

@[simp, grind =]
theorem mem_lowerPreimage_iff (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyLowerSet P') {a : P} :
    a ∈ lowerPreimage f hsurj hmon s' ↔ f a ∈ s' := by
  change a ∈ (⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'}) ↔ f a ∈ s'; simp

/-- For a surjective monotone map $f : P \to P'$ and $s' \in \mathrm{NonemptyUpperSet}\, P'$, the
preimage union $\bigcup_{a' \in s'} f^{-1}(a')$ is a nonempty up-set in $P$. -/
theorem biUnion_preimage_mem_upper (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) (s' : NonemptyUpperSet P') :
    IsUpperSet (⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'}) ∧
      (⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'}).Nonempty := by
  refine ⟨fun a b hab ha => ?_, ?_⟩
  · simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop] at ha ⊢
    obtain ⟨a', ha', rfl⟩ := ha
    exact ⟨f b, s'.upper (hmon hab) ha', rfl⟩
  · obtain ⟨a', ha'⟩ := s'.nonempty; obtain ⟨a, rfl⟩ := hsurj a'; exact ⟨a, Set.mem_biUnion ha' rfl⟩

/-- Bundle $\bigcup_{a' \in s'} f^{-1}(a')$ as a `NonemptyUpperSet P` for surjective monotone
$f : P \to P'$. -/
def upperPreimage (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyUpperSet P') : NonemptyUpperSet P where
  toUpperSet := ⟨⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'}, (biUnion_preimage_mem_upper f hsurj hmon s').1⟩
  nonempty' := (biUnion_preimage_mem_upper f hsurj hmon s').2

@[simp]
theorem coe_upperPreimage (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyUpperSet P') :
    (upperPreimage f hsurj hmon s' : Set P) = ⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'} := rfl

@[simp, grind =]
theorem mem_upperPreimage_iff (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyUpperSet P') {a : P} :
    a ∈ upperPreimage f hsurj hmon s' ↔ f a ∈ s' := by
  change a ∈ (⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'}) ↔ f a ∈ s'; simp

/-- Direct-image pushforward on `NonemptyLowerSet` under `DensD f`. -/
def downSetPushforward (f : P → P')
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hd : DensD f)
    (s : NonemptyLowerSet P) : NonemptyLowerSet P' where
  toLowerSet := ⟨f '' (s : Set P), by
    rintro a' b' hba' ⟨a, ha, rfl⟩
    obtain ⟨b, rfl, hba⟩ := hd (f a) b' ((hcoars b' (f a)).mp hba') a rfl
    exact ⟨b, s.lower hba ha, rfl⟩⟩
  nonempty' := s.nonempty.image f

@[simp]
theorem coe_downSetPushforward (f : P → P')
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hd : DensD f)
    (s : NonemptyLowerSet P) :
    (downSetPushforward f hcoars hd s : Set P') = f '' (s : Set P) := rfl

/-- Surjectivity of direct image from `NonemptyLowerSet P` onto `NonemptyLowerSet P'`. -/
theorem range_downSetPushforward (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') :
    ∀ s' : NonemptyLowerSet P', ∃ s : NonemptyLowerSet P, f '' (s : Set P) = (s' : Set P') :=
  fun s' => ⟨lowerPreimage f hsurj (coarsen_monotone_of_iff f hcoars) s',
    image_biUnion_preimage f hsurj (s' : Set P')⟩

/-- `downSetPushforward f hcoars hd` is surjective when `f` is surjective. -/
theorem downSetPushforward_surjective (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hd : DensD f) :
    Function.Surjective (downSetPushforward f hcoars hd) := by
  intro s'; obtain ⟨s, hs⟩ := range_downSetPushforward f hsurj hcoars s'
  exact ⟨s, NonemptyLowerSet.ext_set hs⟩

/-- The coarsened relation induced by `downSetPushforward f hcoars hd` agrees with inclusion on
`NonemptyLowerSet P'`. -/
theorem coarsenRel_downSetPushforward_iff (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hd : DensD f)
    (b' a' : NonemptyLowerSet P') :
    coarsenRel (downSetPushforward f hcoars hd) b' a' ↔ b' ≤ a' := by
  have hmon := coarsen_monotone_of_iff f hcoars
  constructor
  · rintro ⟨a, rfl, b, rfl, hba⟩; exact Set.image_mono hba
  · intro hb'a'
    refine ⟨lowerPreimage f hsurj hmon a',
      NonemptyLowerSet.ext_set (image_biUnion_preimage f hsurj (a' : Set P')),
      lowerPreimage f hsurj hmon b',
      NonemptyLowerSet.ext_set (image_biUnion_preimage f hsurj (b' : Set P')), fun x hx => ?_⟩
    rw [mem_lowerPreimage_iff] at hx ⊢; exact hb'a' hx

/-- `downSetPushforward f hcoars hd` inherits `DensD`. -/
theorem downSetPushforward_densD (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hd : DensD f) :
    DensD (downSetPushforward f hcoars hd) := by
  have hmon := coarsen_monotone_of_iff f hcoars
  intro a' b' hrel a ha
  rw [coarsenRel_downSetPushforward_iff f hsurj hcoars hd] at hrel
  have hnon : ((lowerPreimage f hsurj hmon b' : Set P) ∩ (a : Set P)).Nonempty := by
    obtain ⟨x', hx'⟩ := b'.nonempty
    obtain ⟨x, hxa, rfl⟩ := (ha ▸ hrel hx' : x' ∈ (downSetPushforward f hcoars hd a : Set P'))
    exact ⟨x, (mem_lowerPreimage_iff f hsurj hmon b').mpr hx', hxa⟩
  refine ⟨⟨⟨(lowerPreimage f hsurj hmon b' : Set P) ∩ (a : Set P),
    (lowerPreimage f hsurj hmon b').lower.inter a.lower⟩, hnon⟩, ?_, Set.inter_subset_right⟩
  ext y'
  change y' ∈ f '' ((lowerPreimage f hsurj hmon b' : Set P) ∩ (a : Set P)) ↔ y' ∈ b'
  simp only [Set.mem_image, Set.mem_inter_iff]
  constructor
  · rintro ⟨y, ⟨hyb', _⟩, rfl⟩; exact (mem_lowerPreimage_iff f hsurj hmon b').mp hyb'
  · intro hy'
    obtain ⟨y, hya, rfl⟩ := (ha ▸ hrel hy' : y' ∈ (downSetPushforward f hcoars hd a : Set P'))
    exact ⟨y, ⟨(mem_lowerPreimage_iff f hsurj hmon b').mpr hy', hya⟩, rfl⟩

/-- `downSetPushforward f hcoars hd` inherits `DensU`. -/
theorem downSetPushforward_densU (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hd : DensD f) :
    DensU (downSetPushforward f hcoars hd) := by
  have hmon := coarsen_monotone_of_iff f hcoars
  intro a' b' hrel b hb
  rw [coarsenRel_downSetPushforward_iff f hsurj hcoars hd] at hrel
  refine ⟨lowerPreimage f hsurj hmon a',
    NonemptyLowerSet.ext_set (image_biUnion_preimage f hsurj (a' : Set P')), fun x hx => ?_⟩
  rw [mem_lowerPreimage_iff]
  have hfx : f x ∈ (downSetPushforward f hcoars hd b : Set P') := Set.mem_image_of_mem f hx
  rw [hb] at hfx; exact hrel hfx

/-- `downSetPushforward f hcoars hd` inherits `Sol`. -/
theorem downSetPushforward_sol (f : P → P')
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hd : DensD f) :
    Sol (downSetPushforward f hcoars hd) := by
  intro a b c hcb hba hca
  have hmono : Monotone (downSetPushforward f hcoars hd) := fun _ _ hxy => Set.image_mono hxy
  exact le_antisymm (hmono hba) (hca ▸ hmono hcb)

/-! #### Dual pushforward on nonempty up-sets -/

/-- Direct-image pushforward on `NonemptyUpperSet` under `DensU f`. -/
def upSetPushforward (f : P → P')
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hu : DensU f)
    (s : NonemptyUpperSet P) : NonemptyUpperSet P' where
  toUpperSet := ⟨f '' (s : Set P), by
    rintro a' b' hab' ⟨a, ha, rfl⟩
    obtain ⟨b, rfl, hab⟩ := hu b' (f a) ((hcoars (f a) b').mp hab') a rfl
    exact ⟨b, s.upper hab ha, rfl⟩⟩
  nonempty' := s.nonempty.image f

@[simp]
theorem coe_upSetPushforward (f : P → P')
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hu : DensU f)
    (s : NonemptyUpperSet P) :
    (upSetPushforward f hcoars hu s : Set P') = f '' (s : Set P) := rfl

/-- Surjectivity of direct image from `NonemptyUpperSet P` onto `NonemptyUpperSet P'`. -/
theorem range_upSetPushforward (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') :
    ∀ s' : NonemptyUpperSet P', ∃ s : NonemptyUpperSet P, f '' (s : Set P) = (s' : Set P') :=
  fun s' => ⟨upperPreimage f hsurj (coarsen_monotone_of_iff f hcoars) s',
    image_biUnion_preimage f hsurj (s' : Set P')⟩

/-- `upSetPushforward f hcoars hu` is surjective when `f` is surjective. -/
theorem upSetPushforward_surjective (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hu : DensU f) :
    Function.Surjective (upSetPushforward f hcoars hu) := by
  intro s'; obtain ⟨s, hs⟩ := range_upSetPushforward f hsurj hcoars s'
  exact ⟨s, NonemptyUpperSet.ext_set hs⟩

/-- The coarsened relation induced by `upSetPushforward f hcoars hu` agrees with inclusion on
`NonemptyUpperSet P'`. -/
theorem coarsenRel_upSetPushforward_iff (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hu : DensU f)
    (b' a' : NonemptyUpperSet P') :
    coarsenRel (upSetPushforward f hcoars hu) b' a' ↔ b' ≤ a' := by
  have hmon := coarsen_monotone_of_iff f hcoars
  constructor
  · rintro ⟨a, rfl, b, rfl, hba⟩; exact Set.image_mono hba
  · intro hb'a'
    refine ⟨upperPreimage f hsurj hmon a',
      NonemptyUpperSet.ext_set (image_biUnion_preimage f hsurj (a' : Set P')),
      upperPreimage f hsurj hmon b',
      NonemptyUpperSet.ext_set (image_biUnion_preimage f hsurj (b' : Set P')), fun x hx => ?_⟩
    rw [mem_upperPreimage_iff] at hx ⊢; exact hb'a' hx

/-- `upSetPushforward f hcoars hu` inherits `DensD`. -/
theorem upSetPushforward_densD (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hu : DensU f) :
    DensD (upSetPushforward f hcoars hu) := by
  have hmon := coarsen_monotone_of_iff f hcoars
  intro a' b' hrel a ha
  rw [coarsenRel_upSetPushforward_iff f hsurj hcoars hu] at hrel
  have hnon : ((upperPreimage f hsurj hmon b' : Set P) ∩ (a : Set P)).Nonempty := by
    obtain ⟨x', hx'⟩ := b'.nonempty
    obtain ⟨x, hxa, rfl⟩ := (ha ▸ hrel hx' : x' ∈ (upSetPushforward f hcoars hu a : Set P'))
    exact ⟨x, (mem_upperPreimage_iff f hsurj hmon b').mpr hx', hxa⟩
  refine ⟨⟨⟨(upperPreimage f hsurj hmon b' : Set P) ∩ (a : Set P),
    (upperPreimage f hsurj hmon b').upper.inter a.upper⟩, hnon⟩, ?_, Set.inter_subset_right⟩
  ext y'
  change y' ∈ f '' ((upperPreimage f hsurj hmon b' : Set P) ∩ (a : Set P)) ↔ y' ∈ b'
  simp only [Set.mem_image, Set.mem_inter_iff]
  constructor
  · rintro ⟨y, ⟨hyb', _⟩, rfl⟩; exact (mem_upperPreimage_iff f hsurj hmon b').mp hyb'
  · intro hy'
    obtain ⟨y, hya, rfl⟩ := (ha ▸ hrel hy' : y' ∈ (upSetPushforward f hcoars hu a : Set P'))
    exact ⟨y, ⟨(mem_upperPreimage_iff f hsurj hmon b').mpr hy', hya⟩, rfl⟩

/-- `upSetPushforward f hcoars hu` inherits `DensU`. -/
theorem upSetPushforward_densU (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hu : DensU f) :
    DensU (upSetPushforward f hcoars hu) := by
  have hmon := coarsen_monotone_of_iff f hcoars
  intro a' b' hrel b hb
  rw [coarsenRel_upSetPushforward_iff f hsurj hcoars hu] at hrel
  refine ⟨upperPreimage f hsurj hmon a',
    NonemptyUpperSet.ext_set (image_biUnion_preimage f hsurj (a' : Set P')), fun x hx => ?_⟩
  rw [mem_upperPreimage_iff]
  have hfx : f x ∈ (upSetPushforward f hcoars hu b : Set P') := Set.mem_image_of_mem f hx
  rw [hb] at hfx; exact hrel hfx

/-- `upSetPushforward f hcoars hu` inherits `Sol`. -/
theorem upSetPushforward_sol (f : P → P')
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hu : DensU f) :
    Sol (upSetPushforward f hcoars hu) := by
  intro a b c hcb hba hca
  have hmono : Monotone (upSetPushforward f hcoars hu) := fun _ _ hxy => Set.image_mono hxy
  exact le_antisymm (hmono hba) (hca ▸ hmono hcb)

end PreorderMap

end DownUpSets

/-! ### Appendix A.3: Order embeddings into down-set and up-set lattices -/

section Embeddings

section PreorderEmb

variable {P P' : Type*} [Preorder P] [Preorder P']

/-- Nonemptiness of the fiber `{s : NonemptyLowerSet P | f '' (s : Set P) = (s' : Set P')}`. -/
theorem downSetEmbed_nonempty (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) (s' : NonemptyLowerSet P') :
    ({s : NonemptyLowerSet P | f '' (s : Set P) = (s' : Set P')}).Nonempty :=
  ⟨lowerPreimage f hsurj hmon s', image_biUnion_preimage f hsurj (s' : Set P')⟩

/-- Canonical embedding of `NonemptyLowerSet P'` into `NonemptyLowerSet P` defined as the
supremum $\bigvee \{s \in \mathrm{NonemptyLowerSet}\, P \mid f(s) = s'\}$. -/
def downSetEmbed (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyLowerSet P') : NonemptyLowerSet P :=
  NonemptyLowerSet.supNonempty
    {s : NonemptyLowerSet P | f '' (s : Set P) = (s' : Set P')}
    (downSetEmbed_nonempty f hsurj hmon s')

/-- When `P` has `⊥`, `downSetEmbed` coincides with `sSup` in the complete lattice
`NonemptyLowerSet P`. -/
theorem downSetEmbed_eq_sSup [OrderBot P] (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) (s' : NonemptyLowerSet P') :
    downSetEmbed f hsurj hmon s' =
      sSup {s : NonemptyLowerSet P | f '' (s : Set P) = (s' : Set P')} := by
  apply NonemptyLowerSet.ext_set
  rw [downSetEmbed, NonemptyLowerSet.coe_supNonempty,
    NonemptyLowerSet.coe_sSup_of_nonempty (downSetEmbed_nonempty f hsurj hmon s')]

/-- Pointwise characterization of `downSetEmbed`: $a \in g'(s') \iff f(a) \in s'$. -/
@[simp, grind =]
theorem mem_downSetEmbed_iff (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyLowerSet P') {a : P} :
    a ∈ downSetEmbed f hsurj hmon s' ↔ f a ∈ s' := by
  change a ∈ (NonemptyLowerSet.supNonempty
    {s : NonemptyLowerSet P | f '' (s : Set P) = (s' : Set P')}
    (downSetEmbed_nonempty f hsurj hmon s') : Set P) ↔ _
  rw [NonemptyLowerSet.coe_supNonempty, Set.mem_iUnion₂]
  constructor
  · rintro ⟨s, hs, has⟩
    have hfa : f a ∈ f '' (s : Set P) := Set.mem_image_of_mem f has
    rwa [hs] at hfa
  · intro hfa
    exact ⟨lowerPreimage f hsurj hmon s', image_biUnion_preimage f hsurj (s' : Set P'),
      (mem_lowerPreimage_iff f hsurj hmon s').mpr hfa⟩

/-- Preimage-union representation of `downSetEmbed`:
$g'(s') = \bigcup_{a' \in s'} f^{-1}(a')$. -/
theorem downSetEmbed_eq_biUnion_preimage (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) (s' : NonemptyLowerSet P') :
    (downSetEmbed f hsurj hmon s' : Set P) = ⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'} := by
  ext a; simp

/-- Right-inverse property $f(g'(s')) = s'$ on underlying sets. -/
theorem image_downSetEmbed (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyLowerSet P') :
    f '' (downSetEmbed f hsurj hmon s' : Set P) = (s' : Set P') := by
  rw [downSetEmbed_eq_biUnion_preimage, image_biUnion_preimage f hsurj]

/-- Right-inverse property $g(g'(s')) = s'$ for `downSetPushforward`. -/
@[simp]
theorem downSetPushforward_downSetEmbed (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hd : DensD f)
    (s' : NonemptyLowerSet P') :
    downSetPushforward f hcoars hd
      (downSetEmbed f hsurj (coarsen_monotone_of_iff f hcoars) s') = s' :=
  NonemptyLowerSet.ext_set (image_downSetEmbed f hsurj _ s')

/-- Order embedding `NonemptyLowerSet P' ↪o NonemptyLowerSet P` induced by `downSetEmbed`. -/
def downSetOrderEmbedding (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f) :
    NonemptyLowerSet P' ↪o NonemptyLowerSet P where
  toFun := downSetEmbed f hsurj hmon
  inj' b' a' hba := by
    apply NonemptyLowerSet.ext_set
    rw [← image_downSetEmbed f hsurj hmon b', ← image_downSetEmbed f hsurj hmon a', hba]
  map_rel_iff' {b' a'} := by
    change downSetEmbed f hsurj hmon b' ≤ downSetEmbed f hsurj hmon a' ↔ b' ≤ a'
    constructor
    · intro hba x' hx'
      obtain ⟨x, rfl⟩ := hsurj x'
      exact (mem_downSetEmbed_iff f hsurj hmon a').mp
        (hba ((mem_downSetEmbed_iff f hsurj hmon b').mpr hx'))
    · intro hb'a' x hx
      rw [mem_downSetEmbed_iff] at hx ⊢
      exact hb'a' hx

/-- Order isomorphism between `NonemptyLowerSet P'` and the range of `downSetEmbed`. -/
noncomputable def downSetRangeOrderIso (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) :
    NonemptyLowerSet P' ≃o Set.range (downSetEmbed f hsurj hmon) where
  toEquiv := Equiv.ofInjective _ (downSetOrderEmbedding f hsurj hmon).injective
  map_rel_iff' := (downSetOrderEmbedding f hsurj hmon).map_rel_iff

/-- Principal down-set image identity $f(\downarrow\{a\}) = \downarrow\{f(a)\}$ under `DensD f`. -/
theorem image_principalLower (f : P → P')
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hd : DensD f) (a : P) :
    f '' (principalLower a : Set P) = (principalLower (f a) : Set P') := by
  ext b'
  simp only [Set.mem_image, NonemptyLowerSet.coe_principalLower, Set.mem_Iic, hcoars]
  constructor
  · rintro ⟨b, hba, rfl⟩; exact coarsen_monotone f hba
  · intro hrel; obtain ⟨b, hfb, hba⟩ := hd (f a) b' hrel a rfl; exact ⟨b, hba, hfb⟩

/-- Principal down-set pushforward identity $g(\downarrow\{a\}) = \downarrow\{f(a)\}$ under
`DensD f`. -/
@[simp]
theorem downSetPushforward_principalLower (f : P → P')
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hd : DensD f) (a : P) :
    downSetPushforward f hcoars hd (principalLower a) = principalLower (f a) :=
  NonemptyLowerSet.ext_set (image_principalLower f hcoars hd a)

/-- Principal down-set pullback identity $g'(\downarrow\{a'\}) = \downarrow f^{-1}(a')$ under
`DensU f`. -/
theorem downSetEmbed_principalLower (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hu : DensU f) (a' : P') :
    downSetEmbed f hsurj (coarsen_monotone_of_iff f hcoars) (principalLower a') =
      lowerClosureSet (f ⁻¹' {a'}) (Set.preimage_singleton_nonempty.mpr (hsurj a')) := by
  apply NonemptyLowerSet.ext_set
  ext b
  simp only [SetLike.mem_coe, mem_downSetEmbed_iff, NonemptyLowerSet.mem_principalLower_iff,
    NonemptyLowerSet.mem_lowerClosureSet_iff, Set.mem_preimage, Set.mem_singleton_iff, hcoars]
  constructor
  · intro hrel; exact hu a' (f b) hrel b rfl
  · rintro ⟨a, rfl, hba⟩; exact coarsen_monotone f hba

/-- Order reflection on principal down-sets via `downSetEmbed`:
$b' \le a' \iff g'(\downarrow\{b'\}) \subseteq g'(\downarrow\{a'\})$. -/
theorem le_iff_downSetEmbed_principalLower (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) (b' a' : P') :
    b' ≤ a' ↔
      downSetEmbed f hsurj hmon (principalLower b') ≤
        downSetEmbed f hsurj hmon (principalLower a') := by
  have himg := (downSetOrderEmbedding f hsurj hmon).le_iff_le
    (a := principalLower b') (b := principalLower a')
  change downSetEmbed f hsurj hmon (principalLower b') ≤
    downSetEmbed f hsurj hmon (principalLower a') ↔ principalLower b' ≤ principalLower a' at himg
  rw [himg]
  exact ⟨fun hb'a' _ hxb' => hxb'.trans hb'a', fun hsub => hsub le_rfl⟩

/-- Decomposition of `downSetEmbed s'` as $\bigvee_{a' \in s'} \downarrow f^{-1}(a')$ in the
complete lattice `NonemptyLowerSet P` when `P` has `⊥`. -/
theorem downSetEmbed_eq_iSup_principalback [OrderBot P] (f : P → P')
    (hsurj : Function.Surjective f) (hmon : Monotone f) (s' : NonemptyLowerSet P') :
    downSetEmbed f hsurj hmon s' =
      ⨆ a' ∈ (s' : Set P'),
        lowerClosureSet (f ⁻¹' {a'}) (Set.preimage_singleton_nonempty.mpr (hsurj a')) := by
  apply le_antisymm
  · intro x hx
    rw [mem_downSetEmbed_iff] at hx
    exact le_biSup
      (fun a' => lowerClosureSet (f ⁻¹' {a'}) (Set.preimage_singleton_nonempty.mpr (hsurj a')))
      hx ⟨x, rfl, le_rfl⟩
  · refine @iSup₂_le (NonemptyLowerSet P) P' (fun a' => a' ∈ (s' : Set P'))
      NonemptyLowerSet.instCompleteLattice _ _ fun a' ha' x hx => ?_
    rw [NonemptyLowerSet.mem_lowerClosureSet_iff] at hx
    obtain ⟨b, rfl, hxb⟩ := hx
    exact (mem_downSetEmbed_iff f hsurj hmon s').mpr (s'.lower (hmon hxb) ha')

/-! #### Dual order embedding on nonempty up-sets -/

/-- Nonemptiness of the fiber `{s : NonemptyUpperSet P | f '' (s : Set P) = (s' : Set P')}`. -/
theorem upSetEmbed_nonempty (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) (s' : NonemptyUpperSet P') :
    ({s : NonemptyUpperSet P | f '' (s : Set P) = (s' : Set P')}).Nonempty :=
  ⟨upperPreimage f hsurj hmon s', image_biUnion_preimage f hsurj (s' : Set P')⟩

/-- Canonical embedding of `NonemptyUpperSet P'` into `NonemptyUpperSet P` defined as the
supremum $\bigvee \{s \in \mathrm{NonemptyUpperSet}\, P \mid f(s) = s'\}$. -/
def upSetEmbed (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyUpperSet P') : NonemptyUpperSet P :=
  NonemptyUpperSet.supNonempty
    {s : NonemptyUpperSet P | f '' (s : Set P) = (s' : Set P')}
    (upSetEmbed_nonempty f hsurj hmon s')

/-- When `P` has `⊤`, `upSetEmbed` coincides with `sSup` in `NonemptyUpperSet P`. -/
theorem upSetEmbed_eq_sSup [OrderTop P] (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) (s' : NonemptyUpperSet P') :
    upSetEmbed f hsurj hmon s' =
      sSup {s : NonemptyUpperSet P | f '' (s : Set P) = (s' : Set P')} := by
  apply NonemptyUpperSet.ext_set
  rw [upSetEmbed, NonemptyUpperSet.coe_supNonempty,
    NonemptyUpperSet.coe_sSup_of_nonempty (upSetEmbed_nonempty f hsurj hmon s')]

/-- Pointwise characterization of `upSetEmbed`: $a \in g'(s') \iff f(a) \in s'$. -/
@[simp, grind =]
theorem mem_upSetEmbed_iff (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyUpperSet P') {a : P} :
    a ∈ upSetEmbed f hsurj hmon s' ↔ f a ∈ s' := by
  change a ∈ (NonemptyUpperSet.supNonempty
    {s : NonemptyUpperSet P | f '' (s : Set P) = (s' : Set P')}
    (upSetEmbed_nonempty f hsurj hmon s') : Set P) ↔ _
  rw [NonemptyUpperSet.coe_supNonempty, Set.mem_iUnion₂]
  constructor
  · rintro ⟨s, hs, has⟩
    have hfa : f a ∈ f '' (s : Set P) := Set.mem_image_of_mem f has
    rwa [hs] at hfa
  · intro hfa
    exact ⟨upperPreimage f hsurj hmon s', image_biUnion_preimage f hsurj (s' : Set P'),
      (mem_upperPreimage_iff f hsurj hmon s').mpr hfa⟩

/-- Preimage-union representation of `upSetEmbed`:
$g'(s') = \bigcup_{a' \in s'} f^{-1}(a')$. -/
theorem upSetEmbed_eq_biInter_or_biUnion (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) (s' : NonemptyUpperSet P') :
    (upSetEmbed f hsurj hmon s' : Set P) = ⋃ a' ∈ (s' : Set P'), f ⁻¹' {a'} := by
  ext a; simp

/-- Right-inverse property $f(g'(s')) = s'$ on underlying sets for `upSetEmbed`. -/
theorem image_upSetEmbed (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f)
    (s' : NonemptyUpperSet P') :
    f '' (upSetEmbed f hsurj hmon s' : Set P) = (s' : Set P') := by
  rw [upSetEmbed_eq_biInter_or_biUnion, image_biUnion_preimage f hsurj]

/-- Right-inverse property $g(g'(s')) = s'$ for `upSetPushforward`. -/
@[simp]
theorem upSetPushforward_upSetEmbed (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hu : DensU f)
    (s' : NonemptyUpperSet P') :
    upSetPushforward f hcoars hu
      (upSetEmbed f hsurj (coarsen_monotone_of_iff f hcoars) s') = s' :=
  NonemptyUpperSet.ext_set (image_upSetEmbed f hsurj _ s')

/-- Order embedding `NonemptyUpperSet P' ↪o NonemptyUpperSet P` induced by `upSetEmbed`. -/
def upSetOrderEmbedding (f : P → P') (hsurj : Function.Surjective f) (hmon : Monotone f) :
    NonemptyUpperSet P' ↪o NonemptyUpperSet P where
  toFun := upSetEmbed f hsurj hmon
  inj' b' a' hba := by
    apply NonemptyUpperSet.ext_set
    rw [← image_upSetEmbed f hsurj hmon b', ← image_upSetEmbed f hsurj hmon a', hba]
  map_rel_iff' {b' a'} := by
    change upSetEmbed f hsurj hmon b' ≤ upSetEmbed f hsurj hmon a' ↔ b' ≤ a'
    constructor
    · intro hba x' hx'
      obtain ⟨x, rfl⟩ := hsurj x'
      exact (mem_upSetEmbed_iff f hsurj hmon a').mp
        (hba ((mem_upSetEmbed_iff f hsurj hmon b').mpr hx'))
    · intro hb'a' x hx
      rw [mem_upSetEmbed_iff] at hx ⊢
      exact hb'a' hx

/-- Order isomorphism between `NonemptyUpperSet P'` and the range of `upSetEmbed`. -/
noncomputable def upSetRangeOrderIso (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) :
    NonemptyUpperSet P' ≃o Set.range (upSetEmbed f hsurj hmon) where
  toEquiv := Equiv.ofInjective _ (upSetOrderEmbedding f hsurj hmon).injective
  map_rel_iff' := (upSetOrderEmbedding f hsurj hmon).map_rel_iff

/-- Principal up-set image identity $f(\uparrow\{a\}) = \uparrow\{f(a)\}$ under `DensU f`. -/
theorem image_principalUpper (f : P → P')
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hu : DensU f) (a : P) :
    f '' (principalUpper a : Set P) = (principalUpper (f a) : Set P') := by
  ext b'
  simp only [Set.mem_image, NonemptyUpperSet.coe_principalUpper, Set.mem_Ici, hcoars]
  constructor
  · rintro ⟨b, hab, rfl⟩; exact coarsen_monotone f hab
  · intro hrel; obtain ⟨b, hfb, hab⟩ := hu b' (f a) hrel a rfl; exact ⟨b, hab, hfb⟩

/-- Principal up-set pushforward identity $g(\uparrow\{a\}) = \uparrow\{f(a)\}$ under
`DensU f`. -/
@[simp]
theorem upSetPushforward_principalUpper (f : P → P')
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hu : DensU f) (a : P) :
    upSetPushforward f hcoars hu (principalUpper a) = principalUpper (f a) :=
  NonemptyUpperSet.ext_set (image_principalUpper f hcoars hu a)

/-- Principal up-set pullback identity $g'(\uparrow\{a'\}) = \uparrow f^{-1}(a')$ under
`DensD f`. -/
theorem upSetEmbed_principalUpper (f : P → P') (hsurj : Function.Surjective f)
    (hcoars : ∀ b' a' : P', b' ≤ a' ↔ coarsenRel f b' a') (hd : DensD f) (a' : P') :
    upSetEmbed f hsurj (coarsen_monotone_of_iff f hcoars) (principalUpper a') =
      upperClosureSet (f ⁻¹' {a'}) (Set.preimage_singleton_nonempty.mpr (hsurj a')) := by
  apply NonemptyUpperSet.ext_set
  ext b
  simp only [SetLike.mem_coe, mem_upSetEmbed_iff, NonemptyUpperSet.mem_principalUpper_iff,
    NonemptyUpperSet.mem_upperClosureSet_iff, Set.mem_preimage, Set.mem_singleton_iff, hcoars]
  constructor
  · intro hrel; exact hd (f b) a' hrel b rfl
  · rintro ⟨a, rfl, hab⟩; exact coarsen_monotone f hab

/-- Order reflection on principal up-sets via `upSetEmbed`:
$a' \le b' \iff g'(\uparrow\{b'\}) \subseteq g'(\uparrow\{a'\})$. -/
theorem le_iff_upSetEmbed_principalUpper (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) (b' a' : P') :
    a' ≤ b' ↔
      upSetEmbed f hsurj hmon (principalUpper b') ≤
        upSetEmbed f hsurj hmon (principalUpper a') := by
  have himg := (upSetOrderEmbedding f hsurj hmon).le_iff_le
    (a := principalUpper b') (b := principalUpper a')
  change upSetEmbed f hsurj hmon (principalUpper b') ≤
    upSetEmbed f hsurj hmon (principalUpper a') ↔ principalUpper b' ≤ principalUpper a' at himg
  rw [himg]
  exact ⟨fun ha'b' _ hbx => ha'b'.trans hbx, fun hsub => hsub le_rfl⟩

/-- Decomposition of `upSetEmbed s'` as $\bigvee_{a' \in s'} \uparrow f^{-1}(a')$ in the complete
lattice `NonemptyUpperSet P` when `P` has `⊤`. -/
theorem upSetEmbed_eq_iSup [OrderTop P] (f : P → P') (hsurj : Function.Surjective f)
    (hmon : Monotone f) (s' : NonemptyUpperSet P') :
    upSetEmbed f hsurj hmon s' =
      ⨆ a' ∈ (s' : Set P'),
        upperClosureSet (f ⁻¹' {a'}) (Set.preimage_singleton_nonempty.mpr (hsurj a')) := by
  apply le_antisymm
  · intro x hx
    rw [mem_upSetEmbed_iff] at hx
    exact le_biSup
      (fun a' => upperClosureSet (f ⁻¹' {a'}) (Set.preimage_singleton_nonempty.mpr (hsurj a')))
      hx ⟨x, rfl, le_rfl⟩
  · refine @iSup₂_le (NonemptyUpperSet P) P' (fun a' => a' ∈ (s' : Set P'))
      NonemptyUpperSet.instCompleteLattice _ _ fun a' ha' x hx => ?_
    rw [NonemptyUpperSet.mem_upperClosureSet_iff] at hx
    obtain ⟨b, rfl, hbx⟩ := hx
    exact (mem_upSetEmbed_iff f hsurj hmon s').mpr (s'.upper (hmon hbx) ha')

end PreorderEmb

end Embeddings

/-! ### Verified errata counterexamples on sharp density hypotheses -/

section ErrataCounterexamples

/-- Five-element bounded poset $P_1 = \{0, 1, 2, 3, 4\}$ with $0 < 1 < 2 < 4$, $0 < 3 < 4$,
and $3$ incomparable to $1$ and $2$. -/
@[ext]
structure ErratumPoset1 where
  /-- Underlying `Fin 5` index. -/
  val : Fin 5
  deriving DecidableEq

instance : Fintype ErratumPoset1 :=
  Fintype.ofEquiv (Fin 5)
    { toFun := ErratumPoset1.mk, invFun := ErratumPoset1.val,
      left_inv := fun x => by cases x; rfl, right_inv := fun _ => rfl }

/-- Boolean decision procedure for `≤` on `ErratumPoset1`. -/
def erratumLe1 (x y : ErratumPoset1) : Bool :=
  x.val == y.val || x.val == 0 || y.val == 4 || (x.val == 1 && y.val == 2)

instance : PartialOrder ErratumPoset1 where
  le x y := erratumLe1 x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (· ≤ · : ErratumPoset1 → ErratumPoset1 → Prop) :=
  fun x y => inferInstanceAs (Decidable (erratumLe1 x y = true))

instance : BoundedOrder ErratumPoset1 where
  top := ⟨(4 : Fin 5)⟩
  le_top := by decide
  bot := ⟨(0 : Fin 5)⟩
  bot_le := by decide

/-- Surjective map $f_1 : P_1 \to \mathrm{Fin}\, 4$ merging $2$ and $3$ into $2$. -/
def erratumMap1 (x : ErratumPoset1) : Fin 4 :=
  match x.val.1 with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | _ => 3

/-- Counterexample showing that `DensU f₁ ∧ Sol f₁` and surjectivity of `f₁` (with `coarsenRel f₁`
a partial order agreeing with `Fin 4`) do not imply down-set image closure (Lemma 4):
the principal down-set $\downarrow\{3\} = \{0, 3\}$ maps to $\{0, 2\}$, which is not a down-set
in `Fin 4` since $1 \le 2$ and $1 \notin \{0, 2\}$. -/
theorem erratum_densU_not_densD_comSet :
    Function.Surjective erratumMap1 ∧
      DensU erratumMap1 ∧ Sol erratumMap1 ∧ ¬ DensD erratumMap1 ∧
        (∀ b' a' : Fin 4, b' ≤ a' ↔ coarsenRel erratumMap1 b' a') ∧
        ∃ s : NonemptyLowerSet ErratumPoset1,
          ¬ IsLowerSet (erratumMap1 '' (s : Set ErratumPoset1)) := by
  have hnot1 : ∀ x : ErratumPoset1, x ≤ (⟨3⟩ : ErratumPoset1) → erratumMap1 x ≠ 1 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    ⟨principalLower (⟨3⟩ : ErratumPoset1), fun hlow => ?_⟩⟩
  have hmem2 : (2 : Fin 4) ∈
      erratumMap1 '' (principalLower (⟨3⟩ : ErratumPoset1) : Set ErratumPoset1) :=
    ⟨(⟨3⟩ : ErratumPoset1), NonemptyLowerSet.mem_principalLower_iff.mpr le_rfl, rfl⟩
  obtain ⟨x, hx, hfx⟩ := hlow (by decide : (1 : Fin 4) ≤ 2) hmem2
  exact hnot1 x hx hfx

/-- Counterexample showing that `DensU f₁ ∧ Sol f₁` does not imply principal down-set image
preservation (Lemma 11): $f_1(\downarrow\{3\}) = \{0, 2\} \neq \{0, 1, 2\} =
\downarrow\{f_1(3)\}$. -/
theorem erratum_densU_not_densD_principal :
    Function.Surjective erratumMap1 ∧
      DensU erratumMap1 ∧ Sol erratumMap1 ∧ ¬ DensD erratumMap1 ∧
        (∀ b' a' : Fin 4, b' ≤ a' ↔ coarsenRel erratumMap1 b' a') ∧
        erratumMap1 '' (principalLower (⟨3⟩ : ErratumPoset1) : Set ErratumPoset1) ≠
          (principalLower (erratumMap1 (⟨3⟩ : ErratumPoset1)) : Set (Fin 4)) := by
  have hnot1 : ∀ x : ErratumPoset1, x ≤ (⟨3⟩ : ErratumPoset1) → erratumMap1 x ≠ 1 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun heq => ?_⟩
  have hmem1 : (1 : Fin 4) ∈
      (principalLower (erratumMap1 (⟨3⟩ : ErratumPoset1)) : Set (Fin 4)) :=
    NonemptyLowerSet.mem_principalLower_iff.mpr (by decide)
  rw [← heq] at hmem1
  obtain ⟨x, hx, hfx⟩ := hmem1
  exact hnot1 x hx hfx

/-- Dual five-element bounded poset $P_2 = \{0, 1, 2, 3, 4\}$ with $0 < 1 < 3 < 4$,
$0 < 2 < 4$, and $2$ incomparable to $1$ and $3$. -/
@[ext]
structure ErratumPoset2 where
  /-- Underlying `Fin 5` index. -/
  val : Fin 5
  deriving DecidableEq

instance : Fintype ErratumPoset2 :=
  Fintype.ofEquiv (Fin 5)
    { toFun := ErratumPoset2.mk, invFun := ErratumPoset2.val,
      left_inv := fun x => by cases x; rfl, right_inv := fun _ => rfl }

/-- Boolean decision procedure for `≤` on `ErratumPoset2`. -/
def erratumLe2 (x y : ErratumPoset2) : Bool :=
  x.val == y.val || x.val == 0 || y.val == 4 || (x.val == 1 && y.val == 3)

instance : PartialOrder ErratumPoset2 where
  le x y := erratumLe2 x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (· ≤ · : ErratumPoset2 → ErratumPoset2 → Prop) :=
  fun x y => inferInstanceAs (Decidable (erratumLe2 x y = true))

instance : BoundedOrder ErratumPoset2 where
  top := ⟨(4 : Fin 5)⟩
  le_top := by decide
  bot := ⟨(0 : Fin 5)⟩
  bot_le := by decide

/-- Surjective map $f_2 : P_2 \to \mathrm{Fin}\, 4$ merging $1$ and $2$ into $1$. -/
def erratumMap2 (x : ErratumPoset2) : Fin 4 :=
  match x.val.1 with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | _ => 3

/-- Counterexample showing that `DensD f₂ ∧ Sol f₂` does not imply principal down-set pullback
closure (Lemma 12): for $a' = f_2(3) = 2 \in \mathrm{Fin}\, 4$, the pullback
$\{b \in P_2 \mid f_2(b) \le' 2\} = \{0, 1, 2, 3\}$ strictly contains
$\downarrow f_2^{-1}(2) = \downarrow\{3\} = \{0, 1, 3\}$ because $2 \in P_2$ satisfies
$f_2(2) = 1 \le' 2$ without $2 \le 3$. -/
theorem erratum_densD_not_densU_principalBack :
    Function.Surjective erratumMap2 ∧
      DensD erratumMap2 ∧ Sol erratumMap2 ∧ ¬ DensU erratumMap2 ∧
        (∀ b' a' : Fin 4, b' ≤ a' ↔ coarsenRel erratumMap2 b' a') ∧
        ∀ (hsurj : Function.Surjective erratumMap2) (hmon : Monotone erratumMap2),
          {b : ErratumPoset2 | coarsenRel erratumMap2 (erratumMap2 b) 2} ≠
            (lowerClosureSet (erratumMap2 ⁻¹' {2})
              (Set.preimage_singleton_nonempty.mpr (hsurj 2)) : Set ErratumPoset2) ∧
          downSetEmbed erratumMap2 hsurj hmon (principalLower (2 : Fin 4)) ≠
            lowerClosureSet (erratumMap2 ⁻¹' {2})
              (Set.preimage_singleton_nonempty.mpr (hsurj 2)) := by
  have hnot : ∀ a : ErratumPoset2, erratumMap2 a = 2 → ¬ ((⟨2⟩ : ErratumPoset2) ≤ a) := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun hsurj hmon => ⟨?_, ?_⟩⟩
  · intro heq
    have hmem : (⟨2⟩ : ErratumPoset2) ∈
        {b : ErratumPoset2 | coarsenRel erratumMap2 (erratumMap2 b) 2} := by decide
    rw [heq] at hmem
    obtain ⟨a, ha, hle⟩ := hmem
    exact hnot a ha hle
  · intro heq
    have hmem : (⟨2⟩ : ErratumPoset2) ∈
        downSetEmbed erratumMap2 hsurj hmon (principalLower (2 : Fin 4)) := by
      rw [mem_downSetEmbed_iff, NonemptyLowerSet.mem_principalLower_iff]; decide
    rw [heq] at hmem
    obtain ⟨a, ha, hle⟩ := hmem
    exact hnot a ha hle

/-- Counterexample showing that `DensD f₂ ∧ Sol f₂` does not imply up-set image closure
(Lemma 7): the principal up-set $\uparrow\{2\} = \{2, 4\} \subseteq P_2$ maps to $\{1, 3\}$,
which is not an up-set in `Fin 4` since $1 \le 2$ and $2 \notin \{1, 3\}$. -/
theorem erratum_densD_not_densU_downup :
    Function.Surjective erratumMap2 ∧
      DensD erratumMap2 ∧ Sol erratumMap2 ∧ ¬ DensU erratumMap2 ∧
        (∀ b' a' : Fin 4, b' ≤ a' ↔ coarsenRel erratumMap2 b' a') ∧
        ∃ s : NonemptyUpperSet ErratumPoset2,
          ¬ IsUpperSet (erratumMap2 '' (s : Set ErratumPoset2)) := by
  have hnot2 : ∀ x : ErratumPoset2, (⟨2⟩ : ErratumPoset2) ≤ x → erratumMap2 x ≠ 2 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    ⟨principalUpper (⟨2⟩ : ErratumPoset2), fun hup => ?_⟩⟩
  have hmem1 : (1 : Fin 4) ∈
      erratumMap2 '' (principalUpper (⟨2⟩ : ErratumPoset2) : Set ErratumPoset2) :=
    ⟨(⟨2⟩ : ErratumPoset2), NonemptyUpperSet.mem_principalUpper_iff.mpr le_rfl, rfl⟩
  obtain ⟨x, hx, hfx⟩ := hup (by decide : (1 : Fin 4) ≤ 2) hmem1
  exact hnot2 x hx hfx

end ErrataCounterexamples

end Papers.arxiv_1906_10798
