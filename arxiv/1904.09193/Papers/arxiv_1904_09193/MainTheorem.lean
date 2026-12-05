module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cécilia Pradic, Chad E. Brown,
   "Cantor-Bernstein implies Excluded Middle", arXiv:1904.09193 (v3),
   https://arxiv.org/abs/1904.09193. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_09193.ConstructiveSet
import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Main Theorem: Cantor–Bernstein Implies Excluded Middle

Constructive formalization on `ZFSet.{u}` of Section 3 ("Reversing Cantor–Bernstein") and
Theorem 1 of Pradic and Brown's "Cantor-Bernstein implies Excluded Middle"
(`arXiv:1904.09193v3`). All declarations in this module are tagged `@[constructive_zf]` and
avoid `Classical.choice` entirely, relying only on `propext` and `Quot.sound` (within standard
Lean axioms).

## Main declarations

* `IsOmniscientSet`, `isOmniscientSet_def`, `isOmniscientSet_twoSet`: set-theoretic omniscience
  predicate on `ZFSet` (Definition 3.1) and the finite witness `2`.
* `nonempty_or_eq_empty_of_isSurjFunc_sumSet`: surjections from an omniscient set onto a sum
  `A + B` constructively decide inhabitedness vs. emptiness of `A` (Lemma 3.2).
* `ninftySet`, `omegaNinftySet`, `natToNinftySet`, `succNinftyMap`, `succNinftySet`: the
  one-point compactification `ℕ_∞` inside `2^ℕ` on `ZFSet`, its point at infinity `ω`, finite
  embeddings `n ↦ n̲`, and successor `S̲` (Definition 3.3).
* `isInjFunc_succNinftySet`, `succNinftyMap_ne_zeroNinftySet`, `succNinftySet_ne_zeroNinftySet`:
  Dedekind-infinity of `ℕ_∞` via `S̲` (Lemma 3.4).
* `ninfty_density`: density of `{n̲ | n ∈ ℕ} ∪ {ω}` in `ℕ_∞` for decidable `2`-valued predicates
  (Lemma 3.5).
* `epsMap`, `epsFunctional`, `epsFunctional_isFunc`, `epsFunctional_spec`,
  `epsFunctional_spec_pair`: Escardó's selection functional `ε : 2^(ℕ_∞) → ℕ_∞` and its
  specification (Theorem 3.6).
* `isOmniscientSet_ninftySet`: constructive omniscience of `ℕ_∞` (Corollary 3.7).
* `ninftyToSumNinfty`, `sumNinftyToNinfty`, `excludedMiddleZF_of_cantorBernstein`,
  `forall_prop_or_not_of_cantorBernstein`: derivation of internal ZF excluded middle and
  `∀ P : Prop, P ∨ ¬ P` from Cantor–Bernstein (Theorem 1).

## Source correspondence

Maps Section 3 ("Reversing Cantor–Bernstein") and Theorem 1 of `arXiv:1904.09193v3`
(`cbemf.tex`):
* Definition 3.1: `IsOmniscientSet`, `isOmniscientSet_twoSet`.
* Lemma 3.2: `nonempty_or_eq_empty_of_isSurjFunc_sumSet`.
* Definition 3.3: `ninftySet`, `omegaNinftySet`, `natToNinftySet`, `succNinftyMap`,
  `succNinftySet`.
* Lemma 3.4: `isInjFunc_succNinftySet`, `succNinftyMap_ne_zeroNinftySet`,
  `succNinftySet_ne_zeroNinftySet`.
* Lemma 3.5: `ninfty_density`.
* Theorem 3.6: `epsMap`, `epsFunctional`, `epsFunctional_isFunc`, `epsFunctional_spec`,
  `epsFunctional_spec_pair`.
* Corollary 3.7: `isOmniscientSet_ninftySet`.
* Theorem 1: `excludedMiddleZF_of_cantorBernstein`,
  `forall_prop_or_not_of_cantorBernstein`.
-/

@[expose] public section

namespace Papers.arxiv_1904_09193

universe u

/-! ### Constructive helpers on `ZFSet.IsFunc` and `ZFSet.omega` -/

/-- Pointwise extensionality for ZF set functions: if two functions `f, g : A → B` agree on at
least one pair `(a, b)` for each `a ∈ A`, then `f = g`. -/
@[constructive_zf]
theorem ext_of_isFunc_pointwise {A B f g : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (hg : ZFSet.IsFunc A B g)
    (hpt : ∀ a ∈ A, ∃ b ∈ B, ZFSet.pair a b ∈ f ∧ ZFSet.pair a b ∈ g) : f = g := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hzf
    rcases (isFunc_iff.mp hf).1 z hzf with ⟨a, ha, b, _, rfl⟩
    rcases hpt a ha with ⟨b', _, hab'f, hab'g⟩
    rw [eq_of_pair_mem_isFunc hf hzf hab'f]
    exact hab'g
  · intro hzg
    rcases (isFunc_iff.mp hg).1 z hzg with ⟨a, ha, b, _, rfl⟩
    rcases hpt a ha with ⟨b', _, hab'f, hab'g⟩
    rw [eq_of_pair_mem_isFunc hg hzg hab'g]
    exact hab'f

/-- Any element of an ordinal in `ZFSet.omega` also belongs to `ZFSet.omega`. -/
@[constructive_zf]
theorem mem_omega_of_mem_omega {m n : ZFSet.{u}}
    (hn : n ∈ ZFSet.omega.{u}) (hm : m ∈ n) : m ∈ ZFSet.omega.{u} := by
  refine (omega_induction (P := fun x => ∀ k, k ∈ x → k ∈ ZFSet.omega.{u})
    (fun k hk => False.elim (ZFSet.notMem_empty k hk)) ?_ n hn) m hm
  intro k hk ih j hj
  rcases ZFSet.mem_insert_iff.mp hj with rfl | hjk
  · exact hk
  · exact ih j hjk

/-- Membership in `ZFSet.omega` is constructively decidable in `Prop`. -/
@[constructive_zf]
theorem omega_mem_or_not_mem {m n : ZFSet.{u}}
    (hm : m ∈ ZFSet.omega.{u}) (hn : n ∈ ZFSet.omega.{u}) : m ∈ n ∨ m ∉ n := by
  rcases mem_omega_iff.mp hm with ⟨a, rfl⟩
  rcases mem_omega_iff.mp hn with ⟨b, rfl⟩
  rcases Nat.lt_or_ge a b with h | h
  · exact Or.inl (mem_natToZF_iff.mpr h)
  · exact Or.inr fun hmem => Nat.not_lt_of_ge h (mem_natToZF_iff.mp hmem)

/-- Constructive trichotomy for membership on `ZFSet.omega`. -/
@[constructive_zf]
theorem omega_trichotomy {m n : ZFSet.{u}}
    (hm : m ∈ ZFSet.omega.{u}) (hn : n ∈ ZFSet.omega.{u}) : m ∈ n ∨ m = n ∨ n ∈ m := by
  rcases mem_omega_iff.mp hm with ⟨a, rfl⟩
  rcases mem_omega_iff.mp hn with ⟨b, rfl⟩
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · exact Or.inl (mem_natToZF_iff.mpr h)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (mem_natToZF_iff.mpr h))

/-- Transitivity of membership on `ZFSet.omega`. -/
@[constructive_zf]
theorem omega_mem_trans {k m n : ZFSet.{u}}
    (hn : n ∈ ZFSet.omega.{u}) (hkm : k ∈ m) (hmn : m ∈ n) : k ∈ n := by
  have hm : m ∈ ZFSet.omega.{u} := mem_omega_of_mem_omega hn hmn
  have hk : k ∈ ZFSet.omega.{u} := mem_omega_of_mem_omega hm hkm
  rcases mem_omega_iff.mp hk with ⟨a, rfl⟩
  rcases mem_omega_iff.mp hm with ⟨b, rfl⟩
  rcases mem_omega_iff.mp hn with ⟨c, rfl⟩
  exact mem_natToZF_iff.mpr (Nat.lt_trans (mem_natToZF_iff.mp hkm) (mem_natToZF_iff.mp hmn))

/-- Strictly monotonic correspondence for von Neumann successors in `ZFSet.omega`. -/
@[constructive_zf]
theorem insert_mem_insert_iff {k m : ZFSet.{u}}
    (hk : k ∈ ZFSet.omega.{u}) (hm : m ∈ ZFSet.omega.{u}) :
    insert k k ∈ insert m m ↔ k ∈ m := by
  rcases mem_omega_iff.mp hk with ⟨a, rfl⟩
  rcases mem_omega_iff.mp hm with ⟨b, rfl⟩
  rw [← natToZF_succ a, ← natToZF_succ b, mem_natToZF_iff, mem_natToZF_iff]
  exact Nat.succ_lt_succ_iff

/-- For `m, n ∈ ZFSet.omega`, `k ∈ insert m m` and `m ∈ n` imply `k ∈ n`. -/
@[constructive_zf]
theorem omega_mem_of_mem_insert_of_mem {k m n : ZFSet.{u}}
    (hn : n ∈ ZFSet.omega.{u}) (hkm : k ∈ insert m m) (hmn : m ∈ n) : k ∈ n := by
  rcases ZFSet.mem_insert_iff.mp hkm with rfl | hkm'
  · exact hmn
  · exact omega_mem_trans hn hkm' hmn

/-! ### Omniscient sets and sum-component decidability -/

/-- A set `O : ZFSet.{u}` is omniscient if every `p ∈ 2^O` either takes value `0` at some
`x ∈ O` or takes value `1` on all `x ∈ O`. -/
def IsOmniscientSet (O : ZFSet.{u}) : Prop :=
  ∀ p ∈ ZFSet.funs O twoSet.{u},
    (∃ x ∈ O, ZFSet.pair x zeroSet.{u} ∈ p) ∨
      (∀ x ∈ O, ZFSet.pair x oneSet.{u} ∈ p)

/-- Definitional unfolding lemma for `IsOmniscientSet`. -/
@[constructive_zf]
theorem isOmniscientSet_def (O : ZFSet.{u}) :
    IsOmniscientSet O ↔
      ∀ p ∈ ZFSet.funs O twoSet.{u},
        (∃ x ∈ O, ZFSet.pair x zeroSet.{u} ∈ p) ∨
          (∀ x ∈ O, ZFSet.pair x oneSet.{u} ∈ p) :=
  Iff.rfl

/-- The two-element set `2 = {0, 1}` is omniscient. -/
@[constructive_zf]
theorem isOmniscientSet_twoSet : IsOmniscientSet twoSet.{u} := by
  intro p hp
  have hpfunc : ZFSet.IsFunc twoSet.{u} twoSet.{u} p := ZFSet.mem_funs.mp hp
  rcases exists_of_isFunc hpfunc zeroSet_mem_twoSet with ⟨y₀, hy₀, hpair₀⟩
  rcases exists_of_isFunc hpfunc oneSet_mem_twoSet with ⟨y₁, hy₁, hpair₁⟩
  rcases mem_twoSet_iff.mp hy₀ with rfl | rfl
  · exact Or.inl ⟨zeroSet.{u}, zeroSet_mem_twoSet, hpair₀⟩
  · rcases mem_twoSet_iff.mp hy₁ with rfl | rfl
    · exact Or.inl ⟨oneSet.{u}, oneSet_mem_twoSet, hpair₁⟩
    · refine Or.inr fun x hx => ?_
      rcases mem_twoSet_iff.mp hx with rfl | rfl
      · exact hpair₀
      · exact hpair₁

/-- If there is a surjection `f : O → A + B` from an omniscient set `O`, then `A` is either
inhabited (`A.Nonempty`) or empty (`A = ∅`). -/
@[constructive_zf]
theorem nonempty_or_eq_empty_of_isSurjFunc_sumSet {O A B f : ZFSet.{u}}
    (hO : IsOmniscientSet O) (hf : IsSurjFunc O (sumSet A B) f) :
    A.Nonempty ∨ A = ∅ := by
  let rel : ZFSet.{u} → ZFSet.{u} → Prop := fun x y =>
    ((∃ a ∈ A, ZFSet.pair x (inlSet a) ∈ f) ∧ y = zeroSet.{u}) ∨
      ((∃ b ∈ B, ZFSet.pair x (inrSet b) ∈ f) ∧ y = oneSet.{u})
  let p : ZFSet.{u} := ZFSet.pairSep rel O twoSet.{u}
  have hpfunc : ZFSet.IsFunc O twoSet.{u} p := by
    refine isFunc_of_pairSep fun x hx => ?_
    rcases exists_of_isFunc hf.isFunc hx with ⟨z, hz, hxz⟩
    rcases mem_sumSet_iff.mp hz with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · refine ⟨zeroSet.{u}, zeroSet_mem_twoSet, Or.inl ⟨⟨a, ha, hxz⟩, rfl⟩, ?_⟩
      rintro y _ (⟨_, rfl⟩ | ⟨⟨b, _, hxb⟩, _⟩)
      · rfl
      · exact False.elim (inlSet_ne_inrSet a b (eq_of_pair_mem_isFunc hf.isFunc hxz hxb))
    · refine ⟨oneSet.{u}, oneSet_mem_twoSet, Or.inr ⟨⟨b, hb, hxz⟩, rfl⟩, ?_⟩
      rintro y _ (⟨⟨a, _, hxa⟩, _⟩ | ⟨_, rfl⟩)
      · exact False.elim (inrSet_ne_inlSet b a (eq_of_pair_mem_isFunc hf.isFunc hxz hxa))
      · rfl
  rcases hO p (ZFSet.mem_funs.mpr hpfunc) with ⟨x, _, hx0⟩ | hall
  · rcases mem_pairSep_iff.mp hx0 with ⟨_, _, _, _, heq, hrel⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, hy⟩
    rcases hrel with ⟨⟨a, ha, _⟩, _⟩ | ⟨_, hy1⟩
    · exact Or.inl ⟨a, ha⟩
    · exact False.elim (zeroSet_ne_oneSet (hy.trans hy1))
  · refine Or.inr
      (ZFSet.ext fun a => ⟨fun ha => ?_, fun ha => False.elim (ZFSet.notMem_empty a ha)⟩)
    rcases hf.surj (inlSet_mem_sumSet.mpr ha) with ⟨x, hx, hxa⟩
    rcases mem_pairSep_iff.mp (hall x hx) with ⟨_, _, _, _, heq, hrel⟩
    rcases ZFSet.pair_inj.mp heq with ⟨hx', hy⟩
    rw [← hx'] at hrel
    rcases hrel with ⟨_, hy0⟩ | ⟨⟨b, _, hxb⟩, _⟩
    · exact False.elim (oneSet_ne_zeroSet (hy.trans hy0))
    · exact False.elim (inlSet_ne_inrSet a b (eq_of_pair_mem_isFunc hf.isFunc hxa hxb))

/-! ### Conatural numbers `ℕ_∞` in `ZFSet` -/

/-- The set `ℕ_∞` of non-increasing binary sequences `p ∈ 2^ℕ` inside `ZFSet`. -/
def ninftySet : ZFSet.{u} :=
  (ZFSet.funs ZFSet.omega.{u} twoSet.{u}).sep fun p =>
    ∀ n ∈ ZFSet.omega.{u}, ZFSet.pair n oneSet.{u} ∈ p →
      ∀ m ∈ ZFSet.omega.{u}, m ∈ n → ZFSet.pair m oneSet.{u} ∈ p

/-- Definitional unfolding lemma for `ninftySet`. -/
@[constructive_zf]
theorem ninftySet_def :
    ninftySet.{u} =
      (ZFSet.funs ZFSet.omega.{u} twoSet.{u}).sep (fun p =>
        ∀ n ∈ ZFSet.omega.{u}, ZFSet.pair n oneSet.{u} ∈ p →
          ∀ m ∈ ZFSet.omega.{u}, m ∈ n → ZFSet.pair m oneSet.{u} ∈ p) :=
  rfl

/-- Membership characterization for `ninftySet`. -/
@[constructive_zf]
theorem mem_ninftySet_iff {p : ZFSet.{u}} :
    p ∈ ninftySet.{u} ↔
      ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} p ∧
        ∀ n ∈ ZFSet.omega.{u}, ZFSet.pair n oneSet.{u} ∈ p →
          ∀ m ∈ ZFSet.omega.{u}, m ∈ n → ZFSet.pair m oneSet.{u} ∈ p := by
  rw [ninftySet_def, ZFSet.mem_sep, ZFSet.mem_funs]

/-- Natural-number indexed membership characterization for `ninftySet`. -/
@[constructive_zf]
theorem mem_ninftySet_iff_nat {p : ZFSet.{u}} :
    p ∈ ninftySet.{u} ↔
      ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} p ∧
        ∀ m n : ℕ, m < n →
          ZFSet.pair (natToZF.{u} n) oneSet.{u} ∈ p →
            ZFSet.pair (natToZF.{u} m) oneSet.{u} ∈ p := by
  rw [mem_ninftySet_iff]
  refine and_congr_right fun _ => ⟨fun h m n hmn hn => ?_, fun h n hn hpn m hm hmn => ?_⟩
  · exact h (natToZF.{u} n) (natToZF_mem_omega n) hn (natToZF.{u} m) (natToZF_mem_omega m)
      (mem_natToZF_iff.mpr hmn)
  · rcases mem_omega_iff.mp hn with ⟨b, rfl⟩
    rcases mem_omega_iff.mp hm with ⟨a, rfl⟩
    exact h a b (mem_natToZF_iff.mp hmn) hpn

/-- Extract `ZFSet.IsFunc` from membership in `ninftySet`. -/
@[constructive_zf]
theorem isFunc_of_mem_ninftySet {p : ZFSet.{u}} (hp : p ∈ ninftySet.{u}) :
    ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} p :=
  (mem_ninftySet_iff.mp hp).1

/-- Antitonicity elimination for `p ∈ ninftySet`. -/
@[constructive_zf]
theorem antitone_of_mem_ninftySet {p m n : ZFSet.{u}} (hp : p ∈ ninftySet.{u})
    (hn : n ∈ ZFSet.omega.{u}) (hpn : ZFSet.pair n oneSet.{u} ∈ p)
    (hm : m ∈ ZFSet.omega.{u}) (hmn : m ∈ n) : ZFSet.pair m oneSet.{u} ∈ p :=
  (mem_ninftySet_iff.mp hp).2 n hn hpn m hm hmn

/-- Upward propagation of `0` along `m ∈ n` for `p ∈ ninftySet`. -/
@[constructive_zf]
theorem pair_zero_of_mem_of_mem_ninftySet {p m n : ZFSet.{u}} (hp : p ∈ ninftySet.{u})
    (hm : m ∈ ZFSet.omega.{u}) (hn : n ∈ ZFSet.omega.{u}) (hmn : m ∈ n)
    (hp0 : ZFSet.pair m zeroSet.{u} ∈ p) : ZFSet.pair n zeroSet.{u} ∈ p := by
  have hpfunc : ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} p := isFunc_of_mem_ninftySet hp
  rcases exists_of_isFunc hpfunc hn with ⟨y, hy, hny⟩
  rcases mem_twoSet_iff.mp hy with rfl | rfl
  · exact hny
  · have hm1 : ZFSet.pair m oneSet.{u} ∈ p := antitone_of_mem_ninftySet hp hn hny hm hmn
    exact False.elim (zeroSet_ne_oneSet (eq_of_pair_mem_isFunc hpfunc hp0 hm1))

/-- The point at infinity `ω ∈ ℕ_∞`, constantly `1` on `ZFSet.omega`. -/
def omegaNinftySet : ZFSet.{u} :=
  ZFSet.pairSep (fun _ y => y = oneSet.{u}) ZFSet.omega.{u} twoSet.{u}

/-- Definitional unfolding lemma for `omegaNinftySet`. -/
@[constructive_zf]
theorem omegaNinftySet_def :
    omegaNinftySet.{u} =
      ZFSet.pairSep (fun _ y => y = oneSet.{u}) ZFSet.omega.{u} twoSet.{u} :=
  rfl

/-- Pair membership characterization for `omegaNinftySet`. -/
@[constructive_zf]
theorem pair_mem_omegaNinftySet_iff {n y : ZFSet.{u}} :
    ZFSet.pair n y ∈ omegaNinftySet.{u} ↔ n ∈ ZFSet.omega.{u} ∧ y = oneSet.{u} := by
  rw [omegaNinftySet_def, mem_pairSep_iff]
  constructor
  · rintro ⟨n', hn', y', _, heq, rfl⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨hn', rfl⟩
  · rintro ⟨hn, rfl⟩
    exact ⟨n, hn, oneSet.{u}, oneSet_mem_twoSet, rfl, rfl⟩

/-- `omegaNinftySet` is a function `ZFSet.omega → twoSet`. -/
@[constructive_zf]
theorem omegaNinftySet_isFunc :
    ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} omegaNinftySet.{u} := by
  rw [omegaNinftySet_def]
  exact isFunc_of_pairSep fun _ _ => ⟨oneSet.{u}, oneSet_mem_twoSet, rfl, fun _ _ hy => hy⟩

/-- `omegaNinftySet` belongs to `ninftySet`. -/
@[constructive_zf]
theorem omegaNinftySet_mem_ninftySet : omegaNinftySet.{u} ∈ ninftySet.{u} := by
  refine mem_ninftySet_iff.mpr ⟨omegaNinftySet_isFunc, fun _ _ _ m hm _ => ?_⟩
  exact pair_mem_omegaNinftySet_iff.mpr ⟨hm, rfl⟩

/-- Characterization of `p = omegaNinftySet` for `p ∈ ninftySet`. -/
@[constructive_zf]
theorem eq_omegaNinftySet_iff {p : ZFSet.{u}} (hp : p ∈ ninftySet.{u}) :
    p = omegaNinftySet.{u} ↔ ∀ n ∈ ZFSet.omega.{u}, ZFSet.pair n oneSet.{u} ∈ p := by
  constructor
  · rintro rfl n hn
    exact pair_mem_omegaNinftySet_iff.mpr ⟨hn, rfl⟩
  · intro hall
    refine ext_of_isFunc_pointwise (isFunc_of_mem_ninftySet hp) omegaNinftySet_isFunc
      fun n hn => ?_
    exact ⟨oneSet.{u}, oneSet_mem_twoSet, hall n hn,
      pair_mem_omegaNinftySet_iff.mpr ⟨hn, rfl⟩⟩

/-- Canonical embedding `n ↦ n̲` of `n ∈ ZFSet.omega` into `ninftySet`, mapping `m ∈ n` to `1`
and `m ∉ n` to `0`. -/
def natToNinftySet (n : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep
    (fun m y => (m ∈ n ∧ y = oneSet.{u}) ∨ (m ∉ n ∧ y = zeroSet.{u}))
    ZFSet.omega.{u} twoSet.{u}

/-- Definitional unfolding lemma for `natToNinftySet`. -/
@[constructive_zf]
theorem natToNinftySet_def (n : ZFSet.{u}) :
    natToNinftySet n =
      ZFSet.pairSep
        (fun m y => (m ∈ n ∧ y = oneSet.{u}) ∨ (m ∉ n ∧ y = zeroSet.{u}))
        ZFSet.omega.{u} twoSet.{u} :=
  rfl

/-- Pair membership characterization for `natToNinftySet n`. -/
@[constructive_zf]
theorem pair_mem_natToNinftySet_iff {n m y : ZFSet.{u}} :
    ZFSet.pair m y ∈ natToNinftySet n ↔
      m ∈ ZFSet.omega.{u} ∧ ((m ∈ n ∧ y = oneSet.{u}) ∨ (m ∉ n ∧ y = zeroSet.{u})) := by
  rw [natToNinftySet_def, mem_pairSep_iff]
  constructor
  · rintro ⟨m', hm', y', _, heq, hrel⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨hm', hrel⟩
  · rintro ⟨hm, ⟨hmn, rfl⟩ | ⟨hmn, rfl⟩⟩
    · exact ⟨m, hm, oneSet.{u}, oneSet_mem_twoSet, rfl, Or.inl ⟨hmn, rfl⟩⟩
    · exact ⟨m, hm, zeroSet.{u}, zeroSet_mem_twoSet, rfl, Or.inr ⟨hmn, rfl⟩⟩

/-- Pair membership characterization for the zero conatural `natToNinftySet ∅`. -/
@[constructive_zf]
theorem pair_mem_natToNinftySet_empty_iff {m y : ZFSet.{u}} :
    ZFSet.pair m y ∈ natToNinftySet ∅ ↔ m ∈ ZFSet.omega.{u} ∧ y = zeroSet.{u} := by
  rw [pair_mem_natToNinftySet_iff]
  constructor
  · rintro ⟨hm, ⟨hmem, _⟩ | ⟨_, rfl⟩⟩
    · exact False.elim (ZFSet.notMem_empty m hmem)
    · exact ⟨hm, rfl⟩
  · rintro ⟨hm, rfl⟩
    exact ⟨hm, Or.inr ⟨ZFSet.notMem_empty m, rfl⟩⟩

/-- For `n ∈ ZFSet.omega`, `natToNinftySet n` is a function `ZFSet.omega → twoSet`. -/
@[constructive_zf]
theorem natToNinftySet_isFunc {n : ZFSet.{u}} (hn : n ∈ ZFSet.omega.{u}) :
    ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} (natToNinftySet n) := by
  rw [natToNinftySet_def]
  refine isFunc_of_pairSep fun m hm => ?_
  rcases omega_mem_or_not_mem hm hn with hmem | hnot
  · refine ⟨oneSet.{u}, oneSet_mem_twoSet, Or.inl ⟨hmem, rfl⟩, ?_⟩
    rintro y _ (⟨_, rfl⟩ | ⟨hnot', _⟩)
    · rfl
    · exact False.elim (hnot' hmem)
  · refine ⟨zeroSet.{u}, zeroSet_mem_twoSet, Or.inr ⟨hnot, rfl⟩, ?_⟩
    rintro y _ (⟨hmem', _⟩ | ⟨_, rfl⟩)
    · exact False.elim (hnot hmem')
    · rfl

/-- For `n ∈ ZFSet.omega`, `natToNinftySet n` belongs to `ninftySet`. -/
@[constructive_zf]
theorem natToNinftySet_mem_ninftySet {n : ZFSet.{u}} (hn : n ∈ ZFSet.omega.{u}) :
    natToNinftySet n ∈ ninftySet.{u} := by
  refine mem_ninftySet_iff.mpr ⟨natToNinftySet_isFunc hn, fun k _ hk1 m hm hmk => ?_⟩
  rcases (pair_mem_natToNinftySet_iff.mp hk1).2 with ⟨hkn, _⟩ | ⟨_, h10⟩
  · exact pair_mem_natToNinftySet_iff.mpr ⟨hm, Or.inl ⟨omega_mem_trans hn hmk hkn, rfl⟩⟩
  · exact False.elim (oneSet_ne_zeroSet h10)

/-- At its own index `n ∈ ZFSet.omega`, `natToNinftySet n` takes value `0`. -/
@[constructive_zf]
theorem pair_natToNinftySet_self {n : ZFSet.{u}} (hn : n ∈ ZFSet.omega.{u}) :
    ZFSet.pair n zeroSet.{u} ∈ natToNinftySet n :=
  pair_mem_natToNinftySet_iff.mpr ⟨hn, Or.inr ⟨ZFSet.mem_irrefl n, rfl⟩⟩

/-- For `m ∈ n`, `natToNinftySet n` takes value `1` at `m`. -/
@[constructive_zf]
theorem pair_natToNinftySet_of_mem {m n : ZFSet.{u}}
    (hm : m ∈ ZFSet.omega.{u}) (hmn : m ∈ n) :
    ZFSet.pair m oneSet.{u} ∈ natToNinftySet n :=
  pair_mem_natToNinftySet_iff.mpr ⟨hm, Or.inl ⟨hmn, rfl⟩⟩

/-- Injectivity of `natToNinftySet` on `ZFSet.omega`. -/
@[constructive_zf]
theorem natToNinftySet_injective_on_omega {m n : ZFSet.{u}}
    (hm : m ∈ ZFSet.omega.{u}) (hn : n ∈ ZFSet.omega.{u})
    (h : natToNinftySet m = natToNinftySet n) : m = n := by
  have hm0 : ZFSet.pair m zeroSet.{u} ∈ natToNinftySet n := by
    rw [← h]
    exact pair_natToNinftySet_self hm
  have hn0 : ZFSet.pair n zeroSet.{u} ∈ natToNinftySet m := by
    rw [h]
    exact pair_natToNinftySet_self hn
  have hmn : m ∉ n := by
    rcases (pair_mem_natToNinftySet_iff.mp hm0).2 with ⟨_, h01⟩ | ⟨hnot, _⟩
    · exact False.elim (zeroSet_ne_oneSet h01)
    · exact hnot
  have hnm : n ∉ m := by
    rcases (pair_mem_natToNinftySet_iff.mp hn0).2 with ⟨_, h01⟩ | ⟨hnot, _⟩
    · exact False.elim (zeroSet_ne_oneSet h01)
    · exact hnot
  rcases omega_trichotomy hm hn with hlt | rfl | hgt
  · exact False.elim (hmn hlt)
  · rfl
  · exact False.elim (hnm hgt)

/-- No finite conatural `natToNinftySet n` equals `omegaNinftySet`. -/
@[constructive_zf]
theorem natToNinftySet_ne_omegaNinftySet {n : ZFSet.{u}} (hn : n ∈ ZFSet.omega.{u}) :
    natToNinftySet n ≠ omegaNinftySet.{u} := by
  intro heq
  have hmem : ZFSet.pair n zeroSet.{u} ∈ omegaNinftySet.{u} := by
    rw [← heq]
    exact pair_natToNinftySet_self hn
  exact zeroSet_ne_oneSet (pair_mem_omegaNinftySet_iff.mp hmem).2

/-- Characterization of `p = natToNinftySet n` for `p ∈ ninftySet` and `n ∈ ZFSet.omega`. -/
@[constructive_zf]
theorem eq_natToNinftySet_iff {p n : ZFSet.{u}}
    (hp : p ∈ ninftySet.{u}) (hn : n ∈ ZFSet.omega.{u}) :
    p = natToNinftySet n ↔
      (∀ m ∈ ZFSet.omega.{u}, m ∈ n → ZFSet.pair m oneSet.{u} ∈ p) ∧
        ZFSet.pair n zeroSet.{u} ∈ p := by
  constructor
  · rintro rfl
    exact ⟨fun m hm hmn => pair_natToNinftySet_of_mem hm hmn, pair_natToNinftySet_self hn⟩
  · rintro ⟨h1, h0⟩
    refine ext_of_isFunc_pointwise (isFunc_of_mem_ninftySet hp) (natToNinftySet_isFunc hn)
      fun m hm => ?_
    rcases omega_trichotomy hm hn with hlt | rfl | hgt
    · exact ⟨oneSet.{u}, oneSet_mem_twoSet, h1 m hm hlt, pair_natToNinftySet_of_mem hm hlt⟩
    · exact ⟨zeroSet.{u}, zeroSet_mem_twoSet, h0, pair_natToNinftySet_self hn⟩
    · have hm0 : ZFSet.pair m zeroSet.{u} ∈ p :=
        pair_zero_of_mem_of_mem_ninftySet hp hn hm hgt h0
      have hnot : m ∉ n := fun hmn => ZFSet.mem_asymm hmn hgt
      exact ⟨zeroSet.{u}, zeroSet_mem_twoSet, hm0,
        pair_mem_natToNinftySet_iff.mpr ⟨hm, Or.inr ⟨hnot, rfl⟩⟩⟩

/-- Pointwise successor operation `S̲` on `ℕ_∞`: sets `S̲(p)(∅) = 1` and
`S̲(p)(insert m m) = p(m)`. -/
def succNinftyMap (p : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep
    (fun n y =>
      (n = ∅ ∧ y = oneSet.{u}) ∨
        (∃ m ∈ ZFSet.omega.{u}, n = insert m m ∧ ZFSet.pair m y ∈ p))
    ZFSet.omega.{u} twoSet.{u}

/-- Definitional unfolding lemma for `succNinftyMap`. -/
@[constructive_zf]
theorem succNinftyMap_def (p : ZFSet.{u}) :
    succNinftyMap p =
      ZFSet.pairSep
        (fun n y =>
          (n = ∅ ∧ y = oneSet.{u}) ∨
            (∃ m ∈ ZFSet.omega.{u}, n = insert m m ∧ ZFSet.pair m y ∈ p))
        ZFSet.omega.{u} twoSet.{u} :=
  rfl

/-- Pair membership characterization for `succNinftyMap p`. -/
@[constructive_zf]
theorem pair_mem_succNinftyMap_iff {p n y : ZFSet.{u}} :
    ZFSet.pair n y ∈ succNinftyMap p ↔
      n ∈ ZFSet.omega.{u} ∧ y ∈ twoSet.{u} ∧
        ((n = ∅ ∧ y = oneSet.{u}) ∨
          (∃ m ∈ ZFSet.omega.{u}, n = insert m m ∧ ZFSet.pair m y ∈ p)) := by
  rw [succNinftyMap_def, mem_pairSep_iff]
  constructor
  · rintro ⟨n', hn', y', hy', heq, hrel⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨hn', hy', hrel⟩
  · rintro ⟨hn, hy, hrel⟩
    exact ⟨n, hn, y, hy, rfl, hrel⟩

/-- For any `p`, `succNinftyMap p` sends `∅` to `1`. -/
@[constructive_zf]
theorem pair_zero_one_mem_succNinftyMap (p : ZFSet.{u}) :
    ZFSet.pair ∅ oneSet.{u} ∈ succNinftyMap p :=
  pair_mem_succNinftyMap_iff.mpr
    ⟨ZFSet.omega_zero, oneSet_mem_twoSet, Or.inl ⟨rfl, rfl⟩⟩

/-- For a function `p : ZFSet.omega → twoSet`, `succNinftyMap p` agrees at `insert m m` with
`p` at `m`. -/
@[constructive_zf]
theorem pair_succ_mem_succNinftyMap_iff {p m y : ZFSet.{u}}
    (hp : ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} p) (hm : m ∈ ZFSet.omega.{u}) :
    ZFSet.pair (insert m m) y ∈ succNinftyMap p ↔ ZFSet.pair m y ∈ p := by
  rw [pair_mem_succNinftyMap_iff]
  constructor
  · rintro ⟨_, _, ⟨h0, _⟩ | ⟨m', _, heq, hmy⟩⟩
    · exact False.elim (insert_self_ne_empty m h0)
    · rw [← insert_self_inj heq] at hmy
      exact hmy
  · intro hmy
    exact ⟨ZFSet.omega_succ hm, (pair_mem_of_isFunc hp hmy).2,
      Or.inr ⟨m, hm, rfl, hmy⟩⟩

/-- For a function `p : ZFSet.omega → twoSet`, `succNinftyMap p` is a function
`ZFSet.omega → twoSet`. -/
@[constructive_zf]
theorem succNinftyMap_isFunc {p : ZFSet.{u}}
    (hp : ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} p) :
    ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} (succNinftyMap p) := by
  rw [succNinftyMap_def]
  refine isFunc_of_pairSep fun n hn => ?_
  rcases omega_cases hn with rfl | ⟨m, hm, rfl⟩
  · refine ⟨oneSet.{u}, oneSet_mem_twoSet, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro y _ (⟨_, rfl⟩ | ⟨m, _, h0, _⟩)
    · rfl
    · exact False.elim (insert_self_ne_empty m h0.symm)
  · rcases exists_of_isFunc hp hm with ⟨y, hy, hmy⟩
    refine ⟨y, hy, Or.inr ⟨m, hm, rfl, hmy⟩, ?_⟩
    rintro y' _ (⟨h0, _⟩ | ⟨m', _, heq, hm'y'⟩)
    · exact False.elim (insert_self_ne_empty m h0)
    · rw [← insert_self_inj heq] at hm'y'
      exact eq_of_pair_mem_isFunc hp hm'y' hmy

/-- If `p ∈ ninftySet`, then `succNinftyMap p ∈ ninftySet`. -/
@[constructive_zf]
theorem succNinftyMap_mem_ninftySet {p : ZFSet.{u}} (hp : p ∈ ninftySet.{u}) :
    succNinftyMap p ∈ ninftySet.{u} := by
  have hpfunc : ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} p := isFunc_of_mem_ninftySet hp
  refine mem_ninftySet_iff.mpr ⟨succNinftyMap_isFunc hpfunc, fun n hn hn1 k hk hkn => ?_⟩
  rcases omega_cases hk with rfl | ⟨k', hk', rfl⟩
  · exact pair_zero_one_mem_succNinftyMap p
  · rcases omega_cases hn with rfl | ⟨m, hm, rfl⟩
    · exact False.elim (ZFSet.notMem_empty (insert k' k') hkn)
    · have hm1 : ZFSet.pair m oneSet.{u} ∈ p :=
        (pair_succ_mem_succNinftyMap_iff hpfunc hm).mp hn1
      have hk'm : k' ∈ m := (insert_mem_insert_iff hk' hm).mp hkn
      have hk'1 : ZFSet.pair k' oneSet.{u} ∈ p :=
        antitone_of_mem_ninftySet hp hm hm1 hk' hk'm
      exact (pair_succ_mem_succNinftyMap_iff hpfunc hk').mpr hk'1

/-- Injectivity of `succNinftyMap` on functions `ZFSet.omega → twoSet`. -/
@[constructive_zf]
theorem succNinftyMap_injective {p q : ZFSet.{u}}
    (hp : ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} p)
    (hq : ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} q)
    (h : succNinftyMap p = succNinftyMap q) : p = q := by
  refine ext_of_isFunc_pointwise hp hq fun m hm => ?_
  rcases exists_of_isFunc hp hm with ⟨y, hy, hmy⟩
  have hs1 : ZFSet.pair (insert m m) y ∈ succNinftyMap p :=
    (pair_succ_mem_succNinftyMap_iff hp hm).mpr hmy
  rw [h] at hs1
  exact ⟨y, hy, hmy, (pair_succ_mem_succNinftyMap_iff hq hm).mp hs1⟩

/-- The ZF function graph `S̲ : ℕ_∞ → ℕ_∞` realizing `succNinftyMap`. -/
def succNinftySet : ZFSet.{u} :=
  ZFSet.pairSep (fun p q => q = succNinftyMap p) ninftySet.{u} ninftySet.{u}

/-- Definitional unfolding lemma for `succNinftySet`. -/
@[constructive_zf]
theorem succNinftySet_def :
    succNinftySet.{u} =
      ZFSet.pairSep (fun p q => q = succNinftyMap p) ninftySet.{u} ninftySet.{u} :=
  rfl

/-- Pair membership characterization for `succNinftySet`. -/
@[constructive_zf]
theorem pair_mem_succNinftySet_iff {p q : ZFSet.{u}} :
    ZFSet.pair p q ∈ succNinftySet.{u} ↔
      p ∈ ninftySet.{u} ∧ q = succNinftyMap p := by
  rw [succNinftySet_def, mem_pairSep_iff]
  constructor
  · rintro ⟨p', hp', q', _, heq, rfl⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨hp', rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, succNinftyMap p, succNinftyMap_mem_ninftySet hp, rfl, rfl⟩

/-- `succNinftySet` is an injective ZF function `ℕ_∞ → ℕ_∞`. -/
@[constructive_zf]
theorem isInjFunc_succNinftySet :
    IsInjFunc ninftySet.{u} ninftySet.{u} succNinftySet.{u} := by
  have hfunc : ZFSet.IsFunc ninftySet.{u} ninftySet.{u} succNinftySet.{u} := by
    rw [succNinftySet_def]
    exact isFunc_of_pairSep fun p hp =>
      ⟨succNinftyMap p, succNinftyMap_mem_ninftySet hp, rfl, fun _ _ hq => hq⟩
  refine isInjFunc_def.mpr ⟨hfunc, fun p₁ hp₁ p₂ hp₂ q h₁ h₂ => ?_⟩
  rcases pair_mem_succNinftySet_iff.mp h₁ with ⟨_, hq₁⟩
  rcases pair_mem_succNinftySet_iff.mp h₂ with ⟨_, hq₂⟩
  exact succNinftyMap_injective (isFunc_of_mem_ninftySet hp₁)
    (isFunc_of_mem_ninftySet hp₂) (hq₁.symm.trans hq₂)

/-- No value of `succNinftyMap` equals `natToNinftySet ∅`. -/
@[constructive_zf]
theorem succNinftyMap_ne_zeroNinftySet (p : ZFSet.{u}) :
    succNinftyMap p ≠ natToNinftySet ∅ := by
  intro heq
  have h01 : ZFSet.pair ∅ oneSet.{u} ∈ natToNinftySet ∅ := by
    rw [← heq]
    exact pair_zero_one_mem_succNinftyMap p
  exact oneSet_ne_zeroSet (pair_mem_natToNinftySet_empty_iff.mp h01).2

/-- Set-pair form: no output of `succNinftySet` equals `natToNinftySet ∅`. -/
@[constructive_zf]
theorem succNinftySet_ne_zeroNinftySet {p q : ZFSet.{u}}
    (hpq : ZFSet.pair p q ∈ succNinftySet.{u}) : q ≠ natToNinftySet ∅ := by
  rw [(pair_mem_succNinftySet_iff.mp hpq).2]
  exact succNinftyMap_ne_zeroNinftySet p

/-! ### Density, selection functional `ε`, and omniscience of `ℕ_∞` -/

/-- Constructive density of `{n̲ | n ∈ ℕ} ∪ {ω}` in `ℕ_∞` for `2`-valued predicates:
if `Q ∈ 2^(ℕ_∞)` sends `ω` and every `n̲` to `1`, then `Q(p) = 1` for all `p ∈ ℕ_∞`. -/
@[constructive_zf]
theorem ninfty_density :
    ∀ Q ∈ ZFSet.funs ninftySet.{u} twoSet.{u},
      ZFSet.pair omegaNinftySet.{u} oneSet.{u} ∈ Q →
        (∀ n ∈ ZFSet.omega.{u}, ZFSet.pair (natToNinftySet n) oneSet.{u} ∈ Q) →
          ∀ p ∈ ninftySet.{u}, ZFSet.pair p oneSet.{u} ∈ Q := by
  intro Q hQ hω hnat p hp
  have hQfunc : ZFSet.IsFunc ninftySet.{u} twoSet.{u} Q := ZFSet.mem_funs.mp hQ
  have hpfunc : ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} p := isFunc_of_mem_ninftySet hp
  rcases exists_of_isFunc hQfunc hp with ⟨y, hy, hQp⟩
  rcases mem_twoSet_iff.mp hy with rfl | rfl
  · refine False.elim ?_
    have hall : ∀ n ∈ ZFSet.omega.{u}, ZFSet.pair n oneSet.{u} ∈ p := by
      refine omega_induction ?_ ?_
      · rcases exists_of_isFunc hpfunc ZFSet.omega_zero with ⟨y₀, hy₀, hp0⟩
        rcases mem_twoSet_iff.mp hy₀ with rfl | rfl
        · have hpeq : p = natToNinftySet ∅ :=
            (eq_natToNinftySet_iff hp ZFSet.omega_zero).mpr
              ⟨fun m _ hm => False.elim (ZFSet.notMem_empty m hm), hp0⟩
          rw [hpeq] at hQp
          exact False.elim (zeroSet_ne_oneSet
            (eq_of_pair_mem_isFunc hQfunc hQp (hnat ∅ ZFSet.omega_zero)))
        · exact hp0
      · intro n hn ih
        rcases exists_of_isFunc hpfunc (ZFSet.omega_succ hn) with ⟨y₁, hy₁, hps⟩
        rcases mem_twoSet_iff.mp hy₁ with rfl | rfl
        · have hprev : ∀ m ∈ ZFSet.omega.{u}, m ∈ insert n n → ZFSet.pair m oneSet.{u} ∈ p := by
            intro m hm hmn
            rcases ZFSet.mem_insert_iff.mp hmn with rfl | hmn'
            · exact ih
            · exact antitone_of_mem_ninftySet hp hn ih hm hmn'
          have hpeq : p = natToNinftySet (insert n n) :=
            (eq_natToNinftySet_iff hp (ZFSet.omega_succ hn)).mpr ⟨hprev, hps⟩
          rw [hpeq] at hQp
          exact False.elim (zeroSet_ne_oneSet
            (eq_of_pair_mem_isFunc hQfunc hQp (hnat (insert n n) (ZFSet.omega_succ hn))))
        · exact hps
    have hpω : p = omegaNinftySet.{u} := (eq_omegaNinftySet_iff hp).mpr hall
    rw [hpω] at hQp
    exact zeroSet_ne_oneSet (eq_of_pair_mem_isFunc hQfunc hQp hω)
  · exact hQp

/-- Pointwise evaluation `ε(Q)` of Escardó's selection functional on `Q : ℕ_∞ → 2`:
`ε(Q)(n) = 1` iff `Q(k̲) = 1` for all `k ≤ n` (`k ∈ insert n n`). -/
def epsMap (Q : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep
    (fun n y =>
      ((∀ k ∈ ZFSet.omega.{u}, k ∈ insert n n →
          ZFSet.pair (natToNinftySet k) oneSet.{u} ∈ Q) ∧ y = oneSet.{u}) ∨
        ((∃ k ∈ ZFSet.omega.{u}, k ∈ insert n n ∧
          ZFSet.pair (natToNinftySet k) zeroSet.{u} ∈ Q) ∧ y = zeroSet.{u}))
    ZFSet.omega.{u} twoSet.{u}

/-- Definitional unfolding lemma for `epsMap`. -/
@[constructive_zf]
theorem epsMap_def (Q : ZFSet.{u}) :
    epsMap Q =
      ZFSet.pairSep
        (fun n y =>
          ((∀ k ∈ ZFSet.omega.{u}, k ∈ insert n n →
              ZFSet.pair (natToNinftySet k) oneSet.{u} ∈ Q) ∧ y = oneSet.{u}) ∨
            ((∃ k ∈ ZFSet.omega.{u}, k ∈ insert n n ∧
              ZFSet.pair (natToNinftySet k) zeroSet.{u} ∈ Q) ∧ y = zeroSet.{u}))
        ZFSet.omega.{u} twoSet.{u} :=
  rfl

/-- Pair membership characterization for `epsMap Q`. -/
@[constructive_zf]
theorem pair_mem_epsMap_iff {Q n y : ZFSet.{u}} :
    ZFSet.pair n y ∈ epsMap Q ↔
      n ∈ ZFSet.omega.{u} ∧
        (((∀ k ∈ ZFSet.omega.{u}, k ∈ insert n n →
            ZFSet.pair (natToNinftySet k) oneSet.{u} ∈ Q) ∧ y = oneSet.{u}) ∨
          ((∃ k ∈ ZFSet.omega.{u}, k ∈ insert n n ∧
            ZFSet.pair (natToNinftySet k) zeroSet.{u} ∈ Q) ∧ y = zeroSet.{u})) := by
  rw [epsMap_def, mem_pairSep_iff]
  constructor
  · rintro ⟨n', hn', y', _, heq, hrel⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨hn', hrel⟩
  · rintro ⟨hn, ⟨h1, rfl⟩ | ⟨h0, rfl⟩⟩
    · exact ⟨n, hn, oneSet.{u}, oneSet_mem_twoSet, rfl, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨n, hn, zeroSet.{u}, zeroSet_mem_twoSet, rfl, Or.inr ⟨h0, rfl⟩⟩

/-- Constructive bounded least-counterexample search up to `n ∈ ZFSet.omega` for
`Q ∈ 2^(ℕ_∞)`. -/
@[constructive_zf]
private theorem exists_first_zero_or_forall_le {Q : ZFSet.{u}}
    (hQ : ZFSet.IsFunc ninftySet.{u} twoSet.{u} Q) :
    ∀ n ∈ ZFSet.omega.{u},
      (∃ m ∈ ZFSet.omega.{u}, m ∈ insert n n ∧
        ZFSet.pair (natToNinftySet m) zeroSet.{u} ∈ Q ∧
        ∀ k ∈ ZFSet.omega.{u}, k ∈ m → ZFSet.pair (natToNinftySet k) oneSet.{u} ∈ Q) ∨
      (∀ k ∈ ZFSet.omega.{u}, k ∈ insert n n →
        ZFSet.pair (natToNinftySet k) oneSet.{u} ∈ Q) := by
  refine omega_induction ?_ ?_
  · rcases exists_of_isFunc hQ (natToNinftySet_mem_ninftySet ZFSet.omega_zero) with
      ⟨y, hy, hQ0⟩
    rcases mem_twoSet_iff.mp hy with rfl | rfl
    · refine Or.inl ⟨∅, ZFSet.omega_zero, ZFSet.mem_insert ∅ ∅, hQ0, fun k _ hk => ?_⟩
      exact False.elim (ZFSet.notMem_empty k hk)
    · refine Or.inr fun k _ hk => ?_
      rcases ZFSet.mem_insert_iff.mp hk with rfl | hk'
      · exact hQ0
      · exact False.elim (ZFSet.notMem_empty k hk')
  · intro n hn ih
    rcases ih with ⟨m, hm, hmn, hm0, hprev⟩ | hall
    · exact Or.inl ⟨m, hm, ZFSet.mem_insert_iff.mpr (Or.inr hmn), hm0, hprev⟩
    · have hsucc := ZFSet.omega_succ hn
      rcases exists_of_isFunc hQ (natToNinftySet_mem_ninftySet hsucc) with ⟨y, hy, hQs⟩
      rcases mem_twoSet_iff.mp hy with rfl | rfl
      · exact Or.inl ⟨insert n n, hsucc, ZFSet.mem_insert _ _, hQs, hall⟩
      · refine Or.inr fun k hk hks => ?_
        rcases ZFSet.mem_insert_iff.mp hks with rfl | hkn
        · exact hQs
        · exact hall k hk hkn

/-- For `Q : ℕ_∞ → 2`, `epsMap Q` is a function `ZFSet.omega → twoSet`. -/
@[constructive_zf]
theorem epsMap_isFunc {Q : ZFSet.{u}}
    (hQ : ZFSet.IsFunc ninftySet.{u} twoSet.{u} Q) :
    ZFSet.IsFunc ZFSet.omega.{u} twoSet.{u} (epsMap Q) := by
  rw [epsMap_def]
  refine isFunc_of_pairSep fun n hn => ?_
  rcases exists_first_zero_or_forall_le hQ n hn with
    ⟨m, _, hmn, hm0, _⟩ | hall
  · refine ⟨zeroSet.{u}, zeroSet_mem_twoSet, Or.inr ⟨⟨m, ?_, hmn, hm0⟩, rfl⟩, ?_⟩
    · exact mem_omega_of_mem_omega (ZFSet.omega_succ hn) hmn
    · rintro y _ (⟨hall', _⟩ | ⟨_, rfl⟩)
      · have hmω : m ∈ ZFSet.omega.{u} := mem_omega_of_mem_omega (ZFSet.omega_succ hn) hmn
        exact False.elim (zeroSet_ne_oneSet (eq_of_pair_mem_isFunc hQ hm0 (hall' m hmω hmn)))
      · rfl
  · refine ⟨oneSet.{u}, oneSet_mem_twoSet, Or.inl ⟨hall, rfl⟩, ?_⟩
    rintro y _ (⟨_, rfl⟩ | ⟨⟨m, hm, hmn, hm0⟩, _⟩)
    · rfl
    · exact False.elim (oneSet_ne_zeroSet (eq_of_pair_mem_isFunc hQ (hall m hm hmn) hm0))

/-- For `Q ∈ 2^(ℕ_∞)`, `epsMap Q` belongs to `ninftySet`. -/
@[constructive_zf]
theorem epsMap_mem_ninftySet {Q : ZFSet.{u}}
    (hQ : ZFSet.IsFunc ninftySet.{u} twoSet.{u} Q) :
    epsMap Q ∈ ninftySet.{u} := by
  refine mem_ninftySet_iff.mpr ⟨epsMap_isFunc hQ, fun n hn hn1 m hm hmn => ?_⟩
  rcases (pair_mem_epsMap_iff.mp hn1).2 with ⟨hall, _⟩ | ⟨_, h10⟩
  · refine pair_mem_epsMap_iff.mpr ⟨hm, Or.inl ⟨fun k hk hkm => ?_, rfl⟩⟩
    exact hall k hk (ZFSet.mem_insert_iff.mpr
      (Or.inr (omega_mem_of_mem_insert_of_mem hn hkm hmn)))
  · exact False.elim (oneSet_ne_zeroSet h10)

/-- The selection functional `ε : 2^(ℕ_∞) → ℕ_∞` realized as a `ZFSet` function graph. -/
def epsFunctional : ZFSet.{u} :=
  ZFSet.pairSep (fun Q p => p = epsMap Q)
    (ZFSet.funs ninftySet.{u} twoSet.{u}) ninftySet.{u}

/-- Definitional unfolding lemma for `epsFunctional`. -/
@[constructive_zf]
theorem epsFunctional_def :
    epsFunctional.{u} =
      ZFSet.pairSep (fun Q p => p = epsMap Q)
        (ZFSet.funs ninftySet.{u} twoSet.{u}) ninftySet.{u} :=
  rfl

/-- Pair membership characterization for `epsFunctional`. -/
@[constructive_zf]
theorem pair_mem_epsFunctional_iff {Q p : ZFSet.{u}} :
    ZFSet.pair Q p ∈ epsFunctional.{u} ↔
      Q ∈ ZFSet.funs ninftySet.{u} twoSet.{u} ∧ p = epsMap Q := by
  rw [epsFunctional_def, mem_pairSep_iff]
  constructor
  · rintro ⟨Q', hQ', p', _, heq, rfl⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨hQ', rfl⟩
  · rintro ⟨hQ, rfl⟩
    exact ⟨Q, hQ, epsMap Q, epsMap_mem_ninftySet (ZFSet.mem_funs.mp hQ), rfl, rfl⟩

/-- `epsFunctional` is a ZF function `2^(ℕ_∞) → ℕ_∞`. -/
@[constructive_zf]
theorem epsFunctional_isFunc :
    ZFSet.IsFunc (ZFSet.funs ninftySet.{u} twoSet.{u}) ninftySet.{u} epsFunctional.{u} := by
  rw [epsFunctional_def]
  exact isFunc_of_pairSep fun Q hQ =>
    ⟨epsMap Q, epsMap_mem_ninftySet (ZFSet.mem_funs.mp hQ), rfl, fun _ _ hp => hp⟩

/-- Selection specification for `epsMap`: if `Q(ε(Q)) = 1`, then `Q(p) = 1` for all
`p ∈ ℕ_∞`. -/
@[constructive_zf]
theorem epsFunctional_spec :
    ∀ Q ∈ ZFSet.funs ninftySet.{u} twoSet.{u},
      ZFSet.pair (epsMap Q) oneSet.{u} ∈ Q →
        ∀ p ∈ ninftySet.{u}, ZFSet.pair p oneSet.{u} ∈ Q := by
  intro Q hQ hQeps
  have hQfunc : ZFSet.IsFunc ninftySet.{u} twoSet.{u} Q := ZFSet.mem_funs.mp hQ
  have heps_ninfty : epsMap Q ∈ ninftySet.{u} := epsMap_mem_ninftySet hQfunc
  have hall_le : ∀ n ∈ ZFSet.omega.{u}, ∀ k ∈ ZFSet.omega.{u}, k ∈ insert n n →
      ZFSet.pair (natToNinftySet k) oneSet.{u} ∈ Q := by
    intro n hn
    rcases exists_first_zero_or_forall_le hQfunc n hn with
      ⟨m, hm, _, hm0, hprev⟩ | hall
    · have heps_eq : epsMap Q = natToNinftySet m := by
        refine (eq_natToNinftySet_iff heps_ninfty hm).mpr ⟨fun k hk hkm => ?_, ?_⟩
        · refine pair_mem_epsMap_iff.mpr ⟨hk, Or.inl ⟨fun j hj hjk => ?_, rfl⟩⟩
          exact hprev j hj (omega_mem_of_mem_insert_of_mem hm hjk hkm)
        · exact pair_mem_epsMap_iff.mpr ⟨hm, Or.inr ⟨⟨m, hm, ZFSet.mem_insert m m, hm0⟩, rfl⟩⟩
      rw [heps_eq] at hQeps
      exact False.elim (zeroSet_ne_oneSet (eq_of_pair_mem_isFunc hQfunc hm0 hQeps))
    · exact hall
  have hnat : ∀ n ∈ ZFSet.omega.{u}, ZFSet.pair (natToNinftySet n) oneSet.{u} ∈ Q :=
    fun n hn => hall_le n hn n hn (ZFSet.mem_insert n n)
  have heps_ω : epsMap Q = omegaNinftySet.{u} := by
    refine (eq_omegaNinftySet_iff heps_ninfty).mpr fun n hn => ?_
    exact pair_mem_epsMap_iff.mpr ⟨hn, Or.inl ⟨hall_le n hn, rfl⟩⟩
  rw [heps_ω] at hQeps
  exact ninfty_density Q hQ hQeps hnat

/-- Set-pair form of `epsFunctional_spec`. -/
@[constructive_zf]
theorem epsFunctional_spec_pair :
    ∀ Q ∈ ZFSet.funs ninftySet.{u} twoSet.{u},
      ∀ q, ZFSet.pair Q q ∈ epsFunctional.{u} →
        ZFSet.pair q oneSet.{u} ∈ Q →
          ∀ p ∈ ninftySet.{u}, ZFSet.pair p oneSet.{u} ∈ Q := by
  intro Q hQ q hQq hq1
  rw [(pair_mem_epsFunctional_iff.mp hQq).2] at hq1
  exact epsFunctional_spec Q hQ hq1

/-- The set `ℕ_∞` is omniscient. -/
@[constructive_zf]
theorem isOmniscientSet_ninftySet : IsOmniscientSet ninftySet.{u} := by
  intro Q hQ
  have hQfunc : ZFSet.IsFunc ninftySet.{u} twoSet.{u} Q := ZFSet.mem_funs.mp hQ
  have heps : epsMap Q ∈ ninftySet.{u} := epsMap_mem_ninftySet hQfunc
  rcases exists_of_isFunc hQfunc heps with ⟨y, hy, hQeps⟩
  rcases mem_twoSet_iff.mp hy with rfl | rfl
  · exact Or.inl ⟨epsMap Q, heps, hQeps⟩
  · exact Or.inr (epsFunctional_spec Q hQ hQeps)

/-! ### Main Theorem: Cantor–Bernstein implies Excluded Middle -/

/-- Canonical injection `ℕ_∞ → A + ℕ_∞` sending `x ↦ inr x`. -/
@[constructive_zf]
def ninftyToSumNinfty (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun x y => y = inrSet x) ninftySet.{u} (sumSet A ninftySet.{u})

/-- Unfolding lemma for `ninftyToSumNinfty`. -/
@[constructive_zf]
theorem ninftyToSumNinfty_def (A : ZFSet.{u}) :
    ninftyToSumNinfty A =
      ZFSet.pairSep (fun x y => y = inrSet x) ninftySet.{u} (sumSet A ninftySet.{u}) :=
  rfl

/-- Pair membership characterization for `ninftyToSumNinfty A`. -/
@[constructive_zf]
theorem pair_mem_ninftyToSumNinfty_iff {A x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ ninftyToSumNinfty A ↔ x ∈ ninftySet.{u} ∧ y = inrSet x := by
  rw [ninftyToSumNinfty_def, mem_pairSep_iff]
  constructor
  · rintro ⟨x', hx', y', _, heq, rfl⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, hy⟩
    exact ⟨hx', hy⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, inrSet x, inrSet_mem_sumSet.mpr hx, rfl, rfl⟩

/-- `ninftyToSumNinfty A` is an injective ZF function `ℕ_∞ → A + ℕ_∞`. -/
@[constructive_zf]
theorem isInjFunc_ninftyToSumNinfty (A : ZFSet.{u}) :
    IsInjFunc ninftySet.{u} (sumSet A ninftySet.{u}) (ninftyToSumNinfty A) := by
  have hfunc : ZFSet.IsFunc ninftySet.{u} (sumSet A ninftySet.{u}) (ninftyToSumNinfty A) := by
    rw [ninftyToSumNinfty_def]
    exact isFunc_of_pairSep fun x hx =>
      ⟨inrSet x, inrSet_mem_sumSet.mpr hx, rfl, fun _ _ hy => hy⟩
  refine isInjFunc_def.mpr ⟨hfunc, fun x₁ _ x₂ _ y h₁ h₂ => ?_⟩
  have hy₁ : y = inrSet x₁ := (pair_mem_ninftyToSumNinfty_iff.mp h₁).2
  have hy₂ : y = inrSet x₂ := (pair_mem_ninftyToSumNinfty_iff.mp h₂).2
  exact inrSet_inj.mp (hy₁.symm.trans hy₂)

/-- Canonical map `A + ℕ_∞ → ℕ_∞` sending `inl a ↦ 0̲` for `a ∈ A` and `inr x ↦ S̲(x)`. -/
@[constructive_zf]
def sumNinftyToNinfty (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep
    (fun y z =>
      (∃ a ∈ A, y = inlSet a ∧ z = natToNinftySet ∅) ∨
        (∃ x ∈ ninftySet.{u}, y = inrSet x ∧ z = succNinftyMap x))
    (sumSet A ninftySet.{u}) ninftySet.{u}

/-- Unfolding lemma for `sumNinftyToNinfty`. -/
@[constructive_zf]
theorem sumNinftyToNinfty_def (A : ZFSet.{u}) :
    sumNinftyToNinfty A =
      ZFSet.pairSep
        (fun y z =>
          (∃ a ∈ A, y = inlSet a ∧ z = natToNinftySet ∅) ∨
            (∃ x ∈ ninftySet.{u}, y = inrSet x ∧ z = succNinftyMap x))
        (sumSet A ninftySet.{u}) ninftySet.{u} :=
  rfl

/-- Pair membership characterization for `sumNinftyToNinfty A`. -/
@[constructive_zf]
theorem pair_mem_sumNinftyToNinfty_iff {A y z : ZFSet.{u}} :
    ZFSet.pair y z ∈ sumNinftyToNinfty A ↔
      (∃ a ∈ A, y = inlSet a ∧ z = natToNinftySet ∅) ∨
        (∃ x ∈ ninftySet.{u}, y = inrSet x ∧ z = succNinftyMap x) := by
  rw [sumNinftyToNinfty_def, mem_pairSep_iff]
  constructor
  · rintro ⟨y', _, z', _, heq, hrel⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact hrel
  · rintro (⟨a, ha, rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩)
    · exact ⟨inlSet a, inlSet_mem_sumSet.mpr ha, natToNinftySet ∅,
        natToNinftySet_mem_ninftySet ZFSet.omega_zero, rfl, Or.inl ⟨a, ha, rfl, rfl⟩⟩
    · exact ⟨inrSet x, inrSet_mem_sumSet.mpr hx, succNinftyMap x,
        succNinftyMap_mem_ninftySet hx, rfl, Or.inr ⟨x, hx, rfl, rfl⟩⟩

/-- For `A ⊆ 1`, `sumNinftyToNinfty A` is an injective ZF function `A + ℕ_∞ → ℕ_∞`. -/
@[constructive_zf]
theorem isInjFunc_sumNinftyToNinfty (A : ZFSet.{u}) (hA : A ⊆ oneSet.{u}) :
    IsInjFunc (sumSet A ninftySet.{u}) ninftySet.{u} (sumNinftyToNinfty A) := by
  have hfunc : ZFSet.IsFunc (sumSet A ninftySet.{u}) ninftySet.{u} (sumNinftyToNinfty A) := by
    rw [sumNinftyToNinfty_def]
    refine isFunc_of_pairSep fun y hy => ?_
    rcases mem_sumSet_iff.mp hy with ⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩
    · refine ⟨natToNinftySet ∅, natToNinftySet_mem_ninftySet ZFSet.omega_zero,
        Or.inl ⟨a, ha, rfl, rfl⟩, ?_⟩
      rintro z _ (⟨_, _, _, rfl⟩ | ⟨x, _, hne, _⟩)
      · rfl
      · exact False.elim (inlSet_ne_inrSet a x hne)
    · refine ⟨succNinftyMap x, succNinftyMap_mem_ninftySet hx, Or.inr ⟨x, hx, rfl, rfl⟩, ?_⟩
      rintro z _ (⟨a, _, hne, _⟩ | ⟨x', _, heq, rfl⟩)
      · exact False.elim (inrSet_ne_inlSet x a hne)
      · rw [inrSet_inj.mp heq]
  refine isInjFunc_def.mpr ⟨hfunc, fun y₁ _ y₂ _ z h₁ h₂ => ?_⟩
  rcases pair_mem_sumNinftyToNinfty_iff.mp h₁ with
      ⟨a₁, ha₁, rfl, rfl⟩ | ⟨x₁, hx₁, rfl, rfl⟩ <;>
    rcases pair_mem_sumNinftyToNinfty_iff.mp h₂ with
      ⟨a₂, ha₂, rfl, hz⟩ | ⟨x₂, hx₂, rfl, hz⟩
  · rw [mem_oneSet_iff.mp (hA ha₁), mem_oneSet_iff.mp (hA ha₂)]
  · exact False.elim (succNinftyMap_ne_zeroNinftySet x₂ hz.symm)
  · exact False.elim (succNinftyMap_ne_zeroNinftySet x₁ hz)
  · rw [succNinftyMap_injective (isFunc_of_mem_ninftySet hx₁)
      (isFunc_of_mem_ninftySet hx₂) hz]

/-- Cantor–Bernstein implies internal ZF excluded middle. -/
@[constructive_zf]
theorem excludedMiddleZF_of_cantorBernstein :
    CantorBernstein.{u} → excludedMiddleZF.{u} := by
  intro hcb
  refine excludedMiddleZF_iff_forall_prop.mpr fun P => ?_
  let A : ZFSet.{u} := propSubsingleton.{u} P
  have hA : A ⊆ oneSet.{u} := propSubsingleton_subset_oneSet P
  rcases hcb ninftySet.{u} (sumSet A ninftySet.{u})
      (ninftyToSumNinfty A) (sumNinftyToNinfty A)
      (isInjFunc_ninftyToSumNinfty A) (isInjFunc_sumNinftyToNinfty A hA) with ⟨_, hbij⟩
  rcases nonempty_or_eq_empty_of_isSurjFunc_sumSet
      isOmniscientSet_ninftySet hbij.isSurjFunc with hne | hempty
  · exact Or.inl (propSubsingleton_nonempty_iff.mp hne)
  · exact Or.inr (propSubsingleton_eq_zeroSet_iff.mp hempty)

/-- Cantor–Bernstein implies `∀ P : Prop, P ∨ ¬ P`. -/
@[constructive_zf]
theorem forall_prop_or_not_of_cantorBernstein :
    CantorBernstein.{u} → ∀ P : Prop, P ∨ ¬ P :=
  fun hcb => excludedMiddleZF_iff_forall_prop.mp (excludedMiddleZF_of_cantorBernstein hcb)

end Papers.arxiv_1904_09193

end
