module

public import PaperLib.GroupTheory.Finite.LeinsterGroup
public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Sylow

/-!
# Section 3 (Base): Squarefree-Order Sublattice Helpers and Lemma 3.1 (`arXiv:1911.04829`)

Shared normal-sublattice, cyclic complement, and commutator-quotient infrastructure for groups of
squarefree order, together with Lemma 3.1 (`\label{51}`, repaired with `[Nontrivial H]`) and its
`Unit` counterexample, from Section 3 of Sekhar Jyoti Baishya, *On Leinster groups of order $pqrs$*
(`arXiv:1911.04829v1`, `CC0 1.0`), using standard Lean axioms only.

## Main declarations

* `Papers.arxiv_1911_04829.lem_51`: non-Leinster criterion for $H \times C_{2p}$
  (`[Nontrivial H]`).
* `Papers.arxiv_1911_04829.lem_51_counterexample`: witness showing `[Nontrivial H]` is essential.
-/

public section

namespace Papers.arxiv_1911_04829

private abbrev NLat (G : Type*) [Group G] := Subgroup.normalSublattice G

section Helpers
open Subgroup

private lemma prime_coprime_lt {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) :
    a.Coprime b := (Nat.coprime_primes ha hb).mpr hab.ne

private lemma squarefree_two_primes {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) :
    Squarefree (a * b) :=
  (Nat.squarefree_mul (prime_coprime_lt ha hb hab)).mpr ⟨ha.squarefree, hb.squarefree⟩

/-- Finiteness of the normal sublattice of a finite group. -/
lemma finite_normalSublattice (G : Type*) [Group G] [Finite G] :
    Finite (Subgroup.normalSublattice G) :=
  let _ : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  Subtype.finite

private lemma card_nlat_bot {G : Type*} [Group G] : Nat.card ((⊥ : NLat G) : Subgroup G) = 1 :=
  card_bot

private lemma card_nlat_top {G : Type*} [Group G] :
    Nat.card ((⊤ : NLat G) : Subgroup G) = Nat.card G := card_top

private lemma orderOf_generator {C : Type*} [Group C] {g : C}
    (hg : ∀ x : C, x ∈ zpowers g) : orderOf g = Nat.card C := by
  rw [← Nat.card_zpowers, (eq_top_iff' _).mpr hg, card_top]

private lemma disjoint_of_coprime_card {G : Type*} [Group G] {A B : Subgroup G}
    (hcop : (Nat.card A).Coprime (Nat.card B)) : Disjoint A B :=
  disjoint_iff.mpr (eq_bot_of_card_eq _ (Nat.dvd_one.mp (hcop.gcd_eq_one ▸
    Nat.dvd_gcd (card_dvd_of_le inf_le_left) (card_dvd_of_le inf_le_right))))

private lemma isMulCommutative_of_prime_card {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p) : IsMulCommutative G :=
  (@isCyclic_of_prime_card _ _ _ ⟨hp⟩ hcard).isMulCommutative

/-- A normal subgroup of prime index contains `[G, G]`. -/
lemma commutator_le_of_prime_index {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hp : N.index.Prime) : _root_.commutator G ≤ N := by
  have _ := isMulCommutative_of_prime_card hp (index_eq_card N).symm
  exact Normal.quotient_commutative_iff_commutator_le.mp inferInstance

/-- In a squarefree-order group, normal subgroups are uniquely determined by their order. -/
lemma normalSublattice_ext_of_card_eq {G : Type*} [Group G] [Finite G]
    (hsq : Squarefree (Nat.card G)) {A B : Subgroup.normalSublattice G}
    (h : Nat.card (A : Subgroup G) = Nat.card (B : Subgroup G)) : A = B :=
  have _ := mem_normalSublattice_iff.mp A.2; have _ := mem_normalSublattice_iff.mp B.2
  Subtype.ext (eq_of_normal_of_card_eq_of_squarefree hsq h)

/-- Distinct normal subgroups in a squarefree-order group have distinct orders. -/
lemma card_normalSublattice_ne {G : Type*} [Group G] [Finite G]
    (hsq : Squarefree (Nat.card G)) {A B : Subgroup.normalSublattice G} (hne : A ≠ B) :
    Nat.card (A : Subgroup G) ≠ Nat.card (B : Subgroup G) :=
  fun h ↦ hne (normalSublattice_ext_of_card_eq hsq h)

/-- Injectivity of `Nat.card` on normal subgroups of a squarefree-order group. -/
lemma injOn_card_normalSublattice {G : Type*} [Group G] [Finite G]
    (hsq : Squarefree (Nat.card G)) (S : Set (Subgroup.normalSublattice G)) :
    Set.InjOn (fun N : Subgroup.normalSublattice G ↦ Nat.card (N : Subgroup G)) S :=
  fun _ _ _ _ h ↦ normalSublattice_ext_of_card_eq hsq h

/-- Injectivity of `Subgroup.index` on normal subgroups of a squarefree-order group. -/
lemma injOn_index_normalSublattice {G : Type*} [Group G] [Finite G]
    (hsq : Squarefree (Nat.card G)) (S : Set (Subgroup.normalSublattice G)) :
    Set.InjOn (fun N : Subgroup.normalSublattice G ↦ (N : Subgroup G).index) S := fun A _ B _ h ↦
  normalSublattice_ext_of_card_eq hsq (Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero index_ne_zero_of_finite)
    (by dsimp only at h; rw [card_mul_index, h, card_mul_index]))

/-- A normal subgroup of order `> 1` is non-bottom. -/
lemma normalSublattice_ne_bot_of_one_lt_card {G : Type*} [Group G] {N : Subgroup.normalSublattice G}
    (h : 1 < Nat.card (N : Subgroup G)) : N ≠ ⊥ := fun e ↦ by rw [e, card_nlat_bot] at h; omega

/-- A normal subgroup of order `< |G|` is proper. -/
lemma normalSublattice_ne_top_of_card_lt {G : Type*} [Group G]
    {N : Subgroup.normalSublattice G} (h : Nat.card (N : Subgroup G) < Nat.card G) : N ≠ ⊤ :=
  fun e ↦ by rw [e, card_nlat_top] at h; omega

/-- In a nontrivial finite group, `⊥ ≠ ⊤` in the normal sublattice. -/
lemma normalSublattice_bot_ne_top {G : Type*} [Group G]
    (h : 1 < Nat.card G) : (⊥ : Subgroup.normalSublattice G) ≠ ⊤ :=
  normalSublattice_ne_top_of_card_lt (by rw [card_nlat_bot]; exact h)

/-- Join of two distinct prime-order normal subgroups in a squarefree group has product order. -/
lemma card_sup_normalSublattice_of_prime {G : Type*} [Group G] [Finite G]
    (hsq : Squarefree (Nat.card G)) {A B : Subgroup.normalSublattice G}
    (hAp : (Nat.card (A : Subgroup G)).Prime) (hBp : (Nat.card (B : Subgroup G)).Prime)
    (hAB : A ≠ B) :
    Nat.card ((A ⊔ B : Subgroup.normalSublattice G) : Subgroup G) =
      Nat.card (A : Subgroup G) * Nat.card (B : Subgroup G) := by
  have _ := mem_normalSublattice_iff.mp A.2; have _ := mem_normalSublattice_iff.mp B.2
  change Nat.card ↥((A : Subgroup G) ⊔ B) = _
  rw [card_sup_eq_lcm_of_squarefree hsq,
    ((Nat.coprime_primes hAp hBp).mpr (card_normalSublattice_ne hsq hAB)).lcm_eq_mul]

/-- Three pairwise distinct members of a `Finset` imply `3 ≤ S.card`. -/
lemma three_le_card_of_mem {α : Type*} {S : Finset α} {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : 3 ≤ S.card := by
  classical
  exact (by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] :
      ({a, b, c} : Finset α).card = 3) ▸
    Finset.card_le_card (by simp [Finset.insert_subset_iff, ha, hb, hc])

/-- Cardinality and order-sum decomposition across `Finset.univ \ S` and `S`. -/
lemma sdiff_card_sum_of_subset (G : Type*) [Group G] [Finite G]
    [Fintype (Subgroup.normalSublattice G)] [DecidableEq (Subgroup.normalSublattice G)]
    (S : Finset (Subgroup.normalSublattice G)) :
    (Finset.univ \ S).card + S.card = Group.normalSubgroupCount G ∧
      (∑ N ∈ Finset.univ \ S, Nat.card (N : Subgroup G)) +
        (∑ N ∈ S, Nat.card (N : Subgroup G)) = Group.normalSubgroupOrderSum G :=
  ⟨by rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ,
        ← Nat.card_eq_fintype_card, Group.normalSubgroupCount_def],
   by rw [Finset.sum_sdiff (Finset.subset_univ S), Group.normalSubgroupOrderSum_eq_sum]⟩

/-- Splitting out `{⊥, ⊤, M₁, M₂}` when `τ(G) = 8`. -/
lemma sdiff_four_of_S4 (G : Type*) [Group G] [Finite G]
    [Fintype (Subgroup.normalSublattice G)] [DecidableEq (Subgroup.normalSublattice G)]
    (hcount : Group.normalSubgroupCount G = 8) {M₁ M₂ : Subgroup.normalSublattice G}
    (h12 : M₁ ≠ M₂) (h1b : M₁ ≠ ⊥) (h1t : M₁ ≠ ⊤) (h2b : M₂ ≠ ⊥) (h2t : M₂ ≠ ⊤)
    (hbt : (⊥ : Subgroup.normalSublattice G) ≠ ⊤) :
    (Finset.univ \ ({⊥, ⊤, M₁, M₂} : Finset (Subgroup.normalSublattice G))).card = 4 ∧
      (∑ N ∈ Finset.univ \ ({⊥, ⊤, M₁, M₂} : Finset (Subgroup.normalSublattice G)),
        Nat.card (N : Subgroup G)) +
        (1 + Nat.card G + Nat.card (M₁ : Subgroup G) + Nat.card (M₂ : Subgroup G)) =
        Group.normalSubgroupOrderSum G := by
  have h1 : (⊥ : NLat G) ∉ ({⊤, M₁, M₂} : Finset _) := by simp [hbt, h1b.symm, h2b.symm]
  have h2 : (⊤ : NLat G) ∉ ({M₁, M₂} : Finset _) := by simp [h1t.symm, h2t.symm]
  obtain ⟨hc, hs⟩ := sdiff_card_sum_of_subset G ({⊥, ⊤, M₁, M₂} : Finset (NLat G))
  simp only [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_pair h12, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h12,
    card_nlat_bot, card_nlat_top, hcount] at hc hs
  exact ⟨by omega, by linarith only [hs]⟩

/-- At most one normal subgroup in a squarefree group has a given index `k`. -/
lemma card_filter_index_eq_le_one {G : Type*} [Group G] [Finite G]
    (hsq : Squarefree (Nat.card G)) (S : Finset (Subgroup.normalSublattice G)) (k : ℕ) :
    (S.filter fun N : Subgroup.normalSublattice G ↦ (N : Subgroup G).index = k).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ hA _ hB ↦ injOn_index_normalSublattice hsq _ hA hB
    ((Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hB).2.symm)

private lemma two_primes_minFac {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) :
    (a * b).minFac = a := by
  have hm := Nat.minFac_prime (by nlinarith only [ha.two_le, hb.two_le] : a * b ≠ 1)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd _) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hm ha).mp h
  · have := (Nat.prime_dvd_prime_iff_eq hm hb).mp h
    have := Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b); omega

/-- Normal complement of the smallest prime divisor in a squarefree group. -/
lemma exists_normal_complement_of_minFac {H : Type*} [Group H] [Finite H]
    (hsq : Squarefree (Nat.card H)) {a : ℕ} (ha : a.Prime) (hmin : (Nat.card H).minFac = a) :
    ∃ N : Subgroup H, N.Normal ∧ a * Nat.card N = Nat.card H := by
  have : Fact a.Prime := ⟨ha⟩; obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow a H))
  have hP : Nat.card P = a := by
    rw [P.card_eq_multiplicity, le_antisymm
      ((Nat.squarefree_iff_factorization_le_one Nat.card_pos.ne').mp hsq a)
      (ha.factorization_pos_of_dvd Nat.card_pos.ne' (hmin ▸ Nat.minFac_dvd _)), pow_one]
  obtain ⟨N, hNn, hNc⟩ :=
    Group.exists_normal_complement_of_isCyclic_sylow_minFac hmin P (isCyclic_of_prime_card hP)
  exact ⟨N, hNn, by have h1 := hNc.card_mul_card; rwa [hP, mul_comm _ a] at h1⟩

/-- The join of two disjoint commutative normal subgroups is commutative. -/
lemma isMulCommutative_sup_of_normal_disjoint {G : Type*} [Group G] {M N : Subgroup G}
    [M.Normal] [N.Normal] (hdisj : Disjoint M N) [IsMulCommutative M] [IsMulCommutative N] :
    IsMulCommutative ↥(M ⊔ N) := by
  have hc : ∀ m ∈ M, ∀ n ∈ N, m * n = n * m := fun m hm n hn ↦
    commutatorElement_eq_one_iff_mul_comm.mp
      (mem_bot.mp (commutator_eq_bot_of_disjoint hdisj ▸ commutator_mem_commutator hm hn))
  refine ⟨⟨fun ⟨_, g1⟩ ⟨_, g2⟩ ↦ Subtype.ext ?_⟩⟩
  obtain ⟨m₁, hm1, n₁, hn1, rfl⟩ := mem_sup_of_normal_left.mp g1
  obtain ⟨m₂, hm2, n₂, hn2, rfl⟩ := mem_sup_of_normal_left.mp g2
  have hm := congrArg Subtype.val (mul_comm' (⟨m₁, hm1⟩ : M) ⟨m₂, hm2⟩)
  have hn := congrArg Subtype.val (mul_comm' (⟨n₁, hn1⟩ : N) ⟨n₂, hn2⟩)
  simp only [coe_mul] at hm hn ⊢
  rw [mul_assoc, ← mul_assoc n₁, ← hc m₂ hm2 n₁ hn1, mul_assoc m₂, ← mul_assoc m₁, hm, hn,
    mul_assoc m₂, ← mul_assoc m₁, hc m₁ hm1 n₂ hn2, mul_assoc n₂, ← mul_assoc m₂]

private lemma isSimpleGroup_of_prime_card {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p) : IsSimpleGroup G :=
  have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt)
  ⟨fun N _ ↦ ((Nat.dvd_prime hp).mp (hcard ▸ card_subgroup_dvd_card N)).imp
    (eq_bot_of_card_eq N) (fun h ↦ eq_top_of_card_eq N (h.trans hcard.symm))⟩

private lemma normalSubgroupOrderSum_of_prime_card {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p) : Group.normalSubgroupOrderSum G = 1 + p := by
  classical
  have := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  have huniv : (Finset.univ : Finset (NLat G)) = {⊥, ⊤} := (Finset.eq_univ_iff_forall.mpr fun N ↦
    by have _ := mem_normalSublattice_iff.mp N.2
       simpa using ((isSimpleGroup_of_prime_card hp hcard).eq_bot_or_eq_top_of_normal
         (N : Subgroup G)).imp Subtype.ext Subtype.ext).symm
  rw [Group.normalSubgroupOrderSum_eq_sum, huniv,
    Finset.sum_pair (normalSublattice_bot_ne_top (G := G) (hcard ▸ hp.one_lt)),
    card_nlat_bot, card_nlat_top, hcard]

/-- Splitting a finite cyclic group of order `m * n` (`m.Coprime n`) into normal complements. -/
lemma isComplement'_of_cyclic_mul_coprime {C : Type*} [Group C] [Finite C]
    (hcyc : IsCyclic C) {m n : ℕ} (hcop : m.Coprime n) (hcard : Nat.card C = m * n) :
    ∃ A B : Subgroup C, A.Normal ∧ B.Normal ∧ A.IsComplement' B ∧
      Nat.card A = m ∧ Nat.card B = n := by
  have := hcyc.isMulCommutative; have hpos : 0 < m * n := hcard ▸ Nat.card_pos
  obtain ⟨g, hg⟩ := hcyc.exists_generator; have hord := hcard ▸ orderOf_generator hg
  have mk : ∀ k d, k * d = m * n → Nat.card (zpowers (g ^ d)) = k := fun k d hkd ↦ by
    rw [Nat.card_zpowers, orderOf_pow, hord, ← hkd, Nat.gcd_eq_right (dvd_mul_left d k),
      Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (hkd.symm ▸ hpos))]
  have hA := mk m n rfl; have hB := mk n m (mul_comm n m)
  exact ⟨_, _, normal_of_isMulCommutative _, normal_of_isMulCommutative _,
    isComplement'_of_card_mul_and_disjoint (by rw [hA, hB, hcard])
      (disjoint_of_coprime_card (by rw [hA, hB]; exact hcop)), hA, hB⟩

/-- Normal-subgroup order sum of a cyclic group of order `a * b` (`a ≠ b` primes). -/
lemma normalSubgroupOrderSum_of_cyclic_two_primes {C : Type*} [Group C] [Finite C]
    (hcyc : IsCyclic C) {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (hcard : Nat.card C = a * b) : Group.normalSubgroupOrderSum C = (1 + a) * (1 + b) := by
  have hcop := (Nat.coprime_primes ha hb).mpr hab
  obtain ⟨_, _, _, _, hcomp, hA, hB⟩ := isComplement'_of_cyclic_mul_coprime hcyc hcop hcard
  rw [Group.normalSubgroupOrderSum_eq_mul_of_normal_isComplement hcomp (by rwa [hA, hB]),
    normalSubgroupOrderSum_of_prime_card ha hA, normalSubgroupOrderSum_of_prime_card hb hB]

/-- A cyclic group of order `a * b * c` (three distinct primes) has `8` normal subgroups. -/
lemma normalSubgroupCount_of_cyclic_three_primes {C : Type*} [Group C] [Finite C]
    (hcyc : IsCyclic C) {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcard : Nat.card C = a * b * c) :
    Group.normalSubgroupCount C = 8 := by
  have hcop1 := (Nat.coprime_primes ha hb).mpr hab
  have hcop2 := ((Nat.coprime_primes ha hc).mpr hac).mul_left ((Nat.coprime_primes hb hc).mpr hbc)
  obtain ⟨A, B, _, _, hc1, hA, hB⟩ := isComplement'_of_cyclic_mul_coprime hcyc hcop2 hcard
  obtain ⟨U, V, _, _, hc2, hU, hV⟩ :=
    isComplement'_of_cyclic_mul_coprime (inferInstance : IsCyclic A) hcop1 hA
  rw [Group.normalSubgroupCount_eq_mul_of_normal_isComplement hc1 (by rwa [hA, hB]),
    Group.normalSubgroupCount_eq_mul_of_normal_isComplement hc2 (by rwa [hU, hV]),
    (Group.normalSubgroupCount_eq_two_iff_isSimpleGroup _).mpr
      (isSimpleGroup_of_prime_card ha hU),
    (Group.normalSubgroupCount_eq_two_iff_isSimpleGroup _).mpr
      (isSimpleGroup_of_prime_card hb hV),
    (Group.normalSubgroupCount_eq_two_iff_isSimpleGroup _).mpr
      (isSimpleGroup_of_prime_card hc hB)]

/-- A nontrivial normal subgroup `N` yields `τ(G ⧸ N) + 1 ≤ τ(G)`. -/
lemma normalSubgroupCount_add_one_le_of_normal_ne_bot {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    Group.normalSubgroupCount (G ⧸ N) + 1 ≤ Group.normalSubgroupCount G := by
  classical
  have _ := finite_normalSublattice G; have _ := finite_normalSublattice (G ⧸ N)
  have _ := Fintype.ofFinite (NLat G); have _ := Fintype.ofFinite (NLat (G ⧸ N))
  let iso := QuotientGroup.normalSublatticeOrderIsoIci N
  have hbot : (⊥ : NLat G) ∉ Finset.univ.image (fun K ↦ (iso K).1) := fun him ↦
    let ⟨K, _, hK⟩ := Finset.mem_image.mp him
    hN (congrArg Subtype.val
      (le_bot_iff.mp (hK ▸ Set.mem_Ici.mp (iso K).2 : (⟨N, _⟩ : NLat G) ≤ ⊥)))
  have hle := Finset.card_le_card
    (Finset.subset_univ (insert (⊥ : NLat G) (Finset.univ.image (fun K ↦ (iso K).1))))
  rw [Finset.card_insert_of_notMem hbot, Finset.card_image_of_injective _
      (fun _ _ h ↦ iso.injective (Subtype.ext h)), Finset.card_univ, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle
  rwa [Group.normalSubgroupCount_def, Group.normalSubgroupCount_def]

/-- A normal subgroup of order `a * b` (`a < b` primes) contains a normal subgroup of order `b`. -/
lemma exists_normal_of_normal_two_primes {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hMn : M.Normal) {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hab : a < b) (hM : Nat.card M = a * b) : ∃ K : Subgroup G, K.Normal ∧ Nat.card K = b := by
  have hsqM : Squarefree (Nat.card M) := hM ▸ squarefree_two_primes ha hb hab
  obtain ⟨N, _, hN_mul⟩ :=
    exists_normal_complement_of_minFac hsqM ha (hM ▸ two_primes_minFac ha hb hab)
  refine ⟨N.map M.subtype, ⟨fun x hx g ↦ ?_⟩,
    (Nat.card_congr (N.equivMapOfInjective M.subtype M.subtype_injective).toEquiv).symm.trans
      (Nat.eq_of_mul_eq_mul_left ha.pos (hN_mul.trans hM))⟩
  obtain ⟨m, hm, rfl⟩ := mem_map.mp hx
  let α : M ≃* M := ⟨⟨fun u ↦ ⟨g * u * g⁻¹, hMn.conj_mem _ u.2 g⟩,
    fun u ↦ ⟨g⁻¹ * u * g, by simpa [inv_inv] using hMn.conj_mem _ u.2 g⁻¹⟩,
    fun _ ↦ Subtype.ext (by simp [mul_assoc]), fun _ ↦ Subtype.ext (by simp [mul_assoc])⟩,
    fun _ _ ↦ Subtype.ext (by simp [mul_assoc])⟩
  have _ : (N.map α.toMonoidHom).Normal := Normal.map inferInstance _ α.surjective
  have hN'_eq : N.map α.toMonoidHom = N := eq_of_normal_of_card_eq_of_squarefree hsqM
    (Nat.card_congr (N.equivMapOfInjective α.toMonoidHom α.injective).toEquiv.symm)
  exact mem_map.mpr ⟨α m, hN'_eq ▸ mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩

/-- When `[G, G]` has index `u * v` (`u ≠ v` primes), `G` has exactly two prime-index normal
subgroups. -/
lemma prime_index_subgroups_of_commutator_aux {G : Type*} [Group G] [Finite G]
    (hsq : Squarefree (Nat.card G)) (hL : Group.IsLeinster G)
    (hD_gt1 : 1 < Nat.card (_root_.commutator G)) {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (huv : u ≠ v) (hG_eq : Nat.card (_root_.commutator G) * (u * v) = Nat.card G) :
    ∃ M₁ M₂ : Subgroup.normalSublattice G,
      (M₁ : Subgroup G).index = v ∧ (M₂ : Subgroup G).index = u ∧
      Nat.card (M₁ : Subgroup G) = Nat.card (_root_.commutator G) * u ∧
      Nat.card (M₂ : Subgroup G) = Nat.card (_root_.commutator G) * v ∧
      M₁ ≠ M₂ ∧ M₁ ≠ ⊥ ∧ M₁ ≠ ⊤ ∧ M₂ ≠ ⊥ ∧ M₂ ≠ ⊤ ∧
      (∀ N : Subgroup.normalSublattice G, (N : Subgroup G).index.Prime → N = M₁ ∨ N = M₂) := by
  have hQ_cyc : IsCyclic (G ⧸ _root_.commutator G) :=
    Group.isCyclic_abelianization_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le
  have hQ : Nat.card (G ⧸ _root_.commutator G) = u * v := Nat.eq_of_mul_eq_mul_left Nat.card_pos
    (by have hm := (_root_.commutator G).card_mul_index
        rw [index_eq_card] at hm; exact hm.trans hG_eq.symm)
  obtain ⟨K₁, K₂, hK1n, hK2n, _, hK1, hK2⟩ :=
    isComplement'_of_cyclic_mul_coprime hQ_cyc ((Nat.coprime_primes hu hv).mpr huv) hQ
  let mkM : (K : Subgroup (G ⧸ _root_.commutator G)) → K.Normal → NLat G := fun K hKn ↦
    ⟨K.comap (QuotientGroup.mk' _),
      mem_normalSublattice_iff.mpr (by have _ := hKn; exact normal_comap _)⟩
  have mk_prop : ∀ (K : Subgroup (G ⧸ _root_.commutator G)) (hKn : K.Normal) {x y : ℕ},
      x.Prime → y.Prime → Nat.card K = x → x * y = u * v →
      (mkM K hKn : Subgroup G).index = y ∧
        Nat.card (mkM K hKn : Subgroup G) = Nat.card (_root_.commutator G) * x ∧
        mkM K hKn ≠ ⊥ ∧ mkM K hKn ≠ ⊤ := fun K hKn {x y} hx hy hK hxy ↦
    have hidx : (mkM K hKn : Subgroup G).index = y :=
      (K.index_comap_of_surjective (QuotientGroup.mk'_surjective _)).trans
        (Nat.eq_of_mul_eq_mul_left hx.pos
          (by have h1 := K.card_mul_index; rwa [hK, hQ, ← hxy] at h1))
    have hMc : Nat.card (mkM K hKn : Subgroup G) = Nat.card (_root_.commutator G) * x :=
      Nat.eq_of_mul_eq_mul_right hy.pos (by
        have hm := (mkM K hKn : Subgroup G).card_mul_index
        rw [hidx, ← hG_eq, ← hxy] at hm; linarith only [hm])
    ⟨hidx, hMc,
      normalSublattice_ne_bot_of_one_lt_card (by rw [hMc]; nlinarith only [hD_gt1, hx.two_le]),
      normalSublattice_ne_top_of_card_lt (by
        have h := (mkM K hKn : Subgroup G).card_mul_index; rw [hidx] at h
        nlinarith only [h, hy.two_le, Nat.card_pos (α := (mkM K hKn : Subgroup G))])⟩
  obtain ⟨h1i, h1c, h1b, h1t⟩ := mk_prop K₁ hK1n hu hv hK1 rfl
  obtain ⟨h2i, h2c, h2b, h2t⟩ := mk_prop K₂ hK2n hv hu hK2 (mul_comm v u)
  refine ⟨mkM K₁ hK1n, mkM K₂ hK2n, h1i, h2i, h1c, h2c, fun heq ↦ huv (h2i.symm.trans
      ((congrArg (fun L : NLat G ↦ (L : Subgroup G).index) heq.symm).trans h1i)),
    h1b, h1t, h2b, h2t, fun N hidx ↦ ?_⟩
  have _ := mem_normalSublattice_iff.mp N.2
  obtain ⟨c, hc⟩ := card_dvd_of_le (commutator_le_of_prime_index (N : Subgroup G) hidx)
  have h1 := (N : Subgroup G).card_mul_index; rw [hc, ← hG_eq] at h1
  have hidx_dvd : (N : Subgroup G).index ∣ u * v := ⟨c, Nat.eq_of_mul_eq_mul_left
    (Nat.card_pos (α := _root_.commutator G)) (by linarith only [h1])⟩
  have close_idx : ∀ {M : NLat G} {x : ℕ}, x.Prime → (M : Subgroup G).index = x →
      (N : Subgroup G).index ∣ x → N = M := fun {M x} hx hMi hxd ↦ by
    have hN := (N : Subgroup G).card_mul_index; have hM := (M : Subgroup G).card_mul_index
    rw [(Nat.prime_dvd_prime_iff_eq hidx hx).mp hxd] at hN; rw [hMi] at hM
    exact normalSublattice_ext_of_card_eq hsq
      (Nat.eq_of_mul_eq_mul_right hx.pos (hN.trans hM.symm))
  exact (hidx.dvd_mul.mp hidx_dvd).symm.imp (close_idx hv h1i) (close_idx hu h2i)

end Helpers

section Lemma51
open Subgroup

/-- If $H$ is a nontrivial finite group of squarefree order and $C$ is a finite cyclic group of
order $2p$ for an odd prime $p \nmid |H|$, then $H \times C$ is not a Leinster group. -/
theorem lem_51 {H C : Type*} [Group H] [Finite H] [Nontrivial H] [Group C] [Finite C]
    (hsq : Squarefree (Nat.card H)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpH : ¬ p ∣ Nat.card H) (hC_cyc : IsCyclic C) (hC_card : Nat.card C = 2 * p) :
    ¬ Group.IsLeinster (H × C) := by
  classical
  intro hL; by_cases h2 : 2 ∣ Nat.card H
  · obtain ⟨N, _, hN_mul⟩ := exists_normal_complement_of_minFac hsq Nat.prime_two
      (le_antisymm (Nat.minFac_le_of_dvd (by decide) h2)
        (Nat.minFac_prime (Finite.one_lt_card (α := H)).ne').two_le)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := C) p (hC_card ▸ dvd_mul_left p 2)
    let K : Subgroup C := zpowers y
    have _ := hC_cyc.isMulCommutative; have _ : K.Normal := normal_of_isMulCommutative K
    have hQN : Nat.card (H ⧸ N) = 2 := (index_eq_card N).symm.trans
      (Nat.eq_of_mul_eq_mul_left Nat.card_pos (by linarith only [N.card_mul_index, hN_mul]))
    have hQK : Nat.card (C ⧸ K) = 2 := (index_eq_card K).symm.trans
      (Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
        (by rw [K.card_mul_index, hC_card, show Nat.card K = p from Nat.card_zpowers y ▸ hy,
              mul_comm]))
    let φ := MonoidHom.prodMap (QuotientGroup.mk' N) (QuotientGroup.mk' K)
    let e := QuotientGroup.quotientKerEquivOfSurjective φ
      ((QuotientGroup.mk'_surjective N).prodMap (QuotientGroup.mk'_surjective K))
    have _ := isMulCommutative_of_prime_card Nat.prime_two hQN
    have _ := isMulCommutative_of_prime_card Nat.prime_two hQK
    have _ : IsMulCommutative ((H × C) ⧸ φ.ker) := ⟨⟨fun x y ↦ e.injective
      (by rw [map_mul, map_mul]; exact Prod.ext (mul_comm' _ _) (mul_comm' _ _))⟩⟩
    obtain ⟨g, hg⟩ := (isCyclic_of_surjective e e.surjective
      (hH := Group.isCyclic_quotient_of_normalSubgroupOrderSum_le
        hL.normalSubgroupOrderSum_eq.le φ.ker)).exists_generator
    have hord_le : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by decide)
      (Prod.ext (hQN ▸ pow_card_eq_one' (x := g.1)) (hQK ▸ pow_card_eq_one' (x := g.2)))
    have hcard_Q := (orderOf_generator hg).symm; rw [Nat.card_prod, hQN, hQK] at hcard_Q; omega
  · have hcop : (Nat.card H).Coprime (Nat.card C) := hC_card ▸
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.mul_right
        (hp.coprime_iff_not_dvd.mpr hpH).symm
    have hsum := hL.normalSubgroupOrderSum_eq
    rw [Group.normalSubgroupOrderSum_prod_of_coprime hcop,
      normalSubgroupOrderSum_of_cyclic_two_primes hC_cyc Nat.prime_two hp hp2.symm hC_card,
      Nat.card_prod, hC_card] at hsum
    by_cases hp3 : p = 3
    · subst hp3; have := Group.card_lt_normalSubgroupOrderSum H; omega
    · have h3_dvd_H : 3 ∣ Nat.card H :=
        ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬ 3 ∣ 4)).mul_right
          ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3))).dvd_of_dvd_mul_left
          ⟨Group.normalSubgroupOrderSum H * (p + 1), by linarith only [hsum]⟩
      have hmin_ne2 : (Nat.card H).minFac ≠ 2 := fun h ↦ h2 (h ▸ Nat.minFac_dvd (Nat.card H))
      obtain ⟨N, hNn, hN_card⟩ := exists_normal_complement_of_minFac hsq Nat.prime_three (by
        have := Nat.minFac_le_of_dvd (by decide) h3_dvd_H
        have := (Nat.minFac_prime (Finite.one_lt_card (α := H)).ne').two_le; omega)
      have := finite_normalSublattice H; have _ := Fintype.ofFinite (NLat H)
      have hsum_lb : Nat.card N + Nat.card H ≤ Group.normalSubgroupOrderSum H := by
        let LN : NLat H := ⟨N, mem_normalSublattice_iff.mpr hNn⟩
        rw [Group.normalSubgroupOrderSum_eq_sum,
          show Nat.card N = Nat.card (LN : Subgroup H) from rfl, ← card_nlat_top (G := H)]
        exact Finset.add_le_sum (f := fun M : NLat H ↦ Nat.card (M : Subgroup H))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ LN) (Finset.mem_univ ⊤)
          (normalSublattice_ne_top_of_card_lt (by
            change Nat.card N < Nat.card H; have : 0 < Nat.card H := Nat.card_pos; omega))
      nlinarith only [hsum, hN_card, hsum_lb, Nat.card_pos (α := H), hp.pos]

/-- Sharpness witness showing `[Nontrivial H]` cannot be dropped in `lem_51`: taking `H = Unit`,
`p = 3`, and `C = Multiplicative (ZMod 6)` gives a Leinster product `Unit × C`. -/
theorem lem_51_counterexample :
    Squarefree (Nat.card Unit) ∧ Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ ¬ 3 ∣ Nat.card Unit ∧
      IsCyclic (Multiplicative (ZMod 6)) ∧ Nat.card (Multiplicative (ZMod 6)) = 2 * 3 ∧
      Group.IsLeinster (Unit × Multiplicative (ZMod 6)) := by
  have hunit : Nat.card Unit = 1 := Nat.card_unique
  refine ⟨hunit ▸ squarefree_one, by decide, by decide, by rw [hunit]; decide, inferInstance,
    by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card],
    (Group.isLeinster_congr (⟨⟨Prod.snd, ((), ·), fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩ : Unit × Multiplicative (ZMod 6) ≃* Multiplicative (ZMod 6))).mpr
      Group.isLeinster_multiplicative_zmod_six⟩
end Lemma51

end Papers.arxiv_1911_04829

end
