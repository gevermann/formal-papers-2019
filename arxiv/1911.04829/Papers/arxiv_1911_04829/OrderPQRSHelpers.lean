module

public import PaperLib.GroupTheory.Finite.LeinsterGroup
public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import Mathlib.GroupTheory.Commutator.Basic

import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Papers.arxiv_1911_04829.OrderPQRSAnalysis
import Papers.arxiv_1911_04829.OrderPQRSBase
import Papers.arxiv_1911_04829.OrderPQRSBound

/-!
# Section 3 (Shared Helpers): Commutator Quotients and Order-Sum Bounds (`arXiv:1911.04829`)

Shared cyclic-quotient normal-sublattice correspondence, partition-coverage lemmas, and the
`770`-denominator upper bound for Leinster groups of order $p q r s$ ($p < q < r < s$ primes)
used across the $\tau(G) = 9$ and $\tau(G) = 10$ eliminations in Sekhar Jyoti Baishya,
*On Leinster groups of order $pqrs$* (`arXiv:1911.04829v1`, `CC0 1.0`), using standard Lean axioms
only.
-/

public section

namespace Papers.arxiv_1911_04829

private abbrev NLat (G : Type*) [Group G] := Subgroup.normalSublattice G

section SharedFourPrimesHelpers
open Subgroup (mem_normalSublattice_iff card_subgroup_dvd_card index_dvd_card
  card_inf_eq_gcd_of_squarefree isComplement'_of_card_mul_and_disjoint eq_bot_of_card_eq
  eq_top_of_card_eq index_eq_one card_dvd_of_le card_bot card_top index_eq_card)

private lemma prime_ge_five {a : ℕ} (ha : a.Prime) (h : 3 < a) : 5 ≤ a := by
  by_contra hlt; interval_cases a; exact absurd ha (by decide)
private lemma prime_ge_seven {a : ℕ} (ha : a.Prime) (h : 5 < a) : 7 ≤ a := by
  by_contra hlt; interval_cases a; exact absurd ha (by decide)
private lemma prime_ge_eleven {a : ℕ} (ha : a.Prime) (h : 7 < a) : 11 ≤ a := by
  by_contra hlt; interval_cases a <;> exact absurd ha (by decide)
private lemma card_nlat_bot {G : Type*} [Group G] : Nat.card ((⊥ : NLat G) : Subgroup G) = 1 :=
  card_bot
private lemma card_nlat_top {G : Type*} [Group G] :
    Nat.card ((⊤ : NLat G) : Subgroup G) = Nat.card G := card_top

private lemma isSimpleGroup_of_prime_card' {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p) : IsSimpleGroup G :=
  have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt)
  ⟨fun N _ ↦ ((Nat.dvd_prime hp).mp (hcard ▸ card_subgroup_dvd_card N)).imp
    (eq_bot_of_card_eq N) (fun h ↦ eq_top_of_card_eq N (h.trans hcard.symm))⟩

private lemma normalSubgroupOrderSum_of_prime_card {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p) : Group.normalSubgroupOrderSum G = 1 + p := by
  classical
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  have huniv : (Finset.univ : Finset (NLat G)) = {⊥, ⊤} := (Finset.eq_univ_iff_forall.mpr fun N ↦
    by have _ := mem_normalSublattice_iff.mp N.2
       simpa using ((isSimpleGroup_of_prime_card' hp hcard).eq_bot_or_eq_top_of_normal
         (N : Subgroup G)).imp Subtype.ext Subtype.ext).symm
  rw [Group.normalSubgroupOrderSum_eq_sum, huniv,
    Finset.sum_pair (normalSublattice_bot_ne_top (hcard ▸ hp.one_lt)),
    card_nlat_bot, card_nlat_top, hcard]

/-- Normal-subgroup order sum of a finite cyclic group of order `a * b * c` (three distinct
primes). -/
lemma normalSubgroupOrderSum_of_cyclic_three_primes {C : Type*} [Group C] [Finite C]
    (hcyc : IsCyclic C) {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcard : Nat.card C = a * b * c) :
    Group.normalSubgroupOrderSum C = (1 + a) * (1 + b) * (1 + c) := by
  have hcop : Nat.Coprime (a * b) c :=
    ((Nat.coprime_primes ha hc).mpr hac).mul_left ((Nat.coprime_primes hb hc).mpr hbc)
  obtain ⟨A, B, _, _, hcomp, hA, hB⟩ := isComplement'_of_cyclic_mul_coprime hcyc hcop hcard
  rw [Group.normalSubgroupOrderSum_eq_mul_of_normal_isComplement hcomp (by rwa [hA, hB]),
    normalSubgroupOrderSum_of_cyclic_two_primes (inferInstance : IsCyclic A) ha hb hab hA,
    normalSubgroupOrderSum_of_prime_card hc hB]

private lemma two_primes_ne_four_primes' {p q r s a b : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : a.Prime) (hb : b.Prime) (hmul : a * b = p * q * r * s) : False := by
  classical
  have hmem : ∀ x ∈ ({p, q, r, s} : Finset ℕ), x ∈ ({a, b} : Finset ℕ) := fun x hx ↦ by
    have hxp : x.Prime := by rcases (by simpa using hx) with rfl | rfl | rfl | rfl <;> assumption
    have hxd : x ∣ a * b := hmul ▸ by
      rcases (by simpa using hx) with rfl | rfl | rfl | rfl <;>
        simp [dvd_mul_of_dvd_left, dvd_mul_left, dvd_mul_right]
    rcases hxp.dvd_mul.mp hxd with h | h <;>
      simp [(Nat.prime_dvd_prime_iff_eq hxp (by first | exact ha | exact hb)).mp h]
  have h4 : ({p, q, r, s} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair hrs.ne]
  have := h4.symm.trans_le ((Finset.card_le_card hmem).trans Finset.card_le_two); omega

private lemma two_primes_mul_prime_ne_four_primes' {p q r s a b l : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : a.Prime) (hb : b.Prime) (hl : l.Prime) (hmul : a * b * l = p * q * r * s) : False := by
  classical
  have hmem : ∀ x ∈ ({p, q, r, s} : Finset ℕ), x ∈ ({a, b, l} : Finset ℕ) := fun x hx ↦ by
    have hxp : x.Prime := by rcases (by simpa using hx) with rfl | rfl | rfl | rfl <;> assumption
    have hxd : x ∣ a * b * l := hmul ▸ by
      rcases (by simpa using hx) with rfl | rfl | rfl | rfl <;>
        simp [dvd_mul_of_dvd_left, dvd_mul_left, dvd_mul_right]
    simp only [hxp.dvd_mul] at hxd; rcases hxd with (h | h) | h <;>
      simp [(Nat.prime_dvd_prime_iff_eq hxp (by first | exact ha | exact hb | exact hl)).mp h]
  have h4 : ({p, q, r, s} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair hrs.ne]
  have := h4.symm.trans_le ((Finset.card_le_card hmem).trans Finset.card_le_three); omega

/-- Characterization of the prime-order bucket `S₁` in `normalSublattice_partition_four_primes`
via `(Nat.card (N : Subgroup G)).Prime ↔ N ∈ S₁`. -/
lemma mem_S1_iff_of_partition {G : Type*} [Group G] [Finite G] {p q r s : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s)
    {S₁ S₂ S₃ : Finset (Subgroup.normalSublattice G)}
    (hsum : S₁.card + S₂.card + S₃.card + 2 = Group.normalSubgroupCount G)
    (hS1 : ∀ N ∈ S₁, (Nat.card (N : Subgroup G)).Prime)
    (hS2 : ∀ N ∈ S₂, ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ Nat.card (N : Subgroup G) = a * b)
    (hS3 : ∀ N ∈ S₃, (N : Subgroup G).index.Prime) :
    ∀ N : Subgroup.normalSublattice G, (Nat.card (N : Subgroup G)).Prime ↔ N ∈ S₁ := by
  classical
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  have hG16 : 16 ≤ p * q * r * s :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le) hs.two_le
  have h8_pqr : 8 ≤ p * q * r :=
    Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have hnot_bt_1 : ∀ N ∈ S₁, N ∉ ({⊥, ⊤} : Finset (NLat G)) := fun N hN hbt ↦ by
    have hNp := hS1 N hN
    rcases Finset.mem_insert.mp hbt with rfl | htop
    · exact hNp.ne_one card_nlat_bot
    · rw [Finset.mem_singleton.mp htop, card_nlat_top, hcard] at hNp
      exact Nat.not_prime_mul (by omega) hs.ne_one hNp
  have hnot_bt_2 : ∀ N ∈ S₂, N ∉ ({⊥, ⊤} : Finset (NLat G)) := fun N hN hbt ↦ by
    obtain ⟨a, b, ha, hb, _, hNab⟩ := hS2 N hN
    rcases Finset.mem_insert.mp hbt with rfl | htop
    · rw [card_nlat_bot] at hNab; nlinarith only [ha.two_le, hb.two_le, hNab]
    · rw [Finset.mem_singleton.mp htop, card_nlat_top, hcard] at hNab
      exact two_primes_ne_four_primes' hp hq hr hs hpq hqr hrs ha hb hNab.symm
  have hnot_bt_3 : ∀ N ∈ S₃, N ∉ ({⊥, ⊤} : Finset (NLat G)) := fun N hN hbt ↦ by
    have hNi := hS3 N hN
    rcases Finset.mem_insert.mp hbt with rfl | htop
    · have hc := ((⊥ : NLat G) : Subgroup G).card_mul_index
      rw [card_nlat_bot, one_mul, hcard] at hc
      exact Nat.not_prime_mul (by omega) hs.ne_one (hc ▸ hNi)
    · rw [Finset.mem_singleton.mp htop] at hNi
      change (⊤ : Subgroup G).index.Prime at hNi; rw [Subgroup.index_top] at hNi
      exact hNi.ne_one rfl
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun N h1 h2 ↦ by
    obtain ⟨a, b, ha, hb, _, hNab⟩ := hS2 N h2
    exact Nat.not_prime_mul ha.ne_one hb.ne_one (hNab ▸ hS1 N h1)
  have hdisj13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun N h1 h3 ↦
    two_primes_ne_four_primes' hp hq hr hs hpq hqr hrs (hS1 N h1) (hS3 N h3)
      ((N : Subgroup G).card_mul_index.trans hcard)
  have hdisj23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun N h2 h3 ↦ by
    obtain ⟨a, b, ha, hb, _, hNab⟩ := hS2 N h2
    exact two_primes_mul_prime_ne_four_primes' hp hq hr hs hpq hqr hrs ha hb (hS3 N h3)
      (by rw [← hNab, (N : Subgroup G).card_mul_index, hcard])
  have huniv_eq : S₁ ∪ S₂ ∪ S₃ = Finset.univ \ ({⊥, ⊤} : Finset (NLat G)) := by
    refine Finset.eq_of_subset_of_card_le (fun N hN ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩)
      ?_
    · rcases Finset.mem_union.mp hN with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hnot_bt_1 N h1
        · exact hnot_bt_2 N h2
      · exact hnot_bt_3 N h3
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12]
      have hsdiff := (sdiff_card_sum_of_subset _ ({⊥, ⊤} : Finset (NLat G))).1
      rw [Finset.card_pair (normalSublattice_bot_ne_top (by rw [hcard]; omega))] at hsdiff; omega
  intro N; refine ⟨fun hpN ↦ ?_, hS1 N⟩
  have hN_bt : N ∉ ({⊥, ⊤} : Finset (NLat G)) := fun hbt ↦ by
    rcases Finset.mem_insert.mp hbt with rfl | htop
    · exact hpN.ne_one card_nlat_bot
    · rw [Finset.mem_singleton.mp htop, card_nlat_top, hcard] at hpN
      exact Nat.not_prime_mul (by omega) hs.ne_one hpN
  have hN_mem : N ∈ S₁ ∪ S₂ ∪ S₃ := huniv_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hN_bt⟩
  rcases Finset.mem_union.mp hN_mem with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · exact h1
    · obtain ⟨a, b, ha, hb, _, hNab⟩ := hS2 N h2
      exact absurd (hNab ▸ hpN) (Nat.not_prime_mul ha.ne_one hb.ne_one)
  · exact absurd ((N : Subgroup G).card_mul_index.trans hcard)
      (fun hm ↦ two_primes_ne_four_primes' hp hq hr hs hpq hqr hrs hpN (hS3 N h3) hm)

private lemma card_comap_mk'_eq {G : Type*} [Group G] [Finite G] (D : Subgroup G) [D.Normal]
    {a b : ℕ} (hG : Nat.card G = a * b) (hQ : Nat.card (G ⧸ D) = b)
    (K : Subgroup (G ⧸ D)) :
    Nat.card (K.comap (QuotientGroup.mk' D)) = a * Nat.card K := by
  have hi : (K.comap (QuotientGroup.mk' D)).index = K.index :=
    K.index_comap_of_surjective (QuotientGroup.mk'_surjective D)
  have hm1 := (K.comap (QuotientGroup.mk' D)).card_mul_index
  have hm2 := K.card_mul_index
  rw [hQ] at hm2
  rw [hi, hG, ← hm2] at hm1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (by linarith only [hm1])

private lemma ici_commutator_prime_setup {G : Type*} [Group G] [Finite G]
    (hL : Group.IsLeinster G) {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcard : Nat.card G = a * b * c * d) (hD : Nat.card (_root_.commutator G) = a) :
    ∃ IciD : Finset (NLat G), IciD.card = 8 ∧ (⊥ : NLat G) ∉ IciD ∧
      (∀ N : NLat G, _root_.commutator G ≤ (N : Subgroup G) → N ∈ IciD) ∧
      (∀ N ∈ IciD, _root_.commutator G ≤ (N : Subgroup G)) ∧
      (∑ N ∈ IciD, Nat.card (N : Subgroup G)) = a * ((1 + b) * (1 + c) * (1 + d)) := by
  classical
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  have _ := finite_normalSublattice (G ⧸ _root_.commutator G)
  have _ := Fintype.ofFinite (NLat (G ⧸ _root_.commutator G))
  have hQ_cyc : IsCyclic (G ⧸ _root_.commutator G) :=
    Group.isCyclic_abelianization_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le
  have hQ_card : Nat.card (G ⧸ _root_.commutator G) = b * c * d :=
    Nat.eq_of_mul_eq_mul_left ha.pos (by
      have hm := (_root_.commutator G).card_mul_index
      rw [index_eq_card, hD, hcard] at hm; linarith only [hm])
  let iso := QuotientGroup.normalSublatticeOrderIsoIci (_root_.commutator G)
  let IciD : Finset (NLat G) :=
    Finset.univ.image (fun K : NLat (G ⧸ _root_.commutator G) ↦ (iso K).1)
  have hinj : Function.Injective (fun K : NLat (G ⧸ _root_.commutator G) ↦ (iso K).1) :=
    fun _ _ h ↦ iso.injective (Subtype.ext h)
  have hbot : (⊥ : NLat G) ∉ IciD := fun him ↦ by
    obtain ⟨K, _, hK⟩ := Finset.mem_image.mp him
    have hle : _root_.commutator G ≤ ((⊥ : NLat G) : Subgroup G) :=
      hK ▸ Set.mem_Ici.mp (iso K).2
    have h1 := hD ▸ card_dvd_of_le hle; rw [card_nlat_bot] at h1
    exact ha.ne_one (Nat.dvd_one.mp h1)
  have hcard_K (K : NLat (G ⧸ _root_.commutator G)) :
      Nat.card ((iso K).1 : Subgroup G) =
        a * Nat.card (K : Subgroup (G ⧸ _root_.commutator G)) := by
    change Nat.card (↥((QuotientGroup.normalSublatticeOrderIsoIci (_root_.commutator G) K :
      Set.Ici _).1 : Subgroup G)) = _
    rw [QuotientGroup.coe_normalSublatticeOrderIsoIci_apply]
    exact card_comap_mk'_eq (_root_.commutator G) (by rw [hcard]; ring) hQ_card _
  refine ⟨IciD, ?_, hbot, fun N hle ↦ ?_, fun N hN ↦ ?_, ?_⟩
  · rw [Finset.card_image_of_injOn (fun _ _ _ _ h ↦ hinj h), Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← Group.normalSubgroupCount_def]
    exact normalSubgroupCount_of_cyclic_three_primes hQ_cyc hb hc hd hbc hbd hcd hQ_card
  · exact Finset.mem_image.mpr ⟨iso.symm ⟨N, hle⟩, Finset.mem_univ _,
      congrArg Subtype.val (iso.apply_symm_apply ⟨N, hle⟩)⟩
  · obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hN; exact Set.mem_Ici.mp (iso K).2
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
      Finset.sum_congr rfl (fun K _ ↦ hcard_K K), ← Finset.mul_sum,
      ← Group.normalSubgroupOrderSum_eq_sum,
      normalSubgroupOrderSum_of_cyclic_three_primes hQ_cyc hb hc hd hbc hbd hcd hQ_card]

/-- In a Leinster group of squarefree order `a * b * c * d` (`a, b, c, d` distinct primes),
`|[G, G]| = a` is impossible when `τ(G) = 9`. -/
lemma false_of_tau_nine_of_commutator_prime {G : Type*} [Group G] [Finite G]
    (hL : Group.IsLeinster G) {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcard : Nat.card G = a * b * c * d) (hcount : Group.normalSubgroupCount G = 9)
    (hD : Nat.card (_root_.commutator G) = a) : False := by
  classical
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  obtain ⟨IciD, hIci8, hbot, _, _, hIci_sum⟩ :=
    ici_commutator_prime_setup hL ha hb hc hd hbc hbd hcd hcard hD
  have huniv : Finset.univ = insert (⊥ : NLat G) IciD := (Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by
      rw [Finset.card_insert_of_notMem hbot, hIci8, Finset.card_univ, ← Nat.card_eq_fintype_card,
        ← Group.normalSubgroupCount_def, hcount])).symm
  have hsum := hL.normalSubgroupOrderSum_eq
  rw [Group.normalSubgroupOrderSum_eq_sum, huniv, Finset.sum_insert hbot, card_nlat_bot,
    hIci_sum, hcard] at hsum
  exact ha.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left ⟨(1 + b) * (1 + c) * (1 + d), rfl⟩).mp
    (hsum.symm ▸ ⟨2 * (b * c * d), by ring⟩)))

/-- When `τ(G) = 10` for a Leinster group of squarefree order `a * b * c * d` and `|[G, G]| = a`,
there exists a unique normal subgroup `K` of prime order `k ∈ {b, c, d}` giving
`2 * a * b * c * d = 1 + k + a * (1 + b) * (1 + c) * (1 + d)`. -/
lemma exists_prime_normal_of_tau_ten_commutator_prime {G : Type*} [Group G] [Finite G]
    (hL : Group.IsLeinster G) {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hcard : Nat.card G = a * b * c * d)
    (hcount : Group.normalSubgroupCount G = 10)
    (hD : Nat.card (_root_.commutator G) = a) :
    ∃ K : Subgroup.normalSublattice G,
      (Nat.card (K : Subgroup G) = b ∨ Nat.card (K : Subgroup G) = c ∨
        Nat.card (K : Subgroup G) = d) ∧
      2 * a * b * c * d =
        1 + Nat.card (K : Subgroup G) + a * ((1 + b) * (1 + c) * (1 + d)) := by
  classical
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  have hsq : Squarefree (Nat.card G) := by
    have hcop1 := (Nat.coprime_primes ha hb).mpr hab
    have hcop2 := ((Nat.coprime_primes ha hc).mpr hac).mul_left ((Nat.coprime_primes hb hc).mpr hbc)
    have hcop3 := (((Nat.coprime_primes ha hd).mpr had).mul_left
      ((Nat.coprime_primes hb hd).mpr hbd)).mul_left ((Nat.coprime_primes hc hd).mpr hcd)
    rw [hcard, Nat.squarefree_mul hcop3, Nat.squarefree_mul hcop2, Nat.squarefree_mul hcop1]
    exact ⟨⟨⟨ha.squarefree, hb.squarefree⟩, hc.squarefree⟩, hd.squarefree⟩
  obtain ⟨IciD, hIci8, hbot, hmem_ici, hle_ici, hIci_sum⟩ :=
    ici_commutator_prime_setup hL ha hb hc hd hbc hbd hcd hcard hD
  let S9 : Finset (NLat G) := insert ⊥ IciD
  have hS9_card : S9.card = 9 := by rw [Finset.card_insert_of_notMem hbot, hIci8]
  obtain ⟨hRc, hRs⟩ := sdiff_card_sum_of_subset _ S9
  change (Finset.univ \ S9).card + S9.card = _ at hRc
  rw [hS9_card, hcount] at hRc
  obtain ⟨K, hKR⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ \ S9).card = 1)
  have hK_not : K ∉ S9 := (Finset.mem_sdiff.mp (hKR ▸ Finset.mem_singleton_self K)).2
  have hK_ne_bot : K ≠ ⊥ := fun h ↦ hK_not (h ▸ Finset.mem_insert_self _ _)
  have hK_not_le_D : ¬ _root_.commutator G ≤ (K : Subgroup G) :=
    fun h ↦ hK_not (Finset.mem_insert_of_mem (hmem_ici K h))
  have hK_ndvd_a : ¬ a ∣ Nat.card (K : Subgroup G) := fun haK ↦ by
    have _ := mem_normalSublattice_iff.mp K.2
    have hinf_a : Nat.card ↥(_root_.commutator G ⊓ (K : Subgroup G)) = a := by
      rw [card_inf_eq_gcd_of_squarefree hsq, hD]; exact Nat.gcd_eq_left haK
    exact hK_not_le_D ((Subgroup.eq_of_le_of_card_ge inf_le_left
      (by rw [hinf_a, hD])).symm.trans_le inf_le_right)
  have hK_dvd : Nat.card (K : Subgroup G) ∣ b * c * d :=
    (ha.coprime_iff_not_dvd.mpr hK_ndvd_a).symm.dvd_of_dvd_mul_left
      (by convert hcard ▸ card_subgroup_dvd_card (K : Subgroup G) using 1; ring)
  have hK_ne_1 : Nat.card (K : Subgroup G) ≠ 1 :=
    fun h1 ↦ hK_ne_bot (Subtype.ext (eq_bot_of_card_eq _ h1))
  have hK_ne_bcd : Nat.card (K : Subgroup G) ≠ b * c * d := fun hbcd ↦ by
    have _ := mem_normalSublattice_iff.mp K.2
    have hi : (K : Subgroup G).index = a := Nat.eq_of_mul_eq_mul_left Nat.card_pos
      (by rw [(K : Subgroup G).card_mul_index, hbcd, hcard]; ring)
    exact hK_not_le_D (commutator_le_of_prime_index _ (hi ▸ ha))
  have hnot_two : ∀ {u v : ℕ}, u.Prime → v.Prime → u ≠ v →
      Nat.card (K : Subgroup G) ≠ u * v := fun {u v} hu hv huv hKuv ↦ by
    have _ := mem_normalSublattice_iff.mp K.2
    have hKuv' : ∃ K₀ : Subgroup G, K₀.Normal ∧ Nat.card K₀ = max u v := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · rw [max_eq_right hlt.le]
        exact exists_normal_of_normal_two_primes inferInstance hu hv hlt hKuv
      · rw [max_eq_left hgt.le]
        exact exists_normal_of_normal_two_primes inferInstance hv hu hgt (mul_comm u v ▸ hKuv)
    obtain ⟨K₀, hK0n, hK0c⟩ := hKuv'
    let LK0 : NLat G := ⟨K₀, mem_normalSublattice_iff.mpr hK0n⟩
    have hK0_not : LK0 ∉ S9 := by
      simp only [S9, Finset.mem_insert, not_or]
      refine ⟨fun h ↦ (lt_of_lt_of_le hu.one_lt (le_max_left u v)).ne'
        (by rw [← hK0c, show K₀ = (LK0 : Subgroup G) from rfl, h, card_nlat_bot]), fun h ↦ ?_⟩
      have ha_dvd := hD ▸ card_dvd_of_le (hle_ici LK0 h)
      change a ∣ Nat.card K₀ at ha_dvd; rw [hK0c] at ha_dvd
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · rw [max_eq_right hlt.le] at ha_dvd
        have hav := (Nat.prime_dvd_prime_iff_eq ha hv).mp ha_dvd
        exact hK_ndvd_a (by rw [hKuv, ← hav]; exact dvd_mul_left a u)
      · rw [max_eq_left hgt.le] at ha_dvd
        have hau := (Nat.prime_dvd_prime_iff_eq ha hu).mp ha_dvd
        exact hK_ndvd_a (by rw [hKuv, ← hau]; exact dvd_mul_right a v)
    have hK0_eq : LK0 = K :=
      Finset.mem_singleton.mp (hKR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hK0_not⟩)
    have hc := congrArg (fun N : NLat G ↦ Nat.card (N : Subgroup G)) hK0_eq
    change Nat.card K₀ = Nat.card (K : Subgroup G) at hc; rw [hK0c, hKuv] at hc
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [max_eq_right hlt.le] at hc; nlinarith only [hc, hu.two_le, hv.pos]
    · rw [max_eq_left hgt.le] at hc; nlinarith only [hc, hv.two_le, hu.pos]
  have hK_mem_bcd :
      Nat.card (K : Subgroup G) = b ∨ Nat.card (K : Subgroup G) = c ∨
        Nat.card (K : Subgroup G) = d := by
    rcases dvd_three_primes_cases hb hc hd hK_dvd with h | h | h | h | h | h | h | h
    · exact absurd h hK_ne_1
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h (hnot_two hb hc hbc)
    · exact absurd h (hnot_two hb hd hbd)
    · exact absurd h (hnot_two hc hd hcd)
    · exact absurd h hK_ne_bcd
  have hsum := hL.normalSubgroupOrderSum_eq
  change (∑ N ∈ Finset.univ \ S9, Nat.card (N : Subgroup G)) +
    ∑ N ∈ S9, Nat.card (N : Subgroup G) = _ at hRs
  rw [← hRs, hKR, Finset.sum_singleton, Finset.sum_insert hbot, card_nlat_bot, hIci_sum,
    hcard] at hsum
  exact ⟨K, hK_mem_bcd, by linarith only [hsum]⟩

/-- Shared `770`-denominator upper bound for `770 * σ(G)` when `|G| = 2 * q * r * s`
(`5 ≤ q < r < s`) and `|[G, G]| ∈ {q * r, q * s, r * s}`. -/
lemma pqrs_orderSum_bound_two_primes_commutator {G : Type*} [Group G] {q r s : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hq5 : 5 ≤ q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = 2 * q * r * s) (hL : Group.IsLeinster G)
    (hD : Nat.card (_root_.commutator G) = q * r ∨
      Nat.card (_root_.commutator G) = q * s ∨ Nat.card (_root_.commutator G) = r * s) :
    770 * Group.normalSubgroupOrderSum G ≤
      (14 * (Group.normalSubgroupCount G - 4) + 1442) * Nat.card G + 770 := by
  classical
  have _ := hL.finite
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  have hsq : Squarefree (Nat.card G) :=
    hcard ▸ squarefree_four_primes Nat.prime_two hq hr hs (by omega) hqr hrs
  have hr7 := prime_ge_seven hr (by omega); have hs11 := prime_ge_eleven hs (by omega)
  obtain ⟨v, M₁, M₂, _, _, hvD, hM1_idx, hM2_idx, _, _,
      hM12, hM1_bot, hM1_top, hM2_bot, hM2_top, hall_idx⟩ :=
    prime_index_subgroups_of_commutator_two_primes Nat.prime_two hq hr hs (by omega) hqr hrs
      hcard hL hD
  have hv5 : 5 ≤ v := by
    rcases hD with h | h | h <;> rw [h] at hvD
    · have : v = s := Nat.eq_of_mul_eq_mul_left
        (mul_pos (by decide : 0 < 2) (mul_pos hq.pos hr.pos)) (by linarith only [hvD])
      omega
    · have : v = r := Nat.eq_of_mul_eq_mul_left
        (mul_pos (by decide : 0 < 2) (mul_pos hq.pos hs.pos)) (by linarith only [hvD])
      omega
    · have : v = q := Nat.eq_of_mul_eq_mul_left
        (mul_pos (by decide : 0 < 2) (mul_pos hr.pos hs.pos)) (by linarith only [hvD])
      omega
  let S4 : Finset (NLat G) := {⊥, ⊤, M₁, M₂}
  let R : Finset (NLat G) := Finset.univ \ S4
  have h770 : 770 ≤ Nat.card G := by
    rw [hcard]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hq5) hr7) hs11
  have hbot_top := normalSublattice_bot_ne_top (G := G) (by omega)
  have h1 : (⊥ : NLat G) ∉ ({⊤, M₁, M₂} : Finset _) := by
    simp [hbot_top, hM1_bot.symm, hM2_bot.symm]
  have h2 : (⊤ : NLat G) ∉ ({M₁, M₂} : Finset _) := by simp [hM1_top.symm, hM2_top.symm]
  obtain ⟨hRc, hRs⟩ := sdiff_card_sum_of_subset _ S4
  change R.card + S4.card = Group.normalSubgroupCount G at hRc
  have hS4_card : S4.card = 4 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hM12]
  have hS4_sum : ∑ N ∈ S4, Nat.card (N : Subgroup G) =
      1 + Nat.card G + Nat.card (M₁ : Subgroup G) + Nat.card (M₂ : Subgroup G) := by
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair hM12,
      card_nlat_bot, card_nlat_top]; ring
  let Q1 := R.filter fun N : NLat G ↦ (N : Subgroup G).index = 2 * q
  let Q2 := R.filter fun N : NLat G ↦ (N : Subgroup G).index = 2 * r
  let Q3 := R.filter fun N : NLat G ↦ (N : Subgroup G).index = 2 * s
  let Q4 := R.filter fun N : NLat G ↦ (N : Subgroup G).index = q * r
  have hQ1 := card_filter_index_eq_le_one hsq R (2 * q)
  have hQ2 := card_filter_index_eq_le_one hsq R (2 * r)
  have hQ3 := card_filter_index_eq_le_one hsq R (2 * s)
  have hQ4 := card_filter_index_eq_le_one hsq R (q * r)
  have hqr35 : 35 ≤ q * r := Nat.mul_le_mul hq5 hr7
  have hidx_cls : ∀ N ∈ R,
      (N : Subgroup G).index = 2 * q ∨ (N : Subgroup G).index = 2 * r ∨
        (N : Subgroup G).index = 2 * s ∨ (N : Subgroup G).index = q * r ∨
        55 ≤ (N : Subgroup G).index := fun N hN ↦ by
    have hmem := index_cases_of_not_mem_S4 Nat.prime_two hq hr hs hcard
      (Finset.mem_sdiff.mp hN).2 hall_idx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hqs55 := Nat.mul_le_mul hq5 hs11; have hrs77 := Nat.mul_le_mul hr7 hs11
    rcases hmem with h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    all_goals exact Or.inr (Or.inr (Or.inr (Or.inr (by
      nlinarith only [h, hq5, hr7, hs11, hqr35, hqs55, hrs77]))))
  have hR_bound :
      770 * ∑ N ∈ R, Nat.card (N : Subgroup G) ≤ (14 * R.card + 133) * Nat.card G := by
    rw [Finset.mul_sum]
    have hs_sum := Finset.sum_le_sum (s := R) fun N hN ↦ show 770 * Nat.card (N : Subgroup G) ≤
        14 * Nat.card G + (if N ∈ Q1 then 63 * Nat.card G else 0) +
          (if N ∈ Q2 then 41 * Nat.card G else 0) +
          (if N ∈ Q3 then 21 * Nat.card G else 0) +
          (if N ∈ Q4 then 8 * Nat.card G else 0) by
      have hm := (N : Subgroup G).card_mul_index
      rcases hidx_cls N hN with h | h | h | h | h
      · have hmem : N ∈ Q1 := Finset.mem_filter.mpr ⟨hN, h⟩
        rw [h] at hm
        have hm10 : 10 * Nat.card (N : Subgroup G) ≤ Nat.card G := by nlinarith only [hm, hq5]
        simp only [hmem, ↓reduceIte]; split_ifs <;> linarith only [hm10, Nat.card_pos (α := G)]
      · have hmem : N ∈ Q2 := Finset.mem_filter.mpr ⟨hN, h⟩
        rw [h] at hm
        have hm14 : 14 * Nat.card (N : Subgroup G) ≤ Nat.card G := by nlinarith only [hm, hr7]
        simp only [hmem, ↓reduceIte]; split_ifs <;> linarith only [hm14, Nat.card_pos (α := G)]
      · have hmem : N ∈ Q3 := Finset.mem_filter.mpr ⟨hN, h⟩
        rw [h] at hm
        have hm22 : 22 * Nat.card (N : Subgroup G) ≤ Nat.card G := by nlinarith only [hm, hs11]
        simp only [hmem, ↓reduceIte]; split_ifs <;> linarith only [hm22, Nat.card_pos (α := G)]
      · have hmem : N ∈ Q4 := Finset.mem_filter.mpr ⟨hN, h⟩
        rw [h] at hm
        have hm35 : 35 * Nat.card (N : Subgroup G) ≤ Nat.card G := by
          nlinarith only [hm, hqr35]
        simp only [hmem, ↓reduceIte]; split_ifs <;> linarith only [hm35, Nat.card_pos (α := G)]
      · have hm55 : 55 * Nat.card (N : Subgroup G) ≤ Nat.card G := by nlinarith only [hm, h]
        split_ifs <;> linarith only [hm55, Nat.card_pos (α := G)]
    have hi1 : R ∩ Q1 = Q1 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    have hi2 : R ∩ Q2 = Q2 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    have hi3 : R ∩ Q3 = Q3 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    have hi4 : R ∩ Q4 = Q4 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, hi1, hi2, hi3, hi4,
      Finset.sum_const, smul_eq_mul] at hs_sum
    have hq1_le : Q1.card * (63 * Nat.card G) ≤ 63 * Nat.card G := by
      change Q1.card ≤ 1 at hQ1
      exact (Nat.mul_le_mul_right (63 * Nat.card G) hQ1).trans_eq (one_mul _)
    have hq2_le : Q2.card * (41 * Nat.card G) ≤ 41 * Nat.card G := by
      change Q2.card ≤ 1 at hQ2
      exact (Nat.mul_le_mul_right (41 * Nat.card G) hQ2).trans_eq (one_mul _)
    have hq3_le : Q3.card * (21 * Nat.card G) ≤ 21 * Nat.card G := by
      change Q3.card ≤ 1 at hQ3
      exact (Nat.mul_le_mul_right (21 * Nat.card G) hQ3).trans_eq (one_mul _)
    have hq4_le : Q4.card * (8 * Nat.card G) ≤ 8 * Nat.card G := by
      change Q4.card ≤ 1 at hQ4
      exact (Nat.mul_le_mul_right (8 * Nat.card G) hQ4).trans_eq (one_mul _)
    linarith only [hs_sum, hq1_le, hq2_le, hq3_le, hq4_le,
      show R.card * (14 * Nat.card G) + 63 * Nat.card G + 41 * Nat.card G + 21 * Nat.card G +
        8 * Nat.card G = (14 * R.card + 133) * Nat.card G by ring]
  have hM1_le : 770 * Nat.card (M₁ : Subgroup G) ≤ 154 * Nat.card G := by
    have h := (M₁ : Subgroup G).card_mul_index; rw [hM1_idx] at h; nlinarith only [h, hv5]
  have hM2_le : 770 * Nat.card (M₂ : Subgroup G) = 385 * Nat.card G := by
    have h := (M₂ : Subgroup G).card_mul_index; rw [hM2_idx] at h; linarith only [h]
  change (∑ N ∈ R, Nat.card (N : Subgroup G)) + ∑ N ∈ S4, Nat.card (N : Subgroup G) = _ at hRs
  rw [hS4_card] at hRc; have hRc' : R.card = Group.normalSubgroupCount G - 4 := by omega
  rw [hRc'] at hR_bound; rw [hS4_sum] at hRs
  linarith only [hRs, hR_bound, hM1_le, hM2_le]

end SharedFourPrimesHelpers

end Papers.arxiv_1911_04829

end
