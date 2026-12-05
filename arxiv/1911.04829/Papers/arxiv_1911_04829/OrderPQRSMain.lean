module

public import PaperLib.GroupTheory.Finite.LeinsterGroup
public import PaperLib.GroupTheory.Finite.LeinsterPrimePower
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.ElementOrderSum.Basic
import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Papers.arxiv_1911_04829.OrderPQRSAnalysis
import Papers.arxiv_1911_04829.OrderPQRSBase
import Papers.arxiv_1911_04829.OrderPQRSBound
import Papers.arxiv_1911_04829.OrderPQRSHelpers
import Papers.arxiv_1911_04829.OrderPQRSTauNine
import Papers.arxiv_1911_04829.OrderPSqQR

/-!
# Section 3 (Part 3): $\tau(G) = 10$, Main, $p^3 q$, and Conclusion 3.11 (`arXiv:1911.04829`)

Formalization of Remark 3.7, Lemma 3.8, Theorem 3.9, Proposition 3.10, and Conclusion 3.11 of
Sekhar Jyoti Baishya, *On Leinster groups of order $pqrs$* (`arXiv:1911.04829v1`, `CC0 1.0`),
inside `namespace Papers.arxiv_1911_04829` using standard Lean axioms only.

## Main declarations

* `Papers.arxiv_1911_04829.rem_923`: structural characterization when $\tau(G) = 10$.
* `Papers.arxiv_1911_04829.lem_757`: non-existence of Leinster groups of order $pqrs$ with
  $\tau(G) = 10$.
* `Papers.arxiv_1911_04829.thm_711`: no group of order $pqrs$ ($p < q < r < s$ primes) is a
  Leinster group.
* `Papers.arxiv_1911_04829.prop_911`: classification of Leinster groups of order $p^3 q$ as
  $C_7 \rtimes C_8$ (`Group.leinsterFiftySix`).
* `Papers.arxiv_1911_04829.concl_1711`, `Papers.arxiv_1911_04829.concl_1711_summary`:
  Conclusion 3.11 four-prime Leinster group classification leaving $pq^2r$ and $pqr^2$ open.
-/

public section

namespace Papers.arxiv_1911_04829

private abbrev NLat (G : Type*) [Group G] := Subgroup.normalSublattice G

section Remark923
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

private lemma dvd_two_primes_cases' {a b k : ℕ} (ha : a.Prime) (hb : b.Prime) (hk : k ∣ a * b) :
    k = 1 ∨ k = a ∨ k = b ∨ k = a * b := by
  by_cases ha_dvd : a ∣ k
  · obtain ⟨m, rfl⟩ := ha_dvd
    rcases (Nat.dvd_prime hb).mp ((Nat.mul_dvd_mul_iff_left ha.pos).mp hk) with rfl | rfl <;> simp
  · rcases (Nat.dvd_prime hb).mp
      ((ha.coprime_iff_not_dvd.mpr ha_dvd).symm.dvd_of_dvd_mul_left hk) with rfl | rfl <;> simp

private lemma not_commutator_eq_qrs_of_tau_ten {G : Type*} [Group G] [Finite G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hcard : Nat.card G = p * q * r * s)
    (hcount : Group.normalSubgroupCount G = 10) (hL : Group.IsLeinster G)
    (hD : Nat.card (_root_.commutator G) = q * r * s) : False := by
  classical
  have hnc := not_isMulCommutative_of_isLeinster_of_card_eq_four_primes
    hp hq hr hs hpq hqr hrs hcard hL
  obtain ⟨S₁, S₂, S₃, hsum, _, hS2, hS3, _, _, hS1_le, _⟩ :=
    normalSublattice_partition_four_primes hp hq hr hs hpq hqr hrs hcard hnc
  have hS3_le : S₃.card ≤ 1 := Finset.card_le_one.mpr fun A hA B hB ↦ by
    have _ := mem_normalSublattice_iff.mp A.2; have _ := mem_normalSublattice_iff.mp B.2
    have hAp := hS3 A hA; have hBp := hS3 B hB
    have hDA := commutator_le_of_prime_index (A : Subgroup G) hAp
    have hDB := commutator_le_of_prime_index (B : Subgroup G) hBp
    have hA_c : Nat.card (A : Subgroup G) = q * r * s := by
      have hm := (A : Subgroup G).card_mul_index
      have hd := hD ▸ card_dvd_of_le hDA
      rcases (Nat.dvd_prime hp).mp (by
        obtain ⟨k, hk⟩ := hd
        have hk_eq : k * (A : Subgroup G).index = p := Nat.eq_of_mul_eq_mul_left
          (mul_pos (mul_pos hq.pos hr.pos) hs.pos) (calc
            q * r * s * (k * (A : Subgroup G).index)
              = q * r * s * k * (A : Subgroup G).index := by ring
            _ = Nat.card (A : Subgroup G) * (A : Subgroup G).index := by rw [hk]
            _ = q * r * s * p := by rw [hm, hcard]; ring)
        exact ⟨k, mul_comm (A : Subgroup G).index k ▸ hk_eq.symm⟩) with h1 | hAp'
      · exact absurd h1 hAp.ne_one
      · rw [hAp'] at hm
        exact Nat.eq_of_mul_eq_mul_right hp.pos (by rw [hm, hcard]; ring)
    have hB_c : Nat.card (B : Subgroup G) = q * r * s := by
      have hm := (B : Subgroup G).card_mul_index
      have hd := hD ▸ card_dvd_of_le hDB
      rcases (Nat.dvd_prime hp).mp (by
        obtain ⟨k, hk⟩ := hd
        have hk_eq : k * (B : Subgroup G).index = p := Nat.eq_of_mul_eq_mul_left
          (mul_pos (mul_pos hq.pos hr.pos) hs.pos) (calc
            q * r * s * (k * (B : Subgroup G).index)
              = q * r * s * k * (B : Subgroup G).index := by ring
            _ = Nat.card (B : Subgroup G) * (B : Subgroup G).index := by rw [hk]
            _ = q * r * s * p := by rw [hm, hcard]; ring)
        exact ⟨k, mul_comm (B : Subgroup G).index k ▸ hk_eq.symm⟩) with h1 | hBp'
      · exact absurd h1 hBp.ne_one
      · rw [hBp'] at hm
        exact Nat.eq_of_mul_eq_mul_right hp.pos (by rw [hm, hcard]; ring)
    exact normalSublattice_ext_of_card_eq
      (hcard ▸ squarefree_four_primes hp hq hr hs hpq hqr hrs) (hA_c.trans hB_c.symm)
  rcases normalSubgroupCount_eq_nine_or_twelve_of_four_le_S2 hnc hp hq hr hs hpq hqr hrs hcard hS2
    (by omega : 4 ≤ S₂.card) with ⟨h9, _⟩ | ⟨h12, _⟩ <;> omega

private lemma rem_923_a {G : Type*} [Group G] {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) (hcount : Group.normalSubgroupCount G = 10)
    (hL : Group.IsLeinster G) : p = 2 := by
  classical
  by_contra hp2; have _ := hL.finite
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq5 := prime_ge_five hq (by omega); have hr7 := prime_ge_seven hr (by omega)
  have hs11 := prime_ge_eleven hs (by omega)
  have hsq : Squarefree (Nat.card G) := hcard ▸ squarefree_four_primes hp hq hr hs hpq hqr hrs
  have hnc := not_isMulCommutative_of_isLeinster_of_card_eq_four_primes
    hp hq hr hs hpq hqr hrs hcard hL
  have hmin : (Nat.card G).minFac = p := by
    have h16 : 16 ≤ p * q * r * s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le) hs.two_le
    have hne1 : Nat.card G ≠ 1 := by rw [hcard]; omega
    have hm := Nat.minFac_prime hne1
    have hle := Nat.minFac_le_of_dvd hp.two_le
      (hcard ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p q) r) s)
    rcases prime_dvd_four_primes hp hq hr hs hm (hcard ▸ Nat.minFac_dvd _) with
      h1 | h2 | h3 | h4 <;> omega
  obtain ⟨N₀, hN0n, hN0_mul⟩ := exists_normal_complement_of_minFac hsq hp hmin
  have _ := hN0n
  have hN0_c : Nat.card N₀ = q * r * s :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hN0_mul, hcard]; ring)
  have hN0_i : N₀.index = p := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := N₀))
    (by rw [N₀.card_mul_index, hN0_c, hcard]; ring)
  have hD_dvd : Nat.card (_root_.commutator G) ∣ q * r * s :=
    hN0_c ▸ card_dvd_of_le (commutator_le_of_prime_index N₀ (hN0_i ▸ hp))
  have hD_ne : _root_.commutator G ≠ ⊥ := fun h ↦ hnc ((_root_.commutator_eq_bot_iff G).mp h)
  have hnot_odd_prime : ∀ {a b c d : ℕ}, a.Prime → b.Prime → c.Prime → d.Prime →
      3 ≤ a → 3 ≤ b → 5 ≤ c → 7 ≤ d → a ≠ b → a ≠ c → a ≠ d → b < c → c < d →
      Nat.card G = a * b * c * d → Nat.card (_root_.commutator G) = a → False :=
    fun {a b c d} ha hb hc hd ha3 hb3 hc5 hd7 hab hac had hbc hcd hG_abcd hDa ↦ by
      obtain ⟨K, hK_mem, heq⟩ := exists_prime_normal_of_tau_ten_commutator_prime hL ha hb hc hd
        hab hac had hbc.ne (by omega) hcd.ne hG_abcd hcount hDa
      have hk_le : Nat.card (K : Subgroup G) ≤ d := by
        rcases hK_mem with h | h | h <;> rw [h] <;> omega
      have h105 : 105 * ((1 + b) * (1 + c) * (1 + d)) ≤ 192 * b * c * d := by
        have h1 := Nat.mul_le_mul (Nat.mul_le_mul (show 3 * (1 + b) ≤ 4 * b by omega)
          (show 5 * (1 + c) ≤ 6 * c by omega)) (show 7 * (1 + d) ≤ 8 * d by omega)
        linarith only [h1]
      have ha105 : 105 * (a * ((1 + b) * (1 + c) * (1 + d))) ≤ 192 * a * b * c * d := by
        linarith only [Nat.mul_le_mul_left a h105]
      have h45 : 45 ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha3 hb3) hc5
      have h810 : 810 * d ≤ 18 * a * b * c * d := by nlinarith only [h45, hd.pos]
      have h105_k : 105 * (1 + Nat.card (K : Subgroup G)) ≤ 210 * d := by
        nlinarith only [hk_le, hd7]
      linarith only [heq, ha105, h810, h105_k, hd7]
  have hD_two : Nat.card (_root_.commutator G) = q * r ∨
      Nat.card (_root_.commutator G) = q * s ∨ Nat.card (_root_.commutator G) = r * s := by
    rcases dvd_three_primes_cases hq hr hs hD_dvd with
      h1 | hq' | hr' | hs' | hqr' | hqs' | hrs' | hqrs'
    · exact absurd (eq_bot_of_card_eq _ h1) hD_ne
    · exact (hnot_odd_prime hq hp hr hs (by omega) hp3 (by omega) (by omega) hpq.ne' hqr.ne
        (by omega) (hpq.trans hqr) hrs (by rw [hcard]; ring) hq').elim
    · exact (hnot_odd_prime hr hp hq hs (by omega) hp3 hq5 (by omega) (by omega) hqr.ne' hrs.ne
        hpq (hqr.trans hrs) (by rw [hcard]; ring) hr').elim
    · exact (hnot_odd_prime hs hp hq hr (by omega) hp3 hq5 hr7 (by omega) (by omega) hrs.ne'
        hpq hqr (by rw [hcard]; ring) hs').elim
    · exact Or.inl hqr'
    · exact Or.inr (Or.inl hqs')
    · exact Or.inr (Or.inr hrs')
    · exact (not_commutator_eq_qrs_of_tau_ten hp hq hr hs hpq hqr hrs hcard hcount hL hqrs').elim
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  obtain ⟨v, M₁, M₂, hv, _, _, hM1_idx, hM2_idx, _, _,
      hM12, hM1_bot, hM1_top, hM2_bot, hM2_top, hall_idx⟩ :=
    prime_index_subgroups_of_commutator_two_primes hp hq hr hs hpq hqr hrs hcard hL hD_two
  have hv5 := prime_ge_five hv (by omega)
  have h1155 : 1155 ≤ Nat.card G := by
    rw [hcard]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp3 hq5) hr7) hs11
  let S4 : Finset (NLat G) := {⊥, ⊤, M₁, M₂}; let T := Finset.univ \ S4
  have hbot_top := normalSublattice_bot_ne_top (G := G) (by omega)
  have h1 : (⊥ : NLat G) ∉ ({⊤, M₁, M₂} : Finset _) := by
    simp [hbot_top, hM1_bot.symm, hM2_bot.symm]
  have h2 : (⊤ : NLat G) ∉ ({M₁, M₂} : Finset _) := by simp [hM1_top.symm, hM2_top.symm]
  obtain ⟨hTc, hTs⟩ := sdiff_card_sum_of_subset _ S4
  have hS4_card : S4.card = 4 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hM12]
  have hS4_sum : ∑ N ∈ S4, Nat.card (N : Subgroup G) =
      1 + Nat.card G + Nat.card (M₁ : Subgroup G) + Nat.card (M₂ : Subgroup G) := by
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair hM12,
      card_nlat_bot, card_nlat_top]; ring
  change T.card + S4.card = Group.normalSubgroupCount G at hTc
  rw [hS4_card, hcount] at hTc
  have hT6 : T.card = 6 := by omega
  have hT_bound : 15 * ∑ N ∈ T, Nat.card (N : Subgroup G) ≤ 6 * Nat.card G := by
    rw [Finset.mul_sum]
    have hle := Finset.sum_le_sum (s := T) fun N hN ↦
        show 15 * Nat.card (N : Subgroup G) ≤ Nat.card G by
      have hmem := index_cases_of_not_mem_S4 hp hq hr hs hcard (Finset.mem_sdiff.mp hN).2 hall_idx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hpq15 := Nat.mul_le_mul hp3 hq5; have hpr21 := Nat.mul_le_mul hp3 hr7
      have hqr35 := Nat.mul_le_mul hq5 hr7
      have h15 : 15 ≤ (N : Subgroup G).index := by
        rcases hmem with h | h | h | h | h | h | h | h | h | h <;>
          nlinarith only [h, hp3, hq5, hr7, hs11, hpq15, hpr21, hqr35]
      nlinarith only [(N : Subgroup G).card_mul_index, h15]
    simpa [Finset.sum_const, smul_eq_mul, hT6] using hle
  have hM1_le : 15 * Nat.card (M₁ : Subgroup G) ≤ 3 * Nat.card G := by
    have h := (M₁ : Subgroup G).card_mul_index; rw [hM1_idx] at h; nlinarith only [h, hv5]
  have hM2_le : 15 * Nat.card (M₂ : Subgroup G) ≤ 5 * Nat.card G := by
    have h := (M₂ : Subgroup G).card_mul_index; rw [hM2_idx] at h; nlinarith only [h, hp3]
  have h2G := hL.normalSubgroupOrderSum_eq
  change (∑ N ∈ T, Nat.card (N : Subgroup G)) + ∑ N ∈ S4, Nat.card (N : Subgroup G) = _ at hTs
  rw [← hTs, hS4_sum] at h2G
  linarith only [h2G, hT_bound, hM1_le, hM2_le, h1155]

private lemma card_comap_mk'_eq' {G : Type*} [Group G] [Finite G] (D : Subgroup G) [D.Normal]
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

private lemma rem_923_c_D_prime_false {M : Type*} [Group M] [Finite M] {r s a u : ℕ}
    (ha : a.Prime) (hu : u.Prime) (hu3 : u ≠ 3)
    (hQM_cyc : IsCyclic (M ⧸ _root_.commutator M))
    (hM_τ : Group.normalSubgroupCount M = 5)
    (hM_σ : Group.normalSubgroupOrderSum M = 4 * r * s)
    (hMau : Nat.card M = 3 * a * u) (hDa : Nat.card (_root_.commutator M) = a) : False := by
  classical
  have _ := finite_normalSublattice M; have _ := Fintype.ofFinite (NLat M)
  have _ := finite_normalSublattice (M ⧸ _root_.commutator M)
  have _ := Fintype.ofFinite (NLat (M ⧸ _root_.commutator M))
  have hQM_c : Nat.card (M ⧸ _root_.commutator M) = 3 * u := Nat.eq_of_mul_eq_mul_left ha.pos
    (by have hm := (_root_.commutator M).card_mul_index
        rw [index_eq_card, hDa, hMau] at hm; linarith only [hm])
  let iso := QuotientGroup.normalSublatticeOrderIsoIci (_root_.commutator M)
  let IciD : Finset (NLat M) :=
    Finset.univ.image (fun K : NLat (M ⧸ _root_.commutator M) ↦ (iso K).1)
  have hinj : Function.Injective (fun K : NLat (M ⧸ _root_.commutator M) ↦ (iso K).1) :=
    fun _ _ h ↦ iso.injective (Subtype.ext h)
  have hbot : (⊥ : NLat M) ∉ IciD := fun him ↦ by
    obtain ⟨K, _, hK⟩ := Finset.mem_image.mp him
    have hle := hK ▸ Set.mem_Ici.mp (iso K).2
    have := hDa ▸ card_dvd_of_le hle; rw [card_nlat_bot] at this
    exact ha.ne_one (Nat.dvd_one.mp this)
  obtain ⟨A, B, _, _, hABc, hA, hB⟩ := isComplement'_of_cyclic_mul_coprime hQM_cyc
    ((Nat.coprime_primes Nat.prime_three hu).mpr hu3.symm) hQM_c
  have hQM_τ : Group.normalSubgroupCount (M ⧸ _root_.commutator M) = 4 := by
    rw [Group.normalSubgroupCount_eq_mul_of_normal_isComplement hABc
        (by rw [hA, hB]; exact (Nat.coprime_primes Nat.prime_three hu).mpr hu3.symm),
      (Group.normalSubgroupCount_eq_two_iff_isSimpleGroup _).mpr (by
        have _ : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by rw [hA]; decide)
        exact ⟨fun K _ ↦ ((Nat.dvd_prime Nat.prime_three).mp
          (hA ▸ card_subgroup_dvd_card K)).imp (eq_bot_of_card_eq K)
          (fun h ↦ eq_top_of_card_eq K (h.trans hA.symm))⟩),
      (Group.normalSubgroupCount_eq_two_iff_isSimpleGroup _).mpr (by
        have _ : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp (hB ▸ hu.one_lt)
        exact ⟨fun K _ ↦ ((Nat.dvd_prime hu).mp
          (hB ▸ card_subgroup_dvd_card K)).imp (eq_bot_of_card_eq K)
          (fun h ↦ eq_top_of_card_eq K (h.trans hB.symm))⟩)]
  have hIci4 : IciD.card = 4 := by
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h ↦ hinj h), Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← Group.normalSubgroupCount_def, hQM_τ]
  have huniv : Finset.univ = insert (⊥ : NLat M) IciD := (Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by
      rw [Finset.card_insert_of_notMem hbot, hIci4, Finset.card_univ,
        ← Nat.card_eq_fintype_card, ← Group.normalSubgroupCount_def, hM_τ])).symm
  have hcard_K (K : NLat (M ⧸ _root_.commutator M)) :
      Nat.card ((iso K).1 : Subgroup M) =
        a * Nat.card (K : Subgroup (M ⧸ _root_.commutator M)) := by
    change Nat.card (↥((QuotientGroup.normalSublatticeOrderIsoIci (_root_.commutator M) K :
      Set.Ici _).1 : Subgroup M)) = _
    rw [QuotientGroup.coe_normalSublatticeOrderIsoIci_apply]
    exact card_comap_mk'_eq' (_root_.commutator M) (by rw [hMau]; ring) hQM_c _
  have hsum_M := hM_σ
  rw [Group.normalSubgroupOrderSum_eq_sum, huniv, Finset.sum_insert hbot, card_nlat_bot,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
    Finset.sum_congr rfl (fun K _ ↦ hcard_K K), ← Finset.mul_sum,
    ← Group.normalSubgroupOrderSum_eq_sum,
    normalSubgroupOrderSum_of_cyclic_two_primes hQM_cyc Nat.prime_three hu hu3.symm hQM_c]
    at hsum_M
  have hmod : 4 ∣ 4 * r * s := ⟨r * s, by ring⟩
  have hmod' : 4 ∣ a * ((1 + 3) * (1 + u)) := ⟨a * (1 + u), by ring⟩
  have h4_dvd_1 : 4 ∣ 1 := (Nat.dvd_add_left hmod').mp (hsum_M ▸ hmod)
  revert h4_dvd_1; decide

private lemma rem_923_c_of_p2 {G : Type*} [Group G] {q r s : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hq2 : 2 < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = 2 * q * r * s) (hcount : Group.normalSubgroupCount G = 10)
    (hL : Group.IsLeinster G) : ∀ T : Sylow 2 G, ¬ (T : Subgroup G).Normal := by
  classical
  intro T hTn; have _ := hL.finite
  have hsq : Squarefree (Nat.card G) :=
    hcard ▸ squarefree_four_primes Nat.prime_two hq hr hs hq2 hqr hrs
  have hT_card : Nat.card T = 2 := by
    rw [T.card_eq_multiplicity, le_antisymm
      ((Nat.squarefree_iff_factorization_le_one Nat.card_pos.ne').mp hsq 2)
      (Nat.prime_two.factorization_pos_of_dvd Nat.card_pos.ne'
        (hcard ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 q) r) s)), pow_one]
  have hT_sub : Nat.card (T.toSubgroup) = 2 := hT_card
  have hmin : (Nat.card G).minFac = 2 := by
    have h16 : 16 ≤ 2 * q * r * s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hq.two_le) hr.two_le) hs.two_le
    have hne1 : Nat.card G ≠ 1 := by rw [hcard]; omega
    have hm := Nat.minFac_prime hne1
    have hle := Nat.minFac_le_of_dvd (by decide)
      (hcard ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 q) r) s)
    have := hm.two_le; omega
  obtain ⟨M, _, hcomp⟩ :=
    Group.exists_normal_complement_of_isCyclic_sylow_minFac hmin T (isCyclic_of_prime_card hT_card)
  have hM_card : Nat.card M = q * r * s := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    (by have hm := hcomp.card_mul_card; rw [hT_sub, hcard] at hm; linarith only [hm])
  have hcop : (Nat.card M).Coprime (Nat.card T.toSubgroup) := by
    rw [hM_card, hT_sub]
    exact ((Nat.coprime_two_right.mpr (hq.odd_of_ne_two hq2.ne')).mul_left
      (Nat.coprime_two_right.mpr (hr.odd_of_ne_two (by omega)))).mul_left
      (Nat.coprime_two_right.mpr (hs.odd_of_ne_two (by omega)))
  have hτ := Group.normalSubgroupCount_eq_mul_of_normal_isComplement hcomp hcop
  have hσ := Group.normalSubgroupOrderSum_eq_mul_of_normal_isComplement hcomp hcop
  have hτT : Group.normalSubgroupCount ↥T.toSubgroup = 2 :=
    (Group.normalSubgroupCount_eq_two_iff_isSimpleGroup _).mpr (by
      have _ : Nontrivial T.toSubgroup :=
        Finite.one_lt_card_iff_nontrivial.mp (by rw [hT_sub]; decide)
      exact ⟨fun K _ ↦ ((Nat.dvd_prime Nat.prime_two).mp (by
        have hd := card_subgroup_dvd_card K; rw [hT_sub] at hd; exact hd)).imp
        (eq_bot_of_card_eq K) (fun h ↦ eq_top_of_card_eq K (h.trans hT_sub.symm))⟩)
  have hσT : Group.normalSubgroupOrderSum ↥T.toSubgroup = 3 := by
    have _ := finite_normalSublattice T.toSubgroup
    have _ := Fintype.ofFinite (NLat T.toSubgroup)
    have huniv : (Finset.univ : Finset (NLat T.toSubgroup)) = {⊥, ⊤} :=
      (Finset.eq_univ_iff_forall.mpr fun K ↦ by
        have _ := mem_normalSublattice_iff.mp K.2
        have hK_dvd : Nat.card (K : Subgroup T.toSubgroup) ∣ 2 := by
          have hd := card_subgroup_dvd_card (K : Subgroup T.toSubgroup)
          rwa [hT_sub] at hd
        rcases (Nat.dvd_prime Nat.prime_two).mp hK_dvd with h1 | h2
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (eq_bot_of_card_eq _ h1)))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            (Subtype.ext (eq_top_of_card_eq _ (h2.trans hT_sub.symm)))))).symm
    rw [Group.normalSubgroupOrderSum_eq_sum, huniv,
      Finset.sum_pair (normalSublattice_bot_ne_top (by rw [hT_sub]; decide)),
      card_nlat_bot, card_nlat_top, hT_sub]
  have hM_τ : Group.normalSubgroupCount M = 5 := by
    change Group.normalSubgroupCount G =
      Group.normalSubgroupCount ↥M * Group.normalSubgroupCount ↥T.toSubgroup at hτ
    rw [hcount, hτT] at hτ; omega
  have hM_σ3 : 3 * Group.normalSubgroupOrderSum M = 4 * (q * r * s) := by
    change Group.normalSubgroupOrderSum G =
      Group.normalSubgroupOrderSum ↥M * Group.normalSubgroupOrderSum ↥T.toSubgroup at hσ
    rw [hL.normalSubgroupOrderSum_eq, hσT, hcard] at hσ; linarith only [hσ]
  by_cases hq3 : q = 3
  · subst hq3
    have hM_σ : Group.normalSubgroupOrderSum M = 4 * r * s := by linarith only [hM_σ3]
    have hsqM : Squarefree (Nat.card M) := by
      have hc1 := (Nat.coprime_primes Nat.prime_three hr).mpr hqr.ne
      have hc2 := ((Nat.coprime_primes Nat.prime_three hs).mpr (by omega)).mul_left
        ((Nat.coprime_primes hr hs).mpr hrs.ne)
      rw [hM_card, Nat.squarefree_mul hc2, Nat.squarefree_mul hc1]
      exact ⟨⟨Nat.prime_three.squarefree, hr.squarefree⟩, hs.squarefree⟩
    have hminM : (Nat.card M).minFac = 3 := by
      have hne1 : Nat.card M ≠ 1 := by rw [hM_card]; nlinarith only [hqr, hrs]
      have hm := Nat.minFac_prime hne1
      have hle := Nat.minFac_le_of_dvd (by decide)
        (hM_card ▸ dvd_mul_of_dvd_left (dvd_mul_right 3 r) s)
      have hm_dvd : (Nat.card M).minFac ∣ 3 * r * s :=
        Nat.dvd_trans (Nat.minFac_dvd (Nat.card M)) hM_card.dvd
      rcases (hm.dvd_mul).mp hm_dvd with h3r | hs'
      · rcases (hm.dvd_mul).mp h3r with h3 | hr'
        · exact (Nat.prime_dvd_prime_iff_eq hm Nat.prime_three).mp h3
        · have := (Nat.prime_dvd_prime_iff_eq hm hr).mp hr'; omega
      · have := (Nat.prime_dvd_prime_iff_eq hm hs).mp hs'; omega
    obtain ⟨N, hNn, hN_mul⟩ := exists_normal_complement_of_minFac hsqM Nat.prime_three hminM
    have _ := hNn
    have hN_c : Nat.card N = r * s := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      (by rw [hN_mul, hM_card]; ring)
    have hN_i : N.index = 3 := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := N))
      (by rw [N.card_mul_index, hN_c, hM_card]; ring)
    have hMD_dvd : Nat.card (_root_.commutator M) ∣ r * s :=
      hN_c ▸ card_dvd_of_le (commutator_le_of_prime_index N (hN_i ▸ Nat.prime_three))
    have hQM_cyc : IsCyclic (M ⧸ _root_.commutator M) := by
      let e := Subgroup.mulEquivProdOfNormalIsComplement hcomp
      let π : G →* M ⧸ _root_.commutator M :=
        (QuotientGroup.mk' (_root_.commutator M)).comp
          ((MonoidHom.fst ↥M ↥T.toSubgroup).comp e.symm.toMonoidHom)
      have hπ_surj : Function.Surjective π :=
        (QuotientGroup.mk'_surjective _).comp (Prod.fst_surjective.comp e.symm.surjective)
      let eQ := QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
      have _ : IsMulCommutative (M ⧸ _root_.commutator M) :=
        Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
      have _ : IsMulCommutative (G ⧸ π.ker) := ⟨⟨fun x y ↦ eQ.injective
        (by rw [map_mul, map_mul, mul_comm'])⟩⟩
      have _ := Group.isCyclic_quotient_of_normalSubgroupOrderSum_le
        hL.normalSubgroupOrderSum_eq.le π.ker
      exact isCyclic_of_surjective eQ eQ.surjective
    rcases dvd_two_primes_cases' hr hs hMD_dvd with h1 | hr' | hs' | hrs'
    · have hbot := eq_bot_of_card_eq _ h1
      let eM := MulEquiv.ofBijective (QuotientGroup.mk' (_root_.commutator M))
        ⟨(MonoidHom.ker_eq_bot_iff _).mp (by rw [QuotientGroup.ker_mk', hbot]),
          QuotientGroup.mk'_surjective _⟩
      have hM_cyc : IsCyclic M := isCyclic_of_surjective eM.symm eM.symm.surjective
      have h8 := normalSubgroupCount_of_cyclic_three_primes hM_cyc Nat.prime_three hr hs hqr.ne
        (by omega) hrs.ne hM_card
      omega
    · exact rem_923_c_D_prime_false hr hs (by omega) hQM_cyc hM_τ hM_σ hM_card hr'
    · exact rem_923_c_D_prime_false hs hr hqr.ne' hQM_cyc hM_τ hM_σ (by rw [hM_card]; ring) hs'
    · have _ := finite_normalSublattice M; have _ := Fintype.ofFinite (NLat M)
      let LD : NLat M := ⟨_root_.commutator M, mem_normalSublattice_iff.mpr inferInstance⟩
      have hD_bot : LD ≠ ⊥ := normalSublattice_ne_bot_of_one_lt_card
        (by change 1 < Nat.card (_root_.commutator M); rw [hrs']; nlinarith only [hqr, hrs])
      have hD_top : LD ≠ ⊤ := normalSublattice_ne_top_of_card_lt (by
        change Nat.card (_root_.commutator M) < Nat.card M; rw [hrs', hM_card]
        nlinarith only [hr.pos, hs.pos])
      have hbt := normalSublattice_bot_ne_top (G := M) (by rw [hM_card]; nlinarith only [hqr, hrs])
      let S3 : Finset (NLat M) := {⊥, LD, ⊤}
      have hle : ∑ K ∈ S3, Nat.card (K : Subgroup M) ≤ Group.normalSubgroupOrderSum M := by
        rw [Group.normalSubgroupOrderSum_eq_sum]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_insert (by simp [hD_bot.symm, hbt]), Finset.sum_pair hD_top,
        card_nlat_bot, card_nlat_top, show Nat.card (LD : Subgroup M) = r * s from hrs',
        hM_card, hM_σ] at hle
      omega
  · have hndvd3 : ¬ 3 ∣ 4 * (q * r * s) := fun h3 ↦ by
      have hr3 : 3 < r := lt_of_le_of_lt (by have := hq.two_le; omega) hqr
      have hs3 : 3 < s := hr3.trans hrs
      rcases Nat.prime_three.dvd_mul.mp h3 with h4 | hqrs
      · revert h4; decide
      · rcases Nat.prime_three.dvd_mul.mp hqrs with hqr' | hs'
        · rcases Nat.prime_three.dvd_mul.mp hqr' with hq' | hr'
          · exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hq').symm
          · exact hr3.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hr')
        · exact hs3.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp hs')
    exact hndvd3 ⟨Group.normalSubgroupOrderSum M, hM_σ3.symm⟩

private lemma nodup_ten_list {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (hu5 : 5 ≤ u)
    (hv5 : 5 ≤ v) (huv : u ≠ v) :
    ([1, 3, u, v, 3 * u, 3 * v, u * v, 6 * u, 3 * u * v, 6 * u * v] : List ℕ).Nodup := by
  have h15_u : 3 * u ≠ u := by omega
  have h6u_v : 6 * u ≠ v := fun h ↦
    Nat.not_prime_mul (by decide : (6 : ℕ) ≠ 1) hu.ne_one (h ▸ hv)
  have h3u_uv : 3 * u ≠ u * v := fun h ↦ by
    have : 3 = v := Nat.eq_of_mul_eq_mul_left hu.pos (by linarith only [h]); omega
  have h3v_uv : 3 * v ≠ u * v := fun h ↦ by
    have : 3 = u := Nat.eq_of_mul_eq_mul_right hv.pos (by linarith only [h]); omega
  have h6u_3v : 6 * u ≠ 3 * v := fun h ↦ by
    have hv_even : 2 * u = v := by linarith only [h]
    have ho := hv.odd_of_ne_two (by omega)
    rw [← hv_even] at ho; obtain ⟨k, hk⟩ := ho; omega
  have h6u_uv : 6 * u ≠ u * v := fun h ↦ by
    have : 6 = v := Nat.eq_of_mul_eq_mul_left hu.pos (by linarith only [h])
    exact absurd (this ▸ hv) (by decide)
  have h6u_3uv : 6 * u ≠ 3 * u * v := fun h ↦ by
    have : 2 = v := Nat.eq_of_mul_eq_mul_left (mul_pos (by decide : 0 < 3) hu.pos)
      (by linarith only [h])
    omega
  have h3uv_6uv : 3 * u * v ≠ 6 * u * v := fun h ↦ by
    have : (3 : ℕ) = 6 := Nat.eq_of_mul_eq_mul_right (mul_pos hu.pos hv.pos) (by linarith only [h])
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    or_false, not_or, List.nodup_nil, and_true]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega,
      fun h ↦ by nlinarith only [h, hu5, hv5], by omega,
      fun h ↦ by nlinarith only [h, hu5, hv5], fun h ↦ by nlinarith only [h, hu5, hv5]⟩,
    ⟨by omega, by omega, by omega, by omega,
      fun h ↦ by nlinarith only [h, hu5, hv5], by omega,
      fun h ↦ by nlinarith only [h, hu5, hv5], fun h ↦ by nlinarith only [h, hu5, hv5]⟩,
    ⟨huv, h15_u.symm, fun h ↦ Nat.not_prime_mul (by decide) hv.ne_one (h ▸ hu),
      fun h ↦ Nat.not_prime_mul hu.ne_one hv.ne_one (h ▸ hu), by omega,
      fun h ↦ by nlinarith only [h, hu5, hv5], fun h ↦ by nlinarith only [h, hu5, hv5]⟩,
    ⟨fun h ↦ Nat.not_prime_mul (by decide) hu.ne_one (h ▸ hv), by omega,
      fun h ↦ Nat.not_prime_mul hu.ne_one hv.ne_one (h ▸ hv), h6u_v.symm,
      fun h ↦ by nlinarith only [h, hu5, hv5], fun h ↦ by nlinarith only [h, hu5, hv5]⟩,
    ⟨by omega, h3u_uv, by omega,
      fun h ↦ by nlinarith only [h, hu5, hv5], fun h ↦ by nlinarith only [h, hu5, hv5]⟩,
    ⟨h3v_uv, h6u_3v.symm,
      fun h ↦ by nlinarith only [h, hu5, hv5], fun h ↦ by nlinarith only [h, hu5, hv5]⟩,
    ⟨h6u_uv.symm, fun h ↦ by nlinarith only [h, hu5, hv5],
      fun h ↦ by nlinarith only [h, hu5, hv5]⟩,
    ⟨h6u_3uv, fun h ↦ by nlinarith only [h, hu5, hv5]⟩,
    h3uv_6uv⟩

private lemma sum_toFinset_of_nodup {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ l : List α, l.Nodup → ∑ x ∈ l.toFinset, f x = (l.map f).sum
  | [], _ => by simp
  | a :: t, h => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha),
      sum_toFinset_of_nodup f t ht, List.map_cons, List.sum_cons]

private lemma no_three_mul_commutator_tau10 {G : Type*} [Group G] {u v : ℕ} (hu : u.Prime)
    (hv : v.Prime) (hu5 : 5 ≤ u) (hv5 : 5 ≤ v) (huv : u ≠ v) (hcard : Nat.card G = 6 * u * v)
    (hD : Nat.card (_root_.commutator G) = 3 * u) (hcount : Group.normalSubgroupCount G = 10)
    (hL : Group.IsLeinster G) (hT2 : ∀ T : Sylow 2 G, ¬ (T : Subgroup G).Normal) : False := by
  classical
  have _ := hL.finite
  have h3u : 3 < u := by omega
  have h3v : 3 < v := by omega
  have hcard' : Nat.card G = 2 * 3 * u * v := by linarith only [hcard]
  have hsq : Squarefree (Nat.card G) := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact hcard' ▸ squarefree_four_primes Nat.prime_two Nat.prime_three hu hv (by decide) h3u h
    · rw [hcard', mul_right_comm (2 * 3) u v]
      exact squarefree_four_primes Nat.prime_two Nat.prime_three hv hu (by decide) h3v h
  have hnc : ¬ IsMulCommutative G := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact not_isMulCommutative_of_isLeinster_of_card_eq_four_primes
        Nat.prime_two Nat.prime_three hu hv (by decide) h3u h hcard' hL
    · exact not_isMulCommutative_of_isLeinster_of_card_eq_four_primes
        Nat.prime_two Nat.prime_three hv hu (by decide) h3v h (by rw [hcard']; ring) hL
  obtain ⟨M₁, M₂, _, _, hM1_card, hM2_card, hM12, hM1_bot, hM1_top, hM2_bot, hM2_top, hall_idx⟩ :=
    prime_index_subgroups_of_commutator_aux hsq hL (by rw [hD]; omega) Nat.prime_two hv
      (by omega) (by rw [hD, hcard]; ring)
  rw [hD] at hM1_card hM2_card
  have hM1_c : Nat.card (M₁ : Subgroup G) = 6 * u := by rw [hM1_card]; ring
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  have hS1_3 :
      (Finset.univ.filter fun N : NLat G ↦ (Nat.card (N : Subgroup G)).Prime).card = 3 := by
    have mk_s1 : ∀ {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (ha3 : 3 < a) (hab : a < b)
        (hG_eq : Nat.card G = 2 * 3 * a * b),
        (Finset.univ.filter fun N : NLat G ↦ (Nat.card (N : Subgroup G)).Prime).card = 3 :=
      fun {a b} ha hb ha3 hab hG_eq ↦ by
        obtain ⟨S₁, S₂, S₃, hsum, hS1, hS2, hS3, hS3_mem, _, hS1_le, _⟩ :=
          normalSublattice_partition_four_primes Nat.prime_two Nat.prime_three ha hb (by decide)
            ha3 hab hG_eq hnc
        have hS3_eq : S₃ = {M₁, M₂} := Finset.Subset.antisymm
          (fun N hN ↦ by rcases hall_idx N (hS3 N hN) with rfl | rfl <;> simp)
          (fun N hN ↦ by
            rcases Finset.mem_insert.mp hN with h | hN'
            · rw [h]; exact hS3_mem M₁ hM1_bot hM1_top (by
                have hm := (M₁ : Subgroup G).card_mul_index; rw [hM1_c, hcard] at hm
                have hi : (M₁ : Subgroup G).index = v :=
                  Nat.eq_of_mul_eq_mul_left (show 0 < 6 * u by positivity) hm
                rwa [hi])
            · rw [Finset.mem_singleton.mp hN']; exact hS3_mem M₂ hM2_bot hM2_top (by
                have hm := (M₂ : Subgroup G).card_mul_index; rw [hM2_card, hcard] at hm
                have hi : (M₂ : Subgroup G).index = 2 :=
                  Nat.eq_of_mul_eq_mul_left (show 0 < 3 * u * v by positivity) (by rw [hm]; ring)
                rw [hi]; exact Nat.prime_two))
        have hS3_card : S₃.card = 2 := by rw [hS3_eq, Finset.card_pair hM12]
        have hS2_le : S₂.card ≤ 3 := by
          by_contra h4
          rcases normalSubgroupCount_eq_nine_or_twelve_of_four_le_S2 hnc Nat.prime_two
            Nat.prime_three ha hb (by decide) ha3 hab hG_eq hS2 (by omega) with
            ⟨h9, _⟩ | ⟨h12, _⟩ <;> omega
        have hS1_eq : S₁.card = 3 := by omega
        have hmem := mem_S1_iff_of_partition Nat.prime_two Nat.prime_three ha hb (by decide)
          ha3 hab hG_eq hsum hS1 hS2 hS3
        have hfil :
            Finset.univ.filter (fun N : NLat G ↦ (Nat.card (N : Subgroup G)).Prime) = S₁ := by
          ext N; simp [hmem]
        rw [hfil, hS1_eq]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact mk_s1 hu hv h3u hlt hcard'
    · exact mk_s1 hv hu h3v hgt (by rw [hcard']; ring)
  let S1_all := Finset.univ.filter fun N : NLat G ↦ (Nat.card (N : Subgroup G)).Prime
  let I1 := S1_all.image fun N : NLat G ↦ Nat.card (N : Subgroup G)
  have hI1_sub : I1 ⊆ ({3, u, v} : Finset ℕ) := fun d hd ↦ by
    obtain ⟨N, hNS, rfl⟩ := Finset.mem_image.mp hd
    have hNp := (Finset.mem_filter.mp hNS).2
    have hne2 : Nat.card (N : Subgroup G) ≠ 2 := fun h2 ↦ by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨T, hLT⟩ :=
        (IsPGroup.of_card (by rw [h2]; decide : Nat.card (N : Subgroup G) = 2 ^ 1)).exists_le_sylow
      have hT_card : Nat.card T = 2 := by
        rw [T.card_eq_multiplicity, le_antisymm
          ((Nat.squarefree_iff_factorization_le_one Nat.card_pos.ne').mp hsq 2)
          (Nat.prime_two.factorization_pos_of_dvd Nat.card_pos.ne'
            (hcard' ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 3) u) v)), pow_one]
      have hT_sub : Nat.card T.toSubgroup = 2 := hT_card
      exact hT2 T ((Subgroup.eq_of_le_of_card_ge hLT (by rw [h2, hT_sub])) ▸
        mem_normalSublattice_iff.mp N.2)
    rcases prime_dvd_four_primes Nat.prime_two Nat.prime_three hu hv hNp
      (hcard' ▸ card_subgroup_dvd_card (N : Subgroup G)) with h | h | h | h
    · exact absurd h hne2
    · simp [h]
    · simp [h]
    · simp [h]
  have hI1_eq : I1 = {3, u, v} := Finset.eq_of_subset_of_card_le hI1_sub (by
    rw [Finset.card_image_of_injOn (injOn_card_normalSublattice hsq S1_all), hS1_3,
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair huv])
  have ex_prime : ∀ x ∈ ({3, u, v} : Finset ℕ), ∃ T : NLat G, Nat.card (T : Subgroup G) = x :=
    fun x hx ↦ by
      rw [← hI1_eq] at hx; obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨T, rfl⟩
  obtain ⟨T3, hT3⟩ := ex_prime 3 (by simp)
  obtain ⟨Tu, hTu⟩ := ex_prime u (by simp)
  obtain ⟨Tv, hTv⟩ := ex_prime v (by simp)
  have h3u_ne : T3 ≠ Tu := fun h ↦ by rw [h, hTu] at hT3; omega
  have h3v_ne : T3 ≠ Tv := fun h ↦ by rw [h, hTv] at hT3; omega
  have huv_ne : Tu ≠ Tv := fun h ↦ huv (by rw [← hTu, ← hTv, h])
  have hT3u : Nat.card ((T3 ⊔ Tu : NLat G) : Subgroup G) = 3 * u := by
    rw [card_sup_normalSublattice_of_prime hsq (hT3 ▸ Nat.prime_three) (hTu ▸ hu) h3u_ne, hT3, hTu]
  have hT3v : Nat.card ((T3 ⊔ Tv : NLat G) : Subgroup G) = 3 * v := by
    rw [card_sup_normalSublattice_of_prime hsq (hT3 ▸ Nat.prime_three) (hTv ▸ hv) h3v_ne, hT3, hTv]
  have hTuv : Nat.card ((Tu ⊔ Tv : NLat G) : Subgroup G) = u * v := by
    rw [card_sup_normalSublattice_of_prime hsq (hTu ▸ hu) (hTv ▸ hv) huv_ne, hTu, hTv]
  let L10 : List (NLat G) := [⊥, T3, Tu, Tv, T3 ⊔ Tu, T3 ⊔ Tv, Tu ⊔ Tv, M₁, M₂, ⊤]
  have hmap : L10.map (fun N : NLat G ↦ Nat.card (N : Subgroup G)) =
      [1, 3, u, v, 3 * u, 3 * v, u * v, 6 * u, 3 * u * v, 6 * u * v] := by
    simp [L10, hT3, hTu, hTv, hT3u, hT3v, hTuv, hM1_c, hM2_card, hcard]
  have hnodup : L10.Nodup :=
    List.Nodup.of_map (fun N : NLat G ↦ Nat.card (N : Subgroup G))
      (hmap ▸ nodup_ten_list hu hv hu5 hv5 huv)
  have huniv : L10.toFinset = Finset.univ := Finset.eq_univ_of_card L10.toFinset (by
    rw [List.toFinset_card_of_nodup hnodup, ← Nat.card_eq_fintype_card,
      ← Group.normalSubgroupCount_def, hcount]
    simp [L10])
  have hsum := hL.normalSubgroupOrderSum_eq
  rw [Group.normalSubgroupOrderSum_eq_sum, ← huniv,
    sum_toFinset_of_nodup (fun N : NLat G ↦ Nat.card (N : Subgroup G)) L10 hnodup,
    hmap, hcard] at hsum
  simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
  have heq : 2 + 5 * u + 2 * v = u * v := by linarith only [hsum]
  by_cases hv5_eq : v = 5
  · subst hv5_eq; omega
  · by_cases hv7_eq : v = 7
    · subst hv7_eq; have hu8 : u = 8 := by linarith only [heq]
      exact absurd (hu8 ▸ hu) (by decide)
    · have hv11 : 11 ≤ v := prime_ge_eleven hv (by
        have : v ≠ 6 := fun h ↦ absurd (h ▸ hv) (by decide)
        have : v ≠ 4 := fun h ↦ absurd (h ▸ hv) (by decide); omega)
      nlinarith only [heq, hu5, hv11]

private lemma rem_923_b {G : Type*} [Group G] {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hr3 : 3 < r) (hrs : r < s) (hcard : Nat.card G = 2 * 3 * r * s)
    (hcount : Group.normalSubgroupCount G = 10) (hL : Group.IsLeinster G)
    (hT2 : ∀ T : Sylow 2 G, ¬ (T : Subgroup G).Normal) : False := by
  classical
  have _ := hL.finite
  have hr5 := prime_ge_five hr hr3; have hs7 := prime_ge_seven hs (by omega)
  have hs5 : 5 ≤ s := by omega
  have hsq : Squarefree (Nat.card G) :=
    hcard ▸ squarefree_four_primes Nat.prime_two Nat.prime_three hr hs (by decide) hr3 hrs
  have hnc := not_isMulCommutative_of_isLeinster_of_card_eq_four_primes
    Nat.prime_two Nat.prime_three hr hs (by decide) hr3 hrs hcard hL
  have hmin : (Nat.card G).minFac = 2 := by
    have hne1 : Nat.card G ≠ 1 := by rw [hcard]; nlinarith only [hr5, hs7]
    have hm := Nat.minFac_prime hne1
    have hle := Nat.minFac_le_of_dvd (by decide)
      (hcard ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 3) r) s)
    have := hm.two_le; omega
  obtain ⟨N₃rs, hN3rs_n, hN3rs_mul⟩ := exists_normal_complement_of_minFac hsq Nat.prime_two hmin
  have _ := hN3rs_n
  have hN3rs_c : Nat.card N₃rs = 3 * r * s :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hN3rs_mul, hcard]; ring)
  have hN3rs_i : N₃rs.index = 2 := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := N₃rs))
    (by rw [N₃rs.card_mul_index, hN3rs_c, hcard]; ring)
  have hD_dvd : Nat.card (_root_.commutator G) ∣ 3 * r * s :=
    hN3rs_c ▸ card_dvd_of_le (commutator_le_of_prime_index N₃rs (hN3rs_i ▸ Nat.prime_two))
  have hD_ne : _root_.commutator G ≠ ⊥ := fun h ↦ hnc ((_root_.commutator_eq_bot_iff G).mp h)
  have hnot_rs : ∀ {a u : ℕ}, a.Prime → u.Prime → a ≠ 2 → a ≠ 3 → u ≠ 2 → u ≠ 3 → a ≠ u →
      Nat.card G = a * 2 * 3 * u → Nat.card (_root_.commutator G) = a → False :=
    fun {a _} ha hu ha2 ha3 hu2 hu3 hau hG_eq hDa ↦ by
      obtain ⟨K, _, heq⟩ := exists_prime_normal_of_tau_ten_commutator_prime hL ha Nat.prime_two
        Nat.prime_three hu ha2 ha3 hau (by decide) hu2.symm hu3.symm hG_eq hcount hDa
      linarith only [heq, ha.pos]
  rcases dvd_three_primes_cases Nat.prime_three hr hs hD_dvd with
    h1 | h3 | hr' | hs' | h3r | h3s | hrs' | h3rs
  · exact hD_ne (eq_bot_of_card_eq _ h1)
  · have hsqN : Squarefree (Nat.card N₃rs) := by
      have hc1 := (Nat.coprime_primes Nat.prime_three hr).mpr hr3.ne
      have hc2 := ((Nat.coprime_primes Nat.prime_three hs).mpr (by omega)).mul_left
        ((Nat.coprime_primes hr hs).mpr hrs.ne)
      rw [hN3rs_c, Nat.squarefree_mul hc2, Nat.squarefree_mul hc1]
      exact ⟨⟨Nat.prime_three.squarefree, hr.squarefree⟩, hs.squarefree⟩
    have hminN : (Nat.card N₃rs).minFac = 3 := by
      have hne1 : Nat.card N₃rs ≠ 1 := by rw [hN3rs_c]; nlinarith only [hr5, hs7]
      have hm := Nat.minFac_prime hne1
      have hle := Nat.minFac_le_of_dvd (by decide)
        (hN3rs_c ▸ dvd_mul_of_dvd_left (dvd_mul_right 3 r) s)
      have hm_dvd : (Nat.card N₃rs).minFac ∣ 3 * r * s :=
        Nat.dvd_trans (Nat.minFac_dvd (Nat.card N₃rs)) hN3rs_c.dvd
      rcases (hm.dvd_mul).mp hm_dvd with h3r' | hs''
      · rcases (hm.dvd_mul).mp h3r' with h3' | hr''
        · exact (Nat.prime_dvd_prime_iff_eq hm Nat.prime_three).mp h3'
        · have := (Nat.prime_dvd_prime_iff_eq hm hr).mp hr''; omega
      · have := (Nat.prime_dvd_prime_iff_eq hm hs).mp hs''; omega
    obtain ⟨N₀, _, hN0_mul⟩ := exists_normal_complement_of_minFac hsqN Nat.prime_three hminN
    have hN0_c : Nat.card N₀ = r * s := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      (by rw [hN0_mul, hN3rs_c]; ring)
    have hNrs_n : (N₀.map N₃rs.subtype).Normal := ⟨fun x hx g ↦ by
      obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hx
      let α : N₃rs ≃* N₃rs := ⟨⟨fun u ↦ ⟨g * u * g⁻¹, hN3rs_n.conj_mem _ u.2 g⟩,
        fun u ↦ ⟨g⁻¹ * u * g, by simpa [inv_inv] using hN3rs_n.conj_mem _ u.2 g⁻¹⟩,
        fun _ ↦ Subtype.ext (by simp [mul_assoc]), fun _ ↦ Subtype.ext (by simp [mul_assoc])⟩,
        fun _ _ ↦ Subtype.ext (by simp [mul_assoc])⟩
      have _ : (N₀.map α.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ α.surjective
      have hN0_eq : N₀.map α.toMonoidHom = N₀ :=
        Subgroup.eq_of_normal_of_card_eq_of_squarefree hsqN
          (Subgroup.card_map_of_injective α.injective)
      exact Subgroup.mem_map.mpr ⟨α m, hN0_eq ▸ Subgroup.mem_map_of_mem _ hm, rfl⟩⟩
    have hNrs_c : Nat.card ↥(N₀.map N₃rs.subtype) = r * s :=
      (Subgroup.card_map_of_injective N₃rs.subtype_injective).trans hN0_c
    obtain ⟨Ps, hPs_n, hPs_c⟩ := exists_normal_of_normal_two_primes hNrs_n hr hs hrs hNrs_c
    have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
    have _ := finite_normalSublattice (G ⧸ _root_.commutator G)
    have _ := Fintype.ofFinite (NLat (G ⧸ _root_.commutator G))
    have hQ_cyc : IsCyclic (G ⧸ _root_.commutator G) :=
      Group.isCyclic_abelianization_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le
    have hQ_c : Nat.card (G ⧸ _root_.commutator G) = 2 * r * s := Nat.eq_of_mul_eq_mul_left
      (by decide : 0 < 3) (by
        have hm := (_root_.commutator G).card_mul_index
        rw [index_eq_card, h3, hcard] at hm; linarith only [hm])
    let iso := QuotientGroup.normalSublatticeOrderIsoIci (_root_.commutator G)
    let IciD : Finset (NLat G) :=
      Finset.univ.image (fun K : NLat (G ⧸ _root_.commutator G) ↦ (iso K).1)
    have hIci8 : IciD.card = 8 := by
      rw [Finset.card_image_of_injOn (fun _ _ _ _ h ↦ iso.injective (Subtype.ext h)),
        Finset.card_univ, ← Nat.card_eq_fintype_card, ← Group.normalSubgroupCount_def]
      exact normalSubgroupCount_of_cyclic_three_primes hQ_cyc Nat.prime_two hr hs (by omega)
        (by omega) hrs.ne hQ_c
    have hnot_ici : ∀ N : NLat G, ¬ 3 ∣ Nat.card (N : Subgroup G) → N ∉ IciD :=
      fun N hnd him ↦ by
        obtain ⟨K, _, hK⟩ := Finset.mem_image.mp him
        have hle : _root_.commutator G ≤ (N : Subgroup G) := hK ▸ Set.mem_Ici.mp (iso K).2
        exact hnd (h3 ▸ card_dvd_of_le hle)
    let LNrs : NLat G := ⟨N₀.map N₃rs.subtype, mem_normalSublattice_iff.mpr hNrs_n⟩
    let LPs : NLat G := ⟨Ps, mem_normalSublattice_iff.mpr hPs_n⟩
    have h3_nd_1 : ¬ 3 ∣ Nat.card ((⊥ : NLat G) : Subgroup G) := by rw [card_nlat_bot]; decide
    have h3_nd_rs : ¬ 3 ∣ Nat.card (LNrs : Subgroup G) := by
      change ¬ 3 ∣ Nat.card ↥(N₀.map N₃rs.subtype); rw [hNrs_c]
      intro h; rcases Nat.prime_three.dvd_mul.mp h with h' | h'
      · exact hr3.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h')
      · exact (hr3.trans hrs).ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp h')
    have h3_nd_s : ¬ 3 ∣ Nat.card (LPs : Subgroup G) := by
      change ¬ 3 ∣ Nat.card Ps; rw [hPs_c]
      intro h; exact (hr3.trans hrs).ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp h)
    have hne_rs_1 : LNrs ≠ ⊥ := normalSublattice_ne_bot_of_one_lt_card
      (by change 1 < Nat.card ↥(N₀.map N₃rs.subtype); rw [hNrs_c]; nlinarith only [hr5, hs7])
    have hne_s_1 : LPs ≠ ⊥ := normalSublattice_ne_bot_of_one_lt_card
      (by change 1 < Nat.card Ps; rw [hPs_c]; omega)
    have hne_s_rs : LPs ≠ LNrs := fun h ↦ by
      have := congrArg (fun M : NLat G ↦ Nat.card (M : Subgroup G)) h
      change Nat.card Ps = Nat.card ↥(N₀.map N₃rs.subtype) at this
      rw [hPs_c, hNrs_c] at this; nlinarith only [this, hr5, hs7]
    have h11_le : (insert LPs (insert LNrs (insert (⊥ : NLat G) IciD))).card = 11 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_s_rs, hne_s_1, hnot_ici LPs h3_nd_s]),
        Finset.card_insert_of_notMem (by simp [hne_rs_1, hnot_ici LNrs h3_nd_rs]),
        Finset.card_insert_of_notMem (hnot_ici ⊥ h3_nd_1), hIci8]
    have hle10 := Finset.card_le_univ (insert LPs (insert LNrs (insert (⊥ : NLat G) IciD)))
    rw [h11_le, ← Nat.card_eq_fintype_card, ← Group.normalSubgroupCount_def, hcount] at hle10
    omega
  · exact hnot_rs hr hs (by omega) hr3.ne' (by omega) (by omega) hrs.ne (by rw [hcard]; ring) hr'
  · exact hnot_rs hs hr (by omega) (by omega) (by omega) hr3.ne' hrs.ne' (by rw [hcard]; ring) hs'
  · exact no_three_mul_commutator_tau10 hr hs hr5 hs5 hrs.ne (by rw [hcard]) h3r hcount hL hT2
  · exact no_three_mul_commutator_tau10 hs hr hs5 hr5 hrs.ne'
      (by rw [hcard]; ring) h3s hcount hL hT2
  · have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
    obtain ⟨v, M₁, M₂, _, _, hvD, _, _, hM1_c, hM2_c,
        hM12, hM1_bot, hM1_top, hM2_bot, hM2_top, _⟩ :=
      prime_index_subgroups_of_commutator_two_primes Nat.prime_two Nat.prime_three hr hs
        (by decide) hr3 hrs hcard hL (Or.inr (Or.inr hrs'))
    rw [hrs'] at hvD hM1_c hM2_c
    have hv_eq : v = 3 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.eq_of_mul_eq_mul_right (mul_pos hr.pos hs.pos) (by linarith only [hvD]))
    subst hv_eq
    let LD : NLat G := ⟨_root_.commutator G, mem_normalSublattice_iff.mpr inferInstance⟩
    have hD_bot : LD ≠ ⊥ := normalSublattice_ne_bot_of_one_lt_card
      (by change 1 < Nat.card (_root_.commutator G); rw [hrs']; nlinarith only [hr5, hs5])
    have hD_top : LD ≠ ⊤ := normalSublattice_ne_top_of_card_lt (by
      change Nat.card (_root_.commutator G) < Nat.card G
      rw [hrs', hcard]; nlinarith only [hr5, hs5])
    have mkD : ∀ {M : NLat G} {k : ℕ}, Nat.card (M : Subgroup G) = r * s * k → 2 ≤ k → LD ≠ M :=
      fun {M k} hMk hk h ↦ by
        have hc := congrArg (fun L : NLat G ↦ Nat.card (L : Subgroup G)) h
        change Nat.card (_root_.commutator G) = Nat.card (M : Subgroup G) at hc
        rw [hrs', hMk] at hc
        have := Nat.eq_of_mul_eq_mul_left (mul_pos hr.pos hs.pos)
          (hc.symm.trans (mul_one (r * s)).symm); omega
    have hD_M1 := mkD hM1_c (by decide); have hD_M2 := mkD hM2_c (by decide)
    have hbot_top :=
      normalSublattice_bot_ne_top (G := G) (by rw [hcard]; nlinarith only [hr5, hs5])
    let S5 : Finset (NLat G) := {⊥, LD, M₁, M₂, ⊤}
    have hsum_le : ∑ N ∈ S5, Nat.card (N : Subgroup G) ≤ Group.normalSubgroupOrderSum G := by
      rw [Group.normalSubgroupOrderSum_eq_sum]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hS5_sum : ∑ N ∈ S5, Nat.card (N : Subgroup G) = 1 + 12 * (r * s) := by
      rw [Finset.sum_insert (by simp [hD_bot.symm, hM1_bot.symm, hM2_bot.symm, hbot_top]),
        Finset.sum_insert (by simp [hD_M1, hD_M2, hD_top]),
        Finset.sum_insert (by simp [hM12, hM1_top]), Finset.sum_pair hM2_top,
        card_nlat_bot, card_nlat_top, show Nat.card (LD : Subgroup G) = r * s from hrs',
        hM1_c, hM2_c, hcard]; ring
    rw [hL.normalSubgroupOrderSum_eq, hcard, hS5_sum] at hsum_le
    nlinarith only [hr5, hs5, hsum_le]
  · exact not_commutator_eq_qrs_of_tau_ten Nat.prime_two Nat.prime_three hr hs (by decide) hr3 hrs
      hcard hcount hL h3rs

private lemma rem_923_d {G : Type*} [Group G] {q r s : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hq5 : 5 ≤ q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = 2 * q * r * s) (hcount : Group.normalSubgroupCount G = 10)
    (hL : Group.IsLeinster G) :
    Nat.card (_root_.commutator G) = q * r ∨
      Nat.card (_root_.commutator G) = q * s ∨ Nat.card (_root_.commutator G) = r * s := by
  classical
  have _ := hL.finite
  have hq2 : 2 < q := by omega
  have hr7 := prime_ge_seven hr (by omega); have hs11 := prime_ge_eleven hs (by omega)
  have hsq : Squarefree (Nat.card G) :=
    hcard ▸ squarefree_four_primes Nat.prime_two hq hr hs hq2 hqr hrs
  have hnc := not_isMulCommutative_of_isLeinster_of_card_eq_four_primes
    Nat.prime_two hq hr hs hq2 hqr hrs hcard hL
  have hmin : (Nat.card G).minFac = 2 := by
    have h16 : 16 ≤ 2 * q * r * s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hq.two_le) hr.two_le) hs.two_le
    have hne1 : Nat.card G ≠ 1 := by rw [hcard]; omega
    have hm := Nat.minFac_prime hne1
    have hle := Nat.minFac_le_of_dvd (by decide)
      (hcard ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 q) r) s)
    have := hm.two_le; omega
  obtain ⟨N₀, hN0n, hN0_mul⟩ := exists_normal_complement_of_minFac hsq Nat.prime_two hmin
  have _ := hN0n
  have hN0_c : Nat.card N₀ = q * r * s :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hN0_mul, hcard]; ring)
  have hN0_i : N₀.index = 2 := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := N₀))
    (by rw [N₀.card_mul_index, hN0_c, hcard]; ring)
  have hD_dvd : Nat.card (_root_.commutator G) ∣ q * r * s :=
    hN0_c ▸ card_dvd_of_le (commutator_le_of_prime_index N₀ (hN0_i ▸ Nat.prime_two))
  have hD_ne : _root_.commutator G ≠ ⊥ := fun h ↦ hnc ((_root_.commutator_eq_bot_iff G).mp h)
  have hnot_prime : ∀ {a u v : ℕ}, a.Prime → u.Prime → v.Prime → 5 ≤ a → 5 ≤ u → 7 ≤ v →
      a ≠ u → a ≠ v → u < v → Nat.card G = a * 2 * u * v →
      Nat.card (_root_.commutator G) = a → False :=
    fun {a u v} ha hu hv ha5 hu5 hv7 hau hav huv hG_eq hDa ↦ by
      obtain ⟨K, hK_mem, heq⟩ := exists_prime_normal_of_tau_ten_commutator_prime hL ha Nat.prime_two
        hu hv (by omega) hau hav (by omega) (by omega) huv.ne hG_eq hcount hDa
      have h_eq : 1 + Nat.card (K : Subgroup G) + 3 * a * u + 3 * a * v + 3 * a = a * u * v := by
        linarith only [heq]
      by_cases hK2 : Nat.card (K : Subgroup G) = 2
      · rw [hK2] at h_eq
        have ha_dvd3 : a ∣ 3 := (Nat.dvd_add_left ⟨3 * u + 3 * v + 3, by ring⟩).mp
          ⟨u * v, calc 3 + a * (3 * u + 3 * v + 3)
              = 1 + 2 + 3 * a * u + 3 * a * v + 3 * a := by ring
            _ = a * (u * v) := by rw [h_eq]; ring⟩
        have := Nat.le_of_dvd (by decide) ha_dvd3; omega
      · have hk_le : Nat.card (K : Subgroup G) ≤ v := by
          rcases hK_mem with h | h | h
          · exact absurd h hK2
          · rw [h]; omega
          · rw [h]
        by_cases hu5_eq : u = 5
        · subst hu5_eq
          have ha7 : 7 ≤ a := prime_ge_seven ha (by omega)
          have h2av : 1 + Nat.card (K : Subgroup G) + 18 * a = 2 * a * v := by linarith only [h_eq]
          by_cases hv11 : 11 ≤ v
          · nlinarith only [h2av, hk_le, ha7, hv11]
          · have hv7_eq : v = 7 := by
              by_contra hv7'
              have hlt11 : 11 ≤ v := prime_ge_eleven hv (by
                have : v ≠ 8 := fun h ↦ absurd (h ▸ hv) (by decide)
                have : v ≠ 9 := fun h ↦ absurd (h ▸ hv) (by decide)
                have : v ≠ 10 := fun h ↦ absurd (h ▸ hv) (by decide)
                omega)
              exact hv11 hlt11
            subst hv7_eq
            linarith only [h2av]
        · have hu7 : 7 ≤ u := prime_ge_seven hu (by omega)
          have hv11 : 11 ≤ v := prime_ge_eleven hv (by omega)
          have huv_le : 3 * u + 3 ≤ 3 * v := by omega
          have h1 : a * u * v ≤ 1 + v + 3 * a * u + 3 * a * v + 3 * a := by
            linarith only [h_eq, hk_le]
          have h2 : 3 * a * u + 3 * a ≤ 3 * a * v := by
            have := Nat.mul_le_mul_left a huv_le; linarith only [this]
          have h3 : 7 * (a * v) ≤ a * u * v := calc
            7 * (a * v) ≤ u * (a * v) := Nat.mul_le_mul_right (a * v) hu7
            _ = a * u * v := by ring
          have h4 : 1 + v < a * v := calc
            1 + v < 5 * v := by omega
            _ ≤ a * v := Nat.mul_le_mul_right v ha5
          linarith only [h1, h2, h3, h4]
  rcases dvd_three_primes_cases hq hr hs hD_dvd with
    h1 | hq' | hr' | hs' | hqr' | hqs' | hrs' | hqrs'
  · exact absurd (eq_bot_of_card_eq _ h1) hD_ne
  · exact (hnot_prime hq hr hs hq5 (by omega) (by omega) hqr.ne (by omega) hrs
      (by rw [hcard]; ring) hq').elim
  · exact (hnot_prime hr hq hs (by omega) hq5 (by omega) hqr.ne' hrs.ne (hqr.trans hrs)
      (by rw [hcard]; ring) hr').elim
  · exact (hnot_prime hs hq hr (by omega) hq5 hr7 (by omega) hrs.ne' hqr
      (by rw [hcard]; ring) hs').elim
  · exact Or.inl hqr'
  · exact Or.inr (Or.inl hqs')
  · exact Or.inr (Or.inr hrs')
  · exact (not_commutator_eq_qrs_of_tau_ten Nat.prime_two hq hr hs hq2 hqr hrs hcard hcount hL
      hqrs').elim

/-- Structural properties of a Leinster group $G$ of order $pqrs$ ($p < q < r < s$ primes) having
exactly $10$ normal subgroups: $p = 2$, $3 \nmid |G|$, $T_2 \not\triangleleft G$, and
$|[G, G]| \in \{qr, qs, rs\}$. -/
theorem rem_923 {G : Type*} [Group G] {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s)
    (hcount : Group.normalSubgroupCount G = 10) (hL : Group.IsLeinster G) :
    p = 2 ∧ ¬ 3 ∣ Nat.card G ∧ (∀ T : Sylow 2 G, ¬ (T : Subgroup G).Normal) ∧
      (Nat.card (_root_.commutator G) = q * r ∨
        Nat.card (_root_.commutator G) = q * s ∨
        Nat.card (_root_.commutator G) = r * s) := by
  have hp2 := rem_923_a hp hq hr hs hpq hqr hrs hcard hcount hL
  subst hp2
  have hT2 := rem_923_c_of_p2 hq hr hs hpq hqr hrs hcard hcount hL
  have hndvd3 : ¬ 3 ∣ Nat.card G := fun h3 ↦ by
    have hq3 := prime_three_of_dvd_mul_lt hq hr hs hqr hrs
      ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬ 3 ∣ 2)).dvd_of_dvd_mul_left
        (show 3 ∣ 2 * (q * r * s) from by rw [← mul_assoc, ← mul_assoc, ← hcard]; exact h3))
      (by omega)
    subst hq3
    exact rem_923_b hr hs hqr hrs hcard hcount hL hT2
  have hq3 : q ≠ 3 := fun h3 ↦ hndvd3 (hcard ▸ h3 ▸
    (dvd_mul_left 3 2).trans ((dvd_mul_right _ r).trans (dvd_mul_right _ s)))
  have hq5 := prime_ge_five hq (by omega)
  exact ⟨rfl, hndvd3, hT2, rem_923_d hq hr hs hq5 hqr hrs hcard hcount hL⟩

end Remark923

section MainResults

private lemma prime_ge_five' {a : ℕ} (ha : a.Prime) (h : 3 < a) : 5 ≤ a := by
  by_contra hlt; interval_cases a; exact absurd ha (by decide)
private lemma prime_ge_seven' {a : ℕ} (ha : a.Prime) (h : 5 < a) : 7 ≤ a := by
  by_contra hlt; interval_cases a; exact absurd ha (by decide)
private lemma prime_ge_eleven' {a : ℕ} (ha : a.Prime) (h : 7 < a) : 11 ≤ a := by
  by_contra hlt; interval_cases a <;> exact absurd ha (by decide)

/-- No group of squarefree order $pqrs$ ($p < q < r < s$ primes) with exactly $10$ normal subgroups
is a Leinster group. -/
theorem lem_757 {G : Type*} [Group G] {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) (hcount : Group.normalSubgroupCount G = 10) :
    ¬ Group.IsLeinster G := by
  intro hL; have _ := hL.finite
  obtain ⟨rfl, hndvd3, _, hD⟩ := rem_923 hp hq hr hs hpq hqr hrs hcard hcount hL
  have hq3 : q ≠ 3 := fun h3 ↦ hndvd3 (hcard ▸ h3 ▸
    (dvd_mul_left 3 2).trans ((dvd_mul_right _ r).trans (dvd_mul_right _ s)))
  have hq5 := prime_ge_five' hq (by omega)
  have hr7 := prime_ge_seven' hr (by omega)
  have hs11 := prime_ge_eleven' hs (by omega)
  have h770 : 770 ≤ Nat.card G := by
    rw [hcard]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hq5) hr7) hs11
  have hbound := pqrs_orderSum_bound_two_primes_commutator hq hr hs hq5 hqr hrs hcard hL hD
  rw [hL.normalSubgroupOrderSum_eq, hcount] at hbound
  omega

/-- **Theorem 3.9** (`\label{711}`): No group of squarefree order $pqrs$ ($p < q < r < s$ primes)
is a Leinster group. -/
theorem thm_711 {G : Type*} [Group G] {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) : ¬ Group.IsLeinster G := by
  intro hL
  obtain ⟨h8, h10⟩ := lem_52 hp hq hr hs hpq hqr hrs hcard hL
  interval_cases hτ : Group.normalSubgroupCount G
  · exact lem_511 hp hq hr hs hpq hqr hrs hcard hτ hL
  · exact lem_257 hp hq hr hs hpq hqr hrs hcard hτ hL
  · exact lem_757 hp hq hr hs hpq hqr hrs hcard hτ hL

/-- **Proposition 3.10** (`\label{911}`): If $G$ is a Leinster group of order $p^3 q$ for primes
$p, q$, then $G \cong C_7 \rtimes C_8$ (`Group.leinsterFiftySix`). -/
theorem prop_911 {G : Type*} [Group G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcard : Nat.card G = p ^ 3 * q) (hL : Group.IsLeinster G) :
    Nonempty (G ≃* Group.leinsterFiftySix) :=
  Group.isMulEquiv_leinsterFiftySix_of_isLeinster_of_card_eq_prime_cube_mul_prime hp hq hcard hL

private lemma sort2_mul {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    ∃ x y, x.Prime ∧ y.Prime ∧ x ≤ y ∧ x * y = a * b := by
  rcases le_total a b with h | h
  · exact ⟨a, b, ha, hb, h, rfl⟩
  · exact ⟨b, a, hb, ha, h, mul_comm b a⟩

private lemma sort3_mul {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    ∃ x y z, x.Prime ∧ y.Prime ∧ z.Prime ∧ x ≤ y ∧ y ≤ z ∧ x * y * z = a * b * c := by
  obtain ⟨u, v, hu, hv, huv, huv_eq⟩ := sort2_mul ha hb
  rcases le_total c u with hcu | huc
  · exact ⟨c, u, v, hc, hu, hv, hcu, huv, by rw [← huv_eq]; ring⟩
  · rcases le_total c v with hcv | hvc
    · exact ⟨u, c, v, hu, hc, hv, huc, hcv, by rw [← huv_eq]; ring⟩
    · exact ⟨u, v, c, hu, hv, hc, huv, hvc, by rw [← huv_eq]⟩

private lemma sort4_mul {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) :
    ∃ x y z w, x.Prime ∧ y.Prime ∧ z.Prime ∧ w.Prime ∧
      x ≤ y ∧ y ≤ z ∧ z ≤ w ∧ x * y * z * w = a * b * c * d := by
  obtain ⟨u, v, w, hu, hv, hw, huv, hvw, h_eq⟩ := sort3_mul ha hb hc
  rcases le_total d u with hdu | hud
  · exact ⟨d, u, v, w, hd, hu, hv, hw, hdu, huv, hvw, by rw [← h_eq]; ring⟩
  · rcases le_total d v with hdv | hvd
    · exact ⟨u, d, v, w, hu, hd, hv, hw, hud, hdv, hvw, by rw [← h_eq]; ring⟩
    · rcases le_total d w with hdw | hwd
      · exact ⟨u, v, d, w, hu, hv, hd, hw, huv, hvd, hdw, by rw [← h_eq]; ring⟩
      · exact ⟨u, v, w, d, hu, hv, hw, hd, huv, hvw, hwd, by rw [← h_eq]⟩

/-- **Conclusion 3.11**: For any primes $p, q, r, s$ (not necessarily
distinct), any Leinster group $G$ of order $pqrs$ is either isomorphic to $C_7 \rtimes C_8$,
$Q_{20} \times C_{19}$, or $Q_{28} \times C_{13}$, or lies in the remaining open exponent
patterns $a b^2 c$ or $a b c^2$ ($a < b < c$ primes). -/
theorem concl_1711 {G : Type*} [Group G] {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hcard : Nat.card G = p * q * r * s) (hL : Group.IsLeinster G) :
    Nonempty (G ≃* Group.leinsterFiftySix) ∨
      Nonempty (G ≃* QuaternionGroup 5 × Multiplicative (ZMod 19)) ∨
      Nonempty (G ≃* QuaternionGroup 7 × Multiplicative (ZMod 13)) ∨
      (∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a < b ∧ b < c ∧
        (Nat.card G = a * b ^ 2 * c ∨ Nat.card G = a * b * c ^ 2)) := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, hxy, hyz, hzw, h_eq⟩ := sort4_mul hp hq hr hs
  have hG_xyzw : Nat.card G = x * y * z * w := hcard.trans h_eq.symm
  rcases eq_or_lt_of_le hxy with rfl | hxy'
  · rcases eq_or_lt_of_le hyz with rfl | hyz'
    · rcases eq_or_lt_of_le hzw with rfl | hzw'
      · exact (Group.not_isLeinster_of_card_eq_prime_pow (k := 4) hx
          (by rw [hG_xyzw]; ring) hL).elim
      · exact Or.inl (prop_911 hx hw (by rw [hG_xyzw]; ring) hL)
    · rcases eq_or_lt_of_le hzw with rfl | hzw'
      · exact (Group.not_isLeinster_of_card_eq_prime_sq_mul_prime_sq hx hz
          (by rw [hG_xyzw]; ring) hL).elim
      · rcases thm_56 hx hz hw hyz' hzw' (by rw [hG_xyzw]; ring) hL with h20 | h28
        · exact Or.inr (Or.inl h20)
        · exact Or.inr (Or.inr (Or.inl h28))
  · rcases eq_or_lt_of_le hyz with rfl | hyz'
    · rcases eq_or_lt_of_le hzw with rfl | hzw'
      · exact Or.inl (prop_911 hy hx (by rw [hG_xyzw]; ring) hL)
      · exact Or.inr (Or.inr (Or.inr ⟨x, y, w, hx, hy, hw, hxy', hzw',
          Or.inl (by rw [hG_xyzw]; ring)⟩))
    · rcases eq_or_lt_of_le hzw with rfl | hzw'
      · exact Or.inr (Or.inr (Or.inr ⟨x, y, z, hx, hy, hz, hxy', hyz',
          Or.inr (by rw [hG_xyzw]; ring)⟩))
      · exact (thm_711 hx hy hz hw hxy' hyz' hzw' hG_xyzw hL).elim

/-- **Conclusion 3.11 (Summary)**: Bundled summary of the settled Leinster group
classifications for prime products $p^4$, $p^2 q^2$, $p^3 q$, $p^2 q r$ ($p < q < r$), and
$p q r s$ ($p < q < r < s$). -/
theorem concl_1711_summary {G : Type*} [Group G] :
    (∀ {p : ℕ}, p.Prime → Nat.card G = p ^ 4 → ¬ Group.IsLeinster G) ∧
      (∀ {p q : ℕ}, p.Prime → q.Prime → Nat.card G = p ^ 2 * q ^ 2 → ¬ Group.IsLeinster G) ∧
      (∀ {p q : ℕ}, p.Prime → q.Prime → Nat.card G = p ^ 3 * q → Group.IsLeinster G →
        Nonempty (G ≃* Group.leinsterFiftySix)) ∧
      (∀ {p q r : ℕ}, p.Prime → q.Prime → r.Prime → p < q → q < r →
        Nat.card G = p ^ 2 * q * r → Group.IsLeinster G →
        Nonempty (G ≃* QuaternionGroup 5 × Multiplicative (ZMod 19)) ∨
          Nonempty (G ≃* QuaternionGroup 7 × Multiplicative (ZMod 13))) ∧
      (∀ {p q r s : ℕ}, p.Prime → q.Prime → r.Prime → s.Prime →
        p < q → q < r → r < s → Nat.card G = p * q * r * s → ¬ Group.IsLeinster G) :=
  ⟨fun hp hc ↦ Group.not_isLeinster_of_card_eq_prime_pow (k := 4) hp hc,
   fun hp hq hc ↦ Group.not_isLeinster_of_card_eq_prime_sq_mul_prime_sq hp hq hc,
   fun hp hq hc hL ↦ prop_911 hp hq hc hL,
   fun hp hq hr hpq hqr hc hL ↦ thm_56 hp hq hr hpq hqr hc hL,
   fun hp hq hr hs hpq hqr hrs hc ↦ thm_711 hp hq hr hs hpq hqr hrs hc⟩

end MainResults

end Papers.arxiv_1911_04829

end
