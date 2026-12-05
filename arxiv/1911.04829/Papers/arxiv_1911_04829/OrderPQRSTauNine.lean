module

public import PaperLib.GroupTheory.Finite.LeinsterGroup
public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Papers.arxiv_1911_04829.OrderPQRSAnalysis
import Papers.arxiv_1911_04829.OrderPQRSBase
import Papers.arxiv_1911_04829.OrderPQRSBound
import Papers.arxiv_1911_04829.OrderPQRSHelpers

/-!
# Section 3 (Part 2): Groups of Order $pqrs$ with $\tau(G) = 9$ (`arXiv:1911.04829`)

Formalization of Remark 3.5 (`\label{rem123}`) and Lemma 3.6 (`\label{257}`) of Sekhar Jyoti
Baishya, *On Leinster groups of order $pqrs$* (`arXiv:1911.04829v1`, `CC0 1.0`), inside
`namespace Papers.arxiv_1911_04829` using standard Lean axioms only.

## Main declarations

* `Papers.arxiv_1911_04829.rem_123`: structural characterization when $\tau(G) = 9$.
* `Papers.arxiv_1911_04829.lem_257`: non-existence of Leinster groups of order $pqrs$ with
  $\tau(G) = 9$.
-/

public section

namespace Papers.arxiv_1911_04829

private abbrev NLat (G : Type*) [Group G] := Subgroup.normalSublattice G

section Remark123
open Subgroup (mem_normalSublattice_iff card_subgroup_dvd_card index_dvd_card
  card_inf_eq_gcd_of_squarefree eq_bot_of_card_eq eq_top_of_card_eq card_dvd_of_le
  card_bot card_top)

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

private lemma rem_123_a {G : Type*} [Group G] {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) (hcount : Group.normalSubgroupCount G = 9)
    (hL : Group.IsLeinster G) : p = 2 := by
  by_contra hp2
  have := hp.two_le
  have heven := Group.even_normalSubgroupCount_of_isLeinster_of_odd hL (by
    rw [hcard]
    exact (((hp.odd_of_ne_two hp2).mul (hq.odd_of_ne_two (by omega))).mul
      (hr.odd_of_ne_two (by omega))).mul (hs.odd_of_ne_two (by omega)))
  rw [hcount] at heven; revert heven; decide

private lemma rem_123_b {G : Type*} [Group G] {q r s : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hq2 : 2 < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = 2 * q * r * s) (hcount : Group.normalSubgroupCount G = 9)
    (hL : Group.IsLeinster G) : ∀ T : Sylow 2 G, ¬ (T : Subgroup G).Normal := by
  intro T hTn
  have _ := hL.finite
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
  obtain ⟨N, _, hcomp⟩ :=
    Group.exists_normal_complement_of_isCyclic_sylow_minFac hmin T (isCyclic_of_prime_card hT_card)
  have hN_card : Nat.card N = q * r * s := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    (by have hm := hcomp.card_mul_card; rw [hT_sub, hcard] at hm; linarith only [hm])
  have hcop : (Nat.card N).Coprime (Nat.card T.toSubgroup) := by
    rw [hN_card, hT_sub]
    exact ((Nat.coprime_two_right.mpr (hq.odd_of_ne_two hq2.ne')).mul_left
      (Nat.coprime_two_right.mpr (hr.odd_of_ne_two (by omega)))).mul_left
      (Nat.coprime_two_right.mpr (hs.odd_of_ne_two (by omega)))
  have hτ := Group.normalSubgroupCount_eq_mul_of_normal_isComplement hcomp hcop
  have hτT : Group.normalSubgroupCount ↥T.toSubgroup = 2 :=
    (Group.normalSubgroupCount_eq_two_iff_isSimpleGroup _).mpr (by
      have _ : Nontrivial T.toSubgroup :=
        Finite.one_lt_card_iff_nontrivial.mp (by rw [hT_sub]; decide)
      exact ⟨fun M _ ↦ ((Nat.dvd_prime Nat.prime_two).mp (by
        have hd := card_subgroup_dvd_card M; rw [hT_sub] at hd; exact hd)).imp
        (eq_bot_of_card_eq M) (fun h ↦ eq_top_of_card_eq M (h.trans hT_sub.symm))⟩)
  change Group.normalSubgroupCount G =
    Group.normalSubgroupCount ↥N * Group.normalSubgroupCount ↥T.toSubgroup at hτ
  rw [hcount, hτT] at hτ; omega

private lemma sum_six_subset_le {q r s : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hq2 : 2 < q) (hqr : q < r) (hrs : r < s) {I : Finset ℕ}
    (hI : I ⊆ ({2, q, r, s, 2 * q, 2 * r, 2 * s, q * r, q * s, r * s} : Finset ℕ))
    (hI6 : I.card = 6) :
    ∑ x ∈ I, x ≤ r * s + q * s + q * r + 2 * s + 2 * r + max s (2 * q) := by
  classical
  have hr2 : 2 < r := hq2.trans hqr
  have h2qr : 2 * r ≠ q * s := fun h ↦ by nlinarith only [h, hq2, hrs, hr.pos]
  have h2r_rs : 2 * r ≠ r * s := fun h ↦ by nlinarith only [h, hq2, hqr, hrs, hr.pos]
  have h2s_qr : 2 * s ≠ q * r := fun h ↦ by
    have := Nat.prime_two.dvd_mul.mp (h ▸ dvd_mul_right 2 s)
    rcases this with hq' | hr' <;>
      [exact hq2.ne' ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hq').symm;
       exact hr2.ne' ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hr').symm]
  have hqr_qs : q * r ≠ q * s := fun h ↦ by nlinarith only [h, hrs, hq.pos]
  have hn1 : r * s ∉ ({q * s, q * r, 2 * s, 2 * r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by nlinarith only [hqr, hs.pos], by nlinarith only [hqr, hrs, hr.pos],
      by nlinarith only [hq2, hqr, hs.pos], h2r_rs.symm⟩
  have hn2 : q * s ∉ ({q * r, 2 * s, 2 * r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hqr_qs.symm, by nlinarith only [hq2, hs.pos], h2qr.symm⟩
  have hn3 : q * r ∉ ({2 * s, 2 * r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h2s_qr.symm, by nlinarith only [hq2, hr.pos]⟩
  have hn4 : 2 * s ≠ 2 * r := by omega
  let M : Finset ℕ := {r * s, q * s, q * r, 2 * s, 2 * r}
  let Rset : Finset ℕ := {2, q, r, 2 * q}
  have hM5 : M.card = 5 := by
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_insert_of_notMem hn3, Finset.card_pair hn4]
  have hM_sum : ∑ y ∈ M, y = r * s + q * s + q * r + 2 * s + 2 * r := by
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
      Finset.sum_pair hn4]; ring
  have hM_ge : ∀ y ∈ M, 2 * r ≤ y := fun y hy ↦ by
    rcases (by simpa [M] using hy) with rfl | rfl | rfl | rfl | rfl <;>
      nlinarith only [hq2, hqr, hrs, hq.pos, hr.pos, hs.pos]
  have hR_le : ∀ x ∈ Rset, x ≤ 2 * r := fun x hx ↦ by
    rcases (by simpa [Rset] using hx) with rfl | rfl | rfl | rfl <;> omega
  have hsplit : ∀ x ∈ I, x = s ∨ x ∈ M ∪ Rset := fun x hx ↦ by
    rcases (by simpa using hI hx) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [M, Rset]
  obtain ⟨y, hyI, hy_le, hA_sub⟩ :
      ∃ y ∈ I, y ≤ max s (2 * q) ∧ I.erase y ⊆ M ∪ Rset := by
    by_cases hsI : s ∈ I
    · exact ⟨s, hsI, le_max_left _ _, fun x hx ↦
        (hsplit x (Finset.mem_erase.mp hx).2).resolve_left (Finset.mem_erase.mp hx).1⟩
    · have hI_sub : I ⊆ M ∪ Rset := fun x hx ↦ (hsplit x hx).resolve_left fun h ↦ hsI (h ▸ hx)
      obtain ⟨y, hyI, hyM⟩ :=
        Finset.not_subset.mp (fun (h : I ⊆ M) ↦ by have := Finset.card_le_card h; omega)
      have hyR := (Finset.mem_union.mp (hI_sub hyI)).resolve_left hyM
      have hyle : y ≤ max s (2 * q) := by
        rcases (by simpa [Rset] using hyR) with h | h | h | h <;> rw [h]
        · exact (by omega : 2 ≤ s).trans (le_max_left _ _)
        · exact (by omega : q ≤ s).trans (le_max_left _ _)
        · exact hrs.le.trans (le_max_left _ _)
        · exact le_max_right _ _
      exact ⟨y, hyI, hyle, fun x hx ↦ hI_sub (Finset.mem_of_mem_erase hx)⟩
  have hc1 := Finset.card_inter_add_card_sdiff (I.erase y) M
  have hc2 := Finset.card_inter_add_card_sdiff M (I.erase y)
  have hcardA : (I.erase y).card = M.card := by rw [Finset.card_erase_of_mem hyI, hI6, hM5]
  have hsA : ∑ x ∈ (I.erase y) \ M, x ≤ ((I.erase y) \ M).card * (2 * r) :=
    (Finset.sum_le_sum fun x hx ↦ hR_le x ((Finset.mem_union.mp
      (hA_sub (Finset.mem_sdiff.mp hx).1)).resolve_left (Finset.mem_sdiff.mp hx).2)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hsM : (M \ (I.erase y)).card * (2 * r) ≤ ∑ z ∈ M \ (I.erase y), z :=
    (by simp : (M \ (I.erase y)).card * (2 * r) = ∑ _ ∈ M \ (I.erase y), 2 * r).trans_le
      (Finset.sum_le_sum fun z hz ↦ hM_ge z (Finset.mem_sdiff.mp hz).1)
  have hs1 := Finset.sum_inter_add_sum_sdiff (I.erase y) M (fun x ↦ x)
  have hs2 := Finset.sum_inter_add_sum_sdiff M (I.erase y) (fun x ↦ x)
  rw [Finset.inter_comm M (I.erase y)] at hc2 hs2
  have hsum_A : ∑ x ∈ I.erase y, x ≤ ∑ z ∈ M, z := by
    have := Nat.mul_le_mul_right (2 * r)
      (show ((I.erase y) \ M).card ≤ (M \ (I.erase y)).card by omega)
    omega
  have hadd := Finset.add_sum_erase I (fun x ↦ x) hyI; linarith only [hadd, hsum_A, hM_sum, hy_le]

private lemma rem_123_c {G : Type*} [Group G] {q r s : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hq2 : 2 < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = 2 * q * r * s) (hcount : Group.normalSubgroupCount G = 9)
    (hL : Group.IsLeinster G) :
    Nat.card (_root_.commutator G) = q * r ∨
      Nat.card (_root_.commutator G) = q * s ∨ Nat.card (_root_.commutator G) = r * s := by
  classical
  have _ := hL.finite
  have hr2 : 2 < r := hq2.trans hqr; have hs2 : 2 < s := hr2.trans hrs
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
  rcases dvd_three_primes_cases hq hr hs hD_dvd with
    h1 | hq' | hr' | hs' | hqr' | hqs' | hrs' | hqrs'
  · exact absurd (eq_bot_of_card_eq _ h1) hD_ne
  · exact (false_of_tau_nine_of_commutator_prime hL hq Nat.prime_two hr hs hr2.ne
      hs2.ne hrs.ne (by rw [hcard]; ring) hcount hq').elim
  · exact (false_of_tau_nine_of_commutator_prime hL hr Nat.prime_two hq hs hq2.ne
      hs2.ne (by omega) (by rw [hcard]; ring) hcount hr').elim
  · exact (false_of_tau_nine_of_commutator_prime hL hs Nat.prime_two hq hr hq2.ne
      hr2.ne hqr.ne (by rw [hcard]; ring) hcount hs').elim
  · exact Or.inl hqr'
  · exact Or.inr (Or.inl hqs')
  · exact Or.inr (Or.inr hrs')
  · exfalso; have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
    let LD : NLat G := ⟨_root_.commutator G, mem_normalSublattice_iff.mpr inferInstance⟩
    have hbot_D : (⊥ : NLat G) ≠ LD := fun h ↦ hD_ne (congrArg Subtype.val h.symm)
    have hqrs_pos : 0 < q * r * s := mul_pos (mul_pos hq.pos hr.pos) hs.pos
    have hD_top : LD ≠ ⊤ := normalSublattice_ne_top_of_card_lt (by
      change Nat.card (_root_.commutator G) < Nat.card G
      rw [hqrs', hcard]; omega)
    have hbot_top :=
      normalSublattice_bot_ne_top (G := G) (by rw [hcard]; omega)
    let S3 : Finset (NLat G) := {⊥, LD, ⊤}; let R := Finset.univ \ S3
    have hS3_sum : ∑ N ∈ S3, Nat.card (N : Subgroup G) = 1 + q * r * s + 2 * q * r * s := by
      rw [Finset.sum_insert (by simp [hbot_D, hbot_top]), Finset.sum_pair hD_top, card_nlat_bot,
        card_nlat_top, hcard, show Nat.card (LD : Subgroup G) = q * r * s from hqrs']; ring
    have hS3_card : S3.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hbot_D, hbot_top]), Finset.card_pair hD_top]
    obtain ⟨hRc, hRs⟩ := sdiff_card_sum_of_subset _ S3
    have hf_inj := injOn_card_normalSublattice hsq (R : Set (NLat G))
    let I := R.image (fun N : NLat G ↦ Nat.card (N : Subgroup G))
    have hI6 : I.card = 6 := by
      change (R.image _).card = 6; rw [Finset.card_image_of_injOn hf_inj]
      change (Finset.univ \ S3).card = 6; omega
    have hI_sub : I ⊆ ({2, q, r, s, 2 * q, 2 * r, 2 * s, q * r, q * s, r * s} : Finset ℕ) := by
      intro d hd; obtain ⟨N, hNR, rfl⟩ := Finset.mem_image.mp hd
      have hnot : N ∉ S3 := (Finset.mem_sdiff.mp hNR).2
      have hd_ne1 : Nat.card (N : Subgroup G) ≠ 1 :=
        fun h1 ↦ hnot (by rw [show N = ⊥ from Subtype.ext (eq_bot_of_card_eq _ h1)]; simp [S3])
      have hd_neG : Nat.card (N : Subgroup G) ≠ 2 * q * r * s := fun hG ↦ hnot (by
        rw [show N = ⊤ from Subtype.ext (eq_top_of_card_eq _ (hG.trans hcard.symm))]; simp [S3])
      have hd_neD : Nat.card (N : Subgroup G) ≠ q * r * s := fun hD ↦ hnot (by
        rw [show N = LD from normalSublattice_ext_of_card_eq hsq (hD.trans hqrs'.symm)]
        simp [S3])
      have hnot_idx : ∀ {l : ℕ}, l.Prime →
          Nat.card (N : Subgroup G) * l = 2 * q * r * s → False := fun {l} hl hmul ↦ by
        have _ := mem_normalSublattice_iff.mp N.2
        have hi : (N : Subgroup G).index = l := Nat.eq_of_mul_eq_mul_left Nat.card_pos
          (by rw [(N : Subgroup G).card_mul_index, hcard, hmul])
        obtain ⟨k, hk⟩ := hqrs' ▸ card_dvd_of_le (commutator_le_of_prime_index _ (hi ▸ hl))
        have h2 := (N : Subgroup G).card_mul_index; rw [hk, hi, hcard] at h2
        have hkp : k * l = 2 := Nat.eq_of_mul_eq_mul_left
          (mul_pos (mul_pos hq.pos hr.pos) hs.pos) (by linarith only [h2])
        have hl_eq : l = 2 :=
          ((Nat.dvd_prime Nat.prime_two).mp ⟨k, by linarith only [hkp]⟩).resolve_left hl.ne_one
        exact hd_neD
          (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
            (by rw [hl_eq] at hmul; rw [hmul]; ring))
      rcases dvd_four_primes_cases Nat.prime_two hq hr hs
          (hcard ▸ card_subgroup_dvd_card (N : Subgroup G)) with
        h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact (hd_ne1 h).elim
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · exact (hnot_idx hs (by rw [h])).elim
      · exact (hnot_idx hr (by rw [h]; ring)).elim
      · exact (hnot_idx hq (by rw [h]; ring)).elim
      · exact (hd_neD h).elim
      · exact (hd_neG h).elim
    have hsum_I := sum_six_subset_le hq hr hs hq2 hqr hrs hI_sub hI6
    have hsum_R : ∑ N ∈ R, Nat.card (N : Subgroup G) = ∑ x ∈ I, x :=
      (Finset.sum_image (f := fun x ↦ x) hf_inj).symm
    have h2G := hL.normalSubgroupOrderSum_eq
    change (∑ N ∈ R, Nat.card (N : Subgroup G)) + ∑ N ∈ S3, Nat.card (N : Subgroup G) = _ at hRs
    rw [← hRs, hS3_sum, hsum_R, hcard] at h2G
    have h_arith : 1 + r * s + q * s + q * r + 2 * s + 2 * r + max s (2 * q) < q * r * s := by
      by_cases hq3 : q = 3
      · subst hq3
        obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (prime_ge_five hr (by omega))
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (prime_ge_seven hs (by omega))
        have hmx : max s (2 * 3) = s := max_eq_left (by omega)
        rw [hmx, ha, hb]; nlinarith only
      · have hq5 := prime_ge_five hq (by omega)
        obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hq5
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (prime_ge_seven hr (by omega))
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (prime_ge_eleven hs (by omega))
        have hs' : 1 + r * s + q * s + q * r + 2 * s + 2 * r + s < q * r * s := by
          rw [ha, hb, hc]; nlinarith only [Nat.zero_le (a * b * c)]
        have h2q' : 1 + r * s + q * s + q * r + 2 * s + 2 * r + 2 * q < q * r * s := by
          rw [ha, hb, hc]; nlinarith only [Nat.zero_le (a * b * c)]
        rcases le_total s (2 * q) with h | h <;>
          [rw [max_eq_right h]; rw [max_eq_left h]] <;> assumption
    linarith only [h2G, hsum_I, h_arith]

private lemma four_le_S2_arith_false {b c d : ℕ} (hb3 : 3 ≤ b) (hc : c.Prime) (hd : d.Prime)
    (hc3 : 3 ≤ c) (hcd : c < d) (heq : (1 + 3 * b) * (1 + d + c * d) = 4 * b * c * d) : False := by
  by_cases hc_eq : c = 3
  · subst hc_eq; nlinarith only [heq, hb3, hd.two_le]
  · have hc5 := prime_ge_five hc (by omega)
    by_cases hc5_eq : c = 5
    · subst hc5_eq; have hd7 := prime_ge_seven hd (by omega)
      have hb_ne5 : b ≠ 5 := by
        intro rfl; have : 16 * (1 + 6 * d) = 100 * d := by linarith only [heq]
        omega
      by_cases hb3_eq : b = 3
      · subst hb3_eq; nlinarith only [heq]
      · have : 7 ≤ b := by
          by_contra hlt; interval_cases b <;> omega
        nlinarith only [heq, this, hd7]
    · have hc7 := prime_ge_seven hc (by omega); have hd11 := prime_ge_eleven hd (by omega)
      by_cases hb3_eq : b = 3
      · subst hb3_eq; nlinarith only [heq, hc7, hd11]
      · have hb5 : 5 ≤ b := by
          by_contra hlt; interval_cases b <;> first | omega |
            (have : 13 * (1 + d + c * d) = 16 * c * d := by linarith only [heq]
             nlinarith only [this, hc7, hd11])
        zify at heq hb5 hc7 hd11
        have hfac : (((b : ℤ) - 1) * ((c : ℤ) - 3) - 4) * (d : ℤ) = 3 * (b : ℤ) + 1 := by
          linarith only [heq]
        have h4b : 4 * ((b : ℤ) - 1) ≤ ((b : ℤ) - 1) * ((c : ℤ) - 3) := by
          rw [mul_comm ((b : ℤ) - 1)]
          exact mul_le_mul_of_nonneg_right (by omega) (by omega)
        have hd_mul : (4 * (b : ℤ) - 8) * (d : ℤ) ≤ (((b : ℤ) - 1) * ((c : ℤ) - 3) - 4) * (d : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        nlinarith only [hfac, hd_mul, hb5, hd11]

private lemma rem_123_d {G : Type*} [Group G] {q r s : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hq2 : 2 < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = 2 * q * r * s) (hcount : Group.normalSubgroupCount G = 9)
    (hL : Group.IsLeinster G) (hD : Nat.card (_root_.commutator G) = q * r ∨
      Nat.card (_root_.commutator G) = q * s ∨ Nat.card (_root_.commutator G) = r * s) :
    Nat.card {N : NLat G // (N : Subgroup G).index.Prime} = 2 ∧
      Nat.card {N : NLat G // (Nat.card (N : Subgroup G)).Prime} = 2 := by
  classical
  have _ := hL.finite
  have hsq : Squarefree (Nat.card G) :=
    hcard ▸ squarefree_four_primes Nat.prime_two hq hr hs hq2 hqr hrs
  have hnc := not_isMulCommutative_of_isLeinster_of_card_eq_four_primes
    Nat.prime_two hq hr hs hq2 hqr hrs hcard hL
  obtain ⟨S₁, S₂, S₃, hsum, hS1, hS2, hS3, hS3_mem, hS2_mem, _, _⟩ :=
    normalSublattice_partition_four_primes Nat.prime_two hq hr hs hq2 hqr hrs hcard hnc
  obtain ⟨v, M₁, M₂, hv, _, _, hM1_idx, hM2_idx, _, _,
      hM12, hM1_bot, hM1_top, hM2_bot, hM2_top, hall_idx⟩ :=
    prime_index_subgroups_of_commutator_two_primes Nat.prime_two hq hr hs hq2 hqr hrs hcard hL hD
  have hS3_eq : S₃ = {M₁, M₂} := Finset.Subset.antisymm
    (fun N hN ↦ by rcases hall_idx N (hS3 N hN) with rfl | rfl <;> simp)
    (fun N hN ↦ by
      rcases Finset.mem_insert.mp hN with h | hN'
      · rw [h]; exact hS3_mem M₁ hM1_bot hM1_top (hM1_idx ▸ hv)
      · rw [Finset.mem_singleton.mp hN']
        exact hS3_mem M₂ hM2_bot hM2_top (hM2_idx ▸ Nat.prime_two))
  have hS3_card : S₃.card = 2 := by rw [hS3_eq, Finset.card_pair hM12]
  have hS1_le : S₁.card ≤ 2 := by
    by_contra h3
    obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S₁.card)
    obtain ⟨A, B, C, hAB, hAC, hBC, hTeq⟩ := Finset.card_eq_three.mp hT3
    have hAS : A ∈ S₁ := hTS (hTeq ▸ by simp); have hBS : B ∈ S₁ := hTS (hTeq ▸ by simp)
    have hCS : C ∈ S₁ := hTS (hTeq ▸ by simp)
    have hAB_c := card_sup_normalSublattice_of_prime hsq (hS1 A hAS) (hS1 B hBS) hAB
    have hAC_c := card_sup_normalSublattice_of_prime hsq (hS1 A hAS) (hS1 C hCS) hAC
    have hBC_c := card_sup_normalSublattice_of_prime hsq (hS1 B hBS) (hS1 C hCS) hBC
    have hJ1 : A ⊔ B ≠ A ⊔ C := fun h ↦ card_normalSublattice_ne hsq hBC
      (Nat.eq_of_mul_eq_mul_left (hS1 A hAS).pos (by rw [← hAB_c, ← hAC_c, h]))
    have hJ2 : A ⊔ B ≠ B ⊔ C := fun h ↦ card_normalSublattice_ne hsq hAC
      (Nat.eq_of_mul_eq_mul_right (hS1 B hBS).pos
        (by rw [Nat.mul_comm (Nat.card (B : Subgroup G))] at hBC_c; rw [← hAB_c, ← hBC_c, h]))
    have hJ3 : A ⊔ C ≠ B ⊔ C := fun h ↦ card_normalSublattice_ne hsq hAB
      (Nat.eq_of_mul_eq_mul_right (hS1 C hCS).pos (by rw [← hAC_c, ← hBC_c, h]))
    have h3le := three_le_card_of_mem hJ1 hJ2 hJ3
      (hS2_mem (A ⊔ B) ⟨_, _, hS1 A hAS, hS1 B hBS, hAB_c⟩)
      (hS2_mem (A ⊔ C) ⟨_, _, hS1 A hAS, hS1 C hCS, hAC_c⟩)
      (hS2_mem (B ⊔ C) ⟨_, _, hS1 B hBS, hS1 C hCS, hBC_c⟩); omega
  have hS2_le : S₂.card ≤ 3 := by
    by_contra h4
    rcases normalSubgroupCount_eq_nine_or_twelve_of_four_le_S2 hnc Nat.prime_two hq hr hs hq2 hqr
      hrs hcard hS2 (by omega) with
        ⟨_, A, B, _, _, hcomp, hA_nc, hB_nc, ⟨a, b, ha, hb, hab, hA⟩,
          ⟨c, d, hc, hd, hcd, hB⟩⟩ | ⟨h12, _⟩
    · have hcop : (Nat.card A).Coprime (Nat.card B) :=
        (Nat.squarefree_mul_iff.mp (hcomp.card_mul_card.symm ▸ hsq)).1
      have hsumA := (structure_of_two_primes_group ha hb hab hA).elim
        (fun h ↦ (hA_nc h.1).elim) (·.2.2)
      have hsumB := (structure_of_two_primes_group hc hd hcd hB).elim
        (fun h ↦ (hB_nc h.1).elim) (·.2.2)
      have hsumG : (1 + b + a * b) * (1 + d + c * d) = 2 * (a * b * c * d) := by
        have h1 := hL.normalSubgroupOrderSum_eq
        rw [Group.normalSubgroupOrderSum_eq_mul_of_normal_isComplement hcomp hcop,
          hsumA, hsumB, ← hcomp.card_mul_card, hA, hB] at h1; linarith only [h1]
      have hG2 : 2 ∣ a * b * c * d := by
        rw [show a * b * c * d = (a * b) * (c * d) by ring, ← hA, ← hB,
          hcomp.card_mul_card, hcard]
        exact ⟨q * r * s, by ring⟩
      have h2_or : a = 2 ∨ c = 2 := by
        simp only [Nat.prime_two.dvd_mul] at hG2
        rcases hG2 with ((h | h) | h) | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two ha).mp h).symm
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hb).mp h
          have := ha.two_le; omega
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hc).mp h).symm
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hd).mp h
          have := hc.two_le; omega
      rcases h2_or with rfl | rfl
      · have hc2 : c ≠ 2 := fun h2' ↦ Nat.prime_two.not_dvd_one
          (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hA ▸ dvd_mul_right 2 b) (hB ▸ h2' ▸ dvd_mul_right 2 d))
        have := hc.two_le; have := ha.two_le; have := hb.two_le
        have hc3 : 3 ≤ c := by omega
        have hb3 : 3 ≤ b := by omega
        exact four_le_S2_arith_false hb3 hc hd hc3 hcd (by linarith only [hsumG])
      · have ha2 : a ≠ 2 := fun h2' ↦ Nat.prime_two.not_dvd_one
          (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hA ▸ h2' ▸ dvd_mul_right 2 b) (hB ▸ dvd_mul_right 2 d))
        have := ha.two_le; have := hc.two_le; have := hd.two_le
        have ha3 : 3 ≤ a := by omega
        have hd3 : 3 ≤ d := by omega
        exact four_le_S2_arith_false hd3 ha hb ha3 hab (by linarith only [hsumG])
    · omega
  have hS1_eq : S₁.card = 2 := by omega
  have _ := finite_normalSublattice G
  have _ := Fintype.ofFinite {N : NLat G // (N : Subgroup G).index.Prime}
  have _ := Fintype.ofFinite {N : NLat G // (Nat.card (N : Subgroup G)).Prime}
  have _ := Fintype.ofFinite (NLat G)
  have h3_card : Nat.card {N : NLat G // (N : Subgroup G).index.Prime} = 2 := by
    let p1 : {N : NLat G // (N : Subgroup G).index.Prime} := ⟨M₁, hM1_idx ▸ hv⟩
    let p2 : {N : NLat G // (N : Subgroup G).index.Prime} := ⟨M₂, hM2_idx ▸ Nat.prime_two⟩
    have huniv : (Finset.univ : Finset {N : NLat G // (N : Subgroup G).index.Prime}) = {p1, p2} :=
      (Finset.eq_univ_iff_forall.mpr fun x ↦ by
        rcases hall_idx x.1 x.2 with h | h
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))).symm
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv,
      Finset.card_pair (fun h ↦ hM12 (congrArg Subtype.val h))]
  have hmem_S1 :=
    mem_S1_iff_of_partition Nat.prime_two hq hr hs hq2 hqr hrs hcard hsum hS1 hS2 hS3
  have h1_card : Nat.card {N : NLat G // (Nat.card (N : Subgroup G)).Prime} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfil : Finset.univ.filter (fun N : NLat G ↦ (Nat.card (N : Subgroup G)).Prime) = S₁ := by
      ext N; simp [hmem_S1]
    rw [hfil, hS1_eq]
  exact ⟨h3_card, h1_card⟩

private lemma arith_tau9_v {u v z : ℕ} (hu : u.Prime) (hv : v.Prime) (hu5 : 5 ≤ u) (hv5 : 5 ≤ v)
    (hz : z = 6 ∨ z = 2 * u ∨ z = 2 * v) (heq : 1 + 10 * u + v + z = 2 * u * v) : False := by
  have hv6 : v ≠ 6 := fun h ↦ absurd (h ▸ hv) (by decide)
  have hu6 : u ≠ 6 := fun h ↦ absurd (h ▸ hu) (by decide)
  rcases hz with rfl | rfl | rfl
  · by_cases hv5_eq : v = 5
    · subst hv5_eq; linarith only [heq]
    · have hv7 : 7 ≤ v := by omega
      nlinarith only [heq, hu5, hv7]
  · by_cases hv5_eq : v = 5
    · subst hv5_eq; linarith only [heq]
    · have hv7 : 7 ≤ v := by omega
      nlinarith only [heq, hu5, hv7]
  · by_cases hv5_eq : v = 5
    · subst hv5_eq; linarith only [heq]
    · by_cases hu5_eq : u = 5
      · subst hu5_eq; omega
      · have hu7 : 7 ≤ u := by omega
        have hv7 : 7 ≤ v := by omega
        nlinarith only [heq, hu7, hv7]

private lemma arith_tau9_3_3v {u v z : ℕ} (hu : u.Prime) (hv : v.Prime) (hu5 : 5 ≤ u)
    (hv5 : 5 ≤ v) (huv : u ≠ v) (hz : z = 6 ∨ z = 2 * u ∨ z = 2 * v)
    (heq : 4 + 10 * u + 3 * v + z = 3 * u * v) : False := by
  rcases hz with rfl | rfl | rfl
  · by_cases hu5_eq : u = 5
    · subst hu5_eq; have h15 : 60 + 3 * v = 15 * v := by linarith only [heq]
      exact huv (by omega)
    · by_cases hv5_eq : v = 5
      · subst hv5_eq; have h15 : 25 + 10 * u = 15 * u := by linarith only [heq]
        exact huv (by omega)
      · by_cases hu7_eq : u = 7
        · subst hu7_eq; have h21 : 80 + 3 * v = 21 * v := by linarith only [heq]
          omega
        · by_cases hv7_eq : v = 7
          · subst hv7_eq; have h21 : 31 + 10 * u = 21 * u := by linarith only [heq]
            omega
          · have hu11 : 11 ≤ u := prime_ge_eleven hu (by
              have : u ≠ 6 := fun h ↦ absurd (h ▸ hu) (by decide)
              have : u ≠ 4 := fun h ↦ absurd (h ▸ hu) (by decide); omega)
            have hv11 : 11 ≤ v := prime_ge_eleven hv (by
              have : v ≠ 6 := fun h ↦ absurd (h ▸ hv) (by decide)
              have : v ≠ 4 := fun h ↦ absurd (h ▸ hv) (by decide); omega)
            nlinarith only [heq, hu11, hv11]
  · have hmod : 4 + 3 * (4 * u + v) = 3 * (u * v) := by linarith only [heq]
    omega
  · by_cases hu5_eq : u = 5
    · subst hu5_eq; have h15 : 54 + 5 * v = 15 * v := by linarith only [heq]
      omega
    · by_cases hv5_eq : v = 5
      · subst hv5_eq; have h15 : 29 + 10 * u = 15 * u := by linarith only [heq]
        omega
      · by_cases hu7_eq : u = 7
        · subst hu7_eq; have h21 : 74 + 5 * v = 21 * v := by linarith only [heq]
          omega
        · by_cases hv7_eq : v = 7
          · subst hv7_eq; have h21 : 39 + 10 * u = 21 * u := by linarith only [heq]
            omega
          · have hu11 : 11 ≤ u := prime_ge_eleven hu (by
              have : u ≠ 6 := fun h ↦ absurd (h ▸ hu) (by decide)
              have : u ≠ 4 := fun h ↦ absurd (h ▸ hu) (by decide); omega)
            have hv11 : 11 ≤ v := prime_ge_eleven hv (by
              have : v ≠ 6 := fun h ↦ absurd (h ▸ hv) (by decide)
              have : v ≠ 4 := fun h ↦ absurd (h ▸ hv) (by decide); omega)
            nlinarith only [heq, hu11, hv11]

private lemma arith_tau9_3_uv {u v z : ℕ} (hu : u.Prime) (hv : v.Prime) (hu5 : 5 ≤ u)
    (hv5 : 5 ≤ v) (hz : z = 6 ∨ z = 2 * u ∨ z = 2 * v)
    (heq : 4 + 10 * u + z = 2 * u * v) : False := by
  rcases hz with rfl | rfl | rfl
  · have hu5' : u ∣ 5 := ⟨v - 5, by
      have : u * v = 5 * u + 5 := by linarith only [heq]
      zify [show 5 ≤ v by omega]; linarith⟩
    have : u ≤ 5 := Nat.le_of_dvd (by decide) hu5'
    have hu_eq : u = 5 := by omega
    subst hu_eq
    have hv_eq : v = 6 := by omega
    exact absurd (hv_eq ▸ hv) (by decide)
  · have hu2 : u ∣ 2 := ⟨v - 6, by
      have h1 : u * v = 6 * u + 2 := by linarith only [heq]
      have h6 : 6 ≤ v := by nlinarith only [h1, hu5]
      zify [h6]; linarith⟩
    have := Nat.le_of_dvd (by decide) hu2; omega
  · have h2 : 2 + 5 * u + v = u * v := by linarith only [heq]
    by_cases hu5_eq : u = 5
    · subst hu5_eq; omega
    · by_cases hv5_eq : v = 5
      · subst hv5_eq; linarith only [h2]
      · by_cases hu7_eq : u = 7
        · subst hu7_eq; omega
        · by_cases hv7_eq : v = 7
          · subst hv7_eq; omega
          · have hu11 : 11 ≤ u := prime_ge_eleven hu (by
              have : u ≠ 6 := fun h ↦ absurd (h ▸ hu) (by decide)
              have : u ≠ 4 := fun h ↦ absurd (h ▸ hu) (by decide); omega)
            have hv11 : 11 ≤ v := prime_ge_eleven hv (by
              have : v ≠ 6 := fun h ↦ absurd (h ▸ hv) (by decide)
              have : v ≠ 4 := fun h ↦ absurd (h ▸ hv) (by decide); omega)
            nlinarith only [h2, hu11, hv11]

private lemma no_three_mul_commutator_tau9 {G : Type*} [Group G] {u v : ℕ} (hu : u.Prime)
    (hv : v.Prime) (hu5 : 5 ≤ u) (hv5 : 5 ≤ v) (huv : u ≠ v) (hcard : Nat.card G = 6 * u * v)
    (hD : Nat.card (_root_.commutator G) = 3 * u) (hcount : Group.normalSubgroupCount G = 9)
    (hL : Group.IsLeinster G) (hT2 : ∀ T : Sylow 2 G, ¬ (T : Subgroup G).Normal)
    (hcnt1 : Nat.card {N : NLat G // (Nat.card (N : Subgroup G)).Prime} = 2) : False := by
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
  obtain ⟨M₁, M₂, _, _, hM1_card, hM2_card, _, _, _, _, _, hall_idx⟩ :=
    prime_index_subgroups_of_commutator_aux hsq hL (by rw [hD]; omega) Nat.prime_two hv
      (by omega) (by rw [hD, hcard]; ring)
  rw [hD] at hM1_card hM2_card
  obtain ⟨Ku, hKu_n, hKu_card⟩ := exists_normal_of_normal_two_primes
    (inferInstance : (_root_.commutator G).Normal) Nat.prime_three hu h3u hD
  let LKu : NLat G := ⟨Ku, mem_normalSublattice_iff.mpr hKu_n⟩
  let LD : NLat G := ⟨_root_.commutator G, mem_normalSublattice_iff.mpr inferInstance⟩
  have hLKu_c : Nat.card (LKu : Subgroup G) = u := hKu_card
  have hLD_c : Nat.card (LD : Subgroup G) = 3 * u := hD
  have hM1_c : Nat.card (M₁ : Subgroup G) = 6 * u := by rw [hM1_card]; ring
  have htop_c : Nat.card ((⊤ : NLat G) : Subgroup G) = 6 * u * v := card_nlat_top.trans hcard
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  have _ := Fintype.ofFinite {N : NLat G // (Nat.card (N : Subgroup G)).Prime}
  let T6 : Finset (NLat G) := {⊥, LKu, LD, M₁, M₂, ⊤}; let R := Finset.univ \ T6
  obtain ⟨hT6, hT6_sum', hn1, hn2, hn3⟩ := finset_six_props
    (f := fun L : NLat G ↦ Nat.card (L : Subgroup G))
    (a := ⊥) (b := LKu) (c := LD) (d := M₁) (e := M₂) (g := ⊤)
    (by rw [card_nlat_bot, hLKu_c]; omega) (by rw [hLKu_c, hLD_c]; omega)
    (by rw [hLD_c, hM1_c]; omega) (by rw [hM1_c, hM2_card]; nlinarith only [hu5, hv5])
    (by rw [hM2_card, htop_c]; nlinarith only [hu5, hv5])
  have hT6_sum : ∑ N ∈ T6, Nat.card (N : Subgroup G) =
      1 + u + 3 * u + 6 * u + 3 * u * v + 6 * u * v := by
    rw [show ∑ N ∈ T6, Nat.card (N : Subgroup G) = _ from hT6_sum',
      card_nlat_bot, hLKu_c, hLD_c, hM1_c, hM2_card, htop_c]
  obtain ⟨LP, hLP_p, hLP_ne_LKu⟩ :
      ∃ LP : NLat G, (Nat.card (LP : Subgroup G)).Prime ∧ LP ≠ LKu := by
    obtain ⟨⟨A, hAp⟩, _, ⟨B, hBp⟩, _, hAB⟩ := Finset.one_lt_card.mp
      (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcnt1]; decide :
        1 < (Finset.univ : Finset {N : NLat G // (Nat.card (N : Subgroup G)).Prime}).card)
    by_cases hA : A = LKu
    · exact ⟨B, hBp, fun hB ↦ hAB (Subtype.ext (hA.trans hB.symm))⟩
    · exact ⟨A, hAp, hA⟩
  have hS1_all : ∀ N : NLat G, (Nat.card (N : Subgroup G)).Prime → N = LKu ∨ N = LP :=
    fun N hNp ↦ by
    have huniv_S1 : (Finset.univ : Finset {N : NLat G // (Nat.card (N : Subgroup G)).Prime}) =
        {⟨LKu, hLKu_c ▸ hu⟩, ⟨LP, hLP_p⟩} := (Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by
        rw [Finset.card_pair (fun h ↦ hLP_ne_LKu (congrArg Subtype.val h.symm)),
          Finset.card_univ, ← Nat.card_eq_fintype_card, hcnt1])).symm
    have hmem : (⟨N, hNp⟩ : {N : NLat G // (Nat.card (N : Subgroup G)).Prime}) ∈
        ({⟨LKu, hLKu_c ▸ hu⟩, ⟨LP, hLP_p⟩} : Finset _) := huniv_S1 ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h))
  have hLP_not_T6 : LP ∉ T6 := fun hmem ↦ by
    simp only [T6, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hLP_p.ne_one card_nlat_bot
    · exact hLP_ne_LKu rfl
    · exact Nat.not_prime_mul (by decide) hu.ne_one (hLD_c ▸ hLP_p)
    · exact Nat.not_prime_mul (by decide) hu.ne_one (hM1_c ▸ hLP_p)
    · exact Nat.not_prime_mul (by nlinarith only [hu5]) hv.ne_one (hM2_card ▸ hLP_p)
    · exact Nat.not_prime_mul (by nlinarith only [hu5]) hv.ne_one (htop_c ▸ hLP_p)
  have hq1_cls : Nat.card (LP : Subgroup G) = 3 ∨ Nat.card (LP : Subgroup G) = v := by
    have h2' : Nat.card (LP : Subgroup G) ≠ 2 := fun h2 ↦ by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨T, hLT⟩ :=
        (IsPGroup.of_card (by rw [h2]; decide : Nat.card (LP : Subgroup G) = 2 ^ 1)).exists_le_sylow
      have hT_card : Nat.card T = 2 := by
        rw [T.card_eq_multiplicity, le_antisymm
          ((Nat.squarefree_iff_factorization_le_one Nat.card_pos.ne').mp hsq 2)
          (Nat.prime_two.factorization_pos_of_dvd Nat.card_pos.ne'
            (hcard' ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 3) u) v)), pow_one]
      have hT_sub : Nat.card T.toSubgroup = 2 := hT_card
      have hTeq : (LP : Subgroup G) = T.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge hLT (by rw [h2, hT_sub])
      exact hT2 T (hTeq ▸ mem_normalSublattice_iff.mp LP.2)
    have hu' : Nat.card (LP : Subgroup G) ≠ u := fun he ↦
      hLP_ne_LKu (normalSublattice_ext_of_card_eq hsq (he.trans hLKu_c.symm))
    rcases prime_dvd_four_primes Nat.prime_two Nat.prime_three hu hv hLP_p
      (hcard' ▸ card_subgroup_dvd_card (LP : Subgroup G)) with h | h | h | h
    · exact absurd h h2'
    · exact Or.inl h
    · exact absurd h hu'
    · exact Or.inr h
  obtain ⟨hRc, hRs⟩ := sdiff_card_sum_of_subset _ T6
  change R.card + T6.card = _ at hRc
  rw [hT6, hcount] at hRc
  have hLP_R : LP ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hLP_not_T6⟩
  obtain ⟨Y, Z, hYZ, hR_eq⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hLP_R]; omega : (R.erase LP).card = 2)
  have hR_ins : R = insert LP {Y, Z} := by rw [← hR_eq, Finset.insert_erase hLP_R]
  have hLP_not_YZ : LP ∉ ({Y, Z} : Finset (NLat G)) := hR_eq ▸ Finset.notMem_erase LP R
  have hsum_YZ : Nat.card (LP : Subgroup G) + Nat.card (Y : Subgroup G) +
      Nat.card (Z : Subgroup G) + 1 + 10 * u = 3 * u * v := by
    have h2G := hL.normalSubgroupOrderSum_eq
    change (∑ N ∈ R, Nat.card (N : Subgroup G)) + ∑ N ∈ T6, Nat.card (N : Subgroup G) = _ at hRs
    rw [← hRs, hT6_sum, hR_ins, Finset.sum_insert hLP_not_YZ, Finset.sum_pair hYZ, hcard] at h2G
    linarith only [h2G]
  have hodd_pair : Odd (Nat.card (Y : Subgroup G)) ↔ ¬ Odd (Nat.card (Z : Subgroup G)) := by
    let P : NLat G → Prop := fun N ↦ Odd (Nat.card (N : Subgroup G))
    have heven : Even (Finset.univ.filter P).card := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using
        Group.even_card_odd_normalSubgroups_of_isLeinster hL
    have ho_u := hu.odd_of_ne_two (by omega); have ho_v := hv.odd_of_ne_two (by omega)
    have hPb : P ⊥ := by simp only [P, card_nlat_bot]; decide
    have hPK : P LKu := by simp only [P, hLKu_c]; exact ho_u
    have hPD : P LD := by simp only [P, hLD_c]; exact (by decide : Odd 3).mul ho_u
    have hP1 : ¬ P M₁ := by
      simp only [P, hM1_c]; exact Nat.not_odd_iff_even.mpr ⟨3 * u, by ring⟩
    have hP2 : P M₂ := by
      simp only [P, hM2_card]; exact ((by decide : Odd 3).mul ho_u).mul ho_v
    have hPt : ¬ P ⊤ := by
      simp only [P, htop_c]; exact Nat.not_odd_iff_even.mpr ⟨3 * u * v, by ring⟩
    have hT6_odd : (T6.filter P).card = 4 := by
      have hfil : T6.filter P = {⊥, LKu, LD, M₂} := by
        simp only [T6, Finset.filter_insert, Finset.filter_singleton,
          hPb, hPK, hPD, hP1, hP2, hPt, ↓reduceIte]; rfl
      rw [hfil, Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
        Finset.card_pair hn3]
    have hPLP : P LP := by
      rcases hq1_cls with h3 | hv' <;> simp only [P]
      · rw [h3]; decide
      · rw [hv']; exact ho_v
    have hpart : (Finset.univ.filter P).card = 4 + (R.filter P).card := by
      have hun : Finset.univ.filter P = T6.filter P ∪ R.filter P := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, R]
        exact ⟨fun hx ↦ (em (x ∈ T6)).imp (⟨·, hx⟩) (⟨·, hx⟩), fun h ↦ h.elim (·.2) (·.2)⟩
      rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1), hT6_odd]
    rw [hR_ins, Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hPLP h),
      Finset.card_insert_of_notMem (fun hm ↦ hLP_not_YZ (Finset.mem_filter.mp hm).1)] at hpart
    obtain ⟨k, hk⟩ := heven
    by_cases hY : P Y <;> by_cases hZ : P Z
    · simp only [Finset.filter_insert, Finset.filter_singleton, hY, hZ, ↓reduceIte,
        Finset.card_pair hYZ] at hpart; omega
    · exact iff_of_true hY hZ
    · exact iff_of_false hY (not_not.mpr hZ)
    · simp only [Finset.filter_insert, Finset.filter_singleton, hY, hZ, ↓reduceIte,
        Finset.card_empty] at hpart; omega
  have hYZ_cls : ∀ N ∈ ({Y, Z} : Finset (NLat G)),
      (Nat.card (N : Subgroup G) = 6 ∨ Nat.card (N : Subgroup G) = 2 * u ∨
        Nat.card (N : Subgroup G) = 2 * v) ∨
      (Nat.card (N : Subgroup G) = 3 * v ∨ Nat.card (N : Subgroup G) = u * v) := fun N hN ↦ by
    have hN_er : N ∈ R.erase LP := hR_eq ▸ hN
    have hN_ne_LP : N ≠ LP := (Finset.mem_erase.mp hN_er).1
    have hN_not_T6 : N ∉ T6 := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hN_er).2).2
    have hne_T : ∀ {B : NLat G} {k : ℕ}, Nat.card (B : Subgroup G) = k → B ∈ T6 →
        Nat.card (N : Subgroup G) = k → False := fun hBk hBT hNk ↦
      hN_not_T6 ((normalSublattice_ext_of_card_eq hsq (hNk.trans hBk.symm)).symm ▸ hBT)
    have ht0 : (⊥ : NLat G) ∈ T6 := Finset.mem_insert_self _ _
    have ht1 : LKu ∈ T6 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have ht2 : LD ∈ T6 :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have ht3 : M₁ ∈ T6 := by simp only [T6, Finset.mem_insert, true_or, or_true]
    have ht4 : M₂ ∈ T6 := by simp only [T6, Finset.mem_insert, true_or, or_true]
    have ht5 : (⊤ : NLat G) ∈ T6 := by
      simp only [T6, Finset.mem_insert, Finset.mem_singleton, or_true]
    have hnot_p : ¬ (Nat.card (N : Subgroup G)).Prime := fun hpN ↦
      (hS1_all N hpN).elim (fun h ↦ hN_not_T6 (h ▸ ht1)) hN_ne_LP
    have hnot_idx : ∀ {l : ℕ}, l.Prime → Nat.card (N : Subgroup G) * l = 6 * u * v → False :=
      fun {l} hl hmul ↦ by
        have _ := mem_normalSublattice_iff.mp N.2
        have hi : (N : Subgroup G).index = l := Nat.eq_of_mul_eq_mul_left Nat.card_pos
          (by rw [(N : Subgroup G).card_mul_index, hcard, hmul])
        exact (hall_idx N (hi ▸ hl)).elim (fun h ↦ hN_not_T6 (h ▸ ht3))
          (fun h ↦ hN_not_T6 (h ▸ ht4))
    rcases dvd_four_primes_cases Nat.prime_two Nat.prime_three hu hv
        (hcard' ▸ card_subgroup_dvd_card (N : Subgroup G)) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact (hne_T card_nlat_bot ht0 h).elim
    · exact (hnot_p (h ▸ Nat.prime_two)).elim
    · exact (hnot_p (h ▸ Nat.prime_three)).elim
    · exact (hne_T hLKu_c ht1 h).elim
    · exact (hnot_p (h ▸ hv)).elim
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact (hne_T hLD_c ht2 h).elim
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hne_T hM1_c ht3 (by rw [h])).elim
    · exact (hnot_idx hu (by rw [h]; ring)).elim
    · exact (hnot_idx Nat.prime_three (by rw [h]; ring)).elim
    · exact (hne_T hM2_card ht4 (by rw [h])).elim
    · exact (hne_T htop_c ht5 (by rw [h])).elim
  have hsolve : ∀ A B : NLat G, A ∈ ({Y, Z} : Finset (NLat G)) →
      B ∈ ({Y, Z} : Finset (NLat G)) → Odd (Nat.card (A : Subgroup G)) →
      ¬ Odd (Nat.card (B : Subgroup G)) →
      Nat.card (LP : Subgroup G) + Nat.card (A : Subgroup G) + Nat.card (B : Subgroup G) +
        1 + 10 * u = 3 * u * v → False := fun A B hAm hBm hAo hBe hsumAB ↦ by
    have hAc : Nat.card (A : Subgroup G) = 3 * v ∨ Nat.card (A : Subgroup G) = u * v :=
      (hYZ_cls A hAm).resolve_left fun h ↦ absurd hAo (by
        rcases h with h | h | h <;> rw [h]
        · exact Nat.not_odd_iff_even.mpr ⟨3, rfl⟩
        · exact Nat.not_odd_iff_even.mpr ⟨u, two_mul u⟩
        · exact Nat.not_odd_iff_even.mpr ⟨v, two_mul v⟩)
    have hBc : Nat.card (B : Subgroup G) = 6 ∨ Nat.card (B : Subgroup G) = 2 * u ∨
        Nat.card (B : Subgroup G) = 2 * v :=
      (hYZ_cls B hBm).resolve_right fun h ↦ hBe (by
        have ho_v := hv.odd_of_ne_two (by omega); have ho_u := hu.odd_of_ne_two (by omega)
        rcases h with h | h <;> rw [h]
        · exact (by decide : Odd 3).mul ho_v
        · exact ho_u.mul ho_v)
    rcases hq1_cls with hq3 | hqv
    · rw [hq3] at hsumAB
      rcases hAc with hA3v | hAuv
      · rw [hA3v] at hsumAB
        exact arith_tau9_3_3v hu hv hu5 hv5 huv hBc (by linarith only [hsumAB])
      · rw [hAuv] at hsumAB
        exact arith_tau9_3_uv hu hv hu5 hv5 hBc (by linarith only [hsumAB])
    · rw [hqv] at hsumAB
      rcases hAc with hA3v | hAuv
      · let K3 : NLat G := A ⊓ LD
        have hK3_c : Nat.card (K3 : Subgroup G) = 3 := by
          change Nat.card ↥((A : Subgroup G) ⊓ _root_.commutator G) = 3
          rw [card_inf_eq_gcd_of_squarefree hsq, hA3v, hD, Nat.gcd_mul_left,
            ((Nat.coprime_primes hv hu).mpr huv.symm).gcd_eq_one, mul_one]
        rcases hS1_all K3 (hK3_c ▸ Nat.prime_three) with h | h
        · have := congrArg (fun L : NLat G ↦ Nat.card (L : Subgroup G)) h
          rw [hK3_c, hLKu_c] at this; omega
        · have := congrArg (fun L : NLat G ↦ Nat.card (L : Subgroup G)) h
          rw [hK3_c, hqv] at this; omega
      · rw [hAuv] at hsumAB
        exact arith_tau9_v hu hv hu5 hv5 hBc (by linarith only [hsumAB])
  by_cases hYo : Odd (Nat.card (Y : Subgroup G))
  · exact hsolve Y Z (by simp) (by simp) hYo (hodd_pair.mp hYo) hsum_YZ
  · exact hsolve Z Y (by simp) (by simp) (by_contra fun h ↦ hYo (hodd_pair.mpr h)) hYo
      (by linarith only [hsum_YZ])

private lemma rem_123_e {G : Type*} [Group G] {q r s : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hq2 : 2 < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = 2 * q * r * s) (hcount : Group.normalSubgroupCount G = 9)
    (hL : Group.IsLeinster G) (hT2 : ∀ T : Sylow 2 G, ¬ (T : Subgroup G).Normal)
    (hD : Nat.card (_root_.commutator G) = q * r ∨
      Nat.card (_root_.commutator G) = q * s ∨ Nat.card (_root_.commutator G) = r * s)
    (hcnt1 : Nat.card {N : NLat G // (Nat.card (N : Subgroup G)).Prime} = 2) :
    ¬ 3 ∣ Nat.card G := by
  classical
  intro h3; have _ := hL.finite
  have hq3 := prime_three_of_dvd_mul_lt hq hr hs hqr hrs
    ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬ 3 ∣ 2)).dvd_of_dvd_mul_left
      (show 3 ∣ 2 * (q * r * s) from by convert hcard ▸ h3 using 1; ring)) (by omega)
  subst hq3; have hr5 := prime_ge_five hr (by omega); have hs5 : 5 ≤ s := by omega
  rcases hD with hDr | hDs | hDrs
  · exact no_three_mul_commutator_tau9 hr hs hr5 hs5 hrs.ne (by rw [hcard]) hDr hcount hL hT2 hcnt1
  · exact no_three_mul_commutator_tau9 hs hr hs5 hr5 hrs.ne' (by rw [hcard]; ring) hDs hcount hL
      hT2 hcnt1
  · have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
    obtain ⟨v, M₁, M₂, _, _, hvD, _, _, hM1_c, hM2_c,
        hM12, hM1_bot, hM1_top, hM2_bot, hM2_top, _⟩ :=
      prime_index_subgroups_of_commutator_two_primes Nat.prime_two Nat.prime_three hr hs
        (by decide) hqr hrs hcard hL (Or.inr (Or.inr hDrs))
    rw [hDrs] at hvD hM1_c hM2_c
    have hv_eq : v = 3 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.eq_of_mul_eq_mul_right (mul_pos hr.pos hs.pos) (by linarith only [hvD]))
    subst hv_eq
    let LD : NLat G := ⟨_root_.commutator G, mem_normalSublattice_iff.mpr inferInstance⟩
    have hD_bot : LD ≠ ⊥ := normalSublattice_ne_bot_of_one_lt_card
      (by change 1 < Nat.card (_root_.commutator G); rw [hDrs]; nlinarith only [hr5, hs5])
    have hD_top : LD ≠ ⊤ := normalSublattice_ne_top_of_card_lt (by
      change Nat.card (_root_.commutator G) < Nat.card G
      rw [hDrs, hcard]; nlinarith only [hr5, hs5])
    have mkD : ∀ {M : NLat G} {k : ℕ}, Nat.card (M : Subgroup G) = r * s * k → 2 ≤ k → LD ≠ M :=
      fun {M k} hMk hk h ↦ by
        have hc := congrArg (fun L : NLat G ↦ Nat.card (L : Subgroup G)) h
        change Nat.card (_root_.commutator G) = Nat.card (M : Subgroup G) at hc
        rw [hDrs, hMk] at hc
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
        card_nlat_bot, card_nlat_top, show Nat.card (LD : Subgroup G) = r * s from hDrs,
        hM1_c, hM2_c, hcard]; ring
    rw [hL.normalSubgroupOrderSum_eq, hcard, hS5_sum] at hsum_le
    nlinarith only [hr5, hs5, hsum_le]

/-- Structural properties of a Leinster group $G$ of order $pqrs$ ($p < q < r < s$ primes) having
exactly $9$ normal subgroups: $p = 2$, $T_2 \not\triangleleft G$, $|[G, G]| \in \{qr, qs, rs\}$,
$G$ has exactly $2$ normal subgroups of prime index and $2$ of prime order, and $3 \nmid |G|$. -/
theorem rem_123 {G : Type*} [Group G] {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s)
    (hcount : Group.normalSubgroupCount G = 9) (hL : Group.IsLeinster G) :
    p = 2 ∧
      (∀ T : Sylow 2 G, ¬ (T : Subgroup G).Normal) ∧
      (Nat.card (_root_.commutator G) = q * r ∨
        Nat.card (_root_.commutator G) = q * s ∨
        Nat.card (_root_.commutator G) = r * s) ∧
      (Nat.card {N : Subgroup.normalSublattice G // (N : Subgroup G).index.Prime} = 2 ∧
        Nat.card {N : Subgroup.normalSublattice G // (Nat.card (N : Subgroup G)).Prime} = 2) ∧
      ¬ 3 ∣ Nat.card G := by
  have hp2 := rem_123_a hp hq hr hs hpq hqr hrs hcard hcount hL
  subst hp2
  have hT2 := rem_123_b hq hr hs hpq hqr hrs hcard hcount hL
  have hD := rem_123_c hq hr hs hpq hqr hrs hcard hcount hL
  have hcnt := rem_123_d hq hr hs hpq hqr hrs hcard hcount hL hD
  exact ⟨rfl, hT2, hD, hcnt,
    rem_123_e hq hr hs hpq hqr hrs hcard hcount hL hT2 hD hcnt.2⟩

end Remark123

section Lemma257

/-- No group of squarefree order $pqrs$ ($p < q < r < s$ primes) with exactly $9$ normal subgroups
is a Leinster group. -/
theorem lem_257 {G : Type*} [Group G] {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) (hcount : Group.normalSubgroupCount G = 9) :
    ¬ Group.IsLeinster G := by
  intro hL; have _ := hL.finite
  obtain ⟨rfl, _, hD, _, hndvd3⟩ := rem_123 hp hq hr hs hpq hqr hrs hcard hcount hL
  have hq3 : q ≠ 3 := fun h3 ↦ hndvd3 (hcard ▸ h3 ▸
    (dvd_mul_left 3 2).trans ((dvd_mul_right _ r).trans (dvd_mul_right _ s)))
  have hq5 := prime_ge_five hq (by omega)
  have hr7 := prime_ge_seven hr (by omega)
  have hs11 := prime_ge_eleven hs (by omega)
  have h770 : 770 ≤ Nat.card G := by
    rw [hcard]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hq5) hr7) hs11
  have hbound := pqrs_orderSum_bound_two_primes_commutator hq hr hs hq5 hqr hrs hcard hL hD
  rw [hL.normalSubgroupOrderSum_eq, hcount] at hbound
  omega

end Lemma257

end Papers.arxiv_1911_04829

end
