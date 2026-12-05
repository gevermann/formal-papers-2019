module

public import PaperLib.GroupTheory.Finite.LeinsterGroup
public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import Mathlib.GroupTheory.Commutator.Basic

import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.IndexNormal
import Papers.arxiv_1911_04829.OrderPQRSBase
import Papers.arxiv_1911_04829.OrderPQRSBound

/-!
# Section 3 (Part 1): Groups of Order $pqrs$ with $\tau(G) = 8$ (`arXiv:1911.04829`)

Formalization of Remark 3.3 (`\label{rem133}`) and Lemma 3.4 (`\label{511}`) of Sekhar Jyoti
Baishya, *On Leinster groups of order $pqrs$* (`arXiv:1911.04829v1`, `CC0 1.0`), inside
`namespace Papers.arxiv_1911_04829` using standard Lean axioms only.

## Main declarations

* `Papers.arxiv_1911_04829.rem_133`: structural characterization when $\tau(G) = 8$.
* `Papers.arxiv_1911_04829.lem_511`: non-existence of Leinster groups of order $pqrs$ with
  $\tau(G) = 8$.
-/

public section

namespace Papers.arxiv_1911_04829

private abbrev NLat (G : Type*) [Group G] := Subgroup.normalSublattice G

section Remark133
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
private lemma disjoint_of_coprime_card {G : Type*} [Group G] {A B : Subgroup G}
    (hcop : (Nat.card A).Coprime (Nat.card B)) : Disjoint A B :=
  disjoint_iff.mpr (eq_bot_of_card_eq _ (Nat.dvd_one.mp (hcop.gcd_eq_one ▸
    Nat.dvd_gcd (card_dvd_of_le inf_le_left) (card_dvd_of_le inf_le_right))))
private lemma mul_sum_card_le {G : Type*} [Group G] (S : Finset (NLat G)) (K C : ℕ)
    (h : ∀ N ∈ S, K * Nat.card (N : Subgroup G) ≤ C * Nat.card G) :
    ∑ N ∈ S, K * Nat.card (N : Subgroup G) ≤ S.card * (C * Nat.card G) :=
  (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, smul_eq_mul])

private lemma sum_le_sum_of_pivot {A M : Finset ℕ} {t : ℕ} (hcard : A.card ≤ M.card)
    (hA : ∀ x ∈ A \ M, x ≤ t) (hM : ∀ y ∈ M \ A, t ≤ y) : ∑ x ∈ A, x ≤ ∑ y ∈ M, y := by
  have hc1 := Finset.card_inter_add_card_sdiff A M
  have hc2 := Finset.card_inter_add_card_sdiff M A
  have hsA := (Finset.sum_le_sum hA).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hsM := (by simp : (M \ A).card * t = ∑ _ ∈ M \ A, t).trans_le (Finset.sum_le_sum hM)
  have hs1 := Finset.sum_inter_add_sum_sdiff A M (fun x ↦ x)
  have hs2 := Finset.sum_inter_add_sum_sdiff M A (fun x ↦ x)
  rw [Finset.inter_comm M A] at hc2 hs2
  have := Nat.mul_le_mul_right t (show (A \ M).card ≤ (M \ A).card by omega); omega

private lemma sum_five_subset_le {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) {I : Finset ℕ}
    (hI : I ⊆ ({p, q, r, s, p * q, p * r, p * s, q * r, q * s, r * s} : Finset ℕ))
    (hI5 : I.card = 5) : ∑ x ∈ I, x ≤ r * s + q * s + q * r + p * s + s + p * r := by
  classical
  have hp2 := hp.two_le
  let M : Finset ℕ := {r * s, q * s, q * r, p * s}; let R : Finset ℕ := {p, q, r, p * q, p * r}
  have hqr_ps : q * r ≠ p * s := fun h ↦ (hp.dvd_mul.mp (h ▸ dvd_mul_right p s)).elim
    (fun h' ↦ hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h'))
    (fun h' ↦ (hpq.trans hqr).ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h'))
  have hn1 : r * s ∉ ({q * s, q * r, p * s} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by nlinarith only [hqr, hs.pos], by nlinarith only [hqr, hrs, hr.pos],
      by nlinarith only [hpq, hqr, hs.pos]⟩
  have hn2 : q * s ∉ ({q * r, p * s} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by nlinarith only [hrs, hq.pos], by nlinarith only [hpq, hs.pos]⟩
  have hM4 : M.card = 4 := by
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_pair hqr_ps]
  have hM_sum : ∑ y ∈ M, y = r * s + q * s + q * r + p * s := by
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_pair hqr_ps]; ring
  have hM_ge : ∀ y ∈ M, p * r ≤ y := fun y hy ↦ by
    rcases (by simpa [M] using hy) with rfl | rfl | rfl | rfl <;>
      nlinarith only [hpq, hqr, hrs, hp.pos, hq.pos, hr.pos]
  have hR_le : ∀ x ∈ R, x ≤ p * r := fun x hx ↦ by
    rcases (by simpa [R] using hx) with rfl | rfl | rfl | rfl | rfl <;>
      nlinarith only [hp2, hpq, hqr]
  have hsplit : ∀ x ∈ I, x = s ∨ x ∈ M ∪ R := fun x hx ↦ by
    rcases (by simpa using hI hx) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [M, R]
  obtain ⟨y, hyI, hy_le, hA_sub⟩ : ∃ y ∈ I, y ≤ s + p * r ∧ I.erase y ⊆ M ∪ R := by
    by_cases hsI : s ∈ I
    · exact ⟨s, hsI, by omega, fun x hx ↦
        (hsplit x (Finset.mem_erase.mp hx).2).resolve_left (Finset.mem_erase.mp hx).1⟩
    · have hI_sub : I ⊆ M ∪ R := fun x hx ↦ (hsplit x hx).resolve_left fun h ↦ hsI (h ▸ hx)
      obtain ⟨y, hyI, hyM⟩ :=
        Finset.not_subset.mp (fun (h : I ⊆ M) ↦ by have := Finset.card_le_card h; omega)
      have := hR_le y ((Finset.mem_union.mp (hI_sub hyI)).resolve_left hyM)
      exact ⟨y, hyI, by omega, fun x hx ↦ hI_sub (Finset.mem_of_mem_erase hx)⟩
  have hA_sum := sum_le_sum_of_pivot (by rw [Finset.card_erase_of_mem hyI, hI5, hM4])
    (fun x hx ↦ (Finset.mem_union.mp (hA_sub (Finset.mem_sdiff.mp hx).1)).elim
      (fun hm ↦ absurd hm (Finset.mem_sdiff.mp hx).2) (hR_le x))
    (fun z hz ↦ hM_ge z (Finset.mem_sdiff.mp hz).1)
  have := Finset.add_sum_erase I (fun x ↦ x) hyI; omega

/-- The unique pair of prime-index normal subgroups when `|[G, G]| ∈ {qr, qs, rs}` in order
`p * q * r * s`. -/
lemma prime_index_subgroups_of_commutator_two_primes {G : Type*} [Group G] [Finite G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (hcard : Nat.card G = p * q * r * s) (hL : Group.IsLeinster G)
    (hD : Nat.card (commutator G) = q * r ∨ Nat.card (commutator G) = q * s ∨
      Nat.card (commutator G) = r * s) :
    ∃ v : ℕ, ∃ M₁ M₂ : Subgroup.normalSublattice G, v.Prime ∧ p < v ∧
      p * v * Nat.card (commutator G) = p * q * r * s ∧
      (M₁ : Subgroup G).index = v ∧ (M₂ : Subgroup G).index = p ∧
      Nat.card (M₁ : Subgroup G) = Nat.card (commutator G) * p ∧
      Nat.card (M₂ : Subgroup G) = Nat.card (commutator G) * v ∧ M₁ ≠ M₂ ∧ M₁ ≠ ⊥ ∧ M₁ ≠ ⊤ ∧
      M₂ ≠ ⊥ ∧ M₂ ≠ ⊤ ∧
      (∀ N : Subgroup.normalSublattice G, (N : Subgroup G).index.Prime → N = M₁ ∨ N = M₂) := by
  have hsq : Squarefree (Nat.card G) := hcard ▸ squarefree_four_primes hp hq hr hs hpq hqr hrs
  obtain ⟨v, hv, hpv, hvD⟩ : ∃ v : ℕ, v.Prime ∧ p < v ∧
      p * v * Nat.card (commutator G) = p * q * r * s := by
    rcases hD with h | h | h <;> rw [h] <;>
      [exact ⟨s, hs, by omega, by ring⟩; exact ⟨r, hr, by omega, by ring⟩;
       exact ⟨q, hq, hpq, by ring⟩]
  have hD_gt1 : 1 < Nat.card (commutator G) := by
    rcases hD with h | h | h <;> rw [h] <;> nlinarith only [hq.two_le, hr.two_le, hs.two_le]
  exact ⟨v, _, _, hv, hpv, hvD, (prime_index_subgroups_of_commutator_aux
    hsq hL hD_gt1 hp hv hpv.ne (by linarith only [hvD, hcard])).choose_spec.choose_spec⟩

/-- Possible indices of normal subgroups outside `{⊥, ⊤, M₁, M₂}` when `M₁, M₂` exhaust prime
indices. -/
lemma index_cases_of_not_mem_S4 {G : Type*} [Group G]
    [DecidableEq (Subgroup.normalSublattice G)]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hcard : Nat.card G = p * q * r * s) {M₁ M₂ N : Subgroup.normalSublattice G}
    (hnot : N ∉ ({⊥, ⊤, M₁, M₂} : Finset (Subgroup.normalSublattice G)))
    (hall_idx : ∀ K : Subgroup.normalSublattice G,
      (K : Subgroup G).index.Prime → K = M₁ ∨ K = M₂) :
    (N : Subgroup G).index ∈ ({p * q, p * r, p * s, q * r, q * s, r * s,
      p * q * r, p * q * s, p * r * s, q * r * s} : Finset ℕ) := by
  have hk1 : (N : Subgroup G).index ≠ 1 :=
    fun h1 ↦ hnot (by rw [show N = ⊤ from Subtype.ext (index_eq_one.mp h1)]; simp)
  have hkG : (N : Subgroup G).index ≠ p * q * r * s := fun hG ↦ hnot (by
    have hc : Nat.card (N : Subgroup G) = 1 := Nat.eq_of_mul_eq_mul_right
      (mul_pos (mul_pos (mul_pos hp.pos hq.pos) hr.pos) hs.pos)
      (by have hm := (N : Subgroup G).card_mul_index; rw [hG, hcard] at hm; rw [hm, one_mul])
    rw [show N = ⊥ from Subtype.ext (eq_bot_of_card_eq _ hc)]; simp)
  have hnp : ¬ (N : Subgroup G).index.Prime := fun hidx ↦
    (hall_idx N hidx).elim (fun h ↦ hnot (h ▸ by simp)) (fun h ↦ hnot (h ▸ by simp))
  rcases dvd_four_primes_cases hp hq hr hs (hcard ▸ index_dvd_card (H := (N : Subgroup G))) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> first
    | exact (hk1 h).elim | exact (hkG h).elim | exact (hnp (h ▸ hp)).elim
    | exact (hnp (h ▸ hq)).elim | exact (hnp (h ▸ hr)).elim | exact (hnp (h ▸ hs)).elim | simp [h]

/-- Cardinality and sum of a strictly `f`-ordered `6`-element `Finset`. -/
lemma finset_six_props {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a b c d e g : α} (hab : f a < f b) (hbc : f b < f c) (hcd : f c < f d)
    (hde : f d < f e) (heg : f e < f g) :
    ({a, b, c, d, e, g} : Finset α).card = 6 ∧
      (∑ x ∈ ({a, b, c, d, e, g} : Finset α), f x) = f a + f b + f c + f d + f e + f g ∧
      a ∉ ({b, c, e} : Finset α) ∧ b ∉ ({c, e} : Finset α) ∧ c ≠ e := by
  have neq : ∀ {x y : α}, f x < f y → x ≠ y := fun h e' ↦ Nat.lt_irrefl _ (congrArg f e' ▸ h)
  have h5 : e ∉ ({g} : Finset α) := by simp [neq heg]
  have h4 : d ∉ ({e, g} : Finset α) := by simp [neq hde, neq (hde.trans heg)]
  have h3 : c ∉ ({d, e, g} : Finset α) := by
    simp [neq hcd, neq (hcd.trans hde), neq ((hcd.trans hde).trans heg)]
  have h2 : b ∉ ({c, d, e, g} : Finset α) := by
    simp [neq hbc, neq (hbc.trans hcd), neq ((hbc.trans hcd).trans hde),
      neq (((hbc.trans hcd).trans hde).trans heg)]
  have h1 : a ∉ ({b, c, d, e, g} : Finset α) := by
    simp [neq hab, neq (hab.trans hbc), neq ((hab.trans hbc).trans hcd),
      neq (((hab.trans hbc).trans hcd).trans hde),
      neq ((((hab.trans hbc).trans hcd).trans hde).trans heg)]
  refine ⟨by rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
      Finset.card_insert_of_notMem h5, Finset.card_singleton],
    by rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]; ring,
    by simp [neq hab, neq (hab.trans hbc), neq (((hab.trans hbc).trans hcd).trans hde)],
    by simp [neq hbc, neq ((hbc.trans hcd).trans hde)], neq (hcd.trans hde)⟩

private lemma rem_133_a {G : Type*} [Group G] {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) (hcount : Group.normalSubgroupCount G = 8)
    (hL : Group.IsLeinster G) : Nat.card (commutator G) = q * r ∨
      Nat.card (commutator G) = q * s ∨ Nat.card (commutator G) = r * s := by
  classical
  have := hL.finite
  have hsq : Squarefree (Nat.card G) := hcard ▸ squarefree_four_primes hp hq hr hs hpq hqr hrs
  have hnc := not_isMulCommutative_of_isLeinster_of_card_eq_four_primes
    hp hq hr hs hpq hqr hrs hcard hL
  have h16 : 16 ≤ p * q * r * s :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le) hs.two_le
  have hmin : (Nat.card G).minFac = p := by
    have hm := Nat.minFac_prime (by rw [hcard]; omega : Nat.card G ≠ 1)
    have hle := Nat.minFac_le_of_dvd hp.two_le
      (hcard ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p q) r) s)
    rcases prime_dvd_four_primes hp hq hr hs hm (hcard ▸ Nat.minFac_dvd _) with
      h1 | h2 | h3 | h4 <;> omega
  obtain ⟨N₀, hN0_n, hN0_mul⟩ := exists_normal_complement_of_minFac hsq hp hmin; have _ := hN0_n
  have hN0_c : Nat.card N₀ = q * r * s :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hN0_mul, hcard]; ring)
  have hN0_i : N₀.index = p := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := N₀))
    (by rw [N₀.card_mul_index, hN0_c, hcard]; ring)
  have hD_dvd : Nat.card (commutator G) ∣ q * r * s :=
    hN0_c ▸ card_dvd_of_le (commutator_le_of_prime_index N₀ (hN0_i ▸ hp))
  have hD_ne : commutator G ≠ ⊥ := fun h ↦ hnc ((commutator_eq_bot_iff G).mp h)
  have hQ_cyc : IsCyclic (G ⧸ commutator G) :=
    Group.isCyclic_abelianization_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le
  have hnot_p : ∀ {a b c : ℕ}, a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c →
      ∀ l, l * (a * b * c) = p * q * r * s → Nat.card (commutator G) ≠ l :=
    fun {a b c} ha hb hc hab hac hbc l hl hDl ↦ by
      have hl_pos : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hl; omega
      have hQ_c : Nat.card (G ⧸ commutator G) = a * b * c := Nat.eq_of_mul_eq_mul_left hl_pos
        (by have hm := (commutator G).card_mul_index
            rw [index_eq_card, hDl, hcard] at hm; exact hm.trans hl.symm)
      have h8 := normalSubgroupCount_of_cyclic_three_primes hQ_cyc ha hb hc hab hac hbc hQ_c
      have hle := normalSubgroupCount_add_one_le_of_normal_ne_bot (commutator G) hD_ne; omega
  rcases dvd_three_primes_cases hq hr hs hD_dvd with
    h1 | hq' | hr' | hs' | hqr' | hqs' | hrs' | hqrs'
  · exact absurd (eq_bot_of_card_eq _ h1) hD_ne
  · exact (hnot_p hp hr hs (by omega) (by omega) hrs.ne q (by ring) hq').elim
  · exact (hnot_p hp hq hs hpq.ne (by omega) (by omega) r (by ring) hr').elim
  · exact (hnot_p hp hq hr hpq.ne (by omega) hqr.ne s (by ring) hs').elim
  · exact Or.inl hqr'
  · exact Or.inr (Or.inl hqs')
  · exact Or.inr (Or.inr hrs')
  · exfalso; have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
    let LD : NLat G := ⟨commutator G, mem_normalSublattice_iff.mpr inferInstance⟩
    have hbot_D : (⊥ : NLat G) ≠ LD := fun h ↦ hD_ne (congrArg Subtype.val h.symm)
    have h8 : 8 ≤ q * r * s := Nat.mul_le_mul (Nat.mul_le_mul hq.two_le hr.two_le) hs.two_le
    have hD_top : LD ≠ ⊤ := normalSublattice_ne_top_of_card_lt (by
      change Nat.card (commutator G) < Nat.card G
      rw [hqrs', hcard]; nlinarith only [hp.two_le, h8])
    have hbot_top := normalSublattice_bot_ne_top (G := G) (by rw [hcard]; omega)
    let S3 : Finset (NLat G) := {⊥, LD, ⊤}; let R := Finset.univ \ S3
    have hS3_sum : ∑ N ∈ S3, Nat.card (N : Subgroup G) = 1 + q * r * s + p * q * r * s := by
      rw [Finset.sum_insert (by simp [hbot_D, hbot_top]), Finset.sum_pair hD_top, card_nlat_bot,
        card_nlat_top, hcard, show Nat.card (LD : Subgroup G) = q * r * s from hqrs']; ring
    have hS3_card : S3.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hbot_D, hbot_top]), Finset.card_pair hD_top]
    obtain ⟨hRc, hRs⟩ := sdiff_card_sum_of_subset _ S3
    have hf_inj := injOn_card_normalSublattice hsq (R : Set (NLat G))
    let I := R.image (fun N : NLat G ↦ Nat.card (N : Subgroup G))
    have hI5 : I.card = 5 := by
      change (R.image _).card = 5; rw [Finset.card_image_of_injOn hf_inj]
      change (Finset.univ \ S3).card = 5; omega
    have hI_sub : I ⊆ ({p, q, r, s, p * q, p * r, p * s, q * r, q * s, r * s} : Finset ℕ) := by
      intro d hd; obtain ⟨N, hNR, rfl⟩ := Finset.mem_image.mp hd
      have hnot : N ∉ S3 := (Finset.mem_sdiff.mp hNR).2
      have hd_ne1 : Nat.card (N : Subgroup G) ≠ 1 :=
        fun h1 ↦ hnot (by rw [show N = ⊥ from Subtype.ext (eq_bot_of_card_eq _ h1)]; simp [S3])
      have hd_neG : Nat.card (N : Subgroup G) ≠ p * q * r * s := fun hG ↦ hnot (by
        rw [show N = ⊤ from Subtype.ext (eq_top_of_card_eq _ (hG.trans hcard.symm))]; simp [S3])
      have hd_neD : Nat.card (N : Subgroup G) ≠ q * r * s := fun hD ↦ hnot (by
        rw [show N = LD from normalSublattice_ext_of_card_eq hsq (hD.trans hqrs'.symm)]
        simp [S3])
      have hnot_idx : ∀ {l : ℕ}, l.Prime →
          Nat.card (N : Subgroup G) * l = p * q * r * s → False := fun {l} hl hmul ↦ by
        have _ := mem_normalSublattice_iff.mp N.2
        have hi : (N : Subgroup G).index = l := Nat.eq_of_mul_eq_mul_left Nat.card_pos
          (by rw [(N : Subgroup G).card_mul_index, hcard, hmul])
        obtain ⟨k, hk⟩ := hqrs' ▸ card_dvd_of_le (commutator_le_of_prime_index _ (hi ▸ hl))
        have h2 := (N : Subgroup G).card_mul_index; rw [hk, hi, hcard] at h2
        have hkp : k * l = p := Nat.eq_of_mul_eq_mul_left
          (mul_pos (mul_pos hq.pos hr.pos) hs.pos) (by linarith only [h2])
        have hl_eq : l = p :=
          ((Nat.dvd_prime hp).mp ⟨k, by linarith only [hkp]⟩).resolve_left hl.ne_one
        exact hd_neD
          (Nat.eq_of_mul_eq_mul_right hp.pos (by rw [hl_eq] at hmul; rw [hmul]; ring))
      rcases dvd_four_primes_cases hp hq hr hs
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
    have hsum_I := sum_five_subset_le hp hq hr hs hpq hqr hrs hI_sub hI5
    have hsum_R : ∑ N ∈ R, Nat.card (N : Subgroup G) = ∑ x ∈ I, x :=
      (Finset.sum_image (f := fun x ↦ x) hf_inj).symm
    have h2G := hL.normalSubgroupOrderSum_eq; rw [← hRs, hS3_sum, hsum_R, hcard] at h2G
    have h_arith : 1 + r * s + q * s + q * r + p * s + s + p * r < q * r * s := by
      have hps : p * s + s ≤ q * s := by nlinarith only [hpq]
      have hpr : p * r + r ≤ q * r := by nlinarith only [hpq]
      have := hp.two_le
      by_cases hq_eq : q = 3
      · subst hq_eq; have hp_eq : p = 2 := by omega
        subst hp_eq; obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (prime_ge_five hr (by omega))
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (prime_ge_seven hs (by omega))
        rw [ha, hb]; nlinarith only
      · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (prime_ge_five hq (by omega))
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (prime_ge_seven hr (by omega))
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (prime_ge_eleven hs (by omega))
        have h' : 1 + r * s + 2 * (q * s) + 2 * (q * r) < q * r * s := by
          rw [ha, hb, hc]; nlinarith only [Nat.zero_le (a * b * c)]
        linarith only [h', hps, hpr, hp.two_le]
    have hmul_p : 2 * (q * r * s) ≤ p * q * r * s :=
      (Nat.mul_le_mul_right _ hp.two_le).trans_eq (by ring)
    linarith only [h2G, hsum_I, h_arith, hmul_p]

private lemma rem_133_b {G : Type*} [Group G] {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) (hcount : Group.normalSubgroupCount G = 8)
    (hL : Group.IsLeinster G) (hD : Nat.card (commutator G) = q * r ∨
      Nat.card (commutator G) = q * s ∨ Nat.card (commutator G) = r * s) : p = 2 := by
  classical
  by_contra hp2; have := hL.finite
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq5 := prime_ge_five hq (by omega); have hr7 := prime_ge_seven hr (by omega)
  have hs11 := prime_ge_eleven hs (by omega)
  obtain ⟨v, M₁, M₂, hv, _, _, hM1_idx, hM2_idx, _, _,
      hM12, hM1_bot, hM1_top, hM2_bot, hM2_top, hall_idx⟩ :=
    prime_index_subgroups_of_commutator_two_primes hp hq hr hs hpq hqr hrs hcard hL hD
  have hv5 := prime_ge_five hv (by omega)
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  have h1155 : 1155 ≤ Nat.card G := by
    rw [hcard]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp3 hq5) hr7) hs11
  let T := Finset.univ \ ({⊥, ⊤, M₁, M₂} : Finset (NLat G))
  obtain ⟨hT4, hTs⟩ := sdiff_four_of_S4 _ hcount hM12 hM1_bot hM1_top hM2_bot hM2_top
    (normalSublattice_bot_ne_top (by omega))
  have hT_bound : 15 * ∑ N ∈ T, Nat.card (N : Subgroup G) ≤ 4 * Nat.card G := by
    have hsT := mul_sum_card_le T 15 1 fun N hN ↦ by
      have hmem := index_cases_of_not_mem_S4 hp hq hr hs hcard (Finset.mem_sdiff.mp hN).2 hall_idx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hpq15 := Nat.mul_le_mul hp3 hq5; have hpr21 := Nat.mul_le_mul hp3 hr7
      have hqr35 := Nat.mul_le_mul hq5 hr7
      have h15 : 15 ≤ (N : Subgroup G).index := by
        rcases hmem with h | h | h | h | h | h | h | h | h | h <;>
          nlinarith only [h, hp3, hq5, hr7, hs11, hpq15, hpr21, hqr35]
      nlinarith only [(N : Subgroup G).card_mul_index, h15]
    change T.card = 4 at hT4; rw [hT4, one_mul] at hsT; rwa [Finset.mul_sum]
  have hM1_le : 15 * Nat.card (M₁ : Subgroup G) ≤ 3 * Nat.card G := by
    have h := (M₁ : Subgroup G).card_mul_index; rw [hM1_idx] at h; nlinarith only [h, hv5]
  have hM2_le : 15 * Nat.card (M₂ : Subgroup G) ≤ 5 * Nat.card G := by
    have h := (M₂ : Subgroup G).card_mul_index; rw [hM2_idx] at h; nlinarith only [h, hp3]
  have h2G := hL.normalSubgroupOrderSum_eq; rw [← hTs] at h2G
  linarith only [h2G, hM1_le, hM2_le, h1155, hT_bound, Nat.card_pos (α := G)]

private lemma rem_133_c {G : Type*} [Group G] {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) (hcount : Group.normalSubgroupCount G = 8)
    (hL : Group.IsLeinster G) (hD : Nat.card (commutator G) = q * r ∨
      Nat.card (commutator G) = q * s ∨ Nat.card (commutator G) = r * s) :
    1 ≤ Nat.card {N : NLat G // (Nat.card (N : Subgroup G)).Prime} ∧
      2 ≤ Nat.card {N : NLat G //
        ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Nat.card (N : Subgroup G) = a * b} := by
  classical
  have := hL.finite
  have hsq : Squarefree (Nat.card G) := hcard ▸ squarefree_four_primes hp hq hr hs hpq hqr hrs
  have hnc := not_isMulCommutative_of_isLeinster_of_card_eq_four_primes
    hp hq hr hs hpq hqr hrs hcard hL
  obtain ⟨S₁, S₂, S₃, hsum, hS1, hS2, hS3, hS3_mem, hS2_mem, _, _⟩ :=
    normalSublattice_partition_four_primes hp hq hr hs hpq hqr hrs hcard hnc
  obtain ⟨v, M₁, M₂, hv, _, _, hM1_idx, hM2_idx, _, _,
      hM12, hM1_bot, hM1_top, hM2_bot, hM2_top, hall_idx⟩ :=
    prime_index_subgroups_of_commutator_two_primes hp hq hr hs hpq hqr hrs hcard hL hD
  have hS3_eq : S₃ = {M₁, M₂} := Finset.Subset.antisymm
    (fun N hN ↦ by rcases hall_idx N (hS3 N hN) with rfl | rfl <;> simp)
    (fun N hN ↦ by
      rcases Finset.mem_insert.mp hN with h | hN'
      · rw [h]; exact hS3_mem M₁ hM1_bot hM1_top (hM1_idx ▸ hv)
      · rw [Finset.mem_singleton.mp hN']; exact hS3_mem M₂ hM2_bot hM2_top (hM2_idx ▸ hp))
  have hS3_card : S₃.card = 2 := by rw [hS3_eq, Finset.card_pair hM12]
  have hS2_le : S₂.card ≤ 3 := by
    by_contra h4
    rcases normalSubgroupCount_eq_nine_or_twelve_of_four_le_S2 hnc hp hq hr hs hpq hqr hrs hcard
      hS2 (by omega) with ⟨h9, _⟩ | ⟨h12, _⟩ <;> omega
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
  let P2 : NLat G → Prop :=
    fun N ↦ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Nat.card (N : Subgroup G) = a * b
  have _ := finite_normalSublattice G
  have _ := Fintype.ofFinite {N : NLat G // (Nat.card (N : Subgroup G)).Prime}
  have _ := Fintype.ofFinite {N : NLat G // P2 N}
  obtain ⟨N, hN⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  obtain ⟨A, hAS, B, hBS, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < S₂.card)
  obtain ⟨a, b, ha, hb, _, hAab⟩ := hS2 A hAS; obtain ⟨c, d, hc, hd, _, hBcd⟩ := hS2 B hBS
  have h2le : 1 < (Finset.univ : Finset {N : NLat G // P2 N}).card :=
    Finset.one_lt_card.mpr ⟨⟨A, a, b, ha, hb, hAab⟩, Finset.mem_univ _,
      ⟨B, c, d, hc, hd, hBcd⟩, Finset.mem_univ _, fun h ↦ hAB (congrArg Subtype.val h)⟩
  exact ⟨@Nat.card_pos _ ⟨⟨N, hS1 N hN⟩⟩ inferInstance,
    by rw [Nat.card_eq_fintype_card, ← Finset.card_univ]; omega⟩

private lemma no_three_mul_commutator {G : Type*} [Group G] {u v : ℕ} (hu : u.Prime)
    (hv : v.Prime) (hu5 : 5 ≤ u) (hv5 : 5 ≤ v) (huv : u ≠ v) (hcard : Nat.card G = 6 * u * v)
    (hD : Nat.card (commutator G) = 3 * u) (hcount : Group.normalSubgroupCount G = 8)
    (hL : Group.IsLeinster G) : False := by
  classical
  have := hL.finite; have h3u : 3 < u := (by omega); have h3v : 3 < v := (by omega)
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
    (inferInstance : (commutator G).Normal) Nat.prime_three hu h3u hD
  let LKu : NLat G := ⟨Ku, mem_normalSublattice_iff.mpr hKu_n⟩
  let LD : NLat G := ⟨commutator G, mem_normalSublattice_iff.mpr inferInstance⟩
  have hLKu_c : Nat.card (LKu : Subgroup G) = u := hKu_card
  have hLD_c : Nat.card (LD : Subgroup G) = 3 * u := hD
  have hM1_c : Nat.card (M₁ : Subgroup G) = 6 * u := by rw [hM1_card]; ring
  have htop_c : Nat.card ((⊤ : NLat G) : Subgroup G) = 6 * u * v := card_nlat_top.trans hcard
  have hne : ∀ {A B : NLat G}, Nat.card (A : Subgroup G) < Nat.card (B : Subgroup G) → A ≠ B :=
    fun hlt ↦ ne_of_apply_ne (fun L : NLat G ↦ Nat.card (L : Subgroup G)) hlt.ne
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  let T6 : Finset (NLat G) := {⊥, LKu, LD, M₁, M₂, ⊤}; let R := Finset.univ \ T6
  obtain ⟨hT6, hT6_sum', hn1, hn2, hn3⟩ := finset_six_props
    (f := fun L : NLat G ↦ Nat.card (L : Subgroup G))
    (a := ⊥) (b := LKu) (c := LD) (d := M₁) (e := M₂) (g := ⊤)
    (by rw [card_nlat_bot, hLKu_c]; omega) (by rw [hLKu_c, hLD_c]; omega)
    (by rw [hLD_c, hM1_c]; omega) (by rw [hM1_c, hM2_card]; nlinarith only [hu5, hv5])
    (by rw [hM2_card, htop_c]; nlinarith only [hu5, hv5])
  have hT6_card : T6.card = 6 := hT6
  have hT6_sum : ∑ N ∈ T6, Nat.card (N : Subgroup G) =
      1 + u + 3 * u + 6 * u + 3 * u * v + 6 * u * v := by
    rw [show ∑ N ∈ T6, Nat.card (N : Subgroup G) = _ from hT6_sum',
      card_nlat_bot, hLKu_c, hLD_c, hM1_c, hM2_card, htop_c]
  obtain ⟨hRc, hRs⟩ := sdiff_card_sum_of_subset _ T6
  change R.card + T6.card = _ at hRc
  rw [hT6_card, hcount] at hRc
  change (∑ N ∈ R, Nat.card (N : Subgroup G)) + ∑ N ∈ T6, Nat.card (N : Subgroup G) = _ at hRs
  obtain ⟨Y, Z, hYZ, hR_eq⟩ := Finset.card_eq_two.mp (by omega : R.card = 2)
  have hsum_YZ :
      Nat.card (Y : Subgroup G) + Nat.card (Z : Subgroup G) + 1 + 10 * u = 3 * u * v := by
    have h2G := hL.normalSubgroupOrderSum_eq
    rw [← hRs, hT6_sum, hR_eq, Finset.sum_pair hYZ, hcard] at h2G; linarith only [h2G]
  have hpar : Odd (Nat.card (Y : Subgroup G)) ↔ Odd (Nat.card (Z : Subgroup G)) := by
    let P : NLat G → Prop := fun N ↦ Odd (Nat.card (N : Subgroup G))
    have heven : Even (Finset.univ.filter P).card := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using
        Group.even_card_odd_normalSubgroups_of_isLeinster hL
    have ho_u := hu.odd_of_ne_two (by omega); have ho_v := hv.odd_of_ne_two (by omega)
    have hPb : P ⊥ := (by simp only [P, card_nlat_bot]; decide)
    have hPK : P LKu := (by simp only [P, hLKu_c]; exact ho_u)
    have hPD : P LD := (by simp only [P, hLD_c]; exact (by decide : Odd 3).mul ho_u)
    have hP1 : ¬ P M₁ :=
      (by simp only [P, hM1_c]; exact Nat.not_odd_iff_even.mpr ⟨3 * u, by ring⟩)
    have hP2 : P M₂ :=
      (by simp only [P, hM2_card]; exact ((by decide : Odd 3).mul ho_u).mul ho_v)
    have hPt : ¬ P ⊤ :=
      (by simp only [P, htop_c]; exact Nat.not_odd_iff_even.mpr ⟨3 * u * v, by ring⟩)
    have hT6_odd : (T6.filter P).card = 4 := by
      have hfil : T6.filter P = {⊥, LKu, LD, M₂} := by
        simp only [T6, Finset.filter_insert, Finset.filter_singleton,
          hPb, hPK, hPD, hP1, hP2, hPt, ↓reduceIte]; rfl
      rw [hfil, Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
        Finset.card_pair hn3]
    have hpart : (Finset.univ.filter P).card = 4 + (R.filter P).card := by
      have hun : Finset.univ.filter P = T6.filter P ∪ R.filter P := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, R]
        exact ⟨fun hx ↦ (em (x ∈ T6)).imp (⟨·, hx⟩) (⟨·, hx⟩), fun h ↦ h.elim (·.2) (·.2)⟩
      rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1), hT6_odd]
    obtain ⟨k, hk⟩ := heven; rw [hR_eq] at hpart
    by_cases hY : P Y <;> by_cases hZ : P Z
    · exact iff_of_true hY hZ
    · simp only [Finset.filter_insert, Finset.filter_singleton, hY, hZ, ↓reduceIte,
        Finset.card_insert_of_notMem (Finset.notMem_empty Y), Finset.card_empty] at hpart; omega
    · simp only [Finset.filter_insert, Finset.filter_singleton, hY, hZ, ↓reduceIte,
        Finset.card_singleton] at hpart; omega
    · exact iff_of_false hY hZ
  have hR_prime : ∀ {M : NLat G} {q : ℕ},
      q.Prime → q ≠ u → Nat.card (M : Subgroup G) = q → M ∈ R := fun {M q} hq hqu hMq ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hMT ↦ by
      simp only [T6, Finset.mem_insert, Finset.mem_singleton] at hMT
      rcases hMT with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq.ne_one (hMq.symm.trans card_nlat_bot)
      · exact hqu (hMq.symm.trans hLKu_c)
      · exact Nat.not_prime_mul (by decide) hu.ne_one (hLD_c ▸ hMq ▸ hq)
      · exact Nat.not_prime_mul (by decide) hu.ne_one (hM1_c ▸ hMq ▸ hq)
      · exact Nat.not_prime_mul (by nlinarith only [hu5]) hv.ne_one (hM2_card ▸ hMq ▸ hq)
      · exact Nat.not_prime_mul (by nlinarith only [hu5]) hv.ne_one (htop_c ▸ hMq ▸ hq)⟩
  have hR_cls : ∀ N ∈ R,
      (¬ Odd (Nat.card (N : Subgroup G)) ∧ Nat.card (N : Subgroup G) ≤ 2 * u) ∨
        (Nat.card (N : Subgroup G) = 3 ∨ Nat.card (N : Subgroup G) = v ∨
          Nat.card (N : Subgroup G) = u * v) := fun N hN ↦ by
    have hnot : N ∉ T6 := (Finset.mem_sdiff.mp hN).2
    have _ := mem_normalSublattice_iff.mp N.2
    have hne_T : ∀ {B : NLat G} {k : ℕ}, Nat.card (B : Subgroup G) = k → B ∈ T6 →
        Nat.card (N : Subgroup G) = k → False := fun hBk hBT hNk ↦
      hnot ((normalSublattice_ext_of_card_eq hsq (hNk.trans hBk.symm)).symm ▸ hBT)
    have ht0 : (⊥ : NLat G) ∈ T6 := Finset.mem_insert_self _ _
    have ht1 : LKu ∈ T6 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have ht2 : LD ∈ T6 :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have ht3 : M₁ ∈ T6 := (by simp only [T6, Finset.mem_insert, true_or, or_true])
    have ht4 : M₂ ∈ T6 := (by simp only [T6, Finset.mem_insert, true_or, or_true])
    have ht5 : (⊤ : NLat G) ∈ T6 :=
      (by simp only [T6, Finset.mem_insert, Finset.mem_singleton, or_true])
    have hnot_idx : ∀ {l : ℕ}, l.Prime → Nat.card (N : Subgroup G) * l = 6 * u * v → False :=
      fun {l} hl hmul ↦ by
        have hi : (N : Subgroup G).index = l := Nat.eq_of_mul_eq_mul_left Nat.card_pos
          (by rw [(N : Subgroup G).card_mul_index, hcard, hmul])
        exact (hall_idx N (hi ▸ hl)).elim (fun h ↦ hnot (h ▸ ht3)) (fun h ↦ hnot (h ▸ ht4))
    rcases dvd_four_primes_cases Nat.prime_two Nat.prime_three hu hv
        (hcard' ▸ card_subgroup_dvd_card (N : Subgroup G)) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact (hne_T card_nlat_bot ht0 h).elim
    · exact Or.inl ⟨by rw [h]; decide, by omega⟩
    · exact Or.inr (Or.inl h)
    · exact (hne_T hLKu_c ht1 h).elim
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl ⟨by rw [h]; decide, by omega⟩
    · exact Or.inl ⟨Nat.not_odd_iff_even.mpr ⟨u, by rw [h]; ring⟩, by rw [h]⟩
    · exfalso
      have hcopND : (Nat.card (N : Subgroup G)).Coprime (Nat.card (commutator G)) :=
        (Nat.squarefree_mul_iff.mp (show Squarefree
          (Nat.card (N : Subgroup G) * Nat.card (commutator G)) from by
            rw [h, hD]; convert hsq using 1; rw [hcard]; ring)).1
      have hτ := Group.normalSubgroupCount_eq_mul_of_normal_isComplement
        (isComplement'_of_card_mul_and_disjoint (by rw [h, hD, hcard]; ring)
          (disjoint_of_coprime_card hcopND)) hcopND
      rcases structure_of_two_primes_group Nat.prime_two hv (by omega) h with
          ⟨_, hNτ, _⟩ | ⟨_, hNτ, _⟩ <;>
        rcases structure_of_two_primes_group Nat.prime_three hu h3u hD with
          ⟨_, hDτ, _⟩ | ⟨_, hDτ, _⟩ <;> (rw [hcount, hNτ, hDτ] at hτ; omega)
    · exact (hne_T hLD_c ht2 h).elim
    · exfalso
      obtain ⟨Kv, hKv_n, hKv_card⟩ :=
        exists_normal_of_normal_two_primes inferInstance Nat.prime_three hv h3v h
      let LKv : NLat G := ⟨Kv, mem_normalSublattice_iff.mpr hKv_n⟩
      let LK3 : NLat G := N ⊓ LD
      have hKv_c : Nat.card (LKv : Subgroup G) = v := hKv_card
      have hK3_c : Nat.card (LK3 : Subgroup G) = 3 := by
        change Nat.card ↥((N : Subgroup G) ⊓ commutator G) = 3
        rw [card_inf_eq_gcd_of_squarefree hsq, h, hD, Nat.gcd_mul_left,
          ((Nat.coprime_primes hv hu).mpr huv.symm).gcd_eq_one, mul_one]
      have hR2 : R.card = 2 := by rw [hR_eq, Finset.card_pair hYZ]
      have h3le := three_le_card_of_mem
        (hne (A := LKv) (B := N) (by rw [h, hKv_c]; nlinarith only [hv5])).symm
        (hne (A := LK3) (B := N) (by rw [h, hK3_c]; nlinarith only [hv5])).symm
        (hne (A := LK3) (B := LKv) (by rw [hKv_c, hK3_c]; omega)).symm
        hN (hR_prime hv huv.symm hKv_c) (hR_prime Nat.prime_three (by omega) hK3_c); omega
    · exact Or.inr (Or.inr (Or.inr h))
    · exact (hne_T hM1_c ht3 (by rw [h])).elim
    · exact (hnot_idx hu (by rw [h]; ring)).elim
    · exact (hnot_idx Nat.prime_three (by rw [h]; ring)).elim
    · exact (hne_T hM2_card ht4 (by rw [h])).elim
    · exact (hne_T htop_c ht5 (by rw [h])).elim
  have hY_R : Y ∈ R := by rw [hR_eq]; simp
  have hZ_R : Z ∈ R := by rw [hR_eq]; simp
  by_cases hodd : Odd (Nat.card (Y : Subgroup G))
  · have hYc := (hR_cls Y hY_R).resolve_left fun h ↦ h.1 hodd
    have hZc := (hR_cls Z hZ_R).resolve_left fun h ↦ h.1 (hpar.mp hodd)
    have hYZ_ne := card_normalSublattice_ne hsq hYZ
    by_cases hv_eq : v = 5
    · subst hv_eq
      have : Nat.card (Y : Subgroup G) ≤ 5 := by rcases hYc with h | h | h <;> omega
      have : Nat.card (Z : Subgroup G) ≤ 5 := by rcases hZc with h | h | h <;> omega
      omega
    · have hv7 := prime_ge_seven hv (by omega)
      have hYZ_le : Nat.card (Y : Subgroup G) + Nat.card (Z : Subgroup G) ≤ v + u * v := by
        rcases hYc with h1 | h1 | h1 <;> rcases hZc with h2 | h2 | h2 <;>
          first | exact absurd (h1.trans h2.symm) hYZ_ne | nlinarith only [h1, h2, hu5, hv7]
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hu5
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hv7
      rw [ha, hb] at hsum_YZ hYZ_le; nlinarith only [hsum_YZ, hYZ_le]
  · have hevenZ : ¬ Odd (Nat.card (Z : Subgroup G)) := fun h ↦ hodd (hpar.mpr h)
    have hodd_cls : ∀ {N : NLat G}, (Nat.card (N : Subgroup G) = 3 ∨
        Nat.card (N : Subgroup G) = v ∨ Nat.card (N : Subgroup G) = u * v) →
        Odd (Nat.card (N : Subgroup G)) := fun h ↦ by
      rcases h with h' | h' | h' <;> rw [h']
      exacts [by decide, hv.odd_of_ne_two (by omega),
        (hu.odd_of_ne_two (by omega)).mul (hv.odd_of_ne_two (by omega))]
    have := ((hR_cls Y hY_R).resolve_right fun h ↦ hodd (hodd_cls h)).2
    have := ((hR_cls Z hZ_R).resolve_right fun h ↦ hevenZ (hodd_cls h)).2
    have : 15 * u ≤ 3 * u * v := by nlinarith only [hu5, hv5]
    omega

private lemma rem_133_d {G : Type*} [Group G] {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) (hcount : Group.normalSubgroupCount G = 8)
    (hL : Group.IsLeinster G) (hD : Nat.card (commutator G) = q * r ∨
      Nat.card (commutator G) = q * s ∨ Nat.card (commutator G) = r * s) (hp2 : p = 2) :
    ¬ 3 ∣ Nat.card G := by
  classical
  intro h3; have := hL.finite; subst hp2
  have hq3 := prime_three_of_dvd_mul_lt hq hr hs hqr hrs
    ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬ 3 ∣ 2)).dvd_of_dvd_mul_left
      (show 3 ∣ 2 * (q * r * s) from by convert hcard ▸ h3 using 1; ring)) (by omega)
  subst hq3; have hr5 := prime_ge_five hr (by omega); have hs5 : 5 ≤ s := (by omega)
  rcases hD with hDr | hDs | hDrs
  · exact no_three_mul_commutator hr hs hr5 hs5 hrs.ne (by rw [hcard]) hDr hcount hL
  · exact no_three_mul_commutator hs hr hs5 hr5 hrs.ne' (by rw [hcard]; ring) hDs hcount hL
  · have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
    obtain ⟨v, M₁, M₂, _, _, hvD, _, _, hM1_c, hM2_c,
        hM12, hM1_bot, hM1_top, hM2_bot, hM2_top, _⟩ :=
      prime_index_subgroups_of_commutator_two_primes Nat.prime_two Nat.prime_three hr hs
        (by decide) hqr hrs hcard hL (Or.inr (Or.inr hDrs))
    rw [hDrs] at hvD hM1_c hM2_c
    have hv_eq : v = 3 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.eq_of_mul_eq_mul_right (mul_pos hr.pos hs.pos) (by linarith only [hvD]))
    subst hv_eq
    let LD : NLat G := ⟨commutator G, mem_normalSublattice_iff.mpr inferInstance⟩
    have hD_bot : LD ≠ ⊥ := normalSublattice_ne_bot_of_one_lt_card
      (by change 1 < Nat.card (commutator G); rw [hDrs]; nlinarith only [hr5, hs5])
    have hD_top : LD ≠ ⊤ := normalSublattice_ne_top_of_card_lt (by
      change Nat.card (commutator G) < Nat.card G; rw [hDrs, hcard]; nlinarith only [hr5, hs5])
    have mkD : ∀ {M : NLat G} {k : ℕ}, Nat.card (M : Subgroup G) = r * s * k → 2 ≤ k → LD ≠ M :=
      fun {M k} hMk hk h ↦ by
        have hc := congrArg (fun L : NLat G ↦ Nat.card (L : Subgroup G)) h
        change Nat.card (commutator G) = Nat.card (M : Subgroup G) at hc; rw [hDrs, hMk] at hc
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
exactly $8$ normal subgroups: $|[G, G]| \in \{qr, qs, rs\}$, $p = 2$, $G$ has at least one normal
subgroup of prime order and at least two normal subgroups of two-prime order, and
$3 \nmid |G|$. -/
theorem rem_133 {G : Type*} [Group G] {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s)
    (hcount : Group.normalSubgroupCount G = 8) (hL : Group.IsLeinster G) :
    (Nat.card (commutator G) = q * r ∨ Nat.card (commutator G) = q * s ∨
        Nat.card (commutator G) = r * s) ∧
      p = 2 ∧
      (1 ≤ Nat.card {N : Subgroup.normalSublattice G // (Nat.card (N : Subgroup G)).Prime} ∧
        2 ≤ Nat.card {N : Subgroup.normalSublattice G //
          ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Nat.card (N : Subgroup G) = a * b}) ∧
      ¬ 3 ∣ Nat.card G :=
  have hD := rem_133_a hp hq hr hs hpq hqr hrs hcard hcount hL
  have hp2 := rem_133_b hp hq hr hs hpq hqr hrs hcard hcount hL hD
  ⟨hD, hp2, rem_133_c hp hq hr hs hpq hqr hrs hcard hcount hL hD,
    rem_133_d hp hq hr hs hpq hqr hrs hcard hcount hL hD hp2⟩
end Remark133

section Lemma511
open Subgroup (index_dvd_card)

/-- No group of squarefree order $pqrs$ ($p < q < r < s$ primes) with exactly $8$ normal subgroups
is a Leinster group. -/
theorem lem_511 {G : Type*} [Group G] {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) (hcount : Group.normalSubgroupCount G = 8) :
    ¬ Group.IsLeinster G := by
  classical
  intro hL; have := hL.finite
  obtain ⟨hD, hp2, _, hndvd3⟩ := rem_133 hp hq hr hs hpq hqr hrs hcard hcount hL; subst hp2
  have hq3 : q ≠ 3 := fun h3 ↦ hndvd3 (hcard ▸ h3 ▸
    (dvd_mul_left 3 2).trans ((dvd_mul_right _ r).trans (dvd_mul_right _ s)))
  have hq5 := prime_ge_five hq (by omega); have hr7 := prime_ge_seven hr (by omega)
  have hs11 := prime_ge_eleven hs (by omega)
  have hsq : Squarefree (Nat.card G) :=
    hcard ▸ squarefree_four_primes Nat.prime_two hq hr hs hpq hqr hrs
  obtain ⟨v, M₁, M₂, hv, _, _, hM1_idx, hM2_idx, _, _,
      hM12, hM1_bot, hM1_top, hM2_bot, hM2_top, hall_idx⟩ :=
    prime_index_subgroups_of_commutator_two_primes Nat.prime_two hq hr hs hpq hqr hrs hcard hL hD
  have hv3 : v ≠ 3 := fun h3 ↦
    hndvd3 (by rw [← h3, ← hM1_idx]; exact index_dvd_card (H := (M₁ : Subgroup G)))
  have hv5 := prime_ge_five hv (by have := hv.two_le; omega)
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  have h770 : 770 ≤ Nat.card G := by
    rw [hcard]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hq5) hr7) hs11
  let R := Finset.univ \ ({⊥, ⊤, M₁, M₂} : Finset (NLat G))
  obtain ⟨hR4, hRs⟩ := sdiff_four_of_S4 _ hcount hM12 hM1_bot hM1_top hM2_bot hM2_top
    (normalSublattice_bot_ne_top (by omega))
  have hidx_cls : ∀ N ∈ R, (N : Subgroup G).index = 2 * q ∨ (N : Subgroup G).index = 2 * r ∨
      22 ≤ (N : Subgroup G).index := fun N hN ↦ by
    have hmem := index_cases_of_not_mem_S4 Nat.prime_two hq hr hs hcard
      (Finset.mem_sdiff.mp hN).2 hall_idx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have h2q := Nat.mul_le_mul_left 2 hq5; have h2r := Nat.mul_le_mul_left 2 hr7
    have hqr35 := Nat.mul_le_mul hq5 hr7; have hqs55 := Nat.mul_le_mul hq5 hs11
    have hrs77 := Nat.mul_le_mul hr7 hs11
    rcases hmem with h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    all_goals exact Or.inr (Or.inr (by
      nlinarith only [h, hq5, hr7, hs11, h2q, h2r, hqr35, hqs55, hrs77]))
  let Q1 := R.filter fun N : NLat G ↦ (N : Subgroup G).index = 2 * q
  let Q2 := R.filter fun N : NLat G ↦ (N : Subgroup G).index = 2 * r
  have hQ1 : Q1.card ≤ 1 := card_filter_index_eq_le_one hsq R (2 * q)
  have hQ2 : Q2.card ≤ 1 := card_filter_index_eq_le_one hsq R (2 * r)
  have hR_bound : 770 * ∑ N ∈ R, Nat.card (N : Subgroup G) ≤ 202 * Nat.card G := by
    rw [Finset.mul_sum]
    have hs := Finset.sum_le_sum (s := R) fun N hN ↦ show 770 * Nat.card (N : Subgroup G) ≤
        35 * Nat.card G + (if N ∈ Q1 then 42 * Nat.card G else 0) +
          (if N ∈ Q2 then 20 * Nat.card G else 0) by
      have hm := (N : Subgroup G).card_mul_index
      rcases hidx_cls N hN with h | h | h
      · have hmem : N ∈ Q1 := Finset.mem_filter.mpr ⟨hN, h⟩
        rw [h] at hm; simp only [hmem, ↓reduceIte]; split_ifs <;> nlinarith only [hm, hq5]
      · have hmem : N ∈ Q2 := Finset.mem_filter.mpr ⟨hN, h⟩
        rw [h] at hm; simp only [hmem, ↓reduceIte]; split_ifs <;> nlinarith only [hm, hr7]
      · split_ifs <;> nlinarith only [hm, h]
    have hR_card : R.card = 4 := hR4
    have hRQ1 : R ∩ Q1 = Q1 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    have hRQ2 : R ∩ Q2 = Q2 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, hRQ1, hRQ2, Finset.sum_const,
      smul_eq_mul, hR_card] at hs
    nlinarith only [hs, hQ1, hQ2, Nat.card_pos (α := G)]
  have hM1_le : 770 * Nat.card (M₁ : Subgroup G) ≤ 154 * Nat.card G := by
    have h := (M₁ : Subgroup G).card_mul_index; rw [hM1_idx] at h; nlinarith only [h, hv5]
  have hM2_le : 770 * Nat.card (M₂ : Subgroup G) = 385 * Nat.card G := by
    have h := (M₂ : Subgroup G).card_mul_index; rw [hM2_idx] at h; linarith only [h]
  have h2G := hL.normalSubgroupOrderSum_eq; rw [← hRs] at h2G
  linarith only [h2G, hM1_le, hM2_le, h770, hR_bound, Nat.card_pos (α := G)]
end Lemma511
end Papers.arxiv_1911_04829
end
