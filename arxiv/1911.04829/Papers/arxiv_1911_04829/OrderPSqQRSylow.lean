module

public import PaperLib.GroupTheory.Finite.LeinsterGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_1911_04829.OrderPSqQRNormal

import PaperLib.GroupTheory.ElementOrderSum.Basic
import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
import PaperLib.GroupTheory.Finite.LeinsterNormalBound
import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Divisors

/-!
# Section 2 (Part 1): Non-Normal Sylow $p$-Subgroup and $|[G, G]| \neq r, qr$ (`arXiv:1911.04829`)

Formalization of Lemmas 2.2–2.4 of Section 2 of Sekhar Jyoti Baishya,
*On Leinster groups of order $pqrs$* (`arXiv:1911.04829v1`, `CC0 1.0`), using standard Lean axioms
only:

* `Papers.arxiv_1911_04829.lem_506`: $T_p \not\trianglelefteq G$.
* `Papers.arxiv_1911_04829.lem_6`: $|[G, G]| \neq r$.
* `Papers.arxiv_1911_04829.lem_60`: $|[G, G]| \neq q r$.
-/

public section

open Subgroup
open scoped commutatorElement Pointwise

namespace Papers.arxiv_1911_04829

section LocalHelpers

private abbrev mkNL {G : Type*} [Group G] (S : Subgroup G) [S.Normal] :
    Subgroup.normalSublattice G := ⟨S, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩

private lemma card_sup_mul_card_inf {G : Type*} [Group G] [Finite G] (M N : Subgroup G)
    [N.Normal] : Nat.card ↥(M ⊔ N) * Nat.card ↥(M ⊓ N) = Nat.card M * Nat.card N :=
  ((Subgroup.card_mul_card_eq_card_sup_mul_card_inf_iff M N).mpr
    (Subgroup.mul_normal M N).symm).symm

private lemma card_quotient_of_mul_eq {G : Type*} [Group G] {N : Subgroup G} {a b : ℕ}
    (hb : b ≠ 0) (hG : Nat.card G = a * b) (hN : Nat.card N = b) : Nat.card (G ⧸ N) = a :=
  mul_right_cancel₀ hb (by rw [← hG, ← hN]; exact N.card_eq_card_quotient_mul_card_subgroup.symm)

private lemma index_of_card_mul {G : Type*} [Group G] [Finite G] {H : Subgroup G} {c k : ℕ}
    (hc : Nat.card H = c) (hG : c * k = Nat.card G) : H.index = k :=
  Nat.eq_of_mul_eq_mul_left (hc ▸ Nat.card_pos) (by rw [hG, ← H.card_mul_index, hc])

private lemma inf_eq_bot_of_coprime {G : Type*} [Group G] (A B : Subgroup G)
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) : A ⊓ B = ⊥ :=
  (A ⊓ B).eq_bot_iff_card.mpr (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd
    (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)))

private lemma not_prime_sq_dvd_p2qr {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (hpa : p ≠ a) (hab : a ≠ b) : ¬ a ^ 2 ∣ p ^ 2 * a * b := fun h ↦ by
  have h1 : a ∣ p ^ 2 * b := (Nat.mul_dvd_mul_iff_left ha.pos).mp
    (by rw [← sq, show a * (p ^ 2 * b) = p ^ 2 * a * b by ring]; exact h)
  rcases ha.dvd_mul.mp h1 with h' | h'
  · exact hpa.symm ((Nat.prime_dvd_prime_iff_eq ha hp).mp (ha.dvd_of_dvd_pow h'))
  · exact hab ((Nat.prime_dvd_prime_iff_eq ha hb).mp h')

end LocalHelpers

/-! ### 1. Lemma 2.2 (`\label{506}`): Sylow $p$-Subgroup Is Not Normal -/

/-- **Lemma 2.2** (`\label{506}`): If $G$ is a Leinster group of order $p^2 q r$ with primes
$p < q < r$, then any Sylow $p$-subgroup of $G$ is not normal in $G$. -/
theorem lem_506 {G : Type*} [Group G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hcard : Nat.card G = p ^ 2 * q * r)
    (hL : Group.IsLeinster G) (P : Sylow p G) : ¬ (P : Subgroup G).Normal := by
  classical
  have : Finite G := hL.finite
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩; have : Fact r.Prime := ⟨hr⟩
  have hnc := not_isMulCommutative_of_isLeinster_p2qr hp hq hr hpq hqr hcard hL
  have htau :=
    Group.seven_lt_normalSubgroupCount_of_isLeinster_of_card_eq_prime_sq_mul_prime_mul_prime
      hp hq hr hpq.ne (by omega) hqr.ne hcard hL
  intro hPn
  have hP_card : Nat.card P = p ^ 2 := card_sylow_of_mul_eq hp (((Nat.coprime_primes hp hq).mpr
    hpq.ne).mul_right ((Nat.coprime_primes hp hr).mpr (by omega))) 2 (by rw [hcard]; ring) P
  have hQ_card : Nat.card (G ⧸ P.toSubgroup) = q * r :=
    card_quotient_of_mul_eq (sq_pos_of_pos hp.pos).ne' (by rw [hcard]; ring) hP_card
  obtain ⟨Rbar⟩ := (inferInstance : Nonempty (Sylow r (G ⧸ P.toSubgroup)))
  have ⟨hRbar_n, hRbar_c⟩ := sylow_normal_of_card_eq_mul hq hr hqr hQ_card Rbar
  let N : Subgroup G := Rbar.toSubgroup.comap (QuotientGroup.mk' P.toSubgroup)
  have hNn : N.Normal := Subgroup.Normal.comap hRbar_n _
  have hN_idx : N.index = q := (Rbar.toSubgroup.index_comap_of_surjective
    (QuotientGroup.mk'_surjective P.toSubgroup)).trans
    (index_of_card_mul hRbar_c (by rw [hQ_card, mul_comm]))
  have hN_card : Nat.card N = p ^ 2 * r := Nat.eq_of_mul_eq_mul_right hq.pos
    (by have hm := N.card_mul_index; rw [hN_idx, hcard] at hm; linarith only [hm])
  have hP_le_N : P.toSubgroup ≤ N := fun x hx ↦ by
    change QuotientGroup.mk' P.toSubgroup x ∈ Rbar.toSubgroup
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact Rbar.toSubgroup.one_mem
  let P_N : Subgroup N := P.toSubgroup.subgroupOf N
  have : P_N.Normal := Subgroup.Normal.subgroupOf hPn N
  have hPN_card : Nat.card P_N = p ^ 2 := (Subgroup.card_map_of_injective
    N.subtype_injective).symm.trans (by rw [Subgroup.map_subgroupOf_eq_of_le hP_le_N, hP_card])
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hPN_card
  have hPN_Z : P_N ≤ Subgroup.center N := le_center_of_normal_abelian_coprime_mulAut P_N <| by
    rw [card_quotient_of_mul_eq (sq_pos_of_pos hp.pos).ne' (by rw [hN_card, mul_comm]) hPN_card]
    exact hr.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := IsPGroup.eq_two_and_three_of_prime_dvd_card_mulAut_of_card_sq hp hr (by omega)
        hPN_card hd
      have := hp.two_le; omega
  have hN_comm : IsMulCommutative N :=
    let _ : IsCyclic (N ⧸ P_N) := isCyclic_of_prime_card ((Subgroup.index_eq_card P_N).symm.trans
      (index_of_card_mul hPN_card (by rw [hN_card])))
    MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' P_N)
      (by simpa [QuotientGroup.ker_mk'] using hPN_Z)
  have hcz : Nat.card (_root_.commutator G) * Nat.card (Subgroup.center G) = p ^ 2 * r :=
    Nat.eq_of_mul_eq_mul_left hq.pos (by
      rw [← mul_assoc, ← Group.card_eq_prime_mul_card_commutator_mul_card_center hq hnc hN_idx,
        hcard]; ring)
  by_cases hq3 : q = 3
  · subst hq3; obtain rfl : p = 2 := by have := hp.two_le; omega
    have hG12 : Nat.card G = 12 * r := by rw [hcard]; norm_num
    have hN4 : Nat.card N = 4 * r := by rw [hN_card]; norm_num
    have hP4 : Nat.card P.toSubgroup = 4 := by rw [hP_card]; norm_num
    have hcz4 : Nat.card (_root_.commutator G) * Nat.card (Subgroup.center G) = 4 * r := by
      simpa using hcz
    have hr_odd : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
    obtain ⟨R, hRn, _, hR_card⟩ := exists_characteristic_sylow_of_comm_coprime hr
      (((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).pow_right 2) (mul_comm 4 r ▸ hN4)
    have huniq_P (M : Subgroup G) (_ : M.Normal) (hM : Nat.card M = 4) : M = P.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge ((IsPGroup.of_card
        (by rw [hM]; decide : Nat.card M = 2 ^ 2)).le_sylow_of_normal P) (by rw [hM, hP4])
    have hcyc_ab := Group.isCyclic_abelianization_of_normalSubgroupOrderSum_le
      hL.normalSubgroupOrderSum_eq.le
    have hdiv_inj := p2qrDiv_inj Nat.prime_two Nat.prime_three hr (by decide) (by omega) (by omega)
    let hne_lg {d : ℕ} hnd hd (M : Subgroup G) [M.Normal] :=
      ne_card_of_commutator_not_dvd Nat.prime_two Nat.prime_three hr hcard (d := d) hnd hd M
    have h2_2r_false (M2 : Subgroup.normalSublattice G) (hM2 : Nat.card (M2 : Subgroup G) = 2)
        {c q₀} (hc : Nat.card (_root_.commutator G) = c)
        (hQ : Nat.card (G ⧸ _root_.commutator G) = q₀) (d1 d2 d3 : ℕ) (hd1 : d1 ∣ q₀)
        (hd2 : d2 ∣ q₀) (hd3 : d3 ∣ q₀) (e1 : c * d1 = 2 * r) (e2 : c * d2 = 4 * r)
        (e3 : c * d3 = 6 * r) : False := by
      obtain ⟨M2r, h2r⟩ := exists_normal_card_mul_of_commutator hcyc_ab hc hQ d1 hd1
      obtain ⟨M4r, h4r⟩ := exists_normal_card_mul_of_commutator hcyc_ab hc hQ d2 hd2
      obtain ⟨M6r, h6r⟩ := exists_normal_card_mul_of_commutator hcyc_ab hc hQ d3 hd3
      have hle := (normalSubgroupCount_and_sum_ge_of_list (G := G) (p2qrDiv 2 3 r) hdiv_inj
        [0, 1, 3, 4, 6, 9, 10, 11] (by decide) fun i hi ↦ by
          (fin_cases i <;> first | exact absurd hi (by decide) | rw [p2qrDiv_def]; dsimp) <;>
          [exact ⟨⊥, Subgroup.card_bot⟩; exact ⟨M2, hM2⟩; exact ⟨mkNL R, hR_card⟩;
           exact ⟨mkNL P.toSubgroup, hP4⟩; exact ⟨M2r, h2r.trans e1⟩; exact ⟨M4r, h4r.trans e2⟩;
           exact ⟨M6r, h6r.trans e3⟩;
           exact ⟨⊤, by change Nat.card (⊤ : Subgroup G) = _; rw [Subgroup.card_top, hG12]⟩]).2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p2qrDiv_def] at hle
      dsimp at hle; linarith only [hL.normalSubgroupOrderSum_eq, hle, hG12]
    have hno_2_of_Z_odd {z : ℕ} (hz : z % 2 = 1) (hZ : Nat.card (Subgroup.center G) = z)
        (M : Subgroup G) [M.Normal] (hM2 : Nat.card M = 2) : False := by
      have hd := Subgroup.card_dvd_of_le (normal_le_center_of_card_eq_two hM2)
      rw [hM2, hZ] at hd; obtain ⟨t, _⟩ := hd; omega
    have h4_4r_false {z : ℕ} (hz_odd : z % 2 = 1) (hZ : Nat.card (Subgroup.center G) = z)
        (h4d : 4 ∣ Nat.card (_root_.commutator G)) (l : List (Fin 12)) (hl : l.Nodup)
        (hlen : l.length ≤ 7) (h5 : (5 : Fin 12) ∉ l) (h6 : (6 : Fin 12) ∉ l)
        (hrem : ∀ i ∉ l, i ≠ 1 → i ≠ 5 → i ≠ 7 → i ≠ 10 →
          ∀ M : Subgroup G, M.Normal → Nat.card M ≠ p2qrDiv 2 3 r i) : False := by
      have hno6 (M : Subgroup G) [M.Normal] (hc : Nat.card M = 6) : False := by
        have hdiv := card_commutator_dvd_mul_card_inf_of_quotient_two_primes Nat.prime_two hr
          (by omega) ((Subgroup.index_eq_card M).symm.trans
            (index_of_card_mul (by simpa [mul_assoc] using hc) (by rw [hG12]; ring)))
        have h4i := (Nat.Coprime.symm (Nat.coprime_of_lt_prime (by decide) (by omega)
          hr)).dvd_of_dvd_mul_left (h4d.trans hdiv)
        exact absurd (h4i.trans (hc ▸ Subgroup.card_dvd_of_le inf_le_right)) (by decide)
      have hno (i : Fin 12) (hi : i ∉ l) (M : Subgroup G) [M.Normal]
          (hc : Nat.card M = p2qrDiv 2 3 r i) : False :=
        if h1 : i = 1 then hno_2_of_Z_odd hz_odd hZ M (by simpa [h1, p2qrDiv_def] using hc)
        else if h5' : i = 5 then hno6 M (by simpa [h5', p2qrDiv_def] using hc)
        else if h7 : i = 7 then hne_lg (fun h ↦ by obtain ⟨t, _⟩ := h4d.trans h; omega)
          (Or.inl rfl) M (by simpa [h7, p2qrDiv_def] using hc)
        else if h10 : i = 10 then hne_lg (fun h ↦ by obtain ⟨t, _⟩ := h4d.trans h; omega)
          (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) M
          (by simpa [h10, p2qrDiv_def, mul_assoc] using hc)
        else hrem i hi h1 h5' h7 h10 M ‹_› hc
      exact p2qr_false_of_mem_le7 Nat.prime_two Nat.prime_three hr hdiv_inj hcard hL htau
        (unique_normal_of_card_eq_p2qr_gen Nat.prime_two Nat.prime_three hr (by decide) (by omega)
          (by omega) hcard hcyc_ab (fun M _ _ _ h _ ↦ absurd h (hno_2_of_Z_odd hz_odd hZ M))
          (fun _ _ _ _ h1 h2 ↦ (huniq_P _ inferInstance h1).trans (huniq_P _ inferInstance h2).symm)
          (fun M _ _ _ h _ ↦ absurd (by simpa using h) (hno 5 h5 M))
          (fun M _ _ _ h _ ↦ absurd (by simpa using h) (hno 6 h6 M)))
        l hl hlen fun _ hi M _ ↦ hno _ hi M
    rcases dvd_four_mul_prime_cases hr ⟨Nat.card (Subgroup.center G), hcz4.symm⟩ with
      h1 | h2 | h4 | hr' | h2r | h4r
    · exact hnc ((_root_.commutator_eq_bot_iff (G := G)).mp (Subgroup.eq_bot_of_card_eq _ h1))
    · exact h2_2r_false (mkNL (_root_.commutator G)) h2 h2
        (card_quotient_of_mul_eq (a := 6 * r) (by decide) (by rw [hG12]; ring) h2)
        r (2 * r) (3 * r) ⟨6, by ring⟩ ⟨3, by ring⟩ ⟨2, by ring⟩ rfl (by ring) (by ring)
    · have hZ_card : Nat.card (Subgroup.center G) = r :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by nlinarith only [hcz4, h4])
      have hGP := huniq_P _ inferInstance h4
      refine h4_4r_false hr_odd hZ_card (h4 ▸ dvd_rfl) [0, 3, 4, 8, 9, 11] (by decide) (by decide)
        (by decide) (by decide) fun i hi h1 h5 h7 h10 M _ hc ↦ by
        fin_cases i <;> first | exact absurd (by decide) hi | exact absurd rfl h1 |
          exact absurd rfl h5 | exact absurd rfl h7 | exact absurd rfl h10 |
          (rw [p2qrDiv_def] at hc; dsimp at hc)
        · have hinf1 := inf_eq_bot_of_coprime M P.toSubgroup (by rw [hc, hP4]; decide)
          have hd := Subgroup.card_dvd_of_le
            (normal_le_center_of_inf_commutator_eq_bot (hGP ▸ hinf1))
          rw [hc, hZ_card] at hd
          rcases (Nat.dvd_prime hr).mp hd with h1' | _ <;> [exact absurd h1' (by decide); omega]
        · have hdiv := card_commutator_dvd_mul_card_inf_of_quotient_two_primes Nat.prime_two
            Nat.prime_three (by decide) ((Subgroup.index_eq_card M).symm.trans
              (index_of_card_mul (by simpa [mul_assoc] using hc) (by rw [hG12]; ring)))
          rw [h4] at hdiv; obtain ⟨t, _⟩ := ((by decide : Nat.Coprime 4 3).dvd_of_dvd_mul_left
            hdiv).trans (hc ▸ Subgroup.card_dvd_of_le inf_le_right); omega
    · exact false_of_sylow_p_le_center Nat.prime_two Nat.prime_three hr (by decide) (by omega)
        hcard hL hnc P hP_card ((huniq_P _ inferInstance
          (Nat.eq_of_mul_eq_mul_left hr.pos (by nlinarith only [hcz4, hr']))).symm.le)
    · have hZ_card : Nat.card (Subgroup.center G) = 2 :=
        Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * r) (by nlinarith only [hcz4, h2r])
      exact h2_2r_false (mkNL (Subgroup.center G)) hZ_card h2r
        (card_quotient_of_mul_eq (a := 6) (by positivity) (by rw [hG12]; ring) h2r) 1 2 3
        (by decide) (by decide) (by decide) (by ring) (by ring) (by ring)
    · have hZ_card : Nat.card (Subgroup.center G) = 1 :=
        Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 4 * r) (by nlinarith only [hcz4, h4r])
      have hD_eq_N : _root_.commutator G = N := Subgroup.eq_of_le_of_card_ge
        (commutator_le_of_index_eq_prime N Nat.prime_three hN_idx) (by rw [hN4, h4r])
      have hcop_4r3 : Nat.Coprime (4 * r) 3 :=
        (((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).pow_left 2).mul_left
          ((Nat.coprime_primes hr Nat.prime_three).mpr (by omega))
      refine h4_4r_false (by decide) hZ_card (h4r ▸ dvd_mul_right 4 r) [0, 3, 4, 9, 11]
        (by decide) (by decide) (by decide) (by decide) fun i hi h1 h5 h7 h10 M _ hc ↦ by
        fin_cases i <;> first | exact absurd (by decide) hi | exact absurd rfl h1 |
          exact absurd rfl h5 | exact absurd rfl h7 | exact absurd rfl h10 |
          (rw [p2qrDiv_def] at hc; dsimp at hc)
        · have hcompl : M.IsComplement' (_root_.commutator G) := Subgroup.isComplement'_of_coprime
            (by rw [hc, h4r, hG12]; ring) (by rw [hc, h4r]; exact hcop_4r3.symm)
          have := (isCyclic_of_prime_card hc).isMulCommutative
          have : IsMulCommutative (_root_.commutator G) := hD_eq_N.symm ▸ hN_comm
          exact hnc (isMulCommutative_of_mulEquiv
            (Subgroup.mulEquivProdOfNormalIsComplement hcompl).symm)
        · have hcop_2r3 : Nat.Coprime (2 * r) 3 :=
            ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).mul_left
              ((Nat.coprime_primes hr Nat.prime_three).mpr (by omega))
          have hM_le_N : M ≤ N := fun x hx ↦ (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp
            (((M.map (QuotientGroup.mk' N)).eq_bot_iff_card.mpr (Nat.dvd_one.mp
              (hcop_2r3.gcd_eq_one ▸ Nat.dvd_gcd (hc ▸ Subgroup.card_map_dvd _ _)
                ((Subgroup.index_eq_card N ▸ hN_idx) ▸ Subgroup.card_subgroup_dvd_card _)))) ▸
              Subgroup.mem_map_of_mem _ hx))
          have hMP : Nat.card ↥(M ⊔ P.toSubgroup) = 4 * r := Nat.dvd_antisymm
            (hN4 ▸ Subgroup.card_dvd_of_le (sup_le hM_le_N hP_le_N))
            ((((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).pow_right
              2).symm.mul_dvd_of_dvd_of_dvd (hP_card ▸ Subgroup.card_dvd_of_le le_sup_right)
              (dvd_trans (dvd_mul_left r 2) (hc ▸ Subgroup.card_dvd_of_le le_sup_left)))
          have hm := card_sup_mul_card_inf M P.toSubgroup; rw [hMP, hc, hP4] at hm
          exact hno_2_of_Z_odd (by decide) hZ_card _
            (mul_left_cancel₀ (by positivity : 4 * r ≠ 0) (by linarith only [hm]))
        · exact hne_lg (by rw [h4r]; intro h; have := Nat.le_of_dvd (by decide) h; omega)
            (Or.inr (Or.inl rfl)) M (by simpa [mul_assoc] using hc)
  · have hnot_aut {a : ℕ} (ha : a.Prime) (hpa : p < a) (ha3 : a ≠ 3) :
        ¬ a ∣ Nat.card (MulAut P.toSubgroup) := fun hd ↦ ha3
      (IsPGroup.eq_two_and_three_of_prime_dvd_card_mulAut_of_card_sq hp ha hpa hP_card hd).2
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP_card
    exact false_of_sylow_p_le_center hp hq hr hpq hqr hcard hL hnc P hP_card
      (le_center_of_normal_abelian_coprime_mulAut P.toSubgroup (hQ_card ▸
        (hq.coprime_iff_not_dvd.mpr (hnot_aut hq hpq hq3)).mul_left
          (hr.coprime_iff_not_dvd.mpr (hnot_aut hr (by omega) (by have := hp.two_le; omega)))))

/-- Bundled structural hypotheses shared across the Section 2 commutator elimination lemmas. -/
lemma p2qr_ctx {G : Type*} [Group G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hcard : Nat.card G = p ^ 2 * q * r)
    (hL : Group.IsLeinster G) :
    Finite G ∧ ¬ IsMulCommutative G ∧ 7 < Group.normalSubgroupCount G ∧
      IsCyclic (G ⧸ _root_.commutator G) ∧ (∀ M : Subgroup G, M.Normal → Nat.card M ≠ p ^ 2) ∧
      ¬ q ^ 2 ∣ Nat.card G ∧ ¬ r ^ 2 ∣ Nat.card G ∧ Function.Injective (p2qrDiv p q r) :=
  let _ : Finite G := hL.finite; let _ : Fact p.Prime := ⟨hp⟩
  ⟨inferInstance, not_isMulCommutative_of_isLeinster_p2qr hp hq hr hpq hqr hcard hL,
   Group.seven_lt_normalSubgroupCount_of_isLeinster_of_card_eq_prime_sq_mul_prime_mul_prime
     hp hq hr hpq.ne (by omega) hqr.ne hcard hL,
   Group.isCyclic_abelianization_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le,
   fun M _ hM ↦ by
     obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
     have hP_c := card_sylow_of_mul_eq hp (((Nat.coprime_primes hp hq).mpr hpq.ne).mul_right
       ((Nat.coprime_primes hp hr).mpr (by omega))) 2 (by rw [hcard]; ring) P
     exact lem_506 hp hq hr hpq hqr hcard hL P
       ((Subgroup.eq_of_le_of_card_ge ((IsPGroup.of_card hM).le_sylow_of_normal P)
         (by rw [hM, hP_c])) ▸ inferInstance),
   hcard ▸ not_prime_sq_dvd_p2qr hp hq hr hpq.ne hqr.ne,
   by rw [hcard, mul_right_comm]; exact not_prime_sq_dvd_p2qr hp hr hq (by omega) hqr.ne.symm,
   p2qrDiv_inj hp hq hr hpq.ne (by omega) hqr.ne⟩

/-- Arithmetic impossibility for a `10`-subgroup Leinster inequality with `p` odd. -/
lemma p2qr_arith_6_ten_of_odd {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hp_odd : p % 2 = 1)
    (hle : p ^ 2 * q * r ≤ (1 + p) * (1 + q) + (1 + p + q + p ^ 2 + p * q) * r) : False := by
  obtain ⟨hp3, hq5, hr7⟩ := three_le_five_le_seven_le_of_primes hp hq hr hpq hqr hp_odd
  have h2 : 8 * q ≤ p ^ 2 * q := Nat.mul_le_mul_right q (by nlinarith only [hp3])
  have h3 : 8 * p * q ≤ 3 * p ^ 2 * q := Nat.mul_le_mul_right q (by nlinarith only [hp3])
  have h5 : (1 + p) * (1 + q) + 7 * (1 + p + q + p ^ 2 + p * q) < 7 * (p ^ 2 * q) := by
    nlinarith only [hp3, hq5, h2, h3]
  have h6 : 7 * ((1 + p) * (1 + q)) ≤ r * ((1 + p) * (1 + q)) := Nat.mul_le_mul_right _ hr7
  nlinarith only [hle, h6, Nat.mul_lt_mul_of_pos_right h5 hr.pos]

private lemma p2qr_arith_6_eq {p q r A : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hA0 : 0 < A) (hAub : A ≤ (1 + p) * (1 + q))
    (heq : A + (1 + p + q + p ^ 2 + p * q) * r = p ^ 2 * q * r) : False := by
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · have hAr : A + 7 * r = q * r := by linarith only [heq]
    by_cases hq8 : q ≤ 7; · nlinarith only [hAr, hA0, hq8, hr.pos]
    · by_cases hq10 : q ≤ 10
      · have := hq.two_le; interval_cases q <;> exact absurd hq (by decide)
      · have : A ≤ 3 * (1 + q) := by linarith only [hAub]
        nlinarith only [hAr, hq10, hqr, this]
  · exact p2qr_arith_6_ten_of_odd hp hq hr hpq hqr hp_odd (by linarith only [heq, hAub])

/-! ### 2. Lemma 2.3 (`\label{6}`): $|[G, G]| \neq r$ -/

/-- **Lemma 2.3** (`\label{6}`): If $G$ is a Leinster group of order $p^2 q r$ with primes
$p < q < r$, then $|[G, G]| \neq r$. -/
theorem lem_6 {G : Type*} [Group G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hcard : Nat.card G = p ^ 2 * q * r)
    (hL : Group.IsLeinster G) : Nat.card (_root_.commutator G) ≠ r := by
  intro hG'
  obtain ⟨_, _, htau, hcyc, hno_p2, hq2_ndvd, hr2_ndvd, hdiv_inj⟩ :=
    p2qr_ctx hp hq hr hpq hqr hcard hL
  have hQ_card : Nat.card (G ⧸ _root_.commutator G) = p ^ 2 * q :=
    card_quotient_of_mul_eq hr.ne_zero hcard hG'
  have hno_p2q := no_normal_p2a_of_prime_dvd_commutator hp hq hr hr (by omega) hqr.ne' hcard
    hG'.symm.dvd
  have huniq := unique_normal_of_card_eq_p2qr hp hq hr hpq.ne (by omega) hqr.ne hcard hcyc hno_p2
    (fun _ _ _ _ ↦ unique_normal_of_card_eq_prime_mul_prime hp hq hq2_ndvd hno_p2q)
    fun _ _ _ _ ↦ unique_normal_of_card_eq_mul_prime_commutator hcyc hr hr2_ndvd hG'
  let l10 : List (Fin 12) := [0, 1, 2, 3, 5, 6, 7, 9, 10, 11]
  have hM_mem10 : ∀ M : Subgroup.normalSublattice G,
      ∃ i ∈ l10, Nat.card (M : Subgroup G) = p2qrDiv p q r i :=
    mem_p2qrDiv_sublist hp hq hr hcard l10 fun i hi M hMn hc ↦ by
      fin_cases i <;> first | exact absurd (by decide) hi | {
        rw [p2qrDiv_def] at hc; dsimp at hc
        first | exact hno_p2 M hMn hc | exact hno_p2q M hc }
  by_cases hex_pq : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p * q
  · obtain ⟨N, _, hNc⟩ := hex_pq
    have hNZ := normal_le_center_of_inf_commutator_eq_bot (inf_eq_bot_of_coprime N
      (_root_.commutator G) (by
        rw [hNc, hG']
        exact ((Nat.coprime_primes hp hr).mpr (by omega)).mul_left
          ((Nat.coprime_primes hq hr).mpr hqr.ne)))
    have : IsMulCommutative N :=
      ⟨⟨fun x y ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hNZ x.2) y.1).symm⟩⟩
    obtain ⟨Mp, _, _, hMp_c⟩ :=
      exists_characteristic_sylow_of_comm_coprime hp ((Nat.coprime_primes hp hq).mpr hpq.ne) hNc
    obtain ⟨Sq, _, _, hSq_c⟩ := exists_characteristic_sylow_of_normal_two_primes hp hq hpq hNc
    have mkD (d : ℕ) (hd : d ∣ p ^ 2 * q) {t} (he : r * d = t) :
        ∃ M : Subgroup.normalSublattice G, Nat.card (M : Subgroup G) = t :=
      let ⟨M, hM⟩ := exists_normal_card_mul_of_commutator hcyc hG' hQ_card d hd; ⟨M, hM.trans he⟩
    have hex10 (i : Fin 12) (hi : i ∈ l10) :
        ∃ M : Subgroup.normalSublattice G, Nat.card (M : Subgroup G) = p2qrDiv p q r i := by
      (fin_cases i <;> first | exact absurd hi (by decide) | rw [p2qrDiv_def]; dsimp) <;>
      [exact ⟨⊥, Subgroup.card_bot⟩; exact ⟨mkNL Mp, hMp_c⟩; exact ⟨mkNL Sq, hSq_c⟩;
       exact mkD 1 (one_dvd _) (mul_one _); exact ⟨mkNL N, hNc⟩;
       exact mkD p ⟨p * q, by ring⟩ (mul_comm _ _);
       exact mkD q ⟨p ^ 2, by ring⟩ (mul_comm _ _);
       exact mkD (p ^ 2) ⟨q, by ring⟩ (mul_comm _ _);
       exact mkD (p * q) ⟨p, by ring⟩ (by ring); exact mkD (p ^ 2 * q) dvd_rfl (by ring)]
    have hs := p2qr_sum_eq hL hcard hdiv_inj l10 (by decide) hM_mem10 huniq
      (normalSubgroupCount_and_sum_ge_of_list (p2qrDiv p q r) hdiv_inj l10 (by decide) hex10).1
    simp only [l10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p2qrDiv_def] at hs
    dsimp at hs
    exact p2qr_arith_6_eq hp hq hr hpq hqr (by positivity) le_rfl (by linarith only [hs])
  · have h8_false (idx_c : Fin 12) (h12 : idx_c = 1 ∨ idx_c = 2)
        (hno_other : ∀ M : Subgroup G, M.Normal → Nat.card M ≠ p2qrDiv p q r (3 - idx_c)) :
        False := by
      have himg := mem_sublist_of_ne (idx_c :: [0, 3, 6, 7, 9, 10, 11]) hM_mem10
        fun i hi hi' M hMn hc ↦ hi' ((by rcases h12 with rfl | rfl <;> decide :
            ∀ i ∈ l10, i ≠ 5 → i ≠ 3 - idx_c → i ∈ idx_c :: [0, 3, 6, 7, 9, 10, 11]) i hi
          (fun h ↦ hex_pq ⟨M, hMn, by simpa [h, p2qrDiv_def] using hc⟩)
          (fun h ↦ hno_other M hMn (by simpa [h, p2qrDiv_def] using hc)))
      have hs := p2qr_sum_eq hL hcard hdiv_inj (idx_c :: [0, 3, 6, 7, 9, 10, 11])
        (List.nodup_cons.mpr ⟨by rcases h12 with rfl | rfl <;> decide, by decide⟩) himg huniq
        (by simp only [List.length_cons, List.length_nil]; omega)
      have htail : ([0, 3, 6, 7, 9, 10, 11].map (p2qrDiv p q r)).sum =
          1 + (1 + p + q + p ^ 2 + p * q + p ^ 2 * q) * r := by simp [p2qrDiv_def]; ring
      rw [List.map_cons, List.sum_cons, htail] at hs
      have hcq : p2qrDiv p q r idx_c ≤ q := by
        rcases h12 with rfl | rfl <;> simp [hpq.le]
      exact p2qr_arith_6_eq (A := 1 + p2qrDiv p q r idx_c) hp hq hr hpq hqr (by omega)
        (by nlinarith [hcq, hp.pos]) (by linarith only [hs])
    by_cases hexp : ∃ M₀ : Subgroup G, M₀.Normal ∧ Nat.card M₀ = p
    · obtain ⟨_, _, hMp_c⟩ := hexp; exact h8_false 1 (Or.inl rfl) fun M _ hMq ↦
        hex_pq (exists_normal_join_of_primes hp hq hpq.ne hMp_c (by simpa [p2qrDiv_def] using hMq))
    · exact h8_false 2 (Or.inr rfl) fun M hMn hMp ↦
        hexp ⟨M, hMn, by simpa [p2qrDiv_def] using hMp⟩

/-! ### 3. Lemma 2.4 (`\label{60}`): $|[G, G]| \neq q r$ -/

private lemma p2qr_arith_60_eq {p q r A : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hA1 : 1 ≤ A) (hAub : A ≤ p + 1)
    (heq : A + (p + 1) * (q + r) + (p + 1) * q * r = p ^ 2 * q * r) : False := by
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · have hAr : A + 3 * q + 3 * r = q * r := by linarith only [heq]
    by_cases hq7 : q < 7
    · have := hq.two_le; interval_cases q <;> first | exact absurd hq (by decide) | omega |
        (have : r = 8 ∨ r = 9 := by omega
         rcases this with rfl | rfl <;> exact absurd hr (by decide))
    · have hfac : (q - 3) * (r - 3) = A + 9 := by
        zify [show 3 ≤ q by omega, show 3 ≤ r by omega]; linarith only [hAr]
      nlinarith only [hfac, hAub, show 4 ≤ q - 3 by omega, show 5 ≤ r - 3 by omega]
  · obtain ⟨hp3, hq5, hr7⟩ := three_le_five_le_seven_le_of_primes hp hq hr hpq hqr hp_odd
    have h0 : 1 + q + r < q * r := by nlinarith only [hq5, hr7]
    have h1 : A + (p + 1) * (q + r) < (p + 1) * q * r := by nlinarith only [hp3, hAub, h0]
    have h3 : 2 * (p + 1) * (q * r) ≤ p ^ 2 * q * r := by
      simpa [mul_assoc] using
        Nat.mul_le_mul_right (q * r) (by nlinarith only [hp3] : 2 * (p + 1) ≤ p ^ 2)
    nlinarith only [heq, h1, h3]

/-- **Lemma 2.4** (`\label{60}`): If $G$ is a Leinster group of order $p^2 q r$ with primes
$p < q < r$, then $|[G, G]| \neq q r$. -/
theorem lem_60 {G : Type*} [Group G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hcard : Nat.card G = p ^ 2 * q * r)
    (hL : Group.IsLeinster G) : Nat.card (_root_.commutator G) ≠ q * r := by
  intro hG'
  obtain ⟨_, _, htau, hcyc, hno_p2, hq2_ndvd, hr2_ndvd, hdiv_inj⟩ :=
    p2qr_ctx hp hq hr hpq hqr hcard hL
  have hQ_card : Nat.card (G ⧸ _root_.commutator G) = p ^ 2 :=
    card_quotient_of_mul_eq (mul_pos hq.pos hr.pos).ne' (by rw [hcard]; ring) hG'
  have hno_p2q := no_normal_p2a_of_prime_dvd_commutator hp hq hr hr (by omega) hqr.ne' hcard
    ⟨q, by rw [hG', mul_comm]⟩
  have hno_p2r := no_normal_p2a_of_prime_dvd_commutator hp hr hq hq hpq.ne' hqr.ne
    (by rw [hcard, mul_right_comm]) ⟨r, hG'⟩
  have huniq := unique_normal_of_card_eq_p2qr hp hq hr hpq.ne (by omega) hqr.ne hcard hcyc hno_p2
    (fun _ _ _ _ ↦ unique_normal_of_card_eq_prime_mul_prime hp hq hq2_ndvd hno_p2q)
    fun _ _ _ _ ↦ unique_normal_of_card_eq_prime_mul_prime hp hr hr2_ndvd hno_p2r
  obtain ⟨R, _, _, hRc⟩ := exists_characteristic_sylow_of_normal_two_primes hq hr hqr hG'
  let l9 : List (Fin 12) := [0, 1, 2, 3, 5, 6, 7, 10, 11]
  have hM_mem9 : ∀ M : Subgroup.normalSublattice G,
      ∃ i ∈ l9, Nat.card (M : Subgroup G) = p2qrDiv p q r i :=
    mem_p2qrDiv_sublist hp hq hr hcard l9 fun i hi M hMn hc ↦ by
      fin_cases i <;> first | exact absurd (by decide) hi | {
        rw [p2qrDiv_def] at hc; dsimp at hc
        first | exact hno_p2 M hMn hc | exact hno_p2q M hc | exact hno_p2r M hc }
  let hle7 := p2qr_false_le7 htau hdiv_inj hM_mem9 huniq
  have hex_pq : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p * q := by
    by_contra hno; by_cases hex_p : ∃ Mp : Subgroup G, Mp.Normal ∧ Nat.card Mp = p
    · obtain ⟨Mp, _, hMpc⟩ := hex_p
      refine hle7 [0, 1, 3, 6, 7, 10, 11] (by decide) (by decide) fun i hi hi' M hMn hc ↦ by
        fin_cases i <;> first | exact absurd hi (by decide) | exact absurd (by decide) hi' | {
          rw [p2qrDiv_def] at hc; dsimp at hc
          first | exact hno (exists_normal_join_of_primes hp hq hpq.ne hMpc hc) |
            exact hno ⟨M, hMn, hc⟩ }
    · refine hle7 [0, 2, 3, 6, 7, 10, 11] (by decide) (by decide) fun i hi hi' M hMn hc ↦ by
        fin_cases i <;> first | exact absurd hi (by decide) | exact absurd (by decide) hi' | {
          rw [p2qrDiv_def] at hc; dsimp at hc
          first | exact hex_p ⟨M, hMn, hc⟩ | exact hno ⟨M, hMn, hc⟩ }
  have hex_pr : ∃ K : Subgroup G, K.Normal ∧ Nat.card K = p * r := by
    by_contra hno; refine hle7 [0, 2, 3, 5, 7, 10, 11] (by decide) (by decide)
      fun i hi hi' M hMn hc ↦ by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd (by decide) hi' | {
        rw [p2qrDiv_def] at hc; dsimp at hc
        first | exact hno (exists_normal_join_of_primes hp hr (by omega) hc hRc) |
          exact hno ⟨M, hMn, hc⟩ }
  obtain ⟨N, _, hNc⟩ := hex_pq; obtain ⟨K, _, hKc⟩ := hex_pr
  obtain ⟨Q, _, _, hQc⟩ := exists_characteristic_sylow_of_normal_two_primes hp hq hpq hNc
  obtain ⟨Mpqr, hMpqr_c⟩ := exists_normal_card_mul_of_commutator hcyc hG' hQ_card p ⟨p, by ring⟩
  have hd_dvd_p : Nat.card ↥(N ⊓ K) ∣ p := by
    have hg := Nat.dvd_gcd (hNc ▸ Subgroup.card_dvd_of_le inf_le_left)
      (hKc ▸ Subgroup.card_dvd_of_le inf_le_right)
    rwa [Nat.gcd_mul_left, ((Nat.coprime_primes hq hr).mpr hqr.ne).gcd_eq_one, mul_one] at hg
  rcases (Nat.dvd_prime hp).mp hd_dvd_p with hd1 | hdp
  · have hno_p : ∀ M : Subgroup G, M.Normal → Nat.card M ≠ p := fun M _ hMp ↦ by
      have hle_sub (U : Subgroup G) [U.Normal] {m : ℕ} (hU : Nat.card U = p * m)
          (hnoU : ∀ W : Subgroup G, W.Normal → Nat.card W ≠ p ^ 2 * m) : M ≤ U := by
        by_contra hnle
        have hinf1 : Nat.card ↥(M ⊓ U) = 1 := ((Nat.dvd_prime hp).mp
          (hMp ▸ Subgroup.card_dvd_of_le inf_le_left)).resolve_right fun hp' ↦ hnle
            ((Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp', hMp])).symm.trans_le
              inf_le_right)
        have hm := card_sup_mul_card_inf M U; rw [hinf1, mul_one, hMp, hU] at hm
        exact hnoU (M ⊔ U) inferInstance (by linarith only [hm])
      have hd := Subgroup.card_dvd_of_le (le_inf (hle_sub N hNc hno_p2q) (hle_sub K hKc hno_p2r))
      rw [hMp, hd1] at hd; exact hp.ne_one (Nat.dvd_one.mp hd)
    have hM_mem8 := mem_sublist_of_ne [0, 2, 3, 5, 6, 7, 10, 11] hM_mem9
      fun i hi hi' M hMn hc ↦ by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd (by decide) hi' |
        exact hno_p M hMn (by simpa [p2qrDiv_def] using hc)
    have hs := p2qr_sum_eq hL hcard hdiv_inj [0, 2, 3, 5, 6, 7, 10, 11] (by decide) hM_mem8 huniq
      (by simp only [List.length_cons, List.length_nil]; omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p2qrDiv_def] at hs
    dsimp at hs; exact p2qr_arith_60_eq hp hq hr hpq hqr le_rfl (by omega) (by linarith only [hs])
  · have hex9 (i : Fin 12) (hi : i ∈ l9) :
        ∃ M : Subgroup.normalSublattice G, Nat.card (M : Subgroup G) = p2qrDiv p q r i := by
      (fin_cases i <;> first | exact absurd hi (by decide) | rw [p2qrDiv_def]; dsimp) <;>
      [exact ⟨⊥, Subgroup.card_bot⟩; exact ⟨mkNL (N ⊓ K), hdp⟩; exact ⟨mkNL Q, hQc⟩;
       exact ⟨mkNL R, hRc⟩; exact ⟨mkNL N, hNc⟩; exact ⟨mkNL K, hKc⟩;
       exact ⟨mkNL (_root_.commutator G), hG'⟩; exact ⟨Mpqr, by linarith only [hMpqr_c]⟩;
       exact ⟨⊤, by change Nat.card (⊤ : Subgroup G) = _; rw [Subgroup.card_top, hcard]⟩]
    have hs := p2qr_sum_eq hL hcard hdiv_inj l9 (by decide) hM_mem9 huniq
      (normalSubgroupCount_and_sum_ge_of_list (p2qrDiv p q r) hdiv_inj l9 (by decide) hex9).1
    simp only [l9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p2qrDiv_def] at hs
    dsimp at hs; exact p2qr_arith_60_eq hp hq hr hpq hqr (by omega) le_rfl (by linarith only [hs])

end Papers.arxiv_1911_04829

end
