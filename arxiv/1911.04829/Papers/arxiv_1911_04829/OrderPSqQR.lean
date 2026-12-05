module

public import PaperLib.GroupTheory.Finite.LeinsterGroup
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Commutator.Basic

import PaperLib.GroupTheory.ElementOrderSum.Basic
import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
import PaperLib.GroupTheory.Finite.LeinsterPrimePower
import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.IndexNormal
import Papers.arxiv_1911_04829.OrderPSqQRNormal
import Papers.arxiv_1911_04829.OrderPSqQRSylow
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Divisors
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Section 2 (Part 2): Classification of Leinster Groups of Order $p^2 q r$ (`arXiv:1911.04829`)

Formalization of Lemmas 2.5–2.6 and Theorem 2.7 of Sekhar Jyoti Baishya,
*On Leinster groups of order $pqrs$* (`arXiv:1911.04829v1`, `CC0 1.0`), proving under standard
Lean axioms only that the only Leinster groups of order $p^2 q r$ ($p < q < r$ primes) are
$Q_{20} \times C_{19}$ and $Q_{28} \times C_{13}$:

* `Papers.arxiv_1911_04829.lem_61`: $|[G, G]| \neq p q$.
* `Papers.arxiv_1911_04829.lem_62`: $|[G, G]| \neq p r$.
* `Papers.arxiv_1911_04829.thm_56`: classification
  $G \cong Q_{20} \times C_{19}$ or $G \cong Q_{28} \times C_{13}$.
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

end LocalHelpers

/-! ### 4. Lemmas 2.5–2.6 (`\label{61}`, `\label{62}`): $|[G, G]| \neq pq, pr$ -/

private lemma ne_prime_mul_commutator_of_p2qr {G : Type*} [Group G] {p a b : ℕ} (hp : p.Prime)
    (ha : a.Prime) (hb : b.Prime) (hpa : p < a) (hpb : p < b) (hab : a ≠ b)
    (hcard : Nat.card G = p ^ 2 * a * b) (hL : Group.IsLeinster G)
    (htau : 7 < Group.normalSubgroupCount G) (hcyc : IsCyclic (G ⧸ _root_.commutator G))
    (hno_p2 : ∀ M : Subgroup G, M.Normal → Nat.card M ≠ p ^ 2) :
    Nat.card (_root_.commutator G) ≠ p * a := by
  intro hG'; have : Finite G := hL.finite
  obtain ⟨A, _, _, hAc⟩ := exists_characteristic_sylow_of_normal_two_primes hp ha hpa hG'
  have hno_ab := no_normal_ab_of_prime_dvd_commutator hp ha hb hpa.ne hpb.ne hcard
    (hG' ▸ dvd_mul_right p a)
  have hno_p2b := no_normal_p2a_of_prime_dvd_commutator hp hb ha ha hpa.ne' hab
    (by rw [hcard, mul_right_comm]) (hG' ▸ dvd_mul_left a p)
  have hno_b (M : Subgroup G) [M.Normal] (hM : Nat.card M = b) : False :=
    let ⟨W, _, hWc⟩ := exists_normal_join_of_primes ha hb hab hAc hM; hno_ab W hWc
  have hno_pb (M : Subgroup G) [M.Normal] (hM : Nat.card M = p * b) : False :=
    let ⟨B, _, _, hBc⟩ := exists_characteristic_sylow_of_normal_two_primes hp hb hpb hM; hno_b B hBc
  have eqD (M : Subgroup G) [M.Normal] (hM : Nat.card M = p * a) : M = _root_.commutator G := by
    have hd := card_commutator_dvd_mul_card_inf_of_quotient_two_primes hp hb hpb
      ((Subgroup.index_eq_card M).symm.trans (index_of_card_mul hM (by rw [hcard]; ring)))
    have hcop : Nat.Coprime (p * a) b :=
      ((Nat.coprime_primes hp hb).mpr hpb.ne).mul_left ((Nat.coprime_primes ha hb).mpr hab)
    have hle1 : Nat.card ↥(_root_.commutator G ⊓ M) = p * a := Nat.dvd_antisymm
      (hM ▸ Subgroup.card_dvd_of_le inf_le_right) (hcop.dvd_of_dvd_mul_left (hG' ▸ hd))
    exact (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hle1, hM])).symm.trans
      (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hle1, hG']))
  have huniq := unique_normal_of_card_eq_p2qr hp ha hb hpa.ne hpb.ne hab hcard hcyc hno_p2
    (fun _ _ _ _ h1 h2 ↦ (eqD _ h1).trans (eqD _ h2).symm) fun M _ _ _ h _ ↦ absurd h (hno_pb M)
  refine p2qr_false_of_mem_le7 hp ha hb (p2qrDiv_inj hp ha hb hpa.ne hpb.ne hab) hcard hL htau
    huniq [0, 1, 2, 5, 8, 10, 11] (by decide) (by decide) fun i hi M hMn hc ↦ by
    fin_cases i <;> first | exact absurd (by decide) hi | {
      rw [p2qrDiv_def] at hc; dsimp at hc
      first | exact hno_b M hc | exact hno_p2 M hMn hc | exact hno_pb M hc | exact hno_ab M hc |
        exact hno_p2b M hc }

/-- **Lemma 2.5** (`\label{61}`): If $G$ is a Leinster group of order $p^2 q r$ with primes
$p < q < r$, then $|[G, G]| \neq p q$. -/
theorem lem_61 {G : Type*} [Group G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hcard : Nat.card G = p ^ 2 * q * r)
    (hL : Group.IsLeinster G) : Nat.card (_root_.commutator G) ≠ p * q :=
  let ⟨_, _, htau, hcyc, hno_p2, _⟩ := p2qr_ctx hp hq hr hpq hqr hcard hL
  ne_prime_mul_commutator_of_p2qr hp hq hr hpq (by omega) hqr.ne hcard hL htau hcyc hno_p2

/-- **Lemma 2.6** (`\label{62}`): If $G$ is a Leinster group of order $p^2 q r$ with primes
$p < q < r$, then $|[G, G]| \neq p r$. -/
theorem lem_62 {G : Type*} [Group G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hcard : Nat.card G = p ^ 2 * q * r)
    (hL : Group.IsLeinster G) : Nat.card (_root_.commutator G) ≠ p * r :=
  let ⟨_, _, htau, hcyc, hno_p2, _⟩ := p2qr_ctx hp hq hr hpq hqr hcard hL
  ne_prime_mul_commutator_of_p2qr hp hr hq (by omega) hpq hqr.ne.symm (by rw [hcard]; ring)
    hL htau hcyc hno_p2

/-! ### 5. Theorem 2.7 (`\label{56}`): Classification of Leinster Groups of Order $p^2 q r$ -/

private lemma ne_prime_sq_mul_commutator_of_p2qr {G : Type*} [Group G] {p a b : ℕ} (hp : p.Prime)
    (ha : a.Prime) (hb : b.Prime) (hpa : p < a) (hpb : p < b) (hab : a ≠ b)
    (hcard : Nat.card G = p ^ 2 * a * b) (hL : Group.IsLeinster G)
    (htau : 7 < Group.normalSubgroupCount G) (hcyc : IsCyclic (G ⧸ _root_.commutator G))
    (hno_p2 : ∀ M : Subgroup G, M.Normal → Nat.card M ≠ p ^ 2) :
    Nat.card (_root_.commutator G) ≠ p ^ 2 * a := by
  intro hG'; have : Finite G := hL.finite
  have hno_b (M : Subgroup G) [M.Normal] (hM : Nat.card M = b) : False := by
    have hinf := inf_eq_bot_of_coprime M (_root_.commutator G) (by
      rw [hM, hG']
      exact (((Nat.coprime_primes hb hp).mpr hpb.ne').pow_right 2).mul_right
        ((Nat.coprime_primes hb ha).mpr hab.symm))
    have : IsMulCommutative M := ⟨⟨fun x y ↦ Subtype.ext (Subgroup.mem_center_iff.mp
      (normal_le_center_of_inf_commutator_eq_bot hinf x.2) y.1).symm⟩⟩
    have hcompl := Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [hG', hM, hcard])
      (disjoint_iff.mpr (inf_comm _ M ▸ hinf))
    have hsolv := TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow hp ha (a := 2) (b := 1)
      (by simpa [pow_one] using hG')
    have hnt : Nontrivial (_root_.commutator G) := Finite.one_lt_card_iff_nontrivial.mp
      (hG' ▸ lt_of_lt_of_le ha.one_lt (Nat.le_mul_of_pos_left _ (sq_pos_of_pos hp.pos)))
    have hlt := Subgroup.card_lt_of_lt
      (@Group.IsSolvable.commutator_lt_top_of_nontrivial (_root_.commutator G) _ hsolv hnt)
    rw [Subgroup.card_top, ← card_commutator_of_mulEquiv_prod_abelian
      (Subgroup.mulEquivProdOfNormalIsComplement hcompl).symm] at hlt; exact lt_irrefl _ hlt
  have hno_pa (M : Subgroup G) [M.Normal] (hM : Nat.card M = p * a) : False := by
    have hd := card_commutator_dvd_mul_card_inf_of_quotient_two_primes hp hb hpb
      ((Subgroup.index_eq_card M).symm.trans (index_of_card_mul hM (by rw [hcard]; ring)))
    have hcop : Nat.Coprime (p ^ 2 * a) b := (((Nat.coprime_primes hp hb).mpr hpb.ne).pow_left
      2).mul_left ((Nat.coprime_primes ha hb).mpr hab)
    have hd1 := Nat.le_of_dvd (mul_pos hp.pos ha.pos)
      (hM ▸ Subgroup.card_dvd_of_le (inf_le_right : _root_.commutator G ⊓ M ≤ M))
    have hd2 := Nat.le_of_dvd Nat.card_pos (hcop.dvd_of_dvd_mul_left (hG' ▸ hd))
    have := hp.one_lt; nlinarith [ha.pos]
  have hno_pb (M : Subgroup G) [M.Normal] (hM : Nat.card M = p * b) : False := by
    have hd := card_commutator_dvd_mul_card_inf_of_quotient_two_primes hp ha hpa
      ((Subgroup.index_eq_card M).symm.trans (index_of_card_mul hM (by rw [hcard]; ring)))
    have hp2 : p ^ 2 ∣ Nat.card ↥(_root_.commutator G ⊓ M) :=
      (Nat.mul_dvd_mul_iff_left ha.pos).mp (by rw [mul_comm a (p ^ 2), ← hG']; exact hd)
    exact hpb.ne ((Nat.prime_dvd_prime_iff_eq hp hb).mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp
      (by rw [← sq]; exact hp2.trans (hM ▸ Subgroup.card_dvd_of_le inf_le_right))))
  have huniq := unique_normal_of_card_eq_p2qr hp ha hb hpa.ne hpb.ne hab hcard hcyc hno_p2
    (fun M _ _ _ h _ ↦ absurd h (hno_pa M)) (fun M _ _ _ h _ ↦ absurd h (hno_pb M))
  refine p2qr_false_of_mem_le7 hp ha hb (p2qrDiv_inj hp ha hb hpa.ne hpb.ne hab) hcard hL htau
    huniq [0, 1, 2, 8, 11] (by decide) (by decide) fun i hi M hMn hc ↦ by
    fin_cases i <;> first | exact absurd (by decide) hi | {
      rw [p2qrDiv_def] at hc; dsimp at hc
      first | exact hno_b M hc | exact hno_p2 M hMn hc | exact hno_pa M hc | exact hno_pb M hc |
        exact no_normal_ab_of_prime_dvd_commutator hp ha hb hpa.ne hpb.ne hcard
          ⟨p * a, by rw [hG']; ring⟩ M hc |
        exact no_normal_p2a_of_prime_dvd_commutator hp hb ha ha hpa.ne' hab
          (by rw [hcard, mul_right_comm]) (hG' ▸ dvd_mul_left a (p ^ 2)) M hc |
        exact ne_card_of_commutator_not_dvd hp ha hb hcard (d := p * a * b) (fun h ↦ hpb.ne
          ((Nat.prime_dvd_prime_iff_eq hp hb).mp ((Nat.mul_dvd_mul_iff_right ha.pos).mp
            ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by
              rw [hG', sq] at h; convert h using 1 <;> ring)))))
          (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) M (by simpa [mul_assoc] using hc) }

private lemma exists_mulEquiv_quaternionGroup_of_order_four_mul_prime {H : Type*} [Group H]
    [Finite H] {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hH : Nat.card H = 4 * q)
    (hD : Nat.card (_root_.commutator H) = q) (hcycQ : IsCyclic (H ⧸ _root_.commutator H))
    {Z : Subgroup H} [Z.Normal] (hZ : Nat.card Z = 2) :
    Nonempty (QuaternionGroup q ≃* H) := by
  let D := _root_.commutator H
  have : Fact q.Prime := ⟨hq⟩; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hZZ := normal_le_center_of_card_eq_two hZ
  let _ := (isCyclic_of_prime_card hD).isMulCommutative
  let _ := isCyclic_of_prime_card hD; let _ := isCyclic_of_prime_card hZ
  obtain ⟨a₀, ha₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := D)
  obtain ⟨z₀, hz₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Z)
  let a : H := a₀; let z : H := z₀; let c : H := z * a
  have ha_ord : orderOf a = q := (Subgroup.orderOf_coe a₀).trans (ha₀.trans hD)
  have hz_ord : orderOf z = 2 := (Subgroup.orderOf_coe z₀).trans (hz₀.trans hZ)
  have hz_Z : z ∈ Subgroup.center H := hZZ z₀.2
  have hcomm_za : Commute z a := (Subgroup.mem_center_iff.mp hz_Z a).symm
  have hc_ord : orderOf c = 2 * q := by
    rw [hcomm_za.orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [hz_ord, ha_ord]; exact (Nat.coprime_primes Nat.prime_two hq).mpr hq2.ne),
      hz_ord, ha_ord]
  have hz2 : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
  have hcq : c ^ q = z := by
    have haq : a ^ q = 1 := ha_ord ▸ pow_orderOf_eq_one a
    rw [show c = z * a from rfl, hcomm_za.mul_pow, haq, mul_one]
    conv_lhs => rw [← Nat.div_add_mod q 2, Nat.odd_iff.mp (hq.odd_of_ne_two hq2.ne')]
    rw [pow_add, pow_mul, pow_one, hz2, one_pow, one_mul]
  have hZD_card : Nat.card ↥(Z ⊔ D) = 2 * q := by
    have hm := card_sup_mul_card_inf Z D
    rwa [inf_eq_bot_of_coprime Z D (by
      rw [hZ, hD]; exact (Nat.coprime_primes Nat.prime_two hq).mpr hq2.ne),
      Subgroup.card_bot, mul_one, hZ, hD] at hm
  have hzc_eq : Subgroup.zpowers c = Z ⊔ D := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (mul_mem (mem_sup_left z₀.2) (mem_sup_right a₀.2)))
    (by rw [Nat.card_zpowers, hc_ord, hZD_card])
  have hQ_card : Nat.card (H ⧸ D) = 4 :=
    card_quotient_of_mul_eq hq.ne_zero (by rw [hH, mul_comm]) hD
  let _ := hcycQ; obtain ⟨ybar, hybar⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H ⧸ D)
  obtain ⟨x, hxbar⟩ := QuotientGroup.mk'_surjective D ybar
  have hx_ord : orderOf x = 4 := by
    obtain ⟨k, hk⟩ := (hQ_card ▸ hybar ▸ hxbar ▸ orderOf_map_dvd (QuotientGroup.mk' D) x :
      4 ∣ orderOf x)
    rcases (Nat.dvd_prime hq).mp ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp
        (hk ▸ hH ▸ orderOf_dvd_natCard x)) with rfl | rfl
    · exact hk.trans (mul_one 4)
    · have := (isCyclic_of_orderOf_eq_card x (hk.trans hH.symm)).isMulCommutative
      rw [(_root_.commutator_eq_bot_iff (G := H)).mpr inferInstance, Subgroup.card_bot] at hD
      exact absurd hD.symm hq.ne_one
  let φ : H →* MulAut D := MulAut.conjNormal
  have hker_le : Z ⊔ D ≤ φ.ker := sup_le
    (fun u hu ↦ MonoidHom.mem_ker.mpr (DFunLike.ext _ _ fun d ↦ Subtype.ext (by
      rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul]
      exact (Subgroup.mem_center_iff.mp (hZZ hu) d.1).symm)))
    (fun d hd ↦ MonoidHom.mem_ker.mpr (DFunLike.ext _ _ fun e ↦ Subtype.ext (by
      rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul]
      exact congrArg Subtype.val (mul_comm' (⟨d, hd⟩ : D) e))))
  have hker_card : Nat.card φ.ker = 2 * q := by
    have hdvd := hZD_card ▸ Subgroup.card_dvd_of_le hker_le
    (rcases dvd_four_mul_prime_cases hq (hH ▸ Subgroup.card_subgroup_dvd_card φ.ker) with
      h | h | h | h | h | h <;> rw [h] at hdvd) <;> first
      | exact h | (have := Nat.le_of_dvd (by omega) hdvd; omega)
      | exact absurd (false_of_conjNormal_commutator_eq_top hq hD hcycQ
          (Subgroup.eq_top_of_card_eq _ (h.trans hH.symm))) False.elim
  have hker_eq : φ.ker = Subgroup.zpowers c :=
    hzc_eq.symm ▸ (Subgroup.eq_of_le_of_card_ge hker_le (by rw [hZD_card, hker_card])).symm
  have hx_notMem : x ∉ Subgroup.zpowers c := fun hx ↦ by
    have hd : 2 * 2 ∣ 2 * q := by simpa [Subgroup.orderOf_coe, Nat.card_zpowers, hx_ord,
      hc_ord] using orderOf_dvd_natCard (⟨x, hx⟩ : Subgroup.zpowers c)
    have := (Nat.dvd_prime hq).mp ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd); omega
  have hxq : x ^ 2 = c ^ q := by
    have hQ2 : Nat.card (H ⧸ φ.ker) = 2 :=
      card_quotient_of_mul_eq (mul_pos (by decide : 0 < 2) hq.pos).ne' (by rw [hH]; ring) hker_card
    have hx2_ker : x ^ 2 ∈ φ.ker := (QuotientGroup.eq_one_iff (x ^ 2)).mp
      (show (QuotientGroup.mk' φ.ker) (x ^ 2) = 1 by rw [map_pow, ← hQ2]; exact pow_card_eq_one')
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hker_eq ▸ hx2_ker)
    have hx4 : x ^ 4 = 1 := hx_ord ▸ pow_orderOf_eq_one x
    have hc2m : c ^ (2 * m) = 1 := by
      rw [mul_comm, zpow_mul, hm, show (x ^ 2) ^ (2 : ℤ) = x ^ 4 by group, hx4]
    obtain ⟨t, rfl⟩ := (Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp (by
      simpa [hc_ord] using orderOf_dvd_iff_zpow_eq_one.mpr hc2m : (2 * q : ℤ) ∣ 2 * m)
    have hxt : x ^ 2 = z ^ (t % 2) := by
      conv_lhs => rw [← hm, zpow_mul, zpow_natCast, hcq, ← Int.mul_ediv_add_emod t 2]
      rw [zpow_add, zpow_mul, show (z : H) ^ (2 : ℤ) = z ^ 2 from by norm_cast, hz2, one_zpow,
        one_mul]
    rcases Int.emod_two_eq_zero_or_one t with ht | ht <;> rw [ht] at hxt
    · exfalso; have h42 := orderOf_dvd_iff_pow_eq_one.mpr (by simpa using hxt)
      rw [hx_ord] at h42; revert h42; decide
    · simpa [hcq] using hxt
  have hconj : x * c * x⁻¹ = c⁻¹ := by
    let w : H := a * (x * a * x⁻¹)
    have hxa_D : x * a * x⁻¹ ∈ D :=
      (inferInstance : (_root_.commutator H).Normal).conj_mem a a₀.2 x
    have hcomm_xa : Commute (x ^ 2) a := by
      rw [hxq, hcq]; exact (Subgroup.mem_center_iff.mp hz_Z a).symm
    have hxw : x * w * x⁻¹ = w := calc
      x * (a * (x * a * x⁻¹)) * x⁻¹ = (x * a * x⁻¹) * (x ^ 2 * a * (x ^ 2)⁻¹) := by group
      _ = (x * a * x⁻¹) * a := by rw [hcomm_xa.eq]; group
      _ = a * (x * a * x⁻¹) := congrArg Subtype.val (mul_comm' (⟨_, hxa_D⟩ : D) a₀)
    have hw1 : w = 1 := by
      by_contra hw_ne
      have hw_D : w ∈ D := D.mul_mem a₀.2 hxa_D
      have hwq : w ^ q = 1 :=
        hD ▸ congrArg Subtype.val (pow_card_eq_one' : (⟨w, hw_D⟩ : D) ^ Nat.card D = 1)
      have hzw : Subgroup.zpowers w = D := Subgroup.eq_of_le_of_card_ge
        (Subgroup.zpowers_le.mpr hw_D) (by rw [Nat.card_zpowers, orderOf_eq_prime hwq hw_ne, hD])
      exact hx_notMem (hker_eq ▸ MonoidHom.mem_ker.mpr (DFunLike.ext _ _ fun ⟨d, hd⟩ ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hzw ▸ hd); exact Subtype.ext (by
          simp [φ, MulAut.conjNormal_apply,
            (Commute.zpow_right (mul_inv_eq_iff_eq_mul.mp hxw) k).eq])))
    have hxa_inv : x * a * x⁻¹ = a⁻¹ := (inv_eq_of_mul_eq_one_right (by simpa [w] using hw1)).symm
    have hz_inv : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz2)
    calc x * (z * a) * x⁻¹ = z * (x * a * x⁻¹) := by
          rw [show x * (z * a) * x⁻¹ = (x * z) * a * x⁻¹ by group,
            Subgroup.mem_center_iff.mp hz_Z x]; group
      _ = (z * a)⁻¹ := by conv_lhs => rw [hxa_inv, ← hz_inv, ← mul_inv_rev, ← hcomm_za.eq]
  have hgen : Subgroup.closure ({c, x} : Set H) = ⊤ := by
    let S := Subgroup.closure ({c, x} : Set H)
    have hgt : 2 * q < Nat.card S := hc_ord ▸ Nat.card_zpowers c ▸ Subgroup.card_lt_of_lt
      (lt_of_le_of_ne (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
        fun h ↦ hx_notMem (h ▸ Subgroup.subset_closure (by simp)))
    have := hq.two_le
    rcases dvd_four_mul_prime_cases hq (hH ▸ Subgroup.card_subgroup_dvd_card S) with
      h | h | h | h | h | h <;> first | omega | exact Subgroup.eq_top_of_card_eq S (h.trans hH.symm)
  exact QuaternionGroup.nonempty_liftMulEquiv hc_ord hxq hconj hx_notMem hgen

/-- **Theorem 2.7** (`\label{56}`): Every Leinster group of order $p^2 q r$ ($p < q < r$ primes)
is isomorphic to $Q_{20} \times C_{19}$ or $Q_{28} \times C_{13}$. -/
theorem thm_56 {G : Type*} [Group G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hcard : Nat.card G = p ^ 2 * q * r)
    (hL : Group.IsLeinster G) :
    Nonempty (G ≃* QuaternionGroup 5 × Multiplicative (ZMod 19)) ∨
      Nonempty (G ≃* QuaternionGroup 7 × Multiplicative (ZMod 13)) := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩; have : Fact r.Prime := ⟨hr⟩
  obtain ⟨_, hnc, htau, hcyc, hno_p2, hq2_ndvd, hr2_ndvd, hdiv_inj⟩ :=
    p2qr_ctx hp hq hr hpq hqr hcard hL
  have hsolv := Group.isSolvable_of_not_isSimpleGroup_of_card_eq_prime_sq_mul_prime_mul_prime
    hL.not_isSimpleGroup hp hq hr hcard
  have hntG : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (hcard ▸ lt_of_lt_of_le hr.one_lt (Nat.le_mul_of_pos_left _ (mul_pos (sq_pos_of_pos hp.pos)
      hq.pos)))
  have hG' : Nat.card (_root_.commutator G) = q := by
    rcases dvd_p2qr_cases hp hq hr (hcard ▸ Subgroup.card_subgroup_dvd_card (_root_.commutator G))
      with h | h | h | h | h | h | h | h | h | h | h | h
    · exact absurd ((_root_.commutator_eq_bot_iff (G := G)).mp
        (Subgroup.eq_bot_of_card_eq _ h)) hnc
    · obtain ⟨M, hM⟩ := exists_normal_card_mul_of_commutator hcyc h (card_quotient_of_mul_eq
        (a := p * q * r) hp.ne_zero (by rw [hcard]; ring) h) p ⟨q * r, by ring⟩
      exact absurd (hM.trans (sq p).symm) (hno_p2 M (Subgroup.mem_normalSublattice_iff.mp M.2))
    · exact h
    · exact absurd h (lem_6 hp hq hr hpq hqr hcard hL)
    · exact absurd h (hno_p2 _ inferInstance)
    · exact absurd h (lem_61 hp hq hr hpq hqr hcard hL)
    · exact absurd h (lem_62 hp hq hr hpq hqr hcard hL)
    · exact absurd h (lem_60 hp hq hr hpq hqr hcard hL)
    · exact absurd h (ne_prime_sq_mul_commutator_of_p2qr hp hq hr hpq (by omega) hqr.ne hcard hL
        htau hcyc hno_p2)
    · exact absurd h (ne_prime_sq_mul_commutator_of_p2qr hp hr hq (by omega) hpq hqr.ne.symm
        (by rw [hcard]; ring) hL htau hcyc hno_p2)
    · exfalso
      have hno_qr := no_normal_ab_of_prime_dvd_commutator hp hq hr hpq.ne (by omega) hcard
        ⟨q * r, by rw [h]; ring⟩
      have hno_p2q := no_normal_p2a_of_prime_dvd_commutator hp hq hr hr (by omega) hqr.ne' hcard
        ⟨p * q, by rw [h]; ring⟩
      have hno_p2r := no_normal_p2a_of_prime_dvd_commutator hp hr hq hq hpq.ne' hqr.ne
        (by rw [hcard, mul_right_comm]) ⟨p * r, by rw [h]; ring⟩
      by_cases hex_q : ∃ Q : Subgroup G, Q.Normal ∧ Nat.card Q = q
      · obtain ⟨Q, _, hQc⟩ := hex_q
        have hno_r (M : Subgroup G) [M.Normal] (hM : Nat.card M = r) : False :=
          let ⟨W, _, hWc⟩ := exists_normal_join_of_primes hq hr hqr.ne hQc hM; hno_qr W hWc
        have hno_pr (M : Subgroup G) [M.Normal] (hM : Nat.card M = p * r) : False :=
          let ⟨R, _, _, hRc⟩ :=
            exists_characteristic_sylow_of_normal_two_primes hp hr (by omega) hM
          hno_r R hRc
        refine p2qr_false_of_mem_le7 hp hq hr hdiv_inj hcard hL htau
          (unique_normal_of_card_eq_p2qr hp hq hr hpq.ne (by omega) hqr.ne hcard hcyc hno_p2
            (fun _ _ _ _ ↦ unique_normal_of_card_eq_prime_mul_prime hp hq hq2_ndvd hno_p2q)
            fun M _ _ _ hm _ ↦ absurd hm (hno_pr M))
          [0, 1, 2, 5, 10, 11] (by decide) (by decide) fun i hi M hMn hc ↦ by
          fin_cases i <;> first | exact absurd (by decide) hi | {
            rw [p2qrDiv_def] at hc; dsimp at hc
            first | exact hno_r M hc | exact hno_p2 M hMn hc | exact hno_pr M hc |
              exact hno_qr M hc | exact hno_p2q M hc | exact hno_p2r M hc }
      · have hno_pq (M : Subgroup G) [M.Normal] (hM : Nat.card M = p * q) : False :=
          let ⟨Q, hQn, _, hQc⟩ := exists_characteristic_sylow_of_normal_two_primes hp hq hpq hM
          hex_q ⟨Q, hQn, hQc⟩
        refine p2qr_false_of_mem_le7 hp hq hr hdiv_inj hcard hL htau
          (unique_normal_of_card_eq_p2qr hp hq hr hpq.ne (by omega) hqr.ne hcard hcyc hno_p2
            (fun M _ _ _ hm _ ↦ absurd hm (hno_pq M))
            fun _ _ _ _ ↦ unique_normal_of_card_eq_prime_mul_prime hp hr hr2_ndvd hno_p2r)
          [0, 1, 3, 6, 10, 11] (by decide) (by decide) fun i hi M hMn hc ↦ by
          fin_cases i <;> first | exact absurd (by decide) hi | {
            rw [p2qrDiv_def] at hc; dsimp at hc
            first | exact hex_q ⟨M, hMn, hc⟩ | exact hno_p2 M hMn hc | exact hno_pq M hc |
              exact hno_qr M hc | exact hno_p2q M hc | exact hno_p2r M hc }
    · exact absurd (Subgroup.card_lt_of_lt
        (@Group.IsSolvable.commutator_lt_top_of_nontrivial G _ hsolv hntG))
        (by rw [h, Subgroup.card_top, hcard]; exact lt_irrefl _)
  have hQ_card : Nat.card (G ⧸ _root_.commutator G) = p ^ 2 * r :=
    card_quotient_of_mul_eq hq.ne_zero (by rw [hcard]; ring) hG'
  have hno_p2r := no_normal_p2a_of_prime_dvd_commutator hp hr hq hq hpq.ne' hqr.ne
    (by rw [hcard, mul_right_comm]) hG'.symm.dvd
  have huniq := unique_normal_of_card_eq_p2qr hp hq hr hpq.ne (by omega) hqr.ne hcard hcyc hno_p2
    (fun _ _ _ _ ↦ unique_normal_of_card_eq_mul_prime_commutator hcyc hq hq2_ndvd hG')
    fun _ _ _ _ ↦ unique_normal_of_card_eq_prime_mul_prime hp hr hr2_ndvd hno_p2r
  let l10 : List (Fin 12) := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11]
  have hM_mem10 : ∀ M : Subgroup.normalSublattice G,
      ∃ i ∈ l10, Nat.card (M : Subgroup G) = p2qrDiv p q r i :=
    mem_p2qrDiv_sublist hp hq hr hcard l10 fun i hi M hMn hc ↦ by
      fin_cases i <;> first | exact absurd (by decide) hi | {
        rw [p2qrDiv_def] at hc; dsimp at hc
        first | exact hno_p2 M hMn hc | exact hno_p2r M hc }
  obtain rfl : p = 2 := hp.eq_two_or_odd.resolve_right fun hp_odd ↦ by
    have hs := (normalSubgroupCount_and_sum_le_of_list (p2qrDiv p q r) hdiv_inj l10 (by decide)
      hM_mem10 huniq).2.1
    rw [hL.normalSubgroupOrderSum_eq, hcard] at hs
    simp only [l10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p2qrDiv_def] at hs
    dsimp at hs
    exact p2qr_arith_6_ten_of_odd hp hq hr hpq hqr hp_odd
      (by linarith only [hs, Nat.mul_le_mul_left (p ^ 2) hqr.le])
  have hG4 : Nat.card G = 4 * q * r := by rw [hcard]; norm_num
  have mkD (d : ℕ) (hd : d ∣ 2 ^ 2 * r) {t} (he : q * d = t) :
      ∃ M : Subgroup.normalSublattice G, Nat.card (M : Subgroup G) = t :=
    let ⟨M, hM⟩ := exists_normal_card_mul_of_commutator hcyc hG' hQ_card d hd; ⟨M, hM.trans he⟩
  have hex_r : ∃ R : Subgroup G, R.Normal ∧ Nat.card R = r := by
    by_contra hno_r
    have hno_2r (M : Subgroup G) [M.Normal] (hM : Nat.card M = 2 * r) : False :=
      let ⟨R, _, _, hRc⟩ :=
        exists_characteristic_sylow_of_normal_two_primes Nat.prime_two hr (by omega) hM
      hno_r ⟨R, ‹_›, hRc⟩
    by_cases hex_2 : ∃ M₂ : Subgroup G, M₂.Normal ∧ Nat.card M₂ = 2
    · obtain ⟨M₂, _, hM2c⟩ := hex_2; let l8 : List (Fin 12) := [0, 1, 2, 5, 7, 8, 10, 11]
      have hM_mem8 := mem_sublist_of_ne l8 hM_mem10 fun i hi hi' M hMn hc ↦ by
        fin_cases i <;> first | exact absurd hi (by decide) | exact absurd (by decide) hi' | {
          rw [p2qrDiv_def] at hc; dsimp at hc
          first | exact hno_r ⟨M, hMn, hc⟩ | exact hno_2r M hc }
      have hs := p2qr_sum_eq hL hcard hdiv_inj l8 (by decide) hM_mem8 huniq
        (normalSubgroupCount_and_sum_ge_of_list (p2qrDiv 2 q r) hdiv_inj l8 (by decide)
          fun i hi ↦ by
            (fin_cases i <;> first | exact absurd hi (by decide) | rw [p2qrDiv_def]; dsimp) <;>
            [exact ⟨⊥, Subgroup.card_bot⟩; exact ⟨mkNL M₂, hM2c⟩;
             exact mkD 1 (one_dvd _) (mul_one _); exact mkD 2 ⟨2 * r, by ring⟩ (mul_comm _ _);
             exact mkD r ⟨4, by ring⟩ rfl; exact mkD (2 ^ 2) ⟨r, by ring⟩ (by ring);
             exact mkD (2 * r) ⟨2, by ring⟩ (by ring); exact mkD (2 ^ 2 * r) dvd_rfl (by ring)]).1
      simp only [l8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p2qrDiv_def] at hs
      dsimp at hs; have hqr_eq : q * r = 3 + 7 * q := by linarith only [hs]
      by_cases hq7 : q < 7
      · have := hq.two_le; interval_cases q <;> first | exact absurd hq (by decide) |
          exact absurd ((by omega : r = 8) ▸ hr) (by decide)
      · nlinarith only [hqr_eq, hq7, hqr]
    · refine p2qr_false_le7 htau hdiv_inj hM_mem10 huniq [0, 2, 5, 7, 8, 10, 11] (by decide)
        (by decide) fun i hi hi' M hMn hc ↦ by
        fin_cases i <;> first | exact absurd hi (by decide) | exact absurd (by decide) hi' | {
          rw [p2qrDiv_def] at hc; dsimp at hc
          first | exact hex_2 ⟨M, hMn, hc⟩ | exact hno_r ⟨M, hMn, hc⟩ | exact hno_2r M hc }
  obtain ⟨R, _, hRc⟩ := hex_r
  have hRZ : R ≤ Subgroup.center G := normal_le_center_of_inf_commutator_eq_bot
    (inf_eq_bot_of_coprime R (_root_.commutator G)
      (by rw [hRc, hG']; exact (Nat.coprime_primes hr hq).mpr hqr.ne'))
  have hcop_r : Nat.Coprime r (4 * q) := ((Nat.coprime_primes hr Nat.prime_two).mpr
    (by omega)).pow_right 2 |>.mul_right ((Nat.coprime_primes hr hq).mpr hqr.ne')
  have hR_idx : R.index = 4 * q := index_of_card_mul hRc (by rw [hG4]; ring)
  obtain ⟨H, _, hRH_compl, ⟨e⟩⟩ := exists_normal_complement_of_le_center hRZ
    (by rw [hRc, hR_idx]; exact hcop_r)
  have hH_card : Nat.card H = 4 * q := Nat.eq_of_mul_eq_mul_left hr.pos
    (by have hm := hRH_compl.card_mul_card; rw [hRc, hG4] at hm; linarith only [hm])
  have : IsMulCommutative R := (isCyclic_of_prime_card hRc).isMulCommutative
  have hH'_q : Nat.card (_root_.commutator H) = q :=
    (card_commutator_of_mulEquiv_prod_abelian (e.trans MulEquiv.prodComm)).symm.trans hG'
  have hR_sum : Group.normalSubgroupOrderSum R = 1 + r := by
    have hs := (normalSubgroupCount_and_sum_of_list [⊥, (⊤ : Subgroup.normalSublattice R)]
      (by simpa [Subgroup.card_bot, Subgroup.card_top, hRc] using hr.ne_one.symm) fun M ↦ by
        rcases (Nat.dvd_prime hr).mp (hRc ▸ Subgroup.card_subgroup_dvd_card (M : Subgroup R))
          with h | h
        · exact List.mem_cons.mpr (Or.inl (Subtype.ext ((M : Subgroup R).eq_bot_iff_card.mpr h)))
        · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr
            (Subtype.ext (Subgroup.eq_top_of_card_eq _ (h.trans hRc.symm)))))).2
    simpa [Subgroup.card_bot, Subgroup.card_top, hRc] using hs
  have hsumH : 8 * q * r = (1 + r) * Group.normalSubgroupOrderSum H := by
    have hs := hL.normalSubgroupOrderSum_eq
    rw [Group.normalSubgroupOrderSum_congr e, Group.normalSubgroupOrderSum_prod_of_coprime
      (by rwa [hRc, hH_card]), hR_sum, hG4] at hs; linarith only [hs]
  let πH := (QuotientGroup.mk' (_root_.commutator H)).comp
    ((MonoidHom.snd R H).comp e.toMonoidHom)
  have : IsMulCommutative (H ⧸ _root_.commutator H) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  have hD_ker : _root_.commutator G ≤ πH.ker := Subgroup.commutator_le.mpr fun a _ b _ ↦
    MonoidHom.mem_ker.mpr (by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute.mpr (mul_comm' _ _)])
  have hcycQH : IsCyclic (H ⧸ _root_.commutator H) := let _ := hcyc
    isCyclic_of_surjective (QuotientGroup.lift _ πH hD_ker) fun y ↦
      let ⟨g, hg⟩ := ((QuotientGroup.mk'_surjective _).comp (Prod.snd_surjective.comp
        e.surjective)) y; ⟨QuotientGroup.mk g, hg⟩
  have hno_4_H (M : Subgroup H) (hMn : M.Normal) (hM : Nat.card M = 4) : False :=
    hno_p2 (((⊥ : Subgroup R).prod M).map e.symm.toMonoidHom)
      (Subgroup.Normal.map inferInstance _ e.symm.surjective)
      ((Subgroup.card_map_of_injective e.symm.injective).trans ((Nat.card_congr
        ⟨fun x ↦ ⟨((1 : R), x.1), Subgroup.mem_prod.mpr ⟨rfl, x.2⟩⟩,
         fun y ↦ ⟨y.1.2, (Subgroup.mem_prod.mp y.2).2⟩, fun _ ↦ rfl,
         fun ⟨⟨_, _⟩, hy⟩ ↦ Subtype.ext (Prod.ext (Subgroup.mem_bot.mp
           (Subgroup.mem_prod.mp hy).1).symm rfl)⟩).symm.trans hM))
  have hq2_H : ¬ q ^ 2 ∣ Nat.card H := fun hd ↦
    hq2_ndvd (dvd_trans hd (hH_card ▸ hG4 ▸ ⟨r, by ring⟩))
  have huniqH (M₁ M₂ : Subgroup.normalSublattice H)
      (heq : Nat.card (M₁ : Subgroup H) = Nat.card (M₂ : Subgroup H)) : M₁ = M₂ := by
    have hmn := Subgroup.mem_normalSublattice_iff.mp M₁.2
    rcases dvd_four_mul_prime_cases hq
      (hH_card ▸ Subgroup.card_subgroup_dvd_card (M₁ : Subgroup H)) with
      h | h | h | h | h | h <;> apply Subtype.ext
    · exact ((M₁ : Subgroup H).eq_bot_iff_card.mpr h).trans
        ((M₂ : Subgroup H).eq_bot_iff_card.mpr (heq.symm.trans h)).symm
    · exact unique_normal_of_card_eq_prime Nat.prime_two hno_4_H h (heq.symm.trans h)
    · exact absurd h (hno_4_H _ hmn)
    · exact unique_normal_of_card_eq_prime_of_not_sq_dvd hq hq2_H h (heq.symm.trans h)
    · exact unique_normal_of_card_eq_mul_prime_commutator hcycQH hq hq2_H hH'_q h
        (heq.symm.trans h)
    · exact (Subgroup.eq_top_of_card_eq _ (h.trans hH_card.symm)).trans
        (Subgroup.eq_top_of_card_eq _ (heq.symm.trans h |>.trans hH_card.symm)).symm
  obtain ⟨M2q, hM2q_c⟩ := exists_normal_card_mul_of_commutator hcycQH hH'_q
    (card_quotient_of_mul_eq hq.ne_zero (by rw [hH_card, mul_comm]) hH'_q) 2 (by decide)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hex_Z : ∃ Z : Subgroup H, Z.Normal ∧ Nat.card Z = 2 := by
    by_contra hno2
    let φ : H →* MulAut (_root_.commutator H) := MulAut.conjNormal
    have hD_le : _root_.commutator H ≤ φ.ker := fun d hd ↦ MonoidHom.mem_ker.mpr
      (DFunLike.ext _ _ fun e ↦ Subtype.ext (by
        have := (isCyclic_of_prime_card hH'_q).isMulCommutative
        rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul]
        exact congrArg Subtype.val (mul_comm' (⟨d, hd⟩ : _root_.commutator H) e)))
    have hker_q : Nat.card φ.ker = q := by
      have hdvd := hH'_q ▸ Subgroup.card_dvd_of_le hD_le
      (rcases dvd_four_mul_prime_cases hq (hH_card ▸ Subgroup.card_subgroup_dvd_card φ.ker) with
        h | h | h | h | h | h <;> rw [h] at hdvd) <;> first
        | exact h | exact absurd (Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow
            (hdvd.trans (by decide : _ ∣ 2 ^ 2)))) (by omega)
        | (let Dker := (_root_.commutator H).subgroupOf φ.ker
           have : Dker.Normal := Subgroup.Normal.subgroupOf inferInstance φ.ker
           have hDc : Nat.card Dker = q :=
             (Subgroup.card_map_of_injective φ.ker.subtype_injective).symm.trans
               (by rw [Subgroup.map_subgroupOf_eq_of_le hD_le, hH'_q])
           let _ : IsCyclic (φ.ker ⧸ Dker) := isCyclic_of_prime_card
             ((Subgroup.index_eq_card Dker).symm.trans
               (index_of_card_mul hDc (by rw [h, mul_comm])))
           have : IsMulCommutative φ.ker :=
             MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' Dker)
               fun _ hd ↦ Subgroup.mem_center_iff.mpr fun ⟨_, hg⟩ ↦ Subtype.ext
                 (comm_of_mem_conjNormal_ker hg
                   (Subgroup.mem_subgroupOf.mp ((QuotientGroup.ker_mk' Dker).le hd)))
           obtain ⟨Z, hZn, _, hZc⟩ := exists_characteristic_sylow_of_comm_coprime Nat.prime_two
             ((Nat.coprime_primes Nat.prime_two hq).mpr hpq.ne) h
           exact absurd ⟨Z, hZn, hZc⟩ hno2)
        | exact absurd (false_of_conjNormal_commutator_eq_top hq hH'_q hcycQH
            (Subgroup.eq_top_of_card_eq _ (h.trans hH_card.symm))) False.elim
    have h4_dvd_q1 : 4 ∣ q - 1 := by
      have hdiv : 4 ∣ Nat.card (MulAut (_root_.commutator H)) :=
        (by rw [← Subgroup.index_ker, index_of_card_mul hker_q (by rw [hH_card, mul_comm])] :
          Nat.card φ.range = 4) ▸ Subgroup.card_subgroup_dvd_card φ.range
      rwa [(isCyclic_of_prime_card hH'_q).card_mulAut, hH'_q, Nat.totient_prime hq] at hdiv
    have hH_sum : Group.normalSubgroupOrderSum H = 1 + 7 * q := by
      let Dnl := mkNL (_root_.commutator H)
      have hcbot : Nat.card ((⊥ : Subgroup.normalSublattice H) : Subgroup H) = 1 :=
        Subgroup.card_bot
      have hctop : Nat.card ((⊤ : Subgroup.normalSublattice H) : Subgroup H) = 4 * q :=
        Subgroup.card_top.trans hH_card
      have hDnl_c : Nat.card (Dnl : Subgroup H) = q := hH'_q
      have hs := (normalSubgroupCount_and_sum_of_list [⊥, Dnl, M2q, ⊤]
        (by simp [List.nodup_cons, hDnl_c, hM2q_c]; omega) fun N ↦ by
        rcases dvd_four_mul_prime_cases hq
          (hH_card ▸ Subgroup.card_subgroup_dvd_card (N : Subgroup H)) with
          h | h | h | h | h | h
        · simp [huniqH N ⊥ (by simpa [hcbot] using h)]
        · exact absurd ⟨N, Subgroup.mem_normalSublattice_iff.mp N.2, h⟩ hno2
        · exact absurd h (hno_4_H N (Subgroup.mem_normalSublattice_iff.mp N.2))
        · simp [huniqH N Dnl (by simpa [hDnl_c] using h)]
        · simp [huniqH N M2q (by rw [h, hM2q_c, mul_comm])]
        · simp [huniqH N ⊤ (by rw [h, hctop])]).2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcbot, hctop, hDnl_c,
        hM2q_c, add_zero] at hs
      linarith only [hs]
    rw [hH_sum] at hsumH
    have h7r : 7 ≤ r := by
      by_contra; have : r ≤ 6 := by omega
      nlinarith only [hsumH, hq.pos, this]
    have hfac : (q - 1) * (r - 7) = 8 := by zify [show 1 ≤ q by omega, h7r]; linarith only [hsumH]
    obtain ⟨k, hk⟩ := h4_dvd_q1
    have hk2 : k ≤ 2 := by
      by_contra; have := Nat.mul_le_mul (by omega : 12 ≤ q - 1) (by omega : 1 ≤ r - 7); omega
    interval_cases k <;> first | omega |
      (have : q = 5 := by omega
       rw [this] at hfac; norm_num at hfac
       exact absurd ((by omega : r = 9) ▸ hr) (by decide)) |
      exact absurd ((by omega : q = 9) ▸ hq) (by decide)
  obtain ⟨_, _, hZc⟩ := hex_Z
  obtain ⟨eH⟩ := exists_mulEquiv_quaternionGroup_of_order_four_mul_prime hq hpq hH_card hH'_q
    hcycQH hZc
  rw [Group.normalSubgroupOrderSum_congr eH.symm,
    QuaternionGroup.normalSubgroupOrderSum_of_prime_odd hq hpq.ne'] at hsumH
  have h7r : 7 ≤ r := by
    by_contra; have : r ≤ 6 := by omega
    nlinarith only [hsumH, hq.pos, this]
  have hfac24 : (q - 3) * (r - 7) = 24 := by zify [hq3, h7r]; linarith only [hsumH]
  have hq11 : q < 11 := by
    by_contra; have := Nat.mul_le_mul (by omega : 8 ≤ q - 3) (by omega : 5 ≤ r - 7); omega
  let eR : R ≃* Multiplicative (ZMod r) :=
    (zmodCyclicMulEquiv (isCyclic_of_prime_card hRc)).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hRc).toAddEquiv)
  have he : Nonempty (G ≃* QuaternionGroup q × Multiplicative (ZMod r)) :=
    ⟨(e.trans MulEquiv.prodComm).trans (eH.symm.prodCongr eR)⟩
  interval_cases q <;> first | exact absurd hq (by decide) | (simp at hfac24; done) |
    (obtain rfl : r = 19 := (by norm_num at hfac24; omega); exact Or.inl he) |
    (obtain rfl : r = 13 := (by norm_num at hfac24; omega); exact Or.inr he)

end Papers.arxiv_1911_04829

end
