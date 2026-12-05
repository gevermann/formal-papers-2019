module

public import PaperLib.GroupTheory.Finite.LeinsterGroup
public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.ElementOrderSum.Basic
import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Normal Subgroup Structure for Groups of Order $p^2 q r$ (`arXiv:1911.04829`)

Normal-subgroup uniqueness, commutator/center reductions, and $\tau(G)$ / $\sigma(G)$ list-counting
infrastructure supporting Section 2 of Sekhar Jyoti Baishya, *On Leinster groups of order $pqrs$*
(`arXiv:1911.04829v1`, `CC0 1.0`), using standard Lean axioms only.

## Main declarations

* `Papers.arxiv_1911_04829.p2qrDiv`, `Papers.arxiv_1911_04829.p2qrDiv_inj`: indexed divisor list
  for $p^2 q r$.
* `Papers.arxiv_1911_04829.not_isMulCommutative_of_isLeinster_p2qr`: non-commutativity of
  Leinster groups of order $p^2 q r$ ($p < q < r$ primes).
* `Papers.arxiv_1911_04829.unique_normal_of_card_eq_p2qr`,
  `Papers.arxiv_1911_04829.p2qr_false_of_mem_le7`, `Papers.arxiv_1911_04829.p2qr_sum_eq`:
  normal-subgroup uniqueness and counting contradictions against $\tau(G) > 7$.
* `Papers.arxiv_1911_04829.false_of_sylow_p_le_center`: exclusion of a central Sylow $p$-subgroup
  in a non-abelian Leinster group of order $p^2 q r$.
-/

public section

open Subgroup
open scoped commutatorElement Pointwise

namespace Papers.arxiv_1911_04829

section Helpers

private abbrev mkNL {G : Type*} [Group G] (S : Subgroup G) [S.Normal] :
    Subgroup.normalSublattice G := ⟨S, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩

@[instance_reducible] private noncomputable def fintypeNormalSublattice (G : Type*) [Group G]
    [Finite G] : Fintype (Subgroup.normalSublattice G) :=
  let _ := Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  let _ := Subtype.finite (p := fun H : Subgroup G ↦ H ∈ Subgroup.normalSublattice G)
  Fintype.ofFinite _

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

/-- A normal subgroup meeting `[G, G]` trivially lies in the center of `G`. -/
lemma normal_le_center_of_inf_commutator_eq_bot {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hinf : N ⊓ _root_.commutator G = ⊥) : N ≤ Subgroup.center G := fun n hn ↦
  Subgroup.mem_center_iff.mpr fun g ↦ commutatorElement_eq_one_iff_commute.mp (Subgroup.mem_bot.mp
    (hinf ▸ ⟨commutatorElement_def g n ▸ N.mul_mem (‹N.Normal›.conj_mem n hn g) (N.inv_mem hn),
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top n)⟩))

/-- Elements in the kernel of the conjugation action `H →* MulAut D` commute with `D`. -/
lemma comm_of_mem_conjNormal_ker {H : Type*} [Group H] {D : Subgroup H} [D.Normal]
    {g d : H} (hg : g ∈ (MulAut.conjNormal : H →* MulAut D).ker) (hd : d ∈ D) :
    g * d = d * g :=
  mul_inv_eq_iff_eq_mul.mp <| by
    simpa [MulAut.conjNormal_apply] using
      congrArg (fun α : MulAut D ↦ (α ⟨d, hd⟩ : H)) (MonoidHom.mem_ker.mp hg)

/-- A group with cyclic abelianization and prime-order commutator cannot act trivially on
`[H, H]` by conjugation. -/
lemma false_of_conjNormal_commutator_eq_top {H : Type*} [Group H] {q : ℕ} (hq : q.Prime)
    (hD : Nat.card (_root_.commutator H) = q) (hcyc : IsCyclic (H ⧸ _root_.commutator H))
    (htop : (MulAut.conjNormal : H →* MulAut (_root_.commutator H)).ker = ⊤) : False := by
  have := MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
    (QuotientGroup.mk' (_root_.commutator H)) fun _ hd ↦ Subgroup.mem_center_iff.mpr fun g ↦
      comm_of_mem_conjNormal_ker (htop ▸ Subgroup.mem_top g) ((QuotientGroup.ker_mk' _).le hd)
  rw [(_root_.commutator_eq_bot_iff (G := H)).mpr inferInstance, Subgroup.card_bot] at hD
  exact hq.ne_one hD.symm

/-- A normal abelian subgroup `P` whose quotient order is coprime to `|Aut P|` is central. -/
lemma le_center_of_normal_abelian_coprime_mulAut {G : Type*} [Group G] (P : Subgroup G)
    [P.Normal] [IsMulCommutative P]
    (hcop : Nat.Coprime (Nat.card (G ⧸ P)) (Nat.card (MulAut P))) : P ≤ Subgroup.center G :=
  have hker : P ≤ (MulAut.conjNormal : G →* MulAut P).ker := fun a ha ↦ MonoidHom.mem_ker.mpr
    (DFunLike.ext _ _ fun b ↦ Subtype.ext (mul_inv_eq_iff_eq_mul.mpr
      (congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : P) b))))
  have h1 (y) : QuotientGroup.lift P MulAut.conjNormal hker y = 1 := orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr
      (by rw [← map_pow, pow_card_eq_one', map_one])) (orderOf_dvd_natCard _)))
  fun x hx ↦ Subgroup.mem_center_iff.mpr fun g ↦ mul_inv_eq_iff_eq_mul.mp (by
    simpa [MulAut.conjNormal_apply] using
      congrArg (fun α : MulAut P ↦ (α ⟨x, hx⟩ : G)) (h1 (QuotientGroup.mk g)))

/-- Any normal subgroup of order `2` in a finite group is central. -/
lemma normal_le_center_of_card_eq_two {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} [M.Normal] (hM : Nat.card M = 2) : M ≤ Subgroup.center G :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := (isCyclic_of_prime_card hM).isMulCommutative
  le_center_of_normal_abelian_coprime_mulAut M <| by
    rw [(isCyclic_of_prime_card hM).card_mulAut, hM, Nat.totient_two]; exact Nat.coprime_one_right _

/-- A normal subgroup of prime index contains the commutator subgroup. -/
lemma commutator_le_of_index_eq_prime {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {l : ℕ} (hl : l.Prime) (hidx : N.index = l) : _root_.commutator G ≤ N :=
  let _ : Fact l.Prime := ⟨hl⟩
  let _ := (isCyclic_of_prime_card ((Subgroup.index_eq_card N).symm.trans hidx)).isMulCommutative
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance

private lemma commutator_le_of_index_eq_prime_sq {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] {l : ℕ} (hl : l.Prime) (hidx : N.index = l ^ 2) : _root_.commutator G ≤ N :=
  let _ : Fact l.Prime := ⟨hl⟩
  let _ := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    ((Subgroup.index_eq_card N).symm.trans hidx)
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance

/-- Exact cardinality of a Sylow `p`-subgroup when `|G| = p ^ k * m` with `p.Coprime m`. -/
lemma card_sylow_of_mul_eq {G : Type*} [Group G] [Finite G] {p m : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p m) (k : ℕ) (hcard : Nat.card G = p ^ k * m) (P : Sylow p G) :
    Nat.card P = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hm : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hcard; exact Nat.card_pos.ne' hcard
  rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm,
    Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop), add_zero]

/-- In a group of order `q * r` (`q < r` primes), every Sylow `r`-subgroup is normal of card `r`. -/
lemma sylow_normal_of_card_eq_mul {H : Type*} [Group H] [Finite H] {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q < r) (hH : Nat.card H = q * r) (R : Sylow r H) :
    R.Normal ∧ Nat.card R = r := by
  have : Fact r.Prime := ⟨hr⟩
  have hRc : Nat.card R = r := by
    simpa [pow_one] using card_sylow_of_mul_eq hr ((Nat.coprime_primes hr hq).mpr hqr.ne') 1
      (by rw [hH, mul_comm, pow_one]) R
  rcases (Nat.dvd_prime hq).mp ((index_of_card_mul hRc (by rw [hH, mul_comm])) ▸
      R.card_dvd_index) with h1 | hq'
  · have : Subsingleton (Sylow r H) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact ⟨Sylow.normal_of_subsingleton R, hRc⟩
  · have hmod := card_sylow_modEq_one r H
    rw [hq', Nat.ModEq, Nat.mod_eq_of_lt hqr, Nat.mod_eq_of_lt hr.one_lt] at hmod
    exact absurd hmod hq.ne_one

/-- When `G ⧸ M` has order `a * b` (`a < b` primes), `|[G, G]|` divides `b * |[G, G] ⊓ M|`. -/
lemma card_commutator_dvd_mul_card_inf_of_quotient_two_primes {G : Type*} [Group G]
    [Finite G] {M : Subgroup G} [M.Normal] {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hab : a < b) (hQ : Nat.card (G ⧸ M) = a * b) :
    Nat.card (_root_.commutator G) ∣ b * Nat.card ↥(_root_.commutator G ⊓ M) := by
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow b (G ⧸ M)))
  have ⟨_, hRc⟩ := sylow_normal_of_card_eq_mul ha hb hab hQ R
  have hcom : Nat.card (_root_.commutator (G ⧸ M)) ∣ b := hRc ▸ Subgroup.card_dvd_of_le
    (commutator_le_of_index_eq_prime R.toSubgroup ha
      (index_of_card_mul hRc (by rw [hQ, mul_comm])))
  let f := (QuotientGroup.mk' M).comp (_root_.commutator G).subtype
  have hrng : f.range = _root_.commutator (G ⧸ M) := (by ext y; simp [f] :
    f.range = (_root_.commutator G).map (QuotientGroup.mk' M)) ▸
      _root_.map_commutator_of_surjective (QuotientGroup.mk'_surjective M)
  have hker : Nat.card f.ker = Nat.card ↥(_root_.commutator G ⊓ M) :=
    Nat.card_congr ⟨fun x ↦ ⟨x.1.1, x.1.2, (QuotientGroup.eq_one_iff _).mp x.2⟩,
      fun y ↦ ⟨⟨y.1, y.2.1⟩, (QuotientGroup.eq_one_iff _).mpr y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hm := f.ker.card_mul_index; rw [Subgroup.index_ker, hrng, hker] at hm
  obtain ⟨k, hk⟩ := hcom; exact ⟨k, by rw [← hm, hk]; ring⟩

/-- Multiplicative equivalence transfers `IsMulCommutative` backwards. -/
lemma isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H] [IsMulCommutative H]
    (e : G ≃* H) : IsMulCommutative G := ⟨⟨fun x y ↦ e.injective
  ((map_mul e x y).trans ((mul_comm' (e x) (e y)).trans (map_mul e y x).symm))⟩⟩

private lemma dvd_two_primes_cases {a b d : ℕ} (ha : a.Prime) (hb : b.Prime) (hd : d ∣ a * b) :
    d = 1 ∨ d = a ∨ d = b ∨ d = a * b := by
  by_cases had : a ∣ d
  · obtain ⟨k, rfl⟩ := had; rcases (Nat.dvd_prime hb).mp
      ((Nat.mul_dvd_mul_iff_left ha.pos).mp hd) with rfl | rfl <;> simp
  · rcases (Nat.dvd_prime hb).mp
      ((ha.coprime_iff_not_dvd.mpr had).symm.dvd_of_dvd_mul_left hd) with rfl | rfl <;> simp

/-- Upper bounds on `τ(G)` and `σ(G)` when normal subgroup orders injectively map into `l`. -/
lemma normalSubgroupCount_and_sum_le_of_list {G : Type*} [Group G] [Finite G] {n : ℕ}
    (c : Fin n → ℕ) (hc : Function.Injective c) (l : List (Fin n)) (hl : l.Nodup)
    (himg : ∀ N : Subgroup.normalSublattice G, ∃ i ∈ l, Nat.card (N : Subgroup G) = c i)
    (hinj : ∀ N₁ N₂ : Subgroup.normalSublattice G,
      Nat.card (N₁ : Subgroup G) = Nat.card (N₂ : Subgroup G) → N₁ = N₂) :
    Group.normalSubgroupCount G ≤ l.length ∧ Group.normalSubgroupOrderSum G ≤ (l.map c).sum ∧
      (l.length ≤ Group.normalSubgroupCount G →
        Group.normalSubgroupOrderSum G = (l.map c).sum) := by
  classical
  let _ := fintypeNormalSublattice G
  let S := Finset.univ.image fun N : Subgroup.normalSublattice G ↦ Nat.card (N : Subgroup G)
  let T := l.toFinset.image c
  have hsub : S ⊆ T := fun _ hd ↦ let ⟨N, _, hN⟩ := Finset.mem_image.mp hd
    let ⟨i, hi, hci⟩ := himg N; Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, hN ▸ hci.symm⟩
  have hsc : S.card = Group.normalSubgroupCount G := by
    rw [Finset.card_image_of_injective _ (fun _ _ ↦ hinj _ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, Group.normalSubgroupCount_def]
  have hss : ∑ d ∈ S, d = Group.normalSubgroupOrderSum G := by
    rw [Finset.sum_image (f := fun d : ℕ ↦ d) fun _ _ _ _ ↦ hinj _ _,
      Group.normalSubgroupOrderSum_eq_sum]
  have htc : T.card = l.length :=
    (Finset.card_image_of_injective _ hc).trans (List.toFinset_card_of_nodup hl)
  have hts : ∑ d ∈ T, d = (l.map c).sum :=
    (Finset.sum_image fun _ _ _ _ h ↦ hc h).trans (List.sum_toFinset c hl)
  refine ⟨hsc ▸ htc ▸ Finset.card_le_card hsub, hss ▸ hts ▸
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _,
    fun hle ↦ by rw [← hss, Finset.eq_of_subset_of_card_le hsub (htc ▸ hsc ▸ hle), hts]⟩

/-- Lower bounds on `τ(G)` and `σ(G)` from an explicit list of realized normal-subgroup orders. -/
lemma normalSubgroupCount_and_sum_ge_of_list {G : Type*} [Group G] [Finite G] {n : ℕ}
    (c : Fin n → ℕ) (hc : Function.Injective c) (l : List (Fin n)) (hl : l.Nodup)
    (hex : ∀ i ∈ l, ∃ N : Subgroup.normalSublattice G, Nat.card (N : Subgroup G) = c i) :
    l.length ≤ Group.normalSubgroupCount G ∧ (l.map c).sum ≤ Group.normalSubgroupOrderSum G := by
  classical
  let _ := fintypeNormalSublattice G
  choose f hf using fun i : l.toFinset ↦ hex i.1 (List.mem_toFinset.mp i.2)
  have hinj : Function.Injective f := fun i j h ↦ Subtype.ext (hc (by
    have h' := congrArg (fun X : Subgroup.normalSublattice G ↦ Nat.card (X : Subgroup G)) h
    rwa [hf i, hf j] at h'))
  refine ⟨?_, ?_⟩
  · rw [← List.toFinset_card_of_nodup hl, Group.normalSubgroupCount_def, Nat.card_eq_fintype_card,
      ← Fintype.card_coe l.toFinset]; exact Fintype.card_le_of_injective f hinj
  · rw [Group.normalSubgroupOrderSum_eq_sum, ← List.sum_toFinset c hl,
      ← Finset.sum_coe_sort l.toFinset c, Finset.sum_congr rfl fun i _ ↦ (hf i).symm,
      ← Finset.sum_image (f := fun N : Subgroup.normalSublattice G ↦ Nat.card (N : Subgroup G))
        fun _ _ _ _ h ↦ hinj h]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Exact `τ(H)` and `σ(H)` when `l` exhausts all normal subgroups with distinct orders. -/
lemma normalSubgroupCount_and_sum_of_list {H : Type*} [Group H] [Finite H]
    (l : List (Subgroup.normalSublattice H))
    (hl : (l.map fun X : Subgroup.normalSublattice H ↦ Nat.card (X : Subgroup H)).Nodup)
    (hu : ∀ N : Subgroup.normalSublattice H, N ∈ l) :
    Group.normalSubgroupCount H = l.length ∧ Group.normalSubgroupOrderSum H =
      (l.map fun X : Subgroup.normalSublattice H ↦ Nat.card (X : Subgroup H)).sum := by
  classical
  let _ := fintypeNormalSublattice H; have hnd : l.Nodup := hl.of_map _
  have heq : (Finset.univ : Finset (Subgroup.normalSublattice H)) = l.toFinset :=
    Finset.ext fun N ↦ by simpa using hu N
  rw [Group.normalSubgroupCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Group.normalSubgroupOrderSum_eq_sum, heq, List.toFinset_card_of_nodup hnd,
    List.sum_toFinset _ hnd]
  exact ⟨rfl, rfl⟩

private lemma normalSubgroupCount_and_sum_three {H : Type*} [Group H] [Finite H]
    (M : Subgroup.normalSublattice H) (h1 : 1 < Nat.card (M : Subgroup H))
    (h2 : Nat.card (M : Subgroup H) < Nat.card H)
    (huniv : ∀ N : Subgroup.normalSublattice H, N = ⊥ ∨ N = M ∨ N = ⊤) :
    Group.normalSubgroupCount H = 3 ∧
      Group.normalSubgroupOrderSum H = 1 + Nat.card (M : Subgroup H) + Nat.card H := by
  have hcbot : Nat.card ((⊥ : Subgroup.normalSublattice H) : Subgroup H) = 1 := Subgroup.card_bot
  have hctop : Nat.card ((⊤ : Subgroup.normalSublattice H) : Subgroup H) = Nat.card H :=
    Subgroup.card_top
  have h := normalSubgroupCount_and_sum_of_list [⊥, M, ⊤]
    (by simp [List.nodup_cons]; refine ⟨⟨by omega, by omega⟩, fun hM ↦ by simp [hM] at h2⟩)
    (fun N ↦ by simpa using huniv N)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [hcbot, hctop] at h; exact ⟨h.1, by linarith only [h.2]⟩

private lemma normalSubgroupCount_and_sum_two_primes_noncomm {H : Type*} [Group H] [Finite H]
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r) (hH : Nat.card H = q * r)
    (hnc : ¬ IsMulCommutative H) :
    Group.normalSubgroupCount H = 3 ∧ Group.normalSubgroupOrderSum H = 1 + r + q * r := by
  have : Fact q.Prime := ⟨hq⟩; have : Fact r.Prime := ⟨hr⟩
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow r H))
  obtain ⟨_, hRc⟩ := sylow_normal_of_card_eq_mul hq hr hqr hH R
  have hsq : Squarefree (Nat.card H) := hH ▸ (Nat.squarefree_mul
    ((Nat.coprime_primes hq hr).mpr hqr.ne)).mpr ⟨hq.squarefree, hr.squarefree⟩
  have hR_lt : Nat.card R.toSubgroup < Nat.card H := by
    rw [hRc, hH]; exact lt_mul_of_one_lt_left hr.pos hq.one_lt
  simpa [hRc, hH] using normalSubgroupCount_and_sum_three (mkNL R.toSubgroup)
    (by rw [show Nat.card R.toSubgroup = r from hRc]; exact hr.one_lt) hR_lt fun M ↦ by
    rcases dvd_two_primes_cases hq hr (hH ▸ Subgroup.card_subgroup_dvd_card (M : Subgroup H)) with
      h | h | h | h
    · exact Or.inl (Subtype.ext ((M : Subgroup H).eq_bot_iff_card.mpr h))
    · have hcompl := Subgroup.isComplement'_of_coprime (by rw [h, hRc, hH])
        (by rw [h, hRc]; exact (Nat.coprime_primes hq hr).mpr hqr.ne :
          Nat.Coprime (Nat.card (M : Subgroup H)) (Nat.card R.toSubgroup))
      have := (isCyclic_of_prime_card h).isMulCommutative
      have := (isCyclic_of_prime_card hRc).isMulCommutative
      exact absurd (isMulCommutative_of_mulEquiv
        (Subgroup.mulEquivProdOfNormalIsComplement hcompl).symm) hnc
    · exact Or.inr (Or.inl (Subtype.ext
        (Subgroup.eq_of_normal_of_card_eq_of_squarefree hsq (h.trans hRc.symm))))
    · exact Or.inr (Or.inr (Subtype.ext (Subgroup.eq_top_of_card_eq _ (h.trans hH.symm))))

private lemma normalSubgroupCount_and_sum_prime_sq_of_isCyclic {P : Type*} [Group P] [Finite P]
    {p : ℕ} (hp : p.Prime) (hP : Nat.card P = p ^ 2) (hcyc : IsCyclic P) :
    Group.normalSubgroupCount P = 3 ∧ Group.normalSubgroupOrderSum P = 1 + p + p ^ 2 := by
  have : IsMulCommutative P := hcyc.isMulCommutative
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  let Mp := mkNL (Subgroup.zpowers (g ^ p))
  have hMc : Nat.card (Mp : Subgroup P) = p := by rw [Nat.card_zpowers, orderOf_pow, hg, hP, sq,
    Nat.gcd_eq_right (dvd_mul_right p p), Nat.mul_div_cancel_left p hp.pos]
  simpa [Mp, hMc, hP] using normalSubgroupCount_and_sum_three Mp (hMc ▸ hp.one_lt)
    (by rw [hMc, hP, sq]; exact lt_mul_of_one_lt_left hp.pos hp.one_lt) fun N ↦ by
    rcases TauCeti.subgroup_eq_bot_or_eq_or_eq_top_of_card_eq_prime_sq hp hP
        (Mp : Subgroup P) hMc (N : Subgroup P) with h | h | h <;>
      [exact Or.inl (Subtype.ext h); exact Or.inr (Or.inl (Subtype.ext h));
       exact Or.inr (Or.inr (Subtype.ext h))]

/-- Existence of a normal subgroup of order `|[G, G]| * d` via cyclic abelianization. -/
lemma exists_normal_card_mul_of_commutator {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic (G ⧸ _root_.commutator G)) {c q : ℕ}
    (hc : Nat.card (_root_.commutator G) = c) (hq : Nat.card (G ⧸ _root_.commutator G) = q)
    (d : ℕ) (hd : d ∣ q) :
    ∃ M : Subgroup.normalSublattice G, Nat.card (M : Subgroup G) = c * d := by
  let D := _root_.commutator G; let π := QuotientGroup.mk' D
  have : IsMulCommutative (G ⧸ D) := hcyc.isMulCommutative
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ D)
  let K₀ : Subgroup (G ⧸ D) := Subgroup.zpowers (g ^ (orderOf g / d))
  have hK₀ : Nat.card ↥K₀ = d := by
    rw [Nat.card_zpowers, orderOf_pow_orderOf_div (orderOf_pos g).ne' (hg ▸ hq ▸ hd)]
  refine ⟨mkNL (K₀.comap π), Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero K₀.index_ne_zero_of_finite) ?_⟩
  have h1 := (K₀.comap π).card_mul_index; have h2 := K₀.card_mul_index
  have h3 := D.card_eq_card_quotient_mul_card_subgroup
  rw [K₀.index_comap_of_surjective (QuotientGroup.mk'_surjective D)] at h1
  rw [hK₀] at h2; rw [hc] at h3; change Nat.card ↥(K₀.comap π) * _ = _; nlinarith

private lemma eq_of_commutator_le_of_card_eq {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic (G ⧸ _root_.commutator G)) {M₁ M₂ : Subgroup.normalSublattice G}
    (h1 : _root_.commutator G ≤ (M₁ : Subgroup G)) (h2 : _root_.commutator G ≤ (M₂ : Subgroup G))
    (heq : Nat.card (M₁ : Subgroup G) = Nat.card (M₂ : Subgroup G)) : M₁ = M₂ := by
  let D := _root_.commutator G; let π := QuotientGroup.mk' D
  have hMK (M : Subgroup G) (hD : D ≤ M) : (M.map π).comap π = M :=
    Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' D).le.trans hD)
  have hKc (M : Subgroup G) (hD : D ≤ M) : Nat.card ↥(M.map π) * Nat.card ↥D = Nat.card ↥M := by
    have hm1 := M.card_mul_index; have hm2 := (M.map π).card_mul_index
    have h3 := D.card_eq_card_quotient_mul_card_subgroup; conv_lhs at hm1 => rw [← hMK M hD]
    rw [(M.map π).index_comap_of_surjective (QuotientGroup.mk'_surjective D), hMK M hD] at hm1
    have hpos := Nat.pos_of_ne_zero (M.map π).index_ne_zero_of_finite; nlinarith
  exact Subtype.ext ((hMK M₁.1 h1).symm.trans ((congrArg (·.comap π)
    (IsCyclic.subgroup_eq_iff_card_eq.mpr (mul_right_cancel₀ Nat.card_pos.ne'
      ((hKc M₁.1 h1).trans (heq.trans (hKc M₂.1 h2).symm))))).trans (hMK M₂.1 h2)))

/-- A central Hall normal subgroup splits as a direct factor of `G`. -/
lemma exists_normal_complement_of_le_center {G : Type*} [Group G] {N : Subgroup G}
    [N.Normal] (hNZ : N ≤ Subgroup.center G) (hcop : Nat.Coprime (Nat.card N) N.index) :
    ∃ H : Subgroup G, H.Normal ∧ N.IsComplement' H ∧ Nonempty (G ≃* N × H) := by
  obtain ⟨H, hH_compl⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have : H.Normal := ⟨fun x hx g ↦ by
    obtain ⟨n, hn, h, hh, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
      (hH_compl.sup_eq_top ▸ Subgroup.mem_top g)
    rw [show (n * h) * x * (n * h)⁻¹ = n * (h * x * h⁻¹) * n⁻¹ by group,
      ← Subgroup.mem_center_iff.mp (hNZ hn) (h * x * h⁻¹), mul_inv_cancel_right]
    exact H.mul_mem (H.mul_mem hh hx) (H.inv_mem hh)⟩
  exact ⟨H, inferInstance, hH_compl, ⟨(Subgroup.mulEquivProdOfNormalIsComplement hH_compl).symm⟩⟩

/-- Direct product with an abelian factor `R` preserves the cardinality of the commutator
subgroup. -/
lemma card_commutator_of_mulEquiv_prod_abelian {G H R : Type*} [Group G] [Group H]
    [Group R] [IsMulCommutative R] (e : G ≃* H × R) :
    Nat.card (_root_.commutator G) = Nat.card (_root_.commutator H) := by
  have h1 : _root_.commutator (H × R) ≤ (_root_.commutator H).prod ⊥ :=
    Subgroup.commutator_le.mpr fun a _ b _ ↦
      ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top a.1) (Subgroup.mem_top b.1),
        commutatorElement_eq_one_iff_commute.mpr (mul_comm' a.2 b.2)⟩
  let f := (MonoidHom.fst H R).comp (_root_.commutator (H × R)).subtype
  have hfinj : Function.Injective f := fun a b h ↦ Subtype.ext (Prod.ext h
    ((Subgroup.mem_bot.mp (h1 a.2).2).trans (Subgroup.mem_bot.mp (h1 b.2).2).symm))
  have hrng : f.range = _root_.commutator H := (by ext y; simp [f] :
    f.range = (_root_.commutator (H × R)).map (MonoidHom.fst H R)) ▸
      _root_.map_commutator_of_surjective Prod.fst_surjective
  rw [← Subgroup.card_map_of_injective (K := _root_.commutator G) (f := (e : G →* H × R))
    e.injective, _root_.map_commutator_of_surjective e.surjective, ← hrng]
  exact Nat.card_congr (Equiv.ofInjective f hfinj)

end Helpers

section P2QRStructure

private lemma not_prime_dvd_pow_mul {c p a b : ℕ} (hc : c.Prime) (hp : p.Prime)
    (ha : a.Prime) (hcp : c ≠ p) (hca : c ≠ a) : ¬ c ∣ p ^ b * a := fun h ↦
  (hc.dvd_mul.mp h).elim (fun h' ↦ hcp ((Nat.prime_dvd_prime_iff_eq hc hp).mp
    (hc.dvd_of_dvd_pow h'))) fun h' ↦ hca ((Nat.prime_dvd_prime_iff_eq hc ha).mp h')

/-- Canonical list of the `12` divisors of `p^2 * q * r`. -/
def p2qrDiv (p q r : ℕ) : Fin 12 → ℕ :=
  ![1, p, q, r, p ^ 2, p * q, p * r, q * r, p ^ 2 * q, p ^ 2 * r, p * q * r, p ^ 2 * q * r]

/-- Definitional expansion of `p2qrDiv`. -/
lemma p2qrDiv_def (p q r : ℕ) : p2qrDiv p q r =
    ![1, p, q, r, p ^ 2, p * q, p * r, q * r, p ^ 2 * q, p ^ 2 * r, p * q * r, p ^ 2 * q * r] := by
  rfl

/-- Elementwise evaluation of `p2qrDiv` at a `Fin 12` index. -/
@[simp] lemma p2qrDiv_apply (p q r : ℕ) (i : Fin 12) :
    p2qrDiv p q r i =
      ![1, p, q, r, p ^ 2, p * q, p * r, q * r, p ^ 2 * q, p ^ 2 * r, p * q * r,
        p ^ 2 * q * r] i := by
  rfl

/-- Distinctness of the `12` entries of `p2qrDiv p q r` when `p, q, r` are pairwise distinct
primes. -/
lemma p2qrDiv_inj {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : Function.Injective (p2qrDiv p q r) := by
  let e : Fin 12 → ℕ × ℕ × ℕ := ![(0,0,0), (1,0,0), (0,1,0), (0,0,1), (2,0,0), (1,1,0),
    (1,0,1), (0,1,1), (2,1,0), (2,0,1), (1,1,1), (2,1,1)]
  have hpow (i : Fin 12) : p2qrDiv p q r i = p ^ (e i).1 * q ^ (e i).2.1 * r ^ (e i).2.2 := by
    fin_cases i <;> simp [p2qrDiv, e]
  have hfac (a b c : ℕ) : (p ^ a * q ^ b * r ^ c).factorization p = a ∧
      (p ^ a * q ^ b * r ^ c).factorization q = b ∧
      (p ^ a * q ^ b * r ^ c).factorization r = c := by
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero))
      (pow_ne_zero c hr.ne_zero), Nat.factorization_mul (pow_ne_zero a hp.ne_zero)
      (pow_ne_zero b hq.ne_zero), Nat.factorization_pow, Nat.factorization_pow,
      Nat.factorization_pow, hp.factorization, hq.factorization, hr.factorization]
    simp [hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm]
  intro i j h; rw [hpow i, hpow j] at h
  have hi := hfac (e i).1 (e i).2.1 (e i).2.2; have hj := hfac (e j).1 (e j).2.1 (e j).2.2
  rw [h] at hi; exact (by decide : Function.Injective e) (Prod.ext (hi.1.symm.trans hj.1)
    (Prod.ext (hi.2.1.symm.trans hj.2.1) (hi.2.2.symm.trans hj.2.2)))

/-- Three ordered primes with `p` odd satisfy `3 ≤ p`, `5 ≤ q`, `7 ≤ r`. -/
lemma three_le_five_le_seven_le_of_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hp_odd : p % 2 = 1) :
    3 ≤ p ∧ 5 ≤ q ∧ 7 ≤ r := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq5 : 5 ≤ q := by by_contra; rw [show q = 4 by omega] at hq; exact absurd hq (by decide)
  exact ⟨hp3, hq5, by by_contra; rw [show r = 6 by omega] at hr; exact absurd hr (by decide)⟩

/-- Any Leinster group of order `p^2 * q * r` (`p < q < r` primes) is non-abelian. -/
lemma not_isMulCommutative_of_isLeinster_p2qr {G : Type*} [Group G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hcard : Nat.card G = p ^ 2 * q * r) (hL : Group.IsLeinster G) : ¬ IsMulCommutative G := by
  intro _; have := hL.finite
  have hpos : 0 < p ^ 2 * q * r := mul_pos (mul_pos (sq_pos_of_pos hp.pos) hq.pos) hr.pos
  have hdiv := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp
    (hcard ▸ (Group.isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative.mp hL).2)
  have hcop_pq : (p ^ 2).Coprime q := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left 2
  have hcop_pqr : (p ^ 2 * q).Coprime r := (((Nat.coprime_primes hp hr).mpr
    (by omega)).pow_left 2).mul_left ((Nat.coprime_primes hq hr).mpr hqr.ne)
  rw [hcop_pqr.sum_divisors_mul, hcop_pq.sum_divisors_mul, Nat.sum_divisors_prime_pow hp,
    show q = q ^ 1 by ring, Nat.sum_divisors_prime_pow hq, show r = r ^ 1 by ring,
    Nat.sum_divisors_prime_pow hr] at hdiv
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hdiv
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · by_cases hq11 : q < 11
    · have := hq.two_le; interval_cases q <;> first | exact absurd hq (by decide) | omega
    · have hfac : (q - 7) * (r - 7) = 56 := by
        zify [show 7 ≤ q by omega, show 7 ≤ r by omega]; linarith only [hdiv]
      have : q ≤ 14 := by
        by_contra; have := Nat.mul_le_mul (by omega : 8 ≤ q - 7) (by omega : 9 ≤ r - 7); omega
      interval_cases q <;> first | exact absurd hq (by decide) | omega |
        exact absurd ((by omega : r = 21) ▸ hr) (by decide)
  · obtain ⟨hp3, hq5, hr7⟩ := three_le_five_le_seven_le_of_primes hp hq hr hpq hqr hp_odd
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (by nlinarith : 9 * (1 + p + p ^ 2) ≤ 13 * p ^ 2)
      (by omega : 5 * (1 + q) ≤ 6 * q)) (by omega : 7 * (1 + r) ≤ 8 * r)
    nlinarith only [hdiv, hprod, hpos]

/-- Explicit `12`-way case split on divisors of `p^2 * a * b` for primes `p, a, b`. -/
lemma dvd_p2qr_cases {p a b d : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (hd : d ∣ p ^ 2 * a * b) :
    d = 1 ∨ d = p ∨ d = a ∨ d = b ∨ d = p ^ 2 ∨ d = p * a ∨ d = p * b ∨ d = a * b ∨
      d = p ^ 2 * a ∨ d = p ^ 2 * b ∨ d = p * a * b ∨ d = p ^ 2 * a * b := by
  by_cases hpd : p ∣ d
  · by_cases h2 : p ^ 2 ∣ d
    · obtain ⟨k, rfl⟩ := h2; rcases dvd_two_primes_cases ha hb
        ((Nat.mul_dvd_mul_iff_left (sq_pos_of_pos hp.pos)).mp (by convert hd using 1; ring)) with
        rfl | rfl | rfl | rfl <;> simp [mul_assoc]
    · obtain ⟨u, rfl⟩ := hpd
      have hpu : ¬ p ∣ u := fun h ↦ h2 (by rw [sq]; exact mul_dvd_mul_left p h)
      rcases dvd_two_primes_cases ha hb ((hp.coprime_iff_not_dvd.mpr hpu).symm.dvd_of_dvd_mul_left
        ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by convert hd using 1; ring))) with
        rfl | rfl | rfl | rfl <;> simp [mul_assoc]
  · have hcop : Nat.Coprime d (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right 2
    rcases dvd_two_primes_cases ha hb (hcop.dvd_of_dvd_mul_left
      (by simpa [mul_assoc] using hd)) with rfl | rfl | rfl | rfl <;> simp

/-- Explicit `6`-way case split on divisors of `4 * r` for a prime `r`. -/
lemma dvd_four_mul_prime_cases {r d : ℕ} (hr : r.Prime) (hd : d ∣ 4 * r) :
    d = 1 ∨ d = 2 ∨ d = 4 ∨ d = r ∨ d = 2 * r ∨ d = 4 * r := by
  by_cases hrd : r ∣ d
  · obtain ⟨k, rfl⟩ := hrd
    have hk4 : k ∣ 4 := (Nat.mul_dvd_mul_iff_left hr.pos).mp (by convert hd using 1; ring)
    have : k ≤ 4 := Nat.le_of_dvd (by decide) hk4
    interval_cases k <;> first | exact absurd hk4 (by decide) | simp [mul_comm r]
  · have hd4 : d ∣ 4 := (hr.coprime_iff_not_dvd.mpr hrd).symm.dvd_of_dvd_mul_right hd
    have : d ≤ 4 := Nat.le_of_dvd (by decide) hd4
    interval_cases d <;> first | exact absurd hd4 (by decide) | simp

private lemma not_prime_sq_dvd_p2qr {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (hpa : p ≠ a) (hab : a ≠ b) : ¬ a ^ 2 ∣ p ^ 2 * a * b := fun h ↦
  not_prime_dvd_pow_mul ha hp hb hpa.symm hab ((Nat.mul_dvd_mul_iff_left ha.pos).mp
    (by rw [← sq, show a * (p ^ 2 * b) = p ^ 2 * a * b by ring]; exact h))

/-- Uniqueness of normal subgroups of prime order `l` when no normal subgroup has order `l^2`. -/
lemma unique_normal_of_card_eq_prime {G : Type*} [Group G] [Finite G] {l : ℕ}
    (hl : l.Prime) (hno_sq : ∀ K : Subgroup G, K.Normal → Nat.card K ≠ l ^ 2)
    {M₁ M₂ : Subgroup G} [M₁.Normal] [M₂.Normal] (h1 : Nat.card M₁ = l) (h2 : Nat.card M₂ = l) :
    M₁ = M₂ := by
  rcases (Nat.dvd_prime hl).mp (h1 ▸ Subgroup.card_dvd_of_le (inf_le_left : M₁ ⊓ M₂ ≤ M₁)) with
    hc1 | hcl
  · have hm := card_sup_mul_card_inf M₁ M₂; rw [hc1, mul_one, h1, h2, ← sq] at hm
    exact absurd hm (hno_sq (M₁ ⊔ M₂) inferInstance)
  · exact (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hcl, h1])).symm.trans
      (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcl, h2]))

/-- Uniqueness of normal subgroups of prime order `l` when `l^2 ∤ |G|`. -/
lemma unique_normal_of_card_eq_prime_of_not_sq_dvd {G : Type*} [Group G] [Finite G]
    {l : ℕ} (hl : l.Prime) (hnsq : ¬ l ^ 2 ∣ Nat.card G) {M₁ M₂ : Subgroup G} [M₁.Normal]
    [M₂.Normal] (h1 : Nat.card M₁ = l) (h2 : Nat.card M₂ = l) : M₁ = M₂ :=
  unique_normal_of_card_eq_prime hl (fun K _ hK ↦ hnsq (hK ▸ Subgroup.card_subgroup_dvd_card K))
    h1 h2

/-- Uniqueness of normal subgroups of order `p * a` when `a^2 ∤ |G|` and no normal subgroup has
order `p^2 * a`. -/
lemma unique_normal_of_card_eq_prime_mul_prime {G : Type*} [Group G] [Finite G]
    {p a : ℕ} (hp : p.Prime) (ha : a.Prime) (hnsq : ¬ a ^ 2 ∣ Nat.card G)
    (hno : ∀ M : Subgroup G, M.Normal → Nat.card M ≠ p ^ 2 * a) {M₁ M₂ : Subgroup G}
    [M₁.Normal] [M₂.Normal] (h1 : Nat.card M₁ = p * a) (h2 : Nat.card M₂ = p * a) : M₁ = M₂ := by
  have hm := card_sup_mul_card_inf M₁ M₂; rw [h1, h2] at hm
  (rcases dvd_two_primes_cases hp ha (h1 ▸ Subgroup.card_dvd_of_le inf_le_left) with
    hc1 | hcp | hca | hcpa) <;> first
    | (rw [hc1, mul_one] at hm; exact absurd (dvd_trans ⟨p * p, by rw [hm]; ring⟩
        (Subgroup.card_subgroup_dvd_card (M₁ ⊔ M₂))) hnsq)
    | (rw [hcp] at hm; exact absurd (dvd_trans ⟨p, Nat.eq_of_mul_eq_mul_right hp.pos
        (by rw [hm]; ring)⟩ (Subgroup.card_subgroup_dvd_card (M₁ ⊔ M₂))) hnsq)
    | (rw [hca] at hm; exact absurd (Nat.eq_of_mul_eq_mul_right ha.pos (by rw [hm]; ring))
        (hno (M₁ ⊔ M₂) inferInstance))
    | exact (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hcpa, h1])).symm.trans
        (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcpa, h2]))

/-- Uniqueness of normal subgroups of order `a * b` when `|[G, G]| = b` (`b` prime, `b^2 ∤ |G|`). -/
lemma unique_normal_of_card_eq_mul_prime_commutator {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic (G ⧸ _root_.commutator G)) {a b : ℕ} (hb : b.Prime)
    (hb2 : ¬ b ^ 2 ∣ Nat.card G) (hD : Nat.card (_root_.commutator G) = b)
    {M₁ M₂ : Subgroup G} [M₁.Normal] [M₂.Normal] (h1 : Nat.card M₁ = a * b)
    (h2 : Nat.card M₂ = a * b) : M₁ = M₂ :=
  have hle {M : Subgroup G} (hM : Nat.card M = a * b) : _root_.commutator G ≤ M := by
    rcases (Nat.dvd_prime hb).mp (hD ▸ Subgroup.card_dvd_of_le
      (inf_le_left : _root_.commutator G ⊓ M ≤ _root_.commutator G)) with hc1 | hcb
    · have hm := card_sup_mul_card_inf M (_root_.commutator G)
      rw [inf_comm, hc1, mul_one, hD, hM] at hm
      exact absurd (dvd_trans ⟨a, by rw [hm]; ring⟩
        (Subgroup.card_subgroup_dvd_card (M ⊔ _root_.commutator G))) hb2
    · exact (Subgroup.eq_of_le_of_card_ge inf_le_left
        (by rw [hcb, hD])).symm.trans_le inf_le_right
  congrArg Subtype.val (eq_of_commutator_le_of_card_eq hcyc (M₁ := mkNL M₁) (M₂ := mkNL M₂)
    (hle h1) (hle h2) (h1.trans h2.symm))

private lemma exists_characteristic_of_normal_sylow_coprime {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] {a m : ℕ} (ha : a.Prime) (hcop : Nat.Coprime a m)
    (hH : Nat.card H = a * m) (A₀ : Sylow a H) [A₀.Normal] :
    ∃ A : Subgroup G, A.Normal ∧ A ≤ H ∧ Nat.card A = a := by
  have : Fact a.Prime := ⟨ha⟩
  have hc (S : Sylow a H) : Nat.card S = a := by
    simpa [pow_one] using card_sylow_of_mul_eq ha hcop 1 (by rw [hH, pow_one]) S
  have : Subsingleton (Sylow a H) := ⟨fun S₁ S₂ ↦ Sylow.ext ((Subgroup.eq_of_le_of_card_ge
    (A₀.isPGroup.le_sylow_of_normal S₁) (by rw [hc A₀, hc S₁])).symm.trans
    (Subgroup.eq_of_le_of_card_ge (A₀.isPGroup.le_sylow_of_normal S₂) (by rw [hc A₀, hc S₂])))⟩
  have hch : A₀.toSubgroup.Characteristic := Sylow.characteristic_of_subsingleton A₀
  refine ⟨A₀.toSubgroup.map H.subtype, ⟨fun _ hx g ↦ ?_⟩, Subgroup.map_subtype_le _,
    (Subgroup.card_map_of_injective H.subtype_injective).trans (hc A₀)⟩
  rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
  exact Subgroup.mem_map.mpr ⟨MulAut.conjNormal g y, (Subgroup.characteristic_iff_map_eq.mp hch
    (MulAut.conjNormal g)) ▸ Subgroup.mem_map_of_mem _ hy, MulAut.conjNormal_apply g y⟩

/-- A normal subgroup of order `a * b` (`a < b` primes) contains a normal subgroup of order `b`. -/
lemma exists_characteristic_sylow_of_normal_two_primes {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hH : Nat.card H = a * b) : ∃ R : Subgroup G, R.Normal ∧ R ≤ H ∧ Nat.card R = b :=
  let _ : Fact b.Prime := ⟨hb⟩; let ⟨R₀⟩ := (inferInstance : Nonempty (Sylow b H))
  let ⟨_, _⟩ := sylow_normal_of_card_eq_mul ha hb hab hH R₀
  exists_characteristic_of_normal_sylow_coprime hb ((Nat.coprime_primes hb ha).mpr hab.ne')
    (mul_comm a b ▸ hH) R₀

/-- A normal abelian subgroup `H` of order `a * m` (`a.Coprime m`) contains a normal subgroup of
order `a`. -/
lemma exists_characteristic_sylow_of_comm_coprime {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] [IsMulCommutative H] {a m : ℕ} (ha : a.Prime)
    (hcop : Nat.Coprime a m) (hH : Nat.card H = a * m) :
    ∃ A : Subgroup G, A.Normal ∧ A ≤ H ∧ Nat.card A = a :=
  let _ : Fact a.Prime := ⟨ha⟩; let ⟨A₀⟩ := (inferInstance : Nonempty (Sylow a H))
  let _ : A₀.toSubgroup.Normal := Subgroup.normal_of_isMulCommutative _
  exists_characteristic_of_normal_sylow_coprime ha hcop hH A₀

/-- Join of normal subgroups of distinct prime orders `a, b` is normal of order `a * b`. -/
lemma exists_normal_join_of_primes {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [A.Normal] [B.Normal] {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hab : a ≠ b) (hA : Nat.card A = a) (hB : Nat.card B = b) :
    ∃ M : Subgroup G, M.Normal ∧ Nat.card M = a * b := by
  have hm := card_sup_mul_card_inf A B
  rw [inf_eq_bot_of_coprime A B (hA ▸ hB ▸ (Nat.coprime_primes ha hb).mpr hab),
    Subgroup.card_bot, mul_one, hA, hB] at hm; exact ⟨A ⊔ B, inferInstance, hm⟩

private lemma commutator_le_of_card_eq_large_p2qr {G : Type*} [Group G] [Finite G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hcard : Nat.card G = p ^ 2 * q * r)
    {M : Subgroup G} [M.Normal]
    (hmem : Nat.card M = q * r ∨ Nat.card M = p ^ 2 * q ∨ Nat.card M = p ^ 2 * r ∨
      Nat.card M = p * q * r ∨ Nat.card M = p ^ 2 * q * r) : _root_.commutator G ≤ M := by
  rcases hmem with h | h | h | h | h
  · exact commutator_le_of_index_eq_prime_sq M hp (index_of_card_mul h (by rw [hcard]; ring))
  · exact commutator_le_of_index_eq_prime M hr (index_of_card_mul h hcard.symm)
  · exact commutator_le_of_index_eq_prime M hq (index_of_card_mul h (by rw [hcard]; ring))
  · exact commutator_le_of_index_eq_prime M hp (index_of_card_mul h (by rw [hcard]; ring))
  · exact (Subgroup.eq_top_of_card_eq M (h.trans hcard.symm)).symm ▸ le_top

/-- Any normal subgroup of index `1`, `p`, `q`, `r`, or `p^2` must contain `[G, G]`. -/
lemma ne_card_of_commutator_not_dvd {G : Type*} [Group G] [Finite G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hcard : Nat.card G = p ^ 2 * q * r)
    {d : ℕ} (hnd : ¬ Nat.card (_root_.commutator G) ∣ d)
    (hd : d = q * r ∨ d = p ^ 2 * q ∨ d = p ^ 2 * r ∨ d = p * q * r ∨ d = p ^ 2 * q * r)
    (M : Subgroup G) [M.Normal] : Nat.card M ≠ d := fun hM ↦ hnd (hM ▸
  Subgroup.card_dvd_of_le (commutator_le_of_card_eq_large_p2qr hp hq hr hcard (by simp [hM, hd])))

/-- If prime `c ∣ |[G, G]|` with `c ≠ p, a`, then `G` has no normal subgroup of order `p^2 * a`. -/
lemma no_normal_p2a_of_prime_dvd_commutator {G : Type*} [Group G] [Finite G]
    {p a b c : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hcp : c ≠ p) (hca : c ≠ a) (hcard : Nat.card G = p ^ 2 * a * b)
    (hd : c ∣ Nat.card (_root_.commutator G)) (M : Subgroup G) [M.Normal] :
    Nat.card M ≠ p ^ 2 * a := fun hM ↦ not_prime_dvd_pow_mul hc hp ha hcp hca (hd.trans
  (hM ▸ Subgroup.card_dvd_of_le (commutator_le_of_index_eq_prime M hb
    (index_of_card_mul hM hcard.symm))))

/-- If `p ∣ |[G, G]|`, then `G` has no normal subgroup of order `a * b`. -/
lemma no_normal_ab_of_prime_dvd_commutator {G : Type*} [Group G] [Finite G]
    {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime) (hpa : p ≠ a) (hpb : p ≠ b)
    (hcard : Nat.card G = p ^ 2 * a * b) (hd : p ∣ Nat.card (_root_.commutator G))
    (M : Subgroup G) [M.Normal] : Nat.card M ≠ a * b := fun hM ↦
  (hp.dvd_mul.mp (hd.trans (hM ▸ Subgroup.card_dvd_of_le (commutator_le_of_index_eq_prime_sq M hp
    (index_of_card_mul hM (by rw [hcard]; ring)))))).elim
    (fun h ↦ hpa ((Nat.prime_dvd_prime_iff_eq hp ha).mp h))
    (fun h ↦ hpb ((Nat.prime_dvd_prime_iff_eq hp hb).mp h))

/-- Membership of every normal-subgroup cardinality in a filtered sublist of `p2qrDiv p a b`. -/
lemma mem_p2qrDiv_sublist {G : Type*} [Group G] {p a b : ℕ} (hp : p.Prime)
    (ha : a.Prime) (hb : b.Prime) (hcard : Nat.card G = p ^ 2 * a * b) (l : List (Fin 12))
    (hno : ∀ i ∉ l, ∀ M : Subgroup G, M.Normal → Nat.card M ≠ p2qrDiv p a b i)
    (M : Subgroup.normalSublattice G) :
    ∃ i ∈ l, Nat.card (M : Subgroup G) = p2qrDiv p a b i := by
  have hd : ∃ i : Fin 12, Nat.card (M : Subgroup G) = p2qrDiv p a b i := by
    rcases dvd_p2qr_cases hp ha hb (hcard ▸ Subgroup.card_subgroup_dvd_card (M : Subgroup G))
      with h | h | h | h | h | h | h | h | h | h | h | h <;>
    [refine ⟨0, ?_⟩; refine ⟨1, ?_⟩; refine ⟨2, ?_⟩; refine ⟨3, ?_⟩; refine ⟨4, ?_⟩;
     refine ⟨5, ?_⟩; refine ⟨6, ?_⟩; refine ⟨7, ?_⟩; refine ⟨8, ?_⟩; refine ⟨9, ?_⟩;
     refine ⟨10, ?_⟩; refine ⟨11, ?_⟩] <;> simpa [p2qrDiv] using h
  obtain ⟨i, hc⟩ := hd
  exact if hi : i ∈ l then ⟨i, hi, hc⟩ else
    absurd hc (hno i hi M (Subgroup.mem_normalSublattice_iff.mp M.2))

/-- Pruning excluded indices from a covering sublist of `Fin n`. -/
lemma mem_sublist_of_ne {G : Type*} [Group G] {n : ℕ} {c : Fin n → ℕ} {l : List (Fin n)}
    (l' : List (Fin n))
    (hmem : ∀ M : Subgroup.normalSublattice G, ∃ i ∈ l, Nat.card (M : Subgroup G) = c i)
    (hdrop : ∀ i ∈ l, i ∉ l' → ∀ M : Subgroup G, M.Normal → Nat.card M ≠ c i)
    (M : Subgroup.normalSublattice G) : ∃ i ∈ l', Nat.card (M : Subgroup G) = c i :=
  let ⟨i, hi, hc⟩ := hmem M
  if hi' : i ∈ l' then ⟨i, hi', hc⟩ else
    absurd hc (hdrop i hi hi' M (Subgroup.mem_normalSublattice_iff.mp M.2))

/-- A non-abelian Leinster group of order `p^2 * q * r` cannot have a central Sylow `p`-subgroup. -/
lemma false_of_sylow_p_le_center {G : Type*} [Group G] {p q r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hcard : Nat.card G = p ^ 2 * q * r)
    (hL : Group.IsLeinster G) (hnc : ¬ IsMulCommutative G) (P : Sylow p G) [P.Normal]
    (hP_card : Nat.card P = p ^ 2) (hPZ : P.toSubgroup ≤ Subgroup.center G) : False := by
  have : Finite G := hL.finite; have : Fact p.Prime := ⟨hp⟩
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP_card
  have hP_idx : P.toSubgroup.index = q * r := index_of_card_mul hP_card (by rw [hcard]; ring)
  have hcop_P : Nat.Coprime (Nat.card P.toSubgroup) P.toSubgroup.index := by
    rw [hP_card, hP_idx]; exact (((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left 2).mul_right
      (((Nat.coprime_primes hp hr).mpr (by omega)).pow_left 2)
  obtain ⟨H, _, hPH_compl, ⟨e⟩⟩ := exists_normal_complement_of_le_center hPZ hcop_P
  have hH_card : Nat.card H = q * r := Nat.eq_of_mul_eq_mul_left (sq_pos_of_pos hp.pos) (by
    have hm := hPH_compl.card_mul_card; rw [hP_card, hcard] at hm; linarith only [hm])
  have hcop_PH : Nat.Coprime (Nat.card P.toSubgroup) (Nat.card H) := by rwa [hH_card, ← hP_idx]
  obtain ⟨hH_cnt, hH_sum⟩ := normalSubgroupCount_and_sum_two_primes_noncomm hq hr hqr hH_card
    fun _ ↦ hnc (isMulCommutative_of_mulEquiv e)
  have hL_eq := hL.normalSubgroupOrderSum_eq
  rw [Group.normalSubgroupOrderSum_congr e,
    Group.normalSubgroupOrderSum_prod_of_coprime hcop_PH, hcard] at hL_eq
  have : IsMulCommutative (G ⧸ H) := isMulCommutative_of_mulEquiv hPH_compl.QuotientMulEquiv
  have hcycP : IsCyclic P.toSubgroup := hPH_compl.QuotientMulEquiv.isCyclic.mp
    (Group.isCyclic_quotient_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le H)
  obtain ⟨hP_cnt, hP_sum⟩ := normalSubgroupCount_and_sum_prime_sq_of_isCyclic hp hP_card hcycP
  have hG_cnt : Group.normalSubgroupCount G = 9 := by
    rw [Group.normalSubgroupCount_congr e, Group.normalSubgroupCount_prod_of_coprime hcop_PH,
      hP_cnt, hH_cnt]
  have hG_even : Even (Nat.card G) := by
    by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
    have := Group.even_normalSubgroupCount_of_isLeinster_of_odd hL hodd
    rw [hG_cnt] at this; revert this; decide
  obtain rfl : p = 2 := hp.eq_two_or_odd.resolve_right fun hp_odd ↦ by
    have := hp.two_le; exact absurd (hcard ▸ ((Nat.odd_iff.mpr hp_odd).pow.mul
      (hq.odd_of_ne_two (by omega))).mul (hr.odd_of_ne_two (by omega)))
      (Nat.not_odd_iff_even.mpr hG_even)
  rw [hP_sum, hH_sum] at hL_eq
  have hqr_eq : q * r = 7 + 7 * r := by linarith only [hL_eq]
  by_cases hq8 : q < 8 <;> nlinarith only [hqr_eq, hq8, hr.pos, hqr]

/-- General uniqueness of normal subgroups by order in a `p^2 * q * r` group with cyclic
abelianization. -/
lemma unique_normal_of_card_eq_p2qr_gen {G : Type*} [Group G] [Finite G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcard : Nat.card G = p ^ 2 * q * r) (hcyc : IsCyclic (G ⧸ _root_.commutator G))
    (hp_u : ∀ M₁ M₂ : Subgroup G, M₁.Normal → M₂.Normal → Nat.card M₁ = p → Nat.card M₂ = p →
      M₁ = M₂)
    (hp2_u : ∀ M₁ M₂ : Subgroup G, M₁.Normal → M₂.Normal → Nat.card M₁ = p ^ 2 →
      Nat.card M₂ = p ^ 2 → M₁ = M₂)
    (hpq_u : ∀ M₁ M₂ : Subgroup G, M₁.Normal → M₂.Normal → Nat.card M₁ = p * q →
      Nat.card M₂ = p * q → M₁ = M₂)
    (hpr_u : ∀ M₁ M₂ : Subgroup G, M₁.Normal → M₂.Normal → Nat.card M₁ = p * r →
      Nat.card M₂ = p * r → M₁ = M₂)
    (M₁ M₂ : Subgroup.normalSublattice G)
    (heq : Nat.card (M₁ : Subgroup G) = Nat.card (M₂ : Subgroup G)) : M₁ = M₂ := by
  have hMn1 := Subgroup.mem_normalSublattice_iff.mp M₁.2
  have hMn2 := Subgroup.mem_normalSublattice_iff.mp M₂.2
  have hq2 : ¬ q ^ 2 ∣ Nat.card G := hcard ▸ not_prime_sq_dvd_p2qr hp hq hr hpq hqr
  have hr2 : ¬ r ^ 2 ∣ Nat.card G := by
    rw [hcard, mul_right_comm]; exact not_prime_sq_dvd_p2qr hp hr hq hpr hqr.symm
  rcases dvd_p2qr_cases hp hq hr (hcard ▸ Subgroup.card_subgroup_dvd_card (M₁ : Subgroup G)) with
    h | h | h | h | h | h | h | h | h | h | h | h
  · exact Subtype.ext (((M₁ : Subgroup G).eq_bot_iff_card.mpr h).trans
      ((M₂ : Subgroup G).eq_bot_iff_card.mpr (heq.symm.trans h)).symm)
  · exact Subtype.ext (hp_u _ _ hMn1 hMn2 h (heq.symm.trans h))
  · exact Subtype.ext (unique_normal_of_card_eq_prime_of_not_sq_dvd hq hq2 h (heq.symm.trans h))
  · exact Subtype.ext (unique_normal_of_card_eq_prime_of_not_sq_dvd hr hr2 h (heq.symm.trans h))
  · exact Subtype.ext (hp2_u _ _ hMn1 hMn2 h (heq.symm.trans h))
  · exact Subtype.ext (hpq_u _ _ hMn1 hMn2 h (heq.symm.trans h))
  · exact Subtype.ext (hpr_u _ _ hMn1 hMn2 h (heq.symm.trans h))
  all_goals exact eq_of_commutator_le_of_card_eq hcyc (commutator_le_of_card_eq_large_p2qr hp
    hq hr hcard (by tauto)) (commutator_le_of_card_eq_large_p2qr hp hq hr hcard
      (by rw [← heq]; tauto)) heq

/-- Uniqueness of normal subgroups by order when no normal subgroup has order `p^2`. -/
lemma unique_normal_of_card_eq_p2qr {G : Type*} [Group G] [Finite G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcard : Nat.card G = p ^ 2 * q * r) (hcyc : IsCyclic (G ⧸ _root_.commutator G))
    (hno_p2 : ∀ M : Subgroup G, M.Normal → Nat.card M ≠ p ^ 2)
    (hpq_u : ∀ M₁ M₂ : Subgroup G, M₁.Normal → M₂.Normal → Nat.card M₁ = p * q →
      Nat.card M₂ = p * q → M₁ = M₂)
    (hpr_u : ∀ M₁ M₂ : Subgroup G, M₁.Normal → M₂.Normal → Nat.card M₁ = p * r →
      Nat.card M₂ = p * r → M₁ = M₂)
    (M₁ M₂ : Subgroup.normalSublattice G)
    (heq : Nat.card (M₁ : Subgroup G) = Nat.card (M₂ : Subgroup G)) : M₁ = M₂ :=
  unique_normal_of_card_eq_p2qr_gen hp hq hr hpq hpr hqr hcard hcyc
    (fun _ _ _ _ h1 h2 ↦ unique_normal_of_card_eq_prime hp hno_p2 h1 h2)
    (fun M _ hMn _ h _ ↦ absurd h (hno_p2 M hMn)) hpq_u hpr_u M₁ M₂ heq

/-- Contradiction against `7 < τ(G)` when all normal subgroup orders lie in a `≤ 7`-element
sublist of an exhaustive list `l₀`. -/
lemma p2qr_false_le7 {G : Type*} [Group G] [Finite G]
    (htau : 7 < Group.normalSubgroupCount G) {n : ℕ} {c : Fin n → ℕ} (hc : Function.Injective c)
    {l₀ : List (Fin n)} (hmem : ∀ M : Subgroup.normalSublattice G,
      ∃ i ∈ l₀, Nat.card (M : Subgroup G) = c i)
    (hinj : ∀ N₁ N₂ : Subgroup.normalSublattice G,
      Nat.card (N₁ : Subgroup G) = Nat.card (N₂ : Subgroup G) → N₁ = N₂)
    (l : List (Fin n)) (hl : l.Nodup) (hlen : l.length ≤ 7)
    (hdrop : ∀ i ∈ l₀, i ∉ l → ∀ M : Subgroup G, M.Normal → Nat.card M ≠ c i) : False :=
  absurd
    (normalSubgroupCount_and_sum_le_of_list c hc l hl (mem_sublist_of_ne l hmem hdrop) hinj).1
    (by omega)

/-- Contradiction against `7 < τ(G)` when all normal subgroup orders lie in a `≤ 7`-element
sublist of `p2qrDiv p a b`. -/
lemma p2qr_false_of_mem_le7 {G : Type*} [Group G] {p a b : ℕ} (hp : p.Prime)
    (ha : a.Prime) (hb : b.Prime) (hinj : Function.Injective (p2qrDiv p a b))
    (hcard : Nat.card G = p ^ 2 * a * b) (hL : Group.IsLeinster G)
    (htau : 7 < Group.normalSubgroupCount G)
    (huniq : ∀ N₁ N₂ : Subgroup.normalSublattice G,
      Nat.card (N₁ : Subgroup G) = Nat.card (N₂ : Subgroup G) → N₁ = N₂)
    (l : List (Fin 12)) (hl : l.Nodup) (hlen : l.length ≤ 7)
    (hno : ∀ i ∉ l, ∀ M : Subgroup G, M.Normal → Nat.card M ≠ p2qrDiv p a b i) : False :=
  let _ := hL.finite
  absurd (normalSubgroupCount_and_sum_le_of_list (p2qrDiv p a b) hinj l hl
    (mem_p2qrDiv_sublist hp ha hb hcard l hno) huniq).1 (by omega)

/-- Exact formula `(l.map (p2qrDiv p a b)).sum = 2 * (p^2 * a * b)` when `l` realizes all normal
subgroups of `G`. -/
lemma p2qr_sum_eq {G : Type*} [Group G] {p a b : ℕ} (hL : Group.IsLeinster G)
    (hcard : Nat.card G = p ^ 2 * a * b) (hinj : Function.Injective (p2qrDiv p a b))
    (l : List (Fin 12)) (hl : l.Nodup)
    (himg : ∀ N : Subgroup.normalSublattice G,
      ∃ i ∈ l, Nat.card (N : Subgroup G) = p2qrDiv p a b i)
    (huniq : ∀ N₁ N₂ : Subgroup.normalSublattice G,
      Nat.card (N₁ : Subgroup G) = Nat.card (N₂ : Subgroup G) → N₁ = N₂)
    (hle : l.length ≤ Group.normalSubgroupCount G) :
    (l.map (p2qrDiv p a b)).sum = 2 * (p ^ 2 * a * b) :=
  let _ := hL.finite
  let hs := (normalSubgroupCount_and_sum_le_of_list (p2qrDiv p a b) hinj l hl himg huniq).2.2 hle
  by linarith only [hs, hL.normalSubgroupOrderSum_eq, hcard]

end P2QRStructure

end Papers.arxiv_1911_04829

end
