module

public import PaperLib.GroupTheory.Finite.LeinsterGroup
public import PaperLib.GroupTheory.Finite.LeinsterNormalBound
public import PaperLib.GroupTheory.Finite.LeinsterPrimePower
public import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
public import PaperLib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Divisors

/-!
# Section 1: Introduction and Preliminary Results (`arXiv:1911.04829`)

Formalization of Section 1 and the introductory examples of Section 2 of Sekhar Jyoti Baishya,
"On Leinster groups of order $pqrs$" (`arXiv:1911.04829v1`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_1911_04829.thm_aqt`: Theorem 1.1 (Leinster Theorem 4.1):
  every abelian quotient of a finite group with $\sigma(G) \le 2|G|$ is cyclic.
* `Papers.arxiv_1911_04829.thm_alg`, `Papers.arxiv_1911_04829.thm_alg_zmod`:
  Theorem 1.2: classification of abelian Leinster groups as cyclic groups of perfect order.
* `Papers.arxiv_1911_04829.thm_mul`: Theorem 1.3: coprime multiplicativity of $\tau$ and $\sigma$.
* `Papers.arxiv_1911_04829.thm_sjb`: Theorem 1.4: Baishya's normal-subgroup lower bound
  $\tau(G) > 7$ for Leinster groups of order $pqrs$ not isomorphic to $C_7 \rtimes C_8$.
* `Papers.arxiv_1911_04829.thm_zumud1`, `Papers.arxiv_1911_04829.zumud1_counterexample`:
  Theorem 1.5 (repaired Berkovich--Zhmud Lemma 4) requiring non-abelianity, together with
  its abelian counterexample $\mathbb{Z}/4\mathbb{Z}$.
* `Papers.arxiv_1911_04829.thm_sqfree`: Theorem 1.6: Ganev's / Burnside's normal $p$-complement
  theorem for a cyclic Sylow subgroup of the smallest prime divisor.
* `Papers.arxiv_1911_04829.rem_125_odd_normalSubgroups`,
  `Papers.arxiv_1911_04829.rem_125_odd_order`: Remark 2.1: parity of odd-order normal subgroups
  and of $\tau(G)$ for odd-order Leinster groups.
* `Papers.arxiv_1911_04829.card_quaternion20_prod_c19`,
  `Papers.arxiv_1911_04829.isLeinster_quaternion20_prod_c19`,
  `Papers.arxiv_1911_04829.card_quaternion28_prod_c13`,
  `Papers.arxiv_1911_04829.isLeinster_quaternion28_prod_c13`: verification that
  $Q_{20} \times C_{19}$ and $Q_{28} \times C_{13}$ are Leinster groups.

## Formalization notes

* In `thm_zumud1` (Theorem 1.5), the source omits the hypothesis that $G$ is non-abelian;
  `zumud1_counterexample` shows that $\mathbb{Z}/4\mathbb{Z}$ with the index-$2$ abelian normal
  subgroup $\langle 2 \rangle$ violates $|G| = p |G'| |Z(G)|$.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1911_04829

section PreliminaryTheorems

/-- **Theorem 1.1** (Leinster Theorem 4.1): if $G$ is a finite group with
$\sigma(G) \le 2|G|$, then any abelian quotient $G / N$ is cyclic. -/
theorem thm_aqt {G : Type*} [Group G] [Finite G]
    (hsum : Group.normalSubgroupOrderSum G ≤ 2 * Nat.card G)
    (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)] :
    IsCyclic (G ⧸ N) :=
  Group.isCyclic_quotient_of_normalSubgroupOrderSum_le hsum N

/-- **Theorem 1.2** (Leinster Corollary 4.2): a finite abelian group $G$ is a
Leinster group if and only if $G$ is cyclic and $|G|$ is a perfect number. -/
theorem thm_alg {G : Type*} [Group G] [Finite G] [IsMulCommutative G] :
    Group.IsLeinster G ↔ IsCyclic G ∧ Nat.Perfect (Nat.card G) :=
  Group.isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative

/-- **Theorem 1.2** (cyclic-model form): a finite abelian group $G$ is a Leinster
group if and only if $G \cong C_n$ for some perfect number $n > 0$. -/
theorem thm_alg_zmod {G : Type*} [Group G] [Finite G] [IsMulCommutative G] :
    Group.IsLeinster G ↔
      ∃ n : ℕ, 0 < n ∧ Nat.Perfect n ∧ Nonempty (G ≃* Multiplicative (ZMod n)) := by
  rw [thm_alg]
  constructor
  · rintro ⟨hcyc, hperf⟩
    refine ⟨Nat.card G, Nat.card_pos, hperf, ⟨(zmodCyclicMulEquiv hcyc).symm⟩⟩
  · rintro ⟨n, hn, hperf, ⟨e⟩⟩
    have : NeZero n := ⟨hn.ne'⟩
    have hcyc : IsCyclic G := by
      rw [e.isCyclic]
      infer_instance
    have hcard : Nat.card G = n := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card]
    exact ⟨hcyc, hcard ▸ hperf⟩

/-- **Theorem 1.3** (Leinster Proposition 3.1 and Corollary 3.2): for finite groups
$G_1, G_2$ of coprime orders, $\tau(G_1 \times G_2) = \tau(G_1)\tau(G_2)$ and
$\sigma(G_1 \times G_2) = \sigma(G_1)\sigma(G_2)$. -/
theorem thm_mul {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hcop : (Nat.card G₁).Coprime (Nat.card G₂)) :
    Group.normalSubgroupCount (G₁ × G₂) =
        Group.normalSubgroupCount G₁ * Group.normalSubgroupCount G₂ ∧
      Group.normalSubgroupOrderSum (G₁ × G₂) =
        Group.normalSubgroupOrderSum G₁ * Group.normalSubgroupOrderSum G₂ :=
  ⟨Group.normalSubgroupCount_prod_of_coprime hcop,
   Group.normalSubgroupOrderSum_prod_of_coprime hcop⟩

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

private lemma four_primes_partition {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) :
    (∃ p, p.Prime ∧ a * b * c * d = p ^ 4) ∨
    (∃ p q, p.Prime ∧ q.Prime ∧ a * b * c * d = p ^ 3 * q) ∨
    (∃ p q, p.Prime ∧ q.Prime ∧ a * b * c * d = p ^ 2 * q ^ 2) ∨
    (∃ p q r, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      a * b * c * d = p ^ 2 * q * r) ∨
    (∃ p q r s, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p < q ∧ q < r ∧ r < s ∧
      a * b * c * d = p * q * r * s) := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, hxy, hyz, hzw, h_eq⟩ := sort4_mul ha hb hc hd
  rcases eq_or_lt_of_le hxy with rfl | hxy'
  · rcases eq_or_lt_of_le hyz with rfl | hyz'
    · rcases eq_or_lt_of_le hzw with rfl | hzw'
      · exact Or.inl ⟨x, hx, by rw [← h_eq]; ring⟩
      · exact Or.inr (Or.inl ⟨x, w, hx, hw, by rw [← h_eq]; ring⟩)
    · rcases eq_or_lt_of_le hzw with rfl | hzw'
      · exact Or.inr (Or.inr (Or.inl ⟨x, z, hx, hz, by rw [← h_eq]; ring⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨x, z, w, hx, hz, hw, by omega, by omega, by omega, by rw [← h_eq]; ring⟩)))
  · rcases eq_or_lt_of_le hyz with rfl | hyz'
    · rcases eq_or_lt_of_le hzw with rfl | hzw'
      · exact Or.inr (Or.inl ⟨y, x, hy, hx, by rw [← h_eq]; ring⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨y, x, w, hy, hx, hw, by omega, by omega, by omega, by rw [← h_eq]; ring⟩)))
    · rcases eq_or_lt_of_le hzw with rfl | hzw'
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨z, x, y, hz, hx, hy, by omega, by omega, by omega, by rw [← h_eq]; ring⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨x, y, z, w, hx, hy, hz, hw, hxy', hyz', hzw', h_eq.symm⟩)))

/-- **Theorem 1.4** (Baishya 2014): if $G \not\cong C_7 \rtimes C_8$ is a Leinster
group of order $pqrs$ with primes $p, q, r, s$ (not necessarily distinct), then $\tau(G) > 7$. -/
theorem thm_sjb {G : Type*} [Group G] {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hcard : Nat.card G = p * q * r * s) (hL : Group.IsLeinster G)
    (hne : IsEmpty (G ≃* Group.leinsterFiftySix)) :
    7 < Group.normalSubgroupCount G := by
  rcases four_primes_partition hp hq hr hs with
    ⟨a, ha, h⟩ | ⟨a, b, ha, hb, h⟩ | ⟨a, b, ha, hb, h⟩ |
    ⟨a, b, c, ha, hb, hc, hab, hac, hbc, h⟩ |
    ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd, h⟩
  · exact (Group.not_isLeinster_of_card_eq_prime_pow ha (hcard.trans h) hL).elim
  · obtain ⟨e⟩ := Group.isMulEquiv_leinsterFiftySix_of_isLeinster_of_card_eq_prime_cube_mul_prime
      ha hb (hcard.trans h) hL
    exact (hne.false e).elim
  · exact (Group.not_isLeinster_of_card_eq_prime_sq_mul_prime_sq ha hb (hcard.trans h) hL).elim
  · exact Group.seven_lt_normalSubgroupCount_of_isLeinster_of_card_eq_prime_sq_mul_prime_mul_prime
      ha hb hc hab hac hbc (hcard.trans h) hL
  · exact Group.seven_lt_normalSubgroupCount_of_isLeinster_of_card_eq_four_distinct_primes
      ha hb hc hd hab hbc hcd (hcard.trans h) hL

/-- **Theorem 1.5** (Berkovich--Zhmud Lemma 4, repaired): if a non-abelian group
$G$ (in particular any non-abelian finite group) has an abelian normal subgroup $A$ of prime
index $p$, then $|G| = p |G'| |Z(G)|$. -/
theorem thm_zumud1 {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hnc : ¬ IsMulCommutative G) {A : Subgroup G} [A.Normal] [IsMulCommutative A]
    (hidx : A.index = p) :
    Nat.card G = p * Nat.card (commutator G) * Nat.card (Subgroup.center G) :=
  Group.card_eq_prime_mul_card_commutator_mul_card_center hp hnc hidx

/-- Counterexample showing that non-abelianity in `thm_zumud1` (Theorem 1.5) is essential:
in $G = \mathbb{Z}/4\mathbb{Z}$, the abelian normal subgroup $A = \langle 2 \rangle$ has prime
index $2$, yet $|G| = 4 \ne 2 \cdot |G'| \cdot |Z(G)| = 8$. -/
theorem zumud1_counterexample :
    let G := Multiplicative (ZMod 4)
    let A : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    A.Normal ∧ IsMulCommutative A ∧ A.index = 2 ∧
      Nat.card G ≠ 2 * Nat.card (commutator G) * Nat.card (Subgroup.center G) :=
  Group.not_card_eq_prime_mul_card_commutator_mul_card_center_zmod_four

/-- **Theorem 1.6** (Ganev Theorem 15 / Burnside normal $p$-complement): if $p$ is
the smallest prime divisor of $|G|$ and a Sylow $p$-subgroup $Q$ of $G$ is cyclic, then $Q$ has
a normal complement in $G$. -/
theorem thm_sqfree {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : (Nat.card G).minFac = p) (Q : Sylow p G) (hcyc : IsCyclic Q) :
    ∃ N : Subgroup G, N.Normal ∧ N.IsComplement' Q :=
  Group.exists_normal_complement_of_isCyclic_sylow_minFac hp Q hcyc

end PreliminaryTheorems

section Section2Intro

/-- **Remark 2.1** (part 1): in any Leinster group $G$, the number of normal
subgroups of odd order is even. -/
theorem rem_125_odd_normalSubgroups {G : Type*} [Group G] (hL : Group.IsLeinster G) :
    Even (Nat.card {N : Subgroup.normalSublattice G // Odd (Nat.card (N : Subgroup G))}) :=
  Group.even_card_odd_normalSubgroups_of_isLeinster hL

/-- **Remark 2.1** (part 2): for any odd-order Leinster group $G$, $\tau(G)$ is
even. -/
theorem rem_125_odd_order {G : Type*} [Group G] (hL : Group.IsLeinster G)
    (hodd : Odd (Nat.card G)) : Even (Group.normalSubgroupCount G) :=
  Group.even_normalSubgroupCount_of_isLeinster_of_odd hL hodd

private lemma normalSubgroupOrderSum_of_card_prime {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p) :
    Group.normalSubgroupOrderSum G = 1 + p := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  have : Finite (Subgroup.normalSublattice G) :=
    Finite.of_injective (fun N : Subgroup.normalSublattice G ↦ ((N : Subgroup G) : Set G))
      fun _ _ h ↦ Subtype.ext (SetLike.coe_injective h)
  let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
  have huniv : (Finset.univ : Finset (Subgroup.normalSublattice G)) = {⊥, ⊤} := by
    ext N
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hdvd : Nat.card (N : Subgroup G) ∣ p :=
      hcard ▸ Subgroup.card_subgroup_dvd_card (N : Subgroup G)
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · left
      exact Subtype.ext (Subgroup.card_eq_one.mp h1)
    · right
      exact Subtype.ext (Subgroup.eq_top_of_card_eq _ (hp'.trans hcard.symm))
  have hne : (⊥ : Subgroup.normalSublattice G) ≠ ⊤ := fun h ↦ by
    have h1 : Nat.card (⊥ : Subgroup G) = Nat.card (⊤ : Subgroup G) :=
      congrArg (fun N : Subgroup.normalSublattice G ↦ Nat.card (N : Subgroup G)) h
    rw [Subgroup.card_bot, Subgroup.card_top, hcard] at h1
    exact hp.ne_one h1.symm
  rw [Group.normalSubgroupOrderSum_eq_sum, huniv,
    Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  change Nat.card (⊥ : Subgroup G) + Nat.card (⊤ : Subgroup G) = 1 + p
  rw [Subgroup.card_bot, Subgroup.card_top, hcard]

private lemma isLeinster_quaternion_prod_zmod {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p.Prime) (hcop : (4 * q).Coprime p) (heq : (3 + 7 * q) * (1 + p) = 2 * (4 * q * p)) :
    Group.IsLeinster (QuaternionGroup q × Multiplicative (ZMod p)) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfinQ : Finite (QuaternionGroup q) := Nat.finite_of_card_ne_zero <| by
    rw [QuaternionGroup.nat_card]
    exact Nat.mul_ne_zero (by decide) hq.ne_zero
  have hcardQ : Nat.card (QuaternionGroup q) = 4 * q := QuaternionGroup.nat_card q
  have hcardC : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hsumQ : Group.normalSubgroupOrderSum (QuaternionGroup q) = 3 + 7 * q :=
    QuaternionGroup.normalSubgroupOrderSum_of_prime_odd hq hq2
  have hsumC : Group.normalSubgroupOrderSum (Multiplicative (ZMod p)) = 1 + p :=
    normalSubgroupOrderSum_of_card_prime hp hcardC
  have hcop' : (Nat.card (QuaternionGroup q)).Coprime (Nat.card (Multiplicative (ZMod p))) := by
    rw [hcardQ, hcardC]
    exact hcop
  rw [Group.isLeinster_iff, Group.normalSubgroupOrderSum_prod_of_coprime hcop',
    hsumQ, hsumC, Nat.card_prod, hcardQ, hcardC]
  exact heq

/-- The group $Q_{20} \times C_{19}$ has order $2^2 \cdot 5 \cdot 19 = 380$. -/
theorem card_quaternion20_prod_c19 :
    Nat.card (QuaternionGroup 5 × Multiplicative (ZMod 19)) = 2 ^ 2 * 5 * 19 := by
  rw [Nat.card_prod, QuaternionGroup.nat_card, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]
  norm_num

/-- The group $Q_{20} \times C_{19}$ is a Leinster group. -/
theorem isLeinster_quaternion20_prod_c19 :
    Group.IsLeinster (QuaternionGroup 5 × Multiplicative (ZMod 19)) :=
  isLeinster_quaternion_prod_zmod (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The group $Q_{28} \times C_{13}$ has order $2^2 \cdot 7 \cdot 13 = 364$. -/
theorem card_quaternion28_prod_c13 :
    Nat.card (QuaternionGroup 7 × Multiplicative (ZMod 13)) = 2 ^ 2 * 7 * 13 := by
  rw [Nat.card_prod, QuaternionGroup.nat_card, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]
  norm_num

/-- The group $Q_{28} \times C_{13}$ is a Leinster group. -/
theorem isLeinster_quaternion28_prod_c13 :
    Group.IsLeinster (QuaternionGroup 7 × Multiplicative (ZMod 13)) :=
  isLeinster_quaternion_prod_zmod (by decide) (by decide) (by decide) (by decide) (by decide)

end Section2Intro

end Papers.arxiv_1911_04829

end
