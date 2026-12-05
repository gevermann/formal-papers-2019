module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthé van der Lee, "Elementary Proof of a
   Theorem of Hawkes, Isaacs and Özaydın", arXiv:1907.00513, https://arxiv.org/abs/1907.00513.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_00513.ArithmeticMod
public import Papers.arxiv_1907_00513.ExactStabilizers

/-!
# The Hawkes–Isaacs–Özaydın Theorem, Sylow's Theorem, and Frobenius's Theorem

This module formalizes the intermediate congruence chain, the Hawkes–Isaacs–Özaydın theorem on the
subgroup-lattice Möbius function $\mu_G(H, K)$ of a finite group $G$, the fixed-order slice
congruence, the prime-step subgroup-counting congruence and elementary inductive proof of Sylow's
theorem, and Frobenius's element-order divisibility theorem from Matthé van der Lee, *Elementary
Proof of a Theorem of Hawkes, Isaacs and Özaydın* (`arXiv:1907.00513`,
`main.tex`, Section 5 lines 346–384 and Section 6 lines 387–407).

## Main declarations

* **Intermediate divisor-sum congruences and the Hawkes–Isaacs–Özaydın theorem**:
  - `Papers.arxiv_1907_00513.dvd_sum_superConjSet_subgroupMu_mul_wielandtBinom`,
    `Papers.arxiv_1907_00513.dvd_sum_divisors_superConjSet_subgroupMu_mul_wielandtBinom`,
    `Papers.arxiv_1907_00513.dvd_sum_divisors_conjClass_subgroupMu_mul_wielandtBinom`,
    `Papers.arxiv_1907_00513.dvd_sum_divisors_conjClass_subgroupMu`: congruence chain eliminating
    the Wielandt binomial weights via arithmetic-function inversion.
  - `Papers.arxiv_1907_00513.dvd_sum_subgroupConjClassFinset_subgroupMu`,
    `Papers.arxiv_1907_00513.sum_subgroupConjClassFinset_subgroupMu_modEq_zero`,
    `Papers.arxiv_1907_00513.dvd_finsum_subgroupConjClass_subgroupMu` (Theorem 5.1):
    the Hawkes–Isaacs–Özaydın theorem.
  - `Papers.arxiv_1907_00513.dvd_sum_conjClosed_of_conjClass`,
    `Papers.arxiv_1907_00513.dvd_sum_conjClosed_subgroupMu`,
    `Papers.arxiv_1907_00513.dvd_sum_filter_natCard_eq_subgroupMu`,
    `Papers.arxiv_1907_00513.sum_filter_natCard_eq_subgroupMu_modEq_zero` (Equation (5)):
    conjugation-closed family extension and fixed-order slice congruence.
* **Subgroup-order counts $\psi_G(n)$, Sylow's theorem, and Frobenius's theorem**:
  - `Papers.arxiv_1907_00513.subgroupOrderCount`,
    `Papers.arxiv_1907_00513.covBy_of_le_of_relIndex_prime`,
    `Papers.arxiv_1907_00513.subgroupOrderCount_sub_prime_relIndex_modEq_zero`,
    `Papers.arxiv_1907_00513.natCard_prime_relIndex_pairs_eq_sum_subgroupOrderCount`,
    `Papers.arxiv_1907_00513.subgroupOrderCount_div_prime_modEq` (Equation (6)).
  - `Papers.arxiv_1907_00513.subgroupOrderCount_pow_prime_modEq_one`,
    `Papers.arxiv_1907_00513.subgroupOrderCount_pow_prime_pos`,
    `Papers.arxiv_1907_00513.exists_subgroup_natCard_eq_pow_prime`: Sylow congruence
    $\psi_G(p^k) \equiv 1 \pmod{p}$ and subgroup existence.
  - `Papers.arxiv_1907_00513.dvd_sum_divisors_elementOrderCount`,
    `Papers.arxiv_1907_00513.sum_divisors_elementOrderCount_modEq_zero`,
    `Papers.arxiv_1907_00513.natCard_pow_eq_one_eq_sum_divisors_elementOrderCount`,
    `Papers.arxiv_1907_00513.dvd_natCard_pow_eq_one`: Frobenius's theorem $t \mid \sum_{d \mid t}
    \chi_G(d)$ and $t \mid |\{g \in G \mid g^t = 1\}|$.

## Source correspondence

All references are to `main.tex`:
* **Section 5 (lines 346–370)**:
  `dvd_sum_superConjSet_subgroupMu_mul_wielandtBinom` (line 349),
  `dvd_sum_divisors_superConjSet_subgroupMu_mul_wielandtBinom` (line 355),
  `dvd_sum_divisors_conjClass_subgroupMu_mul_wielandtBinom` (line 361),
  `dvd_sum_divisors_conjClass_subgroupMu` (line 367), and their `[ZMOD d]` forms.
* **Theorem 5.1 (lines 372–377) and Equation (5) (lines 379–383)**:
  `dvd_sum_subgroupConjClassFinset_subgroupMu`,
  `sum_subgroupConjClassFinset_subgroupMu_modEq_zero`, `dvd_finsum_subgroupConjClass_subgroupMu`,
  `dvd_sum_filter_natCard_eq_subgroupMu`, `sum_filter_natCard_eq_subgroupMu_modEq_zero`.
* **Section 6 (lines 387–407)**: `subgroupOrderCount`,
  `covBy_of_le_of_relIndex_prime`, `subgroupOrderCount_sub_prime_relIndex_modEq_zero` (line 394),
  `subgroupOrderCount_div_prime_modEq` (Equation (6), line 400),
  `subgroupOrderCount_pow_prime_modEq_one` (lines 403–404),
  `subgroupOrderCount_pow_prime_pos`, `exists_subgroup_natCard_eq_pow_prime`,
  `dvd_sum_divisors_elementOrderCount` (line 406), `sum_divisors_elementOrderCount_modEq_zero`
  (line 406), `dvd_natCard_pow_eq_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1907_00513

open scoped Pointwise SubgroupOrder

private lemma relIndex_mul_natCard_of_le {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K) :
    H.relIndex K * Nat.card H = Nat.card K := by
  simpa [inf_of_le_left hHK] using H.relIndex_mul_card (K := K)

private lemma natCard_map_of_injective {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (hf : Function.Injective f) (H : Subgroup G) :
    Nat.card ↥(H.map f) = Nat.card H :=
  Nat.card_congr (H.equivMapOfInjective f hf).symm.toEquiv

/-! ### 1. Intermediate Divisor-Sum Congruences and the Hawkes–Isaacs–Özaydın Theorem -/

section HawkesIsaacsOzaydinTheorem

/-- First intermediate congruence over $\mathcal{F}$: if $|G| = t \cdot m$ ($m, t > 0$) and
$d \mid t$, then $(d : \mathbb{Z})$ divides
$\sum_{H \in \mathcal{F},\, |H| = t / d} \sum_{H \le K \le G,\, |K| \mid t}
\mu_G(H, K) \, b_m(t / |K|)$. -/
theorem dvd_sum_superConjSet_subgroupMu_mul_wielandtBinom {G : Type*} [Group G] [Finite G]
    {m t d : ℕ} (hm : 0 < m) (ht : 0 < t) (hG : Nat.card G = t * m) (F : Subgroup G)
    (hd : d ∣ t) :
    (d : ℤ) ∣ ∑ H ∈ (subgroupFinset G).filter (fun H : Subgroup G ↦
        H ∈ superConjSet F ∧ Nat.card H = t / d),
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ t),
        subgroupMu G H K * (wielandtBinom m (t / Nat.card K) : ℤ) := by
  let ℰ := (subgroupFinset G).filter (fun H : Subgroup G ↦ H ∈ superConjSet F ∧ Nat.card H = t / d)
  have hord : ∀ H ∈ ℰ, Nat.card H = t / d := fun H hH ↦ (Finset.mem_filter.mp hH).2.2
  have hconj : ∀ H ∈ ℰ, ∀ g : G, MulAut.conj g • H ∈ ℰ := fun H hH g ↦ by
    obtain ⟨_, hHF, hHcard⟩ := Finset.mem_filter.mp hH
    exact Finset.mem_filter.mpr ⟨mem_subgroupFinset _, conj_smul_mem_superConjSet hHF g,
      by rw [natCard_conj_smul, hHcard]⟩
  have hdvd_int : ((d : ℤ) * (m : ℤ)) ∣ ∑ H ∈ ℰ, (exactStabilizerCard G t H : ℤ) := by
    rw [← Nat.cast_mul, ← Nat.cast_sum]
    exact Int.ofNat_dvd.mpr (dvd_sum_exactStabilizerCard hm ht hG hd ℰ hord hconj)
  have hsum_eq : ∑ H ∈ ℰ, (exactStabilizerCard G t H : ℤ) =
      (m : ℤ) * ∑ H ∈ ℰ, ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ t),
        subgroupMu G H K * (wielandtBinom m (t / Nat.card K) : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun H hH ↦ ?_
    obtain ⟨_, hHF, hHcard⟩ := Finset.mem_filter.mp hH
    exact exactStabilizerCard_eq_mul_sum_subgroupMu_mul_wielandtBinom hm ht hG hHF
      (hHcard ▸ Nat.div_dvd_of_dvd hd)
  rw [hsum_eq, mul_comm (d : ℤ) (m : ℤ)] at hdvd_int
  exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hm.ne')).mp hdvd_int

/-- Modular congruence form of `dvd_sum_superConjSet_subgroupMu_mul_wielandtBinom`. -/
theorem sum_superConjSet_subgroupMu_mul_wielandtBinom_modEq_zero {G : Type*} [Group G] [Finite G]
    {m t d : ℕ} (hm : 0 < m) (ht : 0 < t) (hG : Nat.card G = t * m) (F : Subgroup G)
    (hd : d ∣ t) :
    (∑ H ∈ (subgroupFinset G).filter (fun H : Subgroup G ↦
        H ∈ superConjSet F ∧ Nat.card H = t / d),
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ t),
        subgroupMu G H K * (wielandtBinom m (t / Nat.card K) : ℤ)) ≡ 0 [ZMOD (d : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (dvd_sum_superConjSet_subgroupMu_mul_wielandtBinom hm ht hG F hd)

/-- Second intermediate congruence collecting overgroups by equal relative index $[K : H] = k$:
for $t \mid |G|$ and $d \mid t$, $(d : \mathbb{Z})$ divides
$\sum_{k \mid d} (\sum_{H \in \mathcal{F},\, |H| = t / d} \sum_{H \le K \le G,\, [K : H] = k}
\mu_G(H, K)) b_{|G| / t}(d / k)$. -/
theorem dvd_sum_divisors_superConjSet_subgroupMu_mul_wielandtBinom {G : Type*} [Group G] [Finite G]
    {t d : ℕ} (ht_dvd : t ∣ Nat.card G) (F : Subgroup G) (hd : d ∣ t) :
    (d : ℤ) ∣ ∑ k ∈ d.divisors,
      (∑ H ∈ (subgroupFinset G).filter (fun H : Subgroup G ↦
          H ∈ superConjSet F ∧ Nat.card H = t / d),
        ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = k), subgroupMu G H K) *
          (wielandtBinom (Nat.card G / t) (d / k) : ℤ) := by
  have ht : 0 < t := Nat.pos_of_dvd_of_pos ht_dvd Nat.card_pos
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd ht
  let m := Nat.card G / t
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd Nat.card_pos ht_dvd) ht
  have hdvd1 := dvd_sum_superConjSet_subgroupMu_mul_wielandtBinom hm ht
    (Nat.mul_div_cancel' ht_dvd).symm F hd
  let ℰ := (subgroupFinset G).filter (fun H : Subgroup G ↦ H ∈ superConjSet F ∧ Nat.card H = t / d)
  suffices heq : (∑ H ∈ ℰ, ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ t),
      subgroupMu G H K * (wielandtBinom m (t / Nat.card K) : ℤ)) =
      ∑ k ∈ d.divisors, (∑ H ∈ ℰ, ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = k),
        subgroupMu G H K) * (wielandtBinom m (d / k) : ℤ) by rwa [← heq]
  have hperH : ∀ H ∈ ℰ,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ t),
        subgroupMu G H K * (wielandtBinom m (t / Nat.card K) : ℤ) =
      ∑ k ∈ d.divisors, (∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = k),
        subgroupMu G H K) * (wielandtBinom m (d / k) : ℤ) := by
    intro H hH
    have ht_eq : t = Nat.card H * d := by rw [(Finset.mem_filter.mp hH).2.2, Nat.div_mul_cancel hd]
    have hfilt : (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ t) =
        (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∈ d.divisors) := by
      ext K; simp only [Finset.mem_filter, Nat.mem_divisors, hd_pos.ne', ne_eq, not_false_eq_true,
        and_true]
      refine and_congr_right fun hK ↦ ?_
      rw [← relIndex_mul_natCard_of_le (Finset.mem_Icc.mp hK).1, mul_comm, ht_eq,
        mul_dvd_mul_iff_left (Nat.card_pos (α := H)).ne']
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (t := d.divisors) (g := fun K ↦ H.relIndex K)
      (fun K hK ↦ (Finset.mem_filter.mp hK).2)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_dvd : k ∣ d := Nat.dvd_of_mem_divisors hk
    have hsubfilt : ((Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∈ d.divisors)).filter
        (fun K ↦ H.relIndex K = k) = (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = k) := by
      ext K; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hk⟩, h2⟩⟩
    rw [hsubfilt, Finset.sum_mul]; refine Finset.sum_congr rfl fun K hK ↦ ?_
    obtain ⟨hKIcc, hKrel⟩ := Finset.mem_filter.mp hK
    have ht_prod : t = Nat.card K * (d / k) := by
      calc
        t = Nat.card H * (k * (d / k)) := by rw [ht_eq, Nat.mul_div_cancel' hk_dvd]
        _ = Nat.card K * (d / k) := by
          rw [← mul_assoc, ← hKrel, mul_comm (Nat.card H),
            relIndex_mul_natCard_of_le (Finset.mem_Icc.mp hKIcc).1]
    rw [ht_prod, Nat.mul_div_cancel_left _ Nat.card_pos]
  rw [Finset.sum_congr rfl hperH, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Modular congruence form of `dvd_sum_divisors_superConjSet_subgroupMu_mul_wielandtBinom`. -/
theorem sum_divisors_superConjSet_wielandtBinom_modEq_zero {G : Type*} [Group G] [Finite G]
    {t d : ℕ} (ht_dvd : t ∣ Nat.card G) (F : Subgroup G) (hd : d ∣ t) :
    (∑ k ∈ d.divisors, (∑ H ∈ (subgroupFinset G).filter (fun H : Subgroup G ↦
        H ∈ superConjSet F ∧ Nat.card H = t / d),
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = k), subgroupMu G H K) *
        (wielandtBinom (Nat.card G / t) (d / k) : ℤ)) ≡ 0 [ZMOD (d : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr
    (dvd_sum_divisors_superConjSet_subgroupMu_mul_wielandtBinom ht_dvd F hd)

private lemma index_pos_of_finite {G : Type*} [Group G] [Finite G] (F : Subgroup G) :
    0 < F.index :=
  Nat.pos_of_ne_zero fun h0 ↦ (Nat.card_pos (α := G)).ne'
    (by rw [← F.index_mul_card, h0, zero_mul])

/-- Third intermediate congruence specializing $t = |F| \cdot d$ for a divisor $d \mid [G : F]$:
$(d : \mathbb{Z})$ divides $\sum_{k \mid d} (\sum_{H \in \mathcal{C}}
\sum_{H \le K \le G,\, [K : H] = k} \mu_G(H, K)) b_{|G| / (|F| d)}(d / k)$. -/
theorem dvd_sum_divisors_conjClass_subgroupMu_mul_wielandtBinom {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) {d : ℕ} (hd : d ∣ F.index) :
    (d : ℤ) ∣ ∑ k ∈ d.divisors, (∑ H ∈ subgroupConjClassFinset F,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = k), subgroupMu G H K) *
        (wielandtBinom (Nat.card G / (Nat.card F * d)) (d / k) : ℤ) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (index_pos_of_finite F)
  have ht_dvd : Nat.card F * d ∣ Nat.card G := by
    rw [← F.index_mul_card, mul_comm F.index]; exact mul_dvd_mul_left (Nat.card F) hd
  have hset : (subgroupFinset G).filter
      (fun H : Subgroup G ↦ H ∈ superConjSet F ∧ Nat.card H = Nat.card F * d / d) =
      subgroupConjClassFinset F := by
    ext H; rw [Nat.mul_div_cancel _ hd_pos, subgroupConjClassFinset_def, Finset.mem_filter,
      Finset.mem_filter, mem_superConjSet_and_natCard_eq_iff_mem_subgroupConjClass]
  have hdvd := dvd_sum_divisors_superConjSet_subgroupMu_mul_wielandtBinom ht_dvd F
    (dvd_mul_left d (Nat.card F))
  rwa [hset] at hdvd

/-- Modular congruence form of `dvd_sum_divisors_conjClass_subgroupMu_mul_wielandtBinom`. -/
theorem sum_divisors_conjClass_wielandtBinom_modEq_zero {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) {d : ℕ} (hd : d ∣ F.index) :
    (∑ k ∈ d.divisors, (∑ H ∈ subgroupConjClassFinset F,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = k), subgroupMu G H K) *
        (wielandtBinom (Nat.card G / (Nat.card F * d)) (d / k) : ℤ)) ≡ 0 [ZMOD (d : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (dvd_sum_divisors_conjClass_subgroupMu_mul_wielandtBinom F hd)

/-- Fourth intermediate congruence eliminating the Wielandt binomial weight via arithmetic-function
inversion: for every $d \mid [G : F]$,
$\sum_{k \mid d} \sum_{H \in \mathcal{C}} \sum_{H \le K \le G,\, [K : H] = k} \mu_G(H, K)
\equiv 0 \pmod{d}$. -/
theorem dvd_sum_divisors_conjClass_subgroupMu {G : Type*} [Group G] [Finite G] (F : Subgroup G)
    {d : ℕ} (hd : d ∣ F.index) :
    (d : ℤ) ∣ ∑ k ∈ d.divisors, ∑ H ∈ subgroupConjClassFinset F,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = k), subgroupMu G H K := by
  let h : ℕ → ℤ := fun k ↦ ∑ H ∈ subgroupConjClassFinset F,
    ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = k), subgroupMu G H K
  have hall : ∀ t, t ∣ F.index → (t : ℤ) ∣ ∑ k ∈ t.divisors, h k := by
    rw [forall_dvd_sum_divisors_iff_exists_wielandtBinom]; intro t ht
    have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht (index_pos_of_finite F)
    have hFt_dvd : Nat.card F * t ∣ Nat.card G := by
      rw [← F.index_mul_card, mul_comm F.index]; exact mul_dvd_mul_left (Nat.card F) ht
    exact ⟨Nat.card G / (Nat.card F * t),
      Nat.div_pos (Nat.le_of_dvd Nat.card_pos hFt_dvd) (Nat.mul_pos Nat.card_pos ht_pos),
      dvd_sum_divisors_conjClass_subgroupMu_mul_wielandtBinom F ht⟩
  exact hall d hd

/-- Modular congruence form of `dvd_sum_divisors_conjClass_subgroupMu`. -/
theorem sum_divisors_conjClass_subgroupMu_modEq_zero {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) {d : ℕ} (hd : d ∣ F.index) :
    (∑ k ∈ d.divisors, ∑ H ∈ subgroupConjClassFinset F,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = k), subgroupMu G H K) ≡
        0 [ZMOD (d : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (dvd_sum_divisors_conjClass_subgroupMu F hd)

/-- The Hawkes–Isaacs–Özaydın theorem (divisibility form): for any finite group $G$, subgroup
$F \le G$, and divisor $d \mid [G : F]$, $(d : \mathbb{Z})$ divides
$\sum_{H \in \mathcal{C}} \sum_{H \le K \le G,\, [K : H] \mid d} \mu_G(H, K)$. -/
theorem dvd_sum_subgroupConjClassFinset_subgroupMu {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) {d : ℕ} (hd : d ∣ F.index) :
    (d : ℤ) ∣ ∑ H ∈ subgroupConjClassFinset F,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ d), subgroupMu G H K := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (index_pos_of_finite F)
  have hdvd := dvd_sum_divisors_conjClass_subgroupMu F hd
  rw [Finset.sum_comm] at hdvd
  suffices heq : (∑ H ∈ subgroupConjClassFinset F, ∑ k ∈ d.divisors,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = k), subgroupMu G H K) =
      ∑ H ∈ subgroupConjClassFinset F,
        ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ d), subgroupMu G H K by rwa [← heq]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hfilt : (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ d) =
      (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∈ d.divisors) := by
    ext K; simp [Nat.mem_divisors, hd_pos.ne']
  rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (t := d.divisors) (g := fun K ↦ H.relIndex K)
    (fun K hK ↦ (Finset.mem_filter.mp hK).2)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1; ext K; simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hk⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The Hawkes–Isaacs–Özaydın theorem (`Int.ModEq` form): for any finite group $G$, subgroup
$F \le G$, and divisor $d \mid [G : F]$,
$\sum_{H \in \mathcal{C}} \sum_{H \le K \le G,\, [K : H] \mid d} \mu_G(H, K) \equiv 0 \pmod{d}$. -/
theorem sum_subgroupConjClassFinset_subgroupMu_modEq_zero {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) {d : ℕ} (hd : d ∣ F.index) :
    (∑ H ∈ subgroupConjClassFinset F,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ d), subgroupMu G H K) ≡
        0 [ZMOD (d : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (dvd_sum_subgroupConjClassFinset_subgroupMu F hd)

/-- Finset-free `finsum` formulation of the Hawkes–Isaacs–Özaydın theorem: for any finite group
$G$, subgroup $F \le G$, and divisor $d \mid [G : F]$, $(d : \mathbb{Z})$ divides
$\sum_{H \in \{gFg^{-1}\}}^{\mathrm{fin}} \sum_{K \ge H,\, [K : H] \mid d}^{\mathrm{fin}}
\mu_G(H, K)$. -/
theorem dvd_finsum_subgroupConjClass_subgroupMu {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) {d : ℕ} (hd : d ∣ F.index) :
    (d : ℤ) ∣ ∑ᶠ H ∈ {H : Subgroup G | ∃ g : G, MulAut.conj g • F = H},
      ∑ᶠ K ∈ {K : Subgroup G | H ≤ K ∧ H.relIndex K ∣ d}, subgroupMu G H K := by
  rw [← subgroupConjClass_def, ← coe_subgroupConjClassFinset F, finsum_mem_coe_finset]
  have hinner : ∀ H ∈ subgroupConjClassFinset F,
      (∑ᶠ K ∈ {K : Subgroup G | H ≤ K ∧ H.relIndex K ∣ d}, subgroupMu G H K) =
        ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ d), subgroupMu G H K := fun H _ ↦ by
    have hset : {K : Subgroup G | H ≤ K ∧ H.relIndex K ∣ d} =
        (((Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ d) : Finset (Subgroup G)) :
          Set (Subgroup G)) := by ext K; simp
    rw [hset, finsum_mem_coe_finset]
  rw [Finset.sum_congr rfl hinner]; exact dvd_sum_subgroupConjClassFinset_subgroupMu F hd

/-- Orbit decomposition divisibility: if a finite subgroup family $\mathcal{E}$ is closed under
conjugation and every conjugacy class inside $\mathcal{E}$ has sum divisible by $n$, then $n$
divides $\sum_{H \in \mathcal{E}} f(H)$. -/
theorem dvd_sum_conjClosed_of_conjClass {G : Type*} [Group G] [Finite G]
    (ℰ : Finset (Subgroup G)) (hconj : ∀ H ∈ ℰ, ∀ g : G, MulAut.conj g • H ∈ ℰ)
    (f : Subgroup G → ℤ) {n : ℤ}
    (hclass : ∀ F ∈ ℰ, n ∣ ∑ H ∈ subgroupConjClassFinset F, f H) : n ∣ ∑ H ∈ ℰ, f H := by
  classical
  let Q := MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)
  let _ := Fintype.ofFinite Q
  let π : Subgroup G → Q := Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G))
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset Q)) (g := π)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.dvd_sum fun q _ ↦ ?_
  by_cases hne : (ℰ.filter fun H ↦ π H = q).Nonempty
  · obtain ⟨F, hF⟩ := hne
    obtain ⟨hFℰ, hπF⟩ := Finset.mem_filter.mp hF
    have hfib : ℰ.filter (fun H ↦ π H = q) = subgroupConjClassFinset F := by
      ext H; rw [Finset.mem_filter, ← hπF, mem_subgroupConjClassFinset_iff_mem_orbit_conjAct]
      refine ⟨fun h ↦ MulAction.orbitRel_apply.mp (Quotient.exact h.2),
        fun horb ↦ ⟨?_, Quotient.sound (MulAction.orbitRel_apply.mpr horb)⟩⟩
      rcases mem_subgroupConjClass_iff.mp (mem_subgroupConjClass_iff_mem_orbit_conjAct.mpr horb)
        with ⟨g, rfl⟩
      exact hconj F hFℰ g
    rw [hfib]; exact hclass F hFℰ
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact dvd_zero _

/-- Extension of the Hawkes–Isaacs–Özaydın divisibility to any conjugation-closed `Finset`
$\mathcal{E}$ of subgroups of $G$ whose indices are all divisible by $d$. -/
theorem dvd_sum_conjClosed_subgroupMu {G : Type*} [Group G] [Finite G]
    (ℰ : Finset (Subgroup G)) (hconj : ∀ H ∈ ℰ, ∀ g : G, MulAut.conj g • H ∈ ℰ)
    {d : ℕ} (hd : ∀ H ∈ ℰ, d ∣ H.index) :
    (d : ℤ) ∣ ∑ H ∈ ℰ,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ d), subgroupMu G H K :=
  dvd_sum_conjClosed_of_conjClass ℰ hconj _ fun F hF ↦
    dvd_sum_subgroupConjClassFinset_subgroupMu F (hd F hF)

/-- Fixed-order slice divisibility: for any finite group $G$, divisor $h \mid |G|$, and divisor
$d \mid |G| / h$, $(d : \mathbb{Z})$ divides
$\sum_{H \le G,\, |H| = h} \sum_{H \le K \le G,\, [K : H] \mid d} \mu_G(H, K)$. -/
theorem dvd_sum_filter_natCard_eq_subgroupMu {G : Type*} [Group G] [Finite G] {h d : ℕ}
    (hh : h ∣ Nat.card G) (hd : d ∣ Nat.card G / h) :
    (d : ℤ) ∣ ∑ H ∈ (subgroupFinset G).filter (fun H : Subgroup G ↦ Nat.card H = h),
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ d), subgroupMu G H K := by
  have hh_pos : 0 < h := Nat.pos_of_dvd_of_pos hh Nat.card_pos
  refine dvd_sum_conjClosed_subgroupMu
    ((subgroupFinset G).filter (fun H : Subgroup G ↦ Nat.card H = h))
    (fun H hH g ↦ Finset.mem_filter.mpr ⟨mem_subgroupFinset _,
      by rw [natCard_conj_smul, (Finset.mem_filter.mp hH).2]⟩) (fun H hH ↦ ?_)
  have hHcard : Nat.card H = h := (Finset.mem_filter.mp hH).2
  rwa [Nat.eq_of_mul_eq_mul_right hh_pos
    (by rw [← hHcard, H.index_mul_card, hHcard, Nat.div_mul_cancel hh] :
      H.index * h = Nat.card G / h * h)]

/-- Fixed-order slice congruence modulo $d$: for any finite group $G$, $h \mid |G|$, and
$d \mid |G| / h$,
$\sum_{H \le G,\, |H| = h} \sum_{H \le K \le G,\, [K : H] \mid d} \mu_G(H, K) \equiv 0 \pmod{d}$. -/
theorem sum_filter_natCard_eq_subgroupMu_modEq_zero {G : Type*} [Group G] [Finite G] {h d : ℕ}
    (hh : h ∣ Nat.card G) (hd : d ∣ Nat.card G / h) :
    (∑ H ∈ (subgroupFinset G).filter (fun H : Subgroup G ↦ Nat.card H = h),
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ d), subgroupMu G H K) ≡
        0 [ZMOD (d : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (dvd_sum_filter_natCard_eq_subgroupMu hh hd)

end HawkesIsaacsOzaydinTheorem

/-! ### 2. Subgroup-Order Counts $\psi_G(n)$, Sylow's Theorem, and Frobenius's Theorem -/

section SylowAndFrobenius

/-- The number $\psi_G(n)$ of subgroups of order $n$ in a group $G$. -/
noncomputable def subgroupOrderCount (G : Type*) [Group G] (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup G // Nat.card H = n}

/-- Definitional formula for `subgroupOrderCount`. -/
theorem subgroupOrderCount_def (G : Type*) [Group G] (n : ℕ) :
    subgroupOrderCount G n = Nat.card {H : Subgroup G // Nat.card H = n} := by rfl

/-- In a finite group $G$, the cardinality of `(subgroupFinset G).filter (fun H ↦ Nat.card H = n)`
equals `subgroupOrderCount G n`. -/
theorem card_filter_natCard_eq_subgroupOrderCount (G : Type*) [Group G] [Finite G] (n : ℕ) :
    ((subgroupFinset G).filter (fun H : Subgroup G ↦ Nat.card H = n)).card =
      subgroupOrderCount G n := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  have huniv : subgroupFinset G = Finset.univ := by ext H; simp
  rw [huniv, subgroupOrderCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every group $G$ has a unique subgroup of order $1$, namely $\bot$, so $\psi_G(1) = 1$. -/
@[simp, grind =]
theorem subgroupOrderCount_one (G : Type*) [Group G] :
    subgroupOrderCount G 1 = 1 := by
  rw [subgroupOrderCount_def]
  let _ : Unique {H : Subgroup G // Nat.card H = 1} :=
    { default := ⟨⊥, Subgroup.card_bot⟩
      uniq := fun ⟨H, hH⟩ ↦ Subtype.ext <| by
        rw [eq_bot_iff]
        obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.mp hH
        exact fun y hy ↦ congrArg Subtype.val ((hx ⟨y, hy⟩).trans (hx 1).symm) }
  exact Nat.card_unique

/-- In a finite group $G$, every subgroup has positive order, so $\psi_G(0) = 0$. -/
@[simp, grind =]
theorem subgroupOrderCount_zero (G : Type*) [Group G] [Finite G] :
    subgroupOrderCount G 0 = 0 := by
  rw [subgroupOrderCount_def]
  have hemp : IsEmpty {H : Subgroup G // Nat.card H = 0} :=
    ⟨fun ⟨H, hH⟩ ↦ (Nat.card_pos (α := H)).ne' hH⟩
  exact Nat.card_of_isEmpty

/-- Isomorphic groups have equal subgroup-order counts $\psi_G(n) = \psi_{G'}(n)$. -/
theorem subgroupOrderCount_congr {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (n : ℕ) :
    subgroupOrderCount G n = subgroupOrderCount G' n := by
  rw [subgroupOrderCount_def, subgroupOrderCount_def]
  refine Nat.card_congr (Equiv.subtypeEquiv e.mapSubgroup.toEquiv fun H ↦ ?_)
  change Nat.card H = n ↔ Nat.card ↥(H.map e.toMonoidHom) = n
  rw [natCard_map_of_injective e.toMonoidHom e.injective H]

/-- If $H \le K$ are subgroups of $G$ and the relative index $[K : H]$ is prime, then $K$ covers
$H$ (`H ⋖ K`) in the subgroup lattice. -/
theorem covBy_of_le_of_relIndex_prime {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K)
    (hp : (H.relIndex K).Prime) : H ⋖ K := by
  refine ⟨lt_of_le_of_ne hHK fun hEq ↦ hp.ne_one (by rw [hEq, Subgroup.relIndex_self]),
    fun L hHL hLK ↦ ?_⟩
  have hmul : H.relIndex L * L.relIndex K = H.relIndex K :=
    Subgroup.relIndex_mul_relIndex H L K hHL.le hLK.le
  rcases (Nat.dvd_prime hp).mp ⟨L.relIndex K, hmul.symm⟩ with h1 | hself
  · exact hHL.not_ge (Subgroup.relIndex_eq_one.mp h1)
  · have hLK1 : L.relIndex K = 1 := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      calc
        L.relIndex K * H.relIndex K = H.relIndex L * L.relIndex K := by rw [hself, mul_comm]
        _ = 1 * H.relIndex K := by rw [hmul, one_mul]
    exact hLK.not_ge (Subgroup.relIndex_eq_one.mp hLK1)

/-- Intermediate prime-index congruence: for a finite group $G$, prime $p$, and $h \in \mathbb{N}$
with $h \cdot p \mid |G|$,
$\psi_G(h) - |\{(H, K) \mid H \le K \le G,\, |H| = h,\, [K : H] = p\}| \equiv 0 \pmod{p}$. -/
theorem subgroupOrderCount_sub_prime_relIndex_modEq_zero {G : Type*} [Group G] [Finite G]
    {p h : ℕ} (hp : p.Prime) (hdvd : h * p ∣ Nat.card G) :
    ((subgroupOrderCount G h : ℤ) -
      (Nat.card {HK : Subgroup G × Subgroup G //
        HK.1 ≤ HK.2 ∧ Nat.card HK.1 = h ∧ HK.1.relIndex HK.2 = p} : ℤ)) ≡ 0 [ZMOD (p : ℤ)] := by
  have hhp_pos : 0 < h * p := Nat.pos_of_dvd_of_pos hdvd Nat.card_pos
  have hh_pos : 0 < h := Nat.pos_of_ne_zero fun h0 ↦ hhp_pos.ne' (by rw [h0, zero_mul])
  have hp_div : p ∣ Nat.card G / h := by
    rcases hdvd with ⟨k, hk⟩
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hh_pos]
    exact dvd_mul_right p k
  have hmod := sum_filter_natCard_eq_subgroupMu_modEq_zero (dvd_of_mul_right_dvd hdvd) hp_div
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let A : Finset (Subgroup G) := (subgroupFinset G).filter (fun H : Subgroup G ↦ Nat.card H = h)
  have hinner : ∀ H ∈ A, ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ p),
      subgroupMu G H K = 1 - (((Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = p)).card : ℤ) := by
    intro H _
    have hHmem : H ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_top⟩,
        by rw [Subgroup.relIndex_self]; exact one_dvd p⟩
    rw [← Finset.add_sum_erase _ _ hHmem, subgroupMu_self]
    have herase : ((Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ p)).erase H =
        (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = p) := by
      ext K; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc, le_top, and_true]
      refine ⟨fun ⟨hne, hHK, hdvdK⟩ ↦ ⟨hHK, ?_⟩, fun ⟨hHK, hp'⟩ ↦ ⟨?_, hHK, hp' ▸ dvd_rfl⟩⟩
      · exact ((Nat.dvd_prime hp).mp hdvdK).resolve_left fun h1 ↦
          hne (le_antisymm (Subgroup.relIndex_eq_one.mp h1) hHK)
      · rintro rfl; exact hp.ne_one (by simpa using hp'.symm)
    rw [herase, Finset.sum_congr rfl fun K hK ↦ subgroupMu_of_covBy (covBy_of_le_of_relIndex_prime
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hK).1).1 ((Finset.mem_filter.mp hK).2 ▸ hp)),
      Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, sub_eq_add_neg]
  have hpair_card : Nat.card {HK : Subgroup G × Subgroup G //
      HK.1 ≤ HK.2 ∧ Nat.card HK.1 = h ∧ HK.1.relIndex HK.2 = p} =
      ∑ H ∈ A, ((Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K = p)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A) (fun HK hHK ↦
        Finset.mem_filter.mpr ⟨mem_subgroupFinset _, (Finset.mem_filter.mp hHK).2.2.1⟩)]
    refine Finset.sum_congr rfl fun H hH ↦ Finset.card_bij (fun HK _ ↦ HK.2) ?_ ?_ ?_
    · intro HK hHK
      obtain ⟨h1, rfl⟩ := Finset.mem_filter.mp hHK
      obtain ⟨_, hle, _, hrel⟩ := Finset.mem_filter.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hle, le_top⟩, hrel⟩
    · intro _ h1 _ h2 hEq
      exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hEq
    · intro K hK
      obtain ⟨hIcc, hrel⟩ := Finset.mem_filter.mp hK
      exact ⟨(H, K), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_Icc.mp hIcc).1, (Finset.mem_filter.mp hH).2, hrel⟩, rfl⟩, rfl⟩
  have hsum_eq : (∑ H ∈ A, ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ p),
      subgroupMu G H K) = (subgroupOrderCount G h : ℤ) -
      (Nat.card {HK : Subgroup G × Subgroup G //
        HK.1 ≤ HK.2 ∧ Nat.card HK.1 = h ∧ HK.1.relIndex HK.2 = p} : ℤ) := by
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, card_filter_natCard_eq_subgroupOrderCount, hpair_card, Nat.cast_sum]
  change (∑ H ∈ A, _) ≡ 0 [ZMOD (p : ℤ)] at hmod
  rwa [hsum_eq] at hmod

/-- Double-counting identity for subgroup pairs $(H, K)$ with $|H| = t / p$ and $[K : H] = p$ when
$p \mid t$ and $t > 0$: the total number of such pairs equals
$\sum_{K \le G,\, |K| = t} \psi_K(t / p)$. -/
theorem natCard_prime_relIndex_pairs_eq_sum_subgroupOrderCount {G : Type*} [Group G] [Finite G]
    {t p : ℕ} (ht_pos : 0 < t) (hp_pos : 0 < p) (hp_dvd : p ∣ t) :
    Nat.card {HK : Subgroup G × Subgroup G //
      HK.1 ≤ HK.2 ∧ Nat.card HK.1 = t / p ∧ HK.1.relIndex HK.2 = p} =
      ∑ K ∈ (subgroupFinset G).filter (fun K : Subgroup G ↦ Nat.card K = t),
        subgroupOrderCount K (t / p) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  have hh_pos : 0 < t / p := Nat.div_pos (Nat.le_of_dvd ht_pos hp_dvd) hp_pos
  have hhp_eq : t / p * p = t := Nat.div_mul_cancel hp_dvd
  let Ks : Finset (Subgroup G) := (subgroupFinset G).filter (fun K : Subgroup G ↦ Nat.card K = t)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Ks) fun HK hHK ↦ by
      obtain ⟨hHK_le, hH_card, hrel⟩ := (Finset.mem_filter.mp hHK).2
      refine Finset.mem_filter.mpr ⟨mem_subgroupFinset _, ?_⟩
      rw [← relIndex_mul_natCard_of_le hHK_le, hrel, hH_card, mul_comm, hhp_eq]]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hKcard : Nat.card K = t := (Finset.mem_filter.mp hK).2
  let _ := Fintype.ofFinite {H : Subgroup K // Nat.card H = t / p}
  rw [subgroupOrderCount_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x ↦
        ⟨x.1.1.subgroupOf K, by
          have hx := Finset.mem_filter.mp x.2
          have hx1 := (Finset.mem_filter.mp hx.1).2
          rw [← natCard_map_of_injective K.subtype K.subtype_injective (x.1.1.subgroupOf K),
            Subgroup.map_subgroupOf_eq_of_le (hx1.1.trans_eq hx.2), hx1.2.1]⟩
      invFun := fun J ↦
        have hmap_card : Nat.card ↥(J.1.map K.subtype) = t / p := by
          rw [natCard_map_of_injective K.subtype K.subtype_injective J.1, J.2]
        have hJK : J.1.map K.subtype ≤ K := Subgroup.map_subtype_le J.1
        have hrel : (J.1.map K.subtype).relIndex K = p := by
          apply Nat.eq_of_mul_eq_mul_right hh_pos
          calc
            (J.1.map K.subtype).relIndex K * (t / p) =
                (J.1.map K.subtype).relIndex K * Nat.card ↥(J.1.map K.subtype) := by rw [hmap_card]
            _ = Nat.card K := relIndex_mul_natCard_of_le hJK
            _ = t := hKcard
            _ = p * (t / p) := by rw [mul_comm, hhp_eq]
        ⟨(J.1.map K.subtype, K), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJK, hmap_card, hrel⟩, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ by
        obtain ⟨hx1, hK'⟩ := Finset.mem_filter.mp hx; subst hK'
        exact Subtype.ext (Prod.ext (Subgroup.map_subgroupOf_eq_of_le
          (Finset.mem_filter.mp hx1).2.1) rfl)
      right_inv := fun J ↦ by
        apply Subtype.ext; ext y; simp [Subgroup.mem_subgroupOf, Subgroup.mem_map] }

/-- Prime-step subgroup-counting congruence: for any finite group $G$, divisor $t \mid |G|$, and
prime $p \mid t$,
$\psi_G(t / p) \equiv \sum_{K \le G,\, |K| = t} \psi_K(t / p) \pmod{p}$. -/
theorem subgroupOrderCount_div_prime_modEq {G : Type*} [Group G] [Finite G] {t p : ℕ}
    (ht : t ∣ Nat.card G) (hp_dvd : p ∣ t) (hp : p.Prime) :
    subgroupOrderCount G (t / p) ≡
      (∑ K ∈ (subgroupFinset G).filter (fun K : Subgroup G ↦ Nat.card K = t),
        subgroupOrderCount K (t / p)) [MOD p] := by
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht Nat.card_pos
  have hhp_dvd : t / p * p ∣ Nat.card G := by rwa [Nat.div_mul_cancel hp_dvd]
  have hmod := subgroupOrderCount_sub_prime_relIndex_modEq_zero hp hhp_dvd
  rw [natCard_prime_relIndex_pairs_eq_sum_subgroupOrderCount ht_pos hp.pos hp_dvd] at hmod
  rw [← Int.natCast_modEq_iff]
  simpa using hmod.add_right
    ((∑ K ∈ (subgroupFinset G).filter (fun K : Subgroup G ↦ Nat.card K = t),
      subgroupOrderCount K (t / p) : ℕ) : ℤ)

/-- Elementary inductive proof of Sylow's prime-power subgroup congruence: for any finite group $G$,
prime $p$, and $k \in \mathbb{N}$ with $p^k \mid |G|$, the number of subgroups of order $p^k$ in $G$
satisfies $\psi_G(p^k) \equiv 1 \pmod{p}$. -/
theorem subgroupOrderCount_pow_prime_modEq_one {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (k : ℕ) (hdvd : p ^ k ∣ Nat.card G) :
    subgroupOrderCount G (p ^ k) ≡ 1 [MOD p] := by
  induction k generalizing G with
  | zero => rw [pow_zero, subgroupOrderCount_one]
  | succ k ih =>
    have hpk_dvd : p ^ k ∣ Nat.card G := (pow_dvd_pow p (Nat.le_succ k)).trans hdvd
    have hdiv : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    have hstep := subgroupOrderCount_div_prime_modEq hdvd (dvd_pow_self p (Nat.succ_ne_zero k)) hp
    rw [hdiv] at hstep
    let Ks := (subgroupFinset G).filter (fun K : Subgroup G ↦ Nat.card K = p ^ (k + 1))
    have hrhs : (∑ K ∈ Ks, subgroupOrderCount K (p ^ k)) ≡ subgroupOrderCount G (p ^ (k + 1))
        [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum]
      have hcongr : ∀ K ∈ Ks, (subgroupOrderCount K (p ^ k) : ZMod p) = 1 := fun K hK ↦ by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
        exact ih ((Finset.mem_filter.mp hK).2 ▸ pow_dvd_pow p (Nat.le_succ k))
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_filter_natCard_eq_subgroupOrderCount]
    exact (hrhs.symm.trans hstep.symm).trans (ih hpk_dvd)

/-- Positivity of $\psi_G(p^k)$ whenever $p$ is prime and $p^k \mid |G|$. -/
theorem subgroupOrderCount_pow_prime_pos {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (k : ℕ) (hdvd : p ^ k ∣ Nat.card G) :
    0 < subgroupOrderCount G (p ^ k) := by
  have hmod := subgroupOrderCount_pow_prime_modEq_one hp k hdvd
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [h0, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at hmod
  exact zero_ne_one hmod

/-- Elementary existence of subgroups of every prime-power order $p^k \mid |G|$ in a finite group
$G$. -/
theorem exists_subgroup_natCard_eq_pow_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (k : ℕ) (hdvd : p ^ k ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = p ^ k := by
  have hpos := subgroupOrderCount_pow_prime_pos hp k hdvd
  rw [subgroupOrderCount_def, Nat.card_pos_iff] at hpos
  obtain ⟨⟨H, hH⟩, _⟩ := hpos
  exact ⟨H, hH⟩

/-- Frobenius's element-order divisibility theorem: for any finite group $G$ and divisor
$t \mid |G|$, $t \mid \sum_{d \mid t} \chi_G(d)$. -/
theorem dvd_sum_divisors_elementOrderCount {G : Type*} [Group G] [Finite G] {t : ℕ}
    (ht : t ∣ Nat.card G) :
    t ∣ ∑ d ∈ t.divisors, elementOrderCount G d := by
  let h : ℕ → ℤ := fun d ↦ (elementOrderCount G d : ℤ)
  have hall : ∀ k, k ∣ Nat.card G → (k : ℤ) ∣ ∑ d ∈ k.divisors, h d := by
    rw [forall_dvd_sum_divisors_iff_exists_wielandtBinom]
    intro k hk
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk Nat.card_pos
    let m := Nat.card G / k
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hk) hk_pos
    refine ⟨m, hm, ?_⟩
    have hdvd_int :
        (k : ℤ) ∣
          ((∑ d ∈ k.divisors, elementOrderCount G d * wielandtBinom m (k / d) : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (dvd_sum_elementOrderCount_mul_wielandtBinom hm hk_pos
        (Nat.mul_div_cancel' hk).symm)
    simpa [h, Nat.cast_sum, Nat.cast_mul] using hdvd_int
  have ht_int := hall t ht
  rw [← Nat.cast_sum] at ht_int
  exact Int.ofNat_dvd.mp ht_int

/-- Modular congruence form of Frobenius's element-order theorem: for any finite group $G$ and
divisor $t \mid |G|$, $\sum_{d \mid t} \chi_G(d) \equiv 0 \pmod{t}$. -/
theorem sum_divisors_elementOrderCount_modEq_zero {G : Type*} [Group G] [Finite G] {t : ℕ}
    (ht : t ∣ Nat.card G) :
    (∑ d ∈ t.divisors, elementOrderCount G d) ≡ 0 [MOD t] :=
  Nat.modEq_zero_iff_dvd.mpr (dvd_sum_divisors_elementOrderCount ht)

/-- For $t > 0$ in a finite group $G$, the number of solutions to $g^t = 1$ equals
$\sum_{d \mid t} \chi_G(d)$. -/
theorem natCard_pow_eq_one_eq_sum_divisors_elementOrderCount {G : Type*} [Group G] [Finite G]
    {t : ℕ} (ht : 0 < t) :
    Nat.card {g : G // g ^ t = 1} = ∑ d ∈ t.divisors, elementOrderCount G d := by
  classical
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S := Finset.univ.filter (fun g : G ↦ orderOf g ∈ t.divisors)
  have hfilt : Finset.univ.filter (fun g : G ↦ g ^ t = 1) = S := by
    ext g; simp [S, Nat.mem_divisors, ht.ne', orderOf_dvd_iff_pow_eq_one]
  rw [hfilt, Finset.card_eq_sum_card_fiberwise (s := S) (f := orderOf) (t := t.divisors)
    (fun g hg ↦ (Finset.mem_filter.mp hg).2)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [elementOrderCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext g; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hd, h⟩⟩

/-- Solution-count form of Frobenius's theorem: for any finite group $G$ and divisor $t \mid |G|$,
$t \mid |\{g \in G \mid g^t = 1\}|$. -/
theorem dvd_natCard_pow_eq_one {G : Type*} [Group G] [Finite G] {t : ℕ}
    (ht : t ∣ Nat.card G) :
    t ∣ Nat.card {g : G // g ^ t = 1} := by
  rw [natCard_pow_eq_one_eq_sum_divisors_elementOrderCount (Nat.pos_of_dvd_of_pos ht Nat.card_pos)]
  exact dvd_sum_divisors_elementOrderCount ht

end SylowAndFrobenius

end Papers.arxiv_1907_00513
