module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tai Do Duc, Bernhard Schmidt, "Unique
   Differences in Symmetric Subsets of $\mathbb{F}_p$", arXiv:1902.05195 (v1),
   https://arxiv.org/abs/1902.05195. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1902_05195.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# Straus's Upper Bound for Symmetric Subsets Without Unique Differences

This module proves Straus's constructive upper bound $g(p) \le (2 + o(1)) \log_3(p)$ on the
maximum size $g(p)$ (`maxSymUniqueDiffCard p`) for which every nonempty symmetric subset of
$\mathbb{F}_p$ of cardinality at most $g(p)$ has a unique difference. Given an integer parameter
$r \ge 1$ and any prime $p \ge 4 \cdot 3^r$, we construct an explicit nonempty symmetric subset
$A \subset \mathbb{F}_p$ without a unique difference via base-$(2 \cdot 3^r)$ Horner prefixes and
powers of $3$, of cardinality $2(r + 1) \lfloor \log_{2 \cdot 3^r}(p) \rfloor + O(3^r)$. Letting
$r$ grow as $\varepsilon \to 0$ yields the $(2 + \varepsilon) \log_3(p)$ upper bound under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1902_05195.exists_symmetric_not_hasUniqueDifference_card_le`: explicit finite
  construction of a nonempty symmetric subset $A \subseteq \mathbb{F}_p$ without a unique
  difference and with $|A| \le 2(r + 1) \lfloor \log_{2 \cdot 3^r}(p) \rfloor + 4 \cdot 3^r +
  2r + 2$ whenever $p$ is prime, $r \ge 1$, and $4 \cdot 3^r \le p$.
- `Papers.arxiv_1902_05195.maxSymUniqueDiffCard_le_two_add_mul_logb`: for every
  $\varepsilon > 0$, there exists a constant $C$ such that
  $g(p) \le (2 + \varepsilon) \log_3(p)$ for every prime $p > C$.

## Source correspondence

Corresponds to Section 1 (Introduction: Eq. (2) citing Straus's Theorem 2, and the upper-bound
half Eq. (4) of Corollary 1.3) of `arXiv:1902.05195v1`.
-/

public section

namespace Papers.arxiv_1902_05195

/-! ### Symmetry and witness-negation helpers -/

private lemma isSymmetric_union_neg {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) :
    IsSymmetric (S ∪ S.image (-·)) := by
  rw [isSymmetric_iff]
  intro a
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (ha | ⟨x, hx, rfl⟩)
    · exact Or.inr ⟨a, ha, rfl⟩
    · rw [neg_neg]
      exact Or.inl hx
  · rintro (hna | ⟨x, hx, hxa⟩)
    · refine Or.inr ⟨-a, hna, ?_⟩
      rw [neg_neg]
    · have hax : a = x := neg_injective hxa.symm
      subst hax
      exact Or.inl hx

private lemma isSymmetric_union {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}
    (hA : IsSymmetric A) (hB : IsSymmetric B) : IsSymmetric (A ∪ B) := by
  rw [isSymmetric_iff] at hA hB ⊢
  intro a
  simp only [Finset.mem_union]
  exact or_congr (hA a) (hB a)

private lemma neg_witness {G : Type*} [AddCommGroup G] {A : Finset G} {a : G}
    (hw : ∃ b ∈ A, ∃ c ∈ A, (b ≠ a ∨ c ≠ -a) ∧ b - c = 2 • a) :
    ∃ b ∈ A, ∃ c ∈ A, (b ≠ -a ∨ c ≠ - -a) ∧ b - c = 2 • -a := by
  rcases hw with ⟨b, hb, c, hc, hne, heq⟩
  refine ⟨c, hc, b, hb, ?_, ?_⟩
  · rcases hne with hba | hca
    · refine Or.inr ?_
      rw [neg_neg]
      exact hba
    · exact Or.inl hca
  · rw [smul_neg, ← heq, neg_sub]

/-! ### Modular arithmetic helpers in `ZMod p` -/

private lemma zmod_natCast_ne_zero_of_lt {p k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h
  have hle : p ≤ k := Nat.le_of_dvd hk0 hdvd
  omega

private lemma zmod_one_ne_zero {p : ℕ} (hp : 2 ≤ p) : (1 : ZMod p) ≠ 0 := by
  simpa using zmod_natCast_ne_zero_of_lt (p := p) (k := 1) (by omega) (by omega)

private lemma zmod_two_ne_zero {p : ℕ} (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  simpa using zmod_natCast_ne_zero_of_lt (p := p) (k := 2) (by omega) (by omega)

private lemma three_mul_ne_self_of_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {x : ZMod p}
    (hx : x ≠ 0) : 3 * x ≠ x := by
  intro h
  have h2 : (2 : ZMod p) * x = 0 := by
    calc
      (2 : ZMod p) * x = 3 * x - x := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp h2 with h20 | hx0
  · exact zmod_two_ne_zero hp3 h20
  · exact hx hx0

/-! ### Base-`B` Horner prefixes and the Straus finite-set construction -/

private lemma straus_multiple_bounds {p B M s : ℕ} (hp0 : 0 < p) (hMB : M + 1 = B)
    (hps : p ≤ B ^ (s + 1)) :
    M * B ^ (s + 1) ≤ (M * B ^ (s + 1) + p - 1) / p * p ∧
      (M * B ^ (s + 1) + p - 1) / p * p < B * B ^ (s + 1) := by
  have hdiv : (M * B ^ (s + 1) + p - 1) / p * p + (M * B ^ (s + 1) + p - 1) % p =
      M * B ^ (s + 1) + p - 1 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (M * B ^ (s + 1) + p - 1) p
  have hmod : (M * B ^ (s + 1) + p - 1) % p < p := Nat.mod_lt _ hp0
  have htop : B * B ^ (s + 1) = M * B ^ (s + 1) + B ^ (s + 1) := by
    rw [← hMB, add_one_mul]
  omega

/-- Explicit finite-set version of Straus's construction: for any prime `p` and integer `r ≥ 1`
with `4 * 3 ^ r ≤ p`, there exists a nonempty symmetric subset `A ⊆ ZMod p` without a unique
difference and of cardinality at most
`2 * (r + 1) * Nat.log (2 * 3 ^ r) p + 4 * 3 ^ r + 2 * r + 2`. -/
theorem exists_symmetric_not_hasUniqueDifference_card_le {p r : ℕ} (hp : p.Prime)
    (hr : 1 ≤ r) (hbig : 4 * 3 ^ r ≤ p) :
    ∃ A : Finset (ZMod p), A.Nonempty ∧ IsSymmetric A ∧ ¬ HasUniqueDifference A ∧
      A.card ≤ 2 * (r + 1) * Nat.log (2 * 3 ^ r) p + 4 * 3 ^ r + 2 * r + 2 := by
  classical
  have hfact : Fact p.Prime := ⟨hp⟩
  have h3r_ge : 3 ≤ 3 ^ r := by
    calc
      3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hp12 : 12 ≤ p := by omega
  let B : ℕ := 2 * 3 ^ r
  have hB_ge6 : 6 ≤ B := by dsimp [B]; omega
  have hB_gt1 : 1 < B := by omega
  let M : ℕ := B - 1
  have hMB : M + 1 = B := by dsimp [M]; omega
  have hM_ge5 : 5 ≤ M := by omega
  have h2M_lt_p : 2 * M < p := by dsimp [M, B]; omega
  let s : ℕ := Nat.log B p
  have hp_lt_Bs : p < B ^ (s + 1) := Nat.lt_pow_succ_log_self hB_gt1 p
  let low : ℕ := M * B ^ (s + 1)
  let c : ℕ := (low + p - 1) / p
  let N : ℕ := c * p
  obtain ⟨hlow_le_N, hN_lt_top⟩ :=
    straus_multiple_bounds (p := p) (B := B) (M := M) (s := s) (by omega) hMB hp_lt_Bs.le
  let u : ℕ → ℕ := fun j ↦ N / B ^ j
  let d : ℕ → ℕ := fun j ↦ (N / B ^ j) % B
  have hu0_cast : ((u 0 : ℕ) : ZMod p) = 0 := by
    have hu0 : u 0 = c * p := by simp [u, N]
    rw [hu0, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hus1 : u (s + 1) = M := by
    dsimp [u]
    have hBs_pos : 0 < B ^ (s + 1) := Nat.pow_pos (by omega)
    have hlt_B : N / B ^ (s + 1) < B := (Nat.div_lt_iff_lt_mul hBs_pos).mpr hN_lt_top
    have hle_div : M ≤ N / B ^ (s + 1) := (Nat.le_div_iff_mul_le hBs_pos).mpr hlow_le_N
    omega
  have hu_rec : ∀ j : ℕ, u j = 2 * (3 ^ r * u (j + 1)) + d j := by
    intro j
    have hdiv : u (j + 1) = u j / B := by
      dsimp [u]
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hmod : B * (u j / B) + u j % B = u j := Nat.div_add_mod (u j) B
    dsimp [d]
    change u j = 2 * (3 ^ r * u (j + 1)) + u j % B
    rw [hdiv]
    dsimp [B] at hmod ⊢
    linarith
  have hd_le_M : ∀ j : ℕ, d j ≤ M := by
    intro j
    have hlt : d j < B := Nat.mod_lt _ (by omega)
    omega
  let v : ℕ → ℕ → ZMod p := fun j t ↦ ((3 ^ t * u (j + 1) : ℕ) : ZMod p)
  have hv_zero : ∀ j : ℕ, v j 0 = (u (j + 1) : ZMod p) := by
    intro j
    simp [v]
  have hv_succ : ∀ j t : ℕ, v j (t + 1) = 3 * v j t := by
    intro j t
    simp only [v, pow_succ', mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
  have hv_top : ∀ j : ℕ, (u j : ZMod p) - (d j : ZMod p) = 2 • v j r := by
    intro j
    have hcast : (u j : ZMod p) = 2 * v j r + (d j : ZMod p) := by
      have h := congrArg (fun n : ℕ ↦ (n : ZMod p)) (hu_rec j)
      simpa [v, Nat.cast_add, Nat.cast_mul] using h
    rw [two_nsmul, hcast]
    ring
  let P_dig : Finset (ZMod p) := (Finset.range (M + 1)).image (fun k : ℕ ↦ (k : ZMod p))
  let P_step : Finset (ZMod p) :=
    (Finset.range (s + 1) ×ˢ Finset.Icc 1 r).image (fun q : ℕ × ℕ ↦ v q.1 q.2)
  let P_u : Finset (ZMod p) := (Finset.Icc 1 s).image (fun j : ℕ ↦ (u j : ZMod p))
  let S_dig : Finset (ZMod p) := P_dig ∪ P_dig.image (-·)
  let S_step : Finset (ZMod p) := P_step ∪ P_step.image (-·)
  let S_u : Finset (ZMod p) := P_u ∪ P_u.image (-·)
  let A : Finset (ZMod p) := S_dig ∪ S_step ∪ S_u
  have hsymA : IsSymmetric A :=
    isSymmetric_union
      (isSymmetric_union (isSymmetric_union_neg P_dig) (isSymmetric_union_neg P_step))
      (isSymmetric_union_neg P_u)
  have hmem_dig : ∀ {k : ℕ}, k ≤ M → (k : ZMod p) ∈ A := by
    intro k hk
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  have hmem_step : ∀ {j t : ℕ}, j ≤ s → 1 ≤ t → t ≤ r → v j t ∈ A := by
    intro j t hj ht1 htr
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨(j, t), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨ht1, htr⟩⟩
  have hmem_u : ∀ {j : ℕ}, j ≤ s → (u j : ZMod p) ∈ A := by
    intro j hj
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [hu0_cast]
      simpa using hmem_dig (Nat.zero_le M)
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj⟩, rfl⟩
  have h0_mem : (0 : ZMod p) ∈ A := by simpa using hmem_dig (Nat.zero_le M)
  have hw_zero : ∃ b ∈ A, ∃ c ∈ A, (b ≠ (0 : ZMod p) ∨ c ≠ -(0 : ZMod p)) ∧
      b - c = 2 • (0 : ZMod p) := by
    have h1_mem : (1 : ZMod p) ∈ A := by simpa using hmem_dig (k := 1) (by omega)
    refine ⟨1, h1_mem, 1, h1_mem, Or.inl (zmod_one_ne_zero (by omega)), ?_⟩
    simp
  have hw_lt_M : ∀ {k : ℕ}, 1 ≤ k → k < M →
      ∃ b ∈ A, ∃ c ∈ A, (b ≠ (k : ZMod p) ∨ c ≠ -(k : ZMod p)) ∧
        b - c = 2 • (k : ZMod p) := by
    intro k hk1 hkM
    have hb_mem : ((k + 1 : ℕ) : ZMod p) ∈ A := hmem_dig (by omega)
    have hc_pos_mem : ((k - 1 : ℕ) : ZMod p) ∈ A := hmem_dig (by omega)
    have hc_mem : -((k - 1 : ℕ) : ZMod p) ∈ A := hsymA.neg_mem hc_pos_mem
    refine ⟨((k + 1 : ℕ) : ZMod p), hb_mem, -((k - 1 : ℕ) : ZMod p), hc_mem, ?_, ?_⟩
    · refine Or.inl ?_
      intro heq
      rw [Nat.cast_add, Nat.cast_one] at heq
      have h10 : (1 : ZMod p) = 0 := add_left_cancel (heq.trans (add_zero _).symm)
      exact zmod_one_ne_zero (by omega) h10
    · have hk_eq : (k + 1) + (k - 1) = 2 * k := by omega
      have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hk_eq
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
      rw [sub_neg_eq_add, hcast, two_nsmul]
      ring
  have hw_M : ∃ b ∈ A, ∃ c ∈ A, (b ≠ (M : ZMod p) ∨ c ≠ -(M : ZMod p)) ∧
      b - c = 2 • (M : ZMod p) := by
    have hb_mem : v s 1 ∈ A := hmem_step le_rfl le_rfl hr
    have hc_mem : (M : ZMod p) ∈ A := hmem_dig le_rfl
    have hvs1 : v s 1 = 3 * (M : ZMod p) := by
      rw [hv_succ s 0, hv_zero s, hus1]
    have hM_ne0 : (M : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (by omega) (by omega)
    refine ⟨v s 1, hb_mem, (M : ZMod p), hc_mem, ?_, ?_⟩
    · refine Or.inl ?_
      rw [hvs1]
      exact three_mul_ne_self_of_ne_zero (by omega) hM_ne0
    · rw [hvs1, two_nsmul]
      ring
  have hw_dig : ∀ {k : ℕ}, k ≤ M →
      ∃ b ∈ A, ∃ c ∈ A, (b ≠ (k : ZMod p) ∨ c ≠ -(k : ZMod p)) ∧
        b - c = 2 • (k : ZMod p) := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hw_zero
    · rcases lt_or_eq_of_le hk with hkM | rfl
      · exact hw_lt_M (by omega) hkM
      · exact hw_M
  have hw_step : ∀ {j t : ℕ}, j ≤ s → 1 ≤ t → t ≤ r →
      ∃ b ∈ A, ∃ c ∈ A, (b ≠ v j t ∨ c ≠ -v j t) ∧ b - c = 2 • v j t := by
    intro j t hj ht1 htr
    rcases lt_or_eq_of_le htr with htr_lt | htr_eq
    · by_cases hv0 : v j t = 0
      · rw [hv0]
        exact hw_zero
      · have hb_mem : v j (t + 1) ∈ A := hmem_step hj (by omega) (by omega)
        have hc_mem : v j t ∈ A := hmem_step hj ht1 htr
        refine ⟨v j (t + 1), hb_mem, v j t, hc_mem, ?_, ?_⟩
        · refine Or.inl ?_
          rw [hv_succ]
          exact three_mul_ne_self_of_ne_zero (by omega) hv0
        · rw [hv_succ, two_nsmul]
          ring
    · rw [htr_eq]
      by_cases hcoll : (u j : ZMod p) = v j r ∧ (d j : ZMod p) = -v j r
      · have hv_eq_neg_d : v j r = -(d j : ZMod p) := by
          rw [hcoll.2, neg_neg]
        rw [hv_eq_neg_d]
        exact neg_witness (hw_dig (hd_le_M j))
      · have hne : (u j : ZMod p) ≠ v j r ∨ (d j : ZMod p) ≠ -v j r := by
          by_cases h1 : (u j : ZMod p) = v j r
          · exact Or.inr fun h2 ↦ hcoll ⟨h1, h2⟩
          · exact Or.inl h1
        exact ⟨(u j : ZMod p), hmem_u hj, (d j : ZMod p), hmem_dig (hd_le_M j), hne, hv_top j⟩
  have hw_u : ∀ {j : ℕ}, 1 ≤ j → j ≤ s →
      ∃ b ∈ A, ∃ c ∈ A, (b ≠ (u j : ZMod p) ∨ c ≠ -(u j : ZMod p)) ∧
        b - c = 2 • (u j : ZMod p) := by
    intro j hj1 hjs
    by_cases huj0 : (u j : ZMod p) = 0
    · rw [huj0]
      exact hw_zero
    · have hb_mem : v (j - 1) 1 ∈ A := hmem_step (by omega) le_rfl hr
      have hc_mem : (u j : ZMod p) ∈ A := hmem_u hjs
      have hv_eq : v (j - 1) 1 = 3 * (u j : ZMod p) := by
        have hj_succ : j - 1 + 1 = j := by omega
        rw [hv_succ (j - 1) 0, hv_zero (j - 1), hj_succ]
      refine ⟨v (j - 1) 1, hb_mem, (u j : ZMod p), hc_mem, ?_, ?_⟩
      · refine Or.inl ?_
        rw [hv_eq]
        exact three_mul_ne_self_of_ne_zero (by omega) huj0
      · rw [hv_eq, two_nsmul]
        ring
  have hnot_uniq : ¬ HasUniqueDifference A := by
    rw [not_hasUniqueDifference_iff_of_isSymmetric hsymA]
    intro a ha
    simp only [A, S_dig, S_step, S_u, Finset.mem_union, Finset.mem_image] at ha
    rcases ha with ((ha_dig | ⟨x, hx, rfl⟩) | (ha_step | ⟨x, hx, rfl⟩)) | (ha_u | ⟨x, hx, rfl⟩)
    · rcases Finset.mem_image.mp ha_dig with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      exact hw_dig (by omega)
    · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      exact neg_witness (hw_dig (by omega))
    · rcases Finset.mem_image.mp ha_step with ⟨⟨j, t⟩, hjt, rfl⟩
      rcases Finset.mem_product.mp hjt with ⟨hj, ht⟩
      rw [Finset.mem_range] at hj
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htr⟩
      exact hw_step (by omega) ht1 htr
    · rcases Finset.mem_image.mp hx with ⟨⟨j, t⟩, hjt, rfl⟩
      rcases Finset.mem_product.mp hjt with ⟨hj, ht⟩
      rw [Finset.mem_range] at hj
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htr⟩
      exact neg_witness (hw_step (by omega) ht1 htr)
    · rcases Finset.mem_image.mp ha_u with ⟨j, hj, rfl⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjs⟩
      exact hw_u hj1 hjs
    · rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjs⟩
      exact neg_witness (hw_u hj1 hjs)
  have hcard_Pdig : P_dig.card ≤ B := by
    calc
      P_dig.card ≤ (Finset.range (M + 1)).card := Finset.card_image_le
      _ = M + 1 := Finset.card_range (M + 1)
      _ = B := hMB
  have hcard_Pstep : P_step.card ≤ (s + 1) * r := by
    calc
      P_step.card ≤ (Finset.range (s + 1) ×ˢ Finset.Icc 1 r).card := Finset.card_image_le
      _ = (Finset.range (s + 1)).card * (Finset.Icc 1 r).card := Finset.card_product _ _
      _ = (s + 1) * r := by
        rw [Finset.card_range, Nat.card_Icc]
        have hr' : r + 1 - 1 = r := by omega
        rw [hr']
  have hcard_Pu : P_u.card ≤ s := by
    calc
      P_u.card ≤ (Finset.Icc 1 s).card := Finset.card_image_le
      _ = s + 1 - 1 := Nat.card_Icc 1 s
      _ = s := by omega
  have hcard_Sdig : S_dig.card ≤ 2 * B := by
    calc
      S_dig.card ≤ P_dig.card + (P_dig.image (-·)).card := Finset.card_union_le _ _
      _ ≤ P_dig.card + P_dig.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ B + B := Nat.add_le_add hcard_Pdig hcard_Pdig
      _ = 2 * B := (two_mul B).symm
  have hcard_Sstep : S_step.card ≤ 2 * ((s + 1) * r) := by
    calc
      S_step.card ≤ P_step.card + (P_step.image (-·)).card := Finset.card_union_le _ _
      _ ≤ P_step.card + P_step.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ (s + 1) * r + (s + 1) * r := Nat.add_le_add hcard_Pstep hcard_Pstep
      _ = 2 * ((s + 1) * r) := (two_mul _).symm
  have hcard_Su : S_u.card ≤ 2 * s := by
    calc
      S_u.card ≤ P_u.card + (P_u.image (-·)).card := Finset.card_union_le _ _
      _ ≤ P_u.card + P_u.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ s + s := Nat.add_le_add hcard_Pu hcard_Pu
      _ = 2 * s := (two_mul s).symm
  have hcard_A : A.card ≤ 2 * (r + 1) * s + 4 * 3 ^ r + 2 * r + 2 := by
    have h1 : A.card ≤ S_dig.card + S_step.card + S_u.card := by
      calc
        A.card ≤ (S_dig ∪ S_step).card + S_u.card := Finset.card_union_le _ _
        _ ≤ S_dig.card + S_step.card + S_u.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
    have h2 : S_dig.card + S_step.card + S_u.card ≤ 2 * B + 2 * ((s + 1) * r) + 2 * s :=
      Nat.add_le_add (Nat.add_le_add hcard_Sdig hcard_Sstep) hcard_Su
    have h3 : 2 * B + 2 * ((s + 1) * r) + 2 * s ≤ 2 * (r + 1) * s + 4 * 3 ^ r + 2 * r + 2 := by
      dsimp [B]
      linarith
    exact h1.trans (h2.trans h3)
  exact ⟨A, ⟨0, h0_mem⟩, hsymA, hnot_uniq, hcard_A⟩

/-! ### Asymptotic upper bound on `maxSymUniqueDiffCard` -/

private lemma nat_log_le_logb_three_div {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    (Nat.log (2 * 3 ^ r) p : ℝ) ≤ Real.logb 3 (p : ℝ) / (r : ℝ) := by
  set B : ℕ := 2 * 3 ^ r
  set s : ℕ := Nat.log B p
  have hp_ne0 : p ≠ 0 := by omega
  have hpow_le : B ^ s ≤ p := Nat.pow_log_le_self B hp_ne0
  have hpow_real : ((B : ℝ) ^ s) ≤ (p : ℝ) := by exact_mod_cast hpow_le
  have h3r_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
  have hB_pos : (0 : ℝ) < (B : ℝ) := by
    dsimp [B]
    positivity
  have hBs_pos : (0 : ℝ) < (B : ℝ) ^ s := pow_pos hB_pos s
  have hlog_le : Real.logb 3 ((B : ℝ) ^ s) ≤ Real.logb 3 (p : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hBs_pos hpow_real
  have hlogB : Real.logb 3 (B : ℝ) = Real.logb 3 2 + (r : ℝ) := by
    have hB_cast : (B : ℝ) = 2 * (3 : ℝ) ^ r := by
      dsimp [B]
      push_cast
      rfl
    rw [hB_cast, Real.logb_mul (by norm_num) h3r_pos.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  have hlog2_pos : 0 < Real.logb 3 2 := Real.logb_pos (by norm_num) (by norm_num)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hsr_le : (s : ℝ) * (r : ℝ) ≤ Real.logb 3 (p : ℝ) := by
    calc
      (s : ℝ) * (r : ℝ) ≤ (s : ℝ) * (Real.logb 3 2 + (r : ℝ)) := by
        nlinarith
      _ = Real.logb 3 ((B : ℝ) ^ s) := by
        rw [Real.logb_pow, hlogB]
      _ ≤ Real.logb 3 (p : ℝ) := hlog_le
  exact (le_div_iff₀ hr_pos).mpr hsr_le

/-- Straus's asymptotic upper bound on `maxSymUniqueDiffCard`: for every `ε > 0`, there exists a
constant `C` such that `(maxSymUniqueDiffCard p : ℝ) ≤ (2 + ε) * Real.logb 3 p` for every prime
`p > C`. -/
theorem maxSymUniqueDiffCard_le_two_add_mul_logb {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ p : ℕ, p.Prime → C < (p : ℝ) →
      (maxSymUniqueDiffCard p : ℝ) ≤ (2 + ε) * Real.logb 3 (p : ℝ) := by
  obtain ⟨r0, hr0⟩ := exists_nat_gt (4 / ε)
  let r : ℕ := max 1 r0
  have hr1 : 1 ≤ r := le_max_left 1 r0
  have hr_gt : 4 / ε < (r : ℝ) := by
    have hle : (r0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right 1 r0
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  let K : ℝ := 4 * (3 : ℝ) ^ r + 2 * (r : ℝ) + 2
  have hK_pos : 0 < K := by
    dsimp [K]
    positivity
  let C : ℝ := max (4 * (3 : ℝ) ^ r) ((3 : ℝ) ^ (2 * K / ε))
  refine ⟨C, fun p hp hCp ↦ ?_⟩
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hC1 : 4 * (3 : ℝ) ^ r < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hCp
  have hbig : 4 * 3 ^ r ≤ p := by
    have hlt : ((4 * 3 ^ r : ℕ) : ℝ) < (p : ℝ) := by simpa using hC1
    exact le_of_lt (Nat.cast_lt.mp hlt)
  have hC2 : (3 : ℝ) ^ (2 * K / ε) < (p : ℝ) := lt_of_le_of_lt (le_max_right _ _) hCp
  have hlog_gt : 2 * K / ε < Real.logb 3 (p : ℝ) :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) hp_pos).mpr hC2
  have hlog_pos : 0 < Real.logb 3 (p : ℝ) := lt_trans (by positivity) hlog_gt
  have hK_le : K ≤ (ε / 2) * Real.logb 3 (p : ℝ) := by
    have hmul : 2 * K < Real.logb 3 (p : ℝ) * ε := (div_lt_iff₀ hε).mp hlog_gt
    linarith
  obtain ⟨A, hAne, hAsym, hAnot, hAcard⟩ :=
    exists_symmetric_not_hasUniqueDifference_card_le hp hr1 hbig
  have hg_lt : maxSymUniqueDiffCard p < A.card :=
    (maxSymUniqueDiffCard_lt_iff hp_ge2).mpr ⟨A, hAne, hAsym, le_rfl, hAnot⟩
  have hg_le_nat : maxSymUniqueDiffCard p ≤
      2 * (r + 1) * Nat.log (2 * 3 ^ r) p + 4 * 3 ^ r + 2 * r + 2 :=
    le_trans (le_of_lt hg_lt) hAcard
  have hg_le_real : (maxSymUniqueDiffCard p : ℝ) ≤
      2 * ((r : ℝ) + 1) * (Nat.log (2 * 3 ^ r) p : ℝ) + K := by
    have hcast : ((2 * (r + 1) * Nat.log (2 * 3 ^ r) p + 4 * 3 ^ r + 2 * r + 2 : ℕ) : ℝ) =
        2 * ((r : ℝ) + 1) * (Nat.log (2 * 3 ^ r) p : ℝ) + K := by
      dsimp [K]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hg_le_nat
  have hs_le : (Nat.log (2 * 3 ^ r) p : ℝ) ≤ Real.logb 3 (p : ℝ) / (r : ℝ) :=
    nat_log_le_logb_three_div (by omega) hr1
  have hcoeff_lt : 2 * ((r : ℝ) + 1) / (r : ℝ) < 2 + ε / 2 := by
    have h4_lt : 4 < (r : ℝ) * ε := (div_lt_iff₀ hε).mp hr_gt
    have h2r_lt : 2 / (r : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hr_pos (by norm_num)]
      linarith
    have hsplit : 2 * ((r : ℝ) + 1) / (r : ℝ) = 2 + 2 / (r : ℝ) := by
      field_simp [hr_pos.ne']
    linarith
  have hterm1 : 2 * ((r : ℝ) + 1) * (Nat.log (2 * 3 ^ r) p : ℝ) ≤
      (2 + ε / 2) * Real.logb 3 (p : ℝ) := by
    calc
      2 * ((r : ℝ) + 1) * (Nat.log (2 * 3 ^ r) p : ℝ)
          ≤ 2 * ((r : ℝ) + 1) * (Real.logb 3 (p : ℝ) / (r : ℝ)) := by
            gcongr
      _ = (2 * ((r : ℝ) + 1) / (r : ℝ)) * Real.logb 3 (p : ℝ) := by ring
      _ ≤ (2 + ε / 2) * Real.logb 3 (p : ℝ) := by
            exact mul_le_mul_of_nonneg_right (le_of_lt hcoeff_lt) hlog_pos.le
  linarith

end Papers.arxiv_1902_05195
