module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Simon Rubinstein-Salzedo,
   "Diophantine Tuples over $\mathbb{Z}_p$", arXiv:1902.09048 (v1),
   https://arxiv.org/abs/1902.09048. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_1902_09048.Defs

import PaperLib.NumberTheory.LegendreSymbol.Stepanov

/-!
# Stepanov Character-Sum Bounds for Polynomials and Linear-Factor Products

This module derives finite-field quadratic character-sum bounds for squarefree monic polynomials
and products of distinct linear factors (`arXiv:1902.09048v1` §6) from Stepanov's multiplicity
method in PaperLib, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1902_09048.ringChar_ge_three_and_le_natCard`: $3 \le \mathrm{char}\,F \le |F|$
  in odd characteristic.
* `Papers.arxiv_1902_09048.abs_sum_quadraticChar_eval_le`: Weil-type bound
  $|\sum_{x \in F} \chi(f(x))| \le 12 d^2 \sqrt{|F|}$ for squarefree monic $f \in F[X]$ of degree
  $d \ge 1$ in odd characteristic.
* `Papers.arxiv_1902_09048.abs_sum_prod_quadraticChar_linear_le`: character-sum bound
  $|\sum_{x \in F} \prod_{i \in N} \chi(b_i x + r)| \le 12 |N|^2 \sqrt{|F|}$ for nonzero
  pairwise-distinct $b_i$ and $r \ne 0$.

## Source correspondence

* §6, Proof of Theorem 6.1 (`main.tex` lines 669–674): `abs_sum_quadraticChar_eval_le`,
  `abs_sum_prod_quadraticChar_linear_le`.
-/

public section

open Polynomial

namespace Papers.arxiv_1902_09048
/-- Auxiliary finite-field characteristic bound: in odd characteristic,
$3 \le \mathrm{char}\,F \le |F|$. -/
theorem ringChar_ge_three_and_le_natCard {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    3 ≤ ringChar F ∧ ringChar F ≤ Nat.card F := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
  have hcard : Nat.card F = (ringChar F) ^ (n : ℕ) := by
    rw [Nat.card_eq_fintype_card, hn]
  have hle : ringChar F ≤ Nat.card F := by
    rw [hcard]
    exact Nat.le_self_pow n.ne_zero (ringChar F)
  have hne0 : ringChar F ≠ 0 := by
    intro h0
    rw [h0, zero_pow n.ne_zero] at hcard
    exact Nat.card_pos.ne' hcard
  have hne1 : ringChar F ≠ 1 := CharP.ringChar_ne_one
  exact ⟨by omega, hle⟩

/-- Weil-type polynomial quadratic character-sum bound via Stepanov's multiplicity method: over a
finite field $F$ of odd characteristic, for any monic non-square polynomial $f \in F[X]$ of degree
$d = \deg f \ge 1$, $|\sum_{x \in F} \chi_F(f(x))| \le 12 d^2 \sqrt{|F|}$. -/
theorem abs_sum_quadraticChar_eval_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    (hd : 1 ≤ f.natDegree) :
    |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤
      12 * (f.natDegree : ℝ) ^ 2 * Real.sqrt (Fintype.card F : ℝ) := by
  classical
  set q : ℕ := Fintype.card F
  set d : ℕ := f.natDegree
  have hodd : Odd q := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)
  set E : ℕ := (q - 1) / 2
  have hq_eq : q = 2 * E + 1 := by obtain ⟨k, hk⟩ := hodd; omega
  have hq3 : 3 ≤ q := by
    obtain ⟨h3, hle⟩ := ringChar_ge_three_and_le_natCard hchar
    rw [Nat.card_eq_fintype_card] at hle
    exact h3.trans hle
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ q))
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  by_cases hE_small : E < 4 * d + 2
  · have hq_small : q ≤ 8 * d + 3 := by omega
    have htri : |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤ (q : ℝ) := by
      have hcast : (∑ x : F, quadraticChar F (f.eval x) : ℝ) =
          ∑ x : F, (quadraticChar F (f.eval x) : ℝ) := by simp
      rw [hcast]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ x ∈ (Finset.univ : Finset F), |(quadraticChar F (f.eval x) : ℝ)| ≤ 1 := by
        intro x _
        rcases quadraticChar_isQuadratic F (f.eval x) with h | h | h <;> simp [h]
      exact (Finset.sum_le_sum hterm).trans (by simp [q])
    have hq_sq_le : (q : ℝ) ≤ 12 * (d : ℝ) ^ 2 * Real.sqrt (q : ℝ) := by
      have hq_le_nat : q ≤ 12 * d ^ 2 := by nlinarith
      have hq_le_real : (q : ℝ) ≤ 12 * (d : ℝ) ^ 2 := by exact_mod_cast hq_le_nat
      calc (q : ℝ) ≤ 12 * (d : ℝ) ^ 2 := hq_le_real
        _ = (12 * (d : ℝ) ^ 2) * 1 := (mul_one _).symm
        _ ≤ 12 * (d : ℝ) ^ 2 * Real.sqrt (q : ℝ) := by
            exact mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)
    exact htri.trans hq_sq_le
  · push Not at hE_small
    set L : ℕ := Nat.sqrt (E / (4 * d + 2))
    set K : ℕ := E + 1 - d
    set M : ℕ := 2 * L - 1
    have hden_pos : 0 < 4 * d + 2 := by omega
    have hdiv_pos : 1 ≤ E / (4 * d + 2) := Nat.div_pos hE_small hden_pos
    have hL1 : 1 ≤ L := by
      simpa [L] using Nat.sqrt_le_sqrt hdiv_pos
    have hL_sq_le : (4 * d + 2) * L ^ 2 ≤ E := by
      have h1 : L ^ 2 ≤ E / (4 * d + 2) := by
        simpa [L, sq] using Nat.sqrt_le (E / (4 * d + 2))
      have h2 := Nat.mul_le_mul_left (4 * d + 2) h1
      exact h2.trans (Nat.mul_div_le E (4 * d + 2))
    have hE_lt_L1 : E < (4 * d + 2) * (L + 1) ^ 2 := by
      have h1 : E / (4 * d + 2) < (L + 1) ^ 2 := Nat.lt_succ_sqrt' (E / (4 * d + 2))
      have h2 : E / (4 * d + 2) + 1 ≤ (L + 1) ^ 2 := h1
      have h3 : E < (E / (4 * d + 2) + 1) * (4 * d + 2) :=
        (Nat.div_lt_iff_lt_mul hden_pos).mp (Nat.lt_succ_self _)
      calc E < (E / (4 * d + 2) + 1) * (4 * d + 2) := h3
        _ ≤ (L + 1) ^ 2 * (4 * d + 2) := Nat.mul_le_mul_right _ h2
        _ = (4 * d + 2) * (L + 1) ^ 2 := by ring
    have hK_add : K + d = E + 1 := Nat.sub_add_cancel (by omega)
    have hK1 : 1 ≤ K := by omega
    have hME : M ≤ E := by
      have hL2 : L ≤ L * L := Nat.le_mul_self L
      have h4d : 6 ≤ 4 * d + 2 := by omega
      have hM_le : 2 * L - 1 ≤ 2 * (L * L) := by omega
      have hmul_le : 2 * (L * L) ≤ (4 * d + 2) * L ^ 2 := by
        rw [sq]
        nlinarith
      exact hM_le.trans (hmul_le.trans hL_sq_le)
    have hKdeg : 2 * (K - 1) + d < q := by omega
    have hdim : M * (M * d + K + L) < 2 * L * K := by
      zify [show 1 ≤ M by omega, show 1 ≤ L by omega, show 1 ≤ K by omega]
      have hL_sq_z : ((4 * (d : ℤ) + 2) * (L : ℤ) ^ 2) ≤ (E : ℤ) := by exact_mod_cast hL_sq_le
      have hK_z : (K : ℤ) + (d : ℤ) = (E : ℤ) + 1 := by exact_mod_cast hK_add
      have hM_z : (M : ℤ) = 2 * (L : ℤ) - 1 := by omega
      have hL_z : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL1
      have hd_z : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      rw [hM_z]
      nlinarith
    let S₁ : Finset F := Finset.univ.filter fun x : F ↦ quadraticChar F (f.eval x) = 1
    let S₂ : Finset F := Finset.univ.filter fun x : F ↦ quadraticChar F (f.eval x) = -1
    let S₀ : Finset F := Finset.univ.filter fun x : F ↦ quadraticChar F (f.eval x) = 0
    have hst1 := Polynomial.stepanov_card_mul_le_of_forall_quadraticChar_eq
      hchar hf_monic hf_sq hL1 hK1 (by simpa [E, q] using hME) hdim (by simpa [q] using hKdeg)
      (ε := 1) (by decide)
    have hst2 := Polynomial.stepanov_card_mul_le_of_forall_quadraticChar_eq
      hchar hf_monic hf_sq hL1 hK1 (by simpa [E, q] using hME) hdim (by simpa [q] using hKdeg)
      (ε := -1) (by decide)
    have hrhs_eq : (L - 1) * q + E * d + K = M * E + E * d + L - d := by
      zify [show 1 ≤ L by omega, show d ≤ M * E + E * d + L by nlinarith]
      have hq_z : (q : ℤ) = 2 * (E : ℤ) + 1 := by exact_mod_cast hq_eq
      have hK_z : (K : ℤ) + (d : ℤ) = (E : ℤ) + 1 := by exact_mod_cast hK_add
      have hM_z : (M : ℤ) = 2 * (L : ℤ) - 1 := by omega
      rw [hM_z, hq_z]
      linarith
    change M * S₁.card ≤ (L - 1) * q + E * d + K at hst1
    change M * S₂.card ≤ (L - 1) * q + E * d + K at hst2
    have hS0_le : S₀.card ≤ d := by
      have hsub : S₀ ⊆ f.roots.toFinset := fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, mem_roots hf_monic.ne_zero, IsRoot.def]
        exact quadraticChar_eq_zero_iff.mp hx.2
      exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' f))
    have hpart : S₁.card + S₂.card + S₀.card = q := by
      have h12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have h120 : Disjoint (S₁ ∪ S₂) S₀ := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
         Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩
      have huniv : S₁ ∪ S₂ ∪ S₀ = Finset.univ := by
        ext x
        simp only [S₁, S₂, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases quadraticChar_isQuadratic F (f.eval x) with h | h | h <;> simp [h]
      rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h120,
        huniv, Finset.card_univ]
    have hsum_eq : ∑ x : F, quadraticChar F (f.eval x) = (S₁.card : ℤ) - (S₂.card : ℤ) := by
      have h12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have h120 : Disjoint (S₁ ∪ S₂) S₀ := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
         Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩
      have huniv : (Finset.univ : Finset F) = S₁ ∪ S₂ ∪ S₀ := by
        ext x
        simp only [S₁, S₂, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, true_iff]
        rcases quadraticChar_isQuadratic F (f.eval x) with h | h | h <;> simp [h]
      rw [huniv, Finset.sum_union h120, Finset.sum_union h12]
      have hs1 : ∑ x ∈ S₁, quadraticChar F (f.eval x) = (S₁.card : ℤ) := by
        rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hs2 : ∑ x ∈ S₂, quadraticChar F (f.eval x) = -(S₂.card : ℤ) := by
        rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2]
        rw [Finset.sum_const, nsmul_eq_mul, mul_neg_one]
      have hs0 : ∑ x ∈ S₀, quadraticChar F (f.eval x) = 0 := by
        rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2]
        rw [Finset.sum_const, smul_zero]
      rw [hs1, hs2, hs0]
      ring
    have hM_pos : 1 ≤ M := by omega
    have hM_abs : (M : ℤ) * |(S₁.card : ℤ) - (S₂.card : ℤ)| ≤
        (2 * (E : ℤ) + (M : ℤ)) * (d : ℤ) := by
      have hst1' : (M : ℤ) * (S₁.card : ℤ) ≤
          (M : ℤ) * (E : ℤ) + (E : ℤ) * (d : ℤ) + (L : ℤ) - (d : ℤ) := by
        have := hrhs_eq ▸ hst1
        have hd_le : d ≤ M * E + E * d + L := by nlinarith
        zify [hd_le] at this
        exact this
      have hst2' : (M : ℤ) * (S₂.card : ℤ) ≤
          (M : ℤ) * (E : ℤ) + (E : ℤ) * (d : ℤ) + (L : ℤ) - (d : ℤ) := by
        have := hrhs_eq ▸ hst2
        have hd_le : d ≤ M * E + E * d + L := by nlinarith
        zify [hd_le] at this
        exact this
      have hpart_z : (S₁.card : ℤ) + (S₂.card : ℤ) + (S₀.card : ℤ) = 2 * (E : ℤ) + 1 := by
        exact_mod_cast hpart.trans hq_eq
      have hS0_z : (S₀.card : ℤ) ≤ (d : ℤ) := by exact_mod_cast hS0_le
      have hM_z : (M : ℤ) = 2 * (L : ℤ) - 1 := by omega
      have hM_pos_z : (0 : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.zero_le M
      have h1 : (M : ℤ) * ((S₁.card : ℤ) - (S₂.card : ℤ)) ≤ (2 * (E : ℤ) + (M : ℤ)) * (d : ℤ) := by
        have hsum_rel : (M : ℤ) * ((S₁.card : ℤ) - (S₂.card : ℤ)) =
            2 * ((M : ℤ) * (S₁.card : ℤ)) - (M : ℤ) * (2 * (E : ℤ) + 1 - (S₀.card : ℤ)) := by
          linear_combination -(M : ℤ) * hpart_z
        have hS0_mul : (M : ℤ) * (S₀.card : ℤ) ≤ (M : ℤ) * (d : ℤ) :=
          mul_le_mul_of_nonneg_left hS0_z hM_pos_z
        have h2d : 2 * (L : ℤ) - 2 * (d : ℤ) - (M : ℤ) ≤ 0 := by
          have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
          linarith only [hM_z, hd1]
        have h_est : 2 * ((M : ℤ) * (S₁.card : ℤ)) - (M : ℤ) * (2 * (E : ℤ) + 1 - (S₀.card : ℤ)) ≤
            2 * ((M : ℤ) * (E : ℤ) + (E : ℤ) * (d : ℤ) + (L : ℤ) - (d : ℤ)) -
              (M : ℤ) * (2 * (E : ℤ) + 1) + (M : ℤ) * (d : ℤ) := by
          linarith only [hst1', hS0_mul]
        have h_simp : 2 * ((M : ℤ) * (E : ℤ) + (E : ℤ) * (d : ℤ) + (L : ℤ) - (d : ℤ)) -
              (M : ℤ) * (2 * (E : ℤ) + 1) + (M : ℤ) * (d : ℤ) ≤
            (2 * (E : ℤ) + (M : ℤ)) * (d : ℤ) := by
          have hex1 : 2 * ((M : ℤ) * (E : ℤ) + (E : ℤ) * (d : ℤ) + (L : ℤ) - (d : ℤ)) -
                (M : ℤ) * (2 * (E : ℤ) + 1) + (M : ℤ) * (d : ℤ) =
              2 * ((E : ℤ) * (d : ℤ)) + (2 * (L : ℤ) - 2 * (d : ℤ) - (M : ℤ)) +
                (M : ℤ) * (d : ℤ) := by ring
          have hex2 : (2 * (E : ℤ) + (M : ℤ)) * (d : ℤ) =
              2 * ((E : ℤ) * (d : ℤ)) + (M : ℤ) * (d : ℤ) := by ring
          linarith only [h2d, hex1, hex2]
        exact hsum_rel.symm ▸ (h_est.trans h_simp)
      have h2 : -((2 * (E : ℤ) + (M : ℤ)) * (d : ℤ)) ≤
          (M : ℤ) * ((S₁.card : ℤ) - (S₂.card : ℤ)) := by
        have hsum_rel : (M : ℤ) * ((S₁.card : ℤ) - (S₂.card : ℤ)) =
            (M : ℤ) * (2 * (E : ℤ) + 1 - (S₀.card : ℤ)) - 2 * ((M : ℤ) * (S₂.card : ℤ)) := by
          linear_combination (M : ℤ) * hpart_z
        have hS0_mul : (M : ℤ) * (S₀.card : ℤ) ≤ (M : ℤ) * (d : ℤ) :=
          mul_le_mul_of_nonneg_left hS0_z hM_pos_z
        have h2d : 2 * (L : ℤ) - 2 * (d : ℤ) - (M : ℤ) ≤ 0 := by
          have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
          linarith only [hM_z, hd1]
        have h_est : (M : ℤ) * (2 * (E : ℤ) + 1) - (M : ℤ) * (d : ℤ) -
              2 * ((M : ℤ) * (E : ℤ) + (E : ℤ) * (d : ℤ) + (L : ℤ) - (d : ℤ)) ≤
            (M : ℤ) * (2 * (E : ℤ) + 1 - (S₀.card : ℤ)) - 2 * ((M : ℤ) * (S₂.card : ℤ)) := by
          linarith only [hst2', hS0_mul]
        have h_simp : -((2 * (E : ℤ) + (M : ℤ)) * (d : ℤ)) ≤
            (M : ℤ) * (2 * (E : ℤ) + 1) - (M : ℤ) * (d : ℤ) -
              2 * ((M : ℤ) * (E : ℤ) + (E : ℤ) * (d : ℤ) + (L : ℤ) - (d : ℤ)) := by
          have hex1 : (M : ℤ) * (2 * (E : ℤ) + 1) - (M : ℤ) * (d : ℤ) -
                2 * ((M : ℤ) * (E : ℤ) + (E : ℤ) * (d : ℤ) + (L : ℤ) - (d : ℤ)) =
              -(2 * ((E : ℤ) * (d : ℤ))) - (2 * (L : ℤ) - 2 * (d : ℤ) - (M : ℤ)) -
                (M : ℤ) * (d : ℤ) := by ring
          have hex2 : -((2 * (E : ℤ) + (M : ℤ)) * (d : ℤ)) =
              -(2 * ((E : ℤ) * (d : ℤ))) - (M : ℤ) * (d : ℤ) := by ring
          linarith only [h2d, hex1, hex2]
        exact hsum_rel.symm ▸ (h_simp.trans h_est)
      rw [← abs_of_nonneg hM_pos_z, ← abs_mul, abs_le]
      rw [abs_of_nonneg hM_pos_z]
      exact ⟨h2, h1⟩
    have hE_sq_nat : 4 * E ^ 2 ≤ 121 * d ^ 2 * q * M ^ 2 := by
      have hL_three : L + 1 ≤ 3 * M := by omega
      have hE_lt_mul : E < 9 * M ^ 2 * (4 * d + 2) := by
        calc E < (4 * d + 2) * (L + 1) ^ 2 := hE_lt_L1
          _ ≤ (4 * d + 2) * (3 * M) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_three 2)
          _ = 9 * M ^ 2 * (4 * d + 2) := by ring
      have h4d2 : 4 * d + 2 ≤ 6 * d := by omega
      have h2Eq : 2 * E ≤ q := by omega
      have hd_le_sq : d ≤ d ^ 2 := by rw [sq]; exact Nat.le_mul_self d
      calc 4 * E ^ 2 = 2 * E * (2 * E) := by ring
        _ ≤ q * (2 * (9 * M ^ 2 * (4 * d + 2))) := Nat.mul_le_mul h2Eq (by omega)
        _ ≤ q * (2 * (9 * M ^ 2 * (6 * d))) :=
            Nat.mul_le_mul_left q (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h4d2))
        _ = 108 * d * (q * M ^ 2) := by ring
        _ ≤ 121 * d ^ 2 * (q * M ^ 2) :=
            Nat.mul_le_mul_right (q * M ^ 2) (by nlinarith only [hd_le_sq])
        _ = 121 * d ^ 2 * q * M ^ 2 := by ring
    have h2E_real : 2 * (E : ℝ) ≤ 11 * (d : ℝ) * (M : ℝ) * Real.sqrt (q : ℝ) := by
      have hcast : (4 : ℝ) * (E : ℝ) ^ 2 ≤
          121 * (d : ℝ) ^ 2 * (q : ℝ) * (M : ℝ) ^ 2 := by
        exact_mod_cast hE_sq_nat
      have hsq : (2 * (E : ℝ)) ^ 2 ≤ (11 * (d : ℝ) * (M : ℝ) * Real.sqrt (q : ℝ)) ^ 2 := by
        calc (2 * (E : ℝ)) ^ 2 = 4 * (E : ℝ) ^ 2 := by ring
          _ ≤ 121 * (d : ℝ) ^ 2 * (q : ℝ) * (M : ℝ) ^ 2 := hcast
          _ = 121 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * (Real.sqrt (q : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt hq_pos.le]; ring
          _ = (11 * (d : ℝ) * (M : ℝ) * Real.sqrt (q : ℝ)) ^ 2 := by ring
      have hnonneg : 0 ≤ 11 * (d : ℝ) * (M : ℝ) * Real.sqrt (q : ℝ) := by positivity
      exact le_of_sq_le_sq hsq hnonneg
    have hM_pos_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM_abs_real : (M : ℝ) * |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤
        (M : ℝ) * (12 * (d : ℝ) ^ 2 * Real.sqrt (q : ℝ)) := by
      have h1 : ((M : ℤ) * |(S₁.card : ℤ) - (S₂.card : ℤ)| : ℝ) ≤
          (((2 * (E : ℤ) + (M : ℤ)) * (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast hM_abs
      have hsum_real :
          (∑ x : F, quadraticChar F (f.eval x) : ℝ) = (S₁.card : ℝ) - (S₂.card : ℝ) := by
        exact_mod_cast hsum_eq
      rw [hsum_real]
      push_cast at h1
      have hstep :
          (M : ℝ) * |(S₁.card : ℝ) - (S₂.card : ℝ)| ≤ (2 * (E : ℝ) + (M : ℝ)) * (d : ℝ) := by
        simpa [abs_mul, abs_of_pos hM_pos_real] using h1
      have hM_bound : (M : ℝ) ≤ 1 * (d : ℝ) * (M : ℝ) * Real.sqrt (q : ℝ) := by
        have hMd : (M : ℝ) ≤ (d : ℝ) * (M : ℝ) :=
          le_mul_of_one_le_left hM_pos_real.le hd_real
        have hMds : (d : ℝ) * (M : ℝ) ≤ (d : ℝ) * (M : ℝ) * Real.sqrt (q : ℝ) :=
          le_mul_of_one_le_right (mul_nonneg (by positivity) hM_pos_real.le) hsqrt_ge1
        linarith only [hMd, hMds]
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
      calc (M : ℝ) * |(S₁.card : ℝ) - (S₂.card : ℝ)|
          ≤ (2 * (E : ℝ) + (M : ℝ)) * (d : ℝ) := hstep
        _ ≤ (11 * (d : ℝ) * (M : ℝ) * Real.sqrt (q : ℝ) + (M : ℝ)) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right (add_le_add_left h2E_real _) hd_nn
        _ ≤ (11 * (d : ℝ) * (M : ℝ) * Real.sqrt (q : ℝ) +
              1 * (d : ℝ) * (M : ℝ) * Real.sqrt (q : ℝ)) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right (add_le_add_right hM_bound _) hd_nn
        _ = (M : ℝ) * (12 * (d : ℝ) ^ 2 * Real.sqrt (q : ℝ)) := by ring
    exact le_of_mul_le_mul_left hM_abs_real hM_pos_real

/-- Product of distinct nonzero linear factors: over a finite field $F$ of odd characteristic, for
any nonempty $N \subseteq \mathrm{Fin}\,m$, $r \ne 0$, and $b : \mathrm{Fin}\,m \to F$ that is
nonzero and injective on $N$,
$|\sum_{x \in F} \prod_{i \in N} \chi_F(b_i x + r)| \le 12 |N|^2 \sqrt{|F|}$. -/
theorem abs_sum_prod_quadraticChar_linear_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {m : ℕ} {N : Finset (Fin m)} (hN : N.Nonempty)
    {b : Fin m → F} (hb_nz : ∀ i ∈ N, b i ≠ 0) (hb_inj : (N : Set (Fin m)).InjOn b)
    {r : F} (hr : r ≠ 0) :
    |(∑ x : F, ∏ i ∈ N, quadraticChar F (b i * x + r) : ℝ)| ≤
      12 * (N.card : ℝ) ^ 2 * Real.sqrt (Fintype.card F : ℝ) := by
  let c : Fin m → F := fun i ↦ -r * (b i)⁻¹
  let f : F[X] := ∏ i ∈ N, (X - C (c i))
  have hf_monic : f.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (c i)
  have hc_inj : ∀ i ∈ N, ∀ j ∈ N, c i = c j → i = j := by
    intro i hi j hj hcij
    have hinv : (b i)⁻¹ = (b j)⁻¹ := mul_left_cancel₀ (neg_ne_zero.mpr hr) hcij
    exact hb_inj hi hj (inv_injective hinv)
  have hf_sep : f.Separable := Polynomial.separable_prod_X_sub_C_iff'.mpr hc_inj
  have hf_deg : f.natDegree = N.card := by
    dsimp [f]
    rw [natDegree_prod _ _ fun i _ ↦ X_sub_C_ne_zero (c i)]
    simp
  have hf_sq : ¬ IsSquare f :=
    Polynomial.Separable.not_isSquare_of_one_le_natDegree hf_sep
      (by rw [hf_deg]; exact hN.card_pos)
  let B : F := ∏ i ∈ N, b i
  have hB_nz : B ≠ 0 := Finset.prod_ne_zero_iff.mpr hb_nz
  have hχB : |(quadraticChar F B : ℝ)| = 1 := by
    rcases quadraticChar_dichotomy hB_nz with h | h <;> simp [h]
  have hprod_eq (x : F) :
      (∏ i ∈ N, (b i * x + r)) = B * f.eval x := by
    dsimp [B, f]
    rw [eval_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [eval_sub, eval_X, eval_C, c]
    have hbi := hb_nz i hi
    field_simp [hbi]
    ring
  have hsum_eq :
      (∑ x : F, ∏ i ∈ N, quadraticChar F (b i * x + r) : ℝ) =
        (quadraticChar F B : ℝ) * (∑ x : F, quadraticChar F (f.eval x) : ℝ) := by
    have hterm (x : F) :
        ∏ i ∈ N, quadraticChar F (b i * x + r) =
          quadraticChar F B * quadraticChar F (f.eval x) := by
      rw [← map_prod (quadraticChar F), hprod_eq x, map_mul]
    have h1 : (∑ x : F, ∏ i ∈ N, quadraticChar F (b i * x + r)) =
        quadraticChar F B * ∑ x : F, quadraticChar F (f.eval x) := by
      simp_rw [hterm, ← Finset.mul_sum]
    exact_mod_cast h1
  rw [hsum_eq, abs_mul, hχB, one_mul, ← hf_deg]
  exact abs_sum_quadraticChar_eval_le hchar hf_monic hf_sq (by rw [hf_deg]; exact hN.card_pos)


end Papers.arxiv_1902_09048
