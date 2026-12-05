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
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Embedding.Basic
public import Papers.arxiv_1902_05195.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic
import Papers.arxiv_1902_05195.GramVolume
import Papers.arxiv_1902_05195.LinearSystem
import Papers.arxiv_1902_05195.StrausBound
import Papers.arxiv_1902_05195.TypeOneGraph

/-!
# Main Theorem, Sharpness Corollary, and Parity Refinement

This module completes the proof of the main theorem of *Unique Differences in Symmetric Subsets
of $\mathbb{F}_p$*, proves the repaired sharpness corollary for all odd primes together with the
explicit counterexample at $p = 2$, and establishes the parity-refined bound when $0 \notin A$.

## Main declarations

- `Papers.arxiv_1902_05195.abs_det_submatrix_le_three_pow`: every $r \times r$ submatrix $N$ of
  a coefficient matrix $M$ satisfies $|\det(N)| \le 3^r$ whenever $3^m + 1 < 2p$.
- `Papers.arxiv_1902_05195.hasUniqueDifference_of_card_sdiff_zero_le`: main theorem asserting
  that every nonempty symmetric subset $A \subseteq \mathbb{F}_p$ ($p \ge 5$ prime) with
  $|A \setminus \{0\}| \le 2 \log_3(p)$ has a unique difference.
- `Papers.arxiv_1902_05195.two_dvd_det_of_isCoeffMatrix_zero_notMem`: when $0 \notin A$, every
  row sum of $M$ is even and therefore $2 \mid \det(M)$.
- `Papers.arxiv_1902_05195.hasUniqueDifference_of_zero_notMem_of_pow_lt_sq`: parity refinement
  showing that a nonempty symmetric subset $A \subseteq \mathbb{F}_p$ ($p \ge 5$ prime) with
  $0 \notin A$ and $3^{|A| - 1} < p^2$ has a unique difference.
- `Papers.arxiv_1902_05195.maxSymUniqueDiffCard_three_eq_two`,
  `Papers.arxiv_1902_05195.two_mul_logb_le_maxSymUniqueDiffCard`,
  `Papers.arxiv_1902_05195.sharpness_maxSymUniqueDiffCard`: repaired sharpness corollary giving
  $g(p) \ge 2 \log_3(p)$ for every odd prime $p$ and $g(p) \le (2 + \varepsilon) \log_3(p)$ for
  all sufficiently large primes $p$.
- `Papers.arxiv_1902_05195.maxSymUniqueDiffCard_two_eq_one`,
  `Papers.arxiv_1902_05195.maxSymUniqueDiffCard_two_lt_two_mul_logb`,
  `Papers.arxiv_1902_05195.not_forall_prime_two_mul_logb_le_maxSymUniqueDiffCard`: explicit
  counterexample at $p = 2$, where $g(2) = 1 < 2 \log_3(2) \approx 1.2619$.

## Source correspondence

Corresponds to Section 1 (Theorem 1.2 and Corollary 1.3) and Section 6 (Proof of Theorem 1.2,
Eq. (19)) of `arXiv:1902.05195v1`. All results are proved under standard Lean axioms. At $p = 2$,
$g(2) = 1 < 2\log_3(2)$ (`maxSymUniqueDiffCard_two_lt_two_mul_logb`), while the bound
$g(p) \ge 2\log_3(p)$ holds for every odd prime $p$ (`two_mul_logb_le_maxSymUniqueDiffCard`).
-/

public section

namespace Papers.arxiv_1902_05195

open scoped Matrix

/-! ### Part 1: Row-norm, Laplace-expansion, and submatrix determinant bounds -/

private lemma sum_comp_embedding_le {d m : ℕ} (κ : Fin d ↪ Fin m) {f : Fin m → ℝ}
    (hf : ∀ c : Fin m, 0 ≤ f c) :
    ∑ k : Fin d, f (κ k) ≤ ∑ c : Fin m, f c := by
  classical
  calc ∑ k : Fin d, f (κ k)
      = ∑ c ∈ Finset.univ.image κ, f c := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ κ.injective hab)]
    _ ≤ ∑ c : Fin m, f c :=
          Finset.sum_le_univ_sum_of_nonneg hf

private lemma isTypeTwoRowAt_sum_sq_le_six {m : ℕ} {hasZero : Prop} {u : Fin m} {v : Fin m → ℤ}
    (hv : IsTypeTwoRowAt hasZero u v) :
    ∑ c : Fin m, (v c : ℝ) ^ 2 ≤ 6 := by
  rcases isTypeTwoRowAt_iff.mp hv with
      ⟨-, j, s, -, hs, rfl⟩ | ⟨j, l, s, t, -, -, -, hs, ht, rfl⟩
  · have hpt : ∀ c : Fin m,
        ((if c = u then (2 : ℤ) else if c = j then s else 0 : ℤ) : ℝ) ^ 2 ≤
          (if c = u then (4 : ℝ) else 0) + (if c = j then (1 : ℝ) else 0) := by
      intro c
      rcases hs with rfl | rfl <;> split_ifs <;> norm_num
    calc ∑ c : Fin m, ((if c = u then (2 : ℤ) else if c = j then s else 0 : ℤ) : ℝ) ^ 2
        ≤ ∑ c : Fin m, ((if c = u then (4 : ℝ) else 0) + (if c = j then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun c _ ↦ hpt c
      _ = (∑ c : Fin m, if c = u then (4 : ℝ) else 0) +
            (∑ c : Fin m, if c = j then (1 : ℝ) else 0) := Finset.sum_add_distrib
      _ = 4 + 1 := by simp
      _ ≤ 6 := by norm_num
  · have hpt : ∀ c : Fin m,
        ((if c = u then (2 : ℤ) else if c = j then s else if c = l then t else 0 : ℤ) : ℝ) ^ 2 ≤
          (if c = u then (4 : ℝ) else 0) + (if c = j then (1 : ℝ) else 0) +
            (if c = l then (1 : ℝ) else 0) := by
      intro c
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> split_ifs <;> norm_num
    calc ∑ c : Fin m,
            ((if c = u then (2 : ℤ) else if c = j then s else if c = l then t else 0 : ℤ) :
              ℝ) ^ 2
        ≤ ∑ c : Fin m,
            ((if c = u then (4 : ℝ) else 0) + (if c = j then (1 : ℝ) else 0) +
              (if c = l then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun c _ ↦ hpt c
      _ = (∑ c : Fin m, if c = u then (4 : ℝ) else 0) +
            (∑ c : Fin m, if c = j then (1 : ℝ) else 0) +
            (∑ c : Fin m, if c = l then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = 4 + 1 + 1 := by simp
      _ ≤ 6 := by norm_num

private lemma non_typeOne_submatrix_row_sum_sq_le_six {d m : ℕ} {hasZero : Prop}
    {u : Fin m} {v : Fin m → ℤ}
    (hv : IsTypeOneRowAt u v ∨ IsTypeTwoRowAt hasZero u v)
    (κ : Fin d ↪ Fin m)
    (hnot1 : ¬ IsTypeOneRow (fun k : Fin d ↦ v (κ k)))
    (hnot3 : ¬ IsTypeThreeRow (fun k : Fin d ↦ v (κ k))) :
    ∑ k : Fin d, (v (κ k) : ℝ) ^ 2 ≤ 6 := by
  rcases hv with h1 | h2
  · obtain ⟨j, s, hju, hs, rfl⟩ := isTypeOneRowAt_iff.mp h1
    by_cases hu : u ∈ Set.range κ
    · obtain ⟨k₁, hk₁⟩ := hu
      by_cases hj : j ∈ Set.range κ
      · obtain ⟨k₂, hk₂⟩ := hj
        exfalso
        apply hnot1
        rw [isTypeOneRow_iff]
        refine ⟨k₁, isTypeOneRowAt_iff.mpr ⟨k₂, s, ?_, hs, ?_⟩⟩
        · intro heq
          apply hju
          rw [← hk₂, ← hk₁, heq]
        · funext k
          have h1k : κ k = u ↔ k = k₁ := by
            rw [← hk₁]
            exact κ.injective.eq_iff
          have h2k : κ k = j ↔ k = k₂ := by
            rw [← hk₂]
            exact κ.injective.eq_iff
          simp only [h1k, h2k]
      · exfalso
        apply hnot3
        rw [isTypeThreeRow_iff]
        refine ⟨k₁, ?_⟩
        funext k
        have h1k : κ k = u ↔ k = k₁ := by
          rw [← hk₁]
          exact κ.injective.eq_iff
        have h2k : κ k ≠ j := fun h ↦ hj ⟨k, h⟩
        simp only [h1k, h2k, ↓reduceIte]
    · have hpt : ∀ k : Fin d,
          ((if κ k = u then (3 : ℤ) else if κ k = j then s else 0 : ℤ) : ℝ) ^ 2 =
            (if κ k = j then (1 : ℝ) else 0) := by
        intro k
        have hku : κ k ≠ u := fun h ↦ hu ⟨k, h⟩
        rcases hs with rfl | rfl <;> split_ifs <;> simp_all
      calc ∑ k : Fin d,
              ((if κ k = u then (3 : ℤ) else if κ k = j then s else 0 : ℤ) : ℝ) ^ 2
          = ∑ k : Fin d, (if κ k = j then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun k _ ↦ hpt k
        _ ≤ ∑ c : Fin m, (if c = j then (1 : ℝ) else 0) :=
            sum_comp_embedding_le (f := fun c : Fin m ↦ if c = j then (1 : ℝ) else 0) κ
              (fun c ↦ by split_ifs <;> norm_num)
        _ = 1 := by simp
        _ ≤ 6 := by norm_num
  · calc ∑ k : Fin d, (v (κ k) : ℝ) ^ 2
        ≤ ∑ c : Fin m, (v c : ℝ) ^ 2 :=
            sum_comp_embedding_le (f := fun c : Fin m ↦ (v c : ℝ) ^ 2) κ (fun _ ↦ sq_nonneg _)
      _ ≤ 6 := isTypeTwoRowAt_sum_sq_le_six h2

private lemma typeOne_submatrix_row_extract {p d m : ℕ}
    {A : Finset (ZMod p)} {a : Fin m → ZMod p} {M : Matrix (Fin m) (Fin m) ℤ}
    (hM : IsCoeffMatrix A a M) (ρ κ : Fin d ↪ Fin m) {i : Fin d}
    (hi : IsTypeOneRow (M.submatrix ρ κ i)) :
    ∃ (j : Fin m) (s : ℤ), j ≠ ρ i ∧ (s = 1 ∨ s = -1) ∧
      M (ρ i) = (fun c ↦ if c = ρ i then 3 else if c = j then s else 0) ∧
      ρ i ∈ Set.range κ ∧ j ∈ Set.range κ ∧
      (3 : ZMod p) * a (ρ i) + (s : ZMod p) * a j = 0 := by
  obtain ⟨-, heqM, hrowsM⟩ := isCoeffMatrix_iff.mp hM
  obtain ⟨k₁, h1N⟩ := isTypeOneRow_iff.mp hi
  obtain ⟨k₂, s', hk₂₁, hs', hrowN⟩ := isTypeOneRowAt_iff.mp h1N
  have hval1 : M (ρ i) (κ k₁) = 3 := by
    have := congrFun hrowN k₁
    simpa [Matrix.submatrix_apply] using this
  have hval2 : M (ρ i) (κ k₂) = s' := by
    have := congrFun hrowN k₂
    simpa [Matrix.submatrix_apply, hk₂₁] using this
  have hMtype1 : IsTypeOneRowAt (ρ i) (M (ρ i)) := by
    rcases hrowsM (ρ i) with h1 | h2
    · exact h1
    · exfalso
      rcases isTypeTwoRowAt_iff.mp h2 with
          ⟨-, j, s, -, hs, hMv⟩ | ⟨j, l, s, t, -, -, -, hs, ht, hMv⟩
      · have h3 : (if κ k₁ = ρ i then (2 : ℤ) else if κ k₁ = j then s else 0) = 3 := by
          simpa [hMv] using hval1
        rcases hs with rfl | rfl <;> split_ifs at h3 <;> omega
      · have h3 : (if κ k₁ = ρ i then (2 : ℤ) else if κ k₁ = j then s
            else if κ k₁ = l then t else 0) = 3 := by
          simpa [hMv] using hval1
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> split_ifs at h3 <;> omega
  obtain ⟨j, s, hju, hs, hMv⟩ := isTypeOneRowAt_iff.mp hMtype1
  have hk₁_eq : κ k₁ = ρ i := by
    have h3 : (if κ k₁ = ρ i then (3 : ℤ) else if κ k₁ = j then s else 0) = 3 := by
      simpa [hMv] using hval1
    by_contra hne
    rcases hs with rfl | rfl <;> split_ifs at h3 <;> omega
  have hk₂_ne : κ k₂ ≠ ρ i := by
    rw [← hk₁_eq]
    exact fun h ↦ hk₂₁ (κ.injective h)
  have hk₂_eq : κ k₂ = j := by
    have h2 : (if κ k₂ = ρ i then (3 : ℤ) else if κ k₂ = j then s else 0) = s' := by
      simpa [hMv] using hval2
    by_contra hne
    rcases hs' with rfl | rfl <;> split_ifs at h2 <;> omega
  have heq : (3 : ZMod p) * a (ρ i) + (s : ZMod p) * a j = 0 := by
    have hsum := heqM (ρ i)
    rw [hMv] at hsum
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun c : Fin m ↦
        ((if c = ρ i then (3 : ℤ) else if c = j then s else 0 : ℤ) : ZMod p) * a c)
      (Finset.mem_univ (ρ i))
    rw [← hsplit] at hsum
    simp only [↓reduceIte, Int.cast_ofNat] at hsum
    have hj_mem : j ∈ Finset.univ.erase (ρ i) := Finset.mem_erase.mpr ⟨hju, Finset.mem_univ j⟩
    have hrest :
        (∑ c ∈ Finset.univ.erase (ρ i),
          ((if c = ρ i then (3 : ℤ) else if c = j then s else 0 : ℤ) : ZMod p) * a c) =
          (s : ZMod p) * a j := by
      rw [Finset.sum_eq_single j]
      · simp [hju]
      · intro c hc hcj
        have hcu : c ≠ ρ i := (Finset.mem_erase.mp hc).1
        simp [hcu, hcj]
      · intro h
        exact absurd hj_mem h
    rw [hrest] at hsum
    exact hsum
  exact ⟨j, s, hju, hs, hMv, ⟨k₁, hk₁_eq⟩, ⟨k₂, hk₂_eq⟩, heq⟩

private lemma abs_det_of_isTypeThreeRow {r : ℕ} {N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ}
    {i₀ j₀ : Fin (r + 1)} (hrow : N i₀ = fun k ↦ if k = j₀ then 3 else 0) :
    |N.det| = 3 * |(N.submatrix i₀.succAbove j₀.succAbove).det| := by
  rw [Matrix.det_succ_row N i₀]
  have hsum :
      (∑ j : Fin (r + 1),
          (-1 : ℤ) ^ ((i₀ : ℕ) + (j : ℕ)) * N i₀ j *
            (N.submatrix i₀.succAbove j.succAbove).det) =
        (-1 : ℤ) ^ ((i₀ : ℕ) + (j₀ : ℕ)) * 3 *
          (N.submatrix i₀.succAbove j₀.succAbove).det := by
    rw [Finset.sum_eq_single j₀]
    · have hval : N i₀ j₀ = 3 := by simp [hrow]
      rw [hval]
    · intro j _ hjj₀
      have hval : N i₀ j = 0 := by simp [hrow, hjj₀]
      rw [hval, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  rw [hsum, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  norm_num

private lemma typeOne_gram_algebra_le {d k t : ℕ} (hkd : k ≤ d) (htk : t ≤ k)
    (htdk : t ≤ d - k) :
    (11 : ℝ) ^ t * (9 : ℝ) ^ (k - t) * (6 : ℝ) ^ (d - k) ≤ ((3 : ℝ) ^ d) ^ 2 := by
  have h1 : (11 : ℝ) ^ t * (9 : ℝ) ^ (k - t) = (11 / 9 : ℝ) ^ t * (9 : ℝ) ^ k := by
    have h9 : (9 : ℝ) ^ k = (9 : ℝ) ^ (k - t) * (9 : ℝ) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel htk]
    rw [div_pow, h9]
    field_simp
  have h2 : (11 / 9 : ℝ) ^ t ≤ (11 / 9 : ℝ) ^ (d - k) :=
    pow_le_pow_right₀ (by norm_num) htdk
  have h3 : ((11 / 9 : ℝ) * 6) ^ (d - k) ≤ (9 : ℝ) ^ (d - k) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (d - k)
  calc (11 : ℝ) ^ t * (9 : ℝ) ^ (k - t) * (6 : ℝ) ^ (d - k)
      = (11 / 9 : ℝ) ^ t * (9 : ℝ) ^ k * (6 : ℝ) ^ (d - k) := by rw [h1]
    _ ≤ (11 / 9 : ℝ) ^ (d - k) * (9 : ℝ) ^ k * (6 : ℝ) ^ (d - k) := by gcongr
    _ = ((11 / 9 : ℝ) * 6) ^ (d - k) * (9 : ℝ) ^ k := by
        rw [mul_pow]
        ring
    _ ≤ (9 : ℝ) ^ (d - k) * (9 : ℝ) ^ k := by gcongr
    _ = (9 : ℝ) ^ ((d - k) + k) := (pow_add (9 : ℝ) (d - k) k).symm
    _ = (9 : ℝ) ^ d := by rw [Nat.sub_add_cancel hkd]
    _ = ((3 : ℝ) ^ d) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num

private lemma abs_det_submatrix_le_three_pow_of_no_typeThree {p m d : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) {A : Finset (ZMod p)} {a : Fin m → ZMod p} {M : Matrix (Fin m) (Fin m) ℤ}
    (hM : IsCoeffMatrix A a M) (hbound : 3 ^ m + 1 < 2 * p)
    (ρ κ : Fin d ↪ Fin m) (hno3 : ∀ i : Fin d, ¬ IsTypeThreeRow (M.submatrix ρ κ i)) :
    |(M.submatrix ρ κ).det| ≤ 3 ^ d := by
  classical
  set N : Matrix (Fin d) (Fin d) ℤ := M.submatrix ρ κ
  obtain ⟨hrep, -, hrowsM⟩ := isCoeffMatrix_iff.mp hM
  obtain ⟨ha0, -, hadist, -⟩ := isSymRep_iff.mp hrep
  set I_sub : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ IsTypeOneRow (N i))
  set C_sub : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ ¬ IsTypeOneRow (N i))
  set I : Finset (Fin m) := I_sub.image ρ
  have hI_card : I.card = I_sub.card := Finset.card_image_of_injective I_sub ρ.injective
  have hcard_add : I_sub.card + C_sub.card = d := by
    have hdisj : Disjoint I_sub C_sub := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hun : I_sub ∪ C_sub = Finset.univ := by
      ext i
      simp only [I_sub, C_sub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
  have hId : I.card ≤ d := by omega
  have hC_card : C_sub.card = d - I.card := by omega
  have hex : ∀ u : Fin m, ∃ (j : Fin m) (sv : ℤ), u ∈ I →
      j ≠ u ∧ (sv = 1 ∨ sv = -1) ∧
      M u = (fun c ↦ if c = u then 3 else if c = j then sv else 0) ∧
      u ∈ Set.range κ ∧ j ∈ Set.range κ ∧
      (3 : ZMod p) * a u + (sv : ZMod p) * a j = 0 := by
    intro u
    by_cases hu : u ∈ I
    · obtain ⟨i, hi_sub, rfl⟩ := Finset.mem_image.mp hu
      have hi1 : IsTypeOneRow (N i) := (Finset.mem_filter.mp hi_sub).2
      obtain ⟨j, sv, hju, hsv, hMu, hρ_ran, hj_ran, heq⟩ :=
        typeOne_submatrix_row_extract hM ρ κ hi1
      exact ⟨j, sv, fun _ ↦ ⟨hju, hsv, hMu, hρ_ran, hj_ran, heq⟩⟩
    · exact ⟨u, 1, fun h ↦ absurd h hu⟩
  choose σ s hσs using hex
  have hσ_ne : ∀ u ∈ I, σ u ≠ u := fun u hu ↦ (hσs u hu).1
  have hs : ∀ u ∈ I, s u = 1 ∨ s u = -1 := fun u hu ↦ (hσs u hu).2.1
  have hMu : ∀ u ∈ I, M u = fun c ↦ if c = u then 3 else if c = σ u then s u else 0 :=
    fun u hu ↦ (hσs u hu).2.2.1
  have hI_ran : ∀ u ∈ I, u ∈ Set.range κ := fun u hu ↦ (hσs u hu).2.2.2.1
  have hσ_ran : ∀ u ∈ I, σ u ∈ Set.range κ := fun u hu ↦ (hσs u hu).2.2.2.2.1
  have heq : ∀ u ∈ I, (3 : ZMod p) * a u + (s u : ZMod p) * a (σ u) = 0 :=
    fun u hu ↦ (hσs u hu).2.2.2.2.2
  have hV_sub : I ∪ I.image σ ⊆ Finset.univ.image κ := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvI | hvσ
    · obtain ⟨k, hk⟩ := hI_ran v hvI
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
    · obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp hvσ
      obtain ⟨k, hk⟩ := hσ_ran u huI
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
  have hV_le : (I ∪ I.image σ).card ≤ d := by
    calc (I ∪ I.image σ).card
        ≤ (Finset.univ.image κ).card := Finset.card_le_card hV_sub
      _ = d := by rw [Finset.card_image_of_injective _ κ.injective, Finset.card_fin]
  set t : ℕ := (I ∪ I.image σ).card - I.card
  have htdI : t ≤ d - I.card := Nat.sub_le_sub_right hV_le I.card
  set B_full : Matrix I (Fin m) ℝ := Matrix.of fun u c ↦ typeOneRowVec u.1 (σ u.1) (s u.1) c
  obtain ⟨htI, hB_full_le⟩ :=
    det_typeOne_mul_transpose_le hp5 ha0 hadist hbound hσ_ne hs heq
  let N_R : Matrix (Fin d) (Fin d) ℝ := N.map (Int.castRingHom ℝ)
  let eI : Fin I_sub.card ≃ I_sub := I_sub.equivFin.symm
  let eC : Fin C_sub.card ≃ C_sub := C_sub.equivFin.symm
  let B : Matrix (Fin I_sub.card) (Fin d) ℝ := N_R.submatrix (fun i ↦ (eI i).1) id
  let C : Matrix (Fin C_sub.card) (Fin d) ℝ := N_R.submatrix (fun i ↦ (eC i).1) id
  let e_part : Fin d ≃ I_sub ⊕ C_sub :=
    { toFun := fun i ↦
        if hi : IsTypeOneRow (N i) then
          Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        else
          Sum.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
        · have h1 : IsTypeOneRow (N i) := (Finset.mem_filter.mp hi).2
          dsimp only [Sum.elim_inl]
          split_ifs
          rfl
        · have h1 : ¬ IsTypeOneRow (N i) := (Finset.mem_filter.mp hi).2
          dsimp only [Sum.elim_inr]
          split_ifs
          rfl }
  let e_row : Fin d ≃ Fin I_sub.card ⊕ Fin C_sub.card :=
    e_part.trans (I_sub.equivFin.sumCongr C_sub.equivFin)
  have hNR_eq : (Matrix.fromRows B C).submatrix e_row id = N_R := by
    ext i k
    simp only [Matrix.submatrix_apply, id_eq, e_row, Equiv.trans_apply, e_part, Equiv.coe_fn_mk]
    split_ifs with hi
    · simp [B, eI]
    · simp [C, eC]
  have hB_cols : (B_full.submatrix id κ * (B_full.submatrix id κ)ᵀ).det =
      (B_full * B_fullᵀ).det := by
    refine det_mul_transpose_submatrix_cols_eq B_full κ fun u c hc ↦ ?_
    have hcu : c ≠ u.1 := fun h ↦ hc (h ▸ hI_ran u.1 u.2)
    have hcσ : c ≠ σ u.1 := fun h ↦ hc (h ▸ hσ_ran u.1 u.2)
    simp [B_full, typeOneRowVec_apply, hcu, hcσ]
  let fρ : I_sub → I := fun i ↦ ⟨ρ i.1, Finset.mem_image_of_mem ρ i.2⟩
  have hfρ_bij : Function.Bijective fρ := by
    refine ⟨fun i₁ i₂ h ↦ Subtype.ext (ρ.injective (congrArg Subtype.val h)), fun u ↦ ?_⟩
    obtain ⟨i, hi, hρi⟩ := Finset.mem_image.mp u.2
    exact ⟨⟨i, hi⟩, Subtype.ext hρi⟩
  let eBI : Fin I_sub.card ≃ I := eI.trans (Equiv.ofBijective fρ hfρ_bij)
  have hB_eq : (B_full.submatrix id κ).submatrix eBI id = B := by
    ext k l
    have hval : (eBI k).1 = ρ (eI k).1 := rfl
    have hmem : ρ (eI k).1 ∈ I := Finset.mem_image_of_mem ρ (eI k).2
    have hrow := congrFun (hMu (ρ (eI k).1) hmem) (κ l)
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, B_full, B, N_R, N,
      Matrix.map_apply, Int.coe_castRingHom, hval, typeOneRowVec_apply]
    rw [hrow]
    split_ifs <;> simp
  have hB_det : (B * Bᵀ).det ≤ (11 : ℝ) ^ t * (9 : ℝ) ^ (I.card - t) := by
    rw [← hB_eq, det_mul_transpose_reindex_left eBI (B_full.submatrix id κ), hB_cols]
    exact hB_full_le
  have hC_det : (C * Cᵀ).det ≤ (6 : ℝ) ^ (d - I.card) := by
    calc (C * Cᵀ).det
        ≤ ∏ j : Fin C_sub.card, (∑ k : Fin d, C j k ^ 2) :=
          det_mul_transpose_le_prod_sq_norm C
      _ ≤ ∏ _j : Fin C_sub.card, (6 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            fun j _ ↦ ?_
          have hj_not1 : ¬ IsTypeOneRow (N (eC j).1) := (Finset.mem_filter.mp (eC j).2).2
          have hj_not3 : ¬ IsTypeThreeRow (N (eC j).1) := hno3 (eC j).1
          simpa [C, N_R, N] using
            non_typeOne_submatrix_row_sum_sq_le_six (hrowsM (ρ (eC j).1)) κ hj_not1 hj_not3
      _ = (6 : ℝ) ^ C_sub.card := by simp
      _ = (6 : ℝ) ^ (d - I.card) := by rw [hC_card]
  have hNR_sq : N_R.det ^ 2 ≤ ((3 : ℝ) ^ d) ^ 2 := by
    have hgram : N_R.det ^ 2 = (N_R * N_Rᵀ).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    calc N_R.det ^ 2
        = (N_R * N_Rᵀ).det := hgram
      _ = (Matrix.fromRows B C * (Matrix.fromRows B C)ᵀ).det := by
          rw [← hNR_eq, det_mul_transpose_reindex_left e_row (Matrix.fromRows B C)]
      _ ≤ (B * Bᵀ).det * (C * Cᵀ).det := det_mul_transpose_fromRows_le B C
      _ ≤ ((11 : ℝ) ^ t * (9 : ℝ) ^ (I.card - t)) * (6 : ℝ) ^ (d - I.card) :=
          mul_le_mul hB_det hC_det (det_mul_transpose_nonneg C) (by positivity)
      _ ≤ ((3 : ℝ) ^ d) ^ 2 := typeOne_gram_algebra_le hId htI htdI
  have hdet_cast : N_R.det = (N.det : ℝ) := by
    simpa [N_R] using ((Int.castRingHom ℝ).map_det N).symm
  have habs_R : |(N.det : ℝ)| ≤ (3 : ℝ) ^ d := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, ← hdet_cast]
    exact hNR_sq
  exact_mod_cast habs_R

/-- Every `r × r` submatrix `M.submatrix ρ κ` of a coefficient matrix `M` satisfies
`|(M.submatrix ρ κ).det| ≤ 3 ^ r` whenever `3 ^ m + 1 < 2 * p`. -/
theorem abs_det_submatrix_le_three_pow {p m r : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} {a : Fin m → ZMod p} {M : Matrix (Fin m) (Fin m) ℤ}
    (hM : IsCoeffMatrix A a M) (hbound : 3 ^ m + 1 < 2 * p)
    (ρ κ : Fin r ↪ Fin m) :
    |(M.submatrix ρ κ).det| ≤ 3 ^ r := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    by_cases h3 : ∃ i₀ : Fin (r + 1), IsTypeThreeRow (M.submatrix ρ κ i₀)
    · obtain ⟨i₀, hi₀⟩ := h3
      obtain ⟨j₀, hrow⟩ := isTypeThreeRow_iff.mp hi₀
      have hlap := abs_det_of_isTypeThreeRow hrow
      have hsub : (M.submatrix ρ κ).submatrix i₀.succAbove j₀.succAbove =
          M.submatrix (i₀.succAboveEmb.trans ρ) (j₀.succAboveEmb.trans κ) := by
        ext i j
        rfl
      have hih := ih (i₀.succAboveEmb.trans ρ) (j₀.succAboveEmb.trans κ)
      rw [hlap, hsub, pow_succ']
      linarith
    · push Not at h3
      exact abs_det_submatrix_le_three_pow_of_no_typeThree hp5 hM hbound ρ κ h3

/-! ### Part 2: Main theorem (`hasUniqueDifference_of_card_sdiff_zero_le`) -/

/-- If `p ≥ 5` is prime and `A ⊆ ZMod p` is a nonempty symmetric subset with
`|A \ {0}| ≤ 2 * log_3(p)`, then `A` has a unique difference. -/
theorem hasUniqueDifference_of_card_sdiff_zero_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} (hAne : A.Nonempty) (hAsym : IsSymmetric A)
    (hcard : ((A.erase 0).card : ℝ) ≤ 2 * Real.logb 3 (p : ℝ)) :
    HasUniqueDifference A := by
  by_contra hno
  have hp_prime : p.Prime := Fact.out
  set m : ℕ := A.card / 2
  have hm2 : 2 ≤ m := two_le_half_card_of_not_hasUniqueDifference hp5 hAne hAsym hno
  have herase : (A.erase 0).card = 2 * m := card_erase_zero_eq_two_mul_half (by omega) hAsym
  have hm_le_log : (m : ℝ) ≤ Real.logb 3 (p : ℝ) := by
    rw [herase] at hcard
    push_cast at hcard
    linarith
  have h3m_le_R : (3 : ℝ) ^ (m : ℝ) ≤ (p : ℝ) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mp hm_le_log
  have h3m_le : 3 ^ m ≤ p := by
    have hcast : ((3 ^ m : ℕ) : ℝ) ≤ (p : ℝ) := by
      simpa [Real.rpow_natCast] using h3m_le_R
    exact_mod_cast hcast
  have h3m_lt : 3 ^ m < p := by
    refine lt_of_le_of_ne h3m_le fun heq ↦ ?_
    have hdvd : 3 ∣ p := by
      rw [← heq]
      exact dvd_pow_self 3 (by omega)
    rcases hp_prime.eq_one_or_self_of_dvd 3 hdvd with h1 | h3p <;> omega
  obtain ⟨a, M, hM⟩ := exists_coeffMatrix_of_not_hasUniqueDifference hp5 hAsym hno
  set r : ℕ := (M.map (Int.castRingHom ℚ)).rank
  have hr_le : r ≤ m := rank_map_rat_le M
  obtain ⟨ρ, κ, hdet_ne⟩ := exists_nonsingular_submatrix_of_rank M
  have hdvd : (p : ℤ) ∣ (M.submatrix ρ κ).det :=
    prime_dvd_minor_of_isCoeffMatrix (by omega) hM ρ κ
  have hp_le_det : (p : ℤ) ≤ |(M.submatrix ρ κ).det| := by
    have hdvd_abs : (p : ℤ) ∣ |(M.submatrix ρ κ).det| := by
      have h1 : p ∣ (M.submatrix ρ κ).det.natAbs := Int.natCast_dvd.mp hdvd
      have h2 : (p : ℤ) ∣ ((M.submatrix ρ κ).det.natAbs : ℤ) := Int.ofNat_dvd.mpr h1
      simpa [Int.natCast_natAbs] using h2
    exact Int.le_of_dvd (abs_pos.mpr hdet_ne) hdvd_abs
  have hbound : 3 ^ (A.card / 2) + 1 < 2 * p := by
    change 3 ^ m + 1 < 2 * p
    omega
  have hdet_le : |(M.submatrix ρ κ).det| ≤ (3 : ℤ) ^ r :=
    abs_det_submatrix_le_three_pow hp5 hM hbound ρ κ
  have h3r_le : (3 : ℤ) ^ r ≤ (3 : ℤ) ^ m := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hr_le
  have h3m_lt_Z : (3 : ℤ) ^ m < (p : ℤ) := by exact_mod_cast h3m_lt
  linarith

/-! ### Part 3: Parity refinement (`0 ∉ A`), sharpness corollary, and `p = 2` counterexample -/

/-- If `M` is a coefficient matrix (`1 ≤ m`) associated with a symmetric subset `A ⊆ ZMod p` not
containing `0`, then `2` divides `M.det`. -/
theorem two_dvd_det_of_isCoeffMatrix_zero_notMem {p m : ℕ} {A : Finset (ZMod p)}
    {a : Fin m → ZMod p} {M : Matrix (Fin m) (Fin m) ℤ} (hm : 1 ≤ m)
    (hM : IsCoeffMatrix A a M) (h0 : (0 : ZMod p) ∉ A) :
    (2 : ℤ) ∣ M.det := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f := Int.castRingHom (ZMod 2)
  change ((2 : ℕ) : ℤ) ∣ M.det
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change f M.det = 0
  rw [f.map_det M]
  let v : Fin m → ZMod 2 := fun _ ↦ 1
  have hv_ne : v ≠ 0 := by
    intro h
    have h0' := congrFun h ⟨0, by omega⟩
    simp [v] at h0'
  have hMv : (M.map f) *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, v, mul_one]
    rw [← map_sum]
    have heven := hM.even_row_sum h0 i
    obtain ⟨k, hk⟩ := heven
    rw [hk]
    change (((k + k : ℤ) : ZMod 2)) = 0
    rw [← two_mul, Int.cast_mul, Int.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hMv⟩

/-- Parity-refined unique-difference theorem: if `p ≥ 5` is prime and `A ⊆ ZMod p` is a nonempty
symmetric subset with `0 ∉ A` and `3 ^ (A.card - 1) < p ^ 2`, then `A` has a unique difference. -/
theorem hasUniqueDifference_of_zero_notMem_of_pow_lt_sq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} (hAne : A.Nonempty) (hAsym : IsSymmetric A)
    (h0 : (0 : ZMod p) ∉ A) (hcard : 3 ^ (A.card - 1) < p ^ 2) :
    HasUniqueDifference A := by
  by_contra hno
  have hp_prime : p.Prime := Fact.out
  set m : ℕ := A.card / 2
  have hm2 : 2 ≤ m := two_le_half_card_of_not_hasUniqueDifference hp5 hAne hAsym hno
  have hAcard : A.card = 2 * m := card_eq_two_mul_half_of_zero_notMem (by omega) hAsym h0
  have hpow_lt : 3 ^ (2 * m - 1) < p ^ 2 := by
    rwa [hAcard] at hcard
  have h3m_ge9 : 9 ≤ 3 ^ m := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm2
  have h3m_step : 3 * 3 ^ m ≤ 3 ^ (2 * m - 1) := by
    calc 3 * 3 ^ m = 3 ^ (m + 1) := (pow_succ' 3 m).symm
      _ ≤ 3 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3_2m : 3 ^ (2 * m) = 3 * 3 ^ (2 * m - 1) := by
    calc 3 ^ (2 * m) = 3 ^ ((2 * m - 1) + 1) := by congr 1; omega
      _ = 3 * 3 ^ (2 * m - 1) := pow_succ' 3 (2 * m - 1)
  have hsq_lt : (3 ^ m + 1) ^ 2 < (2 * p) ^ 2 := by
    have hpow_sq : (3 ^ m) ^ 2 = 3 ^ (2 * m) := by
      rw [← pow_mul, mul_comm]
    nlinarith
  have hbound : 3 ^ m + 1 < 2 * p := by nlinarith
  obtain ⟨a, M, hM⟩ := exists_coeffMatrix_of_not_hasUniqueDifference hp5 hAsym hno
  set r : ℕ := (M.map (Int.castRingHom ℚ)).rank
  have hr_le : r ≤ m := rank_map_rat_le M
  obtain ⟨ρ, κ, hdet_ne⟩ := exists_nonsingular_submatrix_of_rank M
  have hdvd_p : (p : ℤ) ∣ (M.submatrix ρ κ).det :=
    prime_dvd_minor_of_isCoeffMatrix (by omega) hM ρ κ
  have hdet_le : |(M.submatrix ρ κ).det| ≤ (3 : ℤ) ^ r :=
    abs_det_submatrix_le_three_pow hp5 hM hbound ρ κ
  rcases lt_or_eq_of_le hr_le with hlt | heq
  · have hp_le_det : (p : ℤ) ≤ |(M.submatrix ρ κ).det| := by
      have hdvd_abs : (p : ℤ) ∣ |(M.submatrix ρ κ).det| := by
        have h1 : p ∣ (M.submatrix ρ κ).det.natAbs := Int.natCast_dvd.mp hdvd_p
        have h2 : (p : ℤ) ∣ ((M.submatrix ρ κ).det.natAbs : ℤ) := Int.ofNat_dvd.mpr h1
        simpa [Int.natCast_natAbs] using h2
      exact Int.le_of_dvd (abs_pos.mpr hdet_ne) hdvd_abs
    have h3r_le : (3 : ℤ) ^ r ≤ (3 : ℤ) ^ (m - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : r ≤ m - 1)
    have hp_le_nat : p ≤ 3 ^ (m - 1) := by
      have : (p : ℤ) ≤ (3 : ℤ) ^ (m - 1) := le_trans hp_le_det (le_trans hdet_le h3r_le)
      exact_mod_cast this
    have hp2_le : p ^ 2 ≤ 3 ^ (2 * m - 1) := by
      calc p ^ 2 ≤ (3 ^ (m - 1)) ^ 2 := Nat.pow_le_pow_left hp_le_nat 2
        _ = 3 ^ (2 * (m - 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ 3 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hcard_eq : Fintype.card (Fin r) = Fintype.card (Fin m) := by simp [heq]
    let eρ : Fin r ≃ Fin m :=
      Equiv.ofBijective ρ ((Fintype.bijective_iff_injective_and_card ρ).mpr ⟨ρ.injective, hcard_eq⟩)
    let eκ : Fin r ≃ Fin m :=
      Equiv.ofBijective κ ((Fintype.bijective_iff_injective_and_card κ).mpr ⟨κ.injective, hcard_eq⟩)
    have habs_eq : |(M.submatrix ρ κ).det| = |M.det| := by
      change |(M.submatrix eρ eκ).det| = |M.det|
      exact Matrix.abs_det_submatrix_equiv_equiv eρ eκ M
    have hMdet_ne : M.det ≠ 0 := by
      intro h0'
      apply hdet_ne
      rw [h0', abs_zero, abs_eq_zero] at habs_eq
      exact habs_eq
    have hp_dvd_M : (p : ℤ) ∣ M.det := by
      rcases abs_eq_abs.mp habs_eq with h1 | h1
      · rwa [← h1]
      · exact dvd_neg.mp (h1 ▸ hdvd_p)
    have h2_dvd_M : (2 : ℤ) ∣ M.det :=
      two_dvd_det_of_isCoeffMatrix_zero_notMem (by omega) hM h0
    have h2_dvd_nat : 2 ∣ M.det.natAbs := Int.natCast_dvd.mp h2_dvd_M
    have hp_dvd_nat : p ∣ M.det.natAbs := Int.natCast_dvd.mp hp_dvd_M
    have hcop : Nat.Coprime 2 p :=
      (Nat.prime_two.coprime_iff_not_dvd).mpr fun h ↦ by
        rcases hp_prime.eq_one_or_self_of_dvd 2 h with h1 | h2p <;> omega
    have h2p_dvd : 2 * p ∣ M.det.natAbs := hcop.mul_dvd_of_dvd_of_dvd h2_dvd_nat hp_dvd_nat
    have h2p_le : 2 * p ≤ M.det.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hMdet_ne) h2p_dvd
    have hnatAbs_le : M.det.natAbs ≤ 3 ^ m := by
      have : (M.det.natAbs : ℤ) ≤ (3 : ℤ) ^ m := by
        rw [Int.natCast_natAbs, ← habs_eq, ← heq]
        exact hdet_le
      exact_mod_cast this
    have h2p_le_3m : 2 * p ≤ 3 ^ m := le_trans h2p_le hnatAbs_le
    have h4p2_le : (2 * p) ^ 2 ≤ 3 ^ (2 * m) := by
      calc (2 * p) ^ 2 ≤ (3 ^ m) ^ 2 := Nat.pow_le_pow_left h2p_le_3m 2
        _ = 3 ^ (2 * m) := by rw [← pow_mul, mul_comm]
    nlinarith

/-- Exact value `maxSymUniqueDiffCard 3 = 2` for the prime `p = 3`. -/
theorem maxSymUniqueDiffCard_three_eq_two : maxSymUniqueDiffCard 3 = 2 := by
  have hlt : maxSymUniqueDiffCard 3 < 3 := maxSymUniqueDiffCard_lt_self (by omega)
  have hge : 2 ≤ maxSymUniqueDiffCard 3 := by
    rw [le_maxSymUniqueDiffCard_iff (by omega)]
    intro A hAne hAsym hcard
    have hpos : 1 ≤ A.card := Finset.Nonempty.card_pos hAne
    by_cases h1 : A.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      exact hasUniqueDifference_singleton a
    · have h2 : A.card = 2 := by omega
      have h0 : (0 : ZMod 3) ∉ A := by
        intro hmem
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have hodd := card_eq_two_mul_half_add_one_of_zero_mem (by omega) hAsym hmem
        omega
      have hsub : A ⊆ ({1, 2} : Finset (ZMod 3)) := by
        intro x hx
        have hx0 : x ≠ 0 := fun heq ↦ h0 (heq ▸ hx)
        fin_cases x
        · exact absurd rfl hx0
        · exact Finset.mem_insert_self (1 : ZMod 3) {2}
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (2 : ZMod 3))
      have h12_ne : (1 : ZMod 3) ≠ 2 := by decide
      have h12_card : ({1, 2} : Finset (ZMod 3)).card = 2 := Finset.card_pair h12_ne
      have hA_eq : A = ({1, 2} : Finset (ZMod 3)) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [h2, h12_card])
      rw [hA_eq, hasUniqueDifference_iff]
      refine ⟨1, (2, 1), ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Finset.mem_insert_self _ _, by decide⟩, ?_⟩
      rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd huv (by decide)
      · exact absurd huv (by decide)
      · rfl
      · exact absurd huv (by decide)
  omega

/-- For every odd prime `p`, `2 * log_3(p) ≤ maxSymUniqueDiffCard p`. -/
theorem two_mul_logb_le_maxSymUniqueDiffCard {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * Real.logb 3 (p : ℝ) ≤ (maxSymUniqueDiffCard p : ℝ) := by
  have hp_ge2 : 2 ≤ p := hp.two_le
  by_cases hp3 : p = 3
  · subst hp3
    rw [maxSymUniqueDiffCard_three_eq_two]
    norm_num [Real.logb_self_eq_one]
  · have hp5 : 5 ≤ p := by
      rcases eq_or_ne p 4 with rfl | hp4
      · exact absurd hp (by decide)
      · omega
    have : Fact p.Prime := ⟨hp⟩
    have hlog_pos : 0 < Real.logb 3 (p : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < p))
    set k : ℕ := ⌈2 * Real.logb 3 (p : ℝ)⌉₊
    have hk_le : k ≤ maxSymUniqueDiffCard p := by
      rw [le_maxSymUniqueDiffCard_iff hp_ge2]
      intro A hAne hAsym hAcard
      have hApos : 1 ≤ A.card := Finset.Nonempty.card_pos hAne
      have hk_lt : (k : ℝ) < 2 * Real.logb 3 (p : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hsub_lt : ((A.card - 1 : ℕ) : ℝ) < 2 * Real.logb 3 (p : ℝ) := by
        have hA_le_k : (A.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hAcard
        rw [Nat.cast_sub hApos, Nat.cast_one]
        linarith
      by_cases h0 : (0 : ZMod p) ∈ A
      · have herase : (A.erase 0).card = A.card - 1 := Finset.card_erase_of_mem h0
        refine hasUniqueDifference_of_card_sdiff_zero_le hp5 hAne hAsym ?_
        rw [herase]
        exact le_of_lt hsub_lt
      · have hlog_sq : 2 * Real.logb 3 (p : ℝ) = Real.logb 3 ((p : ℝ) ^ 2) := by
          rw [Real.logb_pow]
          norm_num
        have hlt_log : ((A.card - 1 : ℕ) : ℝ) < Real.logb 3 ((p : ℝ) ^ 2) := by
          rwa [← hlog_sq]
        have hrpow_lt : (3 : ℝ) ^ ((A.card - 1 : ℕ) : ℝ) < (p : ℝ) ^ 2 :=
          (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mp hlt_log
        have hpow_lt : 3 ^ (A.card - 1) < p ^ 2 := by
          have hcast : ((3 ^ (A.card - 1) : ℕ) : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by
            simpa [Real.rpow_natCast] using hrpow_lt
          exact_mod_cast hcast
        exact hasUniqueDifference_of_zero_notMem_of_pow_lt_sq hp5 hAne hAsym h0 hpow_lt
    calc 2 * Real.logb 3 (p : ℝ)
        ≤ (k : ℝ) := Nat.le_ceil _
      _ ≤ (maxSymUniqueDiffCard p : ℝ) := by exact_mod_cast hk_le

/-- Sharpness of the main bound: `2 * log_3(p) ≤ maxSymUniqueDiffCard p` for every odd prime `p`,
and for every `ε > 0`, `maxSymUniqueDiffCard p ≤ (2 + ε) * log_3(p)` for all sufficiently large
primes `p`. -/
theorem sharpness_maxSymUniqueDiffCard :
    (∀ p : ℕ, p.Prime → p ≠ 2 → 2 * Real.logb 3 (p : ℝ) ≤ (maxSymUniqueDiffCard p : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p : ℕ, p.Prime → C < (p : ℝ) →
      (maxSymUniqueDiffCard p : ℝ) ≤ (2 + ε) * Real.logb 3 (p : ℝ)) :=
  ⟨fun _ hp hp2 ↦ two_mul_logb_le_maxSymUniqueDiffCard hp hp2,
    fun _ hε ↦ maxSymUniqueDiffCard_le_two_add_mul_logb hε⟩

/-- Exact value `maxSymUniqueDiffCard 2 = 1` for the prime `p = 2`. -/
theorem maxSymUniqueDiffCard_two_eq_one : maxSymUniqueDiffCard 2 = 1 := by
  have hge : 1 ≤ maxSymUniqueDiffCard 2 := one_le_maxSymUniqueDiffCard le_rfl
  have hlt : maxSymUniqueDiffCard 2 < 2 := maxSymUniqueDiffCard_lt_self le_rfl
  omega

/-- At `p = 2`, `maxSymUniqueDiffCard 2` is strictly smaller than `2 * log_3(2)`. -/
theorem maxSymUniqueDiffCard_two_lt_two_mul_logb :
    (maxSymUniqueDiffCard 2 : ℝ) < 2 * Real.logb 3 (2 : ℝ) := by
  rw [maxSymUniqueDiffCard_two_eq_one, Nat.cast_one]
  have hpow : 2 * Real.logb 3 (2 : ℝ) = Real.logb 3 (4 : ℝ) := by
    have h := Real.logb_pow (b := (3 : ℝ)) (x := (2 : ℝ)) (k := 2)
    norm_num at h
    exact h.symm
  rw [hpow]
  exact (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr (by norm_num)

/-- The unrestricted bound `2 * log_3(p) ≤ maxSymUniqueDiffCard p` over all primes `p` fails at
`p = 2`. -/
theorem not_forall_prime_two_mul_logb_le_maxSymUniqueDiffCard :
    ¬ ∀ p : ℕ, p.Prime → 2 * Real.logb 3 (p : ℝ) ≤ (maxSymUniqueDiffCard p : ℝ) := by
  intro h
  exact not_lt_of_ge (h 2 Nat.prime_two) maxSymUniqueDiffCard_two_lt_two_mul_logb

end Papers.arxiv_1902_05195
