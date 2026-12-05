module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Daniel Valenzuela,
   Gonzalo Navarro, Simon J. Puglisi, "Lempel-Ziv-like Parsing in Small Space",
   arXiv:1903.01909, https://arxiv.org/abs/1903.01909. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_01909.BinaryBlocks
public import Papers.arxiv_1903_01909.LowerBound
public import Papers.arxiv_1903_01909.TillsonLift
public import Papers.arxiv_1903_01909.UpperBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of Theorem 1 Hypotheses (Example 1) and Non-Vacuity Witnesses

This module formalizes **Example 1** of Kosolobov, Valenzuela, Navarro, and Puglisi,
"Lempel--Ziv-like Parsing in Small Space" (`arXiv:1903.01909`, Section 4, `main.tex:408-414`),
together with concrete joint non-vacuity witnesses for the main results of the paper:

- `exampleBlocks`, `examplePrefixLen`, `exampleString`: for every `b ≥ 3`, the ternary string
  `T_b = A_b B_1 ⋯ B_{2^b - 1}` of length `n_b = b · 2^{2b} + 2^b`, built from our axiom-free
  Tillson Hamiltonian cycle decomposition `hamCycleDecomp_two_pow hb`.
- `relzParse_exampleString_eq`: exact ReLZ parse `lzParse (refPrefix b) ++ exampleBlocks b hb`
  (zero merges in Phase 2, yielding `(2^b - 1) · 2^b` suffix phrases of length `b`).
- `exampleString_empiricalEntropy0_le`: zeroth-order entropy upper bound
  `n_b · H_0(T_b) ≤ n_b + (2b + 1) · 2^b` (`= n_b + o(n_b)`).
- `exists_sourceInRef_dist`: non-vacuity witness showing that every suffix phrase genuinely has a
  valid source occurrence inside `A_b = refPrefix b`.
- `exampleString_nonRightmost_cost_ge` & `example_nonRightmost_fails_entropy`: every non-rightmost
  encoding pointing suffix phrases into `A_b` spends at least `2 n_b - 3 · 2^{2b} - (2b + 1) · 2^b`
  bits, exceeding `n_b · H_0(T_b) + (1 / 2) n_b` for all `b ≥ 8`, hence failing
  `n_b H_0(T_b) + o(n_b log₂ 3)`.
- `exampleString_fixedWidth_cost_ge` & `example_fixedWidth_fails_entropy`: fixed-width `log₂ n_b`
  distance encoding spends at least `2 n_b - (2b + 2) · 2^b` bits, exceeding
  `n_b · H_0(T_b) + (1 / 2) n_b` for all `b ≥ 5`, hence also failing `n_b H_0(T_b) + o(n_b log₂ 3)`.
- Ground non-vacuity witnesses for the lossless rightmost coder, Theorem 1, Theorem 2, and
  Example 1.
-/

public section

namespace Papers.arxiv_1903_01909

open Filter Topology

/-! ## Elementary helper inequalities -/

section Helpers

private theorem log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem div_mul_add_ex {a b c : ℕ} (hc : 0 < c) (hb : b < c) : (a * c + b) / c = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem mod_mul_add_ex {a b c : ℕ} (hb : b < c) : (a * c + b) % c = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem inv_log_two_le_two : 1 / Real.log 2 ≤ 2 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  rw [div_le_iff₀ log_two_pos]
  linarith

private theorem sum_logb_succ_eq_logb_factorial (M : ℕ) :
    ∑ j : Fin M, Real.logb 2 ((j.val + 1 : ℕ) : ℝ) = Real.logb 2 (M.factorial : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.factorial_succ, Nat.cast_mul]
    rw [ih]
    have hpos1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos M)
    rw [Real.logb_mul hpos1.ne' hpos2.ne', add_comm]

private theorem mul_log_sub_le_log_factorial : ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log (n.factorial : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := mul_log_sub_le_log_factorial (n + 1) (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
    have hlog_step : ((n + 1 : ℕ) : ℝ) * Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn2_pos hn1_pos)
      have h2 := mul_le_mul_of_nonneg_left h1 hn1_pos.le
      have h3 : ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1) = 1 := by
        field_simp [hn1_pos.ne']
        push_cast; ring
      linarith
    rw [Real.log_div hn2_pos.ne' hn1_pos.ne'] at hlog_step
    have hfac : Real.log (((n + 2).factorial : ℕ) : ℝ) =
        Real.log ((n + 2 : ℕ) : ℝ) + Real.log ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hn2_pos.ne' hfac_pos.ne']
    rw [hfac]
    push_cast at hlog_step ih ⊢
    nlinarith

private theorem mul_logb_sub_le_logb_factorial {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) * Real.logb 2 (M : ℝ) - (M : ℝ) / Real.log 2 ≤ Real.logb 2 (M.factorial : ℝ) := by
  have h := mul_log_sub_le_log_factorial M hM
  have h1 := div_le_div_of_nonneg_right h log_two_pos.le
  simp only [Real.logb]
  have hpos : (0 : ℝ) < 1 / Real.log 2 := by positivity
  have hring : ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1) / Real.log 2 =
      (M : ℝ) * (Real.log (M : ℝ) / Real.log 2) - (M : ℝ) / Real.log 2 + 1 / Real.log 2 := by
    field_simp [log_two_pos.ne']
  linarith

private theorem add_one_le_two_pow {b : ℕ} (hb : 3 ≤ b) : b + 1 ≤ 2 ^ b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have : k = 2 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      rw [pow_succ]; omega

private theorem four_mul_add_three_le_two_pow {b : ℕ} (hb : 5 ≤ b) : 4 * b + 3 ≤ 2 ^ b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 5
    · have : k = 4 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      rw [pow_succ]; omega

private theorem sub_one_mul_two_pow_add (b : ℕ) :
    (2 ^ b - 1) * 2 ^ b + 2 ^ b = 2 ^ (2 * b) := by
  have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  calc (2 ^ b - 1) * 2 ^ b + 2 ^ b
      = ((2 ^ b - 1) + 1) * 2 ^ b := by ring
    _ = 2 ^ b * 2 ^ b := by rw [Nat.sub_add_cancel hpow]
    _ = 2 ^ (2 * b) := by rw [← pow_add, ← two_mul]

end Helpers

/-! ## Example 1 string construction and exact ReLZ parse (`main.tex:408-414`) -/

section ExampleConstruction

/-- Rotated Tillson Hamiltonian cycle decomposition of `K*_{2^b}` (`b ≥ 3`), with every cycle
starting at vertex `0`. -/
noncomputable def exampleDecomp (b : ℕ) (hb : 3 ≤ b) : HamCycleDecomp (2 ^ b) :=
  (hamCycleDecomp_two_pow hb).rotateToZero

/-- Every cycle in `exampleDecomp b hb` starts at vertex `0`. -/
theorem exampleDecomp_zero {b : ℕ} (hb : 3 ≤ b) (h : Fin (2 ^ b - 1)) :
    (exampleDecomp b hb).cycles h ⟨0, by positivity⟩ = ⟨0, by positivity⟩ :=
  (hamCycleDecomp_two_pow hb).rotateToZero_zero h

/-- The `(2^b - 1) · 2^b` length-`b` binary blocks `B_1, …, B_{2^b - 1}` of Example 1
(`arXiv:1903.01909`, Section 4). -/
noncomputable def exampleBlocks (b : ℕ) (hb : 3 ≤ b) : List (List (Fin 3)) :=
  List.ofFn fun idx : Fin ((2 ^ b - 1) * 2 ^ b) =>
    let h : Fin (2 ^ b - 1) :=
      ⟨idx.val / 2 ^ b, Nat.div_lt_of_lt_mul (mul_comm (2 ^ b - 1) (2 ^ b) ▸ idx.isLt)⟩
    let k : Fin (2 ^ b) := ⟨idx.val % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
    binWord b ((exampleDecomp b hb).cycles h k).val

/-- Exact number of suffix blocks: `(2^b - 1) * 2^b`. -/
@[simp]
theorem length_exampleBlocks {b : ℕ} (hb : 3 ≤ b) :
    (exampleBlocks b hb).length = (2 ^ b - 1) * 2 ^ b := by
  simp [exampleBlocks]

/-- Block `idx` of `exampleBlocks b hb` encodes vertex `(exampleDecomp b hb).cycles h k`. -/
theorem getElem_exampleBlocks {b : ℕ} (hb : 3 ≤ b) {idx : ℕ}
    (hidx : idx < (exampleBlocks b hb).length) :
    (exampleBlocks b hb)[idx]'hidx =
      binWord b ((exampleDecomp b hb).cycles
        ⟨idx / 2 ^ b,
          Nat.div_lt_of_lt_mul (mul_comm (2 ^ b - 1) (2 ^ b) ▸ (length_exampleBlocks hb ▸ hidx))⟩
        ⟨idx % 2 ^ b, Nat.mod_lt _ (by positivity)⟩).val := by
  simp [exampleBlocks]

/-- Every block in `exampleBlocks b hb` has length `b` and contains no separator `2`. -/
theorem exampleBlocks_prop {b : ℕ} (hb : 3 ≤ b) :
    ∀ w ∈ exampleBlocks b hb, w.length = b ∧ (2 : Fin 3) ∉ w := by
  intro w hw
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hw
  rw [getElem_exampleBlocks hb hidx]
  exact ⟨length_binWord _ _, two_not_mem_binWord _ _⟩

/-- The first block of `exampleBlocks b hb` is `binWord b 0`. -/
theorem exampleBlocks_zero {b : ℕ} (hb : 3 ≤ b) (hpos : 0 < (exampleBlocks b hb).length) :
    (exampleBlocks b hb)[0]'hpos = binWord b 0 := by
  rw [getElem_exampleBlocks hb hpos]
  have hk0 : (⟨0 % 2 ^ b, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ b)) = ⟨0, by positivity⟩ :=
    Fin.ext (Nat.zero_mod _)
  rw [hk0, exampleDecomp_zero hb]

/-- For every non-final index `idx`, the successor block `(exampleBlocks b hb)[idx + 1]` encodes
the directed cycle successor `(exampleDecomp b hb).cycles h (nextFin (2^b) k)`, uniformly for both
within-cycle and cross-cycle transitions. -/
theorem exampleBlocks_succ {b : ℕ} (hb : 3 ≤ b) {idx : ℕ}
    (hidx1 : idx + 1 < (exampleBlocks b hb).length) :
    (exampleBlocks b hb)[idx + 1]'hidx1 =
      binWord b ((exampleDecomp b hb).cycles
        ⟨idx / 2 ^ b, Nat.div_lt_of_lt_mul
          (mul_comm (2 ^ b - 1) (2 ^ b) ▸ Nat.lt_of_succ_lt (length_exampleBlocks hb ▸ hidx1))⟩
        (nextFin (2 ^ b) ⟨idx % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)).val := by
  rw [getElem_exampleBlocks hb hidx1]
  have hpow_pos : 0 < 2 ^ b := by positivity
  have hmod_lt : idx % 2 ^ b < 2 ^ b := Nat.mod_lt idx hpow_pos
  have hdm := (Nat.div_add_mod idx (2 ^ b)).symm
  by_cases hc : idx % 2 ^ b + 1 < 2 ^ b
  · have hsum : idx + 1 = (idx / 2 ^ b) * 2 ^ b + (idx % 2 ^ b + 1) := by linarith
    have hdiv : (idx + 1) / 2 ^ b = idx / 2 ^ b := by rw [hsum, div_mul_add_ex hpow_pos hc]
    have hmod : (idx + 1) % 2 ^ b = idx % 2 ^ b + 1 := by rw [hsum, mod_mul_add_ex hc]
    have hh1 : (idx + 1) / 2 ^ b < 2 ^ b - 1 :=
      Nat.div_lt_of_lt_mul (mul_comm (2 ^ b - 1) (2 ^ b) ▸ (length_exampleBlocks hb ▸ hidx1))
    have hh2 : idx / 2 ^ b < 2 ^ b - 1 :=
      Nat.div_lt_of_lt_mul
        (mul_comm (2 ^ b - 1) (2 ^ b) ▸ Nat.lt_of_succ_lt (length_exampleBlocks hb ▸ hidx1))
    have hh : (⟨(idx + 1) / 2 ^ b, hh1⟩ : Fin (2 ^ b - 1)) = ⟨idx / 2 ^ b, hh2⟩ := Fin.ext hdiv
    have hk : (⟨(idx + 1) % 2 ^ b, Nat.mod_lt _ hpow_pos⟩ : Fin (2 ^ b)) =
        nextFin (2 ^ b) ⟨idx % 2 ^ b, hmod_lt⟩ := by
      apply Fin.ext; simp only [nextFin_val, hmod]; exact (Nat.mod_eq_of_lt hc).symm
    congr 2
    rw [hh, hk]
  · have hrem : idx % 2 ^ b + 1 = 2 ^ b := by omega
    have hsum : idx + 1 = (idx / 2 ^ b + 1) * 2 ^ b := by nlinarith
    have hmod : (idx + 1) % 2 ^ b = 0 := by rw [hsum, Nat.mul_mod_left]
    have hk_lhs : (⟨(idx + 1) % 2 ^ b, Nat.mod_lt _ hpow_pos⟩ : Fin (2 ^ b)) =
        ⟨0, hpow_pos⟩ := Fin.ext hmod
    have hk_rhs : nextFin (2 ^ b) ⟨idx % 2 ^ b, hmod_lt⟩ = ⟨0, hpow_pos⟩ := by
      apply Fin.ext; simp only [nextFin_val, hrem, Nat.mod_self]
    rw [hk_lhs, hk_rhs, exampleDecomp_zero hb, exampleDecomp_zero hb]

/-- No two distinct consecutive pairs of blocks in `exampleBlocks b hb` coincide. -/
theorem exampleBlocks_no_dup_pair {b : ℕ} (hb : 3 ≤ b) :
    ∀ (i j : ℕ) (hij : i < j) (hj : j + 1 < (exampleBlocks b hb).length),
      (exampleBlocks b hb)[i]'(by omega) = (exampleBlocks b hb)[j]'(by omega) →
        (exampleBlocks b hb)[i + 1]'(by omega) ≠ (exampleBlocks b hb)[j + 1]'hj := by
  intro i j hij hj heq hnext
  rw [getElem_exampleBlocks hb (by omega), getElem_exampleBlocks hb (by omega)] at heq
  rw [exampleBlocks_succ hb (by omega), exampleBlocks_succ hb hj] at hnext
  have hv1 := binWord_inj ((exampleDecomp b hb).cycles _ _).isLt
    ((exampleDecomp b hb).cycles _ _).isLt heq
  have hv2 := binWord_inj ((exampleDecomp b hb).cycles _ _).isLt
    ((exampleDecomp b hb).cycles _ _).isLt hnext
  have hi_div : i / 2 ^ b < 2 ^ b - 1 :=
    Nat.div_lt_of_lt_mul (mul_comm (2 ^ b - 1) (2 ^ b) ▸ (length_exampleBlocks hb ▸ (by omega)))
  have hj_div : j / 2 ^ b < 2 ^ b - 1 :=
    Nat.div_lt_of_lt_mul (mul_comm (2 ^ b - 1) (2 ^ b) ▸ (length_exampleBlocks hb ▸ (by omega)))
  let p₁ : Fin (2 ^ b - 1) × Fin (2 ^ b) :=
    (⟨i / 2 ^ b, hi_div⟩, ⟨i % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)
  let p₂ : Fin (2 ^ b - 1) × Fin (2 ^ b) :=
    (⟨j / 2 ^ b, hj_div⟩, ⟨j % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)
  have harc := (exampleDecomp b hb).arc_inj (a₁ := p₁) (a₂ := p₂)
    (Prod.ext (Fin.ext hv1) (Fin.ext hv2))
  have hdiv : i / 2 ^ b = j / 2 ^ b := congrArg (fun p => p.1.val) harc
  have hmod : i % 2 ^ b = j % 2 ^ b := congrArg (fun p => p.2.val) harc
  have h1 := Nat.div_add_mod i (2 ^ b)
  have h2 := Nat.div_add_mod j (2 ^ b)
  have heq_ij : i = j := by
    calc i = 2 ^ b * (i / 2 ^ b) + i % 2 ^ b := h1.symm
      _ = 2 ^ b * (j / 2 ^ b) + j % 2 ^ b := by rw [hdiv, hmod]
      _ = j := h2
  omega

/-- Prefix parameter `ℓ_b = |A_b| = (b + 1) · 2^b` of Example 1 (`main.tex:413`). -/
@[expose] def examplePrefixLen (b : ℕ) : ℕ :=
  (refPrefix b).length

/-- The Example 1 ternary string `T_b = A_b B_1 B_2 ⋯ B_{2^b - 1}` of length `b · 2^{2b} + 2^b`
(`arXiv:1903.01909`, Section 4, `main.tex:409`). -/
noncomputable def exampleString (b : ℕ) (hb : 3 ≤ b) : List (Fin 3) :=
  refPrefix b ++ (exampleBlocks b hb).flatten

/-- Exact length of `exampleString b hb`: `n_b = b · 2^{2b} + 2^b` (`main.tex:409`). -/
@[simp]
theorem length_exampleString {b : ℕ} (hb : 3 ≤ b) :
    (exampleString b hb).length = b * 2 ^ (2 * b) + 2 ^ b := by
  have hflat : (exampleBlocks b hb).flatten.length = (2 ^ b - 1) * 2 ^ b * b := by
    rw [length_flatten_const_len (exampleBlocks b hb) b
        (fun w hw => (exampleBlocks_prop hb w hw).1),
      length_exampleBlocks hb]
  rw [exampleString, List.length_append, length_refPrefix, hflat]
  have hkey := sub_one_mul_two_pow_add b
  calc (b + 1) * 2 ^ b + (2 ^ b - 1) * 2 ^ b * b
      = b * ((2 ^ b - 1) * 2 ^ b + 2 ^ b) + 2 ^ b := by ring
    _ = b * 2 ^ (2 * b) + 2 ^ b := by rw [hkey]

/-- **Exact ReLZ parse of `exampleString b hb`** (`main.tex:413`):
with prefix length `ℓ_b = |A_b|`, `ReLZ` parses `T_b` into `lzParse A_b` followed by the
`(2^b - 1) · 2^b` length-`b` blocks of `exampleBlocks b hb` with zero Phase-2 merges. -/
theorem relzParse_exampleString_eq {b : ℕ} (hb : 3 ≤ b) :
    relzParse (examplePrefixLen b) (exampleString b hb) =
      lzParse (refPrefix b) ++ exampleBlocks b hb :=
  relzParse_refPrefix_append_eq (by omega) (exampleBlocks b hb)
    (exampleBlocks_prop hb) (exampleBlocks_zero hb) (exampleBlocks_no_dup_pair hb)

end ExampleConstruction

/-! ## Zeroth-order empirical entropy bound `n_b H_0(T_b) ≤ n_b + (2b + 1) · 2^b` -/

section ExampleEntropy

/-- Exact count of separator symbol `2` in `exampleString b hb` is `2^b`. -/
theorem count_two_exampleString {b : ℕ} (hb : 3 ≤ b) :
    (exampleString b hb).count (2 : Fin 3) = 2 ^ b := by
  rw [exampleString, List.count_append, count_two_refPrefix]
  have h0 : (exampleBlocks b hb).flatten.count (2 : Fin 3) = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨w, hw, h2w⟩ := List.mem_flatten.1 hmem
    exact (exampleBlocks_prop hb w hw).2 h2w
  rw [h0, Nat.add_zero]

/-- **Zeroth-order empirical entropy upper bound for Example 1** (`main.tex:413`):
`n_b · H_0(T_b) ≤ n_b + (2b + 1) · 2^b` (`= n_b + o(n_b)`). -/
theorem exampleString_empiricalEntropy0_le {b : ℕ} (hb : 3 ≤ b) :
    ((exampleString b hb).length : ℝ) * empiricalEntropy0 (exampleString b hb) ≤
      ((exampleString b hb).length : ℝ) + ((2 * b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ b := by
  set T := exampleString b hb
  have hlen : T.length = b * 2 ^ (2 * b) + 2 ^ b := length_exampleString hb
  have hc2 : T.count (2 : Fin 3) = 2 ^ b := count_two_exampleString hb
  have hsum_all : T.count 0 + T.count 1 + T.count 2 = T.length := by
    have h := sum_count_eq_length T
    rwa [Fin.sum_univ_three] at h
  set B : ℝ := (b : ℝ) * (2 : ℝ) ^ (2 * b)
  set n₂ : ℝ := (2 : ℝ) ^ b
  have hn_eq : (T.length : ℝ) = B + n₂ := by
    rw [hlen]; push_cast [B, n₂]; ring
  have hc01 : (T.count 0 : ℝ) + (T.count 1 : ℝ) = B := by
    have hnat : T.count 0 + T.count 1 = b * 2 ^ (2 * b) := by omega
    have hcast : ((T.count 0 + T.count 1 : ℕ) : ℝ) = ((b * 2 ^ (2 * b) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [B] at hcast ⊢; exact hcast
  have hc2_r : (T.count 2 : ℝ) = n₂ := by dsimp only [n₂]; exact_mod_cast hc2
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hn₂_pos : 0 < n₂ := by dsimp only [n₂]; positivity
  have hn_pos : 0 < (T.length : ℝ) := by linarith
  -- Split `n H_0(T)` into binary `{0, 1}` part + separator `2` part
  rw [length_mul_empiricalEntropy0, Fin.sum_univ_three]
  -- Bound `n₀ log₂(n/n₀) + n₁ log₂(n/n₁) ≤ B + B log₂(n/B)`
  have hterm_split : ∀ (x : ℝ), 0 ≤ x →
      x * Real.logb 2 ((T.length : ℝ) / x) =
        x * Real.logb 2 (B / x) + x * Real.logb 2 ((T.length : ℝ) / B) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · have hdiv : (T.length : ℝ) / x = (B / x) * ((T.length : ℝ) / B) := by
        field_simp [hxpos.ne', hB_pos.ne']
      rw [hdiv, Real.logb_mul (div_pos hB_pos hxpos).ne' (div_pos hn_pos hB_pos).ne']
      ring
  have h01_split :
      (T.count 0 : ℝ) * Real.logb 2 ((T.length : ℝ) / T.count 0) +
        (T.count 1 : ℝ) * Real.logb 2 ((T.length : ℝ) / T.count 1) =
      ((T.count 0 : ℝ) * Real.logb 2 (B / T.count 0) +
        (T.count 1 : ℝ) * Real.logb 2 (B / T.count 1)) +
        B * Real.logb 2 ((T.length : ℝ) / B) := by
    rw [hterm_split _ (Nat.cast_nonneg _), hterm_split _ (Nat.cast_nonneg _), ← hc01]; ring
  have hbin_le :
      (T.count 0 : ℝ) * Real.logb 2 (B / T.count 0) +
        (T.count 1 : ℝ) * Real.logb 2 (B / T.count 1) ≤ B := by
    let w : Fin 2 → ℝ := fun i => if i = 0 then (T.count 0 : ℝ) else (T.count 1 : ℝ)
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := fun i _ => by
      fin_cases i <;> simp [w]
    have hsum_w : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = B := by
      rw [Fin.sum_univ_two]; simpa [w] using hc01
    have hmax := sum_mul_logb_div_le_mul_logb_card (Finset.univ : Finset (Fin 2)) w hw
    rw [hsum_w, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num), mul_one, Fin.sum_univ_two] at hmax
    simpa [w] using hmax
  have hBlog_le : B * Real.logb 2 ((T.length : ℝ) / B) ≤ 2 * n₂ := by
    have h1 := logb_two_le_div_log_two (div_pos hn_pos hB_pos)
    have h2 : B * (((T.length : ℝ) / B - 1) / Real.log 2) = n₂ * (1 / Real.log 2) := by
      rw [hn_eq]; field_simp [hB_pos.ne', log_two_pos.ne']; ring
    calc B * Real.logb 2 ((T.length : ℝ) / B)
        ≤ B * (((T.length : ℝ) / B - 1) / Real.log 2) := mul_le_mul_of_nonneg_left h1 hB_pos.le
      _ = n₂ * (1 / Real.log 2) := h2
      _ ≤ n₂ * 2 := mul_le_mul_of_nonneg_left inv_log_two_le_two hn₂_pos.le
      _ = 2 * n₂ := by ring
  have hc2_term_le :
      (T.count 2 : ℝ) * Real.logb 2 ((T.length : ℝ) / T.count 2) ≤ 2 * (b : ℝ) * n₂ := by
    rw [hc2_r]
    have hdiv_le : (T.length : ℝ) / n₂ ≤ (2 : ℝ) ^ (2 * b) := by
      rw [div_le_iff₀ hn₂_pos, hn_eq]
      have hsq : (2 : ℝ) ^ (2 * b) = n₂ * n₂ := by dsimp only [n₂]; rw [two_mul, pow_add]
      have hb1 : (b : ℝ) + 1 ≤ n₂ := by dsimp only [n₂]; exact_mod_cast add_one_le_two_pow hb
      have h1 : B + n₂ = ((b : ℝ) * n₂ + 1) * n₂ := by dsimp only [B]; rw [hsq]; ring
      have h2 : (b : ℝ) * n₂ + 1 ≤ n₂ * n₂ := by
        have h1le : (1 : ℝ) ≤ n₂ := by dsimp only [n₂]; exact_mod_cast (Nat.one_le_two_pow (n := b))
        nlinarith
      rw [h1, hsq]; nlinarith
    have hlog_le : Real.logb 2 ((T.length : ℝ) / n₂) ≤ 2 * (b : ℝ) := by
      calc Real.logb 2 ((T.length : ℝ) / n₂)
          ≤ Real.logb 2 ((2 : ℝ) ^ (2 * b)) :=
            Real.logb_le_logb_of_le (by norm_num) (div_pos hn_pos hn₂_pos) hdiv_le
        _ = ((2 * b : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ = 2 * (b : ℝ) := by push_cast; ring
    nlinarith [mul_le_mul_of_nonneg_left hlog_le hn₂_pos.le]
  rw [h01_split]
  push_cast
  linarith [hn_eq, hbin_le, hBlog_le, hc2_term_le]

end ExampleEntropy

/-! ## Lower bounds for non-rightmost (source-in-`A`) and fixed-width `log₂ n` encodings -/

section ExampleFailureBounds

/-- Exact starting position of suffix phrase `p + j` in `relzParse (examplePrefixLen b) T_b`. -/
theorem phraseStart_exampleString_suffix {b : ℕ} (hb : 3 ≤ b) {j : ℕ}
    (hj : j < (2 ^ b - 1) * 2 ^ b) :
    phraseStart (relzParse (examplePrefixLen b) (exampleString b hb))
      ((lzParse (refPrefix b)).length + j) = (refPrefix b).length + j * b := by
  rw [relzParse_exampleString_eq hb, phraseStart_append_add, flatten_lzParse]
  congr 1
  rw [length_flatten_const_len ((exampleBlocks b hb).take j) b
      (fun w hw => (exampleBlocks_prop hb w (List.mem_of_mem_take hw)).1),
    List.length_take, length_exampleBlocks hb, Nat.min_eq_left hj.le]

/-- **Non-vacuity of source-in-`A` pointer assignments** (`main.tex:413`):
for every `b ≥ 3`, there exists a distance assignment `dist` on the ReLZ parse of `exampleString`
such that every suffix phrase `p + j` points to a genuine verbatim occurrence of `ws[p + j]`
strictly inside the reference prefix `A_b = refPrefix b`. -/
theorem exists_sourceInRef_dist {b : ℕ} (hb : 3 ≤ b) :
    let ws := relzParse (examplePrefixLen b) (exampleString b hb)
    let p := (lzParse (refPrefix b)).length
    ∃ dist : Fin ws.length → ℕ,
      ∀ j : Fin ((2 ^ b - 1) * 2 ^ b),
        let idx : Fin ws.length := ⟨p + j.val, by
          simp only [ws, p, relzParse_exampleString_eq hb, List.length_append,
            length_exampleBlocks hb]; omega⟩
        dist idx ≤ phraseStart ws idx.val ∧
        phraseStart ws idx.val - dist idx < (refPrefix b).length ∧
        ws[idx.val] <+: (refPrefix b).drop (phraseStart ws idx.val - dist idx) := by
  intro ws p
  classical
  have hws_eq : ws = lzParse (refPrefix b) ++ exampleBlocks b hb := relzParse_exampleString_eq hb
  have hws_len : ws.length = p + (exampleBlocks b hb).length := by
    rw [hws_eq, List.length_append]
  -- For any `x < 2^b`, `binWord b x` occurs at position `x * (b + 1)` inside `refPrefix b`
  have hpos_in_ref : ∀ x < 2 ^ b,
      x * (b + 1) < (refPrefix b).length ∧ binWord b x <+: (refPrefix b).drop (x * (b + 1)) := by
    intro x hx
    have hlt : x * (b + 1) < (refPrefix b).length := by
      rw [length_refPrefix]; nlinarith
    refine ⟨hlt, ?_⟩
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by
      rw [List.length_take, List.length_drop, length_binWord, length_refPrefix]
      have hmul : (x + 1) * (b + 1) ≤ (b + 1) * 2 ^ b := by nlinarith
      have hle : b ≤ (b + 1) * 2 ^ b - x * (b + 1) := by
        have : x * (b + 1) + (b + 1) ≤ (b + 1) * 2 ^ b := by linarith
        omega
      exact (Nat.min_eq_left hle).symm) fun t ht _ => ?_
    rw [length_binWord] at ht
    rw [List.getElem_take, List.getElem_drop, getElem_binWord ht]
    have hidx_lt : x * (b + 1) + t < (refPrefix b).length := by
      rw [length_refPrefix]; nlinarith
    rw [getElem_refPrefix b hidx_lt, div_mul_add_ex (Nat.succ_pos b) (by omega),
      mod_mul_add_ex (by omega), ite_eq_right (show t ≠ b by omega)]
  let getStart : Fin ws.length → ℕ := fun idx =>
    if h : p ≤ idx.val then
      let j := idx.val - p
      have hj : j < (exampleBlocks b hb).length := by have := idx.isLt; omega
      let w := (exampleBlocks b hb)[j]'hj
      let hw := exampleBlocks_prop hb w (List.getElem_mem hj)
      (exists_binWord_of_no_two hw.1 hw.2).choose * (b + 1)
    else 0
  refine ⟨fun idx => phraseStart ws idx.val - getStart idx, fun j => ?_⟩
  set idx : Fin ws.length := ⟨p + j.val, by
    simp only [ws, p, relzParse_exampleString_eq hb, List.length_append,
      length_exampleBlocks hb]; omega⟩
  have hps := phraseStart_exampleString_suffix hb j.isLt
  have hp_le : p ≤ idx.val := Nat.le_add_right p j.val
  have hj_lt : j.val < (exampleBlocks b hb).length := by rw [length_exampleBlocks hb]; exact j.isLt
  set w := (exampleBlocks b hb)[j.val]'hj_lt
  have hw := exampleBlocks_prop hb w (List.getElem_mem hj_lt)
  set x := (exists_binWord_of_no_two hw.1 hw.2).choose
  have hx_lt : x < 2 ^ b := (exists_binWord_of_no_two hw.1 hw.2).choose_spec.1
  have hx_eq : binWord b x = w := (exists_binWord_of_no_two hw.1 hw.2).choose_spec.2
  have hgs : getStart idx = x * (b + 1) := by
    dsimp only [getStart]
    rw [dite_eq_left hp_le]
    have hsub : idx.val - p = j.val := Nat.add_sub_cancel_left p j.val
    congr 1
    simp only [hsub, x, w]
  obtain ⟨hxl, hpref⟩ := hpos_in_ref x hx_lt
  have hgs_le_ps : getStart idx ≤ phraseStart ws idx.val := by
    rw [hgs]; change _ ≤ phraseStart ws (p + j.val); rw [hps]; omega
  have hsub_eq :
      phraseStart ws idx.val - (phraseStart ws idx.val - getStart idx) = x * (b + 1) := by
    rw [Nat.sub_sub_self hgs_le_ps, hgs]
  refine ⟨Nat.sub_le _ _, by rw [hsub_eq]; exact hxl, ?_⟩
  rw [hsub_eq]
  have hws_get : ws[idx.val] = w := by
    have : (lzParse (refPrefix b) ++ exampleBlocks b hb)[p + j.val]'(by
        rw [List.length_append]; omega) = (exampleBlocks b hb)[j.val]'hj_lt := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
    simpa [ws, idx, hws_eq, w] using this
  rwa [hws_get, ← hx_eq]

/-- **Non-rightmost source-in-`A` bit-cost lower bound** (`main.tex:413`):
any distance assignment pointing every suffix phrase into `A_b = refPrefix b` has total pointer
entropy `∑_{j=0}^{M-1} log₂(d_{p+j}) ≥ 2 n_b - 3 · 2^{2b} - (2b + 1) · 2^b` (`= 2 n_b - o(n_b)`). -/
theorem exampleString_nonRightmost_cost_ge {b : ℕ} (hb : 3 ≤ b)
    (dist : Fin (relzParse (examplePrefixLen b) (exampleString b hb)).length → ℕ)
    (hsrc : ∀ j : Fin ((2 ^ b - 1) * 2 ^ b),
      let p := (lzParse (refPrefix b)).length
      let idx : Fin (relzParse (examplePrefixLen b) (exampleString b hb)).length :=
        ⟨p + j.val, by
          rw [relzParse_exampleString_eq hb, List.length_append, length_exampleBlocks hb]; omega⟩
      phraseStart (relzParse (examplePrefixLen b) (exampleString b hb)) idx.val - dist idx <
        (refPrefix b).length) :
    2 * ((exampleString b hb).length : ℝ) - 3 * (2 : ℝ) ^ (2 * b) -
        ((2 * b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ b ≤
      ∑ j : Fin ((2 ^ b - 1) * 2 ^ b),
        Real.logb 2 (dist ⟨(lzParse (refPrefix b)).length + j.val, by
          rw [relzParse_exampleString_eq hb, List.length_append, length_exampleBlocks hb]
          omega⟩ : ℝ) := by
  set M := (2 ^ b - 1) * 2 ^ b
  have hpow8 : 8 ≤ 2 ^ b := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hM_pos : 1 ≤ M := by
    have : 7 * 8 ≤ (2 ^ b - 1) * 2 ^ b := Nat.mul_le_mul (by omega) hpow8
    dsimp only [M]; omega
  -- Step 1: Each suffix phrase `j` satisfies `dist (p + j) ≥ j * b + 1 ≥ j + 1`.
  have hdist_ge : ∀ j : Fin M,
      Real.logb 2 ((j.val + 1 : ℕ) : ℝ) ≤
        Real.logb 2 (dist ⟨(lzParse (refPrefix b)).length + j.val, by
          rw [relzParse_exampleString_eq hb, List.length_append, length_exampleBlocks hb]
          omega⟩ : ℝ) := by
    intro j
    have hs := hsrc j
    dsimp only at hs
    rw [phraseStart_exampleString_suffix hb j.isLt] at hs
    have hd_ge : j.val + 1 ≤ dist ⟨(lzParse (refPrefix b)).length + j.val, by
        rw [relzParse_exampleString_eq hb, List.length_append, length_exampleBlocks hb]
        omega⟩ := by
      have : j.val ≤ j.val * b := Nat.le_mul_of_pos_right j.val (by omega)
      omega
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hd_ge)
  -- Step 2: Sum over `j : Fin M` gives `log₂(M!) ≥ M log₂ M - M / log 2`.
  have hsum_ge : (M : ℝ) * Real.logb 2 (M : ℝ) - (M : ℝ) / Real.log 2 ≤
      ∑ j : Fin M,
        Real.logb 2 (dist ⟨(lzParse (refPrefix b)).length + j.val, by
          rw [relzParse_exampleString_eq hb, List.length_append, length_exampleBlocks hb]
          omega⟩ : ℝ) := by
    calc (M : ℝ) * Real.logb 2 (M : ℝ) - (M : ℝ) / Real.log 2
        ≤ Real.logb 2 (M.factorial : ℝ) := mul_logb_sub_le_logb_factorial hM_pos
      _ = ∑ j : Fin M, Real.logb 2 ((j.val + 1 : ℕ) : ℝ) :=
          (sum_logb_succ_eq_logb_factorial M).symm
      _ ≤ _ := Finset.sum_le_sum fun j _ => hdist_ge j
  -- Step 3: Lower-bound `M log₂ M - M / log 2` using `M = 2^{2b} - 2^b ≥ 2^{2b - 1}`.
  have hM_eq : (M : ℝ) = (2 : ℝ) ^ (2 * b) - (2 : ℝ) ^ b := by
    have hcast : ((M + 2 ^ b : ℕ) : ℝ) = ((2 ^ (2 * b) : ℕ) : ℝ) := by
      exact_mod_cast sub_one_mul_two_pow_add b
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hcast
    linarith
  have hM_ge_half : (2 : ℝ) ^ (2 * b - 1) ≤ (M : ℝ) := by
    have hpow_half : (2 : ℝ) ^ (2 * b) = 2 * (2 : ℝ) ^ (2 * b - 1) := by
      conv_lhs => rw [show 2 * b = (2 * b - 1) + 1 by omega, pow_succ]
      ring
    have h2b_le : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (2 * b - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show b ≤ 2 * b - 1 by omega)
    linarith [hM_eq]
  have hlogM_ge : (2 * (b : ℝ) - 1) ≤ Real.logb 2 (M : ℝ) := by
    calc (2 * (b : ℝ) - 1)
        = ((2 * b - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
      _ = Real.logb 2 ((2 : ℝ) ^ (2 * b - 1)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (M : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hM_ge_half
  have hM_le_sq : (M : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by
    linarith [hM_eq, show (0 : ℝ) ≤ (2 : ℝ) ^ b by positivity]
  have hdiv_le : (M : ℝ) / Real.log 2 ≤ 2 * (2 : ℝ) ^ (2 * b) := by
    calc (M : ℝ) / Real.log 2
        = (M : ℝ) * (1 / Real.log 2) := by ring
      _ ≤ (2 : ℝ) ^ (2 * b) * 2 :=
          mul_le_mul hM_le_sq inv_log_two_le_two (by positivity) (by positivity)
      _ = 2 * (2 : ℝ) ^ (2 * b) := by ring
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hprod_ge : (M : ℝ) * (2 * (b : ℝ) - 1) ≤ (M : ℝ) * Real.logb 2 (M : ℝ) :=
    mul_le_mul_of_nonneg_left hlogM_ge hM_nn
  have hn_cast : ((exampleString b hb).length : ℝ) = (b : ℝ) * (2 : ℝ) ^ (2 * b) + (2 : ℝ) ^ b := by
    rw [length_exampleString hb]; push_cast; ring
  have hfinal :
      2 * ((exampleString b hb).length : ℝ) - 3 * (2 : ℝ) ^ (2 * b) -
          ((2 * b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ b ≤
        (M : ℝ) * (2 * (b : ℝ) - 1) - 2 * (2 : ℝ) ^ (2 * b) := by
    rw [hn_cast, hM_eq]; push_cast; linarith
  linarith

/-- **Example 1 — Failure of non-rightmost encodings** (`arXiv:1903.01909`, Section 4,
`main.tex:408-414`): for every `b ≥ 8`, any encoding of `relzParse (examplePrefixLen b) T_b` whose
suffix phrases point into `A_b = refPrefix b` exceeds `n_b · H_0(T_b) + (1 / 2) n_b` bits
(hence cannot achieve `n_b H_0(T_b) + o(n_b log₂ 3)`). -/
theorem example_nonRightmost_fails_entropy {b : ℕ} (hb : 8 ≤ b)
    (dist : Fin (relzParse (examplePrefixLen b) (exampleString b (by omega))).length → ℕ)
    (hsrc : ∀ j : Fin ((2 ^ b - 1) * 2 ^ b),
      let p := (lzParse (refPrefix b)).length
      let idx : Fin (relzParse (examplePrefixLen b) (exampleString b (by omega))).length :=
        ⟨p + j.val, by
          rw [relzParse_exampleString_eq (by omega), List.length_append,
            length_exampleBlocks (by omega)]; omega⟩
      phraseStart (relzParse (examplePrefixLen b) (exampleString b (by omega))) idx.val - dist idx <
        (refPrefix b).length) :
    ((exampleString b (by omega)).length : ℝ) * empiricalEntropy0 (exampleString b (by omega)) +
        (1 / 2 : ℝ) * ((exampleString b (by omega)).length : ℝ) ≤
      ∑ j : Fin ((2 ^ b - 1) * 2 ^ b),
        Real.logb 2 (dist ⟨(lzParse (refPrefix b)).length + j.val, by
          rw [relzParse_exampleString_eq (by omega), List.length_append,
            length_exampleBlocks (by omega)]
          omega⟩ : ℝ) := by
  have hb3 : 3 ≤ b := by omega
  have hcost := exampleString_nonRightmost_cost_ge hb3 dist hsrc
  have hent := exampleString_empiricalEntropy0_le hb3
  have hn_cast :
      ((exampleString b hb3).length : ℝ) = (b : ℝ) * (2 : ℝ) ^ (2 * b) + (2 : ℝ) ^ b := by
    rw [length_exampleString hb3]; push_cast; ring
  have h4b3 : ((4 * b + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast four_mul_add_three_le_two_pow (by omega)
  have hsq : (2 : ℝ) ^ (2 * b) = (2 : ℝ) ^ b * (2 : ℝ) ^ b := by rw [two_mul, pow_add]
  have hlow : ((4 * b + 3 : ℕ) : ℝ) * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (2 * b) := by
    rw [hsq]; exact mul_le_mul_of_nonneg_right h4b3 (by positivity)
  have hb_r : (8 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h2b_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by positivity
  have h4_le : 4 * (2 : ℝ) ^ (2 * b) ≤ (1 / 2 : ℝ) * ((b : ℝ) * (2 : ℝ) ^ (2 * b)) := by nlinarith
  push_cast at hcost hent hlow
  linarith

/-- **Fixed-width `log₂ n` bit-cost lower bound** (`main.tex:406-414`):
spending `log₂ n_b` bits per suffix phrase of `relzParse (examplePrefixLen b) T_b` costs at least
`2 n_b - (2b + 2) · 2^b` bits (`= 2 n_b - o(n_b)`). -/
theorem exampleString_fixedWidth_cost_ge {b : ℕ} (hb : 3 ≤ b) :
    2 * ((exampleString b hb).length : ℝ) - ((2 * b + 2 : ℕ) : ℝ) * (2 : ℝ) ^ b ≤
      (((2 ^ b - 1) * 2 ^ b : ℕ) : ℝ) * Real.logb 2 ((exampleString b hb).length : ℝ) := by
  have hn_cast : ((exampleString b hb).length : ℝ) = (b : ℝ) * (2 : ℝ) ^ (2 * b) + (2 : ℝ) ^ b := by
    rw [length_exampleString hb]; push_cast; ring
  have hM_eq : (((2 ^ b - 1) * 2 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ (2 * b) - (2 : ℝ) ^ b := by
    have hcast : (((2 ^ b - 1) * 2 ^ b + 2 ^ b : ℕ) : ℝ) = ((2 ^ (2 * b) : ℕ) : ℝ) := by
      exact_mod_cast sub_one_mul_two_pow_add b
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hcast
    linarith
  have hlog_ge : 2 * (b : ℝ) ≤ Real.logb 2 ((exampleString b hb).length : ℝ) := by
    have hle : (2 : ℝ) ^ (2 * b) ≤ ((exampleString b hb).length : ℝ) := by
      rw [hn_cast]
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
      have h2b_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by positivity
      have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
      nlinarith
    calc 2 * (b : ℝ) = ((2 * b : ℕ) : ℝ) := by push_cast; ring
      _ = Real.logb 2 ((2 : ℝ) ^ (2 * b)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 ((exampleString b hb).length : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  have hM_nn : (0 : ℝ) ≤ (((2 ^ b - 1) * 2 ^ b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hprod := mul_le_mul_of_nonneg_left hlog_ge hM_nn
  rw [hM_eq] at hprod ⊢
  calc 2 * ((exampleString b hb).length : ℝ) - ((2 * b + 2 : ℕ) : ℝ) * (2 : ℝ) ^ b
      = ((2 : ℝ) ^ (2 * b) - (2 : ℝ) ^ b) * (2 * (b : ℝ)) := by
        rw [hn_cast]; push_cast; ring
    _ ≤ ((2 : ℝ) ^ (2 * b) - (2 : ℝ) ^ b) * Real.logb 2 ((exampleString b hb).length : ℝ) := hprod

/-- **Example 1 — Failure of fixed-width `log₂ n` distance encoding** (`main.tex:406-414`):
for every `b ≥ 5`, spending `log₂ n_b` bits on each suffix phrase of
`relzParse (examplePrefixLen b) T_b` exceeds `n_b · H_0(T_b) + (1 / 2) n_b` bits
(hence cannot achieve `n_b H_0(T_b) + o(n_b log₂ 3)`). -/
theorem example_fixedWidth_fails_entropy {b : ℕ} (hb : 5 ≤ b) :
    ((exampleString b (by omega)).length : ℝ) * empiricalEntropy0 (exampleString b (by omega)) +
        (1 / 2 : ℝ) * ((exampleString b (by omega)).length : ℝ) ≤
      (((2 ^ b - 1) * 2 ^ b : ℕ) : ℝ) * Real.logb 2 ((exampleString b (by omega)).length : ℝ) := by
  have hb3 : 3 ≤ b := by omega
  have hcost := exampleString_fixedWidth_cost_ge hb3
  have hent := exampleString_empiricalEntropy0_le hb3
  have hn_cast :
      ((exampleString b hb3).length : ℝ) = (b : ℝ) * (2 : ℝ) ^ (2 * b) + (2 : ℝ) ^ b := by
    rw [length_exampleString hb3]; push_cast; ring
  have h4b3 : ((4 * b + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast four_mul_add_three_le_two_pow hb
  have hsq : (2 : ℝ) ^ (2 * b) = (2 : ℝ) ^ b * (2 : ℝ) ^ b := by rw [two_mul, pow_add]
  have hlow : ((4 * b + 3 : ℕ) : ℝ) * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (2 * b) := by
    rw [hsq]; exact mul_le_mul_of_nonneg_right h4b3 (by positivity)
  have hb_r : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h2b_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by positivity
  have h1_le : (2 : ℝ) ^ (2 * b) ≤ (1 / 2 : ℝ) * ((b : ℝ) * (2 : ℝ) ^ (2 * b)) := by nlinarith
  have hc2 : ((2 * b + 2 : ℕ) : ℝ) = 2 * (b : ℝ) + 2 := by push_cast; ring
  have hc1 : ((2 * b + 1 : ℕ) : ℝ) = 2 * (b : ℝ) + 1 := by push_cast; ring
  have hc4 : ((4 * b + 3 : ℕ) : ℝ) = 4 * (b : ℝ) + 3 := by push_cast; ring
  rw [hc2] at hcost; rw [hc1] at hent; rw [hc4] at hlow
  linarith

end ExampleFailureBounds

/-! ## Concrete joint non-vacuity witnesses for the main results -/

section NonVacuityWitnesses

/-- Concrete non-degenerate witness for `relzParse`, `encodeRightmost`, `decodeTokens`, and
`encodeBitsRightmost` on a 10-symbol ternary string containing all three symbols `{0, 1, 2}`. -/
theorem witness_relz_lossless_coder :
    let T : List (Fin 3) := [0, 1, 2, 0, 1, 0, 1, 2, 0, 1]
    let ws := relzParse 4 T
    ws.flatten = T ∧
    IsLzLike [] ws ∧
    decodeTokens (encodeRightmost ws) = T ∧
    ((encodeBitsRightmost ws).length : ℝ) ≤ rightmostCostBound 3 3 ws := by
  intro T ws
  have hws : IsLzLike [] ws := isLzLike_relzParse 4 T
  refine ⟨flatten_relzParse 4 T, hws, ?_, length_encodeBitsRightmost_le (by norm_num) hws⟩
  rw [decodeTokens_encodeRightmost hws, flatten_relzParse]

/-- Concrete instantiation of **Theorem 1** (`relz_encodeBitsRightmost_entropy_bound`) for a
ternary alphabet (`σ = 3`) and order `k = 1`, certifying non-vacuity of the asymptotic
hypotheses. -/
theorem witness_theorem1_ternary :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (ℓ : ℕ) (T : List (Fin 3)),
      T.length = n →
      ((encodeBitsRightmost (relzParse ℓ T)).length : ℝ) ≤
        (n : ℝ) * empiricalEntropy 1 T + (1 / 4 : ℝ) * ((n : ℝ) * Real.logb 2 3) := by
  have hk : Tendsto (fun n : ℕ => ((1 : ℕ) : ℝ) / Real.logb ((3 : ℕ) : ℝ) (n : ℝ)) atTop (𝓝 0) := by
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have htop : Tendsto (fun n : ℕ => Real.logb 3 (n : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      simpa [Real.logb, div_eq_mul_inv] using
        h1.atTop_mul_const (inv_pos.2 hlog3)
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop
  exact relz_encodeBitsRightmost_entropy_bound (M := 3) (by norm_num)
    (fun _ => 3) (fun _ => 1) (fun _ _ => by omega)
    (fun n hn => by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
      simp only [Nat.cast_ofNat]; linarith)
    hk (1 / 4) (by norm_num)

/-- Concrete ground witness for **Theorem 2** (`relz_lower_bound`) at `m = 1` (`|T_1| = 20`,
`ℓ_1 = 12`). -/
theorem witness_theorem2_m1 :
    (lowerBoundString 1).length = 20 ∧
    lowerBoundPrefixLen 1 = 12 ∧
    (1 / 30 : ℝ) * ((lzParse (lowerBoundString 1)).length : ℝ) * Real.logb 2 20 ≤
      ((relzParse 12 (lowerBoundString 1)).length : ℝ) := by
  have hlen : (lowerBoundString 1).length = 20 := by
    rw [length_lowerBoundString]; norm_num
  have hpref : lowerBoundPrefixLen 1 = 12 := by
    rw [lowerBoundPrefixLen_eq]; norm_num
  refine ⟨hlen, hpref, ?_⟩
  have h := relz_lower_bound (m := 1) le_rfl
  rwa [hlen, hpref] at h

/-- Concrete ground witness for **Example 1** at `b = 8` (`|T_8| = 524,544`), jointly exhibiting a
genuine source-in-`A` distance assignment whose cost exceeds `n_8 · H_0(T_8) + (1 / 2) n_8`. -/
theorem witness_example1_b8 :
    (exampleString 8 (by norm_num)).length = 524544 ∧
    ∃ dist : Fin (relzParse (examplePrefixLen 8) (exampleString 8 (by norm_num))).length → ℕ,
      (524544 : ℝ) * empiricalEntropy0 (exampleString 8 (by norm_num)) + (1 / 2 : ℝ) * 524544 ≤
        ∑ j : Fin ((2 ^ 8 - 1) * 2 ^ 8),
          Real.logb 2 (dist ⟨(lzParse (refPrefix 8)).length + j.val, by
            rw [relzParse_exampleString_eq (by norm_num), List.length_append,
              length_exampleBlocks (by norm_num)]; omega⟩ : ℝ) := by
  have hlen : (exampleString 8 (by norm_num)).length = 524544 := by
    rw [length_exampleString (by norm_num)]; norm_num
  refine ⟨hlen, ?_⟩
  obtain ⟨dist, hdist⟩ := exists_sourceInRef_dist (b := 8) (by norm_num)
  refine ⟨dist, ?_⟩
  have hfail := example_nonRightmost_fails_entropy (b := 8) (by norm_num) dist
    (fun j => (hdist j).2.1)
  rwa [hlen] at hfail

end NonVacuityWitnesses

end Papers.arxiv_1903_01909
