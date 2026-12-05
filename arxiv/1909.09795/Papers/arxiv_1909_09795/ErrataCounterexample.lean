module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nguyen Quang Huy, Bui Trong Kien, Gue Myung Lee,
and Nguyen Van Tuyen, "Second-order optimality conditions for multiobjective optimization problems
with constraints", arXiv:1909.09795 (v1), https://arxiv.org/abs/1909.09795. Original paper
copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1909_09795.OptimalityConditions

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Nat.Pairing

/-!
# Non-Surjective Derivative Counterexample for Theorem 3.4 (`arXiv:1909.09795v1`)

Genuine-carrier counterexample verifying the first statement discrepancy documented in `README.md`
(`## Formalization Notes`): `main_result_nonsurjective_counterexample` constructs `X = ℝ`,
`Y = lp (fun _ : ℕ ↦ ℝ) 2`, a strictly Fréchet differentiable constraint `H_err` with
`H_err'(0) = 0` (closed range `{0}`) and a convex subset `K_err ⊆ H_err''(0; 1)` whose span is
dense in `Y`, for which `xHat = 0` is weakly Pareto efficient for `f₁(x) = -x` on
`{H_err x = 0} = {0}` and `d = 1` is critical, yet no nonzero multiplier `(μ₁, x*, y*)` satisfies
the conclusion of Theorem 3.4.

## Source correspondence
- `main.tex` (`arXiv:1909.09795v1`), Theorem 3.4 (`lines 636–678`) and Theorem 3.3
  (`lines 611–634, 765–777`).
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise BigOperators ENNReal

namespace Papers.arxiv_1909_09795

/-! ### Counterexample to Theorem 3.4 When `H'(xHat)` Is Not Surjective -/

section NonSurjectiveCounterexample

/-- Real square-summable sequence space `ℓ²(ℕ)`. -/
abbrev Ell2 := lp (fun _ : ℕ ↦ ℝ) 2

/-- Dyadically scaled coordinate vector in `ℓ²(ℕ)` indexed by a natural code. -/
noncomputable def codeVec (code : ℕ) : Ell2 :=
  let n := code / 2 + 8
  let s : ℝ := if code % 2 = 0 then 1 else -1
  lp.single 2 n (s * (1 / 2 : ℝ) ^ (code / 2))

private lemma norm_codeVec_le_one (code : ℕ) : ‖codeVec code‖ ≤ 1 := by
  dsimp [codeVec]
  rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_mul]
  have hs : |if code % 2 = 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
  rw [hs, one_mul, abs_of_pos (by positivity)]
  exact pow_le_one₀ (by positivity) (by norm_num)

private lemma codeVec_apply_six (code : ℕ) : codeVec code 6 = 0 := by
  dsimp [codeVec]; rw [Pi.single_apply, ite_eq_right (by omega)]

private lemma codeVec_apply_seven (code : ℕ) : codeVec code 7 = 0 := by
  dsimp [codeVec]; rw [Pi.single_apply, ite_eq_right (by omega)]

/-- First guard vector `e₆` in `ℓ²(ℕ)`. -/
noncomputable def guard0 : Ell2 := lp.single 2 6 1
/-- Second guard vector `-e₆ + e₇` in `ℓ²(ℕ)`. -/
noncomputable def guard1 : Ell2 := lp.single 2 6 (-1) + lp.single 2 7 1
/-- Third guard vector `-e₇` in `ℓ²(ℕ)`. -/
noncomputable def guard2 : Ell2 := lp.single 2 7 (-1)

/-- Guard vectors indexed by `Fin 3` separating convex combinations in coordinates `6` and `7`. -/
noncomputable def guardVec : Fin 3 → Ell2
  | 0 => guard0
  | 1 => guard1
  | 2 => guard2

private lemma norm_guardVec_le_two (r : Fin 3) : ‖guardVec r‖ ≤ 2 := by
  fin_cases r
  · simp [guardVec, guard0, lp.norm_single]
  · dsimp only [guardVec, guard1]
    refine (norm_add_le _ _).trans ?_
    rw [lp.norm_single (by norm_num), lp.norm_single (by norm_num)]
    norm_num
  · simp [guardVec, guard2, lp.norm_single]

private lemma guardVec_apply_six_int (r : Fin 3) :
    ∃ c : ℤ, guardVec r 6 = (c : ℝ) := by
  fin_cases r
  · refine ⟨1, ?_⟩; dsimp [guardVec, guard0]; simp
  · refine ⟨-1, ?_⟩; dsimp [guardVec, guard1]; simp [show (6 : ℕ) ≠ 7 by omega]
  · refine ⟨0, ?_⟩; dsimp [guardVec, guard2]; simp [show (6 : ℕ) ≠ 7 by omega]

private lemma guardVec_apply_seven_int (r : Fin 3) :
    ∃ c : ℤ, guardVec r 7 = (c : ℝ) := by
  fin_cases r
  · refine ⟨0, ?_⟩; dsimp [guardVec, guard0]; simp [show (7 : ℕ) ≠ 6 by omega]
  · refine ⟨1, ?_⟩; dsimp [guardVec, guard1]; simp [show (7 : ℕ) ≠ 6 by omega]
  · refine ⟨-1, ?_⟩; dsimp [guardVec, guard2]; simp

/-- Signed standard basis vectors `±e₀, …, ±e₅` in `ℓ²(ℕ)` indexed by `Fin 12`. -/
noncomputable def basisAnchor (idx : Fin 12) : Ell2 :=
  lp.single 2 (idx.1 / 2) (if idx.1 % 2 = 0 then 1 else -1)

private lemma norm_basisAnchor_le_one (idx : Fin 12) : ‖basisAnchor idx‖ ≤ 1 := by
  dsimp [basisAnchor]
  rw [lp.norm_single (by norm_num), Real.norm_eq_abs]
  split_ifs <;> norm_num

private lemma basisAnchor_apply_six (idx : Fin 12) : basisAnchor idx 6 = 0 := by
  have hlt : idx.1 / 2 ≠ 6 := by have := idx.2; omega
  dsimp [basisAnchor]; rw [Pi.single_apply, ite_eq_right fun h ↦ absurd h hlt.symm]

private lemma basisAnchor_apply_seven (idx : Fin 12) : basisAnchor idx 7 = 0 := by
  have hlt : idx.1 / 2 ≠ 7 := by have := idx.2; omega
  dsimp [basisAnchor]; rw [Pi.single_apply, ite_eq_right fun h ↦ absurd h hlt.symm]

private noncomputable def mixVec (qa qc qg : List ℕ) : Ell2 :=
  let M : ℕ := qa.length + qc.length + qg.length
  if M = 0 then basisAnchor 0
  else (1 / (M : ℝ)) •
    ((qa.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum +
      (qc.map codeVec).sum +
      (qg.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum)

private lemma norm_mixVec_le_two (qa qc qg : List ℕ) : ‖mixVec qa qc qg‖ ≤ 2 := by
  dsimp [mixVec]; split_ifs with hM
  · exact (norm_basisAnchor_le_one 0).trans (by norm_num)
  · have hMpos : (0 : ℝ) < ((qa.length + qc.length + qg.length : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum1 : ∀ xs : List ℕ,
        ‖(xs.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum‖ ≤ 2 * (xs.length : ℝ) := fun xs ↦ by
      induction xs with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc ‖basisAnchor (Fin.ofNat 12 a) + (t.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum‖
            ≤ ‖basisAnchor (Fin.ofNat 12 a)‖ +
                ‖(t.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum‖ := norm_add_le _ _
          _ ≤ 1 + 2 * (t.length : ℝ) := add_le_add (norm_basisAnchor_le_one _) ih
          _ ≤ 2 * ((t.length : ℝ) + 1) := by linarith
    have hsum2 : ∀ xs : List ℕ, ‖(xs.map codeVec).sum‖ ≤ 2 * (xs.length : ℝ) := fun xs ↦ by
      induction xs with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc ‖codeVec a + (t.map codeVec).sum‖
            ≤ ‖codeVec a‖ + ‖(t.map codeVec).sum‖ := norm_add_le _ _
          _ ≤ 1 + 2 * (t.length : ℝ) := add_le_add (norm_codeVec_le_one a) ih
          _ ≤ 2 * ((t.length : ℝ) + 1) := by linarith
    have hsum3 : ∀ xs : List ℕ,
        ‖(xs.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum‖ ≤ 2 * (xs.length : ℝ) := fun xs ↦ by
      induction xs with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc ‖guardVec (Fin.ofNat 3 a) + (t.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum‖
            ≤ ‖guardVec (Fin.ofNat 3 a)‖ +
                ‖(t.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum‖ := norm_add_le _ _
          _ ≤ 2 + 2 * (t.length : ℝ) := add_le_add (norm_guardVec_le_two _) ih
          _ = 2 * ((t.length : ℝ) + 1) := by ring
    have hnum : ‖(qa.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum +
        (qc.map codeVec).sum +
        (qg.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum‖ ≤
        2 * ((qa.length + qc.length + qg.length : ℕ) : ℝ) := by
      push_cast
      calc ‖(qa.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum +
              (qc.map codeVec).sum +
              (qg.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum‖
          ≤ ‖(qa.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum + (qc.map codeVec).sum‖ +
              ‖(qg.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum‖ := norm_add_le _ _
        _ ≤ ‖(qa.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum‖ +
              ‖(qc.map codeVec).sum‖ +
              ‖(qg.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 2 * (qa.length : ℝ) + 2 * (qc.length : ℝ) + 2 * (qg.length : ℝ) :=
            add_le_add (add_le_add (hsum1 qa) (hsum2 qc)) (hsum3 qg)
        _ = 2 * ((qa.length : ℝ) + (qc.length : ℝ) + (qg.length : ℝ)) := by ring
    calc (1 / ((qa.length + qc.length + qg.length : ℕ) : ℝ)) *
          ‖(qa.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum +
            (qc.map codeVec).sum +
            (qg.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum‖
        ≤ (1 / ((qa.length + qc.length + qg.length : ℕ) : ℝ)) *
            (2 * ((qa.length + qc.length + qg.length : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 2 := by field_simp [hMpos.ne']

private noncomputable def rationalCubePoint (j : ℕ) : Ell2 :=
  let d := (Encodable.decode (α := List ℕ × List ℕ × List ℕ × ℕ) j).getD ([], [], [], 0)
  let qa := d.1
  let qc := d.2.1
  let qg := d.2.2.1
  if qa.length + qc.length + qg.length ≤ j + 1 then mixVec qa qc qg else basisAnchor 0

private lemma norm_rationalCubePoint_le_two (j : ℕ) : ‖rationalCubePoint j‖ ≤ 2 := by
  dsimp [rationalCubePoint]; split_ifs
  · exact norm_mixVec_le_two _ _ _
  · exact (norm_basisAnchor_le_one 0).trans (by norm_num)

private lemma not_one_div_two_pow_add_int_div_nat_eq_zero {j M : ℕ} (hM0 : 0 < M)
    (hM_le : M ≤ j + 1) (c : ℤ) :
    (1 / 2 : ℝ) ^ (j + 2) + (c : ℝ) / (M : ℝ) ≠ 0 := by
  intro heq
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0.ne'
  have h2_ne : (2 : ℝ) ^ (j + 2) ≠ 0 := by positivity
  have hreal : (M : ℝ) + (c : ℝ) * (2 : ℝ) ^ (j + 2) = 0 := by
    have hmul := congrArg (fun t : ℝ ↦ t * ((M : ℝ) * (2 : ℝ) ^ (j + 2))) heq
    simp only [zero_mul, add_mul, one_div_pow] at hmul
    have h1 : 1 / (2 : ℝ) ^ (j + 2) * ((M : ℝ) * (2 : ℝ) ^ (j + 2)) = (M : ℝ) := by
      field_simp [h2_ne]
    have h2 : (c : ℝ) / (M : ℝ) * ((M : ℝ) * (2 : ℝ) ^ (j + 2)) =
        (c : ℝ) * (2 : ℝ) ^ (j + 2) := by
      field_simp [hM_ne]
    rw [h1, h2] at hmul
    linarith
  have hint : (M : ℤ) + c * (2 : ℤ) ^ (j + 2) = 0 := by exact_mod_cast hreal
  have hdvd : (2 : ℤ) ^ (j + 2) ∣ (M : ℤ) := ⟨-c, by linarith⟩
  have hle_int : (2 : ℤ) ^ (j + 2) ≤ (M : ℤ) := Int.le_of_dvd (by positivity) hdvd
  have hle_nat : 2 ^ (j + 2) ≤ M := by exact_mod_cast hle_int
  have hlt : j + 2 < 2 ^ (j + 2) := Nat.lt_two_pow_self
  omega

private lemma rationalCubePoint_apply_six (j : ℕ) :
    rationalCubePoint j 6 = 0 ∨
      ∃ (M : ℕ) (c : ℤ), 0 < M ∧ M ≤ j + 1 ∧ rationalCubePoint j 6 = (c : ℝ) / (M : ℝ) := by
  dsimp only [rationalCubePoint]; split_ifs with hlen
  · dsimp only [mixVec]; split_ifs with hM
    · exact Or.inl (basisAnchor_apply_six 0)
    · right
      have h1 : ∀ xs : List ℕ, (xs.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum 6 = 0 :=
        fun xs ↦ by
        induction xs with
        | nil => rfl
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, lp.coeFn_add, Pi.add_apply,
            basisAnchor_apply_six, ih, add_zero]
      have h2 : ∀ xs : List ℕ, (xs.map codeVec).sum 6 = 0 := fun xs ↦ by
        induction xs with
        | nil => rfl
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, lp.coeFn_add, Pi.add_apply,
            codeVec_apply_six, ih, add_zero]
      have h3 : ∀ xs : List ℕ, ∃ c : ℤ,
          (xs.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum 6 = (c : ℝ) := fun xs ↦ by
        induction xs with
        | nil => exact ⟨0, by simp⟩
        | cons a t ih =>
          obtain ⟨c1, hc1⟩ := guardVec_apply_six_int (Fin.ofNat 3 a)
          obtain ⟨c2, hc2⟩ := ih
          refine ⟨c1 + c2, ?_⟩
          rw [List.map_cons, List.sum_cons, lp.coeFn_add, Pi.add_apply, hc1, hc2, Int.cast_add]
      set d := (Encodable.decode (α := List ℕ × List ℕ × List ℕ × ℕ) j).getD ([], [], [], 0)
      obtain ⟨c, hc⟩ := h3 d.2.2.1
      refine ⟨d.1.length + d.2.1.length + d.2.2.1.length, c, Nat.pos_of_ne_zero hM, hlen, ?_⟩
      simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        h1, h2, hc, add_zero, zero_add, one_div_mul_eq_div]
  · exact Or.inl (basisAnchor_apply_six 0)

private lemma rationalCubePoint_apply_seven (j : ℕ) :
    rationalCubePoint j 7 = 0 ∨
      ∃ (M : ℕ) (c : ℤ), 0 < M ∧ M ≤ j + 1 ∧ rationalCubePoint j 7 = (c : ℝ) / (M : ℝ) := by
  dsimp only [rationalCubePoint]; split_ifs with hlen
  · dsimp only [mixVec]; split_ifs with hM
    · exact Or.inl (basisAnchor_apply_seven 0)
    · right
      have h1 : ∀ xs : List ℕ, (xs.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum 7 = 0 :=
        fun xs ↦ by
        induction xs with
        | nil => rfl
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, lp.coeFn_add, Pi.add_apply,
            basisAnchor_apply_seven, ih, add_zero]
      have h2 : ∀ xs : List ℕ, (xs.map codeVec).sum 7 = 0 := fun xs ↦ by
        induction xs with
        | nil => rfl
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, lp.coeFn_add, Pi.add_apply,
            codeVec_apply_seven, ih, add_zero]
      have h3 : ∀ xs : List ℕ, ∃ c : ℤ,
          (xs.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum 7 = (c : ℝ) := fun xs ↦ by
        induction xs with
        | nil => exact ⟨0, by simp⟩
        | cons a t ih =>
          obtain ⟨c1, hc1⟩ := guardVec_apply_seven_int (Fin.ofNat 3 a)
          obtain ⟨c2, hc2⟩ := ih
          refine ⟨c1 + c2, ?_⟩
          rw [List.map_cons, List.sum_cons, lp.coeFn_add, Pi.add_apply, hc1, hc2, Int.cast_add]
      set d := (Encodable.decode (α := List ℕ × List ℕ × List ℕ × ℕ) j).getD ([], [], [], 0)
      obtain ⟨c, hc⟩ := h3 d.2.2.1
      refine ⟨d.1.length + d.2.1.length + d.2.2.1.length, c, Nat.pos_of_ne_zero hM, hlen, ?_⟩
      simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        h1, h2, hc, add_zero, zero_add, one_div_mul_eq_div]
  · exact Or.inl (basisAnchor_apply_seven 0)

private noncomputable def oscSeq (k : ℕ) : Ell2 :=
  if k % 4 = 0 then
    guard0
  else if k % 4 = 1 then
    guard1
  else if k % 4 = 2 then
    guard2
  else
    let j := k / 4
    lp.single 2 6 ((1 / 2 : ℝ) ^ (j + 2)) + lp.single 2 7 ((1 / 2 : ℝ) ^ (j + 2)) +
      rationalCubePoint j

private lemma oscSeq_mod0 (j : ℕ) : oscSeq (4 * j) = guard0 := by
  have h0 : (4 * j) % 4 = 0 := by omega
  simp [oscSeq, h0]

private lemma oscSeq_mod1 (j : ℕ) : oscSeq (4 * j + 1) = guard1 := by
  have h1 : (4 * j + 1) % 4 = 1 := by omega
  simp [oscSeq, h1]

private lemma oscSeq_mod2 (j : ℕ) : oscSeq (4 * j + 2) = guard2 := by
  have h2 : (4 * j + 2) % 4 = 2 := by omega
  simp [oscSeq, h2]

private lemma oscSeq_mod3 (j : ℕ) :
    oscSeq (4 * j + 3) =
      lp.single 2 6 ((1 / 2 : ℝ) ^ (j + 2)) + lp.single 2 7 ((1 / 2 : ℝ) ^ (j + 2)) +
        rationalCubePoint j := by
  have h3 : (4 * j + 3) % 4 = 3 := by omega
  have hdiv : (4 * j + 3) / 4 = j := by omega
  dsimp only [oscSeq]
  rw [h3]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, hdiv]

private lemma oscSeq_mod3_apply_six_ne_zero (j : ℕ) : oscSeq (4 * j + 3) 6 ≠ 0 := by
  rw [oscSeq_mod3]
  simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply,
    ↓reduceIte, show (6 : ℕ) ≠ 7 by omega, add_zero]
  rcases rationalCubePoint_apply_six j with h0 | ⟨M, c, hM0, hM_le, hq⟩
  · rw [h0, add_zero]; positivity
  · rw [hq]; exact not_one_div_two_pow_add_int_div_nat_eq_zero hM0 hM_le c

private lemma oscSeq_mod3_apply_seven_ne_zero (j : ℕ) : oscSeq (4 * j + 3) 7 ≠ 0 := by
  rw [oscSeq_mod3]
  simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply,
    ↓reduceIte, show (7 : ℕ) ≠ 6 by omega, zero_add]
  rcases rationalCubePoint_apply_seven j with h0 | ⟨M, c, hM0, hM_le, hq⟩
  · rw [h0, add_zero]; positivity
  · rw [hq]; exact not_one_div_two_pow_add_int_div_nat_eq_zero hM0 hM_le c

private lemma norm_oscSeq_le_four (k : ℕ) : ‖oscSeq k‖ ≤ 4 := by
  have hk4 : k = 4 * (k / 4) ∨ k = 4 * (k / 4) + 1 ∨ k = 4 * (k / 4) + 2 ∨ k = 4 * (k / 4) + 3 := by
    omega
  rcases hk4 with hk | hk | hk | hk
  · rw [hk, oscSeq_mod0, guard0, lp.norm_single (by norm_num)]; norm_num
  · rw [hk, oscSeq_mod1]; exact (norm_guardVec_le_two 1).trans (by norm_num)
  · rw [hk, oscSeq_mod2, guard2, lp.norm_single (by norm_num)]; norm_num
  · rw [hk, oscSeq_mod3]
    set j := k / 4
    set a6 : Ell2 := lp.single 2 6 ((1 / 2 : ℝ) ^ (j + 2))
    set a7 : Ell2 := lp.single 2 7 ((1 / 2 : ℝ) ^ (j + 2))
    have ha6 : ‖a6‖ ≤ 1 := by
      dsimp only [a6]
      rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact pow_le_one₀ (by positivity) (by norm_num)
    have ha7 : ‖a7‖ ≤ 1 := by
      dsimp only [a7]
      rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact pow_le_one₀ (by positivity) (by norm_num)
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
      (norm_rationalCubePoint_le_two j))).trans ?_
    linarith

private lemma combo_oscSeq_ne_zero (k : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) • oscSeq k + θ • oscSeq (k + 1) ≠ 0 := by
  intro heq
  have h6 := congrArg (fun v : Ell2 ↦ v 6) heq
  have h7 := congrArg (fun v : Ell2 ↦ v 7) heq
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h6 h7
  have h6_zero : ((0 : Ell2) 6) = 0 := rfl
  have h7_zero : ((0 : Ell2) 7) = 0 := rfl
  rw [h6_zero] at h6
  rw [h7_zero] at h7
  have hk4 : k = 4 * (k / 4) ∨ k = 4 * (k / 4) + 1 ∨ k = 4 * (k / 4) + 2 ∨ k = 4 * (k / 4) + 3 := by
    omega
  generalize k / 4 = j at hk4
  rcases hk4 with rfl | rfl | rfl | rfl
  · rw [oscSeq_mod0, oscSeq_mod1, guard0, guard1] at h6 h7
    simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply,
      ↓reduceIte, show (6 : ℕ) ≠ 7 by omega, show (7 : ℕ) ≠ 6 by omega, add_zero, zero_add] at h6 h7
    linarith
  · rw [show 4 * j + 1 + 1 = 4 * j + 2 by ring, oscSeq_mod1, oscSeq_mod2,
      guard1, guard2] at h6 h7
    simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply,
      ↓reduceIte, show (6 : ℕ) ≠ 7 by omega, show (7 : ℕ) ≠ 6 by omega, add_zero, zero_add] at h6 h7
    linarith
  · rw [show 4 * j + 2 + 1 = 4 * j + 3 by ring, oscSeq_mod2, guard2] at h6 h7
    simp only [lp.single_apply, Pi.single_apply, ↓reduceIte, show (6 : ℕ) ≠ 7 by omega] at h6 h7
    have hθ_eq0 : θ = 0 := by
      rcases mul_eq_zero.mp (by linarith : θ * oscSeq (4 * j + 3) 6 = 0) with rfl | h0
      · rfl
      · exact absurd h0 (oscSeq_mod3_apply_six_ne_zero j)
    subst hθ_eq0
    linarith
  · rw [show 4 * j + 3 + 1 = 4 * (j + 1) by ring, oscSeq_mod0, guard0] at h6 h7
    simp only [lp.single_apply, Pi.single_apply, ↓reduceIte, show (7 : ℕ) ≠ 6 by omega] at h6 h7
    have h1θ_eq0 : 1 - θ = 0 := by
      rcases mul_eq_zero.mp (by linarith : (1 - θ) * oscSeq (4 * j + 3) 7 = 0) with h0 | h0
      · exact h0
      · exact absurd h0 (oscSeq_mod3_apply_seven_ne_zero j)
    rw [h1θ_eq0, zero_mul, zero_add, mul_one] at h6
    linarith

private noncomputable def oscCurve (t : ℝ) : Ell2 :=
  if t < 1 then
    oscSeq 1
  else
    let k := ⌊t⌋₊
    let θ := t - (k : ℝ)
    (1 - θ) • oscSeq k + θ • oscSeq (k + 1)

private lemma oscCurve_nat {k : ℕ} (hk : 1 ≤ k) : oscCurve (k : ℝ) = oscSeq k := by
  have hnot : ¬ ((k : ℝ) < 1) := not_lt.mpr (by exact_mod_cast hk)
  simp [oscCurve, hnot, Nat.floor_natCast]

private lemma oscCurve_ne_zero {t : ℝ} (ht : 1 ≤ t) : oscCurve t ≠ 0 := by
  have hnot : ¬ (t < 1) := not_lt.mpr ht
  simp only [oscCurve, hnot, ↓reduceIte]
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  exact combo_oscSeq_ne_zero ⌊t⌋₊ (by linarith) (by linarith)

private lemma norm_oscCurve_le_four (t : ℝ) : ‖oscCurve t‖ ≤ 4 := by
  by_cases ht : t < 1
  · simp only [oscCurve, ht, ↓reduceIte]; exact norm_oscSeq_le_four 1
  · simp only [oscCurve, ht, ↓reduceIte]
    have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith [not_lt.mp ht])
    have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h0 : 0 ≤ t - (⌊t⌋₊ : ℝ) := by linarith
    have h1 : 0 ≤ 1 - (t - (⌊t⌋₊ : ℝ)) := by linarith
    calc ‖(1 - (t - (⌊t⌋₊ : ℝ))) • oscSeq ⌊t⌋₊ + (t - (⌊t⌋₊ : ℝ)) • oscSeq (⌊t⌋₊ + 1)‖
        ≤ ‖(1 - (t - (⌊t⌋₊ : ℝ))) • oscSeq ⌊t⌋₊‖ + ‖(t - (⌊t⌋₊ : ℝ)) • oscSeq (⌊t⌋₊ + 1)‖ :=
          norm_add_le _ _
      _ = (1 - (t - (⌊t⌋₊ : ℝ))) * ‖oscSeq ⌊t⌋₊‖ + (t - (⌊t⌋₊ : ℝ)) * ‖oscSeq (⌊t⌋₊ + 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h0]
      _ ≤ (1 - (t - (⌊t⌋₊ : ℝ))) * 4 + (t - (⌊t⌋₊ : ℝ)) * 4 := by
          gcongr
          · exact norm_oscSeq_le_four _
          · exact norm_oscSeq_le_four _
      _ = 4 := by ring

private lemma lipschitzWith_oscCurve : LipschitzWith 8 oscCurve := by
  have hstep : ∀ k : ℕ, ‖oscSeq (k + 1) - oscSeq k‖ ≤ 8 := fun k ↦
    (norm_sub_le _ _).trans (by linarith [norm_oscSeq_le_four (k + 1), norm_oscSeq_le_four k])
  have hunit : ∀ (k : ℕ) {s t : ℝ}, (k : ℝ) ≤ s → s ≤ t → t ≤ (k : ℝ) + 1 →
      ‖oscCurve t - oscCurve s‖ ≤ 8 * (t - s) := fun k {s t} hks hst htk ↦ by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.cast_zero, zero_add] at hks htk
      rcases eq_or_lt_of_le htk with rfl | ht1
      · by_cases hs1 : s < 1
        · have hosc1 : oscCurve 1 = oscSeq 1 := by
            rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, oscCurve_nat le_rfl]
          have hosc_s : oscCurve s = oscSeq 1 := by simp [oscCurve, hs1]
          rw [hosc1, hosc_s, sub_self, norm_zero]
          linarith
        · have hs_eq : s = 1 := le_antisymm hst (not_lt.mp hs1)
          subst hs_eq; simp
      · have hs1 : s < 1 := hst.trans_lt ht1
        simp only [oscCurve, hs1, ht1, ↓reduceIte, sub_self, norm_zero]
        linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hs_eq : oscCurve s = (1 - (s - k)) • oscSeq k + (s - k) • oscSeq (k + 1) := by
        have hns : ¬ (s < 1) := not_lt.mpr (hk1.trans hks)
        rcases eq_or_lt_of_le htk with rfl | ht1
        · rcases eq_or_lt_of_le hst with rfl | hst'
          · have hk1' : 1 ≤ k + 1 := by omega
            rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, oscCurve_nat hk1']
            simp
          · have hfl : ⌊s⌋₊ = k := Nat.floor_eq_iff (by linarith) |>.mpr ⟨hks, by linarith⟩
            simp [oscCurve, hns, hfl]
        · have hfl : ⌊s⌋₊ = k := Nat.floor_eq_iff (by linarith) |>.mpr ⟨hks, by linarith⟩
          simp [oscCurve, hns, hfl]
      have ht_eq : oscCurve t = (1 - (t - k)) • oscSeq k + (t - k) • oscSeq (k + 1) := by
        rcases eq_or_lt_of_le htk with rfl | ht1
        · have hk1' : 1 ≤ k + 1 := by omega
          rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, oscCurve_nat hk1']
          simp
        · have hnt : ¬ (t < 1) := not_lt.mpr (hk1.trans (hks.trans hst))
          have hfl : ⌊t⌋₊ = k := Nat.floor_eq_iff (by linarith) |>.mpr ⟨hks.trans hst, ht1⟩
          simp [oscCurve, hnt, hfl]
      rw [ht_eq, hs_eq]
      have hdiff : ((1 - (t - k)) • oscSeq k + (t - k) • oscSeq (k + 1)) -
          ((1 - (s - k)) • oscSeq k + (s - k) • oscSeq (k + 1)) =
          (t - s) • (oscSeq (k + 1) - oscSeq k) := by
        match_scalars <;> ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst)]
      nlinarith [hstep k]
  have hge1 : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → ‖oscCurve b - oscCurve a‖ ≤ 8 * (b - a) :=
    fun {a b} ha1 hab ↦ by
      obtain ⟨N, hN⟩ : ∃ N : ℕ, b ≤ (⌊a⌋₊ + N : ℕ) := ⟨⌊b⌋₊ + 1, by
        push_cast; linarith [Nat.lt_floor_add_one b]⟩
      induction N generalizing a with
      | zero =>
        simp only [add_zero] at hN
        exact hunit ⌊a⌋₊ (Nat.floor_le (by linarith)) hab (hN.trans (by linarith))
      | succ N ih =>
        by_cases hb_le : b ≤ (⌊a⌋₊ + 1 : ℕ)
        · push_cast at hb_le
          exact hunit ⌊a⌋₊ (Nat.floor_le (by linarith)) hab hb_le
        · push_cast at hb_le; push Not at hb_le
          let m : ℝ := (⌊a⌋₊ : ℝ) + 1
          have ham : a ≤ m := (Nat.lt_floor_add_one a).le
          have hmb : m ≤ b := hb_le.le
          have hfl_m : ⌊m⌋₊ = ⌊a⌋₊ + 1 := by
            rw [show m = ((⌊a⌋₊ + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
          have h1 := hunit ⌊a⌋₊ (Nat.floor_le (by linarith)) ham le_rfl
          have h2 := ih (by linarith) hmb (by rw [hfl_m]; push_cast at hN ⊢; linarith)
          calc ‖oscCurve b - oscCurve a‖
              ≤ ‖oscCurve b - oscCurve m‖ + ‖oscCurve m - oscCurve a‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ 8 * (b - m) + 8 * (m - a) := add_le_add h2 h1
            _ = 8 * (b - a) := by ring
  have hmono : ∀ {s t : ℝ}, s ≤ t → ‖oscCurve t - oscCurve s‖ ≤ 8 * (t - s) := fun {s t} hst ↦ by
    by_cases ht1 : t ≤ 1
    · by_cases hs0 : s ≤ 0
      · have hs_lt : s < 1 := by linarith
        rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, oscCurve_nat le_rfl]
          simp only [oscCurve, hs_lt, ↓reduceIte, sub_self, norm_zero]
          linarith
        · simp only [oscCurve, hs_lt, ht1', ↓reduceIte, sub_self, norm_zero]
          linarith
      · push Not at hs0
        exact hunit 0 (by simpa using hs0.le) hst (by simpa using ht1)
    · push Not at ht1
      by_cases hs1 : s < 1
      · have hosc1 : oscCurve 1 = oscSeq 1 := by
          rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, oscCurve_nat le_rfl]
        have hs_val : oscCurve s = oscSeq 1 := by simp [oscCurve, hs1]
        calc ‖oscCurve t - oscCurve s‖ = ‖oscCurve t - oscCurve 1‖ := by rw [hs_val, hosc1]
          _ ≤ 8 * (t - 1) := hge1 le_rfl ht1.le
          _ ≤ 8 * (t - s) := by linarith
      · push Not at hs1
        exact hge1 hs1 hst
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [dist_eq_norm, Real.dist_eq]
  rcases le_total s t with hst | hts
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact_mod_cast hmono hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact_mod_cast hmono hts

/-- Counterexample equality map `H_err : ℝ → ℓ²(ℕ)` with `H_err⁻¹(0) = {0}` and `H_err'(0) = 0`. -/
noncomputable def H_err (x : ℝ) : Ell2 :=
  if x = 0 then 0 else ((1 / 2 : ℝ) * x ^ 2) • oscCurve (|Real.log (|x|)| + 1)

private lemma H_err_eq_zero_iff (x : ℝ) : H_err x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [H_err, hx]⟩
  by_contra hne
  simp only [H_err, hne, ↓reduceIte, smul_eq_zero] at hx
  rcases hx with hc | hosc
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hne) hc
  · exact oscCurve_ne_zero (by linarith [abs_nonneg (Real.log (|x|))]) hosc

private lemma norm_H_err_sub_le {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    ‖H_err u - H_err v‖ ≤ 12 * max |u| |v| * |u - v| := by
  have hpos_step : ∀ {a b : ℝ}, 0 < b → b ≤ a → a < 1 →
      ‖H_err a - H_err b‖ ≤ 12 * a * (a - b) := fun {a b} hb hab ha1 ↦ by
    have ha0 : a ≠ 0 := by linarith
    have hb0 : b ≠ 0 := hb.ne'
    simp only [H_err, ha0, hb0, ↓reduceIte, abs_of_pos (hb.trans_le hab), abs_of_pos hb]
    have hsplit : ((1 / 2 : ℝ) * a ^ 2) • oscCurve (|Real.log a| + 1) -
        ((1 / 2 : ℝ) * b ^ 2) • oscCurve (|Real.log b| + 1) =
        ((1 / 2 : ℝ) * (a ^ 2 - b ^ 2)) • oscCurve (|Real.log a| + 1) +
        ((1 / 2 : ℝ) * b ^ 2) • (oscCurve (|Real.log a| + 1) - oscCurve (|Real.log b| + 1)) := by
      match_scalars <;> ring
    rw [hsplit]
    have hlog_a : Real.log a ≤ 0 := Real.log_nonpos (hb.trans_le hab).le ha1.le
    have hlog_b : Real.log b ≤ 0 := Real.log_nonpos hb.le (hab.trans_lt ha1).le
    have hlog_diff : |(|Real.log a| + 1) - (|Real.log b| + 1)| = Real.log a - Real.log b := by
      rw [abs_of_nonpos hlog_a, abs_of_nonpos hlog_b,
        show -Real.log a + 1 - (-Real.log b + 1) = -(Real.log a - Real.log b) by ring,
        abs_neg, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hab))]
    have hlog_ub : Real.log a - Real.log b ≤ (a - b) / b := by
      rw [← Real.log_div ha0 hb0]
      exact (Real.log_le_sub_one_of_pos (div_pos (hb.trans_le hab) hb)).trans_eq
        (by field_simp [hb0])
    have hlip := lipschitzWith_oscCurve.dist_le_mul (|Real.log a| + 1) (|Real.log b| + 1)
    rw [dist_eq_norm, Real.dist_eq, hlog_diff] at hlip
    have h1 : ‖((1 / 2 : ℝ) * (a ^ 2 - b ^ 2)) • oscCurve (|Real.log a| + 1)‖ ≤
        4 * a * (a - b) := by
      rw [norm_smul, Real.norm_of_nonneg (by nlinarith)]
      calc (1 / 2 : ℝ) * (a ^ 2 - b ^ 2) * ‖oscCurve (|Real.log a| + 1)‖
          ≤ (1 / 2 : ℝ) * (a ^ 2 - b ^ 2) * 4 := by
            refine mul_le_mul_of_nonneg_left (norm_oscCurve_le_four _) (by nlinarith)
        _ ≤ 4 * a * (a - b) := by nlinarith
    have h2 :
        ‖((1 / 2 : ℝ) * b ^ 2) • (oscCurve (|Real.log a| + 1) - oscCurve (|Real.log b| + 1))‖ ≤
        4 * b * (a - b) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) * b ^ 2 * ‖oscCurve (|Real.log a| + 1) - oscCurve (|Real.log b| + 1)‖
          ≤ (1 / 2 : ℝ) * b ^ 2 * (8 * (Real.log a - Real.log b)) := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlip) (by positivity)
        _ ≤ (1 / 2 : ℝ) * b ^ 2 * (8 * ((a - b) / b)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_ub (by norm_num)) (by positivity)
        _ = 4 * b * (a - b) := by field_simp [hb0]; ring
    calc ‖((1 / 2 : ℝ) * (a ^ 2 - b ^ 2)) • oscCurve (|Real.log a| + 1) +
          ((1 / 2 : ℝ) * b ^ 2) • (oscCurve (|Real.log a| + 1) - oscCurve (|Real.log b| + 1))‖
        ≤ ‖((1 / 2 : ℝ) * (a ^ 2 - b ^ 2)) • oscCurve (|Real.log a| + 1)‖ +
          ‖((1 / 2 : ℝ) * b ^ 2) • (oscCurve (|Real.log a| + 1) - oscCurve (|Real.log b| + 1))‖ :=
          norm_add_le _ _
      _ ≤ 4 * a * (a - b) + 4 * b * (a - b) := add_le_add h1 h2
      _ ≤ 12 * a * (a - b) := by nlinarith
  have h_even : ∀ x : ℝ, H_err (-x) = H_err x := fun x ↦ by
    by_cases hx : x = 0
    · simp [H_err, hx]
    · simp [H_err, hx]
  have h_zero : ∀ x : ℝ, |x| < 1 → ‖H_err x‖ ≤ 2 * |x| ^ 2 := fun x _ ↦ by
    by_cases hx0 : x = 0
    · simp [H_err, hx0]
    · have hnn : 0 ≤ (1 / 2 : ℝ) * x ^ 2 := by positivity
      simp only [H_err, hx0, ↓reduceIte, norm_smul, Real.norm_of_nonneg hnn]
      calc (1 / 2 : ℝ) * x ^ 2 * ‖oscCurve (|Real.log (|x|)| + 1)‖
          ≤ (1 / 2 : ℝ) * x ^ 2 * 4 :=
            mul_le_mul_of_nonneg_left (norm_oscCurve_le_four _) hnn
        _ = 2 * |x| ^ 2 := by rw [sq_abs]; ring
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
    · rw [← h_even u, ← h_even v, norm_sub_rev]
      have hmax : max |u| |v| = max (-u) (-v) := by
        rw [abs_of_neg hu_neg, abs_of_neg hv_neg]
      have habs : |u - v| = |-v - -u| := congrArg abs (by ring)
      rw [hmax, habs]
      rcases le_total (-u) (-v) with huv | hvu
      · rw [max_eq_right huv, abs_of_nonneg (by linarith)]
        exact hpos_step (neg_pos.mpr hu_neg) huv (by linarith [abs_of_neg hv_neg])
      · rw [max_eq_left hvu, norm_sub_rev, abs_sub_comm (-v) (-u), abs_of_nonneg (by linarith)]
        exact hpos_step (neg_pos.mpr hv_neg) hvu (by linarith [abs_of_neg hu_neg])
    · have h1 := h_zero u hu
      rw [abs_of_neg hu_neg] at h1
      rw [show H_err 0 = 0 from by simp [H_err], sub_zero, sub_zero,
        abs_zero, abs_of_neg hu_neg, max_eq_left (neg_nonneg.mpr hu_neg.le)]
      have hsq : (-u) ^ 2 = (-u) * (-u) := sq (-u)
      nlinarith
    · have hu1 := h_zero u hu
      have hv1 := h_zero v hv
      calc ‖H_err u - H_err v‖ ≤ ‖H_err u‖ + ‖H_err v‖ := norm_sub_le _ _
        _ ≤ 2 * |u| ^ 2 + 2 * |v| ^ 2 := add_le_add hu1 hv1
        _ ≤ 12 * max |u| |v| * |u - v| := by
            rw [abs_of_neg hu_neg, abs_of_pos hv_pos, abs_of_neg (by linarith : u - v < 0)]
            nlinarith [le_max_left (-u) v, le_max_right (-u) v]
  · rw [show H_err 0 = 0 from by simp [H_err], zero_sub, norm_neg, zero_sub, abs_neg,
      abs_zero, max_eq_right (abs_nonneg v)]
    have h1 := h_zero v hv
    have hsq : |v| ^ 2 = |v| * |v| := sq |v|
    nlinarith [abs_nonneg v]
  · rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
    · have hu1 := h_zero u hu
      have hv1 := h_zero v hv
      calc ‖H_err u - H_err v‖ ≤ ‖H_err u‖ + ‖H_err v‖ := norm_sub_le _ _
        _ ≤ 2 * |u| ^ 2 + 2 * |v| ^ 2 := add_le_add hu1 hv1
        _ ≤ 12 * max |u| |v| * |u - v| := by
            rw [abs_of_pos hu_pos, abs_of_neg hv_neg, abs_of_pos (by linarith : 0 < u - v)]
            nlinarith [le_max_left u (-v), le_max_right u (-v)]
    · have h1 := h_zero u hu
      rw [abs_of_pos hu_pos] at h1
      rw [show H_err 0 = 0 from by simp [H_err], sub_zero, sub_zero,
        abs_zero, abs_of_pos hu_pos, max_eq_left hu_pos.le]
      have hsq : u ^ 2 = u * u := sq u
      nlinarith
    · rw [abs_of_pos hu_pos, abs_of_pos hv_pos]
      rcases le_total u v with huv | hvu
      · rw [max_eq_right huv, norm_sub_rev, abs_sub_comm u v, abs_of_nonneg (by linarith)]
        exact hpos_step hu_pos huv (by linarith [abs_of_pos hv_pos])
      · rw [max_eq_left hvu, abs_of_nonneg (by linarith)]
        exact hpos_step hv_pos hvu (by linarith [abs_of_pos hu_pos])

private lemma hasStrictFDerivAt_H_err : HasStrictFDerivAt H_err (0 : ℝ →L[ℝ] Ell2) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := min (1 / 2 : ℝ) (c / 13)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun ⟨u, v⟩ huv ↦ ?_⟩
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs,
    max_lt_iff] at huv
  have hu1 : |u| < 1 := huv.1.trans_le ((min_le_left _ _).trans (by norm_num))
  have hv1 : |v| < 1 := huv.2.trans_le ((min_le_left _ _).trans (by norm_num))
  have hmax : max |u| |v| ≤ c / 13 := max_le (huv.1.le.trans (min_le_right _ _))
    (huv.2.le.trans (min_le_right _ _))
  simp only [zero_apply, sub_zero, Real.norm_eq_abs]
  calc ‖H_err u - H_err v‖ ≤ 12 * max |u| |v| * |u - v| := norm_H_err_sub_le hu1 hv1
    _ ≤ 12 * (c / 13) * |u - v| := by gcongr
    _ ≤ c * |u - v| := by nlinarith [abs_nonneg (u - v)]

private lemma isClosed_secondOrderWeakDirDeriv_aux {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (H : X → Y) (x d : X) :
    IsClosed (secondOrderWeakDirDeriv H x d) := by
  rw [← isSeqClosed_iff_isClosed]
  intro yseq y hyseq htend_y
  have hex : ∀ n : ℕ, ∃ εn : ℝ, 0 < εn ∧ εn < 1 / ((n : ℝ) + 1) ∧
      ‖(2 / εn ^ 2) • (H (x + εn • d) - H x - εn • fderiv ℝ H x d) - yseq n‖ <
        1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨ε, hε_pos, hε0, hq⟩ := mem_secondOrderWeakDirDeriv_iff_exists_seq.mp (hyseq n)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
      (hε0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))).and
        ((tendsto_iff_norm_sub_tendsto_zero.mp hq).eventually
          (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
    exact ⟨ε N, hε_pos N, (hN N le_rfl).1, (hN N le_rfl).2⟩
  choose ε hε_pos hε_lt hq_lt using hex
  refine mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr
    ⟨ε, hε_pos, squeeze_zero (fun n ↦ (hε_pos n).le) (fun n ↦ (hε_lt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp htend_y) |> fun h ↦ by simpa using h)
  calc ‖(2 / (ε n) ^ 2) • (H (x + ε n • d) - H x - ε n • fderiv ℝ H x d) - y‖
      ≤ ‖(2 / (ε n) ^ 2) • (H (x + ε n • d) - H x - ε n • fderiv ℝ H x d) - yseq n‖ +
          ‖yseq n - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 / ((n : ℝ) + 1) + ‖yseq n - y‖ := add_le_add_left (hq_lt n).le _
    _ = ((n : ℝ) + 1)⁻¹ + ‖yseq n - y‖ := by rw [one_div]

private lemma mixVec_scale (qa qc qg : List ℕ) (r : ℕ) (hr : 0 < r) :
    mixVec ((List.replicate r qa).flatten) ((List.replicate r qc).flatten)
      ((List.replicate r qg).flatten) = mixVec qa qc qg := by
  have hflat1 : ((List.replicate r qa).flatten).length = r * qa.length := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hflat2 : ((List.replicate r qc).flatten).length = r * qc.length := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hflat3 : ((List.replicate r qg).flatten).length = r * qg.length := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hM_eq : ((List.replicate r qa).flatten).length + ((List.replicate r qc).flatten).length +
      ((List.replicate r qg).flatten).length =
      r * (qa.length + qc.length + qg.length) := by rw [hflat1, hflat2, hflat3]; ring
  unfold mixVec
  simp only [hM_eq, mul_eq_zero, hr.ne', false_or]
  split_ifs with hM0
  · rfl
  · have hsum1 : (((List.replicate r qa).flatten).map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum =
        (r : ℝ) • (qa.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum := by
      rw [List.map_flatten, List.sum_flatten, List.map_replicate]
      simp [Nat.cast_smul_eq_nsmul]
    have hsum2 : (((List.replicate r qc).flatten).map codeVec).sum =
        (r : ℝ) • (qc.map codeVec).sum := by
      rw [List.map_flatten, List.sum_flatten, List.map_replicate]
      simp [Nat.cast_smul_eq_nsmul]
    have hsum3 : (((List.replicate r qg).flatten).map fun s ↦ guardVec (Fin.ofNat 3 s)).sum =
        (r : ℝ) • (qg.map fun s ↦ guardVec (Fin.ofNat 3 s)).sum := by
      rw [List.map_flatten, List.sum_flatten, List.map_replicate]
      simp [Nat.cast_smul_eq_nsmul]
    rw [hsum1, hsum2, hsum3, ← smul_add, ← smul_add, Nat.cast_mul, smul_smul]
    congr 1
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hM_ne : ((qa.length + qc.length + qg.length : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
    field_simp [hr_ne, hM_ne]

private lemma mixVec_mem_secondOrderWeakDirDeriv_H_err (qa qc qg : List ℕ)
    (hpos : 0 < qa.length + qc.length + qg.length) :
    mixVec qa qc qg ∈ secondOrderWeakDirDeriv H_err 0 1 := by
  have hf0 : fderiv ℝ H_err 0 = 0 := hasStrictFDerivAt_H_err.hasFDerivAt.fderiv
  have hex_k : ∀ m : ℕ, ∃ k : ℕ, m + 1 ≤ k ∧
      ‖oscCurve (k : ℝ) - mixVec qa qc qg‖ ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
    let enc : ℕ → ℕ := fun t ↦
      let qa' := (List.replicate (t + 1) qa).flatten
      let qc' := (List.replicate (t + 1) qc).flatten
      let qg' := (List.replicate (t + 1) qg).flatten
      Encodable.encode (qa', qc', qg', qa'.length + qc'.length + qg'.length)
    have henc_inj : Function.Injective enc := by
      intro t₁ t₂ h
      have hdec := Encodable.encode_injective h
      have hlen4 := congrArg (fun p : List ℕ × List ℕ × List ℕ × ℕ ↦ p.2.2.2) hdec
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
        at hlen4
      have htot : (t₁ + 1) * (qa.length + qc.length + qg.length) =
          (t₂ + 1) * (qa.length + qc.length + qg.length) := by
        linarith
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hpos htot)
    have hnot_sub : ¬ ((Finset.range (m + 2)).image enc ⊆ Finset.range (m + 1)) := by
      intro hsub
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ henc_inj, Finset.card_range, Finset.card_range] at hcard
      omega
    obtain ⟨y, hy_img, hy_not⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy_img
    have hj_not : m + 1 ≤ enc t := by
      rw [Finset.mem_range] at hy_not
      omega
    have hbound :
        ‖oscCurve ((4 * (enc t) + 3 : ℕ) : ℝ) - mixVec qa qc qg‖ ≤ 1 / ((m : ℝ) + 1) := by
      set j := enc t
      have havg_j : rationalCubePoint j = mixVec qa qc qg := by
        dsimp only [rationalCubePoint]
        have hdec_j : Encodable.decode (α := List ℕ × List ℕ × List ℕ × ℕ) j =
            some ((List.replicate (t + 1) qa).flatten, (List.replicate (t + 1) qc).flatten,
              (List.replicate (t + 1) qg).flatten,
              ((List.replicate (t + 1) qa).flatten).length +
                ((List.replicate (t + 1) qc).flatten).length +
                ((List.replicate (t + 1) qg).flatten).length) :=
          Encodable.encodek _
        simp only [hdec_j, Option.getD_some]
        have hle_j : ((List.replicate (t + 1) qa).flatten).length +
            ((List.replicate (t + 1) qc).flatten).length +
            ((List.replicate (t + 1) qg).flatten).length ≤ j := by
          change _ ≤ Nat.pair (Encodable.encode (List.replicate (t + 1) qa).flatten)
            (Nat.pair (Encodable.encode (List.replicate (t + 1) qc).flatten)
              (Nat.pair (Encodable.encode (List.replicate (t + 1) qg).flatten) _))
          exact (Nat.right_le_pair _ _).trans
            ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))
        simp only [hle_j.trans (Nat.le_succ j), ↓reduceIte]
        exact mixVec_scale qa qc qg (t + 1) (by omega)
      clear_value j
      rw [oscCurve_nat (by omega), oscSeq_mod3, havg_j, add_sub_cancel_right]
      set b6 : Ell2 := lp.single 2 6 ((1 / 2 : ℝ) ^ (j + 2))
      set b7 : Ell2 := lp.single 2 7 ((1 / 2 : ℝ) ^ (j + 2))
      have hb6 : ‖b6‖ = (1 / 2 : ℝ) ^ (j + 2) := by
        dsimp only [b6]
        rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hb7 : ‖b7‖ = (1 / 2 : ℝ) ^ (j + 2) := by
        dsimp only [b7]
        rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc ‖b6 + b7‖ ≤ ‖b6‖ + ‖b7‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) ^ (j + 2) + (1 / 2 : ℝ) ^ (j + 2) := by rw [hb6, hb7]
        _ = (1 / 2 : ℝ) ^ (j + 1) := by ring
        _ ≤ 1 / ((j : ℝ) + 1) := by
            rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
            exact_mod_cast (Nat.lt_two_pow_self (n := j + 1)).le
        _ ≤ 1 / ((m : ℝ) + 1) := by
            have hj_real : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj_not
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨4 * (enc t) + 3, by omega, hbound⟩
  choose k hk_ge hk_bound using hex_k
  let ε : ℕ → ℝ := fun m ↦ Real.exp (-(((k m : ℝ) - 1)))
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ Real.exp_pos _
  have hε_le : ∀ m, ε m ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hk_real : (m : ℝ) + 1 ≤ (k m : ℝ) := by exact_mod_cast hk_ge m
    have hexp : Real.exp (-((k m : ℝ) - 1)) ≤ Real.exp (-(m : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlin : (m : ℝ) + 1 ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    calc Real.exp (-((k m : ℝ) - 1)) ≤ Real.exp (-(m : ℝ)) := hexp
      _ = (Real.exp (m : ℝ))⁻¹ := Real.exp_neg _
      _ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hlin
      _ = 1 / ((m : ℝ) + 1) := (one_div _).symm
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (hε_pos m).le) hε_le tendsto_one_div_add_atTop_nhds_zero_nat
  refine mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr ⟨ε, hε_pos, hε0, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  have hεm_ne : ε m ≠ 0 := (hε_pos m).ne'
  have hlog_eq : |Real.log (|ε m|)| + 1 = (k m : ℝ) := by
    rw [abs_of_pos (hε_pos m), Real.log_exp, abs_of_nonpos (by
      have hk1 : (1 : ℝ) ≤ (k m : ℝ) := by have := hk_ge m; exact_mod_cast (by omega : 1 ≤ k m)
      linarith)]
    ring
  rw [hf0]
  simp only [zero_add, smul_eq_mul, mul_one, H_err, hεm_ne, ↓reduceIte, sub_zero,
    zero_apply, hlog_eq, smul_zero]
  rw [smul_smul]
  have hcoef : (2 / (ε m) ^ 2) * ((1 / 2 : ℝ) * (ε m) ^ 2) = 1 := by field_simp [hεm_ne]
  rw [hcoef, one_smul]
  exact hk_bound m

private lemma convex_combo_mem_secondOrderWeakDirDeriv_H_err {ι : Type*} (s : Finset ι)
    (wa : Fin 12 → ℝ) (hwa : ∀ k : Fin 12, 0 ≤ wa k)
    (wg : Fin 3 → ℝ) (hwg : ∀ r : Fin 3, 0 ≤ wg r)
    (c : ι → ℕ) (wc : ι → ℝ) (hwc : ∀ i ∈ s, 0 ≤ wc i)
    (hsum : (∑ k : Fin 12, wa k) + (∑ r : Fin 3, wg r) + (∑ i ∈ s, wc i) = 1) :
    ((∑ k : Fin 12, wa k • basisAnchor k) + (∑ r : Fin 3, wg r • guardVec r) +
      (∑ i ∈ s, wc i • codeVec (c i))) ∈
      secondOrderWeakDirDeriv H_err 0 1 := by
  let fseq : ℕ → Ell2 := fun N : ℕ ↦
    let m : ℕ := N + s.card + 16
    let qa : List ℕ := (Finset.univ : Finset (Fin 12)).toList.flatMap fun k ↦
      List.replicate (⌊(m : ℝ) * wa k⌋₊ + 1) k.1
    let qc : List ℕ := s.toList.flatMap fun i ↦
      List.replicate (⌊(m : ℝ) * wc i⌋₊ + 1) (c i)
    let qg : List ℕ := (Finset.univ : Finset (Fin 3)).toList.flatMap fun r ↦
      List.replicate (⌊(m : ℝ) * wg r⌋₊ + 1) r.1
    mixVec qa qc qg
  refine (isClosed_secondOrderWeakDirDeriv_aux H_err 0 1).mem_of_tendsto (f := fseq)
    (b := (atTop : Filter ℕ)) ?_ ?_
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend_bound :
        Tendsto (fun N : ℕ ↦ (3 * ((s.card + 16 : ℕ) : ℝ)) / ((N + (s.card + 16) : ℕ) : ℝ))
          atTop (𝓝 0) := by
      have hden : Tendsto (fun N : ℕ ↦ ((N + (s.card + 16) : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (s.card + 16))
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 3 * ((s.card + 16 : ℕ) : ℝ))).mul
        hden.inv_tendsto_atTop
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htend_bound
    let m : ℕ := N + s.card + 16
    let q_a : Fin 12 → ℕ := fun k ↦ ⌊(m : ℝ) * wa k⌋₊ + 1
    let q_c : ι → ℕ := fun i ↦ ⌊(m : ℝ) * wc i⌋₊ + 1
    let q_g : Fin 3 → ℕ := fun r ↦ ⌊(m : ℝ) * wg r⌋₊ + 1
    let qa : List ℕ := (Finset.univ : Finset (Fin 12)).toList.flatMap fun k ↦
      List.replicate (q_a k) k.1
    let qc : List ℕ := s.toList.flatMap fun i ↦ List.replicate (q_c i) (c i)
    let qg : List ℕ := (Finset.univ : Finset (Fin 3)).toList.flatMap fun r ↦
      List.replicate (q_g r) r.1
    let M : ℕ := qa.length + qc.length + qg.length
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hqa_len : qa.length = ∑ k : Fin 12, q_a k := by
      dsimp [qa]; rw [List.length_flatMap]
      have hrep : ∀ k ∈ (Finset.univ : Finset (Fin 12)).toList,
          (List.replicate (q_a k) k.1).length = q_a k := fun k _ ↦ List.length_replicate
      rw [List.map_congr_left hrep]; simp
    have hqc_len : qc.length = ∑ i ∈ s, q_c i := by
      dsimp [qc]; rw [List.length_flatMap]
      have hrep : ∀ i ∈ s.toList, (List.replicate (q_c i) (c i)).length = q_c i :=
        fun i _ ↦ List.length_replicate
      rw [List.map_congr_left hrep]; simp
    have hqg_len : qg.length = ∑ r : Fin 3, q_g r := by
      dsimp [qg]; rw [List.length_flatMap]
      have hrep : ∀ r ∈ (Finset.univ : Finset (Fin 3)).toList,
          (List.replicate (q_g r) r.1).length = q_g r := fun r _ ↦ List.length_replicate
      rw [List.map_congr_left hrep]; simp
    have hM_ne : M ≠ 0 := by
      dsimp [M]; rw [hqa_len]
      have hpos12 : 0 < ∑ k : Fin 12, q_a k :=
        Finset.sum_pos (fun k _ ↦ Nat.succ_pos _) Finset.univ_nonempty
      omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM_ne)
    have hsum_flat_ι : ∀ (l : List ι) (f : ι → List Ell2),
        (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
    have hsum_flat_0 : ∀ {α : Type} (l : List α) (f : α → List Ell2),
        (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
      intro α l f
      induction l with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
    have hqa_sum : (qa.map fun k ↦ basisAnchor (Fin.ofNat 12 k)).sum =
        ∑ k : Fin 12, (q_a k : ℝ) • basisAnchor k := by
      dsimp [qa]
      rw [List.map_flatMap, hsum_flat_0 Finset.univ.toList]
      have hrep : ∀ k ∈ (Finset.univ : Finset (Fin 12)).toList,
          ((List.replicate (q_a k) k.1).map fun j ↦ basisAnchor (Fin.ofNat 12 j)).sum =
            (q_a k : ℝ) • basisAnchor k := fun k _ ↦ by
        rw [List.map_replicate, List.sum_replicate, Nat.cast_smul_eq_nsmul]
        simp
      have hcongr : Finset.univ.toList.map
          (fun x ↦ ((List.replicate (q_a x) x.1).map fun j ↦ basisAnchor (Fin.ofNat 12 j)).sum) =
          Finset.univ.toList.map (fun k : Fin 12 ↦ (q_a k : ℝ) • basisAnchor k) :=
        List.map_congr_left hrep
      erw [hcongr]; simp
    have hqc_sum : (qc.map codeVec).sum = ∑ i ∈ s, (q_c i : ℝ) • codeVec (c i) := by
      dsimp [qc]
      rw [List.map_flatMap, hsum_flat_ι s.toList]
      have hrep : ∀ i ∈ s.toList, ((List.replicate (q_c i) (c i)).map codeVec).sum =
          (q_c i : ℝ) • codeVec (c i) := fun i _ ↦ by
        rw [List.map_replicate, List.sum_replicate, Nat.cast_smul_eq_nsmul]
      rw [List.map_congr_left hrep]; simp
    have hqg_sum : (qg.map fun r ↦ guardVec (Fin.ofNat 3 r)).sum =
        ∑ r : Fin 3, (q_g r : ℝ) • guardVec r := by
      dsimp [qg]
      rw [List.map_flatMap, hsum_flat_0 Finset.univ.toList]
      have hrep : ∀ r ∈ (Finset.univ : Finset (Fin 3)).toList,
          ((List.replicate (q_g r) r.1).map fun j ↦ guardVec (Fin.ofNat 3 j)).sum =
            (q_g r : ℝ) • guardVec r := fun r _ ↦ by
        rw [List.map_replicate, List.sum_replicate, Nat.cast_smul_eq_nsmul]
        simp
      have hcongr : Finset.univ.toList.map
          (fun x ↦ ((List.replicate (q_g x) x.1).map fun j ↦ guardVec (Fin.ofNat 3 j)).sum) =
          Finset.univ.toList.map (fun r : Fin 3 ↦ (q_g r : ℝ) • guardVec r) :=
        List.map_congr_left hrep
      erw [hcongr]; simp
    have hM_ge_m : (m : ℝ) ≤ (M : ℝ) := by
      have hlo_a : (m : ℝ) * ∑ k : Fin 12, wa k ≤ ∑ k : Fin 12, (q_a k : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        dsimp [q_a]; push_cast; exact (Nat.lt_floor_add_one _).le
      have hlo_g : (m : ℝ) * ∑ r : Fin 3, wg r ≤ ∑ r : Fin 3, (q_g r : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
        dsimp [q_g]; push_cast; exact (Nat.lt_floor_add_one _).le
      have hlo_c : (m : ℝ) * ∑ i ∈ s, wc i ≤ ∑ i ∈ s, (q_c i : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp [q_c]; push_cast; exact (Nat.lt_floor_add_one _).le
      have hM_cast : (M : ℝ) = (∑ k : Fin 12, (q_a k : ℝ)) + (∑ r : Fin 3, (q_g r : ℝ)) +
          (∑ i ∈ s, (q_c i : ℝ)) := by
        dsimp [M]; rw [hqa_len, hqg_len, hqc_len]; push_cast; ring
      have hm_split : (m : ℝ) = (m : ℝ) * (∑ k : Fin 12, wa k) +
          (m : ℝ) * (∑ r : Fin 3, wg r) + (m : ℝ) * (∑ i ∈ s, wc i) := by
        have := congrArg (fun t : ℝ ↦ (m : ℝ) * t) hsum
        linarith
      linarith
    have hM_le : (M : ℝ) ≤ (m : ℝ) + ((s.card + 15 : ℕ) : ℝ) := by
      have hhi_a : ∑ k : Fin 12, (q_a k : ℝ) ≤ (m : ℝ) * (∑ k : Fin 12, wa k) + 12 := by
        rw [Finset.mul_sum]
        calc ∑ k : Fin 12, (q_a k : ℝ)
            ≤ ∑ k : Fin 12, ((m : ℝ) * wa k + 1) := Finset.sum_le_sum fun k _ ↦ by
              dsimp [q_a]; push_cast; linarith [Nat.floor_le (mul_nonneg hm_pos.le (hwa k))]
          _ = (∑ k : Fin 12, (m : ℝ) * wa k) + 12 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              norm_num
      have hhi_g : ∑ r : Fin 3, (q_g r : ℝ) ≤ (m : ℝ) * (∑ r : Fin 3, wg r) + 3 := by
        rw [Finset.mul_sum]
        calc ∑ r : Fin 3, (q_g r : ℝ)
            ≤ ∑ r : Fin 3, ((m : ℝ) * wg r + 1) := Finset.sum_le_sum fun r _ ↦ by
              dsimp [q_g]; push_cast; linarith [Nat.floor_le (mul_nonneg hm_pos.le (hwg r))]
          _ = (∑ r : Fin 3, (m : ℝ) * wg r) + 3 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              norm_num
      have hhi_c : ∑ i ∈ s, (q_c i : ℝ) ≤ (m : ℝ) * (∑ i ∈ s, wc i) + (s.card : ℝ) := by
        rw [Finset.mul_sum]
        calc ∑ i ∈ s, (q_c i : ℝ)
            ≤ ∑ i ∈ s, ((m : ℝ) * wc i + 1) := Finset.sum_le_sum fun i hi ↦ by
              dsimp [q_c]; push_cast; linarith [Nat.floor_le (mul_nonneg hm_pos.le (hwc i hi))]
          _ = (∑ i ∈ s, (m : ℝ) * wc i) + (s.card : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hM_cast : (M : ℝ) = (∑ k : Fin 12, (q_a k : ℝ)) + (∑ r : Fin 3, (q_g r : ℝ)) +
          (∑ i ∈ s, (q_c i : ℝ)) := by
        dsimp [M]; rw [hqa_len, hqg_len, hqc_len]; push_cast; ring
      have hm_split : (m : ℝ) = (m : ℝ) * (∑ k : Fin 12, wa k) +
          (m : ℝ) * (∑ r : Fin 3, wg r) + (m : ℝ) * (∑ i ∈ s, wc i) := by
        have := congrArg (fun t : ℝ ↦ (m : ℝ) * t) hsum
        linarith
      push_cast; linarith
    have hcoeff : ∀ (q : ℕ) (w : ℝ), 0 ≤ w → (m : ℝ) * w ≤ (q : ℝ) → (q : ℝ) ≤ (m : ℝ) * w + 1 →
        |(1 / (M : ℝ)) * (q : ℝ) - w| ≤ w * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ) :=
      fun q w hw hlo hhi ↦ by
        rw [abs_le]; constructor
        · rw [le_sub_iff_add_le, one_div_mul_eq_div, le_div_iff₀ hM_pos]
          have hnn : 0 ≤ w * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by positivity
          have h1a : w * (M : ℝ) ≤ w * ((m : ℝ) + ((s.card + 15 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hM_le hw
          have h1b : (w * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ)) * (m : ℝ) ≤
              (w * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ)) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_ge_m hnn
          have h2 : (w * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ)) * (m : ℝ) =
              w * ((s.card + 15 : ℕ) : ℝ) + 1 := by field_simp [hm_pos.ne']
          have h3 : (-(w * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ)) + w) * (M : ℝ) =
              w * (M : ℝ) - (w * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ)) * (M : ℝ) := by
            ring
          linarith
        · rw [sub_le_iff_le_add, one_div_mul_eq_div, div_le_iff₀ hM_pos]
          have hnn : 0 ≤ w + (w * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ)) := by positivity
          have h1 : (w + (w * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ))) * (m : ℝ) ≤
              (w + (w * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ))) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_ge_m hnn
          have h2 : (w + (w * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ))) * (m : ℝ) =
              (m : ℝ) * w + w * ((s.card + 15 : ℕ) : ℝ) + 1 := by field_simp [hm_pos.ne']; ring
          have h3 : 0 ≤ w * ((s.card + 15 : ℕ) : ℝ) := mul_nonneg hw (Nat.cast_nonneg _)
          linarith
    have hmix_eq : mixVec qa qc qg =
        (1 / (M : ℝ)) •
          ((∑ k : Fin 12, (q_a k : ℝ) • basisAnchor k) + (∑ i ∈ s, (q_c i : ℝ) • codeVec (c i)) +
            (∑ r : Fin 3, (q_g r : ℝ) • guardVec r)) := by
      dsimp only [mixVec]
      change (if M = 0 then basisAnchor 0 else _) = _
      rw [ite_eq_right fun h ↦ absurd h hM_ne, hqa_sum, hqc_sum, hqg_sum]
    have hsplit : (1 / (M : ℝ)) •
          ((∑ k : Fin 12, (q_a k : ℝ) • basisAnchor k) + (∑ i ∈ s, (q_c i : ℝ) • codeVec (c i)) +
            (∑ r : Fin 3, (q_g r : ℝ) • guardVec r)) -
        ((∑ k : Fin 12, wa k • basisAnchor k) + (∑ r : Fin 3, wg r • guardVec r) +
          (∑ i ∈ s, wc i • codeVec (c i))) =
        (∑ k : Fin 12, ((1 / (M : ℝ)) * (q_a k : ℝ) - wa k) • basisAnchor k) +
        (∑ r : Fin 3, ((1 / (M : ℝ)) * (q_g r : ℝ) - wg r) • guardVec r) +
        (∑ i ∈ s, ((1 / (M : ℝ)) * (q_c i : ℝ) - wc i) • codeVec (c i)) := by
      simp only [smul_add, Finset.smul_sum, smul_smul, sub_smul, Finset.sum_sub_distrib]
      abel
    change ‖mixVec qa qc qg -
        ((∑ k : Fin 12, wa k • basisAnchor k) + (∑ r : Fin 3, wg r • guardVec r) +
          (∑ i ∈ s, wc i • codeVec (c i)))‖ ≤
        (3 * ((s.card + 16 : ℕ) : ℝ)) / ((N + (s.card + 16) : ℕ) : ℝ)
    rw [hmix_eq, hsplit]
    have hsum_a : ‖∑ k : Fin 12, ((1 / (M : ℝ)) * (q_a k : ℝ) - wa k) • basisAnchor k‖ ≤
        (∑ k : Fin 12, wa k) * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 12 * (1 / (m : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k : Fin 12, ‖((1 / (M : ℝ)) * (q_a k : ℝ) - wa k) • basisAnchor k‖
          ≤ ∑ k : Fin 12, (wa k * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              refine (mul_le_mul_of_nonneg_left (norm_basisAnchor_le_one k) (abs_nonneg _)).trans ?_
              rw [mul_one]
              have hlo : (m : ℝ) * wa k ≤ (q_a k : ℝ) := by
                dsimp [q_a]; push_cast; exact (Nat.lt_floor_add_one _).le
              have hhi : (q_a k : ℝ) ≤ (m : ℝ) * wa k + 1 := by
                dsimp [q_a]; push_cast; linarith [Nat.floor_le (mul_nonneg hm_pos.le (hwa k))]
              exact hcoeff (q_a k) (wa k) (hwa k) hlo hhi
        _ = (∑ k : Fin 12, wa k) * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 12 * (1 / (m : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
    have hsum_g : ‖∑ r : Fin 3, ((1 / (M : ℝ)) * (q_g r : ℝ) - wg r) • guardVec r‖ ≤
        2 * ((∑ r : Fin 3, wg r) * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ)) + 6 * (1 / (m : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r : Fin 3, ‖((1 / (M : ℝ)) * (q_g r : ℝ) - wg r) • guardVec r‖
          ≤ ∑ r : Fin 3, 2 * (wg r * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ)) :=
            Finset.sum_le_sum fun r _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, mul_comm]
              refine mul_le_mul (norm_guardVec_le_two r) ?_ (abs_nonneg _) (by norm_num)
              have hlo : (m : ℝ) * wg r ≤ (q_g r : ℝ) := by
                dsimp [q_g]; push_cast; exact (Nat.lt_floor_add_one _).le
              have hhi : (q_g r : ℝ) ≤ (m : ℝ) * wg r + 1 := by
                dsimp [q_g]; push_cast; linarith [Nat.floor_le (mul_nonneg hm_pos.le (hwg r))]
              exact hcoeff (q_g r) (wg r) (hwg r) hlo hhi
        _ = 2 * ((∑ r : Fin 3, wg r) * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ)) + 6 * (1 / (m : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hsum_c : ‖∑ i ∈ s, ((1 / (M : ℝ)) * (q_c i : ℝ) - wc i) • codeVec (c i)‖ ≤
        (∑ i ∈ s, wc i) * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + (s.card : ℝ) * (1 / (m : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ s, ‖((1 / (M : ℝ)) * (q_c i : ℝ) - wc i) • codeVec (c i)‖
          ≤ ∑ i ∈ s, (wc i * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ)) :=
            Finset.sum_le_sum fun i hi ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              refine (mul_le_mul_of_nonneg_left (norm_codeVec_le_one (c i)) (abs_nonneg _)).trans ?_
              rw [mul_one]
              have hlo : (m : ℝ) * wc i ≤ (q_c i : ℝ) := by
                dsimp [q_c]; push_cast; exact (Nat.lt_floor_add_one _).le
              have hhi : (q_c i : ℝ) ≤ (m : ℝ) * wc i + 1 := by
                dsimp [q_c]; push_cast; linarith [Nat.floor_le (mul_nonneg hm_pos.le (hwc i hi))]
              exact hcoeff (q_c i) (wc i) (hwc i hi) hlo hhi
        _ = (∑ i ∈ s, wc i) * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + (s.card : ℝ) * (1 / (m : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
              Finset.sum_const, nsmul_eq_mul]
    calc ‖(∑ k : Fin 12, ((1 / (M : ℝ)) * (q_a k : ℝ) - wa k) • basisAnchor k) +
            (∑ r : Fin 3, ((1 / (M : ℝ)) * (q_g r : ℝ) - wg r) • guardVec r) +
            (∑ i ∈ s, ((1 / (M : ℝ)) * (q_c i : ℝ) - wc i) • codeVec (c i))‖
        ≤ ‖(∑ k : Fin 12, ((1 / (M : ℝ)) * (q_a k : ℝ) - wa k) • basisAnchor k) +
              (∑ r : Fin 3, ((1 / (M : ℝ)) * (q_g r : ℝ) - wg r) • guardVec r)‖ +
            ‖∑ i ∈ s, ((1 / (M : ℝ)) * (q_c i : ℝ) - wc i) • codeVec (c i)‖ := norm_add_le _ _
      _ ≤ ‖∑ k : Fin 12, ((1 / (M : ℝ)) * (q_a k : ℝ) - wa k) • basisAnchor k‖ +
            ‖∑ r : Fin 3, ((1 / (M : ℝ)) * (q_g r : ℝ) - wg r) • guardVec r‖ +
            ‖∑ i ∈ s, ((1 / (M : ℝ)) * (q_c i : ℝ) - wc i) • codeVec (c i)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((∑ k : Fin 12, wa k) * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + 12 * (1 / (m : ℝ))) +
            (2 * ((∑ r : Fin 3, wg r) * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ)) + 6 * (1 / (m : ℝ))) +
            ((∑ i ∈ s, wc i) * ((s.card + 15 : ℕ) : ℝ) / (m : ℝ) + (s.card : ℝ) * (1 / (m : ℝ))) :=
          add_le_add (add_le_add hsum_a hsum_g) hsum_c
      _ = (((∑ k : Fin 12, wa k) + 2 * (∑ r : Fin 3, wg r) + (∑ i ∈ s, wc i)) *
            ((s.card + 15 : ℕ) : ℝ) + ((s.card + 18 : ℕ) : ℝ)) / (m : ℝ) := by push_cast; ring
      _ ≤ (2 * ((s.card + 15 : ℕ) : ℝ) + ((s.card + 18 : ℕ) : ℝ)) / (m : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hm_pos.le
          have hwa_nn : 0 ≤ ∑ k : Fin 12, wa k := Finset.sum_nonneg fun k _ ↦ hwa k
          have hwc_nn : 0 ≤ ∑ i ∈ s, wc i := Finset.sum_nonneg fun i hi ↦ hwc i hi
          have h2 : (∑ k : Fin 12, wa k) + 2 * (∑ r : Fin 3, wg r) + (∑ i ∈ s, wc i) ≤ 2 := by
            linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) (s.card + 15)]
      _ ≤ (3 * ((s.card + 16 : ℕ) : ℝ)) / ((N + (s.card + 16) : ℕ) : ℝ) := by
          have hm_eq : (m : ℝ) = ((N + (s.card + 16) : ℕ) : ℝ) := by dsimp [m]; push_cast; ring
          rw [← hm_eq]
          refine div_le_div_of_nonneg_right ?_ hm_pos.le
          push_cast; linarith
  · refine Eventually.of_forall fun N ↦ mixVec_mem_secondOrderWeakDirDeriv_H_err _ _ _ ?_
    rw [List.length_flatMap]
    have hpos12 : 0 < ((Finset.univ : Finset (Fin 12)).toList.map fun k ↦
        (List.replicate (⌊((N + s.card + 16 : ℕ) : ℝ) * wa k⌋₊ + 1) k.1).length).sum := by
      have hrep : ∀ k ∈ (Finset.univ : Finset (Fin 12)).toList,
          (List.replicate (⌊((N + s.card + 16 : ℕ) : ℝ) * wa k⌋₊ + 1) k.1).length =
            ⌊((N + s.card + 16 : ℕ) : ℝ) * wa k⌋₊ + 1 := fun _ _ ↦ List.length_replicate
      rw [List.map_congr_left hrep]
      simp only [Nat.cast_add, Nat.cast_ofNat, Finset.sum_map_toList, gt_iff_lt]
      exact Finset.sum_pos (fun _ _ ↦ Nat.succ_pos _) Finset.univ_nonempty
    omega

private lemma strongDual_ell2_eq_zero (yStar : StrongDual ℝ Ell2)
    (h : ∀ k : ℕ, yStar (lp.single 2 k 1) = 0) : yStar = 0 := by
  ext y
  have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      y n • (lp.single (2 : ℝ≥0∞) n (1 : ℝ) : Ell2)) atTop (𝓝 y) := by
    have hhas := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) y
    have hsingle : ∀ n : ℕ, (lp.single (2 : ℝ≥0∞) n (y n) : Ell2) =
        y n • (lp.single (2 : ℝ≥0∞) n (1 : ℝ) : Ell2) := by
      intro n; rw [← lp.single_smul, smul_eq_mul, mul_one]
    simpa only [hsingle] using hhas.tendsto_sum_nat
  have heval : Tendsto (fun N : ℕ ↦ yStar (∑ n ∈ Finset.range N,
      y n • (lp.single (2 : ℝ≥0∞) n (1 : ℝ) : Ell2))) atTop (𝓝 (yStar y)) :=
    (yStar.continuous.tendsto y).comp hlim
  have hzero_seq : (fun N : ℕ ↦ yStar (∑ n ∈ Finset.range N,
      y n • (lp.single (2 : ℝ≥0∞) n (1 : ℝ) : Ell2))) = fun _ ↦ (0 : ℝ) := by
    ext N; rw [map_sum]; exact Finset.sum_eq_zero fun n _ ↦ by
      rw [map_smul, h n, smul_zero]
  rw [hzero_seq] at heval
  exact tendsto_nhds_unique heval tendsto_const_nhds

/-- **Counterexample to Theorem 3.4** (`main.tex`, Case 2 at `lines 676–678`) when
`fderiv ℝ H xHat` is not surjective and `K ⊆ secondOrderWeakDirDeriv H xHat d` has more than one
point: all standing and local hypotheses of Theorem 3.4 hold on `(X, Y) = (ℝ, lp (fun _ ↦ ℝ) 2)`
at `xHat = 0`, `d = 1`, `f₁(x) = -x`, `Q = Set.univ`, and `K = K_err`, yet no nonzero multiplier
`(μ, xStar, yStar)` satisfies conditions `(i)–(iii)`. -/
theorem main_result_nonsurjective_counterexample :
    let X := ℝ
    let Y := Ell2
    let f : Fin 1 → X → ℝ := fun _ x ↦ -x
    let xHat : X := 0
    let d : X := 1
    let genSet : Set Y := Set.range basisAnchor ∪ Set.range guardVec ∪ Set.range codeVec
    let K_err : Set Y := convexHull ℝ genSet
    IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1) ∧
      Convex ℝ (Set.univ : Set X) ∧
      (interior (Set.univ : Set X)).Nonempty ∧
      (∀ j : Fin 1, IsGateauxC11On Set.univ (f j)) ∧
      Multiobjective.IsWeaklyEfficient
        (constrainedFeasibleSet Set.univ (fun x : X ↦ x) Set.univ H_err)
        (fun x j ↦ f j x) xHat ∧
      HasStrictFDerivAt H_err (fderiv ℝ H_err xHat) xHat ∧
      IsClosed (Set.range (fderiv ℝ H_err xHat)) ∧
      d ∈ criticalDirections f H_err (fun x : X ↦ x) Set.univ xHat ∧
      Convex ℝ K_err ∧
      K_err ⊆ secondOrderWeakDirDeriv H_err xHat d ∧
      ¬ ∃ (μ : Fin 1 → ℝ) (xStar : StrongDual ℝ X) (yStar : StrongDual ℝ Y),
        (∀ j, 0 ≤ μ j) ∧
        (μ ≠ 0 ∨ xStar ≠ 0 ∨ yStar ≠ 0) ∧
        xStar ∈ dualNormalCone (Set.univ : Set X) xHat ∧
        xStar d = 0 ∧
        (∑ j : Fin 1, μ j • gateauxDeriv ℝ (f j) xHat) +
          adjointCLM (fderiv ℝ H_err xHat) yStar + xStar = 0 ∧
        supportFun (evalPairing Y) K_err (-yStar) +
          (2 : EReal) * supportFun (evalPairing X) (secondOrderInteriorSet Set.univ xHat d) xStar ≤
          ((∑ j : Fin 1, μ j *
            sSup ((fun L : X →L[ℝ] ℝ ↦ L d) ''
              clarkeSecondOrderSubdiff (f j) xHat d) : ℝ) : EReal) := by
  dsimp only
  set X := ℝ
  set Y := Ell2
  set f : Fin 1 → X → ℝ := fun _ x ↦ -x
  set xHat : X := 0
  set d : X := 1
  set genSet : Set Y := Set.range basisAnchor ∪ Set.range guardVec ∪ Set.range codeVec
  set K_err : Set Y := convexHull ℝ genSet
  have hf_strict : ∀ x : X, HasStrictFDerivAt (fun z : X ↦ -z) (-ContinuousLinearMap.id ℝ ℝ) x :=
    fun _ ↦ (-ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt
  have hf_gateaux : ∀ x : X,
      HasGateauxDerivAt (fun z : X ↦ -z) (-ContinuousLinearMap.id ℝ ℝ) x := fun x v ↦ by
    have hid : HasDerivAt (fun t : ℝ ↦ x + t * v) v 0 := by
      simpa using ((hasDerivAt_id 0).mul_const v).const_add x
    have hneg : HasDerivAt (fun t : ℝ ↦ -(x + t * v)) (-v) 0 := hid.neg
    change HasDerivAt (fun t : ℝ ↦ -(x + t • v)) (-(ContinuousLinearMap.id ℝ ℝ) v) 0
    simpa [smul_eq_mul] using hneg
  have hf_c11 : ∀ j : Fin 1, IsGateauxC11On Set.univ (f j) := fun _ ↦ by
    refine ⟨fun x _ ↦ ⟨-ContinuousLinearMap.id ℝ ℝ, hf_gateaux x⟩,
      fun x _ ↦ ⟨0, Set.univ, univ_mem, LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ ?_⟩⟩
    have ha : gateauxDeriv ℝ (fun z : X ↦ -z) a = -ContinuousLinearMap.id ℝ ℝ :=
      (hf_gateaux a).gateauxDeriv
    have hb : gateauxDeriv ℝ (fun z : X ↦ -z) b = -ContinuousLinearMap.id ℝ ℝ :=
      (hf_gateaux b).gateauxDeriv
    simp [f, ha, hb]
  have hH_fderiv : fderiv ℝ H_err xHat = 0 := hasStrictFDerivAt_H_err.hasFDerivAt.fderiv
  have hK_sub : K_err ⊆ secondOrderWeakDirDeriv H_err xHat d := by
    classical
    intro y hy
    rcases (mem_convexHull_iff_exists_fintype (R := ℝ)).mp hy with
      ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
    let isAnc : ι → Prop := fun i ↦ z i ∈ Set.range basisAnchor
    let isGrd : ι → Prop := fun i ↦ ¬ isAnc i ∧ z i ∈ Set.range guardVec
    let isCod : ι → Prop := fun i ↦ ¬ isAnc i ∧ z i ∉ Set.range guardVec
    let sAnc : Finset ι := Finset.univ.filter isAnc
    let sGrd : Finset ι := Finset.univ.filter isGrd
    let sCod : Finset ι := Finset.univ.filter isCod
    have hanc_ex : ∀ i : ι, ∃ k : Fin 12, isAnc i → z i = basisAnchor k := fun i ↦ by
      by_cases h : isAnc i
      · obtain ⟨k, hk⟩ := h; exact ⟨k, fun _ ↦ hk.symm⟩
      · exact ⟨0, fun h' ↦ absurd h' h⟩
    have hgrd_ex : ∀ i : ι, ∃ r : Fin 3, isGrd i → z i = guardVec r := fun i ↦ by
      by_cases h : isGrd i
      · obtain ⟨r, hr⟩ := h.2; exact ⟨r, fun _ ↦ hr.symm⟩
      · exact ⟨0, fun h' ↦ absurd h' h⟩
    have hcod_ex : ∀ i : ι, ∃ c : ℕ, isCod i → z i = codeVec c := fun i ↦ by
      by_cases h : isCod i
      · rcases hz i with (ha | hg) | hc
        · exact absurd ha h.1
        · exact absurd hg h.2
        · obtain ⟨c, hceq⟩ := hc; exact ⟨c, fun _ ↦ hceq.symm⟩
      · exact ⟨0, fun h' ↦ absurd h' h⟩
    choose ka hka using hanc_ex
    choose rg hrg using hgrd_ex
    choose cc hcc using hcod_ex
    let wa : Fin 12 → ℝ := fun k ↦ ∑ i ∈ sAnc.filter (fun i ↦ ka i = k), w i
    let wg : Fin 3 → ℝ := fun r ↦ ∑ i ∈ sGrd.filter (fun i ↦ rg i = r), w i
    have hwa_nn : ∀ k : Fin 12, 0 ≤ wa k := fun k ↦ Finset.sum_nonneg fun i _ ↦ hw0 i
    have hwg_nn : ∀ r : Fin 3, 0 ≤ wg r := fun r ↦ Finset.sum_nonneg fun i _ ↦ hw0 i
    have hwa_sum_eq : ∑ k : Fin 12, wa k • basisAnchor k = ∑ i ∈ sAnc, w i • z i := by
      calc ∑ k : Fin 12, (∑ i ∈ sAnc.filter (fun i ↦ ka i = k), w i) • basisAnchor k
          = ∑ k : Fin 12, ∑ i ∈ sAnc.filter (fun i ↦ ka i = k), w i • basisAnchor k :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_smul
        _ = ∑ k : Fin 12, ∑ i ∈ sAnc.filter (fun i ↦ ka i = k), w i • z i := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            obtain ⟨hiAnc, hka_eq⟩ := Finset.mem_filter.mp hi
            rw [← hka_eq, hka i (Finset.mem_filter.mp hiAnc).2]
        _ = ∑ i ∈ sAnc, w i • z i :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hwg_sum_eq : ∑ r : Fin 3, wg r • guardVec r = ∑ i ∈ sGrd, w i • z i := by
      calc ∑ r : Fin 3, (∑ i ∈ sGrd.filter (fun i ↦ rg i = r), w i) • guardVec r
          = ∑ r : Fin 3, ∑ i ∈ sGrd.filter (fun i ↦ rg i = r), w i • guardVec r :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_smul
        _ = ∑ r : Fin 3, ∑ i ∈ sGrd.filter (fun i ↦ rg i = r), w i • z i := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            obtain ⟨hiGrd, hrg_eq⟩ := Finset.mem_filter.mp hi
            rw [← hrg_eq, hrg i (Finset.mem_filter.mp hiGrd).2]
        _ = ∑ i ∈ sGrd, w i • z i :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hwa_tot : ∑ k : Fin 12, wa k = ∑ i ∈ sAnc, w i :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) w
    have hwg_tot : ∑ r : Fin 3, wg r = ∑ i ∈ sGrd, w i :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) w
    have hcod_sum_eq : ∑ i ∈ sCod, w i • codeVec (cc i) = ∑ i ∈ sCod, w i • z i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hcc i (Finset.mem_filter.mp hi).2]
    have hnotAnc_eq : (Finset.univ.filter fun i ↦ ¬ isAnc i) = sGrd ∪ sCod := by
      ext i; simp only [sGrd, sCod, isGrd, isCod, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    have hGrdCod_disj : Disjoint sGrd sCod := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hsplit_vec : (∑ i : ι, w i • z i) =
        (∑ k : Fin 12, wa k • basisAnchor k) + (∑ r : Fin 3, wg r • guardVec r) +
          (∑ i ∈ sCod, w i • codeVec (cc i)) := by
      rw [hwa_sum_eq, hwg_sum_eq, hcod_sum_eq, add_assoc, ← Finset.sum_union hGrdCod_disj,
        ← hnotAnc_eq]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ isAnc (fun i ↦ w i • z i)).symm
    have hsplit_w : (∑ k : Fin 12, wa k) + (∑ r : Fin 3, wg r) + (∑ i ∈ sCod, w i) = 1 := by
      rw [hwa_tot, hwg_tot, add_assoc, ← Finset.sum_union hGrdCod_disj, ← hnotAnc_eq,
        Finset.sum_filter_add_sum_filter_not Finset.univ isAnc w, hw1]
    rw [hsplit_vec]
    exact convex_combo_mem_secondOrderWeakDirDeriv_H_err sCod wa hwa_nn wg hwg_nn cc w
      (fun i _ ↦ hw0 i) hsplit_w
  have hseqC : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ ℝ) 1) :=
    WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := ℝ) (0 : StrongDual ℝ ℝ) 1
  refine ⟨hseqC,
    convex_univ, ⟨(0 : ℝ), by simp⟩, hf_c11, ?_,
    hH_fderiv.symm ▸ hasStrictFDerivAt_H_err, ?_, ?_, convex_convexHull ℝ _, hK_sub, ?_⟩
  · rw [Multiobjective.isWeaklyEfficient_iff]
    refine ⟨⟨Set.mem_univ _, Set.mem_univ _, by simp [H_err, xHat]⟩, fun x hx hdom ↦ ?_⟩
    have hx0 : x = 0 := (H_err_eq_zero_iff x).mp hx.2.2
    subst hx0
    have hlt := hdom 0
    simp [xHat] at hlt
  · have hrange : Set.range (fderiv ℝ H_err xHat) = {0} := by
      rw [hH_fderiv]; ext y; simp
    rw [hrange]; exact isClosed_singleton
  · rw [mem_criticalDirections_id_iff]
    refine ⟨fun _ ↦ ?_, ?_, ?_⟩
    · have hgd : gateauxDeriv ℝ (fun z : X ↦ -z) xHat = -ContinuousLinearMap.id ℝ ℝ :=
        (hf_gateaux xHat).gateauxDeriv
      simp [f, hgd, d]
    · rw [hH_fderiv]; simp
    · refine subset_closure (subset_posCone _ ?_)
      exact ⟨d, Set.mem_univ d, xHat, Set.mem_singleton xHat, by simp [xHat]⟩
  · rintro ⟨μ, xStar, yStar, hμ, hne, hxStar_cone, _, hfo, hsec⟩
    have hxStar_zero : xStar = 0 := by
      have hle1 : xStar 1 ≤ 0 := by
        simpa [xHat] using (mem_dualNormalCone_iff.1 hxStar_cone).2 (xHat + 1) (Set.mem_univ _)
      have hle2 : -xStar 1 ≤ 0 := by
        simpa [xHat] using (mem_dualNormalCone_iff.1 hxStar_cone).2 (xHat - 1) (Set.mem_univ _)
      have hx1 : xStar 1 = 0 := le_antisymm hle1 (by linarith)
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [zero_apply]
      calc xStar v = xStar (v • (1 : ℝ)) := by simp
        _ = v * xStar 1 := by rw [map_smul, smul_eq_mul]
        _ = 0 := by rw [hx1, mul_zero]
    have hμ_zero : μ = 0 := by
      ext j; fin_cases j
      have h0 := congrArg (fun φ : StrongDual ℝ X ↦ φ 1) hfo
      have hgd : gateauxDeriv ℝ (fun z : X ↦ -z) xHat = -ContinuousLinearMap.id ℝ ℝ :=
        (hf_gateaux xHat).gateauxDeriv
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        add_apply, zero_apply, smul_apply, smul_eq_mul, adjointCLM_apply_apply,
        hH_fderiv, map_zero, hxStar_zero, add_zero] at h0
      have hval : gateauxDeriv ℝ (f 0) xHat 1 = -1 := by
        change gateauxDeriv ℝ (fun z : X ↦ -z) xHat 1 = -1
        rw [hgd]
        change -(ContinuousLinearMap.id ℝ ℝ 1) = -1
        simp
      rw [hval] at h0
      change μ 0 = 0
      linarith
    have hQ0 : supportFun (evalPairing X) (secondOrderInteriorSet Set.univ xHat d) xStar = 0 := by
      rw [hxStar_zero]
      refine le_antisymm
        ((supportFun_le_iff (evalPairing X)).2 fun _ _ ↦ by simp [evalPairing_apply]) ?_
      have h0mem : (0 : X) ∈ secondOrderInteriorSet Set.univ xHat d := by
        rw [secondOrderInteriorSet_eq_secondOrderAdmissibleVar, mem_secondOrderAdmissibleVar_iff]
        exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ Set.mem_univ _⟩
      simpa [evalPairing_apply] using
        le_supportFun (evalPairing X) h0mem (0 : StrongDual ℝ X)
    rw [hQ0, mul_zero, add_zero, hμ_zero] at hsec
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, EReal.coe_zero] at hsec
    have hyStar_small : ∀ m : ℕ, m < 6 → yStar (lp.single 2 m 1) = 0 := fun m hm ↦ by
      have hp_idx : 2 * m < 12 := by omega
      have hn_idx : 2 * m + 1 < 12 := by omega
      have hp_mem : basisAnchor ⟨2 * m, hp_idx⟩ ∈ K_err :=
        subset_convexHull ℝ _ (Or.inl (Or.inl ⟨⟨2 * m, hp_idx⟩, rfl⟩))
      have hn_mem : basisAnchor ⟨2 * m + 1, hn_idx⟩ ∈ K_err :=
        subset_convexHull ℝ _ (Or.inl (Or.inl ⟨⟨2 * m + 1, hn_idx⟩, rfl⟩))
      have hp_eq : basisAnchor ⟨2 * m, hp_idx⟩ = lp.single 2 m 1 := by
        have hdiv : (2 * m) / 2 = m := by omega
        have hmod : (2 * m) % 2 = 0 := by omega
        dsimp [basisAnchor]; simp [hdiv, hmod]
      have hn_eq : basisAnchor ⟨2 * m + 1, hn_idx⟩ = lp.single 2 m (-1) := by
        have hdiv : (2 * m + 1) / 2 = m := by omega
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        dsimp [basisAnchor]; simp [hdiv, hmod]
      have h1 := (le_supportFun (evalPairing Y) hp_mem (-yStar)).trans hsec
      have h2 := (le_supportFun (evalPairing Y) hn_mem (-yStar)).trans hsec
      rw [evalPairing_apply, neg_apply, hp_eq, EReal.coe_nonpos] at h1
      rw [evalPairing_apply, neg_apply, hn_eq, EReal.coe_nonpos] at h2
      have hscale : lp.single (2 : ℝ≥0∞) m (-1 : ℝ) =
          (-1 : ℝ) • (lp.single (2 : ℝ≥0∞) m (1 : ℝ) : Ell2) := by
        rw [← lp.single_smul]; simp
      rw [hscale, map_smul, smul_eq_mul] at h2
      linarith
    have hyStar_mid : yStar (lp.single 2 6 1) = 0 ∧ yStar (lp.single 2 7 1) = 0 := by
      have hg0_mem : guardVec 0 ∈ K_err :=
        subset_convexHull ℝ _ (Or.inl (Or.inr ⟨0, rfl⟩))
      have hg1_mem : guardVec 1 ∈ K_err :=
        subset_convexHull ℝ _ (Or.inl (Or.inr ⟨1, rfl⟩))
      have hg2_mem : guardVec 2 ∈ K_err :=
        subset_convexHull ℝ _ (Or.inl (Or.inr ⟨2, rfl⟩))
      have h0 := (le_supportFun (evalPairing Y) hg0_mem (-yStar)).trans hsec
      have h1 := (le_supportFun (evalPairing Y) hg1_mem (-yStar)).trans hsec
      have h2 := (le_supportFun (evalPairing Y) hg2_mem (-yStar)).trans hsec
      rw [evalPairing_apply, neg_apply, EReal.coe_nonpos] at h0 h1 h2
      have hscale6 : lp.single (2 : ℝ≥0∞) 6 (-1 : ℝ) =
          (-1 : ℝ) • (lp.single (2 : ℝ≥0∞) 6 (1 : ℝ) : Ell2) := by
        rw [← lp.single_smul]; simp
      have hscale7 : lp.single (2 : ℝ≥0∞) 7 (-1 : ℝ) =
          (-1 : ℝ) • (lp.single (2 : ℝ≥0∞) 7 (1 : ℝ) : Ell2) := by
        rw [← lp.single_smul]; simp
      dsimp [guardVec, guard0, guard1, guard2] at h0 h1 h2
      rw [map_add, hscale6, map_smul, smul_eq_mul] at h1
      rw [hscale7, map_smul, smul_eq_mul] at h2
      exact ⟨by linarith, by linarith⟩
    have hyStar_large : ∀ n : ℕ, yStar (lp.single 2 (n + 8) 1) = 0 := fun n ↦ by
      have hpos_mem : codeVec (2 * n) ∈ K_err :=
        subset_convexHull ℝ _ (Or.inr ⟨2 * n, rfl⟩)
      have hneg_mem : codeVec (2 * n + 1) ∈ K_err :=
        subset_convexHull ℝ _ (Or.inr ⟨2 * n + 1, rfl⟩)
      have hpos_code : codeVec (2 * n) = lp.single 2 (n + 8) ((1 / 2 : ℝ) ^ n) := by
        have hdiv : (2 * n) / 2 = n := by omega
        have hmod : (2 * n) % 2 = 0 := by omega
        dsimp [codeVec]; simp [hdiv, hmod]
      have hneg_code : codeVec (2 * n + 1) = lp.single 2 (n + 8) (-((1 / 2 : ℝ) ^ n)) := by
        have hdiv : (2 * n + 1) / 2 = n := by omega
        have hmod : (2 * n + 1) % 2 = 1 := by omega
        dsimp [codeVec]; simp [hdiv, hmod]
      have h1 := (le_supportFun (evalPairing Y) hpos_mem (-yStar)).trans hsec
      have h2 := (le_supportFun (evalPairing Y) hneg_mem (-yStar)).trans hsec
      rw [evalPairing_apply, neg_apply, hpos_code, EReal.coe_nonpos] at h1
      rw [evalPairing_apply, neg_apply, hneg_code, EReal.coe_nonpos] at h2
      have hscale1 : lp.single (2 : ℝ≥0∞) (n + 8) ((1 / 2 : ℝ) ^ n) =
          ((1 / 2 : ℝ) ^ n) • (lp.single (2 : ℝ≥0∞) (n + 8) (1 : ℝ) : Ell2) := by
        rw [← lp.single_smul]; simp
      have hscale2 : lp.single (2 : ℝ≥0∞) (n + 8) (-((1 / 2 : ℝ) ^ n)) =
          (-((1 / 2 : ℝ) ^ n)) • (lp.single (2 : ℝ≥0∞) (n + 8) (1 : ℝ) : Ell2) := by
        rw [← lp.single_smul]; simp
      rw [hscale1, map_smul, smul_eq_mul] at h1
      rw [hscale2, map_smul, smul_eq_mul] at h2
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      have hle0 : yStar (lp.single 2 (n + 8) 1) ≤ 0 := by nlinarith
      have hge0 : 0 ≤ yStar (lp.single 2 (n + 8) 1) := by nlinarith
      exact le_antisymm hle0 hge0
    have hyStar_basis : ∀ k : ℕ, yStar (lp.single 2 k 1) = 0 := fun k ↦ by
      by_cases hk6 : k < 6
      · exact hyStar_small k hk6
      · by_cases hk8 : k < 8
        · rcases (by omega : k = 6 ∨ k = 7) with rfl | rfl
          · exact hyStar_mid.1
          · exact hyStar_mid.2
        · obtain ⟨n, rfl⟩ : ∃ n, k = n + 8 := ⟨k - 8, by omega⟩
          exact hyStar_large n
    have hyStar_zero : yStar = 0 := strongDual_ell2_eq_zero yStar hyStar_basis
    rcases hne with h1 | h2 | h3
    · exact h1 hμ_zero
    · exact h2 hxStar_zero
    · exact h3 hyStar_zero

end NonSurjectiveCounterexample

end Papers.arxiv_1909_09795

