module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gargate, Michael Gargate, "Involutions
   on Incidence Algebras of Finite Posets", arXiv:1907.06805v1, https://arxiv.org/abs/1907.06805.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_06805.Posets
public import Papers.arxiv_1907_06805.RhombusPosets
public import Papers.arxiv_1907_06805.StarPosets
public import Papers.arxiv_1907_06805.YPosets

import Mathlib.Tactic.Ring

/-!
# Section 5 Involution Polynomial Tables and Discrepancy Witnesses

Formalization of Section 5 (Tables 2, 3, and 4) of Ivan Gargate and Michael Gargate,
"Involutions on Incidence Algebras of Finite Posets" (`arXiv:1907.06805v1`), bridging the rhombus
and Y-poset involution counts to their closed-form table polynomials (`rhombusTablePoly` and
`yPosetTablePoly`), proving all 14 rows of Table 2 (`1 ≤ m ≤ 14`), all 25 rows of Table 3
(`1 ≤ n, m ≤ 5`), and all 14 rows of Table 4 (`1 ≤ n, m, l ≤ 3`), and witnessing the printed
Table 2 and Table 3 discrepancies over `𝔽_3` (`q = 3`).

## Main declarations

- **Table polynomial evaluators**: `rhombusTablePoly`, `rhombusTablePoly_def`,
  `yPosetTablePoly`, `yPosetTablePoly_def`.
- **Table 2 (`1 ≤ m ≤ 14`)**: `table2_twoBranch_card`, `table2_m1`–`table2_m14`.
- **Table 3 (`1 ≤ n, m ≤ 5`)**: `table3_rhombus_card`, `table3_1_1`–`table3_5_5`.
- **Table 4 (`1 ≤ n, m, l ≤ 3`)**: `table4_yPoset_card`, `table4_1_1_1`–`table4_3_3_3`.
- **Discrepancy witnesses**: `erratum_table2_counterexample`, `erratum_table3_counterexamples`.

## Source correspondence

- `involutionsfiniteposet.tex` (`arXiv:1907.06805v1`):
  - `table2_twoBranch_card`, `table2_m1`–`table2_m14`: Section 5, Table 2 (`1 ≤ m ≤ 14`).
  - `rhombusTablePoly`, `table3_rhombus_card`, `table3_1_1`–`table3_5_5`: Theorem 1.3
    and Section 5, Table 3 (`1 ≤ n ≤ 5`, `1 ≤ m ≤ 5`).
  - `yPosetTablePoly`, `table4_yPoset_card`, `table4_1_1_1`–`table4_3_3_3`: Theorem 1.4
    (with `1 ≤ a ≤ n` in the sixth term of `h(n, m, l)`) and Section 5, Table 4.

## Formalization notes

1. **Table 2 (`m = 12`)**: The printed `q ^ 40` coefficient for `m = 12` is `1224` rather than
   `1287`; `table2_m12` establishes the exact polynomial and `erratum_table2_counterexample`
   witnesses `starBranchPoly 12 3 = 203517277347030338768896 ≠ 202751344423109752254433`.
2. **Table 3 (`(1, 1)`, `(2, 3)`, `(3, 2)`, `(3, 4)`, `(4, 3)`, `(4, 4)`, `(5, 5)`)**: Seven
   entries in Table 3 differ from `rhombusTablePoly n m q`: `(1, 1)` prints constant term `1`
   instead of `2`; `(2, 3)` and `(3, 2)` omit `+ 4 * q ^ 3`; `(3, 4)` and `(4, 3)` print
   `126 * q ^ 14`, `26 * q ^ 10`, `20 * q ^ 8`, `8 * q ^ 4` instead of `128 * q ^ 14`,
   `24 * q ^ 10`, `22 * q ^ 8`, `6 * q ^ 4`; `(4, 4)` prints `8 * q ^ 5` instead of `16 * q ^ 5`;
   and `(5, 5)` prints `480 * q ^ 24 + 840 * q ^ 23 + 620 * q ^ 22 + 840 * q ^ 21 + 202 * q ^ 20 +
   200 * q ^ 19 + 460 * q ^ 18 + 220 * q ^ 16 + 8 * q ^ 15 + 40 * q ^ 13 + 70 * q ^ 12 +
   48 * q ^ 11 + 4 * q ^ 10 + 20 * q ^ 6 + 2` instead of `450 * q ^ 24 + 800 * q ^ 23 +
   660 * q ^ 22 + 800 * q ^ 21 + 242 * q ^ 20 + 200 * q ^ 19 + 300 * q ^ 18 + 160 * q ^ 17 +
   220 * q ^ 16 + 80 * q ^ 15 + 110 * q ^ 12 + 8 * q ^ 11 + 44 * q ^ 10 + 20 * q ^ 6 + 2`.
   `erratum_table3_counterexamples` witnesses all seven discrepancies at `q = 3`.
3. **Theorem 1.4 (`h(n, m, l)`)**: In the sixth summation of `h(n, m, l)`, the upper bound
   prints `1 ≤ a ≤ l` rather than `1 ≤ a ≤ n`; `yPosetTablePoly` uses `1 ≤ a ≤ n`, agreeing with
   all 14 entries of Table 4.
-/

@[expose] public section

namespace Papers.arxiv_1907_06805

open scoped IncidenceInvolution

/-! ### 1. Rhombus and Y-Poset Table Polynomials -/

/-- Closed-form involution count polynomial for the rhombus poset with internal chains of
lengths `n` and `m` evaluated at `q`. -/
def rhombusTablePoly (n m q : ℕ) : ℕ := rhombusInvolutionCount n m q

/-- Definitional unfolding of `rhombusTablePoly`. -/
theorem rhombusTablePoly_def (n m q : ℕ) :
    rhombusTablePoly n m q =
      2 * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
            q ^ ((n ^ 2 + m ^ 2 - a ^ 2 - b ^ 2) / 4) * rhombusF n m a b q) +
      rhombusH n m q := rfl

/-- Closed-form involution count polynomial for the Y poset with stem length `n` and upper
branch lengths `m` and `l` evaluated at `q`. -/
def yPosetTablePoly (n m l q : ℕ) : ℕ := yPosetInvolutionCount n m l q

/-- Definitional unfolding of `yPosetTablePoly`. -/
theorem yPosetTablePoly_def (n m l q : ℕ) :
    yPosetTablePoly n m l q =
      (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
            Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
              Nat.choose l ((l - c) / 2) *
              q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2 - c ^ 2) / 4) *
              yPosetF n m l a b c q) +
      yPosetH n m l q := rfl

/-! ### 2. Private Polynomial Evaluator and Normalizer -/

private def natChoose : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

private lemma natChoose_eq (n k : ℕ) : Nat.choose n k = natChoose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [Nat.choose_succ_succ, natChoose, ih]

private inductive PolyExpr : Type
  | const : ℕ → PolyExpr
  | var : PolyExpr
  | add : PolyExpr → PolyExpr → PolyExpr
  | mul : PolyExpr → PolyExpr → PolyExpr
  | pow : PolyExpr → ℕ → PolyExpr

private def PolyExpr.eval (q : ℕ) : PolyExpr → ℕ
  | .const c => c
  | .var => q
  | .add a b => a.eval q + b.eval q
  | .mul a b => a.eval q * b.eval q
  | .pow a k => (a.eval q) ^ k

private def evalCoeffs : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, q => c + q * evalCoeffs cs q

@[simp] private lemma evalCoeffs_nil (q : ℕ) : evalCoeffs [] q = 0 := rfl
@[simp] private lemma evalCoeffs_cons (c : ℕ) (cs : List ℕ) (q : ℕ) :
    evalCoeffs (c :: cs) q = c + q * evalCoeffs cs q := rfl

private def polyAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

private lemma evalCoeffs_polyAdd (xs ys : List ℕ) (q : ℕ) :
    evalCoeffs (polyAdd xs ys) q = evalCoeffs xs q + evalCoeffs ys q := by
  induction xs generalizing ys with
  | nil => simp [polyAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [polyAdd]
    | cons y ys =>
      simp only [polyAdd, evalCoeffs_cons, ih]
      ring

private def polyScale (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (a * x) :: polyScale a xs

private lemma evalCoeffs_polyScale (a : ℕ) (xs : List ℕ) (q : ℕ) :
    evalCoeffs (polyScale a xs) q = a * evalCoeffs xs q := by
  induction xs with
  | nil => simp [polyScale]
  | cons x xs ih =>
    simp only [polyScale, evalCoeffs_cons, ih]
    ring

private def polyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (0 :: polyMul xs ys)

private lemma evalCoeffs_polyMul (xs ys : List ℕ) (q : ℕ) :
    evalCoeffs (polyMul xs ys) q = evalCoeffs xs q * evalCoeffs ys q := by
  induction xs with
  | nil => simp [polyMul]
  | cons x xs ih =>
    simp only [polyMul, evalCoeffs_polyAdd, evalCoeffs_polyScale, evalCoeffs_cons, ih]
    ring

private def polyPow (xs : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => polyMul xs (polyPow xs k)

private lemma evalCoeffs_polyPow (xs : List ℕ) (k q : ℕ) :
    evalCoeffs (polyPow xs k) q = (evalCoeffs xs q) ^ k := by
  induction k with
  | zero => simp [polyPow]
  | succ k ih =>
    simp only [polyPow, evalCoeffs_polyMul, ih, pow_succ']

private def polyTrim (xs : List ℕ) : List ℕ :=
  xs.foldr (fun c acc ↦ if c == 0 && acc.isEmpty then [] else c :: acc) []

private lemma evalCoeffs_polyTrim (xs : List ℕ) (q : ℕ) :
    evalCoeffs (polyTrim xs) q = evalCoeffs xs q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change evalCoeffs
      (if x == 0 && (polyTrim xs).isEmpty then [] else x :: polyTrim xs) q =
      x + q * evalCoeffs xs q
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
      rcases h with ⟨rfl, h2⟩
      rw [h2, evalCoeffs_nil] at ih
      simp [← ih]
    · simp [ih]

private def PolyExpr.toCoeffs : PolyExpr → List ℕ
  | .const c => [c]
  | .var => [0, 1]
  | .add a b => polyAdd a.toCoeffs b.toCoeffs
  | .mul a b => polyMul a.toCoeffs b.toCoeffs
  | .pow a k => polyPow a.toCoeffs k

private lemma evalCoeffs_toCoeffs (e : PolyExpr) (q : ℕ) :
    evalCoeffs e.toCoeffs q = e.eval q := by
  induction e with
  | const c => simp [PolyExpr.toCoeffs, PolyExpr.eval]
  | var => simp [PolyExpr.toCoeffs, PolyExpr.eval]
  | add a b iha ihb => simp [PolyExpr.toCoeffs, PolyExpr.eval, evalCoeffs_polyAdd, iha, ihb]
  | mul a b iha ihb => simp [PolyExpr.toCoeffs, PolyExpr.eval, evalCoeffs_polyMul, iha, ihb]
  | pow a k iha => simp [PolyExpr.toCoeffs, PolyExpr.eval, evalCoeffs_polyPow, iha]

private def PolyExpr.norm (e : PolyExpr) : List ℕ := polyTrim e.toCoeffs

private lemma PolyExpr.eq_of_norm {e₁ e₂ : PolyExpr} (h : e₁.norm = e₂.norm) (q : ℕ) :
    e₁.eval q = e₂.eval q := by
  rw [← evalCoeffs_toCoeffs e₁ q, ← evalCoeffs_polyTrim e₁.toCoeffs q,
    ← evalCoeffs_toCoeffs e₂ q, ← evalCoeffs_polyTrim e₂.toCoeffs q]
  exact congrArg (fun xs ↦ evalCoeffs xs q) h

private def polyAddRev : List PolyExpr → PolyExpr
  | [] => .const 0
  | [x] => x
  | x :: xs => .add (polyAddRev xs) x

private def polyOf (xs : List PolyExpr) : PolyExpr := polyAddRev xs.reverse

private def tm (c k : ℕ) : PolyExpr := .mul (.const c) (.pow .var k)

private def sumParityExprAux (n : ℕ) (f : ℕ → PolyExpr) : ℕ → PolyExpr
  | 0 => .const 0
  | k + 1 =>
    let cur := k + 1
    if (n - cur) % 2 = 0 then .add (f cur) (sumParityExprAux n f k)
    else sumParityExprAux n f k

private lemma eval_sumParityExprAux (n : ℕ) (f : ℕ → PolyExpr) (q m : ℕ) :
    (sumParityExprAux n f m).eval q =
      ∑ p ∈ (Finset.Icc 1 m).filter (fun p ↦ 2 ∣ n - p), (f p).eval q := by
  induction m with
  | zero => simp [sumParityExprAux, PolyExpr.eval]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext p
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [sumParityExprAux, hIcc, Finset.filter_insert]
    split_ifs with h1 h2 h2
    · simp [PolyExpr.eval, ih,
        Finset.sum_insert (fun h ↦ hnot (Finset.mem_filter.mp h).1)]
    · exact absurd (Nat.dvd_of_mod_eq_zero h1) h2
    · exact absurd (Nat.mod_eq_zero_of_dvd h2) h1
    · simp [ih]

private def sumParityExpr (n : ℕ) (f : ℕ → PolyExpr) : PolyExpr :=
  sumParityExprAux n f n

private lemma ite_two_dvd_eq {α : Type*} (n : ℕ) (a b : α) :
    (if 2 ∣ n then a else b) = if n % 2 = 0 then a else b := by
  by_cases h : 2 ∣ n
  · simp [h, Nat.mod_eq_zero_of_dvd h]
  · have h' : n % 2 ≠ 0 := fun h0 ↦ h (Nat.dvd_of_mod_eq_zero h0)
    simp [h, h']

private lemma ite_two_dvd_and_eq {α : Type*} (n m : ℕ) (a b : α) :
    (if 2 ∣ n ∧ 2 ∣ m then a else b) = if n % 2 = 0 ∧ m % 2 = 0 then a else b := by
  by_cases h : 2 ∣ n ∧ 2 ∣ m
  · simp [h, Nat.mod_eq_zero_of_dvd h.1, Nat.mod_eq_zero_of_dvd h.2]
  · have h' : ¬ (n % 2 = 0 ∧ m % 2 = 0) := fun ⟨h1, h2⟩ ↦
      h ⟨Nat.dvd_of_mod_eq_zero h1, Nat.dvd_of_mod_eq_zero h2⟩
    simp [h, h']

private lemma ite_two_dvd_and3_eq {α : Type*} (n m l : ℕ) (a b : α) :
    (if 2 ∣ n ∧ 2 ∣ m ∧ 2 ∣ l then a else b) =
      if n % 2 = 0 ∧ m % 2 = 0 ∧ l % 2 = 0 then a else b := by
  by_cases h : 2 ∣ n ∧ 2 ∣ m ∧ 2 ∣ l
  · simp [h, Nat.mod_eq_zero_of_dvd h.1, Nat.mod_eq_zero_of_dvd h.2.1,
      Nat.mod_eq_zero_of_dvd h.2.2]
  · have h' : ¬ (n % 2 = 0 ∧ m % 2 = 0 ∧ l % 2 = 0) := fun ⟨h1, h2, h3⟩ ↦
      h ⟨Nat.dvd_of_mod_eq_zero h1, Nat.dvd_of_mod_eq_zero h2, Nat.dvd_of_mod_eq_zero h3⟩
    simp [h, h']

private def starBranchExpr (m : ℕ) : PolyExpr :=
  .add
    (sumParityExpr m (fun p ↦
      .mul (.mul (.const (natChoose m ((m - p) / 2))) (.pow .var ((m ^ 2 - p ^ 2) / 4)))
        (.add (.pow .var ((m + p) / 2)) (.pow .var ((m - p) / 2)))))
    (if m % 2 = 0 then
      .mul (.mul (.const (natChoose m (m / 2))) (.pow .var (m ^ 2 / 4))) (.pow .var (m / 2))
    else .const 0)

private lemma starBranchPoly_eq_eval (m q : ℕ) :
    starBranchPoly m q = (starBranchExpr m).eval q := by
  simp only [starBranchPoly_def, ite_two_dvd_eq, natChoose_eq]
  simp only [starBranchExpr, sumParityExpr, apply_ite (PolyExpr.eval q), eval_sumParityExprAux,
    PolyExpr.eval]

private def rhombusExpr (n m : ℕ) : PolyExpr :=
  .add
    (.mul (.const 2)
      (sumParityExpr n (fun a ↦
        sumParityExpr m (fun b ↦
          .mul
            (.mul (.mul (.const (natChoose n ((n - a) / 2)))
              (.const (natChoose m ((m - b) / 2))))
              (.pow .var ((n ^ 2 + m ^ 2 - a ^ 2 - b ^ 2) / 4)))
            (.add
              (.mul (.add (.pow .var (m + b)) (.pow .var (m - b)))
                (.add (.pow .var (n + a)) (.pow .var (n - a))))
              (.mul (.const 4) (.pow .var (n + m + 1))))))))
    (.add
      (.add
        (if n % 2 = 0 then
          sumParityExpr m (fun b ↦
            .mul
              (.mul (.mul (.mul (.const 2) (.const (natChoose n (n / 2))))
                (.const (natChoose m ((m - b) / 2))))
                (.pow .var ((n ^ 2 + m ^ 2 - b ^ 2) / 4)))
              (.add (.add (.pow .var (n + m + b)) (.pow .var (n + m - b)))
                (.mul (.const 2) (.pow .var (n + m + 1)))))
        else .const 0)
        (if m % 2 = 0 then
          sumParityExpr n (fun a ↦
            .mul
              (.mul (.mul (.mul (.const 2) (.const (natChoose n ((n - a) / 2))))
                (.const (natChoose m (m / 2))))
                (.pow .var ((n ^ 2 + m ^ 2 - a ^ 2) / 4)))
              (.add (.add (.pow .var (n + m + a)) (.pow .var (n + m - a)))
                (.mul (.const 2) (.pow .var (n + m + 1)))))
        else .const 0))
      (if n % 2 = 0 ∧ m % 2 = 0 then
        .mul (.mul (.mul (.mul (.mul (.const 2) (.const (natChoose n (n / 2))))
          (.const (natChoose m (m / 2))))
          (.pow .var ((n ^ 2 + m ^ 2) / 4))) (.pow .var (n + m))) (.add .var (.const 1))
      else .const 0))

private lemma rhombusTablePoly_eq_eval (n m q : ℕ) :
    rhombusTablePoly n m q = (rhombusExpr n m).eval q := by
  simp only [rhombusTablePoly_def, rhombusH_def, rhombusF_def, ite_two_dvd_eq,
    ite_two_dvd_and_eq, natChoose_eq]
  simp only [rhombusExpr, sumParityExpr, apply_ite (PolyExpr.eval q), eval_sumParityExprAux,
    PolyExpr.eval]

private def yPosetExpr (n m l : ℕ) : PolyExpr :=
  ((((((
    (sumParityExpr n (fun a ↦
      sumParityExpr m (fun b ↦
        sumParityExpr l (fun c ↦
          .mul
            (.mul (.mul (.mul (.const (natChoose n ((n - a) / 2)))
              (.const (natChoose m ((m - b) / 2))))
              (.const (natChoose l ((l - c) / 2))))
              (.pow .var ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2 - c ^ 2) / 4)))
            (.mul (.const 2)
              (.add
                (.add
                  (.add (.pow .var ((n * (m + l) + a * (b + c)) / 2))
                    (.pow .var ((n * (m + l) + a * b - a * c) / 2)))
                  (.pow .var ((n * (m + l) - a * (b + c)) / 2)))
                (.pow .var ((n * (m + l) + a * c - a * b) / 2))))))))
    |>.add
      (if n % 2 = 0 then
        sumParityExpr m (fun b ↦
          sumParityExpr l (fun c ↦
            .mul
              (.mul (.mul (.mul (.const (natChoose n (n / 2)))
                (.const (natChoose m ((m - b) / 2))))
                (.const (natChoose l ((l - c) / 2))))
                (.pow .var ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2 - c ^ 2) / 4)))
              (.mul (.const 4) (.pow .var (n * (m + l) / 2)))))
      else .const 0))
    |>.add
      (if m % 2 = 0 then
        sumParityExpr n (fun a ↦
          sumParityExpr l (fun c ↦
            .mul
              (.mul (.mul (.mul (.const (natChoose n ((n - a) / 2)))
                (.const (natChoose m (m / 2))))
                (.const (natChoose l ((l - c) / 2))))
                (.pow .var ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - c ^ 2) / 4)))
              (.mul (.mul (.const 2) (.pow .var (n * m / 2)))
                (.add (.pow .var ((n * l - a * c) / 2))
                  (.pow .var ((n * l + a * c) / 2))))))
      else .const 0))
    |>.add
      (if l % 2 = 0 then
        sumParityExpr n (fun a ↦
          sumParityExpr m (fun b ↦
            .mul
              (.mul (.mul (.mul (.const (natChoose n ((n - a) / 2)))
                (.const (natChoose m ((m - b) / 2))))
                (.const (natChoose l (l / 2))))
                (.pow .var ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2) / 4)))
              (.mul (.mul (.const 2) (.pow .var (l * n / 2)))
                (.add (.pow .var ((n * m - a * b) / 2))
                  (.pow .var ((n * m + a * b) / 2))))))
      else .const 0))
    |>.add
      (if n % 2 = 0 ∧ m % 2 = 0 then
        sumParityExpr l (fun c ↦
          .mul
            (.mul (.mul (.mul (.const (natChoose n (n / 2)))
              (.const (natChoose m (m / 2))))
              (.const (natChoose l ((l - c) / 2))))
              (.pow .var ((n ^ 2 + m ^ 2 + l ^ 2 - c ^ 2) / 4)))
            (.mul (.const 2) (.pow .var (n * (m + l) / 2))))
      else .const 0))
    |>.add
      (if n % 2 = 0 ∧ l % 2 = 0 then
        sumParityExpr m (fun b ↦
          .mul
            (.mul (.mul (.mul (.const (natChoose n (n / 2)))
              (.const (natChoose m ((m - b) / 2))))
              (.const (natChoose l (l / 2))))
              (.pow .var ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2) / 4)))
            (.mul (.const 2) (.pow .var (n * (m + l) / 2))))
      else .const 0))
    |>.add
      (if m % 2 = 0 ∧ l % 2 = 0 then
        sumParityExpr n (fun a ↦
          .mul
            (.mul (.mul (.mul (.const (natChoose n ((n - a) / 2)))
              (.const (natChoose m (m / 2))))
              (.const (natChoose l (l / 2))))
              (.pow .var ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2) / 4)))
            (.mul (.const 2) (.pow .var (n * (m + l) / 2))))
      else .const 0))
    |>.add
      (if n % 2 = 0 ∧ m % 2 = 0 ∧ l % 2 = 0 then
        .mul
          (.mul (.mul (.mul (.const (natChoose n (n / 2)))
            (.const (natChoose m (m / 2))))
            (.const (natChoose l (l / 2))))
            (.pow .var ((n ^ 2 + m ^ 2 + l ^ 2) / 4)))
          (.pow .var (n * (m + l) / 2))
      else .const 0)

private lemma yPosetTablePoly_eq_eval (n m l q : ℕ) :
    yPosetTablePoly n m l q = (yPosetExpr n m l).eval q := by
  simp only [yPosetTablePoly_def, yPosetH_def, yPosetF_def, ite_two_dvd_eq,
    ite_two_dvd_and_eq, ite_two_dvd_and3_eq, natChoose_eq]
  simp only [yPosetExpr, sumParityExpr, apply_ite (PolyExpr.eval q), eval_sumParityExprAux,
    PolyExpr.eval, add_assoc]

/-! ### 3. Table 2: Two-Branch Star Poset Involution Polynomials (`1 ≤ m ≤ 14`) -/

/-- Table 2 cardinality bridge: for any finite field `K` with `(2 : K) ≠ 0`, the number of
involutions in `IncidenceAlgebra K (TwoBranchPoset n m)` factors as Slowik's upper-triangular
involution count at `n + 1` times `starBranchPoly m (Fintype.card K)`. -/
theorem table2_twoBranch_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (n m : ℕ) :
    Fintype.card {g : IncidenceAlgebra K (TwoBranchPoset n m) // g ^ 2 = 1} =
      Matrix.slowikInvolutionCount (n + 1) (Fintype.card K) *
        starBranchPoly m (Fintype.card K) :=
  twoBranchPoset_involutions_card h2 n m

/-- Table 2 entry for `m = 1`: explicit polynomial form of `starBranchPoly 1 q`. -/
theorem table2_m1 (q : ℕ) :
    starBranchPoly 1 q = q + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm (e₂ := polyOf [.var, .const 1]) (by decide) q

/-- Table 2 entry for `m = 2`: explicit polynomial form of `starBranchPoly 2 q`. -/
theorem table2_m2 (q : ℕ) :
    starBranchPoly 2 q = 3 * q ^ 2 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm (e₂ := polyOf [tm 3 2, .const 1]) (by decide) q

/-- Table 2 entry for `m = 3`: explicit polynomial form of `starBranchPoly 3 q`. -/
theorem table2_m3 (q : ℕ) :
    starBranchPoly 3 q = 3 * q ^ 4 + 4 * q ^ 3 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm (e₂ := polyOf [tm 3 4, tm 4 3, .const 1]) (by decide) q

/-- Table 2 entry for `m = 4`: explicit polynomial form of `starBranchPoly 4 q`. -/
theorem table2_m4 (q : ℕ) :
    starBranchPoly 4 q = 10 * q ^ 6 + 5 * q ^ 4 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm (e₂ := polyOf [tm 10 6, tm 5 4, .const 1]) (by decide) q

/-- Table 2 entry for `m = 5`: explicit polynomial form of `starBranchPoly 5 q`. -/
theorem table2_m5 (q : ℕ) :
    starBranchPoly 5 q = 10 * q ^ 9 + 15 * q ^ 8 + 6 * q ^ 5 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm (e₂ := polyOf [tm 10 9, tm 15 8, tm 6 5, .const 1]) (by decide) q

/-- Table 2 entry for `m = 6`: explicit polynomial form of `starBranchPoly 6 q`. -/
theorem table2_m6 (q : ℕ) :
    starBranchPoly 6 q = 35 * q ^ 12 + 21 * q ^ 10 + 7 * q ^ 6 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm (e₂ := polyOf [tm 35 12, tm 21 10, tm 7 6, .const 1]) (by decide) q

/-- Table 2 entry for `m = 7`: explicit polynomial form of `starBranchPoly 7 q`. -/
theorem table2_m7 (q : ℕ) :
    starBranchPoly 7 q = 35 * q ^ 16 + 56 * q ^ 15 + 28 * q ^ 12 + 8 * q ^ 7 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 35 16, tm 56 15, tm 28 12, tm 8 7, .const 1]) (by decide) q

/-- Table 2 entry for `m = 8`: explicit polynomial form of `starBranchPoly 8 q`. -/
theorem table2_m8 (q : ℕ) :
    starBranchPoly 8 q = 126 * q ^ 20 + 84 * q ^ 18 + 36 * q ^ 14 + 9 * q ^ 8 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 126 20, tm 84 18, tm 36 14, tm 9 8, .const 1]) (by decide) q

/-- Table 2 entry for `m = 9`: explicit polynomial form of `starBranchPoly 9 q`. -/
theorem table2_m9 (q : ℕ) :
    starBranchPoly 9 q =
      126 * q ^ 25 + 210 * q ^ 24 + 120 * q ^ 21 + 45 * q ^ 16 + 10 * q ^ 9 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 126 25, tm 210 24, tm 120 21, tm 45 16, tm 10 9, .const 1])
    (by decide) q

/-- Table 2 entry for `m = 10`: explicit polynomial form of `starBranchPoly 10 q`. -/
theorem table2_m10 (q : ℕ) :
    starBranchPoly 10 q =
      462 * q ^ 30 + 330 * q ^ 28 + 165 * q ^ 24 + 55 * q ^ 18 + 11 * q ^ 10 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 462 30, tm 330 28, tm 165 24, tm 55 18, tm 11 10, .const 1])
    (by decide) q

/-- Table 2 entry for `m = 11`: explicit polynomial form of `starBranchPoly 11 q`. -/
theorem table2_m11 (q : ℕ) :
    starBranchPoly 11 q =
      462 * q ^ 36 + 792 * q ^ 35 + 495 * q ^ 32 + 220 * q ^ 27 + 66 * q ^ 20 +
      12 * q ^ 11 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 462 36, tm 792 35, tm 495 32, tm 220 27, tm 66 20, tm 12 11, .const 1])
    (by decide) q

/-- Table 2 entry for `m = 12`: explicit polynomial form of `starBranchPoly 12 q`. -/
theorem table2_m12 (q : ℕ) :
    starBranchPoly 12 q =
      1716 * q ^ 42 + 1287 * q ^ 40 + 715 * q ^ 36 + 286 * q ^ 30 + 78 * q ^ 22 +
      13 * q ^ 12 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 1716 42, tm 1287 40, tm 715 36, tm 286 30, tm 78 22, tm 13 12, .const 1])
    (by decide) q

/-- Table 2 entry for `m = 13`: explicit polynomial form of `starBranchPoly 13 q`. -/
theorem table2_m13 (q : ℕ) :
    starBranchPoly 13 q =
      1716 * q ^ 49 + 3003 * q ^ 48 + 2002 * q ^ 45 + 1001 * q ^ 40 + 364 * q ^ 33 +
      91 * q ^ 24 + 14 * q ^ 13 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 1716 49, tm 3003 48, tm 2002 45, tm 1001 40, tm 364 33,
      tm 91 24, tm 14 13, .const 1]) (by decide) q

/-- Table 2 entry for `m = 14`: explicit polynomial form of `starBranchPoly 14 q`. -/
theorem table2_m14 (q : ℕ) :
    starBranchPoly 14 q =
      6435 * q ^ 56 + 5005 * q ^ 54 + 3003 * q ^ 50 + 1365 * q ^ 44 + 455 * q ^ 36 +
      105 * q ^ 26 + 15 * q ^ 14 + 1 := by
  rw [starBranchPoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 6435 56, tm 5005 54, tm 3003 50, tm 1365 44, tm 455 36,
      tm 105 26, tm 15 14, .const 1]) (by decide) q

/-! ### 4. Table 3: Rhombus Poset Involution Polynomials (`1 ≤ n, m ≤ 5`) -/

/-- Table 3 cardinality bridge: for any finite field `K` with `(2 : K) ≠ 0`, the number of
involutions in `IncidenceAlgebra K (RhombusPoset n m)` equals
`rhombusTablePoly n m (Fintype.card K)`. -/
theorem table3_rhombus_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (n m : ℕ) :
    Fintype.card {g : IncidenceAlgebra K (RhombusPoset n m) // g ^ 2 = 1} =
      rhombusTablePoly n m (Fintype.card K) :=
  rhombusPoset_involutions_card h2 n m

/-- Table 3 entry for `(n, m) = (1, 1)`: explicit polynomial form of `rhombusTablePoly 1 1 q`. -/
theorem table3_1_1 (q : ℕ) :
    rhombusTablePoly 1 1 q = 2 * q ^ 4 + 8 * q ^ 3 + 4 * q ^ 2 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm (e₂ := polyOf [tm 2 4, tm 8 3, tm 4 2, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (1, 2)`: explicit polynomial form of `rhombusTablePoly 1 2 q`. -/
theorem table3_1_2 (q : ℕ) :
    rhombusTablePoly 1 2 q = 2 * q ^ 6 + 12 * q ^ 5 + 10 * q ^ 4 + 4 * q ^ 3 + 2 * q ^ 2 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 2 6, tm 12 5, tm 10 4, tm 4 3, tm 2 2, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (1, 3)`: explicit polynomial form of `rhombusTablePoly 1 3 q`. -/
theorem table3_1_3 (q : ℕ) :
    rhombusTablePoly 1 3 q =
      8 * q ^ 8 + 24 * q ^ 7 + 14 * q ^ 6 + 8 * q ^ 5 + 6 * q ^ 4 + 2 * q ^ 2 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 8 8, tm 24 7, tm 14 6, tm 8 5, tm 6 4, tm 2 2, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (1, 4)`: explicit polynomial form of `rhombusTablePoly 1 4 q`. -/
theorem table3_1_4 (q : ℕ) :
    rhombusTablePoly 1 4 q =
      8 * q ^ 11 + 38 * q ^ 10 + 40 * q ^ 9 + 14 * q ^ 8 + 8 * q ^ 7 + 8 * q ^ 6 + 8 * q ^ 5 +
      2 * q ^ 2 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 8 11, tm 38 10, tm 40 9, tm 14 8, tm 8 7, tm 8 6, tm 8 5,
      tm 2 2, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (1, 5)`: explicit polynomial form of `rhombusTablePoly 1 5 q`. -/
theorem table3_1_5 (q : ℕ) :
    rhombusTablePoly 1 5 q =
      30 * q ^ 14 + 80 * q ^ 13 + 52 * q ^ 12 + 40 * q ^ 11 + 22 * q ^ 10 + 10 * q ^ 8 +
      8 * q ^ 7 + 10 * q ^ 6 + 2 * q ^ 2 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 30 14, tm 80 13, tm 52 12, tm 40 11, tm 22 10, tm 10 8,
      tm 8 7, tm 10 6, tm 2 2, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (2, 1)`: explicit polynomial form of `rhombusTablePoly 2 1 q`. -/
theorem table3_2_1 (q : ℕ) :
    rhombusTablePoly 2 1 q = 2 * q ^ 6 + 12 * q ^ 5 + 10 * q ^ 4 + 4 * q ^ 3 + 2 * q ^ 2 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 2 6, tm 12 5, tm 10 4, tm 4 3, tm 2 2, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (2, 2)`: explicit polynomial form of `rhombusTablePoly 2 2 q`. -/
theorem table3_2_2 (q : ℕ) :
    rhombusTablePoly 2 2 q =
      2 * q ^ 8 + 16 * q ^ 7 + 24 * q ^ 6 + 8 * q ^ 5 + 4 * q ^ 4 + 8 * q ^ 3 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 2 8, tm 16 7, tm 24 6, tm 8 5, tm 4 4, tm 8 3, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (2, 3)`: explicit polynomial form of `rhombusTablePoly 2 3 q`. -/
theorem table3_2_3 (q : ℕ) :
    rhombusTablePoly 2 3 q =
      8 * q ^ 10 + 40 * q ^ 9 + 30 * q ^ 8 + 20 * q ^ 7 + 16 * q ^ 6 + 8 * q ^ 4 +
      4 * q ^ 3 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 8 10, tm 40 9, tm 30 8, tm 20 7, tm 16 6, tm 8 4, tm 4 3, .const 2])
    (by decide) q

/-- Table 3 entry for `(n, m) = (2, 4)`: explicit polynomial form of `rhombusTablePoly 2 4 q`. -/
theorem table3_2_4 (q : ℕ) :
    rhombusTablePoly 2 4 q =
      8 * q ^ 13 + 54 * q ^ 12 + 84 * q ^ 11 + 32 * q ^ 10 + 16 * q ^ 9 + 38 * q ^ 8 +
      8 * q ^ 7 + 8 * q ^ 5 + 2 * q ^ 4 + 4 * q ^ 3 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 8 13, tm 54 12, tm 84 11, tm 32 10, tm 16 9, tm 38 8,
      tm 8 7, tm 8 5, tm 2 4, tm 4 3, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (2, 5)`: explicit polynomial form of `rhombusTablePoly 2 5 q`. -/
theorem table3_2_5 (q : ℕ) :
    rhombusTablePoly 2 5 q =
      30 * q ^ 16 + 140 * q ^ 15 + 102 * q ^ 14 + 84 * q ^ 13 + 70 * q ^ 12 + 32 * q ^ 10 +
      28 * q ^ 9 + 8 * q ^ 8 + 10 * q ^ 6 + 2 * q ^ 4 + 4 * q ^ 3 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 30 16, tm 140 15, tm 102 14, tm 84 13, tm 70 12, tm 32 10,
      tm 28 9, tm 8 8, tm 10 6, tm 2 4, tm 4 3, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (3, 1)`: explicit polynomial form of `rhombusTablePoly 3 1 q`. -/
theorem table3_3_1 (q : ℕ) :
    rhombusTablePoly 3 1 q =
      8 * q ^ 8 + 24 * q ^ 7 + 14 * q ^ 6 + 8 * q ^ 5 + 6 * q ^ 4 + 2 * q ^ 2 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 8 8, tm 24 7, tm 14 6, tm 8 5, tm 6 4, tm 2 2, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (3, 2)`: explicit polynomial form of `rhombusTablePoly 3 2 q`. -/
theorem table3_3_2 (q : ℕ) :
    rhombusTablePoly 3 2 q =
      8 * q ^ 10 + 40 * q ^ 9 + 30 * q ^ 8 + 20 * q ^ 7 + 16 * q ^ 6 + 8 * q ^ 4 +
      4 * q ^ 3 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 8 10, tm 40 9, tm 30 8, tm 20 7, tm 16 6, tm 8 4, tm 4 3, .const 2])
    (by decide) q

/-- Table 3 entry for `(n, m) = (3, 3)`: explicit polynomial form of `rhombusTablePoly 3 3 q`. -/
theorem table3_3_3 (q : ℕ) :
    rhombusTablePoly 3 3 q =
      32 * q ^ 12 + 72 * q ^ 11 + 48 * q ^ 10 + 48 * q ^ 9 + 18 * q ^ 8 + 8 * q ^ 7 +
      16 * q ^ 6 + 12 * q ^ 4 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 32 12, tm 72 11, tm 48 10, tm 48 9, tm 18 8, tm 8 7,
      tm 16 6, tm 12 4, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (3, 4)`: explicit polynomial form of `rhombusTablePoly 3 4 q`. -/
theorem table3_3_4 (q : ℕ) :
    rhombusTablePoly 3 4 q =
      32 * q ^ 15 + 128 * q ^ 14 + 120 * q ^ 13 + 66 * q ^ 12 + 64 * q ^ 11 + 24 * q ^ 10 +
      32 * q ^ 9 + 22 * q ^ 8 + 8 * q ^ 6 + 8 * q ^ 5 + 6 * q ^ 4 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 32 15, tm 128 14, tm 120 13, tm 66 12, tm 64 11, tm 24 10,
      tm 32 9, tm 22 8, tm 8 6, tm 8 5, tm 6 4, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (3, 5)`: explicit polynomial form of `rhombusTablePoly 3 5 q`. -/
theorem table3_3_5 (q : ℕ) :
    rhombusTablePoly 3 5 q =
      120 * q ^ 18 + 240 * q ^ 17 + 178 * q ^ 16 + 200 * q ^ 15 + 66 * q ^ 14 + 40 * q ^ 13 +
      70 * q ^ 12 + 24 * q ^ 11 + 52 * q ^ 10 + 8 * q ^ 9 + 18 * q ^ 6 + 6 * q ^ 4 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 120 18, tm 240 17, tm 178 16, tm 200 15, tm 66 14, tm 40 13,
      tm 70 12, tm 24 11, tm 52 10, tm 8 9, tm 18 6, tm 6 4, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (4, 1)`: explicit polynomial form of `rhombusTablePoly 4 1 q`. -/
theorem table3_4_1 (q : ℕ) :
    rhombusTablePoly 4 1 q =
      8 * q ^ 11 + 38 * q ^ 10 + 40 * q ^ 9 + 14 * q ^ 8 + 8 * q ^ 7 + 8 * q ^ 6 + 8 * q ^ 5 +
      2 * q ^ 2 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 8 11, tm 38 10, tm 40 9, tm 14 8, tm 8 7, tm 8 6, tm 8 5,
      tm 2 2, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (4, 2)`: explicit polynomial form of `rhombusTablePoly 4 2 q`. -/
theorem table3_4_2 (q : ℕ) :
    rhombusTablePoly 4 2 q =
      8 * q ^ 13 + 54 * q ^ 12 + 84 * q ^ 11 + 32 * q ^ 10 + 16 * q ^ 9 + 38 * q ^ 8 +
      8 * q ^ 7 + 8 * q ^ 5 + 2 * q ^ 4 + 4 * q ^ 3 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 8 13, tm 54 12, tm 84 11, tm 32 10, tm 16 9, tm 38 8,
      tm 8 7, tm 8 5, tm 2 4, tm 4 3, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (4, 3)`: explicit polynomial form of `rhombusTablePoly 4 3 q`. -/
theorem table3_4_3 (q : ℕ) :
    rhombusTablePoly 4 3 q =
      32 * q ^ 15 + 128 * q ^ 14 + 120 * q ^ 13 + 66 * q ^ 12 + 64 * q ^ 11 + 24 * q ^ 10 +
      32 * q ^ 9 + 22 * q ^ 8 + 8 * q ^ 6 + 8 * q ^ 5 + 6 * q ^ 4 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 32 15, tm 128 14, tm 120 13, tm 66 12, tm 64 11, tm 24 10,
      tm 32 9, tm 22 8, tm 8 6, tm 8 5, tm 6 4, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (4, 4)`: explicit polynomial form of `rhombusTablePoly 4 4 q`. -/
theorem table3_4_4 (q : ℕ) :
    rhombusTablePoly 4 4 q =
      32 * q ^ 18 + 184 * q ^ 17 + 290 * q ^ 16 + 128 * q ^ 15 + 64 * q ^ 14 + 160 * q ^ 13 +
      64 * q ^ 12 + 32 * q ^ 10 + 24 * q ^ 9 + 28 * q ^ 8 + 16 * q ^ 5 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 32 18, tm 184 17, tm 290 16, tm 128 15, tm 64 14, tm 160 13,
      tm 64 12, tm 32 10, tm 24 9, tm 28 8, tm 16 5, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (4, 5)`: explicit polynomial form of `rhombusTablePoly 4 5 q`. -/
theorem table3_4_5 (q : ℕ) :
    rhombusTablePoly 4 5 q =
      120 * q ^ 21 + 450 * q ^ 20 + 408 * q ^ 19 + 274 * q ^ 18 + 280 * q ^ 17 + 80 * q ^ 16 +
      128 * q ^ 15 + 134 * q ^ 14 + 32 * q ^ 13 + 30 * q ^ 12 + 40 * q ^ 11 + 30 * q ^ 10 +
      8 * q ^ 9 + 14 * q ^ 8 + 10 * q ^ 6 + 8 * q ^ 5 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 120 21, tm 450 20, tm 408 19, tm 274 18, tm 280 17, tm 80 16,
      tm 128 15, tm 134 14, tm 32 13, tm 30 12, tm 40 11, tm 30 10,
      tm 8 9, tm 14 8, tm 10 6, tm 8 5, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (5, 1)`: explicit polynomial form of `rhombusTablePoly 5 1 q`. -/
theorem table3_5_1 (q : ℕ) :
    rhombusTablePoly 5 1 q =
      30 * q ^ 14 + 80 * q ^ 13 + 52 * q ^ 12 + 40 * q ^ 11 + 22 * q ^ 10 + 10 * q ^ 8 +
      8 * q ^ 7 + 10 * q ^ 6 + 2 * q ^ 2 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 30 14, tm 80 13, tm 52 12, tm 40 11, tm 22 10, tm 10 8,
      tm 8 7, tm 10 6, tm 2 2, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (5, 2)`: explicit polynomial form of `rhombusTablePoly 5 2 q`. -/
theorem table3_5_2 (q : ℕ) :
    rhombusTablePoly 5 2 q =
      30 * q ^ 16 + 140 * q ^ 15 + 102 * q ^ 14 + 84 * q ^ 13 + 70 * q ^ 12 + 32 * q ^ 10 +
      28 * q ^ 9 + 8 * q ^ 8 + 10 * q ^ 6 + 2 * q ^ 4 + 4 * q ^ 3 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 30 16, tm 140 15, tm 102 14, tm 84 13, tm 70 12, tm 32 10,
      tm 28 9, tm 8 8, tm 10 6, tm 2 4, tm 4 3, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (5, 3)`: explicit polynomial form of `rhombusTablePoly 5 3 q`. -/
theorem table3_5_3 (q : ℕ) :
    rhombusTablePoly 5 3 q =
      120 * q ^ 18 + 240 * q ^ 17 + 178 * q ^ 16 + 200 * q ^ 15 + 66 * q ^ 14 + 40 * q ^ 13 +
      70 * q ^ 12 + 24 * q ^ 11 + 52 * q ^ 10 + 8 * q ^ 9 + 18 * q ^ 6 + 6 * q ^ 4 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 120 18, tm 240 17, tm 178 16, tm 200 15, tm 66 14, tm 40 13,
      tm 70 12, tm 24 11, tm 52 10, tm 8 9, tm 18 6, tm 6 4, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (5, 4)`: explicit polynomial form of `rhombusTablePoly 5 4 q`. -/
theorem table3_5_4 (q : ℕ) :
    rhombusTablePoly 5 4 q =
      120 * q ^ 21 + 450 * q ^ 20 + 408 * q ^ 19 + 274 * q ^ 18 + 280 * q ^ 17 + 80 * q ^ 16 +
      128 * q ^ 15 + 134 * q ^ 14 + 32 * q ^ 13 + 30 * q ^ 12 + 40 * q ^ 11 + 30 * q ^ 10 +
      8 * q ^ 9 + 14 * q ^ 8 + 10 * q ^ 6 + 8 * q ^ 5 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 120 21, tm 450 20, tm 408 19, tm 274 18, tm 280 17, tm 80 16,
      tm 128 15, tm 134 14, tm 32 13, tm 30 12, tm 40 11, tm 30 10,
      tm 8 9, tm 14 8, tm 10 6, tm 8 5, .const 2]) (by decide) q

/-- Table 3 entry for `(n, m) = (5, 5)`: explicit polynomial form of `rhombusTablePoly 5 5 q`. -/
theorem table3_5_5 (q : ℕ) :
    rhombusTablePoly 5 5 q =
      450 * q ^ 24 + 800 * q ^ 23 + 660 * q ^ 22 + 800 * q ^ 21 + 242 * q ^ 20 + 200 * q ^ 19 +
      300 * q ^ 18 + 160 * q ^ 17 + 220 * q ^ 16 + 80 * q ^ 15 + 110 * q ^ 12 + 8 * q ^ 11 +
      44 * q ^ 10 + 20 * q ^ 6 + 2 := by
  rw [rhombusTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 450 24, tm 800 23, tm 660 22, tm 800 21, tm 242 20, tm 200 19,
      tm 300 18, tm 160 17, tm 220 16, tm 80 15, tm 110 12, tm 8 11,
      tm 44 10, tm 20 6, .const 2]) (by decide) q

/-! ### 5. Table 4: Y-Poset Involution Polynomials -/

/-- Table 4 cardinality bridge: for any finite field `K` with `(2 : K) ≠ 0`, the number of
involutions in `IncidenceAlgebra K (YPoset n m l)` equals
`yPosetTablePoly n m l (Fintype.card K)`. -/
theorem table4_yPoset_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (n m l : ℕ) :
    Fintype.card {g : IncidenceAlgebra K (YPoset n m l) // g ^ 2 = 1} =
      yPosetTablePoly n m l (Fintype.card K) :=
  yPoset_involutions_card h2 n m l

/-- Table 4 entry for `(n, m, l) = (1, 1, 1)`: explicit polynomial form of
`yPosetTablePoly 1 1 1 q`. -/
theorem table4_1_1_1 (q : ℕ) :
    yPosetTablePoly 1 1 1 q = 2 * q ^ 2 + 4 * q + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 2 2, .mul (.const 4) .var, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (1, 1, 2)`: explicit polynomial form of
`yPosetTablePoly 1 1 2 q`. -/
theorem table4_1_1_2 (q : ℕ) :
    yPosetTablePoly 1 1 2 q = 6 * q ^ 3 + 6 * q ^ 2 + 2 * q + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 6 3, tm 6 2, .mul (.const 2) .var, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (1, 2, 1)`: explicit polynomial form of
`yPosetTablePoly 1 2 1 q`. -/
theorem table4_1_2_1 (q : ℕ) :
    yPosetTablePoly 1 2 1 q = 6 * q ^ 3 + 6 * q ^ 2 + 2 * q + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 6 3, tm 6 2, .mul (.const 2) .var, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (1, 2, 2)`: explicit polynomial form of
`yPosetTablePoly 1 2 2 q`. -/
theorem table4_1_2_2 (q : ℕ) :
    yPosetTablePoly 1 2 2 q = 18 * q ^ 4 + 12 * q ^ 2 + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm (e₂ := polyOf [tm 18 4, tm 12 2, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (1, 1, 3)`: explicit polynomial form of
`yPosetTablePoly 1 1 3 q`. -/
theorem table4_1_1_3 (q : ℕ) :
    yPosetTablePoly 1 1 3 q = 6 * q ^ 5 + 14 * q ^ 4 + 8 * q ^ 3 + 2 * q + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 6 5, tm 14 4, tm 8 3, .mul (.const 2) .var, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (1, 3, 1)`: explicit polynomial form of
`yPosetTablePoly 1 3 1 q`. -/
theorem table4_1_3_1 (q : ℕ) :
    yPosetTablePoly 1 3 1 q = 6 * q ^ 5 + 14 * q ^ 4 + 8 * q ^ 3 + 2 * q + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 6 5, tm 14 4, tm 8 3, .mul (.const 2) .var, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (2, 1, 1)`: explicit polynomial form of
`yPosetTablePoly 2 1 1 q`. -/
theorem table4_2_1_1 (q : ℕ) :
    yPosetTablePoly 2 1 1 q = 2 * q ^ 4 + 8 * q ^ 3 + 4 * q ^ 2 + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm (e₂ := polyOf [tm 2 4, tm 8 3, tm 4 2, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (2, 1, 2)`: explicit polynomial form of
`yPosetTablePoly 2 1 2 q`. -/
theorem table4_2_1_2 (q : ℕ) :
    yPosetTablePoly 2 1 2 q =
      2 * q ^ 6 + 12 * q ^ 5 + 10 * q ^ 4 + 4 * q ^ 3 + 2 * q ^ 2 + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 2 6, tm 12 5, tm 10 4, tm 4 3, tm 2 2, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (2, 2, 1)`: explicit polynomial form of
`yPosetTablePoly 2 2 1 q`. -/
theorem table4_2_2_1 (q : ℕ) :
    yPosetTablePoly 2 2 1 q =
      2 * q ^ 6 + 12 * q ^ 5 + 10 * q ^ 4 + 4 * q ^ 3 + 2 * q ^ 2 + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 2 6, tm 12 5, tm 10 4, tm 4 3, tm 2 2, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (2, 2, 2)`: explicit polynomial form of
`yPosetTablePoly 2 2 2 q`. -/
theorem table4_2_2_2 (q : ℕ) :
    yPosetTablePoly 2 2 2 q =
      2 * q ^ 8 + 16 * q ^ 7 + 24 * q ^ 6 + 8 * q ^ 5 + 4 * q ^ 4 + 8 * q ^ 3 + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 2 8, tm 16 7, tm 24 6, tm 8 5, tm 4 4, tm 8 3, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (3, 1, 1)`: explicit polynomial form of
`yPosetTablePoly 3 1 1 q`. -/
theorem table4_3_1_1 (q : ℕ) :
    yPosetTablePoly 3 1 1 q = 8 * q ^ 6 + 12 * q ^ 5 + 6 * q ^ 4 + 4 * q ^ 3 + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 8 6, tm 12 5, tm 6 4, tm 4 3, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (3, 1, 3)`: explicit polynomial form of
`yPosetTablePoly 3 1 3 q`. -/
theorem table4_3_1_3 (q : ℕ) :
    yPosetTablePoly 3 1 3 q =
      2 * q ^ 12 + 24 * q ^ 11 + 42 * q ^ 10 + 26 * q ^ 9 + 12 * q ^ 8 + 6 * q ^ 7 + 6 * q ^ 6 +
      6 * q ^ 5 + 2 * q ^ 3 + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 2 12, tm 24 11, tm 42 10, tm 26 9, tm 12 8, tm 6 7, tm 6 6,
      tm 6 5, tm 2 3, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (3, 3, 1)`: explicit polynomial form of
`yPosetTablePoly 3 3 1 q`. -/
theorem table4_3_3_1 (q : ℕ) :
    yPosetTablePoly 3 3 1 q =
      2 * q ^ 12 + 24 * q ^ 11 + 42 * q ^ 10 + 26 * q ^ 9 + 12 * q ^ 8 + 6 * q ^ 7 + 6 * q ^ 6 +
      6 * q ^ 5 + 2 * q ^ 3 + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 2 12, tm 24 11, tm 42 10, tm 26 9, tm 12 8, tm 6 7, tm 6 6,
      tm 6 5, tm 2 3, .const 2]) (by decide) q

/-- Table 4 entry for `(n, m, l) = (3, 3, 3)`: explicit polynomial form of
`yPosetTablePoly 3 3 3 q`. -/
theorem table4_3_3_3 (q : ℕ) :
    yPosetTablePoly 3 3 3 q =
      2 * q ^ 18 + 12 * q ^ 17 + 72 * q ^ 16 + 144 * q ^ 15 + 108 * q ^ 14 + 36 * q ^ 13 +
      36 * q ^ 12 + 48 * q ^ 11 + 18 * q ^ 10 + 4 * q ^ 9 + 18 * q ^ 8 + 12 * q ^ 5 + 2 := by
  rw [yPosetTablePoly_eq_eval]
  exact PolyExpr.eq_of_norm
    (e₂ := polyOf [tm 2 18, tm 12 17, tm 72 16, tm 144 15, tm 108 14, tm 36 13,
      tm 36 12, tm 48 11, tm 18 10, tm 4 9, tm 18 8, tm 12 5, .const 2]) (by decide) q

/-! ### 6. Table Discrepancy Counterexample Witnesses -/

/-- Witness for the Table 2 discrepancy at `m = 12`, `q = 3`: the true star-branch polynomial
evaluates to `203517277347030338768896`, whereas the printed polynomial with `1224 * q ^ 40`
evaluates to `202751344423109752254433`. -/
theorem erratum_table2_counterexample :
    starBranchPoly 12 3 = 203517277347030338768896 ∧
      1716 * 3 ^ 42 + 1224 * 3 ^ 40 + 715 * 3 ^ 36 + 286 * 3 ^ 30 +
        78 * 3 ^ 22 + 13 * 3 ^ 12 + 1 = 202751344423109752254433 ∧
      starBranchPoly 12 3 ≠
        1716 * 3 ^ 42 + 1224 * 3 ^ 40 + 715 * 3 ^ 36 + 286 * 3 ^ 30 +
          78 * 3 ^ 22 + 13 * 3 ^ 12 + 1 := by
  rw [table2_m12 3]
  decide

/-- Witness at `q = 3` for all seven discrepant Table 3 entries `(1, 1)`, `(2, 3)`, `(3, 2)`,
`(3, 4)`, `(4, 3)`, `(4, 4)`, and `(5, 5)`, pairing the exact `rhombusTablePoly n m 3` values
with inequality against the printed polynomials at `q = 3`. -/
theorem erratum_table3_counterexamples :
    (rhombusTablePoly 1 1 3 = 416 ∧
      rhombusTablePoly 1 1 3 ≠ 2 * 3 ^ 4 + 8 * 3 ^ 3 + 4 * 3 ^ 2 + 1) ∧
    (rhombusTablePoly 2 3 3 = 1512704 ∧
      rhombusTablePoly 2 3 3 ≠
        8 * 3 ^ 10 + 40 * 3 ^ 9 + 30 * 3 ^ 8 + 20 * 3 ^ 7 + 16 * 3 ^ 6 + 8 * 3 ^ 4 + 2) ∧
    (rhombusTablePoly 3 2 3 = 1512704 ∧
      rhombusTablePoly 3 2 3 ≠
        8 * 3 ^ 10 + 40 * 3 ^ 9 + 30 * 3 ^ 8 + 20 * 3 ^ 7 + 16 * 3 ^ 6 + 8 * 3 ^ 4 + 2) ∧
    (rhombusTablePoly 3 4 3 = 1311315968 ∧
      rhombusTablePoly 3 4 3 ≠
        32 * 3 ^ 15 + 126 * 3 ^ 14 + 120 * 3 ^ 13 + 66 * 3 ^ 12 + 64 * 3 ^ 11 +
          26 * 3 ^ 10 + 32 * 3 ^ 9 + 20 * 3 ^ 8 + 8 * 3 ^ 6 + 8 * 3 ^ 5 + 8 * 3 ^ 4 + 2) ∧
    (rhombusTablePoly 4 3 3 = 1311315968 ∧
      rhombusTablePoly 4 3 3 ≠
        32 * 3 ^ 15 + 126 * 3 ^ 14 + 120 * 3 ^ 13 + 66 * 3 ^ 12 + 64 * 3 ^ 11 +
          26 * 3 ^ 10 + 32 * 3 ^ 9 + 20 * 3 ^ 8 + 8 * 3 ^ 6 + 8 * 3 ^ 5 + 8 * 3 ^ 4 + 2) ∧
    (rhombusTablePoly 4 4 3 = 51077218304 ∧
      rhombusTablePoly 4 4 3 ≠
        32 * 3 ^ 18 + 184 * 3 ^ 17 + 290 * 3 ^ 16 + 128 * 3 ^ 15 + 64 * 3 ^ 14 +
          160 * 3 ^ 13 + 64 * 3 ^ 12 + 32 * 3 ^ 10 + 24 * 3 ^ 9 + 28 * 3 ^ 8 +
          8 * 3 ^ 5 + 2) ∧
    (rhombusTablePoly 5 5 3 = 232711439753216 ∧
      rhombusTablePoly 5 5 3 ≠
        480 * 3 ^ 24 + 840 * 3 ^ 23 + 620 * 3 ^ 22 + 840 * 3 ^ 21 + 202 * 3 ^ 20 +
          200 * 3 ^ 19 + 460 * 3 ^ 18 + 220 * 3 ^ 16 + 8 * 3 ^ 15 + 40 * 3 ^ 13 +
          70 * 3 ^ 12 + 48 * 3 ^ 11 + 4 * 3 ^ 10 + 20 * 3 ^ 6 + 2) := by
  rw [table3_1_1 3, table3_2_3 3, table3_3_2 3, table3_3_4 3, table3_4_3 3,
    table3_4_4 3, table3_5_5 3]
  decide

end Papers.arxiv_1907_06805
