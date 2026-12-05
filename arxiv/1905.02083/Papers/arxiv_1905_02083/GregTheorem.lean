module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Randazzo, "Arboretum for a
   generalization of Ramanujan polynomials", arXiv:1905.02083, https://arxiv.org/abs/1905.02083.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_02083.GregInsertion
public import Papers.arxiv_1905_02083.Polynomials

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Greg Tree Expansion of Shifted Generalized Ramanujan Polynomials

This module proves Section 3 of Lucas Randazzo, *"Arboretum for a generalization of Ramanujan
polynomials"* (`arXiv:1905.02083v1`), establishing the four-variable Greg tree generating function
for $R_n(x, y, z, t)$, its specialization to the Greg tree polynomials $H_n(y)$ and double
factorials $(2n - 1)!! (y + 1)^n$, and the characterization of phylogenetic Greg trees giving the
Ward-number specialization $R_n(0, y, 0, 0)$ and the trivalent count $(2n - 3)!!$.

## Main declarations

- `gregWeight`, `gregWeight_def`, `gregWeight_apply`, `gregWeight_gregInsert_eq_of_stats`
- `sum_gregInsertChoice_gregWeight`
- `shiftGenRamanujanPoly_eq_sum_gregTree`
- `gregTreePoly_eq_sum_gregTree`
- `shiftGenRamanujanPoly_eval_doubleFactorial_gregTree`
- `phylogenetic_gregTree_iff`, `shiftGenRamanujanPoly_eval_ward_gregTree`,
  `card_trivalent_phylogenetic_gregTree`

## Source correspondence

- `greg.tex`:
  - Section 2 (Proposition 2.7, Eq. (5), first equality, `greg.tex:209`):
    `gregTreePoly_eq_sum_gregTree`.
  - Section 2 (`greg.tex:222`, double-factorial specialization):
    `shiftGenRamanujanPoly_eval_doubleFactorial_gregTree`.
  - Section 3 (Theorem 3.1, Eq. (8), `greg.tex:257-319`):
    `gregWeight`, `sum_gregInsertChoice_gregWeight`, `shiftGenRamanujanPoly_eq_sum_gregTree`.
  - Section 3 (`greg.tex:321`, phylogenetic Greg trees, Ward numbers, and trivalent faces):
    `phylogenetic_gregTree_iff`, `shiftGenRamanujanPoly_eval_ward_gregTree`,
    `card_trivalent_phylogenetic_gregTree`.

## Formalization notes

None for the definitions and theorems formalized in this module (using the corrected Greg tree
polynomials `gregTreePoly` and `R_n(1, y, 1, 1) = H_{n+1}(y)` from `Polynomials.lean`).
-/

public section

namespace Papers.arxiv_1905_02083

open Finset MvPolynomial

/-! ### 1. Monomial Weight and Insertion Recurrence -/

section WeightAndInsertion

/-- Four-variable monomial weight of a Greg tree of size `n + 1` in `MvPolynomial (Fin 4) ℤ`. -/
noncomputable def gregWeight {n : ℕ} (T : GregTree (n + 1)) : MvPolynomial (Fin 4) ℤ :=
  X 1 ^ T.unl * X 3 ^ T.impp * X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1)

/-- Unapplied definitional characterization of `gregWeight`. -/
theorem gregWeight_def (n : ℕ) :
    (@gregWeight n) = fun T : GregTree (n + 1) ↦
      X 1 ^ T.unl * X 3 ^ T.impp * X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1) := by
  rfl

/-- Applied characterization of `gregWeight`. -/
@[simp, grind =]
theorem gregWeight_apply {n : ℕ} (T : GregTree (n + 1)) :
    gregWeight T =
      X 1 ^ T.unl * X 3 ^ T.impp * X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1) := by
  rfl

/-- Weight transformation under a Greg insertion step with prescribed statistic shifts. -/
theorem gregWeight_gregInsert_eq_of_stats {n : ℕ} (hn : 1 ≤ n) {T : GregTree (n + 1)}
    {T' : GregTree (n + 2)} (du su dp dd dl : ℕ)
    (hsu : su ≤ T.unl + du) (hddl : dd ≤ dl)
    (hu : T'.unl = T.unl + du - su) (hp : T'.impp = T.impp + dp)
    (hd : T'.degRoot = T.degRoot + dd) (hl : T'.lead = T.lead + dl) :
    X 1 ^ su * gregWeight T' =
      X 1 ^ du * X 3 ^ dp * X 0 ^ dd * X 2 ^ (dl - dd) * gregWeight T := by
  have hd1 : 1 ≤ T.degRoot := T.one_le_degRoot (by omega)
  have hdl : T.degRoot + 1 ≤ T.lead := T.degRoot_add_one_le_lead
  have hdeg_sub : T.degRoot + dd - 1 = (T.degRoot - 1) + dd := by omega
  have hlead_sub : T.lead + dl - (T.degRoot + dd) - 1 = (T.lead - T.degRoot - 1) + (dl - dd) := by
    omega
  rw [gregWeight_apply, gregWeight_apply, hu, hp, hd, hl, hdeg_sub, hlead_sub]
  have hsu' : su + (T.unl + du - su) = T.unl + du := Nat.add_sub_cancel' hsu
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, hsu', pow_add, pow_add, pow_add,
    pow_add]
  ac_rfl

private theorem gregWeight_step {n : ℕ} (hn : 1 ≤ n) {T : GregTree (n + 1)}
    {T' : GregTree (n + 2)} (du dp dd dl : ℕ) (hddl : dd ≤ dl)
    (hu : T'.unl = T.unl + du) (hp : T'.impp = T.impp + dp)
    (hd : T'.degRoot = T.degRoot + dd) (hl : T'.lead = T.lead + dl) :
    gregWeight T' = X 1 ^ du * X 3 ^ dp * X 0 ^ dd * X 2 ^ (dl - dd) * gregWeight T := by
  have h := gregWeight_gregInsert_eq_of_stats hn du 0 dp dd dl (Nat.zero_le _) hddl
    (by simpa using hu) hp hd hl
  simpa using h

private theorem pderiv_one_X_pow (i : Fin 4) (hi : i ≠ 1) (k : ℕ) :
    pderiv 1 (X i ^ k : MvPolynomial (Fin 4) ℤ) = 0 := by
  rw [pderiv_pow, pderiv_X_of_ne hi, mul_zero]

private theorem pderiv_one_gregWeight {n : ℕ} (T : GregTree (n + 1)) :
    pderiv 1 (gregWeight T) =
      C (T.unl : ℤ) * X 1 ^ (T.unl - 1) * X 3 ^ T.impp * X 0 ^ (T.degRoot - 1) *
        X 2 ^ (T.lead - T.degRoot - 1) := by
  rw [gregWeight_apply, pderiv_mul, pderiv_mul, pderiv_mul, pderiv_pow, pderiv_X_self, mul_one,
    pderiv_one_X_pow 3 (by decide), pderiv_one_X_pow 0 (by decide),
    pderiv_one_X_pow 2 (by decide)]
  simp only [mul_zero, add_zero, ← map_natCast (C : ℤ →+* MvPolynomial (Fin 4) ℤ)]

private theorem X_one_mul_pderiv_one_gregWeight {n : ℕ} (T : GregTree (n + 1)) :
    X 1 * pderiv 1 (gregWeight T) = C (T.unl : ℤ) * gregWeight T := by
  rw [pderiv_one_gregWeight, gregWeight_apply]
  cases hu : T.unl with
  | zero => simp
  | succ u =>
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ']
    ring

private theorem gregWeight_op4 {n : ℕ} {T : GregTree (n + 1)} (k : Fin T.unl) :
    gregWeight
        (gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inl k)))))) =
      X 3 * (X 1 ^ (T.unl - 1) * X 3 ^ T.impp * X 0 ^ (T.degRoot - 1) *
        X 2 ^ (T.lead - T.degRoot - 1)) := by
  have hs := gregInsert_op4_stats T k
  dsimp only at hs
  simp only [gregWeight_apply, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, pow_succ']
  ring

/-- Weighted sum over all insertion choices on `T : GregTree (n + 1)` matching the differential
recurrence operator for `shiftGenRamanujanPoly`. -/
theorem sum_gregInsertChoice_gregWeight {n : ℕ} (hn : 1 ≤ n) (T : GregTree (n + 1)) :
    (∑ ch : GregInsertChoice n T, gregWeight (gregInsert T ch)) =
      (X 0 + C (n : ℤ) * X 2 + (X 1 + X 3) * C (n : ℤ)) * gregWeight T +
        (X 1 + X 3) * (X 1 + 1) * pderiv 1 (gregWeight T) := by
  rw [Fintype.sum_equiv (gregInsertChoiceEquivSum n T) _
    (fun s ↦ gregWeight (gregInsert T ((gregInsertChoiceEquivSum n T).symm s)))
    (fun ch ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  have hw1 :
      gregWeight (gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inl ()))) =
        X 0 * gregWeight T := by
    have hs := gregInsert_op1_stats T
    dsimp only at hs
    simpa using gregWeight_step hn 0 0 1 1 le_rfl hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hw2 : ∀ j : NonRootLab (n + 1),
      gregWeight (gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inr (.inl j)))) =
        X 2 * gregWeight T := fun j ↦ by
    have hs := gregInsert_op2_stats T j
    dsimp only at hs
    simpa using gregWeight_step hn 0 0 0 1 (Nat.zero_le _) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hw3 : ∀ k : Fin T.unl,
      gregWeight
          (gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inl k))))) =
        gregWeight T := fun k ↦ by
    have hs := gregInsert_op3_stats T k
    dsimp only at hs
    rw [gregWeight_step hn 0 0 0 0 le_rfl hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]
    simp
  have hw5 : ∀ j : NonRootLab (n + 1),
      gregWeight
          (gregInsert T
            ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inl j))))))) =
        X 3 * gregWeight T := fun j ↦ by
    have hs := gregInsert_op5_stats T j
    dsimp only at hs
    simpa using gregWeight_step hn 0 1 0 0 le_rfl hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hw6 : ∀ k : Fin T.unl,
      gregWeight
          (gregInsert T
            ((gregInsertChoiceEquivSum n T).symm
              (.inr (.inr (.inr (.inr (.inr (.inl k)))))))) =
        X 3 * gregWeight T := fun k ↦ by
    have hs := gregInsert_op6_stats T k
    dsimp only at hs
    simpa using gregWeight_step hn 0 1 0 0 le_rfl hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hw7 : ∀ j : NonRootLab (n + 1),
      gregWeight
          (gregInsert T
            ((gregInsertChoiceEquivSum n T).symm
              (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))) =
        X 1 * gregWeight T := fun j ↦ by
    have hs := gregInsert_op7_stats T j
    dsimp only at hs
    simpa using gregWeight_step hn 1 0 0 0 le_rfl hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hw8 : ∀ k : Fin T.unl,
      gregWeight
          (gregInsert T
            ((gregInsertChoiceEquivSum n T).symm
              (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))))) =
        X 1 * gregWeight T := fun k ↦ by
    have hs := gregInsert_op8_stats T k
    dsimp only at hs
    simpa using gregWeight_step hn 1 0 0 0 le_rfl hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  simp_rw [hw1, hw2, hw3, gregWeight_op4, hw5, hw6, hw7, hw8]
  simp only [Finset.sum_const, Finset.card_univ, card_nonRootLab, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((n : ℕ) : MvPolynomial (Fin 4) ℤ) = C (n : ℤ) := by rw [← map_natCast C]
  have hucast : ((T.unl : ℕ) : MvPolynomial (Fin 4) ℤ) = C (T.unl : ℤ) := by
    rw [← map_natCast C]
  have hsum3 : C (T.unl : ℤ) * gregWeight T = X 1 * pderiv 1 (gregWeight T) :=
    (X_one_mul_pderiv_one_gregWeight T).symm
  have hsum4 :
      C (T.unl : ℤ) *
          (X 3 * (X 1 ^ (T.unl - 1) * X 3 ^ T.impp * X 0 ^ (T.degRoot - 1) *
            X 2 ^ (T.lead - T.degRoot - 1))) =
        X 3 * pderiv 1 (gregWeight T) := by
    rw [pderiv_one_gregWeight]; ring
  have hsum6 : C (T.unl : ℤ) * (X 3 * gregWeight T) = X 3 * (X 1 * pderiv 1 (gregWeight T)) := by
    rw [mul_left_comm, hsum3]
  have hsum8 : C (T.unl : ℤ) * (X 1 * gregWeight T) = X 1 * (X 1 * pderiv 1 (gregWeight T)) := by
    rw [mul_left_comm, hsum3]
  rw [hcast, hucast, hsum3, hsum4, hsum6, hsum8]
  ring

end WeightAndInsertion

/-! ### 2. Greg Tree Expansion of `R_n`, `H_n`, and Double-Factorial Specialization -/

section MainTheoremOne

private theorem rawGregTree_two_stats (R : RawGregTree 2) :
    R.unl = 0 ∧ R.impp = 0 ∧ R.degRoot = 1 ∧ R.lead = 2 := by
  have hunl : R.unl = 0 := gregTree_unlabelled_eq_zero_of_le_two R.isTree R.deg_ge_three le_rfl
  have hall_lead : ∀ i : LabVert 2, R.isLeading i := fun i ↦ by
    have hi := i.2
    rcases show i.1 = 1 ∨ i.1 = 2 by omega with h1 | h2
    · exact (congrArg R.isLeading (Subtype.ext h1 : i = rootVert R.one_le)).mpr R.isLeading_root
    · exact (congrArg R.isLeading (Subtype.ext h2 : i = ⟨2, by omega, le_rfl⟩)).mpr
        (R.isLeading_two le_rfl)
  have hlead : R.lead = 2 := by
    rw [R.lead_eq_ncard, show {i : LabVert 2 | R.isLeading i} = Set.univ from
      Set.eq_univ_iff_forall.mpr hall_lead, Set.ncard_univ, Nat.card_eq_fintype_card, card_labVert]
  have himpp : R.impp = 0 := by
    rw [R.impp_eq_ncard_labVert,
      show {i : LabVert 2 | R.isImproperParent (.inl i)} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun i ↦
          R.not_isImproperParent_of_isLeading (hall_lead i),
      Set.ncard_empty]
  have hd1 := R.one_le_degRoot le_rfl
  have hdl := R.degRoot_add_one_le_lead
  exact ⟨hunl, himpp, by omega, hlead⟩

/-- Greg tree generating function for the shifted generalized Ramanujan polynomials `R_n`. -/
theorem shiftGenRamanujanPoly_eq_sum_gregTree {n : ℕ} (hn : 1 ≤ n) :
    shiftGenRamanujanPoly n =
      ∑ T : GregTree (n + 1),
        X 1 ^ T.unl * X 3 ^ T.impp * X 0 ^ (T.degRoot - 1) *
          X 2 ^ (T.lead - T.degRoot - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [shiftGenRamanujanPoly_one]
    change (1 : MvPolynomial (Fin 4) ℤ) = ∑ T : GregTree 2, _
    rw [Fintype.sum_unique]
    induction (default : GregTree 2) using GregTree.ind with
    | h R =>
      obtain ⟨h1, h2, h3, h4⟩ := rawGregTree_two_stats R
      simp [h1, h2, h3, h4]
  | succ n hn ih =>
    rw [shiftGenRamanujanPoly_succ hn, ih]
    simp_rw [← gregWeight_apply]
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum_sigma :
        (∑ T : GregTree (n + 1),
            ((X 0 + C (n : ℤ) * X 2 + (X 1 + X 3) * C (n : ℤ)) * gregWeight T +
              (X 1 + X 3) * (X 1 + 1) * pderiv 1 (gregWeight T))) =
          ∑ p : (Σ T : GregTree (n + 1), GregInsertChoice n T),
            gregWeight (gregInsert p.1 p.2) := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun T _ ↦ (sum_gregInsertChoice_gregWeight hn T).symm
    rw [hsum_sigma]
    exact Fintype.sum_equiv (gregInsertEquiv n)
      (fun p ↦ gregWeight (gregInsert p.1 p.2))
      (fun T' ↦ gregWeight T')
      (fun p ↦ by simp [gregInsertEquiv_apply])

/-- Greg tree generating function for the Greg tree polynomials `H_n(y)`. -/
theorem gregTreePoly_eq_sum_gregTree {n : ℕ} (hn : 1 ≤ n) :
    gregTreePoly n = ∑ T : GregTree n, Polynomial.X ^ T.unl := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [gregTreePoly_one]
      change (1 : Polynomial ℤ) = ∑ T : GregTree 1, Polynomial.X ^ T.unl
      rw [Fintype.sum_unique, (default : GregTree 1).unl_eq_zero_of_le_two (by decide)]
      simp
    | succ k =>
      have hm : 1 ≤ k + 1 := Nat.succ_pos k
      rw [← shiftGenRamanujanPoly_eval_one_one hm, shiftGenRamanujanPoly_eq_sum_gregTree hm]
      simp only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.cons_val_three, one_pow, mul_one]

/-- Combinatorial Greg tree interpretation of `R_{n+1}(0, y, 0, 1) = (2n - 1)!! (y + 1)^n`. -/
theorem shiftGenRamanujanPoly_eval_doubleFactorial_gregTree {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.doubleFactorial (2 * n - 1) : ℕ) : ℤ) • (Polynomial.X + 1 : Polynomial ℤ) ^ n =
      ∑ T ∈ Finset.univ.filter (fun T : GregTree (n + 2) ↦
          T.degRoot = 1 ∧ T.lead = 2),
        Polynomial.X ^ T.unl := by
  rw [← shiftGenRamanujanPoly_eval_doubleFactorial hn,
    shiftGenRamanujanPoly_eq_sum_gregTree (by omega : 1 ≤ n + 1)]
  simp only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three, one_pow, mul_one]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hd1 : 1 ≤ T.degRoot := T.one_le_degRoot (by omega)
  have hdl : T.degRoot + 1 ≤ T.lead := T.degRoot_add_one_le_lead
  by_cases hcond : T.degRoot = 1 ∧ T.lead = 2
  · simp [hcond]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    by_cases hd : T.degRoot = 1
    · have hl : T.lead ≠ 2 := fun h ↦ hcond ⟨hd, h⟩
      rw [show (0 : Polynomial ℤ) ^ (T.lead - T.degRoot - 1) = 0 from
        zero_pow (by omega), mul_zero]
    · rw [show (0 : Polynomial ℤ) ^ (T.degRoot - 1) = 0 from zero_pow (by omega), mul_zero,
        zero_mul]

end MainTheoremOne

/-! ### 3. Phylogenetic Greg Trees, Ward Numbers, and Trivalent Trees -/

section PhylogeneticTrees

private theorem takeWhile_append_eq_left {α : Type*} (p : α → Bool) (A B : List α)
    (hA : ∀ x ∈ A, p x = true) (hB : B ≠ []) (hhead : p (B.head hB) = false) :
    (A ++ B).takeWhile p = A := by
  induction A with
  | nil =>
    cases B with
    | nil => exact absurd rfl hB
    | cons y ys => simp [show p y = false from hhead]
  | cons x xs ih =>
    have hx : p x = true := hA x List.mem_cons_self
    simp only [List.cons_append, List.takeWhile_cons, hx, ↓reduceIte]
    exact congrArg (x :: ·) (ih fun z hz ↦ hA z (List.mem_cons_of_mem x hz))

private theorem rawGregTree_gapHead_betaVert {n : ℕ} (R : RawGregTree (n + 1))
    {c : GregVert (n + 1) R.unl} (hc_ne : c ≠ R.root)
    (hpar : ∃ p : LabVert (n + 1), R.parent c = .inl p ∧ p.1 < R.beta c) :
    R.gapHead (R.betaVert c) = c ∧ R.isLeading (R.betaVert c) := by
  obtain ⟨p, hp_eq, hp_lt⟩ := hpar
  let k := R.betaVert c
  have hc_anc : R.isTree.IsAncestor R.root c (.inl k) :=
    (R.mem_descendants_iff).mp (R.inl_betaVert_mem_descendants c)
  have hL_eq :
      (R.isTree.uniquePath R.root (.inl k)).support =
        (R.isTree.uniquePath R.root (R.parent c)).support ++
          (R.isTree.uniquePath c (.inl k)).support := by
    have hsupp :=
      congrArg SimpleGraph.Walk.support (R.isTree.uniquePath_append_of_mem_support hc_anc)
    rw [SimpleGraph.Walk.support_append, R.support_uniquePath_append_parent hc_ne,
      List.append_assoc] at hsupp
    have htail : c :: (R.isTree.uniquePath c (.inl k)).support.tail =
        (R.isTree.uniquePath c (.inl k)).support := by
      have hne := SimpleGraph.Walk.support_ne_nil (R.isTree.uniquePath c (.inl k))
      have hhead := SimpleGraph.Walk.head_support (R.isTree.uniquePath c (.inl k))
      cases hs : (R.isTree.uniquePath c (.inl k)).support with
      | nil => exact absurd hs hne
      | cons z zs =>
        have hz : z = c := by simpa [hs] using hhead
        subst hz
        rfl
    simpa [htail] using hsupp.symm
  let pred : GregVert (n + 1) R.unl → Bool :=
    Sum.elim (fun j ↦ decide (k.1 ≤ j.1)) (fun _ ↦ true)
  have hA : ∀ x ∈ (R.isTree.uniquePath c (.inl k)).support.reverse, pred x = true := fun x hx ↦ by
    rw [List.mem_reverse] at hx
    have hcx : R.isTree.IsAncestor R.root c x := by
      have := R.isTree.isAncestor_iff_dist_add_dist_eq.mp hc_anc
      have := R.isTree.dist_add_dist_eq_of_mem_uniquePath_support hx
      have := R.isTree.connected.dist_triangle (u := R.root) (v := c) (w := x)
      have := R.isTree.connected.dist_triangle (u := R.root) (v := x) (w := .inl k)
      exact R.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    rcases x with j | _
    · exact decide_eq_true (R.beta_le_of_mem_descendants ((R.mem_descendants_iff).mpr hcx))
    · rfl
  have hB_ne : (R.isTree.uniquePath R.root (R.parent c)).support.reverse ≠ [] :=
    List.reverse_ne_nil_iff.mpr (SimpleGraph.Walk.support_ne_nil _)
  have hB_head :
      pred ((R.isTree.uniquePath R.root (R.parent c)).support.reverse.head hB_ne) = false := by
    rw [List.head_reverse, SimpleGraph.Walk.getLast_support, hp_eq]
    change decide (R.beta c ≤ p.1) = false
    exact decide_eq_false (not_le.mpr hp_lt)
  have hgap : R.gap k = (R.isTree.uniquePath c (.inl k)).support := by
    rw [R.gap_def]
    change (((R.isTree.uniquePath R.root (.inl k)).support.reverse).takeWhile pred).reverse = _
    rw [hL_eq, List.reverse_append, takeWhile_append_eq_left pred _ _ hA hB_ne hB_head,
      List.reverse_reverse]
  have hhead : R.gapHead k = c := by
    apply Option.some.inj
    rw [R.gapHead_def, ← List.head?_eq_some_head (R.gap_ne_nil k), hgap,
      List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _), SimpleGraph.Walk.head_support]
  refine ⟨hhead, ?_⟩
  rw [R.isLeading_iff, hhead]
  rfl

private theorem rawGregTree_two_phylogenetic (R : RawGregTree 2) :
    (R.degRoot = 1 ∧ R.impp = 0 ∧ R.lead = 2) ∧
      ∀ i : LabVert 2, (R.graph.neighborSet (.inl i)).ncard = 1 := by
  obtain ⟨hunl, himpp, hdeg, hlead⟩ := rawGregTree_two_stats R
  refine ⟨⟨hdeg, himpp, hlead⟩, fun i ↦ ?_⟩
  by_cases hir : i = rootVert R.one_le
  · rw [hir, ← R.root_eq_inl, ← R.degRoot_eq_ncard_neighborSet, hdeg]
  · have hi_ne : (.inl i : GregVert 2 R.unl) ≠ R.root := by
      rw [R.root_eq_inl]
      exact fun h ↦ hir (Sum.inl.inj h)
    rw [R.ncard_neighborSet_eq_one_add_card_children hi_ne]
    have hch : R.children (.inl i) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [R.mem_children_iff_parent] at hv
      rcases v with j | k
      · have hj1 : j.1 ≠ 1 := fun h ↦
          hv.1 (by rw [R.root_eq_inl]; exact congrArg Sum.inl (Subtype.ext h))
        have hi1 : i.1 ≠ 1 := fun h ↦ hir (Subtype.ext h)
        have hji : j = i := Subtype.ext (by have := j.2; have := i.2; omega)
        rw [hji] at hv
        exact R.parent_ne_self_of_ne_root hi_ne hv.2
      · exact Fin.elim0 (hunl ▸ k)
    rw [hch, Finset.card_empty, add_zero]

private theorem rawGregTree_phylogenetic_iff {n : ℕ} (hn : 1 ≤ n) (R : RawGregTree (n + 1)) :
    (R.degRoot = 1 ∧ R.impp = 0 ∧ R.lead = 2) ↔
      ∀ i : LabVert (n + 1), (R.graph.neighborSet (.inl i)).ncard = 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨h1, h2⟩ := rawGregTree_two_phylogenetic R
    exact iff_of_true h1 h2
  · let r := rootVert R.one_le
    let two : LabVert (n + 1) := ⟨2, by omega, by omega⟩
    have hr_ne_two : r ≠ two := fun h ↦ by
      have h12 : r.1 = two.1 := congrArg (fun z : LabVert (n + 1) ↦ z.1) h
      change 1 = 2 at h12
      omega
    constructor
    · rintro ⟨hdeg, himpp, hlead⟩ i
      by_cases hir : i = r
      · rw [hir, ← R.root_eq_inl, ← R.degRoot_eq_ncard_neighborSet, hdeg]
      · have hi_ne : (.inl i : GregVert (n + 1) R.unl) ≠ R.root := by
          rw [R.root_eq_inl]
          exact fun h ↦ hir (Sum.inl.inj h)
        rw [R.ncard_neighborSet_eq_one_add_card_children hi_ne]
        suffices R.children (.inl i) = ∅ by rw [this, Finset.card_empty, add_zero]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        have hc_mem := R.mem_children_iff_parent.mp hc
        have hnot_imp : ¬ R.isImproperParent (.inl i) := fun himp ↦ by
          have hpos : 0 < {j : LabVert (n + 1) | R.isImproperParent (.inl j)}.ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, himp⟩
          rw [← R.impp_eq_ncard_labVert, himpp] at hpos
          omega
        have hbeta_i : R.beta (.inl i) = i.1 := by
          by_contra hne
          exact hnot_imp ((R.isImproperParent_iff (.inl i)).mpr ⟨i, rfl, hne⟩)
        let k := R.betaVert c
        have hk_desc_c : .inl k ∈ R.descendants c := R.inl_betaVert_mem_descendants c
        have hk_desc_i : .inl k ∈ R.descendants (.inl i) :=
          R.descendants_subset_of_mem_children hc hk_desc_c
        have hik_le : i.1 ≤ k.1 := by
          rw [← hbeta_i]
          exact R.beta_le_of_mem_descendants hk_desc_i
        have hik_ne : i ≠ k := fun h ↦ by
          rw [← h] at hk_desc_c
          exact R.notMem_descendants_of_mem_children hc hk_desc_c
        have hik_lt : i.1 < k.1 := by
          have : i.1 ≠ k.1 := fun h ↦ hik_ne (Subtype.ext h)
          omega
        have hk_lead : R.isLeading k :=
          (rawGregTree_gapHead_betaVert R hc_mem.1 ⟨i, hc_mem.2, hik_lt⟩).2
        have hkr : k ≠ r := fun h ↦ by
          have hk1 : k.1 = r.1 := congrArg (fun z : LabVert (n + 1) ↦ z.1) h
          have hi1 : i.1 ≠ 1 := fun h1 ↦ hir (Subtype.ext h1)
          have := i.2.1
          change k.1 = 1 at hk1
          omega
        have hktwo : k ≠ two := fun h ↦ by
          have hk2 : k.1 = two.1 := congrArg (fun z : LabVert (n + 1) ↦ z.1) h
          have hi1 : i.1 ≠ 1 := fun h1 ↦ hir (Subtype.ext h1)
          have := i.2.1
          change k.1 = 2 at hk2
          omega
        have hsub : ({r, two, k} : Set (LabVert (n + 1))) ⊆ {j | R.isLeading j} := by
          intro j hj
          rcases hj with rfl | rfl | rfl
          · exact R.isLeading_root
          · exact R.isLeading_two (by omega)
          · exact hk_lead
        have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [← R.lead_eq_ncard, hlead, Set.ncard_insert_of_notMem (by simp [hr_ne_two, hkr.symm]),
          Set.ncard_insert_of_notMem (by simp [hktwo.symm]), Set.ncard_singleton] at hcard
        omega
    · intro hdeg_all
      have hdeg : R.degRoot = 1 := by
        rw [R.degRoot_eq_ncard_neighborSet, R.root_eq_inl]
        exact hdeg_all r
      have hch_empty : ∀ j : LabVert (n + 1), j ≠ r → R.children (.inl j) = ∅ := fun j hjr ↦ by
        have hj_ne : (.inl j : GregVert (n + 1) R.unl) ≠ R.root := by
          rw [R.root_eq_inl]
          exact fun h ↦ hjr (Sum.inl.inj h)
        have hnc := R.ncard_neighborSet_eq_one_add_card_children hj_ne
        rw [hdeg_all j] at hnc
        exact Finset.card_eq_zero.mp (by omega)
      have himpp : R.impp = 0 := by
        rw [R.impp_eq_ncard_labVert]
        have hempty : {j : LabVert (n + 1) | R.isImproperParent (.inl j)} = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro j hj
          rw [Set.mem_ofPred_eq] at hj
          by_cases hjr : j = r
          · subst hjr
            exact R.not_isImproperParent_root (by rwa [R.root_eq_inl])
          · rw [R.isImproperParent_def] at hj
            obtain ⟨w, hw, _⟩ := hj
            rw [hch_empty j hjr] at hw
            exact Finset.notMem_empty w hw
        rw [hempty, Set.ncard_empty]
      have hgapHead_child_root :
          ∀ j : LabVert (n + 1), j ≠ r → R.gapHead j ∈ R.children R.root := fun j hjr ↦ by
        obtain ⟨hgn, par, hpar, _⟩ := R.gap_step_of_ne hjr
        have hmem_par : R.gapHead j ∈ R.children (.inl par) :=
          R.mem_children_iff_parent.mpr ⟨hgn, hpar⟩
        have hpar_r : par = r := by
          by_contra hne
          rw [hch_empty par hne] at hmem_par
          exact Finset.notMem_empty _ hmem_par
        rw [hpar_r, ← R.root_eq_inl] at hmem_par
        exact hmem_par
      have hlead_set : {j : LabVert (n + 1) | R.isLeading j} = {r, two} := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hj_lead
          by_cases hjr : j = r
          · exact Or.inl hjr
          · right
            have hj_ch := hgapHead_child_root j hjr
            have htwo_ch := hgapHead_child_root two hr_ne_two.symm
            have hcard_root : (R.children R.root).card ≤ 1 := by
              rw [← R.degRoot_def, hdeg]
            have hgap_eq : R.gapHead j = R.gapHead two :=
              Finset.card_le_one.mp hcard_root _ hj_ch _ htwo_ch
            have hj_beta : R.beta (R.gapHead j) = j.1 := hj_lead
            have htwo_beta : R.beta (R.gapHead two) = 2 := R.isLeading_two (by omega)
            rw [hgap_eq, htwo_beta] at hj_beta
            exact Subtype.ext hj_beta.symm
        · rintro (rfl | rfl)
          · exact R.isLeading_root
          · exact R.isLeading_two (by omega)
      have hlead : R.lead = 2 := by
        rw [R.lead_eq_ncard, hlead_set, Set.ncard_pair hr_ne_two]
      exact ⟨hdeg, himpp, hlead⟩

/-- Characterization of phylogenetic Greg trees: the vertices of degree `1` are precisely the
labelled vertices iff `degRoot = 1`, `impp = 0`, and `lead = 2`. -/
theorem phylogenetic_gregTree_iff {n : ℕ} (hn : 1 ≤ n) (T : GregTree (n + 1)) :
    (T.degRoot = 1 ∧ T.impp = 0 ∧ T.lead = 2) ↔
      ∀ i : LabVert (n + 1), T.labelledDegree i = 1 := by
  induction T using GregTree.ind with
  | h R =>
    simp only [GregTree.degRoot_mk, GregTree.impp_mk, GregTree.lead_mk,
      GregTree.labelledDegree_mk]
    exact rawGregTree_phylogenetic_iff hn R

/-- Combinatorial Ward-number specialization `R_n(0, y, 0, 0)` over phylogenetic Greg trees. -/
theorem shiftGenRamanujanPoly_eval_ward_gregTree {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n,
        Polynomial.C (Nat.stirlingSecondAssoc2 (n - 1 + k) k : ℤ) * Polynomial.X ^ k =
      ∑ T ∈ Finset.univ.filter
          (fun T : GregTree (n + 1) ↦ ∀ i : LabVert (n + 1), T.labelledDegree i = 1),
        Polynomial.X ^ T.unl := by
  rw [← shiftGenRamanujanPoly_eval_ward hn, shiftGenRamanujanPoly_eq_sum_gregTree hn]
  simp only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hd1 : 1 ≤ T.degRoot := T.one_le_degRoot (by omega)
  have hdl : T.degRoot + 1 ≤ T.lead := T.degRoot_add_one_le_lead
  by_cases hphy : ∀ i : LabVert (n + 1), T.labelledDegree i = 1
  · obtain ⟨hdeg, himpp, hlead⟩ := (phylogenetic_gregTree_iff hn T).mpr hphy
    simp [hphy, hdeg, himpp, hlead]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hphy]
    have hnot : ¬ (T.degRoot = 1 ∧ T.impp = 0 ∧ T.lead = 2) :=
      fun h ↦ hphy ((phylogenetic_gregTree_iff hn T).mp h)
    by_cases himpp : T.impp = 0
    · by_cases hd : T.degRoot = 1
      · have hl : T.lead ≠ 2 := fun h ↦ hnot ⟨hd, himpp, h⟩
        rw [show (0 : Polynomial ℤ) ^ (T.lead - T.degRoot - 1) = 0 from
          zero_pow (by omega), mul_zero]
      · rw [show (0 : Polynomial ℤ) ^ (T.degRoot - 1) = 0 from zero_pow (by omega), mul_zero,
          zero_mul]
    · rw [show (0 : Polynomial ℤ) ^ T.impp = 0 from zero_pow himpp, mul_zero, zero_mul, zero_mul]

private theorem stirlingSecondAssoc2_two_mul_eq_doubleFactorial :
    ∀ b : ℕ, 1 ≤ b → Nat.stirlingSecondAssoc2 (2 * b) b = Nat.doubleFactorial (2 * b - 1)
  | 0, hb => by omega
  | 1, _ => by simp
  | b + 2, _ => by
    rw [Nat.stirlingSecondAssoc2_two_mul_succ,
      stirlingSecondAssoc2_two_mul_eq_doubleFactorial (b + 1) (by omega),
      show 2 * (b + 2) - 1 = (2 * (b + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * (b + 1) - 1 + 2 = 2 * (b + 1) + 1 by omega]

/-- Enumeration of trivalent phylogenetic Greg trees with `n + 1` leaves as `(2n - 3)!!`. -/
theorem card_trivalent_phylogenetic_gregTree {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter (fun T : GregTree (n + 1) ↦
        (∀ i : LabVert (n + 1), T.labelledDegree i = 1) ∧ T.unl = n - 1)).card =
      Nat.doubleFactorial (2 * n - 3) := by
  have hpoly := congrArg (fun p : Polynomial ℤ ↦ p.coeff (n - 1))
    (shiftGenRamanujanPoly_eval_ward_gregTree (by omega : 1 ≤ n))
  have hlhs :
      (∑ k ∈ Finset.range n,
          Polynomial.C (Nat.stirlingSecondAssoc2 (n - 1 + k) k : ℤ) * Polynomial.X ^ k).coeff
          (n - 1) =
        (Nat.doubleFactorial (2 * n - 3) : ℤ) := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (n - 1)]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        show n - 1 + (n - 1) = 2 * (n - 1) by omega,
        stirlingSecondAssoc2_two_mul_eq_doubleFactorial (n - 1) (by omega),
        show 2 * (n - 1) - 1 = 2 * n - 3 by omega]
    · intro k _ hkne
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hrhs :
      (∑ T ∈ Finset.univ.filter
            (fun T : GregTree (n + 1) ↦ ∀ i : LabVert (n + 1), T.labelledDegree i = 1),
          Polynomial.X ^ T.unl).coeff (n - 1) =
        ((Finset.univ.filter (fun T : GregTree (n + 1) ↦
          (∀ i : LabVert (n + 1), T.labelledDegree i = 1) ∧ T.unl = n - 1)).card : ℤ) := by
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow, eq_comm (a := n - 1), Finset.sum_boole]
    rw [Finset.filter_filter]
  rw [hlhs, hrhs] at hpoly
  exact Int.ofNat.inj hpoly.symm

end PhylogeneticTrees

end Papers.arxiv_1905_02083

end
