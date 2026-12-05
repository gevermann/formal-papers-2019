module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stasys Jukna and Andrzej Lingas, "Lower Bounds
   for DeMorgan Circuits of Bounded Negation Width", lipics-stacs-2019-41, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.41. Original paper copyright (c) Stasys Jukna and
   Andrzej Lingas, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_41.RandomSubcircuit
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average Negation Width (Section 4) and `w = 1` Guard Witness

This module formalizes:

- Theorem 1.8 (Section 4): Any DeMorgan circuit `C` computing a monotone Boolean function `f` with
  all prime implicants of length at most `m ≥ 2` and average negation width at most `w ≥ 1` has a
  monotone `Y`-subcircuit computing a `K`-approximation of `f` (`KApprox`) for
  `K = 8 * min (m ^ (2 * w)) ((2 * w) ^ m)`.
- Compiling counterexample `counterexample_lemma_3_1_w1` demonstrating why the `w ≥ 2` guard is
  necessary in the `min (m ^ w) (w ^ m)` form of Lemma 3.1: `Th_{63}^{64}` has a negation-width `1`
  DeMorgan circuit whose OR-covering by monotone `Y`-subcircuits requires at least `64` subcircuits,
  exceeding `8 * min (63 ^ 1) (1 ^ 63) * log₂ 64 = 48`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits

/-! ### Compiling Counterexample for Unguarded Lemma 3.1 at `w = 1` -/

/-- Helper: conjunction of positive literals over a list of variables. -/
private def posConjList {n : ℕ} : List (Fin n) → DeMorganFormula n
  | [] => .gate (.const true) Fin.elim0
  | [i] => .input (Fin.castAdd n i)
  | i :: j :: rest => Monotone.and (.input (Fin.castAdd n i)) (posConjList (j :: rest))

private theorem posConjList_producedTerms {n : ℕ} :
    ∀ (l : List (Fin n)), (posConjList l).producedTerms = {Term.ofPos l.toFinset}
  | [] => by
    have hone : Term.one = Term.ofPos (∅ : Finset (Fin n)) := by
      ext j <;> simp [Term.one_pos, Term.one_neg, Term.ofPos_pos, Term.ofPos_neg]
    simp [posConjList, DeMorganFormula.producedTerms_eq, termInterpretation_const_true, hone]
  | [i] => by
    have hlit : Term.posLit i = Term.ofPos {i} := by
      ext j <;> simp [Term.posLit_pos, Term.posLit_neg, Term.ofPos_pos, Term.ofPos_neg]
    simp [posConjList, DeMorganFormula.producedTerms_eq, literalTerms_castAdd, hlit]
  | i :: j :: rest => by
    have ih := posConjList_producedTerms (j :: rest)
    simp only [posConjList, DeMorganFormula.producedTerms_eq, Formula.eval_gate, Monotone.and,
      termInterpretation_and, Matrix.cons_val_zero, Matrix.cons_val_one, Formula.eval_input,
      literalTerms_castAdd]
    change termMul {Term.posLit i} (posConjList (j :: rest)).producedTerms = _
    rw [ih]
    have hmul : (Term.posLit i).mul (Term.ofPos (j :: rest).toFinset) =
        Term.ofPos (i :: j :: rest).toFinset := by
      ext k <;> simp [Term.mul_pos, Term.mul_neg, Term.posLit_pos, Term.posLit_neg,
        Term.ofPos_pos, Term.ofPos_neg, List.toFinset_cons, or_left_comm]
    ext t
    simp only [mem_termMul, Finset.mem_singleton, exists_eq_left, hmul, eq_comm]

/-- Helper: disjunction of a list of DeMorgan formulas. -/
private def orFormulaList {n : ℕ} : List (DeMorganFormula n) → DeMorganFormula n
  | [] => .gate (.const false) Fin.elim0
  | [F] => F
  | F :: G :: rest => Monotone.or F (orFormulaList (G :: rest))

private theorem orFormulaList_producedTerms {n : ℕ} :
    ∀ (l : List (DeMorganFormula n)) (t : Term n),
      t ∈ (orFormulaList l).producedTerms ↔ ∃ F ∈ l, t ∈ F.producedTerms
  | [], t => by
    simp [orFormulaList, DeMorganFormula.producedTerms_eq, termInterpretation_const_false]
  | [F], t => by simp [orFormulaList]
  | F :: G :: rest, t => by
    have hsplit : t ∈ (orFormulaList (F :: G :: rest)).producedTerms ↔
        t ∈ F.producedTerms ∨ t ∈ (orFormulaList (G :: rest)).producedTerms := by
      simp [orFormulaList, DeMorganFormula.producedTerms_eq, Monotone.or, termInterpretation_or]
    rw [hsplit, orFormulaList_producedTerms (G :: rest) t]
    simp only [List.mem_cons, exists_eq_or_imp]

/-- Threshold function `Th_{n-1}^n`: true iff at least `n - 1` inputs are `true`
(equivalently at most `1` input is `false`). -/
def thPenultimate (n : ℕ) : BooleanFunction n :=
  fun x => decide ((Finset.univ.filter fun i : Fin n => x i = true).card ≥ n - 1)

theorem thPenultimate_monotone (n : ℕ) : Monotone (thPenultimate n) := by
  intro x y hxy
  simp only [thPenultimate]
  by_cases hx : (Finset.univ.filter fun i : Fin n => x i = true).card ≥ n - 1
  · have hsub : (Finset.univ.filter fun i : Fin n => x i = true) ⊆
        (Finset.univ.filter fun i : Fin n => y i = true) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Bool.eq_true_of_true_le (hi ▸ hxy i)
    have hy : (Finset.univ.filter fun i : Fin n => y i = true).card ≥ n - 1 :=
      hx.trans (Finset.card_le_card hsub)
    simp [hx, hy]
  · simp [hx]

theorem primeImplicants_thPenultimate {n : ℕ} (hn : 2 ≤ n) :
    primeImplicants (thPenultimate n) =
      Finset.univ.image (fun i : Fin n => Finset.univ.erase i) := by
  ext p
  rw [mem_primeImplicants, Finset.mem_image]
  have hcard_ind : ∀ s : Finset (Fin n),
      (Finset.univ.filter fun i : Fin n => Term.indicator s i = true) = s := by
    intro s; ext i; simp [Term.indicator_apply]
  constructor
  · rintro ⟨hp, hmin⟩
    simp only [thPenultimate, hcard_ind, decide_eq_true_eq] at hp
    have hnotuniv : p ≠ Finset.univ := by
      intro hu
      have hi : (⟨0, by omega⟩ : Fin n) ∈ p := by simp [hu]
      have hss : p.erase ⟨0, by omega⟩ ⊂ p := Finset.erase_ssubset hi
      have hf := hmin _ hss
      simp only [thPenultimate, hcard_ind, decide_eq_false_iff_not, not_le] at hf
      rw [hu, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin] at hf
      omega
    have hcompl : (Finset.univ \ p).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hnotuniv (Finset.eq_univ_iff_forall.mpr fun i => hsub (Finset.mem_univ i))
    obtain ⟨i, hi⟩ := hcompl
    have hip : i ∉ p := (Finset.mem_sdiff.mp hi).2
    have hpsub : p ⊆ Finset.univ.erase i :=
      Finset.subset_erase.mpr ⟨Finset.subset_univ p, hip⟩
    have hcard_er : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hpeq : p = Finset.univ.erase i := Finset.eq_of_subset_of_card_le hpsub (by omega)
    exact ⟨i, Finset.mem_univ i, hpeq.symm⟩
  · rintro ⟨i, _, rfl⟩
    have hcard_er : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have htrue : thPenultimate n (Term.indicator (Finset.univ.erase i)) = true := by
      rw [thPenultimate, hcard_ind, hcard_er]
      simp
    refine ⟨htrue, fun q hq => ?_⟩
    have hqlt : q.card < (Finset.univ.erase i).card := Finset.card_lt_card hq
    simp only [thPenultimate, hcard_ind, decide_eq_false_iff_not, not_le]
    omega

/-- Branch formula `(⋀_{j ≠ i} xⱼ) ∧ ¬xᵢ` used in the `Th_{n-1}^n` witness circuit. -/
private def thBranch (n : ℕ) (i : Fin n) : DeMorganFormula n :=
  Monotone.and (posConjList ((List.finRange n).filter (· ≠ i))) (.input (Fin.natAdd n i))

/-- Witness DeMorgan formula for `Th_{n-1}^n` of negation width `1`:
`(⋀_j xⱼ) ∨ ⋁_i ((⋀_{j ≠ i} xⱼ) ∧ ¬xᵢ)`. -/
private def thWitnessFormula (n : ℕ) : DeMorganFormula n :=
  Monotone.or (posConjList (List.finRange n)) (orFormulaList ((List.finRange n).map (thBranch n)))

/-- Witness DeMorgan circuit for `Th_{n-1}^n` of negation width `1`. -/
private def thWitnessCircuit (n : ℕ) : DeMorganCircuit n 1 :=
  (thWitnessFormula n).toCircuit

private theorem thWitnessCircuit_terms (n : ℕ) (t : Term n) :
    t ∈ DeMorganCircuit.producedTerms (thWitnessCircuit n) ↔
      t = Term.ofPos Finset.univ ∨ ∃ i : Fin n, t = ⟨Finset.univ.erase i, {i}⟩ := by
  have hfinRange : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  have hfilter : ∀ i : Fin n,
      ((List.finRange n).filter (· ≠ i)).toFinset = Finset.univ.erase i := by
    intro i; ext j; simp
  have hallPos : (posConjList (List.finRange n)).producedTerms = {Term.ofPos Finset.univ} := by
    rw [posConjList_producedTerms, hfinRange]
  have hbranch : ∀ i : Fin n, (thBranch n i).producedTerms = {⟨Finset.univ.erase i, {i}⟩} := by
    intro i
    simp only [thBranch, DeMorganFormula.producedTerms_eq, Formula.eval_gate, Monotone.and,
      termInterpretation_and, Matrix.cons_val_zero, Matrix.cons_val_one, Formula.eval_input,
      literalTerms_natAdd]
    change termMul (posConjList ((List.finRange n).filter (· ≠ i))).producedTerms
      {Term.negLit i} = _
    rw [posConjList_producedTerms, hfilter]
    have hmul : (Term.ofPos (Finset.univ.erase i)).mul (Term.negLit i) =
        ⟨Finset.univ.erase i, {i}⟩ := by
      ext j <;> simp [Term.mul_pos, Term.mul_neg, Term.ofPos_pos, Term.ofPos_neg,
        Term.negLit_pos, Term.negLit_neg]
    ext q
    simp only [mem_termMul, Finset.mem_singleton, exists_eq_left, hmul, eq_comm]
  rw [thWitnessCircuit, DeMorganFormula.producedTerms_toCircuit]
  simp only [thWitnessFormula, DeMorganFormula.producedTerms_eq, Formula.eval_gate, Monotone.or,
    termInterpretation_or, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_union]
  change t ∈ (posConjList (List.finRange n)).producedTerms ∨
    t ∈ (orFormulaList ((List.finRange n).map (thBranch n))).producedTerms ↔ _
  rw [hallPos, Finset.mem_singleton, orFormulaList_producedTerms]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (h | ⟨G, ⟨i, rfl⟩, htG⟩)
    · exact Or.inl h
    · rw [hbranch, Finset.mem_singleton] at htG
      exact Or.inr ⟨i, htG⟩
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨thBranch n i, ⟨i, rfl⟩, by rw [hbranch]; exact Finset.mem_singleton_self _⟩

/-- General `Th_{n-1}^n` lower bound for `Y`-subcircuit coverings: for any `n ≥ 2`, the witness
circuit computes `Th_{n-1}^n` with negation width `1`, yet any covering family of monotone
`Y`-subcircuits has size at least `n`. -/
private theorem thWitnessCircuit_spec {n : ℕ} (hn : 2 ≤ n) :
    let f := thPenultimate n
    let C := thWitnessCircuit n
    C.ComputesBool f ∧
    C.HasNegWidth f 1 ∧
    (∀ p ∈ primeImplicants f, p.card = n - 1) ∧
    (primeImplicants f).card = n ∧
    (∀ (k : ℕ) (Ys : Fin k → Finset (Fin n)),
      (∀ x, (∃ j, (monotoneSubcircuit C (Ys j)).eval Monotone.interpretation x 0 = true) ↔
        f x = true) →
      n ≤ k) := by
  intro f C
  have hpi : primeImplicants f = Finset.univ.image (fun i : Fin n => Finset.univ.erase i) :=
    primeImplicants_thPenultimate hn
  have hinj : Function.Injective (fun i : Fin n => (Finset.univ : Finset (Fin n)).erase i) := by
    intro i j heq
    dsimp only at heq
    by_contra hne
    have hmem : i ∈ (Finset.univ : Finset (Fin n)).erase j :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
    rw [← heq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hpi_card : (primeImplicants f).card = n := by
    rw [hpi, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hpi_len : ∀ p ∈ primeImplicants f, p.card = n - 1 := by
    intro p hp
    rw [hpi, Finset.mem_image] at hp
    obtain ⟨i, _, rfl⟩ := hp
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hC_comp : C.ComputesBool f := by
    intro x
    rw [← C.evalTermSet_producedTerms]
    apply Bool.eq_iff_iff.mpr
    rw [evalTermSet_eq, decide_eq_true_eq]
    simp only [f, thPenultimate, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht, htx⟩
      rcases (thWitnessCircuit_terms n t).mp ht with rfl | ⟨i, rfl⟩
      · rw [Term.eval_ofPos, decide_eq_true_eq] at htx
        have heq : (Finset.univ.filter fun j : Fin n => x j = true) = Finset.univ := by
          ext j; simp [htx j (Finset.mem_univ j)]
        rw [heq, Finset.card_univ, Fintype.card_fin]; omega
      · rw [Term.eval_eq, decide_eq_true_eq] at htx
        have hsub : Finset.univ.erase i ⊆ Finset.univ.filter (fun j : Fin n => x j = true) := by
          intro j hj
          simp [htx.1 j hj]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin] at hcard
        exact hcard
    · intro hge
      by_cases hall : ∀ j : Fin n, x j = true
      · refine ⟨Term.ofPos Finset.univ, (thWitnessCircuit_terms n _).mpr (Or.inl rfl), ?_⟩
        rw [Term.eval_ofPos, decide_eq_true_eq]; intro j _; exact hall j
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have hxi : x i = false := Bool.eq_false_iff.mpr hi
        have hsub : Finset.univ.filter (fun j : Fin n => x j = true) ⊆ Finset.univ.erase i := by
          intro j hj
          rw [Finset.mem_filter] at hj
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
          rintro rfl; exact hi hj.2
        have heq : Finset.univ.filter (fun j : Fin n => x j = true) = Finset.univ.erase i := by
          refine Finset.eq_of_subset_of_card_le hsub ?_
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          exact hge
        refine ⟨⟨Finset.univ.erase i, {i}⟩, (thWitnessCircuit_terms n _).mpr (Or.inr ⟨i, rfl⟩), ?_⟩
        rw [Term.eval_eq, decide_eq_true_eq]
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · rw [← heq, Finset.mem_filter] at hj; exact hj.2
        · rw [Finset.mem_singleton] at hj; subst hj; exact hxi
  have hC_nw : C.HasNegWidth f 1 := by
    intro p hp
    rw [hpi, Finset.mem_image] at hp
    obtain ⟨i, _, rfl⟩ := hp
    refine ⟨⟨Finset.univ.erase i, {i}⟩, (thWitnessCircuit_terms n _).mpr (Or.inr ⟨i, rfl⟩),
      ⟨?_, rfl⟩, by simp [Term.negCount_eq]⟩
    rw [Term.isNonzero_iff, Finset.disjoint_singleton_right]
    exact Finset.notMem_erase i _
  refine ⟨hC_comp, hC_nw, hpi_len, hpi_card, fun k Ys hcov => ?_⟩
  have huniq : ∀ (Y : Finset (Fin n)) (i : Fin n),
      (monotoneSubcircuit C Y).eval Monotone.interpretation (Term.indicator (Finset.univ.erase i)) 0
        = true → Y = {i} := by
    intro Y i hacc
    rw [← MonotoneCircuit.evalTermSet_producedTerms, evalTermSet_eq, decide_eq_true_eq] at hacc
    obtain ⟨q, hq, hqval⟩ := hacc
    have hqr := (monotoneSubcircuit_terms_approx C Y).1 hq
    obtain ⟨t, htC, hdisj, hsubY, rfl⟩ := mem_restrictTerms.mp hqr
    rcases (thWitnessCircuit_terms n t).mp htC with rfl | ⟨j, rfl⟩
    · rw [Term.eval_ofPos, decide_eq_true_eq] at hqval
      have := hqval i (Finset.mem_univ i)
      simp [Term.indicator_apply] at this
    · rw [Term.eval_ofPos, decide_eq_true_eq] at hqval
      have hj_eq : j = i := by
        by_contra hne
        have hmem : i ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i⟩
        have := hqval i hmem
        simp [Term.indicator_apply] at this
      subst hj_eq
      ext u
      rw [Finset.mem_singleton]
      constructor
      · intro huY
        by_contra hne
        exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩) huY
      · rintro rfl
        exact hsubY (Finset.mem_singleton_self _)
  have hsurj : ∀ i : Fin n, ∃ j : Fin k, Ys j = {i} := by
    intro i
    have hfi : f (Term.indicator (Finset.univ.erase i)) = true :=
      (mem_primeImplicants.mp (hpi ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).1
    obtain ⟨j, hj⟩ := (hcov (Term.indicator (Finset.univ.erase i))).mpr hfi
    exact ⟨j, huniq (Ys j) i hj⟩
  have hsub : (Finset.univ.image fun i : Fin n => ({i} : Finset (Fin n))) ⊆
      Finset.univ.image Ys := by
    intro S hS
    rw [Finset.mem_image] at hS ⊢
    obtain ⟨i, _, rfl⟩ := hS
    obtain ⟨j, hj⟩ := hsurj i
    exact ⟨j, Finset.mem_univ j, hj⟩
  have hcard1 : (Finset.univ.image fun i : Fin n => ({i} : Finset (Fin n))).card = n := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  have hcard2 : (Finset.univ.image Ys).card ≤ k :=
    (Finset.card_image_le).trans (by simp)
  have := Finset.card_le_card hsub
  omega

/-- Compiling counterexample to the unguarded `min (m ^ w) (w ^ m)` formula of Lemma 3.1 at
`w = 1, m = 63`: `Th_{63}^{64}` has `|PI| = 64` prime implicants of length `m = 63` and a DeMorgan
circuit `C` of negation width `w = 1` such that ANY collection of `k` monotone `Y`-subcircuits
whose OR computes `Th_{63}^{64}` must have `k ≥ 64 > 48 = 8 * min (63^1) (1^63) * log₂ 64`. -/
theorem counterexample_lemma_3_1_w1 :
    let f := thPenultimate 64
    ∃ C : DeMorganCircuit 64 1,
      C.ComputesBool f ∧
      C.HasNegWidth f 1 ∧
      (∀ p ∈ primeImplicants f, p.card = 63) ∧
      (primeImplicants f).card = 64 ∧
      (8 * (min (63 ^ 1) (1 ^ 63) : ℕ) * Real.logb 2 ((primeImplicants f).card : ℝ) = 48) ∧
      (∀ (k : ℕ) (Ys : Fin k → Finset (Fin 64)),
        (∀ x, (∃ j, (monotoneSubcircuit C (Ys j)).eval Monotone.interpretation x 0 = true) ↔
          f x = true) →
        64 ≤ k) := by
  obtain ⟨hcomp, hnw, hlen, hcard, hlb⟩ := thWitnessCircuit_spec (n := 64) (by omega)
  refine ⟨thWitnessCircuit 64, hcomp, hnw, hlen, hcard, ?_, hlb⟩
  rw [hcard]
  have hmin : (min (63 ^ 1) (1 ^ 63) : ℕ) = 1 := by simp
  have hlog : Real.logb 2 (64 : ℝ) = 6 := by
    have : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [this, ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [hmin]
  push_cast
  rw [hlog]
  norm_num

/-! ### Theorem 1.8: Circuits of Bounded Average Negation Width (Section 4) -/

/-- Theorem 1.8 (Section 4): Let `f` be a monotone Boolean function with all prime implicants of
length at most `m ≥ 2`. If a DeMorgan circuit `C` computes `f` with average negation width at most
`w ≥ 1`, then there exists a monotone `Y`-subcircuit `C_Y` of `C` computing a monotone function
`h ≤ f` of size at most `C.size` (when `1 ≤ C.size`) and depth at most `C.depth` (when
`1 ≤ C.depth`) that accepts at least `|PI(f)| / (8 * min (m ^ (2 * w)) ((2 * w) ^ m))` prime
implicants of `f`. -/
theorem theorem_1_8 {n m w : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f)
    (hm : 2 ≤ m) (hw : 1 ≤ w)
    (hplen : ∀ p ∈ primeImplicants f, p.card ≤ m)
    (havg : C.avgNegWidth f ≤ (w : ℝ)) :
    ∃ Y : Finset (Fin n),
      let M := monotoneSubcircuit C Y
      (∀ x, M.eval Monotone.interpretation x 0 ≤ f x) ∧
      (1 ≤ C.size → M.size ≤ C.size) ∧
      (1 ≤ C.depth → M.depth ≤ C.depth) ∧
      ((primeImplicants f).card : ℝ) / (8 * (min (m ^ (2 * w)) ((2 * w) ^ m) : ℕ)) ≤
        (((primeImplicants f).filter fun p =>
            M.eval Monotone.interpretation (Term.indicator p) 0 = true).card : ℝ) := by
  by_cases hne : (primeImplicants f).Nonempty
  · let S := (primeImplicants f).filter fun p => C.piNegWidth p ≤ 2 * w
    have hMpos : (0 : ℝ) < (primeImplicants f).card := by exact_mod_cast hne.card_pos
    -- Markov's inequality: at least `|PI(f)| / 2` prime implicants have `piNegWidth ≤ 2 * w`
    have hmarkov : ((primeImplicants f).card : ℝ) / 2 ≤ (S.card : ℝ) := by
      let Sbad := (primeImplicants f).filter fun p => ¬ C.piNegWidth p ≤ 2 * w
      have hcard_sum : S.card + Sbad.card = (primeImplicants f).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hsum_ge : ((2 * w : ℕ) : ℝ) * (Sbad.card : ℝ) ≤
          ∑ p ∈ primeImplicants f, (C.piNegWidth p : ℝ) := by
        calc ((2 * w : ℕ) : ℝ) * (Sbad.card : ℝ)
            = ∑ _p ∈ Sbad, ((2 * w : ℕ) : ℝ) := by simp [mul_comm]
          _ ≤ ∑ p ∈ Sbad, (C.piNegWidth p : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hgt : 2 * w < C.piNegWidth p := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
              exact_mod_cast hgt.le
          _ ≤ ∑ p ∈ primeImplicants f, (C.piNegWidth p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => Nat.cast_nonneg _)
      have hsum_le : ∑ p ∈ primeImplicants f, (C.piNegWidth p : ℝ) ≤
          (w : ℝ) * ((primeImplicants f).card : ℝ) := by
        have h := havg
        rw [DeMorganCircuit.avgNegWidth_eq, div_le_iff₀ hMpos] at h
        exact h
      have h2w : ((2 * w : ℕ) : ℝ) = 2 * (w : ℝ) := by push_cast; ring
      have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
      have hbad_le : (Sbad.card : ℝ) ≤ ((primeImplicants f).card : ℝ) / 2 := by
        rw [h2w] at hsum_ge
        nlinarith
      have hcsR : (S.card : ℝ) + (Sbad.card : ℝ) = ((primeImplicants f).card : ℝ) := by
        exact_mod_cast hcard_sum
      linarith
    -- Averaging over random `(m, 2 * w)`-subcircuits
    let ε := randomSubcircuitEps m (2 * w)
    have hε0 : 0 ≤ ε := randomSubcircuitEps_nonneg (by omega)
    have hε1 : ε ≤ 1 := randomSubcircuitEps_le_one (by omega) (by omega)
    let K : ℝ := 4 * (min (m ^ (2 * w)) ((2 * w) ^ m) : ℕ)
    have hmin_pos : 0 < min (m ^ (2 * w)) ((2 * w) ^ m) :=
      lt_min (pow_pos (by omega) _) (pow_pos (by omega) _)
    have hKpos : 0 < K := by
      have : (0 : ℝ) < (min (m ^ (2 * w)) ((2 * w) ^ m) : ℕ) := by exact_mod_cast hmin_pos
      dsimp only [K]; positivity
    let accCount (Y : Finset (Fin n)) : ℕ :=
      ((primeImplicants f).filter fun p =>
        (monotoneSubcircuit C Y).eval Monotone.interpretation (Term.indicator p) 0 = true).card
    have hexp_ge : ((primeImplicants f).card : ℝ) / (2 * K) ≤
        ∑ Y : Finset (Fin n), bernoulliWeight ε Y * (accCount Y : ℝ) := by
      have hterm_acc : ∀ (Y : Finset (Fin n)) (p : Finset (Fin n)),
          Term.ofPos p ∈ MonotoneCircuit.producedTerms (monotoneSubcircuit C Y) →
          (monotoneSubcircuit C Y).eval Monotone.interpretation (Term.indicator p) 0 = true := by
        intro Y p hmem
        rw [← MonotoneCircuit.evalTermSet_producedTerms, evalTermSet_eq, decide_eq_true_eq]
        exact ⟨Term.ofPos p, hmem, by rw [Term.eval_ofPos_indicator_iff]⟩
      have hsum_swap :
          ∑ p ∈ S, prodProb C ε p ≤
            ∑ Y : Finset (Fin n), bernoulliWeight ε Y * (accCount Y : ℝ) := by
        have hstep1 : ∑ p ∈ S, prodProb C ε p =
            ∑ Y : Finset (Fin n), bernoulliWeight ε Y *
              ((S.filter fun p =>
                Term.ofPos p ∈ MonotoneCircuit.producedTerms (monotoneSubcircuit C Y)).card : ℝ) :=
          by
            simp only [prodProb_eq, Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun Y _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hstep1]
        refine Finset.sum_le_sum fun Y _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg hε0 hε1 Y)
        exact_mod_cast Finset.card_le_card fun p hp => by
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨(Finset.mem_filter.mp hp.1).1, hterm_acc Y p hp.2⟩
      have hlower : (S.card : ℝ) / K ≤ ∑ p ∈ S, prodProb C ε p := by
        calc (S.card : ℝ) / K = ∑ _p ∈ S, (1 / K) := by simp [div_eq_mul_inv]
          _ ≤ ∑ p ∈ S, prodProb C ε p := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp' := Finset.mem_filter.mp hp
              exact lemma_2_3_min hf hC hm (by omega) hp'.1 (hplen p hp'.1) hp'.2
      have hdiv : ((primeImplicants f).card : ℝ) / (2 * K) ≤ (S.card : ℝ) / K := by
        rw [div_le_div_iff₀ (by positivity) hKpos]
        nlinarith
      exact hdiv.trans (hlower.trans hsum_swap)
    -- Since `∑ Y, bernoulliWeight ε Y = 1`, some `Y` achieves at least the expectation
    have hexY : ∃ Y : Finset (Fin n),
        ((primeImplicants f).card : ℝ) / (2 * K) ≤ (accCount Y : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hstrict : ∑ Y : Finset (Fin n), bernoulliWeight ε Y * (accCount Y : ℝ) <
          ((primeImplicants f).card : ℝ) / (2 * K) := by
        have hpos_wt : ∃ Y₀ : Finset (Fin n), 0 < bernoulliWeight ε Y₀ := by
          by_contra h0
          push Not at h0
          have hsum0 : ∑ Y : Finset (Fin n), bernoulliWeight ε Y = 0 :=
            Finset.sum_eq_zero fun Y _ => le_antisymm (h0 Y) (bernoulliWeight_nonneg hε0 hε1 Y)
          rw [sum_bernoulliWeight] at hsum0
          norm_num at hsum0
        obtain ⟨Y₀, hY₀⟩ := hpos_wt
        have hlt_sum : ∑ Y : Finset (Fin n), bernoulliWeight ε Y * (accCount Y : ℝ) <
            ∑ Y : Finset (Fin n),
              bernoulliWeight ε Y * (((primeImplicants f).card : ℝ) / (2 * K)) := by
          refine Finset.sum_lt_sum (fun Y _ =>
            mul_le_mul_of_nonneg_left (hlt Y).le (bernoulliWeight_nonneg hε0 hε1 Y)) ?_
          exact ⟨Y₀, Finset.mem_univ Y₀, mul_lt_mul_of_pos_left (hlt Y₀) hY₀⟩
        rwa [← Finset.sum_mul, sum_bernoulliWeight, one_mul] at hlt_sum
      linarith
    obtain ⟨Y, hY⟩ := hexY
    refine ⟨Y, lemma_2_2 hf hC Y, monotoneSubcircuit_size_le C Y,
      monotoneSubcircuit_depth_le C Y, ?_⟩
    have h2K : 2 * K = 8 * (min (m ^ (2 * w)) ((2 * w) ^ m) : ℕ) := by
      dsimp only [K]; ring
    rwa [← h2K]
  · -- Degenerate case `PI(f) = ∅`
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨∅, lemma_2_2 hf hC ∅, monotoneSubcircuit_size_le C ∅,
      monotoneSubcircuit_depth_le C ∅, ?_⟩
    simp [hne]

/-- Corollary of Theorem 1.8 phrased directly in terms of `KApprox` (Definition 1.7):
the monotone `Y`-subcircuit `M` computes a `K`-approximation of `f` for
`K = 8 * min (m ^ (2 * w)) ((2 * w) ^ m)`. -/
theorem theorem_1_8_kApprox {n m w : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f)
    (hm : 2 ≤ m) (hw : 1 ≤ w)
    (hplen : ∀ p ∈ primeImplicants f, p.card ≤ m)
    (havg : C.avgNegWidth f ≤ (w : ℝ)) :
    ∃ M : MonotoneCircuit n 1,
      (1 ≤ C.size → M.size ≤ C.size) ∧
      (1 ≤ C.depth → M.depth ≤ C.depth) ∧
      KApprox f (fun x => M.eval Monotone.interpretation x 0)
        (8 * (min (m ^ (2 * w)) ((2 * w) ^ m) : ℕ)) := by
  obtain ⟨Y, hle, hsz, hdp, hcard⟩ := theorem_1_8 hf hC hm hw hplen havg
  let M := monotoneSubcircuit C Y
  let h : BooleanFunction n := fun x => M.eval Monotone.interpretation x 0
  have hmono : Monotone h := monotoneSubcircuit_monotone C Y
  refine ⟨M, hsz, hdp, hmono, (primeImplicants f).filter (fun p => h (Term.indicator p) = true),
    Finset.filter_subset _ _, hcard, fun x => ?_, hle⟩
  cases hev : evalTermSet
      (((primeImplicants f).filter fun p => h (Term.indicator p) = true).image Term.ofPos) x
  · exact Bool.false_le _
  · rw [evalTermSet_eq, decide_eq_true_eq] at hev
    obtain ⟨t, ht, htx⟩ := hev
    rw [Finset.mem_image] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    have hhp : h (Term.indicator p) = true := (Finset.mem_filter.mp hp).2
    rw [Term.eval_ofPos, decide_eq_true_eq] at htx
    have hind_le : Term.indicator p ≤ x := fun i => by
      by_cases hi : i ∈ p
      · simp [Term.indicator_apply, hi, htx i hi]
      · simp [Term.indicator_apply, hi]
    exact hhp ▸ hmono hind_le

end Papers.lipics_stacs_2019_41
