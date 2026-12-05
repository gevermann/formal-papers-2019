module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, "Forging
   quantum data: classically defeating an IQP-based quantum test", arXiv:1912.05547,
   https://arxiv.org/abs/1912.05547, DOI: https://doi.org/10.22331/q-2023-09-11-1107. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_1912_05547.XProgram

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical strategy, key-extraction algorithm, and success probability (Section 2–3)

This module formalizes:

1. **Fact 2.2 (Classical strategy of Shepherd–Bremner 2009)** (`fact:classical-strategy`,
   `main.tex:227-282`): sampling `d, e` uniformly over `(ZMod 2)^n` and returning
   `y = ∑_{p ∈ P_{d, e}} p` satisfies `y · s = (P_s d) · (P_s e)` and
   `Pr[y · s = 0] = 3 / 4` (`classical_strategy_prob`).
2. **Algorithm 1 (`ExtractKey(P)`)** (`alg:extract`, `main.tex:320-352`): forming
   `m* = ∑_{p ∈ rows(P)} p`, picking `d` uniformly, forming `L` rows
   `m_i = m* + ∑_{p · d = p · e_i = 1} p` of `M`, solving `M s_i = 1`, and testing each
   candidate `s_i` for an embedded quadratic residue code submatrix `P_{s_i}`.
3. **Theorem 3.1** (`thm:correctprob`, `main.tex:356-434`): proving `m* · s = 1` deterministically,
   the exact parity characterization `M s = 1 ↔ Even (wt(P_s d)) ∨ ∀ i, Even (wt(P_s e_i))`,
   the exact success probability `1 / 2 + 1 / 2 ^ (L + 1)` (`extractKey_prob_exact`, strictly
   exceeding `1 / 2`), the conditional exact `1 / 2` probability over `d` when at least one `e_i`
   has odd-weight encoding (`extractKey_fixed_es_prob_eq_half`), and independent-repetition
   amplification (`extractKey_repeated_success_prob_ge`, Footnote 2).
4. **Supporting linear-algebraic facts for Claim 3.1 and Section 4** (`main.tex:450-455, 552-553`):
   exact candidate count `|{x | M x = 1}| = 2 ^ (n - rank M)` when consistent,
   rank monotonicity `rank P_s ≤ rank P`, and classical forging with probability `1` once `s` is
   known.
-/

public section

namespace Papers.arxiv_1912_05547

open Matrix TauCeti Cslib.Probability
open scoped ENNReal

private lemma zmod2_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_rows_dotProduct {ρ ι : Type*} [Fintype ι] (S : Finset ρ)
    (P : Matrix ρ ι (ZMod 2)) (v : ι → ZMod 2) :
    (∑ r ∈ S, P r) ⬝ᵥ v = ∑ r ∈ S, P r ⬝ᵥ v := by
  change ∑ j : ι, (∑ r ∈ S, fun k : ι ↦ P r k) j * v j = ∑ r ∈ S, ∑ j : ι, P r j * v j
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-! ### Fact 2.2: Classical strategy of Shepherd and Bremner (2009) -/

section ClassicalCore

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

/-- The classical sample `y = ∑_{p ∈ P_{d, e}} p`, summing all rows of `P` not orthogonal to `d`
and not orthogonal to `e` (`main.tex:234-235`, `main.tex:329-332`, `main.tex:379-382`). -/
def classicalSample (P : Matrix ρ ι (ZMod 2)) (d e : ι → ZMod 2) : ι → ZMod 2 :=
  ∑ r ∈ Finset.univ.filter (fun r : ρ ↦ P r ⬝ᵥ d = 1 ∧ P r ⬝ᵥ e = 1), P r

/-- `classicalSample P d e` is literally the sum of all rows of the submatrix `P_{d, e}`. -/
theorem classicalSample_eq_sum_submatrixByTwoVecs (P : Matrix ρ ι (ZMod 2)) (d e : ι → ZMod 2) :
    classicalSample P d e =
      ∑ r : {r : ρ // P r ⬝ᵥ d = 1 ∧ P r ⬝ᵥ e = 1}, submatrixByTwoVecs P d e r := by
  classical
  have hsub :
      ∑ r ∈ Finset.univ.filter (fun r : ρ ↦ P r ⬝ᵥ d = 1 ∧ P r ⬝ᵥ e = 1), P r =
        ∑ r : {r : ρ // P r ⬝ᵥ d = 1 ∧ P r ⬝ᵥ e = 1}, P r.1 :=
    Finset.sum_subtype (Finset.univ.filter fun r : ρ ↦ P r ⬝ᵥ d = 1 ∧ P r ⬝ᵥ e = 1)
      (fun _ ↦ by simp) (fun r ↦ P r)
  rw [classicalSample, hsub]
  refine Finset.sum_congr rfl fun r _ ↦ funext fun j ↦ ?_
  exact (submatrixByTwoVecs_apply P d e r j).symm

/-- Eqs. (2.4)–(2.7) (`main.tex:246, 258-259, 268`):
`y · s = (P_s d) · (P_s e)` over `ZMod 2`. -/
theorem classicalSample_dotProduct_eq_mulVec_dotProduct (P : Matrix ρ ι (ZMod 2))
    (s d e : ι → ZMod 2) :
    classicalSample P d e ⬝ᵥ s = (submatrixByVec P s *ᵥ d) ⬝ᵥ (submatrixByVec P s *ᵥ e) := by
  classical
  rw [classicalSample, sum_rows_dotProduct, Finset.sum_filter]
  have h1 :
      ∑ r : ρ, (if P r ⬝ᵥ d = 1 ∧ P r ⬝ᵥ e = 1 then P r ⬝ᵥ s else 0) =
        ∑ r : ρ, (if P r ⬝ᵥ s = 1 then (P r ⬝ᵥ d) * (P r ⬝ᵥ e) else 0) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases zmod2_eq_zero_or_one' (P r ⬝ᵥ s) with hs | hs <;>
      rcases zmod2_eq_zero_or_one' (P r ⬝ᵥ d) with hd | hd <;>
      rcases zmod2_eq_zero_or_one' (P r ⬝ᵥ e) with he | he <;>
      simp [hs, hd, he]
  rw [h1, ← Finset.sum_filter]
  have hsub :
      ∑ r ∈ Finset.univ.filter (fun r : ρ ↦ P r ⬝ᵥ s = 1), (P r ⬝ᵥ d) * (P r ⬝ᵥ e) =
        ∑ r : {r : ρ // P r ⬝ᵥ s = 1}, (P r.1 ⬝ᵥ d) * (P r.1 ⬝ᵥ e) :=
    Finset.sum_subtype (Finset.univ.filter fun r : ρ ↦ P r ⬝ᵥ s = 1)
      (fun _ ↦ by simp) (fun r ↦ (P r ⬝ᵥ d) * (P r ⬝ᵥ e))
  rw [hsub, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [submatrixByVec_mulVec_apply, submatrixByVec_mulVec_apply]

/-- Eq. `eq:mbarparity` (`main.tex:272-275, 412`): under an embedded quadratic residue code
`P_s`, `y(d, e) · s = 0` iff `P_s d` or `P_s e` has even Hamming weight. -/
theorem classicalSample_dotProduct_eq_zero_iff (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (hQR : HasEmbeddedQRCode P s) (d e : ι → ZMod 2) :
    classicalSample P d e ⬝ᵥ s = 0 ↔
      Even (hammingNorm (submatrixByVec P s *ᵥ d)) ∨
        Even (hammingNorm (submatrixByVec P s *ᵥ e)) := by
  rw [classicalSample_dotProduct_eq_mulVec_dotProduct]
  exact mulVec_dotProduct_mulVec_eq_zero_iff ((hasEmbeddedQRCode_iff P s).mp hQR) d e

/-- Step 1 of Algorithm 1 (`main.tex:322-323`): `m* = ∑_{p ∈ rows(P)} p`. -/
def rowSum (P : Matrix ρ ι (ZMod 2)) : ι → ZMod 2 :=
  ∑ r : ρ, P r

/-- Step 3 of Algorithm 1 (`main.tex:325-333`): the `L × n` matrix `M` whose `i`-th row is
`m_i = m* + ∑_{p · d = p · e_i = 1} p`. -/
def attackMatrix (P : Matrix ρ ι (ZMod 2)) {L : ℕ} (d : ι → ZMod 2)
    (es : Fin L → ι → ZMod 2) : Matrix (Fin L) ι (ZMod 2) :=
  fun i ↦ rowSum P + classicalSample P d (es i)

/-- Eqs. (3.3)–(3.4) (`main.tex:389-402`): `m* · s = 1` deterministically whenever `P_s` is an
embedded quadratic residue code (since `P_s` has an odd prime number `q ≡ 7 (mod 8)` of rows). -/
theorem rowSum_dotProduct_eq_one (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (hQR : HasEmbeddedQRCode P s) :
    rowSum P ⬝ᵥ s = 1 := by
  classical
  rw [rowSum, sum_rows_dotProduct]
  have hsum :
      ∑ r : ρ, P r ⬝ᵥ s = (Fintype.card {r : ρ // P r ⬝ᵥ s = 1} : ZMod 2) := by
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases zmod2_eq_zero_or_one' (P r ⬝ᵥ s) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsum]
  obtain ⟨m, hm⟩ := odd_card_of_isQRCodeMatrix ((hasEmbeddedQRCode_iff P s).mp hQR)
  rw [hm]
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp [Nat.cast_add, Nat.cast_mul, h2]

/-- Exact characterization of `M s = 1` in Theorem 3.1 (`main.tex:373-423`):
`M s = 1` iff `P_s d` has even Hamming weight or every `P_s e_i` has even Hamming weight. -/
theorem attackMatrix_mulVec_eq_one_iff (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (hQR : HasEmbeddedQRCode P s) {L : ℕ} (d : ι → ZMod 2) (es : Fin L → ι → ZMod 2) :
    attackMatrix P d es *ᵥ s = 1 ↔
      Even (hammingNorm (submatrixByVec P s *ᵥ d)) ∨
        ∀ i : Fin L, Even (hammingNorm (submatrixByVec P s *ᵥ es i)) := by
  have hrow (i : Fin L) :
      (attackMatrix P d es *ᵥ s) i = 1 ↔
        Even (hammingNorm (submatrixByVec P s *ᵥ d)) ∨
          Even (hammingNorm (submatrixByVec P s *ᵥ es i)) := by
    change (rowSum P + classicalSample P d (es i)) ⬝ᵥ s = 1 ↔ _
    rw [add_dotProduct, rowSum_dotProduct_eq_one P s hQR]
    have hadd : (1 : ZMod 2) + classicalSample P d (es i) ⬝ᵥ s = 1 ↔
        classicalSample P d (es i) ⬝ᵥ s = 0 := by
      rcases zmod2_eq_zero_or_one' (classicalSample P d (es i) ⬝ᵥ s) with h0 | h1
      · simp [h0]
      · simp [h1, CharTwo.add_self_eq_zero]
    rw [hadd, classicalSample_dotProduct_eq_zero_iff P s hQR]
  constructor
  · intro h
    by_cases hd : Even (hammingNorm (submatrixByVec P s *ᵥ d))
    · exact Or.inl hd
    · refine Or.inr fun i ↦ ?_
      have hi := (hrow i).mp (congrFun h i)
      exact hi.resolve_left hd
  · intro h
    ext i
    exact (hrow i).mpr (h.imp id fun hall ↦ hall i)

end ClassicalCore

/-! ### Probabilistic analysis of Fact 2.2, Algorithm 1, and Theorem 3.1 -/

section Probabilistic

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

/-- The output distribution `Y` of the classical strategy of Shepherd–Bremner (2009) when `d` and
`e` are chosen independently and uniformly from `(ZMod 2)^n`. -/
noncomputable def classicalStrategyPMF (P : Matrix ρ ι (ZMod 2)) : PMF (ι → ZMod 2) :=
  (PMF.uniformOfFintype ((ι → ZMod 2) × (ι → ZMod 2))).map fun p ↦ classicalSample P p.1 p.2

/-- The classical strategy `PMF` is equivalently obtained by independent uniform draws of `d` and
`e` via `Cslib.Probability.PMF.uniformOfFintype_prod`. -/
theorem classicalStrategyPMF_eq_bind (P : Matrix ρ ι (ZMod 2)) :
    classicalStrategyPMF P =
      (PMF.uniformOfFintype (ι → ZMod 2)).bind fun d ↦
        (PMF.uniformOfFintype (ι → ZMod 2)).map fun e ↦ classicalSample P d e := by
  rw [classicalStrategyPMF, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  congr 1
  ext d
  rw [PMF.map_comp]
  rfl

/-- Exact counting form of Fact 2.2: `3 / 4` of all pairs `(d, e)` yield `y(d, e) · s = 0`. -/
theorem classical_strategy_card (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (hQR : HasEmbeddedQRCode P s) :
    4 * (Finset.univ.filter fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦
        classicalSample P p.1 p.2 ⬝ᵥ s = 0).card =
      3 * (2 ^ Fintype.card ι) ^ 2 := by
  classical
  let E : Finset (ι → ZMod 2) :=
    Finset.univ.filter fun d : ι → ZMod 2 ↦ Even (hammingNorm (submatrixByVec P s *ᵥ d))
  let O : Finset (ι → ZMod 2) :=
    Finset.univ.filter fun d : ι → ZMod 2 ↦ ¬ Even (hammingNorm (submatrixByVec P s *ᵥ d))
  have hE : 2 * E.card = 2 ^ Fintype.card ι :=
    two_mul_card_even_mulVec ((hasEmbeddedQRCode_iff P s).mp hQR)
  have hpart : E.card + O.card = 2 ^ Fintype.card ι := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ι → ZMod 2)))
      (p := fun d ↦ Even (hammingNorm (submatrixByVec P s *ᵥ d)))
    simpa [E, O, Finset.card_univ, Fintype.card_fun, ZMod.card] using h
  have hO : 2 * O.card = 2 ^ Fintype.card ι := by omega
  have hfail :
      (Finset.univ.filter fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦
          ¬ classicalSample P p.1 p.2 ⬝ᵥ s = 0) = O ×ˢ O := by
    ext ⟨d, e⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, O,
      classicalSample_dotProduct_eq_zero_iff P s hQR, not_or]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ((ι → ZMod 2) × (ι → ZMod 2))))
    (p := fun p ↦ classicalSample P p.1 p.2 ⬝ᵥ s = 0)
  rw [hfail, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    ZMod.card] at htot
  have hOsq : 4 * (O.card * O.card) = (2 ^ Fintype.card ι) ^ 2 := by
    calc
      4 * (O.card * O.card) = (2 * O.card) * (2 * O.card) := by ring
      _ = 2 ^ Fintype.card ι * 2 ^ Fintype.card ι := by rw [hO]
      _ = (2 ^ Fintype.card ι) ^ 2 := by ring
  nlinarith

/-- **Fact 2.2 (Classical strategy of Shepherd–Bremner 2009)** (`fact:classical-strategy`,
`main.tex:227-282`): when `d, e` are chosen uniformly at random, `Pr[Y · s = 0] = 3 / 4`. -/
theorem classical_strategy_prob (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (hQR : HasEmbeddedQRCode P s) :
    (classicalStrategyPMF P).toOuterMeasure {y : ι → ZMod 2 | y ⬝ᵥ s = 0} = 3 / 4 := by
  classical
  rw [classicalStrategyPMF, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
  have hcard :
      ∑ x : (ι → ZMod 2) × (ι → ZMod 2),
          ((fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ classicalSample P p.1 p.2) ⁻¹'
            {y : ι → ZMod 2 | y ⬝ᵥ s = 0}).indicator
            (PMF.uniformOfFintype ((ι → ZMod 2) × (ι → ZMod 2))) x =
        ((Finset.univ.filter fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦
          classicalSample P p.1 p.2 ⬝ᵥ s = 0).card : ℝ≥0∞) *
        ((2 ^ Fintype.card ι : ℝ≥0∞) ^ 2)⁻¹ := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : classicalSample P p.1 p.2 ⬝ᵥ s = 0
    · simp only [Set.indicator_of_mem, Set.mem_preimage, Set.mem_ofPred_eq, hp, ↓reduceIte,
        Nat.cast_one, one_mul, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fun,
        ZMod.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sq]
    · simp [Set.indicator_of_notMem, hp]
  rw [hcard]
  have hcnt : (4 : ℝ≥0∞) * ((Finset.univ.filter fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦
        classicalSample P p.1 p.2 ⬝ᵥ s = 0).card : ℝ≥0∞) =
      3 * (2 ^ Fintype.card ι : ℝ≥0∞) ^ 2 := by
    exact_mod_cast classical_strategy_card P s hQR
  have hne0 : ((2 ^ Fintype.card ι : ℝ≥0∞) ^ 2) ≠ 0 := by positivity
  have hne_top : ((2 ^ Fintype.card ι : ℝ≥0∞) ^ 2) ≠ ⊤ := by finiteness
  have h4ne0 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4ne_top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  apply (ENNReal.mul_right_inj h4ne0 h4ne_top).mp
  rw [← mul_assoc, hcnt, mul_assoc, ENNReal.mul_inv_cancel hne0 hne_top, mul_one]
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm (4 : ℝ≥0∞) 3, mul_assoc,
    ENNReal.mul_inv_cancel h4ne0 h4ne_top, mul_one]

/-- Step 4 of Algorithm 1 (`main.tex:334-336`): the candidate solution set `{s_i | M s_i = 1}`. -/
def candidateSolutions {L : ℕ} (M : Matrix (Fin L) ι (ZMod 2)) : Finset (ι → ZMod 2) :=
  Finset.univ.filter fun x ↦ M *ᵥ x = 1

/-- Steps 1–6 of Algorithm 1 (`alg:extract`, `main.tex:320-352`) with an explicit search order
`order` over candidate vectors in Step 5. -/
noncomputable def extractKeyRunWithOrder (P : Matrix ρ ι (ZMod 2))
    (order : List (ι → ZMod 2)) {L : ℕ} (d : ι → ZMod 2)
    (es : Fin L → ι → ZMod 2) : Option (ι → ZMod 2) := by
  classical
  let M := attackMatrix P d es
  exact order.find? fun s' ↦ M *ᵥ s' = 1 ∧ HasEmbeddedQRCode P s'

/-- Canonical deterministic core of Algorithm 1 (`alg:extract`, `main.tex:320-352`) for fixed
random choices `(d, es)`: returns a candidate `s'` satisfying `M s' = 1` and
`HasEmbeddedQRCode P s'`, or `none` (`⊥`) if none exists. -/
noncomputable def extractKeyRun (P : Matrix ρ ι (ZMod 2)) {L : ℕ}
    (d : ι → ZMod 2) (es : Fin L → ι → ZMod 2) : Option (ι → ZMod 2) := by
  classical
  exact if h : ∃ s' ∈ candidateSolutions (attackMatrix P d es), HasEmbeddedQRCode P s' then
    some h.choose
  else
    none

/-- The output distribution of a single run of Algorithm 1 (`alg:extract`) with `L` generated
rows (e.g. `L = 2n`), selecting `d` and `e_1, ..., e_L` independently and uniformly from
`(ZMod 2)^n`. -/
noncomputable def extractKeyPMF (P : Matrix ρ ι (ZMod 2)) (L : ℕ) :
    PMF (Option (ι → ZMod 2)) :=
  (PMF.uniformOfFintype ((ι → ZMod 2) × (Fin L → ι → ZMod 2))).map
    fun p ↦ extractKeyRun P p.1 p.2

/-- The output distribution of Algorithm 1 equals drawing `d` uniformly and independently drawing
`es : Fin L → ι → ZMod 2` uniformly. -/
theorem extractKeyPMF_eq_bind (P : Matrix ρ ι (ZMod 2)) (L : ℕ) :
    extractKeyPMF P L =
      (PMF.uniformOfFintype (ι → ZMod 2)).bind fun d ↦
        (PMF.uniformOfFintype (Fin L → ι → ZMod 2)).map fun es ↦
          extractKeyRun P d es := by
  rw [extractKeyPMF, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  congr 1
  ext d
  rw [PMF.map_comp]
  rfl

/-- Distribution of Algorithm 1 over the uniform choice of `d` alone, holding `es` fixed
(corresponding to `Pr_d[m_i · s = 1 ∀ i]` in `main.tex:429`). -/
noncomputable def extractKeyFixedEsPMF (P : Matrix ρ ι (ZMod 2)) {L : ℕ}
    (es : Fin L → ι → ZMod 2) : PMF (Option (ι → ZMod 2)) :=
  (PMF.uniformOfFintype (ι → ZMod 2)).map fun d ↦ extractKeyRun P d es

/-- Under a unique embedded QR code submatrix `P_s`, Algorithm 1 returns `some s` iff `M s = 1`
(`main.tex:364-369`). -/
theorem extractKeyRun_eq_some_iff (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (huniq : HasUniqueEmbeddedQRCode P s) {L : ℕ}
    (d : ι → ZMod 2) (es : Fin L → ι → ZMod 2) :
    extractKeyRun P d es = some s ↔ attackMatrix P d es *ᵥ s = 1 := by
  obtain ⟨hqr, honly⟩ := (hasUniqueEmbeddedQRCode_iff P s).mp huniq
  unfold extractKeyRun
  split_ifs with hex
  · constructor
    · intro h
      have hs : hex.choose = s := Option.some.inj h
      have hmem := hex.choose_spec.1
      rw [hs, candidateSolutions, Finset.mem_filter] at hmem
      exact hmem.2
    · intro _
      congr 1
      exact honly hex.choose hex.choose_spec.2
  · constructor
    · intro h
      cases h
    · intro hMs
      exact absurd ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMs⟩, hqr⟩ hex

/-- Under a unique embedded QR code submatrix `P_s`, the explicit loop `extractKeyRunWithOrder`
gives the same output as `extractKeyRun` for any complete candidate enumeration `order`. -/
theorem extractKeyRunWithOrder_eq_extractKeyRun (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (huniq : HasUniqueEmbeddedQRCode P s) (order : List (ι → ZMod 2))
    (horder : ∀ x : ι → ZMod 2, x ∈ order) {L : ℕ}
    (d : ι → ZMod 2) (es : Fin L → ι → ZMod 2) :
    extractKeyRunWithOrder P order d es = extractKeyRun P d es := by
  classical
  obtain ⟨hqr, honly⟩ := (hasUniqueEmbeddedQRCode_iff P s).mp huniq
  by_cases hMs : attackMatrix P d es *ᵥ s = 1
  · have hrhs : extractKeyRun P d es = some s :=
      (extractKeyRun_eq_some_iff P s huniq d es).mpr hMs
    rw [hrhs]
    unfold extractKeyRunWithOrder
    dsimp only
    have hsome : (order.find? fun s' ↦
        decide (attackMatrix P d es *ᵥ s' = 1 ∧ HasEmbeddedQRCode P s')).isSome := by
      rw [List.find?_isSome]
      exact ⟨s, horder s, decide_eq_true ⟨hMs, hqr⟩⟩
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hsome
    rw [hs']
    have hpred := List.find?_some hs'
    rw [decide_eq_true_eq] at hpred
    rw [honly s' hpred.2]
  · have hrhs : extractKeyRun P d es = none := by
      unfold extractKeyRun
      split_ifs with hex
      · exfalso
        have heq : hex.choose = s := honly hex.choose hex.choose_spec.2
        have hmem := hex.choose_spec.1
        rw [heq, candidateSolutions, Finset.mem_filter] at hmem
        exact hMs hmem.2
      · rfl
    rw [hrhs]
    unfold extractKeyRunWithOrder
    dsimp only
    rw [List.find?_eq_none]
    intro s' _
    simp only [decide_eq_true_eq, not_and]
    intro hMs' hqr'
    exact hMs (honly s' hqr' ▸ hMs')

/-- Exact counting form of Theorem 3.1: out of `(2^n)^{L+1}` uniform choices of
`(d, e_1, ..., e_L)`, a fraction `(2^L + 1) / 2^{L + 1} = 1 / 2 + 1 / 2^{L + 1}` recover `s`. -/
theorem extractKey_card_success (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (huniq : HasUniqueEmbeddedQRCode P s) (L : ℕ) :
    2 ^ (L + 1) *
        (Finset.univ.filter fun p : (ι → ZMod 2) × (Fin L → ι → ZMod 2) ↦
          extractKeyRun P p.1 p.2 = some s).card =
      (2 ^ L + 1) * (2 ^ Fintype.card ι) ^ (L + 1) := by
  classical
  obtain ⟨hqr, _⟩ := (hasUniqueEmbeddedQRCode_iff P s).mp huniq
  let E : Finset (ι → ZMod 2) :=
    Finset.univ.filter fun d : ι → ZMod 2 ↦ Even (hammingNorm (submatrixByVec P s *ᵥ d))
  let O : Finset (ι → ZMod 2) :=
    Finset.univ.filter fun d : ι → ZMod 2 ↦ ¬ Even (hammingNorm (submatrixByVec P s *ᵥ d))
  have hE : 2 * E.card = 2 ^ Fintype.card ι :=
    two_mul_card_even_mulVec ((hasEmbeddedQRCode_iff P s).mp hqr)
  have hpart : E.card + O.card = 2 ^ Fintype.card ι := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ι → ZMod 2)))
      (p := fun d ↦ Even (hammingNorm (submatrixByVec P s *ᵥ d)))
    simpa [E, O, Finset.card_univ, Fintype.card_fun, ZMod.card] using h
  have hO : 2 * O.card = 2 ^ Fintype.card ι := by omega
  have hOE : O.card = E.card := by omega
  let allEvenEs : Finset (Fin L → ι → ZMod 2) :=
    Finset.univ.filter fun es ↦ ∀ i : Fin L, Even (hammingNorm (submatrixByVec P s *ᵥ es i))
  have hallEven_card : allEvenEs.card = E.card ^ L := by
    have heq : allEvenEs = Fintype.piFinset (fun _ : Fin L ↦ E) := by
      ext es
      simp [allEvenEs, E]
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let notAllEvenEs : Finset (Fin L → ι → ZMod 2) := Finset.univ \ allEvenEs
  have hnotAll_card : notAllEvenEs.card + allEvenEs.card = (2 ^ Fintype.card ι) ^ L := by
    have hsub : allEvenEs ⊆ (Finset.univ : Finset (Fin L → ι → ZMod 2)) := Finset.subset_univ _
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    simpa [notAllEvenEs, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] using hc
  have hfail_eq :
      (Finset.univ.filter fun p : (ι → ZMod 2) × (Fin L → ι → ZMod 2) ↦
          ¬ extractKeyRun P p.1 p.2 = some s) = O ×ˢ notAllEvenEs := by
    ext ⟨d, es⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_sdiff, O, notAllEvenEs, allEvenEs,
      extractKeyRun_eq_some_iff P s huniq, attackMatrix_mulVec_eq_one_iff P s hqr, not_or]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ((ι → ZMod 2) × (Fin L → ι → ZMod 2))))
    (p := fun p ↦ extractKeyRun P p.1 p.2 = some s)
  simp only [hfail_eq, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card] at htot
  have h2pow : 2 ^ (L + 1) * E.card ^ (L + 1) = (2 ^ Fintype.card ι) ^ (L + 1) := by
    rw [← mul_pow, hE]
  have hfail_mul :
      2 ^ (L + 1) * (O.card * notAllEvenEs.card) + (2 ^ Fintype.card ι) ^ (L + 1) =
        2 ^ L * (2 ^ Fintype.card ι) ^ (L + 1) := by
    have hstep :
        2 ^ (L + 1) * (O.card * notAllEvenEs.card) + 2 ^ (L + 1) * (O.card * allEvenEs.card) =
          2 ^ (L + 1) * (O.card * (notAllEvenEs.card + allEvenEs.card)) := by ring
    rw [hnotAll_card] at hstep
    have hOall : 2 ^ (L + 1) * (O.card * allEvenEs.card) = (2 ^ Fintype.card ι) ^ (L + 1) := by
      rw [hOE, hallEven_card, ← pow_succ', h2pow]
    have hOtot :
        2 ^ (L + 1) * (O.card * (2 ^ Fintype.card ι) ^ L) =
          2 ^ L * (2 ^ Fintype.card ι) ^ (L + 1) := by
      calc
        2 ^ (L + 1) * (O.card * (2 ^ Fintype.card ι) ^ L)
            = 2 ^ L * ((2 * O.card) * (2 ^ Fintype.card ι) ^ L) := by ring
        _ = 2 ^ L * (2 ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ L) := by rw [hO]
        _ = 2 ^ L * (2 ^ Fintype.card ι) ^ (L + 1) := by rw [← pow_succ']
    omega
  have htot_mul :
      2 ^ (L + 1) *
          (Finset.univ.filter fun p : (ι → ZMod 2) × (Fin L → ι → ZMod 2) ↦
            extractKeyRun P p.1 p.2 = some s).card +
        2 ^ (L + 1) * (O.card * notAllEvenEs.card) =
      2 ^ (L + 1) * (2 ^ Fintype.card ι) ^ (L + 1) := by
    calc
      2 ^ (L + 1) *
            (Finset.univ.filter fun p : (ι → ZMod 2) × (Fin L → ι → ZMod 2) ↦
              extractKeyRun P p.1 p.2 = some s).card +
          2 ^ (L + 1) * (O.card * notAllEvenEs.card)
          = 2 ^ (L + 1) *
              ((Finset.univ.filter fun p : (ι → ZMod 2) × (Fin L → ι → ZMod 2) ↦
                extractKeyRun P p.1 p.2 = some s).card + O.card * notAllEvenEs.card) := by ring
      _ = 2 ^ (L + 1) * (2 ^ Fintype.card ι * (2 ^ Fintype.card ι) ^ L) := by rw [htot]
      _ = 2 ^ (L + 1) * (2 ^ Fintype.card ι) ^ (L + 1) := by rw [← pow_succ']
  have hlin1 :
      2 ^ (L + 1) * (2 ^ Fintype.card ι) ^ (L + 1) =
        2 ^ L * (2 ^ Fintype.card ι) ^ (L + 1) + 2 ^ L * (2 ^ Fintype.card ι) ^ (L + 1) := by
    rw [pow_succ]; ring
  have hlin2 :
      (2 ^ L + 1) * (2 ^ Fintype.card ι) ^ (L + 1) =
        2 ^ L * (2 ^ Fintype.card ι) ^ (L + 1) + (2 ^ Fintype.card ι) ^ (L + 1) := by
    ring
  omega

/-- **Theorem 3.1 (Sharp exact probability)** (`thm:correctprob`, `main.tex:356-434`):
On input an `X`-program `P` with a unique embedded quadratic residue code submatrix `P_s`,
a single iteration of Algorithm 1 with `L` generated rows outputs `some s` with exact probability
`1 / 2 + (1 / 2) ^ (L + 1)`. -/
theorem extractKey_prob_exact (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (huniq : HasUniqueEmbeddedQRCode P s) (L : ℕ) :
    extractKeyPMF P L (some s) = 1 / 2 + (1 / 2 : ℝ≥0∞) ^ (L + 1) := by
  rw [extractKeyPMF, PMF.map_apply, tsum_fintype]
  have hsum :
      (∑ p : (ι → ZMod 2) × (Fin L → ι → ZMod 2),
          if some s = extractKeyRun P p.1 p.2 then
            PMF.uniformOfFintype ((ι → ZMod 2) × (Fin L → ι → ZMod 2)) p else 0) =
        ((Finset.univ.filter fun p : (ι → ZMod 2) × (Fin L → ι → ZMod 2) ↦
          extractKeyRun P p.1 p.2 = some s).card : ℝ≥0∞) *
        ((2 ^ Fintype.card ι : ℝ≥0∞) ^ (L + 1))⁻¹ := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcard_tot :
        (Fintype.card ((ι → ZMod 2) × (Fin L → ι → ZMod 2)) : ℝ≥0∞) =
          (2 ^ Fintype.card ι : ℝ≥0∞) ^ (L + 1) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ',
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [PMF.uniformOfFintype_apply, hcard_tot]
    by_cases hp : extractKeyRun P p.1 p.2 = some s
    · simp [hp]
    · simp [hp, eq_comm]
  trans ((Finset.univ.filter fun p : (ι → ZMod 2) × (Fin L → ι → ZMod 2) ↦
      extractKeyRun P p.1 p.2 = some s).card : ℝ≥0∞) *
    ((2 ^ Fintype.card ι : ℝ≥0∞) ^ (L + 1))⁻¹
  · convert hsum
  have hcnt :
      ((2 : ℝ≥0∞) ^ (L + 1)) *
          ((Finset.univ.filter fun p : (ι → ZMod 2) × (Fin L → ι → ZMod 2) ↦
            extractKeyRun P p.1 p.2 = some s).card : ℝ≥0∞) =
        ((2 : ℝ≥0∞) ^ L + 1) * (2 ^ Fintype.card ι : ℝ≥0∞) ^ (L + 1) := by
    exact_mod_cast extractKey_card_success P s huniq L
  have hN0 : ((2 ^ Fintype.card ι : ℝ≥0∞) ^ (L + 1)) ≠ 0 := by positivity
  have hNtop : ((2 ^ Fintype.card ι : ℝ≥0∞) ^ (L + 1)) ≠ ⊤ := by finiteness
  have h2L0 : ((2 : ℝ≥0∞) ^ (L + 1)) ≠ 0 := by positivity
  have h2Ltop : ((2 : ℝ≥0∞) ^ (L + 1)) ≠ ⊤ := by finiteness
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  apply (ENNReal.mul_right_inj h2L0 h2Ltop).mp
  rw [← mul_assoc, hcnt, mul_assoc, ENNReal.mul_inv_cancel hN0 hNtop, mul_one]
  rw [mul_add, one_div, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel h2L0 h2Ltop]
  congr 1
  rw [pow_succ, mul_assoc, ENNReal.mul_inv_cancel h20 h2top, mul_one]

/-- **Theorem 3.1 (Strict lower bound)** (`thm:correctprob`, `main.tex:356-434`): Algorithm 1
succeeds with probability strictly greater than `1 / 2`. -/
theorem extractKey_prob_gt_half (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (huniq : HasUniqueEmbeddedQRCode P s) (L : ℕ) :
    (1 / 2 : ℝ≥0∞) < extractKeyPMF P L (some s) := by
  rw [extractKey_prob_exact P s huniq L]
  have hpos : (1 / 2 : ℝ≥0∞) ^ (L + 1) ≠ 0 := by
    rw [one_div, ← ENNReal.inv_pow]
    exact ENNReal.inv_ne_zero.mpr (by finiteness)
  have hfin : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by finiteness
  exact ENNReal.lt_add_right hfin hpos

/-- **Theorem 3.1 (Lower bound `≥ 1 / 2`)** (`thm:correctprob`, `main.tex:356-434`). -/
theorem extractKey_prob_ge_half (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (huniq : HasUniqueEmbeddedQRCode P s) (L : ℕ) :
    (1 / 2 : ℝ≥0∞) ≤ extractKeyPMF P L (some s) :=
  (extractKey_prob_gt_half P s huniq L).le

/-- **Formalization note on Theorem 3.1 (`main.tex:356-362`)**: over the full randomness
`(d, e_1, ..., e_L)` of Algorithm 1, the exact recovery probability `1 / 2 + 1 / 2^(L + 1)` is
never literally equal to `1 / 2`. -/
theorem extractKey_prob_ne_half (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (huniq : HasUniqueEmbeddedQRCode P s) (L : ℕ) :
    extractKeyPMF P L (some s) ≠ 1 / 2 :=
  (extractKey_prob_gt_half P s huniq L).ne'

/-- **Theorem 3.1 (Exact `1 / 2` over `d` for fixed `es`)** (`main.tex:428-430`): holding fixed
vectors `es` among which at least one `e_i` has odd-weight encoding `P_s e_i`, the recovery
probability over the uniform choice of `d` alone is literally `1 / 2`. -/
theorem extractKey_fixed_es_prob_eq_half (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (huniq : HasUniqueEmbeddedQRCode P s) {L : ℕ} (es : Fin L → ι → ZMod 2)
    (hodd : ∃ i : Fin L, ¬ Even (hammingNorm (submatrixByVec P s *ᵥ es i))) :
    extractKeyFixedEsPMF P es (some s) = 1 / 2 := by
  obtain ⟨hqr, _⟩ := (hasUniqueEmbeddedQRCode_iff P s).mp huniq
  rw [extractKeyFixedEsPMF, PMF.map_apply, tsum_fintype]
  have hiff (d : ι → ZMod 2) :
      extractKeyRun P d es = some s ↔ Even (hammingNorm (submatrixByVec P s *ᵥ d)) := by
    rw [extractKeyRun_eq_some_iff P s huniq, attackMatrix_mulVec_eq_one_iff P s hqr]
    obtain ⟨i, hi⟩ := hodd
    exact ⟨fun h ↦ h.resolve_right fun hall ↦ hi (hall i), Or.inl⟩
  have hsum :
      ∑ d : ι → ZMod 2,
          (if some s = extractKeyRun P d es then PMF.uniformOfFintype (ι → ZMod 2) d else 0) =
        ((Finset.univ.filter fun d : ι → ZMod 2 ↦
          Even (hammingNorm (submatrixByVec P s *ᵥ d))).card : ℝ≥0∞) *
        (2 ^ Fintype.card ι : ℝ≥0∞)⁻¹ := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card, Nat.cast_pow,
      Nat.cast_ofNat]
    by_cases hd : Even (hammingNorm (submatrixByVec P s *ᵥ d))
    · have hrun : extractKeyRun P d es = some s := (hiff d).mpr hd
      simp [hd, hrun]
    · have hrun : extractKeyRun P d es ≠ some s := fun h ↦ hd ((hiff d).mp h)
      simp [hd, hrun, eq_comm]
  trans ((Finset.univ.filter fun d : ι → ZMod 2 ↦
      Even (hammingNorm (submatrixByVec P s *ᵥ d))).card : ℝ≥0∞) *
    (2 ^ Fintype.card ι : ℝ≥0∞)⁻¹
  · convert hsum
  have hcnt :
      (2 : ℝ≥0∞) * ((Finset.univ.filter fun d : ι → ZMod 2 ↦
        Even (hammingNorm (submatrixByVec P s *ᵥ d))).card : ℝ≥0∞) =
      (2 ^ Fintype.card ι : ℝ≥0∞) := by
    exact_mod_cast two_mul_card_even_mulVec ((hasEmbeddedQRCode_iff P s).mp hqr)
  have hN0 : (2 ^ Fintype.card ι : ℝ≥0∞) ≠ 0 := by positivity
  have hNtop : (2 ^ Fintype.card ι : ℝ≥0∞) ≠ ⊤ := by finiteness
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  apply (ENNReal.mul_right_inj h20 h2top).mp
  rw [← mul_assoc, hcnt, ENNReal.mul_inv_cancel hN0 hNtop, one_div,
    ENNReal.mul_inv_cancel h20 h2top]

/-- When every fixed `e_i` happens to have even-weight encoding `P_s e_i`, Algorithm 1 recovers
`s` with probability `1` over `d`. -/
theorem extractKey_fixed_es_prob_eq_one (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (huniq : HasUniqueEmbeddedQRCode P s) {L : ℕ} (es : Fin L → ι → ZMod 2)
    (heven : ∀ i : Fin L, Even (hammingNorm (submatrixByVec P s *ᵥ es i))) :
    extractKeyFixedEsPMF P es (some s) = 1 := by
  obtain ⟨hqr, _⟩ := (hasUniqueEmbeddedQRCode_iff P s).mp huniq
  rw [extractKeyFixedEsPMF, PMF.map_apply, tsum_fintype]
  have hsum :
      ∑ d : ι → ZMod 2,
          (if some s = extractKeyRun P d es then PMF.uniformOfFintype (ι → ZMod 2) d else 0) =
        ∑ _d : ι → ZMod 2, (Fintype.card (ι → ZMod 2) : ℝ≥0∞)⁻¹ := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hrun : extractKeyRun P d es = some s := by
      rw [extractKeyRun_eq_some_iff P s huniq, attackMatrix_mulVec_eq_one_iff P s hqr]
      exact Or.inr heven
    rw [hrun, ite_eq_left rfl, PMF.uniformOfFintype_apply]
  trans ∑ _d : ι → ZMod 2, (Fintype.card (ι → ZMod 2) : ℝ≥0∞)⁻¹
  · convert hsum
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h0 : (Fintype.card (ι → ZMod 2) : ℝ≥0∞) ≠ 0 := by
    rw [Fintype.card_fun, ZMod.card]
    positivity
  have htop : (Fintype.card (ι → ZMod 2) : ℝ≥0∞) ≠ ⊤ := by finiteness
  exact ENNReal.mul_inv_cancel h0 htop

/-- **Footnote 2 (Repetition amplification)** (`main.tex:129, 440`): repeating `t` independent
iterations of Algorithm 1 fails to recover `s` on every trial with probability at most `(1 / 2)^t`,
so succeeds with probability at least `1 - (1 / 2)^t`. -/
theorem extractKey_repeated_success_prob_ge (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (huniq : HasUniqueEmbeddedQRCode P s) (L t : ℕ) :
    1 - (1 / 2 : ℝ) ^ t ≤
      1 - (1 - (extractKeyPMF P L (some s)).toReal) ^ t := by
  have hp : (extractKeyPMF P L (some s)).toReal = 1 / 2 + (1 / 2 : ℝ) ^ (L + 1) := by
    rw [extractKey_prob_exact P s huniq L, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_pow]
    norm_num
  have hfail_nonneg : 0 ≤ 1 - (extractKeyPMF P L (some s)).toReal := by
    rw [hp]
    have hpow : (1 / 2 : ℝ) ^ (L + 1) ≤ 1 / 2 := by
      have h1 : (1 / 2 : ℝ) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc
        (1 / 2 : ℝ) ^ (L + 1) = (1 / 2 : ℝ) ^ L * (1 / 2) := pow_succ _ _
        _ ≤ 1 * (1 / 2) := by linarith
        _ = 1 / 2 := one_mul _
    linarith
  have hfail_le : 1 - (extractKeyPMF P L (some s)).toReal ≤ 1 / 2 := by
    rw [hp]
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L + 1) := by positivity
    linarith
  have hpow_le : (1 - (extractKeyPMF P L (some s)).toReal) ^ t ≤ (1 / 2 : ℝ) ^ t :=
    pow_le_pow_left₀ hfail_nonneg hfail_le t
  linarith

end Probabilistic

/-! ### Supporting linear-algebraic facts for Claim 3.1 and Section 4 -/

section LinearAlgebraFacts

/-- Exact candidate solution count (`main.tex:450`): whenever the linear system `M s = 1` over
`ZMod 2` is consistent, the solution set `{x | M x = 1}` has cardinality `2 ^ (n - rank M)`. -/
theorem card_candidateSolutions_eq_two_pow_sub_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (M : Matrix (Fin L) ι (ZMod 2))
    (hcons : ∃ s : ι → ZMod 2, M *ᵥ s = 1) :
    (candidateSolutions M).card = 2 ^ (Fintype.card ι - M.rank) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hcons
  have hbij : (candidateSolutions M).card = Nat.card (LinearMap.ker M.mulVecLin) := by
    let _ : Fintype (LinearMap.ker M.mulVecLin) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun x hx ↦ ⟨x - s₀, ?_⟩) ?_ ?_ ?_
    · simp only [candidateSolutions, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_sub, hx, hs₀, sub_self]
    · intro x _
      exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      have hval : x₁ - s₀ = x₂ - s₀ := congrArg Subtype.val h
      exact sub_left_inj.mp hval
    · intro ⟨v, hv⟩ _
      refine ⟨v + s₀, ?_, ?_⟩
      · simp only [candidateSolutions, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mulVec_add, show M *ᵥ v = 0 from hv, hs₀, zero_add]
      · ext i
        simp
  rw [hbij, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
  congr 1
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hnull
  have hrank : M.rank = Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) := by
    rw [Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun (ZMod 2) (Fin L))
      (Pi.basisFun (ZMod 2) ι)]
    rfl
  omega

/-- Row restriction cannot increase matrix rank (`main.tex:453-454, 552-553`). -/
theorem rank_submatrixByVec_le_rank {ρ ι : Type*} [Finite ρ] [Fintype ι]
    (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2) :
    (submatrixByVec P s).rank ≤ P.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro v ⟨r, rfl⟩
  exact ⟨r.1, (submatrixByVec_row P s r).symm⟩

/-- If an embedded submatrix `P_s` has full column rank `n`, then `P` itself has rank `n`
(`main.tex:453-454, 552-553`). -/
theorem rank_eq_card_of_rank_submatrixByVec {ρ ι : Type*} [Finite ρ] [Fintype ι]
    (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (hrank : (submatrixByVec P s).rank = Fintype.card ι) :
    P.rank = Fintype.card ι := by
  have hle : P.rank ≤ Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_row]
    calc
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range P.row))
          ≤ Module.finrank (ZMod 2) (ι → ZMod 2) := Submodule.finrank_le _
      _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card (ZMod 2)
  have hge : Fintype.card ι ≤ P.rank := hrank ▸ rank_submatrixByVec_le_rank P s
  omega

/-- Once a nonzero secret vector `s` is recovered, the orthogonal hyperplane `{x | x · s = 0}`
has exactly `2 ^ (n - 1)` bitstrings (half of `(ZMod 2)^n`), enabling trivial classical forging
with orthogonality probability `1` (`main.tex:124-126, 296-297`). -/
theorem two_mul_card_orthogonal_hyperplane {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ZMod 2} (hs : s ≠ 0) :
    2 * (Finset.univ.filter fun x : ι → ZMod 2 ↦ x ⬝ᵥ s = 0).card = 2 ^ Fintype.card ι := by
  classical
  have hex : ∃ j : ι, s j = 1 := by
    by_contra h
    push Not at h
    apply hs
    ext j
    rcases zmod2_eq_zero_or_one' (s j) with h0 | h1
    · exact h0
    · exact absurd h1 (h j)
  obtain ⟨j₀, hj₀⟩ := hex
  let e₀ : ι → ZMod 2 := Pi.single j₀ 1
  have he₀ : e₀ ⬝ᵥ s = 1 := by
    simp [e₀, dotProduct, Pi.single_apply, hj₀]
  have hflip (x : ι → ZMod 2) : (x + e₀) ⬝ᵥ s = 0 ↔ x ⬝ᵥ s ≠ 0 := by
    rw [add_dotProduct, he₀]
    rcases zmod2_eq_zero_or_one' (x ⬝ᵥ s) with h0 | h1
    · simp [h0]
    · simp [h1, CharTwo.add_self_eq_zero]
  have hbij :
      (Finset.univ.filter fun x : ι → ZMod 2 ↦ x ⬝ᵥ s ≠ 0).card =
        (Finset.univ.filter fun x : ι → ZMod 2 ↦ x ⬝ᵥ s = 0).card := by
    refine Finset.card_bij (fun x _ ↦ x + e₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (hflip x).mpr hx
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨x + e₀, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h ↦ ((hflip x).mp h) hx
      · ext i
        simp [add_assoc, CharTwo.add_self_eq_zero]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ι → ZMod 2))) (p := fun x ↦ x ⬝ᵥ s = 0)
  rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card] at hpart
  omega

/-- Uniform distribution over the orthogonal hyperplane `{x | x · s = 0}` used by a classical
prover once `s` is recovered (`main.tex:124-126, 296-297`). -/
noncomputable def forgedOrthogonalPMF {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ZMod 2) :
    PMF (ι → ZMod 2) :=
  let _ : Nonempty {x : ι → ZMod 2 // x ⬝ᵥ s = 0} := ⟨⟨0, zero_dotProduct s⟩⟩
  (PMF.uniformOfFintype {x : ι → ZMod 2 // x ⬝ᵥ s = 0}).map Subtype.val

/-- Uniform sampling from the orthogonal hyperplane `{x | x · s = 0}` passes the verifier's
orthogonality check with probability `1` (`main.tex:124-126, 296-297`). -/
theorem forged_orthogonal_prob_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ZMod 2) :
    (forgedOrthogonalPMF s).toOuterMeasure {x : ι → ZMod 2 | x ⬝ᵥ s = 0} = 1 := by
  classical
  rw [forgedOrthogonalPMF, PMF.toOuterMeasure_map_apply]
  have huniv :
      (Subtype.val : {x : ι → ZMod 2 // x ⬝ᵥ s = 0} → ι → ZMod 2) ⁻¹'
        {x : ι → ZMod 2 | x ⬝ᵥ s = 0} = Set.univ := by
    ext ⟨x, hx⟩
    exact ⟨fun _ ↦ trivial, fun _ ↦ hx⟩
  rw [huniv, PMF.toOuterMeasure_apply]
  simp only [Set.indicator_univ, tsum_fintype, PMF.uniformOfFintype_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hpos : 0 < Fintype.card {x : ι → ZMod 2 // x ⬝ᵥ s = 0} :=
    @Fintype.card_pos _ _ ⟨⟨0, zero_dotProduct s⟩⟩
  have h0 : (Fintype.card {x : ι → ZMod 2 // x ⬝ᵥ s = 0} : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact ENNReal.mul_inv_cancel h0 (by finiteness)

end LinearAlgebraFacts

end Papers.arxiv_1912_05547
