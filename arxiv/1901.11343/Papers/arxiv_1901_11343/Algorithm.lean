module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elsholtz, Clemens Heuberger,
   Daniel Krenn, "Algorithmic counting of nonequivalent compact Huffman codes", arXiv:1901.11343
   (v4), https://arxiv.org/abs/1901.11343, DOI: https://doi.org/10.1007/s00200-022-00593-0.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_11343.QueryDiv

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operational Execution and Correctness of Algorithms 1 and 2 (`Sections 3, 5`)

This module formalizes the computable precision-`N` power series arithmetic, operational execution,
functional correctness, OEIS initial segments, and exact high-level operation and operand bit-size
trace invariants of Algorithm 1 (`pseudocode.tex`) and Algorithm 2 (`code-excerpt.tex`) of Elsholtz,
Heuberger, and Krenn, `arXiv:1901.11343v4`, under standard Lean axioms:

* `TruncSeries`, `runAlgorithm1`, `runAlgorithm2`: executable integer implementations of Algorithm 1
  (`pseudocode.tex`) and Algorithm 2 (`code-excerpt.tex`, including the `hp_j + sigma_j < N`
  shift-and-accumulate guard), recording exact operation counts `(\mathbf{D}, \mathbf{M},
  \mathbf{A}, \mathbf{S}, \mathbf{O})`, measured operand bit-lengths, and live register counts.
* `runAlgorithm1_result_eq`, `runAlgorithm2_result_eq`, `computeGSeqList_eq`: proof that both
  algorithms output `[g_t(0), …, g_t(N - 1)]`, together with kernel-verified 12-term segments for
  `t = 2, 3, 4` matching OEIS `A002572`, `A176485`, and `A176503`
  (`unit-fractions-calc-time.tex:213-225`).
* `alg2_trace_bounds`: exact loop and division operation counts, live register count (`7`), and
  `\frac{(\log N)^2}{2 \log 2 \log t} + O(\log N)` operand bit-length bounds from Lemma 4.2.
-/

public section

namespace Papers.arxiv_1901_11343

/-! ### 1. Computable precision-`N` integer power series (`TruncSeries N`) -/

/-- Computable representation of an integer formal power series truncated to precision `N`
(`unit-fractions-calc-time.tex:478-479`). -/
abbrev TruncSeries (N : ℕ) : Type :=
  Fin N → ℤ

/-- Maximum `intBitLength` across all `N` coefficients of a precision-`N` series. -/
def seriesMaxBits {N : ℕ} (a : TruncSeries N) : ℕ :=
  ((List.finRange N).map fun i ↦ intBitLength (a i)).foldr max 0

/-- Total bit-length needed to store all `N` coefficients of a precision-`N` series (counting at
least `1` bit per slot). -/
def seriesTotalBits {N : ℕ} (a : TruncSeries N) : ℕ :=
  ((List.finRange N).map fun i ↦ max 1 (intBitLength (a i))).sum

/-- `seriesMaxBits a ≤ B` holds if and only if every coefficient `a i` has `intBitLength ≤ B`. -/
theorem seriesMaxBits_le_iff {N B : ℕ} {a : TruncSeries N} :
    seriesMaxBits a ≤ B ↔ ∀ i : Fin N, intBitLength (a i) ≤ B := by
  unfold seriesMaxBits
  have hfold : ∀ (l : List (Fin N)),
      (l.map fun i ↦ intBitLength (a i)).foldr max 0 ≤ B ↔
        ∀ i ∈ l, intBitLength (a i) ≤ B := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.foldr_cons, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]
  rw [hfold]
  exact ⟨fun h i ↦ h i (List.mem_finRange i), fun h i _ ↦ h i⟩

/-- Total bit-length of a precision-`N` series is at most `N * max 1 (seriesMaxBits a)`. -/
theorem seriesTotalBits_le_mul_max {N : ℕ} (a : TruncSeries N) :
    seriesTotalBits a ≤ N * max 1 (seriesMaxBits a) := by
  unfold seriesTotalBits
  have hlen : ((List.finRange N).map fun i ↦ max 1 (intBitLength (a i))).length = N := by
    simp only [List.length_map, List.length_finRange]
  have hall : ∀ x ∈ ((List.finRange N).map fun i ↦ max 1 (intBitLength (a i))),
      x ≤ max 1 (seriesMaxBits a) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact max_le_max le_rfl (seriesMaxBits_le_iff.mp le_rfl i)
  simpa only [hlen, smul_eq_mul] using List.sum_le_length_nsmul _ (max 1 (seriesMaxBits a)) hall

/-- Truncate a formal power series `f : ℤ⟦X⟧` to `TruncSeries N`. -/
noncomputable def ofSeries (N : ℕ) (f : _root_.PowerSeries ℤ) : TruncSeries N :=
  fun i ↦ _root_.PowerSeries.coeff i.val f

/-- Constant series `1` in `TruncSeries N`. -/
def truncOne (N : ℕ) : TruncSeries N :=
  fun i ↦ if i.val = 0 then 1 else 0

/-- Zero series `0` in `TruncSeries N`. -/
def truncZero (N : ℕ) : TruncSeries N :=
  fun _ ↦ 0

/-- Truncated shifted geometric series `q^h / (1 - q^h) mod q^N` (`pseudocode.tex:13-16`,
`code-excerpt.tex:30-33`). -/
def truncGeomFactor (N h : ℕ) : TruncSeries N :=
  fun i ↦ if 1 ≤ i.val ∧ h ∣ i.val then 1 else 0

/-- Truncated power series addition (`\mathbf{A}`). -/
def truncAdd (N : ℕ) (a b : TruncSeries N) : TruncSeries N :=
  fun i ↦ a i + b i

/-- Truncated power series subtraction (`\mathbf{A}`). -/
def truncSub (N : ℕ) (a b : TruncSeries N) : TruncSeries N :=
  fun i ↦ a i - b i

/-- Truncated left-shift `q^s * a mod q^N` (`pseudocode.tex:22`, `code-excerpt.tex:48-50`). -/
def truncShift (N s : ℕ) (a : TruncSeries N) : TruncSeries N :=
  fun i ↦ if h : s ≤ i.val then a ⟨i.val - s, by omega⟩ else 0

/-- Truncated Cauchy product `a * b mod q^N` (`\mathbf{M}`, `code-excerpt.tex:35`). -/
def truncMul (N : ℕ) (a b : TruncSeries N) : TruncSeries N :=
  fun i ↦
    ((List.finRange (i.val + 1)).map fun k ↦
      a ⟨k.val, by omega⟩ * b ⟨i.val - k.val, by omega⟩).sum

/-- Computable `k`-step Newton–Raphson inversion iterate in `TruncSeries N`. -/
def truncInvAux (N : ℕ) (den : TruncSeries N) : ℕ → TruncSeries N
  | 0 => truncOne N
  | k + 1 =>
    let g := truncInvAux N den k
    truncAdd N g (truncMul N g (truncSub N (truncOne N) (truncMul N den g)))

/-- Computable power series inverse `den⁻¹ mod q^N` (assuming `den 0 = 1`). -/
def truncInv (N : ℕ) (den : TruncSeries N) : TruncSeries N :=
  truncInvAux N den (Nat.clog 2 N)

/-- Computable truncated power series division `num / den mod q^N` (`\mathbf{D}`,
`pseudocode.tex:25`, `code-excerpt.tex:71`). -/
def truncDiv (N : ℕ) (num den : TruncSeries N) : TruncSeries N :=
  truncMul N num (truncInv N den)

private lemma truncOne_eq_ofSeries (N : ℕ) :
    truncOne N = ofSeries N 1 := by
  funext i
  simp only [truncOne, ofSeries, _root_.PowerSeries.coeff_one]

private lemma truncGeomFactor_eq_ofSeries (N h : ℕ) :
    truncGeomFactor N h = ofSeries N (shiftedGeomSeries h) := by
  funext i
  simp only [truncGeomFactor, ofSeries, coeff_shiftedGeomSeries]

private lemma truncAdd_ofSeries (N : ℕ) (f g : _root_.PowerSeries ℤ) :
    truncAdd N (ofSeries N f) (ofSeries N g) = ofSeries N (f + g) := by
  funext i
  simp only [truncAdd, ofSeries, map_add]

private lemma truncSub_ofSeries (N : ℕ) (f g : _root_.PowerSeries ℤ) :
    truncSub N (ofSeries N f) (ofSeries N g) = ofSeries N (f - g) := by
  funext i
  simp only [truncSub, ofSeries, map_sub]

private lemma truncShift_ofSeries (N s : ℕ) (f : _root_.PowerSeries ℤ) :
    truncShift N s (ofSeries N f) =
      ofSeries N ((_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ s * f) := by
  funext i
  simp only [truncShift, ofSeries]
  split_ifs with h
  · symm
    conv_lhs => rw [show i.val = (i.val - s) + s by omega, mul_comm,
      _root_.PowerSeries.coeff_mul_X_pow]
  · symm
    rw [_root_.PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    rw [_root_.PowerSeries.coeff_X_pow, ite_eq_right (by omega : a ≠ s), zero_mul]

private lemma truncMul_ofSeries (N : ℕ) (f g : _root_.PowerSeries ℤ) :
    truncMul N (ofSeries N f) (ofSeries N g) = ofSeries N (f * g) := by
  funext i
  simp only [truncMul, ofSeries]
  rw [_root_.PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ _root_.PowerSeries.coeff a f * _root_.PowerSeries.coeff b g),
    ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_def]

private lemma truncInvAux_ofSeries (N : ℕ) (φ : _root_.PowerSeries ℤ) (k : ℕ) :
    truncInvAux N (ofSeries N φ) k = ofSeries N (PaperLib.PowerSeries.newtonInv φ 1 k) := by
  induction k with
  | zero =>
    simp only [truncInvAux, PaperLib.PowerSeries.newtonInv_zero, inv_one, Units.val_one,
      map_one, truncOne_eq_ofSeries]
  | succ k ih =>
    rw [PaperLib.PowerSeries.newtonInv_succ_eq_add]
    simp only [truncInvAux, ih, truncOne_eq_ofSeries, truncMul_ofSeries, truncSub_ofSeries,
      truncAdd_ofSeries]

private lemma truncDiv_ofSeries (N : ℕ) (ψ φ : _root_.PowerSeries ℤ)
    (hφ : _root_.PowerSeries.constantCoeff φ = 1) :
    ∀ i : Fin N,
      truncDiv N (ofSeries N ψ) (ofSeries N φ) i =
        _root_.PowerSeries.coeff i.val (ψ * _root_.PowerSeries.invOfUnit φ 1) := by
  intro i
  have hφ_unit : _root_.PowerSeries.constantCoeff φ = ↑(1 : ℤˣ) := hφ
  unfold truncDiv truncInv
  rw [truncInvAux_ofSeries, truncMul_ofSeries, ofSeries]
  rw [_root_.PowerSeries.coeff_mul, _root_.PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  have hb_pow : b < 2 ^ Nat.clog 2 N :=
    lt_of_lt_of_le (by omega : b < N) (Nat.le_pow_clog (by decide) N)
  rw [PaperLib.PowerSeries.coeff_newtonInv_eq_invOfUnit hφ_unit (Nat.clog 2 N) hb_pow]

private lemma truncOne_init0 (t N : ℕ) :
    truncOne N = ofSeries N (shiftedGeomProdSeries t 0) ∧
    truncOne N = ofSeries N (huffmanNumPartial t 0) ∧
    truncOne N = ofSeries N (huffmanDenPartial t 0) := by
  simp only [truncOne_eq_ofSeries, shiftedGeomProdSeries_zero, huffmanNumPartial_zero,
    huffmanDenPartial_zero, and_self]

/-! ### 2. Operational Execution of Algorithm 1 (`pseudocode.tex`) and Algorithm 2
(`code-excerpt.tex`) -/

/-- High-level operation and memory trace for Section 3 (`\eqref{eq:cost-ps-operations}`,
`unit-fractions-calc-time.tex:469-522`) and Section 6 (`\label{rem:space}`). -/
@[ext]
structure AlgTrace where
  /-- Number of precision-`N` power series divisions (`\mathbf{D}`). -/
  countD : ℕ
  /-- Number of precision-`N` power series multiplications (`\mathbf{M}`). -/
  countM : ℕ
  /-- Number of precision-`N` power series additions/subtractions (`\mathbf{A}`). -/
  countA : ℕ
  /-- Number of other precision-`N` power series operations (`\mathbf{S}`). -/
  countS : ℕ
  /-- Number of scalar/index operations (`\mathbf{O}`). -/
  countO : ℕ
  /-- Maximum coefficient `intBitLength` across all live operands of `\mathbf{M}`, `\mathbf{A}`,
  and `\mathbf{D}`. -/
  maxOperandBits : ℕ
  /-- Peak number of precision-`N` series registers simultaneously allocated. -/
  peakSeriesRegs : ℕ
  deriving DecidableEq, Repr

/-- Sequential composition of two `AlgTrace` records. -/
def AlgTrace.seq (t₁ t₂ : AlgTrace) : AlgTrace where
  countD := t₁.countD + t₂.countD
  countM := t₁.countM + t₂.countM
  countA := t₁.countA + t₂.countA
  countS := t₁.countS + t₂.countS
  countO := t₁.countO + t₂.countO
  maxOperandBits := max t₁.maxOperandBits t₂.maxOperandBits
  peakSeriesRegs := max t₁.peakSeriesRegs t₂.peakSeriesRegs

/-- Result of executing a coefficient-extraction algorithm at precision `N`: the output series
register together with its recorded execution trace. -/
@[ext]
structure AlgRunResult (N : ℕ) where
  /-- Computed precision-`N` coefficient vector. -/
  result : TruncSeries N
  /-- Recorded high-level operation counts, operand bit-sizes, and memory footprint. -/
  trace : AlgTrace

private def alg1LoopAux (t N : ℕ) :
    (fuel j hp_j sigma_j : ℕ) → (signIsPos : Bool) →
    (prod num den : TruncSeries N) → AlgTrace →
    (TruncSeries N × TruncSeries N × AlgTrace)
  | 0, _, _, _, _, _, num, den, tr => (num, den, tr)
  | fuel + 1, j, hp_j, sigma_j, signIsPos, prod, num, den, tr =>
    let j' := j + 1
    let hp' := 1 + t * hp_j
    let sig' := sigma_j + hp'
    let sign' := !signIsPos
    let trHeader := AlgTrace.seq tr ⟨0, 0, 0, 0, 6, 0, 5⟩
    if sig' > N then
      (num, den, trHeader)
    else
      let newFactor := truncGeomFactor N hp'
      let newProd := truncMul N prod newFactor
      let shifted := truncShift N hp' newProd
      let den' := if sign' then truncAdd N den newProd else truncSub N den newProd
      let num' := if sign' then truncAdd N num shifted else truncSub N num shifted
      let stepMaxBits :=
        max (max (seriesMaxBits prod) (seriesMaxBits newFactor))
            (max (max (seriesMaxBits den) (seriesMaxBits newProd))
                 (max (seriesMaxBits num) (seriesMaxBits shifted)))
      let trStep := AlgTrace.seq trHeader ⟨0, 1, 2, 3, 0, stepMaxBits, 5⟩
      alg1LoopAux t N fuel j' hp' sig' sign' newProd num' den' trStep

/-- **Algorithm 1 (`pseudocode.tex`, `\label{algorithm:pseudo-code}`)**: operational execution of
the pseudocode with break condition `sigma_j > N`. -/
def runAlgorithm1 (t N : ℕ) : AlgRunResult N :=
  let initTrace : AlgTrace := ⟨0, 0, 0, 3, 4, 0, 5⟩
  let (num, den, loopTr) :=
    alg1LoopAux t N (N + 1) 0 0 0 true (truncOne N) (truncOne N) (truncOne N) initTrace
  let divTr : AlgTrace :=
    ⟨1, 0, 0, 2, 0, max (seriesMaxBits num) (seriesMaxBits den), 5⟩
  ⟨truncDiv N num den, AlgTrace.seq loopTr divTr⟩

private def alg2LoopAux (t N : ℕ) :
    (fuel j hp_j sigma_j : ℕ) → (signIsPos : Bool) →
    (prod num den : TruncSeries N) → AlgTrace →
    (TruncSeries N × TruncSeries N × AlgTrace)
  | 0, _, _, _, _, _, num, den, tr => (num, den, tr)
  | fuel + 1, j, hp_j, sigma_j, signIsPos, prod, num, den, tr =>
    let j' := j + 1
    let hp' := 1 + t * hp_j
    let sig' := sigma_j + hp'
    let sign' := !signIsPos
    let trHeader := AlgTrace.seq tr ⟨0, 0, 0, 0, 6, 0, 7⟩
    if sig' ≥ N then
      (num, den, trHeader)
    else
      let newFactor := truncGeomFactor N hp'
      let newProd := truncMul N prod newFactor
      let den' := if sign' then truncAdd N den newProd else truncSub N den newProd
      if hp' + sig' < N then
        let shifted := truncShift N hp' newProd
        let num' := if sign' then truncAdd N num shifted else truncSub N num shifted
        let stepMaxBits :=
          max (max (seriesMaxBits prod) (seriesMaxBits newFactor))
              (max (max (seriesMaxBits den) (seriesMaxBits newProd))
                   (max (seriesMaxBits num) (seriesMaxBits shifted)))
        let trStep := AlgTrace.seq trHeader ⟨0, 1, 2, 6, 3, stepMaxBits, 7⟩
        alg2LoopAux t N fuel j' hp' sig' sign' newProd num' den' trStep
      else
        let stepMaxBits :=
          max (max (seriesMaxBits prod) (seriesMaxBits newFactor))
              (max (seriesMaxBits den) (seriesMaxBits newProd))
        let trStep := AlgTrace.seq trHeader ⟨0, 1, 1, 3, 3, stepMaxBits, 7⟩
        alg2LoopAux t N fuel j' hp' sig' sign' newProd num den' trStep

/-- Outer-loop phase of Algorithm 2 (`code-excerpt.tex:2-65`), separated from the final power series
division for Remark 6.1. -/
def runAlgorithm2Loop (t N : ℕ) : TruncSeries N × TruncSeries N × AlgTrace :=
  let initTrace : AlgTrace := ⟨0, 0, 0, 10, 4, 0, 7⟩
  alg2LoopAux t N (N + 1) 0 0 0 true (truncOne N) (truncOne N) (truncOne N) initTrace

/-- Division and cleanup phase of Algorithm 2 (`code-excerpt.tex:66-74`). -/
def runAlgorithm2Div (N : ℕ) (num den : TruncSeries N) : AlgRunResult N :=
  let divTr : AlgTrace :=
    ⟨1, 0, 0, 6, 0, max (seriesMaxBits num) (seriesMaxBits den), 7⟩
  ⟨truncDiv N num den, divTr⟩

/-- **Algorithm 2 (`code-excerpt.tex`, `\label{algorithm:code-excerpt}`)**: operational execution of
the FLINT C implementation with break condition `sigma_j >= N`, auxiliary swap register, and
`hp_j + sigma_j < N` guard. -/
def runAlgorithm2 (t N : ℕ) : AlgRunResult N :=
  let (num, den, loopTr) := runAlgorithm2Loop t N
  let divRes := runAlgorithm2Div N num den
  ⟨divRes.result, AlgTrace.seq loopTr divRes.trace⟩

/-- Computable list of the first `N` values `[g_t(0), …, g_t(N - 1)]` produced by Algorithm 2. -/
def computeGSeqList (t N : ℕ) : List ℕ :=
  List.ofFn fun i : Fin N ↦ ((runAlgorithm2 t N).result i).natAbs

/-- Operation counts of `runAlgorithm2Div`: `countD = 1`, `countM = 0`, `countA = 0`. -/
theorem runAlgorithm2Div_trace_counts (N : ℕ) (num den : TruncSeries N) :
    (runAlgorithm2Div N num den).trace.countD = 1 ∧
    (runAlgorithm2Div N num den).trace.countM = 0 ∧
    (runAlgorithm2Div N num den).trace.countA = 0 :=
  by unfold runAlgorithm2Div; exact ⟨rfl, rfl, rfl⟩

/-- Each component series register at the loop/division boundary of Algorithm 2 has `seriesMaxBits`
bounded by `(runAlgorithm2 t N).trace.maxOperandBits`. -/
theorem alg2_loopOut_bits_le_trace (t N : ℕ) :
    seriesMaxBits (runAlgorithm2Loop t N).1 ≤ (runAlgorithm2 t N).trace.maxOperandBits ∧
    seriesMaxBits (runAlgorithm2Loop t N).2.1 ≤ (runAlgorithm2 t N).trace.maxOperandBits ∧
    (runAlgorithm2Loop t N).2.2.maxOperandBits ≤ (runAlgorithm2 t N).trace.maxOperandBits := by
  dsimp only [runAlgorithm2, runAlgorithm2Div, AlgTrace.seq]
  exact ⟨le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _),
    le_max_left _ _⟩

/-! ### 3. Loop Invariants, Functional Correctness, OEIS Values, and Trace Bounds -/

private lemma sign_bool_pow (j : ℕ) :
    (if decide (j % 2 = 0) then (1 : _root_.PowerSeries ℤ) else -1) =
      (-1 : _root_.PowerSeries ℤ) ^ j := by
  by_cases he : j % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    rw [decide_eq_true he, ite_eq_left rfl, hm, pow_mul, neg_one_sq, one_pow]
  · obtain ⟨m, hm⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    rw [decide_eq_false he, hm, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    rfl

private lemma not_decide_mod_two (j : ℕ) :
    (!decide (j % 2 = 0)) = decide ((j + 1) % 2 = 0) := by
  by_cases he : j % 2 = 0
  · have hne : (j + 1) % 2 ≠ 0 := by omega
    rw [decide_eq_true he, decide_eq_false hne]
    rfl
  · have he' : (j + 1) % 2 = 0 := by omega
    rw [decide_eq_false he, decide_eq_true he']
    rfl

private lemma partial_maxBits_bound {t N K : ℕ} (ht : 1 ≤ t) {B : ℕ}
    (hB1 : 1 ≤ B)
    (hgeom : ∀ j ≤ K, ∀ n < N,
      intBitLength (_root_.PowerSeries.coeff n (geomProdSeries t j)) ≤ B)
    (hpart : ∀ j ≤ K, ∀ n < N,
      intBitLength (_root_.PowerSeries.coeff n (huffmanNumPartial t j)) ≤ B ∧
      intBitLength (_root_.PowerSeries.coeff n (huffmanDenPartial t j)) ≤ B) :
    ∀ j ≤ K,
      seriesMaxBits (ofSeries N (shiftedGeomProdSeries t j)) ≤ B ∧
      seriesMaxBits (truncGeomFactor N (hp t (j + 1))) ≤ B ∧
      seriesMaxBits (truncShift N (hp t j) (ofSeries N (shiftedGeomProdSeries t j))) ≤ B ∧
      seriesMaxBits (ofSeries N (huffmanNumPartial t j)) ≤ B ∧
      seriesMaxBits (ofSeries N (huffmanDenPartial t j)) ≤ B := by
  intro j hj
  have hbit01 : ∀ z : ℤ, (z = 0 ∨ z = 1) → intBitLength z ≤ B := by
    rintro z (rfl | rfl)
    · rw [intBitLength_zero]; exact Nat.zero_le B
    · rw [intBitLength_one]; exact hB1
  have hprod_bits : ∀ i : Fin N,
      intBitLength (ofSeries N (shiftedGeomProdSeries t j) i) ≤ B := by
    intro i
    simp only [ofSeries]
    by_cases hlt : i.val < sigma t j
    · rw [coeff_shiftedGeomProdSeries_of_lt_sigma ht hlt]
      exact hbit01 0 (Or.inl rfl)
    · push Not at hlt
      rw [shiftedGeomProdSeries_eq_X_pow_sigma_mul ht j]
      have hshift : _root_.PowerSeries.coeff i.val
          (_root_.PowerSeries.X ^ (sigma t j) * geomProdSeries t j) =
          _root_.PowerSeries.coeff (i.val - sigma t j) (geomProdSeries t j) := by
        conv_lhs => rw [show i.val = (i.val - sigma t j) + sigma t j by omega, mul_comm,
          _root_.PowerSeries.coeff_mul_X_pow]
      rw [hshift]
      exact hgeom j hj (i.val - sigma t j) (by omega)
  refine ⟨seriesMaxBits_le_iff.mpr hprod_bits,
    seriesMaxBits_le_iff.mpr fun i ↦ ?_,
    seriesMaxBits_le_iff.mpr fun i ↦ ?_,
    seriesMaxBits_le_iff.mpr fun i ↦ (hpart j hj i.val i.isLt).1,
    seriesMaxBits_le_iff.mpr fun i ↦ (hpart j hj i.val i.isLt).2⟩
  · simp only [truncGeomFactor]
    split_ifs
    · exact hbit01 1 (Or.inr rfl)
    · exact hbit01 0 (Or.inl rfl)
  · simp only [truncShift]
    split_ifs with hs
    · exact hprod_bits ⟨i.val - hp t j, by omega⟩
    · exact hbit01 0 (Or.inl rfl)

private lemma exists_trivial_maxBits_bound (t N K : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ j ≤ K,
      seriesMaxBits (ofSeries N (shiftedGeomProdSeries t j)) ≤ B ∧
      seriesMaxBits (truncGeomFactor N (hp t (j + 1))) ≤ B ∧
      seriesMaxBits (truncShift N (hp t j) (ofSeries N (shiftedGeomProdSeries t j))) ≤ B ∧
      seriesMaxBits (ofSeries N (huffmanNumPartial t j)) ≤ B ∧
      seriesMaxBits (ofSeries N (huffmanDenPartial t j)) ≤ B := by
  let f : ℕ → ℕ := fun k ↦
    max (max (seriesMaxBits (ofSeries N (shiftedGeomProdSeries t k)))
             (seriesMaxBits (truncGeomFactor N (hp t (k + 1)))))
        (max (seriesMaxBits (truncShift N (hp t k) (ofSeries N (shiftedGeomProdSeries t k))))
             (max (seriesMaxBits (ofSeries N (huffmanNumPartial t k)))
                  (seriesMaxBits (ofSeries N (huffmanDenPartial t k)))))
  refine ⟨1 + (Finset.range (K + 2)).sup f, by omega, fun j hj ↦ ?_⟩
  have hmem : j ∈ Finset.range (K + 2) := Finset.mem_range.mpr (by omega)
  have hle := le_trans (Finset.le_sup (f := f) hmem) (Nat.le_add_left _ 1)
  dsimp only [f] at hle
  simp only [Nat.max_le] at hle
  exact ⟨hle.1.1, hle.1.2, hle.2.1, hle.2.2.1, hle.2.2.2⟩

private lemma alg1LoopAux_spec {t N : ℕ} (ht : 1 ≤ t) {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ j ≤ truncIndex t (N + 1),
      seriesMaxBits (ofSeries N (shiftedGeomProdSeries t j)) ≤ B ∧
      seriesMaxBits (truncGeomFactor N (hp t (j + 1))) ≤ B ∧
      seriesMaxBits (truncShift N (hp t j) (ofSeries N (shiftedGeomProdSeries t j))) ≤ B ∧
      seriesMaxBits (ofSeries N (huffmanNumPartial t j)) ≤ B ∧
      seriesMaxBits (ofSeries N (huffmanDenPartial t j)) ≤ B) :
    ∀ (fuel j : ℕ) (tr : AlgTrace),
      j ≤ truncIndex t (N + 1) →
      truncIndex t (N + 1) + 1 - j ≤ fuel →
      tr.maxOperandBits ≤ B →
      let J₁ := truncIndex t (N + 1)
      let out := alg1LoopAux t N fuel j (hp t j) (sigma t j) (decide (j % 2 = 0))
        (ofSeries N (shiftedGeomProdSeries t j))
        (ofSeries N (huffmanNumPartial t j))
        (ofSeries N (huffmanDenPartial t j)) tr
      out.1 = ofSeries N (huffmanNumPartial t J₁) ∧
      out.2.1 = ofSeries N (huffmanDenPartial t J₁) ∧
      out.2.2.countD = tr.countD ∧
      out.2.2.countM = tr.countM + (J₁ - j) ∧
      out.2.2.countA = tr.countA + 2 * (J₁ - j) ∧
      out.2.2.countS = tr.countS + 3 * (J₁ - j) ∧
      out.2.2.countO = tr.countO + 6 * (J₁ - j + 1) ∧
      out.2.2.maxOperandBits ≤ B
  | 0, j, _, hj, hfuel, _ => by omega
  | fuel + 1, j, tr, hj, hfuel, htrB => by
    set J₁ := truncIndex t (N + 1)
    have hhp' : 1 + t * hp t j = hp t (j + 1) := (hp_succ t j).symm
    have hsig' : sigma t j + (1 + t * hp t j) = sigma t (j + 1) := by
      rw [hhp', sigma_succ]
    simp only [alg1LoopAux]
    rw [hsig', hhp', not_decide_mod_two]
    by_cases hgt : sigma t (j + 1) > N
    · have hj_eq : j = J₁ := by
        apply le_antisymm hj
        by_contra hlt
        push Not at hlt
        have hle : j + 1 ≤ J₁ := hlt
        rw [le_truncIndex_iff_sigma_lt ht (Nat.succ_pos N)] at hle
        omega
      rw [ite_eq_left hgt, hj_eq]
      simp only [AlgTrace.seq, Nat.sub_self, mul_zero, add_zero, zero_add, Nat.max_le]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, htrB, Nat.zero_le B⟩
    · have hj1_le : j + 1 ≤ J₁ := by
        rw [le_truncIndex_iff_sigma_lt ht (Nat.succ_pos N)]
        omega
      rw [ite_eq_right hgt]
      have hnewProd : truncMul N (ofSeries N (shiftedGeomProdSeries t j))
          (truncGeomFactor N (hp t (j + 1))) =
          ofSeries N (shiftedGeomProdSeries t (j + 1)) := by
        rw [truncGeomFactor_eq_ofSeries, truncMul_ofSeries]
        exact congrArg (ofSeries N) (shiftedGeomProdSeries_succ t j).symm
      have hden' : (if decide ((j + 1) % 2 = 0) then
          truncAdd N (ofSeries N (huffmanDenPartial t j))
            (ofSeries N (shiftedGeomProdSeries t (j + 1)))
          else truncSub N (ofSeries N (huffmanDenPartial t j))
            (ofSeries N (shiftedGeomProdSeries t (j + 1)))) =
          ofSeries N (huffmanDenPartial t (j + 1)) := by
        rw [huffmanDenPartial_succ, ← sign_bool_pow (j + 1)]
        by_cases he : (j + 1) % 2 = 0
        · simp only [decide_eq_true he, ↓reduceIte, truncAdd_ofSeries, one_mul]
        · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte, truncSub_ofSeries,
            neg_one_mul, sub_eq_add_neg]
      have hnum' : (if decide ((j + 1) % 2 = 0) then
          truncAdd N (ofSeries N (huffmanNumPartial t j))
            (truncShift N (hp t (j + 1)) (ofSeries N (shiftedGeomProdSeries t (j + 1))))
          else truncSub N (ofSeries N (huffmanNumPartial t j))
            (truncShift N (hp t (j + 1)) (ofSeries N (shiftedGeomProdSeries t (j + 1))))) =
          ofSeries N (huffmanNumPartial t (j + 1)) := by
        rw [truncShift_ofSeries, huffmanNumPartial_succ, ← sign_bool_pow (j + 1)]
        by_cases he : (j + 1) % 2 = 0
        · simp only [decide_eq_true he, ↓reduceIte, truncAdd_ofSeries, one_mul]
        · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte, truncSub_ofSeries,
            neg_mul, one_mul, sub_eq_add_neg]
      rw [hnewProd, hden', hnum']
      set stepMax :=
        max (max (seriesMaxBits (ofSeries N (shiftedGeomProdSeries t j)))
                 (seriesMaxBits (truncGeomFactor N (hp t (j + 1)))))
            (max (max (seriesMaxBits (ofSeries N (huffmanDenPartial t j)))
                      (seriesMaxBits (ofSeries N (shiftedGeomProdSeries t (j + 1)))))
                 (max (seriesMaxBits (ofSeries N (huffmanNumPartial t j)))
                      (seriesMaxBits (truncShift N (hp t (j + 1))
                        (ofSeries N (shiftedGeomProdSeries t (j + 1)))))))
      have hstepB : stepMax ≤ B := by
        rcases hB j hj with ⟨hb1, hb2, _, hb4, hb5⟩
        rcases hB (j + 1) hj1_le with ⟨hc1, _, hc3, _, _⟩
        dsimp only [stepMax]
        simp only [Nat.max_le]
        exact ⟨⟨hb1, hb2⟩, ⟨hb5, hc1⟩, ⟨hb4, hc3⟩⟩
      let nextTr := AlgTrace.seq (AlgTrace.seq tr ⟨0, 0, 0, 0, 6, 0, 5⟩)
        ⟨0, 1, 2, 3, 0, stepMax, 5⟩
      have htrStepB : nextTr.maxOperandBits ≤ B := by
        simp only [nextTr, AlgTrace.seq, Nat.max_le]
        exact ⟨⟨htrB, Nat.zero_le B⟩, hstepB⟩
      rcases alg1LoopAux_spec ht hB1 hB fuel (j + 1) nextTr hj1_le (by omega) htrStepB with
        ⟨ho1, ho2, hd, hm, ha, hs, ho, hmax⟩
      refine ⟨ho1, ho2, ?_, ?_, ?_, ?_, ?_, hmax⟩
      · refine Eq.trans hd ?_; simp only [nextTr, AlgTrace.seq, add_zero]
      · refine Eq.trans hm ?_
        rw [show nextTr.countM = tr.countM + 1 by simp only [nextTr, AlgTrace.seq]]
        change tr.countM + 1 + (J₁ - (j + 1)) = tr.countM + (J₁ - j); omega
      · refine Eq.trans ha ?_
        rw [show nextTr.countA = tr.countA + 2 by simp only [nextTr, AlgTrace.seq]]
        change tr.countA + 2 + 2 * (J₁ - (j + 1)) = tr.countA + 2 * (J₁ - j); omega
      · refine Eq.trans hs ?_
        rw [show nextTr.countS = tr.countS + 3 by simp only [nextTr, AlgTrace.seq]]
        change tr.countS + 3 + 3 * (J₁ - (j + 1)) = tr.countS + 3 * (J₁ - j); omega
      · refine Eq.trans ho ?_
        rw [show nextTr.countO = tr.countO + 6 by simp only [nextTr, AlgTrace.seq]]
        change tr.countO + 6 + 6 * (J₁ - (j + 1) + 1) = tr.countO + 6 * (J₁ - j + 1); omega

private lemma alg2LoopAux_spec {t N : ℕ} (ht : 1 ≤ t) (hN : 1 ≤ N) {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ j ≤ truncIndex t N,
      seriesMaxBits (ofSeries N (shiftedGeomProdSeries t j)) ≤ B ∧
      seriesMaxBits (truncGeomFactor N (hp t (j + 1))) ≤ B ∧
      seriesMaxBits (truncShift N (hp t j) (ofSeries N (shiftedGeomProdSeries t j))) ≤ B ∧
      seriesMaxBits (ofSeries N (huffmanNumPartial t j)) ≤ B ∧
      seriesMaxBits (ofSeries N (huffmanDenPartial t j)) ≤ B) :
    ∀ (fuel j : ℕ) (tr : AlgTrace),
      j ≤ truncIndex t N →
      truncIndex t N + 1 - j ≤ fuel →
      tr.maxOperandBits ≤ B →
      tr.peakSeriesRegs = 7 →
      let J := truncIndex t N
      let out := alg2LoopAux t N fuel j (hp t j) (sigma t j) (decide (j % 2 = 0))
        (ofSeries N (shiftedGeomProdSeries t j))
        (ofSeries N (huffmanNumPartial t j))
        (ofSeries N (huffmanDenPartial t j)) tr
      out.1 = ofSeries N (huffmanNumPartial t J) ∧
      out.2.1 = ofSeries N (huffmanDenPartial t J) ∧
      out.2.2.countD = tr.countD ∧
      out.2.2.countM = tr.countM + (J - j) ∧
      tr.countA + (2 * (J - j) - 1) ≤ out.2.2.countA ∧
      out.2.2.countA ≤ tr.countA + 2 * (J - j) ∧
      out.2.2.countS ≤ tr.countS + 6 * (J - j) ∧
      out.2.2.countO = tr.countO + 9 * (J - j) + 6 ∧
      out.2.2.maxOperandBits ≤ B ∧
      out.2.2.peakSeriesRegs = 7
  | 0, j, _, hj, hfuel, _, _ => by omega
  | fuel + 1, j, tr, hj, hfuel, htrB, hpeak => by
    set J := truncIndex t N
    have hhp' : 1 + t * hp t j = hp t (j + 1) := (hp_succ t j).symm
    have hsig' : sigma t j + (1 + t * hp t j) = sigma t (j + 1) := by
      rw [hhp', sigma_succ]
    simp only [alg2LoopAux]
    rw [hsig', hhp', not_decide_mod_two]
    by_cases hge : sigma t (j + 1) ≥ N
    · have hj_eq : j = J := by
        apply le_antisymm hj
        by_contra hlt
        push Not at hlt
        have hle : j + 1 ≤ J := hlt
        rw [le_truncIndex_iff_sigma_lt ht hN] at hle
        omega
      rw [ite_eq_left hge, hj_eq]
      simp only [AlgTrace.seq, Nat.sub_self, mul_zero, add_zero, Nat.max_le, hpeak, max_self]
      exact ⟨trivial, trivial, trivial, trivial, le_rfl, le_rfl, le_rfl, trivial,
        ⟨htrB, Nat.zero_le B⟩, trivial⟩
    · have hj1_le : j + 1 ≤ J := by
        rw [le_truncIndex_iff_sigma_lt ht hN]
        omega
      rw [ite_eq_right hge]
      have hnewProd : truncMul N (ofSeries N (shiftedGeomProdSeries t j))
          (truncGeomFactor N (hp t (j + 1))) =
          ofSeries N (shiftedGeomProdSeries t (j + 1)) := by
        rw [truncGeomFactor_eq_ofSeries, truncMul_ofSeries]
        exact congrArg (ofSeries N) (shiftedGeomProdSeries_succ t j).symm
      have hden' : (if decide ((j + 1) % 2 = 0) then
          truncAdd N (ofSeries N (huffmanDenPartial t j))
            (ofSeries N (shiftedGeomProdSeries t (j + 1)))
          else truncSub N (ofSeries N (huffmanDenPartial t j))
            (ofSeries N (shiftedGeomProdSeries t (j + 1)))) =
          ofSeries N (huffmanDenPartial t (j + 1)) := by
        rw [huffmanDenPartial_succ, ← sign_bool_pow (j + 1)]
        by_cases he : (j + 1) % 2 = 0
        · simp only [decide_eq_true he, ↓reduceIte, truncAdd_ofSeries, one_mul]
        · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte, truncSub_ofSeries,
            neg_one_mul, sub_eq_add_neg]
      rcases hB j hj with ⟨hb1, hb2, _, hb4, hb5⟩
      rcases hB (j + 1) hj1_le with ⟨hc1, _, hc3, _, _⟩
      by_cases hguard : hp t (j + 1) + sigma t (j + 1) < N
      · rw [ite_eq_left hguard]
        have hnum' : (if decide ((j + 1) % 2 = 0) then
            truncAdd N (ofSeries N (huffmanNumPartial t j))
              (truncShift N (hp t (j + 1)) (ofSeries N (shiftedGeomProdSeries t (j + 1))))
            else truncSub N (ofSeries N (huffmanNumPartial t j))
              (truncShift N (hp t (j + 1)) (ofSeries N (shiftedGeomProdSeries t (j + 1))))) =
            ofSeries N (huffmanNumPartial t (j + 1)) := by
          rw [truncShift_ofSeries, huffmanNumPartial_succ, ← sign_bool_pow (j + 1)]
          by_cases he : (j + 1) % 2 = 0
          · simp only [decide_eq_true he, ↓reduceIte, truncAdd_ofSeries, one_mul]
          · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte, truncSub_ofSeries,
              neg_mul, one_mul, sub_eq_add_neg]
        rw [hnewProd, hden', hnum']
        set stepMax :=
          max (max (seriesMaxBits (ofSeries N (shiftedGeomProdSeries t j)))
                   (seriesMaxBits (truncGeomFactor N (hp t (j + 1)))))
              (max (max (seriesMaxBits (ofSeries N (huffmanDenPartial t j)))
                        (seriesMaxBits (ofSeries N (shiftedGeomProdSeries t (j + 1)))))
                   (max (seriesMaxBits (ofSeries N (huffmanNumPartial t j)))
                        (seriesMaxBits (truncShift N (hp t (j + 1))
                          (ofSeries N (shiftedGeomProdSeries t (j + 1)))))))
        let nextTr := AlgTrace.seq (AlgTrace.seq tr ⟨0, 0, 0, 0, 6, 0, 7⟩)
          ⟨0, 1, 2, 6, 3, stepMax, 7⟩
        have htrStepB : nextTr.maxOperandBits ≤ B := by
          simp only [nextTr, stepMax, AlgTrace.seq, Nat.max_le]
          exact ⟨⟨htrB, Nat.zero_le B⟩, ⟨hb1, hb2⟩, ⟨hb5, hc1⟩, ⟨hb4, hc3⟩⟩
        have htrPeak : nextTr.peakSeriesRegs = 7 := by
          simp only [nextTr, AlgTrace.seq, hpeak, max_self]
        rcases alg2LoopAux_spec ht hN hB1 hB fuel (j + 1) nextTr hj1_le (by omega) htrStepB
            htrPeak with
          ⟨ho1, ho2, hd, hm, ha_lo, ha_hi, hs, ho, hmax, hpk⟩
        refine ⟨ho1, ho2, ?_, ?_, ?_, ?_, ?_, ?_, hmax, hpk⟩
        · refine Eq.trans hd ?_; simp only [nextTr, AlgTrace.seq, add_zero]
        · refine Eq.trans hm ?_
          rw [show nextTr.countM = tr.countM + 1 by simp only [nextTr, AlgTrace.seq]]
          change tr.countM + 1 + (J - (j + 1)) = tr.countM + (J - j); omega
        · refine le_trans ?_ ha_lo
          rw [show nextTr.countA = tr.countA + 2 by simp only [nextTr, AlgTrace.seq]]
          change tr.countA + (2 * (J - j) - 1) ≤ tr.countA + 2 + (2 * (J - (j + 1)) - 1); omega
        · refine le_trans ha_hi ?_
          rw [show nextTr.countA = tr.countA + 2 by simp only [nextTr, AlgTrace.seq]]
          change tr.countA + 2 + 2 * (J - (j + 1)) ≤ tr.countA + 2 * (J - j); omega
        · refine le_trans hs ?_
          rw [show nextTr.countS = tr.countS + 6 by simp only [nextTr, AlgTrace.seq]]
          change tr.countS + 6 + 6 * (J - (j + 1)) ≤ tr.countS + 6 * (J - j); omega
        · refine Eq.trans ho ?_
          rw [show nextTr.countO = tr.countO + 9 by simp only [nextTr, AlgTrace.seq]]
          change tr.countO + 9 + 9 * (J - (j + 1)) + 6 = tr.countO + 9 * (J - j) + 6; omega
      · rw [ite_eq_right hguard]
        have hj1_eq_J : j + 1 = J := by
          apply le_antisymm hj1_le
          by_contra hlt
          push Not at hlt
          have h2 : j + 2 ≤ J := hlt
          rw [le_truncIndex_iff_sigma_lt ht hN] at h2
          have hsig2 : hp t (j + 1) + sigma t (j + 1) < sigma t (j + 2) := by
            rw [sigma_succ t (j + 1), hp_succ t (j + 1)]
            have : hp t (j + 1) ≤ t * hp t (j + 1) := Nat.le_mul_of_pos_left _ ht
            omega
          omega
        have hnum_unchanged : ofSeries N (huffmanNumPartial t j) =
            ofSeries N (huffmanNumPartial t (j + 1)) := by
          funext i
          simp only [ofSeries, huffmanNumPartial_succ, map_add]
          suffices h0 : _root_.PowerSeries.coeff i.val
              ((-1 : _root_.PowerSeries ℤ) ^ (j + 1) *
                (_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ hp t (j + 1) *
                shiftedGeomProdSeries t (j + 1)) = 0 by
            rw [h0, add_zero]
          rw [_root_.PowerSeries.coeff_mul]
          apply Finset.sum_eq_zero
          rintro ⟨a, b⟩ hab
          rw [Finset.mem_antidiagonal] at hab
          by_cases hb : b < sigma t (j + 1)
          · rw [coeff_shiftedGeomProdSeries_of_lt_sigma ht hb, mul_zero]
          · have ha_lt : a < hp t (j + 1) := by have := i.isLt; omega
            rw [_root_.PowerSeries.coeff_mul]
            have hinner : (∑ x ∈ Finset.antidiagonal a,
                _root_.PowerSeries.coeff x.1 ((-1 : _root_.PowerSeries ℤ) ^ (j + 1)) *
                  _root_.PowerSeries.coeff x.2
                    ((_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ hp t (j + 1))) = 0 := by
              apply Finset.sum_eq_zero
              rintro ⟨c, d⟩ hcd
              rw [Finset.mem_antidiagonal] at hcd
              rw [_root_.PowerSeries.coeff_X_pow, ite_eq_right (by omega : d ≠
                hp t (j + 1)), mul_zero]
            rw [hinner, zero_mul]
        rw [hnewProd, hden', hnum_unchanged]
        set stepMax :=
          max (max (seriesMaxBits (ofSeries N (shiftedGeomProdSeries t j)))
                   (seriesMaxBits (truncGeomFactor N (hp t (j + 1)))))
              (max (seriesMaxBits (ofSeries N (huffmanDenPartial t j)))
                   (seriesMaxBits (ofSeries N (shiftedGeomProdSeries t (j + 1)))))
        let nextTr := AlgTrace.seq (AlgTrace.seq tr ⟨0, 0, 0, 0, 6, 0, 7⟩)
          ⟨0, 1, 1, 3, 3, stepMax, 7⟩
        have htrStepB : nextTr.maxOperandBits ≤ B := by
          simp only [nextTr, stepMax, AlgTrace.seq, Nat.max_le]
          exact ⟨⟨htrB, Nat.zero_le B⟩, ⟨hb1, hb2⟩, hb5, hc1⟩
        have htrPeak : nextTr.peakSeriesRegs = 7 := by
          simp only [nextTr, AlgTrace.seq, hpeak, max_self]
        rcases alg2LoopAux_spec ht hN hB1 hB fuel (j + 1) nextTr hj1_le (by omega) htrStepB
            htrPeak with
          ⟨ho1, ho2, hd, hm, ha_lo, ha_hi, hs, ho, hmax, hpk⟩
        refine ⟨ho1, ho2, ?_, ?_, ?_, ?_, ?_, ?_, hmax, hpk⟩
        · refine Eq.trans hd ?_; simp only [nextTr, AlgTrace.seq, add_zero]
        · refine Eq.trans hm ?_
          rw [show nextTr.countM = tr.countM + 1 by simp only [nextTr, AlgTrace.seq]]
          change tr.countM + 1 + (J - (j + 1)) = tr.countM + (J - j); omega
        · refine le_trans ?_ ha_lo
          rw [show nextTr.countA = tr.countA + 1 by simp only [nextTr, AlgTrace.seq]]
          change tr.countA + (2 * (J - j) - 1) ≤ tr.countA + 1 + (2 * (J - (j + 1)) - 1); omega
        · refine le_trans ha_hi ?_
          rw [show nextTr.countA = tr.countA + 1 by simp only [nextTr, AlgTrace.seq]]
          change tr.countA + 1 + 2 * (J - (j + 1)) ≤ tr.countA + 2 * (J - j); omega
        · refine le_trans hs ?_
          rw [show nextTr.countS = tr.countS + 3 by simp only [nextTr, AlgTrace.seq]]
          change tr.countS + 3 + 6 * (J - (j + 1)) ≤ tr.countS + 6 * (J - j); omega
        · refine Eq.trans ho ?_
          rw [show nextTr.countO = tr.countO + 9 by simp only [nextTr, AlgTrace.seq]]
          change tr.countO + 9 + 9 * (J - (j + 1)) + 6 = tr.countO + 9 * (J - j) + 6; omega

/-- **Functional Correctness of Algorithm 1 (`pseudocode.tex`)**: for `2 ≤ t`, every `N : ℕ`, and
every `i : Fin N`, `(runAlgorithm1 t N).result i = (gSeq t i.val : ℤ)`. -/
theorem runAlgorithm1_result_eq {t : ℕ} (ht : 2 ≤ t) (N : ℕ) (i : Fin N) :
    (runAlgorithm1 t N).result i = (gSeq t i.val : ℤ) := by
  have ht1 : 1 ≤ t := by omega
  set J₁ := truncIndex t (N + 1)
  have hJ₁_le : J₁ ≤ N := by
    by_contra hgt
    push Not at hgt
    have hle : N + 1 ≤ J₁ := hgt
    rw [le_truncIndex_iff_sigma_lt ht1 (Nat.succ_pos N)] at hle
    exact hle.not_ge (le_sigma ht1 (N + 1))
  rcases exists_trivial_maxBits_bound t N J₁ with ⟨B, hB1, hB⟩
  have hinit0 := truncOne_init0 t N
  unfold runAlgorithm1
  dsimp only
  have hspec := alg1LoopAux_spec ht1 hB1 hB (N + 1) 0 ⟨0, 0, 0, 3, 4, 0, 5⟩
    (Nat.zero_le _) (show truncIndex t (N + 1) + 1 - 0 ≤ N + 1 by change J₁ + 1 - 0 ≤ N + 1; omega)
    (Nat.zero_le B)
  simp only [hp_zero, sigma_zero, Nat.zero_mod, decide_true, ← hinit0.1, ← hinit0.2.1,
    ← hinit0.2.2] at hspec
  rw [hspec.1, hspec.2.1,
    truncDiv_ofSeries N _ _ (constantCoeff_huffmanDenPartial_eq_one ht1 J₁) i]
  have hmono : truncIndex t N ≤ J₁ := by
    by_cases hN0 : N = 0
    · subst hN0
      rw [truncIndex_zero]
      exact Nat.zero_le _
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      by_cases hJ0 : truncIndex t N = 0
      · rw [hJ0]; exact Nat.zero_le _
      · rw [le_truncIndex_iff_sigma_lt ht1 (Nat.succ_pos N)]
        have := (le_truncIndex_iff_sigma_lt ht1 hN1).mp (le_rfl : truncIndex t N ≤ truncIndex t N)
        omega
  have hdiv := gSeq_eq_coeff_divSeriesPoly ht hmono (n := i.val)
  rw [PaperLib.PowerSeries.coeff_divSeriesPoly_eq
    (constantCoeff_huffmanDenPartial_eq_one ht1 J₁) N i.val,
    ite_eq_left i.isLt, ite_eq_left i.isLt] at hdiv
  exact hdiv

/-- **Functional Correctness of Algorithm 2 (`code-excerpt.tex`)**: for `2 ≤ t`, every `N : ℕ`, and
every `i : Fin N`, `(runAlgorithm2 t N).result i = (gSeq t i.val : ℤ)`. -/
theorem runAlgorithm2_result_eq {t : ℕ} (ht : 2 ≤ t) (N : ℕ) (i : Fin N) :
    (runAlgorithm2 t N).result i = (gSeq t i.val : ℤ) := by
  have ht1 : 1 ≤ t := by omega
  have hN1 : 1 ≤ N := by have := i.isLt; omega
  set J := truncIndex t N
  have hJ_le : J ≤ N := truncIndex_le t N
  rcases exists_trivial_maxBits_bound t N J with ⟨B, hB1, hB⟩
  have hinit0 := truncOne_init0 t N
  unfold runAlgorithm2 runAlgorithm2Loop runAlgorithm2Div
  dsimp only
  have hspec := alg2LoopAux_spec ht1 hN1 hB1 hB (N + 1) 0
    ⟨0, 0, 0, 10, 4, 0, 7⟩ (Nat.zero_le _) (by omega) (Nat.zero_le B) rfl
  simp only [hp_zero, sigma_zero, Nat.zero_mod, decide_true, ← hinit0.1, ← hinit0.2.1,
    ← hinit0.2.2] at hspec
  rw [hspec.1, hspec.2.1,
    truncDiv_ofSeries N _ _ (constantCoeff_huffmanDenPartial_eq_one ht1 J) i]
  have hdiv := gSeq_eq_coeff_divSeriesPoly ht (le_rfl : truncIndex t N ≤ J) (n := i.val)
  rw [PaperLib.PowerSeries.coeff_divSeriesPoly_eq
    (constantCoeff_huffmanDenPartial_eq_one ht1 J) N i.val,
    ite_eq_left i.isLt, ite_eq_left i.isLt] at hdiv
  exact hdiv

/-- `computeGSeqList t N` equals `[(g_t 0), …, (g_t (N - 1))]` for all `2 ≤ t` and `N : ℕ`. -/
theorem computeGSeqList_eq {t : ℕ} (ht : 2 ≤ t) (N : ℕ) :
    computeGSeqList t N = (List.range N).map (gSeq t) := by
  unfold computeGSeqList
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_range]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    have hi_lt : i < N := by simpa only [List.length_ofFn] using hi₁
    rw [runAlgorithm2_result_eq ht N ⟨i, hi_lt⟩, Int.natAbs_natCast]

private lemma truncMul_left_inj_of_den_zero {N : ℕ} {a b den : TruncSeries N}
    (h0 : ∀ h : 0 < N, den ⟨0, h⟩ = 1)
    (hmul : truncMul N a den = truncMul N b den) :
    a = b := by
  suffices h : ∀ n : ℕ, (hn : n < N) → a ⟨n, hn⟩ = b ⟨n, hn⟩ by
    funext i
    exact h i.val i.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hrow := congrFun hmul ⟨n, hn⟩
    simp only [truncMul, ← Fin.sum_univ_def] at hrow
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hrow
    have hpref : (∑ k : Fin n,
        a ⟨(Fin.castSucc k).val, by omega⟩ * den ⟨n - (Fin.castSucc k).val, by omega⟩) =
        ∑ k : Fin n,
          b ⟨(Fin.castSucc k).val, by omega⟩ * den ⟨n - (Fin.castSucc k).val, by omega⟩ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_castSucc]
      rw [ih k.val k.isLt (lt_trans k.isLt hn)]
    rw [hpref] at hrow
    have hlast := add_left_cancel hrow
    have hden_n : den ⟨n - (Fin.last n).val, by omega⟩ = 1 := by
      have hidx : (⟨n - (Fin.last n).val, by omega⟩ : Fin N) = ⟨0, by omega⟩ :=
        Fin.ext (by simp)
      rw [hidx, h0 (by omega)]
    rw [hden_n, mul_one, mul_one] at hlast
    exact hlast

private lemma oeis_cert_eq_gSeq {t N : ℕ} (ht : 2 ≤ t) (hN : 1 ≤ N) (vals : List ℕ)
    (hlen : vals.length = N)
    (hcert : List.ofFn (truncMul N (fun i : Fin N ↦ (vals.getD i.val 0 : ℤ))
      (runAlgorithm2Loop t N).2.1) = List.ofFn (runAlgorithm2Loop t N).1) :
    (List.range N).map (gSeq t) = vals := by
  have ht1 : 1 ≤ t := by omega
  have hmul : truncMul N (fun i : Fin N ↦ (vals.getD i.val 0 : ℤ))
      (runAlgorithm2Loop t N).2.1 = (runAlgorithm2Loop t N).1 := by
    funext i
    have hget := congrArg (fun l : List ℤ ↦
      if h : i.val < l.length then l[i.val]'h else 0) hcert
    simpa only [List.length_ofFn, i.isLt, ↓reduceDIte, List.getElem_ofFn] using hget
  set J := truncIndex t N
  have hJ_le : J ≤ N := truncIndex_le t N
  rcases exists_trivial_maxBits_bound t N J with ⟨B, hB1, hB⟩
  have hinit0 := truncOne_init0 t N
  have hspec := alg2LoopAux_spec ht1 hN hB1 hB (N + 1) 0
    ⟨0, 0, 0, 10, 4, 0, 7⟩ (Nat.zero_le _) (by omega) (Nat.zero_le B) rfl
  simp only [hp_zero, sigma_zero, Nat.zero_mod, decide_true, ← hinit0.1, ← hinit0.2.1,
    ← hinit0.2.2] at hspec
  have hnum_eq : (runAlgorithm2Loop t N).1 = ofSeries N (huffmanNumPartial t J) := hspec.1
  have hden_eq : (runAlgorithm2Loop t N).2.1 = ofSeries N (huffmanDenPartial t J) := hspec.2.1
  have hden0 : ∀ h0 : 0 < N, (runAlgorithm2Loop t N).2.1 ⟨0, h0⟩ = 1 := by
    intro h0
    rw [hden_eq, ofSeries, _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_huffmanDenPartial_eq_one ht1 J]
  have hsig_ge : N ≤ sigma t (J + 1) := by
    by_contra hlt
    push Not at hlt
    have := (le_truncIndex_iff_sigma_lt ht1 hN).mpr hlt
    omega
  have hgen_mul : truncMul N (ofSeries N (huffmanGenSeries t)) (runAlgorithm2Loop t N).2.1 =
      (runAlgorithm2Loop t N).1 := by
    rw [hden_eq, hnum_eq, truncMul_ofSeries]
    funext i
    simp only [ofSeries]
    exact coeff_huffmanGenSeries_mul_denPartial_eq_numPartial ht
      (lt_of_lt_of_le i.isLt hsig_ge)
  have heq_series : (fun i : Fin N ↦ (vals.getD i.val 0 : ℤ)) =
      ofSeries N (huffmanGenSeries t) :=
    truncMul_left_inj_of_den_zero hden0 (hmul.trans hgen_mul.symm)
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, hlen]
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_range] at hi₁ ⊢
    have hi_lt : i < N := by simpa only [List.length_map, List.length_range] using hi₁
    have hrow := congrFun heq_series ⟨i, hi_lt⟩
    simp only [ofSeries, coeff_huffmanGenSeries, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₂, Option.getD_some] at hrow
    exact Int.ofNat.inj hrow.symm

/-- First 12 values of `g_2(n)` (OEIS `A002572`, `unit-fractions-calc-time.tex:213-215`), certified
via Algorithm 2. -/
theorem gSeq_two_oeis_A002572 :
    (List.range 12).map (gSeq 2) = [1, 1, 1, 2, 3, 5, 9, 16, 28, 50, 89, 159] :=
  oeis_cert_eq_gSeq (by decide) (by decide) _ rfl (by decide)

/-- First 12 values of `g_3(n)` (OEIS `A176485`, `unit-fractions-calc-time.tex:217-219`), certified
via Algorithm 2. -/
theorem gSeq_three_oeis_A176485 :
    (List.range 12).map (gSeq 3) = [1, 1, 1, 2, 4, 7, 13, 25, 48, 92, 176, 338] :=
  oeis_cert_eq_gSeq (by decide) (by decide) _ rfl (by decide)

/-- First 12 values of `g_4(n)` (OEIS `A176503`, `unit-fractions-calc-time.tex:221-223`), certified
via Algorithm 2. -/
theorem gSeq_four_oeis_A176503 :
    (List.range 12).map (gSeq 4) = [1, 1, 1, 2, 4, 8, 15, 29, 57, 112, 220, 432] :=
  oeis_cert_eq_gSeq (by decide) (by decide) _ rfl (by decide)

/-- **Exact Operation, Register, and Bit-Length Trace Bounds for Algorithm 2
(`Sections 3, 4, 5, 6`)**: for `2 ≤ t`, there exists `C_bits > 0` such that for all `N ≥ 2`, the
recorded full trace `tr = (runAlgorithm2 t N).trace` and outer-loop trace `loopOut` satisfy the
exact operation counts `(\mathbf{D}, \mathbf{M}, \mathbf{A}, \mathbf{S}, \mathbf{O})`, `7` live
registers, and Lemma 4.2 operand bit-size bounds. -/
theorem alg2_trace_bounds {t : ℕ} (ht : 2 ≤ t) :
    ∃ C_bits : ℝ, 0 < C_bits ∧ ∀ N : ℕ, 2 ≤ N →
      let tr := (runAlgorithm2 t N).trace
      let loopOut := runAlgorithm2Loop t N
      let J := truncIndex t N
      tr.countD = 1 ∧
      tr.countM = J ∧
      2 * J - 1 ≤ tr.countA ∧
      tr.countA ≤ 2 * J ∧
      tr.countS ≤ 6 * J + 16 ∧
      tr.countO = 9 * J + 10 ∧
      tr.peakSeriesRegs = 7 ∧
      (tr.maxOperandBits : ℝ) ≤
        (Real.log (N : ℝ)) ^ 2 / (2 * Real.log 2 * Real.log (t : ℝ)) +
          C_bits * Real.log (N : ℝ) ∧
      loopOut.2.2.countD = 0 ∧
      loopOut.2.2.countM = J ∧
      2 * J - 1 ≤ loopOut.2.2.countA ∧
      loopOut.2.2.countA ≤ 2 * J ∧
      loopOut.2.2.countS ≤ 6 * J + 10 ∧
      loopOut.2.2.countO = 9 * J + 10 ∧
      (loopOut.2.2.maxOperandBits : ℝ) ≤
        (Real.log (N : ℝ)) ^ 2 / (2 * Real.log 2 * Real.log (t : ℝ)) +
          C_bits * Real.log (N : ℝ) := by
  have ht1 : 1 ≤ t := by omega
  rcases exists_bitLength_bound_lemma_4_2 ht with ⟨C₀, hC₀_pos, hlem42⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_bits : ℝ := C₀ + 2 / Real.log 2
  refine ⟨C_bits, by positivity, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  set R : ℝ := (Real.log (N : ℝ)) ^ 2 / (2 * Real.log 2 * Real.log (t : ℝ)) +
    C₀ * Real.log (N : ℝ)
  set B : ℕ := Nat.floor R + 1
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hR_nonneg : 0 ≤ R := by positivity
  have hle_B : ∀ k : ℕ, (k : ℝ) ≤ R → k ≤ B := fun k hk ↦ by
    have : k ≤ Nat.floor R := Nat.le_floor hk
    dsimp only [B]; omega
  have hB_real : (B : ℝ) ≤
      (Real.log (N : ℝ)) ^ 2 / (2 * Real.log 2 * Real.log (t : ℝ)) +
        C_bits * Real.log (N : ℝ) := by
    have hfl : (Nat.floor R : ℝ) ≤ R := Nat.floor_le hR_nonneg
    have h1_log : (1 : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
      have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN)
      rw [div_mul_eq_mul_div, one_le_div hlog2]
      linarith
    dsimp only [B, C_bits, R] at hfl ⊢
    push_cast
    rw [add_mul]
    linarith
  have h42 := (hlem42 N hN).1
  have hB_all := partial_maxBits_bound ht1 hB1
    (fun j hj n hn ↦ hle_B _ (h42 j hj n (le_of_lt hn)).1)
    (fun j hj n hn ↦ ⟨hle_B _ (h42 j hj n (le_of_lt hn)).2.1,
      hle_B _ (h42 j hj n (le_of_lt hn)).2.2⟩)
  have hinit0 := truncOne_init0 t N
  set J := truncIndex t N
  have hJ_le : J ≤ N := truncIndex_le t N
  have hspec := alg2LoopAux_spec ht1 hN1 hB1 hB_all (N + 1) 0 ⟨0, 0, 0, 10, 4, 0, 7⟩
    (Nat.zero_le _) (by omega) (Nat.zero_le B) rfl
  simp only [hp_zero, sigma_zero, Nat.zero_mod, decide_true, ← hinit0.1, ← hinit0.2.1,
    ← hinit0.2.2] at hspec
  have hloop_eq : alg2LoopAux t N (N + 1) 0 0 0 true (truncOne N) (truncOne N) (truncOne N)
      ⟨0, 0, 0, 10, 4, 0, 7⟩ = runAlgorithm2Loop t N := rfl
  rw [hloop_eq] at hspec
  rcases hspec with ⟨ho1, ho2, hd, hm, ha_lo, ha_hi, hs, ho, hmaxL, hpkL⟩
  have hdivMax : max (seriesMaxBits (runAlgorithm2Loop t N).1)
      (seriesMaxBits (runAlgorithm2Loop t N).2.1) ≤ B := by
    rw [ho1, ho2, Nat.max_le]
    rcases hB_all J le_rfl with ⟨_, _, _, hb4, hb5⟩
    exact ⟨hb4, hb5⟩
  have htr_eq : (runAlgorithm2 t N).trace =
      AlgTrace.seq (runAlgorithm2Loop t N).2.2
        ⟨1, 0, 0, 6, 0,
          max (seriesMaxBits (runAlgorithm2Loop t N).1)
              (seriesMaxBits (runAlgorithm2Loop t N).2.1), 7⟩ := rfl
  have htrMax : (runAlgorithm2 t N).trace.maxOperandBits ≤ B := by
    rw [htr_eq]
    rcases Nat.max_le.mp hdivMax with ⟨hd1, hd2⟩
    simp only [AlgTrace.seq, Nat.max_le]
    exact ⟨hmaxL, hd1, hd2⟩
  dsimp only
  simp only [Nat.sub_zero, zero_add] at hm ha_lo ha_hi hs ho
  have htrD : (runAlgorithm2 t N).trace.countD = 1 := by
    rw [htr_eq]; simp only [AlgTrace.seq, hd, zero_add]
  have htrM : (runAlgorithm2 t N).trace.countM = J := by
    rw [htr_eq]; simp only [AlgTrace.seq, hm, add_zero]; rfl
  have htrA_eq : (runAlgorithm2 t N).trace.countA = (runAlgorithm2Loop t N).2.2.countA := by
    rw [htr_eq]; simp only [AlgTrace.seq, add_zero]
  have htrS_eq : (runAlgorithm2 t N).trace.countS = (runAlgorithm2Loop t N).2.2.countS + 6 := by
    rw [htr_eq]; simp only [AlgTrace.seq]
  have htrO_eq : (runAlgorithm2 t N).trace.countO = (runAlgorithm2Loop t N).2.2.countO := by
    rw [htr_eq]; simp only [AlgTrace.seq, add_zero]
  have htrPk : (runAlgorithm2 t N).trace.peakSeriesRegs = 7 := by
    rw [htr_eq]; simp only [AlgTrace.seq, hpkL, max_self]
  change (runAlgorithm2 t N).trace.countD = 1 ∧
    (runAlgorithm2 t N).trace.countM = J ∧
    2 * J - 1 ≤ (runAlgorithm2 t N).trace.countA ∧
    (runAlgorithm2 t N).trace.countA ≤ 2 * J ∧
    (runAlgorithm2 t N).trace.countS ≤ 6 * J + 16 ∧
    (runAlgorithm2 t N).trace.countO = 9 * J + 10 ∧
    (runAlgorithm2 t N).trace.peakSeriesRegs = 7 ∧
    _ ∧
    (runAlgorithm2Loop t N).2.2.countD = 0 ∧
    (runAlgorithm2Loop t N).2.2.countM = J ∧
    2 * J - 1 ≤ (runAlgorithm2Loop t N).2.2.countA ∧
    (runAlgorithm2Loop t N).2.2.countA ≤ 2 * J ∧
    (runAlgorithm2Loop t N).2.2.countS ≤ 6 * J + 10 ∧
    (runAlgorithm2Loop t N).2.2.countO = 9 * J + 10 ∧ _
  refine ⟨htrD, htrM, by rw [htrA_eq]; exact ha_lo, by rw [htrA_eq]; exact ha_hi,
    by rw [htrS_eq]; omega, by rw [htrO_eq]; omega, htrPk,
    le_trans (by exact_mod_cast htrMax) hB_real,
    hd, hm, ha_lo, ha_hi, by omega, by omega,
    le_trans (by exact_mod_cast hmaxL) hB_real⟩

end Papers.arxiv_1901_11343
