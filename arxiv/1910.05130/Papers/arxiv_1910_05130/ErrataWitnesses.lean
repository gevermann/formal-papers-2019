module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinfa Cheng, "On the Definitions of
   Fractional Sum and Difference on Non-uniform Lattices", arXiv:1910.05130 (v1),
   https://arxiv.org/abs/1910.05130. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1910_05130.ComplexFractional
public import Papers.arxiv_1910_05130.FractionalEquations
public import Papers.arxiv_1910_05130.IntroDifferences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Public Counterexample Witnesses for Formalization Notes

Machine-checked counterexamples in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on genuine `NonuniformLattice` carriers for the mathematical discrepancies documented
in `README.md` (`## Formalization Notes`):

1. **`erratum1_def7_printed_product`** (Definition 7, `main.tex` L335–351): placing `\prod_{l=0}^n`
   outside `\nabla x_{n+1}(s - k) / \nabla x[...]` raises the numerator factor to the `(n + 1)`-st
   power, and the second line reindexes `k ↦ n - k` without flipping `(-1)^{n-k}` to `(-1)^k`.
2. **`erratum2a_def8_missing_latticeScale` & `erratum2b_power_swapped_qQuadratic`** (Definition 8,
   Definition 10, Theorem 34, Corollary 36): omitting `((latticeScale L) ^ (n + 1))⁻¹` on
   `x(s) = 2 s²` scales `∇_1^{(1)}` by `4`, and using `c = log(c₂/c₁)/log q` in Eq. (24) fails
   `[x_0(1) - x_0(0)]^{(1)} = x(1) - x(0)` on `x(s) = 2 (1/2)^s + (1/2)^{-s}`.
3. **`erratum3_lem26_lem27_integer_diff_boundary`** (Propositions 26 and 27): for `β - α ∈ ℕ⁺`
   (`m = 2, α = 1` and fractional `β = 3/2, α = 1/2`) and `z = a + 1 < a + 2`, the LHS equals
   `1 / 3` while the printed RHS vanishes for `f ≡ 1` on `standardQuadratic`.
4. **`erratum4_ftaylor2_pro20_printed_shift`** (Theorem 29, Proposition 30): using the printed
   `j`-dependent shift `x_{γ+α-(j+1)}` instead of `x_{γ+α-1}` breaks both identities at
   `k = 2, α = 3/2, γ = 1/2` on `standardQuadratic`.
5. **`erratum5_taylorkc_missing_half_step_shift`** (Proposition 48, Eq. (135), L2851):
   omitting the half-step coset shifts `(k - 1 - j)/2` and `(k - j)/2` breaks Eq. (135) at
   `k = 2` on `standardQuadratic`.
6. **`erratum6_relation_fractaylorc_missing_j0`** (Propositions 52 and 54): starting
   `\sum_{j=1}^{m-1}` at `j = 1` omits the `j = 0` boundary term `f(...)`, failing at `m = 1,
   α = 1/2, f ≡ 1` on `standardQuadratic`.
7. **`erratum7_sequencetaylor_rl_vs_caputo`** (Definition 55, Theorem 56):
   substituting `seqCentralRLDiff` into Eq. (145) fails at `k = 1, α = 1/2, f ≡ 1` on
   `standardQuadratic` (`1 ≠ 0`), whereas `seqCentralCaputoDiff` satisfies it identically.
8. **`erratum8_fracExp_diverges_on_quadratic`** (Section 9, Theorem 58, Definition 59, Eqs. (146),
   (152), (153)): on `standardQuadratic`, `∑_{k=0}^∞ λ^k [x(0) - x_{k-1}(0)]^{(k)} / [k]_L!`
   diverges for every `λ ≠ 0`.
-/

public section

namespace Papers.arxiv_1910_05130

open Filter Finset
open scoped Topology

/-! ## Erratum 1: Definition 7 (`\ref{def7}`, L335–351) -/

/-- Counterexample to both printed lines of Definition 7 (`\ref{def7}`, L335–351) on
`standardQuadratic` (`x(s) = s²`) at `n = 1, s = 2, f(w) = x_1(w)`: the true first difference
`∇_1^1 f(2)` equals `1`, whereas the first printed equality evaluates to `49 / 8` and the second
printed equality evaluates to `-49 / 8`. -/
theorem erratum1_def7_printed_product :
    let L := standardQuadratic
    let f : ℂ → ℂ := L.shift 1
    let s : ℂ := 2
    let printed1 := ∑ k ∈ Finset.range 2,
      ((-1 : ℂ) ^ (1 - k) * latticeGamma L 2 /
          (latticeGamma L (k + 1) * latticeGamma L (1 - k + 1))) *
        (∏ l ∈ Finset.range 2,
          (bwdDiff L.eval (s + (k : ℂ) - (1 - 1 : ℂ) / 2) /
            bwdDiff L.eval (s + ((k : ℂ) - (l : ℂ) + 1) / 2))) *
        f (s - 1 + k)
    let printed2 := ∑ k ∈ Finset.range 2,
      ((-1 : ℂ) ^ (1 - k) * latticeGamma L 2 /
          (latticeGamma L (k + 1) * latticeGamma L (1 - k + 1))) *
        (∏ l ∈ Finset.range 2,
          (bwdDiff (L.shift 2) (s - k) /
            bwdDiff L.eval (s + (1 - (k : ℂ) - (l : ℂ) + 1) / 2))) *
        f (s - k)
    L.iterNablaDiff 1 1 f s = 1 ∧ printed1 ≠ L.iterNablaDiff 1 1 f s ∧
      printed2 ≠ L.iterNablaDiff 1 1 f s := by
  intro L f s printed1 printed2
  have htrue : L.iterNablaDiff 1 1 f s = 1 := by
    rw [NonuniformLattice.iterNablaDiff_succ_left,
      show L.iterNablaDiff (1 + 1) 0 f = f from funext (L.iterNablaDiff_zero _ _),
      NonuniformLattice.nablaDiff_def, bwdDiff_def]
    dsimp [L, f, s]
    simp [standardQuadratic_def, NonuniformLattice.shift_def, NonuniformLattice.eval_quadratic]
    norm_num
  have hg1 : latticeGamma L 1 = 1 := latticeGamma_one L
  have hg2 : latticeGamma L 2 = 1 := latticeGamma_two L
  have hp1 : printed1 = 49 / 8 := by
    dsimp [printed1]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one, zero_add, sub_zero,
      one_add_one_eq_two, sub_self, hg1, hg2]
    dsimp [L, f, s]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero,
      Nat.cast_one, bwdDiff_def, standardQuadratic_def, NonuniformLattice.shift_def,
      NonuniformLattice.eval_quadratic]
    norm_num
  have hp2 : printed2 = -(49 / 8) := by
    dsimp [printed2]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one, zero_add, sub_zero,
      one_add_one_eq_two, sub_self, hg1, hg2]
    dsimp [L, f, s]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero,
      Nat.cast_one, bwdDiff_def, standardQuadratic_def, NonuniformLattice.shift_def,
      NonuniformLattice.eval_quadratic]
    norm_num
  refine ⟨htrue, ?_, ?_⟩
  · rw [hp1, htrue]; norm_num
  · rw [hp2, htrue]; norm_num

/-! ## Erratum 2: Missing `latticeScale` (`\ref{def8}`, `\ref{complexdef2}`, `\ref{cor34}`) and
Swapped `c₁, c₂` in `\ref{power}` -/

/-- Counterexample to the omitted `((latticeScale L) ^ (n + 1))⁻¹` prefactor in Definition 8
(`\ref{def8}`, L382–384, and its propagation into `\ref{complexdef2}` / `\ref{cor34}`): on the
scaled quadratic lattice `x(s) = 2 s²` (`\widetilde{c}_1 = 2, \widetilde{c}_2 = 0`), the true first
difference `∇_1^1 (x_1)(2)` equals `1` (`= nusIterNablaDiffGamma L 1 1 (L.shift 1) 2`), whereas the
printed `\ref{def8}` sum evaluates to `4`. -/
theorem erratum2a_def8_missing_latticeScale :
    let L := NonuniformLattice.quadratic 2 0 0 (by norm_num)
    let f : ℂ → ℂ := L.shift 1
    let s : ℂ := 2
    let printed_def8 := ∑ k ∈ Finset.range 2,
      (latticePochhammer L (-1) k / latticeFactorial L k) *
        (latticeGamma L (2 * s - k + 0) / latticeGamma L (2 * s - k + 2 + 0)) *
        f (s - k) * bwdDiff (L.shift 2) (s - k)
    L.iterNablaDiff 1 1 f s = 1 ∧ nusIterNablaDiffGamma L 1 1 f s = 1 ∧
      printed_def8 ≠ L.iterNablaDiff 1 1 f s := by
  intro L f s printed_def8
  have htrue : L.iterNablaDiff 1 1 f s = 1 := by
    rw [NonuniformLattice.iterNablaDiff_succ_left,
      show L.iterNablaDiff (1 + 1) 0 f = f from funext (L.iterNablaDiff_zero _ _),
      NonuniformLattice.nablaDiff_def, bwdDiff_def]
    dsimp [L, f, s]
    simp [NonuniformLattice.shift_def, NonuniformLattice.eval_quadratic]
    norm_num
  have hnp : latticeNonPole L (2 * s - (1 : ℕ) + latticeAsym L) := by
    refine latticeNonPole_of_re_pos L ?_
    dsimp [L, s]; rw [latticeAsym_quadratic, zero_div]; norm_num
  have hrep : nusIterNablaDiffGamma L 1 1 f s = 1 := by
    rw [← nusIterNablaDiffGamma_one_eq L 1 f s hnp, htrue]
  have hrel : printed_def8 = (latticeScale L) ^ 2 * nusIterNablaDiffGamma L 1 1 f s := by
    have hasym : latticeAsym L = 0 := by dsimp [L]; rw [latticeAsym_quadratic, zero_div]
    have hsc : (latticeScale L) ^ 2 ≠ 0 := pow_ne_zero 2 (latticeScale_ne_zero L)
    dsimp [printed_def8]
    rw [nusIterNablaDiffGamma_succ L 1 0 f s, Nat.zero_add, ← mul_assoc, mul_inv_cancel₀ hsc,
      one_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hasym]
    push_cast
    rw [show 2 * s + 1 - 1 - (k : ℂ) + 0 = 2 * s - (k : ℂ) + 0 by ring,
      show 2 * s + 1 + 1 - (k : ℂ) + 0 = 2 * s - (k : ℂ) + 2 + 0 by ring,
      show (1 : ℂ) + 1 = 2 by ring]
  have hsc_val : (latticeScale L) ^ 2 = 4 := by
    dsimp [L]; rw [latticeScale_quadratic]; norm_num
  refine ⟨htrue, hrep, ?_⟩
  rw [hrel, hrep, mul_one, hsc_val, htrue]
  norm_num

/-- Counterexample to Eq. (24) of Definition 10 (`main.tex` L528–532) on the
asymmetric `q`-quadratic lattice `x(s) = 2 (1/2)^s + (1/2)^{-s}`: at `ν = 0, s = 1, z = 0, α = 1`,
the first-power requirement `[x_0(1) - x_0(0)]^{(1)} = x(1) - x(0)` gives `0` (`genPower L 0 1 0 1 =
0`), whereas Eq. (24) with `c = log(c₂/c₁)/log q = 1` evaluates to a strictly nonzero number. -/
theorem erratum2b_power_swapped_qQuadratic :
    let q : ℝ := 1 / 2
    let L := NonuniformLattice.qQuadratic q (by norm_num) (by norm_num)
      2 1 0 (by norm_num) one_ne_zero
    let c_printed : ℂ := Complex.log ((1 : ℂ) / 2) / (Real.log q : ℂ)
    let printed_529 : ℂ :=
      ((2 : ℂ) * (1 - (q : ℂ)) ^ 2) ^ (1 : ℂ) * (q : ℂ) ^ (-(1 : ℂ) * (1 + (0 : ℂ) / 2)) *
        (QCalculus.qGamma q (1 - 0 + 1) * QCalculus.qGamma q (1 + 0 + 0 + c_printed + 1)) /
        (QCalculus.qGamma q (1 - 0) * QCalculus.qGamma q (1 + 0 + 0 - 1 + c_printed + 1))
    genPower L 0 1 0 1 = 0 ∧ L.eval 1 - L.eval 0 = 0 ∧ printed_529 ≠ genPower L 0 1 0 1 := by
  intro q L c_printed printed_529
  have hq0 : 0 < q := by dsimp [q]; norm_num
  have hq1 : q < 1 := by dsimp [q]; norm_num
  have hdiff : L.eval 1 - L.eval 0 = 0 := by
    dsimp [L, q]
    simp only [Complex.cpow_one, Complex.cpow_zero, neg_zero]
    rw [Complex.cpow_neg_one]
    push_cast; norm_num
  have hgen : genPower L 0 1 0 1 = 0 := by
    rw [genPower_one, L.shift_zero, L.shift_zero, hdiff]
  have hc_eq : c_printed = 1 := by
    dsimp [c_printed, q]
    have hlog_ne : (Real.log (1 / 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne)
    have hcast : ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; norm_num
    rw [hcast, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2), div_self hlog_ne]
  have hp_ne : printed_529 ≠ 0 := by
    dsimp [printed_529]
    rw [hc_eq]
    have hbase_ne : ((2 : ℂ) * (1 - (q : ℂ)) ^ 2) ^ (1 : ℂ) ≠ 0 := by
      dsimp [q]; rw [Complex.cpow_one]; push_cast; norm_num
    have hqpow_ne : (q : ℂ) ^ (-(1 : ℂ) * (1 + (0 : ℂ) / 2)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq0.ne'))
    have hqg2_val : QCalculus.qGamma q 2 = 1 := by
      have hm := modQGamma_two hq0 hq1
      rwa [modQGamma_def, sub_self, mul_zero, zero_div, Complex.cpow_zero, one_mul] at hm
    have hqg1 : QCalculus.qGamma q (1 - 0) = 1 := by
      rw [sub_zero]; exact QCalculus.qGamma_one hq0 hq1
    have hqg2 : QCalculus.qGamma q (1 - 0 + 1) = 1 := by
      rw [show (1 : ℂ) - 0 + 1 = 2 by norm_num]; exact hqg2_val
    have hqg2' : QCalculus.qGamma q (1 + 0 + 0 - 1 + 1 + 1) = 1 := by
      rw [show (1 : ℂ) + 0 + 0 - 1 + 1 + 1 = 2 by norm_num]; exact hqg2_val
    have hqg3_ne : QCalculus.qGamma q (1 + 0 + 0 + 1 + 1) ≠ 0 := by
      rw [show (1 : ℂ) + 0 + 0 + 1 + 1 = (2 : ℂ) + 1 by norm_num,
        qGamma_add_one_of_cpow_ne_one hq0 hq1 (by dsimp [q]; norm_num), hqg2_val, mul_one]
      dsimp [q]; push_cast; norm_num
    rw [hqg1, hqg2, hqg2', one_mul, mul_one, div_one]
    exact mul_ne_zero (mul_ne_zero hbase_ne hqpow_ne) hqg3_ne
  refine ⟨hgen, hdiff, ?_⟩
  rw [hgen]; exact hp_ne

/-! ## Erratum 3: Propositions `\ref{lem26}` and `\ref{lem27}` Boundary Failure -/

/-- Counterexample to the unguarded printed statements of Propositions `\ref{lem26}` (L1608) and
`\ref{lem27}` (L1684) when `β - α ∈ ℕ⁺` and `z < a + (β - α) + 1`: on `standardQuadratic` at
`a = 1, z = 2, f ≡ 1`, both `m = 2, α = 1` (`\ref{lem26}`) and genuine fractional orders
`β = 3 / 2, α = 1 / 2` (`\ref{lem27}`) have LHS `= 1 / 3` while the printed RHS
`∇_0^1 1(2)` vanishes (`= 0`). -/
theorem erratum3_lem26_lem27_integer_diff_boundary :
    let L := standardQuadratic
    let f : ℂ → ℂ := fun _ ↦ 1
    L.iterNablaDiff 0 2 (nablaFracSum L 1 1 f 1) 2 = 1 / 3 ∧
      nablaRLDiff L 0 (3 / 2) (nablaFracSum L 1 (1 / 2) f 1) 1 2 = 1 / 3 ∧
      nablaOp L 0 (2 - 1) f 1 2 = 0 ∧
      nablaOp L 0 ((3 / 2 : ℂ) - (1 / 2 : ℂ)) f 1 2 = 0 := by
  intro L f
  have hsum2 : nablaFracSum L 1 1 f 1 2 = 4 := by
    have h1 := nablaFracSum_natCast_const_one L 1 1 1 1
    rw [Nat.cast_one, show (1 : ℂ) + 1 - 1 = 1 by norm_num,
      show (1 : ℂ) + 1 = 2 by norm_num, genPower_one,
      show ((1 + 1 : ℕ) : ℂ) = 2 by norm_num, latticeGamma_two, div_one] at h1
    change nablaFracSum L 1 1 (fun _ ↦ 1) 1 2 = 4
    rw [h1]
    dsimp [L]
    simp [standardQuadratic_def, NonuniformLattice.shift_def, NonuniformLattice.eval_quadratic]
    norm_num
  have hsum1 : nablaFracSum L 1 1 f 1 1 = 0 :=
    nablaFracSum_self L 1 one_ne_zero f 1
  have hsum0 : nablaFracSum L 1 1 f 1 0 = 0 := by
    simpa using nablaFracSum_sub_nat_eq_zero L 1 one_ne_zero f 1 1
  have hlhs26 : L.iterNablaDiff 0 2 (nablaFracSum L 1 1 f 1) 2 = 1 / 3 := by
    rw [NonuniformLattice.iterNablaDiff_succ_left, NonuniformLattice.nablaDiff_def,
      bwdDiff_def (L.iterNablaDiff _ _ _),
      NonuniformLattice.iterNablaDiff_succ_left, NonuniformLattice.iterNablaDiff_succ_left,
      show L.iterNablaDiff (0 + 1 + 1) 0 (nablaFracSum L 1 1 f 1) = nablaFracSum L 1 1 f 1 from
        funext (L.iterNablaDiff_zero _ _),
      NonuniformLattice.nablaDiff_def, NonuniformLattice.nablaDiff_def,
      bwdDiff_def (nablaFracSum L 1 1 f 1), bwdDiff_def (nablaFracSum L 1 1 f 1),
      show (2 : ℂ) - 1 = 1 by norm_num, show (1 : ℂ) - 1 = 0 by norm_num,
      hsum2, hsum1, hsum0]
    dsimp [L]
    simp [bwdDiff_def, standardQuadratic_def, NonuniformLattice.shift_def,
      NonuniformLattice.eval_quadratic]
    norm_num
  have hasym : latticeAsym L = 0 := by
    dsimp [L]; rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  have hlhs27 : nablaRLDiff L 0 (3 / 2) (nablaFracSum L 1 (1 / 2) f 1) 1 2 = 1 / 3 := by
    have hceil : nablaCeilOrder (3 / 2 : ℂ) = 2 :=
      (nablaCeilOrder_eq_iff (by omega)).mpr ⟨by norm_num, by norm_num⟩
    have hcomp := nablaFracSum_comp_eq L 1 (1 / 2) (1 / 2) f 1
      (Or.inr (Or.inr ⟨latticeNonPole_of_re_pos L (by norm_num),
        latticeNonPole_of_re_pos L (by norm_num),
        latticeNonPole_of_re_pos L (by norm_num),
        latticeNonPole_of_re_pos L (by rw [hasym]; norm_num),
        latticeNonPole_of_re_pos L (by rw [hasym]; norm_num),
        latticeNonPole_of_re_pos L (by rw [hasym]; norm_num)⟩))
    rw [nablaRLDiff_def, hceil,
      show (0 : ℂ) + (3 / 2 : ℂ) = (1 : ℂ) + (1 / 2 : ℂ) by norm_num,
      show ((2 : ℕ) : ℂ) - (3 / 2 : ℂ) = (1 / 2 : ℂ) by push_cast; norm_num,
      hcomp, show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by norm_num, hlhs26]
  have hrhs : nablaOp L 0 1 f 1 2 = 0 := by
    rw [show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num,
      nablaOp_of_re_pos L 0 (by norm_num), nablaRLDiff_natCast,
      NonuniformLattice.iterNablaDiff_succ_left,
      show L.iterNablaDiff (0 + 1) 0 f = f from funext (L.iterNablaDiff_zero _ f)]
    simp [f, NonuniformLattice.nablaDiff_def, bwdDiff_def]
  refine ⟨hlhs26, hlhs27, ?_, ?_⟩
  · rw [show (2 : ℂ) - 1 = 1 by norm_num, hrhs]
  · rw [show (3 / 2 : ℂ) - (1 / 2 : ℂ) = 1 by norm_num, hrhs]

/-! ## Erratum 4: Theorem `\ref{ftaylor2}` and Proposition `\ref{pro20}` Shift Error -/

/-- Counterexample to the printed shift `x_{γ+α-(j+1)}` in Theorem `\ref{ftaylor2}` (L1778–1780)
and Proposition `\ref{pro20}` (L1807–1810) on `standardQuadratic`: at `γ = 1 / 2, α = 3 / 2`
(`k = 2`), `a = 1, z = 2, f = id`, replacing the true fixed shift `γ + α - 1 = 1` by
`γ + α - (j + 1)` changes the `j = 1` polynomial term by `1 / 2`, falsifying both printed
equalities. -/
theorem erratum4_ftaylor2_pro20_printed_shift :
    let L := standardQuadratic
    let γ : ℂ := 1 / 2
    let α : ℂ := 3 / 2
    let f : ℂ → ℂ := id
    let printed_ftaylor2_rhs : ℂ := f 2 - ∑ j ∈ Finset.range 2,
      (L.iterNablaDiff (γ + α - j) j f 1 / latticeFactorial L j) *
        genPower L (γ + α - (j + 1)) 2 1 (j : ℂ)
    let printed_pro20_rhs : ℂ := nablaRLDiff L γ α
      (fun w ↦ f w - ∑ j ∈ Finset.range 2,
        (L.iterNablaDiff (γ + α - j) j f 1 / latticeFactorial L j) *
          genPower L (γ + α - (j + 1)) w 1 (j : ℂ)) 1 2
    nablaFracSum L γ α (nablaCaputoDiff L γ α f 1) 1 2 ≠ printed_ftaylor2_rhs ∧
      nablaCaputoDiff L γ α f 1 2 ≠ printed_pro20_rhs := by
  intro L γ α f printed_ftaylor2_rhs printed_pro20_rhs
  have hasym : latticeAsym L = 0 := by
    dsimp [L]; rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  have hceil : nablaCeilOrder α = 2 :=
    (nablaCeilOrder_eq_iff (by omega)).mpr ⟨by dsimp [α]; norm_num, by dsimp [α]; norm_num⟩
  have htrue_ft2 := nablaFracTaylor_caputo L γ α f 1 1 (by dsimp [α]; norm_num)
    (Or.inr (latticeNonPole_of_re_pos L (by rw [hceil]; dsimp [α]; norm_num)))
    (latticeNonPole_of_re_pos L (by rw [hasym]; dsimp [γ, α]; norm_num))
    (latticeNonPole_of_re_pos L (by rw [hasym, hceil]; dsimp [γ]; norm_num))
  dsimp only at htrue_ft2
  rw [hceil, Nat.cast_one, one_add_one_eq_two] at htrue_ft2
  have htrue_p20 := nablaCaputoDiff_eq_nablaRLDiff_sub_taylor L γ α f 1 0 (by dsimp [α]; norm_num)
    (Or.inr (latticeNonPole_of_re_pos L (by rw [hceil]; dsimp [α]; norm_num)))
    (latticeNonPole_of_re_pos L (by rw [hasym]; dsimp [γ]; norm_num))
    (Or.inl (by rw [hceil]; dsimp [α]; norm_num))
    (latticeNonPole_of_re_pos L (by rw [hasym, hceil]; dsimp [γ, α]; norm_num))
  dsimp only at htrue_p20
  rw [hceil, show (1 : ℂ) + ((0 + 1 : ℕ) : ℂ) = 2 by norm_num] at htrue_p20
  have hd1 : L.iterNablaDiff (γ + α - 1) 1 f 1 = 1 / 2 := by
    rw [NonuniformLattice.iterNablaDiff_succ_left,
      show L.iterNablaDiff (γ + α - 1 + 1) 0 f = f from funext (L.iterNablaDiff_zero _ _),
      NonuniformLattice.nablaDiff_def, bwdDiff_def, bwdDiff_def]
    dsimp [L, γ, α, f]
    simp [standardQuadratic_def, NonuniformLattice.shift_def, NonuniformLattice.eval_quadratic]
    norm_num
  -- Common discrepancy at `w = 2`: `G_true 2 ≠ G_prt 2`
  let G_true : ℂ → ℂ := fun w ↦ f w - ∑ j ∈ Finset.range 2,
    (L.iterNablaDiff (γ + α - j) j f 1 / latticeGamma L ((j + 1 : ℕ) : ℂ)) *
      genPower L (γ + α - 1) w 1 (j : ℂ)
  let G_prt : ℂ → ℂ := fun w ↦ f w - ∑ j ∈ Finset.range 2,
    (L.iterNablaDiff (γ + α - j) j f 1 / latticeFactorial L j) *
      genPower L (γ + α - (j + 1)) w 1 (j : ℂ)
  have hG2_ne : G_true 2 ≠ G_prt 2 := by
    intro heq
    have hdiff : (∑ j ∈ Finset.range 2,
          (L.iterNablaDiff (γ + α - j) j f 1 / latticeGamma L ((j + 1 : ℕ) : ℂ)) *
            genPower L (γ + α - 1) 2 1 (j : ℂ)) -
        (∑ j ∈ Finset.range 2,
          (L.iterNablaDiff (γ + α - j) j f 1 / latticeFactorial L j) *
            genPower L (γ + α - (j + 1)) 2 1 (j : ℂ)) = 0 := by
      dsimp [G_true, G_prt] at heq
      linear_combination -heq
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
      at hdiff
    simp only [latticeGamma_natCast_add_one, Nat.cast_zero, Nat.cast_one, genPower_zero,
      latticeFactorial_one, div_one, hd1, genPower_one] at hdiff
    dsimp [L, γ, α] at hdiff
    simp only [standardQuadratic_def, NonuniformLattice.shift_def,
      NonuniformLattice.eval_quadratic] at hdiff
    norm_num at hdiff
  refine ⟨?_, ?_⟩
  · rw [htrue_ft2]; exact hG2_ne
  · rw [htrue_p20]
    intro heq
    have hrl_eval : ∀ G : ℂ → ℂ, nablaRLDiff L γ α G 1 2 =
        ((G 2 * nablaFracSum L 2 (1 / 2) (fun _ ↦ 1) 1 2) / bwdDiff (L.shift (3 / 2)) 2) /
          bwdDiff (L.shift (1 / 2)) 2 := by
      intro G
      have hsum_2 : nablaFracSum L 2 (1 / 2) G 1 2 =
          G 2 * nablaFracSum L 2 (1 / 2) (fun _ ↦ 1) 1 2 := by
        rw [← nablaFracSum_const_mul]
        have h2 : (2 : ℂ) = 1 + ((0 + 1 : ℕ) : ℂ) := by norm_num
        conv_lhs => arg 6; rw [h2]
        conv_rhs => arg 6; rw [h2]
        refine nablaFracSum_congr_of_ne_zero L 2 (α := 1 / 2) (by norm_num) fun r hr ↦ ?_
        have hr0 : r = 0 := by omega
        subst hr0
        norm_num
      have hsum_1 : nablaFracSum L 2 (1 / 2) G 1 1 = 0 :=
        nablaFracSum_self L 2 (by norm_num) G 1
      have hsum_0 : nablaFracSum L 2 (1 / 2) G 1 0 = 0 := by
        simpa using nablaFracSum_sub_nat_eq_zero L 2 (by norm_num) G 1 1
      rw [nablaRLDiff_def, hceil,
        show γ + α = 2 by dsimp [γ, α]; norm_num,
        show ((2 : ℕ) : ℂ) - α = 1 / 2 by dsimp [α]; norm_num,
        NonuniformLattice.iterNablaDiff_succ_left, NonuniformLattice.nablaDiff_def,
        bwdDiff_def (L.iterNablaDiff _ _ _),
        NonuniformLattice.iterNablaDiff_succ_left, NonuniformLattice.iterNablaDiff_succ_left,
        show L.iterNablaDiff (γ + 1 + 1) 0 (nablaFracSum L 2 (1 / 2) G 1) =
          nablaFracSum L 2 (1 / 2) G 1 from funext (L.iterNablaDiff_zero _ _),
        NonuniformLattice.nablaDiff_def, NonuniformLattice.nablaDiff_def,
        bwdDiff_def (nablaFracSum L 2 (1 / 2) G 1), bwdDiff_def (nablaFracSum L 2 (1 / 2) G 1),
        show (2 : ℂ) - 1 = 1 by norm_num, show (1 : ℂ) - 1 = 0 by norm_num,
        show γ + 1 = 3 / 2 by dsimp [γ]; norm_num,
        show γ = 1 / 2 by rfl,
        hsum_2, hsum_1, hsum_0]
      ring
    change nablaRLDiff L γ α G_true 1 2 = nablaRLDiff L γ α G_prt 1 2 at heq
    rw [hrl_eval G_true, hrl_eval G_prt] at heq
    have hb1 : bwdDiff (L.shift (1 / 2)) 2 ≠ 0 := by
      dsimp [L]; simp [bwdDiff_def, standardQuadratic_def, NonuniformLattice.shift_def,
        NonuniformLattice.eval_quadratic]; norm_num
    have hb2 : bwdDiff (L.shift (3 / 2)) 2 ≠ 0 := by
      dsimp [L]; simp [bwdDiff_def, standardQuadratic_def, NonuniformLattice.shift_def,
        NonuniformLattice.eval_quadratic]; norm_num
    have hc_eq : nablaFracSum L 2 (1 / 2) (fun _ ↦ 1) 1 2 =
        genPower L (3 / 2) 2 1 (1 / 2) / latticeGamma L (3 / 2) := by
      have hc := nablaFracSum_const_one L 2 (1 / 2) 1 1
        (latticeNonPole_of_re_pos L (by norm_num))
        (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
        (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
      rw [show (2 : ℂ) + 1 / 2 - 1 = 3 / 2 by norm_num,
        show (1 : ℂ) + (1 : ℕ) = 2 by norm_num,
        show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at hc
      exact hc
    have hc_ne : nablaFracSum L 2 (1 / 2) (fun _ ↦ 1) 1 2 ≠ 0 := by
      rw [hc_eq]
      have hnotint : ∀ k : ℤ, (1 / 2 : ℂ) ≠ (k : ℂ) := by
        intro k hk
        have hre := congrArg Complex.re hk
        simp only [Complex.div_ofNat, Complex.one_re, Complex.intCast_re] at hre
        have hz : (1 : ℤ) = 2 * k := by exact_mod_cast (show (1 : ℝ) = 2 * (k : ℝ) by linarith)
        omega
      have hg_pos : ∀ x : ℝ, 0 < x → Complex.Gamma (x : ℂ) ≠ 0 := fun x hx ↦
        Complex.Gamma_ne_zero_of_re_pos (by simpa using hx)
      have hp_ne : genPower L (3 / 2) 2 1 (1 / 2) ≠ 0 := by
        rw [genPower_of_not_int L (3 / 2) 2 1 hnotint, hasym]
        dsimp [L]
        simp only [standardQuadratic_def, latticeScale_quadratic, Complex.one_cpow, one_mul,
          latticeGamma_quadratic]
        rw [show (2 : ℂ) - 1 + 1 / 2 = ((3 / 2 : ℝ) : ℂ) by push_cast; norm_num,
          show (2 : ℂ) - 1 = ((1 : ℝ) : ℂ) by push_cast; norm_num,
          show (2 : ℂ) + 1 + 3 / 2 + 0 + 1 = ((11 / 2 : ℝ) : ℂ) by push_cast; norm_num,
          show (2 : ℂ) + 1 + 3 / 2 - 1 / 2 + 0 + 1 = ((5 : ℝ) : ℂ) by push_cast; norm_num]
        exact div_ne_zero (mul_ne_zero (hg_pos (3 / 2) (by norm_num))
          (hg_pos (11 / 2) (by norm_num)))
          (mul_ne_zero (hg_pos 1 (by norm_num)) (hg_pos 5 (by norm_num)))
      exact div_ne_zero hp_ne (latticeGamma_ne_zero (latticeNonPole_of_re_pos L (by norm_num)))
    have hmul1 : G_true 2 * nablaFracSum L 2 (1 / 2) (fun _ ↦ 1) 1 2 =
        G_prt 2 * nablaFracSum L 2 (1 / 2) (fun _ ↦ 1) 1 2 :=
      (div_left_inj₀ hb2).mp ((div_left_inj₀ hb1).mp heq)
    exact hG2_ne (mul_right_cancel₀ hc_ne hmul1)

/-! ## Erratum 5: Proposition `\ref{taylorkc}` (`\ref{ctaylor}`, L2851) Missing Half-Step Shift -/

/-- Counterexample to the unshifted formula in Proposition `\ref{taylorkc}` (`\ref{ctaylor}`,
L2851) on `standardQuadratic`: at `k = 2, a = 1, z = 5 / 2` (`n = 1`), `f = id`, the true central
sum `centralFracSum L 1 2 (L.iterCentralDiff 2 id) (5 / 2)` equals `-1`, whereas the printed RHS
using unshifted `f(a)` and `[x(z) - x_{j-1}(a)]^{(j)}` evaluates to `-9 / 8`. -/
theorem erratum5_taylorkc_missing_half_step_shift :
    let L := standardQuadratic
    let z : ℂ := 5 / 2
    let printed_ctaylor_rhs : ℂ := id z - ∑ j ∈ Finset.range 2,
      (L.iterCentralDiff j id 1 / latticeFactorial L j) *
        centralGenPower L ((j : ℂ) - 1) z 1 (j : ℂ)
    centralFracSum L 1 2 (L.iterCentralDiff 2 id) z = -1 ∧
      centralFracSum L 1 2 (L.iterCentralDiff 2 id) z ≠ printed_ctaylor_rhs := by
  intro L z printed_ctaylor_rhs
  have hasym : latticeAsym L = 0 := by
    dsimp [L]; rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  have htrue := centralTaylor_nat L 2 id 1 1
    (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
  dsimp only at htrue
  have hz_eq : (1 : ℂ) + (((2 : ℕ) : ℂ) - 1) / 2 + (1 : ℕ) = z := by
    dsimp [z]; push_cast; norm_num
  rw [hz_eq, Nat.cast_ofNat] at htrue
  have hd1 : L.iterCentralDiff 1 id 1 = 1 / 2 := by
    dsimp [L]
    rw [NonuniformLattice.iterCentralDiff_succ,
      show standardQuadratic.iterCentralDiff 0 id = id from
        funext (standardQuadratic.iterCentralDiff_zero id),
      NonuniformLattice.centralDiff_def, centDiff_def, centDiff_def]
    simp [standardQuadratic_def, NonuniformLattice.eval_quadratic]
    norm_num
  have hlhs_val : centralFracSum L 1 2 (L.iterCentralDiff 2 id) z = -1 := by
    rw [htrue, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, NonuniformLattice.iterCentralDiff_zero,
      latticeFactorial_zero, latticeFactorial_one, div_one, centralGenPower_zero,
      centralGenPower_one, show (1 : ℂ) + (2 - 1 - 1) / 2 = 1 by norm_num, hd1]
    dsimp [L, z]
    simp [standardQuadratic_def, NonuniformLattice.shift_def, NonuniformLattice.eval_quadratic]
    norm_num
  have hprt_val : printed_ctaylor_rhs = -(9 / 8) := by
    dsimp [printed_ctaylor_rhs]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, NonuniformLattice.iterCentralDiff_zero,
      latticeFactorial_zero, latticeFactorial_one, div_one, centralGenPower_zero,
      centralGenPower_one, hd1]
    dsimp [L, z]
    simp [standardQuadratic_def, NonuniformLattice.shift_def, NonuniformLattice.eval_quadratic]
    norm_num
  refine ⟨hlhs_val, ?_⟩
  rw [hlhs_val, hprt_val]; norm_num

/-! ## Erratum 6: Propositions `\ref{relation}` and `\ref{fractaylorc}` Omitted `j = 0` Term -/

/-- Counterexample to the printed lower sum index `\sum_{j=1}^{m-1}` in Propositions
`\ref{relation}` (L2966) and `\ref{fractaylorc}` (L3017) on `standardQuadratic`: at `α = 1 / 2`
(`m = 1`), `a = 1, n = 0, f ≡ 1`, `Ico 1 1` is empty so `\ref{fractaylorc}` prints `0 = 1` and
`\ref{relation}` prints `0 = centralRLDiff L (5 / 4) (1 / 2) 1 (3 / 2) ≠ 0`. -/
theorem erratum6_relation_fractaylorc_missing_j0 :
    let L := standardQuadratic
    let f : ℂ → ℂ := fun _ ↦ 1
    let α : ℂ := 1 / 2
    centralFracSum L 1 α (centralCaputoDiff L (1 + α / 2) α f) (1 + (α - 1) / 2) ≠
        f (1 + (α - 1) / 2) - ∑ j ∈ Finset.Ico 1 1,
          (L.iterCentralDiff j f (1 + (1 - 1 - (j : ℂ)) / 2) / latticeFactorial L j) *
            centralGenPower L ((j : ℂ) - 1) (1 + (α - 1) / 2) (1 + (1 - (j : ℂ)) / 2) (j : ℂ) ∧
      centralCaputoDiff L (1 + α / 2) α f (3 / 2) ≠
        centralRLDiff L (1 + α / 2) α
          (fun w ↦ f w - ∑ j ∈ Finset.Ico 1 1,
            (L.iterCentralDiff j f (1 + (α - 1 - (j : ℂ)) / 2) / latticeFactorial L j) *
              centralGenPower L ((j : ℂ) - 1) w (1 + (α - (j : ℂ)) / 2) (j : ℂ)) (3 / 2) := by
  intro L f α
  have hasym : latticeAsym L = 0 := by
    dsimp [L]; rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  have hceil : nablaCeilOrder α = 1 :=
    (nablaCeilOrder_eq_iff le_rfl).mpr ⟨by dsimp [α]; norm_num, by dsimp [α]; norm_num⟩
  have hcap0 : ∀ b z : ℂ, centralCaputoDiff L b α f z = 0 := by
    intro b z
    have hconst : f = fracExpTerm L 0 α 0 := funext fun w ↦ (fracExpTerm_zero L 0 α w).symm
    rw [hconst]
    exact centralCaputoDiff_fracExpTerm_zero L b 0 (by dsimp [α]; norm_num) z
  constructor
  · have hlhs0 : centralFracSum L 1 α (centralCaputoDiff L (1 + α / 2) α f) (1 + (α - 1) / 2) =
        0 := by
      rw [show centralCaputoDiff L (1 + α / 2) α f = fun _ ↦ 0 from funext (hcap0 _)]
      simpa using centralFracSum_const_mul L 1 α 0 (fun _ ↦ 0) (1 + (α - 1) / 2)
    rw [hlhs0, Finset.Ico_self, Finset.sum_empty, sub_zero]
    dsimp [f]; norm_num
  · rw [hcap0]
    simp only [Finset.Ico_self, Finset.sum_empty, sub_zero]
    rw [centralRLDiff_def, hceil, Nat.cast_one,
      show (1 : ℂ) - α = 1 / 2 by dsimp [α]; norm_num,
      show (1 : ℂ) + α / 2 = 5 / 4 by dsimp [α]; norm_num,
      NonuniformLattice.iterCentralDiff_succ,
      show L.iterCentralDiff 0 (centralFracSum L (5 / 4) (1 / 2) f) =
        centralFracSum L (5 / 4) (1 / 2) f from funext (L.iterCentralDiff_zero _),
      NonuniformLattice.centralDiff_def, centDiff_def,
      show (3 / 2 : ℂ) + 1 / 2 = 2 by norm_num,
      show (3 / 2 : ℂ) - 1 / 2 = 1 by norm_num]
    have hlo0 : centralFracSum L (5 / 4) (1 / 2) f 1 = 0 := by
      rw [centralFracSum_eq_nablaFracSum_zero,
        show (1 : ℂ) - (1 / 2 - 1) / 2 = 5 / 4 by norm_num]
      exact nablaFracSum_self L 0 (by norm_num) _ (5 / 4)
    have hhi_eq : centralFracSum L (5 / 4) (1 / 2) f 2 =
        centralGenPower L (-1 / 2) 2 (5 / 4) (1 / 2) / latticeGamma L (3 / 2) := by
      have hc := centralFracSum_const_one L (5 / 4) (1 / 2) 1
        (latticeNonPole_of_re_pos L (by norm_num))
        (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
        (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
      dsimp only at hc
      rw [show (5 / 4 : ℂ) + (1 / 2 - 1) / 2 + (1 : ℕ) = 2 by push_cast; norm_num,
        show (1 / 2 : ℂ) - 1 = -1 / 2 by norm_num,
        show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at hc
      exact hc
    have hnotint : ∀ k : ℤ, (1 / 2 : ℂ) ≠ (k : ℂ) := by
      intro k hk
      have hre := congrArg Complex.re hk
      simp only [Complex.div_ofNat, Complex.one_re, Complex.intCast_re] at hre
      have hz : (1 : ℤ) = 2 * k := by exact_mod_cast (show (1 : ℝ) = 2 * (k : ℝ) by linarith)
      omega
    have hpow_ne : centralGenPower L (-1 / 2) 2 (5 / 4) (1 / 2) ≠ 0 := by
      rw [centralGenPower_def, genPower_of_not_int L 0 2 _ hnotint, hasym]
      dsimp [L]
      simp only [standardQuadratic_def, latticeScale_quadratic, Complex.one_cpow, one_mul,
        latticeGamma_quadratic]
      have hg_pos : ∀ x : ℝ, 0 < x → Complex.Gamma (x : ℂ) ≠ 0 := fun x hx ↦
        Complex.Gamma_ne_zero_of_re_pos (by simpa using hx)
      rw [show (2 : ℂ) - (5 / 4 + -1 / 2 / 2) + 1 / 2 = ((3 / 2 : ℝ) : ℂ) by push_cast; norm_num,
        show (2 : ℂ) - (5 / 4 + -1 / 2 / 2) = ((1 : ℝ) : ℂ) by push_cast; norm_num,
        show (2 : ℂ) + (5 / 4 + -1 / 2 / 2) + 0 + 0 + 1 = ((4 : ℝ) : ℂ) by push_cast; norm_num,
        show (2 : ℂ) + (5 / 4 + -1 / 2 / 2) + 0 - 1 / 2 + 0 + 1 = ((7 / 2 : ℝ) : ℂ) by
          push_cast; norm_num]
      exact div_ne_zero (mul_ne_zero (hg_pos (3 / 2) (by norm_num)) (hg_pos 4 (by norm_num)))
        (mul_ne_zero (hg_pos 1 (by norm_num)) (hg_pos (7 / 2) (by norm_num)))
    have hgam_ne : latticeGamma L (3 / 2) ≠ 0 :=
      latticeGamma_ne_zero (latticeNonPole_of_re_pos L (by norm_num))
    have hden_ne : centDiff L.eval (3 / 2) ≠ 0 := by
      dsimp [L]; simp [centDiff_def, standardQuadratic_def, NonuniformLattice.eval_quadratic]
      norm_num
    rw [hlo0, sub_zero, hhi_eq]
    exact Ne.symm (div_ne_zero (div_ne_zero hpow_ne hgam_ne) hden_ne)

/-! ## Erratum 7: Theorem `\ref{sequencetaylor}` RL vs. Caputo Conflation -/

/-- Counterexample to substituting `seqCentralRLDiff` (`\ref{sequencedef}`) into eq. `\ref{staylor}`
of Theorem `\ref{sequencetaylor}` (L3048–3078) for fractional `α = 1 / 2` on `standardQuadratic`: at
`k = 1, a = 1, n = 1` (`z = 2`), `f ≡ 1`, `seqCentralCaputoDiff` satisfies the Taylor identity
(`0 = 0`), whereas `seqCentralRLDiff` gives `1` on the LHS and `0` on the RHS. -/
theorem erratum7_sequencetaylor_rl_vs_caputo :
    let L := standardQuadratic
    let f : ℂ → ℂ := fun _ ↦ 1
    let α : ℝ := 1 / 2
    centralFracSum L (1 + 1 / 2 - (α : ℂ) / 2) (α : ℂ)
        (seqCentralCaputoDiff L (1 + 1 / 2) (α : ℂ) 1 f) 2 =
      f 2 - ∑ j ∈ Finset.range 1,
        (seqCentralCaputoDiff L (1 + 1 / 2) (α : ℂ) j f (1 - j * (α : ℂ) / 2) /
            latticeGamma L (j * (α : ℂ) + 1)) *
          centralGenPower L (j * (α : ℂ) - 1) 2 (1 + 1 / 2 - j * (α : ℂ) / 2) (j * (α : ℂ)) ∧
      centralFracSum L (1 + 1 / 2 - (α : ℂ) / 2) (α : ℂ)
          (seqCentralRLDiff L (1 + 1 / 2) (α : ℂ) 1 f) 2 ≠
        f 2 - ∑ j ∈ Finset.range 1,
          (seqCentralRLDiff L (1 + 1 / 2) (α : ℂ) j f (1 - j * (α : ℂ) / 2) /
              latticeGamma L (j * (α : ℂ) + 1)) *
            centralGenPower L (j * (α : ℂ) - 1) 2 (1 + 1 / 2 - j * (α : ℂ) / 2)
              (j * (α : ℂ)) := by
  intro L f α
  have hasym : latticeAsym L = 0 := by
    dsimp [L]; rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  constructor
  · have hcap := seqCentralCaputo_taylor L (α := α) (by dsimp [α]; norm_num)
      (by dsimp [α]; norm_num) 1 f 1 1 fun m hm ↦
        ⟨latticeNonPole_of_re_pos L (by
          rw [hasym]; dsimp [α]
          have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm
          simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re,
            Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
          norm_num; linarith),
         latticeNonPole_of_re_pos L (by
          rw [hasym]; dsimp [α]
          have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm
          simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re,
            Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
          norm_num; linarith)⟩
    simpa [Nat.cast_one, one_mul, show (1 : ℂ) + 1 = 2 by norm_num] using hcap
  · have hceil : nablaCeilOrder (α : ℂ) = 1 :=
      (nablaCeilOrder_eq_iff le_rfl).mpr ⟨by dsimp [α]; norm_num, by dsimp [α]; norm_num⟩
    have hp5 := centralFracSum_centralRLDiff_of_not_nat L (p := α) (r := α)
      (by dsimp [α]; norm_num) (by dsimp [α]; norm_num)
      (by rw [hceil, Nat.cast_one]; dsimp [α]; push_cast; norm_num)
      f (5 / 4) 0
      (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
      (latticeNonPole_of_re_pos L (by rw [hasym, hceil]; dsimp [α]; norm_num))
      (latticeNonPole_of_re_pos L (by rw [hasym]; dsimp [α]; norm_num))
      (Or.inl fun d hd ↦ by
        rw [sub_self] at hd
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d) hd.symm)
    dsimp only at hp5
    rw [hceil, Nat.cast_one, sub_self, centralOp_zero, Finset.sum_range_one, Nat.cast_zero,
      zero_sub,
      show -(1 : ℂ) + (α : ℂ) = -(1 / 2 : ℂ) by dsimp [α]; push_cast; norm_num,
      show (5 / 4 : ℂ) + ((α : ℂ) + 1) / 2 + 0 = 2 by dsimp [α]; push_cast; norm_num,
      show (5 / 4 : ℂ) + (α : ℂ) / 2 = 1 + 1 / 2 by dsimp [α]; push_cast; norm_num] at hp5
    have hop0 : centralOp L (1 + 1 / 2) (-(1 / 2 : ℂ)) f (5 / 4 + (1 - 1 - 0) / 2) = 0 := by
      rw [centralOp_of_re_nonpos L _ (by norm_num), neg_neg,
        centralFracSum_eq_nablaFracSum_zero,
        show (5 / 4 : ℂ) + (1 - 1 - 0) / 2 - (1 / 2 - 1) / 2 = 1 + 1 / 2 by norm_num]
      exact nablaFracSum_self L 0 (by norm_num) _ (1 + 1 / 2)
    rw [hop0, zero_mul, zero_div, sub_zero] at hp5
    have hseq1 : seqCentralRLDiff L (1 + 1 / 2) (α : ℂ) 1 f =
        centralRLDiff L (1 + 1 / 2) (α : ℂ) f :=
      funext fun w ↦ by
        rw [seqCentralRLDiff_succ,
          show seqCentralRLDiff L (1 + 1 / 2) (α : ℂ) 0 f = f from
            funext (seqCentralRLDiff_zero L _ _ f)]
    have hrhs0 : f 2 - (∑ j ∈ Finset.range 1,
        (seqCentralRLDiff L (1 + 1 / 2) (α : ℂ) j f (1 - j * (α : ℂ) / 2) /
            latticeGamma L (j * (α : ℂ) + 1)) *
          centralGenPower L (j * (α : ℂ) - 1) 2 (1 + 1 / 2 - j * (α : ℂ) / 2)
            (j * (α : ℂ))) = 0 := by
      rw [Finset.sum_range_one]
      simp [f, latticeGamma_one]
    rw [show (1 : ℂ) + 1 / 2 - (α : ℂ) / 2 = 5 / 4 by dsimp [α]; push_cast; norm_num,
      hseq1, hp5, hrhs0]
    dsimp [f]; norm_num

/-! ## Erratum 8: Divergence of `e(1, λ, z)` on Quadratic Lattices (`λ ≠ 0`) -/

private lemma quadratic_fracExpTerm_even_succ (m : ℕ) :
    fracExpTerm standardQuadratic 0 1 (2 * (m + 1)) 0 =
      fracExpTerm standardQuadratic 0 1 (2 * m) 0 *
        (((2 * (m : ℂ) + 1) ^ 4) / (16 * (2 * (m : ℂ) + 1) * (2 * (m : ℂ) + 2))) := by
  have hnum : centralGenPower standardQuadratic (((2 * (m + 1) : ℕ) : ℂ) - 1) 0 0
        ((2 * (m + 1) : ℕ) : ℂ) =
      centralGenPower standardQuadratic (((2 * m : ℕ) : ℂ) - 1) 0 0 ((2 * m : ℕ) : ℂ) *
        (((2 * (m : ℂ) + 1) ^ 4) / 16) := by
    rw [centralGenPower_natCast, centralGenPower_natCast,
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Finset.prod_range_succ' _ (2 * m + 1), Finset.prod_range_succ _ (2 * m)]
    have hmid : (∏ k ∈ Finset.range (2 * m),
        (standardQuadratic.eval 0 -
          standardQuadratic.shift ((((2 * m + 1 + 1 : ℕ) : ℂ) - 1) - 2 * ((k + 1 : ℕ) : ℂ)) 0)) =
        ∏ k ∈ Finset.range (2 * m),
          (standardQuadratic.eval 0 -
            standardQuadratic.shift ((((2 * m : ℕ) : ℂ) - 1) - 2 * (k : ℂ)) 0) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 2; push_cast; ring
    have hends : (standardQuadratic.eval 0 -
          standardQuadratic.shift ((((2 * m + 1 + 1 : ℕ) : ℂ) - 1) - 2 * ((2 * m + 1 : ℕ) : ℂ)) 0) *
        (standardQuadratic.eval 0 -
          standardQuadratic.shift ((((2 * m + 1 + 1 : ℕ) : ℂ) - 1) - 2 * (0 : ℂ)) 0) =
        ((2 * (m : ℂ) + 1) ^ 4) / 16 := by
      simp only [standardQuadratic_def, NonuniformLattice.shift_def,
        NonuniformLattice.eval_quadratic]
      push_cast; ring
    rw [hmid, Nat.cast_zero]
    linear_combination (∏ k ∈ Finset.range (2 * m),
      (standardQuadratic.eval 0 -
        standardQuadratic.shift ((((2 * m : ℕ) : ℂ) - 1) - 2 * (k : ℂ)) 0)) * hends
  have hden : latticeFactorial standardQuadratic (2 * (m + 1)) =
      latticeFactorial standardQuadratic (2 * m) *
        ((2 * (m : ℂ) + 1) * (2 * (m : ℂ) + 2)) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      latticeFactorial_succ, latticeFactorial_succ]
    simp only [standardQuadratic_def, latticeNum_quadratic]
    push_cast; ring
  have hfac_ne : latticeFactorial standardQuadratic (2 * m) ≠ 0 :=
    latticeFactorial_ne_zero standardQuadratic (2 * m)
  have h1_ne : 2 * (m : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by positivity : (2 : ℝ) * (m : ℝ) + 1 ≠ 0)
  have h2_ne : 2 * (m : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (by positivity : (2 : ℝ) * (m : ℝ) + 2 ≠ 0)
  rw [fracExpTerm_one_order, fracExpTerm_one_order, hnum, hden]
  field_simp [hfac_ne, h1_ne, h2_ne]

/-- Counterexample to global convergence of the Section 9 exponential series (`\ref{fra-eq}`,
`\ref{fraexp}`, `\ref{fraexp2}`, L3104–3220) on quadratic lattices: on `standardQuadratic`
(`x(s) = s²`), `∑_{k=0}^∞ λ^k [x(0) - x_{k-1}(0)]^{(k)} / [k]_L!` diverges for every `λ ≠ 0`. -/
theorem erratum8_fracExp_diverges_on_quadratic (lam : ℂ) (hlam : lam ≠ 0) :
    ¬ Summable fun k : ℕ ↦ lam ^ k * fracExpTerm standardQuadratic 0 1 k 0 := by
  let g : ℕ → ℂ := fun k ↦ lam ^ k * fracExpTerm standardQuadratic 0 1 k 0
  have hnorm_pos : ∀ m : ℕ, 0 < ‖g (2 * m)‖ := by
    intro m
    induction m with
    | zero =>
        dsimp [g]; simp
    | succ m ih =>
        have hstep : g (2 * (m + 1)) = g (2 * m) * (lam ^ 2 *
            (((2 * (m : ℂ) + 1) ^ 4) / (16 * (2 * (m : ℂ) + 1) * (2 * (m : ℂ) + 2)))) := by
          dsimp [g]
          rw [quadratic_fracExpTerm_even_succ m,
            show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
          ring
        rw [hstep, norm_mul (g (2 * m)), norm_mul (lam ^ 2), norm_pow]
        have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
        have hrat_eq : (((2 * (m : ℂ) + 1) ^ 4) /
            (16 * (2 * (m : ℂ) + 1) * (2 * (m : ℂ) + 2))) =
            ((((2 * (m : ℝ) + 1) ^ 4 / (16 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) : ℝ)) : ℂ) := by
          push_cast; rfl
        have hrat_pos : 0 < ‖(((2 * (m : ℂ) + 1) ^ 4) /
            (16 * (2 * (m : ℂ) + 1) * (2 * (m : ℂ) + 2)))‖ := by
          rw [hrat_eq, Complex.norm_of_nonneg (by positivity)]
          positivity
        exact mul_pos ih (mul_pos (pow_pos hlam_pos 2) hrat_pos)
  have hnorm_step : ∀ m : ℕ,
      (‖lam‖ ^ 2 * ((m : ℝ) + 1 / 2) ^ 2 / 8) * ‖g (2 * m)‖ ≤ ‖g (2 * (m + 1))‖ := by
    intro m
    have hstep : g (2 * (m + 1)) = g (2 * m) * (lam ^ 2 *
        (((2 * (m : ℂ) + 1) ^ 4) / (16 * (2 * (m : ℂ) + 1) * (2 * (m : ℂ) + 2)))) := by
      dsimp [g]
      rw [quadratic_fracExpTerm_even_succ m]
      conv_lhs => arg 1; rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    have hrat_eq : (((2 * (m : ℂ) + 1) ^ 4) /
        (16 * (2 * (m : ℂ) + 1) * (2 * (m : ℂ) + 2))) =
        ((((2 * (m : ℝ) + 1) ^ 4 / (16 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) : ℝ)) : ℂ) := by
      push_cast; rfl
    have hpoly : ((m : ℝ) + 1 / 2) ^ 2 / 8 ≤
        (2 * (m : ℝ) + 1) ^ 4 / (16 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) := by
      have hden_pos : 0 < 16 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) := by positivity
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hden_pos]
      have hid : (2 * (m : ℝ) + 1) ^ 4 * 8 -
          ((m : ℝ) + 1 / 2) ^ 2 * (16 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) =
          8 * (m : ℝ) * (2 * (m : ℝ) + 1) ^ 3 := by ring
      have hnonneg : 0 ≤ 8 * (m : ℝ) * (2 * (m : ℝ) + 1) ^ 3 := by positivity
      linarith
    rw [hstep, norm_mul (g (2 * m)), norm_mul (lam ^ 2), norm_pow, hrat_eq,
      Complex.norm_of_nonneg (by positivity), mul_comm ‖g (2 * m)‖, mul_div_assoc']
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hpoly (sq_nonneg ‖lam‖)
  set M : ℕ := Nat.ceil (4 / ‖lam‖)
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hM_ge : 4 / ‖lam‖ ≤ (M : ℝ) := Nat.le_ceil _
  have hstay : ∀ d : ℕ, ‖g (2 * M)‖ ≤ ‖g (2 * (M + d))‖ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        have h1 : 1 ≤ ‖lam‖ ^ 2 * (((M + d : ℕ) : ℝ) + 1 / 2) ^ 2 / 8 := by
          have hge4 : 4 ≤ ‖lam‖ * (((M + d : ℕ) : ℝ) + 1 / 2) := by
            have hMd : (M : ℝ) < ((M + d : ℕ) : ℝ) + 1 / 2 := by
              push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
            have hdiv := (div_le_iff₀ hlam_pos).mp (le_trans hM_ge hMd.le)
            linarith
          have hsq : 16 ≤ (‖lam‖ * (((M + d : ℕ) : ℝ) + 1 / 2)) ^ 2 := by nlinarith
          rw [mul_pow] at hsq
          linarith
        have hstep := hnorm_step (M + d)
        have hge : ‖g (2 * (M + d))‖ ≤ ‖g (2 * (M + d + 1))‖ :=
          le_trans (by simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hstep
        exact le_trans ih (by simpa [Nat.add_assoc] using hge)
  intro hsum
  have ht0 : Tendsto (fun d : ℕ ↦ ‖g (2 * (M + d))‖) atTop (𝓝 0) :=
    hsum.norm.tendsto_atTop_zero.comp
      (tendsto_atTop_mono (fun d ↦ by omega : ∀ d : ℕ, d ≤ 2 * (M + d)) tendsto_id)
  have hle0 : ‖g (2 * M)‖ ≤ 0 := ge_of_tendsto ht0 (Filter.Eventually.of_forall hstay)
  linarith [hnorm_pos M]

/-- Parameterless corollary (`λ = 1`) for `fracExp`: the series defining `e(1, 0)` diverges on
`standardQuadratic`. -/
theorem erratum8_fracExp_one_diverges_on_quadratic :
    ¬ Summable fun k : ℕ ↦ fracExpTerm standardQuadratic 0 1 k 0 := by
  simpa using erratum8_fracExp_diverges_on_quadratic 1 one_ne_zero

end Papers.arxiv_1910_05130
