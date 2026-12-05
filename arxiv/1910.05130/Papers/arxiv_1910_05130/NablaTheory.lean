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

public import Papers.arxiv_1910_05130.Lattices
public import Papers.arxiv_1910_05130.ModQGamma
public import Papers.arxiv_1910_05130.GenPower
public import Papers.arxiv_1910_05130.EulerBetaPochhammer
public import Papers.arxiv_1910_05130.EulerBeta
public import Papers.arxiv_1910_05130.NablaFractional

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fundamental Theorems and Taylor Formulas for Nabla Fractional Calculus

Formalization of Section 6 (`\ref{lem22}`, `\ref{taylork}`, `\ref{banqun}`, `\ref{basic}`,
`\ref{lem26}`, `\ref{lem27}`, `\ref{ftaylor1}`, `\ref{ftaylor2}`, `\ref{pro20}`, `\ref{pro21}`)
of Jinfa Cheng, *On the Definitions of Fractional Sum and Difference on Non-uniform Lattices*
(`arXiv:1910.05130v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1910.05130».nablaFracSum_natCast_const_one`,
  `Papers.«arxiv-1910.05130».nablaFracSum_const_one`,
  `Papers.«arxiv-1910.05130».nablaFracSum_const_one_of_re_pos`: Fractional nabla sum of the
  constant function `1` (Lemma `\ref{lem22}`).
* `Papers.«arxiv-1910.05130».nablaTaylor_nat`,
  `Papers.«arxiv-1910.05130».iterNablaSum_iterNablaDiff`: Discrete Taylor theorem on non-uniform
  lattices (Theorem `\ref{taylork}`).
* `Papers.«arxiv-1910.05130».nablaFracSum_semigroup_comm`,
  `Papers.«arxiv-1910.05130».nablaRLDiff_nablaFracSum`,
  `Papers.«arxiv-1910.05130».nablaRLDiff_nablaFracSum_ofReal`: Semigroup commutativity
  (Proposition `\ref{banqun}`) and Riemann–Liouville left-inverse law (Proposition `\ref{basic}`).
* `Papers.«arxiv-1910.05130».nablaOp_iterNablaDiff_nablaFracSum`,
  `Papers.«arxiv-1910.05130».nablaOp_nablaRLDiff_nablaFracSum`: Composition laws for `∇^m ∇^{-α}`
  and `∇^β ∇^{-α}` (Propositions `\ref{lem26}` and `\ref{lem27}`).
* `Papers.«arxiv-1910.05130».nablaFracTaylor_rl`,
  `Papers.«arxiv-1910.05130».nablaFracTaylor_caputo`,
  `Papers.«arxiv-1910.05130».nablaCaputoDiff_eq_nablaRLDiff_sub_taylor`,
  `Papers.«arxiv-1910.05130».nablaCaputoDiff_nablaFracSum`: Riemann–Liouville and Caputo fractional
  Taylor formulas, Caputo–Riemann–Liouville polynomial relation, and Caputo left-inverse identity
  (Propositions `\ref{ftaylor1}`, `\ref{pro20}`, `\ref{pro21}` and Theorem `\ref{ftaylor2}`).

## Source correspondence

* `main.tex` (`arXiv:1910.05130v1`):
  - Lemma `\label{lem22}` (L1403–1430): `nablaFracSum_natCast_const_one`, `nablaFracSum_const_one`,
    `nablaFracSum_const_one_of_re_pos`.
  - Theorem `\label{taylork}` (L1432–1525): `nablaTaylor_nat`, `iterNablaSum_iterNablaDiff`.
  - Proposition `\label{banqun}` (L1527–1576): `nablaFracSum_semigroup_comm`.
  - Proposition `\label{basic}` (L1578–1603): `nablaRLDiff_nablaFracSum`,
    `nablaRLDiff_nablaFracSum_ofReal`.
  - Proposition `\label{lem26}` (L1605–1679): `nablaOp_iterNablaDiff_nablaFracSum`.
  - Proposition `\label{lem27}` (L1681–1721): `nablaOp_nablaRLDiff_nablaFracSum`.
  - Proposition `\label{ftaylor1}` (L1723–1772): `nablaFracTaylor_rl`.
  - Theorem `\label{ftaylor2}` (L1774–1799): `nablaFracTaylor_caputo`.
  - Proposition `\label{pro20}` (L1804–1827): `nablaCaputoDiff_eq_nablaRLDiff_sub_taylor`.
  - Proposition `\label{pro21}` (L1829–1860): `nablaCaputoDiff_nablaFracSum`,
    `nablaCaputoDiff_nablaFracSum_ofReal`.

## Formalization notes

* Propositions `\ref{lem26}` (L1608) and `\ref{lem27}` (L1684): when `β - α = r ∈ ℕ⁺` and
  `z < a + r + 1`, `∇_γ^r f(z)` inspects `f(a - j)` outside `{a + 1, ..., z}` while the LHS ignores
  values `≤ a`; the exact boundary disjunct is included here (counterexamples in
  `ErrataWitnesses.lean`).
* Theorem `\ref{ftaylor2}` (L1778–1780) and Proposition `\ref{pro20}` (L1807–1810): `main.tex`
  prints `x_{γ+α-(j+1)}` (and `f(t)` / order `k` in L1778–1779) where substituting `γ' = γ + α - k`
  into Theorem `\ref{taylork}` yields the fixed shift `x_{γ+α-1}` (`(γ + α - k) + k - 1 =
  γ + α - 1`). Both repaired theorems are proved here, with counterexamples to the printed shift in
  `ErrataWitnesses.lean`.
-/

public section

namespace Papers.arxiv_1910_05130

open Finset

/-! ## Iterated nabla difference helpers -/

section Helpers

/-- Composition of iterated nabla differences:
`∇_γ^{r+k} f(z) = ∇_γ^r (∇_{γ+r}^k f)(z)`. -/
theorem iterNablaDiff_add_order (L : NonuniformLattice) (γ : ℂ) (r k : ℕ)
    (f : ℂ → ℂ) (z : ℂ) :
    L.iterNablaDiff γ (r + k) f z =
      L.iterNablaDiff γ r (L.iterNablaDiff (γ + r) k f) z := by
  induction r generalizing γ z with
  | zero => simp
  | succ r ih =>
      rw [Nat.succ_add, NonuniformLattice.iterNablaDiff_succ_left,
        NonuniformLattice.iterNablaDiff_succ_left]
      have hcongr : L.iterNablaDiff (γ + 1) (r + k) f =
          L.iterNablaDiff (γ + 1) r (L.iterNablaDiff (γ + ((r + 1 : ℕ) : ℂ)) k f) := by
        funext w
        rw [ih (γ + 1) w]
        have hsh : γ + 1 + (r : ℂ) = γ + ((r + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [hsh]
      rw [hcongr]

/-- `iterNablaDiff` vanishes at `z` whenever `f (z - j) = 0` for all `j ≤ k`. -/
theorem iterNablaDiff_eq_zero_of_sub_zero (L : NonuniformLattice) (γ : ℂ) (k : ℕ)
    {f : ℂ → ℂ} {z : ℂ} (hf : ∀ j ≤ k, f (z - j) = 0) :
    L.iterNablaDiff γ k f z = 0 := by
  have hc : L.iterNablaDiff γ k f z = L.iterNablaDiff γ k (fun _ ↦ 0) z :=
    iterNablaDiff_congr L γ k hf
  have h0 : L.iterNablaDiff γ k (fun _ ↦ (0 : ℂ)) z = 0 := by
    simpa using iterNablaDiff_const_mul L γ 0 k (fun _ ↦ 0) z
  exact hc.trans h0

/-- A degree-`j` generalized power `[x_{γ+m-1}(w) - x_{γ+m-1}(a)]^{(j)}` is annihilated by
`∇_γ^m` whenever `j < m` and the intermediate lattice steps are nonzero. -/
theorem iterNablaDiff_genPower_eq_zero_of_lt (L : NonuniformLattice) (γ a z : ℂ)
    {j m : ℕ} (hjm : j < m)
    (hstep : ∀ r < m, ∀ s < m,
      bwdDiff (L.shift (γ + r)) (z - s) ≠ 0) :
    L.iterNablaDiff γ m (fun w ↦ genPower L (γ + m - 1) w a (j : ℂ)) z = 0 := by
  induction m generalizing γ j z with
  | zero => omega
  | succ m ih =>
      rw [NonuniformLattice.iterNablaDiff_succ_right]
      cases j with
      | zero =>
          refine iterNablaDiff_eq_zero_of_sub_zero L γ m fun s _ ↦ ?_
          simp [NonuniformLattice.nablaDiff_def, bwdDiff_def]
      | succ j =>
          have hcongr :
              L.iterNablaDiff γ m
                (L.nablaDiff (γ + m)
                  (fun w ↦ genPower L (γ + (m + 1 : ℕ) - 1) w a ((j + 1 : ℕ) : ℂ))) z =
              L.iterNablaDiff γ m
                (fun w ↦ latticeNum L ((j + 1 : ℕ) : ℂ) *
                  genPower L (γ + m - 1) w a (j : ℂ)) z := by
            refine iterNablaDiff_congr L γ m fun s hs ↦ ?_
            have hst : bwdDiff (L.shift (γ + m)) (z - s) ≠ 0 :=
              hstep m (Nat.lt_succ_self m) s (by omega)
            have hnd := nablaDiff_genPower_natCast L (γ + m - 1) (z - s) a (j + 1)
              (by simpa [sub_add_cancel] using hst)
            have hnd2 := congrArg Neg.neg hnd
            simp only [neg_mul, neg_neg, sub_add_cancel] at hnd2
            have hsh : γ + ((m + 1 : ℕ) : ℂ) - 1 = γ + (m : ℂ) := by push_cast; ring
            have hexp : ((j + 1 : ℕ) : ℂ) - 1 = (j : ℂ) := by push_cast; ring
            rw [hsh]
            exact hnd2.trans (by rw [hexp])
          rw [hcongr, iterNablaDiff_const_mul,
            ih γ z (by omega) (fun r hr s hs ↦ hstep r (by omega) s (by omega)), mul_zero]

private lemma genPower_self_succ_nat (L : NonuniformLattice) (ν a : ℂ) (k : ℕ) :
    genPower L ν a a ((k + 1 : ℕ) : ℂ) = 0 := by
  rw [genPower_natCast]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)

end Helpers

/-! ## Section 6: Lemma `\ref{lem22}` and Theorem `\ref{taylork}` -/

section TaylorAndPowerSum

/-- Natural-order specialization of Lemma `\ref{lem22}` (unconditional):
`∇_γ^{-k} 1(a + n) = [x_{γ+k-1}(a + n) - x_{γ+k-1}(a)]^{(k)} / [Γ(k + 1)]_L`. -/
theorem nablaFracSum_natCast_const_one (L : NonuniformLattice) (γ a : ℂ) (k n : ℕ) :
    nablaFracSum L γ (k : ℂ) (fun _ ↦ 1) a (a + n) =
      genPower L (γ + k - 1) (a + n) a (k : ℂ) / latticeGamma L ((k + 1 : ℕ) : ℂ) := by
  cases k with
  | zero =>
      simp [latticeGamma_one]
  | succ m =>
      have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      cases n with
      | zero =>
          simp only [Nat.cast_zero, add_zero, nablaFracSum_self L γ hm0,
            genPower_self_succ_nat, zero_div]
      | succ r =>
          have hbeta := eulerBeta_nabla_shift_nat L (γ - 1) a (r + 1) 0 m
          have h1 : γ - 1 + 1 = γ := by ring
          have h2 : γ - 1 + ((m + 1 : ℕ) : ℂ) = γ + ((m + 1 : ℕ) : ℂ) - 1 := by ring
          rw [h1, h2] at hbeta
          simp only [zero_add] at hbeta
          rw [nablaFracSum_of_ne_zero L γ hm0, ← hbeta, ← nablaInt_const_mul]
          refine nablaInt_congr L γ fun j _ ↦ ?_
          rw [Nat.cast_zero, genPower_zero, show ((0 + 1 : ℕ) : ℂ) = 1 by norm_num,
            latticeGamma_one, div_one, mul_one, mul_one]
          have hexp : ((m + 1 : ℕ) : ℂ) - 1 = (m : ℂ) := by push_cast; ring
          rw [hexp, div_eq_inv_mul]

/-- Complex-order Lemma `\ref{lem22}` (L1403–1430):
`∇_γ^{-α} 1(a + n) = [x_{γ+α-1}(a + n) - x_{γ+α-1}(a)]^{(α)} / [Γ(α + 1)]_L`. -/
theorem nablaFracSum_const_one (L : NonuniformLattice) (γ α a : ℂ) (n : ℕ)
    (hα : latticeNonPole L α)
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + α + 1 + latticeAsym L)) :
    nablaFracSum L γ α (fun _ ↦ 1) a (a + n) =
      genPower L (γ + α - 1) (a + n) a α / latticeGamma L (α + 1) := by
  have hα0 : α ≠ 0 := fun h0 ↦ hα 0 (by simp [h0])
  cases n with
  | zero =>
      simp only [Nat.cast_zero, add_zero, nablaFracSum_self L γ hα0]
      have hself := eulerBeta_nabla_shift_self L (γ - 1) a 0 α
        (by simpa [zero_add] using hα.shift_nat 1) (by simpa [zero_add] using hα0)
      rw [nablaInt_self] at hself
      simpa [show γ - 1 + α = γ + α - 1 by ring, zero_add] using hself
  | succ r =>
      have hbeta := eulerBeta_nabla_shift L (γ - 1) a 0 α r hα
        (by simpa using latticeNonPole_natCast_succ L 0)
        (by simpa [zero_add] using hα.shift_nat 1)
        (by convert hu using 1; ring)
        (by convert huα using 1; ring)
        (by convert hu using 1; ring)
      dsimp only at hbeta
      have h1 : γ - 1 + 1 = γ := by ring
      have h2 : γ - 1 + α = γ + α - 1 := by ring
      rw [h1, h2] at hbeta
      simp only [zero_add] at hbeta
      rw [nablaFracSum_of_ne_zero L γ hα0, ← hbeta, ← nablaInt_const_mul]
      refine nablaInt_congr L γ fun j _ ↦ ?_
      rw [genPower_zero, latticeGamma_one, div_one, mul_one, mul_one, div_eq_inv_mul]

/-- Positive-real-part specialization of Lemma `\ref{lem22}` (`Re α > 0`, L1404). -/
theorem nablaFracSum_const_one_of_re_pos (L : NonuniformLattice) (γ α a : ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + α + 1 + latticeAsym L)) :
    nablaFracSum L γ α (fun _ ↦ 1) a (a + n) =
      genPower L (γ + α - 1) (a + n) a α / latticeGamma L (α + 1) :=
  nablaFracSum_const_one L γ α a n (latticeNonPole_of_re_pos L hα) hu huα

/-- Discrete Taylor Theorem on non-uniform lattices (Theorem `\ref{taylork}`, eq. `\ref{taylor}`,
L1432–1525):
`∇_γ^{-k} ∇_γ^k f(a + n) = f(a + n) - ∑_{j=0}^{k-1} (∇_{γ+k-j}^j f(a) / [j]_L!) *
[x_{γ+k-1}(a + n) - x_{γ+k-1}(a)]^{(j)}`. -/
theorem nablaTaylor_nat (L : NonuniformLattice) (γ : ℂ) (k : ℕ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (hstep : ∀ m < k, ∀ r < n, bwdDiff (L.shift (γ + m)) (a + 1 + r) ≠ 0) :
    nablaFracSum L γ (k : ℂ) (L.iterNablaDiff γ k f) a (a + n) =
      f (a + n) -
        ∑ j ∈ Finset.range k,
          (L.iterNablaDiff (γ + k - j) j f a / latticeFactorial L j) *
            genPower L (γ + k - 1) (a + n) a (j : ℂ) := by
  induction k generalizing γ f n with
  | zero =>
      simp
  | succ k ih =>
      have hcomp := congrFun (nablaFracSum_comp_nat L γ k 1
        (L.iterNablaDiff γ (k + 1) f) a) (a + n)
      rw [Nat.cast_one, nablaFracSum_one] at hcomp
      rw [← hcomp]
      have hg : L.iterNablaDiff γ (k + 1) f =
          L.iterNablaDiff γ k (L.nablaDiff (γ + k) f) :=
        funext fun w ↦ L.iterNablaDiff_succ_right γ k f w
      rw [hg]
      let h : ℂ → ℂ := L.nablaDiff (γ + k) f
      have hcongr :
          nablaInt L (γ + k) (nablaFracSum L γ (k : ℂ) (L.iterNablaDiff γ k h) a) a (a + n) =
          nablaInt L (γ + k)
            (fun w ↦ h w - ∑ j ∈ Finset.range k,
              (L.iterNablaDiff (γ + k - j) j h a / latticeFactorial L j) *
                genPower L (γ + k - 1) w a (j : ℂ)) a (a + n) := by
        refine nablaInt_congr L (γ + k) fun r hr ↦ ?_
        have hw : a + 1 + (r : ℂ) = a + ((r + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [hw]
        exact ih γ h (n := r + 1) fun m hm s hs ↦ hstep m (by omega) s (by omega)
      rw [hcongr, nablaInt_sub,
        nablaInt_nablaDiff L (γ + k) f a n (hstep k (Nat.lt_succ_self k))]
      have hint_sum :
          nablaInt L (γ + k)
            (fun w ↦ ∑ j ∈ Finset.range k,
              (L.iterNablaDiff (γ + k - j) j h a / latticeFactorial L j) *
                genPower L (γ + k - 1) w a (j : ℂ)) a (a + n) =
          ∑ j ∈ Finset.range k,
            (L.iterNablaDiff (γ + ((k + 1 : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ)) (j + 1) f a /
                latticeFactorial L (j + 1)) *
              genPower L (γ + ((k + 1 : ℕ) : ℂ) - 1) (a + n) a ((j + 1 : ℕ) : ℂ) := by
        rw [nablaInt_add_nat]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hcoeff : L.iterNablaDiff (γ + k - j) j h a =
            L.iterNablaDiff (γ + ((k + 1 : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ)) (j + 1) f a := by
          dsimp [h]
          have hsr := L.iterNablaDiff_succ_right (γ + k - j) j f a
          rw [sub_add_cancel] at hsr
          have hsh : γ + (k : ℂ) - (j : ℂ) =
              γ + ((k + 1 : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ) := by push_cast; ring
          rw [← hsr, hsh]
          rfl
        have hpow_int :
            (∑ r ∈ Finset.range n,
              (L.iterNablaDiff (γ + k - j) j h a / latticeFactorial L j) *
                genPower L (γ + k - 1) (a + 1 + r) a (j : ℂ) *
                bwdDiff (L.shift (γ + k)) (a + 1 + r)) =
            L.iterNablaDiff (γ + k - j) j h a *
              nablaInt L (γ + k) (nablaFracSum L (γ + k - j) (j : ℂ) (fun _ ↦ 1) a) a (a + n) := by
          rw [nablaInt_add_nat, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hr1 : a + 1 + (r : ℂ) = a + ((r + 1 : ℕ) : ℂ) := by push_cast; ring
          rw [hr1, nablaFracSum_natCast_const_one, latticeGamma_natCast_add_one,
            show γ + (k : ℂ) - (j : ℂ) + (j : ℂ) - 1 = γ + (k : ℂ) - 1 by ring]
          ring
        have hc_one := congrFun (nablaFracSum_comp_nat L (γ + k - j) j 1 (fun _ ↦ 1) a) (a + n)
        rw [Nat.cast_one, nablaFracSum_one, sub_add_cancel] at hc_one
        rw [hpow_int, hc_one, nablaFracSum_natCast_const_one, latticeGamma_natCast_add_one,
          hcoeff, show γ + (k : ℂ) - (j : ℂ) + ((j + 1 : ℕ) : ℂ) - 1 =
            γ + ((k + 1 : ℕ) : ℂ) - 1 by push_cast; ring]
        ring
      rw [hint_sum, Finset.sum_range_succ']
      simp only [Nat.cast_zero, sub_zero, NonuniformLattice.iterNablaDiff_zero,
        latticeFactorial_zero, div_one, genPower_zero, mul_one]
      ring

/-- Iterated-sum formulation of Theorem `\ref{taylork}` using `iterNablaSum`. -/
theorem iterNablaSum_iterNablaDiff (L : NonuniformLattice) (γ : ℂ) (k : ℕ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (hstep : ∀ m < k, ∀ r < n, bwdDiff (L.shift (γ + m)) (a + 1 + r) ≠ 0) :
    iterNablaSum L γ k (L.iterNablaDiff γ k f) a (a + n) =
      f (a + n) -
        ∑ j ∈ Finset.range k,
          (L.iterNablaDiff (γ + k - j) j f a / latticeFactorial L j) *
            genPower L (γ + k - 1) (a + n) a (j : ℂ) := by
  rw [iterNablaSum_eq_nablaFracSum]
  exact nablaTaylor_nat L γ k f a n hstep

end TaylorAndPowerSum

/-! ## Section 6: Semigroup Commutativity, Left Inverses, and Composition Laws -/

section SemigroupAndComposition

/-- Semigroup and commutativity law for fractional nabla sums (Proposition `\ref{banqun}`,
eq. `\ref{Pro1}`, L1527–1576): for `0 < α.re` and `0 < β.re`,
`∇_{γ+α}^{-β} ∇_γ^{-α} f = ∇_{γ+β}^{-α} ∇_γ^{-β} f = ∇_γ^{-(α+β)} f`. -/
theorem nablaFracSum_semigroup_comm (L : NonuniformLattice) (γ α β : ℂ) (f : ℂ → ℂ) (a z : ℂ)
    (hα : 0 < α.re) (hβ : 0 < β.re)
    (hu : latticeNonPole L (2 * a + γ + 2 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + α + 1 + latticeAsym L))
    (huβ : latticeNonPole L (2 * a + γ + β + 1 + latticeAsym L))
    (huαβ : latticeNonPole L (2 * a + γ + α + β + 1 + latticeAsym L)) :
    nablaFracSum L (γ + α) β (nablaFracSum L γ α f a) a z =
        nablaFracSum L γ (α + β) f a z ∧
      nablaFracSum L (γ + β) α (nablaFracSum L γ β f a) a z =
        nablaFracSum L γ (α + β) f a z := by
  have hpα := latticeNonPole_of_re_pos L hα
  have hpβ := latticeNonPole_of_re_pos L hβ
  have hpαβ := latticeNonPole_of_re_pos L (s := α + β) (by rw [Complex.add_re]; linarith)
  have h1 := congrFun (nablaFracSum_comp_eq L γ α β f a
    (Or.inr (Or.inr ⟨hpα, hpβ, hpαβ, hu, huα, huαβ⟩))) z
  have h2 := congrFun (nablaFracSum_comp_eq L γ β α f a
    (Or.inr (Or.inr ⟨hpβ, hpα, by rwa [add_comm], hu, huβ,
      by convert huαβ using 1; ring⟩))) z
  rw [add_comm β α] at h2
  exact ⟨h1, h2⟩

/-- Riemann–Liouville left-inverse identity (Proposition `\ref{basic}`, L1578–1603):
`∇_γ^α ∇_γ^{-α} f(z) = f(z)` for `0 < α.re` on `{a + 1, a + 2, ...}`. -/
theorem nablaRLDiff_nablaFracSum (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hα_pole : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L ((nablaCeilOrder α : ℂ) - α))
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + α + 1 + latticeAsym L)) :
    nablaRLDiff L γ α (nablaFracSum L γ α f a) a (a + (n + 1 : ℕ)) =
      f (a + (n + 1 : ℕ)) := by
  have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  exact abel_solution1 L γ α (nablaFracSum L γ α f a) f a n hα hα_pole hu huα
    (fun _ _ ↦ rfl)
    (Or.inr (Or.inr fun j _ ↦ nablaFracSum_sub_nat_eq_zero L γ hα0 f a j))

/-- Real-order specialization of Proposition `\ref{basic}` (`0 < α`). -/
theorem nablaRLDiff_nablaFracSum_ofReal (L : NonuniformLattice) (γ : ℂ) {α : ℝ}
    (hα : 0 < α) (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + α + 1 + latticeAsym L)) :
    nablaRLDiff L γ (α : ℂ) (nablaFracSum L γ (α : ℂ) f a) a (a + (n + 1 : ℕ)) =
      f (a + (n + 1 : ℕ)) := by
  have hre : 0 < (α : ℂ).re := by simpa using hα
  have hpole : (α : ℂ) = (nablaCeilOrder (α : ℂ) : ℂ) ∨
      latticeNonPole L ((nablaCeilOrder (α : ℂ) : ℂ) - (α : ℂ)) := by
    by_cases heq : (α : ℂ) = (nablaCeilOrder (α : ℂ) : ℂ)
    · exact Or.inl heq
    · refine Or.inr (latticeNonPole_of_re_pos L ?_)
      have hhi := (nablaCeilOrder_spec hre).2
      have hne : α ≠ (nablaCeilOrder (α : ℂ) : ℝ) := fun h ↦ heq (by exact_mod_cast h)
      have hlt : α < (nablaCeilOrder (α : ℂ) : ℝ) := lt_of_le_of_ne hhi hne
      simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
      linarith
  exact nablaRLDiff_nablaFracSum L γ (α : ℂ) f a n hre hpole hu huα

/-- Proposition `\ref{lem26}` (`\label{pro2}`, L1605–1679): unified composition law for
`∇_γ^m ∇_{γ+m-α}^{-α} f(z)` for `m ≥ 1` and `α > 0`, yielding `∇_{γ+m-α}^{m-α} f(z)` when
`m - α < 0` and `∇_γ^{m-α} f(z)` when `m - α ≥ 0` (under the boundary condition when
`m - α ∈ ℕ⁺`). -/
theorem nablaOp_iterNablaDiff_nablaFracSum (L : NonuniformLattice) (γ : ℂ)
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + m - α + 2 + latticeAsym L))
    (hbdy : (∀ k : ℕ, ((m : ℂ) - (α : ℂ)) ≠ ((k + 1 : ℕ) : ℂ)) ∨
      nablaCeilOrder ((m : ℂ) - (α : ℂ)) ≤ n ∨
      ∀ j < nablaCeilOrder ((m : ℂ) - (α : ℂ)) - n, f (a - j) = 0) :
    let z := a + (n + 1 : ℕ)
    L.iterNablaDiff γ m (nablaFracSum L (γ + m - α) (α : ℂ) f a) z =
      if (m : ℝ) - α < 0 then
        nablaOp L (γ + m - α) ((m : ℂ) - α) f a z
      else
        nablaOp L γ ((m : ℂ) - α) f a z := by
  intro z
  have hstep_m : ∀ k < m, ∀ r ≤ n, bwdDiff (L.shift (γ + k)) (a + (r + 1 : ℕ)) ≠ 0 := by
    intro k _ r _
    rw [bwdDiff_shift_ne_zero_iff_latticeNum,
      show 2 * (a + ((r + 1 : ℕ) : ℂ)) + (γ + (k : ℂ)) - 1 + latticeAsym L =
        (2 * a + γ + 1 + latticeAsym L) + ((2 * r + k : ℕ) : ℂ) by push_cast; ring]
    exact hu (2 * r + k)
  split_ifs with hlt
  · have hδ : 0 < α - (m : ℝ) := by linarith
    have hcomp := nablaFracSum_comp_eq L (γ + m - α) ((α : ℂ) - m) (m : ℂ) f a
      (Or.inr (Or.inr ⟨latticeNonPole_of_re_pos L (by simp; linarith),
        by rw [show (m : ℂ) = ((m - 1 + 1 : ℕ) : ℂ) by congr 1; omega]
           exact latticeNonPole_natCast_succ L (m - 1),
        by rw [show (α : ℂ) - m + m = (α : ℂ) by ring]
           exact latticeNonPole_of_re_pos L (by simpa using hα),
        by convert huα using 1; ring,
        by convert hu using 1; ring,
        by convert hu.shift_nat m using 1; ring⟩))
    rw [show γ + (m : ℂ) - α + ((α : ℂ) - m) = γ by ring,
      show (α : ℂ) - m + m = (α : ℂ) by ring] at hcomp
    rw [← hcomp, iterNablaDiff_nablaFracSum_nat L γ m _ a n hstep_m,
      nablaOp_of_re_nonpos L (γ + m - α) (by simp; linarith),
      show -((m : ℂ) - (α : ℂ)) = (α : ℂ) - m by ring]
  · have hge : 0 ≤ (m : ℝ) - α := not_lt.mp hlt
    rcases eq_or_lt_of_le hge with heq0 | hpos
    · have hαm : (α : ℂ) = (m : ℂ) := by exact_mod_cast (by linarith : α = (m : ℝ))
      rw [hαm, add_sub_cancel_right, sub_self, nablaOp_zero]
      exact iterNablaDiff_nablaFracSum_nat L γ m f a n hstep_m
    · set β : ℂ := (m : ℂ) - (α : ℂ)
      have hβ_re : 0 < β.re := by simp [β]; linarith
      set r := nablaCeilOrder β
      have hr_le_m : r ≤ m := by
        have hlo := (nablaCeilOrder_spec hβ_re).1
        have hrm : (r : ℝ) - 1 < (m : ℝ) := by
          have : β.re < (m : ℝ) := by simp [β]; linarith
          linarith
        have hrm' : (r : ℤ) - 1 < (m : ℤ) := by exact_mod_cast hrm
        omega
      set k := m - r
      have hm_eq : m = r + k := by omega
      rw [nablaOp_of_re_pos L γ hβ_re, nablaRLDiff_def, show nablaCeilOrder β = r by rfl,
        hm_eq, iterNablaDiff_add_order]
      have hα_split : (α : ℂ) = ((r : ℂ) - β) + (k : ℂ) := by
        dsimp [β, k]; rw [Nat.cast_sub hr_le_m]; ring
      have hsh_γβ : γ + ((r + k : ℕ) : ℂ) - (α : ℂ) = γ + β := by
        rw [← hm_eq]; dsimp [β]; ring
      rw [hsh_γβ]
      let H : ℂ → ℂ := nablaFracSum L (γ + β) ((r : ℂ) - β) f a
      have hcomp_inner :
          nablaFracSum L (γ + β) (α : ℂ) f a =
            nablaFracSum L (γ + r) (k : ℂ) H a := by
        by_cases hk0 : k = 0
        · rw [hk0] at hα_split ⊢
          simp only [Nat.cast_zero, add_zero] at hα_split
          rw [hα_split, Nat.cast_zero]
          funext w
          exact (nablaFracSum_zero L (γ + r) H a w).symm
        · by_cases hrb0 : (r : ℂ) - β = 0
          · have hβr : β = (r : ℂ) := (sub_eq_zero.mp hrb0).symm
            funext w
            dsimp [H]
            rw [hα_split, hrb0, zero_add, hβr]
            congr 1; funext u; exact (nablaFracSum_zero L (γ + r) f a u).symm
          · have hrb_re : 0 < ((r : ℂ) - β).re := by
              have hhi := (nablaCeilOrder_spec hβ_re).2
              have hne : β.re ≠ (r : ℝ) := fun h ↦ hrb0 (by
                apply Complex.ext
                · simp [h]
                · simp [β])
              have hlt' : β.re < (r : ℝ) := lt_of_le_of_ne hhi hne
              simp; linarith
            have hc := nablaFracSum_comp_eq L (γ + β) ((r : ℂ) - β) (k : ℂ) f a
              (Or.inr (Or.inr ⟨latticeNonPole_of_re_pos L hrb_re,
                by rw [show (k : ℂ) = ((k - 1 + 1 : ℕ) : ℂ) by congr 1; omega]
                   exact latticeNonPole_natCast_succ L (k - 1),
                by rw [← hα_split]; exact latticeNonPole_of_re_pos L (by simpa using hα),
                by convert huα using 1; dsimp [β]; ring,
                by convert hu.shift_nat r using 1; ring,
                by convert hu.shift_nat (r + k) using 1; push_cast; ring⟩))
            rw [show γ + β + ((r : ℂ) - β) = γ + r by ring, ← hα_split] at hc
            exact hc.symm
      rw [hcomp_inner]
      refine iterNablaDiff_congr L γ r fun j hj ↦ ?_
      by_cases hjn : j ≤ n
      · have hz_eq : z - (j : ℂ) = a + ((n - j + 1 : ℕ) : ℂ) := by
          dsimp [z]; push_cast; rw [Nat.cast_sub hjn]; ring
        rw [hz_eq]
        exact iterNablaDiff_nablaFracSum_nat L (γ + r) k H a (n - j) fun s hs q hq ↦ by
          have hst := hstep_m (r + s) (by omega) q (by omega)
          simpa [Nat.cast_add, add_assoc] using hst
      · have hz_eq : z - (j : ℂ) = a - ((j - (n + 1) : ℕ) : ℂ) := by
          dsimp [z]; push_cast; rw [Nat.cast_sub (by omega : n + 1 ≤ j)]; push_cast; ring
        rw [hz_eq]
        by_cases hk0 : k = 0
        · rw [hk0]
          simp only [Nat.cast_zero, NonuniformLattice.iterNablaDiff_zero, nablaFracSum_zero]
          rfl
        · have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
          have hlhs0 : L.iterNablaDiff (γ + r) k (nablaFracSum L (γ + r) (k : ℂ) H a)
              (a - ((j - (n + 1) : ℕ) : ℂ)) = 0 := by
            refine iterNablaDiff_eq_zero_of_sub_zero L (γ + r) k fun s _ ↦ ?_
            rw [show a - ((j - (n + 1) : ℕ) : ℂ) - (s : ℂ) =
              a - ((j - (n + 1) + s : ℕ) : ℂ) by push_cast; ring]
            exact nablaFracSum_sub_nat_eq_zero L (γ + r) hk_ne H a _
          rw [hlhs0]
          by_cases hrb0 : (r : ℂ) - β = 0
          · have hβr : β = (r : ℂ) := (sub_eq_zero.mp hrb0).symm
            have hr_pos : 1 ≤ r := nablaCeilOrder_pos hβ_re
            rw [hrb0, nablaFracSum_zero]
            rcases hbdy with hnotnat | hrn | hf0
            · exfalso
              exact hnotnat (r - 1) (by
                rw [hβr, show (r : ℂ) = ((r - 1 + 1 : ℕ) : ℂ) by congr 1; omega])
            · omega
            · exact (hf0 (j - (n + 1)) (by omega)).symm
          · exact (nablaFracSum_sub_nat_eq_zero L (γ + β) hrb0 f a _).symm

/-- Proposition `\ref{lem27}` (L1681–1721): unified composition law for
`∇_γ^β ∇_{γ+β-α}^{-α} f(z)` for `α > 0, β > 0`. -/
theorem nablaOp_nablaRLDiff_nablaFracSum (L : NonuniformLattice) (γ : ℂ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huβ : latticeNonPole L (2 * a + γ + β + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + β - α + 2 + latticeAsym L))
    (hbdy : (∀ k : ℕ, ((β : ℂ) - (α : ℂ)) ≠ ((k + 1 : ℕ) : ℂ)) ∨
      nablaCeilOrder ((β : ℂ) - (α : ℂ)) ≤ n ∨
      ∀ j < nablaCeilOrder ((β : ℂ) - (α : ℂ)) - n, f (a - j) = 0) :
    let z := a + (n + 1 : ℕ)
    nablaRLDiff L γ (β : ℂ) (nablaFracSum L (γ + β - α) (α : ℂ) f a) a z =
      if β - α < 0 then
        nablaOp L (γ + β - α) ((β : ℂ) - α) f a z
      else
        nablaOp L γ ((β : ℂ) - α) f a z := by
  intro z
  have hβ_re : 0 < (β : ℂ).re := by simpa using hβ
  set m := nablaCeilOrder (β : ℂ)
  have hm_pos : 1 ≤ m := nablaCeilOrder_pos hβ_re
  have hmb_nonneg : 0 ≤ (m : ℝ) - β := by
    have := (nablaCeilOrder_spec hβ_re).2
    simp at this
    linarith
  set α' : ℝ := (m : ℝ) - β + α
  have hα'_pos : 0 < α' := by dsimp [α']; linarith
  rw [nablaRLDiff_def, show nablaCeilOrder (β : ℂ) = m by rfl]
  have hinner :
      nablaFracSum L (γ + β) ((m : ℂ) - β) (nablaFracSum L (γ + β - α) (α : ℂ) f a) a =
        nablaFracSum L (γ + m - α') (α' : ℂ) f a := by
    have hsh1 : γ + (m : ℂ) - (α' : ℂ) = γ + β - α := by dsimp [α']; push_cast; ring
    have hexp1 : ((m : ℂ) - β) + (α : ℂ) = (α' : ℂ) := by dsimp [α']; push_cast; ring
    rw [hsh1]
    rcases eq_or_lt_of_le hmb_nonneg with heq0 | hmb_pos
    · have hmbc : (m : ℂ) - β = 0 := by exact_mod_cast heq0.symm
      rw [hmbc, zero_add] at hexp1
      rw [hmbc, ← hexp1]
      funext w
      exact nablaFracSum_zero L (γ + β) _ a w
    · have hc := nablaFracSum_comp_eq L (γ + β - α) (α : ℂ) ((m : ℂ) - β) f a
        (Or.inr (Or.inr ⟨latticeNonPole_of_re_pos L (by simpa using hα),
          latticeNonPole_of_re_pos L (by simp; linarith),
          by rw [add_comm, hexp1]; exact latticeNonPole_of_re_pos L (by simpa using hα'_pos),
          by convert huα using 1; ring,
          by convert huβ using 1; ring,
          by convert hu.shift_nat m using 1; ring⟩))
      rw [show γ + β - α + α = γ + β by ring, add_comm (α : ℂ), hexp1] at hc
      exact hc
  rw [hinner]
  have h26 := nablaOp_iterNablaDiff_nablaFracSum L γ hm_pos hα'_pos f a n hu
    (by convert huα using 1; dsimp [α']; push_cast; ring)
    (by simpa [show (m : ℂ) - (α' : ℂ) = (β : ℂ) - (α : ℂ) by dsimp [α']; push_cast; ring]
      using hbdy)
  dsimp only at h26
  have hdiff_r : (m : ℝ) - α' = β - α := by dsimp [α']; ring
  have hdiff_c : (m : ℂ) - (α' : ℂ) = (β : ℂ) - (α : ℂ) := by dsimp [α']; push_cast; ring
  have hsh_c : γ + (m : ℂ) - (α' : ℂ) = γ + (β : ℂ) - (α : ℂ) := by dsimp [α']; push_cast; ring
  rw [h26, hdiff_r, hdiff_c, hsh_c]

end SemigroupAndComposition

/-! ## Section 6: Fractional Taylor Formulas and Caputo Relations -/

section FractionalTaylor

/-- Riemann–Liouville Fractional Taylor Formula (Proposition `\ref{ftaylor1}`, L1723–1772):
for `α > 0` and `k = nablaCeilOrder α`,
`∇_γ^{-α} ∇_γ^α f(z) = f(z) - ∑_{j=0}^{k-1} ∇_{γ+k-j}^{j-k+α} f(a) *
[x_{γ+α-1}(z) - x_{γ+α-1}(a)]^{(α-k+j)} / [Γ(α - k + j + 1)]_L`. -/
theorem nablaFracTaylor_rl (L : NonuniformLattice) (γ : ℂ) {α : ℝ} (hα : 0 < α)
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + α - (nablaCeilOrder (α : ℂ) : ℂ) + 2 + latticeAsym L)) :
    let k := nablaCeilOrder (α : ℂ)
    let z := a + (n + 1 : ℕ)
    nablaFracSum L γ (α : ℂ) (nablaRLDiff L γ (α : ℂ) f a) a z =
      f z -
        ∑ j ∈ Finset.range k,
          nablaOp L (γ + k - j) ((j : ℂ) - k + α) f a a *
            genPower L (γ + α - 1) z a ((α : ℂ) - k + j) /
            latticeGamma L ((α : ℂ) - k + j + 1) := by
  intro k z
  have hα_re : 0 < (α : ℂ).re := by simpa using hα
  have hk_spec := nablaCeilOrder_spec hα_re
  have hstep_k : ∀ m < k, ∀ r < n + 1, bwdDiff (L.shift (γ + m)) (a + 1 + r) ≠ 0 := by
    intro m _ r _
    rw [bwdDiff_shift_ne_zero_iff_latticeNum,
      show 2 * (a + 1 + (r : ℂ)) + (γ + (m : ℂ)) - 1 + latticeAsym L =
        (2 * a + γ + 1 + latticeAsym L) + ((2 * r + m : ℕ) : ℂ) by push_cast; ring]
    exact hu (2 * r + m)
  rcases eq_or_lt_of_le hk_spec.2 with heq_k | hlt_k
  · have hαk : (α : ℂ) = (k : ℂ) := by exact_mod_cast heq_k
    have hrl_nat : nablaRLDiff L γ (k : ℂ) f a = L.iterNablaDiff γ k f :=
      funext fun w ↦ nablaRLDiff_natCast L γ k f a w
    dsimp only [z]
    rw [hαk, hrl_nat, nablaTaylor_nat L γ k f a (n + 1) hstep_k]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq : (j : ℂ) - (k : ℂ) + (k : ℂ) = (j : ℂ) := by ring
    have hj_eq2 : (k : ℂ) - (k : ℂ) + (j : ℂ) = (j : ℂ) := by ring
    rw [hj_eq, hj_eq2, nablaOp_natCast,
      show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring,
      latticeGamma_natCast_add_one, mul_div_right_comm]
  · have hk_pos : 1 ≤ k := nablaCeilOrder_pos hα_re
    have hlt_k' : α < (k : ℝ) := by simpa [k] using hlt_k
    set δ : ℝ := (k : ℝ) - α
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_lt1 : δ < 1 := by
      have hlo : (k : ℝ) - 1 < α := by simpa [k] using hk_spec.1
      dsimp [δ]; linarith
    have hδ_ne0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    let H : ℂ → ℂ := nablaFracSum L (γ + α) (δ : ℂ) f a
    have hH_def : nablaFracSum L (γ + α) ((k : ℂ) - α) f a = H := by
      dsimp [H, δ]; push_cast; rfl
    have hH_sub : ∀ s : ℕ, H (a - s) = 0 :=
      fun s ↦ nablaFracSum_sub_nat_eq_zero L (γ + α) hδ_ne0 f a s
    have hH_taylor : ∀ w_idx : ℕ, w_idx ≤ n + 1 →
        nablaFracSum L γ (k : ℂ) (L.iterNablaDiff γ k H) a (a + w_idx) = H (a + w_idx) := by
      intro w_idx hw
      have ht := nablaTaylor_nat L γ k H a w_idx fun m hm r hr ↦ hstep_k m hm r (by omega)
      have hsum0 :
          (∑ j ∈ Finset.range k,
            (L.iterNablaDiff (γ + k - j) j H a / latticeFactorial L j) *
              genPower L (γ + k - 1) (a + w_idx) a (j : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj0 : L.iterNablaDiff (γ + k - j) j H a = 0 :=
          iterNablaDiff_eq_zero_of_sub_zero L (γ + k - j) j fun s _ ↦ hH_sub s
        rw [hj0, zero_div, zero_mul]
      rw [ht, hsum0, sub_zero]
    let g : ℂ → ℂ := nablaRLDiff L γ (α : ℂ) f a
    have hg_eq : g = L.iterNablaDiff γ k H := by
      funext w
      rw [show g w = nablaRLDiff L γ (α : ℂ) f a w by rfl, nablaRLDiff_def,
        show nablaCeilOrder (α : ℂ) = k by rfl, hH_def]
    have h27 := nablaOp_nablaRLDiff_nablaFracSum L (γ + α) (α := (k : ℝ)) (β := δ)
      (by exact_mod_cast hk_pos) hδ_pos g a n
      (by convert huα.shift_nat (k - 1) using 1
          rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring)
      (by convert hu.shift_nat k using 1; dsimp [δ]; push_cast; ring)
      (by convert hu.shift_nat 1 using 1; dsimp [δ]; push_cast; ring)
      (Or.inl fun r hr ↦ by
        have hre := congrArg Complex.re hr
        simp [δ] at hre
        linarith [Nat.cast_nonneg (α := ℝ) r])
    dsimp only at h27
    have hneg_cond : δ - (k : ℝ) < 0 := by dsimp [δ]; linarith
    rw [ite_eq_left hneg_cond,
      show (((k : ℝ) : ℂ)) = (k : ℂ) by push_cast; rfl,
      show γ + (α : ℂ) + (δ : ℂ) - (k : ℂ) = γ by dsimp [δ]; push_cast; ring,
      show (δ : ℂ) - (k : ℂ) = -(α : ℂ) by dsimp [δ]; push_cast; ring,
      nablaOp_neg_of_re_nonneg L γ hα.le] at h27
    change nablaFracSum L γ (α : ℂ) g a (a + (n + 1 : ℕ)) = _
    rw [← h27]
    have hceil_δ : nablaCeilOrder (δ : ℂ) = 1 :=
      (nablaCeilOrder_eq_iff (le_refl 1)).mpr ⟨by simp; linarith, by simp; linarith⟩
    have hcongr_rl :
        nablaRLDiff L (γ + α) (δ : ℂ) (nablaFracSum L γ (k : ℂ) g a) a z =
          nablaRLDiff L (γ + α) (δ : ℂ) H a z := by
      rw [nablaRLDiff_def, nablaRLDiff_def, hceil_δ]
      simp only [Nat.cast_one]
      refine iterNablaDiff_congr L (γ + α) 1 fun j hj ↦ ?_
      have h1δ_ne : (1 : ℂ) - (δ : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
        linarith
      by_cases hjn : j ≤ n
      · have hz_eq : z - (j : ℂ) = a + ((n - j + 1 : ℕ) : ℂ) := by
          dsimp [z]; push_cast; rw [Nat.cast_sub hjn]; ring
        rw [hz_eq]
        refine nablaFracSum_congr_of_ne_zero L (γ + α + δ) h1δ_ne fun r hr ↦ ?_
        have hw : a + 1 + (r : ℂ) = a + ((r + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [hw, hg_eq]
        exact hH_taylor (r + 1) (by omega)
      · have hz_eq : z - (j : ℂ) = a - ((j - (n + 1) : ℕ) : ℂ) := by
          dsimp [z]; push_cast; rw [Nat.cast_sub (by omega : n + 1 ≤ j)]; push_cast; ring
        rw [hz_eq, nablaFracSum_sub_nat_eq_zero L _ h1δ_ne,
          nablaFracSum_sub_nat_eq_zero L _ h1δ_ne]
    have hbasic_δ : nablaRLDiff L (γ + α) (δ : ℂ) H a z = f z :=
      nablaRLDiff_nablaFracSum_ofReal L (γ + α) hδ_pos f a n
        (by convert huα.shift_nat (k - 1) using 1
            rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring)
        (by convert hu.shift_nat k using 1; dsimp [δ]; push_cast; ring)
    change nablaRLDiff L (γ + α) (δ : ℂ) (nablaFracSum L γ (k : ℂ) g a) a z = _
    rw [hcongr_rl, hbasic_δ]
    have hsum_zero :
        (∑ j ∈ Finset.range k,
          nablaOp L (γ + k - j) ((j : ℂ) - k + α) f a a *
            genPower L (γ + α - 1) z a ((α : ℂ) - k + j) /
            latticeGamma L ((α : ℂ) - k + j + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hop0 : nablaOp L (γ + k - j) ((j : ℂ) - k + α) f a a = 0 := by
        cases j with
        | zero =>
            rw [Nat.cast_zero, zero_sub, nablaOp_of_re_nonpos L _ (by simp; linarith),
              show -(-(k : ℂ) + (α : ℂ)) = (δ : ℂ) by dsimp [δ]; push_cast; ring]
            exact nablaFracSum_self L _ hδ_ne0 f a
        | succ m =>
            have hre_pos : 0 < (((m + 1 : ℕ) : ℂ) - k + α).re := by
              have hlo := hk_spec.1
              simp at hlo ⊢
              linarith [Nat.cast_nonneg (α := ℝ) m]
            have hceil_m : nablaCeilOrder (((m + 1 : ℕ) : ℂ) - k + α) = m + 1 := by
              refine (nablaCeilOrder_eq_iff (Nat.succ_pos m)).mpr ⟨?_, ?_⟩
              · have hlo := hk_spec.1; simp at hlo ⊢; linarith
              · simp at hlt_k ⊢; linarith
            have hrem_ne : ((m + 1 : ℕ) : ℂ) - (((m + 1 : ℕ) : ℂ) - k + α) ≠ 0 := by
              rw [show ((m + 1 : ℕ) : ℂ) - (((m + 1 : ℕ) : ℂ) - k + α) = (δ : ℂ) by
                dsimp [δ]; push_cast; ring]
              exact hδ_ne0
            rw [nablaOp_of_re_pos L _ hre_pos, nablaRLDiff_def, hceil_m]
            exact iterNablaDiff_eq_zero_of_sub_zero L _ (m + 1) fun s _ ↦
              nablaFracSum_sub_nat_eq_zero L _ hrem_ne f a s
      rw [hop0, zero_mul, zero_div]
    rw [hsum_zero, sub_zero]

/-- Caputo Fractional Taylor Formula (Theorem `\ref{ftaylor2}`, L1774–1799, repaired shift
`γ + α - 1`): for `0 < α.re` and `k = nablaCeilOrder α`,
`∇_γ^{-α} ({}^C ∇_γ^α f)(a + n) = f(a + n) - ∑_{j=0}^{k-1} (∇_{γ+α-j}^j f(a) / [Γ(j + 1)]_L) *
[x_{γ+α-1}(a + n) - x_{γ+α-1}(a)]^{(j)}`. -/
theorem nablaFracTaylor_caputo (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hα_pole : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L ((nablaCeilOrder α : ℂ) - α))
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + α - (nablaCeilOrder α : ℂ) + 1 + latticeAsym L)) :
    let k := nablaCeilOrder α
    nablaFracSum L γ α (nablaCaputoDiff L γ α f a) a (a + n) =
      f (a + n) -
        ∑ j ∈ Finset.range k,
          (L.iterNablaDiff (γ + α - j) j f a / latticeGamma L ((j + 1 : ℕ) : ℂ)) *
            genPower L (γ + α - 1) (a + n) a (j : ℂ) := by
  intro k
  have hk_pos : 1 ≤ k := nablaCeilOrder_pos hα
  have hstep : ∀ m < k, ∀ r < n, bwdDiff (L.shift (γ + α - k + m)) (a + 1 + r) ≠ 0 := by
    intro m hm r _
    rw [bwdDiff_shift_ne_zero_iff_latticeNum,
      show 2 * (a + 1 + (r : ℂ)) + (γ + α - (k : ℂ) + (m : ℂ)) - 1 + latticeAsym L =
        (2 * a + γ + α - (k : ℂ) + 1 + latticeAsym L) + ((2 * r + m : ℕ) : ℂ) by push_cast; ring]
    exact huα (2 * r + m)
  rw [show nablaCaputoDiff L γ α f a =
    nablaFracSum L (γ + α - k) ((k : ℂ) - α) (L.iterNablaDiff (γ + α - k) k f) a from
    funext fun w ↦ nablaCaputoDiff_def L γ α f a w]
  have hcomp :
      nablaFracSum L γ α
        (nablaFracSum L (γ + α - k) ((k : ℂ) - α) (L.iterNablaDiff (γ + α - k) k f) a) a =
      nablaFracSum L (γ + α - k) (k : ℂ) (L.iterNablaDiff (γ + α - k) k f) a := by
    have hc := nablaFracSum_comp_eq L (γ + α - k) ((k : ℂ) - α) α
      (L.iterNablaDiff (γ + α - k) k f) a (by
        rcases hα_pole with hαk | hpole
        · exact Or.inl (by have hk_eq : (k : ℂ) = α := hαk.symm; rw [hk_eq, sub_self])
        · refine Or.inr (Or.inr ⟨hpole, latticeNonPole_of_re_pos L hα, ?_, ?_, ?_, ?_⟩)
          · rw [sub_add_cancel, show (k : ℂ) = ((k - 1 + 1 : ℕ) : ℂ) by congr 1; omega]
            exact latticeNonPole_natCast_succ L (k - 1)
          · convert huα.shift_nat 1 using 1; dsimp [k]; push_cast; ring
          · convert hu using 1; dsimp [k]; ring
          · convert huα.shift_nat k using 1; dsimp [k]; ring)
    rwa [show γ + α - (k : ℂ) + ((k : ℂ) - α) = γ by ring, sub_add_cancel] at hc
  have hcomp_eval := congrFun hcomp (a + n)
  rw [hcomp_eval, nablaTaylor_nat L (γ + α - k) k f a n hstep]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show γ + α - (k : ℂ) + (k : ℂ) - (j : ℂ) = γ + α - (j : ℂ) by ring,
    show γ + α - (k : ℂ) + (k : ℂ) - 1 = γ + α - 1 by ring,
    latticeGamma_natCast_add_one]

/-- Relationship between Caputo and Riemann–Liouville fractional differences
(Proposition `\ref{pro20}`, L1804–1827, repaired shift `γ + α - 1`):
`{}^C ∇_γ^α f(z) = ∇_γ^α (w ↦ f(w) - ∑_{j=0}^{m-1} (∇_{γ+α-j}^j f(a) / [Γ(j + 1)]_L) *
[x_{γ+α-1}(w) - x_{γ+α-1}(a)]^{(j)})(z)`. -/
theorem nablaCaputoDiff_eq_nablaRLDiff_sub_taylor (L : NonuniformLattice) (γ α : ℂ)
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hα_pole : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L ((nablaCeilOrder α : ℂ) - α))
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (hu_all : α ≠ (nablaCeilOrder α : ℂ) ∨
      ∀ r < nablaCeilOrder α, ∀ s < nablaCeilOrder α,
        bwdDiff (L.shift (γ + r)) (a + (n + 1 : ℕ) - s) ≠ 0)
    (huα : latticeNonPole L (2 * a + γ + α - (nablaCeilOrder α : ℂ) + 1 + latticeAsym L)) :
    let m := nablaCeilOrder α
    let z := a + (n + 1 : ℕ)
    nablaCaputoDiff L γ α f a z =
      nablaRLDiff L γ α
        (fun w ↦ f w -
          ∑ j ∈ Finset.range m,
            (L.iterNablaDiff (γ + α - j) j f a / latticeGamma L ((j + 1 : ℕ) : ℂ)) *
              genPower L (γ + α - 1) w a (j : ℂ)) a z := by
  intro m z
  have hm_pos : 1 ≤ m := nablaCeilOrder_pos hα
  by_cases hαm : α = (m : ℂ)
  · rw [hαm, nablaCaputoDiff_natCast, nablaRLDiff_natCast, iterNablaDiff_sub,
      iterNablaDiff_finset_sum]
    have hstep_z := hu_all.resolve_left (not_not.mpr hαm)
    have hsum0 :
        (∑ j ∈ Finset.range m,
          L.iterNablaDiff γ m
            (fun w ↦ (L.iterNablaDiff (γ + m - j) j f a / latticeGamma L ((j + 1 : ℕ) : ℂ)) *
              genPower L (γ + m - 1) w a (j : ℂ)) z) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [iterNablaDiff_const_mul,
        iterNablaDiff_genPower_eq_zero_of_lt L γ a z (Finset.mem_range.mp hj) hstep_z,
        mul_zero]
    rw [hsum0, sub_zero]
  · have hpole : latticeNonPole L ((m : ℂ) - α) := hα_pole.resolve_left hαm
    have hsub_ne : (m : ℂ) - α ≠ 0 := fun h0 ↦ hαm (sub_eq_zero.mp h0).symm
    let R : ℂ → ℂ := fun w ↦ f w -
      ∑ j ∈ Finset.range m,
        (L.iterNablaDiff (γ + α - j) j f a / latticeGamma L ((j + 1 : ℕ) : ℂ)) *
          genPower L (γ + α - 1) w a (j : ℂ)
    have hR_eq : ∀ s : ℕ,
        R (a + s) = nablaFracSum L (γ + α - m) (m : ℂ) (L.iterNablaDiff (γ + α - m) m f) a
          (a + s) := by
      intro s
      have ht := nablaTaylor_nat L (γ + α - m) m f a s fun k _ r _ ↦ by
        rw [bwdDiff_shift_ne_zero_iff_latticeNum,
          show 2 * (a + 1 + (r : ℂ)) + (γ + α - (m : ℂ) + (k : ℂ)) - 1 + latticeAsym L =
            (2 * a + γ + α - (m : ℂ) + 1 + latticeAsym L) + ((2 * r + k : ℕ) : ℂ) by
            push_cast; ring]
        exact huα (2 * r + k)
      dsimp [R]
      rw [ht]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show γ + α - (m : ℂ) + (m : ℂ) - (j : ℂ) = γ + α - (j : ℂ) by ring,
        show γ + α - (m : ℂ) + (m : ℂ) - 1 = γ + α - 1 by ring,
        latticeGamma_natCast_add_one]
    let g_m : ℂ → ℂ := L.iterNablaDiff (γ + α - m) m f
    have hcomp1 := nablaFracSum_comp_eq L (γ + α - m) (m : ℂ) ((m : ℂ) - α) g_m a
      (Or.inr (Or.inr ⟨by
          rw [show (m : ℂ) = ((m - 1 + 1 : ℕ) : ℂ) by congr 1; omega]
          exact latticeNonPole_natCast_succ L (m - 1),
        hpole,
        by rw [show (m : ℂ) + ((m : ℂ) - α) = ((m : ℂ) - α) + m by ring]
           exact hpole.shift_nat m,
        by convert huα.shift_nat 1 using 1; push_cast; ring,
        by convert huα.shift_nat m using 1; ring,
        by convert hu.shift_nat m using 1; ring⟩))
    have hcomp2 := nablaFracSum_comp_eq L (γ + α - m) ((m : ℂ) - α) (m : ℂ) g_m a
      (Or.inr (Or.inr ⟨hpole,
        by rw [show (m : ℂ) = ((m - 1 + 1 : ℕ) : ℂ) by congr 1; omega]
           exact latticeNonPole_natCast_succ L (m - 1),
        by exact hpole.shift_nat m,
        by convert huα.shift_nat 1 using 1; push_cast; ring,
        by convert hu using 1; ring,
        by convert hu.shift_nat m using 1; ring⟩))
    rw [sub_add_cancel] at hcomp1
    rw [show γ + α - (m : ℂ) + ((m : ℂ) - α) = γ by ring,
      show ((m : ℂ) - α) + (m : ℂ) = (m : ℂ) + ((m : ℂ) - α) by ring] at hcomp2
    have hswap : nablaFracSum L (γ + α) ((m : ℂ) - α)
        (nablaFracSum L (γ + α - m) (m : ℂ) g_m a) a =
        nablaFracSum L γ (m : ℂ) (nablaCaputoDiff L γ α f a) a := by
      have hcap : nablaCaputoDiff L γ α f a = nablaFracSum L (γ + α - m) ((m : ℂ) - α) g_m a :=
        funext fun w ↦ nablaCaputoDiff_def L γ α f a w
      rw [hcap]
      exact hcomp1.trans hcomp2.symm
    change nablaCaputoDiff L γ α f a z = nablaRLDiff L γ α R a z
    rw [nablaRLDiff_def, show nablaCeilOrder α = m by rfl]
    have hcongr_iter :
        L.iterNablaDiff γ m (nablaFracSum L (γ + α) ((m : ℂ) - α) R a) z =
          L.iterNablaDiff γ m (nablaFracSum L γ (m : ℂ) (nablaCaputoDiff L γ α f a) a) z := by
      rw [← hswap]
      refine iterNablaDiff_congr L γ m fun j hj ↦ ?_
      by_cases hjn : j ≤ n
      · have hz_eq : z - (j : ℂ) = a + ((n - j + 1 : ℕ) : ℂ) := by
          dsimp [z]; push_cast; rw [Nat.cast_sub hjn]; ring
        rw [hz_eq]
        refine (nablaFracSum_congr_of_ne_zero L (γ + α) hsub_ne fun r _ ↦ ?_)
        rw [show a + 1 + (r : ℂ) = a + ((r + 1 : ℕ) : ℂ) by push_cast; ring]
        exact hR_eq (r + 1)
      · have hz_eq : z - (j : ℂ) = a - ((j - (n + 1) : ℕ) : ℂ) := by
          dsimp [z]; push_cast; rw [Nat.cast_sub (by omega : n + 1 ≤ j)]; push_cast; ring
        rw [hz_eq, nablaFracSum_sub_nat_eq_zero L _ hsub_ne,
          nablaFracSum_sub_nat_eq_zero L _ hsub_ne]
    rw [hcongr_iter, iterNablaDiff_nablaFracSum_nat L γ m (nablaCaputoDiff L γ α f a) a n
      fun k _ r _ ↦ by
        rw [bwdDiff_shift_ne_zero_iff_latticeNum,
          show 2 * (a + ((r + 1 : ℕ) : ℂ)) + (γ + (k : ℂ)) - 1 + latticeAsym L =
            (2 * a + γ + 1 + latticeAsym L) + ((2 * r + k : ℕ) : ℂ) by push_cast; ring]
        exact hu (2 * r + k)]

/-- Caputo left-inverse identity (Proposition `\ref{pro21}`, L1829–1860):
`{}^C ∇_γ^α (∇_γ^{-α} f)(z) = f(z)` for `0 < α.re` on `{a + 1, a + 2, ...}`. -/
theorem nablaCaputoDiff_nablaFracSum (L : NonuniformLattice) (γ α : ℂ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hnegα : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L (-α))
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + α - (nablaCeilOrder α : ℂ) + 1 + latticeAsym L)) :
    nablaCaputoDiff L γ α (nablaFracSum L γ α f a) a (a + (n + 1 : ℕ)) =
      f (a + (n + 1 : ℕ)) := by
  let g := nablaFracSum L γ α f a
  have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  have hα_pole : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L ((nablaCeilOrder α : ℂ) - α) := by
    rcases hnegα with hm | hp
    · exact Or.inl hm
    · refine Or.inr ?_
      convert hp.shift_nat (nablaCeilOrder α) using 1; ring
  have huα_hi : latticeNonPole L (2 * a + γ + α + 1 + latticeAsym L) := by
    convert huα.shift_nat (nablaCeilOrder α) using 1; ring
  have hrl := nablaRLDiff_nablaFracSum L γ α f a n hα hα_pole hu huα_hi
  have hdec := nablaRLDiff_eq_sum_add_caputo L γ α g a n hα hnegα hu huα
  dsimp only at hdec
  have hsum0 :
      (∑ k ∈ Finset.range (nablaCeilOrder α),
        L.iterNablaDiff (γ + α - k) k g a *
          genPower L (γ - 1) (a + (n + 1 : ℕ)) a (-α + k) /
          latticeGamma L (-α + k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : L.iterNablaDiff (γ + α - k) k g a = 0 :=
      iterNablaDiff_eq_zero_of_sub_zero L (γ + α - k) k fun s _ ↦
        nablaFracSum_sub_nat_eq_zero L γ hα0 f a s
    rw [hk0, zero_mul, zero_div]
  rw [hsum0, zero_add] at hdec
  exact hdec.symm.trans hrl

/-- Real-order specialization of Proposition `\ref{pro21}` (`0 < α`, `α ∉ ℕ` or `α ∈ ℕ⁺`). -/
theorem nablaCaputoDiff_nablaFracSum_ofReal (L : NonuniformLattice) (γ : ℂ) {α : ℝ}
    (hα : 0 < α) (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hnegα : (α : ℂ) = (nablaCeilOrder (α : ℂ) : ℂ) ∨ latticeNonPole L (-(α : ℂ)))
    (hu : latticeNonPole L (2 * a + γ + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + γ + α - (nablaCeilOrder (α : ℂ) : ℂ) + 1 + latticeAsym L)) :
    nablaCaputoDiff L γ (α : ℂ) (nablaFracSum L γ (α : ℂ) f a) a (a + (n + 1 : ℕ)) =
      f (a + (n + 1 : ℕ)) :=
  nablaCaputoDiff_nablaFracSum L γ (α : ℂ) f a n (by simpa using hα) hnegα hu huα

end FractionalTaylor

/-! ## Concrete non-vacuity witnesses on canonical lattices -/

section Witnesses

/-- Joint Section 6 witness on `standardQuadratic` (`x(s) = s²`, `γ = 1, α = 3/2, a = 1, n = 1`):
verifies both Riemann–Liouville and Caputo left-inverse and fractional Taylor identities. -/
theorem nablaTheory_witness_standardQuadratic (f : ℂ → ℂ) :
    let L := standardQuadratic
    let z := (1 : ℂ) + (1 + 1 : ℕ)
    nablaRLDiff L 1 (3 / 2 : ℂ) (nablaFracSum L 1 (3 / 2 : ℂ) f 1) 1 z = f z ∧
      nablaCaputoDiff L 1 (3 / 2 : ℂ) (nablaFracSum L 1 (3 / 2 : ℂ) f 1) 1 z = f z ∧
      nablaFracSum L 1 (3 / 2 : ℂ) (nablaRLDiff L 1 (3 / 2 : ℂ) f 1) 1 z = f z := by
  intro L z
  have hasym : latticeAsym L = 0 := by
    dsimp [L]; rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  have hceil : nablaCeilOrder ((3 / 2 : ℝ) : ℂ) = 2 :=
    (nablaCeilOrder_eq_iff (by omega)).mpr ⟨by norm_num, by norm_num⟩
  have hceil' : nablaCeilOrder (3 / 2 : ℂ) = 2 := by simpa using hceil
  have hu : latticeNonPole L (2 * 1 + 1 + 1 + latticeAsym L) :=
    latticeNonPole_of_re_pos L (by rw [hasym]; norm_num)
  have huα_hi : latticeNonPole L (2 * 1 + 1 + ((3 / 2 : ℝ) : ℂ) + 1 + latticeAsym L) :=
    latticeNonPole_of_re_pos L (by rw [hasym]; norm_num)
  have huα_lo : latticeNonPole L
      (2 * 1 + 1 + (3 / 2 : ℂ) - (nablaCeilOrder (3 / 2 : ℂ) : ℂ) + 1 + latticeAsym L) :=
    latticeNonPole_of_re_pos L (by rw [hceil', hasym]; norm_num)
  have huα_tay : latticeNonPole L
      (2 * 1 + 1 + ((3 / 2 : ℝ) : ℂ) -
        (nablaCeilOrder ((3 / 2 : ℝ) : ℂ) : ℂ) + 2 + latticeAsym L) :=
    latticeNonPole_of_re_pos L (by rw [hceil, hasym]; norm_num)
  have hnegα : latticeNonPole L (-(3 / 2 : ℂ)) := fun m hm ↦ by
    dsimp [L] at hm
    rw [standardQuadratic_def, latticeNum_quadratic] at hm
    have h2 : (2 : ℤ) * m = 3 := by
      exact_mod_cast (show (2 : ℝ) * m = 3 by
        have hre := congrArg Complex.re hm
        simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat, Complex.re_ofNat,
          Complex.natCast_re, Complex.zero_re] at hre
        linarith)
    omega
  refine ⟨?_, ?_, ?_⟩
  · simpa [z] using nablaRLDiff_nablaFracSum_ofReal L 1 (α := 3 / 2) (by norm_num) f 1 1 hu huα_hi
  · exact nablaCaputoDiff_nablaFracSum L 1 (3 / 2) f 1 1 (by norm_num) (Or.inr hnegα) hu huα_lo
  · have hft := nablaFracTaylor_rl L 1 (α := 3 / 2) (by norm_num) f 1 1 hu huα_tay
    dsimp only at hft
    have hsum0 :
        (∑ j ∈ Finset.range (nablaCeilOrder ((3 / 2 : ℝ) : ℂ)),
          nablaOp L (1 + (nablaCeilOrder ((3 / 2 : ℝ) : ℂ) : ℂ) - j)
            ((j : ℂ) - (nablaCeilOrder ((3 / 2 : ℝ) : ℂ) : ℂ) + ((3 / 2 : ℝ) : ℂ)) f 1 1 *
          genPower L (1 + ((3 / 2 : ℝ) : ℂ) - 1) (1 + (1 + 1 : ℕ)) 1
            (((3 / 2 : ℝ) : ℂ) - (nablaCeilOrder ((3 / 2 : ℝ) : ℂ) : ℂ) + j) /
          latticeGamma L
            (((3 / 2 : ℝ) : ℂ) - (nablaCeilOrder ((3 / 2 : ℝ) : ℂ) : ℂ) + j + 1)) = 0 := by
      rw [hceil, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : nablaOp L (1 + (2 : ℕ) - (0 : ℕ)) ((0 : ℕ) - (2 : ℕ) + ((3 / 2 : ℝ) : ℂ)) f 1 1 =
          0 := by
        rw [nablaOp_of_re_nonpos L _ (by norm_num)]
        exact nablaFracSum_self L _ (by norm_num) f 1
      have h1 : nablaOp L (1 + (2 : ℕ) - (1 : ℕ)) ((1 : ℕ) - (2 : ℕ) + ((3 / 2 : ℝ) : ℂ)) f 1 1 =
          0 := by
        rw [nablaOp_of_re_pos L _ (by norm_num), nablaRLDiff_def]
        have hc1 : nablaCeilOrder (((1 : ℕ) : ℂ) - (2 : ℕ) + ((3 / 2 : ℝ) : ℂ)) = 1 :=
          (nablaCeilOrder_eq_iff le_rfl).mpr ⟨by norm_num, by norm_num⟩
        rw [hc1]
        exact iterNablaDiff_eq_zero_of_sub_zero L _ 1 fun s _ ↦
          nablaFracSum_sub_nat_eq_zero L _ (by norm_num) f 1 s
      rw [h0, h1]
      simp
    rw [hsum0, sub_zero] at hft
    dsimp [z]
    push_cast at hft ⊢
    exact hft

end Witnesses

end Papers.arxiv_1910_05130
