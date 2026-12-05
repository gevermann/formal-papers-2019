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

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Natural-Order Euler Beta Identities and Polynomial Pochhammer Lifting

Natural-number telescoping Euler Beta identities and the polynomial-lifted cleared Pochhammer
identity on non-uniform lattices from Jinfa Cheng, *On the Definitions of Fractional Sum and
Difference on Non-uniform Lattices* (`arXiv:1910.05130v1`, Section 3).

## Main declarations

* `Papers.«arxiv-1910.05130».eulerBeta_nabla_shift_nat_cleared`,
  `Papers.«arxiv-1910.05130».eulerBeta_nabla_shift_nat`,
  `Papers.«arxiv-1910.05130».eulerBeta_nabla_nat`: Unconditional natural-number telescoping
  Euler Beta identities on non-uniform lattices.
* `Papers.«arxiv-1910.05130».eulerBetaPochLHS`,
  `Papers.«arxiv-1910.05130».eulerBetaPochRHS`,
  `Papers.«arxiv-1910.05130».eulerBetaPoch_eq`: Cleared Pochhammer Euler Beta identity across all
  complex parameters `(u, α, β) ∈ ℂ³`, proved via polynomial identity lifting from integer orders.

## Source correspondence

* `main.tex` (`arXiv:1910.05130v1`):
  - Section 3 Theorem (`\label{eulerbeta}`, L735–1033) & Lemmas (`\label{lem12}`, `\label{lem13}`):
    `eulerBeta_nabla_shift_nat_cleared`, `eulerBeta_nabla_shift_nat`, `eulerBeta_nabla_nat`,
    `eulerBetaPoch_eq`.

## Formalization notes

* None in the cleared natural-number and Pochhammer identities (which hold unconditionally for all
  complex parameters without pole exclusions; see `EulerBeta.lean` for the Gamma-ratio division
  guards required in the general complex-order Theorem `\ref{eulerbeta}`).
-/

public section

namespace Papers.arxiv_1910_05130

open Filter Finset

/-! ## Private generalized-power and backward-difference helpers -/

section Helpers

private lemma genPower_self_succ (L : NonuniformLattice) (ν a : ℂ) (k : ℕ) :
    genPower L ν a a ((k + 1 : ℕ) : ℂ) = 0 := by
  rw [genPower_natCast]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)

private lemma genPower_natCast_pochhammer (L : NonuniformLattice) (ν s z : ℂ) (n : ℕ) :
    genPower L ν s z (n : ℂ) =
      (latticeScale L) ^ n * latticePochhammer L (s - z) n *
        latticePochhammer L (s + z + ν - n + latticeAsym L + 1) n := by
  rw [genPower_natCast]
  have hterm : ∀ k ∈ Finset.range n,
      L.shift ν s - L.shift ν (z - k) =
        latticeScale L * latticeNum L (s - z + k) *
          latticeNum L (s + z + ν - n + latticeAsym L + 1 + ((n - 1 - k : ℕ) : ℂ)) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [latticeDiff_factor, show s - (z - k) = s - z + k by ring]
    congr 2
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, ← latticePochhammer_eq_prod]
  congr 1
  rw [latticePochhammer_eq_prod,
    ← Finset.prod_range_reflect
      (fun j ↦ latticeNum L (s + z + ν - n + latticeAsym L + 1 + j)) n]

private lemma bwdDiff_genPower_natCast_left (L : NonuniformLattice) (ν z s : ℂ) (m : ℕ) :
    bwdDiff (fun w ↦ genPower L (ν + 1) w z ((m + 1 : ℕ) : ℂ)) s =
      latticeNum L ((m + 1 : ℕ) : ℂ) *
        (genPower L ν s z (m : ℂ) * bwdDiff (L.shift (ν + 1)) s) := by
  have hm1 := genPower_natCast_shift_mul_left L (ν + 1) (s - 1) z m
  have hm2 := genPower_natCast_shift_mul_right L (ν + 1) s z m
  rw [add_sub_cancel_right, sub_add_cancel] at hm1
  rw [add_sub_cancel_right] at hm2
  have hdiff : bwdDiff (fun w ↦ genPower L (ν + 1) w z ((m + 1 : ℕ) : ℂ)) s =
      (L.shift (ν + 1 - m) (s + m) - L.shift (ν + 1 - m) (s - 1)) *
        genPower L ν s z (m : ℂ) := by
    rw [bwdDiff_def, ← hm1, ← hm2]
    ring
  have hfac : L.shift (ν + 1 - m) (s + m) - L.shift (ν + 1 - m) (s - 1) =
      latticeNum L ((m + 1 : ℕ) : ℂ) * bwdDiff (L.shift (ν + 1)) s := by
    rw [latticeDiff_factor, bwdDiff_shift_eq_latticeScale_mul]
    have hx1 : s + m - (s - 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    have hx2 : s + m + (s - 1) + (ν + 1 - m) + latticeAsym L =
        2 * s + (ν + 1) - 1 + latticeAsym L := by ring
    rw [hx1, hx2]
    ring
  rw [hdiff, hfac]
  ring

private lemma bwdDiff_genPower_natCast_right (L : NonuniformLattice) (ν z t : ℂ) (m : ℕ) :
    bwdDiff (fun w ↦ genPower L ν z w ((m + 1 : ℕ) : ℂ)) t =
      -latticeNum L ((m + 1 : ℕ) : ℂ) *
        (genPower L ν z (t - 1) (m : ℂ) * bwdDiff (L.shift (ν - m)) t) := by
  have hm1 := genPower_natCast_mul_left L ν z t m
  have hm2 := genPower_natCast_mul_right L ν z (t - 1) m
  have hdiff : bwdDiff (fun w ↦ genPower L ν z w ((m + 1 : ℕ) : ℂ)) t =
      (L.shift ν (t - 1 - m) - L.shift ν t) * genPower L ν z (t - 1) (m : ℂ) := by
    rw [bwdDiff_def, ← hm1, ← hm2]
    ring
  have hfac : L.shift ν (t - 1 - m) - L.shift ν t =
      -latticeNum L ((m + 1 : ℕ) : ℂ) * bwdDiff (L.shift (ν - m)) t := by
    rw [latticeDiff_factor, bwdDiff_shift_eq_latticeScale_mul]
    have hx1 : t - 1 - m - t = -((m + 1 : ℕ) : ℂ) := by push_cast; ring
    have hx2 : t - 1 - m + t + ν + latticeAsym L =
        2 * t + (ν - m) - 1 + latticeAsym L := by ring
    rw [hx1, hx2, latticeNum_neg]
    ring
  rw [hdiff, hfac]
  ring

end Helpers

/-! ## Unconditional natural-number telescoping Euler Beta identities -/

section NatEulerBeta

private lemma eulerBeta_nat_base (L : NonuniformLattice) (ν a : ℂ) (n m : ℕ) :
    nablaInt L (ν + 1)
        (fun t ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ)) a (a + n) *
      latticeNum L ((m + 1 : ℕ) : ℂ) =
      genPower L (ν + (m + 1 : ℕ)) (a + n) a ((m + 1 : ℕ) : ℂ) := by
  have htel :
      -latticeNum L ((m + 1 : ℕ) : ℂ) *
        nablaInt L (ν + 1)
          (fun t ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ)) a (a + n) =
        ∑ k ∈ Finset.range n,
          (genPower L (ν + (m + 1 : ℕ)) (a + n) (a + ((k + 1 : ℕ) : ℂ)) ((m + 1 : ℕ) : ℂ) -
            genPower L (ν + (m + 1 : ℕ)) (a + n) (a + (k : ℂ)) ((m + 1 : ℕ) : ℂ)) := by
    rw [nablaInt_add_nat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbwd := bwdDiff_genPower_natCast_right L (ν + (m + 1 : ℕ)) (a + n) (a + 1 + k) m
    rw [show ν + ((m + 1 : ℕ) : ℂ) - (m : ℂ) = ν + 1 by push_cast; ring] at hbwd
    have h1 : a + 1 + (k : ℂ) = a + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    have h2 : a + 1 + (k : ℂ) - 1 = a + (k : ℂ) := by ring
    rw [bwdDiff_def, h2, h1] at hbwd
    rw [h2, h1]
    exact hbwd.symm
  rw [Finset.sum_range_sub
    (fun k ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) (a + k) ((m + 1 : ℕ) : ℂ)) n,
    Nat.cast_zero, add_zero, genPower_self_succ, zero_sub] at htel
  linear_combination -htel

private lemma eulerBeta_nat_rec (L : NonuniformLattice) (ν a : ℂ) (n p m : ℕ) :
    latticeNum L ((p + m + 2 : ℕ) : ℂ) *
        nablaInt L (ν + 1)
          (fun t ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) *
            genPower L ν t a ((p + 1 : ℕ) : ℂ)) a (a + n) =
      latticeNum L ((p + 1 : ℕ) : ℂ) *
        (L.shift (ν + (m + 1 : ℕ)) (a + n) -
          L.shift (ν + (m + 1 : ℕ)) (a - (p : ℂ) - ((m + 1 : ℕ) : ℂ))) *
        nablaInt L (ν + 1)
          (fun t ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) *
            genPower L ν t a (p : ℂ)) a (a + n) := by
  let F : ℂ → ℂ := fun t ↦ genPower L (ν + 1) t a ((p + 1 : ℕ) : ℂ)
  let G : ℂ → ℂ := fun t ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) t ((m + 1 : ℕ) : ℂ)
  have hterm : ∀ k : ℕ,
      bwdDiff (fun t ↦ F t * G t) (a + 1 + k) =
        (latticeNum L ((p + 1 : ℕ) : ℂ) *
            (L.shift (ν + (m + 1 : ℕ)) (a + n) -
              L.shift (ν + (m + 1 : ℕ)) (a - (p : ℂ) - ((m + 1 : ℕ) : ℂ))) *
            (genPower L (ν + (m + 1 : ℕ)) (a + n) (a + 1 + k - 1) (m : ℂ) *
              genPower L ν (a + 1 + k) a (p : ℂ)) -
          latticeNum L ((p + m + 2 : ℕ) : ℂ) *
            (genPower L (ν + (m + 1 : ℕ)) (a + n) (a + 1 + k - 1) (m : ℂ) *
              genPower L ν (a + 1 + k) a ((p + 1 : ℕ) : ℂ))) *
          bwdDiff (L.shift (ν + 1)) (a + 1 + k) := by
    intro k
    set t : ℂ := a + 1 + k
    have hprod : bwdDiff (fun w ↦ F w * G w) t = G (t - 1) * bwdDiff F t + F t * bwdDiff G t := by
      simp only [bwdDiff_def]; ring
    have hF : bwdDiff F t =
        latticeNum L ((p + 1 : ℕ) : ℂ) *
          (genPower L ν t a (p : ℂ) * bwdDiff (L.shift (ν + 1)) t) :=
      bwdDiff_genPower_natCast_left L ν a t p
    have hG : bwdDiff G t =
        -latticeNum L ((m + 1 : ℕ) : ℂ) *
          (genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) *
            bwdDiff (L.shift (ν + 1)) t) := by
      have hb := bwdDiff_genPower_natCast_right L (ν + (m + 1 : ℕ)) (a + n) t m
      rwa [show ν + ((m + 1 : ℕ) : ℂ) - (m : ℂ) = ν + 1 by push_cast; ring] at hb
    have hG1 : G (t - 1) =
        genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) *
          (L.shift (ν + (m + 1 : ℕ)) (a + n) - L.shift (ν + (m + 1 : ℕ)) (t - 1 - m)) :=
      (genPower_natCast_mul_right L (ν + (m + 1 : ℕ)) (a + n) (t - 1) m).symm
    have hF0 : F t =
        (L.shift (ν + 1 - p) (t + p) - L.shift (ν + 1 - p) a) * genPower L ν t a (p : ℂ) := by
      have hf := (genPower_natCast_shift_mul_right L (ν + 1) t a p).symm
      rwa [add_sub_cancel_right] at hf
    have hmul_p : genPower L ν t a (p : ℂ) * (L.shift ν t - L.shift ν (a - p)) =
        genPower L ν t a ((p + 1 : ℕ) : ℂ) :=
      genPower_natCast_mul_right L ν t a p
    have hid := latticeNum_shift_id_euler L p (m + 1 : ℕ) (t + ν / 2) (a + n + ν / 2) (a + ν / 2)
    have hs1 : L.shift (m + 1 : ℕ) (a + n + ν / 2) = L.shift (ν + (m + 1 : ℕ)) (a + n) := by
      rw [L.shift_shift]; congr 1; ring
    have hs2 : L.shift (m + 1 : ℕ) (t + ν / 2 - ((m + 1 : ℕ) : ℂ)) =
        L.shift (ν + (m + 1 : ℕ)) (t - 1 - m) := by
      rw [show t + ν / 2 - ((m + 1 : ℕ) : ℂ) = (t - 1 - m) + ν / 2 by push_cast; ring,
        L.shift_shift]
      congr 1; ring
    have hs3 : L.shift (1 - (p : ℂ)) (t + ν / 2 + p) = L.shift (ν + 1 - p) (t + p) := by
      rw [show t + ν / 2 + p = (t + p) + ν / 2 by ring, L.shift_shift]; congr 1; ring
    have hs4 : L.shift (1 - (p : ℂ)) (a + ν / 2) = L.shift (ν + 1 - p) a := by
      rw [L.shift_shift]; congr 1; ring
    have hs5 : L.shift (m + 1 : ℕ) (a + ν / 2 - p - ((m + 1 : ℕ) : ℂ)) =
        L.shift (ν + (m + 1 : ℕ)) (a - p - ((m + 1 : ℕ) : ℂ)) := by
      rw [show a + ν / 2 - p - ((m + 1 : ℕ) : ℂ) =
          (a - p - ((m + 1 : ℕ) : ℂ)) + ν / 2 by ring, L.shift_shift]
      congr 1; ring
    have hs6 :
        L.eval (t + ν / 2) - L.eval (a + ν / 2 - p) = L.shift ν t - L.shift ν (a - p) := by
      rw [← L.shift_def, show a + ν / 2 - (p : ℂ) = (a - p) + ν / 2 by ring, ← L.shift_def]
    rw [hs1, hs2, hs3, hs4, hs5, hs6,
      show (p : ℂ) + ((m + 1 : ℕ) : ℂ) + 1 = ((p + m + 2 : ℕ) : ℂ) by push_cast; ring,
      show (p : ℂ) + 1 = ((p + 1 : ℕ) : ℂ) by push_cast; ring]
      at hid
    rw [hprod, hF, hG, hG1, hF0]
    calc _ = (latticeNum L ((p + 1 : ℕ) : ℂ) *
              (L.shift (ν + (m + 1 : ℕ)) (a + n) - L.shift (ν + (m + 1 : ℕ)) (t - 1 - m)) -
            latticeNum L ((m + 1 : ℕ) : ℂ) *
              (L.shift (ν + 1 - p) (t + p) - L.shift (ν + 1 - p) a)) *
            (genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) * genPower L ν t a (p : ℂ)) *
            bwdDiff (L.shift (ν + 1)) t := by ring
      _ = _ := by rw [hid, ← hmul_p]; ring
  have hsum : ∑ k ∈ Finset.range n, bwdDiff (fun t ↦ F t * G t) (a + 1 + k) = 0 := by
    have hstep : ∀ k : ℕ, bwdDiff (fun t ↦ F t * G t) (a + 1 + k) =
        F (a + ((k + 1 : ℕ) : ℂ)) * G (a + ((k + 1 : ℕ) : ℂ)) -
          F (a + (k : ℂ)) * G (a + (k : ℂ)) := by
      intro k
      rw [bwdDiff_def, show a + 1 + (k : ℂ) = a + ((k + 1 : ℕ) : ℂ) by push_cast; ring,
        show a + ((k + 1 : ℕ) : ℂ) - 1 = a + (k : ℂ) by push_cast; ring]
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun k ↦ F (a + k) * G (a + k)) n]
    simp only [Nat.cast_zero, add_zero, F, G, genPower_self_succ, zero_mul, mul_zero, sub_self]
  have hsum2 :
      ∑ k ∈ Finset.range n, bwdDiff (fun t ↦ F t * G t) (a + 1 + k) =
        latticeNum L ((p + 1 : ℕ) : ℂ) *
          (L.shift (ν + (m + 1 : ℕ)) (a + n) -
            L.shift (ν + (m + 1 : ℕ)) (a - (p : ℂ) - ((m + 1 : ℕ) : ℂ))) *
          nablaInt L (ν + 1)
            (fun t ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) *
              genPower L ν t a (p : ℂ)) a (a + n) -
        latticeNum L ((p + m + 2 : ℕ) : ℂ) *
          nablaInt L (ν + 1)
            (fun t ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) *
              genPower L ν t a ((p + 1 : ℕ) : ℂ)) a (a + n) := by
    rw [nablaInt_add_nat, nablaInt_add_nat, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hterm k]
    ring
  rw [hsum2] at hsum
  exact (sub_eq_zero.mp hsum).symm

/-- Cleared-denominator natural-number shifted Euler Beta formula on non-uniform lattices
(unconditional for all `L, ν, a, n, p, m`). -/
theorem eulerBeta_nabla_shift_nat_cleared (L : NonuniformLattice) (ν a : ℂ) (n p m : ℕ) :
    nablaInt L (ν + 1)
        (fun t ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) *
          genPower L ν t a (p : ℂ)) a (a + n) *
      latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 1) =
      genPower L (ν + (m + 1 : ℕ)) (a + n) a ((p + m + 1 : ℕ) : ℂ) * latticeFactorial L p := by
  induction p with
  | zero =>
    simpa [latticePochhammer_one, latticeFactorial_zero] using eulerBeta_nat_base L ν a n m
  | succ p ih =>
    have hrec := eulerBeta_nat_rec L ν a n p m
    have hrec' := congrArg (· * latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 1)) hrec
    have hp1 : latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 2) =
        latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 1) * latticeNum L ((p + m + 2 : ℕ) : ℂ) := by
      rw [latticePochhammer_succ]
      congr 2; push_cast; ring
    have hmul_r := genPower_natCast_mul_right L (ν + (m + 1 : ℕ)) (a + n) a (p + m + 1)
    have hfac :
        latticeFactorial L (p + 1) = latticeFactorial L p * latticeNum L ((p + 1 : ℕ) : ℂ) :=
      latticeFactorial_succ L p
    rw [show a - ((p + m + 1 : ℕ) : ℂ) = a - (p : ℂ) - ((m + 1 : ℕ) : ℂ) by push_cast; ring]
      at hmul_r
    rw [show (p + 1 : ℕ) + m + 1 = (p + m + 1) + 1 by omega, hp1, hfac]
    calc _ = (latticeNum L ((p + m + 2 : ℕ) : ℂ) *
              nablaInt L (ν + 1)
                (fun t ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) *
                  genPower L ν t a ((p + 1 : ℕ) : ℂ)) a (a + n)) *
              latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 1) := by ring
      _ = latticeNum L ((p + 1 : ℕ) : ℂ) *
            (L.shift (ν + (m + 1 : ℕ)) (a + n) -
              L.shift (ν + (m + 1 : ℕ)) (a - (p : ℂ) - ((m + 1 : ℕ) : ℂ))) *
            (nablaInt L (ν + 1)
              (fun t ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) *
                genPower L ν t a (p : ℂ)) a (a + n) *
              latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 1)) := by rw [hrec']; ring
      _ = (genPower L (ν + (m + 1 : ℕ)) (a + n) a ((p + m + 1 : ℕ) : ℂ) *
            (L.shift (ν + (m + 1 : ℕ)) (a + n) -
              L.shift (ν + (m + 1 : ℕ)) (a - (p : ℂ) - ((m + 1 : ℕ) : ℂ)))) *
            (latticeFactorial L p * latticeNum L ((p + 1 : ℕ) : ℂ)) := by rw [ih]; ring
      _ = _ := by rw [hmul_r]

/-- Shifted natural-number Euler Beta formula on non-uniform lattices (unconditional). -/
theorem eulerBeta_nabla_shift_nat (L : NonuniformLattice) (ν a : ℂ) (n p m : ℕ) :
    nablaInt L (ν + 1)
        (fun t ↦ (genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) /
            latticeGamma L ((m + 1 : ℕ) : ℂ)) *
          (genPower L ν t a (p : ℂ) / latticeGamma L ((p + 1 : ℕ) : ℂ))) a (a + n) =
      genPower L (ν + (m + 1 : ℕ)) (a + n) a ((p + m + 1 : ℕ) : ℂ) /
        latticeGamma L ((p + m + 2 : ℕ) : ℂ) := by
  have hm : latticeGamma L ((m + 1 : ℕ) : ℂ) = latticeFactorial L m :=
    latticeGamma_natCast_add_one L m
  have hp : latticeGamma L ((p + 1 : ℕ) : ℂ) = latticeFactorial L p :=
    latticeGamma_natCast_add_one L p
  have hpm : latticeGamma L ((p + m + 2 : ℕ) : ℂ) = latticeFactorial L (p + m + 1) :=
    latticeGamma_natCast_add_one L (p + m + 1)
  have hfac_prod : latticeFactorial L (p + m + 1) =
      latticeFactorial L m * latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 1) := by
    rw [latticeFactorial_def, show p + m + 1 = m + (p + 1) by omega, latticePochhammer_add,
      ← latticeFactorial_def]
    congr 2; push_cast; ring
  have h1 : latticeFactorial L m ≠ 0 := latticeFactorial_ne_zero L m
  have h2 : latticeFactorial L p ≠ 0 := latticeFactorial_ne_zero L p
  have h3 : latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 1) ≠ 0 :=
    latticePochhammer_ne_zero fun j _ ↦ by
      rw [show ((m + 1 : ℕ) : ℂ) + (j : ℂ) = ((m + j + 1 : ℕ) : ℂ) by push_cast; ring]
      exact latticeNum_natCast_succ_ne_zero L (m + j)
  have hrew :
      nablaInt L (ν + 1)
          (fun t ↦ (genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) /
              latticeGamma L ((m + 1 : ℕ) : ℂ)) *
            (genPower L ν t a (p : ℂ) / latticeGamma L ((p + 1 : ℕ) : ℂ))) a (a + n) =
        (latticeFactorial L m * latticeFactorial L p)⁻¹ *
          nablaInt L (ν + 1)
            (fun t ↦ genPower L (ν + (m + 1 : ℕ)) (a + n) (t - 1) (m : ℂ) *
              genPower L ν t a (p : ℂ)) a (a + n) := by
    rw [← nablaInt_const_mul, hm, hp]
    refine nablaInt_congr L (ν + 1) fun k _ ↦ ?_
    ring
  rw [hrew, hpm, hfac_prod]
  have hcl := eulerBeta_nabla_shift_nat_cleared L ν a n p m
  field_simp [h1, h2, h3]
  linear_combination hcl

/-- Unshifted natural-number Euler Beta formula on non-uniform lattices (unconditional). -/
theorem eulerBeta_nabla_nat (L : NonuniformLattice) (a : ℂ) (n p m : ℕ) :
    nablaInt L 1
        (fun t ↦ (genPower L ((m + 1 : ℕ) : ℂ) (a + n) (t - 1) (m : ℂ) /
            latticeGamma L ((m + 1 : ℕ) : ℂ)) *
          (genPower L 0 t a (p : ℂ) / latticeGamma L ((p + 1 : ℕ) : ℂ))) a (a + n) =
      genPower L ((m + 1 : ℕ) : ℂ) (a + n) a ((p + m + 1 : ℕ) : ℂ) /
        latticeGamma L ((p + m + 2 : ℕ) : ℂ) := by
  simpa using eulerBeta_nabla_shift_nat L 0 a n p m

end NatEulerBeta

/-! ## Cleared Pochhammer identity and polynomial lifting -/

section PochhammerLift

/-- Left-hand side of the cleared Pochhammer Euler Beta identity on `L` at grid length `n`. -/
noncomputable def eulerBetaPochLHS (L : NonuniformLattice) (n : ℕ) (u α β : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n,
    (latticePochhammer L β (n - 1 - k) / latticeFactorial L (n - 1 - k)) *
      (latticePochhammer L (α + 1) k / latticeFactorial L k) *
      latticeNum L (u + 2 * k + 1) *
      latticePochhammer L (u + 1) k *
      latticePochhammer L (u + n + k + 1) (n - 1 - k) *
      latticePochhammer L (u + n + β) k *
      latticePochhammer L (u + k + 1 - α) (n - 1 - k)

/-- Defining formula for `eulerBetaPochLHS`. -/
theorem eulerBetaPochLHS_def (L : NonuniformLattice) (n : ℕ) (u α β : ℂ) :
    eulerBetaPochLHS L n u α β =
      ∑ k ∈ Finset.range n,
        (latticePochhammer L β (n - 1 - k) / latticeFactorial L (n - 1 - k)) *
          (latticePochhammer L (α + 1) k / latticeFactorial L k) *
          latticeNum L (u + 2 * k + 1) *
          latticePochhammer L (u + 1) k *
          latticePochhammer L (u + n + k + 1) (n - 1 - k) *
          latticePochhammer L (u + n + β) k *
          latticePochhammer L (u + k + 1 - α) (n - 1 - k) := by
  rw [eulerBetaPochLHS]

/-- Right-hand side of the cleared Pochhammer Euler Beta identity on `L` at grid length `n`. -/
noncomputable def eulerBetaPochRHS (L : NonuniformLattice) (n : ℕ) (u α β : ℂ) : ℂ :=
  (latticePochhammer L (α + β + 1) (n - 1) / latticeFactorial L (n - 1)) *
    latticePochhammer L (u + 1) (2 * n - 1)

/-- Defining formula for `eulerBetaPochRHS`. -/
theorem eulerBetaPochRHS_def (L : NonuniformLattice) (n : ℕ) (u α β : ℂ) :
    eulerBetaPochRHS L n u α β =
      (latticePochhammer L (α + β + 1) (n - 1) / latticeFactorial L (n - 1)) *
        latticePochhammer L (u + 1) (2 * n - 1) := by
  rw [eulerBetaPochRHS]

private lemma latticePochhammer_natCast_swap (L : NonuniformLattice) (a b : ℕ) :
    latticeFactorial L b * latticePochhammer L ((b + 1 : ℕ) : ℂ) a =
      latticeFactorial L a * latticePochhammer L ((a + 1 : ℕ) : ℂ) b := by
  have h1 : latticeFactorial L b * latticePochhammer L ((b + 1 : ℕ) : ℂ) a =
      latticePochhammer L 1 (b + a) := by
    rw [latticeFactorial_def, latticePochhammer_add]
    congr 2; push_cast; ring
  have h2 : latticeFactorial L a * latticePochhammer L ((a + 1 : ℕ) : ℂ) b =
      latticePochhammer L 1 (a + b) := by
    rw [latticeFactorial_def, latticePochhammer_add]
    congr 2; push_cast; ring
  rw [h1, h2, add_comm b a]

private lemma u_pochhammer_match (L : NonuniformLattice) (u : ℂ) {n k : ℕ} (hk : k < n)
    (p m : ℕ) :
    latticePochhammer L (u + n + k + 1) m *
        latticePochhammer L (u + k + 1 - p) p *
        latticePochhammer L (u + 1) (2 * n - 1) =
      latticePochhammer L (u + n - p) (p + m + 1) *
        latticePochhammer L (u + 1) k *
        latticePochhammer L (u + n + k + 1) (n - 1 - k) *
        latticePochhammer L (u + n + (m + 1 : ℕ)) k *
        latticePochhammer L (u + k + 1 - p) (n - 1 - k) := by
  have hn1 : 1 ≤ n := by omega
  have hkn1 : k ≤ n - 1 := by omega
  have hsplit :
      latticePochhammer L (u + 1) (2 * n - 1) =
        latticePochhammer L (u + 1) k *
          latticePochhammer L (u + k + 1) (n - 1 - k) *
          latticePochhammer L (u + n) 1 *
          latticePochhammer L (u + n + 1) k *
          latticePochhammer L (u + n + k + 1) (n - 1 - k) := by
    rw [show 2 * n - 1 = k + ((n - 1 - k) + (1 + (k + (n - 1 - k)))) by omega,
      latticePochhammer_add, latticePochhammer_add, latticePochhammer_add, latticePochhammer_add]
    have h1 : u + 1 + (k : ℂ) = u + k + 1 := by ring
    have h2 : u + k + 1 + ((n - 1 - k : ℕ) : ℂ) = u + n := by
      rw [Nat.cast_sub hkn1, Nat.cast_sub hn1, Nat.cast_one]; ring
    have h3 : u + n + ((1 : ℕ) : ℂ) = u + n + 1 := by simp
    have h4 : u + n + 1 + (k : ℂ) = u + n + k + 1 := by ring
    rw [h1, h2, h3, h4]; ring
  have hpA :
      latticePochhammer L (u + k + 1 - p) p * latticePochhammer L (u + k + 1) (n - 1 - k) =
        latticePochhammer L (u + k + 1 - p) (n - 1 - k) * latticePochhammer L (u + n - p) p := by
    have h1 : latticePochhammer L (u + k + 1 - p) p *
        latticePochhammer L (u + k + 1) (n - 1 - k) =
        latticePochhammer L (u + k + 1 - p) (p + (n - 1 - k)) := by
      rw [latticePochhammer_add]; congr 2; ring
    have h2 : latticePochhammer L (u + k + 1 - p) (n - 1 - k) *
        latticePochhammer L (u + n - p) p =
        latticePochhammer L (u + k + 1 - p) ((n - 1 - k) + p) := by
      rw [latticePochhammer_add]; congr 2
      rw [Nat.cast_sub hkn1, Nat.cast_sub hn1, Nat.cast_one]; ring
    rw [h1, h2, add_comm p (n - 1 - k)]
  have hpB :
      latticePochhammer L (u + n) 1 *
          (latticePochhammer L (u + n + 1) k * latticePochhammer L (u + n + k + 1) m) =
        latticePochhammer L (u + n) (m + 1) * latticePochhammer L (u + n + (m + 1 : ℕ)) k := by
    have h1 : latticePochhammer L (u + n + 1) k * latticePochhammer L (u + n + k + 1) m =
        latticePochhammer L (u + n + 1) (k + m) := by
      rw [latticePochhammer_add]; congr 2; ring
    have h2 : latticePochhammer L (u + n + 1) (m + k) =
        latticePochhammer L (u + n + 1) m * latticePochhammer L (u + n + (m + 1 : ℕ)) k := by
      rw [latticePochhammer_add]; congr 2; push_cast; ring
    have h1m : latticePochhammer L (u + n) 1 * latticePochhammer L (u + n + 1) m =
        latticePochhammer L (u + n) (m + 1) := by
      rw [show m + 1 = 1 + m by omega, latticePochhammer_add]
      congr 2; simp
    rw [h1, add_comm k m, h2, ← mul_assoc, h1m]
  have hpC :
      latticePochhammer L (u + n - p) p * latticePochhammer L (u + n) (m + 1) =
        latticePochhammer L (u + n - p) (p + m + 1) := by
    have hadd := latticePochhammer_add L (u + n - p) p (m + 1)
    rw [show u + n - (p : ℂ) + (p : ℂ) = u + n by ring,
      show p + (m + 1) = p + m + 1 by omega] at hadd
    exact hadd.symm
  rw [hsplit]
  calc _ = latticePochhammer L (u + 1) k * latticePochhammer L (u + n + k + 1) (n - 1 - k) *
          (latticePochhammer L (u + k + 1 - p) p * latticePochhammer L (u + k + 1) (n - 1 - k)) *
          (latticePochhammer L (u + n) 1 *
            (latticePochhammer L (u + n + 1) k * latticePochhammer L (u + n + k + 1) m)) := by
          ring
    _ = latticePochhammer L (u + 1) k * latticePochhammer L (u + n + k + 1) (n - 1 - k) *
          (latticePochhammer L (u + k + 1 - p) (n - 1 - k) * latticePochhammer L (u + n - p) p) *
          (latticePochhammer L (u + n) (m + 1) *
            latticePochhammer L (u + n + (m + 1 : ℕ)) k) := by
          rw [hpA, hpB]
    _ = (latticePochhammer L (u + n - p) p * latticePochhammer L (u + n) (m + 1)) *
          latticePochhammer L (u + 1) k *
          latticePochhammer L (u + n + k + 1) (n - 1 - k) *
          latticePochhammer L (u + n + (m + 1 : ℕ)) k *
          latticePochhammer L (u + k + 1 - p) (n - 1 - k) := by ring
    _ = _ := by rw [hpC]

private lemma eulerBetaPoch_eq_of_nat_ge (L : NonuniformLattice) {n : ℕ} (hn : 1 ≤ n)
    (p m r : ℕ) (hpr : p ≤ r) :
    eulerBetaPochLHS L n (r : ℂ) (p : ℂ) ((m + 1 : ℕ) : ℂ) =
      eulerBetaPochRHS L n (r : ℂ) (p : ℂ) ((m + 1 : ℕ) : ℂ) := by
  let u : ℂ := (r : ℂ)
  let a : ℂ := (u - 1 - latticeAsym L) / 2
  have hu_eq : 2 * a + 1 + latticeAsym L = u := by dsimp [a]; ring
  have hcl := eulerBeta_nabla_shift_nat_cleared L 0 a n p m
  have hmul := congrArg (· * latticePochhammer L (u + 1) (2 * n - 1) * latticeFactorial L m) hcl
  simp only [zero_add] at hmul
  rw [nablaInt_add_nat] at hmul
  have hterm : ∀ k ∈ Finset.range n,
      (genPower L ((m + 1 : ℕ) : ℂ) (a + n) (a + 1 + k - 1) (m : ℂ) *
          genPower L 0 (a + 1 + k) a (p : ℂ) *
          bwdDiff (L.shift 1) (a + 1 + k)) *
        latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 1) *
        latticePochhammer L (u + 1) (2 * n - 1) * latticeFactorial L m =
      (latticeScale L ^ (p + m + 1) * latticePochhammer L (u + n - p) (p + m + 1) *
          latticeFactorial L p * latticeFactorial L m * latticeFactorial L (p + m + 1)) *
        ((latticePochhammer L ((m + 1 : ℕ) : ℂ) (n - 1 - k) / latticeFactorial L (n - 1 - k)) *
          (latticePochhammer L ((p : ℂ) + 1) k / latticeFactorial L k) *
          latticeNum L (u + 2 * k + 1) *
          latticePochhammer L (u + 1) k *
          latticePochhammer L (u + n + k + 1) (n - 1 - k) *
          latticePochhammer L (u + n + ((m + 1 : ℕ) : ℂ)) k *
          latticePochhammer L (u + k + 1 - p) (n - 1 - k)) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [show a + 1 + (k : ℂ) - 1 = a + k by ring,
      genPower_natCast_pochhammer, genPower_natCast_pochhammer, bwdDiff_shift_eq_latticeScale_mul]
    have ha1 : (a + n) - (a + k) = ((n - k : ℕ) : ℂ) := by
      rw [Nat.cast_sub hkn.le]; ring
    have ha2 : (a + n) + (a + k) + ((m + 1 : ℕ) : ℂ) - (m : ℂ) + latticeAsym L + 1 =
        u + n + k + 1 := by
      push_cast; linear_combination hu_eq
    have ha3 : (a + 1 + (k : ℂ)) - a = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    have ha4 : (a + 1 + (k : ℂ)) + a + 0 - (p : ℂ) + latticeAsym L + 1 =
        u + k + 1 - p := by
      linear_combination hu_eq
    have ha5 : 2 * (a + 1 + (k : ℂ)) + 1 - 1 + latticeAsym L = u + 2 * k + 1 := by
      linear_combination hu_eq
    rw [ha1, ha2, ha3, ha4, ha5]
    have hsw1 := latticePochhammer_natCast_swap L m (n - 1 - k)
    rw [show (n - 1 - k) + 1 = n - k by omega] at hsw1
    have hsw2 := latticePochhammer_natCast_swap L p k
    have hfac_pm : latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 1) * latticeFactorial L m =
        latticeFactorial L (p + m + 1) := by
      have had := latticePochhammer_add L 1 m (p + 1)
      rw [← latticeFactorial_def, show 1 + (m : ℂ) = ((m + 1 : ℕ) : ℂ) by push_cast; ring,
        show m + (p + 1) = p + m + 1 by omega, ← latticeFactorial_def] at had
      linear_combination -had
    have hum := u_pochhammer_match L u hkn p m
    have hfnk : latticeFactorial L (n - 1 - k) ≠ 0 := latticeFactorial_ne_zero L (n - 1 - k)
    have hfk : latticeFactorial L k ≠ 0 := latticeFactorial_ne_zero L k
    have hscale : latticeScale L ^ m * latticeScale L ^ p * latticeScale L =
        latticeScale L ^ (p + m + 1) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    calc _ = (latticeScale L ^ m * latticeScale L ^ p * latticeScale L) *
            (latticePochhammer L ((n - k : ℕ) : ℂ) m * latticePochhammer L ((k + 1 : ℕ) : ℂ) p) *
            (latticePochhammer L (u + n + k + 1) m * latticePochhammer L (u + k + 1 - p) p *
              latticePochhammer L (u + 1) (2 * n - 1)) *
            (latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 1) * latticeFactorial L m) *
            latticeNum L (u + 2 * k + 1) := by ring
      _ = latticeScale L ^ (p + m + 1) *
            ((latticeFactorial L m * latticePochhammer L ((m + 1 : ℕ) : ℂ) (n - 1 - k) /
                latticeFactorial L (n - 1 - k)) *
              (latticeFactorial L p * latticePochhammer L ((p + 1 : ℕ) : ℂ) k /
                latticeFactorial L k)) *
            (latticePochhammer L (u + n - p) (p + m + 1) *
              latticePochhammer L (u + 1) k *
              latticePochhammer L (u + n + k + 1) (n - 1 - k) *
              latticePochhammer L (u + n + (m + 1 : ℕ)) k *
              latticePochhammer L (u + k + 1 - p) (n - 1 - k)) *
            latticeFactorial L (p + m + 1) * latticeNum L (u + 2 * k + 1) := by
          rw [hscale, ← hsw1, ← hsw2, hum, hfac_pm,
            mul_div_cancel_left₀ _ hfnk, mul_div_cancel_left₀ _ hfk]
      _ = _ := by
          rw [show ((p + 1 : ℕ) : ℂ) = (p : ℂ) + 1 by push_cast; ring]
          simp only [div_eq_mul_inv]
          ring
  have hlhs :
      (∑ k ∈ Finset.range n,
          genPower L ((m + 1 : ℕ) : ℂ) (a + n) (a + 1 + k - 1) (m : ℂ) *
            genPower L 0 (a + 1 + k) a (p : ℂ) * bwdDiff (L.shift 1) (a + 1 + k)) *
        latticePochhammer L ((m + 1 : ℕ) : ℂ) (p + 1) *
        latticePochhammer L (u + 1) (2 * n - 1) * latticeFactorial L m =
      (latticeScale L ^ (p + m + 1) * latticePochhammer L (u + n - p) (p + m + 1) *
          latticeFactorial L p * latticeFactorial L m * latticeFactorial L (p + m + 1)) *
        eulerBetaPochLHS L n u (p : ℂ) ((m + 1 : ℕ) : ℂ) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, eulerBetaPochLHS, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hrhs :
      genPower L ((m + 1 : ℕ) : ℂ) (a + n) a ((p + m + 1 : ℕ) : ℂ) * latticeFactorial L p *
        latticePochhammer L (u + 1) (2 * n - 1) * latticeFactorial L m =
      (latticeScale L ^ (p + m + 1) * latticePochhammer L (u + n - p) (p + m + 1) *
          latticeFactorial L p * latticeFactorial L m * latticeFactorial L (p + m + 1)) *
        eulerBetaPochRHS L n u (p : ℂ) ((m + 1 : ℕ) : ℂ) := by
    rw [genPower_natCast_pochhammer, eulerBetaPochRHS]
    have ha1 : (a + n) - a = (n : ℂ) := by ring
    have ha2 : (a + n) + a + ((m + 1 : ℕ) : ℂ) - ((p + m + 1 : ℕ) : ℂ) + latticeAsym L + 1 =
        u + n - p := by
      push_cast; linear_combination hu_eq
    rw [ha1, ha2]
    have hsw := latticePochhammer_natCast_swap L (p + m + 1) (n - 1)
    rw [show (n - 1) + 1 = n by omega] at hsw
    rw [show (p : ℂ) + ((m + 1 : ℕ) : ℂ) + 1 = ((p + m + 1 + 1 : ℕ) : ℂ) by push_cast; ring]
    have hfn : latticeFactorial L (n - 1) ≠ 0 := latticeFactorial_ne_zero L (n - 1)
    calc _ = latticeScale L ^ (p + m + 1) *
            (latticeFactorial L (p + m + 1) *
              latticePochhammer L ((p + m + 1 + 1 : ℕ) : ℂ) (n - 1) /
              latticeFactorial L (n - 1)) *
            latticePochhammer L (u + n - p) (p + m + 1) * latticeFactorial L p *
            latticePochhammer L (u + 1) (2 * n - 1) * latticeFactorial L m := by
          rw [← hsw, mul_div_cancel_left₀ _ hfn]
      _ = _ := by
          simp only [div_eq_mul_inv]
          ring
  rw [hlhs, hrhs] at hmul
  have hne :
      latticeScale L ^ (p + m + 1) * latticePochhammer L (u + n - p) (p + m + 1) *
        latticeFactorial L p * latticeFactorial L m * latticeFactorial L (p + m + 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (latticeScale_ne_zero L)) ?_)
      (latticeFactorial_ne_zero L p)) (latticeFactorial_ne_zero L m))
      (latticeFactorial_ne_zero L (p + m + 1))
    refine latticePochhammer_ne_zero fun j _ ↦ ?_
    have hre : 0 < (u + n - p + j).re := by
      simp only [u, Complex.add_re, Complex.sub_re, Complex.natCast_re]
      have : (p : ℝ) ≤ r := by exact_mod_cast hpr
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    exact latticeNum_re_pos_ne_zero L hre
  exact mul_left_cancel₀ hne hmul

private lemma eq_of_nat_shift_eval_eq (P Q : Polynomial ℂ) (c : ℕ)
    (h : ∀ k : ℕ, P.eval ((c + k : ℕ) : ℂ) = Q.eval ((c + k : ℕ) : ℂ)) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q ?_
  refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ ((c + k : ℕ) : ℂ)) fun i j hij ↦ by
    have := Nat.cast_injective hij; omega).mono ?_
  rintro _ ⟨k, rfl⟩
  exact h k

private lemma eq_of_qpow_nat_shift_eval_eq (P Q : Polynomial ℂ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (c : ℕ)
    (h : ∀ k : ℕ, P.eval ((q : ℂ) ^ (((c + k : ℕ) : ℂ) / 2)) =
      Q.eval ((q : ℂ) ^ (((c + k : ℕ) : ℂ) / 2))) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q ?_
  refine (Set.infinite_range_of_injective
    (f := fun k : ℕ ↦ (q : ℂ) ^ (((c + k : ℕ) : ℂ) / 2)) ?_).mono ?_
  · intro i j hij
    have hn := congrArg norm hij
    have hni : ‖(q : ℂ) ^ (((c + i : ℕ) : ℂ) / 2)‖ = q ^ (((c + i : ℕ) : ℝ) / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
    have hnj : ‖(q : ℂ) ^ (((c + j : ℕ) : ℂ) / 2)‖ = q ^ (((c + j : ℕ) : ℝ) / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
    rw [hni, hnj] at hn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hlt' : ((c + i : ℕ) : ℝ) < ((c + j : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_lt_add_left hlt c
      exact (Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 (by linarith)).ne' hn
    · have hlt' : ((c + j : ℕ) : ℝ) < ((c + i : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_lt_add_left hlt c
      exact (Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 (by linarith)).ne hn
  · rintro _ ⟨k, rfl⟩
    exact h k

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def linPochPoly (c : ℂ) (k : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (c + j))

private noncomputable def linNegPochPoly (c : ℂ) (k : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range k, (Polynomial.C (c + j) - Polynomial.X)

private lemma linPochPoly_eval (c x : ℂ) (k : ℕ) :
    (linPochPoly c k).eval x = ∏ j ∈ Finset.range k, (x + c + j) := by
  simp only [linPochPoly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, add_assoc]

private lemma linNegPochPoly_eval (c x : ℂ) (k : ℕ) :
    (linNegPochPoly c k).eval x = ∏ j ∈ Finset.range k, (c - x + j) := by
  simp only [linNegPochPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X]
  refine Finset.prod_congr rfl fun j _ ↦ by ring

private noncomputable def qShiftPoly (q : ℝ) (c : ℂ) : Polynomial ℂ :=
  let d := (q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))
  Polynomial.C ((q : ℂ) ^ (c / 2) / d) * Polynomial.X ^ 2 - Polynomial.C ((q : ℂ) ^ (-c / 2) / d)

private noncomputable def qNegShiftPoly (q : ℝ) (c : ℂ) : Polynomial ℂ :=
  let d := (q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))
  Polynomial.C ((q : ℂ) ^ (c / 2) / d) - Polynomial.C ((q : ℂ) ^ (-c / 2) / d) * Polynomial.X ^ 2

private lemma qShiftPoly_eval {q : ℝ} (hq0 : 0 < q) (c x : ℂ) :
    (qShiftPoly q c).eval ((q : ℂ) ^ (x / 2)) = (q : ℂ) ^ (x / 2) * symQNum q (x + c) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  simp only [qShiftPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, symQNum_def]
  have h1 : (q : ℂ) ^ (c / 2) * ((q : ℂ) ^ (x / 2)) ^ 2 =
      (q : ℂ) ^ (x / 2) * (q : ℂ) ^ ((x + c) / 2) := by
    rw [sq, ← mul_assoc, ← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne,
      ← Complex.cpow_add _ _ hq_ne]
    congr 1; ring
  have h2 : (q : ℂ) ^ (-c / 2) = (q : ℂ) ^ (x / 2) * (q : ℂ) ^ (-(x + c) / 2) := by
    rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
  rw [div_mul_eq_mul_div, ← sub_div, h1, h2, ← mul_sub, mul_div_assoc]

private lemma qNegShiftPoly_eval {q : ℝ} (hq0 : 0 < q) (c x : ℂ) :
    (qNegShiftPoly q c).eval ((q : ℂ) ^ (x / 2)) = (q : ℂ) ^ (x / 2) * symQNum q (c - x) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  simp only [qNegShiftPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, symQNum_def]
  have h1 : (q : ℂ) ^ (c / 2) = (q : ℂ) ^ (x / 2) * (q : ℂ) ^ ((c - x) / 2) := by
    rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
  have h2 : (q : ℂ) ^ (-c / 2) * ((q : ℂ) ^ (x / 2)) ^ 2 =
      (q : ℂ) ^ (x / 2) * (q : ℂ) ^ (-(c - x) / 2) := by
    rw [sq, ← mul_assoc, ← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne,
      ← Complex.cpow_add _ _ hq_ne]
    congr 1; ring
  rw [div_mul_eq_mul_div, ← sub_div, h1, h2, ← mul_sub, mul_div_assoc]

private noncomputable def qPochPoly (q : ℝ) (c : ℂ) (k : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range k, qShiftPoly q (c + j)

private noncomputable def qNegPochPoly (q : ℝ) (c : ℂ) (k : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range k, qNegShiftPoly q (c + j)

private lemma qPochPoly_eval {q : ℝ} (hq0 : 0 < q) (c x : ℂ) (k : ℕ) :
    (qPochPoly q c k).eval ((q : ℂ) ^ (x / 2)) =
      ((q : ℂ) ^ (x / 2)) ^ k * symQPochhammer q (x + c) k := by
  simp only [qPochPoly, Polynomial.eval_prod, qShiftPoly_eval hq0, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, symQPochhammer_def]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ by ring_nf

private lemma qNegPochPoly_eval {q : ℝ} (hq0 : 0 < q) (c x : ℂ) (k : ℕ) :
    (qNegPochPoly q c k).eval ((q : ℂ) ^ (x / 2)) =
      ((q : ℂ) ^ (x / 2)) ^ k * symQPochhammer q (c - x) k := by
  simp only [qNegPochPoly, Polynomial.eval_prod, qNegShiftPoly_eval hq0, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, symQPochhammer_def]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ by ring_nf

private lemma eulerBetaPoch_quadratic_eval (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (n : ℕ)
    (u α β : ℂ) :
    let L := NonuniformLattice.quadratic c₁ c₂ c₃ hc₁
    eulerBetaPochLHS L n u α β =
      ∑ k ∈ Finset.range n,
        ((linPochPoly 0 (n - 1 - k)).eval β / latticeFactorial L (n - 1 - k)) *
          ((linPochPoly 1 k).eval α / latticeFactorial L k) *
          (u + 2 * k + 1) * (linPochPoly 1 k).eval u *
          (linPochPoly (n + k + 1) (n - 1 - k)).eval u *
          (linPochPoly (n + β) k).eval u *
          (linPochPoly (k + 1 - α) (n - 1 - k)).eval u := by
  intro L
  simp only [L, eulerBetaPochLHS, latticePochhammer_eq_prod, latticeNum_quadratic,
    linPochPoly_eval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp1 : (∏ j ∈ Finset.range (n - 1 - k), (β + 0 + j)) =
      ∏ j ∈ Finset.range (n - 1 - k), (β + j) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  have hp2 : (∏ j ∈ Finset.range (n - 1 - k), (u + (n + k + 1) + j)) =
      ∏ j ∈ Finset.range (n - 1 - k), (u + n + k + 1 + j) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  have hp3 : (∏ j ∈ Finset.range k, (u + (n + β) + j)) =
      ∏ j ∈ Finset.range k, (u + n + β + j) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  have hp4 : (∏ j ∈ Finset.range (n - 1 - k), (u + (k + 1 - α) + j)) =
      ∏ j ∈ Finset.range (n - 1 - k), (u + k + 1 - α + j) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hp1, hp2, hp3, hp4]

private lemma eulerBetaPoch_qQuadratic_eval (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {n : ℕ} (hn : 1 ≤ n) (u α β : ℂ) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    ((q : ℂ) ^ (u / 2)) ^ (2 * n - 1) * eulerBetaPochLHS L n u α β =
      ∑ k ∈ Finset.range n,
        (latticePochhammer L β (n - 1 - k) / latticeFactorial L (n - 1 - k)) *
          (latticePochhammer L (α + 1) k / latticeFactorial L k) *
          (qShiftPoly q (2 * k + 1)).eval ((q : ℂ) ^ (u / 2)) *
          (qPochPoly q 1 k).eval ((q : ℂ) ^ (u / 2)) *
          (qPochPoly q (n + k + 1) (n - 1 - k)).eval ((q : ℂ) ^ (u / 2)) *
          (qPochPoly q (n + β) k).eval ((q : ℂ) ^ (u / 2)) *
          (qPochPoly q (k + 1 - α) (n - 1 - k)).eval ((q : ℂ) ^ (u / 2)) := by
  intro L
  simp only [eulerBetaPochLHS, Finset.mul_sum, qShiftPoly_eval hq0, qPochPoly_eval hq0]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hexp : 2 * n - 1 = 1 + k + (n - 1 - k) + k + (n - 1 - k) := by omega
  have hpow : ((q : ℂ) ^ (u / 2)) ^ (2 * n - 1) =
      (q : ℂ) ^ (u / 2) * ((q : ℂ) ^ (u / 2)) ^ k *
        ((q : ℂ) ^ (u / 2)) ^ (n - 1 - k) * ((q : ℂ) ^ (u / 2)) ^ k *
        ((q : ℂ) ^ (u / 2)) ^ (n - 1 - k) := by
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_one]
  have hp1 : symQPochhammer q (u + (n + k + 1)) (n - 1 - k) =
      symQPochhammer q (u + n + k + 1) (n - 1 - k) := by congr 1; ring
  have hp2 : symQPochhammer q (u + (n + β)) k =
      symQPochhammer q (u + n + β) k := by congr 1; ring
  have hp3 : symQPochhammer q (u + (k + 1 - α)) (n - 1 - k) =
      symQPochhammer q (u + k + 1 - α) (n - 1 - k) := by congr 1; ring
  have hp4 : symQNum q (u + (2 * k + 1)) = symQNum q (u + 2 * k + 1) := by congr 1; ring
  simp only [L, latticePochhammer_eq_prod, latticeNum_qQuadratic, ← symQPochhammer_def,
    hp1, hp2, hp3, hp4]
  rw [hpow]
  ring

private lemma eulerBetaPoch_lift_u (L : NonuniformLattice) {n : ℕ} (hn : 1 ≤ n)
    (u : ℂ) (p m : ℕ) :
    eulerBetaPochLHS L n u (p : ℂ) ((m + 1 : ℕ) : ℂ) =
      eulerBetaPochRHS L n u (p : ℂ) ((m + 1 : ℕ) : ℂ) := by
  cases L with
  | quadratic c₁ c₂ c₃ hc₁ =>
    set L0 := NonuniformLattice.quadratic c₁ c₂ c₃ hc₁
    let P : Polynomial ℂ := ∑ k ∈ Finset.range n,
      Polynomial.C ((latticePochhammer L0 ((m + 1 : ℕ) : ℂ) (n - 1 - k) /
          latticeFactorial L0 (n - 1 - k)) *
        (latticePochhammer L0 ((p : ℂ) + 1) k / latticeFactorial L0 k)) *
      (Polynomial.X + Polynomial.C (2 * (k : ℂ) + 1)) * linPochPoly 1 k *
      linPochPoly (n + k + 1) (n - 1 - k) * linPochPoly (n + ((m + 1 : ℕ) : ℂ)) k *
      linPochPoly (k + 1 - p) (n - 1 - k)
    let Q : Polynomial ℂ :=
      Polynomial.C (latticePochhammer L0 ((p : ℂ) + ((m + 1 : ℕ) : ℂ) + 1) (n - 1) /
        latticeFactorial L0 (n - 1)) * linPochPoly 1 (2 * n - 1)
    have hP : ∀ w : ℂ, P.eval w = eulerBetaPochLHS L0 n w (p : ℂ) ((m + 1 : ℕ) : ℂ) := by
      intro w
      rw [eulerBetaPoch_quadratic_eval]
      simp only [P, L0, poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, latticePochhammer_eq_prod, latticeNum_quadratic,
        linPochPoly_eval]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hp1 : (∏ j ∈ Finset.range (n - 1 - k), (((m + 1 : ℕ) : ℂ) + 0 + j)) =
          ∏ j ∈ Finset.range (n - 1 - k), (((m + 1 : ℕ) : ℂ) + j) :=
        Finset.prod_congr rfl fun j _ ↦ by ring
      rw [hp1]; ring
    have hQ : ∀ w : ℂ, Q.eval w = eulerBetaPochRHS L0 n w (p : ℂ) ((m + 1 : ℕ) : ℂ) := by
      intro w
      simp only [Q, L0, eulerBetaPochRHS, Polynomial.eval_mul, Polynomial.eval_C,
        linPochPoly_eval, latticePochhammer_eq_prod, latticeNum_quadratic]
    have hpq := eq_of_nat_shift_eval_eq P Q p fun k ↦ by
      rw [hP, hQ]; exact eulerBetaPoch_eq_of_nat_ge L0 hn p m (p + k) (by omega)
    rw [← hP u, ← hQ u, hpq]
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
    set L0 := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    let P : Polynomial ℂ := ∑ k ∈ Finset.range n,
      Polynomial.C ((latticePochhammer L0 ((m + 1 : ℕ) : ℂ) (n - 1 - k) /
          latticeFactorial L0 (n - 1 - k)) *
        (latticePochhammer L0 ((p : ℂ) + 1) k / latticeFactorial L0 k)) *
      qShiftPoly q (2 * (k : ℂ) + 1) * qPochPoly q 1 k *
      qPochPoly q (n + k + 1) (n - 1 - k) * qPochPoly q (n + ((m + 1 : ℕ) : ℂ)) k *
      qPochPoly q (k + 1 - p) (n - 1 - k)
    let Q : Polynomial ℂ :=
      Polynomial.C (latticePochhammer L0 ((p : ℂ) + ((m + 1 : ℕ) : ℂ) + 1) (n - 1) /
        latticeFactorial L0 (n - 1)) * qPochPoly q 1 (2 * n - 1)
    have hP : ∀ w : ℂ, P.eval ((q : ℂ) ^ (w / 2)) =
        ((q : ℂ) ^ (w / 2)) ^ (2 * n - 1) *
          eulerBetaPochLHS L0 n w (p : ℂ) ((m + 1 : ℕ) : ℂ) := by
      intro w
      rw [eulerBetaPoch_qQuadratic_eval q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ hn]
      simp only [P, poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
      rfl
    have hQ : ∀ w : ℂ, Q.eval ((q : ℂ) ^ (w / 2)) =
        ((q : ℂ) ^ (w / 2)) ^ (2 * n - 1) *
          eulerBetaPochRHS L0 n w (p : ℂ) ((m + 1 : ℕ) : ℂ) := by
      intro w
      simp only [Q, L0, eulerBetaPochRHS, Polynomial.eval_mul, Polynomial.eval_C,
        qPochPoly_eval hq0, latticePochhammer_eq_prod, latticeNum_qQuadratic,
        ← symQPochhammer_def]
      ring
    have hpq := eq_of_qpow_nat_shift_eval_eq P Q hq0 hq1 p fun k ↦ by
      rw [hP, hQ, eulerBetaPoch_eq_of_nat_ge L0 hn p m (p + k) (by omega)]
    have hpow_ne : ((q : ℂ) ^ (u / 2)) ^ (2 * n - 1) ≠ 0 :=
      pow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq0.ne')))
    exact mul_left_cancel₀ hpow_ne (by rw [← hP u, ← hQ u, hpq])

private lemma eulerBetaPoch_lift_alpha (L : NonuniformLattice) {n : ℕ} (hn : 1 ≤ n)
    (u α : ℂ) (m : ℕ) :
    eulerBetaPochLHS L n u α ((m + 1 : ℕ) : ℂ) =
      eulerBetaPochRHS L n u α ((m + 1 : ℕ) : ℂ) := by
  cases L with
  | quadratic c₁ c₂ c₃ hc₁ =>
    set L0 := NonuniformLattice.quadratic c₁ c₂ c₃ hc₁
    let P : Polynomial ℂ := ∑ k ∈ Finset.range n,
      Polynomial.C ((latticePochhammer L0 ((m + 1 : ℕ) : ℂ) (n - 1 - k) /
          latticeFactorial L0 (n - 1 - k) / latticeFactorial L0 k) *
        latticeNum L0 (u + 2 * k + 1) * latticePochhammer L0 (u + 1) k *
        latticePochhammer L0 (u + n + k + 1) (n - 1 - k) *
        latticePochhammer L0 (u + n + ((m + 1 : ℕ) : ℂ)) k) *
      linPochPoly 1 k * linNegPochPoly (u + k + 1) (n - 1 - k)
    let Q : Polynomial ℂ :=
      Polynomial.C (latticePochhammer L0 (u + 1) (2 * n - 1) / latticeFactorial L0 (n - 1)) *
        linPochPoly (((m + 1 : ℕ) : ℂ) + 1) (n - 1)
    have hP : ∀ w : ℂ, P.eval w = eulerBetaPochLHS L0 n u w ((m + 1 : ℕ) : ℂ) := by
      intro w
      simp only [P, L0, eulerBetaPochLHS, poly_eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, linPochPoly_eval, linNegPochPoly_eval, latticePochhammer_eq_prod,
        latticeNum_quadratic]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [div_eq_mul_inv]
      ring
    have hQ : ∀ w : ℂ, Q.eval w = eulerBetaPochRHS L0 n u w ((m + 1 : ℕ) : ℂ) := by
      intro w
      simp only [Q, L0, eulerBetaPochRHS, Polynomial.eval_mul, Polynomial.eval_C, linPochPoly_eval,
        latticePochhammer_eq_prod, latticeNum_quadratic]
      have hp : (∏ j ∈ Finset.range (n - 1), (w + (((m + 1 : ℕ) : ℂ) + 1) + j)) =
          ∏ j ∈ Finset.range (n - 1), (w + ((m + 1 : ℕ) : ℂ) + 1 + j) :=
        Finset.prod_congr rfl fun j _ ↦ by ring
      rw [hp]
      simp only [div_eq_mul_inv]
      ring
    have hpq := eq_of_nat_shift_eval_eq P Q 0 fun k ↦ by
      simpa using (by rw [hP, hQ]; exact eulerBetaPoch_lift_u L0 hn u k m)
    rw [← hP α, ← hQ α, hpq]
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
    set L0 := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    let P : Polynomial ℂ := ∑ k ∈ Finset.range n,
      Polynomial.C ((latticePochhammer L0 ((m + 1 : ℕ) : ℂ) (n - 1 - k) /
          latticeFactorial L0 (n - 1 - k) / latticeFactorial L0 k) *
        latticeNum L0 (u + 2 * k + 1) * latticePochhammer L0 (u + 1) k *
        latticePochhammer L0 (u + n + k + 1) (n - 1 - k) *
        latticePochhammer L0 (u + n + ((m + 1 : ℕ) : ℂ)) k) *
      qPochPoly q 1 k * qNegPochPoly q (u + k + 1) (n - 1 - k)
    let Q : Polynomial ℂ :=
      Polynomial.C (latticePochhammer L0 (u + 1) (2 * n - 1) / latticeFactorial L0 (n - 1)) *
        qPochPoly q (((m + 1 : ℕ) : ℂ) + 1) (n - 1)
    have hP : ∀ w : ℂ, P.eval ((q : ℂ) ^ (w / 2)) =
        ((q : ℂ) ^ (w / 2)) ^ (n - 1) * eulerBetaPochLHS L0 n u w ((m + 1 : ℕ) : ℂ) := by
      intro w
      simp only [P, eulerBetaPochLHS, poly_eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, qPochPoly_eval hq0, qNegPochPoly_eval hq0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hpow : ((q : ℂ) ^ (w / 2)) ^ (n - 1) =
          ((q : ℂ) ^ (w / 2)) ^ k * ((q : ℂ) ^ (w / 2)) ^ (n - 1 - k) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      simp only [L0, latticePochhammer_eq_prod, latticeNum_qQuadratic, ← symQPochhammer_def,
        div_eq_mul_inv]
      ring
    have hQ : ∀ w : ℂ, Q.eval ((q : ℂ) ^ (w / 2)) =
        ((q : ℂ) ^ (w / 2)) ^ (n - 1) * eulerBetaPochRHS L0 n u w ((m + 1 : ℕ) : ℂ) := by
      intro w
      have hadd : w + (((m + 1 : ℕ) : ℂ) + 1) = w + ((m + 1 : ℕ) : ℂ) + 1 := by ring
      simp only [Q, L0, eulerBetaPochRHS, Polynomial.eval_mul, Polynomial.eval_C,
        qPochPoly_eval hq0, latticePochhammer_eq_prod, latticeNum_qQuadratic,
        ← symQPochhammer_def, hadd]
      ring
    have hpq := eq_of_qpow_nat_shift_eval_eq P Q hq0 hq1 0 fun k ↦ by
      simpa using (by rw [hP, hQ, eulerBetaPoch_lift_u L0 hn u k m])
    have hpow_ne : ((q : ℂ) ^ (α / 2)) ^ (n - 1) ≠ 0 :=
      pow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq0.ne')))
    exact mul_left_cancel₀ hpow_ne (by rw [← hP α, ← hQ α, hpq])

/-- Cleared Pochhammer identity for the Euler Beta formula on non-uniform lattices,
holding unconditionally for all `L`, `1 ≤ n`, and `u, α, β : ℂ`. -/
theorem eulerBetaPoch_eq (L : NonuniformLattice) {n : ℕ} (hn : 1 ≤ n) (u α β : ℂ) :
    eulerBetaPochLHS L n u α β = eulerBetaPochRHS L n u α β := by
  cases L with
  | quadratic c₁ c₂ c₃ hc₁ =>
    set L0 := NonuniformLattice.quadratic c₁ c₂ c₃ hc₁
    let P : Polynomial ℂ := ∑ k ∈ Finset.range n,
      Polynomial.C ((latticePochhammer L0 (α + 1) k / latticeFactorial L0 k /
          latticeFactorial L0 (n - 1 - k)) *
        latticeNum L0 (u + 2 * k + 1) * latticePochhammer L0 (u + 1) k *
        latticePochhammer L0 (u + n + k + 1) (n - 1 - k) *
        latticePochhammer L0 (u + k + 1 - α) (n - 1 - k)) *
      linPochPoly 0 (n - 1 - k) * linPochPoly (u + n) k
    let Q : Polynomial ℂ :=
      Polynomial.C (latticePochhammer L0 (u + 1) (2 * n - 1) / latticeFactorial L0 (n - 1)) *
        linPochPoly (α + 1) (n - 1)
    have hP : ∀ w : ℂ, P.eval w = eulerBetaPochLHS L0 n u α w := by
      intro w
      simp only [P, L0, eulerBetaPochLHS, poly_eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, linPochPoly_eval, latticePochhammer_eq_prod, latticeNum_quadratic]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hp1 : (∏ j ∈ Finset.range k, (w + (u + n) + j)) =
          ∏ j ∈ Finset.range k, (u + n + w + j) :=
        Finset.prod_congr rfl fun j _ ↦ by ring
      have hp0 : (∏ j ∈ Finset.range (n - 1 - k), (w + 0 + j)) =
          ∏ j ∈ Finset.range (n - 1 - k), (w + j) :=
        Finset.prod_congr rfl fun j _ ↦ by ring
      rw [hp1, hp0]
      simp only [div_eq_mul_inv]
      ring
    have hQ : ∀ w : ℂ, Q.eval w = eulerBetaPochRHS L0 n u α w := by
      intro w
      simp only [Q, L0, eulerBetaPochRHS, Polynomial.eval_mul, Polynomial.eval_C, linPochPoly_eval,
        latticePochhammer_eq_prod, latticeNum_quadratic]
      have hp : (∏ j ∈ Finset.range (n - 1), (w + (α + 1) + j)) =
          ∏ j ∈ Finset.range (n - 1), (α + w + 1 + j) :=
        Finset.prod_congr rfl fun j _ ↦ by ring
      rw [hp]
      simp only [div_eq_mul_inv]
      ring
    have hpq := eq_of_nat_shift_eval_eq P Q 1 fun k ↦ by
      rw [show ((1 + k : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, hP, hQ]
      exact eulerBetaPoch_lift_alpha L0 hn u α k
    rw [← hP β, ← hQ β, hpq]
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
    set L0 := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    let P : Polynomial ℂ := ∑ k ∈ Finset.range n,
      Polynomial.C ((latticePochhammer L0 (α + 1) k / latticeFactorial L0 k /
          latticeFactorial L0 (n - 1 - k)) *
        latticeNum L0 (u + 2 * k + 1) * latticePochhammer L0 (u + 1) k *
        latticePochhammer L0 (u + n + k + 1) (n - 1 - k) *
        latticePochhammer L0 (u + k + 1 - α) (n - 1 - k)) *
      qPochPoly q 0 (n - 1 - k) * qPochPoly q (u + n) k
    let Q : Polynomial ℂ :=
      Polynomial.C (latticePochhammer L0 (u + 1) (2 * n - 1) / latticeFactorial L0 (n - 1)) *
        qPochPoly q (α + 1) (n - 1)
    have hP : ∀ w : ℂ, P.eval ((q : ℂ) ^ (w / 2)) =
        ((q : ℂ) ^ (w / 2)) ^ (n - 1) * eulerBetaPochLHS L0 n u α w := by
      intro w
      simp only [P, eulerBetaPochLHS, poly_eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, qPochPoly_eval hq0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hpow : ((q : ℂ) ^ (w / 2)) ^ (n - 1) =
          ((q : ℂ) ^ (w / 2)) ^ (n - 1 - k) * ((q : ℂ) ^ (w / 2)) ^ k := by
        rw [← pow_add]; congr 1; omega
      have hw1 : symQPochhammer q (w + (u + n)) k = symQPochhammer q (u + n + w) k := by
        congr 1; ring
      rw [hpow]
      simp only [L0, latticePochhammer_eq_prod, latticeNum_qQuadratic, ← symQPochhammer_def,
        add_zero, hw1, div_eq_mul_inv]
      ring
    have hQ : ∀ w : ℂ, Q.eval ((q : ℂ) ^ (w / 2)) =
        ((q : ℂ) ^ (w / 2)) ^ (n - 1) * eulerBetaPochRHS L0 n u α w := by
      intro w
      have hw2 : symQPochhammer q (w + (α + 1)) (n - 1) =
          symQPochhammer q (α + w + 1) (n - 1) := by congr 1; ring
      simp only [Q, L0, eulerBetaPochRHS, Polynomial.eval_mul, Polynomial.eval_C,
        qPochPoly_eval hq0, latticePochhammer_eq_prod, latticeNum_qQuadratic,
        ← symQPochhammer_def, hw2]
      ring
    have hpq := eq_of_qpow_nat_shift_eval_eq P Q hq0 hq1 1 fun k ↦ by
      rw [show ((1 + k : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, hP, hQ,
        eulerBetaPoch_lift_alpha L0 hn u α k]
    have hpow_ne : ((q : ℂ) ^ (β / 2)) ^ (n - 1) ≠ 0 :=
      pow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq0.ne')))
    exact mul_left_cancel₀ hpow_ne (by rw [← hP β, ← hQ β, hpq])

end PochhammerLift

end Papers.arxiv_1910_05130
