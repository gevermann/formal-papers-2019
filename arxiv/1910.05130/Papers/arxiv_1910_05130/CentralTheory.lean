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

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_1910_05130.Lattices
public import Papers.arxiv_1910_05130.ModQGamma
public import Papers.arxiv_1910_05130.GenPower
public import Papers.arxiv_1910_05130.EulerBeta
public import Papers.arxiv_1910_05130.NablaFractional
public import Papers.arxiv_1910_05130.NablaTheory
public import Papers.arxiv_1910_05130.CentralFractional

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Central Fractional Taylor Formulas, Operator Compositions, and Sequential Calculus

Formalization of the second half of Section 8 (Propositions 48–54, Definition 55, and Theorems
56–57) of Jinfa Cheng, *On the Definitions of Fractional Sum and Difference on Non-uniform
Lattices* (`arXiv:1910.05130v1`), under standard Lean axioms.

## Main declarations

* `centralTaylor_nat`, `iterCentralSum_iterCentralDiff`, `centralTaylor_one`: Discrete central
  Taylor formula (Proposition 48, Eq. (135)).
* `centralFracTaylor_rl`: Riemann–Liouville central fractional Taylor formula (Proposition 49,
  Eq. (136)).
* `centralFracSum_centralRLDiff_of_ge`, `centralFracSum_iterCentralDiff`,
  `centralFracSum_centralRLDiff_of_not_nat`, `centralRLDiff_iterCentralDiff`,
  `centralRLDiff_iterCentralDiff_nat`, `centralRLDiff_centralRLDiff_of_not_nat`: Mixed composition
  laws for `δ₀^{-p} δ₀^r` (Proposition 50, Eq. (137)) and `δ₀^p δ₀^r` (Proposition 51, Eq. (138)),
  covering all positive integer and non-integer orders `p, r > 0`.
* `centralCaputoDiff_eq_centralRLDiff_sub_taylor`, `centralFracTaylor_caputo`: Caputo–RL relation
  (Proposition 52) and Caputo central fractional Taylor formula (Proposition 54, Eq. (141)).
* `seqCentralRLDiff`, `seqCentralCaputoDiff`, `seqCentralCaputo_taylor`,
  `seqCentralCaputo_series_tendsto_iff`, `seqCentralCaputo_tsum_eq_iff`, `seqCentralRL_taylor_one`:
  Sequential central differences (Definition 55), sequential Taylor theorem (Theorem 56, Eq. (145)),
  and infinite Taylor series convergence criteria (Theorem 57).

## Formalization notes

* Propositions 48 (Eq. (135)) and 49 (Eq. (136)) and downstream central Taylor formulas: for
  `k ≥ 2`, the `j`-th boundary term evaluates `δ₀^j f` at the half-step coset point
  `a + (k - 1 - j) / 2` and the central power at `a + (k - j) / 2` (coinciding with `a` at `k = 1`;
  counterexample in `ErrataWitnesses.lean`).
* Propositions 50 (Eq. (137)) and 51 (Eq. (138)): `main.tex` reuses `q` for both the fractional
  order and the lattice base; we rename the fractional orders to `p` and `r`.
* Propositions 52 and 54 (Eq. (141)): the printed lower index `\sum_{j=1}^{m-1}` omits the `j = 0`
  term `f(...)` (counterexample in `ErrataWitnesses.lean`).
* Theorem 56 (Eq. (145)) and Theorem 57: the proof invokes Proposition 54 (a Caputo identity) while
  Definition 55 writes `δ₀^α`; for `0 < α < 1`, RL vs. Caputo differs by the `j = 0` boundary term
  (counterexample in `ErrataWitnesses.lean`), so both the `0 < α ≤ 1` graded Caputo sequential
  Taylor theorems and the `α = 1` RL sequential Taylor theorem are formalized.
-/

public section

namespace Papers.arxiv_1910_05130

open Finset

/-! ## Section 8B: Discrete and Riemann–Liouville Central Taylor Formulas -/

section CentralTaylor

/-- Discrete Central Taylor Formula on non-uniform lattices (Proposition `\ref{taylorkc}`,
eq. `\ref{ctaylor}`, L2848–2877), step-guard version. -/
theorem centralTaylor_nat_of_steps (L : NonuniformLattice) (k : ℕ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (hstep : ∀ m < k, ∀ r < n, centDiff L.eval (a + 1 / 2 + r + (m : ℂ) / 2) ≠ 0) :
    let z := a + ((k : ℂ) - 1) / 2 + n
    centralFracSum L a (k : ℂ) (L.iterCentralDiff k f) z =
      f z -
        ∑ j ∈ Finset.range k,
          (L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) / latticeFactorial L j) *
            centralGenPower L ((j : ℂ) - 1) z (a + ((k : ℂ) - j) / 2) (j : ℂ) := by
  intro z
  let F : ℂ → ℂ := fun w ↦ f (w + ((k : ℂ) - 1) / 2)
  have hstep_nab : ∀ m < k, ∀ r < n, bwdDiff (L.shift (0 + m)) (a + 1 + r) ≠ 0 := by
    intro m hm r hr
    have heq : bwdDiff (L.shift (0 + m)) (a + 1 + r) =
        centDiff L.eval (a + 1 / 2 + r + (m : ℂ) / 2) := by
      simp only [bwdDiff_def, centDiff_def, NonuniformLattice.shift_def]
      congr 1 <;> (congr 1; ring)
    rw [heq]
    exact hstep m hm r hr
  have hfn : (fun u ↦ L.iterCentralDiff k f (u - 1 / 2)) = L.iterNablaDiff 0 k F := by
    funext u
    rw [iterCentralDiff_eq_iterNablaDiff L k f (((k : ℂ) - 1) / 2) (u - 1 / 2),
      show 2 * (((k : ℂ) - 1) / 2) - (k : ℂ) + 1 = 0 by ring,
      show u - 1 / 2 - ((k : ℂ) - 1) / 2 + (k : ℂ) / 2 = u by ring]
  rw [centralFracSum_eq_nablaFracSum_zero,
    show z - ((k : ℂ) - 1) / 2 = a + (n : ℂ) by dsimp [z]; ring,
    hfn, nablaTaylor_nat L 0 k F a n hstep_nab]
  have hFz : F (a + n) = f z := by dsimp [F, z]; congr 1; ring
  rw [hFz]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoeff : L.iterNablaDiff (0 + (k : ℂ) - j) j F a =
      L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) := by
    rw [iterCentralDiff_eq_iterNablaDiff L j f (((k : ℂ) - 1) / 2) (a + ((k : ℂ) - 1 - j) / 2),
      show 2 * (((k : ℂ) - 1) / 2) - (j : ℂ) + 1 = 0 + (k : ℂ) - (j : ℂ) by ring,
      show a + ((k : ℂ) - 1 - (j : ℂ)) / 2 - ((k : ℂ) - 1) / 2 + (j : ℂ) / 2 = a by ring]
  have hpow : genPower L (0 + (k : ℂ) - 1) (a + n) a (j : ℂ) =
      centralGenPower L ((j : ℂ) - 1) z (a + ((k : ℂ) - j) / 2) (j : ℂ) := by
    rw [centralGenPower_eq_genPower_shift L (0 + (k : ℂ) - 1) ((j : ℂ) - 1) z
      (a + ((k : ℂ) - j) / 2) (j : ℂ)]
    congr 1 <;> [dsimp [z]; skip] <;> ring
  rw [hcoeff, hpow]

/-- Discrete Central Taylor Formula under `latticeNonPole` (Proposition `\ref{taylorkc}`). -/
theorem centralTaylor_nat (L : NonuniformLattice) (k : ℕ) (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L)) :
    let z := a + ((k : ℂ) - 1) / 2 + n
    centralFracSum L a (k : ℂ) (L.iterCentralDiff k f) z =
      f z -
        ∑ j ∈ Finset.range k,
          (L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) / latticeFactorial L j) *
            centralGenPower L ((j : ℂ) - 1) z (a + ((k : ℂ) - j) / 2) (j : ℂ) := by
  refine centralTaylor_nat_of_steps L k f a n fun m _ r _ ↦ ?_
  have heq : centDiff L.eval (a + 1 / 2 + r + (m : ℂ) / 2) =
      bwdDiff (L.shift (m : ℂ)) (a + 1 + r) := by
    simp only [centDiff_def, bwdDiff_def, NonuniformLattice.shift_def]
    congr 1 <;> (congr 1; ring)
  rw [heq, bwdDiff_shift_ne_zero_iff_latticeNum,
    show 2 * (a + 1 + (r : ℂ)) + (m : ℂ) - 1 + latticeAsym L =
      (2 * a + 1 + latticeAsym L) + ((2 * r + m : ℕ) : ℂ) by push_cast; ring]
  exact hu (2 * r + m)

/-- Iterated-sum form of Proposition `\ref{taylorkc}` using `iterCentralSum`. -/
theorem iterCentralSum_iterCentralDiff (L : NonuniformLattice) (k : ℕ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L)) :
    let z := a + ((k : ℂ) - 1) / 2 + n
    iterCentralSum L a k (L.iterCentralDiff k f) z =
      f z -
        ∑ j ∈ Finset.range k,
          (L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) / latticeFactorial L j) *
            centralGenPower L ((j : ℂ) - 1) z (a + ((k : ℂ) - j) / 2) (j : ℂ) := by
  intro z
  rw [iterCentralSum_eq_centralFracSum]
  exact centralTaylor_nat L k f a n hu

/-- First-order specialization `k = 1` of Proposition `\ref{taylorkc}` (L2859–2861):
`δ₀^{-1} δ₀^1 f(a + n) = f(a + n) - f(a)`. -/
theorem centralTaylor_one (L : NonuniformLattice) (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hstep : ∀ r < n, centDiff L.eval (a + 1 / 2 + r) ≠ 0) :
    centralFracSum L a 1 (L.centralDiff f) (a + n) = f (a + n) - f a := by
  have ht := centralTaylor_nat_of_steps L 1 f a n fun m hm r hr ↦ by
    have hm0 : m = 0 := by omega
    subst hm0
    simpa using hstep r hr
  dsimp only at ht
  have hfn : L.iterCentralDiff 1 f = L.centralDiff f :=
    funext fun w ↦ by
      rw [NonuniformLattice.iterCentralDiff_succ,
        show L.iterCentralDiff 0 f = f from funext (L.iterCentralDiff_zero f)]
  rw [hfn, Finset.sum_range_one] at ht
  simpa [sub_self, zero_div, add_zero, NonuniformLattice.iterCentralDiff_zero,
    latticeFactorial_zero] using ht

private lemma centralOp_boundary_eq_nablaOp (L : NonuniformLattice) (a : ℂ) (r : ℝ)
    (f : ℂ → ℂ) (j : ℕ) :
    let k := nablaCeilOrder (r : ℂ)
    let b := a + (r : ℂ) / 2
    centralOp L b ((j : ℂ) - k + r) f (a + ((k : ℂ) - 1 - j) / 2) =
      nablaOp L (-(r : ℂ) + k - j) ((j : ℂ) - k + r) (fun s ↦ f (s - 1 / 2)) b b := by
  intro k b
  rw [centralOp_eq_nablaOp]
  have hpt : a + ((k : ℂ) - 1 - j) / 2 + (((j : ℂ) - k + r) + 1) / 2 = b := by dsimp [b]; ring
  rw [hpt]
  by_cases hpos : 0 < (((j : ℂ) - k + r)).re
  · simp only [hpos, ↓reduceIte]
    congr 1; ring
  · have hle : (((j : ℂ) - k + r)).re ≤ 0 := not_lt.mp hpos
    simp only [hpos, ↓reduceIte]
    rw [nablaOp_of_re_nonpos L 0 hle, nablaOp_of_re_nonpos L _ hle]
    rcases eq_or_lt_of_le hle with heq0 | hlt0
    · have h0 : (j : ℂ) - k + r = 0 := by
        apply Complex.ext
        · simpa using heq0
        · simp
      rw [show -(r : ℂ) + k - j = 0 by linear_combination -h0]
    · have hne0 : -((j : ℂ) - k + r) ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [Complex.neg_re, Complex.zero_re] at hre
        linarith
      rw [nablaFracSum_self L 0 hne0, nablaFracSum_self L _ hne0]

private lemma nablaOp_boundary_eq_zero_of_not_nat (L : NonuniformLattice) (γ a : ℂ) {r : ℝ}
    (hr : 0 < r) (hlt_k : (r : ℂ).re < (nablaCeilOrder (r : ℂ) : ℝ))
    (H : ℂ → ℂ) (j : ℕ) :
    let k := nablaCeilOrder (r : ℂ)
    nablaOp L (γ + k - j) ((j : ℂ) - k + r) H a a = 0 := by
  intro k
  have hr_re : 0 < (r : ℂ).re := by simpa using hr
  have hr_lt : r < (k : ℝ) := by simpa [k] using hlt_k
  cases j with
  | zero =>
      simp only [Nat.cast_zero, sub_zero, zero_sub]
      have hle : (-(k : ℂ) + (r : ℂ)).re ≤ 0 := by
        simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.ofReal_re]; linarith
      rw [nablaOp_of_re_nonpos L _ hle]
      exact nablaFracSum_self L _ (fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re, Complex.ofReal_re,
          Complex.zero_re] at hre
        linarith) H a
  | succ m =>
      have hr_gt : (k : ℝ) - 1 < r := by simpa [k] using (nablaCeilOrder_spec hr_re).1
      have hre_pos : 0 < (((m + 1 : ℕ) : ℂ) - k + r).re := by
        simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.sub_re,
          Complex.natCast_re, Complex.one_re, Complex.ofReal_re]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hceil_m : nablaCeilOrder (((m + 1 : ℕ) : ℂ) - k + r) = m + 1 :=
        (nablaCeilOrder_eq_iff (Nat.succ_pos m)).mpr ⟨by
          simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Complex.add_re,
            Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.ofReal_re]; linarith, by
          simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Complex.add_re,
            Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.ofReal_re]; linarith⟩
      rw [nablaOp_of_re_pos L _ hre_pos, nablaRLDiff_def, hceil_m]
      exact iterNablaDiff_eq_zero_of_sub_zero L _ (m + 1) fun s _ ↦
        nablaFracSum_sub_nat_eq_zero L _ (fun h0 ↦ by
          have hre := congrArg Complex.re h0
          simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.sub_re,
            Complex.natCast_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
          linarith) H a s

private lemma centralOp_boundary_eq_zero_of_not_nat (L : NonuniformLattice) (a : ℂ) {r : ℝ}
    (hr : 0 < r) (hlt_k : (r : ℂ).re < (nablaCeilOrder (r : ℂ) : ℝ))
    (f : ℂ → ℂ) (j : ℕ) :
    let k := nablaCeilOrder (r : ℂ)
    centralOp L (a + (r : ℂ) / 2) ((j : ℂ) - k + r) f (a + ((k : ℂ) - 1 - j) / 2) = 0 := by
  have hop := centralOp_boundary_eq_nablaOp L a r f j
  dsimp only at hop ⊢
  rw [hop]
  exact nablaOp_boundary_eq_zero_of_not_nat L (-(r : ℂ)) (a + (r : ℂ) / 2) hr hlt_k _ j

private lemma centralFracSum_range_sum (L : NonuniformLattice) (b α : ℂ) (t : ℕ)
    (c : ℕ → ℂ) (g : ℕ → ℂ → ℂ) (z : ℂ) :
    centralFracSum L b α (fun w ↦ ∑ i ∈ Finset.range t, c i * g i w) z =
      ∑ i ∈ Finset.range t, c i * centralFracSum L b α (g i) z := by
  induction t with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      simpa using centralFracSum_const_mul L b α 0 (fun _ ↦ 0) z
  | succ t ih =>
      simp_rw [Finset.sum_range_succ]
      rw [centralFracSum_add, ih, centralFracSum_const_mul]

private lemma centralFracSum_centralGenPower_nat (L : NonuniformLattice) (w : ℂ) (j n : ℕ)
    {δ : ℂ} (hδ : 0 < δ.re)
    (huw : latticeNonPole L (2 * w + 1 + latticeAsym L))
    (huw_j : latticeNonPole L (2 * w + j + 1 + latticeAsym L))
    (huw_jδ : latticeNonPole L (2 * w + j + δ + 1 + latticeAsym L)) :
    let z := w + ((j : ℂ) + δ - 1) / 2 + (n + 1 : ℕ)
    centralFracSum L (w + (j : ℂ) / 2) δ
        (fun u ↦ centralGenPower L ((j : ℂ) - 1) u w (j : ℂ) / latticeFactorial L j) z =
      centralGenPower L ((j : ℂ) + δ - 1) z w ((j : ℂ) + δ) / latticeGamma L ((j : ℂ) + δ + 1) := by
  intro z
  have hδ_ne0 : δ ≠ 0 := fun h0 ↦ by simp [h0] at hδ
  have hre : 0 < ((j : ℂ) + δ).re := by
    rw [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hcongr : centralFracSum L (w + (j : ℂ) / 2) δ
      (fun u ↦ centralGenPower L ((j : ℂ) - 1) u w (j : ℂ) / latticeFactorial L j) z =
      centralFracSum L (w + (j : ℂ) / 2) δ (centralFracSum L w (j : ℂ) (fun _ ↦ 1)) z := by
    rw [centralFracSum_eq_nablaFracSum_zero, centralFracSum_eq_nablaFracSum_zero,
      show z - (δ - 1) / 2 = (w + (j : ℂ) / 2) + (n + 1 : ℕ) by dsimp [z]; push_cast; ring]
    refine nablaFracSum_congr_of_ne_zero L 0 hδ_ne0 fun s _ ↦ ?_
    rw [show w + (j : ℂ) / 2 + 1 + (s : ℂ) - 1 / 2 = w + ((j : ℂ) - 1) / 2 + (s + 1 : ℕ) by
      push_cast; ring, ← latticeGamma_natCast_add_one,
      ← centralFracSum_natCast_const_one L w j (s + 1)]
  have hcomp : centralFracSum L (w + (j : ℂ) / 2) δ (centralFracSum L w (j : ℂ) (fun _ ↦ 1)) z =
      centralFracSum L w ((j : ℂ) + δ) (fun _ ↦ 1) z := by
    refine centralFracSum_comp L w (j : ℂ) δ (fun _ ↦ 1) z ?_
    cases j with
    | zero => exact Or.inl (by simp)
    | succ r =>
        exact Or.inr (Or.inr ⟨latticeNonPole_natCast_succ L r, latticeNonPole_of_re_pos L hδ,
          latticeNonPole_of_re_pos L hre, by convert huw.shift_nat 1 using 1; push_cast; ring,
          huw_j, by simpa [add_assoc] using huw_jδ⟩)
  rw [hcongr, hcomp]
  exact centralFracSum_const_one L w ((j : ℂ) + δ) (n + 1) (latticeNonPole_of_re_pos L hre)
    huw (by simpa [add_assoc] using huw_jδ)

/-- Riemann–Liouville Central Fractional Taylor Formula (Proposition `\ref{ftaylorc}`,
eq. `\ref{p2}`, L2879–2904). -/
theorem centralFracTaylor_rl (L : NonuniformLattice) {α : ℝ} (hα : 0 < α)
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + α - (nablaCeilOrder (α : ℂ) : ℂ) + 2 + latticeAsym L)) :
    let k := nablaCeilOrder (α : ℂ)
    let z := a + ((α : ℂ) + 1) / 2 + n
    centralFracSum L a (α : ℂ) (centralRLDiff L (a + (α : ℂ) / 2) (α : ℂ) f) z =
      f z -
        ∑ j ∈ Finset.range k,
          centralOp L (a + (α : ℂ) / 2) ((j : ℂ) - k + α) f (a + ((k : ℂ) - 1 - j) / 2) *
            centralGenPower L ((α : ℂ) + j - k - 1) z (a + ((k : ℂ) - j) / 2) ((α : ℂ) - k + j) /
            latticeGamma L ((α : ℂ) - k + j + 1) := by
  intro k z
  set b := a + (α : ℂ) / 2
  let H : ℂ → ℂ := fun s ↦ f (s - 1 / 2)
  have hbase : a = b + (-(α : ℂ)) / 2 := by dsimp [b]; ring
  have hpt : z - ((α : ℂ) - 1 + -(α : ℂ)) / 2 = b + (n + 1 : ℕ) := by
    dsimp [z, b]; push_cast; ring
  have hinner : (fun u ↦ centralRLDiff L b (α : ℂ) f (u - 1 / 2 + -(α : ℂ) / 2)) =
      nablaRLDiff L (-(α : ℂ)) (α : ℂ) H b := by
    funext u
    rw [centralRLDiff_eq_nablaRLDiff,
      show u - 1 / 2 + -(α : ℂ) / 2 + ((α : ℂ) + 1) / 2 = u by ring]
  conv_lhs => rw [hbase]
  rw [centralFracSum_eq_nablaFracSum L (-(α : ℂ)) (α : ℂ) _ b z, hpt, hinner]
  have hft := nablaFracTaylor_rl L (-(α : ℂ)) hα H b n
    (by convert hu using 1; dsimp [b]; ring)
    (by convert huα using 1; dsimp [b]; ring)
  dsimp only at hft
  rw [hft, show H (b + (n + 1 : ℕ)) = f z by dsimp [H, b, z]; congr 1; push_cast; ring]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hop := centralOp_boundary_eq_nablaOp L a α f j
  dsimp only at hop
  have hpow : genPower L (-(α : ℂ) + α - 1) (b + (n + 1 : ℕ)) b ((α : ℂ) - k + j) =
      centralGenPower L ((α : ℂ) + j - k - 1) z (a + ((k : ℂ) - j) / 2) ((α : ℂ) - k + j) := by
    rw [centralGenPower_eq_genPower_shift L (-(α : ℂ) + α - 1)]
    congr 1 <;> [dsimp [z, b]; dsimp [b]] <;> (push_cast; ring)
  rw [← hop, hpow]

end CentralTaylor

/-! ## Section 8B: Mixed Operator Composition Laws (`\ref{p5}` and `\ref{p6}`) -/

section OperatorCompositions

/-- Proposition `\ref{p5}` (eq. `\ref{p5}`, L2906–2931, fractional orders renamed `p` and `r`) for
`0 < r ≤ p` (holds across both integer and non-integer `r > 0` with no boundary condition). -/
theorem centralFracSum_centralRLDiff_of_ge (L : NonuniformLattice) {p r : ℝ}
    (hr : 0 < r) (hrp : r ≤ p) (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (hur : latticeNonPole L (2 * a + r - (nablaCeilOrder (r : ℂ) : ℂ) + 2 + latticeAsym L))
    (hup : latticeNonPole L (2 * a + p + 1 + latticeAsym L)) :
    let k := nablaCeilOrder (r : ℂ)
    let z := a + ((p : ℂ) + 1) / 2 + n
    centralFracSum L a (p : ℂ) (centralRLDiff L (a + (r : ℂ) / 2) (r : ℂ) f) z =
      centralOp L (a + (r : ℂ) / 2) ((r : ℂ) - p) f z -
        ∑ j ∈ Finset.range k,
          centralOp L (a + (r : ℂ) / 2) ((j : ℂ) - k + r) f (a + ((k : ℂ) - 1 - j) / 2) *
            centralGenPower L ((p : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2) ((p : ℂ) - k + j) /
            latticeGamma L ((p : ℂ) - k + j + 1) := by
  intro k z
  rcases eq_or_lt_of_le hrp with rfl | hlt
  · rw [sub_self, centralOp_zero]
    have hft := centralFracTaylor_rl L hr f a n hu hur
    dsimp only at hft
    rw [hft]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; congr 1; ring
  · set b := a + (r : ℂ) / 2
    set δ : ℝ := p - r
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    have hδ_ne0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    have hu_r1 : latticeNonPole L (2 * a + r + 1 + latticeAsym L) := by
      have hk_pos : 1 ≤ k := nablaCeilOrder_pos (by simpa using hr)
      convert hur.shift_nat (k - 1) using 1
      rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring
    have hu_a2 : latticeNonPole L (2 * a + 2 + latticeAsym L) := by
      convert hu.shift_nat 1 using 1; push_cast; ring
    have hcomp := centralFracSum_comp_of_re_pos L a (r : ℂ) (δ : ℂ)
      (centralRLDiff L b (r : ℂ) f) z (by simpa using hr) (by simpa using hδ_pos)
      hu_a2 hu_r1 (by convert hup using 1; dsimp [δ]; push_cast; ring)
    rw [show (r : ℂ) + (δ : ℂ) = (p : ℂ) by dsimp [δ]; push_cast; ring] at hcomp
    rw [← hcomp]
    have hle_rp : (((r : ℂ) - p)).re ≤ 0 := by
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    rw [centralOp_of_re_nonpos L b hle_rp,
      show -((r : ℂ) - (p : ℂ)) = (δ : ℂ) by dsimp [δ]; push_cast; ring]
    have hz_nab : z - ((δ : ℂ) - 1) / 2 = b + (n + 1 : ℕ) := by
      dsimp [z, b, δ]; push_cast; ring
    let R : ℂ → ℂ := fun w ↦ f w -
      ∑ j ∈ Finset.range k,
        centralOp L b ((j : ℂ) - k + r) f (a + ((k : ℂ) - 1 - j) / 2) *
          (centralGenPower L ((r : ℂ) + j - k - 1) w (a + ((k : ℂ) - j) / 2)
            ((r : ℂ) - k + j) / latticeGamma L ((r : ℂ) - k + j + 1))
    have hcongr_sum : centralFracSum L b (δ : ℂ) (centralFracSum L a (r : ℂ)
        (centralRLDiff L b (r : ℂ) f)) z = centralFracSum L b (δ : ℂ) R z := by
      rw [centralFracSum_eq_nablaFracSum_zero, centralFracSum_eq_nablaFracSum_zero, hz_nab]
      refine nablaFracSum_congr_of_ne_zero L 0 hδ_ne0 fun s _ ↦ ?_
      have hw : b + 1 + (s : ℂ) - 1 / 2 = a + ((r : ℂ) + 1) / 2 + s := by dsimp [b]; ring
      rw [hw]
      have hft := centralFracTaylor_rl L hr f a s hu hur
      dsimp only at hft
      rw [hft]; dsimp [R, k, b]; simp_rw [mul_div_assoc]
    rw [hcongr_sum, centralFracSum_sub, centralFracSum_range_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hr_re : 0 < (r : ℂ).re := by simpa using hr
    rcases eq_or_lt_of_le (nablaCeilOrder_spec hr_re).2 with heq_k | hlt_k
    · have hrk : (r : ℂ) = (k : ℂ) := by exact_mod_cast heq_k
      set wj := a + ((k : ℂ) - j) / 2
      have hpow := centralFracSum_centralGenPower_nat L wj j n (δ := (δ : ℂ))
        (by simpa using hδ_pos)
        (by convert hu.shift_nat (k - j) using 1
            dsimp [wj]; rw [Nat.cast_sub (by omega : j ≤ k)]; ring)
        (by convert hu_r1 using 1; dsimp [wj]; rw [hrk]; ring)
        (by convert hup using 1; dsimp [wj, δ]; push_cast; rw [hrk]; ring)
      dsimp only at hpow
      rw [← show z = wj + ((j : ℂ) + δ - 1) / 2 + (n + 1 : ℕ) by
        dsimp [z, wj, δ]; push_cast; rw [hrk]; ring] at hpow
      have harg : (fun w ↦ centralGenPower L ((r : ℂ) + j - k - 1) w wj ((r : ℂ) - k + j) /
            latticeGamma L ((r : ℂ) - k + j + 1)) =
          fun w ↦ centralGenPower L ((j : ℂ) - 1) w wj (j : ℂ) / latticeFactorial L j := by
        funext w; rw [hrk, show (k : ℂ) + j - k - 1 = (j : ℂ) - 1 by ring,
          show (k : ℂ) - k + j = (j : ℂ) by ring,
          show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring, latticeGamma_natCast_add_one]
      rw [harg, show b = wj + (j : ℂ) / 2 by dsimp [b, wj]; rw [hrk]; ring, hpow,
        show (j : ℂ) + δ = (p : ℂ) - k + j by dsimp [δ]; push_cast; rw [hrk]; ring, mul_div_assoc]
    · rw [centralOp_boundary_eq_zero_of_not_nat L a hr hlt_k f j,
        zero_mul, zero_mul, zero_div]

/-- Proposition `\ref{p5}` for general `p > 0` and non-integer `r > 0` (covering `0 < p < r` as
well as `r ≤ p`, under the boundary guard when `r - p ∈ ℕ⁺`). -/
theorem centralFracSum_centralRLDiff_of_not_nat (L : NonuniformLattice) {p r : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hr_not_nat : (r : ℂ) ≠ (nablaCeilOrder (r : ℂ) : ℂ))
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (hur : latticeNonPole L (2 * a + r - (nablaCeilOrder (r : ℂ) : ℂ) + 2 + latticeAsym L))
    (hup : latticeNonPole L (2 * a + p + 1 + latticeAsym L))
    (hbdy : (∀ d : ℕ, ((r : ℂ) - (p : ℂ)) ≠ ((d + 1 : ℕ) : ℂ)) ∨
      nablaCeilOrder ((r : ℂ) - (p : ℂ)) ≤ n) :
    let k := nablaCeilOrder (r : ℂ)
    let z := a + ((p : ℂ) + 1) / 2 + n
    centralFracSum L a (p : ℂ) (centralRLDiff L (a + (r : ℂ) / 2) (r : ℂ) f) z =
      centralOp L (a + (r : ℂ) / 2) ((r : ℂ) - p) f z -
        ∑ j ∈ Finset.range k,
          centralOp L (a + (r : ℂ) / 2) ((j : ℂ) - k + r) f (a + ((k : ℂ) - 1 - j) / 2) *
            centralGenPower L ((p : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2) ((p : ℂ) - k + j) /
            latticeGamma L ((p : ℂ) - k + j + 1) := by
  intro k z
  by_cases hrp : r ≤ p
  · exact centralFracSum_centralRLDiff_of_ge L hr hrp f a n hu hur hup
  · have hlt : p < r := not_le.mp hrp
    set b := a + (r : ℂ) / 2
    let H : ℂ → ℂ := fun s ↦ f (s - 1 / 2)
    have hr_re : 0 < (r : ℂ).re := by simpa using hr
    have hlt_k : (r : ℂ).re < (k : ℝ) := lt_of_le_of_ne (nablaCeilOrder_spec hr_re).2
      fun h ↦ hr_not_nat (by
        apply Complex.ext
        · simpa [k] using h
        · simp)
    have hsum0 :
        (∑ j ∈ Finset.range k,
          centralOp L b ((j : ℂ) - k + r) f (a + ((k : ℂ) - 1 - j) / 2) *
            centralGenPower L ((p : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2) ((p : ℂ) - k + j) /
            latticeGamma L ((p : ℂ) - k + j + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [centralOp_boundary_eq_zero_of_not_nat L a hr hlt_k f j, zero_mul, zero_div]
    rw [hsum0, sub_zero]
    let g : ℂ → ℂ := nablaRLDiff L (-(r : ℂ)) (r : ℂ) H b
    have hH_eq : ∀ s : ℕ, nablaFracSum L (-(r : ℂ)) (r : ℂ) g b (b + (s + 1 : ℕ)) =
        H (b + (s + 1 : ℕ)) := by
      intro s
      have hft := nablaFracTaylor_rl L (-(r : ℂ)) hr H b s
        (by convert hu using 1; dsimp [b]; ring)
        (by convert hur using 1; dsimp [b]; ring)
      dsimp only at hft
      have hs0 : (∑ j ∈ Finset.range k,
          nablaOp L (-(r : ℂ) + k - j) ((j : ℂ) - k + r) H b b *
            genPower L (-(r : ℂ) + r - 1) (b + (s + 1 : ℕ)) b ((r : ℂ) - k + j) /
            latticeGamma L ((r : ℂ) - k + j + 1)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hop := centralOp_boundary_eq_nablaOp L a r f j
        dsimp only at hop
        rw [← hop, centralOp_boundary_eq_zero_of_not_nat L a hr hlt_k f j, zero_mul, zero_div]
      rw [hs0, sub_zero] at hft
      exact hft
    have hlhs : centralFracSum L a (p : ℂ) (centralRLDiff L b (r : ℂ) f) z =
        nablaFracSum L (-(r : ℂ)) (p : ℂ) g b (b + (n + 1 : ℕ)) := by
      have ha : a = b + (-(r : ℂ)) / 2 := by dsimp [b]; ring
      conv_lhs => rw [ha]
      rw [centralFracSum_eq_nablaFracSum L (-(r : ℂ)) (p : ℂ) _ b z,
        show z - ((p : ℂ) - 1 + -(r : ℂ)) / 2 = b + (n + 1 : ℕ) by dsimp [z, b]; push_cast; ring]
      congr 2; funext u
      rw [centralRLDiff_eq_nablaRLDiff,
        show u - 1 / 2 + -(r : ℂ) / 2 + ((r : ℂ) + 1) / 2 = u by ring]
    have hu_r1 : latticeNonPole L (2 * a + r + 1 + latticeAsym L) := by
      have hk_pos : 1 ≤ k := nablaCeilOrder_pos hr_re
      convert hur.shift_nat (k - 1) using 1
      rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring
    have h27 := nablaOp_nablaRLDiff_nablaFracSum L ((p : ℂ) - r) (α := r) (β := r - p)
      hr (sub_pos.mpr hlt) g b n
      (by convert hup using 1; dsimp [b]; ring)
      (by convert hu_r1 using 1; dsimp [b]; push_cast; ring)
      (by convert hu.shift_nat 1 using 1; dsimp [b]; push_cast; ring)
      (Or.inl fun d hd ↦ by
        have hre := congrArg Complex.re hd
        simp only [Complex.sub_re, Complex.ofReal_re, Nat.cast_add, Nat.cast_one,
          Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) d])
    dsimp only at h27
    have hneg_cond : (r - p) - r < 0 := by linarith
    simp only [hneg_cond, ↓reduceIte] at h27
    rw [show (p : ℂ) - r + ((r - p : ℝ) : ℂ) - r = -(r : ℂ) by push_cast; ring,
      show (((r - p : ℝ) : ℂ) - r) = -(p : ℂ) by push_cast; ring,
      nablaOp_neg_of_re_nonneg L _ (by simpa using hp.le)] at h27
    have hpos_rp : 0 < (((r : ℂ) - p)).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    rw [hlhs, ← h27, centralOp_of_re_pos L b hpos_rp,
      centralRLDiff_eq_nablaRLDiff,
      show z + (((r : ℂ) - p) + 1) / 2 = b + (n + 1 : ℕ) by dsimp [z, b]; push_cast; ring,
      show -((r : ℂ) - p) = (p : ℂ) - r by ring,
      show ((r - p : ℝ) : ℂ) = (r : ℂ) - p by push_cast; ring,
      nablaRLDiff_def, nablaRLDiff_def]
    set m := nablaCeilOrder ((r : ℂ) - p)
    refine iterNablaDiff_congr L ((p : ℂ) - r) m fun s hs ↦ ?_
    by_cases hsn : s ≤ n
    · rw [show b + ((n + 1 : ℕ) : ℂ) - (s : ℂ) = b + ((n - s + 1 : ℕ) : ℂ) by
        push_cast; rw [Nat.cast_sub hsn]; ring]
      by_cases hm0 : (m : ℂ) - ((r : ℂ) - p) = 0
      · rw [hm0, nablaFracSum_zero, nablaFracSum_zero]
        exact hH_eq (n - s)
      · refine nablaFracSum_congr_of_ne_zero L _ hm0 fun q _ ↦ ?_
        rw [show b + 1 + (q : ℂ) = b + ((q + 1 : ℕ) : ℂ) by push_cast; ring]
        exact hH_eq q
    · rcases hbdy with hnotnat | hmn
      · have hm_ne0 : (m : ℂ) - ((r : ℂ) - p) ≠ 0 := by
          intro h0
          have heq_m : (r : ℂ) - p = (m : ℂ) := (sub_eq_zero.mp h0).symm
          have hm_pos : 1 ≤ m := nablaCeilOrder_pos hpos_rp
          exact hnotnat (m - 1) (by
            rw [heq_m, show (m : ℂ) = ((m - 1 + 1 : ℕ) : ℂ) by congr 1; omega])
        rw [show b + ((n + 1 : ℕ) : ℂ) - (s : ℂ) = b - ((s - (n + 1) : ℕ) : ℂ) by
          push_cast; rw [Nat.cast_sub (by omega : n + 1 ≤ s)]; push_cast; ring,
          nablaFracSum_sub_nat_eq_zero L _ hm_ne0, nablaFracSum_sub_nat_eq_zero L _ hm_ne0]
      · omega

/-- Proposition `\ref{p6}` (eq. `\ref{p6}`, L2933–2958, fractional order renamed `p`) for integer
inner order `r = k ∈ ℕ`: holds unconditionally on `n ∈ ℕ` for any non-integer `p > 0`. -/
theorem centralRLDiff_iterCentralDiff (L : NonuniformLattice) (k : ℕ) {p : ℝ}
    (hp : 0 < p) (hneg_pk : latticeNonPole L (-((p : ℂ) + k)))
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu_lo : latticeNonPole L (2 * a - (nablaCeilOrder (p : ℂ) : ℂ) + 1 + latticeAsym L))
    (hu_p : latticeNonPole L (2 * a - p + 1 + latticeAsym L)) :
    let z := a - (p : ℂ) / 2 + 1 / 2 + n
    centralRLDiff L a (p : ℂ) (L.iterCentralDiff k f) z =
      centralRLDiff L (a + (k : ℂ) / 2) ((p : ℂ) + k) f z -
        ∑ j ∈ Finset.range k,
          L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) *
            centralGenPower L (-(p : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2)
              (-(p : ℂ) - k + j) /
            latticeGamma L (-(p : ℂ) - k + j + 1) := by
  intro z
  let F : ℂ → ℂ := fun s ↦ f (s - 1 / 2 + (k : ℂ) / 2)
  have hp_re : 0 < (p : ℂ).re := by simpa using hp
  have hpk_re : 0 < ((p : ℂ) + k).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  set m := nablaCeilOrder (p : ℂ)
  have hceil_pk : nablaCeilOrder ((p : ℂ) + k) = m + k := by
    have hs := nablaCeilOrder_spec hp_re
    have hm_pos : 1 ≤ m := nablaCeilOrder_pos hp_re
    refine (nablaCeilOrder_eq_iff (by omega)).mpr ⟨?_, ?_⟩
    · simp only [Nat.cast_add, Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
      linarith [show (m : ℝ) - 1 < p by simpa [m] using hs.1]
    · simp only [Nat.cast_add, Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
      linarith [show p ≤ (m : ℝ) by simpa [m] using hs.2]
  have hneg_p : latticeNonPole L (-(p : ℂ)) := by
    convert hneg_pk.shift_nat k using 1; ring
  have hlhs_conj : centralRLDiff L a (p : ℂ) (L.iterCentralDiff k f) z =
      nablaRLDiff L (-(p : ℂ)) (p : ℂ) (L.iterNablaDiff 0 k F) a (a + (n + 1 : ℕ)) := by
    rw [centralRLDiff_eq_nablaRLDiff,
      show z + ((p : ℂ) + 1) / 2 = a + (n + 1 : ℕ) by dsimp [z]; push_cast; ring]
    congr 2; funext u
    rw [iterCentralDiff_eq_iterNablaDiff L k f (((k : ℂ) - 1) / 2) (u - 1 / 2),
      show 2 * (((k : ℂ) - 1) / 2) - (k : ℂ) + 1 = 0 by ring,
      show u - 1 / 2 - ((k : ℂ) - 1) / 2 + (k : ℂ) / 2 = u by ring]
    congr 2; funext w; dsimp [F]; congr 1; ring
  have hrhs_conj : centralRLDiff L (a + (k : ℂ) / 2) ((p : ℂ) + k) f z =
      nablaRLDiff L (-(p : ℂ)) ((p : ℂ) + k) F a (a + (n + 1 : ℕ)) := by
    rw [centralRLDiff_eq_nablaRLDiff_shift L (k : ℂ) ((p : ℂ) + k) f a z,
      show (k : ℂ) - ((p : ℂ) + k) = -(p : ℂ) by ring,
      show z + (((p : ℂ) + k) + 1 - (k : ℂ)) / 2 = a + (n + 1 : ℕ) by dsimp [z]; push_cast; ring]
  have hdec1 := nablaRLDiff_eq_sum_add_caputo L (-(p : ℂ)) (p : ℂ) (L.iterNablaDiff 0 k F) a n
    hp_re (Or.inr hneg_p) hu_p (by convert hu_lo using 1; dsimp [m]; ring)
  have hdec2 := nablaRLDiff_eq_sum_add_caputo L (-(p : ℂ)) ((p : ℂ) + k) F a n
    hpk_re (Or.inr hneg_pk) hu_p
    (by rw [hceil_pk]; convert hu_lo using 1; push_cast; ring)
  dsimp only at hdec1 hdec2
  rw [hceil_pk] at hdec2
  have hcap_eq : nablaCaputoDiff L (-(p : ℂ)) (p : ℂ) (L.iterNablaDiff 0 k F) a (a + (n + 1 : ℕ)) =
      nablaCaputoDiff L (-(p : ℂ)) ((p : ℂ) + k) F a (a + (n + 1 : ℕ)) := by
    rw [nablaCaputoDiff_def, nablaCaputoDiff_def, hceil_pk,
      show nablaCeilOrder (p : ℂ) = m by rfl,
      show -(p : ℂ) + ((p : ℂ) + k) - ((m + k : ℕ) : ℂ) = -(p : ℂ) + p - m by push_cast; ring,
      show ((m + k : ℕ) : ℂ) - ((p : ℂ) + k) = (m : ℂ) - p by push_cast; ring]
    congr 1; funext w
    rw [iterNablaDiff_add_order L (-(p : ℂ) + p - m) m k F w,
      show -(p : ℂ) + p - (m : ℂ) + (m : ℂ) = 0 by ring]
  rw [Nat.add_comm m k, Finset.sum_range_add] at hdec2
  have htail_eq :
      (∑ i ∈ Finset.range m,
        L.iterNablaDiff (-(p : ℂ) + ((p : ℂ) + k) - ((k + i : ℕ) : ℂ)) (k + i) F a *
          genPower L (-(p : ℂ) - 1) (a + (n + 1 : ℕ)) a (-((p : ℂ) + k) + ((k + i : ℕ) : ℂ)) /
          latticeGamma L (-((p : ℂ) + k) + ((k + i : ℕ) : ℂ) + 1)) =
      ∑ i ∈ Finset.range m,
        L.iterNablaDiff (-(p : ℂ) + p - i) i (L.iterNablaDiff 0 k F) a *
          genPower L (-(p : ℂ) - 1) (a + (n + 1 : ℕ)) a (-(p : ℂ) + i) /
          latticeGamma L (-(p : ℂ) + i + 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiter : L.iterNablaDiff (-(p : ℂ) + ((p : ℂ) + k) - ((k + i : ℕ) : ℂ)) (k + i) F a =
        L.iterNablaDiff (-(p : ℂ) + p - i) i (L.iterNablaDiff 0 k F) a := by
      rw [Nat.add_comm k i, iterNablaDiff_add_order,
        show -(p : ℂ) + ((p : ℂ) + k) - ((i + k : ℕ) : ℂ) = -(p : ℂ) + p - i by push_cast; ring,
        show -(p : ℂ) + p - (i : ℂ) + (i : ℂ) = 0 by ring]
    rw [hiter, show -((p : ℂ) + k) + ((k + i : ℕ) : ℂ) = -(p : ℂ) + i by push_cast; ring]
  have hhead_eq :
      (∑ j ∈ Finset.range k,
        L.iterNablaDiff (-(p : ℂ) + ((p : ℂ) + k) - j) j F a *
          genPower L (-(p : ℂ) - 1) (a + (n + 1 : ℕ)) a (-((p : ℂ) + k) + j) /
          latticeGamma L (-((p : ℂ) + k) + j + 1)) =
      ∑ j ∈ Finset.range k,
        L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) *
          centralGenPower L (-(p : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2)
            (-(p : ℂ) - k + j) /
          latticeGamma L (-(p : ℂ) - k + j + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoeff : L.iterNablaDiff (-(p : ℂ) + ((p : ℂ) + k) - j) j F a =
        L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) := by
      rw [iterCentralDiff_eq_iterNablaDiff L j f (((k : ℂ) - 1) / 2) (a + ((k : ℂ) - 1 - j) / 2),
        show 2 * (((k : ℂ) - 1) / 2) - (j : ℂ) + 1 = -(p : ℂ) + ((p : ℂ) + k) - j by ring,
        show a + ((k : ℂ) - 1 - j) / 2 - ((k : ℂ) - 1) / 2 + (j : ℂ) / 2 = a by ring]
      congr 2; funext w; dsimp [F]; congr 1; ring
    have hpow : genPower L (-(p : ℂ) - 1) (a + (n + 1 : ℕ)) a (-((p : ℂ) + k) + j) =
        centralGenPower L (-(p : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2)
          (-(p : ℂ) - k + j) := by
      rw [centralGenPower_eq_genPower_shift L (-(p : ℂ) - 1),
        show -((p : ℂ) + k) + (j : ℂ) = -(p : ℂ) - k + j by ring]
      congr 1 <;> [dsimp [z]; skip] <;> (push_cast; ring)
    rw [hcoeff, hpow, show -((p : ℂ) + k) + (j : ℂ) + 1 = -(p : ℂ) - k + j + 1 by ring]
  rw [hlhs_conj, hrhs_conj, hdec1, hdec2, htail_eq, hhead_eq, ← hcap_eq]
  ring

/-- Proposition `\ref{p6}` (eq. `\ref{p6}`, L2933–2958) for non-integer inner order `r > 0`
(`r ≠ ⌈r⌉`) and arbitrary `p > 0` (under the boundary guard when `p ∈ ℕ⁺` or `p + r ∈ ℕ⁺`). -/
theorem centralRLDiff_centralRLDiff_of_not_nat (L : NonuniformLattice) {p r : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hr_not_nat : (r : ℂ) ≠ (nablaCeilOrder (r : ℂ) : ℂ))
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hup : latticeNonPole L (2 * a - p + 1 + latticeAsym L))
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (hur : latticeNonPole L (2 * a + r - (nablaCeilOrder (r : ℂ) : ℂ) + 2 + latticeAsym L))
    (hu2 : latticeNonPole L (2 * a + 2 + latticeAsym L))
    (hbdy_p : (∀ d : ℕ, (p : ℂ) ≠ ((d + 1 : ℕ) : ℂ)) ∨ nablaCeilOrder (p : ℂ) ≤ n)
    (hbdy_pr : ((p : ℂ) + r ≠ (nablaCeilOrder ((p : ℂ) + r) : ℂ)) ∨
      nablaCeilOrder ((p : ℂ) + r) ≤ n) :
    let k := nablaCeilOrder (r : ℂ)
    let z := a - (p : ℂ) / 2 + 1 / 2 + n
    centralRLDiff L a (p : ℂ) (centralRLDiff L (a + (r : ℂ) / 2) (r : ℂ) f) z =
      centralRLDiff L (a + (r : ℂ) / 2) ((p : ℂ) + r) f z -
        ∑ j ∈ Finset.range k,
          centralOp L (a + (r : ℂ) / 2) ((j : ℂ) - k + r) f (a + ((k : ℂ) - 1 - j) / 2) *
            centralGenPower L (-(p : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2)
              (-(p : ℂ) - k + j) /
            latticeGamma L (-(p : ℂ) - k + j + 1) := by
  intro k z
  have hr_re : 0 < (r : ℂ).re := by simpa using hr
  have hlt_k : (r : ℂ).re < (k : ℝ) := lt_of_le_of_ne (nablaCeilOrder_spec hr_re).2
    fun h ↦ hr_not_nat (by
      apply Complex.ext
      · simpa [k] using h
      · simp)
  have hsum0 :
      (∑ j ∈ Finset.range k,
        centralOp L (a + (r : ℂ) / 2) ((j : ℂ) - k + r) f (a + ((k : ℂ) - 1 - j) / 2) *
          centralGenPower L (-(p : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2)
            (-(p : ℂ) - k + j) /
          latticeGamma L (-(p : ℂ) - k + j + 1)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [centralOp_boundary_eq_zero_of_not_nat L a hr hlt_k f j, zero_mul, zero_div]
  rw [hsum0, sub_zero]
  let F : ℂ → ℂ := fun s ↦ f (s - 1 / 2 + (r : ℂ) / 2)
  let g : ℂ → ℂ := nablaRLDiff L 0 (r : ℂ) F a
  have hF_eq : ∀ s : ℕ, nablaFracSum L 0 (r : ℂ) g a (a + (s + 1 : ℕ)) = F (a + (s + 1 : ℕ)) := by
    intro s
    have hft := nablaFracTaylor_rl L 0 hr F a s (by convert hu using 1; ring)
      (by convert hur using 1; ring)
    dsimp only at hft
    have hs0 : (∑ j ∈ Finset.range k,
        nablaOp L (0 + k - j) ((j : ℂ) - k + r) F a a *
          genPower L (0 + r - 1) (a + (s + 1 : ℕ)) a ((r : ℂ) - k + j) /
          latticeGamma L ((r : ℂ) - k + j + 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [nablaOp_boundary_eq_zero_of_not_nat L 0 a hr hlt_k F j, zero_mul, zero_div]
    rw [hs0, sub_zero] at hft
    exact hft
  have hlhs : centralRLDiff L a (p : ℂ) (centralRLDiff L (a + (r : ℂ) / 2) (r : ℂ) f) z =
      nablaRLDiff L (-(p : ℂ)) (p : ℂ) g a (a + (n + 1 : ℕ)) := by
    rw [centralRLDiff_eq_nablaRLDiff,
      show z + ((p : ℂ) + 1) / 2 = a + (n + 1 : ℕ) by dsimp [z]; push_cast; ring]
    congr 2; funext u
    rw [centralRLDiff_eq_nablaRLDiff_shift L (r : ℂ) (r : ℂ) f a (u - 1 / 2),
      sub_self, show u - 1 / 2 + ((r : ℂ) + 1 - (r : ℂ)) / 2 = u by ring]
  have hrhs : centralRLDiff L (a + (r : ℂ) / 2) ((p : ℂ) + r) f z =
      nablaRLDiff L (-(p : ℂ)) ((p : ℂ) + r) F a (a + (n + 1 : ℕ)) := by
    rw [centralRLDiff_eq_nablaRLDiff_shift L (r : ℂ) ((p : ℂ) + r) f a z,
      show (r : ℂ) - ((p : ℂ) + r) = -(p : ℂ) by ring,
      show z + (((p : ℂ) + r) + 1 - (r : ℂ)) / 2 = a + (n + 1 : ℕ) by dsimp [z]; push_cast; ring]
  have hu_r1 : latticeNonPole L (2 * a + r + 1 + latticeAsym L) := by
    have hk_pos : 1 ≤ k := nablaCeilOrder_pos hr_re
    convert hur.shift_nat (k - 1) using 1
    rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring
  have h27 := nablaOp_nablaRLDiff_nablaFracSum L (-(p : ℂ)) (α := r) (β := p + r)
    hr (by linarith) g a n hup
    (by convert hu_r1 using 1; push_cast; ring)
    (by convert hu2 using 1; push_cast; ring)
    (by
      have heq_p : (((p + r : ℝ) : ℂ) - (r : ℂ)) = (p : ℂ) := by push_cast; ring
      rw [heq_p]
      exact hbdy_p.imp id Or.inl)
  dsimp only at h27
  have hnot_neg : ¬ ((p + r) - r < 0) := by linarith
  simp only [hnot_neg, ↓reduceIte] at h27
  rw [show -(p : ℂ) + ((p + r : ℝ) : ℂ) - r = 0 by push_cast; ring,
    show (((p + r : ℝ) : ℂ) - r) = (p : ℂ) by push_cast; ring,
    nablaOp_of_re_pos L _ (by simpa using hp),
    show ((p + r : ℝ) : ℂ) = (p : ℂ) + r by push_cast; ring] at h27
  rw [hlhs, hrhs, ← h27, nablaRLDiff_def, nablaRLDiff_def]
  set m := nablaCeilOrder ((p : ℂ) + r)
  refine iterNablaDiff_congr L (-(p : ℂ)) m fun s hs ↦ ?_
  by_cases hsn : s ≤ n
  · rw [show a + ((n + 1 : ℕ) : ℂ) - (s : ℂ) = a + ((n - s + 1 : ℕ) : ℂ) by
      push_cast; rw [Nat.cast_sub hsn]; ring]
    by_cases hm0 : (m : ℂ) - ((p : ℂ) + r) = 0
    · rw [hm0, nablaFracSum_zero, nablaFracSum_zero]; exact hF_eq (n - s)
    · refine nablaFracSum_congr_of_ne_zero L _ hm0 fun q _ ↦ ?_
      rw [show a + 1 + (q : ℂ) = a + ((q + 1 : ℕ) : ℂ) by push_cast; ring]
      exact hF_eq q
  · rcases hbdy_pr with hnotnat | hmn
    · have hm_ne0 : (m : ℂ) - ((p : ℂ) + r) ≠ 0 :=
        fun h0 ↦ hnotnat (sub_eq_zero.mp h0).symm
      rw [show a + ((n + 1 : ℕ) : ℂ) - (s : ℂ) = a - ((s - (n + 1) : ℕ) : ℂ) by
        push_cast; rw [Nat.cast_sub (by omega : n + 1 ≤ s)]; push_cast; ring,
        nablaFracSum_sub_nat_eq_zero L _ hm_ne0, nablaFracSum_sub_nat_eq_zero L _ hm_ne0]
    · omega

private lemma iterCentralDiff_add (L : NonuniformLattice) (m k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    L.iterCentralDiff m (L.iterCentralDiff k f) z = L.iterCentralDiff (m + k) f z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
      rw [NonuniformLattice.iterCentralDiff_succ, show m + 1 + k = (m + k) + 1 by omega,
        NonuniformLattice.iterCentralDiff_succ,
        show L.iterCentralDiff m (L.iterCentralDiff k f) = L.iterCentralDiff (m + k) f from
          funext ih]

private lemma centralFracSum_iterCentralDiff_nat (L : NonuniformLattice) {d k : ℕ} (hdk : d < k)
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ) (hu : latticeNonPole L (2 * a + 1 + latticeAsym L)) :
    let z := a + ((d : ℂ) + 1) / 2 + n
    centralFracSum L a (d : ℂ) (L.iterCentralDiff k f) z =
      centralOp L (a + (k : ℂ) / 2) ((k : ℂ) - d) f z -
        ∑ j ∈ Finset.range k,
          L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) *
            centralGenPower L ((d : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2) ((d : ℂ) - k + j) /
            latticeGamma L ((d : ℂ) - k + j + 1) := by
  intro z; set m := k - d; have hmk : m + d = k := by omega
  have hfn : L.iterCentralDiff k f = L.iterCentralDiff d (L.iterCentralDiff m f) :=
    funext fun w ↦ by rw [iterCentralDiff_add, Nat.add_comm d m, hmk]
  have ht := centralTaylor_nat L d (L.iterCentralDiff m f) a (n + 1) hu
  dsimp only at ht
  rw [← show z = a + ((d : ℂ) - 1) / 2 + ((n + 1 : ℕ) : ℂ) by dsimp [z]; push_cast; ring] at ht
  rw [hfn, ht, show (k : ℂ) - d = (m : ℂ) by rw [← hmk]; push_cast; ring, centralOp_natCast,
    ← hmk, Finset.sum_range_add]
  have h0 : (∑ j ∈ Finset.range m,
      L.iterCentralDiff j f (a + ((((m + d : ℕ) : ℂ) - 1 - j) / 2)) *
        centralGenPower L ((d : ℂ) - ((m + d : ℕ) : ℂ) + j - 1) z
          (a + ((((m + d : ℕ) : ℂ) - j) / 2)) ((d : ℂ) - ((m + d : ℕ) : ℂ) + j) /
        latticeGamma L ((d : ℂ) - ((m + d : ℕ) : ℂ) + j + 1)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjm : j < m := Finset.mem_range.mp hj
      rw [show (d : ℂ) - ((m + d : ℕ) : ℂ) + j + 1 = -(((m - 1 - j : ℕ) : ℂ)) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring,
        latticeGamma_neg_nat_eq_zero, div_zero]
  rw [h0, zero_add]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [iterCentralDiff_add, Nat.add_comm i m,
      show (((m + d : ℕ) : ℂ) - 1 - ((m + i : ℕ) : ℂ)) = (d : ℂ) - 1 - i by push_cast; ring,
      show (((m + d : ℕ) : ℂ) - ((m + i : ℕ) : ℂ)) = (d : ℂ) - i by push_cast; ring,
      show (d : ℂ) - ((m + d : ℕ) : ℂ) + ((m + i : ℕ) : ℂ) = (i : ℂ) by push_cast; ring,
      show (i : ℂ) + 1 = ((i + 1 : ℕ) : ℂ) by push_cast; ring, latticeGamma_natCast_add_one]; ring

/-- Proposition 50 (Eq. (137), L2906–2931) for integer inner order `r = k ∈ ℕ` and arbitrary
`p > 0` (covering both `0 < p < k` and `k ≤ p` unconditionally on `n ∈ ℕ`). -/
theorem centralFracSum_iterCentralDiff (L : NonuniformLattice) (k : ℕ) {p : ℝ} (hp : 0 < p)
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (hup : latticeNonPole L (2 * a + p + 1 + latticeAsym L)) :
    let z := a + ((p : ℂ) + 1) / 2 + n
    centralFracSum L a (p : ℂ) (L.iterCentralDiff k f) z =
      centralOp L (a + (k : ℂ) / 2) ((k : ℂ) - p) f z -
        ∑ j ∈ Finset.range k,
          L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) *
            centralGenPower L ((p : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2) ((p : ℂ) - k + j) /
            latticeGamma L ((p : ℂ) - k + j + 1) := by
  intro z
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [show L.iterCentralDiff 0 f = f from funext (L.iterCentralDiff_zero f)]
    simp [centralOp_neg_of_re_nonneg L a (show 0 ≤ (p : ℂ).re by simpa using hp.le)]
  · by_cases hkp : (k : ℝ) ≤ p
    · have hge := centralFracSum_centralRLDiff_of_ge L (Nat.cast_pos.mpr hk_pos) hkp f a n hu
        (by rw [Complex.ofReal_natCast, nablaCeilOrder_natCast]
            convert hu.shift_nat 1 using 1; push_cast; ring) hup
      dsimp only at hge
      rw [Complex.ofReal_natCast, nablaCeilOrder_natCast,
        show centralRLDiff L (a + (k : ℂ) / 2) (k : ℂ) f = L.iterCentralDiff k f from
          funext (centralRLDiff_natCast L _ k f)] at hge
      simpa only [sub_add_cancel, centralOp_natCast] using hge
    · have hlt : p < k := not_le.mp hkp
      set q : ℝ := k - p; have hq_pos : 0 < q := sub_pos.mpr hlt
      have hq_re : 0 < (q : ℂ).re := by simpa using hq_pos
      set m := nablaCeilOrder (q : ℂ)
      have hm_lo : (m : ℝ) - 1 < q := by simpa [m] using (nablaCeilOrder_spec hq_re).1
      have hm_hi : q ≤ m := by simpa [m] using (nablaCeilOrder_spec hq_re).2
      have hm_le_k : m ≤ k := by
        by_contra hgt; have : (k : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : k + 1 ≤ m)
        linarith
      set d : ℕ := k - m
      have hmd : m + d = k := by omega
      set δ : ℝ := (m : ℝ) - q
      have hδ_eq : δ = p - d := by dsimp [δ, q]; rw [← hmd]; push_cast; ring
      rcases eq_or_lt_of_le (sub_nonneg.mpr hm_hi) with hδ0 | hδ_pos
      · have hpd_c : (p : ℂ) = (d : ℂ) := by exact_mod_cast (by linarith : p = d)
        have ht := centralFracSum_iterCentralDiff_nat L
          (by exact_mod_cast (by linarith : (d : ℝ) < k)) f a n hu
        dsimp only [z] at ht ⊢; simpa only [hpd_c] using ht
      · have hδ_re : 0 < (δ : ℂ).re := by simpa [δ] using hδ_pos
        have hδ_ne0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < δ from hδ_pos).ne'
        set a₁ := a + (d : ℂ) / 2
        have hcomp : centralFracSum L a₁ (δ : ℂ)
            (centralFracSum L a (d : ℂ) (L.iterCentralDiff k f)) z =
            centralFracSum L a (p : ℂ) (L.iterCentralDiff k f) z := by
          rw [show (p : ℂ) = (d : ℂ) + δ by rw [hδ_eq]; push_cast; ring]
          refine centralFracSum_comp L a (d : ℂ) (δ : ℂ) _ z ?_
          cases hd : d with
          | zero => exact Or.inl (by simp)
          | succ d' =>
              exact Or.inr (Or.inr ⟨latticeNonPole_natCast_succ L d',
                latticeNonPole_of_re_pos L hδ_re,
                latticeNonPole_of_re_pos L (by rw [show ((d' + 1 : ℕ) : ℂ) + δ = (p : ℂ) by
                  rw [← hd, hδ_eq]; push_cast; ring]; simpa using hp),
                by convert hu.shift_nat 1 using 1; push_cast; ring,
                by convert hu.shift_nat (d' + 1) using 1; push_cast; ring,
                by convert hup using 1; rw [← hd, hδ_eq]; push_cast; ring⟩)
        have hz_a1 : z - ((δ : ℂ) - 1) / 2 = a₁ + (n + 1 : ℕ) := by
          dsimp [z, a₁]; rw [hδ_eq]; push_cast; ring
        have hcongr_t : centralFracSum L a₁ (δ : ℂ)
            (centralFracSum L a (d : ℂ) (L.iterCentralDiff k f)) z =
            centralFracSum L a₁ (δ : ℂ)
              (fun w ↦ L.iterCentralDiff m f w - ∑ i ∈ Finset.range d,
                L.iterCentralDiff (m + i) f (a + ((d : ℂ) - 1 - i) / 2) *
                  (centralGenPower L ((i : ℂ) - 1) w (a + ((d : ℂ) - i) / 2) (i : ℂ) /
                    latticeFactorial L i)) z := by
          rw [centralFracSum_eq_nablaFracSum_zero, centralFracSum_eq_nablaFracSum_zero, hz_a1]
          refine nablaFracSum_congr_of_ne_zero L 0 hδ_ne0 fun s _ ↦ ?_
          have hfn : L.iterCentralDiff k f = L.iterCentralDiff d (L.iterCentralDiff m f) :=
            funext fun w ↦ by rw [iterCentralDiff_add, Nat.add_comm d m, hmd]
          have ht := centralTaylor_nat L d (L.iterCentralDiff m f) a (s + 1) hu
          dsimp only at ht
          rw [show a₁ + 1 + (s : ℂ) - 1 / 2 = a + ((d : ℂ) - 1) / 2 + (s + 1 : ℕ) by
            dsimp [a₁]; push_cast; ring, hfn, ht]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iterCentralDiff_add, Nat.add_comm i m]; ring
        set b₀ := a + (p : ℂ) / 2
        let F : ℂ → ℂ := fun w ↦ f (w + ((q : ℂ) - 1) / 2)
        have hnegq : latticeNonPole L (-(q : ℂ)) := fun r ↦ by
          have hne : -q + (r : ℝ) ≠ 0 := fun h0 ↦ by
            have hr1 : m ≤ r + 1 := by exact_mod_cast (by linarith : (m : ℝ) ≤ (r : ℝ) + 1)
            have hr2 : r < m := by exact_mod_cast (by linarith : (r : ℝ) < m)
            have hm_eq : m = r + 1 := by omega
            have : (m : ℝ) - 1 = (r : ℝ) := by rw [hm_eq]; push_cast; ring
            linarith
          simpa [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_natCast] using
            latticeNum_ofReal_ne_zero L hne
        have hcap_rel := nablaRLDiff_eq_sum_add_caputo L 0 (q : ℂ) F b₀ n hq_re (Or.inr hnegq)
          (by convert hup using 1; dsimp [b₀]; ring)
          (by rw [show nablaCeilOrder (q : ℂ) = m from rfl]
              convert hu.shift_nat d using 1; dsimp [b₀, q]; rw [← hmd]; push_cast; ring)
        dsimp only at hcap_rel
        have hrl_eq : centralOp L (a + (k : ℂ) / 2) ((k : ℂ) - p) f z =
            nablaRLDiff L 0 (q : ℂ) F b₀ (b₀ + (n + 1 : ℕ)) := by
          rw [show (k : ℂ) - p = (q : ℂ) by dsimp [q]; push_cast; ring,
            centralOp_of_re_pos L _ hq_re,
            show a + (k : ℂ) / 2 = b₀ + (q : ℂ) / 2 by dsimp [b₀, q]; push_cast; ring,
            centralRLDiff_eq_nablaRLDiff_shift L (q : ℂ) (q : ℂ) f b₀ z, sub_self,
            show z + ((q : ℂ) + 1 - q) / 2 = b₀ + (n + 1 : ℕ) by dsimp [z, b₀]; push_cast; ring]
          congr 2; funext u; dsimp [F]; congr 1; ring
        have hcap_eq : centralFracSum L a₁ (δ : ℂ) (L.iterCentralDiff m f) z =
            nablaCaputoDiff L 0 (q : ℂ) F b₀ (b₀ + (n + 1 : ℕ)) := by
          have hc := centralCaputoDiff_eq_nablaCaputoDiff L (a + (k : ℂ) / 2) (q : ℂ) f z
          rw [centralCaputoDiff_def,
            show a + (k : ℂ) / 2 - (nablaCeilOrder (q : ℂ) : ℂ) / 2 = a₁ by
              dsimp [a₁, m]; rw [← hmd]; push_cast; ring,
            show (nablaCeilOrder (q : ℂ) : ℂ) - q = (δ : ℂ) by dsimp [δ, m]; push_cast; ring,
            show a + (k : ℂ) / 2 - (q : ℂ) / 2 = b₀ by dsimp [b₀, q]; push_cast; ring,
            show z + 1 / 2 = b₀ + (n + 1 : ℕ) by dsimp [z, b₀]; push_cast; ring] at hc; exact hc
        have hhead : (∑ j ∈ Finset.range m,
            L.iterNablaDiff (0 + (q : ℂ) - j) j F b₀ *
              genPower L (0 - 1) (b₀ + (n + 1 : ℕ)) b₀ (-(q : ℂ) + j) /
              latticeGamma L (-(q : ℂ) + j + 1)) =
            ∑ j ∈ Finset.range m, L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) *
              centralGenPower L ((p : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2)
                ((p : ℂ) - k + j) / latticeGamma L ((p : ℂ) - k + j + 1) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [show L.iterNablaDiff (0 + (q : ℂ) - j) j F b₀ =
                L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) by
              rw [iterCentralDiff_eq_iterNablaDiff L j f (((q : ℂ) - 1) / 2) _,
                show 2 * (((q : ℂ) - 1) / 2) - j + 1 = 0 + (q : ℂ) - j by ring,
                show a + ((k : ℂ) - 1 - j) / 2 - ((q : ℂ) - 1) / 2 + (j : ℂ) / 2 = b₀ by
                  dsimp [b₀, q]; push_cast; ring],
              show genPower L (0 - 1) (b₀ + (n + 1 : ℕ)) b₀ (-(q : ℂ) + j) =
                centralGenPower L ((p : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2)
                  ((p : ℂ) - k + j) by
                rw [centralGenPower_eq_genPower_shift L (0 - 1),
                  show -(q : ℂ) + j = (p : ℂ) - k + j by dsimp [q]; push_cast; ring]
                congr 1 <;> [dsimp [z, b₀]; dsimp [b₀]] <;> (push_cast; ring),
              show -(q : ℂ) + j + 1 = (p : ℂ) - k + j + 1 by dsimp [q]; push_cast; ring]
        have htail : (∑ i ∈ Finset.range d,
            L.iterCentralDiff (m + i) f (a + ((d : ℂ) - 1 - i) / 2) *
              centralFracSum L a₁ (δ : ℂ)
                (fun w ↦ centralGenPower L ((i : ℂ) - 1) w (a + ((d : ℂ) - i) / 2) (i : ℂ) /
                  latticeFactorial L i) z) =
            ∑ i ∈ Finset.range d,
              L.iterCentralDiff (m + i) f (a + ((k : ℂ) - 1 - ((m + i : ℕ) : ℂ)) / 2) *
                centralGenPower L ((p : ℂ) - k + ((m + i : ℕ) : ℂ) - 1) z
                  (a + ((k : ℂ) - ((m + i : ℕ) : ℂ)) / 2) ((p : ℂ) - k + ((m + i : ℕ) : ℂ)) /
                latticeGamma L ((p : ℂ) - k + ((m + i : ℕ) : ℂ) + 1) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hid : i < d := Finset.mem_range.mp hi; set wi := a + ((d : ℂ) - i) / 2
            have hpow := centralFracSum_centralGenPower_nat L wi i n hδ_re
              (by convert hu.shift_nat (d - i) using 1
                  dsimp [wi]; rw [Nat.cast_sub (by omega : i ≤ d)]; ring)
              (by convert hu.shift_nat d using 1; dsimp [wi]; ring)
              (by convert hup using 1; dsimp [wi]; rw [hδ_eq]; push_cast; ring)
            dsimp only at hpow
            rw [← show z = wi + ((i : ℂ) + δ - 1) / 2 + (n + 1 : ℕ) by
              dsimp [z, wi]; rw [hδ_eq]; push_cast; ring] at hpow
            rw [show a₁ = wi + (i : ℂ) / 2 by dsimp [a₁, wi]; ring, hpow,
              show (i : ℂ) + δ = (p : ℂ) - k + ((m + i : ℕ) : ℂ) by
                rw [hδ_eq, ← hmd]; push_cast; ring,
              show a + ((d : ℂ) - 1 - i) / 2 = a + ((k : ℂ) - 1 - ((m + i : ℕ) : ℂ)) / 2 by
                rw [← hmd]; push_cast; ring,
              show wi = a + ((k : ℂ) - ((m + i : ℕ) : ℂ)) / 2 by
                dsimp [wi]; rw [← hmd]; push_cast; ring, mul_div_assoc]
        rw [hhead] at hcap_rel
        rw [← hcomp, hcongr_t, centralFracSum_sub, centralFracSum_range_sum, hcap_eq, htail,
          hrl_eq, hcap_rel, show Finset.range k = Finset.range (m + d) by rw [hmd],
          Finset.sum_range_add]; ring

/-- Proposition 51 (Eq. (138), L2933–2958) for integer orders `p = m ∈ ℕ` and `r = k ∈ ℕ`:
`δ₀^m (δ₀^k f) = δ₀^{m+k} f` unconditionally, with every boundary term vanishing via
`1 / [Γ(-m - k + j + 1)]_L = 0`. -/
theorem centralRLDiff_iterCentralDiff_nat (L : NonuniformLattice) (m k : ℕ)
    (f : ℂ → ℂ) (a z : ℂ) :
    centralRLDiff L a (m : ℂ) (L.iterCentralDiff k f) z =
      centralRLDiff L (a + (k : ℂ) / 2) ((m : ℂ) + k) f z -
        ∑ j ∈ Finset.range k,
          L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) *
            centralGenPower L (-(m : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2)
              (-(m : ℂ) - k + j) /
            latticeGamma L (-(m : ℂ) - k + j + 1) := by
  rw [centralRLDiff_natCast, show (m : ℂ) + k = ((m + k : ℕ) : ℂ) by push_cast; rfl,
    centralRLDiff_natCast, iterCentralDiff_add]
  have hsum0 : (∑ j ∈ Finset.range k,
      L.iterCentralDiff j f (a + ((k : ℂ) - 1 - j) / 2) *
        centralGenPower L (-(m : ℂ) - k + j - 1) z (a + ((k : ℂ) - j) / 2)
          (-(m : ℂ) - k + j) /
        latticeGamma L (-(m : ℂ) - k + j + 1)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjk : j < k := Finset.mem_range.mp hj
      rw [show -(m : ℂ) - k + j + 1 = -(((m + k - 1 - j : ℕ) : ℂ)) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring,
        latticeGamma_neg_nat_eq_zero, div_zero]
  rw [hsum0, sub_zero]

end OperatorCompositions

/-! ## Section 8B: Caputo Relations and Sequential Fractional Taylor Series -/

section CaputoAndSequential

/-- Relationship between Caputo and Riemann–Liouville central fractional differences
(Proposition `\ref{relation}`, L2963–2983, including the `j = 0` boundary term). -/
theorem centralCaputoDiff_eq_centralRLDiff_sub_taylor (L : NonuniformLattice) (a α : ℂ)
    (f : ℂ → ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hα_pole : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L ((nablaCeilOrder α : ℂ) - α))
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (hu_all : α ≠ (nablaCeilOrder α : ℂ) ∨
      ∀ r < nablaCeilOrder α, ∀ s < nablaCeilOrder α,
        bwdDiff (L.shift (r : ℂ)) (a + (n + 1 : ℕ) - s) ≠ 0)
    (huα : latticeNonPole L (2 * a + α - (nablaCeilOrder α : ℂ) + 1 + latticeAsym L)) :
    let m := nablaCeilOrder α
    let z := a + 1 / 2 + n
    centralCaputoDiff L (a + α / 2) α f z =
      centralRLDiff L (a + α / 2) α
        (fun w ↦ f w -
          ∑ j ∈ Finset.range m,
            (L.iterCentralDiff j f (a + (α - 1 - j) / 2) / latticeFactorial L j) *
              centralGenPower L ((j : ℂ) - 1) w (a + (α - j) / 2) (j : ℂ)) z := by
  intro m z
  let F : ℂ → ℂ := fun u ↦ f (u + (α - 1) / 2)
  rw [centralCaputoDiff_eq_nablaCaputoDiff,
    show a + α / 2 - α / 2 = a by ring,
    show z + 1 / 2 = a + (n + 1 : ℕ) by dsimp [z]; push_cast; ring,
    nablaCaputoDiff_eq_nablaRLDiff_sub_taylor L 0 α F a n hα hα_pole
      (by convert hu using 1; ring)
      (by simpa [zero_add] using hu_all)
      (by convert huα using 1; ring),
    centralRLDiff_eq_nablaRLDiff_shift L α α _ a z,
    sub_self, show z + (α + 1 - α) / 2 = a + (n + 1 : ℕ) by dsimp [z]; push_cast; ring]
  congr 2; funext u
  have hFu : F u = f (u - 1 / 2 + α / 2) := by dsimp [F]; congr 1; ring
  rw [hFu]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoeff : L.iterNablaDiff (0 + α - j) j F a =
      L.iterCentralDiff j f (a + (α - 1 - j) / 2) := by
    rw [iterCentralDiff_eq_iterNablaDiff L j f ((α - 1) / 2) (a + (α - 1 - j) / 2),
      show 2 * ((α - 1) / 2) - (j : ℂ) + 1 = 0 + α - j by ring,
      show a + (α - 1 - j) / 2 - (α - 1) / 2 + (j : ℂ) / 2 = a by ring]
  have hpow : genPower L (0 + α - 1) u a (j : ℂ) =
      centralGenPower L ((j : ℂ) - 1) (u - 1 / 2 + α / 2) (a + (α - j) / 2) (j : ℂ) := by
    rw [centralGenPower_eq_genPower_shift L (0 + α - 1)]
    congr 1 <;> ring
  rw [hcoeff, hpow, latticeGamma_natCast_add_one]

/-- Caputo Central Fractional Taylor Formula (Proposition `\ref{fractaylorc}`, eq. `\ref{p4}`,
L3014–3033, including the `j = 0` boundary term). -/
theorem centralFracTaylor_caputo (L : NonuniformLattice) (a α : ℂ) (f : ℂ → ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hα_pole : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L ((nablaCeilOrder α : ℂ) - α))
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + α - (nablaCeilOrder α : ℂ) + 1 + latticeAsym L)) :
    let m := nablaCeilOrder α
    let z := a + (α - 1) / 2 + n
    centralFracSum L a α (centralCaputoDiff L (a + α / 2) α f) z =
      f z -
        ∑ j ∈ Finset.range m,
          (L.iterCentralDiff j f (a + (α - 1 - j) / 2) / latticeFactorial L j) *
            centralGenPower L ((j : ℂ) - 1) z (a + (α - j) / 2) (j : ℂ) := by
  intro m z
  let F : ℂ → ℂ := fun u ↦ f (u + (α - 1) / 2)
  have hinner : (fun u ↦ centralCaputoDiff L (a + α / 2) α f (u - 1 / 2)) =
      nablaCaputoDiff L 0 α F a := by
    funext u
    rw [centralCaputoDiff_eq_nablaCaputoDiff,
      show a + α / 2 - α / 2 = a by ring, sub_add_cancel]
  rw [centralFracSum_eq_nablaFracSum_zero,
    show z - (α - 1) / 2 = a + (n : ℂ) by dsimp [z]; ring,
    hinner, nablaFracTaylor_caputo L 0 α F a n hα hα_pole
      (by convert hu using 1; ring) (by convert huα using 1; ring)]
  have hFz : F (a + n) = f z := by dsimp [F, z]; congr 1; ring
  rw [hFz]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoeff : L.iterNablaDiff (0 + α - j) j F a =
      L.iterCentralDiff j f (a + (α - 1 - j) / 2) := by
    rw [iterCentralDiff_eq_iterNablaDiff L j f ((α - 1) / 2) (a + (α - 1 - j) / 2),
      show 2 * ((α - 1) / 2) - (j : ℂ) + 1 = 0 + α - j by ring,
      show a + (α - 1 - j) / 2 - (α - 1) / 2 + (j : ℂ) / 2 = a by ring]
  have hpow : genPower L (0 + α - 1) (a + n) a (j : ℂ) =
      centralGenPower L ((j : ℂ) - 1) z (a + (α - j) / 2) (j : ℂ) := by
    rw [centralGenPower_eq_genPower_shift L (0 + α - 1)]
    congr 1 <;> [dsimp [z]; skip] <;> ring
  rw [hcoeff, hpow, latticeGamma_natCast_add_one]

/-- Riemann–Liouville sequential fractional central difference `({}^S δ₀^{kα} f)(z)`
(Definition `\ref{sequencedef}`, L3035–3043). -/
noncomputable def seqCentralRLDiff (L : NonuniformLattice) (b α : ℂ) :
    ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0 => fun f z ↦ f z
  | k + 1 => fun f z ↦ centralRLDiff L b α (seqCentralRLDiff L b α k f) z

@[simp]
theorem seqCentralRLDiff_zero (L : NonuniformLattice) (b α : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    seqCentralRLDiff L b α 0 f z = f z := by rw [seqCentralRLDiff]

@[simp]
theorem seqCentralRLDiff_succ (L : NonuniformLattice) (b α : ℂ) (k : ℕ)
    (f : ℂ → ℂ) (z : ℂ) :
    seqCentralRLDiff L b α (k + 1) f z =
      centralRLDiff L b α (seqCentralRLDiff L b α k f) z := by
  rw [seqCentralRLDiff]

@[simp]
theorem seqCentralRLDiff_one_eq_iterCentralDiff (L : NonuniformLattice) (b : ℂ) (k : ℕ)
    (f : ℂ → ℂ) (z : ℂ) :
    seqCentralRLDiff L b 1 k f z = L.iterCentralDiff k f z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
      change centralRLDiff L b 1 (seqCentralRLDiff L b 1 k f) z =
        L.iterCentralDiff (k + 1) f z
      rw [← Nat.cast_one (R := ℂ), centralRLDiff_natCast, Nat.cast_one,
        show seqCentralRLDiff L b 1 k f = L.iterCentralDiff k f from funext ih,
        NonuniformLattice.iterCentralDiff_succ, NonuniformLattice.iterCentralDiff_succ,
        show L.iterCentralDiff 0 (L.iterCentralDiff k f) = L.iterCentralDiff k f from
          funext (L.iterCentralDiff_zero _)]

/-- Graded Caputo sequential fractional central difference `({}^S δ₀^{kα} f)(z)` for `0 < α ≤ 1`,
tracking the coset progression `b ↦ b - α / 2` of Theorem `\ref{sequencetaylor}` (L3058–3078). -/
noncomputable def seqCentralCaputoDiff (L : NonuniformLattice) (b α : ℂ) :
    ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0 => fun f z ↦ f z
  | k + 1 => fun f z ↦ seqCentralCaputoDiff L (b - α / 2) α k (centralCaputoDiff L b α f) z

@[simp]
theorem seqCentralCaputoDiff_zero (L : NonuniformLattice) (b α : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    seqCentralCaputoDiff L b α 0 f z = f z := by rw [seqCentralCaputoDiff]

@[simp]
theorem seqCentralCaputoDiff_succ (L : NonuniformLattice) (b α : ℂ) (k : ℕ)
    (f : ℂ → ℂ) (z : ℂ) :
    seqCentralCaputoDiff L b α (k + 1) f z =
      seqCentralCaputoDiff L (b - α / 2) α k (centralCaputoDiff L b α f) z := by
  rw [seqCentralCaputoDiff]

/-- Sequential Fractional Central Taylor Theorem for `0 < α ≤ 1` (Theorem `\ref{sequencetaylor}`,
eq. `\ref{staylor}`, L3048–3078, graded Caputo formulation at fixed evaluation point `a + n`). -/
theorem seqCentralCaputo_taylor (L : NonuniformLattice) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (k : ℕ) (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : ∀ m ≤ k, latticeNonPole L (2 * a - m * (α : ℂ) + latticeAsym L) ∧
      latticeNonPole L (2 * a + 1 - m * (α : ℂ) + latticeAsym L)) :
    centralFracSum L (a + 1 / 2 - k * (α : ℂ) / 2) (k * (α : ℂ))
        (seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) k f) (a + n) =
      f (a + n) -
        ∑ j ∈ Finset.range k,
          (seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) j f (a - j * (α : ℂ) / 2) /
              latticeGamma L (j * (α : ℂ) + 1)) *
            centralGenPower L (j * (α : ℂ) - 1) (a + n) (a + 1 / 2 - j * (α : ℂ) / 2)
              (j * (α : ℂ)) := by
  induction k generalizing f a n with
  | zero =>
      simp
  | succ k ih =>
      have hceil1 : nablaCeilOrder (α : ℂ) = 1 :=
        (nablaCeilOrder_eq_iff le_rfl).mpr ⟨by simp; linarith, by simp; linarith⟩
      have hα_re : 0 < (α : ℂ).re := by simpa using hα0
      have hα_ne0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
      have hα_pole : (α : ℂ) = (nablaCeilOrder (α : ℂ) : ℂ) ∨
          latticeNonPole L ((nablaCeilOrder (α : ℂ) : ℂ) - (α : ℂ)) := by
        rw [hceil1, Nat.cast_one]
        rcases eq_or_lt_of_le hα1 with rfl | hlt1
        · exact Or.inl (by simp)
        · exact Or.inr (latticeNonPole_of_re_pos L (by simp; linarith))
      let g : ℂ → ℂ := centralCaputoDiff L (a + 1 / 2) (α : ℂ) f
      rw [show seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) (k + 1) f =
        seqCentralCaputoDiff L (a + 1 / 2 - (α : ℂ) / 2) (α : ℂ) k g from
        funext fun w ↦ seqCentralCaputoDiff_succ L (a + 1 / 2) (α : ℂ) k f w]
      -- Decompose `centralFracSum` of order `(k + 1) * α = k * α + α`
      set b₀ := a + 1 / 2 - ((k + 1 : ℕ) : ℂ) * (α : ℂ) / 2
      have hb_outer : b₀ + (k * (α : ℂ)) / 2 = a + 1 / 2 - (α : ℂ) / 2 := by
        dsimp [b₀]; push_cast; ring
      have hord_sum : (k : ℂ) * (α : ℂ) + (α : ℂ) = ((k + 1 : ℕ) : ℂ) * (α : ℂ) := by
        push_cast; ring
      have hcomp_outer :
          centralFracSum L (a + 1 / 2 - (α : ℂ) / 2) (α : ℂ)
            (centralFracSum L b₀ (k * (α : ℂ))
              (seqCentralCaputoDiff L (a + 1 / 2 - (α : ℂ) / 2) (α : ℂ) k g)) (a + n) =
          centralFracSum L b₀ (((k + 1 : ℕ) : ℂ) * (α : ℂ))
            (seqCentralCaputoDiff L (a + 1 / 2 - (α : ℂ) / 2) (α : ℂ) k g) (a + n) := by
        rw [← hb_outer, ← hord_sum]
        refine centralFracSum_comp L b₀ (k * (α : ℂ)) (α : ℂ) _ (a + n) ?_
        cases k with
        | zero => exact Or.inl (by simp)
        | succ m =>
            have hk_re : 0 < (((m + 1 : ℕ) : ℂ) * (α : ℂ)).re := by
              have : (((m + 1 : ℕ) : ℂ) * (α : ℂ)) = (((m + 1 : ℝ) * α : ℝ) : ℂ) := by
                push_cast; rfl
              rw [this]; simp only [Complex.ofReal_re]; positivity
            have hkα_re : 0 < (((m + 1 : ℕ) : ℂ) * (α : ℂ) + (α : ℂ)).re := by
              rw [Complex.add_re]; linarith
            refine Or.inr (Or.inr ⟨latticeNonPole_of_re_pos L hk_re,
              latticeNonPole_of_re_pos L hα_re,
              latticeNonPole_of_re_pos L hkα_re, ?_, ?_, ?_⟩)
            · convert (hu (m + 1 + 1) le_rfl).2.shift_nat 2 using 1
              dsimp [b₀]; push_cast; ring
            · convert (hu 1 (by omega)).1.shift_nat 2 using 1
              dsimp [b₀]; push_cast; ring
            · convert (hu 0 (by omega)).1.shift_nat 2 using 1
              dsimp [b₀]; push_cast; ring
      rw [← hcomp_outer]
      -- Apply IH to `g` at `a' := a - α / 2` on the inner sum
      set a' := a - (α : ℂ) / 2
      have ha'_b : a + 1 / 2 - (α : ℂ) / 2 = a' + 1 / 2 := by dsimp [a']; ring
      have ha'_b0 : b₀ = a' + 1 / 2 - k * (α : ℂ) / 2 := by dsimp [b₀, a']; push_cast; ring
      have hcongr_in :
          centralFracSum L (a' + 1 / 2) (α : ℂ)
            (centralFracSum L b₀ (k * (α : ℂ))
              (seqCentralCaputoDiff L (a' + 1 / 2) (α : ℂ) k g)) (a + n) =
          centralFracSum L (a' + 1 / 2) (α : ℂ)
            (fun w ↦ g w -
              ∑ j ∈ Finset.range k,
                seqCentralCaputoDiff L (a' + 1 / 2) (α : ℂ) j g (a' - j * (α : ℂ) / 2) *
                  (centralGenPower L (j * (α : ℂ) - 1) w (a' + 1 / 2 - j * (α : ℂ) / 2)
                    (j * (α : ℂ)) / latticeGamma L (j * (α : ℂ) + 1))) (a + n) := by
        rw [centralFracSum_eq_nablaFracSum_zero, centralFracSum_eq_nablaFracSum_zero,
          show a + (n : ℂ) - ((α : ℂ) - 1) / 2 = (a' + 1 / 2) + (n : ℂ) by dsimp [a']; ring]
        refine nablaFracSum_congr_of_ne_zero L 0 hα_ne0 fun s _ ↦ ?_
        have hw : (a' + 1 / 2) + 1 + (s : ℂ) - 1 / 2 = a' + (s + 1 : ℕ) := by push_cast; ring
        rw [hw, ha'_b0, ih g a' (s + 1) fun m hm ↦ ⟨by
          convert (hu (m + 1) (by omega)).1 using 1; dsimp [a']; push_cast; ring, by
          convert (hu (m + 1) (by omega)).2 using 1; dsimp [a']; push_cast; ring⟩]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [ha'_b, hcongr_in, centralFracSum_sub]
      -- First term: `centralFracTaylor_caputo` at `a' + 1 / 2` (`m = 1`)
      have hfirst : centralFracSum L (a' + 1 / 2) (α : ℂ) g (a + n) = f (a + n) - f a := by
        have hbase_g : a + 1 / 2 = (a' + 1 / 2) + (α : ℂ) / 2 := by dsimp [a']; ring
        have hz_g : a + (n : ℂ) = (a' + 1 / 2) + ((α : ℂ) - 1) / 2 + (n : ℂ) := by
          dsimp [a']; ring
        have hcap1 := centralFracTaylor_caputo L (a' + 1 / 2) (α : ℂ) f n hα_re hα_pole
          (by convert (hu 1 (by omega)).1.shift_nat 2 using 1; dsimp [a']; push_cast; ring)
          (by rw [hceil1]; convert (hu 0 (by omega)).1.shift_nat 1 using 1
              dsimp [a']; push_cast; ring)
        dsimp only at hcap1
        rw [hceil1, ← hbase_g, ← hz_g, Finset.sum_range_one] at hcap1
        simpa [g, NonuniformLattice.iterCentralDiff_zero, latticeFactorial_zero,
          show a' + 2⁻¹ + ((α : ℂ) - 1) / 2 = a by dsimp [a']; ring] using hcap1
      -- Linearity and power integration on the remaining `k` terms
      rw [hfirst, centralFracSum_range_sum]
      have hterms :
          (∑ j ∈ Finset.range k,
            seqCentralCaputoDiff L (a' + 1 / 2) (α : ℂ) j g (a' - j * (α : ℂ) / 2) *
              centralFracSum L (a' + 1 / 2) (α : ℂ)
                (fun w ↦ centralGenPower L (j * (α : ℂ) - 1) w (a' + 1 / 2 - j * (α : ℂ) / 2)
                  (j * (α : ℂ)) / latticeGamma L (j * (α : ℂ) + 1)) (a + n)) =
          ∑ j ∈ Finset.range k,
            (seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) (j + 1) f
                (a - ((j + 1 : ℕ) : ℂ) * (α : ℂ) / 2) /
                latticeGamma L (((j + 1 : ℕ) : ℂ) * (α : ℂ) + 1)) *
              centralGenPower L (((j + 1 : ℕ) : ℂ) * (α : ℂ) - 1) (a + n)
                (a + 1 / 2 - ((j + 1 : ℕ) : ℂ) * (α : ℂ) / 2) (((j + 1 : ℕ) : ℂ) * (α : ℂ)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        set wj := a + 1 / 2 - ((j + 1 : ℕ) : ℂ) * (α : ℂ) / 2
        have hwj_eq : a' + 1 / 2 - j * (α : ℂ) / 2 = wj := by dsimp [a', wj]; push_cast; ring
        have hwj_sh : wj + (j * (α : ℂ)) / 2 = a' + 1 / 2 := by dsimp [a', wj]; push_cast; ring
        have hcongr_j :
            centralFracSum L (a' + 1 / 2) (α : ℂ)
              (fun w ↦ centralGenPower L (j * (α : ℂ) - 1) w wj (j * (α : ℂ)) /
                latticeGamma L (j * (α : ℂ) + 1)) (a + n) =
            centralFracSum L (a' + 1 / 2) (α : ℂ) (centralFracSum L wj (j * (α : ℂ)) (fun _ ↦ 1))
              (a + n) := by
          rw [centralFracSum_eq_nablaFracSum_zero, centralFracSum_eq_nablaFracSum_zero,
            show a + (n : ℂ) - ((α : ℂ) - 1) / 2 = (a' + 1 / 2) + (n : ℂ) by dsimp [a']; ring]
          refine nablaFracSum_congr_of_ne_zero L 0 hα_ne0 fun s _ ↦ ?_
          have hw : (a' + 1 / 2) + 1 + (s : ℂ) - 1 / 2 =
              wj + (j * (α : ℂ) - 1) / 2 + (s + 1 : ℕ) := by dsimp [a', wj]; push_cast; ring
          rw [hw]
          cases j with
          | zero =>
              simp [latticeGamma_one]
          | succ m =>
              have hm_re : 0 < (((m + 1 : ℕ) : ℂ) * (α : ℂ)).re := by
                have : (((m + 1 : ℕ) : ℂ) * (α : ℂ)) = (((m + 1 : ℝ) * α : ℝ) : ℂ) := by
                  push_cast; rfl
                rw [this]; simp only [Complex.ofReal_re]; positivity
              exact (centralFracSum_const_one L wj (((m + 1 : ℕ) : ℂ) * (α : ℂ)) (s + 1)
                (latticeNonPole_of_re_pos L hm_re)
                (by convert (hu (m + 1 + 1) (by omega)).1.shift_nat 2 using 1
                    dsimp [wj]; push_cast; ring)
                (by convert (hu 1 (by omega)).1.shift_nat 2 using 1
                    dsimp [wj]; push_cast; ring)).symm
        have hcomp_j :
            centralFracSum L (wj + (j * (α : ℂ)) / 2) (α : ℂ)
              (centralFracSum L wj (j * (α : ℂ)) (fun _ ↦ 1)) (a + n) =
            centralFracSum L wj (((j + 1 : ℕ) : ℂ) * (α : ℂ)) (fun _ ↦ 1) (a + n) := by
          rw [show ((j + 1 : ℕ) : ℂ) * (α : ℂ) = (j : ℂ) * (α : ℂ) + (α : ℂ) by push_cast; ring]
          refine centralFracSum_comp L wj (j * (α : ℂ)) (α : ℂ) (fun _ ↦ 1) (a + n) ?_
          cases j with
          | zero => exact Or.inl (by simp)
          | succ m =>
              have hm_re : 0 < (((m + 1 : ℕ) : ℂ) * (α : ℂ)).re := by
                have : (((m + 1 : ℕ) : ℂ) * (α : ℂ)) = (((m + 1 : ℝ) * α : ℝ) : ℂ) := by
                  push_cast; rfl
                rw [this]; simp only [Complex.ofReal_re]; positivity
              have hmα_re : 0 < (((m + 1 : ℕ) : ℂ) * (α : ℂ) + (α : ℂ)).re := by
                rw [Complex.add_re]; linarith
              refine Or.inr (Or.inr ⟨latticeNonPole_of_re_pos L hm_re,
                latticeNonPole_of_re_pos L hα_re,
                latticeNonPole_of_re_pos L hmα_re, ?_, ?_, ?_⟩)
              · convert (hu (m + 1 + 1) (by omega)).2.shift_nat 2 using 1
                dsimp [wj]; push_cast; ring
              · convert (hu 1 (by omega)).1.shift_nat 2 using 1
                dsimp [wj]; push_cast; ring
              · convert (hu 0 (by omega)).1.shift_nat 2 using 1
                dsimp [wj]; push_cast; ring
        have hj1_re : 0 < (((j + 1 : ℕ) : ℂ) * (α : ℂ)).re := by
          have : (((j + 1 : ℕ) : ℂ) * (α : ℂ)) = (((j + 1 : ℝ) * α : ℝ) : ℂ) := by
            push_cast; rfl
          rw [this]; simp only [Complex.ofReal_re]; positivity
        have hz_wj : a + (n : ℂ) = wj + (((j + 1 : ℕ) : ℂ) * (α : ℂ) - 1) / 2 + n := by
          dsimp [wj]; ring
        have hconst_j := centralFracSum_const_one L wj (((j + 1 : ℕ) : ℂ) * (α : ℂ)) n
          (latticeNonPole_of_re_pos L hj1_re)
          (by convert (hu (j + 1) (by omega)).1.shift_nat 2 using 1
              dsimp [wj]; push_cast; ring)
          (by convert (hu 0 (by omega)).1.shift_nat 2 using 1
              dsimp [wj]; push_cast; ring)
        dsimp only at hconst_j
        rw [← hz_wj] at hconst_j
        have hcoeff_j : seqCentralCaputoDiff L (a' + 1 / 2) (α : ℂ) j g (a' - j * (α : ℂ) / 2) =
            seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) (j + 1) f
              (a - ((j + 1 : ℕ) : ℂ) * (α : ℂ) / 2) := by
          rw [seqCentralCaputoDiff_succ, ha'_b]
          congr 1; dsimp [a']; push_cast; ring
        rw [hwj_eq, hcongr_j, hcoeff_j, ← hwj_sh, hcomp_j, hconst_j]
        ring
      rw [hterms, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, sub_zero, zero_div, seqCentralCaputoDiff_zero,
        zero_add, latticeGamma_one, div_one, centralGenPower_zero, mul_one]
      ring

/-- Theorem `\ref{sequencetaylor2}` (partial-sum convergence form, L3080–3096): the sequential
Caputo Taylor series converges to `f(a + n)` if and only if the sequential fractional remainder
`r_k(a + n)` tends to `0` as `k → ∞`. -/
theorem seqCentralCaputo_series_tendsto_iff (L : NonuniformLattice) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : ∀ m : ℕ, latticeNonPole L (2 * a - m * (α : ℂ) + latticeAsym L) ∧
      latticeNonPole L (2 * a + 1 - m * (α : ℂ) + latticeAsym L)) :
    Filter.Tendsto
        (fun k : ℕ ↦ ∑ j ∈ Finset.range k,
          (seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) j f (a - j * (α : ℂ) / 2) /
              latticeGamma L (j * (α : ℂ) + 1)) *
            centralGenPower L (j * (α : ℂ) - 1) (a + n) (a + 1 / 2 - j * (α : ℂ) / 2)
              (j * (α : ℂ)))
        Filter.atTop (nhds (f (a + n))) ↔
      Filter.Tendsto
        (fun k : ℕ ↦ centralFracSum L (a + 1 / 2 - k * (α : ℂ) / 2) (k * (α : ℂ))
          (seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) k f) (a + n))
        Filter.atTop (nhds 0) := by
  let S : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.range k,
    (seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) j f (a - j * (α : ℂ) / 2) /
        latticeGamma L (j * (α : ℂ) + 1)) *
      centralGenPower L (j * (α : ℂ) - 1) (a + n) (a + 1 / 2 - j * (α : ℂ) / 2) (j * (α : ℂ))
  let R : ℕ → ℂ := fun k ↦ centralFracSum L (a + 1 / 2 - k * (α : ℂ) / 2) (k * (α : ℂ))
    (seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) k f) (a + n)
  have hSR : ∀ k, R k = f (a + n) - S k := fun k ↦
    seqCentralCaputo_taylor L hα0 hα1 k f a n fun m _ ↦ hu m
  change Filter.Tendsto S Filter.atTop (nhds (f (a + n))) ↔
    Filter.Tendsto R Filter.atTop (nhds 0)
  constructor
  · intro hS
    have hsub := (tendsto_const_nhds (x := f (a + n))).sub hS
    rw [sub_self] at hsub
    exact hsub.congr fun k ↦ (hSR k).symm
  · intro hR
    have hsub := (tendsto_const_nhds (x := f (a + n))).sub hR
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by rw [hSR k]; ring

/-- `tsum` specialization of Theorem `\ref{sequencetaylor2}` under summability. -/
theorem seqCentralCaputo_tsum_eq_iff (L : NonuniformLattice) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hu : ∀ m : ℕ, latticeNonPole L (2 * a - m * (α : ℂ) + latticeAsym L) ∧
      latticeNonPole L (2 * a + 1 - m * (α : ℂ) + latticeAsym L))
    (hsum : Summable fun j : ℕ ↦
      (seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) j f (a - j * (α : ℂ) / 2) /
          latticeGamma L (j * (α : ℂ) + 1)) *
        centralGenPower L (j * (α : ℂ) - 1) (a + n) (a + 1 / 2 - j * (α : ℂ) / 2)
          (j * (α : ℂ))) :
    (∑' j : ℕ,
      (seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) j f (a - j * (α : ℂ) / 2) /
          latticeGamma L (j * (α : ℂ) + 1)) *
        centralGenPower L (j * (α : ℂ) - 1) (a + n) (a + 1 / 2 - j * (α : ℂ) / 2)
          (j * (α : ℂ))) = f (a + n) ↔
      Filter.Tendsto
        (fun k : ℕ ↦ centralFracSum L (a + 1 / 2 - k * (α : ℂ) / 2) (k * (α : ℂ))
          (seqCentralCaputoDiff L (a + 1 / 2) (α : ℂ) k f) (a + n))
        Filter.atTop (nhds 0) := by
  rw [← seqCentralCaputo_series_tendsto_iff L hα0 hα1 f a n hu]
  have ht := hsum.hasSum.tendsto_sum_nat
  exact ⟨fun heq ↦ heq ▸ ht, fun h ↦ tendsto_nhds_unique ht h⟩

/-- Integer-order `α = 1` Riemann–Liouville specialization of Theorem `\ref{sequencetaylor}` using
`seqCentralRLDiff`. -/
theorem seqCentralRL_taylor_one (L : NonuniformLattice) (b : ℂ) (k : ℕ) (f : ℂ → ℂ)
    (a : ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L)) :
    let z := a + ((k : ℂ) - 1) / 2 + n
    centralFracSum L a (k : ℂ) (seqCentralRLDiff L b 1 k f) z =
      f z -
        ∑ j ∈ Finset.range k,
          (seqCentralRLDiff L b 1 j f (a + ((k : ℂ) - 1 - j) / 2) / latticeFactorial L j) *
            centralGenPower L ((j : ℂ) - 1) z (a + ((k : ℂ) - j) / 2) (j : ℂ) := by
  intro z
  have hfn : seqCentralRLDiff L b 1 k f = L.iterCentralDiff k f :=
    funext fun w ↦ seqCentralRLDiff_one_eq_iterCentralDiff L b k f w
  rw [hfn, centralTaylor_nat L k f a n hu]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seqCentralRLDiff_one_eq_iterCentralDiff]

end CaputoAndSequential

/-! ## Concrete non-vacuity witnesses on canonical lattices -/

section Witnesses

/-- Sequential fractional central Taylor theorem, remainder characterization, and witnesses. -/
theorem centralTheory_witness_standardQuadratic (f : ℂ → ℂ) (k n : ℕ) :
    let L := standardQuadratic
    centralFracSum L ((1 / 3 : ℂ) + 1 / 2 - k * ((1 / 2 : ℝ) : ℂ) / 2)
        (k * ((1 / 2 : ℝ) : ℂ))
        (seqCentralCaputoDiff L ((1 / 3 : ℂ) + 1 / 2) ((1 / 2 : ℝ) : ℂ) k f)
        ((1 / 3 : ℂ) + n) =
      f ((1 / 3 : ℂ) + n) -
        ∑ j ∈ Finset.range k,
          (seqCentralCaputoDiff L ((1 / 3 : ℂ) + 1 / 2) ((1 / 2 : ℝ) : ℂ) j f
              ((1 / 3 : ℂ) - j * ((1 / 2 : ℝ) : ℂ) / 2) /
              latticeGamma L (j * ((1 / 2 : ℝ) : ℂ) + 1)) *
            centralGenPower L (j * ((1 / 2 : ℝ) : ℂ) - 1) ((1 / 3 : ℂ) + n)
              ((1 / 3 : ℂ) + 1 / 2 - j * ((1 / 2 : ℝ) : ℂ) / 2)
              (j * ((1 / 2 : ℝ) : ℂ)) := by
  intro L
  have hasym : latticeAsym L = 0 := by
    dsimp [L]; rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  refine seqCentralCaputo_taylor L (α := 1 / 2) (by norm_num) (by norm_num) k f (1 / 3) n
    fun m _ ↦ ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩ <;>
    · dsimp [L] at hr; rw [hasym, standardQuadratic_def, latticeNum_quadratic] at hr
      have hre := congrArg Complex.re hr
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_ofNat, Complex.one_re,
        Complex.re_ofNat, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
      have h3 : (6 : ℝ) * r - 3 * m = -4 ∨ (6 : ℝ) * r - 3 * m = -10 := by
        first | (left; norm_num at hre; linarith) | (right; norm_num at hre; linarith)
      rcases h3 with h | h
      · have : (6 : ℤ) * r - 3 * m = -4 := by exact_mod_cast h
        omega
      · have : (6 : ℤ) * r - 3 * m = -10 := by exact_mod_cast h
        omega

/-- Concrete witnesses for integer-order Propositions 50 and 51 (`(2, 1/2)`, `(3, 2)`, `(2, 2)`). -/
theorem centralTheory_p5_p6_witness_standardQuadratic :
    let L := standardQuadratic; let f : ℂ → ℂ := fun s ↦ s ^ 2 + 1
    let z₁ : ℂ := 2 + (((1 / 2 : ℝ) : ℂ) + 1) / 2 + (1 : ℕ)
    let z₂ : ℂ := 2 + (((2 : ℝ) : ℂ) + 1) / 2 + (1 : ℕ)
    centralFracSum L 2 ((1 / 2 : ℝ) : ℂ) (L.iterCentralDiff 2 f) z₁ =
        centralOp L (2 + ((2 : ℕ) : ℂ) / 2) (((2 : ℕ) : ℂ) - ((1 / 2 : ℝ) : ℂ)) f z₁ -
          ∑ j ∈ Finset.range 2, L.iterCentralDiff j f (2 + (((2 : ℕ) : ℂ) - 1 - j) / 2) *
            centralGenPower L (((1 / 2 : ℝ) : ℂ) - ((2 : ℕ) : ℂ) + j - 1) z₁
              (2 + (((2 : ℕ) : ℂ) - j) / 2) (((1 / 2 : ℝ) : ℂ) - ((2 : ℕ) : ℂ) + j) /
            latticeGamma L (((1 / 2 : ℝ) : ℂ) - ((2 : ℕ) : ℂ) + j + 1) ∧
      centralFracSum L 2 ((2 : ℝ) : ℂ) (L.iterCentralDiff 3 f) z₂ =
        centralOp L (2 + ((3 : ℕ) : ℂ) / 2) (((3 : ℕ) : ℂ) - ((2 : ℝ) : ℂ)) f z₂ -
          ∑ j ∈ Finset.range 3, L.iterCentralDiff j f (2 + (((3 : ℕ) : ℂ) - 1 - j) / 2) *
            centralGenPower L (((2 : ℝ) : ℂ) - ((3 : ℕ) : ℂ) + j - 1) z₂
              (2 + (((3 : ℕ) : ℂ) - j) / 2) (((2 : ℝ) : ℂ) - ((3 : ℕ) : ℂ) + j) /
            latticeGamma L (((2 : ℝ) : ℂ) - ((3 : ℕ) : ℂ) + j + 1) ∧
      centralRLDiff L 2 ((2 : ℕ) : ℂ) (L.iterCentralDiff 2 f) 4 =
        centralRLDiff L (2 + ((2 : ℕ) : ℂ) / 2) (((2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) f 4 -
          ∑ j ∈ Finset.range 2, L.iterCentralDiff j f (2 + (((2 : ℕ) : ℂ) - 1 - j) / 2) *
            centralGenPower L (-((2 : ℕ) : ℂ) - ((2 : ℕ) : ℂ) + j - 1) 4
              (2 + (((2 : ℕ) : ℂ) - j) / 2) (-((2 : ℕ) : ℂ) - ((2 : ℕ) : ℂ) + j) /
            latticeGamma L (-((2 : ℕ) : ℂ) - ((2 : ℕ) : ℂ) + j + 1) := by
  intro L f z₁ z₂
  have h0 : latticeAsym L = 0 := by
    dsimp [L]; rw [standardQuadratic_def, latticeAsym_quadratic]; simp
  exact ⟨centralFracSum_iterCentralDiff L 2 (p := 1 / 2) (by norm_num) f 2 1
      (latticeNonPole_of_re_pos L (by rw [h0]; norm_num))
      (latticeNonPole_of_re_pos L (by rw [h0]; norm_num)),
    centralFracSum_iterCentralDiff L 3 (p := 2) (by norm_num) f 2 1
      (latticeNonPole_of_re_pos L (by rw [h0]; norm_num))
      (latticeNonPole_of_re_pos L (by rw [h0]; norm_num)),
    centralRLDiff_iterCentralDiff_nat L 2 2 f 2 4⟩

end Witnesses

end Papers.arxiv_1910_05130
