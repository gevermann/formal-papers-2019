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
public import Papers.arxiv_1910_05130.NablaTheory

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional Central Sum and Difference on Non-uniform Lattices

Formalization of the central fractional operators and foundational identities of Section 8
(iterated central sums, `\ref{sumcentral}`, `\ref{def40}`, `\ref{rlcentral}`, `\ref{rlcentral2}`,
`\ref{caputocentral}`, `\ref{eulerbetac}`, `\ref{banqunc}`, `\ref{basicc}`, `\ref{basiccaputo}`)
of Jinfa Cheng, *On the Definitions of Fractional Sum and Difference on Non-uniform Lattices*
(`arXiv:1910.05130v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1910.05130».centralGenPower`,
  `Papers.«arxiv-1910.05130».centralGenPower_eq_genPower_shift`,
  `Papers.«arxiv-1910.05130».centralDiff_centralGenPower_natCast`: Central generalized power
  `[x(z) - x_ν(w)]^{(μ)}` and its exact shift-invariance bridge to `genPower`.
* `Papers.«arxiv-1910.05130».iterCentralSum`, `Papers.«arxiv-1910.05130».centralFracSum`,
  `Papers.«arxiv-1910.05130».centralFracSum_eq_nablaFracSum`,
  `Papers.«arxiv-1910.05130».iterCentralSum_eq_centralFracSum`,
  `Papers.«arxiv-1910.05130».centralFracSum_const_one`: Iterated and fractional central sums
  (`\ref{sumcentral}`), exact conjugacy to `nablaFracSum`, Cauchy repeated-sum identity, and power
  rule on `1`.
* `Papers.«arxiv-1910.05130».iterCentralDiff_comp_sub`,
  `Papers.«arxiv-1910.05130».centralRLDiff`, `Papers.«arxiv-1910.05130».centralRLDiffIntegral`,
  `Papers.«arxiv-1910.05130».centralRLDiff_eq_centralRLDiffIntegral`,
  `Papers.«arxiv-1910.05130».centralCaputoDiff`, `Papers.«arxiv-1910.05130».centralOp`:
  Riemann–Liouville (`\ref{rlcentral}`, `\ref{rlcentral2}`), Caputo (`\ref{caputocentral}`), and
  unified two-sided central fractional operators, with exact conjugacy to the nabla operators.
* `Papers.«arxiv-1910.05130».eulerBeta_central`, `Papers.«arxiv-1910.05130».centralFracSum_comp`,
  `Papers.«arxiv-1910.05130».centralRLDiff_centralFracSum`,
  `Papers.«arxiv-1910.05130».centralCaputoDiff_centralFracSum`: Central Euler Beta formula
  (Theorem `\ref{eulerbetac}`), semigroup law (Proposition `\ref{banqunc}`), and Riemann–Liouville
  and Caputo left-inverse laws (Propositions `\ref{basicc}` and `\ref{basiccaputo}`).

## Formalization notes

* In L2669 (proof of `\ref{rlcentral2}`), `x_{m-(\alpha+2)-2}(t)` is a minor intermediate typo for
  `x_{m-(\alpha+m)-2}(t) = x_{-\alpha-2}(t)` (corrected on L2671).
* In L2790, L2793, L2799, L2815 (proof of `\ref{banqunc}`), `\nabla_\gamma^{-\alpha}`,
  `x_{\beta-1}(t)`, `s - 1`, and `\nabla x_\gamma(s)` are minor intermediate notation slips for
  `\delta_0^{-\alpha}`, `x_{\beta-2}(t)`, `s`, and `\delta x(s)`; the proposition holds with outer
  coset basepoint `a + \alpha / 2` (matching L2789).
-/

public section

namespace Papers.arxiv_1910_05130

open Finset

/-! ## Central Generalized Power and Master Shift-Invariance -/

section CentralGenPower

/-- Central generalized power `[x(z) - x_ν(w)]^{(μ)} = [x_0(z) - x_0(w + ν / 2)]^{(μ)}` on a
non-uniform lattice `L` (Section 8, `\ref{sumcentral}`). -/
noncomputable def centralGenPower (L : NonuniformLattice) (ν z w μ : ℂ) : ℂ :=
  genPower L 0 z (w + ν / 2) μ

theorem centralGenPower_def (L : NonuniformLattice) (ν z w μ : ℂ) :
    centralGenPower L ν z w μ = genPower L 0 z (w + ν / 2) μ := by
  rw [centralGenPower]

@[simp]
theorem centralGenPower_zero (L : NonuniformLattice) (ν z w : ℂ) :
    centralGenPower L ν z w 0 = 1 :=
  genPower_zero L 0 z (w + ν / 2)

@[simp]
theorem centralGenPower_one (L : NonuniformLattice) (ν z w : ℂ) :
    centralGenPower L ν z w 1 = L.eval z - L.shift ν w := by
  rw [centralGenPower_def, genPower_one, L.shift_zero, L.shift_zero, L.shift_def]

theorem centralGenPower_natCast (L : NonuniformLattice) (ν z w : ℂ) (n : ℕ) :
    centralGenPower L ν z w (n : ℂ) =
      ∏ k ∈ Finset.range n, (L.eval z - L.shift (ν - 2 * k) w) := by
  rw [centralGenPower_def, genPower_natCast]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [L.shift_zero, L.shift_def]
  congr 1; congr 1; ring

/-- Master shift-invariance of `centralGenPower`: for every `γ ∈ ℂ`,
`[x(z) - x_ν(w)]^{(μ)} = [x_γ(z - γ / 2) - x_γ(w + (ν - γ) / 2)]^{(μ)}` holds identically on `ℂ`. -/
theorem centralGenPower_eq_genPower_shift (L : NonuniformLattice) (γ ν z w μ : ℂ) :
    centralGenPower L ν z w μ = genPower L γ (z - γ / 2) (w + (ν - γ) / 2) μ := by
  classical
  rw [centralGenPower_def]
  by_cases hpos : ∃ n : ℕ, μ = n
  · rcases hpos with ⟨n, rfl⟩
    rw [genPower_natCast, genPower_natCast]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [NonuniformLattice.shift_def]
    congr 1 <;> (congr 1; ring)
  · by_cases hneg : ∃ n : ℕ, μ = -(n : ℂ)
    · rcases hneg with ⟨n, rfl⟩
      rw [genPower_neg_natCast, genPower_neg_natCast]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [NonuniformLattice.shift_def]
      congr 1 <;> (congr 1; ring)
    · have hnotint : ∀ k : ℤ, μ ≠ k := by
        intro k hk
        rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
        · exact hpos ⟨n, by simpa using hk⟩
        · exact hneg ⟨n, by simpa using hk⟩
      rw [genPower_of_not_int L 0 z (w + ν / 2) hnotint,
        genPower_of_not_int L γ (z - γ / 2) (w + (ν - γ) / 2) hnotint,
        show z - γ / 2 - (w + (ν - γ) / 2) = z - (w + ν / 2) by ring,
        show z - γ / 2 + (w + (ν - γ) / 2) + γ + latticeAsym L + 1 =
          z + (w + ν / 2) + 0 + latticeAsym L + 1 by ring,
        show z - γ / 2 + (w + (ν - γ) / 2) + γ - μ + latticeAsym L + 1 =
          z + (w + ν / 2) + 0 - μ + latticeAsym L + 1 by ring]

/-- Central difference of a natural-order central generalized power:
`δ₀_z ([x(z) - x_ν(a)]^{(n)}) = [n]_L [x(z) - x_{ν-1}(a)]^{(n-1)}`. -/
theorem centralDiff_centralGenPower_natCast (L : NonuniformLattice) (ν z a : ℂ) (n : ℕ)
    (hstep : centDiff L.eval z ≠ 0) :
    L.centralDiff (fun w ↦ centralGenPower L ν w a (n : ℂ)) z =
      latticeNum L (n : ℂ) * centralGenPower L (ν - 1) z a ((n : ℂ) - 1) := by
  have hstep_bwd : bwdDiff (L.shift 0) (z + 1 / 2) ≠ 0 := by
    have heq : bwdDiff (L.shift 0) (z + 1 / 2) = centDiff L.eval z := by
      simp only [bwdDiff_def, centDiff_def, L.shift_zero]
      congr 1; congr 1; ring
    rwa [heq]
  have hnd := nablaDiff_genPower_natCast L (-1) (z + 1 / 2) (a + ν / 2) n
    (by simpa [neg_add_cancel] using hstep_bwd)
  have hnd' : L.nablaDiff 0 (fun u ↦ genPower L 0 u (a + ν / 2) (n : ℂ)) (z + 1 / 2) =
      latticeNum L (n : ℂ) * genPower L (-1) (z + 1 / 2) (a + ν / 2) ((n : ℂ) - 1) := by
    have h2 := congrArg Neg.neg hnd
    simpa [neg_add_cancel] using h2
  have hden : bwdDiff (L.shift 0) (z + 1 / 2) = centDiff L.eval z := by
    simp only [bwdDiff_def, centDiff_def, L.shift_zero]
    congr 1; congr 1; ring
  rw [NonuniformLattice.nablaDiff_def, bwdDiff_def,
    show z + 1 / 2 - 1 = z - 1 / 2 by ring, hden] at hnd'
  rw [NonuniformLattice.centralDiff_def, centDiff_def,
    centralGenPower_def, centralGenPower_def, hnd',
    centralGenPower_eq_genPower_shift L (-1) (ν - 1) z a ((n : ℂ) - 1)]
  congr 1; congr 1 <;> ring

end CentralGenPower

/-! ## Conjugacy Between Central and Nabla Integrals, Sums, and Differences -/

section ConjugacyAndDefinitions

/-- Exact change-of-variables identity between `centralInt` and `nablaInt` for any shift `γ ∈ ℂ`. -/
theorem centralInt_eq_nablaInt_shift (L : NonuniformLattice) (γ : ℂ) (g : ℂ → ℂ) (b u : ℂ) :
    centralInt L g (b + 1 / 2 + γ / 2) (u - 1 / 2 + γ / 2) =
      nablaInt L γ (fun t ↦ g (t - 1 / 2 + γ / 2)) b u := by
  rw [centralInt_def, nablaInt_def,
    show b + 1 / 2 + γ / 2 = (b + 1) + (-1 / 2 + γ / 2) by ring,
    show u - 1 / 2 + γ / 2 = u + (-1 / 2 + γ / 2) by ring, rangeInt_shift_left]
  congr 1; funext s
  have harg : s + (-1 / 2 + γ / 2) = s - 1 / 2 + γ / 2 := by ring
  have hdiff : centDiff L.eval (s - 1 / 2 + γ / 2) = bwdDiff (L.shift γ) s := by
    simp only [centDiff_def, bwdDiff_def, NonuniformLattice.shift_def]
    congr 1 <;> (congr 1; ring)
  rw [harg, hdiff]

/-- Iterated `k`-th central sum `y_k(z) = δ₀^{-k} f(z)` with basepoint `b` (L2522–2567). -/
noncomputable def iterCentralSum (L : NonuniformLattice) (b : ℂ) :
    ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0 => fun f z ↦ f z
  | k + 1 => fun f z ↦ centralInt L (iterCentralSum L b k f) (b + (k + 1 : ℕ) / 2) (z - 1 / 2)

@[simp]
theorem iterCentralSum_zero (L : NonuniformLattice) (b : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    iterCentralSum L b 0 f z = f z := by rw [iterCentralSum]

@[simp]
theorem iterCentralSum_succ (L : NonuniformLattice) (b : ℂ) (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    iterCentralSum L b (k + 1) f z =
      centralInt L (iterCentralSum L b k f) (b + (k + 1 : ℕ) / 2) (z - 1 / 2) := by
  rw [iterCentralSum]

/-- Fractional central sum `δ₀^{-α} f(z)` of order `α ∈ ℂ` with basepoint `b`
(Definition `\ref{sumcentral}`, L2579–2582), returning `f z` at `α = 0`. -/
noncomputable def centralFracSum (L : NonuniformLattice) (b α : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if α = 0 then f z
  else (latticeGamma L α)⁻¹ *
    centralInt L (fun t ↦ centralGenPower L (α - 2) z t (α - 1) * f t) (b + 1 / 2) (z - α / 2)

theorem centralFracSum_def (L : NonuniformLattice) (b α : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    centralFracSum L b α f z =
      if α = 0 then f z
      else (latticeGamma L α)⁻¹ *
        centralInt L (fun t ↦ centralGenPower L (α - 2) z t (α - 1) * f t)
          (b + 1 / 2) (z - α / 2) := by rw [centralFracSum]

@[simp]
theorem centralFracSum_zero (L : NonuniformLattice) (b : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    centralFracSum L b 0 f z = f z := by simp [centralFracSum]

theorem centralFracSum_of_ne_zero (L : NonuniformLattice) (b : ℂ) {α : ℂ} (hα : α ≠ 0)
    (f : ℂ → ℂ) (z : ℂ) :
    centralFracSum L b α f z =
      (latticeGamma L α)⁻¹ *
        centralInt L (fun t ↦ centralGenPower L (α - 2) z t (α - 1) * f t)
          (b + 1 / 2) (z - α / 2) := by simp [centralFracSum, hα]

@[simp]
theorem centralFracSum_one (L : NonuniformLattice) (b : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    centralFracSum L b 1 f z = centralInt L f (b + 1 / 2) (z - 1 / 2) := by
  rw [centralFracSum_of_ne_zero L b one_ne_zero, latticeGamma_one, inv_one, one_mul]
  simp only [sub_self, centralGenPower_zero, one_mul]

theorem centralFracSum_add (L : NonuniformLattice) (b α : ℂ) (f g : ℂ → ℂ) (z : ℂ) :
    centralFracSum L b α (fun t ↦ f t + g t) z =
      centralFracSum L b α f z + centralFracSum L b α g z := by
  by_cases hα : α = 0
  · simp [hα]
  · simp only [centralFracSum_of_ne_zero L b hα, mul_add, centralInt_add]

theorem centralFracSum_sub (L : NonuniformLattice) (b α : ℂ) (f g : ℂ → ℂ) (z : ℂ) :
    centralFracSum L b α (fun t ↦ f t - g t) z =
      centralFracSum L b α f z - centralFracSum L b α g z := by
  by_cases hα : α = 0
  · simp [hα]
  · simp only [centralFracSum_of_ne_zero L b hα, mul_sub, centralInt_sub]

theorem centralFracSum_const_mul (L : NonuniformLattice) (b α c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    centralFracSum L b α (fun t ↦ c * f t) z = c * centralFracSum L b α f z := by
  by_cases hα : α = 0
  · simp [hα]
  · rw [centralFracSum_of_ne_zero L b hα, centralFracSum_of_ne_zero L b hα]
    have hrew : (fun t ↦ centralGenPower L (α - 2) z t (α - 1) * (c * f t)) =
        fun t ↦ c * (centralGenPower L (α - 2) z t (α - 1) * f t) := by funext t; ring
    rw [hrew, centralInt_const_mul]; ring

/-- Master conjugacy between `centralFracSum` and `nablaFracSum` for any shift `γ ∈ ℂ`. -/
theorem centralFracSum_eq_nablaFracSum (L : NonuniformLattice) (γ α : ℂ)
    (f : ℂ → ℂ) (a z : ℂ) :
    centralFracSum L (a + γ / 2) α f z =
      nablaFracSum L γ α (fun u ↦ f (u - 1 / 2 + γ / 2)) a (z - (α - 1 + γ) / 2) := by
  by_cases hα : α = 0
  · subst hα
    simp only [centralFracSum_zero, nablaFracSum_zero]
    congr 1; ring
  · rw [centralFracSum_of_ne_zero L _ hα, nablaFracSum_of_ne_zero L _ hα]
    congr 1
    rw [show a + γ / 2 + 1 / 2 = a + 1 / 2 + γ / 2 by ring,
      show z - α / 2 = (z - (α - 1 + γ) / 2) - 1 / 2 + γ / 2 by ring,
      centralInt_eq_nablaInt_shift L γ]
    congr 1; funext t
    congr 1
    rw [centralGenPower_eq_genPower_shift L (γ + α - 1) (α - 2) z (t - 1 / 2 + γ / 2) (α - 1)]
    congr 1 <;> ring

/-- Zero-shift specialization `centralFracSum L b α f z = nablaFracSum L 0 α (f(· - 1/2)) b ...`. -/
theorem centralFracSum_eq_nablaFracSum_zero (L : NonuniformLattice) (b α : ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    centralFracSum L b α f z =
      nablaFracSum L 0 α (fun u ↦ f (u - 1 / 2)) b (z - (α - 1) / 2) := by
  simpa using centralFracSum_eq_nablaFracSum L 0 α f b z

/-- Cauchy formula for repeated central sums (L2563–2567):
`iterCentralSum L b k f z = centralFracSum L b (k : ℂ) f z` unconditionally. -/
theorem iterCentralSum_eq_centralFracSum (L : NonuniformLattice) (b : ℂ) (k : ℕ)
    (f : ℂ → ℂ) (z : ℂ) :
    iterCentralSum L b k f z = centralFracSum L b (k : ℂ) f z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
      rw [iterCentralSum_succ, show iterCentralSum L b k f = centralFracSum L b (k : ℂ) f from
        funext ih,
        show b + ((k + 1 : ℕ) : ℂ) / 2 = b + 1 / 2 + (k : ℂ) / 2 by push_cast; ring,
        show z - 1 / 2 = (z - (k : ℂ) / 2) - 1 / 2 + (k : ℂ) / 2 by ring,
        centralInt_eq_nablaInt_shift L (k : ℂ)]
      have hinner : (fun t ↦ centralFracSum L b (k : ℂ) f (t - 1 / 2 + (k : ℂ) / 2)) =
          nablaFracSum L 0 (k : ℂ) (fun u ↦ f (u - 1 / 2)) b := by
        funext t; rw [centralFracSum_eq_nablaFracSum_zero]; congr 1; ring
      rw [hinner, ← nablaFracSum_one L (k : ℂ)]
      have hcomp := congrFun (nablaFracSum_comp_nat L 0 k 1 (fun u ↦ f (u - 1 / 2)) b)
        (z - (k : ℂ) / 2)
      rw [zero_add, Nat.cast_one] at hcomp
      rw [hcomp, centralFracSum_eq_nablaFracSum_zero]
      congr 1; push_cast; ring

/-- Exact step conjugacy between `L.centralDiff` and `L.nablaDiff`. -/
theorem centralDiff_comp_sub (L : NonuniformLattice) (H : ℂ → ℂ) (c z : ℂ) :
    L.centralDiff (fun w ↦ H (w - c)) z = L.nablaDiff (2 * c) H (z - c + 1 / 2) := by
  rw [NonuniformLattice.centralDiff_def, NonuniformLattice.nablaDiff_def, centDiff_def,
    centDiff_def, bwdDiff_def, bwdDiff_def, NonuniformLattice.shift_def,
    NonuniformLattice.shift_def]
  rw [show z + 1 / 2 - c = z - c + 1 / 2 by ring,
    show z - 1 / 2 - c = z - c + 1 / 2 - 1 by ring,
    show z - c + 1 / 2 + 2 * c / 2 = z + 1 / 2 by ring,
    show z - c + 1 / 2 - 1 + 2 * c / 2 = z - 1 / 2 by ring]

/-- Exact `m`-th order conjugacy between `L.iterCentralDiff` and `L.iterNablaDiff`. -/
theorem iterCentralDiff_comp_sub (L : NonuniformLattice) (m : ℕ) (H : ℂ → ℂ) (c z : ℂ) :
    L.iterCentralDiff m (fun w ↦ H (w - c)) z =
      L.iterNablaDiff (2 * c - m + 1) m H (z - c + (m : ℂ) / 2) := by
  induction m generalizing c z with
  | zero => simp
  | succ m ih =>
      rw [NonuniformLattice.iterCentralDiff_succ]
      have hfn : L.iterCentralDiff m (fun w ↦ H (w - c)) =
          fun w ↦ L.iterNablaDiff (2 * c - m + 1) m H (w - (c - (m : ℂ) / 2)) := by
        funext w; rw [ih c w]; congr 1; ring
      rw [hfn, centralDiff_comp_sub L _ (c - (m : ℂ) / 2) z,
        show 2 * (c - (m : ℂ) / 2) = 2 * c - ((m + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
        show 2 * c - (m : ℂ) + 1 = (2 * c - ((m + 1 : ℕ) : ℂ) + 1) + 1 by push_cast; ring,
        show z - (c - (m : ℂ) / 2) + 1 / 2 = z - c + ((m + 1 : ℕ) : ℂ) / 2 by push_cast; ring,
        ← NonuniformLattice.iterNablaDiff_succ_left]

/-- Forward form of `iterCentralDiff_comp_sub` expressing `δ₀^m f(z)` via `iterNablaDiff`. -/
theorem iterCentralDiff_eq_iterNablaDiff (L : NonuniformLattice) (m : ℕ)
    (f : ℂ → ℂ) (c z : ℂ) :
    L.iterCentralDiff m f z =
      L.iterNablaDiff (2 * c - m + 1) m (fun u ↦ f (u + c)) (z - c + (m : ℂ) / 2) := by
  simpa [sub_add_cancel] using iterCentralDiff_comp_sub L m (fun u ↦ f (u + c)) c z

/-- Riemann–Liouville central fractional difference `δ₀^α f(z) = δ₀^m (δ₀^{-(m-α)} f)(z)`
(Definition `\ref{rlcentral}`, eq. `\ref{rlc}`, L2602–2612). -/
noncomputable def centralRLDiff (L : NonuniformLattice) (b α : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  let m := nablaCeilOrder α
  L.iterCentralDiff m (centralFracSum L b ((m : ℂ) - α) f) z

theorem centralRLDiff_def (L : NonuniformLattice) (b α : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    centralRLDiff L b α f z =
      L.iterCentralDiff (nablaCeilOrder α)
        (centralFracSum L b ((nablaCeilOrder α : ℂ) - α) f) z := by rw [centralRLDiff]

@[simp]
theorem centralRLDiff_natCast (L : NonuniformLattice) (b : ℂ) (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    centralRLDiff L b (k : ℂ) f z = L.iterCentralDiff k f z := by
  rw [centralRLDiff_def, nablaCeilOrder_natCast, sub_self]
  congr 1; funext w; exact centralFracSum_zero L b f w

/-- Single-sum kernel representation of the Riemann–Liouville central fractional difference
(Definition `\ref{rlcentral2}`, eq. `\ref{rlc2}`, L2679–2691). -/
noncomputable def centralRLDiffIntegral (L : NonuniformLattice) (b α : ℂ)
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (latticeGamma L (-α))⁻¹ *
    centralInt L (fun t ↦ centralGenPower L (-α - 2) z t (-α - 1) * f t)
      (b + 1 / 2) (z + α / 2)

theorem centralRLDiffIntegral_def (L : NonuniformLattice) (b α : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    centralRLDiffIntegral L b α f z =
      (latticeGamma L (-α))⁻¹ *
        centralInt L (fun t ↦ centralGenPower L (-α - 2) z t (-α - 1) * f t)
          (b + 1 / 2) (z + α / 2) := by rw [centralRLDiffIntegral]

/-- Caputo central fractional difference `{}^C δ₀^α f(z) = δ₀^{-(m-α)} (δ₀^m f)(z)` with coset
basepoint `b - m / 2` (Definition `\ref{caputocentral}`, L2695–2702). -/
noncomputable def centralCaputoDiff (L : NonuniformLattice) (b α : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  let m := nablaCeilOrder α
  centralFracSum L (b - (m : ℂ) / 2) ((m : ℂ) - α) (L.iterCentralDiff m f) z

theorem centralCaputoDiff_def (L : NonuniformLattice) (b α : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    centralCaputoDiff L b α f z =
      centralFracSum L (b - (nablaCeilOrder α : ℂ) / 2)
        ((nablaCeilOrder α : ℂ) - α) (L.iterCentralDiff (nablaCeilOrder α) f) z := by
  rw [centralCaputoDiff]

@[simp]
theorem centralCaputoDiff_natCast (L : NonuniformLattice) (b : ℂ) (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    centralCaputoDiff L b (k : ℂ) f z = L.iterCentralDiff k f z := by
  rw [centralCaputoDiff_def, nablaCeilOrder_natCast, sub_self, centralFracSum_zero]

/-- Unified two-sided central fractional operator `δ₀^μ f(z)` (`centralRLDiff` for `0 < μ.re`,
`centralFracSum L b (-μ)` for `μ.re ≤ 0`). -/
noncomputable def centralOp (L : NonuniformLattice) (b μ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 < μ.re then centralRLDiff L b μ f z else centralFracSum L b (-μ) f z

theorem centralOp_of_re_pos (L : NonuniformLattice) (b : ℂ) {μ : ℂ} (hμ : 0 < μ.re)
    (f : ℂ → ℂ) (z : ℂ) :
    centralOp L b μ f z = centralRLDiff L b μ f z := by simp [centralOp, hμ]

theorem centralOp_of_re_nonpos (L : NonuniformLattice) (b : ℂ) {μ : ℂ} (hμ : μ.re ≤ 0)
    (f : ℂ → ℂ) (z : ℂ) :
    centralOp L b μ f z = centralFracSum L b (-μ) f z := by
  have hn : ¬ 0 < μ.re := not_lt.mpr hμ
  simp [centralOp, hn]

theorem centralOp_neg_of_re_nonneg (L : NonuniformLattice) (b : ℂ) {α : ℂ} (hα : 0 ≤ α.re)
    (f : ℂ → ℂ) (z : ℂ) :
    centralOp L b (-α) f z = centralFracSum L b α f z := by
  rw [centralOp_of_re_nonpos L b (by simp; linarith), neg_neg]

@[simp]
theorem centralOp_zero (L : NonuniformLattice) (b : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    centralOp L b 0 f z = f z := by
  rw [centralOp_of_re_nonpos L b (by simp), neg_zero, centralFracSum_zero]

@[simp]
theorem centralOp_natCast (L : NonuniformLattice) (b : ℂ) (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    centralOp L b (k : ℂ) f z = L.iterCentralDiff k f z := by
  cases k with
  | zero => simp
  | succ m =>
      have hm_pos : 0 < (((m + 1 : ℕ) : ℂ)).re := by
        simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re, Complex.one_re]
        positivity
      rw [centralOp_of_re_pos L b hm_pos, centralRLDiff_natCast]

/-- Master shift conjugacy between `centralRLDiff` and `nablaRLDiff` for any `γ ∈ ℂ`. -/
theorem centralRLDiff_eq_nablaRLDiff_shift (L : NonuniformLattice) (γ α : ℂ)
    (f : ℂ → ℂ) (a z : ℂ) :
    centralRLDiff L (a + γ / 2) α f z =
      nablaRLDiff L (γ - α) α (fun u ↦ f (u - 1 / 2 + γ / 2)) a (z + (α + 1 - γ) / 2) := by
  set m := nablaCeilOrder α
  rw [centralRLDiff_def, nablaRLDiff_def, show nablaCeilOrder α = m by rfl]
  have hfn : centralFracSum L (a + γ / 2) ((m : ℂ) - α) f =
      fun w ↦ nablaFracSum L γ ((m : ℂ) - α) (fun u ↦ f (u - 1 / 2 + γ / 2)) a
        (w - ((m : ℂ) - α - 1 + γ) / 2) :=
    funext fun w ↦ centralFracSum_eq_nablaFracSum L γ ((m : ℂ) - α) f a w
  rw [hfn, iterCentralDiff_comp_sub L m _ (((m : ℂ) - α - 1 + γ) / 2) z,
    show 2 * (((m : ℂ) - α - 1 + γ) / 2) - (m : ℂ) + 1 = γ - α by ring,
    sub_add_cancel,
    show z - (((m : ℂ) - α - 1 + γ) / 2) + (m : ℂ) / 2 = z + (α + 1 - γ) / 2 by ring]

/-- Exact conjugacy between `centralRLDiff` and `nablaRLDiff` (unconditional). -/
theorem centralRLDiff_eq_nablaRLDiff (L : NonuniformLattice) (b α : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    centralRLDiff L b α f z =
      nablaRLDiff L (-α) α (fun u ↦ f (u - 1 / 2)) b (z + (α + 1) / 2) := by
  simpa [sub_zero] using centralRLDiff_eq_nablaRLDiff_shift L 0 α f b z

/-- Exact conjugacy between `centralOp` and `nablaOp` (unconditional). -/
theorem centralOp_eq_nablaOp (L : NonuniformLattice) (b μ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    centralOp L b μ f z =
      nablaOp L (if 0 < μ.re then -μ else 0) μ (fun u ↦ f (u - 1 / 2)) b (z + (μ + 1) / 2) := by
  by_cases hμ : 0 < μ.re
  · simp only [hμ, ↓reduceIte]
    rw [centralOp_of_re_pos L b hμ, nablaOp_of_re_pos L (-μ) hμ]
    exact centralRLDiff_eq_nablaRLDiff L b μ f z
  · have hle : μ.re ≤ 0 := not_lt.mp hμ
    simp only [hμ, ↓reduceIte]
    rw [centralOp_of_re_nonpos L b hle, nablaOp_of_re_nonpos L 0 hle,
      centralFracSum_eq_nablaFracSum_zero]
    congr 1; ring

/-- Exact conjugacy between `centralRLDiffIntegral` and `nablaRLDiffIntegral` (unconditional). -/
theorem centralRLDiffIntegral_eq_nablaRLDiffIntegral (L : NonuniformLattice) (b α : ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    centralRLDiffIntegral L b α f z =
      nablaRLDiffIntegral L (-α) α (fun u ↦ f (u - 1 / 2)) b (z + (α + 1) / 2) := by
  rw [centralRLDiffIntegral_def, nablaRLDiffIntegral_def, neg_add_cancel,
    show b + 1 / 2 = b + 1 / 2 + 0 / 2 by ring,
    show z + α / 2 = (z + (α + 1) / 2) - 1 / 2 + 0 / 2 by ring,
    centralInt_eq_nablaInt_shift L 0]
  congr 1; congr 1; funext t
  simp only [zero_div, add_zero]
  congr 1
  rw [centralGenPower_eq_genPower_shift L (-α - 1) (-α - 2) z (t - 1 / 2) (-α - 1)]
  congr 1 <;> ring

/-- Equivalence between `centralRLDiff` (`\ref{rlcentral}`) and `centralRLDiffIntegral`
(`\ref{rlcentral2}`, L2613–2691) when `0 < α.re` and `α ∉ ℤ`. -/
theorem centralRLDiff_eq_centralRLDiffIntegral (L : NonuniformLattice) (b α : ℂ)
    (f : ℂ → ℂ) (n : ℕ)
    (hα : 0 < α.re) (hnotint : ∀ k : ℤ, α ≠ k)
    (hnegα : latticeNonPole L (-α))
    (hu : latticeNonPole L (2 * b - α + 1 + latticeAsym L)) :
    let z := b + (n + 1 : ℕ) - (α + 1) / 2
    centralRLDiff L b α f z = centralRLDiffIntegral L b α f z := by
  intro z
  rw [centralRLDiff_eq_nablaRLDiff, centralRLDiffIntegral_eq_nablaRLDiffIntegral,
    show z + (α + 1) / 2 = b + (n + 1 : ℕ) by dsimp [z]; ring]
  exact nablaRLDiff_eq_nablaRLDiffIntegral L (-α) α (fun u ↦ f (u - 1 / 2)) b n hα hnotint hnegα hu

/-- Exact conjugacy between `centralCaputoDiff` and `nablaCaputoDiff` (unconditional). -/
theorem centralCaputoDiff_eq_nablaCaputoDiff (L : NonuniformLattice) (b α : ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    centralCaputoDiff L b α f z =
      nablaCaputoDiff L 0 α (fun w ↦ f (w + (α - 1) / 2)) (b - α / 2) (z + 1 / 2) := by
  set m := nablaCeilOrder α
  rw [centralCaputoDiff_def, nablaCaputoDiff_def, show nablaCeilOrder α = m by rfl, zero_add]
  have hbase : b - (m : ℂ) / 2 = (b - α / 2) + (α - (m : ℂ)) / 2 := by ring
  rw [hbase, centralFracSum_eq_nablaFracSum L (α - m) ((m : ℂ) - α)
    (L.iterCentralDiff m f) (b - α / 2) z]
  have hpt : z - (((m : ℂ) - α) - 1 + (α - (m : ℂ))) / 2 = z + 1 / 2 := by ring
  have hfn : (fun u ↦ L.iterCentralDiff m f (u - 1 / 2 + (α - (m : ℂ)) / 2)) =
      L.iterNablaDiff (α - m) m (fun w ↦ f (w + (α - 1) / 2)) := by
    funext u
    rw [iterCentralDiff_eq_iterNablaDiff L m f ((α - 1) / 2) (u - 1 / 2 + (α - (m : ℂ)) / 2),
      show 2 * ((α - 1) / 2) - (m : ℂ) + 1 = α - (m : ℂ) by ring,
      show u - 1 / 2 + (α - (m : ℂ)) / 2 - (α - 1) / 2 + (m : ℂ) / 2 = u by ring]
  rw [hpt, hfn]

end ConjugacyAndDefinitions

/-! ## Central Power Rule, Euler Beta Formula, Semigroup, and Left Inverses -/

section CentralFundamentalIdentities

/-- Natural-order central fractional sum of the constant function `1` (unconditional):
`δ₀^{-k} 1(a + (k - 1)/2 + n) = [x(a + (k - 1)/2 + n) - x_{k-1}(a)]^{(k)} / [Γ(k + 1)]_L`. -/
theorem centralFracSum_natCast_const_one (L : NonuniformLattice) (a : ℂ) (k n : ℕ) :
    let z := a + ((k : ℂ) - 1) / 2 + n
    centralFracSum L a (k : ℂ) (fun _ ↦ 1) z =
      centralGenPower L ((k : ℂ) - 1) z a (k : ℂ) / latticeGamma L ((k + 1 : ℕ) : ℂ) := by
  intro z
  rw [centralFracSum_eq_nablaFracSum_zero,
    show z - ((k : ℂ) - 1) / 2 = a + (n : ℂ) by dsimp [z]; ring,
    nablaFracSum_natCast_const_one, zero_add,
    centralGenPower_eq_genPower_shift L ((k : ℂ) - 1) ((k : ℂ) - 1) z a (k : ℂ),
    show z - ((k : ℂ) - 1) / 2 = a + (n : ℂ) by dsimp [z]; ring, sub_self, zero_div, add_zero]

/-- Complex-order central fractional sum of the constant function `1`:
`δ₀^{-α} 1(a + (α - 1)/2 + n) = [x(a + (α - 1)/2 + n) - x_{α-1}(a)]^{(α)} / [Γ(α + 1)]_L`. -/
theorem centralFracSum_const_one (L : NonuniformLattice) (a α : ℂ) (n : ℕ)
    (hα : latticeNonPole L α)
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + α + 1 + latticeAsym L)) :
    let z := a + (α - 1) / 2 + n
    centralFracSum L a α (fun _ ↦ 1) z =
      centralGenPower L (α - 1) z a α / latticeGamma L (α + 1) := by
  intro z
  rw [centralFracSum_eq_nablaFracSum_zero,
    show z - (α - 1) / 2 = a + (n : ℂ) by dsimp [z]; ring,
    nablaFracSum_const_one L 0 α a n hα (by convert hu using 1; ring)
      (by convert huα using 1; ring), zero_add,
    centralGenPower_eq_genPower_shift L (α - 1) (α - 1) z a α,
    show z - (α - 1) / 2 = a + (n : ℂ) by dsimp [z]; ring, sub_self, zero_div, add_zero]

/-- Natural-order Central Euler Beta Formula (Theorem `\ref{eulerbetac}` for `p, k ∈ ℕ`,
unconditional). -/
theorem eulerBeta_central_nat (L : NonuniformLattice) (a : ℂ) (N p k : ℕ) :
    let z := a + (N : ℂ) + ((p : ℂ) + (k + 1 : ℕ) - 1) / 2
    centralInt L
        (fun t ↦ (centralGenPower L ((k + 1 : ℕ) - 2) z t ((k + 1 : ℕ) - 1) /
            latticeGamma L ((k + 1 : ℕ) : ℂ)) *
          (centralGenPower L ((p : ℂ) - 1) t a (p : ℂ) / latticeGamma L ((p + 1 : ℕ) : ℂ)))
        (a + 1 / 2 + (p : ℂ) / 2) (z - ((k + 1 : ℕ) : ℂ) / 2) =
      centralGenPower L ((p : ℂ) + (k + 1 : ℕ) - 1) z a ((p : ℂ) + (k + 1 : ℕ)) /
        latticeGamma L ((p + (k + 1) + 1 : ℕ) : ℂ) := by
  intro z
  have hz_hi : z - ((k + 1 : ℕ) : ℂ) / 2 = (a + (N : ℂ)) - 1 / 2 + (p : ℂ) / 2 := by
    dsimp [z]; ring
  rw [hz_hi, centralInt_eq_nablaInt_shift L (p : ℂ)]
  have hbeta := eulerBeta_nabla_shift_nat L ((p : ℂ) - 1) a N p k
  rw [sub_add_cancel] at hbeta
  have hcongr :
      nablaInt L (p : ℂ)
        (fun t ↦ (centralGenPower L ((k + 1 : ℕ) - 2) z (t - 1 / 2 + (p : ℂ) / 2)
            ((k + 1 : ℕ) - 1) / latticeGamma L ((k + 1 : ℕ) : ℂ)) *
          (centralGenPower L ((p : ℂ) - 1) (t - 1 / 2 + (p : ℂ) / 2) a (p : ℂ) /
            latticeGamma L ((p + 1 : ℕ) : ℂ))) a (a + N) =
      nablaInt L (p : ℂ)
        (fun t ↦ (genPower L ((p : ℂ) - 1 + (k + 1 : ℕ)) (a + N) (t - 1) (k : ℂ) /
            latticeGamma L ((k + 1 : ℕ) : ℂ)) *
          (genPower L ((p : ℂ) - 1) t a (p : ℂ) / latticeGamma L ((p + 1 : ℕ) : ℂ)))
        a (a + N) := by
    refine nablaInt_congr L (p : ℂ) fun j _ ↦ ?_
    congr 1
    · congr 1
      rw [centralGenPower_eq_genPower_shift L ((p : ℂ) - 1 + (k + 1 : ℕ)),
        show ((k + 1 : ℕ) : ℂ) - 1 = (k : ℂ) by push_cast; ring]
      congr 1 <;> [dsimp [z]; skip] <;> ring
    · congr 1
      rw [centralGenPower_eq_genPower_shift L ((p : ℂ) - 1)]
      congr 1 <;> ring
  rw [hcongr, hbeta, centralGenPower_eq_genPower_shift L ((p : ℂ) - 1 + (k + 1 : ℕ)),
    show (p : ℂ) - 1 + ((k + 1 : ℕ) : ℂ) = (p : ℂ) + ((k + 1 : ℕ) : ℂ) - 1 by ring,
    show z - ((p : ℂ) + ((k + 1 : ℕ) : ℂ) - 1) / 2 = a + (N : ℂ) by dsimp [z]; ring,
    sub_self, zero_div, add_zero,
    show ((p + k + 1 : ℕ) : ℂ) = (p : ℂ) + ((k + 1 : ℕ) : ℂ) by push_cast; ring,
    show p + k + 2 = p + (k + 1) + 1 by omega]

/-- Complex-order Central Euler Beta Formula (Theorem `\ref{eulerbetac}`, eq. `\ref{central}`,
L2707–2772). -/
theorem eulerBeta_central (L : NonuniformLattice) (a α β : ℂ) (n : ℕ)
    (hβ : latticeNonPole L β) (hα : latticeNonPole L (α + 1))
    (hαβ : latticeNonPole L (α + β + 1))
    (hu : latticeNonPole L (2 * a + α + 1 + latticeAsym L))
    (huβ : latticeNonPole L (2 * a + α + β + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + 1 + latticeAsym L)) :
    let z := a + (n + 1 : ℕ) + (α + β - 1) / 2
    centralInt L
        (fun t ↦ (centralGenPower L (β - 2) z t (β - 1) / latticeGamma L β) *
          (centralGenPower L (α - 1) t a α / latticeGamma L (α + 1)))
        (a + 1 / 2 + α / 2) (z - β / 2) =
      centralGenPower L (α + β - 1) z a (α + β) / latticeGamma L (α + β + 1) := by
  intro z
  have hz_hi : z - β / 2 = (a + (n + 1 : ℕ)) - 1 / 2 + α / 2 := by dsimp [z]; ring
  rw [hz_hi, centralInt_eq_nablaInt_shift L α]
  have hbeta := eulerBeta_nabla_shift L (α - 1) a α β n hβ hα hαβ
    (by convert hu using 1; ring)
    (by convert huβ using 1; ring)
    (by convert huα using 1; ring)
  dsimp only at hbeta
  rw [sub_add_cancel] at hbeta
  have hcongr :
      nablaInt L α
        (fun t ↦ (centralGenPower L (β - 2) z (t - 1 / 2 + α / 2) (β - 1) / latticeGamma L β) *
          (centralGenPower L (α - 1) (t - 1 / 2 + α / 2) a α / latticeGamma L (α + 1)))
        a (a + (n + 1 : ℕ)) =
      nablaInt L α
        (fun t ↦ (genPower L (α - 1 + β) (a + (n + 1 : ℕ)) (t - 1) (β - 1) / latticeGamma L β) *
          (genPower L (α - 1) t a α / latticeGamma L (α + 1)))
        a (a + (n + 1 : ℕ)) := by
    refine nablaInt_congr L α fun j _ ↦ ?_
    congr 1
    · congr 1
      rw [centralGenPower_eq_genPower_shift L (α - 1 + β)]
      congr 1 <;> [dsimp [z]; skip] <;> ring
    · congr 1
      rw [centralGenPower_eq_genPower_shift L (α - 1)]
      congr 1 <;> ring
  rw [hcongr, hbeta, centralGenPower_eq_genPower_shift L (α - 1 + β),
    show α - 1 + β = α + β - 1 by ring,
    show z - (α + β - 1) / 2 = a + (n + 1 : ℕ) by dsimp [z]; ring,
    sub_self, zero_div, add_zero]

/-- Natural-order semigroup law for `centralFracSum` (unconditional on all of `ℂ`). -/
theorem centralFracSum_comp_nat (L : NonuniformLattice) (a : ℂ) (k m : ℕ)
    (f : ℂ → ℂ) (z : ℂ) :
    centralFracSum L (a + (k : ℂ) / 2) (m : ℂ) (centralFracSum L a (k : ℂ) f) z =
      centralFracSum L a ((k + m : ℕ) : ℂ) f z := by
  rw [centralFracSum_eq_nablaFracSum L (k : ℂ) (m : ℂ) (centralFracSum L a (k : ℂ) f) a z]
  have hinner : (fun u ↦ centralFracSum L a (k : ℂ) f (u - 1 / 2 + (k : ℂ) / 2)) =
      nablaFracSum L 0 (k : ℂ) (fun w ↦ f (w - 1 / 2)) a := by
    funext u; rw [centralFracSum_eq_nablaFracSum_zero]; congr 1; ring
  have hcomp := congrFun (nablaFracSum_comp_nat L 0 k m (fun w ↦ f (w - 1 / 2)) a)
    (z - ((m : ℂ) - 1 + (k : ℂ)) / 2)
  rw [zero_add] at hcomp
  rw [hinner, hcomp, centralFracSum_eq_nablaFracSum_zero]
  congr 1; push_cast; ring

/-- Complex-order Semigroup Law for Fractional Central Sums (Proposition `\ref{banqunc}`,
L2774–2819): `δ₀^{-β} δ₀^{-α} f(z) = δ₀^{-(α+β)} f(z)` with outer coset basepoint `a + α / 2`. -/
theorem centralFracSum_comp (L : NonuniformLattice) (a α β : ℂ) (f : ℂ → ℂ) (z : ℂ)
    (hreg : α = 0 ∨ β = 0 ∨
      (latticeNonPole L α ∧ latticeNonPole L β ∧ latticeNonPole L (α + β) ∧
        latticeNonPole L (2 * a + 2 + latticeAsym L) ∧
        latticeNonPole L (2 * a + α + 1 + latticeAsym L) ∧
        latticeNonPole L (2 * a + α + β + 1 + latticeAsym L))) :
    centralFracSum L (a + α / 2) β (centralFracSum L a α f) z =
      centralFracSum L a (α + β) f z := by
  rw [centralFracSum_eq_nablaFracSum L α β (centralFracSum L a α f) a z]
  have hinner : (fun u ↦ centralFracSum L a α f (u - 1 / 2 + α / 2)) =
      nablaFracSum L 0 α (fun w ↦ f (w - 1 / 2)) a := by
    funext u; rw [centralFracSum_eq_nablaFracSum_zero]; congr 1; ring
  have hcomp := congrFun (nablaFracSum_comp_eq L 0 α β (fun w ↦ f (w - 1 / 2)) a (by
    rcases hreg with h1 | h2 | ⟨p1, p2, p3, p4, p5, p6⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨p1, p2, p3, by convert p4 using 1; ring,
        by convert p5 using 1; ring, by convert p6 using 1; ring⟩)))
    (z - (β - 1 + α) / 2)
  rw [zero_add] at hcomp
  rw [hinner, hcomp, centralFracSum_eq_nablaFracSum_zero]
  congr 1; ring

/-- Positive-real-part specialization of Proposition `\ref{banqunc}` (`Re α > 0, Re β > 0`). -/
theorem centralFracSum_comp_of_re_pos (L : NonuniformLattice) (a α β : ℂ) (f : ℂ → ℂ) (z : ℂ)
    (hα : 0 < α.re) (hβ : 0 < β.re)
    (hu : latticeNonPole L (2 * a + 2 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + α + 1 + latticeAsym L))
    (huαβ : latticeNonPole L (2 * a + α + β + 1 + latticeAsym L)) :
    centralFracSum L (a + α / 2) β (centralFracSum L a α f) z =
      centralFracSum L a (α + β) f z :=
  centralFracSum_comp L a α β f z (Or.inr (Or.inr ⟨latticeNonPole_of_re_pos L hα,
    latticeNonPole_of_re_pos L hβ,
    latticeNonPole_of_re_pos L (s := α + β) (by rw [Complex.add_re]; linarith),
    hu, huα, huαβ⟩))

/-- Riemann–Liouville Central Left-Inverse Identity (Proposition `\ref{basicc}`, L2821–2846):
`δ₀^α (δ₀^{-α} f)(a + 1/2 + n) = f(a + 1/2 + n)` for `0 < α.re`. -/
theorem centralRLDiff_centralFracSum (L : NonuniformLattice) (a α : ℂ) (f : ℂ → ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hα_pole : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L ((nablaCeilOrder α : ℂ) - α))
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + α + 1 + latticeAsym L)) :
    centralRLDiff L (a + α / 2) α (centralFracSum L a α f) (a + 1 / 2 + n) =
      f (a + 1 / 2 + n) := by
  rw [centralRLDiff_eq_nablaRLDiff]
  have hinner : (fun u ↦ centralFracSum L a α f (u - 1 / 2)) =
      nablaFracSum L (-α) α (fun w ↦ f (w - 1 / 2 - α / 2)) (a + α / 2) := by
    funext u
    have hc := centralFracSum_eq_nablaFracSum L (-α) α f (a + α / 2) (u - 1 / 2)
    rw [show a + α / 2 + -α / 2 = a by ring,
      show u - 1 / 2 - (α - 1 + -α) / 2 = u by ring] at hc
    rw [hc]
    congr 1; funext w; congr 1; ring
  have hpt : a + 1 / 2 + (n : ℂ) + (α + 1) / 2 = (a + α / 2) + (n + 1 : ℕ) := by
    push_cast; ring
  rw [hinner, hpt, nablaRLDiff_nablaFracSum L (-α) α _ (a + α / 2) n hα hα_pole
    (by convert hu using 1; ring) (by convert huα using 1; ring)]
  congr 1; push_cast; ring

/-- Real-order specialization of Proposition `\ref{basicc}` (`0 < α`). -/
theorem centralRLDiff_centralFracSum_ofReal (L : NonuniformLattice) (a : ℂ) {α : ℝ}
    (hα : 0 < α) (f : ℂ → ℂ) (n : ℕ)
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + α + 1 + latticeAsym L)) :
    centralRLDiff L (a + (α : ℂ) / 2) (α : ℂ) (centralFracSum L a (α : ℂ) f) (a + 1 / 2 + n) =
      f (a + 1 / 2 + n) := by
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
  exact centralRLDiff_centralFracSum L a (α : ℂ) f n hre hpole hu huα

/-- Caputo Central Left-Inverse Identity (Proposition `\ref{basiccaputo}`, eq. `\ref{p3}`,
L2985–3012): `{}^C δ₀^α (δ₀^{-α} f)(a + 1/2 + n) = f(a + 1/2 + n)` for `0 < α.re`. -/
theorem centralCaputoDiff_centralFracSum (L : NonuniformLattice) (a α : ℂ) (f : ℂ → ℂ) (n : ℕ)
    (hα : 0 < α.re)
    (hnegα : α = (nablaCeilOrder α : ℂ) ∨ latticeNonPole L (-α))
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + α - (nablaCeilOrder α : ℂ) + 1 + latticeAsym L)) :
    centralCaputoDiff L (a + α / 2) α (centralFracSum L a α f) (a + 1 / 2 + n) =
      f (a + 1 / 2 + n) := by
  rw [centralCaputoDiff_eq_nablaCaputoDiff]
  have hbase : a + α / 2 - α / 2 = a := by ring
  have hpt : a + 1 / 2 + (n : ℂ) + 1 / 2 = a + (n + 1 : ℕ) := by push_cast; ring
  have hinner : (fun w ↦ centralFracSum L a α f (w + (α - 1) / 2)) =
      nablaFracSum L 0 α (fun u ↦ f (u - 1 / 2)) a := by
    funext w
    rw [centralFracSum_eq_nablaFracSum_zero, add_sub_cancel_right]
  rw [hbase, hpt, hinner, nablaCaputoDiff_nablaFracSum L 0 α _ a n hα hnegα
    (by convert hu using 1; ring) (by convert huα using 1; ring)]
  congr 1; push_cast; ring

/-- Real-order specialization of Proposition `\ref{basiccaputo}` (`0 < α`). -/
theorem centralCaputoDiff_centralFracSum_ofReal (L : NonuniformLattice) (a : ℂ) {α : ℝ}
    (hα : 0 < α) (f : ℂ → ℂ) (n : ℕ)
    (hnegα : (α : ℂ) = (nablaCeilOrder (α : ℂ) : ℂ) ∨ latticeNonPole L (-(α : ℂ)))
    (hu : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (huα : latticeNonPole L (2 * a + α - (nablaCeilOrder (α : ℂ) : ℂ) + 1 + latticeAsym L)) :
    centralCaputoDiff L (a + (α : ℂ) / 2) (α : ℂ) (centralFracSum L a (α : ℂ) f) (a + 1 / 2 + n) =
      f (a + 1 / 2 + n) :=
  centralCaputoDiff_centralFracSum L a (α : ℂ) f n (by simpa using hα) hnegα hu huα

end CentralFundamentalIdentities

/-! ## Concrete non-vacuity witnesses on canonical lattices -/

section Witnesses

/-- Joint Section 8A witness on `standardQuadratic` (`x(s) = s²`, `a = 1, α = 3 / 2, β = 1 / 2,
n = 1`): verifies semigroup composition and both Riemann–Liouville and Caputo central left-inverse
identities. -/
theorem centralFractional_witness_standardQuadratic (f : ℂ → ℂ) :
    let L := standardQuadratic
    centralFracSum L (1 + (3 / 2 : ℂ) / 2) (1 / 2) (centralFracSum L 1 (3 / 2) f) 4 =
        centralFracSum L 1 2 f 4 ∧
      centralRLDiff L (1 + (3 / 2 : ℂ) / 2) (3 / 2) (centralFracSum L 1 (3 / 2) f)
        (1 + 1 / 2 + (1 : ℕ)) = f (1 + 1 / 2 + (1 : ℕ)) ∧
      centralCaputoDiff L (1 + (3 / 2 : ℂ) / 2) (3 / 2) (centralFracSum L 1 (3 / 2) f)
        (1 + 1 / 2 + (1 : ℕ)) = f (1 + 1 / 2 + (1 : ℕ)) := by
  intro L
  have hasym : latticeAsym L = 0 := by
    dsimp [L]; rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  have hceil : nablaCeilOrder (3 / 2 : ℂ) = 2 :=
    (nablaCeilOrder_eq_iff (by omega)).mpr ⟨by norm_num, by norm_num⟩
  have hnegα : latticeNonPole L (-(3 / 2 : ℂ)) := fun m hm ↦ by
    dsimp [L] at hm; rw [standardQuadratic_def, latticeNum_quadratic] at hm
    have h2 : (2 : ℤ) * m = 3 := by
      exact_mod_cast (show (2 : ℝ) * m = 3 by
        have hre := congrArg Complex.re hm
        simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat, Complex.re_ofNat,
          Complex.natCast_re, Complex.zero_re] at hre
        linarith)
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hc := centralFracSum_comp_of_re_pos L 1 (3 / 2) (1 / 2) f 4 (by norm_num) (by norm_num)
      (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
      (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
      (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
    rwa [show (3 / 2 : ℂ) + 1 / 2 = 2 by norm_num] at hc
  · exact centralRLDiff_centralFracSum L 1 (3 / 2) f 1 (by norm_num)
      (Or.inr (latticeNonPole_of_re_pos L (by rw [hceil]; norm_num)))
      (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
      (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
  · exact centralCaputoDiff_centralFracSum L 1 (3 / 2) f 1 (by norm_num) (Or.inr hnegα)
      (latticeNonPole_of_re_pos L (by rw [hasym]; norm_num))
      (latticeNonPole_of_re_pos L (by rw [hceil, hasym]; norm_num))

end Witnesses

end Papers.arxiv_1910_05130
