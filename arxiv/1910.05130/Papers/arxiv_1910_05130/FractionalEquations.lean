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

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_1910_05130.CentralTheory

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Central Difference Equations, Basic Exponential, and Trigonometric Series

Complete formalization of Section 9 of Jinfa Cheng, *On the Definitions of Fractional Sum and
Difference on Non-uniform Lattices* (`arXiv:1910.05130`, `main.tex` L3101–3368):

1. **Fractional exponential and basic trigonometric functions (`\ref{qexp}`)**:
   `fracExpTerm`, `fracExp` (`\ref{fraexp}`), `fracExpParam` (`\ref{fraexp2}`), `fracExpTrunc`,
   `fracCos`, and `fracSin`.
2. **Exact term-shift and truncated eigenfunction identities (`0 < α ≤ 1` and `α = 1`)**:
   - Integer order `α = 1` on any non-uniform lattice: `centralDiff_fracExpTerm_one_zero`,
     `centralDiff_fracExpTerm_one_succ`, `centralDiff_fracExpTrunc_one_succ`, and the conditional
     infinite-series eigenfunction theorem `centralDiff_fracExpParam_one_of_summable`
     (`\ref{fra-eq}`).
   - Fractional order `0 < α ≤ 1` on any non-uniform lattice: `centralCaputoDiff_fracExpTerm_zero`
     and the graded Caputo shift identity `centralCaputoDiff_fracExpTerm_succ` (L3138–3146).
3. **Constructive analytic convergence disk on `q`-quadratic lattices (`α = 1`)**:
   `qFracExpRadius > 0`, uniform quadratic `q`-exponent cancellation
   `norm_fracExpTerm_qQuadratic_le`, global summability `summable_fracExpParam_qQuadratic`, and the
   unconditional eigenfunction theorem `centralDiff_fracExpParam_qQuadratic` (`\ref{fra-eq}`).
4. **General `m`-th order equations (`\ref{eq2}`), linear independence, and harmonic motion
   (`\ref{eq3}`)**:
   `centralDiffPolyOp`, `centralDiffPolyOp_fracExpParam_one`, `linearIndependent_fracExpParam_one`,
   Euler formulas (`fracCos_eq_add_div_two`, `fracSin_eq_sub_div_two_I`,
   `fracCos_sq_add_fracSin_sq`), and the harmonic oscillator equations `harmonic_motion_fracCos_one`
   and `harmonic_motion_fracSin_one`, together with concrete non-vacuity witnesses on
   `standardQQuadratic (1 / 2)`.

## Formalization notes

* Section 9 (`\ref{fra-eq}`, `\ref{fraexp}`, `\ref{fraexp2}`, L3104–3220):
  1. On quadratic lattices (`x(s) = c₁ s² + c₂ s + c₃`), the `k`-th series term grows
     super-exponentially (`~(k! / 4^k)` at `α = 1`), so the infinite series diverges for every
     `λ ≠ 0` (counterexample in `ErrataWitnesses.lean`), whereas on `q`-quadratic lattices
     (`0 < q < 1`) at `α = 1` the quadratic `q`-powers `-k²/4` in numerator and `[k]_q!` cancel
     exactly, yielding a positive analytic convergence disk `|λ| < qFracExpRadius L a`.
  2. For `0 < α < 1`, the Caputo central operator `centralCaputoDiff L b α` depends on the coset
     basepoint `b = a + (k + 1) α / 2`, so L3138–3146 holds as a graded Caputo shift across `k`
     and collapses to a single `k`-independent operator at `α = 1` (`L.centralDiff`).
  3. On L3155 (eq. `\ref{cf}`), `x_{k\alpha - 1}(a)` is a typo for `x_{(k - 1)\alpha - 1}(a)`
     (corrected immediately on L3165).
-/

public section

namespace Papers.arxiv_1910_05130

open Filter Finset
open scoped Topology

/-! ## Definitions: Fractional Exponential and Basic Trigonometric Functions -/

section Definitions

/-- `k`-th basis function `[x(z) - x_{kα - 1}(a)]^{(kα)} / [Γ(kα + 1)]_L` of the fractional
exponential series (Section 9, L3117, L3207). -/
noncomputable def fracExpTerm (L : NonuniformLattice) (a α : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  centralGenPower L ((k : ℂ) * α - 1) z a ((k : ℂ) * α) / latticeGamma L ((k : ℂ) * α + 1)

/-- Basic `α`-order fractional exponential `e(α, z)` (Definition `\ref{qexp}`, eq. `\ref{fraexp}`,
L3198–3209). -/
noncomputable def fracExp (L : NonuniformLattice) (a α z : ℂ) : ℂ :=
  ∑' k : ℕ, fracExpTerm L a α k z

/-- Parameterized basic `α`-order fractional exponential `e(α, λ, z)` (Definition `\ref{qexp}`,
eq. `\ref{fraexp2}`, L3211–3219). -/
noncomputable def fracExpParam (L : NonuniformLattice) (a α lam z : ℂ) : ℂ :=
  ∑' k : ℕ, lam ^ k * fracExpTerm L a α k z

/-- Finite `N`-term partial sum of `e(α, λ, z)`. -/
noncomputable def fracExpTrunc (L : NonuniformLattice) (a α lam : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, lam ^ k * fracExpTerm L a α k z

/-- Basic `α`-order fractional cosine `\cos(α, ω, z)` (Section 9, L3337–3343). -/
noncomputable def fracCos (L : NonuniformLattice) (a α ω z : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * ω ^ (2 * n) * fracExpTerm L a α (2 * n) z

/-- Basic `α`-order fractional sine `\sin(α, ω, z)` (Section 9, L3347–3353). -/
noncomputable def fracSin (L : NonuniformLattice) (a α ω z : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * ω ^ (2 * n + 1) * fracExpTerm L a α (2 * n + 1) z

@[simp]
theorem fracExpTerm_zero (L : NonuniformLattice) (a α z : ℂ) :
    fracExpTerm L a α 0 z = 1 := by
  simp [fracExpTerm, latticeGamma_one]

theorem fracExpTerm_one_order (L : NonuniformLattice) (a : ℂ) (k : ℕ) (z : ℂ) :
    fracExpTerm L a 1 k z =
      centralGenPower L ((k : ℂ) - 1) z a (k : ℂ) / latticeFactorial L k := by
  rw [fracExpTerm, mul_one, show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring,
    latticeGamma_natCast_add_one]

@[simp]
theorem fracExpParam_one (L : NonuniformLattice) (a α z : ℂ) :
    fracExpParam L a α 1 z = fracExp L a α z := by
  simp [fracExpParam, fracExp]

@[simp]
theorem fracExpParam_zero_left (L : NonuniformLattice) (a α z : ℂ) :
    fracExpParam L a α 0 z = 1 := by
  rw [fracExpParam, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [zero_pow hk, zero_mul]

@[simp]
theorem fracExpTrunc_zero (L : NonuniformLattice) (a α lam : ℂ) (z : ℂ) :
    fracExpTrunc L a α lam 0 z = 0 := by
  simp [fracExpTrunc]

theorem fracExpTrunc_succ (L : NonuniformLattice) (a α lam : ℂ) (N : ℕ) (z : ℂ) :
    fracExpTrunc L a α lam (N + 1) z =
      fracExpTrunc L a α lam N z + lam ^ N * fracExpTerm L a α N z := by
  rw [fracExpTrunc, Finset.sum_range_succ, ← fracExpTrunc]

@[simp]
theorem fracCos_zero_freq (L : NonuniformLattice) (a α z : ℂ) :
    fracCos L a α 0 z = 1 := by
  rw [fracCos, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow (by omega), mul_zero, zero_mul]

@[simp]
theorem fracSin_zero_freq (L : NonuniformLattice) (a α z : ℂ) :
    fracSin L a α 0 z = 0 := by
  have hfn : (fun n : ℕ ↦ (-1 : ℂ) ^ n * (0 : ℂ) ^ (2 * n + 1) * fracExpTerm L a α (2 * n + 1) z) =
      fun _ ↦ 0 := funext fun n ↦ by rw [zero_pow (by omega), mul_zero, zero_mul]
  rw [fracSin, hfn, tsum_zero]

end Definitions

/-! ## Exact Term-Shift and Conditional Eigenfunction Theorems -/

section TermShiftsAndConditionalEigenfunction

private lemma centralDiff_add_fn (L : NonuniformLattice) (f g : ℂ → ℂ) (z : ℂ) :
    L.centralDiff (fun w ↦ f w + g w) z = L.centralDiff f z + L.centralDiff g z := by
  simp only [NonuniformLattice.centralDiff_def, centDiff_def]
  ring

private lemma centralDiff_const_mul_fn (L : NonuniformLattice) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    L.centralDiff (fun w ↦ c * f w) z = c * L.centralDiff f z := by
  simp only [NonuniformLattice.centralDiff_def, centDiff_def]
  ring

@[simp]
theorem centralDiff_fracExpTerm_one_zero (L : NonuniformLattice) (a z : ℂ) :
    L.centralDiff (fracExpTerm L a 1 0) z = 0 := by
  simp [NonuniformLattice.centralDiff_def, centDiff_def]

/-- Exact central difference shift on `fracExpTerm L a 1 (k + 1)`:
`δ₀_z ([x(z) - x_k(a)]^{(k+1)} / [k+1]_L!) = [x(z) - x_{k-1}(a)]^{(k)} / [k]_L!`. -/
theorem centralDiff_fracExpTerm_one_succ (L : NonuniformLattice) (a : ℂ) (k : ℕ) {z : ℂ}
    (hstep : centDiff L.eval z ≠ 0) :
    L.centralDiff (fracExpTerm L a 1 (k + 1)) z = fracExpTerm L a 1 k z := by
  have hfn : fracExpTerm L a 1 (k + 1) =
      fun w ↦ (latticeFactorial L (k + 1))⁻¹ *
        centralGenPower L (k : ℂ) w a ((k + 1 : ℕ) : ℂ) := by
    funext w
    rw [fracExpTerm_one_order, div_eq_inv_mul]
    congr 2; push_cast; ring
  rw [hfn, centralDiff_const_mul_fn,
    centralDiff_centralGenPower_natCast L (k : ℂ) z a (k + 1) hstep,
    latticeFactorial_succ, fracExpTerm_one_order,
    show ((k + 1 : ℕ) : ℂ) - 1 = (k : ℂ) by push_cast; ring]
  have hnum_ne : latticeNum L ((k + 1 : ℕ) : ℂ) ≠ 0 := latticeNum_natCast_succ_ne_zero L k
  have hfac_ne : latticeFactorial L k ≠ 0 := latticeFactorial_ne_zero L k
  field_simp [hnum_ne, hfac_ne]

/-- Truncated polynomial eigenfunction identity at `α = 1` (finite-sum counterpart of eq.
`\ref{eq}`, L3160–3173): `δ₀_z (∑_{k=0}^N λ^k φ_k(z)) = λ ∑_{k=0}^{N-1} λ^k φ_k(z)`. -/
theorem centralDiff_fracExpTrunc_one_succ (L : NonuniformLattice) (a lam : ℂ) (N : ℕ) {z : ℂ}
    (hstep : centDiff L.eval z ≠ 0) :
    L.centralDiff (fracExpTrunc L a 1 lam (N + 1)) z = lam * fracExpTrunc L a 1 lam N z := by
  induction N with
  | zero =>
      have h1 : fracExpTrunc L a 1 lam 1 = fracExpTerm L a 1 0 := by
        funext w; simp [fracExpTrunc]
      rw [h1, centralDiff_fracExpTerm_one_zero, fracExpTrunc_zero, mul_zero]
  | succ N ih =>
      have hsplit : fracExpTrunc L a 1 lam (N + 2) =
          fun w ↦ fracExpTrunc L a 1 lam (N + 1) w +
            lam ^ (N + 1) * fracExpTerm L a 1 (N + 1) w :=
        funext (fracExpTrunc_succ L a 1 lam (N + 1))
      rw [hsplit, centralDiff_add_fn, ih, centralDiff_const_mul_fn,
        centralDiff_fracExpTerm_one_succ L a N hstep, fracExpTrunc_succ, pow_succ']
      ring

/-- Conditional infinite-series eigenfunction theorem at `α = 1` on any non-uniform lattice
(Section 9 Theorem, eq. `\ref{fra-eq}` at `α = 1`, L3104–3121): wherever the series `e(1, λ, ·)`
converges at `z - 1 / 2`, `z`, and `z + 1 / 2` and `δ x(z) ≠ 0`,
`δ₀ e(1, λ, z) = λ e(1, λ, z)`. -/
theorem centralDiff_fracExpParam_one_of_summable (L : NonuniformLattice) (a lam : ℂ) {z : ℂ}
    (hstep : centDiff L.eval z ≠ 0)
    (hplus : Summable fun k : ℕ ↦ lam ^ k * fracExpTerm L a 1 k (z + 1 / 2))
    (hminus : Summable fun k : ℕ ↦ lam ^ k * fracExpTerm L a 1 k (z - 1 / 2))
    (hz : Summable fun k : ℕ ↦ lam ^ k * fracExpTerm L a 1 k z) :
    L.centralDiff (fracExpParam L a 1 lam) z = lam * fracExpParam L a 1 lam z := by
  have ht_plus : Tendsto (fun N : ℕ ↦ fracExpTrunc L a 1 lam (N + 1) (z + 1 / 2))
      atTop (𝓝 (fracExpParam L a 1 lam (z + 1 / 2))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hplus.hasSum.tendsto_sum_nat
  have ht_minus : Tendsto (fun N : ℕ ↦ fracExpTrunc L a 1 lam (N + 1) (z - 1 / 2))
      atTop (𝓝 (fracExpParam L a 1 lam (z - 1 / 2))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hminus.hasSum.tendsto_sum_nat
  have ht_lhs : Tendsto (fun N : ℕ ↦ L.centralDiff (fracExpTrunc L a 1 lam (N + 1)) z)
      atTop (𝓝 (L.centralDiff (fracExpParam L a 1 lam) z)) := by
    simpa only [NonuniformLattice.centralDiff_def, centDiff_def] using
      (ht_plus.sub ht_minus).div_const (centDiff L.eval z)
  have ht_rhs : Tendsto (fun N : ℕ ↦ lam * fracExpTrunc L a 1 lam N z)
      atTop (𝓝 (lam * fracExpParam L a 1 lam z)) :=
    hz.hasSum.tendsto_sum_nat.const_mul lam
  exact tendsto_nhds_unique ht_lhs
    (ht_rhs.congr fun N ↦ (centralDiff_fracExpTrunc_one_succ L a lam N hstep).symm)

/-- Vanishing of the Caputo central fractional difference (`0 < Re α`) on the `k = 0` constant term
`fracExpTerm L a α 0 = 1`. -/
theorem centralCaputoDiff_fracExpTerm_zero (L : NonuniformLattice) (b a : ℂ) {α : ℂ}
    (hα : 0 < α.re) (z : ℂ) :
    centralCaputoDiff L b α (fracExpTerm L a α 0) z = 0 := by
  have hm_pos : 1 ≤ nablaCeilOrder α := nablaCeilOrder_pos hα
  have hconst : fracExpTerm L a α 0 = fun _ ↦ (1 : ℂ) := funext (fracExpTerm_zero L a α)
  have hiter0 : L.iterCentralDiff (nablaCeilOrder α) (fun _ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nablaCeilOrder α ≠ 0)
    rw [hd]
    clear hd hm_pos
    induction d with
    | zero =>
        funext w
        rw [NonuniformLattice.iterCentralDiff_succ,
          show L.iterCentralDiff 0 (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 1 from
            funext (L.iterCentralDiff_zero _)]
        simp [NonuniformLattice.centralDiff_def, centDiff_def]
    | succ d ih =>
        funext w
        rw [NonuniformLattice.iterCentralDiff_succ, ih]
        simp [NonuniformLattice.centralDiff_def, centDiff_def]
  rw [hconst, centralCaputoDiff_def, hiter0]
  simpa using centralFracSum_const_mul L (b - (nablaCeilOrder α : ℂ) / 2)
    ((nablaCeilOrder α : ℂ) - α) 0 (fun _ ↦ 0) z

private lemma centralCaputoDiff_congr_of_le_one (L : NonuniformLattice) (b : ℂ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (f g : ℂ → ℂ) (n : ℕ)
    (hfg : ∀ s ≤ n + 1, f (b + ((α : ℂ) - 1) / 2 + s) = g (b + ((α : ℂ) - 1) / 2 + s)) :
    centralCaputoDiff L (b + (α : ℂ) / 2) (α : ℂ) f (b + 1 / 2 + n) =
      centralCaputoDiff L (b + (α : ℂ) / 2) (α : ℂ) g (b + 1 / 2 + n) := by
  have hceil : nablaCeilOrder (α : ℂ) = 1 :=
    (nablaCeilOrder_eq_iff le_rfl).mpr ⟨by simp; linarith, by simp; linarith⟩
  have hiter1 : ∀ h : ℂ → ℂ, L.iterCentralDiff 1 h = L.centralDiff h := fun h ↦
    funext fun w ↦ by
      rw [NonuniformLattice.iterCentralDiff_succ,
        show L.iterCentralDiff 0 h = h from funext (L.iterCentralDiff_zero h)]
  rw [centralCaputoDiff_def, centralCaputoDiff_def, hceil, Nat.cast_one, hiter1, hiter1,
    show b + (α : ℂ) / 2 - 1 / 2 = b + ((α : ℂ) - 1) / 2 by ring]
  rcases eq_or_lt_of_le hα1 with rfl | hlt1
  · simp only [Complex.ofReal_one, sub_self, centralFracSum_zero, zero_div, add_zero]
    simp only [NonuniformLattice.centralDiff_def, centDiff_def]
    have h1 := hfg (n + 1) le_rfl
    have h0 := hfg n (by omega)
    simp only [Complex.ofReal_one, sub_self, zero_div, add_zero, Nat.cast_add, Nat.cast_one]
      at h1 h0
    rw [show b + 1 / 2 + (n : ℂ) + 1 / 2 = b + ((n : ℂ) + 1) by ring,
      show b + 1 / 2 + (n : ℂ) - 1 / 2 = b + (n : ℂ) by ring, h1, h0]
  · have hrem_ne : (1 : ℂ) - (α : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    rw [centralFracSum_eq_nablaFracSum_zero, centralFracSum_eq_nablaFracSum_zero,
      show b + 1 / 2 + (n : ℂ) - ((1 - (α : ℂ)) - 1) / 2 =
        (b + ((α : ℂ) - 1) / 2) + (n + 1 : ℕ) by push_cast; ring]
    refine nablaFracSum_congr_of_ne_zero L 0 hrem_ne fun r hr ↦ ?_
    simp only [NonuniformLattice.centralDiff_def, centDiff_def]
    have hhi : b + ((α : ℂ) - 1) / 2 + 1 + (r : ℂ) - 1 / 2 + 1 / 2 =
        b + ((α : ℂ) - 1) / 2 + ((r + 1 : ℕ) : ℂ) := by push_cast; ring
    have hlo : b + ((α : ℂ) - 1) / 2 + 1 + (r : ℂ) - 1 / 2 - 1 / 2 =
        b + ((α : ℂ) - 1) / 2 + (r : ℂ) := by ring
    rw [hhi, hlo, hfg (r + 1) (by omega), hfg r (by omega)]

/-- Graded Caputo shift identity on `fracExpTerm` for `0 < α ≤ 1` (Section 9 proof, L3138–3146):
`${}^C δ₀^α ([x(z) - x_{(k+1)α - 1}(a)]^{((k+1)α)} / [Γ((k+1)α + 1)]_L)`
`= [x(z) - x_{kα - 1}(a)]^{(kα)} / [Γ(kα + 1)]_L` at `z = a + (kα + 1)/2 + n` with coset basepoint
`a + (k + 1) α / 2`. -/
theorem centralCaputoDiff_fracExpTerm_succ (L : NonuniformLattice) (a : ℂ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (k n : ℕ)
    (hnegα : (α : ℂ) = 1 ∨ latticeNonPole L (-(α : ℂ)))
    (hu0 : latticeNonPole L (2 * a + 1 + latticeAsym L))
    (hu_k : latticeNonPole L (2 * a + k * (α : ℂ) + 1 + latticeAsym L))
    (hu_k1 : latticeNonPole L (2 * a + ((k + 1 : ℕ) : ℂ) * (α : ℂ) + 1 + latticeAsym L))
    (hu_cap : latticeNonPole L (2 * a + (k + 1 : ℕ) * (α : ℂ) + latticeAsym L)) :
    let z := a + ((k : ℂ) * (α : ℂ) + 1) / 2 + n
    centralCaputoDiff L (a + ((k + 1 : ℕ) : ℂ) * (α : ℂ) / 2) (α : ℂ)
        (fracExpTerm L a (α : ℂ) (k + 1)) z =
      fracExpTerm L a (α : ℂ) k z := by
  intro z
  have hceil : nablaCeilOrder (α : ℂ) = 1 :=
    (nablaCeilOrder_eq_iff le_rfl).mpr ⟨by simp; linarith, by simp; linarith⟩
  have hα_re : 0 < (α : ℂ).re := by simpa using hα0
  have hk1_re : 0 < (((k + 1 : ℕ) : ℂ) * (α : ℂ)).re := by
    have : ((k + 1 : ℕ) : ℂ) * (α : ℂ) = (((k + 1 : ℝ) * α : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; simp only [Complex.ofReal_re]; positivity
  set bk := a + (k : ℂ) * (α : ℂ) / 2
  have hbk_sh : bk + (α : ℂ) / 2 = a + ((k + 1 : ℕ) : ℂ) * (α : ℂ) / 2 := by
    dsimp [bk]; push_cast; ring
  have hz_bk : z = bk + 1 / 2 + n := by dsimp [z, bk]; ring
  have hcongr := centralCaputoDiff_congr_of_le_one L bk hα0 hα1
    (fracExpTerm L a (α : ℂ) (k + 1))
    (centralFracSum L bk (α : ℂ) (centralFracSum L a ((k : ℂ) * (α : ℂ)) (fun _ ↦ 1))) n
    fun s _ ↦ by
      set ws := bk + ((α : ℂ) - 1) / 2 + s
      have hws : ws = a + (((k + 1 : ℕ) : ℂ) * (α : ℂ) - 1) / 2 + s := by
        dsimp [ws, bk]; push_cast; ring
      have hcomp_s : centralFracSum L bk (α : ℂ)
          (centralFracSum L a ((k : ℂ) * (α : ℂ)) (fun _ ↦ 1)) ws =
          centralFracSum L a (((k + 1 : ℕ) : ℂ) * (α : ℂ)) (fun _ ↦ 1) ws := by
        rw [show ((k + 1 : ℕ) : ℂ) * (α : ℂ) = (k : ℂ) * (α : ℂ) + (α : ℂ) by push_cast; ring]
        refine centralFracSum_comp L a ((k : ℂ) * (α : ℂ)) (α : ℂ) (fun _ ↦ 1) ws ?_
        cases k with
        | zero => exact Or.inl (by simp)
        | succ m =>
            have hm_re : 0 < (((m + 1 : ℕ) : ℂ) * (α : ℂ)).re := by
              have : ((m + 1 : ℕ) : ℂ) * (α : ℂ) = (((m + 1 : ℝ) * α : ℝ) : ℂ) := by
                push_cast; rfl
              rw [this]; simp only [Complex.ofReal_re]; positivity
            refine Or.inr (Or.inr ⟨latticeNonPole_of_re_pos L hm_re,
              latticeNonPole_of_re_pos L hα_re,
              by convert latticeNonPole_of_re_pos L hk1_re using 1; push_cast; ring,
              by convert hu0.shift_nat 1 using 1; push_cast; ring,
              hu_k,
              by convert hu_k1 using 1; push_cast; ring⟩)
      have hconst_s := centralFracSum_const_one L a (((k + 1 : ℕ) : ℂ) * (α : ℂ)) s
        (latticeNonPole_of_re_pos L hk1_re) hu0 hu_k1
      dsimp only at hconst_s
      rw [hcomp_s, hws, hconst_s, fracExpTerm]
  rw [← hbk_sh, hz_bk, hcongr,
    centralCaputoDiff_centralFracSum_ofReal L bk hα0 _ n
      (by rw [hceil, Nat.cast_one]; exact hnegα)
      (by convert hu_k using 1; dsimp [bk]; ring)
      (by rw [hceil, Nat.cast_one]; convert hu_cap using 1; dsimp [bk]; push_cast; ring)]
  cases k with
  | zero =>
      simp
  | succ m =>
      have hm_re : 0 < (((m + 1 : ℕ) : ℂ) * (α : ℂ)).re := by
        have : ((m + 1 : ℕ) : ℂ) * (α : ℂ) = (((m + 1 : ℝ) * α : ℝ) : ℂ) := by push_cast; rfl
        rw [this]; simp only [Complex.ofReal_re]; positivity
      have hz_a : bk + 1 / 2 + (n : ℂ) =
          a + ((((m + 1 : ℕ) : ℂ) * (α : ℂ)) - 1) / 2 + (n + 1 : ℕ) := by
        dsimp [bk]; push_cast; ring
      have hconst_k := centralFracSum_const_one L a (((m + 1 : ℕ) : ℂ) * (α : ℂ)) (n + 1)
        (latticeNonPole_of_re_pos L hm_re) hu0 hu_k
      dsimp only at hconst_k
      rw [hz_a, hconst_k, ← hz_a, ← hz_bk, fracExpTerm]

end TermShiftsAndConditionalEigenfunction

/-! ## Constructive Analytic Convergence Disk on `q`-Quadratic Lattices (`α = 1`) -/

section QQuadraticConvergence

private lemma norm_cpow_ofReal {q : ℝ} (hq0 : 0 < q) (w : ℂ) :
    ‖(q : ℂ) ^ w‖ = q ^ w.re := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'),
    ← Complex.ofReal_log hq0.le, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Real.rpow_def_of_pos hq0]

private lemma rpow_le_rpow_of_le_one {q x y : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hxy : x ≤ y) :
    q ^ y ≤ q ^ x := by
  rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (Real.log_nonpos hq0.le hq1))

private lemma abs_add_abs_eq_max (A B : ℝ) : |A| + |B| = max |A + B| |A - B| := by
  apply le_antisymm
  · rcases abs_cases A with ⟨hA, _⟩ | ⟨hA, _⟩ <;> rcases abs_cases B with ⟨hB, _⟩ | ⟨hB, _⟩
    · exact le_trans (by linarith [le_abs_self (A + B)]) (le_max_left _ _)
    · exact le_trans (by linarith [le_abs_self (A - B)]) (le_max_right _ _)
    · exact le_trans (by linarith [neg_le_abs (A - B)]) (le_max_right _ _)
    · exact le_trans (by linarith [neg_le_abs (A + B)]) (le_max_left _ _)
  · rw [max_le_iff]
    constructor <;>
      rcases abs_cases (A + B) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (A - B) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases A with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases B with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma sum_max_centered_le (Mz Ma : ℝ) (hMz : 0 ≤ Mz) (hMa : 0 ≤ Ma) :
    ∀ k : ℕ, ∑ j ∈ Finset.range k, max Mz (Ma + |(k : ℝ) - 1 - 2 * (j : ℝ)|) ≤
      (Mz + 1) * min (k : ℝ) (Mz + 1) + (k : ℝ) * Ma + (k : ℝ) ^ 2 / 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · simp [min_eq_left (by linarith : (0 : ℝ) ≤ Mz + 1)]
      · rw [Nat.zero_add]
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Nat.cast_zero,
          mul_zero, sub_self, abs_zero, add_zero]
        have hmin : min (1 : ℝ) (Mz + 1) = 1 := min_eq_left (by linarith)
        rw [hmin, mul_one]
        have hmax : max Mz Ma ≤ Mz + Ma := max_le (by linarith) (by linarith)
        linarith
      · have hk_mid : ∑ j ∈ Finset.range (k + 2),
            max Mz (Ma + |((k + 2 : ℕ) : ℝ) - 1 - 2 * (j : ℝ)|) =
            2 * max Mz (Ma + ((k : ℝ) + 1)) +
              ∑ i ∈ Finset.range k, max Mz (Ma + |(k : ℝ) - 1 - 2 * (i : ℝ)|) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ]
          have h0 : |((k + 2 : ℕ) : ℝ) - 1 - 2 * (0 : ℝ)| = (k : ℝ) + 1 := by
            push_cast
            rw [show (k : ℝ) + 2 - 1 - 2 * 0 = (k : ℝ) + 1 by ring]
            exact abs_of_nonneg (by positivity)
          have htop : |((k + 2 : ℕ) : ℝ) - 1 - 2 * ((k + 1 : ℕ) : ℝ)| = (k : ℝ) + 1 := by
            push_cast
            rw [show (k : ℝ) + 2 - 1 - 2 * ((k : ℝ) + 1) = -((k : ℝ) + 1) by ring, abs_neg]
            exact abs_of_nonneg (by positivity)
          have hinner : ∑ x ∈ Finset.range k,
              max Mz (Ma + |((k + 2 : ℕ) : ℝ) - 1 - 2 * ((x + 1 : ℕ) : ℝ)|) =
              ∑ i ∈ Finset.range k, max Mz (Ma + |(k : ℝ) - 1 - 2 * (i : ℝ)|) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 2
            push_cast
            congr 1; ring
          rw [Nat.cast_zero, h0, htop, hinner]
          ring
        have hih := ih k (by omega)
        rw [hk_mid]
        by_cases hge : Mz ≤ (k : ℝ) + 1
        · have hmax : max Mz (Ma + ((k : ℝ) + 1)) = Ma + ((k : ℝ) + 1) :=
            max_eq_right (by linarith)
          have hmin_le : min (k : ℝ) (Mz + 1) ≤ min ((k + 2 : ℕ) : ℝ) (Mz + 1) :=
            min_le_min (by push_cast; linarith) le_rfl
          have hnonneg : 0 ≤ (Mz + 1) *
              (min ((k + 2 : ℕ) : ℝ) (Mz + 1) - min (k : ℝ) (Mz + 1)) :=
            mul_nonneg (by linarith) (sub_nonneg.mpr hmin_le)
          rw [hmax]
          push_cast at hnonneg ⊢
          rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
          linarith
        · push Not at hge
          have hmin0 : min (k : ℝ) (Mz + 1) = (k : ℝ) := min_eq_left (by linarith)
          have hmin2 : min ((k + 2 : ℕ) : ℝ) (Mz + 1) = ((k + 2 : ℕ) : ℝ) :=
            min_eq_left (by push_cast; linarith)
          have hmax : max Mz (Ma + ((k : ℝ) + 1)) ≤ Mz + Ma + ((k : ℝ) + 1) :=
            max_le (by linarith) (by linarith)
          rw [hmin2]
          rw [hmin0] at hih
          push_cast
          linarith

private lemma norm_symQNum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (μ : ℂ) :
    let D := ‖(q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))‖
    ‖symQNum q μ‖ ≤ (2 / D) * q ^ (-|μ.re| / 2) := by
  intro D
  rw [symQNum_def, norm_div]
  have hD_pos : 0 < D := norm_pos_iff.mpr (symQNum_denom_ne_zero hq0 hq1.ne)
  have h1 : ‖(q : ℂ) ^ (μ / 2)‖ ≤ q ^ (-|μ.re| / 2) := by
    rw [norm_cpow_ofReal hq0]
    refine rpow_le_rpow_of_le_one hq0 hq1.le ?_
    have : -|μ.re| ≤ μ.re := neg_abs_le μ.re
    have hre : (μ / 2).re = μ.re / 2 := by simp [Complex.div_ofNat]
    rw [hre]; linarith
  have h2 : ‖(q : ℂ) ^ (-μ / 2)‖ ≤ q ^ (-|μ.re| / 2) := by
    rw [norm_cpow_ofReal hq0]
    refine rpow_le_rpow_of_le_one hq0 hq1.le ?_
    have : -|μ.re| ≤ -μ.re := by linarith [le_abs_self μ.re]
    have hre : (-μ / 2).re = -μ.re / 2 := by simp [Complex.div_ofNat]
    rw [hre]; linarith
  have hnum : ‖(q : ℂ) ^ (μ / 2) - (q : ℂ) ^ (-μ / 2)‖ ≤ 2 * q ^ (-|μ.re| / 2) :=
    le_trans (norm_sub_le _ _) (by linarith)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum hD_pos.le

private lemma norm_symQNum_nat_succ_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r : ℕ) :
    let D := ‖(q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))‖
    ((1 - q) / D) * q ^ (-((r : ℝ) + 1) / 2) ≤ ‖symQNum q ((r + 1 : ℕ) : ℂ)‖ := by
  intro D
  have hD_pos : 0 < D := norm_pos_iff.mpr (symQNum_denom_ne_zero hq0 hq1.ne)
  rw [symQNum_def, norm_div, norm_sub_rev]
  have hlo_norm : ‖(q : ℂ) ^ (-(((r + 1 : ℕ) : ℂ) / 2))‖ = q ^ (-((r : ℝ) + 1) / 2) := by
    rw [norm_cpow_ofReal hq0]
    congr 1; simp [Complex.div_ofNat]; ring
  have hhi_norm : ‖(q : ℂ) ^ (((r + 1 : ℕ) : ℂ) / 2)‖ =
      q ^ (-((r : ℝ) + 1) / 2) * q ^ ((r : ℝ) + 1) := by
    rw [norm_cpow_ofReal hq0, ← Real.rpow_add hq0]
    congr 1; simp [Complex.div_ofNat]; ring
  have hqr_le : q ^ ((r : ℝ) + 1) ≤ q := by
    simpa only [Real.rpow_one] using rpow_le_rpow_of_le_one hq0 hq1.le
      (by linarith [Nat.cast_nonneg (α := ℝ) r] : (1 : ℝ) ≤ (r : ℝ) + 1)
  have hqneg_pos : 0 < q ^ (-((r : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hq0 _
  have hdiff : (1 - q) * q ^ (-((r : ℝ) + 1) / 2) ≤
      ‖(q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) - (q : ℂ) ^ (((r + 1 : ℕ) : ℂ) / 2)‖ := by
    rw [show -((r + 1 : ℕ) : ℂ) / 2 = -(((r + 1 : ℕ) : ℂ) / 2) by ring]
    have hrev := norm_sub_norm_le ((q : ℂ) ^ (-(((r + 1 : ℕ) : ℂ) / 2)))
      ((q : ℂ) ^ (((r + 1 : ℕ) : ℂ) / 2))
    rw [hlo_norm, hhi_norm] at hrev
    have hmul : q ^ (-((r : ℝ) + 1) / 2) * q ^ ((r : ℝ) + 1) ≤
        q ^ (-((r : ℝ) + 1) / 2) * q :=
      mul_le_mul_of_nonneg_left hqr_le hqneg_pos.le
    linarith
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hdiff hD_pos.le

private lemma norm_symQFactorial_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    let D := ‖(q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))‖
    (((1 - q) / D) ^ k) * q ^ (-(k : ℝ) ^ 2 / 4 - (k : ℝ) / 4) ≤ ‖symQFactorial q k‖ := by
  intro D
  have hD_pos : 0 < D := norm_pos_iff.mpr (symQNum_denom_ne_zero hq0 hq1.ne)
  induction k with
  | zero => simp
  | succ k ih =>
      have hk1 : symQFactorial q (k + 1) =
          symQFactorial q k * symQNum q ((k + 1 : ℕ) : ℂ) := by
        rw [symQFactorial_def, symQPochhammer_succ, ← symQFactorial_def]
        congr 2; push_cast; ring
      rw [hk1, norm_mul]
      have hstep := norm_symQNum_nat_succ_ge hq0 hq1 k
      dsimp only at hstep
      have hmul := mul_le_mul ih hstep
        (mul_nonneg (div_nonneg (by linarith) hD_pos.le) (Real.rpow_pos_of_pos hq0 _).le)
        (norm_nonneg _)
      refine le_trans ?_ hmul
      have hexp : q ^ (-((k + 1 : ℕ) : ℝ) ^ 2 / 4 - ((k + 1 : ℕ) : ℝ) / 4) =
          q ^ (-(k : ℝ) ^ 2 / 4 - (k : ℝ) / 4) * q ^ (-((k : ℝ) + 1) / 2) := by
        rw [← Real.rpow_add hq0]
        congr 1; push_cast; ring
      rw [pow_succ, hexp]
      exact le_of_eq (by ring)

/-- Explicit `z`-dependent envelope constant `q ^ (-((|(2z + c').re| + 1)² / 2))` bounding the
fractional exponential series on a `q`-quadratic lattice (`0 < q < 1`). -/
noncomputable def qFracExpConst (q : ℝ) (L : NonuniformLattice) (z : ℂ) : ℝ :=
  q ^ (-((|((2 * z + latticeAsym L).re)| + 1) ^ 2 / 2))

/-- Explicit `z`-independent geometric growth base for `fracExpTerm L a 1 k z` on a `q`-quadratic
lattice `L` (`0 < q < 1`). -/
noncomputable def qFracExpBase (q : ℝ) (L : NonuniformLattice) (a : ℂ) : ℝ :=
  let D := ‖(q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))‖
  (4 * ‖latticeScale L‖ / (D * (1 - q))) * q ^ (1 / 4 - |((2 * a + latticeAsym L).re)| / 2)

/-- Positive analytic convergence radius `(qFracExpBase q L a)⁻¹ > 0` in `λ` for `e(1, λ, z)` on a
`q`-quadratic lattice, independent of `z ∈ ℂ`. -/
noncomputable def qFracExpRadius (q : ℝ) (L : NonuniformLattice) (a : ℂ) : ℝ :=
  (qFracExpBase q L a)⁻¹

theorem qFracExpConst_pos {q : ℝ} (hq0 : 0 < q) (L : NonuniformLattice) (z : ℂ) :
    0 < qFracExpConst q L z :=
  Real.rpow_pos_of_pos hq0 _

theorem qFracExpBase_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a : ℂ) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    0 < qFracExpBase q L a := by
  intro L
  dsimp [qFracExpBase]
  have hD : 0 < ‖(q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))‖ :=
    norm_pos_iff.mpr (symQNum_denom_ne_zero hq0 hq1.ne)
  have hsc : 0 < ‖latticeScale L‖ := norm_pos_iff.mpr (latticeScale_ne_zero L)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hpow : 0 < q ^ (1 / 4 - |((2 * a + latticeAsym L).re)| / 2) := Real.rpow_pos_of_pos hq0 _
  positivity

theorem qFracExpRadius_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a : ℂ) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    0 < qFracExpRadius q L a :=
  inv_pos.mpr (qFracExpBase_pos hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a)

/-- Uniform geometric bound on `fracExpTerm L a 1 k z` across all `k ∈ ℕ` and `z ∈ ℂ` on a
`q`-quadratic lattice: the quadratic `q`-exponents `-k²/4` in numerator and denominator cancel
identically, leaving `‖fracExpTerm L a 1 k z‖ ≤ C(z) * B(a)^k`. -/
theorem norm_fracExpTerm_qQuadratic_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a : ℂ) (k : ℕ) (z : ℂ) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    ‖fracExpTerm L a 1 k z‖ ≤ qFracExpConst q L z * (qFracExpBase q L a) ^ k := by
  intro L
  set D := ‖(q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))‖
  have hD_pos : 0 < D := norm_pos_iff.mpr (symQNum_denom_ne_zero hq0 hq1.ne)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  set Mz := |((2 * z + latticeAsym L).re)|
  set Ma := |((2 * a + latticeAsym L).re)|
  -- Bound the numerator `centralGenPower L (k - 1) z a k`
  have hnum_prod : ‖centralGenPower L ((k : ℂ) - 1) z a (k : ℂ)‖ ≤
      ((4 * ‖latticeScale L‖ / D ^ 2) ^ k) *
        q ^ (-(1 / 2) * ∑ j ∈ Finset.range k, max Mz (Ma + |(k : ℝ) - 1 - 2 * (j : ℝ)|)) := by
    rw [centralGenPower_natCast, norm_prod]
    have hterm : ∀ j ∈ Finset.range k,
        ‖L.eval z - L.shift (((k : ℂ) - 1) - 2 * (j : ℂ)) a‖ ≤
          (4 * ‖latticeScale L‖ / D ^ 2) *
            q ^ (-(1 / 2) * max Mz (Ma + |(k : ℝ) - 1 - 2 * (j : ℝ)|)) := by
      intro j _
      set dj : ℂ := ((k : ℂ) - 1 - 2 * (j : ℂ)) / 2
      have hfac : L.eval z - L.shift (((k : ℂ) - 1) - 2 * (j : ℂ)) a =
          latticeScale L * symQNum q (z - (a + dj)) *
            symQNum q (z + (a + dj) + latticeAsym L) := by
        have hf := latticeDiff_factor L 0 z (a + dj)
        rw [L.shift_zero, L.shift_zero, add_zero] at hf
        rw [show L.shift (((k : ℂ) - 1) - 2 * (j : ℂ)) a = L.eval (a + dj) by rw [L.shift_def],
          hf,
          show latticeNum L (z - (a + dj)) = symQNum q (z - (a + dj)) from
            latticeNum_qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ _,
          show latticeNum L (z + (a + dj) + latticeAsym L) =
            symQNum q (z + (a + dj) + latticeAsym L) from
            latticeNum_qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ _]
      rw [hfac, norm_mul, norm_mul]
      have hb1 := norm_symQNum_le hq0 hq1 (z - (a + dj))
      have hb2 := norm_symQNum_le hq0 hq1 (z + (a + dj) + latticeAsym L)
      dsimp only at hb1 hb2
      have h12 := mul_le_mul (mul_le_mul_of_nonneg_left hb1 (norm_nonneg (latticeScale L))) hb2
        (norm_nonneg (symQNum q (z + (a + dj) + latticeAsym L)))
        (mul_nonneg (norm_nonneg (latticeScale L))
          (mul_nonneg (div_nonneg zero_le_two hD_pos.le) (Real.rpow_pos_of_pos hq0 _).le))
      refine le_trans h12 ?_
      set A := (z - (a + dj)).re
      set B := (z + (a + dj) + latticeAsym L).re
      have hprod_eq : ‖latticeScale L‖ * (2 / D * q ^ (-|A| / 2)) * (2 / D * q ^ (-|B| / 2)) =
          (4 * ‖latticeScale L‖ / D ^ 2) * q ^ (-(1 / 2) * (|A| + |B|)) := by
        have hq_sum : q ^ (-|A| / 2) * q ^ (-|B| / 2) = q ^ (-(1 / 2) * (|A| + |B|)) := by
          rw [← Real.rpow_add hq0]; congr 1; ring
        calc ‖latticeScale L‖ * (2 / D * q ^ (-|A| / 2)) * (2 / D * q ^ (-|B| / 2))
            = (4 * ‖latticeScale L‖ / D ^ 2) * (q ^ (-|A| / 2) * q ^ (-|B| / 2)) := by
                field_simp [hD_pos.ne']; ring
          _ = (4 * ‖latticeScale L‖ / D ^ 2) * q ^ (-(1 / 2) * (|A| + |B|)) := by rw [hq_sum]
      rw [hprod_eq]
      refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_one hq0 hq1.le ?_) (by positivity)
      have hAB_sum : |A + B| = Mz := by
        dsimp [A, B, Mz]
        congr 1
        simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
        ring
      have hAB_diff : |A - B| ≤ Ma + |(k : ℝ) - 1 - 2 * (j : ℝ)| := by
        have hd_re : 2 * dj.re = (k : ℝ) - 1 - 2 * (j : ℝ) := by
          dsimp [dj]
          simp [Complex.div_ofNat]
          ring
        have hdiff_eq : A - B = -((2 * a + latticeAsym L).re) - ((k : ℝ) - 1 - 2 * (j : ℝ)) := by
          dsimp [A, B]
          simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
          linarith
        change |A - B| ≤ |(2 * a + latticeAsym L).re| + |(k : ℝ) - 1 - 2 * (j : ℝ)|
        rw [hdiff_eq]
        rcases abs_cases ((2 * a + latticeAsym L).re) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases ((k : ℝ) - 1 - 2 * (j : ℝ)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases (-((2 * a + latticeAsym L).re) - ((k : ℝ) - 1 - 2 * (j : ℝ)))
            with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hmax_le : max |A + B| |A - B| ≤ max Mz (Ma + |(k : ℝ) - 1 - 2 * (j : ℝ)|) := by
        rw [hAB_sum]
        exact max_le_max le_rfl hAB_diff
      rw [abs_add_abs_eq_max A B]
      linarith
    have hprod_le : (∏ j ∈ Finset.range k,
        ‖L.eval z - L.shift (((k : ℂ) - 1) - 2 * (j : ℂ)) a‖) ≤
        ∏ j ∈ Finset.range k,
          (4 * ‖latticeScale L‖ / D ^ 2) *
            q ^ (-(1 / 2) * max Mz (Ma + |(k : ℝ) - 1 - 2 * (j : ℝ)|)) := by
      have haux : ∀ m ≤ k, (∏ j ∈ Finset.range m,
          ‖L.eval z - L.shift (((k : ℂ) - 1) - 2 * (j : ℂ)) a‖) ≤
          ∏ j ∈ Finset.range m,
            (4 * ‖latticeScale L‖ / D ^ 2) *
              q ^ (-(1 / 2) * max Mz (Ma + |(k : ℝ) - 1 - 2 * (j : ℝ)|)) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            exact mul_le_mul (ihm (by omega))
              (hterm m (Finset.mem_range.mpr (by omega))) (norm_nonneg _)
              (Finset.prod_nonneg fun j _ ↦ mul_nonneg (by positivity)
                (Real.rpow_pos_of_pos hq0 _).le)
      exact haux k le_rfl
    refine le_trans hprod_le (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hrpow_prod : ∀ m : ℕ, (∏ j ∈ Finset.range m,
        q ^ (-(1 / 2) * max Mz (Ma + |(k : ℝ) - 1 - 2 * (j : ℝ)|))) =
        q ^ (-(1 / 2) * ∑ j ∈ Finset.range m, max Mz (Ma + |(k : ℝ) - 1 - 2 * (j : ℝ)|)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
          rw [Finset.prod_range_succ, ihm, ← Real.rpow_add hq0, Finset.sum_range_succ, mul_add]
    exact hrpow_prod k
  -- Apply `sum_max_centered_le` to bound the numerator exponent
  have hsum_ub : ∑ j ∈ Finset.range k, max Mz (Ma + |(k : ℝ) - 1 - 2 * (j : ℝ)|) ≤
      (Mz + 1) ^ 2 + (k : ℝ) * Ma + (k : ℝ) ^ 2 / 2 := by
    have hs := sum_max_centered_le Mz Ma (abs_nonneg _) (abs_nonneg _) k
    have hmin : min (k : ℝ) (Mz + 1) ≤ Mz + 1 := min_le_right _ _
    have hmul : (Mz + 1) * min (k : ℝ) (Mz + 1) ≤ (Mz + 1) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hmin (by positivity)
    linarith
  have hnum_ub : ‖centralGenPower L ((k : ℂ) - 1) z a (k : ℂ)‖ ≤
      ((4 * ‖latticeScale L‖ / D ^ 2) ^ k) *
        q ^ (-((Mz + 1) ^ 2 / 2) - (k : ℝ) * (Ma / 2) - (k : ℝ) ^ 2 / 4) := by
    refine le_trans hnum_prod (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine rpow_le_rpow_of_le_one hq0 hq1.le ?_
    linarith
  -- Combine numerator upper bound with `norm_symQFactorial_ge`
  have hfac_eq : latticeFactorial L k = symQFactorial q k := by
    dsimp [L]; rw [latticeFactorial_def, latticePochhammer_qQuadratic, symQFactorial_def]
  have hden_lb := norm_symQFactorial_ge hq0 hq1 k
  dsimp only at hden_lb
  have hden_pos : 0 < (((1 - q) / D) ^ k) * q ^ (-(k : ℝ) ^ 2 / 4 - (k : ℝ) / 4) := by
    have : 0 < q ^ (-(k : ℝ) ^ 2 / 4 - (k : ℝ) / 4) := Real.rpow_pos_of_pos hq0 _
    positivity
  rw [fracExpTerm_one_order, norm_div, hfac_eq]
  have hdiv_le : ‖centralGenPower L ((k : ℂ) - 1) z a (k : ℂ)‖ / ‖symQFactorial q k‖ ≤
      (((4 * ‖latticeScale L‖ / D ^ 2) ^ k) *
          q ^ (-((Mz + 1) ^ 2 / 2) - (k : ℝ) * (Ma / 2) - (k : ℝ) ^ 2 / 4)) /
        ((((1 - q) / D) ^ k) * q ^ (-(k : ℝ) ^ 2 / 4 - (k : ℝ) / 4)) := by
    calc ‖centralGenPower L ((k : ℂ) - 1) z a (k : ℂ)‖ / ‖symQFactorial q k‖
        ≤ ‖centralGenPower L ((k : ℂ) - 1) z a (k : ℂ)‖ /
            ((((1 - q) / D) ^ k) * q ^ (-(k : ℝ) ^ 2 / 4 - (k : ℝ) / 4)) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_lb
      _ ≤ _ := div_le_div_of_nonneg_right hnum_ub hden_pos.le
  refine le_trans hdiv_le (le_of_eq ?_)
  have hq_pow_k : (q ^ (1 / 4 - Ma / 2)) ^ k = q ^ ((k : ℝ) * (1 / 4 - Ma / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_comm]
  have hq_split : q ^ (-((Mz + 1) ^ 2 / 2) - (k : ℝ) * (Ma / 2) - (k : ℝ) ^ 2 / 4) =
      q ^ (-((Mz + 1) ^ 2 / 2)) * (q ^ (1 / 4 - Ma / 2)) ^ k *
        q ^ (-(k : ℝ) ^ 2 / 4 - (k : ℝ) / 4) := by
    rw [hq_pow_k, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    congr 1; ring
  have hq_quad_ne : q ^ (-(k : ℝ) ^ 2 / 4 - (k : ℝ) / 4) ≠ 0 :=
    (Real.rpow_pos_of_pos hq0 _).ne'
  rw [hq_split, qFracExpConst, qFracExpBase]
  dsimp [Mz, Ma, D]
  rw [mul_pow]
  have hrat_pow : ((4 * ‖latticeScale L‖ / D ^ 2) ^ k) / (((1 - q) / D) ^ k) =
      (4 * ‖latticeScale L‖ / (D * (1 - q))) ^ k := by
    rw [← div_pow]
    congr 1
    field_simp [hD_pos.ne', h1q_pos.ne']
  calc (4 * ‖latticeScale L‖ / D ^ 2) ^ k *
          (q ^ (-((Mz + 1) ^ 2 / 2)) * (q ^ (1 / 4 - Ma / 2)) ^ k *
            q ^ (-(k : ℝ) ^ 2 / 4 - (k : ℝ) / 4)) /
          (((1 - q) / D) ^ k * q ^ (-(k : ℝ) ^ 2 / 4 - (k : ℝ) / 4))
      = q ^ (-((Mz + 1) ^ 2 / 2)) *
          (((4 * ‖latticeScale L‖ / D ^ 2) ^ k) / (((1 - q) / D) ^ k)) *
          (q ^ (1 / 4 - Ma / 2)) ^ k := by
        field_simp [hD_pos.ne', h1q_pos.ne', hq_quad_ne]
    _ = q ^ (-((Mz + 1) ^ 2 / 2)) *
          ((4 * ‖latticeScale L‖ / (D * (1 - q))) ^ k * (q ^ (1 / 4 - Ma / 2)) ^ k) := by
        rw [hrat_pow, mul_assoc]

/-- Absolute convergence of `e(1, λ, z)` on all of `ℂ` whenever `‖λ‖ < qFracExpRadius q L a`. -/
theorem summable_fracExpParam_qQuadratic {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a lam : ℂ)
    (hlam : ‖lam‖ < qFracExpRadius q (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) a) (z : ℂ) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    Summable fun k : ℕ ↦ lam ^ k * fracExpTerm L a 1 k z := by
  intro L
  have hB_pos : 0 < qFracExpBase q L a := qFracExpBase_pos hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a
  have hr_lt1 : ‖lam‖ * qFracExpBase q L a < 1 := by
    have hm := mul_lt_mul_of_pos_right hlam hB_pos
    rwa [qFracExpRadius, inv_mul_cancel₀ hB_pos.ne'] at hm
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) hr_lt1).mul_left (qFracExpConst q L z))
    fun k ↦ ?_
  rw [norm_mul, norm_pow, mul_pow,
    show qFracExpConst q L z * (‖lam‖ ^ k * qFracExpBase q L a ^ k) =
      ‖lam‖ ^ k * (qFracExpConst q L z * qFracExpBase q L a ^ k) by ring]
  exact mul_le_mul_of_nonneg_left
    (norm_fracExpTerm_qQuadratic_le hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a k z) (by positivity)

/-- Unconditional Section 9 Eigenfunction Theorem on `q`-quadratic lattices (`\ref{fra-eq}` at
`α = 1`, L3104–3121): for every `‖λ‖ < qFracExpRadius q L a` and `z ∈ ℂ` with `δ x(z) ≠ 0`,
`δ₀ e(1, λ, z) = λ e(1, λ, z)`. -/
theorem centralDiff_fracExpParam_qQuadratic {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a lam : ℂ)
    (hlam : ‖lam‖ < qFracExpRadius q (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) a)
    {z : ℂ}
    (hstep : centDiff (NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂).eval z ≠ 0) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    L.centralDiff (fracExpParam L a 1 lam) z = lam * fracExpParam L a 1 lam z :=
  centralDiff_fracExpParam_one_of_summable _ a lam hstep
    (summable_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a lam hlam (z + 1 / 2))
    (summable_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a lam hlam (z - 1 / 2))
    (summable_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a lam hlam z)

/-- Sub-radius guaranteeing both global convergence and `e(1, λ, z₀) ≠ 0`. -/
noncomputable def qFracExpNonzeroRadius (q : ℝ) (L : NonuniformLattice) (a z₀ : ℂ) : ℝ :=
  ((qFracExpConst q L z₀ + 1) * qFracExpBase q L a)⁻¹

theorem qFracExpNonzeroRadius_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a z₀ : ℂ) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    0 < qFracExpNonzeroRadius q L a z₀ := by
  intro L
  have hC : 0 < qFracExpConst q L z₀ := qFracExpConst_pos hq0 L z₀
  have hB : 0 < qFracExpBase q L a := qFracExpBase_pos hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a
  exact inv_pos.mpr (by positivity)

theorem qFracExpNonzeroRadius_lt_radius {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a z₀ : ℂ) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    qFracExpNonzeroRadius q L a z₀ < qFracExpRadius q L a := by
  intro L
  have hC : 0 < qFracExpConst q L z₀ := qFracExpConst_pos hq0 L z₀
  have hB : 0 < qFracExpBase q L a := qFracExpBase_pos hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a
  rw [qFracExpNonzeroRadius, qFracExpRadius, inv_lt_inv₀ (by positivity) hB]
  nlinarith

theorem fracExpParam_qQuadratic_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a z₀ lam : ℂ)
    (hlam : ‖lam‖ < qFracExpNonzeroRadius q (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) a z₀) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    fracExpParam L a 1 lam z₀ ≠ 0 := by
  intro L
  have hrad : ‖lam‖ < qFracExpRadius q L a :=
    lt_trans hlam (qFracExpNonzeroRadius_lt_radius hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a z₀)
  have hsum := summable_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a lam hrad z₀
  set C := qFracExpConst q L z₀
  set B := qFracExpBase q L a
  have hC_pos : 0 < C := qFracExpConst_pos hq0 L z₀
  have hB_pos : 0 < B := qFracExpBase_pos hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a
  set r := ‖lam‖ * B
  have hr_nonneg : 0 ≤ r := by positivity
  have hCr_lt1 : (C + 1) * r < 1 := by
    have hpos : 0 < (C + 1) * B := by positivity
    have hm := mul_lt_mul_of_pos_right hlam hpos
    rw [qFracExpNonzeroRadius, inv_mul_cancel₀ hpos.ne'] at hm
    dsimp [r]; linarith
  have hr_lt1 : r < 1 := by nlinarith
  have hsplit := hsum.tsum_eq_zero_add
  simp only [pow_zero, fracExpTerm_zero, mul_one] at hsplit
  have htail_sum : Summable fun m : ℕ ↦ lam ^ (m + 1) * fracExpTerm L a 1 (m + 1) z₀ :=
    hsum.comp_injective Nat.succ_injective
  have hmaj_sum : Summable fun m : ℕ ↦ C * r ^ (m + 1) := by
    have h1 : (fun m : ℕ ↦ C * r ^ (m + 1)) = fun m : ℕ ↦ (C * r) * r ^ m := by
      funext m; rw [pow_succ']; ring
    rw [h1]
    exact (summable_geometric_of_lt_one hr_nonneg hr_lt1).mul_left (C * r)
  have htail_norm : ‖∑' m : ℕ, lam ^ (m + 1) * fracExpTerm L a 1 (m + 1) z₀‖ < 1 := by
    have hle1 : ‖∑' m : ℕ, lam ^ (m + 1) * fracExpTerm L a 1 (m + 1) z₀‖ ≤
        ∑' m : ℕ, ‖lam ^ (m + 1) * fracExpTerm L a 1 (m + 1) z₀‖ :=
      norm_tsum_le_tsum_norm htail_sum.norm
    have hle2 : (∑' m : ℕ, ‖lam ^ (m + 1) * fracExpTerm L a 1 (m + 1) z₀‖) ≤
        ∑' m : ℕ, C * r ^ (m + 1) := by
      refine Summable.tsum_le_tsum (fun m ↦ ?_) htail_sum.norm hmaj_sum
      rw [norm_mul, norm_pow, show r ^ (m + 1) = ‖lam‖ ^ (m + 1) * B ^ (m + 1) by
        dsimp [r]; rw [mul_pow], ← mul_assoc, mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_fracExpTerm_qQuadratic_le hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a (m + 1) z₀) (by positivity)
    have hgeo : (∑' m : ℕ, C * r ^ (m + 1)) = C * r * (1 - r)⁻¹ := by
      have h1 : (fun m : ℕ ↦ C * r ^ (m + 1)) = fun m : ℕ ↦ (C * r) * r ^ m := by
        funext m; rw [pow_succ']; ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt1]
    have hlt : C * r * (1 - r)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by linarith)]
      linarith
    linarith
  intro h0
  rw [fracExpParam, hsplit] at h0
  have heq : (∑' m : ℕ, lam ^ (m + 1) * fracExpTerm L a 1 (m + 1) z₀) = -1 := by
    linear_combination h0
  rw [heq, norm_neg, norm_one] at htail_norm
  exact lt_irrefl 1 htail_norm

end QQuadraticConvergence

/-! ## Polynomial Central Difference Equations (`\ref{eq2}`), Linear Independence, and Harmonic
Motion (`\ref{eq3}`) -/

section HigherOrderAndTrigonometric

private lemma iterCentralDiff_add (L : NonuniformLattice) (r : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    L.iterCentralDiff r (fun w ↦ f w + g w) z =
      L.iterCentralDiff r f z + L.iterCentralDiff r g z := by
  induction r generalizing z with
  | zero => simp [NonuniformLattice.iterCentralDiff_zero]
  | succ r ih =>
      rw [NonuniformLattice.iterCentralDiff_succ, NonuniformLattice.iterCentralDiff_succ,
        NonuniformLattice.iterCentralDiff_succ, show L.iterCentralDiff r (fun w ↦ f w + g w) =
          (fun w ↦ L.iterCentralDiff r f w + L.iterCentralDiff r g w) from funext ih,
        centralDiff_add_fn]

private lemma iterCentralDiff_const_mul (L : NonuniformLattice) (r : ℕ) (c : ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    L.iterCentralDiff r (fun w ↦ c * f w) z = c * L.iterCentralDiff r f z := by
  induction r generalizing z with
  | zero => simp [NonuniformLattice.iterCentralDiff_zero]
  | succ r ih =>
      rw [NonuniformLattice.iterCentralDiff_succ, NonuniformLattice.iterCentralDiff_succ,
        show L.iterCentralDiff r (fun w ↦ c * f w) = (fun w ↦ c * L.iterCentralDiff r f w)
          from funext ih,
        centralDiff_const_mul_fn]

private lemma iterCentralDiff_finset_sum {ι : Type*} (L : NonuniformLattice) (r : ℕ)
    (s : Finset ι) (g : ι → ℂ → ℂ) (z : ℂ) :
    L.iterCentralDiff r (fun w ↦ ∑ i ∈ s, g i w) z =
      ∑ i ∈ s, L.iterCentralDiff r (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      simpa using iterCentralDiff_const_mul L r 0 (fun _ ↦ 0) z
  | @insert i₀ s hi₀ ih =>
      simp_rw [Finset.sum_insert hi₀]
      rw [iterCentralDiff_add, ih]

/-- Iterated `r`-th central difference of `e(1, λ, z)` on a `q`-quadratic lattice:
`δ₀^r e(1, λ, z) = λ^r e(1, λ, z)`. -/
theorem iterCentralDiff_fracExpParam_qQuadratic {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a lam : ℂ)
    (hlam : ‖lam‖ < qFracExpRadius q (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) a)
    (r : ℕ) {z : ℂ}
    (hsteps : ∀ d : ℤ, d.natAbs < r →
      centDiff (NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂).eval
        (z + (d : ℂ) / 2) ≠ 0) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    L.iterCentralDiff r (fracExpParam L a 1 lam) z =
      lam ^ r * fracExpParam L a 1 lam z := by
  intro L
  induction r generalizing z with
  | zero => simp [NonuniformLattice.iterCentralDiff_zero]
  | succ r ih =>
      have hz0 : centDiff L.eval z ≠ 0 := by
        simpa using hsteps 0 (Nat.succ_pos r)
      have hhi : L.iterCentralDiff r (fracExpParam L a 1 lam) (z + 1 / 2) =
          lam ^ r * fracExpParam L a 1 lam (z + 1 / 2) := by
        refine ih fun d hd ↦ ?_
        convert hsteps (d + 1) (by omega) using 2
        push_cast; ring
      have hlo : L.iterCentralDiff r (fracExpParam L a 1 lam) (z - 1 / 2) =
          lam ^ r * fracExpParam L a 1 lam (z - 1 / 2) := by
        refine ih fun d hd ↦ ?_
        convert hsteps (d - 1) (by omega) using 2
        push_cast; ring
      rw [NonuniformLattice.iterCentralDiff_succ, NonuniformLattice.centralDiff_def, centDiff_def,
        hhi, hlo, ← mul_sub, mul_div_assoc, ← centDiff_def, ← NonuniformLattice.centralDiff_def,
        centralDiff_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a lam hlam hz0,
        ← mul_assoc, ← pow_succ]

/-- Constant-coefficient polynomial central difference operator
`(∑_{r=0}^n a_r δ₀^r) f(z)` (Example `\ref{eq2}`, L3231–3238, specialized to `α = 1` where
`{}^S δ^{r} = δ₀^r` by `seqCentralRLDiff_one_eq_iterCentralDiff`). -/
noncomputable def centralDiffPolyOp (L : NonuniformLattice) (p : Polynomial ℂ)
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (p.natDegree + 1), p.coeff r * L.iterCentralDiff r f z

/-- Characteristic-polynomial action of `centralDiffPolyOp` on `e(1, λ, z)` (Example `\ref{eq2}` /
eq. `\ref{eq21}`, L3241–3250): `(p(δ₀) e(1, λ, ·))(z) = p(λ) e(1, λ, z)`. -/
theorem centralDiffPolyOp_fracExpParam_qQuadratic {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a lam : ℂ)
    (hlam : ‖lam‖ < qFracExpRadius q (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) a)
    (p : Polynomial ℂ) {z : ℂ}
    (hsteps : ∀ d : ℤ, d.natAbs < p.natDegree + 1 →
      centDiff (NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂).eval
        (z + (d : ℂ) / 2) ≠ 0) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    centralDiffPolyOp L p (fracExpParam L a 1 lam) z =
      p.eval lam * fracExpParam L a 1 lam z := by
  intro L
  rw [centralDiffPolyOp, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < p.natDegree + 1 := Finset.mem_range.mp hr
  have hit := iterCentralDiff_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a lam hlam r
    (z := z) fun d hd ↦ hsteps d (lt_trans hd hr_lt)
  dsimp only at hit
  rw [hit, mul_assoc]

/-- Root corollary for Example `\ref{eq2}` (L3248–3250): if `p(λ) = 0`, then `e(1, λ, z)` solves
`(p(δ₀) f)(z) = 0`. -/
theorem centralDiffPolyOp_fracExpParam_eq_zero_of_isRoot {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a lam : ℂ)
    (hlam : ‖lam‖ < qFracExpRadius q (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) a)
    (p : Polynomial ℂ) (hroot : p.IsRoot lam) {z : ℂ}
    (hsteps : ∀ d : ℤ, d.natAbs < p.natDegree + 1 →
      centDiff (NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂).eval
        (z + (d : ℂ) / 2) ≠ 0) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    centralDiffPolyOp L p (fracExpParam L a 1 lam) z = 0 := by
  intro L
  have hp := centralDiffPolyOp_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a lam hlam p hsteps
  dsimp only at hp
  rw [hp, Polynomial.IsRoot.def.mp hroot, zero_mul]

/-- Linear independence of `i ↦ e(1, λ_i, ·)` over `ℂ` for pairwise distinct eigenvalues `λ_i`
(Example `\ref{eq2}`, L3251–3256). -/
theorem linearIndependent_fracExpParam_qQuadratic {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a : ℂ) {m : ℕ} (lam : Fin m → ℂ)
    (hinj : Function.Injective lam) {z₀ : ℂ}
    (hlam : ∀ i : Fin m,
      ‖lam i‖ < qFracExpNonzeroRadius q (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) a z₀)
    (hsteps : ∀ d : ℤ, d.natAbs < m →
      centDiff (NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂).eval
        (z₀ + (d : ℂ) / 2) ≠ 0) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    LinearIndependent ℂ (fun i : Fin m ↦ fracExpParam L a 1 (lam i)) := by
  classical
  intro L
  rw [Fintype.linearIndependent_iff]
  intro μ hcomb i₀
  have hfn0 : (fun w : ℂ ↦ ∑ i : Fin m, μ i * fracExpParam L a 1 (lam i) w) = fun _ ↦ 0 := by
    funext w
    have hc := congrFun hcomb w
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
    exact hc
  set p : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (lam j))
  have hp_deg : p.natDegree + 1 ≤ m := by
    have h1 : p.natDegree ≤ ∑ j ∈ Finset.univ.erase i₀,
        (Polynomial.X - Polynomial.C (lam j)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h2 : (∑ j ∈ Finset.univ.erase i₀,
        (Polynomial.X - Polynomial.C (lam j)).natDegree) ≤ (Finset.univ.erase i₀).card := by
      simp
    have hcard : (Finset.univ.erase i₀).card + 1 = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      exact Nat.sub_add_cancel (Fin.pos i₀)
    omega
  -- Apply `centralDiffPolyOp L p` at `z₀` to both sides of `hfn0`
  have hop_zero : centralDiffPolyOp L p
      (fun w ↦ ∑ i : Fin m, μ i * fracExpParam L a 1 (lam i) w) z₀ = 0 := by
    rw [hfn0, centralDiffPolyOp]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have h0 : L.iterCentralDiff r (fun _ : ℂ ↦ (0 : ℂ)) z₀ = 0 := by
      simpa using iterCentralDiff_const_mul L r 0 (fun _ ↦ 0) z₀
    rw [h0, mul_zero]
  have hop_sum : centralDiffPolyOp L p
      (fun w ↦ ∑ i : Fin m, μ i * fracExpParam L a 1 (lam i) w) z₀ =
      ∑ i : Fin m, μ i * (p.eval (lam i) * fracExpParam L a 1 (lam i) z₀) := by
    rw [centralDiffPolyOp]
    simp_rw [iterCentralDiff_finset_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrad_i : ‖lam i‖ < qFracExpRadius q L a :=
      lt_trans (hlam i) (qFracExpNonzeroRadius_lt_radius hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a z₀)
    have hpoly_i := centralDiffPolyOp_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a (lam i)
      hrad_i p (z := z₀) fun d hd ↦ hsteps d (lt_of_lt_of_le hd hp_deg)
    dsimp only at hpoly_i
    rw [← hpoly_i, centralDiffPolyOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [iterCentralDiff_const_mul]
    ring
  rw [hop_sum, Finset.sum_eq_single i₀] at hop_zero
  · have hp_ne : p.eval (lam i₀) ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hj).symm)
    have hf_ne : fracExpParam L a 1 (lam i₀) z₀ ≠ 0 :=
      fracExpParam_qQuadratic_ne_zero hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a z₀ (lam i₀) (hlam i₀)
    exact (mul_eq_zero.mp hop_zero).resolve_right (mul_ne_zero hp_ne hf_ne)
  · intro j _ hji₀
    have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji₀, Finset.mem_univ j⟩
    have hp0 : p.eval (lam j) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hj_mem (by simp)
    rw [hp0, zero_mul, mul_zero]
  · intro hi₀_not_mem
    exact False.elim (hi₀_not_mem (Finset.mem_univ i₀))

private lemma sum_range_two_mul_even_odd (h : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), h k =
      (∑ n ∈ Finset.range N, h (2 * n)) + ∑ n ∈ Finset.range N, h (2 * n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Nat.mul_succ, show 2 * N + 2 = 2 * N + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring

/-- Euler decomposition `e(α, iω, z) = cos(α, ω, z) + i sin(α, ω, z)` (Example `\ref{eq3}`,
L3286–3308). -/
theorem fracExpParam_I_mul_eq_cos_add_I_sin (L : NonuniformLattice) (a α ω z : ℂ)
    (hsum : Summable fun k : ℕ ↦ (Complex.I * ω) ^ k * fracExpTerm L a α k z) :
    fracExpParam L a α (Complex.I * ω) z =
      fracCos L a α ω z + Complex.I * fracSin L a α ω z := by
  let g : ℕ → ℂ := fun k ↦ (Complex.I * ω) ^ k * fracExpTerm L a α k z
  have heven_eq : (fun n : ℕ ↦ g (2 * n)) =
      fun n : ℕ ↦ (-1 : ℂ) ^ n * ω ^ (2 * n) * fracExpTerm L a α (2 * n) z := by
    funext n
    dsimp [g]
    rw [mul_pow, pow_mul Complex.I 2 n, Complex.I_sq]
  have hodd_eq : (fun n : ℕ ↦ g (2 * n + 1)) =
      fun n : ℕ ↦ Complex.I *
        ((-1 : ℂ) ^ n * ω ^ (2 * n + 1) * fracExpTerm L a α (2 * n + 1) z) := by
    funext n
    dsimp [g]
    rw [mul_pow, pow_succ', pow_mul Complex.I 2 n, Complex.I_sq]
    ring
  have hsum_even : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * ω ^ (2 * n) * fracExpTerm L a α (2 * n) z :=
    heven_eq ▸ hsum.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have hsum_odd_I : Summable fun n : ℕ ↦
      Complex.I * ((-1 : ℂ) ^ n * ω ^ (2 * n + 1) * fracExpTerm L a α (2 * n + 1) z) :=
    hodd_eq ▸ hsum.comp_injective fun m n hmn ↦ by omega
  have hsum_sin : Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * ω ^ (2 * n + 1) * fracExpTerm L a α (2 * n + 1) z := by
    have hmul := hsum_odd_I.mul_left (-Complex.I)
    convert hmul using 1
    funext n
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have ht_2N : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), g k)
      atTop (𝓝 (fracExpParam L a α (Complex.I * ω) z)) :=
    hsum.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N two_pos) tendsto_id)
  have ht_split : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (2 * n)) + ∑ n ∈ Finset.range N, g (2 * n + 1))
      atTop (𝓝 (fracCos L a α ω z + Complex.I * fracSin L a α ω z)) := by
    simp_rw [heven_eq, hodd_eq, ← Finset.mul_sum]
    exact hsum_even.hasSum.tendsto_sum_nat.add
      (hsum_sin.hasSum.tendsto_sum_nat.const_mul Complex.I)
  exact tendsto_nhds_unique ht_2N (ht_split.congr fun N ↦ (sum_range_two_mul_even_odd g N).symm)

/-- Conjugate Euler decomposition `e(α, -iω, z) = cos(α, ω, z) - i sin(α, ω, z)` (Example
`\ref{eq3}`, L3311–3333). -/
theorem fracExpParam_neg_I_mul_eq_cos_sub_I_sin (L : NonuniformLattice) (a α ω z : ℂ)
    (hsum : Summable fun k : ℕ ↦ (-(Complex.I * ω)) ^ k * fracExpTerm L a α k z) :
    fracExpParam L a α (-(Complex.I * ω)) z =
      fracCos L a α ω z - Complex.I * fracSin L a α ω z := by
  have h := fracExpParam_I_mul_eq_cos_add_I_sin L a α (-ω) z
    (by simpa [mul_neg] using hsum)
  have hcos_even : fracCos L a α (-ω) z = fracCos L a α ω z := by
    rw [fracCos, fracCos]
    congr 1; funext n
    rw [pow_mul (-ω) 2 n, neg_sq, ← pow_mul]
  have hsin_odd : fracSin L a α (-ω) z = -fracSin L a α ω z := by
    rw [fracSin, fracSin, ← tsum_neg]
    congr 1; funext n
    rw [pow_succ (-ω), pow_mul (-ω) 2 n, neg_sq, ← pow_mul, pow_succ ω (2 * n)]
    ring
  rw [mul_neg, hcos_even, hsin_odd, mul_neg, ← sub_eq_add_neg] at h
  exact h

/-- Euler cosine formula `cos(α, ω, z) = (e(α, iω, z) + e(α, -iω, z)) / 2` (L3357–3358). -/
theorem fracCos_eq_add_div_two (L : NonuniformLattice) (a α ω z : ℂ)
    (hsum_pos : Summable fun k : ℕ ↦ (Complex.I * ω) ^ k * fracExpTerm L a α k z)
    (hsum_neg : Summable fun k : ℕ ↦ (-(Complex.I * ω)) ^ k * fracExpTerm L a α k z) :
    fracCos L a α ω z =
      (fracExpParam L a α (Complex.I * ω) z + fracExpParam L a α (-(Complex.I * ω)) z) / 2 := by
  rw [fracExpParam_I_mul_eq_cos_add_I_sin L a α ω z hsum_pos,
    fracExpParam_neg_I_mul_eq_cos_sub_I_sin L a α ω z hsum_neg]
  ring

/-- Euler sine formula `sin(α, ω, z) = (e(α, iω, z) - e(α, -iω, z)) / (2i)` (L3359–3360). -/
theorem fracSin_eq_sub_div_two_I (L : NonuniformLattice) (a α ω z : ℂ)
    (hsum_pos : Summable fun k : ℕ ↦ (Complex.I * ω) ^ k * fracExpTerm L a α k z)
    (hsum_neg : Summable fun k : ℕ ↦ (-(Complex.I * ω)) ^ k * fracExpTerm L a α k z) :
    fracSin L a α ω z =
      (fracExpParam L a α (Complex.I * ω) z - fracExpParam L a α (-(Complex.I * ω)) z) /
        (2 * Complex.I) := by
  rw [fracExpParam_I_mul_eq_cos_add_I_sin L a α ω z hsum_pos,
    fracExpParam_neg_I_mul_eq_cos_sub_I_sin L a α ω z hsum_neg]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Generalized Pythagorean identity `cos²(α, ω, z) + sin²(α, ω, z) = e(α, iω, z) e(α, -iω, z)`
(Example `\ref{eq3}`, L3363–3366). -/
theorem fracCos_sq_add_fracSin_sq (L : NonuniformLattice) (a α ω z : ℂ)
    (hsum_pos : Summable fun k : ℕ ↦ (Complex.I * ω) ^ k * fracExpTerm L a α k z)
    (hsum_neg : Summable fun k : ℕ ↦ (-(Complex.I * ω)) ^ k * fracExpTerm L a α k z) :
    (fracCos L a α ω z) ^ 2 + (fracSin L a α ω z) ^ 2 =
      fracExpParam L a α (Complex.I * ω) z * fracExpParam L a α (-(Complex.I * ω)) z := by
  rw [fracExpParam_I_mul_eq_cos_add_I_sin L a α ω z hsum_pos,
    fracExpParam_neg_I_mul_eq_cos_sub_I_sin L a α ω z hsum_neg]
  linear_combination (fracSin L a α ω z) ^ 2 * Complex.I_sq

/-- Unconditional harmonic oscillator equation for `fracCos` on `q`-quadratic lattices (`\ref{eq3}`
at `α = 1`, L3259–3285): `δ₀² cos(1, ω, z) + ω² cos(1, ω, z) = 0`. -/
theorem harmonic_motion_fracCos_qQuadratic {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a ω : ℂ)
    (hω : ‖ω‖ < qFracExpRadius q (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) a)
    {z : ℂ}
    (hsteps : ∀ d : ℤ, d.natAbs < 2 →
      centDiff (NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂).eval
        (z + (d : ℂ) / 2) ≠ 0) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    L.iterCentralDiff 2 (fracCos L a 1 ω) z + ω ^ 2 * fracCos L a 1 ω z = 0 := by
  intro L
  have hpos_rad : ‖Complex.I * ω‖ < qFracExpRadius q L a := by simpa using hω
  have hneg_rad : ‖-(Complex.I * ω)‖ < qFracExpRadius q L a := by simpa using hω
  have hcos_fn : fracCos L a 1 ω = fun w ↦ (2 : ℂ)⁻¹ *
      (fracExpParam L a 1 (Complex.I * ω) w + fracExpParam L a 1 (-(Complex.I * ω)) w) := by
    funext w
    rw [fracCos_eq_add_div_two L a 1 ω w
      (summable_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a _ hpos_rad w)
      (summable_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a _ hneg_rad w), div_eq_inv_mul]
  have hit_pos := iterCentralDiff_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a
    (Complex.I * ω) hpos_rad 2 hsteps
  have hit_neg := iterCentralDiff_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a
    (-(Complex.I * ω)) hneg_rad 2 hsteps
  dsimp only at hit_pos hit_neg
  rw [hcos_fn, iterCentralDiff_const_mul, iterCentralDiff_add, hit_pos, hit_neg,
    mul_pow, neg_sq, mul_pow, Complex.I_sq]
  ring

/-- Unconditional harmonic oscillator equation for `fracSin` on `q`-quadratic lattices (`\ref{eq3}`
at `α = 1`, L3259–3285): `δ₀² sin(1, ω, z) + ω² sin(1, ω, z) = 0`. -/
theorem harmonic_motion_fracSin_qQuadratic {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a ω : ℂ)
    (hω : ‖ω‖ < qFracExpRadius q (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) a)
    {z : ℂ}
    (hsteps : ∀ d : ℤ, d.natAbs < 2 →
      centDiff (NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂).eval
        (z + (d : ℂ) / 2) ≠ 0) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    L.iterCentralDiff 2 (fracSin L a 1 ω) z + ω ^ 2 * fracSin L a 1 ω z = 0 := by
  intro L
  have hpos_rad : ‖Complex.I * ω‖ < qFracExpRadius q L a := by simpa using hω
  have hneg_rad : ‖-(Complex.I * ω)‖ < qFracExpRadius q L a := by simpa using hω
  have hsin_fn : fracSin L a 1 ω = fun w ↦ (2 * Complex.I)⁻¹ *
      (fracExpParam L a 1 (Complex.I * ω) w + (-1 : ℂ) * fracExpParam L a 1 (-(Complex.I * ω)) w) :=
    funext fun w ↦ by
      rw [fracSin_eq_sub_div_two_I L a 1 ω w
        (summable_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a _ hpos_rad w)
        (summable_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a _ hneg_rad w),
        div_eq_inv_mul, sub_eq_add_neg, neg_one_mul]
  have hit_pos := iterCentralDiff_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a
    (Complex.I * ω) hpos_rad 2 hsteps
  have hit_neg := iterCentralDiff_fracExpParam_qQuadratic hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ a
    (-(Complex.I * ω)) hneg_rad 2 hsteps
  dsimp only at hit_pos hit_neg
  rw [hsin_fn, iterCentralDiff_const_mul, iterCentralDiff_add, iterCentralDiff_const_mul,
    hit_pos, hit_neg, mul_pow, neg_sq, mul_pow, Complex.I_sq]
  ring

end HigherOrderAndTrigonometric

/-! ## Concrete non-vacuity witnesses on `standardQQuadratic (1 / 2)` -/

section Witnesses

/-- Non-vacuity witness on `standardQQuadratic (1 / 2)`: constructs two distinct nonzero eigenvalues
`λ₁ ≠ λ₂` inside the positive analytic disk and verifies both the eigenfunction equation
`δ₀ e(1, λ_i, 1 / 3) = λ_i e(1, λ_i, 1 / 3)` and linear independence of `{e(1, λ₁, ·), e(1, λ₂, ·)}`
over `ℂ`. -/
theorem fractionalEquations_witness_qQuadratic :
    let L := standardQQuadratic (1 / 2) (by norm_num) (by norm_num)
    ∃ lam : Fin 2 → ℂ, Function.Injective lam ∧
      (∀ i : Fin 2, lam i ≠ 0 ∧
        L.centralDiff (fracExpParam L 0 1 (lam i)) (1 / 3) =
          lam i * fracExpParam L 0 1 (lam i) (1 / 3)) ∧
      LinearIndependent ℂ (fun i : Fin 2 ↦ fracExpParam L 0 1 (lam i)) := by
  intro L
  have hc_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hL_eq : L = NonuniformLattice.qQuadratic (1 / 2) (by norm_num) (by norm_num)
      (1 / 2) (1 / 2) 0 hc_ne hc_ne := by
    dsimp [L]; rw [standardQQuadratic_def]
  set R : ℝ := qFracExpNonzeroRadius (1 / 2)
    (.qQuadratic (1 / 2) (by norm_num) (by norm_num) (1 / 2) (1 / 2) 0 hc_ne hc_ne) 0 (1 / 3)
  have hR_pos : 0 < R :=
    qFracExpNonzeroRadius_pos (by norm_num) (by norm_num) (1 / 2) (1 / 2) 0 hc_ne hc_ne 0 (1 / 3)
  let lam : Fin 2 → ℂ := fun i ↦ if i.val = 0 then ((R / 4 : ℝ) : ℂ) else ((R / 2 : ℝ) : ℂ)
  have hinj : Function.Injective lam := by
    intro i j hij
    rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
    · rfl
    · have hre := congrArg Complex.re hij
      simp [lam] at hre; linarith
    · omega
    · have hre := congrArg Complex.re hij
      simp [lam] at hre; linarith
    · rfl
    · omega
    · omega
    · omega
    · omega
  have hlam_lt : ∀ i : Fin 2, ‖lam i‖ < R := by
    rintro ⟨_ | _ | i, hi⟩
    · dsimp [lam]
      rw [Complex.norm_of_nonneg (by positivity)]
      linarith
    · dsimp [lam]
      rw [Complex.norm_of_nonneg (by positivity)]
      linarith
    · omega
  have hsteps : ∀ d : ℤ,
      centDiff (NonuniformLattice.qQuadratic (1 / 2) (by norm_num) (by norm_num)
        (1 / 2) (1 / 2) 0 hc_ne hc_ne).eval ((1 / 3 : ℂ) + (d : ℂ) / 2) ≠ 0 := by
    intro d
    rw [centDiff_eval_ne_zero_iff_latticeNum, latticeAsym_qQuadratic, div_self hc_ne,
      Complex.log_one, zero_div, add_zero,
      show 2 * ((1 / 3 : ℂ) + (d : ℂ) / 2) = (((2 + 3 * (d : ℝ)) / 3 : ℝ) : ℂ) by push_cast; ring]
    refine latticeNum_ofReal_ne_zero _ ?_
    intro h0
    have hz : (2 : ℤ) + 3 * d = 0 := by
      exact_mod_cast (show (2 : ℝ) + 3 * (d : ℝ) = 0 by linarith)
    omega
  refine ⟨lam, hinj, fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · rcases i with ⟨_ | _ | i, hi⟩
    · dsimp [lam]; exact Complex.ofReal_ne_zero.mpr (by positivity)
    · dsimp [lam]; exact Complex.ofReal_ne_zero.mpr (by positivity)
    · omega
  · rw [hL_eq]
    have hrad : ‖lam i‖ < qFracExpRadius (1 / 2) _ 0 :=
      lt_trans (hlam_lt i) (qFracExpNonzeroRadius_lt_radius (by norm_num) (by norm_num)
        (1 / 2) (1 / 2) 0 hc_ne hc_ne 0 (1 / 3))
    simpa using centralDiff_fracExpParam_qQuadratic (by norm_num) (by norm_num)
      (1 / 2) (1 / 2) 0 hc_ne hc_ne 0 (lam i) hrad (by simpa using hsteps 0)
  · rw [hL_eq]
    exact linearIndependent_fracExpParam_qQuadratic (by norm_num) (by norm_num)
      (1 / 2) (1 / 2) 0 hc_ne hc_ne 0 lam hinj hlam_lt fun d _ ↦ hsteps d

end Witnesses

end Papers.arxiv_1910_05130

