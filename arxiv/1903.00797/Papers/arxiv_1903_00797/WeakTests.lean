module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Matthias Kawski, "Weak
   Measure-Valued Solutions of a Nonlinear Hyperbolic Conservation Law", arXiv:1903.00797
   (2019-12-26 revision; journal version SIAM J. Math. Anal., 2021,
   DOI: https://doi.org/10.1137/19m1309109), https://arxiv.org/abs/1903.00797. Original preprint
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1903_00797.Examples
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak Test-Function Spaces and Counterexamples (`arXiv:1903.00797`, Sections 4.1–4.2)

Develops the zero-extension of weak test functions, the intermediate closed-domain
pointwise-in-space time-Lipschitz test space `IsClosedPointwiseWeakTestFunction`, and compiling
counterexamples under standard Lean axioms corresponding to Formalization Notes 2 and 3 in
`README.md`:
1. **Note 2a (open boundary `x = 1`)**: `literalJumpTestFn` satisfies
   `IsLiteralWeakTestFunction 2` (differentiable on `[0, 1)` with `φ(t, 1) = 0`) yet yields
   `1 ≠ 0` in equation (4.2) (`erratum2_literalWeakTestFunction_counterexample`).
2. **Note 2b (pointwise vs. uniform time-Lipschitzness)**: `pointwiseLipBumpFn` satisfies
   `IsClosedPointwiseWeakTestFunction 2` (closed-domain `[0, 1]` spatial `C^1` regularity with
   `φ(t, 1) = 0`, jointly continuous `∂_x φ` on `[0, 2] × [0, 1]`, and pointwise-in-`x` time
   Lipschitz continuity) yet fails both Lebesgue integrability of the outer transport integral and
   the weak transport identity (4.2) for the canonical single-atom Lagrangian solution
   (`erratum2_pointwiseLip_counterexample`).
3. **Note 3 (Lemma 4.2 exit boundary and quantifier order)**: even for repaired test functions
   `IsWeakTestFunction`, the zero-extended composite fails to be differentiable at exit times
   (`erratum3_weakChainRule_exit_counterexample`) and placing `∀ φ` inside `∀ᵐ t` fails along
   `x₀ = 0` strictly prior to exit (`erratum3_weakChainRule_quantifier_counterexample`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1903_00797`:
- `extendWeakTest`, `IsClosedPointwiseWeakTestFunction`.
- `literalJumpTestFn`, `erratum2_literalWeakTestFunction_counterexample`.
- `pointwiseLipBumpFn`, `erratum2_pointwiseLip_counterexample`.
- `erratum3_weakChainRule_exit_counterexample`, `erratum3_weakChainRule_quantifier_counterexample`.

## Source correspondence

`JGMK-Dec24.tex` (Sections 4.1–4.2, lines 1661–1840):
- Equation (4.1), Definition 4.1, and equation (4.2) (lines 1674–1705):
  `extendWeakTest`, `IsClosedPointwiseWeakTestFunction`, `literalJumpTestFn`,
  `erratum2_literalWeakTestFunction_counterexample`, `pointwiseLipBumpFn`,
  `erratum2_pointwiseLip_counterexample`.
- Lemma 4.2 and equation (4.3) (lines 1713–1840):
  `erratum3_weakChainRule_exit_counterexample`, `erratum3_weakChainRule_quantifier_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1903_00797

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Zero-extended weak tests and intermediate test space -/

section WeakTestSpaces

/-- Zero-extension of a test function outside `[0, 1)`. -/
def extendWeakTest (φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x ∈ Ico (0 : ℝ) 1 then φ t x else 0

theorem extendWeakTest_def (φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    extendWeakTest φ t x = if x ∈ Ico (0 : ℝ) 1 then φ t x else 0 := rfl

@[simp, grind =]
theorem extendWeakTest_of_mem {φ : ℝ → ℝ → ℝ} {t x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    extendWeakTest φ t x = φ t x := by
  simp [extendWeakTest_def, hx]

@[simp, grind =]
theorem extendWeakTest_of_notMem {φ : ℝ → ℝ → ℝ} {t x : ℝ} (hx : x ∉ Ico (0 : ℝ) 1) :
    extendWeakTest φ t x = 0 := by
  simp [extendWeakTest_def, hx]

/-- Intermediate weak test-function space on the closed rectangle `[0, T] × [0, 1]`: vanishes at
the outflow boundary `x = 1`, is spatially differentiable on `[0, 1]` with jointly continuous
`∂_x φ` on `[0, T] × [0, 1]`, and is pointwise-in-`x` Lipschitz in `t ∈ [0, T]` (without requiring
a uniform time-Lipschitz constant across `x ∈ [0, 1]`). -/
def IsClosedPointwiseWeakTestFunction (T : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, φ t 1 = 0) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (φ t) (Icc 0 1) x) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (φ p.1) (Icc 0 1) p.2)
    (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) ∧
  ∀ x ∈ Icc (0 : ℝ) 1, ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ φ t x) (Icc 0 T)

@[simp, grind =]
theorem isClosedPointwiseWeakTestFunction_iff (T : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsClosedPointwiseWeakTestFunction T φ ↔
      (∀ t ∈ Icc (0 : ℝ) T, φ t 1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (φ t) (Icc 0 1) x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (φ p.1) (Icc 0 1) p.2)
        (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ φ t x) (Icc 0 T) := Iff.rfl

theorem isClosedPointwiseWeakTestFunction_def (T : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsClosedPointwiseWeakTestFunction T φ =
      ((∀ t ∈ Icc (0 : ℝ) T, φ t 1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (φ t) (Icc 0 1) x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (φ p.1) (Icc 0 1) p.2)
        (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ φ t x) (Icc 0 T)) := rfl

/-- Every `IsWeakTestFunction` satisfies `IsClosedPointwiseWeakTestFunction`. -/
theorem IsWeakTestFunction.isClosedPointwiseWeakTestFunction {T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsWeakTestFunction T φ) : IsClosedPointwiseWeakTestFunction T φ := by
  rcases hφ with ⟨h1, hdiff, hcont, ⟨K, hlip⟩⟩
  exact ⟨h1, hdiff, hcont, fun x hx ↦ ⟨K, hlip x hx⟩⟩

/-- Every `IsClosedPointwiseWeakTestFunction` satisfies `IsLiteralWeakTestFunction`. -/
theorem IsClosedPointwiseWeakTestFunction.isLiteralWeakTestFunction {T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsClosedPointwiseWeakTestFunction T φ) : IsLiteralWeakTestFunction T φ := by
  rcases hφ with ⟨h1, hdiff, hcont, hlip⟩
  refine ⟨h1, fun t ht x hx ↦ (hdiff t ht x (Ico_subset_Icc_self hx)).mono Ico_subset_Icc_self,
    ?_, fun x hx ↦ hlip x (Ico_subset_Icc_self hx)⟩
  refine (hcont.mono (prod_mono Subset.rfl Ico_subset_Icc_self)).congr fun p hp ↦ ?_
  have hd := (hdiff p.1 hp.1 p.2 (Ico_subset_Icc_self hp.2)).hasDerivWithinAt.mono
    Ico_subset_Icc_self
  exact hd.derivWithin (uniqueDiffOn_Ico 0 1 p.2 hp.2)

end WeakTestSpaces

/-! ### 2. Formalization note 2a: open-boundary jump counterexample -/

section Erratum2a

/-- Piecewise-constant test function `if x < 1 then 1 else 0` satisfying `IsLiteralWeakTestFunction`
without continuity up to `x = 1`. -/
def literalJumpTestFn (_ x : ℝ) : ℝ :=
  if x < 1 then 1 else 0

theorem literalJumpTestFn_def (t x : ℝ) :
    literalJumpTestFn t x = if x < 1 then 1 else 0 := rfl

@[simp, grind =]
theorem literalJumpTestFn_of_lt {t x : ℝ} (hx : x < 1) : literalJumpTestFn t x = 1 := by
  simp [literalJumpTestFn_def, hx]

@[simp, grind =]
theorem literalJumpTestFn_of_le {t x : ℝ} (hx : 1 ≤ x) : literalJumpTestFn t x = 0 := by
  simp [literalJumpTestFn_def, hx.not_gt]

/-- **Formalization note 2a counterexample (open right boundary, Definition 4.1, equation (4.2))**:
`literalJumpTestFn` satisfies `IsLiteralWeakTestFunction 2` while failing equation (4.2) at `τ = 2`
for the canonical single-atom Lagrangian solution (`α = canonicalVelocity`, `ρ₀ = δ₀`, `μ = 0`,
`T = 2`), where the weak transport expression evaluates to `1 ≠ 0`. -/
theorem erratum2_literalWeakTestFunction_counterexample :
    let ρ₀ := finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩
    let μ : FiniteMeasure (Ioc (0 : ℝ) 2) := 0
    let Φ := lagrangianSolution isVelocityLaw_canonicalVelocity
      (by norm_num : (0 : ℝ) ≤ 2) ρ₀ μ
    let τ : Icc (0 : ℝ) 2 := ⟨2, by norm_num⟩
    IsLiteralWeakTestFunction 2 literalJumpTestFn ∧
      IsLagrangianSolution canonicalVelocity 2 ρ₀ μ Φ ∧
      (∫ t in Ioc (0 : ℝ) τ, ∫ x : Ico (0 : ℝ) 1,
          (derivWithin (fun s ↦ literalJumpTestFn s x) (Icc 0 2) t +
            canonicalVelocity (totalLoadCurve Φ t) *
              derivWithin (literalJumpTestFn t) (Icc 0 1) x)
          ∂(extendMeasureCurve Φ t)) +
        (∫ t : Ioc (0 : ℝ) 2 in {t : Ioc (0 : ℝ) 2 | (t : ℝ) ≤ τ},
          literalJumpTestFn t 0 ∂(μ : Measure _)) -
        (∫ x : Ico (0 : ℝ) 1, literalJumpTestFn τ x ∂(Φ τ : Measure _)) +
        (∫ x : Ico (0 : ℝ) 1, literalJumpTestFn 0 x ∂(ρ₀ : Measure _)) = 1 := by
  intro ρ₀ μ Φ τ
  have hdiff (t x : ℝ) (hx : x < 1) : HasDerivAt (literalJumpTestFn t) 0 x :=
    (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) fun y hy ↦ literalJumpTestFn_of_lt hy
  refine ⟨⟨fun _ _ ↦ literalJumpTestFn_of_le le_rfl,
    fun t _ x hx ↦ (hdiff t x hx.2).hasDerivWithinAt.differentiableWithinAt,
    (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦
      ((hdiff p.1 p.2 hp.2.2).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Ico 0 1 p.2 hp.2),
    fun x _ ↦ ⟨0, (LipschitzWith.const (literalJumpTestFn 0 x)).lipschitzOnWith⟩⟩,
    lagrangianSolution_spec isVelocityLaw_canonicalVelocity (by norm_num) ρ₀ μ, ?_⟩
  have hdt (t : ℝ) (x : Ico (0 : ℝ) 1) :
      derivWithin (fun s ↦ literalJumpTestFn s (x : ℝ)) (Icc 0 2) t = 0 := by
    rw [show (fun s ↦ literalJumpTestFn s (x : ℝ)) = fun _ ↦ literalJumpTestFn 0 x from rfl]
    simp
  have hdx (t : ℝ) (x : Ico (0 : ℝ) 1) :
      derivWithin (literalJumpTestFn t) (Icc 0 1) (x : ℝ) = 0 :=
    ((hdiff t x x.2.2).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x.1 (Ico_subset_Icc_self x.2))
  have hI₁ : (∫ t in Ioc (0 : ℝ) τ, ∫ x : Ico (0 : ℝ) 1,
      (derivWithin (fun s ↦ literalJumpTestFn s x) (Icc 0 2) t +
        canonicalVelocity (totalLoadCurve Φ t) *
          derivWithin (literalJumpTestFn t) (Icc 0 1) x)
      ∂(extendMeasureCurve Φ t)) = 0 := by
    simp_rw [hdt, hdx, mul_zero, add_zero, integral_zero]
  have hI₂ : (∫ t : Ioc (0 : ℝ) 2 in {t : Ioc (0 : ℝ) 2 | (t : ℝ) ≤ τ},
      literalJumpTestFn t 0 ∂(μ : Measure _)) = 0 := by
    simp [μ]
  have hΦτ : Φ τ = 0 := by
    rw [show Φ τ = lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num) ρ₀ μ τ from rfl,
      exampleDelta0_eq_lagrangianSolution τ, dite_eq_right (lt_irrefl (2 : ℝ))]
  have hI₃ : (∫ x : Ico (0 : ℝ) 1, literalJumpTestFn τ x ∂(Φ τ : Measure _)) = 0 := by
    simp [hΦτ]
  have hI₄ : (∫ x : Ico (0 : ℝ) 1, literalJumpTestFn 0 x ∂(ρ₀ : Measure _)) = 1 := by
    have hfun : (fun x : Ico (0 : ℝ) 1 ↦ literalJumpTestFn 0 x) = fun _ ↦ (1 : ℝ) :=
      funext fun x ↦ literalJumpTestFn_of_lt x.2.2
    rw [hfun, integral_const, smul_eq_mul, mul_one, ← stateMass_def,
      stateMass_finiteDiracIco]
  rw [hI₁, hI₂, hI₃, hI₄]; norm_num

end Erratum2a

/-! ### 3. Formalization note 2b: closed-domain pointwise-Lipschitz counterexample -/

section Erratum2b

/-- Spatially `C¹`, pointwise-in-`x` time-Lipschitz test function on `[0, 2] × [0, 1]` vanishing
at `x = 1`, built as the sum of disjoint high-frequency quartic bumps on
`(2^{-(n+2)}, 2^{-(n+1)})` accumulating at `x = 0`. -/
def pointwiseLipBumpFn (t x : ℝ) : ℝ :=
  (1 - x) +
    ∑' n : ℕ,
      (Ioo (((2 : ℝ) ^ (n + 2))⁻¹) (2 * ((2 : ℝ) ^ (n + 2))⁻¹)).indicator
        (fun y ↦
          let w := ((2 : ℝ) ^ (n + 2))⁻¹
          let u := (y - w) / w
          Real.sin (2 * Real.pi * (2 : ℝ) ^ (4 * n + 8) * t) *
            (w ^ 2 * (16 * u ^ 2 * (1 - u) ^ 2))) x

theorem pointwiseLipBumpFn_def (t x : ℝ) :
    pointwiseLipBumpFn t x =
      (1 - x) +
        ∑' n : ℕ,
          (Ioo (((2 : ℝ) ^ (n + 2))⁻¹) (2 * ((2 : ℝ) ^ (n + 2))⁻¹)).indicator
            (fun y ↦
              let w := ((2 : ℝ) ^ (n + 2))⁻¹
              let u := (y - w) / w
              Real.sin (2 * Real.pi * (2 : ℝ) ^ (4 * n + 8) * t) *
                (w ^ 2 * (16 * u ^ 2 * (1 - u) ^ 2))) x := rfl

private def dyadicScale (n : ℕ) : ℝ := ((2 : ℝ) ^ (n + 2))⁻¹

private def dyadicFreq (n : ℕ) : ℝ := 2 * Real.pi * (2 : ℝ) ^ (4 * n + 8)

private def quarticBump (u : ℝ) : ℝ := 16 * u ^ 2 * (1 - u) ^ 2

private def quarticBumpDeriv (u : ℝ) : ℝ := 32 * u * (1 - u) * (1 - 2 * u)

private def dyadicBump (n : ℕ) (x : ℝ) : ℝ :=
  (dyadicScale n) ^ 2 * quarticBump ((x - dyadicScale n) / dyadicScale n)

private def dyadicBumpDeriv (n : ℕ) (x : ℝ) : ℝ :=
  dyadicScale n * quarticBumpDeriv ((x - dyadicScale n) / dyadicScale n)

private def oscPerturb (t x : ℝ) : ℝ :=
  ∑' n : ℕ,
    (Ioo (dyadicScale n) (2 * dyadicScale n)).indicator
      (fun y ↦ Real.sin (dyadicFreq n * t) * dyadicBump n y) x

private def oscPerturbDerivX (t x : ℝ) : ℝ :=
  ∑' n : ℕ,
    (Ioo (dyadicScale n) (2 * dyadicScale n)).indicator
      (fun y ↦ Real.sin (dyadicFreq n * t) * dyadicBumpDeriv n y) x

private lemma pointwiseLipBumpFn_eq_add_oscPerturb (t x : ℝ) :
    pointwiseLipBumpFn t x = (1 - x) + oscPerturb t x := rfl

private lemma dyadicScale_pos (n : ℕ) : 0 < dyadicScale n := by
  dsimp [dyadicScale]; positivity

private lemma dyadicFreq_pos (n : ℕ) : 0 < dyadicFreq n := by
  dsimp [dyadicFreq]; positivity

private lemma dyadicScale_zero : dyadicScale 0 = 1 / 4 := by
  dsimp [dyadicScale]; norm_num

private lemma two_mul_dyadicScale_zero : 2 * dyadicScale 0 = 1 / 2 := by
  rw [dyadicScale_zero]; norm_num

private lemma two_mul_dyadicScale_succ (n : ℕ) :
    2 * dyadicScale (n + 1) = dyadicScale n := by
  dsimp [dyadicScale]
  rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ, mul_inv]
  ring

private lemma dyadicScale_anti : Antitone dyadicScale := by
  intro m n hmn
  dsimp [dyadicScale]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

private lemma dyadicScale_le_quarter (n : ℕ) : dyadicScale n ≤ 1 / 4 := by
  simpa [dyadicScale_zero] using dyadicScale_anti (Nat.zero_le n)

private lemma two_mul_dyadicScale_le_dyadicScale_of_lt {n m : ℕ} (h : n < m) :
    2 * dyadicScale m ≤ dyadicScale n := by
  calc 2 * dyadicScale m ≤ 2 * dyadicScale (n + 1) :=
        mul_le_mul_of_nonneg_left (dyadicScale_anti (Nat.succ_le_of_lt h)) (by norm_num)
    _ = dyadicScale n := two_mul_dyadicScale_succ n

private lemma dyadicInterval_unique {n m : ℕ} {x : ℝ}
    (hn : x ∈ Ioo (dyadicScale n) (2 * dyadicScale n))
    (hm : x ∈ Ioo (dyadicScale m) (2 * dyadicScale m)) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := two_mul_dyadicScale_le_dyadicScale_of_lt h
    linarith [hn.1, hm.2]
  · have := two_mul_dyadicScale_le_dyadicScale_of_lt h
    linarith [hm.1, hn.2]

private lemma oscPerturb_of_mem {n : ℕ} {t x : ℝ}
    (hx : x ∈ Ioo (dyadicScale n) (2 * dyadicScale n)) :
    oscPerturb t x = Real.sin (dyadicFreq n * t) * dyadicBump n x := by
  rw [oscPerturb, tsum_eq_single n (fun k hkn ↦
    indicator_of_notMem (fun hk ↦ hkn (dyadicInterval_unique hk hx)) _), indicator_of_mem hx]

private lemma oscPerturb_of_notMem {t x : ℝ}
    (hx : ¬ ∃ n : ℕ, x ∈ Ioo (dyadicScale n) (2 * dyadicScale n)) :
    oscPerturb t x = 0 := by
  rw [oscPerturb, tsum_congr fun n ↦ indicator_of_notMem (fun hn ↦ hx ⟨n, hn⟩) _, tsum_zero]

private lemma oscPerturbDerivX_of_mem {n : ℕ} {t x : ℝ}
    (hx : x ∈ Ioo (dyadicScale n) (2 * dyadicScale n)) :
    oscPerturbDerivX t x = Real.sin (dyadicFreq n * t) * dyadicBumpDeriv n x := by
  rw [oscPerturbDerivX, tsum_eq_single n (fun k hkn ↦
    indicator_of_notMem (fun hk ↦ hkn (dyadicInterval_unique hk hx)) _), indicator_of_mem hx]

private lemma oscPerturbDerivX_of_notMem {t x : ℝ}
    (hx : ¬ ∃ n : ℕ, x ∈ Ioo (dyadicScale n) (2 * dyadicScale n)) :
    oscPerturbDerivX t x = 0 := by
  rw [oscPerturbDerivX, tsum_congr fun n ↦ indicator_of_notMem (fun hn ↦ hx ⟨n, hn⟩) _, tsum_zero]

private lemma not_mem_dyadic_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    ¬ ∃ n : ℕ, x ∈ Ioo (dyadicScale n) (2 * dyadicScale n) := by
  rintro ⟨n, hn⟩
  linarith [dyadicScale_pos n, hn.1]

private lemma not_mem_dyadic_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) :
    ¬ ∃ n : ℕ, x ∈ Ioo (dyadicScale n) (2 * dyadicScale n) := by
  rintro ⟨n, hn⟩
  have hle : 2 * dyadicScale n ≤ 1 / 2 := by
    have := dyadicScale_le_quarter n
    linarith
  linarith [hn.2]

private lemma not_mem_dyadic_of_eq_dyadicScale (m : ℕ) :
    ¬ ∃ n : ℕ, dyadicScale m ∈ Ioo (dyadicScale n) (2 * dyadicScale n) := by
  rintro ⟨n, hn⟩
  rcases lt_trichotomy n m with h | rfl | h
  · have := two_mul_dyadicScale_le_dyadicScale_of_lt h
    linarith [hn.1, dyadicScale_pos m]
  · exact lt_irrefl _ hn.1
  · have := two_mul_dyadicScale_le_dyadicScale_of_lt h
    linarith [hn.2]

@[simp, grind =]
theorem pointwiseLipBumpFn_apply_zero (t : ℝ) : pointwiseLipBumpFn t 0 = 1 := by
  rw [pointwiseLipBumpFn_eq_add_oscPerturb,
    oscPerturb_of_notMem (not_mem_dyadic_of_le_zero le_rfl)]
  ring

@[simp, grind =]
theorem pointwiseLipBumpFn_apply_one (t : ℝ) : pointwiseLipBumpFn t 1 = 0 := by
  rw [pointwiseLipBumpFn_eq_add_oscPerturb,
    oscPerturb_of_notMem (not_mem_dyadic_of_half_le (by norm_num))]
  ring

private lemma quarticBump_nonneg (u : ℝ) : 0 ≤ quarticBump u := by
  dsimp [quarticBump]; positivity

private lemma quarticBump_le_one {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : quarticBump u ≤ 1 := by
  dsimp [quarticBump]
  have h1 : 4 * u * (1 - u) ≤ 1 := by nlinarith [sq_nonneg (2 * u - 1)]
  have h2 : 0 ≤ 4 * u * (1 - u) := by nlinarith [hu.1, hu.2]
  nlinarith

private lemma quarticBump_le_left {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quarticBump u ≤ 16 * u ^ 2 := by
  dsimp [quarticBump]
  have h1 : (1 - u) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  nlinarith [sq_nonneg u]

private lemma quarticBump_le_right {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quarticBump u ≤ 16 * (1 - u) ^ 2 := by
  dsimp [quarticBump]
  have h1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  nlinarith [sq_nonneg (1 - u)]

private lemma quarticBump_ge_of_mem {u : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 3 / 4) :
    1 / 16 ≤ quarticBump u := by
  dsimp [quarticBump]
  have hu2 : 1 / 16 ≤ u ^ 2 := by nlinarith
  have hv2 : 1 / 16 ≤ (1 - u) ^ 2 := by nlinarith
  nlinarith

private lemma abs_quarticBumpDeriv_le_left {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |quarticBumpDeriv u| ≤ 32 * u := by
  dsimp [quarticBumpDeriv]
  rw [abs_le]
  have h1 : (1 - u) * (1 - 2 * u) ≤ 1 := by nlinarith [hu.1, hu.2]
  have h2 : -1 ≤ (1 - u) * (1 - 2 * u) := by nlinarith [hu.1, hu.2]
  constructor <;> nlinarith [hu.1]

private lemma abs_quarticBumpDeriv_le_right {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |quarticBumpDeriv u| ≤ 32 * (1 - u) := by
  dsimp [quarticBumpDeriv]
  rw [abs_le]
  have h1 : u * (1 - 2 * u) ≤ 1 := by nlinarith [hu.1, hu.2]
  have h2 : -1 ≤ u * (1 - 2 * u) := by nlinarith [hu.1, hu.2]
  constructor <;> nlinarith [hu.2]

private lemma abs_quarticBumpDeriv_le {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |quarticBumpDeriv u| ≤ 32 := by
  exact (abs_quarticBumpDeriv_le_left hu).trans (by linarith [hu.2])

private lemma hasDerivAt_quarticBump (u : ℝ) :
    HasDerivAt quarticBump (quarticBumpDeriv u) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 16 * s ^ 2) (32 * u) u := by
    have hid : HasDerivAt (fun s : ℝ ↦ s) 1 u := hasDerivAt_id u
    exact (((hid.mul hid).const_mul (16 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [sq])).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - u) * (-1)) u := by
    have hs : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by norm_num)
    exact ((hs.mul hs).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [sq])).congr_deriv (by ring)
  exact ((h1.mul h2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp [quarticBumpDeriv]; ring)

private lemma hasDerivAt_dyadicBump (n : ℕ) (x : ℝ) :
    HasDerivAt (dyadicBump n) (dyadicBumpDeriv n x) x := by
  have hw : dyadicScale n ≠ 0 := (dyadicScale_pos n).ne'
  have hu : HasDerivAt (fun y : ℝ ↦ (y - dyadicScale n) / dyadicScale n) (1 / dyadicScale n) x :=
    ((hasDerivAt_id x).sub_const (dyadicScale n)).div_const (dyadicScale n)
  have hcomp : HasDerivAt (fun y : ℝ ↦ quarticBump ((y - dyadicScale n) / dyadicScale n))
      (quarticBumpDeriv ((x - dyadicScale n) / dyadicScale n) * (1 / dyadicScale n)) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_quarticBump ((x - dyadicScale n) / dyadicScale n)).comp x hu
  exact (hcomp.const_mul ((dyadicScale n) ^ 2)).congr_deriv (by
    dsimp [dyadicBumpDeriv]; field_simp [hw])

private lemma dyadic_u_mem {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (dyadicScale n) (2 * dyadicScale n)) :
    (x - dyadicScale n) / dyadicScale n ∈ Ioo (0 : ℝ) 1 := by
  have hw := dyadicScale_pos n
  exact ⟨div_pos (sub_pos.mpr hx.1) hw, (div_lt_one hw).mpr (by linarith [hx.2])⟩

private lemma abs_oscPerturb_le_sq (t x : ℝ) : |oscPerturb t x| ≤ x ^ 2 := by
  by_cases h : ∃ n : ℕ, x ∈ Ioo (dyadicScale n) (2 * dyadicScale n)
  · rcases h with ⟨n, hn⟩
    rw [oscPerturb_of_mem hn, abs_mul]
    have hsin : |Real.sin (dyadicFreq n * t)| ≤ 1 := Real.abs_sin_le_one _
    have hu := dyadic_u_mem hn
    have hb0 : 0 ≤ dyadicBump n x :=
      mul_nonneg (sq_nonneg _) (quarticBump_nonneg _)
    have hb1 : dyadicBump n x ≤ (dyadicScale n) ^ 2 := by
      dsimp [dyadicBump]
      calc (dyadicScale n) ^ 2 * quarticBump ((x - dyadicScale n) / dyadicScale n)
          ≤ (dyadicScale n) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (quarticBump_le_one hu) (sq_nonneg _)
        _ = (dyadicScale n) ^ 2 := mul_one _
    have hwsq : (dyadicScale n) ^ 2 ≤ x ^ 2 := by nlinarith [dyadicScale_pos n, hn.1]
    calc |Real.sin (dyadicFreq n * t)| * |dyadicBump n x|
        ≤ 1 * (dyadicScale n) ^ 2 :=
          mul_le_mul hsin (by rw [abs_of_nonneg hb0]; exact hb1) (abs_nonneg _) zero_le_one
      _ = (dyadicScale n) ^ 2 := one_mul _
      _ ≤ x ^ 2 := hwsq
  · rw [oscPerturb_of_notMem h, abs_zero]; exact sq_nonneg x

private lemma abs_oscPerturbDerivX_le_mul_abs (t x : ℝ) :
    |oscPerturbDerivX t x| ≤ 32 * |x| := by
  by_cases h : ∃ n : ℕ, x ∈ Ioo (dyadicScale n) (2 * dyadicScale n)
  · rcases h with ⟨n, hn⟩
    rw [oscPerturbDerivX_of_mem hn, abs_mul]
    have hsin : |Real.sin (dyadicFreq n * t)| ≤ 1 := Real.abs_sin_le_one _
    have hu := dyadic_u_mem hn
    have hw := dyadicScale_pos n
    have hbd : |dyadicBumpDeriv n x| ≤ 32 * dyadicScale n := by
      dsimp [dyadicBumpDeriv]
      rw [abs_mul, abs_of_pos hw]
      nlinarith [abs_quarticBumpDeriv_le hu, hw]
    have hx_pos : 0 < x := hw.trans hn.1
    calc |Real.sin (dyadicFreq n * t)| * |dyadicBumpDeriv n x|
        ≤ 1 * (32 * dyadicScale n) :=
          mul_le_mul hsin hbd (abs_nonneg _) zero_le_one
      _ = 32 * dyadicScale n := one_mul _
      _ ≤ 32 * |x| := by rw [abs_of_pos hx_pos]; linarith [hn.1]
  · rw [oscPerturbDerivX_of_notMem h, abs_zero]; positivity

private lemma abs_oscPerturb_le_near_half {t y : ℝ} (hy : y ∈ Ioo (dyadicScale 0) 1) :
    |oscPerturb t y| ≤ 16 * (y - 1 / 2) ^ 2 := by
  by_cases h : ∃ n : ℕ, y ∈ Ioo (dyadicScale n) (2 * dyadicScale n)
  · rcases h with ⟨n, hn⟩
    have hn0 : n = 0 := by
      by_contra hne
      have hpos : 0 < n := Nat.pos_of_ne_zero hne
      have := two_mul_dyadicScale_le_dyadicScale_of_lt hpos
      linarith [hy.1, hn.2]
    subst hn0
    rw [oscPerturb_of_mem hn, abs_mul]
    have hu := dyadic_u_mem hn
    have hw := dyadicScale_pos 0
    have h1u : 1 - (y - dyadicScale 0) / dyadicScale 0 = (1 / 2 - y) / dyadicScale 0 := by
      rw [dyadicScale_zero]; ring
    have hb : |dyadicBump 0 y| ≤ 16 * (y - 1 / 2) ^ 2 := by
      dsimp [dyadicBump]
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (quarticBump_nonneg _))]
      calc (dyadicScale 0) ^ 2 * quarticBump ((y - dyadicScale 0) / dyadicScale 0)
          ≤ (dyadicScale 0) ^ 2 * (16 * (1 - (y - dyadicScale 0) / dyadicScale 0) ^ 2) :=
            mul_le_mul_of_nonneg_left (quarticBump_le_right hu) (sq_nonneg _)
        _ = 16 * (y - 1 / 2) ^ 2 := by rw [h1u]; field_simp [hw.ne']; ring
    calc |Real.sin (dyadicFreq 0 * t)| * |dyadicBump 0 y|
        ≤ 1 * (16 * (y - 1 / 2) ^ 2) :=
          mul_le_mul (Real.abs_sin_le_one _) hb (abs_nonneg _) zero_le_one
      _ = 16 * (y - 1 / 2) ^ 2 := one_mul _
  · rw [oscPerturb_of_notMem h, abs_zero]; positivity

private lemma abs_oscPerturbDerivX_le_near_half {t y : ℝ} (hy : y ∈ Ioo (dyadicScale 0) 1) :
    |oscPerturbDerivX t y| ≤ 32 * |y - 1 / 2| := by
  by_cases h : ∃ n : ℕ, y ∈ Ioo (dyadicScale n) (2 * dyadicScale n)
  · rcases h with ⟨n, hn⟩
    have hn0 : n = 0 := by
      by_contra hne
      have := two_mul_dyadicScale_le_dyadicScale_of_lt (Nat.pos_of_ne_zero hne)
      linarith [hy.1, hn.2]
    subst hn0
    rw [oscPerturbDerivX_of_mem hn, abs_mul]
    have hu := dyadic_u_mem hn
    have hw := dyadicScale_pos 0
    have h1u : 1 - (y - dyadicScale 0) / dyadicScale 0 = (1 / 2 - y) / dyadicScale 0 := by
      rw [dyadicScale_zero]; ring
    have hbd : |dyadicBumpDeriv 0 y| ≤ 32 * |y - 1 / 2| := by
      dsimp [dyadicBumpDeriv]
      rw [abs_mul, abs_of_pos hw]
      calc dyadicScale 0 * |quarticBumpDeriv ((y - dyadicScale 0) / dyadicScale 0)|
          ≤ dyadicScale 0 * (32 * (1 - (y - dyadicScale 0) / dyadicScale 0)) :=
            mul_le_mul_of_nonneg_left (abs_quarticBumpDeriv_le_right hu) hw.le
        _ = 32 * (1 / 2 - y) := by rw [h1u]; field_simp [hw.ne']
        _ ≤ 32 * |y - 1 / 2| := by
            rw [abs_sub_comm, abs_of_pos (by linarith [hn.2, two_mul_dyadicScale_zero])]
    calc |Real.sin (dyadicFreq 0 * t)| * |dyadicBumpDeriv 0 y|
        ≤ 1 * (32 * |y - 1 / 2|) :=
          mul_le_mul (Real.abs_sin_le_one _) hbd (abs_nonneg _) zero_le_one
      _ = 32 * |y - 1 / 2| := one_mul _
  · rw [oscPerturbDerivX_of_notMem h, abs_zero]; positivity

private lemma abs_oscPerturb_le_near_dyadic (m : ℕ) {t y : ℝ}
    (hy : y ∈ Ioo (dyadicScale (m + 1)) (2 * dyadicScale m)) :
    |oscPerturb t y| ≤ 16 * (y - dyadicScale m) ^ 2 := by
  by_cases h : ∃ n : ℕ, y ∈ Ioo (dyadicScale n) (2 * dyadicScale n)
  · rcases h with ⟨n, hn⟩
    have hnm : n = m ∨ n = m + 1 := by
      by_contra hnot
      push Not at hnot
      rcases lt_or_gt_of_ne hnot.1 with hlt | hgt
      · have := two_mul_dyadicScale_le_dyadicScale_of_lt hlt
        linarith [hy.2, hn.1]
      · have hgt' : m + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt hgt) (Ne.symm hnot.2)
        have := two_mul_dyadicScale_le_dyadicScale_of_lt hgt'
        linarith [hy.1, hn.2]
    rcases hnm with rfl | rfl
    · rw [oscPerturb_of_mem hn, abs_mul]
      have hu := dyadic_u_mem hn
      have hw := dyadicScale_pos n
      have hb : |dyadicBump n y| ≤ 16 * (y - dyadicScale n) ^ 2 := by
        dsimp [dyadicBump]
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (quarticBump_nonneg _))]
        calc (dyadicScale n) ^ 2 * quarticBump ((y - dyadicScale n) / dyadicScale n)
            ≤ (dyadicScale n) ^ 2 * (16 * ((y - dyadicScale n) / dyadicScale n) ^ 2) :=
              mul_le_mul_of_nonneg_left (quarticBump_le_left hu) (sq_nonneg _)
          _ = 16 * (y - dyadicScale n) ^ 2 := by field_simp [hw.ne']
      calc |Real.sin (dyadicFreq n * t)| * |dyadicBump n y|
          ≤ 1 * (16 * (y - dyadicScale n) ^ 2) :=
            mul_le_mul (Real.abs_sin_le_one _) hb (abs_nonneg _) zero_le_one
        _ = 16 * (y - dyadicScale n) ^ 2 := one_mul _
    · rw [oscPerturb_of_mem hn, abs_mul]
      have hu := dyadic_u_mem hn
      have hw := dyadicScale_pos (m + 1)
      have h1u : 1 - (y - dyadicScale (m + 1)) / dyadicScale (m + 1) =
          (dyadicScale m - y) / dyadicScale (m + 1) := by
        have h2 := two_mul_dyadicScale_succ m
        field_simp [hw.ne']; linarith
      have hb : |dyadicBump (m + 1) y| ≤ 16 * (y - dyadicScale m) ^ 2 := by
        dsimp [dyadicBump]
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (quarticBump_nonneg _))]
        calc (dyadicScale (m + 1)) ^ 2 *
                quarticBump ((y - dyadicScale (m + 1)) / dyadicScale (m + 1))
            ≤ (dyadicScale (m + 1)) ^ 2 *
                (16 * (1 - (y - dyadicScale (m + 1)) / dyadicScale (m + 1)) ^ 2) :=
              mul_le_mul_of_nonneg_left (quarticBump_le_right hu) (sq_nonneg _)
          _ = 16 * (y - dyadicScale m) ^ 2 := by rw [h1u]; field_simp [hw.ne']; ring
      calc |Real.sin (dyadicFreq (m + 1) * t)| * |dyadicBump (m + 1) y|
          ≤ 1 * (16 * (y - dyadicScale m) ^ 2) :=
            mul_le_mul (Real.abs_sin_le_one _) hb (abs_nonneg _) zero_le_one
        _ = 16 * (y - dyadicScale m) ^ 2 := one_mul _
  · rw [oscPerturb_of_notMem h, abs_zero]; positivity

private lemma abs_oscPerturbDerivX_le_near_dyadic (m : ℕ) {t y : ℝ}
    (hy : y ∈ Ioo (dyadicScale (m + 1)) (2 * dyadicScale m)) :
    |oscPerturbDerivX t y| ≤ 32 * |y - dyadicScale m| := by
  by_cases h : ∃ n : ℕ, y ∈ Ioo (dyadicScale n) (2 * dyadicScale n)
  · rcases h with ⟨n, hn⟩
    have hnm : n = m ∨ n = m + 1 := by
      by_contra hnot
      push Not at hnot
      rcases lt_or_gt_of_ne hnot.1 with hlt | hgt
      · have := two_mul_dyadicScale_le_dyadicScale_of_lt hlt
        linarith [hy.2, hn.1]
      · have hgt' : m + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt hgt) (Ne.symm hnot.2)
        have := two_mul_dyadicScale_le_dyadicScale_of_lt hgt'
        linarith [hy.1, hn.2]
    rcases hnm with rfl | rfl
    · rw [oscPerturbDerivX_of_mem hn, abs_mul]
      have hu := dyadic_u_mem hn
      have hw := dyadicScale_pos n
      have hbd : |dyadicBumpDeriv n y| ≤ 32 * |y - dyadicScale n| := by
        dsimp [dyadicBumpDeriv]
        rw [abs_mul, abs_of_pos hw]
        calc dyadicScale n * |quarticBumpDeriv ((y - dyadicScale n) / dyadicScale n)|
            ≤ dyadicScale n * (32 * ((y - dyadicScale n) / dyadicScale n)) :=
              mul_le_mul_of_nonneg_left (abs_quarticBumpDeriv_le_left hu) hw.le
          _ = 32 * (y - dyadicScale n) := by field_simp [hw.ne']
          _ ≤ 32 * |y - dyadicScale n| := by rw [abs_of_pos (sub_pos.mpr hn.1)]
      calc |Real.sin (dyadicFreq n * t)| * |dyadicBumpDeriv n y|
          ≤ 1 * (32 * |y - dyadicScale n|) :=
            mul_le_mul (Real.abs_sin_le_one _) hbd (abs_nonneg _) zero_le_one
        _ = 32 * |y - dyadicScale n| := one_mul _
    · rw [oscPerturbDerivX_of_mem hn, abs_mul]
      have hu := dyadic_u_mem hn
      have hw := dyadicScale_pos (m + 1)
      have h1u : 1 - (y - dyadicScale (m + 1)) / dyadicScale (m + 1) =
          (dyadicScale m - y) / dyadicScale (m + 1) := by
        have h2 := two_mul_dyadicScale_succ m
        field_simp [hw.ne']; linarith
      have hbd : |dyadicBumpDeriv (m + 1) y| ≤ 32 * |y - dyadicScale m| := by
        dsimp [dyadicBumpDeriv]
        rw [abs_mul, abs_of_pos hw]
        calc dyadicScale (m + 1) *
                |quarticBumpDeriv ((y - dyadicScale (m + 1)) / dyadicScale (m + 1))|
            ≤ dyadicScale (m + 1) *
                (32 * (1 - (y - dyadicScale (m + 1)) / dyadicScale (m + 1))) :=
              mul_le_mul_of_nonneg_left (abs_quarticBumpDeriv_le_right hu) hw.le
          _ = 32 * (dyadicScale m - y) := by rw [h1u]; field_simp [hw.ne']
          _ ≤ 32 * |y - dyadicScale m| := by
              rw [abs_sub_comm, abs_of_pos (by linarith [hn.2, two_mul_dyadicScale_succ m])]
      calc |Real.sin (dyadicFreq (m + 1) * t)| * |dyadicBumpDeriv (m + 1) y|
          ≤ 1 * (32 * |y - dyadicScale m|) :=
            mul_le_mul (Real.abs_sin_le_one _) hbd (abs_nonneg _) zero_le_one
        _ = 32 * |y - dyadicScale m| := one_mul _
  · rw [oscPerturbDerivX_of_notMem h, abs_zero]; positivity

private lemma hasDerivAt_zero_of_locally_quad_bound {f : ℝ → ℝ} {x₀ C : ℝ}
    (h0 : f x₀ = 0) (hbound : ∀ᶠ y in 𝓝 x₀, |f y| ≤ C * (y - x₀) ^ 2) :
    HasDerivAt f 0 x₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hshift : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |f (x₀ + s)| ≤ C * s ^ 2 := by
    have hcont : ContinuousAt (fun s : ℝ ↦ x₀ + s) (0 : ℝ) :=
      (continuous_const.add continuous_id).continuousAt
    have hcont' : Tendsto (fun s : ℝ ↦ x₀ + s) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      simpa [ContinuousAt] using hcont
    have hnhds : ∀ᶠ s in 𝓝 (0 : ℝ), |f (x₀ + s)| ≤ C * (x₀ + s - x₀) ^ 2 :=
      hcont'.eventually hbound
    filter_upwards [nhdsWithin_le_nhds hnhds] with s hs
    simpa [add_sub_cancel_left] using hs
  refine squeeze_zero_norm' (a := fun s : ℝ ↦ C * |s|) ?_ ?_
  · filter_upwards [hshift, self_mem_nhdsWithin] with s hs hne
    change s ≠ 0 at hne
    rw [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    calc |s|⁻¹ * |f (x₀ + s)| ≤ |s|⁻¹ * (C * s ^ 2) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (abs_nonneg s))
      _ = C * |s| := by
          have hspos : |s| ≠ 0 := abs_ne_zero.mpr hne
          rw [← sq_abs s]; field_simp [hspos]
  · have htend : Tendsto (fun s : ℝ ↦ C * |s|) (𝓝 (0 : ℝ)) (𝓝 (C * |(0 : ℝ)|)) :=
      (continuous_abs.const_mul C).continuousAt
    simpa using htend.mono_left nhdsWithin_le_nhds

private lemma continuousAt_of_locally_linear_bound {g : ℝ × ℝ → ℝ} {t₀ x₀ C : ℝ}
    (h0 : g (t₀, x₀) = 0) (hbound : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), |g p| ≤ C * |p.2 - x₀|) :
    ContinuousAt g (t₀, x₀) := by
  rw [ContinuousAt, h0]
  refine squeeze_zero_norm' (a := fun p : ℝ × ℝ ↦ C * |p.2 - x₀|) ?_ ?_
  · filter_upwards [hbound] with p hp; simpa [Real.norm_eq_abs] using hp
  · have htend : Tendsto (fun p : ℝ × ℝ ↦ C * |p.2 - x₀|) (𝓝 (t₀, x₀)) (𝓝 (C * |x₀ - x₀|)) :=
      ((continuous_snd.sub continuous_const).abs.const_mul C).continuousAt
    simpa using htend

private lemma real_dyadic_cases (x : ℝ) :
    x < 0 ∨ 1 / 2 < x ∨ x = 0 ∨ x = 1 / 2 ∨
    (∃ m : ℕ, x = dyadicScale m) ∨
    (∃ n : ℕ, x ∈ Ioo (dyadicScale n) (2 * dyadicScale n)) := by
  by_cases hx0 : x < 0
  · exact Or.inl hx0
  by_cases hxh : 1 / 2 < x
  · exact Or.inr (Or.inl hxh)
  by_cases hxeq0 : x = 0
  · exact Or.inr (Or.inr (Or.inl hxeq0))
  by_cases hxeqh : x = 1 / 2
  · exact Or.inr (Or.inr (Or.inr (Or.inl hxeqh)))
  have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hx0) (Ne.symm hxeq0)
  have hxlt : x < 1 / 2 := lt_of_le_of_ne (not_lt.mp hxh) hxeqh
  have hex : ∃ n : ℕ, dyadicScale n ≤ x := by
    obtain ⟨n, hn⟩ := exists_nat_gt x⁻¹
    refine ⟨n, ?_⟩
    have hpow : (n : ℝ) < (2 : ℝ) ^ (n + 2) := by
      have h1 : n < 2 ^ n := Nat.lt_two_pow_self
      have h2 : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right n 2)
      exact_mod_cast h1.trans_le h2
    have hinv : x⁻¹ < (2 : ℝ) ^ (n + 2) := hn.trans hpow
    dsimp [dyadicScale]
    exact (inv_le_comm₀ (by positivity) hxpos).mpr hinv.le
  classical
  have hm : dyadicScale (Nat.find hex) ≤ x := Nat.find_spec hex
  by_cases hmeq : x = dyadicScale (Nat.find hex)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.find hex, hmeq⟩))))
  have hmlt : dyadicScale (Nat.find hex) < x := lt_of_le_of_ne hm (Ne.symm hmeq)
  rcases hfind : Nat.find hex with _ | k
  · rw [hfind] at hmlt
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, ⟨hmlt, by rwa [two_mul_dyadicScale_zero]⟩⟩))))
  · rw [hfind] at hmlt
    have hnot : ¬ dyadicScale k ≤ x :=
      Nat.find_min hex (by rw [hfind]; exact Nat.lt_succ_self k)
    have hlt : x < 2 * dyadicScale (k + 1) := by
      rw [two_mul_dyadicScale_succ]; exact not_le.mp hnot
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, ⟨hmlt, hlt⟩⟩))))

private lemma hasDerivAt_oscPerturb (t x : ℝ) :
    HasDerivAt (oscPerturb t) (oscPerturbDerivX t x) x := by
  rcases real_dyadic_cases x with hx | hx | rfl | rfl | ⟨m, rfl⟩ | ⟨n, hn⟩
  · rw [oscPerturbDerivX_of_notMem (not_mem_dyadic_of_le_zero hx.le)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) fun y hy ↦
        oscPerturb_of_notMem (not_mem_dyadic_of_le_zero hy.le)
  · rw [oscPerturbDerivX_of_notMem (not_mem_dyadic_of_half_le hx.le)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦
        oscPerturb_of_notMem (not_mem_dyadic_of_half_le hy.le)
  · rw [oscPerturbDerivX_of_notMem (not_mem_dyadic_of_le_zero le_rfl)]
    refine hasDerivAt_zero_of_locally_quad_bound (C := 1)
      (oscPerturb_of_notMem (not_mem_dyadic_of_le_zero le_rfl))
      (Eventually.of_forall fun y ↦ by simpa using abs_oscPerturb_le_sq t y)
  · rw [oscPerturbDerivX_of_notMem (not_mem_dyadic_of_half_le le_rfl)]
    refine hasDerivAt_zero_of_locally_quad_bound (C := 16)
      (oscPerturb_of_notMem (not_mem_dyadic_of_half_le le_rfl)) ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show (1 / 2 : ℝ) ∈ Ioo (dyadicScale 0) 1 by
      rw [dyadicScale_zero]; constructor <;> norm_num)] with y hy
    exact abs_oscPerturb_le_near_half hy
  · rw [oscPerturbDerivX_of_notMem (not_mem_dyadic_of_eq_dyadicScale m)]
    refine hasDerivAt_zero_of_locally_quad_bound (C := 16)
      (oscPerturb_of_notMem (not_mem_dyadic_of_eq_dyadicScale m)) ?_
    have hmem : dyadicScale m ∈ Ioo (dyadicScale (m + 1)) (2 * dyadicScale m) := by
      have h2 := two_mul_dyadicScale_succ m
      have hw1 := dyadicScale_pos (m + 1)
      have hwm := dyadicScale_pos m
      exact ⟨by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
    exact abs_oscPerturb_le_near_dyadic m hy
  · rw [oscPerturbDerivX_of_mem hn]
    have hd : HasDerivAt (fun y ↦ Real.sin (dyadicFreq n * t) * dyadicBump n y)
        (Real.sin (dyadicFreq n * t) * dyadicBumpDeriv n x) x :=
      (hasDerivAt_dyadicBump n x).const_mul _
    exact hd.congr_of_eventuallyEq <|
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hn) fun y hy ↦ oscPerturb_of_mem hy

private lemma continuous_oscPerturbDerivX : Continuous (Function.uncurry oscPerturbDerivX) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  have h0 : ContinuousAt (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (t₀, x₀) := continuous_const.continuousAt
  rcases real_dyadic_cases x₀ with hx | hx | rfl | rfl | ⟨m, rfl⟩ | ⟨n, hn⟩
  · have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Iio (0 : ℝ)) := isOpen_univ.prod isOpen_Iio
    refine h0.congr ?_
    filter_upwards [hopen.mem_nhds ⟨mem_univ t₀, hx⟩] with p hp
    exact (oscPerturbDerivX_of_notMem (not_mem_dyadic_of_le_zero hp.2.le)).symm
  · have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioi (1 / 2 : ℝ)) := isOpen_univ.prod isOpen_Ioi
    refine h0.congr ?_
    filter_upwards [hopen.mem_nhds ⟨mem_univ t₀, hx⟩] with p hp
    exact (oscPerturbDerivX_of_notMem (not_mem_dyadic_of_half_le hp.2.le)).symm
  · refine continuousAt_of_locally_linear_bound (C := 32)
      (oscPerturbDerivX_of_notMem (not_mem_dyadic_of_le_zero le_rfl))
      (Eventually.of_forall fun p ↦ by
        dsimp [Function.uncurry]; simpa using abs_oscPerturbDerivX_le_mul_abs p.1 p.2)
  · have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo (dyadicScale 0) 1) := isOpen_univ.prod isOpen_Ioo
    refine continuousAt_of_locally_linear_bound (C := 32)
      (oscPerturbDerivX_of_notMem (not_mem_dyadic_of_half_le le_rfl)) ?_
    filter_upwards [hopen.mem_nhds ⟨mem_univ t₀, by
      rw [dyadicScale_zero]; constructor <;> norm_num⟩] with p hp
    exact abs_oscPerturbDerivX_le_near_half hp.2
  · have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo (dyadicScale (m + 1)) (2 * dyadicScale m)) :=
      isOpen_univ.prod isOpen_Ioo
    have hmem : dyadicScale m ∈ Ioo (dyadicScale (m + 1)) (2 * dyadicScale m) := by
      have h2 := two_mul_dyadicScale_succ m
      have hw1 := dyadicScale_pos (m + 1)
      have hwm := dyadicScale_pos m
      exact ⟨by linarith, by linarith⟩
    refine continuousAt_of_locally_linear_bound (C := 32)
      (oscPerturbDerivX_of_notMem (not_mem_dyadic_of_eq_dyadicScale m)) ?_
    filter_upwards [hopen.mem_nhds ⟨mem_univ t₀, hmem⟩] with p hp
    exact abs_oscPerturbDerivX_le_near_dyadic m hp.2
  · have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo (dyadicScale n) (2 * dyadicScale n)) :=
      isOpen_univ.prod isOpen_Ioo
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        Real.sin (dyadicFreq n * p.1) * dyadicBumpDeriv n p.2) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦ Real.sin (dyadicFreq n * p.1)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_fst)
      have h2 : Continuous (fun p : ℝ × ℝ ↦ dyadicBumpDeriv n p.2) := by
        unfold dyadicBumpDeriv quarticBumpDeriv
        fun_prop
      exact h1.mul h2
    refine hcont.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds ⟨mem_univ t₀, hn⟩] with p hp
    exact (oscPerturbDerivX_of_mem hp.2).symm

private lemma hasDerivAt_pointwiseLipBumpFn_space (t x : ℝ) :
    HasDerivAt (pointwiseLipBumpFn t) (-1 + oscPerturbDerivX t x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
  exact h1.add (hasDerivAt_oscPerturb t x)

/-- `pointwiseLipBumpFn` belongs to `IsClosedPointwiseWeakTestFunction T` for every `T : ℝ`. -/
theorem isClosedPointwiseWeakTestFunction_pointwiseLipBumpFn (T : ℝ) :
    IsClosedPointwiseWeakTestFunction T pointwiseLipBumpFn := by
  refine ⟨fun t _ ↦ pointwiseLipBumpFn_apply_one t,
    fun t _ x _ ↦ (hasDerivAt_pointwiseLipBumpFn_space t x).hasDerivWithinAt.differentiableWithinAt,
    ?_, fun x _ ↦ ?_⟩
  · have hcont : Continuous (fun p : ℝ × ℝ ↦ -1 + oscPerturbDerivX p.1 p.2) :=
      continuous_const.add continuous_oscPerturbDerivX
    refine hcont.continuousOn.congr fun p hp ↦ ?_
    exact (hasDerivAt_pointwiseLipBumpFn_space p.1 p.2).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one p.2 hp.2)
  · by_cases h : ∃ n : ℕ, x ∈ Ioo (dyadicScale n) (2 * dyadicScale n)
    · rcases h with ⟨n, hn⟩
      refine ⟨⟨dyadicFreq n, (dyadicFreq_pos n).le⟩,
        LipschitzWith.lipschitzOnWith <| LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_⟩
      change |pointwiseLipBumpFn t₁ x - pointwiseLipBumpFn t₂ x| ≤ dyadicFreq n * |t₁ - t₂|
      rw [pointwiseLipBumpFn_eq_add_oscPerturb, pointwiseLipBumpFn_eq_add_oscPerturb,
        oscPerturb_of_mem hn, oscPerturb_of_mem hn]
      have hsub : (1 - x + Real.sin (dyadicFreq n * t₁) * dyadicBump n x) -
          (1 - x + Real.sin (dyadicFreq n * t₂) * dyadicBump n x) =
          (Real.sin (dyadicFreq n * t₁) - Real.sin (dyadicFreq n * t₂)) * dyadicBump n x := by
        ring
      rw [hsub, abs_mul]
      have hu := dyadic_u_mem hn
      have hb0 : 0 ≤ dyadicBump n x := mul_nonneg (sq_nonneg _) (quarticBump_nonneg _)
      have hb1 : dyadicBump n x ≤ 1 := by
        dsimp [dyadicBump]
        have hw1 : (dyadicScale n) ^ 2 ≤ 1 := by
          have := dyadicScale_le_quarter n
          nlinarith [dyadicScale_pos n]
        calc (dyadicScale n) ^ 2 * quarticBump ((x - dyadicScale n) / dyadicScale n)
            ≤ 1 * 1 := mul_le_mul hw1 (quarticBump_le_one hu) (quarticBump_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hsin : |Real.sin (dyadicFreq n * t₁) - Real.sin (dyadicFreq n * t₂)| ≤
          dyadicFreq n * |t₁ - t₂| := by
        calc |Real.sin (dyadicFreq n * t₁) - Real.sin (dyadicFreq n * t₂)|
            ≤ |dyadicFreq n * t₁ - dyadicFreq n * t₂| := Real.abs_sin_sub_sin_le _ _
          _ = dyadicFreq n * |t₁ - t₂| := by
              rw [← mul_sub, abs_mul, abs_of_pos (dyadicFreq_pos n)]
      calc |Real.sin (dyadicFreq n * t₁) - Real.sin (dyadicFreq n * t₂)| * |dyadicBump n x|
          ≤ (dyadicFreq n * |t₁ - t₂|) * 1 :=
            mul_le_mul hsin (by rw [abs_of_nonneg hb0]; exact hb1) (abs_nonneg _) (by
              exact mul_nonneg (dyadicFreq_pos n).le (abs_nonneg _))
        _ = dyadicFreq n * |t₁ - t₂| := mul_one _
    · refine ⟨0, LipschitzWith.lipschitzOnWith <| LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_⟩
      change |pointwiseLipBumpFn t₁ x - pointwiseLipBumpFn t₂ x| ≤ 0 * |t₁ - t₂|
      rw [pointwiseLipBumpFn_eq_add_oscPerturb, pointwiseLipBumpFn_eq_add_oscPerturb,
        oscPerturb_of_notMem h, oscPerturb_of_notMem h]
      simp

private lemma integral_cos_sq_dyadic_subinterval (n : ℕ) :
    ∫ t in (5 / 2 * dyadicScale n)..(7 / 2 * dyadicScale n),
      (Real.cos (dyadicFreq n * t)) ^ 2 = dyadicScale n / 2 := by
  set ω := dyadicFreq n
  set w := dyadicScale n
  have hω : ω ≠ 0 := (dyadicFreq_pos n).ne'
  let H : ℝ → ℝ := fun t ↦ t / 2 + Real.sin (2 * ω * t) / (4 * ω)
  have hH_deriv (t : ℝ) : HasDerivAt H ((Real.cos (ω * t)) ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * ω * s) / (4 * ω))
        (Real.cos (2 * ω * t) * (2 * ω) / (4 * ω)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * ω)
      exact ((Real.hasDerivAt_sin (2 * ω * t)).comp t ha).div_const (4 * ω)
    exact (h1.add h2).congr_deriv (by
      have hcos : Real.cos (2 * ω * t) = 2 * (Real.cos (ω * t)) ^ 2 - 1 := by
        rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
      rw [hcos]; field_simp [hω]; ring)
  have hcont : Continuous (fun t : ℝ ↦ (Real.cos (ω * t)) ^ 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hH_deriv t)
    (hcont.intervalIntegrable _ _)]
  have hsin_a : Real.sin (2 * ω * (5 / 2 * w)) = 0 := by
    have heq : 2 * ω * (5 / 2 * w) = ((5 * 2 ^ (3 * n + 7) : ℕ) : ℝ) * Real.pi := by
      dsimp [ω, w, dyadicFreq, dyadicScale]
      have hpow : (2 : ℝ) ^ (4 * n + 8) = (2 : ℝ) ^ (3 * n + 6) * (2 : ℝ) ^ (n + 2) := by
        rw [← pow_add]; congr 1; omega
      have hpow2 : (2 : ℝ) ^ (3 * n + 7) = 2 * (2 : ℝ) ^ (3 * n + 6) := by
        rw [show 3 * n + 7 = (3 * n + 6) + 1 by omega, pow_succ]; ring
      have hne : (2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
      push_cast
      rw [hpow2, hpow]
      field_simp [hne]
    rw [heq, Real.sin_nat_mul_pi]
  have hsin_b : Real.sin (2 * ω * (7 / 2 * w)) = 0 := by
    have heq : 2 * ω * (7 / 2 * w) = ((7 * 2 ^ (3 * n + 7) : ℕ) : ℝ) * Real.pi := by
      dsimp [ω, w, dyadicFreq, dyadicScale]
      have hpow : (2 : ℝ) ^ (4 * n + 8) = (2 : ℝ) ^ (3 * n + 6) * (2 : ℝ) ^ (n + 2) := by
        rw [← pow_add]; congr 1; omega
      have hpow2 : (2 : ℝ) ^ (3 * n + 7) = 2 * (2 : ℝ) ^ (3 * n + 6) := by
        rw [show 3 * n + 7 = (3 * n + 6) + 1 by omega, pow_succ]; ring
      have hne : (2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
      push_cast
      rw [hpow2, hpow]
      field_simp [hne]
    rw [heq, Real.sin_nat_mul_pi]
  dsimp [H]
  rw [hsin_a, hsin_b]
  ring

/-- **Formalization note 2b counterexample (pointwise vs. uniform time-Lipschitzness, Definition
4.1, equation (4.2))**: even after closing the spatial domain to `[0, 1]` and requiring
`φ(t, 1) = 0`, spatial `C¹` regularity on `[0, 1]`, and joint continuity of `∂_x φ` on
`[0, 2] × [0, 1]`, pointwise-in-`x` time-Lipschitz continuity (`IsClosedPointwiseWeakTestFunction
2`) is insufficient for Theorem 4.3: for the canonical single-atom Lagrangian solution
(`α = canonicalVelocity`, `ρ₀ = δ₀`, `μ = 0`, `T = 2`), `pointwiseLipBumpFn` produces a
non-integrable outer transport integrand on `(0, 2]` and evaluates the Bochner weak transport
expression (4.2) at `τ = 2` to `1 ≠ 0`. -/
theorem erratum2_pointwiseLip_counterexample :
    let ρ₀ := finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩
    let μ : FiniteMeasure (Ioc (0 : ℝ) 2) := 0
    let Φ := lagrangianSolution isVelocityLaw_canonicalVelocity
      (by norm_num : (0 : ℝ) ≤ 2) ρ₀ μ
    let τ : Icc (0 : ℝ) 2 := ⟨2, by norm_num⟩
    IsClosedPointwiseWeakTestFunction 2 pointwiseLipBumpFn ∧
      IsLagrangianSolution canonicalVelocity 2 ρ₀ μ Φ ∧
      ¬ IntegrableOn (fun t ↦ ∫ x : Ico (0 : ℝ) 1,
          (derivWithin (fun s ↦ pointwiseLipBumpFn s x) (Icc 0 2) t +
            canonicalVelocity (totalLoadCurve Φ t) *
              derivWithin (pointwiseLipBumpFn t) (Icc 0 1) x)
          ∂(extendMeasureCurve Φ t)) (Ioc (0 : ℝ) τ) ∧
      (∫ t in Ioc (0 : ℝ) τ, ∫ x : Ico (0 : ℝ) 1,
          (derivWithin (fun s ↦ pointwiseLipBumpFn s x) (Icc 0 2) t +
            canonicalVelocity (totalLoadCurve Φ t) *
              derivWithin (pointwiseLipBumpFn t) (Icc 0 1) x)
          ∂(extendMeasureCurve Φ t)) +
        (∫ t : Ioc (0 : ℝ) 2 in {t : Ioc (0 : ℝ) 2 | (t : ℝ) ≤ τ},
          pointwiseLipBumpFn t 0 ∂(μ : Measure _)) -
        (∫ x : Ico (0 : ℝ) 1, pointwiseLipBumpFn τ x ∂(Φ τ : Measure _)) +
        (∫ x : Ico (0 : ℝ) 1, pointwiseLipBumpFn 0 x ∂(ρ₀ : Measure _)) = 1 := by
  intro ρ₀ μ Φ τ
  let F : ℝ → ℝ := fun t ↦ ∫ x : Ico (0 : ℝ) 1,
      (derivWithin (fun s ↦ pointwiseLipBumpFn s x) (Icc 0 2) t +
        canonicalVelocity (totalLoadCurve Φ t) *
          derivWithin (pointwiseLipBumpFn t) (Icc 0 1) x)
      ∂(extendMeasureCurve Φ t)
  have hnot_int : ¬ IntegrableOn F (Ioc (0 : ℝ) τ) := by
    intro hF
    have hF_abs : IntegrableOn (fun t ↦ |F t|) (Ioc (0 : ℝ) 2) := by
      have hF' : IntegrableOn F (Ioc (0 : ℝ) 2) := hF
      exact hF'.norm.congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
    have hbound_n (n : ℕ) :
        Real.pi / 4 * (2 : ℝ) ^ n - 33 ≤ ∫ t in Ioc (0 : ℝ) 2, |F t| := by
      set w := dyadicScale n
      set ω := dyadicFreq n
      set a := 5 / 2 * w
      set b := 7 / 2 * w
      have hw := dyadicScale_pos n
      have hω := dyadicFreq_pos n
      have hab : a ≤ b := by dsimp [a, b]; linarith
      have hsub : Ioc a b ⊆ Ioc (0 : ℝ) 2 := by
        intro t ht
        have hwq := dyadicScale_le_quarter n
        exact ⟨by dsimp [a] at ht; linarith [ht.1], by dsimp [b] at ht; linarith [ht.2]⟩
      let g : ℝ → ℝ := fun t ↦ ω * (w ^ 2 / 16) * (Real.cos (ω * t)) ^ 2 - 33
      have hg_cont : Continuous g := by
        dsimp [g]; fun_prop
      have hg_int : IntegrableOn g (Ioc a b) :=
        hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hle_pt (t : ℝ) (ht : t ∈ Ioc a b) : g t ≤ |F t| := by
        have ht2 : t ∈ Ioo (0 : ℝ) 2 := by
          have hwq := dyadicScale_le_quarter n
          exact ⟨by dsimp [a] at ht; linarith [ht.1], by dsimp [b] at ht; linarith [ht.2]⟩
        have hx_mem : t / 2 ∈ Ioo w (2 * w) := by
          dsimp [a, b] at ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hx_Ico : t / 2 ∈ Ico (0 : ℝ) 1 := by
          have hwq := dyadicScale_le_quarter n
          exact ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
        have hΦt : extendMeasureCurve Φ t = Measure.dirac ⟨t / 2, hx_Ico⟩ := by
          rw [extendMeasureCurve_of_mem Φ (Ioo_subset_Icc_self ht2)]
          have hsol := exampleDelta0_eq_lagrangianSolution ⟨t, Ioo_subset_Icc_self ht2⟩
          rw [show Φ ⟨t, Ioo_subset_Icc_self ht2⟩ =
            lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num) ρ₀ μ
              ⟨t, Ioo_subset_Icc_self ht2⟩ from rfl, hsol, dite_eq_left ht2.2]
          rfl
        have hF_eval : F t =
            derivWithin (fun s ↦ pointwiseLipBumpFn s (t / 2)) (Icc 0 2) t +
              canonicalVelocity (totalLoadCurve Φ t) *
                derivWithin (pointwiseLipBumpFn t) (Icc 0 1) (t / 2) := by
          dsimp only [F]
          rw [hΦt, integral_dirac]
        have hdt : derivWithin (fun s ↦ pointwiseLipBumpFn s (t / 2)) (Icc 0 2) t =
            ω * Real.cos (ω * t) * dyadicBump n (t / 2) := by
          have hfun : (fun s ↦ pointwiseLipBumpFn s (t / 2)) =
              fun s ↦ (1 - t / 2) + Real.sin (ω * s) * dyadicBump n (t / 2) :=
            funext fun s ↦ by
              rw [pointwiseLipBumpFn_eq_add_oscPerturb, oscPerturb_of_mem hx_mem]
          rw [hfun]
          have hd : HasDerivAt (fun s ↦ (1 - t / 2) + Real.sin (ω * s) * dyadicBump n (t / 2))
              (ω * Real.cos (ω * t) * dyadicBump n (t / 2)) t := by
            have ha : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
              simpa using (hasDerivAt_id t).const_mul ω
            have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
              (Real.hasDerivAt_sin (ω * t)).comp t ha
            exact ((hasDerivAt_const t (1 - t / 2)).add
              (hsin.mul_const (dyadicBump n (t / 2)))).congr_deriv (by ring)
          exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t
            (Ioo_subset_Icc_self ht2))
        have hdx_bd : |canonicalVelocity (totalLoadCurve Φ t) *
            derivWithin (pointwiseLipBumpFn t) (Icc 0 1) (t / 2)| ≤ 33 := by
          have hdx_eq : derivWithin (pointwiseLipBumpFn t) (Icc 0 1) (t / 2) =
              -1 + oscPerturbDerivX t (t / 2) :=
            (hasDerivAt_pointwiseLipBumpFn_space t (t / 2)).hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Icc zero_lt_one (t / 2) (Ico_subset_Icc_self hx_Ico))
          have hα_bd : |canonicalVelocity (totalLoadCurve Φ t)| ≤ 1 := by
            rw [abs_of_pos (isVelocityLaw_canonicalVelocity.pos (totalLoadCurve_nonneg Φ t))]
            exact isVelocityLaw_canonicalVelocity.le_one (totalLoadCurve_nonneg Φ t)
          have hosc_bd : |oscPerturbDerivX t (t / 2)| ≤ 32 := by
            calc |oscPerturbDerivX t (t / 2)| ≤ 32 * |t / 2| := abs_oscPerturbDerivX_le_mul_abs _ _
              _ ≤ 32 * 1 := by rw [abs_of_nonneg hx_Ico.1]; linarith [hx_Ico.2]
              _ = 32 := mul_one 32
          rw [abs_mul, hdx_eq]
          calc |canonicalVelocity (totalLoadCurve Φ t)| * |-1 + oscPerturbDerivX t (t / 2)|
              ≤ 1 * (|-1| + |oscPerturbDerivX t (t / 2)|) :=
                mul_le_mul hα_bd (abs_add_le _ _) (abs_nonneg _) zero_le_one
            _ ≤ 1 * (1 + 32) := by norm_num; linarith
            _ = 33 := by norm_num
        have hb_ge : w ^ 2 / 16 ≤ dyadicBump n (t / 2) := by
          dsimp [dyadicBump]
          have hu1 : 1 / 4 ≤ (t / 2 - w) / w := by
            rw [le_div_iff₀ hw]; dsimp [a] at ht; linarith [ht.1]
          have hu2 : (t / 2 - w) / w ≤ 3 / 4 := by
            rw [div_le_iff₀ hw]; dsimp [b] at ht; linarith [ht.2]
          calc w ^ 2 / 16 = w ^ 2 * (1 / 16) := by ring
            _ ≤ w ^ 2 * quarticBump ((t / 2 - w) / w) :=
              mul_le_mul_of_nonneg_left (quarticBump_ge_of_mem hu1 hu2) (sq_nonneg w)
        have hcos_sq : (Real.cos (ω * t)) ^ 2 ≤ |Real.cos (ω * t)| := by
          have hc1 : |Real.cos (ω * t)| ≤ 1 := Real.abs_cos_le_one _
          rw [← sq_abs (Real.cos (ω * t))]
          nlinarith [abs_nonneg (Real.cos (ω * t))]
        have hdt_ge : ω * (w ^ 2 / 16) * (Real.cos (ω * t)) ^ 2 ≤
            |ω * Real.cos (ω * t) * dyadicBump n (t / 2)| := by
          rw [abs_mul, abs_mul, abs_of_pos hω,
            abs_of_nonneg (le_trans (by positivity) hb_ge)]
          calc ω * (w ^ 2 / 16) * (Real.cos (ω * t)) ^ 2
              = ω * (Real.cos (ω * t)) ^ 2 * (w ^ 2 / 16) := by ring
            _ ≤ ω * |Real.cos (ω * t)| * dyadicBump n (t / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hcos_sq hω.le) hb_ge (by positivity)
                (mul_nonneg hω.le (abs_nonneg _))
        have htri := abs_sub_abs_le_abs_add
          (ω * Real.cos (ω * t) * dyadicBump n (t / 2))
          (canonicalVelocity (totalLoadCurve Φ t) *
            derivWithin (pointwiseLipBumpFn t) (Icc 0 1) (t / 2))
        rw [hF_eval, hdt]
        dsimp [g]
        linarith
      have hint_g : ∫ t in Ioc a b, g t = ω * w ^ 3 / 32 - 33 * w := by
        rw [← intervalIntegral.integral_of_le hab]
        dsimp [g]
        have hc_int : IntervalIntegrable
            (fun t : ℝ ↦ ω * (w ^ 2 / 16) * (Real.cos (ω * t)) ^ 2) volume a b := by
          have hc : Continuous (fun t : ℝ ↦ ω * (w ^ 2 / 16) * (Real.cos (ω * t)) ^ 2) := by
            fun_prop
          exact hc.intervalIntegrable a b
        rw [intervalIntegral.integral_sub hc_int intervalIntegrable_const,
          intervalIntegral.integral_const_mul, integral_cos_sq_dyadic_subinterval n,
          intervalIntegral.integral_const, smul_eq_mul]
        dsimp [a, b]; ring
      have hscale : ω * w ^ 3 / 32 = Real.pi / 4 * (2 : ℝ) ^ n := by
        dsimp [ω, w, dyadicFreq, dyadicScale]
        have hpow : (2 : ℝ) ^ (4 * n + 8) =
            (2 : ℝ) ^ (n + 2) * ((2 : ℝ) ^ (n + 2)) ^ 3 := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have hne : (2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
        rw [hpow, inv_pow]
        field_simp [hne]
        rw [show n + 2 = n + 1 + 1 by omega, pow_succ, pow_succ]
        ring
      have h33 : 33 * w ≤ 33 := by
        have := dyadicScale_le_quarter n; linarith
      calc Real.pi / 4 * (2 : ℝ) ^ n - 33
          ≤ ω * w ^ 3 / 32 - 33 * w := by linarith [hscale, h33]
        _ = ∫ t in Ioc a b, g t := hint_g.symm
        _ ≤ ∫ t in Ioc a b, |F t| :=
            setIntegral_mono_on hg_int (hF_abs.mono_set hsub) measurableSet_Ioc hle_pt
        _ ≤ ∫ t in Ioc (0 : ℝ) 2, |F t| :=
            setIntegral_mono_set hF_abs (ae_of_all _ fun _ ↦ abs_nonneg _)
              (Eventually.of_forall hsub)
    set I : ℝ := ∫ t in Ioc (0 : ℝ) 2, |F t|
    obtain ⟨N, hN⟩ := exists_nat_gt ((4 / Real.pi) * (I + 34))
    have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hmul : I + 34 < Real.pi / 4 * (2 : ℝ) ^ N := by
      have h1 : (4 / Real.pi) * (I + 34) < (2 : ℝ) ^ N := hN.trans hpow
      have hpi : 0 < Real.pi / 4 := by positivity
      have h2 := mul_lt_mul_of_pos_left h1 hpi
      have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hcancel : Real.pi / 4 * (4 / Real.pi * (I + 34)) = I + 34 := by field_simp [hne]
      linarith
    linarith [hbound_n N]
  refine ⟨isClosedPointwiseWeakTestFunction_pointwiseLipBumpFn 2,
    lagrangianSolution_spec isVelocityLaw_canonicalVelocity (by norm_num) ρ₀ μ, hnot_int, ?_⟩
  have hI₁ : (∫ t in Ioc (0 : ℝ) τ, F t) = 0 := integral_undef hnot_int
  have hI₂ : (∫ t : Ioc (0 : ℝ) 2 in {t : Ioc (0 : ℝ) 2 | (t : ℝ) ≤ τ},
      pointwiseLipBumpFn t 0 ∂(μ : Measure _)) = 0 := by
    simp [μ]
  have hΦτ : Φ τ = 0 := by
    rw [show Φ τ = lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num) ρ₀ μ τ from rfl,
      exampleDelta0_eq_lagrangianSolution τ, dite_eq_right (lt_irrefl (2 : ℝ))]
  have hI₃ : (∫ x : Ico (0 : ℝ) 1, pointwiseLipBumpFn τ x ∂(Φ τ : Measure _)) = 0 := by
    simp [hΦτ]
  have hI₄ : (∫ x : Ico (0 : ℝ) 1, pointwiseLipBumpFn 0 x ∂(ρ₀ : Measure _)) = 1 := by
    change ∫ x : Ico (0 : ℝ) 1, pointwiseLipBumpFn 0 x
      ∂Measure.dirac ⟨0, left_mem_Ico.mpr zero_lt_one⟩ = 1
    rw [integral_dirac, pointwiseLipBumpFn_apply_zero]
  change (∫ t in Ioc (0 : ℝ) τ, F t) + _ - _ + _ = 1
  rw [hI₁, hI₂, hI₃, hI₄]; norm_num

end Erratum2b

/-! ### 4. Formalization note 3: Lemma 4.2 exit and quantifier-order counterexamples -/

section Erratum3

private lemma lagrangianSemiflow_zero_zero (T : ℝ) (hT : 0 ≤ T) (t r x₀ : ℝ) :
    lagrangianSemiflow isVelocityLaw_canonicalVelocity hT
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) T)) t r x₀ =
      x₀ + IccExtend hT (⟨fun u : Icc (0 : ℝ) T ↦ (u : ℝ), continuous_subtype_val⟩ :
        C(Icc (0 : ℝ) T, ℝ)) t -
        IccExtend hT (⟨fun u : Icc (0 : ℝ) T ↦ (u : ℝ), continuous_subtype_val⟩ :
          C(Icc (0 : ℝ) T, ℝ)) r := by
  let ξ : C(Icc (0 : ℝ) T, ℝ) := ⟨fun u : Icc (0 : ℝ) T ↦ (u : ℝ), continuous_subtype_val⟩
  have hξ : IsGlobalCharCurve canonicalVelocity T (0 : FiniteMeasure (Ico (0 : ℝ) 1))
      (0 : FiniteMeasure (Ioc (0 : ℝ) T)) hT ξ := fun u ↦ by
    simp [ξ, remainingMass_def]
  rw [lagrangianSemiflow_def, ← lagrangianCharCurve_unique isVelocityLaw_canonicalVelocity hT hξ]

/-- **Formalization note 3a counterexample (Lemma 4.2 exit discontinuity)**: for the zero-data
semiflow on `[0, 2]` (`X(t; 0, x₀) = x₀ + t`) and `φ(t, x) = 1 - x` (`IsWeakTestFunction 2`), at
every `t ∈ (0, 1)` the trajectory starting at `x₀ = 1 - t ∈ [0, 1)` hits `x = 1` at time `t`,
where `s ↦ extendWeakTest φ s (X(s; 0, x₀))` is not differentiable. -/
theorem erratum3_weakChainRule_exit_counterexample :
    IsWeakTestFunction 2 (fun _ x ↦ 1 - x) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x₀ : Ico (0 : ℝ) 1,
      ¬ DifferentiableAt ℝ (fun s ↦ extendWeakTest (fun _ x ↦ 1 - x) s
        (lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 2)
          (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) s 0 x₀)) t := by
  refine ⟨isWeakTestFunction_one_sub 2, fun t ht ↦ ?_⟩
  let x₀ : Ico (0 : ℝ) 1 := ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  refine ⟨x₀, fun hd ↦ ?_⟩
  have hX {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
      lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 2)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) s 0 x₀ =
      (1 - t) + s := by
    rw [lagrangianSemiflow_zero_zero 2 (by norm_num),
      IccExtend_of_mem (by norm_num) _ hs,
      IccExtend_of_mem (by norm_num) _ (left_mem_Icc.mpr (by norm_num))]; simp [x₀]
  have hev_left : (fun s ↦ extendWeakTest (fun _ x ↦ 1 - x) s
      (lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 2)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) s 0 x₀)) =ᶠ[
      𝓝[Iio t] t] fun s ↦ t - s := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht.1),
      self_mem_nhdsWithin] with s hs₀ hslt
    change 0 < s at hs₀; change s < t at hslt
    have hs₂ : s ∈ Icc (0 : ℝ) 2 := ⟨hs₀.le, by linarith [ht.2]⟩
    rw [hX hs₂, extendWeakTest_of_mem ⟨by linarith [ht.2], by linarith⟩]; ring
  have hev_right : (fun s ↦ extendWeakTest (fun _ x ↦ 1 - x) s
      (lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 2)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) s 0 x₀)) =ᶠ[
      𝓝[Ici t] t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
        (isOpen_Iio.mem_nhds (by linarith [ht.2] : t < 2)), self_mem_nhdsWithin]
      with s hs₂ ht_le
    change s < 2 at hs₂; change t ≤ s at ht_le
    have hs₀₂ : s ∈ Icc (0 : ℝ) 2 := ⟨ht.1.le.trans ht_le, hs₂.le⟩
    rw [hX hs₀₂, extendWeakTest_of_notMem (fun hmem ↦ by linarith [hmem.2])]
  let d := deriv (fun s ↦ extendWeakTest (fun _ x ↦ 1 - x) s
    (lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 2)
      (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) s 0 x₀)) t
  have hd_at : HasDerivAt (fun s ↦ extendWeakTest (fun _ x ↦ 1 - x) s
      (lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 2)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) s 0 x₀)) d t :=
    hd.hasDerivAt
  have hd_left : HasDerivWithinAt (fun s ↦ t - s) d (Iio t) t := by
    simpa using (hd_at.hasDerivWithinAt (s := Iio t)).congr_of_eventuallyEq hev_left.symm
      (by rw [hX ⟨ht.1.le, by linarith [ht.2]⟩,
        extendWeakTest_of_notMem (fun h ↦ by linarith [h.2])]; ring)
  have h1 : HasDerivWithinAt (fun s ↦ t - s) (-1) (Iio t) t :=
    ((hasDerivWithinAt_const t (Iio t) t).sub (hasDerivWithinAt_id t (Iio t))).congr_deriv
      (by norm_num)
  have h2 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici t) t := hasDerivWithinAt_const t (Ici t) 0
  have hd_right : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) d (Ici t) t := by
    simpa using (hd_at.hasDerivWithinAt (s := Ici t)).congr_of_eventuallyEq hev_right.symm
      (by rw [hX ⟨ht.1.le, by linarith [ht.2]⟩,
        extendWeakTest_of_notMem (fun h ↦ by linarith [h.2])])
  have hneg1 := (uniqueDiffWithinAt_Iio t).eq_deriv (Iio t) hd_left h1
  have h0 := (uniqueDiffWithinAt_Ici t).eq_deriv (Ici t) hd_right h2
  linarith

/-- **Formalization note 3b counterexample (Lemma 4.2 quantifier order)**: even along `x₀ = 0`
strictly prior to exit (`X(t; 0, 0) = t < 1`), at every `t₀ ∈ (0, 1)` the test function
`φ(t, x) = |t - t₀| * (1 - x)` satisfies `IsWeakTestFunction 1 φ` while `s ↦ φ s (X(s; 0, 0))`
fails to be differentiable at `t₀`, showing that `∀ᵐ t, ∀ φ ∈ Ψ, DifferentiableAt ...` fails. -/
theorem erratum3_weakChainRule_quantifier_counterexample :
    (∀ t₀ ∈ Ioo (0 : ℝ) 1, IsWeakTestFunction 1 (fun t x ↦ |t - t₀| * (1 - x))) ∧
    ¬ ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ∀ φ : ℝ → ℝ → ℝ, IsWeakTestFunction 1 φ →
        DifferentiableAt ℝ (fun s ↦ φ s
          (lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
            (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) 1)) s 0 0)) t := by
  have hφ (t₀ : ℝ) : IsWeakTestFunction 1 (fun t x ↦ |t - t₀| * (1 - x)) := by
    have hd (t x : ℝ) :
        HasDerivWithinAt (fun y ↦ |t - t₀| * (1 - y)) (-|t - t₀|) (Icc 0 1) x := by
      have hsub := (hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (1 : ℝ)).sub
        (hasDerivWithinAt_id x (Icc (0 : ℝ) 1))
      simpa using hsub.const_mul |t - t₀|
    refine ⟨fun _ _ ↦ by ring, fun t _ x _ ↦ (hd t x).differentiableWithinAt, ?_,
      ⟨1, fun x hx ↦ LipschitzWith.lipschitzOnWith <|
        LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
          change |(|t₁ - t₀| * (1 - x) - |t₂ - t₀| * (1 - x))| ≤ 1 * |t₁ - t₂|
          rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2), one_mul]
          calc |(|t₁ - t₀| - |t₂ - t₀|)| * (1 - x)
              ≤ |t₁ - t₂| * 1 := mul_le_mul (by
                calc |(|t₁ - t₀| - |t₂ - t₀|)| ≤ |(t₁ - t₀) - (t₂ - t₀)| := abs_abs_sub_abs_le _ _
                  _ = |t₁ - t₂| := by ring_nf)
                (sub_le_self 1 hx.1) (sub_nonneg.mpr hx.2) (abs_nonneg _)
            _ = |t₁ - t₂| := mul_one _⟩⟩
    refine (((continuous_fst.sub (continuous_const (y := t₀))).abs.neg).continuousOn).congr
      fun p hp ↦ ?_
    exact (hd p.1 p.2).derivWithin (uniqueDiffOn_Icc zero_lt_one p.2 hp.2)
  refine ⟨fun t₀ _ ↦ hφ t₀, fun hae ↦ ?_⟩
  have hpos_meas : volume (Ioo (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Ioo]; simp
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  obtain ⟨t₀, ht₀, hd⟩ : ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      ∀ φ : ℝ → ℝ → ℝ, IsWeakTestFunction 1 φ →
        DifferentiableAt ℝ (fun s ↦ φ s
          (lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
            (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) 1)) s 0 0)) t₀ := by
    by_contra hnone
    push Not at hnone
    have hsub : Ioo (0 : ℝ) 1 ⊆ {t | ¬ (t ∈ Icc (0 : ℝ) 1 →
        ∀ φ : ℝ → ℝ → ℝ, IsWeakTestFunction 1 φ →
          DifferentiableAt ℝ (fun s ↦ φ s
            (lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
              (0 : FiniteMeasure (Ico (0 : ℝ) 1))
              (0 : FiniteMeasure (Ioc (0 : ℝ) 1)) s 0 0)) t)} := by
      intro t ht h
      obtain ⟨φ, hφ', hnd⟩ := hnone t ht
      exact hnd (h (Ioo_subset_Icc_self ht) φ hφ')
    exact hpos_meas (measure_mono_null hsub (ae_iff.mp hae))
  have ht₀_diff := hd (fun t x ↦ |t - t₀| * (1 - x)) (hφ t₀)
  have hX {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) 1)) s 0 0 = s := by
    rw [lagrangianSemiflow_zero_zero 1 (by norm_num),
      IccExtend_of_mem (by norm_num) _ hs,
      IccExtend_of_mem (by norm_num) _ (left_mem_Icc.mpr (by norm_num))]; simp
  have hev_left : (fun s ↦ |s - t₀| * (1 - lagrangianSemiflow isVelocityLaw_canonicalVelocity
      (by norm_num : (0 : ℝ) ≤ 1) (0 : FiniteMeasure (Ico (0 : ℝ) 1))
      (0 : FiniteMeasure (Ioc (0 : ℝ) 1)) s 0 0)) =ᶠ[𝓝[Iic t₀] t₀]
      fun s ↦ (t₀ - s) * (1 - s) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht₀.1),
      self_mem_nhdsWithin] with s hs0 hsle
    rw [hX ⟨hs0.le, hsle.trans ht₀.2.le⟩, abs_of_nonpos (sub_nonpos.mpr hsle), neg_sub]
  have hev_right : (fun s ↦ |s - t₀| * (1 - lagrangianSemiflow isVelocityLaw_canonicalVelocity
      (by norm_num : (0 : ℝ) ≤ 1) (0 : FiniteMeasure (Ico (0 : ℝ) 1))
      (0 : FiniteMeasure (Ioc (0 : ℝ) 1)) s 0 0)) =ᶠ[𝓝[Ici t₀] t₀]
      fun s ↦ (s - t₀) * (1 - s) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds ht₀.2),
      self_mem_nhdsWithin] with s hs1 hsge
    rw [hX ⟨ht₀.1.le.trans hsge, hs1.le⟩, abs_of_nonneg (sub_nonneg.mpr hsge)]
  have hl_alg : HasDerivWithinAt (fun s ↦ (t₀ - s) * (1 - s)) (-(1 - t₀)) (Iic t₀) t₀ := by
    have h1 : HasDerivWithinAt (fun s ↦ t₀ - s) (-1) (Iic t₀) t₀ :=
      ((hasDerivWithinAt_const t₀ (Iic t₀) t₀).sub (hasDerivWithinAt_id t₀ (Iic t₀))).congr_deriv
        (by norm_num)
    have h2 : HasDerivWithinAt (fun s ↦ 1 - s) (-1) (Iic t₀) t₀ :=
      ((hasDerivWithinAt_const t₀ (Iic t₀) (1 : ℝ)).sub
        (hasDerivWithinAt_id t₀ (Iic t₀))).congr_deriv (by norm_num)
    exact (h1.mul h2).congr_deriv (by ring)
  have hr_alg : HasDerivWithinAt (fun s ↦ (s - t₀) * (1 - s)) (1 - t₀) (Ici t₀) t₀ := by
    have h1 : HasDerivWithinAt (fun s ↦ s - t₀) 1 (Ici t₀) t₀ :=
      ((hasDerivWithinAt_id t₀ (Ici t₀)).sub (hasDerivWithinAt_const t₀ (Ici t₀) t₀)).congr_deriv
        (by norm_num)
    have h2 : HasDerivWithinAt (fun s ↦ 1 - s) (-1) (Ici t₀) t₀ :=
      ((hasDerivWithinAt_const t₀ (Ici t₀) (1 : ℝ)).sub
        (hasDerivWithinAt_id t₀ (Ici t₀))).congr_deriv (by norm_num)
    exact (h1.mul h2).congr_deriv (by ring)
  let d := deriv (fun s ↦ |s - t₀| * (1 - lagrangianSemiflow isVelocityLaw_canonicalVelocity
    (by norm_num : (0 : ℝ) ≤ 1) (0 : FiniteMeasure (Ico (0 : ℝ) 1))
    (0 : FiniteMeasure (Ioc (0 : ℝ) 1)) s 0 0)) t₀
  have hd_at : HasDerivAt
      (fun s ↦ |s - t₀| * (1 - lagrangianSemiflow isVelocityLaw_canonicalVelocity
        (by norm_num : (0 : ℝ) ≤ 1) (0 : FiniteMeasure (Ico (0 : ℝ) 1))
        (0 : FiniteMeasure (Ioc (0 : ℝ) 1)) s 0 0)) d t₀ :=
    ht₀_diff.hasDerivAt
  have hl_eq : HasDerivWithinAt (fun s ↦ (t₀ - s) * (1 - s)) d (Iic t₀) t₀ := by
    simpa [hX (Ioo_subset_Icc_self ht₀)] using
      (hd_at.hasDerivWithinAt (s := Iic t₀)).congr_of_eventuallyEq hev_left.symm
        (by simp [hX (Ioo_subset_Icc_self ht₀)])
  have hr_eq : HasDerivWithinAt (fun s ↦ (s - t₀) * (1 - s)) d (Ici t₀) t₀ := by
    simpa [hX (Ioo_subset_Icc_self ht₀)] using
      (hd_at.hasDerivWithinAt (s := Ici t₀)).congr_of_eventuallyEq hev_right.symm
        (by simp [hX (Ioo_subset_Icc_self ht₀)])
  have h1 := (uniqueDiffWithinAt_Iic t₀).eq_deriv (Iic t₀) hl_alg hl_eq
  have h2 := (uniqueDiffWithinAt_Ici t₀).eq_deriv (Ici t₀) hr_alg hr_eq
  linarith [ht₀.2]

end Erratum3

end Papers.arxiv_1903_00797
