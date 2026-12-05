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

public import PaperLib.Analysis.QCalculus.QFractional
public import Papers.arxiv_1910_05130.Lattices
public import Papers.arxiv_1910_05130.ModQGamma
public import Papers.arxiv_1910_05130.GenPower

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Fractional Differences and Iterated Lattice Differences

Formalization of Section 1 (`\ref{uni2}`, `\ref{uni1}`, Diaz–Osler, Al-Salam/Agarwal, and
`\ref{def3}`–`\ref{def8}`) of Jinfa Cheng,
*On the Definitions of Fractional Sum and Difference on Non-uniform Lattices*
(`arXiv:1910.05130v1`), under standard Lean axioms:

* **Uniform lattices & classical operators (`\ref{uni2}`, `\ref{uni1}`, L196, L300–310)**:
  `uniformLinear_condition1`, `uniformLinear_condition2`, `uniformQ_condition1`,
  `uniformQ_condition2`, `diazOslerDiff`, `agarwalQDiff` (paired with `QCalculus.qFracInt`).
* **Gray–Zhang (`\ref{def3}`, `\ref{def4}`)**: `grayZhangPochhammer`, `grayZhangSum`,
  `grayZhangDiff`.
* **Uniform fractional calculus (`\ref{def5}`, `\ref{def6}`)**: `uniformBinom`,
  `uniformFracSum`, `grayZhangSum_eq_uniformFracSum`, `iterBwdDiff`, `uniformRLDiff`,
  `uniformCaputoDiff`.
* **Nikiforov–Uvarov–Suslov (`\ref{def7}`, `\ref{def8}`)**: `nusIterNablaDiff`,
  `nusIterNablaDiffGamma`, `latticeNum_qPascal`, `iterNablaDiff_eq_nusIterNablaDiff`,
  `nusIterNablaDiff_eq_nusIterNablaDiffGamma`, `iterNablaDiff_eq_nusIterNablaDiffGamma`,
  `γ = 1` specializations, and canonical lattice witnesses.

## Source correspondence

* `main.tex` (`arXiv:1910.05130v1`):
  - Definition 1 (`\label{uni2}`, `\label{uni1}`): `uniformLinear_condition1`,
    `uniformLinear_condition2`, `uniformQ_condition1`, `uniformQ_condition2`.
  - Section 1 L196 (Diaz–Osler): `diazOslerDiff`.
  - Definition 3 (`\label{def3}`) & Definition 4 (`\label{def4}`): `grayZhangPochhammer`,
    `grayZhangSum`, `grayZhangDiff`.
  - Definition 5 (`\label{def5}`) & Definition 6 (`\label{def6}`): `uniformBinom`,
    `uniformFracSum`, `grayZhangSum_eq_uniformFracSum`, `uniformRLDiff`, `uniformCaputoDiff`.
  - Section 1 L300–310 (Al-Salam, Agarwal): `QCalculus.qFracInt`, `agarwalQDiff`.
  - Definition 7 (`\label{def7}`) & Definition 8 (`\label{def8}`): `nusIterNablaDiff`,
    `nusIterNablaDiffGamma`, `iterNablaDiff_eq_nusIterNablaDiff`,
    `iterNablaDiff_eq_nusIterNablaDiffGamma`, `nusIterNablaDiff_one_eq`,
    `nusIterNablaDiffGamma_one_eq`.

## Formalization notes

* Definition 7 (`\ref{def7}`): `main.tex` places `\prod_{l=0}^n` outside the fraction containing
  `\nabla x_{n+1}(s - k)`; the product belongs strictly to the denominator.
* Definition 8 (`\ref{def8}`): `main.tex` omits `((latticeScale L) ^ (n + 1))⁻¹` and uses `c`
  rather than `latticeAsym L`.
-/

@[expose] public section

namespace Papers.arxiv_1910_05130

open Finset

/-! ## Uniform lattices and classical fractional operators -/

section UniformLatticesAndSeries

/-- First lattice condition for the uniform linear lattice `x(s) = s` (`\ref{uni2}`). -/
theorem uniformLinear_condition1 :
    ∃ α β : ℂ, ∀ s : ℂ, ((s + 1) + s) / 2 = α * (s + 1 / 2) + β :=
  ⟨1, 0, fun s ↦ by ring⟩

/-- Second lattice condition for the uniform linear lattice `x(s) = s` (`\ref{uni2}`). -/
theorem uniformLinear_condition2 :
    ∃ a₀ a₁ a₂ : ℂ, ∀ s : ℂ,
      (s + 1) ^ 2 + s ^ 2 = a₂ * (s + 1 / 2) ^ 2 + a₁ * (s + 1 / 2) + a₀ :=
  ⟨1 / 2, 0, 2, fun s ↦ by ring⟩

/-- First lattice condition for the uniform `q`-lattice `x(s) = q^s` (`\ref{uni1}`, `0 < q`). -/
theorem uniformQ_condition1 {q : ℝ} (hq0 : 0 < q) :
    ∃ α β : ℂ, ∀ s : ℂ,
      ((q : ℂ) ^ (s + 1) + (q : ℂ) ^ s) / 2 = α * (q : ℂ) ^ (s + 1 / 2) + β := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  refine ⟨((q : ℂ) ^ (1 / 2 : ℂ) + (q : ℂ) ^ (-(1 / 2 : ℂ))) / 2, 0, fun s ↦ ?_⟩
  have h1 : (q : ℂ) ^ (s + 1) = (q : ℂ) ^ (1 / 2 : ℂ) * (q : ℂ) ^ (s + 1 / 2) := by
    rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
  have h2 : (q : ℂ) ^ s = (q : ℂ) ^ (-(1 / 2 : ℂ)) * (q : ℂ) ^ (s + 1 / 2) := by
    rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
  rw [h1, h2]; ring

/-- Second lattice condition for the uniform `q`-lattice `x(s) = q^s` (`\ref{uni1}`, `0 < q`). -/
theorem uniformQ_condition2 {q : ℝ} (hq0 : 0 < q) :
    ∃ a₀ a₁ a₂ : ℂ, ∀ s : ℂ,
      ((q : ℂ) ^ (s + 1)) ^ 2 + ((q : ℂ) ^ s) ^ 2 =
        a₂ * ((q : ℂ) ^ (s + 1 / 2)) ^ 2 + a₁ * (q : ℂ) ^ (s + 1 / 2) + a₀ := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  refine ⟨0, 0, ((q : ℂ) ^ (1 / 2 : ℂ)) ^ 2 + ((q : ℂ) ^ (-(1 / 2 : ℂ))) ^ 2, fun s ↦ ?_⟩
  have h1 : (q : ℂ) ^ (s + 1) = (q : ℂ) ^ (1 / 2 : ℂ) * (q : ℂ) ^ (s + 1 / 2) := by
    rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
  have h2 : (q : ℂ) ^ s = (q : ℂ) ^ (-(1 / 2 : ℂ)) * (q : ℂ) ^ (s + 1 / 2) := by
    rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
  rw [h1, h2]; ring

/-- Diaz–Osler Grünwald–Letnikov fractional difference series `∇^α f(x)` (Section 1, Eq. `(196)`):
`∑' k : ℕ, (-1)^k * (descPochhammer ℂ k).eval α / k! * f (x - k)`. -/
noncomputable def diazOslerDiff (α : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * ((descPochhammer ℂ k).eval α / (k.factorial : ℂ)) * f (x - k)

/-- Defining series formula for `diazOslerDiff`. -/
theorem diazOslerDiff_def (α : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    diazOslerDiff α f x =
      ∑' k : ℕ, (-1 : ℂ) ^ k * ((descPochhammer ℂ k).eval α / (k.factorial : ℂ)) * f (x - k) :=
  rfl

/-- Agarwal `q`-fractional difference `D_q^α f(x) = I_q^{-α} f(x)` (Section 1, Eq. `(310)`),
built on Al-Salam's fractional `q`-integral `QCalculus.qFracInt` (Eq. `(300)`). -/
noncomputable def agarwalQDiff (q α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  QCalculus.qFracInt q (-α) f x

/-- Defining identity `agarwalQDiff q α f x = QCalculus.qFracInt q (-α) f x`. -/
theorem agarwalQDiff_def (q α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    agarwalQDiff q α f x = QCalculus.qFracInt q (-α) f x := rfl

end UniformLatticesAndSeries

/-! ## Gray–Zhang fractional sum and difference -/

section GrayZhang

/-- Generalized Pochhammer symbol `(α)_β` (`\ref{def3}`): ascending Pochhammer when `β ∈ ℕ`,
`0` when `α = 0` and `β ∉ ℕ`, and `Γ(α + β) / Γ(α)` otherwise. -/
noncomputable def grayZhangPochhammer (α β : ℂ) : ℂ := by
  classical
  exact if h : ∃ n : ℕ, β = n then (ascPochhammer ℂ h.choose).eval α
    else if α = 0 then 0 else Complex.Gamma (α + β) / Complex.Gamma α

/-- Natural-number evaluation `(α)_n` for `grayZhangPochhammer`. -/
theorem grayZhangPochhammer_natCast (α : ℂ) (n : ℕ) :
    grayZhangPochhammer α n = (ascPochhammer ℂ n).eval α := by
  classical
  have h : ∃ m : ℕ, (n : ℂ) = m := ⟨n, rfl⟩
  simp only [grayZhangPochhammer, h, ↓reduceDIte]
  rw [Nat.cast_injective h.choose_spec.symm]

/-- Unit evaluation `(α)_0 = 1`. -/
@[simp] theorem grayZhangPochhammer_zero_right (α : ℂ) : grayZhangPochhammer α 0 = 1 := by
  simpa using grayZhangPochhammer_natCast α 0

/-- Left-zero evaluation `(0)_β = 0` for `β ≠ 0`. -/
theorem grayZhangPochhammer_zero_left {β : ℂ} (hβ : β ≠ 0) :
    grayZhangPochhammer 0 β = 0 := by
  classical
  by_cases h : ∃ n : ℕ, β = n
  · rcases h with ⟨n, rfl⟩
    cases n with
    | zero => simp at hβ
    | succ m =>
      rw [grayZhangPochhammer_natCast, ascPochhammer_eval_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos m)) (by simp)
  · simp [grayZhangPochhammer, h]

/-- Representation `(α)_β = Γ(α + β) / Γ(α)` away from nonpositive integer poles of `Γ(α)`. -/
theorem grayZhangPochhammer_eq_gamma_div {α β : ℂ} (hα : ∀ m : ℕ, α ≠ -(m : ℂ)) :
    grayZhangPochhammer α β = Complex.Gamma (α + β) / Complex.Gamma α := by
  classical
  by_cases h : ∃ n : ℕ, β = n
  · rcases h with ⟨n, rfl⟩
    rw [grayZhangPochhammer_natCast, Complex.Gamma_add_nat_div_Gamma_eq α hα]
  · have hα0 : α ≠ 0 := by simpa using hα 0
    simp [grayZhangPochhammer, h, hα0]

/-- Gray–Zhang `α`-th order fractional sum `S_a^α f(x)` (`\ref{def3}`). -/
noncomputable def grayZhangSum (f : ℂ → ℂ) (α a x : ℂ) : ℂ :=
  (Complex.Gamma α)⁻¹ * rangeInt (fun k ↦ grayZhangPochhammer (x - k + 1) (α - 1) * f k) a x

/-- Defining formula for `grayZhangSum`. -/
theorem grayZhangSum_def (f : ℂ → ℂ) (α a x : ℂ) : grayZhangSum f α a x =
    (Complex.Gamma α)⁻¹ * rangeInt (fun k ↦ grayZhangPochhammer (x - k + 1) (α - 1) * f k) a x :=
  rfl

/-- Finite-sum form of `grayZhangSum` at `x = a + n`. -/
theorem grayZhangSum_add_nat (f : ℂ → ℂ) (α a : ℂ) (n : ℕ) :
    grayZhangSum f α a (a + n) = (Complex.Gamma α)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      grayZhangPochhammer ((n - k + 1 : ℕ) : ℂ) (α - 1) * f (a + k) := by
  rw [grayZhangSum_def, rangeInt_add_nat]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 2; rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]; ring

/-- Gray–Zhang `α`-th order fractional difference `∇_a^α f(x) = S_a^{-α} f(x)` (`\ref{def4}`). -/
noncomputable def grayZhangDiff (f : ℂ → ℂ) (α a x : ℂ) : ℂ := grayZhangSum f (-α) a x

/-- Defining identity `grayZhangDiff f α a x = grayZhangSum f (-α) a x`. -/
theorem grayZhangDiff_def (f : ℂ → ℂ) (α a x : ℂ) :
    grayZhangDiff f α a x = grayZhangSum f (-α) a x := rfl

end GrayZhang

/-! ## Uniform fractional sums and Riemann–Liouville / Caputo differences -/

section UniformFractional

/-- Generalized rising binomial coefficient `[α; n] = (α)_n / n!` (`\ref{def5}`). -/
noncomputable def uniformBinom (α : ℂ) (n : ℕ) : ℂ :=
  (ascPochhammer ℂ n).eval α / (n.factorial : ℂ)

/-- Defining formula for `uniformBinom`. -/
theorem uniformBinom_def (α : ℂ) (n : ℕ) :
    uniformBinom α n = (ascPochhammer ℂ n).eval α / (n.factorial : ℂ) := rfl

/-- Base evaluation `[α; 0] = 1`. -/
@[simp] theorem uniformBinom_zero (α : ℂ) : uniformBinom α 0 = 1 := by simp [uniformBinom_def]

/-- Linear evaluation `[α; 1] = α`. -/
@[simp] theorem uniformBinom_one (α : ℂ) : uniformBinom α 1 = α := by simp [uniformBinom_def]

/-- Recurrence `[α; n + 1] = [α; n] * (α + n) / (n + 1)`. -/
theorem uniformBinom_succ (α : ℂ) (n : ℕ) :
    uniformBinom α (n + 1) = uniformBinom α n * (α + n) / ((n + 1 : ℕ) : ℂ) := by
  rw [uniformBinom_def, uniformBinom_def, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul]; push_cast
  have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [h1, h2]

/-- Cheng's uniform `α`-th order fractional sum `∇_a^{-α} f(x)` (`\ref{def5}`). -/
noncomputable def uniformFracSum (f : ℂ → ℂ) (α a x : ℂ) : ℂ :=
  rangeInt (fun k ↦ uniformBinom α (gridStep k x) * f k) a x

/-- Defining formula for `uniformFracSum`. -/
theorem uniformFracSum_def (f : ℂ → ℂ) (α a x : ℂ) :
    uniformFracSum f α a x = rangeInt (fun k ↦ uniformBinom α (gridStep k x) * f k) a x := rfl

/-- Finite-sum expansion of `uniformFracSum` at `x = a + n`. -/
theorem uniformFracSum_add_nat (f : ℂ → ℂ) (α a : ℂ) (n : ℕ) :
    uniformFracSum f α a (a + n) =
      ∑ k ∈ Finset.range (n + 1), uniformBinom α (n - k) * f (a + k) := by
  rw [uniformFracSum_def, rangeInt_add_nat]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [gridStep_eq_of_eq (by rw [Nat.cast_sub hkn]; ring)]

/-- Equivalence of Gray–Zhang and Cheng uniform fractional sums away from poles of `Γ(α)`. -/
theorem grayZhangSum_eq_uniformFracSum (f : ℂ → ℂ) {α : ℂ}
    (hα : ∀ m : ℕ, α ≠ -(m : ℂ)) (a : ℂ) (n : ℕ) :
    grayZhangSum f α a (a + n) = uniformFracSum f α a (a + n) := by
  rw [grayZhangSum_add_nat, uniformFracSum_add_nat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos : ∀ m : ℕ, ((n - k + 1 : ℕ) : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Nat.cast_add, Nat.cast_one, Complex.neg_re, Complex.add_re, Complex.natCast_re,
      Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) (n - k), Nat.cast_nonneg (α := ℝ) m]
  rw [grayZhangPochhammer_eq_gamma_div hpos]
  have harg : ((n - k + 1 : ℕ) : ℂ) + (α - 1) = α + ((n - k : ℕ) : ℂ) := by push_cast; ring
  have hgam_nat : Complex.Gamma ((n - k + 1 : ℕ) : ℂ) = ((n - k).factorial : ℂ) := by
    push_cast; exact Complex.Gamma_nat_eq_factorial (n - k)
  have hgam_ne : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
  have hfac_ne : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  rw [harg, hgam_nat, uniformBinom_def, ← Complex.Gamma_add_nat_div_Gamma_eq (n := n - k) α hα]
  field_simp [hgam_ne, hfac_ne]

/-- Equivalence of Gray–Zhang and Cheng uniform fractional sums on `Re α > 0` (`\ref{def5}`). -/
theorem grayZhangSum_eq_uniformFracSum_of_re_pos (f : ℂ → ℂ) {α : ℂ}
    (hα : 0 < α.re) (a : ℂ) (n : ℕ) :
    grayZhangSum f α a (a + n) = uniformFracSum f α a (a + n) := by
  refine grayZhangSum_eq_uniformFracSum f (fun m hm ↦ ?_) a n
  have hre := congrArg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Iterated uniform backward difference `∇^n f(x)`. -/
noncomputable def iterBwdDiff (n : ℕ) (f : ℂ → ℂ) (x : ℂ) : ℂ := (bwdDiff)^[n] f x

/-- Zero-order iterated backward difference. -/
@[simp] theorem iterBwdDiff_zero (f : ℂ → ℂ) (x : ℂ) : iterBwdDiff 0 f x = f x := rfl

/-- First-order iterated backward difference. -/
theorem iterBwdDiff_one (f : ℂ → ℂ) (x : ℂ) : iterBwdDiff 1 f x = bwdDiff f x := rfl

/-- Left step recurrence `∇^{n+1} f(x) = ∇(∇^n f)(x)`. -/
theorem iterBwdDiff_succ (n : ℕ) (f : ℂ → ℂ) (x : ℂ) :
    iterBwdDiff (n + 1) f x = bwdDiff (iterBwdDiff n f) x := by
  simp only [iterBwdDiff, Function.iterate_succ_apply']; rfl

/-- Right step recurrence `∇^{n+1} f(x) = ∇^n(∇ f)(x)`. -/
theorem iterBwdDiff_succ_right (n : ℕ) (f : ℂ → ℂ) (x : ℂ) :
    iterBwdDiff (n + 1) f x = iterBwdDiff n (bwdDiff f) x := by
  simp only [iterBwdDiff, Function.iterate_succ_apply]

/-- Uniform Riemann–Liouville fractional difference `∇_a^α f(x)` (`\ref{def6}`). -/
noncomputable def uniformRLDiff (f : ℂ → ℂ) (α a x : ℂ) : ℂ :=
  let n : ℕ := Nat.floor α.re + 1
  iterBwdDiff n (fun t ↦ uniformFracSum f ((n : ℂ) - α) a t) x

/-- Uniform Caputo fractional difference `{}^C∇_a^α f(x)` (`\ref{def6}`). -/
noncomputable def uniformCaputoDiff (f : ℂ → ℂ) (α a x : ℂ) : ℂ :=
  let n : ℕ := Nat.floor α.re + 1
  uniformFracSum (iterBwdDiff n f) ((n : ℂ) - α) a x

/-- Defining formula for `uniformRLDiff`. -/
theorem uniformRLDiff_def (f : ℂ → ℂ) (α a x : ℂ) :
    uniformRLDiff f α a x = iterBwdDiff (Nat.floor α.re + 1)
      (fun t ↦ uniformFracSum f (((Nat.floor α.re + 1 : ℕ) : ℂ) - α) a t) x := rfl

/-- Defining formula for `uniformCaputoDiff`. -/
theorem uniformCaputoDiff_def (f : ℂ → ℂ) (α a x : ℂ) :
    uniformCaputoDiff f α a x = uniformFracSum (iterBwdDiff (Nat.floor α.re + 1) f)
      (((Nat.floor α.re + 1 : ℕ) : ℂ) - α) a x := rfl

/-- Integer ceiling bounds `n - 1 ≤ Re α < n` for `n = ⌊Re α⌋ + 1` when `Re α ≥ 0`. -/
theorem uniformOrder_bounds {α : ℂ} (hα : 0 ≤ α.re) :
    ((Nat.floor α.re + 1 : ℕ) : ℝ) - 1 ≤ α.re ∧ α.re < ((Nat.floor α.re + 1 : ℕ) : ℝ) := by
  push_cast; exact ⟨by linarith [Nat.floor_le hα], Nat.lt_floor_add_one α.re⟩

/-- Positivity `0 < Re(n - α)` for `n = ⌊Re α⌋ + 1` when `Re α ≥ 0`. -/
theorem uniformOrder_sub_re_pos {α : ℂ} (hα : 0 ≤ α.re) :
    0 < (((Nat.floor α.re + 1 : ℕ) : ℂ) - α).re := by
  have h := (uniformOrder_bounds hα).2; simp only [Complex.sub_re, Complex.natCast_re]; linarith

end UniformFractional

/-! ## Nikiforov–Uvarov–Suslov iterated lattice difference formulas -/

section NUSDifferences

/-- Repaired Nikiforov–Uvarov–Suslov product formula for `∇_γ^n f(s)` (`\ref{def7}`). -/
noncomputable def nusIterNablaDiff (L : NonuniformLattice) (γ : ℂ) :
    ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f, s => f s
  | n@(_ + 1), f, s => ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ k * latticeFactorial L n / (latticeFactorial L k * latticeFactorial L (n - k))) *
        (bwdDiff (L.shift (γ + n)) (s - k) /
          ∏ l ∈ Finset.range (n + 1), bwdDiff L.eval (s + (γ + n - k - l : ℂ) / 2)) *
        f (s - k)

/-- Repaired Nikiforov–Uvarov–Suslov Gamma-ratio formula for `∇_γ^n f(s)` (`\ref{def8}`),
including `((latticeScale L) ^ (n + 1))⁻¹` and `latticeAsym L`. -/
noncomputable def nusIterNablaDiffGamma (L : NonuniformLattice) (γ : ℂ) :
    ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f, s => f s
  | n@(_ + 1), f, s => ((latticeScale L) ^ (n + 1))⁻¹ * ∑ k ∈ Finset.range (n + 1),
      (latticePochhammer L (-n) k / latticeFactorial L k) *
        (latticeGamma L (2 * s + γ - 1 - k + latticeAsym L) /
          latticeGamma L (2 * s + γ + n - k + latticeAsym L)) *
        f (s - k) * bwdDiff (L.shift (γ + n)) (s - k)

/-- Zero-order evaluation of `nusIterNablaDiff`. -/
@[simp] theorem nusIterNablaDiff_zero (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (s : ℂ) :
    nusIterNablaDiff L γ 0 f s = f s := rfl

/-- Zero-order evaluation of `nusIterNablaDiffGamma`. -/
@[simp] theorem nusIterNablaDiffGamma_zero (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ)
    (s : ℂ) : nusIterNablaDiffGamma L γ 0 f s = f s := rfl

/-- Successor-order evaluation of `nusIterNablaDiffGamma`. -/
theorem nusIterNablaDiffGamma_succ (L : NonuniformLattice) (γ : ℂ) (m : ℕ) (f : ℂ → ℂ)
    (s : ℂ) : nusIterNablaDiffGamma L γ (m + 1) f s =
      ((latticeScale L) ^ (m + 2))⁻¹ * ∑ k ∈ Finset.range (m + 2),
        (latticePochhammer L (-((m + 1 : ℕ) : ℂ)) k / latticeFactorial L k) *
          (latticeGamma L (2 * s + γ - 1 - k + latticeAsym L) /
            latticeGamma L (2 * s + γ + ((m + 1 : ℕ) : ℂ) - k + latticeAsym L)) *
          f (s - k) * bwdDiff (L.shift (γ + ((m + 1 : ℕ) : ℂ))) (s - k) := rfl

/-- General complex symmetric lattice Pascal identity:
`[B - C]_L [A - C]_L + [C]_L [A + B - C]_L = [B]_L [A]_L`. -/
theorem latticeNum_pascal (L : NonuniformLattice) (A B C : ℂ) :
    latticeNum L (B - C) * latticeNum L (A - C) +
        latticeNum L C * latticeNum L (A + B - C) = latticeNum L B * latticeNum L A := by
  cases L with
  | quadratic _ _ _ _ => simp only [latticeNum_quadratic]; ring
  | qQuadratic q hq0 hq1 _ _ _ _ _ =>
    simp only [latticeNum_qQuadratic, symQNum_def]
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have hD := symQNum_denom_ne_zero hq0 hq1.ne
    have hnz : ∀ w : ℂ, (q : ℂ) ^ w ≠ 0 := fun _ ↦
      Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)
    have hneg : ∀ x : ℂ, (q : ℂ) ^ (-x / 2) = ((q : ℂ) ^ (x / 2))⁻¹ := fun x ↦ by
      rw [← Complex.cpow_neg]; congr 1; ring
    have hsub : ∀ x y : ℂ, (q : ℂ) ^ ((x - y) / 2) =
        (q : ℂ) ^ (x / 2) * ((q : ℂ) ^ (y / 2))⁻¹ := fun x y ↦ by
      rw [show (x - y) / 2 = x / 2 + -(y / 2) by ring, Complex.cpow_add _ _ hq_ne,
        Complex.cpow_neg]
    have hnsub : ∀ x y : ℂ, (q : ℂ) ^ (-(x - y) / 2) =
        ((q : ℂ) ^ (x / 2))⁻¹ * (q : ℂ) ^ (y / 2) := fun x y ↦ by
      rw [show -(x - y) / 2 = -(x / 2) + y / 2 by ring, Complex.cpow_add _ _ hq_ne,
        Complex.cpow_neg]
    have hab : (q : ℂ) ^ ((A + B) / 2) = (q : ℂ) ^ (A / 2) * (q : ℂ) ^ (B / 2) := by
      rw [show (A + B) / 2 = A / 2 + B / 2 by ring, Complex.cpow_add _ _ hq_ne]
    rw [hsub B C, hnsub B C, hsub A C, hnsub A C, hsub (A + B) C, hnsub (A + B) C,
      hneg A, hneg B, hneg C, hab]
    field_simp [hD, hnz (A / 2), hnz (B / 2), hnz (C / 2)]
    ring

/-- Symmetric lattice `q`-Pascal identity:
`[n + 1 - k]_L [A - k]_L + [k]_L [A + n + 1 - k]_L = [n + 1]_L [A]_L`. -/
theorem latticeNum_qPascal (L : NonuniformLattice) (A : ℂ) (n k : ℕ) :
    latticeNum L (n + 1 - k) * latticeNum L (A - k) +
        latticeNum L k * latticeNum L (A + n + 1 - k) = latticeNum L (n + 1) * latticeNum L A := by
  simpa [add_assoc] using latticeNum_pascal L A ((n : ℂ) + 1) (k : ℂ)

private noncomputable def nusProd (L : NonuniformLattice) (A : ℂ) (n k : ℕ) : ℂ :=
  ∏ l ∈ Finset.range (n + 1), latticeNum L (A + (n : ℂ) - (k : ℂ) - (l : ℂ))

private noncomputable def nusTerm (L : NonuniformLattice) (γ : ℂ) (n : ℕ) (f : ℂ → ℂ)
    (s : ℂ) (k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ k * latticeFactorial L n / (latticeFactorial L k * latticeFactorial L (n - k))) *
    (bwdDiff (L.shift (γ + n)) (s - k) /
      ∏ l ∈ Finset.range (n + 1), bwdDiff L.eval (s + (γ + n - k - l : ℂ) / 2)) *
    f (s - k)

private lemma prod_bwdDiff_eval_eq (L : NonuniformLattice) (γ : ℂ) (n k : ℕ) (s : ℂ) :
    (∏ l ∈ Finset.range (n + 1), bwdDiff L.eval (s + (γ + n - k - l : ℂ) / 2)) =
      (latticeScale L) ^ (n + 1) * nusProd L (2 * s + γ - 1 + latticeAsym L) n k := by
  have h0 : L.eval = L.shift 0 := funext fun t ↦ (L.shift_zero t).symm
  have hfac : ∀ l ∈ Finset.range (n + 1),
      bwdDiff L.eval (s + (γ + n - k - l : ℂ) / 2) = latticeScale L *
        latticeNum L (2 * s + γ - 1 + latticeAsym L + (n : ℂ) - (k : ℂ) - (l : ℂ)) := by
    intro l _; rw [h0, bwdDiff_shift_eq_latticeScale_mul, add_zero]; congr 2; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, nusProd]

private lemma nusTerm_eq (L : NonuniformLattice) (γ : ℂ) (n k : ℕ) (f : ℂ → ℂ) (s : ℂ) :
    nusTerm L γ n f s k =
      ((-1 : ℂ) ^ k * latticeFactorial L n /
          (latticeFactorial L k * latticeFactorial L (n - k))) *
        (latticeNum L (2 * s + γ - 1 + latticeAsym L + n - 2 * k) /
          ((latticeScale L) ^ n * nusProd L (2 * s + γ - 1 + latticeAsym L) n k)) *
        f (s - k) := by
  have harg : 2 * (s - (k : ℂ)) + (γ + (n : ℂ)) - 1 + latticeAsym L =
      2 * s + γ - 1 + latticeAsym L + n - 2 * k := by ring
  rw [nusTerm, bwdDiff_shift_eq_latticeScale_mul, prod_bwdDiff_eval_eq, pow_succ',
    mul_assoc (latticeScale L), mul_div_mul_left _ _ (latticeScale_ne_zero L), harg]

private lemma nusIterNablaDiff_eq_sum_nusTerm (L : NonuniformLattice) (γ : ℂ) (n : ℕ)
    (f : ℂ → ℂ) (s : ℂ)
    (hstep : ∀ k ≤ n, ∀ l ≤ n, latticeNum L (2 * s + γ + n - 1 - k - l + latticeAsym L) ≠ 0) :
    nusIterNablaDiff L γ n f s = ∑ k ∈ Finset.range (n + 1), nusTerm L γ n f s k := by
  cases n with
  | zero =>
    have h0 : latticeNum L (2 * s + γ - 1 + latticeAsym L) ≠ 0 := by
      have h := hstep 0 le_rfl 0 le_rfl
      rwa [Nat.cast_zero, add_zero, sub_zero, sub_zero] at h
    rw [nusIterNablaDiff_zero, Finset.range_one, Finset.sum_singleton, nusTerm_eq, nusProd,
      Finset.range_one, Finset.prod_singleton]
    simp only [Nat.cast_zero, pow_zero, sub_zero, mul_zero, add_zero, Nat.sub_self,
      latticeFactorial_zero, mul_one, one_mul]
    rw [div_one, div_self h0, mul_one, one_mul]
  | succ m => rfl

private lemma nusProd_ne_zero {L : NonuniformLattice} {A : ℂ} {n j : ℕ}
    (hstep : ∀ k ≤ n, ∀ l ≤ n, latticeNum L (A + n - k - l) ≠ 0) (hj : j ≤ n) :
    nusProd L A n j ≠ 0 := by
  rw [nusProd]
  exact Finset.prod_ne_zero_iff.mpr fun l hl ↦
    hstep j hj l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))

private lemma nusProd_succ_split_last (L : NonuniformLattice) (A : ℂ) (n k : ℕ) :
    nusProd L A (n + 1) k = nusProd L (A + 1) n k * latticeNum L (A - (k : ℂ)) := by
  rw [nusProd, nusProd, Finset.prod_range_succ]
  congr 1
  · exact Finset.prod_congr rfl fun l _ ↦ by congr 1; push_cast; ring
  · congr 1; push_cast; ring

private lemma nusProd_succ_split_first (L : NonuniformLattice) (A : ℂ) (n k : ℕ) :
    nusProd L A (n + 1) (k + 1) =
      latticeNum L (A + n + 1 - ((k + 1 : ℕ) : ℂ)) * nusProd L (A - 1) n k := by
  rw [nusProd, nusProd, Finset.prod_range_succ', mul_comm]
  congr 1
  · congr 1; push_cast; ring
  · exact Finset.prod_congr rfl fun l _ ↦ by congr 1; push_cast; ring

private lemma nusTerm_ind_step (L : NonuniformLattice) (γ : ℂ) (n : ℕ) (f : ℂ → ℂ) (s : ℂ)
    (hstep : ∀ k ≤ n + 1, ∀ l ≤ n + 1,
      latticeNum L (2 * s + γ + (n + 1 : ℕ) - 1 - k - l + latticeAsym L) ≠ 0) :
    nusTerm L (γ + 1) n f s 0 / bwdDiff (L.shift γ) s = nusTerm L γ (n + 1) f s 0 ∧
      (-(nusTerm L (γ + 1) n f (s - 1) n) / bwdDiff (L.shift γ) s =
        nusTerm L γ (n + 1) f s (n + 1)) ∧
      ∀ k < n, (nusTerm L (γ + 1) n f s (k + 1) - nusTerm L (γ + 1) n f (s - 1) k) /
        bwdDiff (L.shift γ) s = nusTerm L γ (n + 1) f s (k + 1) := by
  let A : ℂ := 2 * s + γ - 1 + latticeAsym L
  have hA_def : 2 * s + γ - 1 + latticeAsym L = A := rfl
  have hStepA : ∀ a ≤ n + 1, ∀ b ≤ n + 1,
      latticeNum L (A + ((n + 1 : ℕ) : ℂ) - a - b) ≠ 0 := fun a ha b hb ↦ by
    have h := hstep a ha b hb
    rwa [show 2 * s + γ + ((n + 1 : ℕ) : ℂ) - 1 - a - b + latticeAsym L =
      A + ((n + 1 : ℕ) : ℂ) - a - b by dsimp [A]; ring] at h
  have hA : latticeNum L A ≠ 0 := by
    have h := hStepA (n + 1) le_rfl 0 (Nat.zero_le _)
    rwa [Nat.cast_zero, sub_zero, add_sub_cancel_right] at h
  have hA_u : 2 * s + (γ + 1) - 1 + latticeAsym L = A + 1 := by dsimp [A]; ring
  have hA_v : 2 * (s - 1) + (γ + 1) - 1 + latticeAsym L = A - 1 := by dsimp [A]; ring
  have hsc : (latticeScale L) ^ n ≠ 0 := pow_ne_zero n (latticeScale_ne_zero L)
  have hf1 : latticeFactorial L n ≠ 0 := latticeFactorial_ne_zero L n
  have hf2 : latticeFactorial L (n + 1) ≠ 0 := latticeFactorial_ne_zero L (n + 1)
  refine ⟨?_, ?_, ?_⟩
  · have hP0 := nusProd_ne_zero hStepA (Nat.zero_le (n + 1))
    rw [nusTerm_eq, nusTerm_eq, bwdDiff_shift_eq_latticeScale_mul, hA_u, hA_def,
      nusProd_succ_split_last, pow_succ' (latticeScale L)]
    have hPu : nusProd L (A + 1) n 0 ≠ 0 := fun hz ↦
      hP0 (by rw [nusProd_succ_split_last, hz, zero_mul])
    simp only [Nat.cast_zero, pow_zero, sub_zero, Nat.sub_zero, latticeFactorial_zero, one_mul]
    rw [div_self hf1, div_self hf2, show A + 1 + (n : ℂ) - 2 * 0 =
      A + ((n + 1 : ℕ) : ℂ) - 2 * 0 by push_cast; ring]
    field_simp [latticeScale_ne_zero L, hsc, hA, hPu]
  · have hPn := nusProd_ne_zero hStepA le_rfl
    rw [nusTerm_eq, nusTerm_eq, bwdDiff_shift_eq_latticeScale_mul, hA_v, hA_def,
      nusProd_succ_split_first, show A + (n : ℂ) + 1 - ((n + 1 : ℕ) : ℂ) = A by
        push_cast; ring, pow_succ' (latticeScale L)]
    have hPv : nusProd L (A - 1) n n ≠ 0 := fun hz ↦
      hPn (by rw [nusProd_succ_split_first, hz, mul_zero])
    simp only [Nat.sub_self, latticeFactorial_zero, mul_one]
    rw [mul_div_cancel_right₀ _ hf1, mul_div_cancel_right₀ _ hf2,
      show A - 1 + (n : ℂ) - 2 * (n : ℂ) =
        A + ((n + 1 : ℕ) : ℂ) - 2 * ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      show s - 1 - (n : ℂ) = s - ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      show (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) by rw [pow_succ']; ring]
    field_simp [latticeScale_ne_zero L, hsc, hA, hPv]
  · intro k hk
    have hPw_ne := nusProd_ne_zero hStepA (by omega : k + 1 ≤ n + 1)
    have hP_lo : latticeNum L (A - ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
      have h := hStepA (k + 1) (by omega) (n + 1) le_rfl
      rwa [show A + ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ) - ((n + 1 : ℕ) : ℂ) =
        A - ((k + 1 : ℕ) : ℂ) by ring] at h
    have hP_hi : latticeNum L (A + n + 1 - ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
      have h := hStepA (k + 1) (by omega) 0 (Nat.zero_le _)
      rwa [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, ← add_assoc] at h
    have hPu' : nusProd L (A + 1) n (k + 1) =
        nusProd L A (n + 1) (k + 1) / latticeNum L (A - ((k + 1 : ℕ) : ℂ)) := by
      rw [nusProd_succ_split_last, mul_div_cancel_right₀ _ hP_lo]
    have hPv' : nusProd L (A - 1) n k =
        nusProd L A (n + 1) (k + 1) / latticeNum L (A + n + 1 - ((k + 1 : ℕ) : ℂ)) := by
      rw [nusProd_succ_split_first, mul_div_cancel_left₀ _ hP_hi]
    rw [nusTerm_eq, nusTerm_eq, nusTerm_eq, bwdDiff_shift_eq_latticeScale_mul, hA_u, hA_v,
      hA_def, hPu', hPv', show A + 1 + (n : ℂ) - 2 * ((k + 1 : ℕ) : ℂ) =
      A + ((n + 1 : ℕ) : ℂ) - 2 * ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      show A - 1 + (n : ℂ) - 2 * (k : ℂ) =
      A + ((n + 1 : ℕ) : ℂ) - 2 * ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      show s - 1 - (k : ℂ) = s - ((k + 1 : ℕ) : ℂ) by push_cast; ring]
    have hcast_nk : ((n + 1 - (k + 1) : ℕ) : ℂ) = (n : ℂ) + 1 - ((k + 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hfac_nk : latticeFactorial L (n - k) =
        latticeFactorial L (n - (k + 1)) * latticeNum L ((n : ℂ) + 1 - ((k + 1 : ℕ) : ℂ)) := by
      rw [← hcast_nk, show n - k = (n - (k + 1)) + 1 by omega, latticeFactorial_succ,
        show n + 1 - (k + 1) = n - (k + 1) + 1 by omega]
    have hpas := latticeNum_qPascal L A n (k + 1)
    rw [show latticeNum L ((n : ℂ) + 1) = latticeNum L ((n + 1 : ℕ) : ℂ) by push_cast; rfl]
      at hpas
    have hfnk := latticeFactorial_ne_zero L (n - (k + 1))
    have hfk := latticeFactorial_ne_zero L k
    have hnk_num : latticeNum L ((n : ℂ) + 1 - ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
      rw [← hcast_nk, show n + 1 - (k + 1) = n - (k + 1) + 1 by omega]
      exact latticeNum_natCast_succ_ne_zero L _
    have hk_num := latticeNum_natCast_succ_ne_zero L k
    rw [latticeFactorial_succ L n, latticeFactorial_succ L k, pow_succ' (latticeScale L) n,
      show n + 1 - (k + 1) = n - k by omega, hfac_nk,
      show (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) by rw [pow_succ']; ring]
    field_simp [latticeScale_ne_zero L, hsc, hA, hPw_ne, hP_lo, hP_hi, hfnk, hfk,
      hnk_num, hk_num]
    linear_combination -latticeNum L (A + ((n + 1 : ℕ) : ℂ) - 2 * ((k + 1 : ℕ) : ℂ)) *
      f (s - ((k + 1 : ℕ) : ℂ)) * hpas

/-- Exact equivalence between iterated backward lattice difference `L.iterNablaDiff γ n f s`
and the repaired Nikiforov–Uvarov–Suslov product formula `nusIterNablaDiff` (`\ref{def7}`),
requiring only nonvanishing of all lattice denominator steps. -/
theorem iterNablaDiff_eq_nusIterNablaDiff (L : NonuniformLattice) (γ : ℂ) (n : ℕ)
    (f : ℂ → ℂ) (s : ℂ)
    (hstep : ∀ k ≤ n, ∀ l ≤ n, latticeNum L (2 * s + γ + n - 1 - k - l + latticeAsym L) ≠ 0) :
    L.iterNablaDiff γ n f s = nusIterNablaDiff L γ n f s := by
  induction n generalizing γ s with
  | zero => rfl
  | succ n ih =>
    have h1 : ∀ k ≤ n, ∀ l ≤ n,
        latticeNum L (2 * s + (γ + 1) + n - 1 - k - l + latticeAsym L) ≠ 0 := fun k hk l hl ↦ by
      have h := hstep k (by omega) l (by omega)
      rwa [show 2 * s + γ + ((n + 1 : ℕ) : ℂ) - 1 - k - l + latticeAsym L =
        2 * s + (γ + 1) + (n : ℂ) - 1 - k - l + latticeAsym L by push_cast; ring] at h
    have h2 : ∀ k ≤ n, ∀ l ≤ n,
        latticeNum L (2 * (s - 1) + (γ + 1) + n - 1 - k - l + latticeAsym L) ≠ 0 :=
      fun k hk l hl ↦ by
        have h := hstep (k + 1) (by omega) (l + 1) (by omega)
        rwa [show 2 * s + γ + ((n + 1 : ℕ) : ℂ) - 1 - ((k + 1 : ℕ) : ℂ) -
            ((l + 1 : ℕ) : ℂ) + latticeAsym L =
          2 * (s - 1) + (γ + 1) + (n : ℕ) - 1 - k - l + latticeAsym L by
          push_cast; ring] at h
    rw [NonuniformLattice.iterNablaDiff_succ_left, NonuniformLattice.nablaDiff_def, bwdDiff_def,
      ih (γ + 1) s h1, ih (γ + 1) (s - 1) h2,
      nusIterNablaDiff_eq_sum_nusTerm L (γ + 1) n f s h1,
      nusIterNablaDiff_eq_sum_nusTerm L (γ + 1) n f (s - 1) h2,
      nusIterNablaDiff_eq_sum_nusTerm L γ (n + 1) f s hstep,
      Finset.sum_range_succ' (nusTerm L (γ + 1) n f s) n,
      Finset.sum_range_succ (nusTerm L (γ + 1) n f (s - 1)) n]
    have hsplit : (∑ k ∈ Finset.range (n + 2), nusTerm L γ (n + 1) f s k) =
        nusTerm L γ (n + 1) f s 0 + (∑ k ∈ Finset.range n, nusTerm L γ (n + 1) f s (k + 1)) +
          nusTerm L γ (n + 1) f s (n + 1) := by
      rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]; ring
    have hcomb : ((∑ k ∈ Finset.range n, nusTerm L (γ + 1) n f s (k + 1)) +
          nusTerm L (γ + 1) n f s 0) - ((∑ k ∈ Finset.range n,
          nusTerm L (γ + 1) n f (s - 1) k) + nusTerm L (γ + 1) n f (s - 1) n) =
        nusTerm L (γ + 1) n f s 0 + (∑ k ∈ Finset.range n,
          (nusTerm L (γ + 1) n f s (k + 1) - nusTerm L (γ + 1) n f (s - 1) k)) +
          (-nusTerm L (γ + 1) n f (s - 1) n) := by
      rw [Finset.sum_sub_distrib]; ring
    obtain ⟨hl, hr, hint⟩ := nusTerm_ind_step L γ n f s hstep
    rw [hsplit, hcomb, add_div, add_div, Finset.sum_div, hl, hr]
    congr 2; exact Finset.sum_congr rfl fun k hk ↦ hint k (Finset.mem_range.mp hk)

private lemma latticePochhammer_neg_nat_div_factorial (L : NonuniformLattice)
    {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℂ) ^ k * latticeFactorial L n / (latticeFactorial L k * latticeFactorial L (n - k)) =
      latticePochhammer L (-n) k / latticeFactorial L k := by
  have h1 : latticeFactorial L n =
      latticeFactorial L (n - k) * latticePochhammer L (n + 1 - k) k := by
    rw [latticeFactorial_def, latticeFactorial_def]
    conv_lhs => rw [show n = (n - k) + k by omega]
    rw [latticePochhammer_add]; congr 2; rw [Nat.cast_sub hk]; ring
  have h2 : latticePochhammer L (n + 1 - k) k = (-1 : ℂ) ^ k * latticePochhammer L (-n) k := by
    simpa using latticePochhammer_add_one_sub L (n : ℂ) k
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow]
  have hnum : (-1 : ℂ) ^ k * latticeFactorial L n =
      latticeFactorial L (n - k) * latticePochhammer L (-n) k := by
    rw [h1, h2]
    calc (-1 : ℂ) ^ k * (latticeFactorial L (n - k) * ((-1 : ℂ) ^ k *
          latticePochhammer L (-n) k)) = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
            latticeFactorial L (n - k) * latticePochhammer L (-n) k := by ring
      _ = latticeFactorial L (n - k) * latticePochhammer L (-n) k := by rw [hsq, one_mul]
  rw [hnum, mul_comm (latticeFactorial L k),
    mul_div_mul_left _ _ (latticeFactorial_ne_zero L (n - k))]

/-- Equivalence between `nusIterNablaDiff` and `nusIterNablaDiffGamma` (`\ref{def8}`) away
from Gamma poles `latticeNonPole L (2 * s + γ - 1 - n + latticeAsym L)`. -/
theorem nusIterNablaDiff_eq_nusIterNablaDiffGamma (L : NonuniformLattice) (γ : ℂ)
    (n : ℕ) (f : ℂ → ℂ) (s : ℂ)
    (hnp : latticeNonPole L (2 * s + γ - 1 - n + latticeAsym L)) :
    nusIterNablaDiff L γ n f s = nusIterNablaDiffGamma L γ n f s := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [nusIterNablaDiff, nusIterNablaDiffGamma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set z0 : ℂ := 2 * s + γ - 1 - ((m + 1 : ℕ) : ℂ) + latticeAsym L
    set w : ℂ := 2 * s + γ - 1 - k + latticeAsym L
    have hw_eq : w = z0 + ((m + 1 - k : ℕ) : ℂ) := by
      rw [Nat.cast_sub hk']; dsimp [z0, w]; ring
    have hnp_w : latticeNonPole L w := hw_eq ▸ hnp.shift_nat (m + 1 - k)
    have hgam_eq : latticeGamma L (2 * s + γ + ((m + 1 : ℕ) : ℂ) - k + latticeAsym L) =
        latticePochhammer L w (m + 2) * latticeGamma L w := by
      have h := latticeGamma_add_nat (L := L) (s := w) (m + 2) fun j _ ↦ hnp_w j
      rwa [show w + ((m + 2 : ℕ) : ℂ) =
        2 * s + γ + ((m + 1 : ℕ) : ℂ) - k + latticeAsym L by
        dsimp [w]; push_cast; ring] at h
    have hpoch_prod : latticePochhammer L w (m + 2) =
        nusProd L (2 * s + γ - 1 + latticeAsym L) (m + 1) k := by
      rw [latticePochhammer_eq_prod, nusProd, ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hl' : l ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      congr 1; rw [show m + 2 - 1 - l = m + 1 - l by omega, Nat.cast_sub hl']
      dsimp [w]; push_cast; ring
    have hgam_ne : latticeGamma L w ≠ 0 := latticeGamma_ne_zero hnp_w
    have hpoch_ne : latticePochhammer L w (m + 2) ≠ 0 :=
      latticePochhammer_ne_zero fun j _ ↦ hnp_w j
    rw [prod_bwdDiff_eval_eq, latticePochhammer_neg_nat_div_factorial L hk', hgam_eq, hpoch_prod]
    rw [hpoch_prod] at hpoch_ne
    field_simp [pow_ne_zero (m + 2) (latticeScale_ne_zero L), hgam_ne, hpoch_ne]

/-- Equivalence between `L.iterNablaDiff γ n f s` and `nusIterNablaDiffGamma` (`\ref{def8}`)
away from Gamma poles `latticeNonPole L (2 * s + γ - 1 - n + latticeAsym L)`. -/
theorem iterNablaDiff_eq_nusIterNablaDiffGamma (L : NonuniformLattice) (γ : ℂ)
    (n : ℕ) (f : ℂ → ℂ) (s : ℂ)
    (hnp : latticeNonPole L (2 * s + γ - 1 - n + latticeAsym L)) :
    L.iterNablaDiff γ n f s = nusIterNablaDiffGamma L γ n f s := by
  refine (iterNablaDiff_eq_nusIterNablaDiff L γ n f s fun k hk l hl ↦ ?_).trans
    (nusIterNablaDiff_eq_nusIterNablaDiffGamma L γ n f s hnp)
  have h2 : k + l ≤ 2 * n := by omega
  have h := hnp (2 * n - k - l)
  rwa [show 2 * s + γ - 1 - (n : ℂ) + latticeAsym L + ((2 * n - k - l : ℕ) : ℂ) =
      2 * s + γ + (n : ℂ) - 1 - (k : ℂ) - (l : ℂ) + latticeAsym L by
    rw [Nat.sub_sub, Nat.cast_sub h2]; push_cast; ring] at h

/-- Specialization of `iterNablaDiff_eq_nusIterNablaDiff` at `γ = 1` (`\ref{def7}`). -/
theorem nusIterNablaDiff_one_eq (L : NonuniformLattice) (n : ℕ) (f : ℂ → ℂ) (s : ℂ)
    (hstep : ∀ k ≤ n, ∀ l ≤ n, latticeNum L (2 * s + n - k - l + latticeAsym L) ≠ 0) :
    L.iterNablaDiff 1 n f s = nusIterNablaDiff L 1 n f s := by
  refine iterNablaDiff_eq_nusIterNablaDiff L 1 n f s fun k hk l hl ↦ ?_
  have h := hstep k hk l hl
  rwa [show 2 * s + 1 + (n : ℂ) - 1 - (k : ℂ) - (l : ℂ) + latticeAsym L =
    2 * s + (n : ℂ) - (k : ℂ) - (l : ℂ) + latticeAsym L by ring]

/-- Specialization of `iterNablaDiff_eq_nusIterNablaDiffGamma` at `γ = 1` (`\ref{def8}`). -/
theorem nusIterNablaDiffGamma_one_eq (L : NonuniformLattice) (n : ℕ) (f : ℂ → ℂ)
    (s : ℂ) (hnp : latticeNonPole L (2 * s - n + latticeAsym L)) :
    L.iterNablaDiff 1 n f s = nusIterNablaDiffGamma L 1 n f s := by
  refine iterNablaDiff_eq_nusIterNablaDiffGamma L 1 n f s ?_
  rwa [show 2 * s + 1 - 1 - (n : ℂ) + latticeAsym L =
    2 * s - (n : ℂ) + latticeAsym L by ring]

end NUSDifferences

/-! ## Non-vacuity and concrete lattice witnesses -/

section Witnesses

/-- Concrete equivalence witness for Gray–Zhang and Cheng uniform fractional sums (`α = 1 / 2`). -/
theorem grayZhangSum_uniform_witness (f : ℂ → ℂ) :
    grayZhangSum f (1 / 2) 0 (0 + (2 : ℕ)) = uniformFracSum f (1 / 2) 0 (0 + (2 : ℕ)) :=
  grayZhangSum_eq_uniformFracSum_of_re_pos f (by norm_num) 0 2

private lemma standardQuadratic_nonPole_five (n : ℕ) (hn : n ≤ 2) :
    latticeNonPole standardQuadratic (2 * (5 : ℂ) - n + latticeAsym standardQuadratic) := by
  refine latticeNonPole_of_re_pos standardQuadratic ?_
  rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.re_ofNat,
    Complex.im_ofNat, mul_zero, sub_zero, add_zero]
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  linarith

private lemma standardQQuadratic_nonPole_five {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (hn : n ≤ 2) :
    latticeNonPole (standardQQuadratic q hq0 hq1)
      (2 * (5 : ℂ) - n + latticeAsym (standardQQuadratic q hq0 hq1)) := by
  refine latticeNonPole_of_re_pos (standardQQuadratic q hq0 hq1) ?_
  have hasym : latticeAsym (standardQQuadratic q hq0 hq1) = 0 := by
    rw [standardQQuadratic_def, latticeAsym_qQuadratic, div_self (by norm_num),
      Complex.log_one, zero_div]
  rw [hasym]
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.re_ofNat,
    Complex.im_ofNat, mul_zero, sub_zero, add_zero]
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  linarith

/-- Concrete `n = 1` witness on `standardQuadratic` (`x(s) = s²`) for both NUS formulas. -/
theorem iterNablaDiff_standardQuadratic_one (f : ℂ → ℂ) :
    standardQuadratic.iterNablaDiff 1 1 f 5 = nusIterNablaDiff standardQuadratic 1 1 f 5 ∧
      standardQuadratic.iterNablaDiff 1 1 f 5 =
        nusIterNablaDiffGamma standardQuadratic 1 1 f 5 := by
  have hnp := standardQuadratic_nonPole_five 1 (by omega)
  exact ⟨(nusIterNablaDiffGamma_one_eq standardQuadratic 1 f 5 hnp).trans
    (nusIterNablaDiff_eq_nusIterNablaDiffGamma standardQuadratic 1 1 f 5
      (by rwa [show (2 : ℂ) * 5 + 1 - 1 - (1 : ℕ) + latticeAsym standardQuadratic =
        2 * 5 - (1 : ℕ) + latticeAsym standardQuadratic by ring])).symm,
    nusIterNablaDiffGamma_one_eq standardQuadratic 1 f 5 hnp⟩

/-- Concrete `n = 2` witness on `standardQuadratic` (`x(s) = s²`) for both NUS formulas. -/
theorem iterNablaDiff_standardQuadratic_two (f : ℂ → ℂ) :
    standardQuadratic.iterNablaDiff 1 2 f 5 = nusIterNablaDiff standardQuadratic 1 2 f 5 ∧
      standardQuadratic.iterNablaDiff 1 2 f 5 =
        nusIterNablaDiffGamma standardQuadratic 1 2 f 5 := by
  have hnp := standardQuadratic_nonPole_five 2 le_rfl
  exact ⟨(nusIterNablaDiffGamma_one_eq standardQuadratic 2 f 5 hnp).trans
    (nusIterNablaDiff_eq_nusIterNablaDiffGamma standardQuadratic 1 2 f 5
      (by rwa [show (2 : ℂ) * 5 + 1 - 1 - (2 : ℕ) + latticeAsym standardQuadratic =
        2 * 5 - (2 : ℕ) + latticeAsym standardQuadratic by ring])).symm,
    nusIterNablaDiffGamma_one_eq standardQuadratic 2 f 5 hnp⟩

/-- Concrete `n = 1` witness on `standardQQuadratic` (`q = 1/2`) for both NUS formulas. -/
theorem iterNablaDiff_standardQQuadratic_one (f : ℂ → ℂ) :
    let L := standardQQuadratic (1 / 2) (by norm_num) (by norm_num)
    L.iterNablaDiff 1 1 f 5 = nusIterNablaDiff L 1 1 f 5 ∧
      L.iterNablaDiff 1 1 f 5 = nusIterNablaDiffGamma L 1 1 f 5 := by
  intro L
  have hnp : latticeNonPole L (2 * 5 - (1 : ℕ) + latticeAsym L) :=
    standardQQuadratic_nonPole_five (q := 1 / 2) (by norm_num) (by norm_num) 1 (by omega)
  exact ⟨(nusIterNablaDiffGamma_one_eq L 1 f 5 hnp).trans
    (nusIterNablaDiff_eq_nusIterNablaDiffGamma L 1 1 f 5
      (by rwa [show (2 : ℂ) * 5 + 1 - 1 - (1 : ℕ) + latticeAsym L =
        2 * 5 - (1 : ℕ) + latticeAsym L by ring])).symm,
    nusIterNablaDiffGamma_one_eq L 1 f 5 hnp⟩

/-- Concrete `n = 2` witness on `standardQQuadratic` (`q = 1/2`) for both NUS formulas. -/
theorem iterNablaDiff_standardQQuadratic_two (f : ℂ → ℂ) :
    let L := standardQQuadratic (1 / 2) (by norm_num) (by norm_num)
    L.iterNablaDiff 1 2 f 5 = nusIterNablaDiff L 1 2 f 5 ∧
      L.iterNablaDiff 1 2 f 5 = nusIterNablaDiffGamma L 1 2 f 5 := by
  intro L
  have hnp : latticeNonPole L (2 * 5 - (2 : ℕ) + latticeAsym L) :=
    standardQQuadratic_nonPole_five (q := 1 / 2) (by norm_num) (by norm_num) 2 le_rfl
  exact ⟨(nusIterNablaDiffGamma_one_eq L 2 f 5 hnp).trans
    (nusIterNablaDiff_eq_nusIterNablaDiffGamma L 1 2 f 5
      (by rwa [show (2 : ℂ) * 5 + 1 - 1 - (2 : ℕ) + latticeAsym L =
        2 * 5 - (2 : ℕ) + latticeAsym L by ring])).symm,
    nusIterNablaDiffGamma_one_eq L 2 f 5 hnp⟩

end Witnesses

end Papers.arxiv_1910_05130
