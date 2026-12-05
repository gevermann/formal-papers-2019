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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-uniform Lattices, Difference Operators, and Discrete Integrals

Foundational non-uniform lattice infrastructure for Jinfa Cheng,
*On the Definitions of Fractional Sum and Difference on Non-uniform Lattices*
(`arXiv:1910.05130`).

## Main declarations

* `NonuniformLattice`, `NonuniformLattice.eval`, `NonuniformLattice.shift`, `latticeNum`:
  Quadratic (`c₁ s² + c₂ s + c₃` with `c₁ ≠ 0`) and `q`-quadratic
  (`c₁ q^s + c₂ q⁻ˢ + c₃` with `0 < q < 1`, `c₁, c₂ ≠ 0`) non-uniform lattices,
  canonical benchmarks (`standardQuadratic`, `standardQQuadratic`), shifted lattices
  `x_γ(s) = x(s + γ / 2)`, and symmetric lattice numbers `[μ]_q`.
* `lattice_condition1`, `lattice_condition2`:
  Verification of the two Nikiforov–Uvarov–Suslov lattice equations for all `NonuniformLattice`.
* `fwdDiff`, `bwdDiff`, `centDiff`, `NonuniformLattice.deltaDiff`, `NonuniformLattice.nablaDiff`,
  `NonuniformLattice.iterNablaDiff`, `NonuniformLattice.centralDiff`,
  `NonuniformLattice.iterCentralDiff`:
  Forward, backward, and central lattice difference operators, step formulas, nonvanishing
  characterizations, and product/quotient rules.
* `gridStep`, `rangeInt`, `nablaInt`, `centralInt`:
  Discrete nabla and central integrals, discrete fundamental theorems of calculus, and
  summation-by-parts identities.
* `latticeNum_shift_const`, `latticeNum_shift_id_euler`, `latticeNum_shift_id_cauchy`:
  Lattice-number shift identities used in the discrete Euler and Cauchy Beta formulas.

## Source correspondence

* `main.tex` (`arXiv:1910.05130v1`):
  - Definition 1 (`\label{def1}`, `\label{condition1}`, `\label{condition2}`):
    `NonuniformLattice`, `lattice_condition1`, `lattice_condition2`.
  - Proposition 2 (`\label{pro}`, `\label{Leibnz}`): `NonuniformLattice.deltaDiff_mul_left`,
    `NonuniformLattice.deltaDiff_mul_right`, `NonuniformLattice.deltaDiff_div_left`,
    `NonuniformLattice.deltaDiff_div_right`, `NonuniformLattice.nablaDiff_mul_left`,
    `NonuniformLattice.nablaDiff_mul_right`, `NonuniformLattice.nablaDiff_div_left`,
    `NonuniformLattice.nablaDiff_div_right`.
  - Section 2 Proposition 9 (`\label{integration}`): `nablaDiff_nablaInt`, `nablaInt_nablaDiff`.
  - Section 3 Lemmas 14–15 (`\label{lem12}`, `\label{lem13}`) & Section 7 Lemma 39
    (`\label{lem37}`): `latticeNum_shift_const`, `latticeNum_shift_id_euler`,
    `latticeNum_shift_id_cauchy`.
  - Section 5 Theorem 19 (`Sum by parts formula`): `nablaInt_sum_by_parts`.
  - Section 8 Definition 41 (`\label{def40}`): `NonuniformLattice.centralDiff`,
    `NonuniformLattice.iterCentralDiff`, `centralInt_sum_by_parts`.

## Formalization notes

None (in the lattice operators and summation-by-parts identities; note Definition 1 prints
`\widetilde{c}_1 \widetilde{c}_2 \ne 0` whereas the standard canonical quadratic lattice
`x(s) = s^2` has `c_2 = 0`, handled cleanly by requiring only `c_1 \ne 0`).
-/

@[expose] public section

namespace Papers.arxiv_1910_05130

/-! ## Non-uniform lattice specification and lattice numbers -/

/-- Specification of a non-uniform lattice in the sense of Nikiforov–Uvarov–Suslov:
either a non-degenerate quadratic lattice `c₁ s² + c₂ s + c₃` (`c₁ ≠ 0`) or a
`q`-quadratic lattice `c₁ q^s + c₂ q⁻ˢ + c₃` (`0 < q < 1`, `c₁, c₂ ≠ 0`). -/
inductive NonuniformLattice where
  /-- Quadratic lattice `x(s) = c₁ s² + c₂ s + c₃` with `c₁ ≠ 0`. -/
  | quadratic (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) : NonuniformLattice
  /-- `q`-quadratic lattice `x(s) = c₁ q^s + c₂ q⁻ˢ + c₃` with `0 < q < 1`, `c₁, c₂ ≠ 0`. -/
  | qQuadratic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (c₁ c₂ c₃ : ℂ)
      (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) : NonuniformLattice

/-- Canonical quadratic lattice `x(s) = s²`. -/
noncomputable def standardQuadratic : NonuniformLattice :=
  .quadratic 1 0 0 one_ne_zero

/-- Canonical `q`-quadratic lattice `x(s) = (q^s + q⁻ˢ) / 2` for `0 < q < 1`. -/
noncomputable def standardQQuadratic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : NonuniformLattice :=
  .qQuadratic q hq0 hq1 (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num)

noncomputable instance : Inhabited NonuniformLattice := ⟨standardQuadratic⟩

/-- Evaluate the lattice function `x(s)` at `s : ℂ`. -/
noncomputable def NonuniformLattice.eval (L : NonuniformLattice) (s : ℂ) : ℂ :=
  match L with
  | .quadratic c₁ c₂ c₃ _ => c₁ * s ^ 2 + c₂ * s + c₃
  | .qQuadratic q _ _ c₁ c₂ c₃ _ _ => c₁ * (q : ℂ) ^ s + c₂ * (q : ℂ) ^ (-s) + c₃

/-- Shifted lattice `x_γ(s) = x(s + γ / 2)`. -/
noncomputable def NonuniformLattice.shift (L : NonuniformLattice) (γ s : ℂ) : ℂ :=
  L.eval (s + γ / 2)

/-- Symmetric lattice number `[μ]_q`: equal to `μ` on quadratic lattices and
`(q^(μ/2) - q^(-μ/2)) / (q^(1/2) - q^(-1/2))` on `q`-quadratic lattices. -/
noncomputable def latticeNum (L : NonuniformLattice) (μ : ℂ) : ℂ :=
  match L with
  | .quadratic _ _ _ _ => μ
  | .qQuadratic q _ _ _ _ _ _ _ =>
      ((q : ℂ) ^ (μ / 2) - (q : ℂ) ^ (-μ / 2)) /
        ((q : ℂ) ^ ((1 : ℂ) / 2) - (q : ℂ) ^ (-((1 : ℂ) / 2)))

theorem standardQuadratic_def :
    standardQuadratic = .quadratic 1 0 0 one_ne_zero := rfl

theorem standardQQuadratic_def (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    standardQQuadratic q hq0 hq1 =
      .qQuadratic q hq0 hq1 (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) := rfl

@[simp]
theorem NonuniformLattice.eval_quadratic (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (s : ℂ) :
    (NonuniformLattice.quadratic c₁ c₂ c₃ hc₁).eval s = c₁ * s ^ 2 + c₂ * s + c₃ := rfl

@[simp]
theorem NonuniformLattice.eval_qQuadratic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (s : ℂ) :
    (NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂).eval s =
      c₁ * (q : ℂ) ^ s + c₂ * (q : ℂ) ^ (-s) + c₃ := rfl

theorem latticeNum_qQuadratic_def (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (μ : ℂ) :
    latticeNum (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) μ =
      ((q : ℂ) ^ (μ / 2) - (q : ℂ) ^ (-μ / 2)) /
        ((q : ℂ) ^ ((1 : ℂ) / 2) - (q : ℂ) ^ (-((1 : ℂ) / 2))) := rfl

@[simp]
theorem standardQuadratic_eval (s : ℂ) : standardQuadratic.eval s = s ^ 2 := by
  simp [standardQuadratic, NonuniformLattice.eval]

@[simp]
theorem standardQQuadratic_eval (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (s : ℂ) :
    (standardQQuadratic q hq0 hq1).eval s = ((q : ℂ) ^ s + (q : ℂ) ^ (-s)) / 2 := by
  simp only [standardQQuadratic, NonuniformLattice.eval]
  ring

theorem NonuniformLattice.shift_def (L : NonuniformLattice) (γ s : ℂ) :
    L.shift γ s = L.eval (s + γ / 2) := rfl

@[simp]
theorem NonuniformLattice.shift_zero (L : NonuniformLattice) (s : ℂ) :
    L.shift 0 s = L.eval s := by
  simp [NonuniformLattice.shift]

theorem NonuniformLattice.shift_shift (L : NonuniformLattice) (γ₁ γ₂ s : ℂ) :
    L.shift γ₁ (s + γ₂ / 2) = L.shift (γ₁ + γ₂) s := by
  simp only [NonuniformLattice.shift]
  ring_nf

private theorem q_ofReal_ne_zero {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private theorem q_cpow_ne_zero {q : ℝ} (hq0 : 0 < q) (z : ℂ) : (q : ℂ) ^ z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (q_ofReal_ne_zero hq0))

private theorem q_cpow_add {q : ℝ} (hq0 : 0 < q) (z w : ℂ) :
    (q : ℂ) ^ (z + w) = (q : ℂ) ^ z * (q : ℂ) ^ w :=
  Complex.cpow_add z w (q_ofReal_ne_zero hq0)

private theorem q_cpow_neg {q : ℝ} (z : ℂ) :
    (q : ℂ) ^ (-z) = ((q : ℂ) ^ z)⁻¹ :=
  Complex.cpow_neg (q : ℂ) z

theorem q_cpow_ne_one_of_re_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ}
    (hw : w.re ≠ 0) : (q : ℂ) ^ w ≠ 1 := by
  intro h
  have hnorm := congrArg norm h
  rw [Complex.cpow_def_of_ne_zero (q_ofReal_ne_zero hq0), ← Complex.ofReal_log hq0.le,
    Complex.norm_exp, norm_one] at hnorm
  have hre : ((Real.log q : ℂ) * w).re = Real.log q * w.re := by simp
  rw [hre, Real.exp_eq_one_iff] at hnorm
  have hlog : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  exact hw ((mul_eq_zero.mp hnorm).resolve_left hlog)

theorem q_half_sub_neg_half_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (q : ℂ) ^ ((1 : ℂ) / 2) - (q : ℂ) ^ (-((1 : ℂ) / 2)) ≠ 0 := by
  intro h
  have hmul : (q : ℂ) ^ ((1 : ℂ) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2) = 1 := by
    have h1 : (q : ℂ) ^ ((1 : ℂ) / 2) = (q : ℂ) ^ (-((1 : ℂ) / 2)) := sub_eq_zero.mp h
    rw [q_cpow_neg] at h1
    have hnz : (q : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 := q_cpow_ne_zero hq0 _
    calc
      (q : ℂ) ^ ((1 : ℂ) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2)
          = (q : ℂ) ^ ((1 : ℂ) / 2) * ((q : ℂ) ^ ((1 : ℂ) / 2))⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ hnz
  rw [← q_cpow_add hq0] at hmul
  have hadd : ((1 : ℂ) / 2 + (1 : ℂ) / 2) = (1 : ℂ) := by ring
  rw [hadd, Complex.cpow_one] at hmul
  have hre : q = 1 := by
    have := congrArg Complex.re hmul
    simpa using this
  linarith

@[simp]
theorem latticeNum_zero (L : NonuniformLattice) : latticeNum L 0 = 0 := by
  cases L with
  | quadratic => simp [latticeNum]
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      simp [latticeNum]

@[simp]
theorem latticeNum_one (L : NonuniformLattice) : latticeNum L 1 = 1 := by
  cases L with
  | quadratic => simp [latticeNum]
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      simp only [latticeNum]
      rw [neg_div]
      exact div_self (q_half_sub_neg_half_ne_zero hq0 hq1)

theorem latticeNum_neg (L : NonuniformLattice) (μ : ℂ) : latticeNum L (-μ) = -latticeNum L μ := by
  cases L with
  | quadratic => simp [latticeNum]
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      simp only [latticeNum, neg_div, neg_neg]
      ring

theorem latticeNum_quadratic (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (μ : ℂ) :
    latticeNum (.quadratic c₁ c₂ c₃ hc₁) μ = μ := rfl

/-! ## Nikiforov–Uvarov–Suslov lattice conditions -/

/-- First lattice condition: `(x(s + 1) + x(s)) / 2 = α x(s + 1 / 2) + β` for constants
`α, β : ℂ` independent of `s`. -/
theorem lattice_condition1 (L : NonuniformLattice) :
    ∃ α β : ℂ, ∀ s : ℂ,
      (L.eval (s + 1) + L.eval s) / 2 = α * L.eval (s + 1 / 2) + β := by
  cases L with
  | quadratic c₁ c₂ c₃ hc₁ =>
      refine ⟨1, c₁ / 4, fun s ↦ ?_⟩
      simp only [NonuniformLattice.eval]
      ring
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      set u : ℂ := (q : ℂ) ^ ((1 : ℂ) / 2)
      set α : ℂ := (u + u⁻¹) / 2
      refine ⟨α, (1 - α) * c₃, fun s ↦ ?_⟩
      simp only [NonuniformLattice.eval]
      have h1 : (q : ℂ) ^ (s + 1) = u * (q : ℂ) ^ (s + 1 / 2) := by
        have hs : s + 1 = (1 : ℂ) / 2 + (s + 1 / 2) := by ring
        conv_lhs => rw [hs, q_cpow_add hq0]
      have h2 : (q : ℂ) ^ s = u⁻¹ * (q : ℂ) ^ (s + 1 / 2) := by
        have hs : s = -((1 : ℂ) / 2) + (s + 1 / 2) := by ring
        conv_lhs => rw [hs, q_cpow_add hq0, q_cpow_neg]
      have h3 : (q : ℂ) ^ (-(s + 1)) = u⁻¹ * (q : ℂ) ^ (-(s + 1 / 2)) := by
        have hs : -(s + 1) = -((1 : ℂ) / 2) + -(s + 1 / 2) := by ring
        conv_lhs => rw [hs, q_cpow_add hq0, q_cpow_neg]
      have h4 : (q : ℂ) ^ (-s) = u * (q : ℂ) ^ (-(s + 1 / 2)) := by
        have hs : -s = (1 : ℂ) / 2 + -(s + 1 / 2) := by ring
        conv_lhs => rw [hs, q_cpow_add hq0]
      rw [h1, h2, h3, h4]
      dsimp [α]
      ring

/-- Second lattice condition: `x(s + 1)² + x(s)²` is a polynomial of degree at most two in
`x(s + 1 / 2)` with coefficients independent of `s`. -/
theorem lattice_condition2 (L : NonuniformLattice) :
    ∃ a₀ a₁ a₂ : ℂ, ∀ s : ℂ,
      (L.eval (s + 1)) ^ 2 + (L.eval s) ^ 2 =
        a₂ * (L.eval (s + 1 / 2)) ^ 2 + a₁ * L.eval (s + 1 / 2) + a₀ := by
  cases L with
  | quadratic c₁ c₂ c₃ hc₁ =>
      refine ⟨c₁ ^ 2 / 8 - 2 * c₁ * c₃ + c₂ ^ 2 / 2, 3 * c₁, 2, fun s ↦ ?_⟩
      simp only [NonuniformLattice.eval]
      ring
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      set u : ℂ := (q : ℂ) ^ ((1 : ℂ) / 2)
      set a₂ : ℂ := u ^ 2 + u⁻¹ ^ 2
      set a₁ : ℂ := 2 * c₃ * (u + u⁻¹ - a₂)
      set a₀ : ℂ := (a₂ - 2 * (u + u⁻¹) + 2) * c₃ ^ 2 + (4 - 2 * a₂) * c₁ * c₂
      refine ⟨a₀, a₁, a₂, fun s ↦ ?_⟩
      simp only [NonuniformLattice.eval]
      have hunz : u ≠ 0 := q_cpow_ne_zero hq0 _
      set A : ℂ := (q : ℂ) ^ (s + 1 / 2)
      have hAnz : A ≠ 0 := q_cpow_ne_zero hq0 _
      have h1 : (q : ℂ) ^ (s + 1) = u * A := by
        have hs : s + 1 = (1 : ℂ) / 2 + (s + 1 / 2) := by ring
        conv_lhs => rw [hs, q_cpow_add hq0]
      have h2 : (q : ℂ) ^ s = u⁻¹ * A := by
        have hs : s = -((1 : ℂ) / 2) + (s + 1 / 2) := by ring
        conv_lhs => rw [hs, q_cpow_add hq0, q_cpow_neg]
      have h3 : (q : ℂ) ^ (-(s + 1)) = u⁻¹ * (q : ℂ) ^ (-(s + 1 / 2)) := by
        have hs : -(s + 1) = -((1 : ℂ) / 2) + -(s + 1 / 2) := by ring
        conv_lhs => rw [hs, q_cpow_add hq0, q_cpow_neg]
      have h4 : (q : ℂ) ^ (-s) = u * (q : ℂ) ^ (-(s + 1 / 2)) := by
        have hs : -s = (1 : ℂ) / 2 + -(s + 1 / 2) := by ring
        conv_lhs => rw [hs, q_cpow_add hq0]
      have hnegA : (q : ℂ) ^ (-(s + 1 / 2)) = A⁻¹ := q_cpow_neg _
      rw [h1, h2, h3, h4, hnegA]
      dsimp [a₀, a₁, a₂]
      field_simp [hunz, hAnz]
      ring

/-! ## Lattice difference operators and product/quotient rules -/

/-- Forward difference `Δ f(s) = f(s + 1) - f(s)`. -/
noncomputable def fwdDiff (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  f (s + 1) - f s

/-- Backward difference `∇ f(s) = f(s) - f(s - 1)`. -/
noncomputable def bwdDiff (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  f s - f (s - 1)

/-- Central difference `δ f(s) = f(s + 1 / 2) - f(s - 1 / 2)`. -/
noncomputable def centDiff (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  f (s + 1 / 2) - f (s - 1 / 2)

/-- Forward lattice difference `Δ_ν f(s) = Δ f(s) / Δ x_ν(s)`. -/
noncomputable def NonuniformLattice.deltaDiff (L : NonuniformLattice) (ν : ℂ) (f : ℂ → ℂ)
    (s : ℂ) : ℂ :=
  fwdDiff f s / fwdDiff (L.shift ν) s

/-- Backward lattice difference `∇_γ f(s) = ∇ f(s) / ∇ x_γ(s)`. -/
noncomputable def NonuniformLattice.nablaDiff (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ)
    (s : ℂ) : ℂ :=
  bwdDiff f s / bwdDiff (L.shift γ) s

/-- Iterated backward lattice difference `∇_γ^k f(s)`. -/
noncomputable def NonuniformLattice.iterNablaDiff (L : NonuniformLattice) (γ : ℂ) :
    ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0 => fun f s ↦ f s
  | k + 1 => fun f s ↦ L.nablaDiff γ (L.iterNablaDiff (γ + 1) k f) s

/-- Central lattice difference `δ₀ f(s) = δ f(s) / δ x(s)`. -/
noncomputable def NonuniformLattice.centralDiff (L : NonuniformLattice) (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  centDiff f s / centDiff L.eval s

/-- Iterated central lattice difference `δ₀^m f(s)`. -/
noncomputable def NonuniformLattice.iterCentralDiff (L : NonuniformLattice) (m : ℕ)
    (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  (L.centralDiff)^[m] f s

theorem fwdDiff_def (f : ℂ → ℂ) (s : ℂ) : fwdDiff f s = f (s + 1) - f s := rfl

theorem bwdDiff_def (f : ℂ → ℂ) (s : ℂ) : bwdDiff f s = f s - f (s - 1) := rfl

theorem centDiff_def (f : ℂ → ℂ) (s : ℂ) :
    centDiff f s = f (s + 1 / 2) - f (s - 1 / 2) := rfl

theorem NonuniformLattice.deltaDiff_def (L : NonuniformLattice) (ν : ℂ) (f : ℂ → ℂ) (s : ℂ) :
    L.deltaDiff ν f s = fwdDiff f s / fwdDiff (L.shift ν) s := rfl

theorem NonuniformLattice.nablaDiff_def (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (s : ℂ) :
    L.nablaDiff γ f s = bwdDiff f s / bwdDiff (L.shift γ) s := rfl

@[simp]
theorem NonuniformLattice.iterNablaDiff_zero (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (s : ℂ) :
    L.iterNablaDiff γ 0 f s = f s := rfl

@[simp]
theorem NonuniformLattice.iterNablaDiff_succ_left (L : NonuniformLattice) (γ : ℂ) (k : ℕ)
    (f : ℂ → ℂ) (s : ℂ) :
    L.iterNablaDiff γ (k + 1) f s = L.nablaDiff γ (L.iterNablaDiff (γ + 1) k f) s := rfl

theorem NonuniformLattice.iterNablaDiff_succ_right (L : NonuniformLattice) (γ : ℂ) (k : ℕ)
    (f : ℂ → ℂ) (s : ℂ) :
    L.iterNablaDiff γ (k + 1) f s = L.iterNablaDiff γ k (L.nablaDiff (γ + k) f) s := by
  induction k generalizing γ s with
  | zero =>
      simp [NonuniformLattice.iterNablaDiff]
  | succ k ih =>
      have harg : γ + 1 + (k : ℂ) = γ + ((k + 1 : ℕ) : ℂ) := by
        push_cast
        ring
      have hfun : L.iterNablaDiff (γ + 1) (k + 1) f =
          L.iterNablaDiff (γ + 1) k (L.nablaDiff (γ + ((k + 1 : ℕ) : ℂ)) f) := by
        funext t
        rw [ih (γ + 1) t, harg]
      rw [NonuniformLattice.iterNablaDiff_succ_left, hfun]
      rfl

theorem NonuniformLattice.centralDiff_def (L : NonuniformLattice) (f : ℂ → ℂ) (s : ℂ) :
    L.centralDiff f s = centDiff f s / centDiff L.eval s := rfl

@[simp]
theorem NonuniformLattice.iterCentralDiff_zero (L : NonuniformLattice) (f : ℂ → ℂ) (s : ℂ) :
    L.iterCentralDiff 0 f s = f s := rfl

@[simp]
theorem NonuniformLattice.iterCentralDiff_succ (L : NonuniformLattice) (m : ℕ) (f : ℂ → ℂ) (s : ℂ) :
    L.iterCentralDiff (m + 1) f s = L.centralDiff (L.iterCentralDiff m f) s := by
  simp only [NonuniformLattice.iterCentralDiff, Function.iterate_succ_apply']
  rfl

theorem NonuniformLattice.iterCentralDiff_succ_right (L : NonuniformLattice) (m : ℕ)
    (f : ℂ → ℂ) (s : ℂ) :
    L.iterCentralDiff (m + 1) f s = L.iterCentralDiff m (L.centralDiff f) s := by
  simp only [NonuniformLattice.iterCentralDiff, Function.iterate_succ_apply]

theorem fwdDiff_eq_bwdDiff_add_one (f : ℂ → ℂ) (s : ℂ) :
    fwdDiff f s = bwdDiff f (s + 1) := by
  simp [fwdDiff, bwdDiff]

theorem bwdDiff_eq_fwdDiff_sub_one (f : ℂ → ℂ) (s : ℂ) :
    bwdDiff f s = fwdDiff f (s - 1) := by
  simp [fwdDiff, bwdDiff]

theorem centDiff_eq_bwdDiff_add_half (f : ℂ → ℂ) (s : ℂ) :
    centDiff f s = bwdDiff f (s + 1 / 2) := by
  simp only [centDiff, bwdDiff]
  ring_nf

theorem centDiff_shift_eq_bwdDiff_shift (L : NonuniformLattice) (γ s : ℂ) :
    centDiff (L.shift γ) s = bwdDiff (L.shift (γ + 1)) s := by
  simp only [centDiff, bwdDiff, NonuniformLattice.shift]
  have h1 : s + 1 / 2 + γ / 2 = s + (γ + 1) / 2 := by ring
  have h2 : s - 1 / 2 + γ / 2 = s - 1 + (γ + 1) / 2 := by ring
  rw [h1, h2]

theorem centDiff_eval_eq_bwdDiff_shift_one (L : NonuniformLattice) (s : ℂ) :
    centDiff L.eval s = bwdDiff (L.shift 1) s := by
  have h0 : L.shift 0 = L.eval := funext L.shift_zero
  simpa [h0] using centDiff_shift_eq_bwdDiff_shift L 0 s

theorem fwdDiff_shift_eq_bwdDiff_shift (L : NonuniformLattice) (ν s : ℂ) :
    fwdDiff (L.shift ν) s = bwdDiff (L.shift (ν + 2)) s := by
  simp only [fwdDiff, bwdDiff, NonuniformLattice.shift]
  have h1 : s + 1 + ν / 2 = s + (ν + 2) / 2 := by ring
  have h2 : s + ν / 2 = s - 1 + (ν + 2) / 2 := by ring
  rw [h1, h2]

theorem bwdDiff_shift_quadratic (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (γ s : ℂ) :
    bwdDiff ((NonuniformLattice.quadratic c₁ c₂ c₃ hc₁).shift γ) s =
      c₁ * (2 * s + γ - 1) + c₂ := by
  simp only [bwdDiff, NonuniformLattice.shift, NonuniformLattice.eval]
  ring

theorem bwdDiff_shift_quadratic_ne_zero_iff (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (γ s : ℂ) :
    bwdDiff ((NonuniformLattice.quadratic c₁ c₂ c₃ hc₁).shift γ) s ≠ 0 ↔
      2 * s + γ - 1 ≠ -c₂ / c₁ := by
  rw [bwdDiff_shift_quadratic]
  have hrew : c₁ * (2 * s + γ - 1) + c₂ = c₁ * (2 * s + γ - 1 - (-c₂ / c₁)) := by
    field_simp
    ring
  rw [hrew, mul_ne_zero_iff]
  constructor
  · rintro ⟨_, h⟩
    exact sub_ne_zero.mp h
  · intro h
    exact ⟨hc₁, sub_ne_zero.mpr h⟩

@[simp]
theorem bwdDiff_shift_standardQuadratic (γ s : ℂ) :
    bwdDiff (standardQuadratic.shift γ) s = 2 * s + γ - 1 := by
  simp [standardQuadratic, bwdDiff_shift_quadratic]

theorem bwdDiff_shift_standardQuadratic_ne_zero_iff (γ s : ℂ) :
    bwdDiff (standardQuadratic.shift γ) s ≠ 0 ↔ 2 * s + γ - 1 ≠ 0 := by
  rw [bwdDiff_shift_standardQuadratic]

theorem centDiff_eval_standardQuadratic (s : ℂ) :
    centDiff standardQuadratic.eval s = 2 * s := by
  rw [centDiff_eval_eq_bwdDiff_shift_one, bwdDiff_shift_standardQuadratic]
  ring

theorem bwdDiff_shift_qQuadratic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (c₁ c₂ c₃ : ℂ)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (γ s : ℂ) :
    bwdDiff ((NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂).shift γ) s =
      ((q : ℂ) ^ ((1 : ℂ) / 2) - (q : ℂ) ^ (-((1 : ℂ) / 2))) *
        (c₁ * (q : ℂ) ^ (s + γ / 2 - 1 / 2) - c₂ * (q : ℂ) ^ (-(s + γ / 2 - 1 / 2))) := by
  simp only [bwdDiff, NonuniformLattice.shift, NonuniformLattice.eval]
  set t : ℂ := s + γ / 2 - 1 / 2
  have h1 : s + γ / 2 = (1 : ℂ) / 2 + t := by ring
  have h2 : s - 1 + γ / 2 = -((1 : ℂ) / 2) + t := by ring
  have h3 : -(s + γ / 2) = -((1 : ℂ) / 2) + -t := by ring
  have h4 : -(s - 1 + γ / 2) = (1 : ℂ) / 2 + -t := by ring
  rw [h3, h4, h1, h2, q_cpow_add hq0, q_cpow_add hq0, q_cpow_add hq0, q_cpow_add hq0]
  ring

theorem bwdDiff_shift_qQuadratic_ne_zero_iff (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (γ s : ℂ) :
    bwdDiff ((NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂).shift γ) s ≠ 0 ↔
      (q : ℂ) ^ (2 * s + γ - 1) ≠ c₂ / c₁ := by
  rw [bwdDiff_shift_qQuadratic, mul_ne_zero_iff]
  have hd : (q : ℂ) ^ ((1 : ℂ) / 2) - (q : ℂ) ^ (-((1 : ℂ) / 2)) ≠ 0 :=
    q_half_sub_neg_half_ne_zero hq0 hq1
  set t : ℂ := s + γ / 2 - 1 / 2
  have ht2 : 2 * s + γ - 1 = t + t := by
    dsimp [t]
    ring
  have hqt : (q : ℂ) ^ t ≠ 0 := q_cpow_ne_zero hq0 t
  constructor
  · rintro ⟨_, h⟩ heq
    apply h
    rw [ht2, q_cpow_add hq0] at heq
    have hmul : c₁ * ((q : ℂ) ^ t * (q : ℂ) ^ t) = c₂ := by
      rw [heq]
      field_simp
    calc
      c₁ * (q : ℂ) ^ t - c₂ * (q : ℂ) ^ (-t)
          = (c₁ * ((q : ℂ) ^ t * (q : ℂ) ^ t) - c₂) * ((q : ℂ) ^ t)⁻¹ := by
            rw [q_cpow_neg]
            field_simp [hqt]
      _ = 0 := by rw [hmul, sub_self, zero_mul]
  · intro hne
    refine ⟨hd, fun hzero ↦ hne ?_⟩
    rw [ht2, q_cpow_add hq0]
    have h1 : c₁ * (q : ℂ) ^ t = c₂ * ((q : ℂ) ^ t)⁻¹ := by
      rw [← q_cpow_neg]
      exact sub_eq_zero.mp hzero
    have h2 : c₁ * ((q : ℂ) ^ t * (q : ℂ) ^ t) = c₂ := by
      calc
        c₁ * ((q : ℂ) ^ t * (q : ℂ) ^ t) = (c₁ * (q : ℂ) ^ t) * (q : ℂ) ^ t := by ring
        _ = (c₂ * ((q : ℂ) ^ t)⁻¹) * (q : ℂ) ^ t := by rw [h1]
        _ = c₂ := by
            rw [mul_assoc, inv_mul_cancel₀ hqt, mul_one]
    calc
      (q : ℂ) ^ t * (q : ℂ) ^ t = (c₁ * ((q : ℂ) ^ t * (q : ℂ) ^ t)) / c₁ := by
        field_simp
      _ = c₂ / c₁ := by rw [h2]

theorem bwdDiff_shift_standardQQuadratic_ne_zero_of_re_ne_zero {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {γ s : ℂ} (hre : (2 * s + γ - 1).re ≠ 0) :
    bwdDiff ((standardQQuadratic q hq0 hq1).shift γ) s ≠ 0 := by
  refine (bwdDiff_shift_qQuadratic_ne_zero_iff q hq0 hq1 (1 / 2) (1 / 2) 0 _ _ γ s).mpr ?_
  have hdiv : ((1 : ℂ) / 2) / ((1 : ℂ) / 2) = 1 := by norm_num
  rw [hdiv]
  exact q_cpow_ne_one_of_re_ne_zero hq0 hq1 hre

theorem centDiff_eval_standardQQuadratic_ne_zero_of_re_ne_zero {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ} (hre : s.re ≠ 0) :
    centDiff (standardQQuadratic q hq0 hq1).eval s ≠ 0 := by
  rw [centDiff_eval_eq_bwdDiff_shift_one]
  refine bwdDiff_shift_standardQQuadratic_ne_zero_of_re_ne_zero hq0 hq1 ?_
  simpa using mul_ne_zero two_ne_zero hre

/-- Forward lattice product rule (first form). -/
theorem NonuniformLattice.deltaDiff_mul_left (L : NonuniformLattice) (ν : ℂ) (f g : ℂ → ℂ) (s : ℂ) :
    L.deltaDiff ν (fun t ↦ f t * g t) s =
      f (s + 1) * L.deltaDiff ν g s + g s * L.deltaDiff ν f s := by
  simp only [NonuniformLattice.deltaDiff, fwdDiff, mul_div_assoc', ← add_div]
  ring_nf

/-- Forward lattice product rule (second form). -/
theorem NonuniformLattice.deltaDiff_mul_right (L : NonuniformLattice) (ν : ℂ) (f g : ℂ → ℂ)
    (s : ℂ) :
    L.deltaDiff ν (fun t ↦ f t * g t) s =
      g (s + 1) * L.deltaDiff ν f s + f s * L.deltaDiff ν g s := by
  simp only [NonuniformLattice.deltaDiff, fwdDiff, mul_div_assoc', ← add_div]
  ring_nf

/-- Forward lattice quotient rule (first form). -/
theorem NonuniformLattice.deltaDiff_div_left (L : NonuniformLattice) (ν : ℂ) (f g : ℂ → ℂ) (s : ℂ)
    (hg0 : g s ≠ 0) (hg1 : g (s + 1) ≠ 0) :
    L.deltaDiff ν (fun t ↦ f t / g t) s =
      (g (s + 1) * L.deltaDiff ν f s - f (s + 1) * L.deltaDiff ν g s) /
        (g s * g (s + 1)) := by
  simp only [NonuniformLattice.deltaDiff, fwdDiff]
  field_simp
  ring

/-- Forward lattice quotient rule (second form). -/
theorem NonuniformLattice.deltaDiff_div_right (L : NonuniformLattice) (ν : ℂ) (f g : ℂ → ℂ) (s : ℂ)
    (hg0 : g s ≠ 0) (hg1 : g (s + 1) ≠ 0) :
    L.deltaDiff ν (fun t ↦ f t / g t) s =
      (g s * L.deltaDiff ν f s - f s * L.deltaDiff ν g s) /
        (g s * g (s + 1)) := by
  simp only [NonuniformLattice.deltaDiff, fwdDiff]
  field_simp
  ring

/-- Backward lattice product rule (first form). -/
theorem NonuniformLattice.nablaDiff_mul_left (L : NonuniformLattice) (ν : ℂ) (f g : ℂ → ℂ) (s : ℂ) :
    L.nablaDiff ν (fun t ↦ f t * g t) s =
      f (s - 1) * L.nablaDiff ν g s + g s * L.nablaDiff ν f s := by
  simp only [NonuniformLattice.nablaDiff, bwdDiff, mul_div_assoc', ← add_div]
  ring_nf

/-- Backward lattice product rule (second form). -/
theorem NonuniformLattice.nablaDiff_mul_right (L : NonuniformLattice) (ν : ℂ) (f g : ℂ → ℂ)
    (s : ℂ) :
    L.nablaDiff ν (fun t ↦ f t * g t) s =
      g (s - 1) * L.nablaDiff ν f s + f s * L.nablaDiff ν g s := by
  simp only [NonuniformLattice.nablaDiff, bwdDiff, mul_div_assoc', ← add_div]
  ring_nf

/-- Backward lattice quotient rule (first form). -/
theorem NonuniformLattice.nablaDiff_div_left (L : NonuniformLattice) (ν : ℂ) (f g : ℂ → ℂ) (s : ℂ)
    (hg0 : g s ≠ 0) (hg1 : g (s - 1) ≠ 0) :
    L.nablaDiff ν (fun t ↦ f t / g t) s =
      (g (s - 1) * L.nablaDiff ν f s - f (s - 1) * L.nablaDiff ν g s) /
        (g s * g (s - 1)) := by
  simp only [NonuniformLattice.nablaDiff, bwdDiff]
  field_simp
  ring

/-- Backward lattice quotient rule (second form). -/
theorem NonuniformLattice.nablaDiff_div_right (L : NonuniformLattice) (ν : ℂ) (f g : ℂ → ℂ) (s : ℂ)
    (hg0 : g s ≠ 0) (hg1 : g (s - 1) ≠ 0) :
    L.nablaDiff ν (fun t ↦ f t / g t) s =
      (g s * L.nablaDiff ν f s - f s * L.nablaDiff ν g s) /
        (g s * g (s - 1)) := by
  simp only [NonuniformLattice.nablaDiff, bwdDiff]
  field_simp
  ring

/-- Central lattice product rule. -/
theorem NonuniformLattice.centralDiff_mul (L : NonuniformLattice) (f g : ℂ → ℂ) (s : ℂ) :
    L.centralDiff (fun t ↦ f t * g t) s =
      g (s + 1 / 2) * L.centralDiff f s + f (s - 1 / 2) * L.centralDiff g s := by
  simp only [NonuniformLattice.centralDiff, centDiff, mul_div_assoc', ← add_div]
  ring_nf

/-- Central lattice quotient rule. -/
theorem NonuniformLattice.centralDiff_div (L : NonuniformLattice) (f g : ℂ → ℂ) (s : ℂ)
    (hg0 : g (s + 1 / 2) ≠ 0) (hg1 : g (s - 1 / 2) ≠ 0) :
    L.centralDiff (fun t ↦ f t / g t) s =
      (g (s - 1 / 2) * L.centralDiff f s - f (s - 1 / 2) * L.centralDiff g s) /
        (g (s + 1 / 2) * g (s - 1 / 2)) := by
  by_cases hD : centDiff L.eval s = 0
  · simp [NonuniformLattice.centralDiff, hD]
  · simp only [NonuniformLattice.centralDiff, centDiff_def]
    set g1 : ℂ := g (s + 1 / 2)
    set g0 : ℂ := g (s - 1 / 2)
    change (f (s + 1 / 2) / g1 - f (s - 1 / 2) / g0) / centDiff L.eval s =
      (g0 * ((f (s + 1 / 2) - f (s - 1 / 2)) / centDiff L.eval s) -
        f (s - 1 / 2) * ((g1 - g0) / centDiff L.eval s)) / (g1 * g0)
    field_simp
    ring

/-! ## Discrete integrals, fundamental theorems, and summation by parts -/

/-- Natural number step count from `a` to `z` on the unit grid `a + ℕ`, returning `0` if
`z - a ∉ ℕ`. -/
noncomputable def gridStep (a z : ℂ) : ℕ :=
  by classical exact if h : ∃ n : ℕ, z = a + n then h.choose else 0

theorem gridStep_eq_of_eq {a z : ℂ} {n : ℕ} (h : z = a + n) : gridStep a z = n := by
  classical
  unfold gridStep
  split_ifs
  · have hEq : a + ((‹∃ m : ℕ, z = a + m›).choose : ℂ) = a + (n : ℂ) :=
      (‹∃ m : ℕ, z = a + m›).choose_spec.symm.trans h
    exact Nat.cast_injective (add_left_cancel hEq)
  · exact absurd ⟨n, h⟩ ‹¬ ∃ m : ℕ, z = a + m›

theorem gridStep_eq_zero_of_not_exists {a z : ℂ} (h : ¬ ∃ n : ℕ, z = a + n) :
    gridStep a z = 0 := by
  simp [gridStep, h]

@[simp]
theorem gridStep_self (a : ℂ) : gridStep a a = 0 :=
  gridStep_eq_of_eq (by simp)

@[simp]
theorem gridStep_add_nat (a : ℂ) (n : ℕ) : gridStep a (a + n) = n :=
  gridStep_eq_of_eq rfl

theorem gridStep_add_nat_add_one (a : ℂ) (n : ℕ) : gridStep a (a + n + 1) = n + 1 :=
  gridStep_eq_of_eq (by push_cast; ring)

theorem gridStep_add_left (a z c : ℂ) : gridStep (a + c) (z + c) = gridStep a z := by
  classical
  have heq : (∃ n : ℕ, z + c = a + c + n) ↔ ∃ n : ℕ, z = a + n := by
    constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, by linear_combination hn⟩
  by_cases h : ∃ n : ℕ, z = a + n
  · rcases h with ⟨n, rfl⟩
    rw [gridStep_eq_of_eq (by ring : a + (n : ℂ) + c = (a + c) + (n : ℂ)), gridStep_add_nat]
  · have h' : ¬ ∃ n : ℕ, z + c = a + c + n := mt heq.mp h
    unfold gridStep
    split_ifs
    rfl

theorem gridStep_sub_left (a z c : ℂ) : gridStep (a - c) (z - c) = gridStep a z := by
  simpa [sub_eq_add_neg] using gridStep_add_left a z (-c)

/-- General weighted discrete sum `∑_{s = u₀}^{u₁} w(s)` over `s ∈ u₀ + ℕ` up to `u₁`. -/
noncomputable def rangeInt (w : ℂ → ℂ) (u₀ u₁ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (gridStep u₀ (u₁ + 1)), w (u₀ + k)

theorem rangeInt_eq_sum (w : ℂ → ℂ) (u₀ u₁ : ℂ) :
    rangeInt w u₀ u₁ = ∑ k ∈ Finset.range (gridStep u₀ (u₁ + 1)), w (u₀ + k) := rfl

@[simp]
theorem rangeInt_sub_one (w : ℂ → ℂ) (u₀ : ℂ) : rangeInt w u₀ (u₀ - 1) = 0 := by
  simp [rangeInt]

theorem rangeInt_add_nat_sub_one (w : ℂ → ℂ) (u₀ : ℂ) (n : ℕ) :
    rangeInt w u₀ (u₀ + n - 1) = ∑ k ∈ Finset.range n, w (u₀ + k) := by
  rw [rangeInt, gridStep_eq_of_eq (by ring)]

theorem rangeInt_add_nat (w : ℂ → ℂ) (u₀ : ℂ) (n : ℕ) :
    rangeInt w u₀ (u₀ + n) = ∑ k ∈ Finset.range (n + 1), w (u₀ + k) := by
  rw [rangeInt, gridStep_add_nat_add_one]

theorem rangeInt_self (w : ℂ → ℂ) (u₀ : ℂ) : rangeInt w u₀ u₀ = w u₀ := by
  simpa using rangeInt_add_nat w u₀ 0

theorem rangeInt_shift_left (w : ℂ → ℂ) (u₀ u₁ c : ℂ) :
    rangeInt w (u₀ + c) (u₁ + c) = rangeInt (fun s ↦ w (s + c)) u₀ u₁ := by
  simp only [rangeInt]
  have hs : gridStep (u₀ + c) (u₁ + c + 1) = gridStep u₀ (u₁ + 1) := by
    have heq : u₁ + c + 1 = (u₁ + 1) + c := by ring
    rw [heq, gridStep_add_left]
  rw [hs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring_nf

theorem rangeInt_add (w₁ w₂ : ℂ → ℂ) (u₀ u₁ : ℂ) :
    rangeInt (fun s ↦ w₁ s + w₂ s) u₀ u₁ = rangeInt w₁ u₀ u₁ + rangeInt w₂ u₀ u₁ := by
  simp only [rangeInt, Finset.sum_add_distrib]

theorem rangeInt_sub (w₁ w₂ : ℂ → ℂ) (u₀ u₁ : ℂ) :
    rangeInt (fun s ↦ w₁ s - w₂ s) u₀ u₁ = rangeInt w₁ u₀ u₁ - rangeInt w₂ u₀ u₁ := by
  simp only [rangeInt, Finset.sum_sub_distrib]

theorem rangeInt_const_mul (c : ℂ) (w : ℂ → ℂ) (u₀ u₁ : ℂ) :
    rangeInt (fun s ↦ c * w s) u₀ u₁ = c * rangeInt w u₀ u₁ := by
  simp only [rangeInt, Finset.mul_sum]

theorem rangeInt_mul_const (w : ℂ → ℂ) (c : ℂ) (u₀ u₁ : ℂ) :
    rangeInt (fun s ↦ w s * c) u₀ u₁ = rangeInt w u₀ u₁ * c := by
  simp only [rangeInt, Finset.sum_mul]

/-- Discrete nabla integral `∫_{a+1}^z f(s) d_∇ x_γ(s) = ∑_{s = a + 1}^z f(s) ∇ x_γ(s)`. -/
noncomputable def nablaInt (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  rangeInt (fun s ↦ f s * bwdDiff (L.shift γ) s) (a + 1) z

theorem nablaInt_def (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaInt L γ f a z = rangeInt (fun s ↦ f s * bwdDiff (L.shift γ) s) (a + 1) z := rfl

theorem nablaInt_add_nat (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (a : ℂ) (n : ℕ) :
    nablaInt L γ f a (a + n) =
      ∑ k ∈ Finset.range n, f (a + 1 + k) * bwdDiff (L.shift γ) (a + 1 + k) := by
  have h : a + n = (a + 1) + n - 1 := by ring
  rw [nablaInt, h, rangeInt_add_nat_sub_one]

@[simp]
theorem nablaInt_self (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (a : ℂ) :
    nablaInt L γ f a a = 0 := by
  simpa using nablaInt_add_nat L γ f a 0

theorem nablaInt_add_nat_succ (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (a : ℂ) (n : ℕ) :
    nablaInt L γ f a (a + (n + 1 : ℕ)) =
      nablaInt L γ f a (a + n) +
        f (a + (n + 1 : ℕ)) * bwdDiff (L.shift γ) (a + (n + 1 : ℕ)) := by
  rw [nablaInt_add_nat, Finset.sum_range_succ, ← nablaInt_add_nat]
  have heq : a + 1 + (n : ℂ) = a + ((n + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [heq]

theorem nablaInt_add (L : NonuniformLattice) (γ : ℂ) (f g : ℂ → ℂ) (a z : ℂ) :
    nablaInt L γ (fun s ↦ f s + g s) a z = nablaInt L γ f a z + nablaInt L γ g a z := by
  simp only [nablaInt, add_mul, rangeInt_add]

theorem nablaInt_sub (L : NonuniformLattice) (γ : ℂ) (f g : ℂ → ℂ) (a z : ℂ) :
    nablaInt L γ (fun s ↦ f s - g s) a z = nablaInt L γ f a z - nablaInt L γ g a z := by
  simp only [nablaInt, sub_mul, rangeInt_sub]

theorem nablaInt_const_mul (L : NonuniformLattice) (γ c : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    nablaInt L γ (fun s ↦ c * f s) a z = c * nablaInt L γ f a z := by
  simp only [nablaInt, mul_assoc, rangeInt_const_mul]

theorem nablaInt_congr (L : NonuniformLattice) (γ : ℂ) {f g : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (h : ∀ k < n, f (a + 1 + k) = g (a + 1 + k)) :
    nablaInt L γ f a (a + n) = nablaInt L γ g a (a + n) := by
  rw [nablaInt_add_nat, nablaInt_add_nat]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h k (Finset.mem_range.mp hk)]

theorem nablaInt_one (L : NonuniformLattice) (γ a : ℂ) (n : ℕ) :
    nablaInt L γ (fun _ ↦ 1) a (a + n) = L.shift γ (a + n) - L.shift γ a := by
  rw [nablaInt_add_nat]
  simp only [one_mul, bwdDiff]
  have hterm : ∀ k : ℕ, L.shift γ (a + 1 + k) - L.shift γ (a + 1 + k - 1) =
      L.shift γ (a + ((k + 1 : ℕ) : ℂ)) - L.shift γ (a + (k : ℂ)) := by
    intro k
    push_cast
    ring_nf
  simp_rw [hterm]
  simpa using Finset.sum_range_sub (fun k ↦ L.shift γ (a + k)) n

/-- First fundamental theorem of discrete nabla calculus. -/
theorem nablaDiff_nablaInt (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hstep : bwdDiff (L.shift γ) (a + (n + 1 : ℕ)) ≠ 0) :
    L.nablaDiff γ (nablaInt L γ f a) (a + (n + 1 : ℕ)) = f (a + (n + 1 : ℕ)) := by
  rw [NonuniformLattice.nablaDiff, bwdDiff]
  have hsub : a + ((n + 1 : ℕ) : ℂ) - 1 = a + (n : ℂ) := by
    push_cast
    ring
  rw [hsub, nablaInt_add_nat_succ, add_sub_cancel_left]
  exact mul_div_cancel_right₀ _ hstep

theorem nablaDiff_nablaInt_of_eq (L : NonuniformLattice) (γ : ℂ) (f : ℂ → ℂ) (a z : ℂ)
    (hz : ∃ n : ℕ, z = a + (n + 1 : ℕ)) (hstep : bwdDiff (L.shift γ) z ≠ 0) :
    L.nablaDiff γ (nablaInt L γ f a) z = f z := by
  rcases hz with ⟨n, rfl⟩
  exact nablaDiff_nablaInt L γ f a n hstep

/-- Second fundamental theorem of discrete nabla calculus. -/
theorem nablaInt_nablaDiff (L : NonuniformLattice) (γ : ℂ) (F : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hstep : ∀ k < n, bwdDiff (L.shift γ) (a + 1 + k) ≠ 0) :
    nablaInt L γ (L.nablaDiff γ F) a (a + n) = F (a + n) - F a := by
  rw [nablaInt_add_nat]
  have hsum : ∑ k ∈ Finset.range n,
      L.nablaDiff γ F (a + 1 + k) * bwdDiff (L.shift γ) (a + 1 + k) =
      ∑ k ∈ Finset.range n, (F (a + ((k + 1 : ℕ) : ℂ)) - F (a + (k : ℂ))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    rw [NonuniformLattice.nablaDiff, div_mul_cancel₀ _ (hstep k hklt), bwdDiff]
    push_cast
    ring_nf
  rw [hsum]
  simpa using Finset.sum_range_sub (fun k ↦ F (a + k)) n

/-- Cleared-denominator summation by parts for `bwdDiff`. -/
theorem bwdDiff_sum_by_parts (f g : ℂ → ℂ) (a : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range n, g (a + 1 + k) * bwdDiff f (a + 1 + k)) =
      f (a + n) * g (a + n) - f a * g a -
        ∑ k ∈ Finset.range n, f (a + 1 + k - 1) * bwdDiff g (a + 1 + k) := by
  have hsum : (∑ k ∈ Finset.range n,
      (g (a + 1 + k) * bwdDiff f (a + 1 + k) +
        f (a + 1 + k - 1) * bwdDiff g (a + 1 + k))) =
      ∑ k ∈ Finset.range n,
        (f (a + ((k + 1 : ℕ) : ℂ)) * g (a + ((k + 1 : ℕ) : ℂ)) -
          f (a + (k : ℂ)) * g (a + (k : ℂ))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [bwdDiff]
    have h1 : a + 1 + (k : ℂ) = a + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    have h2 : a + 1 + (k : ℂ) - 1 = a + (k : ℂ) := by ring
    rw [h2, h1]
    ring
  rw [Finset.sum_add_distrib] at hsum
  have htel : (∑ k ∈ Finset.range n,
      (f (a + ((k + 1 : ℕ) : ℂ)) * g (a + ((k + 1 : ℕ) : ℂ)) -
        f (a + (k : ℂ)) * g (a + (k : ℂ)))) = f (a + n) * g (a + n) - f a * g a := by
    simpa using Finset.sum_range_sub (fun k ↦ f (a + k) * g (a + k)) n
  rw [htel] at hsum
  exact eq_sub_of_add_eq hsum

/-- Summation by parts on a non-uniform lattice for `nablaInt` and `∇_γ`. -/
theorem nablaInt_sum_by_parts (L : NonuniformLattice) (γ : ℂ) (f g : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hstep : ∀ k < n, bwdDiff (L.shift γ) (a + 1 + k) ≠ 0) :
    nablaInt L γ (fun s ↦ g s * L.nablaDiff γ f s) a (a + n) =
      f (a + n) * g (a + n) - f a * g a -
        nablaInt L γ (fun s ↦ f (s - 1) * L.nablaDiff γ g s) a (a + n) := by
  have hprod : nablaInt L γ (L.nablaDiff γ (fun t ↦ f t * g t)) a (a + n) =
      f (a + n) * g (a + n) - f a * g a :=
    nablaInt_nablaDiff L γ (fun t ↦ f t * g t) a n hstep
  have hsplit : nablaInt L γ (L.nablaDiff γ (fun t ↦ f t * g t)) a (a + n) =
      nablaInt L γ (fun s ↦ g s * L.nablaDiff γ f s) a (a + n) +
        nablaInt L γ (fun s ↦ f (s - 1) * L.nablaDiff γ g s) a (a + n) := by
    rw [← nablaInt_add]
    refine nablaInt_congr L γ fun k _ ↦ ?_
    rw [L.nablaDiff_mul_left]
    ring
  rw [hsplit] at hprod
  exact eq_sub_of_add_eq hprod

/-- Discrete central integral `∫_{u₀}^{u₁} f(s) d_δ x(s) = ∑_{s = u₀}^{u₁} f(s) δ x(s)`. -/
noncomputable def centralInt (L : NonuniformLattice) (f : ℂ → ℂ) (u₀ u₁ : ℂ) : ℂ :=
  rangeInt (fun s ↦ f s * centDiff L.eval s) u₀ u₁

theorem centralInt_def (L : NonuniformLattice) (f : ℂ → ℂ) (u₀ u₁ : ℂ) :
    centralInt L f u₀ u₁ = rangeInt (fun s ↦ f s * centDiff L.eval s) u₀ u₁ := rfl

theorem centralInt_eq_zero_of_not_grid (L : NonuniformLattice) (f : ℂ → ℂ) {u₀ u₁ : ℂ}
    (h : ¬ ∃ n : ℕ, u₁ + 1 = u₀ + n) :
    centralInt L f u₀ u₁ = 0 := by
  rw [centralInt_def, rangeInt_eq_sum, gridStep_eq_zero_of_not_exists h]
  simp

@[simp]
theorem centralInt_sub_one (L : NonuniformLattice) (f : ℂ → ℂ) (u₀ : ℂ) :
    centralInt L f u₀ (u₀ - 1) = 0 :=
  rangeInt_sub_one _ u₀

theorem centralInt_add_nat_sub_one (L : NonuniformLattice) (f : ℂ → ℂ) (u₀ : ℂ) (n : ℕ) :
    centralInt L f u₀ (u₀ + n - 1) =
      ∑ k ∈ Finset.range n, f (u₀ + k) * centDiff L.eval (u₀ + k) :=
  rangeInt_add_nat_sub_one _ u₀ n

theorem centralInt_add_nat (L : NonuniformLattice) (f : ℂ → ℂ) (u₀ : ℂ) (n : ℕ) :
    centralInt L f u₀ (u₀ + n) =
      ∑ k ∈ Finset.range (n + 1), f (u₀ + k) * centDiff L.eval (u₀ + k) :=
  rangeInt_add_nat _ u₀ n

theorem centralInt_add_nat_succ (L : NonuniformLattice) (f : ℂ → ℂ) (u₀ : ℂ) (n : ℕ) :
    centralInt L f u₀ (u₀ + n) =
      centralInt L f u₀ (u₀ + n - 1) + f (u₀ + n) * centDiff L.eval (u₀ + n) := by
  rw [centralInt_add_nat, Finset.sum_range_succ, ← centralInt_add_nat_sub_one]

theorem centralInt_add (L : NonuniformLattice) (f g : ℂ → ℂ) (u₀ u₁ : ℂ) :
    centralInt L (fun s ↦ f s + g s) u₀ u₁ =
      centralInt L f u₀ u₁ + centralInt L g u₀ u₁ := by
  simp only [centralInt, add_mul, rangeInt_add]

theorem centralInt_sub (L : NonuniformLattice) (f g : ℂ → ℂ) (u₀ u₁ : ℂ) :
    centralInt L (fun s ↦ f s - g s) u₀ u₁ =
      centralInt L f u₀ u₁ - centralInt L g u₀ u₁ := by
  simp only [centralInt, sub_mul, rangeInt_sub]

theorem centralInt_const_mul (L : NonuniformLattice) (c : ℂ) (f : ℂ → ℂ) (u₀ u₁ : ℂ) :
    centralInt L (fun s ↦ c * f s) u₀ u₁ = c * centralInt L f u₀ u₁ := by
  simp only [centralInt, mul_assoc, rangeInt_const_mul]

theorem centralInt_congr (L : NonuniformLattice) {f g : ℂ → ℂ} {u₀ : ℂ} {n : ℕ}
    (h : ∀ k < n, f (u₀ + k) = g (u₀ + k)) :
    centralInt L f u₀ (u₀ + n - 1) = centralInt L g u₀ (u₀ + n - 1) := by
  rw [centralInt_add_nat_sub_one, centralInt_add_nat_sub_one]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h k (Finset.mem_range.mp hk)]

theorem centralInt_one (L : NonuniformLattice) (u₀ : ℂ) (n : ℕ) :
    centralInt L (fun _ ↦ 1) u₀ (u₀ + n - 1) =
      L.eval (u₀ + n - 1 / 2) - L.eval (u₀ - 1 / 2) := by
  rw [centralInt_add_nat_sub_one]
  simp only [one_mul, centDiff]
  have hterm : ∀ k : ℕ, L.eval (u₀ + (k : ℂ) + 1 / 2) - L.eval (u₀ + (k : ℂ) - 1 / 2) =
      L.eval (u₀ - 1 / 2 + ((k + 1 : ℕ) : ℂ)) - L.eval (u₀ - 1 / 2 + (k : ℂ)) := by
    intro k
    push_cast
    ring_nf
  simp_rw [hterm]
  have htel := Finset.sum_range_sub (fun k ↦ L.eval (u₀ - 1 / 2 + k)) n
  have hrew : u₀ - 1 / 2 + (n : ℂ) = u₀ + (n : ℂ) - 1 / 2 := by ring
  rw [← hrew]
  simpa using htel

/-- First fundamental theorem of discrete central calculus. -/
theorem centralDiff_centralInt (L : NonuniformLattice) (f : ℂ → ℂ) (u₀ : ℂ) (n : ℕ)
    (hstep : centDiff L.eval (u₀ + n) ≠ 0) :
    L.centralDiff (fun w ↦ centralInt L f u₀ (w - 1 / 2)) (u₀ + n) = f (u₀ + n) := by
  rw [NonuniformLattice.centralDiff, centDiff]
  have h1 : u₀ + (n : ℂ) + 1 / 2 - 1 / 2 = u₀ + (n : ℂ) := by ring
  have h2 : u₀ + (n : ℂ) - 1 / 2 - 1 / 2 = u₀ + (n : ℂ) - 1 := by ring
  rw [h1, h2, centralInt_add_nat_succ, add_sub_cancel_left]
  exact mul_div_cancel_right₀ _ hstep

/-- Second fundamental theorem of discrete central calculus. -/
theorem centralInt_centralDiff (L : NonuniformLattice) (F : ℂ → ℂ) (u₀ : ℂ) (n : ℕ)
    (hstep : ∀ k < n, centDiff L.eval (u₀ + k) ≠ 0) :
    centralInt L (L.centralDiff F) u₀ (u₀ + n - 1) =
      F (u₀ + n - 1 / 2) - F (u₀ - 1 / 2) := by
  rw [centralInt_add_nat_sub_one]
  have hsum : ∑ k ∈ Finset.range n,
      L.centralDiff F (u₀ + k) * centDiff L.eval (u₀ + k) =
      ∑ k ∈ Finset.range n,
        (F (u₀ - 1 / 2 + ((k + 1 : ℕ) : ℂ)) - F (u₀ - 1 / 2 + (k : ℂ))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    rw [NonuniformLattice.centralDiff, div_mul_cancel₀ _ (hstep k hklt), centDiff]
    push_cast
    ring_nf
  rw [hsum]
  have htel := Finset.sum_range_sub (fun k ↦ F (u₀ - 1 / 2 + k)) n
  have hrew : u₀ - 1 / 2 + (n : ℂ) = u₀ + (n : ℂ) - 1 / 2 := by ring
  rw [← hrew]
  simpa using htel

/-- Summation by parts for the discrete central integral and `δ₀`. -/
theorem centralInt_sum_by_parts (L : NonuniformLattice) (f g : ℂ → ℂ) (u₀ : ℂ) (n : ℕ)
    (hstep : ∀ k < n, centDiff L.eval (u₀ + k) ≠ 0) :
    centralInt L (fun s ↦ g (s + 1 / 2) * L.centralDiff f s) u₀ (u₀ + n - 1) =
      f (u₀ + n - 1 / 2) * g (u₀ + n - 1 / 2) - f (u₀ - 1 / 2) * g (u₀ - 1 / 2) -
        centralInt L (fun s ↦ f (s - 1 / 2) * L.centralDiff g s) u₀ (u₀ + n - 1) := by
  have hprod : centralInt L (L.centralDiff (fun t ↦ f t * g t)) u₀ (u₀ + n - 1) =
      f (u₀ + n - 1 / 2) * g (u₀ + n - 1 / 2) - f (u₀ - 1 / 2) * g (u₀ - 1 / 2) :=
    centralInt_centralDiff L (fun t ↦ f t * g t) u₀ n hstep
  have hsplit : centralInt L (L.centralDiff (fun t ↦ f t * g t)) u₀ (u₀ + n - 1) =
      centralInt L (fun s ↦ g (s + 1 / 2) * L.centralDiff f s) u₀ (u₀ + n - 1) +
        centralInt L (fun s ↦ f (s - 1 / 2) * L.centralDiff g s) u₀ (u₀ + n - 1) := by
    rw [← centralInt_add]
    refine centralInt_congr L fun k _ ↦ ?_
    rw [L.centralDiff_mul]
  rw [hsplit] at hprod
  exact eq_sub_of_add_eq hprod

/-! ## Lattice-number shift identities -/

/-- Three-term lattice-number shift identity:
`[α + β]_q x(t) - [α]_q x_{-β}(t) - [β]_q x_α(t)` is independent of `t`. -/
theorem latticeNum_shift_const (L : NonuniformLattice) (α β : ℂ) :
    ∃ C : ℂ, ∀ t : ℂ,
      latticeNum L (α + β) * L.eval t -
        latticeNum L α * L.shift (-β) t -
        latticeNum L β * L.shift α t = C := by
  cases L with
  | quadratic c₁ c₂ c₃ hc₁ =>
      refine ⟨-(α * β / 4) * (α + β) * c₁, fun t ↦ ?_⟩
      simp only [latticeNum, NonuniformLattice.shift, NonuniformLattice.eval]
      ring
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      set L0 : NonuniformLattice := .qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
      refine ⟨(latticeNum L0 (α + β) - latticeNum L0 α - latticeNum L0 β) * c₃, fun t ↦ ?_⟩
      simp only [L0, latticeNum, NonuniformLattice.shift, NonuniformLattice.eval]
      have hD : (q : ℂ) ^ ((1 : ℂ) / 2) - (q : ℂ) ^ (-((1 : ℂ) / 2)) ≠ 0 :=
        q_half_sub_neg_half_ne_zero hq0 hq1
      have ha : (q : ℂ) ^ ((α + β) / 2) = (q : ℂ) ^ (α / 2) * (q : ℂ) ^ (β / 2) := by
        rw [← q_cpow_add hq0]; congr 1; ring
      have hb : (q : ℂ) ^ (-(α + β) / 2) = (q : ℂ) ^ (-α / 2) * (q : ℂ) ^ (-β / 2) := by
        rw [← q_cpow_add hq0]; congr 1; ring
      have h1 : (q : ℂ) ^ (t + -β / 2) = (q : ℂ) ^ t * (q : ℂ) ^ (-β / 2) := by
        rw [← q_cpow_add hq0]
      have h2 : (q : ℂ) ^ (-(t + -β / 2)) = (q : ℂ) ^ (-t) * (q : ℂ) ^ (β / 2) := by
        rw [← q_cpow_add hq0]; congr 1; ring
      have h3 : (q : ℂ) ^ (t + α / 2) = (q : ℂ) ^ t * (q : ℂ) ^ (α / 2) := by
        rw [← q_cpow_add hq0]
      have h4 : (q : ℂ) ^ (-(t + α / 2)) = (q : ℂ) ^ (-t) * (q : ℂ) ^ (-α / 2) := by
        rw [← q_cpow_add hq0]; congr 1; ring
      rw [ha, hb, h1, h2, h3, h4]
      field_simp [hD]
      ring

theorem latticeNum_shift_const_diff (L : NonuniformLattice) (α β t₁ t₂ : ℂ) :
    latticeNum L (α + β) * L.eval t₁ -
        latticeNum L α * L.shift (-β) t₁ -
        latticeNum L β * L.shift α t₁ =
      latticeNum L (α + β) * L.eval t₂ -
        latticeNum L α * L.shift (-β) t₂ -
        latticeNum L β * L.shift α t₂ := by
  rcases latticeNum_shift_const L α β with ⟨C, hC⟩
  rw [hC t₁, hC t₂]

/-- Shift identity for the Euler Beta difference step on non-uniform lattices. -/
theorem latticeNum_shift_id_euler (L : NonuniformLattice) (α β t z a : ℂ) :
    latticeNum L (α + 1) * (L.shift β z - L.shift β (t - β)) -
        latticeNum L β * (L.shift (1 - α) (t + α) - L.shift (1 - α) a) =
      latticeNum L (α + 1) * (L.shift β z - L.shift β (a - α - β)) -
        latticeNum L (α + β + 1) * (L.eval t - L.eval (a - α)) := by
  have hconst := latticeNum_shift_const_diff L (α + 1) β t (a - α)
  have hadd : α + 1 + β = α + β + 1 := by ring
  have hs1 : L.shift (-β) t = L.shift β (t - β) := by
    simp only [NonuniformLattice.shift]; congr 1; ring
  have hs2 : L.shift (α + 1) t = L.shift (1 - α) (t + α) := by
    simp only [NonuniformLattice.shift]; congr 1; ring
  have hs3 : L.shift (-β) (a - α) = L.shift β (a - α - β) := by
    simp only [NonuniformLattice.shift]; congr 1; ring
  have hs4 : L.shift (α + 1) (a - α) = L.shift (1 - α) a := by
    simp only [NonuniformLattice.shift]; congr 1; ring
  rw [hadd, hs1, hs2, hs3, hs4] at hconst
  linear_combination hconst

/-- Shift identity for the Cauchy Beta difference step on non-uniform lattices. -/
theorem latticeNum_shift_id_cauchy (L : NonuniformLattice) (α β t z a : ℂ) :
    latticeNum L (1 - α) * (L.shift β z - L.shift β (t - β)) +
        latticeNum L β * (L.shift (1 - α) (t + α - 1) - L.shift (1 - α) a) =
      latticeNum L (1 - α) * (L.shift β z - L.shift β (a + 1 - α - β)) +
        latticeNum L (α + β - 1) * (L.eval t - L.eval (a + 1 - α)) := by
  have hconst := latticeNum_shift_const_diff L (α - 1) β t (a + 1 - α)
  have hadd : α - 1 + β = α + β - 1 := by ring
  have hneg : latticeNum L (1 - α) = -latticeNum L (α - 1) := by
    have heq : 1 - α = -(α - 1) := by ring
    rw [heq, latticeNum_neg]
  have hs1 : L.shift (-β) t = L.shift β (t - β) := by
    simp only [NonuniformLattice.shift]; congr 1; ring
  have hs2 : L.shift (α - 1) t = L.shift (1 - α) (t + α - 1) := by
    simp only [NonuniformLattice.shift]; congr 1; ring
  have hs3 : L.shift (-β) (a + 1 - α) = L.shift β (a + 1 - α - β) := by
    simp only [NonuniformLattice.shift]; congr 1; ring
  have hs4 : L.shift (α - 1) (a + 1 - α) = L.shift (1 - α) a := by
    simp only [NonuniformLattice.shift]; congr 1; ring
  rw [hadd, hs1, hs2, hs3, hs4] at hconst
  rw [hneg]
  linear_combination -hconst

end Papers.arxiv_1910_05130
