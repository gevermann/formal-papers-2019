module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh, "Two
   Peculiar Classes of Solvable Systems Featuring 2 Dependent Variables Evolving in
   Discrete-Time via 2 Nonlinearly-Coupled First-Order Recursion Relations", arXiv:1904.02150
   (v1), https://arxiv.org/abs/1904.02150v1, DOI: https://doi.org/10.1080/14029251.2019.1640460.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_02150.Defs
public import Papers.arxiv_1904_02150.CoefficientSystem
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Solvable Double-Root Cubic and Second Main Coupled Discrete-Time Systems

Formalization of the double-root cubic Vieta correspondence (`2Pol3`, `y123x12`, `2Solx12y12`),
radical cubic-root system (`2EvEq3`, Proposition 2.3), second main model (`1xndotk`) with
double-step collapse (`main.tex:327--376`) and sign-product determinism, radical elimination
(`gammaCase2`), and Proposition 2.4 (`main.tex:599--726`) of Calogero and Payandeh
(`arXiv:1904.02150v1`), with literal counterexamples and sharp repairs under standard Lean axioms.

## Main results

* Double-root Vieta & Remark 2.3: `cubicPoly_factorization`, `cubicVieta12_cubicRootFormula`,
  `cubicY3Formula_eq_cubicVieta3_cubicRootFormula`, `cubicPoly_roots_cubicRootFormula`,
  `exists_sign_eq_cubicRootFormula_of_cubicVieta12`, `remark_2_3_literal_counterexample`.
* Prop 2.3 & radical step: `proposition_2_3_literal_counterexample`,
  `cubicRadicalStep_eq_cubicRootFormula`, `proposition_2_3_repaired` (`_of_pos`, `_converse`,
  `_nonvacuity`).
* Model `1xndotk`, `gammaCase2` & Prop 2.4: `cubicStep_two_step`, `cubicStep_traj_sign_prod`,
  `cubicBranchPair_distinct_branches`, `cubicVieta12_cubicStep`,
  `proposition_2_4_literal_counterexample`, `proposition_2_4_repaired` (`_of_pos`, `_converse`),
  `proposition_2_4_distinct_branches`, `proposition_2_4_nonvacuity`.

## Formalization Notes

Literal discrepancies in Remark 2.3 (`2Solx12y12`), Proposition 2.3 (`2EvEq3`), and
Proposition 2.4 (`2Solx12y12`) ($1/2$ vs. $1/3$, omitted $(-1)^n n$, $x_1^2 x_2$ vs.
$x_1(x_1 + 2 x_2)$): see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1904_02150

open Polynomial

/-! ### Internal Helpers -/

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hz, show (2⁻¹ : ℂ) + 2⁻¹ = 1 by norm_num,
      Complex.cpow_one]

private lemma sign_sq {S : ℂ} (hS : IsSign S) : S ^ 2 = 1 := by
  rw [isSign_iff] at hS; rcases hS with rfl | rfl <;> norm_num

private lemma isSign_mul {S T : ℂ} (hS : IsSign S) (hT : IsSign T) : IsSign (S * T) := by
  rw [isSign_iff] at hS hT ⊢; rcases hS with rfl | rfl <;> rcases hT with rfl | rfl <;> norm_num

private lemma neg_one_zpow_sq_eq (k : ℤ) : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num

private lemma neg_one_zpow_mul_self (k : ℤ) : ((-1 : ℂ) ^ k) ^ k = (-1 : ℂ) ^ k := by
  have hev (n : ℤ) : (-1 : ℂ) ^ (2 * n) = 1 := by
    rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  rw [← zpow_mul]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (m + m) * (m + m) = 2 * (2 * m * m) by ring, show m + m = 2 * m by ring, hev, hev]
  · rw [show (2 * m + 1) * (2 * m + 1) = 2 * (2 * m ^ 2 + 2 * m) + 1 by ring,
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), hev, hev]

private lemma eq_sign_mul_sqrt_of_sq_eq {u w : ℂ} (h : u ^ 2 = w) :
    ∃ S : ℂ, IsSign S ∧ u = S * Complex.sqrt w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (complex_sqrt_sq w).symm) with hu | hu
  · exact ⟨1, isSign_one, by simp [hu]⟩
  · exact ⟨-1, isSign_neg_one, by simp [hu]⟩

private lemma zpow_add_one_eq_mul {w : ℂ} {k : ℤ} (h : k ≠ -1 ∨ w ≠ 0) :
    w ^ (k + 1) = w ^ k * w := by
  by_cases hw : w = 0
  · subst hw; rw [zero_zpow _ (by have := h.resolve_right (not_not.mpr rfl); omega), mul_zero]
  · rw [zpow_add₀ hw, zpow_one]

private lemma zpow_two_add_one_eq {w : ℂ} {k : ℤ} (h : k ≠ -1 ∨ w ≠ 0) :
    w ^ (2 * (1 + k)) = w ^ (2 * k) * w ^ 2 := by
  by_cases hw : w = 0
  · subst hw; rw [zero_zpow _ (by have := h.resolve_right (not_not.mpr rfl); omega)]; ring
  · rw [show 2 * (1 + k) = 2 * k + 2 by ring, zpow_add₀ hw, zpow_two]; ring

private lemma isSignSeq_const {S : ℂ} (hS : IsSign S) : IsSignSeq (fun _ ↦ S) :=
  (isSignSeq_iff _).mpr fun _ ↦ hS

/-! ### Double-Root Cubic Vieta Correspondence and Remark 2.3 -/

/-- A monic cubic polynomial with coefficients `cubicVieta12 x` and `cubicVieta3 x` factors as
$(X - x_1)^2 (X - x_2)$ over $\mathbb{C}[X]$. -/
theorem cubicPoly_factorization (x : ℂ × ℂ) :
    cubicPoly (cubicVieta12 x).1 (cubicVieta12 x).2 (cubicVieta3 x) =
      (X - C x.1) ^ 2 * (X - C x.2) := by
  rw [cubicPoly_apply, cubicVieta12_fst, cubicVieta12_snd, cubicVieta3_apply]
  simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]; ring

/-- Evaluating `cubicPoly y1 y2 y3` at $z \in \mathbb{C}$ gives $z^3 + y_1 z^2 + y_2 z + y_3$. -/
theorem cubicPoly_eval (y1 y2 y3 z : ℂ) :
    (cubicPoly y1 y2 y3).eval z = z ^ 3 + y1 * z ^ 2 + y2 * z + y3 := by simp [cubicPoly_apply]

/-- Both $x_1$ and $x_2$ are roots of the double-root cubic determined by `cubicVieta12 x` and
`cubicVieta3 x`, and its formal derivative vanishes at $x_1$. -/
theorem cubicPoly_eval_eq_zero_of_cubicVieta (x : ℂ × ℂ) :
    (cubicPoly (cubicVieta12 x).1 (cubicVieta12 x).2 (cubicVieta3 x)).eval x.1 = 0 ∧
      (cubicPoly (cubicVieta12 x).1 (cubicVieta12 x).2 (cubicVieta3 x)).eval x.2 = 0 ∧
      (derivative (cubicPoly (cubicVieta12 x).1 (cubicVieta12 x).2 (cubicVieta3 x))).eval x.1 =
        0 := by
  refine ⟨by rw [cubicPoly_factorization]; simp, by rw [cubicPoly_factorization]; simp, ?_⟩
  rw [cubicPoly_apply, map_add, map_add, map_add, derivative_X_pow, derivative_C_mul_X_pow,
    derivative_C_mul_X, derivative_C, cubicVieta12_fst, cubicVieta12_snd]
  simp only [Nat.cast_ofNat, eval_add, eval_mul, eval_C, eval_pow, eval_X, add_zero]; ring

/-- The discriminant combination $y_1^2 - 3 y_2$ of `cubicVieta12 x` equals $(x_1 - x_2)^2$. -/
theorem cubicVieta12_disc (x : ℂ × ℂ) :
    (cubicVieta12 x).1 ^ 2 - 3 * (cubicVieta12 x).2 = (x.1 - x.2) ^ 2 := by
  rw [cubicVieta12_fst, cubicVieta12_snd]; ring

/-- For any unit sign $S \in \{+1, -1\}$, `cubicVieta12 (cubicRootFormula S y) = y`. -/
theorem cubicVieta12_cubicRootFormula {S : ℂ} (hS : IsSign S) (y : ℂ × ℂ) :
    cubicVieta12 (cubicRootFormula S y) = y := by
  have hS2 : S ^ 2 = 1 := sign_sq hS
  have hw2 := complex_sqrt_sq (y.1 ^ 2 - 3 * y.2); ext
  · simp only [cubicVieta12_fst, cubicRootFormula_fst, cubicRootFormula_snd]; ring
  · simp only [cubicVieta12_snd, cubicRootFormula_fst, cubicRootFormula_snd]
    linear_combination (-1 / 3 : ℂ) * (S ^ 2 * hw2 + (y.1 ^ 2 - 3 * y.2) * hS2)

/-- For any unit sign $S \in \{+1, -1\}$, `cubicY3Formula (-S) y` agrees with `cubicVieta3` at
`cubicRootFormula S y`. -/
theorem cubicY3Formula_eq_cubicVieta3_cubicRootFormula {S : ℂ} (hS : IsSign S) (y : ℂ × ℂ) :
    cubicY3Formula (-S) y = cubicVieta3 (cubicRootFormula S y) := by
  have hS2 : S ^ 2 = 1 := sign_sq hS
  have hS3 : S ^ 3 = S := by rw [pow_succ, hS2, one_mul]
  have hw2 : Complex.sqrt (y.1 ^ 2 - 3 * y.2) ^ 2 = y.1 ^ 2 - 3 * y.2 := complex_sqrt_sq _
  rw [cubicY3Formula_apply, cubicVieta3_apply, cubicRootFormula_fst, cubicRootFormula_snd]
  have hrhs : -((1 / 3 : ℂ) * (-y.1 - S * Complex.sqrt (y.1 ^ 2 - 3 * y.2))) ^ 2 *
      ((1 / 3 : ℂ) * (-y.1 + 2 * S * Complex.sqrt (y.1 ^ 2 - 3 * y.2))) =
      (y.1 ^ 3 - 3 * y.1 * S ^ 2 * Complex.sqrt (y.1 ^ 2 - 3 * y.2) ^ 2 -
        2 * S ^ 3 * Complex.sqrt (y.1 ^ 2 - 3 * y.2) ^ 3) / 27 := by ring
  rw [hrhs, hS2, hw2, hS3]; ring

/-- For every unit sign $S \in \{+1, -1\}$, `cubicPoly y.1 y.2 (cubicY3Formula (-S) y)` factors
over `cubicRootFormula S y`, vanishes at both roots, and has zero derivative at `.1`. -/
theorem cubicPoly_roots_cubicRootFormula {S : ℂ} (hS : IsSign S) (y : ℂ × ℂ) :
    cubicPoly y.1 y.2 (cubicY3Formula (-S) y) =
        (X - C (cubicRootFormula S y).1) ^ 2 * (X - C (cubicRootFormula S y).2) ∧
      (cubicPoly y.1 y.2 (cubicY3Formula (-S) y)).eval (cubicRootFormula S y).1 = 0 ∧
      (cubicPoly y.1 y.2 (cubicY3Formula (-S) y)).eval (cubicRootFormula S y).2 = 0 ∧
      (derivative (cubicPoly y.1 y.2 (cubicY3Formula (-S) y))).eval
        (cubicRootFormula S y).1 = 0 := by
  have hv12 := cubicVieta12_cubicRootFormula hS y
  have hev := cubicPoly_eval_eq_zero_of_cubicVieta (cubicRootFormula S y)
  have hfac := cubicPoly_factorization (cubicRootFormula S y)
  rw [congrArg Prod.fst hv12, congrArg Prod.snd hv12,
    ← cubicY3Formula_eq_cubicVieta3_cubicRootFormula hS y] at hfac hev
  exact ⟨hfac, hev.1, hev.2.1, hev.2.2⟩

/-- Converse root recovery: if `cubicVieta12 x = y`, then $x = \mathrm{cubicRootFormula}\; S\; y$
for some unit sign $S \in \{+1, -1\}$. -/
theorem exists_sign_eq_cubicRootFormula_of_cubicVieta12 {x y : ℂ × ℂ} (h : cubicVieta12 x = y) :
    ∃ S : ℂ, IsSign S ∧ x = cubicRootFormula S y := by
  have hy1 : -(2 * x.1 + x.2) = y.1 := by simpa only [cubicVieta12_fst] using congrArg Prod.fst h
  have hdisc : (x.2 - x.1) ^ 2 = y.1 ^ 2 - 3 * y.2 := by rw [← h, cubicVieta12_disc]; ring
  rcases eq_sign_mul_sqrt_of_sq_eq hdisc with ⟨S, hS, hdiff⟩
  exact ⟨S, hS, by ext <;> [rw [cubicRootFormula_fst, ← hdiff, ← hy1];
    rw [cubicRootFormula_snd, mul_assoc 2 S _, ← hdiff, ← hy1]] <;> ring⟩

private lemma sqrt_disc_ne_zero {y : ℂ × ℂ} (hdisc : y.1 ^ 2 - 3 * y.2 ≠ 0) :
    Complex.sqrt (y.1 ^ 2 - 3 * y.2) ≠ 0 := fun hw0 ↦
  hdisc (by rw [← complex_sqrt_sq (y.1 ^ 2 - 3 * y.2), hw0]; norm_num)

/-- Whenever $y_1^2 - 3 y_2 \neq 0$, the two branches `cubicRootFormula (±1) y` are distinct. -/
theorem cubicRootFormula_ne_of_disc_ne {y : ℂ × ℂ} (hdisc : y.1 ^ 2 - 3 * y.2 ≠ 0) :
    cubicRootFormula 1 y ≠ cubicRootFormula (-1) y := fun h ↦
  sqrt_disc_ne_zero hdisc (mul_left_cancel₀ (show (-2 / 3 : ℂ) ≠ 0 by norm_num)
    (by have hfst := congrArg Prod.fst h; simp only [cubicRootFormula_fst] at hfst
        linear_combination hfst))

/-- Whenever $y_1^2 - 3 y_2 \neq 0$, the double root and simple root of `cubicRootFormula S y`
are distinct for every unit sign $S$. -/
theorem cubicRootFormula_fst_ne_snd_of_disc_ne {S : ℂ} (hS : IsSign S) {y : ℂ × ℂ}
    (hdisc : y.1 ^ 2 - 3 * y.2 ≠ 0) : (cubicRootFormula S y).1 ≠ (cubicRootFormula S y).2 := by
  intro h; have hS_ne : S ≠ 0 := by rcases (isSign_iff _).mp hS with rfl | rfl <;> norm_num
  simp only [cubicRootFormula_fst, cubicRootFormula_snd] at h
  exact (mul_ne_zero hS_ne (sqrt_disc_ne_zero hdisc)) (by linear_combination -h)

/-- Witness certifying the $1/2$ typographical discrepancy in `cubicRootFormulaPaper` at
$y = (-2, 1) = \mathrm{cubicVieta12}\; (1, 0)$ for both $S = 1$ and $S = -1$. -/
theorem remark_2_3_literal_counterexample :
    cubicVieta12 (1, 0) = (-2, 1) ∧ ((-2 : ℂ) ^ 2 - 3 * 1 ≠ 0) ∧
      cubicVieta12 (cubicRootFormulaPaper 1 (-2, 1)) ≠ (-2, 1) ∧
      cubicVieta12 (cubicRootFormulaPaper (-1) (-2, 1)) ≠ (-2, 1) := by
  refine ⟨by ext <;> simp only [cubicVieta12_fst, cubicVieta12_snd] <;> norm_num, by norm_num,
    fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have h1 := congrArg Prod.fst h
    simp only [cubicVieta12_fst, cubicRootFormulaPaper_fst, cubicRootFormulaPaper_snd] at h1
    norm_num at h1

/-! ### Radical Cubic-Root Evolution and Proposition 2.3 -/

/-- Non-degenerate counterexample certifying that `cubicRadicalStepPaper` fails to satisfy the
Vieta evolution at $\alpha = 1$, $\beta = 1$, $\gamma = 0$, $k = 1$, $q = 2$, $r = 4$, $S = 1$,
and $x_0 = (1, 2)$. -/
theorem proposition_2_3_literal_counterexample :
    let α : ℂ := 1; let β : ℂ := 1; let γ : ℂ := 0
    let k : ℤ := 1; let q : ℤ := 2; let r : ℤ := 4; let x0 : ℂ × ℂ := (1, 2)
    let x1_lit := cubicRadicalStepPaper α β γ 1 k q r x0
    let y1 := coeffSol α β γ k q r (cubicVieta12 x0) 1
    α ≠ 0 ∧ β ≠ 0 ∧ -(2 * x0.1 + x0.2) ≠ 0 ∧ x0.1 ≠ x0.2 ∧
      cubicVieta12 x1_lit ≠ coeffStep α β γ k q r (cubicVieta12 x0) ∧
      x1_lit ≠ cubicRootFormula 1 y1 ∧ x1_lit ≠ cubicRootFormula (-1) y1 := by
  dsimp only
  have hne : cubicVieta12 (cubicRadicalStepPaper 1 1 0 1 1 2 4 (1, 2)) ≠
      coeffStep 1 1 0 1 2 4 (cubicVieta12 (1, 2)) := by
    intro h; have hfst := congrArg Prod.fst h
    simp only [cubicVieta12_fst, cubicRadicalStepPaper_fst, cubicRadicalStepPaper_snd,
      coeffStep_fst] at hfst
    have hsq := congrArg (fun z : ℂ ↦ z ^ 2) (show Complex.sqrt (1 ^ 2 * (-(2 * (1 : ℂ) + 2)) ^
        (2 * ((1 : ℤ) + 1)) - 3 * 1 ^ 2 * 1 ^ 2 * 2 * (-(2 * 1 + 2)) ^ (2 : ℤ) -
        3 * 0 * (-(2 * 1 + 2)) ^ (4 : ℤ)) = -16 by linear_combination 2 * hfst)
    rw [complex_sqrt_sq] at hsq; norm_num at hsq
  have hy1 : coeffSol 1 1 0 1 2 4 (cubicVieta12 (1, 2)) 1 =
      coeffStep 1 1 0 1 2 4 (cubicVieta12 (1, 2)) := by
    have hev := (evolvesBy_iff _ _).mp <| coeffSol_evolvesBy (α := (1 : ℂ)) (β := 1) (γ := 0)
      (k := 1) (q := 2) (r := 4) (y0 := cubicVieta12 (1, 2)) (by norm_num) (by norm_num)
      (by norm_num) (by simp only [cubicVieta12_fst]; norm_num)
    simpa only [coeffSol_zero] using hev 0
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hne, ?_⟩
  constructor <;> exact fun h ↦ hne (by
    rw [h, cubicVieta12_cubicRootFormula (by first | exact isSign_one | exact isSign_neg_one),
      hy1])

private lemma cubicRadicalDelta_radicand_eq (α β γ : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    (coeffStep α β γ k q r (cubicVieta12 x)).1 ^ 2 -
        3 * (coeffStep α β γ k q r (cubicVieta12 x)).2 =
      α ^ 2 * (-(2 * x.1 + x.2)) ^ (2 * (k + 1)) -
        3 * β ^ 2 * (x.1 * (x.1 + 2 * x.2)) * (-(2 * x.1 + x.2)) ^ q -
        3 * γ * (-(2 * x.1 + x.2)) ^ r := by
  simp only [coeffStep_fst, coeffStep_snd, cubicVieta12_fst, cubicVieta12_snd]
  rw [mul_pow, ← zpow_natCast ((-(2 * x.1 + x.2)) ^ (1 + k)) 2, ← zpow_mul]
  rw [show (1 + k) * ((2 : ℕ) : ℤ) = 2 * (k + 1) by push_cast; ring]; ring

/-- `cubicRadicalStep` coincides with `cubicRootFormula S` on `coeffStep`. -/
theorem cubicRadicalStep_eq_cubicRootFormula (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    cubicRadicalStep α β γ S k q r x =
      cubicRootFormula S (coeffStep α β γ k q r (cubicVieta12 x)) := by
  ext <;> simp only [cubicRadicalStep_fst, cubicRadicalStep_snd, cubicRadicalDelta_apply,
    cubicRootFormula_fst, cubicRootFormula_snd, coeffStep_fst, cubicVieta12_fst,
    ← cubicRadicalDelta_radicand_eq, add_comm 1 k] <;> ring

/-- For any unit sign $S \in \{+1, -1\}$, `cubicVieta12 (cubicRadicalStep ...)` evolves by
`coeffStep`. -/
theorem cubicVieta12_cubicRadicalStep (α β γ : ℂ) {S : ℂ} (hS : IsSign S) (k q r : ℤ)
    (x : ℂ × ℂ) :
    cubicVieta12 (cubicRadicalStep α β γ S k q r x) = coeffStep α β γ k q r (cubicVieta12 x) :=
  by rw [cubicRadicalStep_eq_cubicRootFormula, cubicVieta12_cubicRootFormula hS]

private lemma cubicRadical_vieta_evolvesBy {α β γ : ℂ} {k q r : ℤ} {S : ℕ → ℂ}
    {x : ℕ → ℂ × ℂ} (hS : IsSignSeq S)
    (hx : EvolvesBy (fun ℓ ↦ cubicRadicalStep α β γ (S ℓ) k q r) x) :
    EvolvesBy (fun _ ↦ coeffStep α β γ k q r) (fun ℓ ↦ cubicVieta12 (x ℓ)) := by
  rw [evolvesBy_iff] at hx ⊢; rw [isSignSeq_iff] at hS
  intro ℓ; rw [hx ℓ, cubicVieta12_cubicRadicalStep α β γ (hS ℓ) k q r (x ℓ)]

private lemma proposition_2_3_finish {α β γ : ℂ} {k q r : ℤ} {S : ℕ → ℂ} {x0 : ℂ × ℂ}
    {x : ℕ → ℂ × ℂ} (hS : IsSignSeq S)
    (hx : EvolvesBy (fun ℓ ↦ cubicRadicalStep α β γ (S ℓ) k q r) x)
    (hc : EvolvesBy (fun _ ↦ coeffStep α β γ k q r) (coeffSol α β γ k q r (cubicVieta12 x0)))
    (hy_sol : ∀ ℓ, cubicVieta12 (x ℓ) = coeffSol α β γ k q r (cubicVieta12 x0) ℓ) :
    let y := coeffSol α β γ k q r (cubicVieta12 x0)
    (∀ ℓ, cubicVieta12 (x ℓ) = y ℓ) ∧
      (∀ ℓ, x ℓ = cubicRootFormula 1 (y ℓ) ∨ x ℓ = cubicRootFormula (-1) (y ℓ)) ∧
      (∀ ℓ, x (ℓ + 1) = cubicRootFormula (S ℓ) (y (ℓ + 1))) := by
  rw [evolvesBy_iff] at hx hc; rw [isSignSeq_iff] at hS
  have hsucc : ∀ ℓ, x (ℓ + 1) =
      cubicRootFormula (S ℓ) (coeffSol α β γ k q r (cubicVieta12 x0) (ℓ + 1)) := fun ℓ ↦ by
    rw [hx ℓ, cubicRadicalStep_eq_cubicRootFormula, hy_sol ℓ, ← hc ℓ]
  refine ⟨hy_sol, ?_, hsucc⟩
  rintro (_ | n)
  · rcases exists_sign_eq_cubicRootFormula_of_cubicVieta12 (hy_sol 0) with ⟨T, hT, hT_eq⟩
    rcases (isSign_iff _).mp hT with rfl | rfl <;> [exact Or.inl hT_eq; exact Or.inr hT_eq]
  · rcases (isSign_iff _).mp (hS n) with h1 | h1 <;>
      [exact Or.inl (by rw [hsucc n, h1]); exact Or.inr (by rw [hsucc n, h1])]

/-- Repaired closed-form solution of `cubicRadicalStep` for $k \neq 0$, $\alpha \neq 0$,
$\beta \neq 0$, and $-(2 x_1(0) + x_2(0)) \neq 0$. -/
theorem proposition_2_3_repaired {α β : ℂ} (γ : ℂ) {k : ℤ} (q r : ℤ) {S : ℕ → ℂ} {x0 : ℂ × ℂ}
    {x : ℕ → ℂ × ℂ} (hk : k ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hy1 : -(2 * x0.1 + x0.2) ≠ 0)
    (hS : IsSignSeq S) (hx0 : x 0 = x0)
    (hx : EvolvesBy (fun ℓ ↦ cubicRadicalStep α β γ (S ℓ) k q r) x) :
    let y := coeffSol α β γ k q r (cubicVieta12 x0)
    (∀ ℓ, cubicVieta12 (x ℓ) = y ℓ) ∧
      (∀ ℓ, x ℓ = cubicRootFormula 1 (y ℓ) ∨ x ℓ = cubicRootFormula (-1) (y ℓ)) ∧
      (∀ ℓ, x (ℓ + 1) = cubicRootFormula (S ℓ) (y (ℓ + 1))) :=
  proposition_2_3_finish hS hx
    (coeffSol_evolvesBy hk hα hβ (by simpa only [cubicVieta12_fst] using hy1))
    (eq_coeffSol_of_evolvesBy hk hα hβ (by simpa only [cubicVieta12_fst] using hy1)
      (congrArg cubicVieta12 hx0) (cubicRadical_vieta_evolvesBy hS hx))

/-- Positive-$k$ counterpart of `proposition_2_3_repaired` ($k > 0$, $q \ge 0$, $u \ge 0$,
$\beta \neq 0$). -/
theorem proposition_2_3_repaired_of_pos (α : ℂ) {β : ℂ} (γ : ℂ) {k q r : ℤ} {S : ℕ → ℂ}
    {x0 : ℂ × ℂ} {x : ℕ → ℂ × ℂ} (hk : 0 < k) (hq : 0 ≤ q) (hu : 0 ≤ coeffExpU k q r)
    (hβ : β ≠ 0) (hS : IsSignSeq S) (hx0 : x 0 = x0)
    (hx : EvolvesBy (fun ℓ ↦ cubicRadicalStep α β γ (S ℓ) k q r) x) :
    let y := coeffSol α β γ k q r (cubicVieta12 x0)
    (∀ ℓ, cubicVieta12 (x ℓ) = y ℓ) ∧
      (∀ ℓ, x ℓ = cubicRootFormula 1 (y ℓ) ∨ x ℓ = cubicRootFormula (-1) (y ℓ)) ∧
      (∀ ℓ, x (ℓ + 1) = cubicRootFormula (S ℓ) (y (ℓ + 1))) :=
  proposition_2_3_finish hS hx (coeffSol_evolvesBy_of_pos α γ hk hq hu hβ _)
    (eq_coeffSol_of_evolvesBy_of_pos α γ hk hq hu hβ (congrArg cubicVieta12 hx0)
      (cubicRadical_vieta_evolvesBy hS hx))

/-- Explicit trajectory for `cubicRadicalStep` constructed via `coeffSol` and
`cubicRootFormula`. -/
noncomputable def cubicRadicalSol (α β γ : ℂ) (k q r : ℤ) (S : ℕ → ℂ) (x0 : ℂ × ℂ) :
    ℕ → ℂ × ℂ
  | 0 => x0
  | ℓ + 1 => cubicRootFormula (S ℓ) (coeffSol α β γ k q r (cubicVieta12 x0) (ℓ + 1))

@[simp]
theorem cubicRadicalSol_zero (α β γ : ℂ) (k q r : ℤ) (S : ℕ → ℂ) (x0 : ℂ × ℂ) :
    cubicRadicalSol α β γ k q r S x0 0 = x0 := by rfl

@[simp]
theorem cubicRadicalSol_succ (α β γ : ℂ) (k q r : ℤ) (S : ℕ → ℂ) (x0 : ℂ × ℂ) (ℓ : ℕ) :
    cubicRadicalSol α β γ k q r S x0 (ℓ + 1) =
      cubicRootFormula (S ℓ) (coeffSol α β γ k q r (cubicVieta12 x0) (ℓ + 1)) := by rfl

private lemma cubicRadicalSol_evolvesBy_of_coeff {α β γ : ℂ} {k q r : ℤ} {S : ℕ → ℂ}
    {x0 : ℂ × ℂ} (hS : IsSignSeq S)
    (hc : EvolvesBy (fun _ ↦ coeffStep α β γ k q r) (coeffSol α β γ k q r (cubicVieta12 x0))) :
    cubicRadicalSol α β γ k q r S x0 0 = x0 ∧ EvolvesBy
      (fun ℓ ↦ cubicRadicalStep α β γ (S ℓ) k q r) (cubicRadicalSol α β γ k q r S x0) := by
  rw [evolvesBy_iff] at hc; rw [isSignSeq_iff] at hS
  refine ⟨rfl, (evolvesBy_iff _ _).mpr fun ℓ ↦ ?_⟩
  have hv : cubicVieta12 (cubicRadicalSol α β γ k q r S x0 ℓ) =
      coeffSol α β γ k q r (cubicVieta12 x0) ℓ := by
    cases ℓ with
    | zero => exact (coeffSol_zero α β γ k q r (cubicVieta12 x0)).symm
    | succ n => rw [cubicRadicalSol_succ, cubicVieta12_cubicRootFormula (hS n)]
  rw [cubicRadicalSol_succ, cubicRadicalStep_eq_cubicRootFormula, hv, hc ℓ]

/-- Converse to `proposition_2_3_repaired` under $k \neq 0$, $\alpha \neq 0$, $\beta \neq 0$, and
$-(2 x_1(0) + x_2(0)) \neq 0$. -/
theorem proposition_2_3_repaired_converse {α β : ℂ} (γ : ℂ) {k : ℤ} (q r : ℤ) {S : ℕ → ℂ}
    {x0 : ℂ × ℂ} (hk : k ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hy1 : -(2 * x0.1 + x0.2) ≠ 0)
    (hS : IsSignSeq S) :
    cubicRadicalSol α β γ k q r S x0 0 = x0 ∧ EvolvesBy
      (fun ℓ ↦ cubicRadicalStep α β γ (S ℓ) k q r) (cubicRadicalSol α β γ k q r S x0) :=
  cubicRadicalSol_evolvesBy_of_coeff hS
    (coeffSol_evolvesBy hk hα hβ (by simpa only [cubicVieta12_fst] using hy1))

/-- Positive-$k$ converse to `proposition_2_3_repaired_of_pos`. -/
theorem proposition_2_3_repaired_converse_of_pos (α : ℂ) {β : ℂ} (γ : ℂ) {k q r : ℤ}
    {S : ℕ → ℂ} {x0 : ℂ × ℂ} (hk : 0 < k) (hq : 0 ≤ q) (hu : 0 ≤ coeffExpU k q r)
    (hβ : β ≠ 0) (hS : IsSignSeq S) :
    cubicRadicalSol α β γ k q r S x0 0 = x0 ∧ EvolvesBy
      (fun ℓ ↦ cubicRadicalStep α β γ (S ℓ) k q r) (cubicRadicalSol α β γ k q r S x0) :=
  cubicRadicalSol_evolvesBy_of_coeff hS (coeffSol_evolvesBy_of_pos α γ hk hq hu hβ _)

/-- Non-vacuity witness showing all hypotheses of `proposition_2_3_repaired` hold jointly on
$\alpha = 3$, $\beta = 6$, $\gamma = -9$, $k = 1$, $q = 2$, $r = 4$, $S(\ell) = 1$, and
$x_0 = (1, 2)$. -/
theorem proposition_2_3_repaired_nonvacuity :
    ∃ (α β γ : ℂ) (k q r : ℤ) (S : ℕ → ℂ) (x0 : ℂ × ℂ) (x : ℕ → ℂ × ℂ),
      k ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ -(2 * x0.1 + x0.2) ≠ 0 ∧ IsSignSeq S ∧ x 0 = x0 ∧
        EvolvesBy (fun ℓ ↦ cubicRadicalStep α β γ (S ℓ) k q r) x :=
  ⟨3, 6, -9, 1, 2, 4, fun _ ↦ 1, (1, 2),
    Nat.rec (1, 2) (fun _ p ↦ cubicRadicalStep 3 6 (-9) 1 1 2 4 p),
    by norm_num, by norm_num, by norm_num, by norm_num,
    isSignSeq_const isSign_one, rfl, (evolvesBy_iff _ _).mpr fun _ ↦ rfl⟩

/-! ### Second Main Model, Double-Step Formula, and Sign-Product Determinism -/

/-- Unconditional two-step iteration identity for `cubicStep` whenever $k \ge 0$ or
$2 x_1 + x_2 \neq 0$. -/
theorem cubicStep_two_step_eq (a b S0 S1 : ℂ) {k : ℤ} {x : ℂ × ℂ}
    (hkx : 0 ≤ k ∨ 2 * x.1 + x.2 ≠ 0) :
    cubicStep a b S1 k (cubicStep a b S0 k x) =
      ((-1 : ℂ) ^ k * 3 ^ (k + 1) * a ^ k * (2 * x.1 + x.2) ^ (k * (k + 2)) *
         (a ^ 2 * (2 * x.1 + x.2) + S0 * S1 * b ^ 2 * (x.1 - x.2)),
       (-1 : ℂ) ^ k * 3 ^ (k + 1) * a ^ k * (2 * x.1 + x.2) ^ (k * (k + 2)) *
         (a ^ 2 * (2 * x.1 + x.2) - 2 * (S0 * S1) * b ^ 2 * (x.1 - x.2))) := by
  set w := 2 * x.1 + x.2; set d := x.1 - x.2
  have hw_step : w ^ k * w = w ^ (k + 1) :=
    (zpow_add_one_eq_mul (hkx.elim (fun hk ↦ Or.inl (by omega)) Or.inr)).symm
  have hw_iter : (w ^ (k + 1)) ^ k * w ^ k = w ^ (k * (k + 2)) := by
    rcases hkx with hk | hw
    · lift k to ℕ using hk
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        show (k : ℤ) * ((k : ℤ) + 2) = ((k * (k + 2) : ℕ) : ℤ) by push_cast; ring]
      simp only [zpow_natCast]
      rw [← pow_mul, ← pow_add, show (k + 1) * k + k = k * (k + 2) by ring]
    · rw [← zpow_mul, ← zpow_add₀ hw]; congr 1; ring
  have h1sum : 2 * (cubicStep a b S0 k x).1 + (cubicStep a b S0 k x).2 =
      3 * (-1 : ℂ) ^ k * a * w ^ (k + 1) := by rw [cubicStep_fst, cubicStep_snd, ← hw_step]; ring
  have h1diff : (cubicStep a b S0 k x).1 - (cubicStep a b S0 k x).2 =
      -3 * S0 * b * w ^ k * d := by rw [cubicStep_fst, cubicStep_snd]; ring
  have hpref : (3 * (-1 : ℂ) ^ k * a * w ^ (k + 1)) ^ k =
      3 ^ k * (-1 : ℂ) ^ k * a ^ k * (w ^ (k + 1)) ^ k := by
    rw [mul_zpow, mul_zpow, mul_zpow, neg_one_zpow_mul_self]
  have hL : ∀ c : ℂ, 3 ^ k * (-1 : ℂ) ^ k * a ^ k * (w ^ (k + 1)) ^ k *
      ((-1 : ℂ) ^ k * a * (3 * (-1 : ℂ) ^ k * a * w ^ (k + 1)) +
        c * S1 * b * (-3 * S0 * b * w ^ k * d)) =
      (-1 : ℂ) ^ k * 3 ^ (k + 1) * a ^ k * w ^ (k * (k + 2)) *
        (a ^ 2 * w - c * (S0 * S1) * b ^ 2 * d) := fun c ↦ by
    have h1 : (-1 : ℂ) ^ k * a * (3 * (-1 : ℂ) ^ k * a * w ^ (k + 1)) =
        (-1 : ℂ) ^ k * a * (3 * (-1 : ℂ) ^ k * a * (w ^ k * w)) := by rw [hw_step]
    rw [h1]
    calc _ = (-1 : ℂ) ^ k * (3 ^ k * 3) * a ^ k * ((w ^ (k + 1)) ^ k * w ^ k) *
        (((-1 : ℂ) ^ k) ^ 2 * a ^ 2 * w - c * (S0 * S1) * b ^ 2 * d) := by ring
      _ = _ := by
        rw [show (3 : ℂ) ^ k * 3 = 3 ^ (k + 1) by rw [zpow_add₀ (by norm_num), zpow_one],
          hw_iter, neg_one_zpow_sq_eq, one_mul]
  ext
  · rw [cubicStep_fst, h1sum, h1diff, hpref]; simpa using hL (-1)
  · rw [cubicStep_snd, h1sum, h1diff, hpref]; simpa using hL 2

/-- Signed two-step iteration formula for `cubicStep`: consecutive steps depend on the unit
signs $S_0, S_1$ only through the unit sign $S_0 S_1$. -/
theorem cubicStep_two_step (a b : ℂ) {S0 S1 : ℂ} (hS0 : IsSign S0) (hS1 : IsSign S1) {k : ℤ}
    {x : ℂ × ℂ} (hkx : 0 ≤ k ∨ 2 * x.1 + x.2 ≠ 0) :
    cubicStep a b S1 k (cubicStep a b S0 k x) =
      ((-1 : ℂ) ^ k * 3 ^ (k + 1) * a ^ k * (2 * x.1 + x.2) ^ (k * (k + 2)) *
         (a ^ 2 * (2 * x.1 + x.2) + S0 * S1 * b ^ 2 * (x.1 - x.2)),
       (-1 : ℂ) ^ k * 3 ^ (k + 1) * a ^ k * (2 * x.1 + x.2) ^ (k * (k + 2)) *
         (a ^ 2 * (2 * x.1 + x.2) - 2 * (S0 * S1) * b ^ 2 * (x.1 - x.2))) ∧
      IsSign (S0 * S1) :=
  ⟨cubicStep_two_step_eq a b S0 S1 hkx, isSign_mul hS0 hS1⟩

/-- Sign-independent recurrence for $w(\ell) = 2 x_1(\ell) + x_2(\ell)$ along `cubicStep`. -/
noncomputable def cubicSumSeq (a : ℂ) (k : ℤ) (w0 : ℂ) : ℕ → ℂ
  | 0 => w0
  | ℓ + 1 => 3 * (-1 : ℂ) ^ k * a * (cubicSumSeq a k w0 ℓ) ^ k * cubicSumSeq a k w0 ℓ

@[simp] theorem cubicSumSeq_zero (a : ℂ) (k : ℤ) (w0 : ℂ) : cubicSumSeq a k w0 0 = w0 := by rfl

@[simp]
theorem cubicSumSeq_succ (a : ℂ) (k : ℤ) (w0 : ℂ) (ℓ : ℕ) :
    cubicSumSeq a k w0 (ℓ + 1) =
      3 * (-1 : ℂ) ^ k * a * (cubicSumSeq a k w0 ℓ) ^ k * cubicSumSeq a k w0 ℓ := by rfl

/-- Sign-independent base factor for $d(\ell) = x_1(\ell) - x_2(\ell)$ along `cubicStep`. -/
noncomputable def cubicDiffBase (a b : ℂ) (k : ℤ) (w0 d0 : ℂ) : ℕ → ℂ
  | 0 => d0
  | ℓ + 1 => -3 * b * (cubicSumSeq a k w0 ℓ) ^ k * cubicDiffBase a b k w0 d0 ℓ

@[simp]
theorem cubicDiffBase_zero (a b : ℂ) (k : ℤ) (w0 d0 : ℂ) :
    cubicDiffBase a b k w0 d0 0 = d0 := by rfl

@[simp]
theorem cubicDiffBase_succ (a b : ℂ) (k : ℤ) (w0 d0 : ℂ) (ℓ : ℕ) :
    cubicDiffBase a b k w0 d0 (ℓ + 1) =
      -3 * b * (cubicSumSeq a k w0 ℓ) ^ k * cubicDiffBase a b k w0 d0 ℓ := by rfl

/-- Ordered root pair determined by a cumulative sign $\sigma \in \{+1, -1\}$ via `cubicSumSeq`
and `cubicDiffBase`. -/
noncomputable def cubicBranchPair (a b : ℂ) (k : ℤ) (x0 : ℂ × ℂ) (σ : ℂ) (ℓ : ℕ) : ℂ × ℂ :=
  ((1 / 3 : ℂ) * (cubicSumSeq a k (2 * x0.1 + x0.2) ℓ +
      σ * cubicDiffBase a b k (2 * x0.1 + x0.2) (x0.1 - x0.2) ℓ),
   (1 / 3 : ℂ) * (cubicSumSeq a k (2 * x0.1 + x0.2) ℓ -
      2 * (σ * cubicDiffBase a b k (2 * x0.1 + x0.2) (x0.1 - x0.2) ℓ)))

@[simp]
theorem cubicBranchPair_fst (a b : ℂ) (k : ℤ) (x0 : ℂ × ℂ) (σ : ℂ) (ℓ : ℕ) :
    (cubicBranchPair a b k x0 σ ℓ).1 =
      (1 / 3 : ℂ) * (cubicSumSeq a k (2 * x0.1 + x0.2) ℓ +
        σ * cubicDiffBase a b k (2 * x0.1 + x0.2) (x0.1 - x0.2) ℓ) := by rfl

@[simp]
theorem cubicBranchPair_snd (a b : ℂ) (k : ℤ) (x0 : ℂ × ℂ) (σ : ℂ) (ℓ : ℕ) :
    (cubicBranchPair a b k x0 σ ℓ).2 =
      (1 / 3 : ℂ) * (cubicSumSeq a k (2 * x0.1 + x0.2) ℓ -
        2 * (σ * cubicDiffBase a b k (2 * x0.1 + x0.2) (x0.1 - x0.2) ℓ)) := by rfl

/-- Sign-product determinism for `cubicStep`: along any evolution under a sign sequence $S$,
$2 x_1(\ell) + x_2(\ell)$ is sign-independent, $x_1(\ell) - x_2(\ell)$ scales by
$\prod_{j < \ell} S(j)$, and $x(\ell)$ takes at most two pairs corresponding to
$\prod_{j < \ell} S(j) \in \{+1, -1\}$. -/
theorem cubicStep_traj_sign_prod (a b : ℂ) (k : ℤ) {S : ℕ → ℂ} {x0 : ℂ × ℂ} {x : ℕ → ℂ × ℂ}
    (hS : IsSignSeq S) (hx0 : x 0 = x0)
    (hx : EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) x) (ℓ : ℕ) :
    2 * (x ℓ).1 + (x ℓ).2 = cubicSumSeq a k (2 * x0.1 + x0.2) ℓ ∧
      (x ℓ).1 - (x ℓ).2 =
        (∏ j ∈ Finset.range ℓ, S j) *
          cubicDiffBase a b k (2 * x0.1 + x0.2) (x0.1 - x0.2) ℓ ∧
      IsSign (∏ j ∈ Finset.range ℓ, S j) ∧
      x ℓ = cubicBranchPair a b k x0 (∏ j ∈ Finset.range ℓ, S j) ℓ ∧
      (x ℓ = cubicBranchPair a b k x0 1 ℓ ∨ x ℓ = cubicBranchPair a b k x0 (-1) ℓ) := by
  rw [evolvesBy_iff] at hx; rw [isSignSeq_iff] at hS
  have hwd : ∀ n, 2 * (x n).1 + (x n).2 = cubicSumSeq a k (2 * x0.1 + x0.2) n ∧
      (x n).1 - (x n).2 =
        (∏ j ∈ Finset.range n, S j) * cubicDiffBase a b k (2 * x0.1 + x0.2) (x0.1 - x0.2) n ∧
      IsSign (∏ j ∈ Finset.range n, S j) := fun n ↦ by
    induction n with
    | zero => exact ⟨by simp [hx0], by simp [hx0], isSign_one⟩
    | succ m ih =>
      rcases ih with ⟨ihw, ihd, ihs⟩
      exact ⟨by rw [hx m, cubicStep_fst, cubicStep_snd, ihw, cubicSumSeq_succ]; ring,
        by rw [hx m, cubicStep_fst, cubicStep_snd, Finset.prod_range_succ, ihw, ihd,
          cubicDiffBase_succ]; ring,
        by rw [Finset.prod_range_succ]; exact isSign_mul ihs (hS m)⟩
  rcases hwd ℓ with ⟨hw, hd, hs⟩
  have hpair : x ℓ = cubicBranchPair a b k x0 (∏ j ∈ Finset.range ℓ, S j) ℓ := by
    ext <;> [rw [cubicBranchPair_fst, ← hw, ← hd]; rw [cubicBranchPair_snd, ← hw, ← hd]] <;> ring
  refine ⟨hw, hd, hs, hpair, ?_⟩
  rcases (isSign_iff _).mp hs with h1 | h1 <;>
    [exact Or.inl (by rw [hpair, h1]); exact Or.inr (by rw [hpair, h1])]

/-- Distinctness of the two Section 1 branches `cubicBranchPair a b k x0 (±1)` for all $\ell \ge 1$
when $b \neq 0$, $x_1(0) \neq x_2(0)$, and $k =
  0$ or ($a \neq 0$ and $2 x_1(0) + x_2(0) \neq 0$). -/
theorem cubicBranchPair_distinct_branches {a b : ℂ} {k : ℤ} {x0 : ℂ × ℂ}
    (hb : b ≠ 0) (hdiff : x0.1 ≠ x0.2) (hka : k = 0 ∨ (a ≠ 0 ∧ 2 * x0.1 + x0.2 ≠ 0)) :
    let xPos : ℕ → ℂ × ℂ := fun ℓ ↦ cubicBranchPair a b k x0 1 ℓ
    let xNeg : ℕ → ℂ × ℂ := fun ℓ ↦ if ℓ = 0 then x0 else cubicBranchPair a b k x0 (-1) ℓ
    xPos 0 = x0 ∧ xNeg 0 = x0 ∧
      (∃ S : ℕ → ℂ, IsSignSeq S ∧ EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) xPos) ∧
      (∃ S : ℕ → ℂ, IsSignSeq S ∧ EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) xNeg) ∧
      (∀ ℓ, 1 ≤ ℓ → xPos ℓ ≠ xNeg ℓ) := by
  intro xPos xNeg
  have hxPos0 : xPos 0 = x0 := by
    ext <;> simp only [xPos, cubicBranchPair_fst, cubicBranchPair_snd, cubicSumSeq_zero,
      cubicDiffBase_zero] <;> ring
  let uPos : ℕ → ℂ × ℂ := Nat.rec x0 (fun _ p ↦ cubicStep a b 1 k p)
  have huPos_ev : EvolvesBy (fun _ ↦ cubicStep a b 1 k) uPos :=
    (evolvesBy_iff _ _).mpr fun _ ↦ rfl
  have huPos_eq : uPos = xPos := by
    funext ℓ
    have h4 :=
      (cubicStep_traj_sign_prod a b k (x0 :=
        x0) (isSignSeq_const isSign_one) rfl huPos_ev ℓ).2.2.2.1
    simpa only [Finset.prod_const_one] using h4
  let Sneg : ℕ → ℂ := fun ℓ ↦ if ℓ = 0 then -1 else 1
  have hSneg : IsSignSeq Sneg :=
    (isSignSeq_iff _).mpr fun ℓ ↦ by dsimp only [Sneg]; split_ifs <;>
      [exact isSign_neg_one; exact isSign_one]
  have hprod_neg : ∀ n, ∏ j ∈ Finset.range (n + 1), Sneg j = -1 := fun n ↦ by
    induction n with
    | zero => simp [Sneg]
    | succ m ih => rw [Finset.prod_range_succ, ih]; simp [Sneg]
  let uNeg : ℕ → ℂ × ℂ := Nat.rec x0 (fun ℓ p ↦ cubicStep a b (Sneg ℓ) k p)
  have huNeg_ev : EvolvesBy (fun ℓ ↦ cubicStep a b (Sneg ℓ) k) uNeg :=
    (evolvesBy_iff _ _).mpr fun _ ↦ rfl
  have huNeg_eq : uNeg = xNeg := by
    funext ℓ; cases ℓ with
    | zero => rfl
    | succ n =>
      have h4 := (cubicStep_traj_sign_prod a b k (x0 := x0) hSneg rfl huNeg_ev (n + 1)).2.2.2.1
      rw [hprod_neg n] at h4; exact h4
  have hsum_zpow_ne : ∀ ℓ, (cubicSumSeq a k (2 * x0.1 + x0.2) ℓ) ^ k ≠ 0 := by
    rcases hka with rfl | ⟨ha, hw0⟩
    · intro ℓ; simp
    · have hw_ne : ∀ ℓ, cubicSumSeq a k (2 * x0.1 + x0.2) ℓ ≠ 0 := fun ℓ ↦ by
        induction ℓ with
        | zero => simpa only [cubicSumSeq_zero] using hw0
        | succ n ih =>
          rw [cubicSumSeq_succ]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
            (zpow_ne_zero k (by norm_num))) ha) (zpow_ne_zero k ih)) ih
      exact fun ℓ ↦ zpow_ne_zero k (hw_ne ℓ)
  have hdiff_ne : ∀ ℓ, cubicDiffBase a b k (2 * x0.1 + x0.2) (x0.1 - x0.2) ℓ ≠ 0 := fun ℓ ↦ by
    induction ℓ with
    | zero => simpa only [cubicDiffBase_zero] using sub_ne_zero.mpr hdiff
    | succ n ih =>
      rw [cubicDiffBase_succ]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) (hsum_zpow_ne n)) ih
  refine ⟨hxPos0, rfl, ⟨fun _ ↦ 1, isSignSeq_const isSign_one, huPos_eq ▸ huPos_ev⟩,
    ⟨Sneg, hSneg, huNeg_eq ▸ huNeg_ev⟩, ?_⟩
  rintro (_ | n) hℓ
  · omega
  · intro heq
    have hd := congrArg (fun p : ℂ × ℂ ↦ p.1 - p.2) heq
    simp only [xPos, xNeg, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      cubicBranchPair_fst, cubicBranchPair_snd] at hd
    exact mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) (hdiff_ne (n + 1)) (by linear_combination hd)

/-! ### Radical Elimination (`gammaCase2`) and Proposition 2.4 -/

/-- Under $q = 2k$, $r = 2(1+k)$, $\alpha = 3a$, $\beta = 3b$, $\gamma = 3(a^2 - b^2)$ and
$(k, 2 x_1 + x_2) \neq (-1, 0)$, the radicand in `cubicRadicalDelta` is a perfect square. -/
theorem cubicRadicalStep_radicand_spec_sq (a b : ℂ) {k : ℤ} {x : ℂ × ℂ}
    (hkx : k ≠ -1 ∨ 2 * x.1 + x.2 ≠ 0) :
    (3 * a) ^ 2 * (-(2 * x.1 + x.2)) ^ (2 * (k + 1)) -
        3 * (3 * b) ^ 2 * (x.1 * (x.1 + 2 * x.2)) * (-(2 * x.1 + x.2)) ^ (2 * k) -
        3 * (3 * (a ^ 2 - b ^ 2)) * (-(2 * x.1 + x.2)) ^ (2 * (1 + k)) =
      (3 * b * (-(2 * x.1 + x.2)) ^ k * (x.1 - x.2)) ^ 2 := by
  have h2 : ((-(2 * x.1 + x.2)) ^ k) ^ 2 = (-(2 * x.1 + x.2)) ^ (2 * k) := by
    rw [← zpow_natCast ((-(2 * x.1 + x.2)) ^ k) 2, ← zpow_mul]; congr 1; push_cast; ring
  rw [show 2 * (k + 1) = 2 * (1 + k) by ring,
    zpow_two_add_one_eq (hkx.elim Or.inl (fun hw ↦ Or.inr (neg_ne_zero.mpr hw)))]
  simp only [mul_pow]; rw [h2]; ring

private lemma cubicRadicalDelta_spec_eq_sign_mul (a b : ℂ) {k : ℤ} {x : ℂ × ℂ}
    (hkx : k ≠ -1 ∨ 2 * x.1 + x.2 ≠ 0) :
    ∃ T : ℂ, IsSign T ∧
      cubicRadicalDelta (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (2 * k) (2 * (1 + k)) x =
        T * (3 * b * (2 * x.1 + x.2) ^ k * (x.1 - x.2)) := by
  have hsq : (3 * b * (2 * x.1 + x.2) ^ k * (x.1 - x.2)) ^ 2 =
      (3 * a) ^ 2 * (-(2 * x.1 + x.2)) ^ (2 * (k + 1)) -
        3 * (3 * b) ^ 2 * (x.1 * (x.1 + 2 * x.2)) * (-(2 * x.1 + x.2)) ^ (2 * k) -
        3 * (3 * (a ^ 2 - b ^ 2)) * (-(2 * x.1 + x.2)) ^ (2 * (1 + k)) := by
    rw [cubicRadicalStep_radicand_spec_sq a b hkx, neg_zpow_eq_sign_mul]
    simp only [mul_pow]; rw [neg_one_zpow_sq_eq]; ring
  rcases eq_sign_mul_sqrt_of_sq_eq hsq with ⟨T, hT, hT_eq⟩
  refine ⟨T, hT, ?_⟩
  rw [cubicRadicalDelta_apply, ← one_mul (Complex.sqrt _), ← sign_sq hT, sq, mul_assoc, ← hT_eq]

private lemma neg_zpow_succ_eq {w : ℂ} {k : ℤ} (h : k ≠ -1 ∨ w ≠ 0) :
    (-w) ^ (k + 1) = -(-1 : ℂ) ^ k * (w ^ k * w) := by
  rw [neg_zpow_eq_sign_mul, zpow_add₀ (by norm_num), zpow_one, zpow_add_one_eq_mul h]; ring

/-- Forward radical elimination away from $(k, 2 x_1 + x_2) = (-1, 0)$. -/
theorem exists_sign_cubicRadicalStep_eq_cubicStep (a b : ℂ) {S : ℂ} (hS : IsSign S) {k : ℤ}
    {x : ℂ × ℂ} (hkx : k ≠ -1 ∨ 2 * x.1 + x.2 ≠ 0) :
    ∃ S' : ℂ, IsSign S' ∧
      cubicRadicalStep (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) S k (2 * k) (2 * (1 + k)) x =
        cubicStep a b S' k x := by
  rcases cubicRadicalDelta_spec_eq_sign_mul a b hkx with ⟨T, hT, hΔ⟩
  refine ⟨S * T, isSign_mul hS hT, ?_⟩
  ext <;> simp only [cubicRadicalStep_fst, cubicRadicalStep_snd, cubicStep_fst, cubicStep_snd,
    hΔ, neg_zpow_succ_eq hkx] <;> ring

/-- Converse radical elimination away from $(k, 2 x_1 + x_2) = (-1, 0)$. -/
theorem exists_sign_cubicStep_eq_cubicRadicalStep (a b : ℂ) {S' : ℂ} (hS' : IsSign S') {k : ℤ}
    {x : ℂ × ℂ} (hkx : k ≠ -1 ∨ 2 * x.1 + x.2 ≠ 0) :
    ∃ S : ℂ, IsSign S ∧
      cubicStep a b S' k x =
        cubicRadicalStep (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) S k (2 * k) (2 * (1 + k)) x := by
  rcases cubicRadicalDelta_spec_eq_sign_mul a b hkx with ⟨T, hT, hΔ⟩
  refine ⟨S' * T, isSign_mul hS' hT, ?_⟩; ext
  · simp only [cubicStep_fst, cubicRadicalStep_fst, hΔ, neg_zpow_succ_eq hkx]
    linear_combination S' * b * (2 * x.1 + x.2) ^ k * (x.1 - x.2) * sign_sq hT
  · simp only [cubicStep_snd, cubicRadicalStep_snd, hΔ, neg_zpow_succ_eq hkx]
    linear_combination -2 * S' * b * (2 * x.1 + x.2) ^ k * (x.1 - x.2) * sign_sq hT

/-- Induced Vieta step for `cubicStep` whenever $S \in \{+1, -1\}$ and
$(k, 2 x_1 + x_2) \neq (-1, 0)$. -/
theorem cubicVieta12_cubicStep (a b : ℂ) {S : ℂ} (hS : IsSign S) {k : ℤ} {x : ℂ × ℂ}
    (hkx : k ≠ -1 ∨ 2 * x.1 + x.2 ≠ 0) :
    cubicVieta12 (cubicStep a b S k x) =
      coeffStep (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (2 * k) (2 * (1 + k))
        (cubicVieta12 x) := by
  rcases exists_sign_cubicStep_eq_cubicRadicalStep a b hS hkx with ⟨T, hT, heq⟩
  rw [heq, cubicVieta12_cubicRadicalStep _ _ _ hT]

/-- Non-degenerate witness certifying that `cubicRootFormulaPaper` fails for `cubicStep` at
$a = 1$, $b = 2$, $k = 1$, $S = 1$, and $x_0 = (1, 2)$. -/
theorem proposition_2_4_literal_counterexample :
    let a : ℂ := 1; let b : ℂ := 2; let k : ℤ := 1; let x0 : ℂ × ℂ := (1, 2)
    let x1 := cubicStep a b 1 k x0
    let y1 := coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0) 1
    a ≠ 0 ∧ b ≠ 0 ∧ (a / b) ^ 2 ≠ 1 ∧ 2 * x0.1 + x0.2 ≠ 0 ∧ x0.1 ≠ x0.2 ∧
      x1 ≠ cubicRootFormulaPaper 1 y1 ∧ x1 ≠ cubicRootFormulaPaper (-1) y1 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun h ↦ ?_,
    fun h ↦ ?_⟩ <;>
  · have hsum := congrArg (fun p : ℂ × ℂ ↦ 2 * p.1 + p.2) h
    simp only [cubicStep_fst, cubicStep_snd, cubicRootFormulaPaper_fst, cubicRootFormulaPaper_snd,
      coeffSolSpec_fst, coeffSolY1_apply, cubicVieta12_fst] at hsum
    ring_nf at hsum; norm_num at hsum

private lemma div_three_sq_ne {a b : ℂ} (hab : (a / b) ^ 2 ≠ 1) : (3 * a / (3 * b)) ^ 2 ≠ 1 := by
  rwa [mul_div_mul_left a b (by norm_num)]

private lemma coeffStep_cubic_disc_eq (a b : ℂ) {k : ℤ} {y : ℂ × ℂ} (hky : k ≠ -1 ∨ y.1 ≠ 0) :
    let y' := coeffStep (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (2 * k) (2 * (1 + k)) y
    y'.1 ^ 2 - 3 * y'.2 = 9 * b ^ 2 * y.1 ^ (2 * k) * (y.1 ^ 2 - 3 * y.2) := by
  simp only [coeffStep_fst, coeffStep_snd]
  have hexp1 : (y.1 ^ (1 + k)) ^ 2 = y.1 ^ (2 * (1 + k)) := by
    rw [← zpow_natCast (y.1 ^ (1 + k)) 2, ← zpow_mul]; congr 1; push_cast; ring
  rw [mul_pow, hexp1, zpow_two_add_one_eq hky]; ring

private lemma coeffSolSpec_cubic_first_ne {a b : ℂ} {k : ℤ} {x0 : ℂ × ℂ} (ha : a ≠ 0)
    (hw0 : 2 * x0.1 + x0.2 ≠ 0) (ℓ : ℕ) :
    (coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0) ℓ).1 ≠ 0 := by
  rw [coeffSolSpec_fst, coeffSolY1_apply, cubicVieta12_fst]
  exact mul_ne_zero (zpow_ne_zero _ (mul_ne_zero (by norm_num) ha))
    (zpow_ne_zero _ (neg_ne_zero.mpr hw0))

private lemma coeffSolSpec_cubic_disc_ne {a b : ℂ} {k : ℤ} {x0 : ℂ × ℂ} (hk : k ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : (a / b) ^ 2 ≠ 1) (hw0 : 2 * x0.1 + x0.2 ≠ 0) (hdiff : x0.1 ≠ x0.2)
    (ℓ : ℕ) :
    let y := coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0) ℓ
    y.1 ^ 2 - 3 * y.2 ≠ 0 := by
  have hev := (evolvesBy_iff _ _).mp <| coeffSolSpec_evolvesBy (γ := 3 * (a ^ 2 - b ^ 2)) hk
    (mul_ne_zero (by norm_num) ha) (mul_ne_zero (by norm_num) hb)
    (by rw [cubicVieta12_fst]; exact neg_ne_zero.mpr hw0) (div_three_sq_ne hab)
  dsimp only; induction ℓ with
  | zero => rw [coeffSolSpec_zero, cubicVieta12_disc]; exact pow_ne_zero 2 (sub_ne_zero.mpr hdiff)
  | succ n ih =>
    have hy1_ne := coeffSolSpec_cubic_first_ne (b := b) (k := k) ha hw0 n
    rw [hev n, coeffStep_cubic_disc_eq a b (Or.inr hy1_ne)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb))
      (zpow_ne_zero _ hy1_ne)) ih

private lemma branches_of_vieta_eq {x y : ℕ → ℂ × ℂ} (h : ∀ ℓ, cubicVieta12 (x ℓ) = y ℓ) :
    ∀ ℓ, x ℓ = cubicRootFormula 1 (y ℓ) ∨ x ℓ = cubicRootFormula (-1) (y ℓ) := by
  intro ℓ; rcases exists_sign_eq_cubicRootFormula_of_cubicVieta12 (h ℓ) with ⟨T, hT, hT_eq⟩
  rcases (isSign_iff _).mp hT with rfl | rfl <;> [exact Or.inl hT_eq; exact Or.inr hT_eq]

private lemma cubicStep_vieta_evolvesBy {a b : ℂ} {k : ℤ} {S : ℕ → ℂ} {x : ℕ → ℂ × ℂ}
    (hS : IsSignSeq S) (hx : EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) x)
    (hkx : ∀ ℓ, k ≠ -1 ∨ 2 * (x ℓ).1 + (x ℓ).2 ≠ 0) :
    EvolvesBy (fun _ ↦ coeffStep (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (2 * k) (2 * (1 + k)))
      (fun ℓ ↦ cubicVieta12 (x ℓ)) := by
  rw [evolvesBy_iff] at hx ⊢; rw [isSignSeq_iff] at hS
  intro ℓ; rw [hx ℓ, cubicVieta12_cubicStep a b (hS ℓ) (hkx ℓ)]

/-- Repaired closed-form solution of `cubicStep` under $k \neq 0$, $a \neq 0$, $b \neq 0$,
$(a / b)^2 \neq 1$, and $2 x_1(0) + x_2(0) \neq 0$, with root and branch distinctness when
$x_1(0) \neq x_2(0)$. -/
theorem proposition_2_4_repaired {a b : ℂ} {k : ℤ} {S : ℕ → ℂ} {x0 : ℂ × ℂ} {x : ℕ → ℂ × ℂ}
    (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : (a / b) ^ 2 ≠ 1) (hw0 : 2 * x0.1 + x0.2 ≠ 0)
    (hS : IsSignSeq S) (hx0 : x 0 = x0) (hx : EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) x) :
    let y := coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0)
    (∀ ℓ, cubicVieta12 (x ℓ) = y ℓ) ∧
      (∀ ℓ, x ℓ = cubicRootFormula 1 (y ℓ) ∨ x ℓ = cubicRootFormula (-1) (y ℓ)) ∧
      (x0.1 ≠ x0.2 → ∀ ℓ, (y ℓ).1 ^ 2 - 3 * (y ℓ).2 ≠ 0 ∧ (x ℓ).1 ≠ (x ℓ).2 ∧
        cubicRootFormula 1 (y ℓ) ≠ cubicRootFormula (-1) (y ℓ)) := by
  have hw_all : ∀ ℓ, 2 * (x ℓ).1 + (x ℓ).2 ≠ 0 := fun ℓ ↦ by
    induction ℓ with
    | zero => simpa only [hx0] using hw0
    | succ n ih =>
      rw [(evolvesBy_iff _ _).mp hx n, cubicStep_fst, cubicStep_snd, show 2 * ((2 * (x n).1 +
          (x n).2) ^ k * ((-1 : ℂ) ^ k * a * (2 * (x n).1 + (x n).2) - S n * b * ((x n).1 -
          (x n).2))) + (2 * (x n).1 + (x n).2) ^ k * ((-1 : ℂ) ^ k * a * (2 * (x n).1 +
          (x n).2) + 2 * S n * b * ((x n).1 - (x n).2)) = 3 * (-1 : ℂ) ^ k * a *
          (2 * (x n).1 + (x n).2) ^ k * (2 * (x n).1 + (x n).2) by ring]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (zpow_ne_zero k (by norm_num))) ha) (zpow_ne_zero _ ih)) ih
  have hy_sol := eq_coeffSolSpec_of_evolvesBy hk (mul_ne_zero (by norm_num) ha)
    (mul_ne_zero (by norm_num) hb) (by rw [cubicVieta12_fst]; exact neg_ne_zero.mpr hw0)
    (div_three_sq_ne hab) (congrArg cubicVieta12 hx0)
    (cubicStep_vieta_evolvesBy hS hx fun ℓ ↦ Or.inr (hw_all ℓ))
  have hbranch := branches_of_vieta_eq hy_sol
  refine ⟨hy_sol, hbranch, fun hdiff ℓ ↦ ?_⟩
  have hdisc := coeffSolSpec_cubic_disc_ne hk ha hb hab hw0 hdiff ℓ
  refine ⟨hdisc, ?_, cubicRootFormula_ne_of_disc_ne hdisc⟩
  rcases hbranch ℓ with h1 | h1 <;> rw [h1]
  · exact cubicRootFormula_fst_ne_snd_of_disc_ne isSign_one hdisc
  · exact cubicRootFormula_fst_ne_snd_of_disc_ne isSign_neg_one hdisc

/-- Positive-$k$ counterpart of `proposition_2_4_repaired` ($k > 0$, $b \neq 0$,
$(a / b)^2 \neq 1$). -/
theorem proposition_2_4_repaired_of_pos (a : ℂ) {b : ℂ} {k : ℤ} {S : ℕ → ℂ} {x0 : ℂ × ℂ}
    {x : ℕ → ℂ × ℂ} (hk : 0 < k) (hb : b ≠ 0) (hab : (a / b) ^ 2 ≠ 1) (hS : IsSignSeq S)
    (hx0 : x 0 = x0) (hx : EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) x) :
    let y := coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0)
    (∀ ℓ, cubicVieta12 (x ℓ) = y ℓ) ∧
      (∀ ℓ, x ℓ = cubicRootFormula 1 (y ℓ) ∨ x ℓ = cubicRootFormula (-1) (y ℓ)) :=
  have hy_sol := eq_coeffSolSpec_of_evolvesBy_of_pos (3 * a) (3 * (a ^ 2 - b ^ 2)) hk
    (mul_ne_zero (by norm_num) hb) (div_three_sq_ne hab) (congrArg cubicVieta12 hx0)
    (cubicStep_vieta_evolvesBy hS hx fun _ ↦ Or.inl (by omega))
  ⟨hy_sol, branches_of_vieta_eq hy_sol⟩

/-- Closed-form branch trajectory for `cubicStep` induced by a branch-sign sequence $T$ via
`coeffSolSpec` and `cubicRootFormula`. -/
noncomputable def cubicBranchSol (a b : ℂ) (k : ℤ) (T : ℕ → ℂ) (x0 : ℂ × ℂ) : ℕ → ℂ × ℂ
  | 0 => x0
  | ℓ + 1 => cubicRootFormula (T ℓ)
      (coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0) (ℓ + 1))

@[simp]
theorem cubicBranchSol_zero (a b : ℂ) (k : ℤ) (T : ℕ → ℂ) (x0 : ℂ × ℂ) :
    cubicBranchSol a b k T x0 0 = x0 := by rfl

@[simp]
theorem cubicBranchSol_succ (a b : ℂ) (k : ℤ) (T : ℕ → ℂ) (x0 : ℂ × ℂ) (ℓ : ℕ) :
    cubicBranchSol a b k T x0 (ℓ + 1) = cubicRootFormula (T ℓ)
      (coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0) (ℓ + 1)) := by rfl

private lemma cubicBranchSol_evolvesBy_of_spec {a b : ℂ} {k : ℤ} {T : ℕ → ℂ} {x0 : ℂ × ℂ}
    (hT : IsSignSeq T) (hc : EvolvesBy
      (fun _ ↦ coeffStep (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (2 * k) (2 * (1 + k)))
      (coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0)))
    (hkx : ∀ ℓ, k ≠ -1 ∨
      2 * (cubicBranchSol a b k T x0 ℓ).1 + (cubicBranchSol a b k T x0 ℓ).2 ≠ 0) :
    cubicBranchSol a b k T x0 0 = x0 ∧ ∃ S : ℕ → ℂ, IsSignSeq S ∧
      EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) (cubicBranchSol a b k T x0) := by
  rw [evolvesBy_iff] at hc; rw [isSignSeq_iff] at hT
  have hstep : ∀ ℓ, ∃ s : ℂ, IsSign s ∧
      cubicBranchSol a b k T x0 (ℓ + 1) = cubicStep a b s k (cubicBranchSol a b k T x0 ℓ) := by
    intro ℓ
    have hv : cubicVieta12 (cubicBranchSol a b k T x0 ℓ) =
        coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0) ℓ := by
      cases ℓ with
      | zero => exact (coeffSolSpec_zero _ _ _ _ _).symm
      | succ n => rw [cubicBranchSol_succ, cubicVieta12_cubicRootFormula (hT n)]
    rcases exists_sign_cubicRadicalStep_eq_cubicStep a b (hT ℓ) (hkx ℓ) with ⟨s, hs, hsq⟩
    refine ⟨s, hs, ?_⟩
    rw [cubicBranchSol_succ, hc ℓ, ← hv, ← cubicRadicalStep_eq_cubicRootFormula, hsq]
  exact ⟨rfl, fun ℓ ↦ Classical.choose (hstep ℓ),
    (isSignSeq_iff _).mpr fun ℓ ↦ (Classical.choose_spec (hstep ℓ)).1,
    (evolvesBy_iff _ _).mpr fun ℓ ↦ (Classical.choose_spec (hstep ℓ)).2⟩

/-- Converse to `proposition_2_4_repaired` under $k \neq 0$, $a \neq 0$, $b \neq 0$,
$(a/b)^2 \neq 1$, and $2 x_1(0) + x_2(0) \neq 0$. -/
theorem proposition_2_4_repaired_converse {a b : ℂ} {k : ℤ} (T : ℕ → ℂ) {x0 : ℂ × ℂ}
    (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : (a / b) ^ 2 ≠ 1) (hw0 : 2 * x0.1 + x0.2 ≠ 0)
    (hT : IsSignSeq T) :
    cubicBranchSol a b k T x0 0 = x0 ∧ ∃ S : ℕ → ℂ, IsSignSeq S ∧
      EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) (cubicBranchSol a b k T x0) := by
  have hc := coeffSolSpec_evolvesBy (γ := 3 * (a ^ 2 - b ^ 2)) hk (mul_ne_zero (by norm_num) ha)
    (mul_ne_zero (by norm_num) hb) (by rw [cubicVieta12_fst]; exact neg_ne_zero.mpr hw0)
    (div_three_sq_ne hab)
  refine cubicBranchSol_evolvesBy_of_spec hT hc fun ℓ ↦ Or.inr ?_
  cases ℓ with
  | zero => exact hw0
  | succ n =>
    have hv : -(2 * (cubicBranchSol a b k T x0 (n + 1)).1 +
        (cubicBranchSol a b k T x0 (n + 1)).2) =
        (coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0) (n + 1)).1 := by
      rw [← cubicVieta12_fst, cubicBranchSol_succ,
        cubicVieta12_cubicRootFormula ((isSignSeq_iff _).mp hT n)]
    exact neg_ne_zero.mp (hv.symm ▸ coeffSolSpec_cubic_first_ne ha hw0 (n + 1))

/-- Positive-$k$ converse to `proposition_2_4_repaired_of_pos`. -/
theorem proposition_2_4_repaired_converse_of_pos (a : ℂ) {b : ℂ} {k : ℤ} (T : ℕ → ℂ)
    {x0 : ℂ × ℂ} (hk : 0 < k) (hb : b ≠ 0) (hab : (a / b) ^ 2 ≠ 1) (hT : IsSignSeq T) :
    cubicBranchSol a b k T x0 0 = x0 ∧ ∃ S : ℕ → ℂ, IsSignSeq S ∧
      EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) (cubicBranchSol a b k T x0) :=
  cubicBranchSol_evolvesBy_of_spec hT (coeffSolSpec_evolvesBy_of_pos (3 * a) (3 * (a ^ 2 - b ^ 2))
    hk (mul_ne_zero (by norm_num) hb) (div_three_sq_ne hab) (cubicVieta12 x0))
    fun _ ↦ Or.inl (by omega)

/-- Distinctness of the $+1$ and $-1$ constant branches of `cubicBranchSol` at all $\ell \ge 1$
when $x_1(0) \neq x_2(0)$, $a \neq 0$, $b \neq 0$, $k \neq 0$, $(a/b)^2 \neq 1$, and
$2 x_1(0) + x_2(0) \neq 0$. -/
theorem proposition_2_4_distinct_branches {a b : ℂ} {k : ℤ} {x0 : ℂ × ℂ} (hk : k ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : (a / b) ^ 2 ≠ 1) (hw0 : 2 * x0.1 + x0.2 ≠ 0) (hdiff : x0.1 ≠ x0.2) :
    let xPos := cubicBranchSol a b k (fun _ ↦ 1) x0
    let xNeg := cubicBranchSol a b k (fun _ ↦ -1) x0
    xPos 0 = x0 ∧ xNeg 0 = x0 ∧
      (∃ S : ℕ → ℂ, IsSignSeq S ∧ EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) xPos) ∧
      (∃ S : ℕ → ℂ, IsSignSeq S ∧ EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) xNeg) ∧
      (∀ ℓ, (xPos ℓ).1 ≠ (xPos ℓ).2 ∧ (xNeg ℓ).1 ≠ (xNeg ℓ).2) ∧
      (∀ ℓ, 1 ≤ ℓ → xPos ℓ ≠ xNeg ℓ) := by
  have hconv1 := proposition_2_4_repaired_converse (fun _ ↦ 1) hk ha hb hab hw0
    (isSignSeq_const isSign_one)
  have hconv2 := proposition_2_4_repaired_converse (fun _ ↦ -1) hk ha hb hab hw0
    (isSignSeq_const isSign_neg_one)
  refine ⟨hconv1.1, hconv2.1, hconv1.2, hconv2.2, ?_, ?_⟩
  · rintro (_ | n)
    · exact ⟨hdiff, hdiff⟩
    · have hdisc := coeffSolSpec_cubic_disc_ne hk ha hb hab hw0 hdiff (n + 1)
      exact ⟨cubicRootFormula_fst_ne_snd_of_disc_ne isSign_one hdisc,
        cubicRootFormula_fst_ne_snd_of_disc_ne isSign_neg_one hdisc⟩
  · rintro (_ | n) hℓ <;> [omega; exact cubicRootFormula_ne_of_disc_ne
      (coeffSolSpec_cubic_disc_ne hk ha hb hab hw0 hdiff (n + 1))]

/-- Non-vacuity witness showing all hypotheses of `proposition_2_4_repaired` (with
$x_1(0) \neq x_2(0)$) hold jointly on $a = 1$, $b = 2$, $k = 1$, $S(\ell) = 1$, $x_0 = (1, 2)$. -/
theorem proposition_2_4_nonvacuity :
    ∃ (a b : ℂ) (k : ℤ) (S : ℕ → ℂ) (x0 : ℂ × ℂ) (x : ℕ → ℂ × ℂ),
      k ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ (a / b) ^ 2 ≠ 1 ∧ 2 * x0.1 + x0.2 ≠ 0 ∧ x0.1 ≠ x0.2 ∧
        IsSignSeq S ∧ x 0 = x0 ∧ EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k) x :=
  ⟨1, 2, 1, fun _ ↦ 1, (1, 2), Nat.rec (1, 2) (fun _ p ↦ cubicStep 1 2 1 1 p),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isSignSeq_const isSign_one, rfl, (evolvesBy_iff _ _).mpr fun _ ↦ rfl⟩

end Papers.arxiv_1904_02150
