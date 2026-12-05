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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Solvable Quadratic-Root and Symmetric Coupled Discrete-Time Systems

Complete formalization of the monic second-degree polynomial root-coefficient correspondence,
the symmetric homogeneous quadratic discrete-time system (`1xndotuEq1`), the seven-parameter
homogeneous and rational coupled discrete-time evolutions (`1x12tilde`, $k = \pm 1$) and their
resultant constraint (`Conda`), the radical quadratic-root initial-value problem (`2EvEq1`,
Proposition 2.1), and radical elimination (`gammaCase1`) studied by Calogero and Payandeh
(`arXiv:1904.02150v1`), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_1904_02150.quadPoly_factorization`,
  `Papers.arxiv_1904_02150.quadVieta_quadRootFormula`,
  `Papers.arxiv_1904_02150.quadPoly_roots_quadRootFormula`,
  `Papers.arxiv_1904_02150.exists_sign_eq_quadRootFormula_of_quadVieta`,
  `Papers.arxiv_1904_02150.unorderedPair_eq_of_quadVieta`:
  Exact monic quadratic Vieta factorization, root-recovery inverse, and equivalence up to branch
  sign $S = \pm 1$ (uniqueness as an unordered pair in `Sym2 ℂ`).
* `Papers.arxiv_1904_02150.prevQuadStep_one`,
  `Papers.arxiv_1904_02150.prevQuadStep_neg_one`,
  `Papers.arxiv_1904_02150.prevQuadStep_neg_sign`,
  `Papers.arxiv_1904_02150.unorderedPair_prevQuadStep`,
  `Papers.arxiv_1904_02150.quadVieta_prevQuadStep`,
  `Papers.arxiv_1904_02150.prevQuadStep_ivp_unorderedPair`,
  `Papers.arxiv_1904_02150.prevQuadStep_nonvacuity`:
  Sign-branch split, coordinate swap under $S \mapsto -S$, induced coefficient recursion,
  sign-independent unordered-pair closed-form trajectory, and joint-hypothesis non-vacuity
  witness for `prevQuadStep`.
* `Papers.arxiv_1904_02150.linQuadStep_one_eq`,
  `Papers.arxiv_1904_02150.linQuadStep_neg_one_eq`,
  `Papers.arxiv_1904_02150.linQuadStep_one_quadForm`,
  `Papers.arxiv_1904_02150.commonZeroConstraint_of_shared_linear_factor`,
  `Papers.arxiv_1904_02150.commonZeroConstraint_linQuadStep_one`,
  `Papers.arxiv_1904_02150.commonZeroConstraint_non_arbitrary_witness`:
  Specializations at $k = 1$ and $k = -1$, homogeneous quadratic expansion, vanishing of the
  resultant constraint whenever two quadratic forms share a linear factor, and a concrete witness
  showing the six quadratic coefficients cannot be arbitrarily assigned.
* `Papers.arxiv_1904_02150.quadVieta_quadRadicalStep`,
  `Papers.arxiv_1904_02150.quadRadicalStep_eq_quadRootFormula`,
  `Papers.arxiv_1904_02150.quadRadicalStep_neg_sign`,
  `Papers.arxiv_1904_02150.unorderedPair_quadRadicalStep`,
  `Papers.arxiv_1904_02150.proposition_2_1`,
  `Papers.arxiv_1904_02150.proposition_2_1_converse`,
  `Papers.arxiv_1904_02150.proposition_2_1_nonvacuity`:
  Induced Vieta step, branch-swap symmetry, complete forward and converse closed-form solution,
  and joint-hypothesis non-vacuity witness for the radical quadratic system `quadRadicalStep`.
* `Papers.arxiv_1904_02150.quadRadicalStep_radicand_spec_sq`,
  `Papers.arxiv_1904_02150.linQuadMap_vieta_params`,
  `Papers.arxiv_1904_02150.linQuadStep_vieta_eq`,
  `Papers.arxiv_1904_02150.linQuadStep_vieta_one_eq_prevQuadStep`,
  `Papers.arxiv_1904_02150.exists_sign_quadRadicalStep_eq_linQuadStep_vieta`,
  `Papers.arxiv_1904_02150.exists_sign_linQuadStep_vieta_eq_quadRadicalStep`:
  Elimination of the square root under $q = 2k$, $r = 2(1+k)$, $\alpha = 2a$, $\beta = 2b$,
  $\gamma = a^2 - b^2$, specialization of `linQuadStep` at Vieta parameters, two-way sign
  correspondence, and equivalence with `prevQuadStep` at $k = 1$.

## Source correspondence

* Section 1, equation `1xndotuEq1` and Remark 1.2 (`xntildeOld`), `main.tex` lines 152--217:
  previous symmetric quadratic model `prevQuadStep`, sign-flip coordinate exchange, and unique
  unordered-pair evolution via monic quadratic roots.
* Section 1, equations `1x12tilde`, `1xntilde`, $k = -1$ display, and Remark 1.4 (`Conda`),
  `main.tex` lines 219--325: seven-parameter model `linQuadStep`, $k = \pm 1$ forms, quadratic
  coefficient expansion, and resultant constraint `commonZeroConstraint`.
* Section 2, equations `y12x12`, `Poly1y2x1x2`, `1xnel`, `2EvEq1`, Remark 2.1, and
  Proposition 2.1, `main.tex` lines 465--562: monic quadratic root-coefficient formulas and
  closed-form solution of `quadRadicalStep`.
* Section 2, equation `gammaCase1`, `main.tex` lines 563--579: radical elimination and Vieta
  specialization of `linQuadStep` (for the full Proposition 2.2 counterexample and Section 3
  linear-quadratic repair, see `Papers.arxiv-1904.02150.LinearQuadraticSystems`).
-/

public section

namespace Papers.arxiv_1904_02150

open Polynomial

/-! ### Internal Complex Square-Root and Sign Helpers -/

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [sqrt_eq_exp hz, sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

private lemma sign_sq {S : ℂ} (hS : IsSign S) : S ^ 2 = 1 := by
  rw [isSign_iff] at hS
  rcases hS with rfl | rfl <;> norm_num

private lemma isSign_neg {S : ℂ} (hS : IsSign S) : IsSign (-S) := by
  rw [isSign_iff] at hS ⊢
  rcases hS with rfl | rfl
  · exact Or.inr rfl
  · left; ring

private lemma isSign_mul {S T : ℂ} (hS : IsSign S) (hT : IsSign T) : IsSign (S * T) := by
  rw [isSign_iff] at hS hT ⊢
  rcases hS with rfl | rfl <;> rcases hT with rfl | rfl <;> norm_num

private lemma eq_sign_mul_sqrt_of_sq_eq {u w : ℂ} (h : u ^ 2 = w) :
    ∃ S : ℂ, IsSign S ∧ u = S * Complex.sqrt w := by
  have hsq : u ^ 2 = Complex.sqrt w ^ 2 := by rw [h, complex_sqrt_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hu | hu
  · exact ⟨1, isSign_one, by simp [hu]⟩
  · exact ⟨-1, isSign_neg_one, by simp [hu]⟩

/-! ### Monic Quadratic Vieta Correspondence and Root Recovery -/

/-- A monic quadratic polynomial with Vieta coefficients `quadVieta x` factors into linear factors
$(X - x_1)(X - x_2)$ over $\mathbb{C}[X]$. -/
theorem quadPoly_factorization (x : ℂ × ℂ) :
    quadPoly (quadVieta x) = (X - C x.1) * (X - C x.2) := by
  rw [quadPoly_apply, quadVieta_fst, quadVieta_snd]
  simp only [map_neg, map_add, map_mul]
  ring

/-- Evaluating `quadPoly y` at any complex point $z \in \mathbb{C}$ gives $z^2 + y_1 z + y_2$. -/
theorem quadPoly_eval (y : ℂ × ℂ) (z : ℂ) :
    (quadPoly y).eval z = z ^ 2 + y.1 * z + y.2 := by
  rw [quadPoly_apply]
  simp

/-- Both components of $x = (x_1, x_2)$ are roots of `quadPoly (quadVieta x)`. -/
theorem quadPoly_eval_eq_zero_of_quadVieta (x : ℂ × ℂ) :
    (quadPoly (quadVieta x)).eval x.1 = 0 ∧ (quadPoly (quadVieta x)).eval x.2 = 0 := by
  rw [quadPoly_factorization]
  simp

/-- For any unit sign $S \in \{+1, -1\}$ and coefficient pair $y = (y_1, y_2)$, applying
`quadVieta` to `quadRootFormula S y` recovers $y$. -/
theorem quadVieta_quadRootFormula {S : ℂ} (hS : IsSign S) (y : ℂ × ℂ) :
    quadVieta (quadRootFormula S y) = y := by
  have hS2 : S ^ 2 = 1 := sign_sq hS
  have hrad : Complex.sqrt (y.1 ^ 2 - 4 * y.2) ^ 2 = y.1 ^ 2 - 4 * y.2 :=
    complex_sqrt_sq (y.1 ^ 2 - 4 * y.2)
  ext
  · simp only [quadVieta_fst, quadRootFormula_fst, quadRootFormula_snd]
    ring
  · simp only [quadVieta_snd, quadRootFormula_fst, quadRootFormula_snd]
    calc
      (1 / 2 : ℂ) * (-y.1 - S * Complex.sqrt (y.1 ^ 2 - 4 * y.2)) *
          ((1 / 2 : ℂ) * (-y.1 + S * Complex.sqrt (y.1 ^ 2 - 4 * y.2))) =
          (1 / 4 : ℂ) * (y.1 ^ 2 - S ^ 2 * Complex.sqrt (y.1 ^ 2 - 4 * y.2) ^ 2) := by
        ring
      _ = (1 / 4 : ℂ) * (y.1 ^ 2 - 1 * (y.1 ^ 2 - 4 * y.2)) := by rw [hS2, hrad]
      _ = y.2 := by ring

/-- Negating the branch sign $S$ swaps the two ordered components of `quadRootFormula`. -/
theorem quadRootFormula_neg_sign (S : ℂ) (y : ℂ × ℂ) :
    quadRootFormula (-S) y = (quadRootFormula S y).swap := by
  ext
  · simp only [quadRootFormula_fst, Prod.fst_swap, quadRootFormula_snd]; ring
  · simp only [quadRootFormula_snd, Prod.snd_swap, quadRootFormula_fst]; ring

/-- For any sign $S = \pm 1$, the unordered pair of roots returned by `quadRootFormula S y` is
independent of $S$. -/
theorem unorderedPair_quadRootFormula {S : ℂ} (hS : IsSign S) (y : ℂ × ℂ) :
    unorderedPair (quadRootFormula S y) = unorderedPair (quadRootFormula 1 y) := by
  rw [isSign_iff] at hS
  rcases hS with rfl | rfl
  · rfl
  · have hswap := quadRootFormula_neg_sign 1 y
    rw [hswap, unorderedPair_apply, unorderedPair_apply, Prod.fst_swap, Prod.snd_swap,
      Sym2.eq_swap]

/-- For every unit sign $S = \pm 1$ and $y \in \mathbb{C} \times \mathbb{C}$, `quadPoly y` factors
over the two components of `quadRootFormula S y`, and both components evaluate `quadPoly y` to
zero. -/
theorem quadPoly_roots_quadRootFormula {S : ℂ} (hS : IsSign S) (y : ℂ × ℂ) :
    quadPoly y = (X - C (quadRootFormula S y).1) * (X - C (quadRootFormula S y).2) ∧
      (quadPoly y).eval (quadRootFormula S y).1 = 0 ∧
      (quadPoly y).eval (quadRootFormula S y).2 = 0 := by
  have hv := quadVieta_quadRootFormula hS y
  refine ⟨?_, ?_⟩
  · have hfac := quadPoly_factorization (quadRootFormula S y)
    rwa [hv] at hfac
  · have hev := quadPoly_eval_eq_zero_of_quadVieta (quadRootFormula S y)
    rwa [hv] at hev

/-- Converse root recovery: if `quadVieta x = y`, then there exists a unit sign $S \in \{+1, -1\}$
such that $x = \mathrm{quadRootFormula}\; S\; y$. -/
theorem exists_sign_eq_quadRootFormula_of_quadVieta {x y : ℂ × ℂ} (h : quadVieta x = y) :
    ∃ S : ℂ, IsSign S ∧ x = quadRootFormula S y := by
  have hy1 : -(x.1 + x.2) = y.1 := by
    have h1 := congrArg Prod.fst h
    simpa only [quadVieta_fst] using h1
  have hy2 : x.1 * x.2 = y.2 := by
    have h2 := congrArg Prod.snd h
    simpa only [quadVieta_snd] using h2
  have hdiff_sq : (x.2 - x.1) ^ 2 = y.1 ^ 2 - 4 * y.2 := by
    rw [← hy1, ← hy2]
    ring
  rcases eq_sign_mul_sqrt_of_sq_eq hdiff_sq with ⟨S, hS, hdiff⟩
  refine ⟨S, hS, ?_⟩
  ext
  · rw [quadRootFormula_fst, ← hdiff, ← hy1]
    ring
  · rw [quadRootFormula_snd, ← hdiff, ← hy1]
    ring

/-- Two state pairs have the same Vieta coefficients if and only if they represent the same
unordered root pair in `Sym2 ℂ`; in particular `quadVieta x = y` uniquely determines
`unorderedPair x = unorderedPair (quadRootFormula 1 y)`. -/
theorem unorderedPair_eq_of_quadVieta {x y : ℂ × ℂ} (h : quadVieta x = y) :
    unorderedPair x = unorderedPair (quadRootFormula 1 y) := by
  rcases exists_sign_eq_quadRootFormula_of_quadVieta h with ⟨S, hS, rfl⟩
  exact unorderedPair_quadRootFormula hS y

/-! ### Symmetric Quadratic System and Unordered-Pair Determinism -/

/-- At positive branch sign $S = 1$, `prevQuadStep` specializes to
$\tilde{x}_1 = -(x_1 + x_2)(a(x_1 + x_2) + b(x_1 - x_2))$,
$\tilde{x}_2 = -(x_1 + x_2)(a(x_1 + x_2) + b(x_2 - x_1))$. -/
theorem prevQuadStep_one (a b : ℂ) (x : ℂ × ℂ) :
    prevQuadStep a b 1 x =
      (-(x.1 + x.2) * (a * (x.1 + x.2) + b * (x.1 - x.2)),
       -(x.1 + x.2) * (a * (x.1 + x.2) + b * (x.2 - x.1))) := by
  ext <;> simp only [prevQuadStep_fst, prevQuadStep_snd, one_mul]

/-- At negative branch sign $S = -1$, `prevQuadStep` specializes to
$\tilde{x}_1 = -(x_1 + x_2)(a(x_1 + x_2) - b(x_1 - x_2))$,
$\tilde{x}_2 = -(x_1 + x_2)(a(x_1 + x_2) - b(x_2 - x_1))$. -/
theorem prevQuadStep_neg_one (a b : ℂ) (x : ℂ × ℂ) :
    prevQuadStep a b (-1) x =
      (-(x.1 + x.2) * (a * (x.1 + x.2) - b * (x.1 - x.2)),
       -(x.1 + x.2) * (a * (x.1 + x.2) - b * (x.2 - x.1))) := by
  ext <;> simp only [prevQuadStep_fst, prevQuadStep_snd] <;> ring

/-- Flipping the sign $S \mapsto -S$ in `prevQuadStep` exchanges the roles of the two output
components $\tilde{x}_1$ and $\tilde{x}_2$. -/
theorem prevQuadStep_neg_sign (a b S : ℂ) (x : ℂ × ℂ) :
    prevQuadStep a b (-S) x = (prevQuadStep a b S x).swap := by
  ext <;> simp only [prevQuadStep_fst, prevQuadStep_snd, Prod.fst_swap, Prod.snd_swap] <;> ring

/-- For any unit sign $S = \pm 1$, the unordered pair produced by `prevQuadStep a b S x` is
independent of $S$. -/
theorem unorderedPair_prevQuadStep (a b : ℂ) {S : ℂ} (hS : IsSign S) (x : ℂ × ℂ) :
    unorderedPair (prevQuadStep a b S x) = unorderedPair (prevQuadStep a b 1 x) := by
  rw [isSign_iff] at hS
  rcases hS with rfl | rfl
  · rfl
  · have hswap := prevQuadStep_neg_sign a b 1 x
    rw [hswap, unorderedPair_apply, unorderedPair_apply, Prod.fst_swap, Prod.snd_swap,
      Sym2.eq_swap]

/-- Under `quadVieta`, for any unit sign $S = \pm 1$, `prevQuadStep a b S` induces the auxiliary
coefficient step with parameters $\alpha = 2a$, $\beta = 2b$, $\gamma = a^2 - b^2$, $k = 1$,
$q = 2$, $r = 4$. -/
theorem quadVieta_prevQuadStep (a b : ℂ) {S : ℂ} (hS : IsSign S) (x : ℂ × ℂ) :
    quadVieta (prevQuadStep a b S x) =
      coeffStep (2 * a) (2 * b) (a ^ 2 - b ^ 2) 1 2 4 (quadVieta x) := by
  rcases (isSign_iff S).mp hS with rfl | rfl
  · ext
    · simp only [quadVieta_fst, prevQuadStep_fst, prevQuadStep_snd, coeffStep_fst]
      norm_num
      ring
    · simp only [quadVieta_snd, prevQuadStep_fst, prevQuadStep_snd, coeffStep_snd, quadVieta_fst]
      norm_num
      ring
  · ext
    · simp only [quadVieta_fst, prevQuadStep_fst, prevQuadStep_snd, coeffStep_fst]
      norm_num
      ring
    · simp only [quadVieta_snd, prevQuadStep_fst, prevQuadStep_snd, coeffStep_snd, quadVieta_fst]
      norm_num
      ring

/-- For any trajectory $x : \mathbb{N} \to \mathbb{C} \times \mathbb{C}$ evolving by
`prevQuadStep a b (S ℓ)` under an arbitrary sign sequence $S$, the unordered root pair
$\{x_1(\ell), x_2(\ell)\}$ is uniquely and deterministically given at every discrete time
$\ell \in \mathbb{N}$ by the roots of `quadPoly (coeffSolSpec (2*a) (2*b) (a^2 - b^2) 1 ...)`,
provided $b \neq 0$ and $(a / b)^2 \neq 1$. -/
theorem prevQuadStep_ivp_unorderedPair (a : ℂ) {b : ℂ} (hb : b ≠ 0) (hab : (a / b) ^ 2 ≠ 1)
    {S : ℕ → ℂ} (hS : IsSignSeq S) {x0 : ℂ × ℂ} {x : ℕ → ℂ × ℂ}
    (hx0 : x 0 = x0) (hx : EvolvesBy (fun ℓ ↦ prevQuadStep a b (S ℓ)) x) (ℓ : ℕ) :
    quadVieta (x ℓ) = coeffSolSpec (2 * a) (2 * b) (a ^ 2 - b ^ 2) 1 (quadVieta x0) ℓ ∧
      unorderedPair (x ℓ) =
        unorderedPair
          (quadRootFormula 1
            (coeffSolSpec (2 * a) (2 * b) (a ^ 2 - b ^ 2) 1 (quadVieta x0) ℓ)) := by
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have h2ab : ((2 * a) / (2 * b)) ^ 2 ≠ 1 := by
    rwa [mul_div_mul_left a b two_ne_zero]
  have hy_evol :
      EvolvesBy (fun _ ↦ coeffStep (2 * a) (2 * b) (a ^ 2 - b ^ 2) 1 (2 * 1) (2 * (1 + 1)))
        (fun n ↦ quadVieta (x n)) := by
    rw [evolvesBy_iff]
    rw [evolvesBy_iff] at hx
    rw [isSignSeq_iff] at hS
    intro n
    norm_num
    rw [hx n, quadVieta_prevQuadStep a b (hS n) (x n)]
  have hy_eq :
      quadVieta (x ℓ) = coeffSolSpec (2 * a) (2 * b) (a ^ 2 - b ^ 2) 1 (quadVieta x0) ℓ :=
    eq_coeffSolSpec_of_evolvesBy_of_pos (2 * a) (a ^ 2 - b ^ 2) zero_lt_one h2b h2ab
      (congrArg quadVieta hx0) hy_evol ℓ
  exact ⟨hy_eq, unorderedPair_eq_of_quadVieta hy_eq⟩

/-- Resonant-inclusive companion for `prevQuadStep`: when $b \neq 0$ (without excluding
$(a/b)^2 = 1$), the unordered root pair $\{x_1(\ell), x_2(\ell)\}$ is still uniquely determined at
all $\ell \in \mathbb{N}$ via `coeffSol`. -/
theorem prevQuadStep_ivp_unorderedPair_of_b_ne_zero (a : ℂ) {b : ℂ} (hb : b ≠ 0)
    {S : ℕ → ℂ} (hS : IsSignSeq S) {x0 : ℂ × ℂ} {x : ℕ → ℂ × ℂ}
    (hx0 : x 0 = x0) (hx : EvolvesBy (fun ℓ ↦ prevQuadStep a b (S ℓ)) x) (ℓ : ℕ) :
    quadVieta (x ℓ) = coeffSol (2 * a) (2 * b) (a ^ 2 - b ^ 2) 1 2 4 (quadVieta x0) ℓ ∧
      unorderedPair (x ℓ) =
        unorderedPair
          (quadRootFormula 1
            (coeffSol (2 * a) (2 * b) (a ^ 2 - b ^ 2) 1 2 4 (quadVieta x0) ℓ)) := by
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have hy_evol :
      EvolvesBy (fun _ ↦ coeffStep (2 * a) (2 * b) (a ^ 2 - b ^ 2) 1 2 4)
        (fun n ↦ quadVieta (x n)) := by
    rw [evolvesBy_iff]
    rw [evolvesBy_iff] at hx
    rw [isSignSeq_iff] at hS
    intro n
    rw [hx n, quadVieta_prevQuadStep a b (hS n) (x n)]
  have hu : 0 ≤ coeffExpU 1 2 4 := by simp only [coeffExpU_apply]; norm_num
  have hy_eq :
      quadVieta (x ℓ) = coeffSol (2 * a) (2 * b) (a ^ 2 - b ^ 2) 1 2 4 (quadVieta x0) ℓ :=
    eq_coeffSol_of_evolvesBy_of_pos (2 * a) (a ^ 2 - b ^ 2) zero_lt_one (by norm_num) hu h2b
      (congrArg quadVieta hx0) hy_evol ℓ
  exact ⟨hy_eq, unorderedPair_eq_of_quadVieta hy_eq⟩

/-- Unconditional non-degenerate joint-hypothesis witness showing that the standing assumptions of
`prevQuadStep_ivp_unorderedPair` ($b \neq 0$, $(a / b)^2 \neq 1$, a unit sign sequence $S$, and a
trajectory $x$ evolving from $x_0$) are simultaneously satisfied on genuine complex parameters. -/
theorem prevQuadStep_nonvacuity :
    ∃ (a b : ℂ) (S : ℕ → ℂ) (x0 : ℂ × ℂ) (x : ℕ → ℂ × ℂ),
      b ≠ 0 ∧ (a / b) ^ 2 ≠ 1 ∧ IsSignSeq S ∧ x 0 = x0 ∧
        EvolvesBy (fun ℓ ↦ prevQuadStep a b (S ℓ)) x := by
  refine ⟨1, 2, fun _ ↦ 1, (1, 2), Nat.rec (1, 2) (fun _ p ↦ prevQuadStep 1 2 1 p),
    by norm_num, by norm_num, ?_, rfl, ?_⟩
  · rw [isSignSeq_iff]
    intro _
    rw [isSign_iff]
    exact Or.inl rfl
  · rw [evolvesBy_iff]
    intro _
    rfl

/-! ### Specializations at $k = \pm 1$ and Resultant Constraint on Quadratic Forms -/

/-- At $k = 1$, `linQuadStep` reduces to the homogeneous quadratic system
$\tilde{x}_n = (B_1 x_1 + B_2 x_2)(E_{n1} x_1 + E_{n2} x_2)$ for $n = 1, 2$. -/
theorem linQuadStep_one_eq (α β B1 B2 C1 C2 C3 S : ℂ) (x : ℂ × ℂ) :
    linQuadStep α β B1 B2 C1 C2 C3 S 1 x =
      ((B1 * x.1 + B2 * x.2) *
         (linQuadE11 α β B1 B2 C1 C2 C3 S * x.1 + linQuadE12 α β B1 B2 C1 C2 C3 S * x.2),
       (B1 * x.1 + B2 * x.2) *
         (linQuadE21 α β B1 B2 C1 C2 C3 S * x.1 + linQuadE22 α β B1 B2 C1 C2 C3 S * x.2)) := by
  ext <;> simp [linQuadStep_fst, linQuadStep_snd]

/-- At $k = -1$, `linQuadStep` reduces to the rational linear-fractional system
$\tilde{x}_n = (E_{n1} x_1 + E_{n2} x_2) / (B_1 x_1 + B_2 x_2)$ for $n = 1, 2$. -/
theorem linQuadStep_neg_one_eq (α β B1 B2 C1 C2 C3 S : ℂ) (x : ℂ × ℂ) :
    linQuadStep α β B1 B2 C1 C2 C3 S (-1) x =
      ((linQuadE11 α β B1 B2 C1 C2 C3 S * x.1 + linQuadE12 α β B1 B2 C1 C2 C3 S * x.2) /
         (B1 * x.1 + B2 * x.2),
       (linQuadE21 α β B1 B2 C1 C2 C3 S * x.1 + linQuadE22 α β B1 B2 C1 C2 C3 S * x.2) /
         (B1 * x.1 + B2 * x.2)) := by
  ext <;> simp [linQuadStep_fst, linQuadStep_snd, div_eq_inv_mul]

/-- Homogeneous quadratic expansion of `linQuadStep` at $k = 1$:
$\tilde{x}_n = a_{n1} x_1^2 + a_{n2} x_2^2 + a_{n3} x_1 x_2$ with
$a_{n1} = B_1 E_{n1}$, $a_{n2} = B_2 E_{n2}$, $a_{n3} = B_1 E_{n2} + B_2 E_{n1}$. -/
theorem linQuadStep_one_quadForm (α β B1 B2 C1 C2 C3 S : ℂ) (x : ℂ × ℂ) :
    let E11 := linQuadE11 α β B1 B2 C1 C2 C3 S
    let E12 := linQuadE12 α β B1 B2 C1 C2 C3 S
    let E21 := linQuadE21 α β B1 B2 C1 C2 C3 S
    let E22 := linQuadE22 α β B1 B2 C1 C2 C3 S
    linQuadStep α β B1 B2 C1 C2 C3 S 1 x =
      ((B1 * E11) * x.1 ^ 2 + (B2 * E12) * x.2 ^ 2 + (B1 * E12 + B2 * E11) * x.1 * x.2,
       (B1 * E21) * x.1 ^ 2 + (B2 * E22) * x.2 ^ 2 + (B1 * E22 + B2 * E21) * x.1 * x.2) := by
  ext <;> simp only [linQuadStep_fst, linQuadStep_snd, zpow_one] <;> ring

/-- Whenever two homogeneous quadratic forms $a_{n1} x_1^2 + a_{n2} x_2^2 + a_{n3} x_1 x_2$
($n = 1, 2$) factor with a common linear factor $B_1 x_1 + B_2 x_2$, their six coefficients
satisfy `commonZeroConstraint a11 a12 a13 a21 a22 a23 = 0`. -/
theorem commonZeroConstraint_of_shared_linear_factor (B1 B2 E11 E12 E21 E22 : ℂ) :
    commonZeroConstraint
      (B1 * E11) (B2 * E12) (B1 * E12 + B2 * E11)
      (B1 * E21) (B2 * E22) (B1 * E22 + B2 * E21) = 0 := by
  rw [commonZeroConstraint_apply]
  ring

/-- For all seven parameters $\alpha, \beta, B_1, B_2, C_1, C_2, C_3$ and sign $S$, the six
homogeneous quadratic coefficients of `linQuadStep` at $k = 1$ satisfy
`commonZeroConstraint = 0`. -/
theorem commonZeroConstraint_linQuadStep_one (α β B1 B2 C1 C2 C3 S : ℂ) :
    let E11 := linQuadE11 α β B1 B2 C1 C2 C3 S
    let E12 := linQuadE12 α β B1 B2 C1 C2 C3 S
    let E21 := linQuadE21 α β B1 B2 C1 C2 C3 S
    let E22 := linQuadE22 α β B1 B2 C1 C2 C3 S
    commonZeroConstraint
      (B1 * E11) (B2 * E12) (B1 * E12 + B2 * E11)
      (B1 * E21) (B2 * E22) (B1 * E22 + B2 * E21) = 0 :=
  commonZeroConstraint_of_shared_linear_factor B1 B2 _ _ _ _

/-- Concrete witness showing that `commonZeroConstraint` is non-vanishing on generic six-tuples
(e.g. $(a_{11}, a_{12}, a_{13}, a_{21}, a_{22}, a_{23}) = (1, 0, 0, 0, 1, 0)$ corresponding to
$\tilde{x}_1 = x_1^2$, $\tilde{x}_2 = x_2^2$), confirming that the six quadratic coefficients in
the $k = 1$ expansion cannot be arbitrarily assigned. -/
theorem commonZeroConstraint_non_arbitrary_witness :
    commonZeroConstraint 1 0 0 0 1 0 ≠ 0 := by
  rw [commonZeroConstraint_apply]
  norm_num

/-! ### Radical Quadratic-Root System and Closed-Form Initial-Value Problem -/

private lemma quadRadicalDelta_radicand_eq (α β γ : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    (coeffStep α β γ k q r (quadVieta x)).1 ^ 2 -
        4 * (coeffStep α β γ k q r (quadVieta x)).2 =
      α ^ 2 * (-(x.1 + x.2)) ^ (2 * (k + 1)) -
        4 * β ^ 2 * x.1 * x.2 * (-(x.1 + x.2)) ^ q -
        4 * γ * (-(x.1 + x.2)) ^ r := by
  simp only [coeffStep_fst, coeffStep_snd, quadVieta_fst, quadVieta_snd]
  have hexp : ((-(x.1 + x.2)) ^ (1 + k)) ^ 2 = (-(x.1 + x.2)) ^ (2 * (k + 1)) := by
    rw [← zpow_natCast ((-(x.1 + x.2)) ^ (1 + k)) 2, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, hexp]
  ring

/-- The radical step `quadRadicalStep` coincides identically with applying `quadRootFormula S` to
the one-step coefficient image `coeffStep α β γ k q r (quadVieta x)`. -/
theorem quadRadicalStep_eq_quadRootFormula (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    quadRadicalStep α β γ S k q r x =
      quadRootFormula S (coeffStep α β γ k q r (quadVieta x)) := by
  have hrad := quadRadicalDelta_radicand_eq α β γ k q r x
  have h1k : 1 + k = k + 1 := add_comm 1 k
  ext
  · rw [quadRadicalStep_fst, quadRadicalDelta_apply, quadRootFormula_fst, hrad]
    simp only [coeffStep_fst, quadVieta_fst, h1k]
    ring
  · rw [quadRadicalStep_snd, quadRadicalDelta_apply, quadRootFormula_snd, hrad]
    simp only [coeffStep_fst, quadVieta_fst, h1k]
    ring

/-- For any unit sign $S \in \{+1, -1\}$, applying `quadVieta` to `quadRadicalStep` yields the
exact triangular coefficient step `coeffStep α β γ k q r (quadVieta x)`. -/
theorem quadVieta_quadRadicalStep (α β γ : ℂ) {S : ℂ} (hS : IsSign S) (k q r : ℤ)
    (x : ℂ × ℂ) :
    quadVieta (quadRadicalStep α β γ S k q r x) = coeffStep α β γ k q r (quadVieta x) := by
  rw [quadRadicalStep_eq_quadRootFormula, quadVieta_quadRootFormula hS]

/-- Negating the sign $S \mapsto -S$ in `quadRadicalStep` swaps the two output roots
$\tilde{x}_1$ and $\tilde{x}_2$. -/
theorem quadRadicalStep_neg_sign (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    quadRadicalStep α β γ (-S) k q r x = (quadRadicalStep α β γ S k q r x).swap := by
  rw [quadRadicalStep_eq_quadRootFormula, quadRadicalStep_eq_quadRootFormula,
    quadRootFormula_neg_sign]

/-- For every unit sign $S = \pm 1$, the unordered pair of outputs of `quadRadicalStep` is
independent of $S$. -/
theorem unorderedPair_quadRadicalStep (α β γ : ℂ) {S : ℂ} (hS : IsSign S) (k q r : ℤ)
    (x : ℂ × ℂ) :
    unorderedPair (quadRadicalStep α β γ S k q r x) =
      unorderedPair (quadRadicalStep α β γ 1 k q r x) := by
  rw [quadRadicalStep_eq_quadRootFormula, quadRadicalStep_eq_quadRootFormula]
  exact unorderedPair_quadRootFormula hS _

/-- Closed-form solution of the initial-value problem for the radical quadratic system
`quadRadicalStep`: when $k \neq 0$, $\alpha \neq 0$, $\beta \neq 0$, and
$-(x_1(0) + x_2(0)) \neq 0$, any trajectory $x$ starting at $x_0$ under an arbitrary sign sequence
$S(\ell) = \pm 1$ has Vieta coefficients given at all $\ell \in \mathbb{N}$ by
`coeffSol α β γ k q r (quadVieta x0) ℓ`, agrees as an unordered root pair with `quadRootFormula 1`
at every $\ell \in \mathbb{N}$, and satisfies the exact ordered formula
$x(\ell + 1) = \mathrm{quadRootFormula}\; (S(\ell))\; (y(\ell + 1))$ for all $\ell \in \mathbb{N}$.
-/
theorem proposition_2_1 {α β : ℂ} (γ : ℂ) {k : ℤ} (q r : ℤ) {S : ℕ → ℂ} {x0 : ℂ × ℂ}
    {x : ℕ → ℂ × ℂ} (hk : k ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hy1 : -(x0.1 + x0.2) ≠ 0)
    (hS : IsSignSeq S) (hx0 : x 0 = x0)
    (hx : EvolvesBy (fun ℓ ↦ quadRadicalStep α β γ (S ℓ) k q r) x) :
    (∀ ℓ, quadVieta (x ℓ) = coeffSol α β γ k q r (quadVieta x0) ℓ) ∧
      (∀ ℓ, unorderedPair (x ℓ) =
        unorderedPair (quadRootFormula 1 (coeffSol α β γ k q r (quadVieta x0) ℓ))) ∧
      (∀ ℓ, x (ℓ + 1) =
        quadRootFormula (S ℓ) (coeffSol α β γ k q r (quadVieta x0) (ℓ + 1))) := by
  have hy0_ne : (quadVieta x0).1 ≠ 0 := by simpa only [quadVieta_fst] using hy1
  have hy_evol : EvolvesBy (fun _ ↦ coeffStep α β γ k q r) (fun ℓ ↦ quadVieta (x ℓ)) := by
    rw [evolvesBy_iff]
    rw [evolvesBy_iff] at hx
    rw [isSignSeq_iff] at hS
    intro ℓ
    rw [hx ℓ, quadVieta_quadRadicalStep α β γ (hS ℓ) k q r (x ℓ)]
  have hy_sol : ∀ ℓ, quadVieta (x ℓ) = coeffSol α β γ k q r (quadVieta x0) ℓ :=
    eq_coeffSol_of_evolvesBy hk hα hβ hy0_ne (congrArg quadVieta hx0) hy_evol
  refine ⟨hy_sol, fun ℓ ↦ unorderedPair_eq_of_quadVieta (hy_sol ℓ), fun ℓ ↦ ?_⟩
  have hx_step : x (ℓ + 1) = quadRadicalStep α β γ (S ℓ) k q r (x ℓ) := by
    rw [evolvesBy_iff] at hx
    exact hx ℓ
  have hc_step :
      coeffSol α β γ k q r (quadVieta x0) (ℓ + 1) =
        coeffStep α β γ k q r (coeffSol α β γ k q r (quadVieta x0) ℓ) := by
    have hc := coeffSol_evolvesBy (γ := γ) (q := q) (r := r) hk hα hβ hy0_ne
    rw [evolvesBy_iff] at hc
    exact hc ℓ
  rw [hx_step, quadRadicalStep_eq_quadRootFormula, hy_sol ℓ, ← hc_step]

/-- Polynomial-exponent version of `proposition_2_1`: when $k > 0$, $q \ge 0$, $u \ge 0$, and
$\beta \neq 0$, the closed-form solution via `coeffSol` holds without nonzero assumptions on
$\alpha$ or $x_1(0) + x_2(0)$. -/
theorem proposition_2_1_of_pos (α : ℂ) {β : ℂ} (γ : ℂ) {k q r : ℤ} {S : ℕ → ℂ}
    {x0 : ℂ × ℂ} {x : ℕ → ℂ × ℂ} (hk : 0 < k) (hq : 0 ≤ q) (hu : 0 ≤ coeffExpU k q r)
    (hβ : β ≠ 0) (hS : IsSignSeq S) (hx0 : x 0 = x0)
    (hx : EvolvesBy (fun ℓ ↦ quadRadicalStep α β γ (S ℓ) k q r) x) :
    (∀ ℓ, quadVieta (x ℓ) = coeffSol α β γ k q r (quadVieta x0) ℓ) ∧
      (∀ ℓ, unorderedPair (x ℓ) =
        unorderedPair (quadRootFormula 1 (coeffSol α β γ k q r (quadVieta x0) ℓ))) ∧
      (∀ ℓ, x (ℓ + 1) =
        quadRootFormula (S ℓ) (coeffSol α β γ k q r (quadVieta x0) (ℓ + 1))) := by
  have hy_evol : EvolvesBy (fun _ ↦ coeffStep α β γ k q r) (fun ℓ ↦ quadVieta (x ℓ)) := by
    rw [evolvesBy_iff]
    rw [evolvesBy_iff] at hx
    rw [isSignSeq_iff] at hS
    intro ℓ
    rw [hx ℓ, quadVieta_quadRadicalStep α β γ (hS ℓ) k q r (x ℓ)]
  have hy_sol : ∀ ℓ, quadVieta (x ℓ) = coeffSol α β γ k q r (quadVieta x0) ℓ :=
    eq_coeffSol_of_evolvesBy_of_pos α γ hk hq hu hβ (congrArg quadVieta hx0) hy_evol
  refine ⟨hy_sol, fun ℓ ↦ unorderedPair_eq_of_quadVieta (hy_sol ℓ), fun ℓ ↦ ?_⟩
  have hx_step : x (ℓ + 1) = quadRadicalStep α β γ (S ℓ) k q r (x ℓ) := by
    rw [evolvesBy_iff] at hx
    exact hx ℓ
  have hc_step :
      coeffSol α β γ k q r (quadVieta x0) (ℓ + 1) =
        coeffStep α β γ k q r (coeffSol α β γ k q r (quadVieta x0) ℓ) := by
    have hc := coeffSol_evolvesBy_of_pos α γ hk hq hu hβ (quadVieta x0)
    rw [evolvesBy_iff] at hc
    exact hc ℓ
  rw [hx_step, quadRadicalStep_eq_quadRootFormula, hy_sol ℓ, ← hc_step]

/-- Explicit trajectory defined from initial state $x_0$, sign sequence $S$, and `coeffSol` via
`quadRootFormula` for $\ell \ge 1$. -/
noncomputable def quadRadicalSol (α β γ : ℂ) (k q r : ℤ) (S : ℕ → ℂ) (x0 : ℂ × ℂ) :
    ℕ → ℂ × ℂ
  | 0 => x0
  | ℓ + 1 => quadRootFormula (S ℓ) (coeffSol α β γ k q r (quadVieta x0) (ℓ + 1))

@[simp]
theorem quadRadicalSol_zero (α β γ : ℂ) (k q r : ℤ) (S : ℕ → ℂ) (x0 : ℂ × ℂ) :
    quadRadicalSol α β γ k q r S x0 0 = x0 := by rfl

@[simp]
theorem quadRadicalSol_succ (α β γ : ℂ) (k q r : ℤ) (S : ℕ → ℂ) (x0 : ℂ × ℂ) (ℓ : ℕ) :
    quadRadicalSol α β γ k q r S x0 (ℓ + 1) =
      quadRootFormula (S ℓ) (coeffSol α β γ k q r (quadVieta x0) (ℓ + 1)) := by rfl

/-- Converse to `proposition_2_1`: for any initial state $x_0$ with $-(x_1(0) + x_2(0)) \neq 0$,
parameters $k \neq 0$, $\alpha \neq 0$, $\beta \neq 0$, and sign sequence $S$, the explicit
closed-form trajectory `quadRadicalSol` solves the initial-value problem for `quadRadicalStep`. -/
theorem proposition_2_1_converse {α β : ℂ} (γ : ℂ) {k : ℤ} (q r : ℤ) {S : ℕ → ℂ}
    {x0 : ℂ × ℂ} (hk : k ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hy1 : -(x0.1 + x0.2) ≠ 0)
    (hS : IsSignSeq S) :
    quadRadicalSol α β γ k q r S x0 0 = x0 ∧
      EvolvesBy (fun ℓ ↦ quadRadicalStep α β γ (S ℓ) k q r)
        (quadRadicalSol α β γ k q r S x0) := by
  have hy0_ne : (quadVieta x0).1 ≠ 0 := by simpa only [quadVieta_fst] using hy1
  have hc := coeffSol_evolvesBy (γ := γ) (q := q) (r := r) hk hα hβ hy0_ne
  rw [evolvesBy_iff] at hc
  rw [isSignSeq_iff] at hS
  refine ⟨rfl, ?_⟩
  rw [evolvesBy_iff]
  intro ℓ
  have hv :
      quadVieta (quadRadicalSol α β γ k q r S x0 ℓ) =
        coeffSol α β γ k q r (quadVieta x0) ℓ := by
    cases ℓ with
    | zero => exact (coeffSol_zero α β γ k q r (quadVieta x0)).symm
    | succ n => rw [quadRadicalSol_succ, quadVieta_quadRootFormula (hS n)]
  rw [quadRadicalSol_succ, quadRadicalStep_eq_quadRootFormula, hv, hc ℓ]

/-- Converse to `proposition_2_1_of_pos`: in the polynomial-exponent regime ($k > 0$, $q \ge 0$,
$u \ge 0$, $\beta \neq 0$), `quadRadicalSol` solves `quadRadicalStep` without nonzero assumptions
on $\alpha$ or $x_1(0) + x_2(0)$. -/
theorem proposition_2_1_converse_of_pos (α : ℂ) {β : ℂ} (γ : ℂ) {k q r : ℤ} {S : ℕ → ℂ}
    {x0 : ℂ × ℂ} (hk : 0 < k) (hq : 0 ≤ q) (hu : 0 ≤ coeffExpU k q r) (hβ : β ≠ 0)
    (hS : IsSignSeq S) :
    quadRadicalSol α β γ k q r S x0 0 = x0 ∧
      EvolvesBy (fun ℓ ↦ quadRadicalStep α β γ (S ℓ) k q r)
        (quadRadicalSol α β γ k q r S x0) := by
  have hc := coeffSol_evolvesBy_of_pos α γ hk hq hu hβ (quadVieta x0)
  rw [evolvesBy_iff] at hc
  rw [isSignSeq_iff] at hS
  refine ⟨rfl, ?_⟩
  rw [evolvesBy_iff]
  intro ℓ
  have hv :
      quadVieta (quadRadicalSol α β γ k q r S x0 ℓ) =
        coeffSol α β γ k q r (quadVieta x0) ℓ := by
    cases ℓ with
    | zero => exact (coeffSol_zero α β γ k q r (quadVieta x0)).symm
    | succ n => rw [quadRadicalSol_succ, quadVieta_quadRootFormula (hS n)]
  rw [quadRadicalSol_succ, quadRadicalStep_eq_quadRootFormula, hv, hc ℓ]

/-- Unconditional non-degenerate joint-hypothesis witness showing that the standing assumptions of
`proposition_2_1` ($k \neq 0$, $\alpha \neq 0$, $\beta \neq 0$, $-(x_1(0) + x_2(0)) \neq 0$, a unit
sign sequence $S$, and a trajectory $x$ evolving from $x_0$) are simultaneously satisfied on
genuine complex parameters. -/
theorem proposition_2_1_nonvacuity :
    ∃ (α β γ : ℂ) (k q r : ℤ) (S : ℕ → ℂ) (x0 : ℂ × ℂ) (x : ℕ → ℂ × ℂ),
      k ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ -(x0.1 + x0.2) ≠ 0 ∧ IsSignSeq S ∧ x 0 = x0 ∧
        EvolvesBy (fun ℓ ↦ quadRadicalStep α β γ (S ℓ) k q r) x := by
  refine ⟨2, 4, -3, 1, 2, 4, fun _ ↦ 1, (1, 2),
    Nat.rec (1, 2) (fun _ p ↦ quadRadicalStep 2 4 (-3) 1 1 2 4 p),
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, rfl, ?_⟩
  · rw [isSignSeq_iff]
    intro _
    rw [isSign_iff]
    exact Or.inl rfl
  · rw [evolvesBy_iff]
    intro _
    rfl

/-! ### Radical Elimination and Vieta Specialization -/

/-- Under the assignments $q = 2k$, $r = 2(1 + k)$, $\alpha = 2a$, $\beta = 2b$, and
$\gamma = a^2 - b^2$ (away from the $k = -1$ singularity $x_1 + x_2 = 0$), the radicand inside
`quadRadicalDelta` becomes the exact square $(2b (-(x_1 + x_2))^k (x_1 - x_2))^2$, eliminating
the square root. -/
theorem quadRadicalStep_radicand_spec_sq (a b : ℂ) {k : ℤ} {x : ℂ × ℂ}
    (hk : k ≠ -1 ∨ x.1 + x.2 ≠ 0) :
    (2 * a) ^ 2 * (-(x.1 + x.2)) ^ (2 * (k + 1)) -
        4 * (2 * b) ^ 2 * x.1 * x.2 * (-(x.1 + x.2)) ^ (2 * k) -
        4 * (a ^ 2 - b ^ 2) * (-(x.1 + x.2)) ^ (2 * (1 + k)) =
      (2 * b * (-(x.1 + x.2)) ^ k * (x.1 - x.2)) ^ 2 := by
  have h1 : 2 * (k + 1) = 2 * (1 + k) := by ring
  have h2 : ((-(x.1 + x.2)) ^ k) ^ 2 = (-(x.1 + x.2)) ^ (2 * k) := by
    rw [← zpow_natCast ((-(x.1 + x.2)) ^ k) 2, ← zpow_mul]
    congr 1
    push_cast
    ring
  have h3 : (-(x.1 + x.2)) ^ (2 * (1 + k)) = (-(x.1 + x.2)) ^ (2 * k) * (x.1 + x.2) ^ 2 := by
    have hsplit : 2 * (1 + k) = 2 * k + (2 : ℕ) := by push_cast; ring
    by_cases hsum : -(x.1 + x.2) = 0
    · have hxsum : x.1 + x.2 = 0 := neg_eq_zero.mp hsum
      have hk1 : k ≠ -1 := hk.resolve_right (not_not.mpr hxsum)
      have hne : 2 * (1 + k) ≠ 0 := by omega
      rw [hsum, hxsum, zero_zpow _ hne, zero_pow (by positivity), mul_zero]
    · rw [hsplit, zpow_add₀ hsum, zpow_natCast]
      ring
  rw [h1, h3, ← h2]
  ring

/-- At the Vieta parameter choice $(B_1, B_2) = (-1, -1)$ and $(C_1, C_2, C_3) = (0, 0, 1)$,
the linear-quadratic map `linQuadMap` reduces identically to `quadVieta`, its denominator is
$\mathrm{linQuadDenom} = -1 \neq 0$, and $\mathrm{linQuadGamma}\; (2a)\; (2b)$ reduces to
$a^2 - b^2$. -/
theorem linQuadMap_vieta_params (x : ℂ × ℂ) (a b : ℂ) :
    linQuadMap (-1) (-1) 0 0 1 x = quadVieta x ∧
      linQuadDenom (-1) (-1) 0 0 1 = -1 ∧
      linQuadGamma (2 * a) (2 * b) (-1) (-1) 0 0 1 = a ^ 2 - b ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext
    · simp only [linQuadMap_fst, quadVieta_fst]; ring
    · simp only [linQuadMap_snd, quadVieta_snd]; ring
  · simp [linQuadDenom_apply]
  · simp only [linQuadGamma_apply, linQuadDenom_apply]
    ring

/-- Explicit radical-free formula for `linQuadStep` at Vieta parameters $(B_1, B_2) = (-1, -1)$,
$(C_1, C_2, C_3) = (0, 0, 1)$, $\alpha = 2a$, $\beta = 2b$:
$\tilde{x}_1 = (-(x_1 + x_2))^k (-a (-(x_1 + x_2)) + S b (x_1 - x_2))$,
$\tilde{x}_2 = (-(x_1 + x_2))^k (-a (-(x_1 + x_2)) - S b (x_1 - x_2))$. -/
theorem linQuadStep_vieta_eq (a b S : ℂ) (k : ℤ) (x : ℂ × ℂ) :
    linQuadStep (2 * a) (2 * b) (-1) (-1) 0 0 1 S k x =
      ((-(x.1 + x.2)) ^ k * (a * (x.1 + x.2) + S * b * (x.1 - x.2)),
       (-(x.1 + x.2)) ^ k * (a * (x.1 + x.2) - S * b * (x.1 - x.2))) := by
  have hsum : (-1 : ℂ) * x.1 + (-1 : ℂ) * x.2 = -(x.1 + x.2) := by ring
  ext <;>
    simp only [linQuadStep_fst, linQuadStep_snd, hsum, linQuadE11_apply, linQuadE12_apply,
      linQuadE21_apply, linQuadE22_apply, linQuadD_apply, linQuadDenom_apply, linQuadG1_apply,
      linQuadG2_apply, linQuadG3_apply] <;>
    ring

/-- At $k = 1$, `linQuadStep` at Vieta parameters $(B_1, B_2) = (-1, -1)$ and
$(C_1, C_2, C_3) = (0, 0, 1)$ coincides identically with `prevQuadStep a b S x`. -/
theorem linQuadStep_vieta_one_eq_prevQuadStep (a b S : ℂ) (x : ℂ × ℂ) :
    linQuadStep (2 * a) (2 * b) (-1) (-1) 0 0 1 S 1 x = prevQuadStep a b S x := by
  rw [linQuadStep_vieta_eq]
  ext
  · simp only [prevQuadStep_fst, zpow_one]
  · simp only [prevQuadStep_snd, zpow_one]; ring

/-- Radical elimination correspondence: for any unit sign $S \in \{+1, -1\}$ (away from the
$k = -1$ singularity $x_1 + x_2 = 0$), there exists a unit sign $S' \in \{+1, -1\}$ such that
the radical quadratic step `quadRadicalStep (2*a) (2*b) (a^2 - b^2) S k (2*k) (2*(1+k)) x`
coincides with the rational/polynomial step
`linQuadStep (2*a) (2*b) (-1) (-1) 0 0 1 S' k x`. -/
theorem exists_sign_quadRadicalStep_eq_linQuadStep_vieta (a b : ℂ) {S : ℂ} (hS : IsSign S)
    {k : ℤ} {x : ℂ × ℂ} (hk : k ≠ -1 ∨ x.1 + x.2 ≠ 0) :
    ∃ S' : ℂ, IsSign S' ∧
      quadRadicalStep (2 * a) (2 * b) (a ^ 2 - b ^ 2) S k (2 * k) (2 * (1 + k)) x =
        linQuadStep (2 * a) (2 * b) (-1) (-1) 0 0 1 S' k x := by
  have hsq : (2 * b * (-(x.1 + x.2)) ^ k * (x.1 - x.2)) ^ 2 =
      (2 * a) ^ 2 * (-(x.1 + x.2)) ^ (2 * (k + 1)) -
        4 * (2 * b) ^ 2 * x.1 * x.2 * (-(x.1 + x.2)) ^ (2 * k) -
        4 * (a ^ 2 - b ^ 2) * (-(x.1 + x.2)) ^ (2 * (1 + k)) :=
    (quadRadicalStep_radicand_spec_sq a b hk).symm
  rcases eq_sign_mul_sqrt_of_sq_eq hsq with ⟨T, hT, hT_eq⟩
  have hTS : Complex.sqrt
      ((2 * a) ^ 2 * (-(x.1 + x.2)) ^ (2 * (k + 1)) -
        4 * (2 * b) ^ 2 * x.1 * x.2 * (-(x.1 + x.2)) ^ (2 * k) -
        4 * (a ^ 2 - b ^ 2) * (-(x.1 + x.2)) ^ (2 * (1 + k))) =
      T * (2 * b * (-(x.1 + x.2)) ^ k * (x.1 - x.2)) := by
    have hT2 : T ^ 2 = 1 := sign_sq hT
    calc
      Complex.sqrt _ = T ^ 2 * Complex.sqrt _ := by rw [hT2, one_mul]
      _ = T * (T * Complex.sqrt _) := by ring
      _ = T * (2 * b * (-(x.1 + x.2)) ^ k * (x.1 - x.2)) := by rw [← hT_eq]
  refine ⟨-(S * T), isSign_neg (isSign_mul hS hT), ?_⟩
  rw [linQuadStep_vieta_eq]
  have hpow : (-(x.1 + x.2)) ^ (k + 1) = (-(x.1 + x.2)) ^ k * (-(x.1 + x.2)) := by
    by_cases h0 : -(x.1 + x.2) = 0
    · have hxsum : x.1 + x.2 = 0 := neg_eq_zero.mp h0
      have hk_ne : k ≠ -1 := hk.resolve_right (not_not.mpr hxsum)
      have hk1 : k + 1 ≠ 0 := by omega
      rw [h0, zero_zpow (k + 1) hk1, mul_zero]
    · rw [zpow_add₀ h0, zpow_one]
  ext <;>
    simp only [quadRadicalStep_fst, quadRadicalStep_snd, quadRadicalDelta_apply, hTS, hpow] <;>
    ring

/-- Converse radical elimination correspondence: for any unit sign $S' \in \{+1, -1\}$ (away from
the $k = -1$ singularity $x_1 + x_2 = 0$), there exists a unit sign $S \in \{+1, -1\}$ such that
the rational/polynomial step `linQuadStep (2*a) (2*b) (-1) (-1) 0 0 1 S' k x` coincides with the
radical quadratic step `quadRadicalStep (2*a) (2*b) (a^2 - b^2) S k (2*k) (2*(1+k)) x`. -/
theorem exists_sign_linQuadStep_vieta_eq_quadRadicalStep (a b : ℂ) {S' : ℂ} (hS' : IsSign S')
    {k : ℤ} {x : ℂ × ℂ} (hk : k ≠ -1 ∨ x.1 + x.2 ≠ 0) :
    ∃ S : ℂ, IsSign S ∧
      linQuadStep (2 * a) (2 * b) (-1) (-1) 0 0 1 S' k x =
        quadRadicalStep (2 * a) (2 * b) (a ^ 2 - b ^ 2) S k (2 * k) (2 * (1 + k)) x := by
  rcases exists_sign_quadRadicalStep_eq_linQuadStep_vieta a b hS' hk with ⟨T', hT', hEq⟩
  rcases (isSign_iff S').mp hS' with rfl | rfl <;> rcases (isSign_iff T').mp hT' with rfl | rfl
  · exact ⟨1, hS', hEq.symm⟩
  · refine ⟨-1, isSign_neg hS', ?_⟩
    rw [quadRadicalStep_neg_sign, hEq, linQuadStep_vieta_eq, linQuadStep_vieta_eq]
    ext <;> simp only [Prod.fst_swap, Prod.snd_swap] <;> ring
  · refine ⟨1, (isSign_iff 1).mpr (Or.inl rfl), ?_⟩
    have hone : quadRadicalStep (2 * a) (2 * b) (a ^ 2 - b ^ 2) 1 k (2 * k) (2 * (1 + k)) x =
        (quadRadicalStep (2 * a) (2 * b) (a ^ 2 - b ^ 2) (-1) k (2 * k) (2 * (1 + k)) x).swap := by
      have h1 : (1 : ℂ) = -(-1 : ℂ) := by ring
      conv_lhs => rw [h1, quadRadicalStep_neg_sign]
    rw [hone, hEq, linQuadStep_vieta_eq, linQuadStep_vieta_eq]
    ext <;> simp only [Prod.fst_swap, Prod.snd_swap] <;> ring
  · exact ⟨-1, hS', hEq.symm⟩

end Papers.arxiv_1904_02150
