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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Data.Sym.Sym2

/-!
# Definitions for Solvable Discrete-Time Coupled Two-Variable Recursions

Core definitions for the discrete-time evolution equations, closed-form coefficient trajectories,
polynomial root-coefficient maps, and linear/quadratic variable transformations studied by
Calogero and Payandeh (`arXiv:1904.02150v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_02150.IsSign`, `Papers.arxiv_1904_02150.IsSignSeq`:
  Assigned sign values $S \in \{+1, -1\}$ and discrete-time sign sequences $S(\ell)$.
* `Papers.arxiv_1904_02150.coeffStep`, `Papers.arxiv_1904_02150.coeffSolY1`,
  `Papers.arxiv_1904_02150.coeffSolY2`, `Papers.arxiv_1904_02150.coeffSolY2Spec`:
  Triangular coefficient evolution and its general and geometric-sum closed-form trajectories.
* `Papers.arxiv_1904_02150.prevQuadStep`, `Papers.arxiv_1904_02150.quadPoly`,
  `Papers.arxiv_1904_02150.quadRootFormula`, `Papers.arxiv_1904_02150.quadRadicalStep`:
  Monic quadratic root-coefficient correspondence, symmetric quadratic model, and radical model.
* `Papers.arxiv_1904_02150.linQuadStep`, `Papers.arxiv_1904_02150.linQuadGamma`:
  Seven-parameter homogeneous/rational coupled evolution and linear-quadratic invariant map.
* `Papers.arxiv_1904_02150.cubicPoly`, `Papers.arxiv_1904_02150.cubicRootFormula`,
  `Papers.arxiv_1904_02150.cubicRadicalStep`, `Papers.arxiv_1904_02150.cubicStep`:
  Double-root monic cubic root-coefficient map, radical cubic evolution, and second main model.
* `Papers.arxiv_1904_02150.linChangeForward`, `Papers.arxiv_1904_02150.linChangeInverse`,
  `Papers.arxiv_1904_02150.linChangeStep`:
  Invertible two-variable linear transformation of the second main discrete-time model.

## Source correspondence

* Notation 1-1 (`main.tex`, lines 121--145): discrete time $\ell \in \mathbb{N}$, complex state
  pairs, integer exponents $k, q, r \in \mathbb{Z}$, and arbitrary signs $S(\ell) = \pm 1$.
* Labels `1xndotuEq1`, `xntildeOld`, `1x12tilde`, `1xntilde`, `Conda`, `1xndotk`
  (`main.tex`, lines 155--362): main evolution equations and parameter constraints.
* Labels `2y12tilde`, `2y12`, `2qrk`, `2y12Spec`, `y12x12`, `Poly1y2x1x2`, `1xnel`, `2EvEq1`,
  `gammaCase1`, `2Pol3`, `y123x12`, `2Solx12y12`, `2EvEq3`, `gammaCase2`
  (`main.tex`, lines 392--724): auxiliary coefficient system and root-evolution formulas.
* Labels `zx`, `f12`, `theta`, `landa12`, `yz`, `d`, `g123` (`main.tex`, lines 741--912):
  linear and linear-quadratic variable transformations.

## Formalization Notes

In `arXiv:1904.02150v1`, both the literal printed formulas from `main.tex` (suffixed `*Paper`
where a typographical discrepancy occurs) and the repaired algebraically exact counterparts are
defined here so downstream modules can formalize both counterexamples and sharp repaired theorems;
see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1904_02150

open Polynomial

/-! ### Signs and Trajectory Evolution Predicate -/

/-- Predicate asserting that a complex scalar $S$ is a unit sign $+1$ or $-1$. -/
def IsSign (S : ℂ) : Prop := S = 1 ∨ S = -1

@[simp]
theorem isSign_iff (S : ℂ) : IsSign S ↔ S = 1 ∨ S = -1 := by rfl

theorem isSign_one : IsSign 1 := Or.inl rfl

theorem isSign_neg_one : IsSign (-1) := Or.inr rfl

/-- Predicate asserting that $S : \mathbb{N} \to \mathbb{C}$ assigns a sign $\pm 1$ at every
discrete time $\ell$. -/
def IsSignSeq (S : ℕ → ℂ) : Prop := ∀ ℓ, IsSign (S ℓ)

@[simp]
theorem isSignSeq_iff (S : ℕ → ℂ) : IsSignSeq S ↔ ∀ ℓ, IsSign (S ℓ) := by rfl

/-- Predicate asserting that a discrete-time trajectory $z : \mathbb{N} \to \alpha$ evolves
according to the step family `step` ($\ell \mapsto z(\ell) \mapsto z(\ell + 1)$). -/
def EvolvesBy {α : Type*} (step : ℕ → α → α) (z : ℕ → α) : Prop :=
  ∀ ℓ, z (ℓ + 1) = step ℓ (z ℓ)

@[simp]
theorem evolvesBy_iff {α : Type*} (step : ℕ → α → α) (z : ℕ → α) :
    EvolvesBy step z ↔ ∀ ℓ, z (ℓ + 1) = step ℓ (z ℓ) := by rfl

/-! ### Auxiliary Coefficient System (`2y12tilde`, `2y12`, `2y12Spec`) -/

/-- One-step map of the auxiliary triangular coefficient system
$\tilde{y}_1 = \alpha y_1^{1+k}$, $\tilde{y}_2 = \beta^2 y_2 y_1^q + \gamma y_1^r$. -/
noncomputable def coeffStep (α β γ : ℂ) (k q r : ℤ) (y : ℂ × ℂ) : ℂ × ℂ :=
  (α * y.1 ^ (1 + k), β ^ 2 * y.2 * y.1 ^ q + γ * y.1 ^ r)

theorem coeffStep_def (α β γ : ℂ) (k q r : ℤ) :
    coeffStep α β γ k q r =
      fun y ↦ (α * y.1 ^ (1 + k), β ^ 2 * y.2 * y.1 ^ q + γ * y.1 ^ r) := by rfl

@[simp]
theorem coeffStep_fst (α β γ : ℂ) (k q r : ℤ) (y : ℂ × ℂ) :
    (coeffStep α β γ k q r y).1 = α * y.1 ^ (1 + k) := by rfl

@[simp]
theorem coeffStep_snd (α β γ : ℂ) (k q r : ℤ) (y : ℂ × ℂ) :
    (coeffStep α β γ k q r y).2 = β ^ 2 * y.2 * y.1 ^ q + γ * y.1 ^ r := by rfl

/-- Exponent combination $u = k r - (1 + k) q$ governing the inhomogeneous sum for $y_2(\ell)$. -/
def coeffExpU (k q r : ℤ) : ℤ := k * r - (1 + k) * q

@[simp]
theorem coeffExpU_apply (k q r : ℤ) : coeffExpU k q r = k * r - (1 + k) * q := by rfl

/-- Closed-form expression $\alpha^{((1+k)^\ell - 1)/k} y_1(0)^{(1+k)^\ell}$ for $y_1(\ell)$
when $k \neq 0$. -/
noncomputable def coeffSolY1 (α : ℂ) (k : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) : ℂ :=
  α ^ (((1 + k) ^ ℓ - 1) / k) * y0.1 ^ ((1 + k) ^ ℓ)

@[simp]
theorem coeffSolY1_apply (α : ℂ) (k : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolY1 α k y0 ℓ = α ^ (((1 + k) ^ ℓ - 1) / k) * y0.1 ^ ((1 + k) ^ ℓ) := by rfl

/-- Auxiliary finite-sum factor $Y_2(\ell)$ in the closed-form solution of $y_2(\ell)$. -/
noncomputable def coeffSolY2Aux (α β γ : ℂ) (k q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) : ℂ :=
  let u := coeffExpU k q r
  y0.2 + γ * ∑ s ∈ Finset.range ℓ,
    β ^ (-2 * ((s : ℤ) + 1)) *
      α ^ ((u * ((1 + k) ^ s - 1) + q * k * (s : ℤ)) / k ^ 2) *
      y0.1 ^ ((u * (1 + k) ^ s + q) / k)

@[simp]
theorem coeffSolY2Aux_apply (α β γ : ℂ) (k q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolY2Aux α β γ k q r y0 ℓ =
      y0.2 + γ * ∑ s ∈ Finset.range ℓ,
        β ^ (-2 * ((s : ℤ) + 1)) *
          α ^ ((coeffExpU k q r * ((1 + k) ^ s - 1) + q * k * (s : ℤ)) / k ^ 2) *
          y0.1 ^ ((coeffExpU k q r * (1 + k) ^ s + q) / k) := by rfl

/-- Closed-form expression for $y_2(\ell)$ in terms of `coeffSolY2Aux`. -/
noncomputable def coeffSolY2 (α β γ : ℂ) (k q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) : ℂ :=
  β ^ (2 * ℓ) *
    α ^ ((q * ((1 + k) ^ ℓ - k * (ℓ : ℤ) - 1)) / k ^ 2) *
    y0.1 ^ ((q * ((1 + k) ^ ℓ - 1)) / k) *
    coeffSolY2Aux α β γ k q r y0 ℓ

@[simp]
theorem coeffSolY2_apply (α β γ : ℂ) (k q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolY2 α β γ k q r y0 ℓ =
      β ^ (2 * ℓ) *
        α ^ ((q * ((1 + k) ^ ℓ - k * (ℓ : ℤ) - 1)) / k ^ 2) *
        y0.1 ^ ((q * ((1 + k) ^ ℓ - 1)) / k) *
        coeffSolY2Aux α β γ k q r y0 ℓ := by rfl

/-- Closed-form pair $(y_1(\ell), y_2(\ell))$ for the general auxiliary coefficient system. -/
noncomputable def coeffSol (α β γ : ℂ) (k q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) : ℂ × ℂ :=
  (coeffSolY1 α k y0 ℓ, coeffSolY2 α β γ k q r y0 ℓ)

@[simp]
theorem coeffSol_fst (α β γ : ℂ) (k q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    (coeffSol α β γ k q r y0 ℓ).1 = coeffSolY1 α k y0 ℓ := by rfl

@[simp]
theorem coeffSol_snd (α β γ : ℂ) (k q r : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    (coeffSol α β γ k q r y0 ℓ).2 = coeffSolY2 α β γ k q r y0 ℓ := by rfl

/-- Geometric-sum closed form for $Y_2(\ell)$ under $q = 2k$, $r = 2(1+k)$, and
$(\alpha / \beta)^2 \neq 1$. -/
noncomputable def coeffSolY2AuxSpec (α β γ : ℂ) (y0 : ℂ × ℂ) (ℓ : ℕ) : ℂ :=
  y0.2 + γ * β ^ (-2 : ℤ) * y0.1 ^ 2 * (((α / β) ^ (2 * ℓ) - 1) / ((α / β) ^ 2 - 1))

@[simp]
theorem coeffSolY2AuxSpec_apply (α β γ : ℂ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolY2AuxSpec α β γ y0 ℓ =
      y0.2 + γ * β ^ (-2 : ℤ) * y0.1 ^ 2 * (((α / β) ^ (2 * ℓ) - 1) / ((α / β) ^ 2 - 1)) := by rfl

/-- Closed-form expression for $y_2(\ell)$ in the geometric-sum specialization
$q = 2k$, $r = 2(1+k)$. -/
noncomputable def coeffSolY2Spec (α β γ : ℂ) (k : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) : ℂ :=
  β ^ (2 * ℓ) *
    α ^ ((2 * ((1 + k) ^ ℓ - k * (ℓ : ℤ) - 1)) / k) *
    y0.1 ^ (2 * ((1 + k) ^ ℓ - 1)) *
    coeffSolY2AuxSpec α β γ y0 ℓ

@[simp]
theorem coeffSolY2Spec_apply (α β γ : ℂ) (k : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    coeffSolY2Spec α β γ k y0 ℓ =
      β ^ (2 * ℓ) *
        α ^ ((2 * ((1 + k) ^ ℓ - k * (ℓ : ℤ) - 1)) / k) *
        y0.1 ^ (2 * ((1 + k) ^ ℓ - 1)) *
        coeffSolY2AuxSpec α β γ y0 ℓ := by rfl

/-- Closed-form pair $(y_1(\ell), y_2(\ell))$ in the specialization $q = 2k$, $r = 2(1+k)$. -/
noncomputable def coeffSolSpec (α β γ : ℂ) (k : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) : ℂ × ℂ :=
  (coeffSolY1 α k y0 ℓ, coeffSolY2Spec α β γ k y0 ℓ)

@[simp]
theorem coeffSolSpec_fst (α β γ : ℂ) (k : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    (coeffSolSpec α β γ k y0 ℓ).1 = coeffSolY1 α k y0 ℓ := by rfl

@[simp]
theorem coeffSolSpec_snd (α β γ : ℂ) (k : ℤ) (y0 : ℂ × ℂ) (ℓ : ℕ) :
    (coeffSolSpec α β γ k y0 ℓ).2 = coeffSolY2Spec α β γ k y0 ℓ := by rfl

/-! ### Quadratic Root-Coefficient Map, Symmetric Model, and Radical Quadratic Model -/

/-- Vieta map $(x_1, x_2) \mapsto (-(x_1 + x_2), x_1 x_2)$ sending two roots to the coefficients
of the monic quadratic polynomial $(z - x_1)(z - x_2) = z^2 + y_1 z + y_2$. -/
def quadVieta (x : ℂ × ℂ) : ℂ × ℂ :=
  (-(x.1 + x.2), x.1 * x.2)

@[simp]
theorem quadVieta_fst (x : ℂ × ℂ) : (quadVieta x).1 = -(x.1 + x.2) := by rfl

@[simp]
theorem quadVieta_snd (x : ℂ × ℂ) : (quadVieta x).2 = x.1 * x.2 := by rfl

/-- Monic second-degree polynomial $z^2 + y_1 z + y_2 \in \mathbb{C}[X]$. -/
noncomputable def quadPoly (y : ℂ × ℂ) : ℂ[X] :=
  X ^ 2 + C y.1 * X + C y.2

@[simp]
theorem quadPoly_apply (y : ℂ × ℂ) : quadPoly y = X ^ 2 + C y.1 * X + C y.2 := by rfl

/-- Unordered root pair $\{x_1, x_2\} \in \mathrm{Sym2}(\mathbb{C})$ representing two
indistinguishable dependent variables. -/
def unorderedPair (x : ℂ × ℂ) : Sym2 ℂ := s(x.1, x.2)

@[simp]
theorem unorderedPair_apply (x : ℂ × ℂ) : unorderedPair x = s(x.1, x.2) := by rfl

/-- Explicit quadratic root pair
$x_1 = \frac{1}{2}(-y_1 - \sqrt{y_1^2 - 4y_2})$,
$x_2 = \frac{1}{2}(-y_1 + \sqrt{y_1^2 - 4y_2})$ with optional branch sign $S = \pm 1$. -/
noncomputable def quadRootFormula (S : ℂ) (y : ℂ × ℂ) : ℂ × ℂ :=
  let disc := Complex.sqrt (y.1 ^ 2 - 4 * y.2)
  ((1 / 2 : ℂ) * (-y.1 - S * disc), (1 / 2 : ℂ) * (-y.1 + S * disc))

@[simp]
theorem quadRootFormula_fst (S : ℂ) (y : ℂ × ℂ) :
    (quadRootFormula S y).1 =
      (1 / 2 : ℂ) * (-y.1 - S * Complex.sqrt (y.1 ^ 2 - 4 * y.2)) := by rfl

@[simp]
theorem quadRootFormula_snd (S : ℂ) (y : ℂ × ℂ) :
    (quadRootFormula S y).2 =
      (1 / 2 : ℂ) * (-y.1 + S * Complex.sqrt (y.1 ^ 2 - 4 * y.2)) := by rfl

/-- Previous homogeneous second-degree symmetric discrete-time evolution
$\tilde{x}_1 = -(x_1 + x_2)(a(x_1 + x_2) + S b(x_1 - x_2))$,
$\tilde{x}_2 = -(x_1 + x_2)(a(x_1 + x_2) + S b(x_2 - x_1))$. -/
def prevQuadStep (a b S : ℂ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (-(x.1 + x.2) * (a * (x.1 + x.2) + S * b * (x.1 - x.2)),
   -(x.1 + x.2) * (a * (x.1 + x.2) + S * b * (x.2 - x.1)))

@[simp]
theorem prevQuadStep_fst (a b S : ℂ) (x : ℂ × ℂ) :
    (prevQuadStep a b S x).1 =
      -(x.1 + x.2) * (a * (x.1 + x.2) + S * b * (x.1 - x.2)) := by rfl

@[simp]
theorem prevQuadStep_snd (a b S : ℂ) (x : ℂ × ℂ) :
    (prevQuadStep a b S x).2 =
      -(x.1 + x.2) * (a * (x.1 + x.2) + S * b * (x.2 - x.1)) := by rfl

/-- Radical quantity $\Delta_1$ appearing in the general quadratic-root evolution (`2delta1`). -/
noncomputable def quadRadicalDelta (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) : ℂ :=
  S * Complex.sqrt
    (α ^ 2 * (-(x.1 + x.2)) ^ (2 * (k + 1)) -
      4 * β ^ 2 * x.1 * x.2 * (-(x.1 + x.2)) ^ q -
      4 * γ * (-(x.1 + x.2)) ^ r)

@[simp]
theorem quadRadicalDelta_apply (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    quadRadicalDelta α β γ S k q r x =
      S * Complex.sqrt
        (α ^ 2 * (-(x.1 + x.2)) ^ (2 * (k + 1)) -
          4 * β ^ 2 * x.1 * x.2 * (-(x.1 + x.2)) ^ q -
          4 * γ * (-(x.1 + x.2)) ^ r) := by rfl

/-- General quadratic-root discrete-time step featuring the square-root term $\Delta_1$
(`2EvEq1`). -/
noncomputable def quadRadicalStep (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) : ℂ × ℂ :=
  let d1 := quadRadicalDelta α β γ S k q r x
  ((1 / 2 : ℂ) * (-α * (-(x.1 + x.2)) ^ (k + 1) - d1),
   (1 / 2 : ℂ) * (-α * (-(x.1 + x.2)) ^ (k + 1) + d1))

@[simp]
theorem quadRadicalStep_fst (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    (quadRadicalStep α β γ S k q r x).1 =
      (1 / 2 : ℂ) *
        (-α * (-(x.1 + x.2)) ^ (k + 1) - quadRadicalDelta α β γ S k q r x) := by rfl

@[simp]
theorem quadRadicalStep_snd (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    (quadRadicalStep α β γ S k q r x).2 =
      (1 / 2 : ℂ) *
        (-α * (-(x.1 + x.2)) ^ (k + 1) + quadRadicalDelta α β γ S k q r x) := by rfl

/-! ### Seven-Parameter Linear-Quadratic Model (`1x12tilde` and Section 3 `yz`--`g123`) -/

/-- Quadratic-form denominator $B_1^2 C_2 + B_2^2 C_1 - B_1 B_2 C_3$ in the definition of $d$. -/
def linQuadDenom (B1 B2 C1 C2 C3 : ℂ) : ℂ :=
  B1 ^ 2 * C2 + B2 ^ 2 * C1 - B1 * B2 * C3

@[simp]
theorem linQuadDenom_apply (B1 B2 C1 C2 C3 : ℂ) :
    linQuadDenom B1 B2 C1 C2 C3 = B1 ^ 2 * C2 + B2 ^ 2 * C1 - B1 * B2 * C3 := by rfl

/-- Auxiliary parameter $d = \frac{1}{2}(B_1^2 C_2 + B_2^2 C_1 - B_1 B_2 C_3)^{-1}$. -/
noncomputable def linQuadD (B1 B2 C1 C2 C3 : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (linQuadDenom B1 B2 C1 C2 C3)⁻¹

@[simp]
theorem linQuadD_apply (B1 B2 C1 C2 C3 : ℂ) :
    linQuadD B1 B2 C1 C2 C3 = (1 / 2 : ℂ) * (linQuadDenom B1 B2 C1 C2 C3)⁻¹ := by rfl

/-- Auxiliary linear combinations $g_1 = 2 B_1 C_2 - B_2 C_3$, $g_2 = 2 B_2 C_1 - B_1 C_3$,
and $g_3 = B_2 C_3 - 2 B_1 C_2$. -/
def linQuadG1 (B1 B2 C2 C3 : ℂ) : ℂ := 2 * B1 * C2 - B2 * C3

/-- Second auxiliary parameter $g_2 = 2 B_2 C_1 - B_1 C_3$. -/
def linQuadG2 (B1 B2 C1 C3 : ℂ) : ℂ := 2 * B2 * C1 - B1 * C3

/-- Third auxiliary parameter $g_3 = B_2 C_3 - 2 B_1 C_2$. -/
def linQuadG3 (B1 B2 C2 C3 : ℂ) : ℂ := B2 * C3 - 2 * B1 * C2

@[simp]
theorem linQuadG1_apply (B1 B2 C2 C3 : ℂ) : linQuadG1 B1 B2 C2 C3 = 2 * B1 * C2 - B2 * C3 := by rfl

@[simp]
theorem linQuadG2_apply (B1 B2 C1 C3 : ℂ) : linQuadG2 B1 B2 C1 C3 = 2 * B2 * C1 - B1 * C3 := by rfl

@[simp]
theorem linQuadG3_apply (B1 B2 C2 C3 : ℂ) : linQuadG3 B1 B2 C2 C3 = B2 * C3 - 2 * B1 * C2 := by rfl

/-- Coefficient $E_{11} = d(\alpha g_1 B_1 + S \beta B_2 g_2)$ in (`1x12tilde`). -/
noncomputable def linQuadE11 (α β B1 B2 C1 C2 C3 S : ℂ) : ℂ :=
  let d := linQuadD B1 B2 C1 C2 C3
  d * (α * linQuadG1 B1 B2 C2 C3 * B1 + S * β * B2 * linQuadG2 B1 B2 C1 C3)

/-- Coefficient $E_{12} = d B_2 (\alpha g_1 + S \beta g_3)$ in (`1x12tilde`). -/
noncomputable def linQuadE12 (α β B1 B2 C1 C2 C3 S : ℂ) : ℂ :=
  let d := linQuadD B1 B2 C1 C2 C3
  d * B2 * (α * linQuadG1 B1 B2 C2 C3 + S * β * linQuadG3 B1 B2 C2 C3)

/-- Coefficient $E_{21} = \alpha (1 - B_1 d g_1)(B_1 / B_2) - B_1 d S \beta g_2$
in (`1x12tilde`). -/
noncomputable def linQuadE21 (α β B1 B2 C1 C2 C3 S : ℂ) : ℂ :=
  let d := linQuadD B1 B2 C1 C2 C3
  α * (1 - B1 * d * linQuadG1 B1 B2 C2 C3) * (B1 / B2) -
    B1 * d * S * β * linQuadG2 B1 B2 C1 C3

/-- Coefficient $E_{22} = \alpha (1 - B_1 d g_1) - B_1 d S \beta g_3$ in (`1x12tilde`). -/
noncomputable def linQuadE22 (α β B1 B2 C1 C2 C3 S : ℂ) : ℂ :=
  let d := linQuadD B1 B2 C1 C2 C3
  α * (1 - B1 * d * linQuadG1 B1 B2 C2 C3) -
    B1 * d * S * β * linQuadG3 B1 B2 C2 C3

@[simp]
theorem linQuadE11_apply (α β B1 B2 C1 C2 C3 S : ℂ) :
    linQuadE11 α β B1 B2 C1 C2 C3 S =
      linQuadD B1 B2 C1 C2 C3 *
        (α * linQuadG1 B1 B2 C2 C3 * B1 + S * β * B2 * linQuadG2 B1 B2 C1 C3) := by rfl

@[simp]
theorem linQuadE12_apply (α β B1 B2 C1 C2 C3 S : ℂ) :
    linQuadE12 α β B1 B2 C1 C2 C3 S =
      linQuadD B1 B2 C1 C2 C3 * B2 *
        (α * linQuadG1 B1 B2 C2 C3 + S * β * linQuadG3 B1 B2 C2 C3) := by rfl

@[simp]
theorem linQuadE21_apply (α β B1 B2 C1 C2 C3 S : ℂ) :
    linQuadE21 α β B1 B2 C1 C2 C3 S =
      α * (1 - B1 * linQuadD B1 B2 C1 C2 C3 * linQuadG1 B1 B2 C2 C3) * (B1 / B2) -
        B1 * linQuadD B1 B2 C1 C2 C3 * S * β * linQuadG2 B1 B2 C1 C3 := by rfl

@[simp]
theorem linQuadE22_apply (α β B1 B2 C1 C2 C3 S : ℂ) :
    linQuadE22 α β B1 B2 C1 C2 C3 S =
      α * (1 - B1 * linQuadD B1 B2 C1 C2 C3 * linQuadG1 B1 B2 C2 C3) -
        B1 * linQuadD B1 B2 C1 C2 C3 * S * β * linQuadG3 B1 B2 C2 C3 := by rfl

/-- First main discrete-time evolution step (`1x12tilde`), coinciding with the Section 3
linear-quadratic evolution:
$\tilde{x}_n = (B_1 x_1 + B_2 x_2)^k (E_{n1} x_1 + E_{n2} x_2)$ for $n = 1, 2$. -/
noncomputable def linQuadStep (α β B1 B2 C1 C2 C3 S : ℂ) (k : ℤ) (x : ℂ × ℂ) : ℂ × ℂ :=
  let L := (B1 * x.1 + B2 * x.2) ^ k
  (L * (linQuadE11 α β B1 B2 C1 C2 C3 S * x.1 + linQuadE12 α β B1 B2 C1 C2 C3 S * x.2),
   L * (linQuadE21 α β B1 B2 C1 C2 C3 S * x.1 + linQuadE22 α β B1 B2 C1 C2 C3 S * x.2))

@[simp]
theorem linQuadStep_fst (α β B1 B2 C1 C2 C3 S : ℂ) (k : ℤ) (x : ℂ × ℂ) :
    (linQuadStep α β B1 B2 C1 C2 C3 S k x).1 =
      (B1 * x.1 + B2 * x.2) ^ k *
        (linQuadE11 α β B1 B2 C1 C2 C3 S * x.1 + linQuadE12 α β B1 B2 C1 C2 C3 S * x.2) := by rfl

@[simp]
theorem linQuadStep_snd (α β B1 B2 C1 C2 C3 S : ℂ) (k : ℤ) (x : ℂ × ℂ) :
    (linQuadStep α β B1 B2 C1 C2 C3 S k x).2 =
      (B1 * x.1 + B2 * x.2) ^ k *
        (linQuadE21 α β B1 B2 C1 C2 C3 S * x.1 + linQuadE22 α β B1 B2 C1 C2 C3 S * x.2) := by rfl

/-- Linear-quadratic invariant map
$(z_1, z_2) \mapsto (B_1 z_1 + B_2 z_2,\; C_1 z_1^2 + C_2 z_2^2 + C_3 z_1 z_2)$ (`yz`). -/
def linQuadMap (B1 B2 C1 C2 C3 : ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (B1 * z.1 + B2 * z.2, C1 * z.1 ^ 2 + C2 * z.2 ^ 2 + C3 * z.1 * z.2)

@[simp]
theorem linQuadMap_fst (B1 B2 C1 C2 C3 : ℂ) (z : ℂ × ℂ) :
    (linQuadMap B1 B2 C1 C2 C3 z).1 = B1 * z.1 + B2 * z.2 := by rfl

@[simp]
theorem linQuadMap_snd (B1 B2 C1 C2 C3 : ℂ) (z : ℂ × ℂ) :
    (linQuadMap B1 B2 C1 C2 C3 z).2 = C1 * z.1 ^ 2 + C2 * z.2 ^ 2 + C3 * z.1 * z.2 := by rfl

/-- Parameter
$\gamma = \frac{(C_3^2 - 4 C_1 C_2)(\beta^2 - \alpha^2)}{4(B_1^2 C_2 + B_2^2 C_1 - B_1 B_2 C_3)}$
eliminating the radical in the general linear-quadratic reduction. -/
noncomputable def linQuadGamma (α β B1 B2 C1 C2 C3 : ℂ) : ℂ :=
  ((C3 ^ 2 - 4 * C1 * C2) * (β ^ 2 - α ^ 2)) / (4 * linQuadDenom B1 B2 C1 C2 C3)

@[simp]
theorem linQuadGamma_apply (α β B1 B2 C1 C2 C3 : ℂ) :
    linQuadGamma α β B1 B2 C1 C2 C3 =
      ((C3 ^ 2 - 4 * C1 * C2) * (β ^ 2 - α ^ 2)) / (4 * linQuadDenom B1 B2 C1 C2 C3) := by rfl

/-- Explicit inversion map $(y_1, y_2) \mapsto (z_1, z_2)$ for the linear-quadratic system (`yz`),
with branch sign $S = \pm 1$. -/
noncomputable def linQuadInverse (B1 B2 C1 C2 C3 S : ℂ) (y : ℂ × ℂ) : ℂ × ℂ :=
  let f := linQuadDenom B1 B2 C1 C2 C3 / B2 ^ 2
  let g := (B2 * C3 - 2 * B1 * C2) * y.1 / B2 ^ 2
  let h := (C2 * y.1 ^ 2 - B2 ^ 2 * y.2) / B2 ^ 2
  let Γ := Complex.sqrt (g ^ 2 - 4 * f * h)
  let z1 := (-g + S * Γ) / (2 * f)
  (z1, (y.1 - B1 * z1) / B2)

@[simp]
theorem linQuadInverse_fst (B1 B2 C1 C2 C3 S : ℂ) (y : ℂ × ℂ) :
    (linQuadInverse B1 B2 C1 C2 C3 S y).1 =
      (-((B2 * C3 - 2 * B1 * C2) * y.1 / B2 ^ 2) +
        S * Complex.sqrt
          (((B2 * C3 - 2 * B1 * C2) * y.1 / B2 ^ 2) ^ 2 -
            4 * (linQuadDenom B1 B2 C1 C2 C3 / B2 ^ 2) *
              ((C2 * y.1 ^ 2 - B2 ^ 2 * y.2) / B2 ^ 2))) /
        (2 * (linQuadDenom B1 B2 C1 C2 C3 / B2 ^ 2)) := by rfl

@[simp]
theorem linQuadInverse_snd (B1 B2 C1 C2 C3 S : ℂ) (y : ℂ × ℂ) :
    (linQuadInverse B1 B2 C1 C2 C3 S y).2 =
      (y.1 - B1 * (linQuadInverse B1 B2 C1 C2 C3 S y).1) / B2 := by rfl

/-- Resultant expression $(a_{11} a_{22} - a_{21} a_{12})^2 +
(a_{13} a_{21} - a_{11} a_{23})(a_{13} a_{22} - a_{12} a_{23})$ constraining the six quadratic
coefficients when both right-hand sides share a nontrivial linear factor (`Conda`). -/
def commonZeroConstraint (a11 a12 a13 a21 a22 a23 : ℂ) : ℂ :=
  (a11 * a22 - a21 * a12) ^ 2 +
    (a13 * a21 - a11 * a23) * (a13 * a22 - a12 * a23)

@[simp]
theorem commonZeroConstraint_apply (a11 a12 a13 a21 a22 a23 : ℂ) :
    commonZeroConstraint a11 a12 a13 a21 a22 a23 =
      (a11 * a22 - a21 * a12) ^ 2 +
        (a13 * a21 - a11 * a23) * (a13 * a22 - a12 * a23) := by rfl

/-! ### Double-Root Cubic Map, Radical Cubic Model, and Second Main Model -/

/-- First two Vieta coefficients $(y_1, y_2) = (-(2 x_1 + x_2),\; x_1 (x_1 + 2 x_2))$ of the
double-root monic cubic $(z - x_1)^2 (z - x_2)$ (`y123x12`). -/
def cubicVieta12 (x : ℂ × ℂ) : ℂ × ℂ :=
  (-(2 * x.1 + x.2), x.1 * (x.1 + 2 * x.2))

@[simp]
theorem cubicVieta12_fst (x : ℂ × ℂ) : (cubicVieta12 x).1 = -(2 * x.1 + x.2) := by rfl

@[simp]
theorem cubicVieta12_snd (x : ℂ × ℂ) : (cubicVieta12 x).2 = x.1 * (x.1 + 2 * x.2) := by rfl

/-- Constant coefficient $y_3 = -x_1^2 x_2$ of $(z - x_1)^2 (z - x_2)$ (`y123x12`). -/
def cubicVieta3 (x : ℂ × ℂ) : ℂ := -x.1 ^ 2 * x.2

@[simp]
theorem cubicVieta3_apply (x : ℂ × ℂ) : cubicVieta3 x = -x.1 ^ 2 * x.2 := by rfl

/-- Monic third-degree polynomial $z^3 + y_1 z^2 + y_2 z + y_3 \in \mathbb{C}[X]$ (`Pol3`). -/
noncomputable def cubicPoly (y1 y2 y3 : ℂ) : ℂ[X] :=
  X ^ 3 + C y1 * X ^ 2 + C y2 * X + C y3

@[simp]
theorem cubicPoly_apply (y1 y2 y3 : ℂ) :
    cubicPoly y1 y2 y3 = X ^ 3 + C y1 * X ^ 2 + C y2 * X + C y3 := by rfl

/-- Algebraic formula expressing $y_3$ in terms of $(y_1, y_2)$ and a chosen square root of
$y_1^2 - 3 y_2$:
$y_3 = \frac{-2 y_1^3 + 9 y_1 y_2 + 2 S (\sqrt{y_1^2 - 3 y_2})^3}{27}$. -/
noncomputable def cubicY3Formula (S : ℂ) (y : ℂ × ℂ) : ℂ :=
  (-2 * y.1 ^ 3 + 9 * y.1 * y.2 + 2 * S * Complex.sqrt (y.1 ^ 2 - 3 * y.2) ^ 3) / 27

@[simp]
theorem cubicY3Formula_apply (S : ℂ) (y : ℂ × ℂ) :
    cubicY3Formula S y =
      (-2 * y.1 ^ 3 + 9 * y.1 * y.2 + 2 * S * Complex.sqrt (y.1 ^ 2 - 3 * y.2) ^ 3) / 27 := by rfl

/-- Exact root-recovery formula for $(x_1, x_2)$ from $(y_1, y_2)$ for the double-root cubic:
$x_1 = \frac{1}{3}(-y_1 - S \sqrt{y_1^2 - 3 y_2})$,
$x_2 = \frac{1}{3}(-y_1 + 2 S \sqrt{y_1^2 - 3 y_2})$ (repaired prefactor $1/3$ in place of $1/2$
in `2Solx12y12`). -/
noncomputable def cubicRootFormula (S : ℂ) (y : ℂ × ℂ) : ℂ × ℂ :=
  let w := Complex.sqrt (y.1 ^ 2 - 3 * y.2)
  ((1 / 3 : ℂ) * (-y.1 - S * w), (1 / 3 : ℂ) * (-y.1 + 2 * S * w))

@[simp]
theorem cubicRootFormula_fst (S : ℂ) (y : ℂ × ℂ) :
    (cubicRootFormula S y).1 =
      (1 / 3 : ℂ) * (-y.1 - S * Complex.sqrt (y.1 ^ 2 - 3 * y.2)) := by rfl

@[simp]
theorem cubicRootFormula_snd (S : ℂ) (y : ℂ × ℂ) :
    (cubicRootFormula S y).2 =
      (1 / 3 : ℂ) * (-y.1 + 2 * S * Complex.sqrt (y.1 ^ 2 - 3 * y.2)) := by rfl

/-- Literal printed root formula (`2Solx12y12`) with prefactor $1/2$, retained to certify the
discrepancy in `README.md#formalization-notes`. -/
noncomputable def cubicRootFormulaPaper (S : ℂ) (y : ℂ × ℂ) : ℂ × ℂ :=
  let w := Complex.sqrt (y.1 ^ 2 - 3 * y.2)
  ((1 / 2 : ℂ) * (-y.1 - S * w), (1 / 2 : ℂ) * (-y.1 + 2 * S * w))

@[simp]
theorem cubicRootFormulaPaper_fst (S : ℂ) (y : ℂ × ℂ) :
    (cubicRootFormulaPaper S y).1 =
      (1 / 2 : ℂ) * (-y.1 - S * Complex.sqrt (y.1 ^ 2 - 3 * y.2)) := by rfl

@[simp]
theorem cubicRootFormulaPaper_snd (S : ℂ) (y : ℂ × ℂ) :
    (cubicRootFormulaPaper S y).2 =
      (1 / 2 : ℂ) * (-y.1 + 2 * S * Complex.sqrt (y.1 ^ 2 - 3 * y.2)) := by rfl

/-- Exact radical quantity $\Delta$ for the double-root cubic evolution, defined as the square
root of $\alpha^2 (-(2x_1+x_2))^{2(k+1)} - 3\beta^2 x_1(x_1+2x_2)(-(2x_1+x_2))^q
- 3\gamma(-(2x_1+x_2))^r$. -/
noncomputable def cubicRadicalDelta (α β γ : ℂ) (k q r : ℤ) (x : ℂ × ℂ) : ℂ :=
  Complex.sqrt
    (α ^ 2 * (-(2 * x.1 + x.2)) ^ (2 * (k + 1)) -
      3 * β ^ 2 * (x.1 * (x.1 + 2 * x.2)) * (-(2 * x.1 + x.2)) ^ q -
      3 * γ * (-(2 * x.1 + x.2)) ^ r)

@[simp]
theorem cubicRadicalDelta_apply (α β γ : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    cubicRadicalDelta α β γ k q r x =
      Complex.sqrt
        (α ^ 2 * (-(2 * x.1 + x.2)) ^ (2 * (k + 1)) -
          3 * β ^ 2 * (x.1 * (x.1 + 2 * x.2)) * (-(2 * x.1 + x.2)) ^ q -
          3 * γ * (-(2 * x.1 + x.2)) ^ r) := by rfl

/-- Exact radical discrete-time evolution step for the double-root cubic roots:
$\tilde{x}_n = \frac{1}{3}(-\alpha (-(2x_1+x_2))^{k+1} + (-1)^n n S \Delta)$. -/
noncomputable def cubicRadicalStep (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) : ℂ × ℂ :=
  let Δ := cubicRadicalDelta α β γ k q r x
  ((1 / 3 : ℂ) * (-α * (-(2 * x.1 + x.2)) ^ (k + 1) - S * Δ),
   (1 / 3 : ℂ) * (-α * (-(2 * x.1 + x.2)) ^ (k + 1) + 2 * S * Δ))

@[simp]
theorem cubicRadicalStep_fst (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    (cubicRadicalStep α β γ S k q r x).1 =
      (1 / 3 : ℂ) *
        (-α * (-(2 * x.1 + x.2)) ^ (k + 1) - S * cubicRadicalDelta α β γ k q r x) := by rfl

@[simp]
theorem cubicRadicalStep_snd (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    (cubicRadicalStep α β γ S k q r x).2 =
      (1 / 3 : ℂ) *
        (-α * (-(2 * x.1 + x.2)) ^ (k + 1) + 2 * S * cubicRadicalDelta α β γ k q r x) := by rfl

/-- Literal printed radical step (`2EvEq3`) in `main.tex`, retained to certify the discrepancy in
`README.md#formalization-notes`. -/
noncomputable def cubicRadicalStepPaper (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) : ℂ × ℂ :=
  let Δ := Complex.sqrt
    (α ^ 2 * (-(2 * x.1 + x.2)) ^ (2 * (k + 1)) -
      3 * β ^ 2 * x.1 ^ 2 * x.2 * (-(2 * x.1 + x.2)) ^ q -
      3 * γ * (-(2 * x.1 + x.2)) ^ r)
  ((1 / 2 : ℂ) * (-α * (-(2 * x.1 + x.2)) ^ (k + 1) - S * Δ),
   (1 / 2 : ℂ) * (-α * (-(2 * x.1 + x.2)) ^ (k + 1) + S * Δ))

@[simp]
theorem cubicRadicalStepPaper_fst (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    (cubicRadicalStepPaper α β γ S k q r x).1 =
      (1 / 2 : ℂ) * (-α * (-(2 * x.1 + x.2)) ^ (k + 1) -
        S * Complex.sqrt
          (α ^ 2 * (-(2 * x.1 + x.2)) ^ (2 * (k + 1)) -
            3 * β ^ 2 * x.1 ^ 2 * x.2 * (-(2 * x.1 + x.2)) ^ q -
            3 * γ * (-(2 * x.1 + x.2)) ^ r)) := by rfl

@[simp]
theorem cubicRadicalStepPaper_snd (α β γ S : ℂ) (k q r : ℤ) (x : ℂ × ℂ) :
    (cubicRadicalStepPaper α β γ S k q r x).2 =
      (1 / 2 : ℂ) * (-α * (-(2 * x.1 + x.2)) ^ (k + 1) +
        S * Complex.sqrt
          (α ^ 2 * (-(2 * x.1 + x.2)) ^ (2 * (k + 1)) -
            3 * β ^ 2 * x.1 ^ 2 * x.2 * (-(2 * x.1 + x.2)) ^ q -
            3 * γ * (-(2 * x.1 + x.2)) ^ r)) := by rfl

/-- Second main discrete-time evolution step (`1xndotk`):
$\tilde{x}_1 = (2x_1 + x_2)^k ((-1)^k a (2x_1 + x_2) - S b (x_1 - x_2))$,
$\tilde{x}_2 = (2x_1 + x_2)^k ((-1)^k a (2x_1 + x_2) + 2 S b (x_1 - x_2))$. -/
noncomputable def cubicStep (a b S : ℂ) (k : ℤ) (x : ℂ × ℂ) : ℂ × ℂ :=
  let w := 2 * x.1 + x.2
  (w ^ k * ((-1 : ℂ) ^ k * a * w - S * b * (x.1 - x.2)),
   w ^ k * ((-1 : ℂ) ^ k * a * w + 2 * S * b * (x.1 - x.2)))

@[simp]
theorem cubicStep_fst (a b S : ℂ) (k : ℤ) (x : ℂ × ℂ) :
    (cubicStep a b S k x).1 =
      (2 * x.1 + x.2) ^ k *
        ((-1 : ℂ) ^ k * a * (2 * x.1 + x.2) - S * b * (x.1 - x.2)) := by rfl

@[simp]
theorem cubicStep_snd (a b S : ℂ) (k : ℤ) (x : ℂ × ℂ) :
    (cubicStep a b S k x).2 =
      (2 * x.1 + x.2) ^ k *
        ((-1 : ℂ) ^ k * a * (2 * x.1 + x.2) + 2 * S * b * (x.1 - x.2)) := by rfl

/-! ### Section 3 Invertible Linear Change of Variables (`zx`, `f12`, `theta`, `landa12`) -/

/-- Determinant $D = A_{11} A_{22} - A_{12} A_{21}$ of the $2 \times 2$ linear change of
variables (`zx`). -/
def linChangeDet (A11 A12 A21 A22 : ℂ) : ℂ :=
  A11 * A22 - A12 * A21

@[simp]
theorem linChangeDet_apply (A11 A12 A21 A22 : ℂ) :
    linChangeDet A11 A12 A21 A22 = A11 * A22 - A12 * A21 := by rfl

/-- Forward linear change of dependent variables
$(x_1, x_2) \mapsto (A_{11} x_1 + A_{12} x_2,\; A_{21} x_1 + A_{22} x_2)$ (`zx`). -/
def linChangeForward (A11 A12 A21 A22 : ℂ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (A11 * x.1 + A12 * x.2, A21 * x.1 + A22 * x.2)

@[simp]
theorem linChangeForward_fst (A11 A12 A21 A22 : ℂ) (x : ℂ × ℂ) :
    (linChangeForward A11 A12 A21 A22 x).1 = A11 * x.1 + A12 * x.2 := by rfl

@[simp]
theorem linChangeForward_snd (A11 A12 A21 A22 : ℂ) (x : ℂ × ℂ) :
    (linChangeForward A11 A12 A21 A22 x).2 = A21 * x.1 + A22 * x.2 := by rfl

/-- Inverse linear change of dependent variables
$(z_1, z_2) \mapsto ((A_{22} z_1 - A_{12} z_2)/D,\; (-A_{21} z_1 + A_{11} z_2)/D)$ (`zx`). -/
noncomputable def linChangeInverse (A11 A12 A21 A22 : ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  let D := linChangeDet A11 A12 A21 A22
  ((A22 * z.1 - A12 * z.2) / D, (-A21 * z.1 + A11 * z.2) / D)

@[simp]
theorem linChangeInverse_fst (A11 A12 A21 A22 : ℂ) (z : ℂ × ℂ) :
    (linChangeInverse A11 A12 A21 A22 z).1 =
      (A22 * z.1 - A12 * z.2) / linChangeDet A11 A12 A21 A22 := by rfl

@[simp]
theorem linChangeInverse_snd (A11 A12 A21 A22 : ℂ) (z : ℂ × ℂ) :
    (linChangeInverse A11 A12 A21 A22 z).2 =
      (-A21 * z.1 + A11 * z.2) / linChangeDet A11 A12 A21 A22 := by rfl

/-- Parameter combination $\theta_{k; n_1, n_2; m} = (-1)^k n_1 a + (-1)^m n_2 S b$ (`theta`). -/
noncomputable def thetaParam (a b S : ℂ) (k : ℤ) (n1 n2 m : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * (n1 : ℂ) * a + (-1 : ℂ) ^ m * (n2 : ℂ) * S * b

@[simp]
theorem thetaParam_apply (a b S : ℂ) (k : ℤ) (n1 n2 m : ℕ) :
    thetaParam a b S k n1 n2 m =
      (-1 : ℂ) ^ k * (n1 : ℂ) * a + (-1 : ℂ) ^ m * (n2 : ℂ) * S * b := by rfl

/-- Exact linear forms $f_n(z_1, z_2; k)$ ($n \in \{1, 2\}$) satisfying
$f_n(z_1, z_2; k) = D \cdot ((-1)^k a (2 x_1 + x_2) + (-1)^n n S b (x_1 - x_2))$ under (`zx`). -/
noncomputable def linChangeF (a b S A11 A12 A21 A22 : ℂ) (k : ℤ) (n : ℕ) (z : ℂ × ℂ) : ℂ :=
  (thetaParam a b S k 2 n n * A22 - thetaParam a b S k 1 n (n + 1) * A21) * z.1 +
    (thetaParam a b S k 1 n (n + 1) * A11 - thetaParam a b S k 2 n n * A12) * z.2

@[simp]
theorem linChangeF_apply (a b S A11 A12 A21 A22 : ℂ) (k : ℤ) (n : ℕ) (z : ℂ × ℂ) :
    linChangeF a b S A11 A12 A21 A22 k n z =
      (thetaParam a b S k 2 n n * A22 - thetaParam a b S k 1 n (n + 1) * A21) * z.1 +
        (thetaParam a b S k 1 n (n + 1) * A11 - thetaParam a b S k 2 n n * A12) * z.2 := by rfl

/-- Literal printed linear forms (`f12`) from `main.tex`, retained to certify the parity-index and
sign discrepancy in `README.md#formalization-notes`. -/
noncomputable def linChangeFPaper (a b S A11 A12 A21 A22 : ℂ) (k : ℤ) (n : ℕ) (z : ℂ × ℂ) : ℂ :=
  (thetaParam a b S k 2 n 1 * A22 - thetaParam a b S k 1 n 1 * A21) * z.1 +
    (thetaParam a b S k 1 n 0 * A11 + thetaParam a b S k 2 n 0 * A12) * z.2

@[simp]
theorem linChangeFPaper_apply (a b S A11 A12 A21 A22 : ℂ) (k : ℤ) (n : ℕ) (z : ℂ × ℂ) :
    linChangeFPaper a b S A11 A12 A21 A22 k n z =
      (thetaParam a b S k 2 n 1 * A22 - thetaParam a b S k 1 n 1 * A21) * z.1 +
        (thetaParam a b S k 1 n 0 * A11 + thetaParam a b S k 2 n 0 * A12) * z.2 := by rfl

/-- Exact transformed discrete-time step for $(z_1, z_2) = A (x_1, x_2)$ induced by (`1xndotk`). -/
noncomputable def linChangeStep (a b S A11 A12 A21 A22 : ℂ) (k : ℤ) (z : ℂ × ℂ) : ℂ × ℂ :=
  let D := linChangeDet A11 A12 A21 A22
  let pref := D ^ (-(k + 1)) * ((2 * A22 - A21) * z.1 + (A11 - 2 * A12) * z.2) ^ k
  let f1 := linChangeF a b S A11 A12 A21 A22 k 1 z
  let f2 := linChangeF a b S A11 A12 A21 A22 k 2 z
  (pref * (A11 * f1 + A12 * f2), pref * (A21 * f1 + A22 * f2))

@[simp]
theorem linChangeStep_fst (a b S A11 A12 A21 A22 : ℂ) (k : ℤ) (z : ℂ × ℂ) :
    (linChangeStep a b S A11 A12 A21 A22 k z).1 =
      linChangeDet A11 A12 A21 A22 ^ (-(k + 1)) *
        ((2 * A22 - A21) * z.1 + (A11 - 2 * A12) * z.2) ^ k *
        (A11 * linChangeF a b S A11 A12 A21 A22 k 1 z +
          A12 * linChangeF a b S A11 A12 A21 A22 k 2 z) := by rfl

@[simp]
theorem linChangeStep_snd (a b S A11 A12 A21 A22 : ℂ) (k : ℤ) (z : ℂ × ℂ) :
    (linChangeStep a b S A11 A12 A21 A22 k z).2 =
      linChangeDet A11 A12 A21 A22 ^ (-(k + 1)) *
        ((2 * A22 - A21) * z.1 + (A11 - 2 * A12) * z.2) ^ k *
        (A21 * linChangeF a b S A11 A12 A21 A22 k 1 z +
          A22 * linChangeF a b S A11 A12 A21 A22 k 2 z) := by rfl

/-- Literal printed transformed discrete-time step from Section 3 of `main.tex`, using
`linChangeFPaper`. -/
noncomputable def linChangeStepPaper (a b S A11 A12 A21 A22 : ℂ) (k : ℤ) (z : ℂ × ℂ) : ℂ × ℂ :=
  let D := linChangeDet A11 A12 A21 A22
  let pref := D ^ (-(k + 1)) * ((2 * A22 - A21) * z.1 + (A11 - 2 * A12) * z.2) ^ k
  let f1 := linChangeFPaper a b S A11 A12 A21 A22 k 1 z
  let f2 := linChangeFPaper a b S A11 A12 A21 A22 k 2 z
  (pref * (A11 * f1 + A12 * f2), pref * (A21 * f1 + A22 * f2))

@[simp]
theorem linChangeStepPaper_fst (a b S A11 A12 A21 A22 : ℂ) (k : ℤ) (z : ℂ × ℂ) :
    (linChangeStepPaper a b S A11 A12 A21 A22 k z).1 =
      linChangeDet A11 A12 A21 A22 ^ (-(k + 1)) *
        ((2 * A22 - A21) * z.1 + (A11 - 2 * A12) * z.2) ^ k *
        (A11 * linChangeFPaper a b S A11 A12 A21 A22 k 1 z +
          A12 * linChangeFPaper a b S A11 A12 A21 A22 k 2 z) := by rfl

@[simp]
theorem linChangeStepPaper_snd (a b S A11 A12 A21 A22 : ℂ) (k : ℤ) (z : ℂ × ℂ) :
    (linChangeStepPaper a b S A11 A12 A21 A22 k z).2 =
      linChangeDet A11 A12 A21 A22 ^ (-(k + 1)) *
        ((2 * A22 - A21) * z.1 + (A11 - 2 * A12) * z.2) ^ k *
        (A21 * linChangeFPaper a b S A11 A12 A21 A22 k 1 z +
          A22 * linChangeFPaper a b S A11 A12 A21 A22 k 2 z) := by rfl

/-- Auxiliary coefficients $\lambda_1 = -(2 A_{12} - A_{11})$ and $\lambda_2 = 2 A_{22} - A_{21}$
defined in (`landa12`). -/
def linChangeLambda1 (A11 A12 : ℂ) : ℂ := -(2 * A12 - A11)

/-- Second auxiliary coefficient $\lambda_2 = 2 A_{22} - A_{21}$ defined in (`landa12`). -/
def linChangeLambda2 (A21 A22 : ℂ) : ℂ := 2 * A22 - A21

@[simp]
theorem linChangeLambda1_apply (A11 A12 : ℂ) : linChangeLambda1 A11 A12 = -(2 * A12 - A11) := by rfl

@[simp]
theorem linChangeLambda2_apply (A21 A22 : ℂ) : linChangeLambda2 A21 A22 = 2 * A22 - A21 := by rfl

end Papers.arxiv_1904_02150
