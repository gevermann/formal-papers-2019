module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Solvable Dynamical Systems in the Plane with Polynomial Interactions", arXiv:1904.02151
   (v1), https://arxiv.org/abs/1904.02151. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Definitions for Solvable Planar Polynomial Dynamical Systems (`arXiv:1904.02151v1`)

This module defines the four coupled first-order polynomial ODE systems studied by
Calogero and Payandeh (*Solvable Dynamical Systems in the Plane with Polynomial Interactions*,
`arXiv:1904.02151v1`), together with their Vieta and double-root cubic root-to-coefficient maps,
auxiliary solvable coefficient ODE systems, affine and scaling variants (Section 4.1–4.2),
and covariant real planar 2-vector reformulations (Section 4.3).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1904_02151

open Real Complex
open scoped RealInnerProductSpace

/-! ### Four Target Planar Polynomial Dynamical Systems (Section 1, Eqs. 11–14) -/

/-- Right-hand side of **Example 1** (`main.tex` Eq. 11, `\label{Ex11}`):
`ẋ_n = a + b * (x_n^2 - 4 * x_1 * x_2 - x_{n+1}^2)` (`n = 1, 2 mod 2`). -/
def example1Vec {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![a + b * (x 0 ^ 2 - 4 * x 0 * x 1 - x 1 ^ 2),
    a + b * (x 1 ^ 2 - 4 * x 0 * x 1 - x 0 ^ 2)]

@[simp]
theorem example1Vec_zero {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) :
    example1Vec a b x 0 = a + b * (x 0 ^ 2 - 4 * x 0 * x 1 - x 1 ^ 2) := rfl

@[simp]
theorem example1Vec_one {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) :
    example1Vec a b x 1 = a + b * (x 1 ^ 2 - 4 * x 0 * x 1 - x 0 ^ 2) := rfl

/-- Solution predicate on `s : Set ℝ` for **Example 1** (`\label{Ex11}`). -/
def IsExample1SolOn (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (example1Vec a b (x t)) t

@[simp]
theorem isExample1SolOn_iff (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample1SolOn a b x s ↔ ∀ t ∈ s, HasDerivAt x (example1Vec a b (x t)) t := Iff.rfl

/-- Global solution predicate on `ℝ` for **Example 1** (`\label{Ex11}`). -/
abbrev IsExample1Sol (a b : ℂ) (x : ℝ → Fin 2 → ℂ) : Prop :=
  IsExample1SolOn a b x Set.univ

/-- Right-hand side of **Example 2** (`main.tex` Eq. 12, `\label{Ex21}`):
`ẋ_1 = a + b * (x_1^2 + 7 * x_1 * x_2 + x_2^2)`,
`ẋ_2 = a + b * (7 * x_1^2 + 4 * x_1 * x_2 - 2 * x_2^2)`. -/
def example2Vec {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![a + b * (x 0 ^ 2 + 7 * x 0 * x 1 + x 1 ^ 2),
    a + b * (7 * x 0 ^ 2 + 4 * x 0 * x 1 - 2 * x 1 ^ 2)]

@[simp]
theorem example2Vec_zero {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) :
    example2Vec a b x 0 = a + b * (x 0 ^ 2 + 7 * x 0 * x 1 + x 1 ^ 2) := rfl

@[simp]
theorem example2Vec_one {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) :
    example2Vec a b x 1 = a + b * (7 * x 0 ^ 2 + 4 * x 0 * x 1 - 2 * x 1 ^ 2) := rfl

/-- Solution predicate on `s : Set ℝ` for **Example 2** (`\label{Ex21}`). -/
def IsExample2SolOn (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (example2Vec a b (x t)) t

@[simp]
theorem isExample2SolOn_iff (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample2SolOn a b x s ↔ ∀ t ∈ s, HasDerivAt x (example2Vec a b (x t)) t := Iff.rfl

/-- Right-hand side of **Example 3** (`main.tex` Eq. 13, `\label{Ex22}`):
`ẋ_n = x_n * (a - b * x_1^2 * x_2)` (`n = 1, 2`). -/
def example3Vec {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![x 0 * (a - b * x 0 ^ 2 * x 1), x 1 * (a - b * x 0 ^ 2 * x 1)]

@[simp]
theorem example3Vec_zero {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) :
    example3Vec a b x 0 = x 0 * (a - b * x 0 ^ 2 * x 1) := rfl

@[simp]
theorem example3Vec_one {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) :
    example3Vec a b x 1 = x 1 * (a - b * x 0 ^ 2 * x 1) := rfl

/-- Solution predicate on `s : Set ℝ` for **Example 3** (`\label{Ex22}`). -/
def IsExample3SolOn (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (example3Vec a b (x t)) t

@[simp]
theorem isExample3SolOn_iff (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample3SolOn a b x s ↔ ∀ t ∈ s, HasDerivAt x (example3Vec a b (x t)) t := Iff.rfl

/-- Sign-reversed `+ b` variant of **Example 3** (`ẋ_n = x_n * (a + b * x_1^2 * x_2)`),
which corresponds to `a = α_1, b = -α_2` and the literal Eq. (44) formula in Section 3.2. -/
def example3PlusVec {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![x 0 * (a + b * x 0 ^ 2 * x 1), x 1 * (a + b * x 0 ^ 2 * x 1)]

@[simp]
theorem example3PlusVec_zero {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) :
    example3PlusVec a b x 0 = x 0 * (a + b * x 0 ^ 2 * x 1) := rfl

@[simp]
theorem example3PlusVec_one {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) :
    example3PlusVec a b x 1 = x 1 * (a + b * x 0 ^ 2 * x 1) := rfl

/-- Solution predicate on `s : Set ℝ` for `example3PlusVec`. -/
def IsExample3PlusSolOn (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (example3PlusVec a b (x t)) t

@[simp]
theorem isExample3PlusSolOn_iff (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample3PlusSolOn a b x s ↔ ∀ t ∈ s, HasDerivAt x (example3PlusVec a b (x t)) t :=
  Iff.rfl

/-- Right-hand side of **Example 4** (`main.tex` Eq. 14, `\label{Ex23}`):
`ẋ_n = x_n * (a + b * x_1 * (x_1 + 2 * x_2))` (`n = 1, 2`). -/
def example4Vec {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![x 0 * (a + b * x 0 * (x 0 + 2 * x 1)), x 1 * (a + b * x 0 * (x 0 + 2 * x 1))]

@[simp]
theorem example4Vec_zero {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) :
    example4Vec a b x 0 = x 0 * (a + b * x 0 * (x 0 + 2 * x 1)) := rfl

@[simp]
theorem example4Vec_one {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) (x : Fin 2 → 𝕜) :
    example4Vec a b x 1 = x 1 * (a + b * x 0 * (x 0 + 2 * x 1)) := rfl

/-- Solution predicate on `s : Set ℝ` for **Example 4** (`\label{Ex23}`). -/
def IsExample4SolOn (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (example4Vec a b (x t)) t

@[simp]
theorem isExample4SolOn_iff (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample4SolOn a b x s ↔ ∀ t ∈ s, HasDerivAt x (example4Vec a b (x t)) t := Iff.rfl

/-! ### Vieta and Double-Root Cubic Root-to-Coefficient Maps (Eqs. 6 and 26) -/

/-- Quadratic Vieta map `(x_1, x_2) ↦ (-(x_1 + x_2), x_1 * x_2)` (`main.tex` Eq. 6). -/
def vietaQuadraticMap {𝕜 : Type*} [Ring 𝕜] (x : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![-(x 0 + x 1), x 0 * x 1]

@[simp]
theorem vietaQuadraticMap_zero {𝕜 : Type*} [Ring 𝕜] (x : Fin 2 → 𝕜) :
    vietaQuadraticMap x 0 = -(x 0 + x 1) := rfl

@[simp]
theorem vietaQuadraticMap_one {𝕜 : Type*} [Ring 𝕜] (x : Fin 2 → 𝕜) :
    vietaQuadraticMap x 1 = x 0 * x 1 := rfl

/-- Double-root cubic map `(x_1, x_2) ↦ (-(2*x_1 + x_2), x_1*(x_1 + 2*x_2), -x_1^2*x_2)`
(`main.tex` Eq. 26, `\label{yyy}`). -/
def doubleRootCubicMap {𝕜 : Type*} [Ring 𝕜] (x : Fin 2 → 𝕜) : Fin 3 → 𝕜 :=
  ![-(2 * x 0 + x 1), x 0 * (x 0 + 2 * x 1), -(x 0 ^ 2 * x 1)]

@[simp]
theorem doubleRootCubicMap_zero {𝕜 : Type*} [Ring 𝕜] (x : Fin 2 → 𝕜) :
    doubleRootCubicMap x 0 = -(2 * x 0 + x 1) := rfl

@[simp]
theorem doubleRootCubicMap_one {𝕜 : Type*} [Ring 𝕜] (x : Fin 2 → 𝕜) :
    doubleRootCubicMap x 1 = x 0 * (x 0 + 2 * x 1) := rfl

@[simp]
theorem doubleRootCubicMap_two {𝕜 : Type*} [Ring 𝕜] (x : Fin 2 → 𝕜) :
    doubleRootCubicMap x 2 = -(x 0 ^ 2 * x 1) := rfl

/-! ### Auxiliary Solvable Coefficient Systems (Sections 2 and 3) -/

/-- Auxiliary anharmonic coefficient vector field (`main.tex` Eq. 15, `\label{Ex11ya}`):
`ẏ_1 = α_0 + α_1 * y_2`, `ẏ_2 = β_0 * y_1 + β_1 * y_1^3`. -/
def auxAnharmonicVec {𝕜 : Type*} [Ring 𝕜] (α₀ α₁ β₀ β₁ : 𝕜) (y : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![α₀ + α₁ * y 1, β₀ * y 0 + β₁ * y 0 ^ 3]

@[simp]
theorem auxAnharmonicVec_zero {𝕜 : Type*} [Ring 𝕜] (α₀ α₁ β₀ β₁ : 𝕜) (y : Fin 2 → 𝕜) :
    auxAnharmonicVec α₀ α₁ β₀ β₁ y 0 = α₀ + α₁ * y 1 := rfl

@[simp]
theorem auxAnharmonicVec_one {𝕜 : Type*} [Ring 𝕜] (α₀ α₁ β₀ β₁ : 𝕜) (y : Fin 2 → 𝕜) :
    auxAnharmonicVec α₀ α₁ β₀ β₁ y 1 = β₀ * y 0 + β₁ * y 0 ^ 3 := rfl

/-- Solution predicate on `s : Set ℝ` for the auxiliary system `auxAnharmonicVec`. -/
def IsAuxAnharmonicSolOn (α₀ α₁ β₀ β₁ : ℂ) (y : ℝ → Fin 2 → ℂ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt y (auxAnharmonicVec α₀ α₁ β₀ β₁ (y t)) t

@[simp]
theorem isAuxAnharmonicSolOn_iff (α₀ α₁ β₀ β₁ : ℂ) (y : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsAuxAnharmonicSolOn α₀ α₁ β₀ β₁ y s ↔
      ∀ t ∈ s, HasDerivAt y (auxAnharmonicVec α₀ α₁ β₀ β₁ (y t)) t := Iff.rfl

/-- Auxiliary `(y_1, y_3)` vector field for Example 3 (`main.tex` Eq. 41, `\label{ydot3}`):
`ẏ_1 = y_1 * (α_1 + α_2 * y_3)`, `ẏ_3 = y_3 * (β_1 + β_2 * y_3)`. -/
def auxEx3Vec {𝕜 : Type*} [Ring 𝕜] (α₁ α₂ β₁ β₂ : 𝕜) (y : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![y 0 * (α₁ + α₂ * y 1), y 1 * (β₁ + β₂ * y 1)]

@[simp]
theorem auxEx3Vec_zero {𝕜 : Type*} [Ring 𝕜] (α₁ α₂ β₁ β₂ : 𝕜) (y : Fin 2 → 𝕜) :
    auxEx3Vec α₁ α₂ β₁ β₂ y 0 = y 0 * (α₁ + α₂ * y 1) := rfl

@[simp]
theorem auxEx3Vec_one {𝕜 : Type*} [Ring 𝕜] (α₁ α₂ β₁ β₂ : 𝕜) (y : Fin 2 → 𝕜) :
    auxEx3Vec α₁ α₂ β₁ β₂ y 1 = y 1 * (β₁ + β₂ * y 1) := rfl

/-- Solution predicate on `s : Set ℝ` for `auxEx3Vec`. -/
def IsAuxEx3SolOn (α₁ α₂ β₁ β₂ : ℂ) (y : ℝ → Fin 2 → ℂ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt y (auxEx3Vec α₁ α₂ β₁ β₂ (y t)) t

@[simp]
theorem isAuxEx3SolOn_iff (α₁ α₂ β₁ β₂ : ℂ) (y : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsAuxEx3SolOn α₁ α₂ β₁ β₂ y s ↔
      ∀ t ∈ s, HasDerivAt y (auxEx3Vec α₁ α₂ β₁ β₂ (y t)) t := Iff.rfl

/-- Auxiliary `(y_2, y_3)` vector field for Example 4 (`main.tex` Eq. 49, `\label{ydot4}`):
`ẏ_2 = y_2 * (α_1 + α_2 * y_2)`, `ẏ_3 = y_3 * (β_1 + β_2 * y_2)`. -/
def auxEx4Vec {𝕜 : Type*} [Ring 𝕜] (α₁ α₂ β₁ β₂ : 𝕜) (y : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![y 0 * (α₁ + α₂ * y 0), y 1 * (β₁ + β₂ * y 0)]

@[simp]
theorem auxEx4Vec_zero {𝕜 : Type*} [Ring 𝕜] (α₁ α₂ β₁ β₂ : 𝕜) (y : Fin 2 → 𝕜) :
    auxEx4Vec α₁ α₂ β₁ β₂ y 0 = y 0 * (α₁ + α₂ * y 0) := rfl

@[simp]
theorem auxEx4Vec_one {𝕜 : Type*} [Ring 𝕜] (α₁ α₂ β₁ β₂ : 𝕜) (y : Fin 2 → 𝕜) :
    auxEx4Vec α₁ α₂ β₁ β₂ y 1 = y 1 * (β₁ + β₂ * y 0) := rfl

/-- Solution predicate on `s : Set ℝ` for `auxEx4Vec`. -/
def IsAuxEx4SolOn (α₁ α₂ β₁ β₂ : ℂ) (y : ℝ → Fin 2 → ℂ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt y (auxEx4Vec α₁ α₂ β₁ β₂ (y t)) t

@[simp]
theorem isAuxEx4SolOn_iff (α₁ α₂ β₁ β₂ : ℂ) (y : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsAuxEx4SolOn α₁ α₂ β₁ β₂ y s ↔
      ∀ t ∈ s, HasDerivAt y (auxEx4Vec α₁ α₂ β₁ β₂ (y t)) t := Iff.rfl

/-! ### Subsection 4.1: Affine Change of Dependent Variables -/

/-- Six parameters `(u_{10}, u_{11}, u_{12}, u_{20}, u_{21}, u_{22})` for the affine change of
variables `main.tex` Eq. (51) (`\label{transu1}`). -/
@[ext]
structure AffinePlaneParams (𝕜 : Type*) where
  /-- Constant shift `u_{10}` for `x_1`. -/
  u₁₀ : 𝕜
  /-- Linear coefficient `u_{11}` of `ξ_1` in `x_1`. -/
  u₁₁ : 𝕜
  /-- Linear coefficient `u_{12}` of `ξ_2` in `x_1`. -/
  u₁₂ : 𝕜
  /-- Constant shift `u_{20}` for `x_2`. -/
  u₂₀ : 𝕜
  /-- Linear coefficient `u_{21}` of `ξ_1` in `x_2`. -/
  u₂₁ : 𝕜
  /-- Linear coefficient `u_{22}` of `ξ_2` in `x_2`. -/
  u₂₂ : 𝕜

namespace AffinePlaneParams

/-- Determinant `u = u_{11} * u_{22} - u_{12} * u_{21}` (`main.tex` Eq. 53, `\label{u}`). -/
def det {𝕜 : Type*} [Ring 𝕜] (U : AffinePlaneParams 𝕜) : 𝕜 :=
  U.u₁₁ * U.u₂₂ - U.u₁₂ * U.u₂₁

@[simp]
theorem det_def {𝕜 : Type*} [Ring 𝕜] (U : AffinePlaneParams 𝕜) :
    U.det = U.u₁₁ * U.u₂₂ - U.u₁₂ * U.u₂₁ := rfl

/-- Forward affine transformation `x_n = u_{n0} + u_{n1} * ξ_1 + u_{n2} * ξ_2`
(`main.tex` Eq. 51). -/
def forward {𝕜 : Type*} [Ring 𝕜] (U : AffinePlaneParams 𝕜) (ξ : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![U.u₁₀ + U.u₁₁ * ξ 0 + U.u₁₂ * ξ 1, U.u₂₀ + U.u₂₁ * ξ 0 + U.u₂₂ * ξ 1]

@[simp]
theorem forward_zero {𝕜 : Type*} [Ring 𝕜] (U : AffinePlaneParams 𝕜) (ξ : Fin 2 → 𝕜) :
    U.forward ξ 0 = U.u₁₀ + U.u₁₁ * ξ 0 + U.u₁₂ * ξ 1 := rfl

@[simp]
theorem forward_one {𝕜 : Type*} [Ring 𝕜] (U : AffinePlaneParams 𝕜) (ξ : Fin 2 → 𝕜) :
    U.forward ξ 1 = U.u₂₀ + U.u₂₁ * ξ 0 + U.u₂₂ * ξ 1 := rfl

/-- Literal inverse formula printed in `main.tex` lines 857–863 (note the missing minus sign in
the second component `ξ_2`). -/
def paperInv {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (x : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![U.det⁻¹ * (U.u₂₂ * (x 0 - U.u₁₀) - U.u₁₂ * (x 1 - U.u₂₀)),
    U.det⁻¹ * (U.u₂₁ * (x 0 - U.u₁₀) - U.u₁₁ * (x 1 - U.u₂₀))]

@[simp]
theorem paperInv_zero {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (x : Fin 2 → 𝕜) :
    U.paperInv x 0 = U.det⁻¹ * (U.u₂₂ * (x 0 - U.u₁₀) - U.u₁₂ * (x 1 - U.u₂₀)) := rfl

@[simp]
theorem paperInv_one {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (x : Fin 2 → 𝕜) :
    U.paperInv x 1 = U.det⁻¹ * (U.u₂₁ * (x 0 - U.u₁₀) - U.u₁₁ * (x 1 - U.u₂₀)) := rfl

/-- Exact inverse affine transformation `ξ = U⁻¹ (x - u_0)`. -/
def trueInv {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (x : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![U.det⁻¹ * (U.u₂₂ * (x 0 - U.u₁₀) - U.u₁₂ * (x 1 - U.u₂₀)),
    U.det⁻¹ * (-U.u₂₁ * (x 0 - U.u₁₀) + U.u₁₁ * (x 1 - U.u₂₀))]

@[simp]
theorem trueInv_zero {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (x : Fin 2 → 𝕜) :
    U.trueInv x 0 = U.det⁻¹ * (U.u₂₂ * (x 0 - U.u₁₀) - U.u₁₂ * (x 1 - U.u₂₀)) := rfl

@[simp]
theorem trueInv_one {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (x : Fin 2 → 𝕜) :
    U.trueInv x 1 = U.det⁻¹ * (-U.u₂₁ * (x 0 - U.u₁₀) + U.u₁₁ * (x 1 - U.u₂₀)) := rfl

/-- Linear part of the inverse transformation `v ↦ U⁻¹ v`. -/
def invLinear {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (v : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![U.det⁻¹ * (U.u₂₂ * v 0 - U.u₁₂ * v 1), U.det⁻¹ * (-U.u₂₁ * v 0 + U.u₁₁ * v 1)]

@[simp]
theorem invLinear_zero {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (v : Fin 2 → 𝕜) :
    U.invLinear v 0 = U.det⁻¹ * (U.u₂₂ * v 0 - U.u₁₂ * v 1) := rfl

@[simp]
theorem invLinear_one {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (v : Fin 2 → 𝕜) :
    U.invLinear v 1 = U.det⁻¹ * (-U.u₂₁ * v 0 + U.u₁₁ * v 1) := rfl

/-- Constant coefficient `A_1` printed in `main.tex` Eq. (55) (lines 885–889). -/
def coeffA1 {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (a b : 𝕜) : 𝕜 :=
  U.det⁻¹ * ((U.u₂₂ - U.u₁₂) * (a - 4 * b * U.u₁₀ * U.u₂₀) +
    b * (U.u₂₂ + U.u₁₂) * (U.u₁₀ ^ 2 - U.u₂₀ ^ 2))

/-- Constant coefficient `A_2` printed in `main.tex` Eq. (56) (lines 890–894). -/
def coeffA2 {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (a b : 𝕜) : 𝕜 :=
  U.det⁻¹ * ((U.u₂₁ - U.u₁₁) * (a - 4 * b * U.u₁₀ * U.u₂₀) +
    b * (U.u₂₁ + U.u₁₁) * (U.u₁₀ ^ 2 - U.u₂₀ ^ 2))

/-- Linear coefficient `B_{1n}` printed in `main.tex` Eq. (57) (lines 895–900). -/
def coeffB1 {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (b u₁n u₂n : 𝕜) : 𝕜 :=
  2 * b * U.det⁻¹ * (2 * (U.u₁₂ - U.u₂₂) * (U.u₁₀ * u₂n + U.u₂₀ * u₁n) +
    (U.u₂₂ + U.u₁₂) * (U.u₁₀ * u₁n - U.u₂₀ * u₂n))

/-- Linear coefficient `B_{2n}` printed in `main.tex` Eq. (58) (lines 901–906). -/
def coeffB2 {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (b u₁n u₂n : 𝕜) : 𝕜 :=
  2 * b * U.det⁻¹ * (2 * (U.u₁₁ - U.u₂₁) * (U.u₁₀ * u₂n + U.u₂₀ * u₁n) +
    (U.u₂₁ + U.u₁₁) * (U.u₁₀ * u₁n - U.u₂₀ * u₂n))

/-- Quadratic coefficient `C_{1n}` printed in `main.tex` Eq. (59) (lines 907–911). -/
def coeffC1 {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (b u₁n u₂n : 𝕜) : 𝕜 :=
  b * U.det⁻¹ * (4 * (U.u₁₂ - U.u₂₂) * u₁n * u₂n +
    (U.u₂₂ + U.u₁₂) * (u₁n ^ 2 - u₂n ^ 2))

/-- Quadratic coefficient `C_{2n}` printed in `main.tex` Eq. (60) (lines 912–916). -/
def coeffC2 {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (b u₁n u₂n : 𝕜) : 𝕜 :=
  b * U.det⁻¹ * (4 * (U.u₁₁ - U.u₂₁) * u₁n * u₂n +
    (U.u₂₁ + U.u₁₁) * (u₁n ^ 2 - u₂n ^ 2))

/-- Mixed quadratic coefficient `C_{13}` printed in `main.tex` Eq. (61) (lines 917–921). -/
def coeffC13 {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (b : 𝕜) : 𝕜 :=
  2 * b * U.det⁻¹ * (2 * (U.u₁₂ - U.u₂₂) * (U.u₁₁ * U.u₂₂ + U.u₁₂ * U.u₂₁) +
    (U.u₂₂ + U.u₁₂) * (U.u₁₁ * U.u₁₂ - U.u₂₁ * U.u₂₂))

/-- Mixed quadratic coefficient `C_{23}` printed in `main.tex` Eq. (62) (lines 922–926). -/
def coeffC23 {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (b : 𝕜) : 𝕜 :=
  2 * b * U.det⁻¹ * (2 * (U.u₁₁ - U.u₂₁) * (U.u₁₁ * U.u₂₂ + U.u₁₂ * U.u₂₁) +
    (U.u₂₁ + U.u₁₁) * (U.u₁₁ * U.u₁₂ - U.u₂₁ * U.u₂₂))

/-- Literal right-hand side of `main.tex` Eq. (54) (`\label{ksindot}`). -/
def paperXiVec {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (a b : 𝕜)
    (ξ : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![U.coeffA1 a b + U.coeffB1 b U.u₁₁ U.u₂₁ * ξ 0 + U.coeffB1 b U.u₁₂ U.u₂₂ * ξ 1 +
      U.coeffC1 b U.u₁₁ U.u₂₁ * ξ 0 ^ 2 + U.coeffC1 b U.u₁₂ U.u₂₂ * ξ 1 ^ 2 +
      U.coeffC13 b * ξ 0 * ξ 1,
    U.coeffA2 a b + U.coeffB2 b U.u₁₁ U.u₂₁ * ξ 0 + U.coeffB2 b U.u₁₂ U.u₂₂ * ξ 1 +
      U.coeffC2 b U.u₁₁ U.u₂₁ * ξ 0 ^ 2 + U.coeffC2 b U.u₁₂ U.u₂₂ * ξ 1 ^ 2 +
      U.coeffC23 b * ξ 0 * ξ 1]

/-- Sign-repaired right-hand side for the affine-transformed Example 1 system (correcting the
overall sign of the second component `ξ̇_2`). -/
def trueXiVec {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (a b : 𝕜)
    (ξ : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  ![U.paperXiVec a b ξ 0, -U.paperXiVec a b ξ 1]

@[simp]
theorem trueXiVec_zero {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (a b : 𝕜)
    (ξ : Fin 2 → 𝕜) : U.trueXiVec a b ξ 0 = U.paperXiVec a b ξ 0 := rfl

@[simp]
theorem trueXiVec_one {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (a b : 𝕜)
    (ξ : Fin 2 → 𝕜) : U.trueXiVec a b ξ 1 = -U.paperXiVec a b ξ 1 := rfl

end AffinePlaneParams

/-! ### Subsection 4.3: Covariant Real Planar 2-Vector Systems -/

/-- Canonical Euclidean plane `ℝ²`. -/
abbrev PlaneVec : Type := EuclideanSpace ℝ (Fin 2)

/-- Map `z ↦ (Re z, Im z)` (`main.tex` Eq. 67, `\label{Trans44}`). -/
def complexToPlaneVec (z : ℂ) : PlaneVec :=
  WithLp.toLp 2 ![z.re, z.im]

@[simp]
theorem complexToPlaneVec_apply (z : ℂ) :
    complexToPlaneVec z = WithLp.toLp 2 ![z.re, z.im] := rfl

/-- Inverse map `(r_x, r_y) ↦ r_x + i r_y`. -/
def planeVecToComplex (r : PlaneVec) : ℂ :=
  ⟨r 0, r 1⟩

@[simp]
theorem planeVecToComplex_re (r : PlaneVec) : (planeVecToComplex r).re = r 0 := rfl

@[simp]
theorem planeVecToComplex_im (r : PlaneVec) : (planeVecToComplex r).im = r 1 := rfl

/-- Conjugated parameter map `b ↦ (Re b, -Im b)` (`main.tex` Eq. 68, `\label{Trans45}`). -/
def conjPlaneVec (b : ℂ) : PlaneVec :=
  WithLp.toLp 2 ![b.re, -b.im]

@[simp]
theorem conjPlaneVec_apply (b : ℂ) :
    conjPlaneVec b = WithLp.toLp 2 ![b.re, -b.im] := rfl

/-- O(2)-equivariant planar triple product `(b ⬝ u) v + (b ⬝ v) u - (u ⬝ v) b`. -/
def planarTriple (b u v : PlaneVec) : PlaneVec :=
  inner ℝ b u • v + inner ℝ b v • u - inner ℝ u v • b

@[simp]
theorem planarTriple_def (b u v : PlaneVec) :
    planarTriple b u v = inner ℝ b u • v + inner ℝ b v • u - inner ℝ u v • b := rfl

/-- Covariant planar 2-vector right-hand side for **Example 1** (`main.tex` Eq. 69). -/
def planarEx1Vec (a b : PlaneVec) (r : Fin 2 → PlaneVec) : Fin 2 → PlaneVec :=
  ![a + (2 * inner ℝ b (r 0 - (2 : ℝ) • r 1)) • r 0 -
      (2 * inner ℝ b (r 1 + (2 : ℝ) • r 0)) • r 1 +
      (inner ℝ (r 1) (r 1) - inner ℝ (r 0) (r 0) + 4 * inner ℝ (r 0) (r 1)) • b,
    a + (2 * inner ℝ b (r 1 - (2 : ℝ) • r 0)) • r 1 -
      (2 * inner ℝ b (r 0 + (2 : ℝ) • r 1)) • r 0 +
      (inner ℝ (r 0) (r 0) - inner ℝ (r 1) (r 1) + 4 * inner ℝ (r 1) (r 0)) • b]

@[simp]
theorem planarEx1Vec_zero (a b : PlaneVec) (r : Fin 2 → PlaneVec) :
    planarEx1Vec a b r 0 =
      a + (2 * inner ℝ b (r 0 - (2 : ℝ) • r 1)) • r 0 -
        (2 * inner ℝ b (r 1 + (2 : ℝ) • r 0)) • r 1 +
        (inner ℝ (r 1) (r 1) - inner ℝ (r 0) (r 0) + 4 * inner ℝ (r 0) (r 1)) • b := rfl

@[simp]
theorem planarEx1Vec_one (a b : PlaneVec) (r : Fin 2 → PlaneVec) :
    planarEx1Vec a b r 1 =
      a + (2 * inner ℝ b (r 1 - (2 : ℝ) • r 0)) • r 1 -
        (2 * inner ℝ b (r 0 + (2 : ℝ) • r 1)) • r 0 +
        (inner ℝ (r 0) (r 0) - inner ℝ (r 1) (r 1) + 4 * inner ℝ (r 1) (r 0)) • b := rfl

/-! ### Unconditional Non-Degeneracy Witness -/

/-- Unconditional non-degenerate witness showing that the target ODE systems, Vieta/cubic maps,
and invertible affine parameter structures are simultaneously inhabited on non-trivial data. -/
theorem nonvacuity_paper_carriers :
    ∃ (a b : ℂ) (x : Fin 2 → ℂ) (U : AffinePlaneParams ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ x 0 ≠ x 1 ∧ x 0 ≠ 0 ∧ U.det ≠ 0 ∧
      example1Vec a b x 0 ≠ 0 ∧ example2Vec a b x 0 ≠ 0 ∧
      example3Vec a b x 0 ≠ 0 ∧ example4Vec a b x 0 ≠ 0 := by
  refine ⟨1, 1, ![2, 1], ⟨1, 2, 1, -1, 1, 1⟩, one_ne_zero, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> norm_num [AffinePlaneParams.det]

end Papers.arxiv_1904_02151

end
