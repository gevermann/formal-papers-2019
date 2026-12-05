module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Markus Schöberl,
   "System-theoretic Analysis of Nonlinear Infinite-dimensional Systems with Generalized
   Symmetries", arXiv:1905.10933v1, https://arxiv.org/abs/1905.10933v1. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Jet Bundles, Total Derivatives, and Jacobian Regularity

Formalizes jet spaces `Jet0`, `Jet1`, `Jet2`, and arbitrary-order `JetR`, smooth prolongations
(`jet0Lift`, `jet1Lift`, `jet2Lift`, `jetRLift`), total derivatives (`totalDz1`, `totalDt1`,
`totalDz2`, `totalDt2`, `totalDzR`, `totalDtR`), Schwarz commutativity of total derivatives, and
full-rank Jacobian regularity (`HasFullRankJacobianOn1`, `HasFullRankJacobian1`) over the planar
independent variables `(z, t)` and `q` dependent variables `x : Fin q → ℝ`.

## Main declarations

* `Jet0`, `Jet1`, `Jet2`, `JetIdx`, `JetR`: coordinate jet spaces over `(z, t, x)`.
* `jet1ToJet0`, `jet2ToJet1`, `jet2ToJet0`, `jetRTo`: canonical jet projections.
* `jet0Lift`, `jet1Lift`, `jet2Lift`, `jetRLift`: smooth jet prolongations of planar maps.
* `totalDz1`, `totalDt1`, `totalDz2`, `totalDt2`, `totalDzR`, `totalDtR`, `iterTotalDz`,
  `iterTotalDt`: total derivative operators and their commutativity `totalDzR_totalDtR_comm`.
* `HasFullRankJacobianOn1`, `HasFullRankJacobian1`, `wavePde_hasFullRankJacobian1`: Jacobian
  full-rank regularity for first-order PDE systems.

## Source correspondence

`Nolcos_2019_Kolar.tex`, Section 2 (Eq. `(4)` and jet
coordinates `(z, t, x, x_z, x_t, ...)`).
-/

@[expose] public section

namespace Papers.arxiv_1905_10933

open Filter Set
open scoped ContDiff Topology BigOperators

/-! ### 1. Canonical 0-, 1-, and 2-Jet Spaces and Smooth Prolongations -/

/-- Zero-order jet space `(z, t, x)` with `2` independent variables and `q` dependent variables. -/
abbrev Jet0 (q : ℕ) : Type := ℝ × ℝ × (Fin q → ℝ)

/-- First-order jet space `(z, t, x, x_z, x_t)` over `(z, t)` with `q` dependent variables. -/
abbrev Jet1 (q : ℕ) : Type := ℝ × ℝ × (Fin q → ℝ) × (Fin q → ℝ) × (Fin q → ℝ)

/-- Second-order jet space `(z, t, x, x_z, x_t, x_{zz}, x_{zt}, x_{tt})`. -/
abbrev Jet2 (q : ℕ) : Type :=
  ℝ × ℝ × (Fin q → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) × (Fin q → ℝ)

namespace Jet0

/-- First independent variable `z` on `Jet0`. -/
abbrev z {q : ℕ} (p : Jet0 q) : ℝ := p.1

/-- Second independent variable `t` on `Jet0`. -/
abbrev t {q : ℕ} (p : Jet0 q) : ℝ := p.2.1

/-- Dependent variable vector `x` on `Jet0`. -/
abbrev x {q : ℕ} (p : Jet0 q) : Fin q → ℝ := p.2.2

/-- Unit coordinate vector in the `z`-direction on `Jet0`. -/
def basisZ (q : ℕ) : Jet0 q := (1, 0, 0)

/-- Unit coordinate vector in the `t`-direction on `Jet0`. -/
def basisT (q : ℕ) : Jet0 q := (0, 1, 0)

/-- Unit coordinate vector in the `x^α`-direction on `Jet0`. -/
def basisX {q : ℕ} (α : Fin q) : Jet0 q := (0, 0, Pi.single α 1)

/-- Definitional unfolding of `Jet0.basisZ`. -/
theorem basisZ_def (q : ℕ) : basisZ q = (1, 0, 0) := rfl

/-- Definitional unfolding of `Jet0.basisT`. -/
theorem basisT_def (q : ℕ) : basisT q = (0, 1, 0) := rfl

/-- Definitional unfolding of `Jet0.basisX`. -/
theorem basisX_def {q : ℕ} (α : Fin q) : basisX α = (0, 0, Pi.single α 1) := rfl

/-- Coordinate basis decomposition on `Jet0`. -/
theorem eq_sum_basis {q : ℕ} (w : Jet0 q) :
    w = w.1 • basisZ q + w.2.1 • basisT q + ∑ α : Fin q, w.2.2 α • basisX α := by
  ext <;> simp [basisZ, basisT, basisX, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
    Pi.single_apply]

/-- Linear map expansion on `Jet0` in the coordinate basis. -/
theorem clm_apply_eq_sum {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Jet0 q →L[ℝ] E) (w : Jet0 q) :
    L w = w.1 • L (basisZ q) + w.2.1 • L (basisT q) + ∑ α : Fin q, w.2.2 α • L (basisX α) := by
  conv_lhs => rw [eq_sum_basis w]
  simp [map_add, map_smul, map_sum]

end Jet0

namespace Jet1

/-- First independent variable `z` on `Jet1`. -/
abbrev z {q : ℕ} (p : Jet1 q) : ℝ := p.1

/-- Second independent variable `t` on `Jet1`. -/
abbrev t {q : ℕ} (p : Jet1 q) : ℝ := p.2.1

/-- Dependent variable vector `x` on `Jet1`. -/
abbrev x {q : ℕ} (p : Jet1 q) : Fin q → ℝ := p.2.2.1

/-- First-order `z`-derivative coordinate `x_z` on `Jet1`. -/
abbrev xz {q : ℕ} (p : Jet1 q) : Fin q → ℝ := p.2.2.2.1

/-- First-order `t`-derivative coordinate `x_t` on `Jet1`. -/
abbrev xt {q : ℕ} (p : Jet1 q) : Fin q → ℝ := p.2.2.2.2

/-- Unit coordinate vector in the `z`-direction on `Jet1`. -/
def basisZ (q : ℕ) : Jet1 q := (1, 0, 0, 0, 0)

/-- Unit coordinate vector in the `t`-direction on `Jet1`. -/
def basisT (q : ℕ) : Jet1 q := (0, 1, 0, 0, 0)

/-- Unit coordinate vector in the `x^α`-direction on `Jet1`. -/
def basisX {q : ℕ} (α : Fin q) : Jet1 q := (0, 0, Pi.single α 1, 0, 0)

/-- Unit coordinate vector in the `x_z^α`-direction on `Jet1`. -/
def basisXz {q : ℕ} (α : Fin q) : Jet1 q := (0, 0, 0, Pi.single α 1, 0)

/-- Unit coordinate vector in the `x_t^α`-direction on `Jet1`. -/
def basisXt {q : ℕ} (α : Fin q) : Jet1 q := (0, 0, 0, 0, Pi.single α 1)

/-- Definitional unfolding of `Jet1.basisZ`. -/
theorem basisZ_def (q : ℕ) : basisZ q = (1, 0, 0, 0, 0) := rfl

/-- Definitional unfolding of `Jet1.basisT`. -/
theorem basisT_def (q : ℕ) : basisT q = (0, 1, 0, 0, 0) := rfl

/-- Definitional unfolding of `Jet1.basisX`. -/
theorem basisX_def {q : ℕ} (α : Fin q) : basisX α = (0, 0, Pi.single α 1, 0, 0) := rfl

/-- Definitional unfolding of `Jet1.basisXz`. -/
theorem basisXz_def {q : ℕ} (α : Fin q) : basisXz α = (0, 0, 0, Pi.single α 1, 0) := rfl

/-- Definitional unfolding of `Jet1.basisXt`. -/
theorem basisXt_def {q : ℕ} (α : Fin q) : basisXt α = (0, 0, 0, 0, Pi.single α 1) := rfl

/-- Coordinate basis decomposition on `Jet1`. -/
theorem eq_sum_basis {q : ℕ} (w : Jet1 q) :
    w = w.1 • basisZ q + w.2.1 • basisT q + ∑ α : Fin q, w.2.2.1 α • basisX α +
      ∑ α : Fin q, w.2.2.2.1 α • basisXz α + ∑ α : Fin q, w.2.2.2.2 α • basisXt α := by
  ext <;> simp [basisZ, basisT, basisX, basisXz, basisXt,
    Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Linear map expansion on `Jet1` in the coordinate basis. -/
theorem clm_apply_eq_sum {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Jet1 q →L[ℝ] E) (w : Jet1 q) :
    L w = w.1 • L (basisZ q) + w.2.1 • L (basisT q) +
      ∑ α : Fin q, w.2.2.1 α • L (basisX α) + ∑ α : Fin q, w.2.2.2.1 α • L (basisXz α) +
      ∑ α : Fin q, w.2.2.2.2 α • L (basisXt α) := by
  conv_lhs => rw [eq_sum_basis w]
  simp [map_add, map_smul, map_sum]

end Jet1

namespace Jet2

/-- First-order `z`-derivative coordinate `x_z` on `Jet2`. -/
abbrev xz {q : ℕ} (p : Jet2 q) : Fin q → ℝ := p.2.2.2.1

/-- First-order `t`-derivative coordinate `x_t` on `Jet2`. -/
abbrev xt {q : ℕ} (p : Jet2 q) : Fin q → ℝ := p.2.2.2.2.1

/-- Second-order `zz`-derivative coordinate `x_{zz}` on `Jet2`. -/
abbrev xzz {q : ℕ} (p : Jet2 q) : Fin q → ℝ := p.2.2.2.2.2.1

/-- Second-order `zt`-derivative coordinate `x_{zt}` on `Jet2`. -/
abbrev xzt {q : ℕ} (p : Jet2 q) : Fin q → ℝ := p.2.2.2.2.2.2.1

/-- Second-order `tt`-derivative coordinate `x_{tt}` on `Jet2`. -/
abbrev xtt {q : ℕ} (p : Jet2 q) : Fin q → ℝ := p.2.2.2.2.2.2.2

end Jet2

/-- Canonical projection from `Jet1 q` to `Jet0 q`. -/
def jet1ToJet0 {q : ℕ} (p : Jet1 q) : Jet0 q := (p.1, p.2.1, p.2.2.1)

/-- Canonical projection from `Jet2 q` to `Jet1 q`. -/
def jet2ToJet1 {q : ℕ} (p : Jet2 q) : Jet1 q := (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)

/-- Canonical projection from `Jet2 q` to `Jet0 q`. -/
def jet2ToJet0 {q : ℕ} (p : Jet2 q) : Jet0 q := jet1ToJet0 (jet2ToJet1 p)

/-- Component formula for `jet1ToJet0`. -/
theorem jet1ToJet0_apply {q : ℕ} (p : Jet1 q) :
    jet1ToJet0 p = (p.1, p.2.1, p.2.2.1) := rfl

/-- Component formula for `jet2ToJet1`. -/
theorem jet2ToJet1_apply {q : ℕ} (p : Jet2 q) :
    jet2ToJet1 p = (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1) := rfl

/-- Component formula for `jet2ToJet0`. -/
theorem jet2ToJet0_apply {q : ℕ} (p : Jet2 q) :
    jet2ToJet0 p = (p.1, p.2.1, p.2.2.1) := rfl

/-- Composition law `jet1ToJet0 (jet2ToJet1 p) = jet2ToJet0 p`. -/
@[simp, grind =] theorem jet1ToJet0_jet2ToJet1 {q : ℕ} (p : Jet2 q) :
    jet1ToJet0 (jet2ToJet1 p) = jet2ToJet0 p := rfl

/-- First independent coordinate of `jet1ToJet0 p`. -/
theorem jet1ToJet0_z {q : ℕ} (p : Jet1 q) : (jet1ToJet0 p).z = p.z := rfl

/-- Second independent coordinate of `jet1ToJet0 p`. -/
theorem jet1ToJet0_t {q : ℕ} (p : Jet1 q) : (jet1ToJet0 p).t = p.t := rfl

/-- Dependent coordinate of `jet1ToJet0 p`. -/
theorem jet1ToJet0_x {q : ℕ} (p : Jet1 q) : (jet1ToJet0 p).x = p.x := rfl

/-- First independent coordinate of `jet2ToJet1 p`. -/
theorem jet2ToJet1_z {q : ℕ} (p : Jet2 q) : (jet2ToJet1 p).z = p.1 := rfl

/-- Second independent coordinate of `jet2ToJet1 p`. -/
theorem jet2ToJet1_t {q : ℕ} (p : Jet2 q) : (jet2ToJet1 p).t = p.2.1 := rfl

/-- Dependent coordinate of `jet2ToJet1 p`. -/
theorem jet2ToJet1_x {q : ℕ} (p : Jet2 q) : (jet2ToJet1 p).x = p.2.2.1 := rfl

/-- First-order `z`-derivative coordinate of `jet2ToJet1 p`. -/
theorem jet2ToJet1_xz {q : ℕ} (p : Jet2 q) : (jet2ToJet1 p).xz = p.xz := rfl

/-- First-order `t`-derivative coordinate of `jet2ToJet1 p`. -/
theorem jet2ToJet1_xt {q : ℕ} (p : Jet2 q) : (jet2ToJet1 p).xt = p.xt := rfl

/-- First independent coordinate of `jet2ToJet0 p`. -/
theorem jet2ToJet0_z {q : ℕ} (p : Jet2 q) : (jet2ToJet0 p).z = p.1 := rfl

/-- Second independent coordinate of `jet2ToJet0 p`. -/
theorem jet2ToJet0_t {q : ℕ} (p : Jet2 q) : (jet2ToJet0 p).t = p.2.1 := rfl

/-- Dependent coordinate of `jet2ToJet0 p`. -/
theorem jet2ToJet0_x {q : ℕ} (p : Jet2 q) : (jet2ToJet0 p).x = p.2.2.1 := rfl

/-- Projection `jet1ToJet0` packaged as a continuous linear map. -/
def jet1ToJet0CLM (q : ℕ) : Jet1 q →L[ℝ] Jet0 q :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    (((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
      ((ContinuousLinearMap.fst ℝ (Fin q → ℝ) _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))

/-- Evaluation formula for `jet1ToJet0CLM`. -/
@[simp, grind =] theorem jet1ToJet0CLM_apply {q : ℕ} (p : Jet1 q) :
    jet1ToJet0CLM q p = jet1ToJet0 p := rfl

/-- Fréchet derivative of `jet1ToJet0`. -/
theorem hasFDerivAt_jet1ToJet0 {q : ℕ} (p : Jet1 q) :
    HasFDerivAt (jet1ToJet0 (q := q)) (jet1ToJet0CLM q) p := (jet1ToJet0CLM q).hasFDerivAt

/-- Smoothness of `jet1ToJet0`. -/
theorem contDiff_jet1ToJet0 {q : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (jet1ToJet0 (q := q)) := (jet1ToJet0CLM q).contDiff

/-- Zero-jet prolongation `j⁰(γ)(z, t) = (z, t, γ(z, t))`. -/
def jet0Lift {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) : Jet0 q := (p.1, p.2, γ p)

/-- Definitional unfolding of `jet0Lift`. -/
theorem jet0Lift_def {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    jet0Lift γ p = (p.1, p.2, γ p) := rfl

/-- First independent coordinate of `jet0Lift γ p`. -/
theorem jet0Lift_z {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) : (jet0Lift γ p).z = p.1 := rfl

/-- Second independent coordinate of `jet0Lift γ p`. -/
theorem jet0Lift_t {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) : (jet0Lift γ p).t = p.2 := rfl

/-- Dependent coordinate of `jet0Lift γ p`. -/
theorem jet0Lift_x {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) : (jet0Lift γ p).x = γ p := rfl

/-- First-jet prolongation `j¹(γ)(z, t) = (z, t, γ(z, t), ∂_z γ(z, t), ∂_t γ(z, t))`. -/
noncomputable def jet1Lift {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) : Jet1 q :=
  (p.1, p.2, γ p, partialFst γ p, partialSnd γ p)

/-- Definitional unfolding of `jet1Lift`. -/
theorem jet1Lift_def {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    jet1Lift γ p = (p.1, p.2, γ p, partialFst γ p, partialSnd γ p) := rfl

/-- First independent coordinate of `jet1Lift γ p`. -/
theorem jet1Lift_z {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) : (jet1Lift γ p).z = p.1 := rfl

/-- Second independent coordinate of `jet1Lift γ p`. -/
theorem jet1Lift_t {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) : (jet1Lift γ p).t = p.2 := rfl

/-- Dependent coordinate of `jet1Lift γ p`. -/
theorem jet1Lift_x {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) : (jet1Lift γ p).x = γ p := rfl

/-- First-order `z`-derivative coordinate of `jet1Lift γ p`. -/
theorem jet1Lift_xz {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    (jet1Lift γ p).xz = partialFst γ p := rfl

/-- First-order `t`-derivative coordinate of `jet1Lift γ p`. -/
theorem jet1Lift_xt {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    (jet1Lift γ p).xt = partialSnd γ p := rfl

/-- Second-jet prolongation `j²(γ)(z, t)` of a planar map `γ`. -/
noncomputable def jet2Lift {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) : Jet2 q :=
  (p.1, p.2, γ p, partialFst γ p, partialSnd γ p,
    partialFst (partialFst γ) p, partialFst (partialSnd γ) p, partialSnd (partialSnd γ) p)

/-- Definitional unfolding of `jet2Lift`. -/
theorem jet2Lift_def {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    jet2Lift γ p = (p.1, p.2, γ p, partialFst γ p, partialSnd γ p,
      partialFst (partialFst γ) p, partialFst (partialSnd γ) p,
      partialSnd (partialSnd γ) p) := rfl

/-- First-order `z`-derivative coordinate of `jet2Lift γ p`. -/
theorem jet2Lift_xz {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    (jet2Lift γ p).xz = partialFst γ p := rfl

/-- First-order `t`-derivative coordinate of `jet2Lift γ p`. -/
theorem jet2Lift_xt {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    (jet2Lift γ p).xt = partialSnd γ p := rfl

@[simp, grind =] theorem jet1ToJet0_jet1Lift {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    jet1ToJet0 (jet1Lift γ p) = jet0Lift γ p := rfl

@[simp, grind =] theorem jet2ToJet1_jet2Lift {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    jet2ToJet1 (jet2Lift γ p) = jet1Lift γ p := rfl

@[simp, grind =] theorem jet2ToJet0_jet2Lift {q : ℕ} (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    jet2ToJet0 (jet2Lift γ p) = jet0Lift γ p := rfl

/-- Regularity preservation for `jet0Lift`. -/
theorem ContDiffOn.jet0Lift {q : ℕ} {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)}
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ n γ U) : ContDiffOn ℝ n (jet0Lift γ) U :=
  contDiffOn_fst.prodMk (contDiffOn_snd.prodMk hγ)

/-- Regularity preservation for `jet1Lift` on an open set `U`. -/
theorem ContDiffOn.jet1Lift {q : ℕ} {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)}
    {γ : ℝ × ℝ → Fin q → ℝ} (hU : IsOpen U) (hγ : ContDiffOn ℝ (n + 1) γ U) :
    ContDiffOn ℝ n (jet1Lift γ) U :=
  contDiffOn_fst.prodMk (contDiffOn_snd.prodMk ((hγ.of_le (le_add_of_nonneg_right zero_le)).prodMk
    ((ContDiffOn.partialFst hγ hU).prodMk (ContDiffOn.partialSnd hγ hU))))

/-- Regularity preservation for `jet2Lift` on an open set `U`. -/
theorem ContDiffOn.jet2Lift {q : ℕ} {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)}
    {γ : ℝ × ℝ → Fin q → ℝ} (hU : IsOpen U) (hγ : ContDiffOn ℝ (n + 2) γ U) :
    ContDiffOn ℝ n (jet2Lift γ) U := by
  have hγ1 : ContDiffOn ℝ ((n + 1) + 1) γ U := by
    simpa [add_assoc, show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using hγ
  have h1 := ContDiffOn.partialFst hγ1 hU; have h2 := ContDiffOn.partialSnd hγ1 hU
  exact contDiffOn_fst.prodMk (contDiffOn_snd.prodMk ((hγ.of_le
    (le_add_of_nonneg_right zero_le)).prodMk ((h1.of_le (le_add_of_nonneg_right zero_le)).prodMk
      ((h2.of_le (le_add_of_nonneg_right zero_le)).prodMk ((ContDiffOn.partialFst h1 hU).prodMk
        ((ContDiffOn.partialFst h2 hU).prodMk (ContDiffOn.partialSnd h2 hU)))))))

/-- Derivative of `z ↦ jet0Lift γ (z, t)` along the `z`-coordinate. -/
theorem hasDerivAt_jet0Lift_fst {q : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 1 γ U) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun z ↦ jet0Lift γ (z, p.2)) (1, 0, partialFst γ p) p.1 :=
  (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2).prodMk
    ((ContDiffOn.differentiableAt_fst hγ hU le_rfl hp).hasDerivAt))

/-- Derivative of `t ↦ jet0Lift γ (z, t)` along the `t`-coordinate. -/
theorem hasDerivAt_jet0Lift_snd {q : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 1 γ U) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun t ↦ jet0Lift γ (p.1, t)) (0, 1, partialSnd γ p) p.2 :=
  (hasDerivAt_const p.2 p.1).prodMk ((hasDerivAt_id p.2).prodMk
    ((ContDiffOn.differentiableAt_snd hγ hU le_rfl hp).hasDerivAt))

/-- Derivative of `z ↦ jet1Lift γ (z, t)` along the `z`-coordinate. -/
theorem hasDerivAt_jet1Lift_fst {q : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 2 γ U) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun z ↦ jet1Lift γ (z, p.2))
      (1, 0, partialFst γ p, partialFst (partialFst γ) p, partialFst (partialSnd γ) p) p.1 :=
  (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2).prodMk
    ((ContDiffOn.differentiableAt_fst (hγ.of_le (by norm_num)) hU le_rfl hp).hasDerivAt.prodMk
      ((ContDiffOn.differentiableAt_fst
          (ContDiffOn.partialFst hγ hU) hU le_rfl hp).hasDerivAt.prodMk
        ((ContDiffOn.differentiableAt_fst (ContDiffOn.partialSnd hγ hU) hU le_rfl hp).hasDerivAt))))

/-- Derivative of `t ↦ jet1Lift γ (z, t)` along the `t`-coordinate. -/
theorem hasDerivAt_jet1Lift_snd {q : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 2 γ U) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun t ↦ jet1Lift γ (p.1, t))
      (0, 1, partialSnd γ p, partialFst (partialSnd γ) p, partialSnd (partialSnd γ) p) p.2 := by
  have htz : HasDerivAt (fun t ↦ partialFst γ (p.1, t)) (partialFst (partialSnd γ) p) p.2 := by
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hU hγ hp]
    exact (ContDiffOn.differentiableAt_snd (ContDiffOn.partialFst hγ hU) hU le_rfl hp).hasDerivAt
  exact (hasDerivAt_const p.2 p.1).prodMk ((hasDerivAt_id p.2).prodMk
    ((ContDiffOn.differentiableAt_snd (hγ.of_le (by norm_num)) hU le_rfl hp).hasDerivAt.prodMk
      (htz.prodMk
        (ContDiffOn.differentiableAt_snd
          (ContDiffOn.partialSnd hγ hU) hU le_rfl hp).hasDerivAt)))

/-! ### 2. Total Derivatives and Jacobian Regularity -/

section TotalDeriv

variable {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order total `z`-derivative `D_z F` for `F : Jet0 q → E`, evaluated on `Jet1 q`. -/
noncomputable def totalDz1 (F : Jet0 q → E) (p : Jet1 q) : E :=
  fderiv ℝ F (jet1ToJet0 p) (1, 0, p.xz)

/-- First-order total `t`-derivative `D_t F` for `F : Jet0 q → E`, evaluated on `Jet1 q`. -/
noncomputable def totalDt1 (F : Jet0 q → E) (p : Jet1 q) : E :=
  fderiv ℝ F (jet1ToJet0 p) (0, 1, p.xt)

/-- Second-order total `z`-derivative `D_z F` for `F : Jet1 q → E`, evaluated on `Jet2 q`. -/
noncomputable def totalDz2 (F : Jet1 q → E) (p : Jet2 q) : E :=
  fderiv ℝ F (jet2ToJet1 p) (1, 0, p.xz, p.xzz, p.xzt)

/-- Second-order total `t`-derivative `D_t F` for `F : Jet1 q → E`, evaluated on `Jet2 q`. -/
noncomputable def totalDt2 (F : Jet1 q → E) (p : Jet2 q) : E :=
  fderiv ℝ F (jet2ToJet1 p) (0, 1, p.xt, p.xzt, p.xtt)

/-- Definitional unfolding of `totalDz1`. -/
theorem totalDz1_def (F : Jet0 q → E) (p : Jet1 q) :
    totalDz1 F p = fderiv ℝ F (jet1ToJet0 p) (1, 0, p.xz) := rfl

/-- Definitional unfolding of `totalDt1`. -/
theorem totalDt1_def (F : Jet0 q → E) (p : Jet1 q) :
    totalDt1 F p = fderiv ℝ F (jet1ToJet0 p) (0, 1, p.xt) := rfl

/-- Definitional unfolding of `totalDz2`. -/
theorem totalDz2_def (F : Jet1 q → E) (p : Jet2 q) :
    totalDz2 F p = fderiv ℝ F (jet2ToJet1 p) (1, 0, p.xz, p.xzz, p.xzt) := rfl

/-- Definitional unfolding of `totalDt2`. -/
theorem totalDt2_def (F : Jet1 q → E) (p : Jet2 q) :
    totalDt2 F p = fderiv ℝ F (jet2ToJet1 p) (0, 1, p.xt, p.xzt, p.xtt) := rfl

/-- Coordinate expansion of `totalDz1`. -/
theorem totalDz1_eq_sum (F : Jet0 q → E) (p : Jet1 q) :
    totalDz1 F p = fderiv ℝ F (jet1ToJet0 p) (Jet0.basisZ q) +
      ∑ α : Fin q, p.xz α • fderiv ℝ F (jet1ToJet0 p) (Jet0.basisX α) := by
  rw [totalDz1_def, Jet0.clm_apply_eq_sum]; simp [Jet1.xz]

/-- Coordinate expansion of `totalDt1`. -/
theorem totalDt1_eq_sum (F : Jet0 q → E) (p : Jet1 q) :
    totalDt1 F p = fderiv ℝ F (jet1ToJet0 p) (Jet0.basisT q) +
      ∑ α : Fin q, p.xt α • fderiv ℝ F (jet1ToJet0 p) (Jet0.basisX α) := by
  rw [totalDt1_def, Jet0.clm_apply_eq_sum]; simp [Jet1.xt]

/-- Coordinate expansion of `totalDz2`. -/
theorem totalDz2_eq_sum (F : Jet1 q → E) (p : Jet2 q) :
    totalDz2 F p = fderiv ℝ F (jet2ToJet1 p) (Jet1.basisZ q) +
      ∑ α : Fin q, p.xz α • fderiv ℝ F (jet2ToJet1 p) (Jet1.basisX α) +
      ∑ α : Fin q, p.xzz α • fderiv ℝ F (jet2ToJet1 p) (Jet1.basisXz α) +
      ∑ α : Fin q, p.xzt α • fderiv ℝ F (jet2ToJet1 p) (Jet1.basisXt α) := by
  rw [totalDz2_def, Jet1.clm_apply_eq_sum]; simp [Jet2.xz, Jet2.xzz, Jet2.xzt]

/-- Coordinate expansion of `totalDt2`. -/
theorem totalDt2_eq_sum (F : Jet1 q → E) (p : Jet2 q) :
    totalDt2 F p = fderiv ℝ F (jet2ToJet1 p) (Jet1.basisT q) +
      ∑ α : Fin q, p.xt α • fderiv ℝ F (jet2ToJet1 p) (Jet1.basisX α) +
      ∑ α : Fin q, p.xzt α • fderiv ℝ F (jet2ToJet1 p) (Jet1.basisXz α) +
      ∑ α : Fin q, p.xtt α • fderiv ℝ F (jet2ToJet1 p) (Jet1.basisXt α) := by
  rw [totalDt2_def, Jet1.clm_apply_eq_sum]; simp [Jet2.xt, Jet2.xzt, Jet2.xtt]

/-- Difference rule for `totalDz2`. -/
theorem totalDz2_sub {F G : Jet1 q → E} {p : Jet2 q}
    (hF : DifferentiableAt ℝ F (jet2ToJet1 p)) (hG : DifferentiableAt ℝ G (jet2ToJet1 p)) :
    totalDz2 (fun j ↦ F j - G j) p = totalDz2 F p - totalDz2 G p := by
  rw [totalDz2_def]; change fderiv ℝ (F - G) _ _ = _
  rw [(hF.hasFDerivAt.sub hG.hasFDerivAt).fderiv]; rfl

/-- Difference rule for `totalDt2`. -/
theorem totalDt2_sub {F G : Jet1 q → E} {p : Jet2 q}
    (hF : DifferentiableAt ℝ F (jet2ToJet1 p)) (hG : DifferentiableAt ℝ G (jet2ToJet1 p)) :
    totalDt2 (fun j ↦ F j - G j) p = totalDt2 F p - totalDt2 G p := by
  rw [totalDt2_def]; change fderiv ℝ (F - G) _ _ = _
  rw [(hF.hasFDerivAt.sub hG.hasFDerivAt).fderiv]; rfl

/-- Leibniz rule for `totalDz2` of a scalar product `c • F`. -/
theorem totalDz2_smul {c : Jet1 q → ℝ} {F : Jet1 q → E} {p : Jet2 q}
    (hc : DifferentiableAt ℝ c (jet2ToJet1 p)) (hF : DifferentiableAt ℝ F (jet2ToJet1 p)) :
    totalDz2 (fun j ↦ c j • F j) p =
      totalDz2 c p • F (jet2ToJet1 p) + c (jet2ToJet1 p) • totalDz2 F p := by
  rw [totalDz2_def]; change fderiv ℝ (c • F) _ _ = _
  rw [(hc.hasFDerivAt.smul hF.hasFDerivAt).fderiv]; simp [totalDz2_def, add_comm]

/-- Leibniz rule for `totalDt2` of a scalar product `c • F`. -/
theorem totalDt2_smul {c : Jet1 q → ℝ} {F : Jet1 q → E} {p : Jet2 q}
    (hc : DifferentiableAt ℝ c (jet2ToJet1 p)) (hF : DifferentiableAt ℝ F (jet2ToJet1 p)) :
    totalDt2 (fun j ↦ c j • F j) p =
      totalDt2 c p • F (jet2ToJet1 p) + c (jet2ToJet1 p) • totalDt2 F p := by
  rw [totalDt2_def]; change fderiv ℝ (c • F) _ _ = _
  rw [(hc.hasFDerivAt.smul hF.hasFDerivAt).fderiv]; simp [totalDt2_def, add_comm]

private lemma fderiv_comp_jet1ToJet0 (F : Jet0 q → E) (p : Jet1 q) :
    fderiv ℝ (fun j : Jet1 q ↦ F (jet1ToJet0 j)) p =
      (fderiv ℝ F (jet1ToJet0 p)).comp (jet1ToJet0CLM q) := by
  by_cases hF : DifferentiableAt ℝ F (jet1ToJet0 p)
  · exact (hF.hasFDerivAt.comp p (hasFDerivAt_jet1ToJet0 p)).fderiv
  · rw [fderiv_zero_of_not_differentiableAt hF]
    by_cases hG : DifferentiableAt ℝ (fun j : Jet1 q ↦ F (jet1ToJet0 j)) p
    · exfalso; apply hF
      have hsec : F = (fun j : Jet1 q ↦ F (jet1ToJet0 j)) ∘
          fun u : Jet0 q ↦ (u.1, u.2.1, u.2.2, p.xz, p.xt) := rfl
      rw [hsec]; exact hG.comp (jet1ToJet0 p) (differentiableAt_fst.prodMk
        ((differentiableAt_fst.comp _ differentiableAt_snd).prodMk
          ((differentiableAt_snd.comp _ differentiableAt_snd).prodMk
            ((differentiableAt_const _).prodMk (differentiableAt_const _)))))
    · rw [fderiv_zero_of_not_differentiableAt hG]; simp

/-- Compatibility of `totalDz2` and `totalDz1` under pullback by `jet1ToJet0`. -/
theorem totalDz2_comp_jet1ToJet0 (F : Jet0 q → E) (p : Jet2 q) :
    totalDz2 (fun j ↦ F (jet1ToJet0 j)) p = totalDz1 F (jet2ToJet1 p) := by
  rw [totalDz2_def, totalDz1_def, fderiv_comp_jet1ToJet0]; rfl

/-- Compatibility of `totalDt2` and `totalDt1` under pullback by `jet1ToJet0`. -/
theorem totalDt2_comp_jet1ToJet0 (F : Jet0 q → E) (p : Jet2 q) :
    totalDt2 (fun j ↦ F (jet1ToJet0 j)) p = totalDt1 F (jet2ToJet1 p) := by
  rw [totalDt2_def, totalDt1_def, fderiv_comp_jet1ToJet0]; rfl

/-- Chain rule relating `partialFst (F ∘ jet0Lift γ)` to `totalDz1`. -/
theorem partialFst_comp_jet0Lift {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 1 γ U)
    {F : Jet0 q → E} {p : ℝ × ℝ} (hp : p ∈ U) (hF : DifferentiableAt ℝ F (jet0Lift γ p)) :
    partialFst (fun r ↦ F (jet0Lift γ r)) p = totalDz1 F (jet1Lift γ p) := by
  rw [partialFst_def, totalDz1_def, jet1ToJet0_jet1Lift]
  simpa [Function.comp_def, jet1Lift] using
    (hF.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_jet0Lift_fst hU hγ hp)).deriv

/-- Chain rule relating `partialSnd (F ∘ jet0Lift γ)` to `totalDt1`. -/
theorem partialSnd_comp_jet0Lift {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 1 γ U)
    {F : Jet0 q → E} {p : ℝ × ℝ} (hp : p ∈ U) (hF : DifferentiableAt ℝ F (jet0Lift γ p)) :
    partialSnd (fun r ↦ F (jet0Lift γ r)) p = totalDt1 F (jet1Lift γ p) := by
  rw [partialSnd_def, totalDt1_def, jet1ToJet0_jet1Lift]
  simpa [Function.comp_def, jet1Lift] using
    (hF.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_jet0Lift_snd hU hγ hp)).deriv

/-- Chain rule relating `partialFst (F ∘ jet1Lift γ)` to `totalDz2`. -/
theorem partialFst_comp_jet1Lift {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 2 γ U)
    {F : Jet1 q → E} {p : ℝ × ℝ} (hp : p ∈ U) (hF : DifferentiableAt ℝ F (jet1Lift γ p)) :
    partialFst (fun r ↦ F (jet1Lift γ r)) p = totalDz2 F (jet2Lift γ p) := by
  rw [partialFst_def, totalDz2_def, jet2ToJet1_jet2Lift]
  simpa [Function.comp_def, jet2Lift] using
    (hF.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_jet1Lift_fst hU hγ hp)).deriv

/-- Chain rule relating `partialSnd (F ∘ jet1Lift γ)` to `totalDt2`. -/
theorem partialSnd_comp_jet1Lift {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 2 γ U)
    {F : Jet1 q → E} {p : ℝ × ℝ} (hp : p ∈ U) (hF : DifferentiableAt ℝ F (jet1Lift γ p)) :
    partialSnd (fun r ↦ F (jet1Lift γ r)) p = totalDt2 F (jet2Lift γ p) := by
  rw [partialSnd_def, totalDt2_def, jet2ToJet1_jet2Lift]
  simpa [Function.comp_def, jet2Lift] using
    (hF.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_jet1Lift_snd hU hγ hp)).deriv

/-- Vanishing of `totalDz2 Δ` along `C²` solutions `γ` of `Δ (jet1Lift γ) = 0`. -/
theorem totalDz2_comp_jet2Lift_eq_zero {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 2 γ U)
    {Δ : Jet1 q → E} (hsol : ∀ r ∈ U, Δ (jet1Lift γ r) = 0)
    {p : ℝ × ℝ} (hp : p ∈ U) (hΔ : DifferentiableAt ℝ Δ (jet1Lift γ p)) :
    totalDz2 Δ (jet2Lift γ p) = 0 := by
  rw [← partialFst_comp_jet1Lift hU hγ hp hΔ, partialFst_congrOn hU hp hsol]; simp

/-- Vanishing of `totalDt2 Δ` along `C²` solutions `γ` of `Δ (jet1Lift γ) = 0`. -/
theorem totalDt2_comp_jet2Lift_eq_zero {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 2 γ U)
    {Δ : Jet1 q → E} (hsol : ∀ r ∈ U, Δ (jet1Lift γ r) = 0)
    {p : ℝ × ℝ} (hp : p ∈ U) (hΔ : DifferentiableAt ℝ Δ (jet1Lift γ p)) :
    totalDt2 Δ (jet2Lift γ p) = 0 := by
  rw [← partialSnd_comp_jet1Lift hU hγ hp hΔ, partialSnd_congrOn hU hp hsol]; simp

end TotalDeriv

/-- Full-rank Jacobian regularity for a first-order PDE residual `Δ` on a jet domain `Ω`. -/
def HasFullRankJacobianOn1 {q l : ℕ} (Ω : Set (Jet1 q)) (Δ : Jet1 q → Fin l → ℝ) : Prop :=
  ∀ j ∈ Ω, Δ j = 0 → DifferentiableAt ℝ Δ j ∧ Function.Surjective (fderiv ℝ Δ j)

/-- Global full-rank Jacobian regularity for a first-order PDE residual `Δ` on `Jet1 q`. -/
def HasFullRankJacobian1 {q l : ℕ} (Δ : Jet1 q → Fin l → ℝ) : Prop :=
  HasFullRankJacobianOn1 Set.univ Δ

private lemma surjective_of_basis_hit {E : Type*} [AddCommGroup E] [Module ℝ E] {l : ℕ}
    (L : E →ₗ[ℝ] (Fin l → ℝ)) (h : ∀ ν : Fin l, ∃ w : E, L w = Pi.single ν 1) :
    Function.Surjective L := by
  intro y; choose w hw using h; refine ⟨∑ ν : Fin l, y ν • w ν, ?_⟩
  ext μ; simp [map_sum, map_smul, hw, Pi.single_apply]

/-- Full-rank Jacobian criterion for scalar-equation (`l = 1`) first-order systems. -/
theorem hasFullRankJacobianOn1_finOne {q : ℕ} {Ω : Set (Jet1 q)} {Δ : Jet1 q → Fin 1 → ℝ}
    (hdiff : ∀ j ∈ Ω, Δ j = 0 → DifferentiableAt ℝ Δ j)
    (hnonzero : ∀ j ∈ Ω, Δ j = 0 → ∃ w : Jet1 q, fderiv ℝ Δ j w 0 ≠ 0) :
    HasFullRankJacobianOn1 Ω Δ := by
  intro j hj hzero
  refine ⟨hdiff j hj hzero, surjective_of_basis_hit (fderiv ℝ Δ j).toLinearMap fun ν ↦ ?_⟩
  fin_cases ν; obtain ⟨w, hw⟩ := hnonzero j hj hzero
  refine ⟨(fderiv ℝ Δ j w 0)⁻¹ • w, ?_⟩; ext μ; fin_cases μ; simp [map_smul, inv_mul_cancel₀ hw]

private def jet1X0CLM : Jet1 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))

private def jet1Xz0CLM : Jet1 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))

private def jet1Xt0CLM : Jet1 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))

/-- Full-rank Jacobian verification for the nonlinear transport wave PDE `x_t - (x + 1) x_z`. -/
theorem wavePde_hasFullRankJacobian1 :
    HasFullRankJacobian1 (fun (j : Jet1 1) (_ν : Fin 1) ↦ j.xt 0 - (j.x 0 + 1) * j.xz 0) := by
  have hhas : ∀ j : Jet1 1, ∃ L : Jet1 1 →L[ℝ] (Fin 1 → ℝ),
      HasFDerivAt (fun (p : Jet1 1) (_ν : Fin 1) ↦ p.xt 0 - (p.x 0 + 1) * p.xz 0) L j ∧
      L (Jet1.basisXt 0) 0 = 1 := fun j ↦ by
    have hd := jet1Xt0CLM.hasFDerivAt.sub
      ((jet1X0CLM.hasFDerivAt.add (hasFDerivAt_const 1 j)).mul jet1Xz0CLM.hasFDerivAt)
    exact ⟨ContinuousLinearMap.pi fun _ ↦ _, hasFDerivAt_pi.mpr fun _ ↦ hd,
      by simp [jet1Xt0CLM, jet1X0CLM, jet1Xz0CLM, Jet1.basisXt]⟩
  refine hasFullRankJacobianOn1_finOne (fun j _ _ ↦ (hhas j).choose_spec.1.differentiableAt)
    fun j _ _ ↦ ⟨Jet1.basisXt 0, ?_⟩
  rw [(hhas j).choose_spec.1.fderiv, (hhas j).choose_spec.2]; exact one_ne_zero

/-! ### 3. Arbitrary-Order Jet Spaces `JetR`, Lifts, and Commutativity of Total Derivatives -/

/-- Multi-index set `(i, j)` with total derivative order `i + j ≤ r`. -/
abbrev JetIdx (r : ℕ) : Type := {k : Fin (r + 1) × Fin (r + 1) // (k.1 : ℕ) + (k.2 : ℕ) ≤ r}

/-- Arbitrary-order `r`-jet space `(z, t, (∂_z^i ∂_t^j x)_{i + j ≤ r})`. -/
abbrev JetR (q r : ℕ) : Type := ℝ × ℝ × (JetIdx r → Fin q → ℝ)

/-- Full-rank Jacobian regularity for an `s`-order PDE residual `Δ` on a jet domain `Ω`. -/
def HasFullRankJacobianOnR {q l s : ℕ} (Ω : Set (JetR q s)) (Δ : JetR q s → Fin l → ℝ) : Prop :=
  ∀ j ∈ Ω, Δ j = 0 → DifferentiableAt ℝ Δ j ∧ Function.Surjective (fderiv ℝ Δ j)

/-- Global full-rank Jacobian regularity for an `s`-order PDE residual `Δ` on `JetR q s`. -/
def HasFullRankJacobianR {q l s : ℕ} (Δ : JetR q s → Fin l → ℝ) : Prop :=
  HasFullRankJacobianOnR Set.univ Δ

namespace JetIdx

/-- Multi-index `(0, 0)` corresponding to the zero-order dependent variable `x`. -/
def zero (r : ℕ) : JetIdx r := ⟨(0, 0), by simp⟩

/-- Multi-index `(1, 0)` corresponding to `x_z` for `r ≥ 1`. -/
def dz {r : ℕ} (hr : 1 ≤ r) : JetIdx r := ⟨(⟨1, by omega⟩, 0), by simp [hr]⟩

/-- Multi-index `(0, 1)` corresponding to `x_t` for `r ≥ 1`. -/
def dt {r : ℕ} (hr : 1 ≤ r) : JetIdx r := ⟨(0, ⟨1, by omega⟩), by simp [hr]⟩

/-- Coercion of a multi-index of order `≤ s` to order `≤ r` when `s ≤ r`. -/
def castLE {s r : ℕ} (h : s ≤ r) (k : JetIdx s) : JetIdx r :=
  ⟨(Fin.castLE (by omega) k.1.1, Fin.castLE (by omega) k.1.2), by simpa using le_trans k.2 h⟩

/-- Shift `(i, j) ↦ (i + 1, j)` into order `r + 1`. -/
def shiftZ {r : ℕ} (k : JetIdx r) : JetIdx (r + 1) :=
  ⟨(k.1.1.succ, k.1.2.castSucc), by simp [Fin.val_succ, Fin.val_castSucc]; omega⟩

/-- Shift `(i, j) ↦ (i, j + 1)` into order `r + 1`. -/
def shiftT {r : ℕ} (k : JetIdx r) : JetIdx (r + 1) :=
  ⟨(k.1.1.castSucc, k.1.2.succ), by simp [Fin.val_castSucc, Fin.val_succ]; omega⟩

/-- Definitional unfolding of `JetIdx.zero`. -/
theorem zero_def (r : ℕ) : (zero r).1 = (0, 0) := rfl

/-- Definitional unfolding of `JetIdx.shiftZ`. -/
theorem shiftZ_def {r : ℕ} (k : JetIdx r) : (shiftZ k).1 = (k.1.1.succ, k.1.2.castSucc) := rfl

/-- Definitional unfolding of `JetIdx.shiftT`. -/
theorem shiftT_def {r : ℕ} (k : JetIdx r) : (shiftT k).1 = (k.1.1.castSucc, k.1.2.succ) := rfl

end JetIdx

/-- Canonical truncation projection from `JetR q r` to `JetR q s` when `s ≤ r`. -/
def jetRTo {q r s : ℕ} (h : s ≤ r) (p : JetR q r) : JetR q s :=
  (p.1, p.2.1, fun k ↦ p.2.2 (JetIdx.castLE h k))

/-- Definitional unfolding of `jetRTo`. -/
theorem jetRTo_def {q r s : ℕ} (h : s ≤ r) (p : JetR q r) :
    jetRTo h p = (p.1, p.2.1, fun k ↦ p.2.2 (JetIdx.castLE h k)) := rfl

/-- Truncation projection `jetRTo` packaged as a continuous linear map. -/
def jetRToCLM (q : ℕ) {r s : ℕ} (h : s ≤ r) : JetR q r →L[ℝ] JetR q s :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    (((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
      ((ContinuousLinearMap.pi fun k : JetIdx s ↦ ContinuousLinearMap.proj (JetIdx.castLE h k)).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))

/-- Evaluation formula for `jetRToCLM`. -/
@[simp, grind =] theorem jetRToCLM_apply {q r s : ℕ} (h : s ≤ r) (p : JetR q r) :
    jetRToCLM q h p = jetRTo h p := rfl

/-- Fréchet derivative of `jetRTo`. -/
theorem hasFDerivAt_jetRTo {q r s : ℕ} (h : s ≤ r) (p : JetR q r) :
    HasFDerivAt (jetRTo (q := q) h) (jetRToCLM q h) p := (jetRToCLM q h).hasFDerivAt

/-- Functorial composition law for `jetRTo`. -/
theorem jetRTo_jetRTo {q r s t : ℕ} (hts : t ≤ s) (hsr : s ≤ r) (p : JetR q r) :
    jetRTo hts (jetRTo hsr p) = jetRTo (le_trans hts hsr) p := by ext <;> rfl

/-- Iterated planar partial derivative `∂_z^i ∂_t^j γ`. -/
noncomputable def iterPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : ℕ) (γ : ℝ × ℝ → E) : ℝ × ℝ → E := partialFst^[i] (partialSnd^[j] γ)

/-- Definitional unfolding of `iterPartial`. -/
theorem iterPartial_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : ℕ) (γ : ℝ × ℝ → E) : iterPartial i j γ = partialFst^[i] (partialSnd^[j] γ) := rfl

/-- Zeroth iterated partial derivative `(0, 0)` equals `γ`. -/
@[simp] theorem iterPartial_zero_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ × ℝ → E) : iterPartial 0 0 γ = γ := rfl

private lemma contDiffOn_iterate_partialSnd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → E} :
    ∀ (j : ℕ) {n : WithTop ℕ∞}, ContDiffOn ℝ (n + j) F U → ContDiffOn ℝ n (partialSnd^[j] F) U
  | 0, _, hF => by simpa using hF
  | j + 1, n, hF => by
    have hstep : ContDiffOn ℝ (n + 1 + j) F U := by
      simpa [add_assoc, add_comm, add_left_comm] using hF
    simpa [Function.iterate_succ_apply'] using
      ContDiffOn.partialSnd (contDiffOn_iterate_partialSnd hU j hstep) hU

private lemma contDiffOn_iterate_partialFst {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → E} :
    ∀ (i : ℕ) {n : WithTop ℕ∞}, ContDiffOn ℝ (n + i) F U → ContDiffOn ℝ n (partialFst^[i] F) U
  | 0, _, hF => by simpa using hF
  | i + 1, n, hF => by
    have hstep : ContDiffOn ℝ (n + 1 + i) F U := by
      simpa [add_assoc, add_comm, add_left_comm] using hF
    simpa [Function.iterate_succ_apply'] using
      ContDiffOn.partialFst (contDiffOn_iterate_partialFst hU i hstep) hU

/-- Regularity of `iterPartial i j γ` for `C^(n + i + j)` maps on an open planar domain `U`. -/
theorem contDiffOn_iterPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {γ : ℝ × ℝ → E} {i j : ℕ} {n : WithTop ℕ∞}
    (hγ : ContDiffOn ℝ (n + (i + j : ℕ)) γ U) : ContDiffOn ℝ n (iterPartial i j γ) U := by
  rw [show n + ((i + j : ℕ) : WithTop ℕ∞) = (n + (i : ℕ)) + (j : ℕ) by push_cast; ring] at hγ
  exact contDiffOn_iterate_partialFst hU i (contDiffOn_iterate_partialSnd hU j hγ)

private lemma partialSnd_iterate_partialFst {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → E} :
    ∀ (i : ℕ), ContDiffOn ℝ (↑(i + 1) : WithTop ℕ∞) F U →
      EqOn (partialSnd (partialFst^[i] F)) (partialFst^[i] (partialSnd F)) U
  | 0, _ => fun _ _ ↦ rfl
  | i + 1, hF => fun p hp ↦ by
    have h2 := contDiffOn_iterate_partialFst hU i (by
      rwa [show (2 : WithTop ℕ∞) + (i : ℕ) = ↑(i + 2) by norm_cast; omega])
    rw [Function.iterate_succ_apply', ← partialFst_partialSnd_eq_partialSnd_partialFst hU h2 hp,
      Function.iterate_succ_apply']
    exact partialFst_congrOn hU hp
      (partialSnd_iterate_partialFst hU i (hF.of_le (by norm_cast; omega)))

/-- Arbitrary-order `r`-jet prolongation `j^r(γ)(z, t)` of a planar map `γ`. -/
noncomputable def jetRLift {q : ℕ} (r : ℕ) (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) : JetR q r :=
  (p.1, p.2, fun k ↦ iterPartial k.1.1 k.1.2 γ p)

/-- Definitional unfolding of `jetRLift`. -/
theorem jetRLift_def {q : ℕ} (r : ℕ) (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    jetRLift r γ p = (p.1, p.2, fun k ↦ iterPartial k.1.1 k.1.2 γ p) := rfl

/-- First-order `z`-derivative entry of `jetRLift r γ p`. -/
@[simp] theorem jetRLift_dz {q r : ℕ} (hr : 1 ≤ r) (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    (jetRLift r γ p).2.2 (JetIdx.dz hr) = partialFst γ p := rfl

/-- First-order `t`-derivative entry of `jetRLift r γ p`. -/
@[simp] theorem jetRLift_dt {q r : ℕ} (hr : 1 ≤ r) (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    (jetRLift r γ p).2.2 (JetIdx.dt hr) = partialSnd γ p := rfl

@[simp] theorem jetRTo_jetRLift {q r s : ℕ} (h : s ≤ r) (γ : ℝ × ℝ → Fin q → ℝ) (p : ℝ × ℝ) :
    jetRTo h (jetRLift r γ p) = jetRLift s γ p := rfl

/-- Regularity preservation for `jetRLift r γ` on an open set `U`. -/
theorem ContDiffOn.jetRLift {q : ℕ} (r : ℕ) {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ (n + r) γ U) :
    ContDiffOn ℝ n (jetRLift r γ) U := by
  refine contDiffOn_fst.prodMk (contDiffOn_snd.prodMk (contDiffOn_pi.mpr fun k ↦ ?_))
  exact contDiffOn_iterPartial hU (hγ.of_le (add_le_add le_rfl (by norm_cast; exact k.2)))

/-- Total `z`-tangent vector `(1, 0, shiftZ)` on `JetR q r` from `JetR q (r + 1)`. -/
def totalTangentZ {q r : ℕ} (p : JetR q (r + 1)) : JetR q r :=
  (1, 0, fun k ↦ p.2.2 (JetIdx.shiftZ k))

/-- Total `t`-tangent vector `(0, 1, shiftT)` on `JetR q r` from `JetR q (r + 1)`. -/
def totalTangentT {q r : ℕ} (p : JetR q (r + 1)) : JetR q r :=
  (0, 1, fun k ↦ p.2.2 (JetIdx.shiftT k))

/-- Definitional unfolding of `totalTangentZ`. -/
theorem totalTangentZ_def {q r : ℕ} (p : JetR q (r + 1)) :
    totalTangentZ p = (1, 0, fun k ↦ p.2.2 (JetIdx.shiftZ k)) := rfl

/-- Definitional unfolding of `totalTangentT`. -/
theorem totalTangentT_def {q r : ℕ} (p : JetR q (r + 1)) :
    totalTangentT p = (0, 1, fun k ↦ p.2.2 (JetIdx.shiftT k)) := rfl

/-- Total `z`-derivative `D_z F` for `F : JetR q r → E`, evaluated on `JetR q (r + 1)`. -/
noncomputable def totalDzR {q r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : JetR q r → E) (p : JetR q (r + 1)) : E :=
  fderiv ℝ F (jetRTo (Nat.le_succ r) p) (totalTangentZ p)

/-- Total `t`-derivative `D_t F` for `F : JetR q r → E`, evaluated on `JetR q (r + 1)`. -/
noncomputable def totalDtR {q r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : JetR q r → E) (p : JetR q (r + 1)) : E :=
  fderiv ℝ F (jetRTo (Nat.le_succ r) p) (totalTangentT p)

/-- Definitional unfolding of `totalDzR`. -/
theorem totalDzR_def {q r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : JetR q r → E) (p : JetR q (r + 1)) :
    totalDzR F p = fderiv ℝ F (jetRTo (Nat.le_succ r) p) (totalTangentZ p) := rfl

/-- Definitional unfolding of `totalDtR`. -/
theorem totalDtR_def {q r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : JetR q r → E) (p : JetR q (r + 1)) :
    totalDtR F p = fderiv ℝ F (jetRTo (Nat.le_succ r) p) (totalTangentT p) := rfl

/-- Derivative of `z ↦ jetRLift r γ (z, t)` along the `z`-coordinate. -/
theorem hasDerivAt_jetRLift_fst {q : ℕ} (r : ℕ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ (↑(r + 1) : WithTop ℕ∞) γ U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun z ↦ jetRLift r γ (z, p.2)) (totalTangentZ (jetRLift (r + 1) γ p)) p.1 := by
  refine (hasDerivAt_id p.1).prodMk
    ((hasDerivAt_const p.1 p.2).prodMk (hasDerivAt_pi.mpr fun k ↦ ?_))
  have hle : (1 : WithTop ℕ∞) + ↑((k.1.1 : ℕ) + (k.1.2 : ℕ)) ≤ ↑(r + 1) := by
    norm_cast; have := k.2; omega
  simpa [totalTangentZ, jetRLift, JetIdx.shiftZ, iterPartial, partialFst_def,
    Function.iterate_succ_apply'] using
      (ContDiffOn.differentiableAt_fst
        (contDiffOn_iterPartial hU (hγ.of_le hle)) hU le_rfl hp).hasDerivAt

/-- Derivative of `t ↦ jetRLift r γ (z, t)` along the `t`-coordinate. -/
theorem hasDerivAt_jetRLift_snd {q : ℕ} (r : ℕ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ (↑(r + 1) : WithTop ℕ∞) γ U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun t ↦ jetRLift r γ (p.1, t)) (totalTangentT (jetRLift (r + 1) γ p)) p.2 := by
  refine (hasDerivAt_const p.2 p.1).prodMk
    ((hasDerivAt_id p.2).prodMk (hasDerivAt_pi.mpr fun k ↦ ?_))
  have hle : (1 : WithTop ℕ∞) + ↑((k.1.1 : ℕ) + (k.1.2 : ℕ)) ≤ ↑(r + 1) := by
    norm_cast; have := k.2; omega
  have hle' : (↑((k.1.1 : ℕ) + 1) : WithTop ℕ∞) + ↑(k.1.2 : ℕ) ≤ ↑(r + 1) := by
    norm_cast; have := k.2; omega
  have hd :=
    (ContDiffOn.differentiableAt_snd
      (contDiffOn_iterPartial hU (hγ.of_le hle)) hU le_rfl hp).hasDerivAt
  have hcomm : partialSnd (iterPartial k.1.1 k.1.2 γ) p = iterPartial k.1.1 (k.1.2 + 1) γ p := by
    simpa [iterPartial, Function.iterate_succ_apply'] using partialSnd_iterate_partialFst hU k.1.1
      (contDiffOn_iterate_partialSnd hU k.1.2 (hγ.of_le hle')) hp
  rw [← partialSnd_def, hcomm] at hd; simpa [totalTangentT, jetRLift, JetIdx.shiftT] using hd

/-- Chain rule relating `partialFst (F ∘ jetRLift r γ)` to `totalDzR`. -/
theorem partialFst_comp_jetRLift {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ (↑(r + 1) : WithTop ℕ∞) γ U)
    {F : JetR q r → E} {p : ℝ × ℝ} (hp : p ∈ U) (hF : DifferentiableAt ℝ F (jetRLift r γ p)) :
    partialFst (fun x ↦ F (jetRLift r γ x)) p = totalDzR F (jetRLift (r + 1) γ p) := by
  simpa [partialFst_def, totalDzR, jetRTo_jetRLift, Function.comp_def] using
    (hF.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_jetRLift_fst r hU hγ hp)).deriv

/-- Chain rule relating `partialSnd (F ∘ jetRLift r γ)` to `totalDtR`. -/
theorem partialSnd_comp_jetRLift {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ (↑(r + 1) : WithTop ℕ∞) γ U)
    {F : JetR q r → E} {p : ℝ × ℝ} (hp : p ∈ U) (hF : DifferentiableAt ℝ F (jetRLift r γ p)) :
    partialSnd (fun x ↦ F (jetRLift r γ x)) p = totalDtR F (jetRLift (r + 1) γ p) := by
  simpa [partialSnd_def, totalDtR, jetRTo_jetRLift, Function.comp_def] using
    (hF.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_jetRLift_snd r hU hγ hp)).deriv

private def totalTangentZShiftCLM (q r : ℕ) : JetR q (r + 1) →L[ℝ] JetR q r :=
  ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0
    ((ContinuousLinearMap.pi fun k : JetIdx r ↦ ContinuousLinearMap.proj (JetIdx.shiftZ k)).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))

private def totalTangentTShiftCLM (q r : ℕ) : JetR q (r + 1) →L[ℝ] JetR q r :=
  ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0
    ((ContinuousLinearMap.pi fun k : JetIdx r ↦ ContinuousLinearMap.proj (JetIdx.shiftT k)).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))

private lemma totalTangentZ_eq_const_add {q r : ℕ} (p : JetR q (r + 1)) :
    totalTangentZ p = ((1 : ℝ), (0 : ℝ), 0) + totalTangentZShiftCLM q r p := by
  ext <;> simp [totalTangentZ, totalTangentZShiftCLM]

private lemma totalTangentT_eq_const_add {q r : ℕ} (p : JetR q (r + 1)) :
    totalTangentT p = ((0 : ℝ), (1 : ℝ), 0) + totalTangentTShiftCLM q r p := by
  ext <;> simp [totalTangentT, totalTangentTShiftCLM]

/-- Commutativity of total derivatives `D_z (D_t F) = D_t (D_z F)` for `C²` jet functions. -/
theorem totalDzR_totalDtR_comm {q r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : JetR q r → E} (hF : ContDiff ℝ 2 F) (p : JetR q (r + 2)) :
    totalDzR (totalDtR F) p = totalDtR (totalDzR F) p := by
  let p₁ := jetRTo (Nat.le_succ (r + 1)) p
  let p₀ := jetRTo (Nat.le_succ r) p₁
  have hsymm := (hF.contDiffAt (x := p₀)).isSymmSndFDerivAt (by simp)
  have hdf : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p₀) p₀ :=
    ((hF.fderiv_right (by norm_num)).differentiable one_ne_zero p₀).hasFDerivAt
  have hf1 : HasFDerivAt (fun q₁ ↦ fderiv ℝ F (jetRTo (Nat.le_succ r) q₁))
      ((fderiv ℝ (fderiv ℝ F) p₀).comp (jetRToCLM q (Nat.le_succ r))) p₁ :=
    hdf.comp p₁ (hasFDerivAt_jetRTo (Nat.le_succ r) p₁)
  have ht1 : HasFDerivAt (totalTangentT (q := q) (r := r)) (totalTangentTShiftCLM q r) p₁ := by
    rw [show (totalTangentT (q := q) (r := r)) =
      (fun _ ↦ ((0 : ℝ), (1 : ℝ), 0)) + ⇑(totalTangentTShiftCLM q r) from
      funext totalTangentT_eq_const_add]
    simpa using (hasFDerivAt_const ((0 : ℝ), (1 : ℝ), (0 : JetIdx r → Fin q → ℝ)) p₁).add
      (totalTangentTShiftCLM q r).hasFDerivAt
  have hz1 : HasFDerivAt (totalTangentZ (q := q) (r := r)) (totalTangentZShiftCLM q r) p₁ := by
    rw [show (totalTangentZ (q := q) (r := r)) =
      (fun _ ↦ ((1 : ℝ), (0 : ℝ), 0)) + ⇑(totalTangentZShiftCLM q r) from
      funext totalTangentZ_eq_const_add]
    simpa using (hasFDerivAt_const ((1 : ℝ), (0 : ℝ), (0 : JetIdx r → Fin q → ℝ)) p₁).add
      (totalTangentZShiftCLM q r).hasFDerivAt
  have hDt_fd : HasFDerivAt (totalDtR F) _ p₁ := hf1.clm_apply ht1
  have hDz_fd : HasFDerivAt (totalDzR F) _ p₁ := hf1.clm_apply hz1
  have hcross : totalTangentTShiftCLM q r (totalTangentZ p) =
      totalTangentZShiftCLM q r (totalTangentT p) := by ext k α <;> rfl
  have hp1_tz : jetRTo (Nat.le_succ r) (totalTangentZ p) = totalTangentZ p₁ := by ext k α <;> rfl
  have hp1_tt : jetRTo (Nat.le_succ r) (totalTangentT p) = totalTangentT p₁ := by ext k α <;> rfl
  rw [totalDzR, hDt_fd.fderiv, totalDtR, hDz_fd.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  change fderiv ℝ F p₀ (totalTangentTShiftCLM q r (totalTangentZ p)) +
      (fderiv ℝ (fderiv ℝ F) p₀) (jetRTo (Nat.le_succ r) (totalTangentZ p)) (totalTangentT p₁) =
    fderiv ℝ F p₀ (totalTangentZShiftCLM q r (totalTangentT p)) +
      (fderiv ℝ (fderiv ℝ F) p₀) (jetRTo (Nat.le_succ r) (totalTangentT p)) (totalTangentZ p₁)
  rw [hp1_tz, hp1_tt, hcross, hsymm.eq (totalTangentZ p₁) (totalTangentT p₁)]

/-- Iterated total `t`-derivative `D_t^j F` on `JetR q (r + j)`. -/
noncomputable def iterTotalDt {q r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (j : ℕ) → (JetR q r → E) → JetR q (r + j) → E
  | 0, F => F
  | j + 1, F => totalDtR (iterTotalDt j F)

/-- Zero-order case of `iterTotalDt`. -/
@[simp] theorem iterTotalDt_zero {q r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : JetR q r → E) : iterTotalDt 0 F = F := rfl

/-- Step formula for `iterTotalDt`. -/
@[simp] theorem iterTotalDt_succ {q r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (F : JetR q r → E) : iterTotalDt (j + 1) F = totalDtR (iterTotalDt j F) := rfl

/-- Iterated total `z`-derivative `D_z^i F` on `JetR q (r + i)`. -/
noncomputable def iterTotalDz {q r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (i : ℕ) → (JetR q r → E) → JetR q (r + i) → E
  | 0, F => F
  | i + 1, F => totalDzR (iterTotalDz i F)

/-- Zero-order case of `iterTotalDz`. -/
@[simp] theorem iterTotalDz_zero {q r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : JetR q r → E) : iterTotalDz 0 F = F := rfl

/-- Step formula for `iterTotalDz`. -/
@[simp] theorem iterTotalDz_succ {q r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ℕ) (F : JetR q r → E) : iterTotalDz (i + 1) F = totalDzR (iterTotalDz i F) := rfl

/-- Smoothness preservation under `iterTotalDt`. -/
theorem contDiff_iterTotalDt {q k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (j : ℕ) {F : JetR q k → E} {n : WithTop ℕ∞},
      ContDiff ℝ (n + j) F → ContDiff ℝ n (iterTotalDt j F)
  | 0, _, _, hF => by simpa [iterTotalDt] using hF
  | j + 1, F, n, hF => by
    have h1 : ContDiff ℝ ((n + 1) + j) F := by
      rwa [show (n + 1) + (j : WithTop ℕ∞) = n + ↑(j + 1) by push_cast; ring]
    exact (((contDiff_iterTotalDt j h1).fderiv_right le_rfl).comp
      (jetRToCLM q (Nat.le_succ _)).contDiff).clm_apply
      ((funext totalTangentT_eq_const_add : (totalTangentT (q := q) (r := k + j)) = _) ▸
        contDiff_const.add (totalTangentTShiftCLM q (k + j)).contDiff)

/-- Smoothness preservation under `iterTotalDz`. -/
theorem contDiff_iterTotalDz {q k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (i : ℕ) {F : JetR q k → E} {n : WithTop ℕ∞},
      ContDiff ℝ (n + i) F → ContDiff ℝ n (iterTotalDz i F)
  | 0, _, _, hF => by simpa [iterTotalDz] using hF
  | i + 1, F, n, hF => by
    have h1 : ContDiff ℝ ((n + 1) + i) F := by
      rwa [show (n + 1) + (i : WithTop ℕ∞) = n + ↑(i + 1) by push_cast; ring]
    exact (((contDiff_iterTotalDz i h1).fderiv_right le_rfl).comp
      (jetRToCLM q (Nat.le_succ _)).contDiff).clm_apply
      ((funext totalTangentZ_eq_const_add : (totalTangentZ (q := q) (r := k + i)) = _) ▸
        contDiff_const.add (totalTangentZShiftCLM q (k + i)).contDiff)

/-- Compatibility of iterated coordinate partial derivatives with iterated total derivatives. -/
theorem iterPartial_eq_iterTotalDz_iterTotalDt {q k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ × ℝ → Fin q → ℝ} :
    ∀ (i j : ℕ) {F : JetR q k → E}, ContDiff ℝ (↑(i + j : ℕ) : WithTop ℕ∞) F →
      ContDiffOn ℝ (↑(k + i + j : ℕ) : WithTop ℕ∞) γ U → ∀ p ∈ U,
      iterPartial i j (fun x ↦ F (jetRLift k γ x)) p =
        iterTotalDz i (iterTotalDt j F) (jetRLift (k + j + i) γ p) := by
  intro i; induction i with
  | zero =>
    intro j; induction j with
    | zero => intro _ _ _ _ _; rfl
    | succ j ih =>
      intro F hF hγ p hp
      have hEq : EqOn (iterPartial 0 j (fun x ↦ F (jetRLift k γ x)))
          (fun x ↦ iterTotalDt j F (jetRLift (k + j) γ x)) U := fun x hx ↦
        ih (hF.of_le (by norm_cast; omega)) (hγ.of_le (by norm_cast; omega)) x hx
      have h1 := partialSnd_congrOn hU hp hEq
      have h2 := partialSnd_comp_jetRLift (k + j) hU (hγ.of_le (by norm_cast)) hp
        ((contDiff_iterTotalDt j (n := 1) (hF.of_le (by norm_cast; omega))).differentiable
          one_ne_zero (jetRLift (k + j) γ p))
      rw [← h1] at h2
      have h2' : partialSnd (iterPartial 0 j (fun x ↦ F (jetRLift k γ x))) p =
          totalDtR (iterTotalDt j F) (jetRLift (k + (j + 1)) γ p) := h2
      simpa [iterPartial, Function.iterate_succ_apply', iterTotalDz, iterTotalDt] using h2'
  | succ i ih =>
    intro j F hF hγ p hp
    have hEq : EqOn (iterPartial i j (fun x ↦ F (jetRLift k γ x)))
        (fun x ↦ iterTotalDz i (iterTotalDt j F) (jetRLift (k + j + i) γ x)) U := fun x hx ↦
      ih j (hF.of_le (by norm_cast; omega)) (hγ.of_le (by norm_cast; omega)) x hx
    have hdt : ContDiff ℝ (1 + (i : WithTop ℕ∞)) (iterTotalDt j F) := contDiff_iterTotalDt j
      (hF.of_le (by rw [show (1 + (i : WithTop ℕ∞)) + (j : WithTop ℕ∞) = ↑(1 + i + j) by
        push_cast; ring]; norm_cast; omega))
    have h1 := partialFst_congrOn hU hp hEq
    have h2 := partialFst_comp_jetRLift (k + j + i) hU (hγ.of_le (by norm_cast; omega)) hp
      ((contDiff_iterTotalDz i (n := 1) hdt).differentiable one_ne_zero
        (jetRLift (k + j + i) γ p))
    rw [← h1] at h2
    have h2' : partialFst (iterPartial i j (fun x ↦ F (jetRLift k γ x))) p =
        totalDzR (iterTotalDz i (iterTotalDt j F)) (jetRLift (k + j + (i + 1)) γ p) := h2
    simpa [iterPartial, Function.iterate_succ_apply', iterTotalDz] using h2'

end Papers.arxiv_1905_10933
