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

public import Papers.arxiv_1905_10933.JetSpaces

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
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Generalized Symmetries of PDEs with Boundary Conditions

Formalizes Section 2 of Bernd Kolar and Markus Schöberl, *System-theoretic Analysis of Nonlinear
Infinite-dimensional Systems with Generalized Symmetries* (`arXiv:1905.10933v1`), in Lean with
standard axioms.

## Main declarations

* `PdeVectorField`, `Gen1VectorField`, `GenVectorField`, `evolutionaryChar`, `evolutionaryForm`:
  classical and generalized vector fields and their evolutionary forms (`v_Q`).
* `deriv_eps_graph_eq_evolutionaryChar`, `hasDerivAt_comp_evolutionary_base`,
  `hasDerivAt_jet1Lift_of_evolutionary`, `hasDerivAt_comp_jet1_evolutionary`,
  `deriv_eps_graph_eq_genEvolutionaryChar`, `hasDerivAt_comp_jetR_evolutionary`,
  `hasDerivAt_comp_jetR_of_graph_flow`: flow variation identities along group actions.
* `lieDeriv1`, `lieDeriv1Gen`, `lieDerivR`, `lieDerivEvR`, `lieDeriv1Gen_eq_lieDeriv1_ev_add`,
  `lieDerivR_eq_lieDerivEvR_add`: prolonged Lie derivatives and Olver's Proposition 5.5.
* `IsSmoothPdeSolution1`, `IsPdeInfSymmetryOn1`, `IsPdeInfSymmetry1`, `IsPdeBoundarySolution1`,
  `IsBcInfSymmetryOn1`, `IsPdeWithBcInfSymmetry1`, `IsRelaxedPdeWithBcInfSymmetry1`,
  `IsSmoothPdeSolutionR`, `IsPdeInfSymmetryOnR`, `IsPdeEvInfSymmetryOnR`,
  `IsPdeBoundarySolutionR`, `IsBcInfSymmetryOnR`, `IsPdeWithBcInfSymmetryR`:
  `C^∞` PDE and boundary-condition infinitesimal symmetries, `v_Q` equivalence, and witnesses.

## Source correspondence

`Nolcos_2019_Kolar.tex`, Section 2: Eqs. `(1)`–`(7)`.
-/

@[expose] public section

namespace Papers.arxiv_1905_10933

open Filter Set
open scoped ContDiff Topology BigOperators

/-! ### 1. Vector Fields, Evolutionary Form, Prolongation, and Olver Proposition 5.5 -/

/-- Classical (point) vector field `v_z ∂_z + v_t ∂_t + v_x^α ∂_{x^α}` on `Jet0 q`. -/
@[ext] structure PdeVectorField (q : ℕ) where
  /-- Component in the `z`-direction. -/
  vz : Jet0 q → ℝ
  /-- Component in the `t`-direction. -/
  vt : Jet0 q → ℝ
  /-- Components in the `x^α`-directions. -/
  vx : Jet0 q → Fin q → ℝ

/-- First-order generalized vector field `v_z ∂_z + v_t ∂_t + v_x^α ∂_{x^α}` on `Jet1 q`. -/
@[ext] structure Gen1VectorField (q : ℕ) where
  /-- Component in the `z`-direction. -/
  vz : Jet1 q → ℝ
  /-- Component in the `t`-direction. -/
  vt : Jet1 q → ℝ
  /-- Components in the `x^α`-directions. -/
  vx : Jet1 q → Fin q → ℝ

namespace PdeVectorField

/-- Embed a classical vector field on `Jet0 q` as a first-order generalized vector field. -/
def toGen1 {q : ℕ} (v : PdeVectorField q) : Gen1VectorField q where
  vz := fun p ↦ v.vz (jet1ToJet0 p)
  vt := fun p ↦ v.vt (jet1ToJet0 p)
  vx := fun p ↦ v.vx (jet1ToJet0 p)

/-- Component `v_z` of `v.toGen1`. -/
@[simp, grind =] theorem toGen1_vz {q : ℕ} (v : PdeVectorField q) (p : Jet1 q) :
    v.toGen1.vz p = v.vz (jet1ToJet0 p) := rfl

/-- Component `v_t` of `v.toGen1`. -/
@[simp, grind =] theorem toGen1_vt {q : ℕ} (v : PdeVectorField q) (p : Jet1 q) :
    v.toGen1.vt p = v.vt (jet1ToJet0 p) := rfl

/-- Component `v_x` of `v.toGen1`. -/
@[simp, grind =] theorem toGen1_vx {q : ℕ} (v : PdeVectorField q) (p : Jet1 q) :
    v.toGen1.vx p = v.vx (jet1ToJet0 p) := rfl

/-- Verticality predicate `v_z = 0 ∧ v_t = 0` for a classical vector field. -/
def IsVertical {q : ℕ} (v : PdeVectorField q) : Prop := v.vz = 0 ∧ v.vt = 0

end PdeVectorField

namespace Gen1VectorField

/-- Verticality predicate `v_z = 0 ∧ v_t = 0` for a first-order generalized vector field. -/
def IsVertical {q : ℕ} (v : Gen1VectorField q) : Prop := v.vz = 0 ∧ v.vt = 0

/-- Evolutionary characteristic `Q = v_x - v_z x_z - v_t x_t` of a generalized vector field. -/
def evolutionaryChar {q : ℕ} (v : Gen1VectorField q) (p : Jet1 q) : Fin q → ℝ :=
  v.vx p - v.vz p • p.xz - v.vt p • p.xt

/-- Evolutionary form `v_Q = Q^α ∂_{x^α}` of a first-order generalized vector field. -/
def evolutionaryForm {q : ℕ} (v : Gen1VectorField q) : Gen1VectorField q where
  vz := 0
  vt := 0
  vx := v.evolutionaryChar

/-- Evaluation formula for `Gen1VectorField.evolutionaryChar`. -/
@[simp, grind =] theorem evolutionaryChar_apply {q : ℕ} (v : Gen1VectorField q) (p : Jet1 q) :
    v.evolutionaryChar p = v.vx p - v.vz p • p.xz - v.vt p • p.xt := rfl

/-- Component `v_z` of `v.evolutionaryForm` vanishes identically. -/
@[simp, grind =] theorem evolutionaryForm_vz {q : ℕ} (v : Gen1VectorField q) :
    v.evolutionaryForm.vz = 0 := rfl

/-- Component `v_t` of `v.evolutionaryForm` vanishes identically. -/
@[simp, grind =] theorem evolutionaryForm_vt {q : ℕ} (v : Gen1VectorField q) :
    v.evolutionaryForm.vt = 0 := rfl

/-- Component `v_x` of `v.evolutionaryForm` equals `v.evolutionaryChar`. -/
@[simp, grind =] theorem evolutionaryForm_vx {q : ℕ} (v : Gen1VectorField q) :
    v.evolutionaryForm.vx = v.evolutionaryChar := rfl

/-- The evolutionary form `v_Q` is always vertical. -/
theorem isVertical_evolutionaryForm {q : ℕ} (v : Gen1VectorField q) :
    v.evolutionaryForm.IsVertical := ⟨rfl, rfl⟩

/-- For vertical vector fields, the evolutionary form coincides with the vector field itself. -/
theorem evolutionaryForm_eq_self_of_isVertical {q : ℕ} {v : Gen1VectorField q}
    (hv : v.IsVertical) : v.evolutionaryForm = v := by ext p α <;> simp [hv.1, hv.2]

end Gen1VectorField

/-- Evolutionary characteristic `Q = v_x - v_z x_z - v_t x_t` of a classical vector field. -/
def evolutionaryChar {q : ℕ} (v : PdeVectorField q) (p : Jet1 q) : Fin q → ℝ :=
  v.toGen1.evolutionaryChar p

/-- Evolutionary form `v_Q` of a classical vector field `v`. -/
def evolutionaryForm {q : ℕ} (v : PdeVectorField q) : Gen1VectorField q := v.toGen1.evolutionaryForm

/-- Evaluation formula for `evolutionaryChar` of a classical vector field. -/
@[simp, grind =] theorem evolutionaryChar_apply {q : ℕ} (v : PdeVectorField q) (p : Jet1 q) :
    evolutionaryChar v p =
      v.vx (jet1ToJet0 p) - v.vz (jet1ToJet0 p) • p.xz - v.vt (jet1ToJet0 p) • p.xt := rfl

/-- Component `v_z` of `evolutionaryForm v` vanishes identically. -/
@[simp, grind =] theorem evolutionaryForm_vz {q : ℕ} (v : PdeVectorField q) :
    (evolutionaryForm v).vz = 0 := rfl

/-- Component `v_t` of `evolutionaryForm v` vanishes identically. -/
@[simp, grind =] theorem evolutionaryForm_vt {q : ℕ} (v : PdeVectorField q) :
    (evolutionaryForm v).vt = 0 := rfl

/-- Component `v_x` of `evolutionaryForm v` equals `evolutionaryChar v`. -/
@[simp, grind =] theorem evolutionaryForm_vx {q : ℕ} (v : PdeVectorField q) :
    (evolutionaryForm v).vx = evolutionaryChar v := rfl

/-- For a vertical classical vector field, `evolutionaryForm v` coincides with `v.toGen1`. -/
theorem evolutionaryForm_eq_toGen1_of_isVertical {q : ℕ} {v : PdeVectorField q}
    (hv : v.IsVertical) : evolutionaryForm v = v.toGen1 :=
  Gen1VectorField.evolutionaryForm_eq_self_of_isVertical
    ⟨by funext p; simp [hv.1], by funext p; simp [hv.2]⟩

namespace PdeVectorField

/-- First-order `x_z`-prolongation coefficient `D_z v_x - (D_z v_z) x_z - (D_z v_t) x_t`. -/
noncomputable def prolong1Vxz {q : ℕ} (v : PdeVectorField q) (p : Jet1 q) : Fin q → ℝ :=
  totalDz1 v.vx p - totalDz1 v.vz p • p.xz - totalDz1 v.vt p • p.xt

/-- First-order `x_t`-prolongation coefficient `D_t v_x - (D_t v_z) x_z - (D_t v_t) x_t`. -/
noncomputable def prolong1Vxt {q : ℕ} (v : PdeVectorField q) (p : Jet1 q) : Fin q → ℝ :=
  totalDt1 v.vx p - totalDt1 v.vz p • p.xz - totalDt1 v.vt p • p.xt

/-- First prolongation tangent vector `j¹(v)` at `p : Jet1 q`. -/
noncomputable def prolong1Vec {q : ℕ} (v : PdeVectorField q) (p : Jet1 q) : Jet1 q :=
  (v.vz (jet1ToJet0 p), v.vt (jet1ToJet0 p), v.vx (jet1ToJet0 p),
    v.prolong1Vxz p, v.prolong1Vxt p)

end PdeVectorField

namespace Gen1VectorField

/-- First-order `x_z`-prolongation coefficient of `v : Gen1VectorField q` on `Jet2 q`. -/
noncomputable def prolong1Vxz {q : ℕ} (v : Gen1VectorField q) (p : Jet2 q) : Fin q → ℝ :=
  totalDz2 v.vx p - totalDz2 v.vz p • p.xz - totalDz2 v.vt p • p.xt

/-- First-order `x_t`-prolongation coefficient of `v : Gen1VectorField q` on `Jet2 q`. -/
noncomputable def prolong1Vxt {q : ℕ} (v : Gen1VectorField q) (p : Jet2 q) : Fin q → ℝ :=
  totalDt2 v.vx p - totalDt2 v.vz p • p.xz - totalDt2 v.vt p • p.xt

/-- First prolongation tangent vector `j¹(v)` of `v : Gen1VectorField q` evaluated on `Jet2 q`. -/
noncomputable def prolong1Vec {q : ℕ} (v : Gen1VectorField q) (p : Jet2 q) : Jet1 q :=
  (v.vz (jet2ToJet1 p), v.vt (jet2ToJet1 p), v.vx (jet2ToJet1 p),
    v.prolong1Vxz p, v.prolong1Vxt p)

/-- Simplification of `prolong1Vxz` when `v` is vertical. -/
@[simp] theorem prolong1Vxz_of_isVertical {q : ℕ} {v : Gen1VectorField q}
    (hv : v.IsVertical) (p : Jet2 q) : v.prolong1Vxz p = totalDz2 v.vx p := by
  simp [prolong1Vxz, hv.1, hv.2, totalDz2_def]

/-- Simplification of `prolong1Vxt` when `v` is vertical. -/
@[simp] theorem prolong1Vxt_of_isVertical {q : ℕ} {v : Gen1VectorField q}
    (hv : v.IsVertical) (p : Jet2 q) : v.prolong1Vxt p = totalDt2 v.vx p := by
  simp [prolong1Vxt, hv.1, hv.2, totalDt2_def]

/-- Explicit formula for the first prolongation `j¹(v_Q)` of an evolutionary vector field. -/
@[simp] theorem prolong1Vec_evolutionaryForm {q : ℕ} (v : Gen1VectorField q) (p : Jet2 q) :
    v.evolutionaryForm.prolong1Vec p = (0, 0, v.evolutionaryChar (jet2ToJet1 p),
      totalDz2 v.evolutionaryChar p, totalDt2 v.evolutionaryChar p) := by
  simp [prolong1Vec, v.isVertical_evolutionaryForm]

/-- Compatibility of first prolongations under `PdeVectorField.toGen1`. -/
theorem prolong1Vec_toGen1 {q : ℕ} (v : PdeVectorField q) (p : Jet2 q) :
    v.toGen1.prolong1Vec p = v.prolong1Vec (jet2ToJet1 p) := by
  simp only [prolong1Vec, PdeVectorField.prolong1Vec, PdeVectorField.prolong1Vxz,
    PdeVectorField.prolong1Vxt, prolong1Vxz, prolong1Vxt, PdeVectorField.toGen1, jet2ToJet1_apply]
  rw [totalDz2_comp_jet1ToJet0 v.vx p, totalDz2_comp_jet1ToJet0 v.vz p,
    totalDz2_comp_jet1ToJet0 v.vt p, totalDt2_comp_jet1ToJet0 v.vx p,
    totalDt2_comp_jet1ToJet0 v.vz p, totalDt2_comp_jet1ToJet0 v.vt p]; rfl

end Gen1VectorField

/-- Lie derivative `L_v c` of a 0-jet function along a classical vector field `v`. -/
noncomputable def lieDeriv0 {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : PdeVectorField q) (c : Jet0 q → E) (p : Jet0 q) : E :=
  fderiv ℝ c p (v.vz p, v.vt p, v.vx p)

/-- Lie derivative of a 0-jet function along a first-order generalized vector field `v`. -/
noncomputable def lieDeriv0Gen {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Gen1VectorField q) (c : Jet0 q → E) (p : Jet1 q) : E :=
  fderiv ℝ c (jet1ToJet0 p) (v.vz p, v.vt p, v.vx p)

/-- Lie derivative `L_Q c` of a dependent-variable function `c(x)` along an evolutionary field. -/
noncomputable def lieDerivX {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Jet1 q → Fin q → ℝ) (c : (Fin q → ℝ) → E) (p : Jet1 q) : E := fderiv ℝ c p.x (Q p)

/-- First-prolonged Lie derivative `L_{j¹(v)} Δ` for a classical vector field `v`. -/
noncomputable def lieDeriv1 {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : PdeVectorField q) (Δ : Jet1 q → E) (p : Jet1 q) : E := fderiv ℝ Δ p (v.prolong1Vec p)

/-- First-prolonged Lie derivative `L_{j¹(v)} Δ` for a first-order generalized vector field. -/
noncomputable def lieDeriv1Gen {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Gen1VectorField q) (Δ : Jet1 q → E) (p : Jet2 q) : E :=
  fderiv ℝ Δ (jet2ToJet1 p) (v.prolong1Vec p)

/-- Compatibility of `lieDeriv1Gen` and `lieDeriv1` under `PdeVectorField.toGen1`. -/
theorem lieDeriv1Gen_toGen1 {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : PdeVectorField q) (Δ : Jet1 q → E) (p : Jet2 q) :
    lieDeriv1Gen v.toGen1 Δ p = lieDeriv1 v Δ (jet2ToJet1 p) := by
  rw [lieDeriv1Gen, lieDeriv1, Gen1VectorField.prolong1Vec_toGen1]

private def jet0XCLM (q : ℕ) : Jet0 q →L[ℝ] (Fin q → ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)

/-- On functions `c(x)` of dependent variables alone, `L_{v_Q} c` agrees with `lieDerivX`. -/
theorem lieDeriv0Gen_evolutionaryForm_comp_x {q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Gen1VectorField q) (c : (Fin q → ℝ) → E) (p : Jet1 q) :
    lieDeriv0Gen v.evolutionaryForm (fun j ↦ c j.x) p = lieDerivX v.evolutionaryChar c p := by
  rw [lieDeriv0Gen, lieDerivX]
  by_cases hc : DifferentiableAt ℝ c p.x
  · have hcx : HasFDerivAt (fun j : Jet0 q ↦ c j.x)
        ((fderiv ℝ c p.x).comp (jet0XCLM q)) (jet1ToJet0 p) :=
      hc.hasFDerivAt.comp (jet1ToJet0 p) (jet0XCLM q).hasFDerivAt
    rw [hcx.fderiv]; simp [jet0XCLM]
  · rw [fderiv_zero_of_not_differentiableAt hc]
    by_cases hG : DifferentiableAt ℝ (fun j : Jet0 q ↦ c j.x) (jet1ToJet0 p)
    · exfalso; apply hc
      have hsec : c = (fun j : Jet0 q ↦ c j.x) ∘ fun u ↦ (p.z, p.t, u) := rfl
      rw [hsec]; exact hG.comp p.x ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).prodMk differentiableAt_id))
    · rw [fderiv_zero_of_not_differentiableAt hG]; simp

/-- Coordinate basis expansion of the first-prolonged Lie derivative `lieDeriv1Gen`. -/
theorem lieDeriv1Gen_eq_sum {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Gen1VectorField q) (Δ : Jet1 q → E) (p : Jet2 q) :
    lieDeriv1Gen v Δ p =
      v.vz (jet2ToJet1 p) • fderiv ℝ Δ (jet2ToJet1 p) (Jet1.basisZ q) +
      v.vt (jet2ToJet1 p) • fderiv ℝ Δ (jet2ToJet1 p) (Jet1.basisT q) +
      ∑ α : Fin q, v.vx (jet2ToJet1 p) α • fderiv ℝ Δ (jet2ToJet1 p) (Jet1.basisX α) +
      ∑ α : Fin q, v.prolong1Vxz p α • fderiv ℝ Δ (jet2ToJet1 p) (Jet1.basisXz α) +
      ∑ α : Fin q, v.prolong1Vxt p α • fderiv ℝ Δ (jet2ToJet1 p) (Jet1.basisXt α) := by
  rw [lieDeriv1Gen, Jet1.clm_apply_eq_sum]; rfl

private def jet1XzCLM (q : ℕ) : Jet1 q →L[ℝ] (Fin q → ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin q → ℝ) _).comp ((ContinuousLinearMap.snd ℝ (Fin q → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))

private def jet1XtCLM (q : ℕ) : Jet1 q →L[ℝ] (Fin q → ℝ) :=
  (ContinuousLinearMap.snd ℝ (Fin q → ℝ) _).comp ((ContinuousLinearMap.snd ℝ (Fin q → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))

/-- Tangent-vector identity `j¹(v) = j¹(v_Q) + v_z D_z + v_t D_t`. -/
theorem prolong1Vec_eq_evolutionary_add {q : ℕ} {v : Gen1VectorField q} {p : Jet2 q}
    (hvz : DifferentiableAt ℝ v.vz (jet2ToJet1 p))
    (hvt : DifferentiableAt ℝ v.vt (jet2ToJet1 p))
    (hvx : DifferentiableAt ℝ v.vx (jet2ToJet1 p)) :
    v.prolong1Vec p = v.evolutionaryForm.prolong1Vec p +
      v.vz (jet2ToJet1 p) • (1, 0, p.xz, p.xzz, p.xzt) +
      v.vt (jet2ToJet1 p) • (0, 1, p.xt, p.xzt, p.xtt) := by
  have hxz_c : HasFDerivAt (fun j : Jet1 q ↦ j.xz) (jet1XzCLM q) (jet2ToJet1 p) :=
    (jet1XzCLM q).hasFDerivAt
  have hxt_c : HasFDerivAt (fun j : Jet1 q ↦ j.xt) (jet1XtCLM q) (jet2ToJet1 p) :=
    (jet1XtCLM q).hasFDerivAt
  have hDz_xz : totalDz2 (fun j ↦ j.xz) p = p.xzz := by rw [totalDz2_def, hxz_c.fderiv]; rfl
  have hDz_xt : totalDz2 (fun j ↦ j.xt) p = p.xzt := by rw [totalDz2_def, hxt_c.fderiv]; rfl
  have hDt_xz : totalDt2 (fun j ↦ j.xz) p = p.xzt := by rw [totalDt2_def, hxz_c.fderiv]; rfl
  have hDt_xt : totalDt2 (fun j ↦ j.xt) p = p.xtt := by rw [totalDt2_def, hxt_c.fderiv]; rfl
  have hDzQ : totalDz2 v.evolutionaryChar p =
      v.prolong1Vxz p - v.vz (jet2ToJet1 p) • p.xzz - v.vt (jet2ToJet1 p) • p.xzt := by
    have h1 : totalDz2 (fun j ↦ (v.vx j - v.vz j • j.xz) - v.vt j • j.xt) p =
        totalDz2 (fun j ↦ v.vx j - v.vz j • j.xz) p - totalDz2 (fun j ↦ v.vt j • j.xt) p :=
      totalDz2_sub (hvx.sub (hvz.smul hxz_c.differentiableAt)) (hvt.smul hxt_c.differentiableAt)
    have h2 : totalDz2 (fun j ↦ v.vx j - v.vz j • j.xz) p =
        totalDz2 v.vx p - totalDz2 (fun j ↦ v.vz j • j.xz) p :=
      totalDz2_sub hvx (hvz.smul hxz_c.differentiableAt)
    change totalDz2 (fun j ↦ (v.vx j - v.vz j • j.xz) - v.vt j • j.xt) p = _
    rw [h1, h2, totalDz2_smul hvz hxz_c.differentiableAt, totalDz2_smul hvt hxt_c.differentiableAt,
      hDz_xz, hDz_xt]
    simp only [Gen1VectorField.prolong1Vxz, jet2ToJet1_apply]; abel
  have hDtQ : totalDt2 v.evolutionaryChar p =
      v.prolong1Vxt p - v.vz (jet2ToJet1 p) • p.xzt - v.vt (jet2ToJet1 p) • p.xtt := by
    have h1 : totalDt2 (fun j ↦ (v.vx j - v.vz j • j.xz) - v.vt j • j.xt) p =
        totalDt2 (fun j ↦ v.vx j - v.vz j • j.xz) p - totalDt2 (fun j ↦ v.vt j • j.xt) p :=
      totalDt2_sub (hvx.sub (hvz.smul hxz_c.differentiableAt)) (hvt.smul hxt_c.differentiableAt)
    have h2 : totalDt2 (fun j ↦ v.vx j - v.vz j • j.xz) p =
        totalDt2 v.vx p - totalDt2 (fun j ↦ v.vz j • j.xz) p :=
      totalDt2_sub hvx (hvz.smul hxz_c.differentiableAt)
    change totalDt2 (fun j ↦ (v.vx j - v.vz j • j.xz) - v.vt j • j.xt) p = _
    rw [h1, h2, totalDt2_smul hvz hxz_c.differentiableAt, totalDt2_smul hvt hxt_c.differentiableAt,
      hDt_xz, hDt_xt]
    simp only [Gen1VectorField.prolong1Vxt, jet2ToJet1_apply]; abel
  rw [Gen1VectorField.prolong1Vec_evolutionaryForm]
  ext <;> simp [Gen1VectorField.prolong1Vec, hDzQ, hDtQ, jet2ToJet1_xz, jet2ToJet1_xt] <;> abel

/-- Prolonged Lie derivative decomposes into evolutionary form plus total derivatives (order 1). -/
theorem lieDeriv1Gen_eq_lieDeriv1_ev_add {q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Gen1VectorField q} (Δ : Jet1 q → E) {p : Jet2 q}
    (hvz : DifferentiableAt ℝ v.vz (jet2ToJet1 p))
    (hvt : DifferentiableAt ℝ v.vt (jet2ToJet1 p))
    (hvx : DifferentiableAt ℝ v.vx (jet2ToJet1 p)) :
    lieDeriv1Gen v Δ p = lieDeriv1Gen v.evolutionaryForm Δ p +
      v.vz (jet2ToJet1 p) • totalDz2 Δ p + v.vt (jet2ToJet1 p) • totalDt2 Δ p := by
  rw [lieDeriv1Gen, prolong1Vec_eq_evolutionary_add hvz hvt hvx]; simp only [map_add, map_smul]; rfl

/-- Decomposition of prolonged Lie derivative into evolutionary form plus total derivatives. -/
theorem lieDeriv1_eq_lieDeriv1_ev_add {q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : PdeVectorField q} (Δ : Jet1 q → E) {p : Jet2 q}
    (hvz : DifferentiableAt ℝ v.vz (jet2ToJet0 p))
    (hvt : DifferentiableAt ℝ v.vt (jet2ToJet0 p))
    (hvx : DifferentiableAt ℝ v.vx (jet2ToJet0 p)) :
    lieDeriv1 v Δ (jet2ToJet1 p) = lieDeriv1Gen (evolutionaryForm v) Δ p +
      v.vz (jet2ToJet0 p) • totalDz2 Δ p + v.vt (jet2ToJet0 p) • totalDt2 Δ p := by
  have hd : DifferentiableAt ℝ (jet1ToJet0 (q := q)) (jet2ToJet1 p) :=
    (hasFDerivAt_jet1ToJet0 (jet2ToJet1 p)).differentiableAt
  rw [← lieDeriv1Gen_toGen1 v Δ p]
  exact lieDeriv1Gen_eq_lieDeriv1_ev_add Δ (hvz.comp (jet2ToJet1 p) hd)
    (hvt.comp (jet2ToJet1 p) hd) (hvx.comp (jet2ToJet1 p) hd)

/-! ### 2. Flow Variation Identities and Derivative Extension -/

private lemma hasDerivAt_eps_of_graph_flow {q : ℕ}
    {γ : ℝ → ℝ × ℝ → Fin q → ℝ} {Z T : ℝ → ℝ} {X : ℝ → Fin q → ℝ}
    {z₀ t₀ vz₀ vt₀ : ℝ} {vx₀ : Fin q → ℝ}
    (hγ : ContDiffAt ℝ 1 (Function.uncurry γ) (0, (z₀, t₀)))
    (hZ0 : Z 0 = z₀) (hT0 : T 0 = t₀)
    (hZ : HasDerivAt Z vz₀ 0) (hT : HasDerivAt T vt₀ 0) (hX : HasDerivAt X vx₀ 0)
    (hgraph : ∀ᶠ ε in 𝓝 0, γ ε (Z ε, T ε) = X ε) :
    HasDerivAt (fun ε ↦ γ ε (z₀, t₀))
      (vx₀ - vz₀ • partialFst (γ 0) (z₀, t₀) - vt₀ • partialSnd (γ 0) (z₀, t₀)) 0 := by
  set L := fderiv ℝ (Function.uncurry γ) (0, (z₀, t₀))
  have hL := (hγ.differentiableAt one_ne_zero).hasFDerivAt
  have hε : HasDerivAt (fun ε ↦ γ ε (z₀, t₀)) (L (1, (0, 0))) 0 := by
    have hp : HasDerivAt (fun ε : ℝ ↦ (ε, (z₀, t₀))) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (z₀, t₀))
    simpa [Function.comp_def] using hL.comp_hasDerivAt 0 hp
  have hz : partialFst (γ 0) (z₀, t₀) = L (0, (1, 0)) := by
    have hp : HasDerivAt (fun z : ℝ ↦ ((0 : ℝ), (z, t₀))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) z₀ :=
      (hasDerivAt_const z₀ (0 : ℝ)).prodMk ((hasDerivAt_id z₀).prodMk (hasDerivAt_const z₀ t₀))
    rw [partialFst_def]; simpa [Function.comp_def] using (hL.comp_hasDerivAt z₀ hp).deriv
  have ht : partialSnd (γ 0) (z₀, t₀) = L (0, (0, 1)) := by
    have hp : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ), (z₀, t))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) t₀ :=
      (hasDerivAt_const t₀ (0 : ℝ)).prodMk ((hasDerivAt_const t₀ z₀).prodMk (hasDerivAt_id t₀))
    rw [partialSnd_def]; simpa [Function.comp_def] using (hL.comp_hasDerivAt t₀ hp).deriv
  have hcomp : HasDerivAt (fun ε ↦ γ ε (Z ε, T ε)) (L (1, (vz₀, vt₀))) 0 := by
    have hp : HasDerivAt (fun ε ↦ (ε, (Z ε, T ε))) (1, (vz₀, vt₀)) 0 :=
      (hasDerivAt_id 0).prodMk (hZ.prodMk hT)
    have hL' : HasFDerivAt (Function.uncurry γ) L (0, (Z 0, T 0)) := by rwa [hZ0, hT0]
    simpa [Function.comp_def] using hL'.comp_hasDerivAt 0 hp
  have heq : L (1, (vz₀, vt₀)) = vx₀ := hcomp.unique (hX.congr_of_eventuallyEq hgraph)
  have hvec : ((1 : ℝ), (vz₀, vt₀)) = ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
      vz₀ • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) + vt₀ • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
    ext <;> simp
  rw [hvec, map_add, map_add, map_smul, map_smul, ← hz, ← ht] at heq
  have hQ : L (1, (0, 0)) =
      vx₀ - vz₀ • partialFst (γ 0) (z₀, t₀) - vt₀ • partialSnd (γ 0) (z₀, t₀) := by
    rw [← heq]; abel
  rwa [← hQ]

/-- At a transformed solution graph `γ_ε(Z(ε), T(ε)) = X(ε)`, the fixed-coordinate variation
`∂_ε|_{ε=0} γ_ε(z₀, t₀)` equals the evolutionary characteristic `evolutionaryChar v` at `j¹(γ₀)`. -/
theorem deriv_eps_graph_eq_evolutionaryChar {q : ℕ} {v : PdeVectorField q}
    {γ : ℝ → ℝ × ℝ → Fin q → ℝ} {Z T : ℝ → ℝ} {X : ℝ → Fin q → ℝ} {z₀ t₀ : ℝ}
    (hγ : ContDiffAt ℝ 1 (Function.uncurry γ) (0, (z₀, t₀)))
    (hZ0 : Z 0 = z₀) (hT0 : T 0 = t₀)
    (hZ : HasDerivAt Z (v.vz (jet0Lift (γ 0) (z₀, t₀))) 0)
    (hT : HasDerivAt T (v.vt (jet0Lift (γ 0) (z₀, t₀))) 0)
    (hX : HasDerivAt X (v.vx (jet0Lift (γ 0) (z₀, t₀))) 0)
    (hgraph : ∀ᶠ ε in 𝓝 0, γ ε (Z ε, T ε) = X ε) :
    HasDerivAt (fun ε ↦ γ ε (z₀, t₀)) (evolutionaryChar v (jet1Lift (γ 0) (z₀, t₀))) 0 :=
  hasDerivAt_eps_of_graph_flow hγ hZ0 hT0 hZ hT hX hgraph

/-- Flow variation `∂_ε|_{ε=0} (c ∘ γ_ε(z, t)) = L_{v_Q} c ∘ j¹(γ)(z, t)` on base space. -/
theorem hasDerivAt_comp_evolutionary_base {q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : PdeVectorField q} {γ : ℝ → ℝ × ℝ → Fin q → ℝ} {Z T : ℝ → ℝ}
    {X : ℝ → Fin q → ℝ} {z₀ t₀ : ℝ} {c : (Fin q → ℝ) → E}
    (hγ : ContDiffAt ℝ 1 (Function.uncurry γ) (0, (z₀, t₀)))
    (hZ0 : Z 0 = z₀) (hT0 : T 0 = t₀)
    (hZ : HasDerivAt Z (v.vz (jet0Lift (γ 0) (z₀, t₀))) 0)
    (hT : HasDerivAt T (v.vt (jet0Lift (γ 0) (z₀, t₀))) 0)
    (hX : HasDerivAt X (v.vx (jet0Lift (γ 0) (z₀, t₀))) 0)
    (hgraph : ∀ᶠ ε in 𝓝 0, γ ε (Z ε, T ε) = X ε)
    (hc : DifferentiableAt ℝ c (γ 0 (z₀, t₀))) :
    HasDerivAt (fun ε ↦ c (γ ε (z₀, t₀)))
      (lieDeriv0Gen (evolutionaryForm v) (fun j ↦ c j.x) (jet1Lift (γ 0) (z₀, t₀))) 0 := by
  have hd := hc.hasFDerivAt.comp_hasDerivAt 0
    (deriv_eps_graph_eq_evolutionaryChar hγ hZ0 hT0 hZ hT hX hgraph)
  have heq : fderiv ℝ c (γ 0 (z₀, t₀)) (evolutionaryChar v (jet1Lift (γ 0) (z₀, t₀))) =
      lieDeriv0Gen (evolutionaryForm v) (fun j ↦ c j.x) (jet1Lift (γ 0) (z₀, t₀)) := by
    rw [evolutionaryForm, lieDeriv0Gen_evolutionaryForm_comp_x, lieDerivX]; rfl
  rw [← heq]; simpa [Function.comp_def] using hd

private lemma contDiffOn_partialFst_parametric {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {W : Set (ℝ × (ℝ × ℝ))}
    (hW : IsOpen W) {G : ℝ × (ℝ × ℝ) → E} (hG : ContDiffOn ℝ (n + 1) G W) :
    ContDiffOn ℝ n (fun q : ℝ × (ℝ × ℝ) ↦ partialFst (fun p ↦ G (q.1, p)) q.2) W := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  refine ((hG.fderiv_of_isOpen hW le_rfl).clm_apply
    (contDiffOn_const : ContDiffOn ℝ n (fun _ ↦ ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))) W)).congr
    fun q hq ↦ ?_
  have hd := ((hG.contDiffAt (hW.mem_nhds hq)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one h1))).hasFDerivAt
  have hp : HasDerivAt (fun z : ℝ ↦ (q.1, (z, q.2.2))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) q.2.1 :=
    (hasDerivAt_const q.2.1 q.1).prodMk ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const _ _))
  rw [partialFst_def]; simpa [Function.comp_def] using (hd.comp_hasDerivAt q.2.1 hp).deriv

private lemma contDiffOn_partialSnd_parametric {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {W : Set (ℝ × (ℝ × ℝ))}
    (hW : IsOpen W) {G : ℝ × (ℝ × ℝ) → E} (hG : ContDiffOn ℝ (n + 1) G W) :
    ContDiffOn ℝ n (fun q : ℝ × (ℝ × ℝ) ↦ partialSnd (fun p ↦ G (q.1, p)) q.2) W := by
  let swapMap : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q ↦ (q.1, (q.2.2, q.2.1))
  have hsw : ContDiff ℝ ⊤ swapMap := contDiff_fst.prodMk
    ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  exact (contDiffOn_partialFst_parametric (hW.preimage hsw.continuous)
    (hG.comp (hsw.contDiffOn.of_le le_top) fun _ hx ↦ hx)).comp
    (hsw.contDiffOn.of_le le_top) fun q hq ↦ by simpa [swapMap] using hq

private lemma hasDerivAt_eps_partialFst_parametric {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    {G : ℝ × (ℝ × ℝ) → E} (hG : ContDiffOn ℝ 2 G W) {ε₀ : ℝ} {p₀ : ℝ × ℝ} (hp₀ : (ε₀, p₀) ∈ W) :
    HasDerivAt (fun ε ↦ partialFst (fun p ↦ G (ε, p)) p₀)
      (partialFst (fun p ↦ deriv (fun ε ↦ G (ε, p)) ε₀) p₀) ε₀ := by
  have hsymm := (hG.contDiffAt (hW.mem_nhds hp₀)).isSymmSndFDerivAt (by simp)
  have hdf : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (ε₀, p₀)) (ε₀, p₀) :=
    (((hG.fderiv_of_isOpen hW (by norm_num)).contDiffAt
      (hW.mem_nhds hp₀)).differentiableAt one_ne_zero).hasFDerivAt
  have hFst : ∀ᶠ q in 𝓝 (ε₀, p₀),
      partialFst (fun p ↦ G (q.1, p)) q.2 = fderiv ℝ G q (0, (1, 0)) := by
    filter_upwards [hW.mem_nhds hp₀] with q hq
    have hd := ((hG.contDiffAt (hW.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
    have hp : HasDerivAt (fun z : ℝ ↦ (q.1, (z, q.2.2))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) q.2.1 :=
      (hasDerivAt_const q.2.1 q.1).prodMk ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const _ _))
    rw [partialFst_def]; simpa [Function.comp_def] using (hd.comp_hasDerivAt q.2.1 hp).deriv
  have hEps : ∀ᶠ q in 𝓝 (ε₀, p₀),
      deriv (fun ε ↦ G (ε, q.2)) q.1 = fderiv ℝ G q (1, (0, 0)) := by
    filter_upwards [hW.mem_nhds hp₀] with q hq
    have hd := ((hG.contDiffAt (hW.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
    have hp : HasDerivAt (fun s : ℝ ↦ (s, q.2)) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const _ _)
    simpa [Function.comp_def] using (hd.comp_hasDerivAt q.1 hp).deriv
  have hL1 : HasDerivAt (fun ε ↦ fderiv ℝ G (ε, p₀) (0, (1, 0)))
      (fderiv ℝ (fderiv ℝ G) (ε₀, p₀) (1, (0, 0)) (0, (1, 0))) ε₀ := by
    have h1 := hdf.clm_apply (hasFDerivAt_const ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) (ε₀, p₀))
    have hp : HasDerivAt (fun s : ℝ ↦ (s, p₀)) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ε₀ :=
      (hasDerivAt_id ε₀).prodMk (hasDerivAt_const _ _)
    simpa [Function.comp_def] using h1.comp_hasDerivAt ε₀ hp
  have hL2 : HasDerivAt (fun z ↦ fderiv ℝ G (ε₀, (z, p₀.2)) (1, (0, 0)))
      (fderiv ℝ (fderiv ℝ G) (ε₀, p₀) (0, (1, 0)) (1, (0, 0))) p₀.1 := by
    have h1 := hdf.clm_apply (hasFDerivAt_const ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) (ε₀, p₀))
    have hp : HasDerivAt (fun z : ℝ ↦ (ε₀, (z, p₀.2))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) p₀.1 :=
      (hasDerivAt_const p₀.1 ε₀).prodMk ((hasDerivAt_id p₀.1).prodMk (hasDerivAt_const _ _))
    simpa [Function.comp_def] using h1.comp_hasDerivAt p₀.1 hp
  have hEq2 : (fun z ↦ deriv (fun ε ↦ G (ε, (z, p₀.2))) ε₀) =ᶠ[𝓝 p₀.1]
      fun z ↦ fderiv ℝ G (ε₀, (z, p₀.2)) (1, (0, 0)) :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually hEps
  have hder_eq : partialFst (fun p ↦ deriv (fun ε ↦ G (ε, p)) ε₀) p₀ =
      fderiv ℝ (fderiv ℝ G) (ε₀, p₀) (0, (1, 0)) (1, (0, 0)) := by
    rw [partialFst_def, hEq2.deriv_eq]; exact hL2.deriv
  rw [hder_eq, hsymm.eq (0, (1, 0)) (1, (0, 0))]
  exact hL1.congr_of_eventuallyEq ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hFst)

private lemma hasDerivAt_eps_partialSnd_parametric {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    {G : ℝ × (ℝ × ℝ) → E} (hG : ContDiffOn ℝ 2 G W) {ε₀ : ℝ} {p₀ : ℝ × ℝ} (hp₀ : (ε₀, p₀) ∈ W) :
    HasDerivAt (fun ε ↦ partialSnd (fun p ↦ G (ε, p)) p₀)
      (partialSnd (fun p ↦ deriv (fun ε ↦ G (ε, p)) ε₀) p₀) ε₀ := by
  let swapMap : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q ↦ (q.1, (q.2.2, q.2.1))
  have hsw : ContDiff ℝ ⊤ swapMap := contDiff_fst.prodMk
    ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  exact hasDerivAt_eps_partialFst_parametric (hW.preimage hsw.continuous)
    (hG.comp (hsw.contDiffOn.of_le le_top) fun _ hx ↦ hx) (p₀ := (p₀.2, p₀.1))
    (by simpa [swapMap] using hp₀)

/-- Variation of the 1-jet `j¹(γ_ε)` along an evolutionary flow `v_Q` equals `j¹(v_Q)`. -/
theorem hasDerivAt_jet1Lift_of_evolutionary {q : ℕ} {v : Gen1VectorField q}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ → ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 2 (Function.uncurry γ) W)
    {p₀ : ℝ × ℝ} (hp₀W : (0, p₀) ∈ W) (hp₀U : p₀ ∈ U) (hγ₀ : ContDiffOn ℝ 2 (γ 0) U)
    (hflow : ∀ p ∈ U,
      HasDerivAt (fun ε ↦ γ ε p) (v.evolutionaryChar (jet1Lift (γ 0) p)) 0)
    (hQ : DifferentiableAt ℝ v.evolutionaryChar (jet1Lift (γ 0) p₀)) :
    HasDerivAt (fun ε ↦ jet1Lift (γ ε) p₀)
      (v.evolutionaryForm.prolong1Vec (jet2Lift (γ 0) p₀)) 0 := by
  have hEq : (fun p ↦ deriv (fun ε ↦ Function.uncurry γ (ε, p)) 0) =ᶠ[𝓝 p₀]
      fun p ↦ v.evolutionaryChar (jet1Lift (γ 0) p) := by
    filter_upwards [hU.mem_nhds hp₀U] with p hp; exact (hflow p hp).deriv
  have h1 : HasDerivAt (fun ε ↦ partialFst (γ ε) p₀)
      (totalDz2 v.evolutionaryChar (jet2Lift (γ 0) p₀)) 0 := by
    have hb : partialFst (fun p ↦ deriv (fun ε ↦ Function.uncurry γ (ε, p)) 0) p₀ =
        totalDz2 v.evolutionaryChar (jet2Lift (γ 0) p₀) := by
      have htf : Tendsto (fun x : ℝ ↦ (x, p₀.2)) (𝓝 p₀.1) (𝓝 p₀) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      rw [partialFst_congr_of_eventuallyEq
        (F := fun p ↦ deriv (fun ε ↦ Function.uncurry γ (ε, p)) 0)
        (G := fun p ↦ v.evolutionaryChar (jet1Lift (γ 0) p)) (htf.eventually hEq)]
      exact partialFst_comp_jet1Lift hU hγ₀ hp₀U hQ
    dsimp only [Function.uncurry] at hb
    simpa [hb] using hasDerivAt_eps_partialFst_parametric hW hγ hp₀W
  have h2 : HasDerivAt (fun ε ↦ partialSnd (γ ε) p₀)
      (totalDt2 v.evolutionaryChar (jet2Lift (γ 0) p₀)) 0 := by
    have hb : partialSnd (fun p ↦ deriv (fun ε ↦ Function.uncurry γ (ε, p)) 0) p₀ =
        totalDt2 v.evolutionaryChar (jet2Lift (γ 0) p₀) := by
      have hts : Tendsto (fun y : ℝ ↦ (p₀.1, y)) (𝓝 p₀.2) (𝓝 p₀) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      rw [partialSnd_congr_of_eventuallyEq
        (F := fun p ↦ deriv (fun ε ↦ Function.uncurry γ (ε, p)) 0)
        (G := fun p ↦ v.evolutionaryChar (jet1Lift (γ 0) p)) (hts.eventually hEq)]
      exact partialSnd_comp_jet1Lift hU hγ₀ hp₀U hQ
    dsimp only [Function.uncurry] at hb
    simpa [hb] using hasDerivAt_eps_partialSnd_parametric hW hγ hp₀W
  rw [Gen1VectorField.prolong1Vec_evolutionaryForm]
  exact (hasDerivAt_const 0 p₀.1).prodMk ((hasDerivAt_const 0 p₀.2).prodMk
    ((hflow p₀ hp₀U).prodMk (h1.prodMk h2)))

/-- Flow variation of a 1-jet observable along an evolutionary flow equals `L_{j¹(v_Q)} c`. -/
theorem hasDerivAt_comp_jet1_evolutionary {q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Gen1VectorField q} {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ → ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ 2 (Function.uncurry γ) W)
    {p₀ : ℝ × ℝ} (hp₀W : (0, p₀) ∈ W) (hp₀U : p₀ ∈ U) (hγ₀ : ContDiffOn ℝ 2 (γ 0) U)
    (hflow : ∀ p ∈ U,
      HasDerivAt (fun ε ↦ γ ε p) (v.evolutionaryChar (jet1Lift (γ 0) p)) 0)
    (hQ : DifferentiableAt ℝ v.evolutionaryChar (jet1Lift (γ 0) p₀))
    {c : Jet1 q → E} (hc : DifferentiableAt ℝ c (jet1Lift (γ 0) p₀)) :
    HasDerivAt (fun ε ↦ c (jet1Lift (γ ε) p₀))
      (lieDeriv1Gen v.evolutionaryForm c (jet2Lift (γ 0) p₀)) 0 := by
  rw [lieDeriv1Gen, jet2ToJet1_jet2Lift]
  simpa [Function.comp_def] using hc.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_jet1Lift_of_evolutionary hW hU hγ hp₀W hp₀U hγ₀ hflow hQ)

/-! ### 3. Arbitrary-Order Generalized Vector Fields and Prolongation -/

/-- Order-`r` generalized vector field `v_z ∂_z + v_t ∂_t + v_x^α ∂_{x^α}` on `JetR q r`. -/
@[ext] structure GenVectorField (q r : ℕ) where
  /-- Component in the `z`-direction depending on derivatives up to order `r`. -/
  vz : JetR q r → ℝ
  /-- Component in the `t`-direction depending on derivatives up to order `r`. -/
  vt : JetR q r → ℝ
  /-- Components in the `x^α`-directions depending on derivatives up to order `r`. -/
  vx : JetR q r → Fin q → ℝ

namespace GenVectorField

/-- Embed a classical vector field `PdeVectorField q` into `GenVectorField q r`. -/
def ofPoint {q : ℕ} (v : PdeVectorField q) (r : ℕ) : GenVectorField q r where
  vz := fun p ↦ v.vz (p.1, p.2.1, p.2.2 (JetIdx.zero r))
  vt := fun p ↦ v.vt (p.1, p.2.1, p.2.2 (JetIdx.zero r))
  vx := fun p ↦ v.vx (p.1, p.2.1, p.2.2 (JetIdx.zero r))

/-- Pull back a generalized vector field from order `r` to a higher jet order `s` (`r ≤ s`). -/
def liftOrder {q r s : ℕ} (h : r ≤ s) (v : GenVectorField q r) : GenVectorField q s where
  vz := fun p ↦ v.vz (jetRTo h p)
  vt := fun p ↦ v.vt (jetRTo h p)
  vx := fun p ↦ v.vx (jetRTo h p)

/-- Verticality predicate `v_z = 0 ∧ v_t = 0` for an arbitrary-order generalized vector field. -/
def IsVertical {q r : ℕ} (v : GenVectorField q r) : Prop := v.vz = 0 ∧ v.vt = 0

/-- Evolutionary characteristic `Q = v_x - v_z x_z - v_t x_t` on `JetR q (max r 1)`. -/
def evolutionaryChar {q r : ℕ} (v : GenVectorField q r) (p : JetR q (max r 1)) : Fin q → ℝ :=
  v.vx (jetRTo (le_max_left r 1) p) -
    v.vz (jetRTo (le_max_left r 1) p) • p.2.2 (JetIdx.dz (le_max_right r 1)) -
    v.vt (jetRTo (le_max_left r 1) p) • p.2.2 (JetIdx.dt (le_max_right r 1))

/-- Evolutionary form `v_Q` of an order-`r` generalized vector field on `JetR q (max r 1)`. -/
def evolutionaryForm {q r : ℕ} (v : GenVectorField q r) : GenVectorField q (max r 1) where
  vz := 0
  vt := 0
  vx := v.evolutionaryChar

/-- For a vertical generalized vector field, `evolutionaryForm` equals `liftOrder`. -/
theorem evolutionaryForm_eq_liftOrder_of_isVertical {q r : ℕ} {v : GenVectorField q r}
    (hv : v.IsVertical) : v.evolutionaryForm = v.liftOrder (le_max_left r 1) := by
  ext p <;> simp [evolutionaryForm, evolutionaryChar, liftOrder, hv.1, hv.2]

/-- Multi-index `(i, j)` prolongation coefficient `D_z^i D_t^j Q` of the evolutionary form. -/
noncomputable def prolongEvRCoeff {q r : ℕ} (v : GenVectorField q r) (s : ℕ)
    (k : JetIdx s) (p : JetR q (max r 1 + s)) : Fin q → ℝ :=
  iterTotalDz k.1.1 (iterTotalDt k.1.2 v.evolutionaryChar) (jetRTo (by have := k.2; omega) p)

/-- Multi-index `(i, j)` prolongation coefficient of `j^s(v)` on `JetR q (max r 1 + s)`. -/
noncomputable def prolongRCoeff {q r : ℕ} (v : GenVectorField q r) (s : ℕ)
    (k : JetIdx s) (p : JetR q (max r 1 + s)) : Fin q → ℝ :=
  v.prolongEvRCoeff s k p +
    v.vz (jetRTo (by omega) p) • p.2.2 ⟨(Fin.castLE (by omega) k.1.1.succ,
      Fin.castLE (by omega) k.1.2.castSucc), by simp; have := k.2; omega⟩ +
    v.vt (jetRTo (by omega) p) • p.2.2 ⟨(Fin.castLE (by omega) k.1.1.castSucc,
      Fin.castLE (by omega) k.1.2.succ), by simp; have := k.2; omega⟩

/-- Order-`s` prolonged tangent vector `j^s(v)` valued in `JetR q s`. -/
noncomputable def prolongRVec {q r : ℕ} (v : GenVectorField q r) (s : ℕ)
    (p : JetR q (max r 1 + s)) : JetR q s :=
  (v.vz (jetRTo (by omega) p), v.vt (jetRTo (by omega) p), fun k ↦ v.prolongRCoeff s k p)

/-- Order-`s` prolonged tangent vector `j^s(v_Q)` of the evolutionary form. -/
noncomputable def prolongEvRVec {q r : ℕ} (v : GenVectorField q r) (s : ℕ)
    (p : JetR q (max r 1 + s)) : JetR q s := (0, 0, fun k ↦ v.prolongEvRCoeff s k p)

/-- At index `(0, 0)`, the prolonged coefficient `prolongRCoeff` recovers `v.vx`. -/
@[simp] theorem prolongRCoeff_zero_zero {q r : ℕ} (v : GenVectorField q r) (s : ℕ)
    (p : JetR q (max r 1 + s)) :
    v.prolongRCoeff s (JetIdx.zero s) p = v.vx (jetRTo (by omega) p) := by
  have hr1 : 1 ≤ max r 1 := le_max_right r 1
  have h0 : v.prolongEvRCoeff s (JetIdx.zero s) p = v.evolutionaryChar (jetRTo (by omega) p) := rfl
  simp only [prolongRCoeff, h0, evolutionaryChar, jetRTo_def]
  have h1 : p.2.2 (JetIdx.castLE (by omega) (JetIdx.dz hr1)) = p.2.2 ⟨(Fin.castLE (by omega)
      (JetIdx.zero s).1.1.succ, Fin.castLE (by omega) (JetIdx.zero s).1.2.castSucc),
      by simp [JetIdx.zero_def]; omega⟩ := congrArg p.2.2 (Subtype.ext (Prod.ext rfl rfl))
  have h2 : p.2.2 (JetIdx.castLE (by omega) (JetIdx.dt hr1)) = p.2.2 ⟨(Fin.castLE (by omega)
      (JetIdx.zero s).1.1.castSucc, Fin.castLE (by omega) (JetIdx.zero s).1.2.succ),
      by simp [JetIdx.zero_def]; omega⟩ := congrArg p.2.2 (Subtype.ext (Prod.ext rfl rfl))
  rw [h1, h2, show (fun k ↦ p.2.2 (JetIdx.castLE (by omega) (JetIdx.castLE (le_max_left r 1) k))) =
    fun k ↦ p.2.2 (JetIdx.castLE (by omega) k) by funext k; congr 1]; abel

end GenVectorField

/-- Order-`s` prolonged Lie derivative `L_{j^s(v)} Δ` for `v : GenVectorField q r`. -/
noncomputable def lieDerivR {q r s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : GenVectorField q r) (Δ : JetR q s → E) (p : JetR q (max r 1 + s)) : E :=
  fderiv ℝ Δ (jetRTo (by omega) p) (v.prolongRVec s p)

/-- Order-`s` prolonged Lie derivative `L_{j^s(v_Q)} Δ` along the evolutionary form. -/
noncomputable def lieDerivEvR {q r s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : GenVectorField q r) (Δ : JetR q s → E) (p : JetR q (max r 1 + s)) : E :=
  fderiv ℝ Δ (jetRTo (by omega) p) (v.prolongEvRVec s p)

/-- Arbitrary-order decomposition of prolonged Lie derivative into evolutionary form and totals. -/
theorem lieDerivR_eq_lieDerivEvR_add {q r s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : GenVectorField q r) (Δ : JetR q s → E) (p : JetR q (max r 1 + s)) :
    lieDerivR v Δ p = lieDerivEvR v Δ p +
      v.vz (jetRTo (by omega) p) • totalDzR Δ (jetRTo (by omega) p) +
      v.vt (jetRTo (by omega) p) • totalDtR Δ (jetRTo (by omega) p) := by
  have hvec : v.prolongRVec s p = v.prolongEvRVec s p +
      v.vz (jetRTo (by omega) p) • totalTangentZ (jetRTo (by omega) p) +
      v.vt (jetRTo (by omega) p) • totalTangentT (jetRTo (by omega) p) := by
    ext k α
    · simp [GenVectorField.prolongRVec, GenVectorField.prolongEvRVec,
        totalTangentZ_def, totalTangentT_def]
    · simp [GenVectorField.prolongRVec, GenVectorField.prolongEvRVec,
        totalTangentZ_def, totalTangentT_def]
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        GenVectorField.prolongRVec, GenVectorField.prolongEvRVec, GenVectorField.prolongRCoeff,
        totalTangentZ_def, totalTangentT_def, jetRTo_def]
      rw [show p.2.2 ⟨(Fin.castLE (by omega) k.1.1.succ, Fin.castLE (by omega) k.1.2.castSucc),
          by simp; have := k.2; omega⟩ = p.2.2 (JetIdx.castLE (by omega) (JetIdx.shiftZ k)) from
            congrArg p.2.2 (Subtype.ext (Prod.ext rfl rfl)),
        show p.2.2 ⟨(Fin.castLE (by omega) k.1.1.castSucc, Fin.castLE (by omega) k.1.2.succ),
          by simp; have := k.2; omega⟩ = p.2.2 (JetIdx.castLE (by omega) (JetIdx.shiftT k)) from
            congrArg p.2.2 (Subtype.ext (Prod.ext rfl rfl))]
  rw [lieDerivR, hvec, map_add, map_add, map_smul, map_smul]; rfl

/-- At a transformed graph flow for a generalized vector field `v` of order `r`, the fixed-point
variation `∂_ε|_{ε=0} γ_ε(z₀, t₀)` equals `v.evolutionaryChar` evaluated on `j^{max r 1}(γ₀)`. -/
theorem deriv_eps_graph_eq_genEvolutionaryChar {q r : ℕ} {v : GenVectorField q r}
    {γ : ℝ → ℝ × ℝ → Fin q → ℝ} {Z T : ℝ → ℝ} {X : ℝ → Fin q → ℝ} {z₀ t₀ : ℝ}
    (hγ : ContDiffAt ℝ 1 (Function.uncurry γ) (0, (z₀, t₀)))
    (hZ0 : Z 0 = z₀) (hT0 : T 0 = t₀)
    (hZ : HasDerivAt Z (v.vz (jetRLift r (γ 0) (z₀, t₀))) 0)
    (hT : HasDerivAt T (v.vt (jetRLift r (γ 0) (z₀, t₀))) 0)
    (hX : HasDerivAt X (v.vx (jetRLift r (γ 0) (z₀, t₀))) 0)
    (hgraph : ∀ᶠ ε in 𝓝 0, γ ε (Z ε, T ε) = X ε) :
    HasDerivAt (fun ε ↦ γ ε (z₀, t₀))
      (v.evolutionaryChar (jetRLift (max r 1) (γ 0) (z₀, t₀))) 0 := by
  have hd := hasDerivAt_eps_of_graph_flow hγ hZ0 hT0 hZ hT hX hgraph
  simpa [GenVectorField.evolutionaryChar, jetRTo_jetRLift,
    jetRLift_dz (le_max_right r 1), jetRLift_dt (le_max_right r 1)] using hd

private lemma hasDerivAt_eps_iterPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    ∀ (j i : ℕ) {G : ℝ × (ℝ × ℝ) → E},
      ContDiffOn ℝ (↑(i + j + 1) : WithTop ℕ∞) G W →
      ∀ {p₀ : ℝ × ℝ}, (0, p₀) ∈ W → p₀ ∈ U → {F₀ : ℝ × ℝ → E} →
      (∀ᶠ p in 𝓝 p₀, deriv (fun ε ↦ G (ε, p)) 0 = F₀ p) →
      ContDiffOn ℝ (↑(i + j) : WithTop ℕ∞) F₀ U →
      HasDerivAt (fun ε ↦ iterPartial i j (fun p ↦ G (ε, p)) p₀) (iterPartial i j F₀ p₀) 0 := by
  intro j; induction j with
  | zero =>
    intro i; induction i with
    | zero =>
      intro G hG p₀ hp₀W _ F₀ hF₀ _
      have h1 : ContDiffAt ℝ 1 G (0, p₀) := (hG.contDiffAt (hW.mem_nhds hp₀W)).of_le (by norm_num)
      have hp : HasDerivAt (fun ε : ℝ ↦ (ε, p₀)) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)
      have hd : HasDerivAt (fun ε ↦ G (ε, p₀)) (fderiv ℝ G (0, p₀) (1, (0, 0))) 0 := by
        simpa [Function.comp_def] using
          (h1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hp
      simpa [iterPartial_zero_zero, show fderiv ℝ G (0, p₀) (1, (0, 0)) = F₀ p₀ by
        rw [← hd.deriv]; exact hF₀.self_of_nhds] using hd
    | succ i ih =>
      intro G hG p₀ hp₀W hp₀U F₀ hF₀ hF₀cd
      let G' : ℝ × (ℝ × ℝ) → E := fun q ↦ partialFst (fun p ↦ G (q.1, p)) q.2
      obtain ⟨V, hVF₀, hVopen, hVp₀⟩ := eventually_nhds_iff.mp hF₀
      have hF₀' : ∀ᶠ p in 𝓝 p₀, deriv (fun ε ↦ G' (ε, p)) 0 = partialFst F₀ p := by
        have hmem : {p : ℝ × ℝ | (0, p) ∈ W} ∈ 𝓝 p₀ :=
          ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            (hW.mem_nhds hp₀W))
        filter_upwards [hmem, hVopen.mem_nhds hVp₀] with p hpW hpV
        rw [(hasDerivAt_eps_partialFst_parametric hW (hG.of_le (by norm_cast; omega)) hpW).deriv]
        have htf : Tendsto (fun x : ℝ ↦ (x, p.2)) (𝓝 p.1) (𝓝 p) :=
          tendsto_id.prodMk_nhds tendsto_const_nhds
        exact partialFst_congr_of_eventuallyEq (by
          filter_upwards [htf.eventually (hVopen.mem_nhds hpV)] with x hx; exact hVF₀ _ hx)
      simpa [G', iterPartial_def, Function.iterate_succ_apply] using ih
        (contDiffOn_partialFst_parametric hW (hG.of_le (show (↑(i + 0 + 1) : WithTop ℕ∞) + 1 ≤
          ↑(i + 1 + 0 + 1) by norm_cast))) hp₀W hp₀U hF₀'
        (ContDiffOn.partialFst (hF₀cd.of_le (by norm_cast)) hU)
  | succ j ih =>
    intro i G hG p₀ hp₀W hp₀U F₀ hF₀ hF₀cd
    let G' : ℝ × (ℝ × ℝ) → E := fun q ↦ partialSnd (fun p ↦ G (q.1, p)) q.2
    obtain ⟨V, hVF₀, hVopen, hVp₀⟩ := eventually_nhds_iff.mp hF₀
    have hF₀' : ∀ᶠ p in 𝓝 p₀, deriv (fun ε ↦ G' (ε, p)) 0 = partialSnd F₀ p := by
      have hmem : {p : ℝ × ℝ | (0, p) ∈ W} ∈ 𝓝 p₀ :=
        ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hW.mem_nhds hp₀W))
      filter_upwards [hmem, hVopen.mem_nhds hVp₀] with p hpW hpV
      rw [(hasDerivAt_eps_partialSnd_parametric hW (hG.of_le (by norm_cast; omega)) hpW).deriv]
      have hts : Tendsto (fun y : ℝ ↦ (p.1, y)) (𝓝 p.2) (𝓝 p) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      exact partialSnd_congr_of_eventuallyEq (by
        filter_upwards [hts.eventually (hVopen.mem_nhds hpV)] with y hy; exact hVF₀ _ hy)
    simpa [G', iterPartial_def, Function.iterate_succ_apply] using ih i
      (contDiffOn_partialSnd_parametric hW (hG.of_le (show (↑(i + j + 1) : WithTop ℕ∞) + 1 ≤
        ↑(i + (j + 1) + 1) by norm_cast))) hp₀W hp₀U hF₀'
      (ContDiffOn.partialSnd (hF₀cd.of_le (by norm_cast)) hU)

/-- Flow variation of an arbitrary-order `s`-jet observable `c : JetR q s → E` along an
evolutionary flow equals `L_{j^s(v_Q)} c ∘ j^{max r 1 + s}(γ₀)`. -/
theorem hasDerivAt_comp_jetR_evolutionary {q r s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : GenVectorField q r} {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {γ : ℝ → ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ (↑(s + 1) : WithTop ℕ∞) (Function.uncurry γ) W)
    {p₀ : ℝ × ℝ} (hp₀W : (0, p₀) ∈ W) (hp₀U : p₀ ∈ U)
    (hγ₀ : ContDiffOn ℝ (↑(max r 1 + s) : WithTop ℕ∞) (γ 0) U)
    (hflow : ∀ p ∈ U,
      HasDerivAt (fun ε ↦ γ ε p) (v.evolutionaryChar (jetRLift (max r 1) (γ 0) p)) 0)
    (hQ : ContDiff ℝ (↑s : WithTop ℕ∞) v.evolutionaryChar)
    {c : JetR q s → E} (hc : DifferentiableAt ℝ c (jetRLift s (γ 0) p₀)) :
    HasDerivAt (fun ε ↦ c (jetRLift s (γ ε) p₀))
      (lieDerivEvR v c (jetRLift (max r 1 + s) (γ 0) p₀)) 0 := by
  let F₀ : ℝ × ℝ → Fin q → ℝ := fun p ↦ v.evolutionaryChar (jetRLift (max r 1) (γ 0) p)
  have hF₀ : ∀ᶠ p in 𝓝 p₀, deriv (fun ε ↦ Function.uncurry γ (ε, p)) 0 = F₀ p := by
    filter_upwards [hU.mem_nhds hp₀U] with p hp; exact (hflow p hp).deriv
  have hF₀cd : ContDiffOn ℝ (↑s : WithTop ℕ∞) F₀ U :=
    hQ.comp_contDiffOn (ContDiffOn.jetRLift (max r 1) hU (hγ₀.of_le (by norm_cast; omega)))
  have hjet : HasDerivAt (fun ε ↦ jetRLift s (γ ε) p₀)
      (v.prolongEvRVec s (jetRLift (max r 1 + s) (γ 0) p₀)) 0 := by
    refine (hasDerivAt_const 0 p₀.1).prodMk
      ((hasDerivAt_const 0 p₀.2).prodMk (hasDerivAt_pi.mpr fun k ↦ ?_))
    have hk := k.2
    have h1 := hasDerivAt_eps_iterPartial hW hU k.1.2 k.1.1
      (hγ.of_le (by norm_cast; omega)) hp₀W hp₀U hF₀ (hF₀cd.of_le (by norm_cast))
    have h2 := iterPartial_eq_iterTotalDz_iterTotalDt hU k.1.1 k.1.2
      (hQ.of_le (by norm_cast)) (hγ₀.of_le (by norm_cast; omega)) p₀ hp₀U
    dsimp only [F₀] at h1; rw [h2] at h1
    simpa [GenVectorField.prolongEvRVec, GenVectorField.prolongEvRCoeff, jetRTo_jetRLift] using h1
  simpa [lieDerivEvR, jetRTo_jetRLift, Function.comp_def] using
    hc.hasFDerivAt.comp_hasDerivAt 0 hjet

/-- Arbitrary-order flow variation of `c ∘ j^s(γ_ε)` along a graph-transformed symmetry family
generated by an order-`r` generalized vector field `v`. -/
theorem hasDerivAt_comp_jetR_of_graph_flow {q r s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : GenVectorField q r} {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUW : ∀ p ∈ U, (0, p) ∈ W)
    {γ : ℝ → ℝ × ℝ → Fin q → ℝ} (hγ : ContDiffOn ℝ (↑(s + 1) : WithTop ℕ∞) (Function.uncurry γ) W)
    {p₀ : ℝ × ℝ} (hp₀U : p₀ ∈ U)
    (hγ₀ : ContDiffOn ℝ (↑(max r 1 + s) : WithTop ℕ∞) (γ 0) U)
    (hgraph : ∀ p ∈ U, ∃ (Z T : ℝ → ℝ) (X : ℝ → Fin q → ℝ),
      Z 0 = p.1 ∧ T 0 = p.2 ∧
      HasDerivAt Z (v.vz (jetRLift r (γ 0) p)) 0 ∧
      HasDerivAt T (v.vt (jetRLift r (γ 0) p)) 0 ∧
      HasDerivAt X (v.vx (jetRLift r (γ 0) p)) 0 ∧
      ∀ᶠ ε in 𝓝 0, γ ε (Z ε, T ε) = X ε)
    (hQ : ContDiff ℝ (↑s : WithTop ℕ∞) v.evolutionaryChar)
    {c : JetR q s → E} (hc : DifferentiableAt ℝ c (jetRLift s (γ 0) p₀)) :
    HasDerivAt (fun ε ↦ c (jetRLift s (γ ε) p₀))
      (lieDerivEvR v c (jetRLift (max r 1 + s) (γ 0) p₀)) 0 := by
  have hflow : ∀ p ∈ U,
      HasDerivAt (fun ε ↦ γ ε p) (v.evolutionaryChar (jetRLift (max r 1) (γ 0) p)) 0 := by
    intro p hp
    obtain ⟨Z, T, X, hZ0, hT0, hZ, hT, hX, hgf⟩ := hgraph p hp
    have hγp : ContDiffAt ℝ 1 (Function.uncurry γ) (0, p) :=
      (hγ.contDiffAt (hW.mem_nhds (hUW p hp))).of_le (by norm_cast; omega)
    exact deriv_eps_graph_eq_genEvolutionaryChar hγp hZ0 hT0 hZ hT hX hgf
  exact hasDerivAt_comp_jetR_evolutionary hW hU hγ (hUW p₀ hp₀U) hp₀U hγ₀ hflow hQ hc

/-! ### 4. Infinitesimal Symmetries of PDEs and Boundary Conditions -/

/-- Smooth (`C^∞`) solution of a first-order PDE `Δ = 0` on an open set `U`. -/
def IsSmoothPdeSolution1 {q l : ℕ} (U : Set (ℝ × ℝ))
    (Δ : Jet1 q → Fin l → ℝ) (γ : ℝ × ℝ → Fin q → ℝ) : Prop :=
  ContDiffOn ℝ ∞ γ U ∧ ∀ p ∈ U, Δ (jet1Lift γ p) = 0

/-- First-order generalized infinitesimal symmetry condition `L_{j¹(v)} Δ = 0` on all `C^∞`
solutions of `Δ = 0` on `U`. -/
def IsPdeInfSymmetryOn1 {q l : ℕ} (U : Set (ℝ × ℝ))
    (v : Gen1VectorField q) (Δ : Jet1 q → Fin l → ℝ) : Prop :=
  ∀ γ, IsSmoothPdeSolution1 U Δ γ → ∀ p ∈ U, lieDeriv1Gen v Δ (jet2Lift γ p) = 0

/-- Global first-order infinitesimal symmetry condition on every open planar domain `U`. -/
def IsPdeInfSymmetry1 {q l : ℕ} (v : Gen1VectorField q) (Δ : Jet1 q → Fin l → ℝ) : Prop :=
  ∀ U : Set (ℝ × ℝ), IsOpen U → IsPdeInfSymmetryOn1 U v Δ

/-- First-order equivalence between generalized and evolutionary infinitesimal symmetries: `v` is an
infinitesimal symmetry of `Δ = 0` iff its evolutionary form `v_Q` is an infinitesimal symmetry of
`Δ = 0`. -/
theorem isPdeInfSymmetryOn1_iff_evolutionary {q l : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : Gen1VectorField q} {Δ : Jet1 q → Fin l → ℝ}
    (hvz : ∀ j, Δ j = 0 → DifferentiableAt ℝ v.vz j)
    (hvt : ∀ j, Δ j = 0 → DifferentiableAt ℝ v.vt j)
    (hvx : ∀ j, Δ j = 0 → DifferentiableAt ℝ v.vx j)
    (hΔ : ∀ j, Δ j = 0 → DifferentiableAt ℝ Δ j) :
    IsPdeInfSymmetryOn1 U v Δ ↔ IsPdeInfSymmetryOn1 U v.evolutionaryForm Δ := by
  have heq : ∀ γ, IsSmoothPdeSolution1 U Δ γ → ∀ p ∈ U,
      lieDeriv1Gen v Δ (jet2Lift γ p) = lieDeriv1Gen v.evolutionaryForm Δ (jet2Lift γ p) := by
    intro γ hγ p hp
    have hsol := hγ.2 p hp
    have hγ2 : ContDiffOn ℝ 2 γ U := hγ.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
    simp [lieDeriv1Gen_eq_lieDeriv1_ev_add Δ (hvz _ hsol) (hvt _ hsol) (hvx _ hsol)
      (p := jet2Lift γ p), totalDz2_comp_jet2Lift_eq_zero hU hγ2 hγ.2 hp (hΔ _ hsol),
      totalDt2_comp_jet2Lift_eq_zero hU hγ2 hγ.2 hp (hΔ _ hsol)]
  exact ⟨fun h γ hγ p hp ↦ (heq γ hγ p hp) ▸ h γ hγ p hp,
    fun h γ hγ p hp ↦ (heq γ hγ p hp).symm ▸ h γ hγ p hp⟩

/-- Smooth (`C^∞` on `W`) solution of a first-order PDE `Δ = 0` on `U` satisfying boundary
conditions `Δ_BC = 0` on `B`. -/
def IsPdeBoundarySolution1 {q l m : ℕ} (U B W : Set (ℝ × ℝ))
    (Δ : Jet1 q → Fin l → ℝ) (Δ_BC : Jet1 q → Fin m → ℝ) (γ : ℝ × ℝ → Fin q → ℝ) : Prop :=
  ContDiffOn ℝ ∞ γ W ∧ (∀ p ∈ U, Δ (jet1Lift γ p) = 0) ∧ (∀ p ∈ B, Δ_BC (jet1Lift γ p) = 0)

/-- Boundary-condition infinitesimal symmetry condition: `L_{j¹(v_Q)} Δ_BC = 0` along `B` for
every smooth PDE+BC solution. -/
def IsBcInfSymmetryOn1 {q l m : ℕ} (U B W : Set (ℝ × ℝ))
    (v : Gen1VectorField q) (Δ : Jet1 q → Fin l → ℝ) (Δ_BC : Jet1 q → Fin m → ℝ) : Prop :=
  ∀ γ, IsPdeBoundarySolution1 U B W Δ Δ_BC γ →
    ∀ p ∈ B, lieDeriv1Gen v.evolutionaryForm Δ_BC (jet2Lift γ p) = 0

/-- Sufficient infinitesimal symmetry criterion for a PDE with boundary conditions: PDE invariance
for all smooth PDE solutions together with `v_Q`-invariance of `Δ_BC` on boundary solutions. -/
def IsPdeWithBcInfSymmetry1 {q l m : ℕ} (U B W : Set (ℝ × ℝ))
    (v : Gen1VectorField q) (Δ : Jet1 q → Fin l → ℝ) (Δ_BC : Jet1 q → Fin m → ℝ) : Prop :=
  IsPdeInfSymmetryOn1 U v Δ ∧ IsBcInfSymmetryOn1 U B W v Δ Δ_BC

/-- Relaxed (necessary and sufficient) boundary-PDE infinitesimal symmetry condition requiring PDE
invariance only on smooth solutions that satisfy the boundary conditions. -/
def IsRelaxedPdeWithBcInfSymmetry1 {q l m : ℕ} (U B W : Set (ℝ × ℝ))
    (v : Gen1VectorField q) (Δ : Jet1 q → Fin l → ℝ) (Δ_BC : Jet1 q → Fin m → ℝ) : Prop :=
  (∀ γ, IsPdeBoundarySolution1 U B W Δ Δ_BC γ → ∀ p ∈ U, lieDeriv1Gen v Δ (jet2Lift γ p) = 0) ∧
    IsBcInfSymmetryOn1 U B W v Δ Δ_BC

/-- Smooth (`C^∞`) solution of an order-`s` PDE `Δ = 0` on `U`. -/
def IsSmoothPdeSolutionR {q l : ℕ} (s : ℕ) (U : Set (ℝ × ℝ))
    (Δ : JetR q s → Fin l → ℝ) (γ : ℝ × ℝ → Fin q → ℝ) : Prop :=
  ContDiffOn ℝ ∞ γ U ∧ ∀ p ∈ U, Δ (jetRLift s γ p) = 0

/-- Generalized infinitesimal symmetry condition for an order-`s` PDE along `j^s(v)`. -/
def IsPdeInfSymmetryOnR {q l r s : ℕ} (U : Set (ℝ × ℝ))
    (v : GenVectorField q r) (Δ : JetR q s → Fin l → ℝ) : Prop :=
  ∀ γ, IsSmoothPdeSolutionR s U Δ γ → ∀ p ∈ U, lieDerivR v Δ (jetRLift (max r 1 + s) γ p) = 0

/-- Evolutionary infinitesimal symmetry condition for an order-`s` PDE along `j^s(v_Q)`. -/
def IsPdeEvInfSymmetryOnR {q l r s : ℕ} (U : Set (ℝ × ℝ))
    (v : GenVectorField q r) (Δ : JetR q s → Fin l → ℝ) : Prop :=
  ∀ γ, IsSmoothPdeSolutionR s U Δ γ → ∀ p ∈ U, lieDerivEvR v Δ (jetRLift (max r 1 + s) γ p) = 0

/-- Arbitrary-order (`r, s`) equivalence between generalized and evolutionary infinitesimal
symmetries: `IsPdeInfSymmetryOnR ↔ IsPdeEvInfSymmetryOnR`. -/
theorem isPdeInfSymmetryOnR_iff_evolutionary {q l r s : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : GenVectorField q r} {Δ : JetR q s → Fin l → ℝ}
    (hΔ : ∀ j, Δ j = 0 → DifferentiableAt ℝ Δ j) :
    IsPdeInfSymmetryOnR U v Δ ↔ IsPdeEvInfSymmetryOnR U v Δ := by
  have heq : ∀ γ, IsSmoothPdeSolutionR s U Δ γ → ∀ p ∈ U,
      lieDerivR v Δ (jetRLift (max r 1 + s) γ p) =
        lieDerivEvR v Δ (jetRLift (max r 1 + s) γ p) := by
    intro γ hγ p hp
    have hγs : ContDiffOn ℝ (↑(s + 1) : WithTop ℕ∞) γ U :=
      hγ.1.of_le (WithTop.coe_le_coe.mpr le_top)
    have hdz : totalDzR Δ (jetRLift (s + 1) γ p) = 0 := by
      rw [← partialFst_comp_jetRLift s hU hγs hp (hΔ _ (hγ.2 p hp)),
        partialFst_congrOn hU hp fun x hx ↦ hγ.2 x hx]; simp
    have hdt : totalDtR Δ (jetRLift (s + 1) γ p) = 0 := by
      rw [← partialSnd_comp_jetRLift s hU hγs hp (hΔ _ (hγ.2 p hp)),
        partialSnd_congrOn hU hp fun x hx ↦ hγ.2 x hx]; simp
    simpa [jetRTo_jetRLift, hdz, hdt] using
      lieDerivR_eq_lieDerivEvR_add v Δ (jetRLift (max r 1 + s) γ p)
  exact ⟨fun h γ hγ p hp ↦ (heq γ hγ p hp) ▸ h γ hγ p hp,
    fun h γ hγ p hp ↦ (heq γ hγ p hp).symm ▸ h γ hγ p hp⟩

/-- Smooth (`C^∞` on `W`) solution of an order-`s` PDE with order-`s_BC` boundary conditions. -/
def IsPdeBoundarySolutionR {q l m : ℕ} (s sBC : ℕ) (U B W : Set (ℝ × ℝ))
    (Δ : JetR q s → Fin l → ℝ) (Δ_BC : JetR q sBC → Fin m → ℝ) (γ : ℝ × ℝ → Fin q → ℝ) : Prop :=
  ContDiffOn ℝ ∞ γ W ∧ (∀ p ∈ U, Δ (jetRLift s γ p) = 0) ∧
    (∀ p ∈ B, Δ_BC (jetRLift sBC γ p) = 0)

/-- Arbitrary-order boundary-condition infinitesimal symmetry condition `L_{j(v_Q)} Δ_BC = 0`. -/
def IsBcInfSymmetryOnR {q l m r : ℕ} (s sBC : ℕ) (U B W : Set (ℝ × ℝ))
    (v : GenVectorField q r) (Δ : JetR q s → Fin l → ℝ) (Δ_BC : JetR q sBC → Fin m → ℝ) : Prop :=
  ∀ γ, IsPdeBoundarySolutionR s sBC U B W Δ Δ_BC γ →
    ∀ p ∈ B, lieDerivEvR v Δ_BC (jetRLift (max r 1 + sBC) γ p) = 0

/-- Arbitrary-order sufficient PDE+BC infinitesimal symmetry condition. -/
def IsPdeWithBcInfSymmetryR {q l m r : ℕ} (s sBC : ℕ) (U B W : Set (ℝ × ℝ))
    (v : GenVectorField q r) (Δ : JetR q s → Fin l → ℝ) (Δ_BC : JetR q sBC → Fin m → ℝ) : Prop :=
  IsPdeInfSymmetryOnR U v Δ ∧ IsBcInfSymmetryOnR s sBC U B W v Δ Δ_BC

/-- Arbitrary-order relaxed PDE+BC infinitesimal symmetry condition. -/
def IsRelaxedPdeWithBcInfSymmetryR {q l m r : ℕ} (s sBC : ℕ) (U B W : Set (ℝ × ℝ))
    (v : GenVectorField q r) (Δ : JetR q s → Fin l → ℝ) (Δ_BC : JetR q sBC → Fin m → ℝ) : Prop :=
  (∀ γ, IsPdeBoundarySolutionR s sBC U B W Δ Δ_BC γ →
    ∀ p ∈ U, lieDerivR v Δ (jetRLift (max r 1 + s) γ p) = 0) ∧
    IsBcInfSymmetryOnR s sBC U B W v Δ Δ_BC

/-- Sufficient PDE+BC symmetry implies the relaxed boundary-solution invariance condition. -/
theorem isRelaxedPdeWithBcInfSymmetry1_of_isPdeWithBcInfSymmetry1 {q l m : ℕ}
    {U B W : Set (ℝ × ℝ)} (hUW : U ⊆ W) {v : Gen1VectorField q}
    {Δ : Jet1 q → Fin l → ℝ} {Δ_BC : Jet1 q → Fin m → ℝ}
    (h : IsPdeWithBcInfSymmetry1 U B W v Δ Δ_BC) :
    IsRelaxedPdeWithBcInfSymmetry1 U B W v Δ Δ_BC :=
  ⟨fun γ hγ p hp ↦ h.1 γ ⟨hγ.1.mono hUW, hγ.2.1⟩ p hp, h.2⟩

/-- Arbitrary-order implication from sufficient to relaxed PDE+BC infinitesimal symmetry. -/
theorem isRelaxedPdeWithBcInfSymmetryR_of_isPdeWithBcInfSymmetryR {q l m r s sBC : ℕ}
    {U B W : Set (ℝ × ℝ)} (hUW : U ⊆ W) {v : GenVectorField q r}
    {Δ : JetR q s → Fin l → ℝ} {Δ_BC : JetR q sBC → Fin m → ℝ}
    (h : IsPdeWithBcInfSymmetryR s sBC U B W v Δ Δ_BC) :
    IsRelaxedPdeWithBcInfSymmetryR s sBC U B W v Δ Δ_BC :=
  ⟨fun γ hγ p hp ↦ h.1 γ ⟨hγ.1.mono hUW, hγ.2.1⟩ p hp, h.2⟩

private def jet1Xz0CLM : Jet1 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))

private def jet1X0CLM : Jet1 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))

private lemma hasFDerivAt_xz_sub (c : ℝ) (j : Jet1 1) :
    HasFDerivAt (fun (p : Jet1 1) (_ν : Fin 1) ↦ p.xz 0 - c)
      (ContinuousLinearMap.pi fun _ ↦ jet1Xz0CLM) j := by
  refine hasFDerivAt_pi.mpr fun _ ↦ ?_
  have hd : HasFDerivAt (fun p : Jet1 1 ↦ jet1Xz0CLM p - c) (jet1Xz0CLM - 0) j :=
    (jet1Xz0CLM.hasFDerivAt (x := j)).sub (hasFDerivAt_const c j)
  rw [sub_zero] at hd; exact hd

private lemma hasFDerivAt_x0 (j : Jet1 1) :
    HasFDerivAt (fun (p : Jet1 1) (_ν : Fin 1) ↦ p.x 0)
      (ContinuousLinearMap.pi fun _ ↦ jet1X0CLM) j :=
  hasFDerivAt_pi.mpr fun _ ↦ jet1X0CLM.hasFDerivAt

private lemma hasFullRank_xz_sub (c : ℝ) :
    HasFullRankJacobian1 (fun (j : Jet1 1) (_ν : Fin 1) ↦ j.xz 0 - c) := by
  refine hasFullRankJacobianOn1_finOne (fun j _ _ ↦ (hasFDerivAt_xz_sub c j).differentiableAt)
    fun j _ _ ↦ ⟨Jet1.basisXz 0, ?_⟩
  rw [(hasFDerivAt_xz_sub c j).fderiv]
  simp [jet1Xz0CLM, Jet1.basisXz_def]

private lemma hasFullRank_x0 : HasFullRankJacobian1 (fun (j : Jet1 1) (_ν : Fin 1) ↦ j.x 0) := by
  refine hasFullRankJacobianOn1_finOne (fun j _ _ ↦ (hasFDerivAt_x0 j).differentiableAt)
    fun j _ _ ↦ ⟨Jet1.basisX 0, ?_⟩
  rw [(hasFDerivAt_x0 j).fderiv]
  simp [jet1X0CLM, Jet1.basisX_def]

/-- Boundary-restricted PDE invariance fails to imply unrestricted PDE infinitesimal symmetry. -/
theorem not_isPdeWithBcInfSymmetry1_of_relaxed :
    let U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Set.univ
    let B : Set (ℝ × ℝ) := {(1 : ℝ)} ×ˢ Set.univ
    let W : Set (ℝ × ℝ) := Set.univ
    let Δ : Jet1 1 → Fin 1 → ℝ := fun j _ ↦ j.xz 0
    let Δ_BC : Jet1 1 → Fin 1 → ℝ := fun j _ ↦ j.x 0
    let v : PdeVectorField 1 := ⟨0, 0, fun j ↦ j.z • j.x⟩
    HasFullRankJacobian1 Δ ∧ HasFullRankJacobian1 Δ_BC ∧
      IsRelaxedPdeWithBcInfSymmetry1 U B W v.toGen1 Δ Δ_BC ∧
      ¬ IsPdeWithBcInfSymmetry1 U B W v.toGen1 Δ Δ_BC := by
  intro U B W Δ Δ_BC v
  have hLie_v : ∀ (γ : ℝ × ℝ → Fin 1 → ℝ) (p : ℝ × ℝ),
      lieDeriv1Gen v.toGen1 Δ (jet2Lift γ p) 0 = γ p 0 + p.1 * partialFst γ p 0 := fun γ p ↦ by
    have hvx : HasFDerivAt v.vx (ContinuousLinearMap.pi fun _ ↦
        (jet0Lift γ p).z • ((ContinuousLinearMap.proj (0 : Fin 1)).comp (jet0XCLM 1)) +
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 1 → ℝ))).smulRight ((jet0Lift γ p).x 0))
        (jet0Lift γ p) := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
      exact (((ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 1 → ℝ))).hasFDerivAt (x := jet0Lift γ p)).smul
        (((ContinuousLinearMap.proj (0 : Fin 1)).comp
          (jet0XCLM 1)).hasFDerivAt)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hΔf : HasFDerivAt Δ
        (ContinuousLinearMap.pi fun _ ↦ jet1Xz0CLM) (jet1Lift γ p) := by
      convert hasFDerivAt_xz_sub 0 (jet1Lift γ p) using 2; simp [Δ]
    rw [lieDeriv1Gen, jet2ToJet1_jet2Lift, hΔf.fderiv]
    change (v.toGen1.prolong1Vxz (jet2Lift γ p)) 0 = γ p 0 + p.1 * partialFst γ p 0
    dsimp only [Gen1VectorField.prolong1Vxz, PdeVectorField.toGen1]
    rw [totalDz2_comp_jet1ToJet0 v.vx, totalDz2_comp_jet1ToJet0 v.vz]
    simp only [show v.vz = 0 from rfl, Pi.zero_apply, totalDz1_def, fderiv_zero, zero_apply,
      zero_smul, sub_zero, jet2ToJet1_jet2Lift, jet1ToJet0_jet1Lift, hvx.fderiv]
    simp [jet0Lift_z, jet0Lift_x, jet1Lift_xz, jet0XCLM, add_comm]
  have hLie_BC : ∀ (γ : ℝ × ℝ → Fin 1 → ℝ) (p : ℝ × ℝ),
      lieDeriv1Gen v.toGen1.evolutionaryForm Δ_BC (jet2Lift γ p) 0 = p.1 * γ p 0 := fun γ p ↦ by
    rw [lieDeriv1Gen, jet2ToJet1_jet2Lift, (hasFDerivAt_x0 (jet1Lift γ p)).fderiv]
    change (v.toGen1.evolutionaryChar (jet1Lift γ p)) 0 = p.1 * γ p 0
    simp [Gen1VectorField.evolutionaryChar, PdeVectorField.toGen1, v, jet1ToJet0_z, jet1ToJet0_x,
      jet1Lift_z, jet1Lift_x]
  refine ⟨by simpa [Δ] using hasFullRank_xz_sub 0, hasFullRank_x0, ⟨?_, ?_⟩, ?_⟩
  · intro γ hγ p hp
    have hsol0 : ∀ z ∈ Ioo (0 : ℝ) 1, partialFst γ (z, p.2) 0 = 0 := fun z hz ↦ by
      simpa [Δ, jet1Lift_xz] using congrFun (hγ.2.1 (z, p.2) ⟨hz, trivial⟩) 0
    have hconst : γ p 0 = γ (1, p.2) 0 := (constant_of_has_deriv_right_zero
      (((continuous_apply 0).comp_continuousOn (hγ.1.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ trivial)).mono
        (subset_univ _))
      (fun z hz ↦ by
        have hdz : HasDerivAt (fun x ↦ γ (x, p.2) 0) (partialFst γ (z, p.2) 0) z := by
          simpa [partialFst_def] using (hasDerivAt_pi.mp (ContDiffOn.differentiableAt_fst
            (hγ.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞))
            isOpen_univ le_rfl (p := (z, p.2)) trivial).hasDerivAt) 0
        rw [hsol0 z ⟨lt_of_lt_of_le hp.1.1 hz.1, hz.2⟩] at hdz; exact hdz.hasDerivWithinAt)
      1 ⟨le_of_lt hp.1.2, le_rfl⟩).symm
    have hbc : γ (1, p.2) 0 = 0 := by
      simpa [Δ_BC, jet1Lift_x] using congrFun (hγ.2.2 (1, p.2) ⟨rfl, trivial⟩) 0
    funext ν; fin_cases ν; change lieDeriv1Gen v.toGen1 Δ (jet2Lift γ p) 0 = 0
    rw [hLie_v γ p, hconst.trans hbc, hsol0 p.1 hp.1]; ring
  · intro γ hγ p hp
    have hbc : γ p 0 = 0 := by simpa [Δ_BC, jet1Lift_x] using congrFun (hγ.2.2 p hp) 0
    funext ν; fin_cases ν; change lieDeriv1Gen v.toGen1.evolutionaryForm Δ_BC (jet2Lift γ p) 0 = 0
    rw [hLie_BC γ p, hbc, mul_zero]
  · intro hfull
    let γ₁ : ℝ × ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    have hsol₁ : IsSmoothPdeSolution1 U Δ γ₁ := ⟨contDiffOn_const, fun p _ ↦ by
      have hd : partialFst γ₁ p = 0 := by simp [γ₁]
      funext ν; fin_cases ν; simp [Δ, jet1Lift_xz, hd]⟩
    have h0 := congrFun (hfull.1 γ₁ hsol₁ ((1 / 2 : ℝ), 0) ⟨⟨by norm_num, by norm_num⟩, trivial⟩) 0
    rw [hLie_v γ₁ ((1 / 2 : ℝ), 0)] at h0; norm_num [γ₁] at h0

/-- Boundary-condition invariance requires the evolutionary form `v_Q` rather than `v`. -/
theorem essential_evolutionary_for_bc_witnesses :
    let U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Set.univ
    let B : Set (ℝ × ℝ) := {(1 : ℝ)} ×ˢ Set.univ
    let W : Set (ℝ × ℝ) := Set.univ
    let Δ : Jet1 1 → Fin 1 → ℝ := fun j _ ↦ j.xz 0 - 1
    let Δ_BC : Jet1 1 → Fin 1 → ℝ := fun j _ ↦ j.x 0
    let v₁ : PdeVectorField 1 := ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 1⟩
    let v₂ : PdeVectorField 1 := ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0⟩
    let γ : ℝ × ℝ → Fin 1 → ℝ := fun p _ ↦ p.1 - 1
    HasFullRankJacobian1 Δ ∧ HasFullRankJacobian1 Δ_BC ∧
      IsPdeBoundarySolution1 U B W Δ Δ_BC γ ∧ IsPdeWithBcInfSymmetry1 U B W v₁.toGen1 Δ Δ_BC ∧
      lieDeriv1Gen v₁.toGen1 Δ_BC (jet2Lift γ (1, 0)) 0 = 1 ∧ IsPdeInfSymmetryOn1 U v₂.toGen1 Δ ∧
      lieDeriv1Gen v₂.toGen1 Δ_BC (jet2Lift γ (1, 0)) 0 = 0 ∧
      ¬ IsBcInfSymmetryOn1 U B W v₂.toGen1 Δ Δ_BC := by
  intro U B W Δ Δ_BC v₁ v₂ γ
  have hγ_cd : ContDiffOn ℝ ∞ γ W := contDiffOn_pi.mpr fun _ ↦ contDiffOn_fst.sub contDiffOn_const
  have hγ_xz : ∀ p : ℝ × ℝ, partialFst γ p 0 = 1 := fun p ↦ by
    have hp : HasDerivAt (fun z ↦ γ (z, p.2)) (fun _ ↦ 1) p.1 :=
      hasDerivAt_pi.mpr fun _ ↦ (hasDerivAt_id p.1).sub_const 1
    simp [partialFst_def, hp.deriv]
  have hsol : IsPdeBoundarySolution1 U B W Δ Δ_BC γ :=
    ⟨hγ_cd, fun p _ ↦ by funext ν; fin_cases ν; change partialFst γ p 0 - 1 = 0; rw [hγ_xz p]; ring,
      fun p hp ↦ by
        funext ν; fin_cases ν; have hp1 : p.1 = 1 := hp.1; simp [Δ_BC, jet1Lift_x, γ, hp1]⟩
  have hconst_lie_Δ : ∀ (c : ℝ) (η : ℝ × ℝ → Fin 1 → ℝ) (p : ℝ × ℝ),
      lieDeriv1Gen (PdeVectorField.mk (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ c)).toGen1
        Δ (jet2Lift η p) = 0 := fun c η p ↦ by
    rw [lieDeriv1Gen, jet2ToJet1_jet2Lift, (hasFDerivAt_xz_sub 1 (jet1Lift η p)).fderiv]
    funext ν; fin_cases ν
    change (Gen1VectorField.prolong1Vxz
      (PdeVectorField.mk (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ c)).toGen1 (jet2Lift η p)) 0 = 0
    simp [Gen1VectorField.prolong1Vxz, PdeVectorField.toGen1, totalDz2_def]
  have hconst_lie_BC : ∀ (c : ℝ) (η : ℝ × ℝ → Fin 1 → ℝ) (p : ℝ × ℝ),
      lieDeriv1Gen (PdeVectorField.mk (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ c)).toGen1
        Δ_BC (jet2Lift η p) 0 = c := fun c η p ↦ by
    rw [lieDeriv1Gen, jet2ToJet1_jet2Lift, (hasFDerivAt_x0 (jet1Lift η p)).fderiv]
    simp [jet1X0CLM, Gen1VectorField.prolong1Vec]
  have hconst_ev_BC : ∀ (c : ℝ) (η : ℝ × ℝ → Fin 1 → ℝ) (p : ℝ × ℝ),
      lieDeriv1Gen (PdeVectorField.mk (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ c)).toGen1.evolutionaryForm
        Δ_BC (jet2Lift η p) 0 = c - partialFst η p 0 := fun c η p ↦ by
    rw [lieDeriv1Gen, jet2ToJet1_jet2Lift, (hasFDerivAt_x0 (jet1Lift η p)).fderiv]
    simp [jet1X0CLM, Gen1VectorField.prolong1Vec_evolutionaryForm,
      Gen1VectorField.evolutionaryChar, PdeVectorField.toGen1, jet1Lift_xz]
  refine ⟨hasFullRank_xz_sub 1, hasFullRank_x0, hsol,
    ⟨fun η _ p _ ↦ hconst_lie_Δ 1 η p, fun η hη p hp ↦ ?_⟩,
    hconst_lie_BC 1 γ (1, 0), fun η _ p _ ↦ hconst_lie_Δ 0 η p,
    hconst_lie_BC 0 γ (1, 0), fun hbc2 ↦ ?_⟩
  · have hη_xz : partialFst η p 0 = 1 := by
      have hcont : ContinuousOn (fun z ↦ partialFst η (z, p.2) 0) (Icc 0 1) :=
        ((continuous_apply 0).comp_continuousOn
          ((ContDiffOn.partialFst (hη.1.of_le (by norm_num : ((1 : WithTop ℕ∞) + 1) ≤ ∞))
            isOpen_univ).continuousOn.comp
            (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ trivial)).mono
          (subset_univ _)
      have hlim : Tendsto (fun z ↦ partialFst η (z, p.2) 0) (𝓝[<] 1)
          (𝓝 (partialFst η (1, p.2) 0)) := (hcont 1 ⟨zero_le_one, le_rfl⟩).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
      have hev : (fun z ↦ partialFst η (z, p.2) 0) =ᶠ[𝓝[<] 1] fun _ ↦ 1 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
        simpa [Δ, jet1Lift_xz, sub_eq_zero] using congrFun (hη.2.1 (z, p.2) ⟨hz, trivial⟩) 0
      rw [show p = (1, p.2) from Prod.ext hp.1 rfl]
      exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
    funext ν; fin_cases ν; change lieDeriv1Gen v₁.toGen1.evolutionaryForm Δ_BC (jet2Lift η p) 0 = 0
    rw [hconst_ev_BC 1 η p, hη_xz, sub_self]
  · have hbad := congrFun (hbc2 γ hsol (1, 0) ⟨rfl, trivial⟩) 0
    rw [hconst_ev_BC 0 γ (1, 0), hγ_xz (1, 0)] at hbad; norm_num at hbad

end Papers.arxiv_1905_10933
