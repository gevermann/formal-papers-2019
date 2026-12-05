module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Ssekajja, "On contact screen
   conformal null submanifolds", arXiv:1911.02956v1, https://arxiv.org/abs/1911.02956. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_02956.BoothbyWangCylinder
public import Papers.arxiv_1911_02956.SpaceFormClassification

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coupled Rank-2 Counterexample to Unamended Equation `(3.8)` in `ℝ⁹₄(-3)`

Constructs an explicit, nonempty, smooth `7`-dimensional contact screen conformal coisotropic
`2`-null submanifold `CoupledR9Domain` in the indefinite Heisenberg Sasakian space form `ℝ⁹₄(-3)`
(`heisenbergR9_4`) via `BoothbyWangCylinder 7 4 2`, formalized in Lean with standard axioms.

The submanifold is built by rotating (with `(3/5, 4/5)`) the product of a null cone block and a flat
null hyperplane block and applying a linear `u₃`-dependent skew screen twist. It satisfies all
hypotheses of Theorem 3.6 with positive smooth conformal factors
`φ₀(q) = 2 - (4 / 3) u₃` and `φ₁(q) = 2 + (3 / 4) u₃` and everywhere non-vanishing `h^l_i` and
`h^*_i`, yet evaluates the unamended differential-equation left-hand side
`conformalFactorDiffEqLHS` at `coupledR9Point = (3, 4, 0, 0, 0, 0, 0)` to `72 / 3125 ≠ 0`
(canceling against the missing radical shape-operator sum `∑_k θ_0(A_{N_k} ξ_0) h^l_k(V_0, U_0)`
in `conformalFactor_diffEq_repaired`).

## Main declarations

- `Papers.arxiv_1911_02956.CoupledR9Domain`, `coupledR9Point`, `coupledR9Rho`, `coupledR9Cyl`,
  `coupledR9Map`, `isImmersion_coupledR9Map`, `coupledR9Rigging`: domain, cylinder, immersion,
  and coisotropic `2`-null rigging in `heisenbergR9_4`.
- `Papers.arxiv_1911_02956.coupledR9Phi`, `coupledR9Phi_pos`,
  `isContactScreenConformalWith_coupledR9`, `isContactScreenConformal_coupledR9`: contact screen
  conformality with positive smooth conformal factors.
- `Papers.arxiv_1911_02956.coupledR9_nullSecondFundForm_V0_U0`,
  `coupledR9_nullSecondFundForm_V1_U1`, `coupledR9_screenSecondFundForm_V0_U0`,
  `coupledR9_screenSecondFundForm_V1_U1`, `coupledR9_nullSecondFundForm_ne_zero`,
  `coupledR9_screenSecondFundForm_ne_zero`: exact non-vanishing second fundamental forms.
- `Papers.arxiv_1911_02956.coupledR9_conformalFactorDiffEqLHS_point`,
  `counterexample_unamended_eq_3_8`, `not_forall_conformalFactorDiffEqLHS_eq_zero`: refutation of
  the unamended `r ≥ 2` Eq. (3.8) of Theorem 3.6 (see `README.md`).

## Source correspondence

- `main.tex` (`arXiv:1911.02956v1`), Section 3, lines 234–308 (Theorem 3.6, Eq. (3.8)).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_02956

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Domain, Coordinate Helpers, and Smoothness -/

/-- Open parameter domain `{u ∈ Euc 7 | 0 < u 0 ∧ -1 < u 3 ∧ u 3 < 1}` for the coupled
rank-`2` Boothby–Wang cylinder in `ℝ⁹₄(-3)`. -/
def CoupledR9Domain : Opens (Euc 7) :=
  ⟨{u | 0 < u 0 ∧ -1 < u 3 ∧ u 3 < 1},
    (isOpen_lt continuous_const (coordEuc 7 0).continuous).inter
      ((isOpen_lt continuous_const (coordEuc 7 3).continuous).inter
        (isOpen_lt (coordEuc 7 3).continuous continuous_const))⟩

@[simp] theorem mem_coupledR9Domain_iff (u : Euc 7) :
    u ∈ CoupledR9Domain ↔ 0 < u 0 ∧ -1 < u 3 ∧ u 3 < 1 := Iff.rfl

/-- Explicit point `(3, 4, 0, 0, 0, 0, 0) ∈ CoupledR9Domain`. -/
def coupledR9Point : CoupledR9Domain :=
  ⟨WithLp.toLp 2 ![3, 4, 0, 0, 0, 0, 0], by norm_num⟩

/-- `CoupledR9Domain` is nonempty. -/
instance instNonemptyCoupledR9Domain : Nonempty CoupledR9Domain := ⟨coupledR9Point⟩

/-- Radial coordinate `√(u₀² + u₁²)` on `Euc 7`. -/
def coupledR9Rho (u : Euc 7) : ℝ := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2)

theorem coupledR9Rho_def (u : Euc 7) :
    coupledR9Rho u = Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) := by rfl

private lemma coupledR9_radSq_pos {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    0 < (u 0) ^ 2 + (u 1) ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hu.1) (sq_nonneg _)

/-- Positivity of `coupledR9Rho` on `CoupledR9Domain`. -/
theorem coupledR9Rho_pos {u : Euc 7} (hu : u ∈ CoupledR9Domain) : 0 < coupledR9Rho u :=
  Real.sqrt_pos.mpr (coupledR9_radSq_pos hu)

@[simp] theorem coupledR9Rho_sq (u : Euc 7) :
    coupledR9Rho u ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma coordX0_4_basisX0 (a b : Fin 4) :
    coordX0 4 a (basisX0 4 b) = if a = b then 1 else 0 := coordX0_basisX0 4 a b

private lemma coordX0_4_basisY0 (a b : Fin 4) :
    coordX0 4 a (basisY0 4 b) = 0 := coordX0_basisY0 4 a b

private lemma coordY0_4_basisX0 (a b : Fin 4) :
    coordY0 4 a (basisX0 4 b) = 0 := coordY0_basisX0 4 a b

private lemma coordY0_4_basisY0 (a b : Fin 4) :
    coordY0 4 a (basisY0 4 b) = if a = b then 1 else 0 := coordY0_basisY0 4 a b

private lemma heisBaseJ_4_basisX0 (a : Fin 4) :
    heisBaseJ 4 (basisX0 4 a) = -basisY0 4 a := heisBaseJ_basisX0 4 a

private lemma heisBaseJ_4_basisY0 (a : Fin 4) :
    heisBaseJ 4 (basisY0 4 a) = basisX0 4 a := heisBaseJ_basisY0 4 a

@[simp] private lemma signR9_4_0 : signR9_4 0 = -1 := rfl
@[simp] private lemma signR9_4_1 : signR9_4 1 = -1 := rfl
@[simp] private lemma signR9_4_2 : signR9_4 2 = 1 := rfl
@[simp] private lemma signR9_4_3 : signR9_4 3 = 1 := rfl

private def coupledF0 (u : Euc 7) : Euc (2 * 4) :=
  coupledR9Rho u • basisX0 4 0 + u 3 • basisX0 4 1 + u 0 • basisX0 4 2 + u 3 • basisX0 4 3 +
    u 2 • basisY0 4 0 + u 4 • basisY0 4 1 + u 1 • basisY0 4 2 + u 5 • basisY0 4 3

private def coupledRhoDF (u : Euc 7) : Euc 7 →L[ℝ] ℝ :=
  (u 0 / coupledR9Rho u) • coordEuc 7 0 + (u 1 / coupledR9Rho u) • coordEuc 7 1

private def coupledDF0 (u : Euc 7) : Euc 7 →L[ℝ] Euc (2 * 4) :=
  (coupledRhoDF u).smulRight (basisX0 4 0) + (coordEuc 7 3).smulRight (basisX0 4 1) +
    (coordEuc 7 0).smulRight (basisX0 4 2) + (coordEuc 7 3).smulRight (basisX0 4 3) +
    (coordEuc 7 2).smulRight (basisY0 4 0) + (coordEuc 7 4).smulRight (basisY0 4 1) +
    (coordEuc 7 1).smulRight (basisY0 4 2) + (coordEuc 7 5).smulRight (basisY0 4 3)

private def coupledWXiA (u : Euc 7) : Euc 7 :=
  (u 0 / coupledR9Rho u) • basisEuc 7 0 + (u 1 / coupledR9Rho u) • basisEuc 7 1

private def coupledWXiB : Euc 7 := basisEuc 7 3

private def coupledWVA (u : Euc 7) : Euc 7 :=
  (-u 1 / coupledR9Rho u) • basisEuc 7 0 + (u 0 / coupledR9Rho u) • basisEuc 7 1 + basisEuc 7 2

private def coupledWVB : Euc 7 := basisEuc 7 4 + basisEuc 7 5

private def coupledWUA (u : Euc 7) : Euc 7 :=
  (-2 * u 1 / coupledR9Rho u) • basisEuc 7 0 +
    (2 * u 0 / coupledR9Rho u) • basisEuc 7 1 + (-2 : ℝ) • basisEuc 7 2

private def coupledWUB : Euc 7 := (-2 : ℝ) • basisEuc 7 4 + (2 : ℝ) • basisEuc 7 5

private def coupledXiA (u : Euc 7) : Euc (2 * 4) :=
  basisX0 4 0 + (u 0 / coupledR9Rho u) • basisX0 4 2 + (u 1 / coupledR9Rho u) • basisY0 4 2

private def coupledXiB : Euc (2 * 4) := basisX0 4 1 + basisX0 4 3

private def coupledVA (u : Euc 7) : Euc (2 * 4) :=
  (-u 1 / coupledR9Rho u) • basisX0 4 2 + basisY0 4 0 + (u 0 / coupledR9Rho u) • basisY0 4 2

private def coupledVB : Euc (2 * 4) := basisY0 4 1 + basisY0 4 3

private def coupledUA (u : Euc 7) : Euc (2 * 4) :=
  (-2 * u 1 / coupledR9Rho u) • basisX0 4 2 + (-2 : ℝ) • basisY0 4 0 +
    (2 * u 0 / coupledR9Rho u) • basisY0 4 2

private def coupledUB : Euc (2 * 4) := (-2 : ℝ) • basisY0 4 1 + (2 : ℝ) • basisY0 4 3

private def coupledWXi : Fin 2 → Euc 7 → Euc 7
  | 0, u => (3 / 5 : ℝ) • coupledWXiA u + (4 / 5 : ℝ) • coupledWXiB
  | 1, u => -(4 / 5 : ℝ) • coupledWXiA u + (3 / 5 : ℝ) • coupledWXiB

private def coupledXi0 : Fin 2 → Euc 7 → Euc (2 * 4)
  | 0, u => (3 / 5 : ℝ) • coupledXiA u + (4 / 5 : ℝ) • coupledXiB
  | 1, u => -(4 / 5 : ℝ) • coupledXiA u + (3 / 5 : ℝ) • coupledXiB

private def coupledWV : Fin 2 → Euc 7 → Euc 7
  | 0, u => (3 / 5 : ℝ) • coupledWVA u + (4 / 5 : ℝ) • coupledWVB
  | 1, u => -(4 / 5 : ℝ) • coupledWVA u + (3 / 5 : ℝ) • coupledWVB

private def coupledV0 : Fin 2 → Euc 7 → Euc (2 * 4)
  | 0, u => (3 / 5 : ℝ) • coupledVA u + (4 / 5 : ℝ) • coupledVB
  | 1, u => -(4 / 5 : ℝ) • coupledVA u + (3 / 5 : ℝ) • coupledVB

private def coupledWU : Fin 2 → Euc 7 → Euc 7
  | 0, u => (3 / 5 : ℝ) • coupledWUA u + (4 / 5 : ℝ) • coupledWUB + u 3 • coupledWV 1 u
  | 1, u => -(4 / 5 : ℝ) • coupledWUA u + (3 / 5 : ℝ) • coupledWUB - u 3 • coupledWV 0 u

private def coupledU0 : Fin 2 → Euc 7 → Euc (2 * 4)
  | 0, u => (3 / 5 : ℝ) • coupledUA u + (4 / 5 : ℝ) • coupledUB + u 3 • coupledV0 1 u
  | 1, u => -(4 / 5 : ℝ) • coupledUA u + (3 / 5 : ℝ) • coupledUB - u 3 • coupledV0 0 u

private lemma contDiffOn_coupledR9Rho : ContDiffOn ℝ ∞ coupledR9Rho CoupledR9Domain := by
  have hrad : ContDiff ℝ ∞ (fun u : Euc 7 ↦ (coordEuc 7 0 u) ^ 2 + (coordEuc 7 1 u) ^ 2) :=
    ((coordEuc 7 0).contDiff.pow 2).add ((coordEuc 7 1).contDiff.pow 2)
  exact ContDiffOn.sqrt hrad.contDiffOn fun _ hu ↦ (coupledR9_radSq_pos hu).ne'

private lemma contDiffOn_coupledDiv0 :
    ContDiffOn ℝ ∞ (fun u : Euc 7 ↦ u 0 / coupledR9Rho u) CoupledR9Domain :=
  (coordEuc 7 0).contDiff.contDiffOn.div contDiffOn_coupledR9Rho
    fun _ hu ↦ (coupledR9Rho_pos hu).ne'

private lemma contDiffOn_coupledDiv1 :
    ContDiffOn ℝ ∞ (fun u : Euc 7 ↦ u 1 / coupledR9Rho u) CoupledR9Domain :=
  (coordEuc 7 1).contDiff.contDiffOn.div contDiffOn_coupledR9Rho
    fun _ hu ↦ (coupledR9Rho_pos hu).ne'

private lemma hasFDerivAt_coupledR9Rho {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    HasFDerivAt coupledR9Rho (coupledRhoDF u) u := by
  have h1 := ((coordEuc 7 0).hasFDerivAt (x := u)).pow 2
  have h2 := ((coordEuc 7 1).hasFDerivAt (x := u)).pow 2
  refine ((h1.add h2).sqrt (coupledR9_radSq_pos hu).ne').congr_fderiv ?_
  ext v
  simp only [coupledRhoDF, Pi.add_apply, add_apply, smul_apply, coordEuc_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  rw [coupledR9Rho_def]; ring

private lemma hasFDerivAt_coupledF0 {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    HasFDerivAt coupledF0 (coupledDF0 u) u := by
  have heq : coupledF0 = fun x : Euc 7 ↦
      coupledR9Rho x • basisX0 4 0 + coordEuc 7 3 x • basisX0 4 1 +
        coordEuc 7 0 x • basisX0 4 2 + coordEuc 7 3 x • basisX0 4 3 +
        coordEuc 7 2 x • basisY0 4 0 + coordEuc 7 4 x • basisY0 4 1 +
        coordEuc 7 1 x • basisY0 4 2 + coordEuc 7 5 x • basisY0 4 3 := rfl
  rw [heq]
  exact (((((((((hasFDerivAt_coupledR9Rho hu).smul_const _).add
    ((coordEuc 7 3).hasFDerivAt.smul_const _)).add
    ((coordEuc 7 0).hasFDerivAt.smul_const _)).add
    ((coordEuc 7 3).hasFDerivAt.smul_const _)).add
    ((coordEuc 7 2).hasFDerivAt.smul_const _)).add
    ((coordEuc 7 4).hasFDerivAt.smul_const _)).add
    ((coordEuc 7 1).hasFDerivAt.smul_const _)).add
    ((coordEuc 7 5).hasFDerivAt.smul_const _))

private lemma coupledDF0_apply (u v : Euc 7) :
    coupledDF0 u v =
      (u 0 / coupledR9Rho u * v 0 + u 1 / coupledR9Rho u * v 1) • basisX0 4 0 +
        v 3 • basisX0 4 1 + v 0 • basisX0 4 2 + v 3 • basisX0 4 3 +
        v 2 • basisY0 4 0 + v 4 • basisY0 4 1 + v 1 • basisY0 4 2 + v 5 • basisY0 4 3 := by
  simp [coupledDF0, coupledRhoDF, smul_eq_mul]

private def coupledDiv0DF (u : Euc 7) : Euc 7 →L[ℝ] ℝ :=
  (1 / coupledR9Rho u) • coordEuc 7 0 - (u 0 / (coupledR9Rho u) ^ 2) • coupledRhoDF u

private def coupledDiv1DF (u : Euc 7) : Euc 7 →L[ℝ] ℝ :=
  (1 / coupledR9Rho u) • coordEuc 7 1 - (u 1 / (coupledR9Rho u) ^ 2) • coupledRhoDF u

private lemma hasFDerivAt_coupledDiv0 {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    HasFDerivAt (fun x : Euc 7 ↦ x 0 / coupledR9Rho x) (coupledDiv0DF u) u := by
  have hrho := (coupledR9Rho_pos hu).ne'
  have hinv := (hasFDerivAt_inv hrho).comp u (hasFDerivAt_coupledR9Rho hu)
  have heq : (fun x : Euc 7 ↦ x 0 / coupledR9Rho x) =
      fun x : Euc 7 ↦ x 0 * (coupledR9Rho x)⁻¹ := by
    ext x; ring
  rw [heq]
  refine (((coordEuc 7 0).hasFDerivAt (x := u)).mul hinv).congr_fderiv ?_
  ext v
  simp only [coupledDiv0DF, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, coordEuc_apply, smul_eq_mul]
  field_simp [hrho]
  ring

private lemma hasFDerivAt_coupledDiv1 {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    HasFDerivAt (fun x : Euc 7 ↦ x 1 / coupledR9Rho x) (coupledDiv1DF u) u := by
  have hrho := (coupledR9Rho_pos hu).ne'
  have hinv := (hasFDerivAt_inv hrho).comp u (hasFDerivAt_coupledR9Rho hu)
  have heq : (fun x : Euc 7 ↦ x 1 / coupledR9Rho x) =
      fun x : Euc 7 ↦ x 1 * (coupledR9Rho x)⁻¹ := by
    ext x; ring
  rw [heq]
  refine (((coordEuc 7 1).hasFDerivAt (x := u)).mul hinv).congr_fderiv ?_
  ext v
  simp only [coupledDiv1DF, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, coordEuc_apply, smul_eq_mul]
  field_simp [hrho]
  ring

private lemma hasFDerivAt_coupledXiA {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    HasFDerivAt coupledXiA
      ((coupledDiv0DF u).smulRight (basisX0 4 2) + (coupledDiv1DF u).smulRight (basisY0 4 2))
      u := by
  have heq : coupledXiA = fun x : Euc 7 ↦
      basisX0 4 0 + ((x 0 / coupledR9Rho x) • basisX0 4 2 +
        (x 1 / coupledR9Rho x) • basisY0 4 2) := by
    ext x; simp only [coupledXiA]; abel_nf
  rw [heq]
  exact ((hasFDerivAt_const (basisX0 4 0) u).add
    (((hasFDerivAt_coupledDiv0 hu).smul_const _).add
      ((hasFDerivAt_coupledDiv1 hu).smul_const _))).congr_fderiv (by simp)

private lemma hasFDerivAt_coupledVA {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    HasFDerivAt coupledVA
      ((-coupledDiv1DF u).smulRight (basisX0 4 2) + (coupledDiv0DF u).smulRight (basisY0 4 2))
      u := by
  have hneg1 : HasFDerivAt (fun x : Euc 7 ↦ -x 1 / coupledR9Rho x) (-coupledDiv1DF u) u := by
    have heq : (fun x : Euc 7 ↦ -x 1 / coupledR9Rho x) = fun x ↦ -(x 1 / coupledR9Rho x) := by
      ext x; ring
    rw [heq]
    exact (hasFDerivAt_coupledDiv1 hu).neg
  have heq : coupledVA = fun x : Euc 7 ↦
      ((-x 1 / coupledR9Rho x) • basisX0 4 2 + (x 0 / coupledR9Rho x) • basisY0 4 2) +
        basisY0 4 0 := by
    ext x; simp only [coupledVA]; abel_nf
  rw [heq]
  exact (((hneg1.smul_const _).add ((hasFDerivAt_coupledDiv0 hu).smul_const _)).add
    (hasFDerivAt_const (basisY0 4 0) u)).congr_fderiv (by simp)

private lemma hasFDerivAt_coupledUA {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    HasFDerivAt coupledUA
      (((-2 : ℝ) • coupledDiv1DF u).smulRight (basisX0 4 2) +
        ((2 : ℝ) • coupledDiv0DF u).smulRight (basisY0 4 2))
      u := by
  have hc1 : HasFDerivAt (fun x : Euc 7 ↦ -2 * x 1 / coupledR9Rho x)
      ((-2 : ℝ) • coupledDiv1DF u) u := by
    have heq : (fun x : Euc 7 ↦ -2 * x 1 / coupledR9Rho x) =
        fun x ↦ (-2 : ℝ) * (x 1 / coupledR9Rho x) := by
      ext x; ring
    rw [heq]
    exact (hasFDerivAt_coupledDiv1 hu).const_mul (-2 : ℝ)
  have hc2 : HasFDerivAt (fun x : Euc 7 ↦ 2 * x 0 / coupledR9Rho x)
      ((2 : ℝ) • coupledDiv0DF u) u := by
    have heq : (fun x : Euc 7 ↦ 2 * x 0 / coupledR9Rho x) =
        fun x ↦ (2 : ℝ) * (x 0 / coupledR9Rho x) := by
      ext x; ring
    rw [heq]
    exact (hasFDerivAt_coupledDiv0 hu).const_mul (2 : ℝ)
  have heq : coupledUA = fun x : Euc 7 ↦
      ((-2 * x 1 / coupledR9Rho x) • basisX0 4 2 + (2 * x 0 / coupledR9Rho x) • basisY0 4 2) +
        (-2 : ℝ) • basisY0 4 0 := by
    ext x; simp only [coupledUA]; abel_nf
  rw [heq]
  exact (((hc1.smul_const _).add (hc2.smul_const _)).add
    (hasFDerivAt_const ((-2 : ℝ) • basisY0 4 0) u)).congr_fderiv (by simp)

private lemma fderiv_coupledXi0_0 {u : Euc 7} (hu : u ∈ CoupledR9Domain) (v : Euc 7) :
    fderiv ℝ (coupledXi0 0) u v = (3 / 5 : ℝ) • fderiv ℝ coupledXiA u v := by
  have heq : coupledXi0 0 =
      fun x : Euc 7 ↦ (3 / 5 : ℝ) • coupledXiA x + (4 / 5 : ℝ) • coupledXiB := rfl
  have hd : HasFDerivAt (coupledXi0 0)
      ((3 / 5 : ℝ) • ((coupledDiv0DF u).smulRight (basisX0 4 2) +
        (coupledDiv1DF u).smulRight (basisY0 4 2))) u := by
    rw [heq]
    exact (((hasFDerivAt_coupledXiA hu).const_smul (3 / 5 : ℝ)).add
      (hasFDerivAt_const ((4 / 5 : ℝ) • coupledXiB) u)).congr_fderiv (by simp)
  rw [hd.fderiv, (hasFDerivAt_coupledXiA hu).fderiv]
  simp

private lemma fderiv_coupledXi0_1 {u : Euc 7} (hu : u ∈ CoupledR9Domain) (v : Euc 7) :
    fderiv ℝ (coupledXi0 1) u v = -(4 / 5 : ℝ) • fderiv ℝ coupledXiA u v := by
  have heq : coupledXi0 1 =
      fun x : Euc 7 ↦ (-(4 / 5 : ℝ)) • coupledXiA x + (3 / 5 : ℝ) • coupledXiB := by
    ext x; simp [coupledXi0, neg_smul]
  have hd : HasFDerivAt (coupledXi0 1)
      ((-(4 / 5 : ℝ)) • ((coupledDiv0DF u).smulRight (basisX0 4 2) +
        (coupledDiv1DF u).smulRight (basisY0 4 2))) u := by
    rw [heq]
    exact (((hasFDerivAt_coupledXiA hu).const_smul (-(4 / 5 : ℝ))).add
      (hasFDerivAt_const ((3 / 5 : ℝ) • coupledXiB) u)).congr_fderiv (by simp)
  rw [hd.fderiv, (hasFDerivAt_coupledXiA hu).fderiv]
  simp [neg_smul]

private lemma hasFDerivAt_coupledV0_0 {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    HasFDerivAt (coupledV0 0)
      ((3 / 5 : ℝ) • ((-coupledDiv1DF u).smulRight (basisX0 4 2) +
        (coupledDiv0DF u).smulRight (basisY0 4 2))) u := by
  have heq : coupledV0 0 =
      fun x : Euc 7 ↦ (3 / 5 : ℝ) • coupledVA x + (4 / 5 : ℝ) • coupledVB := rfl
  rw [heq]
  exact (((hasFDerivAt_coupledVA hu).const_smul (3 / 5 : ℝ)).add
    (hasFDerivAt_const ((4 / 5 : ℝ) • coupledVB) u)).congr_fderiv (by simp)

private lemma hasFDerivAt_coupledV0_1 {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    HasFDerivAt (coupledV0 1)
      ((-(4 / 5 : ℝ)) • ((-coupledDiv1DF u).smulRight (basisX0 4 2) +
        (coupledDiv0DF u).smulRight (basisY0 4 2))) u := by
  have heq : coupledV0 1 =
      fun x : Euc 7 ↦ (-(4 / 5 : ℝ)) • coupledVA x + (3 / 5 : ℝ) • coupledVB := by
    ext x; simp [coupledV0, neg_smul]
  rw [heq]
  exact (((hasFDerivAt_coupledVA hu).const_smul (-(4 / 5 : ℝ))).add
    (hasFDerivAt_const ((3 / 5 : ℝ) • coupledVB) u)).congr_fderiv (by simp)

private lemma fderiv_coupledU0_0 {u : Euc 7} (hu : u ∈ CoupledR9Domain) (v : Euc 7) :
    fderiv ℝ (coupledU0 0) u v =
      (3 / 5 : ℝ) • fderiv ℝ coupledUA u v +
        (-(4 / 5 : ℝ) * u 3) • fderiv ℝ coupledVA u v + v 3 • coupledV0 1 u := by
  have hd1 := ((hasFDerivAt_coupledUA hu).const_smul (3 / 5 : ℝ)).add
    (hasFDerivAt_const ((4 / 5 : ℝ) • coupledUB) u)
  have hd2 := ((coordEuc 7 3).hasFDerivAt (x := u)).smul (hasFDerivAt_coupledV0_1 hu)
  have hd : HasFDerivAt (coupledU0 0) _ u :=
    (hd1.add hd2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [coupledU0])
  rw [hd.fderiv, (hasFDerivAt_coupledUA hu).fderiv, (hasFDerivAt_coupledVA hu).fderiv]
  simp only [add_apply, smul_apply, neg_apply, smulRight_apply, coordEuc_apply, add_zero, smul_add,
    smul_smul, neg_smul, smul_eq_mul]
  module

private lemma fderiv_coupledU0_1 {u : Euc 7} (hu : u ∈ CoupledR9Domain) (v : Euc 7) :
    fderiv ℝ (coupledU0 1) u v =
      -(4 / 5 : ℝ) • fderiv ℝ coupledUA u v -
        ((3 / 5 : ℝ) * u 3) • fderiv ℝ coupledVA u v - v 3 • coupledV0 0 u := by
  have hd1 := ((hasFDerivAt_coupledUA hu).const_smul (-(4 / 5 : ℝ))).add
    (hasFDerivAt_const ((3 / 5 : ℝ) • coupledUB) u)
  have hd2 := ((coordEuc 7 3).hasFDerivAt (x := u)).smul (hasFDerivAt_coupledV0_0 hu)
  have hd : HasFDerivAt (coupledU0 1) _ u :=
    (hd1.sub hd2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [coupledU0, neg_smul])
  rw [hd.fderiv, (hasFDerivAt_coupledUA hu).fderiv, (hasFDerivAt_coupledVA hu).fderiv]
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smulRight_apply, coordEuc_apply, add_zero,
    smul_add, smul_smul, neg_smul, smul_eq_mul]
  module

private lemma heisBaseJ_4_fderiv_coupledUA {u : Euc 7} (hu : u ∈ CoupledR9Domain) (v : Euc 7) :
    heisBaseJ 4 (fderiv ℝ coupledUA u v) = (2 : ℝ) • fderiv ℝ coupledXiA u v := by
  rw [(hasFDerivAt_coupledUA hu).fderiv, (hasFDerivAt_coupledXiA hu).fderiv]
  simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul]
  rw [map_add, map_smul, map_smul, heisBaseJ_4_basisX0, heisBaseJ_4_basisY0]
  module

private lemma heisBaseJ_4_fderiv_coupledVA {u : Euc 7} (hu : u ∈ CoupledR9Domain) (v : Euc 7) :
    heisBaseJ 4 (fderiv ℝ coupledVA u v) = fderiv ℝ coupledXiA u v := by
  rw [(hasFDerivAt_coupledVA hu).fderiv, (hasFDerivAt_coupledXiA hu).fderiv]
  simp only [add_apply, neg_apply, smulRight_apply]
  rw [map_add, map_smul, map_smul, heisBaseJ_4_basisX0, heisBaseJ_4_basisY0]
  module

private lemma fderiv_coupledXiA_apply {u : Euc 7} (hu : u ∈ CoupledR9Domain) (v : Euc 7) :
    fderiv ℝ coupledXiA u v =
      coupledDiv0DF u v • basisX0 4 2 + coupledDiv1DF u v • basisY0 4 2 := by
  rw [(hasFDerivAt_coupledXiA hu).fderiv]
  simp

private lemma coupledDiv_wXiA {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    coupledDiv0DF u (coupledWXiA u) = 0 ∧ coupledDiv1DF u (coupledWXiA u) = 0 := by
  have hS := (coupledR9_radSq_pos hu).ne'
  have hrho := (coupledR9Rho_pos hu).ne'
  have hsq := coupledR9Rho_sq u
  simp only [coupledDiv0DF, coupledDiv1DF, coupledWXiA, coupledRhoDF, sub_apply, add_apply,
    smul_apply, coordEuc_apply, PiLp.add_apply, PiLp.smul_apply, basisEuc_apply, smul_eq_mul]
  norm_num
  constructor <;> · field_simp [hS, hrho]; rw [hsq]; ring

private lemma coupledDiv_wXiB (u : Euc 7) :
    coupledDiv0DF u coupledWXiB = 0 ∧ coupledDiv1DF u coupledWXiB = 0 := by
  simp [coupledDiv0DF, coupledDiv1DF, coupledWXiB, coupledRhoDF]

private lemma coupledDiv_wXi {u : Euc 7} (hu : u ∈ CoupledR9Domain) (j : Fin 2) :
    coupledDiv0DF u (coupledWXi j u) = 0 ∧ coupledDiv1DF u (coupledWXi j u) = 0 := by
  have hA := coupledDiv_wXiA hu
  have hB := coupledDiv_wXiB u
  fin_cases j <;> simp [coupledWXi, map_add, map_smul, hA.1, hA.2, hB.1, hB.2]

private lemma coupledDiv_wVA {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    coupledDiv0DF u (coupledWVA u) = -u 1 / ((u 0) ^ 2 + (u 1) ^ 2) ∧
      coupledDiv1DF u (coupledWVA u) = u 0 / ((u 0) ^ 2 + (u 1) ^ 2) := by
  have hS := (coupledR9_radSq_pos hu).ne'
  have hrho := (coupledR9Rho_pos hu).ne'
  have hsq := coupledR9Rho_sq u
  simp only [coupledDiv0DF, coupledDiv1DF, coupledWVA, coupledRhoDF, sub_apply, add_apply,
    smul_apply, coordEuc_apply, PiLp.add_apply, PiLp.smul_apply, basisEuc_apply, smul_eq_mul]
  norm_num
  constructor <;> · field_simp [hS, hrho]; rw [hsq]; ring

private lemma coupledDiv_wVB (u : Euc 7) :
    coupledDiv0DF u coupledWVB = 0 ∧ coupledDiv1DF u coupledWVB = 0 := by
  simp [coupledDiv0DF, coupledDiv1DF, coupledWVB, coupledRhoDF]

private lemma coupledDiv_wV_0 {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    coupledDiv0DF u (coupledWV 0 u) = -(3 / 5 : ℝ) * (u 1 / ((u 0) ^ 2 + (u 1) ^ 2)) ∧
      coupledDiv1DF u (coupledWV 0 u) = (3 / 5 : ℝ) * (u 0 / ((u 0) ^ 2 + (u 1) ^ 2)) := by
  have hA := coupledDiv_wVA hu
  have hB := coupledDiv_wVB u
  simp only [coupledWV, map_add, map_smul, hA.1, hA.2, hB.1, hB.2, smul_eq_mul]
  constructor <;> ring

private lemma coupledDiv_wV_1 {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    coupledDiv0DF u (coupledWV 1 u) = (4 / 5 : ℝ) * (u 1 / ((u 0) ^ 2 + (u 1) ^ 2)) ∧
      coupledDiv1DF u (coupledWV 1 u) = -(4 / 5 : ℝ) * (u 0 / ((u 0) ^ 2 + (u 1) ^ 2)) := by
  have hA := coupledDiv_wVA hu
  have hB := coupledDiv_wVB u
  simp only [coupledWV, map_add, map_smul, hA.1, hA.2, hB.1, hB.2, smul_eq_mul]
  constructor <;> ring

private lemma coupledV0_eq_neg_heisBaseJ_xi0 (i : Fin 2) (u : Euc 7) :
    coupledV0 i u = -heisBaseJ 4 (coupledXi0 i u) := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;>
  · refine heisBaseVec_ext (fun a ↦ ?_) (fun a ↦ ?_) <;>
      simp only [coupledV0, coupledXi0, coupledVA, coupledVB, coupledXiA, coupledXiB,
        map_add, map_smul, map_neg, heisBaseJ_4_basisX0, heisBaseJ_4_basisY0,
        coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0, coordY0_4_basisY0,
        smul_eq_mul] <;>
      fin_cases a <;> simp; ring

private lemma heisBaseMetric_r9_eq (u₀ v₀ : Euc (2 * 4)) :
    heisBaseMetric 4 signR9_4 u₀ v₀ =
      (1 / 4 : ℝ) * (-(coordX0 4 0 u₀ * coordX0 4 0 v₀ + coordY0 4 0 u₀ * coordY0 4 0 v₀) -
        (coordX0 4 1 u₀ * coordX0 4 1 v₀ + coordY0 4 1 u₀ * coordY0 4 1 v₀) +
        (coordX0 4 2 u₀ * coordX0 4 2 v₀ + coordY0 4 2 u₀ * coordY0 4 2 v₀) +
        (coordX0 4 3 u₀ * coordX0 4 3 v₀ + coordY0 4 3 u₀ * coordY0 4 3 v₀)) := by
  rw [heisBaseMetric_def, Fin.sum_univ_four]
  simp only [← coordX0_apply, ← coordY0_apply, signR9_4_0, signR9_4_1, signR9_4_2, signR9_4_3]
  ring

private lemma heisBaseMetric_sub_left (n : ℕ) (ε : Fin n → ℝ) (u₁ u₂ v : Euc (2 * n)) :
    heisBaseMetric n ε (u₁ - u₂) v = heisBaseMetric n ε u₁ v - heisBaseMetric n ε u₂ v := by
  rw [sub_eq_add_neg, heisBaseMetric_add_left, heisBaseMetric_neg_left, sub_eq_add_neg]

private lemma heisBaseMetric_sub_right (n : ℕ) (ε : Fin n → ℝ) (u v₁ v₂ : Euc (2 * n)) :
    heisBaseMetric n ε u (v₁ - v₂) = heisBaseMetric n ε u v₁ - heisBaseMetric n ε u v₂ := by
  rw [sub_eq_add_neg, heisBaseMetric_add_right, heisBaseMetric_neg_right, sub_eq_add_neg]

private lemma coupledR9_xiA_J_uA {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    heisBaseMetric 4 signR9_4 (coupledXiA u) (heisBaseJ 4 (coupledUA u)) = 1 := by
  have hrho := (coupledR9Rho_pos hu).ne'
  have hsq := coupledR9Rho_sq u
  rw [heisBaseMetric_r9_eq]
  simp only [coordX0_heisBaseJ, coordY0_heisBaseJ, coupledXiA, coupledUA, map_add, map_smul,
    coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hrho]; ring_nf; rw [hsq]; ring

private lemma coupledR9_xiB_J_uB :
    heisBaseMetric 4 signR9_4 coupledXiB (heisBaseJ 4 coupledUB) = 1 := by
  rw [heisBaseMetric_r9_eq]
  simp only [coordX0_heisBaseJ, coordY0_heisBaseJ, coupledXiB, coupledUB, map_add, map_smul,
    coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  norm_num

private lemma coupledR9_xiA_J_vA {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    heisBaseMetric 4 signR9_4 (coupledXiA u) (heisBaseJ 4 (coupledVA u)) = 0 := by
  have hrho := (coupledR9Rho_pos hu).ne'
  have hsq := coupledR9Rho_sq u
  rw [heisBaseMetric_r9_eq]
  simp only [coordX0_heisBaseJ, coordY0_heisBaseJ, coupledXiA, coupledVA, map_add, map_smul,
    coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hrho]; ring_nf; rw [hsq]; ring

private lemma coupledR9_xiB_J_vB :
    heisBaseMetric 4 signR9_4 coupledXiB (heisBaseJ 4 coupledVB) = 0 := by
  rw [heisBaseMetric_r9_eq]
  simp only [coordX0_heisBaseJ, coordY0_heisBaseJ, coupledXiB, coupledVB, map_add,
    coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0, coordY0_4_basisY0, mul_one, mul_zero,
    add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  norm_num

private lemma coupledR9_uA_uA {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    heisBaseMetric 4 signR9_4 (coupledUA u) (coupledUA u) = 0 := by
  have hrho := (coupledR9Rho_pos hu).ne'
  have hsq := coupledR9Rho_sq u
  rw [heisBaseMetric_r9_eq]
  simp only [coupledUA, map_add, map_smul, coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0,
    coordY0_4_basisY0, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  field_simp [hrho]; ring_nf; rw [hsq]; ring

private lemma coupledR9_vA_vA {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    heisBaseMetric 4 signR9_4 (coupledVA u) (coupledVA u) = 0 := by
  have hrho := (coupledR9Rho_pos hu).ne'
  have hsq := coupledR9Rho_sq u
  rw [heisBaseMetric_r9_eq]
  simp only [coupledVA, map_add, map_smul, coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0,
    coordY0_4_basisY0, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  field_simp [hrho]; ring_nf; rw [hsq]; ring

private lemma coupledR9_uA_vA {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    heisBaseMetric 4 signR9_4 (coupledUA u) (coupledVA u) = 1 := by
  have hrho := (coupledR9Rho_pos hu).ne'
  have hsq := coupledR9Rho_sq u
  rw [heisBaseMetric_r9_eq]
  simp only [coupledUA, coupledVA, map_add, map_smul, coordX0_4_basisX0, coordX0_4_basisY0,
    coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hrho]; ring_nf; rw [hsq]; ring

private lemma coupledR9_uB_uB :
    heisBaseMetric 4 signR9_4 coupledUB coupledUB = 0 := by
  rw [heisBaseMetric_r9_eq]
  simp only [coupledUB, map_add, map_smul, coordX0_4_basisY0, coordY0_4_basisY0, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  norm_num

private lemma coupledR9_vB_vB :
    heisBaseMetric 4 signR9_4 coupledVB coupledVB = 0 := by
  rw [heisBaseMetric_r9_eq]
  simp only [coupledVB, map_add, coordX0_4_basisY0, coordY0_4_basisY0, mul_one, mul_zero,
    add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  norm_num

private lemma coupledR9_uB_vB :
    heisBaseMetric 4 signR9_4 coupledUB coupledVB = 1 := by
  rw [heisBaseMetric_r9_eq]
  simp only [coupledUB, coupledVB, map_add, map_smul, coordX0_4_basisY0, coordY0_4_basisY0,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  norm_num

private lemma coupledR9_uA_J_vA (u : Euc 7) :
    heisBaseMetric 4 signR9_4 (coupledUA u) (heisBaseJ 4 (coupledVA u)) = 0 := by
  rw [heisBaseMetric_r9_eq]
  simp only [coordX0_heisBaseJ, coordY0_heisBaseJ, coupledUA, coupledVA, map_add, map_smul,
    coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

private lemma coupledR9_uB_J_vB :
    heisBaseMetric 4 signR9_4 coupledUB (heisBaseJ 4 coupledVB) = 0 := by
  rw [heisBaseMetric_r9_eq]
  simp only [coordX0_heisBaseJ, coordY0_heisBaseJ, coupledUB, coupledVB, map_add, map_smul,
    coordX0_4_basisY0, coordY0_4_basisY0, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  norm_num

private lemma coupledR9_orth_AB {a b : Euc (2 * 4)}
    (ha : coordX0 4 1 a = 0 ∧ coordX0 4 3 a = 0 ∧ coordY0 4 1 a = 0 ∧ coordY0 4 3 a = 0)
    (hb : coordX0 4 0 b = 0 ∧ coordX0 4 2 b = 0 ∧ coordY0 4 0 b = 0 ∧ coordY0 4 2 b = 0) :
    heisBaseMetric 4 signR9_4 a b = 0 := by
  rw [heisBaseMetric_r9_eq, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  ring

private lemma coupledR9_orth_BA {a b : Euc (2 * 4)}
    (ha : coordX0 4 0 a = 0 ∧ coordX0 4 2 a = 0 ∧ coordY0 4 0 a = 0 ∧ coordY0 4 2 a = 0)
    (hb : coordX0 4 1 b = 0 ∧ coordX0 4 3 b = 0 ∧ coordY0 4 1 b = 0 ∧ coordY0 4 3 b = 0) :
    heisBaseMetric 4 signR9_4 a b = 0 := by
  rw [heisBaseMetric_comm]; exact coupledR9_orth_AB hb ha

private lemma heisBaseJ_isA {a : Euc (2 * 4)}
    (ha : coordX0 4 1 a = 0 ∧ coordX0 4 3 a = 0 ∧ coordY0 4 1 a = 0 ∧ coordY0 4 3 a = 0) :
    coordX0 4 1 (heisBaseJ 4 a) = 0 ∧ coordX0 4 3 (heisBaseJ 4 a) = 0 ∧
      coordY0 4 1 (heisBaseJ 4 a) = 0 ∧ coordY0 4 3 (heisBaseJ 4 a) = 0 := by
  simp only [coordX0_heisBaseJ, coordY0_heisBaseJ, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, neg_zero,
    and_self]

private lemma heisBaseJ_isB {b : Euc (2 * 4)}
    (hb : coordX0 4 0 b = 0 ∧ coordX0 4 2 b = 0 ∧ coordY0 4 0 b = 0 ∧ coordY0 4 2 b = 0) :
    coordX0 4 0 (heisBaseJ 4 b) = 0 ∧ coordX0 4 2 (heisBaseJ 4 b) = 0 ∧
      coordY0 4 0 (heisBaseJ 4 b) = 0 ∧ coordY0 4 2 (heisBaseJ 4 b) = 0 := by
  simp only [coordX0_heisBaseJ, coordY0_heisBaseJ, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, neg_zero,
    and_self]

private lemma isA_xiA (u : Euc 7) :
    coordX0 4 1 (coupledXiA u) = 0 ∧ coordX0 4 3 (coupledXiA u) = 0 ∧
      coordY0 4 1 (coupledXiA u) = 0 ∧ coordY0 4 3 (coupledXiA u) = 0 := by
  simp only [coupledXiA, map_add, map_smul, coordX0_4_basisX0, coordX0_4_basisY0,
    coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul, mul_zero, add_zero, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, and_self]

private lemma isA_uA (u : Euc 7) :
    coordX0 4 1 (coupledUA u) = 0 ∧ coordX0 4 3 (coupledUA u) = 0 ∧
      coordY0 4 1 (coupledUA u) = 0 ∧ coordY0 4 3 (coupledUA u) = 0 := by
  simp only [coupledUA, map_add, map_smul, coordX0_4_basisX0, coordX0_4_basisY0,
    coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul, mul_zero, add_zero, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, and_self]

private lemma isA_vA (u : Euc 7) :
    coordX0 4 1 (coupledVA u) = 0 ∧ coordX0 4 3 (coupledVA u) = 0 ∧
      coordY0 4 1 (coupledVA u) = 0 ∧ coordY0 4 3 (coupledVA u) = 0 := by
  simp only [coupledVA, map_add, map_smul, coordX0_4_basisX0, coordX0_4_basisY0,
    coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul, mul_zero, add_zero, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, and_self]

private lemma isB_xiB :
    coordX0 4 0 coupledXiB = 0 ∧ coordX0 4 2 coupledXiB = 0 ∧
      coordY0 4 0 coupledXiB = 0 ∧ coordY0 4 2 coupledXiB = 0 := by
  simp only [coupledXiB, map_add, coordX0_4_basisX0, coordY0_4_basisX0, add_zero, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, and_self]

private lemma isB_uB :
    coordX0 4 0 coupledUB = 0 ∧ coordX0 4 2 coupledUB = 0 ∧
      coordY0 4 0 coupledUB = 0 ∧ coordY0 4 2 coupledUB = 0 := by
  simp only [coupledUB, map_add, map_smul, coordX0_4_basisY0, coordY0_4_basisY0, smul_eq_mul,
    mul_zero, add_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self]

private lemma isB_vB :
    coordX0 4 0 coupledVB = 0 ∧ coordX0 4 2 coupledVB = 0 ∧
      coordY0 4 0 coupledVB = 0 ∧ coordY0 4 2 coupledVB = 0 := by
  simp only [coupledVB, map_add, coordX0_4_basisY0, coordY0_4_basisY0, add_zero, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, and_self]

private lemma coupledR9_hxi0_n0 (i j : Fin 2) {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    heisBaseMetric 4 signR9_4 (coupledXi0 i u) (heisBaseJ 4 (coupledU0 j u)) =
      if i = j then 1 else 0 := by
  have hAB1 : heisBaseMetric 4 signR9_4 (coupledXiA u) (heisBaseJ 4 coupledUB) = 0 :=
    coupledR9_orth_AB (isA_xiA u) (heisBaseJ_isB isB_uB)
  have hAB2 : heisBaseMetric 4 signR9_4 (coupledXiA u) (heisBaseJ 4 coupledVB) = 0 :=
    coupledR9_orth_AB (isA_xiA u) (heisBaseJ_isB isB_vB)
  have hBA1 : heisBaseMetric 4 signR9_4 coupledXiB (heisBaseJ 4 (coupledUA u)) = 0 :=
    coupledR9_orth_BA isB_xiB (heisBaseJ_isA (isA_uA u))
  have hBA2 : heisBaseMetric 4 signR9_4 coupledXiB (heisBaseJ 4 (coupledVA u)) = 0 :=
    coupledR9_orth_BA isB_xiB (heisBaseJ_isA (isA_vA u))
  fin_cases i <;> fin_cases j <;>
    simp only [coupledXi0, coupledU0, coupledV0, map_add, map_sub, map_smul,
      heisBaseMetric_add_left, heisBaseMetric_add_right, heisBaseMetric_sub_right,
      heisBaseMetric_smul_left, heisBaseMetric_smul_right, coupledR9_xiA_J_uA hu,
      coupledR9_xiB_J_uB, coupledR9_xiA_J_vA hu, coupledR9_xiB_J_vB, hAB1, hAB2, hBA1, hBA2] <;>
    norm_num

private lemma coupledR9_hu0_u0 (i j : Fin 2) {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    heisBaseMetric 4 signR9_4 (coupledU0 i u) (coupledU0 j u) = 0 := by
  have h01 : heisBaseMetric 4 signR9_4 (coupledUA u) coupledUB = 0 :=
    coupledR9_orth_AB (isA_uA u) isB_uB
  have h02 : heisBaseMetric 4 signR9_4 (coupledUA u) coupledVB = 0 :=
    coupledR9_orth_AB (isA_uA u) isB_vB
  have h10 : heisBaseMetric 4 signR9_4 coupledUB (coupledUA u) = 0 :=
    coupledR9_orth_BA isB_uB (isA_uA u)
  have h12 : heisBaseMetric 4 signR9_4 coupledUB (coupledVA u) = 0 :=
    coupledR9_orth_BA isB_uB (isA_vA u)
  have h20 : heisBaseMetric 4 signR9_4 (coupledVA u) coupledUB = 0 :=
    coupledR9_orth_AB (isA_vA u) isB_uB
  have h21 : heisBaseMetric 4 signR9_4 (coupledVA u) (coupledUA u) = 1 := by
    rw [heisBaseMetric_comm]; exact coupledR9_uA_vA hu
  have h23 : heisBaseMetric 4 signR9_4 (coupledVA u) coupledVB = 0 :=
    coupledR9_orth_AB (isA_vA u) isB_vB
  have h30 : heisBaseMetric 4 signR9_4 coupledVB (coupledUA u) = 0 :=
    coupledR9_orth_BA isB_vB (isA_uA u)
  have h31 : heisBaseMetric 4 signR9_4 coupledVB coupledUB = 1 := by
    rw [heisBaseMetric_comm]; exact coupledR9_uB_vB
  have h32 : heisBaseMetric 4 signR9_4 coupledVB (coupledVA u) = 0 :=
    coupledR9_orth_BA isB_vB (isA_vA u)
  fin_cases i <;> fin_cases j <;>
    simp only [coupledU0, coupledV0, heisBaseMetric_add_left, heisBaseMetric_add_right,
      heisBaseMetric_sub_left, heisBaseMetric_sub_right, heisBaseMetric_smul_left,
      heisBaseMetric_smul_right, coupledR9_uA_uA hu, coupledR9_vA_vA hu, coupledR9_uA_vA hu,
      coupledR9_uB_uB, coupledR9_vB_vB, coupledR9_uB_vB, h01, h02, h10, h12, h20, h21, h23, h30,
      h31, h32] <;>
    ring

private lemma coupledR9_hu0_n0 (i j : Fin 2) (u : Euc 7) :
    heisBaseMetric 4 signR9_4 (coupledU0 i u) (heisBaseJ 4 (coupledU0 j u)) = 0 := by
  have hvA_JuA : heisBaseMetric 4 signR9_4 (coupledVA u) (heisBaseJ 4 (coupledUA u)) = 0 := by
    rw [heisBaseMetric_comm, heisBaseMetric_heisBaseJ_left, neg_eq_zero]
    exact coupledR9_uA_J_vA u
  have hvB_JuB : heisBaseMetric 4 signR9_4 coupledVB (heisBaseJ 4 coupledUB) = 0 := by
    rw [heisBaseMetric_comm, heisBaseMetric_heisBaseJ_left, neg_eq_zero]
    exact coupledR9_uB_J_vB
  have hAB1 : heisBaseMetric 4 signR9_4 (coupledUA u) (heisBaseJ 4 coupledUB) = 0 :=
    coupledR9_orth_AB (isA_uA u) (heisBaseJ_isB isB_uB)
  have hAB2 : heisBaseMetric 4 signR9_4 (coupledUA u) (heisBaseJ 4 coupledVB) = 0 :=
    coupledR9_orth_AB (isA_uA u) (heisBaseJ_isB isB_vB)
  have hAB3 : heisBaseMetric 4 signR9_4 (coupledVA u) (heisBaseJ 4 coupledUB) = 0 :=
    coupledR9_orth_AB (isA_vA u) (heisBaseJ_isB isB_uB)
  have hAB4 : heisBaseMetric 4 signR9_4 (coupledVA u) (heisBaseJ 4 coupledVB) = 0 :=
    coupledR9_orth_AB (isA_vA u) (heisBaseJ_isB isB_vB)
  have hBA1 : heisBaseMetric 4 signR9_4 coupledUB (heisBaseJ 4 (coupledUA u)) = 0 :=
    coupledR9_orth_BA isB_uB (heisBaseJ_isA (isA_uA u))
  have hBA2 : heisBaseMetric 4 signR9_4 coupledUB (heisBaseJ 4 (coupledVA u)) = 0 :=
    coupledR9_orth_BA isB_uB (heisBaseJ_isA (isA_vA u))
  have hBA3 : heisBaseMetric 4 signR9_4 coupledVB (heisBaseJ 4 (coupledUA u)) = 0 :=
    coupledR9_orth_BA isB_vB (heisBaseJ_isA (isA_uA u))
  have hBA4 : heisBaseMetric 4 signR9_4 coupledVB (heisBaseJ 4 (coupledVA u)) = 0 :=
    coupledR9_orth_BA isB_vB (heisBaseJ_isA (isA_vA u))
  fin_cases i <;> fin_cases j <;>
    simp only [coupledU0, coupledV0, map_add, map_sub, map_smul,
      heisBaseMetric_add_left, heisBaseMetric_add_right, heisBaseMetric_sub_left,
      heisBaseMetric_sub_right, heisBaseMetric_smul_left, heisBaseMetric_smul_right,
      heisBaseMetric_self_heisBaseJ, coupledR9_uA_J_vA u, coupledR9_uB_J_vB, hvA_JuA, hvB_JuB,
      hAB1, hAB2, hAB3, hAB4, hBA1, hBA2, hBA3, hBA4] <;>
    ring

private lemma coupledR9_hu0_iz (i : Fin 2) {u : Euc 7} (hu : u ∈ CoupledR9Domain) :
    fderiv ℝ (coupledU0 i) u (basisEuc 7 6) = 0 := by
  have hdiv6 :
      coupledDiv0DF u (basisEuc 7 6) = 0 ∧ coupledDiv1DF u (basisEuc 7 6) = 0 := by
    simp [coupledDiv0DF, coupledDiv1DF, coupledRhoDF]
  have hUA6 : fderiv ℝ coupledUA u (basisEuc 7 6) = 0 := by
    rw [(hasFDerivAt_coupledUA hu).fderiv]
    simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, hdiv6.1, hdiv6.2, mul_zero,
      zero_smul, add_zero]
  have hVA6 : fderiv ℝ coupledVA u (basisEuc 7 6) = 0 := by
    rw [(hasFDerivAt_coupledVA hu).fderiv]
    simp only [add_apply, smulRight_apply, neg_apply, hdiv6.1, hdiv6.2, neg_zero, zero_smul,
      add_zero]
  have hb6 : basisEuc 7 6 3 = 0 := by simp [basisEuc_apply]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [fderiv_coupledU0_0 hu, hUA6, hVA6, hb6]
    simp
  · rw [fderiv_coupledU0_1 hu, hUA6, hVA6, hb6]
    simp

/-! ### 2. Bundled `BoothbyWangCylinder 7 4 2` and Coupled Rank-2 Rigging in `ℝ⁹₄(-3)` -/

/-- Bundled `BoothbyWangCylinder 7 4 2` data for the coupled rank-`2` counterexample in
`heisenbergR9_4`. -/
def coupledR9Cyl : BoothbyWangCylinder 7 4 2 where
  hr := by norm_num
  hd := by norm_num
  hn := by norm_num
  iz := 6
  ε := signR9_4
  hε := signR9_4_sq
  hneg := signR9_4_neg
  U := CoupledR9Domain
  f₀ := coupledF0
  hf₀_smooth := by
    have heq : coupledF0 = fun x : Euc 7 ↦
        coupledR9Rho x • basisX0 4 0 + coordEuc 7 3 x • basisX0 4 1 +
          coordEuc 7 0 x • basisX0 4 2 + coordEuc 7 3 x • basisX0 4 3 +
          coordEuc 7 2 x • basisY0 4 0 + coordEuc 7 4 x • basisY0 4 1 +
          coordEuc 7 1 x • basisY0 4 2 + coordEuc 7 5 x • basisY0 4 3 := rfl
    rw [heq]
    exact (((((((contDiffOn_coupledR9Rho.smul contDiffOn_const).add
      ((coordEuc 7 3).contDiff.contDiffOn.smul contDiffOn_const)).add
      ((coordEuc 7 0).contDiff.contDiffOn.smul contDiffOn_const)).add
      ((coordEuc 7 3).contDiff.contDiffOn.smul contDiffOn_const)).add
      ((coordEuc 7 2).contDiff.contDiffOn.smul contDiffOn_const)).add
      ((coordEuc 7 4).contDiff.contDiffOn.smul contDiffOn_const)).add
      ((coordEuc 7 1).contDiff.contDiffOn.smul contDiffOn_const)).add
      ((coordEuc 7 5).contDiff.contDiffOn.smul contDiffOn_const)
  df₀ q := coupledDF0 q.1
  hdf₀ q := hasFDerivAt_coupledF0 q.2
  hdf₀_iz q := by simp [coupledDF0, coupledRhoDF]
  hdf₀_inj q v hv6 hdf := by
    have hx1 := congrArg (coordX0 4 1) hdf
    have hx2 := congrArg (coordX0 4 2) hdf
    have hy0 := congrArg (coordY0 4 0) hdf
    have hy1 := congrArg (coordY0 4 1) hdf
    have hy2 := congrArg (coordY0 4 2) hdf
    have hy3 := congrArg (coordY0 4 3) hdf
    change coordX0 4 1 (coupledDF0 q.1 v) = 0 at hx1
    change coordX0 4 2 (coupledDF0 q.1 v) = 0 at hx2
    change coordY0 4 0 (coupledDF0 q.1 v) = 0 at hy0
    change coordY0 4 1 (coupledDF0 q.1 v) = 0 at hy1
    change coordY0 4 2 (coupledDF0 q.1 v) = 0 at hy2
    change coordY0 4 3 (coupledDF0 q.1 v) = 0 at hy3
    rw [coupledDF0_apply] at hx1 hx2 hy0 hy1 hy2 hy3
    simp only [map_add, map_smul, coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0,
      coordY0_4_basisY0, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Fin.reduceEq,
      ↓reduceIte] at hx1 hx2 hy0 hy1 hy2 hy3
    ext k
    fin_cases k <;> simp [hx1, hx2, hy0, hy1, hy2, hy3, hv6]
  wXi := coupledWXi
  xi0 := coupledXi0
  wV := coupledWV
  wU := coupledWU
  u0 := coupledU0
  hwXi_smooth i := by
    have hA : ContDiffOn ℝ ∞ coupledWXiA CoupledR9Domain :=
      (contDiffOn_coupledDiv0.smul contDiffOn_const).add
        (contDiffOn_coupledDiv1.smul contDiffOn_const)
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact ((contDiffOn_const (c := (3 / 5 : ℝ))).smul hA).add
        (contDiffOn_const (c := (4 / 5 : ℝ) • coupledWXiB))
    · refine ((contDiffOn_const (c := -(4 / 5 : ℝ))).smul hA).add
        (contDiffOn_const (c := (3 / 5 : ℝ) • coupledWXiB)) |>.congr fun x _ ↦ ?_
      simp [coupledWXi, neg_smul]
  hxi0_smooth i := by
    have hA : ContDiffOn ℝ ∞ coupledXiA CoupledR9Domain :=
      (contDiffOn_const.add (contDiffOn_coupledDiv0.smul contDiffOn_const)).add
        (contDiffOn_coupledDiv1.smul contDiffOn_const)
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact ((contDiffOn_const (c := (3 / 5 : ℝ))).smul hA).add
        (contDiffOn_const (c := (4 / 5 : ℝ) • coupledXiB))
    · refine ((contDiffOn_const (c := -(4 / 5 : ℝ))).smul hA).add
        (contDiffOn_const (c := (3 / 5 : ℝ) • coupledXiB)) |>.congr fun x _ ↦ ?_
      simp [coupledXi0, neg_smul]
  hwV_smooth i := by
    have hneg1 : ContDiffOn ℝ ∞ (fun u : Euc 7 ↦ -u 1 / coupledR9Rho u) CoupledR9Domain :=
      contDiffOn_coupledDiv1.neg.congr fun x _ ↦ by ring
    have hA : ContDiffOn ℝ ∞ coupledWVA CoupledR9Domain :=
      ((hneg1.smul contDiffOn_const).add
        (contDiffOn_coupledDiv0.smul contDiffOn_const)).add contDiffOn_const
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact ((contDiffOn_const (c := (3 / 5 : ℝ))).smul hA).add
        (contDiffOn_const (c := (4 / 5 : ℝ) • coupledWVB))
    · refine ((contDiffOn_const (c := -(4 / 5 : ℝ))).smul hA).add
        (contDiffOn_const (c := (3 / 5 : ℝ) • coupledWVB)) |>.congr fun x _ ↦ ?_
      simp [coupledWV, neg_smul]
  hwU_smooth i := by
    have hneg1 : ContDiffOn ℝ ∞ (fun u : Euc 7 ↦ -u 1 / coupledR9Rho u) CoupledR9Domain :=
      contDiffOn_coupledDiv1.neg.congr fun x _ ↦ by ring
    have hVA : ContDiffOn ℝ ∞ coupledWVA CoupledR9Domain :=
      ((hneg1.smul contDiffOn_const).add
        (contDiffOn_coupledDiv0.smul contDiffOn_const)).add contDiffOn_const
    have hV0 : ContDiffOn ℝ ∞ (coupledWV 0) CoupledR9Domain :=
      ((contDiffOn_const (c := (3 / 5 : ℝ))).smul hVA).add
        (contDiffOn_const (c := (4 / 5 : ℝ) • coupledWVB))
    have hV1 : ContDiffOn ℝ ∞ (coupledWV 1) CoupledR9Domain :=
      (((contDiffOn_const (c := -(4 / 5 : ℝ))).smul hVA).add
        (contDiffOn_const (c := (3 / 5 : ℝ) • coupledWVB))).congr fun x _ ↦ by
        simp [coupledWV, neg_smul]
    have hUA : ContDiffOn ℝ ∞ coupledWUA CoupledR9Domain := by
      have h1 : ContDiffOn ℝ ∞ (fun u : Euc 7 ↦ -2 * u 1 / coupledR9Rho u) CoupledR9Domain :=
        ((contDiffOn_const (c := (-2 : ℝ))).mul contDiffOn_coupledDiv1).congr
          fun x _ ↦ by ring
      have h2 : ContDiffOn ℝ ∞ (fun u : Euc 7 ↦ 2 * u 0 / coupledR9Rho u) CoupledR9Domain :=
        ((contDiffOn_const (c := (2 : ℝ))).mul contDiffOn_coupledDiv0).congr
          fun x _ ↦ by ring
      exact ((h1.smul contDiffOn_const).add (h2.smul contDiffOn_const)).add contDiffOn_const
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact (((contDiffOn_const (c := (3 / 5 : ℝ))).smul hUA).add
        (contDiffOn_const (c := (4 / 5 : ℝ) • coupledWUB))).add
        ((coordEuc 7 3).contDiff.contDiffOn.smul hV1)
    · refine ((((contDiffOn_const (c := -(4 / 5 : ℝ))).smul hUA).add
        (contDiffOn_const (c := (3 / 5 : ℝ) • coupledWUB))).sub
        ((coordEuc 7 3).contDiff.contDiffOn.smul hV0)).congr fun x _ ↦ ?_
      simp [coupledWU, neg_smul]
  hu0_smooth i := by
    have hneg1 : ContDiffOn ℝ ∞ (fun u : Euc 7 ↦ -u 1 / coupledR9Rho u) CoupledR9Domain :=
      contDiffOn_coupledDiv1.neg.congr fun x _ ↦ by ring
    have hVA : ContDiffOn ℝ ∞ coupledVA CoupledR9Domain :=
      ((hneg1.smul contDiffOn_const).add contDiffOn_const).add
        (contDiffOn_coupledDiv0.smul contDiffOn_const)
    have hV0 : ContDiffOn ℝ ∞ (coupledV0 0) CoupledR9Domain :=
      ((contDiffOn_const (c := (3 / 5 : ℝ))).smul hVA).add
        (contDiffOn_const (c := (4 / 5 : ℝ) • coupledVB))
    have hV1 : ContDiffOn ℝ ∞ (coupledV0 1) CoupledR9Domain :=
      (((contDiffOn_const (c := -(4 / 5 : ℝ))).smul hVA).add
        (contDiffOn_const (c := (3 / 5 : ℝ) • coupledVB))).congr fun x _ ↦ by
        simp [coupledV0, neg_smul]
    have hUA : ContDiffOn ℝ ∞ coupledUA CoupledR9Domain := by
      have h1 : ContDiffOn ℝ ∞ (fun u : Euc 7 ↦ -2 * u 1 / coupledR9Rho u) CoupledR9Domain :=
        ((contDiffOn_const (c := (-2 : ℝ))).mul contDiffOn_coupledDiv1).congr
          fun x _ ↦ by ring
      have h2 : ContDiffOn ℝ ∞ (fun u : Euc 7 ↦ 2 * u 0 / coupledR9Rho u) CoupledR9Domain :=
        ((contDiffOn_const (c := (2 : ℝ))).mul contDiffOn_coupledDiv0).congr
          fun x _ ↦ by ring
      exact ((h1.smul contDiffOn_const).add contDiffOn_const).add (h2.smul contDiffOn_const)
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact (((contDiffOn_const (c := (3 / 5 : ℝ))).smul hUA).add
        (contDiffOn_const (c := (4 / 5 : ℝ) • coupledUB))).add
        ((coordEuc 7 3).contDiff.contDiffOn.smul hV1)
    · refine ((((contDiffOn_const (c := -(4 / 5 : ℝ))).smul hUA).add
        (contDiffOn_const (c := (3 / 5 : ℝ) • coupledUB))).sub
        ((coordEuc 7 3).contDiff.contDiffOn.smul hV0)).congr fun x _ ↦ ?_
      simp [coupledU0, neg_smul]
  hwXi_iz i q := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [coupledWXi, coupledWXiA, coupledWXiB]
  hwV_iz i q := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [coupledWV, coupledWVA, coupledWVB]
  hwU_iz i q := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
      simp [coupledWU, coupledWUA, coupledWUB, coupledWV, coupledWVA, coupledWVB]
  hdf₀_wXi i q := by
    have hrho := (coupledR9Rho_pos q.2).ne'
    have hsq := coupledR9Rho_sq q.1
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
    · change coupledDF0 q.1 (coupledWXi _ q.1) = coupledXi0 _ q.1
      rw [coupledDF0_apply]
      refine heisBaseVec_ext (fun a ↦ ?_) (fun a ↦ ?_)
      · simp only [coupledWXi, coupledWXiA, coupledWXiB, coupledXi0, coupledXiA, coupledXiB,
          map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, basisEuc_apply,
          coordX0_4_basisX0, coordX0_4_basisY0, smul_eq_mul]
        fin_cases a <;>
          simp only [Fin.isValue, Fin.reduceEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero, zero_add]
        field_simp [hrho]; linarith [hsq]
      · simp only [coupledWXi, coupledWXiA, coupledWXiB, coupledXi0, coupledXiA, coupledXiB,
          map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, basisEuc_apply,
          coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul]
        fin_cases a <;> simp
  hdf₀_wV i q := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
    · change coupledDF0 q.1 (coupledWV _ q.1) = -heisBaseJ 4 (coupledXi0 _ q.1)
      rw [coupledDF0_apply]
      refine heisBaseVec_ext (fun a ↦ ?_) (fun a ↦ ?_) <;>
        simp only [coupledWV, coupledWVA, coupledWVB, coupledXi0, coupledXiA, coupledXiB,
          map_add, map_smul, map_neg, PiLp.add_apply, PiLp.smul_apply, basisEuc_apply,
          heisBaseJ_4_basisX0, heisBaseJ_4_basisY0, coordX0_4_basisX0, coordX0_4_basisY0,
          coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul] <;>
        fin_cases a <;> simp <;> ring
  hdf₀_wU i q := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
    · change coupledDF0 q.1 (coupledWU _ q.1) = coupledU0 _ q.1
      rw [coupledDF0_apply]
      refine heisBaseVec_ext (fun a ↦ ?_) (fun a ↦ ?_)
      · simp only [coupledWU, coupledWUA, coupledWUB, coupledWV, coupledWVA, coupledWVB,
          coupledU0, coupledUA, coupledUB, coupledV0, coupledVA, coupledVB, map_add, map_sub,
          map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, basisEuc_apply,
          coordX0_4_basisX0, coordX0_4_basisY0, smul_eq_mul]
        fin_cases a <;> simp; ring
      · simp only [coupledWU, coupledWUA, coupledWUB, coupledWV, coupledWVA, coupledWVB,
          coupledU0, coupledUA, coupledUB, coupledV0, coupledVA, coupledVB, map_add, map_sub,
          map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, basisEuc_apply,
          coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul]
        fin_cases a <;> simp
  hxi0_rad i q v _ := by
    have hrho := (coupledR9Rho_pos q.2).ne'
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
    · change heisBaseMetric 4 signR9_4 (coupledXi0 _ q.1) (coupledDF0 q.1 v) = 0
      rw [coupledDF0_apply, heisBaseMetric_r9_eq]
      simp only [coupledXi0, coupledXiA, coupledXiB, map_add, map_smul, coordX0_4_basisX0,
        coordX0_4_basisY0, coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      field_simp [hrho]; ring
  hxi0_n0 i j q := coupledR9_hxi0_n0 i j q.2
  hu0_u0 i j q := coupledR9_hu0_u0 i j q.2
  hu0_n0 i j q := coupledR9_hu0_n0 i j q.1
  hxi0_iz i q := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [fderiv_coupledXi0_0 q.2, fderiv_coupledXiA_apply q.2]
      simp [coupledDiv0DF, coupledDiv1DF, coupledRhoDF]
    · rw [fderiv_coupledXi0_1 q.2, fderiv_coupledXiA_apply q.2]
      simp [coupledDiv0DF, coupledDiv1DF, coupledRhoDF]
  hu0_iz i q := coupledR9_hu0_iz i q.2

/-- Smooth immersion of `CoupledR9Domain` into `ℝ⁹₄(-3)` (`heisenbergR9_4`). -/
def coupledR9Map : C^∞⟮𝓡 7, CoupledR9Domain; 𝓡 9, Euc 9⟯ := cylMap coupledR9Cyl

private lemma coupledR9Map_def : coupledR9Map = cylMap coupledR9Cyl := by rfl

/-- `coupledR9Map` is a `C^∞` immersion. -/
theorem isImmersion_coupledR9Map : Manifold.IsImmersion (𝓡 7) (𝓡 9) ∞ coupledR9Map :=
  isImmersion_cylMap coupledR9Cyl

/-- Contact coisotropic `2`-null rigging on `CoupledR9Domain` inside `heisenbergR9_4`. -/
def coupledR9Rigging :
    ContactCoisotropicRigging (I := 𝓡 7) (M := CoupledR9Domain) heisenbergR9_4 2 :=
  cylRigging coupledR9Cyl

private lemma coupledR9Rigging_def : coupledR9Rigging = cylRigging coupledR9Cyl := by rfl

/-- Positive smooth conformal factors `φ₀(q) = 2 - (4 / 3) u₃` and `φ₁(q) = 2 + (3 / 4) u₃` on
`CoupledR9Domain`. -/
def coupledR9Phi : Fin 2 → CoupledR9Domain → ℝ
  | 0, q => 2 - (4 / 3 : ℝ) * q.1 3
  | 1, q => 2 + (3 / 4 : ℝ) * q.1 3

@[simp] theorem coupledR9Phi_zero (q : CoupledR9Domain) :
    coupledR9Phi 0 q = 2 - (4 / 3 : ℝ) * q.1 3 := by rfl

@[simp] theorem coupledR9Phi_one (q : CoupledR9Domain) :
    coupledR9Phi 1 q = 2 + (3 / 4 : ℝ) * q.1 3 := by rfl

/-- Positivity `0 < coupledR9Phi i q` everywhere on `CoupledR9Domain`. -/
theorem coupledR9Phi_pos (i : Fin 2) (q : CoupledR9Domain) : 0 < coupledR9Phi i q := by
  have h1 : -1 < q.1 3 := q.2.2.1
  have h2 : q.1 3 < 1 := q.2.2.2
  fin_cases i <;> simp <;> linarith

/-! ### 3. Contact Screen Conformality and Curvature Evaluations -/

private lemma fderiv_coupledXi0_wXi {u : Euc 7} (hu : u ∈ CoupledR9Domain) (i j : Fin 2) :
    fderiv ℝ (coupledXi0 i) u (coupledWXi j u) = 0 := by
  have hd := coupledDiv_wXi hu j
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [fderiv_coupledXi0_0 hu, fderiv_coupledXiA_apply hu, hd.1, hd.2]; simp
  · rw [fderiv_coupledXi0_1 hu, fderiv_coupledXiA_apply hu, hd.1, hd.2]; simp

private lemma fderiv_coupledU0_wXi {u : Euc 7} (hu : u ∈ CoupledR9Domain) (i j : Fin 2) :
    fderiv ℝ (coupledU0 i) u (coupledWXi j u) =
      match i with
      | 0 => (coupledWXi j u 3) • coupledV0 1 u
      | 1 => -(coupledWXi j u 3) • coupledV0 0 u := by
  have hd := coupledDiv_wXi hu j
  have hUA : fderiv ℝ coupledUA u (coupledWXi j u) = 0 := by
    rw [(hasFDerivAt_coupledUA hu).fderiv]; simp [hd.1, hd.2]
  have hVA : fderiv ℝ coupledVA u (coupledWXi j u) = 0 := by
    rw [(hasFDerivAt_coupledVA hu).fderiv]; simp [hd.1, hd.2]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [fderiv_coupledU0_0 hu, hUA, hVA, smul_zero, smul_zero, add_zero, zero_add]
  · rw [fderiv_coupledU0_1 hu, hUA, hVA, smul_zero, smul_zero, sub_zero, zero_sub]
    simp [neg_smul]

/-- `coupledR9Rigging` is contact screen conformal with positive smooth conformal factors
`coupledR9Phi`. -/
theorem isContactScreenConformalWith_coupledR9 :
    coupledR9Rigging.IsContactScreenConformalWith coupledR9Phi := by
  rw [coupledR9Rigging_def]
  refine isContactScreenConformalWith_cylRigging coupledR9Cyl (φ := coupledR9Phi)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · have hraw : ContDiff ℝ ∞ (fun x : Euc 7 ↦ 2 - (4 / 3 : ℝ) * coordEuc 7 3 x) :=
        contDiff_const.sub (contDiff_const.mul (coordEuc 7 3).contDiff)
      exact hraw.contMDiff.comp contMDiff_subtype_val
    · have hraw : ContDiff ℝ ∞ (fun x : Euc 7 ↦ 2 + (3 / 4 : ℝ) * coordEuc 7 3 x) :=
        contDiff_const.add (contDiff_const.mul (coordEuc 7 3).contDiff)
      exact hraw.contMDiff.comp contMDiff_subtype_val
  · intro i b q A
    have hq : q.1 ∈ CoupledR9Domain := q.2
    have hrad : ∀ v : Euc 7,
        heisBaseMetric 4 signR9_4 (fderiv ℝ coupledXiA q.1 v) (coupledXi0 b q.1) = 0 := by
      intro v
      have hrho := (coupledR9Rho_pos hq).ne'
      have hsq := coupledR9Rho_sq q.1
      rw [fderiv_coupledXiA_apply hq, heisBaseMetric_r9_eq]
      fin_cases b <;> dsimp only <;>
      · simp only [coupledXi0, coupledXiA, coupledXiB, coupledDiv0DF, coupledDiv1DF,
          coupledRhoDF, add_apply, sub_apply, smul_apply, coordEuc_apply, map_add, map_smul,
          coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0, coordY0_4_basisY0, smul_eq_mul,
          mul_one, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        field_simp [hrho]; ring_nf; rw [hsq]; ring
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · change heisBaseMetric 4 signR9_4 (fderiv ℝ (coupledXi0 0) q.1 _) (coupledXi0 b q.1) = 0
      rw [fderiv_coupledXi0_0 hq, heisBaseMetric_smul_left, hrad, mul_zero]
    · change heisBaseMetric 4 signR9_4 (fderiv ℝ (coupledXi0 1) q.1 _) (coupledXi0 b q.1) = 0
      rw [fderiv_coupledXi0_1 hq, heisBaseMetric_smul_left, hrad, mul_zero]
  · intro i a b q
    have hq : q.1 ∈ CoupledR9Domain := q.2
    change heisBaseMetric 4 signR9_4
        (heisBaseJ 4 (fderiv ℝ (coupledU0 i) q.1 (coupledWXi a q.1)))
        (cylV0 coupledR9Cyl b q.1) =
      coupledR9Phi i q *
        heisBaseMetric 4 signR9_4 (fderiv ℝ (coupledXi0 i) q.1 (coupledWXi a q.1))
          (cylV0 coupledR9Cyl b q.1)
    rw [fderiv_coupledXi0_wXi hq, heisBaseMetric_zero_left, mul_zero, fderiv_coupledU0_wXi hq]
    have hJ (k : Fin 2) : heisBaseJ 4 (coupledV0 k q.1) = coupledXi0 k q.1 := by
      rw [coupledV0_eq_neg_heisBaseJ_xi0, map_neg, heisBaseJ_apply_heisBaseJ, neg_neg]
    have hxiV (k : Fin 2) :
        heisBaseMetric 4 signR9_4 (coupledXi0 k q.1) (cylV0 coupledR9Cyl b q.1) = 0 := by
      have hw := coupledR9Cyl.hxi0_rad k q (coupledWV b q.1) (coupledR9Cyl.hwV_iz b q)
      change heisBaseMetric 4 signR9_4 (coupledR9Cyl.xi0 k q.1)
        (coupledR9Cyl.df₀ q (coupledR9Cyl.wV b q.1)) = 0 at hw
      rwa [coupledR9Cyl.hdf₀_wV b q] at hw
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · dsimp only; rw [map_smul, heisBaseMetric_smul_left, hJ 1, hxiV 1, mul_zero]
    · dsimp only; rw [map_smul, heisBaseMetric_smul_left, hJ 0, hxiV 0, mul_zero]
  · intro i a b q
    have hq : q.1 ∈ CoupledR9Domain := q.2
    change heisBaseMetric 4 signR9_4
        (heisBaseJ 4 (fderiv ℝ (coupledU0 i) q.1 (coupledWXi a q.1)))
        (coupledU0 b q.1) =
      coupledR9Phi i q *
        heisBaseMetric 4 signR9_4 (fderiv ℝ (coupledXi0 i) q.1 (coupledWXi a q.1))
          (coupledU0 b q.1)
    rw [fderiv_coupledXi0_wXi hq, heisBaseMetric_zero_left, mul_zero, fderiv_coupledU0_wXi hq]
    have hJ (k : Fin 2) : heisBaseJ 4 (coupledV0 k q.1) = coupledXi0 k q.1 := by
      rw [coupledV0_eq_neg_heisBaseJ_xi0, map_neg, heisBaseJ_apply_heisBaseJ, neg_neg]
    have hxiU (k : Fin 2) :
        heisBaseMetric 4 signR9_4 (coupledXi0 k q.1) (coupledU0 b q.1) = 0 := by
      have hw := coupledR9Cyl.hxi0_rad k q (coupledWU b q.1) (coupledR9Cyl.hwU_iz b q)
      change heisBaseMetric 4 signR9_4 (coupledR9Cyl.xi0 k q.1)
        (coupledR9Cyl.df₀ q (coupledR9Cyl.wU b q.1)) = 0 at hw
      rwa [coupledR9Cyl.hdf₀_wU b q] at hw
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · dsimp only; rw [map_smul, heisBaseMetric_smul_left, hJ 1, hxiU 1, mul_zero]
    · dsimp only; rw [map_smul, heisBaseMetric_smul_left, hJ 0, hxiU 0, mul_zero]
  · intro i a q
    have hq : q.1 ∈ CoupledR9Domain := q.2
    have hv3 : coupledWV a q.1 3 = 0 := by
      fin_cases a <;> simp [coupledWV, coupledWVA, coupledWVB]
    change heisBaseJ 4 (fderiv ℝ (coupledU0 i) q.1 (coupledWV a q.1)) =
      coupledR9Phi i q • fderiv ℝ (coupledXi0 i) q.1 (coupledWV a q.1)
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [fderiv_coupledU0_0 hq, hv3, zero_smul, add_zero, fderiv_coupledXi0_0 hq,
        map_add, map_smul, map_smul, heisBaseJ_4_fderiv_coupledUA hq,
        heisBaseJ_4_fderiv_coupledVA hq]
      dsimp only [coupledR9Phi]
      simp only [smul_smul]
      rw [← add_smul]
      congr 1; ring
    · rw [fderiv_coupledU0_1 hq, hv3, zero_smul, sub_zero, fderiv_coupledXi0_1 hq,
        map_sub, map_smul, map_smul, heisBaseJ_4_fderiv_coupledUA hq,
        heisBaseJ_4_fderiv_coupledVA hq]
      dsimp only [coupledR9Phi]
      simp only [smul_smul]
      rw [← sub_smul]
      congr 1; ring
  · intro i a q
    have hq : q.1 ∈ CoupledR9Domain := q.2
    have hv3 : coupledWU a q.1 3 = 0 := by
      fin_cases a <;> simp [coupledWU, coupledWUA, coupledWUB, coupledWV, coupledWVA, coupledWVB]
    change heisBaseJ 4 (fderiv ℝ (coupledU0 i) q.1 (coupledWU a q.1)) =
      coupledR9Phi i q • fderiv ℝ (coupledXi0 i) q.1 (coupledWU a q.1)
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [fderiv_coupledU0_0 hq, hv3, zero_smul, add_zero, fderiv_coupledXi0_0 hq,
        map_add, map_smul, map_smul, heisBaseJ_4_fderiv_coupledUA hq,
        heisBaseJ_4_fderiv_coupledVA hq]
      dsimp only [coupledR9Phi]
      simp only [smul_smul]
      rw [← add_smul]
      congr 1; ring
    · rw [fderiv_coupledU0_1 hq, hv3, zero_smul, sub_zero, fderiv_coupledXi0_1 hq,
        map_sub, map_smul, map_smul, heisBaseJ_4_fderiv_coupledUA hq,
        heisBaseJ_4_fderiv_coupledVA hq]
      dsimp only [coupledR9Phi]
      simp only [smul_smul]
      rw [← sub_smul]
      congr 1; ring

/-- `coupledR9Rigging` is contact screen conformal (`IsContactScreenConformal`). -/
theorem isContactScreenConformal_coupledR9 : coupledR9Rigging.IsContactScreenConformal :=
  coupledR9Rigging.isContactScreenConformal_iff.mpr
    ⟨coupledR9Phi, isContactScreenConformalWith_coupledR9⟩

private lemma coupledR9_nullSecondFundForm_aux (k l : Fin 2) (q : coupledR9Cyl.U) :
    (cylRigging coupledR9Cyl).nullSecondFundForm k q
        ((cylRigging coupledR9Cyl).V l q) ((cylRigging coupledR9Cyl).U l q) =
      -heisBaseMetric 4 signR9_4 (fderiv ℝ (coupledXi0 k) q.1 (coupledWV l q.1))
        (coupledU0 l q.1) := by
  rw [cylRigging_V, cylRigging_U,
    cylRigging_nullSecondFundForm_of_horiz coupledR9Cyl k q (mfderiv_cylDomV coupledR9Cyl l q)
      (mfderiv_cylDomU coupledR9Cyl l q)]
  have hof : ofTangOpen (cylDomV coupledR9Cyl l q) =
      cylLiftDom coupledR9Cyl (coupledR9Cyl.wV l) (cylV0 coupledR9Cyl l) q.1 := rfl
  rw [hof, fderiv_xi0_cylLiftDom coupledR9Cyl k q (coupledR9Cyl.wV l) (cylV0 coupledR9Cyl l)]
  rfl

/-- Exact formula `h^l_0(V_0, U_0) = -9 (3 - 2 u₃) / (250 √(u₀² + u₁²))`. -/
theorem coupledR9_nullSecondFundForm_0_V0_U0 (q : CoupledR9Domain) :
    coupledR9Rigging.nullSecondFundForm 0 q
        (coupledR9Rigging.V 0 q) (coupledR9Rigging.U 0 q) =
      -(9 * (3 - 2 * q.1 3)) / (250 * coupledR9Rho q.1) := by
  let q' : coupledR9Cyl.U := ⟨q.1, q.2⟩
  have h : (cylRigging coupledR9Cyl).nullSecondFundForm 0 q'
      ((cylRigging coupledR9Cyl).V 0 q') ((cylRigging coupledR9Cyl).U 0 q') =
      -(9 * (3 - 2 * q'.1 3)) / (250 * coupledR9Rho q'.1) := by
    have hq : q'.1 ∈ CoupledR9Domain := q.2
    have hS := (coupledR9_radSq_pos hq).ne'
    have hrho := (coupledR9Rho_pos hq).ne'
    have hd := coupledDiv_wV_0 hq
    rw [coupledR9_nullSecondFundForm_aux 0 0 q', fderiv_coupledXi0_0 hq,
      fderiv_coupledXiA_apply hq, hd.1, hd.2, heisBaseMetric_def, Fin.sum_univ_four]
    simp only [← coordX0_apply, ← coordY0_apply, signR9_4_0, signR9_4_1, signR9_4_2, signR9_4_3,
      coupledU0, coupledUA, coupledUB, coupledV0, coupledVA, coupledVB, map_add,
      map_smul, coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0,
      coordY0_4_basisY0, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
    field_simp [hS, hrho]; ring
  exact h

/-- Exact formula `h^l_1(V_0, U_0) = 6 (3 - 2 u₃) / (125 √(u₀² + u₁²))`. -/
theorem coupledR9_nullSecondFundForm_1_V0_U0 (q : CoupledR9Domain) :
    coupledR9Rigging.nullSecondFundForm 1 q
        (coupledR9Rigging.V 0 q) (coupledR9Rigging.U 0 q) =
      6 * (3 - 2 * q.1 3) / (125 * coupledR9Rho q.1) := by
  let q' : coupledR9Cyl.U := ⟨q.1, q.2⟩
  have h : (cylRigging coupledR9Cyl).nullSecondFundForm 1 q'
      ((cylRigging coupledR9Cyl).V 0 q') ((cylRigging coupledR9Cyl).U 0 q') =
      6 * (3 - 2 * q'.1 3) / (125 * coupledR9Rho q'.1) := by
    have hq : q'.1 ∈ CoupledR9Domain := q.2
    have hS := (coupledR9_radSq_pos hq).ne'
    have hrho := (coupledR9Rho_pos hq).ne'
    have hd := coupledDiv_wV_0 hq
    rw [coupledR9_nullSecondFundForm_aux 1 0 q', fderiv_coupledXi0_1 hq,
      fderiv_coupledXiA_apply hq, hd.1, hd.2, heisBaseMetric_def, Fin.sum_univ_four]
    simp only [← coordX0_apply, ← coordY0_apply, signR9_4_0, signR9_4_1, signR9_4_2, signR9_4_3,
      coupledU0, coupledUA, coupledUB, coupledV0, coupledVA, coupledVB, map_add,
      map_smul, coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0,
      coordY0_4_basisY0, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
    field_simp [hS, hrho]; ring
  exact h

/-- Exact formula `h^l_1(V_1, U_1) = 4 (3 u₃ + 8) / (125 √(u₀² + u₁²))`. -/
theorem coupledR9_nullSecondFundForm_1_V1_U1 (q : CoupledR9Domain) :
    coupledR9Rigging.nullSecondFundForm 1 q
        (coupledR9Rigging.V 1 q) (coupledR9Rigging.U 1 q) =
      4 * (3 * q.1 3 + 8) / (125 * coupledR9Rho q.1) := by
  let q' : coupledR9Cyl.U := ⟨q.1, q.2⟩
  have h : (cylRigging coupledR9Cyl).nullSecondFundForm 1 q'
      ((cylRigging coupledR9Cyl).V 1 q') ((cylRigging coupledR9Cyl).U 1 q') =
      4 * (3 * q'.1 3 + 8) / (125 * coupledR9Rho q'.1) := by
    have hq : q'.1 ∈ CoupledR9Domain := q.2
    have hS := (coupledR9_radSq_pos hq).ne'
    have hrho := (coupledR9Rho_pos hq).ne'
    have hd := coupledDiv_wV_1 hq
    rw [coupledR9_nullSecondFundForm_aux 1 1 q', fderiv_coupledXi0_1 hq,
      fderiv_coupledXiA_apply hq, hd.1, hd.2, heisBaseMetric_def, Fin.sum_univ_four]
    simp only [← coordX0_apply, ← coordY0_apply, signR9_4_0, signR9_4_1, signR9_4_2, signR9_4_3,
      coupledU0, coupledUA, coupledUB, coupledV0, coupledVA, coupledVB, map_add, map_sub,
      map_smul, coordX0_4_basisX0, coordX0_4_basisY0, coordY0_4_basisX0,
      coordY0_4_basisY0, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
    field_simp [hS, hrho]; ring
  exact h

/-- Everywhere non-vanishing of `h^l_i(V_i, U_i)` on `coupledR9Rigging`. -/
theorem coupledR9_nullSecondFundForm_ne_zero (i : Fin 2) (q : CoupledR9Domain) :
    coupledR9Rigging.nullSecondFundForm i q
      (coupledR9Rigging.V i q) (coupledR9Rigging.U i q) ≠ 0 := by
  have h1 : -1 < q.1 3 := q.2.2.1
  have h2 : q.1 3 < 1 := q.2.2.2
  have hrho : 0 < coupledR9Rho q.1 := coupledR9Rho_pos q.2
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [coupledR9_nullSecondFundForm_0_V0_U0]
    exact div_ne_zero (by linarith) (by positivity)
  · rw [coupledR9_nullSecondFundForm_1_V1_U1]
    exact div_ne_zero (by linarith) (by positivity)

/-- Everywhere non-vanishing of `h^*_i(V_i, U_i)` on `coupledR9Rigging`. -/
theorem coupledR9_screenSecondFundForm_ne_zero (i : Fin 2) (q : CoupledR9Domain) :
    coupledR9Rigging.screenSecondFundForm i q
      (coupledR9Rigging.V i q) (coupledR9Rigging.U i q) ≠ 0 := by
  have h := ((coupledR9Rigging.isContactScreenConformalWith_iff_expanded
      isIndefiniteSasakianSpaceForm_heisenbergR9_4.1.isIndefiniteSasakian coupledR9Phi).mp
      isContactScreenConformalWith_coupledR9).2 i q
    (coupledR9Rigging.V i q) (coupledR9Rigging.U i q)
  rw [coupledR9Rigging.screenSecondFundForm_screenProj_right, coupledR9Rigging.oneFormU_V,
    coupledR9Rigging.oneFormU_U, coupledR9Rigging.η_V, coupledR9Rigging.η_U] at h
  simp only [mul_zero, add_zero, sub_zero] at h
  rw [h]
  exact mul_ne_zero (coupledR9Phi_pos i q).ne' (coupledR9_nullSecondFundForm_ne_zero i q)

/-- Exact radical shape-operator pairing `θ_0(A_{N_k} ξ_0)` on `coupledR9Rigging`. -/
theorem coupledR9_oneFormTheta_nullShapeOp_0_0 (k : Fin 2) (q : CoupledR9Domain) :
    coupledR9Rigging.oneFormTheta 0 q
        (coupledR9Rigging.nullShapeOp k q (coupledR9Rigging.ξ 0 q)) =
      if k = 0 then 0 else (4 / 5 : ℝ) := by
  let q' : coupledR9Cyl.U := ⟨q.1, q.2⟩
  have h : (cylRigging coupledR9Cyl).oneFormTheta 0 q'
      ((cylRigging coupledR9Cyl).nullShapeOp k q' ((cylRigging coupledR9Cyl).ξ 0 q')) =
      if k = 0 then 0 else (4 / 5 : ℝ) := by
    have hq : q'.1 ∈ CoupledR9Domain := q.2
    rw [cylRigging_ξ,
      cylRigging_oneFormTheta_nullShapeOp_of_horiz coupledR9Cyl 0 k q'
        (mfderiv_cylDomXi coupledR9Cyl 0 q')]
    have hof : ofTangOpen (cylDomXi coupledR9Cyl 0 q') =
        cylLiftDom coupledR9Cyl (coupledR9Cyl.wXi 0) (coupledR9Cyl.xi0 0) q'.1 := rfl
    rw [hof, fderiv_u0_cylLiftDom coupledR9Cyl k q' (coupledR9Cyl.wXi 0) (coupledR9Cyl.xi0 0)]
    change -heisBaseMetric 4 signR9_4 (fderiv ℝ (coupledU0 k) q'.1 (coupledWXi 0 q'.1))
      (coupledU0 0 q'.1) = _
    rw [fderiv_coupledU0_wXi hq]
    have hw3 : coupledWXi 0 q'.1 3 = (4 / 5 : ℝ) := by
      simp [coupledWXi, coupledWXiA, coupledWXiB, basisEuc_apply]
    have hVU (a b : Fin 2) :
        heisBaseMetric 4 signR9_4 (coupledV0 a q'.1) (coupledU0 b q'.1) =
          if a = b then 1 else 0 := by
      rw [coupledV0_eq_neg_heisBaseJ_xi0, heisBaseMetric_neg_left, heisBaseMetric_heisBaseJ_left,
        neg_neg]
      exact coupledR9Cyl.hxi0_n0 a b q'
    fin_cases k
    · dsimp only; rw [heisBaseMetric_smul_left, hVU 1 0]; simp
    · dsimp only; rw [heisBaseMetric_smul_left, hVU 0 0]; simp [hw3]
  exact h

/-- Explicit non-zero evaluation of the unamended conformal-factor differential-equation left-hand
side at `coupledR9Point = (3, 4, 0, 0, 0, 0, 0)`: `conformalFactorDiffEqLHS = 72 / 3125 ≠ 0`. -/
theorem coupledR9_conformalFactorDiffEqLHS_point :
    coupledR9Rigging.conformalFactorDiffEqLHS coupledR9Phi 0 0 coupledR9Point = 72 / 3125 := by
  rw [coupledR9Rigging.conformalFactorDiffEqLHS_eq isIndefiniteSasakianSpaceForm_heisenbergR9_4.1
    isContactScreenConformalWith_coupledR9 0 0 coupledR9Point, Fin.sum_univ_two,
    coupledR9_oneFormTheta_nullShapeOp_0_0 0 coupledR9Point,
    coupledR9_oneFormTheta_nullShapeOp_0_0 1 coupledR9Point,
    coupledR9_nullSecondFundForm_1_V0_U0 coupledR9Point]
  have hrho : coupledR9Rho coupledR9Point.1 = 5 := by
    rw [coupledR9Rho_def]
    have h25 : (coupledR9Point.1 0) ^ 2 + (coupledR9Point.1 1) ^ 2 = 5 ^ 2 := by
      simp [coupledR9Point]; norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
  have h3 : coupledR9Point.1 3 = 0 := by simp [coupledR9Point]
  rw [hrho, h3]
  norm_num

/-- Counterexample showing that the unamended conformal-factor differential-equation left-hand
side `conformalFactorDiffEqLHS` can be nonzero for radical rank `r = 2` in `ℝ⁹₄(-3)` even when all
hypotheses (including positive conformal factors and everywhere non-vanishing `h^l_i, h^*_i`)
hold. -/
theorem counterexample_unamended_eq_3_8 :
    ∃ (C : ContactCoisotropicRigging (I := 𝓡 7) (M := CoupledR9Domain) heisenbergR9_4 2)
      (φ : Fin 2 → CoupledR9Domain → ℝ) (x : CoupledR9Domain),
      C.IsContactScreenConformalWith φ ∧
        (∀ i q, 0 < φ i q) ∧
        (∀ i q, C.nullSecondFundForm i q (C.V i q) (C.U i q) ≠ 0) ∧
        (∀ i q, C.screenSecondFundForm i q (C.V i q) (C.U i q) ≠ 0) ∧
        C.conformalFactorDiffEqLHS φ 0 0 x ≠ 0 :=
  ⟨coupledR9Rigging, coupledR9Phi, coupledR9Point,
    isContactScreenConformalWith_coupledR9, coupledR9Phi_pos,
    coupledR9_nullSecondFundForm_ne_zero, coupledR9_screenSecondFundForm_ne_zero,
    by rw [coupledR9_conformalFactorDiffEqLHS_point]; norm_num⟩

/-- Formal refutation of the universally quantified vanishing of `conformalFactorDiffEqLHS` across
arbitrary indefinite Sasakian space forms and contact screen conformal coisotropic `r`-null
submanifolds (even with positive conformal factors and non-vanishing `h^l_i, h^*_i`). -/
theorem not_forall_conformalFactorDiffEqLHS_eq_zero :
    ¬ ∀ {d m r : ℕ}
        {M : Type} [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
        {N : Type} [TopologicalSpace N] [T2Space N]
        [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
        {S : IndefiniteAlmostContactMetricStructure (𝓡 m) N} {c : ℝ},
        S.IsIndefiniteSasakianSpaceForm c →
        ∀ (C : ContactCoisotropicRigging (I := 𝓡 d) (M := M) S r)
          {φ : Fin r → M → ℝ},
          C.IsContactScreenConformalWith φ →
          (∀ i q, 0 < φ i q) →
          (∀ i q, C.nullSecondFundForm i q (C.V i q) (C.U i q) ≠ 0) →
          (∀ i q, C.screenSecondFundForm i q (C.V i q) (C.U i q) ≠ 0) →
          ∀ (i j : Fin r) (x : M),
          C.conformalFactorDiffEqLHS φ i j x = 0 := by
  intro hAll
  have h0 := hAll isIndefiniteSasakianSpaceForm_heisenbergR9_4.1 coupledR9Rigging
    isContactScreenConformalWith_coupledR9 coupledR9Phi_pos
    coupledR9_nullSecondFundForm_ne_zero coupledR9_screenSecondFundForm_ne_zero
    0 0 coupledR9Point
  rw [coupledR9_conformalFactorDiffEqLHS_point] at h0
  norm_num at h0

end Papers.arxiv_1911_02956

end
