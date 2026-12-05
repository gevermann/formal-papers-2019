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

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Curved Rank-1 Contact Screen Conformal Null Submanifold in `ℝ⁵₂(-3)`

Constructs an explicit, nonempty, non-totally-geodesic `4`-dimensional contact screen conformal
coisotropic `1`-null submanifold `ConeR5Domain` in the indefinite Heisenberg Sasakian space form
`ℝ⁵₂(-3)` (`heisenbergR5_2`) as the Boothby–Wang vertical cylinder over the null cone
`x₀ = √(x₁² + y₁²)` (`x₁ > 0`), with positive non-constant conformal factor
`φ₀(q) = 2 / (x₁² + y₁²)`, everywhere non-vanishing `h^l_0(V_0, U_0) = -1 / 2`, and everywhere
non-vanishing `h^*_0(V_0, U_0) = -1 / (x₁² + y₁²)`, formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_1911_02956.ConeR5Domain`, `coneR5Point`, `coneR5Rho`, `coneR5Cyl`, `coneR5Map`,
  `isImmersion_coneR5Map`, `curvedConeR5Rigging`: open domain, cylinder data, immersion, and
  coisotropic `1`-null rigging in `heisenbergR5_2`.
- `Papers.arxiv_1911_02956.coneR5Phi`, `coneR5Phi_pos`, `coneR5Phi_nonconstant`,
  `isContactScreenConformalWith_curvedConeR5`, `isContactScreenConformal_curvedConeR5`: contact
  screen conformality with positive non-constant conformal factor.
- `Papers.arxiv_1911_02956.curvedConeR5_nullSecondFundForm_V_U`,
  `curvedConeR5_screenSecondFundForm_V_U`, `exists_curved_contactScreenConformal_heisenbergR5_2`:
  non-vanishing curvature witness proving non-vacuity on genuinely curved rank-`1` geometry.

## Source correspondence

- `main.tex` (`arXiv:1911.02956v1`), Section 3, lines 208–221 (Definition 3.4, Eqs. (3.5)–(3.6)):
  curved rank-`1` witness in `ℝ⁵₂(-3)`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_02956

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

/-- Open parameter domain `{u ∈ Euc 4 | 0 < u 0}` for the vertical cylinder over the null cone
`x₀ = √(x₁² + y₁²)` (`x₁ > 0`). -/
def ConeR5Domain : Opens (Euc 4) :=
  ⟨{u | 0 < u 0}, isOpen_lt continuous_const (coordEuc 4 0).continuous⟩

@[simp] theorem mem_coneR5Domain_iff (u : Euc 4) : u ∈ ConeR5Domain ↔ 0 < u 0 := Iff.rfl

/-- Explicit point `(1, 0, 0, 0) ∈ ConeR5Domain`. -/
def coneR5Point : ConeR5Domain := ⟨WithLp.toLp 2 ![1, 0, 0, 0], by simp⟩

/-- `ConeR5Domain` is nonempty. -/
instance instNonemptyConeR5Domain : Nonempty ConeR5Domain := ⟨coneR5Point⟩

/-- Radial cone coordinate `√(u₀² + u₁²)` on `Euc 4`. -/
def coneR5Rho (u : Euc 4) : ℝ := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2)

theorem coneR5Rho_def (u : Euc 4) : coneR5Rho u = Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) := by rfl

private lemma coneR5_radSq_pos {u : Euc 4} (hu : u ∈ ConeR5Domain) :
    0 < (u 0) ^ 2 + (u 1) ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg _)

/-- Positivity of `coneR5Rho` on `ConeR5Domain`. -/
theorem coneR5Rho_pos {u : Euc 4} (hu : u ∈ ConeR5Domain) : 0 < coneR5Rho u :=
  Real.sqrt_pos.mpr (coneR5_radSq_pos hu)

@[simp] theorem coneR5Rho_sq (u : Euc 4) : coneR5Rho u ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma coordX0_2_basisX0 (a b : Fin 2) :
    coordX0 2 a (basisX0 2 b) = if a = b then 1 else 0 := coordX0_basisX0 2 a b

private lemma coordX0_2_basisY0 (a b : Fin 2) :
    coordX0 2 a (basisY0 2 b) = 0 := coordX0_basisY0 2 a b

private lemma coordY0_2_basisX0 (a b : Fin 2) :
    coordY0 2 a (basisX0 2 b) = 0 := coordY0_basisX0 2 a b

private lemma coordY0_2_basisY0 (a b : Fin 2) :
    coordY0 2 a (basisY0 2 b) = if a = b then 1 else 0 := coordY0_basisY0 2 a b

private lemma heisBaseJ_2_basisX0 (a : Fin 2) :
    heisBaseJ 2 (basisX0 2 a) = -basisY0 2 a := heisBaseJ_basisX0 2 a

private lemma heisBaseJ_2_basisY0 (a : Fin 2) :
    heisBaseJ 2 (basisY0 2 a) = basisX0 2 a := heisBaseJ_basisY0 2 a

@[simp] private lemma signR5_2_0 : signR5_2 0 = -1 := rfl
@[simp] private lemma signR5_2_1 : signR5_2 1 = 1 := rfl

private def coneR5F0 (u : Euc 4) : Euc (2 * 2) :=
  coneR5Rho u • basisX0 2 0 + u 0 • basisX0 2 1 + u 2 • basisY0 2 0 + u 1 • basisY0 2 1

private def coneR5RhoDF (u : Euc 4) : Euc 4 →L[ℝ] ℝ :=
  (u 0 / coneR5Rho u) • coordEuc 4 0 + (u 1 / coneR5Rho u) • coordEuc 4 1

private def coneR5DF0 (u : Euc 4) : Euc 4 →L[ℝ] Euc (2 * 2) :=
  (coneR5RhoDF u).smulRight (basisX0 2 0) + (coordEuc 4 0).smulRight (basisX0 2 1) +
    (coordEuc 4 2).smulRight (basisY0 2 0) + (coordEuc 4 1).smulRight (basisY0 2 1)

private def coneR5WXi : Fin 1 → Euc 4 → Euc 4
  | 0, u => u 0 • basisEuc 4 0 + u 1 • basisEuc 4 1

private def coneR5Xi0 : Fin 1 → Euc 4 → Euc (2 * 2)
  | 0, u => coneR5Rho u • basisX0 2 0 + u 0 • basisX0 2 1 + u 1 • basisY0 2 1

private def coneR5WV : Fin 1 → Euc 4 → Euc 4
  | 0, u => -u 1 • basisEuc 4 0 + u 0 • basisEuc 4 1 + coneR5Rho u • basisEuc 4 2

private def coneR5WU : Fin 1 → Euc 4 → Euc 4
  | 0, u =>
    (-2 * u 1 / ((u 0) ^ 2 + (u 1) ^ 2)) • basisEuc 4 0 +
      (2 * u 0 / ((u 0) ^ 2 + (u 1) ^ 2)) • basisEuc 4 1 +
      (-2 / coneR5Rho u) • basisEuc 4 2

private def coneR5U0 : Fin 1 → Euc 4 → Euc (2 * 2)
  | 0, u =>
    (-2 * u 1 / ((u 0) ^ 2 + (u 1) ^ 2)) • basisX0 2 1 +
      (-2 / coneR5Rho u) • basisY0 2 0 +
      (2 * u 0 / ((u 0) ^ 2 + (u 1) ^ 2)) • basisY0 2 1

private lemma contDiffOn_coneR5Rho : ContDiffOn ℝ ∞ coneR5Rho ConeR5Domain := by
  have hrad : ContDiff ℝ ∞ (fun u : Euc 4 ↦ (coordEuc 4 0 u) ^ 2 + (coordEuc 4 1 u) ^ 2) :=
    ((coordEuc 4 0).contDiff.pow 2).add ((coordEuc 4 1).contDiff.pow 2)
  exact ContDiffOn.sqrt hrad.contDiffOn fun u hu ↦ (coneR5_radSq_pos hu).ne'

private lemma hasFDerivAt_coneR5Rho {u : Euc 4} (hu : u ∈ ConeR5Domain) :
    HasFDerivAt coneR5Rho (coneR5RhoDF u) u := by
  have h1 := ((coordEuc 4 0).hasFDerivAt (x := u)).pow 2
  have h2 := ((coordEuc 4 1).hasFDerivAt (x := u)).pow 2
  refine ((h1.add h2).sqrt (coneR5_radSq_pos hu).ne').congr_fderiv ?_
  ext v
  simp only [coneR5RhoDF, Pi.add_apply, add_apply, smul_apply, coordEuc_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  rw [coneR5Rho_def]; ring

private lemma hasFDerivAt_coneR5F0 {u : Euc 4} (hu : u ∈ ConeR5Domain) :
    HasFDerivAt coneR5F0 (coneR5DF0 u) u := by
  have heq : coneR5F0 = fun x : Euc 4 ↦
      coneR5Rho x • basisX0 2 0 + coordEuc 4 0 x • basisX0 2 1 +
        coordEuc 4 2 x • basisY0 2 0 + coordEuc 4 1 x • basisY0 2 1 := rfl
  rw [heq]
  exact ((((hasFDerivAt_coneR5Rho hu).smul_const _).add
    ((coordEuc 4 0).hasFDerivAt.smul_const _)).add
    ((coordEuc 4 2).hasFDerivAt.smul_const _)).add
    ((coordEuc 4 1).hasFDerivAt.smul_const _)

private lemma contDiffOn_coneR5RadSqInv :
    ContDiffOn ℝ ∞ (fun u : Euc 4 ↦ ((u 0) ^ 2 + (u 1) ^ 2)⁻¹) ConeR5Domain :=
  ((((coordEuc 4 0).contDiff.pow 2).add ((coordEuc 4 1).contDiff.pow 2)).contDiffOn).inv
    fun _ hu ↦ (coneR5_radSq_pos hu).ne'

private lemma coneR5DF0_apply (u v : Euc 4) :
    coneR5DF0 u v =
      (u 0 / coneR5Rho u * v 0 + u 1 / coneR5Rho u * v 1) • basisX0 2 0 +
        v 0 • basisX0 2 1 + v 2 • basisY0 2 0 + v 1 • basisY0 2 1 := by
  simp [coneR5DF0, coneR5RhoDF, smul_eq_mul]

private lemma fderiv_coneR5Xi0 {u : Euc 4} (hu : u ∈ ConeR5Domain) (v : Euc 4) :
    fderiv ℝ (coneR5Xi0 0) u v =
      (u 0 / coneR5Rho u * v 0 + u 1 / coneR5Rho u * v 1) • basisX0 2 0 +
        v 0 • basisX0 2 1 + v 1 • basisY0 2 1 := by
  let L : Euc 4 →L[ℝ] Euc (2 * 2) :=
    (coneR5RhoDF u).smulRight (basisX0 2 0) + (coordEuc 4 0).smulRight (basisX0 2 1) +
      (coordEuc 4 1).smulRight (basisY0 2 1)
  have hd : HasFDerivAt (coneR5Xi0 0) L u :=
    (((hasFDerivAt_coneR5Rho hu).smul_const _).add
      ((coordEuc 4 0).hasFDerivAt.smul_const _)).add
      ((coordEuc 4 1).hasFDerivAt.smul_const _)
  rw [hd.fderiv]
  simp [L, coneR5RhoDF, smul_eq_mul]

private lemma hasFDerivAt_coneR5U0 {u : Euc 4} (hu : u ∈ ConeR5Domain) :
    let S := (u 0) ^ 2 + (u 1) ^ 2
    let dS : Euc 4 →L[ℝ] ℝ := (2 * u 0) • coordEuc 4 0 + (2 * u 1) • coordEuc 4 1
    let dInvS : Euc 4 →L[ℝ] ℝ := -(S ^ 2)⁻¹ • dS
    let dInvRho : Euc 4 →L[ℝ] ℝ := -(S)⁻¹ • coneR5RhoDF u
    let dc1 : Euc 4 →L[ℝ] ℝ := (-2 : ℝ) • (S⁻¹ • coordEuc 4 1 + u 1 • dInvS)
    let dc2 : Euc 4 →L[ℝ] ℝ := (-2 : ℝ) • dInvRho
    let dc3 : Euc 4 →L[ℝ] ℝ := (2 : ℝ) • (S⁻¹ • coordEuc 4 0 + u 0 • dInvS)
    HasFDerivAt (coneR5U0 0)
      (dc1.smulRight (basisX0 2 1) + dc2.smulRight (basisY0 2 0) + dc3.smulRight (basisY0 2 1))
      u := by
  intro S dS dInvS dInvRho dc1 dc2 dc3
  have hS : S ≠ 0 := (coneR5_radSq_pos hu).ne'
  have hrho : coneR5Rho u ≠ 0 := (coneR5Rho_pos hu).ne'
  have hd_S : HasFDerivAt (fun x : Euc 4 ↦ (x 0) ^ 2 + (x 1) ^ 2) dS u := by
    refine (((((coordEuc 4 0).hasFDerivAt (x := u)).pow 2).add
      (((coordEuc 4 1).hasFDerivAt (x := u)).pow 2))).congr_fderiv ?_
    ext v; simp [dS, nsmul_eq_mul]
  have hd_invS : HasFDerivAt (fun x : Euc 4 ↦ ((x 0) ^ 2 + (x 1) ^ 2)⁻¹) dInvS u := by
    refine ((hasFDerivAt_inv hS).comp u hd_S).congr_fderiv ?_
    ext v; simp [dInvS, S]; ring
  have hd_invRho : HasFDerivAt (fun x : Euc 4 ↦ (coneR5Rho x)⁻¹) dInvRho u := by
    refine ((hasFDerivAt_inv hrho).comp u (hasFDerivAt_coneR5Rho hu)).congr_fderiv ?_
    ext v; simp [dInvRho, S, ← coneR5Rho_sq u, sq]; ring
  have hd_c1 : HasFDerivAt (fun x : Euc 4 ↦ -2 * x 1 / ((x 0) ^ 2 + (x 1) ^ 2)) dc1 u := by
    have heq : (fun x : Euc 4 ↦ -2 * x 1 / ((x 0) ^ 2 + (x 1) ^ 2)) =
        fun x ↦ (-2 : ℝ) * (x 1 * ((x 0) ^ 2 + (x 1) ^ 2)⁻¹) := by
      ext x; ring
    rw [heq]
    refine ((((coordEuc 4 1).hasFDerivAt.mul hd_invS).const_mul (-2 : ℝ))).congr_fderiv ?_
    ext v; simp [dc1, S]; ring
  have hd_c2 : HasFDerivAt (fun x : Euc 4 ↦ -2 / coneR5Rho x) dc2 u := by
    have heq : (fun x : Euc 4 ↦ -2 / coneR5Rho x) = fun x ↦ -2 * (coneR5Rho x)⁻¹ := by
      ext x; ring
    rw [heq]
    exact (hd_invRho.const_mul (-2 : ℝ)).congr_fderiv (by ext v; simp [dc2])
  have hd_c3 : HasFDerivAt (fun x : Euc 4 ↦ 2 * x 0 / ((x 0) ^ 2 + (x 1) ^ 2)) dc3 u := by
    have heq : (fun x : Euc 4 ↦ 2 * x 0 / ((x 0) ^ 2 + (x 1) ^ 2)) =
        fun x ↦ (2 : ℝ) * (x 0 * ((x 0) ^ 2 + (x 1) ^ 2)⁻¹) := by
      ext x; ring
    rw [heq]
    refine ((((coordEuc 4 0).hasFDerivAt.mul hd_invS).const_mul (2 : ℝ))).congr_fderiv ?_
    ext v; simp [dc3, S]; ring
  have hfun : coneR5U0 0 = fun x : Euc 4 ↦
      (-2 * x 1 / ((x 0) ^ 2 + (x 1) ^ 2)) • basisX0 2 1 +
        (-2 / coneR5Rho x) • basisY0 2 0 +
        (2 * x 0 / ((x 0) ^ 2 + (x 1) ^ 2)) • basisY0 2 1 := rfl
  rw [hfun]
  exact ((hd_c1.smul_const _).add (hd_c2.smul_const _)).add (hd_c3.smul_const _)

/-- Bundled `BoothbyWangCylinder 4 2 1` data for the vertical cylinder over the null cone
`x₀ = √(x₁² + y₁²)` (`x₁ > 0`) in `heisenbergR5_2`. -/
def coneR5Cyl : BoothbyWangCylinder 4 2 1 where
  hr := le_rfl
  hd := by norm_num
  hn := by norm_num
  iz := 3
  ε := signR5_2
  hε := signR5_2_sq
  hneg := signR5_2_neg
  U := ConeR5Domain
  f₀ := coneR5F0
  hf₀_smooth := by
    have heq : coneR5F0 = fun x : Euc 4 ↦
        coneR5Rho x • basisX0 2 0 + coordEuc 4 0 x • basisX0 2 1 +
          coordEuc 4 2 x • basisY0 2 0 + coordEuc 4 1 x • basisY0 2 1 := rfl
    rw [heq]
    exact (((contDiffOn_coneR5Rho.smul contDiffOn_const).add
      ((coordEuc 4 0).contDiff.contDiffOn.smul contDiffOn_const)).add
      ((coordEuc 4 2).contDiff.contDiffOn.smul contDiffOn_const)).add
      ((coordEuc 4 1).contDiff.contDiffOn.smul contDiffOn_const)
  df₀ q := coneR5DF0 q.1
  hdf₀ q := hasFDerivAt_coneR5F0 q.2
  hdf₀_iz q := by simp [coneR5DF0, coneR5RhoDF]
  hdf₀_inj q v hv3 hdf := by
    have hx1 := congrArg (coordX0 2 1) hdf
    have hy0 := congrArg (coordY0 2 0) hdf
    have hy1 := congrArg (coordY0 2 1) hdf
    change coordX0 2 1 (coneR5DF0 q.1 v) = 0 at hx1
    change coordY0 2 0 (coneR5DF0 q.1 v) = 0 at hy0
    change coordY0 2 1 (coneR5DF0 q.1 v) = 0 at hy1
    rw [coneR5DF0_apply] at hx1 hy0 hy1
    simp only [map_add, map_smul, coordX0_2_basisX0, coordX0_2_basisY0, coordY0_2_basisX0,
      coordY0_2_basisY0, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      Fin.reduceEq, ↓reduceIte] at hx1 hy0 hy1
    ext k
    fin_cases k <;> simp [hx1, hy0, hy1, hv3]
  wXi := coneR5WXi
  xi0 := coneR5Xi0
  wV := coneR5WV
  wU := coneR5WU
  u0 := coneR5U0
  hwXi_smooth i := by
    fin_cases i
    exact ((coordEuc 4 0).contDiff.contDiffOn.smul contDiffOn_const).add
      ((coordEuc 4 1).contDiff.contDiffOn.smul contDiffOn_const)
  hxi0_smooth i := by
    fin_cases i
    exact ((contDiffOn_coneR5Rho.smul contDiffOn_const).add
      ((coordEuc 4 0).contDiff.contDiffOn.smul contDiffOn_const)).add
      ((coordEuc 4 1).contDiff.contDiffOn.smul contDiffOn_const)
  hwV_smooth i := by
    fin_cases i
    exact (((coordEuc 4 1).contDiff.neg.contDiffOn.smul contDiffOn_const).add
      ((coordEuc 4 0).contDiff.contDiffOn.smul contDiffOn_const)).add
      (contDiffOn_coneR5Rho.smul contDiffOn_const)
  hwU_smooth i := by
    fin_cases i
    have hc1 : ContDiffOn ℝ ∞ (fun x : Euc 4 ↦ -2 * x 1 / ((x 0) ^ 2 + (x 1) ^ 2)) ConeR5Domain :=
      (((-2 : ℝ) • coordEuc 4 1).contDiff.contDiffOn.mul contDiffOn_coneR5RadSqInv).congr
        fun x _ ↦ by simp [div_eq_mul_inv]
    have hc2 : ContDiffOn ℝ ∞ (fun x : Euc 4 ↦ 2 * x 0 / ((x 0) ^ 2 + (x 1) ^ 2)) ConeR5Domain :=
      (((2 : ℝ) • coordEuc 4 0).contDiff.contDiffOn.mul contDiffOn_coneR5RadSqInv).congr
        fun x _ ↦ by simp [div_eq_mul_inv]
    have hc3 : ContDiffOn ℝ ∞ (fun x : Euc 4 ↦ -2 / coneR5Rho x) ConeR5Domain :=
      contDiffOn_const.div contDiffOn_coneR5Rho fun x hx ↦ (coneR5Rho_pos hx).ne'
    exact ((hc1.smul contDiffOn_const).add (hc2.smul contDiffOn_const)).add
      (hc3.smul contDiffOn_const)
  hu0_smooth i := by
    fin_cases i
    have hc1 : ContDiffOn ℝ ∞ (fun x : Euc 4 ↦ -2 * x 1 / ((x 0) ^ 2 + (x 1) ^ 2)) ConeR5Domain :=
      (((-2 : ℝ) • coordEuc 4 1).contDiff.contDiffOn.mul contDiffOn_coneR5RadSqInv).congr
        fun x _ ↦ by simp [div_eq_mul_inv]
    have hc2 : ContDiffOn ℝ ∞ (fun x : Euc 4 ↦ -2 / coneR5Rho x) ConeR5Domain :=
      contDiffOn_const.div contDiffOn_coneR5Rho fun x hx ↦ (coneR5Rho_pos hx).ne'
    have hc3 : ContDiffOn ℝ ∞ (fun x : Euc 4 ↦ 2 * x 0 / ((x 0) ^ 2 + (x 1) ^ 2)) ConeR5Domain :=
      (((2 : ℝ) • coordEuc 4 0).contDiff.contDiffOn.mul contDiffOn_coneR5RadSqInv).congr
        fun x _ ↦ by simp [div_eq_mul_inv]
    exact ((hc1.smul contDiffOn_const).add (hc2.smul contDiffOn_const)).add
      (hc3.smul contDiffOn_const)
  hwXi_iz i q := by fin_cases i; simp [coneR5WXi]
  hwV_iz i q := by fin_cases i; simp [coneR5WV]
  hwU_iz i q := by fin_cases i; simp [coneR5WU]
  hdf₀_wXi i q := by
    fin_cases i
    have hrho := (coneR5Rho_pos q.2).ne'
    have hsq := coneR5Rho_sq q.1
    change coneR5DF0 q.1 (coneR5WXi 0 q.1) = coneR5Xi0 0 q.1
    rw [coneR5DF0_apply]
    refine heisBaseVec_ext (fun a ↦ ?_) (fun a ↦ ?_) <;>
      simp only [coneR5WXi, coneR5Xi0, map_add, map_smul, coordX0_2_basisX0, coordX0_2_basisY0,
        coordY0_2_basisX0, coordY0_2_basisY0, smul_eq_mul] <;>
      fin_cases a <;> simp
    field_simp [hrho]; nlinarith
  hdf₀_wV i q := by
    fin_cases i
    change coneR5DF0 q.1 (coneR5WV 0 q.1) = -heisBaseJ 2 (coneR5Xi0 0 q.1)
    rw [coneR5DF0_apply]
    refine heisBaseVec_ext (fun a ↦ ?_) (fun a ↦ ?_) <;>
      simp only [coneR5WV, coneR5Xi0, map_add, map_smul, map_neg, heisBaseJ_2_basisX0,
        heisBaseJ_2_basisY0, coordX0_2_basisX0, coordX0_2_basisY0, coordY0_2_basisX0,
        coordY0_2_basisY0, smul_eq_mul] <;>
      fin_cases a <;> simp; ring
  hdf₀_wU i q := by
    fin_cases i
    change coneR5DF0 q.1 (coneR5WU 0 q.1) = coneR5U0 0 q.1
    rw [coneR5DF0_apply]
    refine heisBaseVec_ext (fun a ↦ ?_) (fun a ↦ ?_) <;>
      simp only [coneR5WU, coneR5U0, map_add, map_smul, coordX0_2_basisX0, coordX0_2_basisY0,
        coordY0_2_basisX0, coordY0_2_basisY0, smul_eq_mul] <;>
      fin_cases a <;> simp; ring
  hxi0_rad i q v _ := by
    fin_cases i
    have hrho := (coneR5Rho_pos q.2).ne'
    change heisBaseMetric 2 signR5_2 (coneR5Xi0 0 q.1) (coneR5DF0 q.1 v) = 0
    rw [coneR5DF0_apply, heisBaseMetric_def, Fin.sum_univ_two]
    simp only [← coordX0_apply, ← coordY0_apply, signR5_2_0, signR5_2_1, coneR5Xi0, map_add,
      map_smul, coordX0_2_basisX0, coordX0_2_basisY0, coordY0_2_basisX0, coordY0_2_basisY0,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hrho]; ring
  hxi0_n0 i j q := by
    fin_cases i; fin_cases j
    have hS := (coneR5_radSq_pos q.2).ne'
    have hrho := (coneR5Rho_pos q.2).ne'
    have hsq := coneR5Rho_sq q.1
    change heisBaseMetric 2 signR5_2 (coneR5Xi0 0 q.1) (heisBaseJ 2 (coneR5U0 0 q.1)) = 1
    rw [heisBaseMetric_def, Fin.sum_univ_two]
    simp only [← coordX0_apply, ← coordY0_apply, signR5_2_0, signR5_2_1, coneR5Xi0, coneR5U0,
      map_add, map_smul, heisBaseJ_2_basisX0, heisBaseJ_2_basisY0, map_neg, coordX0_2_basisX0,
      coordX0_2_basisY0, coordY0_2_basisX0, coordY0_2_basisY0, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hS, hrho]; nlinarith
  hu0_u0 i j q := by
    fin_cases i; fin_cases j
    have hS := (coneR5_radSq_pos q.2).ne'
    have hrho := (coneR5Rho_pos q.2).ne'
    have hsq := coneR5Rho_sq q.1
    change heisBaseMetric 2 signR5_2 (coneR5U0 0 q.1) (coneR5U0 0 q.1) = 0
    rw [heisBaseMetric_def, Fin.sum_univ_two]
    simp only [← coordX0_apply, ← coordY0_apply, signR5_2_0, signR5_2_1, coneR5U0, map_add,
      map_smul, coordX0_2_basisX0, coordX0_2_basisY0, coordY0_2_basisX0, coordY0_2_basisY0,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hS, hrho]; rw [hsq]; ring
  hu0_n0 i j q := by
    fin_cases i; fin_cases j
    exact heisBaseMetric_self_heisBaseJ 2 signR5_2 (coneR5U0 0 q.1)
  hxi0_iz i q := by
    fin_cases i
    dsimp only
    change fderiv ℝ (coneR5Xi0 0) q.1 (basisEuc 4 3) = 0
    rw [fderiv_coneR5Xi0 q.2]; simp
  hu0_iz i q := by
    fin_cases i
    dsimp only
    change fderiv ℝ (coneR5U0 0) q.1 (basisEuc 4 3) = 0
    rw [(hasFDerivAt_coneR5U0 q.2).fderiv]
    simp [coneR5RhoDF]

/-- Smooth immersion of `ConeR5Domain` into `ℝ⁵₂(-3)` (`heisenbergR5_2`). -/
def coneR5Map : C^∞⟮𝓡 4, ConeR5Domain; 𝓡 5, Euc 5⟯ := cylMap coneR5Cyl

private lemma coneR5Map_def : coneR5Map = cylMap coneR5Cyl := by rfl

/-- `coneR5Map` is a `C^∞` immersion. -/
theorem isImmersion_coneR5Map : Manifold.IsImmersion (𝓡 4) (𝓡 5) ∞ coneR5Map :=
  isImmersion_cylMap coneR5Cyl

/-- Contact coisotropic `1`-null rigging on `ConeR5Domain` inside `heisenbergR5_2`. -/
def curvedConeR5Rigging :
    ContactCoisotropicRigging (I := 𝓡 4) (M := ConeR5Domain) heisenbergR5_2 1 :=
  cylRigging coneR5Cyl

private lemma curvedConeR5Rigging_def : curvedConeR5Rigging = cylRigging coneR5Cyl := by rfl

/-- Positive non-constant conformal factor `φ₀(q) = 2 / (x₁² + y₁²)` on `ConeR5Domain`. -/
def coneR5Phi : Fin 1 → ConeR5Domain → ℝ :=
  fun _ q ↦ 2 / ((q.1 0) ^ 2 + (q.1 1) ^ 2)

theorem coneR5Phi_apply (i : Fin 1) (q : ConeR5Domain) :
    coneR5Phi i q = 2 / ((q.1 0) ^ 2 + (q.1 1) ^ 2) := by rfl

/-- Positivity `0 < coneR5Phi 0 q` on `ConeR5Domain`. -/
theorem coneR5Phi_pos (q : ConeR5Domain) : 0 < coneR5Phi 0 q := by
  rw [coneR5Phi_apply]
  exact div_pos zero_lt_two (coneR5_radSq_pos q.2)

/-- Non-constancy of `coneR5Phi 0` on `ConeR5Domain`. -/
theorem coneR5Phi_nonconstant : ∃ q₁ q₂ : ConeR5Domain, coneR5Phi 0 q₁ ≠ coneR5Phi 0 q₂ := by
  refine ⟨coneR5Point, ⟨WithLp.toLp 2 ![2, 0, 0, 0], by simp⟩, ?_⟩
  simp [coneR5Phi_apply, coneR5Point]
  norm_num

private lemma fderiv_coneR5Xi0_of_orth {u : Euc 4} (hu : u ∈ ConeR5Domain) {v : Euc 4}
    (hv : u 0 * v 0 + u 1 * v 1 = 0) :
    fderiv ℝ (coneR5Xi0 0) u v = v 0 • basisX0 2 1 + v 1 • basisY0 2 1 := by
  rw [fderiv_coneR5Xi0 hu]
  have hnum : u 0 / coneR5Rho u * v 0 + u 1 / coneR5Rho u * v 1 = 0 := by
    calc u 0 / coneR5Rho u * v 0 + u 1 / coneR5Rho u * v 1
        = (u 0 * v 0 + u 1 * v 1) / coneR5Rho u := by ring
      _ = 0 := by rw [hv, zero_div]
  rw [hnum, zero_smul, zero_add]

private lemma heisBaseJ_fderiv_coneR5U0_of_orth {u : Euc 4} (hu : u ∈ ConeR5Domain) {v : Euc 4}
    (hv : u 0 * v 0 + u 1 * v 1 = 0) :
    heisBaseJ 2 (fderiv ℝ (coneR5U0 0) u v) =
      (2 / ((u 0) ^ 2 + (u 1) ^ 2)) • fderiv ℝ (coneR5Xi0 0) u v := by
  rw [(hasFDerivAt_coneR5U0 hu).fderiv, fderiv_coneR5Xi0_of_orth hu hv]
  simp only [coneR5RhoDF, add_apply, smul_apply, smulRight_apply, coordEuc_apply, smul_eq_mul]
  have hdS : 2 * u 0 * v 0 + 2 * u 1 * v 1 = 0 := by linarith
  have hdrho : u 0 / coneR5Rho u * v 0 + u 1 / coneR5Rho u * v 1 = 0 := by
    calc u 0 / coneR5Rho u * v 0 + u 1 / coneR5Rho u * v 1
        = (u 0 * v 0 + u 1 * v 1) / coneR5Rho u := by ring
      _ = 0 := by rw [hv, zero_div]
  have h1 : (2 * u 0) * v 0 + (2 * u 1) * v 1 = 0 := hdS
  rw [h1, hdrho]
  simp only [mul_zero, add_zero, zero_smul]
  rw [map_add, map_smul, map_smul, heisBaseJ_2_basisX0, heisBaseJ_2_basisY0]
  refine heisBaseVec_ext (fun a ↦ ?_) (fun a ↦ ?_) <;>
    simp only [map_add, map_smul, map_neg, coordX0_2_basisX0, coordX0_2_basisY0,
      coordY0_2_basisX0, coordY0_2_basisY0, smul_eq_mul] <;>
    fin_cases a <;> simp <;> ring

private lemma fderiv_coneR5U0_wXi {u : Euc 4} (hu : u ∈ ConeR5Domain) :
    fderiv ℝ (coneR5U0 0) u (coneR5WXi 0 u) = -coneR5U0 0 u := by
  have hS := (coneR5_radSq_pos hu).ne'
  have hrho := (coneR5Rho_pos hu).ne'
  have hsq := coneR5Rho_sq u
  rw [(hasFDerivAt_coneR5U0 hu).fderiv]
  refine heisBaseVec_ext (fun a ↦ ?_) (fun a ↦ ?_) <;>
    simp only [coneR5WXi, coneR5U0, coneR5RhoDF, map_add, map_smul, map_neg, add_apply,
      smul_apply, smulRight_apply, coordEuc_apply, basisEuc_apply,
      coordX0_2_basisX0, coordX0_2_basisY0, coordY0_2_basisX0, coordY0_2_basisY0, smul_eq_mul] <;>
    fin_cases a <;> simp
  · field_simp [hS]; ring
  · field_simp [hrho, hS]
  · field_simp [hS]; ring

/-- `curvedConeR5Rigging` is contact screen conformal with positive non-constant conformal factor
`coneR5Phi`. -/
theorem isContactScreenConformalWith_curvedConeR5 :
    curvedConeR5Rigging.IsContactScreenConformalWith coneR5Phi := by
  rw [curvedConeR5Rigging_def]
  refine isContactScreenConformalWith_cylRigging coneR5Cyl (φ := coneR5Phi) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    have hraw : ContDiffOn ℝ ∞ (fun x : Euc 4 ↦ 2 / ((x 0) ^ 2 + (x 1) ^ 2)) ConeR5Domain :=
      contDiffOn_const.div
        (((coordEuc 4 0).contDiff.pow 2).add ((coordEuc 4 1).contDiff.pow 2)).contDiffOn
        fun _ hx ↦ (coneR5_radSq_pos hx).ne'
    exact (contMDiffOn_iff_contDiffOn.mpr hraw).comp_contMDiff contMDiff_subtype_val fun q ↦ q.2
  · intro i b q A
    fin_cases i; fin_cases b
    have hq : q.1 ∈ ConeR5Domain := q.2
    have hrho := (coneR5Rho_pos hq).ne'
    change heisBaseMetric 2 signR5_2 (fderiv ℝ (coneR5Xi0 0) q.1 (cylHorizRaw coneR5Cyl q A))
      (coneR5Xi0 0 q.1) = 0
    rw [fderiv_coneR5Xi0 hq, heisBaseMetric_def, Fin.sum_univ_two]
    simp only [← coordX0_apply, ← coordY0_apply, signR5_2_0, signR5_2_1, coneR5Xi0, map_add,
      map_smul, coordX0_2_basisX0, coordX0_2_basisY0, coordY0_2_basisX0, coordY0_2_basisY0,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hrho]; ring
  · intro i a b q
    fin_cases i; fin_cases a; fin_cases b
    have hq : q.1 ∈ ConeR5Domain := q.2
    change heisBaseMetric 2 signR5_2 (heisBaseJ 2 (fderiv ℝ (coneR5U0 0) q.1 (coneR5WXi 0 q.1)))
        (cylV0 coneR5Cyl 0 q.1) =
      (2 / ((q.1 0) ^ 2 + (q.1 1) ^ 2)) *
        heisBaseMetric 2 signR5_2 (fderiv ℝ (coneR5Xi0 0) q.1 (coneR5WXi 0 q.1))
          (cylV0 coneR5Cyl 0 q.1)
    rw [fderiv_coneR5U0_wXi hq, cylV0_apply, map_neg, heisBaseMetric_neg_left,
      heisBaseMetric_neg_right, neg_neg]
    change heisBaseMetric 2 signR5_2 (heisBaseJ 2 (coneR5U0 0 q.1))
        (heisBaseJ 2 (coneR5Xi0 0 q.1)) = _
    have hrad : heisBaseMetric 2 signR5_2 (coneR5U0 0 q.1) (coneR5Xi0 0 q.1) = 0 := by
      rw [heisBaseMetric_comm]
      have hw := coneR5Cyl.hxi0_rad 0 q (coneR5WU 0 q.1) (coneR5Cyl.hwU_iz 0 q)
      change heisBaseMetric 2 signR5_2 (coneR5Cyl.xi0 0 q.1)
        (coneR5Cyl.df₀ q (coneR5Cyl.wU 0 q.1)) = 0 at hw
      rwa [coneR5Cyl.hdf₀_wU 0 q] at hw
    rw [heisBaseMetric_heisBaseJ_heisBaseJ, hrad]
    have hwxi : coneR5Xi0 0 q.1 = fderiv ℝ (coneR5Xi0 0) q.1 (coneR5WXi 0 q.1) := by
      have hsq := coneR5Rho_sq q.1
      have hrho := (coneR5Rho_pos hq).ne'
      rw [fderiv_coneR5Xi0 hq]
      refine heisBaseVec_ext (fun c ↦ ?_) (fun c ↦ ?_) <;>
        simp only [coneR5WXi, coneR5Xi0, map_add, map_smul,
          coordX0_2_basisX0, coordX0_2_basisY0, coordY0_2_basisX0, coordY0_2_basisY0,
          smul_eq_mul] <;>
        fin_cases c <;> simp
      field_simp [hrho]; nlinarith
    rw [← hwxi]
    change (0 : ℝ) = (2 / ((q.1 0) ^ 2 + (q.1 1) ^ 2)) *
      heisBaseMetric 2 signR5_2 (coneR5Xi0 0 q.1) (-heisBaseJ 2 (coneR5Xi0 0 q.1))
    rw [heisBaseMetric_neg_right, heisBaseMetric_self_heisBaseJ, neg_zero, mul_zero]
  · intro i a b q
    fin_cases i; fin_cases a; fin_cases b
    have hq : q.1 ∈ ConeR5Domain := q.2
    change heisBaseMetric 2 signR5_2 (heisBaseJ 2 (fderiv ℝ (coneR5U0 0) q.1 (coneR5WXi 0 q.1)))
        (coneR5U0 0 q.1) =
      (2 / ((q.1 0) ^ 2 + (q.1 1) ^ 2)) *
        heisBaseMetric 2 signR5_2 (fderiv ℝ (coneR5Xi0 0) q.1 (coneR5WXi 0 q.1))
          (coneR5U0 0 q.1)
    rw [fderiv_coneR5U0_wXi hq, map_neg, heisBaseMetric_neg_left, heisBaseMetric_heisBaseJ_self,
      neg_zero, zero_eq_mul]
    right
    have hwxi : coneR5Xi0 0 q.1 = fderiv ℝ (coneR5Xi0 0) q.1 (coneR5WXi 0 q.1) := by
      have hsq := coneR5Rho_sq q.1
      have hrho := (coneR5Rho_pos hq).ne'
      rw [fderiv_coneR5Xi0 hq]
      refine heisBaseVec_ext (fun c ↦ ?_) (fun c ↦ ?_) <;>
        simp only [coneR5WXi, coneR5Xi0, map_add, map_smul,
          coordX0_2_basisX0, coordX0_2_basisY0, coordY0_2_basisX0, coordY0_2_basisY0,
          smul_eq_mul] <;>
        fin_cases c <;> simp
      field_simp [hrho]; nlinarith
    have hrad : heisBaseMetric 2 signR5_2 (coneR5Xi0 0 q.1) (coneR5U0 0 q.1) = 0 := by
      have hw := coneR5Cyl.hxi0_rad 0 q (coneR5WU 0 q.1) (coneR5Cyl.hwU_iz 0 q)
      change heisBaseMetric 2 signR5_2 (coneR5Cyl.xi0 0 q.1)
        (coneR5Cyl.df₀ q (coneR5Cyl.wU 0 q.1)) = 0 at hw
      rwa [coneR5Cyl.hdf₀_wU 0 q] at hw
    rw [← hwxi, hrad]
  · intro i a q
    fin_cases i; fin_cases a
    change heisBaseJ 2 (fderiv ℝ (coneR5U0 0) q.1 (coneR5WV 0 q.1)) =
      (2 / ((q.1 0) ^ 2 + (q.1 1) ^ 2)) • fderiv ℝ (coneR5Xi0 0) q.1 (coneR5WV 0 q.1)
    exact heisBaseJ_fderiv_coneR5U0_of_orth q.2 (by simp [coneR5WV]; ring)
  · intro i a q
    fin_cases i; fin_cases a
    change heisBaseJ 2 (fderiv ℝ (coneR5U0 0) q.1 (coneR5WU 0 q.1)) =
      (2 / ((q.1 0) ^ 2 + (q.1 1) ^ 2)) • fderiv ℝ (coneR5Xi0 0) q.1 (coneR5WU 0 q.1)
    exact heisBaseJ_fderiv_coneR5U0_of_orth q.2 (by simp [coneR5WU]; ring)

/-- `curvedConeR5Rigging` is contact screen conformal (`IsContactScreenConformal`). -/
theorem isContactScreenConformal_curvedConeR5 : curvedConeR5Rigging.IsContactScreenConformal :=
  curvedConeR5Rigging.isContactScreenConformal_iff.mpr
    ⟨coneR5Phi, isContactScreenConformalWith_curvedConeR5⟩

/-- Exact formula `h^l_0(V_0, U_0) = -1 / 2` on `curvedConeR5Rigging`. -/
theorem curvedConeR5_nullSecondFundForm_V_U (q : ConeR5Domain) :
    curvedConeR5Rigging.nullSecondFundForm 0 q
        (curvedConeR5Rigging.V 0 q) (curvedConeR5Rigging.U 0 q) =
      -(1 / 2 : ℝ) := by
  let q' : coneR5Cyl.U := ⟨q.1, q.2⟩
  have h : (cylRigging coneR5Cyl).nullSecondFundForm 0 q'
      ((cylRigging coneR5Cyl).V 0 q') ((cylRigging coneR5Cyl).U 0 q') = -(1 / 2 : ℝ) := by
    have hq : q'.1 ∈ ConeR5Domain := q.2
    have hS := (coneR5_radSq_pos hq).ne'
    rw [cylRigging_V, cylRigging_U,
      cylRigging_nullSecondFundForm_of_horiz coneR5Cyl 0 q' (mfderiv_cylDomV coneR5Cyl 0 q')
        (mfderiv_cylDomU coneR5Cyl 0 q')]
    have hof : ofTangOpen (cylDomV coneR5Cyl 0 q') =
        cylLiftDom coneR5Cyl (coneR5Cyl.wV 0) (cylV0 coneR5Cyl 0) q'.1 := rfl
    rw [hof]
    have hiz : fderiv ℝ (coneR5Cyl.xi0 0) q'.1
        (cylLiftDom coneR5Cyl (coneR5Cyl.wV 0) (cylV0 coneR5Cyl 0) q'.1) =
        fderiv ℝ (coneR5Cyl.xi0 0) q'.1 (coneR5WV 0 q'.1) :=
      fderiv_xi0_cylLiftDom coneR5Cyl 0 q' (coneR5Cyl.wV 0) (cylV0 coneR5Cyl 0)
    rw [hiz, show coneR5Cyl.xi0 0 = coneR5Xi0 0 from rfl,
      fderiv_coneR5Xi0_of_orth hq (by simp [coneR5WV]; ring)]
    change -heisBaseMetric 2 signR5_2 _ (coneR5U0 0 q'.1) = _
    rw [heisBaseMetric_def, Fin.sum_univ_two]
    simp only [← coordX0_apply, ← coordY0_apply, signR5_2_0, signR5_2_1, coneR5WV, coneR5U0,
      PiLp.add_apply, PiLp.smul_apply, basisEuc_apply, coordX0_2_basisX0, coordX0_2_basisY0,
      coordY0_2_basisX0, coordY0_2_basisY0, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, neg_mul]
    field_simp [hS]; ring
  exact h

/-- Exact formula `h^*_0(V_0, U_0) = -1 / (x₁² + y₁²)` on `curvedConeR5Rigging`. -/
theorem curvedConeR5_screenSecondFundForm_V_U (q : ConeR5Domain) :
    curvedConeR5Rigging.screenSecondFundForm 0 q
        (curvedConeR5Rigging.V 0 q) (curvedConeR5Rigging.U 0 q) =
      -(1 / ((q.1 0) ^ 2 + (q.1 1) ^ 2)) := by
  have h := ((curvedConeR5Rigging.isContactScreenConformalWith_iff_expanded
      isIndefiniteSasakianSpaceForm_heisenbergR5_2.1.isIndefiniteSasakian coneR5Phi).mp
      isContactScreenConformalWith_curvedConeR5).2 0 q
    (curvedConeR5Rigging.V 0 q) (curvedConeR5Rigging.U 0 q)
  rw [curvedConeR5Rigging.screenSecondFundForm_screenProj_right, curvedConeR5Rigging.oneFormU_V,
    curvedConeR5Rigging.oneFormU_U, curvedConeR5Rigging.η_V, curvedConeR5Rigging.η_U,
    curvedConeR5_nullSecondFundForm_V_U, coneR5Phi_apply] at h
  simp only [mul_zero, add_zero, sub_zero] at h
  rw [h]
  ring

/-- Curved rank-`1` contact screen conformal coisotropic null submanifold existence witness in
`heisenbergR5_2`: `φ₀(q) > 0` is non-constant, `h^l_0(V_0, U_0) ≠ 0`, and
`h^*_0(V_0, U_0) ≠ 0` everywhere on `ConeR5Domain`. -/
theorem exists_curved_contactScreenConformal_heisenbergR5_2 :
    ∃ (C : ContactCoisotropicRigging (I := 𝓡 4) (M := ConeR5Domain) heisenbergR5_2 1)
      (φ : Fin 1 → ConeR5Domain → ℝ),
      C.IsContactScreenConformalWith φ ∧
        (∀ q, 0 < φ 0 q) ∧
        (∃ q₁ q₂, φ 0 q₁ ≠ φ 0 q₂) ∧
        (∀ q, C.nullSecondFundForm 0 q (C.V 0 q) (C.U 0 q) ≠ 0) ∧
        (∀ q, C.screenSecondFundForm 0 q (C.V 0 q) (C.U 0 q) ≠ 0) :=
  ⟨curvedConeR5Rigging, coneR5Phi, isContactScreenConformalWith_curvedConeR5,
    coneR5Phi_pos, coneR5Phi_nonconstant,
    fun q ↦ by rw [curvedConeR5_nullSecondFundForm_V_U]; norm_num,
    fun q ↦ by
      rw [curvedConeR5_screenSecondFundForm_V_U]
      exact neg_ne_zero.mpr (one_div_ne_zero (coneR5_radSq_pos q.2).ne')⟩

end Papers.arxiv_1911_02956

end
