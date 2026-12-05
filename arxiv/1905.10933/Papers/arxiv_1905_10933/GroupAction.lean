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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.Calculus.PlanarPartial

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth 1-Parameter Symmetry Family for the Nonlinear Transport Example

This module constructs an explicit `C^∞` 1-parameter symmetry family `gammaSymm z t ε` on an
open cuboid `paramBox` around `[0, 1] × {0} × {0}` satisfying the nonlinear transport equation
`∂_t x = (x + 1) ∂_z x`, the boundary condition `x(1, t) = 0`, the Cauchy evolution equation
`∂_ε x = (x + 1 - z ∂_z x) x`, positivity `x(0, t) > 0` at the observation boundary, output
invariance `(∂_z x / x)|_{z=0}`, and nontrivial action on initial conditions over `(0, 1)`.

## Construction overview

Along the characteristics of the vector field `v = z x ∂_z + (x + 1) x ∂_x` and the PDE
`∂_t x = (x + 1) ∂_z x`, a solution transformed by group parameter `ε` satisfies the implicit
relation `x e^{-ε} / (1 + x (1 - e^{-ε})) = baseProfile ((z + (x + 1) t) / (1 + x (1 - e^{-ε})))`,
where `baseProfile u = c₀ * Real.smoothTransition (1 / 2 - u)` is a `C^∞` cutoff scaled so that
`baseProfile ≤ 1 / 8` and `|baseProfile'| ≤ 1 / 8`. On `paramBox` and `x ∈ [-1/4, 1/4]`, the
implicit equation has strictly positive `x`-derivative and opposite boundary signs, giving a
unique `C^∞` solution `gammaSymm` via `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`.

## Main declarations

* `baseProfile`: `C^∞` compact-transition initial profile vanishing for `u ≥ 1 / 2` and positive
  for `u < 1 / 2`, with slope bounded by `1 / 8`.
* `paramBox`: open parameter cuboid `(-1/2, 3/2) × (-1/16, 1/16) × (-1/16, 1/16)`.
* `gammaSymm`: unique `C^∞` symmetry family solving the implicit characteristic equation.
* `contDiffOn_gammaSymm`, `contDiffOn_gammaSymm_slice`: `C^∞` regularity of `gammaSymm`.
* `gammaSymm_pde`, `gammaSymm_bc`, `gammaSymm_cauchy`, `gammaSymm_init`: verification of the
  transport PDE, boundary condition, symmetry Cauchy problem, and initial condition at `ε = 0`.
* `gammaSymm_zero_pos`, `gammaSymm_output_eq`, `gammaSymm_zero_zero_ne`, `gammaSymm_init_ne`:
  strict positivity at `z = 0`, `ε`-invariance of the point output, and distinct initial profiles
  on `(0, 1)` for `ε ≠ 0`.

## Source correspondence

`Nolcos_2019_Kolar.tex`, Section 3: Eqs. `(8)`–`(10)` and `(16)`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_1905_10933

/-! ### 1. Smooth Cutoff Profile -/

private noncomputable def smoothDerivBound : ℝ :=
  Classical.choose Real.smoothTransition.exists_forall_norm_deriv_le

private lemma norm_deriv_smoothTransition_le (τ : ℝ) :
    ‖deriv Real.smoothTransition τ‖ ≤ smoothDerivBound :=
  Classical.choose_spec Real.smoothTransition.exists_forall_norm_deriv_le τ

private noncomputable def baseScale : ℝ :=
  1 / (8 * max smoothDerivBound 1)

private lemma max_smoothDerivBound_pos : 0 < max smoothDerivBound 1 :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

private lemma baseScale_pos : 0 < baseScale := by
  unfold baseScale
  have hden : 0 < 8 * max smoothDerivBound 1 := mul_pos (by norm_num) max_smoothDerivBound_pos
  exact one_div_pos.mpr hden

private lemma baseScale_le : baseScale ≤ 1 / 8 := by
  unfold baseScale
  have h1 : (1 : ℝ) ≤ max smoothDerivBound 1 := le_max_right _ _
  have h8 : (8 : ℝ) ≤ 8 * max smoothDerivBound 1 := by linarith
  exact one_div_le_one_div_of_le (by norm_num) h8

private lemma baseScale_mul_bound_le : baseScale * smoothDerivBound ≤ 1 / 8 := by
  unfold baseScale
  have hle : smoothDerivBound ≤ max smoothDerivBound 1 := le_max_left _ _
  have hm : 0 < max smoothDerivBound 1 := max_smoothDerivBound_pos
  have hden : 0 < 8 * max smoothDerivBound 1 := mul_pos (by norm_num) hm
  rw [one_div_mul_eq_div, div_le_iff₀ hden]
  calc
    smoothDerivBound ≤ max smoothDerivBound 1 := hle
    _ = (1 / 8 : ℝ) * (8 * max smoothDerivBound 1) := by ring

/-- Smooth compact-transition profile scaled so that values and first derivatives stay bounded by
`1 / 8`, vanishing identically on `[1 / 2, ∞)` and strictly positive on `(-∞, 1 / 2)`. -/
noncomputable def baseProfile (u : ℝ) : ℝ :=
  baseScale * Real.smoothTransition (1 / 2 - u)

/-- `baseProfile` is `C^∞` on `ℝ`. -/
theorem contDiff_baseProfile : ContDiff ℝ ∞ baseProfile :=
  contDiff_const.mul
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id))

/-- `baseProfile` is everywhere nonnegative. -/
theorem baseProfile_nonneg (u : ℝ) : 0 ≤ baseProfile u :=
  mul_nonneg baseScale_pos.le (Real.smoothTransition.nonneg _)

/-- `baseProfile` is bounded above by `1 / 8`. -/
theorem baseProfile_le (u : ℝ) : baseProfile u ≤ 1 / 8 :=
  (mul_le_of_le_one_right baseScale_pos.le (Real.smoothTransition.le_one _)).trans baseScale_le

/-- `baseProfile` vanishes on `[1 / 2, ∞)`. -/
theorem baseProfile_eq_zero_of_le {u : ℝ} (hu : 1 / 2 ≤ u) : baseProfile u = 0 := by
  unfold baseProfile
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- `baseProfile` is strictly positive on `(-∞, 1 / 2)`. -/
theorem baseProfile_pos_of_lt {u : ℝ} (hu : u < 1 / 2) : 0 < baseProfile u := by
  unfold baseProfile
  exact mul_pos baseScale_pos (Real.smoothTransition.pos_of_pos (by linarith))

/-- `baseProfile 0` is strictly positive. -/
theorem baseProfile_zero_pos : 0 < baseProfile 0 :=
  baseProfile_pos_of_lt (by norm_num)

private lemma hasDerivAt_baseProfile (u : ℝ) :
    HasDerivAt baseProfile (-(baseScale * deriv Real.smoothTransition (1 / 2 - u))) u := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 / 2 - x) (-1) u := by
    refine ((hasDerivAt_id u).const_sub (1 / 2 : ℝ)).congr_deriv ?_
    ring
  refine ((hd.smoothTransition).const_mul baseScale).congr_deriv ?_
  ring

/-- The derivative of `baseProfile` satisfies `|deriv baseProfile u| ≤ 1 / 8` everywhere. -/
theorem abs_deriv_baseProfile_le (u : ℝ) : |deriv baseProfile u| ≤ 1 / 8 := by
  rw [(hasDerivAt_baseProfile u).deriv, abs_neg, abs_mul, abs_of_pos baseScale_pos]
  have hb : |deriv Real.smoothTransition (1 / 2 - u)| ≤ smoothDerivBound := by
    simpa [Real.norm_eq_abs] using norm_deriv_smoothTransition_le (1 / 2 - u)
  exact (mul_le_mul_of_nonneg_left hb baseScale_pos.le).trans baseScale_mul_bound_le

/-! ### 2. Parameter Cuboid, Implicit Equation, and Bounds -/

/-- Open cuboid `(-1/2, 3/2) × (-1/16, 1/16) × (-1/16, 1/16)` of `(z, t, ε)` parameters
containing `[0, 1] × {0} × {0}`. -/
@[expose] noncomputable def paramBox : Set (ℝ × ℝ × ℝ) :=
  Ioo (-1 / 2) (3 / 2) ×ˢ Ioo (-1 / 16) (1 / 16) ×ˢ Ioo (-1 / 16) (1 / 16)

/-- Definitional unfolding of `paramBox`. -/
theorem paramBox_def :
    paramBox =
      Ioo (-1 / 2 : ℝ) (3 / 2) ×ˢ Ioo (-1 / 16 : ℝ) (1 / 16) ×ˢ Ioo (-1 / 16 : ℝ) (1 / 16) :=
  rfl

/-- `paramBox` is open in `ℝ × ℝ × ℝ`. -/
theorem isOpen_paramBox : IsOpen paramBox :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- Membership criterion for `paramBox`. -/
@[simp]
theorem mem_paramBox_iff {z t ε : ℝ} :
    (z, t, ε) ∈ paramBox ↔
      z ∈ Ioo (-1 / 2 : ℝ) (3 / 2) ∧ t ∈ Ioo (-1 / 16 : ℝ) (1 / 16) ∧
        ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := by
  simp [paramBox]

private lemma mem_Ioo_16 {x : ℝ} (hx : |x| < 1 / 16) :
    x ∈ Ioo (-1 / 16 : ℝ) (1 / 16) :=
  ⟨by linarith [(abs_lt.1 hx).1], (abs_lt.1 hx).2⟩

private lemma abs_lt_16 {x : ℝ} (hx : x ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) :
    |x| < 1 / 16 :=
  abs_lt.2 ⟨by linarith [hx.1], hx.2⟩

private noncomputable def denom (ε x : ℝ) : ℝ :=
  1 + x * (1 - Real.exp (-ε))

private noncomputable def lhsRatio (x ε : ℝ) : ℝ :=
  x * Real.exp (-ε) / denom ε x

private noncomputable def charCoord (z t ε x : ℝ) : ℝ :=
  (z + (x + 1) * t) / denom ε x

private noncomputable def implEq (p : ℝ × ℝ × ℝ) (x : ℝ) : ℝ :=
  lhsRatio x p.2.2 - baseProfile (charCoord p.1 p.2.1 p.2.2 x)

private noncomputable def implEqDerivX (z t ε x : ℝ) : ℝ :=
  Real.exp (-ε) / denom ε x ^ 2 -
    deriv baseProfile (charCoord z t ε x) *
      ((t * Real.exp (-ε) - z * (1 - Real.exp (-ε))) / denom ε x ^ 2)

private lemma exp_neg_bounds {ε : ℝ} (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) :
    15 / 16 < Real.exp (-ε) ∧ Real.exp (-ε) < 16 / 15 := by
  have h1 : 15 / 16 < Real.exp (-ε) := by
    have hadd := Real.add_one_le_exp (-ε)
    linarith [hε.1, hε.2]
  have h2 : 15 / 16 < Real.exp ε := by
    have hadd := Real.add_one_le_exp ε
    linarith [hε.1, hε.2]
  refine ⟨h1, ?_⟩
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < 15 / 16 := by norm_num
  have hinv := inv_strictAnti₀ hpos h2
  norm_num at hinv
  exact hinv

private lemma abs_one_sub_exp_neg_lt {ε : ℝ} (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) :
    |1 - Real.exp (-ε)| < 1 / 8 := by
  obtain ⟨hlo, hhi⟩ := exp_neg_bounds hε
  rw [abs_lt]
  constructor <;> linarith

private lemma denom_bounds {ε x : ℝ} (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16))
    (hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
    15 / 16 < denom ε x ∧ denom ε x < 17 / 16 := by
  have hxabs : |x| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have heabs : |1 - Real.exp (-ε)| < 1 / 8 := abs_one_sub_exp_neg_lt hε
  have hprod : |x * (1 - Real.exp (-ε))| ≤ 1 / 32 := by
    rw [abs_mul]
    exact (mul_le_mul hxabs heabs.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨hlo, hhi⟩ := abs_le.1 hprod
  unfold denom
  constructor <;> linarith

private lemma denom_pos {ε x : ℝ} (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16))
    (hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)) : 0 < denom ε x :=
  lt_trans (by norm_num) (denom_bounds hε hx).1

private lemma denom_ne_zero {ε x : ℝ} (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16))
    (hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)) : denom ε x ≠ 0 :=
  (denom_pos hε hx).ne'

private lemma contDiffOn_implEq :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ implEq q.1 q.2)
      (paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)) := by
  have h_fst1 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ q.1.1)
      (paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    contDiffOn_fst.fst
  have h_snd1 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ q.1.2.1)
      (paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    contDiffOn_fst.snd.fst
  have h_eps : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ q.1.2.2)
      (paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    contDiffOn_fst.snd.snd
  have h_x : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ q.2)
      (paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    contDiffOn_snd
  have h_exp : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ Real.exp (-q.1.2.2))
      (paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    h_eps.neg.exp
  have h_denom : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ denom q.1.2.2 q.2)
      (paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    contDiffOn_const.add (h_x.mul (contDiffOn_const.sub h_exp))
  have h_denom_ne : ∀ q ∈ paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4), denom q.1.2.2 q.2 ≠ 0 := by
    rintro ⟨⟨z, t, ε⟩, x⟩ ⟨hp, hx⟩
    exact denom_ne_zero ((mem_paramBox_iff.1 hp).2.2) (Ioo_subset_Icc_self hx)
  have h_lhs : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ lhsRatio q.2 q.1.2.2)
      (paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    (h_x.mul h_exp).div h_denom h_denom_ne
  have h_char : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ charCoord q.1.1 q.1.2.1 q.1.2.2 q.2)
      (paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    (h_fst1.add ((h_x.add contDiffOn_const).mul h_snd1)).div h_denom h_denom_ne
  have h_rhs : ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ baseProfile (charCoord q.1.1 q.1.2.1 q.1.2.2 q.2))
      (paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    contDiff_baseProfile.comp_contDiffOn h_char
  exact h_lhs.sub h_rhs

private lemma hasDerivAt_implEq_x {z t ε x : ℝ} (hdenom : denom ε x ≠ 0) :
    HasDerivAt (implEq (z, t, ε)) (implEqDerivX z t ε x) x := by
  have hdenom_unfold : 1 + x * (1 - Real.exp (-ε)) ≠ 0 := hdenom
  have hd_denom : HasDerivAt (fun s : ℝ ↦ denom ε s) (1 - Real.exp (-ε)) x := by
    dsimp only [denom]
    refine (((hasDerivAt_id x).mul_const (1 - Real.exp (-ε))).const_add (1 : ℝ)).congr_deriv ?_
    ring
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ lhsRatio s ε) (Real.exp (-ε) / denom ε x ^ 2) x := by
    have hnum : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-ε)) (Real.exp (-ε)) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.exp (-ε))
    dsimp only [lhsRatio]
    refine (hnum.div hd_denom hdenom).congr_deriv ?_
    unfold denom
    field_simp [hdenom_unfold]
    ring
  have hd_char : HasDerivAt (fun s : ℝ ↦ charCoord z t ε s)
      ((t * Real.exp (-ε) - z * (1 - Real.exp (-ε))) / denom ε x ^ 2) x := by
    have hnum : HasDerivAt (fun s : ℝ ↦ z + (s + 1) * t) t x := by
      refine (((hasDerivAt_id x).add_const (1 : ℝ)).mul_const t).const_add z |>.congr_deriv ?_
      ring
    dsimp only [charCoord]
    refine (hnum.div hd_denom hdenom).congr_deriv ?_
    unfold denom
    field_simp [hdenom_unfold]
    ring
  have hd_base : HasDerivAt (fun s : ℝ ↦ baseProfile (charCoord z t ε s))
      (deriv baseProfile (charCoord z t ε x) *
        ((t * Real.exp (-ε) - z * (1 - Real.exp (-ε))) / denom ε x ^ 2)) x := by
    have hb := (contDiff_baseProfile.differentiable (by simp)
      (charCoord z t ε x)).hasDerivAt
    exact hb.comp x hd_char
  exact hd_lhs.sub hd_base

private lemma implEqDerivX_pos {z t ε x : ℝ} (hp : (z, t, ε) ∈ paramBox)
    (hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
    1 / 4 < implEqDerivX z t ε x := by
  obtain ⟨hz, ht, hε⟩ := mem_paramBox_iff.1 hp
  obtain ⟨hd_lo, hd_hi⟩ := denom_bounds hε hx
  obtain ⟨he_lo, he_hi⟩ := exp_neg_bounds hε
  have hd_sq_lo : (1 / 2 : ℝ) < denom ε x ^ 2 := by nlinarith
  have hd_sq_hi : denom ε x ^ 2 < 3 / 2 := by nlinarith
  have hlhs : 1 / 2 < Real.exp (-ε) / denom ε x ^ 2 := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have htabs : |t| < 1 / 16 := abs_lt_16 ht
  have hzabs : |z| < 3 / 2 := abs_lt.2 ⟨by linarith [hz.1], hz.2⟩
  have heabs : |1 - Real.exp (-ε)| < 1 / 8 := abs_one_sub_exp_neg_lt hε
  have hnum : |t * Real.exp (-ε) - z * (1 - Real.exp (-ε))| < 1 / 2 := by
    have ht1 : |t * Real.exp (-ε)| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith
    have hz1 : |z * (1 - Real.exp (-ε))| ≤ 3 / 16 := by
      rw [abs_mul]
      exact (mul_le_mul hzabs.le heabs.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
    exact (abs_sub _ _).trans_lt (by linarith)
  have hquot : |(t * Real.exp (-ε) - z * (1 - Real.exp (-ε))) / denom ε x ^ 2| < 1 := by
    have hd_sq_pos : 0 < denom ε x ^ 2 := by linarith
    rw [abs_div, abs_of_pos hd_sq_pos, div_lt_one hd_sq_pos]
    linarith
  have hprod :
      |deriv baseProfile (charCoord z t ε x) *
        ((t * Real.exp (-ε) - z * (1 - Real.exp (-ε))) / denom ε x ^ 2)| ≤ 1 / 8 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_deriv_baseProfile_le _) hquot.le (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hrhs_le :
      deriv baseProfile (charCoord z t ε x) *
        ((t * Real.exp (-ε) - z * (1 - Real.exp (-ε))) / denom ε x ^ 2) ≤ 1 / 8 :=
    (abs_le.1 hprod).2
  unfold implEqDerivX
  linarith

private lemma implEq_left_neg {p : ℝ × ℝ × ℝ} (hp : p ∈ paramBox) :
    implEq p (-1 / 4) < 0 := by
  obtain ⟨_, _, hε⟩ := mem_paramBox_iff.1 hp
  have hd : 0 < denom p.2.2 (-1 / 4) :=
    denom_pos hε ⟨le_rfl, by norm_num⟩
  have hlhs : lhsRatio (-1 / 4) p.2.2 < 0 := by
    unfold lhsRatio
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) hd
  have hbase : 0 ≤ baseProfile (charCoord p.1 p.2.1 p.2.2 (-1 / 4)) := baseProfile_nonneg _
  unfold implEq
  linarith

private lemma implEq_right_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ paramBox) :
    0 < implEq p (1 / 4) := by
  obtain ⟨_, _, hε⟩ := mem_paramBox_iff.1 hp
  obtain ⟨hd_lo, hd_hi⟩ := denom_bounds hε ⟨by norm_num, le_rfl⟩
  obtain ⟨he_lo, _⟩ := exp_neg_bounds hε
  have hlhs : 1 / 8 < lhsRatio (1 / 4) p.2.2 := by
    unfold lhsRatio
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hbase : baseProfile (charCoord p.1 p.2.1 p.2.2 (1 / 4)) ≤ 1 / 8 := baseProfile_le _
  unfold implEq
  linarith

private lemma existsUnique_implEq_root {p : ℝ × ℝ × ℝ} (hp : p ∈ paramBox) :
    ∃! x : ℝ, x ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∧ implEq p x = 0 := by
  obtain ⟨hz, ht, hε⟩ := mem_paramBox_iff.1 hp
  have hdiff : ∀ x ∈ Icc (-1 / 4 : ℝ) (1 / 4),
      HasDerivAt (implEq p) (implEqDerivX p.1 p.2.1 p.2.2 x) x := by
    intro x hx
    exact hasDerivAt_implEq_x (denom_ne_zero hε hx)
  have hcont : ContinuousOn (implEq p) (Icc (-1 / 4 : ℝ) (1 / 4)) := fun x hx ↦
    (hdiff x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (implEq p) (Icc (-1 / 4 : ℝ) (1 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1 / 4 : ℝ) (1 / 4)) hcont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc (-1 / 4 : ℝ) (1 / 4) := Ioo_subset_Icc_self hx
    rw [(hdiff x hx').deriv]
    exact lt_trans (by norm_num) (implEqDerivX_pos hp hx')
  have hivt := intermediate_value_Icc (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4) hcont
  have h0_mem : (0 : ℝ) ∈ Icc (implEq p (-1 / 4)) (implEq p (1 / 4)) :=
    ⟨(implEq_left_neg hp).le, (implEq_right_pos hp).le⟩
  obtain ⟨x, hxIcc, hx0⟩ := hivt h0_mem
  have hxIoo : x ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := by
    refine ⟨lt_of_le_of_ne hxIcc.1 ?_, lt_of_le_of_ne hxIcc.2 ?_⟩
    · intro heq
      have hneg := implEq_left_neg hp
      rw [heq, hx0] at hneg
      exact lt_irrefl 0 hneg
    · intro heq
      have hpos := implEq_right_pos hp
      rw [← heq, hx0] at hpos
      exact lt_irrefl 0 hpos
  refine ⟨x, ⟨hxIoo, hx0⟩, ?_⟩
  rintro y ⟨hyIoo, hy0⟩
  exact hmono.injOn (Ioo_subset_Icc_self hyIoo) hxIcc (hy0.trans hx0.symm)

/-! ### 3. Definition and Smoothness of `gammaSymm` -/

/-- The unique smooth 1-parameter symmetry family `γ(z, t, ε)` solving the characteristic implicit
equation on `paramBox` with values in `(-1/4, 1/4)`, extended by `0` outside `paramBox`. -/
noncomputable def gammaSymm (z t ε : ℝ) : ℝ := by
  classical
  exact if h : (z, t, ε) ∈ paramBox then
    Classical.choose (existsUnique_implEq_root h).exists
  else 0

/-- On `paramBox`, `gammaSymm z t ε` lies in `(-1/4, 1/4)`. -/
theorem gammaSymm_mem_range {z t ε : ℝ} (hp : (z, t, ε) ∈ paramBox) :
    gammaSymm z t ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := by
  classical
  unfold gammaSymm
  split_ifs
  exact (Classical.choose_spec (existsUnique_implEq_root hp).exists).1

private lemma gammaSymm_implEq {z t ε : ℝ} (hp : (z, t, ε) ∈ paramBox) :
    implEq (z, t, ε) (gammaSymm z t ε) = 0 := by
  classical
  unfold gammaSymm
  split_ifs
  exact (Classical.choose_spec (existsUnique_implEq_root hp).exists).2

private lemma gammaSymm_eq_of_implEq {z t ε x : ℝ} (hp : (z, t, ε) ∈ paramBox)
    (hx : x ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) (h0 : implEq (z, t, ε) x = 0) :
    gammaSymm z t ε = x :=
  (existsUnique_implEq_root hp).unique ⟨gammaSymm_mem_range hp, gammaSymm_implEq hp⟩ ⟨hx, h0⟩

/-- `gammaSymm` is `C^∞` jointly in `(z, t, ε)` on the open cuboid `paramBox`. -/
theorem contDiffOn_gammaSymm :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ gammaSymm p.1 p.2.1 p.2.2) paramBox := by
  intro p₀ hp₀
  rcases p₀ with ⟨z₀, t₀, ε₀⟩
  set x₀ := gammaSymm z₀ t₀ ε₀
  set F : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun q ↦ implEq q.1 q.2
  set s : Set ((ℝ × ℝ × ℝ) × ℝ) := paramBox ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)
  have hs : IsOpen s := isOpen_paramBox.prod isOpen_Ioo
  have hx₀ : x₀ ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := gammaSymm_mem_range hp₀
  have hu : ((z₀, t₀, ε₀), x₀) ∈ s := ⟨hp₀, hx₀⟩
  have hF : ContDiffOn ℝ ∞ F s := contDiffOn_implEq
  have hFat : ContDiffAt ℝ ∞ F ((z₀, t₀, ε₀), x₀) := hF.contDiffAt (hs.mem_nhds hu)
  set L := fderiv ℝ F ((z₀, t₀, ε₀), x₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ
  have hL1 : L 1 = implEqDerivX z₀ t₀ ε₀ x₀ := by
    have hFderiv : HasFDerivAt F (fderiv ℝ F ((z₀, t₀, ε₀), x₀)) ((z₀, t₀, ε₀), x₀) :=
      (hFat.differentiableAt (by simp)).hasFDerivAt
    have hcurve : HasDerivAt (fun x : ℝ ↦ F ((z₀, t₀, ε₀), x))
        (fderiv ℝ F ((z₀, t₀, ε₀), x₀) (0, 1)) x₀ :=
      hFderiv.comp_hasDerivAt x₀ ((hasDerivAt_const x₀ (z₀, t₀, ε₀)).prodMk (hasDerivAt_id x₀))
    have hslice : HasDerivAt (implEq (z₀, t₀, ε₀)) (implEqDerivX z₀ t₀ ε₀ x₀) x₀ :=
      hasDerivAt_implEq_x (denom_ne_zero (mem_paramBox_iff.1 hp₀).2.2 (Ioo_subset_Icc_self hx₀))
    exact hcurve.unique hslice
  have hL1_pos : 0 < L 1 := by
    rw [hL1]
    exact lt_trans (by norm_num) (implEqDerivX_pos hp₀ (Ioo_subset_Icc_self hx₀))
  have hi : L.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · ext
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, mul_one]
      have hLinv : L (L 1)⁻¹ = (L 1)⁻¹ * L 1 := by
        simpa [smul_eq_mul] using L.map_smul (L 1)⁻¹ 1
      rw [hLinv]
      field_simp [hL1_pos.ne']
    · ext
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul]
      field_simp [hL1_pos.ne']
  obtain ⟨U, hU, hp₀U, hφ⟩ := hF.exists_isOpen_contDiffOn_implicitFunction hs hu (by simp) hi
  set φ := hFat.implicitFunction (by simp) hi
  have hφ0 : φ (z₀, t₀, ε₀) = x₀ := hFat.implicitFunction_apply_self (by simp) hi
  have hφ_cont : ContinuousAt φ (z₀, t₀, ε₀) := (hφ.contDiffAt (hU.mem_nhds hp₀U)).continuousAt
  have hφ_range : ∀ᶠ p in 𝓝 (z₀, t₀, ε₀), φ p ∈ Ioo (-1 / 4 : ℝ) (1 / 4) :=
    hφ_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hφ0 ▸ hx₀))
  have h_inBox : ∀ᶠ p in 𝓝 (z₀, t₀, ε₀), p ∈ paramBox := isOpen_paramBox.mem_nhds hp₀
  have h_imp : ∀ᶠ p in 𝓝 (z₀, t₀, ε₀), F (p, φ p) = F ((z₀, t₀, ε₀), x₀) :=
    hFat.eventually_apply_implicitFunction (by simp) hi
  have h_eq : (fun p : ℝ × ℝ × ℝ ↦ gammaSymm p.1 p.2.1 p.2.2) =ᶠ[𝓝 (z₀, t₀, ε₀)] φ := by
    filter_upwards [h_inBox, hφ_range, h_imp] with p hp hφp hFp
    have hp' : (p.1, p.2.1, p.2.2) ∈ paramBox := hp
    have h0 : implEq (p.1, p.2.1, p.2.2) (φ p) = 0 := by
      simpa [F, x₀, gammaSymm_implEq hp₀] using hFp
    exact gammaSymm_eq_of_implEq hp' hφp h0
  exact ((hφ.contDiffAt (hU.mem_nhds hp₀U)).congr_of_eventuallyEq h_eq).contDiffWithinAt

/-- For each fixed group parameter `ε ∈ (-1/16, 1/16)`, the map `(z, t) ↦ gammaSymm z t ε` is
`C^∞` on the open spatial-time rectangle `(-1/2, 3/2) × (-1/16, 1/16)`. -/
theorem contDiffOn_gammaSymm_slice {ε : ℝ} (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ gammaSymm q.1 q.2 ε)
      (Ioo (-1 / 2 : ℝ) (3 / 2) ×ˢ Ioo (-1 / 16 : ℝ) (1 / 16)) :=
  contDiffOn_gammaSymm.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
    fun q hq ↦ show (q.1, q.2, ε) ∈ paramBox from ⟨hq.1, hq.2, hε⟩

/-! ### 4. Implicit Differentiation: Transport PDE and Symmetry Cauchy Problem -/

private lemma contDiffAt_gammaSymm {z t ε : ℝ} (hp : (z, t, ε) ∈ paramBox) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ gammaSymm p.1 p.2.1 p.2.2) (z, t, ε) :=
  contDiffOn_gammaSymm.contDiffAt (isOpen_paramBox.mem_nhds hp)

private lemma differentiableAt_gammaSymm_z {z t ε : ℝ} (hp : (z, t, ε) ∈ paramBox) :
    DifferentiableAt ℝ (fun z' ↦ gammaSymm z' t ε) z := by
  have h1 := ((contDiffAt_gammaSymm hp).differentiableAt (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (fun z' : ℝ ↦ (z', t, ε)) (1, 0, 0) z :=
    (hasDerivAt_id z).prodMk ((hasDerivAt_const z t).prodMk (hasDerivAt_const z ε))
  exact (h1.comp_hasDerivAt z hcurve).differentiableAt

private lemma differentiableAt_gammaSymm_t {z t ε : ℝ} (hp : (z, t, ε) ∈ paramBox) :
    DifferentiableAt ℝ (fun t' ↦ gammaSymm z t' ε) t := by
  have h1 := ((contDiffAt_gammaSymm hp).differentiableAt (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (fun t' : ℝ ↦ (z, t', ε)) (0, 1, 0) t :=
    (hasDerivAt_const t z).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t ε))
  exact (h1.comp_hasDerivAt t hcurve).differentiableAt

private lemma differentiableAt_gammaSymm_eps {z t ε : ℝ} (hp : (z, t, ε) ∈ paramBox) :
    DifferentiableAt ℝ (fun e' ↦ gammaSymm z t e') ε := by
  have h1 := ((contDiffAt_gammaSymm hp).differentiableAt (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (fun e' : ℝ ↦ (z, t, e')) (0, 0, 1) ε :=
    (hasDerivAt_const ε z).prodMk ((hasDerivAt_const ε t).prodMk (hasDerivAt_id ε))
  exact (h1.comp_hasDerivAt ε hcurve).differentiableAt

private lemma hasDerivAt_exp_neg_comp {ψ : ℝ → ℝ} {s e' : ℝ} (hψ : HasDerivAt ψ e' s) :
    HasDerivAt (fun r ↦ Real.exp (-ψ r)) (-e' * Real.exp (-ψ s)) s := by
  refine (hψ.neg.exp).congr_deriv ?_
  dsimp only [Pi.neg_apply]
  ring

private lemma hasDerivAt_denom_comp {φ ψ : ℝ → ℝ} {s x' e' : ℝ}
    (hφ : HasDerivAt φ x' s) (hψ : HasDerivAt ψ e' s) :
    HasDerivAt (fun r ↦ denom (ψ r) (φ r))
      (x' * (1 - Real.exp (-ψ s)) + φ s * e' * Real.exp (-ψ s)) s := by
  have hExp := hasDerivAt_exp_neg_comp hψ
  dsimp only [denom]
  refine ((hφ.mul (hExp.const_sub (1 : ℝ))).const_add (1 : ℝ)).congr_deriv ?_
  ring

private lemma hasDerivAt_lhsRatio_comp {φ ψ : ℝ → ℝ} {s x' e' : ℝ}
    (hφ : HasDerivAt φ x' s) (hψ : HasDerivAt ψ e' s) (hD : denom (ψ s) (φ s) ≠ 0) :
    HasDerivAt (fun r ↦ lhsRatio (φ r) (ψ r))
      ((Real.exp (-ψ s) / denom (ψ s) (φ s) ^ 2) * x' -
        φ s * (φ s + 1) * e' * Real.exp (-ψ s) / denom (ψ s) (φ s) ^ 2) s := by
  have hExp := hasDerivAt_exp_neg_comp hψ
  have hnum : HasDerivAt (fun r ↦ φ r * Real.exp (-ψ r))
      (x' * Real.exp (-ψ s) + φ s * (-e' * Real.exp (-ψ s))) s := hφ.mul hExp
  have hd := hasDerivAt_denom_comp hφ hψ
  have hD_unfold : 1 + φ s * (1 - Real.exp (-ψ s)) ≠ 0 := hD
  dsimp only [lhsRatio]
  refine (hnum.div hd hD).congr_deriv ?_
  unfold denom
  field_simp [hD_unfold]
  ring

private lemma hasDerivAt_charCoord_comp {ζ τ ψ φ : ℝ → ℝ} {s z' t' e' x' : ℝ}
    (hζ : HasDerivAt ζ z' s) (hτ : HasDerivAt τ t' s)
    (hψ : HasDerivAt ψ e' s) (hφ : HasDerivAt φ x' s) (hD : denom (ψ s) (φ s) ≠ 0) :
    HasDerivAt (fun r ↦ charCoord (ζ r) (τ r) (ψ r) (φ r))
      ((z' + (φ s + 1) * t') / denom (ψ s) (φ s) +
        ((τ s * Real.exp (-ψ s) - ζ s * (1 - Real.exp (-ψ s))) / denom (ψ s) (φ s) ^ 2) * x' -
        (ζ s + (φ s + 1) * τ s) * φ s * e' * Real.exp (-ψ s) / denom (ψ s) (φ s) ^ 2) s := by
  have hnum : HasDerivAt (fun r ↦ ζ r + (φ r + 1) * τ r)
      (z' + (x' * τ s + (φ s + 1) * t')) s := by
    refine (hζ.add ((hφ.add_const (1 : ℝ)).mul hτ)).congr_deriv ?_
    ring
  have hd := hasDerivAt_denom_comp hφ hψ
  have hD_unfold : 1 + φ s * (1 - Real.exp (-ψ s)) ≠ 0 := hD
  dsimp only [charCoord]
  refine (hnum.div hd hD).congr_deriv ?_
  unfold denom
  field_simp [hD_unfold]
  ring

private lemma hasDerivAt_implEq_comp {ζ τ ψ φ : ℝ → ℝ} {s z' t' e' x' : ℝ}
    (hζ : HasDerivAt ζ z' s) (hτ : HasDerivAt τ t' s)
    (hψ : HasDerivAt ψ e' s) (hφ : HasDerivAt φ x' s) (hD : denom (ψ s) (φ s) ≠ 0) :
    HasDerivAt (fun r ↦ implEq (ζ r, τ r, ψ r) (φ r))
      (implEqDerivX (ζ s) (τ s) (ψ s) (φ s) * x' -
        deriv baseProfile (charCoord (ζ s) (τ s) (ψ s) (φ s)) *
          ((z' + (φ s + 1) * t') / denom (ψ s) (φ s)) -
        φ s * (φ s + 1) * e' * Real.exp (-ψ s) / denom (ψ s) (φ s) ^ 2 +
        deriv baseProfile (charCoord (ζ s) (τ s) (ψ s) (φ s)) *
          (ζ s + (φ s + 1) * τ s) * φ s * e' * Real.exp (-ψ s) / denom (ψ s) (φ s) ^ 2) s := by
  have hlhs := hasDerivAt_lhsRatio_comp hφ hψ hD
  have hchar := hasDerivAt_charCoord_comp hζ hτ hψ hφ hD
  have hbase := (contDiff_baseProfile.differentiable (by simp) _).hasDerivAt.comp s hchar
  dsimp only [implEq]
  refine (hlhs.sub hbase).congr_deriv ?_
  unfold implEqDerivX
  ring

private lemma implEq_deriv_z_eq {z t ε : ℝ} (hp : (z, t, ε) ∈ paramBox) :
    implEqDerivX z t ε (gammaSymm z t ε) *
        partialFst (fun q ↦ gammaSymm q.1 q.2 ε) (z, t) =
      deriv baseProfile (charCoord z t ε (gammaSymm z t ε)) /
        denom ε (gammaSymm z t ε) := by
  obtain ⟨hz, ht, hε⟩ := mem_paramBox_iff.1 hp
  have hD : denom ε (gammaSymm z t ε) ≠ 0 :=
    denom_ne_zero hε (Ioo_subset_Icc_self (gammaSymm_mem_range hp))
  have hd := hasDerivAt_implEq_comp (hasDerivAt_id z) (hasDerivAt_const z t)
    (hasDerivAt_const z ε) (differentiableAt_gammaSymm_z hp).hasDerivAt hD
  have hzero : (fun z' ↦ implEq (z', t, ε) (gammaSymm z' t ε)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with z' hz'
    exact gammaSymm_implEq (mem_paramBox_iff.2 ⟨hz', ht, hε⟩)
  have heq := hd.unique ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hzero)
  dsimp only [id_eq] at heq
  rw [partialFst_def]
  dsimp only
  ring_nf at heq ⊢
  linarith

private lemma implEq_deriv_t_eq {z t ε : ℝ} (hp : (z, t, ε) ∈ paramBox) :
    implEqDerivX z t ε (gammaSymm z t ε) *
        partialSnd (fun q ↦ gammaSymm q.1 q.2 ε) (z, t) =
      (gammaSymm z t ε + 1) *
        (deriv baseProfile (charCoord z t ε (gammaSymm z t ε)) /
          denom ε (gammaSymm z t ε)) := by
  obtain ⟨hz, ht, hε⟩ := mem_paramBox_iff.1 hp
  have hD : denom ε (gammaSymm z t ε) ≠ 0 :=
    denom_ne_zero hε (Ioo_subset_Icc_self (gammaSymm_mem_range hp))
  have hd := hasDerivAt_implEq_comp (hasDerivAt_const t z) (hasDerivAt_id t)
    (hasDerivAt_const t ε) (differentiableAt_gammaSymm_t hp).hasDerivAt hD
  have hzero : (fun t' ↦ implEq (z, t', ε) (gammaSymm z t' ε)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht'
    exact gammaSymm_implEq (mem_paramBox_iff.2 ⟨hz, ht', hε⟩)
  have heq := hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero)
  dsimp only [id_eq] at heq
  rw [partialSnd_def]
  dsimp only
  ring_nf at heq ⊢
  linarith

/-- For every `(z, t, ε) ∈ paramBox`, the slice `(z, t) ↦ gammaSymm z t ε` satisfies the
nonlinear transport PDE `∂_t x = (x + 1) ∂_z x`. -/
theorem gammaSymm_pde {z t ε : ℝ} (hp : (z, t, ε) ∈ paramBox) :
    partialSnd (fun q ↦ gammaSymm q.1 q.2 ε) (z, t) =
      (gammaSymm z t ε + 1) * partialFst (fun q ↦ gammaSymm q.1 q.2 ε) (z, t) := by
  have hd_pos : 0 < implEqDerivX z t ε (gammaSymm z t ε) :=
    lt_trans (by norm_num) (implEqDerivX_pos hp (Ioo_subset_Icc_self (gammaSymm_mem_range hp)))
  have h1 := implEq_deriv_t_eq hp
  have h2 := implEq_deriv_z_eq hp
  have hprod : implEqDerivX z t ε (gammaSymm z t ε) *
      partialSnd (fun q ↦ gammaSymm q.1 q.2 ε) (z, t) =
      implEqDerivX z t ε (gammaSymm z t ε) *
        ((gammaSymm z t ε + 1) * partialFst (fun q ↦ gammaSymm q.1 q.2 ε) (z, t)) := by
    calc
      implEqDerivX z t ε (gammaSymm z t ε) *
          partialSnd (fun q ↦ gammaSymm q.1 q.2 ε) (z, t)
          = (gammaSymm z t ε + 1) *
              (deriv baseProfile (charCoord z t ε (gammaSymm z t ε)) /
                denom ε (gammaSymm z t ε)) := h1
      _ = (gammaSymm z t ε + 1) *
            (implEqDerivX z t ε (gammaSymm z t ε) *
              partialFst (fun q ↦ gammaSymm q.1 q.2 ε) (z, t)) := by rw [← h2]
      _ = implEqDerivX z t ε (gammaSymm z t ε) *
            ((gammaSymm z t ε + 1) * partialFst (fun q ↦ gammaSymm q.1 q.2 ε) (z, t)) := by
          ring
  exact mul_left_cancel₀ hd_pos.ne' hprod

/-- For all `|t| < 1 / 16` and `|ε| < 1 / 16`, `gammaSymm` satisfies the boundary condition
`x(1, t, ε) = 0`. -/
theorem gammaSymm_bc {t ε : ℝ} (ht : |t| < 1 / 16) (hε : |ε| < 1 / 16) :
    gammaSymm 1 t ε = 0 := by
  have hp : (1, t, ε) ∈ paramBox :=
    mem_paramBox_iff.2 ⟨by norm_num, mem_Ioo_16 ht, mem_Ioo_16 hε⟩
  have h0 : implEq (1, t, ε) 0 = 0 := by
    have ht' : 1 / 2 ≤ 1 + t := by linarith [(mem_Ioo_16 ht).1]
    simp [implEq, lhsRatio, charCoord, denom, baseProfile_eq_zero_of_le ht']
  exact gammaSymm_eq_of_implEq hp (by norm_num) h0

/-- For every `(z, t, ε) ∈ paramBox`, `gammaSymm z t ε` satisfies the symmetry Cauchy ODE
`∂_ε x = (x + 1 - z ∂_z x) x`. -/
theorem gammaSymm_cauchy {z t ε : ℝ} (hp : (z, t, ε) ∈ paramBox) :
    deriv (fun e ↦ gammaSymm z t e) ε =
      (gammaSymm z t ε + 1 - z * partialFst (fun q ↦ gammaSymm q.1 q.2 ε) (z, t)) *
        gammaSymm z t ε := by
  obtain ⟨hz, ht, hε⟩ := mem_paramBox_iff.1 hp
  set x := gammaSymm z t ε
  set xz := partialFst (fun q ↦ gammaSymm q.1 q.2 ε) (z, t)
  set xe := deriv (fun e' ↦ gammaSymm z t e') ε
  set D := denom ε x
  have hx_range : x ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := gammaSymm_mem_range hp
  have hD : D ≠ 0 := denom_ne_zero hε (Ioo_subset_Icc_self hx_range)
  have hD_unfold : 1 + x * (1 - Real.exp (-ε)) ≠ 0 := hD
  have hd := hasDerivAt_implEq_comp (hasDerivAt_const ε z) (hasDerivAt_const ε t)
    (hasDerivAt_id ε) (differentiableAt_gammaSymm_eps hp).hasDerivAt hD
  have hzero : (fun e' ↦ implEq (z, t, e') (gammaSymm z t e')) =ᶠ[𝓝 ε] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hε] with e' he'
    exact gammaSymm_implEq (mem_paramBox_iff.2 ⟨hz, ht, he'⟩)
  have heq := hd.unique ((hasDerivAt_const ε (0 : ℝ)).congr_of_eventuallyEq hzero)
  simp only [id_eq, mul_zero, add_zero, zero_div, sub_zero, mul_one] at heq
  have hzrel := implEq_deriv_z_eq hp
  have hderiv_pos : 0 < implEqDerivX z t ε x :=
    lt_trans (by norm_num) (implEqDerivX_pos hp (Ioo_subset_Icc_self hx_range))
  have hrhs : implEqDerivX z t ε x * ((x + 1 - z * xz) * x) =
      x * (x + 1) * Real.exp (-ε) / D ^ 2 -
        deriv baseProfile (charCoord z t ε x) *
          (z + (x + 1) * t) * x * Real.exp (-ε) / D ^ 2 := by
    have hsplit : implEqDerivX z t ε x * ((x + 1 - z * xz) * x) =
        x * (x + 1) * implEqDerivX z t ε x - z * x * (implEqDerivX z t ε x * xz) := by
      ring
    rw [hsplit, hzrel]
    dsimp only [D, x]
    unfold implEqDerivX denom
    field_simp [hD_unfold]
    ring
  have hmul : implEqDerivX z t ε x * xe = implEqDerivX z t ε x * ((x + 1 - z * xz) * x) := by
    change implEqDerivX z t ε x * xe - x * (x + 1) * Real.exp (-ε) / D ^ 2 +
      deriv baseProfile (charCoord z t ε x) * (z + (x + 1) * t) * x * Real.exp (-ε) / D ^ 2 = 0
      at heq
    linarith
  exact mul_left_cancel₀ hderiv_pos.ne' hmul

/-- At `ε = 0`, `gammaSymm z t 0` satisfies the fixed-point equation
`gammaSymm z t 0 = baseProfile (z + (gammaSymm z t 0 + 1) * t)`. -/
theorem gammaSymm_init {z t : ℝ} (hz : z ∈ Ioo (-1 / 2 : ℝ) (3 / 2))
    (ht : t ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) :
    gammaSymm z t 0 = baseProfile (z + (gammaSymm z t 0 + 1) * t) := by
  have hp : (z, t, 0) ∈ paramBox := mem_paramBox_iff.2 ⟨hz, ht, by norm_num⟩
  have h0 := gammaSymm_implEq hp
  simp only [implEq, lhsRatio, charCoord, denom, neg_zero, Real.exp_zero, sub_self, mul_zero,
    add_zero, mul_one, div_one] at h0
  exact sub_eq_zero.mp h0

/-- At `t = 0` and `ε = 0`, `gammaSymm z 0 0` equals `baseProfile z`. -/
theorem gammaSymm_init_zero {z : ℝ} (hz : z ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    gammaSymm z 0 0 = baseProfile z := by
  simpa using gammaSymm_init hz (t := 0) ⟨by norm_num, by norm_num⟩

/-! ### 5. Output Invariance and Distinct Initial Conditions on `(0, 1)` -/

/-- At `z = 0`, `gammaSymm 0 t ε` is strictly positive for all `|t| < 1 / 16` and `|ε| < 1 / 16`. -/
theorem gammaSymm_zero_pos {t ε : ℝ} (ht : |t| < 1 / 16) (hε : |ε| < 1 / 16) :
    0 < gammaSymm 0 t ε := by
  have htm : t ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := mem_Ioo_16 ht
  have hεm : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := mem_Ioo_16 hε
  have hp : (0, t, ε) ∈ paramBox := mem_paramBox_iff.2 ⟨by norm_num, htm, hεm⟩
  set x := gammaSymm 0 t ε
  have hx_range : x ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := gammaSymm_mem_range hp
  obtain ⟨hd_lo, _⟩ := denom_bounds hεm (Ioo_subset_Icc_self hx_range)
  have h0 := gammaSymm_implEq hp
  have hchar : charCoord 0 t ε x < 1 / 2 := by
    unfold charCoord
    rw [zero_add, div_lt_iff₀ (by linarith)]
    have hnum : (x + 1) * t < 5 / 64 := by
      have hx1 : 0 < x + 1 := by linarith [hx_range.1]
      have hx2 : x + 1 < 5 / 4 := by linarith [hx_range.2]
      have htabs : t < 1 / 16 := htm.2
      nlinarith
    linarith
  have hbase : 0 < baseProfile (charCoord 0 t ε x) := baseProfile_pos_of_lt hchar
  have hlhs : 0 < lhsRatio x ε := by
    unfold implEq at h0
    linarith
  unfold lhsRatio at hlhs
  have hnum_pos : 0 < x * Real.exp (-ε) := (div_pos_iff_of_pos_right (by linarith)).1 hlhs
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 hnum_pos

private lemma lhsRatio_zero_eq {t ε : ℝ} (ht : |t| < 1 / 16) (hε : |ε| < 1 / 16) :
    lhsRatio (gammaSymm 0 t ε) ε = gammaSymm 0 t 0 := by
  have htm : t ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := mem_Ioo_16 ht
  have hεm : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := mem_Ioo_16 hε
  have hp : (0, t, ε) ∈ paramBox := mem_paramBox_iff.2 ⟨by norm_num, htm, hεm⟩
  set x := gammaSymm 0 t ε
  set u := lhsRatio x ε
  set v := gammaSymm 0 t 0
  have hD : denom ε x ≠ 0 := denom_ne_zero hεm (Ioo_subset_Icc_self (gammaSymm_mem_range hp))
  have hD_unfold : 1 + x * (1 - Real.exp (-ε)) ≠ 0 := hD
  have hchar : charCoord 0 t ε x = (u + 1) * t := by
    dsimp only [u]
    unfold charCoord lhsRatio denom
    field_simp [hD_unfold]
    ring
  have hu : u - baseProfile ((u + 1) * t) = 0 := by
    dsimp only [u]
    rw [← hchar]
    exact gammaSymm_implEq hp
  have hv : v - baseProfile ((v + 1) * t) = 0 := by
    have h0 := gammaSymm_init (z := 0) (by norm_num) htm
    simpa [v] using sub_eq_zero.mpr h0
  set g : ℝ → ℝ := fun r ↦ r - baseProfile ((r + 1) * t)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (1 - deriv baseProfile ((r + 1) * t) * t) r := by
    intro r
    have ha : HasDerivAt (fun s : ℝ ↦ (s + 1) * t) t r := by
      simpa using ((hasDerivAt_id r).add_const (1 : ℝ)).mul_const t
    have hb := (contDiff_baseProfile.differentiable (by simp) ((r + 1) * t)).hasDerivAt.comp r ha
    exact (hasDerivAt_id r).sub hb
  have hg_pos : ∀ r : ℝ, 0 < 1 - deriv baseProfile ((r + 1) * t) * t := by
    intro r
    have hb : |deriv baseProfile ((r + 1) * t)| ≤ 1 / 8 := abs_deriv_baseProfile_le _
    have hmul : |deriv baseProfile ((r + 1) * t) * t| < 1 / 128 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (deriv baseProfile ((r + 1) * t)), abs_nonneg t]
    linarith [(abs_lt.1 hmul).2]
  have hmono : StrictMono g := strictMono_of_hasDerivAt_pos hg_deriv hg_pos
  exact hmono.injective (hu.trans hv.symm)

private lemma gammaSymm_output_formula {t ε : ℝ} (ht : |t| < 1 / 16) (hε : |ε| < 1 / 16) :
    partialFst (fun q ↦ gammaSymm q.1 q.2 ε) (0, t) / gammaSymm 0 t ε =
      deriv baseProfile ((gammaSymm 0 t 0 + 1) * t) /
        (gammaSymm 0 t 0 * (1 - t * deriv baseProfile ((gammaSymm 0 t 0 + 1) * t))) := by
  have htm : t ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := mem_Ioo_16 ht
  have hεm : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := mem_Ioo_16 hε
  have hp : (0, t, ε) ∈ paramBox := mem_paramBox_iff.2 ⟨by norm_num, htm, hεm⟩
  set x := gammaSymm 0 t ε
  set xz := partialFst (fun q ↦ gammaSymm q.1 q.2 ε) (0, t)
  set D := denom ε x
  set y₀ := gammaSymm 0 t 0
  set φ' := deriv baseProfile ((y₀ + 1) * t)
  have hx_pos : 0 < x := gammaSymm_zero_pos ht hε
  have hy₀_pos : 0 < y₀ := gammaSymm_zero_pos ht (by norm_num)
  have hD : D ≠ 0 := denom_ne_zero hεm (Ioo_subset_Icc_self (gammaSymm_mem_range hp))
  have hD_unfold : 1 + x * (1 - Real.exp (-ε)) ≠ 0 := hD
  have hlhs_eq : lhsRatio x ε = y₀ := lhsRatio_zero_eq ht hε
  have hchar : charCoord 0 t ε x = (y₀ + 1) * t := by
    rw [← hlhs_eq]
    unfold charCoord lhsRatio denom
    field_simp [hD_unfold]
    ring
  have hzrel := implEq_deriv_z_eq hp
  rw [hchar] at hzrel
  have hd_formula : implEqDerivX 0 t ε x = (Real.exp (-ε) / D ^ 2) * (1 - t * φ') := by
    simp only [implEqDerivX, D, hchar, φ', zero_mul, sub_zero]
    ring
  have hfactor : 1 - t * φ' ≠ 0 := by
    have hφ' : |φ'| ≤ 1 / 8 := abs_deriv_baseProfile_le _
    have hmul : |t * φ'| < 1 / 128 := by
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg φ']
    linarith [(abs_lt.1 hmul).2]
  have he : Real.exp (-ε) ≠ 0 := (Real.exp_pos _).ne'
  have hlhs_expand : x * Real.exp (-ε) = y₀ * D := by
    have h := hlhs_eq
    unfold lhsRatio at h
    exact (div_eq_iff hD).1 h
  rw [hd_formula] at hzrel
  have hxz_eq : xz * (Real.exp (-ε) * (1 - t * φ')) = φ' * D := by
    calc
      xz * (Real.exp (-ε) * (1 - t * φ'))
          = ((Real.exp (-ε) / D ^ 2) * (1 - t * φ') * xz) * D ^ 2 := by
            field_simp [hD]
      _ = (φ' / D) * D ^ 2 := by rw [hzrel]
      _ = φ' * D := by field_simp [hD]
  rw [div_eq_div_iff hx_pos.ne' (mul_ne_zero hy₀_pos.ne' hfactor)]
  have hmul_eq : xz * (y₀ * (1 - t * φ')) * (Real.exp (-ε) * D) =
      φ' * x * (Real.exp (-ε) * D) := by
    calc
      xz * (y₀ * (1 - t * φ')) * (Real.exp (-ε) * D)
          = (xz * (Real.exp (-ε) * (1 - t * φ'))) * (y₀ * D) := by ring
      _ = (φ' * D) * (x * Real.exp (-ε)) := by rw [hxz_eq, hlhs_expand]
      _ = φ' * x * (Real.exp (-ε) * D) := by ring
  exact mul_right_cancel₀ (mul_ne_zero he hD) hmul_eq

/-- For all `|t| < 1 / 16` and `|ε| < 1 / 16`, the point output `(∂_z x / x)|_{z=0}` is
invariant under the group parameter `ε`. -/
theorem gammaSymm_output_eq {t ε : ℝ} (ht : |t| < 1 / 16) (hε : |ε| < 1 / 16) :
    partialFst (fun q ↦ gammaSymm q.1 q.2 ε) (0, t) / gammaSymm 0 t ε =
      partialFst (fun q ↦ gammaSymm q.1 q.2 0) (0, t) / gammaSymm 0 t 0 := by
  rw [gammaSymm_output_formula ht hε, gammaSymm_output_formula ht (by norm_num)]

/-- For any `ε ∈ (-1/16, 1/16)` with `ε ≠ 0`, the symmetry changes the boundary value at `z = 0,
t = 0`: `gammaSymm 0 0 ε ≠ gammaSymm 0 0 0`. -/
theorem gammaSymm_zero_zero_ne {ε : ℝ} (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16))
    (hne : ε ≠ 0) :
    gammaSymm 0 0 ε ≠ gammaSymm 0 0 0 := by
  intro heq
  set x₀ := gammaSymm 0 0 0
  have hx₀_pos : 0 < x₀ := gammaSymm_zero_pos (by norm_num) (by norm_num)
  have hεabs : |ε| < 1 / 16 := abs_lt_16 hε
  have hlhs : lhsRatio (gammaSymm 0 0 ε) ε = x₀ := lhsRatio_zero_eq (by norm_num) hεabs
  rw [heq] at hlhs
  have hp000 : (0, 0, (0 : ℝ)) ∈ paramBox :=
    mem_paramBox_iff.2 ⟨by norm_num, by norm_num, by norm_num⟩
  have hD : denom ε x₀ ≠ 0 := denom_ne_zero hε (Ioo_subset_Icc_self (gammaSymm_mem_range hp000))
  unfold lhsRatio denom at hlhs hD
  rw [div_eq_iff hD] at hlhs
  have hprod : (x₀ + 1) * (1 - Real.exp (-ε)) = 0 := by
    have hmul : x₀ * ((x₀ + 1) * (1 - Real.exp (-ε))) = 0 := by linarith
    exact (mul_eq_zero.1 hmul).resolve_left hx₀_pos.ne'
  have hexp : Real.exp (-ε) = 1 := by
    have hx1 : x₀ + 1 ≠ 0 := by linarith
    linarith [(mul_eq_zero.1 hprod).resolve_left hx1]
  rw [Real.exp_eq_one_iff] at hexp
  exact hne (neg_eq_zero.1 hexp)

/-- For any `ε ∈ (-1/16, 1/16)` with `ε ≠ 0`, `gammaSymm · 0 ε` and `gammaSymm · 0 0` define
distinct initial profiles strictly inside the spatial domain `Ω = (0, 1)`. -/
theorem gammaSymm_init_ne {ε : ℝ} (hε : ε ∈ Ioo (-1 / 16 : ℝ) (1 / 16)) (hne : ε ≠ 0) :
    ∃ z ∈ Ioo (0 : ℝ) 1, gammaSymm z 0 ε ≠ gammaSymm z 0 0 := by
  have hpε : (0, 0, ε) ∈ paramBox := mem_paramBox_iff.2 ⟨by norm_num, by norm_num, hε⟩
  have hp0 : (0, 0, (0 : ℝ)) ∈ paramBox :=
    mem_paramBox_iff.2 ⟨by norm_num, by norm_num, by norm_num⟩
  have hcε : ContinuousAt (fun z : ℝ ↦ gammaSymm z 0 ε) 0 :=
    (differentiableAt_gammaSymm_z hpε).continuousAt
  have hc0 : ContinuousAt (fun z : ℝ ↦ gammaSymm z 0 0) 0 :=
    (differentiableAt_gammaSymm_z hp0).continuousAt
  have hdiff : ContinuousAt (fun z : ℝ ↦ gammaSymm z 0 ε - gammaSymm z 0 0) 0 :=
    hcε.sub hc0
  have hne0 : gammaSymm 0 0 ε - gammaSymm 0 0 0 ≠ 0 :=
    sub_ne_zero.2 (gammaSymm_zero_zero_ne hε hne)
  have hev : ∀ᶠ z in 𝓝 (0 : ℝ), gammaSymm z 0 ε - gammaSymm z 0 0 ≠ 0 :=
    hdiff.tendsto.eventually_ne hne0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
  set z₀ : ℝ := min (δ / 2) (1 / 2)
  refine ⟨z₀, ⟨lt_min (half_pos hδ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  have hz_ball : z₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  exact sub_ne_zero.1 (hball hz_ball)

end Papers.arxiv_1905_10933
