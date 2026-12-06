module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Claudio Arancibia-Ibarra, Michael Bode,
José Flores, Graeme Pettet, and Peter van Heijster, "Turing patterns in a diffusive
Holling-Tanner predator-prey model with an alternative food source for the predator",
arXiv:1912.08102 (v1), https://arxiv.org/abs/1912.08102. Original paper copyright (c) 2019
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Temporal Dynamics of the Modified Holling–Tanner Predator-Prey System

Reaction kinetics and diffusion-free temporal dynamics of the modified Holling–Tanner
predator-prey model with an alternative food source for the predator on `ℝ × ℝ`: dimensional
smoothness across `N = 0` (`c > 0`), nondimensional Kolmogorov quadrant invariance, global forward
well-posedness on `[0, ∞)`, global attraction to `Φ`, nullclines and coexistence equilibria,
Jacobian linearization, boundary and coexistence stability, and `(0, C)` `H₂`-sign witnesses.

## Main declarations

* `Papers.arxiv_1912_08102.htDimPreyReaction`, `Papers.arxiv_1912_08102.htDimPredatorReaction`,
  `Papers.arxiv_1912_08102.htDimVectorField`, `Papers.arxiv_1912_08102.contDiffOn_htDimVectorField`,
  `Papers.arxiv_1912_08102.contDiffAt_htDimVectorField_of_fst_nonneg`,
  `Papers.arxiv_1912_08102.htPreyPerCapita`, `Papers.arxiv_1912_08102.htPredatorPerCapita`,
  `Papers.arxiv_1912_08102.htPreyReaction`, `Papers.arxiv_1912_08102.htPredatorReaction`,
  `Papers.arxiv_1912_08102.htVectorField`, `Papers.arxiv_1912_08102.htDomain`,
  `Papers.arxiv_1912_08102.isOpen_htDomain`, `Papers.arxiv_1912_08102.contDiffOn_htVectorField`,
  `Papers.arxiv_1912_08102.contDiffAt_htVectorField`, `Papers.arxiv_1912_08102.htFirstQuadrant`,
  `Papers.arxiv_1912_08102.htPosQuadrant`, `Papers.arxiv_1912_08102.htAttractingBox`,
  `Papers.arxiv_1912_08102.isCompact_htAttractingBox`,
  `Papers.arxiv_1912_08102.convex_htAttractingBox`,
  `Papers.arxiv_1912_08102.isPositivelyInvariant_htVectorField_preyZero`,
  `Papers.arxiv_1912_08102.isPositivelyInvariant_htVectorField_predatorZero`,
  `Papers.arxiv_1912_08102.isPositivelyInvariant_htVectorField_htFirstQuadrant`,
  `Papers.arxiv_1912_08102.isPositivelyInvariant_htVectorField_htPosQuadrant`,
  `Papers.arxiv_1912_08102.isPositivelyInvariant_htVectorField_htAttractingBox`,
  `Papers.arxiv_1912_08102.existsUnique_globalForwardODESol_htVectorField`,
  `Papers.arxiv_1912_08102.eventually_mem_thickened_htAttractingBox`,
  `Papers.arxiv_1912_08102.tendsto_infDist_htAttractingBox_zero`.
* `Papers.arxiv_1912_08102.htH1`, `Papers.arxiv_1912_08102.htH2`,
  `Papers.arxiv_1912_08102.htDelta`, `Papers.arxiv_1912_08102.htU1`, `Papers.arxiv_1912_08102.htU2`,
  `Papers.arxiv_1912_08102.htP1`, `Papers.arxiv_1912_08102.htP2`,
  `Papers.arxiv_1912_08102.htPreyReaction_eq_zero_iff`,
  `Papers.arxiv_1912_08102.htPredatorReaction_eq_zero_iff`,
  `Papers.arxiv_1912_08102.htCoexistence_poly_eq`,
  `Papers.arxiv_1912_08102.htCoexistence_quad_eq_zero_iff`, `Papers.arxiv_1912_08102.htU1_le_htU2`,
  `Papers.arxiv_1912_08102.lt_one_and_mem_htAttractingBox_of_coexistence_root`,
  `Papers.arxiv_1912_08102.htVectorField_eq_zero_iff_mem_htFirstQuadrant`,
  `Papers.arxiv_1912_08102.htDelta_pos_and_htU1_pos_iff`, `Papers.arxiv_1912_08102.htJacobian`,
  `Papers.arxiv_1912_08102.hasFDerivAt_htVectorField`,
  `Papers.arxiv_1912_08102.htJacobian_htP2_zero_zero`,
  `Papers.arxiv_1912_08102.htJacobian_htP2_trace`, `Papers.arxiv_1912_08102.htJacobian_htP2_det`,
  `Papers.arxiv_1912_08102.htJacobian_htP1_det`,
  `Papers.arxiv_1912_08102.not_isLyapunovStable_htVectorField_origin`,
  `Papers.arxiv_1912_08102.not_isLyapunovStable_htVectorField_preyOnly`,
  `Papers.arxiv_1912_08102.isLocallyAsymptoticallyStable_htVectorField_predatorOnly_of_htH2_neg`,
  `Papers.arxiv_1912_08102.htJacobian_predatorOnly_det_eq_zero_of_htH2_eq_zero`,
  `Papers.arxiv_1912_08102.not_isLyapunovStable_htVectorField_predatorOnly_of_htH2_pos`,
  `Papers.arxiv_1912_08102.erratum_predatorOnly_htH2_neg_not_saddle`,
  `Papers.arxiv_1912_08102.erratum_predatorOnly_htH2_pos_not_stable`,
  `Papers.arxiv_1912_08102.not_isLyapunovStable_htVectorField_htP1`,
  `Papers.arxiv_1912_08102.isLocallyAsymptoticallyStable_htVectorField_htP2`.

## Source correspondence

* `arXiv:1912.08102v1` (`DMHT_preprint.tex`): Section 1 (Eq. `(1)` `eq01`,
  `DMHT_preprint.tex:54-60`), Section 2 (`model`, `DMHT_preprint.tex:68-120`: Eq. `(2)` `eq03` @
  `DMHT_preprint.tex:70-75`, Eq. `(3)` `ODEeq03` @ `DMHT_preprint.tex:77-82`, Eq. `(4)` `delta` @
  `DMHT_preprint.tex:84-87`, Eq. `(5)` `phi` @ `DMHT_preprint.tex:89-91`, and Table 1 `T01` @
  `DMHT_preprint.tex:92-111`).

## Formalization Notes

* In `arXiv:1912.08102v1` (`DMHT_preprint.tex`, Section 2 `model`, `DMHT_preprint.tex:88`),
  `(0, C)` is stated to be a saddle if `H₂ < 0` and a stable node if `H₂ > 0`. Its Jacobian has
  diagonal entries `H₂ / A` and `-S` (`det = -S * H₂ / A`, `trace = H₂ / A - S`), so for
  `A, C, Q, S > 0` (`A < 1`), `(0, C)` is locally asymptotically stable when `H₂ < 0` and not
  Lyapunov stable when `H₂ > 0` (matching `DMHT_preprint.tex:115-119`); see
  `erratum_predatorOnly_htH2_neg_not_saddle` and `erratum_predatorOnly_htH2_pos_not_stable`.
-/

public section

open Filter Matrix Metric ODE Set Topology

namespace Papers.arxiv_1912_08102

/-! ### 1. Dimensional and Nondimensional Reaction Vector Fields and Smoothness -/

noncomputable section VectorFields
/-- Dimensional prey reaction rate `r N (1 - N / K) - q N P / (N + a)` on `ℝ × ℝ`. -/
@[expose, nolint defsWithUnderscore]
def htDimPreyReaction (r K q a : ℝ) (z : ℝ × ℝ) : ℝ :=
  r * z.1 * (1 - z.1 / K) - q * z.1 * z.2 / (z.1 + a)
/-- Dimensional predator reaction rate `s P (1 - P / (h N + c))` with alternative food `c`. -/
@[expose, nolint defsWithUnderscore]
def htDimPredatorReaction (s h c : ℝ) (z : ℝ × ℝ) : ℝ :=
  s * z.2 * (1 - z.2 / (h * z.1 + c))
/-- Dimensional modified Holling–Tanner reaction vector field on `ℝ × ℝ`. -/
@[expose, nolint defsWithUnderscore]
def htDimVectorField (r s h K q a c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (htDimPreyReaction r K q a z, htDimPredatorReaction s h c z)
theorem htDimPreyReaction_def (r K q a : ℝ) (z : ℝ × ℝ) :
    htDimPreyReaction r K q a z = r * z.1 * (1 - z.1 / K) - q * z.1 * z.2 / (z.1 + a) := rfl
theorem htDimPredatorReaction_def (s h c : ℝ) (z : ℝ × ℝ) :
    htDimPredatorReaction s h c z = s * z.2 * (1 - z.2 / (h * z.1 + c)) := rfl
theorem htDimVectorField_def (r s h K q a c : ℝ) (z : ℝ × ℝ) :
    htDimVectorField r s h K q a c z =
      (htDimPreyReaction r K q a z, htDimPredatorReaction s h c z) := rfl
@[simp, grind =] theorem htDimPreyReaction_mk (r K q a N P : ℝ) :
    htDimPreyReaction r K q a (N, P) = r * N * (1 - N / K) - q * N * P / (N + a) := rfl
@[simp, grind =] theorem htDimPredatorReaction_mk (s h c N P : ℝ) :
    htDimPredatorReaction s h c (N, P) = s * P * (1 - P / (h * N + c)) := rfl
@[simp, grind =] theorem htDimVectorField_mk (r s h K q a c N P : ℝ) :
    htDimVectorField r s h K q a c (N, P) =
      (htDimPreyReaction r K q a (N, P), htDimPredatorReaction s h c (N, P)) := rfl
@[simp, grind =] theorem htDimVectorField_fst (r s h K q a c : ℝ) (z : ℝ × ℝ) :
    (htDimVectorField r s h K q a c z).1 = htDimPreyReaction r K q a z := rfl
@[simp, grind =] theorem htDimVectorField_snd (r s h K q a c : ℝ) (z : ℝ × ℝ) :
    (htDimVectorField r s h K q a c z).2 = htDimPredatorReaction s h c z := rfl
/-- Smoothness (`C^∞`) of `htDimVectorField` on `{z | -a < z.1 ∧ -c < h * z.1}`. -/
theorem contDiffOn_htDimVectorField (r s h K q a c : ℝ) :
    ContDiffOn ℝ ⊤ (htDimVectorField r s h K q a c) {z : ℝ × ℝ | -a < z.1 ∧ -c < h * z.1} :=
  (((contDiffOn_const.mul contDiffOn_fst).mul
      (contDiffOn_const.sub (contDiffOn_fst.div_const K))).sub
    (((contDiffOn_const.mul contDiffOn_fst).mul contDiffOn_snd).div
      (contDiffOn_fst.add contDiffOn_const) fun _ hz ↦ by linarith [hz.1])).prodMk
  ((contDiffOn_const.mul contDiffOn_snd).mul (contDiffOn_const.sub (contDiffOn_snd.div
    ((contDiffOn_const.mul contDiffOn_fst).add contDiffOn_const) fun _ hz ↦ by linarith [hz.2])))
/-- Smoothness (`C^∞`) of `htDimVectorField` across `0 ≤ z.1` when `0 < a, c` and `0 ≤ h`. -/
theorem contDiffAt_htDimVectorField_of_fst_nonneg {r s h K q a c : ℝ} {z : ℝ × ℝ}
    (ha : 0 < a) (hh : 0 ≤ h) (hc : 0 < c) (hz : 0 ≤ z.1) :
    ContDiffAt ℝ ⊤ (htDimVectorField r s h K q a c) z :=
  (contDiffOn_htDimVectorField r s h K q a c).contDiffAt <|
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst))).mem_nhds
      (⟨by linarith, by nlinarith⟩ : z ∈ {w : ℝ × ℝ | -a < w.1 ∧ -c < h * w.1})

/-- Nondimensional per-capita prey growth rate `F(u, v) = (1 - u) - Q v / (u + A)`. -/
@[expose, nolint defsWithUnderscore]
def htPreyPerCapita (A Q : ℝ) (z : ℝ × ℝ) : ℝ := (1 - z.1) - Q * z.2 / (z.1 + A)
/-- Nondimensional per-capita predator growth rate `G(u, v) = S (1 - v / (u + C))`. -/
@[expose, nolint defsWithUnderscore]
def htPredatorPerCapita (C S : ℝ) (z : ℝ × ℝ) : ℝ := S * (1 - z.2 / (z.1 + C))
/-- Nondimensional prey reaction term `u F(u, v)` on `ℝ × ℝ`. -/
@[expose, nolint defsWithUnderscore]
def htPreyReaction (A Q : ℝ) (z : ℝ × ℝ) : ℝ := z.1 * htPreyPerCapita A Q z
/-- Nondimensional predator reaction term `v G(u, v)` on `ℝ × ℝ`. -/
@[expose, nolint defsWithUnderscore]
def htPredatorReaction (C S : ℝ) (z : ℝ × ℝ) : ℝ := z.2 * htPredatorPerCapita C S z
/-- Nondimensional modified Holling–Tanner planar vector field `(u F(u, v), v G(u, v))`. -/
@[expose, nolint defsWithUnderscore]
def htVectorField (A C Q S : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (htPreyReaction A Q z, htPredatorReaction C S z)
/-- Natural nonsingular open domain `{z : ℝ × ℝ | -A < z.1 ∧ -C < z.1}` of `htVectorField`. -/
@[expose, nolint defsWithUnderscore]
def htDomain (A C : ℝ) : Set (ℝ × ℝ) := {z | -A < z.1 ∧ -C < z.1}
theorem htPreyPerCapita_def (A Q : ℝ) (z : ℝ × ℝ) :
    htPreyPerCapita A Q z = (1 - z.1) - Q * z.2 / (z.1 + A) := rfl
theorem htPredatorPerCapita_def (C S : ℝ) (z : ℝ × ℝ) :
    htPredatorPerCapita C S z = S * (1 - z.2 / (z.1 + C)) := rfl
theorem htPreyReaction_def (A Q : ℝ) (z : ℝ × ℝ) :
    htPreyReaction A Q z = z.1 * htPreyPerCapita A Q z := rfl
theorem htPredatorReaction_def (C S : ℝ) (z : ℝ × ℝ) :
    htPredatorReaction C S z = z.2 * htPredatorPerCapita C S z := rfl
theorem htVectorField_def (A C Q S : ℝ) (z : ℝ × ℝ) :
    htVectorField A C Q S z = (htPreyReaction A Q z, htPredatorReaction C S z) := rfl
theorem htDomain_def (A C : ℝ) : htDomain A C = {z | -A < z.1 ∧ -C < z.1} := rfl
@[simp, grind =] theorem htPreyPerCapita_mk (A Q u v : ℝ) :
    htPreyPerCapita A Q (u, v) = (1 - u) - Q * v / (u + A) := rfl
@[simp, grind =] theorem htPredatorPerCapita_mk (C S u v : ℝ) :
    htPredatorPerCapita C S (u, v) = S * (1 - v / (u + C)) := rfl
@[simp, grind =] theorem htPreyReaction_mk (A Q u v : ℝ) :
    htPreyReaction A Q (u, v) = u * htPreyPerCapita A Q (u, v) := rfl
@[simp, grind =] theorem htPredatorReaction_mk (C S u v : ℝ) :
    htPredatorReaction C S (u, v) = v * htPredatorPerCapita C S (u, v) := rfl
@[simp, grind =] theorem htVectorField_mk (A C Q S u v : ℝ) :
    htVectorField A C Q S (u, v) = (htPreyReaction A Q (u, v), htPredatorReaction C S (u, v)) := rfl
@[simp, grind =] theorem htVectorField_fst (A C Q S : ℝ) (z : ℝ × ℝ) :
    (htVectorField A C Q S z).1 = htPreyReaction A Q z := rfl
@[simp, grind =] theorem htVectorField_snd (A C Q S : ℝ) (z : ℝ × ℝ) :
    (htVectorField A C Q S z).2 = htPredatorReaction C S z := rfl
@[simp, grind =] theorem mem_htDomain_iff {A C : ℝ} {z : ℝ × ℝ} :
    z ∈ htDomain A C ↔ -A < z.1 ∧ -C < z.1 := Iff.rfl
/-- `htDomain A C` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_htDomain (A C : ℝ) : IsOpen (htDomain A C) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_fst)
/-- `htVectorField A C Q S` is `C^∞` on `htDomain A C`. -/
theorem contDiffOn_htVectorField (A C Q S : ℝ) :
    ContDiffOn ℝ ⊤ (htVectorField A C Q S) (htDomain A C) :=
  (contDiffOn_fst.mul <| (contDiffOn_const.sub contDiffOn_fst).sub <|
    (contDiffOn_const.mul contDiffOn_snd).div
      (contDiffOn_fst.add contDiffOn_const) fun _ hz ↦ by linarith [hz.1]).prodMk
  (contDiffOn_snd.mul <| contDiffOn_const.mul <| contDiffOn_const.sub <|
    contDiffOn_snd.div (contDiffOn_fst.add contDiffOn_const) fun _ hz ↦ by linarith [hz.2])
/-- `htVectorField A C Q S` is `C^∞` at `z` whenever `-A < z.1` and `-C < z.1`. -/
theorem contDiffAt_htVectorField {A C Q S : ℝ} {z : ℝ × ℝ} (hzA : -A < z.1) (hzC : -C < z.1) :
    ContDiffAt ℝ ⊤ (htVectorField A C Q S) z :=
  (contDiffOn_htVectorField A C Q S).contDiffAt ((isOpen_htDomain A C).mem_nhds ⟨hzA, hzC⟩)
private lemma locallyLipschitzOn_htDomain_htVectorField (A C Q S : ℝ) :
    LocallyLipschitzOn (htDomain A C) (htVectorField A C Q S) := fun _ hz ↦
  let ⟨K, U, hU, hK⟩ := ((contDiffAt_htVectorField (Q := Q) (S := S) hz.1 hz.2).of_le
    le_top).exists_lipschitzOnWith; ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
end VectorFields

/-! ### 2. Kolmogorov Invariance, Global Forward Well-Posedness, and Attracting Box `Φ` -/

noncomputable section InvarianceAndGlobalFlow
/-- Closed first quadrant `{z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2}`. -/
@[expose, nolint defsWithUnderscore]
def htFirstQuadrant : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}
/-- Strictly positive open quadrant `{z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2}`. -/
@[expose, nolint defsWithUnderscore]
def htPosQuadrant : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}
/-- Compact attracting rectangle `Φ = {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 + C}`. -/
@[expose, nolint defsWithUnderscore]
def htAttractingBox (C : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 + C}
theorem htFirstQuadrant_def : htFirstQuadrant = {z | 0 ≤ z.1 ∧ 0 ≤ z.2} := rfl
theorem htPosQuadrant_def : htPosQuadrant = {z | 0 < z.1 ∧ 0 < z.2} := rfl
theorem htAttractingBox_def (C : ℝ) :
    htAttractingBox C = {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 + C} := rfl
@[simp, grind =] theorem mem_htFirstQuadrant_iff {z : ℝ × ℝ} :
    z ∈ htFirstQuadrant ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 := Iff.rfl
@[simp, grind =] theorem mem_htPosQuadrant_iff {z : ℝ × ℝ} :
    z ∈ htPosQuadrant ↔ 0 < z.1 ∧ 0 < z.2 := Iff.rfl
@[simp, grind =] theorem mem_htAttractingBox_iff {C : ℝ} {z : ℝ × ℝ} :
    z ∈ htAttractingBox C ↔ 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 + C := Iff.rfl
/-- `htFirstQuadrant` is closed in `ℝ × ℝ`. -/
theorem isClosed_htFirstQuadrant : IsClosed htFirstQuadrant :=
  (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd)
private lemma htAttractingBox_eq_prod (C : ℝ) :
    htAttractingBox C = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 + C) := by
  ext ⟨u, v⟩; simp only [mem_htAttractingBox_iff, mem_prod, mem_Icc]; tauto
/-- `htAttractingBox C` is compact in `ℝ × ℝ`. -/
theorem isCompact_htAttractingBox (C : ℝ) : IsCompact (htAttractingBox C) := by
  rw [htAttractingBox_eq_prod]; exact isCompact_Icc.prod isCompact_Icc
/-- `htAttractingBox C` is closed in `ℝ × ℝ`. -/
theorem isClosed_htAttractingBox (C : ℝ) : IsClosed (htAttractingBox C) :=
  (isCompact_htAttractingBox C).isClosed
/-- `htAttractingBox C` is convex. -/
theorem convex_htAttractingBox (C : ℝ) : Convex ℝ (htAttractingBox C) := by
  rw [htAttractingBox_eq_prod]; exact (convex_Icc 0 1).prod (convex_Icc 0 (1 + C))

variable {A C Q S : ℝ}
private lemma exp_integral_coord {τ : ℝ} (g y : ℝ → ℝ) (hτ : 0 ≤ τ) (hg : ContinuousOn g (Icc 0 τ))
    (hd : ∀ u ∈ Icc 0 τ, HasDerivWithinAt y (y u * g u) (Icc 0 τ) u) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    y t = Real.exp (∫ s in 0..t, g s) * y 0 :=
  TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg
    (fun u hu ↦ by simpa [smul_eq_mul, mul_comm] using hd u hu) ⟨le_rfl, hτ⟩ ht

private lemma kolmogorov_exp_of_local {T : ℝ} {z₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hA : 0 < A) (hC : 0 < C) (hz₀ : 0 ≤ z₀.1)
    (hx : IsLocalForwardODESol (htVectorField A C Q S) univ z₀ T x) : ∀ t ∈ Icc 0 T,
      (x t).1 = Real.exp (∫ s in 0..t, htPreyPerCapita A Q (x s)) * z₀.1 ∧
      (x t).2 = Real.exp (∫ s in 0..t, htPredatorPerCapita C S (x s)) * z₀.2 := by
  have hexp_on : ∀ {τ : ℝ}, τ ∈ Icc 0 T → (∀ s ∈ Icc 0 τ, (x s).1 + A ≠ 0) →
      ∀ t ∈ Icc 0 τ, (x t).1 = Real.exp (∫ s in 0..t, htPreyPerCapita A Q (x s)) * z₀.1 :=
    fun {τ} hτ hden t ht ↦ by
      have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
      have hxτ := hx.continuousOn.mono hsub
      simpa only [hx.apply_zero] using exp_integral_coord (fun s ↦ htPreyPerCapita A Q (x s))
        (fun s ↦ (x s).1) hτ.1
        ((continuousOn_const.sub (continuous_fst.comp_continuousOn hxτ)).sub <|
          (continuousOn_const.mul (continuous_snd.comp_continuousOn hxτ)).div
            ((continuous_fst.comp_continuousOn hxτ).add continuousOn_const) hden)
        (fun u hu ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
          (hx.hasDerivWithinAt (hsub hu))).mono hsub) ht
  have hfst : ∀ t ∈ Icc 0 T,
      (x t).1 = Real.exp (∫ s in 0..t, htPreyPerCapita A Q (x s)) * z₀.1 := by
    refine hexp_on ⟨hx.nonneg, le_rfl⟩ fun t ht ↦ ?_
    suffices -A / 2 < (x t).1 by linarith
    by_contra hnot; push Not at hnot
    let B : Set ℝ := {s ∈ Icc 0 t | (x s).1 ≤ -A / 2}; let t₁ := sInf B
    have hxc := continuous_fst.comp_continuousOn (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))
    have ht₁ : t₁ ∈ B := (hxc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1.1 fun h0 ↦ by
      have : (x 0).1 ≤ -A / 2 := h0 ▸ ht₁.2; rw [hx.apply_zero] at this; linarith
    have h_ico : ∀ s ∈ Ico 0 t₁, -A / 2 < (x s).1 := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact not_le_of_gt hs.2 (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht₁.1.2⟩, hle⟩)
    have ht₁_ge : -A / 2 ≤ (x t₁).1 := by
      have hc := (hxc t₁ ht₁.1).mono fun s (hs : s ∈ Ico 0 t₁) ↦ ⟨hs.1, hs.2.le.trans ht₁.1.2⟩
      have : (𝓝[Ico 0 t₁] t₁).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
      exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs ↦ (h_ico s hs).le)
    have hval := hexp_on ⟨ht₁_pos.le, ht₁.1.2.trans ht.2⟩
      (fun s hs ↦ hs.2.eq_or_lt.elim (fun h ↦ by subst h; linarith)
        (fun hslt ↦ by linarith [h_ico s ⟨hs.1, hslt⟩])) t₁ ⟨ht₁_pos.le, le_rfl⟩
    linarith [ht₁.2, hval ▸ mul_nonneg (Real.exp_pos _).le hz₀]
  refine fun t ht ↦ ⟨hfst t ht, ?_⟩
  simpa only [hx.apply_zero] using exp_integral_coord (fun s ↦ htPredatorPerCapita C S (x s))
    (fun s ↦ (x s).2) hx.nonneg
    (continuousOn_const.mul <| continuousOn_const.sub <|
      (continuous_snd.comp_continuousOn hx.continuousOn).div
        ((continuous_fst.comp_continuousOn hx.continuousOn).add continuousOn_const)
        fun s hs ↦ by linarith [(hfst s hs) ▸ mul_nonneg (Real.exp_pos _).le hz₀])
    (fun u hu ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (hx.hasDerivWithinAt hu)) ht

private lemma nonneg_of_local {T : ℝ} {z₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} (hA : 0 < A) (hC : 0 < C)
    (hz₀ : z₀ ∈ htFirstQuadrant) (hx : IsLocalForwardODESol (htVectorField A C Q S) univ z₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t ∈ htFirstQuadrant :=
  let ⟨h1, h2⟩ := kolmogorov_exp_of_local hA hC hz₀.1 hx t ht
  ⟨h1 ▸ mul_nonneg (Real.exp_pos _).le hz₀.1, h2 ▸ mul_nonneg (Real.exp_pos _).le hz₀.2⟩

/-- `{z | z.1 = 0 ∧ 0 ≤ z.2}` is positively invariant for `htVectorField` when `0 < A, C`. -/
theorem isPositivelyInvariant_htVectorField_preyZero (hA : 0 < A) (hC : 0 < C) :
    IsPositivelyInvariant (htVectorField A C Q S) {z : ℝ × ℝ | z.1 = 0 ∧ 0 ≤ z.2} := by
  intro x hx ⟨hx1, hx2⟩ t ht
  obtain ⟨h1, h2⟩ := kolmogorov_exp_of_local hA hC hx1.ge (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩
  exact ⟨by rw [h1, hx1, mul_zero], h2 ▸ mul_nonneg (Real.exp_pos _).le hx2⟩
/-- `{z | 0 ≤ z.1 ∧ z.2 = 0}` is positively invariant for `htVectorField` when `0 < A, C`. -/
theorem isPositivelyInvariant_htVectorField_predatorZero (hA : 0 < A) (hC : 0 < C) :
    IsPositivelyInvariant (htVectorField A C Q S) {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.2 = 0} := by
  intro x hx ⟨hx1, hx2⟩ t ht
  obtain ⟨h1, h2⟩ := kolmogorov_exp_of_local hA hC hx1 (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩
  exact ⟨h1 ▸ mul_nonneg (Real.exp_pos _).le hx1, by rw [h2, hx2, mul_zero]⟩
/-- `htFirstQuadrant` is positively invariant for `htVectorField` when `0 < A, C`. -/
theorem isPositivelyInvariant_htVectorField_htFirstQuadrant (hA : 0 < A) (hC : 0 < C) :
    IsPositivelyInvariant (htVectorField A C Q S) htFirstQuadrant := by
  intro x hx hz₀ t ht; exact nonneg_of_local (x := x) hA hC hz₀ (hx.restrict_Icc ht) ⟨ht, le_rfl⟩
/-- `htPosQuadrant` is positively invariant for `htVectorField` when `0 < A, C`. -/
theorem isPositivelyInvariant_htVectorField_htPosQuadrant (hA : 0 < A) (hC : 0 < C) :
    IsPositivelyInvariant (htVectorField A C Q S) htPosQuadrant := by
  intro x hx ⟨hx1, hx2⟩ t ht
  obtain ⟨h1, h2⟩ := kolmogorov_exp_of_local (x := x) hA hC hx1.le (hx.restrict_Icc ht) t
    ⟨ht, le_rfl⟩
  exact ⟨h1 ▸ mul_pos (Real.exp_pos _) hx1, h2 ▸ mul_pos (Real.exp_pos _) hx2⟩
private lemma sub_le_exp_of_deriv_le_logistic {y y' : ℝ → ℝ} {a b r K : ℝ}
    (hr : 0 ≤ r) (hK : 0 < K) (hy : ContinuousOn y (Icc a b))
    (hyd : ∀ s ∈ Ico a b, HasDerivWithinAt y (y' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, y' s ≤ r * y s * (1 - y s / K)) {t : ℝ} (ht : t ∈ Icc a b) :
    y t - K ≤ (y a - K) * Real.exp (-(r * (t - a))) :=
  le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ y s - K)
    (hy.sub continuousOn_const) (fun s hs ↦ (hyd s hs).sub_const K) (fun s hs ↦ by
      have hsq : 0 ≤ r * (y s - K) ^ 2 / K := div_nonneg (mul_nonneg hr (sq_nonneg _)) hK.le
      have hid : -r * (y s - K) - r * y s * (1 - y s / K) = r * (y s - K) ^ 2 / K := by
        field_simp [hK.ne']; ring
      linarith [hle s hs]) ht

private lemma fst_sub_one_le_exp_of_local {T : ℝ} {z₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 ≤ Q) (hz₀ : z₀ ∈ htFirstQuadrant)
    (hx : IsLocalForwardODESol (htVectorField A C Q S) univ z₀ T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t).1 - 1 ≤ (z₀.1 - 1) * Real.exp (-t) := by
  have h := sub_le_exp_of_deriv_le_logistic (y := fun s ↦ (x s).1) zero_le_one zero_lt_one
    (continuous_fst.comp_continuousOn hx.continuousOn) (fun s hs ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', htVectorField_fst] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt_Ici hs)) (fun s hs ↦ by
      obtain ⟨hu, hv⟩ := nonneg_of_local hA hC hz₀ hx (Ico_subset_Icc_self hs)
      have hpred : 0 ≤ (x s).1 * (Q * (x s).2 / ((x s).1 + A)) :=
        mul_nonneg hu (div_nonneg (mul_nonneg hQ hv) (by linarith))
      rw [htPreyReaction_def, htPreyPerCapita_def]; linarith [show (x s).1 * ((1 - (x s).1) -
        Q * (x s).2 / ((x s).1 + A)) = 1 * (x s).1 * (1 - (x s).1 / 1) -
        (x s).1 * (Q * (x s).2 / ((x s).1 + A)) by ring]) ht
  simpa only [hx.apply_zero, one_mul, sub_zero] using h

private lemma snd_sub_le_exp_of_fst_le_Icc {a b M : ℝ} {x : ℝ → ℝ × ℝ}
    (hC : 0 < C) (hS : 0 ≤ S) (hM : 0 ≤ M) (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt (fun r ↦ (x r).2)
      (htPredatorReaction C S (x s)) (Ici s) s)
    (hu_nn : ∀ s ∈ Icc a b, 0 ≤ (x s).1) (hu_le : ∀ s ∈ Icc a b, (x s).1 ≤ M)
    (hv_nn : ∀ s ∈ Icc a b, 0 ≤ (x s).2) {t : ℝ} (ht : t ∈ Icc a b) :
    (x t).2 - (M + C) ≤ ((x a).2 - (M + C)) * Real.exp (-(S * (t - a))) :=
  sub_le_exp_of_deriv_le_logistic (y := fun s ↦ (x s).2) hS (by linarith)
    (continuous_snd.comp_continuousOn hx_cont) hx_deriv (fun s hs ↦ by
      have hs' := Ico_subset_Icc_self hs
      have hdiv : (x s).2 / (M + C) ≤ (x s).2 / ((x s).1 + C) :=
        div_le_div_of_nonneg_left (hv_nn s hs') (by linarith [hu_nn s hs'])
          (by linarith [hu_le s hs'])
      rw [htPredatorReaction_def, htPredatorPerCapita_def]
      calc (x s).2 * (S * (1 - (x s).2 / ((x s).1 + C)))
        _ = (S * (x s).2) * (1 - (x s).2 / ((x s).1 + C)) := by ring
        _ ≤ S * (x s).2 * (1 - (x s).2 / (M + C)) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hS (hv_nn s hs'))) ht

private lemma hasDerivWithinAt_snd_of_local {T s : ℝ} {Ω : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ}
    {x : ℝ → ℝ × ℝ} (hx : IsLocalForwardODESol (htVectorField A C Q S) Ω z₀ T x)
    (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (fun r ↦ (x r).2) (htPredatorReaction C S (x s)) (Ici s) s := by
  simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', htVectorField_snd] using
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs)
/-- `htAttractingBox C` is positively invariant when `0 < A`, `0 < C`, `0 ≤ Q`, and `0 ≤ S`. -/
theorem isPositivelyInvariant_htVectorField_htAttractingBox
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 ≤ Q) (hS : 0 ≤ S) :
    IsPositivelyInvariant (htVectorField A C Q S) (htAttractingBox C) := by
  intro x hx ⟨hu0, hu1, hv0, hv1⟩ t ht
  have hloc := hx.restrict_Icc ht
  have hquad := fun s hs ↦ nonneg_of_local hA hC ⟨hu0, hv0⟩ hloc (t := s) hs
  have hu_le : ∀ s ∈ Icc 0 t, (x s).1 ≤ 1 := fun s hs ↦ by
    linarith [fst_sub_one_le_exp_of_local hA hC hQ ⟨hu0, hv0⟩ hloc hs,
      mul_nonpos_of_nonpos_of_nonneg (by linarith : (x 0).1 - 1 ≤ 0) (Real.exp_pos (-s)).le]
  have hv_le := snd_sub_le_exp_of_fst_le_Icc hC hS zero_le_one hloc.continuousOn
    (fun _ hs ↦ hasDerivWithinAt_snd_of_local hloc hs)
    (fun s hs ↦ (hquad s hs).1) hu_le (fun s hs ↦ (hquad s hs).2) ⟨ht, le_rfl⟩
  have hv_np : ((x 0).2 - (1 + C)) * Real.exp (-(S * (t - 0))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  exact ⟨(hquad t ⟨ht, le_rfl⟩).1, hu_le t ⟨ht, le_rfl⟩, (hquad t ⟨ht, le_rfl⟩).2, by linarith⟩
/-- **Global forward existence and uniqueness on `htFirstQuadrant`**: for `0 < A, C, Q, S` and
`z₀ ∈ htFirstQuadrant`, `htVectorField A C Q S` admits a unique global forward trajectory on
`[0, ∞)` in `Set.univ`, staying in `htFirstQuadrant`. -/
theorem existsUnique_globalForwardODESol_htVectorField {z₀ : ℝ × ℝ}
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S) (hz₀ : z₀ ∈ htFirstQuadrant) :
    ∃ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol (htVectorField A C Q S) univ z₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ htFirstQuadrant) ∧
      ∀ y : ℝ → ℝ × ℝ, IsGlobalForwardODESol (htVectorField A C Q S) univ z₀ y →
        EqOn y x (Ici 0) := by
  let M : ℝ := max z₀.1 1; let N : ℝ := max z₀.2 (M + C); have hM : 1 ≤ M := le_max_right _ _
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → ℝ × ℝ,
      IsLocalForwardODESol (htVectorField A C Q S) (htDomain A C) z₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ Icc 0 M ×ˢ Icc 0 N := fun T _ x hx t ht ↦ by
    have hxu := hx.mono_domain (subset_univ _)
    have hnn := fun s hs ↦ nonneg_of_local hA hC hz₀ hxu (t := s) hs
    have hu_M : ∀ s ∈ Icc 0 T, (x s).1 ≤ M := fun s hs ↦ by
      have h1 := fst_sub_one_le_exp_of_local hA hC hQ.le hz₀ hxu hs
      nlinarith [Real.exp_pos (-s), Real.exp_le_one_iff.mpr (by linarith [hs.1] : -s ≤ 0), hM,
        le_max_left z₀.1 1]
    have h1 := snd_sub_le_exp_of_fst_le_Icc hC hS.le (by linarith) hx.continuousOn
      (fun _ hs ↦ hasDerivWithinAt_snd_of_local hx hs)
      (fun s hs ↦ (hnn s hs).1) hu_M (fun s hs ↦ (hnn s hs).2) ht
    rw [hx.apply_zero, sub_zero] at h1
    exact ⟨⟨(hnn t ht).1, hu_M t ht⟩, ⟨(hnn t ht).2, by
      nlinarith [Real.exp_pos (-(S * t)),
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hS.le] : -(S * t) ≤ 0),
        le_max_left z₀.2 (M + C), le_max_right z₀.2 (M + C)]⟩⟩
  obtain ⟨x, hx_dom, hxK, huniq⟩ := existsUnique_globalForwardODESol_of_compact_trap
    (isOpen_htDomain A C) (locallyLipschitzOn_htDomain_htVectorField A C Q S)
    (isCompact_Icc.prod isCompact_Icc) (fun _ hz ↦ ⟨by linarith [hz.1.1], by linarith [hz.1.1]⟩)
    ⟨⟨hz₀.1, le_max_left _ _⟩, ⟨hz₀.2, le_max_left _ _⟩⟩ htrap
  refine ⟨x, hx_dom.mono_domain (subset_univ _), fun t ht ↦ ⟨(hxK t ht).1.1, (hxK t ht).2.1⟩,
    fun y hy ↦ huniq y ⟨hy.apply_zero, fun t ht ↦ ?_, hy.2.2⟩⟩
  have hq := isPositivelyInvariant_htVectorField_htFirstQuadrant hA hC y (by rwa [hy.apply_zero])
    (by rwa [hy.apply_zero]) t ht
  exact ⟨by linarith [hq.1], by linarith [hq.1]⟩

/-- **Global eventual entry into thickened `Φ`**: every global forward solution from
`htFirstQuadrant` (`0 < A, C, Q, S`) eventually enters `[0, 1 + ε] × [0, 1 + C + ε]`. -/
theorem eventually_mem_thickened_htAttractingBox {ε : ℝ} {z₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S) (hz₀ : z₀ ∈ htFirstQuadrant)
    (hx : IsGlobalForwardODESol (htVectorField A C Q S) univ z₀ x) (hε : 0 < ε) :
    ∀ᶠ τ in atTop, 0 ≤ (x τ).1 ∧ (x τ).1 ≤ 1 + ε ∧ 0 ≤ (x τ).2 ∧ (x τ).2 ≤ 1 + C + ε := by
  have hquad : ∀ τ ≥ 0, x τ ∈ htFirstQuadrant := fun τ hτ ↦
    isPositivelyInvariant_htVectorField_htFirstQuadrant hA hC x
      (by rwa [hx.apply_zero]) (by rwa [hx.apply_zero]) τ hτ
  let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  have hlim_u : Tendsto (fun t : ℝ ↦ (z₀.1 - 1) * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨t₀, ht₀_ge, ht₀_u⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hlim_u.eventually (Iio_mem_nhds hδ))).exists
  have hu_δ : ∀ τ ≥ t₀, (x τ).1 ≤ 1 + δ := fun τ hτ ↦ by
    have h0τ : 0 ≤ τ := ht₀_ge.trans hτ
    have h1 := fst_sub_one_le_exp_of_local hA hC hQ.le hz₀ (hx.restrict_Icc h0τ) ⟨h0τ, le_rfl⟩
    have hexp_mono : Real.exp (-τ) ≤ Real.exp (-t₀) := Real.exp_le_exp.mpr (by linarith)
    rcases le_or_gt (z₀.1 - 1) 0 with hnp | hpos
    · linarith [mul_nonpos_of_nonpos_of_nonneg hnp (Real.exp_pos (-τ)).le]
    · linarith [mul_le_mul_of_nonneg_left hexp_mono hpos.le,
        show (z₀.1 - 1) * Real.exp (-t₀) < δ from ht₀_u]
  let K : ℝ := (1 + δ) + C
  have hlim_v : Tendsto (fun τ : ℝ ↦ ((x t₀).2 - K) * Real.exp (-(S * (τ - t₀)))) atTop (𝓝 0) := by
    have harg : Tendsto (fun τ : ℝ ↦ S * (τ - t₀)) atTop atTop :=
      ((tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop hS).congr
        fun τ ↦ by simp [sub_eq_add_neg]
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg)
  filter_upwards [eventually_ge_atTop t₀, hlim_v.eventually (Iio_mem_nhds hδ)] with τ hτ hv_lt
  have h0τ : 0 ≤ τ := ht₀_ge.trans hτ
  have hv_le := snd_sub_le_exp_of_fst_le_Icc (a := t₀) (b := τ) (M := 1 + δ) hC hS.le
    (by positivity) (hx.continuousOn.mono fun _ hs ↦ ht₀_ge.trans hs.1) (fun s hs ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', htVectorField_snd] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt_Ici (ht₀_ge.trans hs.1)))
    (fun s hs ↦ (hquad s (ht₀_ge.trans hs.1)).1) (fun s hs ↦ hu_δ s hs.1)
    (fun s hs ↦ (hquad s (ht₀_ge.trans hs.1)).2) ⟨hτ, le_rfl⟩
  exact ⟨(hquad τ h0τ).1, by dsimp [δ] at *; linarith [hu_δ τ hτ], (hquad τ h0τ).2,
    by dsimp [K, δ] at hv_le hv_lt ⊢; linarith [show ((x t₀).2 - (1 + ε / 2 + C)) *
      Real.exp (-(S * (τ - t₀))) < ε / 2 from hv_lt]⟩

/-- **Global asymptotic attraction to `Φ = htAttractingBox C`**: for `0 < A, C, Q, S` and
`z₀ ∈ htFirstQuadrant`, `Metric.infDist (x τ) (htAttractingBox C) → 0` as `τ → +∞`. -/
theorem tendsto_infDist_htAttractingBox_zero {z₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S) (hz₀ : z₀ ∈ htFirstQuadrant)
    (hx : IsGlobalForwardODESol (htVectorField A C Q S) univ z₀ x) :
    Tendsto (fun τ ↦ Metric.infDist (x τ) (htAttractingBox C)) atTop (𝓝 0) := by
  have hmin : ∀ a b e : ℝ, 0 ≤ e → a ≤ b + e → |a - min a b| ≤ e := fun a b e he h ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]; linarith
    · rw [min_eq_right hab]; linarith
  rw [Metric.tendsto_nhds]; intro r hr
  filter_upwards [eventually_mem_thickened_htAttractingBox hA hC hQ hS hz₀ hx (half_pos hr)]
    with τ ⟨hu0, hu1, hv0, hv1⟩
  have hp_mem : (min (x τ).1 1, min (x τ).2 (1 + C)) ∈ htAttractingBox C :=
    ⟨le_min hu0 zero_le_one, min_le_right _ _, le_min hv0 (by positivity), min_le_right _ _⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  linarith [(Metric.infDist_le_dist_of_mem hp_mem).trans
    (max_le (hmin _ _ _ (half_pos hr).le hu1) (hmin _ _ _ (half_pos hr).le hv1))]

end InvarianceAndGlobalFlow

/-! ### 3. Nullclines, Coexistence Quadratic, and Equilibrium Classification -/

noncomputable section Equilibria

/-- Auxiliary parameter `H₁ = 1 - A - Q` in the coexistence quadratic. -/
@[expose, nolint defsWithUnderscore]
def htH1 (A Q : ℝ) : ℝ := 1 - A - Q
/-- Auxiliary parameter `H₂ = A - C * Q` governing predator-only stability. -/
@[expose, nolint defsWithUnderscore]
def htH2 (A C Q : ℝ) : ℝ := A - C * Q
/-- Coexistence discriminant `Δ = H₁ ^ 2 + 4 * H₂`. -/
@[expose, nolint defsWithUnderscore]
def htDelta (A C Q : ℝ) : ℝ := (htH1 A Q) ^ 2 + 4 * htH2 A C Q
/-- Lower coexistence prey coordinate `u₁ = (H₁ - √Δ) / 2`. -/
@[expose, nolint defsWithUnderscore]
def htU1 (A C Q : ℝ) : ℝ := (htH1 A Q - Real.sqrt (htDelta A C Q)) / 2
/-- Upper coexistence prey coordinate `u₂ = (H₁ + √Δ) / 2`. -/
@[expose, nolint defsWithUnderscore]
def htU2 (A C Q : ℝ) : ℝ := (htH1 A Q + Real.sqrt (htDelta A C Q)) / 2
/-- Lower coexistence point `P₁ = (u₁, u₁ + C)`. -/
@[expose, nolint defsWithUnderscore]
def htP1 (A C Q : ℝ) : ℝ × ℝ := (htU1 A C Q, htU1 A C Q + C)
/-- Upper coexistence point `P₂ = (u₂, u₂ + C)`. -/
@[expose, nolint defsWithUnderscore]
def htP2 (A C Q : ℝ) : ℝ × ℝ := (htU2 A C Q, htU2 A C Q + C)

theorem htH1_def (A Q : ℝ) : htH1 A Q = 1 - A - Q := rfl
theorem htH2_def (A C Q : ℝ) : htH2 A C Q = A - C * Q := rfl
theorem htDelta_def (A C Q : ℝ) : htDelta A C Q = (htH1 A Q) ^ 2 + 4 * htH2 A C Q := rfl
theorem htU1_def (A C Q : ℝ) : htU1 A C Q = (htH1 A Q - Real.sqrt (htDelta A C Q)) / 2 := rfl
theorem htU2_def (A C Q : ℝ) : htU2 A C Q = (htH1 A Q + Real.sqrt (htDelta A C Q)) / 2 := rfl
theorem htP1_def (A C Q : ℝ) : htP1 A C Q = (htU1 A C Q, htU1 A C Q + C) := rfl
theorem htP2_def (A C Q : ℝ) : htP2 A C Q = (htU2 A C Q, htU2 A C Q + C) := rfl
@[simp, grind =] theorem htP1_fst (A C Q : ℝ) : (htP1 A C Q).1 = htU1 A C Q := rfl
@[simp, grind =] theorem htP1_snd (A C Q : ℝ) : (htP1 A C Q).2 = htU1 A C Q + C := rfl
@[simp, grind =] theorem htP2_fst (A C Q : ℝ) : (htP2 A C Q).1 = htU2 A C Q := rfl
@[simp, grind =] theorem htP2_snd (A C Q : ℝ) : (htP2 A C Q).2 = htU2 A C Q + C := rfl

/-- Prey nullcline characterization `u F(u, v) = 0 ↔ u = 0 ∨ v = (u + A)(1 - u) / Q`. -/
theorem htPreyReaction_eq_zero_iff {A Q : ℝ} {z : ℝ × ℝ} (huA : z.1 + A ≠ 0) (hQ : Q ≠ 0) :
    htPreyReaction A Q z = 0 ↔ z.1 = 0 ∨ z.2 = (z.1 + A) * (1 - z.1) / Q := by
  rw [htPreyReaction_def, mul_eq_zero]; refine or_congr_right ?_
  rw [htPreyPerCapita_def, sub_eq_zero, eq_comm, div_eq_iff huA, eq_div_iff hQ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Predator nullcline characterization `v G(u, v) = 0 ↔ v = 0 ∨ v = u + C`. -/
theorem htPredatorReaction_eq_zero_iff {C S : ℝ} {z : ℝ × ℝ} (huC : z.1 + C ≠ 0) (hS : S ≠ 0) :
    htPredatorReaction C S z = 0 ↔ z.2 = 0 ∨ z.2 = z.1 + C := by
  rw [htPredatorReaction_def, mul_eq_zero]; refine or_congr_right ?_
  rw [htPredatorPerCapita_def, mul_eq_zero, or_iff_right hS, sub_eq_zero, eq_comm,
    div_eq_one_iff_eq huC]
/-- Coexistence polynomial identity `(u + A)(1 - u) - Q(u + C) = -(u ^ 2 - H₁ u - H₂)`. -/
theorem htCoexistence_poly_eq (A C Q u : ℝ) :
    (u + A) * (1 - u) - Q * (u + C) = -(u ^ 2 - htH1 A Q * u - htH2 A C Q) := by
  rw [htH1_def, htH2_def]; ring
/-- Real root characterization `u ^ 2 - H₁ u - H₂ = 0 ↔ 0 ≤ Δ ∧ (u = u₁ ∨ u = u₂)`. -/
theorem htCoexistence_quad_eq_zero_iff (A C Q u : ℝ) : u ^ 2 - htH1 A Q * u - htH2 A C Q = 0 ↔
    0 ≤ htDelta A C Q ∧ (u = htU1 A C Q ∨ u = htU2 A C Q) := by
  have hid : (2 * u - htH1 A Q) ^ 2 - htDelta A C Q = 4 * (u ^ 2 - htH1 A Q * u - htH2 A C Q) := by
    rw [htDelta_def]; ring
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hsq : (2 * u - htH1 A Q) ^ 2 = htDelta A C Q := by linarith
    have hΔ : 0 ≤ htDelta A C Q := hsq ▸ sq_nonneg _
    rw [← Real.sq_sqrt hΔ, sq_eq_sq_iff_eq_or_eq_neg] at hsq
    exact ⟨hΔ, hsq.elim (fun h ↦ Or.inr (by rw [htU2_def]; linarith))
      (fun h ↦ Or.inl (by rw [htU1_def]; linarith))⟩
  · rintro ⟨hΔ, rfl | rfl⟩
    · linarith [show (2 * htU1 A C Q - htH1 A Q) ^ 2 = htDelta A C Q by
        rw [htU1_def]; linear_combination Real.sq_sqrt hΔ]
    · linarith [show (2 * htU2 A C Q - htH1 A Q) ^ 2 = htDelta A C Q by
        rw [htU2_def]; linear_combination Real.sq_sqrt hΔ]
/-- Ordering `u₁ ≤ u₂` between the coexistence abscissae. -/
theorem htU1_le_htU2 (A C Q : ℝ) : htU1 A C Q ≤ htU2 A C Q := by
  rw [htU1_def, htU2_def]; linarith [Real.sqrt_nonneg (htDelta A C Q)]
/-- Nonnegative coexistence roots satisfy `u < 1` and `(u, u + C) ∈ htAttractingBox C`. -/
theorem lt_one_and_mem_htAttractingBox_of_coexistence_root {A C Q u : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hQ : 0 < Q) (hu : 0 ≤ u) (hroot : u ^ 2 - htH1 A Q * u - htH2 A C Q = 0) :
    u < 1 ∧ (u, u + C) ∈ htAttractingBox C := by
  have hpoly := htCoexistence_poly_eq A C Q u; rw [hroot, neg_zero] at hpoly
  have hprod : 0 < (u + A) * (1 - u) := by linarith [mul_pos hQ (by linarith : 0 < u + C)]
  have hu1 : u < 1 := by linarith [(mul_pos_iff_of_pos_left (by linarith : 0 < u + A)).mp hprod]
  exact ⟨hu1, hu, hu1.le, by linarith, by linarith⟩
/-- Any nonsingular coexistence root `(u, u + C)` is an equilibrium of `htVectorField`. -/
theorem htVectorField_coexistence_eq_zero {A C Q S u : ℝ} (huA : u + A ≠ 0) (huC : u + C ≠ 0)
    (hroot : u ^ 2 - htH1 A Q * u - htH2 A C Q = 0) :
    htVectorField A C Q S (u, u + C) = (0, 0) := by
  ext
  · simp only [htVectorField_mk, htPreyReaction_mk, htPreyPerCapita_mk]
    have hpoly := htCoexistence_poly_eq A C Q u; rw [hroot, neg_zero] at hpoly
    rw [show (1 - u) - Q * (u + C) / (u + A) = ((u + A) * (1 - u) - Q * (u + C)) / (u + A) by
      field_simp [huA], hpoly, zero_div, mul_zero]
  · simp [huC]
private lemma htVectorField_htP1_eq_zero {A C Q S : ℝ} (hΔ : 0 ≤ htDelta A C Q)
    (huA : htU1 A C Q + A ≠ 0) (huC : htU1 A C Q + C ≠ 0) :
    htVectorField A C Q S (htP1 A C Q) = (0, 0) :=
  htVectorField_coexistence_eq_zero huA huC
    ((htCoexistence_quad_eq_zero_iff A C Q (htU1 A C Q)).mpr ⟨hΔ, Or.inl rfl⟩)
/-- `htP2 A C Q` is an equilibrium when `0 ≤ Δ`, `u₂ + A ≠ 0`, and `u₂ + C ≠ 0`. -/
theorem htVectorField_htP2_eq_zero {A C Q S : ℝ} (hΔ : 0 ≤ htDelta A C Q)
    (huA : htU2 A C Q + A ≠ 0) (huC : htU2 A C Q + C ≠ 0) :
    htVectorField A C Q S (htP2 A C Q) = (0, 0) :=
  htVectorField_coexistence_eq_zero huA huC
    ((htCoexistence_quad_eq_zero_iff A C Q (htU2 A C Q)).mpr ⟨hΔ, Or.inr rfl⟩)

/-- **Complete classification of equilibria in `htFirstQuadrant`** for `0 < A, C, Q, S`. -/
theorem htVectorField_eq_zero_iff_mem_htFirstQuadrant {A C Q S : ℝ} {z : ℝ × ℝ}
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S) (hz : z ∈ htFirstQuadrant) :
    htVectorField A C Q S z = (0, 0) ↔ z = (0, 0) ∨ z = (1, 0) ∨ z = (0, C) ∨
      (0 ≤ htDelta A C Q ∧ (z = htP1 A C Q ∨ z = htP2 A C Q)) := by
  have huA : z.1 + A ≠ 0 := by linarith [hz.1]
  have huC : z.1 + C ≠ 0 := by linarith [hz.1]
  rw [Prod.ext_iff, htVectorField_fst, htVectorField_snd,
    htPreyReaction_eq_zero_iff huA hQ.ne', htPredatorReaction_eq_zero_iff huC hS.ne']
  refine ⟨?_, ?_⟩
  · rintro ⟨hu0 | huv, hv0 | hvu⟩
    · exact Or.inl (Prod.ext hu0 hv0)
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hu0 (by linarith))))
    · rw [hv0, eq_comm, div_eq_zero_iff, or_iff_left hQ.ne', mul_eq_zero, or_iff_right huA] at huv
      exact Or.inr (Or.inl (Prod.ext (by linarith) hv0))
    · have hq : Q * (z.1 + C) = (z.1 + A) * (1 - z.1) := by
        rw [← hvu, huv, mul_div_cancel₀ _ hQ.ne']
      obtain ⟨hΔ, h1 | h2⟩ := (htCoexistence_quad_eq_zero_iff A C Q z.1).mp
        (by linarith [htCoexistence_poly_eq A C Q z.1])
      · exact Or.inr (Or.inr (Or.inr ⟨hΔ, Or.inl (Prod.ext h1 (by rw [htP1_snd, ← h1, hvu]))⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hΔ, Or.inr (Prod.ext h2 (by rw [htP2_snd, ← h2, hvu]))⟩))
  · rintro (rfl | rfl | rfl | ⟨hΔ, rfl | rfl⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr (by simp), Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (by ring)⟩
    · have h := htVectorField_htP1_eq_zero (S := S) hΔ huA huC
      exact ⟨(htPreyReaction_eq_zero_iff huA hQ.ne').mp (congrArg Prod.fst h),
        (htPredatorReaction_eq_zero_iff huC hS.ne').mp (congrArg Prod.snd h)⟩
    · have h := htVectorField_htP2_eq_zero (S := S) hΔ huA huC
      exact ⟨(htPreyReaction_eq_zero_iff huA hQ.ne').mp (congrArg Prod.fst h),
        (htPredatorReaction_eq_zero_iff huC hS.ne').mp (congrArg Prod.snd h)⟩

/-- Parameter equivalence `0 < Δ ∧ 0 < u₁ ↔ 0 < H₁ ∧ H₂ < 0 ∧ 0 < Δ` for `P₁ ∈ htPosQuadrant`. -/
theorem htDelta_pos_and_htU1_pos_iff (A C Q : ℝ) : 0 < htDelta A C Q ∧ 0 < htU1 A C Q ↔
    0 < htH1 A Q ∧ htH2 A C Q < 0 ∧ 0 < htDelta A C Q := by
  refine ⟨fun ⟨hΔ, hu1⟩ ↦ ?_, fun ⟨hH1, hH2, hΔ⟩ ↦ ?_⟩
  · have hs_lt : Real.sqrt (htDelta A C Q) < htH1 A Q := by rw [htU1_def] at hu1; linarith
    have hsq : htDelta A C Q < (htH1 A Q) ^ 2 := by
      simpa only [Real.sq_sqrt hΔ.le] using sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hΔ]) hs_lt
    exact ⟨(Real.sqrt_pos.mpr hΔ).trans hs_lt, by rw [htDelta_def] at hsq; linarith, hΔ⟩
  · have hs_lt : Real.sqrt (htDelta A C Q) < htH1 A Q := by
      simpa only [Real.sqrt_sq hH1.le] using
        Real.sqrt_lt_sqrt hΔ.le (by rw [htDelta_def]; linarith : htDelta A C Q < (htH1 A Q) ^ 2)
    exact ⟨hΔ, by rw [htU1_def]; linarith⟩
end Equilibria

/-! ### 4. Jacobian Matrix, Boundary Equilibria, Sign Witnesses, and Coexistence Stability -/

noncomputable section JacobianAndStability

/-- Explicit `2 × 2` Jacobian matrix of `htVectorField A C Q S` at `z : ℝ × ℝ`. -/
@[expose, nolint defsWithUnderscore]
def htJacobian (A C Q S : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - 2 * z.1 - Q * z.2 * A / (z.1 + A) ^ 2, -Q * z.1 / (z.1 + A)],
              ![S * z.2 ^ 2 / (z.1 + C) ^ 2, S * (1 - 2 * z.2 / (z.1 + C))]]

theorem htJacobian_def (A C Q S : ℝ) (z : ℝ × ℝ) : htJacobian A C Q S z =
    Matrix.of ![![1 - 2 * z.1 - Q * z.2 * A / (z.1 + A) ^ 2, -Q * z.1 / (z.1 + A)],
                ![S * z.2 ^ 2 / (z.1 + C) ^ 2, S * (1 - 2 * z.2 / (z.1 + C))]] := rfl
@[simp, grind =] theorem htJacobian_zero_zero (A C Q S : ℝ) (z : ℝ × ℝ) :
    htJacobian A C Q S z 0 0 = 1 - 2 * z.1 - Q * z.2 * A / (z.1 + A) ^ 2 := rfl
@[simp, grind =] theorem htJacobian_zero_one (A C Q S : ℝ) (z : ℝ × ℝ) :
    htJacobian A C Q S z 0 1 = -Q * z.1 / (z.1 + A) := rfl
@[simp, grind =] theorem htJacobian_one_zero (A C Q S : ℝ) (z : ℝ × ℝ) :
    htJacobian A C Q S z 1 0 = S * z.2 ^ 2 / (z.1 + C) ^ 2 := rfl
@[simp, grind =] theorem htJacobian_one_one (A C Q S : ℝ) (z : ℝ × ℝ) :
    htJacobian A C Q S z 1 1 = S * (1 - 2 * z.2 / (z.1 + C)) := rfl

variable {A C Q S : ℝ}

/-- **Fréchet derivative of `htVectorField`** at `z` when `-A < z.1` and `-C < z.1`. -/
theorem hasFDerivAt_htVectorField {z : ℝ × ℝ} (hzA : -A < z.1) (hzC : -C < z.1) :
    HasFDerivAt (htVectorField A C Q S) (prodMatrixCLM (htJacobian A C Q S z)) z := by
  have huA : z.1 + A ≠ 0 := by linarith
  have huC : z.1 + C ≠ 0 := by linarith
  let u := ContinuousLinearMap.fst ℝ ℝ ℝ; let v := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hu : HasFDerivAt Prod.fst u z := u.hasFDerivAt
  have hv : HasFDerivAt Prod.snd v z := v.hasFDerivAt
  have hinvA : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1 + A)⁻¹) (-((z.1 + A) ^ 2)⁻¹ • u) z :=
    (hasDerivAt_inv huA).comp_hasFDerivAt z (hu.add_const A)
  have hinvC : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1 + C)⁻¹) (-((z.1 + C) ^ 2)⁻¹ • u) z :=
    (hasDerivAt_inv huC).comp_hasFDerivAt z (hu.add_const C)
  have h1 : HasFDerivAt (htPreyReaction A Q)
      (htJacobian A C Q S z 0 0 • u + htJacobian A C Q S z 0 1 • v) z := by
    refine ((hu.fun_mul ((hasFDerivAt_const (1 : ℝ) z).sub hu)).sub
      (((hu.const_mul Q).fun_mul hv).fun_mul hinvA)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_) |>.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    · simp only [Pi.sub_apply, htPreyReaction_def, htPreyPerCapita_def, div_eq_mul_inv]; ring
    · simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', htJacobian_zero_zero,
        htJacobian_zero_one, u, v, smul_eq_mul]; field_simp [huA]; ring
  have h2 : HasFDerivAt (htPredatorReaction C S)
      (htJacobian A C Q S z 1 0 • u + htJacobian A C Q S z 1 1 • v) z := by
    refine ((hv.const_mul S).sub (((hv.fun_mul hv).const_mul S).fun_mul hinvC))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      |>.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    · simp only [Pi.sub_apply, htPredatorReaction_def, htPredatorPerCapita_def, div_eq_mul_inv]
      ring
    · simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', htJacobian_one_zero, htJacobian_one_one, u, v, smul_eq_mul]
      field_simp [huC]; ring
  rw [prodMatrixCLM_def]; exact h1.prodMk h2

/-- Jacobian of `htVectorField` at `(0, 0)`. -/
theorem htJacobian_origin (A C Q S : ℝ) :
    htJacobian A C Q S (0, 0) = Matrix.of ![![1, 0], ![0, S]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Trace of `htJacobian` at `(0, 0)`. -/
theorem htJacobian_origin_trace (A C Q S : ℝ) : (htJacobian A C Q S (0, 0)).trace = 1 + S := by
  rw [htJacobian_origin, Matrix.trace_fin_two]; simp
/-- Determinant of `htJacobian` at `(0, 0)`. -/
theorem htJacobian_origin_det (A C Q S : ℝ) : (htJacobian A C Q S (0, 0)).det = S := by
  rw [htJacobian_origin, Matrix.det_fin_two]; simp
/-- Jacobian of `htVectorField` at `(1, 0)`. -/
theorem htJacobian_preyOnly (A C Q S : ℝ) :
    htJacobian A C Q S (1, 0) = Matrix.of ![![-1, -Q / (1 + A)], ![0, S]] := by
  ext i j; fin_cases i <;> fin_cases j <;> [norm_num [htJacobian_zero_zero]; simp; simp; simp]
/-- Trace of `htJacobian` at `(1, 0)`. -/
theorem htJacobian_preyOnly_trace (A C Q S : ℝ) : (htJacobian A C Q S (1, 0)).trace = -1 + S := by
  rw [htJacobian_preyOnly, Matrix.trace_fin_two]; simp
/-- Determinant of `htJacobian` at `(1, 0)`. -/
theorem htJacobian_preyOnly_det (A C Q S : ℝ) : (htJacobian A C Q S (1, 0)).det = -S := by
  rw [htJacobian_preyOnly, Matrix.det_fin_two]; simp
/-- Jacobian of `htVectorField` at `(0, C)` when `A ≠ 0` and `C ≠ 0`. -/
theorem htJacobian_predatorOnly (hA : A ≠ 0) (hC : C ≠ 0) :
    htJacobian A C Q S (0, C) = Matrix.of ![![htH2 A C Q / A, 0], ![S, -S]] := by
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, htJacobian_zero_zero, Matrix.of_apply,
      Matrix.cons_val_zero, htH2_def]; field_simp [hA]; ring
  · simp
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, htJacobian_one_zero, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hC]; ring
  · simp only [Fin.mk_one, Fin.isValue, htJacobian_one_one, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]; field_simp [hC]; ring
/-- Trace of `htJacobian` at `(0, C)` when `A ≠ 0` and `C ≠ 0`. -/
theorem htJacobian_predatorOnly_trace (hA : A ≠ 0) (hC : C ≠ 0) :
    (htJacobian A C Q S (0, C)).trace = htH2 A C Q / A - S := by
  rw [htJacobian_predatorOnly hA hC, Matrix.trace_fin_two]; simp; ring
/-- Determinant of `htJacobian` at `(0, C)` when `A ≠ 0` and `C ≠ 0`. -/
theorem htJacobian_predatorOnly_det (hA : A ≠ 0) (hC : C ≠ 0) :
    (htJacobian A C Q S (0, C)).det = -S * htH2 A C Q / A := by
  rw [htJacobian_predatorOnly hA hC, Matrix.det_fin_two]; simp; ring
/-- `(0, 0)` entry of `htJacobian` at any nonsingular coexistence root `(u, u + C)`. -/
theorem htJacobian_coexistence_zero_zero {u : ℝ} (huA : u + A ≠ 0)
    (hroot : u ^ 2 - htH1 A Q * u - htH2 A C Q = 0) :
    htJacobian A C Q S (u, u + C) 0 0 = u * (1 - 2 * u - A) / (u + A) := by
  have hq : Q * (u + C) = (u + A) * (1 - u) := by
    linarith [hroot ▸ htCoexistence_poly_eq A C Q u]
  rw [htJacobian_zero_zero]
  change 1 - 2 * u - Q * (u + C) * A / (u + A) ^ 2 = u * (1 - 2 * u - A) / (u + A)
  rw [hq]; field_simp [huA]; ring
/-- `(0, 1)` entry of `htJacobian` at `(u, u + C)`. -/
theorem htJacobian_coexistence_zero_one (A C Q S u : ℝ) :
    htJacobian A C Q S (u, u + C) 0 1 = -Q * u / (u + A) := rfl
/-- `(1, 0)` entry of `htJacobian` at `(u, u + C)` when `u + C ≠ 0`. -/
theorem htJacobian_coexistence_one_zero {u : ℝ} (huC : u + C ≠ 0) :
    htJacobian A C Q S (u, u + C) 1 0 = S := by
  rw [htJacobian_one_zero]; change S * (u + C) ^ 2 / (u + C) ^ 2 = S; field_simp [huC]
/-- `(1, 1)` entry of `htJacobian` at `(u, u + C)` when `u + C ≠ 0`. -/
theorem htJacobian_coexistence_one_one {u : ℝ} (huC : u + C ≠ 0) :
    htJacobian A C Q S (u, u + C) 1 1 = -S := by
  rw [htJacobian_one_one]; change S * (1 - 2 * (u + C) / (u + C)) = -S; field_simp [huC]; ring
/-- Trace of `htJacobian` at any nonsingular coexistence root `(u, u + C)`. -/
theorem htJacobian_coexistence_trace {u : ℝ} (huA : u + A ≠ 0) (huC : u + C ≠ 0)
    (hroot : u ^ 2 - htH1 A Q * u - htH2 A C Q = 0) :
    (htJacobian A C Q S (u, u + C)).trace = u * (1 - 2 * u - A) / (u + A) - S := by
  rw [Matrix.trace_fin_two, htJacobian_coexistence_zero_zero huA hroot,
    htJacobian_coexistence_one_one huC]; ring
/-- Determinant of `htJacobian` at any nonsingular coexistence root `(u, u + C)`. -/
theorem htJacobian_coexistence_det {u : ℝ} (huA : u + A ≠ 0) (huC : u + C ≠ 0)
    (hroot : u ^ 2 - htH1 A Q * u - htH2 A C Q = 0) :
    (htJacobian A C Q S (u, u + C)).det = S * u * (2 * u - htH1 A Q) / (u + A) := by
  rw [Matrix.det_fin_two, htJacobian_coexistence_zero_zero huA hroot,
    htJacobian_coexistence_zero_one, htJacobian_coexistence_one_zero huC,
    htJacobian_coexistence_one_one huC, htH1_def]; field_simp [huA]; ring
private lemma htJacobian_half_root {σ : ℝ} (hσ : σ ^ 2 = htDelta A C Q)
    (huA : -A < (htH1 A Q + σ) / 2) :
    htJacobian A C Q S ((htH1 A Q + σ) / 2, (htH1 A Q + σ) / 2 + C) 0 0 =
      (htH1 A Q + σ) * (Q - σ) / (htH1 A Q + 2 * A + σ) ∧
    (-C < (htH1 A Q + σ) / 2 → (htJacobian A C Q S ((htH1 A Q + σ) / 2, (htH1 A Q + σ) / 2 + C)).det
      = S * (htH1 A Q + σ) * σ / (htH1 A Q + 2 * A + σ)) := by
  have huA_ne : (htH1 A Q + σ) / 2 + A ≠ 0 := by linarith
  have hd1 : htH1 A Q + 2 * A + σ ≠ 0 := by linarith
  have hd2 : htH1 A Q + σ + 2 * A ≠ 0 := by linarith
  have hroot : ((htH1 A Q + σ) / 2) ^ 2 - htH1 A Q * ((htH1 A Q + σ) / 2) - htH2 A C Q = 0 := by
    rw [htDelta_def] at hσ; linear_combination (1 / 4 : ℝ) * hσ
  refine ⟨?_, fun huC ↦ ?_⟩
  · rw [htJacobian_coexistence_zero_zero huA_ne hroot,
      show 1 - 2 * ((htH1 A Q + σ) / 2) - A = Q - σ by rw [htH1_def]; ring]
    field_simp [huA_ne, hd1, hd2]; ring
  · rw [htJacobian_coexistence_det huA_ne (by linarith) hroot]; field_simp [huA_ne, hd1, hd2]; ring

/-- `(0, 0)` entry of `htJacobian` at `htP2 A C Q` when `0 ≤ Δ` and `-A < u₂`. -/
theorem htJacobian_htP2_zero_zero (hΔ : 0 ≤ htDelta A C Q) (huA : -A < htU2 A C Q) :
    htJacobian A C Q S (htP2 A C Q) 0 0 =
      (htH1 A Q + Real.sqrt (htDelta A C Q)) * (Q - Real.sqrt (htDelta A C Q)) /
        (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q)) :=
  (htJacobian_half_root (Real.sq_sqrt hΔ) (by rwa [← htU2_def])).1
/-- Trace of `htJacobian` at `htP2 A C Q` when `0 ≤ Δ`, `-A < u₂`, and `-C < u₂`. -/
theorem htJacobian_htP2_trace (hΔ : 0 ≤ htDelta A C Q) (huA : -A < htU2 A C Q)
    (huC : -C < htU2 A C Q) : (htJacobian A C Q S (htP2 A C Q)).trace =
      (htH1 A Q + Real.sqrt (htDelta A C Q)) * (Q - Real.sqrt (htDelta A C Q)) /
        (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q)) - S := by
  rw [Matrix.trace_fin_two, htJacobian_htP2_zero_zero hΔ huA, htP2_def,
    htJacobian_coexistence_one_one (by linarith)]; ring
/-- Determinant of `htJacobian` at `htP2 A C Q` when `0 ≤ Δ`, `-A < u₂`, and `-C < u₂`. -/
theorem htJacobian_htP2_det (hΔ : 0 ≤ htDelta A C Q) (huA : -A < htU2 A C Q)
    (huC : -C < htU2 A C Q) : (htJacobian A C Q S (htP2 A C Q)).det =
      S * (htH1 A Q + Real.sqrt (htDelta A C Q)) * Real.sqrt (htDelta A C Q) /
        (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q)) :=
  (htJacobian_half_root (Real.sq_sqrt hΔ) (by rwa [← htU2_def])).2 (by rwa [← htU2_def])
/-- `(0, 0)` entry of `htJacobian` at `htP1 A C Q` when `0 ≤ Δ` and `-A < u₁`. -/
theorem htJacobian_htP1_zero_zero (hΔ : 0 ≤ htDelta A C Q) (huA : -A < htU1 A C Q) :
    htJacobian A C Q S (htP1 A C Q) 0 0 =
      (htH1 A Q - Real.sqrt (htDelta A C Q)) * (Q + Real.sqrt (htDelta A C Q)) /
        (htH1 A Q + 2 * A - Real.sqrt (htDelta A C Q)) := by
  have h := (htJacobian_half_root (C := C) (S := S) (σ := -Real.sqrt (htDelta A C Q))
    (by rw [neg_sq]; exact Real.sq_sqrt hΔ) (by rw [← sub_eq_add_neg, ← htU1_def]; exact huA)).1
  simpa only [← sub_eq_add_neg, sub_neg_eq_add, ← htU1_def, ← htP1_def] using h
/-- Trace of `htJacobian` at `htP1 A C Q` when `0 ≤ Δ`, `-A < u₁`, and `-C < u₁`. -/
theorem htJacobian_htP1_trace (hΔ : 0 ≤ htDelta A C Q) (huA : -A < htU1 A C Q)
    (huC : -C < htU1 A C Q) : (htJacobian A C Q S (htP1 A C Q)).trace =
      (htH1 A Q - Real.sqrt (htDelta A C Q)) * (Q + Real.sqrt (htDelta A C Q)) /
        (htH1 A Q + 2 * A - Real.sqrt (htDelta A C Q)) - S := by
  rw [Matrix.trace_fin_two, htJacobian_htP1_zero_zero hΔ huA, htP1_def,
    htJacobian_coexistence_one_one (by linarith)]; ring
/-- Determinant of `htJacobian` at `htP1 A C Q` when `0 ≤ Δ`, `-A < u₁`, and `-C < u₁`. -/
theorem htJacobian_htP1_det (hΔ : 0 ≤ htDelta A C Q) (huA : -A < htU1 A C Q)
    (huC : -C < htU1 A C Q) : (htJacobian A C Q S (htP1 A C Q)).det =
      -S * (htH1 A Q - Real.sqrt (htDelta A C Q)) * Real.sqrt (htDelta A C Q) /
        (htH1 A Q + 2 * A - Real.sqrt (htDelta A C Q)) := by
  have h := (htJacobian_half_root (S := S) (σ := -Real.sqrt (htDelta A C Q))
    (by rw [neg_sq]; exact Real.sq_sqrt hΔ) (by rw [← sub_eq_add_neg, ← htU1_def]; exact huA)).2
    (by rw [← sub_eq_add_neg, ← htU1_def]; exact huC)
  simpa only [← sub_eq_add_neg, ← htU1_def, ← htP1_def] using
    h.trans (by ring : S * (htH1 A Q + -Real.sqrt (htDelta A C Q)) * -Real.sqrt (htDelta A C Q) /
      (htH1 A Q + 2 * A + -Real.sqrt (htDelta A C Q)) =
      -S * (htH1 A Q - Real.sqrt (htDelta A C Q)) * Real.sqrt (htDelta A C Q) /
        (htH1 A Q + 2 * A - Real.sqrt (htDelta A C Q)))

/-- **Nonlinear instability of `(0, 0)`**: for `0 < A, C, Q, S`, `(0, 0)` fails Lyapunov stability
because small prey-only perturbations `(s, 0)` (`0 < s < 1`) converge logistically to `(1, 0)`. -/
theorem not_isLyapunovStable_htVectorField_origin
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S) :
    ¬ IsLyapunovStable (htVectorField A C Q S) (0, 0) := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.norm_lt_of_global (by norm_num : (0 : ℝ) < 1 / 2)
  let s : ℝ := min (δ / 2) (1 / 4); have hs_pos : 0 < s := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨x, hx, _, _⟩ :=
    existsUnique_globalForwardODESol_htVectorField hA hC hQ hS (z₀ := (s, 0)) ⟨hs_pos.le, le_rfl⟩
  have hv0 : ∀ t ≥ 0, (x t).2 = 0 := fun t ht ↦ (isPositivelyInvariant_htVectorField_predatorZero
    hA hC x (by rwa [hx.apply_zero]) ⟨by rw [hx.apply_zero]; exact hs_pos.le,
    by simp [hx.apply_zero]⟩ t ht).2
  have hlog := eq_logistic_of_hasDerivWithinAt (N := fun t ↦ (x t).1) zero_lt_one zero_lt_one
    (by rw [hx.apply_zero]; exact hs_pos) fun t ht ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', htVectorField_fst,
        htPreyReaction_def, htPreyPerCapita_def, hv0 t ht, mul_zero, zero_div, sub_zero, one_mul,
        div_one] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)
  have hinit : ‖x 0 - (0, 0)‖ < δ := by
    rw [hx.apply_zero, show ((s, 0) : ℝ × ℝ) - (0, 0) = (s, 0) by ext <;> simp]
    change max |s| |(0 : ℝ)| < δ; rw [abs_of_pos hs_pos, abs_zero, max_eq_left hs_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨t, ht0, ht_gt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlog.2.2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).exists
  have hlt := hδ_stab x (by rwa [hx.apply_zero]) hinit t ht0
  have hu_lt : (x t).1 < 1 / 2 := (le_abs_self (x t).1).trans_lt <|
    (show |(x t).1| ≤ ‖x t - (0, 0)‖ by
      rw [show x t - (0, 0) = x t by ext <;> simp]; exact le_max_left _ _).trans_lt hlt
  linarith [show (1 / 2 : ℝ) < (x t).1 from ht_gt]

/-- **Nonlinear saddle instability of `(1, 0)`** when `0 < A, C, S`. -/
theorem not_isLyapunovStable_htVectorField_preyOnly (hA : 0 < A) (hC : 0 < C) (hS : 0 < S) :
    (htJacobian A C Q S (1, 0)).det = -S ∧ ¬ IsLyapunovStable (htVectorField A C Q S) (1, 0) :=
  ⟨htJacobian_preyOnly_det A C Q S, not_isLyapunovStable_of_contDiffAt_det_neg (by simp)
    ((contDiffAt_htVectorField (by linarith) (by linarith)).of_le le_top)
    (hasFDerivAt_htVectorField (by linarith) (by linarith))
    (by rw [htJacobian_preyOnly_det]; linarith)⟩
/-- **Repaired `(0, C)` local asymptotic stability (`H₂ < 0`)** when `0 < A, C, S`. -/
theorem isLocallyAsymptoticallyStable_htVectorField_predatorOnly_of_htH2_neg
    (hA : 0 < A) (hC : 0 < C) (hS : 0 < S) (hH2 : htH2 A C Q < 0) :
    IsLocallyAsymptoticallyStable (htVectorField A C Q S) (0, C) := by
  refine isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (by simp [hC.ne'])
    (hasFDerivAt_htVectorField (by linarith) (by linarith)) ?_ ?_
  · rw [htJacobian_predatorOnly_trace hA.ne' hC.ne']; linarith [div_neg_of_neg_of_pos hH2 hA]
  · rw [htJacobian_predatorOnly_det hA.ne' hC.ne']; exact div_pos (by nlinarith) hA
/-- **Degenerate `(0, C)` linearization (`H₂ = 0`)** when `0 < A, C`. -/
theorem htJacobian_predatorOnly_det_eq_zero_of_htH2_eq_zero
    (hA : 0 < A) (hC : 0 < C) (hH2 : htH2 A C Q = 0) :
    (htJacobian A C Q S (0, C)).det = 0 ∧ (htJacobian A C Q S (0, C)).trace = -S ∧
      (0 ≤ htH1 A Q → htP1 A C Q = (0, C)) := by
  refine ⟨by rw [htJacobian_predatorOnly_det hA.ne' hC.ne', hH2, mul_zero, zero_div],
    by rw [htJacobian_predatorOnly_trace hA.ne' hC.ne', hH2, zero_div, zero_sub], fun hH1 ↦ ?_⟩
  have hΔ : htDelta A C Q = (htH1 A Q) ^ 2 := by rw [htDelta_def, hH2, mul_zero, add_zero]
  rw [htP1_def, show htU1 A C Q = 0 by rw [htU1_def, hΔ, Real.sqrt_sq hH1, sub_self, zero_div],
    zero_add]
/-- **Repaired `(0, C)` saddle instability (`0 < H₂`)** when `0 < A, C, S`. -/
theorem not_isLyapunovStable_htVectorField_predatorOnly_of_htH2_pos
    (hA : 0 < A) (hC : 0 < C) (hS : 0 < S) (hH2 : 0 < htH2 A C Q) :
    ¬ IsLyapunovStable (htVectorField A C Q S) (0, C) :=
  not_isLyapunovStable_of_contDiffAt_det_neg (by simp [hC.ne'])
    ((contDiffAt_htVectorField (by linarith) (by linarith)).of_le le_top)
    (hasFDerivAt_htVectorField (by linarith) (by linarith))
    (by rw [htJacobian_predatorOnly_det hA.ne' hC.ne']
        exact div_neg_of_neg_of_pos (by nlinarith) hA)

/-- **Erratum parameter witness (`H₂ < 0` at `(0, C)`)**: at `(3/20, 7/25, 23/40, 13/50)`,
`0 < A < 1`, `0 < C, Q, S`, and `H₂ < 0`, yet `(0, C)` is locally asymptotically stable. -/
theorem erratum_predatorOnly_htH2_neg_not_saddle :
    let A : ℝ := 3 / 20; let C : ℝ := 7 / 25; let Q : ℝ := 23 / 40; let S : ℝ := 13 / 50
    0 < A ∧ A < 1 ∧ 0 < C ∧ 0 < Q ∧ 0 < S ∧ htH2 A C Q < 0 ∧
      0 < (htJacobian A C Q S (0, C)).det ∧
      IsLocallyAsymptoticallyStable (htVectorField A C Q S) (0, C) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [htH2_def],
    ?_, isLocallyAsymptoticallyStable_htVectorField_predatorOnly_of_htH2_neg
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [htH2_def])⟩
  rw [htJacobian_predatorOnly_det (by norm_num) (by norm_num)]; norm_num [htH2_def]
/-- **Erratum parameter witness (`H₂ > 0` at `(0, C)`)**: at `(3/20, 7/25, 1/2, 27/100)`,
`0 < A < 1`, `0 < C, Q, S`, and `0 < H₂`, yet `(0, C)` fails Lyapunov stability. -/
theorem erratum_predatorOnly_htH2_pos_not_stable :
    let A : ℝ := 3 / 20; let C : ℝ := 7 / 25; let Q : ℝ := 1 / 2; let S : ℝ := 27 / 100
    0 < A ∧ A < 1 ∧ 0 < C ∧ 0 < Q ∧ 0 < S ∧ 0 < htH2 A C Q ∧
      (htJacobian A C Q S (0, C)).det < 0 ∧
      ¬ IsLyapunovStable (htVectorField A C Q S) (0, C) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [htH2_def],
    ?_, not_isLyapunovStable_htVectorField_predatorOnly_of_htH2_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [htH2_def])⟩
  rw [htJacobian_predatorOnly_det (by norm_num) (by norm_num)]; norm_num [htH2_def]

/-- **Nonlinear saddle instability of `htP1`** when `0 < A, C, S`, `0 < Δ`, and `0 < u₁`. -/
theorem not_isLyapunovStable_htVectorField_htP1
    (hA : 0 < A) (hC : 0 < C) (hS : 0 < S) (hΔ : 0 < htDelta A C Q) (hu1 : 0 < htU1 A C Q) :
    (htJacobian A C Q S (htP1 A C Q)).det < 0 ∧
      ¬ IsLyapunovStable (htVectorField A C Q S) (htP1 A C Q) := by
  have huA : -A < htU1 A C Q := by linarith
  have huC : -C < htU1 A C Q := by linarith
  have hdet : (htJacobian A C Q S (htP1 A C Q)).det < 0 := by
    rw [htJacobian_htP1_det hΔ.le huA huC]
    have hs_pos : 0 < Real.sqrt (htDelta A C Q) := Real.sqrt_pos.mpr hΔ
    have hnum_pos : 0 < htH1 A Q - Real.sqrt (htDelta A C Q) := by rw [htU1_def] at hu1; linarith
    exact div_neg_of_neg_of_pos (by linarith [mul_pos (mul_pos hS hnum_pos) hs_pos]) (by linarith)
  exact ⟨hdet, not_isLyapunovStable_of_contDiffAt_det_neg
    (htVectorField_htP1_eq_zero hΔ.le (by linarith) (by linarith))
    ((contDiffAt_htVectorField (z := htP1 A C Q) huA huC).of_le le_top)
    (hasFDerivAt_htVectorField (z := htP1 A C Q) huA huC) hdet⟩
/-- **Nonlinear local asymptotic stability of `htP2`** above the Hopf threshold. -/
theorem isLocallyAsymptoticallyStable_htVectorField_htP2
    (hA : 0 < A) (hC : 0 < C) (hS : 0 < S) (hΔ : 0 < htDelta A C Q) (hu2 : 0 < htU2 A C Q)
    (hstab : (htH1 A Q + Real.sqrt (htDelta A C Q)) * (Q - Real.sqrt (htDelta A C Q)) /
        (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q)) < S) :
    IsLocallyAsymptoticallyStable (htVectorField A C Q S) (htP2 A C Q) := by
  have huA : -A < htU2 A C Q := by linarith
  have huC : -C < htU2 A C Q := by linarith
  refine isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (htVectorField_htP2_eq_zero hΔ.le (by linarith) (by linarith))
    (hasFDerivAt_htVectorField (z := htP2 A C Q) huA huC)
    (by rw [htJacobian_htP2_trace hΔ.le huA huC]; linarith) ?_
  rw [htJacobian_htP2_det hΔ.le huA huC]
  have hs_pos : 0 < Real.sqrt (htDelta A C Q) := Real.sqrt_pos.mpr hΔ
  have hnum_pos : 0 < htH1 A Q + Real.sqrt (htDelta A C Q) := by rw [htU2_def] at hu2; linarith
  exact div_pos (by positivity) (by linarith)

end JacobianAndStability

end Papers.arxiv_1912_08102

end
