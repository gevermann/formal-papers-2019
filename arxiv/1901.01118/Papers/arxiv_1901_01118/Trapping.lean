module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Claudio Arancibia-Ibarra, "The Basins of Attraction in a Modified May-Holling-Tanner Predator-Prey
Model with Allee Effect", arXiv:1901.01118v1 (submitted 2018-12-28, 2019),
https://arxiv.org/abs/1901.01118. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Papers.arxiv_1901_01118.Equilibria

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Global Existence, Boundedness, and Positively Invariant Trapping Regions

Global forward existence and uniqueness, positivity of the first quadrant, positive invariance of
the strip `Γ = [0, 1] × [0, ∞)` and the trapping rectangle `Φ_C = [0, 1] × [0, 1 + C]`, and
finite-time trapping of all trajectories initiated in the open first quadrant (`arXiv:1901.01118v1`,
Section 3, Theorem 3.1), together with a counterexample showing that the unit square
`[0, 1] × [0, 1]` fails to trap trajectories when `C > 1`.

## Main declarations

* `Papers.arxiv_1901_01118.trappingStrip`: the strip `Γ = {(u, v) | 0 ≤ u ≤ 1 ∧ 0 ≤ v}`.
* `Papers.arxiv_1901_01118.trappingBox`: the sharp trapping rectangle
  `Φ_C = {(u, v) | 0 ≤ u ≤ 1 ∧ 0 ≤ v ≤ 1 + C}`.
* `Papers.arxiv_1901_01118.unitBox`: the unit square `[0, 1] × [0, 1]` from Theorem 3.1.
* `Papers.arxiv_1901_01118.contDiffOn_mhtField`: `C^∞` regularity of `mhtField p` on
  `{(u, v) | -C < u}`.
* `Papers.arxiv_1901_01118.existsUnique_globalForward_openFirstQuad`: global forward existence,
  uniqueness, and strict positivity for every trajectory initiated in `openFirstQuad`.
* `Papers.arxiv_1901_01118.trappingStrip_isPositivelyInvariant`,
  `Papers.arxiv_1901_01118.trappingBox_isPositivelyInvariant`: positive invariance of `Γ` and
  `Φ_C`.
* `Papers.arxiv_1901_01118.bounded_and_eventually_mem_trappingBox`: every solution initiated in
  `openFirstQuad` is bounded and enters `Φ_C` in finite time (repaired Theorem 3.1).
* `Papers.arxiv_1901_01118.unitBox_not_trapping_of_C_gt_one`: explicit counterexample for `C = 2`
  showing trajectories in `openFirstQuad` need not enter `[0, 1] × [0, 1]`.

## Source correspondence

* `MHT1_A_F_preprint.tex` (Section 3 "Main Results", Theorem 3.1):
  - Invariant strip `Γ`: `trappingStrip`, `trappingStrip_isPositivelyInvariant`.
  - Boundedness and eventual trapping: `existsUnique_globalForward_openFirstQuad`,
    `trappingBox`, `trappingBox_isPositivelyInvariant`, `bounded_and_eventually_mem_trappingBox`.
  - Counterexample for `C > 1`: `unitBox_not_trapping_of_C_gt_one`.

## Formalization notes

* In Theorem 3.1, the source writes `Φ = {(u, v) | 0 ≤ u ≤ 1, 0 ≤ v ≤ 1}` and states in the proof
  that all equilibrium points lie inside `Φ`. Because `(0, C)` is an equilibrium point and
  `C ∈ ℝ₊` is arbitrary in `Π = (-1, 1) × ℝ₊³`, `Φ` omits `(0, C)` and fails to trap interior
  trajectories whenever `C > 1` (see `unitBox_not_trapping_of_C_gt_one`). Replacing `Φ` by
  `Φ_C = [0, 1] × [0, 1 + C]` restores universal validity for all `C > 0`
  (`bounded_and_eventually_mem_trappingBox`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_1901_01118

/-! ### 1. Domains, Trapping Boxes, and Smoothness -/

/-- Open half-plane `{(u, v) ∈ ℝ² | -C < u}` where `mhtField p` is smooth. -/
def validHalfPlane (p : Params) : Set (ℝ × ℝ) := {z | -p.C < z.1}

theorem validHalfPlane_def (p : Params) : validHalfPlane p = {z : ℝ × ℝ | -p.C < z.1} := rfl

/-- Positively invariant strip `Γ = {(u, v) ∈ ℝ² | 0 ≤ u ≤ 1 ∧ 0 ≤ v}` (`\label{the2}`). -/
def trappingStrip : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2}

/-- Sharp positively invariant trapping rectangle `Φ_C = [0, 1] × [0, 1 + C]`. -/
def trappingBox (p : Params) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 + p.C}

theorem trappingBox_def (p : Params) :
    trappingBox p = {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 + p.C} := rfl

/-- Unit square `Φ = [0, 1] × [0, 1]` stated in Theorem 3.1 (`\label{the2}`). -/
def unitBox : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1}

theorem isOpen_validHalfPlane (p : Params) : IsOpen (validHalfPlane p) :=
  isOpen_lt continuous_const continuous_fst

theorem stateQuadrant_subset_validHalfPlane (p : Params) :
    stateQuadrant ⊆ validHalfPlane p := fun z hz ↦ by
  rw [stateQuadrant_def] at hz
  dsimp [validHalfPlane]
  linarith [hz.1, p.C_pos]

theorem openFirstQuad_subset_validHalfPlane (p : Params) :
    openFirstQuad ⊆ validHalfPlane p :=
  openFirstQuad_subset_stateQuadrant.trans (stateQuadrant_subset_validHalfPlane p)

theorem trappingBox_subset_trappingStrip (p : Params) :
    trappingBox p ⊆ trappingStrip := fun _ hz ↦ ⟨hz.1, hz.2.1, hz.2.2.1⟩

theorem isCompact_trappingBox (p : Params) : IsCompact (trappingBox p) := by
  have heq : trappingBox p = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 + p.C) := by
    ext z
    simp only [trappingBox, mem_prod, mem_Icc, mem_ofPred_eq, and_assoc]
  rw [heq]
  exact isCompact_Icc.prod isCompact_Icc

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `mhtField p` on `validHalfPlane p = {z | -C < z.1}`. -/
theorem contDiffOn_mhtField (p : Params) :
    ContDiffOn ℝ ⊤ (mhtField p) (validHalfPlane p) := by
  have h1 : ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ z.1 * ((1 - z.1) * (z.1 - p.M) - p.Q * z.2)) :=
    contDiff_fst.mul (((contDiff_const.sub contDiff_fst).mul (contDiff_fst.sub contDiff_const)).sub
      (contDiff_const.mul contDiff_snd))
  have h2 : ContDiffOn ℝ ⊤
      (fun z : ℝ × ℝ ↦ (p.S * z.2 / (z.1 + p.C)) * (z.1 - z.2 + p.C)) (validHalfPlane p) :=
    (((contDiff_const.mul contDiff_snd).contDiffOn.div
      (contDiff_fst.add contDiff_const).contDiffOn
      (fun z hz ↦ by dsimp [validHalfPlane] at hz; linarith)).mul
      ((contDiff_fst.sub contDiff_snd).add contDiff_const).contDiffOn)
  exact h1.contDiffOn.prodMk h2

/-! ### 2. Positivity, Global Existence, and Positive Invariance -/

private lemma zero_on_Ici_of_hasDerivWithinAt_mul {y g : ℝ → ℝ}
    (hy0 : y 0 = 0)
    (hyd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (y s * g s) (Ici 0) s)
    (hg_cont : ContinuousOn g (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), y t = 0 := by
  intro t ht
  have hy_cont : ContinuousOn y (Icc 0 t) :=
    fun s hs ↦ (hyd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hy_sq_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ (y r) ^ 2) ((y s) ^ 2 * (2 * g s)) (Ici 0) s := by
    intro s hs
    have hd := (hyd s hs).pow 2
    refine hd.congr_deriv ?_
    ring
  have hy_sq_cont : ContinuousOn (fun r ↦ (y r) ^ 2) (Icc 0 t) :=
    hy_cont.pow 2
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono Icc_subset_Ici_self)
  let c : ℝ := max M₀ 0
  have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -(2 * c)) hy_sq_cont
    (fun s hs ↦ (hy_sq_deriv s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ by
      have habs : |g s| ≤ c := (hM₀ s (Ico_subset_Icc_self hs)).trans (le_max_left _ _)
      have hhi : g s ≤ c := (abs_le.mp habs).2
      have hsq : 0 ≤ (y s) ^ 2 := sq_nonneg (y s)
      simp only [neg_neg]
      nlinarith)
    ⟨ht, le_rfl⟩
  simp only [hy0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h1
  exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg (y t)))

private lemma mht_u_upper_bound (p : Params) {U u v : ℝ} (hU : 1 ≤ U) (hu : U < u) (hv : 0 ≤ v) :
    (mhtField p (u, v)).1 ≤ 0 := by
  simp only [mhtField_fst]
  have hu_pos : 0 < u := lt_of_lt_of_le (by linarith : (0 : ℝ) < U) hu.le
  have h1u : 1 - u < 0 := by linarith
  have huM : 0 < u - p.M := by linarith [p.M_lt_one]
  have hQv : 0 ≤ p.Q * v := mul_nonneg p.Q_pos.le hv
  have hprod : (1 - u) * (u - p.M) < 0 := mul_neg_of_neg_of_pos h1u huM
  nlinarith

private lemma mht_v_upper_bound (p : Params) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 1 + p.C < v) :
    (mhtField p (u, v)).2 ≤ 0 := by
  simp only [mhtField_snd]
  have hden : 0 < u + p.C := by linarith [p.C_pos]
  have hnum : u - v + p.C < 0 := by linarith
  have hv_nn : 0 ≤ v := by linarith [p.C_pos]
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (mul_nonneg p.S_pos.le hv_nn) hden.le) hnum.le

/-- Positivity preservation on `[0, T)` for scalar functions with `y' = y * g` and `y(0) > 0`. -/
theorem pos_on_Ico_of_hasDerivWithinAt_mul {y g : ℝ → ℝ} {T : ℝ}
    (hy0 : 0 < y 0)
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y s * g s) (Ico 0 T) s)
    (hg_cont : ContinuousOn g (Ico 0 T)) :
    ∀ t ∈ Ico 0 T, 0 < y t := by
  intro t ht
  by_contra hle
  push Not at hle
  have hy_cont : ContinuousOn y (Icc 0 t) := fun s hs ↦
    (hyd s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuousWithinAt.mono
      (fun r hr ↦ ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩)
  obtain ⟨t₀, ht₀_mem, hyt₀⟩ :=
    intermediate_value_Icc' ht.1 hy_cont ⟨hle, hy0.le⟩
  have ht₀_lt_T : t₀ < T := lt_of_le_of_lt ht₀_mem.2 ht.2
  let w : ℝ → ℝ := fun r ↦ y (t₀ - r)
  have hw0 : w 0 = 0 := by simp [w, hyt₀]
  have hw_cont : ContinuousOn w (Icc 0 t₀) :=
    (hy_cont.mono (Icc_subset_Icc_right ht₀_mem.2)).comp
      (continuous_sub_left t₀).continuousOn (fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  have hw_sq_deriv : ∀ r ∈ Ico 0 t₀,
      HasDerivWithinAt (fun x ↦ (w x) ^ 2) ((w r) ^ 2 * (-2 * g (t₀ - r))) (Ici r) r := by
    intro r hr
    have hsub_mem : t₀ - r ∈ Ico 0 T := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hsub_deriv : HasDerivWithinAt (fun x : ℝ ↦ t₀ - x) (-1) (Ici r) r := by
      simpa using ((hasDerivAt_id' r).const_sub t₀).hasDerivWithinAt
    have hmaps : MapsTo (fun x : ℝ ↦ t₀ - x) (Ici r) (Iio T) :=
      fun x (hx : r ≤ x) ↦ show t₀ - x < T by linarith [hr.1]
    have hyd_Iio : HasDerivWithinAt y (y (t₀ - r) * g (t₀ - r)) (Iio T) (t₀ - r) :=
      (hyd (t₀ - r) hsub_mem).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioo 0 T, isOpen_Ioo, ⟨sub_pos.mpr hr.2, hsub_mem.2⟩,
          fun x hx ↦ Ioo_subset_Ico_self hx.1⟩)
    have hw_d : HasDerivWithinAt w (-(y (t₀ - r) * g (t₀ - r))) (Ici r) r := by
      simpa [w, Function.comp_def] using hyd_Iio.scomp r hsub_deriv hmaps
    refine (hw_d.pow 2).congr_deriv ?_
    dsimp [w]; ring
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.mono (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩))
  let c : ℝ := max M₀ 0
  have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -(2 * c)) (hw_cont.pow 2)
    hw_sq_deriv
    (fun r hr ↦ by
      have hsub_Icc : t₀ - r ∈ Icc 0 t :=
        ⟨by linarith [hr.2], le_trans (by linarith [hr.1]) ht₀_mem.2⟩
      have habs : |g (t₀ - r)| ≤ c := (hM₀ (t₀ - r) hsub_Icc).trans (le_max_left _ _)
      have hlo : -c ≤ g (t₀ - r) := (abs_le.mp habs).1
      have hsq : 0 ≤ (w r) ^ 2 := sq_nonneg (w r)
      simp only [neg_neg, Pi.pow_apply]
      nlinarith)
    ⟨ht₀_mem.1, le_rfl⟩
  simp only [hw0, Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul] at h1
  have hwt₀ : w t₀ = 0 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg (w t₀)))
  simp only [w, sub_self] at hwt₀
  linarith

/-- **Positive invariance of the state quadrant `Ω = [0, ∞) × [0, ∞)`** (Kolmogorov axes
invariance). -/
theorem stateQuadrant_isPositivelyInvariant (p : Params) :
    ODE.IsPositivelyInvariant (mhtField p) stateQuadrant := by
  intro γ hγ hγ0 t ht
  have hu_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ (γ s).1 := by
    let g₁ : ℝ → ℝ := fun s ↦ (1 - (γ s).1) * ((γ s).1 - p.M) - p.Q * (γ s).2
    have hg₁_cont : ContinuousOn g₁ (Ici 0) :=
      ((continuousOn_const.sub (continuous_fst.comp_continuousOn hγ.continuousOn)).mul
        ((continuous_fst.comp_continuousOn hγ.continuousOn).sub continuousOn_const)).sub
        (continuousOn_const.mul (continuous_snd.comp_continuousOn hγ.continuousOn))
    have hd₁ : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ (γ r).1) ((γ s).1 * g₁ s) (Ici 0) s :=
      fun s hs ↦ by
        simpa [Function.comp_def, mhtField_def, g₁] using
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hγ.hasDerivWithinAt hs)
    rcases eq_or_lt_of_le hγ0.1 with hu0 | hu0
    · exact fun s hs ↦ (zero_on_Ici_of_hasDerivWithinAt_mul hu0.symm hd₁ hg₁_cont s hs).ge
    · exact fun s hs ↦ (pos_on_Ico_of_hasDerivWithinAt_mul (T := s + 1) hu0
        (fun r hr ↦ (hd₁ r hr.1).mono Ico_subset_Ici_self)
        (hg₁_cont.mono Ico_subset_Ici_self) s ⟨hs, by linarith⟩).le
  have hv_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ (γ s).2 := by
    let g₂ : ℝ → ℝ := fun s ↦ p.S * ((γ s).1 - (γ s).2 + p.C) / ((γ s).1 + p.C)
    have hg₂_cont : ContinuousOn g₂ (Ici 0) :=
      (continuousOn_const.mul (((continuous_fst.comp_continuousOn hγ.continuousOn).sub
        (continuous_snd.comp_continuousOn hγ.continuousOn)).add continuousOn_const)).div
        ((continuous_fst.comp_continuousOn hγ.continuousOn).add continuousOn_const)
        (fun s (hs : s ∈ Ici (0 : ℝ)) ↦ by have := hu_nn s hs; linarith [p.C_pos])
    have hd₂ : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ (γ r).2) ((γ s).2 * g₂ s) (Ici 0) s :=
      fun s hs ↦ by
        have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ.hasDerivWithinAt hs)
        refine hd.congr_deriv ?_
        simp only [ContinuousLinearMap.coe_snd', mhtField_def, g₂]; ring
    rcases eq_or_lt_of_le hγ0.2 with hv0 | hv0
    · exact fun s hs ↦ (zero_on_Ici_of_hasDerivWithinAt_mul hv0.symm hd₂ hg₂_cont s hs).ge
    · exact fun s hs ↦ (pos_on_Ico_of_hasDerivWithinAt_mul (T := s + 1) hv0
        (fun r hr ↦ (hd₂ r hr.1).mono Ico_subset_Ici_self)
        (hg₂_cont.mono Ico_subset_Ici_self) s ⟨hs, by linarith⟩).le
  exact ⟨hu_nn t ht, hv_nn t ht⟩

/-- **Global forward existence, uniqueness, and strict positivity** for every trajectory
initiated in `openFirstQuad`. -/
theorem existsUnique_globalForward_openFirstQuad (p : Params) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ openFirstQuad) :
    ∃ γ : ℝ → ℝ × ℝ,
      γ 0 = z₀ ∧
      (∀ τ ∈ Ici (0 : ℝ), γ τ ∈ openFirstQuad ∧ HasDerivAt γ (mhtField p (γ τ)) τ) ∧
      ∀ δ : ℝ → ℝ × ℝ, δ 0 = z₀ →
        (∀ τ ∈ Ici (0 : ℝ), δ τ ∈ validHalfPlane p ∧
          HasDerivWithinAt δ (mhtField p (δ τ)) (Ici 0) τ) →
        EqOn δ γ (Ici 0) := by
  let U : ℝ := max 1 z₀.1
  let V : ℝ := max (U + p.C) z₀.2 + 1
  have hU1 : 1 ≤ U := le_max_left _ _
  let K : Set (ℝ × ℝ) := Icc 0 U ×ˢ Icc 0 V
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKU : K ⊆ validHalfPlane p := fun z hz ↦ by
    dsimp [validHalfPlane, K] at hz ⊢
    linarith [hz.1.1, p.C_pos]
  obtain ⟨γ, hγ0, hγ_sol, hγ_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    (isOpen_validHalfPlane p) ((contDiffOn_mhtField p).of_le le_top)
    (openFirstQuad_subset_validHalfPlane p hz₀) hK hKU
    (fun T δ hT hδ0 hδ t ht ↦ by
      have hδ_cont : ContinuousOn δ (Ico 0 T) :=
        fun s hs ↦ (hδ s hs).2.continuousWithinAt.mono Ico_subset_Ici_self
      let gδ₁ : ℝ → ℝ := fun s ↦ (1 - (δ s).1) * ((δ s).1 - p.M) - p.Q * (δ s).2
      have hgδ₁ : ContinuousOn gδ₁ (Ico 0 T) :=
        ((continuousOn_const.sub (continuous_fst.comp_continuousOn hδ_cont)).mul
          ((continuous_fst.comp_continuousOn hδ_cont).sub continuousOn_const)).sub
          (continuousOn_const.mul (continuous_snd.comp_continuousOn hδ_cont))
      have hu_pos : ∀ s ∈ Ico 0 T, 0 < (δ s).1 :=
        pos_on_Ico_of_hasDerivWithinAt_mul (y := fun r ↦ (δ r).1) (g := gδ₁) (T := T)
          (hδ0 ▸ hz₀.1)
          (fun s hs ↦ by
            simpa [Function.comp_def, mhtField_def, gδ₁] using
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
                (hδ s hs).2).mono (Ico_subset_Ici_self : Ico 0 T ⊆ Ici 0))
          hgδ₁
      let gδ₂ : ℝ → ℝ := fun s ↦ p.S * ((δ s).1 - (δ s).2 + p.C) / ((δ s).1 + p.C)
      have hgδ₂ : ContinuousOn gδ₂ (Ico 0 T) :=
        (continuousOn_const.mul (((continuous_fst.comp_continuousOn hδ_cont).sub
          (continuous_snd.comp_continuousOn hδ_cont)).add continuousOn_const)).div
          ((continuous_fst.comp_continuousOn hδ_cont).add continuousOn_const)
          (fun s hs ↦ by have := hu_pos s hs; linarith [p.C_pos])
      have hv_pos : ∀ s ∈ Ico 0 T, 0 < (δ s).2 :=
        pos_on_Ico_of_hasDerivWithinAt_mul (y := fun r ↦ (δ r).2) (g := gδ₂) (T := T)
          (hδ0 ▸ hz₀.2)
          (fun s hs ↦ by
            have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
              (hδ s hs).2).mono (Ico_subset_Ici_self : Ico 0 T ⊆ Ici 0)
            refine hd.congr_deriv ?_
            simp only [ContinuousLinearMap.coe_snd', mhtField_def, gδ₂]; ring)
          hgδ₂
      have hu_le : ∀ s ∈ Ico 0 T, (δ s).1 ≤ U :=
        ODE.le_of_hasDerivWithinAt_nonpos_of_gt
          (continuous_fst.comp_continuousOn hδ_cont)
          (fun s hs ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hδ s hs).2).mono (Ici_subset_Ici.mpr hs.1))
          (by rw [hδ0]; exact le_max_right _ _)
          (fun s hs hgt ↦ mht_u_upper_bound p hU1 hgt (hv_pos s hs).le)
      have hv_le : ∀ s ∈ Ico 0 T, (δ s).2 ≤ V :=
        ODE.le_of_hasDerivWithinAt_nonpos_of_gt
          (continuous_snd.comp_continuousOn hδ_cont)
          (fun s hs ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hδ s hs).2).mono (Ici_subset_Ici.mpr hs.1))
          (by rw [hδ0]; dsimp [V]; linarith [le_max_right (U + p.C) z₀.2])
          (fun s hs hgt ↦ by
            dsimp
            rw [mhtField_def]
            dsimp
            have hden : 0 < (δ s).1 + p.C := by linarith [(hu_pos s hs).le, p.C_pos]
            have hnum : (δ s).1 - (δ s).2 + p.C < 0 := by
              have h1 := hu_le s hs
              dsimp [V] at hgt
              linarith [le_max_left (U + p.C) z₀.2]
            exact mul_nonpos_of_nonneg_of_nonpos
              (div_nonneg (mul_nonneg p.S_pos.le (hv_pos s hs).le) hden.le) hnum.le)
      exact ⟨⟨(hu_pos t ht).le, hu_le t ht⟩, ⟨(hv_pos t ht).le, hv_le t ht⟩⟩)
  have hγ_cont : ContinuousOn γ (Ici 0) :=
    fun s hs ↦ (hγ_sol s hs).2.2.continuousAt.continuousWithinAt
  let gγ₁ : ℝ → ℝ := fun s ↦ (1 - (γ s).1) * ((γ s).1 - p.M) - p.Q * (γ s).2
  have hgγ₁ : ContinuousOn gγ₁ (Ici 0) :=
    ((continuousOn_const.sub (continuous_fst.comp_continuousOn hγ_cont)).mul
      ((continuous_fst.comp_continuousOn hγ_cont).sub continuousOn_const)).sub
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hγ_cont))
  have hu_pos_all : ∀ τ ∈ Ici (0 : ℝ), 0 < (γ τ).1 := fun τ hτ ↦
    pos_on_Ico_of_hasDerivWithinAt_mul (y := fun r ↦ (γ r).1) (g := gγ₁) (T := τ + 1)
      (hγ0 ▸ hz₀.1)
      (fun s hs ↦ by
        simpa [Function.comp_def, mhtField_def, gγ₁] using
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hγ_sol s hs.1).2.2.hasDerivWithinAt).mono
            (Ico_subset_Ici_self : Ico 0 (τ + 1) ⊆ Ici 0))
      (hgγ₁.mono Ico_subset_Ici_self)
      τ ⟨hτ, by linarith⟩
  let gγ₂ : ℝ → ℝ := fun s ↦ p.S * ((γ s).1 - (γ s).2 + p.C) / ((γ s).1 + p.C)
  have hgγ₂ : ContinuousOn gγ₂ (Ici 0) :=
    (continuousOn_const.mul (((continuous_fst.comp_continuousOn hγ_cont).sub
      (continuous_snd.comp_continuousOn hγ_cont)).add continuousOn_const)).div
      ((continuous_fst.comp_continuousOn hγ_cont).add continuousOn_const)
      (fun s (hs : s ∈ Ici (0 : ℝ)) ↦ by have := hu_pos_all s hs; linarith [p.C_pos])
  have hv_pos_all : ∀ τ ∈ Ici (0 : ℝ), 0 < (γ τ).2 := fun τ hτ ↦
    pos_on_Ico_of_hasDerivWithinAt_mul (y := fun r ↦ (γ r).2) (g := gγ₂) (T := τ + 1)
      (hγ0 ▸ hz₀.2)
      (fun s hs ↦ by
        have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ_sol s hs.1).2.2.hasDerivWithinAt).mono
          (Ico_subset_Ici_self : Ico 0 (τ + 1) ⊆ Ici 0)
        refine hd.congr_deriv ?_
        simp only [ContinuousLinearMap.coe_snd', mhtField_def, gγ₂]; ring)
      (hgγ₂.mono Ico_subset_Ici_self)
      τ ⟨hτ, by linarith⟩
  exact ⟨γ, hγ0, fun τ hτ ↦ ⟨⟨hu_pos_all τ hτ, hv_pos_all τ hτ⟩, (hγ_sol τ hτ).2.2⟩, hγ_uniq⟩

/-- **Positive invariance of the strip `Γ = [0, 1] × [0, ∞)`** (`\label{the2}`). -/
theorem trappingStrip_isPositivelyInvariant (p : Params) :
    ODE.IsPositivelyInvariant (mhtField p) trappingStrip := by
  intro γ hγ hγ0 t ht
  have hquad : ∀ s ∈ Ici (0 : ℝ), γ s ∈ stateQuadrant := fun s hs ↦
    stateQuadrant_isPositivelyInvariant p γ hγ ⟨hγ0.1, hγ0.2.2⟩ s hs
  have hu_le : ∀ s ∈ Ici (0 : ℝ), (γ s).1 ≤ 1 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (continuous_fst.comp_continuousOn hγ.continuousOn)
      (fun s hs ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ.hasDerivWithinAt hs)).mono (Ici_subset_Ici.mpr hs))
      hγ0.2.1 (fun s hs hgt ↦ mht_u_upper_bound p le_rfl hgt (hquad s hs).2)
  exact ⟨(hquad t ht).1, hu_le t ht, (hquad t ht).2⟩

/-- **Positive invariance of the trapping rectangle `Φ_C = [0, 1] × [0, 1 + C]`**. -/
theorem trappingBox_isPositivelyInvariant (p : Params) :
    ODE.IsPositivelyInvariant (mhtField p) (trappingBox p) := by
  intro γ hγ hγ0 t ht
  have hstrip : ∀ s ∈ Ici (0 : ℝ), γ s ∈ trappingStrip := fun s hs ↦
    trappingStrip_isPositivelyInvariant p γ hγ ⟨hγ0.1, hγ0.2.1, hγ0.2.2.1⟩ s hs
  have hv_le : ∀ s ∈ Ici (0 : ℝ), (γ s).2 ≤ 1 + p.C :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (continuous_snd.comp_continuousOn hγ.continuousOn)
      (fun s hs ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ.hasDerivWithinAt hs)).mono (Ici_subset_Ici.mpr hs))
      hγ0.2.2.2 (fun s hs hgt ↦ mht_v_upper_bound p (hstrip s hs).1 (hstrip s hs).2.1 hgt)
  exact ⟨(hstrip t ht).1, (hstrip t ht).2.1, (hstrip t ht).2.2, hv_le t ht⟩

/-! ### 3. Boundedness and Eventual Trapping (Theorem 3.1) -/

/-- **Theorem 3.1 (`\label{the2}`, repaired sharp form)**: every global forward solution
`γ : [0, ∞) → ℝ × ℝ` of `\eqref{hta2}` initiated in `openFirstQuad` is bounded and enters the
positively invariant rectangle `Φ_C = [0, 1] × [0, 1 + C]` in finite time (and hence remains in
`Φ_C` for all subsequent times). -/
theorem bounded_and_eventually_mem_trappingBox (p : Params) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (mhtField p) univ (γ 0) γ)
    (hγ0 : γ 0 ∈ openFirstQuad) :
    (∃ B : ℝ, ∀ τ ∈ Ici (0 : ℝ), ‖γ τ‖ ≤ B) ∧
      ∃ T ≥ 0, ∀ τ ≥ T, γ τ ∈ trappingBox p := by
  let U : ℝ := max 1 (γ 0).1
  let V : ℝ := max (U + p.C) (γ 0).2 + 1
  have hU1 : 1 ≤ U := le_max_left _ _
  have hquad : ∀ τ ∈ Ici (0 : ℝ), γ τ ∈ stateQuadrant := fun τ hτ ↦
    stateQuadrant_isPositivelyInvariant p γ hγ (openFirstQuad_subset_stateQuadrant hγ0) τ hτ
  have hu_le_U : ∀ τ ∈ Ici (0 : ℝ), (γ τ).1 ≤ U :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (continuous_fst.comp_continuousOn hγ.continuousOn)
      (fun s hs ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ.hasDerivWithinAt hs)).mono (Ici_subset_Ici.mpr hs))
      (le_max_right _ _) (fun s hs hgt ↦ mht_u_upper_bound p hU1 hgt (hquad s hs).2)
  have hv_le_V : ∀ τ ∈ Ici (0 : ℝ), (γ τ).2 ≤ V :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (continuous_snd.comp_continuousOn hγ.continuousOn)
      (fun s hs ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ.hasDerivWithinAt hs)).mono (Ici_subset_Ici.mpr hs))
      (by dsimp [V]; linarith [le_max_right (U + p.C) (γ 0).2])
      (fun s hs hgt ↦ by
        dsimp
        rw [mhtField_def]
        dsimp
        have hden : 0 < (γ s).1 + p.C := by linarith [(hquad s hs).1, p.C_pos]
        have hnum : (γ s).1 - (γ s).2 + p.C < 0 := by
          have h1 := hu_le_U s hs
          dsimp [V] at hgt
          linarith [le_max_left (U + p.C) (γ 0).2]
        exact mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (mul_nonneg p.S_pos.le (hquad s hs).2) hden.le) hnum.le)
  have hbound : ∃ B : ℝ, ∀ τ ∈ Ici (0 : ℝ), ‖γ τ‖ ≤ B := by
    refine ⟨max U V, fun τ hτ ↦ ?_⟩
    rw [Prod.norm_def, max_le_iff, Real.norm_of_nonneg (hquad τ hτ).1,
      Real.norm_of_nonneg (hquad τ hτ).2]
    exact ⟨(hu_le_U τ hτ).trans (le_max_left _ _), (hv_le_V τ hτ).trans (le_max_right _ _)⟩
  -- Positive lower bound `vmin > 0` for `v(τ)` on `[0, ∞)`
  let vmin : ℝ := min (γ 0).2 (p.C / 2)
  have hvmin_pos : 0 < vmin := lt_min hγ0.2 (half_pos p.C_pos)
  have hv_ge_vmin : ∀ τ ∈ Ici (0 : ℝ), vmin ≤ (γ τ).2 := by
    have hneg_le : ∀ τ ∈ Ici (0 : ℝ), -(γ τ).2 ≤ -vmin :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
        (continuous_snd.comp_continuousOn hγ.continuousOn).neg
        (fun s hs ↦ (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ.hasDerivWithinAt hs)).neg).mono (Ici_subset_Ici.mpr hs))
        (by dsimp [vmin]; linarith [min_le_left (γ 0).2 (p.C / 2)])
        (fun s hs hgt ↦ by
          dsimp
          rw [mhtField_def]
          dsimp
          have hvs_lt : (γ s).2 < p.C / 2 := by
            dsimp [vmin] at hgt
            linarith [min_le_right (γ 0).2 (p.C / 2)]
          have hden : 0 < (γ s).1 + p.C := by linarith [(hquad s hs).1, p.C_pos]
          have hnum : 0 < (γ s).1 - (γ s).2 + p.C := by linarith [(hquad s hs).1, p.C_pos]
          have hpos : 0 ≤ p.S * (γ s).2 / ((γ s).1 + p.C) * ((γ s).1 - (γ s).2 + p.C) :=
            mul_nonneg (div_nonneg (mul_nonneg p.S_pos.le (hquad s hs).2) hden.le) hnum.le
          linarith)
    intro τ hτ; linarith [hneg_le τ hτ]
  -- Step 1: Finite-time entry into `u ≤ 1`
  have hT1 : ∃ T₁ ≥ 0, ∀ τ ≥ T₁, (γ τ).1 ≤ 1 := by
    let rate₁ : ℝ := p.Q * vmin
    have hrate₁ : 0 < rate₁ := mul_pos p.Q_pos hvmin_pos
    let T₁ : ℝ := max 0 (((γ 0).1 - 1) / rate₁)
    refine ⟨T₁, le_max_left _ _, fun τ hτ ↦ ?_⟩
    by_contra hgt1
    push Not at hgt1
    have hge1 : ∀ s ∈ Icc 0 τ, 1 ≤ (γ s).1 := by
      intro s hs
      by_contra hlt1
      push Not at hlt1
      have hstay : ∀ r ∈ Ici (0 : ℝ), (γ (s + r)).1 ≤ 1 :=
        ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
          ((continuous_fst.comp_continuousOn hγ.continuousOn).comp
            (continuous_const.add continuous_id).continuousOn
            (fun x (hx : 0 ≤ x) ↦ show 0 ≤ s + x by linarith [hs.1, hx]))
          (fun r (hr : 0 ≤ r) ↦ by
            have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt
              (s + r) (hγ.hasDerivWithinAt (show 0 ≤ s + r by linarith [hs.1, hr]))
            have hshift : HasDerivWithinAt (fun x : ℝ ↦ s + x) 1 (Ici (0 : ℝ)) r := by
              simpa using ((hasDerivAt_id' r).const_add s).hasDerivWithinAt
            have hmaps : MapsTo (fun x : ℝ ↦ s + x) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
              fun x (hx : 0 ≤ x) ↦ show 0 ≤ s + x by linarith [hs.1, hx]
            simpa [Function.comp_def, mhtField_def] using (hd.scomp r hshift hmaps).mono
              (Ici_subset_Ici.mpr hr))
          (by simpa using hlt1.le)
          (fun r (hr : 0 ≤ r) hgt ↦
            mht_u_upper_bound p le_rfl hgt
              (hquad (s + r) (show 0 ≤ s + r by linarith [hs.1, hr])).2)
      have hτ_eq := hstay (τ - s) (sub_nonneg.mpr hs.2)
      rw [add_sub_cancel] at hτ_eq
      linarith
    have hlin : ∀ s ∈ Icc 0 τ,
        HasDerivWithinAt (fun r ↦ (γ r).1 + rate₁ * r)
          ((mhtField p (γ s)).1 + rate₁) (Icc 0 τ) s := fun s hs ↦ by
      have hd1 : HasDerivWithinAt (fun r ↦ (γ r).1) (mhtField p (γ s)).1 (Icc 0 τ) s := by
        have h : HasDerivWithinAt (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ γ)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ) (mhtField p (γ s))) (Icc 0 τ) s :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hγ.hasDerivWithinAt hs.1)).mono Icc_subset_Ici_self
        simpa [Function.comp_def] using h
      have hd2 : HasDerivWithinAt (fun r : ℝ ↦ rate₁ * r) rate₁ (Icc 0 τ) s := by
        simpa using ((hasDerivAt_id' s).const_mul rate₁).hasDerivWithinAt
      exact hd1.fun_add hd2
    have hanti : AntitoneOn (fun r ↦ (γ r).1 + rate₁ * r) (Icc 0 τ) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
        (fun s hs ↦ (hlin s hs).continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hlin s (Ioo_subset_Icc_self hs)).mono interior_subset)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      have hs_Icc : s ∈ Icc 0 τ := Ioo_subset_Icc_self hs
      have hu1 := hge1 s hs_Icc
      have hv1 := hv_ge_vmin s hs_Icc.1
      rw [mhtField_def]
      dsimp [rate₁]
      have h1u : 1 - (γ s).1 ≤ 0 := sub_nonpos.mpr hu1
      have huM : 0 < (γ s).1 - p.M := sub_pos.mpr (p.M_lt_one.trans_le hu1)
      have hprod_nonpos : (1 - (γ s).1) * ((γ s).1 - p.M) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1u huM.le
      have hbrack : (1 - (γ s).1) * ((γ s).1 - p.M) - p.Q * (γ s).2 ≤ -(p.Q * vmin) := by
        nlinarith [p.Q_pos]
      have hneg_prod : (γ s).1 * ((1 - (γ s).1) * ((γ s).1 - p.M) - p.Q * (γ s).2) ≤
          -(p.Q * vmin) := by
        nlinarith [p.Q_pos, hvmin_pos]
      linarith
    have hdec := hanti ⟨le_rfl, le_trans (le_max_left _ _) hτ⟩
      ⟨le_trans (le_max_left _ _) hτ, le_rfl⟩ (le_trans (le_max_left _ _) hτ)
    simp only [mul_zero, add_zero] at hdec
    have hτ_ge : ((γ 0).1 - 1) / rate₁ ≤ τ := (le_max_right _ _).trans hτ
    have hmul : (γ 0).1 - 1 ≤ rate₁ * τ := (div_le_iff₀' hrate₁).mp hτ_ge
    linarith
  obtain ⟨T₁, hT₁_nn, hT₁⟩ := hT1
  -- Step 2: Strict bound `u ≤ 1 - δu < 1` for `τ ≥ T₁ + 1`
  let δu : ℝ := min (1 / 2) (min (p.Q * vmin / 4) (p.Q * vmin / (2 * (1 - p.M))))
  have hδu_pos : 0 < δu := lt_min (by norm_num)
    (lt_min (div_pos (mul_pos p.Q_pos hvmin_pos) (by norm_num))
      (div_pos (mul_pos p.Q_pos hvmin_pos) (by linarith [p.M_lt_one] : 0 < 2 * (1 - p.M))))
  have hδu_le_half : δu ≤ 1 / 2 := min_le_left _ _
  have hδu_le_quarter : δu ≤ p.Q * vmin / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδu_le_slope : δu ≤ p.Q * vmin / (2 * (1 - p.M)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hu_near_one_neg : ∀ s ∈ Ici (0 : ℝ), 1 - δu ≤ (γ s).1 → (γ s).1 ≤ 1 →
      (mhtField p (γ s)).1 ≤ -(p.Q * vmin / 4) := by
    intro s hs hlo hhi
    rw [mhtField_def]
    dsimp
    have hus_ge : 1 / 2 ≤ (γ s).1 := by linarith
    have h1u_nn : 0 ≤ 1 - (γ s).1 := sub_nonneg.mpr hhi
    have h1u_le : 1 - (γ s).1 ≤ δu := by linarith
    have huM_le : (γ s).1 - p.M ≤ 1 - p.M := sub_le_sub_right hhi p.M
    have h1M_pos : 0 < 1 - p.M := sub_pos.mpr p.M_lt_one
    have hprod1 : (1 - (γ s).1) * ((γ s).1 - p.M) ≤ δu * (1 - p.M) :=
      (mul_le_mul_of_nonneg_left huM_le h1u_nn).trans
        (mul_le_mul_of_nonneg_right h1u_le h1M_pos.le)
    have hprod2 : δu * (1 - p.M) ≤ p.Q * vmin / 2 := by
      have hmul := (le_div_iff₀ (by linarith : 0 < 2 * (1 - p.M))).mp hδu_le_slope
      linarith
    have hQv : p.Q * vmin ≤ p.Q * (γ s).2 :=
      mul_le_mul_of_nonneg_left (hv_ge_vmin s hs) p.Q_pos.le
    have hbracket : (1 - (γ s).1) * ((γ s).1 - p.M) - p.Q * (γ s).2 ≤ -(p.Q * vmin / 2) := by
      linarith
    nlinarith
  have hu_stay_below : ∀ t₀ ∈ Ici (0 : ℝ), (γ t₀).1 ≤ 1 - δu → ∀ τ ≥ t₀, (γ τ).1 ≤ 1 - δu := by
    intro t₀ (ht₀_nn : 0 ≤ t₀) ht₀_le τ hτ
    have hmaps : MapsTo (fun x : ℝ ↦ t₀ + x) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
      fun x (hx0 : 0 ≤ x) ↦ show 0 ≤ t₀ + x by linarith
    have hcont : ContinuousOn (fun r ↦ (γ (t₀ + r)).1) (Ici (0 : ℝ)) :=
      (continuous_fst.comp_continuousOn hγ.continuousOn).comp
        (continuous_const.add continuous_id).continuousOn hmaps
    have hstay := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      hcont
      (fun r (hr0 : 0 ≤ r) ↦ by
        have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt
          (t₀ + r) (hγ.hasDerivWithinAt (show 0 ≤ t₀ + r by linarith))
        have hshift : HasDerivWithinAt (fun x : ℝ ↦ t₀ + x) 1 (Ici (0 : ℝ)) r := by
          simpa using ((hasDerivAt_id' r).const_add t₀).hasDerivWithinAt
        simpa [Function.comp_def, mhtField_def] using
          (hd.scomp r hshift hmaps).mono (Ici_subset_Ici.mpr hr0))
      (by simpa using ht₀_le) (fun r (hr0 : 0 ≤ r) hgt ↦ by
        have htr : 0 ≤ t₀ + r := by linarith
        rcases le_or_gt ((γ (t₀ + r)).1) 1 with hle1 | hgt1
        · exact (hu_near_one_neg (t₀ + r) htr hgt.le hle1).trans (by linarith)
        · exact mht_u_upper_bound p le_rfl hgt1 (hquad (t₀ + r) htr).2)
      (τ - t₀) (sub_nonneg.mpr hτ)
    simpa [add_sub_cancel] using hstay
  have hu_at_T1_add : (γ (T₁ + 1)).1 ≤ 1 - δu := by
    by_cases hex : ∃ s ∈ Icc T₁ (T₁ + 1), (γ s).1 ≤ 1 - δu
    · obtain ⟨s, hs, hs_le⟩ := hex
      exact hu_stay_below s (hT₁_nn.trans hs.1) hs_le (T₁ + 1) hs.2
    · push Not at hex
      let rate₂ : ℝ := p.Q * vmin / 4
      have hlin2 : ∀ s ∈ Icc T₁ (T₁ + 1),
          HasDerivWithinAt (fun r ↦ (γ r).1 + rate₂ * r)
            ((mhtField p (γ s)).1 + rate₂) (Icc T₁ (T₁ + 1)) s := fun s hs ↦ by
        have hd1 : HasDerivWithinAt (fun r ↦ (γ r).1) (mhtField p (γ s)).1
            (Icc T₁ (T₁ + 1)) s := by
          have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hγ.hasDerivWithinAt (hT₁_nn.trans hs.1))).mono
            (fun _ (h : _ ∈ Icc T₁ (T₁ + 1)) ↦ show 0 ≤ _ from hT₁_nn.trans h.1)
          simpa [Function.comp_def] using h
        have hd2 : HasDerivWithinAt (fun r : ℝ ↦ rate₂ * r) rate₂ (Icc T₁ (T₁ + 1)) s := by
          simpa using ((hasDerivAt_id' s).const_mul rate₂).hasDerivWithinAt
        exact hd1.fun_add hd2
      have hanti2 : AntitoneOn (fun r ↦ (γ r).1 + rate₂ * r) (Icc T₁ (T₁ + 1)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T₁ (T₁ + 1))
          (fun s hs ↦ (hlin2 s hs).continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hlin2 s (Ioo_subset_Icc_self hs)).mono interior_subset)
          (fun s hs ↦ ?_)
        rw [interior_Icc] at hs
        have hs_Icc : s ∈ Icc T₁ (T₁ + 1) := Ioo_subset_Icc_self hs
        have hderiv_le := hu_near_one_neg s (hT₁_nn.trans hs_Icc.1) (hex s hs_Icc).le
          (hT₁ s hs_Icc.1)
        dsimp [rate₂]; linarith
      have hdec2 := hanti2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : T₁ ≤ T₁ + 1)
      have hT1_le : (γ T₁).1 ≤ 1 := hT₁ T₁ le_rfl
      dsimp [rate₂] at hdec2
      linarith
  have hu_strict : ∀ τ ≥ T₁ + 1, (γ τ).1 ≤ 1 - δu :=
    hu_stay_below (T₁ + 1) (show 0 ≤ T₁ + 1 by linarith) hu_at_T1_add
  -- Step 3: Finite-time entry into `v ≤ 1 + C` for `τ ≥ T₁ + 1`
  let T₀ : ℝ := T₁ + 1
  have hT₀_nn : 0 ≤ T₀ := by dsimp [T₀]; linarith
  let rate₃ : ℝ := p.S * δu
  have hrate₃ : 0 < rate₃ := mul_pos p.S_pos hδu_pos
  let T₂ : ℝ := T₀ + max 0 (((γ T₀).2 - (1 + p.C)) / rate₃)
  refine ⟨hbound, T₂,
    by dsimp [T₂]; linarith [le_max_left (0 : ℝ) (((γ T₀).2 - (1 + p.C)) / rate₃)],
    fun τ hτ ↦ ?_⟩
  have hτ_ge_T₀ : T₀ ≤ τ := by
    dsimp [T₂] at hτ; linarith [le_max_left (0 : ℝ) (((γ T₀).2 - (1 + p.C)) / rate₃)]
  have hτ_ge_T₁ : T₁ ≤ τ := by dsimp [T₀] at hτ_ge_T₀; linarith
  refine ⟨(hquad τ (hT₀_nn.trans hτ_ge_T₀)).1, hT₁ τ hτ_ge_T₁,
    (hquad τ (hT₀_nn.trans hτ_ge_T₀)).2, ?_⟩
  by_contra hgtC
  push Not at hgtC
  have hv_ge_C : ∀ s ∈ Icc T₀ τ, 1 + p.C ≤ (γ s).2 := by
    intro s hs
    by_contra hltC
    push Not at hltC
    have hmaps_v : MapsTo (fun x : ℝ ↦ s + x) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
      fun x (hx0 : 0 ≤ x) ↦ show 0 ≤ s + x by linarith [hT₀_nn, hs.1]
    have hcont_v : ContinuousOn (fun r ↦ (γ (s + r)).2) (Ici (0 : ℝ)) :=
      (continuous_snd.comp_continuousOn hγ.continuousOn).comp
        (continuous_const.add continuous_id).continuousOn hmaps_v
    have hstay_v : ∀ r ∈ Ici (0 : ℝ), (γ (s + r)).2 ≤ 1 + p.C :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
        hcont_v
        (fun r (hr0 : 0 ≤ r) ↦ by
          have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (s + r)
            (hγ.hasDerivWithinAt (show 0 ≤ s + r by linarith [hT₀_nn, hs.1, hr0]))
          have hshift : HasDerivWithinAt (fun x : ℝ ↦ s + x) 1 (Ici (0 : ℝ)) r := by
            simpa using ((hasDerivAt_id' r).const_add s).hasDerivWithinAt
          simpa [Function.comp_def, mhtField_def] using
            (hd.scomp r hshift hmaps_v).mono (Ici_subset_Ici.mpr hr0))
        (by simpa using hltC.le)
        (fun r (hr0 : 0 ≤ r) hgt ↦ by
          have hs0 : 0 ≤ s := hT₀_nn.trans hs.1
          have hsT1 : T₁ ≤ s := by dsimp [T₀] at hs; linarith [hs.1]
          exact mht_v_upper_bound p
            (hquad (s + r) (show 0 ≤ s + r from add_nonneg hs0 hr0)).1
            (hT₁ (s + r) (show T₁ ≤ s + r from le_add_of_le_of_nonneg hsT1 hr0)) hgt)
    have hτ_eq := hstay_v (τ - s) (sub_nonneg.mpr hs.2)
    rw [add_sub_cancel] at hτ_eq
    linarith
  have hlin3 : ∀ s ∈ Icc T₀ τ,
      HasDerivWithinAt (fun r ↦ (γ r).2 + rate₃ * r)
        ((mhtField p (γ s)).2 + rate₃) (Icc T₀ τ) s := fun s hs ↦ by
    have hd1 : HasDerivWithinAt (fun r ↦ (γ r).2) (mhtField p (γ s)).2 (Icc T₀ τ) s := by
      have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ.hasDerivWithinAt (hT₀_nn.trans hs.1))).mono
        (fun _ (h : _ ∈ Icc T₀ τ) ↦ show 0 ≤ _ from hT₀_nn.trans h.1)
      simpa [Function.comp_def] using h
    have hd2 : HasDerivWithinAt (fun r : ℝ ↦ rate₃ * r) rate₃ (Icc T₀ τ) s := by
      simpa using ((hasDerivAt_id' s).const_mul rate₃).hasDerivWithinAt
    exact hd1.fun_add hd2
  have hanti3 : AntitoneOn (fun r ↦ (γ r).2 + rate₃ * r) (Icc T₀ τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T₀ τ)
      (fun s hs ↦ (hlin3 s hs).continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hlin3 s (Ioo_subset_Icc_self hs)).mono interior_subset)
      (fun s hs ↦ ?_)
    rw [interior_Icc] at hs
    have hs_Icc : s ∈ Icc T₀ τ := Ioo_subset_Icc_self hs
    have hus := hu_strict s hs_Icc.1
    have hvs := hv_ge_C s hs_Icc
    have hus_nn := (hquad s (hT₀_nn.trans hs_Icc.1)).1
    rw [mhtField_def]
    dsimp [rate₃]
    have hden_pos : 0 < (γ s).1 + p.C := by linarith [p.C_pos]
    have hden_le : (γ s).1 + p.C ≤ 1 + p.C := by
      have hsT1 : T₁ ≤ s := by dsimp [T₀] at hs_Icc; linarith [hs_Icc.1]
      linarith [hT₁ s hsT1]
    have hfrac : p.S ≤ p.S * (γ s).2 / ((γ s).1 + p.C) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith [p.S_pos]
    have hnum : (γ s).1 - (γ s).2 + p.C ≤ -δu := by linarith
    nlinarith [p.S_pos, hδu_pos]
  have hdec3 := hanti3 ⟨le_rfl, hτ_ge_T₀⟩ ⟨hτ_ge_T₀, le_rfl⟩ hτ_ge_T₀
  have hsub_ge : ((γ T₀).2 - (1 + p.C)) / rate₃ ≤ τ - T₀ := by
    dsimp [T₂] at hτ
    linarith [le_max_right (0 : ℝ) (((γ T₀).2 - (1 + p.C)) / rate₃)]
  have hmul3 : (γ T₀).2 - (1 + p.C) ≤ rate₃ * (τ - T₀) := (div_le_iff₀' hrate₃).mp hsub_ge
  linarith

/-! ### 4. Counterexample to Unit-Square Trapping When `C > 1` (Erratum to Theorem 3.1) -/

/-- Counterexample parameters with `C = 2 > 1` (`M = 1/2, S = 1, Q = 1, C = 2`). -/
noncomputable def counterexampleParamsC2 : Params where
  M := 1 / 2
  S := 1
  Q := 1
  C := 2
  neg_one_lt_M := by norm_num
  M_lt_one := by norm_num
  S_pos := by norm_num
  Q_pos := by norm_num
  C_pos := by norm_num

/-- **Counterexample to Theorem 3.1 for `C > 1`**: for `p = (M, S, Q, C) = (1/2, 1, 1, 2)`,
the equilibrium `(0, C) = (0, 2)` lies outside `Φ = [0, 1] × [0, 1]`, and the global forward
solution starting at `(1/2, 3/2) ∈ openFirstQuad` satisfies `v(τ) ≥ 3/2 > 1` for all `τ ≥ 0`,
hence never enters `Φ = [0, 1] × [0, 1]`. -/
theorem unitBox_not_trapping_of_C_gt_one :
    eqPredatorOnly counterexampleParamsC2 ∉ unitBox ∧
      ∃ γ : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (mhtField counterexampleParamsC2) univ (1 / 2, 3 / 2) γ ∧
        (1 / 2, 3 / 2) ∈ openFirstQuad ∧
        ∀ τ ≥ 0, γ τ ∉ unitBox := by
  refine ⟨fun hmem ↦ by simp [eqPredatorOnly_def, counterexampleParamsC2, unitBox] at hmem, ?_⟩
  have hz₀ : ((1 / 2 : ℝ), (3 / 2 : ℝ)) ∈ openFirstQuad := ⟨by norm_num, by norm_num⟩
  obtain ⟨γ, hγ0, hγ, _⟩ := existsUnique_globalForward_openFirstQuad counterexampleParamsC2 hz₀
  refine ⟨γ, ⟨hγ0, fun _ _ ↦ mem_univ _, fun τ hτ ↦ (hγ τ hτ).2.hasDerivWithinAt⟩, hz₀, ?_⟩
  intro τ hτ hbox
  have hv_ge : (3 / 2 : ℝ) ≤ (γ τ).2 := by
    have hneg : -(γ τ).2 ≤ -(3 / 2 : ℝ) :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
        (fun s hs ↦ (continuous_snd.comp_continuousOn
          (fun r hr ↦ (hγ r hr).2.continuousAt.continuousWithinAt)).neg s hs)
        (fun s hs ↦ (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ s hs).2.hasDerivWithinAt).neg).mono (Ici_subset_Ici.mpr hs))
        (by dsimp; rw [hγ0])
        (fun s hs hgt ↦ by
          dsimp
          rw [mhtField_def]
          dsimp [counterexampleParamsC2]
          have hvs_lt : (γ s).2 < 3 / 2 := by dsimp at hgt; linarith
          have hus_pos : 0 < (γ s).1 := (hγ s hs).1.1
          have hvs_pos : 0 < (γ s).2 := (hγ s hs).1.2
          have hpos : 0 ≤ 1 * (γ s).2 / ((γ s).1 + 2) * ((γ s).1 - (γ s).2 + 2) :=
            mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
          linarith)
        τ hτ
    linarith
  have hv_le1 : (γ τ).2 ≤ 1 := hbox.2.2.2
  linarith

end Papers.arxiv_1901_01118
