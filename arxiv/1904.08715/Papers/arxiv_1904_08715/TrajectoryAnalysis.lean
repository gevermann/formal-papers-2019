module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Madhuri Patil, Sachin Bhalekar, "Analysis of solution trajectories of linear fractional order
systems", arXiv:1904.08715v1, https://arxiv.org/abs/1904.08715v1 (Pramana 94.1 (2020): 1-14,
DOI: 10.1007/s12043-020-01951-8). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_1904_08715.Bifurcation
public import Papers.arxiv_1904_08715.Examples
public import Papers.arxiv_1904_08715.Preliminaries

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Linear Trajectory Transformations, Real Canonical Similarity, and Semigroup Analysis

Formalizes Section 4 (Lemmas 4.1–4.2, Theorems 4.1–4.2, and their geometric and semigroup comments)
and Section 7 (Conclusion: failure of the classical dynamical-system flow semigroup law for linear
Caputo fractional systems) of Madhuri Patil and Sachin Bhalekar, *Analysis of solution trajectories
of linear fractional order systems* (`arXiv:1904.08715`, `1.tex`).

## Main declarations

- **Global positivity (`Real`)**: `mittagLefflerOne_pos_of_lt_one`,
  `mittagLefflerOne_ne_zero_of_lt_one`.
- **Real canonical similarity (`Matrix`)**: `charpoly_eq_sq_add_sq_iff_map_complex`,
  `charpoly_fin3_complex_pair_iff_map_complex`,
  `exists_conj_diagonal_fin2_of_charpoly`, `exists_conj_rotScaleMat2_of_charpoly`,
  `exists_conj_diagonal_fin3_of_charpoly`, `exists_conj_rotScaleMat3_of_charpoly`.
- **Planar & 3D trajectory transformations (`Matrix`)**: `Matrix.rotScaleMat3_det`,
  `ode_trajectory_transform`, `exp_smul_diagonal_fin2`,
  `exists_conj_exp_diagonal_fin2_of_charpoly`, `exp_smul_rotScaleMat2_eq_mul`,
  `exists_conj_exp_rotScaleMat2_of_charpoly`, `curvesCongruentOn_ode_rotScaleMat2`,
  `mittagLefflerOne_smul_diagonal_fin2`, `mittagLefflerOne_smul_diagonal_fin2_pos`,
  `exists_conj_mittagLefflerOne_diagonal_fin2_of_charpoly`,
  `mittagLefflerOne_smul_rotScaleMat2_eq_mul_div`,
  `exists_polar_mittagLefflerOne_smul_rotScaleMat2`,
  `exists_conj_mittagLefflerOne_rotScaleMat2_of_charpoly`,
  `norm_mittagLefflerOne_one_imag_indep`, `exists_norm_mittagLefflerOne_imag_ne`,
  `exists_norm_mittagLefflerOne_pureImag_ne`, `curvesCongruentOn_fde_rotScaleMat2`,
  `curvesCongruentOn_fde_rotScaleMat2_of_volterra`, `exp_smul_diagonal_fin3`,
  `exists_conj_exp_diagonal_fin3_of_charpoly`, `exp_smul_rotScaleMat3_eq_mul`,
  `exists_conj_exp_rotScaleMat3_of_charpoly`, `curvesCongruentOn_ode_rotScaleMat3`,
  `mittagLefflerOne_smul_diagonal_fin3`, `mittagLefflerOne_smul_diagonal_fin3_pos`,
  `exists_conj_mittagLefflerOne_diagonal_fin3_of_charpoly`,
  `mittagLefflerOne_smul_rotScaleMat3_eq_mul_div`,
  `exists_polar_mittagLefflerOne_smul_rotScaleMat3`,
  `exists_conj_mittagLefflerOne_rotScaleMat3_of_charpoly`,
  `curvesCongruentOn_fde_rotScaleMat3`.
- **Semigroup failure & non-vacuity witnesses (`Matrix`)**: `exp_add_smul`,
  `linearODESol_flow_semigroup`, `exists_pos_linearFDESol_ne_shift`,
  `linearFDESol_flow_semigroup_failure`, `exists_mittagLefflerOne_add_rpow_ne_mul`,
  `exists_matrix_mittagLefflerOne_add_rpow_ne_mul`, `ex41Mat₁_charpoly`,
  `exists_conj_diagonal_ex41Mat₁`, `ex41Mat₂_charpoly`,
  `exists_conj_rotScaleMat2_ex41Mat₂`, `ex44Mat₁_charpoly`,
  `exists_conj_diagonal_ex44Mat₁`, `ex46Mat_charpoly`,
  `exists_conj_rotScaleMat3_ex46Mat`.

## Source correspondence

- `1.tex`:
  - `\label{Lem 3,4.1}`, eq. `(3.15)`, Comment (lines 207–284): `ode_trajectory_transform`,
    `exp_smul_diagonal_fin2`, `exists_conj_exp_diagonal_fin2_of_charpoly`,
    `exp_smul_rotScaleMat2_eq_mul`, `exists_conj_exp_rotScaleMat2_of_charpoly`,
    `curvesCongruentOn_ode_rotScaleMat2`.
  - `\label{Lem 3,4.2}`, eq. `(3.18)`, Comment (lines 311–385): `linearFDESol_linearFDESol`,
    `eq_mulVec_linearFDESol_of_caputoDeriv`, `mittagLefflerOne_smul_diagonal_fin2`,
    `mittagLefflerOne_smul_diagonal_fin2_pos`,
    `exists_conj_mittagLefflerOne_diagonal_fin2_of_charpoly`,
    `mittagLefflerOne_smul_rotScaleMat2_eq_mul_div`,
    `exists_polar_mittagLefflerOne_smul_rotScaleMat2`,
    `exists_conj_mittagLefflerOne_rotScaleMat2_of_charpoly`,
    `norm_mittagLefflerOne_one_imag_indep`, `exists_norm_mittagLefflerOne_imag_ne`,
    `exists_norm_mittagLefflerOne_pureImag_ne`, `curvesCongruentOn_fde_rotScaleMat2`,
    `curvesCongruentOn_fde_rotScaleMat2_of_volterra`.
  - `\label{Thm 3,4.1}`, eq. `(3.23)`, congruence (lines 433–499): `exp_smul_diagonal_fin3`,
    `exists_conj_exp_diagonal_fin3_of_charpoly`, `exp_smul_rotScaleMat3_eq_mul`,
    `exists_conj_exp_rotScaleMat3_of_charpoly`, `curvesCongruentOn_ode_rotScaleMat3`.
  - `\label{Thm 3,4.2}`, eq. `(3.26)`, congruence (lines 528–594):
    `mittagLefflerOne_smul_diagonal_fin3`, `mittagLefflerOne_smul_diagonal_fin3_pos`,
    `exists_conj_mittagLefflerOne_diagonal_fin3_of_charpoly`,
    `mittagLefflerOne_smul_rotScaleMat3_eq_mul_div`,
    `exists_polar_mittagLefflerOne_smul_rotScaleMat3`,
    `exists_conj_mittagLefflerOne_rotScaleMat3_of_charpoly`,
    `curvesCongruentOn_fde_rotScaleMat3`.
  - Section 4 Comments (lines 595–598) & Section 7 (lines 840–842): `exp_add_smul`,
    `linearODESol_flow_semigroup`, `exists_pos_linearFDESol_ne_shift`,
    `linearFDESol_flow_semigroup_failure`, `exists_mittagLefflerOne_add_rpow_ne_mul`,
    `exists_matrix_mittagLefflerOne_add_rpow_ne_mul`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Real Topology

/-! ### Section 1: Global Positivity of `Real.mittagLefflerOne` for $0 < \alpha < 1$ -/

namespace Papers.arxiv_1904_08715

open Real

private lemma linearFDESol_fin1_apply_zero {α : ℝ} (hα : 0 < α) (x t : ℝ) :
    linearFDESol α (Matrix.diagonal ![x]) ![1] t 0 =
      Real.mittagLefflerOne α (x * t ^ α) := by
  have hsmul : (t ^ α) • Matrix.diagonal ![x] = Matrix.diagonal ![x * t ^ α] := by
    ext i j; fin_cases i; fin_cases j; simp [smul_eq_mul, mul_comm]
  rw [linearFDESol_def, hsmul, mittagLefflerOne_diagonal hα]
  simp [Matrix.mulVec, dotProduct]

private lemma caputoDeriv_mittagLefflerOne_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (fun s ↦ Real.mittagLefflerOne α (x * s ^ α)) t =
      x * Real.mittagLefflerOne α (x * t ^ α) := by
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![x]
  let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  have hu : (fun s ↦ Real.mittagLefflerOne α (x * s ^ α)) =
      fun s ↦ e (linearFDESol α A₁ ![1] s) :=
    funext fun s ↦ (linearFDESol_fin1_apply_zero hα0 x s).symm
  have hcap := congrArg e (caputoDeriv_linearFDESol hα0 hα1 A₁ ![1] ht)
  have hrhs : e (A₁.mulVec (linearFDESol α A₁ ![1] t)) =
      x * Real.mittagLefflerOne α (x * t ^ α) := by
    change (A₁.mulVec (linearFDESol α A₁ ![1] t)) 0 = _
    simp [A₁, Matrix.mulVec, dotProduct, linearFDESol_fin1_apply_zero hα0 x t]
  rw [hrhs, MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def] at hcap
  rw [hu, MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def, ← hcap,
    ← e.integral_comp_comm]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hd : HasDerivAt (fun r ↦ e (linearFDESol α A₁ ![1] r))
      (e (deriv (linearFDESol α A₁ ![1]) s)) s :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_linearFDESol hα0 A₁ ![1] hs.1).differentiableAt.hasDerivAt
  rw [hd.deriv, e.map_smul]

private lemma integrableOn_caputoExtremumKernel {α x t₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht₀_pos : 0 < t₀) :
    let u := fun t ↦ Real.mittagLefflerOne α (x * t ^ α)
    ContinuousOn (fun s ↦ (t₀ - s) ^ (-α) * deriv u s) (Ioo 0 t₀) ∧
      IntegrableOn (fun s ↦ (t₀ - s) ^ (-α) * deriv u s) (Ioo 0 t₀) := by
  intro u
  have hdu : ∀ s > 0, HasDerivAt u (x * s ^ (α - 1) * Real.mittagLeffler α α (x * s ^ α)) s :=
    fun _ hs ↦ Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 x hs
  let hml : ℝ → ℝ := fun s ↦ x * Real.mittagLeffler α α (x * s ^ α)
  have hml_cont : ContinuousOn hml (Ici 0) :=
    continuousOn_const.mul ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le)))
  let g : ℝ → ℝ := fun s ↦ (t₀ - s) ^ (-α) * deriv u s
  have hg_cont : ContinuousOn g (Ioo 0 t₀) :=
    (ContinuousOn.mul (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Ioo 0 t₀) ↦ Or.inl (sub_ne_zero.mpr hs.2.ne'))
      ((ContinuousOn.rpow_const continuousOn_id fun _ (hs : _ ∈ Ioo 0 t₀) ↦ Or.inl hs.1.ne').mul
        (hml_cont.mono fun _ hs ↦ hs.1.le))).congr fun s hs ↦ by
      dsimp only [g, hml, Pi.mul_apply, Pi.sub_apply, id_eq]; rw [(hdu s hs.1).deriv]; ring
  refine ⟨hg_cont, ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hml_cont.mono fun _ (hs : _ ∈ Icc 0 t₀) ↦ hs.1)
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (t₀ - s) ^ (-α) * s ^ (α - 1)) volume 0 t₀ :=
    (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 0) (q := t₀)
      (by linarith : -1 < α - 1) (by linarith : -1 < -α)).congr fun s hs ↦ by
      rw [uIoc_of_le ht₀_pos.le] at hs
      rw [sub_zero, abs_of_pos hs.1, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub, mul_comm]
  refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀_pos.le).mp h1).const_mul M).mono'
    (hg_cont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [(hdu s hs.1).deriv, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
    show x * s ^ (α - 1) * Real.mittagLeffler α α (x * s ^ α) = hml s * s ^ (α - 1) by
      dsimp only [hml]; ring, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
  calc (t₀ - s) ^ (-α) * (|hml s| * s ^ (α - 1))
      = |hml s| * ((t₀ - s) ^ (-α) * s ^ (α - 1)) := by ring
    _ ≤ M * ((t₀ - s) ^ (-α) * s ^ (α - 1)) :=
        mul_le_mul_of_nonneg_right (hM s ⟨hs.1.le, hs.2.le⟩)
          (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.rpow_nonneg hs.1.le _))

/-- For $0 < \alpha < 1$, $E_\alpha(x) > 0$ for every $x \in \mathbb{R}$. -/
theorem mittagLefflerOne_pos_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    0 < Real.mittagLefflerOne α x := by
  rcases le_or_gt 0 x with hx | hx
  · exact Real.mittagLefflerOne_pos hα0 hx
  · by_contra hle; push Not at hle
    let u : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne α (x * t ^ α)
    have hu_cont : ContinuousOn u (Ici 0) := by
      rw [show u = fun t ↦ linearFDESol α (Matrix.diagonal ![x]) ![1] t 0 from
        funext fun t ↦ (linearFDESol_fin1_apply_zero hα0 x t).symm]
      exact (continuous_apply 0).comp_continuousOn (continuousOn_linearFDESol hα0 _ _)
    have hu0 : u 0 = 1 := by simp [u, Real.zero_rpow hα0.ne']
    let S : Set ℝ := Icc 0 1 ∩ u ⁻¹' Iic 0
    have hS_closed : IsClosed S :=
      (hu_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [u]⟩ hS_bdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
      have hn : u t₀ ≤ 0 := ht₀_mem.2; rw [← h0, hu0] at hn; linarith
    have hu_pos : ∀ s ∈ Ico 0 t₀, 0 < u s := fun s hs ↦ by
      by_contra hnp; push Not at hnp
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, hnp⟩) hs.2
    have hut₀ : u t₀ = 0 := le_antisymm ht₀_mem.2 <| ge_of_tendsto
      ((hu_cont.continuousAt (Ici_mem_nhds ht₀_pos)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ico_mem_nhdsLT ht₀_pos) fun s hs ↦ (hu_pos s hs).le)
    have hdu : ∀ s > 0, HasDerivAt u (x * s ^ (α - 1) * Real.mittagLeffler α α (x * s ^ α)) s :=
      fun _ hs ↦ Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 x hs
    let g : ℝ → ℝ := fun s ↦ (t₀ - s) ^ (-α) * deriv u s
    obtain ⟨hg_cont, hg_int⟩ := integrableOn_caputoExtremumKernel (x := x) hα0 hα1 ht₀_pos
    have hint_g_zero : ∫ s in Ioo 0 t₀, g s = 0 := by
      have hcap : MeasureTheory.caputoDeriv α 0 u t₀ = 0 := by
        rw [caputoDeriv_mittagLefflerOne_mul_rpow hα0 hα1 x ht₀_pos]
        change x * u t₀ = 0; rw [hut₀, mul_zero]
      rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def] at hcap
      have hpull : (∫ s in Ioo 0 t₀, ((t₀ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv u s) =
          (Real.Gamma (1 - α))⁻¹ * ∫ s in Ioo 0 t₀, g s := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        dsimp only [g]; rw [smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring]; ring
      rw [hpull, mul_eq_zero] at hcap
      exact hcap.resolve_left (inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne')
    let F : ℝ → ℝ := fun s ↦ (t₀ - s) ^ (-α) * u s
    have hineq : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ s in Ioo 0 t₀, (Ioc ε (t₀ - ε)).indicator g s) ≤
        ε ^ (-α) * u (t₀ - ε) - (t₀ - ε) ^ (-α) * u ε := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos ht₀_pos)] with ε hε
      have hle_ε : ε ≤ t₀ - ε := by linarith [hε.2]
      have hsub : Icc ε (t₀ - ε) ⊆ Ioo 0 t₀ := fun _ hs ↦
        ⟨hε.1.trans_le hs.1, by linarith [hs.2, hε.1]⟩
      let F' : ℝ → ℝ := fun s ↦ α * (t₀ - s) ^ (-α - 1) * u s + g s
      have hF_deriv : ∀ s ∈ uIcc ε (t₀ - ε), HasDerivAt F (F' s) s := fun s hs ↦ by
        rw [uIcc_of_le hle_ε] at hs
        have hk : HasDerivAt (fun r ↦ (t₀ - r) ^ (-α)) (α * (t₀ - s) ^ (-α - 1)) s :=
          ((Real.hasDerivAt_rpow_const (p := -α)
            (Or.inl (sub_pos.mpr (hsub hs).2).ne')).scomp s
            ((hasDerivAt_id s).const_sub t₀)).congr_deriv (by ring)
        exact hk.mul (hdu s (hsub hs).1).differentiableAt.hasDerivAt
      have hg_u : ContinuousOn g (uIcc ε (t₀ - ε)) := by
        rw [uIcc_of_le hle_ε]; exact hg_cont.mono hsub
      have hF'_u : ContinuousOn F' (uIcc ε (t₀ - ε)) := ContinuousOn.add (by
        rw [uIcc_of_le hle_ε]
        exact (continuousOn_const.mul (ContinuousOn.rpow_const
          (continuousOn_const.sub continuousOn_id) fun _ hs ↦
            Or.inl (sub_ne_zero.mpr (hsub hs).2.ne'))).mul
          (hu_cont.mono fun _ hs ↦ (hsub hs).1.le)) hg_u
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_u.intervalIntegrable
      have hmono : (∫ s in ε..(t₀ - ε), g s) ≤ ∫ s in ε..(t₀ - ε), F' s :=
        intervalIntegral.integral_mono_on hle_ε hg_u.intervalIntegrable
          hF'_u.intervalIntegrable fun s hs ↦ by
          dsimp only [F']
          have hu_nn := (hu_pos s ⟨(hsub hs).1.le, (hsub hs).2⟩).le
          have hr_pos := Real.rpow_pos_of_pos (sub_pos.mpr (hsub hs).2) (-α - 1)
          linarith [mul_nonneg (mul_nonneg hα0.le hr_pos.le) hu_nn]
      have hsub_ioc : Ioc ε (t₀ - ε) ⊆ Ioo 0 t₀ := fun _ hs ↦ hsub ⟨hs.1.le, hs.2⟩
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub_ioc,
        ← intervalIntegral.integral_of_le hle_ε]
      exact hmono.trans_eq (hftc.trans (by dsimp only [F]; rw [show t₀ - (t₀ - ε) = ε by ring]))
    have hLHS : Tendsto (fun ε : ℝ ↦ ∫ s in Ioo 0 t₀, (Ioc ε (t₀ - ε)).indicator g s)
        (𝓝[>] 0) (𝓝 0) := by
      have hdom : Tendsto (fun ε : ℝ ↦ ∫ s in Ioo 0 t₀, (Ioc ε (t₀ - ε)).indicator g s)
          (𝓝[>] 0) (𝓝 (∫ s in Ioo 0 t₀, g s)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖)
          (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
          (Eventually.of_forall fun _ ↦
            Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _) hg_int.norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (lt_min hs.1 (sub_pos.mpr hs.2))] with ε hε
        have hm : s ∈ Ioc ε (t₀ - ε) :=
          ⟨(lt_min_iff.mp hε.2).1, by linarith [(lt_min_iff.mp hε.2).2]⟩
        exact (indicator_of_mem hm g).symm
      rwa [hint_g_zero] at hdom
    have hRHS : Tendsto (fun ε : ℝ ↦ ε ^ (-α) * u (t₀ - ε) - (t₀ - ε) ^ (-α) * u ε)
        (𝓝[>] 0) (𝓝 (-(t₀ ^ (-α)))) := by
      have hterm1 : Tendsto (fun ε : ℝ ↦ ε ^ (-α) * u (t₀ - ε)) (𝓝[>] 0) (𝓝 0) := by
        have hout : HasDerivAt u (x * t₀ ^ (α - 1) * Real.mittagLeffler α α (x * t₀ ^ α))
            (t₀ - 0) := by simpa only [sub_zero] using hdu t₀ ht₀_pos
        have hd_sub : HasDerivAt (fun ε : ℝ ↦ u (t₀ - ε))
            (-(x * t₀ ^ (α - 1) * Real.mittagLeffler α α (x * t₀ ^ α))) 0 :=
          (hout.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub t₀)).congr_deriv (by simp)
        have hslope : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (u (t₀ - ε) - u t₀)) (𝓝[>] 0)
            (𝓝 (-(x * t₀ ^ (α - 1) * Real.mittagLeffler α α (x * t₀ ^ α)))) := by
          simpa [sub_zero, smul_eq_mul] using hd_sub.tendsto_slope_zero_right
        have hrpow : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α)) (𝓝[>] 0) (𝓝 0) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by linarith)
        refine (by simpa using hrpow.mul hslope :
          Tendsto (fun ε : ℝ ↦ ε ^ (1 - α) * (ε⁻¹ * (u (t₀ - ε) - u t₀))) (𝓝[>] 0) (𝓝 0)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [hut₀, sub_zero, ← mul_assoc,
          show ε ^ (1 - α) * ε⁻¹ = ε ^ (-α) by
            rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε]; congr 1; ring]
      have hterm2 : Tendsto (fun ε : ℝ ↦ (t₀ - ε) ^ (-α) * u ε) (𝓝[>] 0) (𝓝 (t₀ ^ (-α))) := by
        have hsub : Tendsto (fun ε : ℝ ↦ t₀ - ε) (𝓝[>] 0) (𝓝 t₀) :=
          (Continuous.tendsto' (by fun_prop) 0 t₀ (sub_zero t₀)).mono_left nhdsWithin_le_nhds
        have hc2 : Tendsto u (𝓝[>] 0) (𝓝 1) := by
          rw [← hu0]; exact (hu_cont 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
        simpa using (hsub.rpow_const (Or.inl ht₀_pos.ne')).mul hc2
      simpa using hterm1.sub hterm2
    linarith [le_of_tendsto_of_tendsto hLHS hRHS hineq, Real.rpow_pos_of_pos ht₀_pos (-α)]

/-- For $0 < \alpha < 1$, $E_\alpha(x) \neq 0$ for every $x \in \mathbb{R}$. -/
theorem mittagLefflerOne_ne_zero_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    Real.mittagLefflerOne α x ≠ 0 := (mittagLefflerOne_pos_of_lt_one hα0 hα1 x).ne'

/-! ### Section 2: Real Canonical-Form Similarity for $2 \times 2$ and $3 \times 3$ Matrices -/

open Matrix

section RealCanonicalSimilarity

private lemma isUnit_aeval_of_isCoprime_of_aeval_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p q : Polynomial ℝ} (hcop : IsCoprime p q)
    (hp : Polynomial.aeval A p = 0) : IsUnit (Polynomial.aeval A q) := by
  rcases hcop with ⟨u, v, huv⟩
  have h1 : Polynomial.aeval A v * Polynomial.aeval A q = 1 := by
    simpa only [map_add, map_mul, map_one, hp, mul_zero, zero_add] using
      congrArg (Polynomial.aeval A) huv
  have huv' : u * p + q * v = 1 := by rwa [mul_comm q v]
  have h2 : Polynomial.aeval A q * Polynomial.aeval A v = 1 := by
    simpa only [map_add, map_mul, map_one, hp, mul_zero, zero_add] using
      congrArg (Polynomial.aeval A) huv'
  exact ⟨⟨Polynomial.aeval A q, Polynomial.aeval A v, h2, h1⟩, rfl⟩

private lemma aeval_ne_zero_of_isCoprime_sub_C {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p : Polynomial ℝ} {lam : ℝ}
    (hcop : IsCoprime p (Polynomial.X - Polynomial.C lam)) (heval : A.charpoly.eval lam = 0) :
    Polynomial.aeval A p ≠ 0 := fun hp ↦ by
  have hu := isUnit_aeval_of_isCoprime_of_aeval_eq_zero hcop hp
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hu
  have heq : Matrix.scalar n lam - A = -(A - lam • (1 : Matrix n n ℝ)) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> ring
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (heq ▸ hu.neg)
  rw [← Matrix.eval_charpoly, heval] at hdet; exact not_isUnit_zero hdet

private lemma exists_col_ne_zero_of_ne_zero {n : Type*} {M : Matrix n n ℝ} (hM : M ≠ 0) :
    ∃ j : n, (fun i ↦ M i j) ≠ 0 := by
  by_contra hall; push Not at hall; exact hM (Matrix.ext fun i j ↦ congrFun (hall j) i)

private lemma mul_mulVec_col {n : Type*} [Fintype n] (B M : Matrix n n ℝ) (j : n) :
    B.mulVec (fun i ↦ M i j) = fun i ↦ (B * M) i j := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

private lemma eq_conj_of_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A P C : Matrix n n ℝ} (hP : IsUnit P) (hAP : A * P = P * C) : A = P * C * P⁻¹ := by
  rw [← hAP, Matrix.mul_assoc, Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP),
    Matrix.mul_one]

private lemma map_sq_add_sq_complex (a b : ℝ) :
    ((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)).map (algebraMap ℝ ℂ) =
      (Polynomial.X - Polynomial.C ((a : ℂ) + b * Complex.I)) *
        (Polynomial.X - Polynomial.C ((a : ℂ) - b * Complex.I)) := by
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  change (Polynomial.X - Polynomial.C (a : ℂ)) ^ 2 + Polynomial.C (((b ^ 2 : ℝ) : ℂ)) = _
  have hb : Polynomial.C (((b ^ 2 : ℝ) : ℂ)) = -(Polynomial.C ((b : ℂ) * Complex.I)) ^ 2 := by
    rw [← map_pow, mul_pow, Complex.I_sq, mul_neg_one, map_neg, neg_neg]; push_cast; rfl
  rw [hb]; simp only [map_add, map_sub]; ring

private lemma rotScale_pair_of_sq_add_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {a b : ℝ} (hb : b ≠ 0) {v₁ v₂ : n → ℝ} (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ = (-b⁻¹) • (A - a • 1).mulVec v₁)
    (hQ : ((A - a • 1) ^ 2 + (b ^ 2) • 1).mulVec v₁ = 0) :
    A.mulVec v₁ = a • v₁ - b • v₂ ∧ A.mulVec v₂ = b • v₁ + a • v₂ ∧
      ∀ c₀ c₁ : ℝ, c₀ • v₁ + c₁ • v₂ = 0 → c₀ = 0 ∧ c₁ = 0 := by
  subst hv₂
  let B : Matrix n n ℝ := A - a • 1; let u : n → ℝ := B.mulVec v₁; let w₂ : n → ℝ := (-b⁻¹) • u
  change A.mulVec v₁ = a • v₁ - b • w₂ ∧ A.mulVec w₂ = b • v₁ + a • w₂ ∧
    ∀ c₀ c₁ : ℝ, c₀ • v₁ + c₁ • w₂ = 0 → c₀ = 0 ∧ c₁ = 0
  have hBsq : (B ^ 2).mulVec v₁ = -(b ^ 2) • v₁ := by
    have h0 : (B ^ 2).mulVec v₁ + (b ^ 2) • v₁ = 0 := by
      simpa only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hQ
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
  have hBv₁ : B.mulVec v₁ = (-b) • w₂ := by
    dsimp only [w₂, u]
    rw [smul_smul, show (-b) * (-b⁻¹) = b * b⁻¹ by ring, mul_inv_cancel₀ hb, one_smul]
  have hBv₂ : B.mulVec w₂ = b • v₁ := by
    have hBu : B.mulVec u = -(b ^ 2) • v₁ := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec v₁ B B, ← sq B, hBsq]
    dsimp only [w₂]; rw [Matrix.mulVec_smul, hBu, smul_smul]; congr 1; field_simp [hb]
  have hAv₁ : A.mulVec v₁ = a • v₁ - b • w₂ := by
    have hsub : A.mulVec v₁ - a • v₁ = -(b • w₂) := by
      simpa [B, neg_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hBv₁
    rw [eq_add_of_sub_eq hsub, neg_add_eq_sub]
  have hAv₂ : A.mulVec w₂ = b • v₁ + a • w₂ := eq_add_of_sub_eq
    (by simpa [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hBv₂)
  refine ⟨hAv₁, hAv₂, fun c₀ c₁ hcomb ↦ ?_⟩
  have hcomb2 : c₁ • v₁ - c₀ • w₂ = 0 := by
    have h := congrArg B.mulVec hcomb
    rw [Matrix.mulVec_add, Matrix.mulVec_smul B c₀ v₁, Matrix.mulVec_smul B c₁ w₂, hBv₁, hBv₂,
      Matrix.mulVec_zero] at h
    ext i; have hi := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    have hmul : b * (c₁ * v₁ i - c₀ * w₂ i) = 0 := by linear_combination hi
    exact (mul_eq_zero.mp hmul).resolve_left hb
  have hsq : (c₀ ^ 2 + c₁ ^ 2) • v₁ = 0 := by
    calc (c₀ ^ 2 + c₁ ^ 2) • v₁
        = c₀ • (c₀ • v₁ + c₁ • w₂) + c₁ • (c₁ • v₁ - c₀ • w₂) := by ext i; simp; ring
      _ = 0 := by rw [hcomb, hcomb2, smul_zero, smul_zero, add_zero]
  have hsq0 : c₀ ^ 2 + c₁ ^ 2 = 0 := (smul_eq_zero.mp hsq).resolve_right hv₁
  exact ⟨by nlinarith [sq_nonneg c₀, sq_nonneg c₁], by nlinarith [sq_nonneg c₀, sq_nonneg c₁]⟩

/-- Equivalence between $\chi_A(X) = (X - a)^2 + b^2$ and complex conjugate roots $a \pm i b$. -/
theorem charpoly_eq_sq_add_sq_iff_map_complex (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    A.charpoly = (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2) ↔
      (A.map Complex.ofReal).charpoly = (Polynomial.X - Polynomial.C ((a : ℂ) + b * Complex.I)) *
        (Polynomial.X - Polynomial.C ((a : ℂ) - b * Complex.I)) := by
  change A.charpoly = _ ↔ (A.map (algebraMap ℝ ℂ)).charpoly = _
  rw [Matrix.charpoly_map, ← map_sq_add_sq_complex]
  exact (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective).eq_iff.symm

/-- Equivalence between $\chi_A(X) = ((X - a)^2 + b^2)(X - \lambda)$ and roots $a \pm i b, \lambda$
over $\mathbb{C}$. -/
theorem charpoly_fin3_complex_pair_iff_map_complex (A : Matrix (Fin 3) (Fin 3) ℝ) (a b lam : ℝ) :
    A.charpoly = ((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)) *
        (Polynomial.X - Polynomial.C lam) ↔
      (A.map Complex.ofReal).charpoly = (Polynomial.X - Polynomial.C ((a : ℂ) + b * Complex.I)) *
        (Polynomial.X - Polynomial.C ((a : ℂ) - b * Complex.I)) *
        (Polynomial.X - Polynomial.C (lam : ℂ)) := by
  change A.charpoly = _ ↔ (A.map (algebraMap ℝ ℂ)).charpoly = _
  have hrhs : (((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)) *
      (Polynomial.X - Polynomial.C lam)).map (algebraMap ℝ ℂ) =
      (Polynomial.X - Polynomial.C ((a : ℂ) + b * Complex.I)) *
        (Polynomial.X - Polynomial.C ((a : ℂ) - b * Complex.I)) *
        (Polynomial.X - Polynomial.C (lam : ℂ)) := by
    rw [Polynomial.map_mul, map_sq_add_sq_complex, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]; rfl
  rw [Matrix.charpoly_map, ← hrhs]
  exact (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective).eq_iff.symm

/-- Every $2 \times 2$ real matrix with distinct real eigenvalues $\lambda_1 \neq \lambda_2$ is
similar over $\mathbb{R}$ to $\mathrm{diag}(\lambda_1, \lambda_2)$. -/
theorem exists_conj_diagonal_fin2_of_charpoly {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ}
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂))
    (hne : lam₁ ≠ lam₂) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧ A = P * Matrix.diagonal ![lam₁, lam₂] * P⁻¹ := by
  have hcop : IsCoprime (Polynomial.X - Polynomial.C lam₂) (Polynomial.X - Polynomial.C lam₁) :=
    ⟨Polynomial.C (lam₁ - lam₂)⁻¹, -Polynomial.C (lam₁ - lam₂)⁻¹, by
      calc Polynomial.C (lam₁ - lam₂)⁻¹ * (Polynomial.X - Polynomial.C lam₂) +
            -Polynomial.C (lam₁ - lam₂)⁻¹ * (Polynomial.X - Polynomial.C lam₁)
          = Polynomial.C ((lam₁ - lam₂)⁻¹ * (lam₁ - lam₂)) := by simp only [map_mul, map_sub]; ring
        _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one]⟩
  have hM₁_ne : A - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := fun h0 ↦
    aeval_ne_zero_of_isCoprime_sub_C hcop (by rw [hchar]; simp)
      (by simpa [Algebra.algebraMap_eq_smul_one] using h0)
  have hM₂_ne : A - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := fun h0 ↦
    aeval_ne_zero_of_isCoprime_sub_C hcop.symm (by rw [hchar]; simp)
      (by simpa [Algebra.algebraMap_eq_smul_one] using h0)
  obtain ⟨j₁, hv₁⟩ := exists_col_ne_zero_of_ne_zero hM₁_ne
  obtain ⟨j₂, hv₂⟩ := exists_col_ne_zero_of_ne_zero hM₂_ne
  let v₁ : Fin 2 → ℝ := fun i ↦ (A - lam₂ • 1) i j₁
  let v₂ : Fin 2 → ℝ := fun i ↦ (A - lam₁ • 1) i j₂
  have hAv₁ : A.mulVec v₁ = lam₁ • v₁ := by
    have hp : (A - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (A - lam₂ • 1) = 0 := by
      have ha := Matrix.aeval_self_charpoly A; rw [hchar, map_mul] at ha
      simpa [Algebra.algebraMap_eq_smul_one] using ha
    have h0 : (A - lam₁ • 1).mulVec v₁ = 0 := by rw [mul_mulVec_col, hp]; rfl
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  have hAv₂ : A.mulVec v₂ = lam₂ • v₂ := by
    have hp : (A - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (A - lam₁ • 1) = 0 := by
      have ha := Matrix.aeval_self_charpoly A; rw [hchar, mul_comm, map_mul] at ha
      simpa [Algebra.algebraMap_eq_smul_one] using ha
    have h0 : (A - lam₂ • 1).mulVec v₂ = 0 := by rw [mul_mulVec_col, hp]; rfl
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then v₁ i else v₂ i
  have hPU : IsUnit P := Matrix.mulVec_injective_iff_isUnit.mp <| by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]; intro c hc
    have hcomb : c 0 • v₁ + c 1 • v₂ = 0 := funext fun i ↦ by
      simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc i
    have hAcomb : lam₁ • (c 0 • v₁) + lam₂ • (c 1 • v₂) = 0 := by
      have h := congrArg A.mulVec hcomb
      rwa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAv₁, hAv₂, smul_comm (c 0),
        smul_comm (c 1), Matrix.mulVec_zero] at h
    have hc0_smul : ((lam₁ - lam₂) * c 0) • v₁ = 0 := by
      calc ((lam₁ - lam₂) * c 0) • v₁
          = (lam₁ • (c 0 • v₁) + lam₂ • (c 1 • v₂)) - lam₂ • (c 0 • v₁ + c 1 • v₂) := by
            ext i; simp; ring
        _ = 0 := by rw [hAcomb, hcomb, smul_zero, sub_zero]
    have hc0 : c 0 = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp hc0_smul).resolve_right hv₁)).resolve_left
        (sub_ne_zero.mpr hne)
    rw [hc0, zero_smul, zero_add, smul_eq_zero] at hcomb
    have hc1 : c 1 = 0 := hcomb.resolve_right hv₂; ext j; fin_cases j <;> assumption
  refine ⟨P, hPU, eq_conj_of_mul_eq hPU ?_⟩
  ext i j; fin_cases j
  · change (A.mulVec v₁) i = _; rw [hAv₁]; simp [P, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · change (A.mulVec v₂) i = _; rw [hAv₂]; simp [P, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Every $2 \times 2$ real matrix with characteristic polynomial $(X - a)^2 + b^2$ ($b \neq 0$) is
similar over $\mathbb{R}$ to `rotScaleMat2 a b`. -/
theorem exists_conj_rotScaleMat2_of_charpoly {A : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2))
    (hb : b ≠ 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧ A = P * rotScaleMat2 a b * P⁻¹ := by
  have hQ0 : (A - a • 1) ^ 2 + (b ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    have ha := Matrix.aeval_self_charpoly A; rw [hchar, map_add, map_pow, map_sub] at ha
    simpa [Algebra.algebraMap_eq_smul_one, smul_pow] using ha
  let v₁ : Fin 2 → ℝ := ![1, 0]; let v₂ : Fin 2 → ℝ := (-b⁻¹) • (A - a • 1).mulVec v₁
  obtain ⟨hAv₁, hAv₂, hlin⟩ := rotScale_pair_of_sq_add_sq hb (v₂ := v₂)
    (fun h : v₁ = 0 ↦ one_ne_zero (congrFun h 0)) rfl (by rw [hQ0, Matrix.zero_mulVec])
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.transpose ![v₁, v₂]
  have hp0 : ∀ i, P i 0 = v₁ i := fun _ ↦ rfl
  have hp1 : ∀ i, P i 1 = v₂ i := fun _ ↦ rfl
  have hPU : IsUnit P := Matrix.mulVec_injective_iff_isUnit.mp <| by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]; intro c hc; change P.mulVec c = 0 at hc
    obtain ⟨hc0, hc1⟩ := hlin (c 0) (c 1) (funext fun i ↦ by
      have hi := congrFun hc i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp0, hp1, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linarith)
    ext j; fin_cases j <;> assumption
  refine ⟨P, hPU, eq_conj_of_mul_eq hPU ?_⟩; ext i j; fin_cases j
  · change (A.mulVec v₁) i = (P * rotScaleMat2 a b) i 0; rw [hAv₁, Matrix.mul_apply,
      Fin.sum_univ_two, hp0, hp1, rotScaleMat2_zero_zero, rotScaleMat2_one_zero]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · change (A.mulVec v₂) i = (P * rotScaleMat2 a b) i 1; rw [hAv₂, Matrix.mul_apply,
      Fin.sum_univ_two, hp0, hp1, rotScaleMat2_zero_one, rotScaleMat2_one_one]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Every $3 \times 3$ real matrix with pairwise distinct real eigenvalues
$\lambda_1, \lambda_2, \lambda_3$ is similar over $\mathbb{R}$ to
$\mathrm{diag}(\lambda_1, \lambda_2, \lambda_3)$. -/
theorem exists_conj_diagonal_fin3_of_charpoly {A : Matrix (Fin 3) (Fin 3) ℝ} {lam₁ lam₂ lam₃ : ℝ}
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂) *
      (Polynomial.X - Polynomial.C lam₃))
    (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ,
      IsUnit P ∧ A = P * Matrix.diagonal ![lam₁, lam₂, lam₃] * P⁻¹ := by
  have hquad_ne : ∀ r s t : ℝ, r ≠ s → r ≠ t → A.charpoly.eval r = 0 →
      (A - s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (A - t • 1) ≠ 0 := fun r s t hrs hrt hev ↦ by
    let p : Polynomial ℝ := (Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C t)
    let c : ℝ := ((r - s) * (r - t))⁻¹
    have hc : (r - s) * (r - t) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hrt)
    have hcop : IsCoprime p (Polynomial.X - Polynomial.C r) :=
      ⟨Polynomial.C c, -Polynomial.C c * (Polynomial.X + Polynomial.C (r - s - t)), by
        calc Polynomial.C c * p + -Polynomial.C c * (Polynomial.X + Polynomial.C (r - s - t)) *
              (Polynomial.X - Polynomial.C r)
            = Polynomial.C (c * ((r - s) * (r - t))) := by
              dsimp only [p]; simp only [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hc, map_one]⟩
    simpa [p, Algebra.algebraMap_eq_smul_one] using aeval_ne_zero_of_isCoprime_sub_C hcop hev
  let M₁ : Matrix (Fin 3) (Fin 3) ℝ := (A - lam₂ • 1) * (A - lam₃ • 1)
  let M₂ : Matrix (Fin 3) (Fin 3) ℝ := (A - lam₁ • 1) * (A - lam₃ • 1)
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ := (A - lam₁ • 1) * (A - lam₂ • 1)
  obtain ⟨j₁, hv₁⟩ := exists_col_ne_zero_of_ne_zero
    (hquad_ne lam₁ lam₂ lam₃ h₁₂ h₁₃ (by rw [hchar]; simp))
  obtain ⟨j₂, hv₂⟩ := exists_col_ne_zero_of_ne_zero
    (hquad_ne lam₂ lam₁ lam₃ h₁₂.symm h₂₃ (by rw [hchar]; simp))
  obtain ⟨j₃, hv₃⟩ := exists_col_ne_zero_of_ne_zero
    (hquad_ne lam₃ lam₁ lam₂ h₁₃.symm h₂₃.symm (by rw [hchar]; simp))
  let v₁ : Fin 3 → ℝ := fun i ↦ M₁ i j₁
  let v₂ : Fin 3 → ℝ := fun i ↦ M₂ i j₂
  let v₃ : Fin 3 → ℝ := fun i ↦ M₃ i j₃
  have heig : ∀ {r s t : ℝ} (j : Fin 3), A.charpoly = (Polynomial.X - Polynomial.C r) *
      ((Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C t)) →
      A.mulVec (fun i ↦ ((A - s • 1) * (A - t • 1)) i j) =
        r • fun i ↦ ((A - s • 1) * (A - t • 1)) i j := fun {r s t} j hp ↦ by
    have ha := Matrix.aeval_self_charpoly A; rw [hp, map_mul, map_mul] at ha
    have hm : (A - r • 1) * ((A - s • 1) * (A - t • 1)) = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using ha
    have h0 : (A - r • 1).mulVec (fun i ↦ ((A - s • 1) * (A - t • 1)) i j) = 0 := by
      rw [mul_mulVec_col, hm]; rfl
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  have hAv₁ : A.mulVec v₁ = lam₁ • v₁ := heig j₁ (by rw [hchar]; ring)
  have hAv₂ : A.mulVec v₂ = lam₂ • v₂ := heig j₂ (by rw [hchar]; ring)
  have hAv₃ : A.mulVec v₃ = lam₃ • v₃ := heig j₃ (by rw [hchar]; ring)
  have hq : ∀ {v : Fin 3 → ℝ} {r s t : ℝ}, A.mulVec v = r • v →
      ((A - s • 1) * (A - t • 1)).mulVec v = ((r - s) * (r - t)) • v := fun {v r s t} hv ↦ by
    have ht : (A - t • 1).mulVec v = (r - t) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_smul]
    rw [← Matrix.mulVec_mulVec v, ht, Matrix.mulVec_smul,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, ← sub_smul, smul_smul, mul_comm]
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then v₁ i else if j = 1 then v₂ i else v₃ i
  have hPU : IsUnit P := Matrix.mulVec_injective_iff_isUnit.mp <| by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]; intro c hc
    have hcomb : c 0 • v₁ + c 1 • v₂ + c 2 • v₃ = 0 := funext fun i ↦ by
      simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm, add_assoc] using
        congrFun hc i
    have hc0 : c 0 = 0 := by
      have h := congrArg M₁.mulVec hcomb
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hq hAv₁, hq hAv₂, hq hAv₃, Matrix.mulVec_zero] at h
      simp only [sub_self, zero_mul, mul_zero, zero_smul, smul_zero, add_zero] at h
      rw [smul_smul, smul_eq_zero] at h
      exact (mul_eq_zero.mp (h.resolve_right hv₁)).resolve_right
        (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₁₃))
    have hc1 : c 1 = 0 := by
      have h := congrArg M₂.mulVec hcomb
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hq hAv₁, hq hAv₂, hq hAv₃, Matrix.mulVec_zero] at h
      simp only [sub_self, zero_mul, mul_zero, zero_smul, smul_zero, zero_add, add_zero] at h
      rw [smul_smul, smul_eq_zero] at h
      exact (mul_eq_zero.mp (h.resolve_right hv₂)).resolve_right
        (mul_ne_zero (sub_ne_zero.mpr h₁₂.symm) (sub_ne_zero.mpr h₂₃))
    rw [hc0, hc1, zero_smul, zero_smul, add_zero, zero_add, smul_eq_zero] at hcomb
    have hc2 : c 2 = 0 := hcomb.resolve_right hv₃; ext j; fin_cases j <;> assumption
  refine ⟨P, hPU, eq_conj_of_mul_eq hPU ?_⟩; ext i j; fin_cases j
  · change (A.mulVec v₁) i = _; rw [hAv₁]; simp [P, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
  · change (A.mulVec v₂) i = _; rw [hAv₂]; simp [P, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
  · change (A.mulVec v₃) i = _; rw [hAv₃]; simp [P, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- Every $3 \times 3$ real matrix with characteristic polynomial
$((X - a)^2 + b^2)(X - \lambda)$ ($b \neq 0$) is similar over $\mathbb{R}$ to
`rotScaleMat3 a b lam`. -/
theorem exists_conj_rotScaleMat3_of_charpoly {A : Matrix (Fin 3) (Fin 3) ℝ} {a b lam : ℝ}
    (hchar : A.charpoly = ((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)) *
      (Polynomial.X - Polynomial.C lam))
    (hb : b ≠ 0) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, IsUnit P ∧ A = P * rotScaleMat3 a b lam * P⁻¹ := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := A - a • 1
  let Q : Matrix (Fin 3) (Fin 3) ℝ := B ^ 2 + (b ^ 2) • 1
  let L : Matrix (Fin 3) (Fin 3) ℝ := A - lam • 1
  have hpos : 0 < (lam - a) ^ 2 + b ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have hQL : Q * L = 0 := by
    have ha := Matrix.aeval_self_charpoly A
    rw [hchar, map_mul, map_add, map_pow, map_sub, map_sub] at ha
    simpa [Q, B, L, Algebra.algebraMap_eq_smul_one, smul_pow] using ha
  have hLQ : L * Q = 0 := by
    have ha := Matrix.aeval_self_charpoly A
    rw [hchar, mul_comm, map_mul, map_add, map_pow, map_sub, map_sub] at ha
    simpa [Q, B, L, Algebra.algebraMap_eq_smul_one, smul_pow] using ha
  have hQ_ne : Q ≠ 0 := by
    let p₁ : Polynomial ℝ := (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)
    let c : ℝ := ((lam - a) ^ 2 + b ^ 2)⁻¹
    have hcop : IsCoprime p₁ (Polynomial.X - Polynomial.C lam) :=
      ⟨Polynomial.C c, -Polynomial.C c * (Polynomial.X + Polynomial.C (lam - 2 * a)), by
        calc Polynomial.C c * p₁ + -Polynomial.C c * (Polynomial.X + Polynomial.C (lam - 2 * a)) *
              (Polynomial.X - Polynomial.C lam)
            = Polynomial.C (c * ((lam - a) ^ 2 + b ^ 2)) := by
              dsimp only [p₁]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hpos.ne', map_one]⟩
    intro hQ0; exact aeval_ne_zero_of_isCoprime_sub_C hcop (by rw [hchar]; simp)
      (by simpa [p₁, Q, B, Algebra.algebraMap_eq_smul_one, smul_pow] using hQ0)
  have hL_ne : L ≠ 0 := fun hL0 ↦ by
    have hA_eq : A = Matrix.diagonal (fun _ : Fin 3 ↦ lam) := by
      rw [sub_eq_zero.mp hL0]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hcd : A.charpoly = (Polynomial.X - Polynomial.C lam) ^ 3 := by
      rw [hA_eq, Matrix.charpoly_diagonal]; simp [Finset.prod_const]
    have he1 := congrArg (Polynomial.eval (lam + 1)) (hchar.symm.trans hcd)
    have he2 := congrArg (Polynomial.eval (lam - 1)) (hchar.symm.trans hcd)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at he1 he2; nlinarith [sq_pos_of_ne_zero hb]
  obtain ⟨j₁, hv₁⟩ := exists_col_ne_zero_of_ne_zero hL_ne
  obtain ⟨j₃, hv₃⟩ := exists_col_ne_zero_of_ne_zero hQ_ne
  let v₁ : Fin 3 → ℝ := fun i ↦ L i j₁; let u₁ : Fin 3 → ℝ := B.mulVec v₁
  let v₂ : Fin 3 → ℝ := (-b⁻¹) • u₁; let v₃ : Fin 3 → ℝ := fun i ↦ Q i j₃
  have hQv₁ : Q.mulVec v₁ = 0 := by rw [mul_mulVec_col, hQL]; rfl
  obtain ⟨hAv₁, hAv₂, hlin12⟩ := rotScale_pair_of_sq_add_sq hb (v₂ := v₂) hv₁ rfl hQv₁
  have hQv₂ : Q.mulVec v₂ = 0 := by
    have hcomm : Q * B = B * Q := by dsimp only [Q]; noncomm_ring
    have hQu₁ : Q.mulVec u₁ = 0 := by
      dsimp only [u₁]; rw [Matrix.mulVec_mulVec v₁ Q B, hcomm, ← Matrix.mulVec_mulVec v₁ B Q,
        hQv₁, Matrix.mulVec_zero]
    dsimp only [v₂]; rw [Matrix.mulVec_smul, hQu₁, smul_zero]
  have hAv₃ : A.mulVec v₃ = lam • v₃ := by
    have h0 : L.mulVec v₃ = 0 := by rw [mul_mulVec_col, hLQ]; rfl
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  have hQv₃ : Q.mulVec v₃ = ((lam - a) ^ 2 + b ^ 2) • v₃ := by
    have hB₃ : B.mulVec v₃ = (lam - a) • v₃ := by
      dsimp only [B]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv₃, sub_smul]
    dsimp only [Q]; rw [Matrix.add_mulVec, sq B, ← Matrix.mulVec_mulVec v₃ B B, hB₃,
      Matrix.mulVec_smul, hB₃, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul,
      ← sq (lam - a)]
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.transpose ![v₁, v₂, v₃]
  have hp0 : ∀ i, P i 0 = v₁ i := fun _ ↦ rfl
  have hp1 : ∀ i, P i 1 = v₂ i := fun _ ↦ rfl
  have hp2 : ∀ i, P i 2 = v₃ i := fun _ ↦ rfl
  have hPU : IsUnit P := Matrix.mulVec_injective_iff_isUnit.mp <| by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]; intro c hc; change P.mulVec c = 0 at hc
    have hcomb : c 0 • v₁ + c 1 • v₂ + c 2 • v₃ = 0 := funext fun i ↦ by
      have hi := congrFun hc i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hp0, hp1, hp2, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linarith
    have hc2 : c 2 = 0 := by
      have h := congrArg Q.mulVec hcomb
      change Q.mulVec (c 0 • v₁ + c 1 • v₂ + c 2 • v₃) = Q.mulVec 0 at h
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul Q (c 0) v₁,
        Matrix.mulVec_smul Q (c 1) v₂, Matrix.mulVec_smul Q (c 2) v₃, hQv₁, hQv₂, hQv₃,
        Matrix.mulVec_zero, smul_zero, smul_zero, add_zero, zero_add, smul_smul, smul_eq_zero] at h
      exact (mul_eq_zero.mp (h.resolve_right hv₃)).resolve_right hpos.ne'
    obtain ⟨hc0, hc1⟩ := hlin12 (c 0) (c 1) (by simpa [hc2] using hcomb)
    ext j; fin_cases j <;> assumption
  refine ⟨P, hPU, eq_conj_of_mul_eq hPU ?_⟩; ext i j; fin_cases j
  · change (A.mulVec v₁) i = (P * rotScaleMat3 a b lam) i 0; rw [hAv₁, Matrix.mul_apply,
      Fin.sum_univ_three, hp0, hp1, hp2, rotScaleMat3_zero_zero, rotScaleMat3_one_zero,
      rotScaleMat3_two_zero]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · change (A.mulVec v₂) i = (P * rotScaleMat3 a b lam) i 1; rw [hAv₂, Matrix.mul_apply,
      Fin.sum_univ_three, hp0, hp1, hp2, rotScaleMat3_zero_one, rotScaleMat3_one_one,
      rotScaleMat3_two_one]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · change (A.mulVec v₃) i = (P * rotScaleMat3 a b lam) i 2; rw [hAv₃, Matrix.mul_apply,
      Fin.sum_univ_three, hp0, hp1, hp2, rotScaleMat3_zero_two, rotScaleMat3_one_two,
      rotScaleMat3_two_two]; simp only [Pi.smul_apply, smul_eq_mul]; ring

end RealCanonicalSimilarity

/-! ### Section 3: Planar and 3D Classical and Fractional Trajectory Transformations -/

section TrajectoryTransformations

private lemma exp_smul_conj_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {P A D : Matrix n n ℝ} (hP : IsUnit P) (hA : A = P * D * P⁻¹) (s : ℝ) :
    NormedSpace.exp (s • A) = P * NormedSpace.exp (s • D) * P⁻¹ := by
  rw [← mittagLefflerOne_one, hA, ← Matrix.smul_mul, ← Matrix.mul_smul,
    mittagLefflerOne_conj 1 P (s • D) hP, mittagLefflerOne_one]

private lemma mittagLefflerOne_smul_conj_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {P A D : Matrix n n ℝ} (hP : IsUnit P) (hA : A = P * D * P⁻¹) (α s : ℝ) :
    mittagLefflerOne α (s • A) = P * mittagLefflerOne α (s • D) * P⁻¹ := by
  rw [hA, ← Matrix.smul_mul, ← Matrix.mul_smul, mittagLefflerOne_conj α P (s • D) hP]

private lemma diagonal_fin2_eq_rotScaleMat2 (r : ℝ) :
    Matrix.diagonal ![r, r] = rotScaleMat2 r 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diagonal_fin3_eq_rotScaleMat3 (r d : ℝ) :
    Matrix.diagonal ![r, r, d] = rotScaleMat3 r 0 d := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma isUnit_diagonal_fin2 {d₀ d₁ : ℝ} (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    IsUnit (Matrix.diagonal ![d₀, d₁]) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero h₀ h₁)

private lemma isUnit_diagonal_fin3 {d₀ d₁ d₂ : ℝ} (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) :
    IsUnit (Matrix.diagonal ![d₀, d₁, d₂]) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_three]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero h₀ h₁) h₂)

private lemma sq_div_norm_add_sq_div_norm {w : ℂ} (hw : w ≠ 0) :
    (w.re / ‖w‖) ^ 2 + (w.im / ‖w‖) ^ 2 = 1 := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hsum : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by linarith [Complex.sq_norm_sub_sq_re w]
  rw [div_pow, div_pow, ← add_div, hsum, div_self (pow_ne_zero 2 hnorm)]

private lemma curvesCongruentOn_inv_mul_orthogonal {k : ℕ} {U V : Matrix (Fin k) (Fin k) ℝ}
    (hU : IsUnit U) (hV : V ∈ orthogonalGroup (Fin k) ℝ) (I : Set ℝ)
    (X Y : ℝ → (Fin k → ℝ)) (hY : ∀ t ∈ I, Y t = (U * V).mulVec (X t)) :
    CurvesCongruentOn I
      (fun t ↦ WithLp.toLp 2 (X t)) (fun t ↦ WithLp.toLp 2 (U⁻¹.mulVec (Y t))) := by
  have hUV : U⁻¹ * (U * V) = V := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).mp hU),
      Matrix.one_mul]
  obtain ⟨F, hF, hFX⟩ :=
    (curvesCongruentOn_iff I (fun t ↦ WithLp.toLp 2 (X t))
      (fun t ↦ WithLp.toLp 2 (V.mulVec (X t)))).mp
      (curvesCongruentOn_comp_orthogonal I (fun t ↦ WithLp.toLp 2 (X t)) hV)
  rw [curvesCongruentOn_iff]
  exact ⟨F, hF, fun t ht ↦ by rw [hY t ht, Matrix.mulVec_mulVec (X t) U⁻¹ (U * V), hUV, hFX t ht]⟩

/-- Determinant of `rotScaleMat3 a b lam` is $(a^2 + b^2)\,\lambda$. -/
@[simp] theorem rotScaleMat3_det (a b lam : ℝ) :
    (rotScaleMat3 a b lam).det = (a ^ 2 + b ^ 2) * lam := by
  rw [Matrix.det_fin_three]; simp only [Fin.isValue, rotScaleMat3_zero_zero, rotScaleMat3_zero_one,
    rotScaleMat3_zero_two, rotScaleMat3_one_zero, rotScaleMat3_one_one, rotScaleMat3_one_two,
    rotScaleMat3_two_zero, rotScaleMat3_two_one, rotScaleMat3_two_two]; ring

/-- Classical linear ODE trajectory transformation $Y(t) = \exp(t_1 A) X(t)$ on $\mathbb{R}$. -/
theorem ode_trajectory_transform {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (x₀ : n → ℝ) (t₁ : ℝ) {Y : ℝ → (n → ℝ)} (hY : ∀ t, HasDerivAt Y (A.mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol A x₀ t₁) (t : ℝ) :
    Y t = (NormedSpace.exp (t₁ • A)).mulVec (linearODESol A x₀ t) := by
  rw [linearODESol_unique A (linearODESol A x₀ t₁) hY0 hY t, linearODESol_linearODESol,
    add_comm, ← linearODESol_linearODESol, linearODESol_def]

/-- Canonical $2 \times 2$ diagonal scaling matrix exponential with strictly positive entries. -/
theorem exp_smul_diagonal_fin2 (lam₁ lam₂ t₁ : ℝ) :
    NormedSpace.exp (t₁ • Matrix.diagonal ![lam₁, lam₂]) =
        Matrix.diagonal ![Real.exp (lam₁ * t₁), Real.exp (lam₂ * t₁)] ∧
      0 < Real.exp (lam₁ * t₁) ∧ 0 < Real.exp (lam₂ * t₁) := by
  refine ⟨?_, Real.exp_pos _, Real.exp_pos _⟩
  have hsmul : t₁ • Matrix.diagonal ![lam₁, lam₂] = Matrix.diagonal ![lam₁ * t₁, lam₂ * t₁] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul, mul_comm]
  rw [← mittagLefflerOne_one, hsmul, mittagLefflerOne_diagonal zero_lt_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Real similarity of $\exp(t_1 A)$ to $\mathrm{diag}(e^{\lambda_1 t_1}, e^{\lambda_2 t_1})$. -/
theorem exists_conj_exp_diagonal_fin2_of_charpoly {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ}
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂))
    (hne : lam₁ ≠ lam₂) (t₁ : ℝ) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧ NormedSpace.exp (t₁ • A) =
      P * Matrix.diagonal ![Real.exp (lam₁ * t₁), Real.exp (lam₂ * t₁)] * P⁻¹ := by
  obtain ⟨P, hP, hA⟩ := exists_conj_diagonal_fin2_of_charpoly hchar hne
  exact ⟨P, hP, (exp_smul_conj_of_isUnit hP hA t₁).trans (by rw [(exp_smul_diagonal_fin2 _ _ _).1])⟩

/-- Canonical $2 \times 2$ scaling-rotation factorization of
$\exp(t_1\,\mathrm{rotScaleMat2}(a, b))$. -/
theorem exp_smul_rotScaleMat2_eq_mul (a b t₁ : ℝ) :
    NormedSpace.exp (t₁ • rotScaleMat2 a b) =
        Matrix.diagonal ![Real.exp (a * t₁), Real.exp (a * t₁)] *
          rotScaleMat2 (Real.cos (b * t₁)) (Real.sin (b * t₁)) ∧
      rotScaleMat2 (Real.cos (b * t₁)) (Real.sin (b * t₁)) ∈ orthogonalGroup (Fin 2) ℝ ∧
      (rotScaleMat2 (Real.cos (b * t₁)) (Real.sin (b * t₁))).det = 1 := by
  have htrig : Real.cos (b * t₁) ^ 2 + Real.sin (b * t₁) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  refine ⟨?_, rotScaleMat2_mem_orthogonalGroup htrig, by rw [rotScaleMat2_det, htrig]⟩
  rw [smul_rotScaleMat2, mul_comm t₁ a, mul_comm t₁ b, exp_rotScaleMat2,
    diagonal_fin2_eq_rotScaleMat2, rotScaleMat2_mul]; simp

/-- Real similarity of $\exp(t_1 A)$ to scaling-rotation form for eigenvalues $a \pm i b$. -/
theorem exists_conj_exp_rotScaleMat2_of_charpoly {A : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2))
    (hb : b ≠ 0) (t₁ : ℝ) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧ NormedSpace.exp (t₁ • A) =
      P * (Matrix.diagonal ![Real.exp (a * t₁), Real.exp (a * t₁)] *
        rotScaleMat2 (Real.cos (b * t₁)) (Real.sin (b * t₁))) * P⁻¹ := by
  obtain ⟨P, hP, hA⟩ := exists_conj_rotScaleMat2_of_charpoly hchar hb
  exact ⟨P, hP, (exp_smul_conj_of_isUnit hP hA t₁).trans
    (by rw [(exp_smul_rotScaleMat2_eq_mul _ _ _).1])⟩

/-- Planar ODE congruence of $X$ and $U^{-1} Y$ on $\mathbb{R}$ for `rotScaleMat2 a b`. -/
theorem curvesCongruentOn_ode_rotScaleMat2 (a b : ℝ) (x₀ : Fin 2 → ℝ) (t₁ : ℝ)
    {Y : ℝ → (Fin 2 → ℝ)} (hY : ∀ t, HasDerivAt Y ((rotScaleMat2 a b).mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol (rotScaleMat2 a b) x₀ t₁) :
    let U := Matrix.diagonal ![Real.exp (a * t₁), Real.exp (a * t₁)]
    IsUnit U ∧ CurvesCongruentOn Set.univ
      (fun t ↦ WithLp.toLp 2 (linearODESol (rotScaleMat2 a b) x₀ t))
      (fun t ↦ WithLp.toLp 2 (U⁻¹.mulVec (Y t))) := by
  intro U; have hU : IsUnit U := isUnit_diagonal_fin2 (Real.exp_pos _).ne' (Real.exp_pos _).ne'
  obtain ⟨hfac, hV, _⟩ := exp_smul_rotScaleMat2_eq_mul a b t₁
  refine ⟨hU, curvesCongruentOn_inv_mul_orthogonal hU hV Set.univ _ _ fun t _ ↦ ?_⟩
  rw [ode_trajectory_transform (rotScaleMat2 a b) x₀ t₁ hY hY0 t, hfac]

/-- Canonical $2 \times 2$ diagonal fractional transition matrix for $\alpha > 0$. -/
theorem mittagLefflerOne_smul_diagonal_fin2 {α : ℝ} (hα : 0 < α) (lam₁ lam₂ t₁ : ℝ) :
    mittagLefflerOne α ((t₁ ^ α) • Matrix.diagonal ![lam₁, lam₂]) = Matrix.diagonal
      ![Real.mittagLefflerOne α (lam₁ * t₁ ^ α), Real.mittagLefflerOne α (lam₂ * t₁ ^ α)] := by
  have hsmul : (t₁ ^ α) • Matrix.diagonal ![lam₁, lam₂] =
      Matrix.diagonal ![lam₁ * t₁ ^ α, lam₂ * t₁ ^ α] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul, mul_comm]
  rw [hsmul, mittagLefflerOne_diagonal hα]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Strict positivity of $2 \times 2$ diagonal fractional scaling factors for $0 < \alpha < 1$. -/
theorem mittagLefflerOne_smul_diagonal_fin2_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam₁ lam₂ t₁ : ℝ) :
    0 < Real.mittagLefflerOne α (lam₁ * t₁ ^ α) ∧ 0 < Real.mittagLefflerOne α (lam₂ * t₁ ^ α) :=
  ⟨mittagLefflerOne_pos_of_lt_one hα0 hα1 _, mittagLefflerOne_pos_of_lt_one hα0 hα1 _⟩

/-- Real similarity of $E_\alpha(t_1^\alpha A)$ to diagonal form for $\lambda_1 \neq \lambda_2$. -/
theorem exists_conj_mittagLefflerOne_diagonal_fin2_of_charpoly {α : ℝ} (hα : 0 < α)
    {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ}
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂))
    (hne : lam₁ ≠ lam₂) (t₁ : ℝ) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧ mittagLefflerOne α ((t₁ ^ α) • A) =
      P * Matrix.diagonal ![Real.mittagLefflerOne α (lam₁ * t₁ ^ α),
        Real.mittagLefflerOne α (lam₂ * t₁ ^ α)] * P⁻¹ := by
  obtain ⟨P, hP, hA⟩ := exists_conj_diagonal_fin2_of_charpoly hchar hne
  exact ⟨P, hP, (mittagLefflerOne_smul_conj_of_isUnit hP hA α (t₁ ^ α)).trans
    (by rw [mittagLefflerOne_smul_diagonal_fin2 hα])⟩

/-- Explicit normalized scaling-rotation factorization of
$E_\alpha(t_1^\alpha\,\mathrm{rotScaleMat2}(a, b))$. -/
theorem mittagLefflerOne_smul_rotScaleMat2_eq_mul_div {α : ℝ} (hα : 0 < α) (a b t₁ : ℝ)
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0) :
    let w := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    mittagLefflerOne α ((t₁ ^ α) • rotScaleMat2 a b) =
        Matrix.diagonal ![‖w‖, ‖w‖] * rotScaleMat2 (w.re / ‖w‖) (w.im / ‖w‖) ∧
      rotScaleMat2 (w.re / ‖w‖) (w.im / ‖w‖) ∈ orthogonalGroup (Fin 2) ℝ ∧
      (rotScaleMat2 (w.re / ‖w‖) (w.im / ‖w‖)).det = 1 := by
  intro w; have hunit := sq_div_norm_add_sq_div_norm hw; have hnorm := norm_ne_zero_iff.mpr hw
  refine ⟨?_, rotScaleMat2_mem_orthogonalGroup hunit, by rw [rotScaleMat2_det, hunit]⟩
  have hz : (((t₁ ^ α * a : ℝ) : ℂ) + ((t₁ ^ α * b : ℝ) : ℂ) * Complex.I) =
      (a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ) := by push_cast; ring
  rw [smul_rotScaleMat2, mittagLefflerOne_rotScaleMat2 hα, hz, diagonal_fin2_eq_rotScaleMat2,
    rotScaleMat2_mul, zero_mul, zero_mul, sub_zero, add_zero,
    mul_div_cancel₀ _ hnorm, mul_div_cancel₀ _ hnorm]

/-- Unconditional polar decomposition of $E_\alpha(t_1^\alpha\,\mathrm{rotScaleMat2}(a, b))$ into
$\mathrm{diag}(\lVert w\rVert, \lVert w\rVert)\,V$ with $V \in SO(2)$. -/
theorem exists_polar_mittagLefflerOne_smul_rotScaleMat2 {α : ℝ} (hα : 0 < α) (a b t₁ : ℝ) :
    let w := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    ∃ V : Matrix (Fin 2) (Fin 2) ℝ, V ∈ orthogonalGroup (Fin 2) ℝ ∧ V.det = 1 ∧
      mittagLefflerOne α ((t₁ ^ α) • rotScaleMat2 a b) = Matrix.diagonal ![‖w‖, ‖w‖] * V := by
  let w : ℂ := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
  by_cases hw : w = 0
  · refine ⟨rotScaleMat2 1 0, rotScaleMat2_mem_orthogonalGroup (by norm_num),
      by rw [rotScaleMat2_det]; norm_num, ?_⟩
    have hz : (((t₁ ^ α * a : ℝ) : ℂ) + ((t₁ ^ α * b : ℝ) : ℂ) * Complex.I) =
        (a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ) := by push_cast; ring
    rw [smul_rotScaleMat2, mittagLefflerOne_rotScaleMat2 hα, hz]
    change rotScaleMat2 w.re w.im = Matrix.diagonal ![‖w‖, ‖w‖] * rotScaleMat2 1 0
    rw [hw]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · obtain ⟨hfac, hV, hdet⟩ := mittagLefflerOne_smul_rotScaleMat2_eq_mul_div hα a b t₁ hw
    exact ⟨rotScaleMat2 (w.re / ‖w‖) (w.im / ‖w‖), hV, hdet, hfac⟩

/-- Real similarity of $E_\alpha(t_1^\alpha A)$ to $\mathrm{diag}(\lVert w\rVert, \lVert w\rVert)
V$ ($V \in SO(2)$) for complex-conjugate eigenvalues $a \pm i b$ ($b \neq 0$). -/
theorem exists_conj_mittagLefflerOne_rotScaleMat2_of_charpoly {α : ℝ} (hα : 0 < α)
    {A : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2))
    (hb : b ≠ 0) (t₁ : ℝ) :
    let w := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    ∃ P V : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧ V ∈ orthogonalGroup (Fin 2) ℝ ∧ V.det = 1 ∧
      mittagLefflerOne α ((t₁ ^ α) • A) = P * (Matrix.diagonal ![‖w‖, ‖w‖] * V) * P⁻¹ := by
  obtain ⟨P, hP, hA⟩ := exists_conj_rotScaleMat2_of_charpoly hchar hb
  obtain ⟨V, hV, hdet, hfac⟩ := exists_polar_mittagLefflerOne_smul_rotScaleMat2 hα a b t₁
  exact ⟨P, V, hP, hV, hdet, (mittagLefflerOne_smul_conj_of_isUnit hP hA α (t₁ ^ α)).trans
    (by rw [hfac])⟩

/-- At $\alpha = 1$, $\lVert E_1((a + i b) t_1)\rVert = e^{a t_1}$ is independent of $b$. -/
theorem norm_mittagLefflerOne_one_imag_indep (a b t₁ : ℝ) :
    ‖Complex.mittagLefflerOne 1 ((a + b * Complex.I) * ((t₁ ^ (1 : ℝ) : ℝ) : ℂ))‖ =
      Real.exp (a * t₁) := by
  have hz : (a + b * Complex.I) * ((t₁ ^ (1 : ℝ) : ℝ) : ℂ) =
      ((a * t₁ : ℝ) : ℂ) + ((b * t₁ : ℝ) : ℂ) * Complex.I := by rw [Real.rpow_one]; push_cast; ring
  rw [hz, Complex.mittagLefflerOne_one, Complex.norm_exp]; simp

/-- For every $0 < \alpha < 1$, $a \in \mathbb{R}$, and $t_1 > 0$, there exists $b \neq 0$ such
that $\lVert E_\alpha((a + i b) t_1^\alpha)\rVert \neq \lVert E_\alpha(a t_1^\alpha)\rVert$. -/
theorem exists_norm_mittagLefflerOne_imag_ne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ)
    {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ b : ℝ, b ≠ 0 ∧ ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ ≠
      ‖Complex.mittagLefflerOne α ((a + (0 : ℝ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ := by
  let y₀ : ℝ := Real.mittagLefflerOne α (a * t₁ ^ α)
  have hy₀_pos : 0 < y₀ := mittagLefflerOne_pos_of_lt_one hα0 hα1 _
  have hy₀_eq : ‖Complex.mittagLefflerOne α ((a + (0 : ℝ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ =
      y₀ := by
    rw [show (a + (0 : ℝ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ) = ((a * t₁ ^ α : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_mittagLefflerOne, Complex.norm_real,
      Real.norm_of_nonneg hy₀_pos.le]
  let r : ℝ := (π * α / 2 + min (π / 2) (π * α)) / 2
  have hmin : π * α / 2 < min (π / 2) (π * α) :=
    lt_min (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hm1 := min_le_left (π / 2) (π * α); have hm2 := min_le_right (π / 2) (π * α)
  have hr₁ : π * α / 2 < r := by dsimp only [r]; linarith
  have hr_pi2 : r < π / 2 := by dsimp only [r]; linarith
  have hr₂ : r < min π (π * α) := lt_min (by linarith [Real.pi_pos]) (by dsimp only [r]; linarith)
  have hr_pos : 0 < r := lt_trans (by positivity) hr₁
  have hcos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_pi2⟩
  obtain ⟨C, _, hbd⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm hα0 1 hr₁ hr₂
  have ht₁α : 0 < t₁ ^ α := Real.rpow_pos_of_pos ht₁ α
  let b : ℝ := max (|a| / Real.cos r + 1) ((C / y₀) / t₁ ^ α + 1)
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let w : ℂ := (a : ℂ) + (b : ℂ) * Complex.I; let z : ℂ := w * ((t₁ ^ α : ℝ) : ℂ)
  have hb_le : b ≤ ‖w‖ := by
    have h := Complex.abs_im_le_norm w; rwa [show w.im = b by simp [w], abs_of_pos hb_pos] at h
  have hw_pos : 0 < ‖w‖ := hb_pos.trans_le hb_le
  have harg : r ≤ |Complex.arg z| := by
    have hz_arg : Complex.arg z = Complex.arg w := by
      dsimp only [z]; rw [mul_comm]; exact Complex.arg_real_mul w ht₁α
    rw [hz_arg]
    have hcw : Real.cos |Complex.arg w| < Real.cos r := by
      rw [Real.cos_abs, Complex.cos_arg (norm_pos_iff.mp hw_pos), show w.re = a by simp [w],
        div_lt_iff₀ hw_pos]
      have hm := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hb_le) hcos.le
      rw [add_mul, div_mul_cancel₀ _ hcos.ne', one_mul] at hm; linarith [le_abs_self a]
    by_contra hlt; push Not at hlt
    linarith [Real.strictAntiOn_cos ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩
      ⟨hr_pos.le, by linarith [Real.pi_pos]⟩ hlt]
  have hml_le : ‖Complex.mittagLefflerOne α z‖ ≤ C / (1 + ‖z‖) := by
    rw [Complex.mittagLefflerOne_def]; exact hbd z harg
  have hzn : b * t₁ ^ α ≤ ‖z‖ := by
    dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₁α.le]
    exact mul_le_mul_of_nonneg_right hb_le ht₁α.le
  have hCy : C / y₀ < 1 + ‖z‖ := by
    have hm := mul_le_mul_of_nonneg_right
      (le_max_right (|a| / Real.cos r + 1) ((C / y₀) / t₁ ^ α + 1)) ht₁α.le
    rw [add_mul, div_mul_cancel₀ _ ht₁α.ne', one_mul] at hm; linarith
  have hlt_y₀ : C / (1 + ‖z‖) < y₀ := by
    rw [div_lt_iff₀ (by linarith [norm_nonneg z])]
    have hm := mul_lt_mul_of_pos_right hCy hy₀_pos
    rw [div_mul_cancel₀ _ hy₀_pos.ne'] at hm; linarith
  exact ⟨b, hb_pos.ne', by rw [hy₀_eq]; exact (hml_le.trans_lt hlt_y₀).ne⟩

/-- Pure-imaginary specialization ($a = 0$) of `exists_norm_mittagLefflerOne_imag_ne`. -/
theorem exists_norm_mittagLefflerOne_pureImag_ne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ b : ℝ, b ≠ 0 ∧ ‖Complex.mittagLefflerOne α (((0 : ℂ) + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ ≠
      ‖Complex.mittagLefflerOne α (((0 : ℂ) + (0 : ℝ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ := by
  simpa using exists_norm_mittagLefflerOne_imag_ne hα0 hα1 0 ht₁

/-- Planar Caputo congruence on $\mathbb{R}$ when $w = E_\alpha((a + i b) t_1^\alpha) \neq 0$. -/
theorem curvesCongruentOn_fde_rotScaleMat2 {α : ℝ} (hα : 0 < α) (a b : ℝ) (x₀ : Fin 2 → ℝ)
    (t₁ : ℝ) (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0) :
    let w := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    let U := Matrix.diagonal ![‖w‖, ‖w‖]
    IsUnit U ∧ CurvesCongruentOn Set.univ
      (fun t ↦ WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b) x₀ t))
      (fun t ↦ WithLp.toLp 2 (U⁻¹.mulVec (linearFDESol α (rotScaleMat2 a b)
        (linearFDESol α (rotScaleMat2 a b) x₀ t₁) t))) := by
  intro w U; have hU := isUnit_diagonal_fin2 (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hw)
  obtain ⟨hfac, hV, _⟩ := mittagLefflerOne_smul_rotScaleMat2_eq_mul_div hα a b t₁ hw
  refine ⟨hU, curvesCongruentOn_inv_mul_orthogonal hU hV Set.univ _ _ fun t _ ↦ ?_⟩
  rw [linearFDESol_linearFDESol, hfac]

/-- Volterra uniqueness-backed planar Caputo congruence on $[0, \infty)$ when $w \neq 0$. -/
theorem curvesCongruentOn_fde_rotScaleMat2_of_volterra {α : ℝ} (hα : 0 < α) (a b : ℝ)
    (x₀ : Fin 2 → ℝ) (t₁ : ℝ)
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    {Y : ℝ → (Fin 2 → ℝ)} (hY_cont : ContinuousOn Y (Ici 0))
    (hY_vol : ∀ t ≥ 0, Y t = linearFDESol α (rotScaleMat2 a b) x₀ t₁ +
      MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ (rotScaleMat2 a b).mulVec (Y s)) t) :
    let w := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    let U := Matrix.diagonal ![‖w‖, ‖w‖]
    CurvesCongruentOn (Ici 0)
      (fun t ↦ WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b) x₀ t))
      (fun t ↦ WithLp.toLp 2 (U⁻¹.mulVec (Y t))) := by
  intro w U; have hU := isUnit_diagonal_fin2 (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hw)
  obtain ⟨hfac, hV, _⟩ := mittagLefflerOne_smul_rotScaleMat2_eq_mul_div hα a b t₁ hw
  refine curvesCongruentOn_inv_mul_orthogonal hU hV (Ici 0) _ _ fun t ht ↦ ?_
  rw [eq_mulVec_linearFDESol_of_volterra_Ici hα (rotScaleMat2 a b) x₀ t₁ hY_cont hY_vol ht, hfac]

/-- Canonical $3 \times 3$ diagonal scaling matrix exponential with strictly positive entries. -/
theorem exp_smul_diagonal_fin3 (lam₁ lam₂ lam₃ t₁ : ℝ) :
    NormedSpace.exp (t₁ • Matrix.diagonal ![lam₁, lam₂, lam₃]) =
        Matrix.diagonal ![Real.exp (lam₁ * t₁), Real.exp (lam₂ * t₁), Real.exp (lam₃ * t₁)] ∧
      0 < Real.exp (lam₁ * t₁) ∧ 0 < Real.exp (lam₂ * t₁) ∧ 0 < Real.exp (lam₃ * t₁) := by
  refine ⟨?_, Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩
  have hsmul : t₁ • Matrix.diagonal ![lam₁, lam₂, lam₃] =
      Matrix.diagonal ![lam₁ * t₁, lam₂ * t₁, lam₃ * t₁] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul, mul_comm]
  rw [← mittagLefflerOne_one, hsmul, mittagLefflerOne_diagonal zero_lt_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Real similarity of $\exp(t_1 A)$ to $3 \times 3$ diagonal form for distinct real eigenvalues. -/
theorem exists_conj_exp_diagonal_fin3_of_charpoly {A : Matrix (Fin 3) (Fin 3) ℝ}
    {lam₁ lam₂ lam₃ : ℝ} (hchar : A.charpoly = (Polynomial.X - Polynomial.C lam₁) *
      (Polynomial.X - Polynomial.C lam₂) * (Polynomial.X - Polynomial.C lam₃))
    (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) (t₁ : ℝ) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, IsUnit P ∧ NormedSpace.exp (t₁ • A) =
      P * Matrix.diagonal ![Real.exp (lam₁ * t₁), Real.exp (lam₂ * t₁), Real.exp (lam₃ * t₁)] *
        P⁻¹ := by
  obtain ⟨P, hP, hA⟩ := exists_conj_diagonal_fin3_of_charpoly hchar h₁₂ h₁₃ h₂₃
  exact ⟨P, hP, (exp_smul_conj_of_isUnit hP hA t₁).trans
    (by rw [(exp_smul_diagonal_fin3 _ _ _ _).1])⟩

/-- Canonical $3 \times 3$ scaling-rotation factorization of
$\exp(t_1\,\mathrm{rotScaleMat3}(a, b, \lambda))$ into $U$ and $V \in SO(3)$. -/
theorem exp_smul_rotScaleMat3_eq_mul (a b lam t₁ : ℝ) :
    NormedSpace.exp (t₁ • rotScaleMat3 a b lam) =
        Matrix.diagonal ![Real.exp (a * t₁), Real.exp (a * t₁), Real.exp (lam * t₁)] *
          rotScaleMat3 (Real.cos (b * t₁)) (Real.sin (b * t₁)) 1 ∧
      rotScaleMat3 (Real.cos (b * t₁)) (Real.sin (b * t₁)) 1 ∈ orthogonalGroup (Fin 3) ℝ ∧
      (rotScaleMat3 (Real.cos (b * t₁)) (Real.sin (b * t₁)) 1).det = 1 := by
  have htrig : Real.cos (b * t₁) ^ 2 + Real.sin (b * t₁) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  refine ⟨?_, rotScaleMat3_mem_orthogonalGroup htrig, by rw [rotScaleMat3_det, htrig, one_mul]⟩
  rw [smul_rotScaleMat3, mul_comm t₁ a, mul_comm t₁ b, mul_comm t₁ lam, exp_rotScaleMat3,
    diagonal_fin3_eq_rotScaleMat3, rotScaleMat3_mul]; simp

/-- Real similarity of $\exp(t_1 A)$ to $3 \times 3$ scaling-rotation form for eigenvalues
$a \pm i b, \lambda$ ($b \neq 0$). -/
theorem exists_conj_exp_rotScaleMat3_of_charpoly {A : Matrix (Fin 3) (Fin 3) ℝ} {a b lam : ℝ}
    (hchar : A.charpoly = ((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)) *
      (Polynomial.X - Polynomial.C lam)) (hb : b ≠ 0) (t₁ : ℝ) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, IsUnit P ∧ NormedSpace.exp (t₁ • A) =
      P * (Matrix.diagonal ![Real.exp (a * t₁), Real.exp (a * t₁), Real.exp (lam * t₁)] *
        rotScaleMat3 (Real.cos (b * t₁)) (Real.sin (b * t₁)) 1) * P⁻¹ := by
  obtain ⟨P, hP, hA⟩ := exists_conj_rotScaleMat3_of_charpoly hchar hb
  exact ⟨P, hP, (exp_smul_conj_of_isUnit hP hA t₁).trans
    (by rw [(exp_smul_rotScaleMat3_eq_mul a b lam t₁).1])⟩

/-- 3D ODE congruence of $X$ and $U^{-1} Y$ on $\mathbb{R}$ for `rotScaleMat3 a b lam`. -/
theorem curvesCongruentOn_ode_rotScaleMat3 (a b lam : ℝ) (x₀ : Fin 3 → ℝ) (t₁ : ℝ)
    {Y : ℝ → (Fin 3 → ℝ)} (hY : ∀ t, HasDerivAt Y ((rotScaleMat3 a b lam).mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol (rotScaleMat3 a b lam) x₀ t₁) :
    let U := Matrix.diagonal ![Real.exp (a * t₁), Real.exp (a * t₁), Real.exp (lam * t₁)]
    IsUnit U ∧ CurvesCongruentOn Set.univ
      (fun t ↦ WithLp.toLp 2 (linearODESol (rotScaleMat3 a b lam) x₀ t))
      (fun t ↦ WithLp.toLp 2 (U⁻¹.mulVec (Y t))) := by
  intro U
  have hU : IsUnit U :=
    isUnit_diagonal_fin3 (Real.exp_pos _).ne' (Real.exp_pos _).ne' (Real.exp_pos _).ne'
  obtain ⟨hfac, hV, _⟩ := exp_smul_rotScaleMat3_eq_mul a b lam t₁
  refine ⟨hU, curvesCongruentOn_inv_mul_orthogonal hU hV Set.univ _ _ fun t _ ↦ ?_⟩
  rw [ode_trajectory_transform (rotScaleMat3 a b lam) x₀ t₁ hY hY0 t, hfac]

/-- Canonical $3 \times 3$ diagonal fractional transition matrix for $\alpha > 0$. -/
theorem mittagLefflerOne_smul_diagonal_fin3 {α : ℝ} (hα : 0 < α) (lam₁ lam₂ lam₃ t₁ : ℝ) :
    mittagLefflerOne α ((t₁ ^ α) • Matrix.diagonal ![lam₁, lam₂, lam₃]) =
      Matrix.diagonal ![Real.mittagLefflerOne α (lam₁ * t₁ ^ α),
        Real.mittagLefflerOne α (lam₂ * t₁ ^ α), Real.mittagLefflerOne α (lam₃ * t₁ ^ α)] := by
  have hsmul : (t₁ ^ α) • Matrix.diagonal ![lam₁, lam₂, lam₃] =
      Matrix.diagonal ![lam₁ * t₁ ^ α, lam₂ * t₁ ^ α, lam₃ * t₁ ^ α] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul, mul_comm]
  rw [hsmul, mittagLefflerOne_diagonal hα]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Strict positivity of $3 \times 3$ diagonal fractional scaling factors for $0 < \alpha < 1$. -/
theorem mittagLefflerOne_smul_diagonal_fin3_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam₁ lam₂ lam₃ t₁ : ℝ) :
    0 < Real.mittagLefflerOne α (lam₁ * t₁ ^ α) ∧ 0 < Real.mittagLefflerOne α (lam₂ * t₁ ^ α) ∧
      0 < Real.mittagLefflerOne α (lam₃ * t₁ ^ α) :=
  ⟨mittagLefflerOne_pos_of_lt_one hα0 hα1 _, mittagLefflerOne_pos_of_lt_one hα0 hα1 _,
    mittagLefflerOne_pos_of_lt_one hα0 hα1 _⟩

/-- Real similarity of $E_\alpha(t_1^\alpha A)$ to $3 \times 3$ diagonal form for distinct real
eigenvalues. -/
theorem exists_conj_mittagLefflerOne_diagonal_fin3_of_charpoly {α : ℝ} (hα : 0 < α)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {lam₁ lam₂ lam₃ : ℝ}
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂) *
      (Polynomial.X - Polynomial.C lam₃))
    (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) (t₁ : ℝ) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, IsUnit P ∧ mittagLefflerOne α ((t₁ ^ α) • A) =
      P * Matrix.diagonal ![Real.mittagLefflerOne α (lam₁ * t₁ ^ α),
        Real.mittagLefflerOne α (lam₂ * t₁ ^ α), Real.mittagLefflerOne α (lam₃ * t₁ ^ α)] *
        P⁻¹ := by
  obtain ⟨P, hP, hA⟩ := exists_conj_diagonal_fin3_of_charpoly hchar h₁₂ h₁₃ h₂₃
  exact ⟨P, hP, (mittagLefflerOne_smul_conj_of_isUnit hP hA α (t₁ ^ α)).trans
    (by rw [mittagLefflerOne_smul_diagonal_fin3 hα])⟩

/-- Explicit normalized scaling-rotation factorization of
$E_\alpha(t_1^\alpha\,\mathrm{rotScaleMat3}(a, b, \lambda))$ when $w \neq 0$. -/
theorem mittagLefflerOne_smul_rotScaleMat3_eq_mul_div {α : ℝ} (hα : 0 < α) (a b lam t₁ : ℝ)
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0) :
    let w := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    mittagLefflerOne α ((t₁ ^ α) • rotScaleMat3 a b lam) =
        Matrix.diagonal ![‖w‖, ‖w‖, Real.mittagLefflerOne α (lam * t₁ ^ α)] *
          rotScaleMat3 (w.re / ‖w‖) (w.im / ‖w‖) 1 ∧
      rotScaleMat3 (w.re / ‖w‖) (w.im / ‖w‖) 1 ∈ orthogonalGroup (Fin 3) ℝ ∧
      (rotScaleMat3 (w.re / ‖w‖) (w.im / ‖w‖) 1).det = 1 ∧
      Real.cos (rotationAngle α a b t₁) = w.re / ‖w‖ := by
  intro w; have hunit := sq_div_norm_add_sq_div_norm hw; have hnorm := norm_ne_zero_iff.mpr hw
  refine ⟨?_, rotScaleMat3_mem_orthogonalGroup hunit,
    by rw [rotScaleMat3_det, hunit, one_mul], cos_rotationAngle hw⟩
  have hz : (((t₁ ^ α * a : ℝ) : ℂ) + ((t₁ ^ α * b : ℝ) : ℂ) * Complex.I) =
      (a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ) := by push_cast; ring
  rw [smul_rotScaleMat3, mittagLefflerOne_rotScaleMat3 hα, hz, mul_comm (t₁ ^ α) lam,
    diagonal_fin3_eq_rotScaleMat3, rotScaleMat3_mul, zero_mul, zero_mul, sub_zero, add_zero,
    mul_one, mul_div_cancel₀ _ hnorm, mul_div_cancel₀ _ hnorm]

/-- Unconditional polar decomposition of
$E_\alpha(t_1^\alpha\,\mathrm{rotScaleMat3}(a, b, \lambda))$ into
$\mathrm{diag}(\lVert w\rVert, \lVert w\rVert, E_\alpha(\lambda t_1^\alpha))\,V$ ($V \in SO(3)$). -/
theorem exists_polar_mittagLefflerOne_smul_rotScaleMat3 {α : ℝ} (hα : 0 < α) (a b lam t₁ : ℝ) :
    let w := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    ∃ V : Matrix (Fin 3) (Fin 3) ℝ, V ∈ orthogonalGroup (Fin 3) ℝ ∧ V.det = 1 ∧
      mittagLefflerOne α ((t₁ ^ α) • rotScaleMat3 a b lam) =
        Matrix.diagonal ![‖w‖, ‖w‖, Real.mittagLefflerOne α (lam * t₁ ^ α)] * V := by
  let w : ℂ := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
  by_cases hw : w = 0
  · refine ⟨rotScaleMat3 1 0 1, rotScaleMat3_mem_orthogonalGroup (by norm_num),
      by rw [rotScaleMat3_det]; norm_num, ?_⟩
    have hz : (((t₁ ^ α * a : ℝ) : ℂ) + ((t₁ ^ α * b : ℝ) : ℂ) * Complex.I) =
        (a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ) := by push_cast; ring
    rw [smul_rotScaleMat3, mittagLefflerOne_rotScaleMat3 hα, hz, mul_comm (t₁ ^ α) lam]
    change rotScaleMat3 w.re w.im (Real.mittagLefflerOne α (lam * t₁ ^ α)) =
      Matrix.diagonal ![‖w‖, ‖w‖, Real.mittagLefflerOne α (lam * t₁ ^ α)] * rotScaleMat3 1 0 1
    rw [hw]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · obtain ⟨hfac, hV, hdet, _⟩ := mittagLefflerOne_smul_rotScaleMat3_eq_mul_div hα a b lam t₁ hw
    exact ⟨rotScaleMat3 (w.re / ‖w‖) (w.im / ‖w‖) 1, hV, hdet, hfac⟩

/-- Real similarity of $E_\alpha(t_1^\alpha A)$ to
$\mathrm{diag}(\lVert w\rVert, \lVert w\rVert, E_\alpha(\lambda t_1^\alpha))\,V$ ($V \in SO(3)$). -/
theorem exists_conj_mittagLefflerOne_rotScaleMat3_of_charpoly {α : ℝ} (hα : 0 < α)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {a b lam : ℝ}
    (hchar : A.charpoly = ((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)) *
      (Polynomial.X - Polynomial.C lam)) (hb : b ≠ 0) (t₁ : ℝ) :
    let w := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    ∃ P V : Matrix (Fin 3) (Fin 3) ℝ, IsUnit P ∧ V ∈ orthogonalGroup (Fin 3) ℝ ∧ V.det = 1 ∧
      mittagLefflerOne α ((t₁ ^ α) • A) =
        P * (Matrix.diagonal ![‖w‖, ‖w‖, Real.mittagLefflerOne α (lam * t₁ ^ α)] * V) * P⁻¹ := by
  obtain ⟨P, hP, hA⟩ := exists_conj_rotScaleMat3_of_charpoly hchar hb
  obtain ⟨V, hV, hdet, hfac⟩ := exists_polar_mittagLefflerOne_smul_rotScaleMat3 hα a b lam t₁
  exact ⟨P, V, hP, hV, hdet, (mittagLefflerOne_smul_conj_of_isUnit hP hA α (t₁ ^ α)).trans
    (by rw [hfac])⟩

/-- 3D Caputo congruence on $\mathbb{R}$ for $0 < \alpha < 1$ when $w \neq 0$, using global
positivity of $E_\alpha(\lambda t_1^\alpha)$ with no sign restriction on $\lambda$. -/
theorem curvesCongruentOn_fde_rotScaleMat3 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (a b lam : ℝ) (x₀ : Fin 3 → ℝ) (t₁ : ℝ)
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0) :
    let w := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    let U := Matrix.diagonal ![‖w‖, ‖w‖, Real.mittagLefflerOne α (lam * t₁ ^ α)]
    IsUnit U ∧ CurvesCongruentOn Set.univ
      (fun t ↦ WithLp.toLp 2 (linearFDESol α (rotScaleMat3 a b lam) x₀ t))
      (fun t ↦ WithLp.toLp 2 (U⁻¹.mulVec (linearFDESol α (rotScaleMat3 a b lam)
        (linearFDESol α (rotScaleMat3 a b lam) x₀ t₁) t))) := by
  intro w U
  have hU : IsUnit U := isUnit_diagonal_fin3 (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hw)
    (mittagLefflerOne_ne_zero_of_lt_one hα0 hα1 _)
  obtain ⟨hfac, hV, _, _⟩ := mittagLefflerOne_smul_rotScaleMat3_eq_mul_div hα0 a b lam t₁ hw
  refine ⟨hU, curvesCongruentOn_inv_mul_orthogonal hU hV Set.univ _ _ fun t _ ↦ ?_⟩
  rw [linearFDESol_linearFDESol, hfac]

end TrajectoryTransformations

/-! ### Section 4: Semigroup Comparison, Flow Non-Composition, and Non-Vacuity Witnesses -/

section SemigroupAndWitnesses

/-- Classical matrix exponential semigroup identity
$\exp((t_1 + t_2) A) = \exp(t_1 A)\exp(t_2 A)$. -/
theorem exp_add_smul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (t₁ t₂ : ℝ) :
    NormedSpace.exp ((t₁ + t₂) • A) = NormedSpace.exp (t₁ • A) * NormedSpace.exp (t₂ • A) := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t₁).smul_right t₂)]

/-- Classical linear ODE flow semigroup property $\phi_t(\phi_s(x_0)) = \phi_{t + s}(x_0)$. -/
theorem linearODESol_flow_semigroup {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x₀ : n → ℝ) (s : ℝ) :
    (fun t ↦ linearODESol A (linearODESol A x₀ s) t) = fun t ↦ linearODESol A x₀ (t + s) :=
  funext (linearODESol_linearODESol A x₀ s)

private lemma mittagLefflerOne_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (B : Matrix n n ℝ) :
    mittagLefflerOne α B - 1 = B * mittagLeffler α (α + 1) B := by
  have hs := summable_mittagLefflerOne hα B
  rw [← (hasSum_mittagLefflerOne hα B).tsum_eq, hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add, Real.Gamma_one, inv_one, pow_zero, one_smul,
    add_sub_cancel_left]
  let L : Matrix n n ℝ →+ Matrix n n ℝ :=
    { toFun := fun M ↦ B * M, map_zero' := Matrix.mul_zero B, map_add' := Matrix.mul_add B }
  have hmap := (hasSum_mittagLeffler hα (α + 1) B).map L (continuous_const.matrix_mul continuous_id)
  refine (tsum_congr fun k ↦ ?_).trans hmap.tsum_eq
  dsimp only [Function.comp_apply, L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Matrix.mul_smul, pow_succ',
    show α * ((k + 1 : ℕ) : ℝ) + 1 = α * (k : ℝ) + (α + 1) by push_cast; ring]

private lemma continuousAt_mittagLeffler_smul_zero {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℝ) :
    ContinuousAt (fun r : ℝ ↦ mittagLeffler α β (r • A)) 0 := by
  open scoped Matrix.Norms.Operator in
  let f : ℕ → ℝ → Matrix n n ℝ := fun k r ↦ (Real.Gamma (α * (k : ℝ) + β))⁻¹ • (r • A) ^ k
  have hf_cont : ∀ k : ℕ, ContinuousOn (f k) (Icc (-1 : ℝ) 1) := fun k ↦
    Continuous.continuousOn (by dsimp only [f]; fun_prop)
  have hbound : ∀ (k : ℕ) (r : ℝ), r ∈ Icc (-1 : ℝ) 1 →
      ‖f k r‖ ≤ ‖(Real.Gamma (α * (k : ℝ) + β))⁻¹ • A ^ k‖ := fun k r hr ↦ by
    dsimp only [f]; rw [smul_pow, smul_comm, norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg r) (abs_le.mpr hr))
  exact ((continuousOn_tsum hf_cont (summable_mittagLeffler hα β A).norm hbound).congr fun r _ ↦
    (hasSum_mittagLeffler hα β (r • A)).tsum_eq.symm).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))

/-- Quantitative failure of fractional flow composition: for $0 < \alpha < 1$, $s > 0$, and
$A X(s) \neq 0$, there exists $t > 0$ such that $\phi_t(\phi_s(x_0)) \neq \phi_{t + s}(x_0)$. -/
theorem exists_pos_linearFDESol_ne_shift {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (A : Matrix n n ℝ) (x₀ : n → ℝ)
    {s : ℝ} (hs : 0 < s) (hAx : A.mulVec (linearFDESol α A x₀ s) ≠ 0) :
    ∃ t > 0, linearFDESol α A (linearFDESol α A x₀ s) t ≠ linearFDESol α A x₀ (t + s) := by
  by_contra hall; push Not at hall; let y₀ : n → ℝ := linearFDESol α A x₀ s
  have hLHS : Tendsto (fun t : ℝ ↦ (t ^ (-α)) • (linearFDESol α A y₀ t - y₀))
      (𝓝[>] 0) (𝓝 ((Real.Gamma (α + 1))⁻¹ • A.mulVec y₀)) := by
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hα0
    have hml : Tendsto (fun t : ℝ ↦ mittagLeffler α (α + 1) ((t ^ α) • A))
        (𝓝[>] 0) (𝓝 ((Real.Gamma (α + 1))⁻¹ • (1 : Matrix n n ℝ))) := by
      simpa only [Function.comp_def, zero_smul, mittagLeffler_zero] using
        (continuousAt_mittagLeffler_smul_zero hα0 (α + 1) A).tendsto.comp hrpow
    have hvec : Continuous fun M : Matrix n n ℝ ↦ (A * M).mulVec y₀ :=
      (continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const
    have hlim := hvec.continuousAt.tendsto.comp hml
    rw [Function.comp_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [linearFDESol_def]; nth_rw 3 [← Matrix.one_mulVec y₀]
    rw [← Matrix.sub_mulVec, mittagLefflerOne_sub_one hα0 ((t ^ α) • A), Matrix.smul_mul,
      Matrix.smul_mulVec, smul_smul, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_smul]
  have hRHS : Tendsto (fun t : ℝ ↦ (t ^ (-α)) • (linearFDESol α A x₀ (t + s) - y₀))
      (𝓝[>] 0) (𝓝 0) := by
    have hout : HasDerivAt (linearFDESol α A x₀)
        (((s ^ (α - 1)) • (A * mittagLeffler α α ((s ^ α) • A))).mulVec x₀) (0 + s) := by
      simpa only [zero_add] using hasDerivAt_linearFDESol_eq hα0 A x₀ hs
    have hd := (hout.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const s)).congr_deriv (one_smul ℝ _)
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ (1 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by linarith)
    refine (by simpa using hrpow.smul hd.tendsto_slope_zero_right :
      Tendsto (fun t : ℝ ↦ (t ^ (1 - α)) • ((t - 0)⁻¹ • (linearFDESol α A x₀ (t + s) -
        linearFDESol α A x₀ (0 + s)))) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [y₀]; rw [sub_zero, zero_add, smul_smul,
      show t ^ (1 - α) * t⁻¹ = t ^ (-α) by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; congr 1; ring]
  have hcongr := hLHS.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); rw [hall t ht])
  exact hAx ((smul_eq_zero.mp (tendsto_nhds_unique hcongr hRHS)).resolve_left
    (inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'))

/-- Failure of the classical dynamical-system flow semigroup law $\phi_t \circ \phi_s = \phi_{t+s}$
for linear Caputo fractional differential equations of order $0 < \alpha < 1$. -/
theorem linearFDESol_flow_semigroup_failure {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (A : Matrix n n ℝ) (x₀ : n → ℝ)
    {s : ℝ} (hs : 0 < s) (hAx : A.mulVec (linearFDESol α A x₀ s) ≠ 0) :
    (fun t ↦ linearFDESol α A (linearFDESol α A x₀ s) t) ≠ fun t ↦ linearFDESol α A x₀ (t + s) := by
  obtain ⟨t, _, hne⟩ := exists_pos_linearFDESol_ne_shift hα0 hα1 A x₀ hs hAx
  exact fun hfun ↦ hne (congrFun hfun t)

/-- Matrix-level failure of the fractional Mittag-Leffler semigroup identity whenever
$A E_\alpha(A) \neq 0$ for $0 < \alpha < 1$. -/
theorem exists_matrix_mittagLefflerOne_add_rpow_ne_mul {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {A : Matrix n n ℝ} (hA : A * mittagLefflerOne α A ≠ 0) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∃ t₂ : ℝ, 0 < t₂ ∧ mittagLefflerOne α (((t₁ + t₂) ^ α) • A) ≠
      mittagLefflerOne α ((t₁ ^ α) • A) * mittagLefflerOne α ((t₂ ^ α) • A) := by
  obtain ⟨j, hj⟩ := exists_col_ne_zero_of_ne_zero hA; let x₀ : n → ℝ := Pi.single j 1
  have hAx : A.mulVec (linearFDESol α A x₀ 1) ≠ 0 := by
    let M := mittagLefflerOne α A
    have heq : A.mulVec (linearFDESol α A x₀ 1) = fun i ↦ (A * M) i j := by
      rw [linearFDESol_def, Real.one_rpow, one_smul]; change A.mulVec (M.mulVec x₀) = _
      rw [Matrix.mulVec_mulVec x₀ A M]; ext i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [x₀, Pi.single_eq_of_ne hkj])
        (fun hj' ↦ False.elim (hj' (Finset.mem_univ j)))]; simp [x₀]
    rwa [heq]
  obtain ⟨t₁, ht₁, hne⟩ := exists_pos_linearFDESol_ne_shift hα0 hα1 A x₀ zero_lt_one hAx
  refine ⟨t₁, ht₁, 1, zero_lt_one, fun hm ↦ hne ?_⟩
  rw [linearFDESol_linearFDESol, linearFDESol_def, linearFDESol_def, Matrix.mulVec_mulVec x₀,
    mittagLefflerOne_smul_commute, ← hm]

/-- Failure of the scalar fractional Mittag-Leffler semigroup identity for $0 < \alpha < 1$ and
$\lambda \neq 0$. -/
theorem exists_mittagLefflerOne_add_rpow_ne_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∃ t₂ : ℝ, 0 < t₂ ∧ Real.mittagLefflerOne α (lam * (t₁ + t₂) ^ α) ≠
      Real.mittagLefflerOne α (lam * t₁ ^ α) * Real.mittagLefflerOne α (lam * t₂ ^ α) := by
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![lam]
  have hA₁ : A₁ * mittagLefflerOne α A₁ ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h0
    rw [mittagLefflerOne_diagonal hα0] at h00
    simp only [A₁, Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue, diagonal_apply_eq,
      Matrix.cons_val_zero, Matrix.zero_apply] at h00
    exact mul_ne_zero hlam (mittagLefflerOne_ne_zero_of_lt_one hα0 hα1 lam) h00
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := exists_matrix_mittagLefflerOne_add_rpow_ne_mul hα0 hα1 hA₁
  refine ⟨t₁, ht₁, t₂, ht₂, fun heq ↦ hne ?_⟩
  have hsmul : ∀ s : ℝ, s • A₁ = Matrix.diagonal ![lam * s] := fun s ↦ by
    ext i j; fin_cases i; fin_cases j; simp [A₁, smul_eq_mul, mul_comm]
  rw [hsmul, hsmul, hsmul, mittagLefflerOne_diagonal hα0, mittagLefflerOne_diagonal hα0,
    mittagLefflerOne_diagonal hα0]; ext i j; fin_cases i; fin_cases j; simp [heq]

/-! #### Concrete Non-Vacuity Witnesses on Section 4 Matrices -/

private lemma charpoly_block_fin3 (d p q a b c e : ℝ) :
    (Matrix.of ![![d, p, q], ![0, a, b], ![0, c, e]]).charpoly = (Polynomial.X - Polynomial.C d) *
      ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C e) -
        Polynomial.C b * Polynomial.C c) := by
  let N := Matrix.charmatrix (Matrix.of ![![d, p, q], ![0, a, b], ![0, c, e]])
  have h00 : N 0 0 = Polynomial.X - Polynomial.C d := rfl
  have h01 : N 0 1 = 0 - Polynomial.C p := rfl; have h02 : N 0 2 = 0 - Polynomial.C q := rfl
  have h10 : N 1 0 = 0 - Polynomial.C 0 := rfl
  have h11 : N 1 1 = Polynomial.X - Polynomial.C a := rfl
  have h12 : N 1 2 = 0 - Polynomial.C b := rfl; have h20 : N 2 0 = 0 - Polynomial.C 0 := rfl
  have h21 : N 2 1 = 0 - Polynomial.C c := rfl
  have h22 : N 2 2 = Polynomial.X - Polynomial.C e := rfl
  rw [Matrix.charpoly]; change N.det = _
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22, map_zero]; ring

/-- Characteristic polynomial of `ex41Mat₁`: $\chi(X) = (X + 1)(X + 2)$. -/
theorem ex41Mat₁_charpoly :
    ex41Mat₁.charpoly =
      (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C (-2)) := by
  rw [Matrix.charpoly_fin_two, ex41Mat₁_def]
  simp only [Matrix.trace_fin_two_of, Matrix.det_fin_two_of, map_add, map_sub, map_mul, map_neg,
    map_one, map_ofNat, map_zero]; ring

/-- Non-vacuity witness instantiating `exists_conj_diagonal_fin2_of_charpoly` on
`ex41Mat₁`. -/
theorem exists_conj_diagonal_ex41Mat₁ :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧ ex41Mat₁ = P * Matrix.diagonal ![-1, -2] * P⁻¹ :=
  exists_conj_diagonal_fin2_of_charpoly ex41Mat₁_charpoly (by norm_num)

/-- Characteristic polynomial of `ex41Mat₂`: $\chi(X) = (X - 0)^2 + 2^2$. -/
theorem ex41Mat₂_charpoly :
    ex41Mat₂.charpoly = (Polynomial.X - Polynomial.C 0) ^ 2 + Polynomial.C (2 ^ 2) := by
  rw [Matrix.charpoly_fin_two, ex41Mat₂_def]
  simp only [Matrix.trace_fin_two_of, Matrix.det_fin_two_of, map_add, map_sub, map_mul, map_neg,
    map_one, map_ofNat, map_zero, map_pow]; ring

/-- Non-vacuity witness instantiating `exists_conj_rotScaleMat2_of_charpoly` on
`ex41Mat₂`. -/
theorem exists_conj_rotScaleMat2_ex41Mat₂ :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧ ex41Mat₂ = P * rotScaleMat2 0 2 * P⁻¹ :=
  exists_conj_rotScaleMat2_of_charpoly ex41Mat₂_charpoly (by norm_num)

/-- Characteristic polynomial of `ex44Mat₁`: $\chi(X) = (X - 1)(X - 2)(X + 1)$. -/
theorem ex44Mat₁_charpoly :
    ex44Mat₁.charpoly = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) *
      (Polynomial.X - Polynomial.C (-1)) := by
  rw [ex44Mat₁_def, charpoly_block_fin3]; simp only [map_one, map_ofNat, map_neg]; ring

/-- Non-vacuity witness instantiating `exists_conj_diagonal_fin3_of_charpoly` on
`ex44Mat₁`. -/
theorem exists_conj_diagonal_ex44Mat₁ :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, IsUnit P ∧ ex44Mat₁ = P * Matrix.diagonal ![1, 2, -1] * P⁻¹ :=
  exists_conj_diagonal_fin3_of_charpoly ex44Mat₁_charpoly
    (by norm_num) (by norm_num) (by norm_num)

/-- Characteristic polynomial of `ex46Mat`: $\chi(X) = ((X - 2)^2 + 1^2)(X + 3)$. -/
theorem ex46Mat_charpoly :
    ex46Mat.charpoly = ((Polynomial.X - Polynomial.C 2) ^ 2 + Polynomial.C (1 ^ 2)) *
      (Polynomial.X - Polynomial.C (-3)) := by
  rw [ex46Mat_def, charpoly_block_fin3]; simp only [map_one, map_ofNat, map_neg, map_pow]; ring

/-- Non-vacuity witness instantiating `exists_conj_rotScaleMat3_of_charpoly` on
`ex46Mat`. -/
theorem exists_conj_rotScaleMat3_ex46Mat :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, IsUnit P ∧ ex46Mat = P * rotScaleMat3 2 1 (-3) * P⁻¹ :=
  exists_conj_rotScaleMat3_of_charpoly ex46Mat_charpoly one_ne_zero

end SemigroupAndWitnesses

end Papers.arxiv_1904_08715
