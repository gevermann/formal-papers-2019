module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Dods and Corey Shanbrom,
   "Self-similarity in the Kepler-Heisenberg problem", arXiv:1912.12375v2
   (https://arxiv.org/abs/1912.12375v2), J. Nonlinear Sci. 31 (2021),
   DOI: 10.1007/s00332-021-09709-1. Original work copyright (c) 2019-2021 Victor Dods and
   Corey Shanbrom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_12375.DilationSign
public import Papers.arxiv_1912_12375.EndpointSymmetry
public import Papers.arxiv_1912_12375.PastedTrajectory

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Orbit Existence Across All Strata and Preprint Disproofs

Explicit Kepler-Heisenberg orbits, general oscillatory $A$-orbit existence across all three
dilational-momentum strata, and genuine-orbit counterexamples to literal preprint formulas for
Victor Dods and Corey Shanbrom, *Self-similarity in the Kepler-Heisenberg problem*
(`arXiv:1912.12375v2`), proved under standard Lean axioms.

## Main declarations

- **Planar radial zero-energy $A$-orbit**: `planarRadialOrbit`, `planarRadialOrbit_def`,
  `planarRadialOrbit_fst_two`, `planarRadialOrbit_mem_offZAxisDomain`,
  `keplerHeisenbergH_planarRadialOrbit`, `dilMom_planarRadialOrbit`, `angMom_planarRadialOrbit`,
  `isMaximalKhOrbit_planarRadialOrbit`, `isAOrbit_planarRadialOrbit`,
  `exists_isAOrbit_attaining_dilMom_bound`.
- **Stationary $z$-axis negative-energy orbit**: `zAxisStationaryOrbit`,
  `zAxisStationaryOrbit_def`, `zAxisStationaryOrbit_notMem_offZAxisDomain`,
  `keplerHeisenbergH_zAxisStationaryOrbit`, `keplerHeisenbergH_zAxisStationaryOrbit_neg`,
  `isMaximalKhOrbit_zAxisStationaryOrbit`.
- **Oscillatory $A$-orbits across all strata**: `exists_oscillatory_aOrbit_with_dilMom`,
  `exists_future_collision_aOrbit`, `exists_quasi_periodic_aOrbit`,
  `exists_past_collision_aOrbit`.
- **Genuine-orbit counterexamples**: `main_thm_literal_counterexample`,
  `propCoordHLiteral_of_zero_energy`, `propCoordH_zero_energy_counterexample`.

## Source correspondence

Read against `self_sim_jnls_revision.tex`: Section 2 (lines 138, 161), Section 4 Theorem 4.1 &
Table 1 (lines 278–355), and Section 5.1 Proposition 5.2 (lines 531–537). For formula discrepancy
witnesses, `main_thm_literal_counterexample` refutes both `paperTauLiteral` in Theorem 4.1 at
$t = t_0$ and the un-iterated formula in Equation (6) at $t = \tau_2(t_0)$ on a genuine maximal
$A$-orbit, while `propCoordH_zero_energy_counterexample` refutes `propCoordHLiteral` in
Proposition 3.2. See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

namespace Papers.arxiv_1912_12375

private lemma hasDerivAt_symm3 {f₁ f₂ f₃ : ℝ → ℝ} {d₁ d₂ d₃ t : ℝ}
    (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s ↦ configEquivProd.symm (f₁ s, f₂ s, f₃ s))
      (configEquivProd.symm (d₁, d₂, d₃)) t :=
  (configEquivProd.symm.toContinuousLinearMap.hasFDerivAt.comp t
    (h₁.hasFDerivAt.prodMk (h₂.hasFDerivAt.prodMk h₃.hasFDerivAt))).hasDerivAt.congr_deriv
      (by simp)

/-! ### 1. Closed-Form Degenerate Planar Radial Zero-Energy $A$-Orbit -/

/-- Closed-form planar radial zero-energy trajectory along the positive $x$-axis for $t > 0$. -/
def planarRadialOrbit (t : ℝ) : PhaseSpace :=
  (configEquivProd.symm (Real.sqrt (t / Real.sqrt Real.pi), 0, 0),
   configEquivProd.symm (1 / (2 * Real.sqrt Real.pi * Real.sqrt (t / Real.sqrt Real.pi)), 0, 0))

/-- Definitional expansion of `planarRadialOrbit`. -/
theorem planarRadialOrbit_def (t : ℝ) :
    planarRadialOrbit t =
      (configEquivProd.symm (Real.sqrt (t / Real.sqrt Real.pi), 0, 0),
       configEquivProd.symm
         (1 / (2 * Real.sqrt Real.pi * Real.sqrt (t / Real.sqrt Real.pi)), 0, 0)) := by rfl

/-- The $z$-coordinate of `planarRadialOrbit` vanishes identically. -/
@[simp] theorem planarRadialOrbit_fst_two (t : ℝ) : (planarRadialOrbit t).1 2 = 0 := by rfl

private lemma planarRadiusSq_planarRadialOrbit {t : ℝ} (ht : 0 < t) :
    planarRadiusSq (planarRadialOrbit t).1 = t / Real.sqrt Real.pi := by
  rw [planarRadiusSq_def, planarRadialOrbit_def, configEquivProd_symm_apply_zero,
    configEquivProd_symm_apply_one, Real.sq_sqrt (div_pos ht (Real.sqrt_pos.2 Real.pi_pos)).le]
  ring

private lemma koranyiNormFourth_planarRadialOrbit {t : ℝ} (ht : 0 < t) :
    koranyiNormFourth (planarRadialOrbit t).1 = (t / Real.sqrt Real.pi) ^ 2 := by
  rw [koranyiNormFourth_def, planarRadiusSq_planarRadialOrbit ht, planarRadialOrbit_fst_two]; ring

/-- For $t > 0$, `planarRadialOrbit t` avoids the $z$-axis. -/
theorem planarRadialOrbit_mem_offZAxisDomain {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    planarRadialOrbit t ∈ offZAxisDomain := by
  rw [mem_offZAxisDomain_iff, planarRadiusSq_planarRadialOrbit ht]
  exact (div_pos ht (Real.sqrt_pos.2 Real.pi_pos)).ne'

/-- For $t > 0$, `planarRadialOrbit t` has zero Kepler-Heisenberg energy. -/
theorem keplerHeisenbergH_planarRadialOrbit {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    keplerHeisenbergH (planarRadialOrbit t) = 0 := by
  have ht_pos : 0 < t := ht; have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hr_pos : 0 < t / Real.sqrt Real.pi := div_pos ht_pos hsp
  have hsr_ne := (Real.sqrt_pos.2 hr_pos).ne'; have hsp_ne := hsp.ne'
  have ht_ne := ht_pos.ne'; have hpi_ne := Real.pi_ne_zero
  rw [keplerHeisenbergH_def, kineticEnergy_def, keplerPotential_def,
    koranyiNormFourth_planarRadialOrbit ht_pos, Real.sqrt_sq hr_pos.le,
    momX_apply, momY_apply, planarRadialOrbit_def]
  simp only [configEquivProd_symm_apply_zero, configEquivProd_symm_apply_one,
    configEquivProd_symm_apply_two]
  field_simp; rw [Real.sq_sqrt hr_pos.le]; field_simp; rw [Real.sq_sqrt Real.pi_pos.le]; ring

/-- For $t > 0$, `planarRadialOrbit t` has critical dilational momentum $(2\sqrt{\pi})^{-1}$. -/
theorem dilMom_planarRadialOrbit {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    dilMom (planarRadialOrbit t) = 1 / (2 * Real.sqrt Real.pi) := by
  have hsr_ne := (Real.sqrt_pos.2 (div_pos ht (Real.sqrt_pos.2 Real.pi_pos))).ne'
  have hsp_ne := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [dilMom_def, planarRadialOrbit_def]
  simp only [configEquivProd_symm_apply_zero, configEquivProd_symm_apply_one,
    configEquivProd_symm_apply_two]; field_simp; ring

/-- The angular momentum of `planarRadialOrbit` vanishes identically. -/
@[simp] theorem angMom_planarRadialOrbit (t : ℝ) : angMom (planarRadialOrbit t) = 0 := by
  simp [angMom_def, planarRadialOrbit_def]

private lemma isKhOrbitOn_planarRadialOrbit : IsKhOrbitOn planarRadialOrbit (Set.Ioi 0) := by
  intro t (ht : 0 < t)
  have hpunc : planarRadialOrbit t ∈ puncturedDomain :=
    offZAxisDomain_subset_puncturedDomain (planarRadialOrbit_mem_offZAxisDomain ht)
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hr_pos : 0 < t / Real.sqrt Real.pi := div_pos ht hsp
  let r := Real.sqrt (t / Real.sqrt Real.pi)
  have hsr_ne := (Real.sqrt_pos.2 hr_pos).ne'; have hsp_ne := hsp.ne'
  have hpi_ne := Real.pi_ne_zero
  have hd_x : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s / Real.sqrt Real.pi))
      (1 / (2 * Real.sqrt Real.pi * r)) t :=
    (((hasDerivAt_id t).div_const (Real.sqrt Real.pi)).sqrt hr_pos.ne').congr_deriv
      (by dsimp [r]; field_simp)
  have hd_px : HasDerivAt
      (fun s : ℝ ↦ 1 / (2 * Real.sqrt Real.pi * Real.sqrt (s / Real.sqrt Real.pi)))
      (-r ^ 3 / (4 * Real.pi * r ^ 4 * r ^ 2)) t := by
    have hd_den :
        HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt Real.pi * Real.sqrt (s / Real.sqrt Real.pi))
          (1 / r) t := (hd_x.const_mul (2 * Real.sqrt Real.pi)).congr_deriv (by field_simp)
    refine ((hasDerivAt_const t (1 : ℝ)).div hd_den (by positivity)).congr_deriv ?_
    change (0 * (2 * Real.sqrt Real.pi * r) - 1 * (1 / r)) / (2 * Real.sqrt Real.pi * r) ^ 2 =
      -r ^ 3 / (4 * Real.pi * r ^ 4 * r ^ 2)
    field_simp; rw [Real.sq_sqrt Real.pi_pos.le]; ring
  have hfst := hasDerivAt_symm3 hd_x (hasDerivAt_const t 0) (hasDerivAt_const t 0)
  have hsnd := hasDerivAt_symm3 hd_px (hasDerivAt_const t 0) (hasDerivAt_const t 0)
  refine ⟨hpunc, (hfst.hasFDerivAt.prodMk hsnd.hasFDerivAt).hasDerivAt.congr_deriv ?_⟩
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [hamiltonianField_apply hpunc, planarRadiusSq_planarRadialOrbit ht,
    koranyiNormFourth_planarRadialOrbit ht, Real.sqrt_sq hr_pos.le, ← Real.sq_sqrt hr_pos.le,
    show momX (planarRadialOrbit t) = 1 / (2 * Real.sqrt Real.pi * r) by
      simp [momX_apply, planarRadialOrbit_def, r],
    show momY (planarRadialOrbit t) = 0 by simp [momY_apply, planarRadialOrbit_def],
    show (planarRadialOrbit t).1 0 = r from rfl, show (planarRadialOrbit t).1 1 = 0 from rfl,
    show (planarRadialOrbit t).1 2 = 0 from rfl, show (planarRadialOrbit t).2 2 = 0 from rfl]
  exact Prod.ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp [r]; ring)

/-- `planarRadialOrbit` on $(0, \infty)$ is a maximal Kepler-Heisenberg orbit, colliding with the
origin as $t \to 0^+$. -/
theorem isMaximalKhOrbit_planarRadialOrbit : IsMaximalKhOrbit planarRadialOrbit (Set.Ioi 0) := by
  refine ⟨isOpen_Ioi, Set.ordConnected_Ioi, ⟨1, zero_lt_one⟩, isKhOrbitOn_planarRadialOrbit,
    fun J δ hJopen hJord hδ ⟨s, ⟨hs0, hsJ⟩, hseq⟩ u huJ ↦ ?_⟩
  change 0 < u; by_contra! hu_le
  have h0J : (0 : ℝ) ∈ J := hJord.out huJ hsJ ⟨hu_le, (Set.mem_Ioi.1 hs0).le⟩
  have hagree : Set.EqOn planarRadialOrbit δ (Set.Ioi 0 ∩ J) :=
    eqOn_of_isKhOrbitOn (Set.ordConnected_Ioi.inter hJord)
      (isKhOrbitOn_planarRadialOrbit.mono Set.inter_subset_left)
      (hδ.mono Set.inter_subset_right) ⟨hs0, hsJ⟩ hseq.symm
  have hcont : Continuous (fun t : ℝ ↦ (planarRadialOrbit t).1) :=
    configEquivProd.symm.continuous.comp
      (((continuous_id.div_const (Real.sqrt Real.pi)).sqrt).prodMk
        (continuous_const.prodMk continuous_const))
  have h0_eq : (planarRadialOrbit 0).1 = 0 := by
    ext i; fin_cases i <;> simp [planarRadialOrbit_def]
  have htend_δ0 : Tendsto (fun t ↦ (δ t).1) (𝓝[>] 0) (𝓝 0) :=
    (h0_eq ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hJopen.mem_nhds h0J))]
        with t ht using congrArg Prod.fst (hagree ht))
  exact (hδ 0 h0J).1 (tendsto_nhds_unique
    ((continuous_fst.continuousAt.comp (hδ 0 h0J).2.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds) htend_δ0)

/-- `planarRadialOrbit` on $(0, \infty)$ is a Kepler-Heisenberg $A$-orbit. -/
theorem isAOrbit_planarRadialOrbit : IsAOrbit planarRadialOrbit (Set.Ioi 0) :=
  ⟨isMaximalKhOrbit_planarRadialOrbit, fun _ ht ↦ keplerHeisenbergH_planarRadialOrbit ht,
    fun _ ht ↦ planarRadialOrbit_mem_offZAxisDomain ht,
    1, by norm_num, 2, by norm_num, 3, by norm_num, by norm_num, by norm_num,
    by simp, by simp, by simp⟩

/-- Sharpness of the uniform dilational-momentum bound $|J| \le (2\sqrt{\pi})^{-1}$. -/
theorem exists_isAOrbit_attaining_dilMom_bound :
    ∃ (I : Set ℝ) (c : ℝ → PhaseSpace) (t : ℝ),
      IsAOrbit c I ∧ t ∈ I ∧ |dilMom (c t)| = 1 / (2 * Real.sqrt Real.pi) :=
  ⟨Set.Ioi 0, planarRadialOrbit, 1, isAOrbit_planarRadialOrbit, zero_lt_one, by
    rw [dilMom_planarRadialOrbit zero_lt_one, abs_of_pos (by have := Real.pi_pos; positivity)]⟩

/-! ### 2. Closed-Form Stationary $z$-Axis Negative-Energy Orbit -/

/-- Closed-form stationary $z$-axis trajectory with fixed configuration $(0, 0, c_1)$ and linearly
growing vertical momentum. -/
def zAxisStationaryOrbit (c₁ t : ℝ) : PhaseSpace :=
  (configEquivProd.symm (0, 0, c₁),
   configEquivProd.symm (0, 0, (-c₁ / (32 * Real.pi * |c₁| ^ 3)) * t))

/-- Definitional expansion of `zAxisStationaryOrbit`. -/
theorem zAxisStationaryOrbit_def (c₁ t : ℝ) :
    zAxisStationaryOrbit c₁ t =
      (configEquivProd.symm (0, 0, c₁),
       configEquivProd.symm (0, 0, (-c₁ / (32 * Real.pi * |c₁| ^ 3)) * t)) := by rfl

/-- Every point on `zAxisStationaryOrbit c₁` lies on the $z$-axis (`∉ offZAxisDomain`). -/
theorem zAxisStationaryOrbit_notMem_offZAxisDomain (c₁ t : ℝ) :
    zAxisStationaryOrbit c₁ t ∉ offZAxisDomain := by
  simp [mem_offZAxisDomain_iff, planarRadiusSq_def, zAxisStationaryOrbit_def]

private lemma koranyiNormFourth_zAxisStationaryOrbit (c₁ t : ℝ) :
    koranyiNormFourth (zAxisStationaryOrbit c₁ t).1 = (4 * |c₁|) ^ 2 := by
  rw [koranyiNormFourth_def, planarRadiusSq_def, zAxisStationaryOrbit_def]
  simp only [configEquivProd_symm_apply_zero, configEquivProd_symm_apply_one,
    configEquivProd_symm_apply_two]
  calc (0 ^ 2 + 0 ^ 2) ^ 2 + 16 * c₁ ^ 2 = 16 * |c₁| ^ 2 := by rw [sq_abs]; ring
    _ = (4 * |c₁|) ^ 2 := by ring

/-- For $c_1 \neq 0$, `zAxisStationaryOrbit c₁` has constant energy $-(32\pi |c_1|)^{-1}$. -/
theorem keplerHeisenbergH_zAxisStationaryOrbit {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (t : ℝ) :
    keplerHeisenbergH (zAxisStationaryOrbit c₁ t) = -1 / (32 * Real.pi * |c₁|) := by
  have habs : 0 < |c₁| := abs_pos.2 hc₁
  rw [keplerHeisenbergH_def, kineticEnergy_def, keplerPotential_def,
    koranyiNormFourth_zAxisStationaryOrbit, Real.sqrt_sq (by positivity),
    momX_apply, momY_apply, zAxisStationaryOrbit_def]
  simp only [configEquivProd_symm_apply_zero, configEquivProd_symm_apply_one,
    configEquivProd_symm_apply_two]; ring

/-- For $c_1 \neq 0$, the Kepler-Heisenberg energy of `zAxisStationaryOrbit c₁` is negative. -/
theorem keplerHeisenbergH_zAxisStationaryOrbit_neg {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (t : ℝ) :
    keplerHeisenbergH (zAxisStationaryOrbit c₁ t) < 0 := by
  rw [keplerHeisenbergH_zAxisStationaryOrbit hc₁]
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (by positivity) (abs_pos.2 hc₁))

/-- For $c_1 \neq 0$, `zAxisStationaryOrbit c₁` is a maximal Kepler-Heisenberg orbit on all of
$\mathbb{R}$. -/
theorem isMaximalKhOrbit_zAxisStationaryOrbit {c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    IsMaximalKhOrbit (zAxisStationaryOrbit c₁) Set.univ := by
  have habs : 0 < |c₁| := abs_pos.2 hc₁
  have habs_ne := habs.ne'; have hpi_ne := Real.pi_ne_zero
  refine ⟨isOpen_univ, Set.ordConnected_univ, ⟨0, trivial⟩, fun t _ ↦ ?_,
    fun J _ _ _ _ _ ↦ Set.subset_univ J⟩
  have hpunc : zAxisStationaryOrbit c₁ t ∈ puncturedDomain := by
    rw [mem_puncturedDomain_iff, ← koranyiNormFourth_pos_iff,
      koranyiNormFourth_zAxisStationaryOrbit]; positivity
  let rate : ℝ := -c₁ / (32 * Real.pi * |c₁| ^ 3)
  have hfst := hasDerivAt_symm3 (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    (hasDerivAt_const t c₁)
  have hsnd := hasDerivAt_symm3 (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    (by simpa using (hasDerivAt_id t).const_mul rate : HasDerivAt (fun s ↦ rate * s) rate t)
  refine ⟨hpunc, (hfst.hasFDerivAt.prodMk hsnd.hasFDerivAt).hasDerivAt.congr_deriv ?_⟩
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [hamiltonianField_apply hpunc, koranyiNormFourth_zAxisStationaryOrbit,
    Real.sqrt_sq (by positivity),
    show planarRadiusSq (zAxisStationaryOrbit c₁ t).1 = 0 by
      simp [planarRadiusSq_def, zAxisStationaryOrbit_def],
    show momX (zAxisStationaryOrbit c₁ t) = 0 by simp [momX_apply, zAxisStationaryOrbit_def],
    show momY (zAxisStationaryOrbit c₁ t) = 0 by simp [momY_apply, zAxisStationaryOrbit_def],
    show (zAxisStationaryOrbit c₁ t).1 2 = c₁ from rfl]
  exact Prod.ext (by ext i; fin_cases i <;> simp)
    (by ext i; fin_cases i <;> simp [rate]; field_simp; ring)

/-! ### 3. Non-Degenerate Oscillatory $A$-Orbits for Every $|J| < \frac{1}{2\sqrt{\pi}}$ -/

private lemma abs_lt_half_and_sq_lt_of_abs_lt_crit {J : ℝ}
    (hJ : |J| < 1 / (2 * Real.sqrt Real.pi)) :
    |J| < 1 / 2 ∧ J ^ 2 < 1 / (4 * Real.pi) ∧ 1 < Real.sqrt Real.pi := by
  have hsp_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsp_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsp_gt1 : 1 < Real.sqrt Real.pi := by nlinarith [Real.pi_gt_three]
  have hsq : J ^ 2 < (1 / (2 * Real.sqrt Real.pi)) ^ 2 :=
    sq_abs J ▸ pow_lt_pow_left₀ hJ (abs_nonneg J) (by norm_num : 2 ≠ 0)
  have hcrit_sq : (1 / (2 * Real.sqrt Real.pi)) ^ 2 = 1 / (4 * Real.pi) := by
    field_simp [hsp_pos.ne', Real.pi_ne_zero]; rw [hsp_sq]; ring
  exact ⟨hJ.trans (div_lt_div_of_pos_left zero_lt_one two_pos (by linarith)),
    hcrit_sq ▸ hsq, hsp_gt1⟩

private def oscZetaFun (J u : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * (J * Real.cos u + Real.sin u) / Real.sqrt (Real.cos u)

private def oscOmegaFactor (J u : ℝ) : ℝ :=
  (1 + Real.cos u ^ 2 - J * Real.sin u * Real.cos u) / Real.cos u

private lemma oscOmegaFactor_ge_half_and_strictMono {J : ℝ} (hJ : |J| < 1 / 2) :
    (∀ u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), 1 / 2 ≤ oscOmegaFactor J u) ∧
    (∀ u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (oscZetaFun J) (Real.sqrt Real.pi * oscOmegaFactor J u / Real.sqrt (Real.cos u))
        u) ∧
    StrictMonoOn (oscZetaFun J) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  obtain ⟨hJ1, hJ2⟩ := abs_lt.1 hJ
  have hge : ∀ u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), 1 / 2 ≤ oscOmegaFactor J u :=
    fun u hu ↦ by
      have hsc1 : Real.sin u * Real.cos u ≤ 1 / 2 := by
        nlinarith [sq_nonneg (Real.sin u - Real.cos u), Real.sin_sq_add_cos_sq u]
      have hsc2 : -(1 / 2) ≤ Real.sin u * Real.cos u := by
        nlinarith [sq_nonneg (Real.sin u + Real.cos u), Real.sin_sq_add_cos_sq u]
      rw [oscOmegaFactor, le_div_iff₀ (Real.cos_pos_of_mem_Ioo hu)]
      nlinarith [sq_nonneg (Real.cos u), Real.cos_le_one u]
  have hderiv : ∀ u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (oscZetaFun J)
        (Real.sqrt Real.pi * oscOmegaFactor J u / Real.sqrt (Real.cos u)) u := fun u hu ↦ by
    have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu
    have hcos_ne := hcos.ne'; have hsq_ne := (Real.sqrt_pos.2 hcos).ne'
    have hn : HasDerivAt (fun x ↦ 2 * Real.sqrt Real.pi * (J * Real.cos x + Real.sin x))
        (2 * Real.sqrt Real.pi * (-J * Real.sin u + Real.cos u)) u :=
      ((((Real.hasDerivAt_cos u).const_mul J).add (Real.hasDerivAt_sin u)).const_mul
        (2 * Real.sqrt Real.pi)).congr_deriv (by ring)
    refine (hn.div ((Real.hasDerivAt_cos u).sqrt hcos_ne) hsq_ne).congr_deriv ?_
    dsimp only [oscOmegaFactor]; field_simp; ring_nf
    rw [Real.sq_sqrt hcos.le, eq_sub_of_add_eq' (Real.cos_sq_add_sin_sq u)]; ring
  refine ⟨hge, hderiv, strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt) fun u hu ↦ ?_⟩
  have hu' := interior_subset hu
  exact div_pos (mul_pos (Real.sqrt_pos.2 Real.pi_pos) (lt_of_lt_of_le (by norm_num) (hge u hu')))
    (Real.sqrt_pos.2 (Real.cos_pos_of_mem_Ioo hu'))

private def oscEta (c : ℝ → PhaseSpace) (t : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * Real.sqrt (Real.cos (coordU (c t))) * (2 * coordPu (c t) + 1)

private def oscOmega (c : ℝ → PhaseSpace) (J t : ℝ) : ℝ :=
  Real.exp (-2 * coordS (c t)) * oscOmegaFactor J (coordU (c t))

private def oscPsi (c : ℝ → PhaseSpace) (J t : ℝ) : ℝ :=
  Real.arcsin (2 * Real.sqrt Real.pi * J) + ∫ τ in (0 : ℝ)..t, oscOmega c J τ

private lemma oscPhaseLift_identities {c : ℝ → PhaseSpace} {I : Set ℝ} {J : ℝ}
    (hmax : IsMaximalKhOrbit c I) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (hdil : ∀ t ∈ I, dilMom (c t) = J)
    (hang : ∀ t ∈ I, angMom (c t) = 1) (h0I : (0 : ℝ) ∈ I) (hu0 : coordU (c 0) = 0)
    (hpu0_pos : 0 < 2 * coordPu (c 0) + 1) (hJ : |J| < 1 / (2 * Real.sqrt Real.pi)) :
    (∀ t ∈ I, HasDerivAt (oscPsi c J) (oscOmega c J t) t) ∧
    oscPsi c J 0 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
    (∀ t ∈ I, (1 / 2 : ℝ) * Real.exp (-2 * coordS (c t)) ≤ oscOmega c J t) ∧
    (∀ t ∈ I, oscEta c t = Real.cos (oscPsi c J t) ∧
      oscZetaFun J (coordU (c t)) = Real.sin (oscPsi c J t)) ∧
    (∀ t ∈ I, (c t).1 2 = 0 ↔ Real.sin (oscPsi c J t) = Real.sin (oscPsi c J 0)) := by
  have hIopen := hmax.1; have hIord := hmax.2.1; have horb := hmax.2.2.2.1
  obtain ⟨hJ_half, _, _⟩ := abs_lt_half_and_sq_lt_of_abs_lt_crit hJ
  obtain ⟨hge, hzeta_d, hzeta_mono⟩ := oscOmegaFactor_ge_half_and_strictMono hJ_half
  have hcont_S : ContinuousOn (fun s ↦ coordS (c s)) I :=
    fun t ht ↦ (hasDerivAt_coordS horb ht (hoff t ht)).continuousAt.continuousWithinAt
  have hcont_U : ContinuousOn (fun s ↦ coordU (c s)) I :=
    fun t ht ↦ (hasDerivAt_coordU horb ht (hoff t ht)).continuousAt.continuousWithinAt
  have hcont_om : ContinuousOn (oscOmega c J) I := by
    have hcos_c := Real.continuous_cos.comp_continuousOn hcont_U
    have hsin_c := Real.continuous_sin.comp_continuousOn hcont_U
    exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont_S)).mul
      (((continuousOn_const.add (hcos_c.pow 2)).sub
        ((continuousOn_const.mul hsin_c).mul hcos_c)).div hcos_c
        fun s _ ↦ (cos_coordU_pos (c s)).ne')
  have hpsi_d : ∀ t ∈ I, HasDerivAt (oscPsi c J) (oscOmega c J t) t := fun t ht ↦
    (intervalIntegral.integral_hasDerivAt_right
      (hcont_om.mono (hIord.uIcc_subset h0I ht)).intervalIntegrable
      (hcont_om.stronglyMeasurableAtFilter hIopen t ht)
      (hcont_om.continuousAt (hIopen.mem_nhds ht))).const_add _
  have hom_ge : ∀ t ∈ I, (1 / 2 : ℝ) * Real.exp (-2 * coordS (c t)) ≤ oscOmega c J t :=
    fun t _ ↦ by
      rw [oscOmega, mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hge _ (coordU_mem_Ioo (c t))) (Real.exp_pos _).le
  have hderiv_pair : ∀ t ∈ I,
      HasDerivAt (fun s ↦ oscZetaFun J (coordU (c s))) (oscOmega c J t * oscEta c t) t ∧
        HasDerivAt (oscEta c) (-oscOmega c J t * oscZetaFun J (coordU (c t))) t := fun t ht ↦ by
    set u := coordU (c t); have hcos : 0 < Real.cos u := cos_coordU_pos (c t)
    have hcos_ne := hcos.ne'; have hsq_ne := (Real.sqrt_pos.2 hcos).ne'
    have hsq_cos : Real.sqrt (Real.cos u) ^ 2 = Real.cos u := Real.sq_sqrt hcos.le
    have hcs : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := eq_sub_of_add_eq' (Real.cos_sq_add_sin_sq u)
    have hu_d := hasDerivAt_coordU horb ht (hoff t ht)
    have hpu_d := hasDerivAt_coordPu horb ht (hoff t ht)
    rw [(coordPtheta_def (c t)).trans (hang t ht)] at hu_d hpu_d
    rw [(coordPs_def (c t)).trans (hdil t ht)] at hpu_d
    have hzd :
        HasDerivAt (fun s ↦ oscZetaFun J (coordU (c s))) (oscOmega c J t * oscEta c t) t := by
      refine ((hzeta_d u (coordU_mem_Ioo (c t))).comp t hu_d).congr_deriv ?_
      dsimp only [oscOmega, oscEta, oscOmegaFactor, u] at hcos_ne hsq_ne hsq_cos ⊢
      field_simp; rw [hsq_cos]; ring
    have hed : HasDerivAt (oscEta c) (-oscOmega c J t * oscZetaFun J u) t := by
      refine (((hu_d.cos.sqrt hcos_ne).const_mul (2 * Real.sqrt Real.pi)).mul
        ((hpu_d.const_mul 2).add_const (1 : ℝ))).congr_deriv ?_
      dsimp only [oscOmega, oscOmegaFactor, oscZetaFun, u] at hcos_ne hsq_ne hsq_cos hcs ⊢
      field_simp; ring_nf; simp only [hsq_cos, hcs]; ring
    exact ⟨hzd, hed⟩
  have hunit0 : oscEta c 0 ^ 2 + oscZetaFun J (coordU (c 0)) ^ 2 = 1 := by
    have hsum := zero_energy_sum_sq_eq (hoff 0 h0I) (hH 0 h0I)
    rw [hu0, Real.cos_zero, Real.sin_zero, coordPs_def, hdil 0 h0I, coordPtheta_def,
      hang 0 h0I] at hsum
    calc oscEta c 0 ^ 2 + oscZetaFun J (coordU (c 0)) ^ 2
        = 4 * Real.sqrt Real.pi ^ 2 * ((2 * coordPu (c 0) + 1) ^ 2 + J ^ 2) := by
          dsimp only [oscEta, oscZetaFun]; rw [hu0, Real.cos_zero, Real.sin_zero, Real.sqrt_one]
          ring
      _ = 4 * Real.pi * (1 / (4 * Real.pi)) := by
          rw [Real.sq_sqrt Real.pi_pos.le,
            show (2 * coordPu (c 0) + 1) ^ 2 + J ^ 2 = 1 / (4 * Real.pi) by linarith]
      _ = 1 := by field_simp [Real.pi_ne_zero]
  have h2spJ : |2 * Real.sqrt Real.pi * J| < 1 := by
    have hsp_pos : 0 < 2 * Real.sqrt Real.pi := mul_pos two_pos (Real.sqrt_pos.2 Real.pi_pos)
    rw [abs_mul, abs_of_pos hsp_pos]; exact (lt_div_iff₀' hsp_pos).1 hJ
  have hpsi0_eq : oscPsi c J 0 = Real.arcsin (2 * Real.sqrt Real.pi * J) := by simp [oscPsi]
  have hpsi0_Ioo : oscPsi c J 0 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    hpsi0_eq ▸ ⟨Real.neg_pi_div_two_lt_arcsin.2 (abs_lt.1 h2spJ).1,
      Real.arcsin_lt_pi_div_two.2 (abs_lt.1 h2spJ).2⟩
  have hzeta0 : oscZetaFun J (coordU (c 0)) = Real.sin (oscPsi c J 0) := by
    rw [hpsi0_eq, Real.sin_arcsin (abs_le.1 h2spJ.le).1 (abs_le.1 h2spJ.le).2,
      oscZetaFun, hu0, Real.cos_zero, Real.sin_zero, Real.sqrt_one]; ring
  have heta0 : oscEta c 0 = Real.cos (oscPsi c J 0) := by
    have hp : 0 < oscEta c 0 := by
      rw [oscEta, hu0, Real.cos_zero, Real.sqrt_one]
      exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 Real.pi_pos)) zero_lt_one) hpu0_pos
    exact (sq_eq_sq₀ hp.le (Real.cos_pos_of_mem_Ioo hpsi0_Ioo).le).1 (by
      linear_combination hunit0 - Real.cos_sq_add_sin_sq (oscPsi c J 0) -
        (oscZetaFun J (coordU (c 0)) + Real.sin (oscPsi c J 0)) * hzeta0)
  have hconst_zero : ∀ f : ℝ → ℝ, (∀ s ∈ I, HasDerivAt f 0 s) → ∀ t ∈ I, f t = f 0 :=
    fun f hf t ht ↦ sub_eq_zero.1 (by
      simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        (fun s hs ↦ (hf s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) hIord.convex h0I ht)
  let A : ℝ → ℝ := fun s ↦
    oscEta c s * Real.cos (oscPsi c J s) + oscZetaFun J (coordU (c s)) * Real.sin (oscPsi c J s)
  let B : ℝ → ℝ := fun s ↦
    oscZetaFun J (coordU (c s)) * Real.cos (oscPsi c J s) - oscEta c s * Real.sin (oscPsi c J s)
  have hA_const : ∀ t ∈ I, A t = 1 := fun t ht ↦ by
    rw [hconst_zero A (fun s hs ↦ (((hderiv_pair s hs).2.mul (hpsi_d s hs).cos).add
      ((hderiv_pair s hs).1.mul (hpsi_d s hs).sin)).congr_deriv (by ring)) t ht]
    dsimp only [A]; rw [heta0, hzeta0, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hB_const : ∀ t ∈ I, B t = 0 := fun t ht ↦ by
    rw [hconst_zero B (fun s hs ↦ (((hderiv_pair s hs).1.mul (hpsi_d s hs).cos).sub
      ((hderiv_pair s hs).2.mul (hpsi_d s hs).sin)).congr_deriv (by ring)) t ht]
    dsimp only [B]; rw [heta0, hzeta0]; ring
  have hpolar : ∀ t ∈ I, oscEta c t = Real.cos (oscPsi c J t) ∧
      oscZetaFun J (coordU (c t)) = Real.sin (oscPsi c J t) := fun t ht ↦
    ⟨by linear_combination Real.cos (oscPsi c J t) * hA_const t ht -
        Real.sin (oscPsi c J t) * hB_const t ht -
        oscEta c t * Real.cos_sq_add_sin_sq (oscPsi c J t),
     by linear_combination Real.sin (oscPsi c J t) * hA_const t ht +
        Real.cos (oscPsi c J t) * hB_const t ht -
        oscZetaFun J (coordU (c t)) * Real.cos_sq_add_sin_sq (oscPsi c J t)⟩
  refine ⟨hpsi_d, hpsi0_Ioo, hom_ge, hpolar, fun t ht ↦ ?_⟩
  rw [← coordU_eq_zero_iff (hoff t ht),
    ← hzeta_mono.injOn.eq_iff (coordU_mem_Ioo (c t)) ⟨by linarith [Real.pi_pos], by positivity⟩,
    (hpolar t ht).2, (congrArg (oscZetaFun J) hu0.symm).trans hzeta0]

private lemma apply_zero_le_of_deriv_nonneg {f f' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ x ∈ Set.Icc 0 t, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f' x) :
    f 0 ≤ f t :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hnn x (interior_subset hx)) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

private lemma oscPsi_unbounded_above {c : ℝ → PhaseSpace} {I : Set ℝ} {J : ℝ}
    (hmax : IsMaximalKhOrbit c I) (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain)
    (hdil : ∀ t ∈ I, dilMom (c t) = J) (hang : ∀ t ∈ I, angMom (c t) = 1)
    (h0I : (0 : ℝ) ∈ I) (hs0 : coordS (c 0) = 0) (hJ : |J| < 1 / (2 * Real.sqrt Real.pi))
    (hpsi_d : ∀ t ∈ I, HasDerivAt (oscPsi c J) (oscOmega c J t) t)
    (hom_ge : ∀ t ∈ I, (1 / 2 : ℝ) * Real.exp (-2 * coordS (c t)) ≤ oscOmega c J t)
    (hpolar : ∀ t ∈ I, oscEta c t = Real.cos (oscPsi c J t) ∧
      oscZetaFun J (coordU (c t)) = Real.sin (oscPsi c J t)) :
    ∀ M : ℝ, ∃ t ∈ I, 0 ≤ t ∧ M ≤ oscPsi c J t := by
  by_contra! h_bdd; obtain ⟨M, hM⟩ := h_bdd
  have hIopen := hmax.1; have hIord := hmax.2.1; have horb := hmax.2.2.2.1
  obtain ⟨hJ_half, _, hsp_gt1⟩ := abs_lt_half_and_sq_lt_of_abs_lt_crit hJ
  let psi₀ := oscPsi c J 0
  have hs_deriv : ∀ s ∈ I, HasDerivAt (fun r ↦ coordS (c r))
      (Real.exp (-2 * coordS (c s)) *
        (Real.cos (coordU (c s)) * J + Real.sin (coordU (c s)))) s := fun s hs ↦ by
    have hd := hasDerivAt_coordS horb hs (hoff s hs)
    rwa [coordPs_def, hdil s hs, coordPtheta_def, hang s hs, mul_one] at hd
  have hs_rate_bd : ∀ s ∈ I,
      |Real.exp (-2 * coordS (c s)) * (Real.cos (coordU (c s)) * J + Real.sin (coordU (c s)))| ≤
        4 * oscOmega c J s := fun s hs ↦ by
    obtain ⟨hJ1, hJ2⟩ := abs_lt.1 hJ_half
    obtain ⟨hc1, hc2⟩ := abs_le.1 (Real.abs_cos_le_one (coordU (c s)))
    obtain ⟨hsn1, hsn2⟩ := abs_le.1 (Real.abs_sin_le_one (coordU (c s)))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by nlinarith, by nlinarith⟩ :
      |Real.cos (coordU (c s)) * J + Real.sin (coordU (c s))| ≤ 2) (Real.exp_pos _).le).trans
      (by linarith [hom_ge s hs])
  have hs_bounds : ∀ t ∈ I, 0 ≤ t →
      4 * (psi₀ - M) ≤ coordS (c t) ∧ coordS (c t) ≤ 4 * (M - psi₀) := fun t ht ht0 ↦ by
    have hsub : Set.Icc 0 t ⊆ I := hIord.out h0I ht
    have hlo := apply_zero_le_of_deriv_nonneg (f := fun r ↦ coordS (c r) + 4 * oscPsi c J r) ht0
      (fun s hs ↦ (hs_deriv s (hsub hs)).add ((hpsi_d s (hsub hs)).const_mul 4))
      (fun s hs ↦ by linarith [(abs_le.1 (hs_rate_bd s (hsub hs))).1])
    have hhi := apply_zero_le_of_deriv_nonneg (f := fun r ↦ 4 * oscPsi c J r - coordS (c r)) ht0
      (fun s hs ↦ ((hpsi_d s (hsub hs)).const_mul 4).sub (hs_deriv s (hsub hs)))
      (fun s hs ↦ by linarith [(abs_le.1 (hs_rate_bd s (hsub hs))).2])
    exact ⟨by linarith [hs0, hM t ht ht0], by linarith [hs0, hM t ht ht0]⟩
  let cMin : ℝ := (1 / 2 : ℝ) * Real.exp (-8 * (M - psi₀))
  have hcMin_pos : 0 < cMin := by positivity
  have hbdd : BddAbove I := ⟨max 0 ((M - psi₀) / cMin), fun t ht ↦ by
    by_cases ht0 : 0 ≤ t
    · have hsub : Set.Icc 0 t ⊆ I := hIord.out h0I ht
      have hlin := apply_zero_le_of_deriv_nonneg (f := fun r ↦ oscPsi c J r - cMin * r)
        (f' := fun s ↦ oscOmega c J s - cMin) ht0
        (fun s hs ↦ (hpsi_d s (hsub hs)).sub
          (((hasDerivAt_id s).const_mul cMin).congr_deriv (by ring)))
        (fun s hs ↦ by
          have hexp := Real.exp_le_exp.2
            (by linarith [(hs_bounds s (hsub hs) hs.1).2] : -8 * (M - psi₀) ≤ -2 * coordS (c s))
          dsimp only [cMin]; linarith [hom_ge s (hsub hs)])
      exact le_trans ((le_div_iff₀ hcMin_pos).2 (by linarith [hM t ht ht0])) (le_max_right _ _)
    · exact le_trans (le_of_not_ge ht0) (le_max_left _ _)⟩
  let b := sSup I; have hb_lub : IsLUB I b := isLUB_csSup ⟨0, h0I⟩ hbdd
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hIopen 0 h0I
  have hb_pos : 0 < b := lt_of_lt_of_le (half_pos hr₀_pos) (hb_lub.1 (hr₀_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr₀_pos)]; linarith)))
  have hIco : Set.Ico 0 b ⊆ I := fun t ht ↦
    let ⟨s, hsI, hts⟩ := (lt_csSup_iff hbdd ⟨0, h0I⟩).1 ht.2
    hIord.out h0I hsI ⟨ht.1, hts.le⟩
  have hsc_ge : ∀ t ∈ I, 1 / 4 ≤ Real.sqrt (Real.cos (coordU (c t))) := fun t ht ↦ by
    set u := coordU (c t); by_contra! hsc_lt
    have hcos_pos : 0 < Real.cos u := cos_coordU_pos (c t)
    have hsc_pos : 0 < Real.sqrt (Real.cos u) := Real.sqrt_pos.2 hcos_pos
    have hz_le : |oscZetaFun J u| ≤ 1 := (hpolar t ht).2 ▸ Real.abs_sin_le_one _
    rw [oscZetaFun, abs_div, abs_of_pos hsc_pos, abs_mul,
      abs_of_pos (mul_pos two_pos (Real.sqrt_pos.2 Real.pi_pos)), div_le_one hsc_pos] at hz_le
    obtain ⟨hJ1, hJ2⟩ := abs_lt.1 hJ_half
    obtain ⟨ha1, ha2⟩ := abs_lt.1 (by nlinarith : |J * Real.cos u + Real.sin u| < 1 / 8)
    have hcos_lt : Real.cos u < 1 / 16 := by
      nlinarith [Real.sq_sqrt hcos_pos.le, Real.sqrt_nonneg (Real.cos u)]
    have hs_bd : -(1 / 4) < Real.sin u ∧ Real.sin u < 1 / 4 := ⟨by nlinarith, by nlinarith⟩
    nlinarith [Real.sin_sq_add_cos_sq u]
  let Wq : Set ConfigSpace := configEquivProd.symm ''
    (Set.Icc (4 * (psi₀ - M)) (4 * (M - psi₀)) ×ˢ
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.arctan 16) (Real.arctan 16)))
  let Wp : Set ConfigSpace := configEquivProd.symm ''
    (Set.Icc (-2 : ℝ) 2 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2))
  let K : Set PhaseSpace := chartMap '' (Wq ×ˢ Wp)
  have hW_dom : Wq ×ˢ Wp ⊆
      {w : PhaseSpace | w.1 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by
    rintro ⟨_, _⟩ ⟨⟨⟨_, _, u⟩, ⟨_, _, hu⟩, rfl⟩, _⟩
    exact ⟨by change -(Real.pi / 2) < u; linarith [hu.1, Real.arctan_lt_pi_div_two 16],
      by change u < Real.pi / 2; linarith [hu.2, Real.arctan_lt_pi_div_two 16]⟩
  have hK_comp : IsCompact K :=
    (((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      configEquivProd.symm.continuous).prod
      ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
        configEquivProd.symm.continuous)).image_of_continuousOn
      (contDiffOn_chartMap.continuousOn.mono hW_dom)
  have hK_punc : K ⊆ puncturedDomain := by
    rintro _ ⟨w, hw, rfl⟩
    exact offZAxisDomain_subset_puncturedDomain (chartToPhaseSpace_mem_offZAxisDomain (hW_dom hw))
  have hmem_K : ∀ t ∈ Set.Ico 0 b, c t ∈ K := fun t ht ↦ by
    have htI : t ∈ I := hIco ht; set z := c t
    have hu_mem : coordU z ∈ Set.Icc (-Real.arctan 16) (Real.arctan 16) := by
      have hcos_ge16 : 1 / 16 ≤ Real.cos (coordU z) := by
        nlinarith [Real.sq_sqrt (cos_coordU_pos z).le, hsc_ge t htI]
      have htan_bd : |Real.tan (coordU z)| ≤ 16 := by
        rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos (cos_coordU_pos z),
          div_le_iff₀ (cos_coordU_pos z)]; linarith [Real.abs_sin_le_one (coordU z)]
      rw [← Real.arctan_tan (coordU_mem_Ioo z).1 (coordU_mem_Ioo z).2, ← Real.arctan_neg]
      exact ⟨Real.arctan_mono (abs_le.1 htan_bd).1, Real.arctan_mono (abs_le.1 htan_bd).2⟩
    have hpu_mem : coordPu z ∈ Set.Icc (-2) 2 := by
      have heta_le : |oscEta c t| ≤ 1 := (hpolar t htI).1 ▸ Real.abs_cos_le_one _
      rw [oscEta, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.2 Real.pi_pos)),
        abs_of_nonneg (Real.sqrt_nonneg _)] at heta_le
      have hfac : 1 / 2 ≤ 2 * Real.sqrt Real.pi * Real.sqrt (Real.cos (coordU z)) := by
        nlinarith [hsc_ge t htI]
      have hbd := (mul_le_mul_of_nonneg_right hfac (abs_nonneg _)).trans heta_le
      obtain ⟨hp1, hp2⟩ := abs_le.1 (by linarith : |2 * coordPu z + 1| ≤ 2)
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hJ1, hJ2⟩ := abs_lt.1 hJ_half
    exact ⟨(configEquivProd.symm (coordS z, coordThetaPrincipal z, coordU z),
      configEquivProd.symm (coordPs z, coordPtheta z, coordPu z)),
      ⟨⟨(coordS z, coordThetaPrincipal z, coordU z),
        ⟨hs_bounds t htI ht.1, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, hu_mem⟩, rfl⟩,
       ⟨(coordPs z, coordPtheta z, coordPu z),
        ⟨by rw [coordPs_def, hdil t htI]; exact ⟨by linarith, by linarith⟩,
         by rw [coordPtheta_def, hang t htI]; norm_num, hpu_mem⟩, rfl⟩⟩,
      chartToPhaseSpace_eq_self (hoff t htI)
        (sqrt_planarRadiusSq_mul_cos_coordThetaPrincipal z).symm
        (sqrt_planarRadiusSq_mul_sin_coordThetaPrincipal z).symm⟩
  obtain ⟨l, hlb, hl_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (eventually_notMem_nhdsLT_of_isMaximalKhOrbit hmax hb_lub hK_comp hK_punc)
  exact hl_sub ⟨by linarith [le_max_right 0 l, max_lt hb_pos hlb],
    by linarith [max_lt hb_pos hlb]⟩ (hmem_K ((max 0 l + b) / 2)
      ⟨by linarith [le_max_left 0 l, max_lt hb_pos hlb], by linarith [max_lt hb_pos hlb]⟩)

private lemma sin_sub_sin_eq (a b : ℝ) :
    Real.sin a - Real.sin b = 2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2) := by
  calc Real.sin a - Real.sin b
      = Real.sin ((a + b) / 2 + (a - b) / 2) - Real.sin ((a + b) / 2 - (a - b) / 2) := by
        congr 2 <;> ring
    _ = 2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2) := by
        rw [Real.sin_add, Real.sin_sub]; ring

/-- **Existence of genuine non-degenerate oscillatory $A$-orbits for every subcritical dilational
momentum**: for every $J \in \bigl(-(2\sqrt{\pi})^{-1}, (2\sqrt{\pi})^{-1}\bigr)$, there exists a
maximal zero-energy Kepler-Heisenberg orbit $(c, I)$ avoiding the $z$-axis with
$\mathrm{dilMom}(c(0)) = J$, $\mathrm{angMom}(c(0)) = 1$, consecutive zeros $0 < t_1 < t_2$ of
$z(t)$, and infinitely many equatorial crossings in $I$. -/
theorem exists_oscillatory_aOrbit_with_dilMom {J : ℝ}
    (hJ : |J| < 1 / (2 * Real.sqrt Real.pi)) :
    ∃ (I : Set ℝ) (c : ℝ → PhaseSpace) (t₁ t₂ : ℝ),
      IsMaximalKhOrbit c I ∧ (∀ t ∈ I, keplerHeisenbergH (c t) = 0) ∧
      (∀ t ∈ I, c t ∈ offZAxisDomain) ∧ IsConsecutiveZeros c I 0 t₁ t₂ ∧ IsAOrbit c I ∧
      Set.Infinite {t ∈ I | (c t).1 2 = 0} ∧ dilMom (c 0) = J ∧ angMom (c 0) = 1 := by
  obtain ⟨_, hJ_sq, _⟩ := abs_lt_half_and_sq_lt_of_abs_lt_crit hJ
  have hdisc_pos : 0 < 1 / (4 * Real.pi) - J ^ 2 := sub_pos.2 hJ_sq
  let pu₀ : ℝ := (-1 + Real.sqrt (1 / (4 * Real.pi) - J ^ 2)) / 2
  have hu0_Ioo : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by positivity⟩
  have hz₀_off : chartToPhaseSpace 0 0 0 J 1 pu₀ ∈ offZAxisDomain :=
    chartToPhaseSpace_mem_offZAxisDomain hu0_Ioo
  have hz₀_H : keplerHeisenbergH (chartToPhaseSpace 0 0 0 J 1 pu₀) = 0 := by
    rw [keplerHeisenbergH_eq_zero_iff_coordQuadraticForm hz₀_off,
      coordU_chartToPhaseSpace hu0_Ioo, coordPs_chartToPhaseSpace hu0_Ioo,
      coordPtheta_chartToPhaseSpace hu0_Ioo, coordPu_chartToPhaseSpace hu0_Ioo]
    have hq := cos_mul_coordQuadraticForm (by simp : Real.cos (0 : ℝ) ≠ 0) J 1 pu₀
    rw [Real.cos_zero, Real.sin_zero, one_mul] at hq
    have hpu_sq : (2 * pu₀ + 1) ^ 2 = 1 / (4 * Real.pi) - J ^ 2 := by
      rw [show 2 * pu₀ + 1 = Real.sqrt (1 / (4 * Real.pi) - J ^ 2) by dsimp [pu₀]; ring,
        Real.sq_sqrt hdisc_pos.le]
    linarith
  obtain ⟨I, c, hmax, h0I, hc0⟩ :=
    exists_isMaximalKhOrbit 0 (offZAxisDomain_subset_puncturedDomain hz₀_off)
  have hIord := hmax.2.1; have horb := hmax.2.2.2.1
  have hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0 := fun t ht ↦
    (keplerHeisenbergH_eq_of_isKhOrbitOn horb hIord ht h0I).trans (hc0.symm ▸ hz₀_H)
  have hang : ∀ t ∈ I, angMom (c t) = 1 := fun t ht ↦ by
    rw [angMom_eq_of_isKhOrbitOn horb hIord ht h0I, hc0, ← coordPtheta_def,
      coordPtheta_chartToPhaseSpace hu0_Ioo]
  have hdil : ∀ t ∈ I, dilMom (c t) = J := fun t ht ↦ by
    rw [dilMom_eq_of_zero_energy horb hIord hH ht h0I, hc0, ← coordPs_def,
      coordPs_chartToPhaseSpace hu0_Ioo]
  have hoff : ∀ t ∈ I, c t ∈ offZAxisDomain := fun t ht hR0 ↦ by
    obtain ⟨hx0, hy0⟩ := (planarRadiusSq_eq_zero_iff (c t).1).1 hR0
    have ha := hang t ht; rw [angMom_def, hx0, hy0] at ha; norm_num at ha
  have hpu0_pos : 0 < 2 * coordPu (c 0) + 1 := by
    rw [hc0, coordPu_chartToPhaseSpace hu0_Ioo,
      show 2 * pu₀ + 1 = Real.sqrt (1 / (4 * Real.pi) - J ^ 2) by dsimp [pu₀]; ring]
    exact Real.sqrt_pos.2 hdisc_pos
  obtain ⟨hpsi_d, hpsi₀_Ioo, hom_ge, hpolar, hzero_iff⟩ := oscPhaseLift_identities hmax hH hoff
    hdil hang h0I (hc0 ▸ coordU_chartToPhaseSpace hu0_Ioo) hpu0_pos hJ
  have hunb := oscPsi_unbounded_above hmax hoff hdil hang h0I
    (hc0 ▸ coordS_chartToPhaseSpace hu0_Ioo) hJ hpsi_d hom_ge hpolar
  have hpsi_mono : StrictMonoOn (oscPsi c J) I :=
    strictMonoOn_of_hasDerivWithinAt_pos hIord.convex
      (fun x hx ↦ (hpsi_d x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hpsi_d x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ lt_of_lt_of_le (by positivity) (hom_ge x (interior_subset hx)))
  let psi₀ := oscPsi c J 0
  have hex_psi : ∀ y : ℝ, psi₀ ≤ y → ∃ t ∈ I, 0 ≤ t ∧ oscPsi c J t = y := fun y hy ↦ by
    obtain ⟨T, hTI, hT0, hyT⟩ := hunb y; have hsub : Set.Icc 0 T ⊆ I := hIord.out h0I hTI
    obtain ⟨t, ht_Icc, hpt⟩ := intermediate_value_Icc hT0
      (fun x hx ↦ (hpsi_d x (hsub hx)).continuousAt.continuousWithinAt) ⟨hy, hyT⟩
    exact ⟨t, hsub ht_Icc, ht_Icc.1, hpt⟩
  obtain ⟨t₁, ht₁I, _, hpt₁⟩ := hex_psi (Real.pi - psi₀) (by linarith [hpsi₀_Ioo.2])
  obtain ⟨t₂, ht₂I, _, hpt₂⟩ := hex_psi (2 * Real.pi + psi₀) (by linarith [Real.pi_pos])
  have ht01 : 0 < t₁ := (hpsi_mono.lt_iff_lt h0I ht₁I).1 (by rw [hpt₁]; linarith [hpsi₀_Ioo.2])
  have ht12 : t₁ < t₂ :=
    (hpsi_mono.lt_iff_lt ht₁I ht₂I).1 (by rw [hpt₁, hpt₂]; linarith [hpsi₀_Ioo.1])
  have hne01 : ∀ t ∈ Set.Ioo 0 t₁, (c t).1 2 ≠ 0 := fun t ht hzt ↦ by
    have htI : t ∈ I := hIord.out h0I ht₁I ⟨ht.1.le, ht.2.le⟩
    have hlo := hpsi_mono h0I htI ht.1; have hhi := hpt₁ ▸ hpsi_mono htI ht₁I ht.2
    have hdiff := sin_sub_sin_eq (oscPsi c J t) psi₀
    rw [(hzero_iff t htI).1 hzt, sub_self] at hdiff
    linarith [mul_pos (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi
      (x := (oscPsi c J t - psi₀) / 2) (by linarith) (by linarith [hpsi₀_Ioo.1])))
      (Real.cos_pos_of_mem_Ioo (x := (oscPsi c J t + psi₀) / 2)
        ⟨by linarith [hpsi₀_Ioo.1], by linarith⟩)]
  have hne12 : ∀ t ∈ Set.Ioo t₁ t₂, (c t).1 2 ≠ 0 := fun t ht hzt ↦ by
    have htI : t ∈ I := hIord.out ht₁I ht₂I ⟨ht.1.le, ht.2.le⟩
    have hlo := hpt₁ ▸ hpsi_mono ht₁I htI ht.1; have hhi := hpt₂ ▸ hpsi_mono htI ht₂I ht.2
    have hdiff := sin_sub_sin_eq (oscPsi c J t) psi₀
    rw [(hzero_iff t htI).1 hzt, sub_self] at hdiff
    have hc_neg : Real.cos ((oscPsi c J t + psi₀) / 2) < 0 := by
      rw [show (oscPsi c J t + psi₀) / 2 =
          ((oscPsi c J t + psi₀) / 2 - Real.pi) + Real.pi by ring, Real.cos_add_pi]
      exact neg_lt_zero.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hpsi₀_Ioo.2]⟩)
    linarith [mul_neg_of_pos_of_neg (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi
      (x := (oscPsi c J t - psi₀) / 2) (by linarith [hpsi₀_Ioo.2]) (by linarith))) hc_neg]
  have hconsec : IsConsecutiveZeros c I 0 t₁ t₂ :=
    ⟨h0I, ht₁I, ht₂I, ht01, ht12, (hzero_iff 0 h0I).2 rfl,
      (hzero_iff t₁ ht₁I).2 (by rw [hpt₁, Real.sin_pi_sub]),
      (hzero_iff t₂ ht₂I).2 (by rw [hpt₂, add_comm, Real.sin_add_two_pi]), hne01, hne12⟩
  have hinf : Set.Infinite {t ∈ I | (c t).1 2 = 0} := by
    have hseq : ∀ n : ℕ, ∃ s ∈ I, oscPsi c J s = psi₀ + (n : ℝ) * (2 * Real.pi) := fun n ↦
      let ⟨s, hsI, _, hps⟩ := hex_psi (psi₀ + (n : ℝ) * (2 * Real.pi))
        (le_add_of_nonneg_right (by positivity))
      ⟨s, hsI, hps⟩
    choose s hsI hps using hseq
    refine Set.infinite_of_injective_forall_mem (f := s) (fun m n hmn ↦ ?_) (fun n ↦
      ⟨hsI n, (hzero_iff (s n) (hsI n)).2 (by rw [hps n, Real.sin_add_nat_mul_two_pi])⟩)
    have heq : psi₀ + (m : ℝ) * (2 * Real.pi) = psi₀ + (n : ℝ) * (2 * Real.pi) := by
      rw [← hps m, hmn, hps n]
    exact Nat.cast_injective
      (mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith))
  exact ⟨I, c, t₁, t₂, hmax, hH, hoff, hconsec,
    isAOrbit_of_isConsecutiveZeros hmax hH hoff hconsec, hinf, hdil 0 h0I, hang 0 h0I⟩

/-! ### 4. Concrete Strata Witnesses and Genuine-Orbit Counterexamples -/

private lemma consec_sign_and_maximalDomain {c : ℝ → PhaseSpace} {I : Set ℝ} {t₁ t₂ : ℝ}
    (hmax : IsMaximalKhOrbit c I) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (hconsec : IsConsecutiveZeros c I 0 t₁ t₂) :
    let lam := Real.exp (coordS (c t₂) - coordS (c 0))
    I = maximalDomain 0 t₂ lam ∧ (dilMom (c 0) < 0 ↔ lam < 1) ∧
      (dilMom (c 0) = 0 ↔ lam = 1) ∧ (0 < dilMom (c 0) ↔ 1 < lam) := by
  have hpu := coordPu_eq_of_isConsecutiveZeros hmax.2.2.2.1 hmax.2.1 hH hoff hconsec
  have ht02 := hconsec.2.2.2.1.trans hconsec.2.2.2.2.1
  exact ⟨(eq_pastedCurve_and_maximalDomain hmax hconsec.1 hconsec.2.2.1 ht02 (Real.exp_pos _)
      (endpoint_eq_zAxisRotation_carnotDilation hmax.2.2.2.1 hmax.2.1 hH hoff hconsec)).1,
    dilMom_neg_iff_exp_coordS_lt_one hmax.2.2.2.1 hmax.2.1 hH hoff hconsec.1 hconsec.2.2.1 ht02
      hconsec.2.2.2.2.2.1 hconsec.2.2.2.2.2.2.2.1 hpu,
    dilMom_eq_zero_iff_exp_coordS_eq_one hmax.2.2.2.1 hmax.2.1 hH hoff hconsec.1 hconsec.2.2.1
      ht02 hconsec.2.2.2.2.2.1 hconsec.2.2.2.2.2.2.2.1 hpu,
    dilMom_pos_iff_one_lt_exp_coordS hmax.2.2.2.1 hmax.2.1 hH hoff hconsec.1 hconsec.2.2.1 ht02
      hconsec.2.2.2.2.2.1 hconsec.2.2.2.2.2.2.2.1 hpu⟩

/-- **Existence of a future-collision oscillatory $A$-orbit ($J < 0$, $\lambda < 1$)** with
maximal domain $(-\infty, t_{\mathrm{col}})$ and infinitely many equatorial crossings. -/
theorem exists_future_collision_aOrbit :
    ∃ (I : Set ℝ) (c : ℝ → PhaseSpace) (t₁ t₂ : ℝ),
      IsMaximalKhOrbit c I ∧ (∀ t ∈ I, keplerHeisenbergH (c t) = 0) ∧
      (∀ t ∈ I, c t ∈ offZAxisDomain) ∧ IsConsecutiveZeros c I 0 t₁ t₂ ∧ IsAOrbit c I ∧
      Set.Infinite {t ∈ I | (c t).1 2 = 0} ∧ dilMom (c 0) = -1 / (4 * Real.sqrt Real.pi) ∧
      dilMom (c 0) < 0 ∧ Real.exp (coordS (c t₂) - coordS (c 0)) < 1 ∧
      I = Set.Iio (collisionTime 0 t₂ (Real.exp (coordS (c t₂) - coordS (c 0)))) := by
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  obtain ⟨I, c, t₁, t₂, hmax, hH, hoff, hconsec, haorb, hinf, hdil, _⟩ :=
    exists_oscillatory_aOrbit_with_dilMom (J := -1 / (4 * Real.sqrt Real.pi)) (by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
      exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith))
  obtain ⟨hI_eq, hneg, _, _⟩ := consec_sign_and_maximalDomain hmax hH hoff hconsec
  have hJ_neg : dilMom (c 0) < 0 := hdil ▸ div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact ⟨I, c, t₁, t₂, hmax, hH, hoff, hconsec, haorb, hinf, hdil, hJ_neg, hneg.1 hJ_neg,
    hI_eq.trans (maximalDomain_of_lt_one (hneg.1 hJ_neg))⟩

/-- **Existence of a quasi-periodic oscillatory $A$-orbit ($J = 0$, $\lambda = 1$)** defined on
all of $\mathbb{R}$ with infinitely many equatorial crossings. -/
theorem exists_quasi_periodic_aOrbit :
    ∃ (I : Set ℝ) (c : ℝ → PhaseSpace) (t₁ t₂ : ℝ),
      IsMaximalKhOrbit c I ∧ (∀ t ∈ I, keplerHeisenbergH (c t) = 0) ∧
      (∀ t ∈ I, c t ∈ offZAxisDomain) ∧ IsConsecutiveZeros c I 0 t₁ t₂ ∧ IsAOrbit c I ∧
      Set.Infinite {t ∈ I | (c t).1 2 = 0} ∧ dilMom (c 0) = 0 ∧
      Real.exp (coordS (c t₂) - coordS (c 0)) = 1 ∧ I = Set.univ := by
  obtain ⟨I, c, t₁, t₂, hmax, hH, hoff, hconsec, haorb, hinf, hdil, _⟩ :=
    exists_oscillatory_aOrbit_with_dilMom (J := 0)
      (by rw [abs_zero]; have := Real.sqrt_pos.2 Real.pi_pos; positivity)
  obtain ⟨hI_eq, _, hzero, _⟩ := consec_sign_and_maximalDomain hmax hH hoff hconsec
  exact ⟨I, c, t₁, t₂, hmax, hH, hoff, hconsec, haorb, hinf, hdil, hzero.1 hdil,
    by rwa [hzero.1 hdil, maximalDomain_one] at hI_eq⟩

/-- **Existence of a past-collision oscillatory $A$-orbit ($J > 0$, $\lambda > 1$)** with maximal
domain $(t_{\mathrm{col}}, \infty)$ and infinitely many equatorial crossings. -/
theorem exists_past_collision_aOrbit :
    ∃ (I : Set ℝ) (c : ℝ → PhaseSpace) (t₁ t₂ : ℝ),
      IsMaximalKhOrbit c I ∧ (∀ t ∈ I, keplerHeisenbergH (c t) = 0) ∧
      (∀ t ∈ I, c t ∈ offZAxisDomain) ∧ IsConsecutiveZeros c I 0 t₁ t₂ ∧ IsAOrbit c I ∧
      Set.Infinite {t ∈ I | (c t).1 2 = 0} ∧ dilMom (c 0) = 1 / (4 * Real.sqrt Real.pi) ∧
      0 < dilMom (c 0) ∧ 1 < Real.exp (coordS (c t₂) - coordS (c 0)) ∧
      I = Set.Ioi (collisionTime 0 t₂ (Real.exp (coordS (c t₂) - coordS (c 0)))) := by
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  obtain ⟨I, c, t₁, t₂, hmax, hH, hoff, hconsec, haorb, hinf, hdil, _⟩ :=
    exists_oscillatory_aOrbit_with_dilMom (J := 1 / (4 * Real.sqrt Real.pi)) (by
      rw [abs_of_pos (by positivity)]
      exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith))
  obtain ⟨hI_eq, _, _, hpos⟩ := consec_sign_and_maximalDomain hmax hH hoff hconsec
  have hJ_pos : 0 < dilMom (c 0) := by rw [hdil]; positivity
  exact ⟨I, c, t₁, t₂, hmax, hH, hoff, hconsec, haorb, hinf, hdil, hJ_pos, hpos.1 hJ_pos,
    hI_eq.trans (maximalDomain_of_one_lt (hpos.1 hJ_pos))⟩

/-- **Genuine maximal $A$-orbit counterexample to literal preprint formulas**: there exists a
maximal zero-energy Kepler-Heisenberg orbit $(c, I)$ avoiding the $z$-axis with consecutive zeros
$0 < t_1 < t_2$ of $z(t)$ such that, for $\lambda = \exp(s(t_2) - s(0))$ and
$\varphi = \theta(t_2) - \theta(0)$, both $c(0) \neq \rho_\varphi(\delta_\lambda(c(\tau(0))))$ for
`paperTauLiteral` and, at $t_* = \tau_2(0) \in I$, $c(t_*)$ differs from both
$\rho_\varphi(\delta_\lambda(c(\tau_{\mathrm{fund}}(t_*))))$ and
$\rho_\varphi(\delta_\lambda(c(\tau_2(t_*))))$. -/
theorem main_thm_literal_counterexample :
    ∃ (I : Set ℝ) (c : ℝ → PhaseSpace) (t₁ t₂ : ℝ),
      IsMaximalKhOrbit c I ∧ (∀ t ∈ I, keplerHeisenbergH (c t) = 0) ∧
      (∀ t ∈ I, c t ∈ offZAxisDomain) ∧ IsConsecutiveZeros c I 0 t₁ t₂ ∧
      let lam := Real.exp (coordS (c t₂) - coordS (c 0))
      let phi := angleLift c 0 t₂ - angleLift c 0 0
      let tStar := tauPsi 0 t₂ lam 2 0
      (0 ∈ I ∧ c 0 ≠ zAxisRotation phi (carnotDilation lam (c (paperTauLiteral 0 t₂ lam 0)))) ∧
      (tStar ∈ I ∧
        c tStar ≠ zAxisRotation phi (carnotDilation lam (c (tauFund 0 t₂ lam tStar))) ∧
        c tStar ≠ zAxisRotation phi (carnotDilation lam (c (tauPsi 0 t₂ lam 2 tStar)))) := by
  obtain ⟨I, c, t₁, t₂, hmax, hH, hoff, hconsec, _, _, _, _, hlam_gt, _⟩ :=
    exists_past_collision_aOrbit
  refine ⟨I, c, t₁, t₂, hmax, hH, hoff, hconsec, ?_⟩
  let lam := Real.exp (coordS (c t₂) - coordS (c 0))
  let phi := angleLift c 0 t₂ - angleLift c 0 0; let tStar := tauPsi 0 t₂ lam 2 0
  change (0 ∈ I ∧ c 0 ≠ zAxisRotation phi (carnotDilation lam (c (paperTauLiteral 0 t₂ lam 0)))) ∧
    (tStar ∈ I ∧ c tStar ≠ zAxisRotation phi (carnotDilation lam (c (tauFund 0 t₂ lam tStar))) ∧
      c tStar ≠ zAxisRotation phi (carnotDilation lam (c (tauPsi 0 t₂ lam 2 tStar))))
  have hlam_pos : 0 < lam := Real.exp_pos _; have hlam_gt' : 1 < lam := hlam_gt
  have h0I := hconsec.1; have ht2I := hconsec.2.2.1
  have ht02 := hconsec.2.2.2.1.trans hconsec.2.2.2.2.1
  have hend : c t₂ = zAxisRotation phi (carnotDilation lam (c 0)) :=
    endpoint_eq_zAxisRotation_carnotDilation hmax.2.2.2.1 hmax.2.1 hH hoff hconsec
  obtain ⟨hI_eq, _⟩ := eq_pastedCurve_and_maximalDomain hmax h0I ht2I ht02 hlam_pos hend
  have h0_max : (0 : ℝ) ∈ maximalDomain 0 t₂ lam := hI_eq ▸ h0I
  have hμ0_pos : 0 < koranyiNormFourth (c 0).1 :=
    (koranyiNormFourth_pos_iff (c 0).1).2 ((hmax.2.2.2.1 0 h0I).1)
  have hne0 : c 0 ≠ zAxisRotation phi (carnotDilation lam (c (paperTauLiteral 0 t₂ lam 0))) := by
    rw [paperTauLiteral_eq_tauPsi_floor hlam_pos hlam_gt'.ne' ht02 h0_max, xi_left,
      Int.floor_zero, Int.cast_zero, tauPsi_zero]; intro heq
    have hμ := congrArg (fun z : PhaseSpace ↦ koranyiNormFourth z.1) heq
    rw [koranyiNormFourth_zAxisRotation, koranyiNormFourth_carnotDilation] at hμ
    nlinarith [pow_lt_pow_right₀ hlam_gt' (by norm_num : 0 < 4)]
  have htStar_I : tStar ∈ I := hI_eq.symm ▸ (tauPsi_mem_maximalDomain_iff hlam_pos 2 0).2 h0_max
  have hμ_tStar : koranyiNormFourth (c tStar).1 = lam ^ 8 * koranyiNormFourth (c 0).1 := by
    have hc2 :
        c tStar = zAxisRotation ((2 : ℤ) • phi) (carnotDilation (lam ^ (2 : ℤ)) (c 0)) := by
      simpa [tStar] using
        apply_tauPsi_int_of_isMaximalKhOrbit hmax h0I ht2I ht02 hlam_pos hend h0I 2
    rw [hc2, koranyiNormFourth_zAxisRotation, koranyiNormFourth_carnotDilation, zpow_two]; ring
  have hfund_tStar : tauFund 0 t₂ lam tStar = 0 := by
    rw [tauFund_def, show xi 0 t₂ lam tStar = 2 by
      dsimp [tStar]; rw [xi_tauPsi_eq hlam_pos ht02 h0_max, xi_left, zero_add],
      show ⌊(2 : ℝ)⌋ = (2 : ℤ) by norm_num]
    simpa [tStar] using tauPsi_neg_cancel (t₀ := 0) (t₂ := t₂) hlam_pos 2 0
  have hne_fund :
      c tStar ≠ zAxisRotation phi (carnotDilation lam (c (tauFund 0 t₂ lam tStar))) := by
    rw [hfund_tStar]; intro heq
    have hμ := congrArg (fun z : PhaseSpace ↦ koranyiNormFourth z.1) heq
    rw [hμ_tStar, koranyiNormFourth_zAxisRotation, koranyiNormFourth_carnotDilation] at hμ
    nlinarith [pow_lt_pow_right₀ hlam_gt' (by norm_num : 4 < 8)]
  have hc_shift2 : c (tauPsi 0 t₂ lam 2 tStar) =
      zAxisRotation ((4 : ℤ) • phi) (carnotDilation (lam ^ (4 : ℤ)) (c 0)) := by
    rw [show tauPsi 0 t₂ lam 2 tStar = tauPsi 0 t₂ lam ((4 : ℤ) : ℝ) 0 by
      dsimp [tStar]; rw [tauPsi_add hlam_pos]; norm_num]
    exact apply_tauPsi_int_of_isMaximalKhOrbit hmax h0I ht2I ht02 hlam_pos hend h0I 4
  have hne_posk :
      c tStar ≠ zAxisRotation phi (carnotDilation lam (c (tauPsi 0 t₂ lam 2 tStar))) := by
    intro heq; have hμ := congrArg (fun z : PhaseSpace ↦ koranyiNormFourth z.1) heq
    rw [hμ_tStar, hc_shift2, koranyiNormFourth_zAxisRotation, koranyiNormFourth_carnotDilation,
      koranyiNormFourth_zAxisRotation, koranyiNormFourth_carnotDilation,
      show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast,
      show lam ^ 4 * ((lam ^ 4) ^ 4 * koranyiNormFourth (c 0).1) =
        lam ^ 20 * koranyiNormFourth (c 0).1 by ring] at hμ
    nlinarith [pow_lt_pow_right₀ hlam_gt' (by norm_num : 8 < 20)]
  exact ⟨⟨h0I, hne0⟩, htStar_I, hne_fund, hne_posk⟩

/-- At every zero-energy point $z \in \mathrm{offZAxisDomain}$, the literal coordinate Hamiltonian
`propCoordHLiteral` evaluates to $-e^{-2 s(z)} / (8\pi) \neq 0$. -/
theorem propCoordHLiteral_of_zero_energy {z : PhaseSpace} (hz : z ∈ offZAxisDomain)
    (hH : keplerHeisenbergH z = 0) :
    propCoordHLiteral (coordS z) (coordU z) (coordPs z) (coordPtheta z) (coordPu z) =
      -Real.exp (-2 * coordS z) / (8 * Real.pi) := by
  rw [propCoordHLiteral_def, coordQuadraticForm_eq_of_zero_energy hz hH]; ring

/-- **Zero-energy genuine-orbit counterexample to `propCoordHLiteral`**: at the point
$z = \mathrm{planarRadialOrbit}(\sqrt{\pi}) \in \mathrm{offZAxisDomain}$ on the zero-energy planar
radial $A$-orbit, `keplerHeisenbergH z = 0` whereas `propCoordHLiteral` equals
$-(8\pi)^{-1} \neq 0$. -/
theorem propCoordH_zero_energy_counterexample :
    let z := planarRadialOrbit (Real.sqrt Real.pi)
    z ∈ offZAxisDomain ∧ keplerHeisenbergH z = 0 ∧
      propCoordHLiteral (coordS z) (coordU z) (coordPs z) (coordPtheta z) (coordPu z) =
        -1 / (8 * Real.pi) ∧
      propCoordHLiteral (coordS z) (coordU z) (coordPs z) (coordPtheta z) (coordPu z) ≠
        keplerHeisenbergH z := by
  intro z; have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hz_off := planarRadialOrbit_mem_offZAxisDomain hsp
  have hz_H := keplerHeisenbergH_planarRadialOrbit hsp
  have hs0 : coordS z = 0 := by
    rw [coordS_def, koranyiNormFourth_planarRadialOrbit hsp, div_self hsp.ne', one_pow,
      Real.log_one, mul_zero]
  have hlit : propCoordHLiteral (coordS z) (coordU z) (coordPs z) (coordPtheta z) (coordPu z) =
      -1 / (8 * Real.pi) := by rw [propCoordHLiteral_of_zero_energy hz_off hz_H, hs0]; simp
  exact ⟨hz_off, hz_H, hlit, by
    rw [hlit, hz_H]; exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Real.pi_ne_zero)⟩

/-- **Genuine $A$-orbit counterexample to the intermediate discriminant-root formula**: along an
oscillatory Kepler-Heisenberg $A$-orbit `(c, I)` at an off-equatorial time `t ∈ I`, substituting
$-\tan u\, p_\theta \pm \sqrt{2\tan^2 u\, p_\theta^2 + \frac{1}{4\pi\cos u}}$ into
`jBoundsDiscriminant` gives a nonzero value rather than $0$. -/
theorem jBounds_paper_root_aOrbit_counterexample :
    ∃ (I : Set ℝ) (c : ℝ → PhaseSpace) (t : ℝ),
      IsAOrbit c I ∧ t ∈ I ∧
        let u := coordU (c t)
        let p_theta := coordPtheta (c t)
        let r := Real.sqrt (2 * Real.tan u ^ 2 * p_theta ^ 2 + 1 / (4 * Real.pi * Real.cos u))
        jBoundsDiscriminant u (-Real.tan u * p_theta + r) p_theta ≠ 0 ∧
          jBoundsDiscriminant u (-Real.tan u * p_theta - r) p_theta ≠ 0 := by
  have h0_lt : |(0 : ℝ)| < 1 / (2 * Real.sqrt Real.pi) := by
    rw [abs_zero]; exact div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.2 Real.pi_pos))
  obtain ⟨I, c, t₁, t₂, hmax, _, hoff, hzeros, ha, _, _, hang0⟩ :=
    exists_oscillatory_aOrbit_with_dilMom h0_lt
  obtain ⟨h0I, ht1I, _, ht01, _, _, _, _, hnz01, _⟩ := hzeros
  let t := t₁ / 2
  have ht_Ioo : t ∈ Set.Ioo 0 t₁ := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have htI : t ∈ I := hmax.2.1.out h0I ht1I ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
  have htan_ne : Real.tan (coordU (c t)) ≠ 0 := by
    rw [tan_coordU_eq]
    exact div_ne_zero (mul_ne_zero (by norm_num) (hnz01 t ht_Ioo))
      ((mem_offZAxisDomain_iff (c t)).1 (hoff t htI))
  have hp_ne : coordPtheta (c t) ≠ 0 := by
    rw [coordPtheta_def, angMom_eq_of_isKhOrbitOn hmax.2.2.2.1 hmax.2.1 htI h0I, hang0]
    exact one_ne_zero
  obtain ⟨_, _, hp_disc, hm_disc⟩ :=
    jBoundsDiscriminant_paper_root_ne_zero (cos_coordU_pos (c t)) htan_ne hp_ne
  exact ⟨I, c, t, ha, htI, hp_disc, hm_disc⟩

end Papers.arxiv_1912_12375

end
