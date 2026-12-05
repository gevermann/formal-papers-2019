module

public import PaperLib.Analysis.Sobolev.ComplexInterval.Basic
public import PaperLib.Analysis.Sobolev.ComplexInterval.Poincare
public import PaperLib.Analysis.Sobolev.ComplexInterval.SecondOrder

/-!
# Coupled Wave System with Localized Kelvin–Voigt Damping: Energy Space and Operator

Core functional-analytic definitions for the coupled 1D wave system on `(-1, 1)` with localized
Kelvin–Voigt damping `a = d * 1_{[0, 1]}` from Fathi Hassine and Nadia Souayeh,
*Stability for coupled waves with locally disturbed Kelvin-Voigt damping*
(`arXiv:1909.09838v1`, `main.tex`):

* Intervals `omegaFull := (-1, 1)`, `omegaLeft := (-1, 0)`, `omegaRight := (0, 1)`.
* Subinterval `L²` restriction (`lpRestrictIntervalL`, `lpRestrictLeftL`, `lpRestrictRightL`,
  `norm_sq_lp_omegaFull_eq_add`) and localized damping (`dampingCoeff`, `dampingMulL`,
  `re_inner_dampingMulL_self`).
* Interval `W^{1,2}` integration by parts on `Lp ℂ 2` (`inner_grad_value_add_value_grad`,
  `inner_grad_value_eq_neg_of_right_zero`, `inner_grad_value_eq_neg_of_left_zero`).
* Energy Hilbert space `CoupledWaveSpace c hc` (`toEnergyAmbient`, `inner_eq`, `norm_sq_eq`,
  `energy`, `energy_eq`, `u1CLM`, `v1CLM`, `u2CLM`, `v2CLM`, `conjCL`).
* Generator `coupledWaveOp c hc d` on `coupledWaveDomain c hc d` (`domU2W12`, `domV2W12`,
  `domV1W22`, `domStressSum`, `mkMemDomain`, `re_inner_coupledWaveOp_self`,
  `exists_nonzero_coupledWaveOp_memDomain`).

## Source correspondence

* `arXiv:1909.09838v1` (`main.tex`), Sections 1–2 (Eqs. `(1.2)`, `(2.1)`):
  `dampingCoeff`/`dampingMulL` (`a = d 1_{[0, 1]}`), `CoupledWaveSpace`/`toEnergyAmbient`/`energy`
  (`\mathcal{H}`), `coupledWaveDomain`/`coupledWaveOp`/`re_inner_coupledWaveOp_self`
  (`\mathcal{D}(\mathcal{A})`, `\mathcal{A}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_09838

open Filter _root_.MeasureTheory Set TopologicalSpace TauCeti Sobolev
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Spatial intervals -/

section Intervals
/-- Full spatial domain `(-1, 1) ⊆ ℝ`. -/
abbrev omegaFull : Opens ℝ := ⟨Set.Ioo (-1) 1, isOpen_Ioo⟩

/-- Undamped left subinterval `(-1, 0) ⊆ ℝ`. -/
abbrev omegaLeft : Opens ℝ := ⟨Set.Ioo (-1) 0, isOpen_Ioo⟩

/-- Damped right subinterval `(0, 1) ⊆ ℝ`. -/
abbrev omegaRight : Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩

/-- Underlying open set of `omegaRight`. -/
@[simp] theorem omegaRight_coe : (omegaRight : Set ℝ) = Set.Ioo 0 1 := rfl

end Intervals

/-! ### 2. Subinterval `L²` restriction and localized damping operator -/

section SubintervalAndDamping
/-- Contractive `ℂ`-linear restriction map `L²((a, b); ℂ) →L[ℂ] L²((c, d); ℂ)` for
`Ioo c d ⊆ Ioo a b`. -/
def lpRestrictIntervalL {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    Lp ℂ 2 (volume.restrict (Ioo a b)) →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo c d)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((Lp.memLp f).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl)).toLp f
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        exact (Lp.coeFn_add f g).filter_mono
          (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl))
      map_smul' := fun z f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        exact (Lp.coeFn_smul z f).filter_mono
          (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl)) }
    1
    fun f ↦ by
      rw [one_mul]
      change ‖((Lp.memLp f).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl)).toLp f‖ ≤ ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl))

/-- Almost everywhere on `(c, d)`, `lpRestrictIntervalL hac hdb f` equals `f`. -/
theorem lpRestrictIntervalL_apply_ae {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (f : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    (lpRestrictIntervalL hac hdb f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo c d)] f :=
  MemLp.coeFn_toLp
    ((Lp.memLp f).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl))

/-- Restriction to a subinterval does not increase the `L²` norm. -/
theorem norm_lpRestrictIntervalL_le {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (f : Lp ℂ 2 (volume.restrict (Ioo a b))) : ‖lpRestrictIntervalL hac hdb f‖ ≤ ‖f‖ := by
  have hop : ‖lpRestrictIntervalL hac hdb‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  simpa only [one_mul] using (lpRestrictIntervalL hac hdb).le_of_opNorm_le hop f

/-- `L²` restriction from `omegaFull = (-1, 1)` to `omegaLeft = (-1, 0)`. -/
def lpRestrictLeftL :
    Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (omegaLeft : Set ℝ)) :=
  lpRestrictIntervalL (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num)

/-- `L²` restriction from `omegaFull = (-1, 1)` to `omegaRight = (0, 1)`. -/
def lpRestrictRightL :
    Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (omegaRight : Set ℝ)) :=
  lpRestrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl

/-- Almost everywhere on `(-1, 0)`, `lpRestrictLeftL f` agrees with `f`. -/
theorem lpRestrictLeftL_apply_ae (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (lpRestrictLeftL f : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] f :=
  lpRestrictIntervalL_apply_ae _ _ f

/-- Almost everywhere on `(0, 1)`, `lpRestrictRightL f` agrees with `f`. -/
theorem lpRestrictRightL_apply_ae (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (lpRestrictRightL f : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] f :=
  lpRestrictIntervalL_apply_ae _ _ f

/-- Norm contraction for restriction to `(-1, 0)`. -/
theorem norm_lpRestrictLeftL_le (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ‖lpRestrictLeftL f‖ ≤ ‖f‖ := norm_lpRestrictIntervalL_le _ _ f

/-- Norm contraction for restriction to `(0, 1)`. -/
theorem norm_lpRestrictRightL_le (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ‖lpRestrictRightL f‖ ≤ ‖f‖ := norm_lpRestrictIntervalL_le _ _ f

private lemma setIntegral_Ioo_full_eq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (hg : IntegrableOn g (Ioo (-1 : ℝ) 1) volume) :
    ∫ x in Ioo (-1 : ℝ) 1, g x =
      (∫ x in Ioo (-1 : ℝ) 0, g x) + ∫ x in Ioo (0 : ℝ) 1, g x := by
  have hg_ioc : IntegrableOn g (Ioc (-1 : ℝ) 1) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact hg
  have hunion : Ioc (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 = Ioc (-1 : ℝ) 1 :=
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← hunion]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hg_ioc.mono_set (Ioc_subset_Ioc_right (by norm_num)))
    (hg_ioc.mono_set (Ioc_subset_Ioc_left (by norm_num)))

private lemma lp_integral_norm_sq_eq {S : Set ℝ} (f : Lp ℂ 2 (volume.restrict S)) :
    ∫ x in S, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Squared `L²` norm on `(-1, 1)` splits into the sum of squared `L²` norms on `(-1, 0)` and
`(0, 1)`. -/
theorem norm_sq_lp_omegaFull_eq_add (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ‖f‖ ^ 2 = ‖lpRestrictLeftL f‖ ^ 2 + ‖lpRestrictRightL f‖ ^ 2 := by
  have hfull : ∫ x in Ioo (-1 : ℝ) 1, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := lp_integral_norm_sq_eq f
  have hleft : ∫ x in Ioo (-1 : ℝ) 0, ‖lpRestrictLeftL f x‖ ^ 2 = ‖lpRestrictLeftL f‖ ^ 2 :=
    lp_integral_norm_sq_eq (lpRestrictLeftL f)
  have hright : ∫ x in Ioo (0 : ℝ) 1, ‖lpRestrictRightL f x‖ ^ 2 = ‖lpRestrictRightL f‖ ^ 2 :=
    lp_integral_norm_sq_eq (lpRestrictRightL f)
  have hint : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    (Lp.memLp f).norm.integrable_sq
  have hL : ∫ x in Ioo (-1 : ℝ) 0, ‖lpRestrictLeftL f x‖ ^ 2 = ∫ x in Ioo (-1 : ℝ) 0, ‖f x‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [lpRestrictLeftL_apply_ae f] with x hx; rw [hx])
  have hR : ∫ x in Ioo (0 : ℝ) 1, ‖lpRestrictRightL f x‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, ‖f x‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [lpRestrictRightL_apply_ae f] with x hx; rw [hx])
  rw [← hfull, ← hleft, ← hright, hL, hR]
  exact setIntegral_Ioo_full_eq_add (fun x ↦ ‖f x‖ ^ 2) hint

/-- Piecewise Kelvin–Voigt damping coefficient `a(x) = d · 1_{[0, 1]}(x)`. -/
def dampingCoeff (d : ℝ) (x : ℝ) : ℂ :=
  if 0 ≤ x ∧ x ≤ 1 then (d : ℂ) else 0

/-- Definitional unfolding of `dampingCoeff`. -/
theorem dampingCoeff_def (d x : ℝ) :
    dampingCoeff d x = if 0 ≤ x ∧ x ≤ 1 then (d : ℂ) else 0 := rfl

@[simp, grind =]
theorem dampingCoeff_of_mem_Icc {d x : ℝ} (hx : x ∈ Icc 0 1) :
    dampingCoeff d x = (d : ℂ) := by
  simp [dampingCoeff_def, hx.1, hx.2]

@[simp, grind =]
theorem dampingCoeff_of_notMem_Icc {d x : ℝ} (hx : x ∉ Icc 0 1) :
    dampingCoeff d x = 0 := by
  simp [dampingCoeff_def, show ¬(0 ≤ x ∧ x ≤ 1) from hx]

/-- Multiplication by the localized Kelvin–Voigt damping coefficient `a = d · 1_{[0, 1]}` as a
bounded `ℂ`-linear operator on `L²((-1, 1); ℂ)`. -/
def dampingMulL (d : ℝ) :
    Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (d : ℂ) •
          ((Lp.memLp f).indicator measurableSet_Icc.nullMeasurableSet).toLp
            ((Icc (0 : ℝ) 1).indicator (f : ℝ → ℂ))
      map_add' := fun f g ↦ by
        rw [← smul_add]
        congr 1
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [Pi.add_apply]
        by_cases hmem : x ∈ Icc (0 : ℝ) 1
        · simp only [Set.indicator_of_mem hmem, hx, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hmem, add_zero]
      map_smul' := fun z f ↦ by
        rw [RingHom.id_apply, smul_comm]
        congr 1
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul z f] with x hx
        rw [Pi.smul_apply]
        by_cases hmem : x ∈ Icc (0 : ℝ) 1
        · simp only [Set.indicator_of_mem hmem, hx, Pi.smul_apply]
        · simp only [Set.indicator_of_notMem hmem, smul_zero] }
    |d|
    fun f ↦ by
      have hle : ‖((Lp.memLp f).indicator measurableSet_Icc.nullMeasurableSet).toLp
          ((Icc (0 : ℝ) 1).indicator (f : ℝ → ℂ))‖ ≤ ‖f‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [MemLp.coeFn_toLp
          ((Lp.memLp f).indicator measurableSet_Icc.nullMeasurableSet)] with x hx
        rw [hx]
        by_cases hmem : x ∈ Icc (0 : ℝ) 1
        · simp [Set.indicator_of_mem hmem]
        · simp [Set.indicator_of_notMem hmem, norm_nonneg]
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, Complex.norm_real,
        Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hle (abs_nonneg d)

/-- Almost everywhere on `(-1, 1)`, `dampingMulL d f` equals `dampingCoeff d x * f x`. -/
theorem dampingMulL_apply_ae (d : ℝ) (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (dampingMulL d f : ℝ → ℂ) =ᵐ[volume.restrict (omegaFull : Set ℝ)]
      fun x ↦ dampingCoeff d x * f x := by
  have hdef : dampingMulL d f =
      (d : ℂ) •
        ((Lp.memLp f).indicator measurableSet_Icc.nullMeasurableSet).toLp
          ((Icc (0 : ℝ) 1).indicator (f : ℝ → ℂ)) := rfl
  rw [hdef]
  filter_upwards [Lp.coeFn_smul (d : ℂ)
      (((Lp.memLp f).indicator measurableSet_Icc.nullMeasurableSet).toLp
        ((Icc (0 : ℝ) 1).indicator (f : ℝ → ℂ))),
    MemLp.coeFn_toLp ((Lp.memLp f).indicator measurableSet_Icc.nullMeasurableSet)]
    with x hsm hind
  rw [hsm, Pi.smul_apply, smul_eq_mul, hind]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · simp [Set.indicator_of_mem hx, dampingCoeff_of_mem_Icc hx]
  · simp [Set.indicator_of_notMem hx, dampingCoeff_of_notMem_Icc hx]

/-- Almost everywhere on `(-1, 0)`, `dampingMulL d f` vanishes. -/
theorem dampingMulL_apply_ae_left (d : ℝ) (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (dampingMulL d f : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] 0 := by
  have hmono : ae (volume.restrict (omegaLeft : Set ℝ)) ≤
      ae (volume.restrict (omegaFull : Set ℝ)) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl)
  filter_upwards [(dampingMulL_apply_ae d f).filter_mono hmono,
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  have hnot : x ∉ Icc (0 : ℝ) 1 := fun hm ↦ not_le_of_gt hxI.2 hm.1
  rw [hx, dampingCoeff_of_notMem_Icc hnot, zero_mul, Pi.zero_apply]

/-- Almost everywhere on `(0, 1)`, `dampingMulL d f` equals `d * f`. -/
theorem dampingMulL_apply_ae_right (d : ℝ) (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (dampingMulL d f : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)]
      fun x ↦ (d : ℂ) * f x := by
  have hmono : ae (volume.restrict (omegaRight : Set ℝ)) ≤
      ae (volume.restrict (omegaFull : Set ℝ)) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)
  filter_upwards [(dampingMulL_apply_ae d f).filter_mono hmono,
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [hx, dampingCoeff_of_mem_Icc (Ioo_subset_Icc_self hxI)]

/-- Pointwise inner product of `f` with `dampingMulL d g` on `(-1, 1)` equals `d` times the
inner product of the restrictions to `(0, 1)`. -/
theorem inner_dampingMulL_right (d : ℝ)
    (f g : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ⟪f, dampingMulL d g⟫_ℂ = (d : ℂ) * ⟪lpRestrictRightL f, lpRestrictRightL g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hint : IntegrableOn (fun x ↦ ⟪f x, dampingMulL d g x⟫_ℂ) (Ioo (-1 : ℝ) 1) volume :=
    L2.integrable_inner f (dampingMulL d g)
  change ∫ x in Ioo (-1 : ℝ) 1, ⟪f x, dampingMulL d g x⟫_ℂ =
    (d : ℂ) * ∫ x in Ioo (0 : ℝ) 1, ⟪lpRestrictRightL f x, lpRestrictRightL g x⟫_ℂ
  rw [setIntegral_Ioo_full_eq_add _ hint]
  have hL : ∫ x in Ioo (-1 : ℝ) 0, ⟪f x, dampingMulL d g x⟫_ℂ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [dampingMulL_apply_ae_left d g] with x hx
    rw [hx, Pi.zero_apply, inner_zero_right]
  have hR : ∫ x in Ioo (0 : ℝ) 1, ⟪f x, dampingMulL d g x⟫_ℂ =
      (d : ℂ) * ∫ x in Ioo (0 : ℝ) 1, ⟪lpRestrictRightL f x, lpRestrictRightL g x⟫_ℂ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [dampingMulL_apply_ae_right d g, lpRestrictRightL_apply_ae f,
      lpRestrictRightL_apply_ae g] with x hdg hf hg
    rw [hdg, hf, hg, ← smul_eq_mul, ← inner_smul_right, smul_eq_mul]
  rw [hL, zero_add, hR]

/-- Pointwise inner product of `dampingMulL d f` with `g` on `(-1, 1)` equals `d` times the
inner product of the restrictions to `(0, 1)`. -/
theorem inner_dampingMulL_left (d : ℝ)
    (f g : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ⟪dampingMulL d f, g⟫_ℂ = (d : ℂ) * ⟪lpRestrictRightL f, lpRestrictRightL g⟫_ℂ := by
  rw [← inner_conj_symm, inner_dampingMulL_right, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- Operator norm bound `‖dampingMulL d f‖ ≤ |d| * ‖f‖`. -/
theorem norm_dampingMulL_apply_le (d : ℝ) (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ‖dampingMulL d f‖ ≤ |d| * ‖f‖ :=
  (LinearMap.mkContinuous_norm_le _ (abs_nonneg d) _ |> fun h ↦
    (dampingMulL d).le_of_opNorm_le h f)

/-- Real part of `⟪f, dampingMulL d f⟫_ℂ` equals `d * ‖lpRestrictRightL f‖ ^ 2`. -/
theorem re_inner_dampingMulL_self (d : ℝ) (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (⟪f, dampingMulL d f⟫_ℂ).re = d * ‖lpRestrictRightL f‖ ^ 2 := by
  rw [inner_dampingMulL_right, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Real part of `⟪dampingMulL d f, f⟫_ℂ` equals `d * ‖lpRestrictRightL f‖ ^ 2`. -/
theorem re_inner_dampingMulL_left_self (d : ℝ)
    (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (⟪dampingMulL d f, f⟫_ℂ).re = d * ‖lpRestrictRightL f‖ ^ 2 := by
  rw [inner_dampingMulL_left, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)]

end SubintervalAndDamping

/-! ### 3. Interval `W^{1,2}` integration by parts on `L²` -/

section IntegrationByParts
/-- **Sesquilinear `W^{1,2}` integration by parts on `(a, b)`** (`a < b`) in `L²` inner product
form: `⟪grad u, value v⟫_ℂ + ⟪value u, grad v⟫_ℂ = star (u(b)) * v(b) - star (u(a)) * v(a)`. -/
theorem inner_grad_value_add_value_grad {a b : ℝ} (hab : a < b)
    (u v : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    ⟪W12Complex.grad u, W12Complex.value v⟫_ℂ + ⟪W12Complex.value u, W12Complex.grad v⟫_ℂ =
      star (W12Complex.intervalRepresentative hab u ⟨b, right_mem_Icc.2 hab.le⟩) *
          W12Complex.intervalRepresentative hab v ⟨b, right_mem_Icc.2 hab.le⟩ -
        star (W12Complex.intervalRepresentative hab u ⟨a, left_mem_Icc.2 hab.le⟩) *
          W12Complex.intervalRepresentative hab v ⟨a, left_mem_Icc.2 hab.le⟩ := by
  let uf : ℝ → ℂ := fun t ↦ W12Complex.intervalRepresentative hab u (projIcc a b hab.le t)
  let vf : ℝ → ℂ := fun t ↦ W12Complex.intervalRepresentative hab v (projIcc a b hab.le t)
  have huf : IsInH1Interval a b uf := W12Complex.isInH1Interval_intervalRepresentative hab u
  have hvf : IsInH1Interval a b vf := W12Complex.isInH1Interval_intervalRepresentative hab v
  have hibp := integral_deriv_mul_star_add_mul_deriv_star hab.le hvf huf
  have h1 : ⟪W12Complex.grad u, W12Complex.value v⟫_ℂ = ∫ t in a..b, vf t * star (deriv uf t) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W12Complex.grad_ae_eq_deriv_intervalRepresentative hab u,
      W12Complex.value_ae_eq_intervalRepresentative hab v] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, Complex.star_def, mul_comm]
  have h2 : ⟪W12Complex.value u, W12Complex.grad v⟫_ℂ = ∫ t in a..b, deriv vf t * star (uf t) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W12Complex.value_ae_eq_intervalRepresentative hab u,
      W12Complex.grad_ae_eq_deriv_intervalRepresentative hab v] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [h1, h2, add_comm, hibp]
  simp only [uf, vf, projIcc_of_mem hab.le (right_mem_Icc.2 hab.le),
    projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), mul_comm]

/-- Integration by parts with vanishing right trace when `v ∈ W^{1,2}_0(a, b; ℂ)`. -/
theorem inner_grad_value_eq_neg_of_right_zero {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩)
    {v : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩}
    (hv : v ∈ w12ZeroSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩) :
    ⟪W12Complex.grad u, W12Complex.value v⟫_ℂ = -⟪W12Complex.value u, W12Complex.grad v⟫_ℂ := by
  have htr := (W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL hab v).1 hv
  have hva : W12Complex.intervalRepresentative hab v ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    simpa [W12Complex.intervalTraceL_apply] using congrArg Prod.fst htr
  have hvb : W12Complex.intervalRepresentative hab v ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
    simpa [W12Complex.intervalTraceL_apply] using congrArg Prod.snd htr
  have hsum := inner_grad_value_add_value_grad hab u v
  rw [hva, hvb, mul_zero, mul_zero, sub_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Integration by parts with vanishing left trace when `u ∈ W^{1,2}_0(a, b; ℂ)`. -/
theorem inner_grad_value_eq_neg_of_left_zero {a b : ℝ} (hab : a < b)
    {u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩}
    (hu : u ∈ w12ZeroSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩)
    (v : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    ⟪W12Complex.grad u, W12Complex.value v⟫_ℂ = -⟪W12Complex.value u, W12Complex.grad v⟫_ℂ := by
  have htr := (W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL hab u).1 hu
  have hua : W12Complex.intervalRepresentative hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    simpa [W12Complex.intervalTraceL_apply] using congrArg Prod.fst htr
  have hub : W12Complex.intervalRepresentative hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
    simpa [W12Complex.intervalTraceL_apply] using congrArg Prod.snd htr
  have hsum := inner_grad_value_add_value_grad hab u v
  rw [hua, hub, star_zero, zero_mul, zero_mul, sub_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Second-order integration by parts against `v ∈ W^{1,2}_0(a, b; ℂ)`:
`⟪u_{xx}, v⟫_ℂ = -⟪u_x, v_x⟫_ℂ`. -/
theorem inner_secondDeriv_value_eq_neg_of_right_zero {a b : ℝ} (hab : a < b)
    (u : W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩)
    {v : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩}
    (hv : v ∈ w12ZeroSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩) :
    ⟪W22Complex.secondDeriv u, W12Complex.value v⟫_ℂ =
      -⟪W12Complex.grad (W22Complex.lowerOrder u), W12Complex.grad v⟫_ℂ := by
  rw [← W22Complex.grad_derivW12L a b u,
    inner_grad_value_eq_neg_of_right_zero hab (W22Complex.derivW12L a b u) hv,
    W22Complex.value_derivW12L]

end IntegrationByParts

/-! ### 4. Energy Hilbert space `CoupledWaveSpace` -/

section EnergySpace
/-- Ambient `L²` product space carrying the energy inner product of `CoupledWaveSpace`. -/
abbrev EnergyAmbient : Type :=
  WithLp 2
    (WithLp 2 (Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) ×
        Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) ×
      WithLp 2 (Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) ×
        Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))))

/-- Energy Hilbert space `H = (H¹₀(-1, 1))² × (L²(-1, 1))²` equipped with the weighted energy
norm `‖(u¹, v¹, u², v²)‖² = ‖u¹_x‖² + c ‖v¹_x‖² + ‖u²‖² + ‖v²‖²`. -/
@[ext]
structure CoupledWaveSpace (c : ℝ) (hc : 0 < c) : Type where
  /-- First displacement component `u¹ ∈ W^{1,2}_0(-1, 1; ℂ)`. -/
  u1 : w12ZeroSubmodule volume omegaFull
  /-- Second displacement component `v¹ ∈ W^{1,2}_0(-1, 1; ℂ)`. -/
  v1 : w12ZeroSubmodule volume omegaFull
  /-- First velocity component `u² ∈ L²(-1, 1; ℂ)`. -/
  u2 : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))
  /-- Second velocity component `v² ∈ L²(-1, 1; ℂ)`. -/
  v2 : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))

section Algebraic
variable {c : ℝ} {hc : 0 < c}

instance : Zero (CoupledWaveSpace c hc) := ⟨⟨0, 0, 0, 0⟩⟩

instance : Add (CoupledWaveSpace c hc) :=
  ⟨fun U V ↦ ⟨U.u1 + V.u1, U.v1 + V.v1, U.u2 + V.u2, U.v2 + V.v2⟩⟩

instance : Neg (CoupledWaveSpace c hc) :=
  ⟨fun U ↦ ⟨-U.u1, -U.v1, -U.u2, -U.v2⟩⟩

instance : Sub (CoupledWaveSpace c hc) :=
  ⟨fun U V ↦ ⟨U.u1 - V.u1, U.v1 - V.v1, U.u2 - V.u2, U.v2 - V.v2⟩⟩

instance : SMul ℂ (CoupledWaveSpace c hc) :=
  ⟨fun z U ↦ ⟨z • U.u1, z • U.v1, z • U.u2, z • U.v2⟩⟩

@[simp, grind =] theorem u1_zero : (0 : CoupledWaveSpace c hc).u1 = 0 := rfl
@[simp, grind =] theorem v1_zero : (0 : CoupledWaveSpace c hc).v1 = 0 := rfl
@[simp, grind =] theorem u2_zero : (0 : CoupledWaveSpace c hc).u2 = 0 := rfl
@[simp, grind =] theorem v2_zero : (0 : CoupledWaveSpace c hc).v2 = 0 := rfl

@[simp, grind =] theorem u1_add (U V : CoupledWaveSpace c hc) : (U + V).u1 = U.u1 + V.u1 := rfl
@[simp, grind =] theorem v1_add (U V : CoupledWaveSpace c hc) : (U + V).v1 = U.v1 + V.v1 := rfl
@[simp, grind =] theorem u2_add (U V : CoupledWaveSpace c hc) : (U + V).u2 = U.u2 + V.u2 := rfl
@[simp, grind =] theorem v2_add (U V : CoupledWaveSpace c hc) : (U + V).v2 = U.v2 + V.v2 := rfl

@[simp, grind =] theorem u1_sub (U V : CoupledWaveSpace c hc) : (U - V).u1 = U.u1 - V.u1 := rfl
@[simp, grind =] theorem v1_sub (U V : CoupledWaveSpace c hc) : (U - V).v1 = U.v1 - V.v1 := rfl
@[simp, grind =] theorem u2_sub (U V : CoupledWaveSpace c hc) : (U - V).u2 = U.u2 - V.u2 := rfl
@[simp, grind =] theorem v2_sub (U V : CoupledWaveSpace c hc) : (U - V).v2 = U.v2 - V.v2 := rfl

@[simp, grind =] theorem u1_neg (U : CoupledWaveSpace c hc) : (-U).u1 = -U.u1 := rfl
@[simp, grind =] theorem v1_neg (U : CoupledWaveSpace c hc) : (-U).v1 = -U.v1 := rfl
@[simp, grind =] theorem u2_neg (U : CoupledWaveSpace c hc) : (-U).u2 = -U.u2 := rfl
@[simp, grind =] theorem v2_neg (U : CoupledWaveSpace c hc) : (-U).v2 = -U.v2 := rfl

@[simp, grind =] theorem u1_smul (z : ℂ) (U : CoupledWaveSpace c hc) : (z • U).u1 = z • U.u1 := rfl
@[simp, grind =] theorem v1_smul (z : ℂ) (U : CoupledWaveSpace c hc) : (z • U).v1 = z • U.v1 := rfl
@[simp, grind =] theorem u2_smul (z : ℂ) (U : CoupledWaveSpace c hc) : (z • U).u2 = z • U.u2 := rfl
@[simp, grind =] theorem v2_smul (z : ℂ) (U : CoupledWaveSpace c hc) : (z • U).v2 = z • U.v2 := rfl

instance : AddCommGroup (CoupledWaveSpace c hc) where
  add_assoc _ _ _ := by apply CoupledWaveSpace.ext <;> simp [add_assoc]
  zero_add _ := by apply CoupledWaveSpace.ext <;> simp
  add_zero _ := by apply CoupledWaveSpace.ext <;> simp
  neg_add_cancel _ := by apply CoupledWaveSpace.ext <;> simp
  add_comm _ _ := by apply CoupledWaveSpace.ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by apply CoupledWaveSpace.ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (CoupledWaveSpace c hc) where
  one_smul _ := by apply CoupledWaveSpace.ext <;> simp
  mul_smul _ _ _ := by apply CoupledWaveSpace.ext <;> simp [mul_smul]
  smul_zero _ := by apply CoupledWaveSpace.ext <;> simp
  smul_add _ _ _ := by apply CoupledWaveSpace.ext <;> simp [smul_add]
  add_smul _ _ _ := by apply CoupledWaveSpace.ext <;> simp [add_smul]
  zero_smul _ := by apply CoupledWaveSpace.ext <;> simp

end Algebraic

private lemma w12Zero_eq_zero_of_grad_eq_zero {u : w12ZeroSubmodule volume omegaFull}
    (hg : W12Complex.grad u.1 = 0) : u = 0 := by
  have hp := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
    (a := -1) (b := 1) (by norm_num) u.2
  rw [hg, norm_zero, mul_zero, norm_le_zero_iff] at hp
  exact Subtype.ext (W12Complex.ext_value (by simpa [← W12Complex.valueL_apply] using hp))

/-- Linear embedding of `CoupledWaveSpace c hc` into `EnergyAmbient`. -/
def toEnergyAmbientL (c : ℝ) (hc : 0 < c) : CoupledWaveSpace c hc →ₗ[ℂ] EnergyAmbient where
  toFun U := WithLp.toLp 2
    (WithLp.toLp 2 (W12Complex.grad U.u1.1, (Real.sqrt c : ℂ) • W12Complex.grad U.v1.1),
      WithLp.toLp 2 (U.u2, U.v2))
  map_add' U V := by
    simp only [u1_add, v1_add, u2_add, v2_add, Submodule.coe_add, ← W12Complex.gradL_apply,
      map_add, smul_add]
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_add, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨rfl, rfl⟩
  map_smul' z U := by
    simp only [RingHom.id_apply, u1_smul, v1_smul, u2_smul, v2_smul, SetLike.val_smul,
      ← W12Complex.gradL_apply, map_smul, smul_comm (Real.sqrt c : ℂ) z]
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_smul, Prod.smul_mk, Prod.mk.injEq]
    exact ⟨rfl, rfl⟩

/-- `toEnergyAmbientL c hc` is injective by Dirichlet Poincaré on `(-1, 1)` and `0 < c`. -/
theorem toEnergyAmbientL_injective (c : ℝ) (hc : 0 < c) :
    Function.Injective (toEnergyAmbientL c hc) := by
  rw [injective_iff_map_eq_zero]
  intro U hU
  have hfst : WithLp.toLp 2
      (W12Complex.grad U.u1.1, (Real.sqrt c : ℂ) • W12Complex.grad U.v1.1) = 0 :=
    congrArg (fun p : EnergyAmbient ↦ p.fst) hU
  have hsnd : WithLp.toLp 2 (U.u2, U.v2) = 0 :=
    congrArg (fun p : EnergyAmbient ↦ p.snd) hU
  have hu1_g : W12Complex.grad U.u1.1 = 0 :=
    congrArg (fun p ↦ p.fst) hfst
  have hv1_sg : (Real.sqrt c : ℂ) • W12Complex.grad U.v1.1 = 0 :=
    congrArg (fun p ↦ p.snd) hfst
  have hsqrt : (Real.sqrt c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  have hv1_g : W12Complex.grad U.v1.1 = 0 := (smul_eq_zero.mp hv1_sg).resolve_left hsqrt
  have hu2 : U.u2 = 0 := congrArg (fun p ↦ p.fst) hsnd
  have hv2 : U.v2 = 0 := congrArg (fun p ↦ p.snd) hsnd
  exact CoupledWaveSpace.ext (w12Zero_eq_zero_of_grad_eq_zero hu1_g)
    (w12Zero_eq_zero_of_grad_eq_zero hv1_g) hu2 hv2

/-- Inner product core on `CoupledWaveSpace c hc` induced from `toEnergyAmbientL`. -/
@[instance_reducible]
def innerCore (c : ℝ) (hc : 0 < c) : InnerProductSpace.Core ℂ (CoupledWaveSpace c hc) where
  inner U V := ⟪toEnergyAmbientL c hc U, toEnergyAmbientL c hc V⟫_ℂ
  conj_inner_symm U V := inner_conj_symm _ _
  re_inner_nonneg U := inner_self_nonneg
  add_left U V W := by rw [map_add, inner_add_left]
  smul_left U V z := by rw [map_smul, inner_smul_left]
  definite U h :=
    toEnergyAmbientL_injective c hc
      ((inner_self_eq_zero (𝕜 := ℂ)).mp h |>.trans (map_zero _).symm)

instance (c : ℝ) (hc : 0 < c) : NormedAddCommGroup (CoupledWaveSpace c hc) :=
  (innerCore c hc).toNormedAddCommGroup

instance (c : ℝ) (hc : 0 < c) : InnerProductSpace ℂ (CoupledWaveSpace c hc) :=
  InnerProductSpace.ofCore (innerCore c hc).toCore

/-- Linear isometry embedding `CoupledWaveSpace c hc →ₗᵢ[ℂ] EnergyAmbient`. -/
def toEnergyAmbient (c : ℝ) (hc : 0 < c) : CoupledWaveSpace c hc →ₗᵢ[ℂ] EnergyAmbient where
  toLinearMap := toEnergyAmbientL c hc
  norm_map' U := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl

@[simp, grind =]
theorem toEnergyAmbient_apply {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    toEnergyAmbient c hc U = toEnergyAmbientL c hc U := rfl

/-- Exact energy inner product formula on `CoupledWaveSpace c hc`. -/
theorem inner_eq {c : ℝ} {hc : 0 < c} (U V : CoupledWaveSpace c hc) :
    ⟪U, V⟫_ℂ =
      ⟪W12Complex.grad U.u1.1, W12Complex.grad V.u1.1⟫_ℂ +
        (c : ℂ) * ⟪W12Complex.grad U.v1.1, W12Complex.grad V.v1.1⟫_ℂ +
        ⟪U.u2, V.u2⟫_ℂ + ⟪U.v2, V.v2⟫_ℂ := by
  change ⟪toEnergyAmbientL c hc U, toEnergyAmbientL c hc V⟫_ℂ = _
  simp only [toEnergyAmbientL, LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_inner_apply]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  ring

/-- Exact squared energy norm identity on `CoupledWaveSpace c hc`. -/
theorem norm_sq_eq {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    ‖U‖ ^ 2 =
      ‖W12Complex.grad U.u1.1‖ ^ 2 + c * ‖W12Complex.grad U.v1.1‖ ^ 2 +
        ‖U.u2‖ ^ 2 + ‖U.v2‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq]
  simp only [map_add, RCLike.re_to_complex, Complex.re_ofReal_mul]
  simp only [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Physical energy functional `E(U) = (1 / 2) ‖U‖²` on `CoupledWaveSpace c hc`. -/
def energy {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) : ℝ :=
  (1 / 2 : ℝ) * ‖U‖ ^ 2

/-- Definitional unfolding of `energy`. -/
theorem energy_def {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    energy U = (1 / 2 : ℝ) * ‖U‖ ^ 2 := rfl

/-- Explicit component formula for the physical energy `E(U)`. -/
theorem energy_eq {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    energy U =
      (1 / 2 : ℝ) *
        (‖W12Complex.grad U.u1.1‖ ^ 2 + c * ‖W12Complex.grad U.v1.1‖ ^ 2 +
          ‖U.u2‖ ^ 2 + ‖U.v2‖ ^ 2) := by
  rw [energy_def, norm_sq_eq]

private lemma norm_w12Zero_le_sqrt_five_mul_grad (u : w12ZeroSubmodule volume omegaFull) :
    ‖u‖ ≤ Real.sqrt 5 * ‖W12Complex.grad u.1‖ := by
  have hp := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
    (a := -1) (b := 1) (by norm_num) u.2
  rw [show (1 - (-1 : ℝ)) = 2 by norm_num] at hp
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt 5 * ‖W12Complex.grad u.1‖) ^ 2 := by
    change ‖u.1‖ ^ 2 ≤ _
    rw [W12Complex.norm_sq_eq_value_add_grad, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖W12Complex.value u.1‖, norm_nonneg (W12Complex.value u.1),
      norm_nonneg (W12Complex.grad u.1)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Energy norm dominates `‖grad U.u1‖`. -/
theorem norm_grad_u1_le {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    ‖W12Complex.grad U.u1.1‖ ≤ ‖U‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg U) (by
    rw [norm_sq_eq]
    have hc0 : 0 ≤ c * ‖W12Complex.grad U.v1.1‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    linarith [sq_nonneg ‖U.u2‖, sq_nonneg ‖U.v2‖])

/-- Energy norm dominates `√c * ‖grad U.v1‖`. -/
theorem norm_grad_v1_le {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    ‖W12Complex.grad U.v1.1‖ ≤ (1 / Real.sqrt c) * ‖U‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, one_div_pow, Real.sq_sqrt hc.le, one_div, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  calc
    c * ‖W12Complex.grad U.v1.1‖ ^ 2
        ≤ ‖W12Complex.grad U.u1.1‖ ^ 2 + c * ‖W12Complex.grad U.v1.1‖ ^ 2 +
          ‖U.u2‖ ^ 2 + ‖U.v2‖ ^ 2 := by
          linarith [sq_nonneg ‖W12Complex.grad U.u1.1‖, sq_nonneg ‖U.u2‖, sq_nonneg ‖U.v2‖]
    _ = ‖U‖ ^ 2 := (norm_sq_eq U).symm

/-- Energy norm dominates `‖U.u1‖` in `W^{1,2}_0` via Dirichlet Poincaré. -/
theorem norm_u1_le {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    ‖U.u1‖ ≤ Real.sqrt 5 * ‖U‖ :=
  (norm_w12Zero_le_sqrt_five_mul_grad U.u1).trans
    (mul_le_mul_of_nonneg_left (norm_grad_u1_le U) (Real.sqrt_nonneg 5))

/-- Energy norm dominates `‖U.v1‖` in `W^{1,2}_0` via Dirichlet Poincaré. -/
theorem norm_v1_le {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    ‖U.v1‖ ≤ (Real.sqrt 5 / Real.sqrt c) * ‖U‖ := by
  calc
    ‖U.v1‖ ≤ Real.sqrt 5 * ‖W12Complex.grad U.v1.1‖ := norm_w12Zero_le_sqrt_five_mul_grad U.v1
    _ ≤ Real.sqrt 5 * ((1 / Real.sqrt c) * ‖U‖) :=
      mul_le_mul_of_nonneg_left (norm_grad_v1_le U) (Real.sqrt_nonneg 5)
    _ = (Real.sqrt 5 / Real.sqrt c) * ‖U‖ := by ring

/-- Energy norm dominates `‖U.u2‖`. -/
theorem norm_u2_le {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) : ‖U.u2‖ ≤ ‖U‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg U) (by
    rw [norm_sq_eq]
    have hc0 : 0 ≤ c * ‖W12Complex.grad U.v1.1‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    linarith [sq_nonneg ‖W12Complex.grad U.u1.1‖, sq_nonneg ‖U.v2‖])

/-- Energy norm dominates `‖U.v2‖`. -/
theorem norm_v2_le {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) : ‖U.v2‖ ≤ ‖U‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg U) (by
    rw [norm_sq_eq]
    have hc0 : 0 ≤ c * ‖W12Complex.grad U.v1.1‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    linarith [sq_nonneg ‖W12Complex.grad U.u1.1‖, sq_nonneg ‖U.u2‖])

/-- Continuous `ℂ`-linear projection `U ↦ U.u1` on `CoupledWaveSpace c hc`. -/
def u1CLM (c : ℝ) (hc : 0 < c) : CoupledWaveSpace c hc →L[ℂ] w12ZeroSubmodule volume omegaFull :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ U.u1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt 5) fun U ↦ norm_u1_le U

/-- Continuous `ℂ`-linear projection `U ↦ U.v1` on `CoupledWaveSpace c hc`. -/
def v1CLM (c : ℝ) (hc : 0 < c) : CoupledWaveSpace c hc →L[ℂ] w12ZeroSubmodule volume omegaFull :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ U.v1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt 5 / Real.sqrt c) fun U ↦ norm_v1_le U

/-- Continuous `ℂ`-linear projection `U ↦ U.u2` on `CoupledWaveSpace c hc`. -/
def u2CLM (c : ℝ) (hc : 0 < c) :
    CoupledWaveSpace c hc →L[ℂ] Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ U.u2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun U ↦ by change ‖U.u2‖ ≤ 1 * ‖U‖; rw [one_mul]; exact norm_u2_le U

/-- Continuous `ℂ`-linear projection `U ↦ U.v2` on `CoupledWaveSpace c hc`. -/
def v2CLM (c : ℝ) (hc : 0 < c) :
    CoupledWaveSpace c hc →L[ℂ] Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ U.v2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun U ↦ by change ‖U.v2‖ ≤ 1 * ‖U‖; rw [one_mul]; exact norm_v2_le U

@[simp, grind =] theorem u1CLM_apply {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    u1CLM c hc U = U.u1 := rfl
@[simp, grind =] theorem v1CLM_apply {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    v1CLM c hc U = U.v1 := rfl
@[grind =] theorem u2CLM_apply {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    u2CLM c hc U = U.u2 := rfl
@[grind =] theorem v2CLM_apply {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    v2CLM c hc U = U.v2 := rfl

instance (c : ℝ) (hc : 0 < c) : CompleteSpace (CoupledWaveSpace c hc) := by
  refine Metric.complete_of_cauchySeq_tendsto fun U hU ↦ ?_
  have : CompleteSpace (w12ZeroSubmodule volume omegaFull) :=
    (w12ZeroSubmodule_isClosed (mu := volume) (Omega := omegaFull)).completeSpace_coe
  obtain ⟨u1₀, hu1₀⟩ :=
    cauchySeq_tendsto_of_complete ((u1CLM c hc).uniformContinuous.comp_cauchySeq hU)
  obtain ⟨v1₀, hv1₀⟩ :=
    cauchySeq_tendsto_of_complete ((v1CLM c hc).uniformContinuous.comp_cauchySeq hU)
  obtain ⟨u2₀, hu2₀⟩ :=
    cauchySeq_tendsto_of_complete ((u2CLM c hc).uniformContinuous.comp_cauchySeq hU)
  obtain ⟨v2₀, hv2₀⟩ :=
    cauchySeq_tendsto_of_complete ((v2CLM c hc).uniformContinuous.comp_cauchySeq hU)
  refine ⟨⟨u1₀, v1₀, u2₀, v2₀⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n ↦ ‖W12Complex.grad (U n).u1.1 - W12Complex.grad u1₀.1‖ ^ 2)
      atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ W12Complex.grad (U n).u1.1) atTop (𝓝 (W12Complex.grad u1₀.1)) :=
      ((W12Complex.gradL omegaFull).continuous.comp
        continuous_subtype_val).continuousAt.tendsto.comp hu1₀
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using
      ((ht.sub (tendsto_const_nhds (x := W12Complex.grad u1₀.1))).norm.pow 2)
  have h2 : Tendsto (fun n ↦ c * ‖W12Complex.grad (U n).v1.1 - W12Complex.grad v1₀.1‖ ^ 2)
      atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ W12Complex.grad (U n).v1.1) atTop (𝓝 (W12Complex.grad v1₀.1)) :=
      ((W12Complex.gradL omegaFull).continuous.comp
        continuous_subtype_val).continuousAt.tendsto.comp hv1₀
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] using
      ((tendsto_const_nhds (x := c)).mul
        ((ht.sub (tendsto_const_nhds (x := W12Complex.grad v1₀.1))).norm.pow 2))
  have h3 : Tendsto (fun n ↦ ‖(U n).u2 - u2₀‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, u2CLM_apply, sub_self, norm_zero, zero_pow two_ne_zero] using
      ((hu2₀.sub (tendsto_const_nhds (x := u2₀))).norm.pow 2)
  have h4 : Tendsto (fun n ↦ ‖(U n).v2 - v2₀‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, v2CLM_apply, sub_self, norm_zero, zero_pow two_ne_zero] using
      ((hv2₀.sub (tendsto_const_nhds (x := v2₀))).norm.pow 2)
  have hsq : Tendsto (fun n ↦ ‖U n - ⟨u1₀, v1₀, u2₀, v2₀⟩‖ ^ 2) atTop (𝓝 0) := by
    have hsum := ((h1.add h2).add h3).add h4
    simp only [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    rw [norm_sq_eq]
    simp only [u1_sub, v1_sub, u2_sub, v2_sub, Submodule.coe_sub, ← W12Complex.gradL_apply,
      map_sub]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

private lemma lpConj_apply_ae (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) f : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaFull : Set ℝ)] fun x ↦ star (f x) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL f

private lemma lpConj_smul (z : ℂ) (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) (z • f) =
      star z • (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) f := by
  apply Lp.ext
  filter_upwards [lpConj_apply_ae (z • f), Lp.coeFn_smul z f,
    Lp.coeFn_smul (star z)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) f),
    lpConj_apply_ae f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, star_mul, h3, Pi.smul_apply, smul_eq_mul, h4,
    mul_comm]

private lemma lpConj_lpConj (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) f) = f := by
  apply Lp.ext
  filter_upwards [lpConj_apply_ae
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) f),
    lpConj_apply_ae f] with x h1 h2
  rw [h1, h2, star_star]

private lemma norm_lpConj (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← lp_integral_norm_sq_eq,
    ← lp_integral_norm_sq_eq f]
  refine integral_congr_ae ?_
  filter_upwards [lpConj_apply_ae f] with x hx
  rw [hx, norm_star]

private lemma w12Complex_conj_add {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (u v : W12Complex mu Omega) :
    (u + v).conj = u.conj + v.conj := by
  apply W12Complex.ext
  · rw [W12Complex.re_conj, W12Complex.re_add, W12Complex.re_add, W12Complex.re_conj,
      W12Complex.re_conj]
  · rw [W12Complex.im_conj, W12Complex.im_add, W12Complex.im_add, W12Complex.im_conj,
      W12Complex.im_conj, neg_add]

private lemma w12Complex_conj_sub {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (u v : W12Complex mu Omega) :
    (u - v).conj = u.conj - v.conj := by
  apply W12Complex.ext
  · rw [W12Complex.re_conj, W12Complex.re_sub, W12Complex.re_sub, W12Complex.re_conj,
      W12Complex.re_conj]
  · rw [W12Complex.im_conj, W12Complex.im_sub, W12Complex.im_sub, W12Complex.im_conj,
      W12Complex.im_conj, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

private lemma w12Complex_conj_smul {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (z : ℂ) (u : W12Complex mu Omega) :
    (z • u).conj = star z • u.conj := by
  apply W12Complex.ext
  · rw [W12Complex.re_conj, W12Complex.re_smul, W12Complex.re_smul, W12Complex.re_conj,
      W12Complex.im_conj, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_smul,
      smul_neg, sub_neg_eq_add, sub_eq_add_neg]
  · rw [W12Complex.im_conj, W12Complex.im_smul, W12Complex.im_smul, W12Complex.re_conj,
      W12Complex.im_conj, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_smul,
      smul_neg, neg_add]

private lemma norm_grad_conj {Omega : Opens ℝ} (u : W12Complex volume Omega) :
    ‖W12Complex.grad u.conj‖ = ‖W12Complex.grad u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← lp_integral_norm_sq_eq,
    ← lp_integral_norm_sq_eq]
  refine integral_congr_ae ?_
  filter_upwards [W12Complex.grad_conj_ae u] with x hx
  rw [hx, norm_star]

/-- Conjugate-linear isometric involution on `CoupledWaveSpace c hc`. -/
def conjCL (c : ℝ) (hc : 0 < c) : CoupledWaveSpace c hc →L⋆[ℂ] CoupledWaveSpace c hc where
  toFun U :=
    { u1 := ⟨U.u1.1.conj, W12Complex.conj_mem_w12ZeroSubmodule U.u1.2⟩
      v1 := ⟨U.v1.1.conj, W12Complex.conj_mem_w12ZeroSubmodule U.v1.2⟩
      u2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) U.u2
      v2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) U.v2 }
  map_add' U V := by
    apply CoupledWaveSpace.ext
    · apply Subtype.ext; exact w12Complex_conj_add U.u1.1 V.u1.1
    · apply Subtype.ext; exact w12Complex_conj_add U.v1.1 V.v1.1
    · exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2
        (volume.restrict (omegaFull : Set ℝ))).map_add U.u2 V.u2
    · exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2
        (volume.restrict (omegaFull : Set ℝ))).map_add U.v2 V.v2
  map_smul' z U := by
    apply CoupledWaveSpace.ext
    · apply Subtype.ext; exact w12Complex_conj_smul z U.u1.1
    · apply Subtype.ext; exact w12Complex_conj_smul z U.v1.1
    · exact lpConj_smul z U.u2
    · exact lpConj_smul z U.v2
  cont := by
    refine Isometry.continuous fun U V ↦ ?_
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    congr 1
    let C := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ))
    let f : CoupledWaveSpace c hc → CoupledWaveSpace c hc := fun W ↦
      ⟨⟨W.u1.1.conj, W12Complex.conj_mem_w12ZeroSubmodule W.u1.2⟩,
       ⟨W.v1.1.conj, W12Complex.conj_mem_w12ZeroSubmodule W.v1.2⟩, C W.u2, C W.v2⟩
    change ‖f U - f V‖ = ‖U - V‖
    have hsub : f U - f V = f (U - V) := by
      apply CoupledWaveSpace.ext
      · exact Subtype.ext (w12Complex_conj_sub U.u1.1 V.u1.1).symm
      · exact Subtype.ext (w12Complex_conj_sub U.v1.1 V.v1.1).symm
      · exact (C.map_sub U.u2 V.u2).symm
      · exact (C.map_sub U.v2 V.v2).symm
    rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
    dsimp only [f]
    rw [norm_grad_conj, norm_grad_conj, norm_lpConj, norm_lpConj]

/-- Conjugation preserves the energy norm on `CoupledWaveSpace c hc`. -/
theorem norm_conj {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    ‖conjCL c hc U‖ = ‖U‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
  change ‖W12Complex.grad U.u1.1.conj‖ ^ 2 + c * ‖W12Complex.grad U.v1.1.conj‖ ^ 2 +
      ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) U.u2‖ ^ 2 +
      ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) U.v2‖ ^ 2 = _
  rw [norm_grad_conj, norm_grad_conj, norm_lpConj, norm_lpConj]

/-- Conjugation is an involution on `CoupledWaveSpace c hc`. -/
@[simp] theorem conj_conj {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    conjCL c hc (conjCL c hc U) = U := by
  apply CoupledWaveSpace.ext
  · exact Subtype.ext (W12Complex.conj_conj U.u1.1)
  · exact Subtype.ext (W12Complex.conj_conj U.v1.1)
  · exact lpConj_lpConj U.u2
  · exact lpConj_lpConj U.v2

@[simp, grind =] theorem u1_conj {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    (conjCL c hc U).u1 = ⟨U.u1.1.conj, W12Complex.conj_mem_w12ZeroSubmodule U.u1.2⟩ := rfl
@[simp, grind =] theorem v1_conj {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    (conjCL c hc U).v1 = ⟨U.v1.1.conj, W12Complex.conj_mem_w12ZeroSubmodule U.v1.2⟩ := rfl
@[simp, grind =] theorem u2_conj {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    (conjCL c hc U).u2 =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) U.u2 := rfl
@[simp, grind =] theorem v2_conj {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    (conjCL c hc U).v2 =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) U.v2 := rfl

/-- Almost-everywhere characterization of `(conjCL c hc U).u2`. -/
theorem u2_conj_ae {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    ((conjCL c hc U).u2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaFull : Set ℝ)]
      fun x ↦ star (U.u2 x) := lpConj_apply_ae U.u2

/-- Almost-everywhere characterization of `(conjCL c hc U).v2`. -/
theorem v2_conj_ae {c : ℝ} {hc : 0 < c} (U : CoupledWaveSpace c hc) :
    ((conjCL c hc U).v2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaFull : Set ℝ)]
      fun x ↦ star (U.v2 x) := lpConj_apply_ae U.v2

/-- Conjugation conjugates the energy inner product: `⟪conj U, conj V⟫ = star ⟪U, V⟫`. -/
theorem inner_conj_conj {c : ℝ} {hc : 0 < c} (U V : CoupledWaveSpace c hc) :
    ⟪conjCL c hc U, conjCL c hc V⟫_ℂ = star ⟪U, V⟫_ℂ := by
  have hL2 (f g f' g' : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)))
      (hf : (f' : ℝ → ℂ) =ᵐ[volume.restrict (omegaFull : Set ℝ)] fun x ↦ star (f x))
      (hg : (g' : ℝ → ℂ) =ᵐ[volume.restrict (omegaFull : Set ℝ)] fun x ↦ star (g x)) :
      ⟪f', g'⟫_ℂ = star ⟪f, g⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, Complex.star_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hf, hg] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, RCLike.inner_apply]; simp [mul_comm]
  rw [inner_eq, inner_eq]; simp only [u1_conj, v1_conj]
  rw [hL2 _ _ _ _ (W12Complex.grad_conj_ae U.u1.1) (W12Complex.grad_conj_ae V.u1.1),
    hL2 _ _ _ _ (W12Complex.grad_conj_ae U.v1.1) (W12Complex.grad_conj_ae V.v1.1),
    hL2 _ _ _ _ (u2_conj_ae U) (u2_conj_ae V),
    hL2 _ _ _ _ (v2_conj_ae U) (v2_conj_ae V)]
  simp

end EnergySpace

/-! ### 5. Unbounded generator `coupledWaveOp` and dissipativity -/

section Operator

/-- Injectivity of `W22Complex.lowerOrder` via `Wkp.ext_lowerOrder 1`. -/
theorem w22LowerOrder_injective {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} :
    Function.Injective (W22Complex.lowerOrder (mu := mu) (Omega := Omega)) := by
  intro u v huv
  have hre : u.re = v.re := Wkp.ext_lowerOrder 1 (by
    rw [← W22Complex.re_lowerOrder, ← W22Complex.re_lowerOrder, huv])
  have him : u.im = v.im := Wkp.ext_lowerOrder 1 (by
    rw [← W22Complex.im_lowerOrder, ← W22Complex.im_lowerOrder, huv])
  exact W22Complex.ext hre him

/-- Injectivity of `W22Complex.lowerOrderL`. -/
theorem w22LowerOrderL_injective {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (mu : Measure E)
    [mu.IsAddHaarMeasure] (Omega : Opens E) :
    Function.Injective (W22Complex.lowerOrderL mu Omega) :=
  w22LowerOrder_injective

/-- Domain `D(A)` of the coupled wave Kelvin–Voigt operator `coupledWaveOp c hc d`. -/
def coupledWaveDomain (c : ℝ) (hc : 0 < c) (d : ℝ) : Submodule ℂ (CoupledWaveSpace c hc) where
  carrier :=
    { U | (∃ u2W ∈ w12ZeroSubmodule volume omegaFull, W12Complex.value u2W = U.u2 ∧
        W12Complex.grad U.u1.1 + dampingMulL d (W12Complex.grad u2W) ∈
          w12ComplexSubmodule volume omegaFull) ∧
      (∃ v2W ∈ w12ZeroSubmodule volume omegaFull, W12Complex.value v2W = U.v2) ∧
      U.v1.1 ∈ LinearMap.range (W22Complex.lowerOrderL volume omegaFull).toLinearMap }
  zero_mem' := by
    refine ⟨⟨0, (w12ZeroSubmodule volume omegaFull).zero_mem, ?_, ?_⟩,
      ⟨0, (w12ZeroSubmodule volume omegaFull).zero_mem, ?_⟩, ?_⟩
    · simp [← W12Complex.valueL_apply]
    · simp [← W12Complex.gradL_apply]
    · simp [← W12Complex.valueL_apply]
    · exact ⟨0, by simp⟩
  add_mem' := by
    rintro U V ⟨⟨u2U, hu2U_m, hu2U_v, hu2U_s⟩, ⟨v2U, hv2U_m, hv2U_v⟩, hv1U⟩
      ⟨⟨u2V, hu2V_m, hu2V_v, hu2V_s⟩, ⟨v2V, hv2V_m, hv2V_v⟩, hv1V⟩
    refine ⟨⟨u2U + u2V, (w12ZeroSubmodule volume omegaFull).add_mem hu2U_m hu2V_m, ?_, ?_⟩,
      ⟨v2U + v2V, (w12ZeroSubmodule volume omegaFull).add_mem hv2U_m hv2V_m, ?_⟩, ?_⟩
    · rw [← W12Complex.valueL_apply, map_add, W12Complex.valueL_apply, W12Complex.valueL_apply,
        hu2U_v, hu2V_v, u2_add]
    · have hsum : W12Complex.grad (U + V).u1.1 + dampingMulL d (W12Complex.grad (u2U + u2V)) =
          (W12Complex.grad U.u1.1 + dampingMulL d (W12Complex.grad u2U)) +
            (W12Complex.grad V.u1.1 + dampingMulL d (W12Complex.grad u2V)) := by
        simp only [u1_add, Submodule.coe_add, ← W12Complex.gradL_apply, map_add]
        abel
      rw [hsum]
      exact (w12ComplexSubmodule volume omegaFull).add_mem hu2U_s hu2V_s
    · rw [← W12Complex.valueL_apply, map_add, W12Complex.valueL_apply, W12Complex.valueL_apply,
        hv2U_v, hv2V_v, v2_add]
    · exact (LinearMap.range (W22Complex.lowerOrderL volume omegaFull).toLinearMap).add_mem
        hv1U hv1V
  smul_mem' := by
    rintro z U ⟨⟨u2U, hu2U_m, hu2U_v, hu2U_s⟩, ⟨v2U, hv2U_m, hv2U_v⟩, hv1U⟩
    refine ⟨⟨z • u2U, (w12ZeroSubmodule volume omegaFull).smul_mem z hu2U_m, ?_, ?_⟩,
      ⟨z • v2U, (w12ZeroSubmodule volume omegaFull).smul_mem z hv2U_m, ?_⟩, ?_⟩
    · rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, hu2U_v, u2_smul]
    · have hsm : W12Complex.grad (z • U).u1.1 + dampingMulL d (W12Complex.grad (z • u2U)) =
          z • (W12Complex.grad U.u1.1 + dampingMulL d (W12Complex.grad u2U)) := by
        simp only [u1_smul, SetLike.val_smul, ← W12Complex.gradL_apply, map_smul, smul_add]
      rw [hsm]
      exact (w12ComplexSubmodule volume omegaFull).smul_mem z hu2U_s
    · rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, hv2U_v, v2_smul]
    · exact (LinearMap.range (W22Complex.lowerOrderL volume omegaFull).toLinearMap).smul_mem
        z hv1U

/-- Characterization of membership in `coupledWaveDomain c hc d`. -/
theorem mem_coupledWaveDomain_iff {c : ℝ} {hc : 0 < c} {d : ℝ} (U : CoupledWaveSpace c hc) :
    U ∈ coupledWaveDomain c hc d ↔
      (∃ u2W ∈ w12ZeroSubmodule volume omegaFull, W12Complex.value u2W = U.u2 ∧
        W12Complex.grad U.u1.1 + dampingMulL d (W12Complex.grad u2W) ∈
          w12ComplexSubmodule volume omegaFull) ∧
      (∃ v2W ∈ w12ZeroSubmodule volume omegaFull, W12Complex.value v2W = U.v2) ∧
      U.v1.1 ∈ LinearMap.range (W22Complex.lowerOrderL volume omegaFull).toLinearMap :=
  Iff.rfl

section DomainAccessors

variable {c : ℝ} {hc : 0 < c} {d : ℝ}

/-- Canonical lift of `(U : CoupledWaveSpace c hc).u2` into `W^{1,2}_0(-1, 1; ℂ)`. -/
def domU2W12 (U : coupledWaveDomain c hc d) : w12ZeroSubmodule volume omegaFull :=
  ⟨((mem_coupledWaveDomain_iff _).1 U.2).1.choose,
    ((mem_coupledWaveDomain_iff _).1 U.2).1.choose_spec.1⟩

/-- Canonical lift of `(U : CoupledWaveSpace c hc).v2` into `W^{1,2}_0(-1, 1; ℂ)`. -/
def domV2W12 (U : coupledWaveDomain c hc d) : w12ZeroSubmodule volume omegaFull :=
  ⟨((mem_coupledWaveDomain_iff _).1 U.2).2.1.choose,
    ((mem_coupledWaveDomain_iff _).1 U.2).2.1.choose_spec.1⟩

/-- Canonical lift of `(U : CoupledWaveSpace c hc).v1` into `W^{2,2}(-1, 1; ℂ)`. -/
def domV1W22 (U : coupledWaveDomain c hc d) : W22Complex volume omegaFull :=
  ((mem_coupledWaveDomain_iff _).1 U.2).2.2.choose

/-- Canonical `W^{1,2}` representative of the total stress `u¹_x + a u²_x` for
`U ∈ coupledWaveDomain c hc d`. -/
def domStressSum (U : coupledWaveDomain c hc d) : W12Complex volume omegaFull :=
  ((mem_w12ComplexSubmodule_iff _).1
    ((mem_coupledWaveDomain_iff _).1 U.2).1.choose_spec.2.2).choose

/-- Value specification for the canonical `W^{1,2}_0` lift `domU2W12 U` of `U.u2`. -/
theorem value_domU2W12 (U : coupledWaveDomain c hc d) :
    W12Complex.value (domU2W12 U : W12Complex volume omegaFull) =
      (U : CoupledWaveSpace c hc).u2 :=
  ((mem_coupledWaveDomain_iff _).1 U.2).1.choose_spec.2.1

/-- Membership of `domU2W12 U` in `W^{1,2}_0(-1, 1; ℂ)`. -/
theorem domU2W12_mem_w12ZeroSubmodule (U : coupledWaveDomain c hc d) :
    (domU2W12 U : W12Complex volume omegaFull) ∈ w12ZeroSubmodule volume omegaFull :=
  (domU2W12 U).2

/-- Value specification for the canonical `W^{1,2}_0` lift `domV2W12 U` of `U.v2`. -/
theorem value_domV2W12 (U : coupledWaveDomain c hc d) :
    W12Complex.value (domV2W12 U : W12Complex volume omegaFull) =
      (U : CoupledWaveSpace c hc).v2 :=
  ((mem_coupledWaveDomain_iff _).1 U.2).2.1.choose_spec.2

/-- Membership of `domV2W12 U` in `W^{1,2}_0(-1, 1; ℂ)`. -/
theorem domV2W12_mem_w12ZeroSubmodule (U : coupledWaveDomain c hc d) :
    (domV2W12 U : W12Complex volume omegaFull) ∈ w12ZeroSubmodule volume omegaFull :=
  (domV2W12 U).2

/-- Lower-order specification for the canonical `W^{2,2}` lift `domV1W22 U` of `U.v1`. -/
theorem lowerOrder_domV1W22 (U : coupledWaveDomain c hc d) :
    W22Complex.lowerOrder (domV1W22 U) = (U : CoupledWaveSpace c hc).v1.1 := by
  rw [← W22Complex.lowerOrderL_apply]
  exact ((mem_coupledWaveDomain_iff _).1 U.2).2.2.choose_spec

/-- Value specification for the canonical `W^{1,2}` total-stress lift `domStressSum U`. -/
theorem value_domStressSum (U : coupledWaveDomain c hc d) :
    W12Complex.value (domStressSum U) =
      W12Complex.grad (U : CoupledWaveSpace c hc).u1.1 +
        dampingMulL d (W12Complex.grad (domU2W12 U : W12Complex volume omegaFull)) :=
  ((mem_w12ComplexSubmodule_iff _).1
    ((mem_coupledWaveDomain_iff _).1 U.2).1.choose_spec.2.2).choose_spec

/-- Constructor for elements of `coupledWaveDomain c hc d` from explicit Sobolev lifts. -/
def mkMemDomain (c : ℝ) (hc : 0 < c) (d : ℝ)
    (u1 : w12ZeroSubmodule volume omegaFull)
    (v1 : W22Complex volume omegaFull)
    (hv1 : W22Complex.lowerOrder v1 ∈ w12ZeroSubmodule volume omegaFull)
    (u2 v2 : w12ZeroSubmodule volume omegaFull)
    (stressSum : W12Complex volume omegaFull)
    (hstress : W12Complex.value stressSum =
      W12Complex.grad u1.1 + dampingMulL d (W12Complex.grad u2.1)) :
    coupledWaveDomain c hc d :=
  ⟨{ u1 := u1
     v1 := ⟨W22Complex.lowerOrder v1, hv1⟩
     u2 := W12Complex.value u2.1
     v2 := W12Complex.value v2.1 },
    (mem_coupledWaveDomain_iff _).mpr
      ⟨⟨u2.1, u2.2, rfl, by rw [← hstress]; exact ⟨stressSum, rfl⟩⟩,
        ⟨v2.1, v2.2, rfl⟩,
        ⟨v1, W22Complex.lowerOrderL_apply v1⟩⟩⟩

section MkMemDomain

variable (u1 : w12ZeroSubmodule volume omegaFull) (v1 : W22Complex volume omegaFull)
  (hv1 : W22Complex.lowerOrder v1 ∈ w12ZeroSubmodule volume omegaFull)
  (u2 v2 : w12ZeroSubmodule volume omegaFull) (stressSum : W12Complex volume omegaFull)
  (hstress : W12Complex.value stressSum =
    W12Complex.grad u1.1 + dampingMulL d (W12Complex.grad u2.1))

@[simp] theorem domU2W12_mkMemDomain :
    domU2W12 (mkMemDomain c hc d u1 v1 hv1 u2 v2 stressSum hstress) = u2 :=
  Subtype.ext (W12Complex.ext_value (value_domU2W12 _))

@[simp] theorem domV2W12_mkMemDomain :
    domV2W12 (mkMemDomain c hc d u1 v1 hv1 u2 v2 stressSum hstress) = v2 :=
  Subtype.ext (W12Complex.ext_value (value_domV2W12 _))

/-- Extraction of `domV1W22` on a `mkMemDomain` element. -/
theorem domV1W22_mkMemDomain :
    domV1W22 (mkMemDomain c hc d u1 v1 hv1 u2 v2 stressSum hstress) = v1 :=
  w22LowerOrder_injective (lowerOrder_domV1W22 _)

@[simp] theorem domStressSum_mkMemDomain :
    domStressSum (mkMemDomain c hc d u1 v1 hv1 u2 v2 stressSum hstress) = stressSum := by
  apply W12Complex.ext_value; rw [value_domStressSum, domU2W12_mkMemDomain]; exact hstress.symm

@[simp] theorem coe_u1_mkMemDomain :
    ((mkMemDomain c hc d u1 v1 hv1 u2 v2 stressSum hstress :
      coupledWaveDomain c hc d) : CoupledWaveSpace c hc).u1 = u1 := rfl

end MkMemDomain

@[simp] theorem domU2W12_zero : domU2W12 (0 : coupledWaveDomain c hc d) = 0 :=
  Subtype.ext (W12Complex.ext_value (by
    rw [value_domU2W12, ZeroMemClass.coe_zero, u2_zero, ZeroMemClass.coe_zero,
      ← W12Complex.valueL_apply, map_zero]))

@[simp] theorem domU2W12_add (U V : coupledWaveDomain c hc d) :
    domU2W12 (U + V) = domU2W12 U + domU2W12 V :=
  Subtype.ext (W12Complex.ext_value (by
    rw [value_domU2W12, Submodule.coe_add, u2_add, Submodule.coe_add,
      ← W12Complex.valueL_apply, map_add, W12Complex.valueL_apply, W12Complex.valueL_apply,
      value_domU2W12, value_domU2W12]))

@[simp] theorem domU2W12_smul (z : ℂ) (U : coupledWaveDomain c hc d) :
    domU2W12 (z • U) = z • domU2W12 U :=
  Subtype.ext (W12Complex.ext_value (by
    rw [value_domU2W12, SetLike.val_smul, u2_smul, SetLike.val_smul,
      ← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, value_domU2W12]))

@[simp] theorem domU2W12_neg (U : coupledWaveDomain c hc d) : domU2W12 (-U) = -domU2W12 U := by
  simpa using domU2W12_smul (-1 : ℂ) U

@[simp] theorem domU2W12_sub (U V : coupledWaveDomain c hc d) :
    domU2W12 (U - V) = domU2W12 U - domU2W12 V := by
  rw [sub_eq_add_neg, domU2W12_add, domU2W12_neg, ← sub_eq_add_neg]

@[simp] theorem domV2W12_zero : domV2W12 (0 : coupledWaveDomain c hc d) = 0 :=
  Subtype.ext (W12Complex.ext_value (by
    rw [value_domV2W12, ZeroMemClass.coe_zero, v2_zero, ZeroMemClass.coe_zero,
      ← W12Complex.valueL_apply, map_zero]))

@[simp] theorem domV2W12_add (U V : coupledWaveDomain c hc d) :
    domV2W12 (U + V) = domV2W12 U + domV2W12 V :=
  Subtype.ext (W12Complex.ext_value (by
    rw [value_domV2W12, Submodule.coe_add, v2_add, Submodule.coe_add, ← W12Complex.valueL_apply,
      map_add, W12Complex.valueL_apply, W12Complex.valueL_apply, value_domV2W12, value_domV2W12]))

@[simp] theorem domV2W12_smul (z : ℂ) (U : coupledWaveDomain c hc d) :
    domV2W12 (z • U) = z • domV2W12 U :=
  Subtype.ext (W12Complex.ext_value (by
    rw [value_domV2W12, SetLike.val_smul, v2_smul, SetLike.val_smul,
      ← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, value_domV2W12]))

@[simp] theorem domV2W12_neg (U : coupledWaveDomain c hc d) : domV2W12 (-U) = -domV2W12 U := by
  simpa using domV2W12_smul (-1 : ℂ) U

@[simp] theorem domV2W12_sub (U V : coupledWaveDomain c hc d) :
    domV2W12 (U - V) = domV2W12 U - domV2W12 V := by
  rw [sub_eq_add_neg, domV2W12_add, domV2W12_neg, ← sub_eq_add_neg]

/-- Zero preservation for `domV1W22`. -/
theorem domV1W22_zero : domV1W22 (0 : coupledWaveDomain c hc d) = 0 :=
  w22LowerOrder_injective (by
    rw [lowerOrder_domV1W22, ZeroMemClass.coe_zero, v1_zero, ZeroMemClass.coe_zero,
      ← W22Complex.lowerOrderL_apply, map_zero])

/-- Additivity of `domV1W22`. -/
theorem domV1W22_add (U V : coupledWaveDomain c hc d) :
    domV1W22 (U + V) = domV1W22 U + domV1W22 V :=
  w22LowerOrder_injective (by
    rw [lowerOrder_domV1W22, ← W22Complex.lowerOrderL_apply, map_add,
      W22Complex.lowerOrderL_apply, W22Complex.lowerOrderL_apply,
      lowerOrder_domV1W22, lowerOrder_domV1W22]; rfl)

/-- Scalar homogeneity of `domV1W22`. -/
theorem domV1W22_smul (z : ℂ) (U : coupledWaveDomain c hc d) :
    domV1W22 (z • U) = z • domV1W22 U :=
  w22LowerOrder_injective (by
    rw [lowerOrder_domV1W22, ← W22Complex.lowerOrderL_apply, map_smul,
      W22Complex.lowerOrderL_apply, lowerOrder_domV1W22]; rfl)

/-- Negation preservation for `domV1W22`. -/
theorem domV1W22_neg (U : coupledWaveDomain c hc d) : domV1W22 (-U) = -domV1W22 U := by
  simpa using domV1W22_smul (-1 : ℂ) U

/-- Subtraction preservation for `domV1W22`. -/
theorem domV1W22_sub (U V : coupledWaveDomain c hc d) :
    domV1W22 (U - V) = domV1W22 U - domV1W22 V := by
  rw [sub_eq_add_neg, domV1W22_add, domV1W22_neg, ← sub_eq_add_neg]

@[simp] theorem domStressSum_zero : domStressSum (0 : coupledWaveDomain c hc d) = 0 :=
  W12Complex.ext_value (by
    rw [value_domStressSum, domU2W12_zero]
    simp [← W12Complex.gradL_apply, ← W12Complex.valueL_apply])

@[simp] theorem domStressSum_add (U V : coupledWaveDomain c hc d) :
    domStressSum (U + V) = domStressSum U + domStressSum V :=
  W12Complex.ext_value (by
    rw [value_domStressSum, ← W12Complex.valueL_apply, map_add, W12Complex.valueL_apply,
      W12Complex.valueL_apply, value_domStressSum, value_domStressSum, domU2W12_add]
    simp only [Submodule.coe_add, u1_add, ← W12Complex.gradL_apply, map_add]; abel)

@[simp] theorem domStressSum_smul (z : ℂ) (U : coupledWaveDomain c hc d) :
    domStressSum (z • U) = z • domStressSum U :=
  W12Complex.ext_value (by
    rw [value_domStressSum, ← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply,
      value_domStressSum, domU2W12_smul]
    simp only [SetLike.val_smul, u1_smul, ← W12Complex.gradL_apply, map_smul, smul_add])

@[simp] theorem domStressSum_neg (U : coupledWaveDomain c hc d) :
    domStressSum (-U) = -domStressSum U := by simpa using domStressSum_smul (-1 : ℂ) U

@[simp] theorem domStressSum_sub (U V : coupledWaveDomain c hc d) :
    domStressSum (U - V) = domStressSum U - domStressSum V := by
  rw [sub_eq_add_neg, domStressSum_add, domStressSum_neg, ← sub_eq_add_neg]

end DomainAccessors

/-- Unbounded generator `A(u¹, v¹, u², v²) = (u², v², (u¹_x + a u²_x)_x - v², c v¹_{xx} + u²)`
of the coupled wave system with localized Kelvin–Voigt damping. -/
def coupledWaveOp (c : ℝ) (hc : 0 < c) (d : ℝ) :
    CoupledWaveSpace c hc →ₗ.[ℂ] CoupledWaveSpace c hc where
  domain := coupledWaveDomain c hc d
  toFun :=
    { toFun := fun U ↦
        { u1 := domU2W12 U
          v1 := domV2W12 U
          u2 := W12Complex.grad (domStressSum U) - (U : CoupledWaveSpace c hc).v2
          v2 := (c : ℂ) • W22Complex.secondDeriv (domV1W22 U) + (U : CoupledWaveSpace c hc).u2 }
      map_add' := fun U V ↦ by
        apply CoupledWaveSpace.ext
        · exact domU2W12_add U V
        · exact domV2W12_add U V
        · simp only [u2_add, v2_add, domStressSum_add, ← W12Complex.gradL_apply, map_add,
            Submodule.coe_add]; abel
        · simp only [v2_add, u2_add, domV1W22_add, ← W22Complex.secondDerivL_apply, map_add,
            smul_add, Submodule.coe_add]; abel
      map_smul' := fun z U ↦ by
        apply CoupledWaveSpace.ext
        · exact domU2W12_smul z U
        · exact domV2W12_smul z U
        · simp only [RingHom.id_apply, u2_smul, v2_smul, domStressSum_smul,
            ← W12Complex.gradL_apply, map_smul, smul_sub, SetLike.val_smul]
        · simp only [RingHom.id_apply, v2_smul, u2_smul, domV1W22_smul,
            ← W22Complex.secondDerivL_apply, map_smul, smul_add, smul_comm z (c : ℂ),
            SetLike.val_smul] }

@[simp] theorem coupledWaveOp_domain (c : ℝ) (hc : 0 < c) (d : ℝ) :
    (coupledWaveOp c hc d).domain = coupledWaveDomain c hc d := rfl
@[simp, grind =] theorem coupledWaveOp_apply_u1 {c : ℝ} {hc : 0 < c} {d : ℝ}
    (U : (coupledWaveOp c hc d).domain) : (coupledWaveOp c hc d U).u1 = domU2W12 U := rfl
@[simp, grind =] theorem coupledWaveOp_apply_v1 {c : ℝ} {hc : 0 < c} {d : ℝ}
    (U : (coupledWaveOp c hc d).domain) : (coupledWaveOp c hc d U).v1 = domV2W12 U := rfl
@[simp, grind =] theorem coupledWaveOp_apply_u2 {c : ℝ} {hc : 0 < c} {d : ℝ}
    (U : (coupledWaveOp c hc d).domain) :
    (coupledWaveOp c hc d U).u2 =
      W12Complex.grad (domStressSum U) - (U : CoupledWaveSpace c hc).v2 := rfl
@[simp, grind =] theorem coupledWaveOp_apply_v2 {c : ℝ} {hc : 0 < c} {d : ℝ}
    (U : (coupledWaveOp c hc d).domain) :
    (coupledWaveOp c hc d U).v2 =
      (c : ℂ) • W22Complex.secondDeriv (domV1W22 U) + (U : CoupledWaveSpace c hc).u2 := rfl

/-- Evaluation of `coupledWaveOp c hc d` on a `mkMemDomain` element. -/
theorem coupledWaveOp_mkMemDomain {c : ℝ} {hc : 0 < c} {d : ℝ}
    (u1 : w12ZeroSubmodule volume omegaFull) (v1 : W22Complex volume omegaFull)
    (hv1 : W22Complex.lowerOrder v1 ∈ w12ZeroSubmodule volume omegaFull)
    (u2 v2 : w12ZeroSubmodule volume omegaFull) (stressSum : W12Complex volume omegaFull)
    (hstress : W12Complex.value stressSum =
      W12Complex.grad u1.1 + dampingMulL d (W12Complex.grad u2.1)) :
    coupledWaveOp c hc d (mkMemDomain c hc d u1 v1 hv1 u2 v2 stressSum hstress) =
      { u1 := u2, v1 := v2, u2 := W12Complex.grad stressSum - W12Complex.value v2.1,
        v2 := (c : ℂ) • W22Complex.secondDeriv v1 + W12Complex.value u2.1 } := by
  apply CoupledWaveSpace.ext
  · change domU2W12 (mkMemDomain c hc d u1 v1 hv1 u2 v2 stressSum hstress) = u2
    exact domU2W12_mkMemDomain u1 v1 hv1 u2 v2 stressSum hstress
  · change domV2W12 (mkMemDomain c hc d u1 v1 hv1 u2 v2 stressSum hstress) = v2
    exact domV2W12_mkMemDomain u1 v1 hv1 u2 v2 stressSum hstress
  · change W12Complex.grad (domStressSum (mkMemDomain c hc d u1 v1 hv1 u2 v2 stressSum hstress)) -
      W12Complex.value v2.1 = _
    rw [domStressSum_mkMemDomain]
  · change (c : ℂ) • W22Complex.secondDeriv
        (domV1W22 (mkMemDomain c hc d u1 v1 hv1 u2 v2 stressSum hstress)) +
      W12Complex.value u2.1 = _
    rw [domV1W22_mkMemDomain]

private lemma re_inner_sub_re_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x y : E) : (⟪x, y⟫_ℂ).re - (⟪y, x⟫_ℂ).re = 0 := by
  rw [← inner_conj_symm y x, Complex.conj_re, sub_self]

/-- Exact dissipativity identity:
`Re ⟪A U, U⟫_H = -d ‖(u²_x)|_{(0, 1)}‖²` for every `U ∈ D(A)`. -/
theorem re_inner_coupledWaveOp_self (c : ℝ) (hc : 0 < c) (d : ℝ)
    (U : (coupledWaveOp c hc d).domain) :
    (⟪coupledWaveOp c hc d U, (U : CoupledWaveSpace c hc)⟫_ℂ).re =
      -d * ‖lpRestrictRightL (W12Complex.grad (domU2W12 U).1)‖ ^ 2 := by
  rw [inner_eq, coupledWaveOp_apply_u1, coupledWaveOp_apply_v1,
    coupledWaveOp_apply_u2, coupledWaveOp_apply_v2]
  rcases U with ⟨Uval, hU⟩
  let Udom : coupledWaveDomain c hc d := ⟨Uval, hU⟩
  change (⟪W12Complex.grad (domU2W12 Udom).1, W12Complex.grad Uval.u1.1⟫_ℂ +
      (c : ℂ) * ⟪W12Complex.grad (domV2W12 Udom).1, W12Complex.grad Uval.v1.1⟫_ℂ +
      ⟪W12Complex.grad (domStressSum Udom) - Uval.v2, Uval.u2⟫_ℂ +
      ⟪(c : ℂ) • W22Complex.secondDeriv (domV1W22 Udom) + Uval.u2, Uval.v2⟫_ℂ).re =
    -d * ‖lpRestrictRightL (W12Complex.grad (domU2W12 Udom).1)‖ ^ 2
  rw [inner_sub_left, inner_add_left, inner_smul_left, Complex.conj_ofReal]
  have hibp_u : ⟪W12Complex.grad (domStressSum Udom), Uval.u2⟫_ℂ =
      -(⟪W12Complex.grad Uval.u1.1, W12Complex.grad (domU2W12 Udom).1⟫_ℂ +
        ⟪dampingMulL d (W12Complex.grad (domU2W12 Udom).1),
          W12Complex.grad (domU2W12 Udom).1⟫_ℂ) := by
    rw [← value_domU2W12 Udom,
      inner_grad_value_eq_neg_of_right_zero (a := -1) (b := 1) (by norm_num)
        (domStressSum Udom) (domU2W12_mem_w12ZeroSubmodule Udom),
      value_domStressSum Udom, inner_add_left]
  have hibp_v : ⟪W22Complex.secondDeriv (domV1W22 Udom), Uval.v2⟫_ℂ =
      -⟪W12Complex.grad Uval.v1.1, W12Complex.grad (domV2W12 Udom).1⟫_ℂ := by
    rw [← value_domV2W12 Udom,
      inner_secondDeriv_value_eq_neg_of_right_zero (a := -1) (b := 1) (by norm_num)
        (domV1W22 Udom) (domV2W12_mem_w12ZeroSubmodule Udom),
      lowerOrder_domV1W22 Udom]
  rw [hibp_u, hibp_v]
  have hre : ⟪W12Complex.grad (domU2W12 Udom).1, W12Complex.grad Uval.u1.1⟫_ℂ +
      (c : ℂ) * ⟪W12Complex.grad (domV2W12 Udom).1, W12Complex.grad Uval.v1.1⟫_ℂ +
      (-(⟪W12Complex.grad Uval.u1.1, W12Complex.grad (domU2W12 Udom).1⟫_ℂ +
        ⟪dampingMulL d (W12Complex.grad (domU2W12 Udom).1),
          W12Complex.grad (domU2W12 Udom).1⟫_ℂ) -
        ⟪Uval.v2, Uval.u2⟫_ℂ) +
      ((c : ℂ) * -⟪W12Complex.grad Uval.v1.1, W12Complex.grad (domV2W12 Udom).1⟫_ℂ +
        ⟪Uval.u2, Uval.v2⟫_ℂ) =
      (⟪W12Complex.grad (domU2W12 Udom).1, W12Complex.grad Uval.u1.1⟫_ℂ -
        ⟪W12Complex.grad Uval.u1.1, W12Complex.grad (domU2W12 Udom).1⟫_ℂ) +
      (c : ℂ) * (⟪W12Complex.grad (domV2W12 Udom).1, W12Complex.grad Uval.v1.1⟫_ℂ -
        ⟪W12Complex.grad Uval.v1.1, W12Complex.grad (domV2W12 Udom).1⟫_ℂ) +
      (⟪Uval.u2, Uval.v2⟫_ℂ - ⟪Uval.v2, Uval.u2⟫_ℂ) -
      ⟪dampingMulL d (W12Complex.grad (domU2W12 Udom).1),
        W12Complex.grad (domU2W12 Udom).1⟫_ℂ := by ring
  rw [hre]
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
    re_inner_sub_re_inner_eq_zero, mul_zero, add_zero, zero_sub,
    re_inner_dampingMulL_left_self, neg_mul]

/-- Non-vacuity witness: `coupledWaveOp c hc d` has a nonzero element `U ∈ D(A)` with
`A U ≠ 0` for every `c > 0` and `d : ℝ`. -/
theorem exists_nonzero_coupledWaveOp_memDomain (c : ℝ) (hc : 0 < c) (d : ℝ) :
    ∃ U : (coupledWaveOp c hc d).domain,
      (U : CoupledWaveSpace c hc) ≠ 0 ∧ coupledWaveOp c hc d U ≠ 0 := by
  let f : ℝ → ℂ := fun _ ↦ (1 : ℂ)
  have hf_mem : MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    isInL2Interval_iff.mp (isInH1Interval_one (-1) 1).isInL2Interval
  let g : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) := hf_mem.toLp f
  have hg_ne : g ≠ 0 := by
    intro hg0
    have h1 : f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (0 : ℝ → ℂ) := by
      have hg0' : (g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (0 : ℝ → ℂ) := by
        rw [hg0]
        exact Lp.coeFn_zero ℂ 2 _
      exact (MemLp.coeFn_toLp hf_mem).symm.trans hg0'
    have : (ae (volume.restrict (Ioo (-1 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨x, hx0, _⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact one_ne_zero hx0
  obtain ⟨v1, hv1_mem, hv1_sec⟩ :=
    W22Complex.exists_lowerOrder_mem_w12ZeroSubmodule_and_secondDeriv_eq (a := -1) (b := 1)
      (by norm_num) g
  have hv1_lo_ne : W22Complex.lowerOrder v1 ≠ 0 := by
    intro hlo
    have hderiv0 : W22Complex.derivW12L (-1) 1 v1 = 0 := by
      apply W12Complex.ext_value
      rw [W22Complex.value_derivW12L, hlo, ← W12Complex.gradL_apply, ← W12Complex.valueL_apply,
        map_zero, map_zero]
    have hd0 : W22Complex.secondDeriv v1 = 0 := by
      rw [← W22Complex.grad_derivW12L (-1) 1 v1, hderiv0, ← W12Complex.gradL_apply, map_zero]
    exact hg_ne (hv1_sec.symm.trans hd0)
  have hstress : W12Complex.value (0 : W12Complex volume omegaFull) =
      W12Complex.grad (0 : W12Complex volume omegaFull) +
        dampingMulL d (W12Complex.grad (0 : W12Complex volume omegaFull)) := by
    simp [← W12Complex.valueL_apply, ← W12Complex.gradL_apply]
  refine ⟨mkMemDomain c hc d 0 v1 hv1_mem 0 0 0 hstress, ?_, ?_⟩
  · intro hU0; exact hv1_lo_ne (congrArg Subtype.val (congrArg CoupledWaveSpace.v1 hU0))
  · intro hAU0
    have hv2_zero := congrArg CoupledWaveSpace.v2 hAU0
    rw [coupledWaveOp_mkMemDomain] at hv2_zero
    simp only [ZeroMemClass.coe_zero, ← W12Complex.valueL_apply, map_zero, add_zero,
      hv1_sec] at hv2_zero
    exact absurd (smul_eq_zero.mp hv2_zero)
      (not_or.mpr ⟨Complex.ofReal_ne_zero.mpr hc.ne', hg_ne⟩)

private lemma lpConj_dampingMulL (d : ℝ) (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ))
        (dampingMulL d f) =
      dampingMulL d
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) f) := by
  apply Lp.ext
  filter_upwards [lpConj_apply_ae (dampingMulL d f), dampingMulL_apply_ae d f,
    dampingMulL_apply_ae d
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ)) f),
    lpConj_apply_ae f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, star_mul, mul_comm]; congr 1
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · simp [dampingCoeff_of_mem_Icc hx]
  · simp [dampingCoeff_of_notMem_Icc hx]

private lemma grad_conj_eq_lpConj (u : W12Complex volume omegaFull) :
    W12Complex.grad u.conj =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ))
        (W12Complex.grad u) := by
  apply Lp.ext
  filter_upwards [W12Complex.grad_conj_ae u, lpConj_apply_ae (W12Complex.grad u)] with x h1 h2
  rw [h1, h2]

private lemma value_conj_eq_lpConj (u : W12Complex volume omegaFull) :
    W12Complex.value u.conj =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ))
        (W12Complex.value u) := by
  apply Lp.ext
  filter_upwards [W12Complex.value_conj_ae u, lpConj_apply_ae (W12Complex.value u)] with x h1 h2
  rw [h1, h2]

private lemma secondDeriv_conj_eq_lpConj (u : W22Complex volume omegaFull) :
    W22Complex.secondDeriv u.conj =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ))
        (W22Complex.secondDeriv u) := by
  apply Lp.ext
  filter_upwards [W22Complex.secondDeriv_conj_ae u,
    lpConj_apply_ae (W22Complex.secondDeriv u)] with x h1 h2
  rw [h1, h2]

/-- Conjugation preserves the operator domain `coupledWaveDomain c hc d`. -/
theorem conjCL_mem_coupledWaveDomain {c : ℝ} {hc : 0 < c} {d : ℝ}
    {U : CoupledWaveSpace c hc} (hU : U ∈ coupledWaveDomain c hc d) :
    conjCL c hc U ∈ coupledWaveDomain c hc d := by
  let Udom : coupledWaveDomain c hc d := ⟨U, hU⟩
  refine (mem_coupledWaveDomain_iff _).mpr ⟨⟨(domU2W12 Udom).1.conj,
    W12Complex.conj_mem_w12ZeroSubmodule (domU2W12_mem_w12ZeroSubmodule Udom), ?_, ?_⟩,
    ⟨(domV2W12 Udom).1.conj,
      W12Complex.conj_mem_w12ZeroSubmodule (domV2W12_mem_w12ZeroSubmodule Udom), ?_⟩,
    ⟨(domV1W22 Udom).conj, ?_⟩⟩
  · rw [value_conj_eq_lpConj, value_domU2W12 Udom]; rfl
  · refine (mem_w12ComplexSubmodule_iff _).mpr ⟨(domStressSum Udom).conj, ?_⟩
    rw [value_conj_eq_lpConj, value_domStressSum Udom,
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ))).map_add,
      lpConj_dampingMulL, ← grad_conj_eq_lpConj, ← grad_conj_eq_lpConj, u1_conj]
  · rw [value_conj_eq_lpConj, value_domV2W12 Udom]; rfl
  · change W22Complex.lowerOrder (domV1W22 Udom).conj = (conjCL c hc U).v1.1
    rw [W22Complex.lowerOrder_conj, lowerOrder_domV1W22 Udom, v1_conj]

/-- `coupledWaveOp c hc d` commutes with complex conjugation `conjCL c hc`. -/
theorem coupledWaveOp_conjCL {c : ℝ} {hc : 0 < c} {d : ℝ}
    (U : (coupledWaveOp c hc d).domain) :
    coupledWaveOp c hc d ⟨conjCL c hc U, conjCL_mem_coupledWaveDomain U.2⟩ =
      conjCL c hc (coupledWaveOp c hc d U) := by
  rcases U with ⟨Uval, hU⟩
  let Udom : coupledWaveDomain c hc d := ⟨Uval, hU⟩
  let Uc : coupledWaveDomain c hc d := ⟨conjCL c hc Uval, conjCL_mem_coupledWaveDomain hU⟩
  change coupledWaveOp c hc d Uc = conjCL c hc (coupledWaveOp c hc d Udom)
  have hu2 : domU2W12 Uc = ⟨(domU2W12 Udom).1.conj,
      W12Complex.conj_mem_w12ZeroSubmodule (domU2W12_mem_w12ZeroSubmodule Udom)⟩ :=
    Subtype.ext <| W12Complex.ext_value <| by
      rw [value_domU2W12 Uc, value_conj_eq_lpConj, value_domU2W12 Udom]; rfl
  have hv2 : domV2W12 Uc = ⟨(domV2W12 Udom).1.conj,
      W12Complex.conj_mem_w12ZeroSubmodule (domV2W12_mem_w12ZeroSubmodule Udom)⟩ :=
    Subtype.ext <| W12Complex.ext_value <| by
      rw [value_domV2W12 Uc, value_conj_eq_lpConj, value_domV2W12 Udom]; rfl
  have hv1 : domV1W22 Uc = (domV1W22 Udom).conj := w22LowerOrder_injective <| by
    rw [lowerOrder_domV1W22 Uc, W22Complex.lowerOrder_conj, lowerOrder_domV1W22 Udom]; rfl
  have hstress : domStressSum Uc = (domStressSum Udom).conj := W12Complex.ext_value <| by
    rw [value_domStressSum Uc, value_conj_eq_lpConj, value_domStressSum Udom,
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ))).map_add,
      lpConj_dampingMulL, ← grad_conj_eq_lpConj, ← grad_conj_eq_lpConj, hu2]; rfl
  apply CoupledWaveSpace.ext
  · change domU2W12 Uc = ⟨(domU2W12 Udom).1.conj, _⟩; exact hu2
  · change domV2W12 Uc = ⟨(domV2W12 Udom).1.conj, _⟩; exact hv2
  · change W12Complex.grad (domStressSum Uc) - (Uc : CoupledWaveSpace c hc).v2 =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ))
        (W12Complex.grad (domStressSum Udom) - Uval.v2)
    rw [hstress, grad_conj_eq_lpConj, map_sub]; rfl
  · change (c : ℂ) • W22Complex.secondDeriv (domV1W22 Uc) + (Uc : CoupledWaveSpace c hc).u2 =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume.restrict (omegaFull : Set ℝ))
        ((c : ℂ) • W22Complex.secondDeriv (domV1W22 Udom) + Uval.u2)
    rw [hv1, secondDeriv_conj_eq_lpConj, map_add, lpConj_smul, Complex.star_def,
      Complex.conj_ofReal]; rfl

/-- Symmetric dissipativity identity:
`Re ⟪U, A U⟫_H = -d ‖(u²_x)|_{(0, 1)}‖²` for every `U ∈ D(A)`. -/
theorem re_inner_self_coupledWaveOp (c : ℝ) (hc : 0 < c) (d : ℝ)
    (U : (coupledWaveOp c hc d).domain) :
    (⟪(U : CoupledWaveSpace c hc), coupledWaveOp c hc d U⟫_ℂ).re =
      -d * ‖lpRestrictRightL (W12Complex.grad (domU2W12 U).1)‖ ^ 2 := by
  rw [← inner_conj_symm, Complex.conj_re]
  exact re_inner_coupledWaveOp_self c hc d U

end Operator

end Papers.arxiv_1909_09838

end
