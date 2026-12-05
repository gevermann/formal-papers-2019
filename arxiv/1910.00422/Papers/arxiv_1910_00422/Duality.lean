module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ganesa Moorthy, "Lebesgue Spaces and
   Inclusion Relation", arXiv:1910.00422, https://arxiv.org/abs/1910.00422v1. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_1910_00422.Defs
public import TauCeti.MeasureTheory.Function.Lp.Dual
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra
public import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Automatic Continuity and the Dual of $C_0$

This module formalizes the first half of Section 4 ("Dual and Predual of $L^1$",
`main.tex:159-184`) of C. Ganesa Moorthy, *Lebesgue Spaces and Inclusion Relation*
(`arXiv:1910.00422v1`):

* `multiplicative_linear_functional_continuous` and `multiplicative_linear_functional_norm_one`
  (`main.tex:27, 161, 176`): automatic continuity and norm-one property of every multiplicative
  linear functional on a unital Banach algebra.
* `l1ToC0Dual` (`main.tex:175`): the canonical linear isometry $L^1(X, \mu) \to (C_0(X, \mu))^*$
  defined by $T_f(g) = \int_X f g \, d\mu$ with $\|T_f\| = \|f\|_1$.
* `thm4_1_c0_dual_isomorphic_l1_iff` and `c0DualEquivL1OfInfPos` (`main.tex:164-183`): the dual of
  $C_0(X, \mu)$ is canonically isomorphic to $L^1(X, \mu)$ if and only if
  $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$.
-/

public section

namespace Papers.arxiv_1910_00422

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {X 𝕜 : Type*} [MeasurableSpace X]

/-! ### Automatic Continuity of Multiplicative Linear Functionals (`main.tex:27, 161`) -/

/-- **Automatic continuity of multiplicative linear functionals** (`main.tex:27, 161`):
Every multiplicative linear functional on a unital Banach algebra is continuous. -/
theorem multiplicative_linear_functional_continuous {A : Type*}
    [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    (φ : A →ₐ[𝕜] 𝕜) : Continuous φ :=
  φ.toContinuousLinearMap.continuous

/-- Companion norm identity for continuous multiplicative linear functionals on a unital
norm-one Banach algebra (`main.tex:161, 176`). -/
theorem multiplicative_linear_functional_norm_one {A : Type*}
    [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [NormOneClass A] (φ : A →ₐ[𝕜] 𝕜) : ‖φ.toContinuousLinearMap‖ = 1 :=
  AlgHom.toContinuousLinearMap_norm φ

/-! ### Canonical Duality Pairing $L^1(X, \mu) \to (C_0(X, \mu))^*$ (`main.tex:175`) -/

section L1ToC0Dual

variable {E : Type*} [NormedAddCommGroup E] {μ : Measure X}

theorem linftyRestrictIndicator_compl_self_eq_zero {s : Set X} (hs : MeasurableSet s)
    (g : Lp E ∞ μ) :
    linftyRestrictIndicator sᶜ hs.compl (linftyRestrictIndicator s hs g) = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_linftyRestrictIndicator sᶜ hs.compl (linftyRestrictIndicator s hs g),
    coeFn_linftyRestrictIndicator s hs g, Lp.coeFn_zero E ∞ μ] with x h1 h2 h3
  rw [h1, h3, Pi.zero_apply]
  by_cases hx : x ∈ s
  · simp [hx]
  · rw [indicator_of_mem (mem_compl hx), h2, indicator_of_notMem hx]

theorem linftyRestrictIndicator_mem_c0Submodule [NormedField 𝕜] [NormedSpace 𝕜 E]
    {s : Set X} (hs : s ∈ MInfty μ) (g : Lp E ∞ μ) :
    linftyRestrictIndicator s (measurableSet_of_mem_mInfty hs) g ∈ c0Submodule 𝕜 E μ := by
  rw [mem_c0Submodule_iff, memC0_def]
  refine fun ε hε ↦ ⟨s, hs, ?_⟩
  rwa [linftyRestrictIndicator_compl_self_eq_zero (measurableSet_of_mem_mInfty hs) g, norm_zero]

theorem indicatorConstLp_eq_linftyRestrictIndicator {s : Set X} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (c : E) :
    indicatorConstLp ∞ hs hμs c =
      linftyRestrictIndicator s hs (indicatorConstLp ∞ hs hμs c) := by
  apply Lp.ext
  filter_upwards [coeFn_linftyRestrictIndicator s hs (indicatorConstLp ∞ hs hμs c),
    (indicatorConstLp_coeFn : ⇑(indicatorConstLp ∞ hs hμs c) =ᵐ[μ] s.indicator fun _ ↦ c)]
    with x h1 h2
  rw [h1]; by_cases hx : x ∈ s <;> simp [hx, h2]

theorem indicatorConstLp_mem_c0Submodule [NormedField 𝕜] [NormedSpace 𝕜 E]
    {s : Set X} (hs : s ∈ MInfty μ) (c : E) :
    indicatorConstLp ∞ (measurableSet_of_mem_mInfty hs)
      (measure_lt_top_of_mem_mInfty hs).ne c ∈ c0Submodule 𝕜 E μ := by
  rw [indicatorConstLp_eq_linftyRestrictIndicator (measurableSet_of_mem_mInfty hs)
    (measure_lt_top_of_mem_mInfty hs).ne c]
  exact linftyRestrictIndicator_mem_c0Submodule hs _

/-- Indicator $\chi_s \in C_0(X, \mu)$ of a finite-measure measurable set
$s \in \mathscr{M}_\infty$. -/
noncomputable def c0Indicator (𝕜 : Type*) [NormedField 𝕜] {μ : Measure X}
    (s : Set X) (hs : s ∈ MInfty μ) : c0Submodule 𝕜 𝕜 μ :=
  ⟨indicatorConstLp ∞ (measurableSet_of_mem_mInfty hs) (measure_lt_top_of_mem_mInfty hs).ne 1,
    indicatorConstLp_mem_c0Submodule hs 1⟩

/-- Truncation $g \mapsto g \chi_s$ as an endomorphism of $C_0(X, \mu)$ for
$s \in \mathscr{M}_\infty$. -/
noncomputable def c0RestrictIndicator [NormedField 𝕜] [NormedSpace 𝕜 E]
    (s : Set X) (hs : s ∈ MInfty μ) (g : c0Submodule 𝕜 E μ) : c0Submodule 𝕜 E μ :=
  ⟨linftyRestrictIndicator s (measurableSet_of_mem_mInfty hs) g.1,
    linftyRestrictIndicator_mem_c0Submodule hs g.1⟩

private theorem integrable_l1_mul_linfty [RCLike 𝕜] (f : Lp 𝕜 1 μ) (g : Lp 𝕜 ∞ μ) :
    Integrable (fun x ↦ f x * g x) μ :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

private theorem norm_integral_l1_mul_linfty_le [RCLike 𝕜] (f : Lp 𝕜 1 μ) (g : Lp 𝕜 ∞ μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ ‖f‖ * ‖g‖ := by
  have hfin : eLpNorm f 1 μ * eLpNorm g ∞ μ ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g)
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul, ← ENNReal.ofReal_le_iff_le_toReal hfin,
    ofReal_norm]
  exact TauCeti.enorm_integral_mul_le (p := 1) (q := ∞)

/-- The continuous linear functional $T_f \in (C_0(X, \mu))^*$ associated to $f \in L^1(X, \mu)$
by $T_f(g) = \int_X f g \, d\mu$ (`main.tex:175`). -/
noncomputable def l1ToC0DualCLM (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X)
    (f : Lp 𝕜 1 μ) : StrongDual 𝕜 (c0Submodule 𝕜 𝕜 μ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, f x * (g.1 : X → 𝕜) x ∂μ
      map_add' := fun g₁ g₂ ↦ by
        have h_ae : (fun x ↦ f x * ((g₁ + g₂).1 : X → 𝕜) x) =ᵐ[μ]
            fun x ↦ f x * (g₁.1 : X → 𝕜) x + f x * (g₂.1 : X → 𝕜) x := by
          filter_upwards [Lp.coeFn_add g₁.1 g₂.1] with x hx
          change f x * ((g₁.1 + g₂.1 : Lp 𝕜 ∞ μ) x) = _
          rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae h_ae,
          integral_add (integrable_l1_mul_linfty f g₁.1) (integrable_l1_mul_linfty f g₂.1)]
      map_smul' := fun c g ↦ by
        have h_ae : (fun x ↦ f x * ((c • g).1 : X → 𝕜) x) =ᵐ[μ]
            fun x ↦ c • (f x * (g.1 : X → 𝕜) x) := by
          filter_upwards [Lp.coeFn_smul c g.1] with x hx
          change f x * ((c • g.1 : Lp 𝕜 ∞ μ) x) = _
          rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
        rw [integral_congr_ae h_ae, integral_smul, RingHom.id_apply] }
    ‖f‖ (fun g ↦ norm_integral_l1_mul_linfty_le f g.1)

@[simp]
theorem l1ToC0DualCLM_apply [RCLike 𝕜] (f : Lp 𝕜 1 μ) (g : c0Submodule 𝕜 𝕜 μ) :
    l1ToC0DualCLM 𝕜 μ f g = ∫ x, f x * (g.1 : X → 𝕜) x ∂μ := by rfl

private theorem eLpNorm_indicator_le_l1ToC0DualCLM [RCLike 𝕜] (f : Lp 𝕜 1 μ) {s : Set X}
    (hs : s ∈ MInfty μ) :
    eLpNorm (s.indicator ⇑f) 1 μ ≤ ‖l1ToC0DualCLM 𝕜 μ f‖ₑ := by
  have hs_meas : MeasurableSet s := measurableSet_of_mem_mInfty hs
  have hf_ind : MemLp (s.indicator ⇑f) 1 μ :=
    (Lp.memLp f).indicator hs_meas.nullMeasurableSet
  refine hf_ind.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := ∞) (by simp)
    fun g hg ↦ ?_
  let gs : c0Submodule 𝕜 𝕜 μ :=
    ⟨linftyRestrictIndicator s hs_meas (hg.toLp g), linftyRestrictIndicator_mem_c0Submodule hs _⟩
  have h_ae : (fun x ↦ s.indicator (⇑f) x * g x) =ᵐ[μ] fun x ↦ f x * (gs.1 : X → 𝕜) x := by
    filter_upwards [coeFn_linftyRestrictIndicator s hs_meas (hg.toLp g), hg.coeFn_toLp]
      with x h1 h2
    change s.indicator (⇑f) x * g x =
      f x * (linftyRestrictIndicator s hs_meas (hg.toLp g) : X → 𝕜) x
    rw [h1]; by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hx, h2]
    · simp [hx]
  have h_gs_le : ‖gs‖ₑ ≤ eLpNorm (⇑g) ∞ μ := by
    change ‖linftyRestrictIndicator s hs_meas (hg.toLp g)‖ₑ ≤ eLpNorm (⇑g) ∞ μ
    have h1 := norm_linftyRestrictIndicator_le s hs_meas (hg.toLp g)
    have h2 : ‖hg.toLp g‖ₑ ≤ eLpNorm (⇑g) ∞ μ := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae hg.coeFn_toLp]
    exact (eNorm_le_iff_norm_le.mpr h1).trans h2
  rw [integral_congr_ae h_ae, ← l1ToC0DualCLM_apply]
  exact (ContinuousLinearMap.le_opENorm _ _).trans (by gcongr)

theorem norm_l1ToC0DualCLM [RCLike 𝕜] (f : Lp 𝕜 1 μ) :
    ‖l1ToC0DualCLM 𝕜 μ f‖ = ‖f‖ := by
  apply le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _)
  rw [← eNorm_le_iff_norm_le, Lp.eNorm_def]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨φ, hφ_lt, hφ_mem⟩ :=
    (Lp.memLp f).exists_simpleFunc_eLpNorm_sub_lt (by simp) (ENNReal.coe_ne_zero.mpr hε.ne')
  set s : Set X := Function.support ⇑φ
  have hs_meas : MeasurableSet s := φ.measurableSet_support
  have hs_fin : μ s < ∞ := by
    have h_cof : ⇑φ =ᶠ[μ.cofinite] 0 :=
      SimpleFunc.integrable_iff_finMeasSupp.mp (memLp_one_iff_integrable.mp hφ_mem)
    rwa [Filter.EventuallyEq, Filter.eventually_iff, Measure.mem_cofinite] at h_cof
  have hs : s ∈ MInfty μ := mem_mInfty_iff.mpr ⟨hs_meas, hs_fin⟩
  have h_compl : eLpNorm (sᶜ.indicator ⇑f) 1 μ ≤ eLpNorm (⇑f - ⇑φ) 1 μ := by
    have h_eq : sᶜ.indicator ⇑f = sᶜ.indicator (⇑f - ⇑φ) := by
      ext x; by_cases hx : x ∈ sᶜ
      · have hx0 : φ x = 0 := by simpa [s, Function.mem_support] using hx
        simp [hx, hx0]
      · simp [hx]
    rw [h_eq]; exact eLpNorm_indicator_le (⇑f - ⇑φ) hs_meas.compl.nullMeasurableSet
  have h_split : ⇑f = s.indicator ⇑f + sᶜ.indicator ⇑f := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  calc eLpNorm f 1 μ
      = eLpNorm (s.indicator ⇑f + sᶜ.indicator ⇑f) 1 μ := by rw [← h_split]
    _ ≤ eLpNorm (s.indicator ⇑f) 1 μ + eLpNorm (sᶜ.indicator ⇑f) 1 μ := eLpNorm_add_le le_rfl
    _ ≤ ‖l1ToC0DualCLM 𝕜 μ f‖ₑ + eLpNorm (⇑f - ⇑φ) 1 μ :=
        add_le_add (eLpNorm_indicator_le_l1ToC0DualCLM f hs) h_compl
    _ ≤ ‖l1ToC0DualCLM 𝕜 μ f‖ₑ + ε := by gcongr

/-- The canonical linear isometry $L^1(X, \mu) \to (C_0(X, \mu))^*$ sending $f \in L^1(X, \mu)$ to
the continuous linear functional $T_f(g) = \int_X f g \, d\mu$ (`main.tex:175`). -/
noncomputable def l1ToC0Dual (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) :
    Lp 𝕜 1 μ →ₗᵢ[𝕜] StrongDual 𝕜 (c0Submodule 𝕜 𝕜 μ) where
  toFun := l1ToC0DualCLM 𝕜 μ
  map_add' f₁ f₂ := by
    ext g; simp only [l1ToC0DualCLM_apply, add_apply]
    have h_ae : (fun x ↦ (f₁ + f₂) x * (g.1 : X → 𝕜) x) =ᵐ[μ]
        fun x ↦ f₁ x * (g.1 : X → 𝕜) x + f₂ x * (g.1 : X → 𝕜) x := by
      filter_upwards [Lp.coeFn_add f₁ f₂] with x hx; rw [hx, Pi.add_apply, add_mul]
    rw [integral_congr_ae h_ae,
      integral_add (integrable_l1_mul_linfty f₁ g.1) (integrable_l1_mul_linfty f₂ g.1)]
  map_smul' c f := by
    ext g; simp only [l1ToC0DualCLM_apply, smul_apply, RingHom.id_apply]
    have h_ae : (fun x ↦ (c • f) x * (g.1 : X → 𝕜) x) =ᵐ[μ]
        fun x ↦ c • (f x * (g.1 : X → 𝕜) x) := by
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [integral_congr_ae h_ae, integral_smul]
  norm_map' := norm_l1ToC0DualCLM

@[simp]
theorem l1ToC0Dual_apply [RCLike 𝕜] (f : Lp 𝕜 1 μ) (g : c0Submodule 𝕜 𝕜 μ) :
    l1ToC0Dual 𝕜 μ f g = ∫ x, f x * (g.1 : X → 𝕜) x ∂μ := by rfl

end L1ToC0Dual

/-! ### Theorem 4.1: Dual of $C_0$ is $L^1$ iff $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$ -/

section Theorem4_1

variable {μ : Measure X}

/-- An atom of finite positive measure $A \in \mathscr{M}_0 \cap \mathscr{M}_\infty$
(`main.tex:171`). -/
def IsFiniteAtom (μ : Measure X) (A : Set X) : Prop :=
  A ∈ MZero μ ∧ A ∈ MInfty μ ∧
    ∀ B : Set X, MeasurableSet B → B ⊆ A → μ B = 0 ∨ μ (A \ B) = 0

private theorem exists_ae_eq_const_real_of_isFiniteAtom {A : Set X} (hA : IsFiniteAtom μ A)
    {u : X → ℝ} (hu : Measurable u) :
    ∃ c : ℝ, ∀ᵐ x ∂μ.restrict A, u x = c := by
  have hA_meas : MeasurableSet A := measurableSet_of_mem_mInfty hA.2.1
  have hA_pos : 0 < μ A := (mem_mZero_iff.mp hA.1).2
  set S : Set ℝ := {t : ℝ | μ (A ∩ {x | u x ≤ t}) = 0}
  have hS_dich : ∀ t : ℝ, t ∈ S ∨ μ (A \ (A ∩ {x | u x ≤ t})) = 0 := fun t ↦
    hA.2.2 (A ∩ {x | u x ≤ t}) (hA_meas.inter (measurableSet_le hu measurable_const))
      inter_subset_left
  have hS_mono : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ → t₂ ∈ S → t₁ ∈ S := fun t₁ t₂ hle ht₂ ↦
    measure_mono_null (inter_subset_inter_right A fun _ hx ↦ le_trans hx hle) ht₂
  have hS_bdd : BddAbove S := by
    by_contra h_unbdd
    have h_all : ∀ n : ℕ, μ (A ∩ {x | u x ≤ (n : ℝ)}) = 0 := fun n ↦
      let ⟨t, htS, hnt⟩ := not_bddAbove_iff.mp h_unbdd (n : ℝ); hS_mono hnt.le htS
    have h_union : A ⊆ ⋃ n : ℕ, (A ∩ {x | u x ≤ (n : ℝ)}) := fun x hxA ↦
      let ⟨n, hn⟩ := exists_nat_ge (u x); mem_iUnion.mpr ⟨n, hxA, hn⟩
    exact hA_pos.ne' (measure_mono_null h_union (measure_iUnion_null h_all))
  have hS_nonempty : S.Nonempty := by
    by_contra h_empty
    have h_compl : ∀ n : ℕ, μ (A \ (A ∩ {x | u x ≤ -(n : ℝ)})) = 0 := fun n ↦
      (hS_dich (-(n : ℝ))).resolve_left (by simp [not_nonempty_iff_eq_empty.mp h_empty])
    have h_cover : A ⊆ ⋃ n : ℕ, (A \ (A ∩ {x | u x ≤ -(n : ℝ)})) := fun x hxA ↦
      let ⟨n, hn⟩ := exists_nat_gt (-u x)
      mem_iUnion.mpr ⟨n, hxA, fun h ↦ (neg_lt.mp hn).not_ge h.2⟩
    exact hA_pos.ne' (measure_mono_null h_cover (measure_iUnion_null h_compl))
  set c : ℝ := sSup S
  have h_lower : ∀ n : ℕ, μ (A ∩ {x | u x ≤ c - ((n : ℝ) + 1)⁻¹}) = 0 := fun n ↦
    let ⟨t, htS, hlt_t⟩ := exists_lt_of_lt_csSup hS_nonempty (sub_lt_self c (by positivity))
    hS_mono hlt_t.le htS
  have h_upper : ∀ n : ℕ, μ (A \ (A ∩ {x | u x ≤ c + ((n : ℝ) + 1)⁻¹})) = 0 := fun n ↦
    (hS_dich (c + ((n : ℝ) + 1)⁻¹)).resolve_left fun hmem ↦
      (le_csSup hS_bdd hmem).not_gt (lt_add_of_pos_right c (by positivity))
  have h_neq_null : μ (A ∩ {x | u x ≠ c}) = 0 := by
    refine measure_mono_null (fun x ⟨hxA, hne⟩ ↦ ?_)
      (measure_union_null (measure_iUnion_null h_lower) (measure_iUnion_null h_upper))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact Or.inl (mem_iUnion.mpr ⟨n, hxA, by rw [mem_ofPred_eq, ← one_div]; linarith⟩)
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      exact Or.inr (mem_iUnion.mpr ⟨n, hxA,
        by simp only [mem_inter_iff, hxA, true_and, mem_ofPred_eq, not_le, ← one_div]; linarith⟩)
  refine ⟨c, (ae_restrict_iff' hA_meas).mpr ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h_neq_null] with x hx hxA
  by_contra hne; exact hx ⟨hxA, hne⟩

private theorem exists_ae_eq_const_of_isFiniteAtom [RCLike 𝕜] {A : Set X}
    (hA : IsFiniteAtom μ A) (g : Lp 𝕜 ∞ μ) :
    ∃ b : 𝕜, ∀ᵐ x ∂μ.restrict A, (g : X → 𝕜) x = b := by
  set g' := (Lp.aestronglyMeasurable g).mk g
  have hg'_ae : (g : X → 𝕜) =ᵐ[μ] g' := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hg'_meas := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  obtain ⟨c₁, hc₁⟩ := exists_ae_eq_const_real_of_isFiniteAtom hA
    (RCLike.continuous_re.measurable.comp hg'_meas)
  obtain ⟨c₂, hc₂⟩ := exists_ae_eq_const_real_of_isFiniteAtom hA
    (RCLike.continuous_im.measurable.comp hg'_meas)
  refine ⟨(c₁ : 𝕜) + (c₂ : 𝕜) * RCLike.I, ?_⟩
  filter_upwards [ae_restrict_of_ae hg'_ae, hc₁, hc₂] with x hx h1 h2
  change RCLike.re (g' x) = c₁ at h1
  change RCLike.im (g' x) = c₂ at h2
  rw [hx, ← RCLike.re_add_im (g' x), h1, h2]

private theorem exists_disjoint_atoms_of_measure_lt {c₀ : ℝ≥0∞}
    (hc₀_le : ∀ s ∈ MZero μ, c₀ ≤ μ s) :
    ∀ (n : ℕ) {s : Set X}, s ∈ MInfty μ → μ s < (n + 1 : ℕ) * c₀ →
      ∃ (k : ℕ) (F : Fin k → Set X),
        (∀ i, IsFiniteAtom μ (F i) ∧ F i ⊆ s) ∧
        Pairwise (Function.onFun Disjoint F) ∧
        μ (s \ ⋃ i, F i) = 0
  | 0, s, hs, hlt => by
    by_cases hs0 : μ s = 0
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simpa using hs0⟩
    · simp only [zero_add, Nat.cast_one, one_mul] at hlt
      exact (hlt.not_ge (hc₀_le s
        (mem_mZero_iff.mpr ⟨measurableSet_of_mem_mInfty hs, pos_iff_ne_zero.mpr hs0⟩))).elim
  | n + 1, s, hs, hlt => by
    have hs_meas : MeasurableSet s := measurableSet_of_mem_mInfty hs
    have hs_fin : μ s < ∞ := measure_lt_top_of_mem_mInfty hs
    by_cases hs0 : μ s = 0
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simpa using hs0⟩
    · have hs_zero : s ∈ MZero μ :=
        mem_mZero_iff.mpr ⟨hs_meas, pos_iff_ne_zero.mpr hs0⟩
      by_cases hatom : IsFiniteAtom μ s
      · refine ⟨1, fun _ ↦ s, fun _ ↦ ⟨hatom, Subset.rfl⟩,
          fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_⟩
        have : (⋃ _ : Fin 1, s) = s := iUnion_const s; simp [this]
      · simp only [IsFiniteAtom, hs_zero, hs, true_and, not_forall, not_or] at hatom
        obtain ⟨B, hB_meas, hBs, hB0, hsdB0⟩ := hatom
        have hB_fin : B ∈ MInfty μ :=
          mem_mInfty_iff.mpr ⟨hB_meas, (measure_mono hBs).trans_lt hs_fin⟩
        have hsdB_meas : MeasurableSet (s \ B) := hs_meas.diff hB_meas
        have hsdB_fin : s \ B ∈ MInfty μ :=
          mem_mInfty_iff.mpr ⟨hsdB_meas, (measure_mono Set.sdiff_subset).trans_lt hs_fin⟩
        have h_add : μ B + μ (s \ B) = μ s := by
          rw [← measure_union disjoint_sdiff_self_right hsdB_meas, Set.union_sdiff_cancel hBs]
        have hB_lt : μ B < (n + 1 : ℕ) * c₀ := by
          by_contra! hge
          refine hlt.not_ge (h_add ▸ ?_)
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          exact add_le_add hge
            (hc₀_le (s \ B) (mem_mZero_iff.mpr ⟨hsdB_meas, pos_iff_ne_zero.mpr hsdB0⟩))
        have hsdB_lt : μ (s \ B) < (n + 1 : ℕ) * c₀ := by
          by_contra! hge
          refine hlt.not_ge (h_add ▸ ?_)
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (μ B)]
          exact add_le_add hge (hc₀_le B (mem_mZero_iff.mpr ⟨hB_meas, pos_iff_ne_zero.mpr hB0⟩))
        obtain ⟨k₁, F₁, hF₁, hdisj₁, hnull₁⟩ :=
          exists_disjoint_atoms_of_measure_lt hc₀_le n hB_fin hB_lt
        obtain ⟨k₂, F₂, hF₂, hdisj₂, hnull₂⟩ :=
          exists_disjoint_atoms_of_measure_lt hc₀_le n hsdB_fin hsdB_lt
        refine ⟨k₁ + k₂, Fin.append F₁ F₂, ?_, ?_, ?_⟩
        · intro i
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
            simp only [Fin.append_left, Fin.append_right]
          · exact ⟨(hF₁ i₁).1, (hF₁ i₁).2.trans hBs⟩
          · exact ⟨(hF₂ i₂).1, (hF₂ i₂).2.trans Set.sdiff_subset⟩
        · intro i j
          dsimp only [Function.onFun]
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
            refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;>
            intro hij <;> simp only [Fin.append_left, Fin.append_right]
          · exact hdisj₁ fun h ↦ hij (congrArg (Fin.castAdd k₂) h)
          · exact Disjoint.mono (hF₁ i₁).2 (hF₂ j₂).2 disjoint_sdiff_self_right
          · exact (Disjoint.mono (hF₁ j₁).2 (hF₂ i₂).2 disjoint_sdiff_self_right).symm
          · exact hdisj₂ fun h ↦ hij (congrArg (Fin.natAdd k₁) h)
        · have h_sub : s \ ⋃ i, Fin.append F₁ F₂ i ⊆
              (B \ ⋃ i₁, F₁ i₁) ∪ ((s \ B) \ ⋃ i₂, F₂ i₂) := by
            rintro x ⟨hxs, hxU⟩
            simp only [mem_iUnion, not_exists] at hxU
            by_cases hxB : x ∈ B
            · exact Or.inl ⟨hxB, mem_iUnion.not.mpr fun ⟨i₁, hi₁⟩ ↦
                hxU (Fin.castAdd k₂ i₁) (by simpa [Fin.append_left] using hi₁)⟩
            · exact Or.inr ⟨⟨hxs, hxB⟩, mem_iUnion.not.mpr fun ⟨i₂, hi₂⟩ ↦
                hxU (Fin.natAdd k₁ i₂) (by simpa [Fin.append_right] using hi₂)⟩
          exact measure_mono_null h_sub (measure_union_null hnull₁ hnull₂)

variable [RCLike 𝕜]

private theorem lp_coeFn_sum {ι E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (s : Finset ι) (u : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, u i) =ᵐ[μ] ∑ i ∈ s, ⇑(u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Lp.coeFn_zero E p μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.add_apply]

private theorem exists_l1_on_mInfty_of_iInf_pos (h_inf : 0 < ⨅ s ∈ MZero μ, μ s)
    (T : StrongDual 𝕜 (c0Submodule 𝕜 𝕜 μ)) (s : Set X) (hs : s ∈ MInfty μ) :
    ∃ f_s : Lp 𝕜 1 μ,
      (∀ᵐ x ∂μ, x ∉ s → f_s x = 0) ∧
      ∀ g : c0Submodule 𝕜 𝕜 μ, l1ToC0Dual 𝕜 μ f_s g = T (c0RestrictIndicator s hs g) := by
  set c₀ : ℝ≥0∞ := min 1 (⨅ t ∈ MZero μ, μ t)
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one h_inf
  have hc₀_top : c₀ ≠ ∞ := (min_le_left 1 _).trans_lt ENNReal.one_lt_top |>.ne
  have hc₀_le : ∀ t ∈ MZero μ, c₀ ≤ μ t := fun t ht ↦
    (min_le_right 1 _).trans (iInf₂_le t ht)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt
    (ENNReal.div_lt_top (measure_lt_top_of_mem_mInfty hs).ne hc₀_pos.ne').ne
  have h_lt : μ s < (n + 1 : ℕ) * c₀ :=
    ((ENNReal.div_lt_iff (Or.inl hc₀_pos.ne') (Or.inl hc₀_top)).mp hn).trans_le
      (by gcongr; exact Nat.le_succ n)
  obtain ⟨k, F, hF, hdisj, hnull⟩ := exists_disjoint_atoms_of_measure_lt hc₀_le n hs h_lt
  have hFi_fin : ∀ i, F i ∈ MInfty μ := fun i ↦ (hF i).1.2.1
  have hFi_meas : ∀ i, MeasurableSet (F i) := fun i ↦ measurableSet_of_mem_mInfty (hFi_fin i)
  have hFi_lt : ∀ i, μ (F i) < ∞ := fun i ↦ measure_lt_top_of_mem_mInfty (hFi_fin i)
  have hFi_pos : ∀ i, 0 < μ (F i) := fun i ↦ (mem_mZero_iff.mp (hF i).1.1).2
  let a : Fin k → 𝕜 := fun i ↦ T (c0Indicator 𝕜 (F i) (hFi_fin i))
  let f_s : Lp 𝕜 1 μ :=
    ∑ i : Fin k, ((μ.real (F i))⁻¹ • a i) • indicatorConstLp 1 (hFi_meas i) (hFi_lt i).ne 1
  refine ⟨f_s, ?_, fun g ↦ ?_⟩
  · have h_term_ae : ∀ i : Fin k, ∀ᵐ x ∂μ, x ∉ s →
        (((μ.real (F i))⁻¹ • a i) •
          indicatorConstLp 1 (hFi_meas i) (hFi_lt i).ne (1 : 𝕜)) x = 0 := fun i ↦ by
      filter_upwards [Lp.coeFn_smul ((μ.real (F i))⁻¹ • a i)
          (indicatorConstLp 1 (hFi_meas i) (hFi_lt i).ne (1 : 𝕜)),
        (indicatorConstLp_coeFn :
          ⇑(indicatorConstLp 1 (hFi_meas i) (hFi_lt i).ne (1 : 𝕜)) =ᵐ[μ]
            (F i).indicator fun _ ↦ (1 : 𝕜))] with x h1 h2 hxs
      rw [h1, Pi.smul_apply, h2, indicator_of_notMem (fun hx ↦ hxs ((hF i).2 hx)), smul_zero]
    filter_upwards [lp_coeFn_sum (Finset.univ : Finset (Fin k))
      (fun i ↦ ((μ.real (F i))⁻¹ • a i) •
        indicatorConstLp 1 (hFi_meas i) (hFi_lt i).ne (1 : 𝕜)),
      ae_all_iff.mpr h_term_ae] with x hx1 hx2 hxs
    rw [hx1, Finset.sum_apply, Finset.sum_eq_zero fun i _ ↦ hx2 i hxs]
  · choose b hb using fun i : Fin k ↦ exists_ae_eq_const_of_isFiniteAtom (hF i).1 g.1
    have h_ae_i : ∀ᵐ x ∂μ, ∀ i : Fin k, x ∈ F i → (g.1 : X → 𝕜) x = b i :=
      ae_all_iff.mpr fun i ↦ (ae_restrict_iff' (hFi_meas i)).mp (hb i)
    have h_g_decomp : c0RestrictIndicator s hs g =
        ∑ i : Fin k, b i • c0Indicator 𝕜 (F i) (hFi_fin i) := by
      apply Subtype.ext
      change linftyRestrictIndicator s (measurableSet_of_mem_mInfty hs) g.1 =
        (∑ i : Fin k, b i • c0Indicator 𝕜 (F i) (hFi_fin i) : c0Submodule 𝕜 𝕜 μ).1
      rw [Submodule.coe_sum]; apply Lp.ext
      have h_ind_ae : ∀ᵐ x ∂μ, ∀ i : Fin k,
          (((b i • c0Indicator 𝕜 (F i) (hFi_fin i)).1 : Lp 𝕜 ∞ μ) : X → 𝕜) x =
            (F i).indicator (fun _ ↦ b i) x :=
        ae_all_iff.mpr fun i ↦ by
          filter_upwards [Lp.coeFn_smul (b i)
              (indicatorConstLp ∞ (hFi_meas i) (hFi_lt i).ne (1 : 𝕜)),
            (indicatorConstLp_coeFn :
              ⇑(indicatorConstLp ∞ (hFi_meas i) (hFi_lt i).ne (1 : 𝕜)) =ᵐ[μ]
                (F i).indicator fun _ ↦ (1 : 𝕜))] with x h1 h2
          change (b i • indicatorConstLp ∞ (hFi_meas i) (hFi_lt i).ne (1 : 𝕜) : Lp 𝕜 ∞ μ) x = _
          rw [h1, Pi.smul_apply, h2]; by_cases hx : x ∈ F i <;> simp [hx]
      filter_upwards [coeFn_linftyRestrictIndicator s (measurableSet_of_mem_mInfty hs) g.1,
        lp_coeFn_sum (Finset.univ : Finset (Fin k))
          (fun i ↦ (b i • c0Indicator 𝕜 (F i) (hFi_fin i)).1),
        h_ind_ae, h_ae_i, measure_eq_zero_iff_ae_notMem.mp hnull]
        with x h_lhs h_rhs h_ind h_b h_not_diff
      rw [h_lhs, h_rhs, Finset.sum_apply]
      by_cases hxs : x ∈ s
      · rw [indicator_of_mem hxs]
        have hxU : x ∈ ⋃ i, F i := by by_contra hxU; exact h_not_diff ⟨hxs, hxU⟩
        obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hxU
        rw [h_b i₀ hi₀, Finset.sum_eq_single i₀]
        · rw [h_ind i₀, indicator_of_mem hi₀]
        · intro j _ hj
          rw [h_ind j, indicator_of_notMem (Set.disjoint_left.mp (hdisj hj.symm) hi₀)]
        · exact fun hi₀_mem ↦ (hi₀_mem (Finset.mem_univ i₀)).elim
      · rw [indicator_of_notMem hxs, eq_comm]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [h_ind i, indicator_of_notMem (fun hx ↦ hxs ((hF i).2 hx))]
    have h_int_i : ∀ i : Fin k,
        l1ToC0Dual 𝕜 μ (indicatorConstLp 1 (hFi_meas i) (hFi_lt i).ne 1) g =
          (μ.real (F i)) • b i := fun i ↦ by
      rw [l1ToC0Dual_apply]
      have h_mul : (fun x ↦ indicatorConstLp 1 (hFi_meas i) (hFi_lt i).ne (1 : 𝕜) x *
          (g.1 : X → 𝕜) x) =ᵐ[μ] (F i).indicator fun _ ↦ b i := by
        filter_upwards [(indicatorConstLp_coeFn :
            ⇑(indicatorConstLp 1 (hFi_meas i) (hFi_lt i).ne (1 : 𝕜)) =ᵐ[μ]
              (F i).indicator fun _ ↦ (1 : 𝕜)), h_ae_i] with x h1 h2
        rw [h1]; by_cases hx : x ∈ F i
        · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul, h2 i hx]
        · simp [hx]
      rw [integral_congr_ae h_mul, integral_indicator (hFi_meas i), setIntegral_const]
    rw [h_g_decomp, map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, h_int_i i]
    have h_ne : μ.real (F i) ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨(hFi_pos i).ne', (hFi_lt i).ne⟩
    rw [smul_eq_mul, smul_mul_smul_comm, inv_mul_cancel₀ h_ne, one_smul, mul_comm, ← smul_eq_mul]

private theorem norm_add_eq_of_ae_disjoint_support {s : Set X} {u₁ u₂ : Lp 𝕜 1 μ}
    (hu₁ : ∀ᵐ x ∂μ, x ∉ s → u₁ x = 0) (hu₂ : ∀ᵐ x ∂μ, x ∈ s → u₂ x = 0) :
    ‖u₁ + u₂‖ = ‖u₁‖ + ‖u₂‖ := by
  have h_enorm : ∀ᵐ x ∂μ, ‖(u₁ + u₂) x‖ₑ = ‖u₁ x‖ₑ + ‖u₂ x‖ₑ := by
    filter_upwards [Lp.coeFn_add u₁ u₂, hu₁, hu₂] with x hadd h1 h2
    rw [hadd, Pi.add_apply]; by_cases hxs : x ∈ s <;> simp [h1, h2, hxs]
  have h_eLp : eLpNorm (u₁ + u₂) 1 μ = eLpNorm u₁ 1 μ + eLpNorm u₂ 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      lintegral_congr_ae h_enorm, lintegral_add_left' (Lp.aestronglyMeasurable u₁).eNorm]
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, h_eLp,
    ENNReal.toReal_add (Lp.eLpNorm_ne_top u₁) (Lp.eLpNorm_ne_top u₂)]

/-- Union closure of $\mathscr{M}_\infty$. -/
theorem union_mem_mInfty_duality {s t : Set X} (hs : s ∈ MInfty μ) (ht : t ∈ MInfty μ) :
    s ∪ t ∈ MInfty μ :=
  mem_mInfty_iff.mpr ⟨(measurableSet_of_mem_mInfty hs).union (measurableSet_of_mem_mInfty ht),
    (measure_union_le s t).trans_lt (ENNReal.add_lt_top.mpr
      ⟨measure_lt_top_of_mem_mInfty hs, measure_lt_top_of_mem_mInfty ht⟩)⟩

/-- Difference closure of $\mathscr{M}_\infty$. -/
theorem diff_mem_mInfty_duality {s t : Set X} (hs : s ∈ MInfty μ) (ht : t ∈ MInfty μ) :
    s \ t ∈ MInfty μ :=
  mem_mInfty_iff.mpr ⟨(measurableSet_of_mem_mInfty hs).diff (measurableSet_of_mem_mInfty ht),
    (measure_mono Set.sdiff_subset).trans_lt (measure_lt_top_of_mem_mInfty hs)⟩

private theorem c0RestrictIndicator_union_disjoint {s t : Set X}
    (hs : s ∈ MInfty μ) (ht : t ∈ MInfty μ) (hd : Disjoint s t) (g : c0Submodule 𝕜 𝕜 μ) :
    c0RestrictIndicator (s ∪ t) (union_mem_mInfty_duality hs ht) g =
      c0RestrictIndicator s hs g + c0RestrictIndicator t ht g := by
  apply Subtype.ext; apply Lp.ext
  have hs_meas := measurableSet_of_mem_mInfty hs
  have ht_meas := measurableSet_of_mem_mInfty ht
  filter_upwards [coeFn_linftyRestrictIndicator (s ∪ t) (hs_meas.union ht_meas) g.1,
    Lp.coeFn_add (linftyRestrictIndicator s hs_meas g.1) (linftyRestrictIndicator t ht_meas g.1),
    coeFn_linftyRestrictIndicator s hs_meas g.1,
    coeFn_linftyRestrictIndicator t ht_meas g.1] with x h1 h2 h3 h4
  change linftyRestrictIndicator (s ∪ t) (hs_meas.union ht_meas) g.1 x =
    (linftyRestrictIndicator s hs_meas g.1 + linftyRestrictIndicator t ht_meas g.1) x
  rw [h1, h2, Pi.add_apply, h3, h4, indicator_union_of_disjoint hd]

private theorem l1ToC0Dual_surjective_of_iInf_pos (h_inf : 0 < ⨅ s ∈ MZero μ, μ s) :
    Function.Surjective (l1ToC0Dual 𝕜 μ) := by
  intro T
  choose fs hfs_supp hfs_eq using fun s : MInfty μ ↦
    exists_l1_on_mInfty_of_iInf_pos h_inf T s.1 s.2
  have hfs_bound : ∀ s : MInfty μ, ‖fs s‖ ≤ ‖T‖ := fun s ↦ by
    rw [← (l1ToC0Dual 𝕜 μ).norm_map (fs s)]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun g ↦ ?_
    rw [hfs_eq s g]
    exact (ContinuousLinearMap.le_opNorm T _).trans (mul_le_mul_of_nonneg_left
      (norm_linftyRestrictIndicator_le s.1 (measurableSet_of_mem_mInfty s.2) g.1) (norm_nonneg T))
  have hfs_disj_add : ∀ (s t : MInfty μ), Disjoint s.1 t.1 →
      fs ⟨s.1 ∪ t.1, union_mem_mInfty_duality s.2 t.2⟩ = fs s + fs t := fun s t hd ↦ by
    apply (l1ToC0Dual 𝕜 μ).injective; ext g
    rw [map_add, add_apply, hfs_eq, hfs_eq, hfs_eq,
      c0RestrictIndicator_union_disjoint s.2 t.2 hd g, map_add]
  have hfs_disj_norm : ∀ (s t : MInfty μ), Disjoint s.1 t.1 →
      ‖fs ⟨s.1 ∪ t.1, union_mem_mInfty_duality s.2 t.2⟩‖ = ‖fs s‖ + ‖fs t‖ := fun s t hd ↦ by
    rw [hfs_disj_add s t hd]
    refine norm_add_eq_of_ae_disjoint_support (hfs_supp s) ?_
    filter_upwards [hfs_supp t] with x hxt hxs; exact hxt (Set.disjoint_left.mp hd hxs)
  have hfs_sub : ∀ (s u : MInfty μ), s.1 ⊆ u.1 →
      fs u - fs s = fs ⟨u.1 \ s.1, diff_mem_mInfty_duality u.2 s.2⟩ ∧
      ‖fs u - fs s‖ = ‖fs u‖ - ‖fs s‖ := fun s u hsu ↦ by
    set d : MInfty μ := ⟨u.1 \ s.1, diff_mem_mInfty_duality u.2 s.2⟩
    have hu_eq : u = ⟨s.1 ∪ d.1, union_mem_mInfty_duality s.2 d.2⟩ :=
      Subtype.ext (Set.union_sdiff_cancel hsu).symm
    have h_add : fs u = fs s + fs d := by
      conv_lhs => rw [hu_eq]
      exact hfs_disj_add s d disjoint_sdiff_self_right
    have h_norm : ‖fs u‖ = ‖fs s‖ + ‖fs d‖ := by
      conv_lhs => rw [hu_eq]
      exact hfs_disj_norm s d disjoint_sdiff_self_right
    exact ⟨by rw [h_add, add_sub_cancel_left],
      by rw [h_norm, h_add, add_sub_cancel_left, add_sub_cancel_left]⟩
  have h_bdd : BddAbove (range fun s : MInfty μ ↦ ‖fs s‖) :=
    ⟨‖T‖, by rintro _ ⟨s, rfl⟩; exact hfs_bound s⟩
  set M : ℝ := ⨆ s : MInfty μ, ‖fs s‖
  have ha_ex : ∀ n : ℕ, ∃ a : MInfty μ, M - ((n : ℝ) + 1)⁻¹ < ‖fs a‖ := fun n ↦
    exists_lt_of_lt_ciSup (f := fun s : MInfty μ ↦ ‖fs s‖) (sub_lt_self M (by positivity))
  choose a ha using ha_ex
  let S : ℕ → MInfty μ := fun n ↦
    Nat.recOn n (a 0) fun k ih ↦
      ⟨ih.1 ∪ (a (k + 1)).1, union_mem_mInfty_duality ih.2 (a (k + 1)).2⟩
  have hS_mono : ∀ ⦃n m : ℕ⦄, n ≤ m → (S n).1 ⊆ (S m).1 :=
    monotone_nat_of_le_succ fun _ ↦ subset_union_left
  have ha_sub_S : ∀ n : ℕ, (a n).1 ⊆ (S n).1 := fun n ↦ by
    cases n with | zero => exact Subset.rfl | succ _ => exact subset_union_right
  have hS_lower : ∀ n : ℕ, M - ((n : ℝ) + 1)⁻¹ ≤ ‖fs (S n)‖ := fun n ↦ by
    have h_diff := (hfs_sub (a n) (S n) (ha_sub_S n)).2
    have h_nn := norm_nonneg (fs (S n) - fs (a n))
    have h_gt := ha n
    linarith
  have hS_upper : ∀ n : ℕ, ‖fs (S n)‖ ≤ M := fun n ↦ le_ciSup h_bdd (S n)
  have h_cauchy : CauchySeq (fun n ↦ fs (S n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hN_le : ((N : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hN
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]
    rcases le_total n m with hnm | hmn
    · rw [norm_sub_rev, (hfs_sub (S n) (S m) (hS_mono hnm)).2]
      have := hS_upper m; have := hS_lower n
      have : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
      linarith
    · rw [(hfs_sub (S m) (S n) (hS_mono hmn)).2]
      have := hS_upper n; have := hS_lower m
      have : ((m : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
      linarith
  obtain ⟨f, hf_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
  refine ⟨f, ?_⟩
  have h_on_trunc : ∀ (t : MInfty μ) (g : c0Submodule 𝕜 𝕜 μ),
      l1ToC0Dual 𝕜 μ f (c0RestrictIndicator t.1 t.2 g) = T (c0RestrictIndicator t.1 t.2 g) := by
    intro t g
    set gt : c0Submodule 𝕜 𝕜 μ := c0RestrictIndicator t.1 t.2 g
    let U : ℕ → MInfty μ := fun n ↦ ⟨(S n).1 ∪ t.1, union_mem_mInfty_duality (S n).2 t.2⟩
    let D : ℕ → MInfty μ := fun n ↦ ⟨t.1 \ (S n).1, diff_mem_mInfty_duality t.2 (S n).2⟩
    have hU_eq : ∀ n : ℕ, U n = ⟨(S n).1 ∪ (D n).1, union_mem_mInfty_duality (S n).2 (D n).2⟩ :=
      fun n ↦ Subtype.ext Set.union_sdiff_self.symm
    have h_fs_U : ∀ n : ℕ, fs (U n) = fs (S n) + fs (D n) := fun n ↦ by
      rw [hU_eq n]; exact hfs_disj_add (S n) (D n) disjoint_sdiff_self_right
    have h_norm_D : ∀ n : ℕ, ‖fs (D n)‖ ≤ ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      have h_norm_U : ‖fs (U n)‖ = ‖fs (S n)‖ + ‖fs (D n)‖ := by
        rw [hU_eq n]; exact hfs_disj_norm (S n) (D n) disjoint_sdiff_self_right
      have := le_ciSup h_bdd (U n); have := hS_lower n; linarith
    have h_gt_U : ∀ n : ℕ, c0RestrictIndicator (U n).1 (U n).2 gt = gt := fun n ↦ by
      apply Subtype.ext; apply Lp.ext
      have hU_meas := measurableSet_of_mem_mInfty (U n).2
      have ht_meas := measurableSet_of_mem_mInfty t.2
      filter_upwards [coeFn_linftyRestrictIndicator (U n).1 hU_meas gt.1,
        coeFn_linftyRestrictIndicator t.1 ht_meas g.1] with x h1 h2
      change linftyRestrictIndicator (U n).1 hU_meas gt.1 x = gt.1 x
      have h2' : gt.1 x = t.1.indicator (⇑g.1) x := h2
      rw [h1]; by_cases hxU : x ∈ (U n).1
      · rw [indicator_of_mem hxU]
      · rw [indicator_of_notMem hxU, h2', indicator_of_notMem (fun hxt ↦ hxU (Or.inr hxt))]
    have h_T_gt : ∀ n : ℕ,
        T gt = l1ToC0Dual 𝕜 μ (fs (S n)) gt + l1ToC0Dual 𝕜 μ (fs (D n)) gt := fun n ↦ by
      conv_lhs => rw [← h_gt_U n, ← hfs_eq (U n) gt, h_fs_U n, map_add, add_apply]
    have h_tendsto_S : Tendsto (fun n ↦ l1ToC0Dual 𝕜 μ (fs (S n)) gt) atTop
        (𝓝 (l1ToC0Dual 𝕜 μ f gt)) :=
      ((ContinuousLinearMap.apply 𝕜 𝕜 gt).continuous.comp
        (l1ToC0Dual 𝕜 μ).continuous).tendsto f |>.comp hf_lim
    have h_lim0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ‖gt‖) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖gt‖
    have h_tendsto_D : Tendsto (fun n ↦ l1ToC0Dual 𝕜 μ (fs (D n)) gt) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_lim0
      rw [sub_zero]
      calc ‖l1ToC0Dual 𝕜 μ (fs (D n)) gt‖
          ≤ ‖l1ToC0Dual 𝕜 μ (fs (D n))‖ * ‖gt‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fs (D n)‖ * ‖gt‖ := by rw [(l1ToC0Dual 𝕜 μ).norm_map]
        _ ≤ ((n : ℝ) + 1)⁻¹ * ‖gt‖ := mul_le_mul_of_nonneg_right (h_norm_D n) (norm_nonneg _)
    have h_sum_lim := h_tendsto_S.add h_tendsto_D
    simp_rw [← h_T_gt, add_zero] at h_sum_lim
    exact tendsto_nhds_unique h_sum_lim tendsto_const_nhds
  ext g
  apply eq_of_sub_eq_zero; rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  set C : ℝ := ‖l1ToC0Dual 𝕜 μ f - T‖ + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨s, hs, hgs⟩ := (memC0_def g.1).mp (mem_c0Submodule_iff.mp g.2) (ε / C) (div_pos hε hC_pos)
  set gs : c0Submodule 𝕜 𝕜 μ := c0RestrictIndicator s hs g
  have h_norm_sub : ‖g - gs‖ < ε / C := by
    change ‖(g - gs).1‖ < ε / C; rw [Submodule.coe_sub]
    have h_val : g.1 - gs.1 =
        linftyRestrictIndicator sᶜ (measurableSet_of_mem_mInfty hs).compl g.1 := by
      apply Lp.ext; have hs_meas := measurableSet_of_mem_mInfty hs
      filter_upwards [Lp.coeFn_sub g.1 gs.1, coeFn_linftyRestrictIndicator s hs_meas g.1,
        coeFn_linftyRestrictIndicator sᶜ hs_meas.compl g.1] with x h1 h2 h3
      have h2' : gs.1 x = s.indicator (⇑g.1) x := h2
      rw [h1, Pi.sub_apply, h2', h3]; by_cases hxs : x ∈ s <;> simp [hxs]
    rwa [h_val]
  have h_eq_gs : (l1ToC0Dual 𝕜 μ f - T) gs = 0 := by
    rw [sub_apply, sub_eq_zero]; exact h_on_trunc ⟨s, hs⟩ g
  have h_apply : l1ToC0Dual 𝕜 μ f g - T g = (l1ToC0Dual 𝕜 μ f - T) (g - gs) := by
    rw [map_sub, h_eq_gs, sub_zero, sub_apply]
  rw [h_apply]
  calc ‖(l1ToC0Dual 𝕜 μ f - T) (g - gs)‖
      ≤ ‖l1ToC0Dual 𝕜 μ f - T‖ * ‖g - gs‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (ε / C) := mul_le_mul (by linarith) h_norm_sub.le (norm_nonneg _) hC_pos.le
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private def smallSubsets (μ : Measure X) (R : Set X) : Set (Set X) :=
  {B : Set X | B ∈ MZero μ ∧ B ∈ MInfty μ ∧ B ⊆ R}

private theorem iInf_smallSubsets_univ_eq_zero (h_inf : (⨅ s ∈ MZero μ, μ s) = 0) :
    (⨅ B ∈ smallSubsets μ univ, μ B) = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨s, hs_zero, hs_min⟩ : ∃ s ∈ MZero μ, μ s < min ε 1 := by
    simpa only [iInf_lt_iff, exists_prop] using
      (h_inf.symm ▸ lt_min hε zero_lt_one : (⨅ s ∈ MZero μ, μ s) < min ε 1)
  have hs_fin : s ∈ MInfty μ :=
    mem_mInfty_iff.mpr ⟨(mem_mZero_iff.mp hs_zero).1,
      (hs_min.trans_le (min_le_right _ _)).trans ENNReal.one_lt_top⟩
  exact (iInf₂_le s ⟨hs_zero, hs_fin, subset_univ s⟩).trans (hs_min.le.trans (min_le_left _ _))

private theorem exists_smallSubset_and_iInf_diff_eq_zero {R : Set X}
    (h_inf : (⨅ B ∈ smallSubsets μ R, μ B) = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A ∈ smallSubsets μ R, μ A < ε ∧ (⨅ B ∈ smallSubsets μ (R \ A), μ B) = 0 := by
  obtain ⟨A₀, hA₀, hA₀_lt⟩ : ∃ A₀ ∈ smallSubsets μ R, μ A₀ < ε := by
    simpa only [iInf_lt_iff, exists_prop] using
      (h_inf.symm ▸ hε : (⨅ B ∈ smallSubsets μ R, μ B) < ε)
  by_cases h_diff0 : (⨅ B ∈ smallSubsets μ (R \ A₀), μ B) = 0
  · exact ⟨A₀, hA₀, hA₀_lt, h_diff0⟩
  · have hc₀ : 0 < ⨅ B ∈ smallSubsets μ (R \ A₀), μ B := pos_iff_ne_zero.mpr h_diff0
    have hA₀_meas : MeasurableSet A₀ := (mem_mZero_iff.mp hA₀.1).1
    have hA₀_pos : 0 < μ A₀ := (mem_mZero_iff.mp hA₀.1).2
    have hA₀_fin : μ A₀ < ∞ := measure_lt_top_of_mem_mInfty hA₀.2.1
    have h_inf_A₀ : (⨅ B ∈ smallSubsets μ A₀, μ B) = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      obtain ⟨B, hB_mem, hB_lt⟩ :
          ∃ B ∈ smallSubsets μ R, μ B < min δ (⨅ B ∈ smallSubsets μ (R \ A₀), μ B) := by
        simpa only [iInf_lt_iff, exists_prop] using
          (h_inf.symm ▸ lt_min hδ hc₀ :
            (⨅ B ∈ smallSubsets μ R, μ B) < min δ (⨅ B ∈ smallSubsets μ (R \ A₀), μ B))
      have hB_meas : MeasurableSet B := (mem_mZero_iff.mp hB_mem.1).1
      have hB_pos : 0 < μ B := (mem_mZero_iff.mp hB_mem.1).2
      have hB_fin : μ B < ∞ := measure_lt_top_of_mem_mInfty hB_mem.2.1
      have h_diff_zero : μ (B \ A₀) = 0 := by
        by_contra h_pos
        have h_mem_diff : B \ A₀ ∈ smallSubsets μ (R \ A₀) :=
          ⟨mem_mZero_iff.mpr ⟨hB_meas.diff hA₀_meas, pos_iff_ne_zero.mpr h_pos⟩,
            mem_mInfty_iff.mpr ⟨hB_meas.diff hA₀_meas,
              (measure_mono Set.sdiff_subset).trans_lt hB_fin⟩,
             Set.sdiff_subset_sdiff hB_mem.2.2 Subset.rfl⟩
        exact ((measure_mono Set.sdiff_subset).trans_lt
          (hB_lt.trans_le (min_le_right _ _))).not_ge (iInf₂_le (B \ A₀) h_mem_diff)
      have h_inter_eq : μ (B ∩ A₀) = μ B := by
        have h_m := measure_union (μ := μ) (disjoint_inf_sdiff (x := B) (y := A₀))
          (hB_meas.diff hA₀_meas)
        rw [Set.inter_union_sdiff B A₀, h_diff_zero, add_zero] at h_m
        exact h_m.symm
      have h_inter_mem : B ∩ A₀ ∈ smallSubsets μ A₀ :=
        ⟨mem_mZero_iff.mpr ⟨hB_meas.inter hA₀_meas, h_inter_eq.symm ▸ hB_pos⟩,
          mem_mInfty_iff.mpr ⟨hB_meas.inter hA₀_meas, h_inter_eq.symm ▸ hB_fin⟩,
          inter_subset_right⟩
      exact (iInf₂_le (B ∩ A₀) h_inter_mem).trans
        (h_inter_eq.le.trans (hB_lt.le.trans (min_le_left _ _)))
    obtain ⟨A₁, hA₁, hA₁_lt⟩ : ∃ A₁ ∈ smallSubsets μ A₀, μ A₁ < μ A₀ := by
      simpa only [iInf_lt_iff, exists_prop] using
        (h_inf_A₀.symm ▸ hA₀_pos : (⨅ B ∈ smallSubsets μ A₀, μ B) < μ A₀)
    have hA₁_meas : MeasurableSet A₁ := (mem_mZero_iff.mp hA₁.1).1
    set A₂ : Set X := A₀ \ A₁
    have hA₂_meas : MeasurableSet A₂ := hA₀_meas.diff hA₁_meas
    have h_sum : μ A₁ + μ A₂ = μ A₀ := by
      rw [← measure_union disjoint_sdiff_self_right hA₂_meas, Set.union_sdiff_cancel hA₁.2.2]
    have hA₂_pos : 0 < μ A₂ := pos_iff_ne_zero.mpr fun h0 ↦
      hA₁_lt.ne (by rw [← h_sum, h0, add_zero])
    have hA₁_in_R : A₁ ∈ smallSubsets μ R :=
      ⟨hA₁.1, hA₁.2.1, hA₁.2.2.trans hA₀.2.2⟩
    have hA₂_in_R : A₂ ∈ smallSubsets μ R :=
      ⟨mem_mZero_iff.mpr ⟨hA₂_meas, hA₂_pos⟩,
        mem_mInfty_iff.mpr ⟨hA₂_meas, (measure_mono Set.sdiff_subset).trans_lt hA₀_fin⟩,
        Set.sdiff_subset.trans hA₀.2.2⟩
    have h_or : (⨅ B ∈ smallSubsets μ A₁, μ B) = 0 ∨ (⨅ B ∈ smallSubsets μ A₂, μ B) = 0 := by
      by_contra! h_both
      have hd₁ : 0 < ⨅ B ∈ smallSubsets μ A₁, μ B := pos_iff_ne_zero.mpr h_both.1
      have hd₂ : 0 < ⨅ B ∈ smallSubsets μ A₂, μ B := pos_iff_ne_zero.mpr h_both.2
      have h_le_all : ∀ B ∈ smallSubsets μ A₀,
          min (⨅ C ∈ smallSubsets μ A₁, μ C) (⨅ C ∈ smallSubsets μ A₂, μ C) ≤ μ B := by
        intro B hB
        have hB_meas : MeasurableSet B := (mem_mZero_iff.mp hB.1).1
        have hB_pos : 0 < μ B := (mem_mZero_iff.mp hB.1).2
        have hB_fin : μ B < ∞ := measure_lt_top_of_mem_mInfty hB.2.1
        by_cases h1 : 0 < μ (B ∩ A₁)
        · have h_mem1 : B ∩ A₁ ∈ smallSubsets μ A₁ :=
            ⟨mem_mZero_iff.mpr ⟨hB_meas.inter hA₁_meas, h1⟩,
              mem_mInfty_iff.mpr ⟨hB_meas.inter hA₁_meas,
                (measure_mono inter_subset_left).trans_lt hB_fin⟩,
              inter_subset_right⟩
          exact (min_le_left _ _).trans ((iInf₂_le (B ∩ A₁) h_mem1).trans
            (measure_mono inter_subset_left))
        · have h1_zero : μ (B ∩ A₁) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h1)
          have h_sub : B ⊆ (B ∩ A₁) ∪ (B ∩ A₂) := by
            intro x hxB
            have hxA₀ : x ∈ A₀ := hB.2.2 hxB
            by_cases hxA₁ : x ∈ A₁
            · exact Or.inl ⟨hxB, hxA₁⟩
            · exact Or.inr ⟨hxB, hxA₀, hxA₁⟩
          have h2 : 0 < μ (B ∩ A₂) := by
            by_contra! h2_zero
            have h2_0 : μ (B ∩ A₂) = 0 := nonpos_iff_eq_zero.mp h2_zero
            have hB0 : μ B = 0 := measure_mono_null h_sub (measure_union_null h1_zero h2_0)
            exact hB_pos.ne' hB0
          have h_mem2 : B ∩ A₂ ∈ smallSubsets μ A₂ :=
            ⟨mem_mZero_iff.mpr ⟨hB_meas.inter hA₂_meas, h2⟩,
              mem_mInfty_iff.mpr ⟨hB_meas.inter hA₂_meas,
                (measure_mono inter_subset_left).trans_lt hB_fin⟩,
              inter_subset_right⟩
          exact (min_le_right _ _).trans ((iInf₂_le (B ∩ A₂) h_mem2).trans
            (measure_mono inter_subset_left))
      have h_pos_min : 0 < min (⨅ C ∈ smallSubsets μ A₁, μ C) (⨅ C ∈ smallSubsets μ A₂, μ C) :=
        lt_min hd₁ hd₂
      have h_le_inf : min (⨅ C ∈ smallSubsets μ A₁, μ C) (⨅ C ∈ smallSubsets μ A₂, μ C) ≤
          ⨅ B ∈ smallSubsets μ A₀, μ B := le_iInf₂ h_le_all
      rw [h_inf_A₀] at h_le_inf
      exact h_pos_min.not_ge h_le_inf
    rcases h_or with h1 | h2
    · refine ⟨A₂, hA₂_in_R, (measure_mono Set.sdiff_subset).trans_lt hA₀_lt, ?_⟩
      rw [← nonpos_iff_eq_zero, ← h1]
      refine le_iInf₂ fun B hB ↦ iInf₂_le B ⟨hB.1, hB.2.1, hB.2.2.trans ?_⟩
      intro x hxA₁
      exact ⟨hA₁_in_R.2.2 hxA₁, fun hxA₂ ↦ hxA₂.2 hxA₁⟩
    · refine ⟨A₁, hA₁_in_R, hA₁_lt.trans hA₀_lt, ?_⟩
      rw [← nonpos_iff_eq_zero, ← h2]
      refine le_iInf₂ fun B hB ↦ iInf₂_le B ⟨hB.1, hB.2.1, hB.2.2.trans ?_⟩
      intro x hxA₂
      exact ⟨hA₀.2.2 hxA₂.1, hxA₂.2⟩

/-- When $\inf_{E \in \mathscr{M}_0} \mu(E) = 0$, there is a sequence of pairwise disjoint sets
$E_n \in \mathscr{M}_0 \cap \mathscr{M}_\infty$ whose union $E = \bigcup_{n=0}^\infty E_n$ lies in
$\mathscr{M}_\infty$ and satisfies $\mu(\bigcup_{i=0}^n E_i) < \mu(E)$ for every $n$
(`main.tex:176`). -/
theorem exists_disjoint_seq_of_iInf_mZero_eq_zero (h_inf : (⨅ s ∈ MZero μ, μ s) = 0) :
    ∃ E_seq : ℕ → Set X,
      (∀ n, E_seq n ∈ MZero μ ∧ E_seq n ∈ MInfty μ) ∧
      Pairwise (Function.onFun Disjoint E_seq) ∧
      (⋃ n, E_seq n) ∈ MInfty μ ∧
      ∀ n : ℕ, μ (⋃ i ≤ n, E_seq i) < μ (⋃ n, E_seq n) := by
  have h_pos_pow : ∀ n : ℕ, (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦
    ENNReal.pow_pos (by simp) n
  let R : ℕ → {S : Set X // (⨅ B ∈ smallSubsets μ S, μ B) = 0} := fun n ↦
    Nat.recOn n ⟨univ, iInf_smallSubsets_univ_eq_zero h_inf⟩ fun k ih ↦
      let h_ex := exists_smallSubset_and_iInf_diff_eq_zero ih.2 (h_pos_pow k)
      ⟨ih.1 \ Classical.choose h_ex, (Classical.choose_spec h_ex).2.2⟩
  let E_seq : ℕ → Set X := fun n ↦
    Classical.choose (exists_smallSubset_and_iInf_diff_eq_zero (R n).2 (h_pos_pow n))
  have hE_spec : ∀ n : ℕ, E_seq n ∈ smallSubsets μ (R n).1 ∧
      μ (E_seq n) < (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
    have h := Classical.choose_spec
      (exists_smallSubset_and_iInf_diff_eq_zero (R n).2 (h_pos_pow n))
    exact ⟨h.1, h.2.1⟩
  have hR_succ : ∀ n : ℕ, (R (n + 1)).1 = (R n).1 \ E_seq n := fun _ ↦ rfl
  have hR_anti : ∀ ⦃n m : ℕ⦄, n ≤ m → (R m).1 ⊆ (R n).1 :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [hR_succ n]
      exact Set.sdiff_subset
  have hE_meas : ∀ n, MeasurableSet (E_seq n) := fun n ↦
    (mem_mZero_iff.mp (hE_spec n).1.1).1
  have hE_disj : Pairwise (Function.onFun Disjoint E_seq) := by
    intro i j hij
    dsimp only [Function.onFun]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hj_sub : E_seq j ⊆ (R (i + 1)).1 :=
        (hE_spec j).1.2.2.trans (hR_anti (Nat.succ_le_of_lt hlt))
      rw [hR_succ i] at hj_sub
      exact Disjoint.mono_right hj_sub disjoint_sdiff_self_right
    · have hi_sub : E_seq i ⊆ (R (j + 1)).1 :=
        (hE_spec i).1.2.2.trans (hR_anti (Nat.succ_le_of_lt hgt))
      rw [hR_succ j] at hi_sub
      exact (Disjoint.mono_right hi_sub disjoint_sdiff_self_right).symm
  have h_union_fin : (⋃ n, E_seq n) ∈ MInfty μ := by
    refine mem_mInfty_iff.mpr ⟨MeasurableSet.iUnion hE_meas, ?_⟩
    calc μ (⋃ n, E_seq n)
        ≤ ∑' n : ℕ, μ (E_seq n) := measure_iUnion_le E_seq
      _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
          gcongr with n
          exact (hE_spec n).2.le
      _ < ∞ := by
          rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
          norm_num
  refine ⟨E_seq, fun n ↦ ⟨(hE_spec n).1.1, (hE_spec n).1.2.1⟩, hE_disj, h_union_fin, fun n ↦ ?_⟩
  have h_disj_next : Disjoint (⋃ i ≤ n, E_seq i) (E_seq (n + 1)) := by
    simp only [disjoint_iUnion_left]
    intro i hi
    exact hE_disj (Nat.ne_of_lt (Nat.lt_succ_of_le hi))
  have h_sub_union : (⋃ i ≤ n, E_seq i) ∪ E_seq (n + 1) ⊆ ⋃ k, E_seq k := by
    refine union_subset (iUnion₂_subset fun i _ ↦ subset_iUnion E_seq i)
      (subset_iUnion E_seq (n + 1))
  have h_pos_next : 0 < μ (E_seq (n + 1)) := (mem_mZero_iff.mp (hE_spec (n + 1)).1.1).2
  have h_fin_init : μ (⋃ i ≤ n, E_seq i) ≠ ∞ :=
    ((measure_mono (iUnion₂_subset fun i _ ↦ subset_iUnion E_seq i)).trans_lt
      (measure_lt_top_of_mem_mInfty h_union_fin)).ne
  calc μ (⋃ i ≤ n, E_seq i)
      < μ (⋃ i ≤ n, E_seq i) + μ (E_seq (n + 1)) :=
        ENNReal.lt_add_right h_fin_init h_pos_next.ne'
    _ = μ ((⋃ i ≤ n, E_seq i) ∪ E_seq (n + 1)) :=
        (measure_union h_disj_next (hE_meas (n + 1))).symm
    _ ≤ μ (⋃ k, E_seq k) := measure_mono h_sub_union

/-- A sub-measure family $\mathcal{G} \in \mathfrak{U}$ of measurable subsets of
$E = \bigcup_{n=0}^\infty E_n$ (`main.tex:176`): every $F \in \mathcal{G}$ belongs to
$\mathscr{M}_0 \cap \mathscr{M}_\infty$ with $F \subseteq E$, every $E_n \in \mathcal{G}$, and
every finite union of members of $\mathcal{G}$ has measure strictly less than $\mu(E)$. -/
def SubmeasureFamily (μ : Measure X) (E_seq : ℕ → Set X) (E : Set X)
    (𝒢 : Set (Set X)) : Prop :=
  (∀ F ∈ 𝒢, F ∈ MZero μ ∧ F ∈ MInfty μ ∧ F ⊆ E) ∧
  (∀ n : ℕ, E_seq n ∈ 𝒢) ∧
  (∀ s : Finset (Set X), ↑s ⊆ 𝒢 → μ (⋃ F ∈ s, F) < μ E)

theorem submeasureFamily_def (μ : Measure X) (E_seq : ℕ → Set X) (E : Set X)
    (𝒢 : Set (Set X)) :
    SubmeasureFamily μ E_seq E 𝒢 ↔
      (∀ F ∈ 𝒢, F ∈ MZero μ ∧ F ∈ MInfty μ ∧ F ⊆ E) ∧
      (∀ n : ℕ, E_seq n ∈ 𝒢) ∧
      (∀ s : Finset (Set X), ↑s ⊆ 𝒢 → μ (⋃ F ∈ s, F) < μ E) := Iff.rfl

/-- By Zorn's lemma, $\mathfrak{U}$ contains a maximal family $\mathcal{F}$ satisfying properties
(a) downward closure in $\mathscr{M}_0 \cap \mathscr{M}_\infty$ (`main.tex:180`) and
(b) the partition dichotomy $F \in \mathcal{F} \lor E \setminus F \in \mathcal{F}$ for every
$F \subseteq E$ with $F, E \setminus F \in \mathscr{M}_0 \cap \mathscr{M}_\infty$
(`main.tex:181-182`). -/
theorem exists_maximal_submeasureFamily {E_seq : ℕ → Set X}
    (hE_seq : ∀ n, E_seq n ∈ MZero μ ∧ E_seq n ∈ MInfty μ)
    (hE_fin : (⋃ n, E_seq n) ∈ MInfty μ)
    (hE_lt : ∀ n : ℕ, μ (⋃ i ≤ n, E_seq i) < μ (⋃ n, E_seq n)) :
    ∃ ℱ : Set (Set X),
      SubmeasureFamily μ E_seq (⋃ n, E_seq n) ℱ ∧
      (∀ 𝒢, SubmeasureFamily μ E_seq (⋃ n, E_seq n) 𝒢 → ℱ ⊆ 𝒢 → 𝒢 = ℱ) ∧
      (∀ F ∈ ℱ, ∀ F', F' ∈ MZero μ ∧ F' ∈ MInfty μ → F' ⊆ F → F' ∈ ℱ) ∧
      (∀ F, F ∈ MZero μ ∧ F ∈ MInfty μ →
        (⋃ n, E_seq n) \ F ∈ MZero μ ∧ (⋃ n, E_seq n) \ F ∈ MInfty μ →
        F ⊆ (⋃ n, E_seq n) → F ∈ ℱ ∨ (⋃ n, E_seq n) \ F ∈ ℱ) := by
  set E := ⋃ n, E_seq n
  have h_base : SubmeasureFamily μ E_seq E (range E_seq) := by
    refine ⟨?_, fun n ↦ mem_range_self n, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨(hE_seq n).1, (hE_seq n).2, subset_iUnion E_seq n⟩
    · intro s hs
      have h_ex_idx : ∀ F ∈ s, ∃ n : ℕ, E_seq n = F := fun F hF ↦ hs hF
      choose idx h_idx using h_ex_idx
      let N : ℕ := s.attach.sup fun x ↦ idx x.1 x.2
      have h_sub : (⋃ F ∈ s, F) ⊆ ⋃ i ≤ N, E_seq i := by
        refine iUnion₂_subset fun F hF x hx ↦ mem_iUnion₂.mpr ⟨idx F hF, ?_, ?_⟩
        · exact Finset.le_sup (f := fun x : {x // x ∈ s} ↦ idx x.1 x.2)
            (Finset.mem_attach s ⟨F, hF⟩)
        · rwa [h_idx F hF]
      exact (measure_mono h_sub).trans_lt (hE_lt N)
  obtain ⟨ℱ, h_sub_ℱ, h_max⟩ :=
    zorn_subset_nonempty {𝒢 : Set (Set X) | SubmeasureFamily μ E_seq E 𝒢}
      (fun c hc_sub hc_chain hne ↦ by
        obtain ⟨𝒢₀, h𝒢₀⟩ := hne
        refine ⟨⋃₀ c, ⟨?_, fun n ↦ ⟨𝒢₀, h𝒢₀, (hc_sub h𝒢₀).2.1 n⟩, ?_⟩,
          fun 𝒢 h𝒢 ↦ subset_sUnion_of_mem h𝒢⟩
        · rintro F ⟨𝒢, h𝒢, hF𝒢⟩
          exact (hc_sub h𝒢).1 F hF𝒢
        · intro s hs
          obtain ⟨𝒢, h𝒢c, hs𝒢⟩ :=
            hc_chain.directedOn.exists_mem_subset_of_finset_subset_biUnion ⟨𝒢₀, h𝒢₀⟩
              (by simpa [sUnion_eq_biUnion] using hs)
          exact (hc_sub h𝒢c).2.2 s hs𝒢)
      (range E_seq) h_base
  have hℱ_valid : SubmeasureFamily μ E_seq E ℱ := h_max.prop
  have hℱ_max : ∀ 𝒢, SubmeasureFamily μ E_seq E 𝒢 → ℱ ⊆ 𝒢 → 𝒢 = ℱ :=
    fun 𝒢 h𝒢 hsub ↦ (h_max.eq_of_subset h𝒢 hsub).symm
  have h_not_mem_cover : ∀ A, A ∈ MZero μ ∧ A ∈ MInfty μ → A ⊆ E → A ∉ ℱ →
      ∃ s' : Finset (Set X), (s' : Set (Set X)) ⊆ ℱ ∧ μ (E \ (A ∪ ⋃ G ∈ s', G)) = 0 := by
    classical
    intro A hA hAE hA_not
    have h_not_valid : ¬ SubmeasureFamily μ E_seq E (insert A ℱ) := fun h_val ↦
      hA_not (hℱ_max (insert A ℱ) h_val (subset_insert A ℱ) ▸ mem_insert A ℱ)
    have h1 : ∀ G ∈ insert A ℱ, G ∈ MZero μ ∧ G ∈ MInfty μ ∧ G ⊆ E := by
      rintro G (rfl | hG)
      · exact ⟨hA.1, hA.2, hAE⟩
      · exact hℱ_valid.1 G hG
    have h2 : ∀ n : ℕ, E_seq n ∈ insert A ℱ := fun n ↦ Or.inr (hℱ_valid.2.1 n)
    have h3 : ¬ ∀ s : Finset (Set X), ↑s ⊆ insert A ℱ → μ (⋃ G ∈ s, G) < μ E :=
      fun h3 ↦ h_not_valid ⟨h1, h2, h3⟩
    push Not at h3
    obtain ⟨s, hs, h_ge⟩ := h3
    let s' : Finset (Set X) := s.erase A
    have hs'_sub : (s' : Set (Set X)) ⊆ ℱ := fun G hG ↦
      (hs (Finset.mem_of_mem_erase hG)).resolve_left (Finset.ne_of_mem_erase hG)
    refine ⟨s', hs'_sub, ?_⟩
    set U := A ∪ ⋃ G ∈ s', G
    have h_s_sub_U : (⋃ G ∈ s, G) ⊆ U := by
      refine iUnion₂_subset fun G hG ↦ ?_
      by_cases hGA : G = A
      · subst hGA; exact subset_union_left
      · exact (subset_biUnion_of_mem (u := id) (Finset.mem_erase.mpr ⟨hGA, hG⟩)).trans
          subset_union_right
    have hU_ge : μ E ≤ μ U := h_ge.trans (measure_mono h_s_sub_U)
    have hU_sub : U ⊆ E :=
      union_subset hAE (iUnion₂_subset fun G hG ↦ (hℱ_valid.1 G (hs'_sub hG)).2.2)
    have hU_meas : MeasurableSet U :=
      (measurableSet_of_mem_mInfty hA.2).union
        (MeasurableSet.biUnion s'.countable_toSet fun G hG ↦
          measurableSet_of_mem_mInfty (hℱ_valid.1 G (hs'_sub hG)).2.1)
    have hU_fin : μ U ≠ ∞ :=
      ((measure_mono hU_sub).trans_lt (measure_lt_top_of_mem_mInfty hE_fin)).ne
    rw [measure_sdiff hU_sub hU_meas.nullMeasurableSet hU_fin]
    exact tsub_eq_zero_of_le hU_ge
  refine ⟨ℱ, hℱ_valid, hℱ_max, fun F hF F' hF' hF'F ↦ ?_, fun F hF hEF hFE ↦ ?_⟩
  · have h_ins_valid : SubmeasureFamily μ E_seq E (insert F' ℱ) := by
      refine ⟨?_, fun n ↦ Or.inr (hℱ_valid.2.1 n), ?_⟩
      · rintro G (rfl | hG)
        · exact ⟨hF'.1, hF'.2, hF'F.trans (hℱ_valid.1 F hF).2.2⟩
        · exact hℱ_valid.1 G hG
      · classical
        intro s hs
        let s' : Finset (Set X) := insert F (s.erase F')
        have hs'_sub : (s' : Set (Set X)) ⊆ ℱ := by
          intro G hG
          rcases Finset.mem_insert.mp hG with rfl | hG'
          · exact hF
          · have h1 := Finset.mem_erase.mp hG'
            exact (hs h1.2).resolve_left h1.1
        have h_u_sub : (⋃ G ∈ s, G) ⊆ ⋃ G ∈ s', G := by
          refine iUnion₂_subset fun G hG ↦ ?_
          by_cases hGF' : G = F'
          · subst hGF'
            exact hF'F.trans (subset_biUnion_of_mem (u := id) (Finset.mem_insert_self F _))
          · exact subset_biUnion_of_mem (u := id)
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hGF', hG⟩))
        exact (measure_mono h_u_sub).trans_lt (hℱ_valid.2.2 s' hs'_sub)
    have h_eq := hℱ_max (insert F' ℱ) h_ins_valid (subset_insert F' ℱ)
    rw [← h_eq]
    exact mem_insert F' ℱ
  · classical
    by_contra! h_neither
    obtain ⟨s₁, hs₁_sub, hs₁_null⟩ := h_not_mem_cover F hF hFE h_neither.1
    obtain ⟨s₂, hs₂_sub, hs₂_null⟩ := h_not_mem_cover (E \ F) hEF Set.sdiff_subset h_neither.2
    let s : Finset (Set X) := s₁ ∪ s₂
    have hs_sub : (s : Set (Set X)) ⊆ ℱ := by
      rw [Finset.coe_union]
      exact union_subset hs₁_sub hs₂_sub
    have h_diff_sub : E \ (⋃ G ∈ s, G) ⊆
        (E \ (F ∪ ⋃ G ∈ s₁, G)) ∪ (E \ ((E \ F) ∪ ⋃ G ∈ s₂, G)) := by
      rintro x ⟨hxE, hxU⟩
      by_cases hxF : x ∈ F
      · right
        refine ⟨hxE, fun h ↦ ?_⟩
        rcases h with hxEF | hxU₂
        · exact hxEF.2 hxF
        · exact hxU
            (iUnion₂_mono' (fun G hG ↦ ⟨G, Finset.mem_union_right s₁ hG, Subset.rfl⟩) hxU₂)
      · left
        refine ⟨hxE, fun h ↦ ?_⟩
        rcases h with hxF' | hxU₁
        · exact hxF hxF'
        · exact hxU
            (iUnion₂_mono' (fun G hG ↦ ⟨G, Finset.mem_union_left s₂ hG, Subset.rfl⟩) hxU₁)
    have h_diff0 : μ (E \ ⋃ G ∈ s, G) = 0 :=
      measure_mono_null h_diff_sub (measure_union_null hs₁_null hs₂_null)
    have h_u_sub : (⋃ G ∈ s, G) ⊆ E :=
      iUnion₂_subset fun G hG ↦ (hℱ_valid.1 G (hs_sub hG)).2.2
    have h_le : μ E ≤ μ (⋃ G ∈ s, G) := by
      calc μ E = μ ((⋃ G ∈ s, G) ∪ (E \ ⋃ G ∈ s, G)) := by rw [Set.union_sdiff_cancel h_u_sub]
        _ ≤ μ (⋃ G ∈ s, G) + μ (E \ ⋃ G ∈ s, G) := measure_union_le _ _
        _ = μ (⋃ G ∈ s, G) := by rw [h_diff0, add_zero]
    exact (hℱ_valid.2.2 s hs_sub).not_ge h_le

private theorem exists_ultrafilter_lim {ν : Measure X} (𝒰 : Ultrafilter X)
    (h𝒰_ae : (𝒰 : Filter X) ≤ ae ν) (u : Lp 𝕜 ∞ ν) :
    ∃ z : 𝕜, Tendsto (⇑u) (↑𝒰) (𝓝 z) := by
  have h_ae_bdd : ∀ᵐ x ∂ν, ‖u x‖ ≤ ‖u‖ := by
    have h_ess : ∀ᵐ x ∂ν, ‖u x‖ₑ ≤ eLpNorm u ∞ ν := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
      exact ae_le_eLpNormEssSup
    filter_upwards [h_ess] with x hx
    rw [Lp.norm_def, ← ENNReal.ofReal_le_iff_le_toReal (Lp.eLpNorm_ne_top u), ofReal_norm]
    exact hx
  set K : Set 𝕜 := (fun p : ℝ × ℝ ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I) ''
    (Metric.closedBall (0 : ℝ) ‖u‖ ×ˢ Metric.closedBall (0 : ℝ) ‖u‖)
  have hK_compact : IsCompact K :=
    ((isCompact_closedBall (0 : ℝ) ‖u‖).prod (isCompact_closedBall (0 : ℝ) ‖u‖)).image
      ((RCLike.continuous_ofReal.comp continuous_fst).add
        ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have h_ev : ∀ᶠ x in (𝒰 : Filter X), u x ∈ K := by
    filter_upwards [h𝒰_ae h_ae_bdd] with x hx
    refine ⟨(RCLike.re (u x), RCLike.im (u x)), ⟨?_, ?_⟩, RCLike.re_add_im (u x)⟩
    · simpa [Metric.mem_closedBall] using (RCLike.abs_re_le_norm (u x)).trans hx
    · simpa [Metric.mem_closedBall] using (RCLike.abs_im_le_norm (u x)).trans hx
  have h_le_prin : (Ultrafilter.map (⇑u) 𝒰 : Filter 𝕜) ≤ 𝓟 K :=
    Filter.le_principal_iff.mpr h_ev
  obtain ⟨z, _, hz⟩ := hK_compact.ultrafilter_le_nhds (Ultrafilter.map (⇑u) 𝒰) h_le_prin
  exact ⟨z, hz⟩

private noncomputable def ultrafilterAlgHom {ν : Measure X} (𝒰 : Ultrafilter X)
    (h𝒰_ae : (𝒰 : Filter X) ≤ ae ν) : Lp 𝕜 ∞ ν →ₐ[𝕜] 𝕜 where
  toFun u := Classical.choose (exists_ultrafilter_lim 𝒰 h𝒰_ae u)
  map_one' := by
    have h_lim := Classical.choose_spec (exists_ultrafilter_lim 𝒰 h𝒰_ae (1 : Lp 𝕜 ∞ ν))
    have h_one : ⇑(1 : Lp 𝕜 ∞ ν) =ᵐ[ν] fun _ ↦ (1 : 𝕜) := by
      simpa using Lp.coeFn_algebraMap (𝕜 := 𝕜) (R := 𝕜) (μ := ν) (1 : 𝕜)
    exact tendsto_nhds_unique h_lim (tendsto_const_nhds.congr' (h𝒰_ae h_one.symm))
  map_mul' u v := by
    have hu := Classical.choose_spec (exists_ultrafilter_lim 𝒰 h𝒰_ae u)
    have hv := Classical.choose_spec (exists_ultrafilter_lim 𝒰 h𝒰_ae v)
    have huv := Classical.choose_spec (exists_ultrafilter_lim 𝒰 h𝒰_ae (u * v))
    exact tendsto_nhds_unique huv ((hu.mul hv).congr' (h𝒰_ae (Lp.coeFn_mul u v).symm))
  map_zero' := by
    have h_lim := Classical.choose_spec (exists_ultrafilter_lim 𝒰 h𝒰_ae (0 : Lp 𝕜 ∞ ν))
    exact tendsto_nhds_unique h_lim
      (tendsto_const_nhds.congr' (h𝒰_ae (Lp.coeFn_zero 𝕜 ∞ ν).symm))
  map_add' u v := by
    have hu := Classical.choose_spec (exists_ultrafilter_lim 𝒰 h𝒰_ae u)
    have hv := Classical.choose_spec (exists_ultrafilter_lim 𝒰 h𝒰_ae v)
    have huv := Classical.choose_spec (exists_ultrafilter_lim 𝒰 h𝒰_ae (u + v))
    exact tendsto_nhds_unique huv ((hu.add hv).congr' (h𝒰_ae (Lp.coeFn_add u v).symm))
  commutes' c := by
    have h_lim := Classical.choose_spec
      (exists_ultrafilter_lim 𝒰 h𝒰_ae (algebraMap 𝕜 (Lp 𝕜 ∞ ν) c))
    have h_alg : ⇑(algebraMap 𝕜 (Lp 𝕜 ∞ ν) c) =ᵐ[ν] fun _ ↦ c := by
      simpa using Lp.coeFn_algebraMap (𝕜 := 𝕜) (R := 𝕜) (μ := ν) c
    exact tendsto_nhds_unique h_lim (tendsto_const_nhds.congr' (h𝒰_ae h_alg.symm))

private theorem ultrafilterAlgHom_tendsto {ν : Measure X} (𝒰 : Ultrafilter X)
    (h𝒰_ae : (𝒰 : Filter X) ≤ ae ν) (u : Lp 𝕜 ∞ ν) :
    Tendsto (⇑u) (↑𝒰) (𝓝 (ultrafilterAlgHom 𝒰 h𝒰_ae u)) :=
  Classical.choose_spec (exists_ultrafilter_lim 𝒰 h𝒰_ae u)

private noncomputable def c0RestrictToMeasureCLM (E : Set X) :
    c0Submodule 𝕜 𝕜 μ →L[𝕜] Lp 𝕜 ∞ (μ.restrict E) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ((Lp.memLp g.1).restrict E).toLp ⇑g.1
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (g₁ + g₂).1).restrict E),
          Lp.coeFn_add (((Lp.memLp g₁.1).restrict E).toLp ⇑g₁.1)
            (((Lp.memLp g₂.1).restrict E).toLp ⇑g₂.1),
          MemLp.coeFn_toLp ((Lp.memLp g₁.1).restrict E),
          MemLp.coeFn_toLp ((Lp.memLp g₂.1).restrict E),
          ae_restrict_of_ae (Lp.coeFn_add g₁.1 g₂.1)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        exact h5
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • g).1).restrict E),
          Lp.coeFn_smul c (((Lp.memLp g.1).restrict E).toLp ⇑g.1),
          MemLp.coeFn_toLp ((Lp.memLp g.1).restrict E),
          ae_restrict_of_ae (Lp.coeFn_smul c g.1)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3]
        exact h4 }
    1
    (fun g ↦ by
      rw [one_mul]
      change ‖((Lp.memLp g.1).restrict E).toLp ⇑g.1‖ ≤ ‖g.1‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g.1)
        (eLpNorm_mono_measure (⇑g.1) Measure.restrict_le_self))

private theorem iInf_mZero_pos_of_l1ToC0Dual_surjective
    (h_surj : Function.Surjective (l1ToC0Dual 𝕜 μ)) :
    0 < ⨅ s ∈ MZero μ, μ s := by
  by_contra h_not_pos
  have h_inf0 : (⨅ s ∈ MZero μ, μ s) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h_not_pos)
  obtain ⟨E_seq, hE_seq, _, hE_fin, hE_lt⟩ := exists_disjoint_seq_of_iInf_mZero_eq_zero h_inf0
  obtain ⟨ℱ, hℱ, _, _, _⟩ := exists_maximal_submeasureFamily hE_seq hE_fin hE_lt
  set E := ⋃ n, E_seq n
  have hE_meas : MeasurableSet E := measurableSet_of_mem_mInfty hE_fin
  set ν := μ.restrict E
  let l : Filter X := (⨅ F ∈ ℱ, 𝓟 (E \ F)) ⊓ ae ν
  have hl : l.NeBot := by
    rw [Filter.neBot_iff]
    intro h_empty
    have h_mem : (∅ : Set X) ∈ l := Filter.empty_mem_iff_bot.mpr h_empty
    rw [Filter.mem_inf_iff] at h_mem
    obtain ⟨t₁, ht₁, t₂, ht₂, h_inter⟩ := h_mem
    rw [Filter.mem_biInf_principal] at ht₁
    obtain ⟨I, hI_fin, hI_sub, hI_inter⟩ := ht₁
    let s : Finset (Set X) := hI_fin.toFinset
    have hs_sub : (s : Set (Set X)) ⊆ ℱ := fun F hF ↦
      hI_sub F (hI_fin.mem_toFinset.mp hF)
    have h_diff_sub : E \ (⋃ F ∈ s, F) ⊆ t₂ᶜ ∩ E := by
      rintro x ⟨hxE, hxU⟩
      have hxt₁ : x ∈ t₁ := by
        apply hI_inter
        simp only [mem_iInter]
        intro F hFI
        refine ⟨hxE, fun hxF ↦ hxU ?_⟩
        exact mem_biUnion (hI_fin.mem_toFinset.mpr hFI) hxF
      have hxt₂ : x ∉ t₂ := fun h ↦ by
        have : x ∈ (∅ : Set X) := h_inter ▸ ⟨hxt₁, h⟩
        exact this
      exact ⟨hxt₂, hxE⟩
    have h_ae0 : μ (t₂ᶜ ∩ E) = 0 := by
      rw [← Measure.restrict_apply' hE_meas]
      exact mem_ae_iff.mp ht₂
    have h_diff0 : μ (E \ ⋃ F ∈ s, F) = 0 := measure_mono_null h_diff_sub h_ae0
    have h_u_sub : (⋃ F ∈ s, F) ⊆ E :=
      iUnion₂_subset fun F hF ↦ (hℱ.1 F (hs_sub hF)).2.2
    have h_le : μ E ≤ μ (⋃ F ∈ s, F) := by
      calc μ E = μ ((⋃ F ∈ s, F) ∪ (E \ ⋃ F ∈ s, F)) := by
            rw [Set.union_sdiff_cancel h_u_sub]
        _ ≤ μ (⋃ F ∈ s, F) + μ (E \ ⋃ F ∈ s, F) := measure_union_le _ _
        _ = μ (⋃ F ∈ s, F) := by rw [h_diff0, add_zero]
    exact (hℱ.2.2 s hs_sub).not_ge h_le
  let 𝒰 : Ultrafilter X := Ultrafilter.of l
  have h𝒰_le : (𝒰 : Filter X) ≤ l := Ultrafilter.of_le l
  have h𝒰_ae : (𝒰 : Filter X) ≤ ae ν := h𝒰_le.trans inf_le_right
  have h𝒰_ℱ : ∀ F ∈ ℱ, E \ F ∈ 𝒰 := fun F hF ↦
    ((h𝒰_le.trans inf_le_left).trans (iInf₂_le F hF)) (Filter.mem_principal_self (E \ F))
  let T' : Lp 𝕜 ∞ ν →ₐ[𝕜] 𝕜 := ultrafilterAlgHom 𝒰 h𝒰_ae
  have hT'_cont : Continuous T' := multiplicative_linear_functional_continuous T'
  let T'CLM : StrongDual 𝕜 (Lp 𝕜 ∞ ν) :=
    { toLinearMap := T'.toLinearMap
      cont := hT'_cont }
  let T : StrongDual 𝕜 (c0Submodule 𝕜 𝕜 μ) :=
    T'CLM.comp (c0RestrictToMeasureCLM E)
  have hT_lim : ∀ g : c0Submodule 𝕜 𝕜 μ, Tendsto (⇑g.1) (↑𝒰) (𝓝 (T g)) := by
    intro g
    have h_ae : ⇑(c0RestrictToMeasureCLM E g) =ᵐ[ν] ⇑g.1 :=
      MemLp.coeFn_toLp ((Lp.memLp g.1).restrict E)
    exact (ultrafilterAlgHom_tendsto 𝒰 h𝒰_ae (c0RestrictToMeasureCLM E g)).congr'
      (h𝒰_ae h_ae)
  have h_c0E_coe : ⇑(c0Indicator 𝕜 E hE_fin).1 =ᵐ[μ] E.indicator fun _ ↦ (1 : 𝕜) :=
    indicatorConstLp_coeFn (s := E) (hs := hE_meas)
      (hμs := (measure_lt_top_of_mem_mInfty hE_fin).ne) (c := (1 : 𝕜))
  have hT_E : T (c0Indicator 𝕜 E hE_fin) = 1 := by
    have h_ind_ae : ⇑(c0Indicator 𝕜 E hE_fin).1 =ᵐ[ν] fun _ ↦ (1 : 𝕜) := by
      filter_upwards [ae_restrict_of_ae h_c0E_coe, ae_restrict_mem hE_meas] with x hx1 hxE
      rw [hx1, indicator_of_mem hxE]
    exact tendsto_nhds_unique (hT_lim (c0Indicator 𝕜 E hE_fin))
      (tendsto_const_nhds.congr' (h𝒰_ae h_ind_ae.symm))
  have hT_En : ∀ (n : ℕ) (g : c0Submodule 𝕜 𝕜 μ),
      T (c0RestrictIndicator (E_seq n) (hE_seq n).2 g) = 0 := by
    intro n g
    set gn := c0RestrictIndicator (E_seq n) (hE_seq n).2 g
    have h_ae : ⇑gn.1 =ᵐ[ν] (E_seq n).indicator ⇑g.1 :=
      ae_restrict_of_ae
        (coeFn_linftyRestrictIndicator (E_seq n) (measurableSet_of_mem_mInfty (hE_seq n).2) g.1)
    have h_ev : ⇑gn.1 =ᶠ[↑𝒰] fun _ ↦ (0 : 𝕜) := by
      filter_upwards [h𝒰_ae h_ae, h𝒰_ℱ (E_seq n) (hℱ.2.1 n)] with x hx1 hx2
      rw [hx1, indicator_of_notMem hx2.2]
    exact tendsto_nhds_unique (hT_lim gn) (tendsto_const_nhds.congr' h_ev.symm)
  obtain ⟨f, hf⟩ := h_surj T
  have hf_En : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ E_seq n → f x = 0 := by
    intro n
    have hEn_meas := measurableSet_of_mem_mInfty (hE_seq n).2
    have hfn_mem : MemLp ((E_seq n).indicator ⇑f) 1 μ :=
      (Lp.memLp f).indicator hEn_meas.nullMeasurableSet
    let fn : Lp 𝕜 1 μ := hfn_mem.toLp ((E_seq n).indicator ⇑f)
    have hfn_dual : l1ToC0Dual 𝕜 μ fn = 0 := by
      ext g
      rw [zero_apply, l1ToC0Dual_apply]
      have h_mul : (fun x ↦ fn x * (g.1 : X → 𝕜) x) =ᵐ[μ]
          fun x ↦ f x * ((c0RestrictIndicator (E_seq n) (hE_seq n).2 g).1 : X → 𝕜) x := by
        filter_upwards [hfn_mem.coeFn_toLp,
          coeFn_linftyRestrictIndicator (E_seq n) hEn_meas g.1] with x h1 h2
        change fn x * g.1 x = f x * linftyRestrictIndicator (E_seq n) hEn_meas g.1 x
        rw [h1, h2]
        by_cases hx : x ∈ E_seq n <;> simp [hx]
      rw [integral_congr_ae h_mul, ← l1ToC0Dual_apply, hf, hT_En n g]
    have hfn0 : fn = 0 := (l1ToC0Dual 𝕜 μ).injective (by simpa using hfn_dual)
    filter_upwards [hfn_mem.coeFn_toLp, hfn0 ▸ Lp.coeFn_zero 𝕜 1 μ] with x h1 h2 hx
    have h3 : (E_seq n).indicator (⇑f) x = 0 := by rw [← h1, h2, Pi.zero_apply]
    simpa [hx] using h3
  rw [← ae_all_iff] at hf_En
  have hT_E_zero : T (c0Indicator 𝕜 E hE_fin) = 0 := by
    rw [← hf, l1ToC0Dual_apply]
    have h_zero : (fun x ↦ f x * ((c0Indicator 𝕜 E hE_fin).1 : X → 𝕜) x) =ᵐ[μ]
        fun _ ↦ (0 : 𝕜) := by
      filter_upwards [hf_En, h_c0E_coe] with x h1 h2
      rw [h2]
      by_cases hxE : x ∈ E
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hxE
        rw [h1 n hn, zero_mul]
      · simp [hxE]
    rw [integral_congr_ae h_zero, integral_zero]
  exact one_ne_zero (hT_E.symm.trans hT_E_zero)

end Theorem4_1

/-- **Section 4, First Theorem** (`main.tex:164-183`):
The dual of $C_0(X, \mu)$ is canonically isomorphic to $L^1(X, \mu)$ (via `l1ToC0Dual 𝕜 μ`) if
and only if $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$. -/
theorem thm4_1_c0_dual_isomorphic_l1_iff (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) :
    Function.Surjective (l1ToC0Dual 𝕜 μ) ↔ 0 < ⨅ s ∈ MZero μ, μ s :=
  ⟨iInf_mZero_pos_of_l1ToC0Dual_surjective, l1ToC0Dual_surjective_of_iInf_pos⟩

/-- The canonical isometric isomorphism $L^1(X, \mu) \simeq (C_0(X, \mu))^*$ when
$\inf_{E \in \mathscr{M}_0} \mu(E) > 0$ (`main.tex:164-175`). -/
noncomputable def c0DualEquivL1OfInfPos (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X)
    (h : 0 < ⨅ s ∈ MZero μ, μ s) :
    Lp 𝕜 1 μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (c0Submodule 𝕜 𝕜 μ) :=
  LinearIsometryEquiv.ofSurjective (l1ToC0Dual 𝕜 μ)
    ((thm4_1_c0_dual_isomorphic_l1_iff 𝕜 μ).mpr h)

end Papers.arxiv_1910_00422
