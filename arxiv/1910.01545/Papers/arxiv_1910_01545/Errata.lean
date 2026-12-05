module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William H. Guss, Ruslan Salakhutdinov, "On
   Universal Approximation by Neural Networks with Uniform Guarantees on Approximation of
   Infinite Dimensional Maps", arXiv:1910.01545 (v1), https://arxiv.org/abs/1910.01545. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1910_01545.Layers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Real.Cardinality

/-!
# Counterexamples for Statement Discrepancies in Guss and Salakhutdinov

This module formalizes self-contained counterexamples on canonical Mathlib carriers for statement
discrepancies in Guss and Salakhutdinov (`arXiv:1910.01545v1`):

1. **Lemma 9 (`lem:sample_conditions`) and Theorem 5 (`thm:sample_bounds`)**: `x ↦ Real.sqrt x` is
   continuous on the compact interval `Set.Icc (0 : ℝ) 1` but has no finite Lipschitz constant
   (`not_lipschitzWith_sqrt_unitInterval`); and universal quantification over arbitrary affine
   interpolators `Interp_{S_Y}` in Theorem 5 fails for oscillatory affine interpolators
   (`exists_affine_interp_no_uniform_approx`).
2. **Appendix Lemma 12 (`lem:linear_operator`)**: Equal total variation mass of Borel measures does
   not imply absolute continuity (`dirac_not_absolutelyContinuous_of_ne`), and the identity operator
   on `C(Set.Icc (0 : ℝ) 1, ℝ)` is not dominated by any single finite Borel measure
   (`no_finite_measure_dominating_identity_operator`).
3. **Corollary 6 (`col:lip`)**: The set of `lam`-Lipschitz functions in `C(K, ℝ)` is non-compact
   whenever `K` is nonempty (`not_isCompact_lipschitzSet`), and dividing the inverse modulus
   `ε / (4 * Λ)` by `4` yields `ε / (16 * Λ)` rather than `16 * ε / Λ`
   (`lipschitz_modulus_inv_quarter`, `lipschitz_modulus_inv_quarter_ne`).

## Main declarations

- `Papers.arxiv_1910_01545.sqrtUnitInterval`: `x ↦ Real.sqrt x` as a continuous map on
  `Set.Icc (0 : ℝ) 1`.
- `Papers.arxiv_1910_01545.not_lipschitzWith_sqrt_unitInterval`: `sqrtUnitInterval` is not
  `LipschitzWith L` for any `L : ℝ≥0`.
- `Papers.arxiv_1910_01545.exists_affine_interp_no_uniform_approx`: an affine nodal interpolator
  on `closedBall 0 1 ⊆ ℝ` that cannot uniformly approximate the zero operator on `{0}`.
- `Papers.arxiv_1910_01545.dirac_not_absolutelyContinuous_of_ne`: distinct Dirac measures on
  `Set.Icc (0 : ℝ) 1` have equal total mass `1` yet fail `Measure.dirac t ≪ Measure.dirac r`.
- `Papers.arxiv_1910_01545.no_finite_measure_dominating_identity_operator`: no finite measure `ν`
  and kernel `W` represent `f ↦ f` on `C(Set.Icc (0 : ℝ) 1, ℝ)`.
- `Papers.arxiv_1910_01545.not_isCompact_lipschitzSet`: `{f : C(K, ℝ) | LipschitzWith lam f}` is
  not compact for nonempty `K`.
- `Papers.arxiv_1910_01545.lipschitz_modulus_inv_quarter`: `(ε / (4 * Λ)) / 4 = ε / (16 * Λ)`.
- `Papers.arxiv_1910_01545.lipschitz_modulus_inv_quarter_ne`: `(ε / (4 * Λ)) / 4 ≠ 16 * ε / Λ`
  for `0 < Λ` and `0 < ε`.

## Source correspondence

In `arXiv:1910.01545v1`:
- `sections/proofs.tex:75, 93` (`Lemma 9`, `\label{lem:sample_conditions}`) and
  `sections/problem_setup.tex:67-82` (`Theorem 5`, `\label{thm:sample_bounds}`):
  `not_lipschitzWith_sqrt_unitInterval`, `exists_affine_interp_no_uniform_approx`.
- `sections/appendix.tex:9-12, 29` (`Lemma 12`, `\label{lem:linear_operator}`):
  `dirac_not_absolutelyContinuous_of_ne`, `no_finite_measure_dominating_identity_operator`.
- `sections/problem_setup.tex:86-87` and `sections/proofs.tex:212`
  (`Corollary 6`, `\label{col:lip}`): `not_isCompact_lipschitzSet`,
  `lipschitz_modulus_inv_quarter`, `lipschitz_modulus_inv_quarter_ne`.
-/

public section

namespace Papers.arxiv_1910_01545

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### Note 1: Non-Lipschitz Continuous Functions and Arbitrary Affine Interpolators -/

section Note1

/-- The square-root function `x ↦ Real.sqrt x` as an element of `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
noncomputable def sqrtUnitInterval : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := Real.sqrt x.1
  continuous_toFun := Real.continuous_sqrt.comp continuous_subtype_val

@[simp]
lemma sqrtUnitInterval_apply (x : Set.Icc (0 : ℝ) 1) :
    sqrtUnitInterval x = Real.sqrt x.1 := by
  simp [sqrtUnitInterval]

/-- `sqrtUnitInterval` is continuous on the compact interval `Set.Icc (0 : ℝ) 1`, yet it has no
finite Lipschitz constant (`Lemma 9`, `lem:sample_conditions`). -/
theorem not_lipschitzWith_sqrt_unitInterval :
    ¬ ∃ L : ℝ≥0, LipschitzWith L sqrtUnitInterval := by
  rintro ⟨L, hL⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (L : ℝ)
  set m : ℝ := (n : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  have hm_ge_one : 1 ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm_sq_ge_one : 1 ≤ m ^ 2 := by nlinarith
  let x : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / m ^ 2, by positivity, div_le_one_of_le₀ hm_sq_ge_one (by positivity)⟩
  let y : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hdist : dist (sqrtUnitInterval x) (sqrtUnitInterval y) ≤ (L : ℝ) * dist x y :=
    hL.dist_le_mul x y
  have hlhs : dist (sqrtUnitInterval x) (sqrtUnitInterval y) = 1 / m := by
    simp only [sqrtUnitInterval_apply, Real.dist_eq, x, y, Real.sqrt_zero, sub_zero]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hm_pos.le,
      abs_of_nonneg (by positivity)]
  have hrhs : dist x y = 1 / m ^ 2 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [x, y, sub_zero]
    exact abs_of_nonneg (by positivity)
  rw [hlhs, hrhs] at hdist
  have hlt : (L : ℝ) * (1 / m ^ 2) < 1 / m := by
    calc (L : ℝ) * (1 / m ^ 2) < m * (1 / m ^ 2) := by
          exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = 1 / m := by field_simp [hm_pos.ne']
  linarith

/-- An affine interpolator on `K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1` at the
single node `x 0 = 0` given by `interp y t = y 0 + 10 * t.1 0` satisfies the exact nodal
interpolation condition `interp y (x j) = y j`, yet no finite map `G : (Fin 1 → ℝ) → (Fin 1 → ℝ)`
makes `φ ↦ interp (G (fun j ↦ φ (x j)))` uniformly `1`-approximate the zero operator on `{0}`
(`Theorem 5`, `thm:sample_bounds`). -/
theorem exists_affine_interp_no_uniform_approx :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    let x : Fin 1 → K := fun _ ↦ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    ∃ interp : (Fin 1 → ℝ) → C(K, ℝ),
      (∀ (y : Fin 1 → ℝ) (j : Fin 1), interp y (x j) = y j) ∧
      (∀ (a : ℝ) (y₁ y₂ : Fin 1 → ℝ),
        interp (a • y₁ + (1 - a) • y₂) = a • interp y₁ + (1 - a) • interp y₂) ∧
      ¬ ∃ G : (Fin 1 → ℝ) → (Fin 1 → ℝ),
        ApproxCommutesOn ({0} : Set C(K, ℝ)) 1
          (fun φ ↦ interp (G (fun j ↦ φ (x j)))) (fun _ ↦ 0) := by
  intro K _ x
  let interp : (Fin 1 → ℝ) → C(K, ℝ) := fun y ↦
    ⟨fun t ↦ y 0 + 10 * t.1 0,
      continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val))⟩
  refine ⟨interp, fun y j ↦ ?_, fun a y₁ y₂ ↦ ?_, ?_⟩
  · have hj : j = 0 := Fin.eq_zero j
    subst hj
    change y 0 + 10 * (0 : EuclideanSpace ℝ (Fin 1)) 0 = y 0
    simp
  · ext t
    change (a * y₁ 0 + (1 - a) * y₂ 0) + 10 * t.1 0 =
      a * (y₁ 0 + 10 * t.1 0) + (1 - a) * (y₂ 0 + 10 * t.1 0)
    ring
  · rintro ⟨G, hcomm⟩
    obtain ⟨η, hη, hbound⟩ := (approxCommutesOn_def _ _ _ _).mp hcomm
    let tp : K := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), by
      simp [K, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]⟩
    let tm : K := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)), by
      simp [K, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]⟩
    have hp : |G (fun j ↦ (0 : C(K, ℝ)) (x j)) 0 + 10| ≤ η := by
      have h := (ContinuousMap.dist_apply_le_dist tp).trans (hbound 0 rfl)
      simpa [interp, tp, Real.dist_eq] using h
    have hm : |G (fun j ↦ (0 : C(K, ℝ)) (x j)) 0 + -10| ≤ η := by
      have h := (ContinuousMap.dist_apply_le_dist tm).trans (hbound 0 rfl)
      simpa [interp, tm, Real.dist_eq] using h
    have h1 := abs_le.mp hp
    have h2 := abs_le.mp hm
    linarith

end Note1

/-! ### Note 2: Non-Domination of the Identity Operator on `C([0, 1])` -/

section Note2

/-- Two distinct Dirac measures on `Set.Icc (0 : ℝ) 1` have identical total mass `1`, yet neither
is absolutely continuous with respect to the other (`Lemma 12`, `lem:linear_operator`). -/
theorem dirac_not_absolutelyContinuous_of_ne
    {t r : Set.Icc (0 : ℝ) 1} (htr : t ≠ r) :
    (Measure.dirac t : Measure (Set.Icc (0 : ℝ) 1)) Set.univ = 1 ∧
    (Measure.dirac r : Measure (Set.Icc (0 : ℝ) 1)) Set.univ = 1 ∧
    ¬ ((Measure.dirac t : Measure (Set.Icc (0 : ℝ) 1)) ≪ Measure.dirac r) := by
  refine ⟨by simp, by simp, fun hac ↦ ?_⟩
  have hr_zero : (Measure.dirac r : Measure (Set.Icc (0 : ℝ) 1)) {t} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton t), Set.indicator_of_notMem]
    simpa [Set.mem_singleton_iff] using htr.symm
  have ht_zero : (Measure.dirac t : Measure (Set.Icc (0 : ℝ) 1)) {t} = 0 :=
    hac hr_zero
  simp at ht_zero

/-- Continuous tent function `s ↦ max 0 (1 - n * |s - t|)` peaking at `t` with value `1`. -/
private noncomputable def tentAt (t : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun s := max 0 (1 - (n : ℝ) * |s.1 - t.1|)
  continuous_toFun := by fun_prop

private lemma tentAt_self (t : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    tentAt t n t = 1 := by
  simp [tentAt]

private lemma tentAt_nonneg (t s : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ tentAt t n s :=
  le_max_left _ _

private lemma tentAt_le_one (t s : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    tentAt t n s ≤ 1 := by
  refine max_le zero_le_one ?_
  have : 0 ≤ (n : ℝ) * |s.1 - t.1| := by positivity
  linarith

private lemma tendsto_tentAt_mul (t s : Set.Icc (0 : ℝ) 1) (w : ℝ) :
    Tendsto (fun n : ℕ ↦ tentAt t n s * w) atTop
      (nhds (({t} : Set (Set.Icc (0 : ℝ) 1)).indicator (fun _ ↦ w) s)) := by
  by_cases hst : s = t
  · subst hst
    simp [tentAt_self]
  · have hdist_pos : 0 < |s.1 - t.1| := abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hst))
    have hnotmem : s ∉ ({t} : Set (Set.Icc (0 : ℝ) 1)) := by simpa using hst
    rw [Set.indicator_of_notMem hnotmem]
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / |s.1 - t.1|) + 1) ?_
    intro n hn
    have hn_ge : 1 / |s.1 - t.1| ≤ (n : ℝ) := by
      have hceil : 1 / |s.1 - t.1| ≤ (Nat.ceil (1 / |s.1 - t.1|) : ℝ) := Nat.le_ceil _
      have hn' : (Nat.ceil (1 / |s.1 - t.1|) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
      linarith
    have hmul : 1 ≤ (n : ℝ) * |s.1 - t.1| := (div_le_iff₀ hdist_pos).mp hn_ge
    have hzero : tentAt t n s = 0 := max_eq_left (by linarith)
    simp [hzero]

/-- There is no finite Borel measure `ν` on `K = Set.Icc (0 : ℝ) 1` and kernel `W : K → K → ℝ`
representing the identity operator `C(K, ℝ) → C(K, ℝ)` via `f t = ∫ s, f s * W t s ∂ν`
(`Lemma 12`, `lem:linear_operator`). -/
theorem no_finite_measure_dominating_identity_operator :
    ¬ ∃ (ν : Measure (Set.Icc (0 : ℝ) 1)) (_ : IsFiniteMeasure ν)
      (W : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ),
      ∀ (t : Set.Icc (0 : ℝ) 1) (f : C(Set.Icc (0 : ℝ) 1, ℝ)),
        f t = ∫ s : Set.Icc (0 : ℝ) 1, f s * W t s ∂ν := by
  rintro ⟨ν, hfin, W, hrep⟩
  have hpos_atom : ∀ t : Set.Icc (0 : ℝ) 1, 0 < ν {t} := by
    intro t
    have hW_int : Integrable (W t) ν := by
      by_contra hnot
      have hint_zero : ∫ s : Set.Icc (0 : ℝ) 1, W t s ∂ν = 0 := integral_undef hnot
      have h1 := hrep t 1
      simp only [ContinuousMap.one_apply, one_mul, hint_zero] at h1
      exact one_ne_zero h1
    have hdom : Tendsto (fun n : ℕ ↦ ∫ s : Set.Icc (0 : ℝ) 1, tentAt t n s * W t s ∂ν) atTop
        (nhds (∫ s : Set.Icc (0 : ℝ) 1, ({t} : Set (Set.Icc (0 : ℝ) 1)).indicator (W t) s ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun s ↦ |W t s|) ?_ hW_int.abs ?_ ?_
      · intro n
        exact ((tentAt t n).continuous.aestronglyMeasurable).mul hW_int.aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tentAt_nonneg t s n)]
        exact mul_le_of_le_one_left (abs_nonneg _) (tentAt_le_one t s n)
      · exact Filter.Eventually.of_forall fun s ↦ tendsto_tentAt_mul t s (W t s)
    have hconst : (fun n : ℕ ↦ ∫ s : Set.Icc (0 : ℝ) 1, tentAt t n s * W t s ∂ν) =
        fun _ : ℕ ↦ (1 : ℝ) := by
      ext n
      rw [← hrep t (tentAt t n), tentAt_self]
    rw [hconst] at hdom
    have heq_one : ∫ s : Set.Icc (0 : ℝ) 1,
        ({t} : Set (Set.Icc (0 : ℝ) 1)).indicator (W t) s ∂ν = 1 :=
      tendsto_nhds_unique hdom tendsto_const_nhds
    by_contra hle
    have hzero : ν {t} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hae : ({t} : Set (Set.Icc (0 : ℝ) 1)).indicator (W t) =ᵐ[ν] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun s hs ↦ ?_) hzero
      by_contra hnotmem
      exact hs (by simp [Set.indicator_of_notMem hnotmem])
    rw [integral_congr_ae hae] at heq_one
    simp only [Pi.zero_apply, integral_zero, zero_ne_one] at heq_one
  have hcnt_set : Set.Countable {t : Set.Icc (0 : ℝ) 1 | 0 < ν {t}} :=
    Measure.countable_meas_level_set_pos measurable_id
  have huniv_eq : {t : Set.Icc (0 : ℝ) 1 | 0 < ν {t}} = Set.univ := by
    ext t
    simp [hpos_atom t]
  rw [huniv_eq, Set.countable_univ_iff] at hcnt_set
  have hcard : Cardinal.mk (Set.Icc (0 : ℝ) 1) = Cardinal.continuum :=
    Cardinal.mk_Icc_real zero_lt_one
  have hle_aleph0 : Cardinal.mk (Set.Icc (0 : ℝ) 1) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hcnt_set
  rw [hcard] at hle_aleph0
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle_aleph0

end Note2

/-! ### Note 3: Non-Compactness of Lipschitz Balls and Modulus Scaling -/

section Note3

/-- For any nonempty pseudometric space `K` and any `lam : ℝ≥0`, the set
`{f : C(K, ℝ) | LipschitzWith lam f}` is not compact in `C(K, ℝ)` (`Corollary 6`, `col:lip`). -/
theorem not_isCompact_lipschitzSet {K : Type*} [PseudoMetricSpace K] [Nonempty K]
    (lam : ℝ≥0) :
    ¬ IsCompact {f : C(K, ℝ) | LipschitzWith lam f} := by
  intro hcomp
  obtain ⟨x₀⟩ := ‹Nonempty K›
  have heval_cont : Continuous (fun f : C(K, ℝ) ↦ f x₀) := by fun_prop
  have himg_comp : IsCompact ((fun f : C(K, ℝ) ↦ f x₀) ''
      {f : C(K, ℝ) | LipschitzWith lam f}) :=
    hcomp.image heval_cont
  have himg_univ : ((fun f : C(K, ℝ) ↦ f x₀) ''
      {f : C(K, ℝ) | LipschitzWith lam f}) = Set.univ := by
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨ContinuousMap.const K c, LipschitzWith.const' c, rfl⟩
  rw [himg_univ] at himg_comp
  exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp himg_comp)

/-- Dividing the inverse modulus `ε / (4 * Λ)` by `4` yields `ε / (16 * Λ)`
(`Corollary 6`, `col:lip`). -/
theorem lipschitz_modulus_inv_quarter {Λ : ℝ} (hΛ : 0 < Λ) (ε : ℝ) :
    (ε / (4 * Λ)) / 4 = ε / (16 * Λ) := by
  field_simp [hΛ.ne']
  ring

/-- For `0 < Λ` and `0 < ε`, the correct scaling `ε / (16 * Λ)` differs from `16 * ε / Λ`
(`Corollary 6`, `col:lip`). -/
theorem lipschitz_modulus_inv_quarter_ne {Λ ε : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) :
    (ε / (4 * Λ)) / 4 ≠ 16 * ε / Λ := by
  rw [lipschitz_modulus_inv_quarter hΛ ε]
  intro heq
  have h1 : ε * Λ = (16 * ε) * (16 * Λ) := by
    have hne1 : 16 * Λ ≠ 0 := by positivity
    have hne2 : Λ ≠ 0 := hΛ.ne'
    calc ε * Λ = (ε / (16 * Λ)) * (16 * Λ) * Λ := by field_simp [hne1]
      _ = (16 * ε / Λ) * (16 * Λ) * Λ := by rw [heq]
      _ = (16 * ε) * (16 * Λ) := by field_simp [hne2]
  nlinarith [mul_pos hε hΛ]

end Note3

end Papers.arxiv_1910_01545
