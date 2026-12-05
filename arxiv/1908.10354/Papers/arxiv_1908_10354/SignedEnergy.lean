module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Alexey Glazyrin, Ryan
   Matzke, Josiah Park, Oleksandr Vlasiuk, "Energy on spheres and discreteness of minimizing
   measures", arXiv:1908.10354 (v1), https://arxiv.org/abs/1908.10354, DOI:
   https://doi.org/10.1016/j.jfa.2021.108995. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Papers.arxiv_1908_10354.PotentialTheory

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Signed Sphere Energy, Positive-Definite Dichotomy, and Local-to-Global Minimization

Signed sphere integrals and energies via Jordan decompositions, the equivalence between positive
definiteness on the sphere, signed energy nonnegativity, and uniform-measure minimization, the
minimizer-support dichotomy, and local-to-global minimization for positive-definite kernels and
even $p$-frame energies.

## Main declarations

- **Signed integrals and energies**:
  `Papers.arxiv_1908_10354.sphereSignedIntegral`,
  `Papers.arxiv_1908_10354.sphereSignedIntegral_toSignedMeasure_sub`,
  `Papers.arxiv_1908_10354.sphereSignedIntegral_toSignedMeasure`,
  `Papers.arxiv_1908_10354.sphereSignedEnergy`,
  `Papers.arxiv_1908_10354.sphereSignedEnergy_toSignedMeasure_sub`,
  `Papers.arxiv_1908_10354.sphereSignedEnergy_eq_expansion`,
  `Papers.arxiv_1908_10354.sphereSignedEnergy_toSignedMeasure`,
  `Papers.arxiv_1908_10354.sphereSignedEnergy_finsetSum_smul_dirac`.
- **Positive-definite characterizations and dichotomy**:
  `Papers.arxiv_1908_10354.isSpherePosDefOn_univ_iff_sphereSignedEnergy_nonneg`,
  `Papers.arxiv_1908_10354.isSpherePosDefOn_univ_iff_uniformSphereMeasure_minimizer_nonneg`,
  `Papers.arxiv_1908_10354.isSpherePosDefUpToConst_iff_uniformSphereMeasure_minimizer`,
  `Papers.arxiv_1908_10354.uniformSphereMeasure_minimizer_or_support_ssubset`.
- **Local-to-global minimization and even $p$-frames**:
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_of_localMinimizer_of_support_subset`,
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_of_localMinimizer_of_posDefUpToConst`,
  `Papers.arxiv_1908_10354.isSpherePosDefOn_univ_pFrameKernel_two_mul`,
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_uniformSphereMeasure_pFrame_two_mul`,
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_of_localMinimizer_pFrame_two_mul`.

## Source correspondence

Coverage of `arXiv:1908.10354v1`:
- Proposition 2.2 (`(i) ↔ (ii) ↔ (iv)`):
  `Papers.arxiv_1908_10354.isSpherePosDefOn_univ_iff_sphereSignedEnergy_nonneg`,
  `Papers.arxiv_1908_10354.isSpherePosDefOn_univ_iff_uniformSphereMeasure_minimizer_nonneg`,
  `Papers.arxiv_1908_10354.isSpherePosDefUpToConst_iff_uniformSphereMeasure_minimizer`.
- Corollary 2.5:
  `Papers.arxiv_1908_10354.uniformSphereMeasure_minimizer_or_support_ssubset`.
- Section 7 (Proposition 7.2, Corollary 7.3, even-$p$ application):
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_of_localMinimizer_of_support_subset`,
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_of_localMinimizer_of_posDefUpToConst`,
  `Papers.arxiv_1908_10354.isSpherePosDefOn_univ_pFrameKernel_two_mul`,
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_uniformSphereMeasure_pFrame_two_mul`,
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_of_localMinimizer_pFrame_two_mul`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_1908_10354

local notation:max "Eucl" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Sph" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### Private helpers -/

section Helpers

private lemma inner_mem_Icc_of_mem_sphere {d : ℕ} (x y : Sph d) :
    ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp <| (abs_real_inner_le_norm _ _).trans_eq <| by
    rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp y.property, mul_one]

private lemma nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) : Nontrivial (Eucl d) :=
  ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
    have h0 := congrArg (fun v : Eucl d ↦ v ⟨0, hd⟩) h; simp at h0⟩⟩

private lemma one_le_of_isProbabilityMeasure_sphere {d : ℕ} {μ : Measure (Sph d)}
    [IsProbabilityMeasure μ] : 1 ≤ d := by
  rcases d with _ | d
  · obtain ⟨x, -⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
    exact absurd (Subsingleton.elim (x : Eucl 0) 0) (ne_zero_of_mem_sphere one_ne_zero x)
  · exact Nat.succ_le_succ (Nat.zero_le d)

private lemma continuous_kernel_uncurry {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Continuous fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ :=
  hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd)) fun p ↦ inner_mem_Icc_of_mem_sphere p.1 p.2

private lemma continuous_kernel_right {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (x : Sph d) : Continuous fun y : Sph d ↦ f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ :=
  (continuous_kernel_uncurry hf).comp (continuous_const.prodMk continuous_id)

private lemma integrable_kernel_right {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] (x : Sph d) :
    Integrable (fun y : Sph d ↦ f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ) μ :=
  (continuous_kernel_right hf x).integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integrable_kernel_prod {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ ν : Measure (Sph d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ) (μ.prod ν) :=
  (continuous_kernel_uncurry hf).integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma isFiniteMeasure_ofReal_smul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ) : IsFiniteMeasure (ENNReal.ofReal c • μ) := by
  refine ⟨?_⟩; rw [_root_.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)

private lemma integral_finsetSum_smul_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {N : ℕ} (w : Fin N → ℝ≥0∞) (hw : ∀ i, w i ≠ ⊤)
    (x : Fin N → α) (g : α → ℝ) :
    ∫ y, g y ∂(∑ i : Fin N, w i • Measure.dirac (x i)) = ∑ i : Fin N, (w i).toReal * g (x i) := by
  rw [integral_finsetSum_measure fun i _ ↦ (integrable_dirac (by simp)).smul_measure (hw i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_smul_measure, integral_dirac, smul_eq_mul]

private lemma max_pos_sub_max_neg (r : ℝ) : max r 0 - max (-r) 0 = r := by
  simp only [max_def]; split_ifs <;> linarith

private lemma exists_measurable_partition_diam_lt (Y : Type*) [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Fin m → Set Y), (∀ k, MeasurableSet (E k)) ∧ Pairwise (Disjoint on E) ∧
      (⋃ k, E k) = univ ∧ ∀ k, ∀ y ∈ E k, ∀ y' ∈ E k, dist y y' < δ := by
  obtain ⟨t, ht_univ⟩ := CompactSpace.elim_nhds_subcover (fun x : Y ↦ ball x (δ / 2))
    fun x ↦ ball_mem_nhds x (half_pos hδ)
  let e : t ≃ Fin t.card := t.equivFin
  let B : Fin t.card → Set Y := fun k ↦ ball (e.symm k : Y) (δ / 2)
  refine ⟨t.card, disjointed B, fun k ↦ ?_, disjoint_disjointed B, ?_, fun k y hy y' hy' ↦ ?_⟩
  · rw [disjointed_eq_inter_compl]
    exact measurableSet_ball.inter
      (MeasurableSet.biInter (to_countable _) fun _ _ ↦ measurableSet_ball.compl)
  · rw [iUnion_disjointed]; ext x; simp only [mem_iUnion, mem_univ, iff_true]
    have hx : x ∈ (⊤ : Set Y) := trivial
    rw [← ht_univ, mem_iUnion₂] at hx; obtain ⟨c, hc, hxc⟩ := hx
    exact ⟨e ⟨c, hc⟩, by simpa [B] using hxc⟩
  · calc dist y y' ≤ dist y (e.symm k : Y) + dist (e.symm k : Y) y' := dist_triangle _ _ _
      _ = dist y (e.symm k : Y) + dist y' (e.symm k : Y) := by rw [dist_comm (e.symm k : Y) y']
      _ < δ / 2 + δ / 2 :=
          add_lt_add (mem_ball.mp (disjointed_subset B k hy))
            (mem_ball.mp (disjointed_subset B k hy'))
      _ = δ := add_halves δ

private lemma abs_setIntegral_sub_const_le {d : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (ρ₁ ρ₂ : Measure (Sph d))
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] {A B : Set (Sph d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (u v : Sph d) {η : ℝ}
    (hbound : ∀ p ∈ A ×ˢ B,
      |f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ - f ⟪(u : Eucl d), (v : Eucl d)⟫_ℝ| ≤ η) :
    |(∫ p in A ×ˢ B, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(ρ₁.prod ρ₂)) -
      ρ₁.real A * ρ₂.real B * f ⟪(u : Eucl d), (v : Eucl d)⟫_ℝ| ≤ ρ₁.real A * ρ₂.real B * η := by
  have hprod : (ρ₁.prod ρ₂).real (A ×ˢ B) = ρ₁.real A * ρ₂.real B := by
    simp [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rw [← hprod, show (ρ₁.prod ρ₂).real (A ×ˢ B) * f ⟪(u : Eucl d), (v : Eucl d)⟫_ℝ =
      ∫ _ in A ×ˢ B, f ⟪(u : Eucl d), (v : Eucl d)⟫_ℝ ∂(ρ₁.prod ρ₂) by
        rw [setIntegral_const, smul_eq_mul],
    ← integral_sub (integrable_kernel_prod hf ρ₁ ρ₂).integrableOn
      (integrableOn_const (measure_ne_top _ _)), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on
    ((integrable_kernel_prod hf ρ₁ ρ₂).integrableOn.sub
      (integrableOn_const (measure_ne_top _ _))).norm
    (integrableOn_const (measure_ne_top _ _)) (hA.prod hB)
    fun p hp ↦ by rw [Real.norm_eq_abs]; exact hbound p hp).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]

end Helpers

/-! ### 1. Signed Integrals and Signed Sphere Energy -/

section SignedEnergy

/-- Integral of a real-valued function `g` with respect to a signed measure `ν`, defined via the
Jordan decomposition `ν = ν⁺ - ν⁻` as `∫ g ∂ν⁺ - ∫ g ∂ν⁻`. -/
noncomputable def sphereSignedIntegral {α : Type*} [MeasurableSpace α]
    (g : α → ℝ) (ν : SignedMeasure α) : ℝ :=
  ∫ x, g x ∂ν.toJordanDecomposition.posPart - ∫ x, g x ∂ν.toJordanDecomposition.negPart

/-- Definitional formula for `Papers.arxiv_1908_10354.sphereSignedIntegral`. -/
theorem sphereSignedIntegral_def {α : Type*} [MeasurableSpace α]
    (g : α → ℝ) (ν : SignedMeasure α) :
    sphereSignedIntegral g ν =
      ∫ x, g x ∂ν.toJordanDecomposition.posPart -
        ∫ x, g x ∂ν.toJordanDecomposition.negPart := by rfl

private lemma jordan_posPart_le_of_sub {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.posPart ≤ μ₁ := by
  set ν := μ₁.toSignedMeasure - μ₂.toSignedMeasure
  obtain ⟨i, hi₁, hi₂, _, hpos, _⟩ := ν.toJordanDecomposition_spec
  refine Measure.le_iff.mpr fun s hs ↦ ?_; rw [hpos]
  have hreal : (ν.toMeasureOfZeroLE i hi₁ hi₂).real s ≤ μ₁.real s := by
    rw [SignedMeasure.toMeasureOfZeroLE_real_apply _ hi₂ hi₁ hs]
    change (μ₁.toSignedMeasure - μ₂.toSignedMeasure) (i ∩ s) ≤ μ₁.real s
    rw [Measure.toSignedMeasure_sub_apply (hi₁.inter hs)]
    linarith [measureReal_mono (μ := μ₁) (inter_subset_right (s := i) (t := s)),
      measureReal_nonneg (μ := μ₂) (s := i ∩ s)]
  rw [← ofReal_measureReal (μ := ν.toMeasureOfZeroLE i hi₁ hi₂) (s := s),
    ← ofReal_measureReal (μ := μ₁) (s := s)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma jordan_negPart_le_of_sub {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.negPart ≤ μ₂ := by
  set ν := μ₁.toSignedMeasure - μ₂.toSignedMeasure
  obtain ⟨i, hi₁, _, hi₃, _, hneg⟩ := ν.toJordanDecomposition_spec
  refine Measure.le_iff.mpr fun s hs ↦ ?_; rw [hneg]
  have hreal : (ν.toMeasureOfLEZero iᶜ hi₁.compl hi₃).real s ≤ μ₂.real s := by
    rw [SignedMeasure.toMeasureOfLEZero_real_apply _ hi₃ hi₁.compl hs]
    change -(μ₁.toSignedMeasure - μ₂.toSignedMeasure) (iᶜ ∩ s) ≤ μ₂.real s
    rw [Measure.toSignedMeasure_sub_apply (hi₁.compl.inter hs)]
    linarith [measureReal_mono (μ := μ₂) (inter_subset_right (s := iᶜ) (t := s)),
      measureReal_nonneg (μ := μ₁) (s := iᶜ ∩ s)]
  rw [← ofReal_measureReal (μ := ν.toMeasureOfLEZero iᶜ hi₁.compl hi₃) (s := s),
    ← ofReal_measureReal (μ := μ₂) (s := s)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- For finite measures `μ₁, μ₂` and a function `g` integrable against both, the signed integral
against `μ₁.toSignedMeasure - μ₂.toSignedMeasure` equals `∫ g ∂μ₁ - ∫ g ∂μ₂`. -/
theorem sphereSignedIntegral_toSignedMeasure_sub {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {g : α → ℝ} (hg₁ : Integrable g μ₁) (hg₂ : Integrable g μ₂) :
    sphereSignedIntegral g (μ₁.toSignedMeasure - μ₂.toSignedMeasure) =
      ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ := by
  set ν := μ₁.toSignedMeasure - μ₂.toSignedMeasure
  set νp := ν.toJordanDecomposition.posPart; set νn := ν.toJordanDecomposition.negPart
  have hpos_int : Integrable g νp := hg₁.mono_measure (jordan_posPart_le_of_sub μ₁ μ₂)
  have hneg_int : Integrable g νn := hg₂.mono_measure (jordan_negPart_le_of_sub μ₁ μ₂)
  have hmeas_eq : μ₁ + νn = μ₂ + νp := by
    refine Measure.ext fun s hs ↦ ?_
    have hj : ν.toJordanDecomposition.toSignedMeasure s = ν s :=
      congrArg (fun m : SignedMeasure α ↦ m s) ν.toSignedMeasure_toJordanDecomposition
    rw [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hs] at hj
    change νp.real s - νn.real s = (μ₁.toSignedMeasure - μ₂.toSignedMeasure) s at hj
    rw [Measure.toSignedMeasure_sub_apply hs] at hj
    have hreal : (μ₁ + νn).real s = (μ₂ + νp).real s := by
      rw [measureReal_add_apply, measureReal_add_apply]; linarith
    rw [← ofReal_measureReal (μ := μ₁ + νn) (s := s),
      ← ofReal_measureReal (μ := μ₂ + νp) (s := s), hreal]
  have hint_eq : ∫ x, g x ∂(μ₁ + νn) = ∫ x, g x ∂(μ₂ + νp) := by rw [hmeas_eq]
  rw [integral_add_measure hg₁ hneg_int, integral_add_measure hg₂ hpos_int] at hint_eq
  rw [sphereSignedIntegral_def]; linarith

/-- For a finite measure `μ` and an integrable function `g`, the signed integral against
`μ.toSignedMeasure` equals the Bochner integral `∫ g ∂μ`. -/
theorem sphereSignedIntegral_toSignedMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ} (hg : Integrable g μ) :
    sphereSignedIntegral g μ.toSignedMeasure = ∫ x, g x ∂μ := by
  simpa using sphereSignedIntegral_toSignedMeasure_sub hg (integrable_zero_measure (f := g))

variable {d : ℕ}

/-- The energy of a signed Borel measure `ν` on the unit sphere with respect to a kernel
`f : ℝ → ℝ`, defined by iterating `Papers.arxiv_1908_10354.sphereSignedIntegral`. -/
noncomputable def sphereSignedEnergy (f : ℝ → ℝ) (ν : SignedMeasure (Sph d)) : ℝ :=
  sphereSignedIntegral
    (fun x : Sph d ↦ sphereSignedIntegral (fun y : Sph d ↦ f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ) ν) ν

/-- Definitional formula for `Papers.arxiv_1908_10354.sphereSignedEnergy`. -/
theorem sphereSignedEnergy_def (f : ℝ → ℝ) (ν : SignedMeasure (Sph d)) :
    sphereSignedEnergy f ν = sphereSignedIntegral
      (fun x : Sph d ↦ sphereSignedIntegral (fun y : Sph d ↦ f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ) ν)
      ν := by rfl

/-- For finite measures `μ₁, μ₂` and a kernel continuous on `[-1, 1]`, the signed energy of
`μ₁.toSignedMeasure - μ₂.toSignedMeasure` equals
`I_f(μ₁) - 2 ∫ F_{μ₂} ∂μ₁ + I_f(μ₂)`. -/
theorem sphereSignedEnergy_toSignedMeasure_sub {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ₁ μ₂ : Measure (Sph d)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    sphereSignedEnergy f (μ₁.toSignedMeasure - μ₂.toSignedMeasure) =
      sphereEnergy f μ₁ - 2 * ∫ x, spherePotential f μ₂ x ∂μ₁ + sphereEnergy f μ₂ := by
  rw [sphereSignedEnergy_def]
  have hinner : (fun x : Sph d ↦
      sphereSignedIntegral (fun y : Sph d ↦ f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ)
        (μ₁.toSignedMeasure - μ₂.toSignedMeasure)) =
      spherePotential f μ₁ - spherePotential f μ₂ := by
    ext x
    rw [Pi.sub_apply, spherePotential_def, spherePotential_def]
    exact sphereSignedIntegral_toSignedMeasure_sub
      (integrable_kernel_right hf μ₁ x) (integrable_kernel_right hf μ₂ x)
  rw [hinner]
  have hint (ρ₁ ρ₂ : Measure (Sph d)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
      Integrable (spherePotential f ρ₁) ρ₂ :=
    (continuous_spherePotential hf ρ₁).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [sphereSignedIntegral_toSignedMeasure_sub ((hint μ₁ μ₁).sub (hint μ₂ μ₁))
      ((hint μ₁ μ₂).sub (hint μ₂ μ₂))]
  change (∫ x, (spherePotential f μ₁ x - spherePotential f μ₂ x) ∂μ₁) -
      (∫ x, (spherePotential f μ₁ x - spherePotential f μ₂ x) ∂μ₂) = _
  rw [integral_sub (hint μ₁ μ₁) (hint μ₂ μ₁), integral_sub (hint μ₁ μ₂) (hint μ₂ μ₂),
    integral_spherePotential_comm hf μ₁ μ₂,
    ← sphereEnergy_eq_integral_spherePotential, ← sphereEnergy_eq_integral_spherePotential]; ring

/-- Jordan-decomposition expansion of `Papers.arxiv_1908_10354.sphereSignedEnergy`:
`I_f(ν) = I_f(ν⁺) - 2 ∫ F_{ν⁻} ∂ν⁺ + I_f(ν⁻)`. -/
theorem sphereSignedEnergy_eq_expansion {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (ν : SignedMeasure (Sph d)) :
    sphereSignedEnergy f ν =
      sphereEnergy f ν.toJordanDecomposition.posPart -
        2 * ∫ x, spherePotential f ν.toJordanDecomposition.negPart x
            ∂ν.toJordanDecomposition.posPart +
        sphereEnergy f ν.toJordanDecomposition.negPart := by
  nth_rw 1 [← ν.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  exact sphereSignedEnergy_toSignedMeasure_sub hf _ _

/-- For a finite measure `μ` and a kernel continuous on `[-1, 1]`, the signed energy of
`μ.toSignedMeasure` coincides with `Papers.arxiv_1908_10354.sphereEnergy f μ`. -/
theorem sphereSignedEnergy_toSignedMeasure {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] :
    sphereSignedEnergy f μ.toSignedMeasure = sphereEnergy f μ := by
  simpa using sphereSignedEnergy_toSignedMeasure_sub hf μ 0

/-- Evaluating the signed sphere energy on a finite real linear combination of Dirac signed
measures `∑ i, c i • (Measure.dirac (x i)).toSignedMeasure` yields the real quadratic form
`∑ i, ∑ j, c i * c j * f ⟪x i, x j⟫` (for any kernel `f : ℝ → ℝ`). -/
theorem sphereSignedEnergy_finsetSum_smul_dirac {N : ℕ} (f : ℝ → ℝ) (x : Fin N → Sph d)
    (c : Fin N → ℝ) :
    sphereSignedEnergy f (∑ i : Fin N, c i • (Measure.dirac (x i)).toSignedMeasure) =
      ∑ i : Fin N, ∑ j : Fin N, c i * c j * f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ := by
  let μ₁ : Measure (Sph d) := ∑ i : Fin N, ENNReal.ofReal (max (c i) 0) • Measure.dirac (x i)
  let μ₂ : Measure (Sph d) := ∑ i : Fin N, ENNReal.ofReal (max (-c i) 0) • Measure.dirac (x i)
  have : ∀ i : Fin N, IsFiniteMeasure (ENNReal.ofReal (max (c i) 0) • Measure.dirac (x i)) :=
    fun _ ↦ isFiniteMeasure_ofReal_smul _ _
  have : ∀ i : Fin N, IsFiniteMeasure (ENNReal.ofReal (max (-c i) 0) • Measure.dirac (x i)) :=
    fun _ ↦ isFiniteMeasure_ofReal_smul _ _
  have hν : (∑ i : Fin N, c i • (Measure.dirac (x i)).toSignedMeasure) =
      μ₁.toSignedMeasure - μ₂.toSignedMeasure := by
    ext s hs
    rw [Measure.toSignedMeasure_sub_apply hs, FunLike.coe_sum, Finset.sum_apply]
    simp only [_root_.smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hs,
      μ₁, μ₂, measureReal_def, _root_.sum_apply]
    have hne (r : Fin N → ℝ) (i : Fin N) :
        ENNReal.ofReal (r i) * Measure.dirac (x i) s ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [ENNReal.toReal_sum (fun i _ ↦ hne (fun j ↦ max (c j) 0) i),
      ENNReal.toReal_sum (fun i _ ↦ hne (fun j ↦ max (-c j) 0) i), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _),
        ENNReal.toReal_ofReal (le_max_right _ _), ← sub_mul, max_pos_sub_max_neg]
  have hint_dirac (g : Sph d → ℝ) : Integrable g μ₁ ∧ Integrable g μ₂ :=
    ⟨integrable_finsetSum_measure.mpr fun i _ ↦
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top,
      integrable_finsetSum_measure.mpr fun i _ ↦
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top⟩
  have hcomb (g : Sph d → ℝ) :
      sphereSignedIntegral g (μ₁.toSignedMeasure - μ₂.toSignedMeasure) =
        ∑ i : Fin N, c i * g (x i) := by
    rw [sphereSignedIntegral_toSignedMeasure_sub (hint_dirac g).1 (hint_dirac g).2]
    dsimp only [μ₁, μ₂]
    rw [integral_finsetSum_smul_dirac _ (fun _ ↦ ENNReal.ofReal_ne_top),
      integral_finsetSum_smul_dirac _ (fun _ ↦ ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _),
        ← sub_mul, max_pos_sub_max_neg]
  rw [hν, sphereSignedEnergy_def]; simp_rw [hcomb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

end SignedEnergy

/-! ### 2. Positive-Definite Characterizations and Minimizer-Support Dichotomy -/

section PositiveDefiniteCharacterizations

variable {d : ℕ}

private lemma sphereSignedEnergy_nonneg_of_isSpherePosDefOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hpd : IsSpherePosDefOn (univ : Set (Sph d)) f) (ν : SignedMeasure (Sph d)) :
    0 ≤ sphereSignedEnergy f ν := by
  by_cases hne : Nonempty (Sph d)
  · obtain ⟨x₀⟩ := hne
    set νp := ν.toJordanDecomposition.posPart; set νn := ν.toJordanDecomposition.negPart
    suffices hneg : -sphereSignedEnergy f ν ≤ 0 by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    set M : ℝ := νp.real univ + νn.real univ; have hM_pos : 0 < M ^ 2 + 1 := by positivity
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := (Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (continuous_kernel_uncurry hf)))
      (ε / (M ^ 2 + 1)) (div_pos hε hM_pos)
    obtain ⟨m, E, hE_meas, hE_disj, hE_univ, hE_diam⟩ :=
      exists_measurable_partition_diam_lt (Sph d) hδ_pos
    classical
    let pt (k : Fin m) : Sph d := if hk : (E k).Nonempty then hk.choose else x₀
    have hpt_mem (k : Fin m) (hk : (E k).Nonempty) : pt k ∈ E k := by
      dsimp only [pt]; rw [dite_eq_left hk]; exact hk.choose_spec
    let w (k : Fin m) : ℝ := νp.real (E k) - νn.real (E k)
    have hmat_nonneg : 0 ≤ ∑ j : Fin m, ∑ k : Fin m, w j * w k *
        f ⟪(pt j : Eucl d), (pt k : Eucl d)⟫_ℝ :=
      (isSpherePosDefOn_iff_real_quadForm.mp hpd) m pt (fun _ ↦ mem_univ _) w
    have hcell_pair : Pairwise (Disjoint on fun p : Fin m × Fin m ↦ E p.1 ×ˢ E p.2) := by
      rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ hne_jk; dsimp only [Function.onFun]; rw [Set.disjoint_prod]
      by_cases hj : j₁ = j₂
      · subst hj; exact Or.inr (hE_disj fun hk ↦ hne_jk (Prod.ext rfl hk))
      · exact Or.inl (hE_disj hj)
    have hcell_univ : (⋃ p : Fin m × Fin m, E p.1 ×ˢ E p.2) = univ := by
      ext ⟨u, v⟩; simp only [mem_iUnion, mem_prod, Prod.exists, mem_univ, iff_true]
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hE_univ.symm ▸ mem_univ u)
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hE_univ.symm ▸ mem_univ v); exact ⟨j, k, hj, hk⟩
    have hpair_err (ρ₁ ρ₂ : Measure (Sph d)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
        |(∫ p, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(ρ₁.prod ρ₂)) -
          ∑ j : Fin m, ∑ k : Fin m, ρ₁.real (E j) * ρ₂.real (E k) *
            f ⟪(pt j : Eucl d), (pt k : Eucl d)⟫_ℝ| ≤
          ρ₁.real univ * ρ₂.real univ * (ε / (M ^ 2 + 1)) := by
      rw [← setIntegral_univ, ← hcell_univ,
        integral_iUnion_fintype (fun p : Fin m × Fin m ↦ (hE_meas p.1).prod (hE_meas p.2))
          hcell_pair (fun _ ↦ (integrable_kernel_prod hf ρ₁ ρ₂).integrableOn),
        Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
      have htot : ρ₁.real univ * ρ₂.real univ =
          ∑ j : Fin m, ∑ k : Fin m, ρ₁.real (E j) * ρ₂.real (E k) := by
        rw [← hE_univ, measureReal_iUnion_fintype hE_disj hE_meas,
          measureReal_iUnion_fintype hE_disj hE_meas, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      rw [htot, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      exact abs_setIntegral_sub_const_le hf ρ₁ ρ₂ (hE_meas j) (hE_meas k) (pt j) (pt k)
        (η := ε / (M ^ 2 + 1)) fun p hp ↦ by
          have hp_dist : dist p (pt j, pt k) < δ := by
            rw [Prod.dist_eq]
            exact max_lt (hE_diam j p.1 hp.1 (pt j) (hpt_mem j ⟨p.1, hp.1⟩))
              (hE_diam k p.2 hp.2 (pt k) (hpt_mem k ⟨p.2, hp.2⟩))
          rw [← Real.dist_eq]; exact (hδ_uc hp_dist).le
    have hsigned_prod : sphereSignedEnergy f ν =
        (∫ p, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(νp.prod νp)) -
        (∫ p, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(νp.prod νn)) -
        (∫ p, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(νn.prod νp)) +
        (∫ p, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(νn.prod νn)) := by
      rw [sphereSignedEnergy_eq_expansion hf ν, integral_prod _ (integrable_kernel_prod hf νp νp),
        integral_prod _ (integrable_kernel_prod hf νp νn),
        integral_prod _ (integrable_kernel_prod hf νn νp),
        integral_prod _ (integrable_kernel_prod hf νn νn)]
      have hsym := integral_spherePotential_comm hf νp νn; simp_rw [spherePotential_def] at hsym
      rw [hsym, ← sphereEnergy_def, ← sphereEnergy_def]; simp_rw [← spherePotential_def]; ring
    have hw_sum : ∑ j : Fin m, ∑ k : Fin m, w j * w k * f ⟪(pt j : Eucl d), (pt k : Eucl d)⟫_ℝ =
        (∑ j : Fin m, ∑ k : Fin m, νp.real (E j) * νp.real (E k) *
          f ⟪(pt j : Eucl d), (pt k : Eucl d)⟫_ℝ) -
        (∑ j : Fin m, ∑ k : Fin m, νp.real (E j) * νn.real (E k) *
          f ⟪(pt j : Eucl d), (pt k : Eucl d)⟫_ℝ) -
        (∑ j : Fin m, ∑ k : Fin m, νn.real (E j) * νp.real (E k) *
          f ⟪(pt j : Eucl d), (pt k : Eucl d)⟫_ℝ) +
        (∑ j : Fin m, ∑ k : Fin m, νn.real (E j) * νn.real (E k) *
          f ⟪(pt j : Eucl d), (pt k : Eucl d)⟫_ℝ) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w]; ring
    have hpp := abs_le.mp (hpair_err νp νp); have hpn := abs_le.mp (hpair_err νp νn)
    have hnp := abs_le.mp (hpair_err νn νp); have hnn := abs_le.mp (hpair_err νn νn)
    have hM_sq : (νp.real univ * νp.real univ + νp.real univ * νn.real univ +
        νn.real univ * νp.real univ + νn.real univ * νn.real univ) * (ε / (M ^ 2 + 1)) ≤ ε := by
      have : νp.real univ * νp.real univ + νp.real univ * νn.real univ +
          νn.real univ * νp.real univ + νn.real univ * νn.real univ = M ^ 2 := by
        dsimp only [M]; ring
      rw [this, mul_div_assoc', div_le_iff₀ hM_pos]; nlinarith
    linarith [hmat_nonneg, hsigned_prod, hw_sum, hpp.1, hpn.2, hnp.2, hnn.1, hM_sq]
  · rw [not_nonempty_iff] at hne; rw [sphereSignedEnergy_eq_expansion hf ν]
    have hp0 : ν.toJordanDecomposition.posPart = 0 := Subsingleton.elim _ _
    have hn0 : ν.toJordanDecomposition.negPart = 0 := Subsingleton.elim _ _
    simp [hp0, hn0]

/-- For a kernel `f` continuous on `[-1, 1]`, positive definiteness on the entire sphere is
equivalent to nonnegativity of the signed energy `sphereSignedEnergy f ν` for every signed Borel
measure `ν`. -/
theorem isSpherePosDefOn_univ_iff_sphereSignedEnergy_nonneg {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IsSpherePosDefOn (univ : Set (Sph d)) f ↔
      ∀ ν : SignedMeasure (Sph d), 0 ≤ sphereSignedEnergy f ν := by
  refine ⟨sphereSignedEnergy_nonneg_of_isSpherePosDefOn hf, fun hsigned ↦ ?_⟩
  rw [isSpherePosDefOn_iff_real_quadForm]
  intro N x _ c; rw [← sphereSignedEnergy_finsetSum_smul_dirac f x c]; exact hsigned _

/-- For `1 ≤ d` and a kernel `f` continuous on `[-1, 1]`, positive definiteness on the sphere is
equivalent to the uniform surface measure minimizing `I_f` with nonnegative minimal energy. -/
theorem isSpherePosDefOn_univ_iff_uniformSphereMeasure_minimizer_nonneg (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IsSpherePosDefOn (univ : Set (Sph d)) f ↔
      IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) ∧
      0 ≤ sphereEnergy f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) := by
  have : Nontrivial (Eucl d) := nontrivial_euclideanSpace_of_one_le hd
  set σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
  constructor
  · intro hpd
    have hsigned := (isSpherePosDefOn_univ_iff_sphereSignedEnergy_nonneg hf).mp hpd
    have hnonneg : 0 ≤ sphereEnergy f σ := by
      rw [← sphereSignedEnergy_toSignedMeasure hf σ]; exact hsigned σ.toSignedMeasure
    refine ⟨isSphereEnergyMinimizer_iff.mpr ⟨inferInstance, fun μ hμ ↦ ?_⟩, hnonneg⟩
    have : IsProbabilityMeasure μ := hμ
    have h0 := hsigned (μ.toSignedMeasure - σ.toSignedMeasure)
    rw [sphereSignedEnergy_toSignedMeasure_sub hf μ σ] at h0
    have hcross : ∫ x, spherePotential f σ x ∂μ = sphereEnergy f σ := by
      have hconst : (fun x : Sph d ↦ spherePotential f σ x) = fun _ ↦ sphereEnergy f σ :=
        funext fun x ↦ spherePotential_uniformSphereMeasure_eq_sphereEnergy hf x
      rw [hconst, integral_const, probReal_univ, one_smul]
    linarith
  · rintro ⟨hmin, hnonneg⟩
    have hsupp := isSpherePosDefOn_support_of_minimizer hf hmin hnonneg
    rwa [TauCeti.Probability.support_uniformSphereMeasure] at hsupp

/-- For `1 ≤ d` and a kernel `f` continuous on `[-1, 1]`, `f` is positive definite on the sphere
up to an additive constant if and only if the uniform surface measure minimizes `I_f`. -/
theorem isSpherePosDefUpToConst_iff_uniformSphereMeasure_minimizer (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IsSpherePosDefUpToConst (d := d) f ↔
      IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) := by
  have : Nontrivial (Eucl d) := nontrivial_euclideanSpace_of_one_le hd
  set σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
  constructor
  · intro hpd
    obtain ⟨c, hc⟩ := isSpherePosDefUpToConst_iff.mp hpd
    exact (isSphereEnergyMinimizer_add_const_iff hf c).mp
      ((isSpherePosDefOn_univ_iff_uniformSphereMeasure_minimizer_nonneg hd
        (hf.add continuousOn_const)).mp hc).1
  · intro hmin
    have hf' : ContinuousOn (fun t ↦ f t + -sphereEnergy f σ) (Icc (-1 : ℝ) 1) :=
      hf.add continuousOn_const
    refine isSpherePosDefUpToConst_iff.mpr ⟨-sphereEnergy f σ,
      (isSpherePosDefOn_univ_iff_uniformSphereMeasure_minimizer_nonneg hd hf').mpr
        ⟨(isSphereEnergyMinimizer_add_const_iff hf (-sphereEnergy f σ)).mpr hmin, ?_⟩⟩
    rw [sphereEnergy_add_const hf σ (-sphereEnergy f σ), add_neg_cancel]

/-- Dichotomy for continuous spherical kernels: either the uniform surface measure minimizes `I_f`,
or every minimizer of `I_f` is supported on a proper subset of the sphere. -/
theorem uniformSphereMeasure_minimizer_or_support_ssubset {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) ∨
      ∀ μ : Measure (Sph d), IsSphereEnergyMinimizer f μ → μ.support ⊂ univ := by
  by_cases hσ : IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl d))
  · exact Or.inl hσ
  · refine Or.inr fun μ hμ ↦ ?_
    have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hμ).1
    refine ssubset_univ_iff.mpr fun hsupp_univ ↦ hσ ?_
    refine (isSpherePosDefUpToConst_iff_uniformSphereMeasure_minimizer
      (one_le_of_isProbabilityMeasure_sphere (μ := μ)) hf).mp
      (isSpherePosDefUpToConst_iff.mpr ⟨-sphereEnergy f μ, ?_⟩)
    have hf' : ContinuousOn (fun t ↦ f t + -sphereEnergy f μ) (Icc (-1 : ℝ) 1) :=
      hf.add continuousOn_const
    have hpd := isSpherePosDefOn_support_of_minimizer hf'
      ((isSphereEnergyMinimizer_add_const_iff hf (-sphereEnergy f μ)).mpr hμ)
      (by rw [sphereEnergy_add_const hf μ (-sphereEnergy f μ), add_neg_cancel])
    rwa [hsupp_univ] at hpd

end PositiveDefiniteCharacterizations

/-! ### 3. Local-to-Global Minimization and Even $p$-Frame Energies -/

section LocalGlobal

variable {d : ℕ}

/-- If `f` is continuous on `[-1, 1]`, `ν` is a global minimizer of `I_f`, and `ξ` is a local
minimizer of `I_f` with `ξ.support ⊆ ν.support`, then `ξ` is also a global minimizer of `I_f`. -/
theorem isSphereEnergyMinimizer_of_localMinimizer_of_support_subset {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {ν ξ : Measure (Sph d)}
    (hν : IsSphereEnergyMinimizer f ν) (hξ : IsSphereEnergyLocalMinimizer f ξ)
    (hsupp : ξ.support ⊆ ν.support) : IsSphereEnergyMinimizer f ξ := by
  obtain ⟨hν_prob, hν_min⟩ := isSphereEnergyMinimizer_iff.mp hν
  obtain ⟨hξ_prob, hξ_loc⟩ := isSphereEnergyLocalMinimizer_iff.mp hξ
  refine isSphereEnergyMinimizer_iff.mpr ⟨hξ_prob, fun μ hμ ↦ le_trans ?_ (hν_min μ hμ)⟩
  by_contra hlt; push Not at hlt
  obtain ⟨τ₀, hτ₀, hloc⟩ := hξ_loc ν hν_prob
  set τ : ℝ := min (τ₀ / 2) (1 / 2)
  have hτ_pos : 0 < τ := lt_min (half_pos hτ₀) (by norm_num)
  have hτ_le1 : τ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hle := hloc τ hτ_pos ((min_le_left _ _).trans_lt (half_lt_self hτ₀)) hτ_le1
  rw [sphereEnergy_convex_comb hf ξ ν (sub_nonneg.mpr hτ_le1) hτ_pos.le] at hle
  have hcross : ∫ x, spherePotential f ν x ∂ξ = sphereEnergy f ν := by
    have hae : ∀ᵐ x ∂ξ, spherePotential f ν x = sphereEnergy f ν := by
      filter_upwards [ae_iff.mpr Measure.measure_compl_support] with x hx
      exact spherePotential_eq_sphereEnergy_of_mem_support hf hν (hsupp (by simpa using hx))
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  rw [hcross] at hle
  nlinarith [mul_pos hτ_pos (show 0 < 2 - τ by linarith)]

/-- If `f` is continuous on `[-1, 1]` and positive definite on the sphere up to an additive
constant, then every local minimizer of `I_f` is a global minimizer. -/
theorem isSphereEnergyMinimizer_of_localMinimizer_of_posDefUpToConst {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hpd : IsSpherePosDefUpToConst (d := d) f)
    {ξ : Measure (Sph d)} (hξ : IsSphereEnergyLocalMinimizer f ξ) :
    IsSphereEnergyMinimizer f ξ := by
  have : IsProbabilityMeasure ξ := (isSphereEnergyLocalMinimizer_iff.mp hξ).1
  have hσ := (isSpherePosDefUpToConst_iff_uniformSphereMeasure_minimizer
    (one_le_of_isProbabilityMeasure_sphere (μ := ξ)) hf).mp hpd
  refine isSphereEnergyMinimizer_of_localMinimizer_of_support_subset hf hσ hξ ?_
  rw [TauCeti.Probability.support_uniformSphereMeasure]; exact subset_univ _

/-- For every `k : ℕ`, the even $p$-frame kernel `pFrameKernel (2 * k)` (`t ↦ |t|^(2k) = t^(2k)`)
is positive definite on the entire unit sphere. -/
theorem isSpherePosDefOn_univ_pFrameKernel_two_mul (k : ℕ) :
    IsSpherePosDefOn (univ : Set (Sph d)) (pFrameKernel (2 * (k : ℝ))) := by
  rw [isSpherePosDefOn_iff_posSemidef_real]; intro N x _
  have hpow (t : ℝ) : pFrameKernel (2 * (k : ℝ)) t = t ^ (2 * k) := by
    rw [pFrameKernel_apply, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
  have hmat : (Matrix.of fun i j : Fin N ↦
      pFrameKernel (2 * (k : ℝ)) ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ) =
      fun i j : Fin N ↦ (Matrix.gram ℝ fun r : Fin N ↦ (x r : Eucl d)) i j ^ (2 * k) := by
    ext i j; simp only [Matrix.of_apply, Matrix.gram_apply, hpow]
  rw [hmat]
  exact (Matrix.posSemidef_gram ℝ fun r : Fin N ↦ (x r : Eucl d)).hadamard_pow (2 * k)

/-- For `1 ≤ d` and every `k : ℕ`, the uniform surface measure minimizes the $(2k)$-frame
energy on the unit sphere in `ℝ^d`. -/
theorem isSphereEnergyMinimizer_uniformSphereMeasure_pFrame_two_mul (hd : 1 ≤ d) (k : ℕ) :
    IsSphereEnergyMinimizer (pFrameKernel (2 * (k : ℝ)))
      (TauCeti.Probability.uniformSphereMeasure (Eucl d)) :=
  ((isSpherePosDefOn_univ_iff_uniformSphereMeasure_minimizer_nonneg hd
      (continuousOn_pFrameKernel (by positivity))).mp
    (isSpherePosDefOn_univ_pFrameKernel_two_mul k)).1

/-- For every `k : ℕ`, every local minimizer of the $(2k)$-frame energy on the unit sphere is a
global minimizer. -/
theorem isSphereEnergyMinimizer_of_localMinimizer_pFrame_two_mul (k : ℕ)
    {ξ : Measure (Sph d)} (hξ : IsSphereEnergyLocalMinimizer (pFrameKernel (2 * (k : ℝ))) ξ) :
    IsSphereEnergyMinimizer (pFrameKernel (2 * (k : ℝ))) ξ :=
  isSphereEnergyMinimizer_of_localMinimizer_of_posDefUpToConst
    (continuousOn_pFrameKernel (by positivity))
    (isSpherePosDefUpToConst_iff.mpr
      ⟨0, by simpa using isSpherePosDefOn_univ_pFrameKernel_two_mul (d := d) k⟩)
    hξ

end LocalGlobal

end Papers.arxiv_1908_10354
