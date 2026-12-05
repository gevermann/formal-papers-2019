module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Jaiswal, D. Bahuguna, "Study of
   fractional evolution equations involving Hilfer fractional derivative of order $1<\gamma<2$
   and type $0 \leq \delta \leq 1$", arXiv:1907.11470, https://arxiv.org/abs/1907.11470.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1907_11470.CosineOperator
public import Papers.arxiv_1907_11470.PropagatorBounds

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_1907_11470.LaplaceResolvent
import Papers.arxiv_1907_11470.ScalarLinear
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Concrete Dirichlet Operator and Spectral Mittag-Leffler Families on $L^2[0,\pi]$

Concrete Hilbert-space realization on $X = L^2([0, \pi], \mathbb{R})$ for Section 6 of
`arXiv:1907.11470` (`main.tex`, lines 826–845), proved under standard Lean axioms.
Line 838 writes $w() \in X$ and $\omega(0) = w(\pi) = 0$ for $w \in X$ with
$w(0) = w(\pi) = 0$; lines 841–842 write $g_n \sin nx$ for $\langle e_n, g \rangle e_n(x)$.

## Main declarations

- `DirichletIntervalL2`, `piSineFun`, `piSineL2`, `orthonormal_piSineL2`, `piSineBasis`:
  $L^2([0, \pi], \mathbb{R})$ and its orthonormal Fourier sine Hilbert basis.
- `HasDirichletSecondDerivL2`, `dirichletSecondDerivOp`, `dirichletSecondDerivOp_piSineL2`,
  `mem_domain_dirichletSecondDerivOp_iff`, `isClosed_dirichletSecondDerivOp`,
  `dense_domain_dirichletSecondDerivOp`: unbounded Dirichlet second-derivative operator
  $\mathcal{A} w = w''$.
- `exampleCosineCLM`, `exampleSineCLM`, `exists_hasCosineGrowthBound_exampleCosineCLM`,
  `isHilferSolutionOperator_exampleCosineCLM`, `isFractionalCosineFamily_exampleCosineCLM`,
  `fractionalCosineGenerator_exampleCosineCLM`, `associatedSineCLM_exampleCosineCLM`,
  `continuousOn_propagatorPCLM_exampleCosineCLM`: spectral Mittag-Leffler families and `(H1)`,
  `(H2)`.

## Source correspondence

`main.tex` (`arXiv:1907.11470`, Section 6, lines 826–845): Eqs. (6.1)–(6.3), Dirichlet operator
$\mathcal{A}$, spectral families $\{C_{\gamma, \delta}(t)\}$ and $\{S_{\gamma, \delta}(t)\}$, and
Hypotheses `(H1)` and `(H2)`.
-/

public section

namespace Papers.arxiv_1907_11470

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

local instance instIsFiniteMeasureRestrictIccPi : IsFiniteMeasure
    (volume.restrict (Icc (0 : ℝ) Real.pi)) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
private abbrev eigLam (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2

/-! ### Canonical Hilbert Space $L^2([0, \pi], \mathbb{R})$ and Orthonormal Sine Basis -/

/-- Canonical real Hilbert space $X = L^2([0, \pi], \mathbb{R})$. -/
abbrev DirichletIntervalL2 : Type := MeasureTheory.Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) Real.pi))
/-- Normalized Dirichlet sine mode $e_n(x) = \sqrt{2 / \pi} \sin((n + 1) x)$ on $\mathbb{R}$. -/
@[expose] noncomputable def piSineFun (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x)
lemma piSineFun_def (n : ℕ) (x : ℝ) :
    piSineFun n x = Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x) := rfl
@[simp, grind =] theorem piSineFun_zero_right (n : ℕ) : piSineFun n 0 = 0 := by simp [piSineFun_def]
@[simp, grind =] theorem piSineFun_pi (n : ℕ) : piSineFun n Real.pi = 0 := by
  rw [piSineFun_def, Real.sin_nat_mul_pi, mul_zero]
/-- Continuity of each normalized sine mode `piSineFun n`. -/
theorem continuous_piSineFun (n : ℕ) : Continuous (piSineFun n) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
/-- Every normalized sine mode belongs to $L^2([0, \pi], \mathbb{R})$. -/
theorem memLp_piSineFun (n : ℕ) : MemLp (piSineFun n) 2 (volume.restrict (Icc 0 Real.pi)) :=
  MemLp.of_bound (continuous_piSineFun n).aestronglyMeasurable (Real.sqrt (2 / Real.pi))
    (.of_forall fun x ↦ by
      rw [piSineFun_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _))
/-- Normalized Dirichlet sine mode $e_n$ viewed in `DirichletIntervalL2`. -/
@[expose] noncomputable def piSineL2 (n : ℕ) : DirichletIntervalL2 := (memLp_piSineFun n).toLp _
lemma piSineL2_def (n : ℕ) : piSineL2 n = (memLp_piSineFun n).toLp (piSineFun n) := rfl
/-- Almost-everywhere representative identity for `piSineL2 n` on $[0, \pi]$. -/
theorem coeFn_piSineL2 (n : ℕ) : (piSineL2 n : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 Real.pi)]
    piSineFun n := (memLp_piSineFun n).coeFn_toLp
private lemma inner_piSineL2_eq_integral (f : DirichletIntervalL2) (n : ℕ) :
    ⟪piSineL2 n, f⟫_ℝ = ∫ x in Icc 0 Real.pi, piSineFun n x * (f : ℝ → ℝ) x := by
  rw [L2.inner_def]; refine integral_congr_ae ((coeFn_piSineL2 n).mono fun x hx ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
private lemma integral_int_mul_cos (k : ℤ) :
    (∫ x in 0..Real.pi, Real.cos ((k : ℝ) * x)) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0; · subst hk; simp
  · simp [hk, Int.cast_ne_zero.mpr hk, Real.sin_int_mul_pi]
private lemma integral_sin_mul_sin (m n : ℕ) :
    (∫ x in 0..Real.pi, Real.sin (((m + 1 : ℕ) : ℝ) * x) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) =
      if m = n then Real.pi / 2 else 0 := by
  let a : ℤ := (m : ℤ) + 1; let b : ℤ := (n : ℤ) + 1
  have hi (k : ℤ) : IntervalIntegrable (fun x ↦ Real.cos ((k : ℝ) * x)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (g := fun x ↦ (2 : ℝ)⁻¹ * Real.cos (((a - b : ℤ) : ℝ) * x) -
      (2 : ℝ)⁻¹ * Real.cos (((a + b : ℤ) : ℝ) * x)) fun x _ ↦ by
        dsimp only; rw [show ((a - b : ℤ) : ℝ) * x = ((m + 1 : ℕ) : ℝ) * x - ((n + 1 : ℕ) : ℝ) * x
          by dsimp [a, b]; push_cast; ring, show ((a + b : ℤ) : ℝ) * x = ((m + 1 : ℕ) : ℝ) * x +
          ((n + 1 : ℕ) : ℝ) * x by dsimp [a, b]; push_cast; ring, Real.cos_sub, Real.cos_add]; ring,
    intervalIntegral.integral_sub ((hi _).const_mul _) ((hi _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_int_mul_cos,
    integral_int_mul_cos, ite_eq_right_iff.mpr fun h ↦ False.elim ((by omega : a + b ≠ 0) h)]
  by_cases hmn : m = n
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega : a - b = 0)),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hmn)]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((by omega : a - b ≠ 0) h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hmn h)]; ring
/-- Orthonormality of $\{e_n\}_{n \in \mathbb{N}}$ in $L^2([0, \pi], \mathbb{R})$. -/
theorem orthonormal_piSineL2 : Orthonormal ℝ piSineL2 := by
  classical
  rw [orthonormal_iff_ite]; intro m n
  rw [inner_piSineL2_eq_integral, integral_congr_ae ((coeFn_piSineL2 n).mono fun x hx ↦ by rw [hx]),
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hpull : (∫ x in 0..Real.pi, piSineFun m x * piSineFun n x) = (2 / Real.pi) *
      ∫ x in 0..Real.pi, Real.sin (((m + 1 : ℕ) : ℝ) * x) * Real.sin (((n + 1 : ℕ) : ℝ) * x) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [piSineFun_def, piSineFun_def, mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
  rw [hpull, integral_sin_mul_sin]; split_ifs <;> [field_simp [Real.pi_ne_zero]; ring]
/-- Completeness of the Fourier sine modes in $L^2([0, \pi], \mathbb{R})$. -/
theorem orthogonal_span_range_piSineL2 : (Submodule.span ℝ (Set.range piSineL2))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro g hg; let gf : ℝ → ℝ := g
  have hg_lp : MemLp gf 2 (volume.restrict (Ioc 0 Real.pi)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact Lp.memLp g
  have hzero_int (k : ℕ) (hk : 0 < k) :
      ∫ x in 0..Real.pi, gf x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (Real.pi - 0)) = 0 := by
    have h0 : ⟪piSineL2 (k - 1), g⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨k - 1, rfl⟩)
    rw [inner_piSineL2_eq_integral] at h0
    change (∫ x in Icc 0 Real.pi, piSineFun (k - 1) x * gf x) = 0 at h0
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le Real.pi_pos.le] at h0
    have hpull : (∫ x in 0..Real.pi, piSineFun (k - 1) x * gf x) = Real.sqrt (2 / Real.pi) *
        ∫ x in 0..Real.pi, gf x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (Real.pi - 0)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [piSineFun_def, Nat.sub_add_cancel hk, sub_zero, sub_zero,
        show (k : ℝ) * Real.pi * x / Real.pi = (k : ℝ) * x by field_simp [Real.pi_ne_zero]]; ring
    exact (mul_eq_zero.mp (hpull ▸ h0)).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
  have hae : gf =ᵐ[volume.restrict (Icc 0 Real.pi)] 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
      (hg_lp.integrable one_le_two) hzero_int
  exact Lp.ext_iff.mpr (hae.trans (Lp.coeFn_zero ℝ 2 _).symm)
/-- Complete orthonormal Hilbert basis of $L^2([0, \pi], \mathbb{R})$ formed by `piSineL2`. -/
@[expose] noncomputable def piSineBasis : HilbertBasis ℕ ℝ DirichletIntervalL2 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_piSineL2 orthogonal_span_range_piSineL2
lemma piSineBasis_def : piSineBasis =
    HilbertBasis.mkOfOrthogonalEqBot orthonormal_piSineL2 orthogonal_span_range_piSineL2 := rfl
@[simp, grind =] theorem coe_piSineBasis : (piSineBasis : ℕ → DirichletIntervalL2) = piSineL2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_piSineL2 orthogonal_span_range_piSineL2
@[simp, grind =] theorem piSineBasis_apply (n : ℕ) : piSineBasis n = piSineL2 n :=
  congrFun coe_piSineBasis n
/-- Coordinate evaluation of `piSineBasis.repr` via the $L^2$ inner product. -/
@[simp, grind =] theorem piSineBasis_repr_apply (f : DirichletIntervalL2) (n : ℕ) :
    piSineBasis.repr f n = ⟪piSineL2 n, f⟫_ℝ := by
  rw [piSineBasis.repr_apply_apply, piSineBasis_apply]
private lemma ext_inner_piSineL2 {u v : DirichletIntervalL2}
    (h : ∀ n : ℕ, ⟪piSineL2 n, u⟫_ℝ = ⟪piSineL2 n, v⟫_ℝ) : u = v :=
  piSineBasis.repr.injective <| lp.ext <| funext fun n ↦ by simp [h n]

/-! ### Unbounded Dirichlet Second-Derivative Operator $\mathcal{A} w = w''$ -/

/-- Absolutely continuous Dirichlet second-derivative relation $z = \mathcal{A} f$. -/
@[expose] def HasDirichletSecondDerivL2 (f z : DirichletIntervalL2) : Prop :=
  ∃ w w' : ℝ → ℝ, w 0 = 0 ∧ w Real.pi = 0 ∧
    (∀ x ∈ Icc (0 : ℝ) Real.pi, w x = ∫ s in (0 : ℝ)..x, w' s) ∧
    (∀ x ∈ Icc (0 : ℝ) Real.pi, w' x = w' 0 + ∫ τ in (0 : ℝ)..x, (z : ℝ → ℝ) τ) ∧
    (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)] w
lemma hasDirichletSecondDerivL2_def (f z : DirichletIntervalL2) :
    HasDirichletSecondDerivL2 f z = (∃ w w' : ℝ → ℝ, w 0 = 0 ∧ w Real.pi = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, w x = ∫ s in (0 : ℝ)..x, w' s) ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, w' x = w' 0 + ∫ τ in (0 : ℝ)..x, (z : ℝ → ℝ) τ) ∧
      (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)] w) := rfl
@[simp, grind =] theorem hasDirichletSecondDerivL2_iff {f z : DirichletIntervalL2} :
    HasDirichletSecondDerivL2 f z ↔ ∃ w w' : ℝ → ℝ, w 0 = 0 ∧ w Real.pi = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, w x = ∫ s in (0 : ℝ)..x, w' s) ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, w' x = w' 0 + ∫ τ in (0 : ℝ)..x, (z : ℝ → ℝ) τ) ∧
      (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)] w := Iff.rfl
private lemma integrableOn_Icc_of_L2 (z : DirichletIntervalL2) :
    IntegrableOn (z : ℝ → ℝ) (Icc 0 Real.pi) := (Lp.memLp z).integrable one_le_two
private lemma continuousOn_prim {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 Real.pi)) :
    ContinuousOn (fun x ↦ ∫ τ in 0..x, g τ) (Icc 0 Real.pi) := by
  simpa [uIcc_of_le Real.pi_pos.le] using intervalIntegral.continuousOn_primitive_interval
    (a := (0 : ℝ)) (b := Real.pi) (by simpa [uIcc_of_le Real.pi_pos.le] using hg)
private lemma intervalIntegral_congr_Icc {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Icc 0 Real.pi)] g) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    (∫ τ in 0..x, f τ) = ∫ τ in 0..x, g τ := intervalIntegral.integral_congr_ae <| by
  rw [uIoc_of_le hx.1, ← ae_restrict_iff' measurableSet_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)) h
private lemma integral_triangle_swap {a : ℝ} {φ ψ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioo 0 a))
    (hψ : IntegrableOn ψ (Ioo 0 a)) : (∫ x in Ioo 0 a, φ x * (∫ s in Ioo 0 x, ψ s)) =
      ∫ s in Ioo 0 a, ψ s * (∫ x in Ioo s a, φ x) := by
  let μ := volume.restrict (Ioo 0 a)
  let K : ℝ → ℝ → ℝ := fun x s ↦ {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ φ p.1 * ψ p.2) (x, s)
  have hK : Integrable (uncurry K) (μ.prod μ) :=
    (hφ.mul_prod hψ).indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hL : (∫ x, (∫ s, K x s ∂μ) ∂μ) = ∫ x in Ioo 0 a, φ x * (∫ s in Ioo 0 x, ψ s) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [show (fun s ↦ K x s) = (Iio x).indicator (fun s ↦ φ x * ψ s) from funext fun s ↦ by
          dsimp [K]; by_cases hs : s < x <;> simp [hs], setIntegral_indicator measurableSet_Iio,
        show Ioo 0 a ∩ Iio x = Ioo 0 x from Set.ext fun s ↦
          ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩⟩, integral_const_mul]
  have hR : (∫ s, (∫ x, K x s ∂μ) ∂μ) = ∫ s in Ioo 0 a, ψ s * (∫ x in Ioo s a, φ x) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [show (fun x ↦ K x s) = (Ioi s).indicator (fun x ↦ φ x * ψ s) from funext fun x ↦ by
          dsimp [K]; by_cases hx : s < x <;> simp [hx], setIntegral_indicator measurableSet_Ioi,
        show Ioo 0 a ∩ Ioi s = Ioo s a from Set.ext fun x ↦
          ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩, integral_mul_const,
        mul_comm]
  exact hL.symm.trans ((integral_integral_swap hK).trans hR)
private lemma inner_piSineL2_eq_Ioo {f : DirichletIntervalL2} {g : ℝ → ℝ}
    (h : (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 Real.pi)] g) (n : ℕ) : ⟪piSineL2 n, f⟫_ℝ =
      Real.sqrt (2 / Real.pi) * ∫ x in Ioo 0 Real.pi, Real.sin (((n + 1 : ℕ) : ℝ) * x) * g x := by
  rw [inner_piSineL2_eq_integral, integral_congr_ae (h.mono fun x hx ↦ by rw [hx]),
    ← Measure.restrict_congr_set Ioo_ae_eq_Icc, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [piSineFun_def, mul_assoc]
/-- Integration by parts of `HasDirichletSecondDerivL2` against each Dirichlet sine mode. -/
theorem inner_piSineL2_of_hasDirichletSecondDerivL2 {f z : DirichletIntervalL2}
    (h : HasDirichletSecondDerivL2 f z) (n : ℕ) :
    ⟪piSineL2 n, z⟫_ℝ = -(((n + 1 : ℕ) : ℝ) ^ 2) * ⟪piSineL2 n, f⟫_ℝ := by
  rcases h with ⟨w, w', _, hw_pi, hw, hw', hfw⟩
  let k : ℝ := ((n + 1 : ℕ) : ℝ); let zf : ℝ → ℝ := z; have hk : 0 < k := by positivity
  have hz_icc : IntegrableOn zf (Icc 0 Real.pi) := integrableOn_Icc_of_L2 z
  have hw'_cont : ContinuousOn w' (Icc 0 Real.pi) :=
    (continuousOn_const.add (continuousOn_prim hz_icc)).congr fun x hx ↦ hw' x hx
  have hw'_ioo : IntegrableOn w' (Ioo 0 Real.pi) :=
    hw'_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsin_c : Continuous fun x ↦ Real.sin (k * x) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcos_c : Continuous fun x ↦ Real.cos (k * x) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcos_ioo : IntegrableOn (fun x ↦ Real.cos (k * x)) (Ioo 0 Real.pi) :=
    hcos_c.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hcw' : IntegrableOn (fun s ↦ Real.cos (k * s) * w' s) (Ioo 0 Real.pi) :=
    (hcos_c.continuousOn.mul hw'_cont :
      ContinuousOn (fun s ↦ Real.cos (k * s) * w' s) (Icc 0 Real.pi)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
  have hw'_total : (∫ s in Ioo 0 Real.pi, w' s) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← hw Real.pi ⟨Real.pi_pos.le, le_rfl⟩, hw_pi]
  have hstep1 : (∫ x in Ioo 0 Real.pi, Real.sin (k * x) * w x) =
      k⁻¹ * ∫ s in Ioo 0 Real.pi, Real.cos (k * s) * w' s := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [hw x (Ioo_subset_Icc_self hx), intervalIntegral.integral_of_le hx.1.le,
          integral_Ioc_eq_integral_Ioo],
      integral_triangle_swap (hsin_c.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        hw'_ioo,
      setIntegral_congr_fun (g := fun s ↦ k⁻¹ * (Real.cos (k * s) * w' s) -
          (Real.cos (k * Real.pi) / k) * w' s) measurableSet_Ioo fun s hs ↦ by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
          intervalIntegral.integral_comp_mul_left (f := Real.sin) hk.ne', integral_sin, smul_eq_mul]
        field_simp [hk.ne'],
      integral_sub (hcw'.const_mul _) (hw'_ioo.const_mul _), integral_const_mul, integral_const_mul,
      hw'_total, mul_zero, sub_zero]
  have hcos_antideriv (a b : ℝ) :
      (∫ s in a..b, Real.cos (k * s)) = Real.sin (k * b) / k - Real.sin (k * a) / k := by
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hk.ne', integral_cos, smul_eq_mul]
    ring
  have hstep2 : (∫ s in Ioo 0 Real.pi, Real.cos (k * s) * w' s) =
      -k⁻¹ * ∫ τ in Ioo 0 Real.pi, Real.sin (k * τ) * zf τ := by
    have hcos_total : (∫ s in Ioo 0 Real.pi, Real.cos (k * s) * w' 0) = 0 := by
      rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le Real.pi_pos.le, hcos_antideriv,
        show Real.sin (k * Real.pi) = 0 from Real.sin_nat_mul_pi (n + 1)]; simp
    have hint_rem : IntegrableOn (fun s ↦ Real.cos (k * s) * (∫ τ in Ioo 0 s, zf τ))
        (Ioo 0 Real.pi) := ((hcos_c.continuousOn.mul (continuousOn_prim hz_icc) : ContinuousOn _
      (Icc 0 Real.pi)).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun s hs ↦ by
        dsimp only [Pi.mul_apply]; rw [intervalIntegral.integral_of_le hs.1.le,
          integral_Ioc_eq_integral_Ioo]) measurableSet_Ioo
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [hw' s (Ioo_subset_Icc_self hs), intervalIntegral.integral_of_le hs.1.le,
          integral_Ioc_eq_integral_Ioo, mul_add],
      integral_add (hcos_ioo.mul_const _) hint_rem, hcos_total, zero_add,
      integral_triangle_swap hcos_ioo (hz_icc.mono_set Ioo_subset_Icc_self), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.2.le, hcos_antideriv,
      show Real.sin (k * Real.pi) = 0 from Real.sin_nat_mul_pi (n + 1)]; ring
  rw [inner_piSineL2_eq_Ioo hfw n, inner_piSineL2_eq_Ioo (EventuallyEq.rfl : zf =ᵐ[_] zf) n,
    hstep1, hstep2]; dsimp [k] at hk ⊢; field_simp [hk.ne']
/-- Uniqueness of the Dirichlet second derivative in $L^2([0, \pi], \mathbb{R})$. -/
theorem HasDirichletSecondDerivL2.unique {f z₁ z₂ : DirichletIntervalL2}
    (h₁ : HasDirichletSecondDerivL2 f z₁) (h₂ : HasDirichletSecondDerivL2 f z₂) : z₁ = z₂ :=
  ext_inner_piSineL2 fun n ↦ (inner_piSineL2_of_hasDirichletSecondDerivL2 h₁ n).trans
    (inner_piSineL2_of_hasDirichletSecondDerivL2 h₂ n).symm
private lemma hasDirichletSecondDerivL2_zero : HasDirichletSecondDerivL2 0 0 :=
  ⟨0, 0, rfl, rfl, fun _ _ ↦ by simp, fun x hx ↦ by
    rw [Pi.zero_apply, Pi.zero_apply, zero_add, eq_comm,
      intervalIntegral_congr_Icc (Lp.coeFn_zero ℝ 2 _) hx]; simp, Lp.coeFn_zero ℝ 2 _⟩
private lemma hasDirichletSecondDerivL2_add {f₁ z₁ f₂ z₂ : DirichletIntervalL2}
    (h₁ : HasDirichletSecondDerivL2 f₁ z₁) (h₂ : HasDirichletSecondDerivL2 f₂ z₂) :
    HasDirichletSecondDerivL2 (f₁ + f₂) (z₁ + z₂) := by
  rcases h₁ with ⟨w₁, w₁', hw₁0, hw₁pi, hw₁, hw₁', hfw₁⟩
  rcases h₂ with ⟨w₂, w₂', hw₂0, hw₂pi, hw₂, hw₂', hfw₂⟩
  have hz₁ := integrableOn_Icc_of_L2 z₁; have hz₂ := integrableOn_Icc_of_L2 z₂
  have hw₁'_c : ContinuousOn w₁' (Icc 0 Real.pi) :=
    (continuousOn_const.add (continuousOn_prim hz₁)).congr fun x hx ↦ hw₁' x hx
  have hw₂'_c : ContinuousOn w₂' (Icc 0 Real.pi) :=
    (continuousOn_const.add (continuousOn_prim hz₂)).congr fun x hx ↦ hw₂' x hx
  refine ⟨w₁ + w₂, w₁' + w₂', by simp [hw₁0, hw₂0], by simp [hw₁pi, hw₂pi], fun x hx ↦ ?_,
    fun x hx ↦ ?_, (Lp.coeFn_add f₁ f₂).trans (hfw₁.add hfw₂)⟩
  · simp only [Pi.add_apply, hw₁ x hx, hw₂ x hx]; exact (intervalIntegral.integral_add
      ((hw₁'_c.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      ((hw₂'_c.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)).symm
  · have hsub : Ioc 0 x ⊆ Icc 0 Real.pi := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)
    simp only [Pi.add_apply, hw₁' x hx, hw₂' x hx, intervalIntegral_congr_Icc
      (Lp.coeFn_add z₁ z₂) hx, intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr (hz₁.mono_set hsub))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr (hz₂.mono_set hsub))]; ring
private lemma hasDirichletSecondDerivL2_smul {f z : DirichletIntervalL2} (c : ℝ)
    (h : HasDirichletSecondDerivL2 f z) : HasDirichletSecondDerivL2 (c • f) (c • z) := by
  rcases h with ⟨w, w', hw0, hwpi, hw, hw', hfw⟩
  refine ⟨c • w, c • w', by simp [hw0], by simp [hwpi],
    fun x hx ↦ by simp [Pi.smul_apply, hw x hx, intervalIntegral.integral_const_mul],
    fun x hx ↦ ?_, (Lp.coeFn_smul c f).trans (hfw.const_smul c)⟩
  simp only [Pi.smul_apply, smul_eq_mul, hw' x hx,
    intervalIntegral_congr_Icc (Lp.coeFn_smul c z) hx, intervalIntegral.integral_const_mul]; ring
/-- Unbounded Dirichlet second-derivative operator $\mathcal{A} w = w''$ on $L^2([0, \pi])$. -/
noncomputable def dirichletSecondDerivOp : DirichletIntervalL2 →ₗ.[ℝ] DirichletIntervalL2 where
  domain := { carrier := {f : DirichletIntervalL2 | ∃ z, HasDirichletSecondDerivL2 f z}
              zero_mem' := ⟨0, hasDirichletSecondDerivL2_zero⟩
              add_mem' := fun ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ ↦ ⟨z₁ + z₂, hasDirichletSecondDerivL2_add h₁ h₂⟩
              smul_mem' := fun c _ ⟨z, h⟩ ↦ ⟨c • z, hasDirichletSecondDerivL2_smul c h⟩ }
  toFun := { toFun := fun f ↦ f.2.choose
             map_add' := fun f₁ f₂ ↦ ((hasDirichletSecondDerivL2_add f₁.2.choose_spec
               f₂.2.choose_spec).unique (f₁ + f₂).2.choose_spec).symm
             map_smul' := fun c f ↦ ((hasDirichletSecondDerivL2_smul c f.2.choose_spec).unique
               (c • f).2.choose_spec).symm }
/-- Evaluation characterization of `dirichletSecondDerivOp` via `HasDirichletSecondDerivL2`. -/
theorem dirichletSecondDerivOp_apply_iff {f : dirichletSecondDerivOp.domain}
    {z : DirichletIntervalL2} :
    dirichletSecondDerivOp f = z ↔ HasDirichletSecondDerivL2 (f : DirichletIntervalL2) z :=
  ⟨fun h ↦ h ▸ f.2.choose_spec, fun h ↦ f.2.choose_spec.unique h⟩
/-- Sine-basis coordinate formula for `dirichletSecondDerivOp`. -/
theorem piSineBasis_repr_dirichletSecondDerivOp {f : DirichletIntervalL2}
    (hf : f ∈ dirichletSecondDerivOp.domain) (n : ℕ) :
    piSineBasis.repr (dirichletSecondDerivOp ⟨f, hf⟩) n =
      -(((n + 1 : ℕ) : ℝ) ^ 2) * piSineBasis.repr f n := by
  rw [piSineBasis_repr_apply, piSineBasis_repr_apply]
  exact inner_piSineL2_of_hasDirichletSecondDerivL2
    (⟨f, hf⟩ : dirichletSecondDerivOp.domain).2.choose_spec n
private lemma hasDirichletSecondDerivL2_piSineL2 (n : ℕ) :
    HasDirichletSecondDerivL2 (piSineL2 n) (-eigLam n • piSineL2 n) := by
  let k : ℝ := ((n + 1 : ℕ) : ℝ); let c : ℝ := Real.sqrt (2 / Real.pi)
  let w' : ℝ → ℝ := fun x ↦ c * k * Real.cos (k * x)
  refine ⟨piSineFun n, w', piSineFun_zero_right n, piSineFun_pi n, fun x _ ↦ ?_, fun x hx ↦ ?_,
    coeFn_piSineL2 n⟩
  · have hd : ∀ s ∈ uIcc 0 x, HasDerivAt (piSineFun n) (w' s) s := fun s _ ↦
      (((hasDerivAt_id s).const_mul k).sin.const_mul c).congr_deriv (by dsimp [w', id]; ring)
    have hint : IntervalIntegrable w' volume 0 x := (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, piSineFun_zero_right, sub_zero]
  · have hae : ((-eigLam n • piSineL2 n : DirichletIntervalL2) : ℝ → ℝ) =ᵐ[volume.restrict
        (Icc 0 Real.pi)] fun τ ↦ -(c * k ^ 2 * Real.sin (k * τ)) := by
      filter_upwards [Lp.coeFn_smul (-eigLam n) (piSineL2 n), coeFn_piSineL2 n] with τ h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, piSineFun_def]; dsimp [c, k, eigLam]; ring
    have hd : ∀ τ ∈ uIcc 0 x, HasDerivAt w' (-(c * k ^ 2 * Real.sin (k * τ))) τ := fun τ _ ↦
      (((hasDerivAt_id τ).const_mul k).cos.const_mul (c * k)).congr_deriv (by dsimp [w', id]; ring)
    have hint : IntervalIntegrable (fun τ ↦ -(c * k ^ 2 * Real.sin (k * τ))) volume 0 x :=
      ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).neg).intervalIntegrable _ _
    rw [intervalIntegral_congr_Icc hae hx,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring
/-- Every normalized sine mode $e_n$ belongs to $D(\mathcal{A})$. -/
theorem piSineL2_mem_dirichletSecondDerivOp (n : ℕ) : piSineL2 n ∈ dirichletSecondDerivOp.domain :=
  ⟨_, hasDirichletSecondDerivL2_piSineL2 n⟩
/-- Eigenfunction identity $\mathcal{A} e_n = -(n + 1)^2 e_n$ for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem dirichletSecondDerivOp_piSineL2 (n : ℕ) :
    dirichletSecondDerivOp ⟨piSineL2 n, piSineL2_mem_dirichletSecondDerivOp n⟩ =
      -(((n + 1 : ℕ) : ℝ) ^ 2) • piSineL2 n :=
  dirichletSecondDerivOp_apply_iff.mpr (hasDirichletSecondDerivL2_piSineL2 n)
/-- Spectral characterization of $D(\mathcal{A})$ via square-summability of $(n + 1)^2 f_n$. -/
theorem mem_domain_dirichletSecondDerivOp_iff {f : DirichletIntervalL2} :
    f ∈ dirichletSecondDerivOp.domain ↔
      Summable (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ 2) * piSineBasis.repr f n) ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  refine ⟨fun hf ↦ ((lp.memℓp (piSineBasis.repr (dirichletSecondDerivOp ⟨f, hf⟩))).summable
    hp).congr fun n ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, piSineBasis_repr_dirichletSecondDerivOp hf n,
        Real.norm_eq_abs, sq_abs]; ring, fun hs ↦ ?_⟩
  let a : ℕ → ℝ := fun n ↦ -eigLam n * piSineBasis.repr f n
  have hmem : Memℓp a 2 := (memℓp_gen_iff hp).mpr <| hs.congr fun n ↦ by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]; dsimp [a]; ring
  let z : DirichletIntervalL2 := piSineBasis.repr.symm ⟨a, hmem⟩
  let w₀' : ℝ → ℝ := fun x ↦ ∫ τ in 0..x, (z : ℝ → ℝ) τ
  have hw₀'_c : ContinuousOn w₀' (Icc 0 Real.pi) := continuousOn_prim (integrableOn_Icc_of_L2 z)
  let c₀ : ℝ := -(Real.pi)⁻¹ * ∫ s in 0..Real.pi, w₀' s
  let w' : ℝ → ℝ := fun x ↦ c₀ + w₀' x; let w : ℝ → ℝ := fun x ↦ ∫ s in 0..x, w' s
  have hw_c : ContinuousOn w (Icc 0 Real.pi) :=
    continuousOn_prim (continuousOn_const.add hw₀'_c).integrableOn_Icc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_c
  have hw_lp : MemLp w 2 (volume.restrict (Icc 0 Real.pi)) :=
    MemLp.of_bound (hw_c.aestronglyMeasurable measurableSet_Icc) B <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hB x hx
  have hw_pi : w Real.pi = 0 := by
    dsimp [w, w']; rw [intervalIntegral.integral_add intervalIntegrable_const
      (hw₀'_c.intervalIntegrable_of_Icc Real.pi_pos.le), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]; dsimp [c₀]; field_simp [Real.pi_ne_zero]; ring
  have hw_deriv : HasDirichletSecondDerivL2 (hw_lp.toLp w) z :=
    ⟨w, w', by simp [w], hw_pi, fun _ _ ↦ rfl, fun x _ ↦ by simp [w', w₀'], hw_lp.coeFn_toLp⟩
  have htoLp_eq : hw_lp.toLp w = f := ext_inner_piSineL2 fun n ↦ by
    have h1 := inner_piSineL2_of_hasDirichletSecondDerivL2 hw_deriv n
    rw [← piSineBasis_repr_apply z n, (by simp [z] : piSineBasis.repr z n = a n)] at h1
    dsimp [a, eigLam] at h1; rw [piSineBasis_repr_apply] at h1
    exact mul_left_cancel₀ (neg_ne_zero.mpr (by positivity)) h1.symm
  exact ⟨z, htoLp_eq ▸ hw_deriv⟩
/-- The unbounded Dirichlet second-derivative operator $\mathcal{A}$ is closed. -/
theorem isClosed_dirichletSecondDerivOp : dirichletSecondDerivOp.IsClosed := by
  change IsClosed (dirichletSecondDerivOp.graph : Set (DirichletIntervalL2 × DirichletIntervalL2))
  rw [← isSeqClosed_iff_isClosed]; intro u p hu_mem hu_lim
  have hcoord (n : ℕ) : piSineBasis.repr p.2 n = -eigLam n * piSineBasis.repr p.1 n := by
    have hc : Continuous fun g : DirichletIntervalL2 ↦ piSineBasis.repr g n := by
      simp_rw [piSineBasis_repr_apply]; exact (innerSL ℝ (piSineL2 n)).continuous
    refine tendsto_nhds_unique ((hc.tendsto _).comp (continuous_snd.continuousAt.tendsto.comp
      hu_lim)) (((((hc.tendsto _).comp (continuous_fst.continuousAt.tendsto.comp hu_lim)).const_mul
        _)).congr fun k ↦ ?_)
    obtain ⟨y, hy1, hy2⟩ := (dirichletSecondDerivOp.mem_graph_iff).mp (hu_mem k)
    dsimp only [Function.comp_apply]
    rw [← hy1, ← hy2, piSineBasis_repr_dirichletSecondDerivOp y.2 n]
  have hp_mem : p.1 ∈ dirichletSecondDerivOp.domain := mem_domain_dirichletSecondDerivOp_iff.mpr <|
    ((lp.memℓp (piSineBasis.repr p.2)).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
      fun n ↦ by rw [ENNReal.toReal_ofNat, Real.rpow_two, hcoord n, Real.norm_eq_abs, sq_abs]; ring
  refine (dirichletSecondDerivOp.mem_graph_iff).mpr ⟨⟨p.1, hp_mem⟩, rfl,
    ext_inner_piSineL2 fun n ↦ ?_⟩
  rw [← piSineBasis_repr_apply, ← piSineBasis_repr_apply, hcoord n,
    piSineBasis_repr_dirichletSecondDerivOp hp_mem n]
/-- The domain $D(\mathcal{A})$ is dense in $L^2([0, \pi], \mathbb{R})$. -/
theorem dense_domain_dirichletSecondDerivOp :
    Dense (dirichletSecondDerivOp.domain : Set DirichletIntervalL2) := by
  have hle : Submodule.span ℝ (Set.range piSineBasis) ≤ dirichletSecondDerivOp.domain := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; rw [piSineBasis_apply]
    exact piSineL2_mem_dirichletSecondDerivOp n
  intro f; refine closure_mono (SetLike.coe_subset_coe.mpr hle) ?_
  change f ∈ (Submodule.span ℝ (Set.range piSineBasis)).topologicalClosure
  rw [piSineBasis.dense_span]; exact Submodule.mem_top

/-! ### Spectral Mittag-Leffler Cosine, Sine, and Propagator Operator Families -/

private lemma memℓp_two_mul_of_le {m : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hm : ∀ n, |m n| ≤ B)
    (u : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (fun n : ℕ ↦ m n * u n) 2 :=
  (lp.memℓp (B • u)).mono' fun n ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_of_nonneg hB]; exact mul_le_mul_of_nonneg_right (hm n) (abs_nonneg _)
private lemma norm_lp_two_mul_le {m : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hm : ∀ n, |m n| ≤ B)
    (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖(⟨fun n ↦ m n * u n, memℓp_two_mul_of_le hB hm u⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ B * ‖u‖ := by
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ m n * u n, memℓp_two_mul_of_le hB hm u⟩
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hv_sq : ‖v‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖B • u‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp v, lp.norm_rpow_eq_tsum hp (B • u)]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ((lp.memℓp v).summable hp)
      ((lp.memℓp (B • u)).summable hp)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two, sq_le_sq, abs_norm, abs_norm,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_of_nonneg hB]; exact mul_le_mul_of_nonneg_right (hm n) (abs_nonneg _)
  rwa [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two, norm_smul, Real.norm_of_nonneg hB,
    sq_le_sq, abs_of_nonneg (norm_nonneg v), abs_of_nonneg (mul_nonneg hB (norm_nonneg u))] at hv_sq
private noncomputable def diagLpCLM (m : ℕ → ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := by
  classical
  exact if h : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |m n| ≤ B then LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ m n * u n, memℓp_two_mul_of_le h.choose_spec.1 h.choose_spec.2 u⟩
      map_add' := fun u₁ u₂ ↦ by ext n; exact mul_add (m n) (u₁ n) (u₂ n)
      map_smul' := fun c u ↦ by ext n; dsimp; ring }
    h.choose (norm_lp_two_mul_le h.choose_spec.1 h.choose_spec.2) else 0
private noncomputable def diagBasisCLM (m : ℕ → ℝ) :
    DirichletIntervalL2 →L[ℝ] DirichletIntervalL2 :=
  piSineBasis.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L diagLpCLM m ∘L
    piSineBasis.repr.toLinearIsometry.toContinuousLinearMap
private lemma piSineBasis_repr_diagBasisCLM {m : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n, |m n| ≤ B) (g : DirichletIntervalL2) (n : ℕ) :
    piSineBasis.repr (diagBasisCLM m g) n = m n * piSineBasis.repr g n := by
  have hex : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ k : ℕ, |m k| ≤ B' := ⟨B, hB, hm⟩; classical
  simp only [diagBasisCLM, diagLpCLM, dite_eq_left_of_eq_true (eq_true hex),
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
private lemma norm_diagBasisCLM_le {m : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hm : ∀ n, |m n| ≤ B) :
    ‖diagBasisCLM m‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB fun g ↦ by
    have heq : piSineBasis.repr (diagBasisCLM m g) =
        ⟨fun n ↦ m n * piSineBasis.repr g n, memℓp_two_mul_of_le hB hm (piSineBasis.repr g)⟩ :=
      lp.ext <| funext fun n ↦ piSineBasis_repr_diagBasisCLM hB hm g n
    rw [← piSineBasis.repr.norm_map (diagBasisCLM m g), heq]
    exact (norm_lp_two_mul_le hB hm (piSineBasis.repr g)).trans_eq
      (congrArg (B * ·) (piSineBasis.repr.norm_map g))
private lemma diagBasisCLM_sub {m₁ m₂ : ℕ → ℝ} {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hm₁ : ∀ n, |m₁ n| ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hm₂ : ∀ n, |m₂ n| ≤ B₂) :
    diagBasisCLM m₁ - diagBasisCLM m₂ = diagBasisCLM (fun n ↦ m₁ n - m₂ n) := by
  have hdiff (n : ℕ) : |m₁ n - m₂ n| ≤ B₁ + B₂ := (abs_sub _ _).trans (add_le_add (hm₁ n) (hm₂ n))
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_piSineL2 fun n ↦ ?_
  rw [sub_apply, inner_sub_right, ← piSineBasis_repr_apply, ← piSineBasis_repr_apply,
    ← piSineBasis_repr_apply, piSineBasis_repr_diagBasisCLM hB₁ hm₁,
    piSineBasis_repr_diagBasisCLM hB₂ hm₂,
    piSineBasis_repr_diagBasisCLM (add_nonneg hB₁ hB₂) hdiff, sub_mul]
private lemma diagBasisCLM_one :
    diagBasisCLM (fun _ ↦ (1 : ℝ)) = ContinuousLinearMap.id ℝ DirichletIntervalL2 :=
  ContinuousLinearMap.ext fun g ↦ ext_inner_piSineL2 fun n ↦ by
    rw [← piSineBasis_repr_apply, piSineBasis_repr_diagBasisCLM zero_le_one (fun _ ↦ by norm_num),
      one_mul, ContinuousLinearMap.id_apply, piSineBasis_repr_apply]
private lemma diagBasisCLM_piSineL2 {m : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hm : ∀ n, |m n| ≤ B)
    (n : ℕ) : diagBasisCLM m (piSineL2 n) = m n • piSineL2 n :=
  ext_inner_piSineL2 fun k ↦ by
    rw [← piSineBasis_repr_apply, piSineBasis_repr_diagBasisCLM hB hm, real_inner_smul_right,
      piSineBasis_repr_apply]; by_cases hkn : k = n; · subst hkn; ring
    · rw [orthonormal_piSineL2.2 hkn, mul_zero, mul_zero]
private lemma tendsto_diagBasisCLM_apply {F : ℝ → ℕ → ℝ} {m₀ : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    {l : Filter ℝ} (hF_bd : ∀ᶠ t in l, ∀ n, |F t n| ≤ B) (hm₀_bd : ∀ n, |m₀ n| ≤ B)
    (hpt : ∀ n, Tendsto (fun t ↦ F t n) l (𝓝 (m₀ n))) (g : DirichletIntervalL2) :
    Tendsto (fun t ↦ diagBasisCLM (F t) g) l (𝓝 (diagBasisCLM m₀ g)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hfin_lim (M : ℕ) : Tendsto (fun t ↦ ∑ n ∈ Finset.range M,
      (F t n * piSineBasis.repr g n) • piSineL2 n) l
      (𝓝 (∑ n ∈ Finset.range M, (m₀ n * piSineBasis.repr g n) • piSineL2 n)) := by
    induction M with
    | zero => simp [tendsto_const_nhds]
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (((hpt k).mul_const _).smul tendsto_const_nhds)
  have hsum_g : HasSum (fun n : ℕ ↦ piSineBasis.repr g n • piSineL2 n) g :=
    (piSineBasis.hasSum_repr g).congr_fun fun n ↦ by rw [piSineBasis_apply]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_g.tendsto_sum_nat (ε / (4 * B)) (by positivity)
  let S : DirichletIntervalL2 := ∑ n ∈ Finset.range N, piSineBasis.repr g n • piSineL2 n
  have hS_dist : ‖S - g‖ < ε / (4 * B) := by simpa [S, dist_eq_norm] using hN N le_rfl
  have hmap_S {m : ℕ → ℝ} (hm : ∀ n, |m n| ≤ B) :
      diagBasisCLM m S = ∑ n ∈ Finset.range N, (m n * piSineBasis.repr g n) • piSineL2 n := by
    simp only [S, map_sum, map_smul, diagBasisCLM_piSineL2 hB.le hm, smul_smul, mul_comm]
  filter_upwards [hF_bd, (Metric.tendsto_nhds.mp (hfin_lim N)) (ε / 2) (half_pos hε)] with t ht hf
  rw [dist_eq_norm] at hf ⊢; rw [← hmap_S ht, ← hmap_S hm₀_bd] at hf
  have h1 : ‖diagBasisCLM (F t) (g - S)‖ ≤ B * ‖S - g‖ := by
    rw [← norm_sub_rev g S]; exact ((diagBasisCLM (F t)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_diagBasisCLM_le hB.le ht) (norm_nonneg _))
  have h2 : ‖diagBasisCLM m₀ (S - g)‖ ≤ B * ‖S - g‖ := ((diagBasisCLM m₀).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_diagBasisCLM_le hB.le hm₀_bd) (norm_nonneg _))
  have hBS : B * ‖S - g‖ < ε / 4 := by
    simpa [← mul_div_assoc, mul_comm B ε, mul_div_mul_right ε 4 hB.ne'] using
      mul_lt_mul_of_pos_left hS_dist hB
  have hdecomp : diagBasisCLM (F t) g - diagBasisCLM m₀ g = diagBasisCLM (F t) (g - S) +
      (diagBasisCLM (F t) S - diagBasisCLM m₀ S) + diagBasisCLM m₀ (S - g) := by
    simp only [map_sub]; abel
  rw [hdecomp]; linarith [norm_add_le (diagBasisCLM (F t) (g - S) +
    (diagBasisCLM (F t) S - diagBasisCLM m₀ S)) (diagBasisCLM m₀ (S - g)),
    norm_add_le (diagBasisCLM (F t) (g - S)) (diagBasisCLM (F t) S - diagBasisCLM m₀ S)]
/-- Spectral Mittag-Leffler fractional cosine operator family $\{C_{\gamma, \delta}(t)\}$. -/
noncomputable def exampleCosineCLM (γ δ t : ℝ) : DirichletIntervalL2 →L[ℝ] DirichletIntervalL2 :=
  if 0 < t then diagBasisCLM fun n : ℕ ↦ t ^ (γ + δ * (2 - γ) - 2) *
    Real.mittagLeffler γ (γ + δ * (2 - γ) - 1) (-eigLam n * t ^ γ) else 0
private lemma exampleCosineCLM_of_pos {γ δ t : ℝ} (ht : 0 < t) : exampleCosineCLM γ δ t =
    diagBasisCLM fun n : ℕ ↦ t ^ (γ + δ * (2 - γ) - 2) *
      Real.mittagLeffler γ (γ + δ * (2 - γ) - 1) (-eigLam n * t ^ γ) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)
@[simp, grind =] theorem exampleCosineCLM_of_nonpos (γ δ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    exampleCosineCLM γ δ t = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (ht.not_gt h)
@[grind =] theorem exampleCosineCLM_zero (γ δ : ℝ) : exampleCosineCLM γ δ 0 = 0 := by simp
/-- Spectral Mittag-Leffler fractional sine operator family $\{S_{\gamma, \delta}(t)\}$. -/
noncomputable def exampleSineCLM (γ δ t : ℝ) : DirichletIntervalL2 →L[ℝ] DirichletIntervalL2 :=
  if 0 < t then diagBasisCLM fun n : ℕ ↦ t ^ (γ + δ * (2 - γ) - 1) *
    Real.mittagLeffler γ (γ + δ * (2 - γ)) (-eigLam n * t ^ γ) else 0
private lemma exampleSineCLM_of_pos {γ δ t : ℝ} (ht : 0 < t) : exampleSineCLM γ δ t =
    diagBasisCLM fun n : ℕ ↦ t ^ (γ + δ * (2 - γ) - 1) *
      Real.mittagLeffler γ (γ + δ * (2 - γ)) (-eigLam n * t ^ γ) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)
@[simp, grind =] theorem exampleSineCLM_of_nonpos (γ δ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    exampleSineCLM γ δ t = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (ht.not_gt h)
@[grind =] theorem exampleSineCLM_zero (γ δ : ℝ) : exampleSineCLM γ δ 0 = 0 := by simp
private lemma abs_ml_mode_le {γ : ℝ} (β : ℝ) {C t : ℝ}
    (hC_bd : ∀ ξ : ℝ, 0 ≤ ξ → |Real.mittagLeffler γ β (-ξ)| ≤ C / (1 + ξ)) (hC_pos : 0 < C)
    (ht : 0 < t) (p : ℝ) (n : ℕ) :
    |t ^ p * Real.mittagLeffler γ β (-eigLam n * t ^ γ)| ≤ C * t ^ p := by
  let ξ : ℝ := eigLam n * t ^ γ
  have hξ : 0 ≤ ξ := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le p),
    show -eigLam n * t ^ γ = -ξ by dsimp [ξ]; ring, mul_comm C]
  exact mul_le_mul_of_nonneg_left ((hC_bd ξ hξ).trans (div_le_self hC_pos.le (by linarith)))
    (Real.rpow_nonneg ht.le p)
private lemma continuousAt_ml_mode {γ : ℝ} (hγ : 0 < γ) (β p : ℝ) (n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun t : ℝ ↦ t ^ p * Real.mittagLeffler γ β (-eigLam n * t ^ γ)) t₀ :=
  (continuousAt_id.rpow_const (Or.inl ht₀.ne')).mul
    (((Real.contDiff_mittagLeffler hγ β).continuous.comp ((continuous_const (y := -eigLam n)).mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hγ.le))).continuousAt)
private lemma piSineBasis_repr_diagML {γ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (β p : ℝ) {t : ℝ}
    (ht : 0 < t) (g : DirichletIntervalL2) (n : ℕ) :
    piSineBasis.repr (diagBasisCLM (fun k ↦ t ^ p * Real.mittagLeffler γ β (-eigLam k * t ^ γ)) g)
      n = t ^ p * Real.mittagLeffler γ β (-eigLam n * t ^ γ) * piSineBasis.repr g n := by
  obtain ⟨C, hC_pos, hC_bd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add
    (zero_lt_one.trans hγ₁) hγ₂ β
  exact piSineBasis_repr_diagBasisCLM (by positivity) (abs_ml_mode_le β hC_bd hC_pos ht p) g n
/-- Sine-basis coordinate formula for `exampleCosineCLM γ δ t g` at $t > 0$. -/
theorem piSineBasis_repr_exampleCosineCLM {γ δ t : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (ht : 0 < t)
    (g : DirichletIntervalL2) (n : ℕ) :
    piSineBasis.repr (exampleCosineCLM γ δ t g) n = t ^ (γ + δ * (2 - γ) - 2) *
      Real.mittagLeffler γ (γ + δ * (2 - γ) - 1) (-(((n + 1 : ℕ) : ℝ) ^ 2) * t ^ γ) *
      piSineBasis.repr g n :=
  exampleCosineCLM_of_pos ht ▸ piSineBasis_repr_diagML hγ₁ hγ₂ _ _ ht g n
/-- Sine-basis coordinate formula for `exampleSineCLM γ δ t g` at $t > 0$. -/
theorem piSineBasis_repr_exampleSineCLM {γ δ t : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (ht : 0 < t)
    (g : DirichletIntervalL2) (n : ℕ) :
    piSineBasis.repr (exampleSineCLM γ δ t g) n = t ^ (γ + δ * (2 - γ) - 1) *
      Real.mittagLeffler γ (γ + δ * (2 - γ)) (-(((n + 1 : ℕ) : ℝ) ^ 2) * t ^ γ) *
      piSineBasis.repr g n :=
  exampleSineCLM_of_pos ht ▸ piSineBasis_repr_diagML hγ₁ hγ₂ _ _ ht g n
/-- Norm-convergent Fourier sine expansion of `exampleCosineCLM γ δ t g` for $t > 0$. -/
theorem hasSum_exampleCosineCLM {γ δ t : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (ht : 0 < t)
    (g : DirichletIntervalL2) : HasSum (fun n : ℕ ↦ (t ^ (γ + δ * (2 - γ) - 2) *
      Real.mittagLeffler γ (γ + δ * (2 - γ) - 1) (-(((n + 1 : ℕ) : ℝ) ^ 2) * t ^ γ) *
      piSineBasis.repr g n) • piSineL2 n) (exampleCosineCLM γ δ t g) :=
  (piSineBasis.hasSum_repr _).congr_fun fun n ↦ by
    rw [piSineBasis_apply, piSineBasis_repr_exampleCosineCLM hγ₁ hγ₂ ht g n]
/-- Norm-convergent Fourier sine expansion of `exampleSineCLM γ δ t g` for $t > 0$. -/
theorem hasSum_exampleSineCLM {γ δ t : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (ht : 0 < t)
    (g : DirichletIntervalL2) : HasSum (fun n : ℕ ↦ (t ^ (γ + δ * (2 - γ) - 1) *
      Real.mittagLeffler γ (γ + δ * (2 - γ)) (-(((n + 1 : ℕ) : ℝ) ^ 2) * t ^ γ) *
      piSineBasis.repr g n) • piSineL2 n) (exampleSineCLM γ δ t g) :=
  (piSineBasis.hasSum_repr _).congr_fun fun n ↦ by
    rw [piSineBasis_apply, piSineBasis_repr_exampleSineCLM hγ₁ hγ₂ ht g n]
/-- Hypothesis `(H1)` for `exampleCosineCLM` on $L^2([0, \pi], \mathbb{R})$. -/
theorem exists_hasCosineGrowthBound_exampleCosineCLM {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) :
    ∃ M > 0, HasCosineGrowthBound γ δ M (exampleCosineCLM γ δ) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add
    (zero_lt_one.trans hγ₁) hγ₂ (γ + δ * (2 - γ) - 1)
  exact ⟨C, hC_pos, hasCosineGrowthBound_iff.mpr ⟨hC_pos, fun t ht ↦ exampleCosineCLM_of_pos ht ▸
    norm_diagBasisCLM_le (by positivity) (abs_ml_mode_le _ hC_bd hC_pos ht _)⟩⟩
private lemma strongCont_exampleCosineCLM {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (g : DirichletIntervalL2) : ContinuousOn (fun t ↦ exampleCosineCLM γ δ t g) (Ioi 0) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁; let p : ℝ := γ + δ * (2 - γ) - 2
  obtain ⟨C, hC_pos, hC_bd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add
    hγ_pos hγ₂ (γ + δ * (2 - γ) - 1)
  let m : ℝ → ℕ → ℝ := fun t n ↦
    t ^ p * Real.mittagLeffler γ (γ + δ * (2 - γ) - 1) (-eigLam n * t ^ γ)
  intro t₀ ht₀; change 0 < t₀ at ht₀; rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds ht₀)]
  let M₀ : ℝ := max ((t₀ / 2) ^ p) ((2 * t₀) ^ p); let B : ℝ := C * M₀ + 1
  have hM₀_nn : 0 ≤ M₀ := le_trans (Real.rpow_nonneg (half_pos ht₀).le p) (le_max_left _ _)
  have hm_bd : ∀ ⦃t : ℝ⦄, t ∈ Ioo (t₀ / 2) (2 * t₀) → ∀ n, |m t n| ≤ B := fun t ht n ↦ by
    have ht_pos : 0 < t := (half_pos ht₀).trans ht.1
    have hrpow : t ^ p ≤ M₀ := (le_or_gt 0 p).elim
      (fun hp ↦ (Real.rpow_le_rpow ht_pos.le ht.2.le hp).trans (le_max_right _ _))
      (fun hp ↦ (Real.rpow_le_rpow_of_nonpos (half_pos ht₀) ht.1.le hp.le).trans (le_max_left _ _))
    dsimp [m, B]
    linarith [(abs_ml_mode_le _ hC_bd hC_pos ht_pos p n).trans
      (mul_le_mul_of_nonneg_left hrpow hC_pos.le)]
  have ht₀_mem : t₀ ∈ Ioo (t₀ / 2) (2 * t₀) := ⟨half_lt_self ht₀, lt_two_mul_self ht₀⟩
  have hlim := tendsto_diagBasisCLM_apply (by positivity : 0 < B)
    (eventually_of_mem (Ioo_mem_nhds ht₀_mem.1 ht₀_mem.2) fun _ ht ↦ hm_bd ht)
    (hm_bd ht₀_mem) (fun n ↦ (continuousAt_ml_mode hγ_pos _ p n ht₀).tendsto) g
  rw [ContinuousAt, exampleCosineCLM_of_pos ht₀]; refine hlim.congr' ?_
  filter_upwards [Ioi_mem_nhds ht₀] with t (ht : 0 < t); rw [exampleCosineCLM_of_pos ht]
private lemma integral_inner_rl_exampleCosineCLM {γ δ α t : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hα : 0 < α) (ht : 0 < t) (f : DirichletIntervalL2) (n : ℕ) :
    (∫ s in Ioo 0 t, ⟪piSineL2 n, ((t - s) ^ (α - 1) / Real.Gamma α) •
      exampleCosineCLM γ δ s f⟫_ℝ) = t ^ (α + (γ + δ * (2 - γ) - 1) - 1) *
        Real.mittagLeffler γ (α + (γ + δ * (2 - γ) - 1)) (-eigLam n * t ^ γ) *
          piSineBasis.repr f n := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁; let β : ℝ := γ + δ * (2 - γ) - 1
  have hβ_pos : 0 < β := by simpa only [hilferSinExp_def] using hilferSinExp_pos hγ₁ hγ₂ hδ₀
  let ker : ℝ → ℝ := fun s ↦
    if 0 < s then s ^ (β - 1) * Real.mittagLeffler γ β (-eigLam n * s ^ γ) else 0
  have hker {s : ℝ} (hs : 0 < s) :
      ker s = s ^ (β - 1) * Real.mittagLeffler γ β (-eigLam n * s ^ γ) :=
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)
  have hpull : (∫ s in Ioo 0 t, ⟪piSineL2 n, ((t - s) ^ (α - 1) / Real.Gamma α) •
      exampleCosineCLM γ δ s f⟫_ℝ) =
        piSineBasis.repr f n * riemannLiouvilleIntegral α 0 ker t := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [real_inner_smul_right, ← piSineBasis_repr_apply,
      piSineBasis_repr_exampleCosineCLM hγ₁ hγ₂ hs.1 f n, hker hs.1, smul_eq_mul,
      show β - 1 = γ + δ * (2 - γ) - 2 by dsimp [β]; ring]; dsimp [β, eigLam]; ring
  rw [hpull, riemannLiouvilleIntegral_mittagLeffler_kernel hα hβ_pos hγ_pos ht]; dsimp [β]; ring
/-- `exampleCosineCLM γ δ` is a Hilfer solution operator for `dirichletSecondDerivOp`. -/
theorem isHilferSolutionOperator_exampleCosineCLM {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) : IsHilferSolutionOperator γ δ dirichletSecondDerivOp (exampleCosineCLM γ δ) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  have hG_pos : 0 < Real.Gamma (γ + δ * (2 - γ) - 1) := Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀
  obtain ⟨C, hC_pos, hC_bd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add
    hγ_pos hγ₂ (γ + δ * (2 - γ) - 1)
  obtain ⟨M, _, hH1⟩ := exists_hasCosineGrowthBound_exampleCosineCLM (δ := δ) hγ₁ hγ₂
  refine ⟨strongCont_exampleCosineCLM hγ₁ hγ₂, fun g ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · let ν : ℝ := γ + δ * (2 - γ) - 1; let B : ℝ := Real.Gamma ν * C + 1
    let F : ℝ → ℕ → ℝ := fun t n ↦ Real.Gamma ν * Real.mittagLeffler γ ν (-eigLam n * t ^ γ)
    have hFt_le {t : ℝ} (ht : 0 < t) (n : ℕ) : |F t n| ≤ B := by
      have h1 := abs_ml_mode_le ν hC_bd hC_pos ht 0 n
      rw [Real.rpow_zero, one_mul, mul_one] at h1; dsimp [F, B]; rw [abs_mul, abs_of_pos hG_pos]
      nlinarith [mul_le_mul_of_nonneg_left h1 hG_pos.le]
    have hpt (n : ℕ) : Tendsto (fun t ↦ F t n) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun t : ℝ ↦ F t n := continuous_const.mul
        ((Real.contDiff_mittagLeffler hγ_pos ν).continuous.comp ((continuous_const
          (y := -eigLam n)).mul (continuous_id.rpow_const fun _ ↦ Or.inr hγ_pos.le)))
      have h0 : F 0 n = 1 := by
        dsimp [F]; rw [Real.zero_rpow hγ_pos.ne', mul_zero, Real.mittagLeffler_zero,
          mul_inv_cancel₀ hG_pos.ne']
      exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := tendsto_diagBasisCLM_apply (by positivity : 0 < B)
      (eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ hFt_le ht)
      (fun _ ↦ by rw [abs_one]; dsimp [B]; nlinarith [mul_pos hG_pos hC_pos]) hpt g
    rw [diagBasisCLM_one, ContinuousLinearMap.id_apply] at hlim
    refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine ext_inner_piSineL2 fun n ↦ ?_
    rw [real_inner_smul_right, ← piSineBasis_repr_apply, ← piSineBasis_repr_apply,
      piSineBasis_repr_exampleCosineCLM hγ₁ hγ₂ ht g n,
      piSineBasis_repr_diagBasisCLM (by positivity) (hFt_le ht) g n]; dsimp [F, ν]
    have hexp : t ^ (2 - γ - δ * (2 - γ)) * t ^ (γ + δ * (2 - γ) - 2) = 1 := by
      rw [← Real.rpow_add ht, show (2 - γ - δ * (2 - γ)) + (γ + δ * (2 - γ) - 2) = 0 by ring,
        Real.rpow_zero]
    linear_combination -Real.Gamma (γ + δ * (2 - γ) - 1) *
      Real.mittagLeffler γ (γ + δ * (2 - γ) - 1) (-eigLam n * t ^ γ) * piSineBasis.repr g n * hexp
  · let p : ℝ := γ + δ * (2 - γ) - 2; let K : ℝ := C * t ^ p
    have hTx : exampleCosineCLM γ δ t (x : DirichletIntervalL2) ∈
        dirichletSecondDerivOp.domain := mem_domain_dirichletSecondDerivOp_iff.mpr <|
      .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
        rw [piSineBasis_repr_exampleCosineCLM hγ₁ hγ₂ ht (x : DirichletIntervalL2) n]
        have hsq := sq_le_sq.mpr ((abs_ml_mode_le (γ + δ * (2 - γ) - 1) hC_bd hC_pos ht p n
          |>.trans_eq (abs_of_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg ht.le p))).symm))
        exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg
          (eigLam n * piSineBasis.repr (x : DirichletIntervalL2) n))).trans_eq' (by dsimp [p]; ring)
        ) ((mem_domain_dirichletSecondDerivOp_iff.mp x.2).mul_left (K ^ 2))
    refine ⟨hTx, ext_inner_piSineL2 fun n ↦ ?_⟩
    rw [← piSineBasis_repr_apply, ← piSineBasis_repr_apply,
      piSineBasis_repr_dirichletSecondDerivOp hTx n,
      piSineBasis_repr_exampleCosineCLM hγ₁ hγ₂ ht (x : DirichletIntervalL2) n,
      piSineBasis_repr_exampleCosineCLM hγ₁ hγ₂ ht (dirichletSecondDerivOp x) n,
      piSineBasis_repr_dirichletSecondDerivOp x.2 n]; ring
  · have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ_pos
    have hcos_int := ((integrableOn_cosine_of_growth hγ₁ hγ₂ hδ₀
      (strongCont_exampleCosineCLM hγ₁ hγ₂) hH1 ht.le (dirichletSecondDerivOp x)).mono_set
      Ioo_subset_Ioc_self).norm.const_mul (t ^ (γ - 1) / Real.Gamma γ)
    have hrl_int : IntegrableOn (fun s ↦ ((t - s) ^ (γ - 1) / Real.Gamma γ) •
        exampleCosineCLM γ δ s (dirichletSecondDerivOp x)) (Ioo 0 t) :=
      hcos_int.mono' (((((continuousOn_const (s := Ioo 0 t)).sub continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _).smul
        ((strongCont_exampleCosineCLM hγ₁ hγ₂ _).mono Ioo_subset_Ioi_self)
        |>.aestronglyMeasurable measurableSet_Ioo) <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [norm_smul, Real.norm_of_nonneg (by have := sub_pos.mpr hs.2; positivity)]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.rpow_le_rpow
          (sub_pos.mpr hs.2).le (by linarith [hs.1]) (by linarith)) hGγ.le) (norm_nonneg _)
    refine ext_inner_piSineL2 fun n ↦ ?_
    rw [inner_add_right, real_inner_smul_right, ← piSineBasis_repr_apply,
      piSineBasis_repr_exampleCosineCLM hγ₁ hγ₂ ht (x : DirichletIntervalL2) n,
      ← piSineBasis_repr_apply _ n, opRLIntegralVal_def, riemannLiouvilleIntegral_def,
      ← integral_inner hrl_int (piSineL2 n),
      integral_inner_rl_exampleCosineCLM hγ₁ hγ₂ hδ₀ hγ_pos ht (dirichletSecondDerivOp x) n,
      piSineBasis_repr_dirichletSecondDerivOp x.2 n]
    let β : ℝ := γ + δ * (2 - γ) - 1; let lam : ℝ := -eigLam n
    have hshift : lam * (t ^ (γ + β - 1) * Real.mittagLeffler γ (γ + β) (lam * t ^ γ)) =
        t ^ (β - 1) * Real.mittagLeffler γ β (lam * t ^ γ) - rlKernel β t := by
      rw [show t ^ (γ + β - 1) = t ^ (β - 1) * t ^ γ by rw [← Real.rpow_add ht]; congr 1; ring,
        show lam * (t ^ (β - 1) * t ^ γ * Real.mittagLeffler γ (γ + β) (lam * t ^ γ)) =
          t ^ (β - 1) * ((lam * t ^ γ) * Real.mittagLeffler γ (γ + β) (lam * t ^ γ)) by ring,
        ← Real.mittagLeffler_sub_inv_Gamma hγ_pos β (lam * t ^ γ), rlKernel_def]; ring
    rw [show γ + δ * (2 - γ) - 2 = β - 1 by dsimp [β]; ring]; dsimp [β, lam, eigLam] at hshift ⊢
    linear_combination -piSineBasis.repr (x : DirichletIntervalL2) n * hshift
/-- `exampleCosineCLM γ δ` is a general fractional cosine operator family on $L^2([0, \pi])$. -/
theorem isFractionalCosineFamily_exampleCosineCLM {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) : IsFractionalCosineFamily γ δ (exampleCosineCLM γ δ) :=
  ((isHilferSolutionOperator_iff_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hδ₁
    isClosed_dirichletSecondDerivOp dense_domain_dirichletSecondDerivOp).mp
      (isHilferSolutionOperator_exampleCosineCLM hγ₁ hγ₂ hδ₀)).1
/-- The infinitesimal generator of `exampleCosineCLM γ δ` is `dirichletSecondDerivOp`. -/
theorem fractionalCosineGenerator_exampleCosineCLM {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    fractionalCosineGenerator γ δ (exampleCosineCLM γ δ) = dirichletSecondDerivOp :=
  ((isHilferSolutionOperator_iff_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hδ₁
    isClosed_dirichletSecondDerivOp dense_domain_dirichletSecondDerivOp).mp
      (isHilferSolutionOperator_exampleCosineCLM hγ₁ hγ₂ hδ₀)).2
/-- For $t \ge 0$, `associatedSineCLM (exampleCosineCLM γ δ) t = exampleSineCLM γ δ t`. -/
theorem associatedSineCLM_exampleCosineCLM {γ δ t : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (ht : 0 ≤ t) : associatedSineCLM (exampleCosineCLM γ δ) t = exampleSineCLM γ δ t := by
  rcases ht.eq_or_lt with rfl | ht_pos; · rw [associatedSineCLM_zero, exampleSineCLM_zero]
  obtain ⟨M, _, hH1⟩ := exists_hasCosineGrowthBound_exampleCosineCLM (δ := δ) hγ₁ hγ₂
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_piSineL2 fun n ↦ ?_
  rw [associatedSineCLM_apply_of_growth hγ₁ hγ₂ hδ₀ (strongCont_exampleCosineCLM hγ₁ hγ₂) hH1
    ht_pos g, associatedSineFamilyVal_def, ← integral_inner (integrableOn_cosine_of_growth
      hγ₁ hγ₂ hδ₀ (strongCont_exampleCosineCLM hγ₁ hγ₂) hH1 ht_pos.le g) (piSineL2 n),
    integral_Ioc_eq_integral_Ioo, ← piSineBasis_repr_apply,
    piSineBasis_repr_exampleSineCLM hγ₁ hγ₂ ht_pos g n,
    show (∫ s in Ioo 0 t, ⟪piSineL2 n, exampleCosineCLM γ δ s g⟫_ℝ) =
      ∫ s in Ioo 0 t, ⟪piSineL2 n, ((t - s) ^ ((1 : ℝ) - 1) / Real.Gamma 1) •
        exampleCosineCLM γ δ s g⟫_ℝ from setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_smul],
    integral_inner_rl_exampleCosineCLM hγ₁ hγ₂ hδ₀ zero_lt_one ht_pos g n,
    show 1 + (γ + δ * (2 - γ) - 1) - 1 = γ + δ * (2 - γ) - 1 by ring,
    show 1 + (γ + δ * (2 - γ) - 1) = γ + δ * (2 - γ) by ring]
/-- Sine-basis coordinate formula for `propagatorPCLM γ δ (exampleCosineCLM γ δ) t` at $t > 0$. -/
theorem piSineBasis_repr_propagatorPCLM_exampleCosineCLM {γ δ t : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (ht : 0 < t) (g : DirichletIntervalL2) (n : ℕ) :
    piSineBasis.repr (propagatorPCLM γ δ (exampleCosineCLM γ δ) t g) n = t ^ (γ - 1) *
      Real.mittagLeffler γ γ (-(((n + 1 : ℕ) : ℝ) ^ 2) * t ^ γ) * piSineBasis.repr g n := by
  obtain ⟨M, _, hH1⟩ := exists_hasCosineGrowthBound_exampleCosineCLM (δ := δ) hγ₁ hγ₂
  have hα_pos : 0 < 1 - δ * (2 - γ) := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
  have hrl := riemannLiouvilleIntegrable_iff.mp <| riemannLiouvilleIntegrable_cosine_of_growth
    hγ₁ hγ₂ hδ₀ hδ₁ (strongCont_exampleCosineCLM hγ₁ hγ₂) hH1 t g
  rw [propagatorPCLM_apply_of_growth hγ₁ hγ₂ hδ₀ hδ₁ (strongCont_exampleCosineCLM hγ₁ hγ₂) hH1
    ht g, propagatorPVal_def, opRLIntegralVal_def, riemannLiouvilleIntegral_def,
    piSineBasis_repr_apply, ← integral_inner hrl (piSineL2 n),
    integral_inner_rl_exampleCosineCLM hγ₁ hγ₂ hδ₀ hα_pos ht g n,
    show 1 - δ * (2 - γ) + (γ + δ * (2 - γ) - 1) - 1 = γ - 1 by ring,
    show 1 - δ * (2 - γ) + (γ + δ * (2 - γ) - 1) = γ by ring]
/-- Hypothesis `(H2)` for `exampleCosineCLM`: operator-norm continuity of $P_{\gamma, \delta}$. -/
theorem continuousOn_propagatorPCLM_exampleCosineCLM {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ContinuousOn (propagatorPCLM γ δ (exampleCosineCLM γ δ)) (Set.Ioi 0) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  obtain ⟨C, hC_pos, hC_bd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hγ_pos hγ₂ γ
  let p : ℝ → ℕ → ℝ := fun t n ↦ t ^ (γ - 1) * Real.mittagLeffler γ γ (-eigLam n * t ^ γ)
  have hp_diag {t : ℝ} (ht : 0 < t) :
      propagatorPCLM γ δ (exampleCosineCLM γ δ) t = diagBasisCLM (p t) :=
    ContinuousLinearMap.ext fun g ↦ ext_inner_piSineL2 fun n ↦ by
      rw [← piSineBasis_repr_apply, ← piSineBasis_repr_apply,
        piSineBasis_repr_propagatorPCLM_exampleCosineCLM hγ₁ hγ₂ hδ₀ hδ₁ ht g n,
        piSineBasis_repr_diagBasisCLM (mul_nonneg hC_pos.le (Real.rpow_nonneg ht.le _))
          (abs_ml_mode_le γ hC_bd hC_pos ht (γ - 1)) g n]
  have hp_tail {t : ℝ} (ht : 0 < t) (n : ℕ) : |p t n| ≤ C / (eigLam n * t) := by
    let ξ : ℝ := eigLam n * t ^ γ
    have hξ_pos : 0 < ξ := mul_pos (by positivity) (Real.rpow_pos_of_pos ht γ)
    dsimp [p]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _),
      show -eigLam n * t ^ γ = -ξ by dsimp [ξ]; ring]
    refine (mul_le_mul_of_nonneg_left ((hC_bd ξ hξ_pos.le).trans
      (div_le_div_of_nonneg_left hC_pos.le hξ_pos (by linarith)))
      (Real.rpow_nonneg ht.le _)).trans_eq ?_
    dsimp [ξ]; rw [show t ^ γ = t ^ (γ - 1) * t by rw [← Real.rpow_add_one ht.ne']; congr 1; ring]
    field_simp [(Real.rpow_pos_of_pos ht (γ - 1)).ne', (by positivity : eigLam n ≠ 0), ht.ne']
  intro t₀ ht₀; change 0 < t₀ at ht₀
  rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds ht₀), Metric.continuousAt_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * C / (t₀ * ε))
  have hp_gt {s : ℝ} (hs : t₀ / 2 < s) {n : ℕ} (hge : N ≤ n) : |p s n| ≤ ε / 4 := by
    have hs_pos : 0 < s := (half_pos ht₀).trans hs; have hn_pos : 0 < eigLam n := by positivity
    have hK_lt : 8 * C / (t₀ * ε) < eigLam n := hN.trans <| by
      have h1 : (N : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hge
      dsimp [eigLam]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hbd : |p s n| ≤ 2 * C / (eigLam n * t₀) :=
      ((hp_tail hs_pos n).trans (div_le_div_of_nonneg_left hC_pos.le
        (mul_pos hn_pos (half_pos ht₀)) (mul_le_mul_of_nonneg_left hs.le hn_pos.le))).trans_eq
        (by field_simp [hn_pos.ne', ht₀.ne'])
    refine hbd.trans ?_; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ (by positivity)] at hK_lt; linarith
  have hfin : ∀ᶠ t in 𝓝 t₀, ∀ n ∈ (Finset.range N : Set ℕ), |p t n - p t₀ n| ≤ ε / 2 :=
    (Finset.finite_toSet (Finset.range N)).eventually_all.mpr fun n _ ↦ by
      filter_upwards [(continuousAt_ml_mode hγ_pos γ (γ - 1) n ht₀).tendsto.eventually
        (Metric.ball_mem_nhds _ (half_pos hε))] with t ht
      exact (Real.dist_eq (p t n) (p t₀ n) ▸ Metric.mem_ball.mp ht).le
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Ioo_mem_nhds (half_lt_self ht₀) (lt_two_mul_self ht₀)) hfin)
  refine ⟨δ₀, hδ₀_pos, fun {t} ht_ball ↦ ?_⟩
  obtain ⟨ht_ioo, ht_fin⟩ := hδ₀_sub ht_ball; have ht_pos : 0 < t := (half_pos ht₀).trans ht_ioo.1
  rw [dist_eq_norm, hp_diag ht_pos, hp_diag ht₀,
    diagBasisCLM_sub (mul_nonneg hC_pos.le (Real.rpow_nonneg ht_pos.le _))
      (abs_ml_mode_le γ hC_bd hC_pos ht_pos (γ - 1))
      (mul_nonneg hC_pos.le (Real.rpow_nonneg ht₀.le _))
      (abs_ml_mode_le γ hC_bd hC_pos ht₀ (γ - 1))]
  refine (norm_diagBasisCLM_le (half_pos hε).le fun n ↦ ?_).trans_lt (half_lt_self hε)
  rcases lt_or_ge n N with hlt | hge
  · exact ht_fin n (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
  · linarith [abs_sub (p t n) (p t₀ n), hp_gt ht_ioo.1 hge, hp_gt (half_lt_self ht₀) hge]

end Papers.arxiv_1907_11470
