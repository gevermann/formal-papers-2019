module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions, Complex Lévy Concentration, and Matrix Singular Values

Core definitions, complex Lévy concentration inequalities, subgaussian laws,
sparse/compressible/incompressible complex vectors, and singular-value utilities for Vishesh Jain,
*Quantitative invertibility of random matrices: a combinatorial perspective* (`arXiv:1908.11255v3`).

## Main declarations

* `gaussianIntToComplex`, `gaussianIntVecToComplex`,
  `gaussianIntLattice`, `modPrime`,
  `gaussianIntDist`, `gaussianIntDist_eq_inf_norm`:
  Gaussian integer lattice `(ℤ + iℤ)^n`, mod-`p` reduction, and Euclidean distance to the lattice.
* `IsIIDComplexMatrix`: predicate for `n × n` complex random matrices with i.i.d.
  entries of law `μ`, with row independence, within-row entry independence, and transpose
  invariance.
* `complexLevyConc`, `vecLevyConc`,
  `lawLevyConc`: complex Lévy concentration functions, scaling, independence
  contraction, coordinate-restriction monotonicity, covering inequalities, and conditioning bound
  (`complexLevyConc_ge_cond_mul`, `vecLevyConc_ge_cond_mul`).
* `IsSubgaussianComplexLaw`, `complexSparseVectors`,
  `complexCompressibleVectors`, `complexIncompressibleVectors`:
  `C`-subgaussian complex laws and sparse/compressible/incompressible complex vectors.
* `minSingularValue_le_iff_exists_unit`,
  `minSingularValue_conjTranspose`,
  `minSingularValue_transpose`, `l2_opNorm_transpose`:
  variational characterization and transpose/adjoint invariance for complex matrices.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`):
- Definition 2.1: `complexLevyConc`, `vecLevyConc`,
  `lawLevyConc`.
- Lemma 2.5: `complexLevyConc_ge_cond_mul`,
  `vecLevyConc_ge_cond_mul`.
- Definition 3.1: `IsSubgaussianComplexLaw`.
- Section 4.4 (sparse/compressible/incompressible complex vectors, Definition 4.9, Remark 4.10):
  `complexSparseVectors`, `complexCompressibleVectors`,
  `complexIncompressibleVectors`.

## Formalization notes

In Remark 4.10 (`main.tex:955-958`), `exists_not_mem_of_mem_complexIncompressibleVectors` uses
`|J| ≤ δ₁` rather than `|I| ≤ δ₁ n`, aligning with Definition 4.9 (`main.tex:939-953`) and
Proposition 4.7 (`main.tex:1000`). See `README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Gaussian integer lattice, mod-`p` reduction, and lattice distance -/

section GaussianIntLattice

/-- Canonical embedding of a Gaussian integer pair `(a, b) ∈ ℤ × ℤ` into `ℂ` as `a + b i`. -/
def gaussianIntToComplex (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

/-- Definitional expansion of `gaussianIntToComplex`. -/
theorem gaussianIntToComplex_def (p : ℤ × ℤ) :
    gaussianIntToComplex p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by rfl

@[simp, grind =]
theorem gaussianIntToComplex_re (p : ℤ × ℤ) : (gaussianIntToComplex p).re = p.1 := by
  simp [gaussianIntToComplex_def]

@[simp, grind =]
theorem gaussianIntToComplex_im (p : ℤ × ℤ) : (gaussianIntToComplex p).im = p.2 := by
  simp [gaussianIntToComplex_def]

@[simp, grind =]
theorem gaussianIntToComplex_zero : gaussianIntToComplex (0, 0) = 0 := by
  simp [gaussianIntToComplex_def]

/-- `gaussianIntToComplex` is injective on `ℤ × ℤ`. -/
theorem gaussianIntToComplex_injective : Function.Injective gaussianIntToComplex := by
  intro p q hpq
  have hre : (p.1 : ℝ) = q.1 := by simpa using congrArg Complex.re hpq
  have him : (p.2 : ℝ) = q.2 := by simpa using congrArg Complex.im hpq
  exact Prod.ext (Int.cast_injective hre) (Int.cast_injective him)

/-- Coordinatewise embedding of a Gaussian integer vector `Fin n → ℤ × ℤ` into `Fin n → ℂ`. -/
def gaussianIntVecToComplex {n : ℕ} (v : Fin n → ℤ × ℤ) : Fin n → ℂ :=
  fun i ↦ gaussianIntToComplex (v i)

/-- Definitional expansion of `gaussianIntVecToComplex`. -/
theorem gaussianIntVecToComplex_def {n : ℕ} (v : Fin n → ℤ × ℤ) :
    gaussianIntVecToComplex v = fun i ↦ gaussianIntToComplex (v i) := by rfl

@[simp, grind =]
theorem gaussianIntVecToComplex_apply {n : ℕ} (v : Fin n → ℤ × ℤ) (i : Fin n) :
    gaussianIntVecToComplex v i = gaussianIntToComplex (v i) := by rfl

/-- `gaussianIntVecToComplex` is injective on `Fin n → ℤ × ℤ`. -/
theorem gaussianIntVecToComplex_injective {n : ℕ} :
    Function.Injective (gaussianIntVecToComplex (n := n)) := by
  intro v w hvw
  funext i
  exact gaussianIntToComplex_injective (congrFun hvw i)

/-- The Gaussian integer lattice `(ℤ + iℤ)^n` inside `Fin n → ℂ`. -/
def gaussianIntLattice (n : ℕ) : Set (Fin n → ℂ) :=
  Set.range (gaussianIntVecToComplex (n := n))

/-- Definitional expansion of `gaussianIntLattice`. -/
theorem gaussianIntLattice_def (n : ℕ) :
    gaussianIntLattice n = Set.range (gaussianIntVecToComplex (n := n)) := by rfl

@[simp, grind =]
theorem mem_gaussianIntLattice_iff {n : ℕ} {v : Fin n → ℂ} :
    v ∈ gaussianIntLattice n ↔ ∃ w : Fin n → ℤ × ℤ, gaussianIntVecToComplex w = v :=
  Iff.rfl

/-- Natural coordinatewise mod-`p` reduction `(ℤ + iℤ)^n → (ℤ/pℤ × ℤ/pℤ)^n`. -/
def modPrime (p : ℕ) {n : ℕ} (v : Fin n → ℤ × ℤ) : Fin n → ZMod p × ZMod p :=
  fun i ↦ (((v i).1 : ZMod p), ((v i).2 : ZMod p))

/-- Definitional expansion of `modPrime`. -/
theorem modPrime_def (p : ℕ) {n : ℕ} (v : Fin n → ℤ × ℤ) :
    modPrime p v = fun i ↦ (((v i).1 : ZMod p), ((v i).2 : ZMod p)) := by rfl

@[simp, grind =]
theorem modPrime_apply (p : ℕ) {n : ℕ} (v : Fin n → ℤ × ℤ) (i : Fin n) :
    modPrime p v i = (((v i).1 : ZMod p), ((v i).2 : ZMod p)) := by rfl

/-- Euclidean distance from `v : Fin n → ℂ` to the Gaussian integer lattice `(ℤ + iℤ)^n`. -/
def gaussianIntDist {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ i, (torusDist (v i).re ^ 2 + torusDist (v i).im ^ 2))

/-- Definitional expansion of `gaussianIntDist`. -/
theorem gaussianIntDist_def {n : ℕ} (v : Fin n → ℂ) :
    gaussianIntDist v = Real.sqrt (∑ i, (torusDist (v i).re ^ 2 + torusDist (v i).im ^ 2)) := by
  rfl

/-- `gaussianIntDist v` is always nonnegative. -/
theorem gaussianIntDist_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ gaussianIntDist v :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem gaussianIntDist_sq {n : ℕ} (v : Fin n → ℂ) :
    gaussianIntDist v ^ 2 = ∑ i, (torusDist (v i).re ^ 2 + torusDist (v i).im ^ 2) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

@[simp, grind =]
theorem gaussianIntDist_zero {n : ℕ} : gaussianIntDist (0 : Fin n → ℂ) = 0 := by
  simp [gaussianIntDist_def]

@[simp, grind =]
theorem gaussianIntDist_neg {n : ℕ} (v : Fin n → ℂ) :
    gaussianIntDist (-v) = gaussianIntDist v := by
  simp [gaussianIntDist_def]

/-- `gaussianIntDist` is continuous on `Fin n → ℂ`. -/
theorem continuous_gaussianIntDist {n : ℕ} : Continuous (gaussianIntDist (n := n)) := by
  have hre : ∀ i : Fin n, Continuous fun v : Fin n → ℂ ↦ torusDist (v i).re := fun i ↦
    continuous_torusDist.comp (Complex.continuous_re.comp (continuous_apply i))
  have him : ∀ i : Fin n, Continuous fun v : Fin n → ℂ ↦ torusDist (v i).im := fun i ↦
    continuous_torusDist.comp (Complex.continuous_im.comp (continuous_apply i))
  unfold gaussianIntDist
  fun_prop

/-- `gaussianIntDist v` equals the Euclidean `L²` distance from `v` to its coordinatewise rounded
Gaussian integer vector, and is a lower bound on the Euclidean `L²` distance to every Gaussian
integer vector `w : Fin n → ℤ × ℤ`. -/
theorem gaussianIntDist_eq_inf_norm {n : ℕ} (v : Fin n → ℂ) :
    gaussianIntDist v =
      ‖WithLp.toLp 2 (v - gaussianIntVecToComplex (fun i ↦ (round (v i).re, round (v i).im)))‖ ∧
    ∀ w : Fin n → ℤ × ℤ, gaussianIntDist v ≤ ‖WithLp.toLp 2 (v - gaussianIntVecToComplex w)‖ := by
  have hnorm_sq : ∀ w : Fin n → ℤ × ℤ,
      ‖WithLp.toLp 2 (v - gaussianIntVecToComplex w)‖ =
        Real.sqrt (∑ i, (((v i).re - (w i).1) ^ 2 + ((v i).im - (w i).2) ^ 2)) := by
    intro w
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.ofLp_toLp, Pi.sub_apply, gaussianIntVecToComplex_apply, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, gaussianIntToComplex_re, gaussianIntToComplex_im]
    ring
  constructor
  · rw [hnorm_sq, gaussianIntDist_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [torusDist_def, sq_abs]
  · intro w
    rw [hnorm_sq, gaussianIntDist_def]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ add_le_add ?_ ?_)
    · simpa [sq_abs] using pow_le_pow_left₀ (torusDist_nonneg _)
        (torusDist_le_abs_sub_int (v i).re (w i).1) 2
    · simpa [sq_abs] using pow_le_pow_left₀ (torusDist_nonneg _)
        (torusDist_le_abs_sub_int (v i).im (w i).2) 2

/-- Multiplication by `i` preserves `gaussianIntDist`. -/
@[simp, grind =]
theorem gaussianIntDist_I_smul {n : ℕ} (v : Fin n → ℂ) :
    gaussianIntDist (Complex.I • v) = gaussianIntDist v := by
  rw [gaussianIntDist_def, gaussianIntDist_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    one_mul, zero_sub, Complex.mul_im, add_zero, torusDist_neg, add_comm]

/-- `gaussianIntDist v` vanishes iff `v` belongs to the Gaussian integer lattice `(ℤ + iℤ)^n`. -/
theorem gaussianIntDist_eq_zero_iff {n : ℕ} (v : Fin n → ℂ) :
    gaussianIntDist v = 0 ↔ v ∈ gaussianIntLattice n := by
  constructor
  · intro h0
    rw [(gaussianIntDist_eq_inf_norm v).1, norm_eq_zero] at h0
    refine ⟨fun i ↦ (round (v i).re, round (v i).im), ?_⟩
    have hsub : v - gaussianIntVecToComplex (fun i ↦ (round (v i).re, round (v i).im)) = 0 :=
      (WithLp.toLp_eq_zero 2).mp h0
    exact (sub_eq_zero.mp hsub).symm
  · rintro ⟨w, rfl⟩
    have hle := (gaussianIntDist_eq_inf_norm (gaussianIntVecToComplex w)).2 w
    rw [sub_self, WithLp.toLp_zero, norm_zero] at hle
    exact le_antisymm hle (gaussianIntDist_nonneg _)

end GaussianIntLattice

/-! ### 2. Complex i.i.d. random matrices -/

section IIDComplexMatrix

/-- Predicate stating that an `n × n` complex random matrix `N : Ω → Matrix (Fin n) (Fin n) ℂ`
has measurable, mutually independent entries each distributed according to `μ`. -/
def IsIIDComplexMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (N : Ω → Matrix (Fin n) (Fin n) ℂ) (μ : Measure ℂ) (P : Measure Ω) : Prop :=
  (∀ i j, Measurable fun ω ↦ N ω i j) ∧
  iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ N ω p.1 p.2) P ∧
  ∀ i j, HasLaw (fun ω ↦ N ω i j) μ P

/-- Definitional expansion of `IsIIDComplexMatrix`. -/
theorem isIIDComplexMatrix_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (N : Ω → Matrix (Fin n) (Fin n) ℂ) (μ : Measure ℂ) (P : Measure Ω) :
    IsIIDComplexMatrix N μ P ↔
      (∀ i j, Measurable fun ω ↦ N ω i j) ∧
      iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ N ω p.1 p.2) P ∧
      ∀ i j, HasLaw (fun ω ↦ N ω i j) μ P :=
  Iff.rfl

@[simp, grind =]
theorem isIIDComplexMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} {μ : Measure ℂ} {P : Measure Ω} :
    IsIIDComplexMatrix N μ P ↔
      (∀ i j, Measurable fun ω ↦ N ω i j) ∧
      iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ N ω p.1 p.2) P ∧
      ∀ i j, HasLaw (fun ω ↦ N ω i j) μ P :=
  Iff.rfl

/-- An i.i.d. complex random matrix is measurable as a map into `Matrix (Fin n) (Fin n) ℂ`. -/
theorem IsIIDComplexMatrix.measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} {μ : Measure ℂ} {P : Measure Ω}
    (hN : IsIIDComplexMatrix N μ P) :
    Measurable N :=
  Matrix.measurable_iff.mpr hN.1

/-- The entries within any fixed row `i` of an i.i.d. complex random matrix are mutually
independent. -/
theorem IsIIDComplexMatrix.iIndepFun_row {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} {μ : Measure ℂ} {P : Measure Ω}
    (hN : IsIIDComplexMatrix N μ P) (i : Fin n) :
    iIndepFun (fun j : Fin n ↦ fun ω ↦ N ω i j) P :=
  hN.2.1.precomp (g := fun j : Fin n ↦ (i, j)) fun _ _ h ↦ congrArg Prod.snd h

/-- The rows of an i.i.d. complex random matrix are mutually independent random vectors. -/
theorem IsIIDComplexMatrix.iIndepFun_rows {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} {μ : Measure ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : IsIIDComplexMatrix N μ P) :
    iIndepFun (fun i : Fin n ↦ fun ω j ↦ N ω i j) P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [iIndepFun_iff]
    intro s _
    rw [Finset.eq_empty_of_isEmpty s]
    simp
  · have hmeas_entry : ∀ p : Fin n × Fin n, Measurable fun ω ↦ N ω p.1 p.2 := fun p ↦ hN.1 p.1 p.2
    have hmeas_row : ∀ i : Fin n, Measurable fun ω j ↦ N ω i j := fun i ↦
      measurable_pi_iff.mpr fun j ↦ hN.1 i j
    have hpi_all : P.map (fun ω (p : Fin n × Fin n) ↦ N ω p.1 p.2) =
        Measure.pi fun _ : Fin n × Fin n ↦ μ := by
      rw [hN.2.1.map_fun_eq_pi_map fun p ↦ (hmeas_entry p).aemeasurable]
      congr 1; funext p; exact (hN.2.2 p.1 p.2).map_eq
    have hlaw_row : ∀ i : Fin n, P.map (fun ω j ↦ N ω i j) = Measure.pi fun _ : Fin n ↦ μ := by
      intro i
      rw [(hN.iIndepFun_row i).map_fun_eq_pi_map fun j ↦ (hN.1 i j).aemeasurable]
      congr 1; funext j; exact (hN.2.2 i j).map_eq
    have : IsProbabilityMeasure μ :=
      ((hN.2.2 ⟨0, hn⟩ ⟨0, hn⟩).isProbabilityMeasure_iff).mp ‹_›
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmeas_row i).aemeasurable]
    simp_rw [hlaw_row]
    let e : (Fin n × Fin n → ℂ) ≃ᵐ (Fin n → Fin n → ℂ) :=
      { toEquiv := Equiv.curry (Fin n) (Fin n) ℂ
        measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          measurable_pi_apply (i, j)
        measurable_invFun := measurable_pi_iff.mpr fun p ↦
          (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
    have hcomp : (fun ω i j ↦ N ω i j) = e ∘ (fun ω (p : Fin n × Fin n) ↦ N ω p.1 p.2) := rfl
    rw [hcomp, ← Measure.map_map e.measurable (measurable_pi_iff.mpr hmeas_entry), hpi_all]
    have hcur : Measure.map e.symm (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ μ) =
        Measure.pi fun _ : Fin n × Fin n ↦ μ := by
      refine (Measure.pi_eq fun t ht ↦ ?_).symm
      rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ht)]
      have hpre : e.symm ⁻¹' Set.univ.pi t =
          Set.univ.pi (fun i : Fin n ↦ Set.univ.pi (fun j : Fin n ↦ t (i, j))) := by
        ext f
        simp [e]
      rw [hpre, Measure.pi_pi]
      simp_rw [Measure.pi_pi]
      exact (Fintype.prod_prod_type fun p : Fin n × Fin n ↦ μ (t p)).symm
    have hid : (e : (Fin n × Fin n → ℂ) → Fin n → Fin n → ℂ) ∘ e.symm = id :=
      funext e.apply_symm_apply
    rw [← hcur, Measure.map_map e.measurable e.symm.measurable, hid, Measure.map_id]

/-- The transpose of an i.i.d. complex random matrix is again an i.i.d. complex random matrix with
the same entry law `μ`. -/
theorem IsIIDComplexMatrix.transpose {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} {μ : Measure ℂ} {P : Measure Ω}
    (hN : IsIIDComplexMatrix N μ P) :
    IsIIDComplexMatrix (fun ω ↦ (N ω)ᵀ) μ P := by
  refine ⟨fun i j ↦ hN.1 j i, ?_, fun i j ↦ hN.2.2 j i⟩
  exact hN.2.1.precomp (g := Prod.swap) Prod.swap_injective

end IIDComplexMatrix

/-! ### 3. Complex Lévy concentration functions -/

section ComplexLevyConc

private lemma probReal_le_one_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

/-- Complex scalar **Lévy concentration function** `sup_{x ∈ ℂ} P(‖X - x‖ ≤ r)`. -/
def complexLevyConc {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ) (P : Measure Ω) (r : ℝ) : ℝ :=
  ⨆ x : ℂ, P.real {ω | ‖X ω - x‖ ≤ r}

/-- Definitional expansion of `complexLevyConc`. -/
theorem complexLevyConc_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ) (P : Measure Ω) (r : ℝ) :
    complexLevyConc X P r = ⨆ x : ℂ, P.real {ω | ‖X ω - x‖ ≤ r} := by rfl

/-- Complex **Lévy concentration function** `ρ_{r, ξ}(v)` for a vector `v : Fin n → ℂ` and random
vector `ξ : Fin n → Ω → ℂ`. -/
def vecLevyConc {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (v : Fin n → ℂ) (ξ : Fin n → Ω → ℂ)
    (P : Measure Ω) (r : ℝ) : ℝ :=
  complexLevyConc (fun ω ↦ ∑ i, v i * ξ i ω) P r

/-- Definitional expansion of `vecLevyConc`. -/
theorem vecLevyConc_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (v : Fin n → ℂ)
    (ξ : Fin n → Ω → ℂ) (P : Measure Ω) (r : ℝ) :
    vecLevyConc v ξ P r = complexLevyConc (fun ω ↦ ∑ i, v i * ξ i ω) P r := by rfl

/-- Law-level **Lévy concentration function** `ρ_{r, μ}(v)` for i.i.d. complex copies with law
`μ`. -/
def lawLevyConc {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (r : ℝ) : ℝ :=
  vecLevyConc v (fun i ω ↦ ω i) (Measure.pi fun _ : Fin n ↦ μ) r

/-- Definitional expansion of `lawLevyConc`. -/
theorem lawLevyConc_def {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (r : ℝ) :
    lawLevyConc v μ r =
      complexLevyConc (fun ω : Fin n → ℂ ↦ ∑ i, v i * ω i) (Measure.pi fun _ : Fin n ↦ μ) r := by
  rfl

/-- `complexLevyConc X P r` is always nonnegative. -/
theorem complexLevyConc_nonneg {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ) (P : Measure Ω)
    (r : ℝ) :
    0 ≤ complexLevyConc X P r :=
  Real.iSup_nonneg fun _ ↦ measureReal_nonneg

/-- For a probability measure `P`, `complexLevyConc X P r ≤ 1`. -/
theorem complexLevyConc_le_one {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ) (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℝ) :
    complexLevyConc X P r ≤ 1 :=
  ciSup_le fun _ ↦ probReal_le_one_aux _

/-- Every shifted ball probability `P(‖X - x‖ ≤ r)` is bounded by `complexLevyConc X P r`. -/
theorem measureReal_norm_sub_le_complexLevyConc {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ)
    (P : Measure Ω) [IsFiniteMeasure P] (r : ℝ) (x : ℂ) :
    P.real {ω | ‖X ω - x‖ ≤ r} ≤ complexLevyConc X P r := by
  rw [complexLevyConc_def]
  exact le_ciSup (f := fun y ↦ P.real {ω | ‖X ω - y‖ ≤ r})
    ⟨P.real Set.univ, Set.forall_mem_range.mpr fun _ ↦ measureReal_mono (Set.subset_univ _)⟩ x

/-- Pointwise upper bound criterion for `complexLevyConc X P r`. -/
theorem complexLevyConc_le_of_forall {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℂ} {P : Measure Ω}
    {r b : ℝ} (h : ∀ x : ℂ, P.real {ω | ‖X ω - x‖ ≤ r} ≤ b) :
    complexLevyConc X P r ≤ b :=
  ciSup_le h

/-- `complexLevyConc X P r` is monotone in the radius `r`. -/
theorem complexLevyConc_mono {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ) (P : Measure Ω)
    [IsFiniteMeasure P] {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    complexLevyConc X P r₁ ≤ complexLevyConc X P r₂ :=
  complexLevyConc_le_of_forall fun x ↦
    (measureReal_mono fun _ hω ↦ le_trans hω hr).trans
      (measureReal_norm_sub_le_complexLevyConc X P r₂ x)

/-- For negative radius `r < 0`, `complexLevyConc X P r = 0`. -/
theorem complexLevyConc_eq_zero_of_neg {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ) (P : Measure Ω)
    {r : ℝ} (hr : r < 0) :
    complexLevyConc X P r = 0 := by
  have hempty (x : ℂ) : {ω | ‖X ω - x‖ ≤ r} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hr.trans_le (norm_nonneg _)
  simp_rw [complexLevyConc_def, hempty]; simp

/-- Nonzero complex scaling rescales the radius of `complexLevyConc` by `‖c‖⁻¹`. -/
theorem complexLevyConc_const_mul {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ) (P : Measure Ω)
    {c : ℂ} (hc : c ≠ 0) (r : ℝ) :
    complexLevyConc (fun ω ↦ c * X ω) P r = complexLevyConc X P (r / ‖c‖) := by
  have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hset (x : ℂ) : {ω | ‖c * X ω - x‖ ≤ r} = {ω | ‖X ω - c⁻¹ * x‖ ≤ r / ‖c‖} := by
    ext ω
    have hmul : c * X ω - x = c * (X ω - c⁻¹ * x) := by rw [mul_sub, mul_inv_cancel_left₀ hc]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmul, norm_mul, le_div_iff₀ hnorm, mul_comm]
  simp_rw [complexLevyConc_def, hset]
  exact (Equiv.mulLeft₀ c⁻¹ (inv_ne_zero hc)).iSup_comp
    (g := fun y ↦ P.real {ω | ‖X ω - y‖ ≤ r / ‖c‖})

private lemma measureReal_add_indep_le_complex {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → α}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    {S : Set (α × α)} (hS : MeasurableSet S) {b : ℝ} (hb : 0 ≤ b)
    (hsec : ∀ y : α, P.real {ω | (X ω, y) ∈ S} ≤ b) :
    P.real {ω | (X ω, Y ω) ∈ S} ≤ b := by
  have hpre : {ω | (X ω, Y ω) ∈ S} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S := rfl
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hmeas_eq : P {ω | (X ω, Y ω) ∈ S} = ((P.map X).prod (P.map Y)) S := by
    rw [hpre, ← Measure.map_apply (hX.prodMk hY) hS, hmap]
  have hle : ((P.map X).prod (P.map Y)) S ≤ ENNReal.ofReal b := by
    rw [Measure.prod_apply_symm hS]
    calc ∫⁻ y, (P.map X) ((fun x ↦ (x, y)) ⁻¹' S) ∂(P.map Y)
        ≤ ∫⁻ _, ENNReal.ofReal b ∂(P.map Y) := by
          refine lintegral_mono fun y ↦ ?_
          rw [Measure.map_apply hX (hS.preimage measurable_prodMk_right),
            ← ENNReal.ofReal_toReal (measure_ne_top P _)]
          exact ENNReal.ofReal_le_ofReal (hsec y)
      _ = ENNReal.ofReal b := by simp
  rw [measureReal_def, hmeas_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hb)

/-- Adding an independent complex random variable cannot increase `complexLevyConc`. -/
theorem complexLevyConc_add_indep_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℂ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (r : ℝ) :
    complexLevyConc (fun ω ↦ X ω + Y ω) P r ≤ complexLevyConc X P r := by
  refine complexLevyConc_le_of_forall fun z ↦ ?_
  let S : Set (ℂ × ℂ) := {p | ‖p.1 + p.2 - z‖ ≤ r}
  have hS : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  refine measureReal_add_indep_le_complex hX hY hind hS (complexLevyConc_nonneg X P r) fun y ↦ ?_
  have hshift : {ω | (X ω, y) ∈ S} = {ω | ‖X ω - (z - y)‖ ≤ r} := by
    ext ω; simp only [S, Set.mem_ofPred_eq]
    rw [show X ω + y - z = X ω - (z - y) by ring]
  rw [hshift]
  exact measureReal_norm_sub_le_complexLevyConc X P r (z - y)

/-- Covering inequality for `complexLevyConc`: a ball of radius `R` in `ℂ` can be covered by
`(⌈2 * R / r⌉ + 1)^2` balls of radius `r > 0`. -/
theorem complexLevyConc_le_ceil_sq_mul {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ) (P : Measure Ω)
    [IsFiniteMeasure P] (R : ℝ) {r : ℝ} (hr : 0 < r) :
    complexLevyConc X P R ≤
      ((Nat.ceil (2 * R / r) + 1 : ℕ) : ℝ) ^ 2 * complexLevyConc X P r := by
  by_cases hR : 0 ≤ R
  · refine complexLevyConc_le_of_forall fun x ↦ ?_
    let N : ℕ := Nat.ceil (2 * R / r) + 1
    let grid : Fin N × Fin N → ℂ := fun k ↦
      x + ((-R + ((k.1 : ℝ) + 1 / 2) * r : ℝ) : ℂ) +
        ((-R + ((k.2 : ℝ) + 1 / 2) * r : ℝ) : ℂ) * Complex.I
    have hcover : {ω | ‖X ω - x‖ ≤ R} ⊆ ⋃ k : Fin N × Fin N, {ω | ‖X ω - grid k‖ ≤ r} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      have hre_abs : |(X ω - x).re| ≤ R := (Complex.abs_re_le_norm _).trans hω
      have him_abs : |(X ω - x).im| ≤ R := (Complex.abs_im_le_norm _).trans hω
      have hidx : ∀ u : ℝ, |u| ≤ R → ∃ k : Fin N, |u - (-R + ((k : ℝ) + 1 / 2) * r)| ≤ r / 2 := by
        intro u hu
        obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu
        let t : ℝ := (u + R) / r
        have ht_nn : 0 ≤ t := div_nonneg (by linarith) hr.le
        have ht_le : t ≤ 2 * R / r := div_le_div_of_nonneg_right (by linarith) hr.le
        let k0 : ℕ := Nat.floor t
        have hk0_lt : k0 < N := by
          have h1 : k0 ≤ Nat.ceil (2 * R / r) :=
            Nat.floor_le_ceil _ |>.trans (Nat.ceil_mono ht_le)
          omega
        refine ⟨⟨k0, hk0_lt⟩, ?_⟩
        have hk_lo : (k0 : ℝ) ≤ t := Nat.floor_le ht_nn
        have hk_hi : t < (k0 : ℝ) + 1 := Nat.lt_floor_add_one t
        have h1 : (k0 : ℝ) * r ≤ u + R := by
          have := mul_le_mul_of_nonneg_right hk_lo hr.le
          rwa [div_mul_cancel₀ _ hr.ne'] at this
        have h2 : u + R < ((k0 : ℝ) + 1) * r := by
          have := mul_lt_mul_of_pos_right hk_hi hr
          rwa [div_mul_cancel₀ _ hr.ne'] at this
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨k1, hk1⟩ := hidx (X ω - x).re hre_abs
      obtain ⟨k2, hk2⟩ := hidx (X ω - x).im him_abs
      refine Set.mem_iUnion.mpr ⟨(k1, k2), ?_⟩
      simp only [Set.mem_ofPred_eq, grid]
      have hdiff : X ω - (x + ((-R + ((k1 : ℝ) + 1 / 2) * r : ℝ) : ℂ) +
          ((-R + ((k2 : ℝ) + 1 / 2) * r : ℝ) : ℂ) * Complex.I) =
          ((X ω - x).re - (-R + ((k1 : ℝ) + 1 / 2) * r) : ℝ) +
          ((X ω - x).im - (-R + ((k2 : ℝ) + 1 / 2) * r) : ℝ) * Complex.I := by
        apply Complex.ext <;> simp <;> ring
      have hsq_le : ‖X ω - grid (k1, k2)‖ ^ 2 ≤ r ^ 2 := by
        rw [show X ω - grid (k1, k2) = _ from hdiff, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        have hsq1 : ((X ω - x).re - (-R + ((k1 : ℝ) + 1 / 2) * r)) ^ 2 ≤ (r / 2) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hk1 2
        have hsq2 : ((X ω - x).im - (-R + ((k2 : ℝ) + 1 / 2) * r)) ^ 2 ≤ (r / 2) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hk2 2
        nlinarith [sq_nonneg r]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).mp hsq_le
    have hmeas_union : P.real {ω | ‖X ω - x‖ ≤ R} ≤
        ∑ k : Fin N × Fin N, P.real {ω | ‖X ω - grid k‖ ≤ r} :=
      (measureReal_mono hcover).trans (measureReal_iUnion_fintype_le _)
    have hterm : ∀ k : Fin N × Fin N,
        P.real {ω | ‖X ω - grid k‖ ≤ r} ≤ complexLevyConc X P r :=
      fun k ↦ measureReal_norm_sub_le_complexLevyConc X P r (grid k)
    calc P.real {ω | ‖X ω - x‖ ≤ R}
        ≤ ∑ _k : Fin N × Fin N, complexLevyConc X P r :=
          hmeas_union.trans (Finset.sum_le_sum fun k _ ↦ hterm k)
      _ = ((N : ℝ) ^ 2) * complexLevyConc X P r := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, sq]
  · rw [complexLevyConc_eq_zero_of_neg X P (lt_of_not_ge hR)]
    exact mul_nonneg (sq_nonneg _) (complexLevyConc_nonneg X P r)

/-- Coarse covering inequality for `R ≥ r > 0`: `complexLevyConc X P R ≤ (4 * R / r)^2 *
complexLevyConc X P r`. -/
theorem complexLevyConc_le_sixteen_mul_sq {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ)
    (P : Measure Ω) [IsFiniteMeasure P] {R r : ℝ} (hRr : r ≤ R) (hr : 0 < r) :
    complexLevyConc X P R ≤ 16 * (R / r) ^ 2 * complexLevyConc X P r := by
  have hceil : ((Nat.ceil (2 * R / r) + 1 : ℕ) : ℝ) ≤ 4 * (R / r) := by
    have h1 : 1 ≤ R / r := (one_le_div hr).mpr hRr
    have hR : 0 ≤ R := hr.le.trans hRr
    have hlt : (Nat.ceil (2 * R / r) : ℝ) < 2 * R / r + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [mul_div_assoc] at hlt ⊢
    push_cast
    linarith
  have hpow : ((Nat.ceil (2 * R / r) + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (R / r) ^ 2 := by
    have hR : 0 ≤ R := hr.le.trans hRr
    have := pow_le_pow_left₀ (by positivity) hceil 2
    linarith
  refine (complexLevyConc_le_ceil_sq_mul X P R hr).trans ?_
  exact mul_le_mul_of_nonneg_right hpow (complexLevyConc_nonneg X P r)

/-- Conditioning inequality for `complexLevyConc`:
`P.real 𝒢 * complexLevyConc X (P[|𝒢]) r ≤ complexLevyConc X P r`. -/
theorem complexLevyConc_ge_cond_mul {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ)
    (P : Measure Ω) [IsFiniteMeasure P] (𝒢 : Set Ω) (r : ℝ) :
    P.real 𝒢 * complexLevyConc X (P[|𝒢]) r ≤ complexLevyConc X P r := by
  by_cases hG0 : P 𝒢 = 0
  · have hG0' : P.real 𝒢 = 0 := by simp [measureReal_def, hG0]
    rw [hG0', zero_mul]
    exact complexLevyConc_nonneg X P r
  · have hGne : P 𝒢 ≠ ⊤ := measure_ne_top P 𝒢
    have hGpos : 0 < (P 𝒢).toReal := ENNReal.toReal_pos hG0 hGne
    have hGpos' : 0 < P.real 𝒢 := hGpos
    rw [mul_comm, ← le_div_iff₀ hGpos']
    refine complexLevyConc_le_of_forall fun x ↦ ?_
    rw [le_div_iff₀ hGpos', mul_comm]
    let s : Set Ω := {ω | ‖X ω - x‖ ≤ r}
    have hcond_eq : P.real 𝒢 * (P[|𝒢]).real s = (P.restrict 𝒢).real s := by
      rw [measureReal_def, measureReal_def, measureReal_def, ProbabilityTheory.cond, smul_apply,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
        mul_inv_cancel₀ hGpos.ne', one_mul]
    rw [hcond_eq]
    have hle : (P.restrict 𝒢).real s ≤ P.real s := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top P s) (Measure.restrict_apply_le 𝒢 s)
    exact hle.trans (measureReal_norm_sub_le_complexLevyConc X P r x)

/-- `vecLevyConc v ξ P r` is always nonnegative. -/
theorem vecLevyConc_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (v : Fin n → ℂ)
    (ξ : Fin n → Ω → ℂ) (P : Measure Ω) (r : ℝ) : 0 ≤ vecLevyConc v ξ P r :=
  complexLevyConc_nonneg _ P r

/-- For a probability measure `P`, `vecLevyConc v ξ P r ≤ 1`. -/
theorem vecLevyConc_le_one {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (v : Fin n → ℂ)
    (ξ : Fin n → Ω → ℂ) (P : Measure Ω) [IsProbabilityMeasure P] (r : ℝ) :
    vecLevyConc v ξ P r ≤ 1 :=
  complexLevyConc_le_one _ P r

/-- `vecLevyConc v ξ P r` is monotone in the radius `r`. -/
theorem vecLevyConc_mono {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (v : Fin n → ℂ)
    (ξ : Fin n → Ω → ℂ) (P : Measure Ω) [IsFiniteMeasure P] {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    vecLevyConc v ξ P r₁ ≤ vecLevyConc v ξ P r₂ :=
  complexLevyConc_mono _ P hr

/-- Nonzero complex scalar multiplication rescales `vecLevyConc` by `‖c‖⁻¹`. -/
theorem vecLevyConc_smul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (v : Fin n → ℂ)
    (ξ : Fin n → Ω → ℂ) (P : Measure Ω) {c : ℂ} (hc : c ≠ 0) (r : ℝ) :
    vecLevyConc (c • v) ξ P r = vecLevyConc v ξ P (r / ‖c‖) := by
  have hfn : (fun ω ↦ ∑ i, (c • v) i * ξ i ω) = fun ω ↦ c * ∑ i, v i * ξ i ω := by
    ext ω
    simp [Finset.mul_sum, mul_assoc]
  rw [vecLevyConc_def, hfn, complexLevyConc_const_mul _ P hc r, vecLevyConc_def]

/-- Conditioning inequality for `vecLevyConc`:
`P.real 𝒢 * vecLevyConc v ξ (P[|𝒢]) r ≤ vecLevyConc v ξ P r`. -/
theorem vecLevyConc_ge_cond_mul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (v : Fin n → ℂ)
    (ξ : Fin n → Ω → ℂ) (P : Measure Ω) [IsFiniteMeasure P] (𝒢 : Set Ω) (r : ℝ) :
    P.real 𝒢 * vecLevyConc v ξ (P[|𝒢]) r ≤ vecLevyConc v ξ P r :=
  complexLevyConc_ge_cond_mul _ P 𝒢 r

/-- Coarse covering inequality for `vecLevyConc`: for `0 < r ≤ R`,
`vecLevyConc v ξ P R ≤ 16 * (R / r)^2 * vecLevyConc v ξ P r`. -/
theorem vecLevyConc_le_sixteen_mul_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (v : Fin n → ℂ)
    (ξ : Fin n → Ω → ℂ) (P : Measure Ω) [IsFiniteMeasure P] {R r : ℝ} (hRr : r ≤ R)
    (hr : 0 < r) :
    vecLevyConc v ξ P R ≤ 16 * (R / r) ^ 2 * vecLevyConc v ξ P r :=
  complexLevyConc_le_sixteen_mul_sq _ P hRr hr

/-- When `ξ` has mutually independent coordinates each with law `μ`, `vecLevyConc v ξ P r` equals
`lawLevyConc v μ r`. -/
theorem vecLevyConc_eq_lawLevyConc {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (v : Fin n → ℂ)
    {ξ : Fin n → Ω → ℂ} {μ : Measure ℂ} {P : Measure Ω}
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) μ P)
    (r : ℝ) :
    vecLevyConc v ξ P r = lawLevyConc v μ r := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hpi : P.map (fun ω i ↦ ξ i ω) = Measure.pi fun _ : Fin n ↦ μ := by
    rw [hind.map_fun_eq_pi_map fun i ↦ (hmeas i).aemeasurable]
    congr 1; funext i; exact (hlaw i).map_eq
  have hmeas_vec : Measurable fun ω i ↦ ξ i ω := measurable_pi_iff.mpr hmeas
  rw [vecLevyConc_def, lawLevyConc_def, complexLevyConc_def, complexLevyConc_def]
  congr 1
  funext x
  let S : Set (Fin n → ℂ) := {w | ‖∑ i, v i * w i - x‖ ≤ r}
  have hS : MeasurableSet S := by
    have hcont : Continuous fun w : Fin n → ℂ ↦ ‖∑ i, v i * w i - x‖ := by fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have hpre : {ω | ‖∑ i, v i * ξ i ω - x‖ ≤ r} = (fun ω i ↦ ξ i ω) ⁻¹' S := rfl
  rw [measureReal_def, measureReal_def, hpre, ← Measure.map_apply hmeas_vec hS, hpi]

/-- Restricting a vector `v` to a subset `T` of coordinates (setting entries outside `T` to zero)
cannot decrease `vecLevyConc` when the entries `ξ` are mutually independent. -/
theorem vecLevyConc_le_restrict {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (v : Fin n → ℂ)
    {ξ : Fin n → Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) (T : Finset (Fin n)) (r : ℝ) :
    vecLevyConc v ξ P r ≤ vecLevyConc (fun i ↦ if i ∈ T then v i else 0) ξ P r := by
  let X : Ω → ℂ := fun ω ↦ ∑ i ∈ T, v i * ξ i ω
  let Y : Ω → ℂ := fun ω ↦ ∑ i ∈ Tᶜ, v i * ξ i ω
  have hX_meas : Measurable X := Finset.measurable_sum _ fun i _ ↦ (hmeas i).const_mul _
  have hY_meas : Measurable Y := Finset.measurable_sum _ fun i _ ↦ (hmeas i).const_mul _
  have hdisj : Disjoint T Tᶜ := disjoint_compl_right
  have hind_XY : IndepFun X Y P := by
    have hsub : IndepFun (fun ω i ↦ if i ∈ T then ξ i ω else 0)
        (fun ω i ↦ if i ∈ Tᶜ then ξ i ω else 0) P := by
      have hind_blocks := hind.indepFun_finset T Tᶜ hdisj hmeas
      let fT : (↥T → ℂ) → (Fin n → ℂ) := fun w i ↦ if h : i ∈ T then w ⟨i, h⟩ else 0
      let fTc : (↥(Tᶜ : Finset (Fin n)) → ℂ) → (Fin n → ℂ) :=
        fun w i ↦ if h : i ∈ Tᶜ then w ⟨i, h⟩ else 0
      have hfT : Measurable fT := measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i ∈ T <;> simp [fT, hi, measurable_pi_apply]
      have hfTc : Measurable fTc := measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i ∈ Tᶜ
        · simp only [fTc, hi, ↓reduceDIte]
          exact measurable_pi_apply (⟨i, hi⟩ : ↥(Tᶜ : Finset (Fin n)))
        · simp only [fTc, hi, ↓reduceDIte]
          exact measurable_const
      exact hind_blocks.comp hfT hfTc
    have hfX : Measurable (fun w : Fin n → ℂ ↦ ∑ i ∈ T, v i * w i) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _
    have hfY : Measurable (fun w : Fin n → ℂ ↦ ∑ i ∈ Tᶜ, v i * w i) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _
    have hX_eq : X = (fun w : Fin n → ℂ ↦ ∑ i ∈ T, v i * w i) ∘
        (fun ω i ↦ if i ∈ T then ξ i ω else 0) := by
      ext ω; simp only [Function.comp_apply, X]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    have hY_eq : Y = (fun w : Fin n → ℂ ↦ ∑ i ∈ Tᶜ, v i * w i) ∘
        (fun ω i ↦ if i ∈ Tᶜ then ξ i ω else 0) := by
      ext ω; simp only [Function.comp_apply, Y]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    rw [hX_eq, hY_eq]
    exact hsub.comp hfX hfY
  have hsum : (fun ω ↦ ∑ i, v i * ξ i ω) = fun ω ↦ X ω + Y ω := by
    ext ω
    simp only [X, Y, ← Finset.sum_union hdisj, Finset.union_compl]
  have hrest : (fun ω ↦ ∑ i, (if i ∈ T then v i else 0) * ξ i ω) = X := by
    ext ω
    simp only [X, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [vecLevyConc_def, vecLevyConc_def, hsum, hrest]
  exact complexLevyConc_add_indep_le hX_meas hY_meas hind_XY r

/-- `lawLevyConc v μ r` is always nonnegative. -/
theorem lawLevyConc_nonneg {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (r : ℝ) :
    0 ≤ lawLevyConc v μ r :=
  vecLevyConc_nonneg v _ _ r

/-- For a probability measure `μ`, `lawLevyConc v μ r ≤ 1`. -/
theorem lawLevyConc_le_one {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (r : ℝ) :
    lawLevyConc v μ r ≤ 1 :=
  vecLevyConc_le_one v _ _ r

/-- `lawLevyConc v μ r` is monotone in `r`. -/
theorem lawLevyConc_mono {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    lawLevyConc v μ r₁ ≤ lawLevyConc v μ r₂ :=
  vecLevyConc_mono v _ _ hr

/-- Nonzero complex scaling rescales the radius of `lawLevyConc` by `‖c‖⁻¹`. -/
theorem lawLevyConc_smul {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) {c : ℂ} (hc : c ≠ 0) (r : ℝ) :
    lawLevyConc (c • v) μ r = lawLevyConc v μ (r / ‖c‖) :=
  vecLevyConc_smul v _ _ hc r

/-- Multiplication by `i` preserves `lawLevyConc`. -/
@[simp, grind =]
theorem lawLevyConc_I_smul {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (r : ℝ) :
    lawLevyConc (Complex.I • v) μ r = lawLevyConc v μ r := by
  rw [lawLevyConc_smul v μ Complex.I_ne_zero, Complex.norm_I, div_one]

/-- Restricting a vector `v` to a subset `T` of coordinates (zero outside `T`) cannot decrease
`lawLevyConc`. -/
theorem lawLevyConc_le_restrict {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (T : Finset (Fin n)) (r : ℝ) :
    lawLevyConc v μ r ≤ lawLevyConc (fun i ↦ if i ∈ T then v i else 0) μ r := by
  have hind : iIndepFun (fun (i : Fin n) (ω : Fin n → ℂ) ↦ ω i) (Measure.pi fun _ ↦ μ) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  exact vecLevyConc_le_restrict v (fun i ↦ measurable_pi_apply i) hind T r

/-- Coarse covering inequality for `lawLevyConc`: for `0 < r ≤ R`,
`lawLevyConc v μ R ≤ 16 * (R / r)^2 * lawLevyConc v μ r`. -/
theorem lawLevyConc_le_sixteen_mul_sq {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] {R r : ℝ} (hRr : r ≤ R) (hr : 0 < r) :
    lawLevyConc v μ R ≤ 16 * (R / r) ^ 2 * lawLevyConc v μ r :=
  vecLevyConc_le_sixteen_mul_sq v _ _ hRr hr

/-- Covering inequality for `lawLevyConc`: for `R : ℝ` and `r > 0`,
`lawLevyConc v μ R ≤ (⌈2 * R / r⌉ + 1)^2 * lawLevyConc v μ r`. -/
theorem lawLevyConc_le_ceil_sq_mul {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (R : ℝ) {r : ℝ} (hr : 0 < r) :
    lawLevyConc v μ R ≤ ((Nat.ceil (2 * R / r) + 1 : ℕ) : ℝ) ^ 2 * lawLevyConc v μ r :=
  complexLevyConc_le_ceil_sq_mul _ _ R hr

end ComplexLevyConc

/-! ### 6. Subgaussian complex laws and sparse/compressible/incompressible vectors -/

section SubgaussianAndVectors

/-- A complex probability law `μ` is `C`-subgaussian (`C > 0`) if
`μ({z | |z| > t}) ≤ 2 exp(-t^2 / C^2)` for all `t > 0`. -/
def IsSubgaussianComplexLaw (μ : Measure ℂ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ t : ℝ, 0 < t → μ.real {z : ℂ | t < ‖z‖} ≤ 2 * Real.exp (-t ^ 2 / C ^ 2)

/-- Definitional expansion of `IsSubgaussianComplexLaw`. -/
theorem isSubgaussianComplexLaw_def (μ : Measure ℂ) (C : ℝ) :
    IsSubgaussianComplexLaw μ C ↔
      0 < C ∧ ∀ t : ℝ, 0 < t → μ.real {z : ℂ | t < ‖z‖} ≤ 2 * Real.exp (-t ^ 2 / C ^ 2) :=
  Iff.rfl

@[simp, grind =]
theorem isSubgaussianComplexLaw_iff {μ : Measure ℂ} {C : ℝ} :
    IsSubgaussianComplexLaw μ C ↔
      0 < C ∧ ∀ t : ℝ, 0 < t → μ.real {z : ℂ | t < ‖z‖} ≤ 2 * Real.exp (-t ^ 2 / C ^ 2) :=
  Iff.rfl

/-- Positivity of the subgaussian constant `C`. -/
theorem IsSubgaussianComplexLaw.pos {μ : Measure ℂ} {C : ℝ}
    (h : IsSubgaussianComplexLaw μ C) : 0 < C := h.1

/-- Tail bound of a `C`-subgaussian complex law for any `t > 0`. -/
theorem IsSubgaussianComplexLaw.tail_le {μ : Measure ℂ} {C : ℝ}
    (h : IsSubgaussianComplexLaw μ C) {t : ℝ} (ht : 0 < t) :
    μ.real {z : ℂ | t < ‖z‖} ≤ 2 * Real.exp (-t ^ 2 / C ^ 2) :=
  h.2 t ht

/-- A vector `x : Fin n → ℂ` is `δ₁`-sparse if at most `δ₁` coordinates are nonzero. -/
def complexSparseVectors (n : ℕ) (δ₁ : ℝ) : Set (Fin n → ℂ) :=
  {x | ((Finset.univ.filter fun i ↦ x i ≠ 0).card : ℝ) ≤ δ₁}

/-- Definitional expansion of `complexSparseVectors`. -/
theorem complexSparseVectors_def (n : ℕ) (δ₁ : ℝ) :
    complexSparseVectors n δ₁ = {x | ((Finset.univ.filter fun i ↦ x i ≠ 0).card : ℝ) ≤ δ₁} := by
  rfl

@[simp, grind =]
theorem mem_complexSparseVectors {n : ℕ} {δ₁ : ℝ} {x : Fin n → ℂ} :
    x ∈ complexSparseVectors n δ₁ ↔
      ((Finset.univ.filter fun i ↦ x i ≠ 0).card : ℝ) ≤ δ₁ :=
  Iff.rfl

/-- A unit vector `x : Fin n → ℂ` (`‖x‖₂ = 1`) is `(δ₁, δ₂)`-compressible if it lies within
Euclidean distance `δ₂` of `complexSparseVectors n δ₁`. -/
def complexCompressibleVectors (n : ℕ) (δ₁ δ₂ : ℝ) : Set (Fin n → ℂ) :=
  {x | ‖WithLp.toLp 2 x‖ = 1 ∧ ∃ y ∈ complexSparseVectors n δ₁, ‖WithLp.toLp 2 (x - y)‖ ≤ δ₂}

/-- Definitional expansion of `complexCompressibleVectors`. -/
theorem complexCompressibleVectors_def (n : ℕ) (δ₁ δ₂ : ℝ) :
    complexCompressibleVectors n δ₁ δ₂ =
      {x | ‖WithLp.toLp 2 x‖ = 1 ∧
        ∃ y ∈ complexSparseVectors n δ₁, ‖WithLp.toLp 2 (x - y)‖ ≤ δ₂} := by
  rfl

@[simp, grind =]
theorem mem_complexCompressibleVectors {n : ℕ} {δ₁ δ₂ : ℝ} {x : Fin n → ℂ} :
    x ∈ complexCompressibleVectors n δ₁ δ₂ ↔
      ‖WithLp.toLp 2 x‖ = 1 ∧
        ∃ y ∈ complexSparseVectors n δ₁, ‖WithLp.toLp 2 (x - y)‖ ≤ δ₂ :=
  Iff.rfl

/-- A unit vector `x : Fin n → ℂ` (`‖x‖₂ = 1`) is `(δ₁, δ₂)`-incompressible if it is not
`(δ₁, δ₂)`-compressible. -/
def complexIncompressibleVectors (n : ℕ) (δ₁ δ₂ : ℝ) : Set (Fin n → ℂ) :=
  {x | ‖WithLp.toLp 2 x‖ = 1 ∧ x ∉ complexCompressibleVectors n δ₁ δ₂}

/-- Definitional expansion of `complexIncompressibleVectors`. -/
theorem complexIncompressibleVectors_def (n : ℕ) (δ₁ δ₂ : ℝ) :
    complexIncompressibleVectors n δ₁ δ₂ =
      {x | ‖WithLp.toLp 2 x‖ = 1 ∧ x ∉ complexCompressibleVectors n δ₁ δ₂} := by
  rfl

@[simp, grind =]
theorem mem_complexIncompressibleVectors {n : ℕ} {δ₁ δ₂ : ℝ} {x : Fin n → ℂ} :
    x ∈ complexIncompressibleVectors n δ₁ δ₂ ↔
      ‖WithLp.toLp 2 x‖ = 1 ∧ x ∉ complexCompressibleVectors n δ₁ δ₂ :=
  Iff.rfl

/-- Coordinate lower bound for incompressible vectors: if `x` is `(δ₁, δ₂)`-incompressible
(`0 < δ₂`) and `J` is any coordinate subset of size at most `δ₁`, then there exists `j ∉ J`
with `‖x j‖ ≥ δ₂ / √n`. -/
theorem exists_not_mem_of_mem_complexIncompressibleVectors {n : ℕ} {δ₁ δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    {x : Fin n → ℂ} (hx : x ∈ complexIncompressibleVectors n δ₁ δ₂) {J : Finset (Fin n)}
    (hJ : (J.card : ℝ) ≤ δ₁) :
    ∃ j ∉ J, δ₂ / Real.sqrt n ≤ ‖x j‖ := by
  have hn : 0 < n := by
    by_contra hn0
    have : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst this
    have hnorm0 : ‖WithLp.toLp 2 x‖ = 0 := by simp [EuclideanSpace.norm_eq]
    linarith [hx.1]
  let y : Fin n → ℂ := fun i ↦ if i ∈ J then x i else 0
  have hy_sparse : y ∈ complexSparseVectors n δ₁ := by
    rw [mem_complexSparseVectors]
    have hsub : (Finset.univ.filter fun i ↦ y i ≠ 0) ⊆ J := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, y] at hi
      by_contra hiJ
      exact hi (by simp [hiJ])
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hJ
  have hgt : δ₂ < ‖WithLp.toLp 2 (x - y)‖ := by
    by_contra hle
    push Not at hle
    exact hx.2 ⟨hx.1, y, hy_sparse, hle⟩
  by_contra hall
  push Not at hall
  have hsq_sum : ‖WithLp.toLp 2 (x - y)‖ ^ 2 < δ₂ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin n, ‖(WithLp.toLp 2 (x - y)) i‖ ^ 2 < δ₂ ^ 2 / n ∨
        (WithLp.toLp 2 (x - y)) i = 0 := by
      intro i
      by_cases hiJ : i ∈ J
      · right; simp [y, hiJ]
      · left
        have hi_lt : ‖x i‖ < δ₂ / Real.sqrt n := hall i hiJ
        have hsq : ‖x i‖ ^ 2 < (δ₂ / Real.sqrt n) ^ 2 :=
          pow_lt_pow_left₀ hi_lt (norm_nonneg _) two_ne_zero
        have hsqrt_sq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
        rw [div_pow, hsqrt_sq] at hsq
        simpa [y, hiJ] using hsq
    have hnonempty : (Finset.univ \ J).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hsub_eq : (WithLp.toLp 2 (x - y)) = 0 := by
        ext i; simp [y, hempty (Finset.mem_univ i)]
      rw [hsub_eq, norm_zero] at hgt
      linarith
    have hsum_sdiff : ∑ i : Fin n, ‖(WithLp.toLp 2 (x - y)) i‖ ^ 2 =
        ∑ i ∈ Finset.univ \ J, ‖x i‖ ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ J)]
      have hzero : ∑ i ∈ J, ‖(WithLp.toLp 2 (x - y)) i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [y, hi]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
      simp [y, hiJ]
    rw [hsum_sdiff]
    have hlt_each : ∀ i ∈ Finset.univ \ J, ‖x i‖ ^ 2 < δ₂ ^ 2 / n := by
      intro i hi
      have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
      have hi_lt : ‖x i‖ < δ₂ / Real.sqrt n := hall i hiJ
      have hsq : ‖x i‖ ^ 2 < (δ₂ / Real.sqrt n) ^ 2 :=
        pow_lt_pow_left₀ hi_lt (norm_nonneg _) two_ne_zero
      rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    calc ∑ i ∈ Finset.univ \ J, ‖x i‖ ^ 2
        < ∑ _i ∈ Finset.univ \ J, (δ₂ ^ 2 / n) :=
          Finset.sum_lt_sum_of_nonempty hnonempty hlt_each
      _ = ((Finset.univ \ J).card : ℝ) * (δ₂ ^ 2 / n) := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (δ₂ ^ 2 / n) := by
          gcongr
          exact_mod_cast (Finset.card_le_univ (Finset.univ \ J)).trans_eq (Fintype.card_fin n)
      _ = δ₂ ^ 2 := by field_simp
  have hgt_sq : δ₂ ^ 2 < ‖WithLp.toLp 2 (x - y)‖ ^ 2 :=
    pow_lt_pow_left₀ hgt hδ₂.le two_ne_zero
  linarith

end SubgaussianAndVectors

/-! ### 7. Matrix singular values and transpose / adjoint invariance -/

section MatrixSingularValues

/-- Variational upper characterization of `Matrix.minSingularValue`: for `n > 0`,
`A.minSingularValue ≤ η` iff there exists a unit vector `v : Fin n → ℂ` (`‖v‖₂ = 1`) with
`‖A v‖₂ ≤ η`. -/
theorem minSingularValue_le_iff_exists_unit {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ)
    {η : ℝ} :
    A.minSingularValue ≤ η ↔
      ∃ v : Fin n → ℂ, ‖WithLp.toLp 2 v‖ = 1 ∧ ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ η := by
  constructor
  · intro hle
    let i_last : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
      ⟨n - 1, by rw [finrank_euclideanSpace_fin]; exact Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    let v_euc := A.toEuclideanLin.rightSingularBasis i_last
    refine ⟨v_euc.ofLp, ?_, ?_⟩
    · rw [WithLp.toLp_ofLp]
      exact A.toEuclideanLin.rightSingularBasis.norm_eq_one i_last
    · have hnorm : ‖A.toEuclideanLin v_euc‖ = A.minSingularValue := by
        rw [A.toEuclideanLin.norm_apply_rightSingularBasis i_last, Matrix.minSingularValue_def,
          Fintype.card_fin]
      rw [← Matrix.toLpLin_apply]
      exact hnorm.trans_le hle
  · rintro ⟨v, hv1, hvA⟩
    have hcoerc := A.minSingularValue_mul_norm_le (WithLp.toLp 2 v)
    rw [hv1, mul_one] at hcoerc
    exact hcoerc.trans (by simpa [Matrix.toLpLin_apply] using hvA)

/-- Conjugate transpose preserves `Matrix.minSingularValue` on square matrices. -/
@[simp, grind =]
theorem minSingularValue_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Aᴴ.minSingularValue = A.minSingularValue := by
  rw [Matrix.minSingularValue_def, Matrix.minSingularValue_def,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

private lemma norm_transpose_mulVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin m → ℂ) :
    ‖WithLp.toLp 2 (Aᵀ *ᵥ x)‖ = ‖WithLp.toLp 2 (Aᴴ *ᵥ (fun i ↦ star (x i)))‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry : (Aᵀ *ᵥ x) i = star ((Aᴴ *ᵥ (fun j ↦ star (x j))) i) := by
    simp [Matrix.mulVec, dotProduct]
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, hentry, norm_star]

private lemma norm_star_pi_eq {m : ℕ} (x : Fin m → ℂ) :
    ‖WithLp.toLp 2 (fun i ↦ star (x i))‖ = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Transpose preserves `Matrix.minSingularValue` on square matrices. -/
@[simp, grind =]
theorem minSingularValue_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Aᵀ.minSingularValue = A.minSingularValue := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    have hle1 : Aᴴ.minSingularValue ≤ Aᵀ.minSingularValue := by
      rw [minSingularValue_le_iff_exists_unit]
      obtain ⟨v, hv1, hvA⟩ := (minSingularValue_le_iff_exists_unit Aᵀ).mp le_rfl
      refine ⟨fun i ↦ star (v i), ?_, ?_⟩
      · simpa only [norm_star_pi_eq] using hv1
      · simpa only [← norm_transpose_mulVec_eq] using hvA
    have hle2 : Aᵀ.minSingularValue ≤ Aᴴ.minSingularValue := by
      rw [minSingularValue_le_iff_exists_unit]
      obtain ⟨v, hv1, hvA⟩ := (minSingularValue_le_iff_exists_unit Aᴴ).mp le_rfl
      refine ⟨fun i ↦ star (v i), ?_, ?_⟩
      · simpa only [norm_star_pi_eq] using hv1
      · have hrev : (fun i ↦ star (star (v i))) = v := by ext i; simp
        simpa only [norm_transpose_mulVec_eq, hrev] using hvA
    rw [← minSingularValue_conjTranspose A]
    exact le_antisymm hle2 hle1

/-- Conjugate transpose preserves the Euclidean spectral operator norm `‖Aᴴ‖ = ‖A‖`. -/
@[simp, grind =]
theorem l2_opNorm_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖Aᴴ‖ = ‖A‖ := by
  rw [Matrix.l2_opNorm_eq_singularValues_zero, Matrix.l2_opNorm_eq_singularValues_zero,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- Transpose preserves the Euclidean spectral operator norm `‖Aᵀ‖ = ‖A‖`. -/
@[simp, grind =]
theorem l2_opNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖Aᵀ‖ = ‖A‖ := by
  have hnorm_le : ∀ {p q : ℕ} (B C : Matrix (Fin p) (Fin q) ℂ),
      (∀ x : EuclideanSpace ℂ (Fin q), ‖B.toEuclideanLin x‖ ≤ ‖C‖ * ‖x‖) → ‖B‖ ≤ ‖C‖ := by
    intro p q B C hBC
    change ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖C‖
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun x ↦ hBC x
  have hle1 : ‖Aᵀ‖ ≤ ‖Aᴴ‖ := hnorm_le Aᵀ Aᴴ fun x ↦ by
    have h1 : ‖(Aᵀ).toEuclideanLin x‖ =
        ‖(Aᴴ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ star (x i)))‖ :=
      norm_transpose_mulVec_eq A x.ofLp
    have h2 : ‖(Aᴴ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ star (x i)))‖ ≤
        ‖Aᴴ‖ * ‖WithLp.toLp 2 (fun i ↦ star (x i))‖ :=
      (Aᴴ.toEuclideanLin.toContinuousLinearMap).le_opNorm _
    have h3 : ‖WithLp.toLp 2 (fun i ↦ star (x i))‖ = ‖x‖ := norm_star_pi_eq x.ofLp
    calc ‖(Aᵀ).toEuclideanLin x‖
        = ‖(Aᴴ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ star (x i)))‖ := h1
      _ ≤ ‖Aᴴ‖ * ‖WithLp.toLp 2 (fun i ↦ star (x i))‖ := h2
      _ = ‖Aᴴ‖ * ‖x‖ := by rw [h3]
  have hle2 : ‖Aᴴ‖ ≤ ‖Aᵀ‖ := hnorm_le Aᴴ Aᵀ fun x ↦ by
    have hrev : (fun i ↦ star (star (x.ofLp i))) = x.ofLp := by ext i; simp
    have h1 : ‖(Aᴴ).toEuclideanLin x‖ =
        ‖(Aᵀ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ star (x i)))‖ := by
      change ‖WithLp.toLp 2 (Aᴴ *ᵥ x.ofLp)‖ = ‖WithLp.toLp 2 (Aᵀ *ᵥ (fun i ↦ star (x i)))‖
      conv_lhs => rw [← hrev]
      exact (norm_transpose_mulVec_eq A (fun i ↦ star (x i))).symm
    have h2 : ‖(Aᵀ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ star (x i)))‖ ≤
        ‖Aᵀ‖ * ‖WithLp.toLp 2 (fun i ↦ star (x i))‖ :=
      (Aᵀ.toEuclideanLin.toContinuousLinearMap).le_opNorm _
    have h3 : ‖WithLp.toLp 2 (fun i ↦ star (x i))‖ = ‖x‖ := norm_star_pi_eq x.ofLp
    calc ‖(Aᴴ).toEuclideanLin x‖
        = ‖(Aᵀ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ star (x i)))‖ := h1
      _ ≤ ‖Aᵀ‖ * ‖WithLp.toLp 2 (fun i ↦ star (x i))‖ := h2
      _ = ‖Aᵀ‖ * ‖x‖ := by rw [h3]
  rw [← l2_opNorm_conjTranspose A]
  exact le_antisymm hle1 hle2

end MatrixSingularValues

end Papers.arxiv_1908_11255
