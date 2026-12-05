module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Cañulef-Aguilar, Duvan Henao,
   "Hölder estimates for the Neumann problem in a domain with holes and a relation formula
   between the Dirichlet and Neumann problems", arXiv:1906.09110 (v1),
   https://arxiv.org/abs/1906.09110. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HolderNorm
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import TauCeti.Analysis.Holder.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Core Definitions and Geometric Setup for Holed-Domain Neumann Estimates

This module introduces the kernels, integral operators, Hölder seminorms, Green's function
components, and circularly perforated planar domains used throughout the formalization of
Cañulef-Aguilar and Henao (`arXiv:1906.09110`).

## Main declarations

* `Papers.arxiv_1906_09110.planeToComplex`: canonical linear isometry equivalence between
  `EuclideanSpace ℝ (Fin 2)` and `ℂ`.
* `Papers.arxiv_1906_09110.poissonKernelRadial`,
  `Papers.arxiv_1906_09110.conjugatePoissonKernel`,
  `Papers.arxiv_1906_09110.poisson_denom_eq`: the Poisson and conjugate Poisson kernels in
  polar coordinates and their denominator identity.
* `Papers.arxiv_1906_09110.diskDirichletIntegral`,
  `Papers.arxiv_1906_09110.diskNeumannIntegral`,
  `Papers.arxiv_1906_09110.diskConjugateIntegral`,
  `Papers.arxiv_1906_09110.exteriorConjugateConv`,
  `Papers.arxiv_1906_09110.exteriorPoissonConv`: boundary layer and Poisson integral operators on
  the unit circle.
* `Papers.arxiv_1906_09110.supNormOn`, `Papers.arxiv_1906_09110.holderSeminormOn`,
  `Papers.arxiv_1906_09110.holderNormOn`, `Papers.arxiv_1906_09110.c1HolderSeminormOn`,
  `Papers.arxiv_1906_09110.c2HolderSeminormOn`, `Papers.arxiv_1906_09110.IsPeriodicHolder`:
  supremum and Hölder norms and seminorms built over Mathlib's `nnHolderNorm`.
* `Papers.arxiv_1906_09110.sphereInversion`,
  `Papers.arxiv_1906_09110.fundamentalSolution2D`,
  `Papers.arxiv_1906_09110.neumannCorrector`,
  `Papers.arxiv_1906_09110.neumannGreenKernel`: sphere inversion and Neumann Green's function.
* `Papers.arxiv_1906_09110.HoledDomain`,
  `Papers.arxiv_1906_09110.HoledDomain.poincareConstant`,
  `Papers.arxiv_1906_09110.HoledDomain.geomConstantB`,
  `Papers.arxiv_1906_09110.IsNeumannSolution`: the circularly perforated planar domain, its
  Poincaré and geometric constants, and the classical zero-mean Neumann problem.

## Source correspondence

* Section 1.1 (`eq:genericE`, `nec`, `eq:d`, `def_C_P`, `eq:B`)
* Section 1.2 (`kernelp`, `kernelk`, `bvpd`, `bvpn1`, `bvpn2`)
* Section 2 (Hölder norms, sphere inversion `x^*`, fundamental solution `\Phi`, corrector
  `\phi^x`, and Neumann Green's function `G_N`)
* Section 4 (`kernel1`, `PKer`)
* Section 5 (`eq:Omega`, `\Omega'`)

## Formalization notes

* In Section 2 (line 448 of `holder1906.tex`), the Neumann Green's function is printed as
  `G_N(x, y) := \Phi(x) - \phi^x(y)`, whereas Section 5 (Propositions 5.2 and 5.7) uses
  `G_N(x, y) = \Phi(y - x) - \phi^x(y)`. We define `neumannGreenKernel` using
  `fundamentalSolution2D (y - x) - neumannCorrector R x y` so it satisfies the Green's
  representation and boundary identities of Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex InnerProductSpace MeasureTheory Metric Real Set
open scoped NNReal RealInnerProductSpace

/-! ### Canonical Isometry Between `EuclideanSpace ℝ (Fin 2)` and `ℂ` -/

/-- The canonical `ℝ`-linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 2)` with
`ℂ` via `x ↦ x 0 + x 1 * I`. -/
def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := !₂[z.re, z.im]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv z := by
    apply Complex.ext <;> rfl
  map_add' x y := by
    apply Complex.ext <;> rfl
  map_smul' c x := by
    apply Complex.ext <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Complex.sq_norm, Complex.normSq_apply]
    simp [Fin.sum_univ_two, sq]

/-- Evaluation of `planeToComplex` in real and imaginary parts. -/
theorem planeToComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex x = ⟨x 0, x 1⟩ := by
  rw [planeToComplex]; rfl

/-- Evaluation of the inverse `planeToComplex.symm` on a complex number. -/
theorem planeToComplex_symm_apply (z : ℂ) :
    planeToComplex.symm z = !₂[z.re, z.im] := by
  rw [planeToComplex]; rfl

/-- The inner product on `EuclideanSpace ℝ (Fin 2)` matches the real inner product on `ℂ`. -/
theorem inner_planeToComplex (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪planeToComplex x, planeToComplex y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h1 := norm_add_sq_real (planeToComplex x) (planeToComplex y)
  have h2 := norm_add_sq_real x y
  rw [← map_add, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at h1
  linarith

/-! ### Poisson and Conjugate Poisson Kernels -/

/-- The radial Poisson kernel `P_r(φ) = (1 - r^2) / (r^2 + 1 - 2 r cos φ)` from `(1.6)`. -/
def poissonKernelRadial (r φ : ℝ) : ℝ :=
  (1 - r ^ 2) / (r ^ 2 + 1 - 2 * r * Real.cos φ)

/-- Defining formula for `poissonKernelRadial`. -/
theorem poissonKernelRadial_def (r φ : ℝ) :
    poissonKernelRadial r φ = (1 - r ^ 2) / (r ^ 2 + 1 - 2 * r * Real.cos φ) := by
  rw [poissonKernelRadial]

/-- The conjugate Poisson kernel `K_r(φ) = (r sin φ) / (r^2 + 1 - 2 r cos φ)` from `(1.7)`. -/
def conjugatePoissonKernel (r φ : ℝ) : ℝ :=
  (r * Real.sin φ) / (r ^ 2 + 1 - 2 * r * Real.cos φ)

/-- Defining formula for `conjugatePoissonKernel`. -/
theorem conjugatePoissonKernel_def (r φ : ℝ) :
    conjugatePoissonKernel r φ = (r * Real.sin φ) / (r ^ 2 + 1 - 2 * r * Real.cos φ) := by
  rw [conjugatePoissonKernel]

/-- Algebraic rewrite of the Poisson denominator as `(r - 1)^2 + 2 r (1 - cos φ)`. -/
theorem poisson_denom_eq (r φ : ℝ) :
    r ^ 2 + 1 - 2 * r * Real.cos φ = (r - 1) ^ 2 + 2 * r * (1 - Real.cos φ) := by
  ring

/-- For `0 ≤ r` and `r ≠ 1`, the Poisson denominator `r^2 + 1 - 2 r cos φ` is strictly positive. -/
theorem poisson_denom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) (φ : ℝ) :
    0 < r ^ 2 + 1 - 2 * r * Real.cos φ := by
  rw [poisson_denom_eq]
  have hsq : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr1)
  have hcos : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
  linarith [mul_nonneg (by positivity : 0 ≤ 2 * r) hcos]

/-- Squared Euclidean distance between `r * exp (I * φ)` and `exp (I * τ)` in `ℂ`. -/
theorem norm_sub_exp_sq (r φ τ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * τ)‖ ^ 2 =
      r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) := by
  rw [mul_comm Complex.I (φ : ℂ), mul_comm Complex.I (τ : ℂ),
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  have h1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have h2 : Real.cos τ ^ 2 + Real.sin τ ^ 2 = 1 := Real.cos_sq_add_sin_sq τ
  rw [Real.cos_sub]
  nlinarith

/-- Identification of `poissonKernelRadial r (τ - φ)` with Mathlib's complex `poissonKernel`
on the unit circle. -/
theorem poissonKernelRadial_eq_poissonKernel (r φ τ : ℝ) :
    poissonKernelRadial r (τ - φ) =
      poissonKernel 0 ((r : ℂ) * Complex.exp (Complex.I * φ)) (Complex.exp (Complex.I * τ)) := by
  rw [poissonKernelRadial_def, poissonKernel_def, sub_zero, sub_zero,
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal, mul_one,
    sq_abs, one_pow, norm_sub_rev, norm_sub_exp_sq]

/-- Symmetry `P_r(-φ) = P_r(φ)`. -/
@[simp]
theorem poissonKernelRadial_neg (r φ : ℝ) :
    poissonKernelRadial r (-φ) = poissonKernelRadial r φ := by
  simp [poissonKernelRadial_def]

/-- Antisymmetry `K_r(-φ) = -K_r(φ)`. -/
@[simp]
theorem conjugatePoissonKernel_neg (r φ : ℝ) :
    conjugatePoissonKernel r (-φ) = -conjugatePoissonKernel r φ := by
  simp [conjugatePoissonKernel_def, neg_div]

/-! ### Disk and Exterior Annulus Integral Operators -/

/-- The Poisson integral on the disk in polar coordinates `(r, φ)` from `(1.8)`. -/
def diskDirichletIntegral (g : ℝ → ℝ) (r φ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi, poissonKernelRadial r (τ - φ) * g τ

/-- Defining formula for `diskDirichletIntegral`. -/
theorem diskDirichletIntegral_def (g : ℝ → ℝ) (r φ : ℝ) :
    diskDirichletIntegral g r φ =
      (2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi, poissonKernelRadial r (τ - φ) * g τ := by
  rw [diskDirichletIntegral]

/-- The logarithmic single-layer Neumann potential on the disk from `(1.9)`. -/
def diskNeumannIntegral (g : ℝ → ℝ) (x : ℂ) : ℝ :=
  -(Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi, Real.log ‖x - Complex.exp (Complex.I * τ)‖ * g τ

/-- Defining formula for `diskNeumannIntegral`. -/
theorem diskNeumannIntegral_def (g : ℝ → ℝ) (x : ℂ) :
    diskNeumannIntegral g x =
      -(Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
        Real.log ‖x - Complex.exp (Complex.I * τ)‖ * g τ := by
  rw [diskNeumannIntegral]

/-- The conjugate Poisson integral `(1 / π) (K_r * g)(φ)` from `(1.10)`. -/
def diskConjugateIntegral (g : ℝ → ℝ) (r φ : ℝ) : ℝ :=
  (Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel r (τ - φ) * g τ

/-- Defining formula for `diskConjugateIntegral`. -/
theorem diskConjugateIntegral_def (g : ℝ → ℝ) (r φ : ℝ) :
    diskConjugateIntegral g r φ =
      (Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel r (τ - φ) * g τ := by
  rw [diskConjugateIntegral]

/-- The shifted conjugate Poisson convolution `ω(r e^{iφ}) = ∫_{-π}^{π} g(τ + φ) K_r(τ) dτ`
defined in `(4.1)`. -/
def exteriorConjugateConv (g : ℝ → ℝ) (r φ : ℝ) : ℝ :=
  ∫ τ in (-Real.pi)..Real.pi, g (τ + φ) * conjugatePoissonKernel r τ

/-- Defining formula for `exteriorConjugateConv`. -/
theorem exteriorConjugateConv_def (g : ℝ → ℝ) (r φ : ℝ) :
    exteriorConjugateConv g r φ =
      ∫ τ in (-Real.pi)..Real.pi, g (τ + φ) * conjugatePoissonKernel r τ := by
  rw [exteriorConjugateConv]

/-- The exterior Poisson convolution
`u(r e^{iφ}) = ((1 - r^2) / (2π)) ∫_{-π}^{π} g(τ) / |x - y|^2 dτ` defined in `(4.2)`. -/
def exteriorPoissonConv (g : ℝ → ℝ) (r φ : ℝ) : ℝ :=
  ((1 - r ^ 2) / (2 * Real.pi)) *
    ∫ τ in (-Real.pi)..Real.pi,
      g τ / ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (τ : ℂ))‖ ^ 2

/-- Defining formula for `exteriorPoissonConv`. -/
theorem exteriorPoissonConv_def (g : ℝ → ℝ) (r φ : ℝ) :
    exteriorPoissonConv g r φ =
      ((1 - r ^ 2) / (2 * Real.pi)) *
        ∫ τ in (-Real.pi)..Real.pi,
          g τ / ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
            Complex.exp (Complex.I * (τ : ℂ))‖ ^ 2 := by
  rw [exteriorPoissonConv]

/-- `exteriorPoissonConv` coincides with `diskDirichletIntegral` for all `r, φ`. -/
theorem exteriorPoissonConv_eq_diskDirichletIntegral (g : ℝ → ℝ) (r φ : ℝ) :
    exteriorPoissonConv g r φ = diskDirichletIntegral g r φ := by
  rw [exteriorPoissonConv_def, diskDirichletIntegral_def]
  have hc : (1 - r ^ 2) / (2 * Real.pi) = (2 * Real.pi)⁻¹ * (1 - r ^ 2) := by ring
  rw [hc, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [norm_sub_exp_sq, poissonKernelRadial_def]
  ring

/-! ### Hölder Seminorms and Norms -/

private theorem holderWith_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : X → Y} (hf : HolderWith C α f) (x y : X) :
    dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ) := by
  have hed := hf x y
  rw [edist_dist, edist_dist] at hed
  have hrpow : ENNReal.ofReal (dist x y) ^ (α : ℝ) = ENNReal.ofReal (dist x y ^ (α : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α)
  rw [hrpow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed

section HolderNorms

/-- The supremum norm `‖f‖_{∞(S)} = sup_{x ∈ S} ‖f x‖` on a subset `S`. -/
def supNormOn {E F : Type*} [Norm F] (f : E → F) (S : Set E) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' S)

/-- Defining formula for `supNormOn`. -/
theorem supNormOn_def {E F : Type*} [Norm F] (f : E → F) (S : Set E) :
    supNormOn f S = sSup ((fun x ↦ ‖f x‖) '' S) := by
  rw [supNormOn]

/-- Pointwise norm bound from `supNormOn` when the image norms are bounded above. -/
theorem norm_le_supNormOn {E F : Type*} [Norm F] {f : E → F} {S : Set E}
    (hbdd : BddAbove ((fun x ↦ ‖f x‖) '' S)) {x : E} (hx : x ∈ S) :
    ‖f x‖ ≤ supNormOn f S := by
  rw [supNormOn_def]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper bound on `supNormOn` from a uniform pointwise norm bound on a nonempty set `S`. -/
theorem supNormOn_le {E F : Type*} [Norm F] {f : E → F} {S : Set E} (hne : S.Nonempty) {M : ℝ}
    (hM : ∀ x ∈ S, ‖f x‖ ≤ M) :
    supNormOn f S ≤ M := by
  rw [supNormOn_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- `supNormOn` is nonnegative whenever `S` is nonempty. -/
theorem supNormOn_nonneg {E F : Type*} [NormedAddCommGroup F] {f : E → F} {S : Set E}
    (hne : S.Nonempty) :
    0 ≤ supNormOn f S := by
  obtain ⟨x, hx⟩ := hne
  by_cases hbdd : BddAbove ((fun y ↦ ‖f y‖) '' S)
  · exact (norm_nonneg (f x)).trans (norm_le_supNormOn hbdd hx)
  · simp [supNormOn_def, Real.sSup_of_not_bddAbove hbdd]

/-- The `α`-Hölder seminorm `[f]_{0,α(S)}` on a subset `S`, defined via Mathlib's
`nnHolderNorm`. -/
def holderSeminormOn {E F : Type*} [PseudoMetricSpace E] [PseudoEMetricSpace F]
    (α : ℝ≥0) (f : E → F) (S : Set E) : ℝ :=
  (nnHolderNorm α (S.domRestrict f) : ℝ)

/-- Defining formula for `holderSeminormOn`. -/
theorem holderSeminormOn_def {E F : Type*} [PseudoMetricSpace E] [PseudoEMetricSpace F]
    (α : ℝ≥0) (f : E → F) (S : Set E) :
    holderSeminormOn α f S = (nnHolderNorm α (S.domRestrict f) : ℝ) := by
  rw [holderSeminormOn]

/-- `holderSeminormOn` is always nonnegative. -/
theorem holderSeminormOn_nonneg {E F : Type*} [PseudoMetricSpace E] [PseudoEMetricSpace F]
    (α : ℝ≥0) (f : E → F) (S : Set E) :
    0 ≤ holderSeminormOn α f S :=
  NNReal.coe_nonneg _

/-- Any `HolderOnWith M.toNNReal α f S` certificate bounds `holderSeminormOn α f S ≤ M`. -/
theorem holderSeminormOn_le_of_holderOnWith {E F : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace F] {α : ℝ≥0} {f : E → F} {S : Set E} {M : ℝ} (hM : 0 ≤ M)
    (hhol : HolderOnWith M.toNNReal α f S) :
    holderSeminormOn α f S ≤ M := by
  have hsub : HolderWith M.toNNReal α (S.domRestrict f) := fun x y ↦ hhol x.1 x.2 y.1 y.2
  have hle : eHolderNorm α (S.domRestrict f) ≤ (M.toNNReal : ENNReal) := hsub.eHolderNorm_le
  have hcoe : nnHolderNorm α (S.domRestrict f) ≤ M.toNNReal :=
    ENNReal.coe_le_coe.mp (coe_nnHolderNorm_le_eHolderNorm.trans hle)
  rw [holderSeminormOn_def]
  exact (NNReal.coe_le_coe.mpr hcoe).trans_eq (Real.coe_toNNReal M hM)

/-- Pointwise Hölder increment bound on `S` from `holderSeminormOn`. -/
theorem dist_le_holderSeminormOn {E F : Type*} [MetricSpace E] [MetricSpace F]
    {α : ℝ≥0} {f : E → F} {S : Set E} (hmem : MemHolder α (S.domRestrict f))
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    dist (f x) (f y) ≤ holderSeminormOn α f S * dist x y ^ (α : ℝ) := by
  rw [holderSeminormOn_def]
  simpa [Subtype.dist_eq] using holderWith_dist_le hmem.holderWith (⟨x, hx⟩ : S) (⟨y, hy⟩ : S)

/-- The `C^{0,α}(S)` norm `‖f‖_{0,α(S)} = ‖f‖_{∞(S)} + [f]_{0,α(S)}`. -/
def holderNormOn {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    (α : ℝ≥0) (f : E → F) (S : Set E) : ℝ :=
  supNormOn f S + holderSeminormOn α f S

/-- Defining formula for `holderNormOn`. -/
theorem holderNormOn_def {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    (α : ℝ≥0) (f : E → F) (S : Set E) :
    holderNormOn α f S = supNormOn f S + holderSeminormOn α f S := by
  rw [holderNormOn]

/-- The `C^{1,α}(S)` gradient Hölder seminorm `[f]_{1,α(S)} = [Df]_{0,α(S)}`. -/
def c1HolderSeminormOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ≥0) (f : E → F) (S : Set E) : ℝ :=
  holderSeminormOn α (fderiv ℝ f) S

/-- Defining formula for `c1HolderSeminormOn`. -/
theorem c1HolderSeminormOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (f : E → F) (S : Set E) :
    c1HolderSeminormOn α f S = holderSeminormOn α (fderiv ℝ f) S := by
  rw [c1HolderSeminormOn]

/-- The `C^{2,α}(S)` Hessian Hölder seminorm `[D^2 f]_{0,α(S)}`. -/
def c2HolderSeminormOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ≥0) (f : E → F) (S : Set E) : ℝ :=
  holderSeminormOn α (iteratedFDeriv ℝ 2 f) S

/-- Defining formula for `c2HolderSeminormOn`. -/
theorem c2HolderSeminormOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (f : E → F) (S : Set E) :
    c2HolderSeminormOn α f S = holderSeminormOn α (iteratedFDeriv ℝ 2 f) S := by
  rw [c2HolderSeminormOn]

end HolderNorms

/-- A `2π`-periodic function on `ℝ` with global `α`-Hölder regularity (`C^{0,α}_{per}`). -/
def IsPeriodicHolder (α : ℝ≥0) (g : ℝ → ℝ) : Prop :=
  Function.Periodic g (2 * Real.pi) ∧ MemHolder α g

/-- Unfolding lemma for `IsPeriodicHolder`. -/
theorem isPeriodicHolder_iff {α : ℝ≥0} {g : ℝ → ℝ} :
    IsPeriodicHolder α g ↔ Function.Periodic g (2 * Real.pi) ∧ MemHolder α g := by
  rw [IsPeriodicHolder]

/-- The global `α`-Hölder seminorm `[g]_{0,α}` of a periodic function on `ℝ`. -/
def periodicHolderSeminorm (α : ℝ≥0) (g : ℝ → ℝ) : ℝ :=
  (nnHolderNorm α g : ℝ)

/-- Defining formula for `periodicHolderSeminorm`. -/
theorem periodicHolderSeminorm_def (α : ℝ≥0) (g : ℝ → ℝ) :
    periodicHolderSeminorm α g = (nnHolderNorm α g : ℝ) := by
  rw [periodicHolderSeminorm]

/-- The supremum norm `‖g‖_∞` of a `2π`-periodic function on `ℝ`. -/
def periodicSupNorm (g : ℝ → ℝ) : ℝ :=
  sSup (range fun t ↦ |g t|)

/-- Defining formula for `periodicSupNorm`. -/
theorem periodicSupNorm_def (g : ℝ → ℝ) :
    periodicSupNorm g = sSup (range fun t ↦ |g t|) := by
  rw [periodicSupNorm]

/-- Increment bound `|g x - g y| ≤ periodicHolderSeminorm α g * |x - y| ^ (α : ℝ)` for
`IsPeriodicHolder α g`. -/
theorem abs_sub_le_periodicHolderSeminorm {α : ℝ≥0} {g : ℝ → ℝ} (hg : IsPeriodicHolder α g)
    (x y : ℝ) :
    |g x - g y| ≤ periodicHolderSeminorm α g * |x - y| ^ (α : ℝ) := by
  rw [periodicHolderSeminorm_def]
  simpa [Real.dist_eq] using holderWith_dist_le hg.2.holderWith x y

/-- Pointwise bound `|g t| ≤ periodicSupNorm g` for a `2π`-periodic continuous function. -/
theorem abs_le_periodicSupNorm {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi))
    (hcont : Continuous g) (t : ℝ) :
    |g t| ≤ periodicSupNorm g := by
  have hcomp : IsCompact (Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hbdd : BddAbove ((fun s ↦ |g s|) '' Icc 0 (2 * Real.pi)) :=
    (hcomp.image hcont.abs).bddAbove
  have hrange : range (fun s ↦ |g s|) = (fun s ↦ |g s|) '' Icc 0 (2 * Real.pi) := by
    ext y
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨z, hz, hgs⟩ := hper.exists_mem_Ico₀ (by positivity : 0 < 2 * Real.pi) s
      exact ⟨z, Ico_subset_Icc_self hz, by simp [hgs]⟩
    · rintro ⟨s, _, rfl⟩
      exact ⟨s, rfl⟩
  rw [periodicSupNorm_def, hrange]
  obtain ⟨z, hz, hgt⟩ := hper.exists_mem_Ico₀ (by positivity : 0 < 2 * Real.pi) t
  exact le_csSup hbdd ⟨z, Ico_subset_Icc_self hz, by simp [hgt]⟩

/-! ### Elementary Trigonometric and Kernel Denominator Bounds -/

/-- Quadratic upper bound `1 - cos τ ≤ τ^2 / 2` for all `τ : ℝ`. -/
theorem one_sub_cos_le (τ : ℝ) : 1 - Real.cos τ ≤ τ ^ 2 / 2 := by
  have h : 1 - Real.cos τ = 2 * Real.sin (τ / 2) ^ 2 := by
    have hcos := Real.cos_two_mul (τ / 2)
    have htrig : Real.cos (τ / 2) ^ 2 + Real.sin (τ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (τ / 2)
    have h2 : 2 * (τ / 2) = τ := by ring
    rw [h2] at hcos
    linarith
  rw [h]
  have hsin : |Real.sin (τ / 2)| ≤ |τ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (τ / 2) ^ 2 ≤ (τ / 2) ^ 2 := by
    nlinarith [abs_nonneg (Real.sin (τ / 2)), abs_nonneg (τ / 2), sq_abs (Real.sin (τ / 2)),
      sq_abs (τ / 2)]
  linarith

/-- Jordan's quadratic lower bound `(2 / π^2) τ^2 ≤ 1 - cos τ` for `|τ| ≤ π`. -/
theorem two_div_pi_sq_mul_sq_le_one_sub_cos {τ : ℝ} (hτ : |τ| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * τ ^ 2 ≤ 1 - Real.cos τ := by
  have h : 1 - Real.cos τ = 2 * Real.sin (τ / 2) ^ 2 := by
    have hcos := Real.cos_two_mul (τ / 2)
    have htrig : Real.cos (τ / 2) ^ 2 + Real.sin (τ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (τ / 2)
    have h2 : 2 * (τ / 2) = τ := by ring
    rw [h2] at hcos
    linarith
  rw [h]
  have hhalf : |τ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    linarith
  have hjordan : (2 / Real.pi) * |τ / 2| ≤ |Real.sin (τ / 2)| :=
    Real.mul_abs_le_abs_sin hhalf
  have hnonneg : 0 ≤ (2 / Real.pi) * |τ / 2| := by positivity
  have hsq : ((2 / Real.pi) * |τ / 2|) ^ 2 ≤ Real.sin (τ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (τ / 2))]
    exact pow_le_pow_left₀ hnonneg hjordan 2
  have halg : 2 * ((2 / Real.pi) * |τ / 2|) ^ 2 = (2 / Real.pi ^ 2) * τ ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  linarith

/-- Lower bound `r^2 + 1 - 2 r cos τ ≥ (r - 1)^2` for `r ≥ 0`. -/
theorem poisson_denom_ge_sub_one_sq {r : ℝ} (hr : 0 ≤ r) (τ : ℝ) :
    (r - 1) ^ 2 ≤ r ^ 2 + 1 - 2 * r * Real.cos τ := by
  rw [poisson_denom_eq]
  have hcos : 0 ≤ 1 - Real.cos τ := sub_nonneg.mpr (Real.cos_le_one τ)
  linarith [mul_nonneg (by positivity : 0 ≤ 2 * r) hcos]

/-- Lower bound `r^2 + 1 - 2 r cos τ ≥ (4 r / π^2) τ^2` for `r ≥ 0` and `|τ| ≤ π`. -/
theorem poisson_denom_ge_angle_sq {r : ℝ} (hr : 0 ≤ r) {τ : ℝ} (hτ : |τ| ≤ Real.pi) :
    (4 * r / Real.pi ^ 2) * τ ^ 2 ≤ r ^ 2 + 1 - 2 * r * Real.cos τ := by
  rw [poisson_denom_eq]
  have hsq : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
  have hcos := two_div_pi_sq_mul_sq_le_one_sub_cos hτ
  have hmul : 2 * r * ((2 / Real.pi ^ 2) * τ ^ 2) ≤ 2 * r * (1 - Real.cos τ) :=
    mul_le_mul_of_nonneg_left hcos (by positivity)
  have halg : 2 * r * ((2 / Real.pi ^ 2) * τ ^ 2) = (4 * r / Real.pi ^ 2) * τ ^ 2 := by ring
  linarith

/-! ### Sphere Inversion, Neumann Green's Function, and Holed Domains -/

/-- Inversion `x^* = (R^2 / ‖x‖^2) • x` with respect to the circle of radius `R` centered at `0`. -/
def sphereInversion (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (R ^ 2 / ‖x‖ ^ 2) • x

/-- Defining formula for `sphereInversion`. -/
theorem sphereInversion_def (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sphereInversion R x = (R ^ 2 / ‖x‖ ^ 2) • x := by
  rw [sphereInversion]

/-- The two-dimensional fundamental solution `Φ(x) = -(2π)⁻¹ log ‖x‖` for `-Δ`. -/
def fundamentalSolution2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(2 * Real.pi)⁻¹ * Real.log ‖x‖

/-- Defining formula for `fundamentalSolution2D`. -/
theorem fundamentalSolution2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    fundamentalSolution2D x = -(2 * Real.pi)⁻¹ * Real.log ‖x‖ := by
  rw [fundamentalSolution2D]

/-- Agreement of `fundamentalSolution2D` with `TauCeti.planarNewtonianKernel` under
`planeToComplex`. -/
theorem fundamentalSolution2D_eq_planarNewtonianKernel (x : EuclideanSpace ℝ (Fin 2)) :
    fundamentalSolution2D x = TauCeti.planarNewtonianKernel (planeToComplex x) := by
  rw [fundamentalSolution2D_def, TauCeti.planarNewtonianKernel_def, LinearIsometryEquiv.norm_map]

/-- The Neumann corrector `φ^x(y) = (2π)⁻¹ log ‖y - x^*‖ - ‖y‖^2 / (4π R^2)` for a disk of
radius `R` centered at `0`. -/
def neumannCorrector (R : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.log ‖y - sphereInversion R x‖ - ‖y‖ ^ 2 / (4 * Real.pi * R ^ 2)

/-- Defining formula for `neumannCorrector`. -/
theorem neumannCorrector_def (R : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    neumannCorrector R x y =
      (2 * Real.pi)⁻¹ * Real.log ‖y - sphereInversion R x‖ -
        ‖y‖ ^ 2 / (4 * Real.pi * R ^ 2) := by
  rw [neumannCorrector]

/-- The Neumann Green's function `G_N(x, y) = Φ(y - x) - φ^x(y)` on a disk of radius `R`. -/
def neumannGreenKernel (R : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fundamentalSolution2D (y - x) - neumannCorrector R x y

/-- Defining formula for `neumannGreenKernel`. -/
theorem neumannGreenKernel_def (R : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    neumannGreenKernel R x y = fundamentalSolution2D (y - x) - neumannCorrector R x y := by
  rw [neumannGreenKernel]

/-- Open annulus `{x : r₁ < ‖x - z‖ < r₂}` centered at `z`. -/
def annulusSet (z : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball z r₂ \ Metric.closedBall z r₁

/-- Defining formula for `annulusSet`. -/
theorem annulusSet_def (z : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    annulusSet z r₁ r₂ = Metric.ball z r₂ \ Metric.closedBall z r₁ := by
  rw [annulusSet]

/-- Membership characterization for `annulusSet`. -/
@[simp]
theorem mem_annulusSet_iff {z x : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} :
    x ∈ annulusSet z r₁ r₂ ↔ r₁ < dist x z ∧ dist x z < r₂ := by
  simp [annulusSet_def, Metric.mem_ball, Metric.mem_closedBall, not_le, and_comm]

/-- Standard angular parametrization `τ ↦ z + (R cos τ, R sin τ)` of `∂B(z, R)`. -/
def circleParam (z : EuclideanSpace ℝ (Fin 2)) (R τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  z + planeToComplex.symm ((R : ℂ) * Complex.exp (Complex.I * τ))

/-- Defining formula for `circleParam`. -/
theorem circleParam_def (z : EuclideanSpace ℝ (Fin 2)) (R τ : ℝ) :
    circleParam z R τ = z + planeToComplex.symm ((R : ℂ) * Complex.exp (Complex.I * τ)) := by
  rw [circleParam]

/-- Intrinsic unit-speed counter-clockwise tangential derivative `g'(y)` along `∂B(z, R)`. -/
def circleArcDeriv (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun t : ℝ ↦
    g (z + planeToComplex.symm (planeToComplex (y - z) * Complex.exp (Complex.I * (t / R))))) 0

/-- Defining formula for `circleArcDeriv`. -/
theorem circleArcDeriv_def (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    circleArcDeriv z R g y =
      deriv (fun t : ℝ ↦
        g (z + planeToComplex.symm (planeToComplex (y - z) *
          Complex.exp (Complex.I * (t / R))))) 0 := by
  rw [circleArcDeriv]

/-- Intrinsic `C^{1,α}(∂B(z, R))` regularity of a boundary function `g` on `∂B(z, R)`. -/
def IsCircleC1Holder (α : ℝ≥0) (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiff ℝ 1 (fun τ : ℝ ↦ g (circleParam z R τ)) ∧
    MemHolder α ((Metric.sphere z R).domRestrict (circleArcDeriv z R g))

/-- Unfolding lemma for `IsCircleC1Holder`. -/
theorem isCircleC1Holder_iff (α : ℝ≥0) (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsCircleC1Holder α z R g ↔
      ContDiff ℝ 1 (fun τ : ℝ ↦ g (circleParam z R τ)) ∧
        MemHolder α ((Metric.sphere z R).domRestrict (circleArcDeriv z R g)) := by
  rw [IsCircleC1Holder]

/-- A planar domain `E = B(z₀, r₀) \ ⋃_{k=1}^n \overline{B(z_k, r_k)}` with `n ≥ 1` circular holes
separated at scale `d > 0` as in `(1.1)` and `(1.3)`. -/
structure HoledDomain where
  /-- Center of the outer disk `B(z₀, r₀)`. -/
  z₀ : EuclideanSpace ℝ (Fin 2)
  /-- Radius of the outer disk `B(z₀, r₀)`. -/
  r₀ : ℝ
  /-- Number of excised circular holes. -/
  n : ℕ
  /-- Centers of the `n` circular holes. -/
  z : Fin n → EuclideanSpace ℝ (Fin 2)
  /-- Radii of the `n` circular holes. -/
  r : Fin n → ℝ
  /-- Uniform geometric separation length scale `d > 0`. -/
  d : ℝ
  /-- At least one circular hole is excised (`n ≥ 1`, as in `(1.1)` and `(1.3)`). -/
  hn_pos : 1 ≤ n
  /-- Positivity of the separation parameter `d`. -/
  hd_pos : 0 < d
  /-- Each hole radius satisfies `r_i ≥ d`. -/
  hr_ge : ∀ i : Fin n, d ≤ r i
  /-- Each enlarged hole `B(z_i, r_i + d)` lies inside `B(z₀, r₀)`. -/
  hball_subset : ∀ i : Fin n, Metric.ball (z i) (r i + d) ⊆ Metric.ball z₀ r₀
  /-- Distinct closed holes are separated by at least `2 d`. -/
  hsep : ∀ i j : Fin n, i ≠ j →
    ∀ x ∈ Metric.closedBall (z i) (r i), ∀ y ∈ Metric.closedBall (z j) (r j), 2 * d ≤ dist x y

namespace HoledDomain

/-- Positivity of each hole radius `r_i > 0`. -/
theorem r_pos (E : HoledDomain) (i : Fin E.n) : 0 < E.r i :=
  lt_of_lt_of_le E.hd_pos (E.hr_ge i)

/-- Every hole satisfies `r_i + d ≤ r₀` since `B(z_i, r_i + d) ⊆ B(z₀, r₀)`. -/
theorem r_add_d_le_r₀ (E : HoledDomain) (i : Fin E.n) : E.r i + E.d ≤ E.r₀ := by
  by_contra hlt
  replace hlt : E.r₀ < E.r i + E.d := not_le.mp hlt
  have hri : 0 < E.r i + E.d := by linarith [E.r_pos i, E.hd_pos]
  set t := max ((E.r₀ + (E.r i + E.d)) / 2) 0 with ht_def
  have ht_nonneg : 0 ≤ t := le_max_right _ _
  have ht_lt : t < E.r i + E.d := max_lt (by linarith) hri
  have ht_gt : E.r₀ < t := lt_max_of_lt_left (by linarith)
  set e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he₀ : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [e₀, Fin.sum_univ_two]
  have hp : E.z i + t • e₀ ∈ Metric.ball E.z₀ E.r₀ := by
    apply E.hball_subset i
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg ht_nonneg]
    exact ht_lt
  have hq : E.z i - t • e₀ ∈ Metric.ball E.z₀ E.r₀ := by
    apply E.hball_subset i
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg ht_nonneg]
    exact ht_lt
  rw [Metric.mem_ball] at hp hq
  have h2t : 2 * t = dist (E.z i + t • e₀) (E.z i - t • e₀) := by
    rw [dist_eq_norm, show (E.z i + t • e₀) - (E.z i - t • e₀) = (2 * t) • e₀ by module,
      norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  have htri := dist_triangle (E.z i + t • e₀) E.z₀ (E.z i - t • e₀)
  rw [dist_comm E.z₀] at htri
  linarith

/-- Automatic outer-radius bound `2 d ≤ r₀` deduced from `n ≥ 1`, `r_i ≥ d`, and
`B(z_i, r_i + d) ⊆ B(z₀, r₀)` (see the proof of Proposition 5.10 in `holder1906.tex`). -/
theorem hr₀_ge (E : HoledDomain) : 2 * E.d ≤ E.r₀ := by
  let i₀ : Fin E.n := ⟨0, E.hn_pos⟩
  linarith [E.hr_ge i₀, E.r_add_d_le_r₀ i₀]

/-- Positivity of the outer radius `r₀ > 0`. -/
theorem r₀_pos (E : HoledDomain) : 0 < E.r₀ := by
  linarith [E.hd_pos, E.hr₀_ge]

/-- The open holed domain `E = B(z₀, r₀) \ ⋃_{i=1}^n \overline{B(z_i, r_i)}` from `(1.1)`. -/
def domain (E : HoledDomain) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball E.z₀ E.r₀ \ ⋃ i : Fin E.n, Metric.closedBall (E.z i) (E.r i)

/-- Defining formula for `HoledDomain.domain`. -/
theorem domain_def (E : HoledDomain) :
    E.domain = Metric.ball E.z₀ E.r₀ \ ⋃ i : Fin E.n, Metric.closedBall (E.z i) (E.r i) := by
  rw [domain]

/-- `E.domain` is an open subset of `ℝ²`. -/
theorem isOpen_domain (E : HoledDomain) : IsOpen E.domain :=
  Metric.isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall)

/-- `E.domain` bundled as a `TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))`. -/
def openDomain (E : HoledDomain) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨E.domain, E.isOpen_domain⟩

/-- Underlying set of `HoledDomain.openDomain`. -/
@[simp]
theorem openDomain_coe (E : HoledDomain) :
    (E.openDomain : Set (EuclideanSpace ℝ (Fin 2))) = E.domain := by
  rw [openDomain]; rfl

/-- The boundary `∂E = ∂B(z₀, r₀) ∪ ⋃_{k=1}^n ∂B(z_k, r_k)` of the holed domain `E`. -/
def boundary (E : HoledDomain) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere E.z₀ E.r₀ ∪ ⋃ k : Fin E.n, Metric.sphere (E.z k) (E.r k)

/-- Defining formula for `HoledDomain.boundary`. -/
theorem boundary_def (E : HoledDomain) :
    E.boundary = Metric.sphere E.z₀ E.r₀ ∪ ⋃ k : Fin E.n, Metric.sphere (E.z k) (E.r k) := by
  rw [boundary]

/-- Intrinsic unit-speed tangential derivative `g'` on
`∂E = ∂B(z₀, r₀) ∪ ⋃_{k=1}^n ∂B(z_k, r_k)`. -/
def boundaryTangentialDeriv (E : HoledDomain) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Metric.sphere E.z₀ E.r₀).indicator (circleArcDeriv E.z₀ E.r₀ g) y +
    ∑ k : Fin E.n,
      (Metric.sphere (E.z k) (E.r k)).indicator (circleArcDeriv (E.z k) (E.r k) g) y

/-- Defining formula for `HoledDomain.boundaryTangentialDeriv`. -/
theorem boundaryTangentialDeriv_def (E : HoledDomain) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    E.boundaryTangentialDeriv g y =
      (Metric.sphere E.z₀ E.r₀).indicator (circleArcDeriv E.z₀ E.r₀ g) y +
        ∑ k : Fin E.n,
          (Metric.sphere (E.z k) (E.r k)).indicator (circleArcDeriv (E.z k) (E.r k) g) y := by
  rw [boundaryTangentialDeriv]

/-- Intrinsic `C^{1,α}(∂E)` regularity of a Neumann boundary datum `g` on
`∂E = ∂B(z₀, r₀) ∪ ⋃_{k=1}^n ∂B(z_k, r_k)` as in `(1.1)`–`(1.2)`. -/
def IsBoundaryC1Holder (E : HoledDomain) (α : ℝ≥0) (g : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsCircleC1Holder α E.z₀ E.r₀ g ∧ ∀ k : Fin E.n, IsCircleC1Holder α (E.z k) (E.r k) g

/-- Unfolding lemma for `HoledDomain.IsBoundaryC1Holder`. -/
theorem isBoundaryC1Holder_iff (E : HoledDomain) (α : ℝ≥0) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    E.IsBoundaryC1Holder α g ↔
      IsCircleC1Holder α E.z₀ E.r₀ g ∧ ∀ k : Fin E.n, IsCircleC1Holder α (E.z k) (E.r k) g := by
  rw [IsBoundaryC1Holder]

/-- The Sobolev Poincaré constant `C_P(E)` of `E` over `H¹(E) = W^{1,2}(E)` defined in `(1.4)`. -/
def poincareConstant (E : HoledDomain) : ℝ :=
  sSup { ‖TauCeti.W1p.value φ‖ |
    (φ : TauCeti.W1p volume E.openDomain 2)
    (_ : ‖TauCeti.W1p.gradient φ‖ = 1)
    (_ : (∫ x in E.domain, TauCeti.W1p.value φ x) = 0) }

/-- Defining formula for `HoledDomain.poincareConstant`. -/
theorem poincareConstant_def (E : HoledDomain) :
    E.poincareConstant =
      sSup { ‖TauCeti.W1p.value φ‖ |
        (φ : TauCeti.W1p volume E.openDomain 2)
        (_ : ‖TauCeti.W1p.gradient φ‖ = 1)
        (_ : (∫ x in E.domain, TauCeti.W1p.value φ x) = 0) } := by
  rw [poincareConstant]

/-- The geometric constant `B(E) = |E|^{1/2} C_P(E) (d^{-1/2} C_P(E) + d^{1/2}) n^{1/2} r₀^{1/2}`
defined in `(1.5)`. -/
def geomConstantB (E : HoledDomain) : ℝ :=
  (volume.real E.domain) ^ ((1 : ℝ) / 2) * E.poincareConstant *
    (E.d ^ (-(1 : ℝ) / 2) * E.poincareConstant + E.d ^ ((1 : ℝ) / 2)) *
    (E.n : ℝ) ^ ((1 : ℝ) / 2) * E.r₀ ^ ((1 : ℝ) / 2)

/-- Defining formula for `HoledDomain.geomConstantB`. -/
theorem geomConstantB_def (E : HoledDomain) :
    E.geomConstantB =
      (volume.real E.domain) ^ ((1 : ℝ) / 2) * E.poincareConstant *
        (E.d ^ (-(1 : ℝ) / 2) * E.poincareConstant + E.d ^ ((1 : ℝ) / 2)) *
        (E.n : ℝ) ^ ((1 : ℝ) / 2) * E.r₀ ^ ((1 : ℝ) / 2) := by
  rw [geomConstantB]

end HoledDomain

/-- Classical zero-mean solution `u` to the Neumann problem `Δ u = 0` in `E`, `∂u/∂ν = g` on
`∂E` (with unit ball outward normal `(y - z₀)/r₀` on `∂B(z₀, r₀)` and `(y - z_k)/r_k`
on `∂B(z_k, r_k)`, matching compatibility `(1.2)`), and `∫_E u = 0`. -/
def IsNeumannSolution (E : HoledDomain) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  HarmonicOnNhd u E.domain ∧
  ContDiffOn ℝ 2 u (closure E.domain) ∧
  (∫ x in E.domain, u x) = 0 ∧
  (∀ y ∈ Metric.sphere E.z₀ E.r₀,
    fderivWithin ℝ u (closure E.domain) y ((E.r₀)⁻¹ • (y - E.z₀)) = g y) ∧
  (∀ (k : Fin E.n), ∀ y ∈ Metric.sphere (E.z k) (E.r k),
    fderivWithin ℝ u (closure E.domain) y ((E.r k)⁻¹ • (y - E.z k)) = g y) ∧
  circleAverage (fun w ↦ g (planeToComplex.symm w)) (planeToComplex E.z₀) E.r₀ *
      (2 * Real.pi * E.r₀) =
    ∑ k : Fin E.n,
      circleAverage (fun w ↦ g (planeToComplex.symm w)) (planeToComplex (E.z k)) (E.r k) *
        (2 * Real.pi * E.r k)

/-- Unfolding lemma for `IsNeumannSolution`. -/
theorem isNeumannSolution_iff (E : HoledDomain) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsNeumannSolution E g u ↔
      HarmonicOnNhd u E.domain ∧
      ContDiffOn ℝ 2 u (closure E.domain) ∧
      (∫ x in E.domain, u x) = 0 ∧
      (∀ y ∈ Metric.sphere E.z₀ E.r₀,
        fderivWithin ℝ u (closure E.domain) y ((E.r₀)⁻¹ • (y - E.z₀)) = g y) ∧
      (∀ (k : Fin E.n), ∀ y ∈ Metric.sphere (E.z k) (E.r k),
        fderivWithin ℝ u (closure E.domain) y ((E.r k)⁻¹ • (y - E.z k)) = g y) ∧
      circleAverage (fun w ↦ g (planeToComplex.symm w)) (planeToComplex E.z₀) E.r₀ *
          (2 * Real.pi * E.r₀) =
        ∑ k : Fin E.n,
          circleAverage (fun w ↦ g (planeToComplex.symm w)) (planeToComplex (E.z k)) (E.r k) *
            (2 * Real.pi * E.r k) := by
  rw [IsNeumannSolution]

end Papers.arxiv_1906_09110
