module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Stokes, Josh Izaac, Nathan Killoran,
   Giuseppe Carleo, "Quantum Natural Gradient", arXiv:1909.02108,
   https://arxiv.org/abs/1909.02108, DOI: https://doi.org/10.22331/q-2020-05-25-269. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Core Definitions for Quantum Natural Gradient (`arXiv:1909.02108`)

This module defines the core mathematical objects of James Stokes, Josh Izaac, Nathan Killoran,
and Giuseppe Carleo, *Quantum Natural Gradient* (`arXiv:1909.02108`), Sections 1, 2.1, 2.2,
and Appendix A:

## Main definitions

* `Papers.arxiv_1909_02108.coordDeriv`, `Papers.arxiv_1909_02108.coordDeriv₂`: first and
  second coordinate partial derivatives on `EuclideanSpace ℝ P`.
* `Papers.arxiv_1909_02108.ProbabilitySimplex`: the finite probability simplex `Δ^{N-1}`,
  with a bridge `ProbabilitySimplex.toPMF` to Mathlib's `PMF`.
* `Papers.arxiv_1909_02108.fisherRaoDist`: the Fisher-Rao metric
  `d(p, q) = arccos ⟨√p, √q⟩` (Section 2.1, Eq. (2)).
* `Papers.arxiv_1909_02108.fisherInfoMatrix`: the classical Fisher Information Matrix
  `I_{ij}(θ)` (Section 2.1, Eq. (4)).
* `Papers.arxiv_1909_02108.PureState`: the space of pure quantum state projectors
  `P_ψ = |ψ⟩⟨ψ| ∈ ℂℙ^{N-1}` built on `Cslib.Quantum.pureState` (Section 2.1).
* `Papers.arxiv_1909_02108.fubiniStudyDist`, `Papers.arxiv_1909_02108.fubiniStudyDistVec`:
  the Fubini-Study metric `d(P_ψ, P_φ) = arccos |⟨ψ, φ⟩|` (Section 2.1, Eq. (5)).
* `Papers.arxiv_1909_02108.qgt`, `Papers.arxiv_1909_02108.fubiniStudyMetric`,
  `Papers.arxiv_1909_02108.berryConnection`: the Quantum Geometric Tensor `G_{ij}(θ)`,
  Fubini-Study metric tensor `g_{ij}(θ) = Re[G_{ij}(θ)]`, and Berry connection
  `A_i(θ) = i ⟨ψ_θ, ∂_i ψ_θ⟩` (Section 2.1 Eq. (7), Appendix A.1).
* `Papers.arxiv_1909_02108.energyLoss`, `Papers.arxiv_1909_02108.qngObjective`: the
  variational energy loss `ℒ(θ) = (1/2) tr(P_{ψ_θ} H)` and proximal QNG subproblem
  (Section 2.2, Eqs. (9)–(10)).
-/

public section

namespace Papers.arxiv_1909_02108

open scoped RealInnerProductSpace InnerProductSpace

/-! ### Coordinate partial derivatives on `EuclideanSpace ℝ P` -/

section Derivatives

variable {P : Type*} [DecidableEq P]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `i`-th coordinate partial derivative `∂_i f(θ) = Df(θ)(e_i)` of a map on
`EuclideanSpace ℝ P`. -/
noncomputable def coordDeriv (f : EuclideanSpace ℝ P → F) (i : P)
    (θ : EuclideanSpace ℝ P) : F :=
  fderiv ℝ f θ (EuclideanSpace.single i (1 : ℝ))

/-- Characterization of `coordDeriv` via `fderiv` on the `i`-th standard basis vector. -/
theorem coordDeriv_eq_fderiv (f : EuclideanSpace ℝ P → F) (i : P)
    (θ : EuclideanSpace ℝ P) :
    coordDeriv f i θ = fderiv ℝ f θ (EuclideanSpace.single i (1 : ℝ)) := by
  rfl

/-- The `(i, j)`-th second coordinate partial derivative `∂_i ∂_j f(θ)` of a map on
`EuclideanSpace ℝ P`. -/
noncomputable def coordDeriv₂ (f : EuclideanSpace ℝ P → F) (i j : P)
    (θ : EuclideanSpace ℝ P) : F :=
  coordDeriv (coordDeriv f j) i θ

/-- Characterization of `coordDeriv₂` as an iterated `coordDeriv`. -/
theorem coordDeriv₂_eq_coordDeriv (f : EuclideanSpace ℝ P → F) (i j : P)
    (θ : EuclideanSpace ℝ P) :
    coordDeriv₂ f i j θ = coordDeriv (coordDeriv f j) i θ := by
  rfl

/-- First coordinate partial derivatives of a `C²` map are differentiable. -/
theorem differentiableAt_coordDeriv [Fintype P] {f : EuclideanSpace ℝ P → F}
    {θ : EuclideanSpace ℝ P} (hf : ContDiffAt ℝ 2 f θ) (j : P) :
    DifferentiableAt ℝ (coordDeriv f j) θ := by
  have h := hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j (1 : ℝ))
  exact h.differentiableAt

/-- For a map on `EuclideanSpace ℝ P`, `fderiv ℝ f θ v` expands in the standard basis as
`∑ i, v i • coordDeriv f i θ`. -/
theorem fderiv_apply_eq_sum_coordDeriv [Fintype P] (f : EuclideanSpace ℝ P → F)
    (θ v : EuclideanSpace ℝ P) :
    fderiv ℝ f θ v = ∑ i : P, v.ofLp i • coordDeriv f i θ := by
  have hv : v = ∑ i : P, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp [coordDeriv, map_sum, map_smul]

/-- Coordinate partial derivative of a sum. -/
theorem coordDeriv_add [Finite P] {f g : EuclideanSpace ℝ P → F} {θ : EuclideanSpace ℝ P}
    (i : P) (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    coordDeriv (fun x ↦ f x + g x) i θ = coordDeriv f i θ + coordDeriv g i θ := by
  have : Fintype P := Fintype.ofFinite P
  have h := (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv
  simpa [coordDeriv] using congrArg (fun L ↦ L (EuclideanSpace.single i (1 : ℝ))) h

/-- Coordinate partial derivative of a constant function is zero. -/
@[simp] theorem coordDeriv_const (c : F) (i : P) (θ : EuclideanSpace ℝ P) :
    coordDeriv (fun _ : EuclideanSpace ℝ P ↦ c) i θ = 0 := by
  simp [coordDeriv]

/-- Coordinate partial derivative of a scalar multiple by a constant. -/
theorem coordDeriv_const_smul [Finite P] (c : ℝ) {f : EuclideanSpace ℝ P → F}
    {θ : EuclideanSpace ℝ P} (i : P) (hf : DifferentiableAt ℝ f θ) :
    coordDeriv (fun x ↦ c • f x) i θ = c • coordDeriv f i θ := by
  have : Fintype P := Fintype.ofFinite P
  have h := (hf.hasFDerivAt.fun_const_smul c).fderiv
  simpa [coordDeriv] using congrArg (fun L ↦ L (EuclideanSpace.single i (1 : ℝ))) h

/-- Coordinate partial derivative of a finite sum of differentiable functions. -/
theorem coordDeriv_sum [Finite P] {ι : Type*} (s : Finset ι) {f : ι → EuclideanSpace ℝ P → F}
    {θ : EuclideanSpace ℝ P} (i : P)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ (f x) θ) :
    coordDeriv (fun y ↦ ∑ x ∈ s, f x y) i θ = ∑ x ∈ s, coordDeriv (f x) i θ := by
  have : Fintype P := Fintype.ofFinite P
  have h : HasFDerivAt (fun y ↦ ∑ x ∈ s, f x y)
      (∑ x ∈ s, fderiv ℝ (f x) θ) θ :=
    HasFDerivAt.fun_sum fun x hx ↦ (hf x hx).hasFDerivAt
  simp [coordDeriv, h.fderiv]

/-- For a `C²` function, the second coordinate partial derivative equals the bilinear second
Fréchet derivative evaluated on the corresponding basis vectors. -/
theorem coordDeriv₂_eq_fderiv_fderiv [Fintype P] {f : EuclideanSpace ℝ P → F}
    {θ : EuclideanSpace ℝ P} (hf : ContDiffAt ℝ 2 f θ) (i j : P) :
    coordDeriv₂ f i j θ =
      fderiv ℝ (fderiv ℝ f) θ (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) := by
  have h := hf.hasFDerivAt_fderiv_apply (le_rfl) (EuclideanSpace.single j (1 : ℝ))
  have hfn : coordDeriv f j = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ)) := rfl
  rw [coordDeriv₂, coordDeriv, hfn, h.fderiv]
  rfl

/-- Symmetry of mixed second coordinate partial derivatives (`∂_i ∂_j f = ∂_j ∂_i f`) for `C²`
functions (Schwarz's theorem). -/
theorem coordDeriv₂_comm [Fintype P] {f : EuclideanSpace ℝ P → F} {θ : EuclideanSpace ℝ P}
    (hf : ContDiffAt ℝ 2 f θ) (i j : P) :
    coordDeriv₂ f i j θ = coordDeriv₂ f j i θ := by
  have hsym := TauCeti.fderiv_fderiv_apply_comm hf (by rw [minSmoothness_of_isRCLikeNormedField])
    (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
  have hfn1 : coordDeriv f j = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ)) := rfl
  have hfn2 : coordDeriv f i = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) := rfl
  rw [coordDeriv₂, coordDeriv₂, coordDeriv, coordDeriv, hfn1, hfn2]
  exact hsym

/-- The `i`-th coordinate of Mathlib's `gradient f θ` equals `coordDeriv f i θ`. -/
theorem gradient_ofLp_eq_coordDeriv [Fintype P] {f : EuclideanSpace ℝ P → ℝ}
    {θ : EuclideanSpace ℝ P} (hf : DifferentiableAt ℝ f θ) (i : P) :
    (gradient f θ).ofLp i = coordDeriv f i θ := by
  have h1 := hf.hasGradientAt.hasFDerivAt.fderiv
  have h2 : fderiv ℝ f θ (EuclideanSpace.single i (1 : ℝ)) =
      ⟪gradient f θ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    rw [h1]
    simp
  rw [coordDeriv, h2, EuclideanSpace.inner_single_right]
  simp

/-- The inner product of a vector with `gradient f θ` equals `fderiv ℝ f θ v`. -/
theorem inner_gradient_eq_fderiv {P : Type*} [Fintype P]
    {f : EuclideanSpace ℝ P → ℝ} {θ : EuclideanSpace ℝ P}
    (hf : DifferentiableAt ℝ f θ) (v : EuclideanSpace ℝ P) :
    ⟪v, gradient f θ⟫_ℝ = fderiv ℝ f θ v := by
  rw [real_inner_comm, hf.hasGradientAt.hasFDerivAt.fderiv]
  simp

end Derivatives

/-! ### Probability simplex and Fisher-Rao geometry (Section 2.1) -/

section ClassicalGeometry

/-- A probability distribution on a finite set `ι` (an element of the probability simplex
`Δ^{N-1}`, Section 2.1 of `arXiv:1909.02108`). -/
@[ext] structure ProbabilitySimplex (ι : Type*) [Fintype ι] where
  /-- Probability mass assigned to each outcome `x : ι`. -/
  val : ι → ℝ
  /-- Nonnegativity of probabilities `p(x) ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ val x
  /-- Normalization `∑ x, p(x) = 1`. -/
  sum_eq_one : ∑ x : ι, val x = 1

/-- Convert a finite probability simplex point to a Mathlib `PMF`. -/
noncomputable def ProbabilitySimplex.toPMF {ι : Type*} [Fintype ι]
    (p : ProbabilitySimplex ι) : PMF ι :=
  ⟨fun x ↦ ENNReal.ofReal (p.val x), by
    have hsum : ∑ x : ι, ENNReal.ofReal (p.val x) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ p.nonneg x),
        p.sum_eq_one, ENNReal.ofReal_one]
    simpa [hsum] using hasSum_fintype (fun x : ι ↦ ENNReal.ofReal (p.val x))⟩

/-- Evaluation of `p.toPMF` recovers `p.val` via `ENNReal.toReal`. -/
@[simp] theorem ProbabilitySimplex.toReal_toPMF_apply {ι : Type*} [Fintype ι]
    (p : ProbabilitySimplex ι) (x : ι) :
    (p.toPMF x).toReal = p.val x :=
  ENNReal.toReal_ofReal (p.nonneg x)

/-- Strictly positive simplex points have full support as a `PMF`. -/
theorem ProbabilitySimplex.mem_support_toPMF_of_pos {ι : Type*} [Fintype ι]
    (p : ProbabilitySimplex ι) {x : ι} (hx : 0 < p.val x) :
    x ∈ p.toPMF.support := by
  rw [PMF.mem_support_iff]
  exact (ENNReal.ofReal_pos.mpr hx).ne'

/-- The Fisher-Rao distance on the probability simplex `Δ^{N-1}`:
`d(p, q) = arccos(⟨√p, √q⟩)` (Section 2.1, Eq. (2)). -/
noncomputable def fisherRaoDist {ι : Type*} [Fintype ι]
    (p q : ProbabilitySimplex ι) : ℝ :=
  Real.arccos (∑ x : ι, Real.sqrt (p.val x) * Real.sqrt (q.val x))

/-- Explicit arccos formula for `fisherRaoDist`. -/
theorem fisherRaoDist_eq_arccos {ι : Type*} [Fintype ι] (p q : ProbabilitySimplex ι) :
    fisherRaoDist p q = Real.arccos (∑ x : ι, Real.sqrt (p.val x) * Real.sqrt (q.val x)) := by
  rfl

/-- The classical Fisher Information Matrix `I_{ij}(θ)` of a parametric family of probability
distributions `p_θ` on `ι` (Section 2.1, Eq. (4)):
`I_{ij}(θ) = ∑ x, p_θ(x) (∂_i log p_θ(x)) (∂_j log p_θ(x))`. -/
noncomputable def fisherInfoMatrix {ι P : Type*} [Fintype ι] [DecidableEq P]
    (p : EuclideanSpace ℝ P → ι → ℝ) (θ : EuclideanSpace ℝ P) : Matrix P P ℝ :=
  Matrix.of fun i j ↦
    ∑ x : ι, p θ x * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ *
      coordDeriv (fun φ ↦ Real.log (p φ x)) j θ

/-- Entry formula for `fisherInfoMatrix`. -/
theorem fisherInfoMatrix_apply {ι P : Type*} [Fintype ι] [DecidableEq P]
    (p : EuclideanSpace ℝ P → ι → ℝ) (θ : EuclideanSpace ℝ P) (i j : P) :
    fisherInfoMatrix p θ i j =
      ∑ x : ι, p θ x * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ *
        coordDeriv (fun φ ↦ Real.log (p φ x)) j θ := by
  rfl

/-- Shannon entropy `S(p) = -∑ x, p(x) log p(x)` in nats (Appendix A.3). -/
noncomputable def shannonEntropy {ι : Type*} [Fintype ι] (p : ProbabilitySimplex ι) : ℝ :=
  -∑ x : ι, p.val x * Real.log (p.val x)

/-- Formula for `shannonEntropy`. -/
theorem shannonEntropy_eq {ι : Type*} [Fintype ι] (p : ProbabilitySimplex ι) :
    shannonEntropy p = -∑ x : ι, p.val x * Real.log (p.val x) := by
  rfl

/-- Population negative log-likelihood loss `ℒ(θ) = -∑ x, p(x) log p_θ(x)` (Appendix A.3). -/
noncomputable def nllLoss {ι P : Type*} [Fintype ι]
    (p : ProbabilitySimplex ι) (pθ : EuclideanSpace ℝ P → ι → ℝ)
    (θ : EuclideanSpace ℝ P) : ℝ :=
  -∑ x : ι, p.val x * Real.log (pθ θ x)

/-- Formula for `nllLoss`. -/
theorem nllLoss_eq {ι P : Type*} [Fintype ι]
    (p : ProbabilitySimplex ι) (pθ : EuclideanSpace ℝ P → ι → ℝ)
    (θ : EuclideanSpace ℝ P) :
    nllLoss p pθ θ = -∑ x : ι, p.val x * Real.log (pθ θ x) := by
  rfl

/-- Relative entropy (Kullback-Leibler divergence) `D(p ‖ q) = ∑ x, p(x) log(p(x) / q(x))` in
nats (Appendix A.3). -/
noncomputable def relativeEntropy {ι : Type*} [Fintype ι]
    (p q : ProbabilitySimplex ι) : ℝ :=
  ∑ x : ι, p.val x * Real.log (p.val x / q.val x)

/-- Formula for `relativeEntropy`. -/
theorem relativeEntropy_eq {ι : Type*} [Fintype ι] (p q : ProbabilitySimplex ι) :
    relativeEntropy p q = ∑ x : ι, p.val x * Real.log (p.val x / q.val x) := by
  rfl

end ClassicalGeometry

/-! ### Pure quantum states, Fubini-Study metric, and Quantum Geometric Tensor -/

section QuantumGeometry

/-- A pure quantum state on `ℂ^ι` represented as the rank-1 orthogonal projector
`P_ψ = |ψ⟩⟨ψ| ∈ ℂℙ^{N-1}` using `Cslib.Quantum.pureState` (Section 2.1 of `arXiv:1909.02108`). -/
@[ext] structure PureState (ι : Type*) [Fintype ι] where
  /-- The rank-1 density matrix projector `|ψ⟩⟨ψ|`. -/
  proj : Matrix ι ι ℂ
  /-- Witness that `proj` is the projector onto a unit state vector `ψ`. -/
  exists_unit : ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ proj = Cslib.Quantum.pureState ψ

/-- Construct the pure state projector `P_ψ = |ψ⟩⟨ψ|` from a unit vector `ψ`. -/
noncomputable def PureState.ofUnit {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) : PureState ι :=
  ⟨Cslib.Quantum.pureState ψ, ⟨ψ, hψ, rfl⟩⟩

/-- Projection matrix of `PureState.ofUnit`. -/
@[simp] theorem PureState.ofUnit_proj {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) : (PureState.ofUnit ψ hψ).proj = Cslib.Quantum.pureState ψ := by
  rfl

/-- A pure state whose projector equals `pureState ψ` equals `PureState.ofUnit ψ hψ`. -/
theorem PureState.eq_ofUnit {ι : Type*} [Fintype ι] {P : PureState ι}
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hP : P.proj = Cslib.Quantum.pureState ψ) :
    P = PureState.ofUnit ψ hψ :=
  PureState.ext (by rw [hP, PureState.ofUnit_proj])

/-- Every pure state projector is a density matrix in `Cslib.Quantum.IsDensityMatrix`. -/
theorem PureState.isDensityMatrix {ι : Type*} [Fintype ι] (P : PureState ι) :
    Cslib.Quantum.IsDensityMatrix P.proj := by
  obtain ⟨ψ, hψ, hproj⟩ := P.exists_unit
  rw [hproj]
  exact Cslib.Quantum.isDensityMatrix_pureState hψ

/-- Trace of the product of two pure state projectors equals the squared fidelity
`|⟨ψ, φ⟩|²`. -/
theorem trace_pureState_mul_pureState {ι : Type*} [Fintype ι]
    (ψ φ : EuclideanSpace ℂ ι) :
    (Cslib.Quantum.pureState ψ * Cslib.Quantum.pureState φ).trace =
      ((‖⟪ψ, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Cslib.Quantum.pureState_apply]
  have hsum :
      ∑ i : ι, ∑ j : ι, ψ.ofLp i * star (ψ.ofLp j) * (φ.ofLp j * star (φ.ofLp i)) =
        (∑ j : ι, star (ψ.ofLp j) * φ.ofLp j) * (∑ i : ι, star (φ.ofLp i) * ψ.ofLp i) := by
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  have h1 : (∑ j : ι, star (ψ.ofLp j) * φ.ofLp j) = ⟪ψ, φ⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have h2 : (∑ i : ι, star (φ.ofLp i) * ψ.ofLp i) = star ⟪ψ, φ⟫_ℂ := by
    have h1' : (∑ i : ι, star (φ.ofLp i) * ψ.ofLp i) = ⟪φ, ψ⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [h1', ← inner_conj_symm]
    rfl
  rw [h1, h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The Fubini-Study distance on pure states `P, Q ∈ ℂℙ^{N-1}`:
`d(P, Q) = arccos(√(Re tr(P Q)))`, which equals `arccos(|⟨ψ, φ⟩|)` on `P = |ψ⟩⟨ψ|, Q = |φ⟩⟨φ|`
(Section 2.1, Eq. (5)). -/
noncomputable def fubiniStudyDist {ι : Type*} [Fintype ι] (P Q : PureState ι) : ℝ :=
  Real.arccos (Real.sqrt ((P.proj * Q.proj).trace.re))

/-- Explicit arccos formula for `fubiniStudyDist`. -/
theorem fubiniStudyDist_eq_arccos {ι : Type*} [Fintype ι] (P Q : PureState ι) :
    fubiniStudyDist P Q = Real.arccos (Real.sqrt ((P.proj * Q.proj).trace.re)) := by
  rfl

/-- The Fubini-Study distance between two state vectors `ψ, φ` in an arbitrary complex Hilbert
space `H`: `d(P_ψ, P_φ) = arccos(|⟨ψ, φ⟩|)` (Section 2.1, Eq. (5) and infinite-dimensional
remark). -/
noncomputable def fubiniStudyDistVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ φ : H) : ℝ :=
  Real.arccos ‖⟪ψ, φ⟫_ℂ‖

/-- Explicit arccos formula for `fubiniStudyDistVec`. -/
theorem fubiniStudyDistVec_eq_arccos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ φ : H) :
    fubiniStudyDistVec ψ φ = Real.arccos ‖⟪ψ, φ⟫_ℂ‖ := by
  rfl

/-- On finite-dimensional `EuclideanSpace ℂ ι`, `fubiniStudyDist` on projectors agrees with
`fubiniStudyDistVec` on unit vectors. -/
theorem fubiniStudyDist_ofUnit {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    fubiniStudyDist (PureState.ofUnit ψ hψ) (PureState.ofUnit φ hφ) =
      fubiniStudyDistVec ψ φ := by
  simp only [fubiniStudyDist, fubiniStudyDistVec, PureState.ofUnit_proj,
    trace_pureState_mul_pureState, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

/-- The Quantum Geometric Tensor `G_{ij}(θ)` of a parametric family of states `ψ_θ` in an
arbitrary complex Hilbert space `H` (Section 2.1, Eq. (7)):
`G_{ij}(θ) = ⟨∂_i ψ_θ, ∂_j ψ_θ⟩ - ⟨∂_i ψ_θ, ψ_θ⟩ ⟨ψ_θ, ∂_j ψ_θ⟩`. -/
noncomputable def qgt {P H : Type*} [DecidableEq P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : EuclideanSpace ℝ P → H) (θ : EuclideanSpace ℝ P) : Matrix P P ℂ :=
  Matrix.of fun i j ↦
    ⟪coordDeriv ψ i θ, coordDeriv ψ j θ⟫_ℂ -
      ⟪coordDeriv ψ i θ, ψ θ⟫_ℂ * ⟪ψ θ, coordDeriv ψ j θ⟫_ℂ

/-- Entry formula for the Quantum Geometric Tensor `qgt`. -/
theorem qgt_apply {P H : Type*} [DecidableEq P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : EuclideanSpace ℝ P → H) (θ : EuclideanSpace ℝ P) (i j : P) :
    qgt ψ θ i j =
      ⟪coordDeriv ψ i θ, coordDeriv ψ j θ⟫_ℂ -
        ⟪coordDeriv ψ i θ, ψ θ⟫_ℂ * ⟪ψ θ, coordDeriv ψ j θ⟫_ℂ := by
  rfl

/-- The Fubini-Study metric tensor `g_{ij}(θ) = Re[G_{ij}(θ)]` (Section 2.1 & Section 2.2). -/
noncomputable def fubiniStudyMetric {P H : Type*} [DecidableEq P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : EuclideanSpace ℝ P → H) (θ : EuclideanSpace ℝ P) : Matrix P P ℝ :=
  (qgt ψ θ).map Complex.re

/-- Entry formula for the Fubini-Study metric tensor `fubiniStudyMetric`. -/
theorem fubiniStudyMetric_apply {P H : Type*} [DecidableEq P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : EuclideanSpace ℝ P → H) (θ : EuclideanSpace ℝ P) (i j : P) :
    fubiniStudyMetric ψ θ i j = (qgt ψ θ i j).re := by
  rfl

/-- The Berry connection `A_i(θ) = i ⟨ψ_θ, ∂_i ψ_θ⟩` (Appendix A.1, Eq. (37)). -/
noncomputable def berryConnection {P H : Type*} [DecidableEq P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : EuclideanSpace ℝ P → H) (θ : EuclideanSpace ℝ P) (i : P) : ℂ :=
  Complex.I * ⟪ψ θ, coordDeriv ψ i θ⟫_ℂ

/-- Explicit formula for `berryConnection`. -/
theorem berryConnection_eq {P H : Type*} [DecidableEq P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : EuclideanSpace ℝ P → H) (θ : EuclideanSpace ℝ P) (i : P) :
    berryConnection ψ θ i = Complex.I * ⟪ψ θ, coordDeriv ψ i θ⟫_ℂ := by
  rfl

end QuantumGeometry

/-! ### Variational energy objective and Quantum Natural Gradient subproblem (Section 2.2) -/

section OptimizationDefs

/-- Variational quantum energy loss `ℒ(θ) = (1/2) Re tr(P_{ψ_θ} H)` (Section 2.2, Eq. (9)).
For Hermitian `H`, `tr(P_{ψ_θ} H) = ⟨ψ_θ, H ψ_θ⟩` is already real. -/
noncomputable def energyLoss {ι P : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℝ P → EuclideanSpace ℂ ι)
    (θ : EuclideanSpace ℝ P) : ℝ :=
  (1 / 2 : ℝ) * ((Cslib.Quantum.pureState (ψ θ) * H).trace).re

/-- The trace `tr(P_ψ H)` equals the complex expectation value `⟨ψ, H ψ⟩`. -/
theorem trace_pureState_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (Cslib.Quantum.pureState ψ * H).trace = ⟪ψ, (Matrix.toEuclideanLin H) ψ⟫_ℂ := by
  rw [Matrix.trace, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
    Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Pi.star_apply, WithLp.ofLp_toLp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For any matrix `H`, `energyLoss H ψ θ = (1/2) Re ⟨ψ_θ, H ψ_θ⟩`. -/
theorem energyLoss_eq_half_re_inner {ι P : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℝ P → EuclideanSpace ℂ ι)
    (θ : EuclideanSpace ℝ P) :
    energyLoss H ψ θ = (1 / 2 : ℝ) * (⟪ψ θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ).re := by
  rw [energyLoss, trace_pureState_mul]

/-- For Hermitian `H`, the complex expectation value `⟨ψ, H ψ⟩` is real. -/
theorem inner_hermitian_im_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    (⟪ψ, (Matrix.toEuclideanLin H) ψ⟫_ℂ).im = 0 := by
  have hadj : (Matrix.toEuclideanLin H).adjoint = Matrix.toEuclideanLin H := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
  have hsym : ⟪ψ, (Matrix.toEuclideanLin H) ψ⟫_ℂ =
      star ⟪ψ, (Matrix.toEuclideanLin H) ψ⟫_ℂ := by
    calc
      ⟪ψ, (Matrix.toEuclideanLin H) ψ⟫_ℂ
          = ⟪(Matrix.toEuclideanLin H).adjoint ψ, ψ⟫_ℂ :=
            (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(Matrix.toEuclideanLin H) ψ, ψ⟫_ℂ := by rw [hadj]
      _ = star ⟪ψ, (Matrix.toEuclideanLin H) ψ⟫_ℂ := by
            rw [← inner_conj_symm]; rfl
  have him := congrArg Complex.im hsym
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For Hermitian `H`, `((energyLoss H ψ θ : ℝ) : ℂ) = (1/2) ⟨ψ_θ, H ψ_θ⟩`
(Section 2.2, Eq. (9)). -/
theorem ofReal_energyLoss_eq_half_inner {ι P : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℝ P → EuclideanSpace ℂ ι) (θ : EuclideanSpace ℝ P) :
    (energyLoss H ψ θ : ℂ) = (1 / 2 : ℂ) * ⟪ψ θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ := by
  rw [energyLoss_eq_half_re_inner]
  have him := inner_hermitian_im_eq_zero hH (ψ θ)
  apply Complex.ext <;> simp [him]

/-- The proximal quadratic objective minimized at each Quantum Natural Gradient step
(Section 2.2, Eq. (10)):
`θ ↦ ⟨θ - θ_t, v⟩ + (1 / (2η)) ⟨θ - θ_t, g (θ - θ_t)⟩`. -/
noncomputable def qngObjective {P : Type*} [Fintype P] [DecidableEq P]
    (g : Matrix P P ℝ) (η : ℝ) (θt gradL θ : EuclideanSpace ℝ P) : ℝ :=
  ⟪θ - θt, gradL⟫_ℝ + (1 / (2 * η)) * ⟪θ - θt, (Matrix.toEuclideanLin g) (θ - θt)⟫_ℝ

/-- Explicit formula for `qngObjective`. -/
theorem qngObjective_eq {P : Type*} [Fintype P] [DecidableEq P]
    (g : Matrix P P ℝ) (η : ℝ) (θt gradL θ : EuclideanSpace ℝ P) :
    qngObjective g η θt gradL θ =
      ⟪θ - θt, gradL⟫_ℝ + (1 / (2 * η)) * ⟪θ - θt, (Matrix.toEuclideanLin g) (θ - θt)⟫_ℝ := by
  rfl

end OptimizationDefs

end Papers.arxiv_1909_02108
