module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James Shaw and Georges Kesserwani,
"Stochastic Galerkin finite volume shallow flow model: well-balanced treatment over uncertain
topography", arXiv:1907.06421v1 (staged preprint dated 2019-07-15),
https://arxiv.org/abs/1907.06421. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
public import Mathlib.Probability.Density
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Wiener–Hermite Polynomial Chaos Basis, Quadrature, and Density Reconstruction

One-dimensional Wiener–Hermite Polynomial Chaos calculus underlying the stochastic Galerkin shallow
flow model of Shaw and Kesserwani (`arXiv:1907.06421`):

1. **Wiener–Hermite basis**: real probabilists' Hermite polynomials `pcBasis`, degree, monicity,
   lowering derivatives, Rodrigues' formula, parity, and low-order evaluations (`p = 0, 1, 2, 3`).
2. **Standard Gaussian weight and ensemble average**: density `gaussianWeight` and integral operator
   `ensembleAvg` against `ProbabilityTheory.gaussianReal 0 1`, linearity, and integrability.
3. **Orthogonality and triple-product tensor**: factorial squared norms `pcNormSq`, Kronecker-delta
   orthogonality, symmetry, and triple tensor `pcTriple` with parity and degree selection rules.
4. **Chaos expansions, Galerkin projection, `L²` convergence, and moments**: finite expansions
   `pcPoly` and `pcEval`, coordinate recovery `galerkinProj`, bilinear projection, `L²(N(0, 1))`
   convergence (`tendsto_pcChaosLp_galerkinProj`), and moments `pcMoment`.
5. **Gauss–Hermite quadrature and node growth**: quadrature nodes `gaussHermiteNode`, Christoffel
   numbers `gaussHermiteChristoffel`, weights `gaussHermiteWeight`, exactness
   `gaussHermiteQuad_exact` below degree `2 * N`, Vieta sum `sum_gaussHermiteNode_sq`, and unbounded
   largest-node growth.
6. **Probability density reconstruction**: root-sum density `pcPdf` over `pcRealRoots`, pushforward
   density theorem (`map_pcEval_eq_withDensity_pcPdf`, `hasPDF_pcEval`, `integral_pcPdf_eq_one`),
   `P = 1` Gaussian law, and `P = 2` lower support cutoff and inverse-square-root spike singularity.

## Main declarations

* Basis & ensemble average: `Papers.arxiv_1907_06421.pcBasis`,
  `Papers.arxiv_1907_06421.eval_pcBasis_eq_rodrigues`,
  `Papers.arxiv_1907_06421.gaussianWeight`, `Papers.arxiv_1907_06421.ensembleAvg`,
  `Papers.arxiv_1907_06421.ensembleAvg_eq_integral_mul_gaussianWeight`.
* Orthogonality & triple tensor: `Papers.arxiv_1907_06421.pcNormSq`,
  `Papers.arxiv_1907_06421.pcNormSq_eq_factorial`,
  `Papers.arxiv_1907_06421.ensembleAvg_pcBasis_mul_pcBasis`,
  `Papers.arxiv_1907_06421.pcTriple`, `Papers.arxiv_1907_06421.pcTriple_eq_zero_of_odd`,
  `Papers.arxiv_1907_06421.pcTriple_eq_zero_of_add_lt`.
* Expansions, projection & moments: `Papers.arxiv_1907_06421.pcPoly`,
  `Papers.arxiv_1907_06421.pcEval`,
  `Papers.arxiv_1907_06421.ensembleAvg_pcEval_mul_pcBasis`,
  `Papers.arxiv_1907_06421.galerkinProj`,
  `Papers.arxiv_1907_06421.ensembleAvg_pcEval_mul_pcEval_mul_pcBasis`,
  `Papers.arxiv_1907_06421.pcChaosLp`,
  `Papers.arxiv_1907_06421.tendsto_pcChaosLp_galerkinProj`,
  `Papers.arxiv_1907_06421.pcMoment`, `Papers.arxiv_1907_06421.pcMoment_one_pcEval`,
  `Papers.arxiv_1907_06421.pcMoment_two_pcEval`.
* Quadrature & node growth: `Papers.arxiv_1907_06421.gaussHermiteNode`,
  `Papers.arxiv_1907_06421.gaussianPolyIntegral`,
  `Papers.arxiv_1907_06421.gaussHermiteChristoffel`,
  `Papers.arxiv_1907_06421.gaussHermiteWeight`,
  `Papers.arxiv_1907_06421.gaussHermiteQuad`,
  `Papers.arxiv_1907_06421.gaussHermiteQuad_exact`,
  `Papers.arxiv_1907_06421.sum_gaussHermiteNode_sq`,
  `Papers.arxiv_1907_06421.sqrt_sub_one_le_probabilistsHermiteLargestZero`,
  `Papers.arxiv_1907_06421.tendsto_probabilistsHermiteLargestZero_atTop`.
* PDF reconstruction: `Papers.arxiv_1907_06421.pcRealRoots`,
  `Papers.arxiv_1907_06421.pcPdf`,
  `Papers.arxiv_1907_06421.map_pcEval_eq_withDensity_pcPdf`,
  `Papers.arxiv_1907_06421.hasPDF_pcEval`,
  `Papers.arxiv_1907_06421.integral_pcPdf_eq_one`,
  `Papers.arxiv_1907_06421.pcPdf_one_eq_gaussianPDFReal`,
  `Papers.arxiv_1907_06421.pcPdf_two_eq_zero_of_lt`,
  `Papers.arxiv_1907_06421.tendsto_pcPdf_two_nhdsWithin_atTop`.

## Source correspondence

* `method.tex`, "Fundamental properties of the Polynomial Chaos basis":
  `\eqref{eqn:ensemble-average}`, `\eqref{eqn:commutative}`, `\eqref{eqn:orthogonal}`,
  `\eqref{eqn:distributive}`, `\eqref{eqn:moment}`, `\eqref{eqn:mean}`, `\eqref{eqn:variance}`,
  `\eqref{eqn:pdf}`.
* `method.tex`, "Stochastic Galerkin projection" (`\eqref{eqn:pc-flux}`, `\eqref{eqn:pc-source}`),
  `cproperty.tex` (`\eqref{eqn:momentum-flux-split}`), and `lakeAtRest.tex` (quadrature tail
  growth).
* `criticalSteadyState.tex`, "Stochastic Galerkin Free-Surface Elevation Probability Densities":
  `P = 1` Gaussian density and `P = 2` support discontinuity and boundary spike singularity.
-/

@[expose] public section

namespace Papers.arxiv_1907_06421

open Finset Filter Function MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Wiener–Hermite Polynomial Chaos Basis -/

/-- The `p`-th Wiener–Hermite Polynomial Chaos basis polynomial $\Phi_p \in \mathbb{R}[X]$,
defined as the real probabilists' Hermite polynomial `TauCeti.hermiteℝ p`. -/
noncomputable def pcBasis (p : ℕ) : Polynomial ℝ := TauCeti.hermiteℝ p

/-- Definitional characterization of `pcBasis`. -/
theorem pcBasis_def (p : ℕ) : pcBasis p = TauCeti.hermiteℝ p := rfl

/-- Pointwise evaluation of `pcBasis p` via `Polynomial.hermite p`. -/
@[simp] theorem eval_pcBasis (p : ℕ) (ξ : ℝ) :
    (pcBasis p).eval ξ = Polynomial.aeval ξ (Polynomial.hermite p) :=
  TauCeti.eval_hermiteℝ p ξ

/-- Exact degree of `pcBasis p`. -/
@[simp] theorem degree_pcBasis (p : ℕ) : (pcBasis p).degree = (p : WithBot ℕ) :=
  TauCeti.degree_hermiteℝ p

/-- Exact `natDegree` of `pcBasis p`. -/
@[simp] theorem natDegree_pcBasis (p : ℕ) : (pcBasis p).natDegree = p :=
  Polynomial.natDegree_hermiteℝ p

private lemma pcBasis_eq_map_hermite (p : ℕ) :
    pcBasis p = (Polynomial.hermite p).map (Int.castRingHom ℝ) :=
  Polynomial.funext fun ξ ↦ by rw [eval_pcBasis, ← algebraMap_int_eq, eval_map_algebraMap]

/-- Every Wiener–Hermite basis polynomial `pcBasis p` is monic. -/
theorem monic_pcBasis (p : ℕ) : (pcBasis p).Monic :=
  pcBasis_eq_map_hermite p ▸ (Polynomial.hermite_monic p).map (Int.castRingHom ℝ)

/-- Every Wiener–Hermite basis polynomial `pcBasis p` is nonzero. -/
theorem pcBasis_ne_zero (p : ℕ) : pcBasis p ≠ 0 := (monic_pcBasis p).ne_zero

/-- Lowering derivative identity for the Wiener–Hermite basis: $\Phi'_p = p \Phi_{p-1}$. -/
theorem derivative_pcBasis (p : ℕ) : (pcBasis p).derivative = (p : ℝ) • pcBasis (p - 1) := by
  rw [pcBasis_eq_map_hermite p, pcBasis_eq_map_hermite (p - 1), Polynomial.derivative_map,
    Polynomial.derivative_hermite, nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_natCast,
    ← C_eq_natCast, smul_eq_C_mul]

/-- Successor lowering derivative identity: $\Phi'_{p+1} = (p + 1) \Phi_p$. -/
theorem derivative_pcBasis_succ (p : ℕ) :
    (pcBasis (p + 1)).derivative = ((p + 1 : ℕ) : ℝ) • pcBasis p := by
  simpa using derivative_pcBasis (p + 1)

/-- Rodrigues formula for the Wiener–Hermite basis:
$\Phi_p(\xi) = (-1)^p \exp(\xi^2 / 2) \frac{\mathrm{d}^p}{\mathrm{d}\xi^p} \exp(-\xi^2 / 2)$. -/
theorem eval_pcBasis_eq_rodrigues (p : ℕ) (ξ : ℝ) :
    (pcBasis p).eval ξ =
      (-1 : ℝ) ^ p * Real.exp (ξ ^ 2 / 2) * deriv^[p] (fun y ↦ Real.exp (-(y ^ 2 / 2))) ξ := by
  rw [eval_pcBasis, Polynomial.hermite_eq_deriv_gaussian']; ring

/-- The zeroth Wiener–Hermite basis polynomial is `1`. -/
@[simp] theorem pcBasis_zero : pcBasis 0 = 1 := by
  rw [pcBasis_eq_map_hermite, Polynomial.hermite_zero, C_1, Polynomial.map_one]

/-- Pointwise evaluation of $\Phi_0(\xi) = 1$. -/
theorem eval_pcBasis_zero (ξ : ℝ) : (pcBasis 0).eval ξ = 1 := by simp

/-- Pointwise evaluation of $\Phi_1(\xi) = \xi$. -/
theorem eval_pcBasis_one (ξ : ℝ) : (pcBasis 1).eval ξ = ξ := by
  rw [eval_pcBasis, Polynomial.hermite_one, aeval_X]

/-- Pointwise evaluation of $\Phi_2(\xi) = \xi^2 - 1$. -/
theorem eval_pcBasis_two (ξ : ℝ) : (pcBasis 2).eval ξ = ξ ^ 2 - 1 := by
  rw [eval_pcBasis, show (2 : ℕ) = 0 + 2 from rfl, Polynomial.hermite_add_two,
    Polynomial.hermite_one, Polynomial.hermite_zero]
  simp [sq]

/-- Pointwise evaluation of $\Phi_3(\xi) = \xi^3 - 3\xi$. -/
theorem eval_pcBasis_three (ξ : ℝ) : (pcBasis 3).eval ξ = ξ ^ 3 - 3 * ξ := by
  have h2 := eval_pcBasis_two ξ; rw [eval_pcBasis] at h2
  rw [eval_pcBasis, show (3 : ℕ) = 1 + 2 from rfl, Polynomial.hermite_add_two, map_sub, map_mul,
    aeval_X, h2, Polynomial.hermite_one, map_nsmul, aeval_X, nsmul_eq_mul]; ring

/-- Parity of the Wiener–Hermite basis: $\Phi_p(-\xi) = (-1)^p \Phi_p(\xi)$. -/
theorem eval_pcBasis_neg (p : ℕ) (ξ : ℝ) :
    (pcBasis p).eval (-ξ) = (-1 : ℝ) ^ p * (pcBasis p).eval ξ := by
  rw [eval_pcBasis, eval_pcBasis, Polynomial.hermite_aeval_neg]

/-! ### 2. Standard Gaussian Weight and Ensemble Average -/

/-- Standard Gaussian probability density weight
$W(\xi) = \frac{1}{\sqrt{2\pi}} \exp(-\xi^2 / 2)$. -/
noncomputable def gaussianWeight (ξ : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 ξ

/-- Definitional characterization of `gaussianWeight`. -/
theorem gaussianWeight_def (ξ : ℝ) :
    gaussianWeight ξ = ProbabilityTheory.gaussianPDFReal 0 1 ξ := rfl

/-- Explicit exponential formula for the standard Gaussian weight $W(\xi)$. -/
theorem gaussianWeight_eq_exp (ξ : ℝ) :
    gaussianWeight ξ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(ξ ^ 2 / 2)) :=
  TauCeti.Probability.gaussianPDFReal_zero_one ξ

/-- Strict positivity of the standard Gaussian weight $W(\xi) > 0$. -/
theorem gaussianWeight_pos (ξ : ℝ) : 0 < gaussianWeight ξ :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 ξ one_ne_zero

/-- Nonnegativity of the standard Gaussian weight $0 \le W(\xi)$. -/
theorem gaussianWeight_nonneg (ξ : ℝ) : 0 ≤ gaussianWeight ξ := (gaussianWeight_pos ξ).le

/-- Even symmetry of the standard Gaussian weight $W(-\xi) = W(\xi)$. -/
@[simp] theorem gaussianWeight_neg (ξ : ℝ) : gaussianWeight (-ξ) = gaussianWeight ξ :=
  TauCeti.Probability.gaussianPDFReal_zero_neg 1 ξ

/-- Ensemble average operator $\langle \alpha \rangle = \int \alpha(\xi)\,\mathrm{d}\gamma(\xi)$
against $\mathcal{N}(0, 1)$. -/
noncomputable def ensembleAvg (α : ℝ → ℝ) : ℝ :=
  ∫ ξ, α ξ ∂(ProbabilityTheory.gaussianReal 0 1)

/-- Definitional characterization of `ensembleAvg`. -/
theorem ensembleAvg_def (α : ℝ → ℝ) :
    ensembleAvg α = ∫ ξ, α ξ ∂(ProbabilityTheory.gaussianReal 0 1) := rfl

/-- Weighted Lebesgue integral representation `\eqref{eqn:ensemble-average}`:
$\langle \alpha(\xi) \rangle = \int_{-\infty}^\infty \alpha(\xi) W(\xi)\,\mathrm{d}\xi$. -/
theorem ensembleAvg_eq_integral_mul_gaussianWeight (α : ℝ → ℝ) :
    ensembleAvg α = ∫ ξ, α ξ * gaussianWeight ξ := by
  rw [ensembleAvg_def, ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [smul_eq_mul, mul_comm, gaussianWeight_def])

/-- The ensemble average of a deterministic constant equals that constant. -/
@[simp] theorem ensembleAvg_const (c : ℝ) : ensembleAvg (fun _ ↦ c) = c := by
  simp [ensembleAvg_def]

/-- Additivity of the ensemble average on Gaussian-integrable random variables. -/
theorem ensembleAvg_add {α β : ℝ → ℝ}
    (hα : MeasureTheory.Integrable α (ProbabilityTheory.gaussianReal 0 1))
    (hβ : MeasureTheory.Integrable β (ProbabilityTheory.gaussianReal 0 1)) :
    ensembleAvg (fun ξ ↦ α ξ + β ξ) = ensembleAvg α + ensembleAvg β :=
  MeasureTheory.integral_add hα hβ

/-- Subtraction linearity of the ensemble average on Gaussian-integrable random variables. -/
theorem ensembleAvg_sub {α β : ℝ → ℝ}
    (hα : MeasureTheory.Integrable α (ProbabilityTheory.gaussianReal 0 1))
    (hβ : MeasureTheory.Integrable β (ProbabilityTheory.gaussianReal 0 1)) :
    ensembleAvg (fun ξ ↦ α ξ - β ξ) = ensembleAvg α - ensembleAvg β :=
  MeasureTheory.integral_sub hα hβ

/-- Left scalar linearity of the ensemble average. -/
theorem ensembleAvg_const_mul (c : ℝ) (α : ℝ → ℝ) :
    ensembleAvg (fun ξ ↦ c * α ξ) = c * ensembleAvg α :=
  MeasureTheory.integral_const_mul c α

/-- Right scalar linearity of the ensemble average. -/
theorem ensembleAvg_mul_const (α : ℝ → ℝ) (c : ℝ) :
    ensembleAvg (fun ξ ↦ α ξ * c) = ensembleAvg α * c :=
  MeasureTheory.integral_mul_const c α

/-- Finite-sum linearity of the ensemble average on Gaussian-integrable families. -/
theorem ensembleAvg_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) (ProbabilityTheory.gaussianReal 0 1)) :
    ensembleAvg (fun ξ ↦ ∑ i ∈ s, f i ξ) = ∑ i ∈ s, ensembleAvg (f i) := by
  classical
  have hboth : (MeasureTheory.Integrable (fun ξ ↦ ∑ i ∈ s, f i ξ)
        (ProbabilityTheory.gaussianReal 0 1)) ∧
      ensembleAvg (fun ξ ↦ ∑ i ∈ s, f i ξ) = ∑ i ∈ s, ensembleAvg (f i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      have hsub := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ha_int := hf a (Finset.mem_insert_self a s)
      have hsum : (fun ξ ↦ ∑ i ∈ insert a s, f i ξ) = fun ξ ↦ f a ξ + ∑ i ∈ s, f i ξ :=
        funext fun _ ↦ Finset.sum_insert ha
      refine ⟨hsum ▸ ha_int.add hsub.1, ?_⟩
      rw [hsum, Finset.sum_insert ha, ensembleAvg_add ha_int hsub.1, hsub.2]
  exact hboth.2

/-- Every real polynomial is integrable against $\mathcal{N}(0, 1)$. -/
theorem integrable_eval_gaussianReal (q : Polynomial ℝ) :
    MeasureTheory.Integrable (fun ξ ↦ q.eval ξ) (ProbabilityTheory.gaussianReal 0 1) :=
  (TauCeti.memLp_two_eval_gaussianReal 0 1 q).integrable one_le_two

/-! ### 3. Basis Orthogonality, Squared Norms, Commutativity, and Triple Product Tensor -/

/-- Squared ensemble norm $\langle \Phi_p^2 \rangle$ of $\Phi_p$. -/
noncomputable def pcNormSq (p : ℕ) : ℝ := ensembleAvg (fun ξ ↦ (pcBasis p).eval ξ ^ 2)

/-- Definitional characterization of `pcNormSq`. -/
theorem pcNormSq_def (p : ℕ) : pcNormSq p = ensembleAvg (fun ξ ↦ (pcBasis p).eval ξ ^ 2) := rfl

/-- Exact factorial value of the squared Wiener–Hermite norm: $\langle \Phi_p^2 \rangle = p!$. -/
theorem pcNormSq_eq_factorial (p : ℕ) : pcNormSq p = (p.factorial : ℝ) := by
  rw [pcNormSq_def, ensembleAvg_def]
  simpa only [sq, eval_pcBasis, ↓reduceIte] using
    TauCeti.integral_hermite_mul_hermite_gaussianReal p p

/-- Unit squared norm of the zeroth basis polynomial: $\langle \Phi_0^2 \rangle = 1$. -/
@[simp] theorem pcNormSq_zero : pcNormSq 0 = 1 := by rw [pcNormSq_eq_factorial]; simp

/-- Strict positivity of every squared Wiener–Hermite basis norm. -/
theorem pcNormSq_pos (p : ℕ) : 0 < pcNormSq p := by
  rw [pcNormSq_eq_factorial]; exact Nat.cast_pos.mpr p.factorial_pos

/-- Every squared Wiener–Hermite basis norm is nonzero. -/
theorem pcNormSq_ne_zero (p : ℕ) : pcNormSq p ≠ 0 := (pcNormSq_pos p).ne'

/-- Orthogonality of the Wiener–Hermite basis:
$\langle \Phi_p \Phi_s \rangle = \langle \Phi_p^2 \rangle \delta_{ps}$. -/
theorem ensembleAvg_pcBasis_mul_pcBasis (p s : ℕ) :
    ensembleAvg (fun ξ ↦ (pcBasis p).eval ξ * (pcBasis s).eval ξ) =
      if p = s then pcNormSq p else 0 := by
  rw [ensembleAvg_def]
  simp only [eval_pcBasis, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  split_ifs with h
  · exact h ▸ (pcNormSq_eq_factorial p).symm
  · rfl

/-- Commutativity `\eqref{eqn:commutative}`:
$\langle \Phi_p \Phi_s \rangle = \langle \Phi_s \Phi_p \rangle$. -/
theorem ensembleAvg_pcBasis_comm (p s : ℕ) :
    ensembleAvg (fun ξ ↦ (pcBasis p).eval ξ * (pcBasis s).eval ξ) =
      ensembleAvg (fun ξ ↦ (pcBasis s).eval ξ * (pcBasis p).eval ξ) := by
  congr 1; ext ξ; ring

/-- Unit ensemble average of the zeroth basis polynomial: $\langle \Phi_0 \rangle = 1$. -/
theorem ensembleAvg_pcBasis_zero_idx : ensembleAvg (fun ξ ↦ (pcBasis 0).eval ξ) = 1 := by simp

/-- Zero ensemble average of positive-order basis polynomials: $\langle \Phi_p \rangle = 0$ for
$p > 0$. -/
theorem ensembleAvg_pcBasis_of_pos {p : ℕ} (hp : 0 < p) :
    ensembleAvg (fun ξ ↦ (pcBasis p).eval ξ) = 0 := by
  simpa only [pcBasis_zero, eval_one, mul_one, hp.ne', ↓reduceIte] using
    ensembleAvg_pcBasis_mul_pcBasis p 0

private lemma exists_sum_C_mul_pcBasis_of_degree_lt :
    ∀ (M : ℕ) {Q : Polynomial ℝ}, Q.degree < M →
      ∃ c : ℕ → ℝ, Q = ∑ k ∈ Finset.range M, Polynomial.C (c k) * pcBasis k
  | 0, Q, hQ => ⟨fun _ ↦ 0, by
      by_contra hne; rw [Finset.sum_range_zero] at hne; rw [degree_eq_natDegree hne] at hQ
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hQ)⟩
  | m + 1, Q, hQ => by
    let cm : ℝ := Q.coeff m
    let R : Polynomial ℝ := Q - Polynomial.C cm * pcBasis m
    have hR : R.degree < m := by
      by_contra hge; push Not at hge
      have hR0 : R ≠ 0 := degree_ne_bot.mp (ne_of_gt ((WithBot.bot_lt_coe m).trans_le hge))
      have hk : m ≤ R.natDegree := by rw [degree_eq_natDegree hR0] at hge; exact_mod_cast hge
      refine leadingCoeff_ne_zero.mpr hR0 ?_; rw [leadingCoeff]
      rcases eq_or_lt_of_le hk with heq | hgt
      · dsimp only [R, cm]
        rw [← heq, coeff_sub, coeff_C_mul, show (pcBasis m).coeff m = (pcBasis m).leadingCoeff by
            rw [leadingCoeff, natDegree_pcBasis], (monic_pcBasis m).leadingCoeff, mul_one, sub_self]
      · dsimp only [R]
        rw [coeff_sub, coeff_C_mul,
          coeff_eq_zero_of_degree_lt (hQ.trans_le (by exact_mod_cast hgt)),
          coeff_eq_zero_of_degree_lt (by rw [degree_pcBasis]; exact_mod_cast hgt), mul_zero,
          sub_zero]
    obtain ⟨c, hc⟩ := exists_sum_C_mul_pcBasis_of_degree_lt m hR
    refine ⟨fun k ↦ if k < m then c k else cm, ?_⟩
    rw [Finset.sum_range_succ]; dsimp only; rw [ite_eq_right (lt_irrefl m)]
    have hsum : ∑ k ∈ Finset.range m, Polynomial.C (if k < m then c k else cm) * pcBasis k = R :=
      hc ▸ Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_range.mp hk)]
    rw [hsum]; exact (sub_add_cancel Q _).symm

private lemma ensembleAvg_eval_mul_pcBasis_eq_zero_of_degree_lt {Q : Polynomial ℝ} {l : ℕ}
    (hQ : Q.degree < l) :
    ensembleAvg (fun ξ ↦ Q.eval ξ * (pcBasis l).eval ξ) = 0 := by
  obtain ⟨c, rfl⟩ := exists_sum_C_mul_pcBasis_of_degree_lt l hQ
  have hfun : (fun ξ ↦ (∑ k ∈ Finset.range l, Polynomial.C (c k) * pcBasis k).eval ξ *
        (pcBasis l).eval ξ) =
      fun ξ ↦ ∑ k ∈ Finset.range l, c k * ((pcBasis k).eval ξ * (pcBasis l).eval ξ) := by
    ext ξ; rw [eval_finsetSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, mul_assoc]
  rw [hfun, ensembleAvg_finset_sum _ fun k _ ↦
    (integrable_eval_gaussianReal (Polynomial.C (c k) * (pcBasis k * pcBasis l))).congr
      (Eventually.of_forall fun ξ ↦ by simp)]
  exact Finset.sum_eq_zero fun k hk ↦ by
    rw [ensembleAvg_const_mul, ensembleAvg_pcBasis_mul_pcBasis,
      ite_eq_right (Finset.mem_range.mp hk).ne, mul_zero]

/-- Triple-product Galerkin tensor $\langle \Phi_p \Phi_s \Phi_l \rangle$. -/
noncomputable def pcTriple (p s l : ℕ) : ℝ :=
  ensembleAvg (fun ξ ↦ (pcBasis p).eval ξ * (pcBasis s).eval ξ * (pcBasis l).eval ξ)

/-- Definitional characterization of `pcTriple`. -/
theorem pcTriple_def (p s l : ℕ) :
    pcTriple p s l =
      ensembleAvg (fun ξ ↦ (pcBasis p).eval ξ * (pcBasis s).eval ξ * (pcBasis l).eval ξ) := rfl

/-- Symmetry of `pcTriple` in its first two indices. -/
theorem pcTriple_comm_left (p s l : ℕ) : pcTriple p s l = pcTriple s p l := by
  rw [pcTriple_def, pcTriple_def]; congr 1; ext ξ; ring

/-- Symmetry of `pcTriple` in its last two indices. -/
theorem pcTriple_comm_right (p s l : ℕ) : pcTriple p s l = pcTriple p l s := by
  rw [pcTriple_def, pcTriple_def]; congr 1; ext ξ; ring

/-- Cyclic invariance of `pcTriple`. -/
theorem pcTriple_rotate (p s l : ℕ) : pcTriple p s l = pcTriple s l p := by
  rw [pcTriple_comm_left, pcTriple_comm_right]

/-- Specialization of `pcTriple` when its first index is `0`. -/
@[simp] theorem pcTriple_zero_left (s l : ℕ) :
    pcTriple 0 s l = if s = l then pcNormSq s else 0 := by
  simpa only [pcTriple_def, pcBasis_zero, eval_one, one_mul] using
    ensembleAvg_pcBasis_mul_pcBasis s l

/-- Specialization of `pcTriple` when its middle index is `0`. -/
@[simp] theorem pcTriple_zero_mid (p l : ℕ) :
    pcTriple p 0 l = if p = l then pcNormSq p else 0 := by
  rw [pcTriple_comm_left, pcTriple_zero_left]

/-- Specialization of `pcTriple` when its third index is `0`. -/
@[simp] theorem pcTriple_zero_right (p s : ℕ) :
    pcTriple p s 0 = if p = s then pcNormSq p else 0 := by
  rw [pcTriple_comm_right, pcTriple_zero_mid]

/-- Parity selection rule: $\langle \Phi_p \Phi_s \Phi_l \rangle = 0$ whenever $p + s + l$ is
odd. -/
theorem pcTriple_eq_zero_of_odd {p s l : ℕ} (hodd : Odd (p + s + l)) :
    pcTriple p s l = 0 := by
  have hsym : (ProbabilityTheory.gaussianReal 0 1).map (fun ξ : ℝ ↦ -ξ) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg : pcTriple p s l = -pcTriple p s l :=
    calc pcTriple p s l
        = ∫ ξ, (pcBasis p).eval ξ * (pcBasis s).eval ξ * (pcBasis l).eval ξ
            ∂((ProbabilityTheory.gaussianReal 0 1).map (fun ξ : ℝ ↦ -ξ)) := by
          rw [hsym, pcTriple_def, ensembleAvg_def]
      _ = ∫ ξ, (pcBasis p).eval (-ξ) * (pcBasis s).eval (-ξ) * (pcBasis l).eval (-ξ)
            ∂(ProbabilityTheory.gaussianReal 0 1) := by
          rw [integral_map (by fun_prop) (by fun_prop)]
      _ = ∫ ξ, -((pcBasis p).eval ξ * (pcBasis s).eval ξ * (pcBasis l).eval ξ)
            ∂(ProbabilityTheory.gaussianReal 0 1) := by
          congr 1; ext ξ
          rw [eval_pcBasis_neg, eval_pcBasis_neg, eval_pcBasis_neg]
          have hpow : (-1 : ℝ) ^ p * (-1 : ℝ) ^ s * (-1 : ℝ) ^ l = -1 := by
            rw [← pow_add, ← pow_add, hodd.neg_one_pow]
          linear_combination ((pcBasis p).eval ξ * (pcBasis s).eval ξ * (pcBasis l).eval ξ) * hpow
      _ = -pcTriple p s l := by rw [integral_neg, pcTriple_def, ensembleAvg_def]
  linarith

/-- Triangle degree selection rule: $\langle \Phi_p \Phi_s \Phi_l \rangle = 0$ whenever
$p + s < l$. -/
theorem pcTriple_eq_zero_of_add_lt {p s l : ℕ} (hlt : p + s < l) :
    pcTriple p s l = 0 := by
  have hdeg : (pcBasis p * pcBasis s).degree < l := by
    rw [degree_mul, degree_pcBasis, degree_pcBasis, ← Nat.cast_add]; exact_mod_cast hlt
  simpa only [pcTriple_def, eval_mul] using ensembleAvg_eval_mul_pcBasis_eq_zero_of_degree_lt hdeg

/-! ### 4. Polynomial Chaos Expansions, Galerkin Projection, `L²` Completeness, and Moments -/

/-- Truncated order-`P` Polynomial Chaos polynomial
$\sum_{p=0}^P A_p \Phi_p \in \mathbb{R}[X]$. -/
noncomputable def pcPoly (P : ℕ) (A : ℕ → ℝ) : Polynomial ℝ :=
  ∑ p ∈ Finset.range (P + 1), Polynomial.C (A p) * pcBasis p

/-- Pointwise evaluation $\sum_{p=0}^P A_p \Phi_p(\xi)$ of an order-`P` PC expansion. -/
noncomputable def pcEval (P : ℕ) (A : ℕ → ℝ) (ξ : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (P + 1), A p * (pcBasis p).eval ξ

/-- Definitional characterization of `pcPoly`. -/
theorem pcPoly_def (P : ℕ) (A : ℕ → ℝ) :
    pcPoly P A = ∑ p ∈ Finset.range (P + 1), Polynomial.C (A p) * pcBasis p := rfl

/-- Definitional characterization of `pcEval`. -/
theorem pcEval_def (P : ℕ) (A : ℕ → ℝ) (ξ : ℝ) :
    pcEval P A ξ = ∑ p ∈ Finset.range (P + 1), A p * (pcBasis p).eval ξ := rfl

/-- Evaluation of the polynomial `pcPoly P A` agrees with `pcEval P A`. -/
@[simp] theorem eval_pcPoly (P : ℕ) (A : ℕ → ℝ) (ξ : ℝ) :
    (pcPoly P A).eval ξ = pcEval P A ξ := by
  simp [pcPoly_def, pcEval_def, eval_finsetSum]

/-- Zeroth-order PC evaluation equals the deterministic mode `A 0`. -/
@[simp] theorem pcEval_zero_order (A : ℕ → ℝ) (ξ : ℝ) : pcEval 0 A ξ = A 0 := by simp [pcEval_def]

/-- Pointwise additivity of `pcEval` in the coefficient sequence. -/
theorem pcEval_add (P : ℕ) (A B : ℕ → ℝ) (ξ : ℝ) :
    pcEval P (fun p ↦ A p + B p) ξ = pcEval P A ξ + pcEval P B ξ := by
  simp only [pcEval_def, add_mul, Finset.sum_add_distrib]

/-- Pointwise subtraction linearity of `pcEval` in the coefficient sequence. -/
theorem pcEval_sub (P : ℕ) (A B : ℕ → ℝ) (ξ : ℝ) :
    pcEval P (fun p ↦ A p - B p) ξ = pcEval P A ξ - pcEval P B ξ := by
  simp only [pcEval_def, sub_mul, Finset.sum_sub_distrib]

/-- Pointwise scalar linearity of `pcEval` in the coefficient sequence. -/
theorem pcEval_const_mul (P : ℕ) (c : ℝ) (A : ℕ → ℝ) (ξ : ℝ) :
    pcEval P (fun p ↦ c * A p) ξ = c * pcEval P A ξ := by
  simp only [pcEval_def, mul_assoc, ← Finset.mul_sum]

/-- An order-`P` Polynomial Chaos polynomial has degree at most `P`. -/
theorem degree_pcPoly_le (P : ℕ) (A : ℕ → ℝ) : (pcPoly P A).degree ≤ P := by
  rw [pcPoly_def]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun p hp ↦ (degree_mul_le _ _).trans ?_)
  have hp' : p ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  exact (add_le_add degree_C_le (degree_pcBasis p).le).trans (by simpa using hp')

/-- An order-`P` Polynomial Chaos polynomial has `natDegree` at most `P`. -/
theorem natDegree_pcPoly_le (P : ℕ) (A : ℕ → ℝ) : (pcPoly P A).natDegree ≤ P :=
  natDegree_le_of_degree_le (degree_pcPoly_le P A)

/-- Integrability of `pcEval P A` multiplied by `(pcBasis l).eval` against $\mathcal{N}(0, 1)$. -/
theorem integrable_pcEval_mul_pcBasis (P : ℕ) (A : ℕ → ℝ) (l : ℕ) :
    MeasureTheory.Integrable (fun ξ ↦ pcEval P A ξ * (pcBasis l).eval ξ)
      (ProbabilityTheory.gaussianReal 0 1) :=
  (integrable_eval_gaussianReal (pcPoly P A * pcBasis l)).congr
    (Eventually.of_forall fun ξ ↦ by simp)

/-- Integrability of a product of two PC expansions against a basis function under
$\mathcal{N}(0, 1)$. -/
theorem integrable_pcEval_mul_pcEval_mul_pcBasis (P : ℕ) (A B : ℕ → ℝ) (l : ℕ) :
    MeasureTheory.Integrable (fun ξ ↦ pcEval P A ξ * pcEval P B ξ * (pcBasis l).eval ξ)
      (ProbabilityTheory.gaussianReal 0 1) :=
  (integrable_eval_gaussianReal (pcPoly P A * pcPoly P B * pcBasis l)).congr
    (Eventually.of_forall fun ξ ↦ by simp)

/-- Stochastic Galerkin orthogonality identity `\eqref{eqn:orthogonal}`:
$\langle A(\theta) \Phi_l \rangle = A_l \langle \Phi_l^2 \rangle$ for $0 \le l \le P$. -/
theorem ensembleAvg_pcEval_mul_pcBasis {P l : ℕ} (hl : l ≤ P) (A : ℕ → ℝ) :
    ensembleAvg (fun ξ ↦ pcEval P A ξ * (pcBasis l).eval ξ) = A l * pcNormSq l := by
  have hfun : (fun ξ ↦ pcEval P A ξ * (pcBasis l).eval ξ) =
      fun ξ ↦ ∑ p ∈ Finset.range (P + 1), A p * ((pcBasis p).eval ξ * (pcBasis l).eval ξ) := by
    ext ξ; rw [pcEval_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hfun, ensembleAvg_finset_sum _ fun p _ ↦
    (integrable_eval_gaussianReal (Polynomial.C (A p) * (pcBasis p * pcBasis l))).congr
      (Eventually.of_forall fun ξ ↦ by simp)]
  rw [Finset.sum_eq_single l
    (fun p _ hpl ↦ by
      rw [ensembleAvg_const_mul, ensembleAvg_pcBasis_mul_pcBasis, ite_eq_right hpl, mul_zero])
    (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hnot)]
  rw [ensembleAvg_const_mul, ensembleAvg_pcBasis_mul_pcBasis, ite_eq_left rfl]

/-- Any order-`P` PC polynomial with a nonzero mode $A_p \ne 0$ ($1 \le p \le P$) is
non-constant. -/
theorem pcPoly_ne_C_of_exists_ne_zero {P : ℕ} {A : ℕ → ℝ}
    (h : ∃ p ∈ Finset.Icc 1 P, A p ≠ 0) (c : ℝ) :
    pcPoly P A ≠ Polynomial.C c := by
  obtain ⟨p, hpIcc, hAp⟩ := h
  rw [Finset.mem_Icc] at hpIcc
  intro hEq
  have h1 := ensembleAvg_pcEval_mul_pcBasis hpIcc.2 A
  have hfun : (fun ξ ↦ pcEval P A ξ * (pcBasis p).eval ξ) = fun ξ ↦ c * (pcBasis p).eval ξ :=
    funext fun ξ ↦ by rw [← eval_pcPoly, hEq, eval_C]
  rw [hfun, ensembleAvg_const_mul, ensembleAvg_pcBasis_of_pos (by omega), mul_zero] at h1
  exact mul_ne_zero hAp (pcNormSq_ne_zero p) h1.symm

/-- Any order-`P` PC polynomial with a nonzero mode $A_p \ne 0$ ($1 \le p \le P$) has
`natDegree` at least `1`. -/
theorem one_le_natDegree_pcPoly_of_exists_ne_zero {P : ℕ} {A : ℕ → ℝ}
    (h : ∃ p ∈ Finset.Icc 1 P, A p ≠ 0) :
    1 ≤ (pcPoly P A).natDegree := by
  by_contra hlt
  exact pcPoly_ne_C_of_exists_ne_zero h ((pcPoly P A).coeff 0)
    (eq_C_of_natDegree_eq_zero (by omega))

/-- Stochastic Galerkin coordinate projection
$A_l = \langle \alpha \Phi_l \rangle / \langle \Phi_l^2 \rangle$. -/
noncomputable def galerkinProj (α : ℝ → ℝ) (l : ℕ) : ℝ :=
  ensembleAvg (fun ξ ↦ α ξ * (pcBasis l).eval ξ) / pcNormSq l

/-- Definitional characterization of `galerkinProj`. -/
theorem galerkinProj_def (α : ℝ → ℝ) (l : ℕ) :
    galerkinProj α l = ensembleAvg (fun ξ ↦ α ξ * (pcBasis l).eval ξ) / pcNormSq l := rfl

/-- Exact recovery of mode `A l` via Galerkin projection for $0 \le l \le P$. -/
@[simp] theorem galerkinProj_pcEval {P l : ℕ} (hl : l ≤ P) (A : ℕ → ℝ) :
    galerkinProj (pcEval P A) l = A l := by
  rw [galerkinProj_def, ensembleAvg_pcEval_mul_pcBasis hl,
    mul_div_cancel_right₀ _ (pcNormSq_ne_zero l)]

/-- Uniqueness of PC expansion coefficients on $0 \le l \le P$. -/
theorem eq_of_pcEval_eq {P : ℕ} {A B : ℕ → ℝ} (h : ∀ ξ, pcEval P A ξ = pcEval P B ξ)
    {l : ℕ} (hl : l ≤ P) : A l = B l := by
  rw [← galerkinProj_pcEval hl A, ← galerkinProj_pcEval hl B, funext h]

/-- Distributivity `\eqref{eqn:distributive}` of Galerkin projection for integrable random
variables. -/
theorem ensembleAvg_add_mul_pcBasis {A B : ℝ → ℝ} (l : ℕ)
    (hA : MeasureTheory.Integrable (fun ξ ↦ A ξ * (pcBasis l).eval ξ)
      (ProbabilityTheory.gaussianReal 0 1))
    (hB : MeasureTheory.Integrable (fun ξ ↦ B ξ * (pcBasis l).eval ξ)
      (ProbabilityTheory.gaussianReal 0 1)) :
    ensembleAvg (fun ξ ↦ (A ξ + B ξ) * (pcBasis l).eval ξ) =
      ensembleAvg (fun ξ ↦ A ξ * (pcBasis l).eval ξ) +
        ensembleAvg (fun ξ ↦ B ξ * (pcBasis l).eval ξ) := by
  simpa only [add_mul] using ensembleAvg_add hA hB

/-- Distributivity `\eqref{eqn:distributive}` specialized to finite PC expansions. -/
theorem ensembleAvg_pcEval_add_mul_pcBasis (P : ℕ) (A B : ℕ → ℝ) (l : ℕ) :
    ensembleAvg (fun ξ ↦ (pcEval P A ξ + pcEval P B ξ) * (pcBasis l).eval ξ) =
      ensembleAvg (fun ξ ↦ pcEval P A ξ * (pcBasis l).eval ξ) +
        ensembleAvg (fun ξ ↦ pcEval P B ξ * (pcBasis l).eval ξ) :=
  ensembleAvg_add_mul_pcBasis l (integrable_pcEval_mul_pcBasis P A l)
    (integrable_pcEval_mul_pcBasis P B l)

/-- Bilinear Galerkin projection of a product of two order-`P` PC expansions onto $\Phi_l$. -/
theorem ensembleAvg_pcEval_mul_pcEval_mul_pcBasis (P : ℕ) (A B : ℕ → ℝ) (l : ℕ) :
    ensembleAvg (fun ξ ↦ pcEval P A ξ * pcEval P B ξ * (pcBasis l).eval ξ) =
      ∑ p ∈ Finset.range (P + 1), ∑ s ∈ Finset.range (P + 1), A p * B s * pcTriple p s l := by
  have hfun : (fun ξ ↦ pcEval P A ξ * pcEval P B ξ * (pcBasis l).eval ξ) =
      fun ξ ↦ ∑ p ∈ Finset.range (P + 1),
        A p * (pcBasis p).eval ξ * pcEval P B ξ * (pcBasis l).eval ξ := by
    ext ξ; simp only [pcEval_def, Finset.sum_mul]
  rw [hfun, ensembleAvg_finset_sum _ fun p _ ↦
    (integrable_eval_gaussianReal
      (Polynomial.C (A p) * pcBasis p * pcPoly P B * pcBasis l)).congr
      (Eventually.of_forall fun ξ ↦ by simp)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfun2 : (fun ξ ↦ A p * (pcBasis p).eval ξ * pcEval P B ξ * (pcBasis l).eval ξ) =
      fun ξ ↦ ∑ s ∈ Finset.range (P + 1),
        (A p * B s) * ((pcBasis p).eval ξ * (pcBasis s).eval ξ * (pcBasis l).eval ξ) := by
    ext ξ; rw [pcEval_def, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun2, ensembleAvg_finset_sum _ fun s _ ↦
    (integrable_eval_gaussianReal
      (Polynomial.C (A p * B s) * (pcBasis p * (pcBasis s * pcBasis l)))).congr
      (Eventually.of_forall fun ξ ↦ by simp [mul_assoc])]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [ensembleAvg_const_mul, pcTriple_def]

/-- Order-`P` PC expansion represented in $L^2(\mathcal{N}(0, 1))$. -/
noncomputable def pcChaosLp (P : ℕ) (A : ℕ → ℝ) :
    MeasureTheory.Lp ℝ 2 (ProbabilityTheory.gaussianReal 0 1) :=
  ((TauCeti.memLp_two_eval_gaussianReal 0 1 (pcPoly P A)).ae_eq
    (Eventually.of_forall fun ξ ↦ eval_pcPoly P A ξ)).toLp (pcEval P A)

/-- Definitional characterization of `pcChaosLp`. -/
theorem pcChaosLp_def (P : ℕ) (A : ℕ → ℝ) :
    pcChaosLp P A =
      ((TauCeti.memLp_two_eval_gaussianReal 0 1 (pcPoly P A)).ae_eq
        (Eventually.of_forall fun ξ ↦ eval_pcPoly P A ξ)).toLp (pcEval P A) := rfl

/-- Almost-everywhere evaluation of `pcChaosLp P A` agrees with `pcEval P A`. -/
theorem coeFn_pcChaosLp (P : ℕ) (A : ℕ → ℝ) :
    ⇑(pcChaosLp P A) =ᵐ[ProbabilityTheory.gaussianReal 0 1] pcEval P A := by
  rw [pcChaosLp_def]; exact MemLp.coeFn_toLp _

private lemma lp_coeFn_finset_sum {ι : Type*} (s : Finset ι)
    (v : ι → MeasureTheory.Lp ℝ 2 (ProbabilityTheory.gaussianReal 0 1)) :
    ⇑(∑ i ∈ s, v i) =ᵐ[ProbabilityTheory.gaussianReal 0 1] fun ξ ↦ ∑ i ∈ s, v i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 (ProbabilityTheory.gaussianReal 0 1)] with ξ hξ
    rw [hξ, Pi.zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [MeasureTheory.Lp.coeFn_add (v a) (∑ i ∈ s, v i), ih] with ξ hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

/-- `L²(N(0, 1))` convergence of truncated Wiener–Hermite expansions to $f$ as $P \to \infty$. -/
theorem tendsto_pcChaosLp_galerkinProj
    (f : MeasureTheory.Lp ℝ 2 (ProbabilityTheory.gaussianReal 0 1)) :
    Filter.Tendsto (fun P : ℕ ↦ pcChaosLp P (galerkinProj f)) Filter.atTop (nhds f) := by
  have hsum := (TauCeti.hasSum_gaussianHermite_expansion (𝕜 := ℝ) f).tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)
  refine hsum.congr fun P ↦ ?_
  rw [Function.comp_apply, MeasureTheory.Lp.ext_iff]
  have hcoe_sum := lp_coeFn_finset_sum (Finset.range (P + 1)) fun p ↦
    (∫ x : ℝ, (algebraMap ℝ ℝ) (aeval x (Polynomial.hermite p) / Real.sqrt (p.factorial : ℝ)) *
      f x ∂(ProbabilityTheory.gaussianReal 0 1)) • TauCeti.gaussianHermiteHilbertBasis ℝ p
  have hterm : ∀ p ∈ Finset.range (P + 1),
      ∀ᵐ ξ ∂(ProbabilityTheory.gaussianReal 0 1),
        ((∫ x : ℝ, (algebraMap ℝ ℝ)
            (aeval x (Polynomial.hermite p) / Real.sqrt (p.factorial : ℝ)) * f x
            ∂(ProbabilityTheory.gaussianReal 0 1)) • TauCeti.gaussianHermiteHilbertBasis ℝ p) ξ =
          galerkinProj f p * (pcBasis p).eval ξ := fun p _ ↦ by
    let c : ℝ := ∫ x : ℝ, (algebraMap ℝ ℝ)
      (aeval x (Polynomial.hermite p) / Real.sqrt (p.factorial : ℝ)) * f x
      ∂(ProbabilityTheory.gaussianReal 0 1)
    filter_upwards [MeasureTheory.Lp.coeFn_smul c (TauCeti.gaussianHermiteHilbertBasis ℝ p),
      TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ p] with ξ hsmul hbasis
    rw [hsmul, Pi.smul_apply, hbasis, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
      ← eval_pcBasis]
    have hfac : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr p.factorial_pos
    have hsq : Real.sqrt (p.factorial : ℝ) * Real.sqrt (p.factorial : ℝ) = pcNormSq p := by
      rw [Real.mul_self_sqrt hfac.le, pcNormSq_eq_factorial]
    have hint : c =
        ensembleAvg (fun x ↦ f x * (pcBasis p).eval x) / Real.sqrt (p.factorial : ℝ) := by
      rw [ensembleAvg_def, ← MeasureTheory.integral_div]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Algebra.algebraMap_self, RingHom.id_apply, ← eval_pcBasis]; ring)
    rw [hint, galerkinProj_def, ← hsq]
    field_simp [(Real.sqrt_pos.mpr hfac).ne']
  rw [← Filter.eventually_all_finset] at hterm
  filter_upwards [hcoe_sum, hterm, coeFn_pcChaosLp P (galerkinProj f)] with ξ h1 h2 h3
  rw [h1, h3, pcEval_def]
  exact Finset.sum_congr rfl h2

/-- Statistical moment $\mu_m[\alpha] = \langle (\alpha - \beta)^m \rangle$ (`\eqref{eqn:moment}`),
with $\beta = 0$ when $m = 1$ and $\beta = \langle \alpha \rangle$ otherwise. -/
noncomputable def pcMoment (m : ℕ) (α : ℝ → ℝ) : ℝ :=
  ensembleAvg (fun ξ ↦ (α ξ - if m = 1 then 0 else ensembleAvg α) ^ m)

/-- Definitional characterization of `pcMoment`. -/
theorem pcMoment_def (m : ℕ) (α : ℝ → ℝ) :
    pcMoment m α = ensembleAvg (fun ξ ↦ (α ξ - if m = 1 then 0 else ensembleAvg α) ^ m) := rfl

/-- First statistical moment equals the ensemble average. -/
@[simp] theorem pcMoment_one (α : ℝ → ℝ) : pcMoment 1 α = ensembleAvg α := by simp [pcMoment_def]

/-- Central moment characterization of `pcMoment m α` for $m \ne 1$. -/
theorem pcMoment_of_ne_one {m : ℕ} (hm : m ≠ 1) (α : ℝ → ℝ) :
    pcMoment m α = ensembleAvg (fun ξ ↦ (α ξ - ensembleAvg α) ^ m) := by
  simp [pcMoment_def, hm]

/-- Expected value of an order-`P` PC expansion equals its zeroth coefficient `A 0`. -/
@[simp] theorem ensembleAvg_pcEval (P : ℕ) (A : ℕ → ℝ) : ensembleAvg (pcEval P A) = A 0 := by
  simpa only [pcBasis_zero, eval_one, mul_one, pcNormSq_zero] using
    ensembleAvg_pcEval_mul_pcBasis (Nat.zero_le P) A

/-- Mean formula `\eqref{eqn:mean}`: $\mu_1[A] = A_0$. -/
theorem pcMoment_one_pcEval (P : ℕ) (A : ℕ → ℝ) : pcMoment 1 (pcEval P A) = A 0 := by simp

/-- Variance identity $\mu_2[A] = \langle A^2 \rangle - \langle A \rangle^2$. -/
theorem pcMoment_two_pcEval_eq_sub (P : ℕ) (A : ℕ → ℝ) :
    pcMoment 2 (pcEval P A) =
      ensembleAvg (fun ξ ↦ pcEval P A ξ ^ 2) - ensembleAvg (pcEval P A) ^ 2 := by
  rw [pcMoment_of_ne_one (by decide : (2 : ℕ) ≠ 1)]
  set μ := ensembleAvg (pcEval P A)
  have hint2 : MeasureTheory.Integrable (fun ξ ↦ pcEval P A ξ ^ 2)
      (ProbabilityTheory.gaussianReal 0 1) :=
    (integrable_eval_gaussianReal (pcPoly P A ^ 2)).congr (Eventually.of_forall fun ξ ↦ by simp)
  have hint1 : MeasureTheory.Integrable (fun ξ ↦ 2 * μ * pcEval P A ξ)
      (ProbabilityTheory.gaussianReal 0 1) :=
    (integrable_eval_gaussianReal (Polynomial.C (2 * μ) * pcPoly P A)).congr
      (Eventually.of_forall fun ξ ↦ by simp)
  have hfun : (fun ξ ↦ (pcEval P A ξ - μ) ^ 2) =
      fun ξ ↦ (pcEval P A ξ ^ 2 - 2 * μ * pcEval P A ξ) + μ ^ 2 := funext fun ξ ↦ by ring
  rw [hfun, ensembleAvg_add (α := fun ξ ↦ pcEval P A ξ ^ 2 - 2 * μ * pcEval P A ξ)
      (β := fun _ ↦ μ ^ 2) (hint2.sub hint1) (integrable_const _),
    ensembleAvg_sub hint2 hint1, ensembleAvg_const_mul, ensembleAvg_const]
  ring

private lemma ensembleAvg_pcEval_sq (P : ℕ) (A : ℕ → ℝ) :
    ensembleAvg (fun ξ ↦ pcEval P A ξ ^ 2) =
      ∑ p ∈ Finset.range (P + 1), A p ^ 2 * pcNormSq p := by
  have h := ensembleAvg_pcEval_mul_pcEval_mul_pcBasis P A A 0
  simp only [pcBasis_zero, eval_one, mul_one, ← sq, pcTriple_zero_right] at h
  rw [h]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.sum_eq_single p (fun s _ hsp ↦ by rw [ite_eq_right hsp.symm, mul_zero])
    (fun hnot ↦ absurd hp hnot), ite_eq_left rfl, sq]

/-- Closed-form variance `\eqref{eqn:variance}`:
$\mu_2[A] = \sum_{p=1}^P A_p^2 \langle \Phi_p^2 \rangle$. -/
theorem pcMoment_two_pcEval (P : ℕ) (A : ℕ → ℝ) :
    pcMoment 2 (pcEval P A) = ∑ p ∈ Finset.Icc 1 P, A p ^ 2 * pcNormSq p := by
  rw [pcMoment_two_pcEval_eq_sub, ensembleAvg_pcEval_sq, ensembleAvg_pcEval]
  have hsplit : Finset.range (P + 1) = insert 0 (Finset.Icc 1 P) := by
    ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), pcNormSq_zero, mul_one]; ring

/-- Nonnegativity of the PC variance $\mu_2[A] \ge 0$. -/
theorem pcMoment_two_pcEval_nonneg (P : ℕ) (A : ℕ → ℝ) : 0 ≤ pcMoment 2 (pcEval P A) :=
  pcMoment_two_pcEval P A ▸ Finset.sum_nonneg fun p _ ↦ mul_nonneg (sq_nonneg _) (pcNormSq_pos p).le

/-- Vanishing fourth central moment forces vanishing variance:
$\mu_4[A] = 0 \implies \mu_2[A] = 0$. -/
theorem pcMoment_two_eq_zero_of_pcMoment_four_eq_zero (P : ℕ) (A : ℕ → ℝ)
    (h4 : pcMoment 4 (pcEval P A) = 0) :
    pcMoment 2 (pcEval P A) = 0 := by
  rw [pcMoment_of_ne_one (by decide : (4 : ℕ) ≠ 1), ensembleAvg_def] at h4
  have hint4 : MeasureTheory.Integrable (fun ξ ↦ (pcEval P A ξ - ensembleAvg (pcEval P A)) ^ 4)
      (ProbabilityTheory.gaussianReal 0 1) :=
    (integrable_eval_gaussianReal
      ((pcPoly P A - Polynomial.C (ensembleAvg (pcEval P A))) ^ 4)).congr
      (Eventually.of_forall fun ξ ↦ by simp)
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint4).mp h4
  rw [pcMoment_of_ne_one (by decide : (2 : ℕ) ≠ 1), ensembleAvg_def]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ξ hξ
  have h0 : pcEval P A ξ - ensembleAvg (pcEval P A) = 0 :=
    (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hξ
  exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mpr h0

/-! ### 5. Gauss–Hermite Quadrature and Node Growth -/

/-- The `j`-th ascending `N`-point Gauss–Hermite quadrature node $\xi_j$ (zero of $\Phi_N$). -/
noncomputable def gaussHermiteNode (N : ℕ) (j : Fin N) : ℝ :=
  Polynomial.probabilistsHermiteZero N j

/-- Definitional characterization of `gaussHermiteNode`. -/
theorem gaussHermiteNode_def (N : ℕ) (j : Fin N) :
    gaussHermiteNode N j = Polynomial.probabilistsHermiteZero N j := rfl

/-- Linear functional $q \mapsto \langle q(\xi) \rangle$ on $\mathbb{R}[X]$. -/
noncomputable def gaussianPolyIntegral : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun q := ensembleAvg (fun ξ ↦ q.eval ξ)
  map_add' p q := by
    simpa only [eval_add] using
      ensembleAvg_add (integrable_eval_gaussianReal p) (integrable_eval_gaussianReal q)
  map_smul' c q := by
    simpa only [eval_smul, smul_eq_mul, RingHom.id_apply] using
      ensembleAvg_const_mul c (fun ξ ↦ q.eval ξ)

/-- Evaluation of `gaussianPolyIntegral` as the ensemble average of `q.eval`. -/
@[simp] theorem gaussianPolyIntegral_apply (q : Polynomial ℝ) :
    gaussianPolyIntegral q = ensembleAvg (fun ξ ↦ q.eval ξ) := rfl

/-- The `j`-th Christoffel number $\lambda_j$ of `N`-point Gauss–Hermite quadrature. -/
noncomputable def gaussHermiteChristoffel (N : ℕ) (j : Fin N) : ℝ :=
  Polynomial.christoffelNumber gaussianPolyIntegral (gaussHermiteNode N) j

/-- Definitional characterization of `gaussHermiteChristoffel`. -/
theorem gaussHermiteChristoffel_def (N : ℕ) (j : Fin N) :
    gaussHermiteChristoffel N j =
      Polynomial.christoffelNumber gaussianPolyIntegral (gaussHermiteNode N) j := rfl

/-- Quadrature weight $w_j = \lambda_j / W(\xi_j)$ matching equation `\eqref{eqn:pc-flux}`. -/
noncomputable def gaussHermiteWeight (N : ℕ) (j : Fin N) : ℝ :=
  gaussHermiteChristoffel N j / gaussianWeight (gaussHermiteNode N j)

/-- Definitional characterization of `gaussHermiteWeight`. -/
theorem gaussHermiteWeight_def (N : ℕ) (j : Fin N) :
    gaussHermiteWeight N j =
      gaussHermiteChristoffel N j / gaussianWeight (gaussHermiteNode N j) := rfl

/-- `N`-point Gauss–Hermite quadrature operator $\sum_{j=1}^N w_j f(\xi_j) W(\xi_j)$. -/
noncomputable def gaussHermiteQuad (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin N, gaussHermiteWeight N j * f (gaussHermiteNode N j) *
    gaussianWeight (gaussHermiteNode N j)

/-- Definitional characterization of `gaussHermiteQuad`. -/
theorem gaussHermiteQuad_def (N : ℕ) (f : ℝ → ℝ) :
    gaussHermiteQuad N f =
      ∑ j : Fin N, gaussHermiteWeight N j * f (gaussHermiteNode N j) *
        gaussianWeight (gaussHermiteNode N j) := rfl

/-- Equivalence between $w_j f(\xi_j) W(\xi_j)$ quadrature and the Christoffel sum
$\sum_{j=1}^N \lambda_j f(\xi_j)$. -/
theorem gaussHermiteQuad_eq_sum_christoffel (N : ℕ) (f : ℝ → ℝ) :
    gaussHermiteQuad N f = ∑ j : Fin N, gaussHermiteChristoffel N j * f (gaussHermiteNode N j) :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [gaussHermiteWeight_def]; field_simp [(gaussianWeight_pos (gaussHermiteNode N j)).ne']

private lemma pcBasis_eq_nodal (N : ℕ) :
    pcBasis N = Polynomial.C 1 * Lagrange.nodal Finset.univ (gaussHermiteNode N) := by
  have hinj : Function.Injective (gaussHermiteNode N) :=
    (Polynomial.strictMono_probabilistsHermiteZero N).injective
  have hnd : (pcBasis N).roots.Nodup := Polynomial.nodup_roots_hermiteℝ N
  have himg : Finset.univ.image (gaussHermiteNode N) = (pcBasis N).roots.toFinset :=
    Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, mem_roots (pcBasis_ne_zero N), IsRoot.def, pcBasis_def,
          gaussHermiteNode_def]
        exact Polynomial.eval_probabilistsHermiteZero N j)
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, pcBasis_def,
            Polynomial.card_roots_toFinset_hermiteℝ])
  have hval : (pcBasis N).roots.toFinset.val = (pcBasis N).roots := Multiset.dedup_eq_self.mpr hnd
  conv_lhs => rw [pcBasis_def, (Polynomial.splits_hermiteℝ N).eq_prod_roots]
  rw [← pcBasis_def, (monic_pcBasis N).leadingCoeff, ← hval, ← himg, Lagrange.nodal,
    ← Finset.prod_eq_multiset_prod, Finset.prod_image fun _ _ _ _ hij ↦ hinj hij]

private lemma gaussianPolyIntegral_pcBasis_mul_eq_zero {N : ℕ} {Q : Polynomial ℝ}
    (hQ : Q.degree < N) : gaussianPolyIntegral (pcBasis N * Q) = 0 := by
  simpa only [gaussianPolyIntegral_apply, eval_mul, mul_comm ((pcBasis N).eval _)] using
    ensembleAvg_eval_mul_pcBasis_eq_zero_of_degree_lt hQ

private lemma gaussianPolyIntegral_sq_pos {q : Polynomial ℝ} (hq : q ≠ 0) :
    0 < gaussianPolyIntegral (q ^ 2) := by
  have hdeg : q.degree < (q.natDegree + 1 : ℕ) := by
    rw [degree_eq_natDegree hq]; exact_mod_cast Nat.lt_succ_self q.natDegree
  obtain ⟨A, hA⟩ := exists_sum_C_mul_pcBasis_of_degree_lt (q.natDegree + 1) hdeg
  have hqp : q = pcPoly q.natDegree A := hA
  have hex : ∃ p ∈ Finset.range (q.natDegree + 1), A p ≠ 0 := by
    by_contra hzero; push Not at hzero; apply hq; rw [hqp, pcPoly_def]
    exact Finset.sum_eq_zero fun p hp ↦ by rw [hzero p hp, map_zero, zero_mul]
  obtain ⟨p₀, hp₀, hAp₀⟩ := hex
  rw [gaussianPolyIntegral_apply, hqp,
    show (fun ξ ↦ (pcPoly q.natDegree A ^ 2).eval ξ) = fun ξ ↦ pcEval q.natDegree A ξ ^ 2 from
      funext fun ξ ↦ by simp, ensembleAvg_pcEval_sq]
  exact Finset.sum_pos' (fun p _ ↦ mul_nonneg (sq_nonneg _) (pcNormSq_pos p).le)
    ⟨p₀, hp₀, mul_pos (sq_pos_of_ne_zero hAp₀) (pcNormSq_pos p₀)⟩

/-- Strict positivity of every Gauss–Hermite Christoffel number $\lambda_j > 0$. -/
theorem gaussHermiteChristoffel_pos (N : ℕ) (j : Fin N) : 0 < gaussHermiteChristoffel N j :=
  Polynomial.christoffelNumber_pos one_ne_zero
    (Polynomial.strictMono_probabilistsHermiteZero N).injective (pcBasis_eq_nodal N)
    (fun _ hQ ↦ gaussianPolyIntegral_pcBasis_mul_eq_zero hQ)
    (fun _ hq ↦ gaussianPolyIntegral_sq_pos hq) j

/-- Strict positivity of every Gauss–Hermite quadrature weight $w_j > 0$. -/
theorem gaussHermiteWeight_pos (N : ℕ) (j : Fin N) : 0 < gaussHermiteWeight N j :=
  div_pos (gaussHermiteChristoffel_pos N j) (gaussianWeight_pos _)

/-- Exactness of `N`-point Gauss–Hermite quadrature on all polynomials of degree $< 2N$. -/
theorem gaussHermiteQuad_exact {N : ℕ} {q : Polynomial ℝ} (hq : q.degree < (2 * N : ℕ)) :
    gaussHermiteQuad N (fun ξ ↦ q.eval ξ) = ensembleAvg (fun ξ ↦ q.eval ξ) := by
  rw [gaussHermiteQuad_eq_sum_christoffel, ← gaussianPolyIntegral_apply]
  exact (Polynomial.quadrature_exact_of_degree_lt_two_mul one_ne_zero
    (Polynomial.strictMono_probabilistsHermiteZero N).injective (pcBasis_eq_nodal N)
    (fun _ hQ ↦ gaussianPolyIntegral_pcBasis_mul_eq_zero hQ) (by simpa using hq)).symm

/-- `(P + 1)`-point Gauss–Hermite quadrature evaluates $\langle \Phi_l^2 \rangle$ exactly for all
$l \le P$. -/
theorem gaussHermiteQuad_pcBasis_sq {P l : ℕ} (hl : l ≤ P) :
    gaussHermiteQuad (P + 1) (fun ξ ↦ (pcBasis l).eval ξ ^ 2) = pcNormSq l := by
  have hdeg : (pcBasis l ^ 2).degree < (2 * (P + 1) : ℕ) := by
    rw [degree_pow, degree_pcBasis, nsmul_eq_mul, ← Nat.cast_ofNat, ← Nat.cast_mul]
    exact_mod_cast (by omega : 2 * l < 2 * (P + 1))
  simpa only [eval_pow, pcNormSq_def] using gaussHermiteQuad_exact hdeg

/-- `N`-point Gauss–Hermite quadrature evaluates $\langle \Phi_p \Phi_s \Phi_l \rangle$ exactly
whenever $p, s, l \le P$ and $3P < 2N$. -/
theorem gaussHermiteQuad_pcTriple {P N p s l : ℕ} (hp : p ≤ P) (hs : s ≤ P) (hl : l ≤ P)
    (hN : 3 * P < 2 * N) :
    gaussHermiteQuad N (fun ξ ↦ (pcBasis p).eval ξ * (pcBasis s).eval ξ * (pcBasis l).eval ξ) =
      pcTriple p s l := by
  have hdeg : (pcBasis p * pcBasis s * pcBasis l).degree < (2 * N : ℕ) := by
    rw [degree_mul, degree_mul, degree_pcBasis, degree_pcBasis, degree_pcBasis, ← Nat.cast_add,
      ← Nat.cast_add]
    exact_mod_cast (by omega : p + s + l < 2 * N)
  simpa only [eval_mul, pcTriple_def] using gaussHermiteQuad_exact hdeg

/-- `(P + 1)`-point Gauss–Hermite quadrature evaluates $\langle \Phi_p \Phi_s \Phi_l \rangle$
exactly for degree-`1` factors ($p \le 1$, $s \le 1$, $l \le P$, and $1 \le P$). -/
theorem gaussHermiteQuad_pcTriple_of_le_one {P p s l : ℕ} (hp : p ≤ 1) (hs : s ≤ 1) (hl : l ≤ P)
    (hP : 1 ≤ P) :
    gaussHermiteQuad (P + 1)
        (fun ξ ↦ (pcBasis p).eval ξ * (pcBasis s).eval ξ * (pcBasis l).eval ξ) =
      pcTriple p s l := by
  have hdeg : (pcBasis p * pcBasis s * pcBasis l).degree < (2 * (P + 1) : ℕ) := by
    rw [degree_mul, degree_mul, degree_pcBasis, degree_pcBasis, degree_pcBasis, ← Nat.cast_add,
      ← Nat.cast_add]
    exact_mod_cast (by omega : p + s + l < 2 * (P + 1))
  simpa only [eval_mul, pcTriple_def] using gaussHermiteQuad_exact hdeg

private lemma coeff_X_sq_mul_nodal {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (Polynomial.X ^ 2 * ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff (s.card + 2) = 1 ∧
      (Polynomial.X ^ 2 * ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff (s.card + 1) =
        -∑ i ∈ s, r i ∧
      (∑ i ∈ s, r i) ^ 2 -
          2 * (Polynomial.X ^ 2 * ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff s.card =
        ∑ i ∈ s, r i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rcases ih with ⟨ih2, ih1, ih0⟩
    set Q : Polynomial ℝ := Polynomial.X ^ 2 * ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
    have hmul : Polynomial.X ^ 2 * ∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (r i)) =
        Q * Polynomial.X - Polynomial.C (r a) * Q := by rw [Finset.prod_insert ha]; ring
    have hdegQ : Q.natDegree ≤ s.card + 2 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_pow]
      have hp : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).natDegree ≤ s.card := by simp
      omega
    have htop : Q.coeff (s.card + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.sum_insert ha, hmul]
    exact ⟨by rw [coeff_sub, coeff_mul_X, coeff_C_mul, ih2, htop]; ring,
      by rw [coeff_sub, coeff_mul_X, coeff_C_mul, ih1, ih2]; ring,
      by rw [coeff_sub, coeff_mul_X, coeff_C_mul, ih1]; linear_combination ih0⟩

/-- Vieta's identity for the sum of squared Gauss–Hermite quadrature nodes:
$\sum_{j=1}^N \xi_j^2 = N(N - 1)$. -/
theorem sum_gaussHermiteNode_sq (N : ℕ) :
    ∑ j : Fin N, gaussHermiteNode N j ^ 2 = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
  have hnodal : Polynomial.X ^ 2 * pcBasis N =
      Polynomial.X ^ 2 * ∏ j : Fin N, (Polynomial.X - Polynomial.C (gaussHermiteNode N j)) := by
    rw [pcBasis_eq_nodal N, map_one, one_mul, Lagrange.nodal]
  obtain ⟨-, h1, h0⟩ := coeff_X_sq_mul_nodal (Finset.univ : Finset (Fin N)) (gaussHermiteNode N)
  rw [Finset.card_fin, ← hnodal] at h1 h0
  rw [← h0, show ∑ i : Fin N, gaussHermiteNode N i =
      -(Polynomial.X ^ 2 * pcBasis N).coeff (N + 1) by linarith [h1]]
  cases N with
  | zero => simp
  | succ k =>
    cases k with
    | zero =>
      have hp1 : pcBasis 1 = Polynomial.X := by
        rw [pcBasis_eq_map_hermite, Polynomial.hermite_one, Polynomial.map_X]
      simp [hp1, show Polynomial.X ^ 2 * (Polynomial.X : Polynomial ℝ) = Polynomial.X ^ 3 by ring]
    | succ m =>
      have hc1 : (Polynomial.X ^ 2 * pcBasis (m + 2)).coeff (m + 3) =
          (pcBasis (m + 2)).coeff (m + 1) := by simp
      have hc0 : (Polynomial.X ^ 2 * pcBasis (m + 2)).coeff (m + 2) =
          (pcBasis (m + 2)).coeff m := coeff_X_pow_mul (pcBasis (m + 2)) 2 m
      have hcoeff1 : (pcBasis (m + 2)).coeff (m + 1) = 0 := by
        rw [pcBasis_eq_map_hermite, coeff_map,
          Polynomial.coeff_hermite_of_odd_add ⟨m + 1, by omega⟩, map_zero]
      have hcoeff0 : (pcBasis (m + 2)).coeff m = -(((m + 2 : ℕ).choose 2 : ℕ) : ℝ) := by
        rw [pcBasis_eq_map_hermite, coeff_map, show m + 2 = 2 * 1 + m by omega,
          Polynomial.coeff_hermite_explicit 1 m, Nat.choose_symm_add]
        simp [Nat.doubleFactorial]
      have hchoose : (((m + 2 : ℕ).choose 2 : ℕ) : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) / 2 := by
        rw [Nat.cast_choose_two]; push_cast; ring
      rw [show m + 2 + 1 = m + 3 by omega, hc1, hc0, hcoeff1, hcoeff0, hchoose,
        Nat.add_sub_cancel]
      push_cast; ring

/-- Lower bound $\sqrt{N - 1} \le \xi_{\max}^{(N)}$ on the largest root of $\Phi_N$ for $N > 0$. -/
theorem sqrt_sub_one_le_probabilistsHermiteLargestZero {N : ℕ} (hN : 0 < N) :
    Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ Polynomial.probabilistsHermiteLargestZero N hN := by
  set L := Polynomial.probabilistsHermiteLargestZero N hN
  have hL_nonneg : 0 ≤ L :=
    (abs_nonneg _).trans (Polynomial.abs_probabilistsHermiteZero_le_largest hN ⟨0, hN⟩)
  have hsum_le : ∑ j : Fin N, gaussHermiteNode N j ^ 2 ≤ (N : ℝ) * L ^ 2 := by
    calc
      ∑ j : Fin N, gaussHermiteNode N j ^ 2 ≤ ∑ _j : Fin N, L ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (gaussHermiteNode N j), gaussHermiteNode_def]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (Polynomial.abs_probabilistsHermiteZero_le_largest hN j) 2
      _ = (N : ℝ) * L ^ 2 := by simp
  rw [sum_gaussHermiteNode_sq] at hsum_le
  exact Real.sqrt_le_left hL_nonneg |>.mpr (le_of_mul_le_mul_left hsum_le (Nat.cast_pos.mpr hN))

/-- As $P \to \infty$, the largest `(P + 1)`-point Gauss–Hermite quadrature node diverges to
$+\infty$. -/
theorem tendsto_probabilistsHermiteLargestZero_atTop :
    Filter.Tendsto
      (fun P : ℕ ↦ Polynomial.probabilistsHermiteLargestZero (P + 1) (Nat.succ_pos P))
      Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono
    (fun P ↦ by simpa using sqrt_sub_one_le_probabilistsHermiteLargestZero (Nat.succ_pos P))
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-! ### 6. Probability Density Function Reconstruction -/

/-- Set of distinct real roots $\hat{\xi}_j$ of $a - \sum_{p=0}^P A_p \Phi_p(\xi) = 0$. -/
noncomputable def pcRealRoots (P : ℕ) (A : ℕ → ℝ) (a : ℝ) : Finset ℝ :=
  (Polynomial.C a - pcPoly P A).roots.toFinset

/-- Definitional characterization of `pcRealRoots`. -/
theorem pcRealRoots_def (P : ℕ) (A : ℕ → ℝ) (a : ℝ) :
    pcRealRoots P A a = (Polynomial.C a - pcPoly P A).roots.toFinset := rfl

/-- Reconstructed probability density function $f_A(a)$ from `\eqref{eqn:pdf}`:
$f_A(a) = \sum_{\hat{\xi} \in \mathrm{pcRealRoots}(P, A, a)}
\left|(A')(\hat{\xi})\right|^{-1} W(\hat{\xi})$. -/
noncomputable def pcPdf (P : ℕ) (A : ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ ξ_hat ∈ pcRealRoots P A a, |(pcPoly P A).derivative.eval ξ_hat|⁻¹ * gaussianWeight ξ_hat

/-- Definitional characterization of `pcPdf`. -/
theorem pcPdf_def (P : ℕ) (A : ℕ → ℝ) (a : ℝ) :
    pcPdf P A a =
      ∑ ξ_hat ∈ pcRealRoots P A a,
        |(pcPoly P A).derivative.eval ξ_hat|⁻¹ * gaussianWeight ξ_hat := rfl

/-- Nonnegativity of the reconstructed density $f_A(a) \ge 0$. -/
theorem pcPdf_nonneg (P : ℕ) (A : ℕ → ℝ) (a : ℝ) : 0 ≤ pcPdf P A a :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (gaussianWeight_nonneg _)

section PdfPushforward

private lemma C_sub_ne_zero_of_one_le_natDegree {q : Polynomial ℝ} (hq : 1 ≤ q.natDegree) (a : ℝ) :
    Polynomial.C a - q ≠ 0 := fun h0 ↦ by
  have hEq : q = Polynomial.C a := (sub_eq_zero.mp h0).symm
  rw [hEq, natDegree_C] at hq; omega

private lemma mem_pcRealRoots_iff {P : ℕ} {A : ℕ → ℝ} (hq : 1 ≤ (pcPoly P A).natDegree)
    {a ξ : ℝ} : ξ ∈ pcRealRoots P A a ↔ pcEval P A ξ = a := by
  rw [pcRealRoots_def, Multiset.mem_toFinset, mem_roots (C_sub_ne_zero_of_one_le_natDegree hq a),
    IsRoot.def, eval_sub, eval_C, eval_pcPoly, sub_eq_zero, eq_comm]

private lemma derivative_ne_zero_of_one_le_natDegree {q : Polynomial ℝ} (hq : 1 ≤ q.natDegree) :
    q.derivative ≠ 0 := by
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
  intro hd
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff (q.natDegree - 1)) hd
  rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel hq, ← leadingCoeff] at hc
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hq0)
    (by positivity : (0 : ℝ) < ((q.natDegree - 1 : ℕ) : ℝ) + 1).ne' hc

private lemma injOn_eval_of_convex_of_deriv_ne_zero {q : Polynomial ℝ} {U : Set ℝ}
    (hU : Convex ℝ U) (hd : ∀ ξ ∈ U, q.derivative.eval ξ ≠ 0) :
    Set.InjOn (fun ξ ↦ q.eval ξ) U := fun x hx y hy hxy ↦ by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨z, hz, hdz⟩ := exists_hasDerivAt_eq_zero hlt q.continuous.continuousOn hxy
      fun t _ ↦ q.hasDerivAt t
    exact absurd hdz (hd z (hU.ordConnected.out hx hy ⟨hz.1.le, hz.2.le⟩))
  · rfl
  · obtain ⟨z, hz, hdz⟩ := exists_hasDerivAt_eq_zero hgt q.continuous.continuousOn hxy.symm
      fun t _ ↦ q.hasDerivAt t
    exact absurd hdz (hd z (hU.ordConnected.out hy hx ⟨hz.1.le, hz.2.le⟩))

private lemma measurable_branchDensity (q : Polynomial ℝ) {U : Set ℝ} (hU_conv : Convex ℝ U)
    (hd : ∀ ξ ∈ U, q.derivative.eval ξ ≠ 0) :
    Measurable (Set.indicator ((fun ξ ↦ q.eval ξ) '' U) fun a ↦
      ENNReal.ofReal
        (|q.derivative.eval (Function.invFunOn (fun ξ ↦ q.eval ξ) U a)|⁻¹ *
          gaussianWeight (Function.invFunOn (fun ξ ↦ q.eval ξ) U a))) := by
  have hinj := injOn_eval_of_convex_of_deriv_ne_zero hU_conv hd
  set f : ℝ → ℝ := fun ξ ↦ q.eval ξ
  set V : Set ℝ := f '' U
  have hV_meas : MeasurableSet V :=
    (hU_conv.isPreconnected.image f q.continuous.continuousOn).ordConnected.measurableSet
  set invExt : ℝ → ℝ := Set.indicator V (Function.invFunOn f U)
  have hinv_meas : Measurable invExt := by
    refine measurable_of_Iio fun c ↦ ?_
    have hsplit : invExt ⁻¹' Set.Iio c =
        f '' (U ∩ Set.Iio c) ∪ if 0 < c then Vᶜ else ∅ := by
      ext a
      by_cases ha : a ∈ V
      · simp only [invExt, Set.mem_preimage, Set.mem_Iio, Set.indicator_of_mem ha, Set.mem_union,
          Set.mem_image, Set.mem_inter_iff]
        have hnot : a ∉ (if 0 < c then Vᶜ else (∅ : Set ℝ)) := by split_ifs <;> simp [ha]
        rw [or_iff_left hnot]
        exact ⟨fun hlt ↦ ⟨_, ⟨(Function.invFunOn_pos ha).1, hlt⟩, (Function.invFunOn_pos ha).2⟩,
          fun ⟨ξ, ⟨hξU, hξc⟩, hfx⟩ ↦ by subst hfx; rwa [hinj.leftInvOn_invFunOn hξU]⟩
      · simp only [invExt, Set.mem_preimage, Set.mem_Iio, Set.indicator_of_notMem ha,
          Set.mem_union]
        have hnot : a ∉ f '' (U ∩ Set.Iio c) := fun ⟨ξ, ⟨hξU, _⟩, hfx⟩ ↦ ha ⟨ξ, hξU, hfx⟩
        rw [or_iff_right hnot]
        split_ifs with hc <;> simp [ha, hc]
    rw [hsplit]
    have h1 : MeasurableSet (f '' (U ∩ Set.Iio c)) :=
      ((hU_conv.inter (convex_Iio c)).isPreconnected.image f
        q.continuous.continuousOn).ordConnected.measurableSet
    have h2 : MeasurableSet (if 0 < c then Vᶜ else ∅) := by split_ifs <;> simp [hV_meas.compl]
    exact h1.union h2
  have hval_meas : Measurable (fun a : ℝ ↦
      ENNReal.ofReal (|q.derivative.eval (invExt a)|⁻¹ * gaussianWeight (invExt a))) :=
    (((continuous_abs.measurable.comp (q.derivative.continuous.measurable.comp hinv_meas)).inv.mul
      ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp hinv_meas)).ennreal_ofReal)
  have hind_meas := hval_meas.indicator hV_meas
  have hEq : (Set.indicator V fun a ↦
        ENNReal.ofReal (|q.derivative.eval (invExt a)|⁻¹ * gaussianWeight (invExt a))) =
      Set.indicator V fun a ↦
        ENNReal.ofReal (|q.derivative.eval (Function.invFunOn f U a)|⁻¹ *
          gaussianWeight (Function.invFunOn f U a)) := by
    ext a; by_cases ha : a ∈ V <;> simp [invExt, ha]
  rwa [hEq] at hind_meas

private def critInterval {m : ℕ} (c : Fin m → ℝ) (j : Fin (m + 1)) : Set ℝ :=
  {ξ : ℝ | (∀ i : Fin m, i.val < j.val → c i < ξ) ∧ (∀ i : Fin m, j.val ≤ i.val → ξ < c i)}

private lemma critInterval_eq_inter {m : ℕ} (c : Fin m → ℝ) (j : Fin (m + 1)) :
    critInterval c j =
      (⋂ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val), Set.Ioi (c i)) ∩
      (⋂ i ∈ Finset.univ.filter (fun i : Fin m ↦ j.val ≤ i.val), Set.Iio (c i)) := by
  ext ξ; simp [critInterval]

private lemma critInterval_partition {m : ℕ} {c : Fin m → ℝ} (hc : StrictMono c) :
    (∀ j, IsOpen (critInterval c j)) ∧ (∀ j, Convex ℝ (critInterval c j)) ∧
      Pairwise (Disjoint on critInterval c) ∧
      (⋃ j : Fin (m + 1), critInterval c j) = (Set.range c)ᶜ := by
  have hopen : ∀ j, IsOpen (critInterval c j) := fun j ↦
    critInterval_eq_inter c j ▸ (isOpen_biInter_finset fun _ _ ↦ isOpen_Ioi).inter
      (isOpen_biInter_finset fun _ _ ↦ isOpen_Iio)
  have hconv : ∀ j, Convex ℝ (critInterval c j) := fun j ↦
    critInterval_eq_inter c j ▸ (convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_Ioi _).inter
      (convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_Iio _)
  have hdisj : Pairwise (Disjoint on critInterval c) := fun j₁ j₂ hj ↦
    Set.disjoint_left.mpr fun ξ h1 h2 ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · exact lt_asymm (h1.2 ⟨j₁.val, by omega⟩ le_rfl) (h2.1 ⟨j₁.val, by omega⟩ hlt)
      · exact lt_asymm (h2.2 ⟨j₂.val, by omega⟩ le_rfl) (h1.1 ⟨j₂.val, by omega⟩ hgt)
  refine ⟨hopen, hconv, hdisj, Set.Subset.antisymm ?_ ?_⟩
  · rintro ξ ⟨_, ⟨j, rfl⟩, hξ⟩ ⟨i, rfl⟩
    exact if hij : i.val < j.val then lt_irrefl _ (hξ.1 i hij)
      else lt_irrefl _ (hξ.2 i (not_lt.mp hij))
  · intro ξ hξ
    have hne : ∀ i : Fin m, ξ ≠ c i := fun i hEq ↦ hξ ⟨i, hEq.symm⟩
    let Slt := Finset.univ.filter fun i : Fin m ↦ c i < ξ
    by_cases hS : Slt.Nonempty
    · let i₀ := Slt.max' hS
      refine Set.mem_iUnion.mpr ⟨i₀.succ, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · exact (hc.monotone (Nat.lt_succ_iff.mp hi)).trans_lt
          (Finset.mem_filter.mp (Finset.max'_mem Slt hS)).2
      · by_contra hle; push Not at hle
        have hmem : i ∈ Slt :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne hle (hne i).symm⟩
        exact absurd (Finset.le_max' Slt i hmem) (not_le.mpr hi)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine Set.mem_iUnion.mpr ⟨0, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ ↦ ?_⟩
      by_contra hle; push Not at hle
      have hmem : i ∈ Slt :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne hle (hne i).symm⟩
      simp [hS] at hmem

private lemma lintegral_finset_sum_univ {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {n : ℕ} {g : Fin n → α → ℝ≥0∞} (hg : ∀ j, Measurable (g j)) :
    (∫⁻ a, ∑ j : Fin n, g j a ∂μ) = ∑ j : Fin n, ∫⁻ a, g j a ∂μ := by
  have h : ∀ s : Finset (Fin n), (∫⁻ a, ∑ j ∈ s, g j a ∂μ) = ∑ j ∈ s, ∫⁻ a, g j a ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hsum : (fun a ↦ ∑ i ∈ insert j s, g i a) = fun a ↦ g j a + ∑ i ∈ s, g i a :=
        funext fun _ ↦ Finset.sum_insert hj
      rw [hsum, MeasureTheory.lintegral_add_left (hg j), Finset.sum_insert hj, ih]
  exact h Finset.univ

private lemma pcPdf_withDensity_and_aemeasurable {P : ℕ} {A : ℕ → ℝ}
    (hnc : ∃ p ∈ Finset.Icc 1 P, A p ≠ 0) :
    AEMeasurable (fun a ↦ ENNReal.ofReal (pcPdf P A a)) MeasureTheory.volume ∧
      MeasureTheory.Measure.map (pcEval P A) (ProbabilityTheory.gaussianReal 0 1) =
        MeasureTheory.volume.withDensity (fun a ↦ ENNReal.ofReal (pcPdf P A a)) := by
  set q := pcPoly P A
  have hqdeg : 1 ≤ q.natDegree := one_le_natDegree_pcPoly_of_exists_ne_zero hnc
  have hqd_ne : q.derivative ≠ 0 := derivative_ne_zero_of_one_le_natDegree hqdeg
  set Scrit : Finset ℝ := q.derivative.roots.toFinset
  have hmem_crit : ∀ ξ : ℝ, ξ ∈ Scrit ↔ q.derivative.eval ξ = 0 := fun ξ ↦ by
    rw [Multiset.mem_toFinset, mem_roots hqd_ne, IsRoot.def]
  let c := Scrit.orderEmbOfFin rfl
  have hc_range : Set.range c = (Scrit : Set ℝ) := Scrit.range_orderEmbOfFin rfl
  obtain ⟨hU_open, hU_conv, hU_disj, hU_union⟩ := critInterval_partition c.strictMono
  set U := critInterval c
  have hU_union' : (⋃ j, U j) = (Scrit : Set ℝ)ᶜ := hU_union.trans (by rw [hc_range])
  have hd_ne : ∀ j, ∀ ξ ∈ U j, q.derivative.eval ξ ≠ 0 := fun j ξ hξ h0 ↦
    (hU_union' ▸ Set.mem_iUnion.mpr ⟨j, hξ⟩ : ξ ∈ (Scrit : Set ℝ)ᶜ) ((hmem_crit ξ).mpr h0)
  set f : ℝ → ℝ := fun ξ ↦ q.eval ξ
  have hf_eq : pcEval P A = f := funext fun ξ ↦ (eval_pcPoly P A ξ).symm
  let g : Fin (Scrit.card + 1) → ℝ → ℝ≥0∞ := fun j ↦
    Set.indicator (f '' U j) fun a ↦
      ENNReal.ofReal (|q.derivative.eval (Function.invFunOn f (U j) a)|⁻¹ *
        gaussianWeight (Function.invFunOn f (U j) a))
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦ measurable_branchDensity q (hU_conv j) (hd_ne j)
  have hsum_meas : Measurable (fun a ↦ ∑ j, g j a) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ hg_meas j
  have hae_eq : (fun a ↦ ENNReal.ofReal (pcPdf P A a)) =ᵐ[MeasureTheory.volume]
      fun a ↦ ∑ j, g j a := by
    have hnull : MeasureTheory.volume (f '' (Scrit : Set ℝ)) = 0 :=
      (Scrit.finite_toSet.image f).measure_zero MeasureTheory.volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with a ha
    classical
    rw [pcPdf_def, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (gaussianWeight_nonneg _)]
    have hpart : ∀ j, g j a = ∑ ξ_hat ∈ (pcRealRoots P A a).filter (· ∈ U j),
        ENNReal.ofReal (|q.derivative.eval ξ_hat|⁻¹ * gaussianWeight ξ_hat) := fun j ↦ by
      have hinj := injOn_eval_of_convex_of_deriv_ne_zero (hU_conv j) (hd_ne j)
      by_cases haj : a ∈ f '' U j
      · obtain ⟨ξ₀, hξ₀U, rfl⟩ := haj
        have hinv : Function.invFunOn f (U j) (f ξ₀) = ξ₀ := hinj.leftInvOn_invFunOn hξ₀U
        have hsing : (pcRealRoots P A (f ξ₀)).filter (· ∈ U j) = {ξ₀} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨by rw [Finset.mem_filter, mem_pcRealRoots_iff hqdeg, hf_eq]; exact ⟨rfl, hξ₀U⟩,
             fun ξ hξ ↦ by
               rw [Finset.mem_filter, mem_pcRealRoots_iff hqdeg, hf_eq] at hξ
               exact hinj hξ.2 hξ₀U hξ.1⟩
        simp only [g, Set.indicator_of_mem (Set.mem_image_of_mem f hξ₀U), hinv, hsing,
          Finset.sum_singleton]
      · simp only [g, Set.indicator_of_notMem haj]; symm
        refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
        rw [Finset.mem_filter, mem_pcRealRoots_iff hqdeg, hf_eq] at hξ
        exact absurd ⟨ξ, hξ.2, hξ.1⟩ haj
    simp_rw [hpart]
    rw [← Finset.sum_biUnion]
    · congr 1; ext ξ
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      refine ⟨fun hξ ↦ ?_, fun ⟨j, hξ, _⟩ ↦ hξ⟩
      have hncrit : ξ ∈ (Scrit : Set ℝ)ᶜ := fun hc ↦
        ha ⟨ξ, hc, hf_eq ▸ (mem_pcRealRoots_iff hqdeg).mp hξ⟩
      rw [← hU_union'] at hncrit
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hncrit
      exact ⟨j, hξ, hj⟩
    · exact fun j₁ _ j₂ _ hj ↦
        Finset.disjoint_filter.mpr fun ξ _ h1 h2 ↦ Set.disjoint_left.mp (hU_disj hj) h1 h2
  refine ⟨hsum_meas.aemeasurable.congr hae_eq.symm, ?_⟩
  ext s hs
  rw [hf_eq, Measure.map_apply q.continuous.measurable hs,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero, ProbabilityTheory.gaussianPDF_def,
    MeasureTheory.withDensity_apply _ (q.continuous.measurable hs),
    MeasureTheory.withDensity_apply _ hs]
  have hpre_split : ∫⁻ ξ in f ⁻¹' s, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 ξ) =
      ∑ j, ∫⁻ ξ in f ⁻¹' s ∩ U j, ENNReal.ofReal (gaussianWeight ξ) := by
    have hdiff : f ⁻¹' s = (f ⁻¹' s ∩ ⋃ j, U j) ∪ (f ⁻¹' s ∩ (Scrit : Set ℝ)) := by
      rw [hU_union', ← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ]
    have hnull_crit : MeasureTheory.volume (f ⁻¹' s ∩ (Scrit : Set ℝ)) = 0 :=
      MeasureTheory.measure_mono_null Set.inter_subset_right
        (Scrit.finite_toSet.measure_zero MeasureTheory.volume)
    conv_lhs => rw [hdiff]
    rw [MeasureTheory.lintegral_union
      ((q.continuous.measurable hs).inter Scrit.measurableSet)
      (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (hU_union' ▸ disjoint_compl_left)),
      MeasureTheory.setLIntegral_measure_zero _ _ hnull_crit, add_zero, Set.inter_iUnion,
      MeasureTheory.lintegral_iUnion
        (fun j ↦ (q.continuous.measurable hs).inter (hU_open j).measurableSet)
        (fun j₁ j₂ hj ↦ Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hU_disj hj)),
      tsum_fintype]
    rfl
  rw [hpre_split]
  have hbranch : ∀ j, ∫⁻ ξ in f ⁻¹' s ∩ U j, ENNReal.ofReal (gaussianWeight ξ) =
      ∫⁻ a in s, g j a := fun j ↦ by
    have hinj := injOn_eval_of_convex_of_deriv_ne_zero (hU_conv j) (hd_ne j)
    have ht_meas : MeasurableSet (f ⁻¹' s ∩ U j) :=
      (q.continuous.measurable hs).inter (hU_open j).measurableSet
    have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul ht_meas
      (fun ξ _ ↦ (q.hasDerivAt ξ).hasDerivWithinAt) (hinj.mono Set.inter_subset_right) (g j)
    have hrhs : ∫⁻ ξ in f ⁻¹' s ∩ U j, ENNReal.ofReal |q.derivative.eval ξ| * g j (f ξ) =
        ∫⁻ ξ in f ⁻¹' s ∩ U j, ENNReal.ofReal (gaussianWeight ξ) :=
      MeasureTheory.setLIntegral_congr_fun ht_meas fun ξ hξ ↦ by
        have hinv : Function.invFunOn f (U j) (f ξ) = ξ := hinj.leftInvOn_invFunOn hξ.2
        have hmem : f ξ ∈ f '' U j := Set.mem_image_of_mem f hξ.2
        dsimp only [g]
        rw [Set.indicator_of_mem hmem, hinv, ← ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc,
          mul_inv_cancel₀ (abs_ne_zero.mpr (hd_ne j ξ hξ.2)), one_mul]
    have himg_eq : f '' (f ⁻¹' s ∩ U j) = s ∩ f '' U j := by
      ext a; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨ξ, ⟨h1, h2⟩, hfx⟩ ↦ by subst hfx; exact ⟨h1, ξ, h2, rfl⟩,
        fun ⟨h1, ξ, h2, hfx⟩ ↦ ⟨ξ, ⟨by rwa [hfx], h2⟩, hfx⟩⟩
    have hV_meas : MeasurableSet (f '' U j) :=
      ((hU_conv j).isPreconnected.image f q.continuous.continuousOn).ordConnected.measurableSet
    have hlhs : ∫⁻ a in f '' (f ⁻¹' s ∩ U j), g j a = ∫⁻ a in s, g j a := by
      rw [himg_eq]
      conv_rhs => rw [(Set.inter_union_sdiff s (f '' U j)).symm]
      rw [MeasureTheory.lintegral_union (hs.diff hV_meas)
        (disjoint_sdiff_self_right.mono_left Set.inter_subset_right),
        MeasureTheory.setLIntegral_eq_zero (hs.diff hV_meas)
          (fun a ha ↦ Set.indicator_of_notMem ha.2 _), add_zero]
    rw [← hrhs, ← hjac, hlhs]
  simp_rw [hbranch]
  rw [← lintegral_finset_sum_univ _ hg_meas]
  exact MeasureTheory.lintegral_congr_ae (MeasureTheory.ae_restrict_of_ae hae_eq.symm)

/-- **Pushforward Density Theorem**: for every non-constant order-`P` PC expansion
($\exists p \in \{1, \dots, P\},\, A_p \ne 0$), the law of `pcEval P A` under $\mathcal{N}(0, 1)$
has Lebesgue density `pcPdf P A`. -/
theorem map_pcEval_eq_withDensity_pcPdf {P : ℕ} {A : ℕ → ℝ}
    (hnc : ∃ p ∈ Finset.Icc 1 P, A p ≠ 0) :
    MeasureTheory.Measure.map (pcEval P A) (ProbabilityTheory.gaussianReal 0 1) =
      MeasureTheory.volume.withDensity (fun a ↦ ENNReal.ofReal (pcPdf P A a)) :=
  (pcPdf_withDensity_and_aemeasurable hnc).2

/-- Every non-constant PC expansion admits a probability density function with respect to Lebesgue
measure on $\mathbb{R}$. -/
theorem hasPDF_pcEval {P : ℕ} {A : ℕ → ℝ} (hnc : ∃ p ∈ Finset.Icc 1 P, A p ≠ 0) :
    MeasureTheory.HasPDF (pcEval P A) (ProbabilityTheory.gaussianReal 0 1)
      MeasureTheory.volume := by
  have hm : Measurable (pcEval P A) := by
    rw [show pcEval P A = fun ξ ↦ (pcPoly P A).eval ξ from funext fun ξ ↦ (eval_pcPoly P A ξ).symm]
    exact (pcPoly P A).continuous.measurable
  exact MeasureTheory.hasPDF_of_map_eq_withDensity hm.aemeasurable
    (fun a ↦ ENNReal.ofReal (pcPdf P A a)) (pcPdf_withDensity_and_aemeasurable hnc).1
    (map_pcEval_eq_withDensity_pcPdf hnc)

/-- The reconstructed PC probability density function integrates to `1` over $\mathbb{R}$ for every
non-constant expansion. -/
theorem integral_pcPdf_eq_one {P : ℕ} {A : ℕ → ℝ} (hnc : ∃ p ∈ Finset.Icc 1 P, A p ≠ 0) :
    ∫ a, pcPdf P A a = 1 := by
  have hm : Measurable (pcEval P A) := by
    rw [show pcEval P A = fun ξ ↦ (pcPoly P A).eval ξ from funext fun ξ ↦ (eval_pcPoly P A ξ).symm]
    exact (pcPoly P A).continuous.measurable
  let ν := MeasureTheory.Measure.map (pcEval P A) (ProbabilityTheory.gaussianReal 0 1)
  have _ : MeasureTheory.IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hmap : ν = MeasureTheory.volume.withDensity (fun a ↦ ENNReal.ofReal (pcPdf P A a)) :=
    map_pcEval_eq_withDensity_pcPdf hnc
  have hae_meas : AEMeasurable (pcPdf P A) MeasureTheory.volume :=
    (pcPdf_withDensity_and_aemeasurable hnc).1.ennreal_toReal.congr
      (Eventually.of_forall fun a ↦ ENNReal.toReal_ofReal (pcPdf_nonneg P A a))
  have hnn : 0 ≤ᵐ[MeasureTheory.volume] pcPdf P A := Eventually.of_forall (pcPdf_nonneg P A)
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn hae_meas.aestronglyMeasurable,
    ← MeasureTheory.setLIntegral_univ, ← MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    ← hmap, MeasureTheory.measure_univ, ENNReal.toReal_one]

end PdfPushforward

/-- `P = 1` specialization (`criticalSteadyState.tex`): a first-order PC expansion with $A_1 \ne 0$
has exact Gaussian probability density $\mathcal{N}(A_0, A_1^2)$. -/
theorem pcPdf_one_eq_gaussianPDFReal {A : ℕ → ℝ} (hA1 : A 1 ≠ 0) (a : ℝ) :
    pcPdf 1 A a = ProbabilityTheory.gaussianPDFReal (A 0) ⟨A 1 ^ 2, sq_nonneg (A 1)⟩ a := by
  let v : ℝ≥0 := ⟨A 1 ^ 2, sq_nonneg (A 1)⟩
  have hsqrt : Real.sqrt (v : ℝ) = |A 1| := Real.sqrt_sq_eq_abs (A 1)
  have hp1 : pcPoly 1 A = Polynomial.C (A 0) + Polynomial.C (A 1) * Polynomial.X :=
    Polynomial.funext fun ξ ↦ by
      rw [eval_pcPoly, pcEval_def, Finset.sum_range_succ, Finset.sum_range_one, eval_pcBasis_zero,
        eval_pcBasis_one, eval_add, eval_mul, eval_C, eval_C, eval_X, mul_one]
  have hderiv : (pcPoly 1 A).derivative = Polynomial.C (A 1) := by
    rw [hp1, derivative_add, derivative_C, derivative_C_mul, derivative_X, mul_one, zero_add]
  have hsub : Polynomial.C a - pcPoly 1 A =
      Polynomial.C (-A 1) * (Polynomial.X - Polynomial.C ((a - A 0) / A 1)) :=
    Polynomial.funext fun ξ ↦ by
      rw [hp1]; simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]; field_simp [hA1]; ring
  have hroots : pcRealRoots 1 A a = {(a - A 0) / A 1} := by
    rw [pcRealRoots_def, hsub, roots_C_mul _ (neg_ne_zero.mpr hA1), roots_X_sub_C,
      Multiset.toFinset_singleton]
  change pcPdf 1 A a = ProbabilityTheory.gaussianPDFReal (A 0) v a
  rw [pcPdf_def, hroots, Finset.sum_singleton, hderiv, eval_C,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, hsqrt, gaussianWeight_def,
    inv_mul_eq_div]
  congr 1
  rcases lt_or_gt_of_ne hA1 with hneg | hpos
  · rw [abs_of_neg hneg, div_neg, TauCeti.Probability.gaussianPDFReal_zero_neg]
  · rw [abs_of_pos hpos]

private lemma pcEval_two_eq_complete_sq {A : ℕ → ℝ} (hA2 : A 2 ≠ 0) (ξ : ℝ) :
    pcEval 2 A ξ = (A 0 - A 2 - A 1 ^ 2 / (4 * A 2)) + A 2 * (ξ - (-A 1 / (2 * A 2))) ^ 2 := by
  rw [pcEval_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    eval_pcBasis_zero, eval_pcBasis_one, eval_pcBasis_two]
  field_simp [hA2]; ring

private lemma eval_derivative_pcPoly_two (A : ℕ → ℝ) (ξ : ℝ) :
    (pcPoly 2 A).derivative.eval ξ = A 1 + 2 * A 2 * ξ := by
  have hp2 : pcPoly 2 A =
      Polynomial.C (A 0 - A 2) + Polynomial.C (A 1) * Polynomial.X +
        Polynomial.C (A 2) * Polynomial.X ^ 2 :=
    Polynomial.funext fun x ↦ by
      rw [eval_pcPoly, pcEval_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, eval_pcBasis_zero, eval_pcBasis_one, eval_pcBasis_two]
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  rw [hp2, derivative_add, derivative_add, derivative_C, derivative_C_mul, derivative_X,
    derivative_C_mul, derivative_X_pow]
  simp only [Nat.add_one_sub_one, pow_one, eval_add, eval_zero, eval_mul, eval_C, eval_one, eval_X]
  ring

/-- `P = 2` lower support cutoff (`criticalSteadyState.tex`): for $A_2 > 0$, `pcPdf 2 A a = 0`
for all $a < A_0 - A_2 - \frac{A_1^2}{4 A_2}$. -/
theorem pcPdf_two_eq_zero_of_lt {A : ℕ → ℝ} (hA2 : 0 < A 2) {a : ℝ}
    (ha : a < A 0 - A 2 - A 1 ^ 2 / (4 * A 2)) :
    pcPdf 2 A a = 0 := by
  have hnc : ∃ p ∈ Finset.Icc 1 2, A p ≠ 0 := ⟨2, by simp, hA2.ne'⟩
  have hqdeg := one_le_natDegree_pcPoly_of_exists_ne_zero hnc
  have hemp : pcRealRoots 2 A a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦ by
    rw [mem_pcRealRoots_iff hqdeg, pcEval_two_eq_complete_sq hA2.ne'] at hξ
    linarith [mul_nonneg hA2.le (sq_nonneg (ξ - (-A 1 / (2 * A 2))))]
  rw [pcPdf_def, hemp, Finset.sum_empty]

/-- `P = 2` boundary spike singularity (`criticalSteadyState.tex`): for $A_2 > 0$, as
$a \to a_{\min}^+$ with $a_{\min} = A_0 - A_2 - \frac{A_1^2}{4 A_2}$, `pcPdf 2 A a` diverges to
$+\infty$. -/
theorem tendsto_pcPdf_two_nhdsWithin_atTop {A : ℕ → ℝ} (hA2 : 0 < A 2) :
    Filter.Tendsto (pcPdf 2 A)
      (nhdsWithin (A 0 - A 2 - A 1 ^ 2 / (4 * A 2))
        (Set.Ioi (A 0 - A 2 - A 1 ^ 2 / (4 * A 2))))
      Filter.atTop := by
  set a_min := A 0 - A 2 - A 1 ^ 2 / (4 * A 2)
  set ξ₀ := -A 1 / (2 * A 2)
  have hnc : ∃ p ∈ Finset.Icc 1 2, A p ≠ 0 := ⟨2, by simp, hA2.ne'⟩
  have hqdeg := one_le_natDegree_pcPoly_of_exists_ne_zero hnc
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((|ξ₀| + 1) ^ 2 / 2))
  have hc₀_pos : 0 < c₀ := by positivity
  have hbound : ∀ᶠ a in nhdsWithin a_min (Set.Ioi a_min),
      c₀ * (2 * A 2 * Real.sqrt ((a - a_min) / A 2))⁻¹ ≤ pcPdf 2 A a := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : a_min < a_min + A 2)] with a ha
    set δ := Real.sqrt ((a - a_min) / A 2)
    have hdiv_pos : 0 < (a - a_min) / A 2 := div_pos (sub_pos.mpr ha.1) hA2
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdiv_pos
    have hδ_le_one : δ ≤ 1 := by rw [Real.sqrt_le_one, div_le_one hA2]; linarith [ha.2]
    let ξp := ξ₀ + δ
    have hroot : ξp ∈ pcRealRoots 2 A a := by
      rw [mem_pcRealRoots_iff hqdeg, pcEval_two_eq_complete_sq hA2.ne', add_sub_cancel_left,
        Real.sq_sqrt hdiv_pos.le, mul_div_cancel₀ _ hA2.ne', add_sub_cancel]
    have hder_val : |(pcPoly 2 A).derivative.eval ξp| = 2 * A 2 * δ := by
      have hd : (pcPoly 2 A).derivative.eval ξp = 2 * A 2 * δ := by
        rw [eval_derivative_pcPoly_two]; dsimp only [ξp, ξ₀]; field_simp [hA2.ne']; ring
      rw [hd, abs_of_pos (by positivity)]
    have hw_ge : c₀ ≤ gaussianWeight ξp := by
      rw [gaussianWeight_eq_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have habs : |ξp| ≤ |ξ₀| + 1 := by linarith [abs_add_le ξ₀ δ, abs_of_pos hδ_pos]
      have hsq : ξp ^ 2 ≤ (|ξ₀| + 1) ^ 2 :=
        (sq_abs ξp).symm ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
    have hterm : c₀ * (2 * A 2 * δ)⁻¹ ≤
        |(pcPoly 2 A).derivative.eval ξp|⁻¹ * gaussianWeight ξp := by
      rw [hder_val, mul_comm c₀]; exact mul_le_mul_of_nonneg_left hw_ge (by positivity)
    rw [pcPdf_def]
    exact hterm.trans (Finset.single_le_sum
      (f := fun x ↦ |(pcPoly 2 A).derivative.eval x|⁻¹ * gaussianWeight x)
      (fun x _ ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (gaussianWeight_nonneg x)) hroot)
  have hcont_sub : ContinuousWithinAt (fun a : ℝ ↦ (a - a_min) / A 2) (Set.Ioi a_min) a_min :=
    ((continuous_id.sub continuous_const).div_const (A 2)).continuousWithinAt
  have hlim0 : Filter.Tendsto (fun a : ℝ ↦ 2 * A 2 * Real.sqrt ((a - a_min) / A 2))
      (nhdsWithin a_min (Set.Ioi a_min)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht := (Real.continuous_sqrt.continuousAt.tendsto.comp hcont_sub).const_mul (2 * A 2)
      simpa using ht
    · filter_upwards [self_mem_nhdsWithin] with a (ha : a_min < a)
      exact Set.mem_Ioi.mpr
        (mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr ha) hA2)))
  exact Filter.tendsto_atTop_mono' _ hbound
    ((tendsto_inv_nhdsGT_zero.comp hlim0).const_mul_atTop hc₀_pos)

end Papers.arxiv_1907_06421
