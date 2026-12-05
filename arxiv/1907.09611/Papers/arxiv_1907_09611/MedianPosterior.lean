module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1907_09611.AsymptoticNormality

import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_1907_09611.CompositeLikelihood

/-!
# Median-based generalized posterior for a location parameter

This module formalizes the median-based generalized posterior for a one-dimensional location
parameter (`section:median`) from Jeffrey W. Miller, *Asymptotic normality, concentration, and
coverage of generalized posteriors* (`arXiv:1907.09611`, v2), together with its logistic c.d.f.
joint non-vacuity witness under standard Lean axioms.

## Main declarations
* `medianLoss`, `medianLossVec`: scalar and `EuclideanSpace ℝ (Fin 1)` median-based negative
  log-pseudo-likelihood loss $-\tfrac{1}{2} \log\bigl(G(m - \theta)(1 - G(m - \theta))\bigr)$.
* `median_satisfies_altogether`: verification of all convex hypotheses of `theorem:altogether`
  for `medianLossVec G (m n)` when `G : ℝ → (0, 1)` is `C³`, symmetric (`G(-x) = 1 - G(x)`),
  globally log-concave (`(log G)'' ≤ 0`), strictly log-concave at `0` (`(log G)''(0) < 0`), and
  `m n → θ₀ 0`.
* `median_bvm_laplace_and_concentration`: stationary point convergence, posterior concentration,
  Laplace approximation, and `L¹`/`tvDist` asymptotic normality (`AltogetherAsymptotics`) for any
  Lebesgue prior density `π` continuous and positive at `θ₀`.
* `median_satisfies_altogether_real`: scalar-`ℝ` wrapper on an arbitrary open ball `E ⊆ ℝ`
  containing `θ₀ : ℝ`, giving both scalar `ℝ` regularity and `EuclideanSpace ℝ (Fin 1)`
  `AltogetherAsymptotics`.
* `medianPosterior_logistic_witness`: concrete non-degenerate witness using the logistic c.d.f.
  `G(x) = (1 + exp(-x))⁻¹`, `m_n = θ₀ 0 + (n + 1)⁻¹`, and standard Gaussian prior.

## Source correspondence
* `section:median` (`arXiv:1907.09611v2`) — `medianLoss`, `medianLossVec`,
  `median_satisfies_altogether`, `median_bvm_laplace_and_concentration`,
  `median_satisfies_altogether_real`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. Median loss definitions and basic API -/

section MedianDefs

/-- Scalar median-based generalized posterior loss
$f_m(\theta) = -\tfrac{1}{2} \log\bigl(G(m - \theta)(1 - G(m - \theta))\bigr)$. -/
def medianLoss (G : ℝ → ℝ) (m θ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (G (m - θ) * (1 - G (m - θ)))

theorem medianLoss_def (G : ℝ → ℝ) (m : ℝ) :
    medianLoss G m = fun θ ↦ -(1 / 2 : ℝ) * Real.log (G (m - θ) * (1 - G (m - θ))) := by
  rfl

@[simp, grind =] theorem medianLoss_apply (G : ℝ → ℝ) (m θ : ℝ) :
    medianLoss G m θ = -(1 / 2 : ℝ) * Real.log (G (m - θ) * (1 - G (m - θ))) := by
  rfl

/-- Vector-indexed median-based generalized posterior loss on `EuclideanSpace ℝ (Fin 1)`. -/
def medianLossVec (G : ℝ → ℝ) (m : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  medianLoss G m (θ 0)

theorem medianLossVec_def (G : ℝ → ℝ) (m : ℝ) :
    medianLossVec G m = fun θ ↦ medianLoss G m (θ 0) := by
  rfl

@[simp, grind =] theorem medianLossVec_apply (G : ℝ → ℝ) (m : ℝ)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    medianLossVec G m θ = medianLoss G m (θ 0) := by
  rfl

end MedianDefs

/-! ### 2. One-dimensional calculus and Euclidean coordinate-derivative bridges -/

section MedianCalculus

private lemma medianLoss_eq_log_add {G : ℝ → ℝ} (hG_range : ∀ x, 0 < G x ∧ G x < 1)
    (hG_symm : ∀ x, G (-x) = 1 - G x) (s t : ℝ) :
    medianLoss G s t = -(1 / 2 : ℝ) * (Real.log (G (s - t)) + Real.log (G (t - s))) := by
  have h1 : 1 - G (s - t) = G (t - s) := by rw [← hG_symm (s - t), neg_sub]
  rw [medianLoss_apply, h1, Real.log_mul (hG_range (s - t)).1.ne' (hG_range (t - s)).1.ne']

private lemma contDiff_log_comp {G : ℝ → ℝ} (hG_range : ∀ x, 0 < G x ∧ G x < 1)
    (hG_cd : ContDiff ℝ 3 G) : ContDiff ℝ 3 (Real.log ∘ G) :=
  hG_cd.log fun x ↦ (hG_range x).1.ne'

private lemma contDiff_medianLoss {G : ℝ → ℝ} (hG_range : ∀ x, 0 < G x ∧ G x < 1)
    (hG_cd : ContDiff ℝ 3 G) (hG_symm : ∀ x, G (-x) = 1 - G x) (s : ℝ) :
    ContDiff ℝ 3 (medianLoss G s) := by
  have hℓ : ContDiff ℝ 3 (Real.log ∘ G) := contDiff_log_comp hG_range hG_cd
  have heq : medianLoss G s =
      fun t ↦ -(1 / 2 : ℝ) * ((Real.log ∘ G) (s - t) + (Real.log ∘ G) (t - s)) := by
    ext t; exact medianLoss_eq_log_add hG_range hG_symm s t
  rw [heq]
  exact contDiff_const.mul ((hℓ.comp (contDiff_const.sub contDiff_id)).add
    (hℓ.comp (contDiff_id.sub contDiff_const)))

private lemma differentiable_log_comp {G : ℝ → ℝ} (hG_range : ∀ x, 0 < G x ∧ G x < 1)
    (hG_cd : ContDiff ℝ 3 G) : Differentiable ℝ (Real.log ∘ G) :=
  (contDiff_log_comp hG_range hG_cd).differentiable (by norm_num)

private lemma differentiable_deriv_log_comp {G : ℝ → ℝ} (hG_range : ∀ x, 0 < G x ∧ G x < 1)
    (hG_cd : ContDiff ℝ 3 G) : Differentiable ℝ (deriv (Real.log ∘ G)) := by
  have hℓ : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (Real.log ∘ G) := by
    simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using contDiff_log_comp hG_range hG_cd
  exact (contDiff_succ_iff_deriv.mp hℓ).2.2.differentiable (by norm_num)

private lemma differentiable_deriv_two_log_comp {G : ℝ → ℝ} (hG_range : ∀ x, 0 < G x ∧ G x < 1)
    (hG_cd : ContDiff ℝ 3 G) : Differentiable ℝ (deriv (deriv (Real.log ∘ G))) := by
  have hℓ : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (Real.log ∘ G) := by
    simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using contDiff_log_comp hG_range hG_cd
  have hℓ' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (deriv (Real.log ∘ G)) := by
    simpa only [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using
      (contDiff_succ_iff_deriv.mp hℓ).2.2
  exact (contDiff_succ_iff_deriv.mp hℓ').2.2.differentiable (by norm_num)

private lemma continuous_deriv_three_log_comp {G : ℝ → ℝ} (hG_range : ∀ x, 0 < G x ∧ G x < 1)
    (hG_cd : ContDiff ℝ 3 G) : Continuous (deriv (deriv (deriv (Real.log ∘ G)))) := by
  have hℓ : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (Real.log ∘ G) := by
    simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using contDiff_log_comp hG_range hG_cd
  have hℓ' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (deriv (Real.log ∘ G)) := by
    simpa only [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using
      (contDiff_succ_iff_deriv.mp hℓ).2.2
  have hℓ'' : ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (deriv (deriv (Real.log ∘ G))) := by
    simpa only [show (0 : WithTop ℕ∞) + 1 = 1 by norm_num] using
      (contDiff_succ_iff_deriv.mp hℓ').2.2
  exact contDiff_zero.mp (contDiff_succ_iff_deriv.mp hℓ'').2.2

private lemma deriv_medianLoss {G : ℝ → ℝ} (hG_range : ∀ x, 0 < G x ∧ G x < 1)
    (hG_cd : ContDiff ℝ 3 G) (hG_symm : ∀ x, G (-x) = 1 - G x) (s t : ℝ) :
    deriv (medianLoss G s) t =
      (1 / 2 : ℝ) * (deriv (Real.log ∘ G) (s - t) - deriv (Real.log ∘ G) (t - s)) := by
  let ℓ : ℝ → ℝ := Real.log ∘ G
  have hℓ_d := differentiable_log_comp hG_range hG_cd
  have h1 : HasDerivAt (fun x ↦ ℓ (s - x)) (-deriv ℓ (s - t)) t :=
    ((hℓ_d (s - t)).hasDerivAt.comp t
      ((hasDerivAt_const t s).sub (hasDerivAt_id t))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ ℓ (x - s)) (deriv ℓ (t - s)) t :=
    ((hℓ_d (t - s)).hasDerivAt.comp t
      ((hasDerivAt_id t).sub (hasDerivAt_const t s))).congr_deriv (by ring)
  have hsum : HasDerivAt (fun x ↦ -(1 / 2 : ℝ) * (ℓ (s - x) + ℓ (x - s)))
      ((1 / 2 : ℝ) * (deriv ℓ (s - t) - deriv ℓ (t - s))) t := by
    have hs := (h1.add h2).const_mul (-(1 / 2 : ℝ))
    convert hs using 1
    ring
  have heq : medianLoss G s = fun x ↦ -(1 / 2 : ℝ) * (ℓ (s - x) + ℓ (x - s)) := by
    ext x; exact medianLoss_eq_log_add hG_range hG_symm s x
  rw [heq]
  exact hsum.deriv

private lemma deriv_two_medianLoss {G : ℝ → ℝ} (hG_range : ∀ x, 0 < G x ∧ G x < 1)
    (hG_cd : ContDiff ℝ 3 G) (hG_symm : ∀ x, G (-x) = 1 - G x) (s t : ℝ) :
    deriv (deriv (medianLoss G s)) t =
      -(1 / 2 : ℝ) *
        (deriv (deriv (Real.log ∘ G)) (s - t) + deriv (deriv (Real.log ∘ G)) (t - s)) := by
  let ℓ : ℝ → ℝ := Real.log ∘ G
  have hℓ'_d := differentiable_deriv_log_comp hG_range hG_cd
  have h1 : HasDerivAt (fun x ↦ deriv ℓ (s - x)) (-deriv (deriv ℓ) (s - t)) t :=
    ((hℓ'_d (s - t)).hasDerivAt.comp t
      ((hasDerivAt_const t s).sub (hasDerivAt_id t))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ deriv ℓ (x - s)) (deriv (deriv ℓ) (t - s)) t := by
    have hs : HasDerivAt (fun x : ℝ ↦ x - s) (1 - 0) t :=
      (hasDerivAt_id' t).sub (hasDerivAt_const t s)
    exact ((hℓ'_d (t - s)).hasDerivAt.comp t hs).congr_deriv (by ring)
  have htot : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * (deriv ℓ (s - x) - deriv ℓ (x - s)))
      (-(1 / 2 : ℝ) * (deriv (deriv ℓ) (s - t) + deriv (deriv ℓ) (t - s))) t := by
    have hs := (h1.sub h2).const_mul (1 / 2 : ℝ)
    convert hs using 1
    ring
  have heq : deriv (medianLoss G s) = fun x ↦ (1 / 2 : ℝ) * (deriv ℓ (s - x) - deriv ℓ (x - s)) :=
    funext fun x ↦ deriv_medianLoss hG_range hG_cd hG_symm s x
  rw [heq]
  exact htot.deriv

private lemma deriv_three_medianLoss {G : ℝ → ℝ} (hG_range : ∀ x, 0 < G x ∧ G x < 1)
    (hG_cd : ContDiff ℝ 3 G) (hG_symm : ∀ x, G (-x) = 1 - G x) (s t : ℝ) :
    deriv (deriv (deriv (medianLoss G s))) t =
      (1 / 2 : ℝ) *
        (deriv (deriv (deriv (Real.log ∘ G))) (s - t) -
          deriv (deriv (deriv (Real.log ∘ G))) (t - s)) := by
  let ℓ : ℝ → ℝ := Real.log ∘ G
  have hℓ''_d := differentiable_deriv_two_log_comp hG_range hG_cd
  have h1 : HasDerivAt (fun x ↦ deriv (deriv ℓ) (s - x))
      (-deriv (deriv (deriv ℓ)) (s - t)) t :=
    ((hℓ''_d (s - t)).hasDerivAt.comp t
      ((hasDerivAt_const t s).sub (hasDerivAt_id t))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ deriv (deriv ℓ) (x - s))
      (deriv (deriv (deriv ℓ)) (t - s)) t := by
    have hs : HasDerivAt (fun x : ℝ ↦ x - s) (1 - 0) t :=
      (hasDerivAt_id' t).sub (hasDerivAt_const t s)
    exact ((hℓ''_d (t - s)).hasDerivAt.comp t hs).congr_deriv (by ring)
  have htot : HasDerivAt
      (fun x ↦ -(1 / 2 : ℝ) * (deriv (deriv ℓ) (s - x) + deriv (deriv ℓ) (x - s)))
      ((1 / 2 : ℝ) * (deriv (deriv (deriv ℓ)) (s - t) - deriv (deriv (deriv ℓ)) (t - s))) t := by
    have hs := (h1.add h2).const_mul (-(1 / 2 : ℝ))
    convert hs using 1
    ring
  have heq : deriv (deriv (medianLoss G s)) =
      fun x ↦ -(1 / 2 : ℝ) * (deriv (deriv ℓ) (s - x) + deriv (deriv ℓ) (x - s)) :=
    funext fun x ↦ deriv_two_medianLoss hG_range hG_cd hG_symm s x
  rw [heq]
  exact htot.deriv

private lemma convexOn_medianLoss {G : ℝ → ℝ} (hG_range : ∀ x, 0 < G x ∧ G x < 1)
    (hG_cd : ContDiff ℝ 3 G) (hG_symm : ∀ x, G (-x) = 1 - G x)
    (hG_logconc : ∀ x, deriv (deriv (Real.log ∘ G)) x ≤ 0) (s : ℝ) :
    ConvexOn ℝ Set.univ (medianLoss G s) := by
  have hcd := contDiff_medianLoss hG_range hG_cd hG_symm s
  have hd1 : DifferentiableOn ℝ (medianLoss G s) Set.univ :=
    (hcd.differentiable (by norm_num)).differentiableOn
  have hd2 : DifferentiableOn ℝ (deriv (medianLoss G s)) Set.univ := by
    have hcd1 : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (medianLoss G s) := by
      simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using hcd
    exact ((contDiff_succ_iff_deriv.mp hcd1).2.2.differentiable (by norm_num)).differentiableOn
  refine convexOn_of_deriv2_nonneg' convex_univ hd1 hd2 fun x _ ↦ ?_
  change 0 ≤ deriv (deriv (medianLoss G s)) x
  rw [deriv_two_medianLoss hG_range hG_cd hG_symm s x]
  linarith [hG_logconc (s - x), hG_logconc (x - s)]

private lemma coordinateDeriv_comp_proj_zero {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.coordinateDeriv [0] (fun η : EuclideanSpace ℝ (Fin 1) ↦ ψ (η 0)) θ =
      deriv ψ (θ 0) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hfderiv : HasFDerivAt (ψ ∘ L) (deriv ψ (L θ) • L) θ :=
    HasDerivAt.comp_hasFDerivAt θ (hψ (L θ)).hasDerivAt L.hasFDerivAt
  have heq : (fun η : EuclideanSpace ℝ (Fin 1) ↦ ψ (η 0)) = ψ ∘ L := rfl
  rw [heq, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfderiv.fderiv]
  simp [L]

private lemma coordinateDeriv_two_comp_proj_zero {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.coordinateDeriv [0, 0] (fun η : EuclideanSpace ℝ (Fin 1) ↦ ψ (η 0)) θ =
      deriv (deriv ψ) (θ 0) := by
  rw [TauCeti.coordinateDeriv_cons]
  have heq : TauCeti.coordinateDeriv [0] (fun η : EuclideanSpace ℝ (Fin 1) ↦ ψ (η 0)) =
      fun η : EuclideanSpace ℝ (Fin 1) ↦ deriv ψ (η 0) :=
    funext fun η ↦ coordinateDeriv_comp_proj_zero hψ η
  rw [heq]
  have h := coordinateDeriv_comp_proj_zero hψ' θ
  rwa [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil] at h

private lemma coordinateDeriv_three_comp_proj_zero {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ))
    (hψ'' : Differentiable ℝ (deriv (deriv ψ)))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.coordinateDeriv [0, 0, 0] (fun η : EuclideanSpace ℝ (Fin 1) ↦ ψ (η 0)) θ =
      deriv (deriv (deriv ψ)) (θ 0) := by
  rw [TauCeti.coordinateDeriv_cons]
  have heq : TauCeti.coordinateDeriv [0, 0] (fun η : EuclideanSpace ℝ (Fin 1) ↦ ψ (η 0)) =
      fun η : EuclideanSpace ℝ (Fin 1) ↦ deriv (deriv ψ) (η 0) :=
    funext fun η ↦ coordinateDeriv_two_comp_proj_zero hψ hψ' η
  rw [heq]
  have h := coordinateDeriv_comp_proj_zero hψ'' θ
  rwa [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil] at h

private lemma posDef_fin1_of_pos {c : ℝ} (hc : 0 < c) :
    (Matrix.of fun _ _ : Fin 1 ↦ c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian]
    ext i j; fin_cases i; fin_cases j; rfl
  · have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
    have hquad : star x ⬝ᵥ (Matrix.of fun _ _ : Fin 1 ↦ c) *ᵥ x = c * (x 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec]
      ring
    rw [hquad]
    exact mul_pos hc (sq_pos_of_ne_zero hx0)

end MedianCalculus

/-! ### 3. Main theorems (`section:median`) and scalar-`ℝ` wrapper -/

section MedianTheorem

/-- **Median-based generalized posterior regularity (`section:median`)**: if `G : ℝ → (0, 1)` is
`C³`, symmetric (`G(-x) = 1 - G(x)`), globally log-concave (`(log G)'' ≤ 0`), and strictly
log-concave at `0` (`(log G)''(0) < 0`), and `m n → θ₀ 0`, then for any open ball `E ⊆ ℝ¹`,
`f_n(θ) = medianLossVec G (m n) θ` satisfies every convex regularity, convergence, stationarity,
positive-definite Hessian, and uniform third-derivative boundedness condition of
`theorem:altogether` with limit `f(θ) = medianLossVec G (θ₀ 0) θ`. -/
theorem median_satisfies_altogether {G : ℝ → ℝ}
    (hG_range : ∀ x, 0 < G x ∧ G x < 1) (hG_cd : ContDiff ℝ 3 G)
    (hG_symm : ∀ x, G (-x) = 1 - G x)
    (hG_logconc : ∀ x, deriv (deriv (Real.log ∘ G)) x ≤ 0)
    (hG_logconc_zero : deriv (deriv (Real.log ∘ G)) 0 < 0)
    {m : ℕ → ℝ} {θ₀ : EuclideanSpace ℝ (Fin 1)}
    (hm_lim : Tendsto m atTop (𝓝 (θ₀ 0)))
    {E : Set (EuclideanSpace ℝ (Fin 1))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin 1), ∃ r > 0, E = Metric.ball c r) :
    (∀ n, Measurable (medianLossVec G (m n))) ∧
    (∀ n, ContDiffOn ℝ 3 (medianLossVec G (m n)) E) ∧
    (∀ n, ConvexOn ℝ Set.univ (medianLossVec G (m n))) ∧
    (∀ θ : EuclideanSpace ℝ (Fin 1),
      Tendsto (fun n ↦ medianLossVec G (m n) θ) atTop (𝓝 (medianLossVec G (θ₀ 0) θ))) ∧
    coordGradient (medianLossVec G (θ₀ 0)) θ₀ = 0 ∧
    (coordHessian (medianLossVec G (θ₀ 0)) θ₀).PosDef ∧
    (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (medianLossVec G (m n)) θ ≤ C) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hcd : ∀ s, ContDiff ℝ 3 (medianLossVec G s) := fun s ↦
    (contDiff_medianLoss hG_range hG_cd hG_symm s).comp L.contDiff
  have hconv : ∀ s, ConvexOn ℝ Set.univ (medianLossVec G s) := fun s ↦ by
    have hc := convexOn_medianLoss hG_range hG_cd hG_symm hG_logconc s
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simpa [medianLossVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      hc.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) ha hb hab
  have hlim : ∀ θ : EuclideanSpace ℝ (Fin 1),
      Tendsto (fun n ↦ medianLossVec G (m n) θ) atTop (𝓝 (medianLossVec G (θ₀ 0) θ)) := by
    intro θ
    have hG_cont : Continuous G := (hG_cd.continuous)
    have hdiff_lim : Tendsto (fun n ↦ m n - θ 0) atTop (𝓝 (θ₀ 0 - θ 0)) :=
      hm_lim.sub tendsto_const_nhds
    have hG_lim : Tendsto (fun n ↦ G (m n - θ 0)) atTop (𝓝 (G (θ₀ 0 - θ 0))) :=
      (hG_cont.continuousAt.tendsto).comp hdiff_lim
    have hprod_lim : Tendsto (fun n ↦ G (m n - θ 0) * (1 - G (m n - θ 0))) atTop
        (𝓝 (G (θ₀ 0 - θ 0) * (1 - G (θ₀ 0 - θ 0)))) :=
      hG_lim.mul (tendsto_const_nhds.sub hG_lim)
    have hpos : G (θ₀ 0 - θ 0) * (1 - G (θ₀ 0 - θ 0)) ≠ 0 :=
      (mul_pos (hG_range _).1 (sub_pos.mpr (hG_range _).2)).ne'
    have hlog_lim := (Real.continuousAt_log hpos).tendsto.comp hprod_lim
    simpa only [medianLossVec_apply, medianLoss_apply, Function.comp_def] using
      tendsto_const_nhds.mul hlog_lim
  have hd_diff : ∀ s, Differentiable ℝ (medianLoss G s) := fun s ↦
    (contDiff_medianLoss hG_range hG_cd hG_symm s).differentiable (by norm_num)
  have hd2_diff : ∀ s, Differentiable ℝ (deriv (medianLoss G s)) := fun s ↦ by
    have h1 : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (medianLoss G s) := by
      simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using
        contDiff_medianLoss hG_range hG_cd hG_symm s
    exact ((contDiff_succ_iff_deriv.mp h1).2.2.differentiable (by norm_num))
  have hd3_diff : ∀ s, Differentiable ℝ (deriv (deriv (medianLoss G s))) := fun s ↦ by
    have h1 : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (medianLoss G s) := by
      simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using
        contDiff_medianLoss hG_range hG_cd hG_symm s
    have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (deriv (medianLoss G s)) := by
      simpa only [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using
        (contDiff_succ_iff_deriv.mp h1).2.2
    exact ((contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num))
  have hgrad₀ : coordGradient (medianLossVec G (θ₀ 0)) θ₀ = 0 := by
    ext i
    rw [Fin.eq_zero i, coordGradient_apply, medianLossVec_def,
      coordinateDeriv_comp_proj_zero (hd_diff (θ₀ 0)) θ₀,
      deriv_medianLoss hG_range hG_cd hG_symm (θ₀ 0) (θ₀ 0)]
    simp
  have hH₀_pos : (coordHessian (medianLossVec G (θ₀ 0)) θ₀).PosDef := by
    have heq : coordHessian (medianLossVec G (θ₀ 0)) θ₀ =
        Matrix.of fun _ _ : Fin 1 ↦ -deriv (deriv (Real.log ∘ G)) 0 := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, coordHessian_apply, Matrix.of_apply, medianLossVec_def,
        coordinateDeriv_two_comp_proj_zero (hd_diff (θ₀ 0)) (hd2_diff (θ₀ 0)) θ₀,
        deriv_two_medianLoss hG_range hG_cd hG_symm (θ₀ 0) (θ₀ 0)]
      simp only [sub_self]
      ring
    rw [heq]
    exact posDef_fin1_of_pos (neg_pos.mpr hG_logconc_zero)
  obtain ⟨c_E, r_E, _, hE_eq⟩ := hE_ball
  have hE_bdd : Bornology.IsBounded E := hE_eq ▸ Metric.isBounded_ball
  let K : Set (EuclideanSpace ℝ (Fin 1)) := closure E
  have hK : IsCompact K := hE_bdd.isCompact_closure
  let s_seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ EuclideanSpace.single 0 (m n)
  have hsingle_cont : Continuous (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) := by
    have heq : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) =
        fun t ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext t i; simp [Fin.eq_zero i]
    rw [heq]
    fun_prop
  have hs_lim : Tendsto s_seq atTop (𝓝 (EuclideanSpace.single 0 (θ₀ 0))) :=
    (hsingle_cont.continuousAt.tendsto).comp hm_lim
  let S : Set (EuclideanSpace ℝ (Fin 1)) :=
    insert (EuclideanSpace.single 0 (θ₀ 0)) (Set.range s_seq)
  have hS : IsCompact S := hs_lim.isCompact_insert_range
  have hs_mem : ∀ n, s_seq n ∈ S := fun n ↦ Set.mem_insert_of_mem _ (Set.mem_range_self n)
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun θ s ↦ medianLoss G (s 0) (θ 0)
  have hcont : ∀ i j k : Fin 1, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        TauCeti.coordinateDeriv [i, j, k] (fun θ ↦ h θ p.2) p.1) (K ×ˢ S) := by
    intro i j k
    rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k]
    have h_eq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          TauCeti.coordinateDeriv [0, 0, 0] (fun θ ↦ h θ p.2) p.1) =
        fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (1 / 2 : ℝ) *
            (deriv (deriv (deriv (Real.log ∘ G))) (p.2 0 - p.1 0) -
              deriv (deriv (deriv (Real.log ∘ G))) (p.1 0 - p.2 0)) := by
      ext p
      dsimp only [h]
      rw [coordinateDeriv_three_comp_proj_zero (hd_diff (p.2 0)) (hd2_diff (p.2 0))
        (hd3_diff (p.2 0)) p.1,
        deriv_three_medianLoss hG_range hG_cd hG_symm (p.2 0) (p.1 0)]
    rw [h_eq]
    have hℓ3_cont : Continuous (deriv (deriv (deriv (Real.log ∘ G)))) :=
      continuous_deriv_three_log_comp hG_range hG_cd
    have hp1 : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst
    have hp2 : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd
    exact (continuous_const.mul ((hℓ3_cont.comp (hp2.sub hp1)).sub
      (hℓ3_cont.comp (hp1.sub hp2)))).continuousOn
  obtain ⟨C, _, hC⟩ :=
    uniformlyBounded_coordinateDeriv_three_of_parametric_compact hK hS hs_mem hcont
  refine ⟨fun n ↦ (hcd (m n)).continuous.measurable,
    fun n ↦ (hcd (m n)).contDiffOn,
    fun n ↦ hconv (m n),
    hlim, hgrad₀, hH₀_pos, ⟨C, fun n θ hθ ↦ ?_⟩⟩
  rw [frobeniusNormThree_apply]
  have hs_eval : ∀ n, (fun x ↦ h x (s_seq n)) = medianLossVec G (m n) := fun n ↦ by
    ext x
    simp [h, medianLossVec_apply, s_seq]
  simpa only [hs_eval n] using hC n θ (subset_closure hθ)

/-- **Median-based generalized posterior Bernstein–von Mises, Laplace, and concentration**:
combining `median_satisfies_altogether` with `altogether_of_convex` gives stationary point
convergence, ball concentration, Laplace approximation, and `L¹`/`tvDist` asymptotic normality for
any Lebesgue prior density `π` continuous and positive at `θ₀`. -/
theorem median_bvm_laplace_and_concentration {G : ℝ → ℝ}
    (hG_range : ∀ x, 0 < G x ∧ G x < 1) (hG_cd : ContDiff ℝ 3 G)
    (hG_symm : ∀ x, G (-x) = 1 - G x)
    (hG_logconc : ∀ x, deriv (deriv (Real.log ∘ G)) x ≤ 0)
    (hG_logconc_zero : deriv (deriv (Real.log ∘ G)) 0 < 0)
    {m : ℕ → ℝ} {θ₀ : EuclideanSpace ℝ (Fin 1)}
    (hm_lim : Tendsto m atTop (𝓝 (θ₀ 0)))
    {E : Set (EuclideanSpace ℝ (Fin 1))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin 1), ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : θ₀ ∈ E)
    {π : EuclideanSpace ℝ (Fin 1) → ℝ} (hπ_meas : Measurable π)
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int1 : ∫ θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀) :
    AltogetherAsymptotics Set.univ E θ₀ π
      (fun n θ ↦ medianLossVec G (m n) θ) (medianLossVec G (θ₀ 0)) := by
  obtain ⟨c_E, r_E, _, hE_eq⟩ := hE_ball
  have hE_open : IsOpen E := hE_eq ▸ Metric.isOpen_ball
  have hE_bdd : Bornology.IsBounded E := hE_eq ▸ Metric.isBounded_ball
  have hπ_int1' : ∫ θ in Set.univ, π θ = 1 := by simpa only [setIntegral_univ] using hπ_int1
  obtain ⟨hmeas, hcd, hconv, hlim, hgrad, hpd, hf3⟩ :=
    median_satisfies_altogether hG_range hG_cd hG_symm hG_logconc hG_logconc_zero hm_lim
      ⟨c_E, r_E, ‹_›, hE_eq⟩
  exact altogether_of_convex MeasurableSet.univ (Set.subset_univ E) hE_open hE_bdd hθ₀_E hπ_meas
    (fun θ _ ↦ hπ_nn θ) hπ_int1' hπ_cont hπ_pos hmeas hcd (fun θ _ ↦ hlim θ) hpd hf3 hconv hgrad

/-- **Scalar-`ℝ` wrapper for `section:median`**: given scalar `θ₀ : ℝ`, `m n → θ₀`, and an open
interval `E = Metric.ball c r` (`r > 0`) containing `θ₀`, establishes scalar `C³` regularity,
global convexity, pointwise convergence, critical-point and strict-curvature conditions at `θ₀`,
uniform scalar third-derivative boundedness on `E`, and `AltogetherAsymptotics` on the lifted
interval in `EuclideanSpace ℝ (Fin 1)`. -/
theorem median_satisfies_altogether_real {G : ℝ → ℝ}
    (hG_range : ∀ x, 0 < G x ∧ G x < 1) (hG_cd : ContDiff ℝ 3 G)
    (hG_symm : ∀ x, G (-x) = 1 - G x)
    (hG_logconc : ∀ x, deriv (deriv (Real.log ∘ G)) x ≤ 0)
    (hG_logconc_zero : deriv (deriv (Real.log ∘ G)) 0 < 0)
    {m : ℕ → ℝ} {θ₀ : ℝ} (hm_lim : Tendsto m atTop (𝓝 θ₀))
    {E : Set ℝ} (hE_ball : ∃ c : ℝ, ∃ r > 0, E = Metric.ball c r) (hθ₀_E : θ₀ ∈ E)
    {π : EuclideanSpace ℝ (Fin 1) → ℝ} (hπ_meas : Measurable π)
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int1 : ∫ θ, π θ = 1)
    (hπ_cont : ContinuousAt π (EuclideanSpace.single 0 θ₀))
    (hπ_pos : 0 < π (EuclideanSpace.single 0 θ₀)) :
    (∀ n, ContDiff ℝ 3 (medianLoss G (m n))) ∧
    (∀ n, ConvexOn ℝ Set.univ (medianLoss G (m n))) ∧
    (∀ θ : ℝ, Tendsto (fun n ↦ medianLoss G (m n) θ) atTop (𝓝 (medianLoss G θ₀ θ))) ∧
    deriv (medianLoss G θ₀) θ₀ = 0 ∧
    0 < deriv (deriv (medianLoss G θ₀)) θ₀ ∧
    (∃ C : ℝ, ∀ n, ∀ θ ∈ E, |deriv (deriv (deriv (medianLoss G (m n)))) θ| ≤ C) ∧
    AltogetherAsymptotics Set.univ
      {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ E}
      (EuclideanSpace.single 0 θ₀) π
      (fun n θ ↦ medianLossVec G (m n) θ) (medianLossVec G θ₀) := by
  obtain ⟨c_E, r_E, hr_E, hE_eq⟩ := hE_ball
  let E_vec : Set (EuclideanSpace ℝ (Fin 1)) := {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ E}
  let θ₀_vec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 θ₀
  have hθ₀_0 : θ₀_vec 0 = θ₀ := by simp [θ₀_vec]
  have hE_vec_eq : E_vec = Metric.ball (EuclideanSpace.single 0 c_E) r_E := by
    ext θ
    simp only [E_vec, Set.mem_ofPred_eq, hE_eq, Metric.mem_ball]
    have hnorm : dist θ (EuclideanSpace.single 0 c_E) = dist (θ 0) c_E := by
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.sqrt_sq_eq_abs]
    rw [hnorm]
  have hm_lim' : Tendsto m atTop (𝓝 (θ₀_vec 0)) := by simpa only [hθ₀_0] using hm_lim
  have hθ₀_mem : θ₀_vec ∈ E_vec := by simpa [E_vec, hθ₀_0] using hθ₀_E
  obtain ⟨_, _, _, hlim_vec, _, _, ⟨C, hC⟩⟩ :=
    median_satisfies_altogether hG_range hG_cd hG_symm hG_logconc hG_logconc_zero hm_lim'
      ⟨EuclideanSpace.single 0 c_E, r_E, hr_E, hE_vec_eq⟩
  have hbvm := median_bvm_laplace_and_concentration
    hG_range hG_cd hG_symm hG_logconc hG_logconc_zero hm_lim'
    ⟨EuclideanSpace.single 0 c_E, r_E, hr_E, hE_vec_eq⟩ hθ₀_mem hπ_meas hπ_nn hπ_int1
    hπ_cont hπ_pos
  have hd_diff : ∀ s, Differentiable ℝ (medianLoss G s) := fun s ↦
    (contDiff_medianLoss hG_range hG_cd hG_symm s).differentiable (by norm_num)
  have hd2_diff : ∀ s, Differentiable ℝ (deriv (medianLoss G s)) := fun s ↦ by
    have h1 : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (medianLoss G s) := by
      simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using
        contDiff_medianLoss hG_range hG_cd hG_symm s
    exact (contDiff_succ_iff_deriv.mp h1).2.2.differentiable (by norm_num)
  have hd3_diff : ∀ s, Differentiable ℝ (deriv (deriv (medianLoss G s))) := fun s ↦ by
    have h1 : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (medianLoss G s) := by
      simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using
        contDiff_medianLoss hG_range hG_cd hG_symm s
    have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (deriv (medianLoss G s)) := by
      simpa only [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using
        (contDiff_succ_iff_deriv.mp h1).2.2
    exact (contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num)
  refine ⟨fun n ↦ contDiff_medianLoss hG_range hG_cd hG_symm (m n),
    fun n ↦ convexOn_medianLoss hG_range hG_cd hG_symm hG_logconc (m n),
    fun θ ↦ by simpa [medianLossVec_apply, hθ₀_0] using hlim_vec (EuclideanSpace.single 0 θ),
    by rw [deriv_medianLoss hG_range hG_cd hG_symm θ₀ θ₀]; simp,
    by
      rw [deriv_two_medianLoss hG_range hG_cd hG_symm θ₀ θ₀, sub_self]
      linarith [hG_logconc_zero],
    ⟨C, fun n θ hθ ↦ ?_⟩,
    by simpa only [hθ₀_0] using hbvm⟩
  have hθ_vec : EuclideanSpace.single 0 θ ∈ E_vec := by simpa [E_vec] using hθ
  have hfrob := hC n (EuclideanSpace.single 0 θ) hθ_vec
  rw [frobeniusNormThree_apply] at hfrob
  have hsum_single : (∑ i : Fin 1, ∑ j : Fin 1, ∑ k : Fin 1,
      (TauCeti.coordinateDeriv [i, j, k] (medianLossVec G (m n))
        (EuclideanSpace.single 0 θ)) ^ 2) =
      (deriv (deriv (deriv (medianLoss G (m n)))) θ) ^ 2 := by
    simp only [Fin.sum_univ_one, Fin.isValue]
    rw [medianLossVec_def, coordinateDeriv_three_comp_proj_zero (hd_diff (m n))
      (hd2_diff (m n)) (hd3_diff (m n)) (EuclideanSpace.single 0 θ)]
    simp
  rwa [hsum_single, Real.sqrt_sq_eq_abs] at hfrob

end MedianTheorem

/-! ### 4. Logistic c.d.f. joint non-vacuity witness -/

section MedianWitness

/-- **Logistic median-posterior witness**: with the logistic cumulative distribution function
`G(x) = (1 + exp(-x))⁻¹`, convergent sample medians `m_n = θ₀ 0 + (n + 1)⁻¹`, and the standard
Gaussian prior `stdGaussian (EuclideanSpace ℝ (Fin 1))`, every hypothesis of
`median_satisfies_altogether` holds jointly on `Metric.ball θ₀ r` (`r > 0`), yielding posterior
concentration, Laplace approximation, and `L¹`/`tvDist` asymptotic normality. -/
theorem medianPosterior_logistic_witness (θ₀ : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 < r) :
    let G : ℝ → ℝ := fun x ↦ (1 + Real.exp (-x))⁻¹
    let m : ℕ → ℝ := fun n ↦ θ₀ 0 + ((n : ℝ) + 1)⁻¹
    let E : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball θ₀ r
    let π : EuclideanSpace ℝ (Fin 1) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let f_n : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun n θ ↦ medianLossVec G (m n) θ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := medianLossVec G (θ₀ 0)
    let H₀ : Matrix (Fin 1) (Fin 1) ℝ := coordHessian f θ₀
    (∀ x, 0 < G x ∧ G x < 1) ∧
      StrictMono G ∧
      Tendsto G atBot (𝓝 0) ∧
      Tendsto G atTop (𝓝 1) ∧
      coordGradient f θ₀ = 0 ∧
      H₀.PosDef ∧
      ∃ θ_n : ℕ → EuclideanSpace ℝ (Fin 1),
        Tendsto θ_n atTop (𝓝 θ₀) ∧
          (∀ᶠ n in atTop, θ_n n ∈ E ∧ coordGradient (f_n n) (θ_n n) = 0) ∧
          Tendsto (fun n ↦ f_n n (θ_n n)) atTop (𝓝 (f θ₀)) ∧
          (∀ᶠ n : ℕ in atTop,
            0 < ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ ∧
              Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) volume ∧
              posteriorPartitionLIntegral μ f_n n < ∞) ∧
          (∀ ε > 0, Tendsto (fun n ↦
            ∫ θ in Metric.ball θ₀ ε, posteriorDensity π f_n n θ) atTop (𝓝 1)) ∧
          (∀ ε > 0, Tendsto (fun n ↦
            (generalizedPosteriorMeasure μ f_n n).real (Metric.ball θ₀ ε)) atTop (𝓝 1)) ∧
          Tendsto (fun n : ℕ ↦ (∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ) /
            ((Real.exp (-(n : ℝ) * f_n n (θ_n n)) * π θ₀ / |H₀.det| ^ (1 / 2 : ℝ)) *
              (2 * Real.pi / (n : ℝ)) ^ ((1 : ℝ) / 2))) atTop (𝓝 1) ∧
          Tendsto (fun n ↦ ∫ x, |rescaledPosteriorDensity π f_n θ_n n x -
            TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x|) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ tvDist
            ((generalizedPosteriorMeasure μ f_n n).map
              (fun θ ↦ Real.sqrt (n : ℝ) • (θ - θ_n n)))
            (multivariateGaussian 0 H₀⁻¹)) atTop (𝓝 0) := by
  dsimp only
  let G : ℝ → ℝ := fun x ↦ (1 + Real.exp (-x))⁻¹
  let m : ℕ → ℝ := fun n ↦ θ₀ 0 + ((n : ℝ) + 1)⁻¹
  have hG_range : ∀ x, 0 < G x ∧ G x < 1 := fun x ↦ by
    have hpos : 0 < Real.exp (-x) := Real.exp_pos _
    exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hG_cd : ContDiff ℝ 3 G := by
    have hden : ContDiff ℝ (⊤ : WithTop ℕ∞) fun x : ℝ ↦ 1 + Real.exp (-x) :=
      contDiff_const.add contDiff_neg.exp
    exact (hden.inv fun x ↦ by positivity).of_le le_top
  have hG_symm : ∀ x, G (-x) = 1 - G x := fun x ↦ by
    dsimp only [G]
    rw [neg_neg, Real.exp_neg]
    have h1 : 0 < Real.exp x := Real.exp_pos x
    field_simp
    ring
  have hG_strictMono : StrictMono G := fun x y hxy ↦ by
    dsimp only [G]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)])
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atBot atTop :=
      tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
    exact tendsto_inv_atTop_zero.comp h1
  have hG_top : Tendsto G atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 1) := by
      simpa only [add_zero, Function.comp_def] using
        tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    simpa only [inv_one] using h1.inv₀ one_ne_zero
  have hlogG_deriv : ∀ x, deriv (Real.log ∘ G) x = (1 + Real.exp x)⁻¹ := fun x ↦ by
    have hden_pos : 0 < 1 + Real.exp (-x) := by positivity
    have hlog_eq : Real.log ∘ G = fun t ↦ -Real.log (1 + Real.exp (-t)) := by
      ext t; dsimp [Function.comp, G]; rw [Real.log_inv]
    have hd1 : HasDerivAt (fun t ↦ 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp.const_add 1
    have hd2 : HasDerivAt (fun t ↦ -Real.log (1 + Real.exp (-t)))
        (Real.exp (-x) / (1 + Real.exp (-x))) x := by
      have h := (hd1.log hden_pos.ne').neg
      convert h using 1
      ring
    rw [hlog_eq, hd2.deriv, Real.exp_neg]
    have hex : 0 < Real.exp x := Real.exp_pos x
    field_simp
    ring
  have hlogG_deriv2 : ∀ x,
      deriv (deriv (Real.log ∘ G)) x = -Real.exp x / (1 + Real.exp x) ^ 2 := fun x ↦ by
    have heq : deriv (Real.log ∘ G) = fun t ↦ (1 + Real.exp t)⁻¹ := funext hlogG_deriv
    have hd1 : HasDerivAt (fun t ↦ 1 + Real.exp t) (Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_add 1
    have hd2 : HasDerivAt (fun t ↦ (1 + Real.exp t)⁻¹) (-Real.exp x / (1 + Real.exp x) ^ 2) x :=
      hd1.inv (by positivity)
    rw [heq, hd2.deriv]
  have hG_logconc : ∀ x, deriv (deriv (Real.log ∘ G)) x ≤ 0 := fun x ↦ by
    rw [hlogG_deriv2 x]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) (sq_nonneg _)
  have hG_logconc_zero : deriv (deriv (Real.log ∘ G)) 0 < 0 := by
    rw [hlogG_deriv2 0]
    norm_num
  have hm_lim : Tendsto m atTop (𝓝 (θ₀ 0)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
    simpa only [m, add_zero] using tendsto_const_nhds.add h0
  set π : EuclideanSpace ℝ (Fin 1) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
  have hπ_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      π x = (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) :=
    fun x ↦ by
      dsimp only [π]; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
      have hlin : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (x - 0) = x := by
        ext i; simp [Matrix.toEuclideanLin]
      rw [inv_one, hlin, Matrix.det_one, Real.one_rpow, mul_one, sub_zero,
        real_inner_self_eq_norm_sq]
  have hμ_std : (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))).withDensity
      (fun θ ↦ ENNReal.ofReal (π θ)) = stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
    rw [Measure.restrict_univ, TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hπ_eq x])
  have hπ_meas : Measurable π := TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1
  have hπ_nn : ∀ θ : EuclideanSpace ℝ (Fin 1), 0 ≤ π θ :=
    fun θ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 θ
  have hπ_cont : ContinuousAt π θ₀ :=
    (show Continuous π by rw [funext hπ_eq]; fun_prop).continuousAt
  have hπ_pos : 0 < π θ₀ :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos
      (by simp : (0 : ℝ) < (1 : Matrix (Fin 1) (Fin 1) ℝ).det) 0 θ₀
  have hπ_int1 : ∫ θ, π θ = 1 := by
    have h1 : (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ)) Set.univ = 1 := by
      have hstd_eq := hμ_std; rw [Measure.restrict_univ] at hstd_eq
      rw [hstd_eq]; exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    have hπ_int : Integrable π volume := ⟨hπ_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hπ_nn), h1]
      exact ENNReal.one_lt_top⟩
    have h2 := ofReal_integral_eq_lintegral_ofReal hπ_int (Filter.Eventually.of_forall hπ_nn)
    rw [h1] at h2
    simpa [ENNReal.toReal_ofReal (integral_nonneg hπ_nn)] using congrArg ENNReal.toReal h2
  obtain ⟨_, _, _, _, hgrad₀, hH₀_pos, _⟩ :=
    median_satisfies_altogether hG_range hG_cd hG_symm hG_logconc hG_logconc_zero hm_lim
      ⟨θ₀, r, hr, rfl⟩
  have hbvm := median_bvm_laplace_and_concentration
    hG_range hG_cd hG_symm hG_logconc hG_logconc_zero hm_lim
    ⟨θ₀, r, hr, rfl⟩ (Metric.mem_ball_self hr) hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos
  rw [altogetherAsymptotics_iff] at hbvm
  obtain ⟨θ_n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hbvm
  refine ⟨hG_range, hG_strictMono, hG_bot, hG_top, hgrad₀, hH₀_pos, θ_n, h1, h2, h3, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · refine h4.mono fun n ⟨ha, hb, hc⟩ ↦ ?_
    rw [setIntegral_univ] at ha; rw [integrableOn_univ] at hb; rw [hμ_std] at hc
    exact ⟨ha, hb, hc⟩
  · simpa only [Set.indicator_univ] using h5
  · simpa only [hμ_std] using h6
  · simpa only [setIntegral_univ, Nat.cast_one] using h7
  · simpa only [Set.indicator_univ] using h8
  · simpa only [hμ_std] using h9

end MedianWitness

end Papers.arxiv_1907_09611
