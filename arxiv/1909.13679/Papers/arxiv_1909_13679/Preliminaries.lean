module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanan A. Wahash, Mohammed S. Abdo, Satish
   K. Panchal, Sandeep P. Bhairat, "Existence of solution for Hilfer fractional differential
   problem with nonlocal boundary condition", arXiv:1909.13679 (v1),
   https://arxiv.org/abs/1909.13679v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.HilferDerivative
public import PaperLib.Dynamics.FixedPoints.KuratowskiMeasure

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

/-!
# Fractional Calculus Preliminaries and Kuratowski Integral Inequality

Formalizes the fractional calculus and measure-of-noncompactness preliminaries on real normed and
Banach spaces $E$:

- the Hilfer order parameter $\gamma(\mu, \nu) = \mu + \nu(1 - \mu) = \mu + \nu - \mu\nu$, the
  interval-integral representation of the left-sided Riemann–Liouville fractional integral
  $I_{a^+}^\mu$, the composite representation $D_{a^+}^{\mu, \nu} = I_{a^+}^{\nu(1 - \mu)}
  D_{a^+}^\gamma$, and the endpoint reductions to the Riemann–Liouville ($\nu = 0$) and Caputo
  ($\nu = 1$) fractional derivatives;
- power-weighted continuous and differentiable spaces $C_\gamma([a, b]; E)$,
  $C_{1 - \gamma}^n([a, b]; E)$, $C_{1 - \gamma}^\gamma([a, b]; E)$, and
  $C_{1 - \gamma}^{\mu, \nu}([a, b]; E)$, together with the inclusion
  $C_{1 - \gamma}^\gamma([a, b]; E) \subseteq C_{1 - \gamma}^{\mu, \nu}([a, b]; E)$;
- the semigroup identity $I_{a^+}^\mu I_{a^+}^\nu = I_{a^+}^{\mu + \nu}$, left-inversion
  $D_{a^+}^\mu I_{a^+}^\mu g = g$, Euler Gamma power rules, Hilfer–Riemann–Liouville commutation
  identities, fractional Fundamental Theorems of Calculus, and right-hand boundary vanishing
  $\lim_{t \to a^+} I_{a^+}^\mu g(t) = 0$ for $\gamma < \mu$;
- properties of the Kuratowski measure of noncompactness $\alpha$, Szufla's integral inequality
  for $\alpha$, and the Cauchy–Volterra integral equivalence for Hilfer initial value problems.
-/

public section

namespace Papers.arxiv_1909_13679

open MeasureTheory Dynamics Filter Set
open scoped Topology Interval Pointwise ENNReal

/-! ### Hilfer Order Parameter and Fractional Operators -/

section FractionalOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hilfer composite order parameter $\gamma = \mu + \nu(1 - \mu) = \mu + \nu - \mu\nu$. -/
@[expose] def hilferOrderParam (μ ν : ℝ) : ℝ := MeasureTheory.hilferParam μ ν

/-- Definitional unfolding of `hilferOrderParam`. -/
lemma hilferOrderParam_def (μ ν : ℝ) :
    hilferOrderParam μ ν = μ + ν * (1 - μ) := hilferParam_def μ ν

/-- Expanded polynomial identity $\gamma(\mu, \nu) = \mu + \nu - \mu\nu$. -/
theorem hilferOrderParam_eq (μ ν : ℝ) : hilferOrderParam μ ν = μ + ν - μ * ν := by
  rw [hilferOrderParam_def]; ring

/-- Positivity $\gamma(\mu, \nu) > 0$ when $0 < \mu \le 1$ and $0 \le \nu$. -/
theorem hilferOrderParam_pos {μ ν : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (hν₀ : 0 ≤ ν) :
    0 < hilferOrderParam μ ν :=
  hilferParam_pos hμ₀ hμ₁ hν₀

/-- Strict upper bound $\gamma(\mu, \nu) < 1$ when $\mu < 1$ and $\nu < 1$. -/
theorem hilferOrderParam_lt_one {μ ν : ℝ} (hμ₁ : μ < 1) (hν₁ : ν < 1) :
    hilferOrderParam μ ν < 1 :=
  hilferParam_lt_one hμ₁ hν₁

/-- Non-strict upper bound $\gamma(\mu, \nu) \le 1$ when $\mu \le 1$ and $\nu \le 1$. -/
theorem hilferOrderParam_le_one {μ ν : ℝ} (hμ₁ : μ ≤ 1) (hν₁ : ν ≤ 1) :
    hilferOrderParam μ ν ≤ 1 :=
  hilferParam_le_one hμ₁ hν₁

/-- Complementary weight identity $1 - \gamma(\mu, \nu) = (1 - \nu)(1 - \mu)$. -/
theorem one_sub_hilferOrderParam (μ ν : ℝ) :
    1 - hilferOrderParam μ ν = (1 - ν) * (1 - μ) :=
  one_sub_hilferParam μ ν

/-- Order-sum identity $1 - \gamma(\mu, \nu) + \mu = 1 - \nu(1 - \mu)$. -/
theorem one_sub_hilferOrderParam_add_order (μ ν : ℝ) :
    1 - hilferOrderParam μ ν + μ = 1 - ν * (1 - μ) := by
  rw [hilferOrderParam_def]; ring

/-- Interval-integral formula for the left-sided Riemann–Liouville fractional integral of order
$\mu > 0$ at $t \ge a$: $(I_{a^+}^\mu g)(t) = \Gamma(\mu)^{-1} \bullet \int_a^t
(t - s)^{\mu - 1} \bullet g(s)\,\mathrm{d}s$. -/
theorem riemannLiouvilleIntegral_interval_form {a t : ℝ} (μ : ℝ) (hat : a ≤ t) (g : ℝ → E) :
    riemannLiouvilleIntegral μ a g t =
      (Real.Gamma μ)⁻¹ • ∫ s in a..t, (t - s) ^ (μ - 1) • g s :=
  riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral g hat

/-- Composite factorization of the Hilfer fractional derivative on a real Banach space $E$ across
$\mu < 1$, $0 < \nu \le 1$: for $g \in C_{1 - \gamma}([a, b]; E)$ and $t \in (a, b]$,
$(D_{a^+}^{\mu, \nu} g)(t) = (I_{a^+}^{\nu(1 - \mu)} (D_{a^+}^\gamma g))(t)$. -/
theorem hilferDeriv_composite_form [CompleteSpace E] {μ ν a b t : ℝ} {g : ℝ → E}
    (hμ₁ : μ < 1) (hν₀ : 0 < ν) (hν₁ : ν ≤ 1)
    (hg : MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b g) (ht : t ∈ Ioc a b) :
    hilferDeriv μ ν a g t =
      riemannLiouvilleIntegral (ν * (1 - μ)) a
        (riemannLiouvilleDerivGeneral (hilferOrderParam μ ν) a g) t :=
  hilferDeriv_eq_integral_deriv_of_memWeightedContinuousOn hμ₁ hν₀ hν₁ hg ht

/-- Type-$\nu = 0$ endpoint reduction: for $\mu < 1$, $D_{a^+}^{\mu, 0} g(t) = D_{a^+}^\mu g(t)$. -/
theorem hilferDeriv_endpoint_zero {μ : ℝ} (hμ₁ : μ < 1) (a : ℝ) (g : ℝ → E) (t : ℝ) :
    hilferDeriv μ 0 a g t = riemannLiouvilleDeriv μ a g t :=
  hilferDeriv_zero_type hμ₁ a g t

/-- Type-$\nu = 1$ endpoint reduction: for $\mu \neq 1$, $D_{a^+}^{\mu, 1} g(t) =
{}^C D_{a^+}^\mu g(t)$. -/
theorem hilferDeriv_endpoint_one {μ : ℝ} (hμ₁ : μ ≠ 1) (a : ℝ) (g : ℝ → E) (t : ℝ) :
    hilferDeriv μ 1 a g t = caputoDeriv μ a g t :=
  hilferDeriv_one_type hμ₁ a g t

end FractionalOperators

/-! ### Power-Weighted Function Spaces and Inclusion -/

section WeightedSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership characterization of $C_\gamma([a, b]; E)$: $g \in C_\gamma([a, b]; E)$ if and only if
there exists $h$ continuous on $[a, b]$ with $h(t) = (t - a)^\gamma \bullet g(t)$ on $(a, b]$. -/
theorem memWeightedContinuousOn_iff_exists_continuousOn {γ a b : ℝ} {g : ℝ → E} :
    MemWeightedContinuousOn γ a b g ↔
      ∃ h : ℝ → E, ContinuousOn h (Icc a b) ∧ ∀ t ∈ Ioc a b, h t = (t - a) ^ γ • g t :=
  memWeightedContinuousOn_iff

/-- Membership characterization of $C_{1 - \gamma}^{n + 1}([a, b]; E)$: $g$ is $C^n$ on $[a, b]$,
$g^{(n)}$ is differentiable on $(a, b)$, and $g^{(n + 1)} \in C_{1 - \gamma}([a, b]; E)$. -/
theorem memWeightedContDiffOn_succ_iff_eq {n : ℕ} {γ a b : ℝ} {g : ℝ → E} :
    MemWeightedContDiffOn (n + 1) (1 - γ) a b g ↔
      ContDiffOn ℝ n g (Icc a b) ∧
        (∀ t ∈ Ioo a b, DifferentiableAt ℝ (iteratedDeriv n g) t) ∧
        MemWeightedContinuousOn (1 - γ) a b (iteratedDeriv (n + 1) g) :=
  memWeightedContDiffOn_succ_iff

/-- Membership characterization of $C_{1 - \gamma}^\gamma([a, b]; E)$:
$g \in C_{1 - \gamma}([a, b]; E)$ and $D_{a^+}^\gamma g \in C_{1 - \gamma}([a, b]; E)$. -/
theorem memWeightedRiemannLiouvilleSpace_iff_eq {μ ν a b : ℝ} {g : ℝ → E} :
    MemWeightedRiemannLiouvilleSpace μ ν a b g ↔
      MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b g ∧
        MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b
          (riemannLiouvilleDerivGeneral (hilferOrderParam μ ν) a g) :=
  memWeightedRiemannLiouvilleSpace_iff

/-- Membership characterization of $C_{1 - \gamma}^{\mu, \nu}([a, b]; E)$:
$g \in C_{1 - \gamma}([a, b]; E)$ and $D_{a^+}^{\mu, \nu} g \in C_{1 - \gamma}([a, b]; E)$. -/
theorem memWeightedHilferSpace_iff_eq {μ ν a b : ℝ} {g : ℝ → E} :
    MemWeightedHilferSpace μ ν a b g ↔
      MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b g ∧
        MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b (hilferDeriv μ ν a g) :=
  memWeightedHilferSpace_iff

/-- Weighted space inclusion $C_{1 - \gamma}^\gamma([a, b]; E) \subseteq
C_{1 - \gamma}^{\mu, \nu}([a, b]; E)$ on a real Banach space $E$ for $0 < \mu < 1$,
$0 \le \nu \le 1$. -/
theorem weightedRiemannLiouville_subset_weightedHilfer [CompleteSpace E]
    {μ ν a b : ℝ} {g : ℝ → E} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hg : MemWeightedRiemannLiouvilleSpace μ ν a b g) :
    MemWeightedHilferSpace μ ν a b g :=
  memWeightedHilferSpace_of_memWeightedRiemannLiouvilleSpace hμ₀ hμ₁ hν₀ hν₁ hg

end WeightedSpaces

/-! ### Fractional Calculus Identities on Weighted Spaces -/

section FractionalCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Power rule for the left-sided Riemann–Liouville fractional integral: for $\mu > 0$,
$\delta > 0$, and $t > a$, $(I_{a^+}^\mu (s \mapsto (s - a)^{\delta - 1}))(t) =
\frac{\Gamma(\delta)}{\Gamma(\delta + \mu)} (t - a)^{\delta + \mu - 1}$. -/
theorem riemannLiouvilleIntegral_power {μ δ a t : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hat : a < t) :
    riemannLiouvilleIntegral μ a (fun s : ℝ ↦ (s - a) ^ (δ - 1)) t =
      Real.Gamma δ / Real.Gamma (δ + μ) * (t - a) ^ (δ + μ - 1) := by
  rw [riemannLiouvilleIntegral_sub_rpow hμ (by linarith) hat,
    show δ - 1 + 1 = δ by ring, show μ + (δ - 1) + 1 = δ + μ by ring,
    show μ + (δ - 1) = δ + μ - 1 by ring]

/-- Kernel annihilation for the left-sided Riemann–Liouville fractional derivative: for
$0 < \mu < 1$ and $t > a$, $(D_{a^+}^\mu (s \mapsto (s - a)^{\mu - 1}))(t) = 0$. -/
theorem riemannLiouvilleDeriv_power_zero {μ a t : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hat : a < t) :
    riemannLiouvilleDeriv μ a (fun s : ℝ ↦ (s - a) ^ (μ - 1)) t = 0 :=
  riemannLiouvilleDeriv_sub_rpow_self hμ₀ hμ₁ hat

/-- Right-hand boundary limit of the Riemann–Liouville fractional integral: for $a < b$,
$0 \le \gamma < 1$, $\gamma < \mu$, and $g \in C_\gamma([a, b]; E)$,
$\lim_{t \to a^+} (I_{a^+}^\mu g)(t) = 0$. -/
theorem riemannLiouvilleIntegral_tendsto_zero_left {γ μ a b : ℝ} {g : ℝ → E}
    (hab : a < b) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hγμ : γ < μ)
    (hg : MemWeightedContinuousOn γ a b g) :
    Tendsto (riemannLiouvilleIntegral μ a g) (𝓝[>] a) (𝓝 0) := by
  have hμ : 0 < μ := lt_of_le_of_lt hγ₀ hγμ
  have hcont := continuousOn_Icc_riemannLiouvilleIntegral_of_lt hμ hγ₁ hγμ hg
  have hle : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self)
  simpa [riemannLiouvilleIntegral_same] using (hcont a ⟨le_rfl, hab.le⟩).mono_left hle

section Complete

variable [CompleteSpace E]

/-- Semigroup property of the left-sided Riemann–Liouville fractional integral on
$C_\gamma([a, b]; E)$: for $\mu > 0$, $\nu > 0$, $\gamma < 1$, $g \in C_\gamma([a, b]; E)$, and
$t \in [a, b]$, $(I_{a^+}^\mu (I_{a^+}^\nu g))(t) = (I_{a^+}^{\mu + \nu} g)(t)$. -/
theorem riemannLiouvilleIntegral_semigroup {μ ν γ a b t : ℝ} {g : ℝ → E}
    (hμ : 0 < μ) (hν : 0 < ν) (hγ : γ < 1)
    (hg : MemWeightedContinuousOn γ a b g) (ht : t ∈ Icc a b) :
    riemannLiouvilleIntegral μ a (riemannLiouvilleIntegral ν a g) t =
      riemannLiouvilleIntegral (μ + ν) a g t :=
  riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hμ hν hγ hg ht

/-- Left-inversion of the Riemann–Liouville fractional integral by the Riemann–Liouville
fractional derivative: for $0 < \mu < 1$, $\gamma < 1$, $g \in C_\gamma([a, b]; E)$, and
$t \in (a, b)$, $(D_{a^+}^\mu (I_{a^+}^\mu g))(t) = g(t)$. -/
theorem riemannLiouvilleDeriv_left_inv_integral {μ γ a b t : ℝ} {g : ℝ → E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ : γ < 1)
    (hg : MemWeightedContinuousOn γ a b g) (ht : t ∈ Ioo a b) :
    riemannLiouvilleDeriv μ a (riemannLiouvilleIntegral μ a g) t = g t := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - μ) a (riemannLiouvilleIntegral μ a g) =ᶠ[𝓝 t]
      fun s ↦ ∫ u in a..s, g u := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn (sub_pos.mpr hμ₁) hμ₀ hγ hg
      (Ioo_subset_Icc_self hs), sub_add_cancel, riemannLiouvilleIntegral_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le]
  have hcont : ContinuousOn g (Ioo a b) := hg.continuousOn_Ioc.mono Ioo_subset_Ioc_self
  rw [hev.deriv_eq]
  exact (intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable hγ (Ioo_subset_Icc_self ht))
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds ht))).deriv

/-- Hilfer–Riemann–Liouville integral commutation identity: for $0 < \mu < 1$, $0 \le \nu \le 1$,
$\gamma = \mu + \nu(1 - \mu)$, $g \in C_{1 - \gamma}^\gamma([a, b]; E)$, and $t \in (a, b]$,
$(I_{a^+}^\gamma (D_{a^+}^\gamma g))(t) = (I_{a^+}^\mu (D_{a^+}^{\mu, \nu} g))(t)$. -/
theorem riemannLiouvilleIntegral_hilferDeriv_eq {μ ν a b t : ℝ} {g : ℝ → E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hg : MemWeightedRiemannLiouvilleSpace μ ν a b g) (ht : t ∈ Ioc a b) :
    riemannLiouvilleIntegral (hilferOrderParam μ ν) a
        (riemannLiouvilleDerivGeneral (hilferOrderParam μ ν) a g) t =
      riemannLiouvilleIntegral μ a (hilferDeriv μ ν a g) t := by
  rw [memWeightedRiemannLiouvilleSpace_iff_eq] at hg
  rcases hν₀.eq_or_lt with rfl | hν_pos
  · have hγ0 : hilferOrderParam μ 0 = μ := by rw [hilferOrderParam_def]; ring
    rw [hγ0]
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    rw [hilferDeriv_endpoint_zero hμ₁,
      riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hμ₀.le hμ₁]
  · have hcongr : riemannLiouvilleIntegral μ a (hilferDeriv μ ν a g) t =
        riemannLiouvilleIntegral μ a
          (riemannLiouvilleIntegral (ν * (1 - μ)) a
            (riemannLiouvilleDerivGeneral (hilferOrderParam μ ν) a g)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦
        hilferDeriv_composite_form hμ₁ hν_pos hν₁ hg.1 ⟨hs.1, hs.2.le.trans ht.2⟩
    rw [hcongr,
      riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn
        hμ₀ (mul_pos hν_pos (sub_pos.mpr hμ₁))
        (one_sub_hilferParam_lt_one hμ₀ hμ₁.le hν_pos.le) hg.2 (Ioc_subset_Icc_self ht),
      (show μ + ν * (1 - μ) = hilferOrderParam μ ν by rw [hilferOrderParam_def])]

/-- Derivative-integral commutation identity: for $0 < \mu < 1$, $0 < \nu < 1$,
$\gamma = \mu + \nu(1 - \mu)$, $g \in C_{1 - \gamma}([a, b]; E)$, and $t \in (a, b)$,
$(D_{a^+}^\gamma (I_{a^+}^\mu g))(t) = (D_{a^+}^{\nu(1 - \mu)} g)(t)$. -/
theorem riemannLiouvilleDeriv_riemannLiouvilleIntegral_eq {μ ν a b t : ℝ} {g : ℝ → E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hg : MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b g) (ht : t ∈ Ioo a b) :
    riemannLiouvilleDeriv (hilferOrderParam μ ν) a (riemannLiouvilleIntegral μ a g) t =
      riemannLiouvilleDeriv (ν * (1 - μ)) a g t := by
  have h1γ_pos : 0 < 1 - hilferOrderParam μ ν := sub_pos.mpr (hilferOrderParam_lt_one hμ₁ hν₁)
  have h1γ_lt : 1 - hilferOrderParam μ ν < 1 := one_sub_hilferParam_lt_one hμ₀ hμ₁.le hν₀.le
  rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a
        (riemannLiouvilleIntegral μ a g) =ᶠ[𝓝 t]
      riemannLiouvilleIntegral (1 - ν * (1 - μ)) a g := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn h1γ_pos hμ₀ h1γ_lt hg
      (Ioo_subset_Icc_self hs), one_sub_hilferOrderParam_add_order]
  rw [hev.deriv_eq]

/-- Fractional Fundamental Theorem of Calculus for the Riemann–Liouville derivative of order
$\gamma = \mu + \nu(1 - \mu)$: for $0 < \mu < 1$, $0 \le \nu < 1$,
$g \in C_{1 - \gamma}^\gamma([a, b]; E)$ with $I_{a^+}^{1 - \gamma} g$ differentiable on $(a, b)$
and right-hand limit $y_a$ at $a^+$, and $t \in (a, b]$, $(I_{a^+}^\gamma (D_{a^+}^\gamma g))(t)
= g(t) - \frac{(t - a)^{\gamma - 1}}{\Gamma(\gamma)} \bullet y_a$. -/
theorem riemannLiouville_fractional_ftc {μ ν a b t : ℝ} {g : ℝ → E} {y_a : E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hg : MemWeightedRiemannLiouvilleSpace μ ν a b g)
    (hdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ
      (riemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a g) s)
    (hlim : Tendsto (riemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a g) (𝓝[>] a) (𝓝 y_a))
    (ht : t ∈ Ioc a b) :
    riemannLiouvilleIntegral (hilferOrderParam μ ν) a
        (riemannLiouvilleDeriv (hilferOrderParam μ ν) a g) t =
      g t - ((t - a) ^ (hilferOrderParam μ ν - 1) /
        Real.Gamma (hilferOrderParam μ ν)) • y_a := by
  set γ : ℝ := hilferOrderParam μ ν
  have hγ₀ : 0 < γ := hilferOrderParam_pos hμ₀ hμ₁.le hν₀
  have hγ₁ : γ < 1 := hilferOrderParam_lt_one hμ₁ hν₁
  have h1γ_lt : 1 - γ < 1 := one_sub_hilferParam_lt_one hμ₀ hμ₁.le hν₀
  rw [memWeightedRiemannLiouvilleSpace_iff_eq] at hg
  have hderiv : MemWeightedContinuousOn (1 - γ) a b (riemannLiouvilleDeriv γ a g) :=
    hg.2.congr fun s _ ↦ by
      rw [riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hγ₀.le hγ₁]
  exact riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_tendsto hγ₀ hγ₁ h1γ_lt hg.1
    hdiff hderiv hlim ht

/-- Fractional Fundamental Theorem of Calculus for the Hilfer fractional derivative
$D_{a^+}^{\mu, \nu}$: for $0 < \mu < 1$, $0 \le \nu < 1$, $\gamma = \mu + \nu(1 - \mu)$,
$g \in C_{1 - \gamma}^\gamma([a, b]; E)$ with $I_{a^+}^{1 - \gamma} g$ differentiable on $(a, b)$
and right-hand limit $y_a$ at $a^+$, and $t \in (a, b]$, $(I_{a^+}^\mu (D_{a^+}^{\mu, \nu} g))(t)
= g(t) - \frac{(t - a)^{\gamma - 1}}{\Gamma(\gamma)} \bullet y_a$. -/
theorem hilfer_fractional_ftc {μ ν a b t : ℝ} {g : ℝ → E} {y_a : E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hg : MemWeightedRiemannLiouvilleSpace μ ν a b g)
    (hdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ
      (riemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a g) s)
    (hlim : Tendsto (riemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a g) (𝓝[>] a) (𝓝 y_a))
    (ht : t ∈ Ioc a b) :
    riemannLiouvilleIntegral μ a (hilferDeriv μ ν a g) t =
      g t - ((t - a) ^ (hilferOrderParam μ ν - 1) /
        Real.Gamma (hilferOrderParam μ ν)) • y_a := by
  set γ : ℝ := hilferOrderParam μ ν
  have hγ₀ : 0 < γ := hilferOrderParam_pos hμ₀ hμ₁.le hν₀
  have hγ₁ : γ < 1 := hilferOrderParam_lt_one hμ₁ hν₁
  rw [← riemannLiouvilleIntegral_hilferDeriv_eq hμ₀ hμ₁ hν₀ hν₁.le hg ht]
  have hcongr : riemannLiouvilleIntegral γ a (riemannLiouvilleDerivGeneral γ a g) t =
      riemannLiouvilleIntegral γ a (riemannLiouvilleDeriv γ a g) t :=
    riemannLiouvilleIntegral_congr fun s _ ↦
      riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hγ₀.le hγ₁ a g s
  rw [hcongr]
  exact riemannLiouville_fractional_ftc hμ₀ hμ₁ hν₀ hν₁ hg hdiff hlim ht

end Complete

end FractionalCalculus

/-! ### Kuratowski Measure of Noncompactness and Szufla's Integral Inequality -/

section KuratowskiProperties

private lemma kuratowskiMeasure_convexHull {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : Bornology.IsBounded s) :
    kuratowskiMeasure (convexHull ℝ s) = kuratowskiMeasure s := by
  have hs_conv : Bornology.IsBounded (convexHull ℝ s) := isBounded_convexHull.mpr hs
  refine le_antisymm ?_ (kuratowskiMeasure_mono (subset_convexHull ℝ s) hs_conv)
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  classical
  rcases exists_isFiniteDiamCover_lt hs (half_pos hε) with ⟨d, ⟨hd0, t, hcov, ht⟩, hlt⟩
  let t' : Finset (Set E) := t.filter fun u ↦ (u ∩ s).Nonempty
  have ht'_ne : t'.Nonempty := by
    rcases hs_ne with ⟨x, hxs⟩
    rcases Set.mem_iUnion₂.mp (hcov hxs) with ⟨u, hut, hxu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨hut, ⟨x, hxu, hxs⟩⟩⟩
  let v : t' → Set E := fun u ↦ convexHull ℝ (u.1 ∩ s)
  have hv_ne : ∀ u : t', (v u).Nonempty := fun u ↦ ((Finset.mem_filter.mp u.2).2).convexHull
  have hv_conv : ∀ u : t', Convex ℝ (v u) := fun _ ↦ convex_convexHull ℝ _
  have hv_bdd : ∀ u : t', Bornology.IsBounded (v u) := fun u ↦
    isBounded_convexHull.mpr ((ht u.1 (Finset.mem_filter.mp u.2).1).1.subset Set.inter_subset_left)
  have hv_diam : ∀ u : t', Metric.diam (v u) ≤ d := fun u ↦ by
    rw [convexHull_diam]
    exact (Metric.diam_mono Set.inter_subset_left (ht u.1 (Finset.mem_filter.mp u.2).1).1).trans
      (ht u.1 (Finset.mem_filter.mp u.2).1).2
  let W : Set E := {y | ∃ (w : t' → ℝ) (x : t' → E),
    (∀ u, 0 ≤ w u) ∧ (∑ u, w u = 1) ∧ (∀ u, x u ∈ v u) ∧ y = ∑ u, w u • x u}
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨w₁, x₁, hw₁0, hw₁1, hx₁, rfl⟩ _ ⟨w₂, x₂, hw₂0, hw₂1, hx₂, rfl⟩ a b ha hb hab
    let w : t' → ℝ := fun u ↦ a * w₁ u + b * w₂ u
    let x : t' → E := fun u ↦ if hw : w u = 0 then (hv_ne u).some
      else ((a * w₁ u) / w u) • x₁ u + ((b * w₂ u) / w u) • x₂ u
    refine ⟨w, x, fun u ↦ add_nonneg (mul_nonneg ha (hw₁0 u)) (mul_nonneg hb (hw₂0 u)), ?_, ?_, ?_⟩
    · simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
    · intro u
      dsimp only [x]
      split_ifs with hw
      · exact (hv_ne u).some_mem
      · have hwp : 0 < w u := lt_of_le_of_ne
          (add_nonneg (mul_nonneg ha (hw₁0 u)) (mul_nonneg hb (hw₂0 u))) (Ne.symm hw)
        refine (hv_conv u) (hx₁ u) (hx₂ u)
          (div_nonneg (mul_nonneg ha (hw₁0 u)) hwp.le)
          (div_nonneg (mul_nonneg hb (hw₂0 u)) hwp.le) ?_
        rw [← add_div, div_self hw]
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [x]
      split_ifs with hw
      · have h1 : a * w₁ u = 0 := by nlinarith [mul_nonneg ha (hw₁0 u), mul_nonneg hb (hw₂0 u)]
        have h2 : b * w₂ u = 0 := by nlinarith [mul_nonneg ha (hw₁0 u), mul_nonneg hb (hw₂0 u)]
        rw [hw, zero_smul, ← mul_smul, h1, zero_smul, ← mul_smul, h2, zero_smul, add_zero]
      · rw [smul_add]
        congr 1
        · conv_rhs => rw [smul_smul, mul_div_cancel₀ _ hw]
          exact (mul_smul _ _ _).symm
        · rw [← mul_smul]; conv_rhs => rw [smul_smul, mul_div_cancel₀ _ hw]
  have hs_W : s ⊆ W := by
    intro z hzs
    rcases Set.mem_iUnion₂.mp (hcov hzs) with ⟨u₀, hu₀, hzu₀⟩
    let u₀' : t' := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, ⟨z, hzu₀, hzs⟩⟩⟩
    refine ⟨Pi.single u₀' 1, fun u ↦ if u = u₀' then z else (hv_ne u).some,
      fun u ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp, fun u ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · subst h; exact subset_convexHull ℝ _ ⟨hzu₀, hzs⟩
      · exact (hv_ne u).some_mem
    · simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  have hconv_W : convexHull ℝ s ⊆ W := convexHull_min hs_W hW_conv
  have hU_bdd : Bornology.IsBounded (⋃ u : t', v u) :=
    Bornology.isBounded_iUnion.mpr hv_bdd
  rcases isBounded_iff_forall_norm_le.mp hU_bdd with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hv_norm : ∀ (u : t') (y : E), y ∈ v u → ‖y‖ ≤ M := fun u y hy ↦
    ((hM₀ y (Set.mem_iUnion.mpr ⟨u, hy⟩)).trans (le_max_left M₀ 0)).trans (by linarith)
  let Δ : Set (t' → ℝ) := {w | (∀ u, 0 ≤ w u) ∧ ∑ u, w u = 1}
  have hsum_cont : Continuous fun w : t' → ℝ ↦ ∑ u, w u :=
    Finset.univ.induction_on continuous_const fun a s ha ih ↦ by
      simp only [Finset.sum_insert ha]
      exact (continuous_apply a).add ih
  have hΔ_closed : IsClosed Δ := by
    dsimp only [Δ]
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact IsClosed.inter
      (isClosed_iInter fun u ↦
        isClosed_le (continuous_const : Continuous fun _ : t' → ℝ ↦ (0 : ℝ)) (continuous_apply u))
      (isClosed_eq hsum_cont (continuous_const : Continuous fun _ : t' → ℝ ↦ (1 : ℝ)))
  have hΔ_bdd : Bornology.IsBounded Δ := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨1, fun w hw ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun u ↦ ?_⟩
    rw [Real.norm_of_nonneg (hw.1 u)]
    exact (Finset.single_le_sum (fun u' _ ↦ hw.1 u') (Finset.mem_univ u)).trans_eq hw.2
  have hΔ_comp : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
  let δ : ℝ := (ε / 2) / (4 * M * ((Fintype.card t' : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  rcases hΔ_comp.elim_finite_subcover_image
    (c := fun w₀ : t' → ℝ ↦ Metric.ball w₀ δ) (fun _ _ ↦ Metric.isOpen_ball)
    (fun w hw ↦ Set.mem_iUnion₂.mpr ⟨w, hw, Metric.mem_ball_self hδ⟩) with
    ⟨T, hT_sub, hT_fin, hT_cov⟩
  let Tf : Finset (t' → ℝ) := hT_fin.toFinset
  let B : (t' → ℝ) → Set E := fun w₀ ↦ {y | ∃ (w : t' → ℝ) (x : t' → E),
    w ∈ Δ ∩ Metric.ball w₀ δ ∧ (∀ u, x u ∈ v u) ∧ y = ∑ u, w u • x u}
  have hW_cov : W ⊆ ⋃ w₀ ∈ Tf, B w₀ := by
    rintro _ ⟨w, x, hw0, hw1, hx, rfl⟩
    rcases Set.mem_iUnion₂.mp (hT_cov ⟨hw0, hw1⟩) with ⟨w₀, hw₀T, hww₀⟩
    exact Set.mem_iUnion₂.mpr ⟨w₀, hT_fin.mem_toFinset.mpr hw₀T,
      ⟨w, x, ⟨⟨hw0, hw1⟩, hww₀⟩, hx, rfl⟩⟩
  have hB_prop : ∀ w₀ ∈ Tf, Bornology.IsBounded (B w₀) ∧ Metric.diam (B w₀) ≤ d + ε / 2 := by
    intro w₀ hw₀
    have hw₀Δ : w₀ ∈ Δ := hT_sub (hT_fin.mem_toFinset.mp hw₀)
    have hB_bdd : Bornology.IsBounded (B w₀) := by
      refine isBounded_iff_forall_norm_le.mpr
        ⟨(Fintype.card t' : ℝ) * M, ?_⟩
      rintro _ ⟨w, x, hw, hx, rfl⟩
      calc ‖∑ u : t', w u • x u‖ ≤ ∑ u : t', ‖w u • x u‖ := norm_sum_le _ _
        _ ≤ ∑ _ : t', M := Finset.sum_le_sum fun u _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hw.1.1 u)]
            have hwu1 : w u ≤ 1 :=
              (Finset.single_le_sum (fun u' _ ↦ hw.1.1 u') (Finset.mem_univ u)).trans_eq hw.1.2
            calc w u * ‖x u‖ ≤ 1 * M :=
                  mul_le_mul hwu1 (hv_norm u (x u) (hx u)) (norm_nonneg _) zero_le_one
              _ = M := one_mul M
        _ = (Fintype.card t' : ℝ) * M := by simp
    refine ⟨hB_bdd, Metric.diam_le_of_forall_dist_le (by linarith) ?_⟩
    rintro _ ⟨w₁, x₁, hw₁, hx₁, rfl⟩ _ ⟨w₂, x₂, hw₂, hx₂, rfl⟩
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    have hterm : ∀ u : t', ‖w₁ u • x₁ u - w₂ u • x₂ u‖ ≤
        δ * M + w₀ u * d + δ * M := fun u ↦ by
      have hid : w₁ u • x₁ u - w₂ u • x₂ u =
          (w₁ u - w₀ u) • x₁ u + w₀ u • (x₁ u - x₂ u) + (w₀ u - w₂ u) • x₂ u := by module
      have hd1 : |w₁ u - w₀ u| ≤ δ := (Real.dist_eq (w₁ u) (w₀ u) ▸
        (dist_le_pi_dist w₁ w₀ u).trans_lt (Metric.mem_ball.mp hw₁.2)).le
      have hd2 : |w₀ u - w₂ u| ≤ δ := by
        rw [abs_sub_comm]
        exact (Real.dist_eq (w₂ u) (w₀ u) ▸
          (dist_le_pi_dist w₂ w₀ u).trans_lt (Metric.mem_ball.mp hw₂.2)).le
      rw [hid]
      calc ‖(w₁ u - w₀ u) • x₁ u + w₀ u • (x₁ u - x₂ u) + (w₀ u - w₂ u) • x₂ u‖
          ≤ ‖(w₁ u - w₀ u) • x₁ u + w₀ u • (x₁ u - x₂ u)‖ + ‖(w₀ u - w₂ u) • x₂ u‖ :=
            norm_add_le _ _
        _ ≤ ‖(w₁ u - w₀ u) • x₁ u‖ + ‖w₀ u • (x₁ u - x₂ u)‖ + ‖(w₀ u - w₂ u) • x₂ u‖ := by
            gcongr; exact norm_add_le _ _
        _ = |w₁ u - w₀ u| * ‖x₁ u‖ + w₀ u * dist (x₁ u) (x₂ u) + |w₀ u - w₂ u| * ‖x₂ u‖ := by
            rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (hw₀Δ.1 u),
              dist_eq_norm, norm_smul, Real.norm_eq_abs]
        _ ≤ δ * M + w₀ u * d + δ * M := by
            gcongr
            · exact hv_norm u (x₁ u) (hx₁ u)
            · exact hw₀Δ.1 u
            · exact (Metric.dist_le_diam_of_mem (hv_bdd u) (hx₁ u) (hx₂ u)).trans (hv_diam u)
            · exact hv_norm u (x₂ u) (hx₂ u)
    have hw₀_sum : (∑ u : t', w₀ u) = 1 := hw₀Δ.2
    calc ‖∑ u : t', (w₁ u • x₁ u - w₂ u • x₂ u)‖
        ≤ ∑ u : t', ‖w₁ u • x₁ u - w₂ u • x₂ u‖ := norm_sum_le _ _
      _ ≤ ∑ u : t', (δ * M + w₀ u * d + δ * M) := Finset.sum_le_sum fun u _ ↦ hterm u
      _ = (∑ _ : t', δ * M) + (∑ u : t', w₀ u) * d + (∑ _ : t', δ * M) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = 2 * (Fintype.card t' : ℝ) * δ * M + d := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hw₀_sum]; ring
      _ ≤ ε / 2 + d := by
          have h4 : 4 * M * ((Fintype.card t' : ℝ) + 1) * δ = ε / 2 := by
            dsimp only [δ]; field_simp
          nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card t')]
      _ = d + ε / 2 := add_comm _ _
  have hle_cover : kuratowskiMeasure (convexHull ℝ s) ≤ d + ε / 2 :=
    kuratowskiMeasure_le_of_isFiniteDiamCover
      ⟨by linarith, Tf.image B,
        hconv_W.trans (hW_cov.trans fun y hy ↦ by
          rcases Set.mem_iUnion₂.mp hy with ⟨w₀, hw₀, hyw⟩
          exact Set.mem_iUnion₂.mpr ⟨B w₀, Finset.mem_image_of_mem B hw₀, hyw⟩),
        fun u hu ↦ by
          rcases Finset.mem_image.mp hu with ⟨w₀, hw₀, rfl⟩
          exact hB_prop w₀ hw₀⟩
  linarith

/-- Summary of the fundamental properties of the Kuratowski measure of noncompactness $\alpha$
on a real Banach space $E$:
(1) $\alpha(S) = 0 \iff \overline{S}$ is compact;
(2) $\alpha(S) = \alpha(\overline{S}) = \alpha(\mathrm{co}\, S)$;
(3) $S_1 \subseteq S_2 \implies \alpha(S_1) \le \alpha(S_2)$;
(4) $\alpha(S_1 + S_2) \le \alpha(S_1) + \alpha(S_2)$;
(5) $\alpha(\kappa S) = |\kappa|\,\alpha(\overline{S})$. -/
theorem kuratowski_properties {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S S₁ S₂ : Set E}
    (hS : Bornology.IsBounded S) (hS₁ : Bornology.IsBounded S₁) (hS₂ : Bornology.IsBounded S₂)
    (κ : ℝ) :
    (kuratowskiMeasure S = 0 ↔ IsCompact (closure S)) ∧
      (kuratowskiMeasure S = kuratowskiMeasure (closure S) ∧
        kuratowskiMeasure S = kuratowskiMeasure (convexHull ℝ S)) ∧
      (S₁ ⊆ S₂ → kuratowskiMeasure S₁ ≤ kuratowskiMeasure S₂) ∧
      kuratowskiMeasure (S₁ + S₂) ≤ kuratowskiMeasure S₁ + kuratowskiMeasure S₂ ∧
      kuratowskiMeasure (κ • S) = |κ| * kuratowskiMeasure (closure S) :=
  ⟨kuratowskiMeasure_eq_zero_iff_isCompact_closure hS,
    ⟨(kuratowskiMeasure_closure hS).symm, (kuratowskiMeasure_convexHull hS).symm⟩,
    fun hsub ↦ kuratowskiMeasure_mono hsub hS₂,
    kuratowskiMeasure_add_le hS₁ hS₂,
    by rw [kuratowskiMeasure_smul κ hS, kuratowskiMeasure_closure hS]⟩

private lemma isBounded_finset_sum_set {E : Type*} [SeminormedAddCommGroup E]
    (n : ℕ) (A : ℕ → Set E)
    (hA : ∀ j ∈ Finset.range n, Bornology.IsBounded (A j)) :
    Bornology.IsBounded (∑ j ∈ Finset.range n, A j) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, show (0 : Set E) = {0} from rfl]
    exact Bornology.isBounded_singleton
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hA j (Finset.mem_range.mpr (Nat.lt_succ_of_lt
      (Finset.mem_range.mp hj)))).add
      (hA k (Finset.mem_range.mpr (Nat.lt_succ_self k)))

private lemma kuratowskiMeasure_finset_sum_le {E : Type*} [SeminormedAddCommGroup E]
    (n : ℕ) (A : ℕ → Set E)
    (hA : ∀ j ∈ Finset.range n, Bornology.IsBounded (A j)) :
    kuratowskiMeasure (∑ j ∈ Finset.range n, A j) ≤
      ∑ j ∈ Finset.range n, kuratowskiMeasure (A j) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_zero,
      show (0 : Set E) = {0} from rfl, kuratowskiMeasure_singleton]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum_bdd := isBounded_finset_sum_set k A fun j hj ↦
      hA j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hak : Bornology.IsBounded (A k) := hA k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    refine (kuratowskiMeasure_add_le hsum_bdd hak).trans ?_
    gcongr
    exact ih fun j hj ↦ hA j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))

private lemma integral_smul_mem_smul_insert_closure_convexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v : ℝ} (huv : u ≤ v) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc u v))
    {g : ℝ → E} (hg_int : IntervalIntegrable g volume u v)
    {S : Set E} (hgS : ∀ s ∈ Icc u v, g s ∈ S) :
    (∫ s in u..v, φ s • g s) ∈
      (∫ s in u..v, |φ s|) • insert (0 : E) (closure (convexHull ℝ (S ∪ (-S)))) := by
  let c : ℝ := ∫ s in u..v, |φ s|
  have hc_nn : 0 ≤ c := intervalIntegral.integral_nonneg huv fun _ _ ↦ abs_nonneg _
  let K : Set E := closure (convexHull ℝ (S ∪ (-S)))
  have hφ_int : IntegrableOn (fun s ↦ |φ s|) (Ioc u v) :=
    hφ.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rcases hc_nn.eq_or_lt with hc0 | hc_pos
  · have hae_abs : ∀ᵐ s ∂volume.restrict (Ioc u v), |φ s| = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hφ_int).mp (by rw [← intervalIntegral.integral_of_le huv]; exact hc0.symm)
    have hae_zero : ∀ᵐ s ∂volume.restrict (Ioc u v), φ s • g s = 0 := by
      filter_upwards [hae_abs] with s hs
      rw [abs_eq_zero.mp hs, zero_smul]
    have hint0 : (∫ s in u..v, φ s • g s) = 0 := by
      rw [intervalIntegral.integral_of_le huv, integral_congr_ae hae_zero, integral_zero]
    change (∫ s in u..v, φ s • g s) ∈ c • insert (0 : E) K
    rw [hint0, ← hc0]
    exact ⟨0, Set.mem_insert 0 K, zero_smul _ _⟩
  · let h : ℝ → E := fun s ↦ if 0 ≤ φ s then g s else -g s
    have hφh : ∀ s, |φ s| • h s = φ s • g s := by
      intro s; dsimp only [h]; split_ifs with hs
      · rw [abs_of_nonneg hs]
      · push Not at hs; rw [abs_of_neg hs, neg_smul, smul_neg, neg_neg]
    have hhK : ∀ s ∈ Icc u v, h s ∈ K := by
      intro s hs; dsimp only [h, K]
      refine subset_closure (subset_convexHull ℝ _ ?_)
      split_ifs
      · exact Set.mem_union_left _ (hgS s hs)
      · exact Set.mem_union_right _ (Set.neg_mem_neg.mpr (hgS s hs))
    let w : ℝ → NNReal := fun s ↦ ⟨|φ s|, abs_nonneg _⟩
    let μ₀ : Measure ℝ := volume.restrict (Ioc u v)
    have hw_aemeas : AEMeasurable w μ₀ :=
      AEMeasurable.subtype_mk (s := Set.Ici (0 : ℝ))
        (continuous_abs.measurable.comp_aemeasurable
          ((hφ.aemeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
    let μ : Measure ℝ := μ₀.withDensity fun s ↦ (w s : ℝ≥0∞)
    have hμ_univ : μ Set.univ = ENNReal.ofReal c := by
      dsimp only [μ]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have h_eq : (∫⁻ s in Ioc u v, (w s : ℝ≥0∞)) = ∫⁻ s in Ioc u v, ENNReal.ofReal |φ s| := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        simp only [w, ENNReal.ofReal]
        congr 1
        exact (Real.toNNReal_of_nonneg (abs_nonneg _)).symm
      rw [h_eq,
        ← ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall fun _ ↦ abs_nonneg _),
        ← intervalIntegral.integral_of_le huv]
    have hfin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
    have hnz : NeZero μ := ⟨fun h0 ↦ by
      have h1 : μ Set.univ = 0 := by rw [h0]; simp
      rw [hμ_univ, ENNReal.ofReal_eq_zero] at h1
      linarith⟩
    have hφg_int : IntegrableOn (fun s ↦ φ s • g s) (Ioc u v) := by
      have hi := hg_int.continuousOn_smul (by rwa [uIcc_of_le huv])
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv] at hi
      exact hi
    have hh_int : Integrable h μ := by
      dsimp only [μ]
      rw [integrable_withDensity_iff_integrable_smul₀ hw_aemeas]
      exact hφg_int.congr_fun (fun s _ ↦ (hφh s).symm) measurableSet_Ioc
    have hae_K : ∀ᵐ s ∂μ, h s ∈ K :=
      withDensity_absolutelyContinuous _ _
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hhK s (Ioc_subset_Icc_self hs))
    have : IsFiniteMeasure μ := hfin
    have : NeZero μ := hnz
    have havg : (⨍ s, h s ∂μ) ∈ K :=
      Convex.average_mem (convex_convexHull ℝ _).closure isClosed_closure hae_K hh_int
    have havg_eq : (⨍ s, h s ∂μ) = c⁻¹ • ∫ s in u..v, φ s • g s := by
      rw [average_eq, Measure.real_def, hμ_univ, ENNReal.toReal_ofReal hc_pos.le]
      dsimp only [μ]
      rw [integral_withDensity_eq_integral_smul₀ hw_aemeas h,
        intervalIntegral.integral_of_le huv]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hφh s
    have hmem : c • (⨍ s, h s ∂μ) ∈ c • insert (0 : E) K :=
      Set.smul_mem_smul_set (Set.mem_insert_of_mem 0 havg)
    change (∫ s in u..v, φ s • g s) ∈ c • insert (0 : E) K
    rwa [havg_eq, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul] at hmem

/-- **Szufla's integral inequality for the Kuratowski measure of noncompactness**: on a real
Banach space $E$, for $a < b$, continuous kernel $s \mapsto F(t, s)$ on $[a, b]$, Carathéodory
integrand $f : \mathbb{R} \to E \to E$, nonnegative integrable bound $\rho \in L^1(a, b)$,
and bounded family $V$ of trajectories on $[a, b]$ with $s \mapsto \alpha(V(s))$ continuous on
$[a, b]$ and satisfying the local measure-of-noncompactness bound at every $s \in [a, b]$,
$\alpha\big(\{\int_a^b F(t, s) f(s, z(s))\,\mathrm{d}s : z \in V\}\big) \le
\int_a^b |F(t, s)|\,\rho(s)\,\alpha(V(s))\,\mathrm{d}s$. -/
theorem szufla_kuratowski_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b t : ℝ} (hab : a < b)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (F t) (Icc a b))
    {f : ℝ → E → E} {ρ : ℝ → ℝ} {V : Set (ℝ → E)}
    (hf_int : ∀ z ∈ V, IntervalIntegrable (fun s ↦ f s (z s)) volume a b)
    (hf_bdd : Bornology.IsBounded {f s (z s) | (s ∈ Icc a b) (z ∈ V)})
    (hρ_nonneg : ∀ s ∈ Icc a b, 0 ≤ ρ s)
    (hρ_int : IntervalIntegrable ρ volume a b)
    (hV_bdd : Bornology.IsBounded {z s | (s ∈ Icc a b) (z ∈ V)})
    (hα_cont : ContinuousOn
      (fun s ↦ kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' V)) (Icc a b))
    (hα_loc : ∀ s ∈ Icc a b, ∀ ε > 0, ∃ r > 0,
      kuratowskiMeasure
        {f u (z u) | (u ∈ Icc a b ∩ Metric.closedBall s r) (z ∈ V)} ≤
        ρ s * kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' V) + ε) :
    kuratowskiMeasure ((fun z ↦ ∫ s in a..b, F t s • f s (z s)) '' V) ≤
      ∫ s in a..b, |F t s| * ρ s *
        kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' V) := by
  let αV : ℝ → ℝ := fun s ↦ kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' V)
  have hαV_nn : ∀ s ∈ Icc a b, 0 ≤ αV s := fun s hs ↦
    kuratowskiMeasure_nonneg (hV_bdd.subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨s, hs, z, hz, rfl⟩))
  rcases V.eq_empty_or_nonempty with rfl | hV_ne
  · simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M_F₀, hM_F₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.abs
  let M_F : ℝ := max M_F₀ 0 + 1
  have hM_F_pos : 0 < M_F := by positivity
  have hF_le : ∀ s ∈ Icc a b, |F t s| ≤ M_F := fun s hs ↦
    ((le_abs_self (|F t s|)).trans (hM_F₀ s hs)).trans
      ((le_max_left M_F₀ 0).trans (by dsimp [M_F]; linarith))
  obtain ⟨M_α₀, hM_α₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
  let M_α : ℝ := max M_α₀ 0 + 1
  have hM_α_pos : 0 < M_α := by positivity
  have hα_le : ∀ s ∈ Icc a b, αV s ≤ M_α := fun s hs ↦
    ((le_abs_self (αV s)).trans (hM_α₀ s hs)).trans ((le_max_left M_α₀ 0).trans (by linarith))
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let I_ρ : ℝ := ∫ s in a..b, ρ s
  have hI_ρ : 0 ≤ I_ρ := intervalIntegral.integral_nonneg hab.le hρ_nonneg
  let ε₁ : ℝ := ε / (3 * (M_F * M_α + 1))
  let η : ℝ := ε / (3 * (M_F * L + 1))
  let δ_α : ℝ := ε / (3 * (M_F * (I_ρ + ε₁) + 1))
  have hε₁ : 0 < ε₁ := by positivity
  have hη : 0 < η := by positivity
  have hδ_α : 0 < δ_α := by positivity
  have hρ_int_Ioc : Integrable ρ (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hρ_int
  obtain ⟨g, hρg, hg_lsc, hg_int, hg_lt_top, hg_sum⟩ :=
    exists_lt_lowerSemicontinuous_integral_lt ρ hρ_int_Ioc hε₁
  have hg_nn : ∀ s ∈ Icc a b, 0 ≤ EReal.toReal (g s) := fun s hs ↦
    EReal.toReal_nonneg ((EReal.coe_nonneg.mpr (hρ_nonneg s hs)).trans (hρg s).le)
  have hrad : ∀ s₀ ∈ Icc a b, ∃ r > 0, ∃ C₀ : ℝ,
      ρ s₀ ≤ C₀ ∧
      (∀ s ∈ Metric.closedBall s₀ r, (C₀ : EReal) < g s) ∧
      kuratowskiMeasure {f u (z u) | (u ∈ Icc a b ∩ Metric.closedBall s₀ r) (z ∈ V)} ≤
        ρ s₀ * αV s₀ + η / 2 ∧
      (∀ s ∈ Icc a b, dist s s₀ ≤ r → dist (αV s) (αV s₀) < δ_α) := by
    intro s₀ hs₀
    have ⟨C₀, hρC, hCg⟩ : ∃ C₀ : ℝ, ρ s₀ ≤ C₀ ∧ (C₀ : EReal) < g s₀ := by
      have hρg0 := hρg s₀
      cases hgs : g s₀ with
      | bot => rw [hgs] at hρg0; exact False.elim (not_lt_bot hρg0)
      | coe r =>
        rw [hgs, EReal.coe_lt_coe_iff] at hρg0
        refine ⟨(ρ s₀ + r) / 2, by linarith, ?_⟩
        rw [EReal.coe_lt_coe_iff]; linarith
      | top => exact ⟨ρ s₀ + 1, by linarith, EReal.coe_lt_top _⟩
    obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
      Metric.isOpen_iff.mp (hg_lsc.isOpen_preimage C₀) s₀ hCg
    obtain ⟨r₂, hr₂, hr₂_le⟩ := hα_loc s₀ hs₀ (η / 2) (half_pos hη)
    obtain ⟨r₃, hr₃, hr₃_cont⟩ := Metric.continuousOn_iff.mp hα_cont s₀ hs₀ δ_α hδ_α
    let r : ℝ := min (min (r₁ / 2) r₂) (r₃ / 2)
    have hsub : {f u (z u) | (u ∈ Icc a b ∩ Metric.closedBall s₀ r) (z ∈ V)} ⊆
        {f u (z u) | (u ∈ Icc a b ∩ Metric.closedBall s₀ r₂) (z ∈ V)} := by
      rintro _ ⟨u, ⟨hu_cc, hu_cb⟩, z, hz, rfl⟩
      exact ⟨u, ⟨hu_cc, Metric.mem_closedBall.mpr
        ((Metric.mem_closedBall.mp hu_cb).trans ((min_le_left _ _).trans (min_le_right _ _)))⟩,
        z, hz, rfl⟩
    have hsub2 : Bornology.IsBounded
        {f u (z u) | (u ∈ Icc a b ∩ Metric.closedBall s₀ r₂) (z ∈ V)} :=
      hf_bdd.subset (by rintro _ ⟨u, hu, z, hz, rfl⟩; exact ⟨u, hu.1, z, hz, rfl⟩)
    refine ⟨r, by positivity, C₀, hρC, fun s hs ↦ hr₁_sub ?_,
      (kuratowskiMeasure_mono hsub hsub2).trans hr₂_le, fun s hs hdist ↦ ?_⟩
    · rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.mp hs).trans_lt
        (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁))
    · exact hr₃_cont s hs
        (hdist.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₃)))
  choose r hr_pos C₀ hρC₀ hCg₀ hαS₀ hαV₀ using hrad
  rcases isCompact_Icc.elim_finite_subcover_image
    (c := fun s₀ : ℝ ↦ if hs₀ : s₀ ∈ Icc a b then Metric.ball s₀ (r s₀ hs₀ / 2) else ∅)
    (fun s₀ _ ↦ by
      split_ifs
      · exact Metric.isOpen_ball
      · exact isOpen_empty)
    (fun s₀ hs₀ ↦ Set.mem_iUnion₂.mpr ⟨s₀, hs₀, by
      split_ifs with h
      · exact Metric.mem_ball_self (half_pos (hr_pos s₀ h))
      · exact False.elim (h hs₀)⟩)
    with ⟨T, hT_sub, hT_fin, hT_cov⟩
  classical
  let Tf : Finset ℝ := hT_fin.toFinset
  have hTf_ne : Tf.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hT_cov ⟨le_rfl, hab.le⟩) with ⟨s₀, hs₀T, _⟩
    exact ⟨s₀, hT_fin.mem_toFinset.mpr hs₀T⟩
  let r_min : ℝ := Tf.inf' hTf_ne fun s₀ ↦ if hs₀ : s₀ ∈ Icc a b then r s₀ hs₀ / 2 else 1
  have hr_min_pos : 0 < r_min := by
    rw [Finset.lt_inf'_iff]
    intro s₀ hs₀
    split_ifs with h
    · exact half_pos (hr_pos s₀ h)
    · exact zero_lt_one
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (L / r_min)
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN0' : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN0'
    simp at hN_gt
    linarith [div_pos hL hr_min_pos]
  let h_step : ℝ := L / (N : ℝ)
  have hh_pos : 0 < h_step := div_pos hL (Nat.cast_pos.mpr hN_pos)
  have hh_lt : h_step < r_min := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h1 := (div_lt_iff₀ hr_min_pos).mp hN_gt
    linarith [mul_comm r_min (N : ℝ)]
  let pt : ℕ → ℝ := fun j ↦ a + (j : ℝ) * h_step
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt N = b := by
    dsimp [pt, h_step, L]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring
  have hpt_mono : ∀ j, pt j ≤ pt (j + 1) := fun j ↦ by
    dsimp [pt]; push_cast; nlinarith [hh_pos.le]
  have hpt_mem : ∀ j ≤ N, pt j ∈ Icc a b := fun j hj ↦ ⟨by
    dsimp [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) j, hh_pos.le], by
    rw [← hptN]; dsimp [pt]; gcongr⟩
  let I_j : ℕ → Set ℝ := fun j ↦ Icc (pt j) (pt (j + 1))
  have hIj_sub : ∀ j ∈ Finset.range N, I_j j ⊆ Icc a b := fun j hj ↦
    Icc_subset_Icc (hpt_mem j (Finset.mem_range.mp hj).le).1
      (hpt_mem (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).2
  let S_j : ℕ → Set E := fun j ↦ {f s (z s) | (s ∈ I_j j) (z ∈ V)}
  have hSj_bdd : ∀ j ∈ Finset.range N, Bornology.IsBounded (S_j j) := fun j hj ↦
    hf_bdd.subset (by rintro _ ⟨s, hs, z, hz, rfl⟩; exact ⟨s, hIj_sub j hj hs, z, hz, rfl⟩)
  let c_j : ℕ → ℝ := fun j ↦ ∫ s in (pt j)..(pt (j + 1)), |F t s|
  have hcj_nn : ∀ j, 0 ≤ c_j j := fun j ↦
    intervalIntegral.integral_nonneg (hpt_mono j) fun _ _ ↦ abs_nonneg _
  let K_j : ℕ → Set E := fun j ↦
    c_j j • insert (0 : E) (closure (convexHull ℝ (S_j j ∪ (-S_j j))))
  have hKj_bdd : ∀ j ∈ Finset.range N, Bornology.IsBounded (K_j j) := fun j hj ↦ by
    apply isBounded_smul_set
    rw [Set.insert_eq]
    exact Bornology.isBounded_singleton.union (Metric.isBounded_closure_iff.mpr
      (isBounded_convexHull.mpr ((hSj_bdd j hj).union (hSj_bdd j hj).neg)))
  have hKj_α : ∀ j ∈ Finset.range N,
      kuratowskiMeasure (K_j j) ≤ c_j j * kuratowskiMeasure (S_j j) := by
    intro j hj
    dsimp [K_j]
    rw [kuratowskiMeasure_smul, abs_of_nonneg (hcj_nn j), Set.insert_eq]
    · have hU_bdd : Bornology.IsBounded (S_j j ∪ (-S_j j)) :=
        (hSj_bdd j hj).union (hSj_bdd j hj).neg
      have hcl_bdd : Bornology.IsBounded (closure (convexHull ℝ (S_j j ∪ (-S_j j)))) :=
        Metric.isBounded_closure_iff.mpr (isBounded_convexHull.mpr hU_bdd)
      have hset_neg : (-1 : ℝ) • S_j j = -S_j j := by
        ext x; simp
      have hneg : kuratowskiMeasure (-S_j j) = kuratowskiMeasure (S_j j) := by
        rw [← hset_neg, kuratowskiMeasure_smul (-1 : ℝ) (hSj_bdd j hj)]
        simp only [abs_neg, abs_one, one_mul]
      rw [kuratowskiMeasure_union Bornology.isBounded_singleton hcl_bdd,
        kuratowskiMeasure_singleton, kuratowskiMeasure_closure (isBounded_convexHull.mpr hU_bdd),
        kuratowskiMeasure_convexHull hU_bdd,
        kuratowskiMeasure_union (hSj_bdd j hj) (hSj_bdd j hj).neg, hneg, max_self,
        max_eq_right (kuratowskiMeasure_nonneg (hSj_bdd j hj))]
    · rw [Set.insert_eq]
      exact Bornology.isBounded_singleton.union (Metric.isBounded_closure_iff.mpr
        (isBounded_convexHull.mpr ((hSj_bdd j hj).union (hSj_bdd j hj).neg)))
  have himg_sub : ((fun z ↦ ∫ s in a..b, F t s • f s (z s)) '' V) ⊆
      ∑ j ∈ Finset.range N, K_j j := by
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    have hsplit : (∫ s in a..b, F t s • f s (z s)) =
        ∑ j ∈ Finset.range N, ∫ s in (pt j)..(pt (j + 1)), F t s • f s (z s) := by
      rw [← hpt0, ← hptN]
      refine (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_).symm
      have hsub_uIcc : uIcc (pt j) (pt (j + 1)) ⊆ uIcc a b :=
        uIcc_subset_uIcc (by rw [uIcc_of_le hab.le]; exact hpt_mem j hj.le)
          (by rw [uIcc_of_le hab.le]; exact hpt_mem (j + 1) (Nat.succ_le_of_lt hj))
      have hF_uIcc_j : ContinuousOn (F t) (uIcc (pt j) (pt (j + 1))) := by
        rw [uIcc_of_le (hpt_mono j)]
        exact hF.mono (hIj_sub j (Finset.mem_range.mpr hj))
      exact ((hf_int z hz).mono_set hsub_uIcc).continuousOn_smul hF_uIcc_j
    rw [hsplit]
    have hterm_mem : ∀ j ∈ Finset.range N,
        (∫ s in (pt j)..(pt (j + 1)), F t s • f s (z s)) ∈ K_j j := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hsub_uIcc : uIcc (pt j) (pt (j + 1)) ⊆ uIcc a b :=
        uIcc_subset_uIcc (by rw [uIcc_of_le hab.le]; exact hpt_mem j hj_lt.le)
          (by rw [uIcc_of_le hab.le]; exact hpt_mem (j + 1) (Nat.succ_le_of_lt hj_lt))
      exact integral_smul_mem_smul_insert_closure_convexHull (hpt_mono j)
        (hF.mono (hIj_sub j hj)) ((hf_int z hz).mono_set hsub_uIcc)
        fun s hs ↦ ⟨s, hs, z, hz, rfl⟩
    suffices h : ∀ s : Finset ℕ, s ⊆ Finset.range N →
        (∑ j ∈ s, ∫ u in (pt j)..(pt (j + 1)), F t u • f u (z u)) ∈ ∑ j ∈ s, K_j j from
      h (Finset.range N) Finset.Subset.rfl
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert j₀ s ha ih =>
      intro hsub
      simp only [Finset.sum_insert ha]
      exact Set.add_mem_add
        (hterm_mem j₀ (hsub (Finset.mem_insert_self j₀ s)))
        (ih (Finset.Subset.trans (Finset.subset_insert j₀ s) hsub))
  have hsum_bdd : Bornology.IsBounded (∑ j ∈ Finset.range N, K_j j) :=
    isBounded_finset_sum_set N K_j hKj_bdd
  have hg_int_on : IntegrableOn (fun s ↦ EReal.toReal (g s)) (Ioc a b) := hg_int
  have h_riem : ∀ j ∈ Finset.range N,
      c_j j * kuratowskiMeasure (S_j j) ≤
        ∫ s in (pt j)..(pt (j + 1)), |F t s| * (EReal.toReal (g s) * (αV s + δ_α) + η / 2) := by
    intro j hj
    have hptj_mem : pt j ∈ Icc a b := hpt_mem j (Finset.mem_range.mp hj).le
    rcases Set.mem_iUnion₂.mp (hT_cov hptj_mem) with ⟨s₀, hs₀T, hptj_ball⟩
    have hs₀ : s₀ ∈ Icc a b := hT_sub hs₀T
    simp only [hs₀, ↓reduceDIte] at hptj_ball
    have hs₀Tf : s₀ ∈ Tf := hT_fin.mem_toFinset.mpr hs₀T
    have hrmin_le : r_min ≤ r s₀ hs₀ / 2 := by
      dsimp only [r_min]
      have h1 := Finset.inf'_le (f := fun s ↦ if hs : s ∈ Icc a b then r s hs / 2 else 1) hs₀Tf
      simp only [hs₀, ↓reduceDIte] at h1
      exact h1
    have hIj_cb : I_j j ⊆ Icc a b ∩ Metric.closedBall s₀ (r s₀ hs₀) := by
      intro s hs
      refine ⟨hIj_sub j hj hs, Metric.mem_closedBall.mpr ?_⟩
      rw [Real.dist_eq]
      have h1 : |s - pt j| ≤ h_step := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have : pt (j + 1) - pt j = h_step := by dsimp [pt]; push_cast; ring
        linarith [hs.2]
      have h2 : |pt j - s₀| < r s₀ hs₀ / 2 :=
        Real.dist_eq (pt j) s₀ ▸ Metric.mem_ball.mp hptj_ball
      calc |s - s₀| ≤ |s - pt j| + |pt j - s₀| := abs_sub_le s (pt j) s₀
        _ ≤ h_step + r s₀ hs₀ / 2 := add_le_add h1 h2.le
        _ ≤ r s₀ hs₀ := by linarith [hh_lt, hrmin_le, hr_pos s₀ hs₀]
    have hSj_le : kuratowskiMeasure (S_j j) ≤ C₀ s₀ hs₀ * αV s₀ + η / 2 := by
      have hsub : S_j j ⊆
          {f u (z u) | (u ∈ Icc a b ∩ Metric.closedBall s₀ (r s₀ hs₀)) (z ∈ V)} := by
        rintro _ ⟨s, hs, z, hz, rfl⟩; exact ⟨s, hIj_cb hs, z, hz, rfl⟩
      have hcb_bdd : Bornology.IsBounded
          {f u (z u) | (u ∈ Icc a b ∩ Metric.closedBall s₀ (r s₀ hs₀)) (z ∈ V)} :=
        hf_bdd.subset (by rintro _ ⟨u, hu, z, hz, rfl⟩; exact ⟨u, hu.1, z, hz, rfl⟩)
      calc kuratowskiMeasure (S_j j)
          ≤ kuratowskiMeasure
              {f u (z u) | (u ∈ Icc a b ∩ Metric.closedBall s₀ (r s₀ hs₀)) (z ∈ V)} :=
            kuratowskiMeasure_mono hsub hcb_bdd
        _ ≤ ρ s₀ * αV s₀ + η / 2 := hαS₀ s₀ hs₀
        _ ≤ C₀ s₀ hs₀ * αV s₀ + η / 2 := by
            gcongr
            · exact hαV_nn s₀ hs₀
            · exact hρC₀ s₀ hs₀
    have hmul_le : c_j j * kuratowskiMeasure (S_j j) ≤
        ∫ s in (pt j)..(pt (j + 1)), |F t s| * (C₀ s₀ hs₀ * αV s₀ + η / 2) := by
      rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_left hSj_le (hcj_nn j)
    refine hmul_le.trans ?_
    rw [intervalIntegral.integral_of_le (hpt_mono j), intervalIntegral.integral_of_le (hpt_mono j)]
    have hint_lhs : IntegrableOn (fun s ↦ |F t s| * (C₀ s₀ hs₀ * αV s₀ + η / 2))
        (Ioc (pt j) (pt (j + 1))) :=
      ((hF.abs.mono (hIj_sub j hj)).mul continuousOn_const).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hg_int_sub : IntegrableOn (fun s ↦ EReal.toReal (g s)) (Ioc (pt j) (pt (j + 1))) :=
      hg_int_on.mono_set (Ioc_subset_Ioc (hpt_mem j (Finset.mem_range.mp hj).le).1
        (hpt_mem (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).2)
    have hint_rhs : IntegrableOn (fun s ↦ |F t s| * (EReal.toReal (g s) * (αV s + δ_α) + η / 2))
        (Ioc (pt j) (pt (j + 1))) := by
      have hcont_uIcc : ContinuousOn (fun s ↦ |F t s| * (αV s + δ_α))
          (uIcc (pt j) (pt (j + 1))) := by
        rw [uIcc_of_le (hpt_mono j)]
        exact (hF.abs.mono (hIj_sub j hj)).mul
          ((hα_cont.mono (hIj_sub j hj)).add continuousOn_const)
      have hg_ii : IntervalIntegrable (fun s ↦ EReal.toReal (g s)) volume (pt j) (pt (j + 1)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hpt_mono j)).mpr hg_int_sub
      have h1 : IntegrableOn (fun s ↦ (|F t s| * (αV s + δ_α)) * EReal.toReal (g s))
          (Ioc (pt j) (pt (j + 1))) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hpt_mono j)).mp
          (hg_ii.continuousOn_mul hcont_uIcc)
      have h2 : IntegrableOn (fun s ↦ |F t s| * (η / 2)) (Ioc (pt j) (pt (j + 1))) :=
        ((hF.abs.mono (hIj_sub j hj)).mul continuousOn_const).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      exact (h1.add h2).congr_fun (fun s _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioc
    refine setIntegral_mono_on_ae hint_lhs hint_rhs measurableSet_Ioc ?_
    have hae_sub : ∀ᵐ s ∂volume, s ∈ Ioc (pt j) (pt (j + 1)) → g s < ⊤ := by
      have hsub_ioc : Ioc (pt j) (pt (j + 1)) ⊆ Ioc a b :=
        Ioc_subset_Ioc (hpt_mem j (Finset.mem_range.mp hj).le).1
          (hpt_mem (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).2
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hg_lt_top] with s hgs hs
      exact hgs (hsub_ioc hs)
    filter_upwards [hae_sub] with s hgs_top hs
    have hs_Ij : s ∈ I_j j := Ioc_subset_Icc_self hs
    have hs_cb := hIj_cb hs_Ij
    have hC_le_g : C₀ s₀ hs₀ ≤ EReal.toReal (g s) := by
      have hlt_g := hCg₀ s₀ hs₀ s hs_cb.2
      simpa using EReal.toReal_le_toReal hlt_g.le (EReal.coe_ne_bot (C₀ s₀ hs₀)) (hgs_top hs).ne
    have hα_s₀_le : αV s₀ ≤ αV s + δ_α := by
      have hd := hαV₀ s₀ hs₀ s hs_cb.1 (Metric.mem_closedBall.mp hs_cb.2)
      rw [Real.dist_eq, abs_sub_lt_iff] at hd
      linarith
    have hC_nn : 0 ≤ C₀ s₀ hs₀ := (hρ_nonneg s₀ hs₀).trans (hρC₀ s₀ hs₀)
    have hprod : C₀ s₀ hs₀ * αV s₀ ≤ EReal.toReal (g s) * (αV s + δ_α) :=
      mul_le_mul hC_le_g hα_s₀_le (hαV_nn s₀ hs₀) (hg_nn s hs_cb.1)
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hg_int_ab : IntervalIntegrable (fun s ↦ EReal.toReal (g s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hg_int_on
  have h_tot_int : IntegrableOn (fun s ↦ |F t s| * (EReal.toReal (g s) * (αV s + δ_α) + η / 2))
      (Ioc a b) := by
    have hcont_uIcc : ContinuousOn (fun s ↦ |F t s| * (αV s + δ_α)) (uIcc a b) := by
      rw [uIcc_of_le hab.le]; exact hF.abs.mul (hα_cont.add continuousOn_const)
    have h1 : IntegrableOn (fun s ↦ (|F t s| * (αV s + δ_α)) * EReal.toReal (g s)) (Ioc a b) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
        (hg_int_ab.continuousOn_mul hcont_uIcc)
    have h2 : IntegrableOn (fun s ↦ |F t s| * (η / 2)) (Ioc a b) :=
      (hF.abs.mul continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact (h1.add h2).congr_fun (fun s _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioc
  have h_sum_int : (∑ j ∈ Finset.range N,
      ∫ s in (pt j)..(pt (j + 1)), |F t s| * (EReal.toReal (g s) * (αV s + δ_α) + η / 2)) =
      ∫ s in a..b, |F t s| * (EReal.toReal (g s) * (αV s + δ_α) + η / 2) := by
    rw [← hpt0, ← hptN]
    refine intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hpt_mono j)]
    exact h_tot_int.mono_set (Ioc_subset_Ioc (hpt_mem j hj.le).1
      (hpt_mem (j + 1) (Nat.succ_le_of_lt hj)).2)
  have h_err : (∫ s in a..b, |F t s| * (EReal.toReal (g s) * (αV s + δ_α) + η / 2)) ≤
      (∫ s in a..b, |F t s| * ρ s * αV s) + ε := by
    have hFα_uIcc : ContinuousOn (fun s ↦ |F t s| * αV s) (uIcc a b) := by
      rw [uIcc_of_le hab.le]; exact hF.abs.mul hα_cont
    have hF_uIcc : ContinuousOn (fun s ↦ |F t s|) (uIcc a b) := by
      rw [uIcc_of_le hab.le]; exact hF.abs
    have hi2 : IntervalIntegrable (fun s ↦ |F t s| * EReal.toReal (g s) * δ_α) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
          (hg_int_ab.continuousOn_mul (hF_uIcc.mul
            (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ δ_α) (uIcc a b))))).congr_fun
          (fun s _ ↦ by dsimp only [Pi.mul_apply]; ring) measurableSet_Ioc)
    have h_decomp : (∫ s in a..b, |F t s| * (EReal.toReal (g s) * (αV s + δ_α) + η / 2)) =
        (∫ s in a..b, |F t s| * ρ s * αV s) +
          (∫ s in a..b, (|F t s| * αV s) * (EReal.toReal (g s) - ρ s)) +
          (∫ s in a..b, |F t s| * EReal.toReal (g s) * δ_α) +
          (∫ s in a..b, |F t s| * (η / 2)) := by
      have hi0 : IntervalIntegrable (fun s ↦ |F t s| * ρ s * αV s) volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
            (hρ_int.continuousOn_mul hFα_uIcc)).congr_fun (fun s _ ↦ by ring) measurableSet_Ioc)
      have hi1 : IntervalIntegrable (fun s ↦ (|F t s| * αV s) * (EReal.toReal (g s) - ρ s))
          volume a b :=
        (hg_int_ab.sub hρ_int).continuousOn_mul hFα_uIcc
      have hi3 : IntervalIntegrable (fun s ↦ |F t s| * (η / 2)) volume a b :=
        (hF_uIcc.mul continuousOn_const).intervalIntegrable
      have h_add1 : (∫ s in a..b, |F t s| * ρ s * αV s) +
          (∫ s in a..b, (|F t s| * αV s) * (EReal.toReal (g s) - ρ s)) =
          ∫ s in a..b, (|F t s| * ρ s * αV s + (|F t s| * αV s) * (EReal.toReal (g s) - ρ s)) :=
        (intervalIntegral.integral_add hi0 hi1).symm
      have h_add2 : (∫ s in a..b,
            (|F t s| * ρ s * αV s + (|F t s| * αV s) * (EReal.toReal (g s) - ρ s))) +
          (∫ s in a..b, |F t s| * EReal.toReal (g s) * δ_α) =
          ∫ s in a..b, (|F t s| * ρ s * αV s + (|F t s| * αV s) * (EReal.toReal (g s) - ρ s) +
            |F t s| * EReal.toReal (g s) * δ_α) :=
        (intervalIntegral.integral_add (hi0.add hi1) hi2).symm
      have h_add3 : (∫ s in a..b, (|F t s| * ρ s * αV s +
            (|F t s| * αV s) * (EReal.toReal (g s) - ρ s) + |F t s| * EReal.toReal (g s) * δ_α)) +
          (∫ s in a..b, |F t s| * (η / 2)) =
          ∫ s in a..b, (|F t s| * ρ s * αV s + (|F t s| * αV s) * (EReal.toReal (g s) - ρ s) +
            |F t s| * EReal.toReal (g s) * δ_α + |F t s| * (η / 2)) :=
        (intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3).symm
      rw [h_add1, h_add2, h_add3]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [h_decomp]
    have h_term1 : (∫ s in a..b, (|F t s| * αV s) * (EReal.toReal (g s) - ρ s)) ≤ ε / 3 := by
      have h1 : (∫ s in a..b, (|F t s| * αV s) * (EReal.toReal (g s) - ρ s)) ≤
          ∫ s in a..b, (M_F * M_α) * (EReal.toReal (g s) - ρ s) := by
        rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
        refine setIntegral_mono_on_ae
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
            ((hg_int_ab.sub hρ_int).continuousOn_mul hFα_uIcc))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
            ((hg_int_ab.sub hρ_int).const_mul _))
          measurableSet_Ioc ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hg_lt_top] with s hgs_top hs
        have hs_cc : s ∈ Icc a b := Ioc_subset_Icc_self hs
        have hρ_le_g : ρ s ≤ EReal.toReal (g s) := by
          have hlt := hρg s
          simpa using EReal.toReal_le_toReal hlt.le (EReal.coe_ne_bot (ρ s)) (hgs_top hs).ne
        have hd_nn : 0 ≤ EReal.toReal (g s) - ρ s := sub_nonneg.mpr hρ_le_g
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hF_le s hs_cc) (hα_le s hs_cc) (hαV_nn s hs_cc) hM_F_pos.le) hd_nn
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hg_int_ab hρ_int] at h1
      have hg_lt_ε₁ : (∫ s in a..b, EReal.toReal (g s)) - (∫ s in a..b, ρ s) ≤ ε₁ := by
        rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
        linarith
      have h_mul : (M_F * M_α + 1) * ε₁ = ε / 3 := by dsimp [ε₁]; field_simp
      have h_prod : (M_F * M_α) * ((∫ s in a..b, EReal.toReal (g s)) - ∫ s in a..b, ρ s) ≤
          (M_F * M_α) * ε₁ :=
        mul_le_mul_of_nonneg_left hg_lt_ε₁ (mul_nonneg hM_F_pos.le hM_α_pos.le)
      linarith
    have h_term2 : (∫ s in a..b, |F t s| * EReal.toReal (g s) * δ_α) ≤ ε / 3 := by
      have h2 : (∫ s in a..b, |F t s| * EReal.toReal (g s) * δ_α) ≤
          ∫ s in a..b, (M_F * δ_α) * EReal.toReal (g s) := by
        refine intervalIntegral.integral_mono_on hab.le
          hi2 (hg_int_ab.const_mul _) fun s hs ↦ ?_
        calc |F t s| * EReal.toReal (g s) * δ_α
            ≤ M_F * EReal.toReal (g s) * δ_α :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hF_le s hs) (hg_nn s hs)) hδ_α.le
          _ = (M_F * δ_α) * EReal.toReal (g s) := by ring
      rw [intervalIntegral.integral_const_mul] at h2
      have hg_le_sum : (∫ s in a..b, EReal.toReal (g s)) ≤ I_ρ + ε₁ := by
        dsimp [I_ρ]
        rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
        exact hg_sum.le
      have h_mul : (M_F * (I_ρ + ε₁) + 1) * δ_α = ε / 3 := by dsimp [δ_α]; field_simp
      nlinarith [mul_nonneg hM_F_pos.le hδ_α.le]
    have h_term3 : (∫ s in a..b, |F t s| * (η / 2)) ≤ ε / 3 := by
      have h3 : (∫ s in a..b, |F t s| * (η / 2)) ≤ ∫ _ in a..b, M_F * (η / 2) :=
        intervalIntegral.integral_mono_on hab.le
          (hF_uIcc.mul continuousOn_const).intervalIntegrable intervalIntegrable_const
          fun s hs ↦ mul_le_mul_of_nonneg_right (hF_le s hs) (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h3
      have h_mul : (M_F * L + 1) * η = ε / 3 := by dsimp [η]; field_simp
      dsimp [L] at h_mul
      nlinarith
    linarith
  calc kuratowskiMeasure ((fun z ↦ ∫ s in a..b, F t s • f s (z s)) '' V)
      ≤ kuratowskiMeasure (∑ j ∈ Finset.range N, K_j j) :=
        kuratowskiMeasure_mono himg_sub hsum_bdd
    _ ≤ ∑ j ∈ Finset.range N, kuratowskiMeasure (K_j j) :=
        kuratowskiMeasure_finset_sum_le N K_j hKj_bdd
    _ ≤ ∑ j ∈ Finset.range N, c_j j * kuratowskiMeasure (S_j j) :=
        Finset.sum_le_sum hKj_α
    _ ≤ ∑ j ∈ Finset.range N,
          ∫ s in (pt j)..(pt (j + 1)), |F t s| * (EReal.toReal (g s) * (αV s + δ_α) + η / 2) :=
        Finset.sum_le_sum h_riem
    _ = ∫ s in a..b, |F t s| * (EReal.toReal (g s) * (αV s + δ_α) + η / 2) := h_sum_int
    _ ≤ (∫ s in a..b, |F t s| * ρ s * αV s) + ε := h_err

end KuratowskiProperties

/-! ### Hilfer Initial Value Problem Equivalence -/

section HilferIVP

/-- Equivalence between the Hilfer Cauchy-type initial value problem on $(a, b)$ and the
associated Volterra integral equation on $(a, b]$ in $C_{1 - \gamma}^\gamma([a, b]; E)$ across
$0 < \mu < 1$, $0 \le \nu \le 1$, $\gamma = \mu + \nu(1 - \mu)$. -/
theorem hilfer_cauchy_iff_volterra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ ν a b : ℝ} {f : ℝ × E → E} {z_a : E} {z : ℝ → E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b)
    (hz : MemWeightedRiemannLiouvilleSpace μ ν a b z)
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (unitalRiemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a z) t)
    (hfz : MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b (fun t ↦ f (t, z t))) :
    IsHilferCauchySolution μ ν a b f z_a z ↔ IsHilferVolterraSolution μ ν a b f z_a z :=
  isHilferCauchySolution_iff_volterra_of_memWeightedRiemannLiouvilleSpace
    hμ₀ hμ₁ hν₀ hν₁ hab hz hdiff hfz

end HilferIVP

end Papers.arxiv_1909_13679
