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

public import Papers.arxiv_1909_13679.Preliminaries
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Hilfer Nonlocal Boundary Value Problem, Fixed-Point Operator, and Weighted Profile Isometry

Formalizes Section 3 (, , lines 434–588 and 645–661) of Hanan A.
Wahash, Mohammed S. Abdo, Satish K. Panchal, and Sandeep P. Bhairat, *Existence of solution for
Hilfer fractional differential problem with nonlocal boundary condition*, `arXiv:1909.13679v1`
(2019), over an arbitrary real Banach space $E$ under standard Lean axioms:

- the nonlocal boundary normalization constant
  $A = \sum_{k = 1}^m \lambda_k \frac{(\tau_k - a)^{\gamma - 1}}{\Gamma(\gamma)}$ and the
  solution predicate `IsHilferNonlocalSolution` (Definition 3.1) for
  $D_{a^+}^{\mu, \nu} z(t) = f(t, z(t))$ on $(a, b]$ subject to
  $\widetilde{I}_{a^+}^{1 - \gamma}(c z(a^+) + d z(b^-)) = \sum_{k = 1}^m \lambda_k z(\tau_k)$;
- the nonlocal initial-value functional `hilferNonlocalInitVal` and fixed-point integral operator
  $\mathcal{T}$ (`hilferNonlocalOperator`), together with its expanded three-term interval-integral
  formulation (`hilferNonlocalOperator_eq_intervalIntegral`);
- the weighted-space regularity and equivalence theorem (`hilferDeriv_hilferNonlocalOperator`,
  `isHilferNonlocalSolution_iff_fixedPoint`, `isHilferNonlocalSolution_iff_integralEq`, Lemma 3.2)
  across the full parameter range $0 < \mu < 1$, $0 \le \nu \le 1$;
- the isometric profile-and-lift correspondence (`weightedProfile`, `weightedLift`) identifying
  $C_{1 - \gamma}([a, b]; E)$ with the Banach space $C([a, b], E)$.
-/

public section

namespace Papers.arxiv_1909_13679

open MeasureTheory Dynamics Filter Set
open scoped Topology Interval

/-! ### Nonlocal Boundary Constant and Solution Predicate (Definition 3.1) -/

section NonlocalDefinition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonlocal boundary normalization constant
$A = \sum_{k = 1}^m \lambda_k \frac{(\tau_k - a)^{\gamma - 1}}{\Gamma(\gamma)}$, where
$\gamma = \mu + \nu(1 - \mu)$. -/
@[expose] noncomputable def nonlocalBoundaryConst (μ ν a : ℝ) {m : ℕ} (τ lam : Fin m → ℝ) : ℝ :=
  ∑ k, lam k * ((τ k - a) ^ (hilferOrderParam μ ν - 1) / Real.Gamma (hilferOrderParam μ ν))

/-- Definitional unfolding of `nonlocalBoundaryConst`. -/
lemma nonlocalBoundaryConst_def (μ ν a : ℝ) {m : ℕ} (τ lam : Fin m → ℝ) :
    nonlocalBoundaryConst μ ν a τ lam =
      ∑ k, lam k * ((τ k - a) ^ (hilferOrderParam μ ν - 1) / Real.Gamma (hilferOrderParam μ ν)) :=
  rfl

/-- Solution predicate for the Hilfer fractional nonlocal boundary value problem (Definition 3.1):
$z \in C_{1 - \gamma}^\gamma([a, b]; E)$ satisfies $D_{a^+}^{\mu, \nu} z(t) = f(t, z(t))$ on
$(a, b]$ and the nonlocal boundary condition
$\widetilde{I}_{a^+}^{1 - \gamma}(c z(a^+) + d z(b^-)) = \sum_{k = 1}^m \lambda_k z(\tau_k)$, where
$z_a = \widetilde{I}_{a^+}^{1 - \gamma} z(a^+)$ is the right-hand limit at $a^+$. -/
def IsHilferNonlocalSolution (μ ν a b c d : ℝ) {m : ℕ} (τ lam : Fin m → ℝ)
    (f : ℝ → E → E) (z : ℝ → E) : Prop :=
  MemWeightedRiemannLiouvilleSpace μ ν a b z ∧
    (∀ t ∈ Ioc a b, hilferDeriv μ ν a z t = f t (z t)) ∧
    ∃ z_a : E, Tendsto (unitalRiemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a z)
      (𝓝[>] a) (𝓝 z_a) ∧
      c • z_a + d • unitalRiemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a z b =
        ∑ k, lam k • z (τ k)

/-- Definitional unfolding of `IsHilferNonlocalSolution`. -/
lemma isHilferNonlocalSolution_def (μ ν a b c d : ℝ) {m : ℕ} (τ lam : Fin m → ℝ)
    (f : ℝ → E → E) (z : ℝ → E) :
    IsHilferNonlocalSolution μ ν a b c d τ lam f z ↔
      MemWeightedRiemannLiouvilleSpace μ ν a b z ∧
        (∀ t ∈ Ioc a b, hilferDeriv μ ν a z t = f t (z t)) ∧
        ∃ z_a : E, Tendsto (unitalRiemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a z)
          (𝓝[>] a) (𝓝 z_a) ∧
          c • z_a + d • unitalRiemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a z b =
            ∑ k, lam k • z (τ k) := Iff.rfl

/-- Logical characterization of `IsHilferNonlocalSolution`. -/
@[simp]
theorem isHilferNonlocalSolution_iff (μ ν a b c d : ℝ) {m : ℕ} (τ lam : Fin m → ℝ)
    (f : ℝ → E → E) (z : ℝ → E) :
    IsHilferNonlocalSolution μ ν a b c d τ lam f z ↔
      MemWeightedRiemannLiouvilleSpace μ ν a b z ∧
        (∀ t ∈ Ioc a b, hilferDeriv μ ν a z t = f t (z t)) ∧
        ∃ z_a : E, Tendsto (unitalRiemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a z)
          (𝓝[>] a) (𝓝 z_a) ∧
          c • z_a + d • unitalRiemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a z b =
            ∑ k, lam k • z (τ k) := Iff.rfl

end NonlocalDefinition

/-! ### Nonlocal Initial-Value Functional and Fixed-Point Operator $\mathcal{T}$ -/

section NonlocalOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonlocal initial-value functional $z_a(z) = \widetilde{I}_{a^+}^{1 - \gamma} z(a^+)$ determined
by the nonlocal boundary condition:
$z_a(z) = (c + d - A)^{-1} \bullet \Big(\sum_{k = 1}^m \lambda_k \bullet
(I_{a^+}^\mu f(\cdot, z(\cdot)))(\tau_k) - d \bullet
(I_{a^+}^{1 - \gamma + \mu} f(\cdot, z(\cdot)))(b)\Big)$. -/
noncomputable def hilferNonlocalInitVal (μ ν a b c d : ℝ) {m : ℕ} (τ lam : Fin m → ℝ)
    (f : ℝ → E → E) (z : ℝ → E) : E :=
  let γ := hilferOrderParam μ ν
  let A := nonlocalBoundaryConst μ ν a τ lam
  (c + d - A)⁻¹ •
    ((∑ k, lam k • riemannLiouvilleIntegral μ a (fun s ↦ f s (z s)) (τ k)) -
      d • riemannLiouvilleIntegral (1 - γ + μ) a (fun s ↦ f s (z s)) b)

/-- Definitional unfolding of `hilferNonlocalInitVal`. -/
lemma hilferNonlocalInitVal_def (μ ν a b c d : ℝ) {m : ℕ} (τ lam : Fin m → ℝ)
    (f : ℝ → E → E) (z : ℝ → E) :
    hilferNonlocalInitVal μ ν a b c d τ lam f z =
      let γ := hilferOrderParam μ ν
      let A := nonlocalBoundaryConst μ ν a τ lam
      (c + d - A)⁻¹ •
        ((∑ k, lam k • riemannLiouvilleIntegral μ a (fun s ↦ f s (z s)) (τ k)) -
          d • riemannLiouvilleIntegral (1 - γ + μ) a (fun s ↦ f s (z s)) b) := by
  rw [hilferNonlocalInitVal]

/-- Fixed-point integral operator $\mathcal{T}$ associated with the Hilfer nonlocal boundary value
problem:
$(\mathcal{T} z)(t) = \frac{(t - a)^{\gamma - 1}}{\Gamma(\gamma)} \bullet z_a(z) +
(I_{a^+}^\mu f(\cdot, z(\cdot)))(t)$. -/
noncomputable def hilferNonlocalOperator (μ ν a b c d : ℝ) {m : ℕ} (τ lam : Fin m → ℝ)
    (f : ℝ → E → E) (z : ℝ → E) (t : ℝ) : E :=
  let γ := hilferOrderParam μ ν
  ((t - a) ^ (γ - 1) / Real.Gamma γ) • hilferNonlocalInitVal μ ν a b c d τ lam f z +
    riemannLiouvilleIntegral μ a (fun s ↦ f s (z s)) t

/-- Definitional unfolding of `hilferNonlocalOperator`. -/
lemma hilferNonlocalOperator_def (μ ν a b c d : ℝ) {m : ℕ} (τ lam : Fin m → ℝ)
    (f : ℝ → E → E) (z : ℝ → E) (t : ℝ) :
    hilferNonlocalOperator μ ν a b c d τ lam f z t =
      let γ := hilferOrderParam μ ν
      ((t - a) ^ (γ - 1) / Real.Gamma γ) • hilferNonlocalInitVal μ ν a b c d τ lam f z +
        riemannLiouvilleIntegral μ a (fun s ↦ f s (z s)) t := by
  rw [hilferNonlocalOperator]

/-- Three-term interval-integral expansion of `hilferNonlocalOperator` at $t \ge a$ when $a \le b$
and $a \le \tau_k$ for all $k$. -/
theorem hilferNonlocalOperator_eq_intervalIntegral {μ ν a b c d t : ℝ} {m : ℕ}
    {τ lam : Fin m → ℝ} {f : ℝ → E → E} {z : ℝ → E}
    (hab : a ≤ b) (hat : a ≤ t) (hτ : ∀ k, a ≤ τ k) :
    hilferNonlocalOperator μ ν a b c d τ lam f z t =
      let γ := hilferOrderParam μ ν
      let A := nonlocalBoundaryConst μ ν a τ lam
      ((t - a) ^ (γ - 1) / Real.Gamma γ * (c + d - A)⁻¹) •
        (∑ k, (lam k * (Real.Gamma μ)⁻¹) • ∫ s in a..τ k, (τ k - s) ^ (μ - 1) • f s (z s)) -
      ((t - a) ^ (γ - 1) / Real.Gamma γ * d * (c + d - A)⁻¹ *
          (Real.Gamma (1 - γ + μ))⁻¹) •
        (∫ s in a..b, (b - s) ^ (1 - γ + μ - 1) • f s (z s)) +
      (Real.Gamma μ)⁻¹ • ∫ s in a..t, (t - s) ^ (μ - 1) • f s (z s) := by
  rw [hilferNonlocalOperator_def, hilferNonlocalInitVal_def]
  dsimp only
  simp_rw [riemannLiouvilleIntegral_interval_form μ (hτ _),
    riemannLiouvilleIntegral_interval_form (1 - hilferOrderParam μ ν + μ) hab,
    riemannLiouvilleIntegral_interval_form μ hat, smul_smul]
  rw [smul_sub ((t - a) ^ (hilferOrderParam μ ν - 1) / Real.Gamma (hilferOrderParam μ ν) *
    (c + d - nonlocalBoundaryConst μ ν a τ lam)⁻¹), smul_smul,
    show (t - a) ^ (hilferOrderParam μ ν - 1) / Real.Gamma (hilferOrderParam μ ν) *
        (c + d - nonlocalBoundaryConst μ ν a τ lam)⁻¹ *
        (d * (Real.Gamma (1 - hilferOrderParam μ ν + μ))⁻¹) =
      (t - a) ^ (hilferOrderParam μ ν - 1) / Real.Gamma (hilferOrderParam μ ν) * d *
        (c + d - nonlocalBoundaryConst μ ν a τ lam)⁻¹ *
        (Real.Gamma (1 - hilferOrderParam μ ν + μ))⁻¹ by ring]

end NonlocalOperator

/-! ### Regularity of $\mathcal{T}$ and Equivalence Theorem (Lemma 3.2) -/

section NonlocalEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mapping property of $\mathcal{T}$ in weighted continuous spaces: for $0 < \mu < 1$,
$0 \le \nu \le 1$, and $f(\cdot, z(\cdot)) \in C_{1 - \gamma}([a, b]; E)$, we have
$\mathcal{T} z \in C_{1 - \gamma}([a, b]; E)$. -/
theorem memWeightedContinuousOn_hilferNonlocalOperator {μ ν a b c d : ℝ} {m : ℕ}
    {τ lam : Fin m → ℝ} {f : ℝ → E → E} {z : ℝ → E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν)
    (hfz : MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b (fun s ↦ f s (z s))) :
    MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b
      (hilferNonlocalOperator μ ν a b c d τ lam f z) := by
  let γ := hilferOrderParam μ ν
  have h1γ_lt : 1 - γ < 1 := one_sub_hilferParam_lt_one hμ₀ hμ₁.le hν₀
  exact ((memWeightedContinuousOn_sub_rpow_div_gamma_smul γ a b
    (hilferNonlocalInitVal μ ν a b c d τ lam f z)).add
    (memWeightedContinuousOn_riemannLiouvilleIntegral hμ₀ h1γ_lt hfz)).congr
    fun t _ ↦ (hilferNonlocalOperator_def μ ν a b c d τ lam f z t).symm

section Complete

variable [CompleteSpace E]

private lemma unitalRiemannLiouvilleIntegral_b_of_volterra
    {μ ν a b : ℝ} {φ z : ℝ → E} {z_a : E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b)
    (hφ : MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b φ)
    (hvolt : ∀ t ∈ Ioc a b,
      z t = ((t - a) ^ (hilferOrderParam μ ν - 1) / Real.Gamma (hilferOrderParam μ ν)) • z_a +
        riemannLiouvilleIntegral μ a φ t) :
    unitalRiemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a z b =
      z_a + riemannLiouvilleIntegral (1 - hilferOrderParam μ ν + μ) a φ b := by
  set γ := hilferOrderParam μ ν
  rcases hν₁.eq_or_lt with rfl | hν_lt
  · have hγ1 : γ = 1 := hilferParam_one_right μ
    rw [hγ1, sub_self, unitalRiemannLiouvilleIntegral_zero_order, zero_add]
    have hb := hvolt b ⟨hab, le_rfl⟩
    simpa [γ, hγ1] using hb
  · have h1γ_pos : 0 < 1 - γ := sub_pos.mpr (hilferOrderParam_lt_one hμ₁ hν_lt)
    have hvr := riemannLiouvilleIntegral_volterra_rhs hμ₀ hμ₁ hν₀ hν_lt z_a hφ ⟨hab, le_rfl⟩
    rw [unitalRiemannLiouvilleIntegral_of_pos h1γ_pos,
      riemannLiouvilleIntegral_congr fun t ht ↦ hvolt t ⟨ht.1, ht.2.le⟩]
    exact hvr.trans (by rw [one_sub_hilferOrderParam_add_order])

private lemma nonlocal_bc_iff_initVal_eq
    {μ ν a b c d : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {z : ℝ → E} {z_a : E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b)
    (hτ : ∀ k, τ k ∈ Ioc a b)
    (hA : c + d ≠ nonlocalBoundaryConst μ ν a τ lam)
    (hfz : MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b (fun s ↦ f s (z s)))
    (hvolt : ∀ t ∈ Ioc a b,
      z t = ((t - a) ^ (hilferOrderParam μ ν - 1) / Real.Gamma (hilferOrderParam μ ν)) • z_a +
        riemannLiouvilleIntegral μ a (fun s ↦ f s (z s)) t) :
    (c • z_a + d • unitalRiemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a z b =
        ∑ k, lam k • z (τ k)) ↔
      z_a = hilferNonlocalInitVal μ ν a b c d τ lam f z := by
  set γ := hilferOrderParam μ ν
  set A := nonlocalBoundaryConst μ ν a τ lam
  set φ : ℝ → E := fun s ↦ f s (z s)
  have hIb := unitalRiemannLiouvilleIntegral_b_of_volterra hμ₀ hμ₁ hν₀ hν₁ hab hfz hvolt
  have hsum : (∑ k, lam k • z (τ k)) =
      A • z_a + ∑ k, lam k • riemannLiouvilleIntegral μ a φ (τ k) := by
    calc (∑ k, lam k • z (τ k))
        = ∑ k, lam k • (((τ k - a) ^ (γ - 1) / Real.Gamma γ) • z_a +
            riemannLiouvilleIntegral μ a φ (τ k)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hvolt (τ k) (hτ k)]
      _ = ∑ k, ((lam k * ((τ k - a) ^ (γ - 1) / Real.Gamma γ)) • z_a +
            lam k • riemannLiouvilleIntegral μ a φ (τ k)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [smul_add, smul_smul]
      _ = A • z_a + ∑ k, lam k • riemannLiouvilleIntegral μ a φ (τ k) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_smul]; rfl
  have hcdA : c + d - A ≠ 0 := sub_ne_zero.mpr hA
  rw [hIb, hsum, smul_add, hilferNonlocalInitVal_def]
  dsimp only
  change (c • z_a + (d • z_a + d • riemannLiouvilleIntegral (1 - γ + μ) a φ b) =
      A • z_a + ∑ k, lam k • riemannLiouvilleIntegral μ a φ (τ k)) ↔
    z_a = (c + d - A)⁻¹ •
      ((∑ k, lam k • riemannLiouvilleIntegral μ a φ (τ k)) -
        d • riemannLiouvilleIntegral (1 - γ + μ) a φ b)
  constructor
  · intro hbc
    have hlin : (c + d - A) • z_a =
        (∑ k, lam k • riemannLiouvilleIntegral μ a φ (τ k)) -
          d • riemannLiouvilleIntegral (1 - γ + μ) a φ b := by
      rw [sub_smul, add_smul]
      calc c • z_a + d • z_a - A • z_a
          = (c • z_a + (d • z_a + d • riemannLiouvilleIntegral (1 - γ + μ) a φ b)) -
              d • riemannLiouvilleIntegral (1 - γ + μ) a φ b - A • z_a := by abel
        _ = (A • z_a + ∑ k, lam k • riemannLiouvilleIntegral μ a φ (τ k)) -
              d • riemannLiouvilleIntegral (1 - γ + μ) a φ b - A • z_a := by rw [hbc]
        _ = (∑ k, lam k • riemannLiouvilleIntegral μ a φ (τ k)) -
              d • riemannLiouvilleIntegral (1 - γ + μ) a φ b := by abel
    rw [← hlin, smul_smul, inv_mul_cancel₀ hcdA, one_smul]
  · intro hza
    have hlin : (c + d - A) • z_a =
        (∑ k, lam k • riemannLiouvilleIntegral μ a φ (τ k)) -
          d • riemannLiouvilleIntegral (1 - γ + μ) a φ b := by
      rw [hza, smul_smul, mul_inv_cancel₀ hcdA, one_smul]
    rw [sub_smul, add_smul] at hlin
    calc c • z_a + (d • z_a + d • riemannLiouvilleIntegral (1 - γ + μ) a φ b)
        = (c • z_a + d • z_a - A • z_a) + A • z_a +
            d • riemannLiouvilleIntegral (1 - γ + μ) a φ b := by abel
      _ = A • z_a + ∑ k, lam k • riemannLiouvilleIntegral μ a φ (τ k) := by
          rw [hlin]; abel

/-- Differentiability and weighted-space regularity of $\mathcal{T} z$ on $(a, b]$: on a real
Banach space $E$, for $0 < \mu < 1$, $0 \le \nu \le 1$, and $a < b$, if
$\varphi(s) = f(s, z(s)) \in C_{1 - \gamma}^{\nu(1 - \mu)}([a, b]; E)$ (extending continuously in
$C_{1 - \gamma}$ slightly past $b$ so two-sided derivatives at $b$ match left limits), then
$(D_{a^+}^{\mu, \nu}(\mathcal{T} z))(t) = f(t, z(t))$ for all $t \in (a, b]$ and
$\mathcal{T} z \in C_{1 - \gamma}^\gamma([a, b]; E)$. -/
theorem hilferDeriv_hilferNonlocalOperator {μ ν a b c d : ℝ} {m : ℕ}
    {τ lam : Fin m → ℝ} {f : ℝ → E → E} {z : ℝ → E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b)
    (hfz_ext : ∃ b' > b,
      MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b' (fun s ↦ f s (z s)))
    (hdiff_φ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (unitalRiemannLiouvilleIntegral (1 - ν * (1 - μ)) a (fun s ↦ f s (z s))) t)
    (hderiv_mem : MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b
      (riemannLiouvilleDerivGeneral (ν * (1 - μ)) a (fun s ↦ f s (z s)))) :
    (∀ t ∈ Ioc a b,
        hilferDeriv μ ν a (hilferNonlocalOperator μ ν a b c d τ lam f z) t = f t (z t)) ∧
      MemWeightedRiemannLiouvilleSpace μ ν a b
        (hilferNonlocalOperator μ ν a b c d τ lam f z) := by
  obtain ⟨b', hb', hφ_b'⟩ := hfz_ext
  set γ := hilferOrderParam μ ν
  set φ : ℝ → E := fun s ↦ f s (z s)
  set z_a : E := hilferNonlocalInitVal μ ν a b c d τ lam f z
  set w : ℝ → E := hilferNonlocalOperator μ ν a b c d τ lam f z
  have hφ_b : MemWeightedContinuousOn (1 - γ) a b φ := hφ_b'.mono_interval hb'.le
  have hw_mem : MemWeightedContinuousOn (1 - γ) a b w :=
    memWeightedContinuousOn_hilferNonlocalOperator hμ₀ hμ₁ hν₀ hφ_b
  have h1γ_lt : 1 - γ < 1 := one_sub_hilferParam_lt_one hμ₀ hμ₁.le hν₀
  rcases hν₀.eq_or_lt with rfl | hν_pos
  · have hγ0 : γ = μ := hilferParam_zero_right μ
    have hw_eq : ∀ s, ((s - a) ^ (μ - 1) / Real.Gamma μ) • z_a +
        riemannLiouvilleIntegral μ a φ s = w s := fun s ↦ by
      symm; simpa [w, γ, z_a, φ, hγ0] using hilferNonlocalOperator_def μ 0 a b c d τ lam f z s
    have hev : ∀ t ∈ Ioc a b,
        riemannLiouvilleIntegral (1 - μ) a w =ᶠ[𝓝 t] fun s ↦ z_a + ∫ u in a..s, φ u := by
      intro t ht
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans_lt hb'⟩] with s hs
      have h := riemannLiouvilleIntegral_volterra_rhs hμ₀ hμ₁ le_rfl zero_lt_one z_a hφ_b'
        ⟨hs.1, hs.2.le⟩
      simp only [hilferParam_zero_right, zero_mul, sub_zero, riemannLiouvilleIntegral_one,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le] at h
      rwa [riemannLiouvilleIntegral_congr fun u _ ↦ (hw_eq u).symm]
    have hderiv_eq : ∀ t ∈ Ioc a b, riemannLiouvilleDerivGeneral γ a w t = φ t := by
      intro t ht
      have hcont : ContinuousOn φ (Ioo a b') := hφ_b'.continuousOn_Ioc.mono Ioo_subset_Ioc_self
      have ht' : t ∈ Ioo a b' := ⟨ht.1, ht.2.trans_lt hb'⟩
      rw [hγ0, riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hμ₀.le hμ₁,
        riemannLiouvilleDeriv_def, (hev t ht).deriv_eq, deriv_const_add]
      exact (intervalIntegral.integral_hasDerivAt_right
        (hφ_b'.intervalIntegrable (by simpa [γ, hγ0] using h1γ_lt) (Ioo_subset_Icc_self ht'))
        (hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht')
        (hcont.continuousAt (isOpen_Ioo.mem_nhds ht'))).deriv
    refine ⟨fun t ht ↦ ?_, hw_mem, hφ_b.congr fun t ht ↦ (hderiv_eq t ht).symm⟩
    rw [hilferDeriv_endpoint_zero hμ₁,
      ← riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hμ₀.le hμ₁, ← hγ0]
    exact hderiv_eq t ht
  · rcases hν₁.eq_or_lt with rfl | hν_lt
    · have hγ1 : γ = 1 := hilferParam_one_right μ
      have hw_cont_b' : MemWeightedContinuousOn 0 a b' w := by
        have h1 : MemWeightedContinuousOn (1 - γ) a b' w :=
          ((memWeightedContinuousOn_sub_rpow_div_gamma_smul γ a b' z_a).add
            (memWeightedContinuousOn_riemannLiouvilleIntegral hμ₀ h1γ_lt hφ_b')).congr
            fun s _ ↦ (hilferNonlocalOperator_def μ 1 a b c d τ lam f z s).symm
        simpa [γ, hγ1] using h1
      have hev : ∀ t ∈ Ioc a b, w =ᶠ[𝓝 t] fun s ↦ z_a + riemannLiouvilleIntegral μ a φ s := by
        intro t ht
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans_lt hb'⟩] with s _
        simp [w, γ, z_a, φ, hγ1, hilferNonlocalOperator_def]
      have hderiv_eq : ∀ t ∈ Ioc a b,
          riemannLiouvilleDerivGeneral γ a w t =
            riemannLiouvilleDerivGeneral (1 * (1 - μ)) a φ t := by
        intro t ht
        have ht' : t ∈ Ioo a b' := ⟨ht.1, ht.2.trans_lt hb'⟩
        rw [hγ1, riemannLiouvilleDerivGeneral_one_eq_deriv_on_Ioo hw_cont_b' ht',
          (hev t ht).deriv_eq, deriv_const_add, one_mul,
          riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one
            (sub_nonneg.mpr hμ₁.le) (sub_lt_self 1 hμ₀),
          riemannLiouvilleDeriv_def, sub_sub_cancel]
      have hφ0 : MemWeightedContinuousOn 0 a b φ := by simpa [γ, hγ1] using hφ_b
      have hderiv_φ0 : MemWeightedContinuousOn 0 a b
          (riemannLiouvilleDeriv (1 - μ) a φ) := by
        have hm : MemWeightedContinuousOn (1 - γ) a b
            (riemannLiouvilleDerivGeneral (1 * (1 - μ)) a φ) := hderiv_mem
        rw [one_mul,
          show riemannLiouvilleDerivGeneral (1 - μ) a φ = riemannLiouvilleDeriv (1 - μ) a φ from
            funext fun x ↦ riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one
              (sub_nonneg.mpr hμ₁.le) (sub_lt_self 1 hμ₀) a φ x] at hm
        simpa [γ, hγ1] using hm
      have hdiff_φ' : ∀ t ∈ Ioo a b,
          DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - (1 - μ)) a φ) t := by
        intro t ht
        have hd : DifferentiableAt ℝ
            (unitalRiemannLiouvilleIntegral (1 - 1 * (1 - μ)) a φ) t := hdiff_φ t ht
        rw [one_mul, sub_sub_cancel,
          show unitalRiemannLiouvilleIntegral μ a φ = riemannLiouvilleIntegral μ a φ from
            funext fun s ↦ unitalRiemannLiouvilleIntegral_of_pos hμ₀ a φ s] at hd
        rw [sub_sub_cancel]
        exact hd
      refine ⟨fun t ht ↦ ?_, hw_mem,
        hderiv_mem.congr fun t ht ↦ (hderiv_eq t ht).symm⟩
      rw [hilferDeriv_composite_form hμ₁ zero_lt_one le_rfl hw_mem ht]
      have hcongr : riemannLiouvilleIntegral (1 * (1 - μ)) a
            (riemannLiouvilleDerivGeneral γ a w) t =
          riemannLiouvilleIntegral (1 - μ) a (riemannLiouvilleDeriv (1 - μ) a φ) t := by
        rw [one_mul]
        refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        rw [hderiv_eq s ⟨hs.1, hs.2.le.trans ht.2⟩, one_mul,
          riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one
            (sub_nonneg.mpr hμ₁.le) (sub_lt_self 1 hμ₀)]
      rw [hcongr]
      have hftc := riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_tendsto
        (sub_pos.mpr hμ₁) (sub_lt_self 1 hμ₀) zero_lt_one hφ0 hdiff_φ' hderiv_φ0
        (riemannLiouvilleIntegral_tendsto_zero_left hab le_rfl zero_lt_one
          (by linarith) hφ0) ht
      simpa using hftc
    · have hγ₀ : 0 < γ := hilferOrderParam_pos hμ₀ hμ₁.le hν₀
      have hγ₁ : γ < 1 := hilferOrderParam_lt_one hμ₁ hν_lt
      have hνμ_pos : 0 < ν * (1 - μ) := mul_pos hν_pos (sub_pos.mpr hμ₁)
      have hνμ_lt : ν * (1 - μ) < 1 := by nlinarith
      have hγ_eq : γ = μ + ν * (1 - μ) := hilferOrderParam_def μ ν
      have h1γ_le : 1 - γ ≤ 1 - ν * (1 - μ) := by linarith
      have h1νμ_lt : 1 - ν * (1 - μ) < 1 := sub_lt_self 1 hνμ_pos
      have hw_eq : ∀ s, ((s - a) ^ (hilferParam μ ν - 1) /
          Real.Gamma (hilferParam μ ν)) • z_a + riemannLiouvilleIntegral μ a φ s = w s :=
        fun s ↦ by symm; exact hilferNonlocalOperator_def μ ν a b c d τ lam f z s
      have hev : ∀ t ∈ Ioc a b,
          riemannLiouvilleIntegral (1 - γ) a w =ᶠ[𝓝 t]
            fun s ↦ z_a + riemannLiouvilleIntegral (1 - ν * (1 - μ)) a φ s := by
        intro t ht
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans_lt hb'⟩] with s hs
        have h := riemannLiouvilleIntegral_volterra_rhs hμ₀ hμ₁ hν₀ hν_lt z_a hφ_b'
          ⟨hs.1, hs.2.le⟩
        rwa [riemannLiouvilleIntegral_congr fun u _ ↦ (hw_eq u).symm]
      have hderiv_eq : ∀ t ∈ Ioc a b,
          riemannLiouvilleDerivGeneral γ a w t =
            riemannLiouvilleDerivGeneral (ν * (1 - μ)) a φ t := by
        intro t ht
        rw [riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hγ₀.le hγ₁,
          riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hνμ_pos.le hνμ_lt,
          riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def,
          (hev t ht).deriv_eq, deriv_const_add]
      have hφ_nu : MemWeightedContinuousOn (1 - ν * (1 - μ)) a b φ := hφ_b.mono_weight h1γ_le
      have hderiv_φ_nu : MemWeightedContinuousOn (1 - ν * (1 - μ)) a b
          (riemannLiouvilleDeriv (ν * (1 - μ)) a φ) :=
        (hderiv_mem.mono_weight h1γ_le).congr fun s _ ↦
          riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hνμ_pos.le hνμ_lt a φ s
      have hdiff_φ' : ∀ t ∈ Ioo a b,
          DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - ν * (1 - μ)) a φ) t := by
        intro t ht
        have hd : DifferentiableAt ℝ
            (unitalRiemannLiouvilleIntegral (1 - ν * (1 - μ)) a φ) t := hdiff_φ t ht
        rw [show unitalRiemannLiouvilleIntegral (1 - ν * (1 - μ)) a φ =
            riemannLiouvilleIntegral (1 - ν * (1 - μ)) a φ from
          funext fun s ↦ unitalRiemannLiouvilleIntegral_of_pos (sub_pos.mpr hνμ_lt) a φ s] at hd
        exact hd
      refine ⟨fun t ht ↦ ?_, hw_mem,
        hderiv_mem.congr fun t ht ↦ (hderiv_eq t ht).symm⟩
      rw [hilferDeriv_composite_form hμ₁ hν_pos hν₁ hw_mem ht]
      have hcongr : riemannLiouvilleIntegral (ν * (1 - μ)) a
            (riemannLiouvilleDerivGeneral γ a w) t =
          riemannLiouvilleIntegral (ν * (1 - μ)) a
            (riemannLiouvilleDeriv (ν * (1 - μ)) a φ) t :=
        riemannLiouvilleIntegral_congr fun s hs ↦ by
          rw [hderiv_eq s ⟨hs.1, hs.2.le.trans ht.2⟩,
            riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hνμ_pos.le hνμ_lt]
      rw [hcongr]
      have hftc := riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_tendsto
        hνμ_pos hνμ_lt h1νμ_lt hφ_nu hdiff_φ' hderiv_φ_nu
        (riemannLiouvilleIntegral_tendsto_zero_left hab (sub_nonneg.mpr (by linarith)) h1γ_lt
          (by linarith) hφ_b) ht
      simpa using hftc

/-- **Lemma 3.2 (, fixed-point equivalence)**: on a real Banach space $E$,
for $0 < \mu < 1$, $0 \le \nu \le 1$, $a < b$, $\tau_k \in (a, b]$, $c + d \neq A$,
$z \in C_{1 - \gamma}^\gamma([a, b]; E)$ with $\widetilde{I}_{a^+}^{1 - \gamma} z$ differentiable
on $(a, b)$, and $f(\cdot, z(\cdot)) \in C_{1 - \gamma}([a, b]; E)$, $z$ is a solution of the
Hilfer nonlocal boundary value problem if and only if $\mathcal{T} z = z$ on $(a, b]$. -/
theorem isHilferNonlocalSolution_iff_fixedPoint
    {μ ν a b c d : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {z : ℝ → E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b)
    (hτ : ∀ k, τ k ∈ Ioc a b)
    (hA : c + d ≠ nonlocalBoundaryConst μ ν a τ lam)
    (hz : MemWeightedRiemannLiouvilleSpace μ ν a b z)
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (unitalRiemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a z) t)
    (hfz : MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b (fun s ↦ f s (z s))) :
    IsHilferNonlocalSolution μ ν a b c d τ lam f z ↔
      ∀ t ∈ Ioc a b, hilferNonlocalOperator μ ν a b c d τ lam f z t = z t := by
  let f_pair : ℝ × E → E := fun p ↦ f p.1 p.2
  have hcv : IsHilferCauchySolution μ ν a b f_pair (hilferNonlocalInitVal μ ν a b c d τ lam f z) z ↔
      IsHilferVolterraSolution μ ν a b f_pair (hilferNonlocalInitVal μ ν a b c d τ lam f z) z :=
    hilfer_cauchy_iff_volterra hμ₀ hμ₁ hν₀ hν₁ hab hz hdiff hfz
  constructor
  · rintro ⟨_, hde, z_a, hlim, hbc⟩
    have hcauchy : IsHilferCauchySolution μ ν a b f_pair z_a z :=
      ⟨fun t ht ↦ hde t (Ioo_subset_Ioc_self ht), hlim⟩
    have hvolt : IsHilferVolterraSolution μ ν a b f_pair z_a z :=
      (hilfer_cauchy_iff_volterra hμ₀ hμ₁ hν₀ hν₁ hab hz hdiff hfz).mp hcauchy
    have hza : z_a = hilferNonlocalInitVal μ ν a b c d τ lam f z :=
      (nonlocal_bc_iff_initVal_eq hμ₀ hμ₁ hν₀ hν₁ hab hτ hA hfz
        (isHilferVolterraSolution_iff.mp hvolt)).mp hbc
    intro t ht
    rw [hilferNonlocalOperator_def, ← hza]
    exact (isHilferVolterraSolution_iff.mp hvolt t ht).symm
  · intro hfp
    have hvolt : IsHilferVolterraSolution μ ν a b f_pair
        (hilferNonlocalInitVal μ ν a b c d τ lam f z) z :=
      isHilferVolterraSolution_iff.mpr fun t ht ↦ (hfp t ht).symm
    obtain ⟨hde_Ioo, hlim⟩ := hcv.mpr hvolt
    have hhilf := weightedRiemannLiouville_subset_weightedHilfer hμ₀ hμ₁ hν₀ hν₁ hz
    refine ⟨hz, eqOn_Ioc_of_eqOn_Ioo_of_memWeightedContinuousOn hhilf.2 hfz hde_Ioo,
      hilferNonlocalInitVal μ ν a b c d τ lam f z, hlim, ?_⟩
    exact (nonlocal_bc_iff_initVal_eq hμ₀ hμ₁ hν₀ hν₁ hab hτ hA hfz hvolt).mpr rfl

/-- **Lemma 3.2 (, expanded integral equation)**: under the hypotheses of
`isHilferNonlocalSolution_iff_fixedPoint`, $z$ solves the Hilfer nonlocal boundary value problem
if and only if $z$ satisfies the explicit three-term Volterra–Fredholm integral equation (3.5) on
$(a, b]$. -/
theorem isHilferNonlocalSolution_iff_integralEq
    {μ ν a b c d : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {z : ℝ → E}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b)
    (hτ : ∀ k, τ k ∈ Ioc a b)
    (hA : c + d ≠ nonlocalBoundaryConst μ ν a τ lam)
    (hz : MemWeightedRiemannLiouvilleSpace μ ν a b z)
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (unitalRiemannLiouvilleIntegral (1 - hilferOrderParam μ ν) a z) t)
    (hfz : MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b (fun s ↦ f s (z s))) :
    IsHilferNonlocalSolution μ ν a b c d τ lam f z ↔
      let γ := hilferOrderParam μ ν
      let A := nonlocalBoundaryConst μ ν a τ lam
      ∀ t ∈ Ioc a b,
        z t =
          ((t - a) ^ (γ - 1) / Real.Gamma γ * (c + d - A)⁻¹) •
            (∑ k, (lam k * (Real.Gamma μ)⁻¹) •
              ∫ s in a..τ k, (τ k - s) ^ (μ - 1) • f s (z s)) -
          ((t - a) ^ (γ - 1) / Real.Gamma γ * d * (c + d - A)⁻¹ *
              (Real.Gamma (1 - γ + μ))⁻¹) •
            (∫ s in a..b, (b - s) ^ (1 - γ + μ - 1) • f s (z s)) +
          (Real.Gamma μ)⁻¹ • ∫ s in a..t, (t - s) ^ (μ - 1) • f s (z s) := by
  rw [isHilferNonlocalSolution_iff_fixedPoint hμ₀ hμ₁ hν₀ hν₁ hab hτ hA hz hdiff hfz]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · rw [← h t ht, hilferNonlocalOperator_eq_intervalIntegral hab.le ht.1.le
      fun k ↦ (hτ k).1.le]
  · rw [hilferNonlocalOperator_eq_intervalIntegral hab.le ht.1.le fun k ↦ (hτ k).1.le, ← h t ht]

end Complete

end NonlocalEquivalence

/-! ### Isometric Profile/Lift Correspondence between $C_{1 - \gamma}([a, b]; E)$ and
$C([a, b], E)$ -/

section WeightedIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous profile $w \in C([a, b], E)$ representing $z \in C_{1 - \gamma}([a, b]; E)$ via
$w(t) = (t - a)^{1 - \gamma} \bullet z(t)$ on $(a, b]$ (and $0$ outside
$C_{1 - \gamma}([a, b]; E)$). -/
noncomputable def weightedProfile (γ a b : ℝ) (z : ℝ → E) : C(Icc a b, E) := by
  classical
  exact if hz : MemWeightedContinuousOn (1 - γ) a b z then
    have hex := memWeightedContinuousOn_iff.mp hz
    ⟨Set.domRestrict (Icc a b) (Classical.choose hex), (Classical.choose_spec hex).1.domRestrict⟩
  else 0

/-- Evaluation of `weightedProfile γ a b z` on $(a, b]$ for $z \in C_{1 - \gamma}([a, b]; E)$. -/
theorem weightedProfile_apply_Ioc {γ a b t : ℝ} {z : ℝ → E}
    (hz : MemWeightedContinuousOn (1 - γ) a b z) (ht : t ∈ Ioc a b) :
    weightedProfile γ a b z ⟨t, Ioc_subset_Icc_self ht⟩ = (t - a) ^ (1 - γ) • z t := by
  classical
  simp only [weightedProfile, hz, ↓reduceDIte, ContinuousMap.coe_mk, domRestrict_apply]
  exact (Classical.choose_spec (memWeightedContinuousOn_iff.mp hz)).2 t ht

/-- Isometric norm identity $\|w\|_{C[a, b]} = \|z\|_{C_{1 - \gamma}[a, b]}$ for $a < b$ and
$z \in C_{1 - \gamma}([a, b]; E)$. -/
theorem norm_weightedProfile_eq {γ a b : ℝ} {z : ℝ → E}
    (hab : a < b) (hz : MemWeightedContinuousOn (1 - γ) a b z) :
    ‖weightedProfile γ a b z‖ = weightedContinuousNorm (1 - γ) a b z := by
  classical
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab.le⟩⟩
  have hex := memWeightedContinuousOn_iff.mp hz
  set g : ℝ → E := Classical.choose hex
  have hg : ContinuousOn g (Icc a b) := (Classical.choose_spec hex).1
  have hfg : ∀ x ∈ Ioc a b, g x = (x - a) ^ (1 - γ) • z x := (Classical.choose_spec hex).2
  rw [ContinuousMap.norm_eq_iSup_norm, weightedContinuousNorm_eq_sSup_Icc hab hg hfg]
  have hr : Set.range (fun x : Icc a b ↦ ‖weightedProfile γ a b z x‖) =
      (fun x ↦ ‖g x‖) '' Icc a b := by
    ext r
    simp only [weightedProfile, hz, ↓reduceDIte, ContinuousMap.coe_mk, domRestrict_apply,
      mem_range, mem_image, Subtype.exists]
    exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, hr⟩, fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, hr⟩⟩
  rw [← hr]; rfl

/-- Canonical lift of a continuous profile $w \in C([a, b], E)$ to $C_{1 - \gamma}([a, b]; E)$
defined by $(t - a)^{\gamma - 1} \bullet w(\min(b, t))$ for $t > a$ (when $a \le b$) and $0$
otherwise. -/
noncomputable def weightedLift (γ a b : ℝ) (w : C(Icc a b, E)) (t : ℝ) : E :=
  if h : a < t ∧ a ≤ b then
    (t - a) ^ (γ - 1) • w ⟨min b t, le_min h.2 h.1.le, min_le_left _ _⟩
  else 0

/-- Definitional unfolding of `weightedLift`. -/
theorem weightedLift_def (γ a b : ℝ) (w : C(Icc a b, E)) (t : ℝ) :
    weightedLift γ a b w t =
      if h : a < t ∧ a ≤ b then
        (t - a) ^ (γ - 1) • w ⟨min b t, le_min h.2 h.1.le, min_le_left _ _⟩
      else 0 := by rw [weightedLift]

/-- Every lifted continuous profile belongs to $C_{1 - \gamma}([a, b]; E)$. -/
theorem memWeightedContinuousOn_weightedLift (γ a b : ℝ) (w : C(Icc a b, E)) :
    MemWeightedContinuousOn (1 - γ) a b (weightedLift γ a b w) := by
  classical
  let g : ℝ → E := fun t ↦ if ht : t ∈ Icc a b then w ⟨t, ht⟩ else 0
  have hg_res : Set.domRestrict (Icc a b) g = w := by
    ext x
    simp only [domRestrict_apply, g, x.2, ↓reduceDIte]
  have hg : ContinuousOn g (Icc a b) :=
    continuousOn_iff_continuous_domRestrict.mpr (hg_res ▸ w.continuous)
  refine ⟨g, hg, fun t ht ↦ ?_⟩
  have hta : 0 < t - a := sub_pos.mpr ht.1
  have hab : a ≤ b := ht.1.le.trans ht.2
  have htcc : t ∈ Icc a b := Ioc_subset_Icc_self ht
  have hcond : a < t ∧ a ≤ b := ⟨ht.1, hab⟩
  have hmin : (⟨min b t, le_min hcond.2 hcond.1.le, min_le_left _ _⟩ : Icc a b) = ⟨t, htcc⟩ :=
    Subtype.ext (min_eq_right ht.2)
  rw [weightedLift]
  simp only [hcond, and_self, ↓reduceDIte, hmin, g, htcc, smul_smul, ← Real.rpow_add hta,
    show (1 - γ) + (γ - 1) = 0 by ring, Real.rpow_zero, one_smul]

/-- Left-inverse property `weightedProfile γ a b (weightedLift γ a b w) = w` for $a < b$. -/
theorem weightedProfile_weightedLift {γ a b : ℝ} (hab : a < b) (w : C(Icc a b, E)) :
    weightedProfile γ a b (weightedLift γ a b w) = w := by
  have hlift := memWeightedContinuousOn_weightedLift γ a b w
  have hIoc : ∀ (t : ℝ) (ht : t ∈ Ioc a b),
      weightedProfile γ a b (weightedLift γ a b w) ⟨t, Ioc_subset_Icc_self ht⟩ =
        w ⟨t, Ioc_subset_Icc_self ht⟩ := by
    intro t ht
    have hta : 0 < t - a := sub_pos.mpr ht.1
    have hcond : a < t ∧ a ≤ b := ⟨ht.1, hab.le⟩
    have hmin : (⟨min b t, le_min hcond.2 hcond.1.le, min_le_left _ _⟩ : Icc a b) =
        ⟨t, Ioc_subset_Icc_self ht⟩ :=
      Subtype.ext (min_eq_right ht.2)
    rw [weightedProfile_apply_Ioc hlift ht, weightedLift]
    simp only [hcond, and_self, ↓reduceDIte, hmin, smul_smul, ← Real.rpow_add hta,
      show (1 - γ) + (γ - 1) = 0 by ring, Real.rpow_zero, one_smul]
  ext x
  rcases x.2.1.eq_or_lt with ha | hax
  · have hx : x = ⟨a, le_rfl, hab.le⟩ := Subtype.ext ha.symm
    subst hx
    let ι : ℝ → Icc a b :=
      fun t ↦ ⟨max a (min b t), le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    have hι_lim : Tendsto ι (𝓝[>] a) (𝓝 ⟨a, le_rfl, hab.le⟩) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun t : ℝ ↦ max a (min b t)) (𝓝 a) (𝓝 (max a (min b a))) :=
        (continuous_const.max (continuous_const.min continuous_id)).continuousAt
      have hmax : max a (min b a) = a := by
        rw [min_eq_right hab.le, max_self]
      rw [hmax] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hev : (fun t ↦ weightedProfile γ a b (weightedLift γ a b w) (ι t)) =ᶠ[𝓝[>] a]
        fun t ↦ w (ι t) := by
      filter_upwards [Ioc_mem_nhdsGT hab] with t ht
      have hιt : ι t = ⟨t, Ioc_subset_Icc_self ht⟩ :=
        Subtype.ext (by simp [ι, min_eq_right ht.2, max_eq_right ht.1.le])
      rw [hιt]
      exact hIoc t ht
    exact tendsto_nhds_unique
      (((weightedProfile γ a b (weightedLift γ a b w)).continuous.continuousAt.tendsto).comp hι_lim)
      (((w.continuous.continuousAt.tendsto).comp hι_lim).congr' hev.symm)
  · exact hIoc x.1 ⟨hax, x.2.2⟩

/-- Pointwise right-inverse property on $(a, b]$: for $z \in C_{1 - \gamma}([a, b]; E)$,
`weightedLift γ a b (weightedProfile γ a b z)` agrees with $z$ on $(a, b]$. -/
theorem weightedLift_weightedProfile_eqOn {γ a b : ℝ} {z : ℝ → E}
    (hz : MemWeightedContinuousOn (1 - γ) a b z) :
    EqOn (weightedLift γ a b (weightedProfile γ a b z)) z (Ioc a b) := by
  intro t ht
  have hta : 0 < t - a := sub_pos.mpr ht.1
  have hcond : a < t ∧ a ≤ b := ⟨ht.1, ht.1.le.trans ht.2⟩
  have hmin : (⟨min b t, le_min hcond.2 hcond.1.le, min_le_left _ _⟩ : Icc a b) =
      ⟨t, Ioc_subset_Icc_self ht⟩ :=
    Subtype.ext (min_eq_right ht.2)
  rw [weightedLift]
  simp only [hcond, and_self, ↓reduceDIte, hmin]
  rw [weightedProfile_apply_Ioc hz ht, smul_smul, ← Real.rpow_add hta,
    sub_add_sub_cancel, sub_self, Real.rpow_zero, one_smul]

/-- Isometric norm preservation for `weightedLift` when $a < b$:
$\|\mathrm{weightedLift}_{\gamma, a, b}(w)\|_{C_{1 - \gamma}[a, b]} = \|w\|_{C[a, b]}$. -/
theorem norm_weightedLift_eq {γ a b : ℝ} (hab : a < b) (w : C(Icc a b, E)) :
    weightedContinuousNorm (1 - γ) a b (weightedLift γ a b w) = ‖w‖ := by
  rw [← norm_weightedProfile_eq hab (memWeightedContinuousOn_weightedLift γ a b w),
    weightedProfile_weightedLift hab]

end WeightedIsometry

end Papers.arxiv_1909_13679
