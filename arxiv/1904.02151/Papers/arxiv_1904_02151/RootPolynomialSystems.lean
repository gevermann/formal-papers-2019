module

public import Papers.arxiv_1904_02151.Defs
public import PaperLib.Analysis.Polynomial.RootEvolution
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.AnharmonicOscillator

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Solvable Dynamical Systems in the Plane with Polynomial Interactions", arXiv:1904.02151
   (v1), https://arxiv.org/abs/1904.02151. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Root-Evolution Polynomial Systems and Example 1 (`arXiv:1904.02151v1`, Sections 1–2)

Formalization of Sections 1 and 2 of Calogero and Payandeh (*Solvable Dynamical Systems in the
Plane with Polynomial Interactions*, `arXiv:1904.02151v1`):

1. General $N$-root time-dependent monic polynomial and root-velocity identity (Eqs. 1–2).
2. Degree-$2$ specialization, quadratic root equation, and general forward/backward ODE reductions
   (Eqs. 3–7).
3. Bivariate diagonal divisibility and polynomiality sufficiency (Eqs. 8–10).
4. Parameter rescaling normalizing $(a, b) \in \mathbb{C}^\times \times \mathbb{C}^\times$
   to $(1, 1)$ across Examples 1–4 (Remark 1.1).
5. Example 1 reduction to the auxiliary anharmonic system, second-order anharmonic oscillator,
   explicit Jacobi elliptic `sn` solution, Remark 2.1 modulus quadratic, and non-degeneracy witness.
-/

public section

noncomputable section

namespace Papers.arxiv_1904_02151

open Complex Filter JacobiElliptic Set TauCeti.Real Topology

/-! ### Section 1.1: General `N`-Root Polynomial and Root-Velocity Identity (Eqs. 1–2) -/

/-- Paper-indexed monic polynomial `p_N(z) = z^N + ∑_{m=0}^{N-1} y_m z^{N-1-m}` (`\label{PolN}`). -/
@[expose] def paperMonicPoly {𝕜 : Type*} [CommRing 𝕜] (N : ℕ) (y : ℕ → 𝕜) : Polynomial 𝕜 :=
  Polynomial.X ^ N + ∑ m ∈ Finset.range N, Polynomial.C (y m) * Polynomial.X ^ (N - 1 - m)

theorem paperMonicPoly_def {𝕜 : Type*} [CommRing 𝕜] (N : ℕ) (y : ℕ → 𝕜) :
    paperMonicPoly N y =
      Polynomial.X ^ N + ∑ m ∈ Finset.range N, Polynomial.C (y m) * Polynomial.X ^ (N - 1 - m) :=
  rfl

@[simp]
theorem paperMonicPoly_eval {𝕜 : Type*} [CommRing 𝕜] (N : ℕ) (y : ℕ → 𝕜) (z : 𝕜) :
    (paperMonicPoly N y).eval z = z ^ N + ∑ m ∈ Finset.range N, y m * z ^ (N - 1 - m) := by
  simp [paperMonicPoly, Polynomial.eval_finsetSum]

@[simp]
theorem paperMonicPoly_coeff_lt {𝕜 : Type*} [CommRing 𝕜] (N : ℕ) (y : ℕ → 𝕜)
    {k : ℕ} (hk : k < N) : (paperMonicPoly N y).coeff k = y (N - 1 - k) := by
  rw [paperMonicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk.ne'), zero_add]
  change (Polynomial.lcoeff 𝕜 k)
    (∑ m ∈ Finset.range N, Polynomial.C (y m) * Polynomial.X ^ (N - 1 - m)) = y (N - 1 - k)
  rw [map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (N - 1 - k)]
  · have hsub : N - 1 - (N - 1 - k) = k := by omega
    simp [hsub]
  · intro m hm _
    rw [Finset.mem_range] at hm
    have hneq : N - 1 - m ≠ k := by omega
    rw [ite_eq_right_iff]; intro h; exact absurd h.symm hneq
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma eval_prod_X_sub_C_eq {𝕜 : Type*} [CommRing 𝕜] {N : ℕ} (x : Fin N → 𝕜) (z : 𝕜) :
    (∏ n : Fin N, (Polynomial.X - Polynomial.C (x n))).eval z =
      z ^ N + ∑ k ∈ Finset.range N,
        (∏ n : Fin N, (Polynomial.X - Polynomial.C (x n))).coeff k * z ^ k := by
  nontriviality 𝕜
  have hmon : (∏ n : Fin N, (Polynomial.X - Polynomial.C (x n))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun n _ ↦ Polynomial.monic_X_sub_C (x n)
  have hdeg : (∏ n : Fin N, (Polynomial.X - Polynomial.C (x n))).natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun n _ ↦ Polynomial.monic_X_sub_C (x n)]; simp
  conv_lhs =>
    rw [Polynomial.as_sum_range' (∏ n : Fin N, (Polynomial.X - Polynomial.C (x n))) (N + 1)
      (by omega), Finset.sum_range_succ, Polynomial.eval_add, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial]
  have htop : (∏ n : Fin N, (Polynomial.X - Polynomial.C (x n))).coeff N = 1 := by
    simpa [hdeg] using hmon.coeff_natDegree
  rw [htop, one_mul, add_comm]; simp [Polynomial.eval_monomial]

/-- Pointwise evaluation identity `z^N + ∑_{m=0}^{N-1} y_m z^{N-1-m} = ∏_n (z - x_n)`
(`main.tex` Eq. 1, `\label{PolN}`). -/
theorem paperMonicPoly_eval_eq_prod {𝕜 : Type*} [CommRing 𝕜] {N : ℕ}
    (x : Fin N → 𝕜) (y : ℕ → 𝕜)
    (hy : ∀ m < N, y m = (∏ n : Fin N, (Polynomial.X - Polynomial.C (x n))).coeff (N - 1 - m))
    (z : 𝕜) :
    z ^ N + ∑ m ∈ Finset.range N, y m * z ^ (N - 1 - m) = ∏ n : Fin N, (z - x n) := by
  have hprod : ∏ n : Fin N, (z - x n) =
      (∏ n : Fin N, (Polynomial.X - Polynomial.C (x n))).eval z := by simp [Polynomial.eval_prod]
  rw [hprod, eval_prod_X_sub_C_eq x z]; congr 1
  rw [← Finset.sum_range_reflect (fun m ↦ y m * z ^ (N - 1 - m)) N]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hsub : N - 1 - (N - 1 - k) = k := by omega
  rw [hy (N - 1 - k) (by omega), hsub]

/-- Characterization of Eq. (1) (`\label{PolN}`) over an infinite field. -/
theorem paperMonicPoly_eval_eq_prod_iff {𝕜 : Type*} [Field 𝕜] [Infinite 𝕜] {N : ℕ}
    (x : Fin N → 𝕜) (y : ℕ → 𝕜) :
    (∀ z : 𝕜, z ^ N + ∑ m ∈ Finset.range N, y m * z ^ (N - 1 - m) = ∏ n : Fin N, (z - x n)) ↔
      ∀ m < N, y m = (∏ n : Fin N, (Polynomial.X - Polynomial.C (x n))).coeff (N - 1 - m) := by
  constructor
  · intro hz m hm
    have hpoly : paperMonicPoly N y = ∏ n : Fin N, (Polynomial.X - Polynomial.C (x n)) := by
      apply Polynomial.funext; intro z; simpa [Polynomial.eval_prod] using hz z
    have hsub : N - 1 - (N - 1 - m) = m := by omega
    have hcoeff := paperMonicPoly_coeff_lt N y (k := N - 1 - m) (by omega)
    rw [hsub, hpoly] at hcoeff; exact hcoeff.symm
  · exact paperMonicPoly_eval_eq_prod x y

/-- Root-velocity identity
`\dot{x}_n = -[∏_{ℓ ≠ n} (x_n - x_ℓ)]⁻¹ ∑_{m=0}^{N-1} \dot{y}_m x_n^{N-1-m}`
(`main.tex` Eq. 2, `\label{xnymdot}`), instantiating
`PaperLib.Polynomial.hasDerivAt_root_eq_of_ne`. -/
theorem hasDerivAt_root_eq_paper {N : ℕ} {x : Fin N → ℝ → ℂ} {x' : Fin N → ℂ}
    {y : ℕ → ℝ → ℂ} {y' : ℕ → ℂ} {t : ℝ}
    (hx : ∀ l, HasDerivAt (x l) (x' l) t) (hy : ∀ m < N, HasDerivAt (y m) (y' m) t)
    (hpol : ∀ᶠ s in 𝓝 t, ∀ z : ℂ,
      z ^ N + ∑ m ∈ Finset.range N, y m s * z ^ (N - 1 - m) = ∏ l : Fin N, (z - x l s))
    {n : Fin N} (hne : ∀ l, l ≠ n → x n t ≠ x l t) :
    x' n = -(∏ l ∈ Finset.univ.erase n, (x n t - x l t))⁻¹ *
      ∑ m ∈ Finset.range N, y' m * x n t ^ (N - 1 - m) := by
  let yRev : ℕ → ℝ → ℂ := fun k s ↦ if k < N then y (N - 1 - k) s else 0
  let yRev' : ℕ → ℂ := fun k ↦ if k < N then y' (N - 1 - k) else 0
  have hyRev : ∀ k < N, HasDerivAt (yRev k) (yRev' k) t := fun k hk ↦ by
    simpa [yRev, yRev', hk] using hy (N - 1 - k) (by omega)
  have hcoeff : ∀ k < N, ∀ᶠ s in 𝓝 t,
      yRev k s = (∏ l : Fin N, (Polynomial.X - Polynomial.C (x l s))).coeff k := by
    intro k hk; filter_upwards [hpol] with s hs
    have hvieta := (paperMonicPoly_eval_eq_prod_iff (fun l ↦ x l s) (fun m ↦ y m s)).mp hs
      (N - 1 - k) (by omega)
    have hsub : N - 1 - (N - 1 - k) = k := by omega
    simpa [yRev, hk, hsub] using hvieta
  rw [Polynomial.hasDerivAt_root_eq_of_ne hx hyRev hcoeff hne]; congr 1
  have hsum : ∑ k ∈ Finset.range N, yRev' k * x n t ^ k =
      ∑ k ∈ Finset.range N, y' (N - 1 - k) * x n t ^ (N - 1 - (N - 1 - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : N - 1 - (N - 1 - k) = k := by omega
    simp [yRev', hk, hsub]
  rw [hsum, Finset.sum_range_reflect (fun m ↦ y' m * x n t ^ (N - 1 - m)) N]

/-! ### Section 1.2: Degree-2 Specialization and General ODE Reductions (Eqs. 3–7) -/

/-- Quadratic monic polynomial factorization `z^2 + y_1 z + y_2 = (z - x_1)(z - x_2)` via
`vietaQuadraticMap` (`main.tex` Eqs. 6–7, `\label{y12Ex1}`–`\label{p2zt}`). -/
theorem vietaQuadraticMap_poly_eq {𝕜 : Type*} [CommRing 𝕜] (x : Fin 2 → 𝕜) (z : 𝕜) :
    z ^ 2 + vietaQuadraticMap x 0 * z + vietaQuadraticMap x 1 = (z - x 0) * (z - x 1) := by
  simp only [vietaQuadraticMap_zero, vietaQuadraticMap_one]; ring

/-- Degree-2 specialization of the root-velocity identity
(`main.tex` Eq. 3, `\label{xnymdot12}`). -/
theorem hasDerivAt_quadraticRoot_paper {x y : ℝ → Fin 2 → ℂ} {x' y' : Fin 2 → ℂ} {t : ℝ}
    (hx : ∀ n, HasDerivAt (fun s ↦ x s n) (x' n) t)
    (hy : ∀ m, HasDerivAt (fun s ↦ y s m) (y' m) t)
    (hpol : ∀ᶠ s in 𝓝 t, ∀ z : ℂ, z ^ 2 + y s 0 * z + y s 1 = (z - x s 0) * (z - x s 1))
    (hne : x t 0 ≠ x t 1) :
    ∀ n : Fin 2, x' n = (-1 : ℂ) ^ ((n : ℕ) + 1) * (x t n * y' 0 + y' 1) / (x t 0 - x t 1) := by
  have h₁ : ∀ᶠ s in 𝓝 t, y s 0 = -(x s 0 + x s 1) := by
    filter_upwards [hpol] with s hs; linear_combination hs 1 - hs 0
  have h₂ : ∀ᶠ s in 𝓝 t, y s 1 = x s 0 * x s 1 := by
    filter_upwards [hpol] with s hs; linear_combination hs 0
  obtain ⟨hx0, hx1⟩ := Polynomial.hasDerivAt_quadraticRoot_eq
    (hx 0) (hx 1) (hy 0) (hy 1) h₁ h₂ hne
  intro n; fin_cases n <;> simp [hx0, hx1]

/-- General auxiliary coefficient vector field `(y_1, y_2) ↦ (f_1(y_1, y_2), f_2(y_1, y_2))`
(`main.tex` Eq. 4, `\label{ymdot12}`). -/
@[expose] def auxGeneralVec (f₁ f₂ : ℂ → ℂ → ℂ) (y : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![f₁ (y 0) (y 1), f₂ (y 0) (y 1)]

theorem auxGeneralVec_def (f₁ f₂ : ℂ → ℂ → ℂ) (y : Fin 2 → ℂ) :
    auxGeneralVec f₁ f₂ y = ![f₁ (y 0) (y 1), f₂ (y 0) (y 1)] := rfl

@[simp] theorem auxGeneralVec_zero (f₁ f₂ : ℂ → ℂ → ℂ) (y : Fin 2 → ℂ) :
    auxGeneralVec f₁ f₂ y 0 = f₁ (y 0) (y 1) := rfl

@[simp] theorem auxGeneralVec_one (f₁ f₂ : ℂ → ℂ → ℂ) (y : Fin 2 → ℂ) :
    auxGeneralVec f₁ f₂ y 1 = f₂ (y 0) (y 1) := rfl

/-- Solution predicate on `s : Set ℝ` for the general auxiliary system (`\label{ymdot12}`). -/
def IsAuxGeneralSolOn (f₁ f₂ : ℂ → ℂ → ℂ) (y : ℝ → Fin 2 → ℂ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt y (auxGeneralVec f₁ f₂ (y t)) t

@[simp] theorem isAuxGeneralSolOn_iff (f₁ f₂ : ℂ → ℂ → ℂ) (y : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsAuxGeneralSolOn f₁ f₂ y s ↔ ∀ t ∈ s, HasDerivAt y (auxGeneralVec f₁ f₂ (y t)) t := Iff.rfl

/-- General root-evolution vector field (`main.tex` Eq. 5, `\label{xndot12}`). -/
@[expose] def rootGeneralVec (f₁ f₂ : ℂ → ℂ → ℂ) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-(x 0 * f₁ (-(x 0 + x 1)) (x 0 * x 1) + f₂ (-(x 0 + x 1)) (x 0 * x 1)) / (x 0 - x 1),
    (x 1 * f₁ (-(x 0 + x 1)) (x 0 * x 1) + f₂ (-(x 0 + x 1)) (x 0 * x 1)) / (x 0 - x 1)]

theorem rootGeneralVec_def (f₁ f₂ : ℂ → ℂ → ℂ) (x : Fin 2 → ℂ) :
    rootGeneralVec f₁ f₂ x =
      ![-(x 0 * f₁ (-(x 0 + x 1)) (x 0 * x 1) + f₂ (-(x 0 + x 1)) (x 0 * x 1)) / (x 0 - x 1),
        (x 1 * f₁ (-(x 0 + x 1)) (x 0 * x 1) + f₂ (-(x 0 + x 1)) (x 0 * x 1)) / (x 0 - x 1)] := rfl

@[simp] theorem rootGeneralVec_zero (f₁ f₂ : ℂ → ℂ → ℂ) (x : Fin 2 → ℂ) :
    rootGeneralVec f₁ f₂ x 0 =
      -(x 0 * f₁ (-(x 0 + x 1)) (x 0 * x 1) + f₂ (-(x 0 + x 1)) (x 0 * x 1)) / (x 0 - x 1) := rfl

@[simp] theorem rootGeneralVec_one (f₁ f₂ : ℂ → ℂ → ℂ) (x : Fin 2 → ℂ) :
    rootGeneralVec f₁ f₂ x 1 =
      (x 1 * f₁ (-(x 0 + x 1)) (x 0 * x 1) + f₂ (-(x 0 + x 1)) (x 0 * x 1)) / (x 0 - x 1) := rfl

/-- Solution predicate on `s : Set ℝ` for the general root-evolution ODE (`\label{xndot12}`). -/
def IsRootGeneralSolOn (f₁ f₂ : ℂ → ℂ → ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (rootGeneralVec f₁ f₂ (x t)) t

@[simp] theorem isRootGeneralSolOn_iff (f₁ f₂ : ℂ → ℂ → ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsRootGeneralSolOn f₁ f₂ x s ↔ ∀ t ∈ s, HasDerivAt x (rootGeneralVec f₁ f₂ (x t)) t := Iff.rfl

/-- Forward general ODE reduction (`IsAuxGeneralSolOn → IsRootGeneralSolOn`) on an open set `s`
for distinct differentiable roots `x_1, x_2` of `z^2 + y_1 z + y_2 = 0`. -/
theorem isRootGeneralSolOn_of_isAuxGeneralSolOn {f₁ f₂ : ℂ → ℂ → ℂ} {y x : ℝ → Fin 2 → ℂ}
    {s : Set ℝ} (hs : IsOpen s) (hy : IsAuxGeneralSolOn f₁ f₂ y s)
    (hx₀ : ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ x τ 0) t)
    (hroot : ∀ t ∈ s, x t 0 ^ 2 + y t 0 * x t 0 + y t 1 = 0)
    (hsum : ∀ t ∈ s, x t 0 + x t 1 = -y t 0) (hne : ∀ t ∈ s, x t 0 ≠ x t 1) :
    IsRootGeneralSolOn f₁ f₂ x s := by
  intro t ht
  have hy_pi := hasDerivAt_pi.mp (hy t ht)
  have hy₁ : HasDerivAt (fun τ ↦ y τ 0) (f₁ (y t 0) (y t 1)) t := by simpa using hy_pi 0
  have hy₂ : HasDerivAt (fun τ ↦ y τ 1) (f₂ (y t 0) (y t 1)) t := by simpa using hy_pi 1
  have hnhds : s ∈ 𝓝 t := hs.mem_nhds ht
  have hx₂_ev : ∀ᶠ τ in 𝓝 t, x τ 1 = -y τ 0 - x τ 0 :=
    Filter.Eventually.mono hnhds fun τ hτ ↦ by have := hsum τ hτ; linear_combination this
  obtain ⟨hprod_ev, hdx₀, hdx₁⟩ := Polynomial.hasDerivAt_of_quadraticRoot_eq_zero hy₁ hy₂
    (hx₀ t ht) (Filter.Eventually.mono hnhds fun τ hτ ↦ hroot τ hτ) hx₂_ev (hne t ht)
  have hy0_eq : y t 0 = -(x t 0 + x t 1) := by linear_combination hsum t ht
  have hy1_eq : y t 1 = x t 0 * x t 1 := hprod_ev.self_of_nhds
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  exact ⟨by simpa [hy0_eq, hy1_eq] using hdx₀, by simpa [hy0_eq, hy1_eq] using hdx₁⟩

/-- Backward general ODE reduction (`IsRootGeneralSolOn → IsAuxGeneralSolOn`) via
`vietaQuadraticMap`. -/
theorem isAuxGeneralSolOn_of_isRootGeneralSolOn {f₁ f₂ : ℂ → ℂ → ℂ} {x : ℝ → Fin 2 → ℂ}
    {s : Set ℝ} (hx : IsRootGeneralSolOn f₁ f₂ x s) (hne : ∀ t ∈ s, x t 0 ≠ x t 1) :
    IsAuxGeneralSolOn f₁ f₂ (vietaQuadraticMap ∘ x) s := by
  intro t ht
  have hx_pi := hasDerivAt_pi.mp (hx t ht)
  obtain ⟨hy₀, hy₁⟩ := Polynomial.hasDerivAt_vieta_of_quadraticRoot_ode
    (x₁ := fun τ ↦ x τ 0) (x₂ := fun τ ↦ x τ 1) (hx_pi 0) (hx_pi 1) (hne t ht)
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  exact ⟨by simpa using hy₀, by simpa using hy₁⟩

/-! ### Section 1.3: Diagonal Divisibility and Polynomiality Sufficiency (Eqs. 8–10) -/

/-- Polynomiality of the root-evolution vector field under the diagonal condition
`x * f_1(-2x, x^2) + f_2(-2x, x^2) =
  0` (`main.tex` Eqs. 8–10, `\label{Cond1}`–`\label{xndotPol}`). -/
theorem polynomiality_of_diag_cond (f₁ f₂ : MvPolynomial (Fin 2) ℂ)
    (hdiag : ∀ x : ℂ,
      x * MvPolynomial.eval ![-2 * x, x ^ 2] f₁ + MvPolynomial.eval ![-2 * x, x ^ 2] f₂ = 0) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) ℂ,
      ∀ {x : Fin 2 → ℂ}, x 0 ≠ x 1 → ∀ n : Fin 2,
        rootGeneralVec (fun y₁ y₂ ↦ MvPolynomial.eval ![y₁, y₂] f₁)
          (fun y₁ y₂ ↦ MvPolynomial.eval ![y₁, y₂] f₂) x n = MvPolynomial.eval x (P n) := by
  obtain ⟨P, hP⟩ := Polynomial.exists_poly_quotient_of_diag_eq_zero_eval f₁ f₂ hdiag
  refine ⟨P, fun {x} hne n ↦ ?_⟩
  have hxvec : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  fin_cases n
  · dsimp; simpa [hxvec] using hP hne 0
  · dsimp; simpa [hxvec] using hP hne 1

/-- Any solution of `IsRootGeneralSolOn` under Eq. (8) (`\label{Cond1}`) satisfies a polynomial
ODE system `ẋ_n = P^{(n)}(x_1, x_2)` (`main.tex` Eq. 10, `\label{xndotPol}`). -/
theorem isPolyODE_of_diag_cond {f₁ f₂ : MvPolynomial (Fin 2) ℂ}
    (hdiag : ∀ x : ℂ,
      x * MvPolynomial.eval ![-2 * x, x ^ 2] f₁ + MvPolynomial.eval ![-2 * x, x ^ 2] f₂ = 0) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) ℂ,
      ∀ {x : ℝ → Fin 2 → ℂ} {s : Set ℝ},
        IsRootGeneralSolOn (fun y₁ y₂ ↦ MvPolynomial.eval ![y₁, y₂] f₁)
          (fun y₁ y₂ ↦ MvPolynomial.eval ![y₁, y₂] f₂) x s →
        (∀ t ∈ s, x t 0 ≠ x t 1) →
        ∀ t ∈ s, HasDerivAt x (fun n ↦ MvPolynomial.eval (x t) (P n)) t := by
  obtain ⟨P, hP⟩ := polynomiality_of_diag_cond f₁ f₂ hdiag
  refine ⟨P, fun {x} {s} hx hne t ht ↦ ?_⟩
  have hvec : rootGeneralVec (fun y₁ y₂ ↦ MvPolynomial.eval ![y₁, y₂] f₁)
      (fun y₁ y₂ ↦ MvPolynomial.eval ![y₁, y₂] f₂) (x t) =
      fun n ↦ MvPolynomial.eval (x t) (P n) := funext fun n ↦ hP (hne t ht) n
  exact hvec ▸ hx t ht

/-! ### Section 1.4: Parameter Rescaling Across Examples 1–4 (Remark 1.1) -/

/-- Complex-time solution predicate for Example 1. -/
def IsExample1ComplexSolOn (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) : Prop :=
  ∀ t ∈ S, HasDerivAt x (example1Vec a b (x t)) t

@[simp] theorem isExample1ComplexSolOn_iff (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) :
    IsExample1ComplexSolOn a b x S ↔ ∀ t ∈ S, HasDerivAt x (example1Vec a b (x t)) t := Iff.rfl

/-- Complex-time solution predicate for Example 2. -/
def IsExample2ComplexSolOn (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) : Prop :=
  ∀ t ∈ S, HasDerivAt x (example2Vec a b (x t)) t

@[simp] theorem isExample2ComplexSolOn_iff (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) :
    IsExample2ComplexSolOn a b x S ↔ ∀ t ∈ S, HasDerivAt x (example2Vec a b (x t)) t := Iff.rfl

/-- Complex-time solution predicate for Example 3. -/
def IsExample3ComplexSolOn (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) : Prop :=
  ∀ t ∈ S, HasDerivAt x (example3Vec a b (x t)) t

@[simp] theorem isExample3ComplexSolOn_iff (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) :
    IsExample3ComplexSolOn a b x S ↔ ∀ t ∈ S, HasDerivAt x (example3Vec a b (x t)) t := Iff.rfl

/-- Complex-time solution predicate for Example 4. -/
def IsExample4ComplexSolOn (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) : Prop :=
  ∀ t ∈ S, HasDerivAt x (example4Vec a b (x t)) t

@[simp] theorem isExample4ComplexSolOn_iff (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) :
    IsExample4ComplexSolOn a b x S ↔ ∀ t ∈ S, HasDerivAt x (example4Vec a b (x t)) t := Iff.rfl

theorem example1Vec_rescale (α : ℂ) {β : ℂ} (hβ : β ≠ 0) (a b : ℂ) (x : Fin 2 → ℂ) :
    (α * β) • example1Vec a b x = example1Vec (α * β * a) (α * β⁻¹ * b) (β • x) := by
  ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> field_simp [hβ]

theorem example2Vec_rescale (α : ℂ) {β : ℂ} (hβ : β ≠ 0) (a b : ℂ) (x : Fin 2 → ℂ) :
    (α * β) • example2Vec a b x = example2Vec (α * β * a) (α * β⁻¹ * b) (β • x) := by
  ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> field_simp [hβ]

theorem example3Vec_rescale (α : ℂ) {β : ℂ} (hβ : β ≠ 0) (a b : ℂ) (x : Fin 2 → ℂ) :
    (α * β) • example3Vec a b x = example3Vec (α * a) (α * β⁻¹ ^ 3 * b) (β • x) := by
  ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> field_simp [hβ]

theorem example4Vec_rescale (α : ℂ) {β : ℂ} (hβ : β ≠ 0) (a b : ℂ) (x : Fin 2 → ℂ) :
    (α * β) • example4Vec a b x = example4Vec (α * a) (α * β⁻¹ ^ 2 * b) (β • x) := by
  ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> field_simp [hβ]

private lemma complex_ode_rescale_iff {F G : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hFG : ∀ u : Fin 2 → ℂ, (α * β) • F u = G (β • u)) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) :
    (∀ w ∈ S, HasDerivAt x (F (x w)) w) ↔
      ∀ t ∈ {t : ℂ | α * t ∈ S},
        HasDerivAt (fun τ ↦ β • x (α * τ)) (G (β • x (α * t))) t := by
  constructor
  · intro hx t ht
    have harg : HasDerivAt (fun τ : ℂ ↦ α * τ) α t := by simpa using (hasDerivAt_id t).const_mul α
    refine ((hx (α * t) ht).scomp t harg).const_smul β |>.congr_deriv ?_
    rw [smul_smul, mul_comm β α, hFG (x (α * t))]
  · intro hy w hw
    have hw' : α⁻¹ * w ∈ {t : ℂ | α * t ∈ S} := by simp [mul_inv_cancel_left₀ hα, hw]
    have harg : HasDerivAt (fun τ : ℂ ↦ α⁻¹ * τ) α⁻¹ w := by
      simpa using (hasDerivAt_id w).const_mul α⁻¹
    have hsmul := ((hy (α⁻¹ * w) hw').scomp w harg).const_smul β⁻¹
    have hfun : (β⁻¹ • (fun τ ↦ β • x (α * τ)) ∘ fun τ ↦ α⁻¹ * τ) = x := by
      ext τ i; simp [mul_inv_cancel_left₀ hα, inv_mul_cancel_left₀ hβ]
    rw [hfun] at hsmul
    refine hsmul.congr_deriv ?_
    rw [mul_inv_cancel_left₀ hα, ← hFG (x w), smul_smul, smul_smul]
    have hunit : β⁻¹ * α⁻¹ * (α * β) = 1 := by field_simp [hα, hβ]
    rw [hunit, one_smul]

/-- Rescaling transport for Example 1 (`t ↦ α * t`, `x ↦ β • x`). -/
theorem example1_rescale_transport {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) :
    IsExample1ComplexSolOn a b x S ↔ IsExample1ComplexSolOn (α * β * a) (α * β⁻¹ * b)
      (fun t ↦ β • x (α * t)) {t : ℂ | α * t ∈ S} :=
  complex_ode_rescale_iff hα hβ (example1Vec_rescale α hβ a b) x S

/-- Rescaling transport for Example 2 (`t ↦ α * t`, `x ↦ β • x`). -/
theorem example2_rescale_transport {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) :
    IsExample2ComplexSolOn a b x S ↔ IsExample2ComplexSolOn (α * β * a) (α * β⁻¹ * b)
      (fun t ↦ β • x (α * t)) {t : ℂ | α * t ∈ S} :=
  complex_ode_rescale_iff hα hβ (example2Vec_rescale α hβ a b) x S

/-- Rescaling transport for Example 3 (`t ↦ α * t`, `x ↦ β • x`). -/
theorem example3_rescale_transport {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) :
    IsExample3ComplexSolOn a b x S ↔ IsExample3ComplexSolOn (α * a) (α * β⁻¹ ^ 3 * b)
      (fun t ↦ β • x (α * t)) {t : ℂ | α * t ∈ S} :=
  complex_ode_rescale_iff hα hβ (example3Vec_rescale α hβ a b) x S

/-- Rescaling transport for Example 4 (`t ↦ α * t`, `x ↦ β • x`). -/
theorem example4_rescale_transport {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (a b : ℂ) (x : ℂ → Fin 2 → ℂ) (S : Set ℂ) :
    IsExample4ComplexSolOn a b x S ↔ IsExample4ComplexSolOn (α * a) (α * β⁻¹ ^ 2 * b)
      (fun t ↦ β • x (α * t)) {t : ℂ | α * t ∈ S} :=
  complex_ode_rescale_iff hα hβ (example4Vec_rescale α hβ a b) x S

private lemma exists_complex_sq_eq {w : ℂ} (hw : w ≠ 0) : ∃ r : ℂ, r ≠ 0 ∧ r ^ 2 = w := by
  refine ⟨Complex.exp (Complex.log w / 2), Complex.exp_ne_zero _, ?_⟩
  rw [← Complex.exp_nat_mul]; simpa [mul_div_cancel₀ _ (two_ne_zero' ℂ)] using Complex.exp_log hw

private lemma exists_complex_cube_eq {w : ℂ} (hw : w ≠ 0) : ∃ r : ℂ, r ≠ 0 ∧ r ^ 3 = w := by
  refine ⟨Complex.exp (Complex.log w / 3), Complex.exp_ne_zero _, ?_⟩
  rw [← Complex.exp_nat_mul]
  simpa [mul_div_cancel₀ _ (three_ne_zero' ℂ)] using Complex.exp_log hw

private lemma exists_rescale_quad_pair {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β * a = 1 ∧ α * β⁻¹ * b = 1 := by
  obtain ⟨α, hα, hα2⟩ := exists_complex_sq_eq (inv_ne_zero (mul_ne_zero ha hb))
  let β : ℂ := (α * a)⁻¹
  have hβ : β ≠ 0 := inv_ne_zero (mul_ne_zero hα ha)
  have h1 : α * β * a = 1 := by dsimp [β]; field_simp [hα, ha]
  have h2 : α * β⁻¹ * b = 1 := by
    dsimp [β]; rw [inv_inv]
    calc α * (α * a) * b = α ^ 2 * (a * b) := by ring
      _ = (a * b)⁻¹ * (a * b) := by rw [hα2]
      _ = 1 := inv_mul_cancel₀ (mul_ne_zero ha hb)
  exact ⟨α, β, hα, hβ, h1, h2⟩

/-- Remark 1.1 normalization of arbitrary nonzero `(a, b)` to `(1, 1)` for **Example 1**. -/
theorem example1_rescale_to_unit {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β * a = 1 ∧ α * β⁻¹ * b = 1 ∧
      ∀ (x : ℂ → Fin 2 → ℂ) (S : Set ℂ), IsExample1ComplexSolOn a b x S ↔
        IsExample1ComplexSolOn 1 1 (fun t ↦ β • x (α * t)) {t : ℂ | α * t ∈ S} := by
  obtain ⟨α, β, hα, hβ, h1, h2⟩ := exists_rescale_quad_pair ha hb
  exact ⟨α, β, hα, hβ, h1, h2, fun x S ↦ by
    have htr := example1_rescale_transport hα hβ a b x S; rwa [h1, h2] at htr⟩

/-- Remark 1.1 normalization of arbitrary nonzero `(a, b)` to `(1, 1)` for **Example 2**. -/
theorem example2_rescale_to_unit {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β * a = 1 ∧ α * β⁻¹ * b = 1 ∧
      ∀ (x : ℂ → Fin 2 → ℂ) (S : Set ℂ), IsExample2ComplexSolOn a b x S ↔
        IsExample2ComplexSolOn 1 1 (fun t ↦ β • x (α * t)) {t : ℂ | α * t ∈ S} := by
  obtain ⟨α, β, hα, hβ, h1, h2⟩ := exists_rescale_quad_pair ha hb
  exact ⟨α, β, hα, hβ, h1, h2, fun x S ↦ by
    have htr := example2_rescale_transport hα hβ a b x S; rwa [h1, h2] at htr⟩

/-- Remark 1.1 normalization of arbitrary nonzero `(a, b)` to `(1, 1)` for **Example 3**. -/
theorem example3_rescale_to_unit {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * a = 1 ∧ α * β⁻¹ ^ 3 * b = 1 ∧
      ∀ (x : ℂ → Fin 2 → ℂ) (S : Set ℂ), IsExample3ComplexSolOn a b x S ↔
        IsExample3ComplexSolOn 1 1 (fun t ↦ β • x (α * t)) {t : ℂ | α * t ∈ S} := by
  obtain ⟨β, hβ, hβ3⟩ := exists_complex_cube_eq (div_ne_zero hb ha)
  have hα : a⁻¹ ≠ 0 := inv_ne_zero ha
  have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  have h2 : a⁻¹ * β⁻¹ ^ 3 * b = 1 := by rw [inv_pow, hβ3]; field_simp [ha, hb]
  exact ⟨a⁻¹, β, hα, hβ, h1, h2, fun x S ↦ by
    have htr := example3_rescale_transport hα hβ a b x S; rwa [h1, h2] at htr⟩

/-- Remark 1.1 normalization of arbitrary nonzero `(a, b)` to `(1, 1)` for **Example 4**. -/
theorem example4_rescale_to_unit {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * a = 1 ∧ α * β⁻¹ ^ 2 * b = 1 ∧
      ∀ (x : ℂ → Fin 2 → ℂ) (S : Set ℂ), IsExample4ComplexSolOn a b x S ↔
        IsExample4ComplexSolOn 1 1 (fun t ↦ β • x (α * t)) {t : ℂ | α * t ∈ S} := by
  obtain ⟨β, hβ, hβ2⟩ := exists_complex_sq_eq (div_ne_zero hb ha)
  have hα : a⁻¹ ≠ 0 := inv_ne_zero ha
  have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  have h2 : a⁻¹ * β⁻¹ ^ 2 * b = 1 := by rw [inv_pow, hβ2]; field_simp [ha, hb]
  exact ⟨a⁻¹, β, hα, hβ, h1, h2, fun x S ↦ by
    have htr := example4_rescale_transport hα hβ a b x S; rwa [h1, h2] at htr⟩

/-! ### Section 2: Example 1, Second-Order Anharmonic Oscillator, and Jacobi Elliptic Solution -/

/-- Parameter condition `\alpha_0 = 2\beta_0`, `\alpha_1 = 8\beta_1` (`main.tex` Eq. 17,
`\label{alphabeta11}`) from Eq. (8) (`\label{Cond1}`). -/
theorem example1_diag_cond_iff (α₀ α₁ β₀ β₁ : ℂ) :
    (∀ x : ℂ, x * (α₀ + α₁ * x ^ 2) + (β₀ * (-2 * x) + β₁ * (-2 * x) ^ 3) = 0) ↔
      α₀ = 2 * β₀ ∧ α₁ = 8 * β₁ := by
  constructor
  · intro h
    have h1 := h 1; have h2 := h 2; ring_nf at h1 h2
    refine ⟨by linear_combination (8 * h1 - h2) / 6, by linear_combination (h2 - 2 * h1) / 6⟩
  · rintro ⟨rfl, rfl⟩ x; ring

/-- Identification of the general root vector field for Example 1 (`main.tex` Eq. 11,
`\label{Ex11}`). -/
theorem example1_rootGeneralVec_eq (β₀ β₁ : ℂ) {x : Fin 2 → ℂ} (hne : x 0 ≠ x 1) :
    rootGeneralVec (fun _ y₂ ↦ 2 * β₀ + 8 * β₁ * y₂) (fun y₁ _ ↦ β₀ * y₁ + β₁ * y₁ ^ 3) x =
      example1Vec (-β₀) β₁ x := by
  have hsub : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr hne
  ext i; fin_cases i
  · change rootGeneralVec (fun _ y₂ ↦ 2 * β₀ + 8 * β₁ * y₂)
        (fun y₁ _ ↦ β₀ * y₁ + β₁ * y₁ ^ 3) x 0 = example1Vec (-β₀) β₁ x 0
    rw [rootGeneralVec_zero, example1Vec_zero]; field_simp [hsub]; ring
  · change rootGeneralVec (fun _ y₂ ↦ 2 * β₀ + 8 * β₁ * y₂)
        (fun y₁ _ ↦ β₀ * y₁ + β₁ * y₁ ^ 3) x 1 = example1Vec (-β₀) β₁ x 1
    rw [rootGeneralVec_one, example1Vec_one]; field_simp [hsub]; ring

/-- Forward ODE reduction for Example 1 (`main.tex` Section 2): `vietaQuadraticMap ∘ x` solves
`IsAuxAnharmonicSolOn (2*β₀) (8*β₁) β₀ β₁` unconditionally whenever `x` solves `Example 1`. -/
theorem isAuxAnharmonicSolOn_of_isExample1SolOn (β₀ β₁ : ℂ) {x : ℝ → Fin 2 → ℂ} {s : Set ℝ}
    (hx : IsExample1SolOn (-β₀) β₁ x s) :
    IsAuxAnharmonicSolOn (2 * β₀) (8 * β₁) β₀ β₁ (vietaQuadraticMap ∘ x) s := by
  intro t ht
  have hx_pi := hasDerivAt_pi.mp (hx t ht)
  have hx₀ : HasDerivAt (fun τ ↦ x τ 0)
      (-β₀ + β₁ * (x t 0 ^ 2 - 4 * x t 0 * x t 1 - x t 1 ^ 2)) t := by
    simpa [example1Vec_zero] using hx_pi 0
  have hx₁ : HasDerivAt (fun τ ↦ x τ 1)
      (-β₀ + β₁ * (x t 1 ^ 2 - 4 * x t 0 * x t 1 - x t 0 ^ 2)) t := by
    simpa [example1Vec_one] using hx_pi 1
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  refine ⟨((hx₀.fun_add hx₁).fun_neg).congr_deriv ?_, (hx₀.fun_mul hx₁).congr_deriv ?_⟩
  · simp only [auxAnharmonicVec_zero, Function.comp_apply, vietaQuadraticMap_one]; ring
  · simp only [auxAnharmonicVec_one, Function.comp_apply, vietaQuadraticMap_zero]; ring

/-- Backward ODE reduction for Example 1 (`main.tex` Section 2): on an open set `s`, any distinct
differentiable roots `x_1, x_2` of `z^2 + y_1 z + y_2 = 0` solve `Example 1` with `a = -β₀`,
`b = β₁`. -/
theorem isExample1SolOn_of_isAuxAnharmonicSolOn (β₀ β₁ : ℂ) {y x : ℝ → Fin 2 → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (hy : IsAuxAnharmonicSolOn (2 * β₀) (8 * β₁) β₀ β₁ y s)
    (hx₀ : ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ x τ 0) t)
    (hroot : ∀ t ∈ s, x t 0 ^ 2 + y t 0 * x t 0 + y t 1 = 0)
    (hsum : ∀ t ∈ s, x t 0 + x t 1 = -y t 0) (hne : ∀ t ∈ s, x t 0 ≠ x t 1) :
    IsExample1SolOn (-β₀) β₁ x s := by
  have hgen := isRootGeneralSolOn_of_isAuxGeneralSolOn hs
    (f₁ := fun _ y₂ ↦ 2 * β₀ + 8 * β₁ * y₂) (f₂ := fun y₁ _ ↦ β₀ * y₁ + β₁ * y₁ ^ 3)
    hy hx₀ hroot hsum hne
  intro t ht; have ht' := hgen t ht; rwa [example1_rootGeneralVec_eq β₀ β₁ (hne t ht)] at ht'

/-- Second-order ODE reduction (`main.tex` Eq. 18, `\label{Ex11yb}`): on an open set `s`,
`y_1` satisfies `y''_1 = α_1 * (β_0 * y_1 + β_1 * y_1^3)`. -/
theorem hasDerivAt_deriv_of_isAuxAnharmonicSolOn {α₀ α₁ β₀ β₁ : ℂ} {y : ℝ → Fin 2 → ℂ}
    {s : Set ℝ} (hs : IsOpen s) (hy : IsAuxAnharmonicSolOn α₀ α₁ β₀ β₁ y s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (deriv (fun τ ↦ y τ 0)) (α₁ * (β₀ * y t 0 + β₁ * y t 0 ^ 3)) t := by
  have hev : deriv (fun τ ↦ y τ 0) =ᶠ[𝓝 t] fun τ ↦ α₀ + α₁ * y τ 1 := by
    filter_upwards [hs.mem_nhds ht] with τ hτ
    simpa [auxAnharmonicVec_zero] using ((hasDerivAt_pi.mp (hy τ hτ)) 0).deriv
  have hy₂ : HasDerivAt (fun τ ↦ y τ 1) (β₀ * y t 0 + β₁ * y t 0 ^ 3) t := by
    simpa [auxAnharmonicVec_one] using (hasDerivAt_pi.mp (hy t ht)) 1
  have hcomp : HasDerivAt (fun τ ↦ α₀ + α₁ * y τ 1) (α₁ * (β₀ * y t 0 + β₁ * y t 0 ^ 3)) t := by
    simpa using (hy₂.const_mul α₁).const_add α₀
  exact hcomp.congr_of_eventuallyEq hev

/-- Specialized second-order anharmonic oscillator ODE (`main.tex` Eq. 19, `\label{E11ybb}`). -/
theorem hasDerivAt_deriv_example1_aux {β₀ β₁ : ℂ} {y : ℝ → Fin 2 → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (hy : IsAuxAnharmonicSolOn (2 * β₀) (8 * β₁) β₀ β₁ y s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (deriv (fun τ ↦ y τ 0)) (8 * β₁ * (β₀ * y t 0 + β₁ * y t 0 ^ 3)) t :=
  hasDerivAt_deriv_of_isAuxAnharmonicSolOn hs hy ht

/-- Converse recovery (`main.tex` lines 407–409): when `β_1 ≠ 0`, any solution `y_1` of Eq. (19)
recovers `y_2(t) = (y'_1(t) - 2*β_0) / (8*β_1)` solving `IsAuxAnharmonicSolOn`. -/
theorem isAuxAnharmonicSolOn_of_secondOrder {β₀ β₁ : ℂ} (hβ₁ : β₁ ≠ 0)
    {y₁ : ℝ → ℂ} {s : Set ℝ} (hdiff : ∀ t ∈ s, DifferentiableAt ℝ y₁ t)
    (hode : ∀ t ∈ s, HasDerivAt (deriv y₁) (8 * β₁ * (β₀ * y₁ t + β₁ * y₁ t ^ 3)) t) :
    IsAuxAnharmonicSolOn (2 * β₀) (8 * β₁) β₀ β₁
      (fun t ↦ ![y₁ t, (deriv y₁ t - 2 * β₀) / (8 * β₁)]) s := by
  have h8β₁ : (8 : ℂ) * β₁ ≠ 0 := mul_ne_zero (by norm_num) hβ₁
  intro t ht
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  refine ⟨(hdiff t ht).hasDerivAt.congr_deriv ?_,
    (((hode t ht).sub_const (2 * β₀)).div_const (8 * β₁)).congr_deriv ?_⟩
  · simp only [auxAnharmonicVec_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [h8β₁]; ring
  · simp only [auxAnharmonicVec_one, Matrix.cons_val_zero]; field_simp [h8β₁]

/-- Uniqueness of `y_2(t)` from `y'_1(t)` in `IsAuxAnharmonicSolOn` when `β_1 ≠ 0`. -/
theorem auxAnharmonic_second_coord_eq {β₀ β₁ : ℂ} (hβ₁ : β₁ ≠ 0) {y : ℝ → Fin 2 → ℂ}
    {s : Set ℝ} (hy : IsAuxAnharmonicSolOn (2 * β₀) (8 * β₁) β₀ β₁ y s)
    {t : ℝ} (ht : t ∈ s) :
    y t 1 = (deriv (fun τ ↦ y τ 0) t - 2 * β₀) / (8 * β₁) := by
  have h8β₁ : (8 : ℂ) * β₁ ≠ 0 := mul_ne_zero (by norm_num) hβ₁
  have hd : deriv (fun τ ↦ y τ 0) t = 2 * β₀ + 8 * β₁ * y t 1 := by
    simpa [auxAnharmonicVec_zero] using ((hasDerivAt_pi.mp (hy t ht)) 0).deriv
  rw [hd]; field_simp [h8β₁]; ring

/-- Explicit Jacobi elliptic `sn` solution pair `(y_1, y_2)` (`main.tex` Eqs. 20–24, 407–409). -/
@[expose] def example1AnharmonicPair (β₀ β₁ : ℂ) (k : ℝ) (lam μ ρ : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  ![JacobiElliptic.anharmonicSnSol k lam μ ρ t,
    (deriv (JacobiElliptic.anharmonicSnSol k lam μ ρ) t - 2 * β₀) / (8 * β₁)]

theorem example1AnharmonicPair_def (β₀ β₁ : ℂ) (k : ℝ) (lam μ ρ : ℂ) (t : ℝ) :
    example1AnharmonicPair β₀ β₁ k lam μ ρ t =
      ![JacobiElliptic.anharmonicSnSol k lam μ ρ t,
        (deriv (JacobiElliptic.anharmonicSnSol k lam μ ρ) t - 2 * β₀) / (8 * β₁)] := rfl

@[simp] theorem example1AnharmonicPair_zero (β₀ β₁ : ℂ) (k : ℝ) (lam μ ρ : ℂ) (t : ℝ) :
    example1AnharmonicPair β₀ β₁ k lam μ ρ t 0 =
      JacobiElliptic.anharmonicSnSol k lam μ ρ t := rfl

@[simp] theorem example1AnharmonicPair_one (β₀ β₁ : ℂ) (k : ℝ) (lam μ ρ : ℂ) (t : ℝ) :
    example1AnharmonicPair β₀ β₁ k lam μ ρ t 1 =
      (deriv (JacobiElliptic.anharmonicSnSol k lam μ ρ) t - 2 * β₀) / (8 * β₁) := rfl

/-- Explicit Jacobi elliptic `sn` solution to the auxiliary system of Example 1 on the analytic
strip, verifying `y_1(0) = μ sn(ρ, k)`, Eq. (`\label{ydot0y2}`), and Eq. (`\label{Eqk2}`). -/
theorem example1AnharmonicPair_solves {k : ℝ} (hk : k ^ 2 < 1) {β₀ β₁ lam μ ρ : ℂ}
    (hβ₁ : β₁ ≠ 0) (hlam : lam ^ 2 = -8 * β₀ * β₁ / (1 + (k : ℂ) ^ 2))
    (hμ : μ ^ 2 = -2 * β₀ * (k : ℂ) ^ 2 / (β₁ * (1 + (k : ℂ) ^ 2))) :
    IsAuxAnharmonicSolOn (2 * β₀) (8 * β₁) β₀ β₁ (example1AnharmonicPair β₀ β₁ k lam μ ρ)
      {t : ℝ | |(lam * (t : ℂ) + ρ).im| < legendreK (complementaryModulus k)} ∧
      example1AnharmonicPair β₀ β₁ k lam μ ρ 0 0 = μ * complexJacobiSn k ρ ∧
      deriv (fun t ↦ example1AnharmonicPair β₀ β₁ k lam μ ρ t 0) 0 =
        2 * β₀ + 8 * β₁ * example1AnharmonicPair β₀ β₁ k lam μ ρ 0 1 ∧
      (|ρ.im| < legendreK (complementaryModulus k) →
        ((2 * β₀ + 8 * β₁ * example1AnharmonicPair β₀ β₁ k lam μ ρ 0 1) ^ 2 -
          8 * β₀ * β₁ * example1AnharmonicPair β₀ β₁ k lam μ ρ 0 0 ^ 2 -
          (2 * β₁) ^ 2 * example1AnharmonicPair β₀ β₁ k lam μ ρ 0 0 ^ 4) *
          (1 + (k : ℂ) ^ 2) ^ 2 = (4 * β₀) ^ 2 * (k : ℂ) ^ 2) := by
  have h8β₁ : (8 : ℂ) * β₁ ≠ 0 := mul_ne_zero (by norm_num) hβ₁
  have hsol : IsAuxAnharmonicSolOn (2 * β₀) (8 * β₁) β₀ β₁
      (example1AnharmonicPair β₀ β₁ k lam μ ρ)
      {t : ℝ | |(lam * (t : ℂ) + ρ).im| < legendreK (complementaryModulus k)} :=
    isAuxAnharmonicSolOn_of_secondOrder hβ₁
      (fun _ ht ↦ (JacobiElliptic.hasDerivAt_anharmonicSnSol hk ht).differentiableAt)
      (fun _ ht ↦ JacobiElliptic.hasDerivAt_deriv_anharmonicSnSol hk hβ₁ hlam hμ ht)
  refine ⟨hsol, by simp [JacobiElliptic.anharmonicSnSol_def], ?_, fun hρ ↦ ?_⟩
  · simp only [example1AnharmonicPair_zero, example1AnharmonicPair_one]; field_simp [h8β₁]; ring
  · have hydot : 2 * β₀ + 8 * β₁ * example1AnharmonicPair β₀ β₁ k lam μ ρ 0 1 =
        deriv (JacobiElliptic.anharmonicSnSol k lam μ ρ) 0 := by
      simp only [example1AnharmonicPair_one]; field_simp [h8β₁]; ring
    rw [hydot]
    exact JacobiElliptic.anharmonicSnSol_modulus_relation hk hβ₁ hlam hμ hρ

/-- Real initial-value problem solvability for Example 1's auxiliary anharmonic system via
`PaperLib.JacobiElliptic.exists_realAnharmonicSnSol_ivp`. -/
theorem example1_real_ivp_solvable {β₀ β₁ y₀ yd₀ : ℝ}
    (hβ₀ : 0 < β₀) (hβ₁ : β₁ < 0) (hwell : y₀ ^ 2 < -β₀ / β₁)
    (hC_pos : 0 < yd₀ ^ 2 - 8 * β₀ * β₁ * y₀ ^ 2 - 4 * β₁ ^ 2 * y₀ ^ 4)
    (hC_lt : yd₀ ^ 2 - 8 * β₀ * β₁ * y₀ ^ 2 - 4 * β₁ ^ 2 * y₀ ^ 4 < 4 * β₀ ^ 2) :
    ∃ k lam μ ρ : ℝ, 0 < k ∧ k < 1 ∧
      IsAuxAnharmonicSolOn (2 * (β₀ : ℂ)) (8 * (β₁ : ℂ)) (β₀ : ℂ) (β₁ : ℂ)
        (example1AnharmonicPair (β₀ : ℂ) (β₁ : ℂ) k (lam : ℂ) (μ : ℂ) (ρ : ℂ)) Set.univ ∧
      example1AnharmonicPair (β₀ : ℂ) (β₁ : ℂ) k (lam : ℂ) (μ : ℂ) (ρ : ℂ) 0 0 = (y₀ : ℂ) ∧
      deriv (fun t ↦
        example1AnharmonicPair (β₀ : ℂ) (β₁ : ℂ) k (lam : ℂ) (μ : ℂ) (ρ : ℂ) t 0) 0 =
        (yd₀ : ℂ) ∧
      example1AnharmonicPair (β₀ : ℂ) (β₁ : ℂ) k (lam : ℂ) (μ : ℂ) (ρ : ℂ) 0 1 =
        (((yd₀ - 2 * β₀) / (8 * β₁) : ℝ) : ℂ) ∧
      ∀ t : ℝ, example1AnharmonicPair (β₀ : ℂ) (β₁ : ℂ) k (lam : ℂ) (μ : ℂ) (ρ : ℂ) t 0 =
        (JacobiElliptic.realAnharmonicSnSol k lam μ ρ t : ℂ) := by
  obtain ⟨k, lam, μ, ρ, hk_pos, hk_lt, hy0, hyd0, hode⟩ :=
    JacobiElliptic.exists_realAnharmonicSnSol_ivp hβ₀ hβ₁ hwell hC_pos hC_lt
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have hβ₁C : (β₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ₁.ne
  have hy_eq : JacobiElliptic.anharmonicSnSol k (lam : ℂ) (μ : ℂ) (ρ : ℂ) =
      fun t : ℝ ↦ (JacobiElliptic.realAnharmonicSnSol k lam μ ρ t : ℂ) :=
    funext (JacobiElliptic.anharmonicSnSol_ofReal hk_sq lam μ ρ)
  have hderiv_eq : ∀ t : ℝ,
      deriv (JacobiElliptic.anharmonicSnSol k (lam : ℂ) (μ : ℂ) (ρ : ℂ)) t =
        Complex.ofReal
          (deriv (JacobiElliptic.realAnharmonicSnSol k lam μ ρ) t) := fun t ↦ by
    have hdR := JacobiElliptic.hasDerivAt_realAnharmonicSnSol hk_sq lam μ ρ t
    have hdC : HasDerivAt (JacobiElliptic.anharmonicSnSol k (lam : ℂ) (μ : ℂ) (ρ : ℂ))
        ((μ * lam * jacobiCn k (lam * t + ρ) * jacobiDn k (lam * t + ρ) : ℝ) : ℂ) t := by
      rw [hy_eq]; exact hdR.ofReal_comp
    rw [hdC.deriv, hdR.deriv]
  have hdiffC : ∀ t : ℝ,
      DifferentiableAt ℝ (JacobiElliptic.anharmonicSnSol k (lam : ℂ) (μ : ℂ) (ρ : ℂ)) t :=
    fun t ↦ by
      rw [hy_eq]
      exact (JacobiElliptic.hasDerivAt_realAnharmonicSnSol
        hk_sq lam μ ρ t).ofReal_comp.differentiableAt
  have hodeC : ∀ t : ℝ,
      HasDerivAt (deriv (JacobiElliptic.anharmonicSnSol k (lam : ℂ) (μ : ℂ) (ρ : ℂ)))
        (8 * (β₁ : ℂ) * ((β₀ : ℂ) *
          JacobiElliptic.anharmonicSnSol k (lam : ℂ) (μ : ℂ) (ρ : ℂ) t +
          (β₁ : ℂ) *
            JacobiElliptic.anharmonicSnSol k (lam : ℂ) (μ : ℂ) (ρ : ℂ) t ^ 3)) t :=
    fun t ↦ by
      have hfun : deriv (JacobiElliptic.anharmonicSnSol k (lam : ℂ) (μ : ℂ) (ρ : ℂ)) =
          fun s : ℝ ↦
            Complex.ofReal (deriv (JacobiElliptic.realAnharmonicSnSol k lam μ ρ) s) :=
        funext hderiv_eq
      have hder : HasDerivAt
          (fun s : ℝ ↦
            Complex.ofReal (deriv (JacobiElliptic.realAnharmonicSnSol k lam μ ρ) s))
          (8 * (β₁ : ℂ) * ((β₀ : ℂ) *
            (JacobiElliptic.realAnharmonicSnSol k lam μ ρ t : ℂ) +
            (β₁ : ℂ) * (JacobiElliptic.realAnharmonicSnSol k lam μ ρ t : ℂ) ^ 3)) t := by
        convert (hode t).ofReal_comp using 1; push_cast; ring
      rw [hfun, hy_eq]; exact hder
  refine ⟨k, lam, μ, ρ, hk_pos, hk_lt,
    isAuxAnharmonicSolOn_of_secondOrder hβ₁C (fun t _ ↦ hdiffC t) (fun t _ ↦ hodeC t),
    by rw [example1AnharmonicPair_zero, hy_eq]; dsimp only; rw [hy0],
    by change deriv
         (JacobiElliptic.anharmonicSnSol k (lam : ℂ) (μ : ℂ) (ρ : ℂ)) 0 = (yd₀ : ℂ)
       rw [hderiv_eq 0, hyd0],
    by rw [example1AnharmonicPair_one, hderiv_eq 0, hyd0]; push_cast; ring,
    fun t ↦ by rw [example1AnharmonicPair_zero, hy_eq]⟩

/-- Remark 2.1 (`main.tex` lines 413–420): rewriting Eq. (`\label{Eqk2}`) as the quadratic
equation `C * u^2 + (2 * C - 16 * β_0^2) * u + C = 0` in `u = k^2`. -/
theorem remark21_modulus_quadratic_iff {𝕜 : Type*} [CommRing 𝕜] (β₀ β₁ y₀ yd₀ u : 𝕜) :
    (yd₀ ^ 2 - 8 * β₀ * β₁ * y₀ ^ 2 - (2 * β₁) ^ 2 * y₀ ^ 4) * (1 + u) ^ 2 = (4 * β₀) ^ 2 * u ↔
      let C := yd₀ ^ 2 - 8 * β₀ * β₁ * y₀ ^ 2 - 4 * β₁ ^ 2 * y₀ ^ 4
      C * u ^ 2 + (2 * C - 16 * β₀ ^ 2) * u + C = 0 := by
  dsimp only; rw [← sub_eq_zero]; constructor <;> intro h <;> linear_combination h

/-- Remark 2.1 Vieta relations for the two roots `u₁ ≠ u₂` of
`C * u^2 + (2 * C - 16 * β_0^2) * u + C = 0`: `u₁ * u₂ = 1` and
`u₁ + u₂ = (16 * β_0^2 - 2 * C) / C`. -/
theorem remark21_quadratic_vieta {𝕜 : Type*} [Field 𝕜] {β₀ C u₁ u₂ : 𝕜}
    (hC : C ≠ 0) (hne : u₁ ≠ u₂)
    (h₁ : C * u₁ ^ 2 + (2 * C - 16 * β₀ ^ 2) * u₁ + C = 0)
    (h₂ : C * u₂ ^ 2 + (2 * C - 16 * β₀ ^ 2) * u₂ + C = 0) :
    u₁ * u₂ = 1 ∧ u₁ + u₂ = (16 * β₀ ^ 2 - 2 * C) / C := by
  have hsum_eq : C * (u₁ + u₂) + (2 * C - 16 * β₀ ^ 2) = 0 :=
    (mul_eq_zero.mp (by linear_combination h₁ - h₂ :
      (u₁ - u₂) * (C * (u₁ + u₂) + (2 * C - 16 * β₀ ^ 2)) = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  have hsum : u₁ + u₂ = (16 * β₀ ^ 2 - 2 * C) / C := by
    field_simp [hC]; linear_combination hsum_eq
  have hprod_eq : C * (u₁ * u₂ - 1) = 0 := by linear_combination u₁ * hsum_eq - h₁
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hprod_eq).resolve_left hC), hsum⟩

/-- When one root `u₁ = k^2` of Remark 2.1's quadratic lies in `(0, 1)`, the other root
`u₂ = 1 / u₁` exceeds `1`. -/
theorem remark21_reciprocal_root {β₀ C u₁ u₂ : ℝ} (hC : C ≠ 0) (hne : u₁ ≠ u₂)
    (h₁ : C * u₁ ^ 2 + (2 * C - 16 * β₀ ^ 2) * u₁ + C = 0)
    (h₂ : C * u₂ ^ 2 + (2 * C - 16 * β₀ ^ 2) * u₂ + C = 0)
    (hpos : 0 < u₁) (hlt : u₁ < 1) : 1 < u₂ := by
  rw [eq_inv_of_mul_eq_one_right (remark21_quadratic_vieta hC hne h₁ h₂).1]
  exact (one_lt_inv₀ hpos).mpr hlt

/-- Unconditional non-degenerate witness for **Example 1** and its Jacobi elliptic `sn` solution:
exhibits explicit parameters `β₀ = 1, β₁ = -1`, elliptic modulus `0 < k < 1`, an open neighborhood
`s` of `0`, and solutions `x` (to `Example 1`) and `y` (to `IsAuxAnharmonicSolOn`) linked by
`vietaQuadraticMap` with distinct nonvanishing roots `x₁(0) ≠ x₂(0)` and
nonvanishing `y₁(0), y₂(0)`. -/
theorem nonvacuity_example1_jacobi_solution :
    ∃ (k lam μ ρ : ℝ) (s : Set ℝ) (x y : ℝ → Fin 2 → ℂ),
      0 < k ∧ k < 1 ∧ IsOpen s ∧ (0 : ℝ) ∈ s ∧
      IsExample1SolOn (-1) (-1) x s ∧
      IsAuxAnharmonicSolOn 2 (-8) 1 (-1) y Set.univ ∧
      (∀ t ∈ s, vietaQuadraticMap (x t) = y t) ∧
      (∀ t : ℝ, y t 0 = (JacobiElliptic.realAnharmonicSnSol k lam μ ρ t : ℂ)) ∧
      x 0 0 ≠ x 0 1 ∧ y 0 0 ≠ 0 ∧ y 0 1 ≠ 0 ∧ example1Vec (-1) (-1) (x 0) 0 ≠ 0 := by
  obtain ⟨k, lam, μ, ρ, hk_pos, hk_lt, hy_sol, hy0, _, hy1_0, hy_real⟩ :=
    example1_real_ivp_solvable (β₀ := 1) (β₁ := -1) (y₀ := 1 / 2) (yd₀ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let y := example1AnharmonicPair (1 : ℂ) (-1 : ℂ) k (lam : ℂ) (μ : ℂ) (ρ : ℂ)
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have hy0' : y 0 0 = 1 / 2 := hy0.trans (by norm_num)
  have hy1_0' : y 0 1 = 1 / 8 := by simpa [y] using hy1_0.trans (by norm_num)
  have hy_sol' : IsAuxAnharmonicSolOn 2 (-8) 1 (-1) y Set.univ := by simpa [y] using hy_sol
  let Δ : ℝ → ℂ := fun t ↦ y t 0 ^ 2 - 4 * y t 1
  let s : Set ℝ := {t : ℝ | (-Δ t) ∈ Complex.slitPlane}
  have hy0_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun τ ↦ y τ 0) t := fun t ↦ by
    rw [show (fun τ ↦ y τ 0) =
        fun τ ↦ (JacobiElliptic.realAnharmonicSnSol k lam μ ρ τ : ℂ) from
      funext hy_real]
    exact (JacobiElliptic.hasDerivAt_realAnharmonicSnSol
      hk_sq lam μ ρ t).ofReal_comp.differentiableAt
  have hΔ_diff : ∀ t : ℝ, DifferentiableAt ℝ Δ t := fun t ↦
    ((hy0_diff t).pow 2).sub
      (((hasDerivAt_pi.mp (hy_sol' t (Set.mem_univ t))) 1).differentiableAt.const_mul 4)
  have hs_open : IsOpen s := Complex.isOpen_slitPlane.preimage
    (Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦ (hΔ_diff t).continuousAt))
  have hs_zero : (0 : ℝ) ∈ s := by
    change (-Δ 0) ∈ Complex.slitPlane
    have hΔ0 : -Δ 0 = 1 / 4 := by simp [Δ, hy0', hy1_0']; norm_num
    rw [hΔ0, Complex.mem_slitPlane_iff]; left; norm_num
  let δ : ℝ → ℂ := fun t ↦ Complex.I * Complex.exp (Complex.log (-Δ t) / 2)
  let x : ℝ → Fin 2 → ℂ := fun t ↦ ![(-y t 0 + δ t) / 2, (-y t 0 - δ t) / 2]
  have hδ_sq : ∀ t ∈ s, δ t ^ 2 = Δ t := fun t ht ↦ by
    calc (Complex.I * Complex.exp (Complex.log (-Δ t) / 2)) ^ 2
        = Complex.I ^ 2 * Complex.exp (2 * (Complex.log (-Δ t) / 2)) := by
            rw [mul_pow, ← Complex.exp_nat_mul]; simp
      _ = (-1) * (-Δ t) := by
            rw [Complex.I_sq, mul_div_cancel₀ _ (two_ne_zero' ℂ),
              Complex.exp_log (Complex.slitPlane_ne_zero ht)]
      _ = Δ t := by ring
  have hδ_diff : ∀ t ∈ s, DifferentiableAt ℝ δ t := fun t ht ↦ by
    have hlog : HasDerivAt (Complex.log ∘ fun τ ↦ -Δ τ) ((-Δ t)⁻¹ * -deriv Δ t) t :=
      (Complex.hasDerivAt_log ht).comp t (hΔ_diff t).hasDerivAt.neg
    exact ((hlog.div_const 2).cexp.const_mul Complex.I).differentiableAt
  have hroot : ∀ t ∈ s, x t 0 ^ 2 + y t 0 * x t 0 + y t 1 = 0 := fun t ht ↦ by
    have hsq := hδ_sq t ht; dsimp [x, Δ] at hsq ⊢; linear_combination hsq / 4
  have hsum : ∀ t ∈ s, x t 0 + x t 1 = -y t 0 := fun t _ ↦ by dsimp [x]; ring
  have hne : ∀ t ∈ s, x t 0 ≠ x t 1 := fun t _ h ↦ by
    have hsub : x t 0 - x t 1 = δ t := by dsimp [x]; ring
    rw [h, sub_self] at hsub; exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _) hsub.symm
  have hx_sol : IsExample1SolOn (-1) (-1) x s := by
    simpa using isExample1SolOn_of_isAuxAnharmonicSolOn 1 (-1) hs_open
      (fun t _ ↦ by simpa using hy_sol' t (Set.mem_univ t))
      (fun t ht ↦ ((hy0_diff t).neg.add (hδ_diff t ht)).div_const 2) hroot hsum hne
  have hvieta : ∀ t ∈ s, vietaQuadraticMap (x t) = y t := fun t ht ↦ by
    ext i; fin_cases i
    · simp [vietaQuadraticMap_zero, hsum t ht]
    · change x t 0 * x t 1 = y t 1; linear_combination -(hroot t ht - x t 0 * hsum t ht)
  have hex0 : example1Vec (-1) (-1) (x 0) 0 ≠ 0 := fun hzero ↦ by
    have hsq0 : δ 0 ^ 2 = -1 / 4 := by rw [hδ_sq 0 hs_zero]; simp [Δ, hy0', hy1_0']; norm_num
    have hval : example1Vec (-1) (-1) (x 0) 0 = δ 0 / 2 - 1 / 2 := by
      rw [example1Vec_zero]; dsimp [x]; rw [hy0']; linear_combination -hsq0
    have hδ0 : δ 0 = 1 := by linear_combination 2 * (hval.symm.trans hzero)
    rw [hδ0] at hsq0; norm_num at hsq0
  exact ⟨k, lam, μ, ρ, s, x, y, hk_pos, hk_lt, hs_open, hs_zero, hx_sol, hy_sol', hvieta,
    hy_real, hne 0 hs_zero, by simp [hy0'], by simp [hy1_0'], hex0⟩

end Papers.arxiv_1904_02151

end
