module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04280.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pearson Differential Equation, Classical Weights, and Quasi-Definiteness

Foundational definitions and positivity/quasi-definiteness results for Section 5 (Definition 5,
Proposition 24, and Hermite/Laguerre/Jacobi weights) of Manuel Mañas's lecture notes *"Revisiting
Biorthogonal Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`,
`paper.tex:1202-1240, 1318-1345`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_04280.pearsonDomain`, `Papers.arxiv_1907_04280.PearsonWeightData`,
  `Papers.arxiv_1907_04280.PearsonWeightData.p₂`,
  `Papers.arxiv_1907_04280.PearsonWeightData.p₁`,
  `Papers.arxiv_1907_04280.PearsonWeightData.bilinearForm`,
  `Papers.arxiv_1907_04280.tendsto_p₂_mul_poly_mul_u_lo`,
  `Papers.arxiv_1907_04280.tendsto_p₂_mul_poly_mul_u_hi`,
  `Papers.arxiv_1907_04280.PearsonWeightData.shift`
* `Papers.arxiv_1907_04280.PearsonWeightData.bilinearForm_self_pos`,
  `Papers.arxiv_1907_04280.PearsonWeightData.leadingPrincipal_posDef`,
  `Papers.arxiv_1907_04280.PearsonWeightData.isQuasiDefinite_of_pos`
* `Papers.arxiv_1907_04280.hermitePearsonWeight`,
  `Papers.arxiv_1907_04280.laguerrePearsonWeight`,
  `Papers.arxiv_1907_04280.jacobiPearsonWeight`,
  `Papers.arxiv_1907_04280.jacobiPearsonWeight_H_zero_beta`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`), Section 5 (`paper.tex:1202-1240, 1318-1345`).

## Formalization notes

* At `paper.tex:1338` (Section 5), the Jacobi `H_0` Gamma formula requires `α + β + 1 ≠ 0`
  (at the Chebyshev parameters `α = β = -1/2`, the denominator `(α + β + 1) Γ(α + β + 1)` hits
  a simple pole of `Γ`, an indeterminate `0 · ∞` form whose limit is `Γ(1) = 1`;
  `jacobiPearsonWeight_H_zero_beta` holds unconditionally for all `α, β > -1`).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_1907_04280

/-! ### 1. Pearson Domains and Filter Helpers -/

section PearsonDomain

/-- Open real interval `(lo, hi)` associated with extended real endpoints `lo, hi : EReal`. -/
def pearsonDomain (lo hi : EReal) : Set ℝ :=
  {x : ℝ | lo < (x : EReal) ∧ (x : EReal) < hi}

theorem pearsonDomain_def (lo hi : EReal) :
    pearsonDomain lo hi = {x : ℝ | lo < (x : EReal) ∧ (x : EReal) < hi} := by rfl

@[simp] theorem mem_pearsonDomain_iff {lo hi : EReal} {x : ℝ} :
    x ∈ pearsonDomain lo hi ↔ lo < (x : EReal) ∧ (x : EReal) < hi := by exact Iff.rfl

@[simp] theorem pearsonDomain_bot_top : pearsonDomain (⊥ : EReal) (⊤ : EReal) = Set.univ := by
  ext x; simp [pearsonDomain_def, EReal.bot_lt_coe, EReal.coe_lt_top]

@[simp] theorem pearsonDomain_coe_top (a : ℝ) :
    pearsonDomain (a : EReal) (⊤ : EReal) = Set.Ioi a := by
  ext x; simp [pearsonDomain_def, EReal.coe_lt_coe_iff, EReal.coe_lt_top]

@[simp] theorem pearsonDomain_coe_coe (a b : ℝ) :
    pearsonDomain (a : EReal) (b : EReal) = Set.Ioo a b := by
  ext x; simp [pearsonDomain_def, EReal.coe_lt_coe_iff]

theorem isOpen_pearsonDomain (lo hi : EReal) : IsOpen (pearsonDomain lo hi) := by
  rw [pearsonDomain_def]
  exact (isOpen_lt continuous_const continuous_coe_real_ereal).inter
    (isOpen_lt continuous_coe_real_ereal continuous_const)

theorem measurableSet_pearsonDomain (lo hi : EReal) : MeasurableSet (pearsonDomain lo hi) :=
  (isOpen_pearsonDomain lo hi).measurableSet

theorem convex_pearsonDomain (lo hi : EReal) : Convex ℝ (pearsonDomain lo hi) := by
  intro x hx y hy a b ha hb hab
  rw [mem_pearsonDomain_iff] at hx hy ⊢
  have h1 := min_le_left x y; have h2 := min_le_right x y
  have h3 := le_max_left x y; have h4 := le_max_right x y
  have hmin : min x y ≤ a * x + b * y := by
    nlinarith [show (a + b) * min x y = min x y by rw [hab, one_mul]]
  have hmax : a * x + b * y ≤ max x y := by
    nlinarith [show (a + b) * max x y = max x y by rw [hab, one_mul]]
  refine ⟨lt_of_lt_of_le ?_ (EReal.coe_le_coe_iff.mpr hmin),
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hmax) ?_⟩
  · rcases le_total x y with hxy | hxy <;> [rw [min_eq_left hxy]; rw [min_eq_right hxy]] <;>
      first | exact hx.1 | exact hy.1
  · rcases le_total x y with hxy | hxy <;> [rw [max_eq_right hxy]; rw [max_eq_left hxy]] <;>
      first | exact hy.2 | exact hx.2

theorem pearsonDomain_nonempty {lo hi : EReal} (h : lo < hi) :
    (pearsonDomain lo hi).Nonempty := by
  obtain ⟨x, hx1, hx2⟩ := EReal.exists_between_coe_real h; exact ⟨x, hx1, hx2⟩

/-- Pulling back the left-neighborhood filter at a finite `EReal` along `Real.toEReal`. -/
theorem comap_coe_nhdsWithin_Iio_coe (r : ℝ) :
    comap Real.toEReal (nhdsWithin (r : EReal) (Set.Iio (r : EReal))) =
      nhdsWithin r (Set.Iio r) := by
  rw [nhdsWithin, nhdsWithin, Filter.comap_inf, Filter.comap_principal,
    EReal.nhds_coe, Filter.comap_map EReal.coe_injective]
  congr 1; ext x; simp

/-- Pulling back the right-neighborhood filter at a finite `EReal` along `Real.toEReal`. -/
theorem comap_coe_nhdsWithin_Ioi_coe (r : ℝ) :
    comap Real.toEReal (nhdsWithin (r : EReal) (Set.Ioi (r : EReal))) =
      nhdsWithin r (Set.Ioi r) := by
  rw [nhdsWithin, nhdsWithin, Filter.comap_inf, Filter.comap_principal,
    EReal.nhds_coe, Filter.comap_map EReal.coe_injective]
  congr 1; ext x; simp

/-- Pulling back the left-neighborhood filter at `⊤ : EReal` along `Real.toEReal`. -/
theorem comap_coe_nhdsWithin_Iio_top :
    comap Real.toEReal (nhdsWithin (⊤ : EReal) (Set.Iio (⊤ : EReal))) = atTop := by
  have h1 : nhdsWithin (⊤ : EReal) (Set.Iio (⊤ : EReal)) = nhdsWithin (⊤ : EReal) ({⊤}ᶜ) := by
    congr 1; ext x; simp [lt_top_iff_ne_top]
  rw [h1, EReal.nhdsWithin_top, Filter.comap_map EReal.coe_injective]

/-- Pulling back the right-neighborhood filter at `⊥ : EReal` along `Real.toEReal`. -/
theorem comap_coe_nhdsWithin_Ioi_bot :
    comap Real.toEReal (nhdsWithin (⊥ : EReal) (Set.Ioi (⊥ : EReal))) = atBot := by
  have h1 : nhdsWithin (⊥ : EReal) (Set.Ioi (⊥ : EReal)) = nhdsWithin (⊥ : EReal) ({⊥}ᶜ) := by
    congr 1; ext x; simp [bot_lt_iff_ne_bot]
  rw [h1, EReal.nhdsWithin_bot, Filter.comap_map EReal.coe_injective]

/-- Finite sums of integrable functions indexed by a `Finset` are integrable. -/
theorem integrable_finset_sum_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) : Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd : Integrable (fun x ↦ f a x + ∑ i ∈ s, f i x) volume :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hadd

/-- Bochner integral commutes with finite sums of integrable functions over a `Finset`. -/
theorem integral_finset_sum_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_of_mem s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans
        (congrArg _ (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

end PearsonDomain

/-! ### 2. Pearson Weight Data, Shift, and Boundary Vanishing -/

section PearsonWeightDataSection

/-- A very classical weight `u_γ` on `(lo, hi)` satisfying the Pearson differential equation
`p₂(x) u'_γ(x) = p_{1,γ}(x) u_γ(x)` with `p₂(x) = a x² + b x + c`,
`p_{1,γ}(x) = (A_γ - 2a) x + (B_γ - b)`, `A_γ ≠ 0`, boundary vanishing
`p₂ u_γ |_{∂Ω} = 0`, and finite polynomial moments. -/
@[ext] structure PearsonWeightData where
  /-- Quadratic coefficient `a` of `p₂(x) = a x² + b x + c`. -/
  a : ℝ
  /-- Linear coefficient `b` of `p₂(x) = a x² + b x + c`. -/
  b : ℝ
  /-- Constant coefficient `c` of `p₂(x) = a x² + b x + c`. -/
  c : ℝ
  /-- Leading parameter `A_γ` in `p_{1,γ}(x) = (A_γ - 2a) x + (B_γ - b)`. -/
  A : ℝ
  /-- Constant parameter `B_γ` in `p_{1,γ}(x) = (A_γ - 2a) x + (B_γ - b)`. -/
  B : ℝ
  /-- Non-degeneracy hypothesis `A_γ ≠ 0`. -/
  hA : A ≠ 0
  /-- Lower endpoint of the support interval `(lo, hi)` in `EReal`. -/
  lo : EReal
  /-- Upper endpoint of the support interval `(lo, hi)` in `EReal`. -/
  hi : EReal
  /-- Non-degeneracy `lo < hi` of the support interval. -/
  hlo_lt_hi : lo < hi
  /-- Weight function `u_γ : ℝ → ℝ`, extended by `0` outside `(lo, hi)`. -/
  u : ℝ → ℝ
  /-- Vanishing of `u_γ` outside `pearsonDomain lo hi`. -/
  hu_zero_of_not_mem : ∀ x : ℝ, x ∉ pearsonDomain lo hi → u x = 0
  /-- Differentiability of `u_γ` on `pearsonDomain lo hi`. -/
  hu_diff : ∀ x ∈ pearsonDomain lo hi, DifferentiableAt ℝ u x
  /-- Pearson equation `p₂(x) u'_γ(x) = p_{1,γ}(x) u_γ(x)` on `pearsonDomain lo hi`. -/
  hpearson : ∀ x ∈ pearsonDomain lo hi,
    (C a * X ^ 2 + C b * X + C c).eval x * deriv u x =
      (C (A - 2 * a) * X + C (B - b)).eval x * u x
  /-- Boundary vanishing `lim_{x → lo⁺} p₂(x) u_γ(x) = 0`. -/
  htendsto_lo : Tendsto
    (fun x ↦ (C a * X ^ 2 + C b * X + C c).eval x * u x)
    (comap Real.toEReal (nhdsWithin lo (Set.Ioi lo))) (nhds 0)
  /-- Boundary vanishing `lim_{x → hi⁻} p₂(x) u_γ(x) = 0`. -/
  htendsto_hi : Tendsto
    (fun x ↦ (C a * X ^ 2 + C b * X + C c).eval x * u x)
    (comap Real.toEReal (nhdsWithin hi (Set.Iio hi))) (nhds 0)
  /-- Moment integrability `∫ |P(x) Q(x) u_γ(x)| dx < ∞` on `ℝ`. -/
  hintegrable : ∀ p q : ℝ[X],
    Integrable (fun x : ℝ ↦ p.eval x * q.eval x * u x) volume

/-- The quadratic polynomial `p₂(x) = a x² + b x + c` of a Pearson weight. -/
def PearsonWeightData.p₂ (w : PearsonWeightData) : ℝ[X] :=
  C w.a * X ^ 2 + C w.b * X + C w.c

theorem PearsonWeightData.p₂_def (w : PearsonWeightData) :
    w.p₂ = C w.a * X ^ 2 + C w.b * X + C w.c := by rfl

@[simp] theorem PearsonWeightData.p₂_eval (w : PearsonWeightData) (x : ℝ) :
    w.p₂.eval x = w.a * x ^ 2 + w.b * x + w.c := by simp [PearsonWeightData.p₂_def]

@[simp] theorem PearsonWeightData.p₂_derivative (w : PearsonWeightData) :
    w.p₂.derivative = C (2 * w.a) * X + C w.b := by
  rw [PearsonWeightData.p₂_def]
  simp only [derivative_add, derivative_C, add_zero, derivative_mul, zero_mul, derivative_X_pow,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, derivative_X, mul_one]
  ext n; rcases n with _ | _ | n <;> simp; ring

/-- The linear polynomial `p_{1,γ}(x) = (A_γ - 2a) x + (B_γ - b)` of a Pearson weight. -/
def PearsonWeightData.p₁ (w : PearsonWeightData) : ℝ[X] :=
  C (w.A - 2 * w.a) * X + C (w.B - w.b)

theorem PearsonWeightData.p₁_def (w : PearsonWeightData) :
    w.p₁ = C (w.A - 2 * w.a) * X + C (w.B - w.b) := by rfl

@[simp] theorem PearsonWeightData.p₁_eval (w : PearsonWeightData) (x : ℝ) :
    w.p₁.eval x = (w.A - 2 * w.a) * x + (w.B - w.b) := by simp [PearsonWeightData.p₁_def]

theorem PearsonWeightData.p₂_derivative_add_p₁ (w : PearsonWeightData) :
    w.p₂.derivative + w.p₁ = C w.A * X + C w.B := by
  rw [w.p₂_derivative, w.p₁_def]; ext n; rcases n with _ | _ | n <;> simp

/-- Rewriting the Pearson equation `w.hpearson` in terms of `w.p₂` and `w.p₁`. -/
theorem PearsonWeightData.pearson_eq (w : PearsonWeightData) {x : ℝ}
    (hx : x ∈ pearsonDomain w.lo w.hi) :
    w.p₂.eval x * deriv w.u x = w.p₁.eval x * w.u x := by
  simpa only [← w.p₂_def, ← w.p₁_def] using w.hpearson x hx

/-- Bilinear form `⟨P, Q⟩_{u_γ} = ∫ P(x) Q(x) u_γ(x) dx` associated with a Pearson weight. -/
def PearsonWeightData.bilinearForm (w : PearsonWeightData) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ ∫ x : ℝ, p.eval x * q.eval x * w.u x
      map_add' := fun q₁ q₂ ↦ by
        simp_rw [eval_add, mul_add, add_mul]
        exact integral_add (w.hintegrable p q₁) (w.hintegrable p q₂)
      map_smul' := fun c q ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1 with x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    simp_rw [eval_add, add_mul]; exact integral_add (w.hintegrable p₁ q) (w.hintegrable p₂ q)
  map_smul' c p := LinearMap.ext fun q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      smul_eq_mul, ← integral_const_mul]
    congr 1 with x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring

@[simp] theorem PearsonWeightData.bilinearForm_apply (w : PearsonWeightData) (p q : ℝ[X]) :
    w.bilinearForm p q = ∫ x : ℝ, p.eval x * q.eval x * w.u x := by rfl

theorem PearsonWeightData.bilinearForm_eq_setIntegral (w : PearsonWeightData) (p q : ℝ[X]) :
    w.bilinearForm p q =
      ∫ x in pearsonDomain w.lo w.hi, p.eval x * q.eval x * w.u x := by
  rw [w.bilinearForm_apply, ← integral_indicator (measurableSet_pearsonDomain w.lo w.hi)]
  congr 1 with x
  by_cases hx : x ∈ pearsonDomain w.lo w.hi <;> simp [hx, w.hu_zero_of_not_mem]

theorem PearsonWeightData.bilinearForm_symm (w : PearsonWeightData) (p q : ℝ[X]) :
    w.bilinearForm p q = w.bilinearForm q p := by
  simp only [w.bilinearForm_apply]; congr 1 with x; ring

private lemma tendsto_zero_of_hasDerivAt_integrable_atTop {G G' : ℝ → ℝ} {x₀ : ℝ}
    (hG_deriv : ∀ x ∈ Set.Ici x₀, HasDerivAt G (G' x) x)
    (hG_int : IntegrableOn G (Set.Ioi x₀) volume)
    (hG'_int : IntegrableOn G' (Set.Ioi x₀) volume) : Tendsto G atTop (nhds 0) := by
  have htend : Tendsto G atTop (nhds (G x₀ + ∫ t in Set.Ioi x₀, G' t)) := by
    refine ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi x₀ hG'_int
      tendsto_id).const_add (G x₀)).congr' ?_
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (fun t ht ↦ (hG_deriv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ hG_deriv t (le_of_lt ht.1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
        (hG'_int.mono_set Set.Ioc_subset_Ioi_self))
    dsimp only [Function.comp_apply, id_eq] at *; linarith
  set c := G x₀ + ∫ t in Set.Ioi x₀, G' t
  have hc : c = 0 := by
    by_contra hc0
    have hpos : 0 < |c| / 2 := half_pos (abs_pos.mpr hc0)
    have hev : ∀ᶠ x in atTop, |c| / 2 ≤ |G x| := by
      filter_upwards [htend (Metric.ball_mem_nhds c hpos)] with x hx
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hx
      linarith [abs_sub_abs_le_abs_sub c (G x)]
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
    have hconst : IntegrableOn (fun _ : ℝ ↦ |c| / 2) (Set.Ioi (max x₀ M)) volume :=
      (hG_int.mono_set (Set.Ioi_subset_Ioi (le_max_left x₀ M))).norm.mono'
        aestronglyMeasurable_const (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
          rw [Real.norm_of_nonneg hpos.le]
          exact hM x ((le_max_right x₀ M).trans (le_of_lt hx)))
    rw [integrableOn_const_iff] at hconst
    rcases hconst with h0 | hfin
    · exact hc0 (by simpa using h0)
    · simp at hfin
  rwa [hc] at htend

/-- Boundary vanishing `lim_{x → hi⁻} p₂(x) P(x) u_γ(x) = 0` for any `P : ℝ[X]`. -/
theorem PearsonWeightData.tendsto_p₂_mul_poly_mul_u_hi (w : PearsonWeightData) (P : ℝ[X]) :
    Tendsto (fun x ↦ w.p₂.eval x * P.eval x * w.u x)
      (comap Real.toEReal (nhdsWithin w.hi (Set.Iio w.hi))) (nhds 0) := by
  have hthi := w.htendsto_hi
  cases hhi : w.hi using EReal.rec with
  | bot => exact absurd (hhi ▸ w.hlo_lt_hi) not_lt_bot
  | coe r =>
    rw [hhi] at hthi; rw [comap_coe_nhdsWithin_Iio_coe] at hthi ⊢
    rw [show (fun x ↦ w.p₂.eval x * P.eval x * w.u x) =
        (fun x ↦ (w.p₂.eval x * w.u x) * P.eval x) by ext x; ring,
      show (0 : ℝ) = 0 * P.eval r by ring]
    simpa [PearsonWeightData.p₂_def] using hthi.mul (P.hasDerivAt r).continuousAt.continuousWithinAt
  | top =>
    rw [comap_coe_nhdsWithin_Iio_top]
    obtain ⟨x₀, hx₀⟩ := pearsonDomain_nonempty w.hlo_lt_hi; rw [hhi] at hx₀
    refine tendsto_zero_of_hasDerivAt_integrable_atTop (x₀ := x₀)
      (G' := fun x ↦ (w.p₂.derivative * P + w.p₂ * P.derivative + w.p₁ * P).eval x * w.u x)
      (fun x hx ↦ ?_)
      ((w.hintegrable (w.p₂ * P) 1 |>.congr (Eventually.of_forall fun _ ↦ by simp)).integrableOn)
      ((w.hintegrable (w.p₂.derivative * P + w.p₂ * P.derivative + w.p₁ * P) 1
        |>.congr (Eventually.of_forall fun _ ↦ by simp)).integrableOn)
    have hxdom : x ∈ pearsonDomain w.lo (⊤ : EReal) :=
      ⟨lt_of_lt_of_le hx₀.1 (EReal.coe_le_coe_iff.mpr hx), EReal.coe_lt_top x⟩
    refine (((w.p₂.hasDerivAt x).mul (P.hasDerivAt x)).mul
      (w.hu_diff x (hhi ▸ hxdom)).hasDerivAt).congr_deriv ?_
    have hp := w.pearson_eq (hhi ▸ hxdom)
    simp only [eval_add, eval_mul, Pi.mul_apply]; linear_combination P.eval x * hp

/-- Boundary vanishing `lim_{x → lo⁺} p₂(x) P(x) u_γ(x) = 0` for any `P : ℝ[X]`. -/
theorem PearsonWeightData.tendsto_p₂_mul_poly_mul_u_lo (w : PearsonWeightData) (P : ℝ[X]) :
    Tendsto (fun x ↦ w.p₂.eval x * P.eval x * w.u x)
      (comap Real.toEReal (nhdsWithin w.lo (Set.Ioi w.lo))) (nhds 0) := by
  have htlo := w.htendsto_lo
  cases hlo : w.lo using EReal.rec with
  | top => exact absurd (hlo ▸ w.hlo_lt_hi) not_top_lt
  | coe r =>
    rw [hlo] at htlo; rw [comap_coe_nhdsWithin_Ioi_coe] at htlo ⊢
    rw [show (fun x ↦ w.p₂.eval x * P.eval x * w.u x) =
        (fun x ↦ (w.p₂.eval x * w.u x) * P.eval x) by ext x; ring,
      show (0 : ℝ) = 0 * P.eval r by ring]
    simpa [PearsonWeightData.p₂_def] using htlo.mul (P.hasDerivAt r).continuousAt.continuousWithinAt
  | bot =>
    rw [comap_coe_nhdsWithin_Ioi_bot]
    obtain ⟨x₀, hx₀⟩ := pearsonDomain_nonempty w.hlo_lt_hi; rw [hlo] at hx₀
    let G : ℝ → ℝ := fun x ↦ w.p₂.eval x * P.eval x * w.u x
    let G' : ℝ → ℝ := fun x ↦
      (w.p₂.derivative * P + w.p₂ * P.derivative + w.p₁ * P).eval x * w.u x
    have hG_deriv : ∀ x ∈ Set.Iic x₀, HasDerivAt G (G' x) x := fun x hx ↦ by
      have hxdom : x ∈ pearsonDomain (⊥ : EReal) w.hi :=
        ⟨EReal.bot_lt_coe x, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hx) hx₀.2⟩
      refine (((w.p₂.hasDerivAt x).mul (P.hasDerivAt x)).mul
        (w.hu_diff x (hlo ▸ hxdom)).hasDerivAt).congr_deriv ?_
      have hp := w.pearson_eq (hlo ▸ hxdom)
      dsimp only [G']; simp only [eval_add, eval_mul, Pi.mul_apply]
      linear_combination P.eval x * hp
    have hG'_int : Integrable G' volume :=
      (w.hintegrable (w.p₂.derivative * P + w.p₂ * P.derivative + w.p₁ * P) 1).congr
        (Eventually.of_forall fun _ ↦ by simp [G'])
    have hG_int : Integrable G volume :=
      (w.hintegrable (w.p₂ * P) 1).congr (Eventually.of_forall fun _ ↦ by simp [G])
    have htop : Tendsto (fun x ↦ G (-x)) atTop (nhds 0) :=
      tendsto_zero_of_hasDerivAt_integrable_atTop (x₀ := -x₀) (G' := fun x ↦ -G' (-x))
        (fun x hx ↦ ((hG_deriv (-x) (neg_le.mp hx)).comp x (hasDerivAt_id x).neg).congr_deriv
          (by ring))
        hG_int.comp_neg.integrableOn hG'_int.neg.comp_neg.integrableOn
    exact (htop.comp tendsto_neg_atBot_atTop).congr fun x ↦ by simp [G]

/-- Parameter shift `u_{γ+1}(x) = p₂(x) u_γ(x)` of a classical Pearson weight, satisfying
Pearson's equation with `A_{γ+1} = A_γ + 2a`, `B_{γ+1} = B_γ + b`, and
`p_{1,γ+1} = p_{1,γ} + p₂'`. -/
def PearsonWeightData.shift (w : PearsonWeightData) (hA' : w.A + 2 * w.a ≠ 0) :
    PearsonWeightData where
  a := w.a; b := w.b; c := w.c; A := w.A + 2 * w.a; B := w.B + w.b; hA := hA'
  lo := w.lo; hi := w.hi; hlo_lt_hi := w.hlo_lt_hi
  u := fun x ↦ w.p₂.eval x * w.u x
  hu_zero_of_not_mem := fun x hx ↦ by simp [w.hu_zero_of_not_mem x hx]
  hu_diff := fun x hx ↦ (w.p₂.differentiableAt).mul (w.hu_diff x hx)
  hpearson := fun x hx ↦ by
    have hd : deriv (fun t ↦ w.p₂.eval t * w.u t) x =
        w.p₂.derivative.eval x * w.u x + w.p₂.eval x * deriv w.u x :=
      ((w.p₂.hasDerivAt x).mul (w.hu_diff x hx).hasDerivAt).deriv
    rw [hd]
    have hp := w.pearson_eq hx
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, w.p₂_eval, w.p₁_eval,
      w.p₂_derivative] at hp ⊢
    linear_combination (w.a * x ^ 2 + w.b * x + w.c) * hp
  htendsto_lo := (w.tendsto_p₂_mul_poly_mul_u_lo w.p₂).congr fun x ↦ by
    simp [PearsonWeightData.p₂_def, mul_assoc]
  htendsto_hi := (w.tendsto_p₂_mul_poly_mul_u_hi w.p₂).congr fun x ↦ by
    simp [PearsonWeightData.p₂_def, mul_assoc]
  hintegrable := fun p q ↦ (w.hintegrable (p * w.p₂) q).congr
    (Eventually.of_forall fun x ↦ by simp only [eval_mul]; ring)

section ShiftAccessors
variable (w : PearsonWeightData) (hA' : w.A + 2 * w.a ≠ 0)
@[simp] theorem PearsonWeightData.shift_a : (w.shift hA').a = w.a := by rfl
@[simp] theorem PearsonWeightData.shift_b : (w.shift hA').b = w.b := by rfl
@[simp] theorem PearsonWeightData.shift_c : (w.shift hA').c = w.c := by rfl
@[simp] theorem PearsonWeightData.shift_A : (w.shift hA').A = w.A + 2 * w.a := by rfl
@[simp] theorem PearsonWeightData.shift_B : (w.shift hA').B = w.B + w.b := by rfl
@[simp] theorem PearsonWeightData.shift_lo : (w.shift hA').lo = w.lo := by rfl
@[simp] theorem PearsonWeightData.shift_hi : (w.shift hA').hi = w.hi := by rfl
@[simp] theorem PearsonWeightData.shift_u (x : ℝ) : (w.shift hA').u x = w.p₂.eval x * w.u x := by
  rfl
@[simp] theorem PearsonWeightData.shift_p₂ : (w.shift hA').p₂ = w.p₂ := by rfl
@[simp] theorem PearsonWeightData.shift_p₁ : (w.shift hA').p₁ = w.p₁ + w.p₂.derivative := by
  ext n; rcases n with _ | _ | n <;> simp [PearsonWeightData.p₁_def]
end ShiftAccessors

end PearsonWeightDataSection

/-! ### 3. Positivity and Quasi-Definiteness for Positive Pearson Weights -/

section PositivityAndQuasiDefiniteness

private lemma exists_eval_ne_zero_in_pearsonDomain (w : PearsonWeightData) {p : ℝ[X]}
    (hp : p ≠ 0) : ∃ x₀ ∈ pearsonDomain w.lo w.hi, p.eval x₀ ≠ 0 := by
  by_contra h; push Not at h
  obtain ⟨m, hm⟩ := pearsonDomain_nonempty w.hlo_lt_hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_pearsonDomain w.lo w.hi) m hm
  let seq : ℕ → ℝ := fun n ↦ m + r / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ pearsonDomain w.lo w.hi := fun n ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (div_pos hr (by positivity))]
    exact div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hseq_inj : Function.Injective seq := fun i j hij ↦ by
    have hdiv : r / ((i : ℝ) + 2) = r / ((j : ℝ) + 2) := by dsimp only [seq] at hij; linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at hdiv
    exact Nat.cast_injective (R := ℝ) (by linarith [mul_left_cancel₀ hr.ne' hdiv.symm])
  have hsub : (range (p.natDegree + 1)).image seq ⊆ p.roots.toFinset := fun x hx ↦ by
    obtain ⟨n, -, rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]; exact h (seq n) (hseq_mem n)
  have hcard : p.natDegree + 1 ≤ p.natDegree :=
    calc p.natDegree + 1 = ((range (p.natDegree + 1)).image seq).card := by
          rw [card_image_of_injective _ hseq_inj, card_range]
      _ ≤ p.roots.toFinset.card := card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- Strict positivity of `⟨p, p⟩_{u_γ}` for every nonzero polynomial `p` when `u_γ > 0` on
`pearsonDomain w.lo w.hi` (`paper.tex:1205`). -/
theorem PearsonWeightData.bilinearForm_self_pos (w : PearsonWeightData)
    (hu_pos : ∀ x ∈ pearsonDomain w.lo w.hi, 0 < w.u x) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < w.bilinearForm p p := by
  rw [w.bilinearForm_eq_setIntegral]
  let f : ℝ → ℝ := fun x ↦ p.eval x * p.eval x * w.u x
  have hf_nonneg : ∀ x ∈ pearsonDomain w.lo w.hi, 0 ≤ f x := fun x hx ↦
    mul_nonneg (mul_self_nonneg (p.eval x)) (hu_pos x hx).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem (measurableSet_pearsonDomain w.lo w.hi) hf_nonneg)
    (w.hintegrable p p).integrableOn]
  obtain ⟨x₀, hx₀, hp₀⟩ := exists_eval_ne_zero_in_pearsonDomain w hp
  have hf_cont : ContinuousAt f x₀ :=
    ((p.hasDerivAt x₀).continuousAt.mul (p.hasDerivAt x₀).continuousAt).mul
      (w.hu_diff x₀ hx₀).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (hf_cont.eventually (Ioi_mem_nhds (mul_pos (mul_self_pos.mpr hp₀)
      (hu_pos x₀ hx₀)))) ((isOpen_pearsonDomain w.lo w.hi).mem_nhds hx₀)
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hr) (measure_mono fun x hx ↦ ?_)
  exact ⟨Function.mem_support.mpr (hball hx).1.ne', (hball hx).2⟩

/-- Positive definiteness of every leading principal `N × N` submatrix of the Gram matrix of a
strictly positive Pearson weight (`paper.tex:1205`). -/
theorem PearsonWeightData.leadingPrincipal_posDef (w : PearsonWeightData)
    (hu_pos : ∀ x ∈ pearsonDomain w.lo w.hi, 0 < w.u x) (N : ℕ) :
    (Matrix.leadingPrincipal (gramMatrix w.bilinearForm) N).PosDef := by
  let M := Matrix.leadingPrincipal (gramMatrix w.bilinearForm) N
  have hHerm : M.IsHermitian := by
    ext i j
    simp only [M, Matrix.conjTranspose_apply, star_trivial, Matrix.leadingPrincipal_apply,
      gramMatrix_apply]
    exact w.bilinearForm_symm (X ^ j.val) (X ^ i.val)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  let P : ℝ[X] := ∑ i : Fin N, C (v i) * X ^ i.val
  have hP_ne : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext h0)
    intro hP0
    have hcoeff := congrArg (fun Q : ℝ[X] ↦ Q.coeff i₀.val) hP0
    rw [coeff_zero, finsetSum_coeff, sum_eq_single i₀] at hcoeff
    · simp only [coeff_C_mul_X_pow, ↓reduceIte] at hcoeff; exact hi₀ hcoeff
    · intro i _ hii₀
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hii₀]
    · intro hnot; exact absurd (mem_univ i₀) hnot
  have hquad : star v ⬝ᵥ (M *ᵥ v) = w.bilinearForm P P := by
    have hP_eval : P = ∑ i : Fin N, v i • (X ^ i.val : ℝ[X]) :=
      sum_congr rfl fun i _ ↦ (smul_eq_C_mul _).symm
    calc star v ⬝ᵥ (M *ᵥ v)
        = ∑ i : Fin N, ∑ j : Fin N, v i * (v j * w.bilinearForm (X ^ i.val) (X ^ j.val)) := by
          simp only [dotProduct, Matrix.mulVec, star_trivial, M, Matrix.leadingPrincipal_apply,
            gramMatrix_apply]
          refine sum_congr rfl fun i _ ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
      _ = w.bilinearForm P P := by
          rw [hP_eval]
          simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
          rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; exact w.bilinearForm_self_pos hu_pos hP_ne

/-- Every strictly positive Pearson weight induces a quasi-definite bilinear form
(`paper.tex:1205`). -/
theorem PearsonWeightData.isQuasiDefinite_of_pos (w : PearsonWeightData)
    (hu_pos : ∀ x ∈ pearsonDomain w.lo w.hi, 0 < w.u x) :
    IsQuasiDefinite w.bilinearForm :=
  (isQuasiDefinite_iff _).mpr fun N ↦ (w.leadingPrincipal_posDef hu_pos N).det_pos.ne'

/-- Shifting a strictly positive Pearson weight preserves positivity on `pearsonDomain` whenever
`p₂ > 0` on `pearsonDomain`. -/
theorem PearsonWeightData.shift_hu_pos (w : PearsonWeightData) (hA' : w.A + 2 * w.a ≠ 0)
    (hu_pos : ∀ x ∈ pearsonDomain w.lo w.hi, 0 < w.u x)
    (hp₂_pos : ∀ x ∈ pearsonDomain w.lo w.hi, 0 < w.p₂.eval x) :
    ∀ x ∈ pearsonDomain (w.shift hA').lo (w.shift hA').hi, 0 < (w.shift hA').u x :=
  fun x hx ↦ mul_pos (hp₂_pos x hx) (hu_pos x hx)

end PositivityAndQuasiDefiniteness

/-! ### 4. Concrete Classical Weights: Hermite, Laguerre, and Jacobi -/

section ConcreteClassicalWeights

/-- Hermite weight `u(x) = exp(-x²)` on `(-∞, ∞)` with `p₂(x) = 1` and `p₁(x) = -2x`
(`A = -2, B = 0`, `paper.tex:1220`). -/
def hermitePearsonWeight : PearsonWeightData where
  a := 0; b := 0; c := 1; A := -2; B := 0; hA := by norm_num
  lo := ⊥; hi := ⊤; hlo_lt_hi := bot_lt_top
  u := fun x ↦ Real.exp (-x ^ 2)
  hu_zero_of_not_mem := fun x hx ↦ by simp at hx
  hu_diff := fun x _ ↦ by fun_prop
  hpearson := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * x) x :=
      (hasDerivAt_pow 2 x).neg.congr_deriv (by simp)
    have hd : deriv (fun t : ℝ ↦ Real.exp (-t ^ 2)) x = -2 * x * Real.exp (-x ^ 2) := by
      rw [h1.exp.deriv]; ring
    simp [hd]
  htendsto_lo := by
    rw [comap_coe_nhdsWithin_Ioi_bot]
    have hhi : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    exact (hhi.comp tendsto_neg_atBot_atTop).congr fun x ↦ by
      dsimp only [Function.comp_apply]; simp
  htendsto_hi := by
    rw [comap_coe_nhdsWithin_Iio_top]
    exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).congr fun x ↦ by simp
  hintegrable := fun p q ↦
    (Polynomial.integrable_eval_mul_exp_neg_sq (p * q)).congr
      (Eventually.of_forall fun x ↦ by simp [eval_mul])

@[simp] theorem hermitePearsonWeight_a : hermitePearsonWeight.a = 0 := by rfl
@[simp] theorem hermitePearsonWeight_b : hermitePearsonWeight.b = 0 := by rfl
@[simp] theorem hermitePearsonWeight_c : hermitePearsonWeight.c = 1 := by rfl
@[simp] theorem hermitePearsonWeight_A : hermitePearsonWeight.A = -2 := by rfl
@[simp] theorem hermitePearsonWeight_B : hermitePearsonWeight.B = 0 := by rfl
@[simp] theorem hermitePearsonWeight_lo : hermitePearsonWeight.lo = ⊥ := by rfl
@[simp] theorem hermitePearsonWeight_hi : hermitePearsonWeight.hi = ⊤ := by rfl
@[simp] theorem hermitePearsonWeight_u (x : ℝ) :
    hermitePearsonWeight.u x = Real.exp (-x ^ 2) := by rfl
@[simp] theorem hermitePearsonWeight_p₂ : hermitePearsonWeight.p₂ = 1 := by
  simp [PearsonWeightData.p₂_def]
@[simp] theorem hermitePearsonWeight_p₁ : hermitePearsonWeight.p₁ = -(2 * X) := by
  rw [PearsonWeightData.p₁_def]; simp [map_ofNat]

theorem hermitePearsonWeight_hu_pos :
    ∀ x ∈ pearsonDomain hermitePearsonWeight.lo hermitePearsonWeight.hi,
      0 < hermitePearsonWeight.u x :=
  fun x _ ↦ by rw [hermitePearsonWeight_u]; exact Real.exp_pos (-x ^ 2)

theorem hermitePearsonWeight_isQuasiDefinite :
    IsQuasiDefinite hermitePearsonWeight.bilinearForm :=
  hermitePearsonWeight.isQuasiDefinite_of_pos hermitePearsonWeight_hu_pos

theorem hermitePearsonWeight_shift
    (hA' : hermitePearsonWeight.A + 2 * hermitePearsonWeight.a ≠ 0) :
    hermitePearsonWeight.shift hA' = hermitePearsonWeight :=
  PearsonWeightData.ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (funext fun x ↦ by simp)

theorem hermitePearsonWeight_A_add_mul_a_lt_zero (k : ℕ) :
    hermitePearsonWeight.A + (k : ℝ) * hermitePearsonWeight.a < 0 := by simp

/-- Zeroth squared norm `H_0 = √π` for Hermite polynomials (`paper.tex:1321`). -/
theorem hermitePearsonWeight_H_zero :
    hermitePearsonWeight.bilinearForm 1 1 = Real.sqrt Real.pi := by
  simp only [PearsonWeightData.bilinearForm_apply, eval_one, one_mul, hermitePearsonWeight_u]
  simpa using integral_gaussian (1 : ℝ)

private lemma laguerre_u_eventuallyEq (α : ℝ) {x : ℝ} (hx : 0 < x) :
    (fun t ↦ if 0 < t then t ^ α * Real.exp (-t) else 0) =ᶠ[nhds x]
      fun t ↦ t ^ α * Real.exp (-t) := by
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp ht) h

private lemma laguerre_p₂_mul_u_eq (α : ℝ) {x : ℝ} (hx : 0 < x) :
    (C (0 : ℝ) * X ^ 2 + C 1 * X + C 0).eval x *
        (if 0 < x then x ^ α * Real.exp (-x) else 0) =
      x ^ (α + 1) * Real.exp (-x) := by
  have hite : (if 0 < x then x ^ α * Real.exp (-x) else 0) = x ^ α * Real.exp (-x) :=
    ite_eq_left_iff.mpr fun h ↦ absurd hx h
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, zero_add, one_mul, add_zero,
    hite]
  rw [Real.rpow_add hx, Real.rpow_one]; ring

private lemma tendsto_exp_neg_half_atTop :
    Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 2) * t)) atTop (nhds 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_id))).congr
    fun t ↦ by dsimp only [Function.comp_apply, id_eq]; ring_nf

/-- Laguerre weight `u_α(x) = x^α exp(-x)` on `(0, ∞)` (`α > -1`) with `p₂(x) = x` and
`p₁(x) = α - x` (`A = -1, B = α + 1`, `paper.tex:1221`). -/
def laguerrePearsonWeight (α : ℝ) (hα : -1 < α) : PearsonWeightData where
  a := 0; b := 1; c := 0; A := -1; B := α + 1; hA := by norm_num
  lo := (0 : ℝ); hi := ⊤; hlo_lt_hi := EReal.coe_lt_top 0
  u := fun x ↦ if 0 < x then x ^ α * Real.exp (-x) else 0
  hu_zero_of_not_mem := fun x hx ↦ by
    rw [pearsonDomain_coe_top, Set.mem_Ioi] at hx
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  hu_diff := fun x hx ↦ by
    rw [pearsonDomain_coe_top, Set.mem_Ioi] at hx
    exact ((Real.differentiableAt_rpow_const_of_ne α hx.ne').mul
      (by fun_prop)).congr_of_eventuallyEq (laguerre_u_eventuallyEq α hx)
  hpearson := fun x hx ↦ by
    rw [pearsonDomain_coe_top, Set.mem_Ioi] at hx
    have hd : deriv (fun t ↦ if 0 < t then t ^ α * Real.exp (-t) else 0) x =
        α * x ^ (α - 1) * Real.exp (-x) + x ^ α * (-Real.exp (-x)) := by
      rw [(laguerre_u_eventuallyEq α hx).deriv_eq]
      exact ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).mul
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg |>.congr_deriv (by simp))).deriv
    have hite : (if 0 < x then x ^ α * Real.exp (-x) else 0) = x ^ α * Real.exp (-x) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hx h
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, zero_add, one_mul, add_zero,
      hite, hd]
    have hpow : x * x ^ (α - 1) = x ^ α := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx, add_sub_cancel]
    calc x * (α * x ^ (α - 1) * Real.exp (-x) + x ^ α * -Real.exp (-x))
        = (α * (x * x ^ (α - 1)) - x * x ^ α) * Real.exp (-x) := by ring
      _ = ((-1 - 2 * 0) * x + (α + 1 - 1)) * (x ^ α * Real.exp (-x)) := by rw [hpow]; ring
  htendsto_lo := by
    rw [comap_coe_nhdsWithin_Ioi_coe]
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (α + 1)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((0 : ℝ) ^ (α + 1))) :=
      (Real.continuous_rpow_const (by linarith)).continuousWithinAt
    rw [Real.zero_rpow (by linarith)] at h1
    refine (by simpa using h1.mul (Real.continuous_exp.comp continuous_neg).continuousWithinAt :
      Tendsto (fun x : ℝ ↦ x ^ (α + 1) * Real.exp (-x)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (laguerre_p₂_mul_u_eq α (Set.mem_Ioi.mp hx)).symm
  htendsto_hi := by
    rw [comap_coe_nhdsWithin_Iio_top]
    refine ((Real.Gamma_integrand_isLittleO (α + 1)).trans_tendsto
      tendsto_exp_neg_half_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [laguerre_p₂_mul_u_eq α hx]; ring
  hintegrable := fun p q ↦ by
    have hint := (Polynomial.integrableOn_poly_mul_laguerreWeight hα (p * q)).integrable_indicator
      measurableSet_Ioi
    refine hint.congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
        ite_eq_left_iff.mpr fun h ↦ absurd hx h, eval_mul]
    · simp [Set.mem_Ioi.not.mpr hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

section LaguerreAccessors
variable (α : ℝ) (hα : -1 < α)
@[simp] theorem laguerrePearsonWeight_a : (laguerrePearsonWeight α hα).a = 0 := by rfl
@[simp] theorem laguerrePearsonWeight_b : (laguerrePearsonWeight α hα).b = 1 := by rfl
@[simp] theorem laguerrePearsonWeight_c : (laguerrePearsonWeight α hα).c = 0 := by rfl
@[simp] theorem laguerrePearsonWeight_A : (laguerrePearsonWeight α hα).A = -1 := by rfl
@[simp] theorem laguerrePearsonWeight_B : (laguerrePearsonWeight α hα).B = α + 1 := by rfl
@[simp] theorem laguerrePearsonWeight_lo : (laguerrePearsonWeight α hα).lo = (0 : ℝ) := by rfl
@[simp] theorem laguerrePearsonWeight_hi : (laguerrePearsonWeight α hα).hi = ⊤ := by rfl
@[simp] theorem laguerrePearsonWeight_u (x : ℝ) :
    (laguerrePearsonWeight α hα).u x = if 0 < x then x ^ α * Real.exp (-x) else 0 := by rfl
@[simp] theorem laguerrePearsonWeight_p₂ : (laguerrePearsonWeight α hα).p₂ = X := by
  simp [PearsonWeightData.p₂_def]
@[simp] theorem laguerrePearsonWeight_p₁ : (laguerrePearsonWeight α hα).p₁ = C α - X := by
  simp [PearsonWeightData.p₁_def]; ring
end LaguerreAccessors

theorem laguerrePearsonWeight_hu_pos (α : ℝ) (hα : -1 < α) :
    ∀ x ∈ pearsonDomain (laguerrePearsonWeight α hα).lo (laguerrePearsonWeight α hα).hi,
      0 < (laguerrePearsonWeight α hα).u x := by
  intro x hx
  rw [laguerrePearsonWeight_lo, laguerrePearsonWeight_hi, pearsonDomain_coe_top, Set.mem_Ioi] at hx
  rw [laguerrePearsonWeight_u, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  exact mul_pos (Real.rpow_pos_of_pos hx α) (Real.exp_pos (-x))

theorem laguerrePearsonWeight_isQuasiDefinite (α : ℝ) (hα : -1 < α) :
    IsQuasiDefinite (laguerrePearsonWeight α hα).bilinearForm :=
  (laguerrePearsonWeight α hα).isQuasiDefinite_of_pos (laguerrePearsonWeight_hu_pos α hα)

theorem laguerrePearsonWeight_shift (α : ℝ) (hα : -1 < α)
    (hA' : (laguerrePearsonWeight α hα).A + 2 * (laguerrePearsonWeight α hα).a ≠ 0) :
    (laguerrePearsonWeight α hα).shift hA' = laguerrePearsonWeight (α + 1) (by linarith) := by
  refine PearsonWeightData.ext (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (funext fun x ↦ ?_)
  simp only [PearsonWeightData.shift_u, laguerrePearsonWeight_p₂, eval_X, laguerrePearsonWeight_u]
  by_cases hx : 0 < x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      Real.rpow_add hx, Real.rpow_one]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
      mul_zero]

theorem laguerrePearsonWeight_A_add_mul_a_lt_zero (α : ℝ) (hα : -1 < α) (k : ℕ) :
    (laguerrePearsonWeight α hα).A + (k : ℝ) * (laguerrePearsonWeight α hα).a < 0 := by simp

/-- Zeroth squared norm `H_0 = Γ(α + 1)` for Laguerre polynomials (`paper.tex:1329`). -/
theorem laguerrePearsonWeight_H_zero (α : ℝ) (hα : -1 < α) :
    (laguerrePearsonWeight α hα).bilinearForm 1 1 = Real.Gamma (α + 1) := by
  rw [PearsonWeightData.bilinearForm_eq_setIntegral, laguerrePearsonWeight_lo,
    laguerrePearsonWeight_hi, pearsonDomain_coe_top]
  have heq : ∫ x in Set.Ioi (0 : ℝ),
        (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval x * (laguerrePearsonWeight α hα).u x =
      ∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ α 0).eval x * (genLaguerre ℝ α 0).eval x * (x ^ α * Real.exp (-x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [laguerrePearsonWeight_u, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hx) h,
      genLaguerre_zero]
  rw [heq, Polynomial.integral_genLaguerre_mul hα 0 0]; simp

private lemma jacobi_u_eventuallyEq (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (fun t ↦ if t ∈ Set.Ioo (-1) 1 then (1 - t) ^ α * (1 + t) ^ β else 0) =ᶠ[nhds x]
      fun t ↦ (1 - t) ^ α * (1 + t) ^ β := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma jacobi_p₂_mul_u_eq (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (C (-1 : ℝ) * X ^ 2 + C 0 * X + C 1).eval x *
        (if x ∈ Set.Ioo (-1) 1 then (1 - x) ^ α * (1 + x) ^ β else 0) =
      (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) := by
  have hite : (if x ∈ Set.Ioo (-1) 1 then (1 - x) ^ α * (1 + x) ^ β else 0) =
      (1 - x) ^ α * (1 + x) ^ β := ite_eq_left_iff.mpr fun h ↦ absurd hx h
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, add_zero, hite]
  rw [show -1 * x ^ 2 + 1 = (1 - x) * (1 + x) by ring,
    Real.rpow_add (sub_pos.mpr hx.2), Real.rpow_one,
    Real.rpow_add (by linarith [hx.1]), Real.rpow_one]; ring

/-- Jacobi weight `u_{α,β}(x) = (1 - x)^α (1 + x)^β` on `(-1, 1)` (`α, β > -1`) with
`p₂(x) = 1 - x²` and `p₁(x) = -[(α - β) + (α + β)x]`
(`A = -(α + β + 2), B = -(α - β)`, `paper.tex:1222`). -/
def jacobiPearsonWeight (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) : PearsonWeightData where
  a := -1; b := 0; c := 1; A := -(α + β + 2); B := -(α - β); hA := by linarith
  lo := (-1 : ℝ); hi := (1 : ℝ); hlo_lt_hi := EReal.coe_lt_coe_iff.mpr (by norm_num)
  u := fun x ↦ if x ∈ Set.Ioo (-1) 1 then (1 - x) ^ α * (1 + x) ^ β else 0
  hu_zero_of_not_mem := fun x hx ↦ by
    rw [pearsonDomain_coe_coe] at hx; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  hu_diff := fun x hx ↦ by
    rw [pearsonDomain_coe_coe] at hx
    exact ((((hasDerivAt_id x).const_sub 1).differentiableAt.rpow_const
      (Or.inl (by simp [id]; linarith [hx.2]))).mul
      (((hasDerivAt_id x).const_add 1).differentiableAt.rpow_const
      (Or.inl (by simp [id]; linarith [hx.1])))).congr_of_eventuallyEq
      (jacobi_u_eventuallyEq α β hx)
  hpearson := fun x hx ↦ by
    rw [pearsonDomain_coe_coe] at hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hd : deriv (fun t ↦ if t ∈ Set.Ioo (-1) 1 then (1 - t) ^ α * (1 + t) ^ β else 0) x =
        -α * (1 - x) ^ (α - 1) * (1 + x) ^ β + (1 - x) ^ α * (β * (1 + x) ^ (β - 1)) := by
      rw [(jacobi_u_eventuallyEq α β hx).deriv_eq]
      exact ((((Real.hasDerivAt_rpow_const (p := α) (Or.inl h1x.ne')).comp x
        ((hasDerivAt_id x).const_sub 1)).congr_deriv (by ring)).mul
        (((Real.hasDerivAt_rpow_const (p := β) (Or.inl hx1.ne')).comp x
        ((hasDerivAt_id x).const_add 1)).congr_deriv (by ring))).deriv
    have hite : (if x ∈ Set.Ioo (-1) 1 then (1 - x) ^ α * (1 + x) ^ β else 0) =
        (1 - x) ^ α * (1 + x) ^ β := ite_eq_left_iff.mpr fun h ↦ absurd hx h
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, add_zero, hite, hd]
    have hr1 : (1 - x) * (1 - x) ^ (α - 1) = (1 - x) ^ α := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 - x)]
      rw [← Real.rpow_add h1x, add_sub_cancel]
    have hr2 : (1 + x) * (1 + x) ^ (β - 1) = (1 + x) ^ β := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 + x)]
      rw [← Real.rpow_add hx1, add_sub_cancel]
    rw [show -1 * x ^ 2 + 1 = (1 - x) * (1 + x) by ring]
    calc (1 - x) * (1 + x) *
          (-α * (1 - x) ^ (α - 1) * (1 + x) ^ β + (1 - x) ^ α * (β * (1 + x) ^ (β - 1)))
        = -α * (1 + x) * ((1 - x) * (1 - x) ^ (α - 1)) * (1 + x) ^ β +
            β * (1 - x) * (1 - x) ^ α * ((1 + x) * (1 + x) ^ (β - 1)) := by ring
      _ = ((-(α + β + 2) - 2 * -1) * x + (-(α - β) - 0)) *
            ((1 - x) ^ α * (1 + x) ^ β) := by rw [hr1, hr2]; ring
  htendsto_lo := by
    rw [comap_coe_nhdsWithin_Ioi_coe]
    have h1 : Tendsto (fun x : ℝ ↦ (1 - x) ^ (α + 1))
        (nhdsWithin (-1) (Set.Ioi (-1))) (nhds ((1 - (-1 : ℝ)) ^ (α + 1))) :=
      ((Real.continuous_rpow_const (by linarith : 0 ≤ α + 1)).comp
        (continuous_const.sub continuous_id)).continuousWithinAt
    have h2 : Tendsto (fun x : ℝ ↦ (1 + x) ^ (β + 1))
        (nhdsWithin (-1) (Set.Ioi (-1))) (nhds ((1 + (-1 : ℝ)) ^ (β + 1))) :=
      ((Real.continuous_rpow_const (by linarith : 0 ≤ β + 1)).comp
        (continuous_const.add continuous_id)).continuousWithinAt
    rw [show (1 : ℝ) + (-1 : ℝ) = 0 by ring, Real.zero_rpow (by linarith)] at h2
    refine (by simpa using h1.mul h2 :
      Tendsto (fun x : ℝ ↦ (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1))
        (nhdsWithin (-1) (Set.Ioi (-1))) (nhds 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with x hx1 hx2
    exact (jacobi_p₂_mul_u_eq α β ⟨hx1, hx2⟩).symm
  htendsto_hi := by
    rw [comap_coe_nhdsWithin_Iio_coe]
    have h1 : Tendsto (fun x : ℝ ↦ (1 - x) ^ (α + 1))
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 - (1 : ℝ)) ^ (α + 1))) :=
      ((Real.continuous_rpow_const (by linarith : 0 ≤ α + 1)).comp
        (continuous_const.sub continuous_id)).continuousWithinAt
    have h2 : Tendsto (fun x : ℝ ↦ (1 + x) ^ (β + 1))
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 + (1 : ℝ)) ^ (β + 1))) :=
      ((Real.continuous_rpow_const (by linarith : 0 ≤ β + 1)).comp
        (continuous_const.add continuous_id)).continuousWithinAt
    rw [sub_self, Real.zero_rpow (by linarith)] at h1
    refine (by simpa using h1.mul h2 :
      Tendsto (fun x : ℝ ↦ (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)),
      self_mem_nhdsWithin] with x hx1 hx2
    exact (jacobi_p₂_mul_u_eq α β ⟨hx1, hx2⟩).symm
  hintegrable := fun p q ↦ by
    have hcont : Continuous fun x : ℝ ↦ p.eval x * q.eval x :=
      continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt.mul
        (q.hasDerivAt x).continuousAt
    have hint := Polynomial.intervalIntegrable_jacobiWeight_mul hα hβ hcont.continuousOn
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hint
    refine (hint.integrable_indicator measurableSet_Ioo).congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ioo (-1) 1
    · simp only [Set.indicator_of_mem hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; ring
    · simp [hx]

section JacobiAccessors
variable (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
@[simp] theorem jacobiPearsonWeight_a : (jacobiPearsonWeight α β hα hβ).a = -1 := by rfl
@[simp] theorem jacobiPearsonWeight_b : (jacobiPearsonWeight α β hα hβ).b = 0 := by rfl
@[simp] theorem jacobiPearsonWeight_c : (jacobiPearsonWeight α β hα hβ).c = 1 := by rfl
@[simp] theorem jacobiPearsonWeight_A : (jacobiPearsonWeight α β hα hβ).A = -(α + β + 2) := by rfl
@[simp] theorem jacobiPearsonWeight_B : (jacobiPearsonWeight α β hα hβ).B = -(α - β) := by rfl
@[simp] theorem jacobiPearsonWeight_lo : (jacobiPearsonWeight α β hα hβ).lo = (-1 : ℝ) := by rfl
@[simp] theorem jacobiPearsonWeight_hi : (jacobiPearsonWeight α β hα hβ).hi = (1 : ℝ) := by rfl
@[simp] theorem jacobiPearsonWeight_u (x : ℝ) : (jacobiPearsonWeight α β hα hβ).u x =
    if x ∈ Set.Ioo (-1) 1 then (1 - x) ^ α * (1 + x) ^ β else 0 := by rfl
@[simp] theorem jacobiPearsonWeight_p₂ : (jacobiPearsonWeight α β hα hβ).p₂ = 1 - X ^ 2 := by
  simp [PearsonWeightData.p₂_def]; ring
@[simp] theorem jacobiPearsonWeight_p₁ :
    (jacobiPearsonWeight α β hα hβ).p₁ = -(C (α + β) * X) - C (α - β) := by
  simp [PearsonWeightData.p₁_def]; ring
end JacobiAccessors

theorem jacobiPearsonWeight_hu_pos (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    ∀ x ∈ pearsonDomain (jacobiPearsonWeight α β hα hβ).lo
        (jacobiPearsonWeight α β hα hβ).hi,
      0 < (jacobiPearsonWeight α β hα hβ).u x := by
  intro x hx
  rw [jacobiPearsonWeight_lo, jacobiPearsonWeight_hi, pearsonDomain_coe_coe] at hx
  rw [jacobiPearsonWeight_u, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) α)
    (Real.rpow_pos_of_pos (by linarith [hx.1]) β)

theorem jacobiPearsonWeight_isQuasiDefinite (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    IsQuasiDefinite (jacobiPearsonWeight α β hα hβ).bilinearForm :=
  (jacobiPearsonWeight α β hα hβ).isQuasiDefinite_of_pos
    (jacobiPearsonWeight_hu_pos α β hα hβ)

theorem jacobiPearsonWeight_shift (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    (hA' : (jacobiPearsonWeight α β hα hβ).A +
      2 * (jacobiPearsonWeight α β hα hβ).a ≠ 0) :
    (jacobiPearsonWeight α β hα hβ).shift hA' =
      jacobiPearsonWeight (α + 1) (β + 1) (by linarith) (by linarith) := by
  refine PearsonWeightData.ext (by simp) (by simp) (by simp) (by simp; ring) (by simp)
    (by simp) (by simp) (funext fun x ↦ ?_)
  simp only [PearsonWeightData.shift_u, jacobiPearsonWeight_p₂, eval_sub, eval_one, eval_pow,
    eval_X, jacobiPearsonWeight_u]
  by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      show (1 - x ^ 2) * ((1 - x) ^ α * (1 + x) ^ β) =
        ((1 - x) * (1 - x) ^ α) * ((1 + x) * (1 + x) ^ β) by ring,
      ← Real.rpow_one_add' (sub_pos.mpr hx.2).le (by linarith : 1 + α ≠ 0),
      ← Real.rpow_one_add' (by linarith [hx.1]) (by linarith : 1 + β ≠ 0),
      add_comm 1 α, add_comm 1 β]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
      mul_zero]

theorem jacobiPearsonWeight_A_add_mul_a_lt_zero (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    (k : ℕ) :
    (jacobiPearsonWeight α β hα hβ).A + (k : ℝ) * (jacobiPearsonWeight α β hα hβ).a < 0 := by
  simp; linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Unconditional Beta-function formula for `H_0` of Jacobi polynomials (`-1 < α`, `-1 < β`,
including `α + β + 1 = 0`). -/
theorem jacobiPearsonWeight_H_zero_beta (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    (jacobiPearsonWeight α β hα hβ).bilinearForm 1 1 =
      2 ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1) := by
  rw [PearsonWeightData.bilinearForm_eq_setIntegral, jacobiPearsonWeight_lo,
    jacobiPearsonWeight_hi, pearsonDomain_coe_coe]
  have heq : ∫ x in Set.Ioo (-1 : ℝ) 1,
        (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval x * (jacobiPearsonWeight α β hα hβ).u x =
      ∫ x in Set.Ioo (-1 : ℝ) 1,
        (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β 0).eval x) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [jacobiPearsonWeight_u, ite_eq_left_iff.mpr fun h ↦ absurd hx h, jacobiPoly_zero]; simp
  rw [heq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact Polynomial.integral_jacobiPoly_zero_sq hα hβ

/-- Gamma-function formula for `H_0` of Jacobi polynomials (`paper.tex:1338`) when
`α + β + 1 ≠ 0`. -/
theorem jacobiPearsonWeight_H_zero (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    (hsum : α + β + 1 ≠ 0) :
    (jacobiPearsonWeight α β hα hβ).bilinearForm 1 1 =
      Real.Gamma (α + 1) * Real.Gamma (β + 1) * 2 ^ (α + β + 1) /
        ((α + β + 1) * Real.Gamma (α + β + 1)) := by
  rw [jacobiPearsonWeight_H_zero_beta α β hα hβ, ProbabilityTheory.beta,
    show α + 1 + (β + 1) = (α + β + 1) + 1 by ring, Real.Gamma_add_one hsum]
  ring

end ConcreteClassicalWeights

end Papers.arxiv_1907_04280
