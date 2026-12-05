module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Set Gordon Min-Max Comparison Inequality

Proves Gordon's Gaussian min-max comparison inequality on finite index sets `ι × κ` via smooth
log-sum-exp approximation and Kahane–Gordon trigonometric Gaussian interpolation
`W(τ) = cos τ · v + sin τ · u` with Stein's integration by parts (`CslibFrontier`).

This provides the key Gaussian comparison engine used in our unconditional proof of the
Narayanan–Nelson Terminal Johnson–Lindenstrauss lemma (Theorem 3.1 of `arXiv:1907.06857`).

## Main results

* `Papers.arxiv_1907_06857.gordon_minmax_le`: if Gaussian vector families `u` and `v` indexed
  by `ι × κ` satisfy `⟪u (i, j₁), u (i, j₂)⟫ = ⟪v (i, j₁), v (i, j₂)⟫` within every row `i` and
  `⟪v (i₁, j₁), v (i₂, j₂)⟫ ≤ ⟪u (i₁, j₁), u (i₂, j₂)⟫` across distinct rows `i₁ ≠ i₂`, then
  `E[max_i min_j (c i + ⟪u (i, j), g⟫)] ≤ E[max_i min_j (c i + ⟪v (i, j), g'⟫)]`.
-/

public section

namespace Papers.arxiv_1907_06857

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal RealInnerProductSpace BigOperators

/-- Coordinatewise Stein Gaussian integration by parts: `E[z_γ g(z)] = E[∂_γ g(z)]` under
independent standard Gaussian coordinates. -/
private lemma integral_mul_pi_gaussianReal {α : Type*} [Fintype α] [DecidableEq α] (γ : α)
    {g g' : (α → ℝ) → ℝ}
    (hg : ∀ z, HasDerivAt (fun x ↦ g (Function.update z γ x)) (g' z) (z γ))
    (hgi : Integrable g (Measure.pi fun _ : α ↦ gaussianReal 0 1))
    (hzg : Integrable (fun z ↦ z γ * g z) (Measure.pi fun _ : α ↦ gaussianReal 0 1))
    (hg' : Integrable g' (Measure.pi fun _ : α ↦ gaussianReal 0 1)) :
    ∫ z, z γ * g z ∂Measure.pi (fun _ : α ↦ gaussianReal 0 1) =
      ∫ z, g' z ∂Measure.pi (fun _ : α ↦ gaussianReal 0 1) := by
  rw [← integral_integral_update _ hzg γ, ← integral_integral_update _ hg' γ]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_update _ hgi γ, ae_integrable_update _ hzg γ,
    ae_integrable_update _ hg' γ] with z h₁ h₂ h₃
  have hd : ∀ x, HasDerivAt (fun t ↦ g (Function.update z γ t))
      (g' (Function.update z γ x)) x := fun x ↦ by
    simpa only [Function.update_idem, Function.update_self] using hg (Function.update z γ x)
  have hsub : Integrable (fun x ↦ (x - 0) * g (Function.update z γ x)) (gaussianReal 0 1) :=
    h₂.congr (ae_of_all _ fun x ↦ by simp)
  have hstein := integral_sub_mul_gaussianReal (μ := 0) (v := 1) hd h₁ hsub h₃
  have hstein' : ∫ x, x * g (Function.update z γ x) ∂gaussianReal 0 1 =
      ∫ x, g' (Function.update z γ x) ∂gaussianReal 0 1 := by
    simpa only [sub_zero, NNReal.coe_one, one_mul] using hstein
  calc ∫ x, Function.update z γ x γ * g (Function.update z γ x) ∂gaussianReal 0 1
      = ∫ x, x * g (Function.update z γ x) ∂gaussianReal 0 1 := by simp_rw [Function.update_self]
    _ = ∫ x, g' (Function.update z γ x) ∂gaussianReal 0 1 := hstein'

private lemma integrable_abs_coord_pi {α : Type*} [Fintype α] (γ : α) :
    Integrable (fun ω : α → ℝ ↦ |ω γ|) (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  have hpres : MeasurePreserving (Function.eval γ)
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ γ
  have h1 : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 1
  exact (hpres.integrable_comp h1.aestronglyMeasurable).2 h1

/-- Exact finite max-min functional `max_{i : ι} min_{j : κ} (c i + z (i, j))`. -/
private def maxMin {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (c : ι → ℝ) (z : ι × κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦
    Finset.univ.inf' Finset.univ_nonempty fun j : κ ↦ c i + z (i, j)

/-- Smooth log-sum-exp approximation to `maxMin c z` at inverse temperature `β > 0`. -/
private noncomputable def smoothMaxMin {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℝ) (β : ℝ) (z : ι × κ → ℝ) : ℝ :=
  (1 / β) * Real.log (∑ i : ι, (∑ j : κ, Real.exp (-β * (c i + z (i, j))))⁻¹)

private lemma smoothMaxMin_bounds {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (c : ι → ℝ) {β : ℝ} (hβ : 0 < β) (z : ι × κ → ℝ) :
    maxMin c z - Real.log (Fintype.card κ : ℝ) / β ≤ smoothMaxMin c β z ∧
    smoothMaxMin c β z ≤ maxMin c z + Real.log (Fintype.card ι : ℝ) / β := by
  let m : ι → ℝ := fun i ↦ Finset.univ.inf' Finset.univ_nonempty fun j : κ ↦ c i + z (i, j)
  let M : ℝ := maxMin c z
  have hS_pos : ∀ i : ι, 0 < ∑ j : κ, Real.exp (-β * (c i + z (i, j))) := fun i ↦
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hS_lb : ∀ i : ι, Real.exp (-β * m i) ≤ ∑ j : κ, Real.exp (-β * (c i + z (i, j))) := by
    intro i
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : κ ↦ c i + z (i, j))
    rw [show m i = c i + z (i, j₀) from hj₀]
    exact Finset.single_le_sum (f := fun j : κ ↦ Real.exp (-β * (c i + z (i, j))))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
  have hS_ub : ∀ i : ι,
      ∑ j : κ, Real.exp (-β * (c i + z (i, j))) ≤ (Fintype.card κ : ℝ) * Real.exp (-β * m i) := by
    intro i
    calc ∑ j : κ, Real.exp (-β * (c i + z (i, j)))
        ≤ ∑ _j : κ, Real.exp (-β * m i) := by
          refine Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr ?_
          have hle : m i ≤ c i + z (i, j) := Finset.inf'_le _ (Finset.mem_univ j)
          nlinarith
      _ = (Fintype.card κ : ℝ) * Real.exp (-β * m i) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA_pos : 0 < ∑ i : ι, (∑ j : κ, Real.exp (-β * (c i + z (i, j))))⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hS_pos i)) Finset.univ_nonempty
  have hcardK_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := by positivity
  have hcardI_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  constructor
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty m
    have hM_eq : m i₀ = M := hi₀.symm
    have hA_lb : (Fintype.card κ : ℝ)⁻¹ * Real.exp (β * M) ≤
        ∑ i : ι, (∑ j : κ, Real.exp (-β * (c i + z (i, j))))⁻¹ := by
      have h1 : ((Fintype.card κ : ℝ) * Real.exp (-β * m i₀))⁻¹ ≤
          (∑ j : κ, Real.exp (-β * (c i₀ + z (i₀, j))))⁻¹ :=
        inv_anti₀ (hS_pos i₀) (hS_ub i₀)
      have h2 : ((Fintype.card κ : ℝ) * Real.exp (-β * m i₀))⁻¹ =
          (Fintype.card κ : ℝ)⁻¹ * Real.exp (β * M) := by
        rw [mul_inv, ← Real.exp_neg, hM_eq]; congr 2; ring
      rw [← h2]
      exact h1.trans (Finset.single_le_sum (fun i _ ↦ (inv_pos.mpr (hS_pos i)).le)
        (Finset.mem_univ i₀))
    have hlog := Real.log_le_log (by positivity) hA_lb
    rw [Real.log_mul (inv_ne_zero hcardK_pos.ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp] at hlog
    dsimp only [smoothMaxMin]
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / β)
    have hsimp : (1 / β) * (-Real.log (Fintype.card κ : ℝ) + β * M) =
        M - Real.log (Fintype.card κ : ℝ) / β := by
      field_simp; ring
    linarith
  · have hA_ub : ∑ i : ι, (∑ j : κ, Real.exp (-β * (c i + z (i, j))))⁻¹ ≤
        (Fintype.card ι : ℝ) * Real.exp (β * M) := by
      calc ∑ i : ι, (∑ j : κ, Real.exp (-β * (c i + z (i, j))))⁻¹
          ≤ ∑ i : ι, Real.exp (β * m i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 := inv_anti₀ (Real.exp_pos (-β * m i)) (hS_lb i)
            rwa [← Real.exp_neg, neg_mul, neg_neg] at h1
        _ ≤ ∑ _i : ι, Real.exp (β * M) := by
            refine Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_
            have hle : m i ≤ M := Finset.le_sup' m (Finset.mem_univ i)
            nlinarith
        _ = (Fintype.card ι : ℝ) * Real.exp (β * M) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlog := Real.log_le_log hA_pos hA_ub
    rw [Real.log_mul hcardI_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    dsimp only [smoothMaxMin]
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / β)
    have hsimp : (1 / β) * (Real.log (Fintype.card ι : ℝ) + β * M) =
        M + Real.log (Fintype.card ι : ℝ) / β := by
      field_simp; ring
    linarith

private lemma abs_maxMin_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (c : ι → ℝ) (z : ι × κ → ℝ) :
    |maxMin c z| ≤ ∑ p : ι × κ, (|c p.1| + |z p|) := by
  have h1 : ∀ p : ι × κ, |c p.1 + z p| ≤ ∑ q : ι × κ, (|c q.1| + |z q|) := fun p ↦
    (abs_add_le _ _).trans
      (Finset.single_le_sum (f := fun q : ι × κ ↦ |c q.1| + |z q|)
        (fun q _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ p))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : ι ↦ Finset.univ.inf' Finset.univ_nonempty fun j : κ ↦ c i + z (i, j))
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : κ ↦ c i₀ + z (i₀, j))
  have heq : maxMin c z = c i₀ + z (i₀, j₀) := hi₀.trans hj₀
  rw [heq]
  exact h1 (i₀, j₀)

/-- Smooth finite-set Gordon comparison at inverse temperature `β > 0`. -/
private lemma smooth_gordon_le {V V' ι κ : Type*} [Fintype V] [Fintype V'] [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ]
    {u : ι × κ → EuclideanSpace ℝ V} {v : ι × κ → EuclideanSpace ℝ V'}
    (hdiag : ∀ i j₁ j₂, ⟪u (i, j₁), u (i, j₂)⟫ = ⟪v (i, j₁), v (i, j₂)⟫)
    (hoff : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ → ⟪v (i₁, j₁), v (i₂, j₂)⟫ ≤ ⟪u (i₁, j₁), u (i₂, j₂)⟫)
    (c : ι → ℝ) {β : ℝ} (hβ : 0 < β) :
    ∫ ω, smoothMaxMin c β (fun p ↦ ⟪u p, WithLp.toLp 2 (ω ∘ Sum.inr)⟫)
        ∂Measure.pi (fun _ : V' ⊕ V ↦ gaussianReal 0 1) ≤
      ∫ ω, smoothMaxMin c β (fun p ↦ ⟪v p, WithLp.toLp 2 (ω ∘ Sum.inl)⟫)
        ∂Measure.pi (fun _ : V' ⊕ V ↦ gaussianReal 0 1) := by
  classical
  set α := V' ⊕ V
  set P := Measure.pi fun _ : α ↦ gaussianReal 0 1
  let bCoeff : ι × κ → ℝ → α → ℝ := fun p τ γ ↦
    match γ with
    | .inl b => Real.cos τ * v p b
    | .inr a => Real.sin τ * u p a
  let aCoeff : ι × κ → ℝ → α → ℝ := fun p τ γ ↦
    match γ with
    | .inl b => -Real.sin τ * v p b
    | .inr a => Real.cos τ * u p a
  let W : ι × κ → ℝ → (α → ℝ) → ℝ := fun p τ ω ↦ ∑ γ : α, bCoeff p τ γ * ω γ
  let W' : ι × κ → ℝ → (α → ℝ) → ℝ := fun p τ ω ↦ ∑ γ : α, aCoeff p τ γ * ω γ
  have hW0 (p : ι × κ) (ω : α → ℝ) : W p 0 ω = ⟪v p, WithLp.toLp 2 (ω ∘ Sum.inl)⟫ := by
    simp only [W, α, Fintype.sum_sum_type, bCoeff, Real.cos_zero, one_mul, Real.sin_zero, zero_mul,
      Finset.sum_const_zero, add_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Function.comp_apply]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm (v p b) (ω (.inl b))
  have hWpi (p : ι × κ) (ω : α → ℝ) : W p (π / 2) ω = ⟪u p, WithLp.toLp 2 (ω ∘ Sum.inr)⟫ := by
    simp only [W, α, Fintype.sum_sum_type, bCoeff, Real.cos_pi_div_two, zero_mul,
      Finset.sum_const_zero, zero_add, Real.sin_pi_div_two, one_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Function.comp_apply]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm (u p a) (ω (.inr a))
  have hdot (p q : ι × κ) (τ : ℝ) :
      ∑ γ : α, aCoeff p τ γ * bCoeff q τ γ =
        Real.sin τ * Real.cos τ * (⟪u p, u q⟫ - ⟪v p, v q⟫) := by
    simp only [α, Fintype.sum_sum_type, aCoeff, bCoeff, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, mul_sub, Finset.mul_sum]
    rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let C_uv : ℝ := 1 + ∑ p : ι × κ, (‖u p‖ + ‖v p‖)
  have hC_uv_pos : 0 < C_uv := by
    have : 0 ≤ ∑ p : ι × κ, (‖u p‖ + ‖v p‖) :=
      Finset.sum_nonneg fun p _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have habs_coeff (p : ι × κ) (τ : ℝ) (γ : α) :
      |aCoeff p τ γ| ≤ C_uv ∧ |bCoeff p τ γ| ≤ C_uv := by
    have hle_u : ∀ a : V, |u p a| ≤ C_uv := fun a ↦ by
      have h1 : |u p a| ≤ ‖u p‖ := PiLp.norm_apply_le (u p) a
      have h2 : ‖u p‖ ≤ ∑ q : ι × κ, (‖u q‖ + ‖v q‖) :=
        le_trans (le_add_of_nonneg_right (norm_nonneg _))
          (Finset.single_le_sum (fun q _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
            (Finset.mem_univ p))
      linarith
    have hle_v : ∀ b : V', |v p b| ≤ C_uv := fun b ↦ by
      have h1 : |v p b| ≤ ‖v p‖ := PiLp.norm_apply_le (v p) b
      have h2 : ‖v p‖ ≤ ∑ q : ι × κ, (‖u q‖ + ‖v q‖) :=
        le_trans (le_add_of_nonneg_left (norm_nonneg _))
          (Finset.single_le_sum (fun q _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
            (Finset.mem_univ p))
      linarith
    cases γ with
    | inl b =>
      simp only [aCoeff, bCoeff, abs_mul, abs_neg]
      exact ⟨(mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one τ)).trans (hle_v b),
        (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one τ)).trans (hle_v b)⟩
    | inr a =>
      simp only [aCoeff, bCoeff, abs_mul]
      exact ⟨(mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one τ)).trans (hle_u a),
        (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one τ)).trans (hle_u a)⟩
  -- Define smooth energy `e`, row sums `S`, total `A`, weights `qW`, and gradient `GW`.
  let eW : ι → κ → ℝ → (α → ℝ) → ℝ := fun i j τ ω ↦ Real.exp (-β * (c i + W (i, j) τ ω))
  let SW : ι → ℝ → (α → ℝ) → ℝ := fun i τ ω ↦ ∑ j : κ, eW i j τ ω
  let AW : ℝ → (α → ℝ) → ℝ := fun τ ω ↦ ∑ i : ι, (SW i τ ω)⁻¹
  let qW : ι → κ → ℝ → (α → ℝ) → ℝ := fun i j τ ω ↦ eW i j τ ω / SW i τ ω
  let PW : ι → ℝ → (α → ℝ) → ℝ := fun i τ ω ↦ (SW i τ ω)⁻¹ / AW τ ω
  let GW : ι × κ → ℝ → (α → ℝ) → ℝ := fun p τ ω ↦ PW p.1 τ ω * qW p.1 p.2 τ ω
  have heW_pos (i : ι) (j : κ) (τ : ℝ) (ω : α → ℝ) : 0 < eW i j τ ω := Real.exp_pos _
  have hSW_pos (i : ι) (τ : ℝ) (ω : α → ℝ) : 0 < SW i τ ω :=
    Finset.sum_pos (fun j _ ↦ heW_pos i j τ ω) Finset.univ_nonempty
  have hAW_pos (τ : ℝ) (ω : α → ℝ) : 0 < AW τ ω :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hSW_pos i τ ω)) Finset.univ_nonempty
  have hqW_nonneg (i : ι) (j : κ) (τ : ℝ) (ω : α → ℝ) : 0 ≤ qW i j τ ω :=
    div_nonneg (heW_pos i j τ ω).le (hSW_pos i τ ω).le
  have hqW_le_one (i : ι) (j : κ) (τ : ℝ) (ω : α → ℝ) : qW i j τ ω ≤ 1 := by
    rw [div_le_one (hSW_pos i τ ω)]
    exact Finset.single_le_sum (fun j' _ ↦ (heW_pos i j' τ ω).le) (Finset.mem_univ j)
  have hPW_nonneg (i : ι) (τ : ℝ) (ω : α → ℝ) : 0 ≤ PW i τ ω :=
    div_nonneg (inv_pos.mpr (hSW_pos i τ ω)).le (hAW_pos τ ω).le
  have hPW_le_one (i : ι) (τ : ℝ) (ω : α → ℝ) : PW i τ ω ≤ 1 := by
    rw [div_le_one (hAW_pos τ ω)]
    exact Finset.single_le_sum (fun i' _ ↦ (inv_pos.mpr (hSW_pos i' τ ω)).le) (Finset.mem_univ i)
  have hGW_nonneg (p : ι × κ) (τ : ℝ) (ω : α → ℝ) : 0 ≤ GW p τ ω :=
    mul_nonneg (hPW_nonneg p.1 τ ω) (hqW_nonneg p.1 p.2 τ ω)
  have hGW_le_one (p : ι × κ) (τ : ℝ) (ω : α → ℝ) : GW p τ ω ≤ 1 :=
    (mul_le_of_le_one_left (hqW_nonneg p.1 p.2 τ ω) (hPW_le_one p.1 τ ω)).trans
      (hqW_le_one p.1 p.2 τ ω)
  let F : ℝ → (α → ℝ) → ℝ := fun τ ω ↦ smoothMaxMin c β (fun p ↦ W p τ ω)
  let F' : ℝ → (α → ℝ) → ℝ := fun τ ω ↦ ∑ p : ι × κ, W' p τ ω * GW p τ ω
  let Ψ : ℝ → ℝ := fun τ ↦ ∫ ω, F τ ω ∂P
  have hW_cont (p : ι × κ) (τ : ℝ) : Continuous (W p τ) :=
    continuous_finsetSum _ fun γ _ ↦ continuous_const.mul (continuous_apply γ)
  have hW'_cont (p : ι × κ) (τ : ℝ) : Continuous (W' p τ) :=
    continuous_finsetSum _ fun γ _ ↦ continuous_const.mul (continuous_apply γ)
  have heW_cont (i : ι) (j : κ) (τ : ℝ) : Continuous (eW i j τ) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.add (hW_cont (i, j) τ)))
  have hSW_cont (i : ι) (τ : ℝ) : Continuous (SW i τ) :=
    continuous_finsetSum _ fun j _ ↦ heW_cont i j τ
  have hAW_cont (τ : ℝ) : Continuous (AW τ) :=
    continuous_finsetSum _ fun i _ ↦ (hSW_cont i τ).inv₀ fun ω ↦ (hSW_pos i τ ω).ne'
  have hGW_cont (p : ι × κ) (τ : ℝ) : Continuous (GW p τ) :=
    (((hSW_cont p.1 τ).inv₀ fun ω ↦ (hSW_pos p.1 τ ω).ne').div (hAW_cont τ)
      fun ω ↦ (hAW_pos τ ω).ne').mul ((heW_cont p.1 p.2 τ).div (hSW_cont p.1 τ)
      fun ω ↦ (hSW_pos p.1 τ ω).ne')
  have hF_cont (τ : ℝ) : Continuous (F τ) :=
    continuous_const.mul (Real.continuousOn_log.comp_continuous (hAW_cont τ)
      fun ω ↦ (hAW_pos τ ω).ne')
  have hF_int (τ : ℝ) : Integrable (F τ) P := by
    let constB : ℝ := (∑ p : ι × κ, |c p.1|) +
      (Real.log (Fintype.card ι : ℝ) + Real.log (Fintype.card κ : ℝ)) / β
    let dom : (α → ℝ) → ℝ := fun ω ↦
      constB + (Fintype.card (ι × κ) : ℝ) * C_uv * ∑ γ : α, |ω γ|
    have hdom_int : Integrable dom P :=
      (integrable_const constB).add
        ((integrable_finsetSum _ fun γ _ ↦ integrable_abs_coord_pi γ).const_mul _)
    refine hdom_int.mono' (hF_cont τ).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hbd := smoothMaxMin_bounds c hβ (fun p ↦ W p τ ω)
    have hlogI_nn : 0 ≤ Real.log (Fintype.card ι : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
    have hlogK_nn : 0 ≤ Real.log (Fintype.card κ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := κ))
    have habs_F : |F τ ω| ≤ |maxMin c (fun p ↦ W p τ ω)| +
        (Real.log (Fintype.card ι : ℝ) + Real.log (Fintype.card κ : ℝ)) / β := by
      have h1 : |F τ ω - maxMin c (fun p ↦ W p τ ω)| ≤
          (Real.log (Fintype.card ι : ℝ) + Real.log (Fintype.card κ : ℝ)) / β := by
        rw [abs_le]
        constructor
        · have : 0 ≤ Real.log (Fintype.card ι : ℝ) / β := div_nonneg hlogI_nn hβ.le
          linarith [hbd.1, add_div (Real.log (Fintype.card ι : ℝ))
            (Real.log (Fintype.card κ : ℝ)) β]
        · have : 0 ≤ Real.log (Fintype.card κ : ℝ) / β := div_nonneg hlogK_nn hβ.le
          linarith [hbd.2, add_div (Real.log (Fintype.card ι : ℝ))
            (Real.log (Fintype.card κ : ℝ)) β]
      have htri := abs_sub_abs_le_abs_sub (F τ ω) (maxMin c (fun p ↦ W p τ ω))
      linarith
    have hW_le : ∀ p : ι × κ, |W p τ ω| ≤ C_uv * ∑ γ : α, |ω γ| := fun p ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| by
        calc ∑ γ : α, |bCoeff p τ γ * ω γ|
            ≤ ∑ γ : α, C_uv * |ω γ| := Finset.sum_le_sum fun γ _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (habs_coeff p τ γ).2 (abs_nonneg _)
          _ = C_uv * ∑ γ : α, |ω γ| := (Finset.mul_sum _ _ _).symm
    have hmax_le : |maxMin c (fun p ↦ W p τ ω)| ≤
        (∑ p : ι × κ, |c p.1|) + (Fintype.card (ι × κ) : ℝ) * C_uv * ∑ γ : α, |ω γ| := by
      calc |maxMin c (fun p ↦ W p τ ω)|
          ≤ ∑ p : ι × κ, (|c p.1| + |W p τ ω|) := abs_maxMin_le c _
        _ = (∑ p : ι × κ, |c p.1|) + ∑ p : ι × κ, |W p τ ω| := Finset.sum_add_distrib
        _ ≤ (∑ p : ι × κ, |c p.1|) + ∑ _p : ι × κ, (C_uv * ∑ γ : α, |ω γ|) :=
            add_le_add le_rfl (Finset.sum_le_sum fun p _ ↦ hW_le p)
        _ = (∑ p : ι × κ, |c p.1|) + (Fintype.card (ι × κ) : ℝ) * C_uv * ∑ γ : α, |ω γ| := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    dsimp only [dom, constB]
    linarith
  have hderiv_F (ω : α → ℝ) (τ : ℝ) : HasDerivAt (fun r ↦ F r ω) (F' τ ω) τ := by
    have hW_d (p : ι × κ) : HasDerivAt (fun r ↦ W p r ω) (W' p τ ω) τ := by
      refine HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun γ r ↦ bCoeff p r γ * ω γ) (A' := fun γ ↦ aCoeff p τ γ * ω γ) fun γ _ ↦ ?_
      cases γ with
      | inl b =>
        exact (((Real.hasDerivAt_cos τ).mul_const (v p b)).mul_const (ω (.inl b))).congr_deriv
          (by simp [aCoeff])
      | inr a =>
        exact (((Real.hasDerivAt_sin τ).mul_const (u p a)).mul_const (ω (.inr a))).congr_deriv
          (by simp [aCoeff])
    have he_d (i : ι) (j : κ) : HasDerivAt (fun r ↦ eW i j r ω)
        (-β * W' (i, j) τ ω * eW i j τ ω) τ := by
      have harg : HasDerivAt (fun r ↦ -β * (c i + W (i, j) r ω)) (-β * W' (i, j) τ ω) τ := by
        simpa using ((hasDerivAt_const τ (c i)).add (hW_d (i, j))).const_mul (-β)
      exact (harg.exp).congr_deriv (by ring)
    have hS_d (i : ι) : HasDerivAt (fun r ↦ SW i r ω)
        (∑ j : κ, -β * W' (i, j) τ ω * eW i j τ ω) τ :=
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ he_d i j)
    have hSinv_d (i : ι) : HasDerivAt (fun r ↦ (SW i r ω)⁻¹)
        (β * (SW i τ ω)⁻¹ * ∑ j : κ, W' (i, j) τ ω * qW i j τ ω) τ := by
      refine ((hS_d i).inv (hSW_pos i τ ω).ne').congr_deriv ?_
      have hS0 : SW i τ ω ≠ 0 := (hSW_pos i τ ω).ne'
      simp only [qW, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hS0]
    have hA_d : HasDerivAt (fun r ↦ AW r ω)
        (∑ i : ι, β * (SW i τ ω)⁻¹ * ∑ j : κ, W' (i, j) τ ω * qW i j τ ω) τ :=
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hSinv_d i)
    have hlog_d := (hA_d.log (hAW_pos τ ω).ne').const_mul (1 / β)
    refine hlog_d.congr_deriv ?_
    have hA0 : AW τ ω ≠ 0 := (hAW_pos τ ω).ne'
    dsimp only [F', GW, PW]
    rw [Fintype.sum_prod_type]
    have hrhs : (1 / β) *
        ((∑ i : ι, β * (SW i τ ω)⁻¹ * ∑ j : κ, W' (i, j) τ ω * qW i j τ ω) / AW τ ω) =
        ∑ i : ι, ∑ j : κ, W' (i, j) τ ω * ((SW i τ ω)⁻¹ / AW τ ω * qW i j τ ω) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hβ.ne', hA0]
    exact hrhs
  let boundF' : (α → ℝ) → ℝ := fun ω ↦ (Fintype.card (ι × κ) : ℝ) * C_uv * ∑ γ : α, |ω γ|
  have hbound_int : Integrable boundF' P :=
    (integrable_finsetSum _ fun γ _ ↦ integrable_abs_coord_pi γ).const_mul _
  have hF'_le (τ : ℝ) (ω : α → ℝ) : ‖F' τ ω‖ ≤ boundF' ω := by
    rw [Real.norm_eq_abs]
    calc |F' τ ω|
        ≤ ∑ p : ι × κ, |W' p τ ω * GW p τ ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : ι × κ, C_uv * ∑ γ : α, |ω γ| := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hGW_nonneg p τ ω)]
          have hW'le : |W' p τ ω| ≤ C_uv * ∑ γ : α, |ω γ| :=
            (Finset.abs_sum_le_sum_abs _ _).trans <| by
              calc ∑ γ : α, |aCoeff p τ γ * ω γ|
                  ≤ ∑ γ : α, C_uv * |ω γ| := Finset.sum_le_sum fun γ _ ↦ by
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_right (habs_coeff p τ γ).1 (abs_nonneg _)
                _ = C_uv * ∑ γ : α, |ω γ| := (Finset.mul_sum _ _ _).symm
          exact (mul_le_of_le_one_right (abs_nonneg _) (hGW_le_one p τ ω)).trans hW'le
      _ = boundF' ω := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [boundF']; ring
  have hF'_meas (τ : ℝ) : AEStronglyMeasurable (F' τ) P :=
    (continuous_finsetSum _ fun p _ ↦ (hW'_cont p τ).mul (hGW_cont p τ)).aestronglyMeasurable
  have hΨ_deriv (τ : ℝ) : HasDerivAt Ψ (∫ ω, F' τ ω ∂P) τ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds τ one_pos)
      (Eventually.of_forall fun r ↦ (hF_cont r).aestronglyMeasurable) (hF_int τ) (hF'_meas τ)
      (ae_of_all _ fun ω r _ ↦ hF'_le r ω) hbound_int
      (ae_of_all _ fun ω r _ ↦ hderiv_F ω r)).2
  -- Show `deriv Ψ τ ≤ 0` for `τ ∈ Ioo 0 (π / 2)` via coordinatewise Stein IBP.
  have hΨ_nonpos : ∀ τ ∈ Ioo (0 : ℝ) (π / 2), deriv Ψ τ ≤ 0 := by
    intro τ hτ
    rw [(hΨ_deriv τ).deriv]
    have h2pi_le : τ ≤ π := hτ.2.le.trans (by linarith [pi_pos])
    have hsin : 0 ≤ Real.sin τ := Real.sin_nonneg_of_nonneg_of_le_pi hτ.1.le h2pi_le
    have hcos : 0 ≤ Real.cos τ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hτ.1, pi_pos], hτ.2.le⟩
    have hF'_eq (ω : α → ℝ) :
        F' τ ω = ∑ p : ι × κ, ∑ γ : α, aCoeff p τ γ * (ω γ * GW p τ ω) := by
      dsimp only [F', W']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ ↦ by ring
    have hGW_int (p : ι × κ) : Integrable (GW p τ) P :=
      (integrable_const (1 : ℝ)).mono' (hGW_cont p τ).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hGW_nonneg p τ ω)]
          exact hGW_le_one p τ ω)
    have hzGW_int (p : ι × κ) (γ : α) : Integrable (fun ω ↦ ω γ * GW p τ ω) P :=
      (integrable_abs_coord_pi γ).mono'
        ((continuous_apply γ).mul (hGW_cont p τ)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hGW_nonneg p τ ω)]
          exact mul_le_of_le_one_right (abs_nonneg _) (hGW_le_one p τ ω))
    -- Explicit partial derivative `∂_{ω γ} GW p τ ω`.
    let dGW : ι × κ → α → (α → ℝ) → ℝ := fun p γ ω ↦
      GW p τ ω * (-β * bCoeff p τ γ +
        2 * β * (∑ j' : κ, bCoeff (p.1, j') τ γ * qW p.1 j' τ ω) -
        β * (∑ q : ι × κ, bCoeff q τ γ * GW q τ ω))
    have hdGW_deriv (p : ι × κ) (γ : α) (ω : α → ℝ) :
        HasDerivAt (fun x ↦ GW p τ (Function.update ω γ x)) (dGW p γ ω) (ω γ) := by
      have hW_upd (q : ι × κ) :
          HasDerivAt (fun x ↦ W q τ (Function.update ω γ x)) (bCoeff q τ γ) (ω γ) := by
        have heq : (fun x ↦ W q τ (Function.update ω γ x)) =
            fun x ↦ bCoeff q τ γ * x + ∑ δ ∈ Finset.univ.erase γ, bCoeff q τ δ * ω δ := by
          funext x
          simp only [W, ← Finset.add_sum_erase _ _ (Finset.mem_univ γ), Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun δ hδ ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hδ)]
        rw [heq]
        exact (((hasDerivAt_id' (ω γ)).const_mul (bCoeff q τ γ)).add_const _).congr_deriv
          (mul_one _)
      have he_upd (i : ι) (j : κ) :
          HasDerivAt (fun x ↦ eW i j τ (Function.update ω γ x))
            (-β * bCoeff (i, j) τ γ * eW i j τ ω) (ω γ) := by
        have harg : HasDerivAt (fun x ↦ -β * (c i + W (i, j) τ (Function.update ω γ x)))
            (-β * bCoeff (i, j) τ γ) (ω γ) := by
          simpa using ((hasDerivAt_const (ω γ) (c i)).add (hW_upd (i, j))).const_mul (-β)
        have hexp := harg.exp
        simpa only [Function.update_eq_self] using hexp.congr_deriv (by
          simp only [eW, Function.update_eq_self]; ring)
      have hS_upd (i : ι) :
          HasDerivAt (fun x ↦ SW i τ (Function.update ω γ x))
            (∑ j : κ, -β * bCoeff (i, j) τ γ * eW i j τ ω) (ω γ) :=
        HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ he_upd i j)
      have hSinv_upd (i : ι) :
          HasDerivAt (fun x ↦ (SW i τ (Function.update ω γ x))⁻¹)
            (β * (SW i τ ω)⁻¹ * ∑ j : κ, bCoeff (i, j) τ γ * qW i j τ ω) (ω γ) := by
        have h1 := (hS_upd i).inv
          (by simpa only [Function.update_eq_self] using (hSW_pos i τ ω).ne')
        refine h1.congr_deriv ?_
        simp only [Function.update_eq_self]
        have hS0 : SW i τ ω ≠ 0 := (hSW_pos i τ ω).ne'
        simp only [qW, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hS0]
      have hA_upd :
          HasDerivAt (fun x ↦ AW τ (Function.update ω γ x))
            (β * AW τ ω * ∑ q : ι × κ, bCoeff q τ γ * GW q τ ω) (ω γ) := by
        have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hSinv_upd i)
        refine h1.congr_deriv ?_
        have hA0 : AW τ ω ≠ 0 := (hAW_pos τ ω).ne'
        dsimp only [GW, PW]
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hA0]
      -- `GW p τ x = eW p.1 p.2 τ x * ((SW p.1 τ x)⁻¹ * (SW p.1 τ x)⁻¹) * (AW τ x)⁻¹`.
      have hGW_eq_fn : (fun x ↦ GW p τ (Function.update ω γ x)) =
          fun x ↦ eW p.1 p.2 τ (Function.update ω γ x) *
            ((SW p.1 τ (Function.update ω γ x))⁻¹ * (SW p.1 τ (Function.update ω γ x))⁻¹) *
            (AW τ (Function.update ω γ x))⁻¹ := by
        funext x; dsimp only [GW, PW, qW]; ring
      rw [hGW_eq_fn]
      have hSinv2_upd := (hSinv_upd p.1).mul (hSinv_upd p.1)
      have hAinv_upd := hA_upd.inv (by simpa only [Function.update_eq_self] using (hAW_pos τ ω).ne')
      have hprod_upd := ((he_upd p.1 p.2).mul hSinv2_upd).mul hAinv_upd
      refine hprod_upd.congr_deriv ?_
      simp only [Pi.mul_apply, Pi.inv_apply, Function.update_eq_self]
      have hS0 : SW p.1 τ ω ≠ 0 := (hSW_pos p.1 τ ω).ne'
      have hA0 : AW τ ω ≠ 0 := (hAW_pos τ ω).ne'
      dsimp only [dGW, GW, PW, qW]
      field_simp [hS0, hA0]
      ring
    have hdGW_cont (p : ι × κ) (γ : α) : Continuous (dGW p γ) := by
      have hq_cont (j' : κ) : Continuous (qW p.1 j' τ) :=
        (heW_cont p.1 j' τ).div (hSW_cont p.1 τ) fun ω ↦ (hSW_pos p.1 τ ω).ne'
      refine (hGW_cont p τ).mul (((continuous_const.add
        (continuous_const.mul (continuous_finsetSum _ fun j' _ ↦
          continuous_const.mul (hq_cont j')))).sub
        (continuous_const.mul (continuous_finsetSum _ fun q _ ↦
          continuous_const.mul (hGW_cont q τ)))))
    have hdGW_int (p : ι × κ) (γ : α) : Integrable (dGW p γ) P := by
      let M_d : ℝ := β * C_uv * (1 + 2 * (Fintype.card κ : ℝ) + (Fintype.card (ι × κ) : ℝ))
      refine (integrable_const M_d).mono' (hdGW_cont p γ).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp only [dGW]
      rw [abs_mul, abs_of_nonneg (hGW_nonneg p τ ω)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hGW_le_one p τ ω)).trans ?_
      have h1 : |-β * bCoeff p τ γ| ≤ β * C_uv := by
        rw [abs_mul, abs_neg, abs_of_pos hβ]
        exact mul_le_mul_of_nonneg_left (habs_coeff p τ γ).2 hβ.le
      have h2 : |2 * β * ∑ j' : κ, bCoeff (p.1, j') τ γ * qW p.1 j' τ ω| ≤
          2 * β * ((Fintype.card κ : ℝ) * C_uv) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * β)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |∑ j' : κ, bCoeff (p.1, j') τ γ * qW p.1 j' τ ω|
            ≤ ∑ j' : κ, |bCoeff (p.1, j') τ γ * qW p.1 j' τ ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j' : κ, C_uv := Finset.sum_le_sum fun j' _ ↦ by
              rw [abs_mul, abs_of_nonneg (hqW_nonneg p.1 j' τ ω)]
              exact (mul_le_of_le_one_right (abs_nonneg _) (hqW_le_one p.1 j' τ ω)).trans
                (habs_coeff (p.1, j') τ γ).2
          _ = (Fintype.card κ : ℝ) * C_uv := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h3 : |β * ∑ q : ι × κ, bCoeff q τ γ * GW q τ ω| ≤
          β * ((Fintype.card (ι × κ) : ℝ) * C_uv) := by
        rw [abs_mul, abs_of_pos hβ]
        refine mul_le_mul_of_nonneg_left ?_ hβ.le
        calc |∑ q : ι × κ, bCoeff q τ γ * GW q τ ω|
            ≤ ∑ q : ι × κ, |bCoeff q τ γ * GW q τ ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q : ι × κ, C_uv := Finset.sum_le_sum fun q _ ↦ by
              rw [abs_mul, abs_of_nonneg (hGW_nonneg q τ ω)]
              exact (mul_le_of_le_one_right (abs_nonneg _) (hGW_le_one q τ ω)).trans
                (habs_coeff q τ γ).2
          _ = (Fintype.card (ι × κ) : ℝ) * C_uv := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have htri1 := abs_sub (-β * bCoeff p τ γ +
        2 * β * ∑ j' : κ, bCoeff (p.1, j') τ γ * qW p.1 j' τ ω)
        (β * ∑ q : ι × κ, bCoeff q τ γ * GW q τ ω)
      have htri2 := abs_add_le (-β * bCoeff p τ γ)
        (2 * β * ∑ j' : κ, bCoeff (p.1, j') τ γ * qW p.1 j' τ ω)
      dsimp only [M_d]
      linarith
    -- Apply Stein IBP to every `(p, γ)` term and sum!
    have hstep (p : ι × κ) :
        ∫ ω, (∑ γ : α, aCoeff p τ γ * (ω γ * GW p τ ω)) ∂P =
        ∫ ω, (-β * Real.sin τ * Real.cos τ *
          ∑ q : ι × κ, (⟪u p, u q⟫ - ⟪v p, v q⟫) * (GW p τ ω * GW q τ ω)) ∂P := by
      rw [integral_finsetSum _ fun γ _ ↦ (hzGW_int p γ).const_mul _]
      have hstein (γ : α) :
          ∫ ω, aCoeff p τ γ * (ω γ * GW p τ ω) ∂P = ∫ ω, aCoeff p τ γ * dGW p γ ω ∂P := by
        rw [integral_const_mul, integral_const_mul,
          integral_mul_pi_gaussianReal γ (hdGW_deriv p γ) (hGW_int p) (hzGW_int p γ) (hdGW_int p γ)]
      simp_rw [hstein]
      rw [← integral_finsetSum _ fun γ _ ↦ (hdGW_int p γ).const_mul _]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have h1 : ∑ γ : α, aCoeff p τ γ * (GW p τ ω * (-β * bCoeff p τ γ)) = 0 := by
        have hrew : ∑ γ : α, aCoeff p τ γ * (GW p τ ω * (-β * bCoeff p τ γ)) =
            (-β * GW p τ ω) * ∑ γ : α, aCoeff p τ γ * bCoeff p τ γ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ by ring
        rw [hrew, hdot p p τ, hdiag p.1 p.2 p.2, sub_self, mul_zero, mul_zero]
      have h2 : ∑ γ : α, aCoeff p τ γ *
          (GW p τ ω * (2 * β * ∑ j' : κ, bCoeff (p.1, j') τ γ * qW p.1 j' τ ω)) = 0 := by
        have hrew : ∑ γ : α, aCoeff p τ γ *
            (GW p τ ω * (2 * β * ∑ j' : κ, bCoeff (p.1, j') τ γ * qW p.1 j' τ ω)) =
            ∑ j' : κ, (2 * β * GW p τ ω * qW p.1 j' τ ω) *
              ∑ γ : α, aCoeff p τ γ * bCoeff (p.1, j') τ γ := by
          have hex (γ : α) : aCoeff p τ γ *
              (GW p τ ω * (2 * β * ∑ j' : κ, bCoeff (p.1, j') τ γ * qW p.1 j' τ ω)) =
              ∑ j' : κ, (2 * β * GW p τ ω * qW p.1 j' τ ω) *
                (aCoeff p τ γ * bCoeff (p.1, j') τ γ) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j' _ ↦ by ring
          simp_rw [hex]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j' _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hrew]
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        rw [hdot p (p.1, j') τ, hdiag p.1 p.2 j', sub_self, mul_zero, mul_zero]
      have h3 : ∑ γ : α, aCoeff p τ γ *
          (GW p τ ω * (β * ∑ q : ι × κ, bCoeff q τ γ * GW q τ ω)) =
          β * Real.sin τ * Real.cos τ *
            ∑ q : ι × κ, (⟪u p, u q⟫ - ⟪v p, v q⟫) * (GW p τ ω * GW q τ ω) := by
        have hrew : ∑ γ : α, aCoeff p τ γ *
            (GW p τ ω * (β * ∑ q : ι × κ, bCoeff q τ γ * GW q τ ω)) =
            ∑ q : ι × κ, (β * GW p τ ω * GW q τ ω) *
              ∑ γ : α, aCoeff p τ γ * bCoeff q τ γ := by
          have hex (γ : α) : aCoeff p τ γ *
              (GW p τ ω * (β * ∑ q : ι × κ, bCoeff q τ γ * GW q τ ω)) =
              ∑ q : ι × κ, (β * GW p τ ω * GW q τ ω) * (aCoeff p τ γ * bCoeff q τ γ) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by ring
          simp_rw [hex]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hrew, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hdot p q τ]; ring
      have hsplit : ∑ γ : α, aCoeff p τ γ * dGW p γ ω =
          (∑ γ : α, aCoeff p τ γ * (GW p τ ω * (-β * bCoeff p τ γ))) +
          (∑ γ : α, aCoeff p τ γ *
            (GW p τ ω * (2 * β * ∑ j' : κ, bCoeff (p.1, j') τ γ * qW p.1 j' τ ω))) -
          (∑ γ : α, aCoeff p τ γ *
            (GW p τ ω * (β * ∑ q : ι × κ, bCoeff q τ γ * GW q τ ω))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        dsimp only [dGW]; ring
      dsimp only
      rw [hsplit, h1, h2, h3]; ring
    rw [integral_congr_ae (ae_of_all _ hF'_eq),
      integral_finsetSum _ fun p _ ↦
        integrable_finsetSum _ fun γ _ ↦ (hzGW_int p γ).const_mul _]
    refine Finset.sum_nonpos fun p _ ↦ ?_
    rw [hstep p]
    refine integral_nonpos fun ω ↦ ?_
    have hsum_nn : 0 ≤ ∑ q : ι × κ, (⟪u p, u q⟫ - ⟪v p, v q⟫) * (GW p τ ω * GW q τ ω) := by
      refine Finset.sum_nonneg fun q _ ↦ ?_
      have hdiff : 0 ≤ ⟪u p, u q⟫ - ⟪v p, v q⟫ := by
        by_cases hrow : p.1 = q.1
        · rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
          dsimp only at hrow; subst hrow
          rw [hdiag i₁ j₁ j₂, sub_self]
        · exact sub_nonneg.mpr (hoff p.1 q.1 p.2 q.2 hrow)
      exact mul_nonneg hdiff (mul_nonneg (hGW_nonneg p τ ω) (hGW_nonneg q τ ω))
    have hpref : -β * Real.sin τ * Real.cos τ ≤ 0 := by nlinarith [mul_nonneg hsin hcos]
    exact mul_nonpos_of_nonpos_of_nonneg hpref hsum_nn
  have hanti : AntitoneOn Ψ (Icc 0 (π / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
      (fun τ _ ↦ (hΨ_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hΨ_deriv τ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by rw [interior_Icc] at hτ; exact hΨ_nonpos τ hτ)
  have hle := hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  simpa only [Ψ, F, hW0, hWpi] using hle

private lemma maxMin_inner_continuous {W ι κ : Type*} [Fintype W] [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (c : ι → ℝ) (w : ι × κ → EuclideanSpace ℝ W) :
    Continuous fun ω : W → ℝ ↦ maxMin c (fun p ↦ ⟪w p, WithLp.toLp 2 ω⟫) := by
  unfold maxMin
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ ?_
  refine Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦ ?_
  fun_prop

private lemma maxMin_inner_integrable {W ι κ : Type*} [Fintype W] [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (c : ι → ℝ) (w : ι × κ → EuclideanSpace ℝ W) :
    Integrable (fun ω : W → ℝ ↦ maxMin c (fun p ↦ ⟪w p, WithLp.toLp 2 ω⟫))
      (Measure.pi fun _ : W ↦ gaussianReal 0 1) := by
  let Cw : ℝ := ∑ p : ι × κ, ‖w p‖
  let dom : (W → ℝ) → ℝ := fun ω ↦ (∑ p : ι × κ, |c p.1|) + Cw * ∑ γ : W, |ω γ|
  have hdom_int : Integrable dom (Measure.pi fun _ : W ↦ gaussianReal 0 1) :=
    (integrable_const _).add
      ((integrable_finsetSum _ fun γ _ ↦ integrable_abs_coord_pi γ).const_mul Cw)
  refine hdom_int.mono' (maxMin_inner_continuous c w).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hinner : ∀ p : ι × κ, |⟪w p, WithLp.toLp 2 ω⟫| ≤ ‖w p‖ * ∑ γ : W, |ω γ| := fun p ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc |∑ γ : W, ω γ * w p γ|
        ≤ ∑ γ : W, |ω γ * w p γ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ γ : W, ‖w p‖ * |ω γ| := Finset.sum_le_sum fun γ _ ↦ by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (w p) γ) (abs_nonneg _)
      _ = ‖w p‖ * ∑ γ : W, |ω γ| := (Finset.mul_sum _ _ _).symm
  calc |maxMin c (fun p ↦ ⟪w p, WithLp.toLp 2 ω⟫)|
      ≤ ∑ p : ι × κ, (|c p.1| + |⟪w p, WithLp.toLp 2 ω⟫|) := abs_maxMin_le c _
    _ = (∑ p : ι × κ, |c p.1|) + ∑ p : ι × κ, |⟪w p, WithLp.toLp 2 ω⟫| := Finset.sum_add_distrib
    _ ≤ (∑ p : ι × κ, |c p.1|) + ∑ p : ι × κ, ‖w p‖ * ∑ γ : W, |ω γ| :=
        add_le_add le_rfl (Finset.sum_le_sum fun p _ ↦ hinner p)
    _ = dom ω := by rw [← Finset.sum_mul]

private lemma smoothMaxMin_inner_integrable {W ι κ : Type*} [Fintype W] [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (c : ι → ℝ) (w : ι × κ → EuclideanSpace ℝ W) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun ω : W → ℝ ↦ smoothMaxMin c β (fun p ↦ ⟪w p, WithLp.toLp 2 ω⟫))
      (Measure.pi fun _ : W ↦ gaussianReal 0 1) := by
  have hcont : Continuous fun ω : W → ℝ ↦ smoothMaxMin c β (fun p ↦ ⟪w p, WithLp.toLp 2 ω⟫) := by
    unfold smoothMaxMin
    refine continuous_const.mul (Real.continuousOn_log.comp_continuous ?_ fun ω ↦
      (Finset.sum_pos (fun i _ ↦ inv_pos.mpr (Finset.sum_pos (fun j _ ↦ Real.exp_pos _)
        Finset.univ_nonempty)) Finset.univ_nonempty).ne')
    refine continuous_finsetSum _ fun i _ ↦ (continuous_finsetSum _ fun j _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.add
        (by fun_prop)))).inv₀ fun ω ↦
      (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  let D : ℝ := (Real.log (Fintype.card ι : ℝ) + Real.log (Fintype.card κ : ℝ)) / β
  have hlogI_nn : 0 ≤ Real.log (Fintype.card ι : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
  have hlogK_nn : 0 ≤ Real.log (Fintype.card κ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := κ))
  refine ((maxMin_inner_integrable c w).norm.add (integrable_const D)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hbd := smoothMaxMin_bounds c hβ (fun p ↦ ⟪w p, WithLp.toLp 2 ω⟫)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hdiff : |smoothMaxMin c β (fun p ↦ ⟪w p, WithLp.toLp 2 ω⟫) -
      maxMin c (fun p ↦ ⟪w p, WithLp.toLp 2 ω⟫)| ≤ D := by
    rw [abs_le]
    constructor
    · have : 0 ≤ Real.log (Fintype.card ι : ℝ) / β := div_nonneg hlogI_nn hβ.le
      dsimp only [D]; rw [add_div]; linarith [hbd.1]
    · have : 0 ≤ Real.log (Fintype.card κ : ℝ) / β := div_nonneg hlogK_nn hβ.le
      dsimp only [D]; rw [add_div]; linarith [hbd.2]
  have htri := abs_sub_abs_le_abs_sub
    (smoothMaxMin c β (fun p ↦ ⟪w p, WithLp.toLp 2 ω⟫))
    (maxMin c (fun p ↦ ⟪w p, WithLp.toLp 2 ω⟫))
  linarith

/-- **Finite-set Gordon Min-Max Comparison Inequality**: if finite Gaussian vector families
`u : ι × κ → EuclideanSpace ℝ V` and `v : ι × κ → EuclideanSpace ℝ V'` satisfy equal inner products
within each row `i` and `⟪v (i₁, j₁), v (i₂, j₂)⟫ ≤ ⟪u (i₁, j₁), u (i₂, j₂)⟫` across distinct rows
`i₁ ≠ i₂`, then
`E[max_i min_j (c i + ⟪u (i, j), g⟫)] ≤ E[max_i min_j (c i + ⟪v (i, j), g'⟫)]`. -/
theorem gordon_minmax_le {V V' ι κ : Type*} [Fintype V] [Fintype V'] [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ]
    (u : ι × κ → EuclideanSpace ℝ V) (v : ι × κ → EuclideanSpace ℝ V')
    (hdiag : ∀ i j₁ j₂, ⟪u (i, j₁), u (i, j₂)⟫ = ⟪v (i, j₁), v (i, j₂)⟫)
    (hoff : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ → ⟪v (i₁, j₁), v (i₂, j₂)⟫ ≤ ⟪u (i₁, j₁), u (i₂, j₂)⟫)
    (c : ι → ℝ) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : κ ↦ c i + ⟪u (i, j), WithLp.toLp 2 ω⟫)
        ∂Measure.pi (fun _ : V ↦ gaussianReal 0 1) ≤
      ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : κ ↦ c i + ⟪v (i, j), WithLp.toLp 2 ω'⟫)
        ∂Measure.pi (fun _ : V' ↦ gaussianReal 0 1) := by
  set P_V := Measure.pi fun _ : V ↦ gaussianReal 0 1
  set P_V' := Measure.pi fun _ : V' ↦ gaussianReal 0 1
  set P := Measure.pi fun _ : V' ⊕ V ↦ gaussianReal 0 1
  have hmp_l : MeasurePreserving (fun ω : V' ⊕ V → ℝ ↦ ω ∘ Sum.inl) P P_V' :=
    measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi _)
  have hmp_r : MeasurePreserving (fun ω : V' ⊕ V → ℝ ↦ ω ∘ Sum.inr) P P_V :=
    measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlogI_nn : 0 ≤ Real.log (Fintype.card ι : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
  have hlogK_nn : 0 ≤ Real.log (Fintype.card κ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := κ))
  let β : ℝ := (Real.log (Fintype.card ι : ℝ) + Real.log (Fintype.card κ : ℝ) + 1) / ε
  have hβ : 0 < β := by positivity
  have hε_bound : (Real.log (Fintype.card ι : ℝ) + Real.log (Fintype.card κ : ℝ)) / β ≤ ε := by
    have hnum_lt : Real.log (Fintype.card ι : ℝ) + Real.log (Fintype.card κ : ℝ) ≤
        Real.log (Fintype.card ι : ℝ) + Real.log (Fintype.card κ : ℝ) + 1 := by linarith
    rw [div_le_iff₀ hβ]
    have hprod : ε * β = Real.log (Fintype.card ι : ℝ) + Real.log (Fintype.card κ : ℝ) + 1 := by
      dsimp only [β]; field_simp [hε.ne']
    linarith
  have h1 : ∫ ω, maxMin c (fun p ↦ ⟪u p, WithLp.toLp 2 ω⟫) ∂P_V -
      Real.log (Fintype.card κ : ℝ) / β ≤
      ∫ ω, smoothMaxMin c β (fun p ↦ ⟪u p, WithLp.toLp 2 ω⟫) ∂P_V := by
    have hsub := integral_sub (maxMin_inner_integrable c u)
      (integrable_const (Real.log (Fintype.card κ : ℝ) / β))
    rw [integral_const, probReal_univ, one_smul] at hsub
    rw [← hsub]
    exact integral_mono ((maxMin_inner_integrable c u).sub (integrable_const _))
      (smoothMaxMin_inner_integrable c u hβ) (fun ω ↦ (smoothMaxMin_bounds c hβ _).1)
  have h2 : ∫ ω, smoothMaxMin c β (fun p ↦ ⟪u p, WithLp.toLp 2 ω⟫) ∂P_V ≤
      ∫ ω', smoothMaxMin c β (fun p ↦ ⟪v p, WithLp.toLp 2 ω'⟫) ∂P_V' := by
    have hpu : ∫ ω, smoothMaxMin c β (fun p ↦ ⟪u p, WithLp.toLp 2 (ω ∘ Sum.inr)⟫) ∂P =
        ∫ ω, smoothMaxMin c β (fun p ↦ ⟪u p, WithLp.toLp 2 ω⟫) ∂P_V := by
      have hm : AEStronglyMeasurable
          (fun ω : V → ℝ ↦ smoothMaxMin c β (fun p ↦ ⟪u p, WithLp.toLp 2 ω⟫))
          (Measure.map (fun ω : V' ⊕ V → ℝ ↦ ω ∘ Sum.inr) P) := by
        rw [hmp_r.map_eq]; exact (smoothMaxMin_inner_integrable c u hβ).aestronglyMeasurable
      exact (integral_map hmp_r.measurable.aemeasurable hm).symm.trans (by rw [hmp_r.map_eq])
    have hpv : ∫ ω, smoothMaxMin c β (fun p ↦ ⟪v p, WithLp.toLp 2 (ω ∘ Sum.inl)⟫) ∂P =
        ∫ ω', smoothMaxMin c β (fun p ↦ ⟪v p, WithLp.toLp 2 ω'⟫) ∂P_V' := by
      have hm : AEStronglyMeasurable
          (fun ω' : V' → ℝ ↦ smoothMaxMin c β (fun p ↦ ⟪v p, WithLp.toLp 2 ω'⟫))
          (Measure.map (fun ω : V' ⊕ V → ℝ ↦ ω ∘ Sum.inl) P) := by
        rw [hmp_l.map_eq]; exact (smoothMaxMin_inner_integrable c v hβ).aestronglyMeasurable
      exact (integral_map hmp_l.measurable.aemeasurable hm).symm.trans (by rw [hmp_l.map_eq])
    rw [← hpu, ← hpv]
    exact smooth_gordon_le hdiag hoff c hβ
  have h3 : ∫ ω', smoothMaxMin c β (fun p ↦ ⟪v p, WithLp.toLp 2 ω'⟫) ∂P_V' ≤
      ∫ ω', maxMin c (fun p ↦ ⟪v p, WithLp.toLp 2 ω'⟫) ∂P_V' +
        Real.log (Fintype.card ι : ℝ) / β := by
    have hadd := integral_add (maxMin_inner_integrable c v)
      (integrable_const (Real.log (Fintype.card ι : ℝ) / β))
    rw [integral_const, probReal_univ, one_smul] at hadd
    rw [← hadd]
    exact integral_mono (smoothMaxMin_inner_integrable c v hβ)
      ((maxMin_inner_integrable c v).add (integrable_const _))
      (fun ω' ↦ (smoothMaxMin_bounds c hβ _).2)
  change ∫ ω, maxMin c (fun p ↦ ⟪u p, WithLp.toLp 2 ω⟫) ∂P_V ≤
    ∫ ω', maxMin c (fun p ↦ ⟪v p, WithLp.toLp 2 ω'⟫) ∂P_V' + ε
  rw [add_div] at hε_bound
  linarith

end Papers.arxiv_1907_06857
