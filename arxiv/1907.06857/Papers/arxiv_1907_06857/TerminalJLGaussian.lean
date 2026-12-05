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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Moment, Maximum, and Johnson–Lindenstrauss Tail Bounds

Supporting Gaussian concentration and moment inequalities used in the proof of the
Narayanan–Nelson Terminal Johnson–Lindenstrauss Lemma (`TerminalJL.lean`):

1. `gaussian_norm_integral_le`: $\mathbb{E}[\|g\|_2] \le \sqrt{d}$.
2. `gaussian_sqrt_sub_norm_pos_le`: $\mathbb{E}[\max(0, \sqrt{m} - \|h\|_2)] \le \sqrt{2}$.
3. `gaussian_max_abs_inner_le`: $\mathbb{E}[\max_i |\langle T_i, g\rangle|] \le \sqrt{2\log(2N)}$.
4. `gaussian_jl_pair_tail`: two-sided $\chi^2$ Chernoff tail bound $\le 2\exp(-m\delta^2/8)$.
-/

namespace Papers.arxiv_1907_06857

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal RealInnerProductSpace BigOperators

/-- Change-of-variables for Bochner integrals along a `MeasurePreserving` map. -/
theorem integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  have hg' : AEStronglyMeasurable g (Measure.map f μ) := by rwa [hf.map_eq]
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg']

private lemma integrable_coord_pow_pi {α : Type*} [Fintype α] (i : α) (k : ℕ) :
    Integrable (fun ω : α → ℝ ↦ |ω i| ^ k) (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  have hpres : MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  have h1 : Integrable (fun x : ℝ ↦ |x| ^ k) (gaussianReal 0 1) := by
    have hmem := memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ℝ≥0∞) (by simp)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h2 := hmem.integrable_norm_pow hk.ne'
      simpa [Real.norm_eq_abs] using h2
  exact (hpres.integrable_comp h1.aestronglyMeasurable).2 h1

private lemma integral_coord_sq_pi {α : Type*} [Fintype α] (i : α) :
    ∫ ω : α → ℝ, ω i ^ 2 ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1) = 1 := by
  have hpres : MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  have h := integral_comp_measurePreserving hpres
    (g := fun x : ℝ ↦ x ^ 2) (by fun_prop : Continuous _).aestronglyMeasurable
  rw [h, TauCeti.Probability.integral_sq_gaussianReal]
  norm_num

private lemma integral_coord_pow_four_pi {α : Type*} [Fintype α] (i : α) :
    ∫ ω : α → ℝ, ω i ^ 4 ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1) = 3 := by
  have hpres : MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  have h := integral_comp_measurePreserving hpres
    (g := fun x : ℝ ↦ x ^ 4) (by fun_prop : Continuous _).aestronglyMeasurable
  rw [h]
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

private lemma gaussian_norm_sq_integrable {α : Type*} [Fintype α] :
    Integrable (fun ω : α → ℝ ↦ ‖WithLp.toLp 2 ω‖ ^ 2)
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  have heq : (fun ω : α → ℝ ↦ ‖WithLp.toLp 2 ω‖ ^ 2) = fun ω ↦ ∑ i : α, |ω i| ^ 2 := by
    funext ω; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  rw [heq]
  exact integrable_finsetSum _ fun i _ ↦ integrable_coord_pow_pi i 2

/-- The Euclidean norm `‖WithLp.toLp 2 ω‖` is integrable under the product Gaussian measure. -/
theorem gaussian_norm_integrable {α : Type*} [Fintype α] :
    Integrable (fun ω : α → ℝ ↦ ‖WithLp.toLp 2 ω‖)
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  refine ((gaussian_norm_sq_integrable (α := α)).add (integrable_const (1 : ℝ))).mono'
    (by fun_prop : Continuous fun ω : α → ℝ ↦ ‖WithLp.toLp 2 ω‖).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith [sq_nonneg (‖WithLp.toLp 2 ω‖ - 1)]

private lemma gaussian_norm_sq_integral {α : Type*} [Fintype α] :
    ∫ ω : α → ℝ, ‖WithLp.toLp 2 ω‖ ^ 2 ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1) =
      (Fintype.card α : ℝ) := by
  have heq : (fun ω : α → ℝ ↦ ‖WithLp.toLp 2 ω‖ ^ 2) = fun ω ↦ ∑ i : α, ω i ^ 2 := by
    funext ω; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [heq, integral_finsetSum]
  · simp_rw [integral_coord_sq_pi]; simp
  · intro i _
    simpa [sq_abs] using integrable_coord_pow_pi i 2

/-- Expected Euclidean norm of a standard Gaussian vector is at most `√(card α)`. -/
theorem gaussian_norm_integral_le {α : Type*} [Fintype α] :
    ∫ ω : α → ℝ, ‖WithLp.toLp 2 ω‖ ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1) ≤
      √(Fintype.card α : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    have hzero : ∀ ω : α → ℝ, ‖WithLp.toLp 2 ω‖ = 0 := fun ω ↦ by
      rw [EuclideanSpace.norm_eq]; simp
    simp [hzero]
  have hs_pos : 0 < √(Fintype.card α : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  set P := Measure.pi fun _ : α ↦ gaussianReal 0 1
  have hpt : ∀ ω : α → ℝ, ‖WithLp.toLp 2 ω‖ ≤
      (1 / (2 * √(Fintype.card α : ℝ))) * ‖WithLp.toLp 2 ω‖ ^ 2 + √(Fintype.card α : ℝ) / 2 := by
    intro ω
    have hsq := sq_nonneg (‖WithLp.toLp 2 ω‖ - √(Fintype.card α : ℝ))
    have hmul : 2 * √(Fintype.card α : ℝ) * ‖WithLp.toLp 2 ω‖ ≤
        ‖WithLp.toLp 2 ω‖ ^ 2 + (Fintype.card α : ℝ) := by
      have hsq2 : √(Fintype.card α : ℝ) ^ 2 = (Fintype.card α : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤
      2 * √(Fintype.card α : ℝ))
    have hlhs : 2 * √(Fintype.card α : ℝ) * ‖WithLp.toLp 2 ω‖ / (2 * √(Fintype.card α : ℝ)) =
        ‖WithLp.toLp 2 ω‖ := by field_simp [hs_pos.ne']
    have hrhs : (‖WithLp.toLp 2 ω‖ ^ 2 + (Fintype.card α : ℝ)) / (2 * √(Fintype.card α : ℝ)) =
        (1 / (2 * √(Fintype.card α : ℝ))) * ‖WithLp.toLp 2 ω‖ ^ 2 + √(Fintype.card α : ℝ) / 2 := by
      have hsq2 : √(Fintype.card α : ℝ) ^ 2 = (Fintype.card α : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      field_simp [hs_pos.ne']
      nlinarith
    linarith
  have hint_rhs : Integrable (fun ω : α → ℝ ↦
      (1 / (2 * √(Fintype.card α : ℝ))) * ‖WithLp.toLp 2 ω‖ ^ 2 +
        √(Fintype.card α : ℝ) / 2) P :=
    (gaussian_norm_sq_integrable.const_mul _).add (integrable_const _)
  calc ∫ ω, ‖WithLp.toLp 2 ω‖ ∂P
      ≤ ∫ ω, ((1 / (2 * √(Fintype.card α : ℝ))) * ‖WithLp.toLp 2 ω‖ ^ 2 +
          √(Fintype.card α : ℝ) / 2) ∂P :=
        integral_mono gaussian_norm_integrable hint_rhs hpt
    _ = (1 / (2 * √(Fintype.card α : ℝ))) * (Fintype.card α : ℝ) +
          √(Fintype.card α : ℝ) / 2 := by
        rw [integral_add (gaussian_norm_sq_integrable.const_mul _) (integrable_const _),
          integral_const_mul, gaussian_norm_sq_integral, integral_const, probReal_univ, one_smul]
    _ = √(Fintype.card α : ℝ) := by
        have hsq2 : √(Fintype.card α : ℝ) ^ 2 = (Fintype.card α : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        field_simp [hs_pos.ne']; nlinarith

private lemma gaussian_norm_sq_sub_var {m : ℕ} :
    ∫ h : Fin m → ℝ, (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) = 2 * (m : ℝ) := by
  set P := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have hrew : (fun h : Fin m → ℝ ↦ (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2) =
      fun h ↦ ∑ r : Fin m, ∑ s : Fin m, (h r ^ 2 - 1) * (h s ^ 2 - 1) := by
    funext h
    have hnorm : ‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ) = ∑ r : Fin m, (h r ^ 2 - 1) := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_sub_distrib]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
  have hind : iIndepFun (fun (r : Fin m) (h : Fin m → ℝ) ↦ h r) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hprod_int : ∀ r s : Fin m,
      Integrable (fun h : Fin m → ℝ ↦ (h r ^ 2 - 1) * (h s ^ 2 - 1)) P := by
    intro r s
    have hdom : Integrable (fun h : Fin m → ℝ ↦ |h r| ^ 4 + |h s| ^ 4 + 2) P :=
      ((integrable_coord_pow_pi r 4).add (integrable_coord_pow_pi s 4)).add (integrable_const 2)
    refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : |h r ^ 2 - 1| ≤ h r ^ 2 + 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (h r)]
    have h2 : |h s ^ 2 - 1| ≤ h s ^ 2 + 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (h s)]
    have h3 : |(h r ^ 2 - 1) * (h s ^ 2 - 1)| ≤ (h r ^ 2 + 1) * (h s ^ 2 + 1) := by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have h4 : (h r ^ 2 + 1) * (h s ^ 2 + 1) ≤ (h r ^ 2) ^ 2 + (h s ^ 2) ^ 2 + 2 := by
      nlinarith [sq_nonneg (h r ^ 2 - h s ^ 2), sq_nonneg (h r ^ 2 - 1), sq_nonneg (h s ^ 2 - 1)]
    have h5 : (h r ^ 2) ^ 2 = |h r| ^ 4 := by
      rw [← sq_abs (h r), ← pow_mul]
    have h6 : (h s ^ 2) ^ 2 = |h s| ^ 4 := by
      rw [← sq_abs (h s), ← pow_mul]
    linarith
  rw [hrew, integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hprod_int r s]
  have hterm : ∀ r : Fin m,
      ∫ h, (∑ s : Fin m, (h r ^ 2 - 1) * (h s ^ 2 - 1)) ∂P = 2 := by
    intro r
    rw [integral_finsetSum _ fun s _ ↦ hprod_int r s]
    have hsplit : ∀ s : Fin m, ∫ h, (h r ^ 2 - 1) * (h s ^ 2 - 1) ∂P = if s = r then 2 else 0 := by
      intro s
      by_cases hsr : s = r
      · subst hsr
        simp only [↓reduceIte]
        have hexp : (fun h : Fin m → ℝ ↦ (h s ^ 2 - 1) * (h s ^ 2 - 1)) =
            fun h ↦ h s ^ 4 - 2 * h s ^ 2 + 1 := by funext h; ring
        rw [hexp]
        have hi4 : Integrable (fun h : Fin m → ℝ ↦ h s ^ 4) P := by
          simpa [show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x ↦ by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
            using integrable_coord_pow_pi s 4
        have hi2 : Integrable (fun h : Fin m → ℝ ↦ h s ^ 2) P := by
          simpa [sq_abs] using integrable_coord_pow_pi s 2
        have hi42 : Integrable (fun h : Fin m → ℝ ↦ h s ^ 4 - 2 * h s ^ 2) P :=
          hi4.sub (hi2.const_mul 2)
        rw [integral_add hi42 (integrable_const 1), integral_sub hi4 (hi2.const_mul 2),
          integral_const_mul, integral_coord_pow_four_pi s, integral_coord_sq_pi s,
          integral_const, probReal_univ, one_smul]
        ring
      · simp only [hsr, ↓reduceIte]
        have hind_rs : IndepFun (fun h : Fin m → ℝ ↦ h r ^ 2 - 1)
            (fun h : Fin m → ℝ ↦ h s ^ 2 - 1) P :=
          (hind.indepFun (Ne.symm hsr)).comp
            (φ := fun x : ℝ ↦ x ^ 2 - 1) (ψ := fun x : ℝ ↦ x ^ 2 - 1) (by fun_prop) (by fun_prop)
        rw [hind_rs.integral_fun_mul_eq_mul_integral
          (by fun_prop : Continuous fun h : Fin m → ℝ ↦ h r ^ 2 - 1).aestronglyMeasurable
          (by fun_prop : Continuous fun h : Fin m → ℝ ↦ h s ^ 2 - 1).aestronglyMeasurable]
        have hzero : ∫ h : Fin m → ℝ, (h r ^ 2 - 1) ∂P = 0 := by
          have hi2 : Integrable (fun h : Fin m → ℝ ↦ h r ^ 2) P := by
            simpa [sq_abs] using integrable_coord_pow_pi r 2
          rw [integral_sub hi2 (integrable_const 1), integral_coord_sq_pi r,
            integral_const, probReal_univ, one_smul, sub_self]
        rw [hzero, zero_mul]
    simp_rw [hsplit]
    simp
  simp_rw [hterm]
  simp [mul_comm]

/-- Lower-tail deficit of the Euclidean norm of a standard Gaussian vector:
`E[max 0 (√m - ‖h‖)] ≤ √2`. -/
theorem gaussian_sqrt_sub_norm_pos_le {m : ℕ} (hm : 1 ≤ m) :
    ∫ h : Fin m → ℝ, max (0 : ℝ) (√(m : ℝ) - ‖WithLp.toLp 2 h‖)
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ≤ √2 := by
  set P := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsm_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hs2m_pos : 0 < √(2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hpt : ∀ h : Fin m → ℝ, max (0 : ℝ) (√(m : ℝ) - ‖WithLp.toLp 2 h‖) ≤
      (1 / (2 * √(m : ℝ) * √(2 * (m : ℝ)))) * (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2 +
        √(2 * (m : ℝ)) / (2 * √(m : ℝ)) := by
    intro h
    have hstep1 : max (0 : ℝ) (√(m : ℝ) - ‖WithLp.toLp 2 h‖) ≤
        |‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)| / √(m : ℝ) := by
      refine max_le (by positivity) ?_
      rw [le_div_iff₀ hsm_pos]
      by_cases hle : ‖WithLp.toLp 2 h‖ ≤ √(m : ℝ)
      · have h1 : (√(m : ℝ) - ‖WithLp.toLp 2 h‖) * √(m : ℝ) ≤
            (√(m : ℝ) - ‖WithLp.toLp 2 h‖) * (√(m : ℝ) + ‖WithLp.toLp 2 h‖) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (WithLp.toLp 2 h)]) (by linarith)
        have hdiff : (√(m : ℝ) - ‖WithLp.toLp 2 h‖) * (√(m : ℝ) + ‖WithLp.toLp 2 h‖) =
            (m : ℝ) - ‖WithLp.toLp 2 h‖ ^ 2 := by
          have := Real.sq_sqrt hm_pos.le; nlinarith
        have habs : (m : ℝ) - ‖WithLp.toLp 2 h‖ ^ 2 ≤ |‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      · have hlt : √(m : ℝ) < ‖WithLp.toLp 2 h‖ := not_le.mp hle
        exact le_trans (by nlinarith : (√(m : ℝ) - ‖WithLp.toLp 2 h‖) * √(m : ℝ) ≤ 0) (abs_nonneg _)
    have hstep2 : |‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)| ≤
        (1 / (2 * √(2 * (m : ℝ)))) * (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2 +
          √(2 * (m : ℝ)) / 2 := by
      have hsq := sq_nonneg (|‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)| - √(2 * (m : ℝ)))
      have hsq2 : √(2 * (m : ℝ)) ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt (by positivity)
      have habs2 : |‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)| ^ 2 = (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2 :=
        sq_abs _
      have hdiv := div_le_div_of_nonneg_right
        (by nlinarith : 2 * √(2 * (m : ℝ)) * |‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)| ≤
          (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2 + 2 * (m : ℝ))
        (by positivity : (0 : ℝ) ≤ 2 * √(2 * (m : ℝ)))
      have hlhs : 2 * √(2 * (m : ℝ)) * |‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)| / (2 * √(2 * (m : ℝ))) =
          |‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)| := by field_simp [hs2m_pos.ne']
      have hrhs : ((‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2 + 2 * (m : ℝ)) / (2 * √(2 * (m : ℝ))) =
          (1 / (2 * √(2 * (m : ℝ)))) * (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2 +
            √(2 * (m : ℝ)) / 2 := by
        field_simp [hs2m_pos.ne']
        have : √((m : ℝ) * 2) ^ 2 = (m : ℝ) * 2 := Real.sq_sqrt (by positivity)
        linarith
      linarith
    have hdiv2 := div_le_div_of_nonneg_right hstep2 hsm_pos.le
    have hrew : ((1 / (2 * √(2 * (m : ℝ)))) * (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2 +
        √(2 * (m : ℝ)) / 2) / √(m : ℝ) =
        (1 / (2 * √(m : ℝ) * √(2 * (m : ℝ)))) * (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2 +
          √(2 * (m : ℝ)) / (2 * √(m : ℝ)) := by
      field_simp [hsm_pos.ne', hs2m_pos.ne']
    linarith
  have hvar_int : Integrable (fun h : Fin m → ℝ ↦ (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2) P := by
    have hdom : Integrable (fun h : Fin m → ℝ ↦
        (2 * (m : ℝ)) * (∑ r : Fin m, |h r| ^ 4) + 2 * (m : ℝ) ^ 2) P :=
      ((integrable_finsetSum _ fun r _ ↦ integrable_coord_pow_pi r 4).const_mul _).add
        (integrable_const _)
    refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs : (‖WithLp.toLp 2 h‖ ^ 2) ^ 2 ≤ (m : ℝ) * ∑ r : Fin m, |h r| ^ 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun _ ↦ (1 : ℝ)) (fun r ↦ |h r| ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h1
      refine h1.trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
    nlinarith [sq_nonneg (‖WithLp.toLp 2 h‖ ^ 2 + (m : ℝ))]
  have hlhs_int : Integrable
      (fun h : Fin m → ℝ ↦ max (0 : ℝ) (√(m : ℝ) - ‖WithLp.toLp 2 h‖)) P := by
    refine (integrable_const (√(m : ℝ))).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le hsm_pos.le (by linarith [norm_nonneg (WithLp.toLp 2 h)])
  have hrhs_int : Integrable (fun h : Fin m → ℝ ↦
      (1 / (2 * √(m : ℝ) * √(2 * (m : ℝ)))) * (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2 +
        √(2 * (m : ℝ)) / (2 * √(m : ℝ))) P :=
    (hvar_int.const_mul _).add (integrable_const _)
  calc ∫ h, max (0 : ℝ) (√(m : ℝ) - ‖WithLp.toLp 2 h‖) ∂P
      ≤ ∫ h, ((1 / (2 * √(m : ℝ) * √(2 * (m : ℝ)))) * (‖WithLp.toLp 2 h‖ ^ 2 - (m : ℝ)) ^ 2 +
          √(2 * (m : ℝ)) / (2 * √(m : ℝ))) ∂P := integral_mono hlhs_int hrhs_int hpt
    _ = (1 / (2 * √(m : ℝ) * √(2 * (m : ℝ)))) * (2 * (m : ℝ)) +
          √(2 * (m : ℝ)) / (2 * √(m : ℝ)) := by
        rw [integral_add (hvar_int.const_mul _) (integrable_const _), integral_const_mul,
          gaussian_norm_sq_sub_var, integral_const, probReal_univ, one_smul]
    _ = √2 := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsqm : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        field_simp [hsm_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        nlinarith

/-- Gaussian maximum expectation bound: for `N ≥ 1` vectors `T i` of norm `≤ 1`,
`E[max_i |⟪T i, g⟫|] ≤ √(2 * log (2 * N))`. -/
theorem gaussian_max_abs_inner_le {N d : ℕ} (hN : 1 ≤ N)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (hT : ∀ i, ‖T i‖ ≤ 1) :
    ∫ g : Fin d → ℝ,
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
          fun i : Fin N ↦ |⟪T i, WithLp.toLp 2 g⟫|)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ≤
      √(2 * Real.log (2 * (N : ℝ))) := by
  set P := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  let M : (Fin d → ℝ) → ℝ := fun g ↦
    Finset.univ.sup' hne fun i : Fin N ↦ |⟪T i, WithLp.toLp 2 g⟫|
  have hM_cont : Continuous M :=
    Continuous.finset_sup'_apply hne fun i _ ↦ by fun_prop
  have hM_int : Integrable M P := by
    refine gaussian_norm_integrable.mono' hM_cont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    have hnn : 0 ≤ M g :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun i : Fin N ↦ |⟪T i, WithLp.toLp 2 g⟫|)
        (Finset.mem_univ ⟨0, hN⟩))
    rw [Real.norm_of_nonneg hnn]
    refine Finset.sup'_le hne _ fun i _ ↦ ?_
    calc |⟪T i, WithLp.toLp 2 g⟫| ≤ ‖T i‖ * ‖WithLp.toLp 2 g‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖WithLp.toLp 2 g‖ := mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _)
      _ = ‖WithLp.toLp 2 g‖ := one_mul _
  have hlog_pos : 0 < Real.log (2 * (N : ℝ)) := by
    refine Real.log_pos ?_
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let r : ℝ := √(2 * Real.log (2 * (N : ℝ)))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hexp_dot : ∀ (i : Fin N) (s : ℝ),
      Integrable (fun g : Fin d → ℝ ↦ Real.exp (s * ⟪T i, WithLp.toLp 2 g⟫)) P ∧
      ∫ g : Fin d → ℝ, Real.exp (s * ⟪T i, WithLp.toLp 2 g⟫) ∂P ≤ Real.exp (s ^ 2 / 2) := by
    intro i s
    have hrew : (fun g : Fin d → ℝ ↦ Real.exp (s * ⟪T i, WithLp.toLp 2 g⟫)) =
        fun g ↦ Real.exp (s * ((T i).ofLp ⬝ᵥ g)) := by
      funext g
      congr 2
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hrew]
    obtain ⟨hint, heq⟩ := TauCeti.integral_exp_mul_dotProduct_pi_gaussianReal (T i).ofLp 1 s
    refine ⟨hint, ?_⟩
    rw [heq]
    refine Real.exp_le_exp.mpr ?_
    have hnorm : ∑ j : Fin d, (T i).ofLp j ^ 2 ≤ 1 := by
      have hsq := EuclideanSpace.norm_sq_eq (T i)
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      rw [← hsq]
      nlinarith [hT i, norm_nonneg (T i)]
    simp only [NNReal.coe_one, one_mul]
    nlinarith [sq_nonneg s]
  have hexp_M_le : ∀ g : Fin d → ℝ,
      Real.exp (r * M g) ≤
        ∑ i : Fin N, (Real.exp (r * ⟪T i, WithLp.toLp 2 g⟫) +
          Real.exp ((-r) * ⟪T i, WithLp.toLp 2 g⟫)) := by
    intro g
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' hne
      (fun i : Fin N ↦ |⟪T i, WithLp.toLp 2 g⟫|)
    have h1 : Real.exp (r * M g) ≤
        Real.exp (r * ⟪T i₀, WithLp.toLp 2 g⟫) + Real.exp ((-r) * ⟪T i₀, WithLp.toLp 2 g⟫) := by
      rw [show M g = |⟪T i₀, WithLp.toLp 2 g⟫| from hi₀]
      rcases le_or_gt 0 ⟪T i₀, WithLp.toLp 2 g⟫ with hnn | hneg
      · rw [abs_of_nonneg hnn]; linarith [Real.exp_pos ((-r) * ⟪T i₀, WithLp.toLp 2 g⟫)]
      · rw [abs_of_neg hneg, show r * -⟪T i₀, WithLp.toLp 2 g⟫ =
            (-r) * ⟪T i₀, WithLp.toLp 2 g⟫ by ring]
        linarith [Real.exp_pos (r * ⟪T i₀, WithLp.toLp 2 g⟫)]
    exact h1.trans (Finset.single_le_sum
      (f := fun i : Fin N ↦ Real.exp (r * ⟪T i, WithLp.toLp 2 g⟫) +
        Real.exp ((-r) * ⟪T i, WithLp.toLp 2 g⟫))
      (fun i _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ i₀))
  have hterm_int : ∀ i : Fin N, Integrable (fun g : Fin d → ℝ ↦
      Real.exp (r * ⟪T i, WithLp.toLp 2 g⟫) + Real.exp ((-r) * ⟪T i, WithLp.toLp 2 g⟫)) P :=
    fun i ↦ (hexp_dot i r).1.add (hexp_dot i (-r)).1
  have hdom_int : Integrable (fun g : Fin d → ℝ ↦
      ∑ i : Fin N, (Real.exp (r * ⟪T i, WithLp.toLp 2 g⟫) +
        Real.exp ((-r) * ⟪T i, WithLp.toLp 2 g⟫))) P :=
    integrable_finsetSum _ fun i _ ↦ hterm_int i
  have hexp_M_int : Integrable (fun g : Fin d → ℝ ↦ Real.exp (r * M g)) P := by
    refine hdom_int.mono'
      (Real.continuous_exp.comp (continuous_const.mul hM_cont)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hexp_M_le g
  set μM : ℝ := ∫ g, M g ∂P
  have hjensen : Real.exp (r * μM) ≤ ∫ g, Real.exp (r * M g) ∂P := by
    have hpt : ∀ g : Fin d → ℝ,
        Real.exp (r * μM) + (r * Real.exp (r * μM)) * (M g - μM) ≤ Real.exp (r * M g) := by
      intro g
      have h1 := Real.add_one_le_exp (r * (M g - μM))
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (r * μM)).le
      have hexp : Real.exp (r * μM) * Real.exp (r * (M g - μM)) = Real.exp (r * M g) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hsub_int : Integrable (fun g : Fin d → ℝ ↦ M g - μM) P := hM_int.sub (integrable_const _)
    have hmul_int : Integrable (fun g : Fin d → ℝ ↦ (r * Real.exp (r * μM)) * (M g - μM)) P :=
      hsub_int.const_mul _
    have hint_lhs : Integrable (fun g : Fin d → ℝ ↦
        Real.exp (r * μM) + (r * Real.exp (r * μM)) * (M g - μM)) P :=
      (integrable_const _).add hmul_int
    have hle := integral_mono hint_lhs hexp_M_int hpt
    have heval : ∫ g, (Real.exp (r * μM) + (r * Real.exp (r * μM)) * (M g - μM)) ∂P =
        Real.exp (r * μM) := by
      rw [integral_add (integrable_const _) hmul_int, integral_const_mul,
        integral_sub hM_int (integrable_const _), integral_const, integral_const, probReal_univ,
        one_smul, one_smul]
      change Real.exp (r * μM) + r * Real.exp (r * μM) * (μM - μM) = Real.exp (r * μM)
      ring
    linarith
  have hub : ∫ g, Real.exp (r * M g) ∂P ≤ (2 * (N : ℝ)) * Real.exp (r ^ 2 / 2) := by
    calc ∫ g, Real.exp (r * M g) ∂P
        ≤ ∫ g, (∑ i : Fin N, (Real.exp (r * ⟪T i, WithLp.toLp 2 g⟫) +
            Real.exp ((-r) * ⟪T i, WithLp.toLp 2 g⟫))) ∂P :=
          integral_mono hexp_M_int hdom_int hexp_M_le
      _ = ∑ i : Fin N, (∫ g, Real.exp (r * ⟪T i, WithLp.toLp 2 g⟫) ∂P +
            ∫ g, Real.exp ((-r) * ⟪T i, WithLp.toLp 2 g⟫) ∂P) := by
          rw [integral_finsetSum _ fun i _ ↦ hterm_int i]
          refine Finset.sum_congr rfl fun i _ ↦ integral_add (hexp_dot i r).1 (hexp_dot i (-r)).1
      _ ≤ ∑ _i : Fin N, (Real.exp (r ^ 2 / 2) + Real.exp ((-r) ^ 2 / 2)) :=
          Finset.sum_le_sum fun i _ ↦ add_le_add (hexp_dot i r).2 (hexp_dot i (-r)).2
      _ = (2 * (N : ℝ)) * Real.exp (r ^ 2 / 2) := by
          simp only [neg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hlog_le := Real.log_le_log (Real.exp_pos _) (hjensen.trans hub)
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
  have hr_sq : r ^ 2 = 2 * Real.log (2 * (N : ℝ)) := Real.sq_sqrt (by positivity)
  have hmul : r * μM ≤ r * r := by nlinarith
  exact le_of_mul_le_mul_left hmul hr_pos

/-! ### Two-sided Gaussian Johnson–Lindenstrauss tail bound -/

private lemma one_sub_le_exp_neg_sub_sq_div_two {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - δ ≤ Real.exp (-δ - δ ^ 2 / 2) := by
  let f : ℝ → ℝ := fun x ↦ (1 - x) * Real.exp (x + x ^ 2 / 2)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (-(x ^ 2) * Real.exp (x + x ^ 2 / 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2) (1 + x) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      exact (hasDerivAt_id x).add hsq
    exact (h1.mul h2.exp).congr_deriv (by ring)
  have hanti : AntitoneOn f (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by
        rw [(hf_deriv x).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) (Real.exp_pos _).le)
  have hle : f δ ≤ f 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hδ) hδ
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-δ - δ ^ 2 / 2)).le
  have hcancel : Real.exp (δ + δ ^ 2 / 2) * Real.exp (-δ - δ ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; have : (δ + δ ^ 2 / 2) + (-δ - δ ^ 2 / 2) = 0 := by ring
    rw [this, Real.exp_zero]
  dsimp only [f] at hmul
  rw [mul_assoc, hcancel, mul_one, one_mul] at hmul
  exact hmul

private lemma one_add_le_exp_sub_sq_div_four {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    1 + δ ≤ Real.exp (δ - δ ^ 2 / 4) := by
  have hx : 0 ≤ δ - δ ^ 2 / 4 := by nlinarith
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, div_one,
    pow_one, Nat.cast_one, zero_add] at hsum
  nlinarith [sq_nonneg (δ ^ 2), mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hδ1)]

/-- Standard Gaussian JL tail bound for a single vector `v : EuclideanSpace ℝ (Fin d)`. -/
theorem gaussian_jl_pair_tail {m d : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (v : EuclideanSpace ℝ (Fin d)) :
    (Measure.pi fun _ : Σ _ : Fin m, Fin d ↦ gaussianReal 0 1).real
      {G | ¬ ((1 - δ) * ‖v‖ ^ 2 ≤ (1 / (m : ℝ)) * ∑ r : Fin m, (∑ j : Fin d, G ⟨r, j⟩ * v j) ^ 2 ∧
        (1 / (m : ℝ)) * ∑ r : Fin m, (∑ j : Fin d, G ⟨r, j⟩ * v j) ^ 2 ≤ (1 + δ) * ‖v‖ ^ 2)} ≤
      2 * Real.exp (-(m : ℝ) * δ ^ 2 / 8) := by
  set P := Measure.pi fun _ : Σ _ : Fin m, Fin d ↦ gaussianReal 0 1
  by_cases hv : v = 0
  · subst hv
    have hempty : {G : (Σ _ : Fin m, Fin d) → ℝ |
        ¬ ((1 - δ) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
          (1 / (m : ℝ)) * ∑ r : Fin m,
            (∑ j : Fin d, G ⟨r, j⟩ * (0 : EuclideanSpace ℝ (Fin d)) j) ^ 2 ∧
          (1 / (m : ℝ)) * ∑ r : Fin m,
            (∑ j : Fin d, G ⟨r, j⟩ * (0 : EuclideanSpace ℝ (Fin d)) j) ^ 2 ≤
          (1 + δ) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2)} = ∅ := by
      ext G; simp
    rw [hempty, measureReal_empty]
    positivity
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let u : Fin d → ℝ := fun j ↦ v j / ‖v‖
  have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hvsq := EuclideanSpace.norm_sq_eq v
      simp only [u, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]
      simp only [Real.norm_eq_abs, sq_abs] at hvsq
      rw [← hvsq, div_self (sq_pos_of_pos hv_pos).ne']
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  let mapRow : (Fin d → ℝ) → ℝ := fun row ↦ u ⬝ᵥ row
  have hrow_map : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map mapRow = gaussianReal 0 1 := by
    have h := ProbabilityTheory.pi_gaussianReal_map_dotProduct u
    have hnn : ‖WithLp.toLp 2 u‖₊ ^ 2 = 1 := by ext; simp [hu_norm]
    simpa [mapRow, hnn] using h
  let proj : ((Σ _ : Fin m, Fin d) → ℝ) → (Fin m → ℝ) := fun G r ↦ mapRow (fun j ↦ G ⟨r, j⟩)
  have hmp_proj : MeasurePreserving proj P (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    have h1 := TauCeti.measurePreserving_piCurry
      (X := fun (_ : Fin m) (_ : Fin d) ↦ ℝ) (fun _ _ ↦ gaussianReal 0 1)
    have h2 : MeasurePreserving (fun (M : Fin m → Fin d → ℝ) (r : Fin m) ↦ mapRow (M r))
        (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
      refine ⟨by fun_prop, ?_⟩
      have hsf : ∀ _ : Fin m,
          SigmaFinite ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map mapRow) :=
        fun _ ↦ by rw [hrow_map]; infer_instance
      rw [Measure.pi_map_pi fun _ ↦ (by fun_prop : Measurable mapRow).aemeasurable]
      simp_rw [hrow_map]
    exact h2.comp h1
  set Pm := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have hsum_eq : ∀ G : (Σ _ : Fin m, Fin d) → ℝ,
      (1 / (m : ℝ)) * ∑ r : Fin m, (∑ j : Fin d, G ⟨r, j⟩ * v j) ^ 2 =
      ((∑ r : Fin m, (proj G r) ^ 2) / (m : ℝ)) * ‖v‖ ^ 2 := by
    intro G
    have hrow : ∀ r : Fin m, (∑ j : Fin d, G ⟨r, j⟩ * v j) ^ 2 = (proj G r) ^ 2 * ‖v‖ ^ 2 := by
      intro r
      have h1 : ∑ j : Fin d, G ⟨r, j⟩ * v j = proj G r * ‖v‖ := by
        simp only [proj, mapRow, dotProduct, u, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hv_pos.ne']
      rw [h1, mul_pow]
    simp_rw [hrow, ← Finset.sum_mul]
    ring
  let A_hi : Set (Fin m → ℝ) := {z | (1 + δ) * (m : ℝ) ≤ ∑ r : Fin m, z r ^ 2}
  let A_lo : Set (Fin m → ℝ) := {z | -(1 - δ) * (m : ℝ) ≤ ∑ r : Fin m, (-1 : ℝ) * z r ^ 2}
  have hsub : {G | ¬ ((1 - δ) * ‖v‖ ^ 2 ≤
        (1 / (m : ℝ)) * ∑ r : Fin m, (∑ j : Fin d, G ⟨r, j⟩ * v j) ^ 2 ∧
        (1 / (m : ℝ)) * ∑ r : Fin m, (∑ j : Fin d, G ⟨r, j⟩ * v j) ^ 2 ≤ (1 + δ) * ‖v‖ ^ 2)} ⊆
      proj ⁻¹' A_hi ∪ proj ⁻¹' A_lo := by
    intro G hG
    simp only [Set.mem_ofPred_eq, hsum_eq G, not_and_or, not_le] at hG
    rcases hG with hlt | hgt
    · right
      simp only [mem_preimage, A_lo, Set.mem_ofPred_eq]
      have h1 : (∑ r : Fin m, (proj G r) ^ 2) / (m : ℝ) < 1 - δ :=
        lt_of_mul_lt_mul_right hlt (sq_pos_of_pos hv_pos).le
      have h2 : ∑ r : Fin m, (proj G r) ^ 2 < (1 - δ) * (m : ℝ) := (div_lt_iff₀ hm_pos).mp h1
      simp only [neg_one_mul, Finset.sum_neg_distrib]
      linarith
    · left
      simp only [mem_preimage, A_hi, Set.mem_ofPred_eq]
      have h1 : 1 + δ < (∑ r : Fin m, (proj G r) ^ 2) / (m : ℝ) :=
        lt_of_mul_lt_mul_right hgt (sq_pos_of_pos hv_pos).le
      have h2 : (1 + δ) * (m : ℝ) < ∑ r : Fin m, (proj G r) ^ 2 := (lt_div_iff₀ hm_pos).mp h1
      linarith
  have hA_hi_m : MeasurableSet A_hi := measurableSet_le measurable_const (by fun_prop)
  have hA_lo_m : MeasurableSet A_lo := measurableSet_le measurable_const (by fun_prop)
  have hhi : Pm.real A_hi ≤ Real.exp (-(m : ℝ) * δ ^ 2 / 8) := by
    let t : ℝ := δ / (2 * (1 + δ))
    have ht_pos : 0 < t := by positivity
    have ht_dom : ∀ _ : Fin m, 2 * t * (1 : ℝ) < 1 := fun _ ↦ by
      dsimp only [t]
      rw [mul_one, ← mul_div_assoc, div_lt_one (by positivity)]
      linarith
    have hint : Integrable (fun z : Fin m → ℝ ↦ Real.exp (t * ∑ r : Fin m, (1 : ℝ) * z r ^ 2)) Pm :=
      (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
        (fun _ : Fin m ↦ (1 : ℝ)) t).mpr ht_dom
    have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := Pm)
      (X := fun z : Fin m → ℝ ↦ ∑ r : Fin m, (1 : ℝ) * z r ^ 2) ((1 + δ) * (m : ℝ)) ht_pos.le hint
    have hset : A_hi = {z : Fin m → ℝ | (1 + δ) * (m : ℝ) ≤ ∑ r : Fin m, (1 : ℝ) * z r ^ 2} := by
      ext z; simp [A_hi]
    rw [hset]
    refine hch.trans ?_
    rw [TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal ht_dom]
    have h1m2t : (1 - 2 * t * (1 : ℝ)) ^ (-1 / 2 : ℝ) = √(1 + δ) := by
      have hval : 1 - 2 * t * (1 : ℝ) = (1 + δ)⁻¹ := by dsimp only [t]; field_simp; ring
      rw [hval, Real.inv_rpow (by positivity), show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
        Real.rpow_neg (by positivity), inv_inv, ← Real.sqrt_eq_rpow]
    simp_rw [h1m2t, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1step : Real.exp (-t * ((1 + δ) * (m : ℝ))) = (Real.exp (-(δ / 2))) ^ m := by
      rw [← Real.exp_nat_mul]
      congr 1; dsimp only [t]; field_simp
    rw [h1step, ← mul_pow]
    have hbase : Real.exp (-(δ / 2)) * √(1 + δ) ≤ Real.exp (-(δ ^ 2 / 8)) := by
      have hsqrt : √(1 + δ) ≤ Real.exp (δ / 2 - δ ^ 2 / 8) := by
        have h1 := one_add_le_exp_sub_sq_div_four hδ0.le (by linarith)
        have h2 := Real.sqrt_le_sqrt h1
        have h3 : √(Real.exp (δ - δ ^ 2 / 4)) = Real.exp (δ / 2 - δ ^ 2 / 8) := by
          rw [← Real.exp_half]; congr 1; ring
        linarith
      calc Real.exp (-(δ / 2)) * √(1 + δ)
          ≤ Real.exp (-(δ / 2)) * Real.exp (δ / 2 - δ ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left hsqrt (Real.exp_pos _).le
        _ = Real.exp (-(δ ^ 2 / 8)) := by rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp (-(δ / 2)) * √(1 + δ)) ^ m
        ≤ (Real.exp (-(δ ^ 2 / 8))) ^ m := pow_le_pow_left₀ (by positivity) hbase m
      _ = Real.exp (-(m : ℝ) * δ ^ 2 / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hlo : Pm.real A_lo ≤ Real.exp (-(m : ℝ) * δ ^ 2 / 8) := by
    let t : ℝ := δ / (2 * (1 - δ))
    have h1m : 0 < 1 - δ := by linarith
    have ht_pos : 0 < t := div_pos hδ0 (by positivity)
    have ht_dom : ∀ _ : Fin m, 2 * t * (-1 : ℝ) < 1 := fun _ ↦ by linarith
    have hint : Integrable
        (fun z : Fin m → ℝ ↦ Real.exp (t * ∑ r : Fin m, (-1 : ℝ) * z r ^ 2)) Pm :=
      (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
        (fun _ : Fin m ↦ (-1 : ℝ)) t).mpr ht_dom
    have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := Pm)
      (X := fun z : Fin m → ℝ ↦ ∑ r : Fin m, (-1 : ℝ) * z r ^ 2) (-(1 - δ) * (m : ℝ)) ht_pos.le hint
    refine hch.trans ?_
    rw [TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal ht_dom]
    have h1m2t : (1 - 2 * t * (-1 : ℝ)) ^ (-1 / 2 : ℝ) = √(1 - δ) := by
      have hval : 1 - 2 * t * (-1 : ℝ) = (1 - δ)⁻¹ := by
        dsimp only [t]; field_simp [h1m.ne']; ring
      rw [hval, Real.inv_rpow h1m.le, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
        Real.rpow_neg h1m.le, inv_inv, ← Real.sqrt_eq_rpow]
    simp_rw [h1m2t, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1step : Real.exp (-t * (-(1 - δ) * (m : ℝ))) = (Real.exp (δ / 2)) ^ m := by
      rw [← Real.exp_nat_mul]
      congr 1; dsimp only [t]; field_simp [h1m.ne']
    rw [h1step, ← mul_pow]
    have hbase : Real.exp (δ / 2) * √(1 - δ) ≤ Real.exp (-(δ ^ 2 / 8)) := by
      have hsqrt : √(1 - δ) ≤ Real.exp (-δ / 2 - δ ^ 2 / 4) := by
        have h1 := one_sub_le_exp_neg_sub_sq_div_two hδ0.le
        have h2 := Real.sqrt_le_sqrt h1
        have h3 : √(Real.exp (-δ - δ ^ 2 / 2)) = Real.exp (-δ / 2 - δ ^ 2 / 4) := by
          rw [← Real.exp_half]; congr 1; ring
        linarith
      calc Real.exp (δ / 2) * √(1 - δ)
          ≤ Real.exp (δ / 2) * Real.exp (-δ / 2 - δ ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left hsqrt (Real.exp_pos _).le
        _ = Real.exp (-(δ ^ 2 / 4)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(δ ^ 2 / 8)) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ])
    calc (Real.exp (δ / 2) * √(1 - δ)) ^ m
        ≤ (Real.exp (-(δ ^ 2 / 8))) ^ m := pow_le_pow_left₀ (by positivity) hbase m
      _ = Real.exp (-(m : ℝ) * δ ^ 2 / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmeas_union : P.real (proj ⁻¹' A_hi ∪ proj ⁻¹' A_lo) ≤
      P.real (proj ⁻¹' A_hi) + P.real (proj ⁻¹' A_lo) := measureReal_union_le _ _
  have hpre_hi : P.real (proj ⁻¹' A_hi) = Pm.real A_hi := by
    rw [measureReal_def, measureReal_def, hmp_proj.measure_preimage hA_hi_m.nullMeasurableSet]
  have hpre_lo : P.real (proj ⁻¹' A_lo) = Pm.real A_lo := by
    rw [measureReal_def, measureReal_def, hmp_proj.measure_preimage hA_lo_m.nullMeasurableSet]
  have hmono : P.real {G | ¬ ((1 - δ) * ‖v‖ ^ 2 ≤
        (1 / (m : ℝ)) * ∑ r : Fin m, (∑ j : Fin d, G ⟨r, j⟩ * v j) ^ 2 ∧
        (1 / (m : ℝ)) * ∑ r : Fin m, (∑ j : Fin d, G ⟨r, j⟩ * v j) ^ 2 ≤ (1 + δ) * ‖v‖ ^ 2)} ≤
      P.real (proj ⁻¹' A_hi ∪ proj ⁻¹' A_lo) := measureReal_mono hsub
  linarith

end

end Papers.arxiv_1907_06857
