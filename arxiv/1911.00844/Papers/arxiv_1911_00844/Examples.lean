module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Kungurtsev, "Distributed
   Stochastic Nonsmooth Nonconvex Optimization", arXiv:1911.00844v1,
   https://arxiv.org/abs/1911.00844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_00844.Convergence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Motivating Nonsmooth Nonconvex Examples (`arXiv:1911.00844v1`)

Concrete motivating examples for Vyacheslav Kungurtsev, *Distributed Stochastic Nonsmooth Nonconvex
Optimization*, `arXiv:1911.00844v1` (`main.tex`, Section 2.2 and
Section 4):

1. **Section 2.2 DNN/ReLU/sigmoid/`ℓ¹` example (`ll. 212–228`)**:
   - `logisticSigmoid`, `relu`, `dnnExample`: nested sigmoid, ReLU, `max`, and `ℓ¹` loss
     objective on `EuclideanSpace ℝ (Fin 3)`, shown to be continuous, nonconvex, nondifferentiable
     at `0`, and non-separable across coordinates, together with
     `not_isWeaklyConvex_abs_relu_sub_one` proving that `|relu t - 1|` fails weak convexity for
     every modulus `ρ`.
2. **Nonconvex finite-max $C^{1,1}$ double-well objective**:
   - `doubleWellBranch`, `doubleWellBranchGrad`, `doubleWellMax`, `doubleWellGlobal`: finite
     maximum of two smooth `7`-Lipschitz-gradient branches (`t² / 2` and
     `t² / 2 + (1 + t²)⁻¹ - 1 / 2`), shown to be continuous, nonconvex, nondifferentiable at
     `1`, `21`-weakly convex on `3` agents, and to have at most two critical values (hence empty
     interior).

End-to-end trajectory and 3-agent stochastic / Cesàro convergence witnesses built on
`doubleWellGlobal` reside in `Papers/arxiv_1911_00844/Witnesses.lean`.

## Main declarations

- `Papers.arxiv_1911_00844.logisticSigmoid`
- `Papers.arxiv_1911_00844.relu`
- `Papers.arxiv_1911_00844.dnnExample`
- `Papers.arxiv_1911_00844.not_isWeaklyConvex_abs_relu_sub_one`
- `Papers.arxiv_1911_00844.dnnExample_properties`
- `Papers.arxiv_1911_00844.doubleWellBranch`
- `Papers.arxiv_1911_00844.doubleWellBranchGrad`
- `Papers.arxiv_1911_00844.doubleWellMax`
- `Papers.arxiv_1911_00844.doubleWellGlobal`
- `Papers.arxiv_1911_00844.doubleWellGlobal_properties`

## Source correspondence

- `main.tex`, Section 2.2 (`ll. 212–228`) and Assumption 3
  (`ll. 192–210`).

## Formalization Notes

- See `README.md` (`## Formalization Notes`); none specific to this module.
-/

public section

namespace Papers.arxiv_1911_00844

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal ENNReal Topology InnerProductSpace Matrix Pointwise

/-! ### 1. Section 2.2 Deep Neural Network / ReLU / Sigmoid / `ℓ¹` Example -/

section DNNExample

/-- Standard logistic sigmoid activation `(1 + exp (-t))⁻¹`. -/
noncomputable def logisticSigmoid (t : ℝ) : ℝ :=
  (1 + Real.exp (-t))⁻¹

/-- Definitional expansion of `logisticSigmoid`. -/
lemma logisticSigmoid_def (t : ℝ) :
    logisticSigmoid t = (1 + Real.exp (-t))⁻¹ := by rfl

/-- `logisticSigmoid t` is strictly positive for every `t : ℝ`. -/
lemma logisticSigmoid_pos (t : ℝ) : 0 < logisticSigmoid t := by
  dsimp only [logisticSigmoid]
  positivity

/-- `logisticSigmoid t < 1` for every `t : ℝ`. -/
lemma logisticSigmoid_lt_one (t : ℝ) : logisticSigmoid t < 1 := by
  dsimp only [logisticSigmoid]
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-t)]

/-- Derivative of `logisticSigmoid`: `σ'(t) = exp (-t) / (1 + exp (-t))²`. -/
lemma hasDerivAt_logisticSigmoid (t : ℝ) :
    HasDerivAt logisticSigmoid (Real.exp (-t) / (1 + Real.exp (-t)) ^ 2) t := by
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-t)) t := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
      exact h.congr_deriv (by ring)
    exact hexp.const_add (1 : ℝ)
  have hne : 1 + Real.exp (-t) ≠ 0 := by positivity
  refine (hden.inv hne).congr_deriv ?_
  ring

/-- Continuity of `logisticSigmoid`. -/
lemma continuous_logisticSigmoid : Continuous logisticSigmoid :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_logisticSigmoid t).continuousAt

/-- Rectified linear unit activation `max 0 t`. -/
def relu (t : ℝ) : ℝ :=
  max 0 t

/-- Definitional expansion of `relu`. -/
lemma relu_def (t : ℝ) : relu t = max 0 t := by rfl

/-- Evaluation formula for `relu`. -/
@[simp, grind =]
lemma relu_apply (t : ℝ) : relu t = max 0 t := by rfl

/-- Continuity of `relu`. -/
lemma continuous_relu : Continuous relu :=
  continuous_const.max continuous_id

/-- The nested ReLU-`ℓ¹` composition `t ↦ |relu t - 1|` fails `ρ`-weak convexity for every `ρ : ℝ`,
demonstrating that the Section 2.2 DNN example lies outside the weakly convex / finite-max $C^{1,1}$
class. -/
theorem not_isWeaklyConvex_abs_relu_sub_one (ρ : ℝ) :
    ¬ NonsmoothOptimization.IsWeaklyConvex ρ (fun t : ℝ ↦ |relu t - 1|) := by
  intro hwc
  let f : ℝ → ℝ := fun t ↦ |relu t - 1|
  let ε : ℝ := min 1 (1 / (|ρ| + 2))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_lt : ρ * ε < 1 := by
    have hε_le2 : ε ≤ 1 / (|ρ| + 2) := min_le_right _ _
    have hmul : |ρ| * ε ≤ |ρ| / (|ρ| + 2) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hε_le2 (abs_nonneg ρ)
    have hfrac : |ρ| / (|ρ| + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [abs_nonneg ρ]
    exact (mul_le_mul_of_nonneg_right (le_abs_self ρ) hε_pos.le).trans_lt (hmul.trans_lt hfrac)
  have hsec := (NonsmoothOptimization.isWeaklyConvex_iff_secant.1 hwc) (-ε) ε
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (-ε) + (1 / 2 : ℝ) • ε = 0 := by simp [smul_eq_mul]
  have hdiff : ‖(-ε) - ε‖ = 2 * ε := by
    rw [Real.norm_eq_abs, show (-ε) - ε = -(2 * ε) by ring, abs_neg,
      abs_of_pos (by linarith)]
  have hf_neg : f (-ε) = 1 := by
    dsimp only [f, relu]
    rw [max_eq_left (by linarith)]
    norm_num
  have hf_pos : f ε = 1 - ε := by
    dsimp only [f, relu]
    rw [max_eq_right hε_pos.le, abs_of_nonpos (by linarith)]
    ring
  have hf_zero : f 0 = 1 := by
    dsimp only [f, relu]
    norm_num
  dsimp only [f] at hf_neg hf_pos hf_zero
  rw [hmid, hdiff, hf_neg, hf_pos, hf_zero] at hsec
  have h1 : ε ≤ ρ * ε * ε := by
    have hquad : (1 / 2 : ℝ) * (1 / 2) * (ρ / 2) * (2 * ε) ^ 2 = (1 / 2) * (ρ * ε ^ 2) := by ring
    linarith
  have h2 : ρ * ε * ε < 1 * ε := mul_lt_mul_of_pos_right hε_lt hε_pos
  linarith

/-- Nested neural-network loss from Section 2.2 (`main.tex`, `ll. 217–227`) combining nested
`logisticSigmoid`, `relu`, `max`, and an `ℓ¹` loss over `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def dnnExample (z θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  |logisticSigmoid (max (logisticSigmoid (θ 1 * z 1)) (relu (θ 2 * z 2)) + θ 0 * z 0) - z 0| +
    |relu (θ 2 * z 2) - z 2|

/-- Definitional expansion of `dnnExample`. -/
lemma dnnExample_def (z θ : EuclideanSpace ℝ (Fin 3)) :
    dnnExample z θ =
      |logisticSigmoid (max (logisticSigmoid (θ 1 * z 1)) (relu (θ 2 * z 2)) + θ 0 * z 0) -
        z 0| + |relu (θ 2 * z 2) - z 2| := by rfl

/-- The Section 2.2 DNN/ReLU/sigmoid/`ℓ¹` objective is continuous, nonconvex, nondifferentiable
at `0`, and non-separable across coordinates (`z = ![1, 1, 1]`). -/
theorem dnnExample_properties :
    let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := dnnExample z
    Continuous f ∧
      ¬ ConvexOn ℝ Set.univ f ∧
      ¬ DifferentiableAt ℝ f 0 ∧
      ¬ (∃ g₀ : ℝ → ℝ, ∃ g₁₂ : ℝ → ℝ → ℝ, ∀ θ : EuclideanSpace ℝ (Fin 3),
        f θ = g₀ (θ 0) + g₁₂ (θ 1) (θ 2)) := by
  intro z f
  have hz0 : z 0 = 1 := rfl
  have hz1 : z 1 = 1 := rfl
  have hz2 : z 2 = 1 := rfl
  have hsig0 : logisticSigmoid 0 = 1 / 2 := by
    simp [logisticSigmoid]; norm_num
  have hcont : Continuous f := by
    dsimp only [f, dnnExample]
    have h0 : Continuous fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
    have h1 : Continuous fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
    have h2 : Continuous fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ 2 :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
    refine Continuous.add ?_ ?_
    · refine Continuous.abs ((continuous_logisticSigmoid.comp ?_).sub continuous_const)
      exact ((continuous_logisticSigmoid.comp (h1.mul continuous_const)).max
        (continuous_relu.comp (h2.mul continuous_const))).add (h0.mul continuous_const)
    · exact Continuous.abs ((continuous_relu.comp (h2.mul continuous_const)).sub continuous_const)
  have hf_small : ∀ t : ℝ, |t| ≤ 1 / 2 →
      f (WithLp.toLp 2 ![0, 0, t]) = |logisticSigmoid (1 / 2) - 1| + |relu t - 1| := by
    intro t ht
    have hmax : max (logisticSigmoid 0) (relu t) = 1 / 2 := by
      rw [hsig0, max_eq_left (by rw [relu_apply]; exact max_le (by norm_num) (abs_le.mp ht).2)]
    dsimp only [f, dnnExample]
    rw [hz0, hz1, hz2]
    change |logisticSigmoid (max (logisticSigmoid (0 * 1)) (relu (t * 1)) + 0 * 1) - 1| +
      |relu (t * 1) - 1| = _
    rw [zero_mul, mul_one, add_zero, hmax]
  have hnot_conv : ¬ ConvexOn ℝ Set.univ f := by
    intro hc
    let pneg : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -1 / 2]
    let ppos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1 / 2]
    have hmid_pt : (1 / 2 : ℝ) • pneg + (1 / 2 : ℝ) • ppos = 0 := by
      ext i; fin_cases i <;> simp [pneg, ppos]; norm_num
    have h1 : f pneg = |logisticSigmoid (1 / 2) - 1| + 1 := by
      have heq := hf_small (-1 / 2) (by norm_num)
      have hrel : |relu (-1 / 2) - 1| = 1 := by
        rw [relu_apply, max_eq_left (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
        norm_num
      change f (WithLp.toLp 2 ![0, 0, -1 / 2]) = _
      rw [heq, hrel]
    have h2 : f ppos = |logisticSigmoid (1 / 2) - 1| + 1 / 2 := by
      have heq := hf_small (1 / 2) (by norm_num)
      have hrel : |relu (1 / 2) - 1| = 1 / 2 := by
        rw [relu_apply, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      change f (WithLp.toLp 2 ![0, 0, 1 / 2]) = _
      rw [heq, hrel]
    have h0_val : f 0 = |logisticSigmoid (1 / 2) - 1| + 1 := by
      have heq := hf_small 0 (by norm_num)
      have h0p : (WithLp.toLp 2 ![0, 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
        ext i; fin_cases i <;> simp
      rw [h0p] at heq
      rw [heq, relu_apply, max_self]
      norm_num
    have hineq := hc.2 (Set.mem_univ pneg) (Set.mem_univ ppos)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid_pt, h0_val, h1, h2] at hineq
    simp only [smul_eq_mul] at hineq
    linarith
  have hnot_diff : ¬ DifferentiableAt ℝ f 0 := by
    intro hdiff
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    have hslice : HasDerivAt (fun t : ℝ ↦ f (t • v)) (fderiv ℝ f 0 v) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
        exact ((hasDerivAt_id' (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)
      have hdiff0 : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • v) := by
        rw [zero_smul]
        exact hdiff.hasFDerivAt
      exact hdiff0.comp_hasDerivAt (0 : ℝ) hline
    have hleft_on : Set.EqOn (fun t : ℝ ↦ f (t • v))
        (fun _ ↦ |logisticSigmoid (1 / 2) - 1| + 1) (Set.Icc (-1 / 2 : ℝ) 0) := fun t ht ↦ by
      dsimp only
      have hpt : t • v = WithLp.toLp 2 ![0, 0, t] := by
        ext i; fin_cases i <;> simp [v]
      rw [hpt, hf_small t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩), relu_apply,
        max_eq_left ht.2]
      norm_num
    have hright_on : Set.EqOn (fun t : ℝ ↦ f (t • v))
        (fun t ↦ |logisticSigmoid (1 / 2) - 1| + 1 - t) (Set.Icc (0 : ℝ) (1 / 2)) :=
      fun t ht ↦ by
        dsimp only
        have hpt : t • v = WithLp.toLp 2 ![0, 0, t] := by
          ext i; fin_cases i <;> simp [v]
        rw [hpt, hf_small t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩), relu_apply,
          max_eq_right ht.1, abs_of_nonpos (a := t - 1) (by linarith [ht.2])]
        ring
    have hleft_ev : (fun t : ℝ ↦ f (t • v)) =ᶠ[𝓝[≤] (0 : ℝ)]
        (fun _ ↦ |logisticSigmoid (1 / 2) - 1| + 1) :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhdsLE (by norm_num : (-1 / 2 : ℝ) < 0)) hleft_on
    have hright_ev : (fun t : ℝ ↦ f (t • v)) =ᶠ[𝓝[≥] (0 : ℝ)]
        (fun t ↦ |logisticSigmoid (1 / 2) - 1| + 1 - t) :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1 / 2)) hright_on
    have hderiv_left : HasDerivWithinAt (fun t : ℝ ↦ f (t • v)) 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) _).hasDerivWithinAt.congr_of_eventuallyEq hleft_ev
        (hleft_on ⟨by norm_num, le_rfl⟩)
    have hderiv_right : HasDerivWithinAt (fun t : ℝ ↦ f (t • v)) (-1) (Set.Ici 0) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ |logisticSigmoid (1 / 2) - 1| + 1 - t) (-1) 0 :=
        (hasDerivAt_id' (0 : ℝ)).const_sub (|logisticSigmoid (1 / 2) - 1| + 1)
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hright_ev (hright_on ⟨le_rfl, by norm_num⟩)
    have h0_eq : fderiv ℝ f 0 v = 0 :=
      (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hslice.hasDerivWithinAt hderiv_left
    have hm1_eq : fderiv ℝ f 0 v = -1 :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hslice.hasDerivWithinAt hderiv_right
    linarith
  have hnot_sep : ¬ (∃ g₀ : ℝ → ℝ, ∃ g₁₂ : ℝ → ℝ → ℝ, ∀ θ : EuclideanSpace ℝ (Fin 3),
      f θ = g₀ (θ 0) + g₁₂ (θ 1) (θ 2)) := by
    rintro ⟨g₀, g₁₂, hsep⟩
    let p00 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    let p10 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
    let p01 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let p11 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 1]
    have hdiff_eq : f p00 - f p10 = f p01 - f p11 := by
      have h00 := hsep p00
      have h10 := hsep p10
      have h01 := hsep p01
      have h11 := hsep p11
      have ha : p00 0 = 0 := rfl
      have hb : p10 0 = -1 := rfl
      have hc : p01 0 = 0 := rfl
      have hd : p11 0 = -1 := rfl
      have h1a : p00 1 = 0 := rfl
      have h1b : p10 1 = 0 := rfl
      have h1c : p01 1 = 0 := rfl
      have h1d : p11 1 = 0 := rfl
      have h2a : p00 2 = 0 := rfl
      have h2b : p10 2 = 0 := rfl
      have h2c : p01 2 = 1 := rfl
      have h2d : p11 2 = 1 := rfl
      rw [ha, h1a, h2a] at h00
      rw [hb, h1b, h2b] at h10
      rw [hc, h1c, h2c] at h01
      rw [hd, h1d, h2d] at h11
      linarith
    have hval00 : f p00 = 1 - logisticSigmoid (1 / 2) + 1 := by
      have hlt := logisticSigmoid_lt_one (1 / 2)
      change |logisticSigmoid (max (logisticSigmoid (0 * 1)) (relu (0 * 1)) + 0 * 1) - 1| +
        |relu (0 * 1) - 1| = _
      rw [zero_mul, add_zero, hsig0, relu_apply, max_self,
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_neg (sub_neg.mpr hlt)]
      norm_num
    have hval10 : f p10 = 1 - logisticSigmoid (-1 / 2) + 1 := by
      have hlt := logisticSigmoid_lt_one (-1 / 2)
      change |logisticSigmoid (max (logisticSigmoid (0 * 1)) (relu (0 * 1)) + (-1) * 1) - 1| +
        |relu (0 * 1) - 1| = _
      rw [zero_mul, hsig0, relu_apply, max_self, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
        show (1 / 2 : ℝ) + (-1 : ℝ) * 1 = -1 / 2 by ring, abs_of_neg (sub_neg.mpr hlt)]
      norm_num
    have hval01 : f p01 = 1 - logisticSigmoid 1 := by
      have hlt := logisticSigmoid_lt_one 1
      change |logisticSigmoid (max (logisticSigmoid (0 * 1)) (relu (1 * 1)) + 0 * 1) - 1| +
        |relu (1 * 1) - 1| = _
      rw [zero_mul, mul_one, add_zero, hsig0, relu_apply, max_eq_right zero_le_one,
        max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), abs_of_neg (sub_neg.mpr hlt)]
      norm_num
    have hval11 : f p11 = 1 / 2 := by
      change |logisticSigmoid (max (logisticSigmoid (0 * 1)) (relu (1 * 1)) + (-1) * 1) - 1| +
        |relu (1 * 1) - 1| = _
      rw [zero_mul, mul_one, hsig0, relu_apply, max_eq_right zero_le_one,
        max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
        show (1 : ℝ) + (-1 : ℝ) * 1 = 0 by ring, hsig0]
      norm_num
    rw [hval00, hval10, hval01, hval11] at hdiff_eq
    let u : ℝ := Real.exp (1 / 2)
    have hu_gt : 1 < u := Real.one_lt_exp_iff.mpr (by norm_num)
    have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt
    have hexp_neg : Real.exp (-(1 / 2)) = u⁻¹ := Real.exp_neg (1 / 2)
    have hexp_m1 : Real.exp (-1) = (u ^ 2)⁻¹ := by
      rw [show (-1 : ℝ) = -(((2 : ℕ) : ℝ) * (1 / 2)) by norm_num, Real.exp_neg, Real.exp_nat_mul]
    have hsig_m12 : logisticSigmoid (-1 / 2) = 1 / (1 + u) := by
      dsimp only [logisticSigmoid, u]
      rw [one_div]
      congr 2
      norm_num
    have hsig_p12 : logisticSigmoid (1 / 2) = u / (u + 1) := by
      dsimp only [logisticSigmoid]
      rw [hexp_neg]
      have h1u : u + 1 ≠ 0 := by positivity
      field_simp [hu_pos.ne', h1u]
    have hsig_1 : logisticSigmoid 1 = u ^ 2 / (u ^ 2 + 1) := by
      dsimp only [logisticSigmoid]
      rw [hexp_m1]
      have hu2 : u ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hu_pos.ne', hu2]
    rw [hsig_m12, hsig_p12, hsig_1] at hdiff_eq
    have hden1 : u + 1 ≠ 0 := by positivity
    have hden2 : 1 + u ≠ 0 := by positivity
    have hden3 : u ^ 2 + 1 ≠ 0 := by positivity
    field_simp at hdiff_eq
    have hprod : (u + 1) * (u - 1) ^ 3 = 0 := by
      have hid : (u + 1) * (u - 1) ^ 3 =
          (u + 1) * (1 + u) * ((u ^ 2 + 1 - u ^ 2) * 2 - (u ^ 2 + 1)) -
          ((u + 1 - u + (u + 1)) * (1 + u) -
            (u + 1) * (1 + u - 1 + (1 + u))) * (u ^ 2 + 1) * 2 := by ring
      linarith
    have hprod_pos : 0 < (u + 1) * (u - 1) ^ 3 :=
      mul_pos (by linarith) (pow_pos (by linarith) 3)
    linarith
  exact ⟨hcont, hnot_conv, hnot_diff, hnot_sep⟩

end DNNExample

/-! ### 2. Nonconvex Finite-Max $C^{1,1}$ Double-Well Objective -/

section DoubleWellExample

/-- Two smooth 1D branches on `EuclideanSpace ℝ (Fin 1)`: `j = 0` gives `t² / 2` and `j = 1`
gives `t² / 2 + (1 + t²)⁻¹ - 1 / 2`. -/
noncomputable def doubleWellBranch (j : Fin 2) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if j = 0 then (1 / 2 : ℝ) * (θ 0) ^ 2 else (1 / 2 : ℝ) * (θ 0) ^ 2 + (1 + (θ 0) ^ 2)⁻¹ - 1 / 2

/-- Definitional expansion of `doubleWellBranch`. -/
lemma doubleWellBranch_def (j : Fin 2) (θ : EuclideanSpace ℝ (Fin 1)) :
    doubleWellBranch j θ =
      if j = 0 then (1 / 2 : ℝ) * (θ 0) ^ 2
      else (1 / 2 : ℝ) * (θ 0) ^ 2 + (1 + (θ 0) ^ 2)⁻¹ - 1 / 2 := by rfl

/-- Exact gradient formula for `doubleWellBranch j`. -/
noncomputable def doubleWellBranchGrad (j : Fin 2) (θ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![if j = 0 then θ 0 else θ 0 * (1 - 2 / (1 + (θ 0) ^ 2) ^ 2)]

/-- Definitional expansion of `doubleWellBranchGrad`. -/
lemma doubleWellBranchGrad_def (j : Fin 2) (θ : EuclideanSpace ℝ (Fin 1)) :
    doubleWellBranchGrad j θ =
      WithLp.toLp 2 ![if j = 0 then θ 0 else θ 0 * (1 - 2 / (1 + (θ 0) ^ 2) ^ 2)] := by rfl

/-- Coordinate evaluation formula for `doubleWellBranchGrad`. -/
@[simp, grind =]
lemma doubleWellBranchGrad_apply (j : Fin 2) (θ : EuclideanSpace ℝ (Fin 1)) :
    doubleWellBranchGrad j θ 0 =
      if j = 0 then θ 0 else θ 0 * (1 - 2 / (1 + (θ 0) ^ 2) ^ 2) := by rfl

/-- Pointwise finite maximum of the two `doubleWellBranch` components. -/
noncomputable def doubleWellMax : EuclideanSpace ℝ (Fin 1) → ℝ :=
  localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch

/-- Definitional expansion of `doubleWellMax`. -/
lemma doubleWellMax_def (θ : EuclideanSpace ℝ (Fin 1)) :
    doubleWellMax θ =
      localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch θ := by rfl

/-- Three-agent distributed objective built from `doubleWellMax`. -/
noncomputable def doubleWellGlobal : EuclideanSpace ℝ (Fin 1) → ℝ :=
  globalObjective fun _ : Fin 3 ↦ doubleWellMax

/-- Definitional expansion of `doubleWellGlobal`. -/
lemma doubleWellGlobal_def (θ : EuclideanSpace ℝ (Fin 1)) :
    doubleWellGlobal θ = globalObjective (fun _ : Fin 3 ↦ doubleWellMax) θ := by rfl

private lemma doubleWellMax_eq_max (θ : EuclideanSpace ℝ (Fin 1)) :
    doubleWellMax θ = max (doubleWellBranch 0 θ) (doubleWellBranch 1 θ) := by
  rw [doubleWellMax_def, localMaxObjective_apply]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Finset.le_sup' (fun j : Fin 2 ↦ doubleWellBranch j θ) (Finset.mem_univ 0)
  · exact Finset.le_sup' (fun j : Fin 2 ↦ doubleWellBranch j θ) (Finset.mem_univ 1)

private lemma norm_finOne (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [← Real.sqrt_sq (abs_nonneg (v 0)), PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs]

private lemma doubleWellBranch_hasDerivAt (j : Fin 2) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦
        if j = 0 then (1 / 2 : ℝ) * x ^ 2 else (1 / 2 : ℝ) * x ^ 2 + (1 + x ^ 2)⁻¹ - 1 / 2)
      (if j = 0 then t else t * (1 - 2 / (1 + t ^ 2) ^ 2)) t := by
  have hsq : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) t t := by
    have h1 := ((hasDerivAt_id' t).pow 2).const_mul (1 / 2 : ℝ)
    exact h1.congr_deriv (by ring)
  fin_cases j
  · exact hsq
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
      have h1 := ((hasDerivAt_id' t).pow 2).const_add (1 : ℝ)
      exact h1.congr_deriv (by ring)
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    have hinv := hden.inv hpos
    have hcomb := (hsq.add hinv).sub_const (1 / 2 : ℝ)
    refine hcomb.congr_deriv ?_
    field_simp [hpos]
    ring

/-- Every branch `doubleWellBranch j` has gradient `doubleWellBranchGrad j θ` everywhere. -/
lemma hasGradientAt_doubleWellBranch (j : Fin 2) (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (doubleWellBranch j) (doubleWellBranchGrad j θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hcomp := (doubleWellBranch_hasDerivAt j (θ 0)).hasFDerivAt.comp θ e₀.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, e₀, PiLp.proj_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    doubleWellBranchGrad, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial]

private lemma doubleWellGradScalar_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * (1 - 2 / (1 + x ^ 2) ^ 2))
      (1 + (6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3) t := by
  have hden_ne : 1 + t ^ 2 ≠ 0 := by positivity
  have hden2_ne : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t :=
    ((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t := by
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t :=
      (((hasDerivAt_id' t).pow 2).const_add (1 : ℝ)).congr_deriv (by ring)
    exact (hinner.pow 2).congr_deriv (by ring)
  have hfrac : HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x ^ 2) ^ 2)
      ((2 - 6 * t ^ 2) / (1 + t ^ 2) ^ 3) t := by
    refine (hnum.div hden hden2_ne).congr_deriv ?_
    field_simp [hden_ne]
    ring
  have hsub := (hasDerivAt_id' t).sub hfrac
  have heq : (fun x : ℝ ↦ x * (1 - 2 / (1 + x ^ 2) ^ 2)) =
      fun x : ℝ ↦ x - 2 * x / (1 + x ^ 2) ^ 2 := funext fun x ↦ by ring
  rw [heq]
  refine hsub.congr_deriv ?_
  field_simp [hden_ne]
  ring

/-- Global `7`-Lipschitz continuity of the branch gradients `doubleWellBranchGrad j`. -/
lemma lipschitz_doubleWellBranchGrad (j : Fin 2) (θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)) :
    ‖doubleWellBranchGrad j θ₁ - doubleWellBranchGrad j θ₂‖ ≤ 7 * ‖θ₁ - θ₂‖ := by
  have hdiff_eq : doubleWellBranchGrad j θ₁ - doubleWellBranchGrad j θ₂ =
      WithLp.toLp 2 ![(doubleWellBranchGrad j θ₁ 0 - doubleWellBranchGrad j θ₂ 0)] := by
    ext i; fin_cases i; simp [doubleWellBranchGrad]
  rw [hdiff_eq, norm_finOne, norm_finOne]
  change |doubleWellBranchGrad j θ₁ 0 - doubleWellBranchGrad j θ₂ 0| ≤ 7 * |θ₁ 0 - θ₂ 0|
  fin_cases j
  · simp only [Fin.zero_eta, doubleWellBranchGrad, Matrix.cons_val_zero, ↓reduceIte]
    linarith [abs_nonneg (θ₁ 0 - θ₂ 0)]
  · simp only [Fin.mk_one, doubleWellBranchGrad, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero]
    have hbound : ∀ x : ℝ, ‖1 + (6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3‖ ≤ 7 := fun x ↦ by
      have hx1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
      have hx2 : 1 ≤ (1 + x ^ 2) ^ 2 := by nlinarith
      have hx3 : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 3 := by nlinarith
      have hnum_le : |6 * x ^ 2 - 2| ≤ 6 * (1 + x ^ 2) ^ 3 := by
        calc |6 * x ^ 2 - 2| ≤ |6 * x ^ 2| + |(-2 : ℝ)| := abs_add_le _ _
          _ = 6 * x ^ 2 + 2 := by
              rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by norm_num)]
          _ ≤ 6 * (1 + x ^ 2) := by linarith
          _ ≤ 6 * (1 + x ^ 2) ^ 3 := by linarith
      have hpos3 : (0 : ℝ) < (1 + x ^ 2) ^ 3 := by positivity
      have hfrac_le : |(6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3| ≤ 6 := by
        rw [abs_div, abs_of_pos hpos3, div_le_iff₀ hpos3]
        linarith
      rw [Real.norm_eq_abs]
      calc |1 + (6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3|
          ≤ |(1 : ℝ)| + |(6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3| := abs_add_le _ _
        _ ≤ 1 + 6 := by rw [abs_one]; linarith
        _ = 7 := by norm_num
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (doubleWellGradScalar_hasDerivAt x).hasDerivWithinAt)
      (fun x _ ↦ hbound x) (Set.mem_univ (θ₂ 0)) (Set.mem_univ (θ₁ 0))
    simpa only [Real.norm_eq_abs] using hmvt

private lemma doubleWellBranch_hasGradientAt_finThree :
    ∀ _i : Fin 3, ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ θ,
      HasGradientAt (doubleWellBranch j) (doubleWellBranchGrad j θ) θ :=
  fun _ j _ θ ↦ hasGradientAt_doubleWellBranch j θ

private lemma doubleWellBranch_lipschitz_finThree :
    ∀ _i : Fin 3, ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ θ₁ θ₂,
      ‖doubleWellBranchGrad j θ₁ - doubleWellBranchGrad j θ₂‖ ≤ (7 : ℝ) * ‖θ₁ - θ₂‖ :=
  fun _ j _ θ₁ θ₂ ↦ lipschitz_doubleWellBranchGrad j θ₁ θ₂

private lemma doubleWellBranch_zero_lt_one_iff (θ : EuclideanSpace ℝ (Fin 1)) :
    doubleWellBranch 0 θ < doubleWellBranch 1 θ ↔ (θ 0) ^ 2 < 1 := by
  simp only [doubleWellBranch_def, one_ne_zero, ↓reduceIte]
  have hpos : (0 : ℝ) < 1 + (θ 0) ^ 2 := by positivity
  constructor
  · intro h
    have hinv : (1 / 2 : ℝ) < (1 + (θ 0) ^ 2)⁻¹ := by linarith
    rw [lt_inv_comm₀ (by norm_num) hpos] at hinv
    linarith
  · intro h
    have hinv : (1 / 2 : ℝ) < (1 + (θ 0) ^ 2)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hpos]
      linarith
    linarith

private lemma doubleWellBranch_one_lt_zero_iff (θ : EuclideanSpace ℝ (Fin 1)) :
    doubleWellBranch 1 θ < doubleWellBranch 0 θ ↔ 1 < (θ 0) ^ 2 := by
  simp only [doubleWellBranch_def, one_ne_zero, ↓reduceIte]
  have hpos : (0 : ℝ) < 1 + (θ 0) ^ 2 := by positivity
  constructor
  · intro h
    have hinv : (1 + (θ 0) ^ 2)⁻¹ < 1 / 2 := by linarith
    rw [inv_lt_comm₀ hpos (by norm_num)] at hinv
    linarith
  · intro h
    have hinv : (1 + (θ 0) ^ 2)⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ hpos (by norm_num)]
      linarith
    linarith

/-- Active-set characterization for `doubleWellBranch` on `EuclideanSpace ℝ (Fin 1)`. -/
lemma activeSet_doubleWellBranch_of_lt {θ : EuclideanSpace ℝ (Fin 1)} (h : (θ 0) ^ 2 < 1) :
    activeSet Finset.univ Finset.univ_nonempty doubleWellBranch θ = {1} := by
  have hlt : doubleWellBranch 0 θ < doubleWellBranch 1 θ :=
    (doubleWellBranch_zero_lt_one_iff θ).mpr h
  have hmax : localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch θ =
      doubleWellBranch 1 θ := by
    rw [← doubleWellMax_def, doubleWellMax_eq_max, max_eq_right hlt.le]
  ext j
  rw [mem_activeSet_iff, hmax, Finset.mem_singleton]
  fin_cases j
  · simp [hlt.ne]
  · simp

/-- Active-set characterization for `doubleWellBranch` when `1 < (θ 0) ^ 2`. -/
lemma activeSet_doubleWellBranch_of_gt {θ : EuclideanSpace ℝ (Fin 1)} (h : 1 < (θ 0) ^ 2) :
    activeSet Finset.univ Finset.univ_nonempty doubleWellBranch θ = {0} := by
  have hlt : doubleWellBranch 1 θ < doubleWellBranch 0 θ :=
    (doubleWellBranch_one_lt_zero_iff θ).mpr h
  have hmax : localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch θ =
      doubleWellBranch 0 θ := by
    rw [← doubleWellMax_def, doubleWellMax_eq_max, max_eq_left hlt.le]
  ext j
  rw [mem_activeSet_iff, hmax, Finset.mem_singleton]
  fin_cases j
  · simp
  · simp [hlt.ne]

/-- Active-set characterization at the kinks `(θ 0) ^ 2 = 1`. -/
lemma activeSet_doubleWellBranch_of_eq {θ : EuclideanSpace ℝ (Fin 1)} (h : (θ 0) ^ 2 = 1) :
    activeSet Finset.univ Finset.univ_nonempty doubleWellBranch θ = {0, 1} := by
  have heq : doubleWellBranch 1 θ = doubleWellBranch 0 θ := by
    simp [doubleWellBranch_def, h]
    norm_num
  have hmax : localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch θ =
      doubleWellBranch 0 θ := by
    rw [← doubleWellMax_def, doubleWellMax_eq_max, heq, max_self]
  ext j
  rw [mem_activeSet_iff, hmax]
  fin_cases j <;> simp [heq]

private lemma interior_pair_eq_empty (a b : ℝ) : interior ({a, b} : Set ℝ) = ∅ := by
  rw [← Set.subset_empty_iff]
  intro u hu
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have h0 : u ∈ ({a, b} : Set ℝ) := hball (Metric.mem_ball_self hr)
  have h1 : u + r / 3 ∈ ({a, b} : Set ℝ) := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  have h2 : u + 2 * r / 3 ∈ ({a, b} : Set ℝ) := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2
  rcases h0 with h0a | h0b <;> rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> linarith

/-- Structural properties of `doubleWellGlobal`: it is `21`-weakly convex, continuous, nonconvex,
nondifferentiable at `1`, and its Clarke critical values form a subset of a 2-point set (hence have
empty interior). -/
theorem doubleWellGlobal_properties :
    Continuous doubleWellGlobal ∧
      NonsmoothOptimization.IsWeaklyConvex 21 doubleWellGlobal ∧
      ¬ ConvexOn ℝ Set.univ doubleWellGlobal ∧
      ¬ DifferentiableAt ℝ doubleWellGlobal (WithLp.toLp 2 ![1]) ∧
      (∀ θ ∈ criticalSet doubleWellGlobal,
        (θ 0) ^ 2 = 0 ∨ (θ 0) ^ 2 = Real.sqrt 2 - 1) ∧
      interior (doubleWellGlobal '' criticalSet doubleWellGlobal) = ∅ := by
  have hcont : Continuous doubleWellGlobal := by
    rw [show doubleWellGlobal = globalObjective fun _ : Fin 3 ↦ doubleWellMax from rfl]
    exact continuous_globalObjective_finset_sup' (fun _ ↦ Finset.univ)
      (fun _ ↦ Finset.univ_nonempty) doubleWellBranch_hasGradientAt_finThree
  have hwc : NonsmoothOptimization.IsWeaklyConvex 21 doubleWellGlobal := by
    have hw := isWeaklyConvex_globalObjective_finset_sup' (fun _ ↦ Finset.univ)
      (fun _ ↦ Finset.univ_nonempty) doubleWellBranch_hasGradientAt_finThree
      doubleWellBranch_lipschitz_finThree
    change NonsmoothOptimization.IsWeaklyConvex 21 (globalObjective fun _ : Fin 3 ↦
      localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch)
    simpa only [Nat.cast_ofNat, show (3 : ℝ) * 7 = 21 by norm_num] using hw
  have hval_eq : ∀ θ : EuclideanSpace ℝ (Fin 1), doubleWellGlobal θ = 3 * doubleWellMax θ :=
    fun θ ↦ by simp [doubleWellGlobal_def, globalObjective_apply]
  have hnot_conv : ¬ ConvexOn ℝ Set.univ doubleWellGlobal := by
    intro hc
    let pneg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 2]
    let ppos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    have hmid : (1 / 2 : ℝ) • pneg + (1 / 2 : ℝ) • ppos = 0 := by
      ext i; fin_cases i; simp [pneg, ppos]; norm_num
    have h0_val : doubleWellMax 0 = 1 / 2 := by
      rw [doubleWellMax_eq_max]; simp [doubleWellBranch_def]; norm_num
    have hneg_val : doubleWellMax pneg = 17 / 40 := by
      rw [doubleWellMax_eq_max]; simp [doubleWellBranch_def, pneg]; norm_num
    have hpos_val : doubleWellMax ppos = 17 / 40 := by
      rw [doubleWellMax_eq_max]; simp [doubleWellBranch_def, ppos]; norm_num
    have hineq := hc.2 (Set.mem_univ pneg) (Set.mem_univ ppos)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid, hval_eq 0, hval_eq pneg, hval_eq ppos, h0_val, hneg_val, hpos_val] at hineq
    simp only [smul_eq_mul] at hineq
    norm_num at hineq
  have hnot_diff : ¬ DifferentiableAt ℝ doubleWellGlobal (WithLp.toLp 2 ![1]) := by
    intro hdiff
    let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hslice : HasDerivAt (fun t : ℝ ↦ doubleWellGlobal (θ₀ + t • v))
        (fderiv ℝ doubleWellGlobal θ₀ v) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ θ₀ + t • v) v 0 :=
        (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add θ₀).congr_deriv (one_smul ℝ v)
      have hdiff0 : HasFDerivAt doubleWellGlobal (fderiv ℝ doubleWellGlobal θ₀)
          (θ₀ + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact hdiff.hasFDerivAt
      exact hdiff0.comp_hasDerivAt (0 : ℝ) hline
    have hright_on : Set.EqOn (fun t : ℝ ↦ doubleWellGlobal (θ₀ + t • v))
        (fun t : ℝ ↦ (3 / 2 : ℝ) * (1 + t) ^ 2) (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only
      have hcoord : (θ₀ + t • v) 0 = 1 + t := by simp [θ₀, v]
      have hgt : doubleWellBranch 1 (θ₀ + t • v) ≤ doubleWellBranch 0 (θ₀ + t • v) := by
        by_cases ht0 : t = 0
        · subst ht0; simp [doubleWellBranch_def, θ₀]; norm_num
        · have hpos_t : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          exact ((doubleWellBranch_one_lt_zero_iff (θ₀ + t • v)).mpr (by
            rw [hcoord]; nlinarith [ht.1])).le
      rw [hval_eq, doubleWellMax_eq_max, max_eq_left hgt, doubleWellBranch_def,
        ite_eq_left rfl, hcoord]
      ring
    have hleft_on : Set.EqOn (fun t : ℝ ↦ doubleWellGlobal (θ₀ + t • v))
        (fun t : ℝ ↦ 3 * ((1 / 2 : ℝ) * (1 + t) ^ 2 + (1 + (1 + t) ^ 2)⁻¹ - 1 / 2))
        (Set.Icc (-1 / 2 : ℝ) 0) := fun t ht ↦ by
      dsimp only
      have hcoord : (θ₀ + t • v) 0 = 1 + t := by simp [θ₀, v]
      have hle : doubleWellBranch 0 (θ₀ + t • v) ≤ doubleWellBranch 1 (θ₀ + t • v) := by
        by_cases ht0 : t = 0
        · subst ht0; simp [doubleWellBranch_def, θ₀]; norm_num
        · have hneg_t : t < 0 := lt_of_le_of_ne ht.2 ht0
          exact ((doubleWellBranch_zero_lt_one_iff (θ₀ + t • v)).mpr (by
            rw [hcoord]; nlinarith [ht.1])).le
      rw [hval_eq, doubleWellMax_eq_max, max_eq_right hle, doubleWellBranch_def,
        ite_eq_right one_ne_zero, hcoord]
    have hright_ev : (fun t : ℝ ↦ doubleWellGlobal (θ₀ + t • v)) =ᶠ[𝓝[≥] (0 : ℝ)]
        (fun t : ℝ ↦ (3 / 2 : ℝ) * (1 + t) ^ 2) :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)) hright_on
    have hleft_ev : (fun t : ℝ ↦ doubleWellGlobal (θ₀ + t • v)) =ᶠ[𝓝[≤] (0 : ℝ)]
        (fun t : ℝ ↦ 3 * ((1 / 2 : ℝ) * (1 + t) ^ 2 + (1 + (1 + t) ^ 2)⁻¹ - 1 / 2)) :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhdsLE (by norm_num : (-1 / 2 : ℝ) < 0)) hleft_on
    have hd_right : HasDerivWithinAt (fun t : ℝ ↦ doubleWellGlobal (θ₀ + t • v)) 3
        (Set.Ici 0) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * (1 + t) ^ 2) 3 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
        exact ((h1.pow 2).const_mul (3 / 2 : ℝ)).congr_deriv (by norm_num)
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hright_ev (hright_on ⟨le_rfl, zero_le_one⟩)
    have hd_left : HasDerivWithinAt (fun t : ℝ ↦ doubleWellGlobal (θ₀ + t • v)) (3 / 2)
        (Set.Iic 0) 0 := by
      have hb1 : HasDerivAt (fun x : ℝ ↦
          (1 / 2 : ℝ) * x ^ 2 + (1 + x ^ 2)⁻¹ - 1 / 2) (1 / 2) ((1 : ℝ) + 0) := by
        rw [add_zero]
        have h := doubleWellBranch_hasDerivAt 1 1
        simp only [one_ne_zero, ↓reduceIte] at h
        exact h.congr_deriv (by norm_num)
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
      have hcomp : HasDerivAt (fun t : ℝ ↦
          (1 / 2 : ℝ) * (1 + t) ^ 2 + (1 + (1 + t) ^ 2)⁻¹ - 1 / 2) (1 / 2) 0 :=
        (hb1.comp (0 : ℝ) h1).congr_deriv (by norm_num)
      have h3 : HasDerivAt (fun t : ℝ ↦
          3 * ((1 / 2 : ℝ) * (1 + t) ^ 2 + (1 + (1 + t) ^ 2)⁻¹ - 1 / 2)) (3 / 2) 0 :=
        (hcomp.const_mul (3 : ℝ)).congr_deriv (by norm_num)
      exact h3.hasDerivWithinAt.congr_of_eventuallyEq hleft_ev (hleft_on ⟨by norm_num, le_rfl⟩)
    have h3_eq : fderiv ℝ doubleWellGlobal θ₀ v = 3 :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hslice.hasDerivWithinAt hd_right
    have h32_eq : fderiv ℝ doubleWellGlobal θ₀ v = 3 / 2 :=
      (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hslice.hasDerivWithinAt hd_left
    linarith
  have hcrit : ∀ θ ∈ criticalSet doubleWellGlobal,
      (θ 0) ^ 2 = 0 ∨ (θ 0) ^ 2 = Real.sqrt 2 - 1 := by
    intro θ hθ
    rw [mem_criticalSet_iff] at hθ
    change 0 ∈ NonsmoothOptimization.clarkeGradSet (globalObjective fun _ : Fin 3 ↦
      localMaxObjective Finset.univ Finset.univ_nonempty doubleWellBranch) θ at hθ
    rw [clarkeGradSet_globalObjective_finset_sup' (fun _ ↦ Finset.univ)
        (fun _ ↦ Finset.univ_nonempty) doubleWellBranch_hasGradientAt_finThree
        doubleWellBranch_lipschitz_finThree θ, Fin.sum_univ_three] at hθ
    obtain ⟨w₀₁, hw₀₁, v₂, hv₂, hsum01_2⟩ := Set.mem_add.mp hθ
    obtain ⟨v₀, hv₀, v₁, hv₁, hsum01⟩ := Set.mem_add.mp hw₀₁
    let v : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![v₀, v₁, v₂]
    have hv_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        v i ∈ convexHull ℝ ((fun j ↦ doubleWellBranchGrad j θ) ''
          (activeSet Finset.univ Finset.univ_nonempty doubleWellBranch θ : Set (Fin 2))) :=
      fun i _ ↦ by fin_cases i <;> assumption
    have hv_sum : ∑ i : Fin 3, v i = 0 := by
      rw [Fin.sum_univ_three]
      dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
      change v₀ + v₁ + v₂ = 0
      rw [hsum01, hsum01_2]
    have hsum0 : ∑ i : Fin 3, v i 0 = 0 := by
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hv_sum
      simpa using h0
    rcases lt_trichotomy ((θ 0) ^ 2) 1 with hlt1 | heq1 | hgt1
    · have hv_eq : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          v i = doubleWellBranchGrad 1 θ := fun i hi ↦ by
        have hmi := hv_mem i hi
        rw [activeSet_doubleWellBranch_of_lt hlt1, Finset.coe_singleton, Set.image_singleton,
          convexHull_singleton, Set.mem_singleton_iff] at hmi
        exact hmi
      have hcoord : ∀ i : Fin 3, v i 0 = θ 0 * (1 - 2 / (1 + (θ 0) ^ 2) ^ 2) := fun i ↦ by
        rw [hv_eq i (Finset.mem_univ i)]
        rfl
      simp only [Fin.sum_univ_three, hcoord] at hsum0
      have hprod : θ 0 * (1 - 2 / (1 + (θ 0) ^ 2) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with h0 | hfac
      · left; simp [h0]
      · right
        have hpos : (0 : ℝ) < 1 + (θ 0) ^ 2 := by positivity
        have hsq2 : (1 + (θ 0) ^ 2) ^ 2 = 2 := by
          have hdiv : 2 / (1 + (θ 0) ^ 2) ^ 2 = 1 := by linarith
          field_simp [hpos.ne'] at hdiv
          linarith
        have hsqrt : 1 + (θ 0) ^ 2 = Real.sqrt 2 := by
          rw [← Real.sqrt_sq hpos.le, hsq2]
        linarith
    · exfalso
      have hmem_range : ∀ i : Fin 3, (θ 0 = 1 → 1 / 2 ≤ v i 0) ∧
          (θ 0 = -1 → v i 0 ≤ -1 / 2) := fun i ↦ by
        have hmi := hv_mem i (Finset.mem_univ i)
        rw [activeSet_doubleWellBranch_of_eq heq1] at hmi
        have hbox : convexHull ℝ ((fun j ↦ doubleWellBranchGrad j θ) ''
              ({0, 1} : Finset (Fin 2))) ⊆
            {w : EuclideanSpace ℝ (Fin 1) |
              (θ 0 = 1 → 1 / 2 ≤ w 0) ∧ (θ 0 = -1 → w 0 ≤ -1 / 2)} := by
          refine convexHull_min ?_ ?_
          · rintro _ ⟨j, hj, rfl⟩
            fin_cases j
            · exact ⟨fun h1 ↦ by simp [doubleWellBranchGrad, h1]; norm_num,
                fun hm1 ↦ by simp [doubleWellBranchGrad, hm1]; norm_num⟩
            · exact ⟨fun h1 ↦ by simp [doubleWellBranchGrad, h1]; norm_num,
                fun hm1 ↦ by simp [doubleWellBranchGrad, hm1]; norm_num⟩
          · intro a ha b hb u w hu hw huw
            refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
            · have ha1 := ha.1 h1; have hb1 := hb.1 h1
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              nlinarith
            · have ha2 := ha.2 hm1; have hb2 := hb.2 hm1
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              nlinarith
        exact hbox hmi
      have hsq1 : θ 0 = 1 ∨ θ 0 = -1 := sq_eq_one_iff.mp heq1
      simp only [Fin.sum_univ_three] at hsum0
      rcases hsq1 with h1 | hm1
      · linarith [(hmem_range 0).1 h1, (hmem_range 1).1 h1, (hmem_range 2).1 h1]
      · linarith [(hmem_range 0).2 hm1, (hmem_range 1).2 hm1, (hmem_range 2).2 hm1]
    · exfalso
      have hv_eq : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          v i = doubleWellBranchGrad 0 θ := fun i hi ↦ by
        have hmi := hv_mem i hi
        rw [activeSet_doubleWellBranch_of_gt hgt1, Finset.coe_singleton, Set.image_singleton,
          convexHull_singleton, Set.mem_singleton_iff] at hmi
        exact hmi
      have hcoord : ∀ i : Fin 3, v i 0 = θ 0 := fun i ↦ by
        rw [hv_eq i (Finset.mem_univ i)]; rfl
      simp only [Fin.sum_univ_three, hcoord] at hsum0
      have hθ0 : θ 0 = 0 := by linarith
      rw [hθ0] at hgt1
      norm_num at hgt1
  have hSard : interior (doubleWellGlobal '' criticalSet doubleWellGlobal) = ∅ := by
    let c₀ : ℝ := 3 / 2
    let c₁ : ℝ := 3 * ((1 / 2 : ℝ) * (Real.sqrt 2 - 1) + (Real.sqrt 2)⁻¹ - 1 / 2)
    have himg_sub : doubleWellGlobal '' criticalSet doubleWellGlobal ⊆ {c₀, c₁} := by
      rintro _ ⟨θ, hθ, rfl⟩
      rw [hval_eq, doubleWellMax_eq_max]
      rcases hcrit θ hθ with h0 | h2
      · left
        have hθ0 : θ 0 = 0 := sq_eq_zero_iff.mp h0
        simp [doubleWellBranch_def, hθ0, c₀]
        norm_num
      · right
        have hlt1 : (θ 0) ^ 2 < 1 := by
          rw [h2]
          have hsq2 : Real.sqrt 2 < 2 := by
            rw [Real.sqrt_lt' (by norm_num)]
            norm_num
          linarith
        have hmax : max (doubleWellBranch 0 θ) (doubleWellBranch 1 θ) = doubleWellBranch 1 θ :=
          max_eq_right ((doubleWellBranch_zero_lt_one_iff θ).mpr hlt1).le
        rw [hmax, doubleWellBranch_def, ite_eq_right one_ne_zero, h2]
        simp [c₁]
    rw [← Set.subset_empty_iff, ← interior_pair_eq_empty c₀ c₁]
    exact interior_mono himg_sub
  exact ⟨hcont, hwc, hnot_conv, hnot_diff, hcrit, hSard⟩

end DoubleWellExample

end Papers.arxiv_1911_00844
