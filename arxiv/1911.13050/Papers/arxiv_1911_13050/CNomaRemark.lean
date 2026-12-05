module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ren, Cunhua Pan, Yansha Deng, Maged
   Elkashlan, Arumugam Nallanathan, "Joint Power and Blocklength Optimization for URLLC in a
   Factory Automation Scenario", arXiv:1911.13050 (v1), https://arxiv.org/abs/1911.13050.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_13050.Basic
public import Papers.arxiv_1911_13050.Noma
public import Papers.arxiv_1911_13050.Relay
public import Papers.arxiv_1911_13050.CNoma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Compact

/-!
# C-NOMA vs. Relay-Assisted Feasible Region Comparison (Section III.D Remark)

This module formalizes the concluding Remark of Section III.D (lines 723--730)
of Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan, and Arumugam Nallanathan, *Joint Power
and Blocklength Optimization for URLLC in a Factory Automation Scenario* (`arXiv:1911.13050v1`),
under standard Lean axioms:

1. **Gaussian-tail composition inequality**: `gaussianQ_sum_div_sqrt_two_le`, establishing
   $Q((x+y)/\sqrt{2}) \le Q(x)(1 - Q(y)) + Q(y)^2$ for $x \ge 0$ and $x + y \ge 0$.
2. **Phase-1 robot error comparison**: `cnoma_implies_relay_phase1_err_lt` and
   `cnoma_implies_relay_phase1_err_le`, showing that setting $p_s = p_1 + p_2$ for any
   power allocation with $0 < p_1 \le p_2$ and $\bar\varepsilon_1^{\mathrm{C\text{-}NOMA}} \le 1/2$
   strictly reduces the Phase-1 decoding error probability at the robot.
3. **Feasible-region inclusion and strictness**: `cnomaFeasible_implies_relayFeasible` (every
   C-NOMA feasible allocation with $\varepsilon_1^{\max} \le 1/2$ maps to a relay-assisted
   feasible allocation via $p_s = p_1 + p_2$) and `relayFeasible_strictly_larger_than_cnoma`
   (exhibiting non-degenerate URLLC channel parameters where the relay feasible set is nonempty
   while the C-NOMA feasible set is empty).

## Main declarations

- `gaussianQ_sum_div_sqrt_two_le`
- `cnoma_implies_relay_phase1_err_lt`, `cnoma_implies_relay_phase1_err_le`
- `cnomaFeasible_implies_relayFeasible`, `relayFeasible_strictly_larger_than_cnoma`

## Source correspondence

From `arXiv:1911.13050v1`:
- Section III.D Remark (lines 723--730): `gaussianQ_sum_div_sqrt_two_le`,
  `cnoma_implies_relay_phase1_err_lt`, `cnoma_implies_relay_phase1_err_le`,
  `cnomaFeasible_implies_relayFeasible`, `relayFeasible_strictly_larger_than_cnoma`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_13050

open Filter Set PaperLib
open scoped Topology

/-! ### Gaussian-Tail Inequality and Critical-Point Analysis -/

/-- Boundary case $x = 0$ of the Gaussian-tail inequality: for all $y \ge 0$,
$Q(y / \sqrt{2}) \le \frac{1}{2}(1 - Q(y)) + Q(y)^2$. -/
private theorem gaussianQ_div_sqrt_two_le_at_zero {y : ℝ} (hy : 0 ≤ y) :
    ProbabilityTheory.gaussianQ (y / Real.sqrt 2) ≤
      (1 / 2) * (1 - ProbabilityTheory.gaussianQ y) + ProbabilityTheory.gaussianQ y ^ 2 := by
  let g : ℝ → ℝ := fun t ↦
    (1 / 2) * (1 - ProbabilityTheory.gaussianQ t) + ProbabilityTheory.gaussianQ t ^ 2 -
      ProbabilityTheory.gaussianQ (t / Real.sqrt 2)
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [zero_div, ProbabilityTheory.gaussianQ_zero]
    norm_num
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g
        ((1 / 2 - 2 * ProbabilityTheory.gaussianQ t) * ProbabilityTheory.gaussianPDFReal 0 1 t +
          (1 / Real.sqrt 2) * ProbabilityTheory.gaussianPDFReal 0 1 (t / Real.sqrt 2)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ (1 / 2) * (1 - ProbabilityTheory.gaussianQ u))
        ((1 / 2) * (-(-ProbabilityTheory.gaussianPDFReal 0 1 t))) t :=
      ((ProbabilityTheory.hasDerivAt_gaussianQ t).const_sub 1).const_mul (1 / 2)
    have h2 : HasDerivAt (fun u : ℝ ↦ ProbabilityTheory.gaussianQ u ^ 2)
        (2 * ProbabilityTheory.gaussianQ t ^ 1 * (-ProbabilityTheory.gaussianPDFReal 0 1 t)) t :=
      (ProbabilityTheory.hasDerivAt_gaussianQ t).pow 2
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / Real.sqrt 2) (1 / Real.sqrt 2) t := by
      simpa using (hasDerivAt_id' t).div_const (Real.sqrt 2)
    have h3 : HasDerivAt (fun u : ℝ ↦ ProbabilityTheory.gaussianQ (u / Real.sqrt 2))
        (-ProbabilityTheory.gaussianPDFReal 0 1 (t / Real.sqrt 2) * (1 / Real.sqrt 2)) t :=
      (ProbabilityTheory.hasDerivAt_gaussianQ (t / Real.sqrt 2)).comp t hdiv
    refine ((h1.add h2).sub h3).congr_deriv ?_
    ring
  have hg_cont : Continuous g :=
    Differentiable.continuous fun t ↦ (hg_deriv t).differentiableAt
  have hg_mono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hg_deriv t).deriv]
    have hQt_lt : ProbabilityTheory.gaussianQ t < 1 / 2 := by
      rw [← ProbabilityTheory.gaussianQ_zero]
      exact ProbabilityTheory.strictAnti_gaussianQ ht
    have hφ_le :
        ProbabilityTheory.gaussianPDFReal 0 1 t ≤
          ProbabilityTheory.gaussianPDFReal 0 1 (t / Real.sqrt 2) := by
      simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      have hsq : (t / Real.sqrt 2) ^ 2 = t ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two]
      rw [hsq]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [sq_nonneg t]
    have hφ_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 (t / Real.sqrt 2) :=
      ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hs2_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hinv_gt : (1 / 2 : ℝ) < 1 / Real.sqrt 2 :=
      one_div_lt_one_div_of_lt hs2_pos hs2_lt2
    have h1 : -(1 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 t <
        (1 / 2 - 2 * ProbabilityTheory.gaussianQ t) * ProbabilityTheory.gaussianPDFReal 0 1 t :=
      mul_lt_mul_of_pos_right (by linarith)
        (ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero)
    have h2 : (1 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 t ≤
        (1 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 (t / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hφ_le (by norm_num)
    have h3 : (1 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 (t / Real.sqrt 2) <
        (1 / Real.sqrt 2) * ProbabilityTheory.gaussianPDFReal 0 1 (t / Real.sqrt 2) :=
      mul_lt_mul_of_pos_right hinv_gt hφ_pos
    linarith
  have hge : g 0 ≤ g y := hg_mono.monotoneOn le_rfl hy hy
  rw [hg0] at hge
  dsimp [g] at hge
  linarith

/-- Numerical bound on standard normal density $\phi(t)$. -/
private theorem gaussianPDFReal_bounds (t : ℝ) :
    (100 / 251 : ℝ) * Real.exp (-t ^ 2 / 2) ≤ ProbabilityTheory.gaussianPDFReal 0 1 t ∧
      ProbabilityTheory.gaussianPDFReal 0 1 t ≤ (2 / 5 : ℝ) * Real.exp (-t ^ 2 / 2) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  simp only [sub_zero, NNReal.coe_one, mul_one]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 251 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d2]
  have hsqrt_gt : 5 / 2 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d2]
  have hinv_gt : (100 / 251 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [inv_eq_one_div]
    exact (div_lt_div_iff₀ (by norm_num) hsqrt_pos).mpr (by linarith)
  have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 2 / 5 := by
    rw [inv_eq_one_div]
    exact (div_lt_div_iff₀ hsqrt_pos (by norm_num)).mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-t ^ 2 / 2) := Real.exp_pos _
  exact ⟨mul_le_mul_of_nonneg_right hinv_gt.le hexp_pos.le,
    mul_le_mul_of_nonneg_right hinv_lt.le hexp_pos.le⟩

/-- Rational upper bound $\exp(-u) \le (1 + u / 4)^{-4}$ for $u \ge 0$. -/
private theorem exp_neg_le_inv_pow_four {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 / (1 + u / 4) ^ 4 := by
  have h1 : 1 + u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
  have hu4 : 0 < 1 + u / 4 := by linarith
  have hpow : (1 + u / 4) ^ 4 ≤ Real.exp u := by
    calc (1 + u / 4) ^ 4 ≤ Real.exp (u / 4) ^ 4 :=
          pow_le_pow_left₀ hu4.le h1 4
      _ = Real.exp (4 * (u / 4)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp u := by congr 1; ring
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos hu4 4) hpow

/-- Rational lower bound $(1 - u / 8)^8 \le \exp(-u)$ for $u \le 8$. -/
private theorem one_sub_pow_eight_le_exp_neg {u : ℝ} (hu8 : u ≤ 8) :
    (1 - u / 8) ^ 8 ≤ Real.exp (-u) := by
  have h1 : 1 - u / 8 ≤ Real.exp (-u / 8) := by
    linarith [Real.add_one_le_exp (-u / 8)]
  have hnonneg : 0 ≤ 1 - u / 8 := by linarith
  calc (1 - u / 8) ^ 8 ≤ Real.exp (-u / 8) ^ 8 :=
        pow_le_pow_left₀ hnonneg h1 8
    _ = Real.exp (8 * (-u / 8)) := by rw [← Real.exp_nat_mul]; norm_num
    _ = Real.exp (-u) := by congr 1; ring

/-- Elementary quartic polynomial lower bound $(1 + v / 4)^4 \ge 1 + v + \frac{3}{8} v^2$
for $v \ge 0$. -/
private theorem poly_quartic_bound {v : ℝ} (hv : 0 ≤ v) :
    1 + v + (3 / 8 : ℝ) * v ^ 2 ≤ (1 + v / 4) ^ 4 := by
  have hpos : 0 ≤ (1 / 16 : ℝ) * v ^ 3 + (1 / 256 : ℝ) * v ^ 4 := by positivity
  have hid : (1 + v / 4) ^ 4 =
      1 + v + (3 / 8 : ℝ) * v ^ 2 + ((1 / 16 : ℝ) * v ^ 3 + (1 / 256 : ℝ) * v ^ 4) := by ring
  linarith

/-- Elementary polynomial comparison $(25/6) y \le (1 + (47/25) y^2 / 4)^4$ for $y \ge 1$. -/
private theorem poly_y_bound {y : ℝ} (hy : 1 ≤ y) :
    (25 / 6 : ℝ) * y ≤ (1 + ((47 / 25 : ℝ) * y ^ 2) / 4) ^ 4 := by
  have hy2_lb : 2 * y - 1 ≤ y ^ 2 := by
    have hpos : 0 ≤ (y - 1) ^ 2 := sq_nonneg _
    linarith [show y ^ 2 - (2 * y - 1) = (y - 1) ^ 2 by ring]
  have hy4_lb : 4 * y - 3 ≤ y ^ 4 := by
    have hpos : 0 ≤ (y - 1) ^ 2 * (y ^ 2 + 2 * y + 3) := by positivity
    linarith [show y ^ 4 - (4 * y - 3) = (y - 1) ^ 2 * (y ^ 2 + 2 * y + 3) by ring]
  have h4 := poly_quartic_bound (by positivity : 0 ≤ (47 / 25 : ℝ) * y ^ 2)
  have hsq_eq : ((47 / 25 : ℝ) * y ^ 2) ^ 2 = (2209 / 625 : ℝ) * y ^ 4 := by ring
  linarith

/-- Exponential decay bound $\exp(-(47/25) y^2) \le 6 / (25 y)$ for $y \ge 1$. -/
private theorem exp_neg_y_sq_bound {y : ℝ} (hy : 1 ≤ y) :
    Real.exp (-(47 / 25 : ℝ) * y ^ 2) ≤ 6 / (25 * y) := by
  have h1 : Real.exp (-(47 / 25 : ℝ) * y ^ 2) ≤
      1 / (1 + ((47 / 25 : ℝ) * y ^ 2) / 4) ^ 4 := by
    have hinv := exp_neg_le_inv_pow_four (by positivity : 0 ≤ (47 / 25 : ℝ) * y ^ 2)
    rwa [show -((47 / 25 : ℝ) * y ^ 2) = -(47 / 25 : ℝ) * y ^ 2 by ring] at hinv
  have hpoly : (25 / 6 : ℝ) * y ≤ (1 + ((47 / 25 : ℝ) * y ^ 2) / 4) ^ 4 := poly_y_bound hy
  have hden1 : 0 < (1 + ((47 / 25 : ℝ) * y ^ 2) / 4) ^ 4 := by positivity
  have hden2 : 0 < 25 * y := by linarith
  have h2 : 1 / (1 + ((47 / 25 : ℝ) * y ^ 2) / 4) ^ 4 ≤ 6 / (25 * y) := by
    rw [div_le_div_iff₀ hden1 hden2]
    linarith
  linarith

/-- Fourth-order Taylor upper bound $\exp(-u) \le (1 + u + u^2/2 + u^3/6 + u^4/24)^{-1}$
for $u \ge 0$. -/
private theorem exp_neg_le_inv_taylor4 {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 / (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) := by
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    let f : ℝ → ℝ := fun s ↦ Real.exp s - (1 + s + s ^ 2 / 2)
    have hd : ∀ s : ℝ, HasDerivAt f (Real.exp s - (1 + s)) s := fun s ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2) (0 + 1 + 2 * s ^ (2 - 1) / 2) s :=
        ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).add ((hasDerivAt_pow 2 s).div_const 2)
      exact ((Real.hasDerivAt_exp s).sub hp).congr_deriv (by ring)
    have hm : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Differentiable.continuous fun s ↦ (hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hd s).deriv]; linarith [Real.add_one_le_exp s]
    have hge := hm le_rfl ht ht
    dsimp [f] at hge; simp at hge; linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
    intro t ht
    let f : ℝ → ℝ := fun s ↦ Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6)
    have hd : ∀ s : ℝ, HasDerivAt f (Real.exp s - (1 + s + s ^ 2 / 2)) s := fun s ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2 + x ^ 3 / 6)
          ((0 + 1 + 2 * s ^ (2 - 1) / 2) + 3 * s ^ (3 - 1) / 6) s :=
        (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 3 s).div_const 6)
      exact ((Real.hasDerivAt_exp s).sub hp).congr_deriv (by ring)
    have hm : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Differentiable.continuous fun s ↦ (hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [interior_Ici, mem_Ioi] at hs
          rw [(hd s).deriv]; linarith [h2 s hs.le]
    have hge := hm le_rfl ht ht
    dsimp [f] at hge; simp at hge; linarith
  have h4 : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
    let f : ℝ → ℝ := fun s ↦ Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24)
    have hd : ∀ s : ℝ, HasDerivAt f (Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6)) s := fun s ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)
          (((0 + 1 + 2 * s ^ (2 - 1) / 2) + 3 * s ^ (3 - 1) / 6) + 4 * s ^ (4 - 1) / 24) s :=
        ((((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 4 s).div_const 24)
      exact ((Real.hasDerivAt_exp s).sub hp).congr_deriv (by ring)
    have hm : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Differentiable.continuous fun s ↦ (hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [interior_Ici, mem_Ioi] at hs
          rw [(hd s).deriv]; linarith [h3 s hs.le]
    have hge := hm le_rfl hu hu
    dsimp [f] at hge; simp at hge; linarith
  have hpos : 0 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by positivity
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ (Real.exp_pos u) hpos).mpr h4

/-- Linear lower bound $Q(b) \ge \frac{1}{2} - \frac{2}{5} b$ for $b \ge 0$. -/
private theorem gaussianQ_lower_linear {b : ℝ} (hb : 0 ≤ b) :
    1 / 2 - (2 / 5 : ℝ) * b ≤ ProbabilityTheory.gaussianQ b := by
  let h : ℝ → ℝ := fun t ↦ ProbabilityTheory.gaussianQ t + (2 / 5 : ℝ) * t
  have hderiv : ∀ t : ℝ, HasDerivAt h (-ProbabilityTheory.gaussianPDFReal 0 1 t + 2 / 5) t := by
    intro t
    exact (ProbabilityTheory.hasDerivAt_gaussianQ t).add
      (((hasDerivAt_id' t).const_mul (2 / 5 : ℝ)).congr_deriv (by ring))
  have hcont : Continuous h := Differentiable.continuous fun t ↦ (hderiv t).differentiableAt
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hderiv t).deriv]
    have hφ := (gaussianPDFReal_bounds t).2
    have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hge := hmono le_rfl hb hb
  dsimp [h] at hge
  rw [ProbabilityTheory.gaussianQ_zero] at hge
  linarith

/-- Rational Birnbaum lower bound on $Q(b)$ for $0 \le b \le 4$. -/
private theorem gaussianQ_lower_birnbaum {b c : ℝ} (hb : 0 ≤ b) (hb4 : b ≤ 4)
    (hnum : c * (Real.sqrt (b ^ 2 + 4) + b) ≤
      (200 / 251 : ℝ) * (1 - (b ^ 2 / 2) / 8) ^ 8) :
    c ≤ ProbabilityTheory.gaussianQ b := by
  have hbirn := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ b
  have hφ := (gaussianPDFReal_bounds b).1
  have hexp := one_sub_pow_eight_le_exp_neg (by nlinarith : b ^ 2 / 2 ≤ 8)
  have hneg_eq : -b ^ 2 / 2 = -(b ^ 2 / 2) := by ring
  rw [hneg_eq] at hφ
  have hden : 0 < Real.sqrt (b ^ 2 + 4) + b := by positivity
  have h2φ : (200 / 251 : ℝ) * (1 - (b ^ 2 / 2) / 8) ^ 8 ≤
      2 * ProbabilityTheory.gaussianPDFReal 0 1 b := by linarith
  have hquot : c ≤ 2 * ProbabilityTheory.gaussianPDFReal 0 1 b / (Real.sqrt (b ^ 2 + 4) + b) := by
    rw [le_div_iff₀ hden]
    linarith
  linarith

/-- Rational Mitrinović upper bound on $Q(z_0)$ for $z_0 \ge 0$. -/
private theorem gaussianQ_upper_mitrinovic {z₀ d : ℝ} (hz₀ : 0 ≤ z₀)
    (hnum : (4 / 5 : ℝ) *
        (1 / (1 + z₀ ^ 2 / 2 + (z₀ ^ 2 / 2) ^ 2 / 2 +
          (z₀ ^ 2 / 2) ^ 3 / 6 + (z₀ ^ 2 / 2) ^ 4 / 24)) ≤
      d * (z₀ + Real.sqrt (z₀ ^ 2 + 8 / Real.pi))) :
    ProbabilityTheory.gaussianQ z₀ ≤ d := by
  have hmit := ProbabilityTheory.gaussianQ_le_mitrinovic hz₀
  have hφ := (gaussianPDFReal_bounds z₀).2
  have hexp := exp_neg_le_inv_taylor4 (by positivity : 0 ≤ z₀ ^ 2 / 2)
  have hneg_eq : -z₀ ^ 2 / 2 = -(z₀ ^ 2 / 2) := by ring
  rw [hneg_eq] at hφ
  have hden : 0 < z₀ + Real.sqrt (z₀ ^ 2 + 8 / Real.pi) := by positivity
  have h2φ : 2 * ProbabilityTheory.gaussianPDFReal 0 1 z₀ ≤
      (4 / 5 : ℝ) *
        (1 / (1 + z₀ ^ 2 / 2 + (z₀ ^ 2 / 2) ^ 2 / 2 +
          (z₀ ^ 2 / 2) ^ 3 / 6 + (z₀ ^ 2 / 2) ^ 4 / 24)) := by linarith
  have hquot : 2 * ProbabilityTheory.gaussianPDFReal 0 1 z₀ /
      (z₀ + Real.sqrt (z₀ ^ 2 + 8 / Real.pi)) ≤ d := by
    rw [div_le_iff₀ hden]
    linarith
  exact hmit.trans hquot

/-- Rational interval verification step for `gaussianQ_crit_point_bound` on `[1/2, 83/100]`. -/
private theorem gaussianQ_compact_step {x₀ y z z₀ sz qz qy ymax dmax x₀max sx qx : ℝ}
    (hx₀ : y < x₀) (hy0 : 0 ≤ y) (hy1 : y ≤ ymax) (hy_sum : ymax + dmax ≤ x₀max) (hz : z₀ ≤ z)
    (hdiff : (x₀ - y) ^ 2 ≤ 2 * y ^ 2 + 4 * (Real.sqrt 2 * (1 - ProbabilityTheory.gaussianQ y) - 1))
    (hs2_lt : Real.sqrt 2 < 142 / 100)
    (hs2_inv : (70 / 100 : ℝ) ≤ 1 - ProbabilityTheory.gaussianQ y)
    (hpi_ub : (253 / 100 : ℝ) ≤ 8 / Real.pi)
    (hQy : qy ≤ ProbabilityTheory.gaussianQ y) (hqy_nn : 0 ≤ qy)
    (hz₀ : 0 ≤ z₀) (hqz_nn : 0 ≤ qz) (hsz : sz ^ 2 ≤ z₀ ^ 2 + 253 / 100)
    (hrat_z : (4 / 5 : ℝ) *
      (1 / (1 + z₀ ^ 2 / 2 + (z₀ ^ 2 / 2) ^ 2 / 2 +
        (z₀ ^ 2 / 2) ^ 3 / 6 + (z₀ ^ 2 / 2) ^ 4 / 24)) ≤ qz * (z₀ + sz))
    (hd_pos : 0 ≤ dmax)
    (hd_sq : 2 * ymax ^ 2 + 4 * ((142 / 100 : ℝ) * (1 - qy) - 1) < dmax ^ 2)
    (hx₀_pos : 0 ≤ x₀max) (hx₀_le4 : x₀max ≤ 4)
    (hsx : Real.sqrt (x₀max ^ 2 + 4) < sx) (hqx_nn : 0 ≤ qx)
    (hrat_x : qx * (sx + x₀max) ≤
      (200 / 251 : ℝ) * (1 - (x₀max ^ 2 / 2) / 8) ^ 8)
    (hq_ineq : qz ≤ qx * (70 / 100) + qy ^ 2) :
    ProbabilityTheory.gaussianQ z ≤
      ProbabilityTheory.gaussianQ x₀ * (1 - ProbabilityTheory.gaussianQ y) +
        ProbabilityTheory.gaussianQ y ^ 2 := by
  have hQz : ProbabilityTheory.gaussianQ z ≤ qz := by
    refine (ProbabilityTheory.antitone_gaussianQ hz).trans (gaussianQ_upper_mitrinovic hz₀ ?_)
    have hs : sz ≤ Real.sqrt (z₀ ^ 2 + 8 / Real.pi) := Real.le_sqrt_of_sq_le (by linarith)
    exact hrat_z.trans (mul_le_mul_of_nonneg_left (add_le_add_right hs z₀) hqz_nn)
  have hx₀_ub : x₀ ≤ x₀max := by
    have hq_nonneg : 0 ≤ 1 - ProbabilityTheory.gaussianQ y := by linarith
    have hy_sq : y ^ 2 ≤ ymax ^ 2 := sq_le_sq' (by linarith) hy1
    have hs2_mul :
        Real.sqrt 2 * (1 - ProbabilityTheory.gaussianQ y) ≤ (142 / 100 : ℝ) * (1 - qy) :=
      mul_le_mul hs2_lt.le (by linarith) hq_nonneg (by positivity)
    have hdiff_lt : (x₀ - y) ^ 2 < dmax ^ 2 := by linarith
    have hsub_lt : x₀ - y < dmax := by nlinarith
    linarith
  have hQx₀ : qx ≤ ProbabilityTheory.gaussianQ x₀ := by
    refine (gaussianQ_lower_birnbaum hx₀_pos hx₀_le4 ?_).trans
      (ProbabilityTheory.antitone_gaussianQ hx₀_ub)
    exact (mul_le_mul_of_nonneg_left (add_le_add_left hsx.le x₀max) hqx_nn).trans hrat_x
  have hQx₀_nn : 0 ≤ ProbabilityTheory.gaussianQ x₀ := ProbabilityTheory.gaussianQ_nonneg x₀
  have hm1 : qx * (70 / 100 : ℝ) ≤
      ProbabilityTheory.gaussianQ x₀ * (1 - ProbabilityTheory.gaussianQ y) :=
    mul_le_mul hQx₀ hs2_inv (by norm_num) hQx₀_nn
  have hm2 : qy ^ 2 ≤ ProbabilityTheory.gaussianQ y ^ 2 :=
    pow_le_pow_left₀ hqy_nn hQy 2
  linarith

/-- Rational interval verification step when `Q(z) ≤ Q(y)^2` holds directly on `[83/100, 1]`. -/
private theorem gaussianQ_compact_sq_step {x₀ y z z₀ sz qz qy : ℝ}
    (hz : z₀ ≤ z)
    (hs2_inv : (70 / 100 : ℝ) ≤ 1 - ProbabilityTheory.gaussianQ y)
    (hpi_ub : (253 / 100 : ℝ) ≤ 8 / Real.pi)
    (hQy : qy ≤ ProbabilityTheory.gaussianQ y) (hqy_nn : 0 ≤ qy)
    (hz₀ : 0 ≤ z₀) (hqz_nn : 0 ≤ qz) (hsz : sz ^ 2 ≤ z₀ ^ 2 + 253 / 100)
    (hrat_z : (4 / 5 : ℝ) *
      (1 / (1 + z₀ ^ 2 / 2 + (z₀ ^ 2 / 2) ^ 2 / 2 +
        (z₀ ^ 2 / 2) ^ 3 / 6 + (z₀ ^ 2 / 2) ^ 4 / 24)) ≤ qz * (z₀ + sz))
    (hq_ineq : qz ≤ qy ^ 2) :
    ProbabilityTheory.gaussianQ z ≤
      ProbabilityTheory.gaussianQ x₀ * (1 - ProbabilityTheory.gaussianQ y) +
        ProbabilityTheory.gaussianQ y ^ 2 := by
  have hQz : ProbabilityTheory.gaussianQ z ≤ qz := by
    refine (ProbabilityTheory.antitone_gaussianQ hz).trans (gaussianQ_upper_mitrinovic hz₀ ?_)
    have hs : sz ≤ Real.sqrt (z₀ ^ 2 + 8 / Real.pi) := Real.le_sqrt_of_sq_le (by linarith)
    exact hrat_z.trans (mul_le_mul_of_nonneg_left (add_le_add_right hs z₀) hqz_nn)
  have hnonneg1 : 0 ≤ ProbabilityTheory.gaussianQ x₀ * (1 - ProbabilityTheory.gaussianQ y) :=
    mul_nonneg (ProbabilityTheory.gaussianQ_nonneg x₀) (by linarith)
  have hm2 : qy ^ 2 ≤ ProbabilityTheory.gaussianQ y ^ 2 :=
    pow_le_pow_left₀ hqy_nn hQy 2
  linarith

/-- Compact-interval case split on `y ∈ [1/2, 1]` for `gaussianQ_crit_point_bound`. -/
private theorem gaussianQ_crit_compact_branch {x₀ y : ℝ} (hy : 0 ≤ y) (hx₀ : y < x₀)
    (hy_lo : 1 / 2 ≤ y) (hy_hi : y ≤ 1)
    (hz_gt : (241 / 100 : ℝ) * y ≤ (x₀ + y) / Real.sqrt 2)
    (hdiff : (x₀ - y) ^ 2 ≤ 2 * y ^ 2 + 4 * (Real.sqrt 2 * (1 - ProbabilityTheory.gaussianQ y) - 1))
    (hs2_lt : Real.sqrt 2 < 142 / 100)
    (hs2_inv : (70 / 100 : ℝ) ≤ 1 - ProbabilityTheory.gaussianQ y)
    (hpi_ub : (253 / 100 : ℝ) ≤ 8 / Real.pi) :
    ProbabilityTheory.gaussianQ ((x₀ + y) / Real.sqrt 2) ≤
      ProbabilityTheory.gaussianQ x₀ * (1 - ProbabilityTheory.gaussianQ y) +
        ProbabilityTheory.gaussianQ y ^ 2 := by
  set z : ℝ := (x₀ + y) / Real.sqrt 2
  rcases le_total y (56 / 100) with hy1 | hy1
  · have hQy : (69 / 250 : ℝ) ≤ ProbabilityTheory.gaussianQ y :=
      (le_trans (by norm_num) (gaussianQ_lower_linear (by norm_num : (0 : ℝ) ≤ 56 / 100))).trans
        (ProbabilityTheory.antitone_gaussianQ hy1)
    have hz_lo : (241 / 200 : ℝ) ≤ z :=
      (by norm_num : (241 / 200 : ℝ) ≤ (241 / 100) * (1 / 2)).trans
        ((mul_le_mul_of_nonneg_left hy_lo (by norm_num)).trans hz_gt)
    exact gaussianQ_compact_step (sz := 199 / 100) (qz := 122 / 1000) (dmax := 86 / 100)
      (x₀max := 71 / 50) (sx := 246 / 100) (qx := 69 / 1000) hx₀ hy hy1 (by norm_num) hz_lo
      hdiff hs2_lt hs2_inv hpi_ub hQy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y (61 / 100) with hy2 | hy2
  · have hQy : (64 / 250 : ℝ) ≤ ProbabilityTheory.gaussianQ y :=
      (le_trans (by norm_num) (gaussianQ_lower_linear (by norm_num : (0 : ℝ) ≤ 61 / 100))).trans
        (ProbabilityTheory.antitone_gaussianQ hy2)
    have hz_lo : (1687 / 1250 : ℝ) ≤ z :=
      (by norm_num : (1687 / 1250 : ℝ) ≤ (241 / 100) * (56 / 100)).trans
        ((mul_le_mul_of_nonneg_left hy1 (by norm_num)).trans hz_gt)
    exact gaussianQ_compact_step (sz := 208 / 100) (qz := 95 / 1000) (dmax := 99 / 100)
      (x₀max := 8 / 5) (sx := 257 / 100) (qx := 47 / 1000) hx₀ hy hy2 (by norm_num) hz_lo
      hdiff hs2_lt hs2_inv hpi_ub hQy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y (65 / 100) with hy3a | hy3a
  · have hQy : (6 / 25 : ℝ) ≤ ProbabilityTheory.gaussianQ y :=
      (le_trans (by norm_num) (gaussianQ_lower_linear (by norm_num : (0 : ℝ) ≤ 65 / 100))).trans
        (ProbabilityTheory.antitone_gaussianQ hy3a)
    have hz_lo : (14701 / 10000 : ℝ) ≤ z :=
      (by norm_num : (14701 / 10000 : ℝ) ≤ (241 / 100) * (61 / 100)).trans
        ((mul_le_mul_of_nonneg_left hy2 (by norm_num)).trans hz_gt)
    exact gaussianQ_compact_step (sz := 216 / 100) (qz := 76 / 1000) (dmax := 108 / 100)
      (x₀max := 174 / 100) (sx := 266 / 100) (qx := 33 / 1000) hx₀ hy hy3a (by norm_num) hz_lo
      hdiff hs2_lt hs2_inv hpi_ub hQy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y (70 / 100) with hy3b | hy3b
  · have hQy : (11 / 50 : ℝ) ≤ ProbabilityTheory.gaussianQ y :=
      (le_trans (by norm_num) (gaussianQ_lower_linear (by norm_num : (0 : ℝ) ≤ 70 / 100))).trans
        (ProbabilityTheory.antitone_gaussianQ hy3b)
    have hz_lo : (3133 / 2000 : ℝ) ≤ z :=
      (by norm_num : (3133 / 2000 : ℝ) ≤ (241 / 100) * (65 / 100)).trans
        ((mul_le_mul_of_nonneg_left hy3a (by norm_num)).trans hz_gt)
    exact gaussianQ_compact_step (sz := 223 / 100) (qz := 63 / 1000) (dmax := 120 / 100)
      (x₀max := 190 / 100) (sx := 276 / 100) (qx := 22 / 1000) hx₀ hy hy3b (by norm_num) hz_lo
      hdiff hs2_lt hs2_inv hpi_ub hQy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y (75 / 100) with hy4 | hy4
  · have hQy : (1 / 5 : ℝ) ≤ ProbabilityTheory.gaussianQ y :=
      (le_trans (by norm_num) (gaussianQ_lower_linear (by norm_num : (0 : ℝ) ≤ 75 / 100))).trans
        (ProbabilityTheory.antitone_gaussianQ hy4)
    have hz_lo : (1687 / 1000 : ℝ) ≤ z :=
      (by norm_num : (1687 / 1000 : ℝ) ≤ (241 / 100) * (70 / 100)).trans
        ((mul_le_mul_of_nonneg_left hy3b (by norm_num)).trans hz_gt)
    exact gaussianQ_compact_step (sz := 231 / 100) (qz := 49 / 1000) (dmax := 130 / 100)
      (x₀max := 41 / 20) (sx := 287 / 100) (qx := 14 / 1000) hx₀ hy hy4 (by norm_num) hz_lo
      hdiff hs2_lt hs2_inv hpi_ub hQy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y (83 / 100) with hy5 | hy5
  · have hQy : (185 / 1000 : ℝ) ≤ ProbabilityTheory.gaussianQ y := by
      refine (gaussianQ_lower_birnbaum (by norm_num) (by norm_num) ?_).trans
        (ProbabilityTheory.antitone_gaussianQ hy5)
      have hs : Real.sqrt ((83 / 100 : ℝ) ^ 2 + 4) < 217 / 100 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      nlinarith [show (185 / 1000 : ℝ) * (217 / 100 + 83 / 100) ≤
        (200 / 251 : ℝ) * (1 - ((83 / 100 : ℝ) ^ 2 / 2) / 8) ^ 8 by norm_num]
    have hz_lo : (723 / 400 : ℝ) ≤ z :=
      (by norm_num : (723 / 400 : ℝ) ≤ (241 / 100) * (75 / 100)).trans
        ((mul_le_mul_of_nonneg_left hy4 (by norm_num)).trans hz_gt)
    exact gaussianQ_compact_step (sz := 240 / 100) (qz := 39 / 1000) (dmax := 142 / 100)
      (x₀max := 9 / 4) (sx := 302 / 100) (qx := 7 / 1000) hx₀ hy hy5 (by norm_num) hz_lo
      hdiff hs2_lt hs2_inv hpi_ub hQy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total y (90 / 100) with hy6 | hy6
  · have hQy : (165 / 1000 : ℝ) ≤ ProbabilityTheory.gaussianQ y := by
      refine (gaussianQ_lower_birnbaum (by norm_num) (by norm_num) ?_).trans
        (ProbabilityTheory.antitone_gaussianQ hy6)
      have hs : Real.sqrt ((90 / 100 : ℝ) ^ 2 + 4) < 220 / 100 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      nlinarith [show (165 / 1000 : ℝ) * (220 / 100 + 90 / 100) ≤
        (200 / 251 : ℝ) * (1 - ((90 / 100 : ℝ) ^ 2 / 2) / 8) ^ 8 by norm_num]
    have hz_lo : (2 : ℝ) ≤ z :=
      (by norm_num : (2 : ℝ) ≤ (241 / 100) * (83 / 100)).trans
        ((mul_le_mul_of_nonneg_left hy5 (by norm_num)).trans hz_gt)
    exact gaussianQ_compact_sq_step (sz := 255 / 100) (qz := 26 / 1000)
      hz_lo hs2_inv hpi_ub hQy (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hQy : (14 / 100 : ℝ) ≤ ProbabilityTheory.gaussianQ y := by
      refine (gaussianQ_lower_birnbaum (by norm_num) (by norm_num) ?_).trans
        (ProbabilityTheory.antitone_gaussianQ hy_hi)
      have hs : Real.sqrt ((1 : ℝ) ^ 2 + 4) < 224 / 100 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      nlinarith [show (14 / 100 : ℝ) * (224 / 100 + 1) ≤
        (200 / 251 : ℝ) * (1 - ((1 : ℝ) ^ 2 / 2) / 8) ^ 8 by norm_num]
    have hz_lo : (2169 / 1000 : ℝ) ≤ z :=
      (by norm_num : (2169 / 1000 : ℝ) ≤ (241 / 100) * (90 / 100)).trans
        ((mul_le_mul_of_nonneg_left hy6 (by norm_num)).trans hz_gt)
    exact gaussianQ_compact_sq_step (sz := 268 / 100) (qz := 18 / 1000)
      hz_lo hs2_inv hpi_ub hQy (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Critical-point verification for `gaussianQ_sum_div_sqrt_two_le`: when $0 \le y < x_0$ and
$\phi((x_0 + y)/\sqrt{2}) = \sqrt{2}(1 - Q(y))\phi(x_0)$, we have
$Q((x_0 + y)/\sqrt{2}) \le Q(x_0)(1 - Q(y)) + Q(y)^2$. -/
private theorem gaussianQ_crit_point_bound {x₀ y : ℝ} (hy : 0 ≤ y) (hx₀ : y < x₀)
    (hcrit : ProbabilityTheory.gaussianPDFReal 0 1 ((x₀ + y) / Real.sqrt 2) =
      Real.sqrt 2 * (1 - ProbabilityTheory.gaussianQ y) *
        ProbabilityTheory.gaussianPDFReal 0 1 x₀) :
    ProbabilityTheory.gaussianQ ((x₀ + y) / Real.sqrt 2) ≤
      ProbabilityTheory.gaussianQ x₀ * (1 - ProbabilityTheory.gaussianQ y) +
        ProbabilityTheory.gaussianQ y ^ 2 := by
  set z : ℝ := (x₀ + y) / Real.sqrt 2
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rcases le_total x₀ z with hxz | hzx
  · have hQy_gt : ProbabilityTheory.gaussianQ x₀ < ProbabilityTheory.gaussianQ y :=
      ProbabilityTheory.strictAnti_gaussianQ hx₀
    have hQy_pos : 0 < ProbabilityTheory.gaussianQ y := ProbabilityTheory.gaussianQ_pos y
    have hquad : ProbabilityTheory.gaussianQ x₀ ≤
        ProbabilityTheory.gaussianQ x₀ * (1 - ProbabilityTheory.gaussianQ y) +
          ProbabilityTheory.gaussianQ y ^ 2 := by
      nlinarith
    exact (ProbabilityTheory.antitone_gaussianQ hxz).trans hquad
  · have hz_le : x₀ + y ≤ Real.sqrt 2 * x₀ := by
      have h := (div_le_iff₀ hs2_pos).mp (by dsimp [z] at hzx; exact hzx)
      linarith [mul_comm x₀ (Real.sqrt 2)]
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hx₀_ge_y : (Real.sqrt 2 + 1) * y ≤ x₀ := by nlinarith
    have hx₀_diff_ge : Real.sqrt 2 * y ≤ x₀ - y := by linarith
    have hdiff_sq_ge : 2 * y ^ 2 ≤ (x₀ - y) ^ 2 := by nlinarith
    have hφ_x₀_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 x₀ :=
      ProbabilityTheory.gaussianPDFReal_pos 0 1 x₀ one_ne_zero
    have hexp_eq : Real.exp (((x₀ - y) ^ 2 - 2 * y ^ 2) / 4) =
        Real.sqrt 2 * (1 - ProbabilityTheory.gaussianQ y) := by
      rw [ProbabilityTheory.gaussianPDFReal_def] at hcrit
      dsimp only at hcrit
      simp only [sub_zero, NNReal.coe_one, mul_one] at hcrit
      have hsp_ne : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
      have hexp_z : Real.exp (-z ^ 2 / 2) =
          Real.sqrt 2 * (1 - ProbabilityTheory.gaussianQ y) * Real.exp (-x₀ ^ 2 / 2) :=
        mul_left_cancel₀ hsp_ne (by linarith)
      have hz_sq : -z ^ 2 / 2 = ((x₀ - y) ^ 2 - 2 * y ^ 2) / 4 + (-x₀ ^ 2 / 2) := by
        dsimp [z]
        rw [div_pow, hs2_sq]
        ring
      rw [hz_sq, Real.exp_add] at hexp_z
      exact mul_right_cancel₀ (Real.exp_ne_zero _) hexp_z
    have hQy_ub : 1 / Real.sqrt 2 ≤ 1 - ProbabilityTheory.gaussianQ y := by
      have hexp_ge1 : 1 ≤ Real.exp (((x₀ - y) ^ 2 - 2 * y ^ 2) / 4) :=
        Real.one_le_exp (by linarith)
      rw [hexp_eq] at hexp_ge1
      exact (div_le_iff₀ hs2_pos).mpr (by linarith)
    have hdiff_sq_le :
        (x₀ - y) ^ 2 ≤ 2 * y ^ 2 + 4 * (Real.sqrt 2 * (1 - ProbabilityTheory.gaussianQ y) - 1) := by
      have hlog_eq : ((x₀ - y) ^ 2 - 2 * y ^ 2) / 4 =
          Real.log (Real.sqrt 2 * (1 - ProbabilityTheory.gaussianQ y)) := by
        rw [← hexp_eq, Real.log_exp]
      have hpos_arg : 0 < Real.sqrt 2 * (1 - ProbabilityTheory.gaussianQ y) := by
        rw [← hexp_eq]; exact Real.exp_pos _
      have hlog_le := Real.log_le_sub_one_of_pos hpos_arg
      linarith
    have hs2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hs2_gt141 : (141 / 100 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hs2_lt : Real.sqrt 2 < 142 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hy_gt_half : 1 / 2 < y := by
      by_contra hle; push Not at hle
      have hQy_ge : ProbabilityTheory.gaussianQ (1 / 2) ≤ ProbabilityTheory.gaussianQ y :=
        ProbabilityTheory.antitone_gaussianQ hle
      have hlin := gaussianQ_lower_linear (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have : (7 / 10 : ℝ) < 1 / Real.sqrt 2 := by
        rw [lt_div_iff₀ hs2_pos]; nlinarith
      linarith
    have hz_gt_24y : (12 / 5 : ℝ) * y ≤ z := by
      have hz_ge : (Real.sqrt 2 + 1) * y ≤ z := by
        dsimp [z]; rw [le_div_iff₀ hs2_pos]; nlinarith
      nlinarith
    have hz_gt_241y : (241 / 100 : ℝ) * y ≤ z := by
      have hz_ge : (Real.sqrt 2 + 2) * y ≤ Real.sqrt 2 * z := by
        dsimp [z]; rw [mul_div_cancel₀ _ hs2_pos.ne']; linarith
      nlinarith
    rcases le_total 1 y with hy_ge1 | hy_le1
    · have hz_pos : 0 ≤ z := div_nonneg (by linarith) hs2_pos.le
      have hmit := ProbabilityTheory.gaussianQ_le_mitrinovic hz_pos
      have hφ_z := (gaussianPDFReal_bounds z).2
      have hden_z : (24 / 5 : ℝ) * y < z + Real.sqrt (z ^ 2 + 8 / Real.pi) := by
        have hsqrt_z : z ≤ Real.sqrt (z ^ 2 + 8 / Real.pi) :=
          Real.le_sqrt_of_sq_le (by linarith [div_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos])
        linarith
      have hQz_ub : ProbabilityTheory.gaussianQ z ≤ (1 / (6 * y)) * Real.exp (-z ^ 2 / 2) := by
        have hnum_le : 2 * ProbabilityTheory.gaussianPDFReal 0 1 z ≤
            (4 / 5 : ℝ) * Real.exp (-z ^ 2 / 2) := by linarith
        calc ProbabilityTheory.gaussianQ z
            ≤ 2 * ProbabilityTheory.gaussianPDFReal 0 1 z /
                (z + Real.sqrt (z ^ 2 + 8 / Real.pi)) := hmit
          _ ≤ ((4 / 5 : ℝ) * Real.exp (-z ^ 2 / 2)) / ((24 / 5 : ℝ) * y) :=
              div_le_div₀ (by positivity) hnum_le (by linarith : (0 : ℝ) < (24 / 5 : ℝ) * y)
                hden_z.le
          _ = (1 / (6 * y)) * Real.exp (-z ^ 2 / 2) := by
              have hy_ne : y ≠ 0 := by linarith
              field_simp [hy_ne]
              ring
      have hbirn_y := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ y
      have hφ_y := (gaussianPDFReal_bounds y).1
      have hden_y : Real.sqrt (y ^ 2 + 4) + y ≤ (13 / 4 : ℝ) * y := by
        have hsqrt_y : Real.sqrt (y ^ 2 + 4) ≤ (9 / 4 : ℝ) * y :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        linarith
      have hQy_lb : (1 / (5 * y)) * Real.exp (-y ^ 2 / 2) ≤ ProbabilityTheory.gaussianQ y := by
        have hnum_ge : (200 / 251 : ℝ) * Real.exp (-y ^ 2 / 2) ≤
            2 * ProbabilityTheory.gaussianPDFReal 0 1 y := by linarith
        have h1 : (1 / (5 * y)) * Real.exp (-y ^ 2 / 2) ≤
            ((200 / 251 : ℝ) * Real.exp (-y ^ 2 / 2)) / ((13 / 4 : ℝ) * y) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.exp_pos (-y ^ 2 / 2)]
        have h2 : ((200 / 251 : ℝ) * Real.exp (-y ^ 2 / 2)) / ((13 / 4 : ℝ) * y) ≤
            2 * ProbabilityTheory.gaussianPDFReal 0 1 y / (Real.sqrt (y ^ 2 + 4) + y) :=
          div_le_div₀ (mul_nonneg zero_le_two (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y))
            hnum_ge
            (by linarith [Real.sqrt_nonneg (y ^ 2 + 4)] : (0 : ℝ) < Real.sqrt (y ^ 2 + 4) + y)
            hden_y
        linarith
      have hQy_sq_lb :
          (1 / (25 * y ^ 2)) * Real.exp (-y ^ 2) ≤ ProbabilityTheory.gaussianQ y ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hQy_lb 2
        have hexp_sq : (Real.exp (-y ^ 2 / 2)) ^ 2 = Real.exp (-y ^ 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [mul_pow, hexp_sq] at hsq
        refine le_trans ?_ hsq
        have : (1 / (5 * y)) ^ 2 = 1 / (25 * y ^ 2) := by ring
        rw [this]
      have hz_sq_ge : (144 / 25 : ℝ) * y ^ 2 ≤ z ^ 2 := by nlinarith
      have hexp_diff : Real.exp (-z ^ 2 / 2) ≤
          Real.exp (-y ^ 2) * Real.exp (-(47 / 25 : ℝ) * y ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hQz_le_Qysq : ProbabilityTheory.gaussianQ z ≤ ProbabilityTheory.gaussianQ y ^ 2 := by
        have hmul1 : (1 / (6 * y)) * Real.exp (-z ^ 2 / 2) ≤
            (1 / (6 * y)) * (Real.exp (-y ^ 2) * (6 / (25 * y))) :=
          mul_le_mul_of_nonneg_left
            (hexp_diff.trans
              (mul_le_mul_of_nonneg_left (exp_neg_y_sq_bound hy_ge1) (Real.exp_pos _).le))
            (by positivity)
        have hsimp : (1 / (6 * y)) * (Real.exp (-y ^ 2) * (6 / (25 * y))) =
            (1 / (25 * y ^ 2)) * Real.exp (-y ^ 2) := by
          have hy_ne : y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hy_ge1)
          clear! x₀ z
          field_simp [hy_ne]
        exact hQz_ub.trans (hmul1.trans (hsimp.le.trans hQy_sq_lb))
      exact le_add_of_nonneg_of_le
        (mul_nonneg (ProbabilityTheory.gaussianQ_nonneg x₀)
          (le_trans (div_nonneg zero_le_one hs2_pos.le) hQy_ub))
        hQz_le_Qysq
    · have hpi_ub : (253 / 100 : ℝ) ≤ 8 / Real.pi := by
        have hp : Real.pi < 316 / 100 := lt_trans Real.pi_lt_d2 (by norm_num)
        exact (le_div_iff₀ Real.pi_pos).mpr
          ((mul_le_mul_of_nonneg_left hp.le (by norm_num)).trans (by norm_num))
      have hs2_inv : (70 / 100 : ℝ) ≤ 1 - ProbabilityTheory.gaussianQ y :=
        le_trans ((le_div_iff₀ hs2_pos).mpr
          ((mul_le_mul_of_nonneg_left hs2_lt.le (by norm_num)).trans (by norm_num))) hQy_ub
      exact gaussianQ_crit_compact_branch hy hx₀ hy_gt_half.le hy_le1 hz_gt_241y hdiff_sq_le
        hs2_lt hs2_inv hpi_ub

/-- Derivative formula for `t ↦ Q t * (1 - Q y) + Q y ^ 2 - Q ((t + y) / √2)`. -/
private theorem hasDerivAt_gaussianQ_sum_diff (y t : ℝ) :
    HasDerivAt
      (fun u ↦ ProbabilityTheory.gaussianQ u * (1 - ProbabilityTheory.gaussianQ y) +
        ProbabilityTheory.gaussianQ y ^ 2 -
        ProbabilityTheory.gaussianQ ((u + y) / Real.sqrt 2))
      (-(1 - ProbabilityTheory.gaussianQ y) * ProbabilityTheory.gaussianPDFReal 0 1 t +
        (1 / Real.sqrt 2) *
          ProbabilityTheory.gaussianPDFReal 0 1 ((t + y) / Real.sqrt 2)) t := by
  have h1 : HasDerivAt
      (fun u : ℝ ↦ ProbabilityTheory.gaussianQ u * (1 - ProbabilityTheory.gaussianQ y) +
        ProbabilityTheory.gaussianQ y ^ 2)
      (-ProbabilityTheory.gaussianPDFReal 0 1 t * (1 - ProbabilityTheory.gaussianQ y)) t :=
    ((ProbabilityTheory.hasDerivAt_gaussianQ t).mul_const _).add_const _
  have hdiv : HasDerivAt (fun u : ℝ ↦ (u + y) / Real.sqrt 2) (1 / Real.sqrt 2) t := by
    simpa using ((hasDerivAt_id' t).add_const y).div_const (Real.sqrt 2)
  have h2 : HasDerivAt (fun u : ℝ ↦ ProbabilityTheory.gaussianQ ((u + y) / Real.sqrt 2))
      (-ProbabilityTheory.gaussianPDFReal 0 1 ((t + y) / Real.sqrt 2) * (1 / Real.sqrt 2)) t :=
    (ProbabilityTheory.hasDerivAt_gaussianQ ((t + y) / Real.sqrt 2)).comp t hdiv
  exact (h1.sub h2).congr_deriv (by ring)

/-- Ratio-sign characterization for `deriv h t`:
`(1/√2) * φ((t+y)/√2) > (1 - Q y) * φ t` iff `√2 * (1 - Q y) < exp(((t - y)^2 - 2 y^2)/4)`. -/
private theorem gaussianQ_sum_diff_deriv_eq (y t : ℝ) :
    -(1 - ProbabilityTheory.gaussianQ y) * ProbabilityTheory.gaussianPDFReal 0 1 t +
        (1 / Real.sqrt 2) * ProbabilityTheory.gaussianPDFReal 0 1 ((t + y) / Real.sqrt 2) =
      ProbabilityTheory.gaussianPDFReal 0 1 t *
        ((1 / Real.sqrt 2) * Real.exp (((t - y) ^ 2 - 2 * y ^ 2) / 4) -
          (1 - ProbabilityTheory.gaussianQ y)) := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  have hsq : -((t + y) / Real.sqrt 2) ^ 2 / 2 =
      ((t - y) ^ 2 - 2 * y ^ 2) / 4 + (-t ^ 2 / 2) := by
    rw [div_pow, hs2_sq]
    ring
  rw [hsq, Real.exp_add]
  ring

/-- **Gaussian-tail composition inequality**: for all $x, y \in \mathbb{R}$ with $x \ge 0$ and
$x + y \ge 0$, $Q((x + y)/\sqrt{2}) \le Q(x)(1 - Q(y)) + Q(y)^2$. -/
theorem gaussianQ_sum_div_sqrt_two_le {x y : ℝ} (hx : 0 ≤ x) (hxy : 0 ≤ x + y) :
    ProbabilityTheory.gaussianQ ((x + y) / Real.sqrt 2) ≤
      ProbabilityTheory.gaussianQ x * (1 - ProbabilityTheory.gaussianQ y) +
        ProbabilityTheory.gaussianQ y ^ 2 := by
  let h : ℝ → ℝ := fun t ↦
    ProbabilityTheory.gaussianQ t * (1 - ProbabilityTheory.gaussianQ y) +
      ProbabilityTheory.gaussianQ y ^ 2 -
      ProbabilityTheory.gaussianQ ((t + y) / Real.sqrt 2)
  have hderiv : ∀ t : ℝ, HasDerivAt h
      (-(1 - ProbabilityTheory.gaussianQ y) * ProbabilityTheory.gaussianPDFReal 0 1 t +
        (1 / Real.sqrt 2) * ProbabilityTheory.gaussianPDFReal 0 1 ((t + y) / Real.sqrt 2)) t :=
    hasDerivAt_gaussianQ_sum_diff y
  have hcont : Continuous h := Differentiable.continuous fun t ↦ (hderiv t).differentiableAt
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  suffices hnonneg : 0 ≤ h x by
    dsimp [h] at hnonneg
    linarith
  rcases lt_or_ge y 0 with hy_neg | hy_nonneg
  · set u : ℝ := -y
    have hu_pos : 0 < u := neg_pos.mpr hy_neg
    have hu_le_x : u ≤ x := by dsimp [u]; linarith
    have h_u : 0 ≤ h u := by
      dsimp [h]
      have huy : (u + y) / Real.sqrt 2 = 0 := by dsimp [u]; ring
      have hy_neg_u : y = -u := by dsimp [u]; ring
      have hQy : ProbabilityTheory.gaussianQ y = 1 - ProbabilityTheory.gaussianQ u := by
        rw [hy_neg_u, ProbabilityTheory.gaussianQ_neg]
      rw [huy, ProbabilityTheory.gaussianQ_zero, hQy]
      have hsq : 2 * (ProbabilityTheory.gaussianQ u - 1 / 2) ^ 2 ≥ 0 := by positivity
      linarith
    have hmono : StrictMonoOn h (Ici u) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici u) hcont.continuousOn fun t ht ↦ ?_
      rw [interior_Ici, mem_Ioi] at ht
      rw [(hderiv t).deriv]
      have hQu_lt : 1 - ProbabilityTheory.gaussianQ y < 1 / Real.sqrt 2 := by
        have hy_neg_u : y = -u := by dsimp [u]; ring
        have hy_eq : ProbabilityTheory.gaussianQ y = 1 - ProbabilityTheory.gaussianQ u := by
          rw [hy_neg_u, ProbabilityTheory.gaussianQ_neg]
        have hQu : ProbabilityTheory.gaussianQ u < 1 / 2 := by
          rw [← ProbabilityTheory.gaussianQ_zero]
          exact ProbabilityTheory.strictAnti_gaussianQ hu_pos
        have hs2_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        have hhalf_lt : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := one_div_lt_one_div_of_lt hs2_pos hs2_lt2
        linarith
      have hφ_lt : ProbabilityTheory.gaussianPDFReal 0 1 t <
          ProbabilityTheory.gaussianPDFReal 0 1 ((t + y) / Real.sqrt 2) := by
        simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
        have hsq : -((t + y) / Real.sqrt 2) ^ 2 / 2 = -(t - u) ^ 2 / 4 := by
          dsimp [u]
          rw [div_pow, Real.sq_sqrt zero_le_two]
          ring
        rw [hsq]
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
        have htu : 0 < t - u := sub_pos.mpr ht
        have ht_pos : 0 < t := lt_trans hu_pos ht
        nlinarith [sq_nonneg (t - u)]
      have hφ_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 t :=
        ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero
      have h1sub_nn : 0 ≤ 1 - ProbabilityTheory.gaussianQ y := by
        linarith [ProbabilityTheory.gaussianQ_lt_one y]
      have hm1 : (1 - ProbabilityTheory.gaussianQ y) * ProbabilityTheory.gaussianPDFReal 0 1 t ≤
          (1 - ProbabilityTheory.gaussianQ y) *
            ProbabilityTheory.gaussianPDFReal 0 1 ((t + y) / Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left hφ_lt.le h1sub_nn
      have hm2 : (1 - ProbabilityTheory.gaussianQ y) *
            ProbabilityTheory.gaussianPDFReal 0 1 ((t + y) / Real.sqrt 2) <
          (1 / Real.sqrt 2) * ProbabilityTheory.gaussianPDFReal 0 1 ((t + y) / Real.sqrt 2) :=
        mul_lt_mul_of_pos_right hQu_lt
          (ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero)
      linarith
    exact h_u.trans (hmono.monotoneOn le_rfl hu_le_x hu_le_x)
  · have h_0 : 0 ≤ h 0 := by
      dsimp [h]
      rw [zero_add, ProbabilityTheory.gaussianQ_zero]
      linarith [gaussianQ_div_sqrt_two_le_at_zero hy_nonneg]
    have h_y : 0 ≤ h y := by
      dsimp [h]
      have harg : (y + y) / Real.sqrt 2 = Real.sqrt 2 * y := by
        rw [div_eq_iff hs2_pos.ne']
        calc y + y = 2 * y := by ring
          _ = Real.sqrt 2 ^ 2 * y := by rw [Real.sq_sqrt zero_le_two]
          _ = (Real.sqrt 2 * y) * Real.sqrt 2 := by ring
      have hle : y ≤ (y + y) / Real.sqrt 2 := by
        rw [harg]
        have hs2_ge1 : 1 ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith
      have hQ := ProbabilityTheory.antitone_gaussianQ hle
      linarith [show ProbabilityTheory.gaussianQ y * (1 - ProbabilityTheory.gaussianQ y) +
        ProbabilityTheory.gaussianQ y ^ 2 = ProbabilityTheory.gaussianQ y by ring]
    rcases le_total x y with hxy_le | hyx_lt
    · by_contra hx_neg
      push Not at hx_neg
      obtain ⟨c, hc_mem, hc_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨x, ⟨hx, hxy_le⟩⟩ hcont.continuousOn
      have hc_neg : h c < 0 := lt_of_le_of_lt (hc_min ⟨hx, hxy_le⟩) hx_neg
      have hc_ne0 : c ≠ 0 := fun h0 ↦ by rw [h0] at hc_neg; linarith
      have hc_ney : c ≠ y := fun hyc ↦ by rw [hyc] at hc_neg; linarith
      have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1 hc_ne0.symm
      have hc_lt_y : c < y := lt_of_le_of_ne hc_mem.2 hc_ney
      have hderiv_c : deriv h c = 0 :=
        (hc_min.isLocalMin (Icc_mem_nhds hc_pos hc_lt_y)).deriv_eq_zero
      rw [(hderiv c).deriv, gaussianQ_sum_diff_deriv_eq] at hderiv_c
      have hφ_c_ne : ProbabilityTheory.gaussianPDFReal 0 1 c ≠ 0 :=
        (ProbabilityTheory.gaussianPDFReal_pos 0 1 c one_ne_zero).ne'
      have hexp_c : (1 / Real.sqrt 2) * Real.exp (((c - y) ^ 2 - 2 * y ^ 2) / 4) =
          1 - ProbabilityTheory.gaussianQ y :=
        sub_eq_zero.mp ((mul_eq_zero.mp hderiv_c).resolve_left hφ_c_ne)
      have hmono_c : StrictMonoOn h (Icc 0 c) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 c) hcont.continuousOn fun t ht ↦ ?_
        rw [interior_Icc, mem_Ioo] at ht
        rw [(hderiv t).deriv, gaussianQ_sum_diff_deriv_eq]
        have hlt_sq : (c - y) ^ 2 < (t - y) ^ 2 := by
          have : 0 < c - t := sub_pos.mpr ht.2
          have : c + t < 2 * y := by linarith
          nlinarith
        have hexp_lt : Real.exp (((c - y) ^ 2 - 2 * y ^ 2) / 4) <
            Real.exp (((t - y) ^ 2 - 2 * y ^ 2) / 4) :=
          Real.exp_lt_exp.mpr (by linarith)
        have hpos_fac : 0 < (1 / Real.sqrt 2) * Real.exp (((t - y) ^ 2 - 2 * y ^ 2) / 4) -
            (1 - ProbabilityTheory.gaussianQ y) := by
          rw [← hexp_c]
          have := mul_lt_mul_of_pos_left hexp_lt (one_div_pos.mpr hs2_pos)
          linarith
        exact mul_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero) hpos_fac
      have h0_lt_c : h 0 < h c := hmono_c ⟨le_rfl, hc_pos.le⟩ ⟨hc_pos.le, le_rfl⟩ hc_pos
      linarith
    · by_contra hx_neg
      push Not at hx_neg
      have hQy_sq_pos : 0 < ProbabilityTheory.gaussianQ y ^ 2 :=
        sq_pos_of_pos (ProbabilityTheory.gaussianQ_pos y)
      have hlim : Tendsto (fun t : ℝ ↦ ProbabilityTheory.gaussianQ ((t + y) / Real.sqrt 2))
          atTop (𝓝 0) := by
        have harg_top : Tendsto (fun t : ℝ ↦ (t + y) / Real.sqrt 2) atTop atTop :=
          (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hs2_pos
        exact ProbabilityTheory.tendsto_gaussianQ_atTop.comp harg_top
      obtain ⟨T, hT_lt, hT_gt⟩ :=
        ((hlim.eventually (Iio_mem_nhds hQy_sq_pos)).and (eventually_gt_atTop x)).exists
      have h_T : 0 ≤ h T := by
        dsimp [h]
        have hterm : 0 ≤ ProbabilityTheory.gaussianQ T * (1 - ProbabilityTheory.gaussianQ y) :=
          mul_nonneg (ProbabilityTheory.gaussianQ_nonneg T)
            (by linarith [ProbabilityTheory.gaussianQ_lt_one y])
        linarith
      have hx_mem : x ∈ Icc y T := ⟨hyx_lt, hT_gt.le⟩
      obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨x, hx_mem⟩ hcont.continuousOn
      have hx₀_neg : h x₀ < 0 := lt_of_le_of_lt (hx₀_min hx_mem) hx_neg
      have hx₀_ney : x₀ ≠ y := fun heq ↦ by rw [heq] at hx₀_neg; linarith
      have hx₀_neT : x₀ ≠ T := fun heq ↦ by rw [heq] at hx₀_neg; linarith
      have hy_lt_x₀ : y < x₀ := lt_of_le_of_ne hx₀_mem.1 hx₀_ney.symm
      have hx₀_lt_T : x₀ < T := lt_of_le_of_ne hx₀_mem.2 hx₀_neT
      have hderiv_x₀ : deriv h x₀ = 0 :=
        (hx₀_min.isLocalMin (Icc_mem_nhds hy_lt_x₀ hx₀_lt_T)).deriv_eq_zero
      rw [(hderiv x₀).deriv] at hderiv_x₀
      have hcrit : ProbabilityTheory.gaussianPDFReal 0 1 ((x₀ + y) / Real.sqrt 2) =
          Real.sqrt 2 * (1 - ProbabilityTheory.gaussianQ y) *
            ProbabilityTheory.gaussianPDFReal 0 1 x₀ := by
        have h1 : (1 / Real.sqrt 2) *
              ProbabilityTheory.gaussianPDFReal 0 1 ((x₀ + y) / Real.sqrt 2) =
            (1 - ProbabilityTheory.gaussianQ y) * ProbabilityTheory.gaussianPDFReal 0 1 x₀ := by
          linarith
        have h2 := mul_left_cancel₀ (one_div_ne_zero hs2_pos.ne')
          (by
            calc (1 / Real.sqrt 2) *
                  ProbabilityTheory.gaussianPDFReal 0 1 ((x₀ + y) / Real.sqrt 2)
                = (1 - ProbabilityTheory.gaussianQ y) *
                    ProbabilityTheory.gaussianPDFReal 0 1 x₀ := h1
              _ = (1 / Real.sqrt 2) * (Real.sqrt 2 * (1 - ProbabilityTheory.gaussianQ y) *
                    ProbabilityTheory.gaussianPDFReal 0 1 x₀) := by
                  field_simp [hs2_pos.ne'])
        exact h2
      have hbound := gaussianQ_crit_point_bound hy_nonneg hy_lt_x₀ hcrit
      dsimp [h] at hx₀_neg
      linarith

/-! ### C-NOMA vs. Relay Phase-1 Error Comparison and Strict Feasible-Region Inclusion -/

/-- Auxiliary normalized dispersion ratio $\psi(t) = t / (1 - e^{-2t})$ is strictly increasing on
$(0, \infty)$. -/
private theorem strictMonoOn_dispRatio :
    StrictMonoOn (fun t : ℝ ↦ t / (1 - Real.exp (-2 * t))) (Ioi 0) := by
  let ψ : ℝ → ℝ := fun t ↦ t / (1 - Real.exp (-2 * t))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt ψ
        (((Real.exp (2 * t) - 1 - 2 * t) * Real.exp (-2 * t)) /
          (1 - Real.exp (-2 * t)) ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hexp_lt1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hden_ne : 1 - Real.exp (-2 * t) ≠ 0 := sub_ne_zero.mpr hexp_lt1.ne'
    have hhexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * t)) t := by
      have hm : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) t := by
        simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
      exact (hm.exp).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-2 * u)) (2 * Real.exp (-2 * t)) t :=
      (hhexp.const_sub (1 : ℝ)).congr_deriv (by ring)
    refine ((hasDerivAt_id' t).fun_div hden hden_ne).congr_deriv ?_
    have hexp_id : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
      rw [← Real.exp_add, show (2 : ℝ) * t + -2 * t = 0 by ring, Real.exp_zero]
    congr 1
    calc 1 * (1 - Real.exp (-2 * t)) - t * (2 * Real.exp (-2 * t))
        = 1 - Real.exp (-2 * t) - 2 * t * Real.exp (-2 * t) := by ring
      _ = Real.exp (2 * t) * Real.exp (-2 * t) - Real.exp (-2 * t) - 2 * t * Real.exp (-2 * t) := by
          rw [hexp_id]
      _ = (Real.exp (2 * t) - 1 - 2 * t) * Real.exp (-2 * t) := by ring
  have hcont : ContinuousOn ψ (Ioi 0) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0) hcont
    (fun t ht ↦ (hderiv t (by rw [interior_Ioi] at ht; exact ht)).hasDerivWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi, mem_Ioi] at ht
  have hexp_gt : 1 + 2 * t < Real.exp (2 * t) := by
    linarith [Real.add_one_lt_exp (by linarith : (2 * t : ℝ) ≠ 0)]
  have hexp_lt1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_sq : 0 < (1 - Real.exp (-2 * t)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hexp_lt1)
  exact div_pos (mul_pos (by linarith) (Real.exp_pos _)) hden_sq

/-- Core algebraic/analytic comparison for `fblArg` under $p_s = p_1 + p_2$:
for all $t_1, t_2, a > 0$ with $a < t_1$ and $0 \le \frac{t_1 - a}{\sqrt{1 - e^{-2t_1}}} +
\frac{t_2 - a}{\sqrt{1 - e^{-2t_2}}}$, we have
$\frac{1}{\sqrt{2}}\left(\frac{t_1 - a}{\sqrt{1 - e^{-2t_1}}} +
\frac{t_2 - a}{\sqrt{1 - e^{-2t_2}}}\right) < \frac{t_1 + t_2 - 2a}{\sqrt{1 - e^{-2(t_1+t_2)}}}$. -/
private theorem fblArg_sum_strict_gt {t₁ t₂ a : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ha : 0 < a) (hat₁ : a < t₁)
    (hsum_nn : 0 ≤ (t₁ - a) / Real.sqrt (1 - Real.exp (-2 * t₁)) +
      (t₂ - a) / Real.sqrt (1 - Real.exp (-2 * t₂))) :
    ((t₁ - a) / Real.sqrt (1 - Real.exp (-2 * t₁)) +
        (t₂ - a) / Real.sqrt (1 - Real.exp (-2 * t₂))) / Real.sqrt 2 <
      (t₁ + t₂ - 2 * a) / Real.sqrt (1 - Real.exp (-2 * (t₁ + t₂))) := by
  let v : ℝ → ℝ := fun t ↦ 1 - Real.exp (-2 * t)
  let w : ℝ → ℝ := fun t ↦ Real.sqrt (v t)
  have hv_pos : ∀ {t : ℝ}, 0 < t → 0 < v t := fun {t} ht ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hw_pos : ∀ {t : ℝ}, 0 < t → 0 < w t := fun ht ↦ Real.sqrt_pos.mpr (hv_pos ht)
  have hv_strictMono : StrictMonoOn v (Ioi 0) := by
    intro s hs t ht hlt
    dsimp [v]
    linarith [Real.exp_lt_exp.mpr (by linarith : -2 * t < -2 * s)]
  have hw_strictMono : StrictMonoOn w (Ioi 0) := fun s hs t ht hlt ↦
    Real.sqrt_lt_sqrt (hv_pos (mem_Ioi.mp hs)).le (hv_strictMono hs ht hlt)
  have hv_double : ∀ {t s : ℝ}, 0 < t → s ≤ 2 * t → v s < 2 * v t := by
    intro t s ht hs2t
    have hvs : v s ≤ v (2 * t) := by
      dsimp [v]
      linarith [Real.exp_le_exp.mpr (by linarith : -2 * (2 * t) ≤ -2 * s)]
    have hexp_sq : Real.exp (-2 * (2 * t)) = (Real.exp (-2 * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hv2t_eq : v (2 * t) = v t * (1 + Real.exp (-2 * t)) := by
      dsimp [v]; rw [hexp_sq]; ring
    have hexp_lt1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlt : v t * (1 + Real.exp (-2 * t)) < v t * 2 :=
      mul_lt_mul_of_pos_left (by linarith) (hv_pos ht)
    linarith
  rcases le_or_gt t₂ a with ht₂_le | ha_lt_t₂
  · have ht₂_lt_t₁ : t₂ < t₁ := lt_of_le_of_lt ht₂_le hat₁
    have hw_t₂_lt_t₁ : w t₂ < w t₁ := hw_strictMono ht₂ ht₁ ht₂_lt_t₁
    have hws_lt : w (t₁ + t₂) < Real.sqrt 2 * w t₁ := by
      have hs_pos : 0 < t₁ + t₂ := add_pos ht₁ ht₂
      have hv_lt : v (t₁ + t₂) < 2 * v t₁ := hv_double ht₁ (by linarith)
      calc w (t₁ + t₂) = Real.sqrt (v (t₁ + t₂)) := rfl
        _ < Real.sqrt (2 * v t₁) := Real.sqrt_lt_sqrt (hv_pos hs_pos).le hv_lt
        _ = Real.sqrt 2 * w t₁ := Real.sqrt_mul (by norm_num) (v t₁)
    rcases eq_or_lt_of_le ht₂_le with rfl | ht₂_lt_a
    · have hnum_pos : 0 < t₁ - t₂ := sub_pos.mpr hat₁
      have heq_t₂ : (t₂ - t₂) / w t₂ = 0 := by simp
      have hdiv_lt : (t₁ - t₂) / (Real.sqrt 2 * w t₁) < (t₁ - t₂) / w (t₁ + t₂) :=
        div_lt_div_of_pos_left hnum_pos (hw_pos (add_pos ht₁ ht₂)) hws_lt
      have hrew_l : ((t₁ - t₂) / w t₁ + (t₂ - t₂) / w t₂) / Real.sqrt 2 =
          (t₁ - t₂) / (Real.sqrt 2 * w t₁) := by
        rw [heq_t₂, add_zero, div_div, mul_comm (w t₁) (Real.sqrt 2)]
      have hrew_r : (t₁ + t₂ - 2 * t₂) / w (t₁ + t₂) = (t₁ - t₂) / w (t₁ + t₂) := by ring
      rw [hrew_l, hrew_r]
      exact hdiv_lt
    · have hnum_neg : t₂ - a < 0 := sub_neg.mpr ht₂_lt_a
      have hy_lt : (t₂ - a) / w t₂ < (t₂ - a) / w t₁ := by
        rw [div_lt_div_iff₀ (hw_pos ht₂) (hw_pos ht₁)]
        nlinarith
      have hsum_lt : (t₁ - a) / w t₁ + (t₂ - a) / w t₂ < (t₁ + t₂ - 2 * a) / w t₁ := by
        have hid : (t₁ - a) / w t₁ + (t₂ - a) / w t₁ = (t₁ + t₂ - 2 * a) / w t₁ := by ring
        linarith
      have hnum_pos : 0 < t₁ + t₂ - 2 * a := by
        have hpos_div : 0 < (t₁ + t₂ - 2 * a) / w t₁ := lt_of_le_of_lt hsum_nn hsum_lt
        exact (div_pos_iff_of_pos_right (hw_pos ht₁)).mp hpos_div
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have h1 : ((t₁ - a) / w t₁ + (t₂ - a) / w t₂) / Real.sqrt 2 <
          ((t₁ + t₂ - 2 * a) / w t₁) / Real.sqrt 2 :=
        div_lt_div_of_pos_right hsum_lt hs2_pos
      have h2 : ((t₁ + t₂ - 2 * a) / w t₁) / Real.sqrt 2 <
          (t₁ + t₂ - 2 * a) / w (t₁ + t₂) := by
        rw [div_div, mul_comm (w t₁) (Real.sqrt 2)]
        exact div_lt_div_of_pos_left hnum_pos (hw_pos (add_pos ht₁ ht₂)) hws_lt
      exact lt_trans h1 h2
  · have hs_pos : 0 < t₁ + t₂ := add_pos ht₁ ht₂
    have hL0 : (t₁ / w t₁ + t₂ / w t₂) / Real.sqrt 2 < (t₁ + t₂) / w (t₁ + t₂) := by
      have hψ₁ : t₁ / v t₁ < (t₁ + t₂) / v (t₁ + t₂) :=
        strictMonoOn_dispRatio ht₁ hs_pos (by linarith)
      have hψ₂ : t₂ / v t₂ < (t₁ + t₂) / v (t₁ + t₂) :=
        strictMonoOn_dispRatio ht₂ hs_pos (by linarith)
      have hsq_sum : (t₁ / w t₁) ^ 2 + (t₂ / w t₂) ^ 2 < ((t₁ + t₂) / w (t₁ + t₂)) ^ 2 := by
        have hwsq : ∀ {t : ℝ}, 0 < t → (t / w t) ^ 2 = t * (t / v t) := by
          intro t ht
          dsimp [w]
          rw [div_pow, Real.sq_sqrt (hv_pos ht).le]
          ring
        rw [hwsq ht₁, hwsq ht₂, hwsq hs_pos]
        have hm1 : t₁ * (t₁ / v t₁) < t₁ * ((t₁ + t₂) / v (t₁ + t₂)) :=
          mul_lt_mul_of_pos_left hψ₁ ht₁
        have hm2 : t₂ * (t₂ / v t₂) < t₂ * ((t₁ + t₂) / v (t₁ + t₂)) :=
          mul_lt_mul_of_pos_left hψ₂ ht₂
        linarith
      have hcs : ((t₁ / w t₁ + t₂ / w t₂) / Real.sqrt 2) ^ 2 ≤
          (t₁ / w t₁) ^ 2 + (t₂ / w t₂) ^ 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two]
        have hnonneg : 0 ≤ (t₁ / w t₁ - t₂ / w t₂) ^ 2 := sq_nonneg _
        linarith
      have hlt_sq : ((t₁ / w t₁ + t₂ / w t₂) / Real.sqrt 2) ^ 2 <
          ((t₁ + t₂) / w (t₁ + t₂)) ^ 2 := lt_of_le_of_lt hcs hsq_sum
      have hrhs_pos : 0 < (t₁ + t₂) / w (t₁ + t₂) := div_pos hs_pos (hw_pos hs_pos)
      have hlhs_nn : 0 ≤ (t₁ / w t₁ + t₂ / w t₂) / Real.sqrt 2 := by
        exact div_nonneg (add_nonneg (div_pos ht₁ (hw_pos ht₁)).le
          (div_pos ht₂ (hw_pos ht₂)).le) (Real.sqrt_nonneg 2)
      nlinarith
    set m := min t₁ t₂
    set M := max t₁ t₂
    have hm_pos : 0 < m := lt_min ht₁ ht₂
    have ha_lt_m : a < m := lt_min hat₁ ha_lt_t₂
    have hM_pos : 0 < M := lt_of_lt_of_le hm_pos (@min_le_max ℝ _ t₁ t₂)
    have hLm : ((t₁ - m) / w t₁ + (t₂ - m) / w t₂) / Real.sqrt 2 ≤
        (t₁ + t₂ - 2 * m) / w (t₁ + t₂) := by
      have hsum_eq : t₁ + t₂ = m + M := (min_add_max t₁ t₂).symm
      have hws_lt : w (t₁ + t₂) < Real.sqrt 2 * w M := by
        have hv_lt : v (t₁ + t₂) < 2 * v M :=
          hv_double hM_pos (by linarith [@min_le_max ℝ _ t₁ t₂])
        calc w (t₁ + t₂) = Real.sqrt (v (t₁ + t₂)) := rfl
          _ < Real.sqrt (2 * v M) := Real.sqrt_lt_sqrt (hv_pos hs_pos).le hv_lt
          _ = Real.sqrt 2 * w M := Real.sqrt_mul (by norm_num) (v M)
      rcases le_total t₁ t₂ with h12 | h21
      · have hm_eq : m = t₁ := min_eq_left h12
        have hM_eq : M = t₂ := max_eq_right h12
        rw [hm_eq]
        have hws_lt' : w (t₁ + t₂) < Real.sqrt 2 * w t₂ := by rw [hM_eq] at hws_lt; exact hws_lt
        have hdiff_nn : 0 ≤ t₂ - t₁ := sub_nonneg.mpr h12
        have h1 : (t₂ - t₁) / (Real.sqrt 2 * w t₂) ≤ (t₂ - t₁) / w (t₁ + t₂) := by
          rcases eq_or_lt_of_le hdiff_nn with heq | hpos
          · rw [← heq]; simp
          · exact (div_lt_div_of_pos_left hpos (hw_pos hs_pos) hws_lt').le
        have hl : ((t₁ - t₁) / w t₁ + (t₂ - t₁) / w t₂) / Real.sqrt 2 =
            (t₂ - t₁) / (Real.sqrt 2 * w t₂) := by
          rw [sub_self, zero_div, zero_add, div_div, mul_comm (w t₂) (Real.sqrt 2)]
        have hr : (t₁ + t₂ - 2 * t₁) / w (t₁ + t₂) = (t₂ - t₁) / w (t₁ + t₂) := by ring
        rw [hl, hr]
        exact h1
      · have hm_eq : m = t₂ := min_eq_right h21
        have hM_eq : M = t₁ := max_eq_left h21
        rw [hm_eq]
        have hws_lt' : w (t₁ + t₂) < Real.sqrt 2 * w t₁ := by rw [hM_eq] at hws_lt; exact hws_lt
        have hdiff_nn : 0 ≤ t₁ - t₂ := sub_nonneg.mpr h21
        have h1 : (t₁ - t₂) / (Real.sqrt 2 * w t₁) ≤ (t₁ - t₂) / w (t₁ + t₂) := by
          rcases eq_or_lt_of_le hdiff_nn with heq | hpos
          · rw [← heq]; simp
          · exact (div_lt_div_of_pos_left hpos (hw_pos hs_pos) hws_lt').le
        have hl : ((t₁ - t₂) / w t₁ + (t₂ - t₂) / w t₂) / Real.sqrt 2 =
            (t₁ - t₂) / (Real.sqrt 2 * w t₁) := by
          rw [sub_self, zero_div, add_zero, div_div, mul_comm (w t₁) (Real.sqrt 2)]
        have hr : (t₁ + t₂ - 2 * t₂) / w (t₁ + t₂) = (t₁ - t₂) / w (t₁ + t₂) := by ring
        rw [hl, hr]
        exact h1
    set α : ℝ := (m - a) / m
    set β : ℝ := a / m
    have hα_pos : 0 < α := div_pos (sub_pos.mpr ha_lt_m) hm_pos
    have hβ_pos : 0 < β := div_pos ha hm_pos
    have hcomb1 : α * ((t₁ / w t₁ + t₂ / w t₂) / Real.sqrt 2) +
        β * (((t₁ - m) / w t₁ + (t₂ - m) / w t₂) / Real.sqrt 2) =
        ((t₁ - a) / w t₁ + (t₂ - a) / w t₂) / Real.sqrt 2 := by
      dsimp [α, β]
      field_simp [hm_pos.ne']
      ring
    have hcomb2 : α * ((t₁ + t₂) / w (t₁ + t₂)) + β * ((t₁ + t₂ - 2 * m) / w (t₁ + t₂)) =
        (t₁ + t₂ - 2 * a) / w (t₁ + t₂) := by
      dsimp [α, β]
      field_simp [hm_pos.ne']
      ring
    have h1 := mul_lt_mul_of_pos_left hL0 hα_pos
    have h2 := mul_le_mul_of_nonneg_left hLm hβ_pos.le
    linarith

/-- Rewriting `fblArg γ m D` in terms of `t = Real.log (1 + γ)` and `a = (D / m) * Real.log 2`. -/
private theorem fblArg_eq_log_disp {γ m D : ℝ} (hγ : 0 < γ) (hm : 0 < m) :
    fblArg γ m D = Real.sqrt m * ((Real.log (1 + γ) - (D / m) * Real.log 2) /
      Real.sqrt (1 - Real.exp (-2 * Real.log (1 + γ)))) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hexp : Real.exp (-2 * Real.log (1 + γ)) = 1 / (1 + γ) ^ 2 := by
    rw [show (-2 : ℝ) * Real.log (1 + γ) = -((2 : ℕ) * Real.log (1 + γ)) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log h1γ, one_div]
  have hV : InformationTheory.channelDispersion γ =
      1 - Real.exp (-2 * Real.log (1 + γ)) := by
    rw [InformationTheory.channelDispersion_def, hexp]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [fblArg_eq_logb D hm hγ, hV, Real.logb,
    Real.sqrt_div hm.le]
  have hdiff : Real.log (1 + γ) / Real.log 2 - D / m =
      (Real.log (1 + γ) - (D / m) * Real.log 2) / Real.log 2 := by
    field_simp [hlog2]
  rw [hdiff]
  field_simp [hlog2]

/-- **Phase-1 robot decoding error strictly decreases from C-NOMA to relay (Section III.D Remark,
lines 723--730)**: for $0 < p_1 \le p_2$ and $h_1, m_1, D > 0$, whenever
$\bar\varepsilon_1^{\mathrm{C\text{-}NOMA}}(p_1, p_2) \le 1/2$, setting $p_s = p_1 + p_2$ gives
strictly smaller Phase-1 decoding error at the robot:
$\varepsilon_1^{\mathrm{relay}}(p_1 + p_2) <
\bar\varepsilon_1^{\mathrm{C\text{-}NOMA}}(p_1, p_2)$. -/
theorem cnoma_implies_relay_phase1_err_lt {p₁ p₂ h₁ m₁ D : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hh₁ : 0 < h₁) (hm₁ : 0 < m₁) (hD : 0 < D)
    (hε : cnomaAvgRobotErr p₁ p₂ h₁ m₁ D ≤ 1 / 2) :
    relayPhase1RobotErr (p₁ + p₂) h₁ m₁ D < cnomaAvgRobotErr p₁ p₂ h₁ m₁ D := by
  have hp₂ : 0 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
  set γ₁ : ℝ := nomaRobotPerfectSicSnr p₁ h₁
  set γ₂₁ : ℝ := nomaSicDecodeActuatorSnr p₁ p₂ h₁
  set γ₁hat : ℝ := nomaRobotFailedSicSnr p₁ p₂ h₁
  set γₛ : ℝ := relayPhase1RobotSnr (p₁ + p₂) h₁
  have hγ₁ : 0 < γ₁ := by dsimp [γ₁]; rw [nomaRobotPerfectSicSnr_apply]; exact mul_pos hp₁ hh₁
  have hγ₂₁ : 0 < γ₂₁ := by
    dsimp [γ₂₁]; rw [nomaSicDecodeActuatorSnr_def]; exact div_pos (mul_pos hp₂ hh₁) (by positivity)
  have hγ₁hat : 0 < γ₁hat := by
    dsimp [γ₁hat]; rw [nomaRobotFailedSicSnr_def]; exact div_pos (mul_pos hp₁ hh₁) (by positivity)
  have hγₛ : 0 < γₛ := by
    dsimp [γₛ]; rw [relayPhase1RobotSnr_apply]; exact mul_pos (add_pos hp₁ hp₂) hh₁
  set x : ℝ := fblArg γ₁ m₁ D
  set y : ℝ := fblArg γ₂₁ m₁ D
  set xhat : ℝ := fblArg γ₁hat m₁ D
  set z : ℝ := fblArg γₛ m₁ (2 * D)
  have hγ_hat_le : γ₁hat ≤ γ₂₁ := by
    dsimp [γ₁hat, γ₂₁]
    rw [nomaRobotFailedSicSnr_def, nomaSicDecodeActuatorSnr_def,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hp₁h_le : p₁ * h₁ ≤ p₂ * h₁ := mul_le_mul_of_nonneg_right hp₁₂ hh₁.le
    nlinarith [mul_pos hp₁ hh₁, mul_pos hp₂ hh₁]
  have hε_hat_ge : ProbabilityTheory.gaussianQ y ≤ ProbabilityTheory.gaussianQ xhat :=
    ProbabilityTheory.antitone_gaussianQ
      ((strictMonoOn_fblArg_snr hm₁ hD.le).monotoneOn hγ₁hat hγ₂₁ hγ_hat_le)
  have hcnoma_eq :
      cnomaAvgRobotErr p₁ p₂ h₁ m₁ D =
        ProbabilityTheory.gaussianQ x * (1 - ProbabilityTheory.gaussianQ y) +
          ProbabilityTheory.gaussianQ xhat * ProbabilityTheory.gaussianQ y := by
    rw [cnomaAvgRobotErr_def, nomaAvgRobotErr_def, nomaRobotPerfectSicErr_def,
      nomaSicDecodeActuatorErr_def, nomaRobotFailedSicErr_def,
      fblErr_eq_gaussianQ, fblErr_eq_gaussianQ, fblErr_eq_gaussianQ]
  have hcnoma_ge :
      ProbabilityTheory.gaussianQ x * (1 - ProbabilityTheory.gaussianQ y) +
          ProbabilityTheory.gaussianQ y ^ 2 ≤
        cnomaAvgRobotErr p₁ p₂ h₁ m₁ D := by
    rw [hcnoma_eq]
    have hmul := mul_le_mul_of_nonneg_right hε_hat_ge (ProbabilityTheory.gaussianQ_nonneg y)
    linarith
  have hx_pos : 0 < x := by
    by_contra hx_le
    push Not at hx_le
    have hQx : 1 / 2 ≤ ProbabilityTheory.gaussianQ x := by
      rw [← ProbabilityTheory.gaussianQ_zero]
      exact ProbabilityTheory.antitone_gaussianQ hx_le
    have hxhat_lt_x : xhat < x :=
      strictMonoOn_fblArg_snr hm₁ hD.le hγ₁hat hγ₁
        (nomaRobotFailedSicSnr_lt_perfectSicSnr hp₁ hp₂ hh₁)
    have hQhat_gt : 1 / 2 < ProbabilityTheory.gaussianQ xhat := by
      rw [← ProbabilityTheory.gaussianQ_zero]
      exact ProbabilityTheory.strictAnti_gaussianQ (lt_of_lt_of_le hxhat_lt_x hx_le)
    have hQy_pos : 0 < ProbabilityTheory.gaussianQ y := ProbabilityTheory.gaussianQ_pos y
    have h1sub_nn : 0 ≤ 1 - ProbabilityTheory.gaussianQ y := by
      linarith [ProbabilityTheory.gaussianQ_lt_one y]
    have h1 : (1 / 2 : ℝ) * (1 - ProbabilityTheory.gaussianQ y) ≤
        ProbabilityTheory.gaussianQ x * (1 - ProbabilityTheory.gaussianQ y) :=
      mul_le_mul_of_nonneg_right hQx h1sub_nn
    have h2 : (1 / 2 : ℝ) * ProbabilityTheory.gaussianQ y <
        ProbabilityTheory.gaussianQ xhat * ProbabilityTheory.gaussianQ y :=
      mul_lt_mul_of_pos_right hQhat_gt hQy_pos
    linarith
  have hxy_nn : 0 ≤ x + y := by
    by_contra hlt
    push Not at hlt
    have hx_lt_negy : x < -y := by linarith
    have hQx_gt : 1 - ProbabilityTheory.gaussianQ y < ProbabilityTheory.gaussianQ x := by
      rw [← ProbabilityTheory.gaussianQ_neg]
      exact ProbabilityTheory.strictAnti_gaussianQ hx_lt_negy
    have h1sub_pos : 0 < 1 - ProbabilityTheory.gaussianQ y :=
      sub_pos.mpr (ProbabilityTheory.gaussianQ_lt_one y)
    have hm1 := mul_lt_mul_of_pos_right hQx_gt h1sub_pos
    have hsq_half : (1 / 2 : ℝ) ≤ (1 - ProbabilityTheory.gaussianQ y) ^ 2 +
        ProbabilityTheory.gaussianQ y ^ 2 := by
      have : (1 - ProbabilityTheory.gaussianQ y) ^ 2 + ProbabilityTheory.gaussianQ y ^ 2 - 1 / 2 =
          2 * (ProbabilityTheory.gaussianQ y - 1 / 2) ^ 2 := by ring
      nlinarith [sq_nonneg (ProbabilityTheory.gaussianQ y - 1 / 2)]
    linarith
  have hz_gt : (x + y) / Real.sqrt 2 < z := by
    set t₁ : ℝ := Real.log (1 + γ₁)
    set t₂ : ℝ := Real.log (1 + γ₂₁)
    set a : ℝ := (D / m₁) * Real.log 2
    have ht₁ : 0 < t₁ := Real.log_pos (by linarith)
    have ht₂ : 0 < t₂ := Real.log_pos (by linarith)
    have ha : 0 < a := mul_pos (div_pos hD hm₁) (Real.log_pos one_lt_two)
    have hprod : 1 + γₛ = (1 + γ₁) * (1 + γ₂₁) := by
      dsimp [γₛ, γ₁, γ₂₁]
      rw [relayPhase1RobotSnr_apply, nomaRobotPerfectSicSnr_apply, nomaSicDecodeActuatorSnr_apply]
      have hd : p₁ * h₁ + 1 ≠ 0 := by positivity
      field_simp [hd]
      ring
    have hts : Real.log (1 + γₛ) = t₁ + t₂ := by
      rw [hprod, Real.log_mul (by linarith) (by linarith)]
    have hx_eq : x = Real.sqrt m₁ * ((t₁ - a) / Real.sqrt (1 - Real.exp (-2 * t₁))) :=
      fblArg_eq_log_disp hγ₁ hm₁
    have hy_eq : y = Real.sqrt m₁ * ((t₂ - a) / Real.sqrt (1 - Real.exp (-2 * t₂))) :=
      fblArg_eq_log_disp hγ₂₁ hm₁
    have hz_eq :
        z = Real.sqrt m₁ * ((t₁ + t₂ - 2 * a) / Real.sqrt (1 - Real.exp (-2 * (t₁ + t₂)))) := by
      dsimp [z]
      rw [fblArg_eq_log_disp hγₛ hm₁, hts]
      congr 2
      have : 2 * D / m₁ * Real.log 2 = 2 * a := by dsimp [a]; ring
      linarith
    have hsm : 0 < Real.sqrt m₁ := Real.sqrt_pos.mpr hm₁
    have hat₁ : a < t₁ := by
      rw [hx_eq] at hx_pos
      have hdiv_pos : 0 < (t₁ - a) / Real.sqrt (1 - Real.exp (-2 * t₁)) :=
        (mul_pos_iff_of_pos_left hsm).mp hx_pos
      have hden : 0 < Real.sqrt (1 - Real.exp (-2 * t₁)) :=
        Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
      linarith [(div_pos_iff_of_pos_right hden).mp hdiv_pos]
    have hsum_nn : 0 ≤ (t₁ - a) / Real.sqrt (1 - Real.exp (-2 * t₁)) +
        (t₂ - a) / Real.sqrt (1 - Real.exp (-2 * t₂)) := by
      rw [hx_eq, hy_eq, ← mul_add] at hxy_nn
      exact nonneg_of_mul_nonneg_right hxy_nn hsm
    have hcore := fblArg_sum_strict_gt ht₁ ht₂ ha hat₁ hsum_nn
    have hmul := mul_lt_mul_of_pos_left hcore hsm
    rw [← hz_eq] at hmul
    have hl_eq : Real.sqrt m₁ * (((t₁ - a) / Real.sqrt (1 - Real.exp (-2 * t₁)) +
        (t₂ - a) / Real.sqrt (1 - Real.exp (-2 * t₂))) / Real.sqrt 2) = (x + y) / Real.sqrt 2 := by
      rw [hx_eq, hy_eq]
      ring
    rwa [hl_eq] at hmul
  have hQz_lt : ProbabilityTheory.gaussianQ z <
      ProbabilityTheory.gaussianQ ((x + y) / Real.sqrt 2) :=
    ProbabilityTheory.strictAnti_gaussianQ hz_gt
  have hQ_sum := gaussianQ_sum_div_sqrt_two_le hx_pos.le hxy_nn
  have hrel_eq : relayPhase1RobotErr (p₁ + p₂) h₁ m₁ D = ProbabilityTheory.gaussianQ z := by
    rw [relayPhase1RobotErr_def, fblErr_eq_gaussianQ]
  linarith

/-- Non-strict Phase-1 robot decoding error comparison `relayPhase1RobotErr (p₁ + p₂) ≤
cnomaAvgRobotErr p₁ p₂` under the same hypotheses as `cnoma_implies_relay_phase1_err_lt`. -/
theorem cnoma_implies_relay_phase1_err_le {p₁ p₂ h₁ m₁ D : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hh₁ : 0 < h₁) (hm₁ : 0 < m₁) (hD : 0 < D)
    (hε : cnomaAvgRobotErr p₁ p₂ h₁ m₁ D ≤ 1 / 2) :
    relayPhase1RobotErr (p₁ + p₂) h₁ m₁ D ≤ cnomaAvgRobotErr p₁ p₂ h₁ m₁ D :=
  (cnoma_implies_relay_phase1_err_lt hp₁ hp₁₂ hh₁ hm₁ hD hε).le

/-- **Feasible-region inclusion (Section III.D Remark, lines 723--730)**:
whenever $h_1, D > 0$ and $\varepsilon_1^{\max} \le 1/2$, every C-NOMA feasible allocation
$(m_1, m_2, p_1, p_2, p_r)$ maps to a relay-assisted feasible allocation
$(m_1, m_2, p_1 + p_2, p_r)$ for Problem `\label{inidewdwpro}`. -/
theorem cnomaFeasible_implies_relayFeasible {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ}
    {p₁ p₂ pᵣ : ℝ} (hh₁ : 0 < h₁) (hD : 0 < D) (hεHalf : ε₁Max ≤ 1 / 2)
    (hfeas : CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ) :
    RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ (p₁ + p₂) pᵣ := by
  rw [cnomaFeasible_iff] at hfeas
  rcases hfeas with ⟨hm₁, hm₂, hsum, hp₁, hp₁₂, hpᵣ, hε_avg, hE⟩
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hε_half : cnomaAvgRobotErr p₁ p₂ h₁ (m₁ : ℝ) D ≤ 1 / 2 := le_trans hε_avg hεHalf
  have hrel_err : relayPhase1RobotErr (p₁ + p₂) h₁ (m₁ : ℝ) D ≤ ε₁Max :=
    (cnoma_implies_relay_phase1_err_le hp₁ hp₁₂ hh₁ hm₁_pos hD hε_half).trans hε_avg
  rw [relayFeasible_iff]
  exact ⟨hm₁, hm₂, hsum, by linarith, hpᵣ, hrel_err, hE⟩

/-- **Strict inclusion witness (Section III.D Remark, lines 723--730)**: there exist
non-degenerate URLLC factory-automation channel parameters ($0 < h_2 < h_1$, $h_3 > 0$, $D > 0$,
$E_{\mathrm{tot}} > 0$, $0 < \varepsilon_1^{\max} \le 1/10$, $M \ge 2$) for which the relay-assisted
feasible set `RelayFeasible` is nonempty while the C-NOMA feasible set `CNomaFeasible` is
empty. -/
theorem relayFeasible_strictly_larger_than_cnoma :
    ∃ (h₁ h₂ h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (pₛ pᵣ : ℝ),
      0 < h₂ ∧ h₂ < h₁ ∧ 0 < h₃ ∧ 0 < D ∧ 0 < E_tot ∧ 0 < ε₁Max ∧ ε₁Max ≤ 1 / 10 ∧
      RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ ∧
      ∀ m₁' m₂' : ℕ, ∀ p₁' p₂' pᵣ' : ℝ,
        ¬ CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁' m₂' p₁' p₂' pᵣ' := by
  refine ⟨1, 1 / 2, 1, 1, 15, 1 / 10, 2, 1, 1, 29 / 2, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩
  · have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog31 : Real.log (32 / 31 : ℝ) ≤ 1 / 31 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32 / 31)
      linarith
    have hlog155 : Real.log (1 + (29 / 2 : ℝ) * 1) =
        4 * Real.log 2 - Real.log (32 / 31 : ℝ) := by
      have h1 : 1 + (29 / 2 : ℝ) * 1 = (2 : ℝ) ^ 4 / (32 / 31 : ℝ) := by norm_num
      rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have harg_gt : (135 / 100 : ℝ) ≤ fblArg ((29 / 2 : ℝ) * 1) (1 : ℕ) (2 * 1) := by
      rw [fblArg_eq_log_disp (by norm_num) (by norm_num)]
      simp only [Nat.cast_one, div_one, mul_one, Real.sqrt_one, one_mul]
      have hnum : (135 / 100 : ℝ) ≤ Real.log (1 + 29 / 2) - 2 * Real.log 2 := by
        have h1 : (1 + (29 / 2 : ℝ)) = 1 + (29 / 2 : ℝ) * 1 := by ring
        rw [h1, hlog155]
        linarith
      have hden_pos : 0 < Real.sqrt (1 - Real.exp (-2 * Real.log (1 + 29 / 2))) :=
        Real.sqrt_pos.mpr (by
          rw [sub_pos, Real.exp_lt_one_iff]
          have : 0 < Real.log (1 + (29 / 2 : ℝ)) := Real.log_pos (by norm_num)
          linarith)
      have hden_le : Real.sqrt (1 - Real.exp (-2 * Real.log (1 + 29 / 2))) ≤ 1 :=
        Real.sqrt_le_one.mpr (by linarith [Real.exp_pos (-2 * Real.log (1 + (29 / 2 : ℝ)))])
      refine hnum.trans ?_
      rw [le_div_iff₀ hden_pos]
      exact mul_le_of_le_one_right (by linarith) hden_le
    have hQz : ProbabilityTheory.gaussianQ (135 / 100 : ℝ) ≤ 1 / 10 := by
      have hpi : (253 / 100 : ℝ) ≤ 8 / Real.pi := by
        have hp : Real.pi < 316 / 100 := lt_trans Real.pi_lt_d2 (by norm_num)
        exact (le_div_iff₀ Real.pi_pos).mpr
          ((mul_le_mul_of_nonneg_left hp.le (by norm_num)).trans (by norm_num))
      refine gaussianQ_upper_mitrinovic (by norm_num) ?_
      have hsz : (208 / 100 : ℝ) ≤ Real.sqrt ((135 / 100 : ℝ) ^ 2 + 8 / Real.pi) := by
        refine Real.le_sqrt_of_sq_le ?_
        linarith
      nlinarith [show (4 / 5 : ℝ) *
        (1 / (1 + (135 / 100 : ℝ) ^ 2 / 2 + ((135 / 100 : ℝ) ^ 2 / 2) ^ 2 / 2 +
          ((135 / 100 : ℝ) ^ 2 / 2) ^ 3 / 6 + ((135 / 100 : ℝ) ^ 2 / 2) ^ 4 / 24)) ≤
        (1 / 10 : ℝ) * ((135 / 100 : ℝ) + 208 / 100) by norm_num]
    have hrel_err : relayPhase1RobotErr (29 / 2) 1 (1 : ℕ) 1 ≤ 1 / 10 := by
      rw [relayPhase1RobotErr_apply, fblErr_eq_gaussianQ]
      exact (ProbabilityTheory.antitone_gaussianQ harg_gt).trans hQz
    rw [relayFeasible_iff]
    exact ⟨le_rfl, le_rfl, le_rfl, by norm_num, by norm_num, hrel_err, by norm_num⟩
  · intro m₁' m₂' p₁' p₂' pᵣ' hfeas
    rw [cnomaFeasible_iff] at hfeas
    rcases hfeas with ⟨hm₁', hm₂', hsum', hp₁', hp₁₂', hpᵣ', hε_avg, hE'⟩
    have hm₁_eq : m₁' = 1 := by omega
    have hm₂_eq : m₂' = 1 := by omega
    subst hm₁_eq hm₂_eq
    simp only [Nat.cast_one, one_mul] at hε_avg hE'
    have hp_sum_lt : p₁' + p₂' < 15 := by linarith
    have hlog2_lt : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
    have hQ3_lb : (205 / 1000 : ℝ) ≤ fblErr 3 1 1 := by
      rw [fblErr_eq_gaussianQ]
      have harg_lt : fblArg 3 1 1 ≤ 72 / 100 := by
        rw [fblArg_eq_log_disp (by norm_num) (by norm_num)]
        have hsq15 : (387 / 100 : ℝ) < Real.sqrt 15 :=
          (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        have hexp_eq : 1 - Real.exp (-2 * Real.log (1 + 3)) = 15 / 16 := by
          have : Real.exp (-2 * Real.log (1 + (3 : ℝ))) = 1 / 16 := by
            rw [show (-2 : ℝ) * Real.log (1 + 3) = -((2 : ℕ) * Real.log 4) by norm_num,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
            norm_num
          rw [this]; norm_num
        have hlog4 : Real.log (1 + 3 : ℝ) - (1 / 1) * Real.log 2 = Real.log 2 := by
          have : 1 + (3 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]
          simp; ring
        rw [hexp_eq, hlog4]
        have hden : Real.sqrt (15 / 16 : ℝ) = Real.sqrt 15 / 4 := by
          rw [Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        simp only [Real.sqrt_one, one_mul]
        rw [hden, div_div_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        nlinarith
      refine (le_trans ?_ (ProbabilityTheory.antitone_gaussianQ harg_lt))
      refine gaussianQ_lower_birnbaum (by norm_num) (by norm_num) ?_
      have hs : Real.sqrt ((72 / 100 : ℝ) ^ 2 + 4) < 213 / 100 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      nlinarith [show (205 / 1000 : ℝ) * (213 / 100 + 72 / 100) ≤
        (200 / 251 : ℝ) * (1 - ((72 / 100 : ℝ) ^ 2 / 2) / 8) ^ 8 by norm_num]
    rcases le_or_gt p₁' 3 with hp₁_le3 | hp₁_gt3
    · have hp₂' : 0 < p₂' := lt_of_lt_of_le hp₁' hp₁₂'
      have hε1_lt : nomaRobotPerfectSicErr p₁' 1 1 1 < nomaAvgRobotErr p₁' p₂' 1 1 1 :=
        nomaRobotPerfectSicErr_lt_nomaAvgRobotErr hp₁' hp₂'
          (by norm_num) (by norm_num) (by norm_num)
      have hε1_ge : fblErr 3 1 1 ≤ nomaRobotPerfectSicErr p₁' 1 1 1 := by
        rw [nomaRobotPerfectSicErr_apply]
        rcases eq_or_lt_of_le hp₁_le3 with rfl | hlt
        · simp
        · exact (strictAntiOn_fblErr_snr (m := 1) (D := 1) (by norm_num) (by norm_num)
            (show (0 : ℝ) < p₁' * 1 by linarith) (by norm_num)
            (show p₁' * 1 < 3 by linarith)).le
      have havg_eq : cnomaAvgRobotErr p₁' p₂' 1 1 1 =
          nomaAvgRobotErr p₁' p₂' 1 1 1 := by rw [cnomaAvgRobotErr_apply]
      linarith
    · have hp₂'_lt12 : p₂' < 12 := by linarith
      have hγ₂₁_lt3 : nomaSicDecodeActuatorSnr p₁' p₂' 1 < 3 := by
        rw [nomaSicDecodeActuatorSnr_def, div_lt_iff₀ (by positivity)]
        linarith
      have hγ₂₁_pos : 0 < nomaSicDecodeActuatorSnr p₁' p₂' 1 := by
        rw [nomaSicDecodeActuatorSnr_def]; exact div_pos (by linarith) (by positivity)
      have hε₂₁_gt : fblErr 3 1 1 < nomaSicDecodeActuatorErr p₁' p₂' 1 1 1 := by
        rw [nomaSicDecodeActuatorErr_def]
        exact strictAntiOn_fblErr_snr (by norm_num) (by norm_num) hγ₂₁_pos (by norm_num) hγ₂₁_lt3
      have hγhat_lt1 : nomaRobotFailedSicSnr p₁' p₂' 1 < 1 := by
        rw [nomaRobotFailedSicSnr_def, div_lt_one (by linarith)]
        linarith
      have hγhat_pos : 0 < nomaRobotFailedSicSnr p₁' p₂' 1 := by
        rw [nomaRobotFailedSicSnr_def]; exact div_pos (by linarith) (by linarith)
      have hεhat_gt_half : 1 / 2 < nomaRobotFailedSicErr p₁' p₂' 1 1 1 := by
        have h1 : fblErr 1 1 1 < nomaRobotFailedSicErr p₁' p₂' 1 1 1 := by
          rw [nomaRobotFailedSicErr_def]
          exact strictAntiOn_fblErr_snr (by norm_num) (by norm_num) hγhat_pos (by norm_num)
            hγhat_lt1
        have hhalf_eq : fblErr 1 1 1 = 1 / 2 := by
          rw [fblErr_eq_gaussianQ, fblArg_eq_logb (1 : ℝ) (by norm_num) (by norm_num)]
          norm_num [ProbabilityTheory.gaussianQ_zero]
        exact hhalf_eq.symm.trans_lt h1
      have hε1_nn : 0 ≤ nomaRobotPerfectSicErr p₁' 1 1 1 *
          (1 - nomaSicDecodeActuatorErr p₁' p₂' 1 1 1) := by
        rw [nomaRobotPerfectSicErr_def, nomaSicDecodeActuatorErr_def]
        exact mul_nonneg (fblErr_pos _ _ _).le (sub_nonneg.mpr (fblErr_lt_one _ _ _).le)
      have hprod_gt : (1 / 2 : ℝ) * (205 / 1000 : ℝ) <
          nomaRobotFailedSicErr p₁' p₂' 1 1 1 *
            nomaSicDecodeActuatorErr p₁' p₂' 1 1 1 := by
        refine mul_lt_mul' hεhat_gt_half.le (lt_of_le_of_lt hQ3_lb hε₂₁_gt) (by norm_num)
          (lt_trans (by norm_num) hεhat_gt_half)
      rw [cnomaAvgRobotErr_apply, nomaAvgRobotErr_def] at hε_avg
      linarith

end Papers.arxiv_1911_13050

end
