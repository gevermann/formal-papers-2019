module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hesam Mahzoon, "Coefficient and
   Fekete-Szeg\"o problem estimates for certain subclass of analytic and bi-univalent
   functions", arXiv:1905.08600, https://arxiv.org/abs/1905.08600v1. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1905_08600.Section1

import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 3: Coefficient Estimates and Fekete–Szegö Problem for $\mathcal{M}_\Sigma(\alpha)$

Formalizes Section 3 of H. Mahzoon, *"Coefficient and Fekete-Szeg\"o problem estimates for certain
subclass of analytic and bi-univalent functions"* (`arXiv:1905.08600` / `arXiv:1905.08600v1`,
submitted 2019-05-21), under standard Lean axioms:

- Coefficient and Fekete–Szegö estimates for the bi-univalent strip subclass
  $\mathcal{M}_\Sigma(\alpha)$ (`IsClassMSigma`): both the refined (factor-of-2-corrected) upper
  bounds $|a_2| \le \sqrt{1/(2+\cos\alpha)}$ and piecewise $|a_3 - \mu a_2^2|$ bounds and the
  paper's stated bounds $|a_2| \le \sqrt{2/(2+\cos\alpha)}$ and piecewise $|a_3 - \mu a_2^2|$
  estimates.
- The third-coefficient specialization at $\mu = 0$ (`isClassMSigma_norm_a3_le` and
  `isClassMSigma_norm_a3_le_refined`).
- The limiting starlike bi-univalent class $\mathcal{M}_\Sigma(1/2)$ (`IsClassMSigmaHalf`), proved
  directly for every $f \in \mathcal{M}_\Sigma(1/2)$ via the Carathéodory characterization
  (together with the extremal witness $z / (1 - z)$, which lies in $\mathcal{M}_\Sigma(1/2)$ but in
  no $\mathcal{M}(\alpha)$ and attains $|a_2| = 1$, $|a_3| = 1$, and $|a_3 - \mu a_2^2| = |1 - \mu|$
  for $|1 - \mu| \ge 1/2$).
- Concrete genuine-carrier counterexamples on $f(z) = z / (1 - z/5) \in \mathcal{M}_\Sigma(\alpha)$
  disproving the mixed-variable subordination equation and the factor-of-2 arithmetic slip in the
  intermediate proof identities for $a_2^2$ and $a_3 - \mu a_2^2$.

## Main declarations

- `Papers.arxiv_1905_08600.isClassMSigma_proof_identities`
- `Papers.arxiv_1905_08600.isClassMSigma_norm_a2_le_refined`,
  `Papers.arxiv_1905_08600.isClassMSigma_norm_a2_le`
- `Papers.arxiv_1905_08600.isClassMSigma_feketeSzego_refined`,
  `Papers.arxiv_1905_08600.isClassMSigma_feketeSzego`
- `Papers.arxiv_1905_08600.isClassMSigma_norm_a3_le_refined`,
  `Papers.arxiv_1905_08600.isClassMSigma_norm_a3_le`
- `Papers.arxiv_1905_08600.isClassMSigmaHalf_norm_a2_le`,
  `Papers.arxiv_1905_08600.isClassMSigmaHalf_feketeSzego_refined`,
  `Papers.arxiv_1905_08600.isClassMSigmaHalf_feketeSzego`,
  `Papers.arxiv_1905_08600.isClassMSigmaHalf_norm_a3_le`,
  `Papers.arxiv_1905_08600.isClassMSigmaHalf_div_one_sub_sharp`
- `Papers.arxiv_1905_08600.erratum_no_mixed_var_subordination_witness`,
  `Papers.arxiv_1905_08600.exists_isClassMSigma_counterexample_proof_identities`

## Source correspondence

In `main.tex` (`arXiv:1905.08600v1`, Section 3):

-  (Theorem 3.1): `isClassMSigma_norm_a2_le`, `isClassMSigma_feketeSzego` (and
  refined counterparts `isClassMSigma_norm_a2_le_refined`, `isClassMSigma_feketeSzego_refined`).
- Corollary 3.1 ($\mu = 0$): `isClassMSigma_norm_a3_le`, `isClassMSigma_norm_a3_le_refined`.
- Corollary 3.2 ($\mathcal{M}_\Sigma(1/2)$): `isClassMSigmaHalf_norm_a2_le`,
  `isClassMSigmaHalf_feketeSzego`, `isClassMSigmaHalf_feketeSzego_refined`,
  `isClassMSigmaHalf_div_one_sub_sharp`.

## Formalization Notes

- Equations  and  write $v(z)$ and $l(z)$ alongside $w g'(w) / g(w)$
  (disproved for independent $w, z \in \Delta$ on $z / (1 - z / 5)$ by
  `erratum_no_mixed_var_subordination_witness`); `isClassMSigma_proof_identities` evaluates $v(w)$
  and $l(w)$ consistently in $w$.
- In the proof of , substituting `a_2 = k_1 / 2` into the correct identity
  `k_1^2 = (k_2 + l_2) / (2 * (1 + cos α / 2))` drops a factor of `1 / 2` and asserts
  `a_2^2 = (k_2 + l_2) / (2 * (2 + cos α))` instead of `(k_2 + l_2) / (4 * (2 + cos α))`,
  which likewise shifts the subsequent `a_3 - μ a_2^2` coefficient identity for `μ ≠ 1`
  (disproved on `z / (1 - z / 5)` by `exists_isClassMSigma_counterexample_proof_identities`). The
  resulting theorem and corollary inequalities remain valid, coinciding with the refined
  factor-of-2-corrected bounds on the inner `μ` interval (and on `|a₂| ≤ 1` in Corollary 3.2) while
  giving strictly larger bounds for `|a₂|` and `|a₃|` on `IsClassMSigma α` and for outer `μ`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

open Complex Real Metric Set Filter Topology

namespace Papers.arxiv_1905_08600

/-! ### Private algebraic, Taylor-coefficient, and Carathéodory helpers -/

private lemma abs_add_add_abs_sub {c x : ℝ} (hc : 0 ≤ c) :
    |c + x| + |x - c| = 2 * max c |x| := by
  rcases le_or_gt |x| c with hxc | hcx
  · obtain ⟨hx1, hx2⟩ := abs_le.mp hxc
    rw [max_eq_left hxc, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_right hcx.le]
    rcases lt_abs.mp hcx with hx | hx
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring

private lemma taylorCoeffZero_logDerivNormalized {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero (logDerivNormalized f) 0 = 1 ∧
      taylorCoeffZero (logDerivNormalized f) 1 = taylorCoeffZero f 2 ∧
      taylorCoeffZero (logDerivNormalized f) 2 =
        2 * taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 := by
  have heq : Set.EqOn (logDerivNormalized f) (mocanuOp 0 f) (Metric.ball 0 1) := fun z hz ↦ by
    rw [hf.logDerivNormalized_eq_deriv_div_dslope hz, mocanuOp_zero_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [taylorCoeffZero_congr_ball heq 0, hf.isNormalizedAnalytic.taylorCoeffZero_mocanuOp_zero 0]
  · rw [taylorCoeffZero_congr_ball heq 1, hf.isNormalizedAnalytic.taylorCoeffZero_mocanuOp_one 0]
    ring
  · rw [taylorCoeffZero_congr_ball heq 2, hf.isNormalizedAnalytic.taylorCoeffZero_mocanuOp_two 0]
    ring

private lemma taylorCoeffZero_sub_div_const {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (a c : ℂ) {n : ℕ} (hn : n ≠ 0) :
    taylorCoeffZero (fun z ↦ (F z - a) / c) n = taylorCoeffZero F n / c := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦
        (if k = 0 then (taylorCoeffZero F 0 - a) / c else taylorCoeffZero F k / c) * z ^ k)
        ((F z - a) / c) := fun z hz ↦ by
    have hs := ((hasSum_taylorCoeffZero_mul_pow hF hz).mul_left c⁻¹).sub
      (hasSum_ite_eq (0 : ℕ) (a * c⁻¹))
    have hval : c⁻¹ * F z - a * c⁻¹ = (F z - a) / c := by ring
    rw [hval] at hs
    refine hs.congr_fun fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; simp only [ite_true, pow_zero, mul_one]; ring
    · simp only [hk, ite_false, sub_zero]; ring
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n, ite_eq_right hn]

private lemma isNormalizedCaratheodory_cayley_of_isSchwarzMap {u : ℂ → ℂ} (hu : IsSchwarzMap u) :
    IsNormalizedCaratheodory (fun z ↦ (1 + u z) / (1 - u z)) ∧
      taylorCoeffZero u 1 = taylorCoeffZero (fun z ↦ (1 + u z) / (1 - u z)) 1 / 2 ∧
      taylorCoeffZero u 2 =
        (taylorCoeffZero (fun z ↦ (1 + u z) / (1 - u z)) 2 -
          taylorCoeffZero (fun z ↦ (1 + u z) / (1 - u z)) 1 ^ 2 / 2) / 2 := by
  let k : ℂ → ℂ := fun z ↦ (1 + u z) / (1 - u z)
  have hk : IsNormalizedCaratheodory k := isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨u, hu.differentiableOn, hu.map_zero, fun _ hz ↦ hu.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have hk_diff : DifferentiableOn ℂ k (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hk).1).1
  have hk0 : k 0 = 1 := (isNormalizedCaratheodory_iff.mp hk).2
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hrel : (fun z ↦ k z * (1 - u z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + u z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hlt : ‖u z‖ < 1 := (hu.norm_le_norm hz).trans_lt (mem_ball_zero_iff.mp hz)
    have h1u : 1 - u z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    dsimp only [k]
    rw [div_mul_cancel₀ _ h1u]
  have hderiv_rel : (fun z ↦ deriv k z * (1 - u z) - k z * deriv u z) =ᶠ[𝓝 (0 : ℂ)] deriv u := by
    filter_upwards [isOpen_ball.mem_nhds h0, hrel.eventuallyEq_nhds] with z hz heq
    have hkd : HasDerivAt k (deriv k z) z :=
      (hk_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hud : HasDerivAt u (deriv u z) z :=
      (hu.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hL : HasDerivAt (fun w ↦ k w * (1 - u w))
        (deriv k z * (1 - u z) + k z * -deriv u z) z := hkd.fun_mul (hud.const_sub 1)
    have hR : HasDerivAt (fun w ↦ 1 + u w) (deriv u z) z := hud.const_add 1
    linear_combination hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
  have hc1 : deriv k 0 = 2 * deriv u 0 := by
    have h := hderiv_rel.self_of_nhds
    simp only [hk0, hu.map_zero, sub_zero, mul_one, one_mul] at h
    linear_combination h
  have hc2 : iteratedDeriv 2 k 0 / 2 = 2 * (deriv u 0) ^ 2 + 2 * (iteratedDeriv 2 u 0 / 2) := by
    have hkd0 : HasDerivAt k (deriv k 0) 0 :=
      (hk_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hud0 : HasDerivAt u (deriv u 0) 0 :=
      (hu.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hk2 : HasDerivAt (deriv k) (iteratedDeriv 2 k 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hk_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hu2 : HasDerivAt (deriv u) (iteratedDeriv 2 u 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hu.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hL := (hk2.fun_mul (hud0.const_sub 1)).fun_sub (hkd0.fun_mul hu2)
    have hEq := hL.deriv.symm.trans (hderiv_rel.deriv_eq.trans hu2.deriv)
    simp only [hk0, hu.map_zero, sub_zero, mul_one, one_mul, hc1] at hEq
    linear_combination hEq / 2
  have hu1_eq : taylorCoeffZero u 1 = taylorCoeffZero k 1 / 2 := by
    rw [taylorCoeffZero_one, taylorCoeffZero_one, hc1]
    ring
  refine ⟨hk, hu1_eq, ?_⟩
  rw [taylorCoeffZero_two, taylorCoeffZero_two, taylorCoeffZero_one, hc2, hc1]
  ring

private lemma isClassM_subordinate_cayley_coeffs {α : ℝ}
    (hα : α ∈ Ico (Real.pi / 2) Real.pi) {f u k : ℂ → ℂ} (hf : IsClassM α f)
    (hu : IsSchwarzMap u)
    (heq_sub : Set.EqOn (fun z ↦ logDerivNormalized f z - 1) (mathcalB α ∘ u) (Metric.ball 0 1))
    (heq_k : Set.EqOn k (fun z ↦ (1 + u z) / (1 - u z)) (Metric.ball 0 1)) :
    IsNormalizedCaratheodory k ∧
      taylorCoeffZero f 2 = taylorCoeffZero k 1 / 2 ∧
      2 * taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 =
        (taylorCoeffZero k 2 - taylorCoeffZero k 1 ^ 2 / 2) / 2 -
          ((Real.cos α : ℂ) / 4) * taylorCoeffZero k 1 ^ 2 := by
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  have hB_diff : DifferentiableOn ℂ (mathcalB α) (Metric.ball 0 1) :=
    (isConvexAnalytic_mathcalB hsin_pos.ne').isNormalizedAnalytic.differentiableOn
  have hB12 := taylorCoeffZero_mathcalB_one_two hsin_pos.ne'
  have hcomp := taylorCoeffZero_comp_zero_one_two hB_diff hu
  have hf_sch : IsSchlicht f := hf.isSchlicht hα
  have hlog_diff : DifferentiableOn ℂ (logDerivNormalized f) (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf.isNormalizedAnalytic.differentiableOn (fun _ hz ↦ hf_sch.dslope_ne_zero hz)
  have hlog_coeff := taylorCoeffZero_logDerivNormalized hf_sch
  have hsub1 : taylorCoeffZero (fun z ↦ logDerivNormalized f z - 1) 1 = taylorCoeffZero f 2 := by
    simpa [hlog_coeff.2.1] using taylorCoeffZero_sub_div_const hlog_diff 1 1 one_ne_zero
  have hsub2 : taylorCoeffZero (fun z ↦ logDerivNormalized f z - 1) 2 =
      2 * taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 := by
    simpa [hlog_coeff.2.2] using taylorCoeffZero_sub_div_const hlog_diff 1 1 (n := 2) (by decide)
  have hcomp1 : taylorCoeffZero (fun z ↦ logDerivNormalized f z - 1) 1 = taylorCoeffZero u 1 := by
    rw [taylorCoeffZero_congr_ball heq_sub 1, hcomp.2.1, hB12.1, one_mul]
  have hcomp2 : taylorCoeffZero (fun z ↦ logDerivNormalized f z - 1) 2 =
      taylorCoeffZero u 2 - (Real.cos α : ℂ) * taylorCoeffZero u 1 ^ 2 := by
    rw [taylorCoeffZero_congr_ball heq_sub 2, hcomp.2.2, hB12.1, hB12.2, one_mul]
    ring
  obtain ⟨hk₀, hu1, hu2⟩ := isNormalizedCaratheodory_cayley_of_isSchwarzMap hu
  have hk_car : IsNormalizedCaratheodory k := by
    have hk0_car := isNormalizedCaratheodory_iff.mp hk₀
    have hk0_disc := isCaratheodoryOnDisc_iff.mp hk0_car.1
    refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
      ⟨hk0_disc.1.congr heq_k, fun z hz ↦ by rw [heq_k hz]; exact hk0_disc.2 z hz⟩,
      (heq_k (mem_ball_self one_pos)).trans hk0_car.2⟩
  have hk1 : taylorCoeffZero k 1 = taylorCoeffZero (fun z ↦ (1 + u z) / (1 - u z)) 1 :=
    taylorCoeffZero_congr_ball heq_k 1
  have hk2 : taylorCoeffZero k 2 = taylorCoeffZero (fun z ↦ (1 + u z) / (1 - u z)) 2 :=
    taylorCoeffZero_congr_ball heq_k 2
  refine ⟨hk_car, ?_, ?_⟩
  · rw [← hsub1, hcomp1, hu1, hk1]
  · rw [← hsub2, hcomp2, hu1, hu2, hk1, hk2]
    ring

private lemma isClassM_exists_isSchwarzMap_cayley {α : ℝ}
    (hα : α ∈ Ico (Real.pi / 2) Real.pi) {f : ℂ → ℂ} (hf : IsClassM α f) :
    ∃ u k : ℂ → ℂ,
      IsSchwarzMap u ∧ IsNormalizedCaratheodory k ∧
      Set.EqOn (fun z ↦ logDerivNormalized f z - 1) (mathcalB α ∘ u) (Metric.ball 0 1) ∧
      Set.EqOn k (fun z ↦ (1 + u z) / (1 - u z)) (Metric.ball 0 1) ∧
      taylorCoeffZero f 2 = taylorCoeffZero k 1 / 2 ∧
      2 * taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 =
        (taylorCoeffZero k 2 - taylorCoeffZero k 1 ^ 2 / 2) / 2 -
          ((Real.cos α : ℂ) / 4) * taylorCoeffZero k 1 ^ 2 := by
  have hsub := (isClassM_iff_isSubordinate hα hf.isNormalizedAnalytic).mp hf
  obtain ⟨u, hu, heq⟩ := isSubordinate_iff.mp hsub
  have hc := isClassM_subordinate_cayley_coeffs hα hf hu heq (fun _ _ ↦ rfl)
  exact ⟨u, fun z ↦ (1 + u z) / (1 - u z), hu, hc.1, heq, fun _ _ ↦ rfl, hc.2.1, hc.2.2⟩

private lemma isClassMSigma_of_subordinate_cayley_identities {α : ℝ}
    (hα : α ∈ Ico (Real.pi / 2) Real.pi) {f u v k l : ℂ → ℂ} (hf : IsClassMSigma α f)
    (hu : IsSchwarzMap u) (hv : IsSchwarzMap v)
    (heq_f : Set.EqOn (fun z ↦ logDerivNormalized f z - 1) (mathcalB α ∘ u) (Metric.ball 0 1))
    (heq_g : Set.EqOn (fun w ↦ logDerivNormalized (biUnivalentInv f) w - 1)
      (mathcalB α ∘ v) (Metric.ball 0 1))
    (heq_k : Set.EqOn k (fun z ↦ (1 + u z) / (1 - u z)) (Metric.ball 0 1))
    (heq_l : Set.EqOn l (fun w ↦ (1 + v w) / (1 - v w)) (Metric.ball 0 1)) :
    IsNormalizedCaratheodory k ∧ IsNormalizedCaratheodory l ∧
      taylorCoeffZero k 1 = -taylorCoeffZero l 1 ∧
      taylorCoeffZero k 1 ^ 2 =
        (taylorCoeffZero k 2 + taylorCoeffZero l 2) / (2 * (1 + (Real.cos α : ℂ) / 2)) ∧
      taylorCoeffZero f 2 ^ 2 =
        (taylorCoeffZero k 2 + taylorCoeffZero l 2) / (4 * (2 + (Real.cos α : ℂ))) ∧
      taylorCoeffZero f 3 =
        taylorCoeffZero f 2 ^ 2 + (taylorCoeffZero k 2 - taylorCoeffZero l 2) / 8 ∧
      ∀ μ : ℝ, taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 =
        (1 / 8 + (((1 - μ) / (4 * (2 + Real.cos α)) : ℝ) : ℂ)) * taylorCoeffZero k 2 +
          ((((1 - μ) / (4 * (2 + Real.cos α)) : ℝ) : ℂ) - 1 / 8) * taylorCoeffZero l 2 := by
  have hfm := (isClassMSigma_iff.mp hf).2.1
  have hgm := (isClassMSigma_iff.mp hf).2.2
  have hbi := hf.isBiUnivalent
  obtain ⟨hk, hf1, hf2⟩ := isClassM_subordinate_cayley_coeffs hα hfm hu heq_f heq_k
  obtain ⟨hl, hg1, hg2⟩ := isClassM_subordinate_cayley_coeffs hα hgm hv heq_g heq_l
  have hb2 : taylorCoeffZero (biUnivalentInv f) 2 = -taylorCoeffZero f 2 :=
    hbi.taylorCoeffZero_biUnivalentInv_two
  have hb3 : taylorCoeffZero (biUnivalentInv f) 3 =
      2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 :=
    hbi.taylorCoeffZero_biUnivalentInv_three
  rw [hb2] at hg1 hg2
  rw [hb3] at hg2
  have hk1_eq : taylorCoeffZero k 1 = 2 * taylorCoeffZero f 2 := by rw [hf1]; ring
  have hl1_eq : taylorCoeffZero l 1 = -2 * taylorCoeffZero f 2 := by
    calc taylorCoeffZero l 1 = 2 * (taylorCoeffZero l 1 / 2) := by ring
      _ = -2 * taylorCoeffZero f 2 := by rw [← hg1]; ring
  have hkl1 : taylorCoeffZero k 1 = -taylorCoeffZero l 1 := by rw [hk1_eq, hl1_eq]; ring
  have hk1_sq : taylorCoeffZero k 1 ^ 2 = 4 * taylorCoeffZero f 2 ^ 2 := by rw [hk1_eq]; ring
  have hl1_sq : taylorCoeffZero l 1 ^ 2 = 4 * taylorCoeffZero f 2 ^ 2 := by rw [hl1_eq]; ring
  have hadd := congrArg₂ (· + ·) hf2 hg2
  rw [hk1_sq, hl1_sq] at hadd
  have hsum : 4 * (2 + (Real.cos α : ℂ)) * taylorCoeffZero f 2 ^ 2 =
      taylorCoeffZero k 2 + taylorCoeffZero l 2 := by
    linear_combination 2 * hadd
  have hcos_pos : (0 : ℝ) < 2 + Real.cos α := by linarith [Real.neg_one_le_cos α]
  have hcos_ne : (2 : ℂ) + (Real.cos α : ℂ) ≠ 0 := by
    exact_mod_cast hcos_pos.ne'
  have hhalf_ne : (2 : ℂ) * (1 + (Real.cos α : ℂ) / 2) ≠ 0 := by
    rw [show (2 : ℂ) * (1 + (Real.cos α : ℂ) / 2) = 2 + (Real.cos α : ℂ) by ring]
    exact hcos_ne
  have ha2_sq : taylorCoeffZero f 2 ^ 2 =
      (taylorCoeffZero k 2 + taylorCoeffZero l 2) / (4 * (2 + (Real.cos α : ℂ))) := by
    rw [← hsum]
    field_simp [hcos_ne]
  have hk1_id : taylorCoeffZero k 1 ^ 2 =
      (taylorCoeffZero k 2 + taylorCoeffZero l 2) / (2 * (1 + (Real.cos α : ℂ) / 2)) := by
    rw [hk1_sq, ← hsum]
    field_simp [hhalf_ne, hcos_ne]
  have hsub := congrArg₂ (· - ·) hf2 hg2
  rw [hk1_sq, hl1_sq] at hsub
  have ha3_eq : taylorCoeffZero f 3 =
      taylorCoeffZero f 2 ^ 2 + (taylorCoeffZero k 2 - taylorCoeffZero l 2) / 8 := by
    linear_combination hsub / 4
  refine ⟨hk, hl, hkl1, hk1_id, ha2_sq, ha3_eq, fun μ ↦ ?_⟩
  rw [ha3_eq, show taylorCoeffZero f 2 ^ 2 + (taylorCoeffZero k 2 - taylorCoeffZero l 2) / 8 -
      (μ : ℂ) * taylorCoeffZero f 2 ^ 2 =
      (taylorCoeffZero k 2 - taylorCoeffZero l 2) / 8 +
        (1 - (μ : ℂ)) * taylorCoeffZero f 2 ^ 2 by ring, ha2_sq]
  simp only [ofReal_div, ofReal_sub, ofReal_one, ofReal_mul, ofReal_ofNat, ofReal_add]
  field_simp [hcos_ne]
  ring

private lemma isStarlikeHalf_caratheodory_coeffs {f : ℂ → ℂ} (hf : IsStarlikeOfOrder (1 / 2) f) :
    IsNormalizedCaratheodory
        (fun z ↦ (logDerivNormalized f z - (1 / 2 : ℂ)) / ((1 - 1 / 2 : ℝ) : ℂ)) ∧
      taylorCoeffZero (fun z ↦ (logDerivNormalized f z - (1 / 2 : ℂ)) / ((1 - 1 / 2 : ℝ) : ℂ)) 1 =
        2 * taylorCoeffZero f 2 ∧
      taylorCoeffZero (fun z ↦ (logDerivNormalized f z - (1 / 2 : ℂ)) / ((1 - 1 / 2 : ℝ) : ℂ)) 2 =
        2 * (2 * taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) := by
  have hp : IsNormalizedCaratheodory
      (fun z ↦ (logDerivNormalized f z - (1 / 2 : ℂ)) / ((1 - 1 / 2 : ℝ) : ℂ)) := by
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using hf.isNormalizedCaratheodory
  have hf_sch : IsSchlicht f := hf.isSchlicht (by norm_num)
  have hlog_diff : DifferentiableOn ℂ (logDerivNormalized f) (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf_sch.isNormalizedAnalytic.differentiableOn (fun _ hz ↦ hf_sch.dslope_ne_zero hz)
  have hlog_coeff := taylorCoeffZero_logDerivNormalized hf_sch
  have hhalf : ((1 - 1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  refine ⟨hp, ?_, ?_⟩
  · rw [taylorCoeffZero_sub_div_const hlog_diff (1 / 2 : ℂ) ((1 - 1 / 2 : ℝ) : ℂ) one_ne_zero,
      hlog_coeff.2.1, hhalf]
    ring
  · rw [taylorCoeffZero_sub_div_const hlog_diff (1 / 2 : ℂ) ((1 - 1 / 2 : ℝ) : ℂ) (by norm_num),
      hlog_coeff.2.2, hhalf]
    ring

private lemma norm_taylorCoeffZero_two_le_two {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    ‖taylorCoeffZero p 2‖ ≤ 2 := by
  simpa [taylorCoeffZero_two] using hp.norm_iteratedDeriv_zero_div_factorial_le (n := 2) (by decide)

private lemma taylorCoeffZero_div_one_sub_mul {c : ℂ} (hc : ‖c‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (fun z : ℂ ↦ z / (1 - c * z)) n = c ^ (n - 1) := by
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 0 else c ^ (k - 1)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (z / (1 - c * z)) := fun z hz ↦ by
    have hcz : ‖c * z‖ < 1 := by
      rw [norm_mul]
      calc ‖c‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg z)
        _ < 1 := by simpa using mem_ball_zero_iff.mp hz
    have hgeom := (hasSum_geometric_of_norm_lt_one hcz).mul_left z
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simp only [a, ite_true, zero_mul, sub_zero]
    refine hgeom.congr_fun fun m ↦ ?_
    simp only [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, mul_pow]
    ring
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n]
  simp [a, Nat.one_le_iff_ne_zero.mp hn]

/-! ### Proof identities and Theorem 3.1 estimates for $\mathcal{M}_\Sigma(\alpha)$ -/

/-- Subordination and Carathéodory coefficient identities for any `f ∈ IsClassMSigma α`
(`α ∈ [π/2, π)`), including the corrected identity `a₂² = (k₂ + l₂) / (4 * (2 + cos α))` and
Fekete–Szegö linear combination in `k₂, l₂`. -/
theorem isClassMSigma_proof_identities {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassMSigma α f) :
    ∃ u v k l : ℂ → ℂ,
      IsSchwarzMap u ∧ IsSchwarzMap v ∧
      Set.EqOn (fun z ↦ logDerivNormalized f z - 1) (mathcalB α ∘ u) (Metric.ball 0 1) ∧
      Set.EqOn (fun w ↦ logDerivNormalized (biUnivalentInv f) w - 1)
        (mathcalB α ∘ v) (Metric.ball 0 1) ∧
      IsNormalizedCaratheodory k ∧ IsNormalizedCaratheodory l ∧
      Set.EqOn k (fun z ↦ (1 + u z) / (1 - u z)) (Metric.ball 0 1) ∧
      Set.EqOn l (fun w ↦ (1 + v w) / (1 - v w)) (Metric.ball 0 1) ∧
      taylorCoeffZero k 1 = -taylorCoeffZero l 1 ∧
      taylorCoeffZero k 1 ^ 2 =
        (taylorCoeffZero k 2 + taylorCoeffZero l 2) / (2 * (1 + (Real.cos α : ℂ) / 2)) ∧
      taylorCoeffZero f 2 ^ 2 =
        (taylorCoeffZero k 2 + taylorCoeffZero l 2) / (4 * (2 + (Real.cos α : ℂ))) ∧
      taylorCoeffZero f 3 =
        taylorCoeffZero f 2 ^ 2 + (taylorCoeffZero k 2 - taylorCoeffZero l 2) / 8 ∧
      ∀ μ : ℝ, taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 =
        (1 / 8 + (((1 - μ) / (4 * (2 + Real.cos α)) : ℝ) : ℂ)) * taylorCoeffZero k 2 +
          ((((1 - μ) / (4 * (2 + Real.cos α)) : ℝ) : ℂ) - 1 / 8) * taylorCoeffZero l 2 := by
  have hfm := (isClassMSigma_iff.mp hf).2.1
  have hgm := (isClassMSigma_iff.mp hf).2.2
  obtain ⟨u, k, hu, -, heq_f, heq_k, -, -⟩ := isClassM_exists_isSchwarzMap_cayley hα hfm
  obtain ⟨v, l, hv, -, heq_g, heq_l, -, -⟩ := isClassM_exists_isSchwarzMap_cayley hα hgm
  obtain ⟨hk, hl, hkl1, hk1_id, ha2_sq, ha3_eq, hfs⟩ :=
    isClassMSigma_of_subordinate_cayley_identities hα hf hu hv heq_f heq_g heq_k heq_l
  exact ⟨u, v, k, l, hu, hv, heq_f, heq_g, hk, hl, heq_k, heq_l, hkl1, hk1_id, ha2_sq, ha3_eq, hfs⟩

/-- Refined (factor-of-2-corrected) second-coefficient estimate for `IsClassMSigma α`:
`‖taylorCoeffZero f 2‖ ≤ Real.sqrt (1 / (2 + Real.cos α))` for `α ∈ [π/2, π)`. -/
theorem isClassMSigma_norm_a2_le_refined {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassMSigma α f) :
    ‖taylorCoeffZero f 2‖ ≤ Real.sqrt (1 / (2 + Real.cos α)) := by
  obtain ⟨_, _, k, l, _, _, _, _, hk, hl, _, _, _, _, ha2_sq, _, _⟩ :=
    isClassMSigma_proof_identities hα hf
  have hcos_pos : (0 : ℝ) < 2 + Real.cos α := by linarith [Real.neg_one_le_cos α]
  have hk2 := norm_taylorCoeffZero_two_le_two hk
  have hl2 := norm_taylorCoeffZero_two_le_two hl
  have hnorm_sq : ‖taylorCoeffZero f 2‖ ^ 2 ≤ 1 / (2 + Real.cos α) := by
    rw [← norm_pow, ha2_sq, norm_div, norm_mul, Complex.norm_ofNat,
      show (2 : ℂ) + (Real.cos α : ℂ) = ((2 + Real.cos α : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg hcos_pos.le]
    have hadd : ‖taylorCoeffZero k 2 + taylorCoeffZero l 2‖ ≤ 4 :=
      (norm_add_le _ _).trans (by linarith)
    rw [div_le_div_iff₀ (by positivity) hcos_pos]
    nlinarith
  calc ‖taylorCoeffZero f 2‖ = Real.sqrt (‖taylorCoeffZero f 2‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (1 / (2 + Real.cos α)) := Real.sqrt_le_sqrt hnorm_sq

/-- Second-coefficient estimate for `IsClassMSigma α`:
`‖taylorCoeffZero f 2‖ ≤ Real.sqrt (2 / (2 + Real.cos α))` for `α ∈ [π/2, π)`. -/
theorem isClassMSigma_norm_a2_le {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassMSigma α f) :
    ‖taylorCoeffZero f 2‖ ≤ Real.sqrt (2 / (2 + Real.cos α)) := by
  have hcos_pos : (0 : ℝ) < 2 + Real.cos α := by linarith [Real.neg_one_le_cos α]
  have h12 : 1 / (2 + Real.cos α) ≤ 2 / (2 + Real.cos α) := by gcongr; norm_num
  exact (isClassMSigma_norm_a2_le_refined hα hf).trans (Real.sqrt_le_sqrt h12)

/-- Refined (factor-of-2-corrected) Fekete–Szegö inequality for `IsClassMSigma α`
(`α ∈ [π/2, π)` and `μ : ℝ`): `‖a₃ - μ a₂²‖ ≤ 1 / 2` when `|1 - μ| ≤ 1 + Real.cos α / 2` and
`‖a₃ - μ a₂²‖ ≤ |1 - μ| / (2 + Real.cos α)` when `1 + Real.cos α / 2 ≤ |1 - μ|`. -/
theorem isClassMSigma_feketeSzego_refined {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassMSigma α f) (μ : ℝ) :
    (|1 - μ| ≤ 1 + Real.cos α / 2 →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤ 1 / 2) ∧
    (1 + Real.cos α / 2 ≤ |1 - μ| →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤ |1 - μ| / (2 + Real.cos α)) := by
  obtain ⟨_, _, k, l, _, _, _, _, hk, hl, _, _, _, _, _, _, hfs⟩ :=
    isClassMSigma_proof_identities hα hf
  have hcos_pos : (0 : ℝ) < 2 + Real.cos α := by linarith [Real.neg_one_le_cos α]
  have hk2 := norm_taylorCoeffZero_two_le_two hk
  have hl2 := norm_taylorCoeffZero_two_le_two hl
  let h : ℝ := (1 - μ) / (4 * (2 + Real.cos α))
  have hbound : ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
      max (1 / 2) (|1 - μ| / (2 + Real.cos α)) := by
    rw [hfs μ]
    have htri : ‖(1 / 8 + (h : ℂ)) * taylorCoeffZero k 2 +
          ((h : ℂ) - 1 / 8) * taylorCoeffZero l 2‖ ≤
        |1 / 8 + h| * 2 + |h - 1 / 8| * 2 := by
      have hc1 : (1 / 8 + (h : ℂ)) = ((1 / 8 + h : ℝ) : ℂ) := by push_cast; ring
      have hc2 : ((h : ℂ) - 1 / 8) = ((h - 1 / 8 : ℝ) : ℂ) := by push_cast; ring
      calc ‖(1 / 8 + (h : ℂ)) * taylorCoeffZero k 2 +
              ((h : ℂ) - 1 / 8) * taylorCoeffZero l 2‖
          ≤ ‖((1 / 8 + h : ℝ) : ℂ) * taylorCoeffZero k 2‖ +
              ‖((h - 1 / 8 : ℝ) : ℂ) * taylorCoeffZero l 2‖ := by
            rw [← hc1, ← hc2]; exact norm_add_le _ _
        _ = |1 / 8 + h| * ‖taylorCoeffZero k 2‖ + |h - 1 / 8| * ‖taylorCoeffZero l 2‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |1 / 8 + h| * 2 + |h - 1 / 8| * 2 := by gcongr
    have hsum : |1 / 8 + h| * 2 + |h - 1 / 8| * 2 = 4 * max (1 / 8) |h| := by
      rw [← add_mul, abs_add_add_abs_sub (by norm_num : (0 : ℝ) ≤ 1 / 8)]; ring
    have h4 : 4 * max (1 / 8) |h| = max (1 / 2) (|1 - μ| / (2 + Real.cos α)) := by
      have habs : 4 * |h| = |1 - μ| / (2 + Real.cos α) := by
        dsimp only [h]
        rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (2 + Real.cos α))]
        field_simp [hcos_pos.ne']
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), habs]
      norm_num
    exact htri.trans_eq (hsum.trans h4)
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · have hdiv : |1 - μ| / (2 + Real.cos α) ≤ 1 / 2 := by
      rw [div_le_iff₀ hcos_pos]; linarith
    exact hbound.trans (max_le le_rfl hdiv)
  · have hdiv : 1 / 2 ≤ |1 - μ| / (2 + Real.cos α) := by
      rw [le_div_iff₀ hcos_pos]; linarith
    exact hbound.trans (max_le hdiv le_rfl)

/-- Fekete–Szegö inequality for `IsClassMSigma α` (`α ∈ [π/2, π)` and `μ : ℝ`):
`‖a₃ - μ a₂²‖ ≤ 1 / 2` when `|1 - μ| ≤ (1 + Real.cos α / 2) / 2` and
`‖a₃ - μ a₂²‖ ≤ |1 - μ| / (1 + Real.cos α / 2)` when `(1 + Real.cos α / 2) / 2 ≤ |1 - μ|`. -/
theorem isClassMSigma_feketeSzego {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassMSigma α f) (μ : ℝ) :
    (|1 - μ| ≤ (1 + Real.cos α / 2) / 2 →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤ 1 / 2) ∧
    ((1 + Real.cos α / 2) / 2 ≤ |1 - μ| →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
        |1 - μ| / (1 + Real.cos α / 2)) := by
  have href := isClassMSigma_feketeSzego_refined hα hf μ
  have hB_pos : (0 : ℝ) < 1 + Real.cos α / 2 := by linarith [Real.neg_one_le_cos α]
  refine ⟨fun hle ↦ href.1 (by linarith), fun hge ↦ ?_⟩
  rcases le_or_gt |1 - μ| (1 + Real.cos α / 2) with hle | hgt
  · calc ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖
        ≤ 1 / 2 := href.1 hle
      _ ≤ |1 - μ| / (1 + Real.cos α / 2) := by rw [le_div_iff₀ hB_pos]; linarith
  · calc ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖
        ≤ |1 - μ| / (2 + Real.cos α) := href.2 hgt.le
      _ ≤ |1 - μ| / (1 + Real.cos α / 2) := by
          rw [div_le_div_iff₀ (by linarith) hB_pos]
          nlinarith [abs_nonneg (1 - μ)]

/-! ### Corollary 3.1: Third-coefficient estimate ($\mu = 0$) -/

/-- Refined (factor-of-2-corrected) third-coefficient bound for `IsClassMSigma α`:
`‖taylorCoeffZero f 3‖ ≤ 1 / (2 + Real.cos α)` for `α ∈ [π/2, π)`. -/
theorem isClassMSigma_norm_a3_le_refined {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassMSigma α f) :
    ‖taylorCoeffZero f 3‖ ≤ 1 / (2 + Real.cos α) := by
  have hcos_nonpos : Real.cos α ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hα.1 (by linarith [hα.2, Real.pi_pos])
  have h0 := (isClassMSigma_feketeSzego_refined hα hf 0).2 (by norm_num; linarith)
  simpa using h0

/-- Third-coefficient bound for `IsClassMSigma α`:
`‖taylorCoeffZero f 3‖ ≤ 1 / (1 + Real.cos α / 2)` for `α ∈ [π/2, π)`. -/
theorem isClassMSigma_norm_a3_le {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassMSigma α f) :
    ‖taylorCoeffZero f 3‖ ≤ 1 / (1 + Real.cos α / 2) := by
  have hB_le : (1 + Real.cos α / 2) / 2 ≤ |1 - (0 : ℝ)| := by
    norm_num
    linarith [Real.cos_le_one α]
  simpa using (isClassMSigma_feketeSzego hα hf 0).2 hB_le

/-! ### Corollary 3.2: Limiting class $\mathcal{M}_\Sigma(1/2)$ and extremal witness -/

/-- Second-coefficient bound for `IsClassMSigmaHalf`: `‖taylorCoeffZero f 2‖ ≤ 1`. -/
theorem isClassMSigmaHalf_norm_a2_le {f : ℂ → ℂ} (hf : IsClassMSigmaHalf f) :
    ‖taylorCoeffZero f 2‖ ≤ 1 := by
  obtain ⟨hbi, hsf, hsg⟩ := isClassMSigmaHalf_iff.mp hf
  obtain ⟨hp, _, hp2⟩ := isStarlikeHalf_caratheodory_coeffs hsf
  obtain ⟨hq, _, hq2⟩ := isStarlikeHalf_caratheodory_coeffs hsg
  rw [hbi.taylorCoeffZero_biUnivalentInv_two, hbi.taylorCoeffZero_biUnivalentInv_three] at hq2
  have ha2_sq : taylorCoeffZero f 2 ^ 2 =
      (taylorCoeffZero
          (fun z ↦ (logDerivNormalized f z - 1 / 2) / ((1 - 1 / 2 : ℝ) : ℂ)) 2 +
        taylorCoeffZero
          (fun w ↦ (logDerivNormalized (biUnivalentInv f) w - 1 / 2) / ((1 - 1 / 2 : ℝ) : ℂ))
          2) / 4 := by
    linear_combination (-hp2 - hq2) / 4
  have hnorm_sq : ‖taylorCoeffZero f 2‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, ha2_sq, norm_div, Complex.norm_ofNat]
    have hp_bnd := norm_taylorCoeffZero_two_le_two hp
    have hq_bnd := norm_taylorCoeffZero_two_le_two hq
    have hadd : ‖taylorCoeffZero
          (fun z ↦ (logDerivNormalized f z - 1 / 2) / ((1 - 1 / 2 : ℝ) : ℂ)) 2 +
        taylorCoeffZero
          (fun w ↦ (logDerivNormalized (biUnivalentInv f) w - 1 / 2) / ((1 - 1 / 2 : ℝ) : ℂ))
          2‖ ≤ 4 :=
      (norm_add_le _ _).trans (by linarith)
    linarith
  nlinarith [norm_nonneg (taylorCoeffZero f 2)]

/-- Refined (factor-of-2-corrected) Fekete–Szegö inequality for `IsClassMSigmaHalf`: for every
`μ : ℝ`, `‖a₃ - μ a₂²‖ ≤ 1 / 2` when `|1 - μ| ≤ 1 / 2` and `‖a₃ - μ a₂²‖ ≤ |1 - μ|` when
`1 / 2 ≤ |1 - μ|`. -/
theorem isClassMSigmaHalf_feketeSzego_refined {f : ℂ → ℂ} (hf : IsClassMSigmaHalf f) (μ : ℝ) :
    (|1 - μ| ≤ 1 / 2 → ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤ 1 / 2) ∧
    (1 / 2 ≤ |1 - μ| → ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤ |1 - μ|) := by
  obtain ⟨hbi, hsf, hsg⟩ := isClassMSigmaHalf_iff.mp hf
  obtain ⟨hp, _, hp2⟩ := isStarlikeHalf_caratheodory_coeffs hsf
  obtain ⟨hq, _, hq2⟩ := isStarlikeHalf_caratheodory_coeffs hsg
  rw [hbi.taylorCoeffZero_biUnivalentInv_two, hbi.taylorCoeffZero_biUnivalentInv_three] at hq2
  let p₂ := taylorCoeffZero
    (fun z ↦ (logDerivNormalized f z - 1 / 2) / ((1 - 1 / 2 : ℝ) : ℂ)) 2
  let q₂ := taylorCoeffZero
    (fun w ↦ (logDerivNormalized (biUnivalentInv f) w - 1 / 2) / ((1 - 1 / 2 : ℝ) : ℂ)) 2
  change p₂ = 2 * (2 * taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) at hp2
  change q₂ = 2 * (2 * (2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3) -
    (-taylorCoeffZero f 2) ^ 2) at hq2
  let h : ℝ := (1 - μ) / 4
  have hlin : taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 =
      (1 / 8 + (h : ℂ)) * p₂ + ((h : ℂ) - 1 / 8) * q₂ := by
    have ha2_sq : taylorCoeffZero f 2 ^ 2 = (p₂ + q₂) / 4 := by
      linear_combination (-hp2 - hq2) / 4
    have ha3_diff : taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 = (p₂ - q₂) / 8 := by
      linear_combination (-hp2 + hq2) / 8
    have hrew : taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 =
        (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) +
          (1 - (μ : ℂ)) * taylorCoeffZero f 2 ^ 2 := by ring
    rw [hrew, ha3_diff, ha2_sq]
    dsimp only [h]
    push_cast
    ring
  have hp_bnd : ‖p₂‖ ≤ 2 := norm_taylorCoeffZero_two_le_two hp
  have hq_bnd : ‖q₂‖ ≤ 2 := norm_taylorCoeffZero_two_le_two hq
  have hbound : ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
      max (1 / 2) |1 - μ| := by
    rw [hlin]
    have hc1 : (1 / 8 + (h : ℂ)) = ((1 / 8 + h : ℝ) : ℂ) := by push_cast; ring
    have hc2 : ((h : ℂ) - 1 / 8) = ((h - 1 / 8 : ℝ) : ℂ) := by push_cast; ring
    calc ‖(1 / 8 + (h : ℂ)) * p₂ + ((h : ℂ) - 1 / 8) * q₂‖
        ≤ ‖((1 / 8 + h : ℝ) : ℂ) * p₂‖ + ‖((h - 1 / 8 : ℝ) : ℂ) * q₂‖ := by
          rw [← hc1, ← hc2]; exact norm_add_le _ _
      _ = |1 / 8 + h| * ‖p₂‖ + |h - 1 / 8| * ‖q₂‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |1 / 8 + h| * 2 + |h - 1 / 8| * 2 := by gcongr
      _ = 4 * max (1 / 8) |h| := by
          rw [← add_mul, abs_add_add_abs_sub (by norm_num : (0 : ℝ) ≤ 1 / 8)]; ring
      _ = max (1 / 2) |1 - μ| := by
          have habs : 4 * |h| = |1 - μ| := by
            dsimp only [h]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
          rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), habs]
          norm_num
  exact ⟨fun hle ↦ hbound.trans (max_le le_rfl hle), fun hge ↦ hbound.trans (max_le hge le_rfl)⟩

/-- Fekete–Szegö inequality for `IsClassMSigmaHalf`: for every `μ : ℝ`,
`‖a₃ - μ a₂²‖ ≤ 1 / 2` when `|1 - μ| ≤ 1 / 4` and `‖a₃ - μ a₂²‖ ≤ 2 * |1 - μ|` when
`1 / 4 ≤ |1 - μ|`. -/
theorem isClassMSigmaHalf_feketeSzego {f : ℂ → ℂ} (hf : IsClassMSigmaHalf f) (μ : ℝ) :
    (|1 - μ| ≤ 1 / 4 → ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤ 1 / 2) ∧
    (1 / 4 ≤ |1 - μ| →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤ 2 * |1 - μ|) := by
  have href := isClassMSigmaHalf_feketeSzego_refined hf μ
  refine ⟨fun hle ↦ href.1 (by linarith), fun hge ↦ ?_⟩
  rcases le_or_gt |1 - μ| (1 / 2) with hle | hgt
  · exact (href.1 hle).trans (by linarith)
  · exact (href.2 hgt.le).trans (by linarith [abs_nonneg (1 - μ)])

/-- Third-coefficient bound for `IsClassMSigmaHalf`: `‖taylorCoeffZero f 3‖ ≤ 1`. -/
theorem isClassMSigmaHalf_norm_a3_le {f : ℂ → ℂ} (hf : IsClassMSigmaHalf f) :
    ‖taylorCoeffZero f 3‖ ≤ 1 := by
  simpa using (isClassMSigmaHalf_feketeSzego_refined hf 0).2 (by norm_num)

/-- Extremal membership: `z ↦ z / (1 - z)` belongs to `IsClassMSigmaHalf`. -/
theorem isClassMSigmaHalf_div_one_sub : IsClassMSigmaHalf (fun z : ℂ ↦ z / (1 - z)) := by
  have hstar_aux : ∀ d : ℂ, ‖d‖ ≤ 1 →
      IsStarlikeOfOrder (1 / 2) (fun z : ℂ ↦ z / (1 - d * z)) := fun d hd ↦ by
    have h1d : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - d * z ≠ 0 := fun z hz ↦ by
      have hdz : ‖d * z‖ < 1 := by
        rw [norm_mul]
        calc ‖d‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg z)
          _ < 1 := by simpa using mem_ball_zero_iff.mp hz
      exact (isUnit_one_sub_of_norm_lt_one hdz).ne_zero
    have hder : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt (fun w : ℂ ↦ w / (1 - d * w)) (1 / (1 - d * z) ^ 2) z := fun z hz ↦ by
      have hden : HasDerivAt (fun w : ℂ ↦ 1 - d * w) (-d) z := by
        simpa using ((hasDerivAt_id' z).const_mul d).const_sub (1 : ℂ)
      exact ((hasDerivAt_id' z).fun_div hden (h1d z hz)).congr_deriv
        (by field_simp [h1d z hz]; ring)
    have hnorm : IsNormalizedAnalytic (fun z : ℂ ↦ z / (1 - d * z)) :=
      isNormalizedAnalytic_iff.mpr
        ⟨fun z hz ↦ (hder z hz).differentiableAt.differentiableWithinAt, by simp,
          by simpa using (hder 0 (mem_ball_self one_pos)).deriv⟩
    refine hnorm.isStarlikeOfOrder_of_re_mul_deriv_div_gt (by norm_num) fun z hz hz0 _ ↦ ?_
    have hlog : z * deriv (fun w : ℂ ↦ w / (1 - d * w)) z / (z / (1 - d * z)) =
        (1 - d * z)⁻¹ := by
      rw [(hder z hz).deriv]
      field_simp [hz0, h1d z hz]
    rw [hlog]
    exact Complex.one_half_lt_re_inv_one_sub (by
      rw [mem_ball_zero_iff, norm_mul]
      calc ‖d‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg z)
        _ < 1 := by simpa using mem_ball_zero_iff.mp hz)
  have hfS : IsStarlikeOfOrder (1 / 2) (fun z : ℂ ↦ z / (1 - z)) :=
    (hstar_aux 1 (by norm_num)).congr fun _ _ ↦ by simp
  have hgS : IsStarlikeOfOrder (1 / 2) (fun w : ℂ ↦ w / (1 + w)) :=
    (hstar_aux (-1) (by norm_num)).congr fun _ _ ↦ by simp [sub_eq_add_neg]
  have hinv : IsLocalInverseAtZero (fun z : ℂ ↦ z / (1 - z)) (fun w : ℂ ↦ w / (1 + w)) := by
    simpa only [one_mul] using isLocalInverseAtZero_div_one_add_mul 1
  exact isClassMSigmaHalf_iff_exists_localInverse.mpr
    ⟨hfS.isSchlicht (by norm_num), hfS, fun w ↦ w / (1 + w), hgS.isSchlicht (by norm_num),
      hinv, hgS⟩

/-- Sharpness witness for `IsClassMSigmaHalf`: `z ↦ z / (1 - z)` belongs to `IsClassMSigmaHalf`,
attains `‖a₂‖ = 1` and `‖a₃‖ = 1`, and satisfies `‖a₃ - μ a₂²‖ = |1 - μ|` for every `μ : ℝ`. -/
theorem isClassMSigmaHalf_div_one_sub_sharp :
    IsClassMSigmaHalf (fun z : ℂ ↦ z / (1 - z)) ∧
      ‖taylorCoeffZero (fun z : ℂ ↦ z / (1 - z)) 2‖ = 1 ∧
      ‖taylorCoeffZero (fun z : ℂ ↦ z / (1 - z)) 3‖ = 1 ∧
      ∀ μ : ℝ,
        ‖taylorCoeffZero (fun z : ℂ ↦ z / (1 - z)) 3 -
          (μ : ℂ) * taylorCoeffZero (fun z : ℂ ↦ z / (1 - z)) 2 ^ 2‖ = |1 - μ| := by
  have hc2 : taylorCoeffZero (fun z : ℂ ↦ z / (1 - z)) 2 = 1 := by
    simpa using taylorCoeffZero_div_one_sub_mul (c := (1 : ℂ)) (by norm_num) (n := 2) (by norm_num)
  have hc3 : taylorCoeffZero (fun z : ℂ ↦ z / (1 - z)) 3 = 1 := by
    simpa using taylorCoeffZero_div_one_sub_mul (c := (1 : ℂ)) (by norm_num) (n := 3) (by norm_num)
  refine ⟨isClassMSigmaHalf_div_one_sub, by simp [hc2], by simp [hc3], fun μ ↦ ?_⟩
  rw [hc2, hc3]
  have hrew : (1 : ℂ) - (μ : ℂ) * 1 ^ 2 = ((1 - μ : ℝ) : ℂ) := by push_cast; ring
  rw [hrew, Complex.norm_real, Real.norm_eq_abs]

/-- Separation from `IsClassM α`: for every `α ∈ [π/2, π)`, the extremal function
`z ↦ z / (1 - z)` does not belong to `IsClassM α`. -/
theorem not_isClassM_div_one_sub {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) :
    ¬ IsClassM α (fun z : ℂ ↦ z / (1 - z)) := by
  intro hfM
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  have hα_pos : 0 < α := by linarith [hα.1, Real.pi_pos]
  let M : ℝ := 2 + α / (2 * Real.sin α)
  have hM_gt : 1 < M := by dsimp [M]; linarith [show 0 < α / (2 * Real.sin α) by positivity]
  let r : ℝ := 1 - M⁻¹
  have hr_pos : 0 < r := by dsimp [r]; linarith [inv_lt_one_of_one_lt₀ hM_gt]
  have hr_lt : r < 1 := by
    have : 0 < M⁻¹ := inv_pos.mpr (by linarith)
    dsimp [r]; linarith
  have hz_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
  have h1r_ne : 1 - (r : ℂ) ≠ 0 := by
    have : 1 - r ≠ 0 := by linarith
    exact_mod_cast this
  have hder : HasDerivAt (fun w : ℂ ↦ w / (1 - w)) (1 / (1 - (r : ℂ)) ^ 2) (r : ℂ) := by
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) (r : ℂ) := by
      simpa using (hasDerivAt_id' (r : ℂ)).const_sub (1 : ℂ)
    exact ((hasDerivAt_id' (r : ℂ)).fun_div hden h1r_ne).congr_deriv
      (by field_simp [h1r_ne]; ring)
  have hfr_ne : (r : ℂ) / (1 - (r : ℂ)) ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hr_pos.ne') h1r_ne
  have hub := (hfM.2 (r : ℂ) hz_mem (ofReal_ne_zero.mpr hr_pos.ne') hfr_ne).2
  have hlog : (r : ℂ) * deriv (fun w : ℂ ↦ w / (1 - w)) (r : ℂ) / ((r : ℂ) / (1 - (r : ℂ))) =
      (M : ℂ) := by
    rw [hder.deriv]
    have h1r_eq : 1 - (r : ℂ) = (M : ℂ)⁻¹ := by dsimp [r]; push_cast; ring
    have hM_ne : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    rw [h1r_eq]
    field_simp [ofReal_ne_zero.mpr hr_pos.ne', hM_ne]
  rw [hlog, ofReal_re] at hub
  dsimp [M] at hub
  linarith

/-! ### Genuine-carrier counterexamples to the proof's intermediate identities -/

/-- Disproof of the mixed-variable subordination equation `logDerivNormalized g w =
1 + mathcalB α (v z)` (`w, z ∈ Metric.ball 0 1` independent) on the genuine witness
`f(z) = z / (1 - z / 5) ∈ IsClassMSigma α`: setting `z = 0` forces `logDerivNormalized g` to be
constant `1`, contradicting `a₂(g) = -1 / 5 ≠ 0`. -/
theorem erratum_no_mixed_var_subordination_witness {α : ℝ}
    (hα : α ∈ Ico (Real.pi / 2) Real.pi) :
    ∃ f : ℂ → ℂ, IsClassMSigma α f ∧
      ¬ ∃ v : ℂ → ℂ, v 0 = 0 ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ z ∈ Metric.ball (0 : ℂ) 1,
          logDerivNormalized (biUnivalentInv f) w = 1 + mathcalB α (v z) := by
  let f : ℂ → ℂ := fun z ↦ z / (1 - (1 / 5 : ℂ) * z)
  have hf : IsClassMSigma α f := isClassMSigma_div_one_sub_mul hα (by norm_num)
  refine ⟨f, hf, ?_⟩
  rintro ⟨v, hv0, hmixed⟩
  have heq : Set.EqOn (logDerivNormalized (biUnivalentInv f)) (fun _ ↦ (1 : ℂ))
      (Metric.ball 0 1) := fun w hw ↦ by
    have h0 := hmixed w hw 0 (mem_ball_self one_pos)
    rwa [hv0, mathcalB_zero α, add_zero] at h0
  have hc1 := taylorCoeffZero_congr_ball heq 1
  have hlog1 := (taylorCoeffZero_logDerivNormalized hf.1.isSchlicht_biUnivalentInv).2.1
  have hb2 := hf.1.taylorCoeffZero_biUnivalentInv_two
  have ha2 : taylorCoeffZero f 2 = 1 / 5 := by
    simpa [f] using taylorCoeffZero_div_one_sub_mul (c := (1 / 5 : ℂ)) (by norm_num) (n := 2)
      (by norm_num)
  have hconst1 : taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) 1 = 0 := by
    simp [taylorCoeffZero_def, iteratedDeriv_const]
  rw [hlog1, hb2, ha2, hconst1] at hc1
  norm_num at hc1

/-- Genuine-carrier counterexample to the intermediate `a₂²` and `a₃ - μ a₂²` proof identities:
for every `α ∈ [π/2, π)`, `f(z) = z / (1 - z/5)` belongs to `IsClassMSigma α`, admits the
subordination and Carathéodory witnesses `u, v, k, l`, and for every choice of such witnesses
violates both `a₂² = (k₂ + l₂) / (2 * (2 + cos α))` and the corresponding `ħ(μ)` expansion
whenever `μ ≠ 1`. -/
theorem exists_isClassMSigma_counterexample_proof_identities {α : ℝ}
    (hα : α ∈ Ico (Real.pi / 2) Real.pi) :
    ∃ f : ℂ → ℂ, IsClassMSigma α f ∧
      (∃ u v k l : ℂ → ℂ,
        IsSchwarzMap u ∧ IsSchwarzMap v ∧
        Set.EqOn (fun z ↦ logDerivNormalized f z - 1) (mathcalB α ∘ u) (Metric.ball 0 1) ∧
        Set.EqOn (fun w ↦ logDerivNormalized (biUnivalentInv f) w - 1)
          (mathcalB α ∘ v) (Metric.ball 0 1) ∧
        IsNormalizedCaratheodory k ∧ IsNormalizedCaratheodory l ∧
        Set.EqOn k (fun z ↦ (1 + u z) / (1 - u z)) (Metric.ball 0 1) ∧
        Set.EqOn l (fun w ↦ (1 + v w) / (1 - v w)) (Metric.ball 0 1)) ∧
      (∀ u v k l : ℂ → ℂ,
        IsSchwarzMap u → IsSchwarzMap v →
        Set.EqOn (fun z ↦ logDerivNormalized f z - 1) (mathcalB α ∘ u) (Metric.ball 0 1) →
        Set.EqOn (fun w ↦ logDerivNormalized (biUnivalentInv f) w - 1)
          (mathcalB α ∘ v) (Metric.ball 0 1) →
        Set.EqOn k (fun z ↦ (1 + u z) / (1 - u z)) (Metric.ball 0 1) →
        Set.EqOn l (fun w ↦ (1 + v w) / (1 - v w)) (Metric.ball 0 1) →
        taylorCoeffZero f 2 ^ 2 ≠
          (taylorCoeffZero k 2 + taylorCoeffZero l 2) / (2 * (2 + (Real.cos α : ℂ))) ∧
        ∀ μ : ℝ, μ ≠ 1 →
          taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 ≠
            (1 / 8 + (((1 - μ) / (2 * (2 + Real.cos α)) : ℝ) : ℂ)) * taylorCoeffZero k 2 +
              ((((1 - μ) / (2 * (2 + Real.cos α)) : ℝ) : ℂ) - 1 / 8) *
                taylorCoeffZero l 2) := by
  let f : ℂ → ℂ := fun z ↦ z / (1 - (1 / 5 : ℂ) * z)
  have hf : IsClassMSigma α f := isClassMSigma_div_one_sub_mul hα (by norm_num)
  have ha2 : taylorCoeffZero f 2 = 1 / 5 := by
    simpa [f] using taylorCoeffZero_div_one_sub_mul (c := (1 / 5 : ℂ)) (by norm_num) (n := 2)
      (by norm_num)
  have ha2_sq_ne : taylorCoeffZero f 2 ^ 2 ≠ 0 := by rw [ha2]; norm_num
  obtain ⟨u, v, k, l, hu, hv, heq_f, heq_g, hk, hl, heq_k, heq_l, _, _, _, _, _⟩ :=
    isClassMSigma_proof_identities hα hf
  refine ⟨f, hf, ⟨u, v, k, l, hu, hv, heq_f, heq_g, hk, hl, heq_k, heq_l⟩,
    fun u' v' k' l' hu' hv' heq_f' heq_g' heq_k' heq_l' ↦ ?_⟩
  obtain ⟨_, _, _, _, ha2_sq, ha3_eq, _⟩ :=
    isClassMSigma_of_subordinate_cayley_identities hα hf hu' hv' heq_f' heq_g' heq_k' heq_l'
  have hcos_pos : (0 : ℝ) < 2 + Real.cos α := by linarith [Real.neg_one_le_cos α]
  have hcos_ne : (2 : ℂ) + (Real.cos α : ℂ) ≠ 0 := by exact_mod_cast hcos_pos.ne'
  have h2_eq : (taylorCoeffZero k' 2 + taylorCoeffZero l' 2) / (2 * (2 + (Real.cos α : ℂ))) =
      2 * taylorCoeffZero f 2 ^ 2 := by
    rw [ha2_sq]
    field_simp [hcos_ne]
    ring
  refine ⟨fun hEq ↦ ?_, fun μ hμ hEq ↦ ?_⟩
  · rw [h2_eq] at hEq
    exact ha2_sq_ne (by linear_combination -hEq)
  · have hsum_k2 : taylorCoeffZero k' 2 + taylorCoeffZero l' 2 =
        4 * (2 + (Real.cos α : ℂ)) * taylorCoeffZero f 2 ^ 2 := by
      rw [ha2_sq]; field_simp [hcos_ne]
    have hdiff_k2 : taylorCoeffZero k' 2 - taylorCoeffZero l' 2 =
        8 * (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) := by
      linear_combination -8 * ha3_eq
    have hRHS : (1 / 8 + (((1 - μ) / (2 * (2 + Real.cos α)) : ℝ) : ℂ)) * taylorCoeffZero k' 2 +
          ((((1 - μ) / (2 * (2 + Real.cos α)) : ℝ) : ℂ) - 1 / 8) * taylorCoeffZero l' 2 =
        (taylorCoeffZero k' 2 - taylorCoeffZero l' 2) / 8 +
          (((1 - μ) / (2 * (2 + Real.cos α)) : ℝ) : ℂ) *
            (taylorCoeffZero k' 2 + taylorCoeffZero l' 2) := by ring
    rw [hRHS, hdiff_k2, hsum_k2] at hEq
    have hsimp : 8 * (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) / 8 +
          (((1 - μ) / (2 * (2 + Real.cos α)) : ℝ) : ℂ) *
            (4 * (2 + (Real.cos α : ℂ)) * taylorCoeffZero f 2 ^ 2) =
        taylorCoeffZero f 3 + (1 - 2 * (μ : ℂ)) * taylorCoeffZero f 2 ^ 2 := by
      simp only [ofReal_div, ofReal_sub, ofReal_one, ofReal_mul, ofReal_ofNat, ofReal_add]
      field_simp [hcos_ne]
      ring
    rw [hsimp] at hEq
    have hprod : (1 - (μ : ℂ)) * taylorCoeffZero f 2 ^ 2 = 0 := by linear_combination -hEq
    have h1μ : (1 - (μ : ℂ)) ≠ 0 := by
      intro h0
      exact hμ (by exact_mod_cast sub_eq_zero.mp h0 |>.symm)
    exact (mul_eq_zero.mp hprod).elim h1μ ha2_sq_ne

end Papers.arxiv_1905_08600
