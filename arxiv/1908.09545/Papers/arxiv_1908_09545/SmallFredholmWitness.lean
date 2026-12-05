module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1908_09545.PicardExistence
public import Papers.arxiv_1908_09545.SmallFredholmDependence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

/-!
# Intended-Domain Witness Strictly Outside the Picard Contraction Regime

Non-vacuity and regime-separation witness for Section 6–7 of Pallavi U. Shikhare, Kishor D. Kucche,
and J. Vanterler da C. Sousa, *On the Nonlinear Impulsive Volterra–Fredholm Integrodifferential
Equations* (`main.tex`, lines 611–658):

- `exists_nondegenerate_vfiide_beyond_picard_contraction`: constructs a nontrivial contraction
  semigroup `S(t) = exp (-t • id)` on `ℝ` and a nonlinear impulsive Volterra–Fredholm system
  (`b = 1`, `n = 1`, `τ 0 = 1/2`, `L_G = 1/4`, `L_F₁ = 1`, `L_F₂ = 1/100`, `L_I 0 = 2`) for which
  `1 < vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I` for **every** Bielecki weight `γ > 0`, while
  `vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ < 1` holds, verifying all hypotheses and
  conclusions of the repaired `ε`-approximate data dependence theorem and mild-solution uniqueness.

## Main declarations

- `Papers.arxiv_1908_09545.exists_nondegenerate_vfiide_beyond_picard_contraction`

## Source correspondence

- Section 6, Remark 6.3(i)–(ii) & Section 7 (lines 611–658):
  `exists_nondegenerate_vfiide_beyond_picard_contraction`.
-/

public section

namespace Papers.arxiv_1908_09545

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

section NonVacuityWitness

/-- **Non-degenerate VFIIDE strictly outside the Picard contraction regime.**
On `X = ℝ` with nontrivial contraction semigroup `S(t) = exp (-t • id)` (`b = 1`, `n = 1`,
`τ 0 = 1/2`, `M = 1`, `L_G = 1/4`, `L_F₁ = 1`, `L_F₂ = 1/100`, `L_I 0 = 2`), the Picard
contraction constant exceeds `2 > 1` for every `γ > 0`, yet `vfiideFredholmSmallness < 1` holds.
Thus both the repaired `ε`-approximate data dependence theorem (with concrete jumping
approximate solutions) and mild-solution uniqueness hold strictly outside the Picard contraction
regime. -/
theorem exists_nondegenerate_vfiide_beyond_picard_contraction :
    ∃ (S : StronglyContinuousSemigroup ℝ) (b : ℝ) (n : ℕ) (τ : Fin n → ℝ)
      (G : ℝ → ℝ → ℝ → ℝ → ℝ) (F₁ F₂ : ℝ → ℝ → ℝ → ℝ) (I : Fin n → ℝ → ℝ)
      (M L_G L_F₁ L_F₂ : ℝ) (L_I : Fin n → ℝ),
      S.realOperator 1 ≠ ContinuousLinearMap.id ℝ ℝ ∧
      0 < b ∧ 0 < n ∧ StrictMono τ ∧ (∀ k : Fin n, 0 < τ k ∧ τ k < b) ∧
      0 < M ∧ (∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M) ∧
      0 < L_G ∧ 0 < L_F₁ ∧ 0 < L_F₂ ∧ (∀ k : Fin n, 0 < L_I k) ∧
      (∀ γ : ℝ, 0 < γ → 1 < vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I) ∧
      vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ < 1 ∧
      (∃ (w₁ w₂ : ℝ → ℝ) (w₀₁ w₀₂ ε₁ ε₂ : ℝ)
        (hw₁ : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀₁ ε₁ w₁)
        (hw₂ : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀₂ ε₂ w₂),
        0 ≤ ε₁ ∧ 0 ≤ ε₂ ∧ w₀₁ ≠ w₀₂ ∧ IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀₁ w₁ ∧
        (∀ γ : ℝ, 0 ≤ γ →
          let E_b := (∏ k : Fin n, (1 + M * L_I k)) *
            Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2))
          ‖hw₁.toImpulsivePB γ - hw₂.toImpulsivePB γ‖ ≤
            ((ε₁ + ε₂) * M * b + M * ‖w₀₁ - w₀₂‖) *
              (1 + M * L_G * L_F₂ * b ^ 2 * E_b /
                (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ)) * E_b)) ∧
      (∀ (w₀ : ℝ) (w₁ w₂ : ℝ → ℝ),
        IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w₁ →
        IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w₂ → Set.EqOn w₁ w₂ (Set.Icc 0 b)) := by
  let A : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  let S : StronglyContinuousSemigroup ℝ := StronglyContinuousSemigroup.ofBounded A
  let b : ℝ := 1; let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let G : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ u v w ↦ (1 / 4 : ℝ) * (u + Real.sin v + Real.sin w)
  let F₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ x ↦ Real.sin x
  let F₂ : ℝ → ℝ → ℝ → ℝ := fun _ _ x ↦ (1 / 100 : ℝ) * x
  let I : Fin 1 → ℝ → ℝ := fun _ x ↦ 2 * Real.sin x
  let M : ℝ := 1; let L_G : ℝ := 1 / 4; let L_F₁ : ℝ := 1; let L_F₂ : ℝ := 1 / 100
  let L_I : Fin 1 → ℝ := fun _ ↦ 2
  have hS_ne : S.realOperator 1 ≠ ContinuousLinearMap.id ℝ ℝ := by
    intro h; have h1 := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) h
    have hval : S.realOperator 1 1 = Real.exp (-1) := by
      rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg A zero_le_one,
        show (1 : ℝ) • A = (-1 : ℝ) • (1 : ℝ →L[ℝ] ℝ) from ContinuousLinearMap.ext fun x ↦ by
          simp [A], NormedSpace.exp_real_smul_one]; simp
    simp only [hval, ContinuousLinearMap.id_apply] at h1
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hτ_mono : StrictMono τ := fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne
  have hτ_mem : ∀ k : Fin 1, 0 < τ k ∧ τ k < b := fun _ ↦ by norm_num [τ, b]
  have hM : ∀ t ∈ Icc 0 b, ‖S.realOperator t‖ ≤ M := fun t ht ↦ by
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A ht.1,
      show t • A = (-t) • (1 : ℝ →L[ℝ] ℝ) from ContinuousLinearMap.ext fun x ↦ by simp [A]]
    exact (TauCeti.norm_exp_smul_one_le ContinuousLinearMap.norm_id_le (-t)).trans
      (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc 0 b ×ˢ univ) := by dsimp [G]; fun_prop
  have hF₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F₁ p.1 p.2.1 p.2.2)
      (Icc 0 b ×ˢ Icc 0 b ×ˢ univ) := by dsimp [F₁]; fun_prop
  have hF₂_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F₂ p.1 p.2.1 p.2.2)
      (Icc 0 b ×ˢ Icc 0 b ×ˢ univ) := by dsimp [F₂]; fun_prop
  have hsin_le : ∀ x y : ℝ, |Real.sin x - Real.sin y| ≤ |x - y| := fun x y ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (Real.hasDerivAt_sin z).hasDerivWithinAt)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z)
      (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using h
  have hG_lip : ∀ t ∈ Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : ℝ,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖) := fun _ _ v₁ v₂ v₃
        w₁ w₂ w₃ ↦ by
    dsimp [G, L_G]; rw [show (1 / 4 : ℝ) * (v₁ + Real.sin v₂ + Real.sin v₃) - (1 / 4 : ℝ) *
      (w₁ + Real.sin w₂ + Real.sin w₃) = (1 / 4 : ℝ) * ((v₁ - w₁) + (Real.sin v₂ - Real.sin w₂) +
      (Real.sin v₃ - Real.sin w₃)) by ring]
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add le_rfl (hsin_le v₂ w₂))) (hsin_le v₃ w₃))) (by norm_num)
  have hF₁_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : ℝ,
      ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖ := fun _ _ _ _ u v ↦ by
    dsimp [F₁, L_F₁]; rw [one_mul]; exact hsin_le u v
  have hF₂_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : ℝ,
      ‖F₂ t σ u - F₂ t σ v‖ ≤ L_F₂ * ‖u - v‖ := fun _ _ _ _ u v ↦ by
    dsimp [F₂, L_F₂]
    simp only [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100), le_refl]
  have hI_lip : ∀ k : Fin 1, ∀ u v : ℝ, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖ := fun _ u v ↦ by
    dsimp [I, L_I]; simp only [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hsin_le u v) (by norm_num)
  have hContr_fail : ∀ γ : ℝ, 0 < γ → 1 < vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I := by
    intro γ hγ; rw [vfiideContractionConst_def]; dsimp [M, L_G, L_F₁, L_F₂, b, L_I]
    have h1 : 0 ≤ 1 - Real.exp (-γ * 1) := by rw [sub_nonneg, Real.exp_le_one_iff]; linarith
    have h2 : 0 ≤ 1 + 1 / γ := by positivity
    have h3 : 0 ≤ (1 / 100 : ℝ) * 1 * Real.exp (γ * 1) := by positivity
    have hterm1 := mul_nonneg (by positivity : 0 ≤ 1 * (1 / 4 : ℝ) / γ)
      (add_nonneg (mul_nonneg h1 h2) h3)
    have hexp : 1 < Real.exp (γ * 1) := Real.one_lt_exp_iff.mpr (by linarith)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; linarith
  have hθ_lt : vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ < 1 := by
    rw [vfiideFredholmSmallness_def]
    let E₁ := volterraImpulseFactor (fun _ _ ↦ M * L_G)
      (fun _ _ _ ↦ M * L_G * L_F₁) (fun k _ ↦ M * L_I k) τ
    have hE₁_mono : MonotoneOn E₁ (Icc 0 b) := volterraImpulseFactor_monotoneOn
      continuousOn_const (fun _ _ _ _ ↦ by norm_num [M, L_G]) (fun _ _ ↦ monotoneOn_const)
      continuousOn_const (fun _ _ _ _ _ _ ↦ by norm_num [M, L_G, L_F₁])
      (fun _ _ _ _ ↦ monotoneOn_const) (fun _ _ _ ↦ by norm_num [M, L_I])
      (fun _ ↦ monotoneOn_const)
    have hm : MonotoneOn (fun t ↦ (M * L_G * L_F₂ * t) * E₁ t) (Icc 0 b) := fun _ hs _ ht h ↦
      mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num [M, L_G, L_F₂]))
        (hE₁_mono hs ht h) (volterraImpulseFactor_nonneg fun _ ↦ by norm_num [M, L_I])
        (mul_nonneg (by norm_num [M, L_G, L_F₂]) ht.1)
    have hpt : ∀ t ∈ Icc 0 b, (M * L_G * L_F₂ * t) * E₁ t ≤ (9 / 400 : ℝ) := fun t ht ↦ by
      have hEb : E₁ t ≤ 9 := by
        dsimp [E₁]; rw [volterraImpulseFactor_const]
        have hprod : (∏ k : Fin 1 with τ k < t, (1 + M * L_I k)) ≤ 3 :=
          (Finset.prod_mono_of_subset_of_one_le₀ (Finset.filter_subset _ _)
            (fun _ _ ↦ by norm_num [M, L_I]) (fun _ _ ↦ le_rfl)
            (fun _ _ _ ↦ by norm_num [M, L_I])).trans_eq (by
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
              norm_num [M, L_I])
        have hexp : Real.exp (t * (M * L_G) + t ^ 2 / 2 * (M * L_G * L_F₁)) ≤ 3 :=
          (Real.exp_le_exp.mpr (by dsimp [M, L_G, L_F₁, b] at ht ⊢; nlinarith [ht.1, ht.2])).trans
            (Real.exp_one_lt_d9.le.trans (by norm_num))
        exact (mul_le_mul hprod hexp (Real.exp_nonneg _) (by norm_num)).trans (by norm_num)
      have hcoeff : M * L_G * L_F₂ * t ≤ 1 / 400 := by
        dsimp [M, L_G, L_F₂, b] at ht ⊢; linarith [ht.2]
      exact (mul_le_mul hcoeff hEb
        (volterraImpulseFactor_nonneg fun _ ↦ by norm_num [M, L_I])
        (by norm_num)).trans (by norm_num)
    have hm_int : IntegrableOn (fun t ↦ (M * L_G * L_F₂ * t) * E₁ t) (Icc 0 b) :=
      hm.integrableOn_isCompact isCompact_Icc
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hm_int)
      intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono.trans_lt (by norm_num)
  have hgen_ofB : ∀ x : ℝ, ∀ hx : x ∈ S.generator.domain, S.generator ⟨x, hx⟩ = -x := fun x hx ↦ by
    simpa [A] using (LinearPMap.ext_iff.mp (StronglyContinuousSemigroup.ofBounded_generator A)).2
      (x := x) (hf := hx) (hg := by simp)
  let w₁ : ℝ → ℝ := fun _ ↦ 0
  let w₂ : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 1 else 1 + 2 * Real.sin 1
  have hw₁_forc : ∀ σ : ℝ, vfiideForcing G F₁ F₂ b w₁ σ = 0 := fun σ ↦ by
    simp [vfiideForcing_apply, G, F₁, F₂, w₁]
  have hw₁_pc : IsImpulsiveContOn (Icc 0 b) (range τ) w₁ :=
    IsImpulsiveContOn.of_continuousOn continuousOn_const
  have hw₁_approx : IsVFIIDEApproxSolution S b τ G F₁ F₂ I 0 0 w₁ := by
    rw [isVFIIDEApproxSolution_iff]
    refine ⟨hw₁_pc, rfl, fun k ↦ by simpa [w₁, I] using tendsto_const_nhds,
      fun _ ↦ 0, fun _ ↦ 0, integrableOn_zero, fun σ _ ↦
        ⟨StronglyContinuousSemigroup.mem_ofBounded_domain A _, hasDerivAt_const σ 0,
          by rw [hgen_ofB]; simp [w₁], by simp only [zero_sub, norm_neg]; rw [hw₁_forc σ]; simp⟩⟩
  have hw₁_mild : IsVFIIDEMildSolution S b τ G F₁ F₂ I 0 w₁ := by
    rw [isVFIIDEMildSolution_iff]; refine ⟨hw₁_pc, rfl, fun t _ ↦ ?_⟩
    simp_rw [vfiideEval_def, hw₁_forc]; simp [I, w₁]
  have hw₂_pc : IsImpulsiveContOn (Icc 0 b) (range τ) w₂ := by
    rw [isImpulsiveContOn_iff]
    refine ⟨fun t _ htτ ↦ ?_, fun t _ htτ ↦ ?_⟩
    · have hne : t ≠ 1 / 2 := fun h ↦ htτ ⟨0, by simp [τ, h]⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (continuousAt_const.congr (eventually_of_mem (Iio_mem_nhds hlt) fun s
          (hs : s < 1 / 2) ↦ (ite_eq_left hs.le).symm)).continuousWithinAt
      · exact (continuousAt_const.congr (eventually_of_mem (Ioi_mem_nhds hgt) fun s
          (hs : 1 / 2 < s) ↦ (ite_eq_right (not_le_of_gt hs)).symm)).continuousWithinAt
    · obtain ⟨k, rfl⟩ := htτ; rw [show τ k = 1 / 2 from rfl]
      refine ⟨(continuousWithinAt_const (b := (1 : ℝ))).congr (fun s hs ↦ ite_eq_left hs.2)
        (ite_eq_left le_rfl), 1 + 2 * Real.sin 1, tendsto_const_nhds.congr'
        (eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦
          (ite_eq_right (not_le_of_gt hs.2)).symm)⟩
  have hw₂_approx : IsVFIIDEApproxSolution S b τ G F₁ F₂ I 1 5 w₂ := by
    rw [isVFIIDEApproxSolution_iff]
    refine ⟨hw₂_pc, by simp [w₂], fun k ↦ ?_, fun _ ↦ 0, w₂,
      hw₂_pc.integrableOn_Icc ((countable_range τ).mono inter_subset_left), fun σ hσ ↦ ?_⟩
    · rw [show τ k = 1 / 2 from rfl, show w₂ (1 / 2) = 1 from ite_eq_left le_rfl]
      have heq : ∀ᶠ s in 𝓝[Icc 0 b ∩ Ioi (1 / 2)] (1 / 2), w₂ s = 1 + 2 * Real.sin 1 :=
        eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ ite_eq_right (not_le_of_gt hs.2)
      exact tendsto_const_nhds.congr' (heq.mono fun s hs ↦ by simp only [I]; rw [hs])
    · have hne : σ ≠ 1 / 2 := fun h ↦ hσ.2 ⟨0, by simp [τ, h]⟩
      have hd0 : HasDerivAt w₂ 0 σ := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hasDerivAt_const σ 1).congr_of_eventuallyEq
            (eventually_of_mem (Iio_mem_nhds hlt) fun s (hs : s < 1 / 2) ↦ ite_eq_left hs.le)
        · exact (hasDerivAt_const σ (1 + 2 * Real.sin 1)).congr_of_eventuallyEq
            (eventually_of_mem (Ioi_mem_nhds hgt) fun s (hs : 1 / 2 < s) ↦
              ite_eq_right (not_le_of_gt hs))
      refine ⟨StronglyContinuousSemigroup.mem_ofBounded_domain A _, hd0,
        by rw [hgen_ofB, zero_sub, neg_neg], ?_⟩
      have hw₂_le : |w₂ σ| ≤ 3 := by
        dsimp [w₂]; split_ifs
        · norm_num
        · rw [abs_le]; constructor <;> linarith [abs_le.mp (Real.abs_sin_le_one 1)]
      have hforc_le : |vfiideForcing G F₁ F₂ b w₂ σ| ≤ 5 / 4 := by
        rw [vfiideForcing_apply]; dsimp [G]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        linarith [Real.abs_sin_le_one (∫ ς in (0 : ℝ)..σ, F₁ σ ς (w₂ ς)),
          Real.abs_sin_le_one (∫ ς in (0 : ℝ)..b, F₂ σ ς (w₂ ς)),
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hw₂_le
            (Real.abs_sin_le_one (∫ ς in (0 : ℝ)..σ, F₁ σ ς (w₂ ς)))))
            (Real.abs_sin_le_one (∫ ς in (0 : ℝ)..b, F₂ σ ς (w₂ ς))))]
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith)
  have hInt_all : ∀ w : ℝ → ℝ, IsImpulsiveContOn (Icc 0 b) (range τ) w →
      IntegrableOn (vfiideForcing G F₁ F₂ b w) (Icc 0 b) := fun w hw_pc ↦
    (integrableOn_vfiideForcing hG_cont hF₁_cont hF₂_cont
      { toFun := fun t ↦ if t ∈ Icc 0 b then w t else 0
        isImpulsiveContOn' := hw_pc.congr fun _ ht ↦ ite_eq_left ht
        eq_zero_of_notMem' := fun _ ht ↦ ite_eq_right ht }).congr_fun
      (fun _ hσ ↦ vfiideForcing_congr_Icc G F₁ F₂ hσ (fun _ ht ↦ ite_eq_left ht)) measurableSet_Icc
  refine ⟨S, b, 1, τ, G, F₁, F₂, I, M, L_G, L_F₁, L_F₂, L_I,
    hS_ne, one_pos, one_pos, hτ_mono, hτ_mem, one_pos, hM, by norm_num, one_pos, by norm_num,
    fun _ ↦ by norm_num, hContr_fail, hθ_lt, ⟨w₁, w₂, 0, 1, 0, 5, hw₁_approx, hw₂_approx, le_rfl,
      by norm_num, by norm_num, hw₁_mild, fun γ hγ ↦ (vfiide_approx_sub_le_of_small_fredholm S b τ γ
        G F₁ F₂ I 0 1 hF₁_cont hF₂_cont zero_le_one hτ_mono hτ_mem hM hγ (by norm_num) (by norm_num)
        (by norm_num) (fun _ ↦ by norm_num) hG_lip hF₁_lip hF₂_lip hI_lip le_rfl (by norm_num)
        hw₁_approx hw₂_approx (hInt_all w₁ hw₁_pc) (hInt_all w₂ hw₂_pc) hθ_lt).2.2⟩,
    fun w₀ u₁ u₂ hu₁ hu₂ ↦ vfiide_mildSolution_unique_of_small_fredholm S b τ G F₁ F₂ I w₀ w₀
      hF₁_cont hF₂_cont zero_le_one hτ_mono hτ_mem hM (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) hG_lip hF₁_lip hF₂_lip hI_lip hu₁ hu₂
      (hInt_all u₁ hu₁.isImpulsiveContOn) (hInt_all u₂ hu₂.isImpulsiveContOn) hθ_lt rfl⟩

end NonVacuityWitness

end

end Papers.arxiv_1908_09545

end
