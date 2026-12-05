module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Jaiswal, D. Bahuguna, "Study of
   fractional evolution equations involving Hilfer fractional derivative of order $1<\gamma<2$
   and type $0 \leq \delta \leq 1$", arXiv:1907.11470, https://arxiv.org/abs/1907.11470.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_11470.LinearCauchy
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace Pseudo-Resolvent, Generator Resolvent, and Solution Operator Characterization

Strong Bochner Laplace transform boundedness via Banach–Steinhaus, Laplace pseudo-resolvent and
canonical `LinearPMap.resolvent` representations under strong Laplace integrability (plus
exponential-growth corollaries), and the equivalence between Hilfer solution operators and general
fractional cosine families for `arXiv:1907.11470` (Anjali Jaiswal and D. Bahuguna, *Study of
fractional evolution equations involving Hilfer fractional derivative of order $1 < \gamma < 2$
and type $0 \leq \delta \leq 1$*), proved under standard Lean axioms. In Proposition 5 and
Theorem 2, we write `lam₀`, `lam`, and `μ` for the Laplace parameters so $\gamma \in (1, 2)$ stays
distinct.

## Main declarations
- `opLaplaceCLM`, `opLaplaceCLM_apply`, `opLaplaceCLM_pseudoResolvent_eq`,
  `isResolventAt_opLaplaceCLM`, `mem_resolventSet_fractionalCosineGenerator`,
  `resolvent_eq_opLaplaceCLM`: strong Laplace pseudo-resolvent and canonical `LinearPMap.resolvent`
  formulas (Prop 5, Thm 2).
- `HasExpCosineBound`, `integrableOn_exp_smul_cosine`, `opLaplaceCLM_apply_of_hasExpCosineBound`,
  `resolvent_eq_opLaplaceCLM_of_hasExpCosineBound`: exponential-growth Laplace admissibility.
- `isHilferSolutionOperator_iff_isFractionalCosineFamily`: solution operator equivalence (Remark 1).

## Source correspondence

`main.tex` (`arXiv:1907.11470`, Section 4, lines 480–520): Proposition 5 (480–497), Theorem 2
(498–517), and Remark 1 (518–520).
-/

@[expose] public section

namespace Papers.arxiv_1907_11470
open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Laplace Transform, Pseudo-Resolvent, and Resolvent Formula -/

section LaplaceResolvent
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private lemma indicator_Ioi_comp_sub {E : Type*} [Zero E] (s : ℝ) (f : ℝ → E) :
    (Ioi s).indicator (fun t ↦ f (t - s)) = fun t ↦ (Ioi (0 : ℝ)).indicator f (t - s) :=
  funext fun t ↦ by
    by_cases ht : s < t
    · rw [indicator_of_mem ht, indicator_of_mem (sub_pos.mpr ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (fun h : 0 < t - s ↦ ht (sub_pos.mp h))]
/-- Exponential growth bound for Laplace admissibility of an operator family $C$ on $[1, \infty)$:
$0 < M$ and $\|C(t)\| \le M e^{\omega_0 t}$ for all $t \ge 1$. -/
def HasExpCosineBound (ω₀ M : ℝ) (C : ℝ → (X →L[ℝ] X)) : Prop :=
  0 < M ∧ ∀ t ≥ 1, ‖C t‖ ≤ M * Real.exp (ω₀ * t)
@[simp, grind =] theorem hasExpCosineBound_iff {ω₀ M : ℝ} {C : ℝ → (X →L[ℝ] X)} :
    HasExpCosineBound ω₀ M C ↔ 0 < M ∧ ∀ t ≥ 1, ‖C t‖ ≤ M * Real.exp (ω₀ * t) := Iff.rfl
lemma laplaceVal_map_smul (C : ℝ → (X →L[ℝ] X)) (μ c : ℝ) (x : X) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t (c • x)) =
      c • ∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t x := by
  simp_rw [map_smul, smul_comm (Real.exp _) c]; exact integral_smul c _
/-- Bundled continuous linear Laplace transform $R(\mu)x = \int_0^\infty e^{-\mu t} C(t)x\,
\mathrm{d}t$ (returning `0` when unbounded or non-additive). -/
noncomputable def opLaplaceCLM (C : ℝ → (X →L[ℝ] X)) (μ : ℝ) : X →L[ℝ] X := by
  classical
  let val : X → X := fun x ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t x
  exact if h : (∀ x y : X, val (x + y) = val x + val y) ∧ ∃ B : ℝ, ∀ x : X, ‖val x‖ ≤ B * ‖x‖
    then LinearMap.mkContinuous
      { toFun := val, map_add' := h.1, map_smul' := laplaceVal_map_smul C μ }
      h.2.choose h.2.choose_spec
    else 0
lemma opLaplaceCLM_def (C : ℝ → (X →L[ℝ] X)) (μ : ℝ) :
    opLaplaceCLM C μ = by
      classical
      let val : X → X := fun x ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t x
      exact if h : (∀ x y : X, val (x + y) = val x + val y) ∧ ∃ B : ℝ, ∀ x : X, ‖val x‖ ≤ B * ‖x‖
        then LinearMap.mkContinuous
          { toFun := val, map_add' := h.1, map_smul' := laplaceVal_map_smul C μ }
          h.2.choose h.2.choose_spec
        else 0 := rfl

private lemma integrableOn_exp_smul_of_le {γ δ lam₀ μ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hC : IsFractionalCosineFamily γ δ C)
    (hInt : ∀ x : X, IntegrableOn (fun t ↦ Real.exp (-lam₀ * t) • C t x) (Ioi 0))
    (hμ : lam₀ ≤ μ) (x : X) :
    IntegrableOn (fun t ↦ Real.exp (-μ * t) • C t x) (Ioi 0) :=
  (hInt x).norm.mono' (((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).continuousOn.smul
    (hC.strongCont x)).aestronglyMeasurable measurableSet_Ioi) <|
    ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)

variable [CompleteSpace X]

private noncomputable def truncLaplaceCLM {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (μ : ℝ) (n : ℕ) : X →L[ℝ] X := by
  let R : ℝ := (n : ℝ) + 1
  have hR : 0 < R := by positivity
  let M_n : ℝ := (exists_norm_cosine_le_on_Ioc hC R).choose
  have hMn_bd : ∀ t ∈ Ioc 0 R, ‖C t‖ ≤ M_n * t ^ (γ + δ * (2 - γ) - 2) :=
    (exists_norm_cosine_le_on_Ioc hC R).choose_spec.2
  let b : ℝ → ℝ := fun t ↦ Real.exp (|μ| * R) * M_n * t ^ (γ + δ * (2 - γ) - 2)
  have hb_int : IntegrableOn b (Ioc 0 R) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (hilferCosExp_gt_neg_one hγ₁ hγ₂ hδ₀))).const_mul
      (Real.exp (|μ| * R) * M_n)
  have hp_bd : ∀ x : X, ∀ t ∈ Ioc 0 R, ‖Real.exp (-μ * t) • C t x‖ ≤ b t * ‖x‖ :=
    fun x t ht ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-μ * t) ≤ Real.exp (|μ| * R) := Real.exp_le_exp.mpr <|
        (show -μ * t ≤ |μ| * t from mul_le_mul_of_nonneg_right (neg_le_abs μ) ht.1.le).trans
          (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg μ))
      exact (mul_le_mul hexp ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hMn_bd t ht) (norm_nonneg _))) (norm_nonneg _)
        (Real.exp_pos _).le).trans_eq (by dsimp [b]; ring)
  have hint : ∀ x : X, IntegrableOn (fun t ↦ Real.exp (-μ * t) • C t x) (Ioc 0 R) := fun x ↦
    (hb_int.mul_const ‖x‖).mono' ((((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.smul
      (hC.strongCont x)).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc (hp_bd x))
  refine LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ t in Ioc 0 R, Real.exp (-μ * t) • C t x
      map_add' := fun x y ↦ by simp_rw [map_add, smul_add]; exact integral_add (hint x) (hint y)
      map_smul' := fun c x ↦ by
        simp_rw [map_smul, smul_comm (Real.exp _) c]; exact integral_smul c _ }
    (∫ t in Ioc 0 R, b t) fun x ↦ (norm_integral_le_integral_norm _).trans <| by
      rw [← integral_mul_const]
      exact setIntegral_mono_on (hint x).norm (hb_int.mul_const ‖x‖) measurableSet_Ioc (hp_bd x)

private lemma integrableOn_and_norm_laplace_le {γ δ lam₀ μ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hInt : ∀ x : X, IntegrableOn (fun t ↦ Real.exp (-lam₀ * t) • C t x) (Ioi 0))
    (hμ : lam₀ ≤ μ) :
    ∃ K ≥ 0, ∀ x : X, IntegrableOn (fun t ↦ Real.exp (-μ * t) • C t x) (Ioi 0) ∧
      ‖∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t x‖ ≤ K * ‖x‖ := by
  have hμ_int : ∀ x : X, IntegrableOn (fun t ↦ Real.exp (-μ * t) • C t x) (Ioi 0) :=
    integrableOn_exp_smul_of_le hC hInt hμ
  let L : ℕ → (X →L[ℝ] X) := truncLaplaceCLM hγ₁ hγ₂ hδ₀ hC μ
  have hL_apply (n : ℕ) (x : X) :
      L n x = ∫ t in Ioc (0 : ℝ) ((n : ℝ) + 1), Real.exp (-μ * t) • C t x := rfl
  have hpt : ∀ x : X, ∃ B : ℝ, ∀ n : ℕ, ‖L n x‖ ≤ B := fun x ↦
    ⟨∫ t in Ioi (0 : ℝ), ‖Real.exp (-μ * t) • C t x‖, fun n ↦ by
      rw [hL_apply]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set (hμ_int x).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall Ioc_subset_Ioi_self))⟩
  obtain ⟨K₀, hK₀⟩ := banach_steinhaus (g := L) hpt
  let K : ℝ := max K₀ 0
  refine ⟨K, le_max_right _ _, fun x ↦ ⟨hμ_int x, ?_⟩⟩
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → X := fun n t ↦
    (Ioc (0 : ℝ) ((n : ℝ) + 1)).indicator (fun s ↦ Real.exp (-μ * s) • C s x) t
  have hF_eq (n : ℕ) : (∫ t, F n t ∂ν) = L n x := by
    rw [hL_apply, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
  have hlim : Tendsto (fun n : ℕ ↦ L n x) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t x)) := by
    simp_rw [← hF_eq]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖Real.exp (-μ * t) • C t x‖)
      (fun n ↦ (hμ_int x).aestronglyMeasurable.indicator measurableSet_Ioc) (hμ_int x).norm
      (fun n ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
    have hmem : t ∈ Ioc (0 : ℝ) ((n : ℝ) + 1) :=
      ⟨ht, (Nat.le_ceil t).trans ((by exact_mod_cast hn : (⌈t⌉₊ : ℝ) ≤ n).trans (by linarith))⟩
    exact (indicator_of_mem hmem (fun s ↦ Real.exp (-μ * s) • C s x)).symm
  exact le_of_tendsto hlim.norm <| Eventually.of_forall fun n ↦
    ((L n).le_opNorm x).trans (mul_le_mul_of_nonneg_right ((hK₀ n).trans (le_max_left _ _))
      (norm_nonneg x))

/-- Strong Bochner integrability of $t \mapsto e^{-\mu t} C(t)x$ on $(0, \infty)$ under an
exponential growth bound for $\mu > \max(0, \omega_0)$. -/
theorem integrableOn_exp_smul_cosine {γ δ ω₀ M μ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hExp : HasExpCosineBound ω₀ M C) (hμ : max 0 ω₀ < μ) (x : X) :
    IntegrableOn (fun t ↦ Real.exp (-μ * t) • C t x) (Ioi 0) := by
  have hμ_pos : 0 < μ := lt_of_le_of_lt (le_max_left _ _) hμ
  have hμω : 0 < μ - ω₀ := sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _) hμ)
  obtain ⟨M₁, _, hM₁⟩ := exists_norm_cosine_le_on_Ioc hC 1
  let b : ℝ → ℝ := (Ioc 0 1).indicator (fun t ↦ M₁ * t ^ (γ + δ * (2 - γ) - 2)) +
    (Ioi 1).indicator (fun t ↦ M * Real.exp (-(μ - ω₀) * t))
  have hb_int : IntegrableOn b (Ioi 0) :=
    (((integrable_indicator_iff measurableSet_Ioc).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (hilferCosExp_gt_neg_one hγ₁ hγ₂ hδ₀))).const_mul
        M₁).add ((integrable_indicator_iff measurableSet_Ioi).mpr <|
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμω) 1).const_mul M)).integrableOn
  refine (hb_int.mul_const ‖x‖).mono' (((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).continuousOn.smul
    (hC.strongCont x)).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [show b t = M₁ * t ^ (γ + δ * (2 - γ) - 2) by
      dsimp only [b, Pi.add_apply]; rw [indicator_of_mem (s := Ioc 0 1) ⟨ht, ht1⟩,
        indicator_of_notMem (s := Ioi 1) ht1.not_gt, add_zero]]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) ((ContinuousLinearMap.le_opNorm
      _ _).trans (mul_le_mul_of_nonneg_right (hM₁ t ⟨ht, ht1⟩) (norm_nonneg _)))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [show b t = M * Real.exp (-(μ - ω₀) * t) by
      dsimp only [b, Pi.add_apply]
      rw [indicator_of_notMem (s := Ioc 0 1) (fun h ↦ ht1.not_ge h.2),
        indicator_of_mem (s := Ioi 1) ht1, zero_add]]
    refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hExp.2 t ht1.le) (norm_nonneg _)))
      (Real.exp_pos _).le).trans_eq ?_
    rw [show Real.exp (-μ * t) * (M * Real.exp (ω₀ * t) * ‖x‖) =
        M * (Real.exp (-μ * t) * Real.exp (ω₀ * t)) * ‖x‖ by ring, ← Real.exp_add,
      show -μ * t + ω₀ * t = -(μ - ω₀) * t by ring]

/-- Evaluation of `opLaplaceCLM C μ` for $\mu \ge \lambda_0$ whenever the strong Laplace integral
exists at $\lambda_0$ (boundedness deduced automatically via Banach–Steinhaus). -/
theorem opLaplaceCLM_apply {γ δ lam₀ μ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hInt : ∀ x : X, IntegrableOn (fun t ↦ Real.exp (-lam₀ * t) • C t x) (Ioi 0))
    (hμ : lam₀ ≤ μ) (x : X) :
    opLaplaceCLM C μ x = ∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t x := by
  obtain ⟨K, _, hK⟩ := integrableOn_and_norm_laplace_le hγ₁ hγ₂ hδ₀ hC hInt hμ
  have hcond : (∀ u v : X, (∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t (u + v)) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t u) +
        (∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t v)) ∧
      ∃ B : ℝ, ∀ u : X, ‖∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t u‖ ≤ B * ‖u‖ :=
    ⟨fun u v ↦ by simp_rw [map_add, smul_add]; exact integral_add (hK u).1 (hK v).1,
      K, fun u ↦ (hK u).2⟩
  classical rw [opLaplaceCLM_def, dite_eq_left_of_eq_true (eq_true hcond)]; rfl

/-- Evaluation of `opLaplaceCLM C μ` for $\mu > \max(0, \omega_0)$ under `HasExpCosineBound`. -/
theorem opLaplaceCLM_apply_of_hasExpCosineBound {γ δ ω₀ M μ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hExp : HasExpCosineBound ω₀ M C) (hμ : max 0 ω₀ < μ) (x : X) :
    opLaplaceCLM C μ x = ∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • C t x :=
  opLaplaceCLM_apply hγ₁ hγ₂ hδ₀ hC (integrableOn_exp_smul_cosine hγ₁ hγ₂ hδ₀ hC hExp hμ) le_rfl x
private lemma laplace_rlKernel_smul {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (x : X) :
    IntegrableOn (fun t ↦ Real.exp (-μ * t) • (rlKernel α t • x)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • (rlKernel α t • x)) = μ ^ (-α) • x := by
  have hsc : IntegrableOn (fun t : ℝ ↦ Real.exp (-μ * t) * rlKernel α t) (Ioi 0) :=
    IntegrableOn.congr_fun (((integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (α - 1)) 0 hμ).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hα)).const_mul
      (μ ^ (1 - α) / Real.Gamma α)) (fun t (ht : 0 < t) ↦ by
        dsimp only [rlKernel_def]; rw [Real.mul_rpow hμ.le ht.le,
          show μ ^ (1 - α) / Real.Gamma α * (Real.exp (-(μ * t)) * (μ ^ (α - 1) * t ^ (α - 1))) =
            (μ ^ (1 - α) * μ ^ (α - 1)) * (Real.exp (-μ * t) * (t ^ (α - 1) / Real.Gamma α)) by
              rw [neg_mul]; ring,
          ← Real.rpow_add hμ, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero, one_mul])
      measurableSet_Ioi
  refine ⟨(hsc.smul_const x).congr (.of_forall fun _ ↦ (smul_smul _ _ _).symm), ?_⟩
  simp_rw [smul_smul]; rw [integral_smul_const]; congr 1
  rw [show (∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) * rlKernel α t) =
      (Real.Gamma α)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-(μ * t)) from by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [rlKernel_def, neg_mul]; ring,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hα hμ, one_div, Real.inv_rpow hμ.le,
    ← Real.rpow_neg hμ.le, mul_left_comm, inv_mul_cancel₀ (Real.Gamma_pos_of_pos hα).ne', mul_one]
private lemma laplace_opRLIntegralVal_cosine {γ δ α μ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hα : 0 < α) (hμ_pos : 0 < μ)
    (hInt : ∀ x : X, IntegrableOn (fun t ↦ Real.exp (-μ * t) • C t x) (Ioi 0)) (x : X) :
    IntegrableOn (fun t ↦ Real.exp (-μ * t) • opRLIntegralVal α C t x) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • opRLIntegralVal α C t x) =
      μ ^ (-α) • opLaplaceCLM C μ x := by
  have hker_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-μ * u) * rlKernel α u) (Ioi 0) := by
    simpa [smul_eq_mul] using (laplace_rlKernel_smul hα hμ_pos (1 : ℝ)).1
  have hker_val : (∫ u in Ioi (0 : ℝ), Real.exp (-μ * u) * rlKernel α u) = μ ^ (-α) := by
    simpa [smul_eq_mul] using (laplace_rlKernel_smul hα hμ_pos (1 : ℝ)).2
  let Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
  let G : ℝ × ℝ → X := fun p ↦ (Real.exp (-μ * p.1) * rlKernel α (p.1 - p.2)) • C p.2 x
  let K : ℝ → ℝ → X := fun t s ↦ Ω.indicator G (t, s)
  have hG_cont : ContinuousOn G Ω :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      ((((continuousOn_fst (s := Ω)).sub continuousOn_snd).rpow_const
        fun p hp ↦ Or.inl (sub_pos.mpr hp.2).ne').div_const _)).smul
      ((hC.strongCont x).comp continuousOn_snd fun _ hp ↦ hp.1)
  have hshift_int : ∀ s, (∫ t in Ioi s, Real.exp (-μ * (t - s)) * rlKernel α (t - s)) = μ ^ (-α) :=
    fun s ↦ by
      rw [← integral_indicator measurableSet_Ioi, indicator_Ioi_comp_sub s
        (fun u ↦ Real.exp (-μ * u) * rlKernel α u), integral_sub_right_eq_self _ s,
        integral_indicator measurableSet_Ioi, hker_val]
  have hK_slice_s : ∀ s > 0, (fun t ↦ K t s) = (Ioi s).indicator
      (fun t ↦ (Real.exp (-μ * (t - s)) * rlKernel α (t - s)) • (Real.exp (-μ * s) • C s x)) :=
    fun s hs ↦ funext fun t ↦ by
      dsimp only [K, G]; by_cases ht : s < t
      · rw [indicator_of_mem (show (t, s) ∈ Ω from ⟨hs, ht⟩), indicator_of_mem ht, smul_smul,
          show (Real.exp (-μ * (t - s)) * rlKernel α (t - s)) * Real.exp (-μ * s) =
            (Real.exp (-μ * (t - s)) * Real.exp (-μ * s)) * rlKernel α (t - s) by ring,
          ← Real.exp_add, show -μ * (t - s) + -μ * s = -μ * t by ring]
      · rw [indicator_of_notMem (fun (h : (t, s) ∈ Ω) ↦ ht h.2), indicator_of_notMem ht]
  have hK_int : Integrable (uncurry K) (volume.prod volume) := by
    rw [show uncurry K = Ω.indicator G from funext fun ⟨_, _⟩ ↦ rfl,
      integrable_prod_iff' ((aestronglyMeasurable_indicator_iff hΩ_open.measurableSet).mpr
        (hG_cont.aestronglyMeasurable hΩ_open.measurableSet))]
    refine ⟨.of_forall fun s ↦ ?_, (((integrable_indicator_iff measurableSet_Ioi).mpr
      (hInt x).norm).const_mul (μ ^ (-α))).congr (.of_forall fun s ↦ ?_)⟩
    · by_cases hs : 0 < s
      · change Integrable (fun t ↦ K t s) volume; rw [hK_slice_s s hs, indicator_Ioi_comp_sub s
          (fun u ↦ (Real.exp (-μ * u) * rlKernel α u) • (Real.exp (-μ * s) • C s x))]
        exact ((integrable_indicator_iff measurableSet_Ioi).mpr
          (hker_int.smul_const (Real.exp (-μ * s) • C s x))).comp_sub_right s
      · rw [show (fun t ↦ Ω.indicator G (t, s)) = fun _ ↦ 0 from funext fun _ ↦
          indicator_of_notMem (fun (h : (_, _) ∈ Ω) ↦ hs h.1) G]; exact integrable_zero _ _ _
    · dsimp only; by_cases hs : 0 < s
      · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs),
          show (fun t ↦ ‖Ω.indicator G (t, s)‖) = (Ioi s).indicator
            (fun t ↦ (Real.exp (-μ * (t - s)) * rlKernel α (t - s)) *
              ‖Real.exp (-μ * s) • C s x‖) from funext fun t ↦ by
            change ‖K t s‖ = _; rw [congrFun (hK_slice_s s hs) t]; by_cases ht : s < t
            · rw [indicator_of_mem ht, indicator_of_mem ht, norm_smul, Real.norm_of_nonneg
                (mul_nonneg (Real.exp_pos _).le (rlKernel_pos hα (sub_pos.mpr ht)).le)]
            · rw [indicator_of_notMem ht, indicator_of_notMem ht, norm_zero],
          integral_indicator measurableSet_Ioi, integral_mul_const, hshift_int s]
      · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs), mul_zero,
          show (fun t ↦ ‖Ω.indicator G (t, s)‖) = fun _ ↦ 0 from funext fun _ ↦ by
            rw [indicator_of_notMem (fun (h : (_, _) ∈ Ω) ↦ hs h.1), norm_zero], integral_zero]
  have hslice_t : ∀ t ∈ Ioi (0 : ℝ), ∫ s, K t s = Real.exp (-μ * t) • opRLIntegralVal α C t x :=
    fun t (ht : 0 < t) ↦ by
      rw [show (fun s ↦ K t s) = (Ioo 0 t).indicator
          (fun s ↦ Real.exp (-μ * t) • (((t - s) ^ (α - 1) / Real.Gamma α) • C s x)) from
        funext fun s ↦ by
          dsimp only [K, G]; by_cases hs : s ∈ Ioo 0 t
          · rw [indicator_of_mem (show (t, s) ∈ Ω from ⟨hs.1, hs.2⟩), indicator_of_mem hs,
              rlKernel_def, mul_smul]
          · rw [indicator_of_notMem (fun (h : (t, s) ∈ Ω) ↦ hs ⟨h.1, h.2⟩), indicator_of_notMem hs],
        integral_indicator measurableSet_Ioo, integral_smul, opRLIntegralVal_def,
        riemannLiouvilleIntegral_def]
  refine ⟨(hK_int.integral_prod_left.integrableOn).congr_fun hslice_t measurableSet_Ioi, ?_⟩
  have hl : (∫ t, ∫ s, K t s) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) • opRLIntegralVal α C t x := by
    rw [← integral_indicator measurableSet_Ioi]; congr 1; ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, hslice_t t ht]
    · rw [indicator_of_notMem ht, show (fun s ↦ K t s) = fun _ ↦ 0 from funext fun _ ↦
        indicator_of_notMem (fun (h : (_, _) ∈ Ω) ↦ ht (h.1.trans h.2)) G, integral_zero]
  have hr : (∫ s, ∫ t, K t s) = μ ^ (-α) • opLaplaceCLM C μ x := by
    rw [opLaplaceCLM_apply hγ₁ hγ₂ hδ₀ hC hInt le_rfl x, ← integral_smul,
      ← integral_indicator measurableSet_Ioi]; congr 1; ext s; by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs, hK_slice_s s hs, integral_indicator measurableSet_Ioi,
        integral_smul_const, hshift_int s]
    · rw [indicator_of_notMem hs, show (fun t ↦ K t s) = fun _ ↦ 0 from funext fun _ ↦
        indicator_of_notMem (fun (h : (_, _) ∈ Ω) ↦ hs h.1) G, integral_zero]
  rw [← hl, ← hr, integral_integral_swap hK_int]

/-- Laplace pseudo-resolvent identity (Proposition 5): if the strong Laplace transform of a
general fractional cosine family $C$ exists at $\lambda_0 > 0$, then
$\lambda^{1 - \delta(2 - \gamma)} R(\mu) - \mu^{1 - \delta(2 - \gamma)} R(\lambda) =
(\lambda^\gamma - \mu^\gamma) R(\mu) R(\lambda)$ for all $\lambda, \mu \ge \lambda_0$. -/
theorem opLaplaceCLM_pseudoResolvent_eq {γ δ lam₀ lam μ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hlam₀ : 0 < lam₀) (hInt : ∀ x : X, IntegrableOn (fun t ↦ Real.exp (-lam₀ * t) • C t x) (Ioi 0))
    (hlam : lam₀ ≤ lam) (hμ : lam₀ ≤ μ) :
    lam ^ (1 - δ * (2 - γ)) • opLaplaceCLM C μ - μ ^ (1 - δ * (2 - γ)) • opLaplaceCLM C lam =
      (lam ^ γ - μ ^ γ) • (opLaplaceCLM C μ).comp (opLaplaceCLM C lam) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  have hν_pos : 0 < γ + δ * (2 - γ) - 1 := hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hlam_pos : 0 < lam := hlam₀.trans_le hlam
  have hμ_pos : 0 < μ := hlam₀.trans_le hμ
  have hInt_lam : ∀ z : X, IntegrableOn (fun t ↦ Real.exp (-lam * t) • C t z) (Ioi 0) :=
    integrableOn_exp_smul_of_le hC hInt hlam
  have hInt_μ : ∀ z : X, IntegrableOn (fun t ↦ Real.exp (-μ * t) • C t z) (Ioi 0) :=
    integrableOn_exp_smul_of_le hC hInt hμ
  ext x; have hinner : ∀ s > 0,
      C s (lam ^ (-γ) • opLaplaceCLM C lam x) - opRLIntegralVal γ C s (opLaplaceCLM C lam x) =
        rlKernel (γ + δ * (2 - γ) - 1) s • (lam ^ (-γ) • opLaplaceCLM C lam x) -
          lam ^ (-(γ + δ * (2 - γ) - 1)) • opRLIntegralVal γ C s x := fun s hs ↦ by
    obtain ⟨hJ_int, hJ_val⟩ :=
      laplace_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos hlam_pos hInt_lam x
    obtain ⟨hk_int, hk_val⟩ := laplace_rlKernel_smul hν_pos hlam_pos (opRLIntegralVal γ C s x)
    have hEq := setIntegral_congr_fun (μ := volume) measurableSet_Ioi fun t (ht : 0 < t) ↦
      congrArg (Real.exp (-lam * t) • ·) (hC.funcEq ht hs x)
    simp_rw [smul_sub] at hEq
    rwa [integral_sub (((C s).integrable_comp hJ_int).congr (.of_forall fun _ ↦ map_smul _ _ _))
        (((opRLIntegralCLM γ C s).integrable_comp (hInt_lam x)).congr (.of_forall fun _ ↦ by
          dsimp only; rw [map_smul, opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hγ_pos s])),
      integral_sub ((hJ_int.smul _).congr (.of_forall fun _ ↦ smul_comm _ _ _)) hk_int,
      show (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • C s (opRLIntegralVal γ C t x)) =
        C s (lam ^ (-γ) • opLaplaceCLM C lam x) from by
          rw [← hJ_val, ← (C s).integral_comp_comm hJ_int]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ (map_smul _ _ _).symm,
      show (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • opRLIntegralVal γ C s (C t x)) =
        opRLIntegralVal γ C s (opLaplaceCLM C lam x) from by
          rw [← opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hγ_pos s,
            opLaplaceCLM_apply hγ₁ hγ₂ hδ₀ hC hInt_lam le_rfl x,
            ← (opRLIntegralCLM γ C s).integral_comp_comm (hInt_lam x)]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
            rw [opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hγ_pos s, opRLIntegralVal_map_smul],
      show (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) •
        (rlKernel (γ + δ * (2 - γ) - 1) s • opRLIntegralVal γ C t x)) =
        rlKernel (γ + δ * (2 - γ) - 1) s • (lam ^ (-γ) • opLaplaceCLM C lam x) from by
          simp_rw [smul_comm (Real.exp (-lam * _)) (rlKernel _ s)]; rw [integral_smul, hJ_val],
      hk_val] at hEq
  have houter : lam ^ (-γ) • opLaplaceCLM C μ (opLaplaceCLM C lam x) -
        μ ^ (-γ) • opLaplaceCLM C μ (opLaplaceCLM C lam x) =
      μ ^ (-(γ + δ * (2 - γ) - 1)) • (lam ^ (-γ) • opLaplaceCLM C lam x) -
        lam ^ (-(γ + δ * (2 - γ) - 1)) • (μ ^ (-γ) • opLaplaceCLM C μ x) := by
    let y := opLaplaceCLM C lam x
    obtain ⟨hJ_y_int, hJ_y_val⟩ :=
      laplace_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos hμ_pos hInt_μ y
    obtain ⟨hJ_x_int, hJ_x_val⟩ :=
      laplace_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hγ_pos hμ_pos hInt_μ x
    obtain ⟨hk_y_int, hk_y_val⟩ := laplace_rlKernel_smul hν_pos hμ_pos (lam ^ (-γ) • y)
    have hEq := setIntegral_congr_fun (μ := volume) measurableSet_Ioi fun s (hs : 0 < s) ↦
      congrArg (Real.exp (-μ * s) • ·) (hinner s hs)
    simp_rw [smul_sub] at hEq
    rwa [integral_sub (hInt_μ (lam ^ (-γ) • y)) hJ_y_int,
      integral_sub hk_y_int ((hJ_x_int.smul _).congr (.of_forall fun _ ↦ smul_comm _ _ _)),
      ← opLaplaceCLM_apply hγ₁ hγ₂ hδ₀ hC hInt_μ le_rfl (lam ^ (-γ) • y), map_smul, hJ_y_val,
      hk_y_val, show (∫ s in Ioi (0 : ℝ), Real.exp (-μ * s) •
        (lam ^ (-(γ + δ * (2 - γ) - 1)) • opRLIntegralVal γ C s x)) =
        lam ^ (-(γ + δ * (2 - γ) - 1)) • (μ ^ (-γ) • opLaplaceCLM C μ x) from by
          simp_rw [smul_comm (Real.exp (-μ * _)) (lam ^ (-(γ + δ * (2 - γ) - 1)))]
          rw [integral_smul, hJ_x_val]] at hEq
  have hmul := congrArg ((lam ^ γ * μ ^ γ) • ·) houter
  have hpl : lam ^ γ * lam ^ (-γ) = 1 := by rw [← Real.rpow_add hlam_pos, add_neg_cancel]; simp
  have hpμ : μ ^ γ * μ ^ (-γ) = 1 := by rw [← Real.rpow_add hμ_pos, add_neg_cancel, Real.rpow_zero]
  have hpl2 : lam ^ γ * lam ^ (-(γ + δ * (2 - γ) - 1)) = lam ^ (1 - δ * (2 - γ)) := by
    rw [← Real.rpow_add hlam_pos]; congr 1; ring
  have hpμ2 : μ ^ γ * μ ^ (-(γ + δ * (2 - γ) - 1)) = μ ^ (1 - δ * (2 - γ)) := by
    rw [← Real.rpow_add hμ_pos]; congr 1; ring
  simp only [smul_sub, smul_smul, sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hmul ⊢
  rw [show lam ^ γ * μ ^ γ * lam ^ (-γ) = μ ^ γ * (lam ^ γ * lam ^ (-γ)) by ring, hpl, mul_one,
    show lam ^ γ * μ ^ γ * μ ^ (-γ) = lam ^ γ * (μ ^ γ * μ ^ (-γ)) by ring, hpμ, mul_one,
    show lam ^ γ * μ ^ γ * (μ ^ (-(γ + δ * (2 - γ) - 1)) * lam ^ (-γ)) =
      (μ ^ γ * μ ^ (-(γ + δ * (2 - γ) - 1))) * (lam ^ γ * lam ^ (-γ)) by ring, hpμ2, hpl, mul_one,
    show lam ^ γ * μ ^ γ * (lam ^ (-(γ + δ * (2 - γ) - 1)) * μ ^ (-γ)) =
      (lam ^ γ * lam ^ (-(γ + δ * (2 - γ) - 1))) * (μ ^ γ * μ ^ (-γ)) by ring, hpl2, hpμ,
    mul_one] at hmul
  rw [sub_smul]; exact neg_inj.mp (by rw [neg_sub, neg_sub]; exact hmul.symm)

/-- Theorem 2 (`LinearPMap.IsResolventAt` form): if $\mathcal{A}$ generates a general fractional
cosine family $C$ and the strong Laplace transform of $C$ exists at $\lambda > 0$, then
$\lambda^{\delta(2 - \gamma) - 1} \int_0^\infty e^{-\lambda t} C(t)\,\mathrm{d}t$ is the continuous
two-sided inverse of $\lambda^\gamma I - \mathcal{A}$. -/
theorem isResolventAt_opLaplaceCLM {γ δ lam : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hlam : 0 < lam) (hInt : ∀ x : X, IntegrableOn (fun t ↦ Real.exp (-lam * t) • C t x) (Ioi 0)) :
    (fractionalCosineGenerator γ δ C).IsResolventAt (lam ^ γ)
      (lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM C lam) := by
  let A := fractionalCosineGenerator γ δ C
  have hν_pos : 0 < γ + δ * (2 - γ) - 1 := hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hleft : ∀ x : A.domain, (lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM C lam)
      (lam ^ γ • (x : X) - A x) = (x : X) := fun x ↦ by
    obtain ⟨hk_int, hk_val⟩ := laplace_rlKernel_smul hν_pos hlam (x : X)
    obtain ⟨hJ_int, hJ_val⟩ :=
      laplace_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC (zero_lt_one.trans hγ₁) hlam hInt (A x)
    have hEq : opLaplaceCLM C lam (x : X) =
        lam ^ (-(γ + δ * (2 - γ) - 1)) • (x : X) + lam ^ (-γ) • opLaplaceCLM C lam (A x) := by
      rw [opLaplaceCLM_apply hγ₁ hγ₂ hδ₀ hC hInt le_rfl (x : X), ← hk_val, ← hJ_val,
        ← integral_add hk_int hJ_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        rw [← smul_add, cosine_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC ht x.2]
    have h1 : lam ^ γ • opLaplaceCLM C lam (x : X) - opLaplaceCLM C lam (A x) =
        lam ^ (1 - δ * (2 - γ)) • (x : X) := by
      rw [hEq, smul_add, smul_smul, smul_smul, ← Real.rpow_add hlam, ← Real.rpow_add hlam,
        show γ + -(γ + δ * (2 - γ) - 1) = 1 - δ * (2 - γ) by ring, add_neg_cancel, Real.rpow_zero,
        one_smul, add_sub_cancel_right]
    rw [smul_apply, map_sub, map_smul, h1, smul_smul, ← Real.rpow_add hlam,
      show δ * (2 - γ) - 1 + (1 - δ * (2 - γ)) = 0 by ring, Real.rpow_zero, one_smul]
  have hcl : A.IsClosed := isClosed_fractionalCosineGenerator hγ₁ hγ₂ hδ₀ hC
  refine LinearPMap.isResolventAt_iff_forall_mem_graph.mpr ⟨fun x ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
      (dense_domain_fractionalCosineGenerator hγ₁ hγ₂ hδ₀ hC x)
    have hlim1 : Tendsto (fun n ↦ lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM C lam (u n)) atTop
        (𝓝 (lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM C lam x)) :=
      ((opLaplaceCLM C lam).continuous.tendsto x |>.comp hu_lim).const_smul _
    refine hcl.mem_of_tendsto
      (hlim1.prodMk_nhds ((hlim1.const_smul (lam ^ γ)).sub hu_lim)) (.of_forall fun n ↦ ?_)
    let z : A.domain := ⟨u n, hu_mem n⟩
    obtain ⟨hm, happ⟩ := setIntegral_mem_and_apply_of_isClosed hcl measurableSet_Ioi
      (fun t (ht : 0 < t) ↦ ⟨Submodule.smul_mem _ _ (cosine_mem_domain_generator hC ht z.2), by
        have : (⟨Real.exp (-lam * t) • C t (z : X),
            Submodule.smul_mem _ _ (cosine_mem_domain_generator hC ht z.2)⟩ : A.domain) =
          Real.exp (-lam * t) • ⟨C t (z : X), cosine_mem_domain_generator hC ht z.2⟩ := rfl
        rw [this, A.map_smul, fractionalCosineGenerator_cosine_eq hC ht z.2]⟩)
      (hInt (z : X)) (hInt (A z))
    have hv1 := opLaplaceCLM_apply hγ₁ hγ₂ hδ₀ hC hInt le_rfl (z : X)
    have hAz : A ⟨opLaplaceCLM C lam (z : X), hv1.symm ▸ hm⟩ = opLaplaceCLM C lam (A z) := by
      have hsub : (⟨opLaplaceCLM C lam (z : X), hv1.symm ▸ hm⟩ : A.domain) = ⟨_, hm⟩ :=
        Subtype.ext hv1
      rw [hsub, happ, opLaplaceCLM_apply hγ₁ hγ₂ hδ₀ hC hInt le_rfl (A z)]
    refine (A.mem_graph_iff).mpr
      ⟨lam ^ (δ * (2 - γ) - 1) • ⟨opLaplaceCLM C lam (z : X), hv1.symm ▸ hm⟩, rfl, ?_⟩
    have h1 := hleft z; rw [smul_apply, map_sub, map_smul, smul_sub] at h1
    dsimp only; rw [A.map_smul, hAz]; exact eq_sub_of_add_eq (by
      calc lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM C lam (A z) + (z : X)
          = lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM C lam (A z) +
            (lam ^ (δ * (2 - γ) - 1) • (lam ^ γ • opLaplaceCLM C lam (z : X)) -
              lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM C lam (A z)) := by rw [h1]
        _ = lam ^ γ • (lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM C lam (z : X)) := by
            rw [smul_comm (lam ^ γ)]; abel)
  · obtain ⟨x, hx1, hx2⟩ := (A.mem_graph_iff).mp hp
    rw [← hx1, ← hx2]
    exact hleft x

/-- Whenever the strong Laplace transform of $C$ exists at $\lambda > 0$, $\lambda^\gamma$ belongs
to the canonical resolvent set `(fractionalCosineGenerator γ δ C).resolventSet`. -/
theorem mem_resolventSet_fractionalCosineGenerator {γ δ lam : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hlam : 0 < lam) (hInt : ∀ x : X, IntegrableOn (fun t ↦ Real.exp (-lam * t) • C t x) (Ioi 0)) :
    lam ^ γ ∈ (fractionalCosineGenerator γ δ C).resolventSet :=
  (isResolventAt_opLaplaceCLM hγ₁ hγ₂ hδ₀ hC hlam hInt).mem_resolventSet

/-- Theorem 2 (canonical `LinearPMap.resolvent` identity): whenever the strong Laplace transform of
$C$ exists at $\lambda > 0$,
$R(\lambda^\gamma, \mathcal{A}) = \lambda^{\delta(2 - \gamma) - 1} R(\lambda)$. -/
theorem resolvent_eq_opLaplaceCLM {γ δ lam : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hlam : 0 < lam) (hInt : ∀ x : X, IntegrableOn (fun t ↦ Real.exp (-lam * t) • C t x) (Ioi 0)) :
    (fractionalCosineGenerator γ δ C).resolvent (lam ^ γ) =
      lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM C lam :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_opLaplaceCLM hγ₁ hγ₂ hδ₀ hC hlam hInt)

/-- Exponential-growth corollary of Theorem 2 (`LinearPMap.resolvent` form) for
$\lambda > \max(0, \omega_0)$. -/
theorem resolvent_eq_opLaplaceCLM_of_hasExpCosineBound {γ δ ω₀ M lam : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hExp : HasExpCosineBound ω₀ M C) (hlam : max 0 ω₀ < lam) :
    (fractionalCosineGenerator γ δ C).resolvent (lam ^ γ) =
      lam ^ (δ * (2 - γ) - 1) • opLaplaceCLM C lam :=
  resolvent_eq_opLaplaceCLM hγ₁ hγ₂ hδ₀ hC (lt_of_le_of_lt (le_max_left _ _) hlam)
    (integrableOn_exp_smul_cosine hγ₁ hγ₂ hδ₀ hC hExp hlam)
end LaplaceResolvent

/-! ### Solution Operator Characterization -/

section SolutionOperatorCharacterization
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private lemma memWeightedContinuousOn_of_solutionOp {γ δ : ℝ} {B : X →ₗ.[ℝ] X}
    {T : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hT : IsHilferSolutionOperator γ δ B T) (R : ℝ) (x : X) :
    MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 R (fun s ↦ T s x) := by
  have hG : Real.Gamma (γ + δ * (2 - γ) - 1) ≠ 0 := (Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀).ne'
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨fun _ ↦ 0, continuousOn_const, fun t ht ↦ False.elim ((ht.1.trans_le ht.2).not_ge hR)⟩
  · let μ : ℝ := (1 - δ) * (2 - γ); let x₀ : X := (Real.Gamma (γ + δ * (2 - γ) - 1))⁻¹ • x
    let g : ℝ → X := fun t ↦ if 0 < t then t ^ μ • T t x else x₀
    have hg_pos : ContinuousOn (fun t : ℝ ↦ t ^ μ • T t x) (Ioi 0) :=
      ((continuousOn_id (s := Ioi 0)).rpow_const fun t (ht : 0 < t) ↦ Or.inl ht.ne').smul (hT.1 x)
    refine ⟨g, fun t ht ↦ ?_, fun t ht ↦ by simp [g, ht.1, sub_zero, μ]⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [show Icc 0 R = insert 0 (Ioc 0 R) from (insert_left_Ioc hR.le).symm,
        continuousWithinAt_insert_self, ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT hR,
        show g 0 = x₀ by simp [g]]
      exact (((hT.2.1 x).const_smul (Real.Gamma (γ + δ * (2 - γ) - 1))⁻¹).congr fun s ↦ by
        rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hG, one_mul,
          show 2 - γ - δ * (2 - γ) = μ by dsimp [μ]; ring]).congr'
        (eventuallyEq_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ by simp [g, hs])
    · have hmem : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 R] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht0)
      exact ((hg_pos t ht0).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (eventuallyEq_of_mem hmem fun s (hs : 0 < s) ↦ by simp [g, hs]) (by simp [g, ht0])

variable [CompleteSpace X]

private lemma exists_norm_solutionOp_le_on_Ioc {γ δ : ℝ} {B : X →ₗ.[ℝ] X}
    {T : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hT : IsHilferSolutionOperator γ δ B T) (R : ℝ) :
    ∃ M > 0, ∀ t ∈ Ioc 0 R, ‖T t‖ ≤ M * t ^ (γ + δ * (2 - γ) - 2) := by
  let L : Ioc 0 R → (X →L[ℝ] X) := fun s ↦ (s : ℝ) ^ ((1 - δ) * (2 - γ)) • T (s : ℝ)
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := L) fun x ↦ by
    obtain ⟨g, hg, hfg⟩ := memWeightedContinuousOn_of_solutionOp hγ₁ hγ₂ hδ₀ hT R x
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    exact ⟨K, fun s ↦ by
      rw [show L s x = g s by dsimp only [L]; rw [hfg s s.2, sub_zero, smul_apply]]
      exact hK s (Ioc_subset_Icc_self s.2)⟩
  refine ⟨max C' 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  rw [show T t = t ^ (γ + δ * (2 - γ) - 2) • L ⟨t, ht⟩ by
      dsimp only [L]; rw [smul_smul, ← Real.rpow_add ht.1,
        show γ + δ * (2 - γ) - 2 + (1 - δ) * (2 - γ) = 0 by ring, Real.rpow_zero, one_smul],
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC' ⟨t, ht⟩).trans (le_max_left _ _))
    (Real.rpow_nonneg ht.1.le _)
private lemma opRLIntegralCLM_solutionOp_apply {γ δ α : ℝ} {B : X →ₗ.[ℝ] X}
    {T : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hT : IsHilferSolutionOperator γ δ B T) (hα : 0 < α) (t : ℝ) (x : X) :
    opRLIntegralCLM α T t x = opRLIntegralVal α T t x := by
  rcases le_or_gt t 0 with ht | ht
  · rw [opRLIntegralCLM_of_nonpos ht, zero_apply, opRLIntegralVal_def,
      riemannLiouvilleIntegral_of_le ht]
  · obtain ⟨M, hM_pos, hM⟩ := exists_norm_solutionOp_le_on_Ioc hγ₁ hγ₂ hδ₀ hT t
    let μ : ℝ := (1 - δ) * (2 - γ); have hμ : μ < 1 := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀
    have hint : ∀ u : X, RiemannLiouvilleIntegrable α 0 (fun s ↦ T s u) t := fun u ↦
      riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα hμ
        (memWeightedContinuousOn_of_solutionOp hγ₁ hγ₂ hδ₀ hT t u) ⟨ht.le, le_rfl⟩
    have hcond : (∀ u v : X, opRLIntegralVal α T t (u + v) =
        opRLIntegralVal α T t u + opRLIntegralVal α T t v) ∧
        ∃ K : ℝ, ∀ u : X, ‖opRLIntegralVal α T t u‖ ≤ K * ‖u‖ :=
      ⟨fun u v ↦ opRLIntegralVal_map_add (hint u) (hint v),
        M * Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α) * t ^ (α - μ), fun u ↦ by
        have hf := memWeightedContinuousOn_of_solutionOp hγ₁ hγ₂ hδ₀ hT t u
        have hwn : weightedContinuousNorm μ 0 t (fun s ↦ T s u) ≤ M * ‖u‖ :=
          (weightedContinuousNorm_le_iff hf (mul_nonneg hM_pos.le (norm_nonneg u))).mpr
            fun s hs ↦ by
              rw [sub_zero, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
              refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm (T s) u).trans
                (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg u)))
                (Real.rpow_nonneg hs.1.le _)).trans_eq ?_
              rw [show s ^ μ * (M * s ^ (γ + δ * (2 - γ) - 2) * ‖u‖) =
                  M * (s ^ μ * s ^ (γ + δ * (2 - γ) - 2)) * ‖u‖ by ring, ← Real.rpow_add hs.1,
                show μ + (γ + δ * (2 - γ) - 2) = 0 by dsimp [μ]; ring, Real.rpow_zero, mul_one]
        have h1 := norm_rpow_smul_riemannLiouvilleIntegral_le hα hμ hf ⟨ht, le_rfl⟩
        rw [sub_zero, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le (-μ))
        rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
        refine (hmul.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwn (mul_nonneg
          (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
            (Real.Gamma_pos_of_pos (by linarith)).le) (Real.rpow_nonneg ht.le _)))
          (Real.rpow_nonneg ht.le _))).trans_eq ?_
        rw [show t ^ (-μ) * (Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α) * t ^ α * (M * ‖u‖)) =
            M * Real.Gamma (1 - μ) / Real.Gamma (1 - μ + α) * (t ^ α * t ^ (-μ)) * ‖u‖ by ring,
          ← Real.rpow_add ht, show α + -μ = α - μ by ring]⟩
    classical rw [opRLIntegralCLM_def, dite_eq_left_of_eq_true (eq_true hcond)]; rfl
private lemma eq_zero_of_mild_solutionOp_zero {γ δ : ℝ} {B : X →ₗ.[ℝ] X} {T : ℝ → (X →L[ℝ] X)}
    {w : ℝ → X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hT : IsHilferSolutionOperator γ δ B T)
    (hw_mem : ∀ R > 0, MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 R w)
    (hw_eq : ∀ t > 0, ∃ hm : riemannLiouvilleIntegral γ 0 w t ∈ B.domain,
      w t = B ⟨riemannLiouvilleIntegral γ 0 w t, hm⟩) : ∀ t > 0, w t = 0 := by
  let μ : ℝ := (1 - δ) * (2 - γ); let β : ℝ := 2 * γ + δ * (2 - γ) - 1
  have hμ : μ < 1 := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀; have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁
  have hsin_pos : 0 < γ + δ * (2 - γ) - 1 := hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hβ_pos : 0 < β := by linarith [hsin_pos, hilferSinExp_def γ δ]
  have h3β_pos : 0 < 3 - β := by
    rw [show 3 - β = (2 - γ) * (2 - δ) by dsimp [β]; ring]
    exact mul_pos (sub_pos.mpr hγ₂) (by linarith)
  have hRL_β_zero : ∀ s > 0, riemannLiouvilleIntegral β 0 w s = 0 := fun s hs ↦ by
    obtain ⟨M, hM_pos, hM⟩ := exists_norm_solutionOp_le_on_Ioc hγ₁ hγ₂ hδ₀ hT s
    let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < s}
    have hΔ_open : IsOpen Δ := (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
    let G : ℝ × ℝ → X := fun p ↦ ((p.1 - p.2) ^ (γ - 1) / Real.Gamma γ) • T (s - p.1) (w p.2)
    have hw_s := hw_mem s hs; have hG_cont : ContinuousOn G Δ := fun p₀ hp₀ ↦ by
      have hts₀ : 0 < s - p₀.1 := sub_pos.mpr hp₀.2.2
      have hTw : ContinuousAt (fun p : ℝ × ℝ ↦ T (s - p.1) (w p.2)) p₀ := by
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        have hsub_c : ContinuousAt (fun p : ℝ × ℝ ↦ s - p.1) p₀ :=
          (continuous_const.sub continuous_fst).continuousAt
        have hw_at : Tendsto (fun p : ℝ × ℝ ↦ ‖w p.2 - w p₀.2‖) (𝓝 p₀) (𝓝 0) := by
          simpa using tendsto_iff_norm_sub_tendsto_zero.mp ((hw_s.continuousOn_Ioc.continuousAt
            (Ioc_mem_nhds hp₀.1 (hp₀.2.1.trans hp₀.2.2))).comp continuous_snd.continuousAt)
        have hT_at : Tendsto (fun p : ℝ × ℝ ↦ ‖T (s - p.1) (w p₀.2) - T (s - p₀.1) (w p₀.2)‖)
            (𝓝 p₀) (𝓝 0) := by
          simpa using tendsto_iff_norm_sub_tendsto_zero.mp
            ((((hT.1 (w p₀.2)).continuousAt (Ioi_mem_nhds hts₀)).tendsto).comp hsub_c.tendsto)
        have hrp_at := ((hsub_c.rpow_const (p := γ + δ * (2 - γ) - 2)
          (Or.inl hts₀.ne')).const_mul M).tendsto
        refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa using (hrp_at.mul hw_at).add hT_at)
        filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds
          ⟨⟨hp₀.1.trans hp₀.2.1, hp₀.2.2⟩, ⟨hp₀.1, hp₀.2.1.trans hp₀.2.2⟩⟩] with p hp
        have htri : ‖T (s - p.1) (w p.2) - T (s - p₀.1) (w p₀.2)‖ ≤
            ‖T (s - p.1) (w p.2 - w p₀.2)‖ + ‖T (s - p.1) (w p₀.2) - T (s - p₀.1) (w p₀.2)‖ := by
          simpa [map_sub, sub_add_sub_cancel] using norm_add_le
            (T (s - p.1) (w p.2 - w p₀.2)) (T (s - p.1) (w p₀.2) - T (s - p₀.1) (w p₀.2))
        refine htri.trans ?_; gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hM _ ⟨sub_pos.mpr hp.1.2, by linarith [hp.1.1]⟩)
            (norm_nonneg _))
      exact (((((continuous_fst.sub continuous_snd).continuousAt.rpow_const
        (Or.inl (sub_pos.mpr hp₀.2.1).ne')).div_const _).smul hTw)).continuousWithinAt
    let K : ℝ → ℝ → X := fun τ σ ↦ Δ.indicator G (τ, σ)
    let C_bd : ℝ := s ^ (γ - 1) / Real.Gamma γ * M * weightedContinuousNorm μ 0 s w
    let b₁ : ℝ → ℝ := (Ioo 0 s).indicator fun τ ↦ (s - τ) ^ (-μ)
    let b₂ : ℝ → ℝ := (Ioo 0 s).indicator fun σ ↦ C_bd * σ ^ (-μ)
    have hb₁ : Integrable b₁ volume := (integrable_indicator_iff measurableSet_Ioo).mpr <|
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mp <| by
        simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := s) (by linarith : -1 < -μ)).comp_sub_left s).symm
    have hb₂ : Integrable b₂ volume := (integrable_indicator_iff measurableSet_Ioo).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -μ))).const_mul C_bd
    have hK_int : Integrable (uncurry K) (volume.prod volume) := by
      refine (hb₁.mul_prod hb₂).mono'
        ((aestronglyMeasurable_indicator_iff hΔ_open.measurableSet).mpr
          (hG_cont.aestronglyMeasurable hΔ_open.measurableSet)) (.of_forall fun p ↦ ?_)
      have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ_pos
      have hCbd_nn : 0 ≤ C_bd := mul_nonneg (mul_nonneg
        (div_nonneg (Real.rpow_nonneg hs.le _) hGγ.le) hM_pos.le)
        (weightedContinuousNorm_nonneg μ 0 s w)
      change ‖Δ.indicator G p‖ ≤ b₁ p.1 * b₂ p.2; by_cases hp : p ∈ Δ
      · have hτ : p.1 ∈ Ioo 0 s := ⟨hp.1.trans hp.2.1, hp.2.2⟩
        have hσ : p.2 ∈ Ioo 0 s := ⟨hp.1, hp.2.1.trans hp.2.2⟩
        have hwσ : ‖w p.2‖ ≤ weightedContinuousNorm μ 0 s w * p.2 ^ (-μ) := by
          have h1 := mul_le_mul_of_nonneg_left
            (norm_rpow_smul_le_weightedContinuousNorm hw_s ⟨hσ.1, hσ.2.le⟩)
            (Real.rpow_nonneg hσ.1.le (-μ))
          rwa [sub_zero, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hσ.1.le _), ← mul_assoc,
            ← Real.rpow_add hσ.1, neg_add_cancel, Real.rpow_zero, one_mul,
            mul_comm (p.2 ^ (-μ))] at h1
        have hTts : ‖T (s - p.1)‖ ≤ M * (s - p.1) ^ (-μ) := by
          simpa [show -μ = γ + δ * (2 - γ) - 2 by dsimp [μ]; ring] using
            hM (s - p.1) ⟨sub_pos.mpr hp.2.2, by linarith [hτ.1]⟩
        rw [indicator_of_mem hp]; dsimp only [G, b₁, b₂, C_bd]; rw [indicator_of_mem hτ,
          indicator_of_mem hσ, norm_smul,
          Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hp.2.1).le _) hGγ.le)]
        exact (mul_le_mul (div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_pos.mpr hp.2.1).le
            (by linarith [hp.1, hp.2.2]) (by linarith)) hGγ.le)
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hTts hwσ (norm_nonneg _)
            (mul_nonneg hM_pos.le (Real.rpow_nonneg (sub_pos.mpr hp.2.2).le _))))
          (norm_nonneg _) (div_nonneg (Real.rpow_nonneg hs.le _) hGγ.le)).trans_eq (by ring)
      · rw [indicator_of_notMem hp, norm_zero]; exact mul_nonneg (indicator_nonneg (s := Ioo 0 s)
          (fun _ h ↦ Real.rpow_nonneg (sub_pos.mpr h.2).le _) p.1) (indicator_nonneg (s := Ioo 0 s)
            (fun _ h ↦ mul_nonneg hCbd_nn (Real.rpow_nonneg h.1.le _)) p.2)
    have hslice_1 : ∀ τ ∈ Ioo 0 s, ∫ σ, K τ σ = T (s - τ) (riemannLiouvilleIntegral γ 0 w τ) :=
      fun τ hτ ↦ by
        rw [show (fun σ ↦ K τ σ) = (Ioo 0 τ).indicator
            (fun σ ↦ ((τ - σ) ^ (γ - 1) / Real.Gamma γ) • T (s - τ) (w σ)) from funext fun σ ↦ by
          change Δ.indicator G (τ, σ) = _; by_cases hσ : σ ∈ Ioo 0 τ
          · rw [indicator_of_mem (show (τ, σ) ∈ Δ from ⟨hσ.1, hσ.2, hτ.2⟩), indicator_of_mem hσ]
          · rw [indicator_of_notMem (fun (h : (τ, σ) ∈ Δ) ↦ hσ ⟨h.1, h.2.1⟩),
              indicator_of_notMem hσ],
          integral_indicator measurableSet_Ioo, riemannLiouvilleIntegral_def,
          ← (T (s - τ)).integral_comp_comm (riemannLiouvilleIntegrable_of_memWeightedContinuousOn
            hγ_pos hμ hw_s ⟨hτ.1.le, hτ.2.le⟩)]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (map_smul _ _ _).symm
    have hslice_2 : ∀ σ ∈ Ioo 0 s, ∫ τ, K τ σ = opRLIntegralVal γ T (s - σ) (w σ) := fun σ hσ ↦ by
      rw [show (fun τ ↦ K τ σ) = (Ioo σ s).indicator
          (fun τ ↦ ((τ - σ) ^ (γ - 1) / Real.Gamma γ) • T (s - τ) (w σ)) from funext fun τ ↦ by
        change Δ.indicator G (τ, σ) = _; by_cases hτ : τ ∈ Ioo σ s
        · rw [indicator_of_mem (show (τ, σ) ∈ Δ from ⟨hσ.1, hτ.1, hτ.2⟩), indicator_of_mem hτ]
        · rw [indicator_of_notMem (fun (h : (τ, σ) ∈ Δ) ↦ hτ ⟨h.2.1, h.2.2⟩),
            indicator_of_notMem hτ],
        integral_indicator measurableSet_Ioo, opRLIntegralVal_def, riemannLiouvilleIntegral_def,
        ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hσ.2.le,
        ← intervalIntegral.integral_of_le (sub_pos.mpr hσ.2).le]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u ↦ ((s - σ - u) ^ (γ - 1) / Real.Gamma γ) • T u (w σ)) s (a := σ) (b := s)
      simp only [sub_self] at hcomp; rw [← hcomp]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [show s - σ - (s - τ) = τ - σ by ring]
    have hEq : (∫ τ in Ioo 0 s, T (s - τ) (riemannLiouvilleIntegral γ 0 w τ)) =
        ∫ σ in Ioo 0 s, opRLIntegralVal γ T (s - σ) (w σ) := by
      have hl : (∫ τ, ∫ σ, K τ σ) =
          ∫ τ in Ioo 0 s, T (s - τ) (riemannLiouvilleIntegral γ 0 w τ) := by
        rw [← integral_indicator measurableSet_Ioo]; congr 1; ext τ; by_cases hτ : τ ∈ Ioo 0 s
        · rw [indicator_of_mem hτ, hslice_1 τ hτ]
        · rw [indicator_of_notMem hτ, show (fun σ ↦ K τ σ) = fun _ ↦ 0 from funext fun _ ↦
            indicator_of_notMem (s := Δ) (fun h ↦ hτ ⟨h.1.trans h.2.1, h.2.2⟩) G, integral_zero]
      have hr : (∫ σ, ∫ τ, K τ σ) = ∫ σ in Ioo 0 s, opRLIntegralVal γ T (s - σ) (w σ) := by
        rw [← integral_indicator measurableSet_Ioo]; congr 1; ext σ; by_cases hσ : σ ∈ Ioo 0 s
        · rw [indicator_of_mem hσ, hslice_2 σ hσ]
        · rw [indicator_of_notMem hσ, show (fun τ ↦ K τ σ) = fun _ ↦ 0 from funext fun _ ↦
            indicator_of_notMem (s := Δ) (fun h ↦ hσ ⟨h.1, h.2.1.trans h.2.2⟩) G, integral_zero]
      rw [← hl, ← hr, integral_integral_swap hK_int]
    have hcomp : riemannLiouvilleIntegral (γ + δ * (2 - γ) - 1) 0
        (riemannLiouvilleIntegral γ 0 w) s = riemannLiouvilleIntegral β 0 w s := by
      rw [riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn
        hsin_pos hγ_pos hμ hw_s ⟨hs.le, le_rfl⟩]; congr 1; dsimp [β]; ring
    rw [← hcomp, riemannLiouvilleIntegral_def,
      setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ (by
        obtain ⟨hm, hwτ⟩ := hw_eq τ hτ.1
        have hc := hT.2.2.2 (sub_pos.mpr hτ.2) ⟨riemannLiouvilleIntegral γ 0 w τ, hm⟩
        rw [← hwτ, rlKernel_def] at hc; rw [hc, add_sub_cancel_right] :
        ((s - τ) ^ ((γ + δ * (2 - γ) - 1) - 1) / Real.Gamma (γ + δ * (2 - γ) - 1)) •
          riemannLiouvilleIntegral γ 0 w τ =
        T (s - τ) (riemannLiouvilleIntegral γ 0 w τ) - opRLIntegralVal γ T (s - τ) (w τ)),
      integral_sub ((hK_int.integral_prod_left.integrableOn).congr_fun hslice_1 measurableSet_Ioo)
        ((hK_int.integral_prod_right.integrableOn).congr_fun hslice_2 measurableSet_Ioo),
      hEq, sub_self]
  intro t ht; have h34_0 : 0 < (3 : ℝ) / 4 := by norm_num
  have hinj : ∀ g : ℝ → X, MemWeightedContinuousOn μ 0 t g →
      EqOn (riemannLiouvilleIntegral (3 / 4) 0 g) 0 (Ioc 0 t) → EqOn g 0 (Ioc 0 t) :=
    fun g hg hJg ↦ eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_of_memWeightedContinuousOn
      h34_0 (by norm_num) hμ hg hJg
  have hw₀ := hw_mem t ht; have hw₁ := memWeightedContinuousOn_riemannLiouvilleIntegral h34_0 hμ hw₀
  have hw₂ := memWeightedContinuousOn_riemannLiouvilleIntegral h34_0 hμ hw₁
  have hw₃ := memWeightedContinuousOn_riemannLiouvilleIntegral h34_0 hμ hw₂
  refine hinj w hw₀ (hinj _ hw₁ (hinj _ hw₂ (hinj _ hw₃ fun s hs ↦ ?_))) ⟨ht, le_rfl⟩
  rw [riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn h34_0 h34_0 hμ hw₂ ⟨hs.1.le, hs.2⟩,
    riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn (by norm_num) h34_0 hμ hw₁ ⟨hs.1.le,
      hs.2⟩, riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn (by norm_num) h34_0 hμ hw₀
      ⟨hs.1.le, hs.2⟩, show (3 : ℝ) / 4 + 3 / 4 + 3 / 4 + 3 / 4 = 3 by norm_num]
  have hc := riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn h3β_pos hβ_pos hμ hw₀
    ⟨hs.1.le, hs.2⟩
  rw [sub_add_cancel] at hc; rw [← hc, riemannLiouvilleIntegral_congr (g := 0)
    (fun u hu ↦ hRL_β_zero u hu.1), riemannLiouvilleIntegral_zero]; rfl
/-- For any closed, densely defined linear operator $B : D(B) \subseteq X \to X$ on a real Banach
space $X$, a family $\{T(t)\}_{t > 0}$ is a Hilfer solution operator for $B$ if and only if $T$ is a
general fractional cosine family of order $\gamma$ and type $\delta$ whose generator equals $B$. -/
theorem isHilferSolutionOperator_iff_isFractionalCosineFamily {γ δ : ℝ} {B : X →ₗ.[ℝ] X}
    {T : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hB_closed : B.IsClosed) (hB_dense : Dense (B.domain : Set X)) :
    IsHilferSolutionOperator γ δ B T ↔
      IsFractionalCosineFamily γ δ T ∧ fractionalCosineGenerator γ δ T = B := by
  refine ⟨fun hT ↦ ?_, fun ⟨hC, hB⟩ ↦ hB ▸
    isHilferSolutionOperator_of_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hC⟩
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ₁; have hμ_lt := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀
  have hG : Real.Gamma (γ + δ * (2 - γ) - 1) ≠ 0 := (Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀).ne'
  have hT_rl : ∀ t > 0, ∀ z : X, RiemannLiouvilleIntegrable γ 0 (fun s ↦ T s z) t := fun t ht z ↦
    riemannLiouvilleIntegrable_of_memWeightedContinuousOn hγ_pos hμ_lt
      (memWeightedContinuousOn_of_solutionOp hγ₁ hγ₂ hδ₀ hT t z) ⟨ht.le, le_rfl⟩
  have hB_J : ∀ t > 0, ∀ x : X, ∃ hm : opRLIntegralVal γ T t x ∈ B.domain,
      B ⟨opRLIntegralVal γ T t x, hm⟩ = T t x - rlKernel (γ + δ * (2 - γ) - 1) t • x :=
    fun t ht x ↦ by
      obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hB_dense x)
      have hlim1 : Tendsto (fun n ↦ opRLIntegralVal γ T t (u n)) atTop
          (𝓝 (opRLIntegralVal γ T t x)) := by
        simpa only [Function.comp_def, opRLIntegralCLM_solutionOp_apply hγ₁ hγ₂ hδ₀ hT hγ_pos t]
          using ((opRLIntegralCLM γ T t).continuous.tendsto x).comp hu_lim
      have hlim2 : Tendsto (fun n ↦ T t (u n) - rlKernel (γ + δ * (2 - γ) - 1) t • u n) atTop
          (𝓝 (T t x - rlKernel (γ + δ * (2 - γ) - 1) t • x)) :=
        (((T t).continuous.tendsto x).comp hu_lim).sub (hu_lim.const_smul _)
      exact graph_mem_extract <| hB_closed.mem_of_tendsto (hlim1.prodMk_nhds hlim2)
        (.of_forall fun n ↦ by
          obtain ⟨hm, happ⟩ := opRLIntegralVal_mem_and_apply_of_isClosed hB_closed (hu_mem n)
            (fun s hs ↦ hT.2.2.1 hs.1 ⟨u n, hu_mem n⟩) (hT_rl t ht _) (hT_rl t ht _)
          refine (B.mem_graph_iff).mpr ⟨⟨opRLIntegralVal γ T t (u n), hm⟩, rfl, ?_⟩
          dsimp only; rw [happ, hT.2.2.2 ht ⟨u n, hu_mem n⟩, add_sub_cancel_left])
  have hfunc : ∀ ⦃t s : ℝ⦄, 0 < t → 0 < s → ∀ x : X,
      T s (opRLIntegralVal γ T t x) - opRLIntegralVal γ T s (T t x) =
        rlKernel (γ + δ * (2 - γ) - 1) s • opRLIntegralVal γ T t x -
          rlKernel (γ + δ * (2 - γ) - 1) t • opRLIntegralVal γ T s x := fun t s ht hs x ↦ by
    obtain ⟨hm, hBz⟩ := hB_J t ht x; have h1 := hT.2.2.2 hs ⟨opRLIntegralVal γ T t x, hm⟩
    rw [hBz, opRLIntegralVal_map_sub (hT_rl s hs _) (hT_rl s hs _), opRLIntegralVal_map_smul] at h1
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [h1]; abel)
  have hcomm : ∀ ⦃t s : ℝ⦄, 0 < t → 0 < s → (T t).comp (T s) = (T s).comp (T t) :=
    fun t s ht hs ↦ by
      have hcomm_J : ∀ r > 0, ∀ x : X,
          T r (opRLIntegralVal γ T s x) = opRLIntegralVal γ T s (T r x) := fun r hr x ↦ by
        let w : ℝ → X := fun τ ↦ T τ (opRLIntegralVal γ T s x) - opRLIntegralVal γ T s (T τ x)
        have hw_mem : ∀ R > 0, MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 R w := fun R _ ↦ by
          refine (memWeightedContinuousOn_of_solutionOp hγ₁ hγ₂ hδ₀ hT R _).sub ?_
          obtain ⟨g, hg, hfg⟩ := memWeightedContinuousOn_of_solutionOp hγ₁ hγ₂ hδ₀ hT R x
          exact ⟨fun τ ↦ opRLIntegralCLM γ T s (g τ),
            (opRLIntegralCLM γ T s).continuous.comp_continuousOn hg, fun τ hτ ↦ by
              dsimp only; rw [hfg τ hτ, map_smul,
                opRLIntegralCLM_solutionOp_apply hγ₁ hγ₂ hδ₀ hT hγ_pos s]⟩
        have hw_eq : ∀ τ > 0, ∃ hm : riemannLiouvilleIntegral γ 0 w τ ∈ B.domain,
            w τ = B ⟨riemannLiouvilleIntegral γ 0 w τ, hm⟩ := fun τ hτ ↦ by
          have hJ_int : RiemannLiouvilleIntegrable γ 0 (fun σ ↦ opRLIntegralVal γ T s (T σ x)) τ :=
            ((opRLIntegralCLM γ T s).integrable_comp (hT_rl τ hτ x)).congr (.of_forall fun _ ↦ by
              dsimp only; rw [map_smul, opRLIntegralCLM_solutionOp_apply hγ₁ hγ₂ hδ₀ hT hγ_pos s])
          have hRL_w : riemannLiouvilleIntegral γ 0 w τ =
              opRLIntegralVal γ T τ (opRLIntegralVal γ T s x) -
                opRLIntegralVal γ T s (opRLIntegralVal γ T τ x) := by
            rw [show w = (fun σ ↦ T σ (opRLIntegralVal γ T s x)) -
                fun σ ↦ opRLIntegralVal γ T s (T σ x) from rfl,
              riemannLiouvilleIntegral_sub (hT_rl τ hτ _) hJ_int, opRLIntegralVal_def]; congr 1
            rw [riemannLiouvilleIntegral_def, ← opRLIntegralCLM_solutionOp_apply hγ₁ hγ₂ hδ₀ hT
              hγ_pos s, opRLIntegralVal_def, riemannLiouvilleIntegral_def,
              ← (opRLIntegralCLM γ T s).integral_comp_comm (hT_rl τ hτ x)]
            exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
              rw [map_smul, opRLIntegralCLM_solutionOp_apply hγ₁ hγ₂ hδ₀ hT hγ_pos s]
          obtain ⟨hm1, hB1⟩ := hB_J τ hτ (opRLIntegralVal γ T s x)
          obtain ⟨hm2, hB2⟩ := hB_J s hs (opRLIntegralVal γ T τ x)
          refine ⟨hRL_w ▸ Submodule.sub_mem _ hm1 hm2, ?_⟩
          have hlin : B ⟨_, hRL_w ▸ Submodule.sub_mem _ hm1 hm2⟩ = B ⟨_, hm1⟩ - B ⟨_, hm2⟩ := by
            rw [← B.map_sub ⟨_, hm1⟩ ⟨_, hm2⟩]; exact congrArg B (Subtype.ext hRL_w)
          rw [hlin, hB1, hB2]; dsimp only [w]
          have h' := sub_eq_sub_iff_add_eq_add.mp (hfunc hτ hs x)
          rw [show T s (opRLIntegralVal γ T τ x) - rlKernel (γ + δ * (2 - γ) - 1) s •
              opRLIntegralVal γ T τ x = opRLIntegralVal γ T s (T τ x) -
                rlKernel (γ + δ * (2 - γ) - 1) τ • opRLIntegralVal γ T s x from
            sub_eq_sub_iff_add_eq_add.mpr (by abel_nf at h' ⊢; exact h')]; abel
        exact sub_eq_zero.mp (eq_zero_of_mild_solutionOp_zero hγ₁ hγ₂ hδ₀ hδ₁ hT hw_mem hw_eq r hr)
      have hdom_comm : ∀ x ∈ B.domain, T t (T s x) = T s (T t x) := fun x _ ↦ by
        obtain ⟨hm1, hB1⟩ := hB_J s hs x; obtain ⟨hm2, hB2⟩ := hB_J s hs (T t x)
        have hBeq : B ⟨T t (opRLIntegralVal γ T s x), (hT.2.2.1 ht ⟨_, hm1⟩).1⟩ =
            B ⟨opRLIntegralVal γ T s (T t x), hm2⟩ := congrArg B (Subtype.ext (hcomm_J t ht x))
        rw [(hT.2.2.1 ht ⟨_, hm1⟩).2, hB1, hB2, map_sub, map_smul] at hBeq
        exact sub_left_inj.mp hBeq
      ext x; obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hB_dense x)
      exact tendsto_nhds_unique ((((T t).comp (T s)).continuous.tendsto x).comp hu_lim)
        (((((T s).comp (T t)).continuous.tendsto x).comp hu_lim).congr fun n ↦
          (hdom_comm (u n) (hu_mem n)).symm)
  have hC : IsFractionalCosineFamily γ δ T :=
    isFractionalCosineFamily_iff.mpr ⟨hT.1, fun x ↦
      ((hT.2.1 x).const_smul (Real.Gamma (γ + δ * (2 - γ) - 1))⁻¹).congr fun t ↦ by
        rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hG, one_mul], hcomm, hfunc⟩
  refine ⟨hC, LinearPMap.ext_iff.mpr ⟨?_, fun {x} _ hx2 ↦ fractionalCosineGenerator_apply_iff.mpr <|
    (tendsto_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC (B ⟨x, hx2⟩)).congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
        rw [hT.2.2.2 ht ⟨x, hx2⟩, add_sub_cancel_left])⟩⟩
  ext x; constructor
  · rintro ⟨y, hy⟩; have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    refine LinearPMap.mem_domain_of_mem_graph <| hB_closed.mem_of_tendsto
      ((tendsto_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC x).prodMk_nhds hy) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); obtain ⟨hm, hBt⟩ := hB_J t ht x
    let c : ℝ := Real.Gamma (2 * γ + δ * (2 - γ) - 1) * t ^ (2 - 2 * γ - δ * (2 - γ))
    exact (B.mem_graph_iff).mpr ⟨c • ⟨opRLIntegralVal γ T t x, hm⟩,
      by simp [c, smul_smul], by dsimp only; rw [B.map_smul, hBt]; simp [c, smul_smul]⟩
  · exact fun hx ↦ ⟨B ⟨x, hx⟩, (tendsto_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC (B ⟨x, hx⟩)).congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
        rw [hT.2.2.2 ht ⟨x, hx⟩, add_sub_cancel_left])⟩
end SolutionOperatorCharacterization

end Papers.arxiv_1907_11470
