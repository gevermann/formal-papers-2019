module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Billiard, Maxime Derex,
   Ludovic Maisonneuve, and Thomas Rey, "Convergence of knowledge in a cultural evolution
   model with population structure, random social learning and credibility biases",
   arXiv:1911.05482 (v1), https://arxiv.org/abs/1911.05482. Original paper copyright (c) 2019
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_1911_05482.SampleError

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.Moments.Bernstein

/-!
# Covering-Number Concentration Inequality for Empirical Risk Minimization

This file formalizes the covering-number concentration inequality (`prop:proba`) for empirical risk
minimization over a nonempty compact convex family `ℱ ⊆ C(ℰ, V)` on an i.i.d. product measure
`Measure.pi (fun _ ↦ ρ)` using Bernstein's inequality and minimal finite `ε`-covers.

## Main declarations

* `Papers.arxiv_1911_05482.measureReal_integral_norm_sub_sq_le_ge`: high-probability
  concentration bound `1 - N(ℱ, η / (24 M)) exp(-m η / (288 M^2))` for the `L^2(ρ_ℰ)` excess
  error of any empirical target selector over `ℱ`.

## Source correspondence

Corresponds to `prop:proba` in Section 3.4 ("Learning theory") of `arXiv:1911.05482v1`.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_1911_05482

private lemma abs_norm_sub_sq_sub_le {V : Type*} [SeminormedAddCommGroup V] (u v c : V) :
    |‖u - c‖ ^ 2 - ‖v - c‖ ^ 2| ≤ (‖u - c‖ + ‖v - c‖) * ‖u - v‖ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u - c‖ + ‖v - c‖)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    |‖u - c‖ - ‖v - c‖| ≤ ‖(u - c) - (v - c)‖ := abs_norm_sub_norm_le _ _
    _ = ‖u - v‖ := by congr 1; abel

section CompactSetting

variable {ℰ V : Type*} [MetricSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma memLp_continuousMap_fst (ρ : Measure (ℰ × V)) [IsFiniteMeasure ρ] (f : C(ℰ, V)) :
    MemLp (fun z : ℰ × V ↦ f z.1) 2 ρ :=
  MemLp.of_bound (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun z ↦ f.norm_coe_le_norm z.1)

private lemma integrable_norm_sub_sq_continuousMap {ρ : Measure (ℰ × V)} [IsFiniteMeasure ρ]
    (hc : MemLp Prod.snd 2 ρ) (f : C(ℰ, V)) :
    Integrable (fun z : ℰ × V ↦ ‖(f : ℰ → V) z.1 - z.2‖ ^ 2) ρ :=
  ((memLp_continuousMap_fst ρ f).sub hc).norm.integrable_sq


/-! ### Covering-number concentration inequality (`prop:proba`) -/

section Concentration

omit [OpensMeasurableSpace ℰ] [BorelSpace V] in
/-- Lifts a pointwise-in-`f` almost-everywhere bound `‖f(e) - c‖ ≤ M` over a nonempty subset
`ℱ ⊆ C(ℰ, V)` to a simultaneous almost-everywhere bound over all `f ∈ ℱ`. -/
private lemma ae_forall_norm_sub_le {ρ : Measure (ℰ × V)} {ℱ : Set C(ℰ, V)}
    (hℱ_ne : ℱ.Nonempty) {M : ℝ}
    (hbound : ∀ f ∈ ℱ, ∀ᵐ z ∂ρ, ‖(f : ℰ → V) z.1 - z.2‖ ≤ M) :
    ∀ᵐ z ∂ρ, ∀ f ∈ ℱ, ‖(f : ℰ → V) z.1 - z.2‖ ≤ M := by
  have _ : Nonempty ℱ := hℱ_ne.to_subtype
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℱ
  have hae_seq : ∀ᵐ z ∂ρ, ∀ n : ℕ, ‖(d n : C(ℰ, V)) z.1 - z.2‖ ≤ M :=
    ae_all_iff.mpr fun n ↦ hbound _ (d n).2
  filter_upwards [hae_seq] with z hz f hf
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let U : Set ℱ := {y : ℱ | dist (y : C(ℰ, V)) f < ε}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  obtain ⟨n, hn⟩ := hd.exists_mem_open hU_open ⟨⟨f, hf⟩, by simp [U, hε]⟩
  have hn' : ‖f - (d n : C(ℰ, V))‖ < ε := by
    have hdist : dist (d n : C(ℰ, V)) f < ε := hn
    rwa [dist_comm, dist_eq_norm] at hdist
  have hstep1 : ‖(f : ℰ → V) z.1 - (d n : C(ℰ, V)) z.1‖ ≤ ‖f - (d n : C(ℰ, V))‖ :=
    (f - (d n : C(ℰ, V))).norm_coe_le_norm z.1
  calc
    ‖(f : ℰ → V) z.1 - z.2‖
      ≤ ‖(f : ℰ → V) z.1 - (d n : C(ℰ, V)) z.1‖ + ‖(d n : C(ℰ, V)) z.1 - z.2‖ := by
        simpa using norm_add_le ((f : ℰ → V) z.1 - (d n : C(ℰ, V)) z.1)
          ((d n : C(ℰ, V)) z.1 - z.2)
    _ ≤ ‖f - (d n : C(ℰ, V))‖ + M := add_le_add hstep1 (hz n)
    _ < M + ε := by linarith

/-- Single-function Bernstein tail bound for the excess risk relative to `f_ℱ`. -/
private lemma bernstein_excess_risk_tail {ρ : Measure (ℰ × V)} [IsProbabilityMeasure ρ]
    (hc : MemLp Prod.snd 2 ρ) {ℱ : Set C(ℰ, V)} (hℱ_conv : Convex ℝ ℱ)
    {M : ℝ} (hM : 0 < M) (hbound_unif : ∀ᵐ z ∂ρ, ∀ f ∈ ℱ, ‖(f : ℰ → V) z.1 - z.2‖ ≤ M)
    {f_ℱ g : C(ℰ, V)} (htarget : IsTargetFunction ρ ℱ f_ℱ) (hg : g ∈ ℱ)
    {m : ℕ} {η : ℝ} (hη : 0 < η)
    (hμ_ge : (1 / 2 : ℝ) * η ≤ leastSquareError ρ g - leastSquareError ρ f_ℱ) :
    let Pn : Measure (Fin m → ℰ × V) := Measure.pi fun _ ↦ ρ
    let μ_g : ℝ := leastSquareError ρ g - leastSquareError ρ f_ℱ
    let X : Fin m → (Fin m → ℰ × V) → ℝ := fun k S ↦
      μ_g - (‖(g : ℰ → V) (S k).1 - (S k).2‖ ^ 2 - ‖(f_ℱ : ℰ → V) (S k).1 - (S k).2‖ ^ 2)
    Pn.real {S | (m : ℝ) * ((1 / 2 : ℝ) * μ_g) ≤ ∑ k : Fin m, X k S} ≤
      Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) := by
  intro Pn μ_g X
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.exp_zero, probReal_univ]
  have hμ_pos : 0 < μ_g := lt_of_lt_of_le (by positivity) hμ_ge
  let ξ : ℰ × V → ℝ :=
    fun z ↦ ‖(g : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(f_ℱ : ℰ → V) z.1 - z.2‖ ^ 2
  let h_single : ℰ × V → ℝ := fun z ↦ μ_g - ξ z
  have hξ_meas : Measurable ξ :=
    (((g.continuous.measurable.comp measurable_fst).sub measurable_snd).norm.pow_const 2).sub
      (((f_ℱ.continuous.measurable.comp measurable_fst).sub measurable_snd).norm.pow_const 2)
  have hh_meas : Measurable h_single := measurable_const.sub hξ_meas
  have hξ_abs : ∀ᵐ z ∂ρ, |ξ z| ≤ M ^ 2 := by
    filter_upwards [hbound_unif] with z hz
    have h1 : 0 ≤ ‖(g : ℰ → V) z.1 - z.2‖ ^ 2 := sq_nonneg _
    have h2 : ‖(g : ℰ → V) z.1 - z.2‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hz g hg) 2
    have h3 : 0 ≤ ‖(f_ℱ : ℰ → V) z.1 - z.2‖ ^ 2 := sq_nonneg _
    have h4 : ‖(f_ℱ : ℰ → V) z.1 - z.2‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hz f_ℱ htarget.1) 2
    exact abs_le.mpr ⟨by dsimp [ξ]; linarith, by dsimp [ξ]; linarith⟩
  have hξ_int : Integrable ξ ρ :=
    (integrable_norm_sub_sq_continuousMap hc g).sub
      (integrable_norm_sub_sq_continuousMap hc f_ℱ)
  have hξ_mean : ∫ z, ξ z ∂ρ = μ_g := by
    dsimp [ξ, μ_g]
    rw [integral_sub (integrable_norm_sub_sq_continuousMap hc g)
      (integrable_norm_sub_sq_continuousMap hc f_ℱ),
      ← leastSquareError_def, ← leastSquareError_def]
  have hμ_le_M2 : μ_g ≤ M ^ 2 := by
    rw [← hξ_mean]
    refine (integral_mono_ae hξ_int (integrable_const (M ^ 2)) ?_).trans_eq
      (by simp [probReal_univ])
    filter_upwards [hξ_abs] with z hz using (le_abs_self _).trans hz
  have hh_abs : ∀ᵐ z ∂ρ, |h_single z| ≤ 2 * M ^ 2 := by
    filter_upwards [hξ_abs] with z hz
    rw [abs_le] at hz ⊢; dsimp [h_single]; exact ⟨by linarith, by linarith⟩
  have h_indep : iIndepFun X Pn :=
    iIndepFun_pi (X := fun _ : Fin m ↦ h_single) fun _ ↦ hh_meas.aemeasurable
  have hX_lp : ∀ k ∈ (Finset.univ : Finset (Fin m)), MemLp (X k) 2 Pn := by
    intro k _
    refine MemLp.of_bound (hh_meas.comp (measurable_pi_apply k)).aestronglyMeasurable
      (2 * M ^ 2) ?_
    filter_upwards [(measurePreserving_eval (fun _ : Fin m ↦ ρ) k).quasiMeasurePreserving.ae hh_abs]
      with S hS
    simpa [Real.norm_eq_abs] using hS
  have hX_mean : ∀ k ∈ (Finset.univ : Finset (Fin m)), Pn[X k] = 0 := by
    intro k _
    change ∫ S, h_single (S k) ∂Pn = 0
    rw [integral_comp_eval (μ := fun _ : Fin m ↦ ρ) (i := k) hh_meas.aestronglyMeasurable]
    dsimp [h_single]
    rw [integral_sub (integrable_const _) hξ_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul, hξ_mean, sub_self]
  have hX_le : ∀ k ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ S ∂Pn, X k S ≤ 2 * M ^ 2 := by
    intro k _
    filter_upwards [(measurePreserving_eval (fun _ : Fin m ↦ ρ) k).quasiMeasurePreserving.ae hh_abs]
      with S hS using (le_abs_self _).trans hS
  have h_var_single : ∫ z, (h_single z) ^ 2 ∂ρ ≤ 4 * M ^ 2 * μ_g := by
    have hξ2_int : Integrable (fun z ↦ (ξ z) ^ 2) ρ := by
      refine (MemLp.of_bound hξ_meas.aestronglyMeasurable (M ^ 2) ?_).integrable_sq
      filter_upwards [hξ_abs] with z hz using by simpa [Real.norm_eq_abs] using hz
    have hh2_le_ξ2 : ∫ z, (h_single z) ^ 2 ∂ρ ≤ ∫ z, (ξ z) ^ 2 ∂ρ := by
      have hexp : (fun z ↦ (h_single z) ^ 2) = fun z ↦ (μ_g ^ 2 - 2 * μ_g * ξ z) + (ξ z) ^ 2 := by
        ext z; dsimp [h_single]; ring
      have hint₁ : Integrable (fun z ↦ μ_g ^ 2 - 2 * μ_g * ξ z) ρ :=
        (integrable_const _).sub (hξ_int.const_mul (2 * μ_g))
      rw [hexp, integral_add hint₁ hξ2_int,
        integral_sub (integrable_const _) (hξ_int.const_mul (2 * μ_g)),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hξ_mean]
      nlinarith [sq_nonneg μ_g]
    have hξ2_le : ∫ z, (ξ z) ^ 2 ∂ρ ≤
        4 * M ^ 2 * ∫ e, ‖(g : ℰ → V) e - f_ℱ e‖ ^ 2 ∂(ρ.map Prod.fst) := by
      have hw_int : Integrable (fun z : ℰ × V ↦ 4 * M ^ 2 * ‖(g : ℰ → V) z.1 - f_ℱ z.1‖ ^ 2) ρ :=
        (((memLp_continuousMap_fst ρ g).sub
          (memLp_continuousMap_fst ρ f_ℱ)).norm.integrable_sq).const_mul (4 * M ^ 2)
      have hmap : ∫ z, ‖(g : ℰ → V) z.1 - f_ℱ z.1‖ ^ 2 ∂ρ =
          ∫ e, ‖(g : ℰ → V) e - f_ℱ e‖ ^ 2 ∂(ρ.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable
          (f := fun e : ℰ ↦ ‖(g : ℰ → V) e - f_ℱ e‖ ^ 2)
          (((g - f_ℱ).continuous.norm.pow 2).aestronglyMeasurable)).symm
      calc
        ∫ z, (ξ z) ^ 2 ∂ρ ≤ ∫ z, 4 * M ^ 2 * ‖(g : ℰ → V) z.1 - f_ℱ z.1‖ ^ 2 ∂ρ := by
          refine integral_mono_ae hξ2_int hw_int ?_
          filter_upwards [hbound_unif] with z hz
          have hdiff : |ξ z| ≤ 2 * M * ‖(g : ℰ → V) z.1 - f_ℱ z.1‖ := by
            calc
              |ξ z| ≤ (‖(g : ℰ → V) z.1 - z.2‖ + ‖(f_ℱ : ℰ → V) z.1 - z.2‖) *
                  ‖(g : ℰ → V) z.1 - f_ℱ z.1‖ := abs_norm_sub_sq_sub_le _ _ _
              _ ≤ (2 * M) * ‖(g : ℰ → V) z.1 - f_ℱ z.1‖ :=
                  mul_le_mul_of_nonneg_right (by linarith [hz g hg, hz f_ℱ htarget.1])
                    (norm_nonneg _)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          rw [sq_abs] at hsq
          exact hsq.trans_eq (by ring)
        _ = 4 * M ^ 2 * ∫ e, ‖(g : ℰ → V) e - f_ℱ e‖ ^ 2 ∂(ρ.map Prod.fst) := by
          rw [integral_const_mul, hmap]
    have hconv_ineq := integral_norm_sub_sq_le_leastSquareError_sub hc hℱ_conv htarget hg
    exact hh2_le_ξ2.trans (hξ2_le.trans (mul_le_mul_of_nonneg_left hconv_ineq (by positivity)))
  set ε_b : ℝ := (m : ℝ) * ((1 / 2 : ℝ) * μ_g)
  have hε_pos : 0 < ε_b := by positivity
  have hbern := h_indep.measureReal_sum_ge_le_of_ae_le
    (s := Finset.univ) (b := 2 * M ^ 2) (ε := ε_b) hX_lp hX_mean hX_le hε_pos.le
  refine hbern.trans (Real.exp_le_exp.mpr ?_)
  set v : ℝ := ∑ k : Fin m, ∫ S, (X k S) ^ 2 ∂Pn
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_le : v ≤ (m : ℝ) * (4 * M ^ 2 * μ_g) := by
    calc
      v = ∑ _k : Fin m, ∫ z, (h_single z) ^ 2 ∂ρ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact integral_comp_eval (μ := fun _ : Fin m ↦ ρ) (i := k)
          (f := fun z ↦ (h_single z) ^ 2) (hh_meas.pow_const 2).aestronglyMeasurable
      _ ≤ ∑ _k : Fin m, (4 * M ^ 2 * μ_g) := Finset.sum_le_sum fun _ _ ↦ h_var_single
      _ = (m : ℝ) * (4 * M ^ 2 * μ_g) := by simp [nsmul_eq_mul]
  have hden_pos : 0 < 2 * (v + 2 * M ^ 2 * ε_b / 3) := by positivity
  have hden_le : 2 * (v + 2 * M ^ 2 * ε_b / 3) ≤ 10 * (m : ℝ) * M ^ 2 * μ_g := by
    dsimp [ε_b]
    nlinarith [hv_le]
  rw [neg_div, neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
  calc
    ((m : ℝ) * η / (288 * M ^ 2)) * (2 * (v + 2 * M ^ 2 * ε_b / 3))
      ≤ ((m : ℝ) * η / (288 * M ^ 2)) * (10 * (m : ℝ) * M ^ 2 * μ_g) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
    _ = (5 / 144 : ℝ) * (m : ℝ) ^ 2 * η * μ_g := by
        field_simp [hM.ne']
        ring
    _ ≤ (5 / 144 : ℝ) * (m : ℝ) ^ 2 * (2 * μ_g) * μ_g :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : η ≤ 2 * μ_g) (by positivity)) hμ_pos.le
    _ ≤ ε_b ^ 2 := by
        dsimp [ε_b]
        nlinarith [sq_nonneg ((m : ℝ) * μ_g)]

/-- Deterministic cover discretization step: if `S` satisfies the uniform bound `M`, `f_S S` is an
empirical target, and the `L^2(ρ_ℰ)` error exceeds `η`, then some cover center `g ∈ C_fin`
triggers the Bernstein excess-risk event. -/
private lemma mem_badCover_of_gt {ρ : Measure (ℰ × V)} [IsProbabilityMeasure ρ]
    (hc : MemLp Prod.snd 2 ρ) {ℱ : Set C(ℰ, V)} (hℱ_conv : Convex ℝ ℱ)
    {M : ℝ} (hM : 0 < M) (hbound_unif : ∀ᵐ z ∂ρ, ∀ f ∈ ℱ, ‖(f : ℰ → V) z.1 - z.2‖ ≤ M)
    {f_ℱ : C(ℰ, V)} (htarget : IsTargetFunction ρ ℱ f_ℱ)
    {m : ℕ} (hm : 0 < m) {S : Fin m → ℰ × V}
    (hSG : ∀ k : Fin m, ∀ f ∈ ℱ, ‖(f : ℰ → V) (S k).1 - (S k).2‖ ≤ M)
    {f_S_val : C(ℰ, V)} (hemp_S : IsEmpiricalTarget S ℱ f_S_val)
    {η : ℝ} (hη : 0 < η)
    (hη_lt : η < ∫ e, ‖(f_S_val : ℰ → V) e - f_ℱ e‖ ^ 2 ∂(ρ.map Prod.fst))
    {C_fin : Finset C(ℰ, V)} (hC_sub : ∀ g ∈ C_fin, g ∈ ℱ)
    (hC_cov : Metric.IsCover ⟨η / (24 * M), by positivity⟩ ℱ (C_fin : Set C(ℰ, V))) :
    ∃ g ∈ C_fin,
      (1 / 2 : ℝ) * η ≤ leastSquareError ρ g - leastSquareError ρ f_ℱ ∧
      (m : ℝ) * ((1 / 2 : ℝ) * (leastSquareError ρ g - leastSquareError ρ f_ℱ)) ≤
        ∑ k : Fin m,
          ((leastSquareError ρ g - leastSquareError ρ f_ℱ) -
            (‖(g : ℰ → V) (S k).1 - (S k).2‖ ^ 2 -
              ‖(f_ℱ : ℰ → V) (S k).1 - (S k).2‖ ^ 2)) := by
  have hfS_mem : f_S_val ∈ ℱ := hemp_S.1
  have hex_fS : η < leastSquareError ρ f_S_val - leastSquareError ρ f_ℱ :=
    hη_lt.trans_le (integral_norm_sub_sq_le_leastSquareError_sub hc hℱ_conv htarget hfS_mem)
  have hemp_fS : empiricalError S f_S_val - empiricalError S f_ℱ ≤ 0 :=
    sub_nonpos.mpr (hemp_S.2 f_ℱ htarget.1)
  obtain ⟨g, hg_fin_set, hg_edist⟩ := hC_cov hfS_mem
  have hg_fin : g ∈ C_fin := Finset.mem_coe.mp hg_fin_set
  have hg_mem : g ∈ ℱ := hC_sub g hg_fin
  have hg_dist : ‖f_S_val - g‖ ≤ η / (24 * M) := by
    rw [← dist_eq_norm, dist_edist]
    exact (ENNReal.toReal_le_toReal (edist_ne_top _ _) ENNReal.coe_ne_top).mpr hg_edist
  have hpt_lip : ∀ z : ℰ × V,
      ‖(f_S_val : ℰ → V) z.1 - z.2‖ ≤ M → ‖(g : ℰ → V) z.1 - z.2‖ ≤ M →
      |‖(f_S_val : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2| ≤ η / 12 := by
    intro z hz1 hz2
    have h1 : ‖(f_S_val : ℰ → V) z.1 - g z.1‖ ≤ η / (24 * M) :=
      ((f_S_val - g).norm_coe_le_norm z.1).trans hg_dist
    calc
      |‖(f_S_val : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2|
        ≤ (‖(f_S_val : ℰ → V) z.1 - z.2‖ + ‖(g : ℰ → V) z.1 - z.2‖) *
            ‖(f_S_val : ℰ → V) z.1 - g z.1‖ := abs_norm_sub_sq_sub_le _ _ _
      _ ≤ (2 * M) * (η / (24 * M)) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
      _ = η / 12 := by field_simp [hM.ne']; ring
  have hlse_diff : |leastSquareError ρ f_S_val - leastSquareError ρ g| ≤ η / 12 := by
    rw [leastSquareError_def, leastSquareError_def,
      ← integral_sub (integrable_norm_sub_sq_continuousMap hc f_S_val)
        (integrable_norm_sub_sq_continuousMap hc g)]
    calc
      |∫ z, (‖(f_S_val : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2) ∂ρ|
        ≤ ∫ z, |‖(f_S_val : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2| ∂ρ := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm fun z : ℰ × V ↦
              ‖(f_S_val : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2
      _ ≤ ∫ _z, (η / 12) ∂ρ := by
          refine integral_mono_ae
            ((integrable_norm_sub_sq_continuousMap hc f_S_val).sub
              (integrable_norm_sub_sq_continuousMap hc g)).abs
            (integrable_const _) ?_
          filter_upwards [hbound_unif] with z hz using hpt_lip z (hz _ hfS_mem) (hz _ hg_mem)
      _ = η / 12 := by simp [probReal_univ]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hemp_diff : |empiricalError S g - empiricalError S f_S_val| ≤ η / 12 := by
    rw [empiricalError_def, empiricalError_def, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    calc
      (m : ℝ)⁻¹ * |∑ k : Fin m,
          (‖(g : ℰ → V) (S k).1 - (S k).2‖ ^ 2 -
            ‖(f_S_val : ℰ → V) (S k).1 - (S k).2‖ ^ 2)|
        ≤ (m : ℝ)⁻¹ * ∑ k : Fin m,
            |‖(g : ℰ → V) (S k).1 - (S k).2‖ ^ 2 -
              ‖(f_S_val : ℰ → V) (S k).1 - (S k).2‖ ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ * ∑ _k : Fin m, (η / 12) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
          rw [abs_sub_comm]
          exact hpt_lip (S k) (hSG k _ hfS_mem) (hSG k _ hg_mem)
      _ = η / 12 := by simp [nsmul_eq_mul]; field_simp [hm_pos.ne']
  set μ_g : ℝ := leastSquareError ρ g - leastSquareError ρ f_ℱ
  have hμ_g_gt : 11 * η / 12 < μ_g := by linarith [(abs_le.mp hlse_diff).2]
  have hemp_g_le : empiricalError S g - empiricalError S f_ℱ ≤ η / 12 := by
    linarith [(abs_le.mp hemp_diff).2]
  refine ⟨g, hg_fin, by linarith, ?_⟩
  have hsum_eq :
      ∑ k : Fin m,
          (μ_g - (‖(g : ℰ → V) (S k).1 - (S k).2‖ ^ 2 -
            ‖(f_ℱ : ℰ → V) (S k).1 - (S k).2‖ ^ 2)) =
        (m : ℝ) * (μ_g - (empiricalError S g - empiricalError S f_ℱ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, empiricalError_def, empiricalError_def, ← mul_sub, ← Finset.sum_sub_distrib]
    field_simp [hm_pos.ne']
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left (by linarith) hm_pos.le

/-- **Covering-number concentration inequality** (`prop:proba`): if `ℱ ⊆ C(ℰ, V)` is nonempty,
compact, and convex, `ρ` is a probability measure on `ℰ × V` such that `‖f(e) - c‖ ≤ M` holds
`ρ`-almost everywhere for every `f ∈ ℱ`, `f_ℱ` is a target function, and `f_S S` is an empirical
target function for every `m`-sample `S`, then for all `η > 0`,
`1 - N(ℱ, η / (24 M)) exp(-m η / (288 M^2)) ≤ P({S | ∫ ‖f_S(e) - f_ℱ(e)‖^2 dρ_ℰ ≤ η})`. -/
theorem measureReal_integral_norm_sub_sq_le_ge
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ) (hℱ_conv : Convex ℝ ℱ)
    {ρ : Measure (ℰ × V)} [IsProbabilityMeasure ρ]
    {M : ℝ} (hM : 0 < M)
    (hbound : ∀ f ∈ ℱ, ∀ᵐ z ∂ρ, ‖(f : ℰ → V) z.1 - z.2‖ ≤ M)
    {f_ℱ : C(ℰ, V)} (htarget : IsTargetFunction ρ ℱ f_ℱ)
    {m : ℕ} {f_S : (Fin m → ℰ × V) → C(ℰ, V)}
    (hemp : ∀ S, IsEmpiricalTarget S ℱ (f_S S))
    {η : ℝ} (hη : 0 < η) :
    let Pn : Measure (Fin m → ℰ × V) := Measure.pi fun _ ↦ ρ
    let r : ℝ≥0 := ⟨η / (24 * M), by positivity⟩
    1 - ((Metric.coveringNumber r ℱ).toNat : ℝ) * Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) ≤
      Pn.real {S | ∫ e, ‖(f_S S : ℰ → V) e - f_ℱ e‖ ^ 2 ∂(ρ.map Prod.fst) ≤ η} := by
  intro Pn r
  have hr_pos : (0 : ℝ) < r := by change 0 < η / (24 * M); positivity
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp hr_pos.ne'
  have hcov_ne_top : Metric.coveringNumber r ℱ ≠ ⊤ := by
    obtain ⟨N, hN_sub, hN_fin, hN_cov⟩ :=
      Metric.exists_finite_isCover_of_isCompact hr_ne hℱ_comp
    exact ((hN_cov.coveringNumber_le_encard hN_sub).trans_lt hN_fin.encard_lt_top).ne
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hcov_pos : 0 < Metric.coveringNumber r ℱ := Metric.coveringNumber_pos_iff.mpr hℱ_ne
    have hcov_one : 1 ≤ (Metric.coveringNumber r ℱ).toNat := by
      rcases ENat.ne_top_iff_exists.mp hcov_ne_top with ⟨n, hn⟩
      rw [← hn, ENat.toNat_natCast]
      exact Nat.pos_of_ne_zero fun hn0 ↦ by rw [← hn, hn0] at hcov_pos; exact lt_irrefl 0 hcov_pos
    have h1 : (1 : ℝ) ≤ ((Metric.coveringNumber r ℱ).toNat : ℝ) := by exact_mod_cast hcov_one
    simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
    linarith [measureReal_nonneg (μ := Pn)
      (s := {S | ∫ e, ‖(f_S S : ℰ → V) e - f_ℱ e‖ ^ 2 ∂(ρ.map Prod.fst) ≤ η})]
  have hc : MemLp Prod.snd 2 ρ := by
    refine MemLp.of_bound measurable_snd.aestronglyMeasurable (‖f_ℱ‖ + M) ?_
    filter_upwards [hbound f_ℱ htarget.1] with z hz
    calc
      ‖z.2‖ = ‖(f_ℱ : ℰ → V) z.1 - ((f_ℱ : ℰ → V) z.1 - z.2)‖ := by congr 1; abel
      _ ≤ ‖(f_ℱ : ℰ → V) z.1‖ + ‖(f_ℱ : ℰ → V) z.1 - z.2‖ := norm_sub_le _ _
      _ ≤ ‖f_ℱ‖ + M := add_le_add (f_ℱ.norm_coe_le_norm z.1) hz
  have hbound_unif : ∀ᵐ z ∂ρ, ∀ f ∈ ℱ, ‖(f : ℰ → V) z.1 - z.2‖ ≤ M :=
    ae_forall_norm_sub_le hℱ_ne hbound
  let G : Set (Fin m → ℰ × V) :=
    {S | ∀ k : Fin m, ∀ f ∈ ℱ, ‖(f : ℰ → V) (S k).1 - (S k).2‖ ≤ M}
  have hG_ae : ∀ᵐ S ∂Pn, S ∈ G :=
    ae_all_iff.mpr fun k ↦
      (measurePreserving_eval (fun _ : Fin m ↦ ρ) k).quasiMeasurePreserving.ae hbound_unif
  have hGc_zero : Pn.real Gᶜ = 0 := by
    have h0 : Pn Gᶜ = 0 := ae_iff.mp hG_ae
    simp [measureReal_def, h0]
  let C_fin : Finset C(ℰ, V) := (Metric.finite_minimalCover (ε := r) (A := ℱ)).toFinset
  have hC_sub : ∀ g ∈ C_fin, g ∈ ℱ := fun g hg ↦
    Metric.minimalCover_subset ((Set.Finite.mem_toFinset _).mp hg)
  have hC_cov : Metric.IsCover r ℱ (C_fin : Set C(ℰ, V)) := by
    simpa [C_fin] using Metric.isCover_minimalCover hcov_ne_top
  have hC_card : C_fin.card = (Metric.coveringNumber r ℱ).toNat := by
    have hencard := Metric.encard_minimalCover hcov_ne_top
    rw [Metric.finite_minimalCover.encard_eq_coe_toFinset_card] at hencard
    exact_mod_cast congrArg ENat.toNat hencard
  let μ_ex : C(ℰ, V) → ℝ := fun g ↦ leastSquareError ρ g - leastSquareError ρ f_ℱ
  let B_single : C(ℰ, V) → Set (Fin m → ℰ × V) := fun g ↦
    if (1 / 2 : ℝ) * η ≤ μ_ex g then
      {S | (m : ℝ) * ((1 / 2 : ℝ) * μ_ex g) ≤
        ∑ k : Fin m,
          (μ_ex g - (‖(g : ℰ → V) (S k).1 - (S k).2‖ ^ 2 -
            ‖(f_ℱ : ℰ → V) (S k).1 - (S k).2‖ ^ 2))}
    else ∅
  let A : Set (Fin m → ℰ × V) :=
    {S | ∫ e, ‖(f_S S : ℰ → V) e - f_ℱ e‖ ^ 2 ∂(ρ.map Prod.fst) ≤ η}
  let B : Set (Fin m → ℰ × V) := Gᶜ ∪ ⋃ g ∈ C_fin, B_single g
  have huniv : A ∪ B = Set.univ := by
    ext S
    simp only [Set.mem_univ, iff_true, Set.mem_union]
    by_cases hSA : S ∈ A
    · exact Or.inl hSA
    right
    by_cases hSG : S ∈ G
    · right
      obtain ⟨g, hg_fin, hμ_half, hsum_ge⟩ :=
        mem_badCover_of_gt hc hℱ_conv hM hbound_unif htarget hm hSG (hemp S) hη
          (not_le.mp hSA) hC_sub hC_cov
      refine Set.mem_biUnion hg_fin ?_
      simp only [B_single, μ_ex, hμ_half, ↓reduceIte, Set.mem_ofPred_eq]
      exact hsum_ge
    · exact Or.inl hSG
  have hB_single_le : ∀ g ∈ C_fin,
      Pn.real (B_single g) ≤ Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) := by
    intro g hg
    dsimp [B_single]
    split_ifs with hμ
    · exact bernstein_excess_risk_tail hc hℱ_conv hM hbound_unif htarget (hC_sub g hg) hη hμ
    · rw [measureReal_empty]
      positivity
  have hB_le : Pn.real B ≤
      ((Metric.coveringNumber r ℱ).toNat : ℝ) * Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) := by
    calc
      Pn.real B ≤ Pn.real Gᶜ + Pn.real (⋃ g ∈ C_fin, B_single g) :=
        measureReal_union_le _ _
      _ = Pn.real (⋃ g ∈ C_fin, B_single g) := by rw [hGc_zero, zero_add]
      _ ≤ ∑ g ∈ C_fin, Pn.real (B_single g) := measureReal_biUnion_finset_le C_fin B_single
      _ ≤ ∑ _g ∈ C_fin, Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) :=
          Finset.sum_le_sum hB_single_le
      _ = (C_fin.card : ℝ) * Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) := by
          simp [nsmul_eq_mul]
      _ = ((Metric.coveringNumber r ℱ).toNat : ℝ) * Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) := by
          rw [hC_card]
  have hprob_one : (1 : ℝ) ≤ Pn.real A + Pn.real B := by
    calc
      (1 : ℝ) = Pn.real Set.univ := probReal_univ.symm
      _ = Pn.real (A ∪ B) := by rw [huniv]
      _ ≤ Pn.real A + Pn.real B := measureReal_union_le A B
  linarith

end Concentration

end CompactSetting

end Papers.arxiv_1911_05482
