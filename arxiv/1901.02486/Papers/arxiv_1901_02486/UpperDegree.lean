/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, Rémy Sanchis,
   "Agglomeration in a preferential attachment random graph with edge-steps",
   arXiv:1901.02486 (v1), https://arxiv.org/abs/1901.02486. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1901_02486.ArrivalTime

import PaperLib.Probability.Martingale.Concentration
import Mathlib.Analysis.MeanInequalities

/-!
# Upper Bound on Vertex Degrees (`\label{thm:upper}`, `\label{def:Cp}`)

This module formalizes Section 2.2 of Alves–Ribeiro–Sanchis (`arXiv:1901.02486v1`,
`clus_arxiv.tex`), establishing the Freedman-martingale exponential tail bound on the normalized
maximum degree `d_s(i) / φ(s)` of a fixed vertex `i` (`thm_upper_degree`), the logarithmic
threshold constant `constCp` (`\label{def:Cp}`), the prefix single-vertex bound
(`constCp_prefix_tail_bound`), and the union bound across all vertices `1 ≤ i ≤ t`
(`uppbounddeg_union_bound`). Arrival-time concentration results (`arrivalTime_tail_bound`,
`arrivalTime_inv_pow_sum_le`) are re-exported from `Papers.«arxiv-1901.02486».ArrivalTime`.

## Main declarations

* `thm_upper_degree`: Freedman-martingale exponential tail bound
  `paMeasure.real {ω | ∃ s ≥ 1, lam / i^{c_p} < d_s(i) / φ(s)} ≤ C₁ exp(-C₂ lam)`
  for all `0 ≤ p ≤ 1` (`\label{thm:upper}`, `\label{teo:uppbounddeg}`).
* `constCp`, `constCp_pos`, `constCp_prefix_tail_bound`, `uppbounddeg_union_bound`: logarithmic
  threshold constant `C_p > 0` and union bound for `0 ≤ p ≤ 1`
  `paMeasure.real {ω | ∃ i ∈ [1, t], C_p t^{c_p} log t / i^{c_p} ≤ d_t(i)} ≤ t^{-9}`
  (`\label{def:Cp}`).

## Source correspondence

Compiled source `clus_arxiv.tex`:
* Section 2.2 (`thm:upper`, `teo:uppbounddeg`, lines 281–358): `thm_upper_degree`.
* Section 3 (`def:Cp`, lines 373–380): `constCp`, `constCp_pos`, `constCp_prefix_tail_bound`,
  `uppbounddeg_union_bound`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph Function

namespace Papers.arxiv_1901_02486

/-! ### Conditioned Measure, Shifted Martingale, and Freedman Bound -/

/-- Probability measure `paMeasure` conditioned on a positive-measure event `E`. -/
private noncomputable def condMeasure (E : Set PAOmega) : Measure PAOmega :=
  (paMeasure E)⁻¹ • paMeasure.restrict E

private lemma isProbabilityMeasure_condMeasure {E : Set PAOmega} (hE0 : paMeasure E ≠ 0) :
    IsProbabilityMeasure (condMeasure E) where
  measure_univ := by
    rw [condMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hE0 (measure_ne_top paMeasure E)]

private lemma condMeasure_real_eq {E B : Set PAOmega} (hE : MeasurableSet E) :
    (condMeasure E).real (E ∩ B) = (paMeasure.real E)⁻¹ * paMeasure.real (E ∩ B) := by
  have hinter : (E ∩ B) ∩ E = E ∩ B := by ext ω; simp
  rw [condMeasure, Measure.real, smul_apply, Measure.restrict_apply' hE, hinter, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

/-- Time-shifted filtration `k ↦ paFiltration (t₀ + k)`. -/
private def shiftedFiltration (t₀ : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace PAOmega) where
  seq k := paFiltration (t₀ + k)
  mono' _ _ hab := paFiltration.mono (Nat.add_le_add_left hab t₀)
  le' k := paFiltration.le (t₀ + k)

/-- `ω ↦ ((paGraph p s ω).degree i : ℝ)` is `FinAdapted (paFiltration s)`. -/
private lemma finAdapted_degree (p : ℝ) (s i : ℕ) :
    FinAdapted (paFiltration s) (fun ω ↦ ((paGraph p s ω).degree i : ℝ)) := by
  have heq : (fun ω ↦ ((paGraph p s ω).degree i : ℝ)) =
      fun ω ↦ ((paState p s ω).1.degree i : ℝ) := by ext ω; simp [paGraph_def]
  rw [heq]; exact (paState_finAdapted p s).comp fun st ↦ (st.1.degree i : ℝ)

/-- One-step degree increment satisfies `0 ≤ d_{s+1}(i) - d_s(i) ≤ 2`. -/
private lemma degree_step_bounds (p : ℝ) {s : ℕ} (hs : 1 ≤ s) (i : ℕ) (ω : PAOmega) :
    0 ≤ ((paGraph p (s + 1) ω).degree i : ℝ) - ((paGraph p s ω).degree i : ℝ) ∧
      ((paGraph p (s + 1) ω).degree i : ℝ) - ((paGraph p s ω).degree i : ℝ) ≤ 2 := by
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr (paGraph_degree_mono p hs (Nat.le_succ s) i ω)), ?_⟩
  have hstep := paGraph_degree_succ p hs i ω
  dsimp only at hstep
  have hle : (paGraph p (s + 1) ω).degree i ≤ (paGraph p s ω).degree i + 2 := by
    rw [hstep]; split_ifs <;> omega
  have hcast : ((paGraph p (s + 1) ω).degree i : ℝ) ≤ ((paGraph p s ω).degree i : ℝ) + 2 := by
    exact_mod_cast hle
  linarith

/-- Algebraic decomposition of `d_{s+1}(i)/φ(s+1) - d_s(i)/φ(s)`. -/
private lemma normDegree_step_eq {p : ℝ} (hp1 : p ≤ 1) {s : ℕ} (hs : 1 ≤ s)
    (i : ℕ) (ω : PAOmega) :
    ((paGraph p (s + 1) ω).degree i : ℝ) / phi p (s + 1) -
      ((paGraph p s ω).degree i : ℝ) / phi p s =
    (((paGraph p (s + 1) ω).degree i : ℝ) - ((paGraph p s ω).degree i : ℝ)) / phi p (s + 1) -
      (cp p / (s : ℝ)) * ((paGraph p s ω).degree i : ℝ) / phi p (s + 1) := by
  have hphi : 0 < phi p s := phi_pos (by linarith) s
  have hcp : 0 < cp p := cp_pos (by linarith)
  rw [phi_succ p hs]
  field_simp [hphi.ne', (show 1 + cp p / (s : ℝ) ≠ 0 by positivity)]
  ring

/-- On `E = {ω | arrivalTime p i ω = t₀}` (`1 ≤ i ≤ t₀`), the normalized degree
`k ↦ (paGraph p (t₀ + k) ω).degree i / phi p (t₀ + k)` is a martingale under
`(shiftedFiltration t₀, condMeasure E)`. -/
private lemma martingale_shifted_normDegree {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i t₀ : ℕ} (hi : 1 ≤ i) (hit₀ : i ≤ t₀)
    (hE0 : paMeasure {ω | arrivalTime p i ω = t₀} ≠ 0) :
    Martingale (fun k ω ↦ ((paGraph p (t₀ + k) ω).degree i : ℝ) / phi p (t₀ + k))
      (shiftedFiltration t₀) (condMeasure {ω | arrivalTime p i ω = t₀}) := by
  let E : Set PAOmega := {ω | arrivalTime p i ω = t₀}
  let μ₀ := condMeasure E
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_condMeasure hE0
  let ℱ₀ := shiftedFiltration t₀
  let X : ℕ → PAOmega → ℝ := fun k ω ↦ ((paGraph p (t₀ + k) ω).degree i : ℝ) / phi p (t₀ + k)
  have ht₀ : 1 ≤ t₀ := hi.trans hit₀
  have hE_t₀ : MeasurableSet[paFiltration t₀] E := measurableSet_arrivalTime_eq p hi ht₀
  have hX_adp : StronglyAdapted ℱ₀ X := fun k ↦
    ((finAdapted_degree p (t₀ + k) i).comp (· / phi p (t₀ + k))).stronglyMeasurable
  have hX_int : ∀ k : ℕ, Integrable (X k) μ₀ := fun k ↦ by
    refine Integrable.of_bound ((hX_adp k).mono (ℱ₀.le k)).aestronglyMeasurable
      ((2 * ((t₀ + k : ℕ) : ℝ)) / phi p (t₀ + k)) (ae_of_all _ fun ω ↦ ?_)
    have hphi : 0 < phi p (t₀ + k) := phi_pos (by linarith) (t₀ + k)
    rw [Real.norm_of_nonneg (by dsimp [X]; positivity)]
    refine div_le_div_of_nonneg_right ?_ hphi.le
    exact_mod_cast paGraph_degree_le_two_mul p (by omega : 1 ≤ t₀ + k) i ω
  refine martingale_nat hX_adp hX_int fun k ↦ ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ₀.le k) (hX_int (k + 1))
    (fun A _ _ ↦ (hX_int k).integrableOn) (fun A hA _ ↦ ?_) (hX_adp k).aestronglyMeasurable
  have hAE : MeasurableSet[paFiltration (t₀ + k)] (A ∩ E) :=
    hA.inter (paFiltration.mono (Nat.le_add_right t₀ k) _ hE_t₀)
  have hAE_pi : MeasurableSet (A ∩ E) := paFiltration.le (t₀ + k) _ hAE
  have hint_eq : ∀ f : PAOmega → ℝ, ∫ ω in A, f ω ∂μ₀ =
      (paMeasure E)⁻¹.toReal * ∫ ω in A ∩ E, f ω ∂paMeasure := fun f ↦ by
    have hres : μ₀.restrict A = (paMeasure E)⁻¹ • paMeasure.restrict (A ∩ E) := by
      rw [show μ₀ = (paMeasure E)⁻¹ • paMeasure.restrict E from rfl, Measure.restrict_smul,
        Measure.restrict_restrict (paFiltration.le (t₀ + k) _ hA)]
    rw [hres, integral_smul_measure, smul_eq_mul]
  rw [hint_eq (X k), hint_eq (X (k + 1))]; congr 1
  let s := t₀ + k
  have hs1 : 1 ≤ s := by omega
  have hphi_s : 0 < phi p s := phi_pos (by linarith) s
  have hstep_int : ∫ ω in A ∩ E, ((paGraph p (s + 1) ω).degree i : ℝ) ∂paMeasure =
      (1 + cp p / (s : ℝ)) * ∫ ω in A ∩ E, ((paGraph p s ω).degree i : ℝ) ∂paMeasure := by
    rw [← setIntegral_condExp (paFiltration.le s)
      ((finAdapted_degree p (s + 1) i).integrable_paMeasure (paFiltration.le (s + 1))) hAE,
      ← integral_const_mul]
    refine setIntegral_congr_ae hAE_pi ((condExp_degree_succ hp0 hp1 hs1 i).mono ?_)
    intro ω hω hAω
    obtain ⟨_, hvi, _⟩ := (arrivalTime_eq_iff p hi ht₀ ω).mp hAω.2
    have hmono := paNumVertices_mono (p := p) ht₀ (Nat.le_add_right t₀ k) ω
    have hne : paNumVertices p s ω + 1 ≠ i := by dsimp [s]; omega
    simp [hω, hne]
  rw [show (fun ω ↦ X k ω) = fun ω ↦ (phi p s)⁻¹ * ((paGraph p s ω).degree i : ℝ) by
      ext ω; dsimp [X, s]; ring,
    show (fun ω ↦ X (k + 1) ω) = fun ω ↦ (phi p (s + 1))⁻¹ * ((paGraph p (s + 1) ω).degree i : ℝ) by
      ext ω; dsimp [X, s]; ring,
    integral_const_mul, integral_const_mul, hstep_int, phi_succ p hs1]
  have hcp := cp_pos (by linarith : p < 2)
  field_simp [hphi_s.ne', (show 1 + cp p / (s : ℝ) ≠ 0 by positivity),
    (show (s : ℝ) + cp p ≠ 0 by positivity)]

/-- One-step conditional expectation of `d_{s+1}(i) - d_s(i)` under `condMeasure E`. -/
private lemma condExp_degree_diff_condMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i t₀ : ℕ} (hi : 1 ≤ i) (hit₀ : i ≤ t₀)
    (hE0 : paMeasure {ω | arrivalTime p i ω = t₀} ≠ 0) (k : ℕ) :
    let E := {ω | arrivalTime p i ω = t₀}
    let s := t₀ + k
    (condMeasure E)[fun ω' ↦ ((paGraph p (s + 1) ω').degree i : ℝ) -
      ((paGraph p s ω').degree i : ℝ) | shiftedFiltration t₀ k] =ᵐ[condMeasure E]
      fun ω' ↦ (cp p / (s : ℝ)) * ((paGraph p s ω').degree i : ℝ) := by
  intro E s
  let μ₀ := condMeasure E
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_condMeasure hE0
  let ℱ₀ := shiftedFiltration t₀
  have hX := martingale_shifted_normDegree hp0 hp1 hi hit₀ hE0
  have hs1 : 1 ≤ s := by omega
  have hphi_s : 0 < phi p s := phi_pos (by linarith) s
  have hphi_sk1 : 0 < phi p (t₀ + (k + 1)) := phi_pos (by linarith) (t₀ + (k + 1))
  let Xk1 : PAOmega → ℝ := fun ω' ↦
    ((paGraph p (t₀ + (k + 1)) ω').degree i : ℝ) / phi p (t₀ + (k + 1))
  have hd_eq : (fun ω' ↦ ((paGraph p (s + 1) ω').degree i : ℝ)) = phi p (s + 1) • Xk1 := by
    ext ω'; simp only [Xk1, Pi.smul_apply, smul_eq_mul, s, Nat.add_assoc]; field_simp [hphi_sk1.ne']
  have hd_s_sm : StronglyMeasurable[ℱ₀ k] (fun ω' ↦ ((paGraph p s ω').degree i : ℝ)) :=
    (finAdapted_degree p s i).stronglyMeasurable
  have hd_s_int : Integrable (fun ω' ↦ ((paGraph p s ω').degree i : ℝ)) μ₀ := by
    refine Integrable.of_bound ((hd_s_sm.mono (ℱ₀.le k)).aestronglyMeasurable) (2 * (s : ℝ))
      (ae_of_all _ fun ω' ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast paGraph_degree_le_two_mul p hs1 i ω'
  filter_upwards [condExp_sub (hd_eq ▸ (hX.integrable (k + 1)).smul (phi p (s + 1))) hd_s_int
    (ℱ₀ k), condExp_smul (phi p (s + 1)) Xk1 (ℱ₀ k), hX.condExp_ae_eq (Nat.le_succ k)] with
    ω' hsub hsm hω'
  change μ₀[(fun ω'' ↦ ((paGraph p (s + 1) ω'').degree i : ℝ)) -
    (fun ω'' ↦ ((paGraph p s ω'').degree i : ℝ)) | ℱ₀ k] ω' = _
  rw [hsub, Pi.sub_apply, hd_eq, hsm, Pi.smul_apply, smul_eq_mul, hω',
    condExp_of_stronglyMeasurable (ℱ₀.le k) hd_s_sm hd_s_int, phi_succ p hs1]
  dsimp [s] at hphi_s ⊢; field_simp [hphi_s.ne']; ring

/-- Elementary telescoping bound `1 / (m * (m + 1)^α) ≤ (2 / α) * (m^(-α) - (m + 1)^(-α))`
for `0 < α ≤ 1` and `m ≥ 1`. -/
private lemma rpow_neg_step_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    1 / ((m : ℝ) * (m + 1 : ℝ) ^ α) ≤ (2 / α) * ((m : ℝ) ^ (-α) - (m + 1 : ℝ) ^ (-α)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have h1 := Real.geom_mean_le_arith_mean2_weighted hα0.le (sub_nonneg.mpr hα1)
    (div_nonneg hm0.le hm1.le) zero_le_one (add_sub_cancel α 1)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hm0.le hm1.le] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hm0.le (-α))
  rw [show (m : ℝ) ^ (-α) * ((m : ℝ) ^ α / ((m : ℝ) + 1) ^ α) = ((m : ℝ) + 1) ^ (-α) by
    rw [Real.rpow_neg hm0.le, Real.rpow_neg hm1.le]
    field_simp [(Real.rpow_pos_of_pos hm0 α).ne']] at hmul
  have hdiff : α * ((m : ℝ) ^ (-α) / ((m : ℝ) + 1)) ≤ (m : ℝ) ^ (-α) - ((m : ℝ) + 1) ^ (-α) := by
    have hrhs : (m : ℝ) ^ (-α) * (α * ((m : ℝ) / ((m : ℝ) + 1)) + (1 - α)) =
        (m : ℝ) ^ (-α) - α * ((m : ℝ) ^ (-α) / ((m : ℝ) + 1)) := by field_simp [hm1.ne']; ring
    linarith
  have hpow_le : (((m : ℝ) + 1) ^ α)⁻¹ ≤ (m : ℝ) ^ (-α) := by
    rw [← Real.rpow_neg hm1.le]
    exact Real.rpow_le_rpow_of_nonpos hm0 (by linarith) (by linarith)
  have h2m : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith [show (1 : ℝ) ≤ m from Nat.one_le_cast.mpr hm]
  have h1m : 1 / (m : ℝ) ≤ 2 / ((m : ℝ) + 1) := (div_le_div_iff₀ hm0 hm1).mpr (by linarith)
  have hstep : 1 / ((m : ℝ) * ((m : ℝ) + 1) ^ α) ≤ 2 * ((m : ℝ) ^ (-α) / ((m : ℝ) + 1)) := by
    calc 1 / ((m : ℝ) * ((m : ℝ) + 1) ^ α) = (1 / (m : ℝ)) * (((m : ℝ) + 1) ^ α)⁻¹ := by ring
      _ ≤ (2 / ((m : ℝ) + 1)) * ((m : ℝ) ^ (-α)) :=
          mul_le_mul h1m hpow_le (by positivity) (by positivity)
      _ = 2 * ((m : ℝ) ^ (-α) / ((m : ℝ) + 1)) := by ring
  have hmul2 := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 / α)
  have hα_cancel : (2 / α) * (α * ((m : ℝ) ^ (-α) / ((m : ℝ) + 1))) =
      2 * ((m : ℝ) ^ (-α) / ((m : ℝ) + 1)) := by field_simp [hα0.ne']
  linarith

/-- Telescoping bound `∑_{k=0}^{n-1} 1 / ((t₀ + k) * (t₀ + k + 1)^α) ≤ (2 / α) * t₀^(-α)`. -/
private lemma sum_inv_mul_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / (((t₀ + k : ℕ) : ℝ) * (((t₀ + k + 1 : ℕ) : ℝ) ^ α)) ≤
      (2 / α) * (t₀ : ℝ) ^ (-α) := by
  let f : ℕ → ℝ := fun k ↦ (2 / α) * ((t₀ + k : ℕ) : ℝ) ^ (-α)
  calc ∑ k ∈ Finset.range n, 1 / (((t₀ + k : ℕ) : ℝ) * (((t₀ + k + 1 : ℕ) : ℝ) ^ α))
      ≤ ∑ k ∈ Finset.range n, (f k - f (k + 1)) := Finset.sum_le_sum fun k _ ↦ by
        have h1 := rpow_neg_step_bound hα0 hα1 (m := t₀ + k) (by omega)
        dsimp [f]; push_cast at h1 ⊢
        rw [show (t₀ : ℝ) + ((k : ℝ) + 1) = (t₀ : ℝ) + (k : ℝ) + 1 by ring]
        linarith
    _ = f 0 - f n := Finset.sum_range_sub' f n
    _ ≤ f 0 := sub_le_self _ (by dsimp [f]; positivity)
    _ = (2 / α) * (t₀ : ℝ) ^ (-α) := by simp [f]

/-- Martingale, increment, and predictable quadratic variation bounds for the stopped shifted
normalized degree martingale `M = martingaleTransform H X`. -/
private lemma stoppedNormDegree_martingale_and_pqv {p c₂ lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc₂ : 0 < c₂) (hphi_lo : ∀ t : ℕ, 1 ≤ t → c₂ * (t : ℝ) ^ (cp p) ≤ phi p t)
    {i t₀ : ℕ} (hi : 1 ≤ i) (hit₀ : i ≤ t₀)
    (hE0 : paMeasure {ω | arrivalTime p i ω = t₀} ≠ 0) (hlam : (i : ℝ) ^ (-cp p) < lam) :
    let E := {ω | arrivalTime p i ω = t₀}
    let μ₀ := condMeasure E
    let ℱ₀ := shiftedFiltration t₀
    let X : ℕ → PAOmega → ℝ := fun k ω ↦ ((paGraph p (t₀ + k) ω).degree i : ℝ) / phi p (t₀ + k)
    let μ_thr : ℝ := lam / (i : ℝ) ^ (cp p)
    let H : ℕ → PAOmega → ℝ := fun n ω ↦ match n with
      | 0 => 0
      | k + 1 => if ∀ r ≤ k, X r ω < μ_thr then 1 else 0
    let M : ℕ → PAOmega → ℝ := martingaleTransform H X
    Martingale M ℱ₀ μ₀ ∧
      (∀ k : ℕ, ∀ᵐ ω ∂μ₀, |M (k + 1) ω - M k ω| ≤ 4 / phi p t₀) ∧
      (∀ᵐ ω ∂μ₀, ∀ n : ℕ, predictableQuadVariation M ℱ₀ μ₀ n ω ≤
        (16 / (c₂ * cp p)) * μ_thr / (t₀ : ℝ) ^ (cp p)) := by
  intro E μ₀ ℱ₀ X μ_thr H M
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_condMeasure hE0
  have ht₀ : 1 ≤ t₀ := hi.trans hit₀
  have hcp0 : 0 < cp p := cp_pos (by linarith)
  have hcp1 : cp p ≤ 1 := cp_le_one hp0
  have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
  have ht₀cp_pos : 0 < (t₀ : ℝ) ^ (cp p) := Real.rpow_pos_of_pos ht₀_pos _
  have hlam_pos : 0 < lam := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _).trans hlam
  have hμ_pos : 0 < μ_thr := div_pos hlam_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _)
  have hphi_t₀ : 0 < phi p t₀ := phi_pos (by linarith) t₀
  have hX_mart := martingale_shifted_normDegree hp0 hp1 hi hit₀ hE0
  have hH_sm : ∀ k : ℕ, StronglyMeasurable[ℱ₀ k] (H (k + 1)) := fun k ↦ by
    have hm : MeasurableSet[ℱ₀ k] {ω | ∀ r ≤ k, X r ω < μ_thr} := by
      rw [show {ω | ∀ r ≤ k, X r ω < μ_thr} = ⋂ r ∈ Finset.Iic k, {ω | X r ω < μ_thr} by
        ext ω; simp]
      refine Finset.measurableSet_biInter _ fun r hr ↦ measurableSet_lt
        ((hX_mart.stronglyAdapted r).mono (ℱ₀.mono (Finset.mem_Iic.mp hr))).measurable
        measurable_const
    exact stronglyMeasurable_const.ite hm stronglyMeasurable_const
  have hM_mart : Martingale M ℱ₀ μ₀ :=
    hX_mart.martingaleTransform_of_bdd (R := fun _ ↦ 1) hH_sm fun k ↦ ae_of_all _ fun ω ↦ by
      dsimp [H]; split_ifs <;> norm_num
  have hM_inc : ∀ k : ℕ, ∀ᵐ ω ∂μ₀, |M (k + 1) ω - M k ω| ≤ 4 / phi p t₀ := fun k ↦
    ae_of_all _ fun ω ↦ by
      rw [martingaleTransform_sub_prev, smul_eq_mul, abs_mul]
      have hH_le : |H (k + 1) ω| ≤ 1 := by dsimp [H]; split_ifs <;> norm_num
      let s := t₀ + k
      have hs1 : 1 ≤ s := by omega
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
      have hphi_s1 : 0 < phi p (s + 1) := phi_pos (by linarith) (s + 1)
      obtain ⟨hdd_nonneg, hdd_le⟩ := degree_step_bounds p hs1 i ω
      have hdeg_le : ((paGraph p s ω).degree i : ℝ) ≤ 2 * (s : ℝ) := by
        exact_mod_cast paGraph_degree_le_two_mul p hs1 i ω
      have hcp_d : (cp p / (s : ℝ)) * ((paGraph p s ω).degree i : ℝ) ≤ 2 :=
        (mul_le_mul (div_le_div_of_nonneg_right hcp1 hs_pos.le) hdeg_le (Nat.cast_nonneg _)
          (by positivity)).trans_eq (by field_simp [hs_pos.ne'])
      have hdiff : X (k + 1) ω - X k ω =
          (((paGraph p (s + 1) ω).degree i : ℝ) - ((paGraph p s ω).degree i : ℝ)) / phi p (s + 1) -
            (cp p / (s : ℝ)) * ((paGraph p s ω).degree i : ℝ) / phi p (s + 1) := by
        simpa only [X, s, Nat.add_assoc] using normDegree_step_eq hp1 hs1 i ω
      have h4 : 2 / phi p (s + 1) ≤ 4 / phi p t₀ :=
        (div_le_div_of_nonneg_left zero_le_two hphi_t₀
          (phi_mono (by linarith : p ≤ 2) (by omega : t₀ ≤ s + 1))).trans
          (div_le_div_of_nonneg_right (by norm_num) hphi_t₀.le)
      have habs_X : |X (k + 1) ω - X k ω| ≤ 4 / phi p t₀ := by
        rw [hdiff, abs_le]
        have := div_nonneg hdd_nonneg hphi_s1.le
        have := div_le_div_of_nonneg_right hdd_le hphi_s1.le
        have : 0 ≤ (cp p / (s : ℝ)) * ((paGraph p s ω).degree i : ℝ) / phi p (s + 1) := by
          positivity
        have := div_le_div_of_nonneg_right hcp_d hphi_s1.le
        constructor <;> linarith
      exact (mul_le_mul hH_le habs_X (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨hM_mart, hM_inc, ?_⟩
  have hpqv_step : ∀ k : ℕ, ∀ᵐ ω ∂μ₀,
      μ₀[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ₀ k] ω ≤
        8 * μ_thr / (((t₀ + k : ℕ) : ℝ) * phi p (t₀ + k + 1)) := fun k ↦ by
    let s := t₀ + k
    have hs1 : 1 ≤ s := by omega
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    have hphi_s : 0 < phi p s := phi_pos (by linarith) s
    have hphi_s1 : 0 < phi p (s + 1) := phi_pos (by linarith) (s + 1)
    let Δd : PAOmega → ℝ := fun ω' ↦
      ((paGraph p (s + 1) ω').degree i : ℝ) - ((paGraph p s ω').degree i : ℝ)
    let g : PAOmega → ℝ := fun ω' ↦
      4 / (phi p (s + 1)) ^ 2 * Δd ω' +
        2 * (cp p / (s : ℝ)) ^ 2 / (phi p (s + 1)) ^ 2 * ((paGraph p s ω').degree i : ℝ) ^ 2
    have hpt_sq : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) ≤ᵐ[μ₀]
        H (k + 1) * g := ae_of_all _ fun ω' ↦ by
      dsimp only [M, Pi.mul_apply]
      rw [martingaleTransform_sub_prev, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow]
      have hH_sq : H (k + 1) ω' ^ 2 = H (k + 1) ω' := by dsimp [H]; split_ifs <;> norm_num
      rw [hH_sq]
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [H]; split_ifs <;> norm_num)
      obtain ⟨hdd_nonneg, hdd_le⟩ := degree_step_bounds p hs1 i ω'
      have hdd_sq : Δd ω' ^ 2 ≤ 2 * Δd ω' := by dsimp [Δd] at hdd_nonneg hdd_le ⊢; nlinarith
      have hdiff : X (k + 1) ω' - X k ω' =
          Δd ω' / phi p (s + 1) -
            (cp p / (s : ℝ)) * ((paGraph p s ω').degree i : ℝ) / phi p (s + 1) := by
        simpa only [X, Δd, s, Nat.add_assoc] using normDegree_step_eq hp1 hs1 i ω'
      rw [hdiff]; dsimp [g]
      let a := Δd ω' / phi p (s + 1)
      let b := (cp p / (s : ℝ)) * ((paGraph p s ω').degree i : ℝ) / phi p (s + 1)
      have hsq2 : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
        linarith [sq_nonneg (a + b), show (a - b) ^ 2 + (a + b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 by ring]
      have ha2 : 2 * a ^ 2 ≤ 4 / (phi p (s + 1)) ^ 2 * Δd ω' := by
        dsimp [a]; rw [div_pow]
        calc 2 * (Δd ω' ^ 2 / (phi p (s + 1)) ^ 2)
            ≤ 2 * ((2 * Δd ω') / (phi p (s + 1)) ^ 2) := by gcongr
          _ = 4 / (phi p (s + 1)) ^ 2 * Δd ω' := by ring
      have hb2 : 2 * b ^ 2 = 2 * (cp p / (s : ℝ)) ^ 2 / (phi p (s + 1)) ^ 2 *
          ((paGraph p s ω').degree i : ℝ) ^ 2 := by dsimp [b]; ring
      change (a - b) ^ 2 ≤ _; linarith
    have hleft_int : Integrable (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) μ₀ :=
      (MemLp.of_bound
        ((((hM_mart.stronglyAdapted (k + 1)).mono (ℱ₀.le (k + 1))).sub
          ((hM_mart.stronglyAdapted k).mono (ℱ₀.le k))).aestronglyMeasurable) (4 / phi p t₀)
        ((hM_inc k).mono fun ω' hω' ↦ by
          rw [Pi.sub_apply, Real.norm_eq_abs]; exact hω')).integrable_norm_pow (by norm_num)
    have hds_sm : StronglyMeasurable[ℱ₀ k] (fun ω' ↦ ((paGraph p s ω').degree i : ℝ)) :=
      (finAdapted_degree p s i).stronglyMeasurable
    have hds1_sm :
        StronglyMeasurable[ℱ₀ (k + 1)] (fun ω' ↦ ((paGraph p (s + 1) ω').degree i : ℝ)) :=
      (finAdapted_degree p (s + 1) i).stronglyMeasurable
    have hΔd_int : Integrable Δd μ₀ :=
      Integrable.of_bound
        (((hds1_sm.mono (ℱ₀.le (k + 1))).sub
          (hds_sm.mono (ℱ₀.le k))).measurable.aestronglyMeasurable)
        2 (ae_of_all _ fun ω' ↦ by
          obtain ⟨h0, h2⟩ := degree_step_bounds p hs1 i ω'
          rw [Real.norm_of_nonneg h0]; exact h2)
    have hds2_int : Integrable (fun ω' ↦ ((paGraph p s ω').degree i : ℝ) ^ 2) μ₀ :=
      Integrable.of_bound ((hds_sm.pow 2).mono (ℱ₀.le k)).aestronglyMeasurable
        ((2 * (s : ℝ)) ^ 2) (ae_of_all _ fun ω' ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle : ((paGraph p s ω').degree i : ℝ) ≤ 2 * (s : ℝ) := by
            exact_mod_cast paGraph_degree_le_two_mul p hs1 i ω'
          nlinarith [show (0 : ℝ) ≤ ((paGraph p s ω').degree i : ℝ) from Nat.cast_nonneg _])
    have hg_int : Integrable g μ₀ := (hΔd_int.const_mul _).add (hds2_int.const_mul _)
    have hHg_int : Integrable (H (k + 1) * g) μ₀ :=
      hg_int.bdd_mul (c := 1) ((hH_sm k).mono (ℱ₀.le k)).aestronglyMeasurable
        (ae_of_all _ fun ω' ↦ by rw [Real.norm_eq_abs]; dsimp [H]; split_ifs <;> norm_num)
    have hce_ds2 : μ₀[fun ω'' ↦ ((paGraph p s ω'').degree i : ℝ) ^ 2 | ℱ₀ k] =ᵐ[μ₀]
        fun ω'' ↦ ((paGraph p s ω'').degree i : ℝ) ^ 2 :=
      ae_of_all _ fun ω'' ↦ congr_fun
        (condExp_of_stronglyMeasurable (ℱ₀.le k) (hds_sm.pow 2) hds2_int) ω''
    let c₁_s : ℝ := 4 / (phi p (s + 1)) ^ 2
    let c₂_s : ℝ := 2 * (cp p / (s : ℝ)) ^ 2 / (phi p (s + 1)) ^ 2
    have hg_ce : μ₀[g | ℱ₀ k] =ᵐ[μ₀] fun ω' ↦
        c₁_s * ((cp p / (s : ℝ)) * ((paGraph p s ω').degree i : ℝ)) +
          c₂_s * ((paGraph p s ω').degree i : ℝ) ^ 2 := by
      filter_upwards [condExp_add (hΔd_int.smul c₁_s) (hds2_int.smul c₂_s) (ℱ₀ k),
        condExp_smul c₁_s Δd (ℱ₀ k),
        condExp_smul c₂_s (fun ω' ↦ ((paGraph p s ω').degree i : ℝ) ^ 2) (ℱ₀ k),
        condExp_degree_diff_condMeasure hp0 hp1 hi hit₀ hE0 k, hce_ds2] with
        ω' hadd hsm1 hsm2 hdiff hds2_eq
      change μ₀[(c₁_s • Δd) + (c₂_s • fun ω'' ↦ ((paGraph p s ω'').degree i : ℝ) ^ 2) | ℱ₀ k] ω' = _
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hdiff, hds2_eq]
    filter_upwards [condExp_mono hleft_int hHg_int hpt_sq,
      condExp_mul_of_stronglyMeasurable_left (hH_sm k) hHg_int hg_int, hg_ce] with ω hle hp hgc
    rw [hp, Pi.mul_apply] at hle; refine hle.trans ?_; dsimp [H]
    split_ifs with hlt
    · simp only [one_mul]; rw [hgc]
      have hds_le1 : ((paGraph p s ω).degree i : ℝ) ≤ μ_thr * phi p (s + 1) :=
        ((div_lt_iff₀ hphi_s).mp (hlt k le_rfl)).le.trans
          (mul_le_mul_of_nonneg_left (phi_mono (by linarith) (Nat.le_succ s)) hμ_pos.le)
      have hds_le2 : ((paGraph p s ω).degree i : ℝ) ≤ 2 * (s : ℝ) := by
        exact_mod_cast paGraph_degree_le_two_mul p hs1 i ω
      have hds_nonneg : 0 ≤ ((paGraph p s ω).degree i : ℝ) := Nat.cast_nonneg _
      have ht1 : c₁_s * ((cp p / (s : ℝ)) * ((paGraph p s ω).degree i : ℝ)) ≤
          4 * μ_thr / ((s : ℝ) * phi p (s + 1)) := by
        have h1 := mul_le_mul (div_le_div_of_nonneg_right hcp1 hs_pos.le) hds_le1 hds_nonneg
          (by positivity)
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
          (by change (4 / (phi p (s + 1)) ^ 2) * _ = _; field_simp [hphi_s1.ne', hs_pos.ne'])
      have ht2 : c₂_s * ((paGraph p s ω).degree i : ℝ) ^ 2 ≤
          4 * μ_thr / ((s : ℝ) * phi p (s + 1)) := by
        have hsq_le : ((paGraph p s ω).degree i : ℝ) ^ 2 ≤
            (2 * (s : ℝ)) * (μ_thr * phi p (s + 1)) := by
          rw [sq]; exact mul_le_mul hds_le2 hds_le1 hds_nonneg (by positivity)
        have hcp_sq : (cp p / (s : ℝ)) ^ 2 ≤ (1 / (s : ℝ)) ^ 2 := by
          rw [div_pow, div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
        exact (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcp_sq zero_le_two)
          (sq_nonneg _)) hsq_le (sq_nonneg _) (by positivity)).trans_eq
          (by field_simp [hphi_s1.ne', hs_pos.ne']; norm_num)
      have hsum8 : 4 * μ_thr / ((s : ℝ) * phi p (s + 1)) +
          4 * μ_thr / ((s : ℝ) * phi p (s + 1)) =
          8 * μ_thr / (((t₀ + k : ℕ) : ℝ) * phi p (t₀ + k + 1)) := by
        change 4 * μ_thr / (((t₀ + k : ℕ) : ℝ) * phi p (t₀ + k + 1)) +
          4 * μ_thr / (((t₀ + k : ℕ) : ℝ) * phi p (t₀ + k + 1)) = _
        ring
      linarith
    · simp only [zero_mul]; positivity
  filter_upwards [ae_all_iff.mpr hpqv_step] with ω hω n
  rw [predictableQuadVariation_def]
  calc ∑ k ∈ Finset.range n, μ₀[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ₀ k] ω
      ≤ ∑ k ∈ Finset.range n, (8 * μ_thr / c₂) *
          (1 / (((t₀ + k : ℕ) : ℝ) * (((t₀ + k + 1 : ℕ) : ℝ) ^ (cp p)))) :=
        Finset.sum_le_sum fun k _ ↦ (hω k).trans (by
          have hlo := hphi_lo (t₀ + k + 1) (by omega)
          have hpos1 : (0 : ℝ) < (t₀ + k : ℕ) := Nat.cast_pos.mpr (by omega)
          have hpos2 : (0 : ℝ) < ((t₀ + k + 1 : ℕ) : ℝ) ^ (cp p) :=
            Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
          exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hlo hpos1.le)).trans_eq
            (by field_simp [hc₂.ne', hpos1.ne', hpos2.ne']))
    _ ≤ (8 * μ_thr / c₂) * ((2 / cp p) * (t₀ : ℝ) ^ (-cp p)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_mul_rpow_le hcp0 hcp1 ht₀ n) (by positivity)
    _ = (16 / (c₂ * cp p)) * μ_thr / (t₀ : ℝ) ^ (cp p) := by
        rw [Real.rpow_neg ht₀_pos.le]; field_simp [hc₂.ne', hcp0.ne', ht₀cp_pos.ne']; ring

/-- Conditional tail bound on `E ∩ Target` for a single arrival time `t₀ ≥ i`. -/
private lemma condMeasure_arrivalTime_target_le {p c₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc₂ : 0 < c₂) (hphi_lo : ∀ t : ℕ, 1 ≤ t → c₂ * (t : ℝ) ^ (cp p) ≤ phi p t) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (i t₀ : ℕ) (lam : ℝ), 1 ≤ i → i ≤ t₀ → (i : ℝ) ^ (-cp p) < lam →
        paMeasure.real ({ω | arrivalTime p i ω = t₀} ∩
          {ω | ∃ s : ℕ, 1 ≤ s ∧ lam / (i : ℝ) ^ (cp p) <
            ((paGraph p s ω).degree i : ℝ) / phi p s}) ≤
          paMeasure.real {ω | arrivalTime p i ω = t₀} * (C₁ * Real.exp (-C₂ * lam)) := by
  have hcp0 : 0 < cp p := cp_pos (by linarith)
  let Kv : ℝ := 16 / (c₂ * cp p)
  let D₀ : ℝ := 2 * (Kv + 4 / (3 * c₂))
  have hD₀ : 0 < D₀ := by positivity
  let C₂ : ℝ := 1 / D₀
  let C₁ : ℝ := max (2 * Real.exp (4 / (c₂ * D₀))) (Real.exp (C₂ * (2 / c₂)))
  refine ⟨C₁, C₂, by positivity, by positivity, ?_⟩
  intro i t₀ lam hi hit₀ hlam
  let E : Set PAOmega := {ω | arrivalTime p i ω = t₀}
  let Target : Set PAOmega := {ω | ∃ s : ℕ, 1 ≤ s ∧
    lam / (i : ℝ) ^ (cp p) < ((paGraph p s ω).degree i : ℝ) / phi p s}
  by_cases hE0 : paMeasure E = 0
  · have hsub0 : paMeasure (E ∩ Target) = 0 :=
      le_antisymm ((measure_mono Set.inter_subset_left).trans hE0.le) zero_le
    rw [Measure.real, hsub0, ENNReal.toReal_zero]
    exact mul_nonneg measureReal_nonneg (by positivity)
  have ht₀ : 1 ≤ t₀ := hi.trans hit₀
  have hE_meas : MeasurableSet E :=
    paFiltration.le t₀ _ (measurableSet_arrivalTime_eq p hi ht₀)
  have hTarget_meas : MeasurableSet Target := by
    rw [show Target = ⋃ s : ℕ, ⋃ (_ : 1 ≤ s),
        {ω | lam / (i : ℝ) ^ (cp p) < ((paGraph p s ω).degree i : ℝ) / phi p s} by
      ext ω; dsimp [Target]; simp]
    refine MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun _ ↦ ?_
    have hsm := ((finAdapted_degree p s i).comp (· / phi p s)).stronglyMeasurable
    exact measurableSet_lt measurable_const ((hsm.mono (paFiltration.le s)).measurable)
  let μ₀ := condMeasure E
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_condMeasure hE0
  have hcond_eq : paMeasure.real (E ∩ Target) = paMeasure.real E * μ₀.real (E ∩ Target) := by
    rw [condMeasure_real_eq hE_meas]
    have hE_real_ne : paMeasure.real E ≠ 0 := by
      rw [Measure.real, ENNReal.toReal_ne_zero]; exact ⟨hE0, measure_ne_top paMeasure E⟩
    field_simp [hE_real_ne]
  rw [hcond_eq]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  let ℱ₀ := shiftedFiltration t₀
  let X : ℕ → PAOmega → ℝ := fun k ω ↦ ((paGraph p (t₀ + k) ω).degree i : ℝ) / phi p (t₀ + k)
  let μ_thr : ℝ := lam / (i : ℝ) ^ (cp p)
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
  have hicp_pos : 0 < (i : ℝ) ^ (cp p) := Real.rpow_pos_of_pos hi_pos _
  have ht₀cp_pos : 0 < (t₀ : ℝ) ^ (cp p) := Real.rpow_pos_of_pos ht₀_pos _
  have hlam_pos : 0 < lam := (Real.rpow_pos_of_pos hi_pos _).trans hlam
  have hμ_pos : 0 < μ_thr := div_pos hlam_pos hicp_pos
  have hphi_t₀ : 0 < phi p t₀ := phi_pos (by linarith) t₀
  let x₀ : ℝ := 2 / phi p t₀
  have hx₀_le : x₀ ≤ 2 / (c₂ * (t₀ : ℝ) ^ (cp p)) :=
    div_le_div_of_nonneg_left zero_le_two (by positivity) (hphi_lo t₀ ht₀)
  have hicp_le : (i : ℝ) ^ (cp p) ≤ (t₀ : ℝ) ^ (cp p) :=
    Real.rpow_le_rpow hi_pos.le (Nat.cast_le.mpr hit₀) hcp0.le
  by_cases hA_le : μ_thr ≤ x₀
  · have hlam_le : lam ≤ 2 / c₂ := by
      have h1 : lam / (i : ℝ) ^ (cp p) ≤ 2 / (c₂ * (i : ℝ) ^ (cp p)) :=
        hA_le.trans (hx₀_le.trans (div_le_div_of_nonneg_left zero_le_two (by positivity)
          (mul_le_mul_of_nonneg_left hicp_le hc₂.le)))
      rw [show 2 / (c₂ * (i : ℝ) ^ (cp p)) = (2 / c₂) / (i : ℝ) ^ (cp p) by ring] at h1
      exact (div_le_div_iff_of_pos_right hicp_pos).mp h1
    calc μ₀.real (E ∩ Target) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      _ = Real.exp (C₂ * (2 / c₂)) * Real.exp (-C₂ * (2 / c₂)) := by rw [← Real.exp_add]; simp
      _ ≤ C₁ * Real.exp (-C₂ * lam) := mul_le_mul (le_max_right _ _)
          (Real.exp_le_exp.mpr (by nlinarith [show 0 < C₂ by positivity]))
          (Real.exp_pos _).le (by positivity)
  push Not at hA_le
  let A : ℝ := μ_thr - x₀
  have hA_pos : 0 < A := sub_pos.mpr hA_le
  let H : ℕ → PAOmega → ℝ := fun n ω ↦ match n with
    | 0 => 0
    | k + 1 => if ∀ r ≤ k, X r ω < μ_thr then 1 else 0
  let M : ℕ → PAOmega → ℝ := martingaleTransform H X
  obtain ⟨hM_mart, hM_inc, hpqv_ae⟩ :=
    stoppedNormDegree_martingale_and_pqv hp0 hp1 hc₂ hphi_lo hi hit₀ hE0 hlam
  let b : ℝ := 4 / phi p t₀
  let v : ℝ := Kv * μ_thr / (t₀ : ℝ) ^ (cp p)
  have hsub : E ∩ Target ⊆
      {ω | ∃ n : ℕ, A ≤ |M n ω| ∧ predictableQuadVariation M ℱ₀ μ₀ n ω ≤ v} ∪
        {ω | ¬ ∀ n : ℕ, predictableQuadVariation M ℱ₀ μ₀ n ω ≤ v} := by
    rintro ω ⟨hωE, s, hs1, hs_gt⟩
    by_cases hpqv_ω : ∀ n : ℕ, predictableQuadVariation M ℱ₀ μ₀ n ω ≤ v
    · left
      have hdeg_pos : 0 < (paGraph p s ω).degree i := by
        by_contra h0; have h0' : (paGraph p s ω).degree i = 0 := by omega
        rw [h0', Nat.cast_zero, zero_div] at hs_gt; linarith
      obtain ⟨_, ht₀_le_s, hdeg_t₀⟩ := arrivalTime_spec_of_degree_pos p hi hs1 hdeg_pos
      have ht₀_eq : arrivalTime p i ω = t₀ := hωE
      rw [ht₀_eq] at ht₀_le_s hdeg_t₀
      let N := s - t₀
      have hX0 : X 0 ω ≤ x₀ := by
        dsimp [X, x₀]; refine div_le_div_of_nonneg_right ?_ hphi_t₀.le; exact_mod_cast hdeg_t₀
      have hXN : μ_thr ≤ X N ω := by
        dsimp [X, μ_thr]; rw [Nat.add_sub_of_le ht₀_le_s]; exact hs_gt.le
      classical
      have hex : ∃ r : ℕ, μ_thr ≤ X r ω := ⟨N, hXN⟩
      let k₀ := Nat.find hex
      have hk₀_spec : μ_thr ≤ X k₀ ω := Nat.find_spec hex
      have hk₀_ne : k₀ ≠ 0 := by rintro h0; rw [h0] at hk₀_spec; linarith
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
      refine ⟨k + 1, ?_, hpqv_ω (k + 1)⟩
      have hM_val : M (k + 1) ω = X (k + 1) ω - X 0 ω := by
        dsimp [M]; rw [martingaleTransform_def]
        have hsum_eq : ∑ r ∈ Finset.range (k + 1), H (r + 1) ω • (X (r + 1) ω - X r ω) =
            ∑ r ∈ Finset.range (k + 1), (X (r + 1) ω - X r ω) :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have h1 : H (r + 1) ω = 1 := by
              dsimp [H]; rw [ite_eq_left]
              exact fun j hjk ↦ not_le.mp (Nat.find_min hex (by omega : j < k₀))
            rw [h1, one_smul]
        rw [hsum_eq, Finset.sum_range_sub (fun r ↦ X r ω)]
      have hM_ge : A ≤ M (k + 1) ω := by
        rw [hM_val, ← Nat.succ_eq_add_one, ← hk_eq]; dsimp [A]; linarith
      exact hM_ge.trans (le_abs_self _)
    · right; exact hpqv_ω
  have hnull : μ₀.real {ω | ¬ ∀ n : ℕ, predictableQuadVariation M ℱ₀ μ₀ n ω ≤ v} = 0 := by
    rw [Measure.real, ENNReal.toReal_eq_zero_iff]; left; rwa [ae_iff] at hpqv_ae
  have hfreed := hM_mart.measureReal_exists_abs_ge_and_predictableQuadVariation_le
    (ae_of_all _ fun _ ↦ martingaleTransform_zero H X _) (b := b) (by positivity) hM_inc
    (ε := A) (v := v) hA_pos.le (by positivity)
  have hexp_bound : 2 * Real.exp (-A ^ 2 / (2 * (v + b * A / 3))) ≤ C₁ * Real.exp (-C₂ * lam) := by
    have hb_le : b ≤ (4 / c₂) / (t₀ : ℝ) ^ (cp p) :=
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (hphi_lo t₀ ht₀)).trans_eq (by ring)
    have hA_le_μ : A ≤ μ_thr := by dsimp [A]; linarith [show 0 < x₀ by positivity]
    have hbA : b * A / 3 ≤ (4 / (3 * c₂)) * μ_thr / (t₀ : ℝ) ^ (cp p) :=
      (div_le_div_of_nonneg_right (mul_le_mul hb_le hA_le_μ hA_pos.le (by positivity))
        (by norm_num)).trans_eq (by ring)
    have hden_le : 2 * (v + b * A / 3) ≤ D₀ * μ_thr / (t₀ : ℝ) ^ (cp p) := by
      dsimp [v, D₀]; linarith [show 2 * (Kv * μ_thr / (t₀ : ℝ) ^ (cp p) +
        (4 / (3 * c₂)) * μ_thr / (t₀ : ℝ) ^ (cp p)) =
        2 * (Kv + 4 / (3 * c₂)) * μ_thr / (t₀ : ℝ) ^ (cp p) by ring]
    have hnum_ge : μ_thr ^ 2 - 2 * μ_thr * x₀ ≤ A ^ 2 := by dsimp [A]; nlinarith [sq_nonneg x₀]
    have hquot : (μ_thr - 2 * x₀) * (t₀ : ℝ) ^ (cp p) / D₀ ≤ A ^ 2 / (2 * (v + b * A / 3)) := by
      have heq : (μ_thr - 2 * x₀) * (t₀ : ℝ) ^ (cp p) / D₀ =
          (μ_thr ^ 2 - 2 * μ_thr * x₀) / (D₀ * μ_thr / (t₀ : ℝ) ^ (cp p)) := by
        field_simp [hμ_pos.ne', hD₀.ne', ht₀cp_pos.ne']
      rw [heq]
      by_cases hnn : 0 ≤ μ_thr ^ 2 - 2 * μ_thr * x₀
      · exact (div_le_div_of_nonneg_right hnum_ge (by positivity)).trans
          (div_le_div_of_nonneg_left (hnn.trans hnum_ge) (by positivity) hden_le)
      · push Not at hnn
        exact (div_nonpos_of_nonpos_of_nonneg hnn.le (by positivity)).trans (by positivity)
    have hlower1 : lam / D₀ ≤ μ_thr * (t₀ : ℝ) ^ (cp p) / D₀ := by
      refine div_le_div_of_nonneg_right ?_ hD₀.le
      dsimp [μ_thr]; rw [div_mul_eq_mul_div, le_div_iff₀ hicp_pos]
      exact mul_le_mul_of_nonneg_left hicp_le hlam_pos.le
    have hupper2 : 2 * x₀ * (t₀ : ℝ) ^ (cp p) / D₀ ≤ 4 / (c₂ * D₀) := by
      have h1 : x₀ * (t₀ : ℝ) ^ (cp p) ≤ 2 / c₂ :=
        (mul_le_mul_of_nonneg_right hx₀_le ht₀cp_pos.le).trans_eq
          (by field_simp [hc₂.ne', ht₀cp_pos.ne'])
      calc 2 * x₀ * (t₀ : ℝ) ^ (cp p) / D₀ = (2 * (x₀ * (t₀ : ℝ) ^ (cp p))) / D₀ := by ring
        _ ≤ (4 / c₂) / D₀ := div_le_div_of_nonneg_right
              (by linarith [show 2 * (2 / c₂) = 4 / c₂ by ring]) hD₀.le
        _ = 4 / (c₂ * D₀) := by ring
    have hexp_arg : -A ^ 2 / (2 * (v + b * A / 3)) ≤ 4 / (c₂ * D₀) + -C₂ * lam := by
      rw [neg_div]
      have hsub_eq : (μ_thr - 2 * x₀) * (t₀ : ℝ) ^ (cp p) / D₀ =
          μ_thr * (t₀ : ℝ) ^ (cp p) / D₀ - 2 * x₀ * (t₀ : ℝ) ^ (cp p) / D₀ := by ring
      dsimp [C₂]; linarith [show (1 / D₀) * lam = lam / D₀ by ring]
    calc 2 * Real.exp (-A ^ 2 / (2 * (v + b * A / 3)))
        ≤ (2 * Real.exp (4 / (c₂ * D₀))) * Real.exp (-C₂ * lam) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) zero_le_two
      _ ≤ C₁ * Real.exp (-C₂ * lam) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  calc μ₀.real (E ∩ Target)
      ≤ μ₀.real {ω | ∃ n : ℕ, A ≤ |M n ω| ∧ predictableQuadVariation M ℱ₀ μ₀ n ω ≤ v} +
          μ₀.real {ω | ¬ ∀ n : ℕ, predictableQuadVariation M ℱ₀ μ₀ n ω ≤ v} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ C₁ * Real.exp (-C₂ * lam) := by linarith [hfreed, hnull]

/-- **Upper bound for the degree** (`\label{thm:upper}`, `\label{teo:uppbounddeg}`,
`clus_arxiv.tex:281–285`): for `0 ≤ p ≤ 1`, there exist positive constants `C₁, C₂` (depending on
`p` only) such that for every vertex `i ≥ 1` and every `lam > i^{-c_p}`,
`paMeasure.real {ω | ∃ s ≥ 1, lam / i^{c_p} < d_s(i) / φ(s)} ≤ C₁ exp(-C₂ lam)`. -/
theorem thm_upper_degree {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (i : ℕ) (lam : ℝ), 1 ≤ i → (i : ℝ) ^ (-cp p) < lam →
        paMeasure.real {ω | ∃ s : ℕ, 1 ≤ s ∧
          lam / (i : ℝ) ^ (cp p) < ((paGraph p s ω).degree i : ℝ) / phi p s} ≤
          C₁ * Real.exp (-C₂ * lam) := by
  obtain ⟨_, c₂, _, hc₂, hphi_bounds⟩ := phi_bounds (by linarith : p < 2)
  obtain ⟨C₁, C₂, hC₁, hC₂, hcond⟩ := condMeasure_arrivalTime_target_le hp0 hp1 hc₂
    (fun t ht ↦ (hphi_bounds t ht).1)
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro i lam hi hlam
  let Target : Set PAOmega := {ω | ∃ s : ℕ, 1 ≤ s ∧
    lam / (i : ℝ) ^ (cp p) < ((paGraph p s ω).degree i : ℝ) / phi p s}
  let E : {t₀ : ℕ // i ≤ t₀} → Set PAOmega := fun t₀ ↦ {ω | arrivalTime p i ω = t₀.1}
  have hcover : Target ⊆ ⋃ t₀ : {t₀ : ℕ // i ≤ t₀}, E t₀ ∩ Target := by
    rintro ω ⟨s, hs1, hs_gt⟩
    have hdeg_pos : 0 < (paGraph p s ω).degree i := by
      by_contra h0; have h0' : (paGraph p s ω).degree i = 0 := by omega
      rw [h0', Nat.cast_zero, zero_div] at hs_gt
      have hlam_pos : 0 < lam := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _).trans hlam
      linarith [show 0 < lam / (i : ℝ) ^ (cp p) by positivity]
    obtain ⟨hit₀, _, _⟩ := arrivalTime_spec_of_degree_pos p hi hs1 hdeg_pos
    exact Set.mem_iUnion.mpr ⟨⟨arrivalTime p i ω, hit₀⟩, rfl, s, hs1, hs_gt⟩
  have hdisj : Pairwise (Disjoint on E) := by
    rintro ⟨t₁, _⟩ ⟨t₂, _⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun ω h1 h2 ↦ hne (Subtype.ext (h1.symm.trans h2))
  have htsum_le_one : (∑' t₀ : {t₀ : ℕ // i ≤ t₀}, paMeasure (E t₀)) ≤ 1 := by
    rw [← MeasureTheory.measure_iUnion hdisj fun t₀ ↦
      paFiltration.le t₀.1 _ (measurableSet_arrivalTime_eq p hi (hi.trans t₀.2))]
    exact prob_le_one
  let B := ENNReal.ofReal (C₁ * Real.exp (-C₂ * lam))
  have henn : paMeasure Target ≤ B :=
    ((measure_mono hcover).trans (measure_iUnion_le _)).trans
      ((tsum_le_tsum fun t₀ ↦ by
        have hof := ENNReal.ofReal_le_ofReal (hcond i t₀.1 lam hi t₀.2 hlam)
        rwa [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,
          ofReal_measureReal] at hof).trans
        (ENNReal.tsum_mul_right.trans_le
          ((mul_le_mul_of_nonneg_right htsum_le_one zero_le).trans_eq (one_mul B))))
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal

/-! ### Logarithmic Constant `C_p` and Union Bound (`\label{def:Cp}`) -/

private noncomputable def constCpParams {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ × ℝ :=
  let c₁ := Classical.choose (phi_bounds (show p < 2 by linarith))
  let C₁ := Classical.choose (thm_upper_degree hp0 hp1)
  let C₂ := Classical.choose (Classical.choose_spec (thm_upper_degree hp0 hp1))
  (c₁, max (2 / Real.log 2) ((10 + max 0 (Real.log C₁ / Real.log 2)) / C₂))

/-- Threshold constant `C_p > 0` (`\label{def:Cp}`, `clus_arxiv.tex:373–376`) chosen so that
`lam = (C_p / (2 c₁)) log t` makes the degree upper-tail bound smaller than `t^{-10}` for all
`t ≥ 2` and `0 ≤ p ≤ 1`. -/
noncomputable def constCp (p : ℝ) : ℝ :=
  if h : 0 ≤ p ∧ p ≤ 1 then 2 * (constCpParams h.1 h.2).1 * (constCpParams h.1 h.2).2 else 1

/-- Positivity of `constCp p` for `0 ≤ p ≤ 1`. -/
theorem constCp_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 < constCp p := by
  rw [constCp, dite_eq_left ⟨hp0, hp1⟩]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact mul_pos (mul_pos zero_lt_two
    (Classical.choose_spec (Classical.choose_spec (phi_bounds (show p < 2 by linarith)))).1)
    (lt_max_of_lt_left (by positivity))

/-- Single-vertex prefix degree tail bound up to time `t`: for `0 ≤ p ≤ 1`, `2 ≤ t`, and `1 ≤ v`,
`paMeasure.real {ω | ∃ r ∈ Finset.Icc 1 t, constCp p * r^{c_p} log t / v^{c_p} ≤ d_r(v)} ≤`
`t^{-10}`. -/
theorem constCp_prefix_tail_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t v : ℕ}
    (ht : 2 ≤ t) (hv : 1 ≤ v) :
    paMeasure.real {ω | ∃ r ∈ Finset.Icc 1 t,
      constCp p * (r : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p) ≤
        ((paGraph p r ω).degree v : ℝ)} ≤
      (t : ℝ) ^ (-10 : ℝ) := by
  have hphi_spec :=
    Classical.choose_spec (Classical.choose_spec (phi_bounds (show p < 2 by linarith)))
  let c₁ := Classical.choose (phi_bounds (show p < 2 by linarith))
  have hthm_spec := Classical.choose_spec (thm_upper_degree hp0 hp1)
  let C₁ := Classical.choose (thm_upper_degree hp0 hp1)
  let C₂ := Classical.choose hthm_spec
  let K := (constCpParams hp0 hp1).2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht2 : (2 : ℝ) ≤ t := Nat.cast_le.mpr ht
  have hlogt := Real.log_le_log zero_lt_two ht2
  have hK1 : 2 / Real.log 2 ≤ K := le_max_left _ _
  let lam : ℝ := K * Real.log (t : ℝ)
  have hlam_ge2 : 2 ≤ lam :=
    (show (2 : ℝ) = (2 / Real.log 2) * Real.log 2 by field_simp [hlog2.ne']).trans_le
      (mul_le_mul hK1 hlogt hlog2.le (lt_of_lt_of_le (by positivity) hK1).le)
  have hcp0 : 0 < cp p := cp_pos (by linarith)
  have hconst_eq : constCp p = 2 * c₁ * K := by rw [constCp, dite_eq_left ⟨hp0, hp1⟩]; rfl
  have hvcp_pos : 0 < (v : ℝ) ^ (cp p) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hv) _
  have hlam_gt : (v : ℝ) ^ (-cp p) < lam := by
    have h1 : (v : ℝ) ^ (-cp p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hv) (by linarith)
    linarith
  have ⟨hc₁, hC₁, hC₂⟩ : 0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ :=
    ⟨hphi_spec.1, (Classical.choose_spec hthm_spec).1, (Classical.choose_spec hthm_spec).2.1⟩
  let BadV : Set PAOmega := {ω | ∃ r ∈ Finset.Icc 1 t,
    constCp p * (r : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p) ≤
      ((paGraph p r ω).degree v : ℝ)}
  have hsub_v : BadV ⊆ {ω | ∃ s : ℕ, 1 ≤ s ∧
      lam / (v : ℝ) ^ (cp p) < ((paGraph p s ω).degree v : ℝ) / phi p s} := by
    rintro ω ⟨r, hr_mem, hr_le⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_mem).1
    have hrcp_pos : 0 < (r : ℝ) ^ (cp p) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr1) _
    refine ⟨r, hr1, ?_⟩
    have hnum_lt : lam * (c₁ * (r : ℝ) ^ (cp p)) <
        constCp p * (r : ℝ) ^ (cp p) * Real.log (t : ℝ) := by
      rw [hconst_eq]; dsimp [lam]
      nlinarith [mul_pos hc₁ (mul_pos hrcp_pos (lt_of_lt_of_le hlog2 hlogt))]
    calc lam / (v : ℝ) ^ (cp p)
        = (lam * (c₁ * (r : ℝ) ^ (cp p))) / ((v : ℝ) ^ (cp p) * (c₁ * (r : ℝ) ^ (cp p))) := by
          field_simp [hvcp_pos.ne', hc₁.ne', hrcp_pos.ne']
      _ < (constCp p * (r : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p)) /
            (c₁ * (r : ℝ) ^ (cp p)) :=
          (div_lt_div_of_pos_right hnum_lt (by positivity)).trans_eq (by ring)
      _ ≤ ((paGraph p r ω).degree v : ℝ) / (c₁ * (r : ℝ) ^ (cp p)) :=
          div_le_div_of_nonneg_right hr_le (by positivity)
      _ ≤ ((paGraph p r ω).degree v : ℝ) / phi p r :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (phi_pos (by linarith) r)
            (hphi_spec.2.2 r hr1).2
  have hK_mul : 10 + max 0 (Real.log C₁ / Real.log 2) ≤ C₂ * K :=
    ((div_le_iff₀ hC₂).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
  have hC₁_le : C₁ ≤ (t : ℝ) ^ (C₂ * K - 10) := by
    calc C₁ = (2 : ℝ) ^ (Real.log C₁ / Real.log 2) := by
          rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ hlog2.ne', Real.exp_log hC₁]
      _ ≤ (2 : ℝ) ^ (C₂ * K - 10) := Real.rpow_le_rpow_of_exponent_le one_le_two
            (by linarith [le_max_right 0 (Real.log C₁ / Real.log 2)])
      _ ≤ (t : ℝ) ^ (C₂ * K - 10) := Real.rpow_le_rpow zero_le_two ht2
            (by linarith [le_max_left 0 (Real.log C₁ / Real.log 2)])
  calc paMeasure.real BadV ≤ C₁ * Real.exp (-C₂ * lam) :=
        (measureReal_mono hsub_v).trans ((Classical.choose_spec hthm_spec).2.2 v lam hv hlam_gt)
    _ ≤ (t : ℝ) ^ (C₂ * K - 10) * (t : ℝ) ^ (-C₂ * K) := by
        rw [show Real.exp (-C₂ * lam) = (t : ℝ) ^ (-C₂ * K) by
          rw [Real.rpow_def_of_pos ht_pos]; congr 1; dsimp [lam]; ring]
        exact mul_le_mul_of_nonneg_right hC₁_le (Real.rpow_nonneg ht_pos.le _)
    _ = (t : ℝ) ^ (-10 : ℝ) := by rw [← Real.rpow_add ht_pos]; congr 1; ring

/-- Union bound across all vertices `1 ≤ i ≤ t` (`clus_arxiv.tex:378–380`): for `0 ≤ p ≤ 1` and
`t ≥ 2`, `paMeasure.real {ω | ∃ i ∈ Finset.Icc 1 t, constCp p * t^{c_p} log t / i^{c_p} ≤ d_t(i)} ≤`
`t^{-9}`. -/
theorem uppbounddeg_union_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℕ} (ht : 2 ≤ t) :
    paMeasure.real {ω | ∃ i ∈ Finset.Icc 1 t,
      constCp p * (t : ℝ) ^ (cp p) * Real.log (t : ℝ) / (i : ℝ) ^ (cp p) ≤
        ((paGraph p t ω).degree i : ℝ)} ≤
      (t : ℝ) ^ (-9 : ℝ) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  let Si : ℕ → Set PAOmega := fun i ↦ {ω | constCp p * (t : ℝ) ^ (cp p) * Real.log (t : ℝ) /
    (i : ℝ) ^ (cp p) ≤ ((paGraph p t ω).degree i : ℝ)}
  have hsingle : ∀ i ∈ Finset.Icc 1 t, paMeasure.real (Si i) ≤ (t : ℝ) ^ (-10 : ℝ) := by
    intro i hi_mem
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_mem).1
    refine (measureReal_mono (fun ω hω ↦ ?_)).trans
      (constCp_prefix_tail_bound hp0 hp1 ht hi1)
    exact ⟨t, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hω⟩
  rw [show {ω | ∃ i ∈ Finset.Icc 1 t, constCp p * (t : ℝ) ^ (cp p) * Real.log (t : ℝ) /
      (i : ℝ) ^ (cp p) ≤ ((paGraph p t ω).degree i : ℝ)} = ⋃ i ∈ Finset.Icc 1 t, Si i by
    ext ω; dsimp [Si]; simp]
  calc paMeasure.real (⋃ i ∈ Finset.Icc 1 t, Si i)
      ≤ ∑ i ∈ Finset.Icc 1 t, paMeasure.real (Si i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.Icc 1 t, (t : ℝ) ^ (-10 : ℝ) := Finset.sum_le_sum hsingle
    _ = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (-10 : ℝ) := by simp [Real.rpow_one]
    _ = (t : ℝ) ^ (-9 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num

end Papers.arxiv_1901_02486
