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

public import Papers.arxiv_1901_02486.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_1901_02486.Cherries
import Papers.arxiv_1901_02486.CliqueLower
import Papers.arxiv_1901_02486.Triangles

/-!
# Main Asymptotic Theorems for Global Clustering and Clique Number

This module formalizes Section 5 of Alves–Ribeiro–Sanchis (`arXiv:1901.02486v1`,
`clus_arxiv.tex`, lines 185–201 and 779–805), combining the cherry concentration bound
(`thm_cherries_concentration`), the expected triangle upper bound (`prop_expected_triangles`), and
the high-probability clique lower bound (`ars17_clique_lower_bound`) to prove the main asymptotic
concentration theorems for the global clustering coefficient `τ(G_t)` and the clique number
`ω(G_t)`, together with intended-domain non-vacuity and boundary witnesses at `p ∈ {0, 1}`.

## Main declarations

* `thm_global_clustering`: concentration of `globalClustering (paGraph p t ω)` around
  `t ^ (-gamma p)` for `0 < p < 1` (`\label{thm:clustering}`, `clus_arxiv.tex:185–193, 789–799`).
* `thm_clique_number`: concentration of `omega (paGraph p t ω)` between
  `t ^ ((1 - ε) * (1 - p) / (2 - p))` and `t ^ ((1 - p) / (2 - p)) * (log t) ^ 3` for
  `0 < p ≤ 1` (`\label{teo:clique}`, `clus_arxiv.tex:197–201, 804–805`).
* `intended_domain_nonvacuous`: concrete inhabitation of the parameter regime `0 < p < 1`,
  `0 < ε < 1`, and nontrivial vertex set `V(paGraph p 3 ω₀) = Set.Icc 1 3`.
* `boundary_p_zero_degenerate`: almost-sure degeneracy of `paGraph 0 t` (`|V| = 1`, `ω = 1`,
  `𝒯 = 0`, `𝒞 = 0`, so `τ` is undefined) at the pure-edge-step boundary `p = 0`.
* `boundary_p_one_no_triangles`: almost-sure tree-plus-loop triangle-free behavior (`|V| = t`,
  `𝒯 = 0`, and for `t ≥ 3`, `1 ≤ 𝒞` and `τ = 0`) at the pure-vertex-step boundary `p = 1`.
* `not_thm_clustering_at_zero`, `not_thm_clustering_at_one`, `not_thm_clique_at_zero`,
  `not_lemma_neigh_at_zero`, `not_thm_cherries_at_zero`: formal refutations at `p ∈ {0, 1}`.

## Source correspondence

Compiled source `clus_arxiv.tex`:
* Section 1.2 & Section 5 (`\label{thm:clustering}`, lines 185–193, 789–799):
  `thm_global_clustering`.
* Section 1.3 & Section 5 (`\label{teo:clique}`, lines 197–201, 804–805):
  `thm_clique_number`.
* Boundary regimes & endpoint refutations (`p ∈ {0, 1}`): `boundary_p_zero_degenerate`,
  `boundary_p_one_no_triangles`, `not_thm_clustering_at_zero`, `not_thm_clustering_at_one`,
  `not_thm_clique_at_zero`, `not_lemma_neigh_at_zero`, `not_thm_cherries_at_zero`.

## Formalization notes

See `Papers/arxiv-1901.02486/README.md` for endpoint exclusions (`p ∈ {0, 1}` for Theorem 1,
`p = 0` for Theorem 2, Lemma 1, and Theorem 4), the `(s₁ s₂ s₃)^p` display typo in Eqs. (4.13)
and (4.18), and the generalization of Theorem 1 to all `ε > 0`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Graph Topology

namespace Papers.arxiv_1901_02486

/-! ### Measurability, Integrability, and Asymptotic Helper Lemmas -/

/-- Any event determined by `paState p t ω` is measurable in `PAOmega`. -/
private lemma measurableSet_paState_pred (p : ℝ) (t : ℕ) (P : Graph ℕ ℕ × ℕ → Prop) :
    MeasurableSet {ω : PAOmega | P (paState p t ω)} := by
  classical
  have hfin : FinAdapted (paFiltration t)
      (fun ω : PAOmega ↦ if P (paState p t ω) then (1 : ℝ) else 0) :=
    (paState_finAdapted p t).comp fun st ↦ if P st then (1 : ℝ) else 0
  have hmeas := (FinAdapted.stronglyMeasurable hfin).measurable (measurableSet_singleton (1 : ℝ))
  have heq : (fun ω : PAOmega ↦ if P (paState p t ω) then (1 : ℝ) else 0) ⁻¹' {1} =
      {ω : PAOmega | P (paState p t ω)} := by
    ext ω; simp
  rw [← heq]
  exact paFiltration.le t _ hmeas

/-- Any event determined solely by `paGraph p t ω` is measurable in `PAOmega`. -/
private lemma measurableSet_paGraph_pred (p : ℝ) (t : ℕ) (P : Graph ℕ ℕ → Prop) :
    MeasurableSet {ω : PAOmega | P (paGraph p t ω)} := by
  simpa [paGraph_def] using measurableSet_paState_pred p t (fun st ↦ P st.1)

/-- Measurability of the `p = 0` boundary degeneracy event. -/
private lemma measurableSet_boundary_zero (t : ℕ) :
    MeasurableSet {ω : PAOmega |
      paNumVertices 0 t ω = 1 ∧
      omega (paGraph 0 t ω) = 1 ∧
      numTriangles (paGraph 0 t ω) = 0 ∧
      numCherries (paGraph 0 t ω) = 0} := by
  simpa [paGraph_def, paNumVertices_def] using
    measurableSet_paState_pred 0 t fun st ↦
      st.2 = 1 ∧ omega st.1 = 1 ∧ numTriangles st.1 = 0 ∧ numCherries st.1 = 0

/-- Measurability of the `p = 1` triangle-free boundary event. -/
private lemma measurableSet_boundary_one (t : ℕ) :
    MeasurableSet {ω : PAOmega |
      paNumVertices 1 t ω = t ∧
      numTriangles (paGraph 1 t ω) = 0 ∧
      (3 ≤ t → 1 ≤ numCherries (paGraph 1 t ω) ∧ globalClustering (paGraph 1 t ω) = 0)} := by
  simpa [paGraph_def, paNumVertices_def] using
    measurableSet_paState_pred 1 t fun st ↦
      st.2 = t ∧ numTriangles st.1 = 0 ∧
        (3 ≤ t → 1 ≤ numCherries st.1 ∧ globalClustering st.1 = 0)

/-- `(numTriangles (paGraph p t ω) : ℝ)` is integrable under `paMeasure`. -/
private lemma integrable_numTriangles_paGraph (p : ℝ) (t : ℕ) :
    Integrable (fun ω : PAOmega ↦ (numTriangles (paGraph p t ω) : ℝ)) paMeasure := by
  have hfin : FinAdapted (paFiltration t)
      (fun ω : PAOmega ↦ (numTriangles (paGraph p t ω) : ℝ)) := by
    have heq : (fun ω : PAOmega ↦ (numTriangles (paGraph p t ω) : ℝ)) =
        fun ω ↦ (numTriangles (paState p t ω).1 : ℝ) := by
      ext ω; rw [paGraph_def]
    rw [heq]
    exact (paState_finAdapted p t).comp fun st ↦ (numTriangles st.1 : ℝ)
  exact hfin.integrable_paMeasure (paFiltration.le t)

/-- `(Real.log t) ^ k / t ^ r → 0` as `t → ∞` for every `k : ℕ` and `r > 0`. -/
private lemma tendsto_log_pow_div_rpow_zero (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ k / (t : ℝ) ^ r) atTop (nhds 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (k : ℝ) * Real.exp (-r * x)) atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) r hr
  have hcomp : Tendsto (fun t : ℕ ↦
      (Real.log (t : ℝ)) ^ (k : ℝ) * Real.exp (-r * Real.log (t : ℝ))) atTop (nhds 0) :=
    hlim.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [Real.rpow_natCast, Real.rpow_def_of_pos ht_pos, div_eq_mul_inv, ← Real.exp_neg]
  congr 2
  ring

/-- For any `k : ℕ`, `r > 0`, and `c > 0`, `(Real.log t) ^ k ≤ c * t ^ r` holds eventually. -/
private lemma eventually_log_pow_le_mul_rpow (k : ℕ) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop, (Real.log (t : ℝ)) ^ k ≤ c * (t : ℝ) ^ r := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_pow_div_rpow_zero k hr).eventually_lt_const hc] with t ht hlt
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hrpow_pos : 0 < (t : ℝ) ^ r := Real.rpow_pos_of_pos ht_pos r
  exact ((div_lt_iff₀ hrpow_pos).mp hlt).le

/-- Exact binomial identity `k.choose 3 * 6 = k * (k - 1) * (k - 2)` for `3 ≤ k`. -/
private lemma choose_three_mul_six {k : ℕ} (hk : 3 ≤ k) :
    k.choose 3 * 6 = k * (k - 1) * (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  have htwo : ∀ n : ℕ, (3 + n).choose 2 * 2 = (3 + n) * (3 + n - 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ihn =>
      have hc : (3 + (n + 1)).choose 2 = (3 + n).choose 1 + (3 + n).choose 2 := by
        rw [show 3 + (n + 1) = (3 + n) + 1 by omega, Nat.choose_succ_succ]
      have hsub1 : 3 + n - 1 = n + 2 := by omega
      have hsub2 : 3 + (n + 1) - 1 = n + 3 := by omega
      rw [hc, Nat.choose_one_right, Nat.add_mul, ihn, hsub1, hsub2]
      ring
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : (3 + (m + 1)).choose 3 = (3 + m).choose 3 + (3 + m).choose 2 := by
      rw [show 3 + (m + 1) = (3 + m) + 1 by omega, Nat.choose_succ_succ, add_comm]
    have h2 := htwo m
    have h3 : (3 + m).choose 2 * 6 = 3 * ((3 + m) * (3 + m - 1)) := by omega
    rw [h1, Nat.add_mul, ih, h3]
    have ha : 3 + m - 1 = m + 2 := by omega
    have hb : 3 + m - 2 = m + 1 := by omega
    have hc : 3 + (m + 1) - 1 = m + 3 := by omega
    have hd : 3 + (m + 1) - 2 = m + 2 := by omega
    rw [ha, hb, hc, hd]
    ring

/-- If `6 ≤ B ≤ (omega G : ℝ)` and `V(G).Finite`, then `(1 / 27) * B ^ 3 ≤ numTriangles G`. -/
private lemma one_div_27_mul_cube_le_numTriangles {G : Graph ℕ ℕ} (hfin : V(G).Finite)
    {B : ℝ} (hB6 : 6 ≤ B) (hB : B ≤ (omega G : ℝ)) :
    (1 / 27 : ℝ) * B ^ 3 ≤ (numTriangles G : ℝ) := by
  have hk6_real : (6 : ℝ) ≤ (omega G : ℝ) := hB6.trans hB
  have hk6 : 6 ≤ omega G := by exact_mod_cast hk6_real
  have hchoose_nat : (omega G).choose 3 ≤ numTriangles G :=
    choose_three_le_numTriangles_of_le_omega hfin le_rfl
  have hchoose_real : ((omega G).choose 3 : ℝ) ≤ (numTriangles G : ℝ) :=
    Nat.cast_le.mpr hchoose_nat
  have hbinom_nat : (omega G).choose 3 * 6 = (omega G) * (omega G - 1) * (omega G - 2) :=
    choose_three_mul_six (by omega)
  have hbinom_real : ((omega G).choose 3 : ℝ) * 6 =
      (omega G : ℝ) * ((omega G : ℝ) - 1) * ((omega G : ℝ) - 2) := by
    have hcast : (((omega G).choose 3 * 6 : ℕ) : ℝ) =
        ((omega G * (omega G - 1) * (omega G - 2) : ℕ) : ℝ) :=
      congrArg Nat.cast hbinom_nat
    push_cast [Nat.cast_sub (by omega : 1 ≤ omega G),
      Nat.cast_sub (by omega : 2 ≤ omega G)] at hcast
    exact hcast
  set k : ℝ := (omega G : ℝ)
  have hk_half1 : k / 2 ≤ k - 1 := by linarith
  have hk_half2 : k / 2 ≤ k - 2 := by linarith
  have hprod_ge : k ^ 3 / 4 ≤ k * (k - 1) * (k - 2) := by
    calc k ^ 3 / 4 = k * (k / 2) * (k / 2) := by ring
      _ ≤ k * (k - 1) * (k - 2) := by
          have hk0 : 0 ≤ k := by linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hk_half1 hk0) hk_half2 (by linarith)
            (mul_nonneg hk0 (by linarith))
  have hB_cube : B ^ 3 ≤ k ^ 3 := pow_le_pow_left₀ (by linarith) hB 3
  linarith

/-- Markov upper-tail bound for `numTriangles (paGraph p t ω)` at level
`c * t ^ (3 * alpha p) * (Real.log t) ^ 9`. -/
private lemma tendsto_prob_numTriangles_ge_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun t : ℕ ↦ paMeasure.real {ω |
        c * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 9 ≤
          (numTriangles (paGraph p t ω) : ℝ)})
      atTop (nhds 0) := by
  obtain ⟨C_tri, hC_tri, h_exp⟩ := prop_expected_triangles hp0 hp1
  have h_log_top : Tendsto (fun t : ℕ ↦ (C_tri / c) / Real.log (t : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_ev : ∀ᶠ t : ℕ in atTop,
      paMeasure.real {ω |
        c * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 9 ≤
          (numTriangles (paGraph p t ω) : ℝ)} ≤ (C_tri / c) / Real.log (t : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (t : ℝ) :=
      lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two (Nat.cast_le.mpr ht))
    let thresh : ℝ := c * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 9
    have hthresh_pos : 0 < thresh := by dsimp only [thresh]; positivity
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ Nat.cast_nonneg (numTriangles (paGraph p t ω)))
      (integrable_numTriangles_paGraph p t) thresh
    have hexp_t := h_exp t ht
    have hmul_le : thresh * paMeasure.real {ω | thresh ≤ (numTriangles (paGraph p t ω) : ℝ)} ≤
        C_tri * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := hmarkov.trans hexp_t
    have hpos_pow : 0 < (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by positivity
    have hfactor : thresh * paMeasure.real {ω | thresh ≤ (numTriangles (paGraph p t ω) : ℝ)} =
        (paMeasure.real {ω | thresh ≤ (numTriangles (paGraph p t ω) : ℝ)} *
          Real.log (t : ℝ) * c) * ((t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8) := by
      dsimp only [thresh]; ring
    have hstep1 : paMeasure.real {ω | thresh ≤ (numTriangles (paGraph p t ω) : ℝ)} *
        Real.log (t : ℝ) * c ≤ C_tri := by
      have hmul_le' : (paMeasure.real {ω | thresh ≤ (numTriangles (paGraph p t ω) : ℝ)} *
          Real.log (t : ℝ) * c) * ((t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8) ≤
          C_tri * ((t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8) := by
        linarith [hfactor, hmul_le, show C_tri * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 =
          C_tri * ((t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8) by ring]
      exact le_of_mul_le_mul_right hmul_le' hpos_pow
    have hstep2 : paMeasure.real {ω | thresh ≤ (numTriangles (paGraph p t ω) : ℝ)} *
        Real.log (t : ℝ) ≤ C_tri / c :=
      (le_div_iff₀ hc).mpr hstep1
    exact (le_div_iff₀ hlog_pos).mpr hstep2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_log_top
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_ev

/-- If `E t` is measurable and `paMeasure.real Eᶜ → 0`, then `paMeasure.real E → 1`. -/
private lemma tendsto_measureReal_of_compl_zero {E : ℕ → Set PAOmega}
    (hmeas : ∀ t, MeasurableSet (E t))
    (hcompl : Tendsto (fun t ↦ paMeasure.real (E t)ᶜ) atTop (nhds 0)) :
    Tendsto (fun t ↦ paMeasure.real (E t)) atTop (nhds 1) := by
  have heq : (fun t ↦ paMeasure.real (E t)) = fun t ↦ 1 - paMeasure.real (E t)ᶜ := by
    ext t
    have hsum := (measureReal_add_measureReal_compl (μ := paMeasure) (hmeas t)).trans probReal_univ
    linarith
  rw [heq]
  simpa using tendsto_const_nhds.sub hcompl

/-- If `E₁ t` and `E₂ t` are measurable and both have `paMeasure.real (Eᵢ t) → 1`, then
`paMeasure.real (E₁ t ∩ E₂ t) → 1`. -/
private lemma tendsto_measureReal_inter_two {E₁ E₂ : ℕ → Set PAOmega}
    (hm₁ : ∀ t, MeasurableSet (E₁ t)) (hm₂ : ∀ t, MeasurableSet (E₂ t))
    (h₁ : Tendsto (fun t ↦ paMeasure.real (E₁ t)) atTop (nhds 1))
    (h₂ : Tendsto (fun t ↦ paMeasure.real (E₂ t)) atTop (nhds 1)) :
    Tendsto (fun t ↦ paMeasure.real (E₁ t ∩ E₂ t)) atTop (nhds 1) := by
  have h_ev : ∀ᶠ t in atTop,
      paMeasure.real (E₁ t) + paMeasure.real (E₂ t) - 1 ≤ paMeasure.real (E₁ t ∩ E₂ t) := by
    filter_upwards with t
    have hs1 := (measureReal_add_measureReal_compl (μ := paMeasure) (hm₁ t)).trans probReal_univ
    have hs2 := (measureReal_add_measureReal_compl (μ := paMeasure) (hm₂ t)).trans probReal_univ
    have hs12 := (measureReal_add_measureReal_compl (μ := paMeasure)
      ((hm₁ t).inter (hm₂ t))).trans probReal_univ
    have hunion : paMeasure.real (E₁ t ∩ E₂ t)ᶜ ≤
        paMeasure.real (E₁ t)ᶜ + paMeasure.real (E₂ t)ᶜ := by
      rw [Set.compl_inter]
      exact measureReal_union_le _ _
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (h₁.add h₂).sub (tendsto_const_nhds (x := (1 : ℝ))))
    tendsto_const_nhds h_ev
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-! ### Main Theorems (`\label{thm:clustering}` and `\label{teo:clique}`) -/

/-- Global clustering coefficient concentration (`\label{thm:clustering}`,
`clus_arxiv.tex:185–193, 789–799`): for `0 < p < 1` and `0 < ε` (generalizing `0 < ε < 1`), there
exist positive constants `C₁, C₂ > 0` such that
`paMeasure.real {ω | C₁ / t ^ (gamma p * (1 + ε)) ≤ globalClustering (paGraph p t ω) ∧`
`globalClustering (paGraph p t ω) ≤ C₂ / t ^ (gamma p * (1 - ε))} → 1` as `t → ∞`. -/
theorem thm_global_clustering {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      Filter.Tendsto
        (fun t : ℕ ↦ paMeasure.real {ω |
          C₁ / (t : ℝ) ^ (gamma p * (1 + ε)) ≤ globalClustering (paGraph p t ω) ∧
          globalClustering (paGraph p t ω) ≤ C₂ / (t : ℝ) ^ (gamma p * (1 - ε))})
        Filter.atTop (nhds 1) := by
  have hgp : 0 < gamma p := gamma_pos (by linarith : p < 2)
  have hap : 0 < alpha p := alpha_pos hp1
  have h2p : 0 < 2 - p := by linarith
  let η₁ : ℝ := min (1 / 2) (gamma p * ε / (2 * (2 - p)))
  let η₂ : ℝ := min (1 / 2) (gamma p * ε / (6 * alpha p))
  have hη₁_pos : 0 < η₁ := lt_min (by norm_num) (by positivity)
  have hη₂_pos : 0 < η₂ := lt_min (by norm_num) (by positivity)
  have hη₂_lt1 : η₂ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη₁_bound : (2 - p) * η₁ ≤ gamma p * ε / 2 := by
    have hle : η₁ ≤ gamma p * ε / (2 * (2 - p)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle h2p.le
    refine hmul.trans_eq ?_
    field_simp [h2p.ne']
  have hη₂_bound : 3 * alpha p * η₂ ≤ gamma p * ε / 2 := by
    have hle : η₂ ≤ gamma p * ε / (6 * alpha p) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 3 * alpha p)
    refine hmul.trans_eq ?_
    field_simp [hap.ne']
    ring
  obtain ⟨C_ch_lo, C_ch_hi, C_ch_err, δ_ch, hC_ch_lo, hC_ch_hi, hC_ch_err, hδ_ch, h_cherries⟩ :=
    thm_cherries_concentration hp0 hp1.le hη₁_pos
  refine ⟨1 / (9 * C_ch_hi), 3 / C_ch_lo, by positivity, by positivity, ?_⟩
  let P₁ : ℕ → Graph ℕ ℕ → Prop := fun t G ↦
    C_ch_lo * (t : ℝ) ^ ((2 - p) * (1 - η₁)) ≤ (numCherries G : ℝ) ∧
    (numCherries G : ℝ) ≤ C_ch_hi * (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2
  let P₂ : ℕ → Graph ℕ ℕ → Prop := fun t G ↦
    (t : ℝ) ^ (alpha p * (1 - η₂)) ≤ (omega G : ℝ)
  let P₃ : ℕ → Graph ℕ ℕ → Prop := fun t G ↦
    (numTriangles G : ℝ) ≤ 1 * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 9
  let E₁ : ℕ → Set PAOmega := fun t ↦ {ω | P₁ t (paGraph p t ω)}
  let E₂ : ℕ → Set PAOmega := fun t ↦ {ω | P₂ t (paGraph p t ω)}
  let E₃ : ℕ → Set PAOmega := fun t ↦ {ω | P₃ t (paGraph p t ω)}
  have hm₁ : ∀ t, MeasurableSet (E₁ t) := fun t ↦ measurableSet_paGraph_pred p t (P₁ t)
  have hm₂ : ∀ t, MeasurableSet (E₂ t) := fun t ↦ measurableSet_paGraph_pred p t (P₂ t)
  have hm₃ : ∀ t, MeasurableSet (E₃ t) := fun t ↦ measurableSet_paGraph_pred p t (P₃ t)
  have h_tendsto_E₁ : Tendsto (fun t ↦ paMeasure.real (E₁ t)) atTop (nhds 1) := by
    have h_err : Tendsto (fun t : ℕ ↦ 1 - C_ch_err * (t : ℝ) ^ (-δ_ch)) atTop (nhds 1) := by
      have hr : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (-δ_ch)) atTop (nhds 0) :=
        (show (fun t : ℕ ↦ (t : ℝ) ^ (-δ_ch)) = (fun x : ℝ ↦ x ^ (-δ_ch)) ∘ Nat.cast by
          ext; simp) ▸ (tendsto_rpow_neg_atTop hδ_ch).comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub (hr.const_mul C_ch_err)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_err tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    filter_upwards [eventually_ge_atTop 2] with t ht
    exact h_cherries t ht
  have h_tendsto_E₂ : Tendsto (fun t ↦ paMeasure.real (E₂ t)) atTop (nhds 1) :=
    ars17_clique_lower_bound hp0 hp1.le hη₂_pos hη₂_lt1
  have h_tendsto_E₃ : Tendsto (fun t ↦ paMeasure.real (E₃ t)) atTop (nhds 1) := by
    refine tendsto_measureReal_of_compl_zero hm₃ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_prob_numTriangles_ge_zero hp0.le hp1.le zero_lt_one)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards with t
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [E₃, P₃, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact hω.le
  have h_tendsto_inter : Tendsto (fun t ↦ paMeasure.real ((E₁ t ∩ E₂ t) ∩ E₃ t)) atTop (nhds 1) :=
    tendsto_measureReal_inter_two (fun t ↦ (hm₁ t).inter (hm₂ t)) hm₃
      (tendsto_measureReal_inter_two hm₁ hm₂ h_tendsto_E₁ h_tendsto_E₂) h_tendsto_E₃
  have hα₂_pos : 0 < alpha p * (1 - η₂) := by
    have : η₂ ≤ 1 / 2 := min_le_left _ _
    nlinarith
  have h_rpow_six : ∀ᶠ t : ℕ in atTop, (6 : ℝ) ≤ (t : ℝ) ^ (alpha p * (1 - η₂)) :=
    ((tendsto_rpow_atTop hα₂_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 6
  have h_log2 : ∀ᶠ t : ℕ in atTop, (Real.log (t : ℝ)) ^ 2 ≤ 1 * (t : ℝ) ^ (gamma p * ε / 2) :=
    eventually_log_pow_le_mul_rpow 2 (by positivity) zero_lt_one
  have h_log9 : ∀ᶠ t : ℕ in atTop, (Real.log (t : ℝ)) ^ 9 ≤ 1 * (t : ℝ) ^ (gamma p * ε / 2) :=
    eventually_log_pow_le_mul_rpow 9 (by positivity) zero_lt_one
  have h_sub : ∀ᶠ t : ℕ in atTop,
      paMeasure.real ((E₁ t ∩ E₂ t) ∩ E₃ t) ≤
        paMeasure.real {ω |
          (1 / (9 * C_ch_hi)) / (t : ℝ) ^ (gamma p * (1 + ε)) ≤ globalClustering (paGraph p t ω) ∧
          globalClustering (paGraph p t ω) ≤ (3 / C_ch_lo) / (t : ℝ) ^ (gamma p * (1 - ε))} := by
    filter_upwards [eventually_ge_atTop 2, h_rpow_six, h_log2, h_log9]
      with t ht h6 hlog2_le hlog9_le
    refine measureReal_mono fun ω hω ↦ ?_
    dsimp only [E₁, E₂, E₃, P₁, P₂, P₃, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω ⊢
    rcases hω with ⟨⟨⟨hch_lo, hch_hi⟩, hclq⟩, htri_hi⟩
    simp only [one_mul] at htri_hi hlog2_le hlog9_le
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have ht_ge1 : 1 ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hch_pos : 0 < (numCherries (paGraph p t ω) : ℝ) :=
      lt_of_lt_of_le (by positivity) hch_lo
    have htri_lo : (1 / 27 : ℝ) * (t : ℝ) ^ (3 * alpha p * (1 - η₂)) ≤
        (numTriangles (paGraph p t ω) : ℝ) := by
      have hcube := one_div_27_mul_cube_le_numTriangles
        (paGraph_vertexSet_finite p (by omega : 1 ≤ t) ω) h6 hclq
      have hpow_eq : ((t : ℝ) ^ (alpha p * (1 - η₂))) ^ 3 =
          (t : ℝ) ^ (3 * alpha p * (1 - η₂)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        congr 1; push_cast; ring
      rwa [hpow_eq] at hcube
    have hch_upper : (numCherries (paGraph p t ω) : ℝ) ≤
        C_ch_hi * (t : ℝ) ^ (2 - p + gamma p * ε / 2) := by
      calc (numCherries (paGraph p t ω) : ℝ)
          ≤ C_ch_hi * (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2 := hch_hi
        _ ≤ C_ch_hi * (t : ℝ) ^ (2 - p) * (t : ℝ) ^ (gamma p * ε / 2) :=
            mul_le_mul_of_nonneg_left hlog2_le (by positivity)
        _ = C_ch_hi * ((t : ℝ) ^ (2 - p) * (t : ℝ) ^ (gamma p * ε / 2)) := by ring
        _ = C_ch_hi * (t : ℝ) ^ (2 - p + gamma p * ε / 2) := by
            rw [← Real.rpow_add ht_pos]
    have htri_upper : (numTriangles (paGraph p t ω) : ℝ) ≤
        (t : ℝ) ^ (3 * alpha p + gamma p * ε / 2) := by
      calc (numTriangles (paGraph p t ω) : ℝ)
          ≤ (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 9 := htri_hi
        _ ≤ (t : ℝ) ^ (3 * alpha p) * (t : ℝ) ^ (gamma p * ε / 2) :=
            mul_le_mul_of_nonneg_left hlog9_le (by positivity)
        _ = (t : ℝ) ^ (3 * alpha p + gamma p * ε / 2) := by
            rw [← Real.rpow_add ht_pos]
    have hgamma := gamma_eq_sub_three_alpha p
    rw [globalClustering_def]
    constructor
    · have hexp_lo : -(gamma p * (1 + ε)) ≤
          3 * alpha p * (1 - η₂) - (2 - p + gamma p * ε / 2) := by linarith
      have hrpow_lo : (t : ℝ) ^ (-(gamma p * (1 + ε))) ≤
          (t : ℝ) ^ (3 * alpha p * (1 - η₂) - (2 - p + gamma p * ε / 2)) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_lo
      calc (1 / (9 * C_ch_hi)) / (t : ℝ) ^ (gamma p * (1 + ε))
          = (1 / (9 * C_ch_hi)) * (t : ℝ) ^ (-(gamma p * (1 + ε))) := by
            rw [div_eq_mul_inv, Real.rpow_neg ht_pos.le]
        _ ≤ (1 / (9 * C_ch_hi)) *
              (t : ℝ) ^ (3 * alpha p * (1 - η₂) - (2 - p + gamma p * ε / 2)) :=
            mul_le_mul_of_nonneg_left hrpow_lo (by positivity)
        _ = (3 * ((1 / 27) * (t : ℝ) ^ (3 * alpha p * (1 - η₂)))) /
              (C_ch_hi * (t : ℝ) ^ (2 - p + gamma p * ε / 2)) := by
            rw [Real.rpow_sub ht_pos]
            field_simp [hC_ch_hi.ne', (Real.rpow_pos_of_pos ht_pos _).ne']
            ring
        _ ≤ (3 * (numTriangles (paGraph p t ω) : ℝ)) / (numCherries (paGraph p t ω) : ℝ) :=
            div_le_div₀ (by positivity) (by linarith) hch_pos hch_upper
    · have hexp_hi : 3 * alpha p + gamma p * ε / 2 - (2 - p) * (1 - η₁) ≤
          -(gamma p * (1 - ε)) := by linarith
      have hrpow_hi : (t : ℝ) ^ (3 * alpha p + gamma p * ε / 2 - (2 - p) * (1 - η₁)) ≤
          (t : ℝ) ^ (-(gamma p * (1 - ε))) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_hi
      calc (3 * (numTriangles (paGraph p t ω) : ℝ)) / (numCherries (paGraph p t ω) : ℝ)
          ≤ (3 * (t : ℝ) ^ (3 * alpha p + gamma p * ε / 2)) /
              (C_ch_lo * (t : ℝ) ^ ((2 - p) * (1 - η₁))) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hch_lo
        _ = (3 / C_ch_lo) *
              (t : ℝ) ^ (3 * alpha p + gamma p * ε / 2 - (2 - p) * (1 - η₁)) := by
            rw [Real.rpow_sub ht_pos]
            field_simp [hC_ch_lo.ne', (Real.rpow_pos_of_pos ht_pos _).ne']
        _ ≤ (3 / C_ch_lo) * (t : ℝ) ^ (-(gamma p * (1 - ε))) :=
            mul_le_mul_of_nonneg_left hrpow_hi (by positivity)
        _ = (3 / C_ch_lo) / (t : ℝ) ^ (gamma p * (1 - ε)) := by
            rw [Real.rpow_neg ht_pos.le]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_tendsto_inter tendsto_const_nhds h_sub
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- **Clique number concentration (`\label{teo:clique}`, `clus_arxiv.tex:197–201, 804–805`)**:
for `0 < p ≤ 1` and `0 < ε < 1`, the clique number `omega (paGraph p t ω)` satisfies
`paMeasure.real {ω | t ^ ((1 - ε) * (1 - p) / (2 - p)) ≤ omega (paGraph p t ω) ∧`
`omega (paGraph p t ω) ≤ t ^ ((1 - p) / (2 - p)) * (log t) ^ 3} → 1` as `t → ∞`. -/
theorem thm_clique_number {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto
      (fun t : ℕ ↦ paMeasure.real {ω |
        (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p)) ≤ (omega (paGraph p t ω) : ℝ) ∧
        (omega (paGraph p t ω) : ℝ) ≤
          (t : ℝ) ^ ((1 - p) / (2 - p)) * (Real.log (t : ℝ)) ^ 3})
      Filter.atTop (nhds 1) := by
  rcases hp1.eq_or_lt with rfl | hp1
  · have h_ev : ∀ᶠ t : ℕ in atTop,
        paMeasure.real {ω |
          (t : ℝ) ^ ((1 - ε) * (1 - 1) / (2 - 1)) ≤ (omega (paGraph 1 t ω) : ℝ) ∧
          (omega (paGraph 1 t ω) : ℝ) ≤
            (t : ℝ) ^ ((1 - 1 : ℝ) / (2 - 1)) * (Real.log (t : ℝ)) ^ 3} = 1 := by
      filter_upwards [eventually_ge_atTop 1,
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
        with t ht hlog2
      dsimp only [Function.comp_apply] at hlog2
      have hprob1 := paMeasure_real_forall_coord_zero
        (measurableSet_Iic (a := (1 : ℝ))) (unitUniform_le_p zero_le_one le_rfl) t
      have hsub : {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ Set.Iic (1 : ℝ)} ⊆
          {ω |
            (t : ℝ) ^ ((1 - ε) * (1 - 1) / (2 - 1)) ≤ (omega (paGraph 1 t ω) : ℝ) ∧
            (omega (paGraph 1 t ω) : ℝ) ≤
              (t : ℝ) ^ ((1 - 1 : ℝ) / (2 - 1)) * (Real.log (t : ℝ)) ^ 3} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hω
        simp only [Set.mem_ofPred_eq, sub_self, mul_zero, zero_div, Real.rpow_zero, one_mul]
        have h1 : 1 ≤ omega (paGraph 1 t ω) := by
          rw [omega_def, SimpleGraph.cliqueNum]
          refine le_csSup ⟨t, fun n ⟨s, hs⟩ ↦ ?_⟩
            ⟨{1}, (SimpleGraph.isNClique_singleton (a := 1)).mpr rfl⟩
          rw [← hs.2]
          rcases le_or_gt s.card 1 with hs1 | hs1
          · exact hs1.trans ht
          · refine (Finset.card_le_card (t := Finset.Icc 1 t) fun u hu ↦ ?_).trans
              (by rw [Nat.card_Icc]; omega)
            obtain ⟨v, hv, huv⟩ := Finset.exists_mem_ne hs1 u
            have huV := ((underlyingSimpleGraph_adj.mp (hs.1 hu hv huv.symm)).2).left_mem
            rw [paGraph_vertexSet 1 ht ω, Set.mem_Icc] at huV
            exact Finset.mem_Icc.mpr ⟨huV.1, huV.2.trans (paNumVertices_le 1 ht ω)⟩
        have htree := (paGraph_p_one_tree_invariants ht hω).2
        have htri0 := isTreeStepEdges_numTriangles_eq_zero ht htree
        have hle2 : omega (paGraph 1 t ω) ≤ 2 := by
          by_contra hgt
          push Not at hgt
          have htri_pos := choose_three_le_numTriangles_of_le_omega
            (paGraph_vertexSet_finite 1 ht ω) hgt
          simp [htri0] at htri_pos
        have hlog_cube : (2 : ℝ) ≤ (Real.log (t : ℝ)) ^ 3 :=
          (by norm_num : (2 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hlog2 3)
        exact ⟨by exact_mod_cast h1,
          (by exact_mod_cast hle2 : (omega (paGraph 1 t ω) : ℝ) ≤ 2).trans hlog_cube⟩
      exact le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
        (hprob1.symm.trans_le (measureReal_mono hsub))
    exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ by dsimp only; exact h.symm)
  have hap : 0 < alpha p := alpha_pos hp1
  let P_lo : ℕ → Graph ℕ ℕ → Prop := fun t G ↦
    (t : ℝ) ^ (alpha p * (1 - ε)) ≤ (omega G : ℝ)
  let P_tri : ℕ → Graph ℕ ℕ → Prop := fun t G ↦
    (numTriangles G : ℝ) ≤ (1 / 27 : ℝ) * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 9
  let E_lo : ℕ → Set PAOmega := fun t ↦ {ω | P_lo t (paGraph p t ω)}
  let E_tri : ℕ → Set PAOmega := fun t ↦ {ω | P_tri t (paGraph p t ω)}
  have hm_lo : ∀ t, MeasurableSet (E_lo t) := fun t ↦ measurableSet_paGraph_pred p t (P_lo t)
  have hm_tri : ∀ t, MeasurableSet (E_tri t) := fun t ↦ measurableSet_paGraph_pred p t (P_tri t)
  have h_tendsto_lo : Tendsto (fun t ↦ paMeasure.real (E_lo t)) atTop (nhds 1) :=
    ars17_clique_lower_bound hp0 hp1.le hε0 hε1
  have h_tendsto_tri : Tendsto (fun t ↦ paMeasure.real (E_tri t)) atTop (nhds 1) := by
    refine tendsto_measureReal_of_compl_zero hm_tri ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_prob_numTriangles_ge_zero hp0.le hp1.le (by norm_num : (0 : ℝ) < 1 / 27))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards with t
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [E_tri, P_tri, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact hω.le
  have h_tendsto_inter := tendsto_measureReal_inter_two hm_lo hm_tri h_tendsto_lo h_tendsto_tri
  have h_six_ev : ∀ᶠ t : ℕ in atTop,
      (6 : ℝ) ≤ (t : ℝ) ^ (alpha p) * (Real.log (t : ℝ)) ^ 3 := by
    filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
        ((tendsto_rpow_atTop hap).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 6]
      with t hlog1 hrpow
    dsimp only [Function.comp_apply] at hlog1 hrpow
    have hlog_cube : (1 : ℝ) ≤ (Real.log (t : ℝ)) ^ 3 := one_le_pow₀ hlog1
    nlinarith
  have h_sub : ∀ᶠ t : ℕ in atTop,
      paMeasure.real (E_lo t ∩ E_tri t) ≤
        paMeasure.real {ω |
          (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p)) ≤ (omega (paGraph p t ω) : ℝ) ∧
          (omega (paGraph p t ω) : ℝ) ≤
            (t : ℝ) ^ ((1 - p) / (2 - p)) * (Real.log (t : ℝ)) ^ 3} := by
    filter_upwards [eventually_ge_atTop 2, h_six_ev] with t ht h6
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [E_lo, E_tri, P_lo, P_tri, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω ⊢
    rcases hω with ⟨hlo, htri⟩
    have hexp_lo : (1 - ε) * (1 - p) / (2 - p) = alpha p * (1 - ε) := by
      rw [alpha_def]; ring
    have hexp_hi : (1 - p) / (2 - p) = alpha p := (alpha_def p).symm
    rw [hexp_lo, hexp_hi]
    refine ⟨hlo, ?_⟩
    by_contra hgt
    push Not at hgt
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hcube_eq : ((t : ℝ) ^ (alpha p) * (Real.log (t : ℝ)) ^ 3) ^ 3 =
        (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 9 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      congr 1
      · congr 1; push_cast; ring
      · ring
    have hstrict : (1 / 27 : ℝ) * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 9 <
        (numTriangles (paGraph p t ω) : ℝ) := by
      have hpow_lt : ((t : ℝ) ^ (alpha p) * (Real.log (t : ℝ)) ^ 3) ^ 3 <
          (omega (paGraph p t ω) : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hgt (by linarith) (by decide)
      have hcube_omega := one_div_27_mul_cube_le_numTriangles
        (paGraph_vertexSet_finite p (by omega : 1 ≤ t) ω) (h6.trans hgt.le) le_rfl
      linarith [show (1 / 27 : ℝ) * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 9 =
        (1 / 27 : ℝ) * ((t : ℝ) ^ (alpha p) * (Real.log (t : ℝ)) ^ 3) ^ 3 by
          rw [hcube_eq]; ring]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_tendsto_inter tendsto_const_nhds h_sub
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-! ### Intended-Domain Non-Vacuity and `p ∈ {0, 1}` Boundary Theorems -/

/-- **Intended-domain non-vacuity**: the standing parameter domain `0 < p < 1` and `0 < ε < 1` is
jointly inhabited alongside a concrete trajectory `ω₀ : PAOmega` achieving a nontrivial vertex set
`V(paGraph p 3 ω₀) = Set.Icc 1 3`. -/
theorem intended_domain_nonvacuous :
    ∃ (p ε : ℝ) (ω₀ : PAOmega),
      0 < p ∧ p < 1 ∧ 0 < ε ∧ ε < 1 ∧ V(paGraph p 3 ω₀) = Set.Icc 1 3 := by
  refine ⟨1 / 2, 1 / 2, fun _ ↦ 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [paGraph_vertexSet (1 / 2) (by omega : 1 ≤ 3)]
  have h2 : paNumVertices (1 / 2) 2 (fun _ ↦ 0) = 2 := by
    rw [paNumVertices_succ (1 / 2) (by omega : 1 ≤ 1)]
    norm_num
  have h3 : paNumVertices (1 / 2) 3 (fun _ ↦ 0) = 3 := by
    rw [paNumVertices_succ (1 / 2) (by omega : 1 ≤ 2), h2]
    norm_num
  rw [h3]

/-- **Boundary degeneracy at `p = 0`**: when only edge-steps occur (`p = 0`), with `paMeasure`
probability `1` for every `1 ≤ t` the graph remains a single-vertex bouquet with
`paNumVertices 0 t ω = 1`, `omega (paGraph 0 t ω) = 1`, `numTriangles (paGraph 0 t ω) = 0`, and
`numCherries (paGraph 0 t ω) = 0` (so `globalClustering` has zero denominator). -/
theorem boundary_p_zero_degenerate {t : ℕ} (ht : 1 ≤ t) :
    paMeasure.real {ω |
      paNumVertices 0 t ω = 1 ∧
      omega (paGraph 0 t ω) = 1 ∧
      numTriangles (paGraph 0 t ω) = 0 ∧
      numCherries (paGraph 0 t ω) = 0} = 1 := by
  have hprob1 := paMeasure_real_forall_coord_zero
    (measurableSet_Iic (a := (0 : ℝ))).compl
    (by
      convert unitUniform_gt_p le_rfl zero_le_one using 2
      · ext x; simp
      · norm_num) t
  have hsub : {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ (Set.Iic (0 : ℝ))ᶜ} ⊆
      {ω |
        paNumVertices 0 t ω = 1 ∧
        omega (paGraph 0 t ω) = 1 ∧
        numTriangles (paGraph 0 t ω) = 0 ∧
        numCherries (paGraph 0 t ω) = 0} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic] at hω
    have hn1 : paNumVertices 0 t ω = 1 := paNumVertices_p_zero_eq_one ht hω
    have hV1 : V(paGraph 0 t ω) = {1} := by
      rw [paGraph_vertexSet 0 ht ω, hn1, Set.Icc_self]
    have hno_adj : ∀ u v, ¬ (paGraph 0 t ω).Adj u v ∨ u = v := by
      intro u v
      by_cases hadj : (paGraph 0 t ω).Adj u v
      · right
        have hu : u ∈ ({1} : Set ℕ) := hV1 ▸ hadj.left_mem
        have hv : v ∈ ({1} : Set ℕ) := hV1 ▸ hadj.right_mem
        simp only [Set.mem_singleton_iff] at hu hv
        omega
      · exact Or.inl hadj
    have hbot : underlyingSimpleGraph (paGraph 0 t ω) = ⊥ := by
      ext u v
      simp only [underlyingSimpleGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
      intro huv hadj
      rcases hno_adj u v with hna | heq
      · exact hna hadj
      · exact huv heq
    have homega1 : omega (paGraph 0 t ω) = 1 := by
      rw [omega_def, hbot]
      refine le_antisymm ?_ ?_
      · obtain ⟨s, hs⟩ := (⊥ : SimpleGraph ℕ).exists_isNClique_cliqueNum
        rw [← hs.2]
        by_contra hgt
        push Not at hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
        exact hs.1 ha hb hab
      · have hclq : (⊥ : SimpleGraph ℕ).IsNClique 1 {1} :=
          (SimpleGraph.isNClique_singleton (a := (1 : ℕ))).mpr rfl
        have hbdd : BddAbove {n | ∃ s, (⊥ : SimpleGraph ℕ).IsNClique n s} := by
          refine ⟨1, fun n ⟨s, hs⟩ ↦ ?_⟩
          by_contra hgt
          push Not at hgt
          have hsc : 1 < n := by omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (hs.2 ▸ hsc)
          exact hs.1 ha hb hab
        exact le_csSup hbdd ⟨{1}, hclq⟩
    have htri0 : numTriangles (paGraph 0 t ω) = 0 :=
      paGraph_p_zero_numTriangles_eq_zero ht hn1
    have hch0 : numCherries (paGraph 0 t ω) = 0 := by
      rw [numCherries_def]
      have hzero : ∀ v : ℕ, (numNeighbors (paGraph 0 t ω) v).choose 2 = 0 := by
        intro v
        have hempty : distinctNeighbors (paGraph 0 t ω) v = ∅ := by
          ext w
          simp only [mem_distinctNeighbors_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hvw hadj
          rcases hno_adj v w with hna | heq
          · exact hna hadj
          · exact hvw heq
        simp [numNeighbors_def, hempty]
      simp [hzero]
    exact ⟨hn1, homega1, htri0, hch0⟩
  exact le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    (hprob1.symm.trans_le (measureReal_mono hsub))

/-- **Triangle-free boundary at `p = 1`**: when only vertex-steps occur (`p = 1`), with `paMeasure`
probability `1` every step attaches a fresh leaf vertex of degree `1`, so
`paNumVertices 1 t ω = t`, `numTriangles (paGraph 1 t ω) = 0`, and for `3 ≤ t` one also has
`1 ≤ numCherries (paGraph 1 t ω)` and `globalClustering (paGraph 1 t ω) = 0`. -/
theorem boundary_p_one_no_triangles {t : ℕ} (ht : 1 ≤ t) :
    paMeasure.real {ω |
      paNumVertices 1 t ω = t ∧
      numTriangles (paGraph 1 t ω) = 0 ∧
      (3 ≤ t → 1 ≤ numCherries (paGraph 1 t ω) ∧ globalClustering (paGraph 1 t ω) = 0)} = 1 := by
  have hprob1 := paMeasure_real_forall_coord_zero
    (measurableSet_Iic (a := (1 : ℝ))) (unitUniform_le_p zero_le_one le_rfl) t
  have hsub : {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ Set.Iic (1 : ℝ)} ⊆
      {ω |
        paNumVertices 1 t ω = t ∧
        numTriangles (paGraph 1 t ω) = 0 ∧
        (3 ≤ t →
          1 ≤ numCherries (paGraph 1 t ω) ∧ globalClustering (paGraph 1 t ω) = 0)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hω
    obtain ⟨hn, htree⟩ := paGraph_p_one_tree_invariants ht hω
    have htri0 : numTriangles (paGraph 1 t ω) = 0 :=
      isTreeStepEdges_numTriangles_eq_zero ht htree
    refine ⟨hn, htri0, fun ht3 ↦ ?_⟩
    refine ⟨isTreeStepEdges_one_le_numCherries ht3 htree, ?_⟩
    rw [globalClustering_def, htri0]
    simp
  exact le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    (hprob1.symm.trans_le (measureReal_mono hsub))

private lemma paMeasure_real_eq_zero_of_disjoint_prob_one (E : Set PAOmega) {F : Set PAOmega}
    (hF_meas : MeasurableSet F) (hF_one : paMeasure.real F = 1) (hdisj : Disjoint E F) :
    paMeasure.real E = 0 := by
  have hcompl : paMeasure.real Fᶜ = 0 := by
    have hsum := (measureReal_add_measureReal_compl (μ := paMeasure) hF_meas).trans probReal_univ
    linarith
  exact le_antisymm ((measureReal_mono hdisj.subset_compl_right).trans_eq hcompl)
    measureReal_nonneg

/-- Endpoint refutation of global clustering concentration (`\label{thm:clustering}`) at `p = 0`:
under the positive-denominator guard `0 < numCherries (paGraph 0 t ω)` (since `τ(G_t)` is undefined
when `𝒞(G_t) = 0`), no positive constants `C₁, C₂` satisfy the lower tail bound for any
`ε : ℝ`. -/
theorem not_thm_clustering_at_zero (ε : ℝ) :
    ¬ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      Filter.Tendsto
        (fun t : ℕ ↦ paMeasure.real {ω |
          0 < numCherries (paGraph 0 t ω) ∧
          C₁ / (t : ℝ) ^ (gamma 0 * (1 + ε)) ≤ globalClustering (paGraph 0 t ω) ∧
          globalClustering (paGraph 0 t ω) ≤ C₂ / (t : ℝ) ^ (gamma 0 * (1 - ε))})
        Filter.atTop (nhds 1) := by
  rintro ⟨C₁, C₂, _, _, hlim⟩
  obtain ⟨t, ht2, hpos⟩ :=
    ((eventually_ge_atTop 2).and (hlim.eventually (Ioi_mem_nhds zero_lt_one))).exists
  let E : Set PAOmega := {ω |
    0 < numCherries (paGraph 0 t ω) ∧
    C₁ / (t : ℝ) ^ (gamma 0 * (1 + ε)) ≤ globalClustering (paGraph 0 t ω) ∧
    globalClustering (paGraph 0 t ω) ≤ C₂ / (t : ℝ) ^ (gamma 0 * (1 - ε))}
  have hzero := paMeasure_real_eq_zero_of_disjoint_prob_one E (measurableSet_boundary_zero t)
    (boundary_p_zero_degenerate (by omega : 1 ≤ t)) (Set.disjoint_left.mpr fun ω hE hF ↦ by
      have hpos_ch := hE.1
      have hzero_ch := hF.2.2.2
      omega)
  dsimp only [E] at hzero
  linarith

/-- Endpoint refutation of global clustering concentration (`\label{thm:clustering}`) at `p = 1`:
for `t ≥ 3`, `1 ≤ numCherries (paGraph 1 t ω)` and `globalClustering (paGraph 1 t ω) = 0` almost
surely, so no positive constants `C₁, C₂` satisfy the lower tail bound for any `ε : ℝ`. -/
theorem not_thm_clustering_at_one (ε : ℝ) :
    ¬ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      Filter.Tendsto
        (fun t : ℕ ↦ paMeasure.real {ω |
          C₁ / (t : ℝ) ^ (gamma 1 * (1 + ε)) ≤ globalClustering (paGraph 1 t ω) ∧
          globalClustering (paGraph 1 t ω) ≤ C₂ / (t : ℝ) ^ (gamma 1 * (1 - ε))})
        Filter.atTop (nhds 1) := by
  rintro ⟨C₁, C₂, hC₁, _, hlim⟩
  obtain ⟨t, ht3, hpos⟩ :=
    ((eventually_ge_atTop 3).and (hlim.eventually (Ioi_mem_nhds zero_lt_one))).exists
  let E : Set PAOmega := {ω |
    C₁ / (t : ℝ) ^ (gamma 1 * (1 + ε)) ≤ globalClustering (paGraph 1 t ω) ∧
    globalClustering (paGraph 1 t ω) ≤ C₂ / (t : ℝ) ^ (gamma 1 * (1 - ε))}
  have hzero := paMeasure_real_eq_zero_of_disjoint_prob_one E (measurableSet_boundary_one t)
    (boundary_p_one_no_triangles (by omega : 1 ≤ t)) (Set.disjoint_left.mpr fun ω hE hF ↦ by
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have hlb : 0 < C₁ / (t : ℝ) ^ (gamma 1 * (1 + ε)) := by positivity
      linarith [hE.1, (hF.2.2 ht3).2])
  dsimp only [E] at hzero
  linarith

/-- Endpoint refutation of clique-number concentration (`\label{teo:clique}`) at `p = 0`:
for every `ε < 1`, `omega (paGraph 0 t ω) = 1` almost surely fails to exceed
`t ^ ((1 - ε) * (1 - 0) / (2 - 0)) → ∞`. -/
theorem not_thm_clique_at_zero {ε : ℝ} (hε1 : ε < 1) :
    ¬ Filter.Tendsto
        (fun t : ℕ ↦ paMeasure.real {ω |
          (t : ℝ) ^ ((1 - ε) * (1 - 0) / (2 - 0)) ≤ (omega (paGraph 0 t ω) : ℝ) ∧
          (omega (paGraph 0 t ω) : ℝ) ≤
            (t : ℝ) ^ ((1 - 0) / (2 - 0)) * (Real.log (t : ℝ)) ^ 3})
        Filter.atTop (nhds 1) := by
  intro hlim
  have hexp_pos : 0 < (1 - ε) * (1 - 0) / (2 - 0) := by linarith
  have hgt1 : ∀ᶠ t : ℕ in atTop, (1 : ℝ) < (t : ℝ) ^ ((1 - ε) * (1 - 0) / (2 - 0)) :=
    ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  obtain ⟨t, ⟨ht1, hpow⟩, hpos⟩ :=
    ((eventually_ge_atTop 1).and hgt1 |>.and (hlim.eventually (Ioi_mem_nhds zero_lt_one))).exists
  let E : Set PAOmega := {ω |
    (t : ℝ) ^ ((1 - ε) * (1 - 0) / (2 - 0)) ≤ (omega (paGraph 0 t ω) : ℝ) ∧
    (omega (paGraph 0 t ω) : ℝ) ≤
      (t : ℝ) ^ ((1 - 0) / (2 - 0)) * (Real.log (t : ℝ)) ^ 3}
  have hzero := paMeasure_real_eq_zero_of_disjoint_prob_one E (measurableSet_boundary_zero t)
    (boundary_p_zero_degenerate ht1) (Set.disjoint_left.mpr fun ω hE hF ↦ by
      have homega : (omega (paGraph 0 t ω) : ℝ) = 1 := by exact_mod_cast hF.2.1
      linarith [hE.1])
  dsimp only [E] at hzero
  linarith

/-- Endpoint refutation of the distinct-neighbor lower bound (`\label{lemma:neigh}`) at `p = 0`:
since `paGraph 0 t ω` has only vertex `1` almost surely, every vertex has `0` distinct
neighbors. -/
theorem not_lemma_neigh_at_zero (ε : ℝ) :
    ¬ ∃ C'₁ C'₂ δ' : ℝ, 0 < C'₁ ∧ 0 < C'₂ ∧ 0 < δ' ∧
      ∀ t : ℕ, 1 ≤ t →
        1 - C'₂ * (t : ℝ) ^ (-δ') ≤
          paMeasure.real {ω | ∃ j ∈ V(paGraph 0 t ω),
            C'₁ * (t : ℝ) ^ (cp 0 * (1 - ε)) ≤ (numNeighbors (paGraph 0 t ω) j : ℝ)} := by
  rintro ⟨C'₁, C'₂, δ', hC'₁, _, hδ', hbound⟩
  have ht_lim : Tendsto (fun t : ℕ ↦ C'₂ * (t : ℝ) ^ (-δ')) atTop (nhds 0) := by
    have hr : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (-δ')) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ').comp tendsto_natCast_atTop_atTop
    simpa using hr.const_mul C'₂
  obtain ⟨t, ht1, hsmall⟩ :=
    ((eventually_ge_atTop 1).and (ht_lim.eventually_lt_const zero_lt_one)).exists
  let E : Set PAOmega := {ω | ∃ j ∈ V(paGraph 0 t ω),
    C'₁ * (t : ℝ) ^ (cp 0 * (1 - ε)) ≤ (numNeighbors (paGraph 0 t ω) j : ℝ)}
  have hzero := paMeasure_real_eq_zero_of_disjoint_prob_one E (measurableSet_boundary_zero t)
    (boundary_p_zero_degenerate ht1) (Set.disjoint_left.mpr fun ω hE hF ↦ by
      obtain ⟨j, hjV, hj_ge⟩ := hE
      have hV1 : V(paGraph 0 t ω) = {1} := by rw [paGraph_vertexSet 0 ht1 ω, hF.1, Set.Icc_self]
      have hempty : distinctNeighbors (paGraph 0 t ω) j = ∅ := by
        ext w
        simp only [mem_distinctNeighbors_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hjw hadj
        have hj1 : j = 1 := by simpa [hV1] using hjV
        have hw1 : w = 1 := by simpa [hV1] using hadj.right_mem
        exact hjw (hj1.trans hw1.symm)
      have h0 : (numNeighbors (paGraph 0 t ω) j : ℝ) = 0 := by simp [numNeighbors_def, hempty]
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
      have hlb : 0 < C'₁ * (t : ℝ) ^ (cp 0 * (1 - ε)) := by positivity
      linarith)
  dsimp only [E] at hzero
  linarith [hbound t ht1]

/-- Endpoint refutation of cherry concentration (`\label{teo:cerejas}`) at `p = 0`: since
`numCherries (paGraph 0 t ω) = 0` almost surely, no positive constants satisfy the lower bound
for any `ε : ℝ`. -/
theorem not_thm_cherries_at_zero (ε : ℝ) :
    ¬ ∃ C₁ C₂ C₃ δ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < δ ∧
      ∀ t : ℕ, 2 ≤ t →
        1 - C₃ * (t : ℝ) ^ (-δ) ≤
          paMeasure.real {ω |
            C₁ * (t : ℝ) ^ ((2 - 0) * (1 - ε)) ≤ (numCherries (paGraph 0 t ω) : ℝ) ∧
            (numCherries (paGraph 0 t ω) : ℝ) ≤
              C₂ * (t : ℝ) ^ (2 - 0) * (Real.log (t : ℝ)) ^ 2} := by
  rintro ⟨C₁, C₂, C₃, δ, hC₁, _, _, hδ, hbound⟩
  have ht_lim : Tendsto (fun t : ℕ ↦ C₃ * (t : ℝ) ^ (-δ)) atTop (nhds 0) := by
    have hr : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (-δ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    simpa using hr.const_mul C₃
  obtain ⟨t, ht2, hsmall⟩ :=
    ((eventually_ge_atTop 2).and (ht_lim.eventually_lt_const zero_lt_one)).exists
  let E : Set PAOmega := {ω |
    C₁ * (t : ℝ) ^ ((2 - 0) * (1 - ε)) ≤ (numCherries (paGraph 0 t ω) : ℝ) ∧
    (numCherries (paGraph 0 t ω) : ℝ) ≤
      C₂ * (t : ℝ) ^ (2 - 0) * (Real.log (t : ℝ)) ^ 2}
  have hzero := paMeasure_real_eq_zero_of_disjoint_prob_one E (measurableSet_boundary_zero t)
    (boundary_p_zero_degenerate (by omega : 1 ≤ t)) (Set.disjoint_left.mpr fun ω hE hF ↦ by
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have hlb : 0 < C₁ * (t : ℝ) ^ ((2 - 0 : ℝ) * (1 - ε)) := by positivity
      have h0 : (numCherries (paGraph 0 t ω) : ℝ) = 0 := by exact_mod_cast hF.2.2.2
      linarith [hE.1])
  dsimp only [E] at hzero
  linarith [hbound t ht2]

end Papers.arxiv_1901_02486
