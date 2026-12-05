module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Interpolatory Rational
   Model Order Reduction of Parametric Problems Lacking Uniform Inf-Sup Stability",
   arXiv:1905.12954v2, https://arxiv.org/abs/1905.12954v2,
   DOI: https://doi.org/10.1137/19M1269695. Original paper copyright (c) 2019-2020 Davide Pradovera,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicCapacity.PolyaArea
public import Papers.arxiv_1905_12954.MeromorphicMap
public import Papers.arxiv_1905_12954.MinimalRationalInterpolant

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Variable-Degree Convergence of Minimal Rational Interpolants

Formalizes the variable-degree convergence theory of Davide Pradovera, *Interpolatory rational
model order reduction of parametric problems lacking uniform inf-sup stability*
(`RMOR.tex`, `arXiv:1905.12954v2`), establishing:

1. **Geometric-mean Stolz–Cesàro limit (`tendsto_prod_div_rpow_zero`)**:
   - Elementary convergence to `0` of `(∏ i : Fin (N k), M / a i) ^ (1 / (N k + m))` whenever
     `a : ℕ → ℝ` is strictly positive with `a n → +∞` and `N k → +∞`.
2. **Variable-degree pole convergence**:
   - General theorem under `HasUniformRootBoundsAt` at a non-pole center `μ₀`
     (`tendsto_minRootDist_variable_degree` and its existential root-distance form
     `exists_mem_roots_lt_variable_degree`), together with unconditional specializations
     for the shifted monomial norm `monomialInnerCore`
     (`tendsto_minRootDist_variable_degree_monomialInnerCore`) and rectifiable Jordan
     curve $L^2(\Gamma)$ norms `curveL2InnerCore`
     (`tendsto_minRootDist_variable_degree_curveL2InnerCore`) requiring no `μ₀ ∉ range`
     assumption.
3. **Variable-degree approximation error convergence in logarithmic capacity**:
   - Convergence to `0` of the logarithmic capacity of `{μ ∈ E | ε ≤ ‖u μ - r_k μ‖}` on any
     compact set `E ⊆ ℂ` (`tendsto_logCapacity_error_variable_degree`), together with
     unconditional specializations for `monomialInnerCore` and
     `curveL2InnerCore`.
4. **Measure-theoretic and curve-exclusion corollaries**:
   - Convergence in planar Lebesgue measure (`tendstoInMeasure_error_variable_degree`),
     convergence in probability with respect to `(volume E)⁻¹ • volume.restrict E`
     (`tendstoInMeasure_probability_error_variable_degree`), and exclusion of
     nondegenerate continuous curves from frequent or tail-intersection error sets
     (`not_frequently_curve_subset_error_variable_degree`,
     `not_curve_subset_biInter_error_variable_degree`).

## Main declarations

* `tendsto_prod_div_rpow_zero`
* `tendsto_minRootDist_variable_degree`,
  `exists_mem_roots_lt_variable_degree`,
  `tendsto_minRootDist_variable_degree_monomialInnerCore`,
  `tendsto_minRootDist_variable_degree_curveL2InnerCore`
* `tendsto_logCapacity_error_variable_degree`,
  `tendsto_logCapacity_error_variable_degree_monomialInnerCore`,
  `tendsto_logCapacity_error_variable_degree_curveL2InnerCore`
* `tendstoInMeasure_error_variable_degree`,
  `tendstoInMeasure_probability_error_variable_degree`,
  `not_frequently_curve_subset_error_variable_degree`,
  `not_curve_subset_biInter_error_variable_degree`

## Source correspondence

* `RMOR.tex`:
  - Section 3.2.1 (`\label{th:poles_notN}`, lines 336–404):
    `tendsto_prod_div_rpow_zero`, `tendsto_minRootDist_variable_degree`,
    `exists_mem_roots_lt_variable_degree`,
    `tendsto_minRootDist_variable_degree_monomialInnerCore`,
    `tendsto_minRootDist_variable_degree_curveL2InnerCore`.
  - Section 3.3.1 (`\label{th:error_notN}`, lines 444–529):
    `tendsto_logCapacity_error_variable_degree`,
    `tendsto_logCapacity_error_variable_degree_monomialInnerCore`,
    `tendsto_logCapacity_error_variable_degree_curveL2InnerCore`.
  - Section 3.3.1 corollaries (lines 530–536):
    `tendstoInMeasure_error_variable_degree`,
    `tendstoInMeasure_probability_error_variable_degree`,
    `not_frequently_curve_subset_error_variable_degree`,
    `not_curve_subset_biInter_error_variable_degree`.

## Formalization notes

* Discrepancy 3 (lines 532–536): the source writes `⋂ l, ⋃ k ≥ l` (limsup) for the curve-exclusion
  remark after Theorem 11 (`\label{th:error_notN}`), whereas capacity convergence to `0` excludes
  curves from frequent and tail-intersection (`⋂ k ≥ l`) error sets (refuted for limsup by
  `counterexample_limsup_contains_curve` in `VariableDegreeCounterexamples.lean`).
* Discrepancy 4 (`\label{as:with_scale}`, lines 212–218; `\label{th:poles_notN}`, line 361;
  `\label{th:error_notN}`, line 459): in `RMOR.tex`, the proofs of Theorem 9 and Theorem 11 divide
  by `|μ₀ - σᵢ|` under abstract Assumption 4 (`HasUniformRootBoundsAt`), which allows degenerate
  center weights when `μ₀ ∈ Set.range pole` and fails without `μ₀ ∉ Set.range pole` (refuted for
  both Theorem 9 and Theorem 11 by `counterexample_center_at_pole_variable_degree` in
  `CenterAtPoleCounterexample.lean`), whereas the concrete monomial (`monomialInnerCore`) and
  Jordan-curve $L^2(\Gamma)$ (`curveL2InnerCore`) specializations hold unconditionally without
  `μ₀ ∉ Set.range pole`.
-/

@[expose] public section

namespace Papers.arxiv_1905_12954

open Bornology Filter MeasureTheory Metric Polynomial Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology

/-! ### Section 1: Geometric-mean Stolz–Cesàro limit -/

section GeometricMeanLimit

private lemma tendsto_perm_atTop (σ : Equiv.Perm ℕ) : Tendsto σ atTop atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact σ.injective.tendsto_cofinite

private lemma tendsto_one_div_add_nat_zero {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (m : ℕ) :
    Tendsto (fun k ↦ (1 : ℝ) / ((N k + m : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hadd : Tendsto (fun k ↦ N k + m) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right (N k) m) hN
  exact (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hadd)).congr fun _ ↦ by
    dsimp only [Function.comp_apply]; rw [one_div]

private lemma tendsto_const_rpow_of_tendsto {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ} {y : ℝ}
    (hf : Tendsto f atTop (𝓝 y)) :
    Tendsto (fun k ↦ c ^ (f k)) atTop (𝓝 (c ^ y)) :=
  ((Real.continuousAt_const_rpow hc.ne').tendsto.comp hf).congr fun _ ↦ rfl

/-- Geometric-mean Stolz–Cesàro limit: if `a : ℕ → ℝ` is strictly positive with `a n → +∞`,
`M > 0`, `m : ℕ`, and `N : ℕ → ℕ` diverges to `+∞`, then
`(∏ i : Fin (N k), M / a i.1) ^ (1 / (N k + m)) → 0` as `k → ∞`. -/
theorem tendsto_prod_div_rpow_zero {a : ℕ → ℝ} (ha_pos : ∀ i, 0 < a i)
    (ha_top : Tendsto a atTop atTop) {M : ℝ} (hM : 0 < M) (m : ℕ) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) :
    Tendsto
      (fun k ↦ (∏ i : Fin (N k), (M / a i.1)) ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (ha_top.eventually (eventually_ge_atTop (M / δ)))
  have htail : ∀ i ≥ L, M / a i ≤ δ := fun i hi ↦
    (div_le_iff₀ (ha_pos i)).mpr <| by
      have h1 := (div_le_iff₀ hδ_pos).mp (hL i hi)
      linarith
  set P₀ : ℝ := ∏ i ∈ Finset.range L, (M / a i)
  have hP₀_pos : 0 < P₀ := Finset.prod_pos fun i _ ↦ div_pos hM (ha_pos i)
  have hinv_zero := tendsto_one_div_add_nat_zero hN m
  have hratio_one :
      Tendsto (fun k ↦ ((N k - L : ℕ) : ℝ) / ((N k + m : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k ↦ (1 : ℝ) - ((L + m : ℕ) : ℝ) * ((1 : ℝ) / ((N k + m : ℕ) : ℝ)))
        atTop (𝓝 (1 - ((L + m : ℕ) : ℝ) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_zero)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (L + 1))] with k hk
    have hden_pos : (0 : ℝ) < ((N k + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_sub (by omega : L ≤ N k), Nat.cast_add, Nat.cast_add]
    have hne : (N k : ℝ) + (m : ℝ) ≠ 0 := by push_cast at hden_pos; linarith
    field_simp [hne]; ring
  have hP₀_lim : Tendsto (fun k ↦ P₀ ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa [Real.rpow_zero] using tendsto_const_rpow_of_tendsto hP₀_pos hinv_zero
  have hδ_lim :
      Tendsto (fun k ↦ δ ^ (((N k - L : ℕ) : ℝ) / ((N k + m : ℕ) : ℝ))) atTop (𝓝 δ) := by
    simpa [Real.rpow_one] using tendsto_const_rpow_of_tendsto hδ_pos hratio_one
  have hprod_lim :
      Tendsto (fun k ↦ P₀ ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ)) *
        δ ^ (((N k - L : ℕ) : ℝ) / ((N k + m : ℕ) : ℝ))) atTop (𝓝 δ) := by
    simpa [one_mul] using hP₀_lim.mul hδ_lim
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((hN.eventually (eventually_ge_atTop (L + 1))).and
      (hprod_lim.eventually (gt_mem_nhds hδ_lt_ε)))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  obtain ⟨hNk_ge, hprod_lt⟩ := hK₀ k hk
  have hterm_nn : 0 ≤ (∏ i : Fin (N k), (M / a i.1)) ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ)) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ div_nonneg hM.le (ha_pos i.1).le) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hterm_nn]
  have hsplit : (∏ i : Fin (N k), (M / a i.1)) ≤ P₀ * δ ^ (N k - L) := by
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ M / a i) (N k)]
    conv_lhs => rw [(Nat.add_sub_of_le (by omega : L ≤ N k)).symm]
    rw [Finset.prod_range_add]
    refine mul_le_mul_of_nonneg_left ?_ hP₀_pos.le
    calc ∏ x ∈ Finset.range (N k - L), M / a (L + x)
        ≤ ∏ _x ∈ Finset.range (N k - L), δ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg hM.le (ha_pos _).le)
            (fun x _ ↦ htail (L + x) (Nat.le_add_right L x))
      _ = δ ^ (N k - L) := by rw [Finset.prod_const, Finset.card_range]
  have hle : (∏ i : Fin (N k), (M / a i.1)) ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ)) ≤
      P₀ ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ)) *
        δ ^ (((N k - L : ℕ) : ℝ) / ((N k + m : ℕ) : ℝ)) := by
    calc (∏ i : Fin (N k), (M / a i.1)) ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ))
        ≤ (P₀ * δ ^ (N k - L)) ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ)) :=
          Real.rpow_le_rpow
            (Finset.prod_nonneg fun i _ ↦ div_nonneg hM.le (ha_pos i.1).le)
            hsplit (by positivity)
      _ = P₀ ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ)) *
            (δ ^ (N k - L)) ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ)) :=
          Real.mul_rpow hP₀_pos.le (pow_nonneg hδ_pos.le _)
      _ = P₀ ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ)) *
            δ ^ (((N k - L : ℕ) : ℝ) / ((N k + m : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le, mul_one_div]
  exact hle.trans_lt hprod_lt

/-- Scaled geometric-mean Stolz–Cesàro limit: for `C > 0`, `M > 0`, `m : ℕ`, `a n → +∞` (`0 < a i`),
and `N k → +∞`, `(C * ∏ i : Fin (N k), M / a i.1) ^ (1 / (N k + m)) → 0` as `k → ∞`. -/
private lemma tendsto_const_mul_prod_div_rpow_zero {a : ℕ → ℝ} (ha_pos : ∀ i, 0 < a i)
    (ha_top : Tendsto a atTop atTop) {C M : ℝ} (hC : 0 < C) (hM : 0 < M) (m : ℕ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto
      (fun k ↦ (C * ∏ i : Fin (N k), (M / a i.1)) ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  have hC_lim : Tendsto (fun k ↦ C ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa [Real.rpow_zero] using
      tendsto_const_rpow_of_tendsto hC (tendsto_one_div_add_nat_zero hN m)
  have hmul : Tendsto (fun k ↦ C ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ)) *
      (∏ i : Fin (N k), (M / a i.1)) ^ ((1 : ℝ) / ((N k + m : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [one_mul, mul_zero] using
      hC_lim.mul (tendsto_prod_div_rpow_zero ha_pos ha_top hM m hN)
  exact hmul.congr fun k ↦
    (Real.mul_rpow hC.le (Finset.prod_nonneg fun i _ ↦ div_nonneg hM.le (ha_pos i.1).le)).symm

end GeometricMeanLimit

/-! ### Section 2: Shared variable-degree target-functional upper bound -/

section SharedBounds

private lemma tendsto_norm_pole_sub_atTop {pole : ℕ → ℂ}
    (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop) (μ₀ : ℂ) :
    Tendsto (fun n ↦ ‖pole n - μ₀‖) atTop atTop := by
  have hsub : Tendsto (fun n : ℕ ↦ ‖pole n‖ - ‖μ₀‖) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-‖μ₀‖) hpole
  exact tendsto_atTop_mono (fun n ↦ norm_sub_norm_le (pole n) μ₀) hsub

private lemma prod_X_sub_C_mem_degreeLE' {N : ℕ} (z : Fin N → ℂ) :
    (∏ i : Fin N, (X - C (z i))) ∈ Polynomial.degreeLE ℂ N := by
  rw [Polynomial.mem_degreeLE]
  refine (Polynomial.degree_prod_le Finset.univ fun i ↦ X - C (z i)).trans_eq ?_
  calc ∑ i : Fin N, (X - C (z i)).degree
      = ∑ _i : Fin N, (1 : WithBot ℕ) :=
        Finset.sum_congr rfl fun i _ ↦ Polynomial.degree_X_sub_C (z i)
    _ = (N : WithBot ℕ) := by simp

private lemma norm_multiset_prod_eq (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun z ↦ ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

/-- Core target-functional estimate testing `Λ₀ = {pole (σ 0), ..., pole (σ (N - 1))}` where `σ`
orders poles by nondecreasing distance to `μ₀`. -/
private lemma pow_mul_targetFunctional_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∉ Set.range pole)
    {σ : Equiv.Perm ℕ} (hσ_mono : Monotone fun n ↦ ‖pole (σ n) - μ₀‖)
    {c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)}
    {R c₀ C₀ : ℝ} (hU : HasUniformRootBoundsAt c μ₀ R c₀ C₀)
    {Ξ : Finset ℂ} (hΞ_avoid : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole)
    {R_K : ℝ} (hRK_nn : 0 ≤ R_K) (hΞ_ball : ∀ μ' ∈ Ξ, ‖μ' - μ₀‖ ≤ R_K)
    {N : ℕ} (hNS : N < Ξ.card) {Q₀ : ℂ[X]}
    (hQ₀ : IsMinimalDenom Ξ (meromorphicPoleMap pole v) (c N) Q₀)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hsep1 : 2 * R_K < ‖pole (σ N) - μ₀‖)
    (hsep2 : B + R_K ≤ ‖pole (σ N) - μ₀‖ - R_K) :
    (B + R_K) ^ Ξ.card * targetFunctional Ξ (meromorphicPoleMap pole v) Q₀ ≤
      (Real.sqrt (∑' n : ℕ, ‖v n‖ ^ 2) / c₀) * (4 : ℝ) ^ N *
        ∏ i : Fin N, ((B + R_K) / ‖μ₀ - pole (σ i.1)‖) := by
  let p : ℕ → ℂ := pole ∘ σ
  let w : ℕ → V := v ∘ σ
  have hp_top : Tendsto (fun n ↦ ‖p n‖) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]; exact hpole.comp (tendsto_perm_atTop σ)
  have hw_orth : Pairwise fun i j ↦ ⟪w i, w j⟫_ℂ = 0 :=
    fun _ _ hij ↦ horth (σ.injective.ne hij)
  have hw_sum : Summable fun n ↦ ‖w n‖ ^ 2 := (Equiv.summable_iff σ).mpr hv
  have htsum_eq : ∑' n : ℕ, ‖w n‖ ^ 2 = ∑' n : ℕ, ‖v n‖ ^ 2 := σ.tsum_eq fun n ↦ ‖v n‖ ^ 2
  have hmap_eq : meromorphicPoleMap pole v = meromorphicPoleMap p w :=
    funext fun μ ↦ (meromorphicPoleMap_comp_equiv σ pole v μ).symm
  have hΞ_avoid' : ∀ μ' ∈ Ξ, μ' ∉ Set.range p := fun μ' hμ' ⟨n, hn⟩ ↦
    hΞ_avoid μ' hμ' ⟨σ n, hn⟩
  let Qtest : ℂ[X] := ∏ i : Fin N, (X - C (p i.1))
  have hQtest_mem : Qtest ∈ Polynomial.degreeLE ℂ N := prod_X_sub_C_mem_degreeLE' (fun i ↦ p i.1)
  have hprod_dist_pos : 0 < ∏ i : Fin N, ‖μ₀ - p i.1‖ :=
    Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr <| sub_ne_zero.mpr fun heq ↦
      hμ₀ ⟨σ i.1, heq.symm⟩
  have hQtest_norm_ge : c₀ * (∏ i : Fin N, ‖μ₀ - p i.1‖) ≤
      degreeLENorm (c N) Qtest :=
    hU.mul_prod_le le_rfl (fun i ↦ p i.1)
  have hopt : targetFunctional Ξ (meromorphicPoleMap p w) Q₀ *
      degreeLENorm (c N) Qtest ≤
      targetFunctional Ξ (meromorphicPoleMap p w) Qtest := by
    rw [← hmap_eq]; exact hQ₀.targetFunctional_mul_degreeLENorm_le hQtest_mem
  have hBRK_nn : 0 ≤ B + R_K := add_nonneg hB_nn hRK_nn
  have hratio_le : ∀ l : ℕ,
      (B + R_K) ^ Ξ.card * (‖Qtest.eval (p l)‖ / ‖(Lagrange.nodal Ξ id).eval (p l)‖) ≤
        (4 : ℝ) ^ N * ∏ i : Fin N, (B + R_K) := by
    intro l
    by_cases hl : l < N
    · have hzero : Qtest.eval (p l) = 0 := by
        dsimp only [Qtest]; rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨l, hl⟩ : Fin N)) (by simp)
      rw [hzero, norm_zero, zero_div, mul_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ hBRK_nn)
    · push Not at hl
      have hpl_ge : ‖pole (σ N) - μ₀‖ ≤ ‖p l - μ₀‖ := hσ_mono hl
      have hpl_sub_pos : 0 < ‖p l - μ₀‖ - R_K := by linarith
      have hpl_sub_ge : B + R_K ≤ ‖p l - μ₀‖ - R_K := hsep2.trans (by linarith)
      have hnod_ge : (‖p l - μ₀‖ - R_K) ^ Ξ.card ≤ ‖(Lagrange.nodal Ξ id).eval (p l)‖ := by
        rw [Lagrange.eval_nodal, norm_prod, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ hpl_sub_pos.le) fun μ' hμ' ↦ ?_
        dsimp only [id_eq]
        have htri : ‖p l - μ₀‖ ≤ ‖p l - μ'‖ + ‖μ' - μ₀‖ := by
          calc ‖p l - μ₀‖ = ‖(p l - μ') + (μ' - μ₀)‖ := by ring_nf
            _ ≤ ‖p l - μ'‖ + ‖μ' - μ₀‖ := norm_add_le _ _
        linarith [hΞ_ball μ' hμ']
      have hnod_pos : 0 < ‖(Lagrange.nodal Ξ id).eval (p l)‖ :=
        lt_of_lt_of_le (pow_pos hpl_sub_pos Ξ.card) hnod_ge
      have hQtest_le : ‖Qtest.eval (p l)‖ ≤ (2 * ‖p l - μ₀‖) ^ N := by
        dsimp only [Qtest]; rw [Polynomial.eval_prod, norm_prod]
        calc ∏ i : Fin N, ‖(X - C (p i.1)).eval (p l)‖
            = ∏ i : Fin N, ‖p l - p i.1‖ := by simp
          _ ≤ ∏ _i : Fin N, (2 * ‖p l - μ₀‖) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
              have hi_le : ‖p i.1 - μ₀‖ ≤ ‖p l - μ₀‖ := hσ_mono (i.2.le.trans hl)
              have htri : ‖p l - p i.1‖ ≤ ‖p l - μ₀‖ + ‖p i.1 - μ₀‖ := by
                calc ‖p l - p i.1‖ = ‖(p l - μ₀) - (p i.1 - μ₀)‖ := by ring_nf
                  _ ≤ ‖p l - μ₀‖ + ‖p i.1 - μ₀‖ := norm_sub_le _ _
              linarith
          _ = (2 * ‖p l - μ₀‖) ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpow_tail : (B + R_K) ^ (Ξ.card - N) ≤ (‖p l - μ₀‖ - R_K) ^ (Ξ.card - N) :=
        pow_le_pow_left₀ hBRK_nn hpl_sub_ge (Ξ.card - N)
      have hpow_head : (2 * ‖p l - μ₀‖) ^ N ≤ (4 * (‖p l - μ₀‖ - R_K)) ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith) N
      rw [mul_div_assoc', div_le_iff₀ hnod_pos,
        show (∏ _i : Fin N, (B + R_K)) = (B + R_K) ^ N by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      have hS_split : Ξ.card = N + (Ξ.card - N) := (Nat.add_sub_of_le hNS.le).symm
      calc (B + R_K) ^ Ξ.card * ‖Qtest.eval (p l)‖
          ≤ (B + R_K) ^ Ξ.card * (2 * ‖p l - μ₀‖) ^ N :=
            mul_le_mul_of_nonneg_left hQtest_le (pow_nonneg hBRK_nn _)
        _ = (B + R_K) ^ N * ((B + R_K) ^ (Ξ.card - N) * (2 * ‖p l - μ₀‖) ^ N) := by
            conv_lhs => rw [hS_split, pow_add]
            ring
        _ ≤ (B + R_K) ^ N *
              ((‖p l - μ₀‖ - R_K) ^ (Ξ.card - N) * (4 * (‖p l - μ₀‖ - R_K)) ^ N) := by gcongr
        _ = (4 : ℝ) ^ N * (B + R_K) ^ N * (‖p l - μ₀‖ - R_K) ^ Ξ.card := by
            rw [mul_pow]
            conv_rhs => rw [hS_split, pow_add]
            ring
        _ ≤ (4 : ℝ) ^ N * (B + R_K) ^ N * ‖(Lagrange.nodal Ξ id).eval (p l)‖ :=
            mul_le_mul_of_nonneg_left hnod_ge (mul_nonneg (by positivity) (pow_nonneg hBRK_nn _))
  have hQtest_sq : ((B + R_K) ^ Ξ.card * targetFunctional Ξ (meromorphicPoleMap p w) Qtest) ^ 2 ≤
      (((4 : ℝ) ^ N * ∏ i : Fin N, (B + R_K)) * Real.sqrt (∑' n : ℕ, ‖w n‖ ^ 2)) ^ 2 := by
    rw [mul_pow, targetFunctional_eq_norm_moduleDividedDiff,
      norm_moduleDividedDiff_meromorphicPoleMap_sq hp_top hw_orth hw_sum hΞ_avoid' hQtest_mem hNS,
      ← tsum_mul_left, mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _), ← tsum_mul_left]
    refine ((summable_norm_dividedDiffTerm_sq_of_orthogonal hp_top hw_sum hQtest_mem hNS).mul_left
      (((B + R_K) ^ Ξ.card) ^ 2)).tsum_le_tsum (fun l ↦ ?_)
      (hw_sum.mul_left (((4 : ℝ) ^ N * ∏ i : Fin N, (B + R_K)) ^ 2))
    have h1 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hBRK_nn _)
      (div_nonneg (norm_nonneg _) (norm_nonneg _))) (hratio_le l) 2
    calc ((B + R_K) ^ Ξ.card) ^ 2 *
          ((‖w l‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (p l)‖ ^ 2) * ‖Qtest.eval (p l)‖ ^ 2)
        = (((B + R_K) ^ Ξ.card) *
            (‖Qtest.eval (p l)‖ / ‖(Lagrange.nodal Ξ id).eval (p l)‖)) ^ 2 * ‖w l‖ ^ 2 := by
          rw [mul_pow, div_pow]; ring
      _ ≤ ((4 : ℝ) ^ N * ∏ i : Fin N, (B + R_K)) ^ 2 * ‖w l‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hQtest_le_bound : (B + R_K) ^ Ξ.card * targetFunctional Ξ (meromorphicPoleMap p w) Qtest ≤
      ((4 : ℝ) ^ N * ∏ i : Fin N, (B + R_K)) * Real.sqrt (∑' n : ℕ, ‖w n‖ ^ 2) :=
    (sq_le_sq₀ (mul_nonneg (pow_nonneg hBRK_nn _) (targetFunctional_nonneg _ _ _))
      (mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ hBRK_nn))
        (Real.sqrt_nonneg _))).mp hQtest_sq
  rw [hmap_eq, show (∏ i : Fin N, ((B + R_K) / ‖μ₀ - pole (σ i.1)‖)) =
      (∏ i : Fin N, (B + R_K)) / ∏ i : Fin N, ‖μ₀ - p i.1‖ from
      Finset.prod_div_distrib (fun _ : Fin N ↦ B + R_K) (fun i : Fin N ↦ ‖μ₀ - p i.1‖)]
  have hstep1 : (B + R_K) ^ Ξ.card * targetFunctional Ξ (meromorphicPoleMap p w) Q₀ *
      (c₀ * ∏ i : Fin N, ‖μ₀ - p i.1‖) ≤
      ((4 : ℝ) ^ N * ∏ i : Fin N, (B + R_K)) * Real.sqrt (∑' n : ℕ, ‖v n‖ ^ 2) := by
    calc (B + R_K) ^ Ξ.card * targetFunctional Ξ (meromorphicPoleMap p w) Q₀ *
            (c₀ * ∏ i : Fin N, ‖μ₀ - p i.1‖)
        ≤ (B + R_K) ^ Ξ.card * targetFunctional Ξ (meromorphicPoleMap p w) Q₀ *
            degreeLENorm (c N) Qtest :=
          mul_le_mul_of_nonneg_left hQtest_norm_ge
            (mul_nonneg (pow_nonneg hBRK_nn _) (targetFunctional_nonneg _ _ _))
      _ = (B + R_K) ^ Ξ.card * (targetFunctional Ξ (meromorphicPoleMap p w) Q₀ *
            degreeLENorm (c N) Qtest) := by ring
      _ ≤ (B + R_K) ^ Ξ.card * targetFunctional Ξ (meromorphicPoleMap p w) Qtest :=
          mul_le_mul_of_nonneg_left hopt (pow_nonneg hBRK_nn _)
      _ ≤ ((4 : ℝ) ^ N * ∏ i : Fin N, (B + R_K)) * Real.sqrt (∑' n : ℕ, ‖v n‖ ^ 2) := by
          rwa [← htsum_eq]
  refine ((le_div_iff₀ (mul_pos hU.lower_pos hprod_dist_pos)).mpr hstep1).trans_eq ?_
  have hc0_ne : c₀ ≠ 0 := hU.lower_pos.ne'
  have hpd_ne : (∏ i : Fin N, ‖μ₀ - p i.1‖) ≠ 0 := hprod_dist_pos.ne'
  field_simp [hc0_ne, hpd_ne]

/-- For any `Ξ ⊆ closedBall μ₀ R_K`, `‖ω_Ξ(μ)‖ ≤ (‖μ - μ₀‖ + R_K) ^ Ξ.card`. -/
private lemma norm_eval_nodal_le_pow {Ξ : Finset ℂ} {μ₀ : ℂ} {R_K : ℝ}
    (hΞ_ball : ∀ μ' ∈ Ξ, ‖μ' - μ₀‖ ≤ R_K) (μ : ℂ) :
    ‖(Lagrange.nodal Ξ id).eval μ‖ ≤ (‖μ - μ₀‖ + R_K) ^ Ξ.card := by
  rw [Lagrange.eval_nodal, norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun μ' hμ' ↦ ?_
  dsimp only [id_eq]
  have htri : ‖μ - μ'‖ ≤ ‖μ - μ₀‖ + ‖μ' - μ₀‖ := by
    calc ‖μ - μ'‖ = ‖(μ - μ₀) - (μ' - μ₀)‖ := by ring_nf
      _ ≤ ‖μ - μ₀‖ + ‖μ' - μ₀‖ := norm_sub_le _ _
  linarith [hΞ_ball μ' hμ']

end SharedBounds

/-! ### Section 3: Variable-degree pole convergence (Theorem 9) -/

section VariableDegreePoles

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Pointwise bound `‖v j‖ * ‖Q.eval (pole j)‖ ≤ ‖ω_Ξ(pole j)‖ * targetFunctional Ξ u Q` from a
single term of the orthogonal Parseval series for `targetFunctional`. -/
private lemma norm_mul_eval_le_nodal_mul_targetFunctional
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2)
    {Ξ : Finset ℂ} (hΞ_avoid : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole)
    {N : ℕ} (hNS : N < Ξ.card) {Q : ℂ[X]} (hQ : Q ∈ Polynomial.degreeLE ℂ N) (j : ℕ) :
    ‖v j‖ * ‖Q.eval (pole j)‖ ≤
      ‖(Lagrange.nodal Ξ id).eval (pole j)‖ *
        targetFunctional Ξ (meromorphicPoleMap pole v) Q := by
  have hhpole_cof : Tendsto (fun n ↦ ‖pole n‖) cofinite atTop := by rwa [Nat.cofinite_eq_atTop]
  have hterm_le :
      (‖v j‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole j)‖ ^ 2) * ‖Q.eval (pole j)‖ ^ 2 ≤
        targetFunctional Ξ (meromorphicPoleMap pole v) Q ^ 2 := by
    rw [targetFunctional_eq_norm_moduleDividedDiff,
      norm_moduleDividedDiff_meromorphicPoleMap_sq hhpole_cof horth hv hΞ_avoid hQ hNS]
    exact Summable.le_tsum
      (summable_norm_dividedDiffTerm_sq_of_orthogonal hhpole_cof hv hQ hNS) j
      fun _ _ ↦ by positivity
  have hnod_pos : 0 < ‖(Lagrange.nodal Ξ id).eval (pole j)‖ := by
    rw [Lagrange.eval_nodal, norm_prod]
    exact Finset.prod_pos fun μ' hμ' ↦ norm_pos_iff.mpr <| sub_ne_zero.mpr fun heq ↦
      hΞ_avoid μ' hμ' ⟨j, by simpa only [id_eq] using heq⟩
  refine (sq_le_sq₀ (by positivity)
    (mul_nonneg (norm_nonneg _) (targetFunctional_nonneg _ _ _))).mp ?_
  have h1 := mul_le_mul_of_nonneg_left hterm_le (pow_nonneg hnod_pos.le 2)
  have hne : ‖(Lagrange.nodal Ξ id).eval (pole j)‖ ^ 2 ≠ 0 := by positivity
  calc (‖v j‖ * ‖Q.eval (pole j)‖) ^ 2
      = ‖(Lagrange.nodal Ξ id).eval (pole j)‖ ^ 2 *
          ((‖v j‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole j)‖ ^ 2) * ‖Q.eval (pole j)‖ ^ 2) := by
        rw [mul_pow]; field_simp [hne]
    _ ≤ (‖(Lagrange.nodal Ξ id).eval (pole j)‖ *
          targetFunctional Ξ (meromorphicPoleMap pole v) Q) ^ 2 := by
        simpa only [mul_pow] using h1

/-- **Variable-degree pole convergence under degree-uniform root-product bounds**:
given a simple-pole meromorphic map `meromorphicPoleMap pole v` with pairwise orthogonal
square-summable residues, poles diverging to infinity, bounded sample sets `Ξ k ⊆ K` of size
`S k` avoiding `Set.range pole`, diverging denominator degrees `N k < S k`, a family of Hilbertian
norms `c` satisfying `HasUniformRootBoundsAt c μ₀ R c₀ C₀` at some `μ₀ ∉ Set.range pole`,
and minimal denominators `Q₀ k` satisfying `IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v)
(c (N k)) (Q₀ k)`, every active pole `pole j` (`v j ≠ 0`) is approached by roots of `Q₀ k`:
`minRootDist (Q₀ k) (pole j) → 0` as `k → ∞`. -/
theorem tendsto_minRootDist_variable_degree
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2)
    {K : Set ℂ} (hK : IsBounded K)
    {Ξ : ℕ → Finset ℂ} {S N : ℕ → ℕ}
    (hΞ_card : ∀ k, (Ξ k).card = S k) (hΞ_sub : ∀ k, (Ξ k : Set ℂ) ⊆ K)
    (hΞ_avoid : ∀ k, ∀ μ' ∈ Ξ k, μ' ∉ Set.range pole)
    (hN_tend : Tendsto N atTop atTop) (hNS : ∀ k, N k < S k)
    {c : (n : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ n)}
    {μ₀ : ℂ} {R c₀ C₀ : ℝ} (hU : HasUniformRootBoundsAt c μ₀ R c₀ C₀)
    (hμ₀ : μ₀ ∉ Set.range pole)
    {Q₀ : ℕ → ℂ[X]}
    (hQ : ∀ k, IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v) (c (N k)) (Q₀ k))
    {j : ℕ} (hvj : v j ≠ 0) :
    Tendsto (fun k ↦ minRootDist (Q₀ k) (pole j)) atTop (𝓝 0) := by
  rw [tendsto_minRootDist_zero_iff]
  obtain ⟨σ, hσ_mono⟩ := exists_perm_monotone_dist_pole hpole μ₀
  obtain ⟨R₀, hR₀⟩ := hK.subset_closedBall μ₀
  set R_K : ℝ := max R₀ 0
  have hRK_nn : 0 ≤ R_K := le_max_right R₀ 0
  have hΞ_ball : ∀ k, ∀ μ' ∈ Ξ k, ‖μ' - μ₀‖ ≤ R_K := fun k μ' hμ' ↦
    (mem_closedBall_iff_norm.mp (hR₀ (hΞ_sub k hμ'))).trans (le_max_left R₀ 0)
  set B : ℝ := ‖pole j - μ₀‖
  have hB_nn : 0 ≤ B := norm_nonneg _
  have hR_pos : 0 < R := hU.radius_pos
  have hvj_pos : 0 < ‖v j‖ := norm_pos_iff.mpr hvj
  have hsum_pos : 0 < ∑' n : ℕ, ‖v n‖ ^ 2 :=
    lt_of_lt_of_le (pow_pos hvj_pos 2) (Summable.le_tsum hv j fun _ _ ↦ sq_nonneg _)
  set M_const : ℝ := C₀ * Real.sqrt (∑' n : ℕ, ‖v n‖ ^ 2) / (c₀ * ‖v j‖)
  have hM_pos : 0 < M_const :=
    div_pos (mul_pos hU.upper_pos (Real.sqrt_pos.mpr hsum_pos)) (mul_pos hU.lower_pos hvj_pos)
  let a : ℕ → ℝ := fun i ↦ ‖μ₀ - pole (σ i)‖
  have ha_pos : ∀ i, 0 < a i := fun i ↦
    norm_pos_iff.mpr <| sub_ne_zero.mpr fun heq ↦ hμ₀ ⟨σ i, heq.symm⟩
  have ha_top : Tendsto a atTop atTop :=
    ((tendsto_norm_pole_sub_atTop hpole μ₀).comp (tendsto_perm_atTop σ)).congr fun i ↦ by
      dsimp only [a, Function.comp_apply]; rw [norm_sub_rev]
  let rhs : ℕ → ℝ := fun k ↦
    (M_const * ∏ i : Fin (N k), ((4 * (B + R_K + 1)) / a i.1)) ^ ((1 : ℝ) / (N k : ℝ))
  have hrhs_zero : Tendsto rhs atTop (𝓝 0) := by
    simpa only [rhs, Nat.add_zero] using tendsto_const_mul_prod_div_rpow_zero ha_pos ha_top
      hM_pos (by positivity : 0 < 4 * (B + R_K + 1)) 0 hN_tend
  have hdist_top : Tendsto (fun k ↦ ‖pole (σ (N k)) - μ₀‖) atTop atTop :=
    ((tendsto_norm_pole_sub_atTop hpole μ₀).comp (tendsto_perm_atTop σ)).comp hN_tend
  have hev_eval : ∀ᶠ k in atTop, 1 ≤ N k ∧
      C₀ * ‖(Q₀ k).eval (pole j)‖ ≤
        M_const * ∏ i : Fin (N k), ((4 * (B + R_K + 1)) / a i.1) := by
    filter_upwards [hN_tend.eventually (eventually_ge_atTop 1),
      hdist_top.eventually (eventually_gt_atTop (max (2 * R_K) (B + 2 * R_K + 1)))]
      with k hNk_pos hdist_gt
    refine ⟨hNk_pos, ?_⟩
    have hsep1 : 2 * R_K < ‖pole (σ (N k)) - μ₀‖ := lt_of_le_of_lt (le_max_left _ _) hdist_gt
    have hsep2 : (B + 1) + R_K ≤ ‖pole (σ (N k)) - μ₀‖ - R_K := by
      have := lt_of_le_of_lt (le_max_right _ _) hdist_gt; linarith
    have hNS_k : N k < (Ξ k).card := by rw [hΞ_card k]; exact hNS k
    have htf := pow_mul_targetFunctional_le hpole horth hv hμ₀ hσ_mono hU (hΞ_avoid k) hRK_nn
      (hΞ_ball k) hNS_k (hQ k) (by positivity : 0 ≤ B + 1) hsep1 hsep2
    have hnod_le : ‖(Lagrange.nodal (Ξ k) id).eval (pole j)‖ ≤ (B + 1 + R_K) ^ (Ξ k).card :=
      (norm_eval_nodal_le_pow (hΞ_ball k) (pole j)).trans
        (pow_le_pow_left₀ (by positivity) (by dsimp only [B]; linarith) _)
    have hcomb : ‖v j‖ * ‖(Q₀ k).eval (pole j)‖ ≤
        (Real.sqrt (∑' n : ℕ, ‖v n‖ ^ 2) / c₀) * (4 : ℝ) ^ (N k) *
          ∏ i : Fin (N k), ((B + 1 + R_K) / a i.1) :=
      ((norm_mul_eval_le_nodal_mul_targetFunctional hpole horth hv (hΞ_avoid k) hNS_k
        (hQ k).mem_degreeLE j).trans
        (mul_le_mul_of_nonneg_right hnod_le (targetFunctional_nonneg _ _ _))).trans htf
    have hprod_4 : (4 : ℝ) ^ (N k) * ∏ i : Fin (N k), ((B + 1 + R_K) / a i.1) =
        ∏ i : Fin (N k), ((4 * (B + R_K + 1)) / a i.1) := by
      rw [show (4 : ℝ) ^ (N k) = ∏ _i : Fin (N k), (4 : ℝ) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [mul_assoc, hprod_4] at hcomb
    calc C₀ * ‖(Q₀ k).eval (pole j)‖
        = (C₀ / ‖v j‖) * (‖v j‖ * ‖(Q₀ k).eval (pole j)‖) := by field_simp [hvj_pos.ne']
      _ ≤ (C₀ / ‖v j‖) * ((Real.sqrt (∑' n : ℕ, ‖v n‖ ^ 2) / c₀) *
            ∏ i : Fin (N k), ((4 * (B + R_K + 1)) / a i.1)) :=
          mul_le_mul_of_nonneg_left hcomb (div_nonneg hU.upper_pos.le hvj_pos.le)
      _ = M_const * ∏ i : Fin (N k), ((4 * (B + R_K + 1)) / a i.1) := by
          dsimp only [M_const]; field_simp [hU.lower_pos.ne', hvj_pos.ne']
  intro ε hε
  set t : ℝ := min (1 / 2) (ε / (2 * (R + B + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  filter_upwards [hev_eval, hrhs_zero.eventually (gt_mem_nhds ht_pos)]
    with k ⟨hNk_pos, hbound⟩ hrhs_lt
  have hrpow_le : (C₀ * ‖(Q₀ k).eval (pole j)‖) ^ ((1 : ℝ) / (N k : ℝ)) ≤ rhs k :=
    Real.rpow_le_rpow (mul_nonneg hU.upper_pos.le (norm_nonneg _)) hbound (by positivity)
  have hsmall : C₀ * ‖(Q₀ k).eval (pole j)‖ < 1 := by
    have hlt1 : (C₀ * ‖(Q₀ k).eval (pole j)‖) ^ ((1 : ℝ) / (N k : ℝ)) < 1 :=
      hrpow_le.trans_lt (hrhs_lt.trans ht_lt_one)
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (mul_nonneg hU.upper_pos.le (norm_nonneg _)) _)
      hlt1 (show (0 : ℝ) < (N k : ℝ) by positivity)
    rwa [Real.one_rpow, ← Real.rpow_mul (mul_nonneg hU.upper_pos.le (norm_nonneg _)),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hpow
  obtain ⟨ξ, hξ, hratio⟩ := hU.exists_mem_roots_div_le_rpow hNk_pos (hQ k).mem_degreeLE
    (hQ k).degreeLENorm_eq_one hsmall
  have hratio_lt : ‖pole j - ξ‖ / (R + B + ‖pole j - ξ‖) < t :=
    (hratio.trans hrpow_le).trans_lt hrhs_lt
  have hden_pos : 0 < R + B + ‖pole j - ξ‖ := by positivity
  have hdist_le : ‖pole j - ξ‖ ≤ R + B := by
    have := (div_le_iff₀ hden_pos).mp ((hratio_lt.le).trans (min_le_left _ _))
    linarith
  have h1 := (div_lt_iff₀ hden_pos).mp (hratio_lt.trans_le (min_le_right _ _))
  have hdist_lt : ‖pole j - ξ‖ < ε := by
    calc ‖pole j - ξ‖ < (ε / (2 * (R + B + 1))) * (R + B + ‖pole j - ξ‖) := h1
      _ ≤ (ε / (2 * (R + B + 1))) * (2 * (R + B + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  exact ⟨ξ, hξ, by rwa [norm_sub_rev]⟩

/-- Existential root-distance form of variable-degree pole convergence: under the hypotheses of
`tendsto_minRootDist_variable_degree`, for every active pole `pole j` (`v j ≠ 0`) and
every `ε > 0`, eventually `Q₀ k` has a root within distance `ε` of `pole j`. -/
theorem exists_mem_roots_lt_variable_degree
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2) {K : Set ℂ} (hK : IsBounded K)
    {Ξ : ℕ → Finset ℂ} {S N : ℕ → ℕ}
    (hΞ_card : ∀ k, (Ξ k).card = S k) (hΞ_sub : ∀ k, (Ξ k : Set ℂ) ⊆ K)
    (hΞ_avoid : ∀ k, ∀ μ' ∈ Ξ k, μ' ∉ Set.range pole)
    (hN_tend : Tendsto N atTop atTop) (hNS : ∀ k, N k < S k)
    {c : (n : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ n)}
    {μ₀ : ℂ} {R c₀ C₀ : ℝ} (hU : HasUniformRootBoundsAt c μ₀ R c₀ C₀)
    (hμ₀ : μ₀ ∉ Set.range pole) {Q₀ : ℕ → ℂ[X]}
    (hQ : ∀ k, IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v) (c (N k)) (Q₀ k))
    {j : ℕ} (hvj : v j ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ ξ ∈ (Q₀ k).roots, ‖ξ - pole j‖ < ε :=
  (tendsto_minRootDist_zero_iff.mp
    (tendsto_minRootDist_variable_degree hpole horth hv hK hΞ_card hΞ_sub hΞ_avoid
      hN_tend hNS hU hμ₀ hQ hvj)) ε hε

/-- **Unconditional variable-degree pole convergence for the shifted monomial norm**: for ANY
center `μ₀ : ℂ` (even if `μ₀ ∈ Set.range pole`), minimal denominators normalized under
`monomialInnerCore μ₀` converge in nearest-root distance to every active pole `pole j`
(`v j ≠ 0`). -/
theorem tendsto_minRootDist_variable_degree_monomialInnerCore
    (μ₀ : ℂ) {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2) {K : Set ℂ} (hK : IsBounded K)
    {Ξ : ℕ → Finset ℂ} {S N : ℕ → ℕ}
    (hΞ_card : ∀ k, (Ξ k).card = S k) (hΞ_sub : ∀ k, (Ξ k : Set ℂ) ⊆ K)
    (hΞ_avoid : ∀ k, ∀ μ' ∈ Ξ k, μ' ∉ Set.range pole)
    (hN_tend : Tendsto N atTop atTop) (hNS : ∀ k, N k < S k) {Q₀ : ℕ → ℂ[X]}
    (hQ : ∀ k, IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v)
      (monomialInnerCore μ₀ (N k)) (Q₀ k))
    {j : ℕ} (hvj : v j ≠ 0) :
    Tendsto (fun k ↦ minRootDist (Q₀ k) (pole j)) atTop (𝓝 0) := by
  obtain ⟨μ₁, hμ₁, R, c₀, C₀, hU⟩ :=
    exists_notMem_hasUniformRootBoundsAt_monomialInnerCore μ₀
      (Set.countable_range pole)
  exact tendsto_minRootDist_variable_degree hpole horth hv hK hΞ_card hΞ_sub hΞ_avoid
    hN_tend hNS hU hμ₁ hQ hvj

/-- **Unconditional variable-degree pole convergence for rectifiable Jordan-curve $L^2(\Gamma)$
norms**: for any rectifiable Jordan curve `Γ ⊆ ℂ`, minimal denominators normalized under
`curveL2InnerCore hΓ hlen` converge in nearest-root distance to every active pole
`pole j` (`v j ≠ 0`). -/
theorem tendsto_minRootDist_variable_degree_curveL2InnerCore
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hlen : MeasureTheory.Measure.hausdorffMeasure 1 Γ ≠ ⊤)
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2) {K : Set ℂ} (hK : IsBounded K)
    {Ξ : ℕ → Finset ℂ} {S N : ℕ → ℕ}
    (hΞ_card : ∀ k, (Ξ k).card = S k) (hΞ_sub : ∀ k, (Ξ k : Set ℂ) ⊆ K)
    (hΞ_avoid : ∀ k, ∀ μ' ∈ Ξ k, μ' ∉ Set.range pole)
    (hN_tend : Tendsto N atTop atTop) (hNS : ∀ k, N k < S k) {Q₀ : ℕ → ℂ[X]}
    (hQ : ∀ k, IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v)
      (curveL2InnerCore hΓ hlen (N k)) (Q₀ k))
    {j : ℕ} (hvj : v j ≠ 0) :
    Tendsto (fun k ↦ minRootDist (Q₀ k) (pole j)) atTop (𝓝 0) := by
  obtain ⟨μ₁, hμ₁, R, c₀, C₀, hU⟩ :=
    exists_notMem_hasUniformRootBoundsAt_curveL2InnerCore hΓ hlen
      (Set.countable_range pole)
  exact tendsto_minRootDist_variable_degree hpole horth hv hK hΞ_card hΞ_sub hΞ_avoid
    hN_tend hNS hU hμ₁ hQ hvj

end VariableDegreePoles

/-! ### Section 4: Variable-degree error convergence in logarithmic capacity (Theorem 11) -/

section VariableDegreeError

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Normalized polynomial evaluation lower bound factoring `Q.roots` directly with `R + ‖μ₀ - ξ‖`
denominators and splitting into interior (`‖ξ - μ₀‖ ≤ 2 * R'`) and exterior (`2 * R' < ‖ξ - μ₀‖`)
roots relative to `closedBall μ₀ R'`. -/
private lemma norm_eval_ge_of_roots_partition
    {c : (n : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ n)}
    {μ₀ : ℂ} {R c₀ C₀ : ℝ} (hU : HasUniformRootBoundsAt c μ₀ R c₀ C₀)
    {N : ℕ} {Q : ℂ[X]} (hQ : Q ∈ Polynomial.degreeLE ℂ N)
    (hnorm : degreeLENorm (c N) Q = 1)
    {R' : ℝ} (hR' : 0 < R') {μ : ℂ} (hμ : ‖μ - μ₀‖ ≤ R') :
    let Λ_in : Multiset ℂ := Q.roots.filter (fun ξ ↦ ‖ξ - μ₀‖ ≤ 2 * R')
    C₀⁻¹ * (R' ^ (N - Λ_in.card) / (R + 2 * R') ^ N) *
        (Λ_in.map fun ξ ↦ ‖μ - ξ‖).prod ≤ ‖Q.eval μ‖ := by
  classical
  intro Λ_in
  let Λ_out : Multiset ℂ := Q.roots.filter (fun ξ ↦ ¬ ‖ξ - μ₀‖ ≤ 2 * R')
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    rw [h0, degreeLENorm_zero] at hnorm; norm_num at hnorm
  have hsplit : Polynomial.Splits Q := IsAlgClosed.splits Q
  set L : List ℂ := Q.roots.toList
  set D : ℕ := L.length
  set w : Fin D → ℂ := L.get
  have hroots_eq : Q.roots = Multiset.ofList (List.ofFn w) := by
    rw [List.ofFn_get L]; exact (Multiset.coe_toList Q.roots).symm
  have hcard_Q : Q.roots.card = D := by simp [D, L]
  have hDN : D ≤ N := by
    rw [← hcard_Q, ← hsplit.natDegree_eq_card_roots]
    exact Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hQ)
  set M : ℂ[X] := ∏ j : Fin D, (X - C (w j))
  have hQ_fact : Q = C Q.leadingCoeff * M := by
    conv_lhs => rw [hsplit.eq_prod_roots]
    congr 1
    rw [hroots_eq, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn]; rfl
  have hnorm_M_eq : ‖Q.leadingCoeff‖ * degreeLENorm (c N) M = 1 := by
    rw [← degreeLENorm_C_mul, ← hQ_fact, hnorm]
  have hM_upper : degreeLENorm (c N) M ≤ C₀ * ∏ j : Fin D, (R + ‖μ₀ - w j‖) :=
    hU.le_mul_prod hDN w
  have hR_pos : 0 < R := hU.radius_pos
  have hC₀_pos : 0 < C₀ := hU.upper_pos
  have hinv_le : (C₀ * ∏ j : Fin D, (R + ‖μ₀ - w j‖))⁻¹ ≤ ‖Q.leadingCoeff‖ := by
    refine (inv_le_iff_one_le_mul₀' (mul_pos hC₀_pos (Finset.prod_pos fun _ _ ↦ by positivity))).mpr
      ?_
    rw [mul_comm]
    exact hnorm_M_eq.symm.trans_le (mul_le_mul_of_nonneg_left hM_upper (norm_nonneg _))
  have heval_Q : ‖Q.eval μ‖ = ‖Q.leadingCoeff‖ * ∏ j : Fin D, ‖μ - w j‖ := by
    conv_lhs => rw [hQ_fact]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul, norm_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hratio_Q : C₀⁻¹ * (Q.roots.map fun ξ ↦ ‖μ - ξ‖ / (R + ‖μ₀ - ξ‖)).prod ≤ ‖Q.eval μ‖ := by
    have hprod_eq : (Q.roots.map fun ξ ↦ ‖μ - ξ‖ / (R + ‖μ₀ - ξ‖)).prod =
        (∏ j : Fin D, ‖μ - w j‖) / ∏ j : Fin D, (R + ‖μ₀ - w j‖) := by
      rw [hroots_eq, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
        ← Finset.prod_div_distrib]; rfl
    rw [hprod_eq, heval_Q]
    calc C₀⁻¹ * ((∏ j : Fin D, ‖μ - w j‖) / ∏ j : Fin D, (R + ‖μ₀ - w j‖))
        = (C₀ * ∏ j : Fin D, (R + ‖μ₀ - w j‖))⁻¹ * ∏ j : Fin D, ‖μ - w j‖ := by
          rw [mul_inv, div_eq_mul_inv]; ring
      _ ≤ ‖Q.leadingCoeff‖ * ∏ j : Fin D, ‖μ - w j‖ :=
          mul_le_mul_of_nonneg_right hinv_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hpart : Q.roots = Λ_in + Λ_out := (Multiset.filter_add_not _ Q.roots).symm
  have hcard_sum : Λ_in.card + Λ_out.card = D := by
    rw [← Multiset.card_add, ← hpart, hcard_Q]
  have hprod_split : (Q.roots.map fun ξ ↦ ‖μ - ξ‖ / (R + ‖μ₀ - ξ‖)).prod =
      (Λ_in.map fun ξ ↦ ‖μ - ξ‖ / (R + ‖μ₀ - ξ‖)).prod *
        (Λ_out.map fun ξ ↦ ‖μ - ξ‖ / (R + ‖μ₀ - ξ‖)).prod := by
    conv_lhs => rw [hpart]
    rw [Multiset.map_add, Multiset.prod_add]
  have hin_ge : (Λ_in.map fun ξ ↦ ‖μ - ξ‖).prod / (R + 2 * R') ^ Λ_in.card ≤
      (Λ_in.map fun ξ ↦ ‖μ - ξ‖ / (R + ‖μ₀ - ξ‖)).prod := by
    have haux : ∀ s : Multiset ℂ, (∀ ξ ∈ s, ‖ξ - μ₀‖ ≤ 2 * R') →
        (s.map fun ξ ↦ ‖μ - ξ‖).prod / (R + 2 * R') ^ s.card ≤
          (s.map fun ξ ↦ ‖μ - ξ‖ / (R + ‖μ₀ - ξ‖)).prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
          Multiset.map_cons, Multiset.prod_cons]
        have ha_le : ‖μ₀ - a‖ ≤ 2 * R' := by
          rw [norm_sub_rev]; exact hs a (Multiset.mem_cons_self a s)
        have hstep : ‖μ - a‖ / (R + 2 * R') ≤ ‖μ - a‖ / (R + ‖μ₀ - a‖) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith)
        have hs_nn : 0 ≤ (s.map fun ξ ↦ ‖μ - ξ‖).prod :=
          Multiset.prod_nonneg fun x hx ↦ by
            obtain ⟨ξ, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _
        rw [mul_div_mul_comm]
        exact mul_le_mul hstep (ih fun ξ hξ ↦ hs ξ (Multiset.mem_cons_of_mem hξ))
          (div_nonneg hs_nn (by positivity)) (by positivity)
    exact haux Λ_in fun ξ hξ ↦ (Multiset.mem_filter.mp hξ).2
  have hout_ge : (R' / (R + 2 * R')) ^ Λ_out.card ≤
      (Λ_out.map fun ξ ↦ ‖μ - ξ‖ / (R + ‖μ₀ - ξ‖)).prod := by
    have haux : ∀ s : Multiset ℂ, (∀ ξ ∈ s, 2 * R' < ‖ξ - μ₀‖) →
        (R' / (R + 2 * R')) ^ s.card ≤
          (s.map fun ξ ↦ ‖μ - ξ‖ / (R + ‖μ₀ - ξ‖)).prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
        have ha_gt : 2 * R' < ‖μ₀ - a‖ := by
          rw [norm_sub_rev]; exact hs a (Multiset.mem_cons_self a s)
        have htri : ‖μ₀ - a‖ - R' ≤ ‖μ - a‖ := by
          have h1 : ‖μ₀ - a‖ ≤ ‖μ - a‖ + ‖μ - μ₀‖ := by
            calc ‖μ₀ - a‖ = ‖(μ - a) - (μ - μ₀)‖ := by ring_nf
              _ ≤ ‖μ - a‖ + ‖μ - μ₀‖ := norm_sub_le _ _
          linarith
        have hstep : R' / (R + 2 * R') ≤ ‖μ - a‖ / (R + ‖μ₀ - a‖) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        exact mul_le_mul hstep (ih fun ξ hξ ↦ hs ξ (Multiset.mem_cons_of_mem hξ))
          (by positivity) (by positivity)
    exact haux Λ_out fun ξ hξ ↦ not_le.mp (Multiset.mem_filter.mp hξ).2
  have hout_pow : (R' / (R + 2 * R')) ^ (N - Λ_in.card) ≤ (R' / (R + 2 * R')) ^ Λ_out.card :=
    pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) (by omega)
  have hprod_in_rat_nn : 0 ≤ (Λ_in.map fun ξ ↦ ‖μ - ξ‖ / (R + ‖μ₀ - ξ‖)).prod :=
    Multiset.prod_nonneg fun x hx ↦ by
      obtain ⟨ξ, _, rfl⟩ := Multiset.mem_map.mp hx; exact div_nonneg (norm_nonneg _) (by positivity)
  have hcomb : (R' ^ (N - Λ_in.card) / (R + 2 * R') ^ N) * (Λ_in.map fun ξ ↦ ‖μ - ξ‖).prod ≤
      (Q.roots.map fun ξ ↦ ‖μ - ξ‖ / (R + ‖μ₀ - ξ‖)).prod := by
    rw [hprod_split]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul hin_ge (hout_pow.trans hout_ge) (by positivity) hprod_in_rat_nn)
    rw [div_pow, show (R + 2 * R') ^ N = (R + 2 * R') ^ Λ_in.card * (R + 2 * R') ^ (N - Λ_in.card)
      by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    have hne1 : (R + 2 * R') ^ Λ_in.card ≠ 0 := by positivity
    have hne2 : (R + 2 * R') ^ (N - Λ_in.card) ≠ 0 := by positivity
    field_simp [hne1, hne2]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hC₀_pos.le)).trans hratio_Q

/-- For any compact `E ⊆ ℂ` and coercive pole sequence `pole : ℕ → ℂ`, let `Λ_E` be the finite set
of indices with `pole n ∈ E`. There exists `α > 0` such that for every `μ ∈ E` and `n : ℕ`,
`α * (∏ m ∈ Λ_E, ‖μ - pole m‖) ≤ ‖pole n - μ‖`. -/
private lemma exists_pos_mul_prod_le_norm_pole_sub
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop) {E : Set ℂ} (hE : IsCompact E) :
    ∃ (Λ_E : Finset ℕ) (α : ℝ),
      (∀ n : ℕ, n ∈ Λ_E ↔ pole n ∈ E) ∧ 0 < α ∧
      ∀ μ ∈ E, ∀ n : ℕ, α * (∏ m ∈ Λ_E, ‖μ - pole m‖) ≤ ‖pole n - μ‖ := by
  classical
  obtain ⟨R_E0, hR_E0⟩ := hE.isBounded.subset_closedBall (0 : ℂ)
  set R_E : ℝ := max R_E0 0
  have hhpole_cof : Tendsto (fun n ↦ ‖pole n‖) cofinite atTop := by rwa [Nat.cofinite_eq_atTop]
  have hfin_E : {n : ℕ | pole n ∈ E}.Finite :=
    (finite_setOf_norm_pole_le hhpole_cof R_E).subset fun _ hn ↦
      (mem_closedBall_zero_iff.mp (hR_E0 hn)).trans (le_max_left R_E0 0)
  let Λ_E : Finset ℕ := hfin_E.toFinset
  have hmem_ΛE : ∀ n : ℕ, n ∈ Λ_E ↔ pole n ∈ E := fun n ↦ hfin_E.mem_toFinset
  let pole_out : {n : ℕ // n ∉ Λ_E} → ℂ := fun i ↦ pole i.1
  have hpole_out_top : Tendsto (fun i : {n : ℕ // n ∉ Λ_E} ↦ ‖pole_out i‖) cofinite atTop := by
    refine tendsto_atTop.mpr fun B ↦ eventually_cofinite.mpr ?_
    have hfinB : {n : ℕ | ‖pole n‖ < B}.Finite :=
      (finite_setOf_norm_pole_le hhpole_cof B).subset fun _ (hn : ‖pole _‖ < B) ↦ le_of_lt hn
    exact (hfinB.preimage Subtype.val_injective.injOn).subset fun _ hi ↦ not_le.mp hi
  have hdisj_out : Disjoint E (Set.range pole_out) :=
    Set.disjoint_left.mpr fun μ hμ ⟨⟨n, hn⟩, hpn⟩ ↦
      hn ((hmem_ΛE n).mpr (by rwa [show pole n = μ from hpn]))
  obtain ⟨δ_out, hδ_out_pos, hδ_out⟩ :=
    exists_pos_le_norm_pole_sub_of_isCompact hpole_out_top hE hdisj_out
  set D : ℝ := max (2 * R_E) 1
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hμp_le_D : ∀ μ ∈ E, ∀ m ∈ Λ_E, ‖μ - pole m‖ ≤ D := fun μ hμ m hm ↦ by
    have h1 : ‖μ‖ ≤ R_E := (mem_closedBall_zero_iff.mp (hR_E0 hμ)).trans (le_max_left R_E0 0)
    have h2 : ‖pole m‖ ≤ R_E :=
      (mem_closedBall_zero_iff.mp (hR_E0 ((hmem_ΛE m).mp hm))).trans (le_max_left R_E0 0)
    linarith [norm_sub_le μ (pole m), le_max_left (2 * R_E) 1]
  set α : ℝ := min (1 / D ^ Λ_E.card) (δ_out / D ^ Λ_E.card)
  have hα_pos : 0 < α := lt_min (by positivity) (div_pos hδ_out_pos (by positivity))
  refine ⟨Λ_E, α, hmem_ΛE, hα_pos, fun μ hμ n ↦ ?_⟩
  by_cases hn : n ∈ Λ_E
  · have hprod_erase : (∏ m ∈ Λ_E.erase n, ‖μ - pole m‖) ≤ D ^ Λ_E.card :=
      ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun m hm ↦ hμp_le_D μ hμ m (Finset.mem_of_mem_erase hm)).trans_eq
        (by rw [Finset.prod_const, Finset.card_erase_of_mem hn])).trans
        (pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le _ _))
    calc α * ∏ m ∈ Λ_E, ‖μ - pole m‖
        = α * (‖μ - pole n‖ * ∏ m ∈ Λ_E.erase n, ‖μ - pole m‖) := by
          rw [← Finset.mul_prod_erase Λ_E (fun m ↦ ‖μ - pole m‖) hn]
      _ ≤ (1 / D ^ Λ_E.card) * (‖μ - pole n‖ * D ^ Λ_E.card) :=
          mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_left hprod_erase (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            (by positivity)
      _ = ‖pole n - μ‖ := by
          rw [norm_sub_rev]; have hne : D ^ Λ_E.card ≠ 0 := by positivity
          field_simp [hne]
  · have hprod_le : (∏ m ∈ Λ_E, ‖μ - pole m‖) ≤ D ^ Λ_E.card :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m hm ↦ hμp_le_D μ hμ m hm).trans_eq
        (Finset.prod_const D)
    calc α * ∏ m ∈ Λ_E, ‖μ - pole m‖
        ≤ (δ_out / D ^ Λ_E.card) * D ^ Λ_E.card :=
          mul_le_mul (min_le_right _ _) hprod_le
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = δ_out := div_mul_cancel₀ δ_out (by positivity)
      _ ≤ ‖pole n - μ‖ := hδ_out μ hμ ⟨n, hn⟩

/-- Constructs the monic lemniscate polynomial `P = P_in * P_E` whose roots are `Λ_in` together
with `pole '' Λ_E`. -/
private lemma exists_monic_lemniscate_poly (Λ_in : Multiset ℂ) (Λ_E : Finset ℕ) (pole : ℕ → ℂ) :
    ∃ P : ℂ[X], P.Monic ∧ P.natDegree = Λ_in.card + Λ_E.card ∧
      ∀ μ : ℂ, ‖P.eval μ‖ = (Λ_in.map fun ξ ↦ ‖μ - ξ‖).prod * ∏ m ∈ Λ_E, ‖μ - pole m‖ := by
  let P_in : ℂ[X] := (Λ_in.map fun ξ ↦ X - C ξ).prod
  let P_E : ℂ[X] := ∏ m ∈ Λ_E, (X - C (pole m))
  have hP_in_mon : P_in.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun ξ _ ↦ Polynomial.monic_X_sub_C ξ
  have hP_E_mon : P_E.Monic :=
    Polynomial.monic_prod_of_monic Λ_E _ fun m _ ↦ Polynomial.monic_X_sub_C (pole m)
  have hP_in_deg : P_in.natDegree = Λ_in.card := by
    have hmon_mem : ∀ p ∈ Λ_in.map (fun ξ : ℂ ↦ X - C ξ), p.Monic := fun p hp ↦ by
      obtain ⟨ξ, _, rfl⟩ := Multiset.mem_map.mp hp; exact Polynomial.monic_X_sub_C ξ
    rw [Polynomial.natDegree_multiset_prod_of_monic _ hmon_mem, Multiset.map_map]
    have hones : (Λ_in.map (Polynomial.natDegree ∘ fun ξ : ℂ ↦ X - C ξ)) =
        Λ_in.map fun _ ↦ (1 : ℕ) :=
      Multiset.map_congr rfl fun ξ _ ↦ Polynomial.natDegree_X_sub_C ξ
    rw [hones, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
  have hP_E_deg : P_E.natDegree = Λ_E.card := by
    rw [Polynomial.natDegree_prod_of_monic Λ_E _ fun m _ ↦ Polynomial.monic_X_sub_C (pole m)]; simp
  refine ⟨P_in * P_E, hP_in_mon.mul hP_E_mon, ?_, fun μ ↦ ?_⟩
  · rw [hP_in_mon.natDegree_mul hP_E_mon, hP_in_deg, hP_E_deg]
  · dsimp only [P_in, P_E]
    rw [Polynomial.eval_mul, norm_mul, Polynomial.eval_multiset_prod, Polynomial.eval_prod,
      norm_multiset_prod_eq, norm_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    · congr 1; exact Multiset.map_congr rfl fun _ _ ↦ by simp
    · exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Outside the interior-root and pole lemniscate on `closedBall μ₀ R'`, both `‖Q.eval μ‖` and the
local pole product `α * ∏ m ∈ Λ_E, ‖μ - pole m‖` are strictly positive and their product is bounded
below by `(α * C₀⁻¹ / (R + 2 * R') ^ N) * δ ^ (N + Λ_E.card)`. -/
private lemma eval_mul_pole_prod_ge_of_lemniscate
    {c : (n : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ n)}
    {μ₀ : ℂ} {R c₀ C₀ : ℝ} (hU : HasUniformRootBoundsAt c μ₀ R c₀ C₀)
    {N : ℕ} {Q : ℂ[X]} (hQ_mem : Q ∈ Polynomial.degreeLE ℂ N)
    (hQ_norm : degreeLENorm (c N) Q = 1)
    {R' : ℝ} (hR'_pos : 0 < R') {μ : ℂ} (hμ : ‖μ - μ₀‖ ≤ R')
    {Λ_E : Finset ℕ} {pole : ℕ → ℂ} {α δ : ℝ}
    (hα_pos : 0 < α) (hδ_pos : 0 < δ) (hδ_le_R' : δ ≤ R')
    (hlem : δ ^ ((Q.roots.filter (fun ξ ↦ ‖ξ - μ₀‖ ≤ 2 * R')).card + Λ_E.card) ≤
      ((Q.roots.filter (fun ξ ↦ ‖ξ - μ₀‖ ≤ 2 * R')).map fun ξ ↦ ‖μ - ξ‖).prod *
        ∏ m ∈ Λ_E, ‖μ - pole m‖) :
    0 < ‖Q.eval μ‖ ∧ 0 < α * (∏ m ∈ Λ_E, ‖μ - pole m‖) ∧
      (α * C₀⁻¹ / (R + 2 * R') ^ N) * δ ^ (N + Λ_E.card) ≤
        ‖Q.eval μ‖ * (α * ∏ m ∈ Λ_E, ‖μ - pole m‖) := by
  let Λ_in : Multiset ℂ := Q.roots.filter (fun ξ ↦ ‖ξ - μ₀‖ ≤ 2 * R')
  have hcard_in_le : Λ_in.card ≤ N :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      ((IsAlgClosed.splits Q).natDegree_eq_card_roots ▸
        Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hQ_mem))
  have hprod_pos : 0 < (Λ_in.map fun ξ ↦ ‖μ - ξ‖).prod * ∏ m ∈ Λ_E, ‖μ - pole m‖ :=
    lt_of_lt_of_le (pow_pos hδ_pos _) hlem
  have hprod_in_pos : 0 < (Λ_in.map fun ξ ↦ ‖μ - ξ‖).prod := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (Multiset.prod_nonneg fun x hx ↦ by
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _), zero_mul] at hprod_pos
    exact lt_irrefl _ hprod_pos
  have hprod_E_pos : 0 < ∏ m ∈ Λ_E, ‖μ - pole m‖ := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), mul_zero] at hprod_pos
    exact lt_irrefl _ hprod_pos
  have hQ_lb := norm_eval_ge_of_roots_partition hU hQ_mem hQ_norm hR'_pos hμ
  have hQ_pos : 0 < ‖Q.eval μ‖ := lt_of_lt_of_le
    (by have := hU.radius_pos; have := hU.upper_pos; positivity) hQ_lb
  refine ⟨hQ_pos, mul_pos hα_pos hprod_E_pos, ?_⟩
  have h1 : (α * C₀⁻¹) * (R' ^ (N - Λ_in.card) / (R + 2 * R') ^ N) *
      ((Λ_in.map fun ξ ↦ ‖μ - ξ‖).prod * ∏ m ∈ Λ_E, ‖μ - pole m‖) ≤
      ‖Q.eval μ‖ * (α * ∏ m ∈ Λ_E, ‖μ - pole m‖) :=
    (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hQ_lb (mul_pos hα_pos hprod_E_pos).le)
  have h2 : δ ^ (N + Λ_E.card) ≤
      R' ^ (N - Λ_in.card) * δ ^ (Λ_in.card + Λ_E.card) := by
    rw [show N + Λ_E.card = (N - Λ_in.card) + (Λ_in.card + Λ_E.card) by omega, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hδ_pos.le hδ_le_R' (N - Λ_in.card)) (pow_nonneg hδ_pos.le _)
  have hpos_c : 0 ≤ α * C₀⁻¹ / (R + 2 * R') ^ N := by
    have := hU.radius_pos; have := hU.upper_pos; positivity
  exact (((mul_le_mul_of_nonneg_left h2 hpos_c).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hlem
      (by have := hU.radius_pos; have := hU.upper_pos; positivity))).trans h1

/-- Bounds the logarithmic capacity of `{μ ∈ E | ε ≤ g μ}` by `δ` whenever `P` is monic, `0 < δ`,
and `g μ < ε` outside the sublevel lemniscate `{μ | ‖P.eval μ‖ < δ ^ P.natDegree}` on `E`. -/
private lemma logCapacity_setOf_le_of_monic_lemniscate
    {E : Set ℂ} {g : ℂ → ℝ} {ε δ : ℝ} {P : ℂ[X]} (hP_mon : P.Monic) (hδ_pos : 0 < δ)
    (houtside : ∀ μ ∈ E, δ ^ P.natDegree ≤ ‖P.eval μ‖ → g μ < ε) :
    Complex.logCapacity {μ ∈ E | ε ≤ g μ} ≤ δ := by
  by_cases hdeg0 : P.natDegree = 0
  · have hemp : {μ ∈ E | ε ≤ g μ} = ∅ := by
      ext μ; simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hμ
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon hdeg0
      exact houtside μ hμ (by rw [hdeg0, pow_zero, hP1, Polynomial.eval_one, norm_one])
    rw [hemp, Complex.logCapacity_empty]; exact hδ_pos.le
  · have hdeg1 : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hdeg0
    have hsub : {μ ∈ E | ε ≤ g μ} ⊆ {μ : ℂ | ‖P.eval μ‖ ≤ δ ^ P.natDegree} :=
      fun μ ⟨hμE, hε_le⟩ ↦ by
        change ‖P.eval μ‖ ≤ δ ^ P.natDegree
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hε_le (houtside μ hμE hgt.le)
    calc Complex.logCapacity {μ ∈ E | ε ≤ g μ}
        ≤ Complex.logCapacity {μ : ℂ | ‖P.eval μ‖ ≤ δ ^ P.natDegree} :=
          Complex.logCapacity_mono hsub
            (Complex.isCompact_lemniscate hP_mon hdeg1 δ).isBounded
      _ = δ := Complex.logCapacity_lemniscate hP_mon hdeg1 hδ_pos.le

/-- **Variable-degree error convergence in logarithmic capacity**:
under the hypotheses of variable-degree minimal rational interpolation with degree-uniform
root-product bounds `HasUniformRootBoundsAt c μ₀ R c₀ C₀` at `μ₀ ∉ Set.range pole`,
for every compact set `E ⊆ ℂ` and every tolerance `ε > 0`, the logarithmic capacity of the
exceptional set `{μ ∈ E | ε ≤ ‖meromorphicPoleMap pole v μ -
rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) μ‖}` converges to `0` as `k → ∞`. -/
theorem tendsto_logCapacity_error_variable_degree
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2) {K : Set ℂ} (hK : IsBounded K)
    {Ξ : ℕ → Finset ℂ} {S N : ℕ → ℕ}
    (hΞ_card : ∀ k, (Ξ k).card = S k) (hΞ_sub : ∀ k, (Ξ k : Set ℂ) ⊆ K)
    (hΞ_avoid : ∀ k, ∀ μ' ∈ Ξ k, μ' ∉ Set.range pole)
    (hN_tend : Tendsto N atTop atTop) (hNS : ∀ k, N k < S k)
    {c : (n : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ n)}
    {μ₀ : ℂ} {R c₀ C₀ : ℝ} (hU : HasUniformRootBoundsAt c μ₀ R c₀ C₀)
    (hμ₀ : μ₀ ∉ Set.range pole) {Q₀ : ℕ → ℂ[X]}
    (hQ : ∀ k, IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v) (c (N k)) (Q₀ k))
    {E : Set ℂ} (hE : IsCompact E) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun k ↦ Complex.logCapacity
        {μ ∈ E | ε ≤ ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) μ‖})
      atTop (𝓝 0) := by
  classical
  obtain ⟨σ, hσ_mono⟩ := exists_perm_monotone_dist_pole hpole μ₀
  obtain ⟨R₀, hR₀⟩ := hK.subset_closedBall μ₀
  set R_K : ℝ := max R₀ 0
  have hRK_nn : 0 ≤ R_K := le_max_right R₀ 0
  have hΞ_ball : ∀ k, ∀ μ' ∈ Ξ k, ‖μ' - μ₀‖ ≤ R_K := fun k μ' hμ' ↦
    (mem_closedBall_iff_norm.mp (hR₀ (hΞ_sub k hμ'))).trans (le_max_left R₀ 0)
  obtain ⟨R_E0, hR_E0⟩ := hE.isBounded.subset_closedBall μ₀
  set R' : ℝ := max R_E0 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R_E0 1)
  have hE_ball : ∀ μ ∈ E, ‖μ - μ₀‖ ≤ R' := fun μ hμ ↦
    (mem_closedBall_iff_norm.mp (hR_E0 hμ)).trans (le_max_left R_E0 1)
  obtain ⟨Λ_E, α, _, hα_pos, hα_le⟩ := exists_pos_mul_prod_le_norm_pole_sub hpole hE
  set C_err : ℝ := (C₀ * (Real.sqrt (∑' n : ℕ, ‖v n‖ ^ 2) + 1)) / (c₀ * α * ε)
  have hC_err_pos : 0 < C_err := by have := hU.upper_pos; have := hU.lower_pos; positivity
  let a : ℕ → ℝ := fun i ↦ ‖μ₀ - pole (σ i)‖
  have ha_pos : ∀ i, 0 < a i := fun i ↦
    norm_pos_iff.mpr <| sub_ne_zero.mpr fun heq ↦ hμ₀ ⟨σ i, heq.symm⟩
  have ha_top : Tendsto a atTop atTop :=
    ((tendsto_norm_pole_sub_atTop hpole μ₀).comp (tendsto_perm_atTop σ)).congr fun i ↦ by
      dsimp only [a, Function.comp_apply]; rw [norm_sub_rev]
  set M_fac : ℝ := 4 * (R + 2 * R') * (R' + R_K)
  have hM_fac_pos : 0 < M_fac := by have := hU.radius_pos; positivity
  let δ : ℕ → ℝ := fun k ↦
    (C_err * ∏ i : Fin (N k), (M_fac / a i.1)) ^ ((1 : ℝ) / ((N k + Λ_E.card : ℕ) : ℝ))
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦
    Real.rpow_pos_of_pos
      (mul_pos hC_err_pos (Finset.prod_pos fun i _ ↦ div_pos hM_fac_pos (ha_pos i.1))) _
  have hδ_zero : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_mul_prod_div_rpow_zero ha_pos ha_top hC_err_pos hM_fac_pos Λ_E.card hN_tend
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Complex.logCapacity_nonneg _) ?_ hδ_zero
  have hdist_top : Tendsto (fun k ↦ ‖pole (σ (N k)) - μ₀‖) atTop atTop :=
    ((tendsto_norm_pole_sub_atTop hpole μ₀).comp (tendsto_perm_atTop σ)).comp hN_tend
  filter_upwards [hN_tend.eventually (eventually_ge_atTop 1),
    hdist_top.eventually (eventually_gt_atTop (max (2 * R_K) (R' + 2 * R_K))),
    hδ_zero.eventually (gt_mem_nhds (lt_min hR'_pos one_pos))]
    with k hNk_pos hdist_gt hδ_small
  have hδ_le_R' : δ k ≤ R' := (hδ_small.trans_le (min_le_left _ _)).le
  have hsep1 : 2 * R_K < ‖pole (σ (N k)) - μ₀‖ := lt_of_le_of_lt (le_max_left _ _) hdist_gt
  have hsep2 : R' + R_K ≤ ‖pole (σ (N k)) - μ₀‖ - R_K := by
    have := lt_of_le_of_lt (le_max_right _ _) hdist_gt; linarith
  have hNS_k : N k < (Ξ k).card := by rw [hΞ_card k]; exact hNS k
  have htf := pow_mul_targetFunctional_le hpole horth hv hμ₀ hσ_mono hU (hΞ_avoid k) hRK_nn
    (hΞ_ball k) hNS_k (hQ k) hR'_pos.le hsep1 hsep2
  let Λ_in : Multiset ℂ := (Q₀ k).roots.filter (fun ξ ↦ ‖ξ - μ₀‖ ≤ 2 * R')
  obtain ⟨P_k, hP_k_mon, hP_k_deg, hP_k_eval⟩ :=
    exists_monic_lemniscate_poly Λ_in Λ_E pole
  have hδ_pow : (δ k) ^ (N k + Λ_E.card) = C_err * ∏ i : Fin (N k), (M_fac / a i.1) := by
    dsimp only [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hC_err_pos.le
      (Finset.prod_nonneg fun i _ ↦ div_nonneg hM_fac_pos.le (ha_pos i.1).le)),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hnum_strict :
      (Real.sqrt (∑' n : ℕ, ‖v n‖ ^ 2) / c₀) * (4 : ℝ) ^ N k *
        ∏ i : Fin (N k), ((R' + R_K) / a i.1) <
        ε * ((α * C₀⁻¹ / (R + 2 * R') ^ N k) * (δ k) ^ (N k + Λ_E.card)) := by
    rw [hδ_pow, show (∏ i : Fin (N k), (M_fac / a i.1)) =
        (4 : ℝ) ^ N k * (R + 2 * R') ^ N k * ∏ i : Fin (N k), ((R' + R_K) / a i.1) by
      rw [show (4 : ℝ) ^ N k = ∏ _i : Fin (N k), (4 : ℝ) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        show (R + 2 * R') ^ N k = ∏ _i : Fin (N k), (R + 2 * R') by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by dsimp only [M_fac]; ring]
    have hrhs_eq :
        ε * ((α * C₀⁻¹ / (R + 2 * R') ^ N k) *
          (C_err * ((4 : ℝ) ^ N k * (R + 2 * R') ^ N k *
            ∏ i : Fin (N k), ((R' + R_K) / a i.1)))) =
        ((Real.sqrt (∑' n : ℕ, ‖v n‖ ^ 2) + 1) / c₀) * (4 : ℝ) ^ N k *
          ∏ i : Fin (N k), ((R' + R_K) / a i.1) := by
      dsimp only [C_err]
      have hC0_ne : C₀ ≠ 0 := hU.upper_pos.ne'
      have hc0_ne : c₀ ≠ 0 := hU.lower_pos.ne'
      have hR2_ne : (R + 2 * R') ^ N k ≠ 0 := by have := hU.radius_pos; positivity
      field_simp [hC0_ne, hc0_ne, hα_pos.ne', hε.ne', hR2_ne]
    rw [hrhs_eq, mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hU.lower_pos)
      (mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ div_pos (by positivity) (ha_pos i.1)))
  have hhpole_cof : Tendsto (fun n ↦ ‖pole n‖) cofinite atTop := by rwa [Nat.cofinite_eq_atTop]
  refine logCapacity_setOf_le_of_monic_lemniscate hP_k_mon (hδ_pos k) fun μ hμ hPk_ge ↦ ?_
  obtain ⟨hQ_pos, hδ_pole_pos, hden_lb⟩ :=
    eval_mul_pole_prod_ge_of_lemniscate hU (hQ k).mem_degreeLE (hQ k).degreeLENorm_eq_one
      hR'_pos (hE_ball μ hμ) hα_pos (hδ_pos k) hδ_le_R' (by rwa [← hP_k_deg, ← hP_k_eval])
  set δ_pole : ℝ := α * ∏ m ∈ Λ_E, ‖μ - pole m‖
  have herr_le := norm_meromorphicPoleMap_sub_inv_smul_moduleInterpolate_le
    hhpole_cof horth hv (hΞ_avoid k) (hQ k).mem_degreeLE hNS_k (norm_pos_iff.mp hQ_pos)
    hδ_pole_pos (hα_le μ hμ)
  rw [← rationalInterpolant_apply, ← targetFunctional_eq_norm_moduleDividedDiff] at herr_le
  have hnod_le : ‖(Lagrange.nodal (Ξ k) id).eval μ‖ ≤ (R' + R_K) ^ (Ξ k).card :=
    (norm_eval_nodal_le_pow (hΞ_ball k) μ).trans
      (pow_le_pow_left₀ (by positivity) (by linarith [hE_ball μ hμ]) _)
  have hnum_le := (mul_le_mul_of_nonneg_right hnod_le (targetFunctional_nonneg _ _ _)).trans htf
  calc ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) μ‖
      ≤ (‖(Lagrange.nodal (Ξ k) id).eval μ‖ *
          targetFunctional (Ξ k) (meromorphicPoleMap pole v) (Q₀ k)) /
            (‖(Q₀ k).eval μ‖ * δ_pole) := by simpa only [div_mul_eq_mul_div] using herr_le
    _ < ε := (div_lt_iff₀ (mul_pos hQ_pos hδ_pole_pos)).mpr
        ((hnum_le.trans_lt hnum_strict).trans_le (mul_le_mul_of_nonneg_left hden_lb hε.le))

/-- **Unconditional variable-degree error convergence in logarithmic capacity for the shifted
monomial norm**: for ANY center `μ₀ : ℂ` (even if `μ₀ ∈ Set.range pole`), the rational
interpolants with `monomialInnerCore μ₀`-minimal denominators converge in logarithmic
capacity on every compact `E ⊆ ℂ`. -/
theorem tendsto_logCapacity_error_variable_degree_monomialInnerCore
    (μ₀ : ℂ) {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2) {K : Set ℂ} (hK : IsBounded K)
    {Ξ : ℕ → Finset ℂ} {S N : ℕ → ℕ}
    (hΞ_card : ∀ k, (Ξ k).card = S k) (hΞ_sub : ∀ k, (Ξ k : Set ℂ) ⊆ K)
    (hΞ_avoid : ∀ k, ∀ μ' ∈ Ξ k, μ' ∉ Set.range pole)
    (hN_tend : Tendsto N atTop atTop) (hNS : ∀ k, N k < S k) {Q₀ : ℕ → ℂ[X]}
    (hQ : ∀ k, IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v)
      (monomialInnerCore μ₀ (N k)) (Q₀ k))
    {E : Set ℂ} (hE : IsCompact E) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun k ↦ Complex.logCapacity
        {μ ∈ E | ε ≤ ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) μ‖})
      atTop (𝓝 0) := by
  obtain ⟨μ₁, hμ₁, R, c₀, C₀, hU⟩ :=
    exists_notMem_hasUniformRootBoundsAt_monomialInnerCore μ₀
      (Set.countable_range pole)
  exact tendsto_logCapacity_error_variable_degree hpole horth hv hK hΞ_card hΞ_sub hΞ_avoid
    hN_tend hNS hU hμ₁ hQ hE hε

/-- **Unconditional variable-degree error convergence in logarithmic capacity for rectifiable
Jordan-curve $L^2(\Gamma)$ norms**: for any rectifiable Jordan curve `Γ ⊆ ℂ`, the rational
interpolants with `curveL2InnerCore hΓ hlen`-minimal denominators converge in
logarithmic capacity on every compact `E ⊆ ℂ`. -/
theorem tendsto_logCapacity_error_variable_degree_curveL2InnerCore
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hlen : MeasureTheory.Measure.hausdorffMeasure 1 Γ ≠ ⊤)
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2) {K : Set ℂ} (hK : IsBounded K)
    {Ξ : ℕ → Finset ℂ} {S N : ℕ → ℕ}
    (hΞ_card : ∀ k, (Ξ k).card = S k) (hΞ_sub : ∀ k, (Ξ k : Set ℂ) ⊆ K)
    (hΞ_avoid : ∀ k, ∀ μ' ∈ Ξ k, μ' ∉ Set.range pole)
    (hN_tend : Tendsto N atTop atTop) (hNS : ∀ k, N k < S k) {Q₀ : ℕ → ℂ[X]}
    (hQ : ∀ k, IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v)
      (curveL2InnerCore hΓ hlen (N k)) (Q₀ k))
    {E : Set ℂ} (hE : IsCompact E) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun k ↦ Complex.logCapacity
        {μ ∈ E | ε ≤ ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) μ‖})
      atTop (𝓝 0) := by
  obtain ⟨μ₁, hμ₁, R, c₀, C₀, hU⟩ :=
    exists_notMem_hasUniformRootBoundsAt_curveL2InnerCore hΓ hlen
      (Set.countable_range pole)
  exact tendsto_logCapacity_error_variable_degree hpole horth hv hK hΞ_card hΞ_sub hΞ_avoid
    hN_tend hNS hU hμ₁ hQ hE hε

end VariableDegreeError

/-! ### Section 5: Convergence in measure, probability, and curve exclusion -/

section MeasureAndCurveCorollaries

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private lemma aestronglyMeasurable_meromorphicPoleMap
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2) (E : Set ℂ) :
    AEStronglyMeasurable (meromorphicPoleMap pole v) (volume.restrict E) := by
  have hhpole_cof : Tendsto (fun n ↦ ‖pole n‖) cofinite atTop := by rwa [Nat.cofinite_eq_atTop]
  let S : ℕ → ℂ → V := fun m μ ↦ ∑ n ∈ Finset.range m, (pole n - μ)⁻¹ • v n
  have hS_meas : ∀ m, AEStronglyMeasurable (S m) (volume.restrict E) := fun m ↦
    Finset.aestronglyMeasurable_fun_sum (Finset.range m) fun n _ ↦
      (continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable.smul_const (v n)
  have hnull : volume (Set.range pole) = 0 := (Set.countable_range pole).measure_zero volume
  have hzero : (volume.restrict E) (Set.range pole) = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans_eq hnull) zero_le
  have hae_notMem : ∀ᵐ μ ∂(volume.restrict E), μ ∉ Set.range pole := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hzero
  exact aestronglyMeasurable_of_tendsto_ae atTop hS_meas <| hae_notMem.mono fun _ hμ ↦
    (summable_meromorphicPoleMap_of_orthogonal hhpole_cof horth hv hμ).hasSum.tendsto_sum_nat

omit [CompleteSpace V] in
private lemma aestronglyMeasurable_rationalInterpolant
    (Ξ : Finset ℂ) (u : ℂ → V) (Q : ℂ[X]) (E : Set ℂ) :
    AEStronglyMeasurable (rationalInterpolant Ξ u Q) (volume.restrict E) := by
  have hfun : rationalInterpolant Ξ u Q =
      fun μ ↦ (Q.eval μ)⁻¹ •
        ∑ μ' ∈ Ξ, (Lagrange.basis Ξ id μ').eval μ • (Q.eval μ' • u μ') := by
    ext μ; rw [rationalInterpolant_apply, Lagrange.moduleInterpolate_apply]
  rw [hfun]
  exact Q.continuous.measurable.inv.aestronglyMeasurable.smul
    (Finset.aestronglyMeasurable_fun_sum Ξ fun μ' _ ↦
      (Lagrange.basis Ξ id μ').continuous.aestronglyMeasurable.smul_const _)

/-- **Variable-degree convergence in planar Lebesgue measure**: on any compact set `E ⊆ ℂ`, the
minimal rational interpolants converge to `meromorphicPoleMap pole v` in measure with respect to
`volume.restrict E`. -/
theorem tendstoInMeasure_error_variable_degree
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2) {K : Set ℂ} (hK : IsBounded K)
    {Ξ : ℕ → Finset ℂ} {S N : ℕ → ℕ}
    (hΞ_card : ∀ k, (Ξ k).card = S k) (hΞ_sub : ∀ k, (Ξ k : Set ℂ) ⊆ K)
    (hΞ_avoid : ∀ k, ∀ μ' ∈ Ξ k, μ' ∉ Set.range pole)
    (hN_tend : Tendsto N atTop atTop) (hNS : ∀ k, N k < S k)
    {c : (n : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ n)}
    {μ₀ : ℂ} {R c₀ C₀ : ℝ} (hU : HasUniformRootBoundsAt c μ₀ R c₀ C₀)
    (hμ₀ : μ₀ ∉ Set.range pole) {Q₀ : ℕ → ℂ[X]}
    (hQ : ∀ k, IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v) (c (N k)) (Q₀ k))
    {E : Set ℂ} (hE : IsCompact E) :
    TendstoInMeasure (volume.restrict E)
      (fun k μ ↦ rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) μ)
      atTop (meromorphicPoleMap pole v) := by
  refine Complex.tendstoInMeasure_of_tendsto_logCapacity_zero hE.isBounded
    (fun k ↦ aestronglyMeasurable_rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) E)
    (aestronglyMeasurable_meromorphicPoleMap hpole horth hv E) fun _ hε ↦ ?_
  exact (tendsto_logCapacity_error_variable_degree hpole horth hv hK hΞ_card hΞ_sub
    hΞ_avoid hN_tend hNS hU hμ₀ hQ hE hε).congr fun _ ↦ by
    congr 1; ext μ; simp [dist_eq_norm, norm_sub_rev]

/-- **Variable-degree convergence in probability**: on any compact set `E ⊆ ℂ` of positive planar
Lebesgue measure (`volume E ≠ 0`), `(volume E)⁻¹ • volume.restrict E` is a probability measure and
the minimal rational interpolants converge to `meromorphicPoleMap pole v` in probability. -/
theorem tendstoInMeasure_probability_error_variable_degree
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2) {K : Set ℂ} (hK : IsBounded K)
    {Ξ : ℕ → Finset ℂ} {S N : ℕ → ℕ}
    (hΞ_card : ∀ k, (Ξ k).card = S k) (hΞ_sub : ∀ k, (Ξ k : Set ℂ) ⊆ K)
    (hΞ_avoid : ∀ k, ∀ μ' ∈ Ξ k, μ' ∉ Set.range pole)
    (hN_tend : Tendsto N atTop atTop) (hNS : ∀ k, N k < S k)
    {c : (n : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ n)}
    {μ₀ : ℂ} {R c₀ C₀ : ℝ} (hU : HasUniformRootBoundsAt c μ₀ R c₀ C₀)
    (hμ₀ : μ₀ ∉ Set.range pole) {Q₀ : ℕ → ℂ[X]}
    (hQ : ∀ k, IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v) (c (N k)) (Q₀ k))
    {E : Set ℂ} (hE : IsCompact E) (hE₀ : volume E ≠ 0) :
    IsProbabilityMeasure ((volume E)⁻¹ • volume.restrict E) ∧
      TendstoInMeasure ((volume E)⁻¹ • volume.restrict E)
        (fun k μ ↦ rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) μ)
        atTop (meromorphicPoleMap pole v) := by
  refine Complex.tendstoInMeasure_probability_of_tendsto_logCapacity_zero hE.isBounded hE₀
    (fun k ↦ aestronglyMeasurable_rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) E)
    (aestronglyMeasurable_meromorphicPoleMap hpole horth hv E) fun _ hε ↦ ?_
  exact (tendsto_logCapacity_error_variable_degree hpole horth hv hK hΞ_card hΞ_sub
    hΞ_avoid hN_tend hNS hU hμ₀ hQ hE hε).congr fun _ ↦ by
    congr 1; ext μ; simp [dist_eq_norm, norm_sub_rev]

/-- **Frequent-error curve exclusion**: no continuous curve `γ : ℝ → ℂ` on `[a, b]` (`a ≤ b`) with
distinct endpoints `γ a ≠ γ b` is contained in `{μ ∈ E | ε ≤ ‖u μ - r_k μ‖}` for infinitely many
`k`. -/
theorem not_frequently_curve_subset_error_variable_degree
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2) {K : Set ℂ} (hK : IsBounded K)
    {Ξ : ℕ → Finset ℂ} {S N : ℕ → ℕ}
    (hΞ_card : ∀ k, (Ξ k).card = S k) (hΞ_sub : ∀ k, (Ξ k : Set ℂ) ⊆ K)
    (hΞ_avoid : ∀ k, ∀ μ' ∈ Ξ k, μ' ∉ Set.range pole)
    (hN_tend : Tendsto N atTop atTop) (hNS : ∀ k, N k < S k)
    {c : (n : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ n)}
    {μ₀ : ℂ} {R c₀ C₀ : ℝ} (hU : HasUniformRootBoundsAt c μ₀ R c₀ C₀)
    (hμ₀ : μ₀ ∉ Set.range pole) {Q₀ : ℕ → ℂ[X]}
    (hQ : ∀ k, IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v) (c (N k)) (Q₀ k))
    {E : Set ℂ} (hE : IsCompact E) {ε : ℝ} (hε : 0 < ε)
    {a b : ℝ} {γ : ℝ → ℂ} (hab : a ≤ b) (hγ : ContinuousOn γ (Set.Icc a b))
    (hne : γ a ≠ γ b) :
    ¬ ∃ᶠ k in atTop, γ '' Set.Icc a b ⊆
      {μ ∈ E | ε ≤ ‖meromorphicPoleMap pole v μ -
        rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) μ‖} :=
  Complex.not_frequently_curve_subset_of_tendsto_logCapacity_zero hab hγ hne
    (Eventually.of_forall fun _ ↦ hE.isBounded.subset fun _ hμ ↦ hμ.1)
    (tendsto_logCapacity_error_variable_degree hpole horth hv hK hΞ_card hΞ_sub
      hΞ_avoid hN_tend hNS hU hμ₀ hQ hE hε)

/-- **Tail-intersection curve exclusion**: no continuous curve `γ : ℝ → ℂ` on `[a, b]` (`a ≤ b`)
with distinct endpoints `γ a ≠ γ b` is contained in any tail intersection
`⋂ k ≥ l, {μ ∈ E | ε ≤ ‖u μ - r_k μ‖}`. -/
theorem not_curve_subset_biInter_error_variable_degree
    {pole : ℕ → ℂ} (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2) {K : Set ℂ} (hK : IsBounded K)
    {Ξ : ℕ → Finset ℂ} {S N : ℕ → ℕ}
    (hΞ_card : ∀ k, (Ξ k).card = S k) (hΞ_sub : ∀ k, (Ξ k : Set ℂ) ⊆ K)
    (hΞ_avoid : ∀ k, ∀ μ' ∈ Ξ k, μ' ∉ Set.range pole)
    (hN_tend : Tendsto N atTop atTop) (hNS : ∀ k, N k < S k)
    {c : (n : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ n)}
    {μ₀ : ℂ} {R c₀ C₀ : ℝ} (hU : HasUniformRootBoundsAt c μ₀ R c₀ C₀)
    (hμ₀ : μ₀ ∉ Set.range pole) {Q₀ : ℕ → ℂ[X]}
    (hQ : ∀ k, IsMinimalDenom (Ξ k) (meromorphicPoleMap pole v) (c (N k)) (Q₀ k))
    {E : Set ℂ} (hE : IsCompact E) {ε : ℝ} (hε : 0 < ε)
    {a b : ℝ} {γ : ℝ → ℂ} (hab : a ≤ b) (hγ : ContinuousOn γ (Set.Icc a b))
    (hne : γ a ≠ γ b) (l : ℕ) :
    ¬ (γ '' Set.Icc a b ⊆ ⋂ k ≥ l,
      {μ ∈ E | ε ≤ ‖meromorphicPoleMap pole v μ -
        rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) μ‖}) :=
  Complex.not_curve_subset_biInter_of_tendsto_logCapacity_zero
    (A := fun k ↦ {μ ∈ E | ε ≤ ‖meromorphicPoleMap pole v μ -
      rationalInterpolant (Ξ k) (meromorphicPoleMap pole v) (Q₀ k) μ‖})
    hab hγ hne
    (Eventually.of_forall fun _ ↦ hE.isBounded.subset fun _ hμ ↦ hμ.1)
    (tendsto_logCapacity_error_variable_degree hpole horth hv hK hΞ_card hΞ_sub
      hΞ_avoid hN_tend hNS hU hμ₀ hQ hE hε) l

end MeasureAndCurveCorollaries

end Papers.arxiv_1905_12954
