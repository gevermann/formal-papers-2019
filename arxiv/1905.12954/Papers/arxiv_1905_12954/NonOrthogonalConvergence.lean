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

public import Papers.arxiv_1905_12954.NodalPotentials
public import Papers.arxiv_1905_12954.MinimalRationalInterpolant

/-!
# Convergence of Fixed-Degree Minimal Rational Interpolants with Non-Orthogonal Residues

Formalizes Section 3.4 of Davide Pradovera, *Interpolatory rational model order reduction of
parametric problems lacking uniform inf-sup stability* (`arXiv:1905.12954v2`), extending the
fixed-degree pole and approximation error convergence theory from pairwise-orthogonal Hilbert-space
residues to general norm-summable (not necessarily orthogonal) residues in arbitrary complex Banach
spaces.

## Mathematical summary

1. **Double-series Gram identity and $\ell^1$ optimal target bounds**:
   - `ofReal_targetFunctional_sq_meromorphicPoleMap`: exact double-series Gram expansion
     of `(targetFunctional Ξ (meromorphicPoleMap pole v) Q) ^ 2` in any complete complex inner
     product space.
   - `targetFunctional_minimalDenom_le_of_finset_of_summable_norm`,
     `targetFunctional_minimalDenom_le_of_finset_bound_of_summable_norm`: finite-set
     $\ell^1$ tail upper bounds on `targetFunctional Ξ u Q₀` valid in any complex Banach space.
   - `targetFunctional_minimalDenom_eventually_le_of_summable_norm`,
     `exists_perm_targetFunctional_minimalDenom_eventually_le_of_summable_norm`,
     `exists_targetFunctional_minimalDenom_eventually_le_of_summable_norm`: asymptotic
     `Φ (pole N) ^ (-S)` bounds on `targetFunctional (Ξ S) u (Q₀ S)` under strict potential gap,
     tie-breaking pole permutation, and gap-free hypotheses.
2. **Pole convergence for non-orthogonal residues**:
   - `eval_div_norm_nodal_minimalDenom_eventually_le_of_summable_norm`: uniform
     `O((1 + ε) ^ S / Φ (pole N) ^ S)` bound on `‖(Q₀ S).eval (pole j)‖ / ‖ω_{Ξ_S}(pole j)‖`
     across `j : Fin N` via injectivity of the finite linear combination map on linearly
     independent first `N` residues.
   - `eval_minimalDenom_eventually_le_of_summable_norm`,
     `eval_minimalDenom_eventually_le_pow_four_of_summable_norm`: denominator evaluation
     decay at `pole j` (`j : Fin N`) with halved exponent `(Φ (pole j) / Φ (pole N)) ^ S` and
     both `(1 + ε) ^ (2 * S)` and `(1 + ε) ^ (4 * S)` slack factors.
   - `poles_minimalDenom_eventually_le_of_summable_norm`,
     `poles_minimalDenom_eventually_le_pow_four_of_summable_norm`: root convergence in
     both `minRootDist` and explicit root-enumeration form.
3. **Rational approximation error convergence**:
   - `error_minimalRationalInterpolant_eventually_le_of_summable_norm`,
     `error_minimalRationalInterpolant_eventually_le_pow_four_of_summable_norm`:
     uniform exponential error bound on any compact `E ⊆ ℂ` disjoint from `Set.range pole`
     with rate `(Φ μ / Φ (pole N)) ^ S`.
   - `tendstoUniformlyOn_minimalRationalInterpolant_of_summable_norm`: uniform
     convergence on compact `E ⊆ {μ | Φ μ < Φ (pole N)} \ Set.range pole`.
   - `fejer_poles_minimalDenom_eventually_le_of_summable_norm`,
     `fejer_error_minimalRationalInterpolant_eventually_le_of_summable_norm`,
     `fejer_error_minimalRationalInterpolant_on_domain_of_summable_norm`: Fejér-point
     specializations for admissible compact planar domains `K`.

## Main declarations

- `ofReal_targetFunctional_sq_meromorphicPoleMap`
- `targetFunctional_minimalDenom_le_of_finset_of_summable_norm`
- `targetFunctional_minimalDenom_le_of_finset_bound_of_summable_norm`
- `targetFunctional_minimalDenom_eventually_le_of_summable_norm`
- `exists_perm_targetFunctional_minimalDenom_eventually_le_of_summable_norm`
- `exists_targetFunctional_minimalDenom_eventually_le_of_summable_norm`
- `eval_div_norm_nodal_minimalDenom_eventually_le_of_summable_norm`
- `eval_minimalDenom_eventually_le_of_summable_norm`
- `eval_minimalDenom_eventually_le_pow_four_of_summable_norm`
- `poles_minimalDenom_eventually_le_of_summable_norm`
- `poles_minimalDenom_eventually_le_pow_four_of_summable_norm`
- `error_minimalRationalInterpolant_eventually_le_of_summable_norm`
- `error_minimalRationalInterpolant_eventually_le_pow_four_of_summable_norm`
- `tendstoUniformlyOn_minimalRationalInterpolant_of_summable_norm`
- `fejer_poles_minimalDenom_eventually_le_of_summable_norm`
- `fejer_error_minimalRationalInterpolant_eventually_le_of_summable_norm`
- `fejer_error_minimalRationalInterpolant_on_domain_of_summable_norm`

## Source correspondence

- `RMOR.tex` (`\label{lem:optimal_j_no}`, lines 543–565):
  `ofReal_targetFunctional_sq_meromorphicPoleMap`,
  `targetFunctional_minimalDenom_le_of_finset_of_summable_norm`,
  `targetFunctional_minimalDenom_le_of_finset_bound_of_summable_norm`,
  `targetFunctional_minimalDenom_eventually_le_of_summable_norm`,
  `exists_perm_targetFunctional_minimalDenom_eventually_le_of_summable_norm`,
  `exists_targetFunctional_minimalDenom_eventually_le_of_summable_norm`.
- `RMOR.tex` (`\label{th:poles_N_no}`, lines 568–586):
  `eval_div_norm_nodal_minimalDenom_eventually_le_of_summable_norm`,
  `eval_minimalDenom_eventually_le_of_summable_norm`,
  `eval_minimalDenom_eventually_le_pow_four_of_summable_norm`,
  `poles_minimalDenom_eventually_le_of_summable_norm`,
  `poles_minimalDenom_eventually_le_pow_four_of_summable_norm`,
  `fejer_poles_minimalDenom_eventually_le_of_summable_norm`.
- `RMOR.tex` (`\label{th:error_N_no}`, lines 588–598):
  `error_minimalRationalInterpolant_eventually_le_of_summable_norm`,
  `error_minimalRationalInterpolant_eventually_le_pow_four_of_summable_norm`,
  `tendstoUniformlyOn_minimalRationalInterpolant_of_summable_norm`,
  `fejer_error_minimalRationalInterpolant_eventually_le_of_summable_norm`,
  `fejer_error_minimalRationalInterpolant_on_domain_of_summable_norm`.

## Formalization notes

- **Discrepancy 1 (linear independence of first `N` residues)**: Theorem 13
  (`\label{th:poles_N_no}`) and Theorem 14 (`\label{th:error_N_no}`) omit linear independence of
  the first `N` residues `v 0, ..., v (N - 1)`. If those residues are linearly dependent (e.g.,
  collinear nonzero residues), the target functional cannot distinguish the corresponding poles;
  we include the sharp hypothesis `LinearIndependent ℂ (fun j : Fin N ↦ v j.1)`.
- **Discrepancy 2 (strict potential separation at cutoff `N`)**: Root localization in Theorem 13
  (`\label{th:poles_N_no}`) and uniform denominator lower bounds in Theorem 14
  (`\label{th:error_N_no}`) require the `N`-th pole to be strictly separated in potential from the
  `(N + 1)`-st pole (`∀ j : Fin N, Φ (pole j.1) < Φ (pole N)`), so that
  `‖(Q₀ S).eval (pole j.1)‖ → 0` for all `j : Fin N`; otherwise
  `(Φ (pole j.1) / Φ (pole N)) ^ S = 1` and roots need not converge.
-/

public section

namespace Papers.arxiv_1905_12954

open Filter Topology Polynomial
open scoped ENNReal InnerProductSpace Real

/-! ### 1. Non-orthogonal target functional Gram identity and $\ell^1$ bounds -/

section OptimalTargetFunctional

/-- Double-series Gram identity for `(targetFunctional Ξ (meromorphicPoleMap pole v) Q) ^ 2` under
norm-summable (not necessarily orthogonal) residues in a complete complex inner product space. -/
theorem ofReal_targetFunctional_sq_meromorphicPoleMap {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {pole : ι → ℂ}
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {v : ι → V}
    (hv : Summable fun i ↦ ‖v i‖) {Ξ : Finset ℂ} (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole)
    {N : ℕ} {Q : ℂ[X]} (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    ((targetFunctional Ξ (meromorphicPoleMap pole v) Q ^ 2 : ℝ) : ℂ) =
      ∑' i : ι, ∑' j : ι,
        (⟪v j, v i⟫_ℂ /
          ((Lagrange.nodal Ξ id).eval (pole i) *
            starRingEnd ℂ ((Lagrange.nodal Ξ id).eval (pole j)))) *
          Q.eval (pole i) * starRingEnd ℂ (Q.eval (pole j)) := by
  rw [targetFunctional_eq_norm_moduleDividedDiff]
  exact ofReal_norm_moduleDividedDiff_meromorphicPoleMap_sq hpole hv hΞ hQ hN

private lemma prod_X_sub_C_mem_degreeLE {ι : Type*} (Λ₀ : Finset ι) (pole : ι → ℂ) {N : ℕ}
    (hcard : Λ₀.card ≤ N) :
    (∏ i ∈ Λ₀, (X - C (pole i))) ∈ Polynomial.degreeLE ℂ N := by
  rw [Polynomial.mem_degreeLE]
  have hdeg : (∏ i ∈ Λ₀, (X - C (pole i))).degree = (Λ₀.card : WithBot ℕ) := by
    rw [Polynomial.degree_prod]
    simp [Polynomial.degree_X_sub_C]
  rw [hdeg]
  exact WithBot.coe_le_coe.mpr hcard

private lemma prod_X_sub_C_ne_zero {ι : Type*} (Λ₀ : Finset ι) (pole : ι → ℂ) :
    (∏ i ∈ Λ₀, (X - C (pole i))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact Polynomial.X_sub_C_ne_zero (pole i)

private lemma eval_prod_X_sub_C_eq_zero_of_mem {ι : Type*} {Λ₀ : Finset ι} {pole : ι → ℂ}
    {i : ι} (hi : i ∈ Λ₀) :
    (∏ j ∈ Λ₀, (X - C (pole j))).eval (pole i) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

/-- Finite-set $\ell^1$ upper bound on `targetFunctional Ξ (meromorphicPoleMap pole v) Q₀` in any
complex Banach space: for any `Λ₀ : Finset ι` with `Λ₀.card ≤ N` and any `B ≥ 0` uniformly bounding
`‖ω_{Λ₀}(pole i)‖ / ‖ω_Ξ(pole i)‖` on `i ∉ Λ₀`, a minimal denominator `Q₀` satisfies
`targetFunctional Ξ u Q₀ ≤ ((∑' i : {i // i ∉ Λ₀}, ‖v i.1‖) / degreeLENorm c ω_{Λ₀}) * B`. -/
theorem targetFunctional_minimalDenom_le_of_finset_bound_of_summable_norm {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {pole : ι → ℂ}
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {v : ι → V}
    (hv : Summable fun i ↦ ‖v i‖) {Ξ : Finset ℂ} (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole)
    {N : ℕ} (hN : N < Ξ.card) (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N))
    {Q₀ : ℂ[X]} (hmin : IsMinimalDenom Ξ (meromorphicPoleMap pole v) c Q₀)
    (Λ₀ : Finset ι) (hcard : Λ₀.card ≤ N) {B : ℝ}
    (hbound : ∀ i : ι, i ∉ Λ₀ →
      ‖(∏ j ∈ Λ₀, (X - C (pole j))).eval (pole i)‖ /
        ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ≤ B) :
    targetFunctional Ξ (meromorphicPoleMap pole v) Q₀ ≤
      ((∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖) /
        degreeLENorm c (∏ j ∈ Λ₀, (X - C (pole j)))) * B := by
  set P : ℂ[X] := ∏ j ∈ Λ₀, (X - C (pole j))
  have hP_mem : P ∈ Polynomial.degreeLE ℂ N := prod_X_sub_C_mem_degreeLE Λ₀ pole hcard
  have hP_ne : P ≠ 0 := prod_X_sub_C_ne_zero Λ₀ pole
  have hP_norm_pos : 0 < degreeLENorm c P :=
    (degreeLENorm_pos_iff c hP_mem).mpr hP_ne
  have hopt : targetFunctional Ξ (meromorphicPoleMap pole v) Q₀ * degreeLENorm c P ≤
      targetFunctional Ξ (meromorphicPoleMap pole v) P :=
    hmin.targetFunctional_mul_degreeLENorm_le hP_mem
  have htail_sum : Summable fun i : {i : ι // i ∉ Λ₀} ↦ ‖v i.1‖ :=
    hv.subtype (fun i : ι ↦ i ∉ Λ₀)
  have hfull_sum : Summable fun i : ι ↦
      ‖v i‖ * (‖P.eval (pole i)‖ / ‖(Lagrange.nodal Ξ id).eval (pole i)‖) :=
    summable_norm_dividedDiffTerm_of_summable_norm hpole hv hP_mem hN
  have htsum_eq :
      (∑' i : ι, ‖v i‖ * (‖P.eval (pole i)‖ / ‖(Lagrange.nodal Ξ id).eval (pole i)‖)) =
        ∑' i : {i : ι // i ∉ Λ₀},
          ‖v i.1‖ * (‖P.eval (pole i.1)‖ / ‖(Lagrange.nodal Ξ id).eval (pole i.1)‖) := by
    refine (tsum_subtype_eq_of_support_subset (s := {i : ι | i ∉ Λ₀}) ?_).symm
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    intro hi_mem
    apply hi
    rw [eval_prod_X_sub_C_eq_zero_of_mem hi_mem, norm_zero, zero_div, mul_zero]
  have hP_le : targetFunctional Ξ (meromorphicPoleMap pole v) P ≤
      (∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖) * B := by
    rw [targetFunctional_eq_norm_moduleDividedDiff]
    refine (norm_moduleDividedDiff_meromorphicPoleMap_le hpole hv hΞ hP_mem hN).trans ?_
    rw [htsum_eq, ← tsum_mul_right]
    exact (hfull_sum.subtype (fun i : ι ↦ i ∉ Λ₀)).tsum_le_tsum
      (fun i ↦ mul_le_mul_of_nonneg_left (hbound i.1 i.2) (norm_nonneg _))
      (htail_sum.mul_right B)
  have hcomb : targetFunctional Ξ (meromorphicPoleMap pole v) Q₀ * degreeLENorm c P ≤
      (∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖) * B := hopt.trans hP_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hP_norm_pos]
  exact hcomb

/-- Finite-set supremum $\ell^1$ bound on `targetFunctional Ξ (meromorphicPoleMap pole v) Q₀` in
any complex Banach space: for any `Λ₀ : Finset ι` with `Λ₀.card ≤ N`,
`targetFunctional Ξ u Q₀ ≤ ((∑' i : {i // i ∉ Λ₀}, ‖v i.1‖) / degreeLENorm c ω_{Λ₀}) *
sSup ((fun i ↦ ‖ω_{Λ₀}(pole i)‖ / ‖ω_Ξ(pole i)‖) '' {i | i ∉ Λ₀})`. -/
theorem targetFunctional_minimalDenom_le_of_finset_of_summable_norm {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {pole : ι → ℂ}
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {v : ι → V}
    (hv : Summable fun i ↦ ‖v i‖) {Ξ : Finset ℂ} (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole)
    {N : ℕ} (hN : N < Ξ.card) (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N))
    {Q₀ : ℂ[X]} (hmin : IsMinimalDenom Ξ (meromorphicPoleMap pole v) c Q₀)
    (Λ₀ : Finset ι) (hcard : Λ₀.card ≤ N) :
    targetFunctional Ξ (meromorphicPoleMap pole v) Q₀ ≤
      ((∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖) /
        degreeLENorm c (∏ j ∈ Λ₀, (X - C (pole j)))) *
      sSup ((fun i : ι ↦
        ‖(∏ j ∈ Λ₀, (X - C (pole j))).eval (pole i)‖ /
          ‖(Lagrange.nodal Ξ id).eval (pole i)‖) '' {i : ι | i ∉ Λ₀}) := by
  set P : ℂ[X] := ∏ j ∈ Λ₀, (X - C (pole j))
  have hP_mem : P ∈ Polynomial.degreeLE ℂ N := prod_X_sub_C_mem_degreeLE Λ₀ pole hcard
  obtain ⟨M, -, hM⟩ := exists_norm_eval_div_nodal_le hpole hP_mem hN
  have hbdd : BddAbove ((fun i : ι ↦
      ‖P.eval (pole i)‖ / ‖(Lagrange.nodal Ξ id).eval (pole i)‖) '' {i : ι | i ∉ Λ₀}) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, -, rfl⟩
    simpa only [norm_div] using hM i
  exact targetFunctional_minimalDenom_le_of_finset_bound_of_summable_norm hpole hv hΞ hN c hmin
    Λ₀ hcard fun i hi ↦ le_csSup hbdd ⟨i, hi, rfl⟩

private lemma prod_fin_eq_prod_range (pole : ℕ → ℂ) (N : ℕ) :
    (∏ j : Fin N, (X - C (pole j.1))) = ∏ j ∈ Finset.range N, (X - C (pole j)) :=
  Fin.prod_univ_eq_prod_range (fun j ↦ X - C (pole j)) N

private lemma tsum_subtype_notMem_range_eq (f : ℕ → ℝ) (N : ℕ) :
    (∑' i : {i : ℕ // i ∉ Finset.range N}, f i.1) = ∑' n : {n : ℕ // N ≤ n}, f n.1 := by
  refine Equiv.tsum_eq (Equiv.subtypeEquivRight fun n ↦ ?_) (fun n : {n : ℕ // N ≤ n} ↦ f n.1)
  simp [Finset.mem_range]

/-- Asymptotic $\ell^1$ target functional bound under a strict potential gap
`Φ (pole N) < Φ (pole (N + 1))` (0-indexed: `pole N` is the `(N + 1)`-st pole) in any complex
Banach space. -/
theorem targetFunctional_minimalDenom_eventually_le_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Φ (pole n)) {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) (hgap : Φ (pole N) < Φ (pole (N + 1)))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop,
      targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ≤
        (1 + ε) ^ S *
          ((∑' n : {n : ℕ // N ≤ n}, ‖v n.1‖) /
            degreeLENorm c (∏ j : Fin N, (X - C (pole j.1)))) *
          ((∏ j : Fin N, ‖pole N - pole j.1‖) / (Φ (pole N)) ^ S) := by
  have hpole_cof : Tendsto (fun n ↦ ‖pole n‖) cofinite atTop := by
    rwa [Nat.cofinite_eq_atTop]
  have hΦ_pos := hpot.2.2.2.1
  have hΞ_card := hpot.2.2.1
  have hprod_eval :
      ‖(∏ j : Fin N, (X - C (pole j.1))).eval (pole N)‖ =
        ∏ j : Fin N, ‖pole N - pole j.1‖ := by
    rw [Polynomial.eval_prod, norm_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  filter_upwards [eventually_ge_atTop (N + 1), hmin,
    hpot.eventually_prod_sub_div_norm_nodal_le_of_lt hpole_inj hpole hmono hN_pot hgap hε]
    with S hS hminS htail
  have hS1 : 1 ≤ S := by omega
  have hN_lt : N < (Ξ S).card := by rw [(hΞ_card S hS1).1]; omega
  have hfin := targetFunctional_minimalDenom_le_of_finset_bound_of_summable_norm hpole_cof hv
    (hΞ S hS1) hN_lt c hminS (Finset.range N) (by simp) fun i hi ↦ by
      have hiN : N ≤ i := by simpa [Finset.mem_range] using hi
      simpa only [← prod_fin_eq_prod_range pole N] using htail i hiN
  rw [← prod_fin_eq_prod_range pole N, tsum_subtype_notMem_range_eq (fun n ↦ ‖v n‖) N] at hfin
  refine hfin.trans_eq ?_
  rw [hprod_eval]
  ring

/-- Tie-broken asymptotic $\ell^1$ target functional bound without a strict gap at `N`: there
exists a permutation `σ : Equiv.Perm ℕ` fixing all `j < N` and preserving `Φ ∘ pole` pointwise
(hence keeping `Φ ∘ pole ∘ σ` monotone) for which the sharp `∏ j : Fin N, ‖pole (σ N) - pole j‖`
bound holds in any complex Banach space. -/
theorem exists_perm_targetFunctional_minimalDenom_eventually_le_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Φ (pole n)) {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ σ : Equiv.Perm ℕ, (∀ j < N, σ j = j) ∧ (∀ k, Φ (pole (σ k)) = Φ (pole k)) ∧
      Monotone (fun k ↦ Φ (pole (σ k))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop,
        targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ≤
          (1 + ε) ^ S *
            ((∑' n : {n : ℕ // N ≤ n}, ‖v (σ n.1)‖) /
              degreeLENorm c (∏ j : Fin N, (X - C (pole (σ j.1))))) *
            ((∏ j : Fin N, ‖pole (σ N) - pole (σ j.1)‖) / (Φ (pole (σ N))) ^ S) := by
  classical
  set P : ℂ[X] := ∏ j : Fin N, (X - C (pole j.1))
  have hΦ_tend : Tendsto (fun k ↦ Φ (pole k)) atTop atTop := hpot.tendsto_poles_atTop hpole
  obtain ⟨σ, hσ_fix, hσ_phi, hσ_max⟩ :=
    exists_perm_tiebreak_at hΦ_tend N (fun k ↦ ‖P.eval (pole k)‖)
  have hmono' : Monotone (fun k ↦ Φ (pole (σ k))) := fun a b hab ↦ by
    dsimp only
    rw [hσ_phi a, hσ_phi b]
    exact hmono hab
  have hpole'_inj : Function.Injective (pole ∘ σ) := hpole_inj.comp σ.injective
  have hpole'_cof : Tendsto (fun k ↦ ‖(pole ∘ σ) k‖) cofinite atTop := by
    have h1 : Tendsto (fun k ↦ ‖pole k‖) cofinite atTop := by rwa [Nat.cofinite_eq_atTop]
    exact h1.comp σ.injective.tendsto_cofinite
  have hpole' : Tendsto (fun k ↦ ‖(pole ∘ σ) k‖) atTop atTop := by
    rwa [← Nat.cofinite_eq_atTop]
  have hv' : Summable (fun k ↦ ‖(v ∘ σ) k‖) := (Equiv.summable_iff σ).mpr hv
  have hmap_eq : meromorphicPoleMap (pole ∘ σ) (v ∘ σ) = meromorphicPoleMap pole v := by
    ext μ; exact meromorphicPoleMap_comp_equiv σ pole v μ
  have hΞ' : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range (pole ∘ σ) := by
    intro S hS μ' hμ' ⟨k, hk⟩
    exact hΞ S hS μ' hμ' ⟨σ k, hk⟩
  have hP_eq : (∏ j : Fin N, (X - C ((pole ∘ σ) j.1))) = P :=
    Finset.prod_congr rfl fun j _ ↦ by simp [hσ_fix j.1 j.isLt]
  have hΦ'_tend : Tendsto (fun k ↦ Φ ((pole ∘ σ) k)) atTop atTop :=
    hpot.tendsto_poles_atTop hpole'
  have hex_gt : ∃ ν : ℕ, Φ ((pole ∘ σ) N) < Φ ((pole ∘ σ) (N + ν)) := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (hΦ'_tend.eventually (eventually_gt_atTop (Φ ((pole ∘ σ) N))))
    exact ⟨max M N - N, hM (N + (max M N - N)) (by omega)⟩
  let ν : ℕ := Nat.find hex_gt
  have hgap : Φ ((pole ∘ σ) N) < Φ ((pole ∘ σ) (N + ν)) := Nat.find_spec hex_gt
  have htie : ∀ m : ℕ, N ≤ m → m < N + ν →
      ‖(∏ j : Fin N, (X - C ((pole ∘ σ) j.1))).eval ((pole ∘ σ) m)‖ ≤
        ‖(∏ j : Fin N, (X - C ((pole ∘ σ) j.1))).eval ((pole ∘ σ) N)‖ := by
    intro m hm1 hm2
    rw [hP_eq]
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt
    · exact le_rfl
    · have hnot_lt : ¬ Φ ((pole ∘ σ) N) < Φ ((pole ∘ σ) (N + (m - N))) :=
        Nat.find_min hex_gt (by omega)
      rw [Nat.add_sub_of_le hm1] at hnot_lt
      have hfeq : Φ (pole (σ m)) = Φ (pole (σ N)) :=
        le_antisymm (le_of_not_gt hnot_lt) (hmono' hm1)
      exact hσ_max m hm_gt hfeq
  have hN_pot' : sSup (Φ '' K) < Φ ((pole ∘ σ) N) := by
    simpa only [Function.comp_apply, hσ_phi N] using hN_pot
  have hΦ_pos := hpot.2.2.2.1
  have hΞ_card := hpot.2.2.1
  have hprod_eval :
      ‖(∏ j : Fin N, (X - C ((pole ∘ σ) j.1))).eval ((pole ∘ σ) N)‖ =
        ∏ j : Fin N, ‖pole (σ N) - pole (σ j.1)‖ := by
    rw [Polynomial.eval_prod, norm_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  refine ⟨σ, hσ_fix, hσ_phi, hmono', fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (N + 1), hmin,
    hpot.eventually_prod_sub_div_norm_nodal_le hpole'_inj hpole' hmono' hN_pot' hgap htie hε]
    with S hS hminS htail
  have hS1 : 1 ≤ S := by omega
  have hN_lt : N < (Ξ S).card := by rw [(hΞ_card S hS1).1]; omega
  have hminS' : IsMinimalDenom (Ξ S) (meromorphicPoleMap (pole ∘ σ) (v ∘ σ)) c (Q₀ S) := by
    rwa [hmap_eq]
  have hfin := targetFunctional_minimalDenom_le_of_finset_bound_of_summable_norm hpole'_cof hv'
    (hΞ' S hS1) hN_lt c hminS' (Finset.range N) (by simp) fun i hi ↦ by
      have hiN : N ≤ i := by simpa [Finset.mem_range] using hi
      simpa only [← prod_fin_eq_prod_range (pole ∘ σ) N] using htail i hiN
  rw [hmap_eq, ← prod_fin_eq_prod_range (pole ∘ σ) N,
    tsum_subtype_notMem_range_eq (fun n ↦ ‖(v ∘ σ) n‖) N] at hfin
  refine hfin.trans_eq ?_
  rw [hprod_eval]
  dsimp only [Function.comp_apply]
  ring

/-- Gap-free asymptotic $\ell^1$ target functional bound in any complex Banach space: requiring
only `sSup (Φ '' K) < Φ (pole N)` and `Monotone (Φ ∘ pole)` (with no gap assumption between
`pole N` and `pole (N + 1)`), there exists `C ≥ 0` independent of `S` and `ε` such that
eventually `targetFunctional (Ξ S) u (Q₀ S) ≤ C * (1 + ε) ^ S / Φ (pole N) ^ S`. -/
theorem exists_targetFunctional_minimalDenom_eventually_le_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Φ (pole n)) {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop,
      targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ≤
        C * (1 + ε) ^ S / (Φ (pole N)) ^ S := by
  have hpole_cof : Tendsto (fun n ↦ ‖pole n‖) cofinite atTop := by
    rwa [Nat.cofinite_eq_atTop]
  set P : ℂ[X] := ∏ j ∈ Finset.range N, (X - C (pole j))
  have hP_mem : P ∈ Polynomial.degreeLE ℂ N := prod_X_sub_C_mem_degreeLE _ pole (by simp)
  have hP_ne : P ≠ 0 := prod_X_sub_C_ne_zero _ pole
  have hP_norm_pos : 0 < degreeLENorm c P :=
    (degreeLENorm_pos_iff c hP_mem).mpr hP_ne
  obtain ⟨C_P, hCP_nn, hCP⟩ :=
    hpot.exists_eventually_eval_div_norm_nodal_le hpole hmono hN_pot hP_mem
  have htail_nn : 0 ≤ ∑' i : {i : ℕ // i ∉ Finset.range N}, ‖v i.1‖ :=
    tsum_nonneg fun _ ↦ norm_nonneg _
  have hΦ_pos := hpot.2.2.2.1
  have hΞ_card := hpot.2.2.1
  refine ⟨((∑' i : {i : ℕ // i ∉ Finset.range N}, ‖v i.1‖) / degreeLENorm c P) * C_P,
    by positivity, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (N + 1), hmin, hCP ε hε] with S hS hminS htail
  have hS1 : 1 ≤ S := by omega
  have hN_lt : N < (Ξ S).card := by rw [(hΞ_card S hS1).1]; omega
  have hfin := targetFunctional_minimalDenom_le_of_finset_bound_of_summable_norm hpole_cof hv
    (hΞ S hS1) hN_lt c hminS (Finset.range N) (by simp) fun i hi ↦ by
      have hiN : N ≤ i := by simpa [Finset.mem_range] using hi
      exact htail i hiN
  refine hfin.trans_eq ?_
  ring

end OptimalTargetFunctional

/-! ### 2. Pole convergence for non-orthogonal residues -/

section PoleConvergence

private lemma exists_pos_mul_le_norm_sum_of_linearIndependent {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {N : ℕ} {w : Fin N → V}
    (hlin : LinearIndependent ℂ w) :
    ∃ c_V : ℝ, 0 < c_V ∧ ∀ (α : Fin N → ℂ) (j : Fin N),
      c_V * ‖α j‖ ≤ ‖∑ i : Fin N, α i • w i‖ := by
  let T : (Fin N → ℂ) →ₗ[ℂ] V :=
    { toFun := fun α ↦ ∑ i : Fin N, α i • w i
      map_add' := fun α β ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r α ↦ by simp [Finset.smul_sum, smul_smul] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    exact funext (Fintype.linearIndependent_iff.mp hlin α hα)
  have hT_cont : Continuous T := T.continuous_of_finiteDimensional
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨1, one_pos, fun _ j ↦ Fin.elim0 j⟩
  · have hsp_ne : (Metric.sphere (0 : Fin N → ℂ) 1).Nonempty := by
      refine ⟨fun _ ↦ 1, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
      have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
      simp [Finset.sup_const hne]
    have hsp_comp : IsCompact (Metric.sphere (0 : Fin N → ℂ) 1) := isCompact_sphere 0 1
    obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := hsp_comp.exists_isMinOn hsp_ne hT_cont.norm.continuousOn
    have hα₀_norm : ‖α₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hα₀_mem
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hα₀_norm; exact zero_ne_one hα₀_norm
    have hc_pos : 0 < ‖T α₀‖ := norm_pos_iff.mpr fun h0 ↦ hα₀_ne (hT_inj (by simpa using h0))
    refine ⟨‖T α₀‖, hc_pos, fun α j ↦ ?_⟩
    rcases eq_or_ne α 0 with rfl | hα_ne
    · simp
    · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
      let β : Fin N → ℂ := ((‖α‖⁻¹ : ℝ) : ℂ) • α
      have hβ_mem : β ∈ Metric.sphere (0 : Fin N → ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        dsimp only [β]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le),
          inv_mul_cancel₀ hα_pos.ne']
      have hmin : ‖T α₀‖ ≤ ‖T β‖ := hα₀_min hβ_mem
      have hTβ : ‖T β‖ = ‖α‖⁻¹ * ‖T α‖ := by
        dsimp only [β]
        rw [map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
      rw [hTβ] at hmin
      have hnorm_le : ‖T α₀‖ * ‖α‖ ≤ ‖T α‖ := (le_inv_mul_iff₀' hα_pos).mp hmin
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm α j) hc_pos.le).trans hnorm_le

private lemma exists_pos_norm_eval_le_of_degreeLENorm_eq_one {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : ℂ[X], Q ∈ Polynomial.degreeLE ℂ N →
      degreeLENorm c Q = 1 → ∀ z : ℂ, ‖Q.eval z‖ ≤ B * (1 + ‖z‖) ^ N := by
  obtain ⟨m, hm_pos, M, hM_pos, hequiv⟩ :=
    exists_pos_equiv_degreeLENorm c (monomialInnerCore 0 N)
  refine ⟨((N + 1 : ℕ) : ℝ) * M, by positivity, fun Q hQ hnorm z ↦ ?_⟩
  have hl2_le : Q.l2Norm ≤ M := by
    have h1 := (hequiv Q).2
    rw [degreeLENorm_monomialInnerCore_zero_of_mem hQ, hnorm, mul_one] at h1
    exact h1
  have hdeg : Q.natDegree < N + 1 := by
    by_cases hQ0 : Q = 0
    · subst hQ0; simp
    · exact Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hQ))
  rw [Polynomial.eval_eq_sum_range' hdeg]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range (N + 1), ‖Q.coeff k * z ^ k‖
      ≤ ∑ _k ∈ Finset.range (N + 1), M * (1 + ‖z‖) ^ N := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [norm_mul, norm_pow]
        have hcoeff : ‖Q.coeff k‖ ≤ M := (Q.norm_coeff_le_l2Norm k).trans hl2_le
        have hpow : ‖z‖ ^ k ≤ (1 + ‖z‖) ^ N :=
          (pow_le_pow_left₀ (norm_nonneg z) (by linarith) k).trans
            (pow_le_pow_right₀ (by linarith [norm_nonneg z])
              (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
        exact mul_le_mul hcoeff hpow (pow_nonneg (norm_nonneg z) k) hM_pos.le
    _ = ((N + 1 : ℕ) : ℝ) * M * (1 + ‖z‖) ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

private lemma tsum_nat_split_fin {V : Type*} [NormedAddCommGroup V]
    {f : ℕ → V} (hf : Summable f) (N : ℕ) :
    (∑' n : ℕ, f n) = (∑ j : Fin N, f j.1) + ∑' n : {n : ℕ // N ≤ n}, f n.1 := by
  have hsplit := hf.sum_add_tsum_compl (s := Finset.range N)
  have h1 : (∑ n ∈ Finset.range N, f n) = ∑ j : Fin N, f j.1 :=
    (Fin.sum_univ_eq_sum_range f N).symm
  have h2 : (∑' n : ↑((Finset.range N : Set ℕ)ᶜ), f n.1) =
      ∑' n : {n : ℕ // N ≤ n}, f n.1 :=
    Equiv.tsum_eq (Equiv.subtypeEquivRight fun n ↦ by simp)
      (fun n : {n : ℕ // N ≤ n} ↦ f n.1)
  rw [← hsplit, h1, h2]

private lemma norm_tsum_subtype_le {α V : Type*} [NormedAddCommGroup V]
    {f : α → V} (hf : Summable fun a ↦ ‖f a‖) :
    ‖∑' a : α, f a‖ ≤ ∑' a : α, ‖f a‖ :=
  norm_tsum_le_tsum_norm hf

private lemma pow_two_le_pow_four_of_pos {ε : ℝ} (hε : 0 < ε) (S : ℕ) :
    (1 + ε) ^ (2 * S) ≤ (1 + ε) ^ (4 * S) :=
  pow_le_pow_right₀ (by linarith) (by omega)

/-- Uniform pole-weighted denominator ratio bound for non-orthogonal residues in any complex Banach
space: under linear independence of the first `N` residues `v 0, ..., v (N - 1)`, there exists
`C > 0` (independent of `S` and `ε`) such that eventually in `S`, for EVERY index `n : ℕ` (both
`n < N` and `n ≥ N`),
`‖(Q₀ S).eval (pole n)‖ / ‖ω_{Ξ_S}(pole n)‖ ≤ C * (1 + ε) ^ S / Φ (pole N) ^ S`. -/
theorem eval_div_norm_nodal_minimalDenom_eventually_le_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop) (hmono : Monotone fun n ↦ Φ (pole n))
    {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖) {N : ℕ}
    (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ n : ℕ,
      ‖(Q₀ S).eval (pole n)‖ / ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖ ≤
        C * (1 + ε) ^ S / (Φ (pole N)) ^ S := by
  have hpole_cof : Tendsto (fun n ↦ ‖pole n‖) cofinite atTop := by
    rwa [Nat.cofinite_eq_atTop]
  obtain ⟨c_V, hcV_pos, hcV⟩ := exists_pos_mul_le_norm_sum_of_linearIndependent hlin
  obtain ⟨B, hB_pos, hB⟩ := exists_pos_norm_eval_le_of_degreeLENorm_eq_one c
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    hpot.exists_eventually_eval_div_norm_nodal_le_of_bound hpole hmono hN_pot
  obtain ⟨C_j, hCj_nn, hCj⟩ :=
    exists_targetFunctional_minimalDenom_eventually_le_of_summable_norm hpot hpole hmono hv hN_pot
      hΞ c hmin
  set S_tail : ℝ := ∑' n : {n : ℕ // N ≤ n}, ‖v n.1‖
  have hStail_nn : 0 ≤ S_tail := tsum_nonneg fun _ ↦ norm_nonneg _
  set C_tail : ℝ := B * K₀
  have hCtail_nn : 0 ≤ C_tail := mul_nonneg hB_pos.le hK₀_nn
  set C_head : ℝ := (C_j + S_tail * C_tail) / c_V
  set C : ℝ := max (max C_head C_tail) 1
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΦ_pos := hpot.2.2.2.1
  have hΞ_card := hpot.2.2.1
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (N + 1), hmin, hK₀ ε hε, hCj ε hε]
    with S hS hminS htail_fn hJ_le
  have hS1 : 1 ≤ S := by omega
  have hN_lt : N < (Ξ S).card := by rw [(hΞ_card S hS1).1]; omega
  have hQ_mem : Q₀ S ∈ Polynomial.degreeLE ℂ N := hminS.mem_degreeLE
  have hQ_norm : degreeLENorm c (Q₀ S) = 1 := hminS.degreeLENorm_eq_one
  have htail_bound : ∀ n : ℕ, N ≤ n →
      ‖(Q₀ S).eval (pole n)‖ / ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖ ≤
        C_tail * (1 + ε) ^ S / (Φ (pole N)) ^ S := fun n hn ↦
    htail_fn B (Q₀ S) hB_pos.le (fun m _ ↦ hB (Q₀ S) hQ_mem hQ_norm (pole m)) n hn
  let f : ℕ → V := fun n ↦
    ((Q₀ S).eval (pole n) / (Lagrange.nodal (Ξ S) id).eval (pole n)) • v n
  have hf_sum : Summable f :=
    summable_dividedDiffTerm_of_summable_norm hpole_cof hv hQ_mem hN_lt
  have hD_eq : Lagrange.moduleDividedDiff (Ξ S) id
      (fun μ' ↦ (Q₀ S).eval μ' • meromorphicPoleMap pole v μ') = ∑' n : ℕ, f n :=
    moduleDividedDiff_meromorphicPoleMap_of_summable_norm hpole_cof hv (hΞ S hS1) hQ_mem hN_lt
  have hD_norm : ‖∑' n : ℕ, f n‖ ≤ C_j * (1 + ε) ^ S / (Φ (pole N)) ^ S := by
    rw [← hD_eq, ← targetFunctional_eq_norm_moduleDividedDiff]
    exact hJ_le
  have hf_norm_sum : Summable fun n : ℕ ↦ ‖f n‖ :=
    (summable_norm_dividedDiffTerm_of_summable_norm hpole_cof hv hQ_mem hN_lt).congr fun n ↦ by
      dsimp only [f]; rw [norm_smul, norm_div, mul_comm]
  have htail_norm : ‖∑' n : {n : ℕ // N ≤ n}, f n.1‖ ≤
      (S_tail * C_tail) * (1 + ε) ^ S / (Φ (pole N)) ^ S := by
    have hsub_sum : Summable fun n : {n : ℕ // N ≤ n} ↦ ‖f n.1‖ :=
      hf_norm_sum.subtype (fun n : ℕ ↦ N ≤ n)
    have hv_sub : Summable fun n : {n : ℕ // N ≤ n} ↦ ‖v n.1‖ :=
      hv.subtype (fun n : ℕ ↦ N ≤ n)
    calc ‖∑' n : {n : ℕ // N ≤ n}, f n.1‖
        ≤ ∑' n : {n : ℕ // N ≤ n}, ‖f n.1‖ := norm_tsum_subtype_le hsub_sum
      _ ≤ ∑' n : {n : ℕ // N ≤ n},
            ‖v n.1‖ * (C_tail * (1 + ε) ^ S / (Φ (pole N)) ^ S) := by
          refine hsub_sum.tsum_le_tsum (fun n ↦ ?_) (hv_sub.mul_right _)
          dsimp only [f]
          rw [norm_smul, norm_div, mul_comm]
          exact mul_le_mul_of_nonneg_left (htail_bound n.1 n.2) (norm_nonneg _)
      _ = S_tail * (C_tail * (1 + ε) ^ S / (Φ (pole N)) ^ S) := tsum_mul_right
      _ = (S_tail * C_tail) * (1 + ε) ^ S / (Φ (pole N)) ^ S := by ring
  have hhead_norm : ‖∑ j : Fin N, f j.1‖ ≤
      (C_j + S_tail * C_tail) * (1 + ε) ^ S / (Φ (pole N)) ^ S := by
    have hsplit := tsum_nat_split_fin hf_sum N
    have hsub : (∑ j : Fin N, f j.1) = (∑' n : ℕ, f n) - ∑' n : {n : ℕ // N ≤ n}, f n.1 :=
      eq_sub_of_add_eq hsplit.symm
    rw [hsub]
    calc ‖(∑' n : ℕ, f n) - ∑' n : {n : ℕ // N ≤ n}, f n.1‖
        ≤ ‖∑' n : ℕ, f n‖ + ‖∑' n : {n : ℕ // N ≤ n}, f n.1‖ := norm_sub_le _ _
      _ ≤ C_j * (1 + ε) ^ S / (Φ (pole N)) ^ S +
            (S_tail * C_tail) * (1 + ε) ^ S / (Φ (pole N)) ^ S :=
          add_le_add hD_norm htail_norm
      _ = (C_j + S_tail * C_tail) * (1 + ε) ^ S / (Φ (pole N)) ^ S := by ring
  intro n
  have hfac_nn : 0 ≤ (1 + ε) ^ S / (Φ (pole N)) ^ S :=
    div_nonneg (by positivity) (pow_nonneg (hΦ_pos (pole N)).le S)
  by_cases hn : n < N
  · let j : Fin N := ⟨n, hn⟩
    let α : Fin N → ℂ := fun i ↦ (Q₀ S).eval (pole i.1) / (Lagrange.nodal (Ξ S) id).eval (pole i.1)
    have hlow := hcV α j
    have hsum_eq : (∑ i : Fin N, α i • v i.1) = ∑ i : Fin N, f i.1 := rfl
    rw [hsum_eq] at hlow
    have hle1 : c_V * (‖(Q₀ S).eval (pole n)‖ / ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖) ≤
        (C_j + S_tail * C_tail) * (1 + ε) ^ S / (Φ (pole N)) ^ S := by
      simpa only [α, j, norm_div] using hlow.trans hhead_norm
    have hle2 : ‖(Q₀ S).eval (pole n)‖ / ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖ ≤
        C_head * (1 + ε) ^ S / (Φ (pole N)) ^ S := by
      have hdiv := (le_div_iff₀' hcV_pos).mpr hle1
      refine hdiv.trans_eq ?_
      dsimp only [C_head]
      ring
    refine hle2.trans ?_
    have hC_ge : C_head ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hC_ge hfac_nn
  · push Not at hn
    refine (htail_bound n hn).trans ?_
    have hC_ge : C_tail ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hC_ge hfac_nn

/-- Denominator evaluation decay at each of the first `N` poles in any complex Banach space with
non-orthogonal norm-summable residues and linearly independent first `N` residues:
`‖(Q₀ S).eval (pole j.1)‖ ≤ C * (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S`. -/
theorem eval_minimalDenom_eventually_le_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop) (hmono : Monotone fun n ↦ Φ (pole n))
    {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖) {N : ℕ}
    (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ j : Fin N,
      ‖(Q₀ S).eval (pole j.1)‖ ≤
        C * (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S := by
  obtain ⟨C, hC_pos, hratio⟩ :=
    eval_div_norm_nodal_minimalDenom_eventually_le_of_summable_norm hpot hpole hmono hv hN_pot
      hΞ hlin c hmin
  let E_poles : Set ℂ := Set.range fun j : Fin N ↦ pole j.1
  have hE_comp : IsCompact E_poles := (Set.finite_range _).isCompact
  have hΦ_pos := hpot.2.2.2.1
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop 1, hratio ε hε,
    hpot.eventually_norm_nodal_le_pow hE_comp hε] with S hS hrat hnod j
  have hnod_ne : (Lagrange.nodal (Ξ S) id).eval (pole j.1) ≠ 0 := by
    rw [Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
    intro μ' hμ'
    exact sub_ne_zero.mpr fun heq ↦ hΞ S hS μ' hμ' ⟨j.1, heq⟩
  have hnod_pos : 0 < ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ := norm_pos_iff.mpr hnod_ne
  have hQ_le : ‖(Q₀ S).eval (pole j.1)‖ ≤
      (C * (1 + ε) ^ S / (Φ (pole N)) ^ S) * ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ :=
    (div_le_iff₀ hnod_pos).mp (hrat j.1)
  have hnod_ub : ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ≤
      ((1 + ε) * Φ (pole j.1)) ^ S :=
    hnod (pole j.1) ⟨j, rfl⟩
  calc ‖(Q₀ S).eval (pole j.1)‖
      ≤ (C * (1 + ε) ^ S / (Φ (pole N)) ^ S) * ((1 + ε) * Φ (pole j.1)) ^ S :=
        hQ_le.trans (mul_le_mul_of_nonneg_left hnod_ub
          (div_nonneg (mul_nonneg hC_pos.le (by positivity))
            (pow_nonneg (hΦ_pos (pole N)).le S)))
    _ = C * (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S := by
        rw [mul_pow, div_pow, two_mul, pow_add]; ring

/-- Denominator evaluation decay at each of the first `N` poles with the `(1 + ε) ^ (4 * S)`
slack factor matching the paper's statement. -/
theorem eval_minimalDenom_eventually_le_pow_four_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop) (hmono : Monotone fun n ↦ Φ (pole n))
    {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖) {N : ℕ}
    (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ j : Fin N,
      ‖(Q₀ S).eval (pole j.1)‖ ≤
        C * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S := by
  obtain ⟨C, hC_pos, heval⟩ :=
    eval_minimalDenom_eventually_le_of_summable_norm hpot hpole hmono hv hN_pot hΞ hlin c hmin
  have hΦ_pos := hpot.2.2.2.1
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  filter_upwards [heval ε hε] with S hS j
  refine (hS j).trans ?_
  have hpow := pow_two_le_pow_four_of_pos hε S
  have hrat_nn : 0 ≤ (Φ (pole j.1) / Φ (pole N)) ^ S :=
    pow_nonneg (div_nonneg (hΦ_pos (pole j.1)).le (hΦ_pos (pole N)).le) S
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC_pos.le) hrat_nn

private lemma tendsto_eval_minimalDenom_zero_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop) (hmono : Monotone fun n ↦ Φ (pole n))
    {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖) {N : ℕ}
    (hN_pot : sSup (Φ '' K) < Φ (pole N)) (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∀ j : Fin N, Tendsto (fun S ↦ ‖(Q₀ S).eval (pole j.1)‖) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, heval⟩ :=
    eval_minimalDenom_eventually_le_of_summable_norm hpot hpole hmono hv hN_pot hΞ hlin c hmin
  have hΦ_pos := hpot.2.2.2.1
  intro j
  let r : ℝ := Φ (pole j.1) / Φ (pole N)
  have hr_pos : 0 < r := div_pos (hΦ_pos (pole j.1)) (hΦ_pos (pole N))
  have hr_lt : r < 1 := (div_lt_one (hΦ_pos (pole N))).mpr (hsep j)
  let δ : ℝ := min 1 ((1 - r) / (6 * r))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos (sub_pos.mpr hr_lt) (by positivity))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_r : δ ≤ (1 - r) / (6 * r) := min_le_right _ _
  have hq_lt : (1 + δ) ^ 2 * r < 1 := by
    have hsq : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by
      have hdd : δ * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le hδ_le_one
      nlinarith
    have hmul : 3 * δ * r ≤ (1 - r) / 2 := by
      have h1 : δ * (6 * r) ≤ 1 - r := (le_div_iff₀ (by positivity)).mp hδ_le_r
      linarith
    nlinarith
  have hq_nn : 0 ≤ (1 + δ) ^ 2 * r := by positivity
  have htend_rhs : Tendsto (fun S : ℕ ↦ C * ((1 + δ) ^ 2 * r) ^ S) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul C
  refine squeeze_zero_norm' ?_ htend_rhs
  filter_upwards [heval δ hδ_pos] with S hS
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (hS j).trans_eq ?_
  rw [mul_pow, ← pow_mul, mul_assoc]

/-- Fixed-degree pole convergence for non-orthogonal norm-summable residues in any complex Banach
space: under linear independence of the first `N` residues and strict potential separation
`∀ j : Fin N, Φ (pole j.1) < Φ (pole N)`, there exist positive constants `C_j` independent of
`S` and `ε` such that eventually `(Q₀ S).natDegree = N`, `(Q₀ S).roots.card = N`, and for every
`j : Fin N`, `‖(Q₀ S).eval (pole j.1)‖`, `minRootDist (Q₀ S) (pole j.1)`, and
an explicit root `ξ ∈ (Q₀ S).roots` satisfy `(1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S`
decay. -/
theorem poles_minimalDenom_eventually_le_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Φ (pole n)) {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ C : Fin N → ℝ, (∀ j : Fin N, 0 < C j) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop,
      (Q₀ S).natDegree = N ∧ (Q₀ S).roots.card = N ∧
      (∀ j : Fin N,
        ‖(Q₀ S).eval (pole j.1)‖ ≤
          C j * (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S) ∧
      (∀ j : Fin N,
        minRootDist (Q₀ S) (pole j.1) ≤
          ENNReal.ofReal (C j * (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S)) ∧
      (∀ j : Fin N, ∃ ξ ∈ (Q₀ S).roots,
        ‖ξ - pole j.1‖ ≤ C j * (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S) := by
  have hlam_inj : Function.Injective fun j : Fin N ↦ pole j.1 :=
    hpole_inj.comp Fin.val_injective
  have hmem : ∀ᶠ S : ℕ in atTop, Q₀ S ∈ Polynomial.degreeLE ℂ N :=
    hmin.mono fun _ h ↦ h.mem_degreeLE
  have hnorm : ∀ᶠ S : ℕ in atTop, degreeLENorm c (Q₀ S) = 1 :=
    hmin.mono fun _ h ↦ h.degreeLENorm_eq_one
  have htend := tendsto_eval_minimalDenom_zero_of_summable_norm hpot hpole hmono hv hN_pot hsep
    hΞ hlin c hmin
  obtain ⟨hdeg_ev, ⟨C', hC'_pos, hloc_ev⟩, -⟩ :=
    pigeonhole_simple_root_localization c hlam_inj hmem hnorm htend
  obtain ⟨C₀, hC₀_pos, heval⟩ :=
    eval_minimalDenom_eventually_le_of_summable_norm hpot hpole hmono hv hN_pot hΞ hlin c hmin
  have hΦ_pos := hpot.2.2.2.1
  let C : Fin N → ℝ := fun j ↦ max C₀ (C' j * C₀)
  have hC_pos : ∀ j : Fin N, 0 < C j := fun j ↦ lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  filter_upwards [hdeg_ev, hloc_ev, heval ε hε] with S ⟨hdeg, hcard⟩ ⟨_, hex_root⟩ hev_eval
  have hfac_nn : ∀ j : Fin N, 0 ≤ (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S := fun j ↦
    mul_nonneg (by positivity)
      (pow_nonneg (div_nonneg (hΦ_pos (pole j.1)).le (hΦ_pos (pole N)).le) S)
  have heval_C : ∀ j : Fin N,
      ‖(Q₀ S).eval (pole j.1)‖ ≤ C j * (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S :=
    fun j ↦ (hev_eval j).trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left C₀ (C' j * C₀)) (hfac_nn j))
  have hroot_C : ∀ j : Fin N, ∃ ξ ∈ (Q₀ S).roots,
      ‖ξ - pole j.1‖ ≤ C j * (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S := fun j ↦ by
    obtain ⟨ξ, hξ_mem, hξ_le⟩ := hex_root j
    refine ⟨ξ, hξ_mem, hξ_le.trans ?_⟩
    calc C' j * ‖(Q₀ S).eval (pole j.1)‖
        ≤ C' j * (C₀ * (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S) :=
          mul_le_mul_of_nonneg_left (hev_eval j) (hC'_pos j).le
      _ = (C' j * C₀) * ((1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S) := by ring
      _ ≤ C j * ((1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S) :=
          mul_le_mul_of_nonneg_right (le_max_right C₀ (C' j * C₀)) (hfac_nn j)
      _ = C j * (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S := by ring
  refine ⟨hdeg, hcard, heval_C, fun j ↦ ?_, hroot_C⟩
  obtain ⟨ξ, hξ_mem, hξ_le⟩ := hroot_C j
  exact (minRootDist_le_of_mem_roots hξ_mem (pole j.1)).trans
    (ENNReal.ofReal_le_ofReal hξ_le)

/-- Fixed-degree pole convergence for non-orthogonal norm-summable residues with the
`(1 + ε) ^ (4 * S)` slack factor matching the paper's statement. -/
theorem poles_minimalDenom_eventually_le_pow_four_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Φ (pole n)) {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ C : Fin N → ℝ, (∀ j : Fin N, 0 < C j) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop,
      (Q₀ S).natDegree = N ∧ (Q₀ S).roots.card = N ∧
      (∀ j : Fin N,
        ‖(Q₀ S).eval (pole j.1)‖ ≤
          C j * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S) ∧
      (∀ j : Fin N,
        minRootDist (Q₀ S) (pole j.1) ≤
          ENNReal.ofReal (C j * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S)) ∧
      (∀ j : Fin N, ∃ ξ ∈ (Q₀ S).roots,
        ‖ξ - pole j.1‖ ≤ C j * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S) := by
  obtain ⟨C, hC_pos, hpoles⟩ :=
    poles_minimalDenom_eventually_le_of_summable_norm hpot hpole_inj hpole hmono hv hN_pot hsep
      hΞ hlin c hmin
  have hΦ_pos := hpot.2.2.2.1
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  filter_upwards [hpoles ε hε] with S ⟨hdeg, hcard, hev, hdist, hroot⟩
  have hmono_bound : ∀ j : Fin N,
      C j * (1 + ε) ^ (2 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S ≤
        C j * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ S := fun j ↦
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_two_le_pow_four_of_pos hε S) (hC_pos j).le)
      (pow_nonneg (div_nonneg (hΦ_pos (pole j.1)).le (hΦ_pos (pole N)).le) S)
  refine ⟨hdeg, hcard, fun j ↦ (hev j).trans (hmono_bound j),
    fun j ↦ (hdist j).trans (ENNReal.ofReal_le_ofReal (hmono_bound j)), fun j ↦ ?_⟩
  obtain ⟨ξ, hξ_mem, hξ_le⟩ := hroot j
  exact ⟨ξ, hξ_mem, hξ_le.trans (hmono_bound j)⟩

end PoleConvergence

/-! ### 3. Rational approximation error convergence for non-orthogonal residues -/

section ErrorConvergence

/-- Fixed-degree rational approximation error bound for non-orthogonal norm-summable residues in
any complex Banach space: on any compact `E ⊆ ℂ` disjoint from `Set.range pole`, there exists
`C_E > 0` (independent of `S` and `ε`) such that eventually in `S`, for every `μ ∈ E`,
`‖u μ - rationalInterpolant (Ξ S) u (Q₀ S) μ‖ ≤ C_E * (1 + ε) ^ (2 * S) * (Φ / Φ_N) ^ S`. -/
theorem error_minimalRationalInterpolant_eventually_le_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Φ (pole n)) {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S))
    {E : Set ℂ} (hE : IsCompact E) (hE_disj : Disjoint E (Set.range pole)) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ μ ∈ E,
      ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ‖ ≤
        C_E * (1 + ε) ^ (2 * S) * (Φ μ / Φ (pole N)) ^ S := by
  have hpole_cof : Tendsto (fun n ↦ ‖pole n‖) cofinite atTop := by
    rwa [Nat.cofinite_eq_atTop]
  have hlam_inj : Function.Injective fun j : Fin N ↦ pole j.1 :=
    hpole_inj.comp Fin.val_injective
  have hmem : ∀ᶠ S : ℕ in atTop, Q₀ S ∈ Polynomial.degreeLE ℂ N :=
    hmin.mono fun _ h ↦ h.mem_degreeLE
  have hnorm : ∀ᶠ S : ℕ in atTop, degreeLENorm c (Q₀ S) = 1 :=
    hmin.mono fun _ h ↦ h.degreeLENorm_eq_one
  have htend := tendsto_eval_minimalDenom_zero_of_summable_norm hpot hpole hmono hv hN_pot hsep
    hΞ hlin c hmin
  have hE_disj_fin : Disjoint E (Set.range fun j : Fin N ↦ pole j.1) :=
    hE_disj.mono_right (by rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩)
  obtain ⟨δ_Q, hδQ_pos, hQ_low⟩ :=
    exists_pos_le_norm_eval_on_isCompact_of_tendsto c hlam_inj hmem hnorm htend
      hE hE_disj_fin
  obtain ⟨δ_p, hδp_pos, hp_low⟩ :=
    exists_pos_le_norm_pole_sub_of_isCompact hpole_cof hE hE_disj
  obtain ⟨C_all, hCall_pos, hratio⟩ :=
    eval_div_norm_nodal_minimalDenom_eventually_le_of_summable_norm hpot hpole hmono hv hN_pot
      hΞ hlin c hmin
  set S_v : ℝ := ∑' n : ℕ, ‖v n‖
  have hSv_nn : 0 ≤ S_v := tsum_nonneg fun _ ↦ norm_nonneg _
  set C_E : ℝ := max (C_all * S_v / (δ_Q * δ_p)) 1
  have hCE_pos : 0 < C_E := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΦ_pos := hpot.2.2.2.1
  have hΞ_card := hpot.2.2.1
  refine ⟨C_E, hCE_pos, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (N + 1), hmin, hQ_low, hratio ε hε,
    hpot.eventually_norm_nodal_le_pow hE hε] with S hS hminS hQ_ge hrat hnod μ hμ
  have hS1 : 1 ≤ S := by omega
  have hN_lt : N < (Ξ S).card := by rw [(hΞ_card S hS1).1]; omega
  have hQ_mem : Q₀ S ∈ Polynomial.degreeLE ℂ N := hminS.mem_degreeLE
  have hμ_not_pole : μ ∉ Set.range pole := fun hmem_p ↦
    Set.disjoint_left.mp hE_disj hμ hmem_p
  have hQμ_pos : 0 < ‖(Q₀ S).eval μ‖ := lt_of_lt_of_le hδQ_pos (hQ_ge μ hμ)
  have hQμ_ne : (Q₀ S).eval μ ≠ 0 := norm_pos_iff.mp hQμ_pos
  have hclear := eval_smul_sub_rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) hQμ_ne
  have hser := eval_smul_meromorphicPoleMap_sub_moduleInterpolate_of_summable_norm hpole_cof hv
    (hΞ S hS1) hQ_mem hN_lt hμ_not_pole
  have heq : (Q₀ S).eval μ •
      (meromorphicPoleMap pole v μ -
        rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ) =
      (Lagrange.nodal (Ξ S) id).eval μ •
        ∑' n : ℕ, ((Q₀ S).eval (pole n) /
          ((pole n - μ) * (Lagrange.nodal (Ξ S) id).eval (pole n))) • v n :=
    hclear.trans hser
  let term : ℕ → V := fun n ↦
    ((Q₀ S).eval (pole n) / ((pole n - μ) * (Lagrange.nodal (Ξ S) id).eval (pole n))) • v n
  have hterm_norm_le : ∀ n : ℕ, ‖term n‖ ≤
      ‖v n‖ * (C_all * (1 + ε) ^ S / (δ_p * (Φ (pole N)) ^ S)) := fun n ↦ by
    dsimp only [term]
    rw [norm_smul, norm_div, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hdiv1 : ‖(Q₀ S).eval (pole n)‖ /
        (‖pole n - μ‖ * ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖) =
        (‖(Q₀ S).eval (pole n)‖ / ‖(Lagrange.nodal (Ξ S) id).eval (pole n)‖) / ‖pole n - μ‖ := by
      rw [div_div, mul_comm]
    rw [hdiv1]
    have h1 := div_le_div₀ (div_nonneg (mul_nonneg hCall_pos.le (by positivity))
        (pow_nonneg (hΦ_pos (pole N)).le S))
      (hrat n) hδp_pos (hp_low μ hμ n)
    refine h1.trans_eq ?_
    rw [div_div, mul_comm ((Φ (pole N)) ^ S) δ_p]
  have hterm_norm_sum : Summable fun n : ℕ ↦ ‖term n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm_le (hv.mul_right _)
  have hsum_le : ‖∑' n : ℕ, term n‖ ≤
      S_v * (C_all * (1 + ε) ^ S / (δ_p * (Φ (pole N)) ^ S)) := by
    calc ‖∑' n : ℕ, term n‖
        ≤ ∑' n : ℕ, ‖term n‖ := norm_tsum_subtype_le hterm_norm_sum
      _ ≤ ∑' n : ℕ, ‖v n‖ * (C_all * (1 + ε) ^ S / (δ_p * (Φ (pole N)) ^ S)) :=
          hterm_norm_sum.tsum_le_tsum hterm_norm_le (hv.mul_right _)
      _ = S_v * (C_all * (1 + ε) ^ S / (δ_p * (Φ (pole N)) ^ S)) := tsum_mul_right
  have hnorm_eq := congrArg (fun x : V ↦ ‖x‖) heq
  rw [norm_smul, norm_smul] at hnorm_eq
  have herr_le : ‖meromorphicPoleMap pole v μ -
      rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ‖ ≤
      (‖(Lagrange.nodal (Ξ S) id).eval μ‖ / ‖(Q₀ S).eval μ‖) * ‖∑' n : ℕ, term n‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hQμ_pos]
    exact hnorm_eq.le
  have hnod_ub : ‖(Lagrange.nodal (Ξ S) id).eval μ‖ ≤ ((1 + ε) * Φ μ) ^ S := hnod μ hμ
  have hdiv_ub : ‖(Lagrange.nodal (Ξ S) id).eval μ‖ / ‖(Q₀ S).eval μ‖ ≤
      ((1 + ε) * Φ μ) ^ S / δ_Q :=
    div_le_div₀ (pow_nonneg (mul_nonneg (by positivity) (hΦ_pos μ).le) S) hnod_ub hδQ_pos
      (hQ_ge μ hμ)
  calc ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ‖
      ≤ (((1 + ε) * Φ μ) ^ S / δ_Q) *
          (S_v * (C_all * (1 + ε) ^ S / (δ_p * (Φ (pole N)) ^ S))) :=
        herr_le.trans (mul_le_mul hdiv_ub hsum_le (norm_nonneg _)
          (div_nonneg (pow_nonneg (mul_nonneg (by positivity) (hΦ_pos μ).le) S) hδQ_pos.le))
    _ = (C_all * S_v / (δ_Q * δ_p)) * ((1 + ε) ^ (2 * S) * (Φ μ / Φ (pole N)) ^ S) := by
        rw [mul_pow, div_pow, two_mul, pow_add]; ring
    _ ≤ C_E * ((1 + ε) ^ (2 * S) * (Φ μ / Φ (pole N)) ^ S) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (by positivity)
            (pow_nonneg (div_nonneg (hΦ_pos μ).le (hΦ_pos (pole N)).le) S))
    _ = C_E * (1 + ε) ^ (2 * S) * (Φ μ / Φ (pole N)) ^ S := by ring

/-- Fixed-degree rational approximation error bound for non-orthogonal norm-summable residues
with the `(1 + ε) ^ (4 * S)` slack factor matching the paper's statement. -/
theorem error_minimalRationalInterpolant_eventually_le_pow_four_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Φ (pole n)) {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S))
    {E : Set ℂ} (hE : IsCompact E) (hE_disj : Disjoint E (Set.range pole)) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ μ ∈ E,
      ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ‖ ≤
        C_E * (1 + ε) ^ (4 * S) * (Φ μ / Φ (pole N)) ^ S := by
  obtain ⟨C_E, hCE_pos, herr⟩ :=
    error_minimalRationalInterpolant_eventually_le_of_summable_norm hpot hpole_inj hpole hmono hv
      hN_pot hsep hΞ hlin c hmin hE hE_disj
  have hΦ_pos := hpot.2.2.2.1
  refine ⟨C_E, hCE_pos, fun ε hε ↦ ?_⟩
  filter_upwards [herr ε hε] with S hS μ hμ
  refine (hS μ hμ).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_two_le_pow_four_of_pos hε S) hCE_pos.le)
    (pow_nonneg (div_nonneg (hΦ_pos μ).le (hΦ_pos (pole N)).le) S)

/-- Uniform convergence of fixed-degree minimal rational interpolants on any compact subset
`E ⊆ {μ | Φ μ < Φ (pole N)} \ Set.range pole` for non-orthogonal norm-summable residues in any
complex Banach space. -/
theorem tendstoUniformlyOn_minimalRationalInterpolant_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ}
    {Φ : ℂ → ℝ} (hpot : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Φ (pole n)) {v : ℕ → V} (hv : Summable fun n ↦ ‖v n‖)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S))
    {E : Set ℂ} (hE : IsCompact E) (hE_disj : Disjoint E (Set.range pole))
    (hE_sub : ∀ μ ∈ E, Φ μ < Φ (pole N)) :
    TendstoUniformlyOn
      (fun S μ ↦ rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ)
      (meromorphicPoleMap pole v) atTop E := by
  rw [Metric.tendstoUniformlyOn_iff]
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · intro _ _; exact Eventually.of_forall fun _ _ hμ ↦ False.elim hμ
  obtain ⟨C_E, hCE_pos, herr⟩ :=
    error_minimalRationalInterpolant_eventually_le_of_summable_norm hpot hpole_inj hpole hmono hv
      hN_pot hsep hΞ hlin c hmin hE hE_disj
  have hΦ_pos := hpot.2.2.2.1
  have hΦ_cont := hpot.2.2.2.2.1
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := hE.exists_isMaxOn hE_ne hΦ_cont.continuousOn
  set r : ℝ := Φ μ₀ / Φ (pole N)
  have hr_pos : 0 < r := div_pos (hΦ_pos μ₀) (hΦ_pos (pole N))
  have hr_lt : r < 1 := (div_lt_one (hΦ_pos (pole N))).mpr (hE_sub μ₀ hμ₀_mem)
  let δ : ℝ := min 1 ((1 - r) / (6 * r))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos (sub_pos.mpr hr_lt) (by positivity))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_r : δ ≤ (1 - r) / (6 * r) := min_le_right _ _
  have hq_lt : (1 + δ) ^ 2 * r < 1 := by
    have hsq : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by
      have hdd : δ * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le hδ_le_one
      nlinarith
    have hmul : 3 * δ * r ≤ (1 - r) / 2 := by
      have h1 : δ * (6 * r) ≤ 1 - r := (le_div_iff₀ (by positivity)).mp hδ_le_r
      linarith
    nlinarith
  have hq_nn : 0 ≤ (1 + δ) ^ 2 * r := by positivity
  have htend_rhs : Tendsto (fun S : ℕ ↦ C_E * ((1 + δ) ^ 2 * r) ^ S) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul C_E
  intro η hη
  filter_upwards [herr δ hδ_pos, htend_rhs.eventually (gt_mem_nhds hη)] with S hS hsmall μ hμ
  rw [dist_eq_norm]
  have hΦμ_le : Φ μ / Φ (pole N) ≤ r :=
    div_le_div_of_nonneg_right (hμ₀_max hμ) (hΦ_pos (pole N)).le
  calc ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ‖
      ≤ C_E * (1 + δ) ^ (2 * S) * (Φ μ / Φ (pole N)) ^ S := hS μ hμ
    _ ≤ C_E * (1 + δ) ^ (2 * S) * r ^ S :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (hΦ_pos μ).le (hΦ_pos (pole N)).le) hΦμ_le S)
          (mul_nonneg hCE_pos.le (by positivity))
    _ = C_E * ((1 + δ) ^ 2 * r) ^ S := by rw [mul_pow, ← pow_mul, mul_assoc]
    _ < η := hsmall

end ErrorConvergence

/-! ### 4. Fejér-point specializations for admissible compact planar domains -/

section FejerSpecializations

private lemma sSup_exteriorGreenPotential_eq_logCapacity {K : Set ℂ}
    (hK : Complex.IsAdmissibleCompactDomain K) :
    sSup (Complex.exteriorGreenPotential K '' K) = Complex.logCapacity K := by
  have himg : Complex.exteriorGreenPotential K '' K = {Complex.logCapacity K} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact Complex.exteriorGreenPotential_of_mem hz
    · obtain ⟨z₀, hz₀⟩ := hK.nonempty
      exact ⟨z₀, hz₀, (Complex.exteriorGreenPotential_of_mem hz₀).trans hy.symm⟩
  rw [himg, csSup_singleton]

/-- Fejér-point specialization of fixed-degree pole convergence for non-orthogonal norm-summable
residues on an admissible compact planar domain `K`. -/
theorem fejer_poles_minimalDenom_eventually_le_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ}
    (hK : Complex.IsAdmissibleCompactDomain K) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Complex.exteriorGreenPotential K (pole n)) {v : ℕ → V}
    (hv : Summable fun n ↦ ‖v n‖) {N : ℕ}
    (hN_out : Complex.logCapacity K < Complex.exteriorGreenPotential K (pole N))
    (hsep : ∀ j : Fin N,
      Complex.exteriorGreenPotential K (pole j.1) < Complex.exteriorGreenPotential K (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Complex.fejerFinset K S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop,
      IsMinimalDenom (Complex.fejerFinset K S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ C : Fin N → ℝ, (∀ j : Fin N, 0 < C j) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop,
      (Q₀ S).natDegree = N ∧ (Q₀ S).roots.card = N ∧
      (∀ j : Fin N,
        ‖(Q₀ S).eval (pole j.1)‖ ≤
          C j * (1 + ε) ^ (4 * S) *
            (Complex.exteriorGreenPotential K (pole j.1) /
              Complex.exteriorGreenPotential K (pole N)) ^ S) ∧
      (∀ j : Fin N,
        minRootDist (Q₀ S) (pole j.1) ≤
          ENNReal.ofReal (C j * (1 + ε) ^ (4 * S) *
            (Complex.exteriorGreenPotential K (pole j.1) /
              Complex.exteriorGreenPotential K (pole N)) ^ S)) ∧
      (∀ j : Fin N, ∃ ξ ∈ (Q₀ S).roots,
        ‖ξ - pole j.1‖ ≤ C j * (1 + ε) ^ (4 * S) *
          (Complex.exteriorGreenPotential K (pole j.1) /
            Complex.exteriorGreenPotential K (pole N)) ^ S) := by
  have hN_pot : sSup (Complex.exteriorGreenPotential K '' K) <
      Complex.exteriorGreenPotential K (pole N) := by
    rwa [sSup_exteriorGreenPotential_eq_logCapacity hK]
  exact poles_minimalDenom_eventually_le_pow_four_of_summable_norm (isNodalPotential_fejerFinset hK)
    hpole_inj hpole hmono hv hN_pot hsep hΞ hlin c hmin

/-- Fejér-point specialization of fixed-degree rational approximation error convergence for
non-orthogonal norm-summable residues on an admissible compact planar domain `K`. -/
theorem fejer_error_minimalRationalInterpolant_eventually_le_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ}
    (hK : Complex.IsAdmissibleCompactDomain K) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Complex.exteriorGreenPotential K (pole n)) {v : ℕ → V}
    (hv : Summable fun n ↦ ‖v n‖) {N : ℕ}
    (hN_out : Complex.logCapacity K < Complex.exteriorGreenPotential K (pole N))
    (hsep : ∀ j : Fin N,
      Complex.exteriorGreenPotential K (pole j.1) < Complex.exteriorGreenPotential K (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Complex.fejerFinset K S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop,
      IsMinimalDenom (Complex.fejerFinset K S) (meromorphicPoleMap pole v) c (Q₀ S))
    {E : Set ℂ} (hE : IsCompact E) (hE_disj : Disjoint E (Set.range pole)) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ μ ∈ E,
      ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Complex.fejerFinset K S) (meromorphicPoleMap pole v) (Q₀ S) μ‖ ≤
        C_E * (1 + ε) ^ (4 * S) *
          (Complex.exteriorGreenPotential K μ / Complex.exteriorGreenPotential K (pole N)) ^ S := by
  have hN_pot : sSup (Complex.exteriorGreenPotential K '' K) <
      Complex.exteriorGreenPotential K (pole N) := by
    rwa [sSup_exteriorGreenPotential_eq_logCapacity hK]
  exact error_minimalRationalInterpolant_eventually_le_pow_four_of_summable_norm
    (isNodalPotential_fejerFinset hK) hpole_inj hpole hmono hv hN_pot hsep hΞ hlin c hmin hE hE_disj

/-- On any compact subset `E ⊆ K` disjoint from `Set.range pole` of an admissible compact planar
domain `K`, the Fejér-point rational approximation error simplifies to rate
`(Complex.logCapacity K / Complex.exteriorGreenPotential K (pole N)) ^ S`. -/
theorem fejer_error_minimalRationalInterpolant_on_domain_of_summable_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set ℂ}
    (hK : Complex.IsAdmissibleCompactDomain K) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun n ↦ ‖pole n‖) atTop atTop)
    (hmono : Monotone fun n ↦ Complex.exteriorGreenPotential K (pole n)) {v : ℕ → V}
    (hv : Summable fun n ↦ ‖v n‖) {N : ℕ}
    (hN_out : Complex.logCapacity K < Complex.exteriorGreenPotential K (pole N))
    (hsep : ∀ j : Fin N,
      Complex.exteriorGreenPotential K (pole j.1) < Complex.exteriorGreenPotential K (pole N))
    (hΞ : ∀ S : ℕ, 1 ≤ S → ∀ μ' ∈ Complex.fejerFinset K S, μ' ∉ Set.range pole)
    (hlin : LinearIndependent ℂ fun j : Fin N ↦ v j.1)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hmin : ∀ᶠ S : ℕ in atTop,
      IsMinimalDenom (Complex.fejerFinset K S) (meromorphicPoleMap pole v) c (Q₀ S))
    {E : Set ℂ} (hE : IsCompact E) (hEK : E ⊆ K) (hE_disj : Disjoint E (Set.range pole)) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ μ ∈ E,
      ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Complex.fejerFinset K S) (meromorphicPoleMap pole v) (Q₀ S) μ‖ ≤
        C_E * (1 + ε) ^ (4 * S) *
          (Complex.logCapacity K / Complex.exteriorGreenPotential K (pole N)) ^ S := by
  obtain ⟨C_E, hCE_pos, herr⟩ :=
    fejer_error_minimalRationalInterpolant_eventually_le_of_summable_norm hK hpole_inj hpole hmono
      hv hN_out hsep hΞ hlin c hmin hE hE_disj
  refine ⟨C_E, hCE_pos, fun ε hε ↦ ?_⟩
  filter_upwards [herr ε hε] with S hS μ hμ
  simpa only [Complex.exteriorGreenPotential_of_mem (hEK hμ)] using hS μ hμ

end FejerSpecializations

end Papers.arxiv_1905_12954
