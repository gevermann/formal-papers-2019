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
# Fixed-Degree Convergence of Minimal Rational Interpolants

Formalizes the fixed-degree convergence theory of Davide Pradovera, *Interpolatory rational model
order reduction of parametric problems lacking uniform inf-sup stability*
(`RMOR.tex`, `arXiv:1905.12954v2`), Sections 3.2 and 3.3, for a
Hilbert-space-valued simple-pole meromorphic solution map `meromorphicPoleMap pole v` with pairwise
orthogonal square-summable residues and an asymptotic nodal potential `IsNodalPotential K Ξ Φ`:

1. **Optimal target functional bounds (Section 3.2)**:
   - Parseval identity `targetFunctional_sq_meromorphicPoleMap` for `targetFunctional` on
     `Polynomial.degreeLE ℂ N`.
   - Finite-subset exclusion bounds `targetFunctional_minimalDenom_le_of_finset_of_bound`
     and `targetFunctional_minimalDenom_le_of_finset` (using guarded `BddAbove` and
     explicit empty-complement handling).
   - Gap-free asymptotic bound `exists_targetFunctional_minimalDenom_eventually_le`, sharp
     strict-gap bound `targetFunctional_minimalDenom_eventually_le`, and general
     tie-breaking form `exists_perm_targetFunctional_minimalDenom_eventually_le`.
2. **Denominator decay at the first `N` poles (Section 3.2)**:
   - Algebraic Euler–Lagrange / Lagrange-basis proof of both the intermediate nodal-ratio bound
     `exists_norm_eval_minimalDenom_eventually_le_nodal` and the exponential
     potential-ratio bound `exists_norm_eval_minimalDenom_eventually_le`.
3. **Fixed-degree pole localization (Section 3.2)**:
   - Eventual full degree and root count `eventually_natDegree_minimalDenom_eq`,
     exponential root convergence `minRootDist_minimalDenom_eventually_le`, and Walsh
     Fejér-point specialization `minRootDist_minimalDenom_fejerFinset_eventually_le` for
     poles inside an admissible compact domain `K`.
4. **Fixed-degree rational approximation error and uniform convergence (Section 3.3)**:
   - Pointwise-uniform exponential error rate
     `exists_error_rationalInterpolant_eventually_le` on arbitrary compact sets `E`
     disjoint from `Set.range pole`, uniform convergence
     `tendstoUniformlyOn_rationalInterpolant_fixed_degree` on compact subsets of
     `{μ | Φ μ < Φ (pole N)} \ Set.range pole`, and Fejér-point specialization
     `exists_error_minimalRationalInterpolant_fejerFinset_eventually_le` on `E ⊆ K \ Λ`.

## Main declarations

* `targetFunctional_sq_meromorphicPoleMap`
* `targetFunctional_minimalDenom_le_of_finset_of_bound`
* `targetFunctional_minimalDenom_le_of_finset`
* `exists_targetFunctional_minimalDenom_eventually_le`
* `targetFunctional_minimalDenom_eventually_le`
* `exists_perm_targetFunctional_minimalDenom_eventually_le`
* `exists_norm_eval_minimalDenom_eventually_le_nodal`
* `exists_norm_eval_minimalDenom_eventually_le`
* `eventually_natDegree_minimalDenom_eq`
* `minRootDist_minimalDenom_eventually_le`
* `minRootDist_minimalDenom_fejerFinset_eventually_le`
* `exists_error_rationalInterpolant_eventually_le`
* `tendstoUniformlyOn_rationalInterpolant_fixed_degree`
* `exists_error_minimalRationalInterpolant_fejerFinset_eventually_le`

## Source correspondence

* `RMOR.tex`:
  - Section 3.2 (`\label{lem:optimal_j}`, `\label{eq:jfun_optimum_weird}`,
    `\label{eq:jfun_optimum}`): `targetFunctional_sq_meromorphicPoleMap`,
    `targetFunctional_minimalDenom_le_of_finset_of_bound`,
    `targetFunctional_minimalDenom_le_of_finset`,
    `exists_targetFunctional_minimalDenom_eventually_le`,
    `targetFunctional_minimalDenom_eventually_le`,
    `exists_perm_targetFunctional_minimalDenom_eventually_le`.
  - Section 3.2 (`\label{lem:den_N_lambda}`, `\label{eq:den_N_lambda}`, line 305):
    `exists_norm_eval_minimalDenom_eventually_le_nodal`,
    `exists_norm_eval_minimalDenom_eventually_le`.
  - Section 3.2 (Theorem 8, `\label{th:poles_N}`, Eq. (20) `\label{eq:poles_N}`, Eq. (22)
    `\label{eq:poles_N_inside}`):
    `eventually_natDegree_minimalDenom_eq`,
    `minRootDist_minimalDenom_eventually_le`,
    `minRootDist_minimalDenom_fejerFinset_eventually_le`.
  - Section 3.3 (Theorem 10, `\label{th:error_N}`, Eq. (30), lines 438–441):
    `exists_error_rationalInterpolant_eventually_le`,
    `tendstoUniformlyOn_rationalInterpolant_fixed_degree`,
    `exists_error_minimalRationalInterpolant_fejerFinset_eventually_le`.

## Formalization notes

* Discrepancy 2 (`\label{th:poles_N}`, `\label{th:error_N}`): the source assumes only the weak
  monotone ordering `Φ (pole 0) ≤ … ≤ Φ (pole N)` without strict separation
  `∀ j : Fin N, Φ (pole j.1) < Φ (pole N)`. When `Φ (pole j.1) = Φ (pole N)`, the ratio
  `Φ (pole j.1) / Φ (pole N) = 1` does not force `(Q₀ S).eval (pole j.1) → 0` (see
  `README.md` (`## Formalization Notes`)).
-/

@[expose] public section

namespace Papers.arxiv_1905_12954

open Filter Metric Polynomial Set
open scoped ComplexConjugate ENNReal InnerProductSpace Polynomial Real Topology

/-! ### Section 1: Parseval Identity and Optimal Target-Functional Bounds -/

section OptimalTargetFunctional

private lemma prod_X_sub_C_finset_mem_degreeLE {ι : Type*} (Λ₀ : Finset ι) (pole : ι → ℂ)
    {N : ℕ} (hcard : Λ₀.card ≤ N) :
    (∏ i ∈ Λ₀, (X - C (pole i))) ∈ Polynomial.degreeLE ℂ N := by
  rw [Polynomial.mem_degreeLE]
  refine (Polynomial.degree_prod_le Λ₀ fun i ↦ X - C (pole i)).trans ?_
  calc ∑ i ∈ Λ₀, (X - C (pole i)).degree
      = ∑ _i ∈ Λ₀, (1 : WithBot ℕ) := Finset.sum_congr rfl fun i _ ↦ Polynomial.degree_X_sub_C _
    _ = (Λ₀.card : WithBot ℕ) := by simp
    _ ≤ (N : WithBot ℕ) := WithBot.coe_le_coe.mpr hcard

private lemma prod_X_sub_C_finset_ne_zero {ι : Type*} (Λ₀ : Finset ι) (pole : ι → ℂ) :
    (∏ i ∈ Λ₀, (X - C (pole i))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (pole i)

private lemma summable_subtype_norm_sq {ι V : Type*} [NormedAddCommGroup V] {v : ι → V}
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (p : ι → Prop) :
    Summable fun i : {i : ι // p i} ↦ ‖v i.1‖ ^ 2 :=
  hv.comp_injective Subtype.val_injective

/-- Parseval identity for `targetFunctional` on `meromorphicPoleMap pole v` with pairwise
orthogonal square-summable residues. -/
theorem targetFunctional_sq_meromorphicPoleMap {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {pole : ι → ℂ}
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {v : ι → V}
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    {Ξ : Finset ℂ} (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    targetFunctional Ξ (meromorphicPoleMap pole v) Q ^ 2 =
      ∑' i : ι,
        (‖v i‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2) * ‖Q.eval (pole i)‖ ^ 2 := by
  rw [targetFunctional_eq_norm_moduleDividedDiff]
  exact norm_moduleDividedDiff_meromorphicPoleMap_sq hpole horth hv hΞ hQ hN

/-- Explicit upper bound on `targetFunctional Ξ (meromorphicPoleMap pole v) Q₀` obtained by testing
any finite pole-cancelling product `∏ i ∈ Λ₀, (X - C (pole i))` with `Λ₀.card ≤ N` against a uniform
bound `B ≥ 0` on `‖P(pole i) / ω_Ξ(pole i)‖` over `i ∉ Λ₀`. -/
theorem targetFunctional_minimalDenom_le_of_finset_of_bound {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {pole : ι → ℂ}
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {v : ι → V}
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    {Ξ : Finset ℂ} (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) {N : ℕ} (hN : N < Ξ.card)
    {c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)} {Q₀ : ℂ[X]}
    (hQ₀ : IsMinimalDenom Ξ (meromorphicPoleMap pole v) c Q₀)
    (Λ₀ : Finset ι) (hcard : Λ₀.card ≤ N) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i : ι, i ∉ Λ₀ →
      ‖(∏ j ∈ Λ₀, (X - C (pole j))).eval (pole i)‖ /
          ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ≤ B) :
    targetFunctional Ξ (meromorphicPoleMap pole v) Q₀ ≤
      (Real.sqrt (∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖ ^ 2) /
        degreeLENorm c (∏ j ∈ Λ₀, (X - C (pole j)))) * B := by
  classical
  set P : ℂ[X] := ∏ j ∈ Λ₀, (X - C (pole j))
  have hP_mem : P ∈ Polynomial.degreeLE ℂ N := prod_X_sub_C_finset_mem_degreeLE Λ₀ pole hcard
  have hP_pos : 0 < degreeLENorm c P :=
    (degreeLENorm_pos_iff c hP_mem).mpr (prod_X_sub_C_finset_ne_zero Λ₀ pole)
  have hopt := hQ₀.targetFunctional_mul_degreeLENorm_le hP_mem
  have hparseval := targetFunctional_sq_meromorphicPoleMap hpole horth hv hΞ hP_mem hN
  have hP_zero : ∀ i ∈ Λ₀, P.eval (pole i) = 0 := fun i hi ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  let f : ι → ℝ := fun i ↦
    (‖v i‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2) * ‖P.eval (pole i)‖ ^ 2
  have hf_sum : Summable f := summable_norm_dividedDiffTerm_sq_of_orthogonal hpole hv hP_mem hN
  have htsum_eq : ∑' i : ι, f i = ∑' i : {i : ι // i ∉ Λ₀}, f i.1 := by
    rw [← hf_sum.sum_add_tsum_compl (s := Λ₀)]
    have hfin0 : ∑ i ∈ Λ₀, f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [f, hP_zero i hi]
    rw [hfin0, zero_add]
    rfl
  have htail_sum : Summable fun i : {i : ι // i ∉ Λ₀} ↦ ‖v i.1‖ ^ 2 :=
    summable_subtype_norm_sq hv _
  have htail_nn : 0 ≤ ∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  have hterm_le : ∀ i : {i : ι // i ∉ Λ₀}, f i.1 ≤ B ^ 2 * ‖v i.1‖ ^ 2 := fun ⟨i, hi⟩ ↦ by
    have hBi : ‖P.eval (pole i)‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2 ≤ B ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) (hbound i hi) 2
    calc f i = (‖P.eval (pole i)‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2) * ‖v i‖ ^ 2 := by
          dsimp only [f]; ring
      _ ≤ B ^ 2 * ‖v i‖ ^ 2 := mul_le_mul_of_nonneg_right hBi (sq_nonneg _)
  have hJP_sq : targetFunctional Ξ (meromorphicPoleMap pole v) P ^ 2 ≤
      (Real.sqrt (∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖ ^ 2) * B) ^ 2 := by
    rw [hparseval, htsum_eq, mul_pow, Real.sq_sqrt htail_nn, mul_comm _ (B ^ 2), ← tsum_mul_left]
    exact (hf_sum.comp_injective Subtype.val_injective).tsum_le_tsum hterm_le
      (htail_sum.mul_left (B ^ 2))
  have hJP_le : targetFunctional Ξ (meromorphicPoleMap pole v) P ≤
      Real.sqrt (∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖ ^ 2) * B :=
    (sq_le_sq₀ (targetFunctional_nonneg _ _ _) (by positivity)).mp hJP_sq
  have hcomb : targetFunctional Ξ (meromorphicPoleMap pole v) Q₀ * degreeLENorm c P ≤
      Real.sqrt (∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖ ^ 2) * B :=
    hopt.trans hJP_le
  calc targetFunctional Ξ (meromorphicPoleMap pole v) Q₀
      ≤ (Real.sqrt (∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖ ^ 2) * B) / degreeLENorm c P :=
        (le_div_iff₀ hP_pos).mpr hcomb
    _ = (Real.sqrt (∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖ ^ 2) / degreeLENorm c P) * B := by
        ring

/-- Finite-subset exclusion bound for the optimal target functional using the supremum of
`‖ω_{Λ₀}(pole i) / ω_Ξ(pole i)‖` over `i ∉ Λ₀`, cleanly handling both empty and nonempty
complements with guaranteed `BddAbove`. -/
theorem targetFunctional_minimalDenom_le_of_finset {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {pole : ι → ℂ}
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {v : ι → V}
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    {Ξ : Finset ℂ} (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) {N : ℕ} (hN : N < Ξ.card)
    {c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)} {Q₀ : ℂ[X]}
    (hQ₀ : IsMinimalDenom Ξ (meromorphicPoleMap pole v) c Q₀)
    (Λ₀ : Finset ι) (hcard : Λ₀.card ≤ N) :
    BddAbove ((fun i : {i : ι // i ∉ Λ₀} ↦
      ‖(∏ j ∈ Λ₀, (X - C (pole j))).eval (pole i.1)‖ /
        ‖(Lagrange.nodal Ξ id).eval (pole i.1)‖) '' Set.univ) ∧
    targetFunctional Ξ (meromorphicPoleMap pole v) Q₀ ≤
      (Real.sqrt (∑' i : {i : ι // i ∉ Λ₀}, ‖v i.1‖ ^ 2) /
        degreeLENorm c (∏ j ∈ Λ₀, (X - C (pole j)))) *
        sSup ((fun i : {i : ι // i ∉ Λ₀} ↦
          ‖(∏ j ∈ Λ₀, (X - C (pole j))).eval (pole i.1)‖ /
            ‖(Lagrange.nodal Ξ id).eval (pole i.1)‖) '' Set.univ) := by
  set P : ℂ[X] := ∏ j ∈ Λ₀, (X - C (pole j))
  have hP_mem : P ∈ Polynomial.degreeLE ℂ N := prod_X_sub_C_finset_mem_degreeLE Λ₀ pole hcard
  obtain ⟨M, _, hM⟩ := exists_norm_eval_div_nodal_le hpole hP_mem hN
  let S_img : Set ℝ := (fun i : {i : ι // i ∉ Λ₀} ↦
    ‖P.eval (pole i.1)‖ / ‖(Lagrange.nodal Ξ id).eval (pole i.1)‖) '' Set.univ
  have hbdd : BddAbove S_img := by
    refine ⟨M, ?_⟩
    rintro y ⟨i, -, rfl⟩
    simpa only [norm_div] using hM i.1
  refine ⟨hbdd, ?_⟩
  by_cases hne : Nonempty {i : ι // i ∉ Λ₀}
  · obtain ⟨i₀⟩ := hne
    have hsup_nn : 0 ≤ sSup S_img :=
      le_trans (by positivity) (le_csSup hbdd ⟨i₀, Set.mem_univ i₀, rfl⟩)
    exact targetFunctional_minimalDenom_le_of_finset_of_bound hpole horth hv hΞ hN hQ₀ Λ₀ hcard
      hsup_nn fun i hi ↦ le_csSup hbdd ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
  · have hall : ∀ i : ι, i ∈ Λ₀ := fun i ↦ by
      by_contra hi; exact hne ⟨⟨i, hi⟩⟩
    have hzero : sSup S_img = 0 := by
      have hemp : S_img = ∅ := by
        ext y; simp only [S_img, Set.mem_image, Set.mem_univ, true_and, Set.mem_empty_iff_false,
          iff_false, not_exists]
        intro ⟨i, hi⟩ _; exact hi (hall i)
      rw [hemp, Real.sSup_empty]
    rw [hzero]
    exact targetFunctional_minimalDenom_le_of_finset_of_bound hpole horth hv hΞ hN hQ₀ Λ₀ hcard
      le_rfl fun i hi ↦ False.elim (hi (hall i))

private lemma finset_range_prod_eq_fin_prod (N : ℕ) (f : ℕ → ℂ[X]) :
    ∏ j ∈ Finset.range N, f j = ∏ j : Fin N, f j.1 :=
  (Fin.prod_univ_eq_prod_range f N).symm

private lemma tsum_compl_range_eq_tsum_ge {V : Type*} [NormedAddCommGroup V] (v : ℕ → V) (N : ℕ) :
    (∑' i : {i : ℕ // i ∉ Finset.range N}, ‖v i.1‖ ^ 2) =
      ∑' j : {j : ℕ // N ≤ j}, ‖v j.1‖ ^ 2 := by
  let e : {i : ℕ // i ∉ Finset.range N} ≃ {j : ℕ // N ≤ j} :=
    Equiv.subtypeEquivRight fun i ↦ by simp
  exact e.tsum_eq fun j ↦ ‖v j.1‖ ^ 2

private lemma prod_norm_sub_eq_norm_eval_prod (pole : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    (∏ j : Fin N, ‖z - pole j.1‖) = ‖(∏ j : Fin N, (X - C (pole j.1))).eval z‖ := by
  rw [Polynomial.eval_prod, norm_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- Gap-free asymptotic upper bound on `targetFunctional (Ξ S) u (Q₀ S)`: requiring only
`sSup (Φ '' K) < Φ (pole N)` and `Monotone (fun n ↦ Φ (pole n))`, there exists `C > 0`
(independent of `S` and `ε`) such that for every `ε > 0`, eventually in `S`,
`targetFunctional (Ξ S) u (Q₀ S) ≤ C * (1 + ε) ^ S / Φ (pole N) ^ S`. -/
theorem exists_targetFunctional_minimalDenom_eventually_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (hΦ : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ}
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (hmono : Monotone fun k ↦ Φ (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ C > 0, ∀ ε > 0, ∀ᶠ S in atTop,
      targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ≤
        C * (1 + ε) ^ S / (Φ (pole N)) ^ S := by
  have hpole_cof : Tendsto (fun k ↦ ‖pole k‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ hpole
  set P : ℂ[X] := ∏ j : Fin N, (X - C (pole j.1))
  have hP_eq : ∏ j ∈ Finset.range N, (X - C (pole j)) = P :=
    finset_range_prod_eq_fin_prod N fun j ↦ X - C (pole j)
  have hP_mem : P ∈ Polynomial.degreeLE ℂ N :=
    hP_eq ▸ prod_X_sub_C_finset_mem_degreeLE (Finset.range N) pole (by simp)
  have hP_pos : 0 < degreeLENorm c P :=
    (degreeLENorm_pos_iff c hP_mem).mpr
      (hP_eq ▸ prod_X_sub_C_finset_ne_zero (Finset.range N) pole)
  obtain ⟨C_P, hC_P_nn, hC_P⟩ :=
    hΦ.exists_eventually_eval_div_norm_nodal_le hpole hmono hN_pot hP_mem
  let C : ℝ := Real.sqrt (∑' j : {j : ℕ // N ≤ j}, ‖v j.1‖ ^ 2) /
    degreeLENorm c P * C_P + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ Real.sqrt (∑' j : {j : ℕ // N ≤ j}, ‖v j.1‖ ^ 2) /
        degreeLENorm c P * C_P := by positivity
    linarith
  have hΦN_pos : 0 < Φ (pole N) := hΦ.2.2.2.1 (pole N)
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (N + 1), hQ₀, hC_P ε hε] with S hS hQ₀S hbound
  have hS1 : 1 ≤ S := by omega
  have hcard : N < (Ξ S).card := by rw [(hΦ.2.2.1 S hS1).1]; omega
  have hB_nn : 0 ≤ C_P * (1 + ε) ^ S / (Φ (pole N)) ^ S := by positivity
  have hle := targetFunctional_minimalDenom_le_of_finset_of_bound hpole_cof horth hv
    (hΞ S hS1) hcard hQ₀S (Finset.range N) (by simp) hB_nn (fun i hi ↦ by
      rw [hP_eq]
      exact hbound i (by simpa using hi))
  rw [hP_eq, tsum_compl_range_eq_tsum_ge] at hle
  refine hle.trans ?_
  have hfrac_nn : 0 ≤ (1 + ε) ^ S / (Φ (pole N)) ^ S := by positivity
  calc (Real.sqrt (∑' j : {j : ℕ // N ≤ j}, ‖v j.1‖ ^ 2) / degreeLENorm c P) *
          (C_P * (1 + ε) ^ S / (Φ (pole N)) ^ S)
      = (Real.sqrt (∑' j : {j : ℕ // N ≤ j}, ‖v j.1‖ ^ 2) / degreeLENorm c P * C_P) *
          ((1 + ε) ^ S / (Φ (pole N)) ^ S) := by ring
    _ ≤ C * ((1 + ε) ^ S / (Φ (pole N)) ^ S) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hfrac_nn
    _ = C * (1 + ε) ^ S / (Φ (pole N)) ^ S := by ring

/-- Sharp optimal target-functional bound under the strict potential gap
`Φ (pole N) < Φ (pole (N + 1))`. -/
theorem targetFunctional_minimalDenom_eventually_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (hΦ : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (hmono : Monotone fun k ↦ Φ (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) (hgap : Φ (pole N) < Φ (pole (N + 1)))
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S in atTop,
      targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ≤
        (1 + ε) ^ S *
          (Real.sqrt (∑' j : {j : ℕ // N ≤ j}, ‖v j.1‖ ^ 2) /
            degreeLENorm c (∏ j : Fin N, (X - C (pole j.1)))) *
          (∏ j : Fin N, ‖pole N - pole j.1‖) / (Φ (pole N)) ^ S := by
  have hpole_cof : Tendsto (fun k ↦ ‖pole k‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ hpole
  have hΦN_pos : 0 < Φ (pole N) := hΦ.2.2.2.1 (pole N)
  have hP_eq : ∏ j ∈ Finset.range N, (X - C (pole j)) = ∏ j : Fin N, (X - C (pole j.1)) :=
    finset_range_prod_eq_fin_prod N fun j ↦ X - C (pole j)
  filter_upwards [eventually_ge_atTop (N + 1), hQ₀,
    hΦ.eventually_prod_sub_div_norm_nodal_le_of_lt hpole_inj hpole hmono hN_pot hgap hε]
    with S hS hQ₀S hbound
  have hS1 : 1 ≤ S := by omega
  have hcard : N < (Ξ S).card := by rw [(hΦ.2.2.1 S hS1).1]; omega
  have hB_nn : 0 ≤ (1 + ε) ^ S *
      ‖(∏ j : Fin N, (X - C (pole j.1))).eval (pole N)‖ / (Φ (pole N)) ^ S := by positivity
  have hle := targetFunctional_minimalDenom_le_of_finset_of_bound hpole_cof horth hv
    (hΞ S hS1) hcard hQ₀S (Finset.range N) (by simp) hB_nn (fun i hi ↦ by
      rw [hP_eq]
      exact hbound i (by simpa using hi))
  rw [hP_eq, tsum_compl_range_eq_tsum_ge, ← prod_norm_sub_eq_norm_eval_prod] at hle
  refine hle.trans_eq ?_
  ring

/-- General reordering form of the sharp optimal target-functional bound: without requiring a strict
potential gap `Φ (pole N) < Φ (pole (N + 1))`, there exists a permutation `σ : Equiv.Perm ℕ` fixing
`{0, …, N - 1}` and preserving the monotone potential ordering `Φ (pole (σ k)) = Φ (pole k)` for
which the sharp bound holds for every `ε > 0`. -/
theorem exists_perm_targetFunctional_minimalDenom_eventually_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (hΦ : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (hmono : Monotone fun k ↦ Φ (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N))
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ σ : Equiv.Perm ℕ, (∀ j < N, σ j = j) ∧ (∀ k, Φ (pole (σ k)) = Φ (pole k)) ∧
      Monotone (fun k ↦ Φ (pole (σ k))) ∧
      ∀ ε > 0, ∀ᶠ S in atTop,
        targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ≤
          (1 + ε) ^ S *
            (Real.sqrt (∑' j : {j : ℕ // N ≤ j}, ‖v (σ j.1)‖ ^ 2) /
              degreeLENorm c (∏ j : Fin N, (X - C (pole (σ j.1))))) *
            (∏ j : Fin N, ‖pole (σ N) - pole (σ j.1)‖) / (Φ (pole (σ N))) ^ S := by
  let P : ℂ[X] := ∏ j : Fin N, (X - C (pole j.1))
  have htend_Φ : Tendsto (fun k ↦ Φ (pole k)) atTop atTop := hΦ.tendsto_poles_atTop hpole
  obtain ⟨σ, hσ_fix, hσ_Φ, hσ_tie⟩ :=
    exists_perm_tiebreak_at htend_Φ N (fun k ↦ ‖P.eval (pole k)‖)
  have hmono_σ : Monotone (fun k ↦ Φ (pole (σ k))) := fun a b hab ↦ by
    dsimp only; rw [hσ_Φ a, hσ_Φ b]; exact hmono hab
  refine ⟨σ, hσ_fix, hσ_Φ, hmono_σ, fun ε hε ↦ ?_⟩
  have hP_σ : (∏ j : Fin N, (X - C (pole (σ j.1)))) = P := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hσ_fix j.1 j.isLt]
  have hP_range : (∏ j ∈ Finset.range N, (X - C ((pole ∘ σ) j))) =
      ∏ j : Fin N, (X - C (pole (σ j.1))) :=
    finset_range_prod_eq_fin_prod N fun j ↦ X - C (pole (σ j))
  have hstrict_ex : ∃ m : ℕ, N < m ∧ Φ (pole N) < Φ (pole m) := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend_Φ.eventually (eventually_gt_atTop (Φ (pole N))))
    exact ⟨max (N + 1) M, by omega, hM _ (le_max_right _ _)⟩
  let m₀ : ℕ := Nat.find hstrict_ex
  have hm₀_spec : N < m₀ ∧ Φ (pole N) < Φ (pole m₀) := Nat.find_spec hstrict_ex
  let ν : ℕ := m₀ - N
  have hNν_eq : N + ν = m₀ := Nat.add_sub_of_le hm₀_spec.1.le
  have hgap_σ : Φ (pole (σ N)) < Φ (pole (σ (N + ν))) := by
    rw [hσ_Φ N, hσ_Φ (N + ν), hNν_eq]; exact hm₀_spec.2
  have htie_σ : ∀ m : ℕ, N ≤ m → m < N + ν →
      ‖(∏ j : Fin N, (X - C (pole (σ j.1)))).eval (pole (σ m))‖ ≤
        ‖(∏ j : Fin N, (X - C (pole (σ j.1)))).eval (pole (σ N))‖ := by
    intro m hm1 hm2
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt
    · exact le_rfl
    · have hm_lt_find : m < Nat.find hstrict_ex := by
        change m < m₀; rw [← hNν_eq]; exact hm2
      have hnot : ¬ (N < m ∧ Φ (pole N) < Φ (pole m)) := Nat.find_min hstrict_ex hm_lt_find
      have hle_m : Φ (pole m) ≤ Φ (pole N) := not_lt.mp fun hlt ↦ hnot ⟨hm_gt, hlt⟩
      have heq_m : Φ (pole (σ m)) = Φ (pole (σ N)) := by
        rw [hσ_Φ m, hσ_Φ N]
        exact le_antisymm hle_m (hmono hm1)
      rw [hP_σ]
      exact hσ_tie m hm_gt heq_m
  have hpole_σ_inj : Function.Injective (pole ∘ σ) := hpole_inj.comp σ.injective
  have hpole_σ_cof : Tendsto (fun k ↦ ‖(pole ∘ σ) k‖) cofinite atTop := by
    have hcof : Tendsto (fun k ↦ ‖pole k‖) cofinite atTop := Nat.cofinite_eq_atTop.symm ▸ hpole
    exact hcof.comp σ.injective.tendsto_cofinite
  have hpole_σ_top : Tendsto (fun k ↦ ‖(pole ∘ σ) k‖) atTop atTop :=
    Nat.cofinite_eq_atTop ▸ hpole_σ_cof
  have horth_σ : Pairwise fun i j ↦ ⟪(v ∘ σ) i, (v ∘ σ) j⟫_ℂ = 0 := fun i j hij ↦
    horth (σ.injective.ne hij)
  have hv_σ : Summable fun i ↦ ‖(v ∘ σ) i‖ ^ 2 := hv.comp_injective σ.injective
  have hΞ_σ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range (pole ∘ σ) := fun S hS μ' hμ' ⟨k, hk⟩ ↦
    hΞ S hS μ' hμ' ⟨σ k, hk⟩
  have hN_pot_σ : sSup (Φ '' K) < Φ ((pole ∘ σ) N) := by
    change sSup (Φ '' K) < Φ (pole (σ N)); rwa [hσ_Φ N]
  have hu_eq : meromorphicPoleMap (pole ∘ σ) (v ∘ σ) = meromorphicPoleMap pole v :=
    funext fun μ ↦ meromorphicPoleMap_comp_equiv σ pole v μ
  have hΦN_pos : 0 < Φ (pole (σ N)) := hΦ.2.2.2.1 (pole (σ N))
  filter_upwards [eventually_ge_atTop (N + 1), hQ₀,
    hΦ.eventually_prod_sub_div_norm_nodal_le hpole_σ_inj hpole_σ_top hmono_σ hN_pot_σ
      hgap_σ htie_σ hε] with S hS hQ₀S hbound
  have hS1 : 1 ≤ S := by omega
  have hcard : N < (Ξ S).card := by rw [(hΦ.2.2.1 S hS1).1]; omega
  have hQ₀S_σ : IsMinimalDenom (Ξ S) (meromorphicPoleMap (pole ∘ σ) (v ∘ σ)) c (Q₀ S) := by
    rwa [hu_eq]
  have hB_nn : 0 ≤ (1 + ε) ^ S *
      ‖(∏ j : Fin N, (X - C (pole (σ j.1)))).eval (pole (σ N))‖ /
        (Φ (pole (σ N))) ^ S := by positivity
  have hle := targetFunctional_minimalDenom_le_of_finset_of_bound hpole_σ_cof horth_σ hv_σ
    (hΞ_σ S hS1) hcard hQ₀S_σ (Finset.range N) (by simp) hB_nn (fun i hi ↦ by
      rw [hP_range]
      exact hbound i (by simpa using hi))
  rw [hu_eq, hP_range, tsum_compl_range_eq_tsum_ge,
    ← prod_norm_sub_eq_norm_eval_prod (fun k ↦ pole (σ k)) N (pole (σ N))] at hle
  refine hle.trans_eq ?_
  dsimp only [Function.comp_apply]
  ring

end OptimalTargetFunctional

/-! ### Section 2: Denominator Decay at the First `N` Poles -/

section DenominatorDecay

private lemma lagrangeBasis_fin_mem_degreeLE {N : ℕ} {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (j : Fin N) :
    Lagrange.basis (Finset.univ : Finset (Fin N)) (fun i : Fin N ↦ pole i.1) j ∈
      Polynomial.degreeLE ℂ N := by
  have hinj : Set.InjOn (fun i : Fin N ↦ pole i.1) (Finset.univ : Finset (Fin N)) :=
    fun a _ b _ h ↦ Fin.ext (hpole_inj h)
  rw [Polynomial.mem_degreeLE, Lagrange.degree_basis hinj (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin]
  exact WithBot.coe_le_coe.mpr (Nat.sub_le N 1)

private lemma inner_dividedDiff_meromorphicPoleMap_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {pole : ℕ → ℂ}
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) {v : ℕ → V}
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    {Ξ : Finset ℂ} (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) {N : ℕ} (hN : N < Ξ.card)
    {P Q : ℂ[X]} (hP : P ∈ Polynomial.degreeLE ℂ N) (hQ : Q ∈ Polynomial.degreeLE ℂ N) :
    ⟪Lagrange.moduleDividedDiff Ξ id (fun μ ↦ P.eval μ • meromorphicPoleMap pole v μ),
        Lagrange.moduleDividedDiff Ξ id (fun μ ↦ Q.eval μ • meromorphicPoleMap pole v μ)⟫_ℂ =
      ∑' k : ℕ,
        (((‖v k‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole k)‖ ^ 2 : ℝ) : ℂ) *
          starRingEnd ℂ (P.eval (pole k)) * Q.eval (pole k)) := by
  have hpole_cof : Tendsto (fun k ↦ ‖pole k‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ hpole
  let a : ℕ → ℂ := fun k ↦ P.eval (pole k) / (Lagrange.nodal Ξ id).eval (pole k)
  let b : ℕ → ℂ := fun k ↦ Q.eval (pole k) / (Lagrange.nodal Ξ id).eval (pole k)
  have hDP : Lagrange.moduleDividedDiff Ξ id
        (fun μ ↦ P.eval μ • meromorphicPoleMap pole v μ) = ∑' k : ℕ, a k • v k :=
    moduleDividedDiff_meromorphicPoleMap_of_orthogonal hpole_cof horth hv hΞ hP hN
  have hDQ : Lagrange.moduleDividedDiff Ξ id
        (fun μ ↦ Q.eval μ • meromorphicPoleMap pole v μ) = ∑' k : ℕ, b k • v k :=
    moduleDividedDiff_meromorphicPoleMap_of_orthogonal hpole_cof horth hv hΞ hQ hN
  have ha_sum : Summable fun k : ℕ ↦ a k • v k :=
    summable_dividedDiffTerm_of_orthogonal hpole_cof horth hv hΞ hP hN
  have hb_sum : Summable fun k : ℕ ↦ b k • v k :=
    summable_dividedDiffTerm_of_orthogonal hpole_cof horth hv hΞ hQ hN
  have houter : ⟪∑' k : ℕ, a k • v k, ∑' k : ℕ, b k • v k⟫_ℂ =
      ∑' k : ℕ, ⟪∑' m : ℕ, a m • v m, b k • v k⟫_ℂ :=
    (innerSL ℂ (∑' k : ℕ, a k • v k)).map_tsum hb_sum
  rw [hDP, hDQ, houter]
  refine tsum_congr fun k ↦ ?_
  have hinner_r : ⟪b k • v k, ∑' m : ℕ, a m • v m⟫_ℂ =
      ∑' m : ℕ, ⟪b k • v k, a m • v m⟫_ℂ :=
    (innerSL ℂ (b k • v k)).map_tsum ha_sum
  have hinner_k : ⟪∑' m : ℕ, a m • v m, b k • v k⟫_ℂ =
      starRingEnd ℂ (∑' m : ℕ, ⟪b k • v k, a m • v m⟫_ℂ) := by
    rw [← inner_conj_symm, hinner_r]
  rw [hinner_k, tsum_eq_single k]
  · have hv_sq : ⟪v k, v k⟫_ℂ = ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; exact inner_self_eq_norm_sq_to_K (v k)
    rw [inner_smul_left, inner_smul_right, hv_sq, map_mul, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
    have hnod_sq :
        starRingEnd ℂ ((Lagrange.nodal Ξ id).eval (pole k)) *
          (Lagrange.nodal Ξ id).eval (pole k) =
        ((‖(Lagrange.nodal Ξ id).eval (pole k)‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.conj_mul]; norm_cast
    dsimp only [a, b]
    rw [map_div₀]
    by_cases hnod0 : (Lagrange.nodal Ξ id).eval (pole k) = 0
    · exfalso
      rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at hnod0
      obtain ⟨μ', hμ', hsub⟩ := hnod0
      exact hΞ μ' hμ' ⟨k, sub_eq_zero.mp hsub⟩
    · have hconj_ne : starRingEnd ℂ ((Lagrange.nodal Ξ id).eval (pole k)) ≠ 0 :=
        (_root_.map_ne_zero (starRingEnd ℂ)).mpr hnod0
      rw [Complex.ofReal_div, ← hnod_sq]
      field_simp [hnod0, hconj_ne]
  · intro m hmk
    rw [inner_smul_left, inner_smul_right, horth hmk.symm, mul_zero, mul_zero]

private lemma summable_cross_term {V : Type*} [NormedAddCommGroup V]
    {pole : ℕ → ℂ} (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop)
    {v : ℕ → V} (hv : Summable fun i ↦ ‖v i‖ ^ 2) {Ξ : Finset ℂ} {N : ℕ}
    (hN : N < Ξ.card) {P Q : ℂ[X]} (hP : P ∈ Polynomial.degreeLE ℂ N)
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) :
    Summable fun k : ℕ ↦
      (((‖v k‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole k)‖ ^ 2 : ℝ) : ℂ) *
        starRingEnd ℂ (P.eval (pole k)) * Q.eval (pole k)) := by
  have hpole_cof : Tendsto (fun k ↦ ‖pole k‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ hpole
  obtain ⟨MP, _, hMP⟩ := exists_norm_eval_div_nodal_le hpole_cof hP hN
  obtain ⟨MQ, _, hMQ⟩ := exists_norm_eval_div_nodal_le hpole_cof hQ hN
  refine Summable.of_norm_bounded (hv.mul_left (MP * MQ)) fun k ↦ ?_
  have h1 : ‖P.eval (pole k) / (Lagrange.nodal Ξ id).eval (pole k)‖ ≤ MP := hMP k
  have h2 : ‖Q.eval (pole k) / (Lagrange.nodal Ξ id).eval (pole k)‖ ≤ MQ := hMQ k
  rw [norm_div] at h1 h2
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    RCLike.norm_conj]
  calc (‖v k‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole k)‖ ^ 2) *
          ‖P.eval (pole k)‖ * ‖Q.eval (pole k)‖
      = (‖P.eval (pole k)‖ / ‖(Lagrange.nodal Ξ id).eval (pole k)‖) *
          (‖Q.eval (pole k)‖ / ‖(Lagrange.nodal Ξ id).eval (pole k)‖) * ‖v k‖ ^ 2 := by ring
    _ ≤ (MP * MQ) * ‖v k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)) (sq_nonneg _)

private lemma norm_tsum_tail_cross_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {pole : ℕ → ℂ}
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) {v : ℕ → V}
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    {Ξ : Finset ℂ} (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) {N : ℕ} (hN : N < Ξ.card)
    {P Q : ℂ[X]} (hP : P ∈ Polynomial.degreeLE ℂ N) (hQ : Q ∈ Polynomial.degreeLE ℂ N)
    {M : ℝ} (hM : 0 ≤ M)
    (hPM : ∀ k : ℕ, N ≤ k → ‖P.eval (pole k)‖ / ‖(Lagrange.nodal Ξ id).eval (pole k)‖ ≤ M) :
    ‖∑' k : {k : ℕ // N ≤ k},
        (((‖v k.1‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole k.1)‖ ^ 2 : ℝ) : ℂ) *
          starRingEnd ℂ (P.eval (pole k.1)) * Q.eval (pole k.1))‖ ≤
      M * Real.sqrt (∑' k : {k : ℕ // N ≤ k}, ‖v k.1‖ ^ 2) *
        targetFunctional Ξ (meromorphicPoleMap pole v) Q := by
  have hpole_cof : Tendsto (fun k ↦ ‖pole k‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ hpole
  let a : {k : ℕ // N ≤ k} → ℝ := fun k ↦
    (‖v k.1‖ / ‖(Lagrange.nodal Ξ id).eval (pole k.1)‖) * ‖P.eval (pole k.1)‖
  let b : {k : ℕ // N ≤ k} → ℝ := fun k ↦
    (‖v k.1‖ / ‖(Lagrange.nodal Ξ id).eval (pole k.1)‖) * ‖Q.eval (pole k.1)‖
  have hsum_c : Summable fun k : {k : ℕ // N ≤ k} ↦
      (((‖v k.1‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole k.1)‖ ^ 2 : ℝ) : ℂ) *
        starRingEnd ℂ (P.eval (pole k.1)) * Q.eval (pole k.1)) :=
    (summable_cross_term hpole hv hN hP hQ).comp_injective Subtype.val_injective
  have ha_sq : Summable fun k : {k : ℕ // N ≤ k} ↦ a k ^ 2 := by
    have hfull := summable_norm_dividedDiffTerm_sq_of_orthogonal hpole_cof hv hP hN
    refine (hfull.comp_injective Subtype.val_injective).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, a]; rw [mul_pow, div_pow]
  have hb_sq : Summable fun k : {k : ℕ // N ≤ k} ↦ b k ^ 2 := by
    have hfull := summable_norm_dividedDiffTerm_sq_of_orthogonal hpole_cof hv hQ hN
    refine (hfull.comp_injective Subtype.val_injective).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, b]; rw [mul_pow, div_pow]
  have hab_sum : Summable fun k : {k : ℕ // N ≤ k} ↦ a k * b k :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (by positivity))
      (fun k ↦ by nlinarith [sq_nonneg (a k - b k)])
      ((ha_sq.add hb_sq).mul_left (1 / 2))
  have hnorm_eq : ∀ k : {k : ℕ // N ≤ k},
      ‖(((‖v k.1‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole k.1)‖ ^ 2 : ℝ) : ℂ) *
          starRingEnd ℂ (P.eval (pole k.1)) * Q.eval (pole k.1))‖ = a k * b k := fun k ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      RCLike.norm_conj]
    dsimp only [a, b]; ring
  have h1 : ‖∑' k : {k : ℕ // N ≤ k},
        (((‖v k.1‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole k.1)‖ ^ 2 : ℝ) : ℂ) *
          starRingEnd ℂ (P.eval (pole k.1)) * Q.eval (pole k.1))‖ ≤
      ∑' k : {k : ℕ // N ≤ k}, a k * b k := by
    have hnorm_sum : Summable fun k : {k : ℕ // N ≤ k} ↦
        ‖(((‖v k.1‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole k.1)‖ ^ 2 : ℝ) : ℂ) *
          starRingEnd ℂ (P.eval (pole k.1)) * Q.eval (pole k.1))‖ :=
      hab_sum.congr fun k ↦ (hnorm_eq k).symm
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans_eq (tsum_congr hnorm_eq)
  have hcs_sq : (∑' k : {k : ℕ // N ≤ k}, a k * b k) ^ 2 ≤
      (∑' k : {k : ℕ // N ≤ k}, a k ^ 2) * (∑' k : {k : ℕ // N ≤ k}, b k ^ 2) := by
    refine le_of_tendsto_of_tendsto (hab_sum.hasSum.pow 2)
      (Tendsto.mul ha_sq.hasSum hb_sq.hasSum) (Eventually.of_forall fun s ↦ ?_)
    exact Finset.sum_mul_sq_le_sq_mul_sq s a b
  have ha_le : ∑' k : {k : ℕ // N ≤ k}, a k ^ 2 ≤
      M ^ 2 * ∑' k : {k : ℕ // N ≤ k}, ‖v k.1‖ ^ 2 := by
    rw [← tsum_mul_left]
    refine ha_sq.tsum_le_tsum (fun k ↦ ?_) ((summable_subtype_norm_sq hv _).mul_left (M ^ 2))
    have hkM : (‖P.eval (pole k.1)‖ / ‖(Lagrange.nodal Ξ id).eval (pole k.1)‖) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hPM k.1 k.2) 2
    calc a k ^ 2 = (‖P.eval (pole k.1)‖ / ‖(Lagrange.nodal Ξ id).eval (pole k.1)‖) ^ 2 *
            ‖v k.1‖ ^ 2 := by dsimp only [a]; ring
      _ ≤ M ^ 2 * ‖v k.1‖ ^ 2 := mul_le_mul_of_nonneg_right hkM (sq_nonneg _)
  have hb_le : ∑' k : {k : ℕ // N ≤ k}, b k ^ 2 ≤
      targetFunctional Ξ (meromorphicPoleMap pole v) Q ^ 2 := by
    rw [targetFunctional_sq_meromorphicPoleMap hpole_cof horth hv hΞ hQ hN]
    let g : ℕ → ℝ := fun k ↦
      (‖v k‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole k)‖ ^ 2) * ‖Q.eval (pole k)‖ ^ 2
    have hg_sum : Summable g := summable_norm_dividedDiffTerm_sq_of_orthogonal hpole_cof hv hQ hN
    let e : {k : ℕ // k ∉ Finset.range N} ≃ {k : ℕ // N ≤ k} :=
      Equiv.subtypeEquivRight fun k ↦ by simp
    have hbg : (∑' k : {k : ℕ // N ≤ k}, b k ^ 2) =
        ∑' k : ↑(Finset.range N : Set ℕ)ᶜ, g k.1 := by
      rw [← e.tsum_eq]
      exact tsum_congr fun k ↦ by
        change b ⟨k.1, _⟩ ^ 2 = g k.1; dsimp only [b, g]; rw [mul_pow, div_pow]
    rw [hbg, ← hg_sum.sum_add_tsum_compl (s := Finset.range N)]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ by dsimp only [g]; positivity)
  have htail_nn : 0 ≤ ∑' k : {k : ℕ // N ≤ k}, ‖v k.1‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hab_nn : 0 ≤ ∑' k : {k : ℕ // N ≤ k}, a k * b k :=
    tsum_nonneg fun k ↦ mul_nonneg (by positivity) (by positivity)
  have h2 : (∑' k : {k : ℕ // N ≤ k}, a k * b k) ^ 2 ≤
      (M * Real.sqrt (∑' k : {k : ℕ // N ≤ k}, ‖v k.1‖ ^ 2) *
        targetFunctional Ξ (meromorphicPoleMap pole v) Q) ^ 2 := by
    calc (∑' k : {k : ℕ // N ≤ k}, a k * b k) ^ 2
        ≤ (∑' k : {k : ℕ // N ≤ k}, a k ^ 2) * (∑' k : {k : ℕ // N ≤ k}, b k ^ 2) := hcs_sq
      _ ≤ (M ^ 2 * ∑' k : {k : ℕ // N ≤ k}, ‖v k.1‖ ^ 2) *
            targetFunctional Ξ (meromorphicPoleMap pole v) Q ^ 2 :=
          mul_le_mul ha_le hb_le (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (M * Real.sqrt (∑' k : {k : ℕ // N ≤ k}, ‖v k.1‖ ^ 2) *
            targetFunctional Ξ (meromorphicPoleMap pole v) Q) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt htail_nn]
  exact h1.trans ((sq_le_sq₀ hab_nn (mul_nonneg (mul_nonneg hM (Real.sqrt_nonneg _))
    (targetFunctional_nonneg _ _ _))).mp h2)

/-- Intermediate nodal-ratio bound for the denominator evaluated at the first `N` poles:
under nonzero residues `∀ j : Fin N, v j.1 ≠ 0` and `sSup (Φ '' K) < Φ (pole N)`, for each
`j : Fin N` there exists `C_j > 0` (independent of `S` and `ε`) such that for every `ε > 0`,
eventually in `S`,
`‖(Q₀ S).eval (pole j.1)‖ ≤ C_j * (1 + ε) ^ (2 * S) * ‖ω_{Ξ_S}(pole j.1)‖ ^ 2 / Φ (pole N) ^ (2*S)`.
-/
theorem exists_norm_eval_minimalDenom_eventually_le_nodal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (hΦ : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (hmono : Monotone fun k ↦ Φ (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) (hv_ne : ∀ j : Fin N, v j.1 ≠ 0)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S))
    (j : Fin N) :
    ∃ C_j > 0, ∀ ε > 0, ∀ᶠ S in atTop,
      ‖(Q₀ S).eval (pole j.1)‖ ≤
        C_j * (1 + ε) ^ (2 * S) * ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2 /
          (Φ (pole N)) ^ (2 * S) := by
  let L : ℂ[X] := Lagrange.basis (Finset.univ : Finset (Fin N)) (fun i : Fin N ↦ pole i.1) j
  have hL_mem : L ∈ Polynomial.degreeLE ℂ N := lagrangeBasis_fin_mem_degreeLE hpole_inj j
  have hinj_fin : Set.InjOn (fun i : Fin N ↦ pole i.1) (Finset.univ : Finset (Fin N)) :=
    fun a _ b _ h ↦ Fin.ext (hpole_inj h)
  have hL_self : L.eval (pole j.1) = 1 :=
    Lagrange.eval_basis_self hinj_fin (Finset.mem_univ j)
  have hL_ne : ∀ i : Fin N, i ≠ j → L.eval (pole i.1) = 0 := fun i hij ↦
    Lagrange.eval_basis_of_ne (v := fun k : Fin N ↦ pole k.1) hij.symm (Finset.mem_univ i)
  obtain ⟨C_J, hC_J_pos, hC_J⟩ := exists_targetFunctional_minimalDenom_eventually_le hΦ hpole
    hmono horth hv hΞ hN_pot c hQ₀
  obtain ⟨C_L, hC_L_nn, hC_L⟩ :=
    hΦ.exists_eventually_eval_div_norm_nodal_le hpole hmono hN_pot hL_mem
  have hvj_pos : 0 < ‖v j.1‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hv_ne j)) 2
  have hΦN_pos : 0 < Φ (pole N) := hΦ.2.2.2.1 (pole N)
  let tail_sqrt : ℝ := Real.sqrt (∑' k : {k : ℕ // N ≤ k}, ‖v k.1‖ ^ 2)
  let C_num : ℝ := C_J ^ 2 * degreeLENorm c L + C_L * tail_sqrt * C_J
  let C_j : ℝ := (C_num + 1) / ‖v j.1‖ ^ 2
  have hC_num_nn : 0 ≤ C_num := add_nonneg
    (mul_nonneg (sq_nonneg C_J) (degreeLENorm_nonneg c L))
    (mul_nonneg (mul_nonneg hC_L_nn (Real.sqrt_nonneg _)) hC_J_pos.le)
  have hC_j_pos : 0 < C_j := div_pos (by linarith) hvj_pos
  refine ⟨C_j, hC_j_pos, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (N + 1), hQ₀, hC_J ε hε, hC_L ε hε]
    with S hS hQ₀S hJS hLS
  have hS1 : 1 ≤ S := by omega
  have hcard : N < (Ξ S).card := by rw [(hΦ.2.2.1 S hS1).1]; omega
  let f : ℕ → ℂ := fun k ↦
    (((‖v k‖ ^ 2 / ‖(Lagrange.nodal (Ξ S) id).eval (pole k)‖ ^ 2 : ℝ) : ℂ) *
      starRingEnd ℂ (L.eval (pole k)) * (Q₀ S).eval (pole k))
  have hf_sum : Summable f :=
    summable_cross_term hpole hv hcard hL_mem hQ₀S.mem_degreeLE
  have hstat := hQ₀S.inner_moduleDividedDiff_eq hL_mem
  rw [inner_dividedDiff_meromorphicPoleMap_eq hpole horth hv (hΞ S hS1) hcard hL_mem
    hQ₀S.mem_degreeLE] at hstat
  have hsplit : (∑' k : ℕ, f k) =
      (∑ k ∈ Finset.range N, f k) + ∑' k : {k : ℕ // N ≤ k}, f k.1 := by
    rw [← hf_sum.sum_add_tsum_compl (s := Finset.range N)]
    congr 1
    let e : {k : ℕ // k ∉ Finset.range N} ≃ {k : ℕ // N ≤ k} :=
      Equiv.subtypeEquivRight fun k ↦ by simp
    exact e.tsum_eq fun k ↦ f k.1
  have hhead : (∑ k ∈ Finset.range N, f k) =
      (((‖v j.1‖ ^ 2 / ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2 : ℝ) : ℂ) *
        (Q₀ S).eval (pole j.1)) := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.sum_eq_single j]
    · simp only [f, hL_self, map_one, mul_one]
    · intro i _ hij
      simp only [f, hL_ne i hij, map_zero, mul_zero, zero_mul]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hhead_eq : (((‖v j.1‖ ^ 2 /
        ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2 : ℝ) : ℂ) * (Q₀ S).eval (pole j.1)) =
      ((targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ^ 2 : ℝ) : ℂ) *
          c.inner ⟨L, hL_mem⟩ ⟨Q₀ S, hQ₀S.mem_degreeLE⟩ -
        ∑' k : {k : ℕ // N ≤ k}, f k.1 := by
    have hstat' : (∑ k ∈ Finset.range N, f k) + ∑' k : {k : ℕ // N ≤ k}, f k.1 =
        ((targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ^ 2 : ℝ) : ℂ) *
          c.inner ⟨L, hL_mem⟩ ⟨Q₀ S, hQ₀S.mem_degreeLE⟩ := by
      rw [← hsplit]; exact hstat
    rw [hhead] at hstat'
    exact eq_sub_of_add_eq hstat'
  have hterm1 : ‖((targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ^ 2 : ℝ) : ℂ) *
        c.inner ⟨L, hL_mem⟩ ⟨Q₀ S, hQ₀S.mem_degreeLE⟩‖ ≤
      (C_J ^ 2 * degreeLENorm c L) *
        ((1 + ε) ^ (2 * S) / (Φ (pole N)) ^ (2 * S)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hcs := norm_inner_le_degreeLENorm c ⟨L, hL_mem⟩ ⟨Q₀ S, hQ₀S.mem_degreeLE⟩
    rw [hQ₀S.degreeLENorm_eq_one, mul_one] at hcs
    have hJS_sq : targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ^ 2 ≤
        C_J ^ 2 * ((1 + ε) ^ (2 * S) / (Φ (pole N)) ^ (2 * S)) := by
      calc targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ^ 2
          ≤ (C_J * (1 + ε) ^ S / (Φ (pole N)) ^ S) ^ 2 :=
            pow_le_pow_left₀ (targetFunctional_nonneg _ _ _) hJS 2
        _ = C_J ^ 2 * ((1 + ε) ^ (2 * S) / (Φ (pole N)) ^ (2 * S)) := by
            rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm S 2]; ring
    calc targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ^ 2 *
            ‖c.inner ⟨L, hL_mem⟩ ⟨Q₀ S, hQ₀S.mem_degreeLE⟩‖
        ≤ (C_J ^ 2 * ((1 + ε) ^ (2 * S) / (Φ (pole N)) ^ (2 * S))) *
            degreeLENorm c L :=
          mul_le_mul hJS_sq hcs (norm_nonneg _) (by positivity)
      _ = (C_J ^ 2 * degreeLENorm c L) *
            ((1 + ε) ^ (2 * S) / (Φ (pole N)) ^ (2 * S)) := by ring
  have hterm2 : ‖∑' k : {k : ℕ // N ≤ k}, f k.1‖ ≤
      (C_L * tail_sqrt * C_J) * ((1 + ε) ^ (2 * S) / (Φ (pole N)) ^ (2 * S)) := by
    have hM_nn : 0 ≤ C_L * (1 + ε) ^ S / (Φ (pole N)) ^ S := by positivity
    have htail := norm_tsum_tail_cross_le hpole horth hv (hΞ S hS1) hcard hL_mem
      hQ₀S.mem_degreeLE hM_nn hLS
    calc ‖∑' k : {k : ℕ // N ≤ k}, f k.1‖
        ≤ (C_L * (1 + ε) ^ S / (Φ (pole N)) ^ S) * tail_sqrt *
            targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) := htail
      _ ≤ (C_L * (1 + ε) ^ S / (Φ (pole N)) ^ S) * tail_sqrt *
            (C_J * (1 + ε) ^ S / (Φ (pole N)) ^ S) :=
          mul_le_mul_of_nonneg_left hJS (mul_nonneg hM_nn (Real.sqrt_nonneg _))
      _ = (C_L * tail_sqrt * C_J) * ((1 + ε) ^ (2 * S) / (Φ (pole N)) ^ (2 * S)) := by
          rw [two_mul, pow_add, pow_add]; ring
  have hmain : (‖v j.1‖ ^ 2 / ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2) *
        ‖(Q₀ S).eval (pole j.1)‖ ≤
      (C_num + 1) * ((1 + ε) ^ (2 * S) / (Φ (pole N)) ^ (2 * S)) := by
    have hnorm_lhs : ‖(((‖v j.1‖ ^ 2 /
          ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2 : ℝ) : ℂ) * (Q₀ S).eval (pole j.1))‖ =
        (‖v j.1‖ ^ 2 / ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2) *
          ‖(Q₀ S).eval (pole j.1)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [← hnorm_lhs, hhead_eq]
    have hsub_le := (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
    have hpow_nn : 0 ≤ (1 + ε) ^ (2 * S) / (Φ (pole N)) ^ (2 * S) := by positivity
    calc ‖((targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) ^ 2 : ℝ) : ℂ) *
            c.inner ⟨L, hL_mem⟩ ⟨Q₀ S, hQ₀S.mem_degreeLE⟩ - ∑' k : {k : ℕ // N ≤ k}, f k.1‖
        ≤ C_num * ((1 + ε) ^ (2 * S) / (Φ (pole N)) ^ (2 * S)) := by
          dsimp only [C_num]; linarith
      _ ≤ (C_num + 1) * ((1 + ε) ^ (2 * S) / (Φ (pole N)) ^ (2 * S)) :=
          mul_le_mul_of_nonneg_right (by linarith) hpow_nn
  have hnod_pos : 0 < ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.mpr ?_) 2
    rw [Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
    intro μ' hμ'
    exact sub_ne_zero.mpr fun heq ↦ hΞ S hS1 μ' hμ' ⟨j.1, heq⟩
  have hmul := mul_le_mul_of_nonneg_left hmain (div_nonneg hnod_pos.le hvj_pos.le)
  have hlhs_simp : (‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2 / ‖v j.1‖ ^ 2) *
      ((‖v j.1‖ ^ 2 / ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2) *
        ‖(Q₀ S).eval (pole j.1)‖) = ‖(Q₀ S).eval (pole j.1)‖ := by
    have hv_ne_norm : ‖v j.1‖ ≠ 0 := norm_ne_zero_iff.mpr (hv_ne j)
    have hnod_ne_norm : ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ≠ 0 := by
      intro h0; rw [h0] at hnod_pos; norm_num at hnod_pos
    field_simp [hv_ne_norm, hnod_ne_norm]
  rw [hlhs_simp] at hmul
  exact hmul.trans_eq (by dsimp only [C_j]; ring)

/-- Exponential potential-ratio decay of a minimal denominator `Q₀ S` at each of the first `N`
poles `pole j.1` (`j : Fin N`), under nonzero residues `∀ j : Fin N, v j.1 ≠ 0` and
`sSup (Φ '' K) < Φ (pole N)`. -/
theorem exists_norm_eval_minimalDenom_eventually_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (hΦ : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (hmono : Monotone fun k ↦ Φ (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) (hv_ne : ∀ j : Fin N, v j.1 ≠ 0)
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S))
    (j : Fin N) :
    ∃ C_j > 0, ∀ ε > 0, ∀ᶠ S in atTop,
      ‖(Q₀ S).eval (pole j.1)‖ ≤
        C_j * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ (2 * S) := by
  obtain ⟨C_j, hC_j_pos, hC_j⟩ := exists_norm_eval_minimalDenom_eventually_le_nodal hΦ hpole_inj
    hpole hmono horth hv hΞ hN_pot hv_ne c hQ₀ j
  have hΦN_pos : 0 < Φ (pole N) := hΦ.2.2.2.1 (pole N)
  refine ⟨C_j, hC_j_pos, fun ε hε ↦ ?_⟩
  filter_upwards [hC_j ε hε,
    hΦ.eventually_norm_nodal_le_pow (isCompact_singleton (x := pole j.1)) hε] with S hnod_eval hnod
  have hnod_sq : ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2 ≤
      (1 + ε) ^ (2 * S) * (Φ (pole j.1)) ^ (2 * S) := by
    have h1 := hnod (pole j.1) (Set.mem_singleton _)
    calc ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2
        ≤ (((1 + ε) * Φ (pole j.1)) ^ S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (1 + ε) ^ (2 * S) * (Φ (pole j.1)) ^ (2 * S) := by
          rw [← pow_mul, mul_comm S 2, mul_pow]
  calc ‖(Q₀ S).eval (pole j.1)‖
      ≤ C_j * (1 + ε) ^ (2 * S) * ‖(Lagrange.nodal (Ξ S) id).eval (pole j.1)‖ ^ 2 /
          (Φ (pole N)) ^ (2 * S) := hnod_eval
    _ ≤ C_j * (1 + ε) ^ (2 * S) * ((1 + ε) ^ (2 * S) * (Φ (pole j.1)) ^ (2 * S)) /
          (Φ (pole N)) ^ (2 * S) := by gcongr
    _ = C_j * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ (2 * S) := by
        rw [div_pow, show 4 * S = 2 * S + 2 * S by omega, pow_add]; ring

end DenominatorDecay

/-! ### Section 3: Fixed-Degree Pole Localization -/

section PoleLocalization

private lemma tendsto_norm_eval_minimalDenom_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (hΦ : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (hmono : Monotone fun k ↦ Φ (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) (hv_ne : ∀ j : Fin N, v j.1 ≠ 0)
    (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S))
    (j : Fin N) :
    Tendsto (fun S ↦ ‖(Q₀ S).eval (pole j.1)‖) atTop (𝓝 0) := by
  obtain ⟨C_j, hC_j_pos, hC_j⟩ := exists_norm_eval_minimalDenom_eventually_le hΦ hpole_inj
    hpole hmono horth hv hΞ hN_pot hv_ne c hQ₀ j
  have hΦj_pos : 0 < Φ (pole j.1) := hΦ.2.2.2.1 (pole j.1)
  have hΦN_pos : 0 < Φ (pole N) := hΦ.2.2.2.1 (pole N)
  set r : ℝ := Φ (pole j.1) / Φ (pole N)
  have hr_pos : 0 < r := div_pos hΦj_pos hΦN_pos
  have hr_lt : r < 1 := (div_lt_one hΦN_pos).mpr (hsep j)
  let ρ : ℝ := (1 + r) / 2
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hr_lt_ρ : r < ρ := by dsimp only [ρ]; linarith
  let ε : ℝ := Real.sqrt (ρ / r) - 1
  have hratio_gt : 1 < ρ / r := (one_lt_div hr_pos).mpr hr_lt_ρ
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have hsqrt_gt : 1 < Real.sqrt (ρ / r) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hratio_gt
    linarith
  have hbase_eq : (1 + ε) ^ 2 * r = ρ := by
    have h1ε : 1 + ε = Real.sqrt (ρ / r) := by dsimp only [ε]; ring
    rw [h1ε, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hr_pos.ne']
  have hρ_tend : Tendsto (fun S : ℕ ↦ C_j * (ρ ^ 2) ^ S) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ)
      (by nlinarith [hr_pos])).const_mul C_j
    rw [mul_zero] at h0; exact h0
  refine squeeze_zero_norm' ?_ hρ_tend
  filter_upwards [hC_j ε hε_pos] with S hS
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine hS.trans_eq ?_
  calc C_j * (1 + ε) ^ (4 * S) * r ^ (2 * S)
      = C_j * (((1 + ε) ^ 2 * r) ^ 2) ^ S := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have h4 : 2 * 2 * S = 4 * S := by omega
        rw [h4]; ring
    _ = C_j * (ρ ^ 2) ^ S := by rw [hbase_eq]

private lemma pigeonhole_minimalDenom {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (hΦ : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (hmono : Monotone fun k ↦ Φ (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) (hv_ne : ∀ j : Fin N, v j.1 ≠ 0)
    (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    (∀ᶠ S in atTop, (Q₀ S).natDegree = N ∧ (Q₀ S).roots.card = N) ∧
    (∃ C' : Fin N → ℝ, (∀ j : Fin N, 0 < C' j) ∧
      ∀ᶠ S in atTop,
        (∃ σ : Fin N → ℂ, Multiset.ofList (List.ofFn σ) = (Q₀ S).roots ∧
          ∀ j : Fin N, ‖σ j - pole j.1‖ ≤ C' j * ‖(Q₀ S).eval (pole j.1)‖) ∧
        (∀ j : Fin N, ∃ ξ ∈ (Q₀ S).roots, ‖ξ - pole j.1‖ ≤ C' j * ‖(Q₀ S).eval (pole j.1)‖)) ∧
    (∀ ⦃E : Set ℂ⦄, IsCompact E → Disjoint E (Set.range fun j : Fin N ↦ pole j.1) →
      ∃ δ_E > 0, ∀ᶠ S in atTop, ∀ μ ∈ E, δ_E ≤ ‖(Q₀ S).eval μ‖) :=
  pigeonhole_simple_root_localization c (lam := fun j : Fin N ↦ pole j.1)
    (fun _ _ h ↦ Fin.ext (hpole_inj h))
    (hQ₀.mono fun _ h ↦ h.mem_degreeLE) (hQ₀.mono fun _ h ↦ h.degreeLENorm_eq_one)
    (fun j ↦ tendsto_norm_eval_minimalDenom_zero hΦ hpole_inj hpole hmono horth hv hΞ hN_pot
      hv_ne hsep c hQ₀ j)

private lemma sSup_exteriorGreenPotential_eq_logCapacity {K : Set ℂ}
    (hK : Complex.IsAdmissibleCompactDomain K) :
    sSup (Complex.exteriorGreenPotential K '' K) = Complex.logCapacity K := by
  have himg : Complex.exteriorGreenPotential K '' K = {Complex.logCapacity K} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact Complex.exteriorGreenPotential_of_mem hz
    · rintro rfl; obtain ⟨z, hz⟩ := hK.nonempty
      exact ⟨z, hz, Complex.exteriorGreenPotential_of_mem hz⟩
  rw [himg, csSup_singleton]

/-- Under nonzero residues on the first `N` poles and strict potential separation
`∀ j : Fin N, Φ (pole j.1) < Φ (pole N)`, a minimal denominator `Q₀ S` eventually has exact
degree `N` and `N` roots (counted with multiplicity). -/
theorem eventually_natDegree_minimalDenom_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (hΦ : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (hmono : Monotone fun k ↦ Φ (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) (hv_ne : ∀ j : Fin N, v j.1 ≠ 0)
    (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∀ᶠ S in atTop, (Q₀ S).natDegree = N ∧ (Q₀ S).roots.card = N :=
  (pigeonhole_minimalDenom hΦ hpole_inj hpole hmono horth hv hΞ hN_pot hv_ne hsep c hQ₀).1

/-- Fixed-degree pole convergence: under nonzero residues on the first `N` poles and strict
potential separation `∀ j : Fin N, Φ (pole j.1) < Φ (pole N)`, there exist constants `C j > 0`
(independent of `S` and `ε`) such that for every `ε > 0`, eventually in `S`, each of the first `N`
poles `pole j.1` is approximated by a root of `Q₀ S` (and hence in `minRootDist`) at
rate `C j * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ (2 * S)`. -/
theorem minRootDist_minimalDenom_eventually_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (hΦ : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (hmono : Monotone fun k ↦ Φ (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) (hv_ne : ∀ j : Fin N, v j.1 ≠ 0)
    (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ C : Fin N → ℝ, (∀ j : Fin N, 0 < C j) ∧ ∀ ε > 0, ∀ᶠ S in atTop, ∀ j : Fin N,
      (∃ ξ ∈ (Q₀ S).roots,
        ‖ξ - pole j.1‖ ≤ C j * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ (2 * S)) ∧
      minRootDist (Q₀ S) (pole j.1) ≤
        ENNReal.ofReal (C j * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ (2 * S)) := by
  obtain ⟨C', hC'_pos, hev_loc⟩ :=
    (pigeonhole_minimalDenom hΦ hpole_inj hpole hmono horth hv hΞ hN_pot hv_ne hsep c hQ₀).2.1
  choose C_eval hC_eval_pos hC_eval using fun j : Fin N ↦
    exists_norm_eval_minimalDenom_eventually_le hΦ hpole_inj hpole hmono horth hv hΞ hN_pot
      hv_ne c hQ₀ j
  refine ⟨fun j ↦ C' j * C_eval j, fun j ↦ mul_pos (hC'_pos j) (hC_eval_pos j), fun ε hε ↦ ?_⟩
  have hev_eval : ∀ᶠ S in atTop, ∀ j : Fin N,
      ‖(Q₀ S).eval (pole j.1)‖ ≤
        C_eval j * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ (2 * S) :=
    eventually_all.mpr fun j ↦ hC_eval j ε hε
  filter_upwards [hev_loc, hev_eval] with S ⟨_, hroots⟩ heval j
  obtain ⟨ξ, hξ_mem, hξ_le⟩ := hroots j
  have hΦ_nn : 0 ≤ Φ (pole j.1) / Φ (pole N) :=
    div_nonneg (hΦ.2.2.2.1 (pole j.1)).le (hΦ.2.2.2.1 (pole N)).le
  have hdist : ‖ξ - pole j.1‖ ≤
      (C' j * C_eval j) * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ (2 * S) := by
    calc ‖ξ - pole j.1‖
        ≤ C' j * ‖(Q₀ S).eval (pole j.1)‖ := hξ_le
      _ ≤ C' j * (C_eval j * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ (2 * S)) :=
          mul_le_mul_of_nonneg_left (heval j) (hC'_pos j).le
      _ = (C' j * C_eval j) * (1 + ε) ^ (4 * S) * (Φ (pole j.1) / Φ (pole N)) ^ (2 * S) := by
          ring
  refine ⟨⟨ξ, hξ_mem, hdist⟩, ?_⟩
  exact (minRootDist_le_of_mem_roots hξ_mem (pole j.1)).trans
    (ENNReal.ofReal_le_ofReal hdist)

/-- Walsh Fejér-point specialization of fixed-degree pole convergence for poles inside an admissible
compact planar domain `K`: every pole `pole j.1 ∈ K` (`j : Fin N`) is approximated at exponential
rate `(Complex.logCapacity K / Complex.exteriorGreenPotential K (pole N)) ^ (2 * S)`. -/
theorem minRootDist_minimalDenom_fejerFinset_eventually_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} (hK : Complex.IsAdmissibleCompactDomain K)
    {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop)
    (hmono : Monotone fun k ↦ Complex.exteriorGreenPotential K (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Complex.fejerFinset K S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : Complex.logCapacity K < Complex.exteriorGreenPotential K (pole N))
    (hv_ne : ∀ j : Fin N, v j.1 ≠ 0)
    (hsep : ∀ j : Fin N,
      Complex.exteriorGreenPotential K (pole j.1) < Complex.exteriorGreenPotential K (pole N))
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop,
      IsMinimalDenom (Complex.fejerFinset K S) (meromorphicPoleMap pole v) c (Q₀ S)) :
    ∃ C : Fin N → ℝ, (∀ j : Fin N, 0 < C j) ∧ ∀ ε > 0, ∀ᶠ S in atTop,
      ∀ j : Fin N, pole j.1 ∈ K →
        (∃ ξ ∈ (Q₀ S).roots,
          ‖ξ - pole j.1‖ ≤
            C j * (1 + ε) ^ (4 * S) *
              (Complex.logCapacity K / Complex.exteriorGreenPotential K (pole N)) ^ (2 * S)) ∧
        minRootDist (Q₀ S) (pole j.1) ≤
          ENNReal.ofReal (C j * (1 + ε) ^ (4 * S) *
            (Complex.logCapacity K / Complex.exteriorGreenPotential K (pole N)) ^ (2 * S)) := by
  have hΦ := isNodalPotential_fejerFinset hK
  obtain ⟨C, hC_pos, hev⟩ := minRootDist_minimalDenom_eventually_le hΦ hpole_inj hpole hmono
    horth hv hΞ ((sSup_exteriorGreenPotential_eq_logCapacity hK).symm ▸ hN_pot) hv_ne hsep c hQ₀
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  filter_upwards [hev ε hε] with S hS j hjK
  simpa only [Complex.exteriorGreenPotential_of_mem hjK] using hS j

end PoleLocalization

/-! ### Section 4: Fixed-Degree Approximation Error and Uniform Convergence -/

section ErrorConvergence

/-- Fixed-degree rational approximation error bound on any compact set `E : Set ℂ` disjoint from
`Set.range pole`: there exists `C_E > 0` (independent of `S` and `ε`) such that for every `ε > 0`,
eventually in `S`, every `μ ∈ E` satisfies
`‖u μ - rationalInterpolant (Ξ S) u (Q₀ S) μ‖ ≤ C_E * (1 + ε) ^ (2 * S) * (Φ μ / Φ (pole N)) ^ S`.
-/
theorem exists_error_rationalInterpolant_eventually_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (hΦ : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (hmono : Monotone fun k ↦ Φ (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) (hv_ne : ∀ j : Fin N, v j.1 ≠ 0)
    (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S))
    {E : Set ℂ} (hE : IsCompact E) (hdisj : Disjoint E (Set.range pole)) :
    ∃ C_E > 0, ∀ ε > 0, ∀ᶠ S in atTop, ∀ μ ∈ E,
      ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ‖ ≤
        C_E * (1 + ε) ^ (2 * S) * (Φ μ / Φ (pole N)) ^ S := by
  have hpole_cof : Tendsto (fun k ↦ ‖pole k‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ hpole
  obtain ⟨δ_pole, hδ_pole_pos, hδ_pole⟩ :=
    exists_pos_le_norm_pole_sub_of_isCompact hpole_cof hE hdisj
  have hdisj_fin : Disjoint E (Set.range fun j : Fin N ↦ pole j.1) :=
    hdisj.mono_right (by rintro z ⟨j, hj⟩; exact ⟨j.1, hj⟩)
  obtain ⟨δ_Q, hδ_Q_pos, hev_Q⟩ :=
    (pigeonhole_minimalDenom hΦ hpole_inj hpole hmono horth hv hΞ hN_pot hv_ne hsep c hQ₀).2.2
      hE hdisj_fin
  obtain ⟨C_J, hC_J_pos, hC_J⟩ := exists_targetFunctional_minimalDenom_eventually_le hΦ hpole
    hmono horth hv hΞ hN_pot c hQ₀
  let C_E : ℝ := C_J / (δ_Q * δ_pole)
  have hC_E_pos : 0 < C_E := div_pos hC_J_pos (mul_pos hδ_Q_pos hδ_pole_pos)
  have hΦN_pos : 0 < Φ (pole N) := hΦ.2.2.2.1 (pole N)
  refine ⟨C_E, hC_E_pos, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (N + 1), hQ₀, hev_Q, hC_J ε hε,
    hΦ.eventually_norm_nodal_le_pow hE hε] with S hS hQ₀S hQ_low hJS hnod μ hμ
  have hS1 : 1 ≤ S := by omega
  have hcard : N < (Ξ S).card := by rw [(hΦ.2.2.1 S hS1).1]; omega
  have hQμ_ge : δ_Q ≤ ‖(Q₀ S).eval μ‖ := hQ_low μ hμ
  have hQμ_ne : (Q₀ S).eval μ ≠ 0 := norm_pos_iff.mp (hδ_Q_pos.trans_le hQμ_ge)
  have herr := norm_meromorphicPoleMap_sub_inv_smul_moduleInterpolate_le hpole_cof horth hv
    (hΞ S hS1) hQ₀S.mem_degreeLE hcard hQμ_ne hδ_pole_pos (hδ_pole μ hμ)
  rw [← rationalInterpolant_apply, ← targetFunctional_eq_norm_moduleDividedDiff] at herr
  have hΦμ_pos : 0 < Φ μ := hΦ.2.2.2.1 μ
  have hnod_μ : ‖(Lagrange.nodal (Ξ S) id).eval μ‖ ≤ ((1 + ε) * Φ μ) ^ S := hnod μ hμ
  have hden_le : δ_Q * δ_pole ≤ ‖(Q₀ S).eval μ‖ * δ_pole :=
    mul_le_mul_of_nonneg_right hQμ_ge hδ_pole_pos.le
  have hfrac_le : ‖(Lagrange.nodal (Ξ S) id).eval μ‖ / (‖(Q₀ S).eval μ‖ * δ_pole) ≤
      ((1 + ε) * Φ μ) ^ S / (δ_Q * δ_pole) :=
    div_le_div₀ (by positivity) hnod_μ (mul_pos hδ_Q_pos hδ_pole_pos) hden_le
  calc ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ‖
      ≤ (‖(Lagrange.nodal (Ξ S) id).eval μ‖ / (‖(Q₀ S).eval μ‖ * δ_pole)) *
          targetFunctional (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) := herr
    _ ≤ (((1 + ε) * Φ μ) ^ S / (δ_Q * δ_pole)) * (C_J * (1 + ε) ^ S / (Φ (pole N)) ^ S) :=
        mul_le_mul hfrac_le hJS (targetFunctional_nonneg _ _ _) (by positivity)
    _ = C_E * (1 + ε) ^ (2 * S) * (Φ μ / Φ (pole N)) ^ S := by
        dsimp only [C_E]
        rw [mul_pow, div_pow, two_mul, pow_add]
        ring

/-- Uniform convergence of fixed-degree minimal rational interpolants on any compact subset
`E ⊆ {μ : ℂ | Φ μ < Φ (pole N)} \ Set.range pole`. -/
theorem tendstoUniformlyOn_rationalInterpolant_fixed_degree {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ} {Ξ : ℕ → Finset ℂ} {Φ : ℂ → ℝ}
    (hΦ : IsNodalPotential K Ξ Φ) {pole : ℕ → ℂ} (hpole_inj : Function.Injective pole)
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (hmono : Monotone fun k ↦ Φ (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : sSup (Φ '' K) < Φ (pole N)) (hv_ne : ∀ j : Fin N, v j.1 ≠ 0)
    (hsep : ∀ j : Fin N, Φ (pole j.1) < Φ (pole N))
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)) {Q₀ : ℕ → ℂ[X]}
    (hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S))
    {E : Set ℂ} (hE : IsCompact E) (hE_sub : E ⊆ {μ : ℂ | Φ μ < Φ (pole N)} \ Set.range pole) :
    TendstoUniformlyOn
      (fun S μ ↦ rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ)
      (meromorphicPoleMap pole v) atTop E := by
  rw [Metric.tendstoUniformlyOn_iff]
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · intro _ _; exact Eventually.of_forall fun _ _ hμ ↦ False.elim hμ
  have hdisj : Disjoint E (Set.range pole) :=
    Set.disjoint_left.mpr fun _ hμ ↦ (hE_sub hμ).2
  obtain ⟨C_E, hC_E_pos, hC_E⟩ := exists_error_rationalInterpolant_eventually_le hΦ hpole_inj
    hpole hmono horth hv hΞ hN_pot hv_ne hsep c hQ₀ hE hdisj
  have hΦ_cont : Continuous Φ := hΦ.2.2.2.2.1
  obtain ⟨μ₀, hμ₀E, hμ₀_max⟩ := hE.exists_isMaxOn hE_ne hΦ_cont.continuousOn
  have hΦμ₀_pos : 0 < Φ μ₀ := hΦ.2.2.2.1 μ₀
  have hΦN_pos : 0 < Φ (pole N) := hΦ.2.2.2.1 (pole N)
  set r : ℝ := Φ μ₀ / Φ (pole N)
  have hr_pos : 0 < r := div_pos hΦμ₀_pos hΦN_pos
  have hr_lt : r < 1 := (div_lt_one hΦN_pos).mpr (hE_sub hμ₀E).1
  let ρ : ℝ := (1 + r) / 2
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hr_lt_ρ : r < ρ := by dsimp only [ρ]; linarith
  let ε₀ : ℝ := Real.sqrt (ρ / r) - 1
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    have hsqrt_gt : 1 < Real.sqrt (ρ / r) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hr_pos).mpr hr_lt_ρ)
    linarith
  have hbase : (1 + ε₀) ^ 2 * r = ρ := by
    have h1 : 1 + ε₀ = Real.sqrt (ρ / r) := by dsimp only [ε₀]; ring
    rw [h1, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hr_pos.ne']
  have htend_ρ : Tendsto (fun S : ℕ ↦ C_E * ρ ^ S) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul C_E
    rw [mul_zero] at h0; exact h0
  intro δ hδ
  filter_upwards [hC_E ε₀ hε₀_pos, htend_ρ.eventually (gt_mem_nhds hδ)] with S hS hsmall μ hμ
  rw [dist_eq_norm]
  have hratio_le : Φ μ / Φ (pole N) ≤ r :=
    div_le_div_of_nonneg_right (hμ₀_max hμ) hΦN_pos.le
  have hpow_le : (Φ μ / Φ (pole N)) ^ S ≤ r ^ S :=
    pow_le_pow_left₀ (div_nonneg (hΦ.2.2.2.1 μ).le hΦN_pos.le) hratio_le S
  calc ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ‖
      ≤ C_E * (1 + ε₀) ^ (2 * S) * (Φ μ / Φ (pole N)) ^ S := hS μ hμ
    _ ≤ C_E * (1 + ε₀) ^ (2 * S) * r ^ S := by gcongr
    _ = C_E * ρ ^ S := by
        rw [← hbase, mul_pow, ← pow_mul]; ring
    _ < δ := hsmall

/-- Walsh Fejér-point specialization of fixed-degree error convergence on any compact subset
`E ⊆ K \ Set.range pole` of an admissible compact planar domain `K`, giving the simplified rate
`C_E * ((1 + ε) ^ 2 * Complex.logCapacity K / Complex.exteriorGreenPotential K (pole N)) ^ S`. -/
theorem exists_error_minimalRationalInterpolant_fejerFinset_eventually_le {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {K : Set ℂ}
    (hK : Complex.IsAdmissibleCompactDomain K) {pole : ℕ → ℂ}
    (hpole_inj : Function.Injective pole) (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop)
    (hmono : Monotone fun k ↦ Complex.exteriorGreenPotential K (pole k))
    {v : ℕ → V} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    (hΞ : ∀ S ≥ 1, ∀ μ' ∈ Complex.fejerFinset K S, μ' ∉ Set.range pole)
    {N : ℕ} (hN_pot : Complex.logCapacity K < Complex.exteriorGreenPotential K (pole N))
    (hv_ne : ∀ j : Fin N, v j.1 ≠ 0)
    (hsep : ∀ j : Fin N,
      Complex.exteriorGreenPotential K (pole j.1) < Complex.exteriorGreenPotential K (pole N))
    (c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N))
    {E : Set ℂ} (hE : IsCompact E) (hE_sub : E ⊆ K \ Set.range pole) :
    ∃ C_E > 0, ∀ ε > 0, ∀ᶠ S in atTop, ∀ μ ∈ E,
      ‖meromorphicPoleMap pole v μ -
          minimalRationalInterpolant (Complex.fejerFinset K S)
            (meromorphicPoleMap pole v) c μ‖ ≤
        C_E * ((1 + ε) ^ 2 * Complex.logCapacity K /
          Complex.exteriorGreenPotential K (pole N)) ^ S := by
  have hΦ := isNodalPotential_fejerFinset hK
  have hdisj : Disjoint E (Set.range pole) :=
    Set.disjoint_left.mpr fun _ hμ ↦ (hE_sub hμ).2
  have hQ₀ : ∀ᶠ S in atTop, IsMinimalDenom (Complex.fejerFinset K S)
      (meromorphicPoleMap pole v) c
      (minimalDenom (Complex.fejerFinset K S) (meromorphicPoleMap pole v) c) :=
    Eventually.of_forall fun S ↦ isMinimalDenom_minimalDenom _ _ c
  obtain ⟨C_E, hC_E_pos, hC_E⟩ := exists_error_rationalInterpolant_eventually_le hΦ hpole_inj
    hpole hmono horth hv hΞ ((sSup_exteriorGreenPotential_eq_logCapacity hK).symm ▸ hN_pot)
    hv_ne hsep c hQ₀ hE hdisj
  refine ⟨C_E, hC_E_pos, fun ε hε ↦ ?_⟩
  filter_upwards [hC_E ε hε] with S hS μ hμ
  have hμK : μ ∈ K := (hE_sub hμ).1
  rw [minimalRationalInterpolant_apply]
  refine (hS μ hμ).trans_eq ?_
  rw [Complex.exteriorGreenPotential_of_mem hμK, mul_div_assoc, mul_pow, ← pow_mul, mul_assoc]

end ErrorConvergence

end Papers.arxiv_1905_12954
