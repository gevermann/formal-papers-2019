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

public import Papers.arxiv_1905_12954.MinimalRationalInterpolant
public import Papers.arxiv_1905_12954.NodalPotentials

import PaperLib.Analysis.Complex.LogarithmicCapacity.PolyaArea

/-!
# Capacity Counterexample (Discrepancy 3) and Variable-Degree Residue Sharpness

Provides compiling examples on concrete Hilbert spaces (`lp (fun _ : ℕ ↦ ℂ) 2`) and the closed
unit disc with Fejér points (`Complex.fejerFinset`) related to Davide Pradovera, *Interpolatory
rational model order reduction of parametric problems lacking uniform inf-sup stability*
(`RMOR.tex`, `arXiv:1905.12954v2`):

1. **Discrepancy 3 (`counterexample_limsup_contains_curve`)**: convergence in logarithmic capacity
   `Cap(A_k) → 0` does not prevent the upper limit `⋂_l ⋃_{k ≥ l} A_k` from containing a full
   continuous curve `[0, 1] ⊆ ℂ` (typewriter sequence).
2. **Routine nonvanishing-residue sharpness (`counterexample_zero_residue_variable_degree`)**:
   when `v_0 = 0` (removable point rather than a true simple pole), even with `N_k → ∞`,
   `N_k < S_k`, Fejér nodes, and `monomialInnerCore 0`, minimal denominators have
   `minRootDist(Q_k, λ_0) = 2` for all `k` (illustrating sharpness of the explicit `v j ≠ 0`
   binder, not a source erratum).

## Main declarations

* `counterexample_limsup_contains_curve`
* `counterexample_zero_residue_variable_degree`

## Source correspondence

* `RMOR.tex` and `README.md` (`## Formalization Notes`):
  - Discrepancy 3 (Section 3.3.1, lines 532–536, following Theorem 11):
    `counterexample_limsup_contains_curve`.
  - Routine sharpness of the explicit simple-pole hypothesis `v j ≠ 0` (Section 3.2.1, Theorem 9
    `\label{th:poles_notN}`): `counterexample_zero_residue_variable_degree`.
-/

public section

namespace Papers.arxiv_1905_12954

open Filter Metric Polynomial Set Topology
open scoped ENNReal InnerProductSpace lp Polynomial Real

section SharedHelpers

private abbrev L2SeqW : Type := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def lpBasisW (n : ℕ) : L2SeqW :=
  lp.single 2 n (1 : ℂ)

private lemma norm_lpBasisW (n : ℕ) : ‖lpBasisW n‖ = 1 := by
  dsimp only [lpBasisW]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

private lemma lpBasisW_ne_zero (n : ℕ) : lpBasisW n ≠ 0 := fun h0 ↦ by
  have h1 := norm_lpBasisW n; rw [h0, norm_zero] at h1; norm_num at h1

private lemma norm_fejerFinset_closedBall_zero_oneW {S : ℕ} {μ' : ℂ}
    (hμ' : μ' ∈ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S) : ‖μ'‖ = 1 := by
  rw [Complex.fejerFinset_def, Finset.mem_image] at hμ'
  rcases hμ' with ⟨k, _, rfl⟩
  rw [Complex.fejerNode_closedBall_zero_one]
  have hre : ((2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ))).re = 0 := by
    have h1 : 2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ) =
        (((2 * Real.pi * (k : ℝ) / (S : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma exteriorGreenPotential_closedBall_zero_oneW (z : ℂ) :
    Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) z = max 1 ‖z‖ := by
  rw [Complex.exteriorGreenPotential_closedBall (0 : ℂ) zero_lt_one z, sub_zero]

private def stdDiskPoleW : ℕ → ℂ
  | 0 => 0
  | n + 1 => ((n + 2 : ℕ) : ℂ)

private lemma norm_stdDiskPoleW_succ (m : ℕ) : ‖stdDiskPoleW (m + 1)‖ = (m : ℝ) + 2 := by
  have hcast : stdDiskPoleW (m + 1) = (((m : ℝ) + 2 : ℝ) : ℂ) := by
    simp only [stdDiskPoleW]; push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma stdDiskPoleW_injective : Function.Injective stdDiskPoleW := by
  rintro (_ | i) (_ | j) hij
  · rfl
  · have hre := congrArg Complex.re hij
    simp [stdDiskPoleW] at hre; linarith [Nat.cast_nonneg (α := ℝ) j]
  · have hre := congrArg Complex.re hij
    simp [stdDiskPoleW] at hre; linarith [Nat.cast_nonneg (α := ℝ) i]
  · simp only [stdDiskPoleW, add_left_inj, Nat.cast_inj] at hij; exact congrArg Nat.succ hij

private lemma stdDiskPoleW_norm_tendsto : Tendsto (fun n ↦ ‖stdDiskPoleW n‖) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨⌈max B 0⌉₊ + 1, fun n hn ↦ ?_⟩
  rcases Nat.exists_eq_add_of_le (by omega : 1 ≤ n) with ⟨m, rfl⟩
  rw [add_comm 1 m, norm_stdDiskPoleW_succ]
  linarith [le_max_left B 0, Nat.le_ceil (max B 0),
    Nat.cast_le (α := ℝ).mpr (by omega : ⌈max B 0⌉₊ ≤ m)]

private lemma stdDiskPoleW_potential_monotone :
    Monotone (fun n ↦
      Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) (stdDiskPoleW n)) := by
  have hval : ∀ n,
      Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) (stdDiskPoleW n) =
        (n + 1 : ℝ) := fun n ↦ by
    cases n with
    | zero => rw [exteriorGreenPotential_closedBall_zero_oneW]; simp [stdDiskPoleW]
    | succ m =>
      rw [exteriorGreenPotential_closedBall_zero_oneW, norm_stdDiskPoleW_succ,
        max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      push_cast; ring
  exact fun a b hab ↦ by dsimp only; rw [hval a, hval b]; linarith [Nat.cast_le (α := ℝ).mpr hab]

private lemma fejerFinset_closedBall_notMem_range_stdDiskPoleW {S : ℕ} {μ' : ℂ}
    (hμ' : μ' ∈ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S) :
    μ' ∉ Set.range stdDiskPoleW := by
  rintro ⟨_ | m, rfl⟩ <;> have hn := norm_fejerFinset_closedBall_zero_oneW hμ'
  · simp [stdDiskPoleW] at hn
  · rw [norm_stdDiskPoleW_succ] at hn; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma isNodalPotential_unitDiskW :
    IsNodalPotential (Metric.closedBall (0 : ℂ) 1)
      (fun S ↦ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S)
      (Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1)) :=
  isNodalPotential_fejerFinset (Complex.isAdmissibleCompactDomain_closedBall 0 zero_lt_one)

end SharedHelpers

/-! ### 1. Discrepancy 3 Counterexample (Limsup Capacity-Zero Set Containing a Curve) -/

section Discrepancy3

/-- Limsup curve-containment counterexample: convergence of logarithmic capacities
`Complex.logCapacity (A k) → 0` for uniformly bounded subsets `A k ⊆ Complex.ofReal '' Set.Icc 0 1`
does not exclude the nonconstant continuous curve `Complex.ofReal '' Set.Icc 0 1` from the limsup
`⋂ l : ℕ, ⋃ k ≥ l, A k`, whereas every tail intersection `⋂ k ≥ l, A k` excludes it. -/
theorem counterexample_limsup_contains_curve :
    ∃ A : ℕ → Set ℂ,
      (∀ k, A k ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1) ∧
      Tendsto (fun k ↦ Complex.logCapacity (A k)) atTop (𝓝 0) ∧
      ContinuousOn (Complex.ofReal : ℝ → ℂ) (Set.Icc (0 : ℝ) 1) ∧
      ((0 : ℝ) : ℂ) ≠ ((1 : ℝ) : ℂ) ∧
      (Complex.ofReal '' Set.Icc (0 : ℝ) 1) ⊆ (⋂ l : ℕ, ⋃ k ≥ l, A k) ∧
      ∀ l : ℕ, ¬ ((Complex.ofReal '' Set.Icc (0 : ℝ) 1) ⊆ ⋂ k ≥ l, A k) := by
  obtain ⟨A, hsub, hcap, heq⟩ := Complex.exists_typewriter_tendsto_logCapacity_zero_iInter_iUnion
  have hseg_bdd : Bornology.IsBounded (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isBounded
  refine ⟨A, hsub, hcap, Complex.continuous_ofReal.continuousOn, by norm_num, heq.symm.subset,
    fun l ↦ Complex.not_curve_subset_biInter_of_tendsto_logCapacity_zero zero_le_one
      Complex.continuous_ofReal.continuousOn (by norm_num)
      (Eventually.of_forall fun k ↦ hseg_bdd.subset (hsub k)) hcap l⟩

end Discrepancy3

/-! ### 2. Variable-Degree Nonvanishing-Residue Sharpness Example -/

section ZeroResidueSharpnessVariableDegree

private lemma X_sub_C_mem_degreeLEW {N : ℕ} (hN : 1 ≤ N) (a : ℂ) :
    (Polynomial.X - Polynomial.C a : ℂ[X]) ∈ Polynomial.degreeLE ℂ N :=
  Polynomial.mem_degreeLE.mpr ((Polynomial.degree_X_sub_C_le a).trans (WithBot.coe_le_coe.mpr hN))

private lemma degreeLENorm_monomialInnerCore_zero_X_sub_twoW {N : ℕ} (hN : 1 ≤ N) :
    degreeLENorm (monomialInnerCore 0 N) (Polynomial.X - Polynomial.C 2) =
      Real.sqrt 5 := by
  rw [degreeLENorm_monomialInnerCore_zero_of_mem (X_sub_C_mem_degreeLEW hN 2)]
  have hsub : (Polynomial.X - Polynomial.C (2 : ℂ)).support ⊆ Finset.range 2 := fun k hk ↦ by
    rw [Finset.mem_range]; have hle := Polynomial.le_natDegree_of_mem_supp k hk
    rw [Polynomial.natDegree_X_sub_C] at hle; omega
  refine (sq_eq_sq₀ (Polynomial.l2Norm_nonneg _) (Real.sqrt_nonneg 5)).mp ?_
  rw [Polynomial.sq_l2Norm_eq_sum_of_support_subset (Polynomial.X - Polynomial.C (2 : ℂ)) hsub,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Finset.sum_range_succ, Finset.sum_range_one]
  simp [Polynomial.coeff_X]; norm_num

/-- Variable-degree sharpness example for the explicit simple-pole hypothesis `v j ≠ 0`: on
`ℓ²(ℕ, ℂ)` over the closed unit disc with Fejér points and shifted monomial norms
`monomialInnerCore 0`, taking `N k = k + 1`, `S k = k + 2`, `pole 0 = 0`, `pole (n + 1) = n + 2`,
`v 0 = 0`, `v 1 = e₁ ≠ 0`, and `v (n + 2) = 0`, the normalized polynomials
`Q₀ k = (√5)⁻¹ • (X - C 2)` satisfy
`IsMinimalDenom (Ξ (S k)) (meromorphicPoleMap pole v) (c (N k)) (Q₀ k)` for every `k`, while
`minRootDist (Q₀ k) (pole 0) = ENNReal.ofReal 2` for every `k` (failing to converge to `0`). -/
theorem counterexample_zero_residue_variable_degree :
    ∃ (pole : ℕ → ℂ) (v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (N S : ℕ → ℕ) (Q₀ : ℕ → ℂ[X]),
      let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
      let Ξ : ℕ → Finset ℂ := Complex.fejerFinset K
      let Φ : ℂ → ℝ := Complex.exteriorGreenPotential K
      let c : (n : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ n) :=
        monomialInnerCore 0
      IsNodalPotential K Ξ Φ ∧ HasUniformRootBoundsAt c 0 1 1 1 ∧
      Function.Injective pole ∧ Tendsto (fun n ↦ ‖pole n‖) atTop atTop ∧
      Monotone (fun n ↦ Φ (pole n)) ∧ (∀ S' ≥ 1, ∀ μ' ∈ Ξ S', μ' ∉ Set.range pole) ∧
      (Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) ∧ (Summable fun i ↦ ‖v i‖ ^ 2) ∧
      v 0 = 0 ∧ v 1 ≠ 0 ∧ meromorphicPoleMap pole v ≠ 0 ∧
      StrictMono N ∧ StrictMono S ∧ Tendsto N atTop atTop ∧ Tendsto S atTop atTop ∧
      (∀ k, N k < S k) ∧
      (∀ k, IsMinimalDenom (Ξ (S k)) (meromorphicPoleMap pole v) (c (N k)) (Q₀ k)) ∧
      (∀ k, minRootDist (Q₀ k) (pole 0) = ENNReal.ofReal 2) ∧
      ¬ Tendsto (fun k ↦ minRootDist (Q₀ k) (pole 0)) atTop (𝓝 0) := by
  let v : ℕ → L2SeqW | 1 => lpBasisW 1 | _ => 0
  let N : ℕ → ℕ := fun k ↦ k + 1
  let S : ℕ → ℕ := fun k ↦ k + 2
  let Q₀ : ℕ → ℂ[X] := fun k ↦
    (((degreeLENorm (monomialInnerCore 0 (N k))
        (Polynomial.X - Polynomial.C 2))⁻¹ : ℝ) : ℂ) • (Polynomial.X - Polynomial.C 2)
  have hK_adm := Complex.isAdmissibleCompactDomain_closedBall (0 : ℂ) one_pos
  have hpole_cof : Tendsto (fun i ↦ ‖stdDiskPoleW i‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ stdDiskPoleW_norm_tendsto
  have hv_ne1 : ∀ i : ℕ, i ≠ 1 → v i = 0 := fun i hi ↦ by
    rcases i with _ | _ | _ <;> [rfl; exact False.elim (hi rfl); rfl]
  have hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0 := fun i j hij ↦ by
    dsimp only; by_cases hi : i = 1
    · rw [hv_ne1 j (hi ▸ hij.symm), inner_zero_right]
    · rw [hv_ne1 i hi, inner_zero_left]
  have hv_sq : Summable fun i ↦ ‖v i‖ ^ 2 :=
    summable_of_ne_finset_zero (s := ({1} : Finset ℕ)) fun i hi ↦ by
      rw [hv_ne1 i (Finset.notMem_singleton.mp hi), norm_zero, zero_pow two_ne_zero]
  have hu_ne : meromorphicPoleMap stdDiskPoleW v ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (1 : ℂ)
    rw [Pi.zero_apply, meromorphicPoleMap_apply,
      tsum_eq_single (1 : ℕ) (fun i hi ↦ by rw [hv_ne1 i hi, smul_zero]),
      show stdDiskPoleW 1 = 2 from by simp [stdDiskPoleW],
      show ((2 : ℂ) - 1)⁻¹ = 1 by norm_num, one_smul] at h1
    exact lpBasisW_ne_zero 1 h1
  have hmin : ∀ k, IsMinimalDenom (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (S k))
      (meromorphicPoleMap stdDiskPoleW v)
      (monomialInnerCore 0 (N k)) (Q₀ k) := fun k ↦ by
    have hNk : 1 ≤ N k := Nat.succ_pos k
    have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hQ_mem : Q₀ k ∈ Polynomial.degreeLE ℂ (N k) :=
      Submodule.smul_mem _ _ (X_sub_C_mem_degreeLEW hNk 2)
    have hQ_norm : degreeLENorm (monomialInnerCore 0 (N k)) (Q₀ k) = 1 := by
      dsimp only [Q₀]
      rw [degreeLENorm_smul, Complex.norm_real,
        degreeLENorm_monomialInnerCore_zero_X_sub_twoW hNk,
        Real.norm_of_nonneg (inv_nonneg.mpr hsqrt5_pos.le), inv_mul_cancel₀ hsqrt5_pos.ne']
    have hcard : N k < (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (S k)).card := by
      rw [Complex.card_fejerFinset hK_adm (S k)]; dsimp [N, S]; omega
    have hΞ_avoid : ∀ μ' ∈ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (S k),
        μ' ∉ Set.range stdDiskPoleW :=
      fun _ hμ' ↦ fejerFinset_closedBall_notMem_range_stdDiskPoleW hμ'
    have htf_zero : targetFunctional (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (S k))
        (meromorphicPoleMap stdDiskPoleW v) (Q₀ k) = 0 := by
      refine sq_eq_zero_iff.mp ?_
      rw [targetFunctional_eq_norm_moduleDividedDiff,
        norm_moduleDividedDiff_meromorphicPoleMap_sq hpole_cof hv_orth hv_sq hΞ_avoid hQ_mem hcard]
      have hzero : (fun i : ℕ ↦
          (‖v i‖ ^ 2 / ‖(Lagrange.nodal
            (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (S k)) id).eval
              (stdDiskPoleW i)‖ ^ 2) * ‖(Q₀ k).eval (stdDiskPoleW i)‖ ^ 2) = fun _ ↦ 0 := by
        funext i; by_cases hi : i = 1
        · subst hi; rw [show (Q₀ k).eval (stdDiskPoleW 1) = 0 by simp [Q₀, stdDiskPoleW],
            norm_zero, zero_pow two_ne_zero, mul_zero]
        · rw [hv_ne1 i hi, norm_zero, zero_pow two_ne_zero, zero_div, zero_mul]
      rw [hzero, tsum_zero]
    exact ⟨hQ_mem, hQ_norm, fun Q _ _ ↦ htf_zero ▸ targetFunctional_nonneg _ _ Q⟩
  have hdist : ∀ k, minRootDist (Q₀ k) (stdDiskPoleW 0) = ENNReal.ofReal 2 := fun k ↦ by
    have hα_ne :
        (((degreeLENorm (monomialInnerCore 0 (N k))
          (Polynomial.X - Polynomial.C 2))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      rw [degreeLENorm_monomialInnerCore_zero_X_sub_twoW (Nat.succ_pos k)]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
    rw [minRootDist_def,
      show Q₀ k = Polynomial.C (((degreeLENorm (monomialInnerCore 0 (N k))
        (Polynomial.X - Polynomial.C 2))⁻¹ : ℝ) : ℂ) * (Polynomial.X - Polynomial.C 2) from
        Polynomial.smul_eq_C_mul _,
      Polynomial.roots_C_mul _ hα_ne, Polynomial.roots_X_sub_C]
    simp only [Multiset.mem_singleton, iInf_iInf_eq_left, stdDiskPoleW, sub_zero,
      Complex.norm_ofNat]
  have hnot_tend :
      ¬ Tendsto (fun k ↦ minRootDist (Q₀ k) (stdDiskPoleW 0)) atTop (𝓝 0) := fun ht ↦ by
    rw [funext hdist] at ht
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      (tendsto_nhds_unique tendsto_const_nhds ht)
  refine ⟨stdDiskPoleW, v, N, S, Q₀, isNodalPotential_unitDiskW,
    hasUniformRootBoundsAt_monomialInnerCore 0, stdDiskPoleW_injective,
    stdDiskPoleW_norm_tendsto, stdDiskPoleW_potential_monotone,
    fun _ _ _ hμ' ↦ fejerFinset_closedBall_notMem_range_stdDiskPoleW hμ',
    hv_orth, hv_sq, rfl, lpBasisW_ne_zero 1, hu_ne,
    fun _ _ h ↦ Nat.add_lt_add_right h 1, fun _ _ h ↦ Nat.add_lt_add_right h 2,
    (tendsto_add_atTop_nat 1).comp tendsto_id, (tendsto_add_atTop_nat 2).comp tendsto_id,
    fun k ↦ by dsimp [N, S]; omega, hmin, hdist, hnot_tend⟩

end ZeroResidueSharpnessVariableDegree

end Papers.arxiv_1905_12954
