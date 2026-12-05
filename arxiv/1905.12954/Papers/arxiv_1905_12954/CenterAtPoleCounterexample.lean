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
import Mathlib.LinearAlgebra.Lagrange

/-!
# Variable-Degree Counterexample for Pole at the Root-Bound Center (`μ₀ ∈ Λ`, Discrepancy 4)

Provides a compiling counterexample on `lp (fun _ : ℕ ↦ ℂ) 2` and the closed unit disc with Fejér
points (`Complex.fejerFinset`) showing that under abstract uniform root-product bounds
(`HasUniformRootBoundsAt`) at a center `μ₀ ∈ Set.range pole` (with all residues nonzero and
pairwise orthogonal), minimal denominators can stay bounded away from `0` near `μ₀`, preventing
both root convergence to `μ₀` and convergence in logarithmic capacity on `[1/8, 1/4]`.

## Main declarations

* `counterexample_center_at_pole_variable_degree`

## Source correspondence

* `RMOR.tex` and `README.md` (`## Formalization Notes`):
  - Discrepancy 4 (Section 3.1 Assumption 4 `\label{as:with_scale}`, Section 3.2.1 Theorem 9
    `\label{th:poles_notN}`, Section 3.3.1 Theorem 11 `\label{th:error_notN}`):
    `counterexample_center_at_pole_variable_degree`.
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

private lemma inner_lpBasisW_ne {i j : ℕ} (hij : i ≠ j) : ⟪lpBasisW i, lpBasisW j⟫_ℂ = 0 := by
  dsimp only [lpBasisW]
  have h0 : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) i = 0 := by
    simp [lp.single_apply, Ne.symm hij]
  calc ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ), lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)⟫_ℂ
      = starRingEnd ℂ ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ),
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ)⟫_ℂ :=
        (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪(lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) i, (1 : ℂ)⟫_ℂ := by
        rw [lp.inner_single_right]
    _ = 0 := by rw [h0, inner_zero_left, map_zero]

private lemma ofReal_le_minRootDist_of_forall_rootsW {Q : ℂ[X]} {z : ℂ} {B : ℝ}
    (hB : ∀ r ∈ Q.roots, B ≤ ‖r - z‖) :
    ENNReal.ofReal B ≤ minRootDist Q z := by
  rw [minRootDist_def]
  exact le_iInf fun r ↦ le_iInf fun hr ↦ ENNReal.ofReal_le_ofReal (hB r hr)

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

private noncomputable def geomResidueW (n : ℕ) : L2SeqW :=
  (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) • lpBasisW n

private lemma norm_geomResidueW (n : ℕ) : ‖geomResidueW n‖ = (1 / 2 : ℝ) ^ n := by
  dsimp only [geomResidueW]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_lpBasisW, mul_one,
    zpow_neg, zpow_natCast, one_div, inv_pow]

private lemma geomResidueW_ne_zero (n : ℕ) : geomResidueW n ≠ 0 := fun h0 ↦ by
  have h1 := norm_geomResidueW n; rw [h0, norm_zero] at h1
  exact (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n).ne h1

private lemma pairwise_orthogonal_geomResidueW :
    Pairwise fun i j ↦ ⟪geomResidueW i, geomResidueW j⟫_ℂ = 0 := fun i j hij ↦ by
  dsimp only [geomResidueW]
  rw [inner_smul_left, inner_smul_right, inner_lpBasisW_ne hij, mul_zero, mul_zero]

private lemma summable_norm_geomResidueW : Summable fun n ↦ ‖geomResidueW n‖ := by
  have heq : (fun n : ℕ ↦ ‖geomResidueW n‖) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
    ext n; exact norm_geomResidueW n
  rw [heq]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma summable_norm_geomResidueW_sq : Summable fun n ↦ ‖geomResidueW n‖ ^ 2 := by
  have heq : (fun n : ℕ ↦ ‖geomResidueW n‖ ^ 2) = fun n : ℕ ↦ (1 / 4 : ℝ) ^ n := by
    ext n; rw [norm_geomResidueW, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [heq]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma isNodalPotential_unitDiskW :
    IsNodalPotential (Metric.closedBall (0 : ℂ) 1)
      (fun S ↦ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S)
      (Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1)) :=
  isNodalPotential_fejerFinset (Complex.isAdmissibleCompactDomain_closedBall 0 zero_lt_one)

end SharedHelpers

/-! ### Discrepancy 4 Counterexample (Pole at the Root-Bound Center `μ₀ ∈ Λ`) -/

section Discrepancy4

private noncomputable def dblPoleReal (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | m + 1 => (2 : ℝ) ^ (4 ^ (m + 2))

private noncomputable def dblPole (n : ℕ) : ℂ := (dblPoleReal n : ℂ)

private lemma dblPoleReal_succ (m : ℕ) : dblPoleReal (m + 1) = (2 : ℝ) ^ (4 ^ (m + 2)) := rfl

private lemma dblPoleReal_pos_succ (m : ℕ) : (65536 : ℝ) ≤ dblPoleReal (m + 1) := by
  rw [dblPoleReal_succ]
  have hexp : 16 ≤ 4 ^ (m + 2) :=
    (by decide : 16 ≤ 4 ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact (by norm_num : (65536 : ℝ) ≤ (2 : ℝ) ^ 16).trans (pow_le_pow_right₀ one_le_two hexp)

private lemma dblPoleReal_succ_succ (m : ℕ) : dblPoleReal (m + 2) = dblPoleReal (m + 1) ^ 4 := by
  rw [dblPoleReal_succ, dblPoleReal_succ, ← pow_mul, show 4 ^ (m + 2) * 4 = 4 ^ (m + 3) by ring]

private lemma dblPoleReal_strictMono : StrictMono dblPoleReal := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero =>
    rw [show dblPoleReal 0 = 0 from rfl]
    exact lt_of_lt_of_le (by norm_num) (dblPoleReal_pos_succ 0)
  | succ m =>
    rw [dblPoleReal_succ_succ]
    have hm := dblPoleReal_pos_succ m
    have h2 : dblPoleReal (m + 1) < dblPoleReal (m + 1) ^ 2 := by nlinarith
    have h4 : dblPoleReal (m + 1) ^ 2 ≤ (dblPoleReal (m + 1) ^ 2) ^ 2 := by nlinarith
    linarith [show dblPoleReal (m + 1) ^ 4 = (dblPoleReal (m + 1) ^ 2) ^ 2 by ring]

private lemma dblPole_injective : Function.Injective dblPole :=
  Complex.ofReal_injective.comp dblPoleReal_strictMono.injective

private lemma norm_dblPole (n : ℕ) : ‖dblPole n‖ = dblPoleReal n := by
  dsimp only [dblPole]; rw [Complex.norm_real, Real.norm_of_nonneg]
  cases n with
  | zero => simp [dblPoleReal]
  | succ m => linarith [dblPoleReal_pos_succ m]

private lemma dblPoleReal_ge_pow_succ (m : ℕ) : (4 : ℝ) ^ (m + 2) ≤ dblPoleReal (m + 1) := by
  rw [dblPoleReal_succ]
  have hpow : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ r ih =>
      have hk : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ one_le_two
      rw [pow_succ]; push_cast; linarith
  simpa using hpow (4 ^ (m + 2))

private lemma dblPole_norm_tendsto : Tendsto (fun n ↦ ‖dblPole n‖) atTop atTop := by
  simp_rw [norm_dblPole]
  refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨⌈max B 0⌉₊ + 1, fun n hn ↦ ?_⟩
  rcases Nat.exists_eq_add_of_le (by omega : 1 ≤ n) with ⟨m, rfl⟩
  rw [add_comm 1 m]
  have h1 : (m + 1 : ℝ) ≤ (4 : ℝ) ^ (m + 2) := by
    have h4 := Nat.lt_pow_self (a := 4) (by omega : 1 < 4) (n := m + 2)
    have hle : m + 1 ≤ 4 ^ (m + 2) := by omega
    exact_mod_cast hle
  have h2 := dblPoleReal_ge_pow_succ m
  have h3 : B ≤ (m + 1 : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr (by omega : ⌈max B 0⌉₊ ≤ m)
    linarith [le_max_left B 0, Nat.le_ceil (max B 0)]
  linarith

private lemma dblPole_potential_monotone :
    Monotone (fun n ↦ Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) (dblPole n)) :=
  fun i j hij ↦ by
    dsimp only; rw [exteriorGreenPotential_closedBall_zero_oneW,
      exteriorGreenPotential_closedBall_zero_oneW, norm_dblPole, norm_dblPole]
    exact max_le_max_left 1 (dblPoleReal_strictMono.monotone hij)

private lemma fejerFinset_closedBall_notMem_range_dblPole {S : ℕ} {μ' : ℂ}
    (hμ' : μ' ∈ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S) :
    μ' ∉ Set.range dblPole := by
  rintro ⟨i, rfl⟩
  have hn := norm_fejerFinset_closedBall_zero_oneW hμ'
  rw [norm_dblPole] at hn
  cases i with
  | zero => simp [dblPoleReal] at hn
  | succ m => linarith [dblPoleReal_pos_succ m]

private noncomputable def dblWeight (N : ℕ) : ℝ :=
  if N = 0 then 1 else (dblPoleReal N) ^ (-(6 * (N : ℤ)))

private lemma dblWeight_pos (N : ℕ) : 0 < dblWeight N := by
  dsimp only [dblWeight]; split_ifs with hN
  · exact zero_lt_one
  · have hpos : 0 < dblPoleReal N := by
      rcases Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero hN) with ⟨m, rfl⟩
      rw [add_comm 1 m]; linarith [dblPoleReal_pos_succ m]
    exact zpow_pos hpos _

private lemma dblWeight_le_one (N : ℕ) : dblWeight N ≤ 1 := by
  dsimp only [dblWeight]; split_ifs with hN
  · exact le_rfl
  · rcases Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero hN) with ⟨m, rfl⟩
    rw [add_comm 1 m, zpow_neg,
      show 6 * (((m + 1 : ℕ) : ℝ) |> fun _ ↦ ((m + 1 : ℕ) : ℤ)) = ((6 * (m + 1) : ℕ) : ℤ) from
        by push_cast; rfl,
      zpow_natCast]
    have hge : (1 : ℝ) ≤ dblPoleReal (m + 1) := by linarith [dblPoleReal_pos_succ m]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hge)

private lemma sq_dblWeight_succ (N : ℕ) (hN : 1 ≤ N) :
    dblWeight N ^ 2 = (dblPoleReal N) ^ (-((12 * N : ℕ) : ℤ)) := by
  have hne : N ≠ 0 := by omega
  dsimp only [dblWeight]
  rw [ite_eq_right hne,
    ← zpow_natCast (dblPoleReal N ^ (-(6 * (N : ℤ)))) 2, ← zpow_mul]
  congr 1; push_cast; ring

private lemma weightedMonomialCore_inner_self_aux (N : ℕ) (Q : ℂ[X]) :
    starRingEnd ℂ (Q.coeff 0) * Q.coeff 0 +
      ((dblWeight N ^ 2 : ℝ) : ℂ) *
        ∑ j ∈ Finset.range N, starRingEnd ℂ (Q.coeff (j + 1)) * Q.coeff (j + 1) =
    ((‖Q.coeff 0‖ ^ 2 +
      dblWeight N ^ 2 * ∑ j ∈ Finset.range N, ‖Q.coeff (j + 1)‖ ^ 2 : ℝ) : ℂ) := by
  have h0 : starRingEnd ℂ (Q.coeff 0) * Q.coeff 0 = ((‖Q.coeff 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.conj_mul]; norm_cast
  have hsum : (∑ j ∈ Finset.range N, starRingEnd ℂ (Q.coeff (j + 1)) * Q.coeff (j + 1)) =
      (((∑ j ∈ Finset.range N, ‖Q.coeff (j + 1)‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.conj_mul]; norm_cast
  rw [h0, hsum, ← Complex.ofReal_mul, ← Complex.ofReal_add]

/-- Weighted monomial Hilbertian inner product on `Polynomial.degreeLE ℂ N` giving weight `1` to
the constant term and weight `dblWeight N` to higher monomials `X^j` (`1 ≤ j ≤ N`). -/
@[instance_reducible]
private noncomputable def weightedMonomialCore (N : ℕ) :
    InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N) where
  inner P Q :=
    starRingEnd ℂ (P.1.coeff 0) * Q.1.coeff 0 +
      ((dblWeight N ^ 2 : ℝ) : ℂ) *
        ∑ j ∈ Finset.range N, starRingEnd ℂ (P.1.coeff (j + 1)) * Q.1.coeff (j + 1)
  conj_inner_symm P Q := by
    rw [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm (Q.1.coeff 0),
      map_mul, Complex.conj_ofReal, map_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  re_inner_nonneg P := by
    change 0 ≤ (starRingEnd ℂ (P.1.coeff 0) * P.1.coeff 0 + ((dblWeight N ^ 2 : ℝ) : ℂ) *
      ∑ j ∈ Finset.range N, starRingEnd ℂ (P.1.coeff (j + 1)) * P.1.coeff (j + 1)).re
    rw [weightedMonomialCore_inner_self_aux, Complex.ofReal_re]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  add_left P Q R := by
    simp only [Submodule.coe_add, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib,
      mul_add]
    ring
  smul_left P Q r := by
    simp only [Submodule.coe_smul, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, map_mul,
      mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
  definite P h0 := by
    rw [weightedMonomialCore_inner_self_aux, Complex.ofReal_eq_zero] at h0
    have hw_pos : 0 < dblWeight N ^ 2 := pow_pos (dblWeight_pos N) 2
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖P.1.coeff (j + 1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h0_zero : ‖P.1.coeff 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖P.1.coeff 0‖]
    have htail_zero : ∑ j ∈ Finset.range N, ‖P.1.coeff (j + 1)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖P.1.coeff 0‖]
    have hp_zero : P.1 = 0 := by
      ext k; rw [Polynomial.coeff_zero]
      rcases k with _ | j
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0_zero)
      · by_cases hj : j < N
        · exact norm_eq_zero.mp (sq_eq_zero_iff.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp htail_zero j
              (Finset.mem_range.mpr hj)))
        · exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_le_of_lt (Polynomial.mem_degreeLE.mp P.2)
              (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (not_lt.mp hj))))
    exact Subtype.ext hp_zero

private lemma sq_degreeLENorm_weightedMonomialCore {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) :
    degreeLENorm (weightedMonomialCore N) Q ^ 2 =
      ‖Q.coeff 0‖ ^ 2 + dblWeight N ^ 2 * ∑ j ∈ Finset.range N, ‖Q.coeff (j + 1)‖ ^ 2 := by
  rw [sq_degreeLENorm_of_mem _ hQ]
  change (starRingEnd ℂ (Q.coeff 0) * Q.coeff 0 + ((dblWeight N ^ 2 : ℝ) : ℂ) *
    ∑ j ∈ Finset.range N, starRingEnd ℂ (Q.coeff (j + 1)) * Q.coeff (j + 1)).re = _
  rw [weightedMonomialCore_inner_self_aux, Complex.ofReal_re]

private lemma weightedMonomialCore_le_monomial {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) :
    degreeLENorm (weightedMonomialCore N) Q ≤
      degreeLENorm (monomialInnerCore 0 N) Q := by
  refine (sq_le_sq₀ (degreeLENorm_nonneg _ _)
    (degreeLENorm_nonneg _ _)).mp ?_
  rw [sq_degreeLENorm_weightedMonomialCore hQ,
    degreeLENorm_monomialInnerCore_zero_of_mem hQ]
  have hsub : Q.support ⊆ Finset.range (N + 1) := fun k hk ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hgt
    exact Polynomial.mem_support_iff.mp hk
      (Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_le_of_lt (Polynomial.mem_degreeLE.mp hQ) (WithBot.coe_lt_coe.mpr hgt)))
  rw [Q.sq_l2Norm_eq_sum_of_support_subset hsub, Finset.sum_range_succ']
  rw [add_comm (∑ k ∈ Finset.range N, ‖Q.coeff (k + 1)‖ ^ 2) (‖Q.coeff 0‖ ^ 2)]
  gcongr
  have hle1 : dblWeight N ^ 2 ≤ 1 := by
    have hnn := (dblWeight_pos N).le
    have hle := dblWeight_le_one N
    nlinarith
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle1

private lemma hasUniformRootBoundsAt_weightedMonomialCore :
    HasUniformRootBoundsAt weightedMonomialCore 0 1 1 1 := by
  have hbase := hasUniformRootBoundsAt_monomialInnerCore 0
  rw [hasUniformRootBoundsAt_iff]
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun N D hDN z ↦ ?_⟩
  set P : ℂ[X] := ∏ j : Fin D, (X - C (z j))
  have hP_mem : P ∈ Polynomial.degreeLE ℂ N := by
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_prod_le Finset.univ fun j ↦ X - C (z j)).trans ?_
    calc ∑ j : Fin D, (X - C (z j)).degree
        = ∑ _j : Fin D, (1 : WithBot ℕ) :=
          Finset.sum_congr rfl fun j _ ↦ Polynomial.degree_X_sub_C (z j)
      _ = (D : WithBot ℕ) := by simp
      _ ≤ (N : WithBot ℕ) := WithBot.coe_le_coe.mpr hDN
  have hmono_b := hbase.le_mul_prod hDN z
  refine ⟨?_, (weightedMonomialCore_le_monomial hP_mem).trans hmono_b⟩
  have h0_eq : ‖P.coeff 0‖ = ∏ j : Fin D, ‖0 - z j‖ := by
    rw [Polynomial.coeff_zero_eq_eval_zero, show P = ∏ j : Fin D, (X - C (z j)) from rfl,
      Polynomial.eval_prod, norm_prod]
    simp
  rw [one_mul, ← h0_eq]
  refine (sq_le_sq₀ (norm_nonneg _) (degreeLENorm_nonneg _ _)).mp ?_
  rw [sq_degreeLENorm_weightedMonomialCore hP_mem]
  have hnn : 0 ≤ dblWeight N ^ 2 * ∑ j ∈ Finset.range N, ‖P.coeff (j + 1)‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private noncomputable def dblTestPoly (N : ℕ) : ℂ[X] :=
  ∏ i ∈ Finset.range N, (1 - Polynomial.C (dblPole (i + 1))⁻¹ * Polynomial.X)

private lemma dblTestPoly_mem_degreeLE (N : ℕ) : dblTestPoly N ∈ Polynomial.degreeLE ℂ N := by
  rw [Polynomial.mem_degreeLE]
  refine (Polynomial.degree_prod_le (Finset.range N) _).trans ?_
  have h1 : ∀ i : ℕ,
      (1 - Polynomial.C (dblPole (i + 1))⁻¹ * Polynomial.X).degree ≤ (1 : WithBot ℕ) :=
    fun i ↦ (Polynomial.degree_sub_le _ _).trans
      (max_le (Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr zero_le_one))
        (Polynomial.degree_C_mul_X_le _))
  exact (Finset.sum_le_sum fun i _ ↦ h1 i).trans (by simp)

private lemma dblTestPoly_eval_zero (N : ℕ) : (dblTestPoly N).eval 0 = 1 := by
  simp [dblTestPoly, Polynomial.eval_prod]

private lemma dblTestPoly_eval_pole_zero {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    (dblTestPoly N).eval (dblPole i) = 0 := by
  have hi_ne : dblPole i ≠ 0 := by
    have hn := norm_dblPole i
    rcases Nat.exists_eq_add_of_le hi1 with ⟨m, rfl⟩
    rw [add_comm 1 m] at hn ⊢
    exact norm_pos_iff.mp (by rw [hn]; linarith [dblPoleReal_pos_succ m])
  rw [dblTestPoly, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : i - 1 < N)) ?_
  rw [show (i - 1) + 1 = i by omega, eval_sub, eval_one, eval_mul, eval_C, eval_X,
    inv_mul_cancel₀ hi_ne, sub_self]

private lemma add_four_le_four_pow_add_two (i : ℕ) : i + 4 ≤ 4 ^ (i + 2) := by
  induction i with
  | zero => norm_num
  | succ k ih =>
    have hk : 1 ≤ 4 ^ (k + 2) := Nat.one_le_pow _ 4 (by omega)
    calc k + 1 + 4 ≤ 4 ^ (k + 2) + 1 := by omega
      _ ≤ 4 ^ (k + 2) * 4 := by omega
      _ = 4 ^ (k + 1 + 2) := by ring

private lemma sum_half_pow_add_four_le (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 4) ≤ 1 / 8 := by
  have hfactor : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 4) =
      (1 / 16 : ℝ) * ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm i 4, pow_add]; norm_num
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i =
      2 - 2 * (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hfactor, hgeom N]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

private lemma prod_one_add_inv_dblPoleReal_le (N : ℕ) :
    ∏ i ∈ Finset.range N, (1 + (dblPoleReal (i + 1))⁻¹) ≤ 2 := by
  have hterm : ∀ i : ℕ, 1 + (dblPoleReal (i + 1))⁻¹ ≤ 1 + (1 / 2 : ℝ) ^ (i + 4) := fun i ↦ by
    gcongr
    have hpow : (2 : ℝ) ^ (i + 4) ≤ dblPoleReal (i + 1) := by
      rw [dblPoleReal_succ]; exact pow_le_pow_right₀ one_le_two (add_four_le_four_pow_add_two i)
    rw [one_div, inv_pow]
    exact inv_anti₀ (pow_pos zero_lt_two _) hpow
  have h1 : ∏ i ∈ Finset.range N, (1 + (dblPoleReal (i + 1))⁻¹) ≤
      ∏ i ∈ Finset.range N, Real.exp ((1 / 2 : ℝ) ^ (i + 4)) :=
    Finset.prod_le_prod₀
      (fun i _ ↦ add_nonneg zero_le_one (inv_nonneg.mpr (by linarith [dblPoleReal_pos_succ i])))
      fun i _ ↦ (hterm i).trans (by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ (i + 4))])
  have h2 : ∏ i ∈ Finset.range N, Real.exp ((1 / 2 : ℝ) ^ (i + 4)) =
      Real.exp (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 4)) :=
    (Real.exp_sum _ _).symm
  exact h1.trans (h2 ▸ ((Real.exp_le_exp.mpr (sum_half_pow_add_four_le N)).trans (by
    have hexp_inv : Real.exp (-(1 / 8 : ℝ)) ≥ 7 / 8 := by
      linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
    have hprod_id : Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 8 : ℝ)])))

private lemma norm_eval_dblTestPoly_le {N : ℕ} (z : ℂ) :
    ‖(dblTestPoly N).eval z‖ ≤ ∏ i ∈ Finset.range N, (1 + ‖z‖ / dblPoleReal (i + 1)) := by
  rw [dblTestPoly, Polynomial.eval_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  refine (norm_sub_le 1 ((dblPole (i + 1))⁻¹ * z)).trans ?_
  rw [norm_one, norm_mul, norm_inv, norm_dblPole, inv_mul_eq_div]

private lemma dblTestPoly_coeff_zero (N : ℕ) : (dblTestPoly N).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, dblTestPoly_eval_zero]

private lemma dblTestPoly_norm_ge (N : ℕ) (hN : 1 ≤ N) :
    1 + (dblWeight N) ^ 2 / (dblPoleReal 1) ^ 2 ≤
      degreeLENorm (weightedMonomialCore N) (dblTestPoly N) ^ 2 := by
  rw [sq_degreeLENorm_weightedMonomialCore (dblTestPoly_mem_degreeLE N), dblTestPoly_coeff_zero,
    norm_one, one_pow]
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
  have htail_ge : ‖(dblTestPoly N).coeff 1‖ ^ 2 ≤
      ∑ j ∈ Finset.range N, ‖(dblTestPoly N).coeff (j + 1)‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ‖(dblTestPoly N).coeff (j + 1)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) h0_mem
  have hc1_norm : (dblPoleReal 1)⁻¹ ≤ ‖(dblTestPoly N).coeff 1‖ := by
    have hcoeff1 : ∀ M : ℕ,
        (dblTestPoly M).coeff 1 = - ∑ i ∈ Finset.range M, (dblPole (i + 1))⁻¹ := fun M ↦ by
      induction M with
      | zero => simp [dblTestPoly, Polynomial.coeff_one]
      | succ k ih =>
        rw [dblTestPoly, Finset.prod_range_succ, ← dblTestPoly]
        have hstep : (dblTestPoly k *
            (1 - Polynomial.C (dblPole (k + 1))⁻¹ * Polynomial.X)).coeff 1 =
            (dblTestPoly k).coeff 1 - (dblPole (k + 1))⁻¹ := by
          rw [mul_sub, mul_one, Polynomial.coeff_sub,
            show dblTestPoly k * (Polynomial.C (dblPole (k + 1))⁻¹ * Polynomial.X) =
              Polynomial.C (dblPole (k + 1))⁻¹ * (dblTestPoly k * Polynomial.X) by ring,
            Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, dblTestPoly_coeff_zero, mul_one]
        rw [hstep, ih, Finset.sum_range_succ]; ring
    rw [hcoeff1 N, norm_neg]
    have hid : ∑ i ∈ Finset.range N, (dblPole (i + 1))⁻¹ =
        ((∑ i ∈ Finset.range N, (dblPoleReal (i + 1))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [dblPole]
    rw [hid, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (by linarith [dblPoleReal_pos_succ i]))]
    exact Finset.single_le_sum (f := fun i ↦ (dblPoleReal (i + 1))⁻¹)
      (fun i _ ↦ inv_nonneg.mpr (by linarith [dblPoleReal_pos_succ i])) h0_mem
  have hsq_ge : ((dblPoleReal 1) ^ 2)⁻¹ ≤
      ∑ j ∈ Finset.range N, ‖(dblTestPoly N).coeff (j + 1)‖ ^ 2 := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [dblPoleReal_pos_succ 0]))
      hc1_norm 2).trans htail_ge
  rw [div_eq_mul_inv]; nlinarith [sq_nonneg (dblWeight N)]

private lemma tsum_norm_geomResidueW_sq_tail (M : ℕ) :
    (∑' r : ℕ, ‖geomResidueW (r + M)‖ ^ 2) ≤ 2 := by
  have hsplit := Summable.sum_add_tsum_nat_add M summable_norm_geomResidueW_sq
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range M, ‖geomResidueW i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htot : (∑' i : ℕ, ‖geomResidueW i‖ ^ 2) = 4 / 3 := by
    have heq : (fun n : ℕ ↦ ‖geomResidueW n‖ ^ 2) = fun n ↦ (1 / 4 : ℝ) ^ n := by
      ext n; rw [norm_geomResidueW, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [heq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  linarith

private lemma targetFunctional_sq_dblTestPoly_lt (N : ℕ) (hN : 1 ≤ N) :
    targetFunctional (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (3 * N))
        (meromorphicPoleMap dblPole geomResidueW) (dblTestPoly N) ^ 2 <
      1 + (dblWeight N) ^ 2 / (dblPoleReal 1) ^ 2 := by
  set ΞS := Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (3 * N)
  have hK_adm := Complex.isAdmissibleCompactDomain_closedBall (0 : ℂ) one_pos
  have hpole_cof : Tendsto (fun i ↦ ‖dblPole i‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ dblPole_norm_tendsto
  have hΞ_avoid : ∀ μ' ∈ ΞS, μ' ∉ Set.range dblPole :=
    fun _ hμ' ↦ fejerFinset_closedBall_notMem_range_dblPole hμ'
  have hcard : N < ΞS.card := by rw [Complex.card_fejerFinset hK_adm (3 * N)]; omega
  let term : ℕ → ℝ := fun i ↦
    (‖geomResidueW i‖ ^ 2 / ‖(Lagrange.nodal ΞS id).eval (dblPole i)‖ ^ 2) *
      ‖(dblTestPoly N).eval (dblPole i)‖ ^ 2
  have hsumm : Summable term :=
    summable_norm_dividedDiffTerm_sq_of_orthogonal hpole_cof summable_norm_geomResidueW_sq
      (dblTestPoly_mem_degreeLE N) hcard
  rw [targetFunctional_eq_norm_moduleDividedDiff,
    norm_moduleDividedDiff_meromorphicPoleMap_sq hpole_cof pairwise_orthogonal_geomResidueW
      summable_norm_geomResidueW_sq hΞ_avoid (dblTestPoly_mem_degreeLE N) hcard]
  change (∑' i : ℕ, term i) < 1 + (dblWeight N) ^ 2 / (dblPoleReal 1) ^ 2
  rw [← hsumm.sum_add_tsum_nat_add (N + 1), Finset.sum_range_succ']
  have hmid_zero : ∑ j ∈ Finset.range N, term (j + 1) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      dsimp only [term]
      rw [dblTestPoly_eval_pole_zero (by omega) (by have := Finset.mem_range.mp hj; omega),
        norm_zero, zero_pow two_ne_zero, mul_zero]
  have hterm0 : term 0 = 1 := by
    have hnod0 : ‖(Lagrange.nodal ΞS id).eval (dblPole 0)‖ = 1 := by
      dsimp only [ΞS]; rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]
      simp [dblPole, dblPoleReal, zero_pow (by omega : 3 * N ≠ 0)]
    have hv0 : ‖geomResidueW 0‖ = 1 := by rw [norm_geomResidueW]; norm_num
    dsimp only [term]
    rw [hv0, hnod0, show dblPole 0 = 0 by simp [dblPole, dblPoleReal], dblTestPoly_eval_zero]
    norm_num
  have htail_bound : ∀ r : ℕ,
      term (r + (N + 1)) ≤
        (4 ^ (N + 1) / (dblPoleReal (N + 1)) ^ (4 * N)) * ‖geomResidueW (r + (N + 1))‖ ^ 2 := by
    intro r
    set i : ℕ := r + (N + 1)
    set R_i : ℝ := dblPoleReal i
    have hRi_ge : (65536 : ℝ) ≤ R_i := by
      dsimp only [R_i]; rw [show i = (r + N) + 1 by omega]; exact dblPoleReal_pos_succ (r + N)
    have hRi_ge_N1 : dblPoleReal (N + 1) ≤ R_i := dblPoleReal_strictMono.monotone (by omega)
    have hP_eval : ‖(dblTestPoly N).eval (dblPole i)‖ ≤ (2 * R_i) ^ N := by
      refine (norm_eval_dblTestPoly_le (dblPole i)).trans ?_
      rw [norm_dblPole, show (2 * R_i) ^ N = ∏ _j ∈ Finset.range N, (2 * R_i) by simp]
      refine Finset.prod_le_prod₀
        (fun j _ ↦ add_nonneg zero_le_one
          (div_nonneg (by linarith) (by linarith [dblPoleReal_pos_succ j])))
        fun j _ ↦ by
          have h1 : (1 : ℝ) ≤ dblPoleReal (j + 1) := by linarith [dblPoleReal_pos_succ j]
          linarith [div_le_self (by linarith : 0 ≤ R_i) h1]
    have hnod_ge : R_i ^ (3 * N) / 2 ≤ ‖(Lagrange.nodal ΞS id).eval (dblPole i)‖ := by
      have hnod_eq : (Lagrange.nodal ΞS id).eval (dblPole i) =
          (((R_i ^ (3 * N) - 1 : ℝ)) : ℂ) := by
        dsimp only [ΞS, R_i]; rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]
        simp [dblPole]
      have hpow_ge : (2 : ℝ) ≤ R_i ^ (3 * N) :=
        (by norm_num : (2 : ℝ) ≤ 65536 ^ 1).trans
          ((pow_le_pow_left₀ (by norm_num) hRi_ge 1).trans
            (pow_le_pow_right₀ (by linarith) (by omega)))
      rw [hnod_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hfrac : ‖(dblTestPoly N).eval (dblPole i)‖ /
        ‖(Lagrange.nodal ΞS id).eval (dblPole i)‖ ≤ 2 ^ (N + 1) / R_i ^ (2 * N) := by
      have h1 := div_le_div₀ (pow_nonneg (by linarith) N) hP_eval
        (div_pos (pow_pos (by linarith) _) zero_lt_two) hnod_ge
      have hRi_ne : R_i ≠ 0 := by linarith
      refine h1.trans_eq ?_
      rw [mul_pow, pow_succ 2 N, show 3 * N = N + 2 * N by omega, pow_add R_i N (2 * N)]
      field_simp [hRi_ne]
    have hsq : (‖(dblTestPoly N).eval (dblPole i)‖ /
        ‖(Lagrange.nodal ΞS id).eval (dblPole i)‖) ^ 2 ≤
        4 ^ (N + 1) / (dblPoleReal (N + 1)) ^ (4 * N) := by
      have h1 := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) hfrac 2
      have h2 : (2 ^ (N + 1) / R_i ^ (2 * N)) ^ 2 = 4 ^ (N + 1) / R_i ^ (4 * N) := by
        rw [div_pow, ← pow_mul, ← pow_mul, show (N + 1) * 2 = 2 * (N + 1) by ring,
          pow_mul (2 : ℝ) 2 (N + 1), show (2 : ℝ) ^ 2 = 4 by norm_num,
          show 2 * N * 2 = 4 * N by ring]
      rw [h2] at h1
      refine h1.trans (div_le_div_of_nonneg_left (by positivity)
        (pow_pos (by linarith [dblPoleReal_pos_succ N]) _)
        (pow_le_pow_left₀ (by linarith [dblPoleReal_pos_succ N]) hRi_ge_N1 (4 * N)))
    rw [show term i = (‖(dblTestPoly N).eval (dblPole i)‖ /
        ‖(Lagrange.nodal ΞS id).eval (dblPole i)‖) ^ 2 * ‖geomResidueW i‖ ^ 2 from by
      dsimp only [term]; rw [div_pow]; ring]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have htail_le : (∑' r : ℕ, term (r + (N + 1))) ≤
      2 * (4 ^ (N + 1) / (dblPoleReal (N + 1)) ^ (4 * N)) := by
    have hsumm_tail : Summable fun r : ℕ ↦ term (r + (N + 1)) :=
      (summable_nat_add_iff (N + 1)).mpr hsumm
    have hsumm_rhs : Summable fun r : ℕ ↦
        (4 ^ (N + 1) / (dblPoleReal (N + 1)) ^ (4 * N)) * ‖geomResidueW (r + (N + 1))‖ ^ 2 :=
      ((summable_nat_add_iff (N + 1)).mpr summable_norm_geomResidueW_sq).mul_left _
    refine (hsumm_tail.tsum_le_tsum htail_bound hsumm_rhs).trans ?_
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (tsum_norm_geomResidueW_sq_tail (N + 1))
      (div_nonneg (pow_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (N + 1))
        (pow_nonneg (show (0 : ℝ) ≤ dblPoleReal (N + 1) by linarith [dblPoleReal_pos_succ N])
          (4 * N)))).trans_eq (mul_comm _ _)
  have hstrict : 2 * (4 ^ (N + 1) / (dblPoleReal (N + 1)) ^ (4 * N)) <
      (dblWeight N) ^ 2 / (dblPoleReal 1) ^ 2 := by
    rcases Nat.exists_eq_add_of_le hN with ⟨m, rfl⟩
    rw [add_comm 1 m]
    have hRN : (2 : ℝ) ^ 16 ≤ dblPoleReal (m + 1) := by
      linarith [dblPoleReal_pos_succ m, (by norm_num : (2 : ℝ) ^ 16 = 65536)]
    have hR1 : dblPoleReal 1 = (2 : ℝ) ^ 16 := by rw [dblPoleReal_succ]; norm_num
    rw [sq_dblWeight_succ (m + 1) (by omega), zpow_neg, zpow_natCast, hR1,
      dblPoleReal_succ_succ m, ← pow_mul, show 4 * (4 * (m + 1)) = 12 * (m + 1) + 4 * (m + 1) by
        ring, pow_add (dblPoleReal (m + 1)), div_eq_mul_inv, div_eq_mul_inv]
    have hden_pos : 0 < dblPoleReal (m + 1) ^ (12 * (m + 1)) := pow_pos (by linarith) _
    have hpow_cmp : 2 * 4 ^ ((m + 1) + 1) * ((2 : ℝ) ^ 16) ^ 2 <
        dblPoleReal (m + 1) ^ (4 * (m + 1)) := by
      have hlhs :
          2 * 4 ^ ((m + 1) + 1) * ((2 : ℝ) ^ 16) ^ 2 = (2 : ℝ) ^ (35 + 2 * (m + 1)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul,
          show (2 : ℝ) * (2 : ℝ) ^ (2 * (m + 1 + 1)) * (2 : ℝ) ^ (16 * 2) =
            (2 : ℝ) ^ (1 + 2 * (m + 1 + 1) + 16 * 2) by rw [pow_add, pow_add, pow_one]]
        congr 1; omega
      have hrhs : (2 : ℝ) ^ (64 * (m + 1)) ≤ dblPoleReal (m + 1) ^ (4 * (m + 1)) :=
        (show (2 : ℝ) ^ (64 * (m + 1)) = ((2 : ℝ) ^ 16) ^ (4 * (m + 1)) by
          rw [← pow_mul]; ring_nf).trans_le (pow_le_pow_left₀ (by positivity) hRN _)
      rw [hlhs]
      exact (pow_lt_pow_right₀ one_lt_two
        (by omega : 35 + 2 * (m + 1) < 64 * (m + 1))).trans_le hrhs
    have hinv_lt : (dblPoleReal (m + 1) ^ (4 * (m + 1)))⁻¹ <
        (2 * 4 ^ ((m + 1) + 1) * ((2 : ℝ) ^ 16) ^ 2)⁻¹ := inv_strictAnti₀ (by positivity) hpow_cmp
    rw [show 2 * (4 ^ ((m + 1) + 1) *
        (dblPoleReal (m + 1) ^ (12 * (m + 1)) * dblPoleReal (m + 1) ^ (4 * (m + 1)))⁻¹) =
        (dblPoleReal (m + 1) ^ (12 * (m + 1)))⁻¹ *
          (2 * 4 ^ ((m + 1) + 1) * (dblPoleReal (m + 1) ^ (4 * (m + 1)))⁻¹) from by
      rw [mul_inv]; ring]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hden_pos)
    have h216_ne : ((2 : ℝ) ^ 16) ^ 2 ≠ 0 := by positivity
    calc 2 * 4 ^ ((m + 1) + 1) * (dblPoleReal (m + 1) ^ (4 * (m + 1)))⁻¹
        < 2 * 4 ^ ((m + 1) + 1) * (2 * 4 ^ ((m + 1) + 1) * ((2 : ℝ) ^ 16) ^ 2)⁻¹ :=
          mul_lt_mul_of_pos_left hinv_lt (by positivity)
      _ = (((2 : ℝ) ^ 16) ^ 2)⁻¹ := by
          field_simp [h216_ne, show (4 : ℝ) ^ ((m + 1) + 1) ≠ 0 by positivity]
  linarith

private noncomputable def lagrangeNodes (N : ℕ) : Fin (N + 1) → ℂ := fun i ↦ dblPole i.1

private lemma lagrangeNodes_injOn (N : ℕ) :
    Set.InjOn (lagrangeNodes N) (Finset.univ : Finset (Fin (N + 1))) :=
  fun _ _ _ _ hij ↦ Fin.ext (dblPole_injective hij)

private lemma norm_lagrangeNodes_sub_ge {N : ℕ} {i j : Fin (N + 1)} (hij : i ≠ j) :
    (1 / 2 : ℝ) * max ‖lagrangeNodes N i‖ ‖lagrangeNodes N j‖ ≤
      ‖lagrangeNodes N i - lagrangeNodes N j‖ := by
  have hcase : ∀ a b : Fin (N + 1), a < b →
      (1 / 2 : ℝ) * max ‖lagrangeNodes N a‖ ‖lagrangeNodes N b‖ ≤
        ‖lagrangeNodes N a - lagrangeNodes N b‖ := fun a b hab ↦ by
    dsimp only [lagrangeNodes]
    rcases ha : a.1 with _ | r
    · rcases hb : b.1 with _ | s
      · omega
      · have hs := dblPoleReal_pos_succ s
        rw [show dblPole 0 = 0 by simp [dblPole, dblPoleReal],
          zero_sub, norm_zero, norm_neg, norm_dblPole, max_eq_right (by linarith)]
        linarith
    · rcases hb : b.1 with _ | s
      · omega
      · have hrs : r < s := by omega
        have hr_le : dblPoleReal (r + 1) ≤ dblPoleReal (s + 1) :=
          dblPoleReal_strictMono.monotone (by omega)
        have h4 : dblPoleReal (r + 1) ^ 4 ≤ dblPoleReal (s + 1) := by
          rw [← dblPoleReal_succ_succ r]; exact dblPoleReal_strictMono.monotone (by omega)
        have hr_pos := dblPoleReal_pos_succ r
        have h2 : 2 * dblPoleReal (r + 1) ≤ dblPoleReal (r + 1) ^ 2 := by nlinarith
        have h4' : dblPoleReal (r + 1) ^ 2 ≤ (dblPoleReal (r + 1) ^ 2) ^ 2 := by nlinarith
        have h2le : 2 * dblPoleReal (r + 1) ≤ dblPoleReal (s + 1) := by
          linarith [show dblPoleReal (r + 1) ^ 4 = (dblPoleReal (r + 1) ^ 2) ^ 2 by ring]
        rw [norm_dblPole, norm_dblPole, max_eq_right hr_le]
        have hsub : dblPole (r + 1) - dblPole (s + 1) =
            -(((dblPoleReal (s + 1) - dblPoleReal (r + 1) : ℝ) : ℂ)) := by
          simp only [dblPole]; push_cast; ring
        rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hcase i j hlt
  · exact False.elim (hij rfl)
  · rw [max_comm, norm_sub_rev]; exact hcase j i hgt

private lemma norm_eval_lagrangeBasis_le {N : ℕ} (i : Fin (N + 1)) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖(Lagrange.basis Finset.univ (lagrangeNodes N) i).eval ζ‖ ≤ (4 : ℝ) ^ N := by
  rw [Lagrange.basis, Polynomial.eval_prod, norm_prod]
  have hcard : (Finset.univ.erase i).card = N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  calc ∏ j ∈ Finset.univ.erase i,
        ‖(Lagrange.basisDivisor (lagrangeNodes N i) (lagrangeNodes N j)).eval ζ‖
      ≤ ∏ _j ∈ Finset.univ.erase i, (4 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, norm_mul, norm_inv,
          ← div_eq_inv_mul]
        have hden := norm_lagrangeNodes_sub_ge hij
        have hden_pos : 0 < ‖lagrangeNodes N i - lagrangeNodes N j‖ := by
          rcases h : j.1 with _ | s
          · have hi0 : i.1 ≠ 0 := fun h0 ↦ hij (Fin.ext (h0.trans h.symm))
            rcases Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero hi0) with ⟨r, hr⟩
            have hmax : (65536 : ℝ) ≤ max ‖lagrangeNodes N i‖ ‖lagrangeNodes N j‖ := by
              refine (dblPoleReal_pos_succ r).trans ?_
              rw [← norm_dblPole (r + 1), ← show i.1 = r + 1 by omega]; exact le_max_left _ _
            linarith
          · have hmax : (65536 : ℝ) ≤ max ‖lagrangeNodes N i‖ ‖lagrangeNodes N j‖ := by
              refine (dblPoleReal_pos_succ s).trans ?_
              rw [← norm_dblPole (s + 1), ← h]; exact le_max_right _ _
            linarith
        rw [div_le_iff₀ hden_pos]
        rcases h : j.1 with _ | s
        · have hi0 : i.1 ≠ 0 := fun h0 ↦ hij (Fin.ext (h0.trans h.symm))
          rcases Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero hi0) with ⟨r, hr⟩
          have hzj : lagrangeNodes N j = 0 := by simp [lagrangeNodes, h, dblPole, dblPoleReal]
          have hzi : ‖lagrangeNodes N i‖ = dblPoleReal (r + 1) := by
            dsimp only [lagrangeNodes]; rw [show i.1 = r + 1 by omega, norm_dblPole]
          have hmax : dblPoleReal (r + 1) ≤ max ‖lagrangeNodes N i‖ ‖lagrangeNodes N j‖ :=
            hzi ▸ le_max_left _ _
          rw [hzj] at hden hmax; rw [eval_C, hzj, sub_zero]; linarith [dblPoleReal_pos_succ r]
        · have hzj : ‖lagrangeNodes N j‖ = dblPoleReal (s + 1) := by
            dsimp only [lagrangeNodes]; rw [h, norm_dblPole]
          have hmax : dblPoleReal (s + 1) ≤ max ‖lagrangeNodes N i‖ ‖lagrangeNodes N j‖ :=
            hzj ▸ le_max_right _ _
          have htri : ‖ζ - lagrangeNodes N j‖ ≤ ‖ζ‖ + ‖lagrangeNodes N j‖ := norm_sub_le _ _
          rw [eval_C]; linarith [dblPoleReal_pos_succ s]
    _ = (4 : ℝ) ^ N := by rw [Finset.prod_const, hcard]

private lemma norm_coeff_lagrangeBasis_le {N : ℕ} (i : Fin (N + 1)) (m : ℕ) :
    ‖(Lagrange.basis Finset.univ (lagrangeNodes N) i).coeff m‖ ≤ (4 : ℝ) ^ N := by
  set B : ℂ[X] := Lagrange.basis Finset.univ (lagrangeNodes N) i
  have hcs : B.circleSupNorm ≤ (4 : ℝ) ^ N :=
    Polynomial.circleSupNorm_le_iff.mpr fun ζ hζ ↦ norm_eval_lagrangeBasis_le i hζ.le
  exact (B.norm_coeff_le_l2Norm m).trans (B.l2Norm_le_circleSupNorm.trans hcs)

private lemma sum_sq_coeff_tail_le_of_degreeLE {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) :
    (∑ m ∈ Finset.range N, ‖Q.coeff (m + 1)‖ ^ 2) ≤
      (N : ℝ) * ((N : ℝ) + 1) * (16 : ℝ) ^ N *
        (‖Q.coeff 0‖ ^ 2 + ∑ j ∈ Finset.range N, ‖Q.eval (dblPole (j + 1))‖ ^ 2) := by
  have hdeg_lt : Q.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.mem_degreeLE.mp hQ).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N))
  have hinterp := Lagrange.eq_interpolate (lagrangeNodes_injOn N) hdeg_lt
  rw [Lagrange.interpolate_apply] at hinterp
  have hnodes_sum : (∑ i : Fin (N + 1), ‖Q.eval (lagrangeNodes N i)‖ ^ 2) =
      ‖Q.coeff 0‖ ^ 2 + ∑ j ∈ Finset.range N, ‖Q.eval (dblPole (j + 1))‖ ^ 2 := by
    rw [Fin.sum_univ_succ]; congr 1
    · simp [lagrangeNodes, dblPole, dblPoleReal, Polynomial.coeff_zero_eq_eval_zero]
    · simp only [lagrangeNodes, Fin.val_succ]
      exact Fin.sum_univ_eq_sum_range (fun j ↦ ‖Q.eval (dblPole (j + 1))‖ ^ 2) N
  have hcoeff_bound : ∀ m : ℕ, ‖Q.coeff (m + 1)‖ ^ 2 ≤
      ((N : ℝ) + 1) * (16 : ℝ) ^ N *
        (‖Q.coeff 0‖ ^ 2 + ∑ j ∈ Finset.range N, ‖Q.eval (dblPole (j + 1))‖ ^ 2) := fun m ↦ by
    have hcm : Q.coeff (m + 1) =
        ∑ i : Fin (N + 1), Q.eval (lagrangeNodes N i) *
          (Lagrange.basis Finset.univ (lagrangeNodes N) i).coeff (m + 1) := by
      conv_lhs => rw [hinterp]
      change (Polynomial.lcoeff ℂ (m + 1)) _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Polynomial.coeff_C_mul _
    have htri : ‖Q.coeff (m + 1)‖ ≤
        ∑ i : Fin (N + 1), ‖Q.eval (lagrangeNodes N i)‖ * (4 : ℝ) ^ N := by
      rw [hcm]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_coeff_lagrangeBasis_le i (m + 1)) (norm_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N + 1)))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖Q.eval (lagrangeNodes N i)‖ * (4 : ℝ) ^ N)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq1 : ‖Q.coeff (m + 1)‖ ^ 2 ≤
        ((N : ℝ) + 1) * ∑ i : Fin (N + 1), (‖Q.eval (lagrangeNodes N i)‖ * (4 : ℝ) ^ N) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by push_cast at hcs; exact hcs)
    have hsum_id : (∑ i : Fin (N + 1), (‖Q.eval (lagrangeNodes N i)‖ * (4 : ℝ) ^ N) ^ 2) =
        (16 : ℝ) ^ N *
          (‖Q.coeff 0‖ ^ 2 + ∑ j ∈ Finset.range N, ‖Q.eval (dblPole (j + 1))‖ ^ 2) := by
      rw [← hnodes_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num, mul_comm]
    rw [hsum_id] at hsq1; linarith
  calc (∑ m ∈ Finset.range N, ‖Q.coeff (m + 1)‖ ^ 2)
      ≤ ∑ _m ∈ Finset.range N, (((N : ℝ) + 1) * (16 : ℝ) ^ N *
          (‖Q.coeff 0‖ ^ 2 + ∑ j ∈ Finset.range N, ‖Q.eval (dblPole (j + 1))‖ ^ 2)) :=
        Finset.sum_le_sum fun m _ ↦ hcoeff_bound m
    _ = (N : ℝ) * ((N : ℝ) + 1) * (16 : ℝ) ^ N *
          (‖Q.coeff 0‖ ^ 2 + ∑ j ∈ Finset.range N, ‖Q.eval (dblPole (j + 1))‖ ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma minimalDenom_weightedMonomialCore_poles_eval_bound {m₀ : ℕ} {Q : ℂ[X]}
    (hmin : IsMinimalDenom (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (3 * (m₀ + 1)))
      (meromorphicPoleMap dblPole geomResidueW) (weightedMonomialCore (m₀ + 1)) Q) :
    (1 / 2 : ℝ) ≤ ‖Q.coeff 0‖ ∧ ‖Q.coeff 0‖ ≤ 1 ∧
      ∑ j ∈ Finset.range (m₀ + 1), ‖Q.eval (dblPole (j + 1))‖ ^ 2 ≤
        2 * (dblPoleReal (m₀ + 1) ^ (4 * (m₀ + 1)))⁻¹ := by
  set N' : ℕ := m₀ + 1
  set ΞS := Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (3 * N')
  have hK_adm := Complex.isAdmissibleCompactDomain_closedBall (0 : ℂ) one_pos
  have hpole_cof : Tendsto (fun i ↦ ‖dblPole i‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ dblPole_norm_tendsto
  have hΞ_avoid : ∀ μ' ∈ ΞS, μ' ∉ Set.range dblPole :=
    fun _ hμ' ↦ fejerFinset_closedBall_notMem_range_dblPole hμ'
  have hcard : N' < ΞS.card := by rw [Complex.card_fejerFinset hK_adm (3 * N')]; omega
  have hP_norm_ge := dblTestPoly_norm_ge N' (by omega)
  have hP_norm_pos : 0 < degreeLENorm (weightedMonomialCore N') (dblTestPoly N') := by
    have hnn := degreeLENorm_nonneg (weightedMonomialCore N') (dblTestPoly N')
    have hpos : (0 : ℝ) < 1 + (dblWeight N') ^ 2 / (dblPoleReal 1) ^ 2 := by positivity
    nlinarith
  let α : ℝ := (degreeLENorm (weightedMonomialCore N') (dblTestPoly N'))⁻¹
  have hα_pos : 0 < α := inv_pos.mpr hP_norm_pos
  have hunit_mem : ((α : ℝ) : ℂ) • dblTestPoly N' ∈ Polynomial.degreeLE ℂ N' :=
    Submodule.smul_mem _ _ (dblTestPoly_mem_degreeLE N')
  have hunit_norm :
      degreeLENorm (weightedMonomialCore N') (((α : ℝ) : ℂ) • dblTestPoly N') = 1 := by
    rw [degreeLENorm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
      inv_mul_cancel₀ hP_norm_pos.ne']
  have htf_lt_one : targetFunctional ΞS (meromorphicPoleMap dblPole geomResidueW) Q ^ 2 < 1 := by
    have hle := hmin.targetFunctional_le hunit_mem hunit_norm
    rw [targetFunctional_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hle
    have hsq := pow_le_pow_left₀ (targetFunctional_nonneg _ _ _) hle 2
    rw [mul_pow, inv_pow] at hsq
    have hlt := targetFunctional_sq_dblTestPoly_lt N' (by omega)
    have hdiv_lt : (degreeLENorm (weightedMonomialCore N') (dblTestPoly N') ^ 2)⁻¹ *
        targetFunctional ΞS (meromorphicPoleMap dblPole geomResidueW) (dblTestPoly N') ^ 2 < 1 := by
      rw [inv_mul_lt_iff₀ (pow_pos hP_norm_pos 2), mul_one]; exact hlt.trans_le hP_norm_ge
    exact hsq.trans_lt hdiv_lt
  let term : ℕ → ℝ := fun i ↦
    (‖geomResidueW i‖ ^ 2 / ‖(Lagrange.nodal ΞS id).eval (dblPole i)‖ ^ 2) *
      ‖Q.eval (dblPole i)‖ ^ 2
  have hsumm : Summable term :=
    summable_norm_dividedDiffTerm_sq_of_orthogonal hpole_cof summable_norm_geomResidueW_sq
      hmin.mem_degreeLE hcard
  have htsum_lt : (∑' i : ℕ, term i) < 1 := by
    rwa [targetFunctional_eq_norm_moduleDividedDiff,
      norm_moduleDividedDiff_meromorphicPoleMap_sq hpole_cof pairwise_orthogonal_geomResidueW
        summable_norm_geomResidueW_sq hΞ_avoid hmin.mem_degreeLE hcard] at htf_lt_one
  have hpart_le : (∑ i ∈ Finset.range (N' + 1), term i) ≤ ∑' i : ℕ, term i :=
    hsumm.sum_le_tsum (Finset.range (N' + 1)) fun _ _ ↦ by positivity
  rw [Finset.sum_range_succ'] at hpart_le
  have hterm0 : term 0 = ‖Q.coeff 0‖ ^ 2 := by
    have hnod0 : ‖(Lagrange.nodal ΞS id).eval (dblPole 0)‖ = 1 := by
      dsimp only [ΞS]; rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]
      simp [dblPole, dblPoleReal, zero_pow (by omega : 3 * N' ≠ 0)]
    have hv0 : ‖geomResidueW 0‖ = 1 := by rw [norm_geomResidueW]; norm_num
    dsimp only [term]
    rw [hv0, hnod0, show dblPole 0 = 0 by simp [dblPole, dblPoleReal],
      Polynomial.coeff_zero_eq_eval_zero]; norm_num
  have hQ_norm_sq : ‖Q.coeff 0‖ ^ 2 +
      dblWeight N' ^ 2 * ∑ m ∈ Finset.range N', ‖Q.coeff (m + 1)‖ ^ 2 = 1 := by
    have hsq := sq_degreeLENorm_weightedMonomialCore hmin.mem_degreeLE
    rw [hmin.degreeLENorm_eq_one, one_pow] at hsq; exact hsq.symm
  have hcoeff0_le_one : ‖Q.coeff 0‖ ≤ 1 := by
    have hnn : 0 ≤ dblWeight N' ^ 2 * ∑ m ∈ Finset.range N', ‖Q.coeff (m + 1)‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith)
  have hsum_poles_lt : (∑ j ∈ Finset.range N', term (j + 1)) <
      dblWeight N' ^ 2 * ∑ m ∈ Finset.range N', ‖Q.coeff (m + 1)‖ ^ 2 := by linarith
  have hRN : (65536 : ℝ) ≤ dblPoleReal N' := dblPoleReal_pos_succ m₀
  have hRN_pos : 0 < dblPoleReal N' := by linarith
  have hpoly_fac : (N' : ℝ) * ((N' : ℝ) + 1) * (16 : ℝ) ^ N' ≤ dblPoleReal N' ^ N' := by
    have hN_le : (N' : ℝ) ≤ (2 : ℝ) ^ N' := by
      have := Nat.lt_two_pow_self (n := N'); exact_mod_cast this.le
    have hN1_le : (N' : ℝ) + 1 ≤ (2 : ℝ) ^ N' := by
      have : N' + 1 ≤ 2 ^ N' := Nat.lt_two_pow_self; exact_mod_cast this
    calc (N' : ℝ) * ((N' : ℝ) + 1) * (16 : ℝ) ^ N'
        ≤ (2 : ℝ) ^ N' * (2 : ℝ) ^ N' * (16 : ℝ) ^ N' := by gcongr
      _ = (64 : ℝ) ^ N' := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ dblPoleReal N' ^ N' := pow_le_pow_left₀ (by norm_num) (by linarith) N'
  have htail_bound2 : (∑ m ∈ Finset.range N', ‖Q.coeff (m + 1)‖ ^ 2) ≤
      dblPoleReal N' ^ N' * (1 + ∑ j ∈ Finset.range N', ‖Q.eval (dblPole (j + 1))‖ ^ 2) := by
    have hc0_sq : ‖Q.coeff 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (Q.coeff 0)]
    refine (sum_sq_coeff_tail_le_of_degreeLE hmin.mem_degreeLE).trans (mul_le_mul hpoly_fac
      (add_le_add_left hc0_sq _)
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (pow_nonneg hRN_pos.le N'))
  have hw_tail_le : dblWeight N' ^ 2 * ∑ m ∈ Finset.range N', ‖Q.coeff (m + 1)‖ ^ 2 ≤
      (dblPoleReal N' ^ (11 * N'))⁻¹ *
        (1 + ∑ j ∈ Finset.range N', ‖Q.eval (dblPole (j + 1))‖ ^ 2) := by
    rw [sq_dblWeight_succ N' (by omega), zpow_neg, zpow_natCast,
      show 12 * N' = 11 * N' + N' by omega, pow_add, mul_inv]
    have hne : dblPoleReal N' ^ N' ≠ 0 := by positivity
    refine (mul_le_mul_of_nonneg_left htail_bound2 (by positivity)).trans_eq ?_
    rw [show (dblPoleReal N' ^ (11 * N'))⁻¹ * (dblPoleReal N' ^ N')⁻¹ *
        (dblPoleReal N' ^ N' * (1 + ∑ j ∈ Finset.range N', ‖Q.eval (dblPole (j + 1))‖ ^ 2)) =
        ((dblPoleReal N' ^ N')⁻¹ * dblPoleReal N' ^ N') * ((dblPoleReal N' ^ (11 * N'))⁻¹ *
          (1 + ∑ j ∈ Finset.range N', ‖Q.eval (dblPole (j + 1))‖ ^ 2)) from by ring,
      inv_mul_cancel₀ hne, one_mul]
  have hterm_lb : ∀ j ∈ Finset.range N',
      (dblPoleReal N' ^ (7 * N'))⁻¹ * ‖Q.eval (dblPole (j + 1))‖ ^ 2 ≤ term (j + 1) := by
    intro j hj
    have hj_lt : j < N' := Finset.mem_range.mp hj
    have hv_lb : (4 : ℝ) ^ (-(N' : ℤ)) ≤ ‖geomResidueW (j + 1)‖ ^ 2 := by
      rw [norm_geomResidueW, ← pow_mul, mul_comm (j + 1) 2, pow_mul,
        show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, zpow_neg, zpow_natCast, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hRj : dblPoleReal (j + 1) ≤ dblPoleReal N' := dblPoleReal_strictMono.monotone (by omega)
    have hRj_pos : (65536 : ℝ) ≤ dblPoleReal (j + 1) := dblPoleReal_pos_succ j
    have hnod_val : ‖(Lagrange.nodal ΞS id).eval (dblPole (j + 1))‖ =
        dblPoleReal (j + 1) ^ (3 * N') - 1 := by
      have hnod_eq : (Lagrange.nodal ΞS id).eval (dblPole (j + 1)) =
          (((dblPoleReal (j + 1) ^ (3 * N') - 1 : ℝ)) : ℂ) := by
        dsimp only [ΞS]
        rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]; simp [dblPole]
      have hpow_ge : (1 : ℝ) ≤ dblPoleReal (j + 1) ^ (3 * N') := one_le_pow₀ (by linarith)
      rw [hnod_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hnod_ub :
        ‖(Lagrange.nodal ΞS id).eval (dblPole (j + 1))‖ ≤ dblPoleReal N' ^ (3 * N') := by
      rw [hnod_val]
      exact (sub_le_self _ zero_le_one).trans (pow_le_pow_left₀ (by linarith) hRj (3 * N'))
    have hnod_pos : 0 < ‖(Lagrange.nodal ΞS id).eval (dblPole (j + 1))‖ := by
      have hpow_gt : (1 : ℝ) < dblPoleReal (j + 1) ^ (3 * N') :=
        one_lt_pow₀ (by linarith) (by omega)
      linarith
    have h4_le_RN : (4 : ℝ) ^ N' ≤ dblPoleReal N' ^ N' :=
      pow_le_pow_left₀ (by norm_num) (by linarith) N'
    have hcoef_lb : (dblPoleReal N' ^ (7 * N'))⁻¹ ≤
        ‖geomResidueW (j + 1)‖ ^ 2 / ‖(Lagrange.nodal ΞS id).eval (dblPole (j + 1))‖ ^ 2 := by
      have hnod_sq : ‖(Lagrange.nodal ΞS id).eval (dblPole (j + 1))‖ ^ 2 ≤
          dblPoleReal N' ^ (6 * N') :=
        (pow_le_pow_left₀ hnod_pos.le hnod_ub 2).trans_eq (by rw [← pow_mul]; ring_nf)
      rw [zpow_neg, zpow_natCast] at hv_lb
      calc (dblPoleReal N' ^ (7 * N'))⁻¹
          = (dblPoleReal N' ^ N')⁻¹ * (dblPoleReal N' ^ (6 * N'))⁻¹ := by
            rw [show 7 * N' = N' + 6 * N' by omega, pow_add, mul_inv]
        _ ≤ ((4 : ℝ) ^ N')⁻¹ * (‖(Lagrange.nodal ΞS id).eval (dblPole (j + 1))‖ ^ 2)⁻¹ :=
            mul_le_mul (inv_anti₀ (by positivity) h4_le_RN)
              (inv_anti₀ (pow_pos hnod_pos 2) hnod_sq) (by positivity) (by positivity)
        _ ≤ ‖geomResidueW (j + 1)‖ ^ 2 *
              (‖(Lagrange.nodal ΞS id).eval (dblPole (j + 1))‖ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hv_lb (by positivity)
        _ = ‖geomResidueW (j + 1)‖ ^ 2 /
              ‖(Lagrange.nodal ΞS id).eval (dblPole (j + 1))‖ ^ 2 := by rw [div_eq_mul_inv]
    dsimp only [term]; exact mul_le_mul_of_nonneg_right hcoef_lb (sq_nonneg _)
  set S_eval : ℝ := ∑ j ∈ Finset.range N', ‖Q.eval (dblPole (j + 1))‖ ^ 2
  have hsum_lb : (dblPoleReal N' ^ (7 * N'))⁻¹ * S_eval ≤ ∑ j ∈ Finset.range N', term (j + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_lb
  have hineq_S : (dblPoleReal N' ^ (7 * N'))⁻¹ * S_eval <
      (dblPoleReal N' ^ (11 * N'))⁻¹ * (1 + S_eval) :=
    (hsum_lb.trans_lt hsum_poles_lt).trans_le hw_tail_le
  have hS_lt : S_eval < (dblPoleReal N' ^ (4 * N'))⁻¹ * (1 + S_eval) := by
    have hmul := mul_lt_mul_of_pos_left hineq_S (pow_pos hRN_pos (7 * N'))
    have hne7 : dblPoleReal N' ^ (7 * N') ≠ 0 := by positivity
    have h11 : dblPoleReal N' ^ (11 * N') =
        dblPoleReal N' ^ (7 * N') * dblPoleReal N' ^ (4 * N') := by rw [← pow_add]; congr 1; omega
    have h_lhs : dblPoleReal N' ^ (7 * N') * ((dblPoleReal N' ^ (7 * N'))⁻¹ * S_eval) = S_eval := by
      field_simp [hne7]
    have h_rhs : dblPoleReal N' ^ (7 * N') * ((dblPoleReal N' ^ (11 * N'))⁻¹ * (1 + S_eval)) =
        (dblPoleReal N' ^ (4 * N'))⁻¹ * (1 + S_eval) := by
      rw [h11, mul_inv]; field_simp [hne7]
    linarith
  have hRN4_ge : (2 : ℝ) ≤ dblPoleReal N' ^ (4 * N') :=
    (by norm_num : (2 : ℝ) ≤ 65536 ^ 1).trans
      ((pow_le_pow_left₀ (by norm_num) hRN 1).trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have hS_le_one : S_eval ≤ 1 := by
    have hinv_le : (dblPoleReal N' ^ (4 * N'))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ zero_lt_two hRN4_ge
    have h1 : S_eval ≤ (1 / 2) * (1 + S_eval) :=
      hS_lt.le.trans (mul_le_mul_of_nonneg_right hinv_le
        (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    linarith
  have hS_le_two : S_eval ≤ 2 * (dblPoleReal N' ^ (4 * N'))⁻¹ :=
    hS_lt.le.trans ((mul_le_mul_of_nonneg_left (show 1 + S_eval ≤ 2 by linarith)
      (by positivity)).trans_eq (by ring))
  have hcoeff0_ge : (1 / 2 : ℝ) ≤ ‖Q.coeff 0‖ := by
    have hw_small : dblWeight N' ^ 2 * ∑ m ∈ Finset.range N', ‖Q.coeff (m + 1)‖ ^ 2 ≤ 3 / 4 := by
      refine hw_tail_le.trans ?_
      have h11_ge : (4 : ℝ) ≤ dblPoleReal N' ^ (11 * N') :=
        (by norm_num : (4 : ℝ) ≤ 65536 ^ 1).trans
          ((pow_le_pow_left₀ (by norm_num) hRN 1).trans
            (pow_le_pow_right₀ (by linarith) (by omega)))
      have hinv11 : (dblPoleReal N' ^ (11 * N'))⁻¹ ≤ 1 / 4 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) h11_ge
      calc (dblPoleReal N' ^ (11 * N'))⁻¹ * (1 + S_eval)
          ≤ (1 / 4 : ℝ) * (1 + 1) := mul_le_mul hinv11 (by linarith)
            (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by norm_num)
        _ ≤ 3 / 4 := by norm_num
    refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp ?_; linarith
  exact ⟨hcoeff0_ge, hcoeff0_le_one, hS_le_two⟩

private lemma dblTestPoly_norm_eval_bounds (N' : ℕ) {μ : ℂ} (hμ : ‖μ‖ ≤ 1) :
    (3 / 4 : ℝ) ≤ ‖(dblTestPoly N').eval μ‖ ∧ ‖(dblTestPoly N').eval μ‖ ≤ 2 := by
  have hsub_le : ∀ i,
      ‖(1 - Polynomial.C (dblPole (i + 1))⁻¹ * Polynomial.X).eval μ - 1‖ ≤
        (1 / 2 : ℝ) ^ (i + 4) := fun i ↦ by
    rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_sub_cancel_left, norm_neg,
      norm_mul, norm_inv, norm_dblPole]
    have hpow : (2 : ℝ) ^ (i + 4) ≤ dblPoleReal (i + 1) := by
      rw [dblPoleReal_succ]; exact pow_le_pow_right₀ one_le_two (add_four_le_four_pow_add_two i)
    have hinv : (dblPoleReal (i + 1))⁻¹ ≤ (1 / 2 : ℝ) ^ (i + 4) := by
      rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) hpow
    exact (mul_le_mul_of_nonneg_left hμ (inv_nonneg.mpr
      (by linarith [dblPoleReal_pos_succ i]))).trans ((mul_one _).trans_le hinv)
  have hlow_aux : ∀ M : ℕ, 1 - ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (i + 4) ≤
        ∏ i ∈ Finset.range M, ‖(1 - Polynomial.C (dblPole (i + 1))⁻¹ * Polynomial.X).eval μ‖ := by
    intro M; induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hstep : 1 - (1 / 2 : ℝ) ^ (k + 4) ≤
          ‖(1 - Polynomial.C (dblPole (k + 1))⁻¹ * Polynomial.X).eval μ‖ := by
        have htri := norm_sub_norm_le 1
          ((1 - Polynomial.C (dblPole (k + 1))⁻¹ * Polynomial.X).eval μ)
        rw [norm_one, norm_sub_rev] at htri; linarith [hsub_le k]
      have h1_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ (k + 4) := by
        have : (1 / 2 : ℝ) ^ (k + 4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range k,
          ‖(1 - Polynomial.C (dblPole (i + 1))⁻¹ * Polynomial.X).eval μ‖ :=
        Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 4) := by positivity
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 4) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      exact (show 1 - ((∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 4)) + (1 / 2 : ℝ) ^ (k + 4)) ≤
          (1 - ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 4)) * (1 - (1 / 2 : ℝ) ^ (k + 4)) by
          nlinarith).trans (mul_le_mul ih hstep h1_nonneg hprod_nonneg)
  have hsum_le : ∑ i ∈ Finset.range N', (1 / 2 : ℝ) ^ (i + 4) ≤ 1 / 8 :=
    sum_half_pow_add_four_le N'
  refine ⟨?_, ?_⟩
  · rw [dblTestPoly, Polynomial.eval_prod, norm_prod]; linarith [hlow_aux N']
  · refine (norm_eval_dblTestPoly_le μ).trans ?_
    refine (Finset.prod_le_prod₀ (s := Finset.range N')
      (f := fun i ↦ 1 + ‖μ‖ / dblPoleReal (i + 1)) (g := fun i ↦ 1 + (dblPoleReal (i + 1))⁻¹)
      (fun i _ ↦ add_nonneg zero_le_one
        (div_nonneg (norm_nonneg μ) (by linarith [dblPoleReal_pos_succ i])))
      fun i _ ↦ by
        rw [← one_div]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right hμ
          (show (0 : ℝ) ≤ dblPoleReal (i + 1) by linarith [dblPoleReal_pos_succ i]))).trans
        (prod_one_add_inv_dblPoleReal_le N')

private lemma minimalDenom_weightedMonomialCore_bounds {N : ℕ} (hN : 1 ≤ N) {Q : ℂ[X]}
    (hmin : IsMinimalDenom (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (3 * N))
      (meromorphicPoleMap dblPole geomResidueW) (weightedMonomialCore N) Q) :
    (1 / 2 : ℝ) ≤ ‖Q.coeff 0‖ ∧ ‖Q.coeff 0‖ ≤ 1 ∧
      ∀ μ : ℂ, ‖μ‖ ≤ 1 / 4 → (5 / 16 : ℝ) ≤ ‖Q.eval μ‖ ∧ ‖Q.eval μ‖ ≤ 3 := by
  rcases Nat.exists_eq_add_of_le hN with ⟨m₀, rfl⟩
  rw [add_comm 1 m₀] at *
  set N' : ℕ := m₀ + 1
  obtain ⟨hcoeff0_ge, hcoeff0_le_one, hS_le_two⟩ :=
    minimalDenom_weightedMonomialCore_poles_eval_bound hmin
  refine ⟨hcoeff0_ge, hcoeff0_le_one, fun μ hμ ↦ ?_⟩
  let D : ℂ[X] := Q - Polynomial.C (Q.coeff 0) * dblTestPoly N'
  have hD_mem : D ∈ Polynomial.degreeLE ℂ N' :=
    Submodule.sub_mem _ hmin.mem_degreeLE (by
      rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (dblTestPoly_mem_degreeLE N'))
  have hD_deg_lt : D.degree < (Finset.univ : Finset (Fin (N' + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.mem_degreeLE.mp hD_mem).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N'))
  have hD_interp := Lagrange.eq_interpolate (lagrangeNodes_injOn N') hD_deg_lt
  rw [Lagrange.interpolate_apply, Fin.sum_univ_succ] at hD_interp
  have hD0 : D.eval (lagrangeNodes N' 0) = 0 := by
    simp [D, lagrangeNodes, dblPole, dblPoleReal, dblTestPoly_eval_zero,
      Polynomial.coeff_zero_eq_eval_zero]
  have hD_eval_μ : D.eval μ =
      ∑ j : Fin N', Q.eval (dblPole (j.1 + 1)) *
        (Lagrange.basis Finset.univ (lagrangeNodes N') j.succ).eval μ := by
    conv_lhs => rw [hD_interp]
    rw [hD0, map_zero, zero_mul, zero_add, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]; congr 1
    simp [D, lagrangeNodes, dblTestPoly_eval_pole_zero (by omega : 1 ≤ j.1 + 1)
      (by omega : j.1 + 1 ≤ N')]
  have hμ_le1 : ‖μ‖ ≤ 1 := by linarith
  have hRN : (65536 : ℝ) ≤ dblPoleReal N' := dblPoleReal_pos_succ m₀
  set S_eval : ℝ := ∑ j ∈ Finset.range N', ‖Q.eval (dblPole (j + 1))‖ ^ 2
  have hS_nn : 0 ≤ S_eval := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD_norm_le : ‖D.eval μ‖ ≤ 1 / 16 := by
    have htri : ‖D.eval μ‖ ≤
        ∑ j : Fin N', ‖Q.eval (dblPole (j.1 + 1))‖ * (4 : ℝ) ^ N' := by
      rw [hD_eval_μ]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_eval_lagrangeBasis_le j.succ hμ_le1) (norm_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N'))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖Q.eval (dblPole (j.1 + 1))‖ * (4 : ℝ) ^ N')
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hS_fin : (∑ j : Fin N', ‖Q.eval (dblPole (j.1 + 1))‖ ^ 2) = S_eval :=
      Fin.sum_univ_eq_sum_range (fun j ↦ ‖Q.eval (dblPole (j + 1))‖ ^ 2) N'
    have hD_sq : ‖D.eval μ‖ ^ 2 ≤ (N' : ℝ) * (16 : ℝ) ^ N' * S_eval := by
      have h1 := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
      have hsum_id : (∑ j : Fin N', (‖Q.eval (dblPole (j.1 + 1))‖ * (4 : ℝ) ^ N') ^ 2) =
          (16 : ℝ) ^ N' * S_eval := by
        rw [← hS_fin, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, ← pow_mul, mul_comm N' 2, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num, mul_comm]
      rw [hsum_id] at h1; linarith
    have hN_le2 : (N' : ℝ) ≤ (2 : ℝ) ^ N' := by
      have := Nat.lt_two_pow_self (n := N'); exact_mod_cast this.le
    have h32_le : (N' : ℝ) * (16 : ℝ) ^ N' ≤ dblPoleReal N' ^ N' :=
      (mul_le_mul_of_nonneg_right hN_le2 (by positivity)).trans
        ((by rw [← mul_pow]; norm_num : (2 : ℝ) ^ N' * (16 : ℝ) ^ N' = (32 : ℝ) ^ N').trans_le
          (pow_le_pow_left₀ (by norm_num) (by linarith) N'))
    have hmul_inv : dblPoleReal N' ^ N' * (dblPoleReal N' ^ (4 * N'))⁻¹ =
        (dblPoleReal N' ^ (3 * N'))⁻¹ := by
      have hne1 : dblPoleReal N' ^ N' ≠ 0 := by positivity
      have hne3 : dblPoleReal N' ^ (3 * N') ≠ 0 := by positivity
      rw [show dblPoleReal N' ^ (4 * N') = dblPoleReal N' ^ N' * dblPoleReal N' ^ (3 * N') by
          rw [← pow_add]; congr 1; omega,
        mul_inv]
      field_simp [hne1, hne3]
    have hD_sq2 : ‖D.eval μ‖ ^ 2 ≤ 2 * (dblPoleReal N' ^ (3 * N'))⁻¹ :=
      hD_sq.trans ((mul_le_mul h32_le hS_le_two hS_nn (by positivity)).trans_eq
        (by rw [← mul_assoc, mul_comm (dblPoleReal N' ^ N') 2, mul_assoc, hmul_inv]))
    have hRN3_ge : (512 : ℝ) ≤ dblPoleReal N' ^ (3 * N') :=
      (by norm_num : (512 : ℝ) ≤ 65536 ^ 1).trans
        ((pow_le_pow_left₀ (by norm_num) hRN 1).trans (pow_le_pow_right₀ (by linarith) (by omega)))
    have hinv3 : (dblPoleReal N' ^ (3 * N'))⁻¹ ≤ 1 / 512 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hRN3_ge
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_; linarith
  have hT_bounds := dblTestPoly_norm_eval_bounds N' hμ_le1
  have hQ_eq : Q.eval μ = Q.coeff 0 * (dblTestPoly N').eval μ + D.eval μ := by simp [D]
  have hQ_lb : (5 / 16 : ℝ) ≤ ‖Q.eval μ‖ := by
    have htri := norm_sub_norm_le (Q.coeff 0 * (dblTestPoly N').eval μ) (-D.eval μ)
    rw [sub_neg_eq_add, norm_neg, norm_mul, ← hQ_eq] at htri
    nlinarith [norm_nonneg (Q.coeff 0), norm_nonneg ((dblTestPoly N').eval μ)]
  have hQ_ub : ‖Q.eval μ‖ ≤ 3 := by
    rw [hQ_eq]; refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    nlinarith [norm_nonneg (Q.coeff 0), norm_nonneg ((dblTestPoly N').eval μ)]
  exact ⟨hQ_lb, hQ_ub⟩

/-- Pole at the root-bound center counterexample: on `ℓ²(ℕ, ℂ)` over the closed unit disc
`K = Metric.closedBall 0 1` with Fejér points `Ξ S = Complex.fejerFinset K S`, exterior Green
potential `Φ = Complex.exteriorGreenPotential K`, super-exponentially separated poles
`pole 0 = 0`, `pole (n + 1) = (2 : ℂ) ^ (4 ^ (n + 2))`, pairwise orthogonal square-summable
nonvanishing residues `v n = (2 : ℝ) ^ (-(n : ℤ)) • lpBasis n` (`∀ n, v n ≠ 0`), schedules
`N k = k + 1` and `S k = 3 * (k + 1)`, and weighted monomial Hilbertian norms `c N` satisfying
`HasUniformRootBoundsAt c 0 1 1 1` centered at `μ₀ = 0 = pole 0`, **every** minimal denominator
sequence `Q₀ : ℕ → ℂ[X]` (`∀ k, IsMinimalDenom (Ξ (S k)) (meromorphicPoleMap pole v) (c (N k))
(Q₀ k)`) satisfies:
1. `ENNReal.ofReal (1 / 4) ≤ minRootDist (Q₀ k) (pole 0)` for all `k` (hence
   `minRootDist (Q₀ k) (pole 0)` does not converge to `0`); and
2. on the compact segment `E = Complex.ofReal '' Set.Icc (1 / 8 : ℝ) (1 / 4) ⊆ K \ Set.range pole`,
   `Complex.logCapacity {μ ∈ E | (1 / 4 : ℝ) ≤ ‖meromorphicPoleMap pole v μ -
   rationalInterpolant (Ξ (S k)) (meromorphicPoleMap pole v) (Q₀ k) μ‖} = 1 / 32` for all `k`
   (hence the error-level logarithmic capacity does not converge to `0`). -/
theorem counterexample_center_at_pole_variable_degree :
    ∃ (pole : ℕ → ℂ) (v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (N S : ℕ → ℕ)
      (c : (n : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ n)),
      let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
      let Ξ : ℕ → Finset ℂ := Complex.fejerFinset K
      let Φ : ℂ → ℝ := Complex.exteriorGreenPotential K
      let E : Set ℂ := Complex.ofReal '' Set.Icc (1 / 8 : ℝ) (1 / 4)
      Complex.IsAdmissibleCompactDomain K ∧ IsNodalPotential K Ξ Φ ∧
      HasUniformRootBoundsAt c 0 1 1 1 ∧
      pole 0 = 0 ∧ Function.Injective pole ∧ Tendsto (fun n ↦ ‖pole n‖) atTop atTop ∧
      Monotone (fun n ↦ Φ (pole n)) ∧ (∀ S' ≥ 1, ∀ μ' ∈ Ξ S', μ' ∉ Set.range pole) ∧
      (Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) ∧ (Summable fun i ↦ ‖v i‖ ^ 2) ∧
      (Summable fun i ↦ ‖v i‖) ∧ (∀ n : ℕ, v n ≠ 0) ∧
      StrictMono N ∧ StrictMono S ∧ Tendsto N atTop atTop ∧ Tendsto S atTop atTop ∧
      (∀ k, N k < S k) ∧ IsCompact E ∧ E ⊆ K \ Set.range pole ∧
      ∀ Q₀ : ℕ → ℂ[X],
        (∀ k, IsMinimalDenom (Ξ (S k)) (meromorphicPoleMap pole v) (c (N k)) (Q₀ k)) →
        (∀ k, ENNReal.ofReal (1 / 4) ≤ minRootDist (Q₀ k) (pole 0)) ∧
        (¬ Tendsto (fun k ↦ minRootDist (Q₀ k) (pole 0)) atTop (𝓝 0)) ∧
        (∀ k, Complex.logCapacity
          {μ ∈ E | (1 / 4 : ℝ) ≤ ‖meromorphicPoleMap pole v μ -
            rationalInterpolant (Ξ (S k)) (meromorphicPoleMap pole v) (Q₀ k) μ‖} = 1 / 32) ∧
        (¬ Tendsto
          (fun k ↦ Complex.logCapacity
            {μ ∈ E | (1 / 4 : ℝ) ≤ ‖meromorphicPoleMap pole v μ -
              rationalInterpolant (Ξ (S k)) (meromorphicPoleMap pole v) (Q₀ k) μ‖})
          atTop (𝓝 0)) := by
  let N : ℕ → ℕ := fun k ↦ k + 1
  let S : ℕ → ℕ := fun k ↦ 3 * (k + 1)
  let E : Set ℂ := Complex.ofReal '' Set.Icc (1 / 8 : ℝ) (1 / 4)
  have hK_adm := Complex.isAdmissibleCompactDomain_closedBall (0 : ℂ) one_pos
  have hpole_cof : Tendsto (fun i ↦ ‖dblPole i‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ dblPole_norm_tendsto
  have hE_comp : IsCompact E := isCompact_Icc.image Complex.continuous_ofReal
  have hE_notPole : ∀ μ ∈ E, μ ∉ Set.range dblPole := by
    rintro _ ⟨x, hx, rfl⟩ ⟨i, hi⟩
    have hn := congrArg norm hi
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1]), norm_dblPole] at hn
    cases i with
    | zero => simp [dblPoleReal] at hn; linarith [hx.1]
    | succ m => linarith [dblPoleReal_pos_succ m, hx.2]
  have hE_sub : E ⊆ Metric.closedBall (0 : ℂ) 1 \ Set.range dblPole := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, hE_notPole _ ⟨x, hx, rfl⟩⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  refine ⟨dblPole, geomResidueW, N, S, weightedMonomialCore, hK_adm, isNodalPotential_unitDiskW,
    hasUniformRootBoundsAt_weightedMonomialCore, by simp [dblPole, dblPoleReal],
    dblPole_injective, dblPole_norm_tendsto, dblPole_potential_monotone,
    fun _ _ _ hμ' ↦ fejerFinset_closedBall_notMem_range_dblPole hμ',
    pairwise_orthogonal_geomResidueW, summable_norm_geomResidueW_sq,
    summable_norm_geomResidueW, geomResidueW_ne_zero,
    fun _ _ h ↦ Nat.add_lt_add_right h 1, fun _ _ h ↦ by dsimp [S]; omega,
    (tendsto_add_atTop_nat 1).comp tendsto_id,
    tendsto_atTop_mono (fun k ↦ by dsimp [S]; omega) ((tendsto_add_atTop_nat 1).comp tendsto_id),
    fun k ↦ by dsimp [N, S]; omega, hE_comp, hE_sub, fun Q₀ hQ₀ ↦ ?_⟩
  have hroot_ge : ∀ k, ENNReal.ofReal (1 / 4) ≤ minRootDist (Q₀ k) (dblPole 0) :=
    fun k ↦ ofReal_le_minRootDist_of_forall_rootsW fun ξ hξ ↦ by
      have hk := minimalDenom_weightedMonomialCore_bounds (show 1 ≤ k + 1 by omega) (hQ₀ k)
      have h0 : (Q₀ k).eval ξ = 0 := Polynomial.IsRoot.def.mp (Polynomial.isRoot_of_mem_roots hξ)
      rw [show dblPole 0 = 0 by simp [dblPole, dblPoleReal], sub_zero]
      by_contra hlt; push Not at hlt
      have hne0 : ‖(Q₀ k).eval ξ‖ = 0 := by rw [h0, norm_zero]
      linarith [(hk.2.2 ξ hlt.le).1]
  have hnot_root : ¬ Tendsto (fun k ↦ minRootDist (Q₀ k) (dblPole 0)) atTop (𝓝 0) :=
    fun ht ↦ by
      obtain ⟨k, hk⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr
        (by norm_num : (0 : ℝ) < 1 / 4))))
      exact not_lt_of_ge (hroot_ge k) (hk k le_rfl)
  have herr_ge : ∀ k, ∀ μ ∈ E,
      (1 / 4 : ℝ) ≤ ‖meromorphicPoleMap dblPole geomResidueW μ -
        rationalInterpolant (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (S k))
          (meromorphicPoleMap dblPole geomResidueW) (Q₀ k) μ‖ := by
    rintro k _ ⟨x, hx, rfl⟩
    set μ : ℂ := (x : ℂ)
    set ΞS := Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (S k)
    have hμ_ball : ‖μ‖ ≤ 1 / 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1])]; exact hx.2
    have hμ_ge : (1 / 8 : ℝ) ≤ ‖μ‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1])]; exact hx.1
    have hμ_ne : μ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hk := minimalDenom_weightedMonomialCore_bounds (show 1 ≤ k + 1 by omega) (hQ₀ k)
    have hQμ_bounds := hk.2.2 μ hμ_ball
    have hQμ_ne : (Q₀ k).eval μ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hcard : N k < ΞS.card := by
      rw [Complex.card_fejerFinset hK_adm (S k)]; dsimp [N, S]; omega
    have hΞ_avoid : ∀ μ' ∈ ΞS, μ' ∉ Set.range dblPole :=
      fun _ hμ' ↦ fejerFinset_closedBall_notMem_range_dblPole hμ'
    have hμ_notMem : μ ∉ Set.range dblPole := hE_notPole μ ⟨x, hx, rfl⟩
    have hcleared := eval_smul_sub_rationalInterpolant ΞS
      (meromorphicPoleMap dblPole geomResidueW) hQμ_ne
    rw [eval_smul_meromorphicPoleMap_sub_moduleInterpolate_of_orthogonal hpole_cof
      pairwise_orthogonal_geomResidueW summable_norm_geomResidueW_sq hΞ_avoid
      (hQ₀ k).mem_degreeLE hcard hμ_notMem] at hcleared
    have hsum_term := summable_interpErrorTerm_of_orthogonal hpole_cof
      pairwise_orthogonal_geomResidueW summable_norm_geomResidueW_sq
      (hQ₀ k).mem_degreeLE hcard hμ_notMem
    have hinner := congrArg (fun w : L2SeqW ↦ ⟪lpBasisW 0, w⟫_ℂ) hcleared
    rw [inner_smul_right, inner_smul_right,
      show ⟪lpBasisW 0, ∑' i : ℕ, ((Q₀ k).eval (dblPole i) /
        ((dblPole i - μ) * (Lagrange.nodal ΞS id).eval (dblPole i))) • geomResidueW i⟫_ℂ =
        (innerSL ℂ (lpBasisW 0)) (∑' i : ℕ, ((Q₀ k).eval (dblPole i) /
          ((dblPole i - μ) * (Lagrange.nodal ΞS id).eval (dblPole i))) • geomResidueW i) from rfl,
      (innerSL ℂ (lpBasisW 0)).map_tsum hsum_term] at hinner
    have htsum_0 : (∑' i : ℕ, (innerSL ℂ (lpBasisW 0))
        (((Q₀ k).eval (dblPole i) /
          ((dblPole i - μ) * (Lagrange.nodal ΞS id).eval (dblPole i))) • geomResidueW i)) =
        ((Q₀ k).coeff 0 / μ) := by
      rw [tsum_eq_single 0]
      · change ⟪lpBasisW 0, (((Q₀ k).eval (dblPole 0) /
            ((dblPole 0 - μ) * (Lagrange.nodal ΞS id).eval (dblPole 0))) • geomResidueW 0)⟫_ℂ = _
        have hnod0 : (Lagrange.nodal ΞS id).eval (dblPole 0) = -1 := by
          dsimp only [ΞS, S]; rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]
          simp [dblPole, dblPoleReal, zero_pow (by omega : 3 * (k + 1) ≠ 0)]
        have hv0 : geomResidueW 0 = lpBasisW 0 := by simp [geomResidueW]
        rw [inner_smul_right, hv0, inner_self_eq_norm_sq_to_K, norm_lpBasisW, hnod0,
          show dblPole 0 = 0 by simp [dblPole, dblPoleReal],
          Polynomial.coeff_zero_eq_eval_zero]
        simp only [map_one, one_pow, mul_one, zero_sub, mul_neg, neg_neg]
      · intro i hi
        change ⟪lpBasisW 0, _ • geomResidueW i⟫_ℂ = 0
        rw [inner_smul_right]; dsimp only [geomResidueW]
        rw [inner_smul_right, inner_lpBasisW_ne (Ne.symm hi), mul_zero, mul_zero]
    rw [htsum_0] at hinner
    have hnorm_in := congrArg norm hinner
    rw [norm_mul, norm_mul, norm_div] at hnorm_in
    have hnod_μ : (3 / 4 : ℝ) ≤ ‖(Lagrange.nodal ΞS id).eval μ‖ := by
      dsimp only [ΞS, S]; rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]
      simp only [eval_sub, eval_pow, eval_X, eval_one]
      have htri := norm_sub_norm_le 1 (μ ^ (3 * (k + 1)))
      rw [norm_one, norm_sub_rev, norm_pow] at htri
      have hpow_le : ‖μ‖ ^ (3 * (k + 1)) ≤ (1 / 4 : ℝ) ^ 3 :=
        (pow_le_pow_left₀ (norm_nonneg _) hμ_ball _).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      linarith
    have hcs : ‖⟪lpBasisW 0, meromorphicPoleMap dblPole geomResidueW μ -
        rationalInterpolant ΞS (meromorphicPoleMap dblPole geomResidueW) (Q₀ k) μ⟫_ℂ‖ ≤
        ‖meromorphicPoleMap dblPole geomResidueW μ -
          rationalInterpolant ΞS (meromorphicPoleMap dblPole geomResidueW) (Q₀ k) μ‖ := by
      simpa [norm_lpBasisW] using norm_inner_le_norm (lpBasisW 0)
        (meromorphicPoleMap dblPole geomResidueW μ -
          rationalInterpolant ΞS (meromorphicPoleMap dblPole geomResidueW) (Q₀ k) μ)
    set err := ‖meromorphicPoleMap dblPole geomResidueW μ -
      rationalInterpolant ΞS (meromorphicPoleMap dblPole geomResidueW) (Q₀ k) μ‖
    have hmul_eq : ‖(Q₀ k).eval μ‖ * ‖⟪lpBasisW 0, meromorphicPoleMap dblPole geomResidueW μ -
          rationalInterpolant ΞS (meromorphicPoleMap dblPole geomResidueW) (Q₀ k) μ⟫_ℂ‖ * ‖μ‖ =
        ‖(Lagrange.nodal ΞS id).eval μ‖ * ‖(Q₀ k).coeff 0‖ := by
      rw [hnorm_in, mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hμ_ne)]
    have hprod_le : (3 / 8 : ℝ) ≤ 3 * err * (1 / 4) := by
      have h1 : (3 / 8 : ℝ) ≤ ‖(Lagrange.nodal ΞS id).eval μ‖ * ‖(Q₀ k).coeff 0‖ := by
        nlinarith [norm_nonneg ((Q₀ k).coeff 0)]
      have h2 : ‖(Q₀ k).eval μ‖ * ‖⟪lpBasisW 0, meromorphicPoleMap dblPole geomResidueW μ -
            rationalInterpolant ΞS (meromorphicPoleMap dblPole geomResidueW) (Q₀ k) μ⟫_ℂ‖ * ‖μ‖ ≤
          3 * err * (1 / 4) := by gcongr; linarith
      linarith
    linarith
  have hcap_eq : ∀ k, Complex.logCapacity
      {μ ∈ E | (1 / 4 : ℝ) ≤ ‖meromorphicPoleMap dblPole geomResidueW μ -
        rationalInterpolant (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (S k))
          (meromorphicPoleMap dblPole geomResidueW) (Q₀ k) μ‖} = 1 / 32 := fun k ↦ by
    have hset : {μ ∈ E | (1 / 4 : ℝ) ≤ ‖meromorphicPoleMap dblPole geomResidueW μ -
        rationalInterpolant (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (S k))
          (meromorphicPoleMap dblPole geomResidueW) (Q₀ k) μ‖} = E := by
      ext μ; simp only [mem_ofPred, and_iff_left_iff_imp]; exact herr_ge k μ
    rw [hset]; dsimp only [E]
    rw [Complex.logCapacity_ofReal_Icc (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)]; norm_num
  refine ⟨hroot_ge, hnot_root, hcap_eq, fun ht ↦ ?_⟩
  rw [funext hcap_eq] at ht
  exact (by norm_num : (1 / 32 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds ht)

end Discrepancy4

end Papers.arxiv_1905_12954
