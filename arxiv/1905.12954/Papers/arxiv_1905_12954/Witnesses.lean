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
public import Papers.arxiv_1905_12954.PolynomialNorms

import TauCeti.MeasureTheory.Function.AreaFormula.Circle

/-!
# Intended-Domain Joint-Hypothesis Non-Vacuity Witnesses

Provides compiling, `[Nontrivial]` intended-domain witnesses verifying that all standing domain,
nodal-potential, uniform polynomial root-product bound, pole-separation, residue orthogonality,
summability, linear-independence, and strict potential-gap hypotheses of Davide Pradovera,
*Interpolatory rational model order reduction of parametric problems lacking uniform inf-sup
stability* (`RMOR.tex`, `arXiv:1905.12954v2`) hold simultaneously on
concrete Hilbert spaces and parameter domains:

1. **Closed unit disc (`Metric.closedBall 0 1`) with monomial norm**:
   `exists_intended_domain_unitDisk_witness`.
2. **Chebyshev segment (`[-1, 1]`) with exterior circle $L^2(\Gamma)$ norm**:
   `exists_intended_domain_segment_jordanL2_witness`.

## Main declarations

* `exists_intended_domain_unitDisk_witness`
* `exists_intended_domain_segment_jordanL2_witness`

## Source correspondence

* `RMOR.tex`:
  - Section 3.1 (`\label{sec:Convergence preliminaries}`, `\label{as:with_scale}`,
    `\label{eq:monomial_norm}`): `exists_intended_domain_unitDisk_witness`.
  - Section 3.4 & Appendix A (`\label{sec:nonortho}`, `\label{ap:with_scale}`,
    `\label{eq:hierarchical_norm}`): `exists_intended_domain_segment_jordanL2_witness`.
-/

public section

namespace Papers.arxiv_1905_12954

open Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal InnerProductSpace lp Polynomial Real

section IntendedDomainWitnesses

private abbrev L2SeqW : Type := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def lpBasisW (n : ℕ) : L2SeqW :=
  lp.single 2 n (1 : ℂ)

private lemma norm_lpBasisW (n : ℕ) : ‖lpBasisW n‖ = 1 := by
  dsimp only [lpBasisW]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

private lemma lpBasisW_ne_zero (n : ℕ) : lpBasisW n ≠ 0 := fun h0 ↦ by
  have h1 := norm_lpBasisW n; rw [h0, norm_zero] at h1; norm_num at h1

private lemma inner_lpBasisW_ne {i j : ℕ} (hij : i ≠ j) : ⟪lpBasisW i, lpBasisW j⟫_ℂ = 0 := by
  dsimp only [lpBasisW]
  have h0 : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) i = 0 := by
    simp [lp.single_apply, Ne.symm hij]
  rw [lp.inner_single_left, h0, inner_zero_right]

private lemma linearIndependent_of_pairwise_orthogonal_ne_zeroW {ι V : Type*} [Finite ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : ι → V}
    (horth : Pairwise fun i j ↦ ⟪w i, w j⟫_ℂ = 0) (hne : ∀ i, w i ≠ 0) :
    LinearIndependent ℂ w := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]; intro g hg k
  have h0 : ⟪w k, ∑ i : ι, g i • w i⟫_ℂ = 0 := by rw [hg, inner_zero_right]
  rw [inner_sum] at h0
  have hterm : ∀ i : ι, ⟪w k, g i • w i⟫_ℂ = if i = k then g k * ⟪w k, w k⟫_ℂ else 0 := fun i ↦ by
    rw [inner_smul_right]; split_ifs with h <;> [subst h; rw [horth (Ne.symm h)]] <;> ring
  simp_rw [hterm] at h0; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  exact (mul_eq_zero.mp h0).resolve_right (inner_self_ne_zero.mpr (hne k))

private lemma norm_fejerFinset_closedBall_zero_oneW {S : ℕ} {μ' : ℂ}
    (hμ' : μ' ∈ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S) : ‖μ'‖ = 1 := by
  have hK := Complex.isAdmissibleCompactDomain_closedBall (0 : ℂ) one_pos
  have hfr := Complex.fejerFinset_subset_frontier hK S hμ'
  rw [frontier_closedBall (0 : ℂ) one_ne_zero] at hfr
  exact mem_sphere_zero_iff_norm.mp hfr

private lemma exteriorGreenPotential_closedBall_zero_oneW (z : ℂ) :
    Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) z = max 1 ‖z‖ := by
  simpa using Complex.exteriorGreenPotential_closedBall (0 : ℂ) one_pos z

private lemma sSup_exteriorGreenPotential_closedBall_zero_oneW :
    sSup (Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) ''
      Metric.closedBall (0 : ℂ) 1) = 1 := by
  have himg : Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) ''
      Metric.closedBall (0 : ℂ) 1 = {1} := by
    ext y; simp only [mem_image, mem_singleton_iff]
    refine ⟨?_, fun hy ↦ ⟨0, mem_closedBall_self zero_le_one, by
      rw [Complex.exteriorGreenPotential_of_mem (mem_closedBall_self zero_le_one),
        Complex.logCapacity_closedBall 0 zero_le_one, hy]⟩⟩
    rintro ⟨z, hz, rfl⟩
    rw [Complex.exteriorGreenPotential_of_mem hz, Complex.logCapacity_closedBall 0 zero_le_one]
  rw [himg, csSup_singleton]

private lemma norm_natCast_add_eqW (m k : ℕ) : ‖((m : ℂ) + (k : ℂ))‖ = (m : ℝ) + (k : ℝ) := by
  rw [show (m : ℂ) + (k : ℂ) = (((m : ℝ) + (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private def stdDiskPoleW : ℕ → ℂ | 0 => 0 | n + 1 => (n + 2 : ℂ)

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
  rw [add_comm 1 m, show stdDiskPoleW (m + 1) = (m : ℂ) + (2 : ℕ) from by simp [stdDiskPoleW],
    norm_natCast_add_eqW m 2]
  linarith [le_max_left B 0, Nat.le_ceil (max B 0),
    Nat.cast_le (α := ℝ).mpr (by omega : ⌈max B 0⌉₊ ≤ m)]

private lemma stdDiskPoleW_potential (n : ℕ) :
    Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) (stdDiskPoleW n) =
      (n + 1 : ℝ) := by
  rw [exteriorGreenPotential_closedBall_zero_oneW]
  cases n with
  | zero => simp [stdDiskPoleW]
  | succ m =>
    change max 1 ‖(m : ℂ) + (2 : ℕ)‖ = ((m + 1 : ℕ) : ℝ) + 1
    rw [norm_natCast_add_eqW m 2,
      max_eq_right (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m])]
    push_cast; ring

private lemma stdDiskPoleW_potential_monotone :
    Monotone (fun n ↦ Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1)
      (stdDiskPoleW n)) := fun a b hab ↦ by
  dsimp only; rw [stdDiskPoleW_potential a, stdDiskPoleW_potential b]
  linarith [Nat.cast_le (α := ℝ).mpr hab]

private lemma fejerFinset_closedBall_notMem_range_stdDiskPoleW {S : ℕ} {μ' : ℂ}
    (hμ' : μ' ∈ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S) :
    μ' ∉ Set.range stdDiskPoleW := by
  rintro ⟨i, rfl⟩
  have hn := norm_fejerFinset_closedBall_zero_oneW hμ'
  cases i with
  | zero => simp [stdDiskPoleW] at hn
  | succ m =>
    change ‖(m : ℂ) + (2 : ℕ)‖ = 1 at hn
    rw [norm_natCast_add_eqW m 2] at hn
    norm_num at hn; linarith [Nat.cast_nonneg (α := ℝ) m]

private noncomputable def geomResidueW (n : ℕ) : L2SeqW :=
  (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) • lpBasisW n

private lemma norm_geomResidueW (n : ℕ) : ‖geomResidueW n‖ = (1 / 2 : ℝ) ^ n := by
  dsimp only [geomResidueW]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg zero_le_two _),
    norm_lpBasisW, mul_one, zpow_neg, zpow_natCast, one_div, inv_pow]

private lemma geomResidueW_ne_zero (n : ℕ) : geomResidueW n ≠ 0 := fun h0 ↦ by
  have h1 := norm_geomResidueW n; rw [h0, norm_zero] at h1
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]

private lemma pairwise_orthogonal_geomResidueW :
    Pairwise fun i j ↦ ⟪geomResidueW i, geomResidueW j⟫_ℂ = 0 := fun _ _ hij ↦ by
  dsimp only [geomResidueW]
  rw [inner_smul_left, inner_smul_right, inner_lpBasisW_ne hij, mul_zero, mul_zero]

private lemma summable_norm_geomResidueW : Summable fun n ↦ ‖geomResidueW n‖ := by
  simp_rw [norm_geomResidueW]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma summable_norm_geomResidueW_sq : Summable fun n ↦ ‖geomResidueW n‖ ^ 2 := by
  have heq : (fun n : ℕ ↦ ‖geomResidueW n‖ ^ 2) = fun n ↦ (1 / 4 : ℝ) ^ n := by
    ext n; rw [norm_geomResidueW, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [heq]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma isNodalPotential_unitDiskW :
    IsNodalPotential (Metric.closedBall (0 : ℂ) 1)
      (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1))
      (Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1)) :=
  isNodalPotential_fejerFinset (Complex.isAdmissibleCompactDomain_closedBall 0 one_pos)

/-- **Intended-domain witness on the closed unit disc**: on `ℓ²(ℕ, ℂ)` with
`K = Metric.closedBall 0 1`, Walsh's Fejér points `Complex.fejerFinset K`, exterior Green potential
`Complex.exteriorGreenPotential K`, and shifted monomial norm `monomialInnerCore 0`,
all standing pole, potential, orthogonality, summability, linear-independence, and strict
potential-separation hypotheses hold simultaneously for every `N ≥ 1`. -/
theorem exists_intended_domain_unitDisk_witness :
    ∃ (pole : ℕ → ℂ) (v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
      let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
      let Ξ : ℕ → Finset ℂ := Complex.fejerFinset K
      let Φ : ℂ → ℝ := Complex.exteriorGreenPotential K
      IsNodalPotential K Ξ Φ ∧
      HasUniformRootBoundsAt (monomialInnerCore 0) 0 1 1 1 ∧
      Function.Injective pole ∧ Tendsto (fun n ↦ ‖pole n‖) atTop atTop ∧
      Monotone (fun n ↦ Φ (pole n)) ∧ (Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) ∧
      (Summable fun i ↦ ‖v i‖ ^ 2) ∧ (Summable fun i ↦ ‖v i‖) ∧
      (∀ j, v j ≠ 0) ∧ (∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole) ∧
      ∀ N ≥ 1, LinearIndependent ℂ (fun j : Fin N ↦ v j.1) ∧
        sSup (Φ '' K) < Φ (pole N) ∧ (∀ j : Fin N, Φ (pole j.1) < Φ (pole N)) ∧
        Φ (pole N) < Φ (pole (N + 1)) := by
  refine ⟨stdDiskPoleW, geomResidueW, isNodalPotential_unitDiskW,
    hasUniformRootBoundsAt_monomialInnerCore 0, stdDiskPoleW_injective,
    stdDiskPoleW_norm_tendsto, stdDiskPoleW_potential_monotone, pairwise_orthogonal_geomResidueW,
    summable_norm_geomResidueW_sq, summable_norm_geomResidueW, geomResidueW_ne_zero,
    fun _ _ _ hμ' ↦ fejerFinset_closedBall_notMem_range_stdDiskPoleW hμ', fun N hN ↦
    ⟨linearIndependent_of_pairwise_orthogonal_ne_zeroW
        (fun i j hij ↦ pairwise_orthogonal_geomResidueW (Fin.val_ne_of_ne hij))
        (fun j ↦ geomResidueW_ne_zero j.1),
      by rw [sSup_exteriorGreenPotential_closedBall_zero_oneW, stdDiskPoleW_potential]
         linarith [Nat.one_le_cast (α := ℝ).mpr hN],
      fun j ↦ by rw [stdDiskPoleW_potential, stdDiskPoleW_potential]
                 linarith [Nat.cast_lt (α := ℝ).mpr j.isLt],
      by rw [stdDiskPoleW_potential, stdDiskPoleW_potential]; push_cast; linarith⟩⟩

private noncomputable def joukowskyPoleW (n : ℕ) : ℂ := (((n + 2 : ℂ) + (n + 2 : ℂ)⁻¹) / 2)

private lemma joukowskyPoleW_re (n : ℕ) :
    (joukowskyPoleW n).re = ((n : ℝ) + 2 + ((n : ℝ) + 2)⁻¹) / 2 := by
  dsimp only [joukowskyPoleW]
  rw [show (((n + 2 : ℂ) + (n + 2 : ℂ)⁻¹) / 2) =
    ((((n : ℝ) + 2 + ((n : ℝ) + 2)⁻¹) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

private lemma one_lt_joukowskyPoleW_re (n : ℕ) : 1 < (joukowskyPoleW n).re := by
  rw [joukowskyPoleW_re]
  linarith [Nat.cast_nonneg (α := ℝ) n, inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)]

private lemma joukowskyPoleW_notMem_unitSeg (n : ℕ) :
    joukowskyPoleW n ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
  rintro ⟨x, hx, hxeq⟩; have hre := congrArg Complex.re hxeq; rw [Complex.ofReal_re] at hre
  linarith [one_lt_joukowskyPoleW_re n, hx.2]

private lemma joukowskyPoleW_potential (n : ℕ) :
    Complex.exteriorGreenPotential (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) (joukowskyPoleW n) =
      ((n : ℝ) + 2) / 2 := by
  classical
  rw [Complex.exteriorGreenPotential_ofReal_Icc_neg_one_one,
    ite_eq_right (joukowskyPoleW_notMem_unitSeg n)]
  have hnorm : 1 < ‖(n + 2 : ℂ)‖ := by
    change 1 < ‖(n : ℂ) + (2 : ℕ)‖
    rw [norm_natCast_add_eqW n 2]; norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]
  dsimp only [joukowskyPoleW]; rw [Complex.invJoukowsky_joukowsky hnorm]
  change ‖(n : ℂ) + (2 : ℕ)‖ / 2 = ((n : ℝ) + 2) / 2; rw [norm_natCast_add_eqW n 2]; norm_num

private lemma joukowskyPoleW_injective : Function.Injective joukowskyPoleW := fun i j hij ↦ by
  have hpot := congrArg (Complex.exteriorGreenPotential (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)) hij
  rw [joukowskyPoleW_potential, joukowskyPoleW_potential] at hpot
  exact Nat.cast_injective (R := ℝ) (by linarith)

private lemma joukowskyPoleW_norm_tendsto : Tendsto (fun n ↦ ‖joukowskyPoleW n‖) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨⌈max (2 * B) 0⌉₊, fun n hn ↦ ?_⟩
  have hre_le := Complex.re_le_norm (joukowskyPoleW n); rw [joukowskyPoleW_re] at hre_le
  linarith [le_max_left (2 * B) 0, Nat.le_ceil (max (2 * B) 0),
    Nat.cast_le (α := ℝ).mpr hn, inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]

private lemma sSup_exteriorGreenPotential_unitSegW :
    sSup (Complex.exteriorGreenPotential (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) ''
      (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)) = 1 / 2 := by
  have himg : Complex.exteriorGreenPotential (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) ''
      (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) = {1 / 2} := by
    ext y; simp only [mem_image, mem_singleton_iff]; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Complex.exteriorGreenPotential_of_mem hz, Complex.logCapacity_ofReal_Icc_neg_one_one]
    · rintro rfl; have h0 : (0 : ℂ) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 :=
        ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
      exact ⟨0, h0, by rw [Complex.exteriorGreenPotential_of_mem h0,
        Complex.logCapacity_ofReal_Icc_neg_one_one]⟩
  rw [himg, csSup_singleton]

private lemma hausdorffMeasure_sphere_two_ne_topW :
    MeasureTheory.Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 2) ≠ ⊤ := by
  rw [← Measure.euclideanHausdorffMeasure_one, Complex.euclideanHausdorffMeasure_sphere]
  exact ENNReal.ofReal_ne_top

/-- **Intended-domain witness on `[-1, 1]` with Jordan-curve $L^2(\Gamma)$ norm**: on `ℓ²(ℕ, ℂ)`
with the Chebyshev segment `K = Complex.ofReal '' Set.Icc (-1) 1`, exterior Jordan curve
`Γ = Metric.sphere 0 2`, `curveL2InnerCore`, Joukowsky-image poles, and geometric
orthogonal residues, all admissibility, nodal-potential, uniform root-bound, pole-avoidance,
orthogonality, summability, linear-independence, and strict potential-separation hypotheses hold
simultaneously for every `N ≥ 1`. -/
theorem exists_intended_domain_segment_jordanL2_witness :
    ∃ (pole : ℕ → ℂ) (v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2)
      (hΓ : TauCeti.IsJordanCurve (Metric.sphere (0 : ℂ) 2))
      (hlen : MeasureTheory.Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 2) ≠ ⊤),
      let K : Set ℂ := Complex.ofReal '' Set.Icc (-1 : ℝ) 1
      let Ξ : ℕ → Finset ℂ := Complex.fejerFinset K
      let Φ : ℂ → ℝ := Complex.exteriorGreenPotential K
      Complex.IsAdmissibleCompactDomain K ∧ IsNodalPotential K Ξ Φ ∧
      (∃ R c₀ C₀,
        HasUniformRootBoundsAt (curveL2InnerCore hΓ hlen) 0 R c₀ C₀) ∧
      Function.Injective pole ∧ Tendsto (fun n ↦ ‖pole n‖) atTop atTop ∧
      Monotone (fun n ↦ Φ (pole n)) ∧ (0 : ℂ) ∉ Set.range pole ∧
      (∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole) ∧
      (Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) ∧
      (Summable fun i ↦ ‖v i‖ ^ 2) ∧ (Summable fun i ↦ ‖v i‖) ∧ (∀ j, v j ≠ 0) ∧
      ∀ N ≥ 1, LinearIndependent ℂ (fun j : Fin N ↦ v j.1) ∧
        sSup (Φ '' K) < Φ (pole N) ∧ (∀ j : Fin N, Φ (pole j.1) < Φ (pole N)) ∧
        Φ (pole N) < Φ (pole (N + 1)) := by
  have hK_adm := Complex.isAdmissibleCompactDomain_ofReal_Icc (by norm_num : (-1 : ℝ) < 1)
  have hΓ := TauCeti.isJordanCurve_sphere (0 : ℂ) (by norm_num : (0 : ℝ) < 2)
  have hlen := hausdorffMeasure_sphere_two_ne_topW
  have h0_in : (0 : ℂ) ∈ TauCeti.jordanInside (Metric.sphere (0 : ℂ) 2) := by
    rw [TauCeti.jordanInside_sphere (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 2)]
    exact mem_ball_self (by norm_num)
  refine ⟨joukowskyPoleW, geomResidueW, hΓ, hlen, hK_adm, isNodalPotential_fejerFinset hK_adm,
    exists_hasUniformRootBoundsAt_curveL2InnerCore hΓ hlen h0_in,
    joukowskyPoleW_injective, joukowskyPoleW_norm_tendsto,
    fun a b hab ↦ by dsimp only; rw [joukowskyPoleW_potential a, joukowskyPoleW_potential b]
                     linarith [Nat.cast_le (α := ℝ).mpr hab],
    fun ⟨n, hn⟩ ↦ by have hre := congrArg Complex.re hn; rw [Complex.zero_re] at hre
                     linarith [one_lt_joukowskyPoleW_re n],
    fun S _ μ' hμ' ⟨n, hn⟩ ↦
      joukowskyPoleW_notMem_unitSeg n (hn.symm ▸ Complex.fejerFinset_subset hK_adm S hμ'),
    pairwise_orthogonal_geomResidueW, summable_norm_geomResidueW_sq, summable_norm_geomResidueW,
    geomResidueW_ne_zero, fun N _ ↦
    ⟨linearIndependent_of_pairwise_orthogonal_ne_zeroW
        (fun i j hij ↦ pairwise_orthogonal_geomResidueW (Fin.val_ne_of_ne hij))
        (fun j ↦ geomResidueW_ne_zero j.1),
      by rw [sSup_exteriorGreenPotential_unitSegW, joukowskyPoleW_potential]
         linarith [Nat.cast_nonneg (α := ℝ) N],
      fun j ↦ by rw [joukowskyPoleW_potential, joukowskyPoleW_potential]
                 linarith [Nat.cast_lt (α := ℝ).mpr j.isLt],
      by rw [joukowskyPoleW_potential, joukowskyPoleW_potential]; push_cast; linarith⟩⟩

end IntendedDomainWitnesses

end Papers.arxiv_1905_12954
