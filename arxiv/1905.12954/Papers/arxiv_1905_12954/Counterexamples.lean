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
# Fixed-Degree Counterexamples and Sharpness Examples for Minimal Rational Interpolation

Provides compiling counterexamples on `lp (fun _ : ℕ ↦ ℂ) 2` for the fixed-degree statement
discrepancies in Davide Pradovera, *Interpolatory rational model order reduction of parametric
problems lacking uniform inf-sup stability* (`RMOR.tex`,
`arXiv:1905.12954v2`), together with routine hypothesis-sharpness examples for the formalization's
explicit nonvanishing-residue binder `v j ≠ 0`. Variable-degree counterexamples and intended-domain
witnesses live in `Papers/arxiv_1905_12954/VariableDegreeCounterexamples.lean`,
`Papers/arxiv_1905_12954/CenterAtPoleCounterexample.lean`, and
`Papers/arxiv_1905_12954/Witnesses.lean`:

1. **Routine nonvanishing-residue sharpness examples**: `counterexample_zero_residue_fixed_degree`
   (fixed `N = 1` pole/denominator non-decay when `v 0 = 0`) and
   `counterexample_zero_residue_error_fixed_degree` (fixed `N = 1` rational error non-convergence
   on `Metric.closedBall 0 (1 / 8) ⊆ Metric.closedBall 0 (1 / 2)` when `v 0 = 0`). These illustrate
   sharpness of the routine explicit simple-pole binder `v j ≠ 0`, not a source erratum.
2. **Linearly dependent non-orthogonal residues (Discrepancy 1)**:
   `counterexample_nonorthogonal_linearly_dependent_residues` (`N = 2`, `v 0 = -v 1 ≠ 0`).
3. **Missing potential separation (Discrepancy 2)**: `counterexample_no_potential_gap_poles`
   and `counterexample_no_potential_gap_error_and_poles` (`N = 1`, equal-potential active
   poles refuting both root localization and uniform rational error convergence).

## Main declarations

* `counterexample_zero_residue_fixed_degree`
* `counterexample_zero_residue_error_fixed_degree`
* `counterexample_nonorthogonal_linearly_dependent_residues`
* `counterexample_no_potential_gap_poles`
* `counterexample_no_potential_gap_error_and_poles`

## Source correspondence

* `RMOR.tex`:
  - Routine sharpness of the explicit simple-pole hypothesis `v j ≠ 0`
    (`\label{eq:map_decomposition}`): `counterexample_zero_residue_fixed_degree`,
    `counterexample_zero_residue_error_fixed_degree`.
  - Discrepancy 1 (Theorems 13–14, `\label{th:poles_N_no}`, `\label{th:error_N_no}`):
    `counterexample_nonorthogonal_linearly_dependent_residues`.
  - Discrepancy 2 (Theorems 8, 10, 13, 14, `\label{th:poles_N}`, `\label{th:error_N}`,
    `\label{th:poles_N_no}`, `\label{th:error_N_no}`): `counterexample_no_potential_gap_poles`,
    `counterexample_no_potential_gap_error_and_poles`.

## Formalization notes

Provides compiling counterexamples for Discrepancies 1–2 documented in
`README.md` (`## Formalization Notes`) for fixed denominator degree `N`: omitted linear independence
of `{v_0, ..., v_{N-1}}` in Theorems 13–14, and omitted strict potential separation
`Φ_K(λ_{N-1}) < Φ_K(λ_N)` in Theorems 8, 10, 13, and 14.
-/

public section

namespace Papers.arxiv_1905_12954

open Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal InnerProductSpace lp Polynomial Real

private noncomputable abbrev halfDisk : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 2)

section Helpers

private abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def lpBasis (n : ℕ) : L2Seq :=
  lp.single 2 n (1 : ℂ)

private lemma norm_lpBasis (n : ℕ) : ‖lpBasis n‖ = 1 := by
  dsimp only [lpBasis]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

private lemma lpBasis_ne_zero (n : ℕ) : lpBasis n ≠ 0 := fun h0 ↦ by
  have h1 := norm_lpBasis n; rw [h0, norm_zero] at h1; norm_num at h1

private lemma inner_lpBasis_ne {i j : ℕ} (hij : i ≠ j) : ⟪lpBasis i, lpBasis j⟫_ℂ = 0 := by
  dsimp only [lpBasis]
  have h0 : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) i = 0 := by
    simp [lp.single_apply, Ne.symm hij]
  rw [lp.inner_single_left, h0, inner_zero_right]

private lemma linearIndependent_of_pairwise_orthogonal_ne_zero {ι V : Type*} [Finite ι]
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

private lemma ofReal_le_minRootDist_of_forall_roots {Q : ℂ[X]} {z : ℂ} {r : ℝ}
    (h : ∀ ξ ∈ Q.roots, r ≤ ‖ξ - z‖) : ENNReal.ofReal r ≤ minRootDist Q z := by
  rw [minRootDist_def]; exact le_iInf₂ fun ξ hξ ↦ ENNReal.ofReal_le_ofReal (h ξ hξ)

private lemma mem_degreeLE_one_iff_natDegree {Q : ℂ[X]} (hQ : Q ∈ Polynomial.degreeLE ℂ 1) :
    Q.natDegree < 2 := by
  rcases eq_or_ne Q 0 with rfl | hne <;> [simp;
    exact Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hQ))]

private lemma eval_eq_coeff_zero_add_coeff_one_mul {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ 1) (z : ℂ) : Q.eval z = Q.coeff 0 + Q.coeff 1 * z := by
  rw [Polynomial.eval_eq_sum_range' (mem_degreeLE_one_iff_natDegree hQ),
    Finset.sum_range_succ, Finset.sum_range_one]; simp

private lemma sq_degreeLENorm_monomialInnerCore_zero_one {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ 1) :
    degreeLENorm (monomialInnerCore 0 1) Q ^ 2 =
      ‖Q.coeff 0‖ ^ 2 + ‖Q.coeff 1‖ ^ 2 := by
  have hnorm : degreeLENorm (monomialInnerCore 0 1) Q = Q.l2Norm :=
    degreeLENorm_monomialInnerCore_zero_of_mem hQ
  rw [hnorm]
  have hsub : Q.support ⊆ Finset.range 2 := fun k hk ↦ Finset.mem_range.mpr
    ((Polynomial.le_natDegree_of_mem_supp k hk).trans_lt (mem_degreeLE_one_iff_natDegree hQ))
  rw [Polynomial.sq_l2Norm_eq_sum_of_support_subset Q hsub,
    Finset.sum_range_succ, Finset.sum_range_one]

private lemma norm_coord_le_norm_tsum_lpBasis {c : ℕ → ℂ}
    (hc : Summable fun i : ℕ ↦ c i • lpBasis i) (j : ℕ) :
    ‖c j‖ ≤ ‖∑' i : ℕ, c i • lpBasis i‖ := by
  have hmap := (innerSL ℂ (lpBasis j)).map_tsum hc
  change ⟪lpBasis j, ∑' i : ℕ, c i • lpBasis i⟫_ℂ = ∑' i : ℕ, ⟪lpBasis j, c i • lpBasis i⟫_ℂ
    at hmap
  have hsingle : (∑' i : ℕ, ⟪lpBasis j, c i • lpBasis i⟫_ℂ) = c j := by
    rw [tsum_eq_single j]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_lpBasis]; simp
    · intro i hij; rw [inner_smul_right, inner_lpBasis_ne hij.symm, mul_zero]
  rw [hsingle] at hmap
  calc ‖c j‖ = ‖⟪lpBasis j, ∑' i : ℕ, c i • lpBasis i⟫_ℂ‖ := by rw [hmap]
    _ ≤ ‖lpBasis j‖ * ‖∑' i : ℕ, c i • lpBasis i‖ := norm_inner_le_norm _ _
    _ = ‖∑' i : ℕ, c i • lpBasis i‖ := by rw [norm_lpBasis, one_mul]

private lemma X_sub_C_mem_degreeLE {N : ℕ} (hN : 1 ≤ N) (a : ℂ) :
    (Polynomial.X - Polynomial.C a : ℂ[X]) ∈ Polynomial.degreeLE ℂ N :=
  Polynomial.mem_degreeLE.mpr ((Polynomial.degree_X_sub_C_le a).trans (WithBot.coe_le_coe.mpr hN))

private lemma one_mem_degreeLE (N : ℕ) : (1 : ℂ[X]) ∈ Polynomial.degreeLE ℂ N :=
  Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le N)))

private lemma degreeLENorm_monomialInnerCore_zero_one_const (N : ℕ) :
    degreeLENorm (monomialInnerCore 0 N) 1 = 1 := by
  rw [degreeLENorm_monomialInnerCore_zero_of_mem (one_mem_degreeLE N)]
  have hsub : (1 : ℂ[X]).support ⊆ Finset.range 1 := fun k hk ↦ by
    rw [Finset.mem_range]; have hle := Polynomial.le_natDegree_of_mem_supp k hk; simp at hle; omega
  refine (sq_eq_sq₀ (Polynomial.l2Norm_nonneg 1) zero_le_one).mp ?_
  rw [Polynomial.sq_l2Norm_eq_sum_of_support_subset (1 : ℂ[X]) hsub]; simp

private lemma degreeLENorm_monomialInnerCore_zero_X_sub_two {N : ℕ} (hN : 1 ≤ N) :
    degreeLENorm (monomialInnerCore 0 N) (Polynomial.X - Polynomial.C 2) =
      Real.sqrt 5 := by
  rw [degreeLENorm_monomialInnerCore_zero_of_mem (X_sub_C_mem_degreeLE hN 2)]
  have hsub : (Polynomial.X - Polynomial.C (2 : ℂ)).support ⊆ Finset.range 2 := fun k hk ↦ by
    rw [Finset.mem_range]; have hle := Polynomial.le_natDegree_of_mem_supp k hk
    rw [Polynomial.natDegree_X_sub_C] at hle; omega
  refine (sq_eq_sq₀ (Polynomial.l2Norm_nonneg _) (Real.sqrt_nonneg 5)).mp ?_
  rw [Polynomial.sq_l2Norm_eq_sum_of_support_subset (Polynomial.X - Polynomial.C (2 : ℂ)) hsub,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Finset.sum_range_succ, Finset.sum_range_one]
  simp [Polynomial.coeff_X]; norm_num

private lemma norm_fejerFinset_closedBall_zero_one {S : ℕ} {μ' : ℂ}
    (hμ' : μ' ∈ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S) : ‖μ'‖ = 1 := by
  have hK := Complex.isAdmissibleCompactDomain_closedBall (0 : ℂ) one_pos
  have hfr := Complex.fejerFinset_subset_frontier hK S hμ'
  rw [frontier_closedBall (0 : ℂ) one_ne_zero] at hfr
  exact mem_sphere_zero_iff_norm.mp hfr

private lemma sSup_exteriorGreenPotential_eq_logCapacity {K : Set ℂ}
    (hK : Complex.IsAdmissibleCompactDomain K) :
    sSup (Complex.exteriorGreenPotential K '' K) = Complex.logCapacity K := by
  have himg : Complex.exteriorGreenPotential K '' K = {Complex.logCapacity K} := by
    ext y; simp only [mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact Complex.exteriorGreenPotential_of_mem hz,
      fun hy ↦ let ⟨z₀, hz₀⟩ := hK.nonempty
        ⟨z₀, hz₀, (Complex.exteriorGreenPotential_of_mem hz₀).trans hy.symm⟩⟩
  rw [himg, csSup_singleton]

private lemma sSup_exteriorGreenPotential_closedBall_zero_one :
    sSup (Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) ''
      Metric.closedBall (0 : ℂ) 1) = 1 := by
  rw [sSup_exteriorGreenPotential_eq_logCapacity
    (Complex.isAdmissibleCompactDomain_closedBall 0 one_pos),
    Complex.logCapacity_closedBall 0 zero_le_one]

private lemma exteriorGreenPotential_closedBall_zero_one (z : ℂ) :
    Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) z = max 1 ‖z‖ := by
  simpa using Complex.exteriorGreenPotential_closedBall (0 : ℂ) one_pos z

private lemma norm_natCast_add_eq (m k : ℕ) : ‖((m : ℂ) + (k : ℂ))‖ = (m : ℝ) + (k : ℝ) := by
  rw [show (m : ℂ) + (k : ℂ) = (((m : ℝ) + (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma natCast_add_injective {c k m : ℕ} (h : (k : ℂ) + (c : ℂ) = (m : ℂ) + (c : ℂ)) :
    k = m := Nat.cast_injective (add_right_cancel h)

private lemma twoInitPole_monotone {p : ℕ → ℝ} {a c : ℝ} (ha : a ≤ c)
    (hp0 : p 0 = a) (hp1 : p 1 = a) (hp2 : ∀ m : ℕ, p (m + 2) = (m : ℝ) + c) : Monotone p := by
  intro i j hij; rcases lt_or_ge i 2 with hi | hi <;> rcases lt_or_ge j 2 with hj | hj
  · rw [show p i = a by interval_cases i <;> assumption,
      show p j = a by interval_cases j <;> assumption]
  · rcases Nat.exists_eq_add_of_le hj with ⟨r, rfl⟩
    rw [show p i = a by interval_cases i <;> assumption, add_comm 2 r, hp2 r]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  · omega
  · rcases Nat.exists_eq_add_of_le hi with ⟨k, rfl⟩; rcases Nat.exists_eq_add_of_le hj with ⟨r, rfl⟩
    rw [add_comm 2 k, add_comm 2 r, hp2 k, hp2 r]
    linarith [Nat.cast_le (α := ℝ).mpr (by omega : k ≤ r)]

private lemma twoInitPole_injective {f : ℕ → ℂ} {c : ℕ} (h01 : f 0 ≠ f 1)
    (h0_lt : (f 0).re < (c : ℝ)) (h1_lt : (f 1).re < (c : ℝ))
    (hf2 : ∀ m : ℕ, f (m + 2) = (m : ℂ) + (c : ℂ)) : Function.Injective f := by
  intro i j hij; rcases lt_or_ge i 2 with hi | hi <;> rcases lt_or_ge j 2 with hj | hj
  · interval_cases i <;> interval_cases j <;>
      [rfl; exact False.elim (h01 hij); exact False.elim (h01 hij.symm); rfl]
  · rcases Nat.exists_eq_add_of_le hj with ⟨r, rfl⟩; rw [add_comm 2 r, hf2 r] at hij
    have hre := congrArg Complex.re hij; simp only [Complex.add_re, Complex.natCast_re] at hre
    interval_cases i <;> linarith [Nat.cast_nonneg (α := ℝ) r]
  · rcases Nat.exists_eq_add_of_le hi with ⟨k, rfl⟩; rw [add_comm 2 k, hf2 k] at hij
    have hre := congrArg Complex.re hij; simp only [Complex.add_re, Complex.natCast_re] at hre
    interval_cases j <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  · rcases Nat.exists_eq_add_of_le hi with ⟨k, rfl⟩; rcases Nat.exists_eq_add_of_le hj with ⟨r, rfl⟩
    rw [add_comm 2 k, add_comm 2 r, hf2 k, hf2 r] at hij; rw [natCast_add_injective hij]

private lemma twoInitPole_norm_tendsto {f : ℕ → ℂ} {c : ℕ}
    (hf2 : ∀ m : ℕ, f (m + 2) = (m : ℂ) + (c : ℂ)) : Tendsto (fun n ↦ ‖f n‖) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨⌈max B 0⌉₊ + 2, fun n hn ↦ ?_⟩
  rcases Nat.exists_eq_add_of_le (by omega : 2 ≤ n) with ⟨m, rfl⟩
  rw [add_comm 2 m, hf2 m, norm_natCast_add_eq m c]
  linarith [le_max_left B 0, Nat.le_ceil (max B 0),
    Nat.cast_le (α := ℝ).mpr (by omega : ⌈max B 0⌉₊ ≤ m), Nat.cast_nonneg (α := ℝ) c]

private def stdDiskPole : ℕ → ℂ | 0 => 0 | n + 1 => (n + 2 : ℂ)

private lemma stdDiskPole_injective : Function.Injective stdDiskPole :=
  twoInitPole_injective (c := 3) (by simp [stdDiskPole]) (by simp [stdDiskPole])
    (by simp [stdDiskPole]; norm_num) fun m ↦ by
      simp only [stdDiskPole, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma stdDiskPole_norm_tendsto : Tendsto (fun n ↦ ‖stdDiskPole n‖) atTop atTop :=
  twoInitPole_norm_tendsto (c := 3) fun m ↦ by
    simp only [stdDiskPole, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma stdDiskPole_potential (n : ℕ) :
    Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) (stdDiskPole n) = (n + 1 : ℝ) := by
  rw [exteriorGreenPotential_closedBall_zero_one]
  cases n with
  | zero => simp [stdDiskPole]
  | succ m =>
    change max 1 ‖(m : ℂ) + (2 : ℕ)‖ = ((m + 1 : ℕ) : ℝ) + 1
    rw [norm_natCast_add_eq m 2, max_eq_right (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m])]
    push_cast; ring

private lemma stdDiskPole_potential_monotone :
    Monotone (fun n ↦ Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1)
      (stdDiskPole n)) := fun a b hab ↦ by
  dsimp only; rw [stdDiskPole_potential a, stdDiskPole_potential b]
  linarith [Nat.cast_le (α := ℝ).mpr hab]

private lemma fejerFinset_closedBall_notMem_range_stdDiskPole {S : ℕ} {μ' : ℂ}
    (hμ' : μ' ∈ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S) :
    μ' ∉ Set.range stdDiskPole := by
  rintro ⟨i, rfl⟩
  have hn := norm_fejerFinset_closedBall_zero_one hμ'
  cases i with
  | zero => simp [stdDiskPole] at hn
  | succ m =>
    change ‖(m : ℂ) + (2 : ℕ)‖ = 1 at hn
    rw [norm_natCast_add_eq m 2] at hn
    norm_num at hn; linarith [Nat.cast_nonneg (α := ℝ) m]

private noncomputable def geomResidue (n : ℕ) : L2Seq :=
  (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) • lpBasis n

private lemma norm_geomResidue (n : ℕ) : ‖geomResidue n‖ = (1 / 2 : ℝ) ^ n := by
  dsimp only [geomResidue]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg zero_le_two _),
    norm_lpBasis, mul_one, zpow_neg, zpow_natCast, one_div, inv_pow]

private lemma geomResidue_ne_zero (n : ℕ) : geomResidue n ≠ 0 := fun h0 ↦ by
  have h1 := norm_geomResidue n; rw [h0, norm_zero] at h1
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]

private lemma pairwise_orthogonal_geomResidue :
    Pairwise fun i j ↦ ⟪geomResidue i, geomResidue j⟫_ℂ = 0 := fun _ _ hij ↦ by
  dsimp only [geomResidue]
  rw [inner_smul_left, inner_smul_right, inner_lpBasis_ne hij, mul_zero, mul_zero]

private lemma summable_norm_geomResidue : Summable fun n ↦ ‖geomResidue n‖ := by
  simp_rw [norm_geomResidue]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma summable_norm_geomResidue_sq : Summable fun n ↦ ‖geomResidue n‖ ^ 2 := by
  have heq : (fun n : ℕ ↦ ‖geomResidue n‖ ^ 2) = fun n ↦ (1 / 4 : ℝ) ^ n := by
    ext n; rw [norm_geomResidue, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [heq]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma norm_natCast_pow_sub_one {m S : ℕ} (hm : 2 ≤ m) :
    ‖((m : ℂ) ^ S - 1)‖ = (m : ℝ) ^ S - 1 := by
  have hge : (1 : ℝ) ≤ (m : ℝ) ^ S := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
  rw [show ((m : ℂ) ^ S - 1) = ((((m : ℝ) ^ S - 1 : ℝ)) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hge)]

private lemma isNodalPotential_unitDisk :
    IsNodalPotential (Metric.closedBall (0 : ℂ) 1)
      (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1))
      (Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1)) :=
  isNodalPotential_fejerFinset (Complex.isAdmissibleCompactDomain_closedBall 0 one_pos)

private lemma X_mem_degreeLE_one : (Polynomial.X : ℂ[X]) ∈ Polynomial.degreeLE ℂ 1 :=
  Polynomial.mem_degreeLE.mpr Polynomial.degree_X_le

private lemma degreeLENorm_monomialInnerCore_zero_one_X :
    degreeLENorm (monomialInnerCore 0 1) Polynomial.X = 1 := by
  refine (sq_eq_sq₀ (degreeLENorm_nonneg _ _) zero_le_one).mp ?_
  rw [sq_degreeLENorm_monomialInnerCore_zero_one X_mem_degreeLE_one]; simp

private lemma isAdmissibleCompactDomain_halfDisk : Complex.IsAdmissibleCompactDomain halfDisk :=
  Complex.isAdmissibleCompactDomain_closedBall 0 (by norm_num)

private lemma fejerNode_halfDisk (S : ℕ) (k : Fin S) :
    Complex.fejerNode halfDisk S k =
      Complex.fejerNode (Metric.closedBall (0 : ℂ) 1) S k / 2 := by
  have hD : TauCeti.IsJordanDomain (Metric.ball (0 : ℂ) (1 / 2)) :=
    TauCeti.isJordanDomain_ball 0 (by norm_num)
  have hcl : closure (Metric.ball (0 : ℂ) (1 / 2)) = halfDisk := closure_ball 0 (by norm_num)
  have hnorm_φ : Complex.IsNormalizedExteriorConformal (Metric.ball (0 : ℂ) (1 / 2))
      (fun z ↦ 2 * z) := by
    refine ⟨(differentiable_id.const_mul 2).differentiableOn,
      (continuous_id.const_mul 2).continuousOn, ?_, ?_, 2, two_pos, ?_⟩
    · rw [hcl]; refine ⟨fun z hz ↦ ?_, fun _ _ _ _ h ↦ mul_left_cancel₀ two_ne_zero h, ?_⟩
      · have hgt : (1 / 2 : ℝ) < ‖z‖ := by simpa [mem_closedBall_zero_iff] using hz
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, Complex.norm_ofNat]; linarith
      · intro w hw; refine ⟨w / 2, ?_, by ring⟩
        have hw1 : 1 < ‖w‖ := by simpa [mem_closedBall_zero_iff] using hw
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_div, Complex.norm_ofNat]; linarith
    · rw [frontier_ball 0 (by norm_num)]
      refine ⟨fun z hz ↦ ?_, fun _ _ _ _ h ↦ mul_left_cancel₀ two_ne_zero h, fun w hw ↦ ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_ofNat,
          mem_sphere_zero_iff_norm.mp hz]; norm_num
      · refine ⟨w / 2, ?_, by ring⟩
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_ofNat,
          mem_sphere_zero_iff_norm.mp hw]
    · refine (tendsto_const_nhds (x := (2 : ℂ))).congr' ?_
      filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop (0 : ℂ)]
        with z hz
      exact (mul_div_cancel_right₀ 2 hz).symm
  rw [← hcl, Complex.fejerNode_closure_of_isJordanDomain hD, Complex.jordanFejerNode_def]
  set ζ := Complex.fejerNode (Metric.closedBall (0 : ℂ) 1) S k
  rw [← Complex.fejerNode_closedBall_zero_one S k]
  have hζ_norm : ‖ζ‖ = 1 := norm_fejerFinset_closedBall_zero_one
    (Complex.fejerFinset_def _ _ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hw_compl : ζ / 2 ∈ (Metric.ball (0 : ℂ) (1 / 2))ᶜ := by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_div, hζ_norm, Complex.norm_ofNat]
  have hid := Complex.eqOn_exteriorConformalMap hD hnorm_φ hw_compl
  have hinv := Complex.exteriorConformalInv_leftInvOn hD hw_compl
  rw [← hid, show (2 : ℂ) * (ζ / 2) = ζ by ring] at hinv
  exact hinv

private lemma nodal_fejerFinset_halfDisk {S : ℕ} (hS : 1 ≤ S) :
    Lagrange.nodal (Complex.fejerFinset halfDisk S) id =
      Polynomial.X ^ S - Polynomial.C ((1 / 2 : ℂ) ^ S) := by
  have hcard : (Complex.fejerFinset halfDisk S).card = S :=
    Complex.card_fejerFinset isAdmissibleCompactDomain_halfDisk S
  have hmon : (Polynomial.X ^ S - Polynomial.C ((1 / 2 : ℂ) ^ S)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by omega)
  refine Polynomial.eq_of_degree_le_of_eval_index_eq (Complex.fejerFinset halfDisk S)
    (Set.injOn_id _) ?_ ?_ ?_ fun w hw ↦ ?_
  · rw [Lagrange.degree_nodal, hcard]
  · rw [Lagrange.degree_nodal, hcard, Polynomial.degree_X_pow_sub_C (by omega)]
  · rw [Lagrange.nodal_monic.leadingCoeff, hmon.leadingCoeff]
  · rw [Complex.fejerFinset_def] at hw
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hw
    have hmem_half : Complex.fejerNode halfDisk S k ∈ Complex.fejerFinset halfDisk S :=
      Complex.fejerFinset_def _ _ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rw [Lagrange.eval_nodal_at_node hmem_half, fejerNode_halfDisk]
    set ζ := Complex.fejerNode (Metric.closedBall (0 : ℂ) 1) S k
    have hζ_mem : ζ ∈ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S :=
      Complex.fejerFinset_def _ _ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hζ_pow : ζ ^ S - 1 = 0 := by
      have h0 := Lagrange.eval_nodal_at_node (v := id) hζ_mem
      rwa [Complex.nodal_fejerFinset_closedBall_zero_one hS, eval_sub, eval_pow, eval_X,
        eval_one] at h0
    simp only [id_eq, eval_sub, eval_pow, eval_X, eval_C]
    rw [div_pow, sub_eq_zero.mp hζ_pow]; simp [one_div]

private lemma norm_fejerFinset_halfDisk {S : ℕ} {μ' : ℂ}
    (hμ' : μ' ∈ Complex.fejerFinset halfDisk S) : ‖μ'‖ = 1 / 2 := by
  have hfr := Complex.fejerFinset_subset_frontier isAdmissibleCompactDomain_halfDisk S hμ'
  rw [frontier_closedBall (0 : ℂ) (by norm_num)] at hfr
  exact mem_sphere_zero_iff_norm.mp hfr

private def halfSymmPole : ℕ → ℂ | 0 => 1 | 1 => -1 | n + 2 => (n + 2 : ℂ)

private noncomputable def halfSymmRes : ℕ → L2Seq | 0 => lpBasis 0 | 1 => lpBasis 1 | _ + 2 => 0

private lemma halfSymmPole_injective : Function.Injective halfSymmPole :=
  twoInitPole_injective (c := 2) (by simp [halfSymmPole]; norm_num)
    (by simp [halfSymmPole]) (by simp [halfSymmPole]; norm_num)
    fun m ↦ by simp [halfSymmPole]

private lemma halfSymmPole_norm_tendsto : Tendsto (fun n ↦ ‖halfSymmPole n‖) atTop atTop :=
  twoInitPole_norm_tendsto (c := 2) fun m ↦ by simp [halfSymmPole]

private lemma one_le_norm_halfSymmPole (n : ℕ) : 1 ≤ ‖halfSymmPole n‖ := by
  rcases n with _ | _ | m
  · simp [halfSymmPole]
  · simp [halfSymmPole]
  · change 1 ≤ ‖(m : ℂ) + (2 : ℕ)‖; rw [norm_natCast_add_eq m 2]
    norm_num; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma halfSymmPole_potential (n : ℕ) :
    Complex.exteriorGreenPotential halfDisk (halfSymmPole n) =
      match n with | 0 => 1 | 1 => 1 | m + 2 => (m + 2 : ℝ) := by
  rw [Complex.exteriorGreenPotential_closedBall 0 (by norm_num : (0 : ℝ) < 1 / 2), sub_zero]
  rcases n with _ | _ | m
  · simp [halfSymmPole]; norm_num
  · simp [halfSymmPole]; norm_num
  · change max (1 / 2) ‖(m : ℂ) + (2 : ℕ)‖ = (m : ℝ) + 2
    rw [norm_natCast_add_eq m 2]
    exact max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma fejerFinset_halfDisk_notMem_range_halfSymmPole {S : ℕ} {μ' : ℂ}
    (hμ' : μ' ∈ Complex.fejerFinset halfDisk S) : μ' ∉ Set.range halfSymmPole := by
  rintro ⟨i, rfl⟩; linarith [norm_fejerFinset_halfDisk hμ', one_le_norm_halfSymmPole i]

private lemma halfSymmRes_tail {i : ℕ} (hi : i ∉ ({0, 1} : Finset ℕ)) : halfSymmRes i = 0 := by
  rcases i with _ | _ | _ <;>
    [exact False.elim (hi (by simp)); exact False.elim (hi (by simp)); rfl]

private lemma pairwise_orthogonal_halfSymmRes :
    Pairwise fun i j ↦ ⟪halfSymmRes i, halfSymmRes j⟫_ℂ = 0 := fun i j hij ↦ by
  rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;>
    first | exact False.elim (hij rfl) | exact inner_lpBasis_ne (by norm_num) | simp [halfSymmRes]

private lemma summable_norm_halfSymmRes : Summable fun i ↦ ‖halfSymmRes i‖ :=
  summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun _ hi ↦ by
    rw [halfSymmRes_tail hi, norm_zero]

private lemma summable_norm_halfSymmRes_sq : Summable fun i ↦ ‖halfSymmRes i‖ ^ 2 :=
  summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun _ hi ↦ by
    rw [halfSymmRes_tail hi, norm_zero, zero_pow two_ne_zero]

private lemma isMinimalDenom_even_halfSymm {m : ℕ} (hm : 1 ≤ m) {P : ℂ[X]}
    (hP : P ∈ Polynomial.degreeLE ℂ 1)
    (hP_norm : degreeLENorm (monomialInnerCore 0 1) P = 1) :
    IsMinimalDenom (Complex.fejerFinset halfDisk (2 * m))
      (meromorphicPoleMap halfSymmPole halfSymmRes) (monomialInnerCore 0 1) P := by
  refine ⟨hP, hP_norm, fun Q hQ hQ_norm ↦ ?_⟩
  set ΞS := Complex.fejerFinset halfDisk (2 * m)
  have hcard : 1 < ΞS.card := by
    rw [Complex.card_fejerFinset isAdmissibleCompactDomain_halfDisk (2 * m)]; omega
  have hpole_cof : Tendsto (fun i ↦ ‖halfSymmPole i‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ halfSymmPole_norm_tendsto
  have hΞ_avoid : ∀ μ' ∈ ΞS, μ' ∉ Set.range halfSymmPole :=
    fun _ hμ' ↦ fejerFinset_halfDisk_notMem_range_halfSymmPole hμ'
  have hnod_symm : (Lagrange.nodal ΞS id).eval (halfSymmPole 1) =
      (Lagrange.nodal ΞS id).eval (halfSymmPole 0) := by
    rw [nodal_fejerFinset_halfDisk (by omega)]
    simp only [halfSymmPole, eval_sub, eval_pow, eval_X, eval_C]; rw [pow_mul, pow_mul]; norm_num
  have htf_eq : ∀ R : ℂ[X], R ∈ Polynomial.degreeLE ℂ 1 →
      degreeLENorm (monomialInnerCore 0 1) R = 1 →
      targetFunctional ΞS (meromorphicPoleMap halfSymmPole halfSymmRes) R ^ 2 =
        2 * (‖(Lagrange.nodal ΞS id).eval (halfSymmPole 0)‖ ^ 2)⁻¹ := fun R hR hRn ↦ by
    rw [targetFunctional_eq_norm_moduleDividedDiff,
      norm_moduleDividedDiff_meromorphicPoleMap_sq hpole_cof pairwise_orthogonal_halfSymmRes
        summable_norm_halfSymmRes_sq hΞ_avoid hR hcard,
      tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun i hi ↦ by
        rw [halfSymmRes_tail hi, norm_zero, zero_pow two_ne_zero, zero_div, zero_mul]),
      Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), hnod_symm,
      show ‖halfSymmRes 0‖ = 1 from norm_lpBasis 0, show ‖halfSymmRes 1‖ = 1 from norm_lpBasis 1]
    have hnorm_ab : ‖R.coeff 0‖ ^ 2 + ‖R.coeff 1‖ ^ 2 = 1 := by
      have hsq := sq_degreeLENorm_monomialInnerCore_zero_one hR
      rw [hRn, one_pow] at hsq; exact hsq.symm
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (R.coeff 0) (R.coeff 1)
    simp only [halfSymmPole, one_pow, one_div]
    rw [eval_eq_coeff_zero_add_coeff_one_mul hR 1, mul_one,
      eval_eq_coeff_zero_add_coeff_one_mul hR (-1),
      show R.coeff 0 + R.coeff 1 * (-1 : ℂ) = R.coeff 0 - R.coeff 1 by ring]
    linear_combination (‖(Lagrange.nodal ΞS id).eval 1‖ ^ 2)⁻¹ * (hpar + 2 * hnorm_ab)
  exact (sq_le_sq₀ (targetFunctional_nonneg _ _ _) (targetFunctional_nonneg _ _ _)).mp
    (by rw [htf_eq P hP hP_norm, htf_eq Q hQ hQ_norm])

private lemma error_X_even_halfSymm {m : ℕ} (hm : 2 ≤ m) :
    ∃ μ ∈ Metric.closedBall (0 : ℂ) (1 / 8), (1 / 2 : ℝ) ≤
      ‖meromorphicPoleMap halfSymmPole halfSymmRes μ -
        rationalInterpolant (Complex.fejerFinset halfDisk (2 * m))
          (meromorphicPoleMap halfSymmPole halfSymmRes) Polynomial.X μ‖ := by
  set r : ℝ := (1 / 2 : ℝ) ^ (2 * m)
  set μ : ℂ := (r : ℂ)
  have hr_pos : 0 < r := pow_pos (by norm_num) _
  have hr_le : r ≤ 1 / 16 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 4 ≤ 2 * m)).trans_eq (by norm_num)
  have hμ_ball : μ ∈ Metric.closedBall (0 : ℂ) (1 / 8) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; linarith
  refine ⟨μ, hμ_ball, ?_⟩
  have hμ_notMem : μ ∉ Set.range halfSymmPole := by
    rintro ⟨i, hi⟩; have hn := hi ▸ one_le_norm_halfSymmPole i
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hn; linarith
  have hμ_ne : μ ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  set ΞS := Complex.fejerFinset halfDisk (2 * m)
  have hcard : 1 < ΞS.card := by
    rw [Complex.card_fejerFinset isAdmissibleCompactDomain_halfDisk (2 * m)]; omega
  have hpole_cof : Tendsto (fun i ↦ ‖halfSymmPole i‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ halfSymmPole_norm_tendsto
  have hΞ_avoid : ∀ μ' ∈ ΞS, μ' ∉ Set.range halfSymmPole :=
    fun _ hμ' ↦ fejerFinset_halfDisk_notMem_range_halfSymmPole hμ'
  have hcleared := eval_smul_sub_rationalInterpolant ΞS
    (meromorphicPoleMap halfSymmPole halfSymmRes) (by simpa using hμ_ne : Polynomial.X.eval μ ≠ 0)
  rw [eval_smul_meromorphicPoleMap_sub_moduleInterpolate_of_orthogonal hpole_cof
    pairwise_orthogonal_halfSymmRes summable_norm_halfSymmRes_sq hΞ_avoid X_mem_degreeLE_one
    hcard hμ_notMem] at hcleared
  have hμ_cast : ((1 / 2 : ℂ) ^ (2 * m)) = μ := by dsimp [μ, r]; push_cast; rfl
  have hnod_μ : (Lagrange.nodal ΞS id).eval μ = μ * (μ ^ (2 * m - 1) - 1) := by
    rw [nodal_fejerFinset_halfDisk (by omega)]
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    rw [hμ_cast, show μ ^ (2 * m) = μ * μ ^ (2 * m - 1) by
      conv_lhs => rw [show 2 * m = 1 + (2 * m - 1) by omega, pow_add, pow_one]]
    ring
  have hnod_1 : (Lagrange.nodal ΞS id).eval (halfSymmPole 0) = 1 - μ := by
    rw [nodal_fejerFinset_halfDisk (by omega)]
    simp only [halfSymmPole, eval_sub, eval_pow, eval_X, eval_C, one_pow]; rw [hμ_cast]
  let c : ℕ → ℂ := fun i ↦ match i with
    | 0 => 1 / ((1 - μ) * (Lagrange.nodal ΞS id).eval (halfSymmPole 0))
    | 1 => (-1 : ℂ) / ((-1 - μ) * (Lagrange.nodal ΞS id).eval (halfSymmPole 1))
    | _ + 2 => 0
  have hc_sum : Summable fun i : ℕ ↦ c i • lpBasis i :=
    summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun i hi ↦ by
      rcases i with _ | _ | _ <;>
        [exact False.elim (hi (by simp)); exact False.elim (hi (by simp)); simp [c]]
  have htsum_eq : (∑' i : ℕ, (Polynomial.X.eval (halfSymmPole i) /
        ((halfSymmPole i - μ) * (Lagrange.nodal ΞS id).eval (halfSymmPole i))) • halfSymmRes i) =
      ∑' i : ℕ, c i • lpBasis i := tsum_congr fun i ↦ by
    rcases i with _ | _ | _ <;> simp [c, halfSymmPole, halfSymmRes]
  rw [Polynomial.eval_X, hnod_μ, htsum_eq, mul_smul] at hcleared
  have herr_eq := smul_right_injective L2Seq hμ_ne hcleared
  have hnorm_err : ‖μ ^ (2 * m - 1) - 1‖ * ‖c 0‖ ≤
      ‖meromorphicPoleMap halfSymmPole halfSymmRes μ -
        rationalInterpolant ΞS (meromorphicPoleMap halfSymmPole halfSymmRes) Polynomial.X μ‖ := by
    rw [herr_eq, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_coord_le_norm_tsum_lpBasis hc_sum 0) (norm_nonneg _)
  have hfac1 : (3 / 4 : ℝ) ≤ ‖μ ^ (2 * m - 1) - 1‖ := by
    have hpow_le : r ^ (2 * m - 1) ≤ r :=
      (pow_le_pow_of_le_one hr_pos.le (by linarith) (by omega : 1 ≤ 2 * m - 1)).trans_eq (pow_one r)
    rw [show μ ^ (2 * m - 1) - 1 = -(((1 - r ^ (2 * m - 1) : ℝ)) : ℂ) by
      dsimp [μ]; push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hfac2 : 1 ≤ ‖c 0‖ := by
    dsimp only [c]; rw [hnod_1, show (1 : ℂ) - μ = ((1 - r : ℝ) : ℂ) by dsimp [μ]; push_cast; rfl,
      norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (one_le_div (by nlinarith)).mpr (by nlinarith)
  nlinarith

end Helpers

/-! ### 1. Routine Nonvanishing-Residue Sharpness Examples (`v_λ ≠ 0`) -/

section ZeroResidueSharpness

private lemma targetFunctional_sq_X_sub_two_le {v : ℕ → L2Seq}
    (hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv_sq : Summable fun i ↦ ‖v i‖ ^ 2)
    (hv0 : v 0 = 0) {S : ℕ} (hS : 2 ≤ S) :
    targetFunctional (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S)
        (meromorphicPoleMap stdDiskPole v)
        ((((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • (Polynomial.X - Polynomial.C 2)) ^ 2 ≤
      (2 / (3 : ℝ) ^ (S - 1)) ^ 2 * ∑' i : ℕ, ‖v i‖ ^ 2 := by
  set P : ℂ[X] := (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • (Polynomial.X - Polynomial.C 2)
  set ΞS := Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S
  have hK_adm := Complex.isAdmissibleCompactDomain_closedBall (0 : ℂ) one_pos
  have hpole_cof : Tendsto (fun i ↦ ‖stdDiskPole i‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ stdDiskPole_norm_tendsto
  have hP_mem : P ∈ Polynomial.degreeLE ℂ 1 :=
    Submodule.smul_mem _ _ (X_sub_C_mem_degreeLE le_rfl 2)
  have hcard : 1 < ΞS.card := by rw [Complex.card_fejerFinset hK_adm S]; omega
  have hΞ_avoid : ∀ μ' ∈ ΞS, μ' ∉ Set.range stdDiskPole :=
    fun _ hμ' ↦ fejerFinset_closedBall_notMem_range_stdDiskPole hμ'
  rw [targetFunctional_eq_norm_moduleDividedDiff,
    norm_moduleDividedDiff_meromorphicPoleMap_sq hpole_cof hv_orth hv_sq hΞ_avoid hP_mem hcard,
    ← tsum_mul_left]
  refine (summable_norm_dividedDiffTerm_sq_of_orthogonal hpole_cof hv_sq hP_mem hcard).tsum_le_tsum
    (fun i ↦ ?_) (hv_sq.mul_left _)
  rcases i with _ | _ | n
  · simp [hv0]
  · have hP2 : P.eval (stdDiskPole 1) = 0 := by simp [P, stdDiskPole]
    rw [hP2, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  · have hnod_norm : ‖(Lagrange.nodal ΞS id).eval (stdDiskPole (n + 2))‖ =
        ((n + 3 : ℕ) : ℝ) ^ S - 1 := by
      have hnod_eq : (Lagrange.nodal ΞS id).eval (stdDiskPole (n + 2)) =
          ((n + 3 : ℕ) : ℂ) ^ S - 1 := by
        dsimp only [ΞS]; rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]
        simp only [stdDiskPole, eval_sub, eval_pow, eval_X, eval_one, Nat.cast_add, Nat.cast_ofNat]
        ring_nf
      rw [hnod_eq, norm_natCast_pow_sub_one (by omega)]
    have hm_ge3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
    have hpow_ge2 : (2 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) ^ S :=
      (by norm_num : (2 : ℝ) ≤ (3 : ℝ) ^ 2).trans
        ((pow_le_pow_left₀ (by norm_num) hm_ge3 2).trans (pow_le_pow_right₀ (by linarith) hS))
    have hnod_ge : ((n + 3 : ℕ) : ℝ) ^ S / 2 ≤
        ‖(Lagrange.nodal ΞS id).eval (stdDiskPole (n + 2))‖ := by rw [hnod_norm]; linarith
    have hP_eval_le : ‖P.eval (stdDiskPole (n + 2))‖ ≤ ((n + 3 : ℕ) : ℝ) := by
      have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have h1_le_sq5 : (1 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
      have heval : P.eval (stdDiskPole (n + 2)) =
          (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) := by
        simp only [P, stdDiskPole, Polynomial.eval_smul, smul_eq_mul, eval_sub, eval_X, eval_C,
          Nat.cast_add, Nat.cast_one]; push_cast; ring
      rw [heval, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hsqrt5_pos.le), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      nlinarith [inv_le_one_of_one_le₀ h1_le_sq5,
        Nat.cast_le (α := ℝ).mpr (by omega : n + 1 ≤ n + 3), Nat.cast_nonneg (α := ℝ) (n + 1)]
    have hfrac_le : ‖P.eval (stdDiskPole (n + 2))‖ /
          ‖(Lagrange.nodal ΞS id).eval (stdDiskPole (n + 2))‖ ≤ 2 / (3 : ℝ) ^ (S - 1) := by
      have hdiv1 := div_le_div₀ (by positivity) hP_eval_le (by positivity) hnod_ge
      have hS1 : S = (S - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      have hsimp : ((n + 3 : ℕ) : ℝ) / (((n + 3 : ℕ) : ℝ) ^ S / 2) =
          2 / ((n + 3 : ℕ) : ℝ) ^ (S - 1) := by
        conv_lhs => rw [hS1, pow_succ]
        field_simp [show ((n + 3 : ℕ) : ℝ) ≠ 0 by positivity,
          show ((n + 3 : ℕ) : ℝ) ^ (S - 1) ≠ 0 by positivity]
      rw [hsimp] at hdiv1
      exact hdiv1.trans (div_le_div_of_nonneg_left zero_le_two (by positivity)
        (pow_le_pow_left₀ (by norm_num) hm_ge3 (S - 1)))
    have hsq_le := pow_le_pow_left₀ (by positivity) hfrac_le 2
    rw [div_pow] at hsq_le
    exact (by ring : (‖v (n + 2)‖ ^ 2 / ‖(Lagrange.nodal ΞS id).eval (stdDiskPole (n + 2))‖ ^ 2) *
      ‖P.eval (stdDiskPole (n + 2))‖ ^ 2 = (‖P.eval (stdDiskPole (n + 2))‖ ^ 2 /
      ‖(Lagrange.nodal ΞS id).eval (stdDiskPole (n + 2))‖ ^ 2) * ‖v (n + 2)‖ ^ 2).trans_le
      (mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _))

private lemma norm_eval_zero_and_minRootDist_of_eval_two_le {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ 1)
    (hnorm : degreeLENorm (monomialInnerCore 0 1) Q = 1)
    (hQ2_le : ‖Q.eval 2‖ ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ ‖Q.eval 0‖ ∧ ENNReal.ofReal 1 ≤ minRootDist Q 0 := by
  set a : ℂ := Q.coeff 0; set b : ℂ := Q.coeff 1
  have hnorm_ab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have hsq := sq_degreeLENorm_monomialInnerCore_zero_one hQ
    rw [hnorm, one_pow] at hsq; exact hsq.symm
  have h2b_le : 2 * ‖b‖ ≤ 1 / 4 + ‖a‖ := by
    have htri : ‖2 * b‖ ≤ ‖a + 2 * b‖ + ‖a‖ :=
      (by ring_nf : ‖2 * b‖ = ‖(a + 2 * b) - a‖).trans_le (norm_sub_le _ _)
    rw [norm_mul, Complex.norm_ofNat] at htri
    rw [eval_eq_coeff_zero_add_coeff_one_mul hQ 2, mul_comm] at hQ2_le; linarith
  refine ⟨?_, ofReal_le_minRootDist_of_forall_roots fun ξ hξ ↦ ?_⟩
  · rw [← Polynomial.coeff_zero_eq_eval_zero]; by_contra hlt; push Not at hlt
    nlinarith [norm_nonneg a, norm_nonneg b]
  · have hroot : a + b * ξ = 0 := by
      have h0 := Polynomial.isRoot_of_mem_roots hξ
      rwa [Polynomial.IsRoot.def, eval_eq_coeff_zero_add_coeff_one_mul hQ ξ] at h0
    have ha_eq : ‖a‖ = ‖b‖ * ‖ξ‖ := by rw [eq_neg_of_add_eq_zero_left hroot, norm_neg, norm_mul]
    rw [sub_zero]; by_contra hlt; push Not at hlt
    have ha_le_b : ‖a‖ ≤ ‖b‖ := by rw [ha_eq]; nlinarith [norm_nonneg b]
    nlinarith [norm_nonneg a, norm_nonneg b]

/-- Fixed-degree sharpness example for the explicit simple-pole hypothesis `v j ≠ 0`: on
`ℓ²(ℕ, ℂ)` over the closed unit disc with Fejér points and shifted monomial norm
`monomialInnerCore 0 1`, taking `pole 0 = 0`, `pole (n + 1) = n + 2`, and pairwise orthogonal
square-summable residues with `v 0 = 0` and `∀ n, v (n + 1) ≠ 0`, every minimal denominator
sequence `Q₀ : ℕ → ℂ[X]` of degree `N = 1` eventually satisfies `1 / 2 ≤ ‖(Q₀ S).eval (pole 0)‖`
and `ENNReal.ofReal 1 ≤ minRootDist (Q₀ S) (pole 0)`. -/
theorem counterexample_zero_residue_fixed_degree :
    ∃ (pole : ℕ → ℂ) (v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
      let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
      let Ξ : ℕ → Finset ℂ := Complex.fejerFinset K
      let Φ : ℂ → ℝ := Complex.exteriorGreenPotential K
      IsNodalPotential K Ξ Φ ∧ Function.Injective pole ∧
      Tendsto (fun n ↦ ‖pole n‖) atTop atTop ∧ Monotone (fun n ↦ Φ (pole n)) ∧
      sSup (Φ '' K) < Φ (pole 1) ∧ Φ (pole 0) < Φ (pole 1) ∧ Φ (pole 1) < Φ (pole 2) ∧
      (∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole) ∧
      (Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) ∧ (Summable fun i ↦ ‖v i‖ ^ 2) ∧
      v 0 = 0 ∧ (∀ n : ℕ, v (n + 1) ≠ 0) ∧
      ∀ Q₀ : ℕ → ℂ[X],
        (∀ S ≥ 2, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v)
          (monomialInnerCore 0 1) (Q₀ S)) →
        ∀ᶠ S : ℕ in atTop,
          (1 / 2 : ℝ) ≤ ‖(Q₀ S).eval (pole 0)‖ ∧
          ENNReal.ofReal 1 ≤ minRootDist (Q₀ S) (pole 0) := by
  let v : ℕ → L2Seq | 0 => 0 | n + 1 => geomResidue (n + 1)
  have hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0 := fun i j hij ↦ by
    cases i <;> cases j <;>
      [exact False.elim (hij rfl); simp [v]; simp [v]; exact pairwise_orthogonal_geomResidue hij]
  have hv_sq : Summable fun i ↦ ‖v i‖ ^ 2 :=
    (summable_nat_add_iff 1).mp (summable_norm_geomResidue_sq.comp_injective (add_left_injective 1))
  have hK_adm := Complex.isAdmissibleCompactDomain_closedBall (0 : ℂ) one_pos
  have hpole_cof : Tendsto (fun i ↦ ‖stdDiskPole i‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ stdDiskPole_norm_tendsto
  refine ⟨stdDiskPole, v, isNodalPotential_unitDisk, stdDiskPole_injective,
    stdDiskPole_norm_tendsto, stdDiskPole_potential_monotone,
    by rw [sSup_exteriorGreenPotential_closedBall_zero_one, stdDiskPole_potential]; norm_num,
    by rw [stdDiskPole_potential, stdDiskPole_potential]; norm_num,
    by rw [stdDiskPole_potential, stdDiskPole_potential]; norm_num,
    fun _ _ _ hμ' ↦ fejerFinset_closedBall_notMem_range_stdDiskPole hμ',
    hv_orth, hv_sq, rfl, fun n ↦ geomResidue_ne_zero (n + 1), fun Q₀ hQ₀ ↦ ?_⟩
  set P : ℂ[X] := (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • (Polynomial.X - Polynomial.C 2)
  have hP_mem : P ∈ Polynomial.degreeLE ℂ 1 :=
    Submodule.smul_mem _ _ (X_sub_C_mem_degreeLE le_rfl 2)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hP_norm : degreeLENorm (monomialInnerCore 0 1) P = 1 := by
    rw [degreeLENorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hsqrt5_pos.le),
      degreeLENorm_monomialInnerCore_zero_X_sub_two le_rfl, inv_mul_cancel₀ hsqrt5_pos.ne']
  set M : ℝ := ∑' i : ℕ, ‖v i‖ ^ 2
  have hratio_tend : Tendsto (fun S : ℕ ↦ 144 * M * ((4 / 9 : ℝ) ^ S)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 9)
      (by norm_num : (4 / 9 : ℝ) < 1)).const_mul (144 * M)
  filter_upwards [eventually_ge_atTop 2,
    hratio_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < (1 / 4) ^ 2))] with S hS hsmall
  have hmin := hQ₀ S hS
  set ΞS := Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S
  have hcard : 1 < ΞS.card := by rw [Complex.card_fejerFinset hK_adm S]; omega
  have hΞ_avoid : ∀ μ' ∈ ΞS, μ' ∉ Set.range stdDiskPole :=
    fun _ hμ' ↦ fejerFinset_closedBall_notMem_range_stdDiskPole hμ'
  have htf_le : (∑' i : ℕ, (‖v i‖ ^ 2 / ‖(Lagrange.nodal ΞS id).eval (stdDiskPole i)‖ ^ 2) *
        ‖(Q₀ S).eval (stdDiskPole i)‖ ^ 2) ≤ (2 / (3 : ℝ) ^ (S - 1)) ^ 2 * M := by
    rw [← norm_moduleDividedDiff_meromorphicPoleMap_sq hpole_cof hv_orth hv_sq hΞ_avoid
      hmin.mem_degreeLE hcard, ← targetFunctional_eq_norm_moduleDividedDiff]
    exact (pow_le_pow_left₀ (targetFunctional_nonneg _ _ _)
      (hmin.targetFunctional_le hP_mem hP_norm) 2).trans
      (targetFunctional_sq_X_sub_two_le hv_orth hv_sq rfl hS)
  have hterm1 := ((summable_norm_dividedDiffTerm_sq_of_orthogonal hpole_cof hv_sq
    hmin.mem_degreeLE hcard).le_tsum 1 fun _ _ ↦ by positivity).trans htf_le
  have hnod1_val : ‖(Lagrange.nodal ΞS id).eval (stdDiskPole 1)‖ = (2 : ℝ) ^ S - 1 := by
    have hnod_eq : (Lagrange.nodal ΞS id).eval (stdDiskPole 1) = ((2 : ℕ) : ℂ) ^ S - 1 := by
      dsimp only [ΞS]; rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]
      simp [stdDiskPole]
    rw [hnod_eq, norm_natCast_pow_sub_one le_rfl]; norm_num
  have hnod1_pos : 0 < ‖(Lagrange.nodal ΞS id).eval (stdDiskPole 1)‖ := by
    rw [hnod1_val]
    have h2S : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ S := pow_le_pow_right₀ one_le_two hS
    norm_num at h2S ⊢; linarith
  have hv1 : ‖v 1‖ ^ 2 = 1 / 4 := by dsimp [v]; rw [norm_geomResidue]; norm_num
  rw [hv1] at hterm1
  have hmul : ‖(Q₀ S).eval (stdDiskPole 1)‖ ^ 2 ≤
      4 * ‖(Lagrange.nodal ΞS id).eval (stdDiskPole 1)‖ ^ 2 *
        ((2 / (3 : ℝ) ^ (S - 1)) ^ 2 * M) := by
    have hpos := pow_pos hnod1_pos 2
    have hmul4 := mul_le_mul_of_nonneg_left hterm1
      (by positivity : 0 ≤ 4 * ‖(Lagrange.nodal ΞS id).eval (stdDiskPole 1)‖ ^ 2)
    have hlhs : 4 * ‖(Lagrange.nodal ΞS id).eval (stdDiskPole 1)‖ ^ 2 *
        (1 / 4 / ‖(Lagrange.nodal ΞS id).eval (stdDiskPole 1)‖ ^ 2 *
          ‖(Q₀ S).eval (stdDiskPole 1)‖ ^ 2) = ‖(Q₀ S).eval (stdDiskPole 1)‖ ^ 2 := by
      field_simp [hpos.ne']
    linarith
  have hpow_id : 4 * ((2 : ℝ) ^ S) ^ 2 * ((2 / (3 : ℝ) ^ (S - 1)) ^ 2 * M) =
      144 * M * ((4 / 9 : ℝ) ^ S) := by
    have hS1 : S = (S - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have h3S : (3 : ℝ) ^ S = 3 * (3 : ℝ) ^ (S - 1) := by conv_lhs => rw [hS1, pow_succ, mul_comm]
    rw [div_pow, div_pow, show (4 : ℝ) ^ S = ((2 : ℝ) ^ S) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      show (9 : ℝ) ^ S = ((3 : ℝ) ^ S) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, h3S]
    field_simp [show (3 : ℝ) ^ (S - 1) ≠ 0 by positivity]; ring
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ sq_nonneg _
  have hnod1_le : ‖(Lagrange.nodal ΞS id).eval (stdDiskPole 1)‖ ≤ (2 : ℝ) ^ S := by
    rw [hnod1_val]; linarith
  have hQ2_sq : ‖(Q₀ S).eval 2‖ ^ 2 ≤ 144 * M * ((4 / 9 : ℝ) ^ S) := by
    simpa [stdDiskPole] using hmul.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnod1_le 2) (by norm_num))
      (by positivity)).trans_eq hpow_id)
  exact norm_eval_zero_and_minRootDist_of_eval_two_le hmin.mem_degreeLE hmin.degreeLENorm_eq_one
    ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hQ2_sq.trans hsmall.le))

/-- Fixed-degree rational-error sharpness example for the explicit simple-pole hypothesis
`v j ≠ 0`: on `ℓ²(ℕ, ℂ)` over `K = Metric.closedBall 0 (1 / 2)` with Fejér points and
`monomialInnerCore 0 1`, taking `N = 1`, `pole 0 = 1 / 4 ∈ K`, `pole 1 = 1`, `pole 2 = -1`,
`pole (n + 3) = n + 2` (so strict potential separation `Φ (pole 0) = 1 / 2 < 1 = Φ (pole 1)`
holds), and pairwise orthogonal square-summable residues with `v 0 = 0`, `v 1 = e₀ ≠ 0`,
`v 2 = e₁ ≠ 0`, `v (n + 3) = 0`, there is a minimal denominator sequence `Q₀` (`Q₀ (2 * m) = X`)
whose rational interpolants fail to converge uniformly to `meromorphicPoleMap pole v` on
`E = Metric.closedBall 0 (1 / 8) ⊆ K \ Set.range pole`, satisfying
`1 / 2 ≤ ‖u μ_m - rationalInterpolant (Ξ (2 * m)) u (Q₀ (2 * m)) μ_m‖` for all `m ≥ 2`. -/
theorem counterexample_zero_residue_error_fixed_degree :
    ∃ (pole : ℕ → ℂ) (v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (Q₀ : ℕ → ℂ[X]),
      let K : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 2)
      let Ξ : ℕ → Finset ℂ := Complex.fejerFinset K
      let Φ : ℂ → ℝ := Complex.exteriorGreenPotential K
      let E : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 8)
      Complex.IsAdmissibleCompactDomain K ∧ IsNodalPotential K Ξ Φ ∧
      Function.Injective pole ∧ Tendsto (fun n ↦ ‖pole n‖) atTop atTop ∧
      Monotone (fun n ↦ Φ (pole n)) ∧ sSup (Φ '' K) < Φ (pole 1) ∧
      (∀ j : Fin 1, Φ (pole j.1) < Φ (pole 1)) ∧
      (∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole) ∧
      (Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) ∧ (Summable fun i ↦ ‖v i‖ ^ 2) ∧
      v 0 = 0 ∧ v 1 ≠ 0 ∧ meromorphicPoleMap pole v ≠ 0 ∧
      (∀ S ≥ 2, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v)
        (monomialInnerCore 0 1) (Q₀ S)) ∧
      IsCompact E ∧ E ⊆ K \ Set.range pole ∧
      E ⊆ {μ : ℂ | Φ μ < Φ (pole 1)} \ Set.range pole ∧
      (∀ m ≥ 2, ∃ μ ∈ E, (1 / 2 : ℝ) ≤
        ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ (2 * m)) (meromorphicPoleMap pole v) (Q₀ (2 * m)) μ‖) ∧
      ¬ TendstoUniformlyOn
        (fun S μ ↦ rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ)
        (meromorphicPoleMap pole v) atTop E := by
  classical
  let pole : ℕ → ℂ | 0 => (1 / 4 : ℂ) | n + 1 => halfSymmPole n
  let v : ℕ → L2Seq | 0 => 0 | n + 1 => halfSymmRes n
  let c := monomialInnerCore 0 1
  let Q₀ : ℕ → ℂ[X] := fun S ↦
    if Even S then Polynomial.X
    else minimalDenom (Complex.fejerFinset halfDisk S) (meromorphicPoleMap pole v) c
  have hu_eq : meromorphicPoleMap pole v = meromorphicPoleMap halfSymmPole halfSymmRes := by
    funext μ
    rw [meromorphicPoleMap_apply, meromorphicPoleMap_apply,
      tsum_eq_sum (s := ({1, 2} : Finset ℕ)) (fun i hi ↦ by
        rcases i with _ | _ | _ | _ <;>
          [simp [v]; exact False.elim (hi (by simp)); exact False.elim (hi (by simp));
            simp [v, halfSymmRes]]),
      tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun i hi ↦ by rw [halfSymmRes_tail hi, smul_zero]),
      Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
  have hpole_inj : Function.Injective pole := fun i j hij ↦ by
    cases i <;> cases j
    · rfl
    · have hn := congrArg norm hij
      rw [show ‖pole 0‖ = (1 / 4 : ℝ) by simp [pole]] at hn
      linarith [one_le_norm_halfSymmPole ‹_›]
    · have hn := congrArg norm hij
      rw [show ‖pole 0‖ = (1 / 4 : ℝ) by simp [pole]] at hn
      linarith [one_le_norm_halfSymmPole ‹_›]
    · exact congrArg Nat.succ (halfSymmPole_injective hij)
  have hΦ0 : Complex.exteriorGreenPotential halfDisk (pole 0) = 1 / 2 := by
    rw [Complex.exteriorGreenPotential_closedBall 0 (by norm_num : (0 : ℝ) < 1 / 2)]
    simp [pole]; norm_num
  have hmono_symm : Monotone (fun n ↦ Complex.exteriorGreenPotential halfDisk (halfSymmPole n)) :=
    twoInitPole_monotone (a := 1) (c := 2) (by norm_num)
      (halfSymmPole_potential 0) (halfSymmPole_potential 1) (fun m ↦ halfSymmPole_potential (m + 2))
  have hmono : Monotone (fun n ↦ Complex.exteriorGreenPotential halfDisk (pole n)) := fun i j h ↦ by
    rcases i with _ | i <;> rcases j with _ | j
    · exact le_rfl
    · dsimp only [pole]; rw [hΦ0]
      have h0le := hmono_symm (Nat.zero_le j); dsimp only at h0le
      rw [halfSymmPole_potential 0] at h0le; linarith
    · omega
    · exact hmono_symm (Nat.le_of_succ_le_succ h)
  have hΞ_avoid : ∀ S ≥ 1, ∀ μ' ∈ Complex.fejerFinset halfDisk S, μ' ∉ Set.range pole := by
    rintro S _ μ' hμ' ⟨_ | n, rfl⟩
    · have hn := norm_fejerFinset_halfDisk hμ'; simp [pole] at hn
    · exact fejerFinset_halfDisk_notMem_range_halfSymmPole hμ' ⟨n, rfl⟩
  have hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0 := fun i j hij ↦ by
    cases i <;> cases j <;> [exact False.elim (hij rfl); simp [v]; simp [v];
      exact pairwise_orthogonal_halfSymmRes (fun h ↦ hij (congrArg Nat.succ h))]
  have hv_sq : Summable fun i ↦ ‖v i‖ ^ 2 :=
    (summable_nat_add_iff 1).mp summable_norm_halfSymmRes_sq
  have hu_ne : meromorphicPoleMap pole v ≠ 0 := fun h0 ↦ by
    have h0' := congrFun (hu_eq.symm.trans h0) 0
    rw [Pi.zero_apply, meromorphicPoleMap_apply,
      tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun i hi ↦ by rw [halfSymmRes_tail hi, smul_zero]),
      Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at h0'
    simp only [halfSymmPole, halfSymmRes, sub_zero, inv_one, one_smul, inv_neg, neg_one_smul] at h0'
    have hzero : lpBasis 0 = lpBasis 1 := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0')
    have hi := congrArg (fun w : L2Seq ↦ ⟪lpBasis 0, w⟫_ℂ) hzero
    rw [inner_lpBasis_ne (by norm_num : (0 : ℕ) ≠ 1),
      inner_self_eq_norm_sq_to_K, norm_lpBasis] at hi
    norm_num at hi
  have hmin : ∀ S ≥ 2, IsMinimalDenom (Complex.fejerFinset halfDisk S)
      (meromorphicPoleMap pole v) c (Q₀ S) := fun S hS ↦ by
    dsimp only [Q₀]; split_ifs with hev
    · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hev
      rw [hu_eq]
      exact isMinimalDenom_even_halfSymm (by omega) X_mem_degreeLE_one
        degreeLENorm_monomialInnerCore_zero_one_X
    · exact isMinimalDenom_minimalDenom _ _ c
  set E : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 8)
  have hE_notPole : ∀ μ ∈ E, μ ∉ Set.range pole := by
    rintro μ hμ ⟨_ | n, rfl⟩
    · rw [mem_closedBall_zero_iff] at hμ; simp [pole] at hμ; norm_num at hμ
    · linarith [mem_closedBall_zero_iff.mp hμ, one_le_norm_halfSymmPole n]
  have hE_sub : E ⊆ halfDisk \ Set.range pole := fun μ hμ ↦
    ⟨closedBall_subset_closedBall (by norm_num) hμ, hE_notPole μ hμ⟩
  have hE_pot : E ⊆ {μ : ℂ | Complex.exteriorGreenPotential halfDisk μ <
      Complex.exteriorGreenPotential halfDisk (pole 1)} \ Set.range pole := fun μ hμ ↦ by
    refine ⟨?_, hE_notPole μ hμ⟩
    rw [Set.mem_ofPred_eq, Complex.exteriorGreenPotential_of_mem (hE_sub hμ).1,
      Complex.logCapacity_closedBall 0 (by norm_num), show pole 1 = halfSymmPole 0 from rfl,
      halfSymmPole_potential 0]
    norm_num
  have herr_even : ∀ m ≥ 2, ∃ μ ∈ E, (1 / 2 : ℝ) ≤
      ‖meromorphicPoleMap pole v μ - rationalInterpolant (Complex.fejerFinset halfDisk (2 * m))
        (meromorphicPoleMap pole v) (Q₀ (2 * m)) μ‖ := fun m hm ↦ by
    have hQ_eq : Q₀ (2 * m) = Polynomial.X := ite_eq_left (even_two_mul m)
    rw [hQ_eq, hu_eq]; exact error_X_even_halfSymm hm
  have hnot_unif : ¬ TendstoUniformlyOn
      (fun S μ ↦ rationalInterpolant (Complex.fejerFinset halfDisk S)
        (meromorphicPoleMap pole v) (Q₀ S) μ)
      (meromorphicPoleMap pole v) atTop E := fun hunif ↦ by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (1 / 2) (by norm_num))
    obtain ⟨μ, hμE, hge⟩ := herr_even (max N₀ 2) (le_max_right N₀ 2)
    have hlt := hN₀ (2 * max N₀ 2) (by omega) μ hμE
    rw [dist_eq_norm] at hlt; linarith
  refine ⟨pole, v, Q₀, isAdmissibleCompactDomain_halfDisk,
    isNodalPotential_fejerFinset isAdmissibleCompactDomain_halfDisk, hpole_inj,
    (tendsto_add_atTop_iff_nat 1).mp halfSymmPole_norm_tendsto, hmono,
    by rw [sSup_exteriorGreenPotential_eq_logCapacity isAdmissibleCompactDomain_halfDisk,
         Complex.logCapacity_closedBall 0 (by norm_num), show pole 1 = halfSymmPole 0 from rfl,
         halfSymmPole_potential 0]; norm_num,
    fun j ↦ by fin_cases j; dsimp only; rw [hΦ0, show pole 1 = halfSymmPole 0 from rfl,
                 halfSymmPole_potential 0]; norm_num,
    hΞ_avoid, hv_orth, hv_sq, rfl, lpBasis_ne_zero 0, hu_ne, hmin, isCompact_closedBall 0 (1 / 8),
    hE_sub, hE_pot, herr_even, hnot_unif⟩

end ZeroResidueSharpness

/-! ### 2. Discrepancy 1 Counterexample (Linearly Dependent Non-Orthogonal Residues) -/

section Discrepancy1

private noncomputable def depPole : ℕ → ℂ
  | 0 => 0
  | 1 => (1 / 2 : ℂ)
  | n + 2 => (n + 2 : ℂ)

private lemma depPole_injective : Function.Injective depPole :=
  twoInitPole_injective (c := 2) (by simp [depPole]) (by simp [depPole])
    (by simp [depPole]; norm_num) fun m ↦ by simp [depPole]

private lemma depPole_norm_tendsto : Tendsto (fun n ↦ ‖depPole n‖) atTop atTop :=
  twoInitPole_norm_tendsto (c := 2) fun m ↦ by simp [depPole]

private lemma depPole_potential (n : ℕ) :
    Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) (depPole n) =
      match n with
      | 0 => 1
      | 1 => 1
      | m + 2 => (m + 2 : ℝ) := by
  rw [exteriorGreenPotential_closedBall_zero_one]
  cases n with
  | zero => simp [depPole]
  | succ k =>
    cases k with
    | zero => simp [depPole]; norm_num
    | succ m =>
      change max 1 ‖(m : ℂ) + (2 : ℕ)‖ = (m : ℝ) + 2
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [norm_natCast_add_eq m 2]; norm_num; exact hm_ge

private lemma depPole_potential_monotone :
    Monotone (fun n ↦ Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) (depPole n)) :=
  twoInitPole_monotone (a := 1) (c := 2) (by norm_num)
    (depPole_potential 0) (depPole_potential 1) (fun m ↦ depPole_potential (m + 2))

private lemma fejerFinset_closedBall_notMem_range_depPole {S : ℕ} {μ' : ℂ}
    (hμ' : μ' ∈ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S) :
    μ' ∉ Set.range depPole := by
  rintro ⟨i, rfl⟩; have hn := norm_fejerFinset_closedBall_zero_one hμ'
  rcases i with _ | _ | m
  · simp [depPole] at hn
  · simp [depPole] at hn
  · change ‖(m : ℂ) + (2 : ℕ)‖ = 1 at hn; rw [norm_natCast_add_eq m 2] at hn
    norm_num at hn; linarith [Nat.cast_nonneg (α := ℝ) m]

private noncomputable def depPoly (S : ℕ) : ℂ[X] :=
  Polynomial.C (1 : ℂ) - Polynomial.C (2 * (1 / 2 : ℂ) ^ S) * Polynomial.X

private noncomputable def depRes : ℕ → L2Seq
  | 0 => lpBasis 0
  | 1 => -lpBasis 0
  | _ + 2 => 0

private lemma depRes_tail {i : ℕ} (hi : i ∉ ({0, 1} : Finset ℕ)) : depRes i = 0 := by
  rcases i with _ | _ | _ <;>
    [exact False.elim (hi (by simp)); exact False.elim (hi (by simp)); rfl]

private lemma depPoly_mem_degreeLE (S : ℕ) : depPoly S ∈ Polynomial.degreeLE ℂ 2 := by
  dsimp only [depPoly]; rw [Polynomial.mem_degreeLE]
  exact (Polynomial.degree_sub_le _ _).trans
    (max_le (Polynomial.degree_C_le.trans (by simp))
      ((Polynomial.degree_C_mul_X_le _).trans (by norm_num)))

private lemma depPoly_norm_bounds {S : ℕ} (hS : 3 ≤ S) :
    1 ≤ degreeLENorm (monomialInnerCore 0 2) (depPoly S) ∧
      degreeLENorm (monomialInnerCore 0 2) (depPoly S) ≤ 2 := by
  set c := monomialInnerCore 0 2
  have hsq : degreeLENorm c (depPoly S) ^ 2 =
      1 + ‖(2 : ℂ) * (1 / 2 : ℂ) ^ S‖ ^ 2 := by
    rw [sq_degreeLENorm_of_mem _ (depPoly_mem_degreeLE S),
      monomialInnerCore_inner_apply, show Finset.range (2 + 1) = Finset.range 3 from rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show (depPoly S).comp (Polynomial.X + Polynomial.C 0) = depPoly S by simp,
      show (depPoly S).coeff 0 = 1 by simp [depPoly],
      show (depPoly S).coeff 1 = -(2 * (1 / 2 : ℂ) ^ S) by simp [depPoly, Polynomial.coeff_one],
      show (depPoly S).coeff 2 = 0 by simp [depPoly, Polynomial.coeff_one]]
    simp only [map_one, mul_one, map_zero, mul_zero, add_zero, RCLike.conj_mul, norm_neg]; norm_cast
  have hpow : ‖(2 : ℂ) * (1 / 2 : ℂ) ^ S‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_ofNat, norm_pow, norm_div, norm_one, Complex.norm_ofNat,
      show S = (S - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm, pow_succ]
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (n := S - 1)]
  exact ⟨(sq_le_sq₀ zero_le_one (degreeLENorm_nonneg c _)).mp
      (by rw [hsq]; linarith [sq_nonneg ‖(2 : ℂ) * (1 / 2 : ℂ) ^ S‖]),
    (sq_le_sq₀ (degreeLENorm_nonneg c _) zero_le_two).mp
      (by rw [hsq]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hpow 2])⟩

private lemma err_one_fourth_depPoly {S : ℕ} (hS : 3 ≤ S) :
    (1 : ℝ) ≤ ‖meromorphicPoleMap depPole depRes (1 / 4) -
      rationalInterpolant (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S)
        (meromorphicPoleMap depPole depRes)
        ((((degreeLENorm (monomialInnerCore 0 2) (depPoly S))⁻¹ : ℝ) : ℂ) •
          depPoly S)
        (1 / 4)‖ := by
  set c := monomialInnerCore 0 2
  set ΞS := Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S
  have hnorm_pos : 0 < degreeLENorm c (depPoly S) :=
    zero_lt_one.trans_le (depPoly_norm_bounds hS).1
  have hα_ne : (((degreeLENorm c (depPoly S))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero hnorm_pos.ne')
  rw [Polynomial.smul_eq_C_mul, rationalInterpolant_C_mul _ _ hα_ne]
  have hP14_real : (depPoly S).eval (1 / 4 : ℂ) = (((1 - (1 / 2 : ℝ) ^ (S + 1) : ℝ)) : ℂ) := by
    simp only [depPoly, eval_sub, eval_C, eval_mul, eval_X]; rw [pow_succ]; push_cast; ring
  have hpow2_le : (1 / 2 : ℝ) ^ (S + 1) ≤ 1 / 16 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 4 ≤ S + 1)).trans_eq (by norm_num)
  have hP14_norm : ‖(depPoly S).eval (1 / 4 : ℂ)‖ = 1 - (1 / 2 : ℝ) ^ (S + 1) := by
    rw [hP14_real, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hP14_pos : 0 < ‖(depPoly S).eval (1 / 4 : ℂ)‖ := by rw [hP14_norm]; linarith
  have hP14_le_one : ‖(depPoly S).eval (1 / 4 : ℂ)‖ ≤ 1 := by
    rw [hP14_norm]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (S + 1)]
  have hcard : 2 < ΞS.card := by
    rw [Complex.card_fejerFinset (Complex.isAdmissibleCompactDomain_closedBall 0 one_pos) S]; omega
  have h14_notMem : (1 / 4 : ℂ) ∉ Set.range depPole := by
    rintro ⟨_ | _ | m, hi⟩
    · simp [depPole] at hi
    · simp [depPole] at hi
    · have hre := congrArg Complex.re hi
      simp only [depPole, Complex.add_re, Complex.natCast_re, Complex.re_ofNat] at hre
      norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpole_cof : Tendsto (fun i ↦ ‖depPole i‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ depPole_norm_tendsto
  have hv_norm : Summable fun i ↦ ‖depRes i‖ :=
    summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun i hi ↦ by
      rw [depRes_tail hi, norm_zero]
  have hcleared := eval_smul_sub_rationalInterpolant ΞS (meromorphicPoleMap depPole depRes)
    (norm_pos_iff.mp hP14_pos)
  rw [eval_smul_meromorphicPoleMap_sub_moduleInterpolate_of_summable_norm hpole_cof hv_norm
    (fun _ hμ' ↦ fejerFinset_closedBall_notMem_range_depPole hμ') (depPoly_mem_degreeLE S)
    hcard h14_notMem] at hcleared
  have hhalf_ne : ((1 / 2 : ℂ) ^ S - 1) ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_pow, norm_div, norm_one, Complex.norm_ofNat] at hn
    linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by omega : S ≠ 0)]
  have hnod0 : (Lagrange.nodal ΞS id).eval (depPole 0) = -1 := by
    rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]
    simp [depPole, zero_pow (by omega : S ≠ 0)]
  have hnod1 : (Lagrange.nodal ΞS id).eval (depPole 1) = (1 / 2 : ℂ) ^ S - 1 := by
    rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]; simp [depPole]
  have hsum_eq : (∑' i : ℕ, ((depPoly S).eval (depPole i) /
        ((depPole i - (1 / 4 : ℂ)) * (Lagrange.nodal ΞS id).eval (depPole i))) • depRes i) =
      (8 : ℂ) • lpBasis 0 := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun i hi ↦ by rw [depRes_tail hi, smul_zero]),
      Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), hnod0, hnod1]
    have hcoef0 : (depPoly S).eval (depPole 0) / ((depPole 0 - (1 / 4 : ℂ)) * (-1)) = 4 := by
      simp [depPoly, depPole]
    have hcoef1 : (depPoly S).eval (depPole 1) /
        ((depPole 1 - (1 / 4 : ℂ)) * ((1 / 2 : ℂ) ^ S - 1)) = -4 := by
      rw [show (depPoly S).eval (depPole 1) = -((1 / 2 : ℂ) ^ S - 1) by
        simp only [depPoly, depPole, eval_sub, eval_C, eval_mul, eval_X]; ring,
        show depPole 1 - (1 / 4 : ℂ) = (1 / 4 : ℂ) by simp only [depPole]; norm_num]
      field_simp [hhalf_ne]
    rw [hcoef0, hcoef1]; dsimp only [depRes]; rw [smul_neg, ← neg_smul, neg_neg, ← add_smul]
    norm_num
  rw [hsum_eq] at hcleared
  have hnorm_eq := congrArg norm hcleared
  rw [norm_smul, norm_smul, norm_smul, norm_lpBasis, mul_one, Complex.norm_ofNat] at hnorm_eq
  have hnod14 : ‖(Lagrange.nodal ΞS id).eval (1 / 4 : ℂ)‖ = 1 - (1 / 4 : ℝ) ^ S := by
    dsimp only [ΞS]; rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    have hpow4_le : (1 / 4 : ℝ) ^ S ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [show ((1 / 4 : ℂ) ^ S - 1) = -((((1 - (1 / 4 : ℝ) ^ S : ℝ)) : ℂ)) by push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hpow4_le)]
  rw [hnod14] at hnorm_eq
  have hpow4_le : (1 / 4 : ℝ) ^ S ≤ 1 / 64 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hS).trans_eq (by norm_num)
  have hle_lhs := mul_le_mul_of_nonneg_right hP14_le_one
    (norm_nonneg (meromorphicPoleMap depPole depRes (1 / 4) -
      rationalInterpolant ΞS (meromorphicPoleMap depPole depRes) (depPoly S) (1 / 4)))
  linarith

/-- Linearly dependent non-orthogonal residues counterexample: on `ℓ²(ℕ, ℂ)` with `N = 2`, closed
unit disc Fejér points, `monomialInnerCore 0 2`, poles `0`, `1 / 2`, `n + 2`, and nonzero
norm-summable linearly dependent residues `v 0 = e₀`, `v 1 = -e₀`, `v (n + 2) = 0`, the explicit
normalized linear denominators `Q₀ S ∝ 1 - 2 * (1 / 2)^S * X` (`S ≥ 3`) are minimal denominators
(`targetFunctional = 0`), yet `1 / 2 ≤ ‖(Q₀ S).eval (pole 0)‖`,
`ENNReal.ofReal 2 ≤ minRootDist (Q₀ S) (pole 0)`, and at `1 / 4 ∈ K \ Set.range pole`,
`1 ≤ ‖meromorphicPoleMap pole v (1 / 4) - rationalInterpolant (Ξ S) _ (Q₀ S) (1 / 4)‖`. -/
theorem counterexample_nonorthogonal_linearly_dependent_residues :
    ∃ (pole : ℕ → ℂ) (v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (Q₀ : ℕ → ℂ[X]),
      let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
      let Ξ : ℕ → Finset ℂ := Complex.fejerFinset K
      let Φ : ℂ → ℝ := Complex.exteriorGreenPotential K
      let c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ 2) :=
        monomialInnerCore 0 2
      IsNodalPotential K Ξ Φ ∧ Function.Injective pole ∧
      Tendsto (fun n ↦ ‖pole n‖) atTop atTop ∧ Monotone (fun n ↦ Φ (pole n)) ∧
      sSup (Φ '' K) < Φ (pole 2) ∧ (∀ j : Fin 2, Φ (pole j.1) < Φ (pole 2)) ∧
      Φ (pole 2) < Φ (pole 3) ∧ (∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole) ∧
      (Summable fun i ↦ ‖v i‖) ∧ v 0 ≠ 0 ∧ v 1 ≠ 0 ∧
      ¬ LinearIndependent ℂ (fun j : Fin 2 ↦ v j.1) ∧
      (∀ S ≥ 3, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v) c (Q₀ S)) ∧
      (∀ S ≥ 3, (1 / 2 : ℝ) ≤ ‖(Q₀ S).eval (pole 0)‖) ∧
      (∀ S ≥ 3, ENNReal.ofReal 2 ≤ minRootDist (Q₀ S) (pole 0)) ∧
      (1 / 4 : ℂ) ∈ K \ Set.range pole ∧
      ∀ S ≥ 3, (1 : ℝ) ≤
        ‖meromorphicPoleMap pole v (1 / 4) -
          rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) (1 / 4)‖ := by
  let c := monomialInnerCore 0 2
  let Q₀ : ℕ → ℂ[X] := fun S ↦ (((degreeLENorm c (depPoly S))⁻¹ : ℝ) : ℂ) • depPoly S
  have hK_adm := Complex.isAdmissibleCompactDomain_closedBall (0 : ℂ) one_pos
  have hpole_cof : Tendsto (fun i ↦ ‖depPole i‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ depPole_norm_tendsto
  have hv_norm : Summable fun i ↦ ‖depRes i‖ :=
    summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun i hi ↦ by
      rw [depRes_tail hi, norm_zero]
  have hnot_li : ¬ LinearIndependent ℂ (fun j : Fin 2 ↦ depRes j.1) := fun hli ↦ by
    have hsum : ∑ j : Fin 2, (1 : ℂ) • depRes j.1 = 0 := by rw [Fin.sum_univ_two]; simp [depRes]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli (fun _ ↦ (1 : ℂ)) hsum 0)
  have hhalf_pow_ne : ∀ S ≥ 3, ((1 / 2 : ℂ) ^ S - 1) ≠ 0 := fun S hS h0 ↦ by
    have hn := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_pow, norm_div, norm_one, Complex.norm_ofNat] at hn
    linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by omega : S ≠ 0)]
  have hmin : ∀ S ≥ 3, IsMinimalDenom (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S)
      (meromorphicPoleMap depPole depRes) c (Q₀ S) := fun S hS ↦ by
    set ΞS := Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S
    have hnorm_pos : 0 < degreeLENorm c (depPoly S) :=
      zero_lt_one.trans_le (depPoly_norm_bounds hS).1
    have hQ_norm : degreeLENorm c (Q₀ S) = 1 := by
      dsimp only [Q₀]
      rw [degreeLENorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
    have hcard : 2 < ΞS.card := by rw [Complex.card_fejerFinset hK_adm S]; omega
    have hΞ_avoid : ∀ μ' ∈ ΞS, μ' ∉ Set.range depPole :=
      fun _ hμ' ↦ fejerFinset_closedBall_notMem_range_depPole hμ'
    have hdd_P : Lagrange.moduleDividedDiff ΞS id
        (fun μ' ↦ (depPoly S).eval μ' • meromorphicPoleMap depPole depRes μ') = 0 := by
      rw [moduleDividedDiff_meromorphicPoleMap_of_summable_norm hpole_cof hv_norm hΞ_avoid
        (depPoly_mem_degreeLE S) hcard,
        tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun i hi ↦ by rw [depRes_tail hi, smul_zero]),
        Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1),
        show (Lagrange.nodal ΞS id).eval (depPole 0) = -1 by
          rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]
          simp [depPole, zero_pow (by omega : S ≠ 0)],
        show (Lagrange.nodal ΞS id).eval (depPole 1) = (1 / 2 : ℂ) ^ S - 1 by
          rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]; simp [depPole],
        show (depPoly S).eval (depPole 0) = 1 by simp [depPoly, depPole],
        show (depPoly S).eval (depPole 1) = -((1 / 2 : ℂ) ^ S - 1) by
          simp only [depPoly, depPole, eval_sub, eval_C, eval_mul, eval_X]; ring,
        div_neg, div_one, neg_div, div_self (hhalf_pow_ne S hS)]
      simp [depRes]
    have htf_zero : targetFunctional ΞS (meromorphicPoleMap depPole depRes) (Q₀ S) = 0 := by
      dsimp only [Q₀]
      rw [targetFunctional_smul, targetFunctional_eq_norm_moduleDividedDiff, hdd_P, norm_zero,
        mul_zero]
    exact ⟨Submodule.smul_mem _ _ (depPoly_mem_degreeLE S), hQ_norm,
      fun Q _ _ ↦ htf_zero ▸ targetFunctional_nonneg _ _ Q⟩
  have heval0_ge : ∀ S ≥ 3, (1 / 2 : ℝ) ≤ ‖(Q₀ S).eval (depPole 0)‖ := fun S hS ↦ by
    have hnorm_pos : 0 < degreeLENorm c (depPoly S) :=
      zero_lt_one.trans_le (depPoly_norm_bounds hS).1
    dsimp only [Q₀]
    rw [Polynomial.eval_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      show (depPoly S).eval (depPole 0) = 1 by simp [depPoly, depPole], norm_one, mul_one, one_div]
    exact inv_anti₀ hnorm_pos (depPoly_norm_bounds hS).2
  have hroot_ge : ∀ S ≥ 3, ENNReal.ofReal 2 ≤ minRootDist (Q₀ S) (depPole 0) :=
    fun S hS ↦ ofReal_le_minRootDist_of_forall_roots fun ξ hξ ↦ by
      have hnorm_pos : 0 < degreeLENorm c (depPoly S) :=
        zero_lt_one.trans_le (depPoly_norm_bounds hS).1
      have h0 := Polynomial.IsRoot.def.mp (Polynomial.isRoot_of_mem_roots hξ)
      dsimp only [Q₀] at h0; rw [Polynomial.eval_smul, smul_eq_mul] at h0
      have hPξ : (depPoly S).eval ξ = 0 := (mul_eq_zero.mp h0).resolve_left
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero hnorm_pos.ne'))
      simp only [depPoly, eval_sub, eval_C, eval_mul, eval_X, sub_eq_zero] at hPξ
      have hnorm_eq := congrArg norm hPξ
      rw [norm_one, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_div, norm_one,
        Complex.norm_ofNat] at hnorm_eq
      have hcoef_le : 2 * (1 / 2 : ℝ) ^ S ≤ 1 / 2 := by
        rw [show S = (S - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm, pow_succ]
        linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega : 2 ≤ S - 1)]
      rw [show depPole 0 = 0 from rfl, sub_zero]
      by_contra hlt; push Not at hlt
      nlinarith [norm_nonneg ξ, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) S]
  have h14_mem : (1 / 4 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 \ Set.range depPole := by
    refine ⟨by rw [mem_closedBall_zero_iff, norm_div, norm_one, Complex.norm_ofNat]; norm_num, ?_⟩
    rintro ⟨_ | _ | m, hi⟩
    · simp [depPole] at hi
    · simp [depPole] at hi
    · have hre := congrArg Complex.re hi
      simp only [depPole, Complex.add_re, Complex.natCast_re, Complex.re_ofNat] at hre
      norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨depPole, depRes, Q₀, isNodalPotential_unitDisk, depPole_injective, depPole_norm_tendsto,
    depPole_potential_monotone,
    by rw [sSup_exteriorGreenPotential_closedBall_zero_one, depPole_potential]; norm_num,
    by intro j; fin_cases j <;> (dsimp only; rw [depPole_potential, depPole_potential]; norm_num),
    by rw [depPole_potential, depPole_potential]; norm_num,
    fun _ _ _ hμ' ↦ fejerFinset_closedBall_notMem_range_depPole hμ',
    hv_norm, lpBasis_ne_zero 0, neg_ne_zero.mpr (lpBasis_ne_zero 0), hnot_li,
    hmin, heval0_ge, hroot_ge, h14_mem, fun _ hS ↦ err_one_fourth_depPoly hS⟩

end Discrepancy1

/-! ### 3. Discrepancy 2 Counterexamples (Missing Potential Separation `Φ(λ_{N-1}) < Φ(λ_N)`) -/

section Discrepancy2

private def symmPole : ℕ → ℂ | 0 => 2 | 1 => -2 | n + 2 => (n + 3 : ℂ)

private lemma symmPole_injective : Function.Injective symmPole :=
  twoInitPole_injective (c := 3) (by simp [symmPole]; norm_num)
    (by simp [symmPole]; norm_num) (by simp [symmPole]; norm_num) fun m ↦ by simp [symmPole]

private lemma symmPole_norm_tendsto : Tendsto (fun n ↦ ‖symmPole n‖) atTop atTop :=
  twoInitPole_norm_tendsto (c := 3) fun m ↦ by simp [symmPole]

private lemma symmPole_potential (n : ℕ) :
    Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) (symmPole n) =
      match n with | 0 => 2 | 1 => 2 | m + 2 => (m + 3 : ℝ) := by
  rw [exteriorGreenPotential_closedBall_zero_one]
  rcases n with _ | _ | m
  · simp [symmPole]
  · simp [symmPole]
  · change max 1 ‖(m : ℂ) + (3 : ℕ)‖ = (m : ℝ) + 3
    rw [norm_natCast_add_eq m 3]
    exact max_eq_right (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma symmPole_potential_monotone :
    Monotone (fun n ↦ Complex.exteriorGreenPotential (Metric.closedBall (0 : ℂ) 1) (symmPole n)) :=
  twoInitPole_monotone (a := 2) (c := 3) (by norm_num)
    (symmPole_potential 0) (symmPole_potential 1) (fun m ↦ symmPole_potential (m + 2))

private lemma fejerFinset_closedBall_notMem_range_symmPole {S : ℕ} {μ' : ℂ}
    (hμ' : μ' ∈ Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) S) :
    μ' ∉ Set.range symmPole := by
  rintro ⟨_ | _ | m, rfl⟩ <;> have hn := norm_fejerFinset_closedBall_zero_one hμ'
  · simp [symmPole] at hn
  · simp [symmPole] at hn
  · change ‖(m : ℂ) + (3 : ℕ)‖ = 1 at hn; rw [norm_natCast_add_eq m 3] at hn
    norm_num at hn; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Missing potential-separation counterexample: on `ℓ²(ℕ, ℂ)` with `N = 1`, closed unit disc Fejér
points, `monomialInnerCore 0 1`, symmetric poles `pole 0 = 2`, `pole 1 = -2` of equal exterior
Green potential `2 > 1`, and orthonormal nonzero residues `v 0 = e₀`, `v 1 = e₁`, `v (n + 2) = 0`,
the constant polynomial `1 : ℂ[X]` is a minimal denominator for every even sample size `S = 2 * m`
(`m ≥ 1`), with `minRootDist (1 : ℂ[X]) (pole 0) = ⊤`. -/
theorem counterexample_no_potential_gap_poles :
    ∃ (pole : ℕ → ℂ) (v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
      let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
      let Ξ : ℕ → Finset ℂ := Complex.fejerFinset K
      let Φ : ℂ → ℝ := Complex.exteriorGreenPotential K
      IsNodalPotential K Ξ Φ ∧ Function.Injective pole ∧
      Tendsto (fun n ↦ ‖pole n‖) atTop atTop ∧ Monotone (fun n ↦ Φ (pole n)) ∧
      sSup (Φ '' K) < Φ (pole 1) ∧ Φ (pole 0) = Φ (pole 1) ∧ Φ (pole 1) < Φ (pole 2) ∧
      (∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole) ∧
      (Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) ∧ (Summable fun i ↦ ‖v i‖ ^ 2) ∧
      v 0 ≠ 0 ∧ v 1 ≠ 0 ∧
      (∀ m ≥ 1, IsMinimalDenom (Ξ (2 * m)) (meromorphicPoleMap pole v)
        (monomialInnerCore 0 1) 1) ∧
      minRootDist (1 : ℂ[X]) (pole 0) = ⊤ := by
  have hK_adm := Complex.isAdmissibleCompactDomain_closedBall (0 : ℂ) one_pos
  have hpole_cof : Tendsto (fun i ↦ ‖symmPole i‖) cofinite atTop :=
    Nat.cofinite_eq_atTop.symm ▸ symmPole_norm_tendsto
  have hmin_even : ∀ m ≥ 1,
      IsMinimalDenom (Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (2 * m))
        (meromorphicPoleMap symmPole halfSymmRes) (monomialInnerCore 0 1) 1 :=
    fun m hm ↦ by
      refine ⟨one_mem_degreeLE 1, degreeLENorm_monomialInnerCore_zero_one_const 1,
        fun Q hQ hQ_norm ↦ ?_⟩
      set ΞS := Complex.fejerFinset (Metric.closedBall (0 : ℂ) 1) (2 * m)
      have hcard : 1 < ΞS.card := by rw [Complex.card_fejerFinset hK_adm (2 * m)]; omega
      have hΞ_avoid : ∀ μ' ∈ ΞS, μ' ∉ Set.range symmPole :=
        fun _ hμ' ↦ fejerFinset_closedBall_notMem_range_symmPole hμ'
      have hnod_symm : (Lagrange.nodal ΞS id).eval (symmPole 1) =
          (Lagrange.nodal ΞS id).eval (symmPole 0) := by
        dsimp only [ΞS]; rw [Complex.nodal_fejerFinset_closedBall_zero_one (by omega)]
        simp only [symmPole, eval_sub, eval_pow, eval_X, eval_one]; rw [pow_mul, pow_mul]; norm_num
      have htf_formula : ∀ R : ℂ[X], R ∈ Polynomial.degreeLE ℂ 1 →
          targetFunctional ΞS (meromorphicPoleMap symmPole halfSymmRes) R ^ 2 =
            (‖(Lagrange.nodal ΞS id).eval (symmPole 0)‖ ^ 2)⁻¹ *
              (‖R.eval 2‖ ^ 2 + ‖R.eval (-2)‖ ^ 2) := fun R hR ↦ by
        rw [targetFunctional_eq_norm_moduleDividedDiff,
          norm_moduleDividedDiff_meromorphicPoleMap_sq hpole_cof pairwise_orthogonal_halfSymmRes
            summable_norm_halfSymmRes_sq hΞ_avoid hR hcard,
          tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun i hi ↦ by
            rw [halfSymmRes_tail hi, norm_zero, zero_pow two_ne_zero, zero_div, zero_mul]),
          Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), hnod_symm,
          show ‖halfSymmRes 0‖ = 1 from norm_lpBasis 0,
          show ‖halfSymmRes 1‖ = 1 from norm_lpBasis 1]
        simp only [symmPole, one_pow, one_div]; ring
      refine (sq_le_sq₀ (targetFunctional_nonneg _ _ _) (targetFunctional_nonneg _ _ _)).mp ?_
      rw [htf_formula 1 (one_mem_degreeLE 1), htf_formula Q hQ]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
      have hnorm_ab : ‖Q.coeff 0‖ ^ 2 + ‖Q.coeff 1‖ ^ 2 = 1 := by
        have hsq := sq_degreeLENorm_monomialInnerCore_zero_one hQ
        rw [hQ_norm, one_pow] at hsq; exact hsq.symm
      have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (Q.coeff 0) (2 * Q.coeff 1)
      rw [norm_mul, Complex.norm_ofNat, mul_pow] at hpar
      simp only [Polynomial.eval_one, norm_one, one_pow]
      rw [eval_eq_coeff_zero_add_coeff_one_mul hQ 2, mul_comm (Q.coeff 1) 2,
        eval_eq_coeff_zero_add_coeff_one_mul hQ (-2),
        show Q.coeff 0 + Q.coeff 1 * (-2 : ℂ) = Q.coeff 0 - 2 * Q.coeff 1 by ring]
      nlinarith [sq_nonneg ‖Q.coeff 1‖]
  refine ⟨symmPole, halfSymmRes, isNodalPotential_unitDisk, symmPole_injective,
    symmPole_norm_tendsto, symmPole_potential_monotone,
    by rw [sSup_exteriorGreenPotential_closedBall_zero_one, symmPole_potential]; norm_num,
    by rw [symmPole_potential, symmPole_potential],
    by rw [symmPole_potential, symmPole_potential]; norm_num,
    fun _ _ _ hμ' ↦ fejerFinset_closedBall_notMem_range_symmPole hμ',
    pairwise_orthogonal_halfSymmRes, summable_norm_halfSymmRes_sq, lpBasis_ne_zero 0,
    lpBasis_ne_zero 1, hmin_even,
    by rw [show (1 : ℂ[X]) = Polynomial.C 1 from rfl, minRootDist_C_eq_top]⟩

/-- Missing potential-separation pole and rational-error counterexample: on `ℓ²(ℕ, ℂ)` with `N = 1`,
`K = Metric.closedBall 0 (1 / 2)` (`Complex.logCapacity K = 1 / 2`), Fejér points,
`monomialInnerCore 0 1`, symmetric poles `pole 0 = 1`, `pole 1 = -1` of equal exterior Green
potential `1 > 1 / 2`, and orthonormal nonzero residues `v 0 = e₀`, `v 1 = e₁`, `v (n + 2) = 0`,
at every even sample size `S = 2 * m` both the constant denominator `1` (having
`minRootDist 1 (pole 0) = ⊤`) and the linear denominator `X` are minimal denominators, and
`rationalInterpolant (Ξ (2 * m)) u X` fails to converge uniformly to `u` on
`E = Metric.closedBall 0 (1 / 8) ⊆ K \ Set.range pole` (satisfying
`1 / 2 ≤ ‖u μ_m - r_{2m} μ_m‖` for all `m ≥ 2`), showing that fixed-degree pole localization and
uniform error convergence fail in both the orthogonal and non-orthogonal settings when strict
potential separation at cutoff `N` is omitted. -/
theorem counterexample_no_potential_gap_error_and_poles :
    ∃ (pole : ℕ → ℂ) (v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (Q₀ : ℕ → ℂ[X]),
      let K : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 2)
      let Ξ : ℕ → Finset ℂ := Complex.fejerFinset K
      let Φ : ℂ → ℝ := Complex.exteriorGreenPotential K
      let E : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 8)
      Complex.IsAdmissibleCompactDomain K ∧ IsNodalPotential K Ξ Φ ∧
      Function.Injective pole ∧ Tendsto (fun n ↦ ‖pole n‖) atTop atTop ∧
      Monotone (fun n ↦ Φ (pole n)) ∧ sSup (Φ '' K) < Φ (pole 1) ∧
      Φ (pole 0) = Φ (pole 1) ∧ Φ (pole 1) < Φ (pole 2) ∧
      (∀ S ≥ 1, ∀ μ' ∈ Ξ S, μ' ∉ Set.range pole) ∧
      (Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) ∧ (Summable fun i ↦ ‖v i‖ ^ 2) ∧
      (Summable fun i ↦ ‖v i‖) ∧ v 0 ≠ 0 ∧ v 1 ≠ 0 ∧
      LinearIndependent ℂ (fun j : Fin 1 ↦ v j.1) ∧
      (∀ m ≥ 1, IsMinimalDenom (Ξ (2 * m)) (meromorphicPoleMap pole v)
        (monomialInnerCore 0 1) 1) ∧
      minRootDist (1 : ℂ[X]) (pole 0) = ⊤ ∧
      (∀ S ≥ 2, IsMinimalDenom (Ξ S) (meromorphicPoleMap pole v)
        (monomialInnerCore 0 1) (Q₀ S)) ∧
      IsCompact E ∧ E ⊆ K \ Set.range pole ∧
      E ⊆ {μ : ℂ | Φ μ < Φ (pole 1)} \ Set.range pole ∧
      (∀ m ≥ 2, ∃ μ ∈ E, (1 / 2 : ℝ) ≤
        ‖meromorphicPoleMap pole v μ -
          rationalInterpolant (Ξ (2 * m)) (meromorphicPoleMap pole v) (Q₀ (2 * m)) μ‖) ∧
      ¬ TendstoUniformlyOn
        (fun S μ ↦ rationalInterpolant (Ξ S) (meromorphicPoleMap pole v) (Q₀ S) μ)
        (meromorphicPoleMap pole v) atTop E := by
  classical
  let c := monomialInnerCore 0 1
  let Q₀ : ℕ → ℂ[X] := fun S ↦ if Even S then Polynomial.X
    else minimalDenom (Complex.fejerFinset halfDisk S)
      (meromorphicPoleMap halfSymmPole halfSymmRes) c
  have hmono : Monotone (fun n ↦ Complex.exteriorGreenPotential halfDisk (halfSymmPole n)) :=
    twoInitPole_monotone (a := 1) (c := 2) (by norm_num)
      (halfSymmPole_potential 0) (halfSymmPole_potential 1) (fun m ↦ halfSymmPole_potential (m + 2))
  have hQmin : ∀ S ≥ 2, IsMinimalDenom (Complex.fejerFinset halfDisk S)
      (meromorphicPoleMap halfSymmPole halfSymmRes) c (Q₀ S) := fun S hS ↦ by
    dsimp only [Q₀]; split_ifs with hev
    · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hev
      exact isMinimalDenom_even_halfSymm (by omega) X_mem_degreeLE_one
        degreeLENorm_monomialInnerCore_zero_one_X
    · exact isMinimalDenom_minimalDenom _ _ c
  set E : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 8)
  have hE_notPole : ∀ μ ∈ E, μ ∉ Set.range halfSymmPole := fun μ hμ ⟨i, hi⟩ ↦ by
    have hn := hi ▸ one_le_norm_halfSymmPole i; have hle := mem_closedBall_zero_iff.mp hμ; linarith
  have hE_sub : E ⊆ halfDisk \ Set.range halfSymmPole := fun μ hμ ↦
    ⟨closedBall_subset_closedBall (by norm_num) hμ, hE_notPole μ hμ⟩
  have hE_pot : E ⊆ {μ : ℂ | Complex.exteriorGreenPotential halfDisk μ <
      Complex.exteriorGreenPotential halfDisk (halfSymmPole 1)} \ Set.range halfSymmPole :=
    fun μ hμ ↦ by
      refine ⟨?_, hE_notPole μ hμ⟩
      rw [Set.mem_ofPred_eq, Complex.exteriorGreenPotential_of_mem (hE_sub hμ).1,
        Complex.logCapacity_closedBall 0 (by norm_num), halfSymmPole_potential 1]
      norm_num
  have herr_even : ∀ m ≥ 2, ∃ μ ∈ E, (1 / 2 : ℝ) ≤
      ‖meromorphicPoleMap halfSymmPole halfSymmRes μ -
        rationalInterpolant (Complex.fejerFinset halfDisk (2 * m))
          (meromorphicPoleMap halfSymmPole halfSymmRes) (Q₀ (2 * m)) μ‖ := fun m hm ↦ by
    rw [show Q₀ (2 * m) = Polynomial.X from ite_eq_left (even_two_mul m)]
    exact error_X_even_halfSymm hm
  have hnot_unif : ¬ TendstoUniformlyOn
      (fun S μ ↦ rationalInterpolant (Complex.fejerFinset halfDisk S)
        (meromorphicPoleMap halfSymmPole halfSymmRes) (Q₀ S) μ)
      (meromorphicPoleMap halfSymmPole halfSymmRes) atTop E := fun hunif ↦ by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (1 / 2) (by norm_num))
    obtain ⟨μ, hμE, hge⟩ := herr_even (max N₀ 2) (le_max_right N₀ 2)
    have hlt := hN₀ (2 * max N₀ 2) (by omega) μ hμE
    rw [dist_eq_norm] at hlt; linarith
  refine ⟨halfSymmPole, halfSymmRes, Q₀, isAdmissibleCompactDomain_halfDisk,
    isNodalPotential_fejerFinset isAdmissibleCompactDomain_halfDisk, halfSymmPole_injective,
    halfSymmPole_norm_tendsto, hmono,
    by rw [sSup_exteriorGreenPotential_eq_logCapacity isAdmissibleCompactDomain_halfDisk,
         Complex.logCapacity_closedBall 0 (by norm_num), halfSymmPole_potential 1]; norm_num,
    by rw [halfSymmPole_potential 0, halfSymmPole_potential 1],
    by rw [halfSymmPole_potential 1, halfSymmPole_potential 2]; norm_num,
    fun _ _ _ hμ' ↦ fejerFinset_halfDisk_notMem_range_halfSymmPole hμ',
    pairwise_orthogonal_halfSymmRes, summable_norm_halfSymmRes_sq, summable_norm_halfSymmRes,
    lpBasis_ne_zero 0, lpBasis_ne_zero 1,
    linearIndependent_of_pairwise_orthogonal_ne_zero
      (fun _ _ hij ↦ pairwise_orthogonal_halfSymmRes (Fin.val_ne_of_ne hij))
      (fun j ↦ by fin_cases j; exact lpBasis_ne_zero 0),
    fun m hm ↦ isMinimalDenom_even_halfSymm hm (one_mem_degreeLE 1)
      (degreeLENorm_monomialInnerCore_zero_one_const 1),
    by rw [show (1 : ℂ[X]) = Polynomial.C 1 from rfl, minRootDist_C_eq_top],
    hQmin, isCompact_closedBall 0 (1 / 8), hE_sub, hE_pot, herr_even, hnot_unif⟩

end Discrepancy2

end Papers.arxiv_1905_12954
