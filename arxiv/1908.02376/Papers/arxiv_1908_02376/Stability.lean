module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahed Shahmoradi, Taewoo Lee, "Quantile
   Inverse Optimization: Improving Stability in Inverse Linear Programming", arXiv:1908.02376
   (v2), https://arxiv.org/abs/1908.02376, DOI: https://doi.org/10.1287/opre.2021.2143. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02376.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantile Inverse Optimization: Inverse and Forward Stability

Formalizes the inverse and forward stability results from Zahed Shahmoradi and Taewoo Lee,
*Quantile Inverse Optimization: Improving Stability in Inverse Linear Programming*
(`arXiv:1908.02376v2`, `DOI:10.1287/opre.2021.2143`):

1. **Boundedness guards and `IO_prev` equivalence (`L624`)**:
   `exists_qioCostSet_eq_empty_of_isBounded`, `exists_disjoint_qioCostSet_of_isBounded`,
   `qioCostSet_one_subset_ioPrevCostSet`, `exists_tau_qioCostSet_one_eq_ioPrevCostSet`,
   `ioPrevCostSet_subset_qioCostSet_of_le_one`, `exists_tau_qioCostSet_one_eq_and_subset`,
   `ioPrevOptCostSet_subset_ioPrevCostSet`.
2. **Inverse stability monotonicity (`prop:ISLB_Nondecreasing`)**: `invStabOfSet_anti_set`,
   `invStab_anti_of_subset`, `invStab_qioCostSet_anti_theta`,
   `invStab_qioCostSet_anti_theta_of_pos`.
3. **MQIO monotonicity (`prop:MQIO-FWStab`)**: `mqio_conicHull_mono`, `mqio_forwardStab_mono`,
   `mqio_inverseStab_mono`, `mqio_inverseStab_normalized_mono`,
   `mqio_inverseStab_qioCostSet_mono_of_pos`.
4. **Row sufficient condition (`lemma:Sufficient_condition`)**:
   `disjoint_qioCostSet_of_forall_row_not_mem`, `disjoint_qioCostSet_iff_forall_row_not_mem`.
5. **Exact IS `(12)` and Proposition 3 (`eq:Exact_IS`, `prop:IS_LB`)**: `minFacetDist`,
   `IsExactISFeasible`, `IsSigmaISFeasible`, `disjoint_qioCostSet_iff_exists_isExactISFeasible`,
   `isSigmaISFeasible_imp_disjoint`, `exists_isSigmaISFeasible_of_isBounded`, `invStab_le_*`,
   `sInf_exists_sigma_isSigmaISFeasible_eq_invStab`, `kthLargest`, `prop_IS_LB`, `prop_IS_LB_sup`.
6. **Forward stability bound and `ℓ = ∞` `2n`-LP identity (`lemma:FS_bound`, `L1448–1449`)**:
   `freeIneqOptSet_eq_iInter_facetSet`, `prop_FS_bound`, `prop_FS_bound_sup`,
   `forStabAt_top_eq_twoN_LPs`, `forStab_eq_iSup_forStabAt`, `forStab_top_eq_twoN_LPs`,
   `sup'_forStabAt_top_eq_twoN_LPs`.

## Main declarations

- `Papers.arxiv_1908_02376.exists_disjoint_qioCostSet_of_isBounded`,
  `Papers.arxiv_1908_02376.exists_tau_qioCostSet_one_eq_ioPrevCostSet`,
  `Papers.arxiv_1908_02376.invStab_qioCostSet_anti_theta`,
  `Papers.arxiv_1908_02376.invStab_qioCostSet_anti_theta_of_pos`,
  `Papers.arxiv_1908_02376.mqio_forwardStab_mono`,
  `Papers.arxiv_1908_02376.mqio_inverseStab_mono`,
  `Papers.arxiv_1908_02376.disjoint_qioCostSet_of_forall_row_not_mem`.
- `Papers.arxiv_1908_02376.minFacetDist`, `Papers.arxiv_1908_02376.IsExactISFeasible`,
  `Papers.arxiv_1908_02376.IsSigmaISFeasible`, `Papers.arxiv_1908_02376.kthLargest`,
  `Papers.arxiv_1908_02376.prop_IS_LB`, `Papers.arxiv_1908_02376.prop_IS_LB_sup`.
- `Papers.arxiv_1908_02376.prop_FS_bound`,
  `Papers.arxiv_1908_02376.forStabAt_top_eq_twoN_LPs`,
  `Papers.arxiv_1908_02376.forStab_top_eq_twoN_LPs`.

## Source correspondence

- `main.tex` (`arXiv:1908.02376v2`): `IO_prev` equivalence (`L624`), Proposition 1
  (`prop:ISLB_Nondecreasing`, `L626–628`, `L1635–1663`), Proposition 3 (`prop:IS_LB`,
  `L734–737`, `L1711–1770`), Proposition 5 (`prop:MQIO-FWStab`, `L762–768`, `L1791–1817`),
  Lemma 3 (`lemma:Sufficient_condition`, `L1399–1401`, `L1886–1891`), Eq. (12) (`eq:Exact_IS`,
  `L1405–1422`), Proposition 10 (`lemma:FS_bound`, `L1436–1439`, `L1897–1914`), and
  `ℓ = ∞` `2n`-LP identity (`L1448–1449`).

## Formalization notes

All stability results in this module match `main.tex` directly under standing boundedness,
row-normalization, and nonemptiness conventions (with `0 < θ₂` avoiding `ℝ`-valued
`sInf ∅ = 0` degeneration at `θ = 0` in Proposition 1).
-/

public section

namespace Papers.arxiv_1908_02376

open scoped Matrix
open LinearProgramming

/-! ### Boundedness guards and equivalence with `IO_prev` -/

section BoundednessGuards

private lemma norm_toLp_eq_zero_of_isEmpty {n : Type*} [Fintype n] [IsEmpty n]
    (p : ENNReal) (c : n → ℝ) : ‖WithLp.toLp p c‖ = 0 := by
  by_cases hp0 : p = 0
  · subst hp0; rw [PiLp.norm_eq_card]; simp
  · by_cases hpTop : p = ⊤
    · subst hpTop; rw [PiLp.norm_eq_ciSup]; simp
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
      rw [PiLp.norm_eq_sum hpos]; simp [Real.zero_rpow (inv_ne_zero hpos.ne')]

private lemma exists_bound_toLp_of_isBounded {m n : Type*} [Fintype n]
    (l : ENNReal) [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ}
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ freeIneqFeasibleSet A b, ‖WithLp.toLp l x‖ ≤ R := by
  have himg := (PiLp.lipschitzWith_toLp l (fun _ : n ↦ ℝ)).isBounded_image hbd
  obtain ⟨R, hR⟩ := himg.subset_closedBall (0 : PiLp l (fun _ : n ↦ ℝ))
  refine ⟨max R 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hxR := hR ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hxR
  exact hxR.trans (le_max_left _ _)

private lemma exists_sup_bound_of_isBounded {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ freeIneqFeasibleSet A b, ∀ j : n, |x j| ≤ R := by
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : n → ℝ)
  refine ⟨max R 0, le_max_right _ _, fun x hx j ↦ ?_⟩
  have hxR := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at hxR
  exact ((norm_le_pi_norm x j).trans hxR).trans (le_max_left _ _)

private lemma nonempty_of_qio_card {kIdx : Type*} [Fintype kIdx] [Nonempty kIdx]
    {θ : ℝ} (hθ : 0 < θ) {S : Finset kIdx}
    (hcard : θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ)) : S.Nonempty :=
  Finset.card_pos.mp (Nat.cast_pos.mp
    ((mul_pos hθ (Nat.cast_pos.mpr Fintype.card_pos)).trans_le hcard))

private lemma dualFeasible_single {m n : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (b : m → ℝ) (i : m) :
    IsFreeIneqDualFeasible A (A i) (Pi.single i (1 : ℝ)) ∧
      b ⬝ᵥ Pi.single i (1 : ℝ) = b i := by
  rw [isFreeIneqDualFeasible_iff]
  refine ⟨⟨?_, fun j ↦ ?_⟩, by simp [dotProduct_single]⟩
  · rw [Matrix.mulVec_single]; ext r; simp
  · by_cases hji : j = i <;> simp [hji]

/-- For any positive quantile level `0 < θ` over a nonempty dataset index type and a bounded
forward feasible polyhedron, shifting all points sufficiently far makes `qioCostSet` empty. -/
theorem exists_qioCostSet_eq_empty_of_isBounded {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] [Nonempty kIdx] (p l : ENNReal) [Fact (1 ≤ l)] (A : Matrix m n ℝ)
    (b : m → ℝ) (τ θ : ℝ) (hθ : 0 < θ)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    ∃ xtilde : kIdx → n → ℝ, qioCostSet p l A b xtilde τ θ = ∅ := by
  classical
  by_cases hn : Nonempty n
  · obtain ⟨j₀⟩ := hn
    obtain ⟨R, _, hR⟩ := exists_sup_bound_of_isBounded hbd
    let xtilde : kIdx → n → ℝ := fun _ j ↦ if j = j₀ then R + max τ 0 + 1 else 0
    refine ⟨xtilde, Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_⟩
    rw [mem_qioCostSet_iff] at hc
    obtain ⟨eps, y, S, hqio⟩ := hc
    rw [isQIOFeasible_iff] at hqio
    rcases hqio with ⟨_, hprimal, _, heps, hcard, _⟩
    obtain ⟨k, hk⟩ := nonempty_of_qio_card hθ hcard
    have hxj : (xtilde k - eps k) j₀ ≤ R :=
      (le_abs_self _).trans (hR _ (mem_freeIneqFeasibleSet_iff.mpr (hprimal k hk)) j₀)
    have hxt : xtilde k j₀ = R + max τ 0 + 1 := by simp [xtilde]
    have heps_j : max τ 0 + 1 ≤ eps k j₀ := by change xtilde k j₀ - eps k j₀ ≤ R at hxj; linarith
    have hle := PiLp.norm_apply_le (WithLp.toLp l (eps k)) j₀
    have hnorm : max τ 0 + 1 ≤ ‖WithLp.toLp l (eps k)‖ :=
      (heps_j.trans (le_abs_self _)).trans (by simpa [Real.norm_eq_abs] using hle)
    linarith [heps k hk, le_max_left τ 0]
  · rw [not_nonempty_iff] at hn
    refine ⟨fun _ _ ↦ 0, Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_⟩
    rw [mem_qioCostSet_iff] at hc
    obtain ⟨_, _, _, hqio⟩ := hc
    rw [isQIOFeasible_iff] at hqio
    have h1 := hqio.2.2.2.2.2
    rw [norm_toLp_eq_zero_of_isEmpty] at h1
    linarith

/-- Boundedness guard for `invStab`: under `0 < θ`, `[Nonempty kIdx]`, `[Fact (1 ≤ l)]`, and
bounded `freeIneqFeasibleSet A b`, there exists a shifted dataset `xtilde` making `qioCostSet`
disjoint from `qioCostSet ... xhat`. -/
theorem exists_disjoint_qioCostSet_of_isBounded {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] [Nonempty kIdx] (p l : ENNReal) [Fact (1 ≤ l)] (A : Matrix m n ℝ)
    (b : m → ℝ) (xhat : kIdx → n → ℝ) (τ θ : ℝ) (hθ : 0 < θ)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    ∃ xtilde : kIdx → n → ℝ,
      Disjoint (qioCostSet p l A b xhat τ θ) (qioCostSet p l A b xtilde τ θ) := by
  obtain ⟨xtilde, hemp⟩ :=
    exists_qioCostSet_eq_empty_of_isBounded (kIdx := kIdx) p l A b τ θ hθ hbd
  exact ⟨xtilde, hemp ▸ disjoint_bot_right⟩

/-- For `θ = 1` and any threshold `τ`, `qioCostSet p l A b xhat τ 1 ⊆ ioPrevCostSet p A b xhat`.
-/
theorem qioCostSet_one_subset_ioPrevCostSet {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ)
    (xhat : kIdx → n → ℝ) (τ : ℝ) :
    qioCostSet p l A b xhat τ 1 ⊆ ioPrevCostSet p A b xhat := by
  intro c hc
  rw [mem_qioCostSet_iff] at hc
  obtain ⟨eps, y, S, hqio⟩ := hc
  rw [isQIOFeasible_iff] at hqio
  rcases hqio with ⟨hy, hprimal, hdual, _, hcard, hnorm⟩
  rw [one_mul] at hcard
  have hSuniv : S = Finset.univ :=
    Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (Nat.cast_le.mp hcard))
  rw [mem_ioPrevCostSet_iff]
  refine ⟨eps, y, ?_⟩
  rw [isIOPrevFeasible_iff]
  exact ⟨hy, fun k ↦ hprimal k (by simp [hSuniv]), fun k ↦ hdual k (by simp [hSuniv]), hnorm⟩

/-- Equivalence with `IO_prev` (`L624`): when `freeIneqFeasibleSet A b` is bounded and `1 ≤ l`,
there exists `τ ≥ 0` such that `qioCostSet p l A b xhat τ 1 = ioPrevCostSet p A b xhat`. -/
theorem exists_tau_qioCostSet_one_eq_ioPrevCostSet {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] (p l : ENNReal) [Fact (1 ≤ l)] (A : Matrix m n ℝ)
    (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    ∃ τ : ℝ, 0 ≤ τ ∧ qioCostSet p l A b xhat τ 1 = ioPrevCostSet p A b xhat := by
  obtain ⟨R, hR0, hR⟩ := exists_bound_toLp_of_isBounded l hbd
  let τ : ℝ := (∑ k : kIdx, ‖WithLp.toLp l (xhat k)‖) + R
  refine ⟨τ, add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hR0,
    Set.Subset.antisymm (qioCostSet_one_subset_ioPrevCostSet p l A b xhat τ) ?_⟩
  intro c hc
  rw [mem_ioPrevCostSet_iff] at hc
  obtain ⟨eps, y, hprev⟩ := hc
  rw [isIOPrevFeasible_iff] at hprev
  rcases hprev with ⟨hy, hprimal, hdual, hnorm⟩
  rw [mem_qioCostSet_iff]
  refine ⟨eps, y, Finset.univ, ?_⟩
  rw [isQIOFeasible_iff]
  refine ⟨hy, fun k _ ↦ hprimal k, fun k _ ↦ hdual k, fun k _ ↦ ?_, by simp, hnorm⟩
  have hRx := hR (xhat k - eps k) (mem_freeIneqFeasibleSet_iff.mpr (hprimal k))
  have hsub :
      WithLp.toLp l (eps k) = WithLp.toLp l (xhat k) - WithLp.toLp l (xhat k - eps k) := by
    ext j; simp
  have htri :
      ‖WithLp.toLp l (eps k)‖ ≤
        ‖WithLp.toLp l (xhat k)‖ + ‖WithLp.toLp l (xhat k - eps k)‖ :=
    hsub ▸ norm_sub_le _ _
  have hsum : ‖WithLp.toLp l (xhat k)‖ ≤ ∑ k' : kIdx, ‖WithLp.toLp l (xhat k')‖ :=
    Finset.single_le_sum (fun x _ ↦ norm_nonneg (WithLp.toLp l (xhat x))) (Finset.mem_univ k)
  exact htri.trans (add_le_add hsum hRx)

/-- Given `τ` with `ioPrevCostSet p A b xhat ⊆ qioCostSet p l A b xhat τ 1`, decreasing `θ ≤ 1`
preserves containment of `ioPrevCostSet`. -/
theorem ioPrevCostSet_subset_qioCostSet_of_le_one {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ)
    (xhat : kIdx → n → ℝ) {τ θ : ℝ}
    (hsub : ioPrevCostSet p A b xhat ⊆ qioCostSet p l A b xhat τ 1) (hθ : θ ≤ 1) :
    ioPrevCostSet p A b xhat ⊆ qioCostSet p l A b xhat τ θ :=
  hsub.trans (qioCostSet_mono p l A b xhat le_rfl hθ)

/-- Combined `IO_prev` equivalence and quantile expansion (`L624`). -/
theorem exists_tau_qioCostSet_one_eq_and_subset {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] (p l : ENNReal) [Fact (1 ≤ l)] (A : Matrix m n ℝ)
    (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    ∃ τ : ℝ, 0 ≤ τ ∧ qioCostSet p l A b xhat τ 1 = ioPrevCostSet p A b xhat ∧
      ∀ θ ≤ 1, ioPrevCostSet p A b xhat ⊆ qioCostSet p l A b xhat τ θ := by
  obtain ⟨τ, hτ0, hEq⟩ := exists_tau_qioCostSet_one_eq_ioPrevCostSet p l A b xhat hbd
  exact ⟨τ, hτ0, hEq, fun _ hθ ↦ ioPrevCostSet_subset_qioCostSet_of_le_one p l A b xhat
    hEq.symm.subset hθ⟩

/-- Every optimal cost vector for `IO_prev` belongs to `ioPrevCostSet`. -/
theorem ioPrevOptCostSet_subset_ioPrevCostSet {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ)
    (xhat : kIdx → n → ℝ) :
    ioPrevOptCostSet p l A b xhat ⊆ ioPrevCostSet p A b xhat := by
  intro c hc
  rw [mem_ioPrevOptCostSet_iff] at hc
  obtain ⟨eps, y, hopt⟩ := hc
  rw [isIOPrevOptimal_iff] at hopt
  rw [mem_ioPrevCostSet_iff]
  exact ⟨eps, y, hopt.1⟩

end BoundednessGuards

/-! ### Proposition 1: Inverse stability is non-decreasing as `θ` decreases -/

section InverseStabilityMonotonicity

/-- Monotonicity of `invStabOfSet` in the candidate cost set. -/
theorem invStabOfSet_anti_set {n kIdx : Type*}
    {d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ}
    {C₁ C₂ : Set (n → ℝ)} {M : (kIdx → n → ℝ) → Set (n → ℝ)} {xhat : kIdx → n → ℝ}
    (hC : C₁ ⊆ C₂) (hd : ∀ xtilde, 0 ≤ d xhat xtilde)
    (hne : {xtilde | Disjoint C₂ (M xtilde)}.Nonempty) :
    invStabOfSet d C₁ M xhat ≤ invStabOfSet d C₂ M xhat := by
  rw [invStabOfSet_def, invStabOfSet_def]
  have hsub : d xhat '' {xtilde | Disjoint C₂ (M xtilde)} ⊆
      d xhat '' {xtilde | Disjoint C₁ (M xtilde)} :=
    Set.image_mono fun _ hx ↦ hx.mono_left hC
  have hbdd : BddBelow (d xhat '' {xtilde | Disjoint C₁ (M xtilde)}) :=
    ⟨0, by rintro _ ⟨xtilde, _, rfl⟩; exact hd xtilde⟩
  exact csInf_le_csInf hbdd (hne.image (d xhat)) hsub

/-- General monotonicity of `invStab` under pointwise inclusion of cost-set maps. -/
theorem invStab_anti_of_subset {n kIdx : Type*}
    {d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ}
    {M₁ M₂ : (kIdx → n → ℝ) → Set (n → ℝ)} {xhat : kIdx → n → ℝ}
    (hM : ∀ X, M₁ X ⊆ M₂ X) (hd : ∀ xtilde, 0 ≤ d xhat xtilde)
    (hne : {xtilde | Disjoint (M₂ xhat) (M₂ xtilde)}.Nonempty) :
    invStab d M₁ xhat ≤ invStab d M₂ xhat := by
  rw [invStab_def, invStab_def, invStabOfSet_def, invStabOfSet_def]
  have hsub : d xhat '' {xtilde | Disjoint (M₂ xhat) (M₂ xtilde)} ⊆
      d xhat '' {xtilde | Disjoint (M₁ xhat) (M₁ xtilde)} :=
    Set.image_mono fun _ hx ↦ hx.mono (hM xhat) (hM _)
  have hbdd : BddBelow (d xhat '' {xtilde | Disjoint (M₁ xhat) (M₁ xtilde)}) :=
    ⟨0, by rintro _ ⟨xtilde, _, rfl⟩; exact hd xtilde⟩
  exact csInf_le_csInf hbdd (hne.image (d xhat)) hsub

/-- **Proposition 1 (`prop:ISLB_Nondecreasing`, `L626–628`)**: given `θ₂ ≤ θ₁`, nonnegative
dataset distance `d`, and a disjoint witness at `θ₂`, the inverse stability measure for
`qioCostSet` at `θ₁` is at most that at `θ₂`. -/
theorem invStab_qioCostSet_anti_theta {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ)
    (xhat : kIdx → n → ℝ) (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ)
    (τ θ₁ θ₂ : ℝ) (hθ : θ₂ ≤ θ₁) (hd : ∀ xtilde, 0 ≤ d xhat xtilde)
    (hne : {xtilde : kIdx → n → ℝ | Disjoint (qioCostSet p l A b xhat τ θ₂)
      (qioCostSet p l A b xtilde τ θ₂)}.Nonempty) :
    invStab d (fun X ↦ qioCostSet p l A b X τ θ₁) xhat ≤
      invStab d (fun X ↦ qioCostSet p l A b X τ θ₂) xhat :=
  invStab_anti_of_subset
    (M₁ := fun X ↦ qioCostSet p l A b X τ θ₁)
    (M₂ := fun X ↦ qioCostSet p l A b X τ θ₂)
    (fun X ↦ qioCostSet_mono p l A b X le_rfl hθ) hd hne

/-- Corollary of Proposition 1 (`prop:ISLB_Nondecreasing`) deriving nonemptiness of disjoint shifts
from `0 < θ₂`, `[Nonempty kIdx]`, `[Fact (1 ≤ l)]`, and bounded `freeIneqFeasibleSet A b`. -/
theorem invStab_qioCostSet_anti_theta_of_pos {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] [Nonempty kIdx] (p l : ENNReal) [Fact (1 ≤ l)] (A : Matrix m n ℝ)
    (b : m → ℝ) (xhat : kIdx → n → ℝ) (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ)
    (τ θ₁ θ₂ : ℝ) (hθpos : 0 < θ₂) (hθ : θ₂ ≤ θ₁)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hd : ∀ xtilde, 0 ≤ d xhat xtilde) :
    invStab d (fun X ↦ qioCostSet p l A b X τ θ₁) xhat ≤
      invStab d (fun X ↦ qioCostSet p l A b X τ θ₂) xhat :=
  invStab_qioCostSet_anti_theta p l A b xhat d τ θ₁ θ₂ hθ hd
    (exists_disjoint_qioCostSet_of_isBounded p l A b xhat τ θ₂ hθpos hbd)

end InverseStabilityMonotonicity

/-! ### Proposition 5: Monotonicity of forward and inverse stability in `MQIO` -/

section MQIOStabilityMonotonicity

/-- If `(vbar, ubar, epsbar)` is feasible for `eq:IO_mip` and `∀ i, vtilde i ≤ vbar i`, then
`conicHullOfSet A {i | vtilde i = 1} ⊆ conicHullOfSet A {i | vbar i = 1}` (strengthening
Proposition 5 by requiring only binarity of `vbar`). -/
theorem mqio_conicHull_mono {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {vbar vtilde : m → ℝ} {ubar : kIdx → ℝ} {epsbar : kIdx → n → ℝ}
    (hbar : IsIOMipFeasible l A b xhat τ θ M1 M2 vbar ubar epsbar)
    (hv : ∀ i, vtilde i ≤ vbar i) :
    conicHullOfSet A {i | vtilde i = 1} ⊆ conicHullOfSet A {i | vbar i = 1} := by
  rw [isIOMipFeasible_iff] at hbar
  refine conicHullOfSet_mono A fun i hi ↦ ?_
  have hbin := (Optimization.isBinary_iff _).mp (hbar.1 i)
  have hle : (1 : ℝ) ≤ vbar i := hi ▸ hv i
  rcases hbin with h0 | h1
  · linarith
  · exact h1

/-- **Proposition 5(i) (`prop:MQIO-FWStab`, `L762–765`)**: if `vtilde ≤ vbar`, then `Ctilde ⊆ Cbar`
and every `ctilde ∈ Ctilde` admits `cbar ∈ Cbar` with at least as small `forStabAt` and `forStab`.
-/
theorem mqio_forwardStab_mono {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {vbar vtilde : m → ℝ} {ubar : kIdx → ℝ} {epsbar : kIdx → n → ℝ}
    (hbar : IsIOMipFeasible l A b xhat τ θ M1 M2 vbar ubar epsbar)
    (hv : ∀ i, vtilde i ≤ vbar i) :
    conicHullOfSet A {i | vtilde i = 1} ⊆ conicHullOfSet A {i | vbar i = 1} ∧
      ∀ ctilde ∈ conicHullOfSet A {i | vtilde i = 1},
        ∃ cbar ∈ conicHullOfSet A {i | vbar i = 1},
          (∀ k, forStabAt l A b xhat cbar k ≤ forStabAt l A b xhat ctilde k) ∧
            forStab l A b xhat cbar ≤ forStab l A b xhat ctilde := by
  have hsub := mqio_conicHull_mono hbar hv
  exact ⟨hsub, fun ctilde hct ↦ ⟨ctilde, hsub hct, fun _ ↦ le_rfl, le_rfl⟩⟩

/-- **Proposition 5(ii) (`prop:MQIO-FWStab`, `L766`)**: if `vtilde ≤ vbar`, then `Cbar` has at
least as large `invStabOfSet` as `Ctilde` for any cost-set map `M` admitting a disjoint shift
relative to `Cbar`. -/
theorem mqio_inverseStab_mono {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {vbar vtilde : m → ℝ} {ubar : kIdx → ℝ} {epsbar : kIdx → n → ℝ}
    (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ) (M : (kIdx → n → ℝ) → Set (n → ℝ))
    (hbar : IsIOMipFeasible l A b xhat τ θ M1 M2 vbar ubar epsbar)
    (hv : ∀ i, vtilde i ≤ vbar i) (hd : ∀ xtilde, 0 ≤ d xhat xtilde)
    (hne : {xtilde | Disjoint (conicHullOfSet A {i | vbar i = 1}) (M xtilde)}.Nonempty) :
    invStabOfSet d (conicHullOfSet A {i | vtilde i = 1}) M xhat ≤
      invStabOfSet d (conicHullOfSet A {i | vbar i = 1}) M xhat :=
  invStabOfSet_anti_set (mqio_conicHull_mono hbar hv) hd hne

/-- Normalized version of Proposition 5(ii) (`prop:MQIO-FWStab`): intersecting each conic hull
with `{c | ‖WithLp.toLp p c‖ = 1}` preserves the inverse stability inequality. -/
theorem mqio_inverseStab_normalized_mono {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    (p : ENNReal) {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {vbar vtilde : m → ℝ} {ubar : kIdx → ℝ} {epsbar : kIdx → n → ℝ}
    (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ) (M : (kIdx → n → ℝ) → Set (n → ℝ))
    (hbar : IsIOMipFeasible l A b xhat τ θ M1 M2 vbar ubar epsbar)
    (hv : ∀ i, vtilde i ≤ vbar i) (hd : ∀ xtilde, 0 ≤ d xhat xtilde)
    (hne :
      {xtilde | Disjoint
        (conicHullOfSet A {i | vbar i = 1} ∩ {c | ‖WithLp.toLp p c‖ = 1})
        (M xtilde)}.Nonempty) :
    invStabOfSet d (conicHullOfSet A {i | vtilde i = 1} ∩ {c | ‖WithLp.toLp p c‖ = 1}) M xhat ≤
      invStabOfSet d
        (conicHullOfSet A {i | vbar i = 1} ∩ {c | ‖WithLp.toLp p c‖ = 1}) M xhat :=
  invStabOfSet_anti_set (Set.inter_subset_inter_left _ (mqio_conicHull_mono hbar hv)) hd hne

/-- Proposition 5(ii) instantiated on `qioCostSet`, discharging disjoint-shift nonemptiness from
`0 < θ`, `[Nonempty kIdx]`, `[Fact (1 ≤ l)]`, and bounded `freeIneqFeasibleSet A b`. -/
theorem mqio_inverseStab_qioCostSet_mono_of_pos {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] [Nonempty kIdx] (p l : ENNReal) [Fact (1 ≤ l)] {A : Matrix m n ℝ}
    {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ M1 M2 : ℝ} {vbar vtilde : m → ℝ}
    {ubar : kIdx → ℝ} {epsbar : kIdx → n → ℝ}
    (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ)
    (hθ : 0 < θ) (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hbar : IsIOMipFeasible l A b xhat τ θ M1 M2 vbar ubar epsbar)
    (hv : ∀ i, vtilde i ≤ vbar i) (hd : ∀ xtilde, 0 ≤ d xhat xtilde) :
    invStabOfSet d (conicHullOfSet A {i | vtilde i = 1})
        (fun X ↦ qioCostSet p l A b X τ θ) xhat ≤
      invStabOfSet d (conicHullOfSet A {i | vbar i = 1})
        (fun X ↦ qioCostSet p l A b X τ θ) xhat ∧
    invStabOfSet d (conicHullOfSet A {i | vtilde i = 1} ∩ {c | ‖WithLp.toLp p c‖ = 1})
        (fun X ↦ qioCostSet p l A b X τ θ) xhat ≤
      invStabOfSet d (conicHullOfSet A {i | vbar i = 1} ∩ {c | ‖WithLp.toLp p c‖ = 1})
        (fun X ↦ qioCostSet p l A b X τ θ) xhat := by
  obtain ⟨xtilde, hemp⟩ :=
    exists_qioCostSet_eq_empty_of_isBounded (kIdx := kIdx) p l A b τ θ hθ hbd
  refine ⟨mqio_inverseStab_mono d (fun X ↦ qioCostSet p l A b X τ θ) hbar hv hd ⟨xtilde, ?_⟩,
    mqio_inverseStab_normalized_mono p d (fun X ↦ qioCostSet p l A b X τ θ) hbar hv hd
      ⟨xtilde, ?_⟩⟩
  · dsimp; rw [hemp]; exact disjoint_bot_right
  · dsimp; rw [hemp]; exact disjoint_bot_right

end MQIOStabilityMonotonicity

/-! ### Lemma 3: Row sufficient condition for disjointness -/

section SufficientDisjointness

private lemma row_mem_qioCostSet_of_active_dual {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ}
    {x : kIdx → n → ℝ} {τ θ : ℝ} {c : n → ℝ} {eps : kIdx → n → ℝ} {y : m → ℝ}
    {S : Finset kIdx} {i₀ : m}
    (hnormA : IsNormalizedRows p A) (hy : IsFreeIneqDualFeasible A c y)
    (hprimal : ∀ k ∈ S, IsFreeIneqPrimalFeasible A b (x k - eps k))
    (hdual : ∀ k ∈ S, c ⬝ᵥ (x k - eps k) = b ⬝ᵥ y)
    (heps : ∀ k ∈ S, ‖WithLp.toLp l (eps k)‖ ≤ τ)
    (hcard : θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ)) (hi₀ : 0 < y i₀) :
    A i₀ ∈ qioCostSet p l A b x τ θ := by
  classical
  obtain ⟨hy₀_dual, hby₀⟩ := dualFeasible_single A b i₀
  rw [mem_qioCostSet_iff]
  refine ⟨eps, Pi.single i₀ (1 : ℝ), S, ?_⟩
  rw [isQIOFeasible_iff]
  refine ⟨hy₀_dual, hprimal, fun k hk ↦ ?_, heps, hcard, (isNormalizedRows_iff.mp hnormA) i₀⟩
  have hcs := (freeIneq_complementary_slackness_iff (hprimal k hk) hy).mp (hdual k hk) i₀
  have hact : (A *ᵥ (x k - eps k)) i₀ = b i₀ := by
    have hzero := (mul_eq_zero.mp hcs).resolve_right hi₀.ne'
    linarith
  exact show A i₀ ⬝ᵥ (x k - eps k) = b ⬝ᵥ Pi.single i₀ (1 : ℝ) from hact.trans hby₀.symm

private lemma row_mem_qioCostSet_of_empty_S {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] {p l : ENNReal} {A : Matrix m n ℝ} (b : m → ℝ)
    (x : kIdx → n → ℝ) (τ θ : ℝ) (i₀ : m)
    (hnormA : IsNormalizedRows p A)
    (hcard : θ * (Fintype.card kIdx : ℝ) ≤ ((∅ : Finset kIdx).card : ℝ)) :
    A i₀ ∈ qioCostSet p l A b x τ θ := by
  classical
  obtain ⟨hy₀_dual, _⟩ := dualFeasible_single A b i₀
  rw [mem_qioCostSet_iff]
  refine ⟨fun _ _ ↦ 0, Pi.single i₀ (1 : ℝ), ∅, ?_⟩
  rw [isQIOFeasible_iff]
  exact ⟨hy₀_dual, fun _ hk ↦ False.elim (Finset.notMem_empty _ hk),
    fun _ hk ↦ False.elim (Finset.notMem_empty _ hk),
    fun _ hk ↦ False.elim (Finset.notMem_empty _ hk), hcard, (isNormalizedRows_iff.mp hnormA) i₀⟩

/-- **Lemma 3 (`lemma:Sufficient_condition`, `L1399–1401`)**: under `1 ≤ p` and `ℓ_p`-normalized
rows `A i`, if no row `A i` feasible for `QIO(xhat, τ, θ)` remains feasible for
`QIO(xtilde, τ, θ)`, then `qioCostSet` for `xhat` and `xtilde` are disjoint. Proved directly via
LP weak duality and complementary slackness (including empty-`S` edge cases). -/
theorem disjoint_qioCostSet_of_forall_row_not_mem {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)] {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat xtilde : kIdx → n → ℝ} {τ θ : ℝ} (hnormA : IsNormalizedRows p A)
    (hrows : ∀ i : m, A i ∈ qioCostSet p l A b xhat τ θ →
      A i ∉ qioCostSet p l A b xtilde τ θ) :
    Disjoint (qioCostSet p l A b xhat τ θ) (qioCostSet p l A b xtilde τ θ) := by
  rw [Set.disjoint_left]
  intro c hchat hctilde
  rw [mem_qioCostSet_iff] at hchat hctilde
  obtain ⟨epshat, yhat, Shat, hqhat⟩ := hchat
  obtain ⟨epstilde, ytilde, Stilde, hqtilde⟩ := hctilde
  rw [isQIOFeasible_iff] at hqhat hqtilde
  rcases hqhat with ⟨hyhat, hphat, hdhat, hehat, hcardhat, hnormc⟩
  rcases hqtilde with ⟨hytilde, hptilde, hdtilde, hetilde, hcardtilde, _⟩
  have hcne : c ≠ 0 := by
    intro hc0
    have h0 : ‖WithLp.toLp p c‖ = 0 := by
      have : WithLp.toLp p c = 0 := by ext j; simp [hc0]
      rw [this, norm_zero]
    linarith
  have hyhat_ne : yhat ≠ 0 := fun hy0 ↦
    hcne (by rw [← hyhat.transpose_mulVec_eq, hy0, Matrix.mulVec_zero])
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : m, 0 < yhat i₀ := by
    by_contra hnone
    push Not at hnone
    exact hyhat_ne (funext fun i ↦ le_antisymm (hnone i) (hyhat.nonneg i))
  by_cases hSem_hat : Shat = ∅
  · subst hSem_hat
    exact hrows i₀ (row_mem_qioCostSet_of_empty_S b xhat τ θ i₀ hnormA hcardhat)
      (row_mem_qioCostSet_of_empty_S b xtilde τ θ i₀ hnormA hcardhat)
  · by_cases hSem_tilde : Stilde = ∅
    · subst hSem_tilde
      exact hrows i₀ (row_mem_qioCostSet_of_empty_S b xhat τ θ i₀ hnormA hcardtilde)
        (row_mem_qioCostSet_of_empty_S b xtilde τ θ i₀ hnormA hcardtilde)
    · obtain ⟨k₁, hk₁⟩ := Finset.nonempty_iff_ne_empty.mpr hSem_hat
      obtain ⟨k₂, hk₂⟩ := Finset.nonempty_iff_ne_empty.mpr hSem_tilde
      have hle1 : b ⬝ᵥ ytilde ≤ b ⬝ᵥ yhat :=
        (freeIneq_weak_duality (hphat k₁ hk₁) hytilde).trans_eq (hdhat k₁ hk₁)
      have hle2 : b ⬝ᵥ yhat ≤ b ⬝ᵥ ytilde :=
        (freeIneq_weak_duality (hptilde k₂ hk₂) hyhat).trans_eq (hdtilde k₂ hk₂)
      have hby_eq : b ⬝ᵥ yhat = b ⬝ᵥ ytilde := le_antisymm hle2 hle1
      exact hrows i₀
        (row_mem_qioCostSet_of_active_dual hnormA hyhat hphat hdhat hehat hcardhat hi₀)
        (row_mem_qioCostSet_of_active_dual hnormA hyhat hptilde
          (fun k hk ↦ (hdtilde k hk).trans hby_eq.symm) hetilde hcardtilde hi₀)

/-- Equivalence form of Lemma 3 (`lemma:Sufficient_condition`). -/
theorem disjoint_qioCostSet_iff_forall_row_not_mem {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)] {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat xtilde : kIdx → n → ℝ} {τ θ : ℝ} (hnormA : IsNormalizedRows p A) :
    Disjoint (qioCostSet p l A b xhat τ θ) (qioCostSet p l A b xtilde τ θ) ↔
      ∀ i : m, A i ∈ qioCostSet p l A b xhat τ θ → A i ∉ qioCostSet p l A b xtilde τ θ :=
  ⟨fun hdisj _ hi ↦ Set.disjoint_left.mp hdisj hi,
    disjoint_qioCostSet_of_forall_row_not_mem hnormA⟩

end SufficientDisjointness

/-! ### Exact IS formulation `(12)` and Proposition 3 (`prop:IS_LB`) -/

section ExactISAndLowerBound

/-- Minimum `ℓ_l`-distance `d^*_{ik} = D^i(x)` from `x` to the active facet `facetSet A b i`. -/
noncomputable def minFacetDist {m n : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (i : m) : ℝ :=
  sInf ((fun z : n → ℝ ↦ ‖WithLp.toLp l (x - z)‖) '' facetSet A b i)

lemma minFacetDist_def {m n : Type*} [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (i : m) :
    minFacetDist l A b x i =
      sInf ((fun z : n → ℝ ↦ ‖WithLp.toLp l (x - z)‖) '' facetSet A b i) := by rfl

/-- `minFacetDist` is always nonnegative for `1 ≤ l`. -/
theorem minFacetDist_nonneg {m n : Type*} [Fintype n]
    (l : ENNReal) [Fact (1 ≤ l)] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (i : m) :
    0 ≤ minFacetDist l A b x i := by
  rw [minFacetDist_def]
  rcases Set.eq_empty_or_nonempty (facetSet A b i) with h | h
  · simp [h]
  · exact le_csInf (h.image _) fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ norm_nonneg _

/-- `minFacetDist` is bounded above by the `ℓ_l`-distance to any point `z ∈ facetSet A b i`. -/
theorem minFacetDist_le_norm {m n : Type*} [Fintype n]
    {l : ENNReal} [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ} {x z : n → ℝ} {i : m}
    (hz : z ∈ facetSet A b i) :
    minFacetDist l A b x i ≤ ‖WithLp.toLp l (x - z)‖ := by
  rw [minFacetDist_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨z, hz, rfl⟩

/-- Under feasibility and non-redundancy, every facet `facetSet A b i` is nonempty. -/
theorem nonempty_facetSet_of_isNonredundant {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (freeIneqFeasibleSet A b).Nonempty) (hnr : IsNonredundantConstraints A b) (i : m) :
    (facetSet A b i).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x₁, hx₁_other, hx₁_lt⟩ := (isNonredundantConstraints_iff.mp hnr) i
  have hx₀_ge : b i ≤ (A *ᵥ x₀) i := (mem_freeIneqFeasibleSet_iff.mp hx₀).le_mulVec i
  have hden : 0 < (A *ᵥ x₀) i - (A *ᵥ x₁) i := by linarith
  let t : ℝ := (b i - (A *ᵥ x₁) i) / ((A *ᵥ x₀) i - (A *ᵥ x₁) i)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  refine ⟨t • x₀ + (1 - t) • x₁, ?_⟩
  rw [mem_facetSet_iff, isFreeIneqPrimalFeasible_iff]
  have hmul : ∀ j, (A *ᵥ (t • x₀ + (1 - t) • x₁)) j =
      t * (A *ᵥ x₀) j + (1 - t) * (A *ᵥ x₁) j := fun j ↦ by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hdiv : t * ((A *ᵥ x₀) i - (A *ᵥ x₁) i) = b i - (A *ᵥ x₁) i := div_mul_cancel₀ _ hden.ne'
  refine ⟨fun j ↦ ?_, by rw [hmul i]; linarith⟩
  rw [hmul j]
  by_cases hij : j = i
  · subst hij; linarith
  · have hj0 : b j ≤ (A *ᵥ x₀) j := (mem_freeIneqFeasibleSet_iff.mp hx₀).le_mulVec j
    have hj1 : b j ≤ (A *ᵥ x₁) j := hx₁_other j hij
    nlinarith

/-- When `freeIneqFeasibleSet A b` is bounded, every active facet `facetSet A b i` is compact. -/
theorem isCompact_facetSet_of_isBounded {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) (i : m) :
    IsCompact (facetSet A b i) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_facetSet A b i)
    (hbd.subset (facetSet_subset_freeIneqFeasibleSet A b i))

/-- On a nonempty bounded facet `facetSet A b i`, `minFacetDist l A b x i` is attained at some
`z ∈ facetSet A b i`. -/
theorem exists_mem_facetSet_eq_minFacetDist {m n : Type*} [Fintype n]
    {l : ENNReal} [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} {i : m}
    (hne : (facetSet A b i).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    ∃ z ∈ facetSet A b i, ‖WithLp.toLp l (x - z)‖ = minFacetDist l A b x i := by
  have hcomp := isCompact_facetSet_of_isBounded hbd i
  have hcont : Continuous fun z : n → ℝ ↦ ‖WithLp.toLp l (x - z)‖ :=
    ((PiLp.lipschitzWith_toLp l (fun _ : n ↦ ℝ)).continuous.comp
      (continuous_const.sub continuous_id)).norm
  obtain ⟨z, hz, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨z, hz, le_antisymm ?_ (minFacetDist_le_norm hz)⟩
  rw [minFacetDist_def]
  exact le_csInf (hne.image _) fun _ ⟨_, hz', hEq⟩ ↦ hEq ▸ hmin hz'

/-- Triangle-inequality 1-Lipschitz bound for `minFacetDist` on a nonempty facet (requiring no
division by `d^*_{ik}`). -/
theorem minFacetDist_sub_le {m n : Type*} [Fintype n]
    {l : ENNReal} [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ}
    {xtilde xhat : n → ℝ} {i : m} (hne : (facetSet A b i).Nonempty) :
    minFacetDist l A b xtilde i - minFacetDist l A b xhat i ≤
      ‖WithLp.toLp l (xhat - xtilde)‖ := by
  have hle : minFacetDist l A b xtilde i - ‖WithLp.toLp l (xhat - xtilde)‖ ≤
      minFacetDist l A b xhat i := by
    nth_rw 2 [minFacetDist_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 := minFacetDist_le_norm (l := l) (x := xtilde) hz
    have hsub : WithLp.toLp l (xtilde - z) =
        WithLp.toLp l (xhat - z) - WithLp.toLp l (xhat - xtilde) := by ext j; simp
    have h2 := hsub ▸ norm_sub_le (WithLp.toLp l (xhat - z)) (WithLp.toLp l (xhat - xtilde))
    linarith
  linarith

/-- Exact inverse stability feasibility predicate (`eq:Exact_IS` with strict inequality `> τ` from
`L1415–1421`). -/
def IsExactISFeasible {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ : ℝ) (xtilde : kIdx → n → ℝ) (S : m → Finset kIdx) : Prop :=
  ∀ i, A i ∈ qioCostSet p l A b xhat τ θ →
    (∀ k ∈ S i, τ < minFacetDist l A b (xtilde k) i) ∧
    Nat.floor ((1 - θ) * (Fintype.card kIdx : ℝ)) + 1 ≤ (S i).card

lemma isExactISFeasible_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ : ℝ) (xtilde : kIdx → n → ℝ) (S : m → Finset kIdx) :
    IsExactISFeasible p l A b xhat τ θ xtilde S =
      (∀ i, A i ∈ qioCostSet p l A b xhat τ θ →
        (∀ k ∈ S i, τ < minFacetDist l A b (xtilde k) i) ∧
        Nat.floor ((1 - θ) * (Fintype.card kIdx : ℝ)) + 1 ≤ (S i).card) := by rfl

@[simp]
lemma isExactISFeasible_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ : ℝ} {xtilde : kIdx → n → ℝ} {S : m → Finset kIdx} :
    IsExactISFeasible p l A b xhat τ θ xtilde S ↔
      ∀ i, A i ∈ qioCostSet p l A b xhat τ θ →
        (∀ k ∈ S i, τ < minFacetDist l A b (xtilde k) i) ∧
        Nat.floor ((1 - θ) * (Fintype.card kIdx : ℝ)) + 1 ≤ (S i).card := by rfl

/-- Exact inverse stability formulation `(12)` (`eq:Exact_IS`, `L1405–1419`) with margin `σ`. -/
def IsSigmaISFeasible {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ σ : ℝ) (xtilde : kIdx → n → ℝ) (S : m → Finset kIdx) : Prop :=
  ∀ i, A i ∈ qioCostSet p l A b xhat τ θ →
    (∀ k ∈ S i, τ + σ ≤ minFacetDist l A b (xtilde k) i) ∧
    Nat.floor ((1 - θ) * (Fintype.card kIdx : ℝ)) + 1 ≤ (S i).card

lemma isSigmaISFeasible_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (p l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ)
    (τ θ σ : ℝ) (xtilde : kIdx → n → ℝ) (S : m → Finset kIdx) :
    IsSigmaISFeasible p l A b xhat τ θ σ xtilde S =
      (∀ i, A i ∈ qioCostSet p l A b xhat τ θ →
        (∀ k ∈ S i, τ + σ ≤ minFacetDist l A b (xtilde k) i) ∧
        Nat.floor ((1 - θ) * (Fintype.card kIdx : ℝ)) + 1 ≤ (S i).card) := by rfl

@[simp]
lemma isSigmaISFeasible_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ σ : ℝ} {xtilde : kIdx → n → ℝ} {S : m → Finset kIdx} :
    IsSigmaISFeasible p l A b xhat τ θ σ xtilde S ↔
      ∀ i, A i ∈ qioCostSet p l A b xhat τ θ →
        (∀ k ∈ S i, τ + σ ≤ minFacetDist l A b (xtilde k) i) ∧
        Nat.floor ((1 - θ) * (Fintype.card kIdx : ℝ)) + 1 ≤ (S i).card := by rfl

private lemma row_not_mem_qioCostSet_imp_card_out {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ}
    {xtilde : kIdx → n → ℝ} {τ θ : ℝ} {i : m}
    (hnormA : IsNormalizedRows p A) (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hnef : (facetSet A b i).Nonempty) (hθ : θ ≤ 1)
    (hnot : A i ∉ qioCostSet p l A b xtilde τ θ) :
    Nat.floor ((1 - θ) * (Fintype.card kIdx : ℝ)) + 1 ≤
      (Finset.univ.filter fun k : kIdx ↦ τ < minFacetDist l A b (xtilde k) i).card := by
  classical
  let Sin : Finset kIdx := Finset.univ.filter fun k ↦ minFacetDist l A b (xtilde k) i ≤ τ
  let Sout : Finset kIdx := Finset.univ.filter fun k ↦ τ < minFacetDist l A b (xtilde k) i
  have hcomp : Sout = Sinᶜ := by ext k; simp [Sin, Sout, not_le]
  have hsum_card : Sin.card + Sout.card = Fintype.card kIdx := by
    rw [hcomp, Finset.card_add_card_compl]
  have hSin_lt : (Sin.card : ℝ) < θ * (Fintype.card kIdx : ℝ) := by
    by_contra hge
    push Not at hge
    have hchoose : ∀ k ∈ Sin, ∃ z ∈ facetSet A b i, ‖WithLp.toLp l (xtilde k - z)‖ ≤ τ :=
      fun k hk ↦ by
        obtain ⟨z, hz, hzEq⟩ := exists_mem_facetSet_eq_minFacetDist (l := l) hnef hbd
          (x := xtilde k)
        exact ⟨z, hz, hzEq.symm ▸ (Finset.mem_filter.mp hk).2⟩
    let epstilde : kIdx → n → ℝ := fun k ↦
      if hk : k ∈ Sin then xtilde k - (hchoose k hk).choose else 0
    obtain ⟨hy₀, hby₀⟩ := dualFeasible_single A b i
    apply hnot
    rw [mem_qioCostSet_iff]
    refine ⟨epstilde, Pi.single i (1 : ℝ), Sin, ?_⟩
    rw [isQIOFeasible_iff]
    refine ⟨hy₀, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, hge,
      (isNormalizedRows_iff.mp hnormA) i⟩
    · have heq : xtilde k - epstilde k = (hchoose k hk).choose := by simp [epstilde, hk]
      exact heq ▸ (mem_facetSet_iff.mp (hchoose k hk).choose_spec.1).1
    · have heq : xtilde k - epstilde k = (hchoose k hk).choose := by simp [epstilde, hk]
      have hact : (A *ᵥ (xtilde k - epstilde k)) i = b i :=
        heq ▸ (mem_facetSet_iff.mp (hchoose k hk).choose_spec.1).2
      exact show A i ⬝ᵥ (xtilde k - epstilde k) = b ⬝ᵥ Pi.single i (1 : ℝ) from
        hact.trans hby₀.symm
    · simpa [epstilde, hk] using (hchoose k hk).choose_spec.2
  have hnonneg : 0 ≤ (1 - θ) * (Fintype.card kIdx : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hθ) (Nat.cast_nonneg _)
  have hsumR : (Sin.card : ℝ) + (Sout.card : ℝ) = (Fintype.card kIdx : ℝ) := by
    exact_mod_cast hsum_card
  exact Nat.succ_le_of_lt ((Nat.floor_lt hnonneg).mpr (by linarith))

/-- Equivalence between disjointness of QIO cost sets and feasibility of exact IS formulation
`(12)` (with strict `> τ` distance constraint) under `IsRegularForwardLP` and `θ ≤ 1`. -/
theorem disjoint_qioCostSet_iff_exists_isExactISFeasible {m n kIdx : Type*} [Fintype m]
    [Fintype n] [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ l)]
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat xtilde : kIdx → n → ℝ} {τ θ : ℝ}
    (hreg : IsRegularForwardLP p A b) (hθ : θ ≤ 1) :
    Disjoint (qioCostSet p l A b xhat τ θ) (qioCostSet p l A b xtilde τ θ) ↔
      ∃ S : m → Finset kIdx, IsExactISFeasible p l A b xhat τ θ xtilde S := by
  classical
  have hnormA := hreg.isNormalized
  have hbd := hreg.isBounded
  have hnef := nonempty_facetSet_of_isNonredundant hreg.nonempty hreg.isNonredundant
  constructor
  · intro hdisj
    refine ⟨fun i ↦ Finset.univ.filter fun k ↦ τ < minFacetDist l A b (xtilde k) i, ?_⟩
    rw [isExactISFeasible_iff]
    intro i hi
    exact ⟨fun k hk ↦ (Finset.mem_filter.mp hk).2,
      row_not_mem_qioCostSet_imp_card_out hnormA hbd (hnef i) hθ
        (Set.disjoint_left.mp hdisj hi)⟩
  · rintro ⟨S, hS⟩
    rw [isExactISFeasible_iff] at hS
    refine disjoint_qioCostSet_of_forall_row_not_mem hnormA fun i hi htilde ↦ ?_
    obtain ⟨hgt, hcard_out⟩ := hS i hi
    rw [mem_qioCostSet_iff] at htilde
    obtain ⟨epstilde, ytilde, Stilde, hqtilde⟩ := htilde
    rw [isQIOFeasible_iff] at hqtilde
    rcases hqtilde with ⟨hytilde, hptilde, hdtilde, hetilde, hcard_in, _⟩
    have hStilde_ne : Stilde.Nonempty := by
      by_contra hSem
      rw [Finset.not_nonempty_iff_eq_empty] at hSem
      rw [hSem, Finset.card_empty, Nat.cast_zero] at hcard_in
      have hfloor := Nat.le_floor (show (Fintype.card kIdx : ℝ) ≤
        (1 - θ) * (Fintype.card kIdx : ℝ) by linarith)
      linarith [Finset.card_le_univ (S i)]
    obtain ⟨k₀, hk₀⟩ := hStilde_ne
    obtain ⟨hy₀, hby₀⟩ := dualFeasible_single A b i
    obtain ⟨z₀, hz₀⟩ := hnef i
    have hle1 : b ⬝ᵥ ytilde ≤ b i :=
      (freeIneq_weak_duality (mem_facetSet_iff.mp hz₀).1 hytilde).trans_eq
        (mem_facetSet_iff.mp hz₀).2
    have hle2 : b i ≤ b ⬝ᵥ ytilde :=
      hby₀ ▸ (freeIneq_weak_duality (hptilde k₀ hk₀) hy₀).trans_eq (hdtilde k₀ hk₀)
    have hby_eq : b ⬝ᵥ ytilde = b i := le_antisymm hle1 hle2
    have hdisjS : Disjoint Stilde (S i) := by
      rw [Finset.disjoint_left]
      intro k hk_in hk_out
      have hfeas_k : xtilde k - epstilde k ∈ facetSet A b i :=
        mem_facetSet_iff.mpr ⟨hptilde k hk_in, (hdtilde k hk_in).trans hby_eq⟩
      have hdist_le : minFacetDist l A b (xtilde k) i ≤ τ :=
        (minFacetDist_le_norm hfeas_k).trans
          (by simpa [sub_sub_cancel] using hetilde k hk_in)
      linarith [hgt k hk_out]
    have hsum_le : Stilde.card + (S i).card ≤ Fintype.card kIdx :=
      (Finset.card_union_of_disjoint hdisjS) ▸ Finset.card_le_univ _
    have hnonneg : 0 ≤ (1 - θ) * (Fintype.card kIdx : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hθ) (Nat.cast_nonneg _)
    have hlt_out : (1 - θ) * (Fintype.card kIdx : ℝ) < ((S i).card : ℝ) :=
      (Nat.floor_lt hnonneg).mp (Nat.lt_of_succ_le hcard_out)
    have hsumR : (Stilde.card : ℝ) + ((S i).card : ℝ) ≤ (Fintype.card kIdx : ℝ) := by
      exact_mod_cast hsum_le
    linarith

/-- Every feasible solution of `(12)` (`IsSigmaISFeasible`) with `0 < σ` satisfies
`IsExactISFeasible`. -/
theorem isSigmaISFeasible_imp_isExactISFeasible {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : kIdx → n → ℝ} {τ θ σ : ℝ} {xtilde : kIdx → n → ℝ} {S : m → Finset kIdx}
    (hσ : 0 < σ) (h : IsSigmaISFeasible p l A b xhat τ θ σ xtilde S) :
    IsExactISFeasible p l A b xhat τ θ xtilde S := by
  rw [isSigmaISFeasible_iff] at h
  rw [isExactISFeasible_iff]
  exact fun i hi ↦ ⟨fun k hk ↦ by linarith [(h i hi).1 k hk], (h i hi).2⟩

/-- Any feasible solution of `(12)` (`IsSigmaISFeasible`) with `0 < σ` yields disjoint QIO cost
sets under `IsRegularForwardLP` and `θ ≤ 1`. -/
theorem isSigmaISFeasible_imp_disjoint {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ l)] {A : Matrix m n ℝ}
    {b : m → ℝ} {xhat xtilde : kIdx → n → ℝ} {τ θ σ : ℝ} {S : m → Finset kIdx}
    (hreg : IsRegularForwardLP p A b) (hθ : θ ≤ 1) (hσ : 0 < σ)
    (h : IsSigmaISFeasible p l A b xhat τ θ σ xtilde S) :
    Disjoint (qioCostSet p l A b xhat τ θ) (qioCostSet p l A b xtilde τ θ) :=
  (disjoint_qioCostSet_iff_exists_isExactISFeasible hreg hθ).mpr
    ⟨S, isSigmaISFeasible_imp_isExactISFeasible hσ h⟩

private lemma natFloor_one_sub_add_one_le {kIdx : Type*} [Fintype kIdx] [Nonempty kIdx]
    {θ : ℝ} (hθ : 0 < θ) :
    Nat.floor ((1 - θ) * (Fintype.card kIdx : ℝ)) + 1 ≤ Fintype.card kIdx := by
  by_cases hθ1 : θ ≤ 1
  · have hnonneg : 0 ≤ (1 - θ) * (Fintype.card kIdx : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hθ1) (Nat.cast_nonneg _)
    have hlt : (1 - θ) * (Fintype.card kIdx : ℝ) < (Fintype.card kIdx : ℝ) := by
      nlinarith [show (0 : ℝ) < Fintype.card kIdx from Nat.cast_pos.mpr Fintype.card_pos]
    exact Nat.succ_le_of_lt ((Nat.floor_lt hnonneg).mpr hlt)
  · have hlt0 : (1 - θ) * (Fintype.card kIdx : ℝ) < 1 := by
      have : (1 - θ) * (Fintype.card kIdx : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    rw [Nat.floor_eq_zero.mpr hlt0]
    exact Fintype.card_pos

/-- Formulation `(12)` (`eq:Exact_IS`, `L1421`) is always feasible for `0 < θ`, `[Nonempty kIdx]`,
`IsRegularForwardLP p A b`, and `[Fact (1 ≤ l)]`. -/
theorem exists_isSigmaISFeasible_of_isBounded {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] [Nonempty kIdx] (p l : ENNReal) [Fact (1 ≤ l)]
    {A : Matrix m n ℝ} {b : m → ℝ} (xhat : kIdx → n → ℝ) (τ θ σ : ℝ)
    (hθ : 0 < θ) (hreg : IsRegularForwardLP p A b) :
    ∃ xtilde : kIdx → n → ℝ, ∃ S : m → Finset kIdx,
      IsSigmaISFeasible p l A b xhat τ θ σ xtilde S := by
  classical
  have hcard_le := natFloor_one_sub_add_one_le (kIdx := kIdx) hθ
  by_cases hn : Nonempty n
  · obtain ⟨j₀⟩ := hn
    obtain ⟨R, _, hR⟩ := exists_sup_bound_of_isBounded hreg.isBounded
    let xtilde : kIdx → n → ℝ := fun _ j ↦ if j = j₀ then R + max (τ + σ) 0 + 1 else 0
    refine ⟨xtilde, fun _ ↦ Finset.univ, ?_⟩
    rw [isSigmaISFeasible_iff]
    intro i _
    refine ⟨fun k _ ↦ ?_, by simpa using hcard_le⟩
    have hne_i := nonempty_facetSet_of_isNonredundant hreg.nonempty hreg.isNonredundant i
    rw [minFacetDist_def]
    refine le_csInf (hne_i.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzj : z j₀ ≤ R :=
      (le_abs_self _).trans (hR z (facetSet_subset_freeIneqFeasibleSet A b i hz) j₀)
    have hxt : xtilde k j₀ = R + max (τ + σ) 0 + 1 := by simp [xtilde]
    have hxj : τ + σ ≤ xtilde k j₀ - z j₀ := by linarith [le_max_left (τ + σ) 0]
    have hle := PiLp.norm_apply_le (WithLp.toLp l (xtilde k - z)) j₀
    exact (hxj.trans (le_abs_self _)).trans (by simpa [Real.norm_eq_abs] using hle)
  · rw [not_nonempty_iff] at hn
    refine ⟨fun _ _ ↦ 0, fun _ ↦ Finset.univ, ?_⟩
    rw [isSigmaISFeasible_iff]
    intro i hi
    rw [mem_qioCostSet_iff] at hi
    obtain ⟨_, _, _, hqio⟩ := hi
    rw [isQIOFeasible_iff] at hqio
    have h1 := hqio.2.2.2.2.2
    rw [norm_toLp_eq_zero_of_isEmpty] at h1
    exfalso; linarith

/-- Any feasible solution of `(12)` (`IsSigmaISFeasible`) with `0 < σ` bounds `invStab` from
above. -/
theorem invStab_le_of_isSigmaISFeasible {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] {p l : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ l)] {A : Matrix m n ℝ}
    {b : m → ℝ} {xhat xtilde : kIdx → n → ℝ}
    (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ) {τ θ σ : ℝ} {S : m → Finset kIdx}
    (hreg : IsRegularForwardLP p A b) (hθ : θ ≤ 1) (hσ : 0 < σ)
    (hd : ∀ x, 0 ≤ d xhat x)
    (h : IsSigmaISFeasible p l A b xhat τ θ σ xtilde S) :
    invStab d (fun X ↦ qioCostSet p l A b X τ θ) xhat ≤ d xhat xtilde := by
  rw [invStab_def, invStabOfSet_def]
  have hbdd : BddBelow (d xhat '' {X | Disjoint (qioCostSet p l A b xhat τ θ)
      (qioCostSet p l A b X τ θ)}) :=
    ⟨0, by rintro _ ⟨X, _, rfl⟩; exact hd X⟩
  exact csInf_le hbdd ⟨xtilde, isSigmaISFeasible_imp_disjoint hreg hθ hσ h, rfl⟩

/-- The infimum objective value of formulation `(12)` (`eq:Exact_IS`) for any `σ > 0` upper-bounds
the exact inverse stability measure `invStab`. -/
theorem invStab_le_sInf_isSigmaISFeasible {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] [Nonempty kIdx] (p l : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ l)]
    {A : Matrix m n ℝ} {b : m → ℝ} (xhat : kIdx → n → ℝ)
    (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ) (τ θ σ : ℝ)
    (hreg : IsRegularForwardLP p A b) (hθpos : 0 < θ) (hθ : θ ≤ 1) (hσ : 0 < σ)
    (hd : ∀ x, 0 ≤ d xhat x) :
    invStab d (fun X ↦ qioCostSet p l A b X τ θ) xhat ≤
      sInf (d xhat '' {xtilde | ∃ S, IsSigmaISFeasible p l A b xhat τ θ σ xtilde S}) := by
  obtain ⟨xtilde₀, S₀, h₀⟩ := exists_isSigmaISFeasible_of_isBounded p l xhat τ θ σ hθpos hreg
  refine le_csInf ⟨d xhat xtilde₀, ⟨xtilde₀, ⟨S₀, h₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨xtilde, ⟨S, h⟩, rfl⟩
  exact invStab_le_of_isSigmaISFeasible d hreg hθ hσ hd h

/-- Infimizing `(12)` over all positive margins `σ > 0` recovers the exact inverse stability value
`invStab` (`L1421`). -/
theorem sInf_exists_sigma_isSigmaISFeasible_eq_invStab {m n kIdx : Type*} [Fintype m]
    [Fintype n] [Fintype kIdx] (p l : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ l)]
    {A : Matrix m n ℝ} {b : m → ℝ} (xhat : kIdx → n → ℝ)
    (d : (kIdx → n → ℝ) → (kIdx → n → ℝ) → ℝ) (τ θ : ℝ)
    (hreg : IsRegularForwardLP p A b) (hθ : θ ≤ 1) :
    sInf (d xhat '' {xtilde | ∃ σ > 0, ∃ S, IsSigmaISFeasible p l A b xhat τ θ σ xtilde S}) =
      invStab d (fun X ↦ qioCostSet p l A b X τ θ) xhat := by
  classical
  rw [invStab_def, invStabOfSet_def]
  congr 1; ext r
  refine exists_congr fun xtilde ↦ and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨σ, hσ, S, hS⟩; exact isSigmaISFeasible_imp_disjoint hreg hθ hσ hS
  · intro hdisj
    obtain ⟨S, hS⟩ := (disjoint_qioCostSet_iff_exists_isExactISFeasible hreg hθ).mp hdisj
    rw [isExactISFeasible_iff] at hS
    let P : Finset (m × kIdx) :=
      Finset.univ.filter fun q ↦ A q.1 ∈ qioCostSet p l A b xhat τ θ ∧ q.2 ∈ S q.1
    by_cases hP : P.Nonempty
    · let f : m × kIdx → ℝ := fun q ↦ minFacetDist l A b (xtilde q.2) q.1 - τ
      have hσ_pos : 0 < P.inf' hP f := (Finset.lt_inf'_iff hP).mpr fun q hq ↦ by
        have hq' := (Finset.mem_filter.mp hq).2
        linarith [(hS q.1 hq'.1).1 q.2 hq'.2]
      refine ⟨P.inf' hP f, hσ_pos, S, ?_⟩
      rw [isSigmaISFeasible_iff]
      intro i hi
      refine ⟨fun k hk ↦ ?_, (hS i hi).2⟩
      have hmem : (i, k) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ (i, k), hi, hk⟩
      have hle := Finset.inf'_le f hmem
      dsimp [f] at hle; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      refine ⟨1, one_pos, S, ?_⟩
      rw [isSigmaISFeasible_iff]
      intro i hi
      refine ⟨fun k hk ↦ ?_, (hS i hi).2⟩
      exfalso
      have hmem : (i, k) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ (i, k), hi, hk⟩
      rw [hP] at hmem; exact Finset.notMem_empty _ hmem

/-- Descending order statistic of `f : ι → ℝ`: `kthLargest f r` is the `(r + 1)`-th largest value
of `f` (0-indexed, defaulting to `0` when `r ≥ Fintype.card ι`). -/
noncomputable def kthLargest {ι : Type*} [Fintype ι] (f : ι → ℝ) (r : ℕ) : ℝ :=
  let d := Classical.decRel (fun a b : ℝ ↦ b ≤ a)
  (@Multiset.sort ℝ (Finset.univ.val.map f) (fun a b ↦ b ≤ a) d _ _ _).getD r 0

lemma kthLargest_def {ι : Type*} [Fintype ι] (f : ι → ℝ) (r : ℕ) :
    kthLargest f r =
      let d := Classical.decRel (fun a b : ℝ ↦ b ≤ a)
      (@Multiset.sort ℝ (Finset.univ.val.map f) (fun a b ↦ b ≤ a) d _ _ _).getD r 0 := by rfl

private lemma length_descSort {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    let d := Classical.decRel (fun a b : ℝ ↦ b ≤ a)
    (@Multiset.sort ℝ (Finset.univ.val.map f) (fun a b ↦ b ≤ a) d _ _ _).length =
      Fintype.card ι := by
  classical
  intro d; rw [Multiset.length_sort, Multiset.card_map]; rfl

/-- Descending monotonicity of `kthLargest`: for `r₁ ≤ r₂ < Fintype.card ι`,
`kthLargest f r₂ ≤ kthLargest f r₁`. -/
theorem kthLargest_antitone {ι : Type*} [Fintype ι] (f : ι → ℝ) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (hcard : r₂ < Fintype.card ι) :
    kthLargest f r₂ ≤ kthLargest f r₁ := by
  classical
  let L := (Finset.univ.val.map f).sort (fun a b ↦ b ≤ a)
  have hlen : L.length = Fintype.card ι := length_descSort f
  have hpair : List.Pairwise (fun a b : ℝ ↦ b ≤ a) L :=
    Multiset.pairwise_sort (Finset.univ.val.map f) (fun a b ↦ b ≤ a)
  have hr1 : r₁ < L.length := lt_of_le_of_lt hr (hlen ▸ hcard)
  have hr2 : r₂ < L.length := hlen ▸ hcard
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  · rw [kthLargest_def, kthLargest_def]
    change L.getD r₂ 0 ≤ L.getD r₁ 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1,
      List.getElem?_eq_getElem hr2, Option.getD_some]
    exact (List.pairwise_iff_getElem.mp hpair) r₁ r₂ hr1 hr2 hlt

/-- Every in-bounds order statistic `kthLargest f r` (`r < Fintype.card ι`) is attained by some
index `k : ι`. -/
theorem kthLargest_mem_range {ι : Type*} [Fintype ι] (f : ι → ℝ) {r : ℕ}
    (hcard : r < Fintype.card ι) :
    ∃ k : ι, f k = kthLargest f r := by
  classical
  let L := (Finset.univ.val.map f).sort (fun a b ↦ b ≤ a)
  have hr : r < L.length := (length_descSort f) ▸ hcard
  have hmemM : L[r] ∈ Finset.univ.val.map f :=
    (Multiset.mem_sort (r := fun a b : ℝ ↦ b ≤ a)).mp (List.getElem_mem hr)
  obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmemM
  refine ⟨k, hk.trans ?_⟩
  rw [kthLargest_def]
  change L[r] = L.getD r 0
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]

private lemma sum_take_le_sum_multiset {L : List ℝ} {M : Multiset ℝ} {N : ℕ}
    (hpair : List.Pairwise (· ≤ ·) L) (hnonneg : ∀ x ∈ L, 0 ≤ x)
    (hsub : M ≤ (L : Multiset ℝ)) (hcard : N ≤ M.card) :
    (L.take N).sum ≤ M.sum := by
  induction L generalizing M N with
  | nil =>
    have hM0 : M = 0 := le_bot_iff.mp (by simpa using hsub)
    subst hM0; simp only [Multiset.card_zero, Nat.le_zero] at hcard; subst hcard; simp
  | cons a L' ih =>
    cases N with
    | zero =>
      simp only [List.take_zero, List.sum_nil]
      exact Multiset.sum_nonneg fun x hx ↦
        hnonneg x (Multiset.mem_coe.mp (Multiset.mem_of_le hsub hx))
    | succ N' =>
      have hpair_tail := (List.pairwise_cons.mp hpair).2
      have ha_le := (List.pairwise_cons.mp hpair).1
      have hnn' : ∀ x ∈ L', 0 ≤ x := fun x hx ↦ hnonneg x (List.mem_cons_of_mem a hx)
      by_cases haM : a ∈ M
      · obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem haM
        rw [hM'] at hsub hcard ⊢
        have hsub' : M' ≤ (L' : Multiset ℝ) := (Multiset.cons_le_cons_iff a).mp hsub
        have hcard' : N' ≤ M'.card := by
          simpa only [Multiset.card_cons, Nat.add_le_add_iff_right] using hcard
        simp only [List.take_succ_cons, List.sum_cons, Multiset.sum_cons]
        linarith [ih hpair_tail hnn' hsub' hcard']
      · have hsub' : M ≤ (L' : Multiset ℝ) := by
          rw [Multiset.le_iff_count]; intro x
          have hx := (Multiset.le_iff_count.mp hsub) x
          change Multiset.count x M ≤ Multiset.count x (a ::ₘ (L' : Multiset ℝ)) at hx
          rw [Multiset.count_cons] at hx
          by_cases hxa : x = a
          · subst hxa; simp [Multiset.count_eq_zero.mpr haM]
          · simpa [hxa] using hx
        have hM_ne : M ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hcard; omega
        obtain ⟨b, hbM⟩ := Multiset.exists_mem_of_ne_zero hM_ne
        have hab : a ≤ b := ha_le b (Multiset.mem_coe.mp (Multiset.mem_of_le hsub' hbM))
        obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hbM
        rw [hM'] at hsub' hcard ⊢
        have hsub'' : M' ≤ (L' : Multiset ℝ) := le_trans (Multiset.le_cons_self M' b) hsub'
        have hcard' : N' ≤ M'.card := by
          simpa only [Multiset.card_cons, Nat.add_le_add_iff_right] using hcard
        simp only [List.take_succ_cons, List.sum_cons, Multiset.sum_cons]
        linarith [ih hpair_tail hnn' hsub'' hcard']

private lemma sum_range_kthLargest_eq_take_sum {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (g : ℝ → ℝ) {N : ℕ} (hN : N ≤ Fintype.card ι) :
    let d := Classical.decRel (fun a b : ℝ ↦ b ≤ a)
    let L := @Multiset.sort ℝ (Finset.univ.val.map f) (fun a b ↦ b ≤ a) d _ _ _
    ∑ r ∈ Finset.range N, g (kthLargest f r) = ((L.map g).take N).sum := by
  classical
  intro d L
  have hlen : L.length = Fintype.card ι := length_descSort f
  induction N with
  | zero => simp
  | succ N' ih =>
    have hN' : N' ≤ Fintype.card ι := Nat.le_of_succ_le hN
    have hN'_lt : N' < L.length := hlen ▸ hN
    rw [Finset.sum_range_succ, ih hN', List.sum_take_succ _ _ (by simpa using hN'_lt),
      List.getElem_map]
    congr 1; rw [kthLargest_def]; change g (L.getD N' 0) = g L[N']
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hN'_lt]

/-- Order-statistic sum inequality: for any subset `S` with `N ≤ S.card` and `N ≤ Fintype.card ι`,
the sum of the `N` smallest values of `k ↦ max 0 (τ - f k)` is at most `∑ k ∈ S, max 0 (τ - f k)`.
-/
theorem sum_kthLargest_max_zero_sub_le_sum_subset {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (τ : ℝ) {S : Finset ι} {N : ℕ}
    (hN : N ≤ Fintype.card ι) (hcard : N ≤ S.card) :
    ∑ r ∈ Finset.range N, max 0 (τ - kthLargest f r) ≤
      ∑ k ∈ S, max 0 (τ - f k) := by
  classical
  let L := (Finset.univ.val.map f).sort (fun a b ↦ b ≤ a)
  let g : ℝ → ℝ := fun x ↦ max 0 (τ - x)
  have hpairG : List.Pairwise (· ≤ ·) (L.map g) :=
    (Multiset.pairwise_sort (Finset.univ.val.map f) (fun a b : ℝ ↦ b ≤ a)).map g fun _ _ hab ↦
      max_le_max_left 0 (sub_le_sub_left hab τ)
  have hnnG : ∀ x ∈ L.map g, 0 ≤ x := fun x hx ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact le_max_left _ _
  have hsubM : S.val.map (g ∘ f) ≤ ((L.map g : List ℝ) : Multiset ℝ) := by
    have hL_coe : (L : Multiset ℝ) = Finset.univ.val.map f :=
      Multiset.sort_eq (Finset.univ.val.map f) (fun a b : ℝ ↦ b ≤ a)
    have hmap_eq : ((L.map g : List ℝ) : Multiset ℝ) = Finset.univ.val.map (g ∘ f) := by
      rw [← Multiset.map_coe, hL_coe, Multiset.map_map]
    rw [hmap_eq]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S))
  have hcardM : N ≤ (S.val.map (g ∘ f)).card := by
    simpa only [Multiset.card_map, Finset.card_val] using hcard
  have hsum_eq : (S.val.map (g ∘ f)).sum = ∑ k ∈ S, g (f k) := by
    rw [Finset.sum_eq_multiset_sum]; rfl
  rw [sum_range_kthLargest_eq_take_sum f g hN]
  exact (sum_take_le_sum_multiset hpairG hnnG hsubM hcardM).trans_eq hsum_eq

/-- **Proposition 3 (`prop:IS_LB`, `L734–737`)**: direct triangle-inequality lower bound on
`invStab (datasetL1Dist l)` for every active constraint `i` with `vbar i = 1` in a feasible
solution `(vbar, ubar, epsbar)` to `eq:IO_mip` (avoiding division by `d^*_{ik}`). -/
theorem prop_IS_LB {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    [Nonempty kIdx] {p l : ENNReal} [Fact (1 ≤ l)]
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {vbar : m → ℝ} {ubar : kIdx → ℝ} {epsbar : kIdx → n → ℝ}
    (hreg : IsRegularForwardLP p A b) (hθpos : 0 < θ) (hθ : θ ≤ 1)
    (hmip : IsIOMipFeasible l A b xhat τ θ M1 M2 vbar ubar epsbar)
    {i : m} (hi : vbar i = 1) :
    ∑ r ∈ Finset.range (Nat.floor ((1 - θ) * (Fintype.card kIdx : ℝ)) + 1),
        max 0 (τ - kthLargest (fun k ↦ minFacetDist l A b (xhat k) i) r) ≤
      invStab (datasetL1Dist l) (fun X ↦ qioCostSet p l A b X τ θ) xhat := by
  classical
  have hnormA := hreg.isNormalized
  have hbd := hreg.isBounded
  have hnef := nonempty_facetSet_of_isNonredundant hreg.nonempty hreg.isNonredundant i
  have hi_mem : A i ∈ qioCostSet p l A b xhat τ θ := by
    rw [isIOMipFeasible_iff] at hmip
    rcases hmip with ⟨_, hbinU, hconA, hcone, hcardU⟩
    let Sbar : Finset kIdx := Finset.univ.filter fun k ↦ ubar k = 1
    obtain ⟨hy₀, hby₀⟩ := dualFeasible_single A b i
    have hcardS : θ * (Fintype.card kIdx : ℝ) ≤ (Sbar.card : ℝ) := by
      have hsumU : ∑ k : kIdx, ubar k = (Sbar.card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases (Optimization.isBinary_iff _).mp (hbinU k) with h | h <;> simp [h]
      linarith
    rw [mem_qioCostSet_iff]
    refine ⟨epsbar, Pi.single i (1 : ℝ), Sbar, ?_⟩
    rw [isQIOFeasible_iff]
    refine ⟨hy₀, fun k _ ↦ isFreeIneqPrimalFeasible_iff.mpr fun j ↦ (hconA j k).1,
      fun k _ ↦ ?_, fun k hk ↦ ?_, hcardS, (isNormalizedRows_iff.mp hnormA) i⟩
    · have hact : (A *ᵥ (xhat k - epsbar k)) i = b i :=
        le_antisymm (by simpa [hi] using (hconA i k).2) (hconA i k).1
      exact show A i ⬝ᵥ (xhat k - epsbar k) = b ⬝ᵥ Pi.single i (1 : ℝ) from
        hact.trans hby₀.symm
    · have hk1 : ubar k = 1 := (Finset.mem_filter.mp hk).2
      simpa [hk1] using hcone k
  obtain ⟨xtilde₀, hdisj₀⟩ := exists_disjoint_qioCostSet_of_isBounded p l A b xhat τ θ hθpos hbd
  have hN_le := natFloor_one_sub_add_one_le (kIdx := kIdx) hθpos
  rw [invStab_def, invStabOfSet_def]
  refine le_csInf ⟨datasetL1Dist l xhat xtilde₀, ⟨xtilde₀, hdisj₀, rfl⟩⟩ ?_
  rintro _ ⟨xtilde, hdisj, rfl⟩
  let Sout : Finset kIdx := Finset.univ.filter fun k ↦ τ < minFacetDist l A b (xtilde k) i
  have hSout_card := row_not_mem_qioCostSet_imp_card_out hnormA hbd hnef hθ
    (Set.disjoint_left.mp hdisj hi_mem)
  have hord := sum_kthLargest_max_zero_sub_le_sum_subset
    (fun k ↦ minFacetDist l A b (xhat k) i) τ hN_le hSout_card
  have htri_sum :
      ∑ k ∈ Sout, max 0 (τ - minFacetDist l A b (xhat k) i) ≤
        ∑ k ∈ Sout, ‖WithLp.toLp l (xhat k - xtilde k)‖ := by
    refine Finset.sum_le_sum fun k hk ↦ max_le (norm_nonneg _) ?_
    have hgt : τ < minFacetDist l A b (xtilde k) i := (Finset.mem_filter.mp hk).2
    linarith [minFacetDist_sub_le (l := l) (xtilde := xtilde k) (xhat := xhat k) hnef]
  have hsub_sum :
      ∑ k ∈ Sout, ‖WithLp.toLp l (xhat k - xtilde k)‖ ≤ datasetL1Dist l xhat xtilde := by
    rw [datasetL1Dist_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sout)
      fun _ _ _ ↦ norm_nonneg _
  exact hord.trans (htri_sum.trans hsub_sum)

/-- Supremum form of **Proposition 3 (`prop:IS_LB`, `L736`)**: for `vbar ≠ 0`
(`Ibar = {i | vbar i = 1}` nonempty), the maximum over `i ∈ Ibar` of the order-statistic lower
bound is at most `invStab (datasetL1Dist l)`. -/
theorem prop_IS_LB_sup {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    [Nonempty kIdx] {p l : ENNReal} [Fact (1 ≤ l)]
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {vbar : m → ℝ} {ubar : kIdx → ℝ} {epsbar : kIdx → n → ℝ}
    (hreg : IsRegularForwardLP p A b) (hθpos : 0 < θ) (hθ : θ ≤ 1)
    (hmip : IsIOMipFeasible l A b xhat τ θ M1 M2 vbar ubar epsbar)
    (hIne : (Finset.univ.filter fun i : m ↦ vbar i = 1).Nonempty) :
    (Finset.univ.filter fun i : m ↦ vbar i = 1).sup' hIne
        (fun i ↦ ∑ r ∈ Finset.range (Nat.floor ((1 - θ) * (Fintype.card kIdx : ℝ)) + 1),
          max 0 (τ - kthLargest (fun k ↦ minFacetDist l A b (xhat k) i) r)) ≤
      invStab (datasetL1Dist l) (fun X ↦ qioCostSet p l A b X τ θ) xhat := by
  rw [Finset.sup'_le_iff]
  exact fun i hi ↦ prop_IS_LB hreg hθpos hθ hmip (Finset.mem_filter.mp hi).2

end ExactISAndLowerBound

/-! ### Proposition 10 (`lemma:FS_bound`) and `ℓ = ∞` `2n`-LP identity -/

section ForwardStabilityBounds

/-- For any nonempty finite active set `Ibar` with `x₀ ∈ ⋂ i ∈ Ibar, facetSet A b i` and strict
conic combination `cbar = ∑ i ∈ Ibar, lam i • A i` (`lam i > 0`), the optimal face
`freeIneqOptSet A b cbar` equals `⋂ i ∈ Ibar, facetSet A b i`. -/
theorem freeIneqOptSet_eq_iInter_facetSet {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {Ibar : Finset m} (hIne : Ibar.Nonempty)
    {lam : m → ℝ} (hpos : ∀ i ∈ Ibar, 0 < lam i) {cbar : n → ℝ}
    (hc : cbar = ∑ i ∈ Ibar, lam i • A i)
    (hx₀ : ∃ x₀ : n → ℝ, x₀ ∈ ⋂ i ∈ Ibar, facetSet A b i) :
    freeIneqOptSet A b cbar = ⋂ i ∈ Ibar, facetSet A b i := by
  classical
  have : Fintype m := Fintype.ofFinite m
  let y : m → ℝ := fun i ↦ if i ∈ Ibar then lam i else 0
  have hy_dual : IsFreeIneqDualFeasible A cbar y := by
    rw [isFreeIneqDualFeasible_iff]
    refine ⟨?_, fun i ↦ by by_cases hi : i ∈ Ibar <;> simp [y, hi, fun h ↦ (hpos i h).le]⟩
    rw [hc]; ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, y, mul_ite, mul_zero]
    rw [← Finset.sum_filter, show Finset.univ.filter (fun i ↦ i ∈ Ibar) = Ibar by ext; simp]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  obtain ⟨x₀, hx₀_mem⟩ := hx₀
  rw [Set.mem_iInter₂] at hx₀_mem
  obtain ⟨i₀, hi₀⟩ := hIne
  have hx₀_feas := (mem_facetSet_iff.mp (hx₀_mem i₀ hi₀)).1
  have hcs₀ : ∀ i : m, ((A *ᵥ x₀) i - b i) * y i = 0 := fun i ↦ by
    by_cases hi : i ∈ Ibar
    · simp [(mem_facetSet_iff.mp (hx₀_mem i hi)).2]
    · simp [y, hi]
  have hx₀_opt := isFreeIneqPrimalOptimal_of_complementary_slackness hx₀_feas hy_dual hcs₀
  have hval₀ := (freeIneq_complementary_slackness_iff hx₀_feas hy_dual).mpr hcs₀
  ext x
  rw [mem_freeIneqOptSet_iff, Set.mem_iInter₂]
  constructor
  · intro hx i hi
    refine mem_facetSet_iff.mpr ⟨hx.isFreeIneqPrimalFeasible, ?_⟩
    have hdot : cbar ⬝ᵥ x = b ⬝ᵥ y :=
      (le_antisymm (hx.le_dotProduct hx₀_feas)
        (hx₀_opt.le_dotProduct hx.isFreeIneqPrimalFeasible)).trans hval₀
    have hcs :=
      (freeIneq_complementary_slackness_iff hx.isFreeIneqPrimalFeasible hy_dual).mp hdot i
    have hzero := (mul_eq_zero.mp hcs).resolve_right (by simp [y, hi, (hpos i hi).ne'])
    linarith
  · intro hx
    refine isFreeIneqPrimalOptimal_of_complementary_slackness
      (mem_facetSet_iff.mp (hx i₀ hi₀)).1 hy_dual fun i ↦ ?_
    by_cases hi : i ∈ Ibar
    · simp [(mem_facetSet_iff.mp (hx i hi)).2]
    · simp [y, hi]

/-- **Proposition 10 (`lemma:FS_bound`, `L1436–1439`)**: for a feasible solution
`(vbar, ubar, epsbar)` of `MQIO` with nonempty active set `Ibar`, strict conic combination `cbar`,
and facet diameter bounds `rho`, the forward stability at every point `k : kIdx` (by `(6b)`, and
in particular for `ubar k = 1`, `prop_FS_bound_sup`) is bounded by
`d(xhat k, ⋂ i ∈ Ibar, facetSet A b i) + min_{i ∈ Ibar} rho i`. -/
theorem prop_FS_bound {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {vbar : m → ℝ} {ubar : kIdx → ℝ} {epsbar : kIdx → n → ℝ}
    {lam : m → ℝ} {cbar : n → ℝ} {rho : m → ℝ}
    (hmip : IsIOMipFeasible l A b xhat τ θ M1 M2 vbar ubar epsbar)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hIne : (Finset.univ.filter fun i : m ↦ vbar i = 1).Nonempty)
    (hpos : ∀ i ∈ Finset.univ.filter (fun i : m ↦ vbar i = 1), 0 < lam i)
    (hc : cbar = ∑ i ∈ Finset.univ.filter (fun i : m ↦ vbar i = 1), lam i • A i)
    (hrho : ∀ i ∈ Finset.univ.filter (fun i : m ↦ vbar i = 1),
      ∀ x₁ ∈ facetSet A b i, ∀ x₂ ∈ facetSet A b i, ‖WithLp.toLp l (x₁ - x₂)‖ ≤ rho i)
    {k : kIdx} :
    forStabAt l A b xhat cbar k ≤
      sInf ((fun x : n → ℝ ↦ ‖WithLp.toLp l (xhat k - x)‖) ''
          (⋂ i ∈ Finset.univ.filter (fun i : m ↦ vbar i = 1), facetSet A b i)) +
        (Finset.univ.filter fun i : m ↦ vbar i = 1).inf' hIne rho := by
  let Ibar : Finset m := Finset.univ.filter fun i ↦ vbar i = 1
  let F : Set (n → ℝ) := ⋂ i ∈ Ibar, facetSet A b i
  rw [isIOMipFeasible_iff] at hmip
  rcases hmip with ⟨_, _, hconA, _, _⟩
  have hk_mem : xhat k - epsbar k ∈ F := by
    rw [Set.mem_iInter₂]
    intro i hi
    have hi1 : vbar i = 1 := (Finset.mem_filter.mp hi).2
    rw [mem_facetSet_iff, isFreeIneqPrimalFeasible_iff]
    exact ⟨fun j ↦ (hconA j k).1, le_antisymm (by simpa [hi1] using (hconA i k).2) (hconA i k).1⟩
  have hFne : F.Nonempty := ⟨xhat k - epsbar k, hk_mem⟩
  have hopt_eq : freeIneqOptSet A b cbar = F := freeIneqOptSet_eq_iInter_facetSet hIne hpos hc hFne
  have hFcomp : IsCompact F := hopt_eq ▸ Metric.isCompact_of_isClosed_isBounded
    (isClosed_freeIneqOptSet A b cbar)
    (hbd.subset (freeIneqOptSet_subset_freeIneqFeasibleSet A b cbar))
  have hcont : Continuous fun x : n → ℝ ↦ ‖WithLp.toLp l (xhat k - x)‖ :=
    ((PiLp.lipschitzWith_toLp l (fun _ : n ↦ ℝ)).continuous.comp
      (continuous_const.sub continuous_id)).norm
  obtain ⟨xtilde, hxtilde, hxtilde_min⟩ := hFcomp.exists_isMinOn hFne hcont.continuousOn
  have hsInf_eq :
      ‖WithLp.toLp l (xhat k - xtilde)‖ =
        sInf ((fun x : n → ℝ ↦ ‖WithLp.toLp l (xhat k - x)‖) '' F) :=
    le_antisymm (le_csInf (hFne.image _) fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ hxtilde_min hx)
      (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨xtilde, hxtilde, rfl⟩)
  rw [← hsInf_eq, forStabAt_le_iff hbd (hopt_eq ▸ hFne)]
  intro x hx
  rw [hopt_eq] at hx
  have hadd : WithLp.toLp l (xhat k - x) =
      WithLp.toLp l (xhat k - xtilde) + WithLp.toLp l (xtilde - x) := by ext j; simp
  have htri := (hadd ▸ norm_add_le (WithLp.toLp l (xhat k - xtilde)) (WithLp.toLp l (xtilde - x)))
  have hinf : ‖WithLp.toLp l (xtilde - x)‖ ≤ Ibar.inf' hIne rho :=
    Finset.le_inf' hIne rho fun i hi ↦
      hrho i hi xtilde ((Set.mem_iInter₂.mp hxtilde) i hi) x ((Set.mem_iInter₂.mp hx) i hi)
  linarith

/-- Worst-case over `Sbar = {k | ubar k = 1}` corollary of Proposition 10 (`lemma:FS_bound`,
`L1443–1445`). -/
theorem prop_FS_bound_sup {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {vbar : m → ℝ} {ubar : kIdx → ℝ} {epsbar : kIdx → n → ℝ}
    {lam : m → ℝ} {cbar : n → ℝ} {rho : m → ℝ}
    (hmip : IsIOMipFeasible l A b xhat τ θ M1 M2 vbar ubar epsbar)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hIne : (Finset.univ.filter fun i : m ↦ vbar i = 1).Nonempty)
    (hSne : (Finset.univ.filter fun k : kIdx ↦ ubar k = 1).Nonempty)
    (hpos : ∀ i ∈ Finset.univ.filter (fun i : m ↦ vbar i = 1), 0 < lam i)
    (hc : cbar = ∑ i ∈ Finset.univ.filter (fun i : m ↦ vbar i = 1), lam i • A i)
    (hrho : ∀ i ∈ Finset.univ.filter (fun i : m ↦ vbar i = 1),
      ∀ x₁ ∈ facetSet A b i, ∀ x₂ ∈ facetSet A b i, ‖WithLp.toLp l (x₁ - x₂)‖ ≤ rho i) :
    (Finset.univ.filter fun k : kIdx ↦ ubar k = 1).sup' hSne (forStabAt l A b xhat cbar) ≤
      (Finset.univ.filter fun k : kIdx ↦ ubar k = 1).sup' hSne
          (fun k ↦ sInf ((fun x : n → ℝ ↦ ‖WithLp.toLp l (xhat k - x)‖) ''
            (⋂ i ∈ Finset.univ.filter (fun i : m ↦ vbar i = 1), facetSet A b i))) +
        (Finset.univ.filter fun i : m ↦ vbar i = 1).inf' hIne rho := by
  rw [Finset.sup'_le_iff]
  intro k hk
  have h1 := prop_FS_bound (k := k) hmip hbd hIne hpos hc hrho
  have h2 := Finset.le_sup' (fun k' : kIdx ↦
    sInf ((fun x : n → ℝ ↦ ‖WithLp.toLp l (xhat k' - x)‖) ''
      (⋂ i ∈ Finset.univ.filter (fun i : m ↦ vbar i = 1), facetSet A b i))) hk
  linarith

/-- Observation-wise `ℓ = ∞` `2n`-LP identity (`L1448–1449`): for nonempty bounded
`freeIneqOptSet A b c`, `forStabAt ⊤ A b xhat c k` equals the maximum over `j : n` of
`z^{(1)}_{kj} = sup_{x ∈ X^*(c)} (x_j - xhat^k_j)` and `z^{(2)}_{kj} = sup (xhat^k_j - x_j)`.
-/
theorem forStabAt_top_eq_twoN_LPs {m n kIdx : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (xhat : kIdx → n → ℝ) (c : n → ℝ) (k : kIdx)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hopt : (freeIneqOptSet A b c).Nonempty) :
    forStabAt ⊤ A b xhat c k =
      ⨆ j : n,
        max (sSup ((fun x : n → ℝ ↦ x j - xhat k j) '' freeIneqOptSet A b c))
          (sSup ((fun x : n → ℝ ↦ xhat k j - x j) '' freeIneqOptSet A b c)) := by
  by_cases hn : Nonempty n
  · obtain ⟨R, _, hR⟩ := exists_sup_bound_of_isBounded hbd
    let f : n → ℝ := fun j ↦
      max (sSup ((fun x : n → ℝ ↦ x j - xhat k j) '' freeIneqOptSet A b c))
        (sSup ((fun x : n → ℝ ↦ xhat k j - x j) '' freeIneqOptSet A b c))
    change forStabAt ⊤ A b xhat c k = ⨆ j : n, f j
    have hbdd_z1 : ∀ j : n,
        BddAbove ((fun x : n → ℝ ↦ x j - xhat k j) '' freeIneqOptSet A b c) := fun j ↦
      ⟨R + |xhat k j|, by
        rintro _ ⟨x, hx, rfl⟩
        have hxR := hR x (freeIneqOptSet_subset_freeIneqFeasibleSet A b c hx) j
        linarith [le_abs_self (x j), neg_le_abs (xhat k j)]⟩
    have hbdd_z2 : ∀ j : n,
        BddAbove ((fun x : n → ℝ ↦ xhat k j - x j) '' freeIneqOptSet A b c) := fun j ↦
      ⟨|xhat k j| + R, by
        rintro _ ⟨x, hx, rfl⟩
        have hxR := hR x (freeIneqOptSet_subset_freeIneqFeasibleSet A b c hx) j
        linarith [le_abs_self (xhat k j), neg_le_abs (x j)]⟩
    apply le_antisymm
    · rw [forStabAt_le_iff hbd hopt]
      intro x hx
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun j ↦ ?_
      have habs : ‖(WithLp.toLp ⊤ (xhat k - x)).ofLp j‖ =
          max (x j - xhat k j) (xhat k j - x j) := by
        change ‖xhat k j - x j‖ = _
        rw [Real.norm_eq_abs, abs_sub_comm, abs_eq_max_neg, neg_sub]
      have hle_max : ‖(WithLp.toLp ⊤ (xhat k - x)).ofLp j‖ ≤ f j :=
        habs ▸ max_le_max (le_csSup (hbdd_z1 j) ⟨x, hx, rfl⟩) (le_csSup (hbdd_z2 j) ⟨x, hx, rfl⟩)
      exact hle_max.trans (le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) j)
    · refine ciSup_le fun j ↦ max_le ?_ ?_
      · refine csSup_le (hopt.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have h1 : x j - xhat k j ≤ ‖(WithLp.toLp ⊤ (xhat k - x)).ofLp j‖ := by
          change x j - xhat k j ≤ ‖xhat k j - x j‖
          rw [Real.norm_eq_abs, abs_sub_comm]; exact le_abs_self _
        exact h1.trans ((PiLp.norm_apply_le (WithLp.toLp ⊤ (xhat k - x)) j).trans
          (norm_sub_le_forStabAt hbd hx))
      · refine csSup_le (hopt.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have h2 : xhat k j - x j ≤ ‖(WithLp.toLp ⊤ (xhat k - x)).ofLp j‖ := by
          change xhat k j - x j ≤ ‖xhat k j - x j‖
          rw [Real.norm_eq_abs]; exact le_abs_self _
        exact h2.trans ((PiLp.norm_apply_le (WithLp.toLp ⊤ (xhat k - x)) j).trans
          (norm_sub_le_forStabAt hbd hx))
  · rw [not_nonempty_iff] at hn
    have ⟨x₀, hx₀⟩ := hopt
    have hL : forStabAt ⊤ A b xhat c k = 0 := by
      rw [forStabAt_def]
      refine le_antisymm
        (csSup_le (Set.Nonempty.image (fun x : n → ℝ ↦ ‖WithLp.toLp ⊤ (xhat k - x)‖) hopt) ?_)
        ((norm_nonneg (WithLp.toLp ⊤ (xhat k - x₀))).trans
          (le_csSup (forStabAt_bddAbove ⊤ A b xhat c k hbd) ⟨x₀, hx₀, rfl⟩))
      rintro _ ⟨x, _, rfl⟩
      dsimp only
      rw [norm_toLp_eq_zero_of_isEmpty]
    rw [hL]; simp

/-- For nonempty bounded `freeIneqOptSet A b c` and `1 ≤ l`, `forStab` equals `⨆ k, forStabAt`. -/
theorem forStab_eq_iSup_forStabAt {m n kIdx : Type*} [Fintype n] [Finite kIdx]
    (l : ENNReal) [Fact (1 ≤ l)] {A : Matrix m n ℝ} {b : m → ℝ}
    (xhat : kIdx → n → ℝ) (c : n → ℝ)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hopt : (freeIneqOptSet A b c).Nonempty) :
    forStab l A b xhat c = ⨆ k : kIdx, forStabAt l A b xhat c k := by
  by_cases hk : Nonempty kIdx
  · obtain ⟨k₀⟩ := hk
    have : Nonempty kIdx := ⟨k₀⟩
    have ⟨x₀, hx₀⟩ := hopt
    have hne : {r : ℝ | ∃ k : kIdx, ∃ x ∈ freeIneqOptSet A b c,
        r = ‖WithLp.toLp l (xhat k - x)‖}.Nonempty :=
      ⟨‖WithLp.toLp l (xhat k₀ - x₀)‖, k₀, x₀, hx₀, rfl⟩
    have hbdd_sup : BddAbove (Set.range fun k : kIdx ↦ forStabAt l A b xhat c k) :=
      Set.Finite.bddAbove (Set.finite_range _)
    apply le_antisymm
    · rw [forStab_def]
      refine csSup_le hne ?_
      rintro _ ⟨k, x, hx, rfl⟩
      exact (norm_sub_le_forStabAt hbd hx).trans (le_ciSup hbdd_sup k)
    · refine ciSup_le fun k ↦ ?_
      rw [forStabAt_def]
      refine csSup_le (Set.Nonempty.image _ hopt) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [forStab_def]
      obtain ⟨M, hM⟩ := hbdd_sup
      refine le_csSup ⟨M, ?_⟩ ⟨k, x, hx, rfl⟩
      rintro _ ⟨k', x', hx', rfl⟩
      exact (norm_sub_le_forStabAt hbd hx').trans (hM ⟨k', rfl⟩)
  · rw [not_nonempty_iff] at hk
    have : IsEmpty kIdx := hk
    have hL : forStab l A b xhat c = 0 := by
      rw [forStab_def]
      have hemp : {r : ℝ | ∃ k : kIdx, ∃ x ∈ freeIneqOptSet A b c,
          r = ‖WithLp.toLp l (xhat k - x)‖} = ∅ := by ext r; simp
      rw [hemp, Real.sSup_empty]
    rw [hL]; simp

/-- Global `ℓ = ∞` `2n`-LP identity (`L1448–1449`): `forStab ⊤ A b xhat c` equals the supremum
over `k : kIdx` and `j : n` of `max z^{(1)}_{kj} z^{(2)}_{kj}`. -/
theorem forStab_top_eq_twoN_LPs {m n kIdx : Type*} [Fintype n] [Finite kIdx]
    {A : Matrix m n ℝ} {b : m → ℝ} (xhat : kIdx → n → ℝ) (c : n → ℝ)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hopt : (freeIneqOptSet A b c).Nonempty) :
    forStab ⊤ A b xhat c =
      ⨆ k : kIdx, ⨆ j : n,
        max (sSup ((fun x : n → ℝ ↦ x j - xhat k j) '' freeIneqOptSet A b c))
          (sSup ((fun x : n → ℝ ↦ xhat k j - x j) '' freeIneqOptSet A b c)) := by
  rw [forStab_eq_iSup_forStabAt ⊤ xhat c hbd hopt]
  exact iSup_congr fun k ↦ forStabAt_top_eq_twoN_LPs xhat c k hbd hopt

/-- Subset `Sbar` `ℓ = ∞` `2n`-LP identity (`L1448–1449`): for any nonempty `Sbar : Finset kIdx`,
`Sbar.sup' hSne (forStabAt ⊤ A b xhat c)` equals `Sbar.sup' hSne` of the `2n`-LP maxima. -/
theorem sup'_forStabAt_top_eq_twoN_LPs {m n kIdx : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (xhat : kIdx → n → ℝ) (c : n → ℝ)
    {Sbar : Finset kIdx} (hSne : Sbar.Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hopt : (freeIneqOptSet A b c).Nonempty) :
    Sbar.sup' hSne (forStabAt ⊤ A b xhat c) =
      Sbar.sup' hSne (fun k ↦ ⨆ j : n,
        max (sSup ((fun x : n → ℝ ↦ x j - xhat k j) '' freeIneqOptSet A b c))
          (sSup ((fun x : n → ℝ ↦ xhat k j - x j) '' freeIneqOptSet A b c))) :=
  Finset.sup'_congr hSne rfl fun k _ ↦ forStabAt_top_eq_twoN_LPs xhat c k hbd hopt

end ForwardStabilityBounds

end Papers.arxiv_1908_02376
