module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Licio Romao, Kostas Margellos, Giuseppe
   Notarstefano, Antonis Papachristodoulou, "Subgradient averaging for multi-agent optimisation
   with different constraint sets", arXiv:1909.04351v2, https://arxiv.org/abs/1909.04351. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1909_04351.Convergence
public import Papers.arxiv_1909_04351.ConvergenceRate
public import Papers.arxiv_1909_04351.QuadraticBenchmark

/-!
# Trajectory Existence and Communication Network Families

This module constructs distributed subgradient averaging trajectories for general convex compact
multi-agent problems, verifies the infinitely-often and periodic strong connectivity hypotheses on
standard time-invariant and time-varying mixing matrix families, and proves a joint convergence
wrapper under infinitely-often strong connectivity:

1. General trajectory existence (`exists_alg1Trajectory`).
2. Complete two-agent averaging (`avgMatrixTwo`), general `m`-agent complete averaging
   (`completeAvgMatrix`), time-varying periodic complete averaging (`periodicCompleteMatrix`), and
   the lazy periodic three-agent network (`Matrix.lazyPeriodicFinThree`).
3. Combined asymptotic iterate convergence and `O(log k / √k)` running-average convergence rate
   under infinitely-often strong connectivity (`infOften_alg1_convergence`).

## Main declarations

* `exists_alg1Trajectory`, `infOftenStronglyConnected_avgMatrixTwo`,
  `networkWeightAssump_avgMatrixTwo`, `completeAvgMatrix`, `completeAvgMatrix_def`,
  `completeAvgMatrix_apply`, `networkWeightAssump_completeAvgMatrix`, `periodicCompleteMatrix`,
  `periodicCompleteMatrix_def`, `periodicCompleteMatrix_apply`,
  `infOftenStronglyConnected_periodicCompleteMatrix`, `networkWeightAssump_periodicCompleteMatrix`,
  `infOftenStronglyConnected_lazyPeriodicFinThree`, `networkWeightAssump_lazyPeriodicFinThree`,
  `infOften_alg1_convergence`.

## Source correspondence

Formalizes trajectory existence for Algorithm 1, the network weight assumptions (Assumption 2), and
the time-varying network setups used in Section 5 of Romao, Margellos, Notarstefano, and
Papachristodoulou (`arXiv:1909.04351v2`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1909_04351

/-! ### 1. Trajectory Existence and Network Families -/

section TrajectoryAndNetworks

/-- Every convex compact multi-agent problem admits a distributed subgradient averaging trajectory
(`IsAlg1Trajectory`) initialized at any locally feasible point `x₀`. -/
theorem exists_alg1Trajectory {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (c : ℕ → ℝ)
    (hprob : ConvexCompactProblem f X)
    {x₀ : Fin m → EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ i, x₀ i ∈ X i) :
    ∃ x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧ IsAlg1Trajectory f X A c x z g d := by
  let stepX : ℕ → (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → EuclideanSpace ℝ (Fin n)) :=
    fun k xk ↦
      let zk : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ ∑ j, A k i j • xk j
      let gk : Fin m → EuclideanSpace ℝ (Fin n) :=
        fun i ↦ (convex_hilbertSubdiff_nonempty (hprob.convexOn i) (zk i)).some
      let dk : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ ∑ j, A k i j • gk j
      fun i ↦ Optimization.metricProj (X i) (zk i - c k • dk i)
  let x : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := Nat.rec x₀ stepX
  let z : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k i ↦ ∑ j, A k i j • x k j
  let g : ℕ → Fin m → EuclideanSpace ℝ (Fin n) :=
    fun k i ↦ (convex_hilbertSubdiff_nonempty (hprob.convexOn i) (z k i)).some
  let d : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k i ↦ ∑ j, A k i j • g k j
  exact ⟨x, z, g, d, rfl, hx₀, fun _ _ ↦ rfl,
    fun k i ↦ (convex_hilbertSubdiff_nonempty (hprob.convexOn i) (z k i)).some_mem,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The constant two-agent averaging network `fun _ ↦ avgMatrixTwo` is infinitely-often strongly
connected with uniform bound `T = 1`. -/
theorem infOftenStronglyConnected_avgMatrixTwo :
    InfOftenStronglyConnected (fun _ ↦ avgMatrixTwo) 1 := by
  have hpos : ∀ i j : Fin 2, 0 < avgMatrixTwo i j := fun i j ↦ by
    rw [avgMatrixTwo_apply]
    norm_num
  refine ⟨le_rfl, fun u v ↦ Relation.ReflTransGen.single ?_, fun p _ _ ↦ ?_⟩
  · simp only [Digraph.ofArcSet_adj, mem_infOftenArcs_iff]
    exact fun K ↦ ⟨K, le_rfl, hpos v u⟩
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hpos p.2 p.1⟩

/-- The constant two-agent averaging network satisfies `NetworkWeightAssump` with period `1` and
lower weight bound `1 / 2`. -/
theorem networkWeightAssump_avgMatrixTwo :
    NetworkWeightAssump (fun _ ↦ avgMatrixTwo) 1 (1 / 2) := by
  refine NetworkWeightAssump.of_infOften (by norm_num) (by norm_num) (fun _ ↦ ?_)
    (fun _ _ ↦ by rw [avgMatrixTwo_apply]) (fun _ _ _ _ ↦ by rw [avgMatrixTwo_apply])
    infOftenStronglyConnected_avgMatrixTwo
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by rw [avgMatrixTwo_apply]; norm_num, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [Fin.sum_univ_two, avgMatrixTwo_apply]; norm_num
  · simp only [Fin.sum_univ_two, avgMatrixTwo_apply]; norm_num

/-- Complete-graph uniform averaging matrix on `m` agents with entries `(m : ℝ)⁻¹`. -/
@[expose] noncomputable def completeAvgMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun _ _ ↦ (m : ℝ)⁻¹

/-- Definitional unfolding of `completeAvgMatrix`. -/
theorem completeAvgMatrix_def (m : ℕ) :
    completeAvgMatrix m = Matrix.of fun _ _ ↦ (m : ℝ)⁻¹ := rfl

/-- Entry evaluation of `completeAvgMatrix`. -/
@[simp, grind =]
theorem completeAvgMatrix_apply (m : ℕ) (i j : Fin m) :
    completeAvgMatrix m i j = (m : ℝ)⁻¹ := rfl

private lemma completeAvgMatrix_mem_doublyStochastic {m : ℕ} [NeZero m] :
    completeAvgMatrix m ∈ doublyStochastic ℝ (Fin m) := by
  rw [mem_doublyStochastic_iff_sum]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  refine ⟨fun _ _ ↦ by simp, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm_ne]
  · simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm_ne]

/-- For `2 ≤ m`, the constant complete-graph averaging matrix satisfies `NetworkWeightAssump`
with period `1` and weight lower bound `(m : ℝ)⁻¹`. -/
theorem networkWeightAssump_completeAvgMatrix {m : ℕ} (hm : 2 ≤ m) :
    NetworkWeightAssump (fun _ ↦ completeAvgMatrix m) 1 (m : ℝ)⁻¹ := by
  have _ : NeZero m := ⟨by omega⟩
  have hm_gt : (1 : ℝ) < m := by exact_mod_cast hm
  have hη₀ : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hη₁ : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm_gt
  refine ⟨hη₀, hη₁, fun _ ↦ completeAvgMatrix_mem_doublyStochastic,
    fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
    ⟨le_rfl, fun _ _ _ ↦ Relation.ReflTransGen.single ?_⟩⟩
  simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc]
  exact ⟨1, ⟨le_rfl, le_rfl⟩, by simpa only [completeAvgMatrix_apply] using hη₀⟩

/-- Time-varying `T`-periodic averaging network on `m` agents that performs complete averaging
`completeAvgMatrix m` when `k % T = 0` and holds local states (`1`) otherwise. -/
@[expose] noncomputable def periodicCompleteMatrix (m T : ℕ) (k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  if k % T = 0 then completeAvgMatrix m else 1

/-- Definitional unfolding of `periodicCompleteMatrix`. -/
theorem periodicCompleteMatrix_def (m T k : ℕ) :
    periodicCompleteMatrix m T k = if k % T = 0 then completeAvgMatrix m else 1 := rfl

/-- Entry evaluation of `periodicCompleteMatrix`. -/
@[simp, grind =]
theorem periodicCompleteMatrix_apply (m T k : ℕ) (i j : Fin m) :
    periodicCompleteMatrix m T k i j =
      if k % T = 0 then (m : ℝ)⁻¹ else if i = j then 1 else 0 := by
  by_cases hk : k % T = 0 <;> simp [periodicCompleteMatrix_def, hk, Matrix.one_apply]

/-- For `2 ≤ m` and `1 ≤ T`, `periodicCompleteMatrix m T` is infinitely-often strongly connected
with uniform inter-communication bound `T`. -/
theorem infOftenStronglyConnected_periodicCompleteMatrix {m T : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T) :
    InfOftenStronglyConnected (periodicCompleteMatrix m T) T := by
  have hm_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  have harc : ∀ u v : Fin m, (u, v) ∈ infOftenArcs (periodicCompleteMatrix m T) := by
    intro u v K
    refine ⟨K * T, Nat.le_mul_of_pos_right K hT, ?_⟩
    simp [Nat.mul_mod_left, hm_pos]
  refine ⟨hT, fun u v ↦ Relation.ReflTransGen.single ?_, fun p _ k ↦ ?_⟩
  · simpa only [Digraph.ofArcSet_adj] using harc u v
  · let l : ℕ := T - k % T
    have hmod_lt : k % T < T := Nat.mod_lt k hT
    have hl_mem : l ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le T (k % T)⟩
    have hdiv_mod : (k + l) % T = 0 := by
      have hkl : k + l = T * (k / T + 1) := by
        have hdm := Nat.div_add_mod k T
        dsimp only [l]
        calc k + (T - k % T) = (T * (k / T) + k % T) + (T - k % T) := by rw [hdm]
          _ = T * (k / T) + T := by omega
          _ = T * (k / T + 1) := by ring
      rw [hkl, Nat.mul_mod_right]
    refine ⟨l, hl_mem, ?_⟩
    simp [hdiv_mod, hm_pos]

/-- For `2 ≤ m` and `1 ≤ T`, `periodicCompleteMatrix m T` satisfies `NetworkWeightAssump` with
period `T` and lower weight threshold `(m : ℝ)⁻¹`. -/
theorem networkWeightAssump_periodicCompleteMatrix {m T : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T) :
    NetworkWeightAssump (periodicCompleteMatrix m T) T (m : ℝ)⁻¹ := by
  have _ : NeZero m := ⟨by omega⟩
  have hm_gt : (1 : ℝ) < m := by exact_mod_cast hm
  have hη₀ : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hη₁ : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm_gt
  refine NetworkWeightAssump.of_infOften hη₀ hη₁ (fun k ↦ ?_) (fun k i ↦ ?_)
    (fun k i j hij ↦ ?_) (infOftenStronglyConnected_periodicCompleteMatrix hm hT)
  · rw [periodicCompleteMatrix_def]
    split_ifs
    · exact completeAvgMatrix_mem_doublyStochastic
    · exact one_mem _
  · by_cases hk : k % T = 0 <;> simp [hk, hη₁.le]
  · by_cases hk : k % T = 0
    · simp [hk]
    · simp only [periodicCompleteMatrix_apply, hk, ↓reduceIte] at hij ⊢
      split_ifs at hij ⊢
      · exact hη₁.le
      · exact absurd hij (lt_irrefl 0)

private lemma lazyPeriodicFinThree_eq_of_even_iff {k₁ k₂ : ℕ} (h : Even k₁ ↔ Even k₂) :
    Matrix.lazyPeriodicFinThree k₁ = Matrix.lazyPeriodicFinThree k₂ := by
  rw [Matrix.lazyPeriodicFinThree_def, Matrix.lazyPeriodicFinThree_def]
  by_cases hk₁ : Even k₁
  · have hk₂ : Even k₂ := h.mp hk₁
    simp only [hk₁, hk₂, ↓reduceIte]
  · have hk₂ : ¬ Even k₂ := fun h2 ↦ hk₁ (h.mpr h2)
    simp only [hk₁, hk₂, ↓reduceIte]

/-- The lazy periodic three-agent network `Matrix.lazyPeriodicFinThree` is infinitely-often
strongly connected with uniform inter-communication bound `T = 2`. -/
theorem infOftenStronglyConnected_lazyPeriodicFinThree :
    InfOftenStronglyConnected Matrix.lazyPeriodicFinThree 2 := by
  have hconn := (Matrix.lazyPeriodicFinThree_properties (E := ℝ)).2.2.2.1
  have harc_sub : ∀ {k₀ : ℕ} {i j : Fin 3},
      0 < Matrix.lazyPeriodicFinThree k₀ i j →
      (j, i) ∈ infOftenArcs Matrix.lazyPeriodicFinThree := by
    intro k₀ i j hij K
    by_cases hev : Even k₀
    · refine ⟨2 * K, by omega, ?_⟩
      rw [lazyPeriodicFinThree_eq_of_even_iff (iff_of_true (even_two_mul K) hev)]
      exact hij
    · refine ⟨2 * K + 1, by omega, ?_⟩
      have hodd : ¬ Even (2 * K + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr (even_two_mul K)
      rw [lazyPeriodicFinThree_eq_of_even_iff (iff_of_false hodd hev)]
      exact hij
  refine ⟨by norm_num, (hconn.isStronglyConnected 0).mono fun u v huv ↦ ?_, fun p hp k ↦ ?_⟩
  · simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc] at huv
    obtain ⟨_, _, hlpos⟩ := huv
    simpa only [Digraph.ofArcSet_adj] using harc_sub hlpos
  · obtain ⟨k₀, -, hk₀⟩ := (mem_infOftenArcs_iff.mp hp) 0
    by_cases hev0 : Even k₀
    · by_cases hev1 : Even (k + 1)
      · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, ?_⟩
        rw [lazyPeriodicFinThree_eq_of_even_iff (iff_of_true hev1 hev0)]
        exact hk₀
      · have hev2 : Even (k + 2) := by
          rw [show k + 2 = (k + 1) + 1 by omega, Nat.even_add_one]
          exact hev1
        refine ⟨2, Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩, ?_⟩
        rw [lazyPeriodicFinThree_eq_of_even_iff (iff_of_true hev2 hev0)]
        exact hk₀
    · by_cases hev1 : Even (k + 1)
      · have hodd2 : ¬ Even (k + 2) := by
          rw [show k + 2 = (k + 1) + 1 by omega, Nat.even_add_one]
          exact not_not.mpr hev1
        refine ⟨2, Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩, ?_⟩
        rw [lazyPeriodicFinThree_eq_of_even_iff (iff_of_false hodd2 hev0)]
        exact hk₀
      · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, ?_⟩
        rw [lazyPeriodicFinThree_eq_of_even_iff (iff_of_false hev1 hev0)]
        exact hk₀

/-- The lazy periodic three-agent network `Matrix.lazyPeriodicFinThree` satisfies
`NetworkWeightAssump` with period `T = 2` and lower weight bound `1 / 2`. -/
theorem networkWeightAssump_lazyPeriodicFinThree :
    NetworkWeightAssump Matrix.lazyPeriodicFinThree 2 (1 / 2) := by
  have hprops := Matrix.lazyPeriodicFinThree_properties (E := ℝ)
  exact ⟨by norm_num, by norm_num, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1⟩

/-- Combined trajectory existence, asymptotic iterate convergence, and `O(log k / √k)`
running-average convergence rate under infinitely-often strong connectivity for any
`ConvexCompactProblem`. -/
theorem infOften_alg1_convergence {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hprob : ConvexCompactProblem f X)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hds : ∀ k, A k ∈ doublyStochastic ℝ (Fin m))
    (hdiag : ∀ k i, η ≤ A k i i) (hpos : ∀ k i j, 0 < A k i j → η ≤ A k i j)
    (hinf : InfOftenStronglyConnected A T)
    {step : ℕ → ℝ} (hstep : IsIterateStepSize step) {ηStep : ℝ} (hηStep : 0 < ηStep)
    {x₀ : Fin m → EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ i, x₀ i ∈ X i) :
    (∃ x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧ IsAlg1Trajectory f X A step x z g d ∧
      ∃ xStar, IsMinimizer f X xStar ∧
        ∀ i : Fin m, Filter.Tendsto (fun k ↦ ‖x k i - xStar‖) Filter.atTop (nhds 0)) ∧
    (∃ x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧ IsAlg1Trajectory f X A (sqrtStepSize ηStep) x z g d ∧
      (∃ C > 0, ∀ i j : Fin m, ∀ k ≥ 2,
        ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖ ≤
          C * (Real.log k / Real.sqrt k)) ∧
      (∀ i j : Fin m,
        Filter.Tendsto
          (fun k ↦ ‖runningAvg (sqrtStepSize ηStep) x k i -
            runningAvg (sqrtStepSize ηStep) x k j‖)
          Filter.atTop (nhds 0)) ∧
      (∀ i : Fin m, ∀ a : EuclideanSpace ℝ (Fin n),
        MapClusterPt a Filter.atTop (fun k ↦ runningAvg (sqrtStepSize ηStep) x k i) →
          a ∈ feasibleSet X) ∧
      (∃ B₁ > 0, ∃ B₂ > 0, ∀ {xStar : EuclideanSpace ℝ (Fin n)}, IsMinimizer f X xStar →
        ∀ k ≥ 1,
          |∑ i, f i (runningAvg (sqrtStepSize ηStep) x k i) - totalObj f xStar| ≤
            B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k))) := by
  obtain ⟨x₁, z₁, g₁, d₁, hx₁0, htraj₁⟩ := exists_alg1Trajectory A step hprob hx₀
  obtain ⟨x₂, z₂, g₂, d₂, hx₂0, htraj₂⟩ :=
    exists_alg1Trajectory A (sqrtStepSize ηStep) hprob hx₀
  exact ⟨⟨x₁, z₁, g₁, d₁, hx₁0, htraj₁,
      theo1_convergence_of_infOften hprob hη₀ hη₁ hds hdiag hpos hinf hstep htraj₁⟩,
    ⟨x₂, z₂, g₂, d₂, hx₂0, htraj₂,
      theo2_of_infOften hprob hη₀ hη₁ hds hdiag hpos hinf hηStep htraj₂⟩⟩

end TrajectoryAndNetworks

end Papers.arxiv_1909_04351
