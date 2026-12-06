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

public import Papers.arxiv_1909_04351.NetworkExamples

/-!
# Regularized `ℓ₂-ℓ₁` Regression and Joint Intended-Domain Witnesses

This module formalizes the Section 5.3 regularized `ℓ₂-ℓ₁` linear regression problem over
heterogeneous box constraints and the three-agent joint intended-domain witness:

1. **Regularized `ℓ₂-ℓ₁` linear regression**: box constraint sets (`boxSet`), distributed local
   objectives (`regL2L1SymObj`), convergence theorems, and the `m = 300, n = 10` time-varying
   instance (`periodicCompleteMatrix 300 4`, step size `k ↦ (1 / 5) / (k + 1)`).
2. **Joint non-degenerate intended-domain witness**: `m = 3`, `n = 2` nonsmooth local objectives,
   distinct box constraints, out-of-feasible-set initializations, and `Matrix.lazyPeriodicFinThree`.

## Main declarations

* `boxSet`, `regL2L1SymObj`, `totalObj_regL2L1SymObj`, `boxSet_isCompact`, `boxSet_convex`,
  `interior_feasibleSet_boxSet_nonempty`, `interior_feasibleSet_boxSet_nonempty_of_sup_lt_inf`,
  `convexOn_regL2L1SymObj`, `regL2L1Sym_convexCompactProblem`, `regL2L1_convergence`,
  `regL2L1_example3_300_10`.
* `jointWitnessF`, `jointWitnessL`, `jointWitnessU`, `jointWitnessX`, `jointWitnessX0`,
  `jointWitness_convexCompactProblem`, `jointWitness_convergence`.

## Source correspondence

Formalizes Section 5.3 (Equation (7), `m = 300, n = 10`, `c(k) = 0.2 / (k + 1)`) of Romao,
Margellos, Notarstefano, and Papachristodoulou (`arXiv:1909.04351v2`), building on trajectory
existence and network families in `NetworkExamples.lean`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1909_04351

/-! ### 1. Regularized `ℓ₂-ℓ₁` Linear Regression on Heterogeneous Boxes -/

section Example3

/-- Closed coordinatewise box `{x | ∀ j, l j ≤ x j ∧ x j ≤ u j}` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def boxSet {n : ℕ} (l u : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j, l j ≤ x j ∧ x j ≤ u j}

/-- Definitional unfolding of `boxSet`. -/
theorem boxSet_def {n : ℕ} (l u : Fin n → ℝ) :
    boxSet l u = {x : EuclideanSpace ℝ (Fin n) | ∀ j, l j ≤ x j ∧ x j ≤ u j} := rfl

/-- Membership characterization for `boxSet`. -/
@[simp, grind =]
theorem mem_boxSet_iff {n : ℕ} {l u : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxSet l u ↔ ∀ j, l j ≤ x j ∧ x j ≤ u j :=
  Iff.rfl

/-- Symmetric local splitting of the `ℓ₂-ℓ₁` regularized regression objective:
`(y i - ⟪b i, x⟫_ℝ) ^ 2 + (lam / m) * ∑ j, |x j|`. -/
@[expose] noncomputable def regL2L1SymObj {m n : ℕ} (y : Fin m → ℝ)
    (b : Fin m → EuclideanSpace ℝ (Fin n)) (lam : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (y i - ⟪b i, x⟫_ℝ) ^ 2 + (lam / (m : ℝ)) * ∑ j, |x j|

/-- Definitional unfolding of `regL2L1SymObj`. -/
theorem regL2L1SymObj_def {m n : ℕ} (y : Fin m → ℝ)
    (b : Fin m → EuclideanSpace ℝ (Fin n)) (lam : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    regL2L1SymObj y b lam i x = (y i - ⟪b i, x⟫_ℝ) ^ 2 + (lam / (m : ℝ)) * ∑ j, |x j| := rfl

/-- Evaluation formula for `regL2L1SymObj`. -/
@[simp, grind =]
theorem regL2L1SymObj_apply {m n : ℕ} (y : Fin m → ℝ)
    (b : Fin m → EuclideanSpace ℝ (Fin n)) (lam : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    regL2L1SymObj y b lam i x = (y i - ⟪b i, x⟫_ℝ) ^ 2 + (lam / (m : ℝ)) * ∑ j, |x j| := rfl

/-- Total objective of `regL2L1SymObj` equals the `ℓ₂-ℓ₁` regularized regression objective when
`1 ≤ m`. -/
theorem totalObj_regL2L1SymObj {m n : ℕ} [NeZero m] (y : Fin m → ℝ)
    (b : Fin m → EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    totalObj (regL2L1SymObj y b lam) x =
      (∑ i, (y i - ⟪b i, x⟫_ℝ) ^ 2) + lam * ∑ j, |x j| := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [totalObj_apply]
  simp only [regL2L1SymObj_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  field_simp [hm_ne]

/-- Every coordinate box `boxSet l u` in `EuclideanSpace ℝ (Fin n)` is compact. -/
theorem boxSet_isCompact {n : ℕ} (l u : Fin n → ℝ) : IsCompact (boxSet l u) := by
  have hclosed : IsClosed (boxSet l u) := by
    rw [show boxSet l u = ⋂ j : Fin n,
        {x : EuclideanSpace ℝ (Fin n) | l j ≤ x j} ∩
          {x : EuclideanSpace ℝ (Fin n) | x j ≤ u j} by
      ext x
      simp only [mem_boxSet_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]]
    refine isClosed_iInter fun j ↦ ?_
    have hj := PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin n ↦ ℝ) j
    exact (isClosed_le continuous_const hj).inter (isClosed_le hj continuous_const)
  let R : ℝ := Real.sqrt (∑ j : Fin n, (max |l j| |u j|) ^ 2)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset hclosed
    fun x hx ↦ ?_
  rw [mem_boxSet_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
    have hsum_nn : 0 ≤ ∑ j : Fin n, (max |l j| |u j|) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [EuclideanSpace.norm_sq_eq]
    dsimp only [R]
    rw [Real.sq_sqrt hsum_nn]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs]
    have habs : |x j| ≤ max |l j| |u j| := abs_le.mpr
      ⟨by linarith [neg_abs_le (l j), le_max_left |l j| |u j|, (hx j).1],
        by linarith [le_abs_self (u j), le_max_right |l j| |u j|, (hx j).2]⟩
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

/-- Every coordinate box `boxSet l u` in `EuclideanSpace ℝ (Fin n)` is convex. -/
theorem boxSet_convex {n : ℕ} (l u : Fin n → ℝ) : Convex ℝ (boxSet l u) := by
  intro x hx y hy a b ha hb hab
  rw [mem_boxSet_iff] at hx hy ⊢
  intro j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hl : l j = a * l j + b * l j := by rw [← add_mul, hab, one_mul]
  have hu : u j = a * u j + b * u j := by rw [← add_mul, hab, one_mul]
  exact ⟨by nlinarith [(hx j).1, (hy j).1], by nlinarith [(hx j).2, (hy j).2]⟩

/-- A family of coordinate boxes `boxSet (l i) (u i)` has nonempty feasible-set interior whenever
there exists a strictly interior point `x₀` satisfying `l i j < x₀ j < u i j` for all `i, j`. -/
theorem interior_feasibleSet_boxSet_nonempty {m n : ℕ}
    (l u : Fin m → Fin n → ℝ)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin n), ∀ i j, l i j < x₀ j ∧ x₀ j < u i j) :
    (interior (feasibleSet (fun i ↦ boxSet (l i) (u i)))).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hx₀
  let δ : ℝ :=
    if h : (Finset.univ : Finset (Fin m × Fin n)).Nonempty then
      Finset.univ.inf' h (fun p ↦ min (x₀ p.2 - l p.1 p.2) (u p.1 p.2 - x₀ p.2))
    else 1
  have hδ : 0 < δ := by
    by_cases h : (Finset.univ : Finset (Fin m × Fin n)).Nonempty
    · simp only [δ, h, ↓reduceDIte, Finset.lt_inf'_iff, Finset.mem_univ, true_implies]
      intro p
      exact lt_min (sub_pos.mpr (hx₀ p.1 p.2).1) (sub_pos.mpr (hx₀ p.1 p.2).2)
    · simp [δ, h]
  refine ⟨x₀, mem_interior.mpr ⟨Metric.ball x₀ δ, fun z hz ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self hδ⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [mem_feasibleSet_iff]
  intro i
  rw [mem_boxSet_iff]
  intro j
  have hne : (Finset.univ : Finset (Fin m × Fin n)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  have hδ_le : δ ≤ min (x₀ j - l i j) (u i j - x₀ j) := by
    simp only [δ, hne, ↓reduceDIte]
    exact Finset.inf'_le (fun p : Fin m × Fin n ↦ min (x₀ p.2 - l p.1 p.2) (u p.1 p.2 - x₀ p.2))
      (Finset.mem_univ (i, j))
  have hcoord : |z j - x₀ j| < δ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (z - x₀) j).trans_lt hz
  rw [abs_sub_lt_iff] at hcoord
  exact ⟨by linarith [hδ_le.trans (min_le_left _ _)], by linarith [hδ_le.trans (min_le_right _ _)]⟩

/-- For `1 ≤ m`, a family of coordinate boxes `boxSet (l i) (u i)` has nonempty feasible-set
interior whenever `sup_i (l i j) < inf_i (u i j)` holds in every coordinate `j`. -/
theorem interior_feasibleSet_boxSet_nonempty_of_sup_lt_inf {m n : ℕ} [NeZero m]
    (l u : Fin m → Fin n → ℝ)
    (hlu : ∀ j : Fin n,
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ l i j) <
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u i j)) :
    (interior (feasibleSet (fun i ↦ boxSet (l i) (u i)))).Nonempty := by
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦
    (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ l i j) +
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u i j)) / 2
  refine interior_feasibleSet_boxSet_nonempty l u ⟨x₀, fun i j ↦ ?_⟩
  have hsup : l i j ≤ Finset.univ.sup' Finset.univ_nonempty (fun r ↦ l r j) :=
    Finset.le_sup' (fun r ↦ l r j) (Finset.mem_univ i)
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun r ↦ u r j) ≤ u i j :=
    Finset.inf'_le (fun r ↦ u r j) (Finset.mem_univ i)
  have hlt := hlu j
  change l i j < (Finset.univ.sup' Finset.univ_nonempty (fun r ↦ l r j) +
      Finset.univ.inf' Finset.univ_nonempty (fun r ↦ u r j)) / 2 ∧
    (Finset.univ.sup' Finset.univ_nonempty (fun r ↦ l r j) +
      Finset.univ.inf' Finset.univ_nonempty (fun r ↦ u r j)) / 2 < u i j
  exact ⟨by linarith, by linarith⟩

private lemma convexOn_abs_of_affine {E : Type*} [AddCommMonoid E] [SMul ℝ E] {g : E → ℝ}
    (hg : ∀ u v (a b : ℝ), a + b = 1 → g (a • u + b • v) = a * g u + b * g v) :
    ConvexOn ℝ Set.univ (fun x ↦ |g x|) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [hg u v a b hab]
  calc |a * g u + b * g v| ≤ |a * g u| + |b * g v| := abs_add_le _ _
    _ = a * |g u| + b * |g v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a • |g u| + b • |g v| := rfl

private lemma convexOn_sq_of_affine {E : Type*} [AddCommMonoid E] [SMul ℝ E] {g : E → ℝ}
    (hg : ∀ u v (a b : ℝ), a + b = 1 → g (a • u + b • v) = a * g u + b * g v) :
    ConvexOn ℝ Set.univ (fun x ↦ g x ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [hg u v a b hab]
  have hid : a * g u ^ 2 + b * g v ^ 2 - (a * g u + b * g v) ^ 2 =
      a * b * (g u - g v) ^ 2 := by
    calc a * g u ^ 2 + b * g v ^ 2 - (a * g u + b * g v) ^ 2
        = a * (a + b) * g u ^ 2 + b * (a + b) * g v ^ 2 - (a * g u + b * g v) ^ 2 := by
          rw [hab, mul_one, mul_one]
      _ = a * b * (g u - g v) ^ 2 := by ring
  have hnn : 0 ≤ a * b * (g u - g v) ^ 2 := by positivity
  change (a * g u + b * g v) ^ 2 ≤ a * g u ^ 2 + b * g v ^ 2
  linarith

private lemma convexOn_sq_sub_inner {n : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun x ↦ (c - ⟪w, x⟫_ℝ) ^ 2) := by
  refine convexOn_sq_of_affine fun u v a b hab ↦ ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith

private lemma convexOn_abs_coord {n : ℕ} (j : Fin n) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ |x j|) :=
  convexOn_abs_of_affine fun u v a b _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma convexOn_l1Norm {n : ℕ} :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j, |x j|) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact (convexOn_abs_coord j).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab

/-- Each symmetric `ℓ₂-ℓ₁` local objective `regL2L1SymObj y b lam i` is convex on `ℝⁿ`
whenever `0 ≤ lam`. -/
theorem convexOn_regL2L1SymObj {m n : ℕ} (y : Fin m → ℝ)
    (b : Fin m → EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin m) :
    ConvexOn ℝ Set.univ (regL2L1SymObj y b lam i) := by
  have hfun : regL2L1SymObj y b lam i =
      (fun x ↦ (y i - ⟪b i, x⟫_ℝ) ^ 2) + (fun x ↦ (lam / (m : ℝ)) * ∑ j, |x j|) := by
    ext x
    simp [regL2L1SymObj_apply]
  rw [hfun]
  exact (convexOn_sq_sub_inner (y i) (b i)).add
    (convexOn_l1Norm.smul (div_nonneg hlam (Nat.cast_nonneg m)))

/-- Symmetric `ℓ₂-ℓ₁` regularized regression over heterogeneous boxes satisfies
`ConvexCompactProblem` whenever `0 ≤ lam` and the box intersection has a strict interior point. -/
theorem regL2L1Sym_convexCompactProblem {m n : ℕ}
    (y : Fin m → ℝ) (b : Fin m → EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (l u : Fin m → Fin n → ℝ)
    (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin n), ∀ i j, l i j < x₀ j ∧ x₀ j < u i j) :
    ConvexCompactProblem (regL2L1SymObj y b lam) (fun i ↦ boxSet (l i) (u i)) :=
  ⟨fun i ↦ convexOn_regL2L1SymObj y b hlam i,
    fun i ↦ ⟨boxSet_isCompact (l i) (u i), boxSet_convex (l i) (u i)⟩,
    interior_feasibleSet_boxSet_nonempty l u hx₀⟩

/-- Iterate convergence and running-average convergence rate for the symmetric `ℓ₂-ℓ₁` regularized
regression problem over heterogeneous boxes under infinitely-often strongly connected weights. -/
theorem regL2L1_convergence {m n T : ℕ} [NeZero m]
    (y : Fin m → ℝ) (b : Fin m → EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (l u : Fin m → Fin n → ℝ)
    (hx₀ : ∃ xbar : EuclideanSpace ℝ (Fin n), ∀ i j, l i j < xbar j ∧ xbar j < u i j)
    {x₀ : Fin m → EuclideanSpace ℝ (Fin n)} (hx₀_init : ∀ i, x₀ i ∈ boxSet (l i) (u i))
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hds : ∀ k, A k ∈ doublyStochastic ℝ (Fin m))
    (hdiag : ∀ k i, η ≤ A k i i) (hpos : ∀ k i j, 0 < A k i j → η ≤ A k i j)
    (hinf : InfOftenStronglyConnected A T)
    {step : ℕ → ℝ} (hstep : IsIterateStepSize step) {ηStep : ℝ} (hηStep : 0 < ηStep) :
    (∃ x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧ IsAlg1Trajectory (regL2L1SymObj y b lam) (fun i ↦ boxSet (l i) (u i))
        A step x z g d ∧
      ∃ xStar, IsMinimizer (regL2L1SymObj y b lam) (fun i ↦ boxSet (l i) (u i)) xStar ∧
        ∀ i : Fin m, Filter.Tendsto (fun k ↦ ‖x k i - xStar‖) Filter.atTop (nhds 0)) ∧
    (∃ x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧ IsAlg1Trajectory (regL2L1SymObj y b lam) (fun i ↦ boxSet (l i) (u i))
        A (sqrtStepSize ηStep) x z g d ∧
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
          a ∈ feasibleSet (fun i ↦ boxSet (l i) (u i))) ∧
      (∃ B₁ > 0, ∃ B₂ > 0, ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinimizer (regL2L1SymObj y b lam) (fun i ↦ boxSet (l i) (u i)) xStar →
        ∀ k ≥ 1,
          |∑ i, regL2L1SymObj y b lam i (runningAvg (sqrtStepSize ηStep) x k i) -
              totalObj (regL2L1SymObj y b lam) xStar| ≤
            B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k))) :=
  infOften_alg1_convergence (regL2L1Sym_convexCompactProblem y b hlam l u hx₀)
    hη₀ hη₁ hds hdiag hpos hinf hstep hηStep hx₀_init

/-- Concrete `m = 300, n = 10` regularized regression instance with time-varying network
`periodicCompleteMatrix 300 4` and harmonic step size `k ↦ (1 / 5) / (k + 1)` (together with
`sqrtStepSize (1 / 5)` for the running-average rate). -/
theorem regL2L1_example3_300_10 (y : Fin 300 → ℝ)
    (b : Fin 300 → EuclideanSpace ℝ (Fin 10)) {lam : ℝ} (hlam : 0 ≤ lam)
    (l u : Fin 300 → Fin 10 → ℝ)
    (hlu : ∀ j : Fin 10,
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ l i j) <
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u i j))
    {x₀ : Fin 300 → EuclideanSpace ℝ (Fin 10)} (hx₀_init : ∀ i, x₀ i ∈ boxSet (l i) (u i)) :
    let step : ℕ → ℝ := fun k ↦ (1 / 5 : ℝ) / ((k : ℝ) + 1)
    (∃ x z g d : ℕ → Fin 300 → EuclideanSpace ℝ (Fin 10),
      x 0 = x₀ ∧ IsAlg1Trajectory (regL2L1SymObj y b lam) (fun i ↦ boxSet (l i) (u i))
        (periodicCompleteMatrix 300 4) step x z g d ∧
      ∃ xStar, IsMinimizer (regL2L1SymObj y b lam) (fun i ↦ boxSet (l i) (u i)) xStar ∧
        ∀ i : Fin 300, Filter.Tendsto (fun k ↦ ‖x k i - xStar‖) Filter.atTop (nhds 0)) ∧
    (∃ x z g d : ℕ → Fin 300 → EuclideanSpace ℝ (Fin 10),
      x 0 = x₀ ∧ IsAlg1Trajectory (regL2L1SymObj y b lam) (fun i ↦ boxSet (l i) (u i))
        (periodicCompleteMatrix 300 4) (sqrtStepSize (1 / 5)) x z g d ∧
      (∃ C > 0, ∀ i j : Fin 300, ∀ k ≥ 2,
        ‖runningAvg (sqrtStepSize (1 / 5)) x k i -
            runningAvg (sqrtStepSize (1 / 5)) x k j‖ ≤
          C * (Real.log k / Real.sqrt k)) ∧
      (∀ i j : Fin 300,
        Filter.Tendsto
          (fun k ↦ ‖runningAvg (sqrtStepSize (1 / 5)) x k i -
            runningAvg (sqrtStepSize (1 / 5)) x k j‖)
          Filter.atTop (nhds 0)) ∧
      (∀ i : Fin 300, ∀ a : EuclideanSpace ℝ (Fin 10),
        MapClusterPt a Filter.atTop (fun k ↦ runningAvg (sqrtStepSize (1 / 5)) x k i) →
          a ∈ feasibleSet (fun i ↦ boxSet (l i) (u i))) ∧
      (∃ B₁ > 0, ∃ B₂ > 0, ∀ {xStar : EuclideanSpace ℝ (Fin 10)},
        IsMinimizer (regL2L1SymObj y b lam) (fun i ↦ boxSet (l i) (u i)) xStar →
        ∀ k ≥ 1,
          |∑ i, regL2L1SymObj y b lam i (runningAvg (sqrtStepSize (1 / 5)) x k i) -
              totalObj (regL2L1SymObj y b lam) xStar| ≤
            B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k))) := by
  have hprob : ConvexCompactProblem (regL2L1SymObj y b lam) (fun i ↦ boxSet (l i) (u i)) :=
    ⟨fun i ↦ convexOn_regL2L1SymObj y b hlam i,
      fun i ↦ ⟨boxSet_isCompact (l i) (u i), boxSet_convex (l i) (u i)⟩,
      interior_feasibleSet_boxSet_nonempty_of_sup_lt_inf l u hlu⟩
  have hA := networkWeightAssump_periodicCompleteMatrix (by norm_num : 2 ≤ 300)
    (by norm_num : 1 ≤ 4)
  have hinf := infOftenStronglyConnected_periodicCompleteMatrix (by norm_num : 2 ≤ 300)
    (by norm_num : 1 ≤ 4)
  exact infOften_alg1_convergence hprob hA.eta_pos hA.eta_lt_one hA.mem_doublyStochastic
    hA.diag_ge (fun _ _ _ hij ↦ hA.pos_ge hij) hinf
    (isIterateStepSize_eta_div (by norm_num : (0 : ℝ) < 1 / 5))
    (by norm_num : (0 : ℝ) < 1 / 5) hx₀_init

end Example3

/-! ### 5. Joint Non-Degenerate Intended-Domain Witness -/

section JointWitness

/-- Distinct nonsmooth convex local objectives on `ℝ²` for the three-agent joint witness. -/
@[expose] noncomputable def jointWitnessF (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then |x 0 - 1| + x 1 ^ 2
  else if i = 1 then |x 1 + 1| + (x 0 - 1 / 2) ^ 2
  else |x 0 + x 1| + 2 * x 0 ^ 2

/-- Definitional unfolding of `jointWitnessF`. -/
theorem jointWitnessF_def (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    jointWitnessF i x =
      if i = 0 then |x 0 - 1| + x 1 ^ 2
      else if i = 1 then |x 1 + 1| + (x 0 - 1 / 2) ^ 2
      else |x 0 + x 1| + 2 * x 0 ^ 2 := rfl

/-- Evaluation formula for `jointWitnessF`. -/
@[simp, grind =]
theorem jointWitnessF_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    jointWitnessF i x =
      if i = 0 then |x 0 - 1| + x 1 ^ 2
      else if i = 1 then |x 1 + 1| + (x 0 - 1 / 2) ^ 2
      else |x 0 + x 1| + 2 * x 0 ^ 2 := rfl

/-- Coordinate lower bounds for the heterogeneous boxes `[-1, 1]×[-1, 2]`, `[0, 2]×[-1, 1]`,
and `[-2, 3]×[0, 3]`. -/
@[expose] def jointWitnessL (i : Fin 3) : Fin 2 → ℝ :=
  if i = 0 then ![-1, -1] else if i = 1 then ![0, -1] else ![-2, 0]

/-- Definitional unfolding of `jointWitnessL`. -/
theorem jointWitnessL_def (i : Fin 3) :
    jointWitnessL i = if i = 0 then ![-1, -1] else if i = 1 then ![0, -1] else ![-2, 0] := rfl

/-- Coordinate evaluation formula for `jointWitnessL`. -/
@[simp, grind =]
theorem jointWitnessL_apply (i : Fin 3) (j : Fin 2) :
    jointWitnessL i j =
      (if i = 0 then ![-1, -1] else if i = 1 then ![0, -1] else ![-2, 0]) j := rfl

/-- Coordinate upper bounds for the heterogeneous boxes `[-1, 1]×[-1, 2]`, `[0, 2]×[-1, 1]`,
and `[-2, 3]×[0, 3]`. -/
@[expose] def jointWitnessU (i : Fin 3) : Fin 2 → ℝ :=
  if i = 0 then ![1, 2] else if i = 1 then ![2, 1] else ![3, 3]

/-- Definitional unfolding of `jointWitnessU`. -/
theorem jointWitnessU_def (i : Fin 3) :
    jointWitnessU i = if i = 0 then ![1, 2] else if i = 1 then ![2, 1] else ![3, 3] := rfl

/-- Coordinate evaluation formula for `jointWitnessU`. -/
@[simp, grind =]
theorem jointWitnessU_apply (i : Fin 3) (j : Fin 2) :
    jointWitnessU i j =
      (if i = 0 then ![1, 2] else if i = 1 then ![2, 1] else ![3, 3]) j := rfl

/-- Heterogeneous compact convex box constraint sets for the three-agent joint witness. -/
@[expose] def jointWitnessX (i : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  boxSet (jointWitnessL i) (jointWitnessU i)

/-- Definitional unfolding of `jointWitnessX`. -/
theorem jointWitnessX_def (i : Fin 3) :
    jointWitnessX i = boxSet (jointWitnessL i) (jointWitnessU i) := rfl

/-- Membership characterization for `jointWitnessX`. -/
@[simp, grind =]
theorem mem_jointWitnessX_iff (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ jointWitnessX i ↔ ∀ j, jointWitnessL i j ≤ x j ∧ x j ≤ jointWitnessU i j :=
  Iff.rfl

/-- Locally feasible initial iterates `[-1, 2]ᵀ`, `[2, -1]ᵀ`, `[3, 3]ᵀ` lying strictly outside the
common feasible intersection `[0, 1]²`. -/
@[expose] def jointWitnessX0 (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then !₂[-1, 2] else if i = 1 then !₂[2, -1] else !₂[3, 3]

/-- Definitional unfolding of `jointWitnessX0`. -/
theorem jointWitnessX0_def (i : Fin 3) :
    jointWitnessX0 i = if i = 0 then !₂[-1, 2] else if i = 1 then !₂[2, -1] else !₂[3, 3] := rfl

/-- Evaluation formula for `jointWitnessX0`. -/
@[simp, grind =]
theorem jointWitnessX0_apply (i : Fin 3) :
    jointWitnessX0 i = if i = 0 then !₂[-1, 2] else if i = 1 then !₂[2, -1] else !₂[3, 3] := rfl

/-- Each initial iterate `jointWitnessX0 i` belongs to its local constraint box
`jointWitnessX i`. -/
theorem jointWitnessX0_mem (i : Fin 3) : jointWitnessX0 i ∈ jointWitnessX i := by
  rw [mem_jointWitnessX_iff]
  intro j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- None of the initial iterates `jointWitnessX0 i` belong to the common feasible set
`feasibleSet jointWitnessX`. -/
theorem jointWitnessX0_notMem_feasibleSet (i : Fin 3) :
    jointWitnessX0 i ∉ feasibleSet jointWitnessX := by
  intro hmem
  rw [mem_feasibleSet_iff] at hmem
  fin_cases i
  · have h1 := (mem_jointWitnessX_iff 1 (jointWitnessX0 0)).mp (hmem 1) 0
    simp at h1
    norm_num at h1
  · have h0 := (mem_jointWitnessX_iff 0 (jointWitnessX0 1)).mp (hmem 0) 0
    simp at h0
  · have h0 := (mem_jointWitnessX_iff 0 (jointWitnessX0 2)).mp (hmem 0) 0
    simp at h0

/-- The three-agent nonsmooth heterogeneous-box problem satisfies `ConvexCompactProblem`. -/
theorem jointWitness_convexCompactProblem : ConvexCompactProblem jointWitnessF jointWitnessX := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · have hfun : jointWitnessF 0 = (fun x ↦ |x 0 - 1|) + (fun x ↦ x 1 ^ 2) := by
        ext x
        simp
      change ConvexOn ℝ Set.univ (jointWitnessF 0)
      rw [hfun]
      refine (convexOn_abs_of_affine fun u v a b hab ↦ ?_).add
        (convexOn_sq_of_affine fun u v a b _ ↦ ?_)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : (1 : ℝ) = a * 1 + b * 1 := by rw [← add_mul, hab, one_mul]
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · have hfun : jointWitnessF 1 = (fun x ↦ |x 1 + 1|) + (fun x ↦ (x 0 - 1 / 2) ^ 2) := by
        ext x
        simp
      change ConvexOn ℝ Set.univ (jointWitnessF 1)
      rw [hfun]
      refine (convexOn_abs_of_affine fun u v a b hab ↦ ?_).add
        (convexOn_sq_of_affine fun u v a b hab ↦ ?_)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : (1 : ℝ) = a * 1 + b * 1 := by rw [← add_mul, hab, one_mul]
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : (1 / 2 : ℝ) = a * (1 / 2) + b * (1 / 2) := by rw [← add_mul, hab, one_mul]
        linarith
    · have hfun : jointWitnessF 2 = (fun x ↦ |x 0 + x 1|) + (fun x ↦ 2 * x 0 ^ 2) := by
        ext x
        simp
      change ConvexOn ℝ Set.univ (jointWitnessF 2)
      rw [hfun]
      refine (convexOn_abs_of_affine fun u v a b _ ↦ ?_).add
        ((convexOn_sq_of_affine fun u v a b _ ↦ ?_).smul (by norm_num : (0 : ℝ) ≤ 2))
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · rw [jointWitnessX_def]
    exact ⟨boxSet_isCompact _ _, boxSet_convex _ _⟩
  · have hfeq : feasibleSet jointWitnessX =
        feasibleSet (fun i ↦ boxSet (jointWitnessL i) (jointWitnessU i)) := rfl
    rw [hfeq]
    refine interior_feasibleSet_boxSet_nonempty jointWitnessL jointWitnessU ⟨!₂[1 / 2, 1 / 2], ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Joint intended-domain witness: over the genuinely time-varying periodic network
`Matrix.lazyPeriodicFinThree` (`T = 2`, `η = 1 / 2`) with distinct nonsmooth local objectives,
distinct heterogeneous boxes, and initial iterates strictly outside the common feasible set,
distributed subgradient averaging trajectories exist and satisfy both asymptotic iterate convergence
(for `1 / (k + 1)`) and `O(log k / √k)` running-average convergence rate (for `sqrtStepSize 1`). -/
theorem jointWitness_convergence :
    (∀ i, jointWitnessX0 i ∈ jointWitnessX i) ∧
    (∀ i, jointWitnessX0 i ∉ feasibleSet jointWitnessX) ∧
    (∃ x z g d : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2),
      x 0 = jointWitnessX0 ∧ IsAlg1Trajectory jointWitnessF jointWitnessX
        Matrix.lazyPeriodicFinThree (fun k ↦ 1 / ((k : ℝ) + 1)) x z g d ∧
      ∃ xStar, IsMinimizer jointWitnessF jointWitnessX xStar ∧
        ∀ i : Fin 3, Filter.Tendsto (fun k ↦ ‖x k i - xStar‖) Filter.atTop (nhds 0)) ∧
    (∃ x z g d : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2),
      x 0 = jointWitnessX0 ∧ IsAlg1Trajectory jointWitnessF jointWitnessX
        Matrix.lazyPeriodicFinThree (sqrtStepSize 1) x z g d ∧
      (∃ C > 0, ∀ i j : Fin 3, ∀ k ≥ 2,
        ‖runningAvg (sqrtStepSize 1) x k i - runningAvg (sqrtStepSize 1) x k j‖ ≤
          C * (Real.log k / Real.sqrt k)) ∧
      (∀ i j : Fin 3,
        Filter.Tendsto
          (fun k ↦ ‖runningAvg (sqrtStepSize 1) x k i - runningAvg (sqrtStepSize 1) x k j‖)
          Filter.atTop (nhds 0)) ∧
      (∀ i : Fin 3, ∀ a : EuclideanSpace ℝ (Fin 2),
        MapClusterPt a Filter.atTop (fun k ↦ runningAvg (sqrtStepSize 1) x k i) →
          a ∈ feasibleSet jointWitnessX) ∧
      (∃ B₁ > 0, ∃ B₂ > 0, ∀ {xStar : EuclideanSpace ℝ (Fin 2)},
        IsMinimizer jointWitnessF jointWitnessX xStar →
        ∀ k ≥ 1,
          |∑ i, jointWitnessF i (runningAvg (sqrtStepSize 1) x k i) -
              totalObj jointWitnessF xStar| ≤
            B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k))) := by
  have hA := networkWeightAssump_lazyPeriodicFinThree
  have hconv := infOften_alg1_convergence jointWitness_convexCompactProblem hA.eta_pos hA.eta_lt_one
    hA.mem_doublyStochastic hA.diag_ge (fun _ _ _ hij ↦ hA.pos_ge hij)
    infOftenStronglyConnected_lazyPeriodicFinThree (isIterateStepSize_eta_div zero_lt_one)
    zero_lt_one jointWitnessX0_mem
  exact ⟨jointWitnessX0_mem, jointWitnessX0_notMem_feasibleSet, hconv.1, hconv.2⟩

end JointWitness

end Papers.arxiv_1909_04351
