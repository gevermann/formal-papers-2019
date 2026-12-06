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

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.PSeries
import Papers.arxiv_1909_04351.ProblemDefs

/-!
# Trajectories, Step Sizes, and Derived Sequences for Distributed Subgradient Averaging

Foundational trajectory predicates, diminishing step-size assumptions, and consensus /
running-average sequences for the distributed subgradient averaging and modified dual averaging
algorithms.

## Main declarations

* **Trajectories**: `IsAlg1Trajectory`, `IsAlg1Trajectory.mem`,
  `IsAlg1Trajectory.z_mem_convexHull`, `isAlg1Trajectory_step4_iff_isMinOn`,
  `IsModDuchiTrajectory`, `isModDuchiTrajectory_x_update_iff_isMinOn`.
* **Step sizes and derived sequences**: `IsIterateStepSize`, `IsIterateStepSize.pos`,
  `isIterateStepSize_eta_div`, `sqrtStepSize`, `consensusAvg`, `alg1Error`,
  `alg1_state_recurrence`, `alg1_consensusAvg_succ`, `stepSum`, `runningAvg`, `runningAvg_succ`,
  `runningAvg_mem_convex`.

## Source correspondence

Formalizes the algorithm trajectories, step-size conditions, and running-average sequences from
Sections 2.2, 3.1, 3.2.1–3.2.2, and Appendix 7.4 (Equations (2a)–(2b), Algorithm 1, Assumptions
3–4, Equation (4), and Equations (20)–(22)) of Romao, Margellos, Notarstefano, and
Papachristodoulou (`arXiv:1909.04351v2`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1909_04351

/-! ### 4. Distributed Trajectories -/

section Trajectories

/-- Trajectory predicate for the distributed subgradient averaging method with local constraint
sets `X i`, time-varying weight matrices `A k`, and step sizes `c k`. -/
@[expose] def IsAlg1Trajectory {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) (A : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (c : ℕ → ℝ) (x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, x 0 i ∈ X i) ∧
    (∀ k i, z k i = ∑ j, A k i j • x k j) ∧
    (∀ k i, g k i ∈ Optimization.hilbertSubdiff (f i) (z k i)) ∧
    (∀ k i, d k i = ∑ j, A k i j • g k j) ∧
    (∀ k i, x (k + 1) i = Optimization.metricProj (X i) (z k i - c k • d k i))

/-- Definitional unfolding of `IsAlg1Trajectory`. -/
theorem isAlg1Trajectory_def {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) (A : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (c : ℕ → ℝ) (x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) :
    IsAlg1Trajectory f X A c x z g d ↔
      (∀ i, x 0 i ∈ X i) ∧
        (∀ k i, z k i = ∑ j, A k i j • x k j) ∧
        (∀ k i, g k i ∈ Optimization.hilbertSubdiff (f i) (z k i)) ∧
        (∀ k i, d k i = ∑ j, A k i j • g k j) ∧
        (∀ k i, x (k + 1) i = Optimization.metricProj (X i) (z k i - c k • d k i)) :=
  Iff.rfl

/-- Characterization of `IsAlg1Trajectory`. -/
theorem isAlg1Trajectory_iff {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} :
    IsAlg1Trajectory f X A c x z g d ↔
      (∀ i, x 0 i ∈ X i) ∧
        (∀ k i, z k i = ∑ j, A k i j • x k j) ∧
        (∀ k i, g k i ∈ Optimization.hilbertSubdiff (f i) (z k i)) ∧
        (∀ k i, d k i = ∑ j, A k i j • g k j) ∧
        (∀ k i, x (k + 1) i = Optimization.metricProj (X i) (z k i - c k • d k i)) :=
  Iff.rfl

theorem IsAlg1Trajectory.init_mem {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (h : IsAlg1Trajectory f X A c x z g d) (i : Fin m) : x 0 i ∈ X i :=
  h.1 i

theorem IsAlg1Trajectory.z_eq {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (h : IsAlg1Trajectory f X A c x z g d) (k : ℕ) (i : Fin m) :
    z k i = ∑ j, A k i j • x k j :=
  h.2.1 k i

theorem IsAlg1Trajectory.g_mem {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (h : IsAlg1Trajectory f X A c x z g d) (k : ℕ) (i : Fin m) :
    g k i ∈ Optimization.hilbertSubdiff (f i) (z k i) :=
  h.2.2.1 k i

theorem IsAlg1Trajectory.d_eq {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (h : IsAlg1Trajectory f X A c x z g d) (k : ℕ) (i : Fin m) :
    d k i = ∑ j, A k i j • g k j :=
  h.2.2.2.1 k i

theorem IsAlg1Trajectory.x_succ_eq {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (h : IsAlg1Trajectory f X A c x z g d) (k : ℕ) (i : Fin m) :
    x (k + 1) i = Optimization.metricProj (X i) (z k i - c k • d k i) :=
  h.2.2.2.2 k i

/-- Every iterate `x k i` of a subgradient averaging trajectory remains in the local constraint
set `X i` when every `X i` is nonempty, closed, and convex. -/
theorem IsAlg1Trajectory.mem {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (htraj : IsAlg1Trajectory f X A c x z g d)
    (hX : ∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i)) (k : ℕ) (i : Fin m) :
    x k i ∈ X i := by
  induction k with
  | zero => exact htraj.init_mem i
  | succ k _ =>
    rw [htraj.x_succ_eq k i]
    exact Optimization.metricProj_mem (hX i).1 (hX i).2.1 (hX i).2.2 _

/-- Under a doubly stochastic mixing matrix `A k`, the averaged state `z k i` belongs to
`convexHull ℝ (⋃ j, X j)` whenever all `x k j ∈ X j`. -/
theorem IsAlg1Trajectory.z_mem_convexHull {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (htraj : IsAlg1Trajectory f X A c x z g d) {k : ℕ}
    (hA : A k ∈ doublyStochastic ℝ (Fin m)) (hx : ∀ j, x k j ∈ X j) (i : Fin m) :
    z k i ∈ convexHull ℝ (⋃ j, X j) := by
  rw [htraj.z_eq k i]
  exact (convex_convexHull ℝ (⋃ j, X j)).sum_mem
    (fun _ _ ↦ nonneg_of_mem_doublyStochastic hA)
    (sum_row_of_mem_doublyStochastic hA i)
    (fun j _ ↦ subset_convexHull ℝ (⋃ r, X r) (Set.mem_iUnion.mpr ⟨j, hx j⟩))

/-- Equivalence between the metric-projection step in `IsAlg1Trajectory` and its quadratic
argmin formulation when `0 < c k`. -/
theorem isAlg1Trajectory_step4_iff_isMinOn {m n : ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {c : ℕ → ℝ}
    {x z d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} {k : ℕ} {i : Fin m}
    (hne : (X i).Nonempty) (hclosed : IsClosed (X i)) (hconv : Convex ℝ (X i))
    (hc : 0 < c k) :
    x (k + 1) i = Optimization.metricProj (X i) (z k i - c k • d k i) ↔
      x (k + 1) i ∈ X i ∧
        IsMinOn (fun ξ ↦ ⟪d k i, ξ⟫_ℝ + (1 / (2 * c k)) * ‖z k i - ξ‖ ^ 2) (X i)
          (x (k + 1) i) :=
  eq_metricProj_iff_isMinOn_quad hne hclosed hconv hc

/-- Every step of `IsAlg1Trajectory` minimizes the local quadratic subproblem over `X i` when
`0 < c k`. -/
theorem IsAlg1Trajectory.step4_isMinOn {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (htraj : IsAlg1Trajectory f X A c x z g d) {k : ℕ} {i : Fin m}
    (hne : (X i).Nonempty) (hclosed : IsClosed (X i)) (hconv : Convex ℝ (X i))
    (hc : 0 < c k) :
    IsMinOn (fun ξ ↦ ⟪d k i, ξ⟫_ℝ + (1 / (2 * c k)) * ‖z k i - ξ‖ ^ 2) (X i)
      (x (k + 1) i) :=
  ((isAlg1Trajectory_step4_iff_isMinOn hne hclosed hconv hc).mp (htraj.x_succ_eq k i)).2

/-- Trajectory predicate for the modified distributed dual averaging method with distinct local
constraint sets `X i` and time-invariant mixing matrix `A`. -/
@[expose] def IsModDuchiTrajectory {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) (A : Matrix (Fin m) (Fin m) ℝ)
    (c : ℕ → ℝ) (x z g : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ k i, g k i ∈ Optimization.hilbertSubdiff (f i) (x k i)) ∧
    (∀ k i, z (k + 1) i = (∑ j, A i j • z k j) + g k i) ∧
    (∀ k i, x (k + 1) i = Optimization.metricProj (X i) (-(c k / 2) • z (k + 1) i))

/-- Definitional unfolding of `IsModDuchiTrajectory`. -/
theorem isModDuchiTrajectory_def {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) (A : Matrix (Fin m) (Fin m) ℝ)
    (c : ℕ → ℝ) (x z g : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) :
    IsModDuchiTrajectory f X A c x z g ↔
      (∀ k i, g k i ∈ Optimization.hilbertSubdiff (f i) (x k i)) ∧
        (∀ k i, z (k + 1) i = (∑ j, A i j • z k j) + g k i) ∧
        (∀ k i, x (k + 1) i = Optimization.metricProj (X i) (-(c k / 2) • z (k + 1) i)) :=
  Iff.rfl

/-- Characterization of `IsModDuchiTrajectory`. -/
theorem isModDuchiTrajectory_iff {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} :
    IsModDuchiTrajectory f X A c x z g ↔
      (∀ k i, g k i ∈ Optimization.hilbertSubdiff (f i) (x k i)) ∧
        (∀ k i, z (k + 1) i = (∑ j, A i j • z k j) + g k i) ∧
        (∀ k i, x (k + 1) i = Optimization.metricProj (X i) (-(c k / 2) • z (k + 1) i)) :=
  Iff.rfl

theorem IsModDuchiTrajectory.g_mem {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (h : IsModDuchiTrajectory f X A c x z g) (k : ℕ) (i : Fin m) :
    g k i ∈ Optimization.hilbertSubdiff (f i) (x k i) :=
  h.1 k i

theorem IsModDuchiTrajectory.z_succ_eq {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (h : IsModDuchiTrajectory f X A c x z g) (k : ℕ) (i : Fin m) :
    z (k + 1) i = (∑ j, A i j • z k j) + g k i :=
  h.2.1 k i

theorem IsModDuchiTrajectory.x_succ_eq {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (h : IsModDuchiTrajectory f X A c x z g) (k : ℕ) (i : Fin m) :
    x (k + 1) i = Optimization.metricProj (X i) (-(c k / 2) • z (k + 1) i) :=
  h.2.2 k i

/-- Equivalence between the primal projection update of `IsModDuchiTrajectory` and its
quadratic-regularized minimization form `⟪z (k + 1) i, ξ⟫_ℝ + (1 / c k) * ‖ξ‖ ^ 2` over `X i`
for `0 < c k`. -/
theorem isModDuchiTrajectory_x_update_iff_isMinOn {m n : ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {c : ℕ → ℝ}
    {x z : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} {k : ℕ} {i : Fin m}
    (hne : (X i).Nonempty) (hclosed : IsClosed (X i)) (hconv : Convex ℝ (X i))
    (hc : 0 < c k) :
    x (k + 1) i = Optimization.metricProj (X i) (-(c k / 2) • z (k + 1) i) ↔
      x (k + 1) i ∈ X i ∧
        IsMinOn (fun ξ ↦ ⟪z (k + 1) i, ξ⟫_ℝ + (1 / c k) * ‖ξ‖ ^ 2) (X i) (x (k + 1) i) := by
  have h := eq_metricProj_iff_isMinOn_quad hne hclosed hconv (half_pos hc)
    (d := z (k + 1) i) (z := 0) (p := x (k + 1) i)
  have hpt : (0 : EuclideanSpace ℝ (Fin n)) - (c k / 2) • z (k + 1) i =
      -(c k / 2) • z (k + 1) i := by
    rw [zero_sub, neg_smul]
  have hobj : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ⟪z (k + 1) i, ξ⟫_ℝ + (1 / (2 * (c k / 2))) * ‖0 - ξ‖ ^ 2) =
      fun ξ ↦ ⟪z (k + 1) i, ξ⟫_ℝ + (1 / c k) * ‖ξ‖ ^ 2 := by
    ext ξ
    rw [zero_sub, norm_neg, show 2 * (c k / 2) = c k by ring]
  rwa [hpt, hobj] at h

/-- Every primal update in `IsModDuchiTrajectory` minimizes the local dual-averaging objective over
`X i` when `0 < c k`. -/
theorem IsModDuchiTrajectory.x_update_isMinOn {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin m) (Fin m) ℝ} {c : ℕ → ℝ} {x z g : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (htraj : IsModDuchiTrajectory f X A c x z g) {k : ℕ} {i : Fin m}
    (hne : (X i).Nonempty) (hclosed : IsClosed (X i)) (hconv : Convex ℝ (X i))
    (hc : 0 < c k) :
    IsMinOn (fun ξ ↦ ⟪z (k + 1) i, ξ⟫_ℝ + (1 / c k) * ‖ξ‖ ^ 2) (X i) (x (k + 1) i) :=
  ((isModDuchiTrajectory_x_update_iff_isMinOn hne hclosed hconv hc).mp
    (htraj.x_succ_eq k i)).2

end Trajectories

/-! ### 5. Step Sizes and Derived Sequences -/

section StepSizesAndSequences

/-- Diminishing non-summable square-summable step size assumption for iterate convergence:
nonnegative, nonincreasing, `¬ Summable c`, and `Summable (fun k ↦ c k ^ 2)`. -/
@[expose] def IsIterateStepSize (c : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ c k) ∧ Antitone c ∧ ¬ Summable c ∧ Summable (fun k ↦ c k ^ 2)

/-- Definitional unfolding of `IsIterateStepSize`. -/
theorem isIterateStepSize_def (c : ℕ → ℝ) :
    IsIterateStepSize c ↔
      (∀ k, 0 ≤ c k) ∧ Antitone c ∧ ¬ Summable c ∧ Summable (fun k ↦ c k ^ 2) :=
  Iff.rfl

/-- Characterization of `IsIterateStepSize`. -/
theorem isIterateStepSize_iff {c : ℕ → ℝ} :
    IsIterateStepSize c ↔
      (∀ k, 0 ≤ c k) ∧ Antitone c ∧ ¬ Summable c ∧ Summable (fun k ↦ c k ^ 2) :=
  Iff.rfl

theorem IsIterateStepSize.nonneg {c : ℕ → ℝ} (h : IsIterateStepSize c) (k : ℕ) : 0 ≤ c k :=
  h.1 k

theorem IsIterateStepSize.antitone {c : ℕ → ℝ} (h : IsIterateStepSize c) : Antitone c :=
  h.2.1

theorem IsIterateStepSize.not_summable {c : ℕ → ℝ} (h : IsIterateStepSize c) : ¬ Summable c :=
  h.2.2.1

theorem IsIterateStepSize.summable_sq {c : ℕ → ℝ} (h : IsIterateStepSize c) :
    Summable (fun k ↦ c k ^ 2) :=
  h.2.2.2

/-- Every diminishing non-summable step size sequence is strictly positive at every index `k`. -/
theorem IsIterateStepSize.pos {c : ℕ → ℝ} (h : IsIterateStepSize c) (k : ℕ) : 0 < c k := by
  by_contra hle
  push Not at hle
  have hzero : ∀ t, c (t + k) = 0 := fun t ↦
    le_antisymm ((h.antitone (Nat.le_add_left k t)).trans hle) (h.nonneg (t + k))
  have hsum : Summable (fun t ↦ c (t + k)) := by
    simpa only [hzero] using summable_zero
  exact h.not_summable ((summable_nat_add_iff k).mp hsum)

/-- The harmonic step size `k ↦ η / (k + 1)` satisfies `IsIterateStepSize` for any `η > 0`. -/
theorem isIterateStepSize_eta_div {η : ℝ} (hη : 0 < η) :
    IsIterateStepSize (fun k : ℕ ↦ η / ((k : ℝ) + 1)) := by
  refine ⟨fun k ↦ by positivity, fun a b hab ↦ ?_, fun hsum ↦ ?_, ?_⟩
  · exact div_le_div_of_nonneg_left hη.le (by positivity) (by gcongr)
  · have hsum1 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
      have hmul := hsum.mul_left η⁻¹
      refine hmul.congr fun k ↦ ?_
      field_simp [hη.ne']
    have hharm : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).mp (by
        simpa only [Nat.cast_add, Nat.cast_one] using hsum1)
    exact Real.not_summable_one_div_natCast hharm
  · have hp2 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr
          (Real.summable_one_div_nat_pow.mpr one_lt_two)
    have hmul := hp2.mul_left (η ^ 2)
    refine hmul.congr fun k ↦ ?_
    dsimp only
    rw [div_pow, mul_one_div]

/-- Square-root diminishing step size `k ↦ η / √(k + 1)` used for objective-value rate bounds. -/
@[expose] noncomputable def sqrtStepSize (η : ℝ) (k : ℕ) : ℝ :=
  η / Real.sqrt ((k : ℝ) + 1)

/-- Definitional unfolding of `sqrtStepSize`. -/
theorem sqrtStepSize_def (η : ℝ) :
    sqrtStepSize η = fun k : ℕ ↦ η / Real.sqrt ((k : ℝ) + 1) := rfl

/-- Evaluation of `sqrtStepSize`. -/
@[simp, grind =]
theorem sqrtStepSize_apply (η : ℝ) (k : ℕ) : sqrtStepSize η k = η / Real.sqrt ((k : ℝ) + 1) := rfl

theorem sqrtStepSize_pos {η : ℝ} (hη : 0 < η) (k : ℕ) : 0 < sqrtStepSize η k := by
  rw [sqrtStepSize_apply]
  positivity

theorem sqrtStepSize_nonneg {η : ℝ} (hη : 0 ≤ η) (k : ℕ) : 0 ≤ sqrtStepSize η k := by
  rw [sqrtStepSize_apply]
  positivity

theorem sqrtStepSize_antitone {η : ℝ} (hη : 0 ≤ η) : Antitone (sqrtStepSize η) := by
  intro a b hab
  rw [sqrtStepSize_apply, sqrtStepSize_apply]
  refine div_le_div_of_nonneg_left hη (Real.sqrt_pos.mpr (by positivity)) ?_
  exact Real.sqrt_le_sqrt (by gcongr)

theorem sqrtStepSize_le_eta {η : ℝ} (hη : 0 ≤ η) (k : ℕ) : sqrtStepSize η k ≤ η := by
  have h1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [sqrtStepSize_apply]
  exact div_le_self hη h1

theorem sqrtStepSize_sq (η : ℝ) (k : ℕ) : sqrtStepSize η k ^ 2 = η ^ 2 / ((k : ℝ) + 1) := by
  rw [sqrtStepSize_apply, div_pow, Real.sq_sqrt (by positivity)]

/-- Agent-wise average `v k = (m : ℝ)⁻¹ • ∑ i, x k i` of the local estimates at iteration `k`. -/
@[expose] noncomputable def consensusAvg {m n : ℕ} (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (m : ℝ)⁻¹ • ∑ i, x k i

/-- Definitional unfolding of `consensusAvg`. -/
theorem consensusAvg_def {m n : ℕ} (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) :
    consensusAvg x = fun k ↦ (m : ℝ)⁻¹ • ∑ i, x k i := rfl

/-- Evaluation of `consensusAvg`. -/
@[simp, grind =]
theorem consensusAvg_apply {m n : ℕ} (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    consensusAvg x k = (m : ℝ)⁻¹ • ∑ i, x k i := rfl

/-- Projection perturbation error `e i k`: equals `0` at `k = 0` and `x k i - z (k - 1) i` for
`k ≥ 1`. -/
@[expose] def alg1Error {m n : ℕ} (x z : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  if k = 0 then 0 else x k i - z (k - 1) i

/-- Definitional unfolding of `alg1Error`. -/
theorem alg1Error_def {m n : ℕ} (x z : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (i : Fin m) :
    alg1Error x z k i = if k = 0 then 0 else x k i - z (k - 1) i := rfl

@[simp, grind =]
theorem alg1Error_zero {m n : ℕ} (x z : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    alg1Error x z 0 i = 0 := rfl

@[simp, grind =]
theorem alg1Error_succ {m n : ℕ} (x z : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (i : Fin m) : alg1Error x z (k + 1) i = x (k + 1) i - z k i := rfl

/-- Forced linear recurrence `x (k + 1) i = ∑ j, A k i j • x k j + alg1Error x z (k + 1) i`. -/
theorem alg1_state_recurrence {m n : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {x z : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} {k : ℕ} {i : Fin m}
    (hz : z k i = ∑ j, A k i j • x k j) :
    x (k + 1) i = (∑ j, A k i j • x k j) + alg1Error x z (k + 1) i := by
  rw [alg1Error_succ, ← hz, add_sub_cancel]

/-- Forced linear recurrence specialized to an `IsAlg1Trajectory`. -/
theorem IsAlg1Trajectory.state_recurrence {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {c : ℕ → ℝ}
    {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (htraj : IsAlg1Trajectory f X A c x z g d) (k : ℕ) (i : Fin m) :
    x (k + 1) i = (∑ j, A k i j • x k j) + alg1Error x z (k + 1) i :=
  alg1_state_recurrence (htraj.z_eq k i)

/-- One-step consensus-average update under a doubly stochastic matrix `A k`:
`consensusAvg x (k + 1) = consensusAvg x k + (m : ℝ)⁻¹ • ∑ i, alg1Error x z (k + 1) i`. -/
theorem alg1_consensusAvg_succ {m n : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {x z : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hA : A k ∈ doublyStochastic ℝ (Fin m)) (hz : ∀ i, z k i = ∑ j, A k i j • x k j) :
    consensusAvg x (k + 1) = consensusAvg x k + (m : ℝ)⁻¹ • ∑ i, alg1Error x z (k + 1) i := by
  simp only [consensusAvg_apply]
  have hsum : ∑ i, x (k + 1) i = (∑ j, x k j) + ∑ i, alg1Error x z (k + 1) i := by
    calc ∑ i, x (k + 1) i
        = ∑ i, ((∑ j, A k i j • x k j) + alg1Error x z (k + 1) i) :=
          Finset.sum_congr rfl fun i _ ↦ alg1_state_recurrence (hz i)
      _ = (∑ i, ∑ j, A k i j • x k j) + ∑ i, alg1Error x z (k + 1) i :=
          Finset.sum_add_distrib
      _ = (∑ j, ∑ i, A k i j • x k j) + ∑ i, alg1Error x z (k + 1) i := by
          rw [Finset.sum_comm]
      _ = (∑ j, x k j) + ∑ i, alg1Error x z (k + 1) i := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hA j, one_smul]
  rw [hsum, smul_add]

/-- One-step consensus-average update along an `IsAlg1Trajectory` with doubly stochastic
weights. -/
theorem IsAlg1Trajectory.consensusAvg_succ {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {c : ℕ → ℝ}
    {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (htraj : IsAlg1Trajectory f X A c x z g d) {k : ℕ}
    (hA : A k ∈ doublyStochastic ℝ (Fin m)) :
    consensusAvg x (k + 1) = consensusAvg x k + (m : ℝ)⁻¹ • ∑ i, alg1Error x z (k + 1) i :=
  alg1_consensusAvg_succ hA (htraj.z_eq k)

/-- Cumulative step-size sum `S k = ∑ r ∈ {1, ..., k}, c r` (with `S 0 = 0`). -/
@[expose] def stepSum (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 k, c r

/-- Definitional unfolding of `stepSum`. -/
theorem stepSum_def (c : ℕ → ℝ) (k : ℕ) : stepSum c k = ∑ r ∈ Finset.Icc 1 k, c r := rfl

@[simp, grind =]
theorem stepSum_zero (c : ℕ → ℝ) : stepSum c 0 = 0 := by
  simp [stepSum_def]

theorem stepSum_one (c : ℕ → ℝ) : stepSum c 1 = c 1 := by
  simp [stepSum_def]

theorem stepSum_succ (c : ℕ → ℝ) (k : ℕ) : stepSum c (k + 1) = stepSum c k + c (k + 1) := by
  rw [stepSum_def, stepSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos k)]

theorem stepSum_nonneg {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ c r) (k : ℕ) : 0 ≤ stepSum c k :=
  Finset.sum_nonneg fun r _ ↦ hc r

theorem stepSum_pos {c : ℕ → ℝ} (hc : ∀ r, 0 < c r) {k : ℕ} (hk : 1 ≤ k) : 0 < stepSum c k :=
  Finset.sum_pos (fun r _ ↦ hc r) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩

theorem stepSum_mono {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ c r) : Monotone (stepSum c) :=
  monotone_nat_of_le_succ fun k ↦ by rw [stepSum_succ]; linarith [hc (k + 1)]

/-- Weighted running average of agent `i`'s iterates: equals `x 0 i` at `k = 0`, and
`(stepSum c k)⁻¹ • ∑ r ∈ Finset.Icc 1 k, c r • x r i` for `k ≥ 1`. -/
@[expose] noncomputable def runningAvg {m n : ℕ} (c : ℕ → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  if k = 0 then x 0 i else (stepSum c k)⁻¹ • ∑ r ∈ Finset.Icc 1 k, c r • x r i

/-- Definitional unfolding of `runningAvg`. -/
theorem runningAvg_def {m n : ℕ} (c : ℕ → ℝ) (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (i : Fin m) :
    runningAvg c x k i =
      if k = 0 then x 0 i else (stepSum c k)⁻¹ • ∑ r ∈ Finset.Icc 1 k, c r • x r i :=
  rfl

@[simp, grind =]
theorem runningAvg_zero {m n : ℕ} (c : ℕ → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    runningAvg c x 0 i = x 0 i := rfl

theorem runningAvg_of_pos {m n : ℕ} (c : ℕ → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) (i : Fin m) :
    runningAvg c x k i = (stepSum c k)⁻¹ • ∑ r ∈ Finset.Icc 1 k, c r • x r i := by
  rw [runningAvg_def, ite_eq_right (Nat.pos_iff_ne_zero.mp hk)]

/-- Clearing the denominator in `runningAvg` for nonnegative weights `c`. -/
theorem stepSum_smul_runningAvg {m n : ℕ} {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin m) :
    stepSum c k • runningAvg c x k i = ∑ r ∈ Finset.Icc 1 k, c r • x r i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [runningAvg_of_pos c x hk i]
    by_cases hS : stepSum c k = 0
    · rw [hS, zero_smul]
      have hzero : ∀ r ∈ Finset.Icc 1 k, c r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hc r).mp hS
      exact (Finset.sum_eq_zero fun r hr ↦ by rw [hzero r hr, zero_smul]).symm
    · exact smul_inv_smul₀ hS _

/-- Recursive relation for `runningAvg` with nonnegative step sizes `c`. -/
theorem runningAvg_succ {m n : ℕ} {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin m) :
    runningAvg c x (k + 1) i =
      (stepSum c (k + 1))⁻¹ • (c (k + 1) • x (k + 1) i + stepSum c k • runningAvg c x k i) := by
  rw [runningAvg_of_pos c x (Nat.succ_pos k) i, Finset.sum_Icc_succ_top (Nat.succ_pos k),
    ← stepSum_smul_runningAvg hc x k i, add_comm]

/-- A weighted running average of elements in a convex set `S` remains in `S` whenever `k = 0` or
`0 < stepSum c k`. -/
theorem runningAvg_mem_convex {m n : ℕ} {c : ℕ → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Convex ℝ S) (hc : ∀ r, 0 ≤ c r) {x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    {k : ℕ} {i : Fin m} (hk : k = 0 ∨ 0 < stepSum c k) (hx : ∀ r, x r i ∈ S) :
    runningAvg c x k i ∈ S := by
  rcases hk with rfl | hS_pos
  · simpa only [runningAvg_zero] using hx 0
  · have hk_pos : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      rw [hk0, stepSum_zero] at hS_pos
      exact lt_irrefl 0 hS_pos
    rw [runningAvg_of_pos c x hk_pos i, Finset.smul_sum]
    simp_rw [smul_smul, inv_mul_eq_div]
    refine hS.sum_mem (fun r _ ↦ div_nonneg (hc r) hS_pos.le) ?_ (fun r _ ↦ hx r)
    rw [← Finset.sum_div, ← stepSum_def, div_self hS_pos.ne']

/-- When all step sizes are strictly positive, `runningAvg c x k i` belongs to any convex set
`S` containing the iterates. -/
theorem runningAvg_mem_convex_of_pos {m n : ℕ} {c : ℕ → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S) (hc : ∀ r, 0 < c r)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin m) (hx : ∀ r, x r i ∈ S) :
    runningAvg c x k i ∈ S := by
  refine runningAvg_mem_convex hS (fun r ↦ (hc r).le) ?_ hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl rfl
  · exact Or.inr (stepSum_pos hc hk)

end StepSizesAndSequences

end Papers.arxiv_1909_04351
