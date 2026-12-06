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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

/-!
# Problem Setup, Network Assumptions, and Quadratic-Step Equivalence

Foundational definitions and basic APIs for the multi-agent constrained convex optimization setup,
time-varying communication network assumptions, and quadratic-step / metric-projection
equivalence.

## Main declarations

* **Problem setup**: `totalObj`, `feasibleSet`, `IsMinimizer`, `ConvexCompactProblem`,
  `SubgradBoundOn`.
* **Network assumptions**: `infOftenArcs`, `InfOftenStronglyConnected`,
  `InfOftenStronglyConnected.isPeriodicStronglyConnected`,
  `InfOftenStronglyConnected.of_zero_based`, `NetworkWeightAssump`,
  `NetworkWeightAssump.of_infOften`.
* **Quadratic-step equivalence**: `eq_metricProj_iff_isMinOn_quad`.

## Source correspondence

Formalizes the problem formulation, communication assumptions, and quadratic-step characterization
from Sections 2.1 and 3.1 (Equation (1), Assumptions 1–2, and Algorithm 1) of Romao, Margellos,
Notarstefano, and Papachristodoulou (`arXiv:1909.04351v2`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1909_04351

/-! ### 1. Problem Setup -/

section ProblemSetup

/-- Total separable objective function `∑ i, f i x` across `m` agents on `ℝⁿ`. -/
@[expose] def totalObj {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, f i x

/-- Definitional unfolding of `totalObj`. -/
theorem totalObj_def {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    totalObj f = fun x ↦ ∑ i, f i x := rfl

/-- Evaluation of `totalObj` as a finite sum of local objectives. -/
@[simp, grind =]
theorem totalObj_apply {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : totalObj f x = ∑ i, f i x := rfl

/-- Common feasible set `⋂ i, X i` formed by intersecting the agents' local constraint sets. -/
@[expose] def feasibleSet {m n : ℕ} (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ i, X i

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def {m n : ℕ} (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    feasibleSet X = ⋂ i, X i := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {m n : ℕ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ feasibleSet X ↔ ∀ i, x ∈ X i :=
  Set.mem_iInter

/-- The common feasible set is contained in each agent's local constraint set. -/
theorem feasibleSet_subset {m n : ℕ} (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) (i : Fin m) :
    feasibleSet X ⊆ X i :=
  Set.iInter_subset X i

/-- Optimality predicate: `xStar` is feasible and minimizes `totalObj f` over `feasibleSet X`. -/
@[expose] def IsMinimizer {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ feasibleSet X ∧ IsMinOn (totalObj f) (feasibleSet X) xStar

/-- Definitional unfolding of `IsMinimizer`. -/
theorem isMinimizer_def {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsMinimizer f X xStar ↔
      xStar ∈ feasibleSet X ∧ IsMinOn (totalObj f) (feasibleSet X) xStar :=
  Iff.rfl

/-- Characterization of `IsMinimizer`. -/
theorem isMinimizer_iff {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsMinimizer f X xStar ↔
      xStar ∈ feasibleSet X ∧ ∀ y ∈ feasibleSet X, totalObj f xStar ≤ totalObj f y :=
  Iff.rfl

theorem IsMinimizer.mem {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsMinimizer f X xStar) : xStar ∈ feasibleSet X :=
  h.1

theorem IsMinimizer.le {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {xStar y : EuclideanSpace ℝ (Fin n)}
    (h : IsMinimizer f X xStar) (hy : y ∈ feasibleSet X) : totalObj f xStar ≤ totalObj f y :=
  h.2 hy

/-- Convexity and compactness hypotheses on local objectives and constraint sets: each `f i` is
convex on `ℝⁿ`, each `X i` is compact and convex, and `feasibleSet X` has nonempty interior. -/
@[expose] def ConvexCompactProblem {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
    (∀ i, IsCompact (X i) ∧ Convex ℝ (X i)) ∧
    (interior (feasibleSet X)).Nonempty

/-- Definitional unfolding of `ConvexCompactProblem`. -/
theorem convexCompactProblem_def {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    ConvexCompactProblem f X ↔
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
        (∀ i, IsCompact (X i) ∧ Convex ℝ (X i)) ∧
        (interior (feasibleSet X)).Nonempty :=
  Iff.rfl

/-- Characterization of `ConvexCompactProblem`. -/
theorem convexCompactProblem_iff {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} :
    ConvexCompactProblem f X ↔
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
        (∀ i, IsCompact (X i) ∧ Convex ℝ (X i)) ∧
        (interior (feasibleSet X)).Nonempty :=
  Iff.rfl

theorem ConvexCompactProblem.convexOn {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} (h : ConvexCompactProblem f X) (i : Fin m) :
    ConvexOn ℝ Set.univ (f i) :=
  h.1 i

theorem ConvexCompactProblem.isCompact {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} (h : ConvexCompactProblem f X) (i : Fin m) :
    IsCompact (X i) :=
  (h.2.1 i).1

theorem ConvexCompactProblem.convex {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} (h : ConvexCompactProblem f X) (i : Fin m) :
    Convex ℝ (X i) :=
  (h.2.1 i).2

theorem ConvexCompactProblem.isClosed {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} (h : ConvexCompactProblem f X) (i : Fin m) :
    IsClosed (X i) :=
  (h.isCompact i).isClosed

theorem ConvexCompactProblem.interior_nonempty {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (h : ConvexCompactProblem f X) : (interior (feasibleSet X)).Nonempty :=
  h.2.2

theorem ConvexCompactProblem.nonempty_inter {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (h : ConvexCompactProblem f X) : (feasibleSet X).Nonempty :=
  h.interior_nonempty.mono interior_subset

theorem ConvexCompactProblem.nonempty_set {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (h : ConvexCompactProblem f X) (i : Fin m) : (X i).Nonempty :=
  h.nonempty_inter.mono (feasibleSet_subset X i)

theorem ConvexCompactProblem.isClosed_feasibleSet {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (h : ConvexCompactProblem f X) : IsClosed (feasibleSet X) :=
  isClosed_iInter fun i ↦ h.isClosed i

theorem ConvexCompactProblem.convex_feasibleSet {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (h : ConvexCompactProblem f X) : Convex ℝ (feasibleSet X) :=
  convex_iInter fun i ↦ h.convex i

theorem ConvexCompactProblem.convexOn_totalObj {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (h : ConvexCompactProblem f X) : ConvexOn ℝ Set.univ (totalObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [totalObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (h.convexOn i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-- Uniform norm bound `L ≥ 0` on all Hilbert subgradients of `g` at points of `S`. -/
@[expose] def SubgradBoundOn {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x ∈ S, ∀ ξ ∈ Optimization.hilbertSubdiff g x, ‖ξ‖ ≤ L

/-- Definitional unfolding of `SubgradBoundOn`. -/
theorem subgradBoundOn_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ) :
    SubgradBoundOn g S L ↔
      0 ≤ L ∧ ∀ x ∈ S, ∀ ξ ∈ Optimization.hilbertSubdiff g x, ‖ξ‖ ≤ L :=
  Iff.rfl

/-- Characterization of `SubgradBoundOn`. -/
theorem subgradBoundOn_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ} :
    SubgradBoundOn g S L ↔
      0 ≤ L ∧ ∀ x ∈ S, ∀ ξ ∈ Optimization.hilbertSubdiff g x, ‖ξ‖ ≤ L :=
  Iff.rfl

theorem SubgradBoundOn.nonneg {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ} (h : SubgradBoundOn g S L) : 0 ≤ L :=
  h.1

theorem SubgradBoundOn.norm_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ} (h : SubgradBoundOn g S L)
    {x ξ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S)
    (hξ : ξ ∈ Optimization.hilbertSubdiff g x) : ‖ξ‖ ≤ L :=
  h.2 x hx ξ hξ

theorem SubgradBoundOn.mono {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ} (hS : S₁ ⊆ S₂)
    (h : SubgradBoundOn g S₂ L) : SubgradBoundOn g S₁ L :=
  ⟨h.1, fun x hx ξ hξ ↦ h.2 x (hS hx) ξ hξ⟩

end ProblemSetup

/-! ### 2. Communication Network Assumptions -/

section NetworkAssumptions

/-- Infinitely-often active directed arcs `(j, i)` where agent `j` sends to agent `i`
(`0 < A k i j`) for arbitrarily large times `k`. -/
@[expose] def infOftenArcs {m : ℕ} (A : ℕ → Matrix (Fin m) (Fin m) ℝ) : Set (Fin m × Fin m) :=
  {p | ∀ K : ℕ, ∃ k ≥ K, 0 < A k p.2 p.1}

/-- Definitional unfolding of `infOftenArcs`. -/
theorem infOftenArcs_def {m : ℕ} (A : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    infOftenArcs A = {p | ∀ K : ℕ, ∃ k ≥ K, 0 < A k p.2 p.1} := rfl

/-- Membership characterization for `infOftenArcs`. -/
@[simp, grind =]
theorem mem_infOftenArcs_iff {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {p : Fin m × Fin m} :
    p ∈ infOftenArcs A ↔ ∀ K : ℕ, ∃ k ≥ K, 0 < A k p.2 p.1 :=
  Iff.rfl

/-- Strong connectivity of the infinitely-often communication graph with uniform inter-communication
time bound `T ≥ 1`. -/
@[expose] def InfOftenStronglyConnected {m : ℕ} (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (T : ℕ) : Prop :=
  1 ≤ T ∧ (Digraph.ofArcSet (infOftenArcs A)).IsStronglyConnected ∧
    ∀ p ∈ infOftenArcs A, ∀ k : ℕ, ∃ l ∈ Finset.Icc 1 T, 0 < A (k + l) p.2 p.1

/-- Definitional unfolding of `InfOftenStronglyConnected`. -/
theorem infOftenStronglyConnected_def {m : ℕ} (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (T : ℕ) :
    InfOftenStronglyConnected A T ↔
      1 ≤ T ∧ (Digraph.ofArcSet (infOftenArcs A)).IsStronglyConnected ∧
        ∀ p ∈ infOftenArcs A, ∀ k : ℕ, ∃ l ∈ Finset.Icc 1 T, 0 < A (k + l) p.2 p.1 :=
  Iff.rfl

/-- Characterization of `InfOftenStronglyConnected`. -/
theorem infOftenStronglyConnected_iff {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} :
    InfOftenStronglyConnected A T ↔
      1 ≤ T ∧ (Digraph.ofArcSet (infOftenArcs A)).IsStronglyConnected ∧
        ∀ p ∈ infOftenArcs A, ∀ k : ℕ, ∃ l ∈ Finset.Icc 1 T, 0 < A (k + l) p.2 p.1 :=
  Iff.rfl

/-- Every infinitely-often strongly connected sequence with uniform bound `T` is `T`-periodically
strongly connected. -/
theorem InfOftenStronglyConnected.isPeriodicStronglyConnected {m : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} (h : InfOftenStronglyConnected A T) :
    Matrix.IsPeriodicStronglyConnected A T := by
  refine ⟨h.1, fun k ↦ h.2.1.mono fun j i hadj ↦ ?_⟩
  simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq] at hadj ⊢
  exact h.2.2 (j, i) hadj k

/-- Constructor for `InfOftenStronglyConnected` from a `0`-based uniform window bound
`∃ l < T, 0 < A (k + l) p.2 p.1`. -/
theorem InfOftenStronglyConnected.of_zero_based {m : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hsc : (Digraph.ofArcSet (infOftenArcs A)).IsStronglyConnected)
    (hb : ∀ p ∈ infOftenArcs A, ∀ k : ℕ, ∃ l < T, 0 < A (k + l) p.2 p.1) :
    InfOftenStronglyConnected A T := by
  refine ⟨hT, hsc, fun p hp k ↦ ?_⟩
  obtain ⟨l, hlT, hlpos⟩ := hb p hp (k + 1)
  refine ⟨l + 1, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 l, hlT⟩, ?_⟩
  simpa only [Nat.add_assoc, Nat.add_comm 1 l] using hlpos

/-- A `0`-based uniform inter-communication bound on the infinitely-often strongly connected
graph implies `Matrix.IsPeriodicStronglyConnected A T`. -/
theorem isPeriodicStronglyConnected_of_infOften_zero_based {m : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hsc : (Digraph.ofArcSet (infOftenArcs A)).IsStronglyConnected)
    (hb : ∀ p ∈ infOftenArcs A, ∀ k : ℕ, ∃ l < T, 0 < A (k + l) p.2 p.1) :
    Matrix.IsPeriodicStronglyConnected A T :=
  (InfOftenStronglyConnected.of_zero_based hT hsc hb).isPeriodicStronglyConnected

/-- Standing assumptions on the time-varying weight matrices `A k`: doubly stochastic weights with
uniformly positive diagonal and nonzero entries `≥ η ∈ (0, 1)`, and `T`-periodic strong
connectivity. -/
@[expose] def NetworkWeightAssump {m : ℕ} (A : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (T : ℕ) (η : ℝ) : Prop :=
  0 < η ∧ η < 1 ∧ (∀ k, A k ∈ doublyStochastic ℝ (Fin m)) ∧
    (∀ k i, η ≤ A k i i) ∧ (∀ k i j, 0 < A k i j → η ≤ A k i j) ∧
    Matrix.IsPeriodicStronglyConnected A T

/-- Definitional unfolding of `NetworkWeightAssump`. -/
theorem networkWeightAssump_def {m : ℕ} (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (T : ℕ) (η : ℝ) :
    NetworkWeightAssump A T η ↔
      0 < η ∧ η < 1 ∧ (∀ k, A k ∈ doublyStochastic ℝ (Fin m)) ∧
        (∀ k i, η ≤ A k i i) ∧ (∀ k i j, 0 < A k i j → η ≤ A k i j) ∧
        Matrix.IsPeriodicStronglyConnected A T :=
  Iff.rfl

/-- Characterization of `NetworkWeightAssump`. -/
theorem networkWeightAssump_iff {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ} :
    NetworkWeightAssump A T η ↔
      0 < η ∧ η < 1 ∧ (∀ k, A k ∈ doublyStochastic ℝ (Fin m)) ∧
        (∀ k i, η ≤ A k i i) ∧ (∀ k i j, 0 < A k i j → η ≤ A k i j) ∧
        Matrix.IsPeriodicStronglyConnected A T :=
  Iff.rfl

theorem NetworkWeightAssump.eta_pos {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ}
    (h : NetworkWeightAssump A T η) : 0 < η :=
  h.1

theorem NetworkWeightAssump.eta_lt_one {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ}
    (h : NetworkWeightAssump A T η) : η < 1 :=
  h.2.1

theorem NetworkWeightAssump.mem_doublyStochastic {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {T : ℕ} {η : ℝ} (h : NetworkWeightAssump A T η) (k : ℕ) :
    A k ∈ doublyStochastic ℝ (Fin m) :=
  h.2.2.1 k

theorem NetworkWeightAssump.diag_ge {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ}
    (h : NetworkWeightAssump A T η) (k : ℕ) (i : Fin m) : η ≤ A k i i :=
  h.2.2.2.1 k i

theorem NetworkWeightAssump.pos_ge {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ}
    (h : NetworkWeightAssump A T η) {k : ℕ} {i j : Fin m} (hij : 0 < A k i j) : η ≤ A k i j :=
  h.2.2.2.2.1 k i j hij

theorem NetworkWeightAssump.periodic {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ}
    (h : NetworkWeightAssump A T η) : Matrix.IsPeriodicStronglyConnected A T :=
  h.2.2.2.2.2

/-- Construct `NetworkWeightAssump` from `InfOftenStronglyConnected`. -/
theorem NetworkWeightAssump.of_infOften {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ}
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hds : ∀ k, A k ∈ doublyStochastic ℝ (Fin m))
    (hdiag : ∀ k i, η ≤ A k i i) (hpos : ∀ k i j, 0 < A k i j → η ≤ A k i j)
    (hinf : InfOftenStronglyConnected A T) : NetworkWeightAssump A T η :=
  ⟨hη₀, hη₁, hds, hdiag, hpos, hinf.isPeriodicStronglyConnected⟩

end NetworkAssumptions

/-! ### 3. Quadratic Minimization and Metric Projection Equivalence -/

section QuadMinEquiv

private lemma quad_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d z p ξ : E) {α : ℝ} (hα : α ≠ 0) :
    (⟪d, ξ⟫_ℝ + (1 / (2 * α)) * ‖z - ξ‖ ^ 2) - (⟪d, p⟫_ℝ + (1 / (2 * α)) * ‖z - p‖ ^ 2) =
      -(1 / α) * ⟪(z - α • d) - p, ξ - p⟫_ℝ + (1 / (2 * α)) * ‖ξ - p‖ ^ 2 := by
  have hnorm : ‖z - ξ‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * ⟪z - p, ξ - p⟫_ℝ + ‖ξ - p‖ ^ 2 := by
    rw [show z - ξ = (z - p) - (ξ - p) by abel, norm_sub_sq_real]
  have hinner : ⟪(z - α • d) - p, ξ - p⟫_ℝ = ⟪z - p, ξ - p⟫_ℝ - α * ⟪d, ξ - p⟫_ℝ := by
    rw [show (z - α • d) - p = (z - p) - α • d by abel, inner_sub_left, real_inner_smul_left]
  rw [hnorm, hinner, inner_sub_right d ξ p]
  field_simp [hα]
  ring

/-- Equivalence between projected gradient step `p = metricProj Ω (z - α • d)` and constrained
minimization of `ξ ↦ ⟪d, ξ⟫_ℝ + (1 / (2 * α)) * ‖z - ξ‖ ^ 2` over a nonempty closed convex set
`Ω` for `α > 0`. -/
theorem eq_metricProj_iff_isMinOn_quad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hne : Ω.Nonempty)
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) {d z : E} {α : ℝ} (hα : 0 < α) {p : E} :
    p = Optimization.metricProj Ω (z - α • d) ↔
      p ∈ Ω ∧ IsMinOn (fun ξ ↦ ⟪d, ξ⟫_ℝ + (1 / (2 * α)) * ‖z - ξ‖ ^ 2) Ω p := by
  rw [Optimization.eq_metricProj_iff hne hclosed hconv, isMinOn_iff]
  refine and_congr_right fun hp ↦ ⟨fun hvi ξ hξ ↦ ?_, fun hmin y hy ↦ ?_⟩
  · have hid := quad_sub_eq d z p ξ hα.ne'
    have h1 : 0 ≤ -(1 / α) * ⟪(z - α • d) - p, ξ - p⟫_ℝ :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr hα.le)) (hvi ξ hξ)
    have h2 : 0 ≤ (1 / (2 * α)) * ‖ξ - p‖ ^ 2 := by positivity
    linarith
  · by_contra hlt
    push Not at hlt
    set v : ℝ := ⟪(z - α • d) - p, y - p⟫_ℝ
    set t : ℝ := min 1 (v / (‖y - p‖ ^ 2 + 1))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hlt (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    set ξ : E := (1 - t) • p + t • y
    have hξ : ξ ∈ Ω := hconv hp hy (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hξ_sub : ξ - p = t • (y - p) := by
      dsimp only [ξ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hid := quad_sub_eq d z p ξ hα.ne'
    rw [hξ_sub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at hid
    have hnonneg : 0 ≤ -(1 / α) * (t * v) + (1 / (2 * α)) * (t ^ 2 * ‖y - p‖ ^ 2) := by
      linarith [show ⟪d, p⟫_ℝ + (1 / (2 * α)) * ‖z - p‖ ^ 2 ≤
        ⟪d, ξ⟫_ℝ + (1 / (2 * α)) * ‖z - ξ‖ ^ 2 from hmin ξ hξ]
    have hmul : 0 ≤ 2 * α * (-(1 / α) * (t * v) + (1 / (2 * α)) * (t ^ 2 * ‖y - p‖ ^ 2)) :=
      mul_nonneg (by positivity) hnonneg
    have hsimp : 2 * α * (-(1 / α) * (t * v) + (1 / (2 * α)) * (t ^ 2 * ‖y - p‖ ^ 2)) =
        t * (t * ‖y - p‖ ^ 2 - 2 * v) := by
      field_simp [hα.ne']
      ring
    rw [hsimp] at hmul
    have htv : t * (‖y - p‖ ^ 2 + 1) ≤ v :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hneg : t * ‖y - p‖ ^ 2 - 2 * v < 0 := by nlinarith
    nlinarith

end QuadMinEquiv

end Papers.arxiv_1909_04351
