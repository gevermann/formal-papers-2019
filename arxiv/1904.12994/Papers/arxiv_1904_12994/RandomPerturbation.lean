module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan S. Ellenberg, Lalit Jain,
   "Convergence rates for ordinal embedding", arXiv:1904.12994 (arXiv:1904.12994v1),
   https://arxiv.org/abs/1904.12994v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1904_12994.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Random Ball Perturbations and Exponential Decay of Weak Isotonicity

This module formalizes the random perturbation upper bound for ordinal embedding from Ellenberg
and Jain, *Convergence rates for ordinal embedding* (`arXiv:1904.12994v1`), in Lean with standard
axioms. Given an `n`-point configuration `x : Fin n → EuclideanSpace ℝ (Fin d)` in the Euclidean
unit cube `[0, 1]^d` and a perturbation radius `β`, each point `y i` is drawn independently and
uniformly from the open Euclidean ball `Metric.ball (x i) β`. We prove that the probability that
`y` remains weakly isotonic to `x` decays exponentially in `n`.

## Main declarations

* `Papers.arxiv_1904_12994.uniformBallMeasure`,
  `Papers.arxiv_1904_12994.ballPerturbationMeasure`: the normalized Lebesgue probability measure
  on `Metric.ball c β` and the `n`-fold independent product measure on configurations
  `Fin n → EuclideanSpace ℝ (Fin d)`, together with probability-measure instances, nested-ball
  volume scaling, almost-sure ball membership, and joint coordinate independence
  `iIndepFun_eval_ballPerturbationMeasure`.
* `Papers.arxiv_1904_12994.tripletPreserveEvent`,
  `Papers.arxiv_1904_12994.tripletSupport`,
  `Papers.arxiv_1904_12994.ballPerturbationMeasure_iInter_tripletPreserveEvent`: single-triplet
  comparison preservation events, Borel measurability of weak isotonicity, and exact product
  factorization across coordinate-disjoint families of triplets.
* `Papers.arxiv_1904_12994.ballPerturbationMeasure_tripletPreserveEvent_le`,
  `Papers.arxiv_1904_12994.exists_nearly_isosceles_triple_of_diam`,
  `Papers.arxiv_1904_12994.exists_disjoint_nearly_isosceles_triples`: explicit `(1 / 32)^(3 * d)`
  sub-ball reversal probability lower bound for nearly isosceles triples and greedy extraction of
  `⌈n / 12⌉` pairwise coordinate-disjoint nearly isosceles triples.
* `Papers.arxiv_1904_12994.randomPerturbationDecayConst`,
  `Papers.arxiv_1904_12994.ballPerturbationMeasure_areWeaklyIsotonic_le`,
  `Papers.arxiv_1904_12994.ballPerturbationMeasure_isotonicRegion_le`,
  `Papers.arxiv_1904_12994.proposition_pr_random`,
  `Papers.arxiv_1904_12994.proposition_pr_random_dimOne`: exponential upper bound `exp(-c * n)`
  for weak isotonicity under random ball perturbations in general dimension `d ≥ 1` (for `3 ≤ n`
  and `√d / n < β`) and on `[0, 1]` at `d = 1` (for `3 ≤ n` and `n⁻¹ < β`).
* `Papers.arxiv_1904_12994.pr_random_counterexample_n_two`,
  `Papers.arxiv_1904_12994.not_pr_random_unguarded_n_two`,
  `Papers.arxiv_1904_12994.pythagoreanTripleConfig`,
  `Papers.arxiv_1904_12994.pr_random_counterexample_high_dim`: concrete Euclidean counterexamples
  establishing the necessity of both `3 ≤ n` and the `√d` diameter scaling in high dimensions.

## Source correspondence

*  (lines 263–269, 385–390): independent uniform Euclidean ball perturbations of
  an `n`-point subset of `[0, 1]^d`, exponential upper bound `exp(-c * n)` on the probability of
  weak isotonicity, and geometric consequence for the isotonic region `P_x`.

## Formalization Notes

* In  (`arXiv:1904.12994v1`, lines 263–265), the threshold `β > n⁻¹` is stated
  without restricting `3 ≤ n` or scaling by the diameter `√d` of `[0, 1]^d`:
  1. For `n = 1` or `n = 2` in any dimension `d ≥ 1`, any injective configuration `x` in
     `[0, 1]^d` has weak-isotonicity probability `1 > exp(-c * n)` for every `c > 0` and `β > 0`,
     because distinct perturbations on at most two points have no nontrivial three-point
     comparisons (`not_pr_random_unguarded_n_two`).
  2. For `n = 3` and `d = 100`, the three-point configuration `pythagoreanTripleConfig` in
     `{0, 1}^{100} ⊆ [0, 1]^{100}` realizes a `(6, 8, 10)` right triangle whose pairwise edge
     lengths `6, 8, 10` differ by at least `2`. At radius `β = 2 / 5 > 3⁻¹`, every perturbation
     changes pairwise distances by strictly less than `2 * β = 4 / 5`, so every `y` in the product
     of balls is deterministically weakly isotonic to `x`, giving probability `1 > exp(-3 * c)` for
     all `c > 0` (`pr_random_counterexample_high_dim`).
  In dimension `d = 1`, where `[0, 1]` has diameter `1`, the exact hypothesis `(n : ℝ)⁻¹ < β` holds
  for all `3 ≤ n` (`proposition_pr_random_dimOne`). In general dimension `d ≥ 1`, scaling by the
  diameter `√d` of `[0, 1]^d` yields `Real.sqrt d / (n : ℝ) < β`, under which the `exp(-c * n)`
  bound holds for all `3 ≤ n` (`proposition_pr_random`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_1904_12994

/-! ### 1. Uniform Euclidean ball measure and independent product perturbations -/

section BallMeasure

/-- The uniform probability measure on the open Euclidean ball `Metric.ball c β` in
`EuclideanSpace ℝ (Fin d)`, defined by conditioning Lebesgue volume on `Metric.ball c β`. -/
noncomputable def uniformBallMeasure {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.cond volume (Metric.ball c β)

theorem uniformBallMeasure_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    uniformBallMeasure c β = ProbabilityTheory.cond volume (Metric.ball c β) := by rfl

private lemma unitBallConst_pos (d : ℕ) :
    0 < Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgam : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact div_pos (pow_pos hpi d) hgam

/-- In positive dimension `0 < d`, every open Euclidean ball of positive radius `0 < β` has
strictly positive and finite Lebesgue volume. -/
theorem volume_ball_pos_and_ne_top {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin d))
    {β : ℝ} (hβ : 0 < β) :
    0 < volume (Metric.ball c β) ∧ volume (Metric.ball c β) ≠ ⊤ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  have hC : 0 < Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := unitBallConst_pos d
  have h1 : 0 < (ENNReal.ofReal β) ^ d :=
    ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hβ) d
  have h2 : 0 < ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) :=
    ENNReal.ofReal_pos.mpr hC
  refine ⟨ENNReal.mul_pos h1.ne' h2.ne', ?_⟩
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- When `0 < d` and `0 < β`, `uniformBallMeasure c β` is a probability measure. -/
theorem isProbabilityMeasure_uniformBallMeasure {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (uniformBallMeasure c β) := by
  obtain ⟨hpos, htop⟩ := volume_ball_pos_and_ne_top hd c hβ
  exact cond_isProbabilityMeasure_of_finite hpos.ne' htop

/-- Under `uniformBallMeasure c β` (`0 < d`, `0 < β`), any sub-ball `Metric.ball z (ρ * β)`
contained in `Metric.ball c β` (`0 ≤ ρ`) has measure `ENNReal.ofReal (ρ ^ d)`. -/
theorem uniformBallMeasure_ball_subset {d : ℕ} (hd : 0 < d)
    {c z : EuclideanSpace ℝ (Fin d)} {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hsub : Metric.ball z (ρ * β) ⊆ Metric.ball c β) :
    uniformBallMeasure c β (Metric.ball z (ρ * β)) = ENNReal.ofReal (ρ ^ d) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [uniformBallMeasure, cond_apply measurableSet_ball, Set.inter_eq_right.mpr hsub]
  rw [EuclideanSpace.volume_ball (Fin d) z (ρ * β), EuclideanSpace.volume_ball (Fin d) c β,
    Fintype.card_fin]
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))
  have hK_pos : 0 < K := ENNReal.ofReal_pos.mpr (unitBallConst_pos d)
  have hK_top : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hβd_pos : (ENNReal.ofReal β) ^ d ≠ 0 :=
    (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hβ) d).ne'
  have hβd_top : (ENNReal.ofReal β) ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hdenom_ne : (ENNReal.ofReal β) ^ d * K ≠ 0 := mul_ne_zero hβd_pos hK_pos.ne'
  have hdenom_top : (ENNReal.ofReal β) ^ d * K ≠ ⊤ := ENNReal.mul_ne_top hβd_top hK_top
  rw [ENNReal.ofReal_mul hρ, mul_pow, mul_assoc, mul_comm ((ENNReal.ofReal ρ) ^ d), ← mul_assoc,
    ENNReal.inv_mul_cancel hdenom_ne hdenom_top, one_mul, ENNReal.ofReal_pow hρ]

/-- Under `uniformBallMeasure c β`, singletons have measure zero whenever `0 < d`. -/
theorem uniformBallMeasure_singleton {d : ℕ} (hd : 0 < d)
    (c a : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    uniformBallMeasure c β {a} = 0 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hcb : volume (Metric.closedBall a 0) = 0 := by
    rw [EuclideanSpace.volume_closedBall (Fin d) a 0, Fintype.card_fin, ENNReal.ofReal_zero,
      zero_pow hd.ne', zero_mul]
  have hvol_zero : volume ({a} : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    measure_mono_null (fun u hu ↦ by
      rw [Set.mem_singleton_iff.mp hu]; exact Metric.mem_closedBall_self le_rfl) hcb
  rw [uniformBallMeasure, cond_apply measurableSet_ball]
  have hinter : volume (Metric.ball c β ∩ {a}) = 0 :=
    measure_mono_null Set.inter_subset_right hvol_zero
  simp [hinter]

/-- The product probability measure on `Fin n → EuclideanSpace ℝ (Fin d)` drawing each coordinate
`y i` independently and uniformly from `Metric.ball (x i) β`. -/
noncomputable def ballPerturbationMeasure {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun i ↦ uniformBallMeasure (x i) β

theorem ballPerturbationMeasure_def {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    ballPerturbationMeasure x β = Measure.pi fun i ↦ uniformBallMeasure (x i) β := by rfl

/-- When `0 < d` and `0 < β`, `ballPerturbationMeasure x β` is a probability measure. -/
theorem isProbabilityMeasure_ballPerturbationMeasure {n d : ℕ} (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (ballPerturbationMeasure x β) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (uniformBallMeasure (x i) β) :=
    fun i ↦ isProbabilityMeasure_uniformBallMeasure hd (x i) hβ
  rw [ballPerturbationMeasure]
  infer_instance

/-- Under `ballPerturbationMeasure x β` (`0 < d`, `0 < β`), any Cartesian product `Set.univ.pi s`
has measure equal to the product of the marginal ball probabilities. -/
theorem ballPerturbationMeasure_pi {n d : ℕ} (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β)
    (s : Fin n → Set (EuclideanSpace ℝ (Fin d))) :
    ballPerturbationMeasure x β (Set.univ.pi s) =
      ∏ i : Fin n, uniformBallMeasure (x i) β (s i) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (uniformBallMeasure (x i) β) :=
    fun i ↦ isProbabilityMeasure_uniformBallMeasure hd (x i) hβ
  rw [ballPerturbationMeasure, Measure.pi_pi]

/-- With probability `1` under `ballPerturbationMeasure x β` (`0 < d`, `0 < β`), every coordinate
`y i` belongs to `Metric.ball (x i) β`. -/
theorem ballPerturbationMeasure_univ_pi_balls {n d : ℕ} (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β) :
    ballPerturbationMeasure x β (Set.univ.pi fun i ↦ Metric.ball (x i) β) = 1 := by
  rw [ballPerturbationMeasure_pi hd x hβ]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  obtain ⟨hpos, htop⟩ := volume_ball_pos_and_ne_top hd (x i) hβ
  exact cond_apply_self hpos.ne' htop

/-- The coordinate evaluations `y ↦ y i` are mutually independent under
`ballPerturbationMeasure x β` whenever `0 < d` and `0 < β`. -/
theorem iIndepFun_eval_ballPerturbationMeasure {n d : ℕ} (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β) :
    iIndepFun (fun i (y : Fin n → EuclideanSpace ℝ (Fin d)) ↦ y i)
      (ballPerturbationMeasure x β) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (uniformBallMeasure (x i) β) :=
    fun i ↦ isProbabilityMeasure_uniformBallMeasure hd (x i) hβ
  rw [ballPerturbationMeasure]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

end BallMeasure

/-! ### 2. Triplet comparison events and disjoint-coordinate factorization -/

section TripletIndependence

/-- The event of configurations `y` that agree with `x` on the strict triplet comparison indexed
by `t = (i, j, k)`. -/
def tripletPreserveEvent {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (t : Fin n × Fin n × Fin n) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  { y | dist (x t.1) (x t.2.1) < dist (x t.1) (x t.2.2) ↔
      dist (y t.1) (y t.2.1) < dist (y t.1) (y t.2.2) }

theorem tripletPreserveEvent_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (t : Fin n × Fin n × Fin n) :
    tripletPreserveEvent x t =
      { y | dist (x t.1) (x t.2.1) < dist (x t.1) (x t.2.2) ↔
          dist (y t.1) (y t.2.1) < dist (y t.1) (y t.2.2) } := by rfl

@[simp, grind =]
theorem mem_tripletPreserveEvent_iff {n d : ℕ} {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    {t : Fin n × Fin n × Fin n} :
    y ∈ tripletPreserveEvent x t ↔
      (dist (x t.1) (x t.2.1) < dist (x t.1) (x t.2.2) ↔
        dist (y t.1) (y t.2.1) < dist (y t.1) (y t.2.2)) := by rfl

/-- The weak-isotonicity locus `{ y | AreWeaklyIsotonic x y }` is the intersection of
`tripletPreserveEvent x t` over all ordered index triples `t`. -/
theorem setOf_areWeaklyIsotonic_eq_iInter {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    { y | AreWeaklyIsotonic x y } = ⋂ t : Fin n × Fin n × Fin n, tripletPreserveEvent x t := by
  ext y
  simp only [Set.mem_ofPred_eq, areWeaklyIsotonic_iff, Set.mem_iInter,
    mem_tripletPreserveEvent_iff, Prod.forall]

/-- The finite coordinate support `{i, j, k} ⊆ Fin n` of a triplet `t = (i, j, k)`. -/
def tripletSupport {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {t.1, t.2.1, t.2.2}

theorem tripletSupport_def {n : ℕ} (t : Fin n × Fin n × Fin n) :
    tripletSupport t = {t.1, t.2.1, t.2.2} := by rfl

@[simp, grind =]
theorem mem_tripletSupport_iff {n : ℕ} {t : Fin n × Fin n × Fin n} {u : Fin n} :
    u ∈ tripletSupport t ↔ u = t.1 ∨ u = t.2.1 ∨ u = t.2.2 := by
  simp [tripletSupport]

private def projFinset {n d : ℕ} (S : Finset (Fin n))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : S → EuclideanSpace ℝ (Fin d) :=
  fun u ↦ y u.1

private lemma tripletPreserveEvent_eq_preimage {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin n × Fin n × Fin n)
    {S : Finset (Fin n)} (ht : tripletSupport t ⊆ S) :
    ∃ B : Set (S → EuclideanSpace ℝ (Fin d)), MeasurableSet B ∧
      tripletPreserveEvent x t = projFinset S ⁻¹' B := by
  let u₁ : S := ⟨t.1, ht (by simp)⟩
  let u₂ : S := ⟨t.2.1, ht (by simp)⟩
  let u₃ : S := ⟨t.2.2, ht (by simp)⟩
  let U : Set (S → EuclideanSpace ℝ (Fin d)) :=
    { w | dist (w u₁) (w u₂) < dist (w u₁) (w u₃) }
  have hU : MeasurableSet U :=
    (isOpen_lt ((continuous_apply u₁).dist (continuous_apply u₂))
      ((continuous_apply u₁).dist (continuous_apply u₃))).measurableSet
  by_cases hP : dist (x t.1) (x t.2.1) < dist (x t.1) (x t.2.2)
  · refine ⟨U, hU, ?_⟩
    ext y
    simp [tripletPreserveEvent, projFinset, U, u₁, u₂, u₃, hP]
  · refine ⟨Uᶜ, hU.compl, ?_⟩
    ext y
    simp [tripletPreserveEvent, projFinset, U, u₁, u₂, u₃, hP]

/-- Every single-triplet comparison event `tripletPreserveEvent x t` is Borel measurable. -/
theorem measurableSet_tripletPreserveEvent {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin n × Fin n × Fin n) :
    MeasurableSet (tripletPreserveEvent x t) := by
  obtain ⟨B, hB, heq⟩ := tripletPreserveEvent_eq_preimage x t (Finset.subset_univ _)
  rw [heq]
  have hm : Measurable (projFinset (Finset.univ : Finset (Fin n)) :
      (Fin n → EuclideanSpace ℝ (Fin d)) → _) :=
    Measurable.of_eval fun u ↦ measurable_pi_apply u.1
  exact hm hB

/-- The weak-isotonicity locus `{ y | AreWeaklyIsotonic x y }` is Borel measurable. -/
theorem measurableSet_areWeaklyIsotonic {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    MeasurableSet { y : Fin n → EuclideanSpace ℝ (Fin d) | AreWeaklyIsotonic x y } := by
  rw [setOf_areWeaklyIsotonic_eq_iInter]
  exact MeasurableSet.iInter fun t ↦ measurableSet_tripletPreserveEvent x t

private def listTripletSupport {n : ℕ} : List (Fin n × Fin n × Fin n) → Finset (Fin n)
  | [] => ∅
  | t :: ts => tripletSupport t ∪ listTripletSupport ts

private def listTripletInter {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    List (Fin n × Fin n × Fin n) → Set (Fin n → EuclideanSpace ℝ (Fin d))
  | [] => Set.univ
  | t :: ts => tripletPreserveEvent x t ∩ listTripletInter x ts

private def ListCoordDisjoint {n : ℕ} : List (Fin n × Fin n × Fin n) → Prop
  | [] => True
  | t :: ts => Disjoint (tripletSupport t) (listTripletSupport ts) ∧ ListCoordDisjoint ts

private lemma listTripletInter_eq_preimage {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∀ (ts : List (Fin n × Fin n × Fin n)) {T : Finset (Fin n)},
      listTripletSupport ts ⊆ T →
      ∃ A : Set (T → EuclideanSpace ℝ (Fin d)), MeasurableSet A ∧
        listTripletInter x ts = projFinset T ⁻¹' A
  | [], T, _ => ⟨Set.univ, MeasurableSet.univ, rfl⟩
  | t :: ts, T, hsub => by
    rw [listTripletSupport, Finset.union_subset_iff] at hsub
    obtain ⟨A₁, hA₁, heq₁⟩ := tripletPreserveEvent_eq_preimage x t hsub.1
    obtain ⟨A₂, hA₂, heq₂⟩ := listTripletInter_eq_preimage x ts hsub.2
    exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, by rw [listTripletInter, heq₁, heq₂, Set.preimage_inter]⟩

private lemma measure_listTripletInter {n d : ℕ} (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β) :
    ∀ (L : List (Fin n × Fin n × Fin n)), ListCoordDisjoint L →
      ballPerturbationMeasure x β (listTripletInter x L) =
        (L.map fun t ↦ ballPerturbationMeasure x β (tripletPreserveEvent x t)).prod
  | [], _ => by
    have : IsProbabilityMeasure (ballPerturbationMeasure x β) :=
      isProbabilityMeasure_ballPerturbationMeasure hd x hβ
    simp [listTripletInter]
  | t :: ts, ⟨hdisj, hcd⟩ => by
    have hind := iIndepFun_eval_ballPerturbationMeasure hd x hβ
    have hind_set := hind.indepFun_finset (tripletSupport t) (listTripletSupport ts)
      hdisj (fun i ↦ measurable_pi_apply i)
    obtain ⟨A₁, hA₁, heq₁⟩ := tripletPreserveEvent_eq_preimage x t Finset.Subset.rfl
    obtain ⟨A₂, hA₂, heq₂⟩ := listTripletInter_eq_preimage x ts Finset.Subset.rfl
    change ballPerturbationMeasure x β (tripletPreserveEvent x t ∩ listTripletInter x ts) = _
    rw [heq₁, heq₂]
    have hmul := hind_set.measure_inter_preimage_eq_mul A₁ A₂ hA₁ hA₂
    change ballPerturbationMeasure x β (projFinset _ ⁻¹' A₁ ∩ projFinset _ ⁻¹' A₂) =
      ballPerturbationMeasure x β (projFinset _ ⁻¹' A₁) *
        ballPerturbationMeasure x β (projFinset _ ⁻¹' A₂) at hmul
    rw [hmul, ← heq₁, ← heq₂, measure_listTripletInter hd x hβ ts hcd, List.map_cons,
      List.prod_cons]

private lemma mem_listTripletSupport_map {n r : ℕ} (t : Fin r → Fin n × Fin n × Fin n) :
    ∀ (L : List (Fin r)) {u : Fin n},
      u ∈ listTripletSupport (L.map t) ↔ ∃ m ∈ L, u ∈ tripletSupport (t m)
  | [], _ => by simp [listTripletSupport]
  | m :: ms, u => by
    simp [listTripletSupport, mem_listTripletSupport_map t ms]

private lemma listCoordDisjoint_of_pairwise {n r : ℕ} (t : Fin r → Fin n × Fin n × Fin n)
    (hdisj : Pairwise fun m₁ m₂ : Fin r ↦
      Disjoint (tripletSupport (t m₁)) (tripletSupport (t m₂))) :
    ∀ (L : List (Fin r)), L.Nodup → ListCoordDisjoint (L.map t)
  | [], _ => trivial
  | m :: ms, hnd => by
    rw [List.nodup_cons] at hnd
    refine ⟨Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_,
      listCoordDisjoint_of_pairwise t hdisj ms hnd.2⟩
    obtain ⟨m', hm', hu'⟩ := (mem_listTripletSupport_map t ms).mp hu₂
    have hne : m ≠ m' := fun h ↦ hnd.1 (h ▸ hm')
    exact Finset.disjoint_left.mp (hdisj hne) hu₁ hu'

private lemma listTripletInter_eq_biInter {n d r : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin r → Fin n × Fin n × Fin n) :
    ∀ (L : List (Fin r)),
      listTripletInter x (L.map t) = ⋂ m ∈ L, tripletPreserveEvent x (t m)
  | [] => by simp [listTripletInter]
  | m :: ms => by
    simp [listTripletInter, listTripletInter_eq_biInter x t ms]

/-- For any family `t : Fin r → Fin n × Fin n × Fin n` with pairwise disjoint coordinate supports,
the `ballPerturbationMeasure` of the intersection of `tripletPreserveEvent x (t m)` factors as the
product of the individual triplet preservation probabilities. -/
theorem ballPerturbationMeasure_iInter_tripletPreserveEvent {n d r : ℕ} (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β)
    (t : Fin r → Fin n × Fin n × Fin n)
    (hdisj : Pairwise fun m₁ m₂ : Fin r ↦
      Disjoint (tripletSupport (t m₁)) (tripletSupport (t m₂))) :
    ballPerturbationMeasure x β (⋂ m : Fin r, tripletPreserveEvent x (t m)) =
      ∏ m : Fin r, ballPerturbationMeasure x β (tripletPreserveEvent x (t m)) := by
  have hcd := listCoordDisjoint_of_pairwise t hdisj (List.finRange r) (List.nodup_finRange r)
  have heq : (⋂ m : Fin r, tripletPreserveEvent x (t m)) =
      listTripletInter x ((List.finRange r).map t) := by
    rw [listTripletInter_eq_biInter]
    ext y
    simp
  rw [heq, measure_listTripletInter hd x hβ _ hcd, List.map_map, Fin.prod_univ_def]
  rfl

/-- Under `ballPerturbationMeasure x β`, the probability of `AreWeaklyIsotonic x y` is bounded
above by the product of preservation probabilities across any coordinate-disjoint family of
triplets. -/
theorem ballPerturbationMeasure_areWeaklyIsotonic_le_prod {n d r : ℕ} (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β)
    (t : Fin r → Fin n × Fin n × Fin n)
    (hdisj : Pairwise fun m₁ m₂ : Fin r ↦
      Disjoint (tripletSupport (t m₁)) (tripletSupport (t m₂))) :
    ballPerturbationMeasure x β { y | AreWeaklyIsotonic x y } ≤
      ∏ m : Fin r, ballPerturbationMeasure x β (tripletPreserveEvent x (t m)) := by
  rw [← ballPerturbationMeasure_iInter_tripletPreserveEvent hd x hβ t hdisj]
  refine measure_mono fun y hy ↦ ?_
  rw [Set.mem_iInter]
  intro m
  rw [mem_tripletPreserveEvent_iff]
  exact (areWeaklyIsotonic_iff.mp hy) (t m).1 (t m).2.1 (t m).2.2

end TripletIndependence

/-! ### 3. Geometric sub-ball reversal bound for nearly isosceles triples -/

section GeometricFlip

private lemma exists_outward_shift {d : ℕ} (hd : 0 < d)
    (p q : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z : EuclideanSpace ℝ (Fin d), dist z q = r ∧ dist p z = dist p q + r := by
  by_cases hpq : q = p
  · subst hpq
    let j₀ : Fin d := ⟨0, hd⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j₀ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = (1 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hterm : ∀ j : Fin d, ‖e₀ j‖ ^ 2 = if j = j₀ then (1 : ℝ) else 0 := fun j ↦ by
          by_cases hj : j = j₀ <;> simp [e₀, hj]
        simp_rw [hterm]
        simp [j₀]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    refine ⟨q + r • e₀, ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
        he₀, mul_one]
    · have hsub : q - (q + r • e₀) = -(r • e₀) := by abel
      rw [dist_self, zero_add, dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hr, he₀, mul_one]
  · have hnorm_ne : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq)
    have hnorm_pos : 0 < ‖q - p‖ := lt_of_le_of_ne (norm_nonneg _) hnorm_ne.symm
    let u : EuclideanSpace ℝ (Fin d) := (‖q - p‖⁻¹) • (q - p)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_ne]
    refine ⟨q + r • u, ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
        hu, mul_one]
    · have hqp : q - p = ‖q - p‖ • u := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
      have hdiff : p - (q + r • u) = -((‖q - p‖ + r) • u) := by
        calc p - (q + r • u) = -(q - p) - r • u := by abel
          _ = -(‖q - p‖ • u) - r • u := by conv_lhs => rw [hqp]
          _ = -((‖q - p‖ + r) • u) := by rw [add_smul]; abel
      rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), hu, mul_one, dist_comm p q, dist_eq_norm]

private lemma exists_inward_shift {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z : EuclideanSpace ℝ (Fin d), dist z q ≤ r ∧ dist p z = max 0 (dist p q - r) := by
  by_cases hle : dist p q ≤ r
  · refine ⟨p, ?_, ?_⟩
    · simpa [dist_comm] using hle
    · rw [dist_self, max_eq_left (by linarith)]
  · push Not at hle
    have hnorm_pos : 0 < ‖q - p‖ := by
      have : 0 < dist p q := hr.trans_lt hle
      rwa [dist_comm, dist_eq_norm] at this
    have hnorm_ne : ‖q - p‖ ≠ 0 := hnorm_pos.ne'
    let u : EuclideanSpace ℝ (Fin d) := (‖q - p‖⁻¹) • (q - p)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_ne]
    refine ⟨q - r • u, ?_, ?_⟩
    · have hsub : q - r • u - q = -(r • u) := by abel
      rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu, mul_one]
    · have hqp : q - p = ‖q - p‖ • u := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
      have hdiff : p - (q - r • u) = -((‖q - p‖ - r) • u) := by
        calc p - (q - r • u) = -(q - p) + r • u := by abel
          _ = -(‖q - p‖ • u) + r • u := by conv_lhs => rw [hqp]
          _ = -((‖q - p‖ - r) • u) := by rw [sub_smul]; abel
      have hpos_sub : 0 ≤ ‖q - p‖ - r := by
        rw [← dist_eq_norm, dist_comm]; linarith
      rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos_sub,
        hu, mul_one, ← dist_eq_norm, dist_comm q p, max_eq_right (by linarith)]

/-- Whenever `0 < d`, `0 < β`, `(i, j, k)` are pairwise distinct indices with
`dist (x i) (x j) ≤ dist (x i) (x k)` and `dist (x i) (x k) - dist (x i) (x j) ≤ (3 / 2) * β`,
the probability under `ballPerturbationMeasure x β` that `y` preserves the comparison `(i, k, j)`
is at most `1 - (1 / 32)^(3 * d)`. -/
theorem ballPerturbationMeasure_tripletPreserveEvent_le {n d : ℕ} (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hle : dist (x i) (x j) ≤ dist (x i) (x k))
    (hgap : dist (x i) (x k) - dist (x i) (x j) ≤ (3 / 2) * β) :
    ballPerturbationMeasure x β (tripletPreserveEvent x (i, k, j)) ≤
      ENNReal.ofReal (1 - (1 / 32 : ℝ) ^ (3 * d)) := by
  have : IsProbabilityMeasure (ballPerturbationMeasure x β) :=
    isProbabilityMeasure_ballPerturbationMeasure hd x hβ
  obtain ⟨zj, hzj_dist, hzj_eq⟩ :=
    exists_outward_shift hd (x i) (x j) (r := (7 / 8) * β) (by positivity)
  obtain ⟨zk, hzk_dist, hzk_eq⟩ :=
    exists_inward_shift (x i) (x k) (r := (7 / 8) * β) (by positivity)
  have hmargin : (1 / 4) * β ≤ dist (x i) zj - dist (x i) zk := by
    rw [hzj_eq, hzk_eq]
    rcases le_total (dist (x i) (x k) - (7 / 8) * β) 0 with h0 | hpos
    · rw [max_eq_left h0]
      have : 0 ≤ dist (x i) (x j) := dist_nonneg
      linarith
    · rw [max_eq_right hpos]
      linarith
  have hsub_i : Metric.ball (x i) ((1 / 32) * β) ⊆ Metric.ball (x i) β :=
    Metric.ball_subset_ball (by linarith)
  have hsub_j : Metric.ball zj ((1 / 32) * β) ⊆ Metric.ball (x j) β := fun u hu ↦ by
    rw [Metric.mem_ball] at hu ⊢
    calc dist u (x j) ≤ dist u zj + dist zj (x j) := dist_triangle _ _ _
      _ < (1 / 32) * β + (7 / 8) * β := by linarith
      _ < β := by linarith
  have hsub_k : Metric.ball zk ((1 / 32) * β) ⊆ Metric.ball (x k) β := fun u hu ↦ by
    rw [Metric.mem_ball] at hu ⊢
    calc dist u (x k) ≤ dist u zk + dist zk (x k) := dist_triangle _ _ _
      _ < (1 / 32) * β + (7 / 8) * β := by linarith
      _ < β := by linarith
  classical
  let s : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun u ↦
    if u = i then Metric.ball (x i) ((1 / 32) * β)
    else if u = j then Metric.ball zj ((1 / 32) * β)
    else if u = k then Metric.ball zk ((1 / 32) * β)
    else Set.univ
  have hdisj_ev : Set.univ.pi s ⊆ (tripletPreserveEvent x (i, k, j))ᶜ := by
    intro y hy hmem
    have hyi : dist (y i) (x i) < (1 / 32) * β := by
      simpa [s] using hy i (Set.mem_univ i)
    have hyj : dist (y j) zj < (1 / 32) * β := by
      simpa [s, hij.symm] using hy j (Set.mem_univ j)
    have hyk : dist (y k) zk < (1 / 32) * β := by
      simpa [s, hik.symm, hjk.symm] using hy k (Set.mem_univ k)
    have h1 : dist (x i) zj ≤ dist (x i) (y i) + dist (y i) (y j) + dist (y j) zj := by
      calc dist (x i) zj ≤ dist (x i) (y j) + dist (y j) zj := dist_triangle _ _ _
        _ ≤ (dist (x i) (y i) + dist (y i) (y j)) + dist (y j) zj :=
          add_le_add_left (dist_triangle _ _ _) _
    have h2 : dist (y i) (y k) ≤ dist (y i) (x i) + dist (x i) zk + dist zk (y k) := by
      calc dist (y i) (y k) ≤ dist (y i) zk + dist zk (y k) := dist_triangle _ _ _
        _ ≤ (dist (y i) (x i) + dist (x i) zk) + dist zk (y k) :=
          add_le_add_left (dist_triangle _ _ _) _
    have hy_lt : dist (y i) (y k) < dist (y i) (y j) := by
      have hcomm1 : dist (x i) (y i) = dist (y i) (x i) := dist_comm _ _
      have hcomm2 : dist zk (y k) = dist (y k) zk := dist_comm _ _
      linarith
    have hx_not : ¬ (dist (x i) (x k) < dist (x i) (x j)) := not_lt.mpr hle
    exact hx_not ((mem_tripletPreserveEvent_iff.mp hmem).mpr hy_lt)
  have hprod_eval : ballPerturbationMeasure x β (Set.univ.pi s) =
      ENNReal.ofReal ((1 / 32 : ℝ) ^ (3 * d)) := by
    rw [ballPerturbationMeasure_pi hd x hβ s]
    have hsi : uniformBallMeasure (x i) β (s i) = ENNReal.ofReal ((1 / 32 : ℝ) ^ d) := by
      simp only [s, ↓reduceIte]
      exact uniformBallMeasure_ball_subset hd hβ (by norm_num) hsub_i
    have hsj : uniformBallMeasure (x j) β (s j) = ENNReal.ofReal ((1 / 32 : ℝ) ^ d) := by
      simp only [s, hij.symm, ↓reduceIte]
      exact uniformBallMeasure_ball_subset hd hβ (by norm_num) hsub_j
    have hsk : uniformBallMeasure (x k) β (s k) = ENNReal.ofReal ((1 / 32 : ℝ) ^ d) := by
      simp only [s, hik.symm, hjk.symm, ↓reduceIte]
      exact uniformBallMeasure_ball_subset hd hβ (by norm_num) hsub_k
    have hrest : ∀ u : Fin n, u ≠ i → u ≠ j → u ≠ k →
        uniformBallMeasure (x u) β (s u) = 1 := fun u hui huj huk ↦ by
      have : IsProbabilityMeasure (uniformBallMeasure (x u) β) :=
        isProbabilityMeasure_uniformBallMeasure hd (x u) hβ
      simp [s, hui, huj, huk]
    have hcard_split : (∏ u : Fin n, uniformBallMeasure (x u) β (s u)) =
        uniformBallMeasure (x i) β (s i) *
          (uniformBallMeasure (x j) β (s j) * uniformBallMeasure (x k) β (s k)) := by
      have hmem_ij : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
      have hmem_jk : j ∉ ({k} : Finset (Fin n)) := by simp [hjk]
      calc ∏ u : Fin n, uniformBallMeasure (x u) β (s u)
          = ∏ u ∈ ({i, j, k} : Finset (Fin n)), uniformBallMeasure (x u) β (s u) := by
            symm
            refine Finset.prod_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            exact hrest u hu.1 hu.2.1 hu.2.2
        _ = uniformBallMeasure (x i) β (s i) *
              (uniformBallMeasure (x j) β (s j) * uniformBallMeasure (x k) β (s k)) := by
            rw [Finset.prod_insert hmem_ij, Finset.prod_insert hmem_jk, Finset.prod_singleton]
    rw [hcard_split, hsi, hsj, hsk, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hadd : ballPerturbationMeasure x β (tripletPreserveEvent x (i, k, j)) +
      ballPerturbationMeasure x β (Set.univ.pi s) ≤ 1 := by
    calc ballPerturbationMeasure x β (tripletPreserveEvent x (i, k, j)) +
          ballPerturbationMeasure x β (Set.univ.pi s)
        ≤ ballPerturbationMeasure x β (tripletPreserveEvent x (i, k, j)) +
            ballPerturbationMeasure x β ((tripletPreserveEvent x (i, k, j))ᶜ) :=
          add_le_add_right (measure_mono hdisj_ev) _
      _ = ballPerturbationMeasure x β Set.univ :=
          measure_add_measure_compl (measurableSet_tripletPreserveEvent x (i, k, j))
      _ = 1 := measure_univ
  rw [hprod_eval] at hadd
  have hp_nonneg : 0 ≤ (1 / 32 : ℝ) ^ (3 * d) := by positivity
  have hp_le_one : (1 / 32 : ℝ) ^ (3 * d) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hone_split : (1 : ℝ≥0∞) =
      ENNReal.ofReal (1 - (1 / 32 : ℝ) ^ (3 * d)) + ENNReal.ofReal ((1 / 32 : ℝ) ^ (3 * d)) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp_le_one) hp_nonneg, sub_add_cancel,
      ENNReal.ofReal_one]
  rw [hone_split] at hadd
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd

end GeometricFlip

/-! ### 4. Iterative extraction of coordinate-disjoint nearly isosceles triples -/

section DisjointTriples

private lemma sum_range_first_and_diffs (F : ℕ → ℝ) :
    ∀ k : ℕ, ∑ t ∈ Finset.range (k + 1), (if t = 0 then F 0 else F t - F (t - 1)) = F k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_range_first_and_diffs F k]
    simp

/-- In any pseudometric space `M`, given `x : Fin n → M` and a subset `A : Finset (Fin n)` of size
`3 ≤ #A` with pairwise distances bounded above by `D ≥ 0`, there exist pairwise distinct indices
`i, j, k ∈ A` satisfying `dist (x i) (x j) ≤ dist (x i) (x k)` and
`dist (x i) (x k) - dist (x i) (x j) ≤ D / (#A - 1)`. -/
theorem exists_nearly_isosceles_triple_of_diam {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x : Fin n → M) {A : Finset (Fin n)} (hA : 3 ≤ A.card) {D : ℝ}
    (hD : ∀ a ∈ A, ∀ b ∈ A, dist (x a) (x b) ≤ D) :
    ∃ i j k : Fin n, i ∈ A ∧ j ∈ A ∧ k ∈ A ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      dist (x i) (x j) ≤ dist (x i) (x k) ∧
      dist (x i) (x k) - dist (x i) (x j) ≤ D / ((A.card - 1 : ℕ) : ℝ) := by
  classical
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hA_ne
  let m : ℕ := A.card - 1
  have hm : 2 ≤ m := by omega
  let B : Finset (Fin n) := A.erase i₀
  have hB_card : B.card = m := Finset.card_erase_of_mem hi₀
  let eB : Fin m ≃ B := (B.equivFinOfCardEq hB_card).symm
  let σ : Equiv.Perm (Fin m) := Tuple.sort (fun q : Fin m ↦ dist (x i₀) (x (eB q).1))
  let idx : Fin m → Fin n := fun q ↦ (eB (σ q)).1
  have hidx_inj : Function.Injective idx := fun q₁ q₂ h ↦
    σ.injective (eB.injective (Subtype.ext h))
  have hidx_memB : ∀ q : Fin m, idx q ∈ B := fun q ↦ (eB (σ q)).2
  have hidx_memA : ∀ q : Fin m, idx q ∈ A := fun q ↦ Finset.mem_of_mem_erase (hidx_memB q)
  have hidx_ne : ∀ q : Fin m, idx q ≠ i₀ := fun q ↦ Finset.ne_of_mem_erase (hidx_memB q)
  let dseq : Fin m → ℝ := fun q ↦ dist (x i₀) (x (idx q))
  have hdseq_mono : Monotone dseq := by
    simpa [dseq, idx, σ, Function.comp_def] using
      Tuple.monotone_sort (fun q : Fin m ↦ dist (x i₀) (x (eB q).1))
  let q₀ : Fin m := ⟨0, by omega⟩
  let q₁ : Fin m := ⟨1, by omega⟩
  let qlast : Fin m := ⟨m - 1, by omega⟩
  let g : Fin m → ℝ := fun t ↦
    if ht : (t : ℕ) = 0 then |dist (x (idx q₁)) (x i₀) - dist (x (idx q₁)) (x (idx q₀))|
    else dseq t - dseq ⟨(t : ℕ) - 1, by omega⟩
  let F : ℕ → ℝ := fun s ↦ if hs : s < m then dseq ⟨s, hs⟩ else 0
  have hg_le : ∀ t : Fin m, g t ≤ (if (t : ℕ) = 0 then F 0 else F t - F ((t : ℕ) - 1)) := by
    intro t
    by_cases ht : (t : ℕ) = 0
    · simp only [g, F, ht, ↓reduceDIte, ↓reduceIte, show 0 < m by omega]
      calc |dist (x (idx q₁)) (x i₀) - dist (x (idx q₁)) (x (idx q₀))|
          = |dist (x i₀) (x (idx q₁)) - dist (x (idx q₀)) (x (idx q₁))| := by
            rw [dist_comm (x (idx q₁)) (x i₀), dist_comm (x (idx q₁)) (x (idx q₀))]
        _ ≤ dist (x i₀) (x (idx q₀)) := abs_dist_sub_le _ _ _
    · have ht1 : (t : ℕ) - 1 < m := by omega
      simp [g, F, ht, t.isLt, ht1]
  have hsum_le : ∑ t : Fin m, g t ≤ D := by
    calc ∑ t : Fin m, g t
        ≤ ∑ t : Fin m, (if (t : ℕ) = 0 then F 0 else F t - F ((t : ℕ) - 1)) :=
          Finset.sum_le_sum fun t _ ↦ hg_le t
      _ = ∑ s ∈ Finset.range m, (if s = 0 then F 0 else F s - F (s - 1)) :=
          Fin.sum_univ_eq_sum_range (fun s ↦ if s = 0 then F 0 else F s - F (s - 1)) m
      _ = F (m - 1) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm_eq]
          exact sum_range_first_and_diffs F (m - 1)
      _ = dseq qlast := by simp [F, qlast, show m - 1 < m by omega]
      _ ≤ D := hD i₀ hi₀ (idx qlast) (hidx_memA qlast)
  have : Nonempty (Fin m) := ⟨q₀⟩
  obtain ⟨t₀, _, ht₀_min⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmin_le : g t₀ ≤ D / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    calc g t₀ * (m : ℝ)
        = ∑ _t : Fin m, g t₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t : Fin m, g t := Finset.sum_le_sum fun t _ ↦ ht₀_min t (Finset.mem_univ t)
      _ ≤ D := hsum_le
  by_cases ht₀ : (t₀ : ℕ) = 0
  · have hg₀ : |dist (x (idx q₁)) (x i₀) - dist (x (idx q₁)) (x (idx q₀))| ≤ D / (m : ℝ) := by
      simpa [g, ht₀] using hmin_le
    have hq₁₀ : idx q₁ ≠ idx q₀ := fun h ↦ by
      have := hidx_inj h; simp [q₀, q₁] at this
    rcases le_total (dist (x (idx q₁)) (x i₀)) (dist (x (idx q₁)) (x (idx q₀))) with hle | hle
    · refine ⟨idx q₁, i₀, idx q₀, hidx_memA q₁, hi₀, hidx_memA q₀,
        hidx_ne q₁, hq₁₀, (hidx_ne q₀).symm, hle, ?_⟩
      have habs : dist (x (idx q₁)) (x (idx q₀)) - dist (x (idx q₁)) (x i₀) =
          |dist (x (idx q₁)) (x i₀) - dist (x (idx q₁)) (x (idx q₀))| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
    · refine ⟨idx q₁, idx q₀, i₀, hidx_memA q₁, hidx_memA q₀, hi₀,
        hq₁₀, hidx_ne q₁, hidx_ne q₀, hle, ?_⟩
      have habs : dist (x (idx q₁)) (x i₀) - dist (x (idx q₁)) (x (idx q₀)) =
          |dist (x (idx q₁)) (x i₀) - dist (x (idx q₁)) (x (idx q₀))| :=
        (abs_of_nonneg (sub_nonneg.mpr hle)).symm
      linarith
  · let tprev : Fin m := ⟨(t₀ : ℕ) - 1, by omega⟩
    have ht_lt : tprev < t₀ := by
      change (t₀ : ℕ) - 1 < (t₀ : ℕ)
      omega
    have hne_prev : idx tprev ≠ idx t₀ := fun h ↦ ht_lt.ne (hidx_inj h)
    have hle : dist (x i₀) (x (idx tprev)) ≤ dist (x i₀) (x (idx t₀)) := hdseq_mono ht_lt.le
    have hdiff : dist (x i₀) (x (idx t₀)) - dist (x i₀) (x (idx tprev)) ≤ D / (m : ℝ) := by
      simpa [g, ht₀, dseq, tprev] using hmin_le
    exact ⟨i₀, idx tprev, idx t₀, hi₀, hidx_memA tprev, hidx_memA t₀,
      (hidx_ne tprev).symm, (hidx_ne t₀).symm, hne_prev, hle, hdiff⟩

private lemma exists_disjoint_list_aux {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i, x i ∈ unitCube d) :
    ∀ (r : ℕ) (A : Finset (Fin n)), 3 * r ≤ A.card →
      (∀ k < r, 2 * n ≤ 3 * (A.card - 3 * k - 1)) →
      ∃ L : List (Fin n × Fin n × Fin n),
        L.length = r ∧
        listTripletSupport L ⊆ A ∧
        ListCoordDisjoint L ∧
        ∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          dist (x t.1) (x t.2.2) ≤ dist (x t.1) (x t.2.1) ∧
          dist (x t.1) (x t.2.1) - dist (x t.1) (x t.2.2) ≤
            (3 / 2) * (Real.sqrt d / (n : ℝ))
  | 0, _, _, _ => ⟨[], rfl, Finset.empty_subset _, trivial, by simp⟩
  | r + 1, A, hcard, hstep => by
    have hA3 : 3 ≤ A.card := by omega
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk, hle, hgap⟩ :=
      exists_nearly_isosceles_triple_of_diam x hA3 (D := Real.sqrt d)
        (fun a _ b _ ↦ dist_le_sqrt_of_mem_unitCube (hx a) (hx b))
    have hstep0 : 2 * n ≤ 3 * (A.card - 1) := by simpa using hstep 0 (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by
        by_contra hn0
        push Not at hn0
        have : n = 0 := by omega
        subst this
        exact absurd (Finset.card_le_univ A) (by simp; omega)
      positivity
    have hm_pos : (0 : ℝ) < ((A.card - 1 : ℕ) : ℝ) := by
      have : 0 < A.card - 1 := by omega
      positivity
    have hgap_bound : Real.sqrt d / ((A.card - 1 : ℕ) : ℝ) ≤
        (3 / 2) * (Real.sqrt d / (n : ℝ)) := by
      have hcast : (2 : ℝ) * (n : ℝ) ≤ 3 * ((A.card - 1 : ℕ) : ℝ) := by exact_mod_cast hstep0
      rw [show (3 / 2 : ℝ) * (Real.sqrt d / (n : ℝ)) =
          (3 * Real.sqrt d) / (2 * (n : ℝ)) by ring]
      rw [div_le_div_iff₀ hm_pos (by positivity)]
      nlinarith [Real.sqrt_nonneg d]
    let S₀ : Finset (Fin n) := {i, k, j}
    have hS₀_sub : S₀ ⊆ A := by
      intro u hu
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hS₀_card : S₀.card = 3 := by
      have h1 : i ∉ ({k, j} : Finset (Fin n)) := by simp [hik, hij]
      have h2 : k ∉ ({j} : Finset (Fin n)) := by simp [hjk.symm]
      simp [S₀, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
    let A' : Finset (Fin n) := A \ S₀
    have hA'_card : A'.card = A.card - 3 := by
      rw [Finset.card_sdiff_of_subset hS₀_sub, hS₀_card]
    have hcard' : 3 * r ≤ A'.card := by omega
    have hstep' : ∀ l < r, 2 * n ≤ 3 * (A'.card - 3 * l - 1) := fun l hl ↦ by
      have hsucc := hstep (l + 1) (by omega)
      have heq : A'.card - 3 * l - 1 = A.card - 3 * (l + 1) - 1 := by omega
      rwa [heq]
    obtain ⟨L', hlen', hsub', hcd', hall'⟩ :=
      exists_disjoint_list_aux x hx r A' hcard' hstep'
    refine ⟨(i, k, j) :: L', by simp [hlen'], ?_, ?_, ?_⟩
    · rw [listTripletSupport, Finset.union_subset_iff]
      exact ⟨hS₀_sub, hsub'.trans Finset.sdiff_subset⟩
    · refine ⟨Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_, hcd'⟩
      have huA' : u ∈ A' := hsub' hu₂
      exact (Finset.mem_sdiff.mp huA').2 hu₁
    · intro t ht
      rw [List.mem_cons] at ht
      rcases ht with rfl | ht'
      · exact ⟨hik, hij, hjk.symm, hle, hgap.trans hgap_bound⟩
      · exact hall' t ht'

private lemma tripletSupport_getElem_subset {n : ℕ} :
    ∀ (M : List (Fin n × Fin n × Fin n)) (k : ℕ) (hk : k < M.length),
      tripletSupport M[k] ⊆ listTripletSupport M
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => Finset.subset_union_left
  | _ :: ms, k + 1, hk =>
      (tripletSupport_getElem_subset ms k (by simpa using hk)).trans Finset.subset_union_right

/-- Every configuration `x : Fin n → EuclideanSpace ℝ (Fin d)` (`3 ≤ n`) in `unitCube d` admits
`r = (n + 11) / 12` pairwise coordinate-disjoint triples `(i, k, j)` each satisfying
`dist (x i) (x j) ≤ dist (x i) (x k)` and
`dist (x i) (x k) - dist (x i) (x j) ≤ (3 / 2) * (Real.sqrt d / n)`. -/
theorem exists_disjoint_nearly_isosceles_triples {n d : ℕ} (hn : 3 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, x i ∈ unitCube d) :
    ∃ t : Fin ((n + 11) / 12) → Fin n × Fin n × Fin n,
      (Pairwise fun m₁ m₂ ↦ Disjoint (tripletSupport (t m₁)) (tripletSupport (t m₂))) ∧
      ∀ m : Fin ((n + 11) / 12),
        (t m).1 ≠ (t m).2.1 ∧ (t m).1 ≠ (t m).2.2 ∧ (t m).2.1 ≠ (t m).2.2 ∧
          dist (x (t m).1) (x (t m).2.2) ≤ dist (x (t m).1) (x (t m).2.1) ∧
          dist (x (t m).1) (x (t m).2.1) - dist (x (t m).1) (x (t m).2.2) ≤
            (3 / 2) * (Real.sqrt d / (n : ℝ)) := by
  let r : ℕ := (n + 11) / 12
  have h3r : 3 * r ≤ (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hstep : ∀ k < r, 2 * n ≤ 3 * ((Finset.univ : Finset (Fin n)).card - 3 * k - 1) := by
    intro k hk
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨L, hlen, -, hcd, hall⟩ :=
    exists_disjoint_list_aux x hx r Finset.univ h3r hstep
  let t : Fin r → Fin n × Fin n × Fin n := fun m ↦ L[m.1]'(by omega)
  have hcd_aux : ∀ (M : List (Fin n × Fin n × Fin n)), ListCoordDisjoint M →
      ∀ i j (hi : i < M.length) (hj : j < M.length), i < j →
        Disjoint (tripletSupport M[i]) (tripletSupport M[j]) := by
    intro M
    induction M with
    | nil => intro _ i _ hi; simp at hi
    | cons a ms ih =>
      rintro ⟨hdisj, hcd_ms⟩ i j hi hj hij
      cases j with
      | zero => omega
      | succ j' =>
        cases i with
        | zero =>
          exact Disjoint.mono_right
            (tripletSupport_getElem_subset ms j' (by simpa using hj)) hdisj
        | succ i' =>
          exact ih hcd_ms i' j' (by simpa using hi) (by simpa using hj) (by omega)
  refine ⟨t, fun m₁ m₂ hne ↦ ?_, fun m ↦ hall (t m) (List.getElem_mem _)⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hcd_aux L hcd m₁.1 m₂.1 (by omega) (by omega) hlt
  · exact (hcd_aux L hcd m₂.1 m₁.1 (by omega) (by omega) hgt).symm

end DisjointTriples

/-! ### 5. Exponential decay of weak isotonicity under random ball perturbations -/

section MainTheorem

/-- The explicit exponential decay rate `(1 / 32)^(3 * d) / 12` for weak isotonicity under uniform
ball perturbations in dimension `d`. -/
noncomputable def randomPerturbationDecayConst (d : ℕ) : ℝ :=
  (1 / 32 : ℝ) ^ (3 * d) / 12

theorem randomPerturbationDecayConst_def (d : ℕ) :
    randomPerturbationDecayConst d = (1 / 32 : ℝ) ^ (3 * d) / 12 := by rfl

/-- The decay constant `randomPerturbationDecayConst d` is strictly positive in every dimension. -/
theorem randomPerturbationDecayConst_pos (d : ℕ) : 0 < randomPerturbationDecayConst d := by
  rw [randomPerturbationDecayConst]
  positivity

/-- Explicit exponential upper bound: for `0 < d`, `3 ≤ n`, any `n`-tuple `x` in `unitCube d`, and
any radius `β` exceeding `Real.sqrt d / n`, the probability under `ballPerturbationMeasure x β`
that `y` is weakly isotonic to `x` is at most `exp(-randomPerturbationDecayConst d * n)`. -/
theorem ballPerturbationMeasure_areWeaklyIsotonic_le {n d : ℕ} (hd : 0 < d) (hn : 3 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ unitCube d)
    {β : ℝ} (hβ : Real.sqrt d / (n : ℝ) < β) :
    (ballPerturbationMeasure x β { y | AreWeaklyIsotonic x y }).toReal ≤
      Real.exp (-randomPerturbationDecayConst d * (n : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hβ_pos : 0 < β := (div_pos hsqrt_pos hn_pos).trans hβ
  have : IsProbabilityMeasure (ballPerturbationMeasure x β) :=
    isProbabilityMeasure_ballPerturbationMeasure hd x hβ_pos
  obtain ⟨t, hdisj, hall⟩ := exists_disjoint_nearly_isosceles_triples hn x hx
  set p : ℝ := (1 / 32 : ℝ) ^ (3 * d)
  have hp_pos : 0 < p := by positivity
  have hp_le_one : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hfactor : ∀ m : Fin ((n + 11) / 12),
      ballPerturbationMeasure x β (tripletPreserveEvent x (t m)) ≤ ENNReal.ofReal (1 - p) := by
    intro m
    obtain ⟨hik, hij, hkj, hle, hgap⟩ := hall m
    have hgap_β : dist (x (t m).1) (x (t m).2.1) - dist (x (t m).1) (x (t m).2.2) ≤
        (3 / 2) * β := hgap.trans (by linarith)
    exact ballPerturbationMeasure_tripletPreserveEvent_le hd x hβ_pos hij hik hkj.symm hle hgap_β
  let r : ℕ := (n + 11) / 12
  have hmeas_le : ballPerturbationMeasure x β { y | AreWeaklyIsotonic x y } ≤
      ENNReal.ofReal ((1 - p) ^ r) := by
    calc ballPerturbationMeasure x β { y | AreWeaklyIsotonic x y }
        ≤ ∏ m : Fin r, ballPerturbationMeasure x β (tripletPreserveEvent x (t m)) :=
          ballPerturbationMeasure_areWeaklyIsotonic_le_prod hd x hβ_pos t hdisj
      _ ≤ ∏ _m : Fin r, ENNReal.ofReal (1 - p) :=
          Finset.prod_le_prod fun m _ ↦ hfactor m
      _ = (ENNReal.ofReal (1 - p)) ^ r := by simp
      _ = ENNReal.ofReal ((1 - p) ^ r) :=
          (ENNReal.ofReal_pow (sub_nonneg.mpr hp_le_one) r).symm
  have htoReal_le : (ballPerturbationMeasure x β { y | AreWeaklyIsotonic x y }).toReal ≤
      (1 - p) ^ r := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    rwa [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp_le_one) r)] at h
  have h1mp_exp : (1 - p) ^ r ≤ Real.exp (-p * (r : ℝ)) := by
    calc (1 - p) ^ r
        ≤ (Real.exp (-p)) ^ r := by
          refine pow_le_pow_left₀ (sub_nonneg.mpr hp_le_one) ?_ r
          linarith [Real.add_one_le_exp (-p)]
      _ = Real.exp ((r : ℝ) * (-p)) := (Real.exp_nat_mul (-p) r).symm
      _ = Real.exp (-p * (r : ℝ)) := by ring_nf
  have hr_ge : (n : ℝ) / 12 ≤ (r : ℝ) := by
    have hnat : n ≤ 12 * r := by omega
    have hreal : (n : ℝ) ≤ 12 * (r : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp_le : Real.exp (-p * (r : ℝ)) ≤
      Real.exp (-randomPerturbationDecayConst d * (n : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [randomPerturbationDecayConst]
    have : p * ((n : ℝ) / 12) ≤ p * (r : ℝ) := mul_le_mul_of_nonneg_left hr_ge hp_pos.le
    linarith
  exact htoReal_le.trans (h1mp_exp.trans hexp_le)

/-- Under the hypotheses of `ballPerturbationMeasure_areWeaklyIsotonic_le`, the probability that
a random ball perturbation lands inside the unit-cube isotonic region `isotonicRegion x` is at
most `exp(-randomPerturbationDecayConst d * n)`. -/
theorem ballPerturbationMeasure_isotonicRegion_le {n d : ℕ} (hd : 0 < d) (hn : 3 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ unitCube d)
    {β : ℝ} (hβ : Real.sqrt d / (n : ℝ) < β) :
    (ballPerturbationMeasure x β (isotonicRegion x)).toReal ≤
      Real.exp (-randomPerturbationDecayConst d * (n : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hβ_pos : 0 < β := (div_pos hsqrt_pos (by positivity)).trans hβ
  have : IsProbabilityMeasure (ballPerturbationMeasure x β) :=
    isProbabilityMeasure_ballPerturbationMeasure hd x hβ_pos
  have hsub : isotonicRegion x ⊆ { y | AreWeaklyIsotonic x y } :=
    fun _ hy ↦ (mem_isotonicRegion_iff.mp hy).2
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    (ballPerturbationMeasure_areWeaklyIsotonic_le hd hn hx hβ)

/-- In dimension `d ≥ 1`, there exists a constant `c > 0` such that for every `3 ≤ n`, every
`n`-point configuration `x` in `[0, 1]^d`, and every ball radius `β > √d / n`, the probability
that an independent uniform `β`-ball perturbation `y` is weakly isotonic to `x` is bounded above
by `exp(-c * n)`. -/
theorem proposition_pr_random (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (β : ℝ),
      3 ≤ n → Function.Injective x → (∀ i, x i ∈ unitCube d) →
      Real.sqrt d / (n : ℝ) < β →
      (ballPerturbationMeasure x β { y | AreWeaklyIsotonic x y }).toReal ≤
        Real.exp (-c * (n : ℝ)) :=
  ⟨randomPerturbationDecayConst d, randomPerturbationDecayConst_pos d,
    fun _ _ _ hn _ hx hβ ↦ ballPerturbationMeasure_areWeaklyIsotonic_le hd hn hx hβ⟩

/-- In dimension `d = 1`, there exists an absolute constant `c > 0` such that for every `3 ≤ n`,
every `n`-point configuration `x` in `[0, 1]`, and every ball radius `β > n⁻¹`, the probability
that an independent uniform `β`-ball perturbation `y` is weakly isotonic to `x` is bounded above
by `exp(-c * n)`. -/
theorem proposition_pr_random_dimOne :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 1)) (β : ℝ),
      3 ≤ n → Function.Injective x → (∀ i, x i ∈ unitCube 1) → (n : ℝ)⁻¹ < β →
      (ballPerturbationMeasure x β { y | AreWeaklyIsotonic x y }).toReal ≤
        Real.exp (-c * (n : ℝ)) := by
  refine ⟨randomPerturbationDecayConst 1, randomPerturbationDecayConst_pos 1,
    fun n x β hn _ hx hβ ↦ ballPerturbationMeasure_areWeaklyIsotonic_le Nat.one_pos hn hx ?_⟩
  simpa [one_div] using hβ

/-- Non-vacuity witness: for every `d ≥ 1` and `n ≥ 3`, there exist an injective `n`-point
configuration `x : Fin n → EuclideanSpace ℝ (Fin d)` inside `unitCube d` and a radius
`β > √d / n` satisfying all hypotheses of `proposition_pr_random`. -/
theorem exists_witness_proposition_pr_random (d : ℕ) (hd : 0 < d) (n : ℕ) (hn : 3 ≤ n) :
    ∃ (x : Fin n → EuclideanSpace ℝ (Fin d)) (β : ℝ),
      Function.Injective x ∧ (∀ i, x i ∈ unitCube d) ∧ Real.sqrt d / (n : ℝ) < β := by
  let j₀ : Fin d := ⟨0, hd⟩
  let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
    ((i : ℝ) / ((n - 1 : ℕ) : ℝ)) • EuclideanSpace.single j₀ (1 : ℝ)
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    positivity
  refine ⟨x, Real.sqrt d / (n : ℝ) + 1, ?_, ?_, by linarith⟩
  · intro i₁ i₂ heq
    have hcoord : x i₁ j₀ = x i₂ j₀ := congrArg (fun v ↦ v j₀) heq
    simp only [x, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
      div_left_inj₀ hnm1_pos.ne', Nat.cast_inj] at hcoord
    exact Fin.ext hcoord
  · intro i
    rw [mem_unitCube_iff]
    intro j
    simp only [x, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs with h
    · rw [mul_one]
      have hi_le : (i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        have : (i : ℕ) ≤ n - 1 := by omega
        exact_mod_cast this
      exact ⟨div_nonneg (Nat.cast_nonneg i) hnm1_pos.le, (div_le_one hnm1_pos).mpr hi_le⟩
    · simp

end MainTheorem

/-! ### 6. Sharpness and concrete counterexamples to the unguarded statement -/

section Counterexamples

/-- For `n ≤ 1`, `0 < d`, and `0 < β`, every perturbation `y` is weakly isotonic to `x`, so the
weak-isotonicity probability equals `1`. -/
theorem ballPerturbationMeasure_areWeaklyIsotonic_eq_one_of_le_one {n d : ℕ}
    (hn : n ≤ 1) (hd : 0 < d) (x : Fin n → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β) :
    ballPerturbationMeasure x β { y | AreWeaklyIsotonic x y } = 1 := by
  have : IsProbabilityMeasure (ballPerturbationMeasure x β) :=
    isProbabilityMeasure_ballPerturbationMeasure hd x hβ
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  have huniv : { y : Fin n → EuclideanSpace ℝ (Fin d) | AreWeaklyIsotonic x y } = Set.univ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, areWeaklyIsotonic_iff]
    intro i j k
    rw [Subsingleton.elim j k]
    simp
  rw [huniv, measure_univ]

private lemma ballPerturbationMeasure_eq_coord_zero {d : ℕ} (hd : 0 < d)
    (x : Fin 2 → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β) :
    ballPerturbationMeasure x β { y : Fin 2 → EuclideanSpace ℝ (Fin d) | y 0 = y 1 } = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := ballPerturbationMeasure x β
  have : ∀ i : Fin 2, IsProbabilityMeasure (uniformBallMeasure (x i) β) :=
    fun i ↦ isProbabilityMeasure_uniformBallMeasure hd (x i) hβ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_ballPerturbationMeasure hd x hβ
  have hind : iIndepFun (fun i (y : Fin 2 → E) ↦ y i) μ :=
    iIndepFun_eval_ballPerturbationMeasure hd x hβ
  have hind01 : IndepFun (fun y : Fin 2 → E ↦ y 0) (fun y : Fin 2 → E ↦ y 1) μ :=
    hind.indepFun (by decide : (0 : Fin 2) ≠ 1)
  let φ : (Fin 2 → E) → E × E := fun y ↦ (y 0, y 1)
  have hφ_meas : Measurable φ := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  let diag : Set (E × E) := { p | p.1 = p.2 }
  have hdiag_meas : MeasurableSet diag := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hmap_prod : μ.map φ =
      (μ.map fun y : Fin 2 → E ↦ y 0).prod (μ.map fun y : Fin 2 → E ↦ y 1) :=
    hind01.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
      (measurable_pi_apply 1).aemeasurable
  have hmap1 : μ.map (fun y : Fin 2 → E ↦ y 1) = uniformBallMeasure (x 1) β := by
    rw [show μ = Measure.pi (fun i ↦ uniformBallMeasure (x i) β) from rfl]
    exact (MeasureTheory.measurePreserving_eval (fun i ↦ uniformBallMeasure (x i) β) 1).map_eq
  calc μ { y : Fin 2 → E | y 0 = y 1 }
      = (μ.map φ) diag := (Measure.map_apply hφ_meas hdiag_meas).symm
    _ = ((μ.map fun y : Fin 2 → E ↦ y 0).prod (uniformBallMeasure (x 1) β)) diag := by
        rw [hmap_prod, hmap1]
    _ = ∫⁻ a : E, uniformBallMeasure (x 1) β (Prod.mk a ⁻¹' diag)
          ∂(μ.map fun y : Fin 2 → E ↦ y 0) :=
        Measure.prod_apply hdiag_meas
    _ = ∫⁻ _a : E, 0 ∂(μ.map fun y : Fin 2 → E ↦ y 0) := by
        refine lintegral_congr fun a ↦ ?_
        have hpre : Prod.mk a ⁻¹' diag = ({a} : Set E) := by
          ext b; simp [diag, eq_comm]
        rw [hpre, uniformBallMeasure_singleton hd (x 1) a β]
    _ = 0 := lintegral_zero

/-- For `n = 2` in any dimension `d ≥ 1`, any injective pair `x : Fin 2 → EuclideanSpace ℝ (Fin d)`,
and any radius `β > 0`, a random perturbation `y` is weakly isotonic to `x` with probability `1`. -/
theorem pr_random_counterexample_n_two {d : ℕ} (hd : 0 < d)
    {x : Fin 2 → EuclideanSpace ℝ (Fin d)} (hx_inj : Function.Injective x)
    {β : ℝ} (hβ : 0 < β) :
    ballPerturbationMeasure x β { y | AreWeaklyIsotonic x y } = 1 := by
  have : IsProbabilityMeasure (ballPerturbationMeasure x β) :=
    isProbabilityMeasure_ballPerturbationMeasure hd x hβ
  have hx01 : x 0 ≠ x 1 := hx_inj.ne (by decide)
  have hsub : { y : Fin 2 → EuclideanSpace ℝ (Fin d) | y 0 ≠ y 1 } ⊆
      { y | AreWeaklyIsotonic x y } := by
    intro y hy
    have hy01 : y 0 ≠ y 1 := hy
    rw [Set.mem_ofPred_eq, areWeaklyIsotonic_iff]
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
    · simp
    · simp [dist_pos.mpr hx01, dist_pos.mpr hy01]
    · simp only [dist_self]
      exact iff_of_false (not_lt.mpr dist_nonneg) (not_lt.mpr dist_nonneg)
    · simp
    · simp
    · simp only [dist_self]
      exact iff_of_false (not_lt.mpr dist_nonneg) (not_lt.mpr dist_nonneg)
    · simp [dist_pos.mpr hx01.symm, dist_pos.mpr hy01.symm]
    · simp
  have hcompl_zero : ballPerturbationMeasure x β
      ({ y : Fin 2 → EuclideanSpace ℝ (Fin d) | AreWeaklyIsotonic x y }ᶜ) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ballPerturbationMeasure_eq_coord_zero hd x hβ)
    by_contra hne
    exact hy (hsub hne)
  exact prob_compl_eq_zero_iff (measurableSet_areWeaklyIsotonic x) |>.mp hcompl_zero

/-- Concrete two-point counterexample in `unitCube 1` at `β = 1 > 2⁻¹`: the configuration
`x = ![0, 1]` is injective in `[0, 1]`, yet its weak-isotonicity probability equals `1`, strictly
exceeding `exp(-2 * c)` for every `c > 0`. -/
theorem not_pr_random_unguarded_n_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (β : ℝ),
      Function.Injective x ∧ (∀ i, x i ∈ unitCube 1) ∧ ((2 : ℝ)⁻¹ < β) ∧
        (ballPerturbationMeasure x β { y | AreWeaklyIsotonic x y }).toReal = 1 ∧
        ∀ c : ℝ, 0 < c →
          Real.exp (-c * (2 : ℝ)) <
            (ballPerturbationMeasure x β { y | AreWeaklyIsotonic x y }).toReal := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![0, EuclideanSpace.single 0 (1 : ℝ)]
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 : (x 0) 0 = (x 1) 0 := congrArg (fun v ↦ v 0) hij
      simp [x] at h0
    · have h0 : (x 1) 0 = (x 0) 0 := congrArg (fun v ↦ v 0) hij
      simp [x] at h0
    · rfl
  have hx_cube : ∀ i, x i ∈ unitCube 1 := by
    intro i
    rw [mem_unitCube_iff]
    intro j
    fin_cases i <;> fin_cases j <;> simp [x]
  have hprob : ballPerturbationMeasure x 1 { y | AreWeaklyIsotonic x y } = 1 :=
    pr_random_counterexample_n_two Nat.one_pos hx_inj zero_lt_one
  have htoReal : (ballPerturbationMeasure x 1 { y | AreWeaklyIsotonic x y }).toReal = 1 := by
    rw [hprob, ENNReal.toReal_one]
  refine ⟨x, 1, hx_inj, hx_cube, by norm_num, htoReal, fun c hc ↦ ?_⟩
  rw [htoReal, Real.exp_lt_one_iff]
  linarith

/-- Concrete three-point `(6, 8, 10)` Pythagorean configuration in `unitCube 100`:
`x 0 = 0`, `x 1` is the all-ones vector, and `x 2` has `1` in the first `36` coordinates and `0`
in the remaining `64` coordinates. -/
noncomputable def pythagoreanTripleConfig : Fin 3 → EuclideanSpace ℝ (Fin 100)
  | 0 => 0
  | 1 => WithLp.toLp 2 (fun _ : Fin 100 ↦ (1 : ℝ))
  | 2 => WithLp.toLp 2 (fun j : Fin 100 ↦ if (j : ℕ) < 36 then (1 : ℝ) else 0)

@[simp, grind =]
theorem pythagoreanTripleConfig_zero :
    pythagoreanTripleConfig 0 = 0 := by rfl

@[simp, grind =]
theorem pythagoreanTripleConfig_one :
    pythagoreanTripleConfig 1 = WithLp.toLp 2 (fun _ : Fin 100 ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem pythagoreanTripleConfig_two :
    pythagoreanTripleConfig 2 =
      WithLp.toLp 2 (fun j : Fin 100 ↦ if (j : ℕ) < 36 then (1 : ℝ) else 0) := by rfl

/-- Every point of `pythagoreanTripleConfig` lies in `unitCube 100`. -/
theorem pythagoreanTripleConfig_mem_unitCube (i : Fin 3) :
    pythagoreanTripleConfig i ∈ unitCube 100 := by
  rw [mem_unitCube_iff]
  intro j
  fin_cases i
  · exact (mem_unitCube_iff.mp (zero_mem_unitCube 100)) j
  · simp [pythagoreanTripleConfig]
  · by_cases hj : (j : ℕ) < 36 <;> simp [pythagoreanTripleConfig, hj]

/-- The Euclidean distance between `pythagoreanTripleConfig 0` and `pythagoreanTripleConfig 1`
equals `10`. -/
theorem dist_pythagoreanTripleConfig_zero_one :
    dist (pythagoreanTripleConfig 0) (pythagoreanTripleConfig 1) = 10 := by
  rw [dist_eq_norm]
  have hsq : ‖pythagoreanTripleConfig 0 - pythagoreanTripleConfig 1‖ ^ 2 = (10 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [pythagoreanTripleConfig]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma sum_fin100_lt36 :
    (∑ j : Fin 100, if (j : ℕ) < 36 then (1 : ℝ) else 0) = 36 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < 36 then (1 : ℝ) else 0) 100]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range 100).filter (fun k ↦ k < 36) = Finset.range 36 := by
    ext k; simp; omega
  rw [hfilt]
  simp

/-- The Euclidean distance between `pythagoreanTripleConfig 0` and `pythagoreanTripleConfig 2`
equals `6`. -/
theorem dist_pythagoreanTripleConfig_zero_two :
    dist (pythagoreanTripleConfig 0) (pythagoreanTripleConfig 2) = 6 := by
  rw [dist_eq_norm]
  have hsq : ‖pythagoreanTripleConfig 0 - pythagoreanTripleConfig 2‖ ^ 2 = (6 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ j : Fin 100,
        ‖(pythagoreanTripleConfig 0 - pythagoreanTripleConfig 2) j‖ ^ 2 =
          if (j : ℕ) < 36 then (1 : ℝ) else 0 := fun j ↦ by
      by_cases hj : (j : ℕ) < 36 <;> simp [pythagoreanTripleConfig, hj]
    simp_rw [hterm]
    rw [sum_fin100_lt36]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- The Euclidean distance between `pythagoreanTripleConfig 1` and `pythagoreanTripleConfig 2`
equals `8`. -/
theorem dist_pythagoreanTripleConfig_one_two :
    dist (pythagoreanTripleConfig 1) (pythagoreanTripleConfig 2) = 8 := by
  rw [dist_eq_norm]
  have hsq : ‖pythagoreanTripleConfig 1 - pythagoreanTripleConfig 2‖ ^ 2 = (8 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ j : Fin 100,
        ‖(pythagoreanTripleConfig 1 - pythagoreanTripleConfig 2) j‖ ^ 2 =
          (1 : ℝ) - (if (j : ℕ) < 36 then (1 : ℝ) else 0) := fun j ↦ by
      by_cases hj : (j : ℕ) < 36 <;> simp [pythagoreanTripleConfig, hj]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, sum_fin100_lt36]
    simp
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- The three points of `pythagoreanTripleConfig` are pairwise distinct. -/
theorem injective_pythagoreanTripleConfig : Function.Injective pythagoreanTripleConfig := by
  intro i j hij
  have hd0 : dist (pythagoreanTripleConfig i) (pythagoreanTripleConfig j) = 0 := by
    simp [hij]
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk] at hd0 ⊢
  · rw [dist_pythagoreanTripleConfig_zero_one] at hd0; norm_num at hd0
  · rw [dist_pythagoreanTripleConfig_zero_two] at hd0; norm_num at hd0
  · rw [dist_comm, dist_pythagoreanTripleConfig_zero_one] at hd0; norm_num at hd0
  · rw [dist_pythagoreanTripleConfig_one_two] at hd0; norm_num at hd0
  · rw [dist_comm, dist_pythagoreanTripleConfig_zero_two] at hd0; norm_num at hd0
  · rw [dist_comm, dist_pythagoreanTripleConfig_one_two] at hd0; norm_num at hd0

private lemma min_edge_diff_pythagoreanTripleConfig (a b c : Fin 3) (hbc : b ≠ c) :
    2 ≤ |dist (pythagoreanTripleConfig a) (pythagoreanTripleConfig b) -
          dist (pythagoreanTripleConfig a) (pythagoreanTripleConfig c)| := by
  have hd01 := dist_pythagoreanTripleConfig_zero_one
  have hd02 := dist_pythagoreanTripleConfig_zero_two
  have hd12 := dist_pythagoreanTripleConfig_one_two
  have hd10 : dist (pythagoreanTripleConfig 1) (pythagoreanTripleConfig 0) = 10 := by
    rwa [dist_comm]
  have hd20 : dist (pythagoreanTripleConfig 2) (pythagoreanTripleConfig 0) = 6 := by
    rwa [dist_comm]
  have hd21 : dist (pythagoreanTripleConfig 2) (pythagoreanTripleConfig 1) = 8 := by
    rwa [dist_comm]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [Fin.reduceFinMk] at hbc ⊢
  all_goals first | exact absurd rfl hbc |
    ((try simp only [dist_self]); (try rw [hd01]); (try rw [hd02]); (try rw [hd12]);
     (try rw [hd10]); (try rw [hd20]); (try rw [hd21]); norm_num)

/-- Every perturbation `y` with `y i ∈ Metric.ball (pythagoreanTripleConfig i) β` (`β ≤ 1 / 2`)
is deterministically weakly isotonic to `pythagoreanTripleConfig`. -/
theorem areWeaklyIsotonic_pythagoreanTripleConfig_of_mem_balls
    {β : ℝ} (hβ_le : β ≤ 1 / 2) {y : Fin 3 → EuclideanSpace ℝ (Fin 100)}
    (hy : ∀ i : Fin 3, y i ∈ Metric.ball (pythagoreanTripleConfig i) β) :
    AreWeaklyIsotonic pythagoreanTripleConfig y := by
  have hpair : ∀ u v : Fin 3,
      |dist (y u) (y v) - dist (pythagoreanTripleConfig u) (pythagoreanTripleConfig v)| <
        2 * β := by
    intro u v
    have hu : dist (y u) (pythagoreanTripleConfig u) < β := Metric.mem_ball.mp (hy u)
    have hv : dist (y v) (pythagoreanTripleConfig v) < β := Metric.mem_ball.mp (hy v)
    calc |dist (y u) (y v) - dist (pythagoreanTripleConfig u) (pythagoreanTripleConfig v)|
        ≤ |dist (y u) (y v) - dist (pythagoreanTripleConfig u) (y v)| +
            |dist (pythagoreanTripleConfig u) (y v) -
              dist (pythagoreanTripleConfig u) (pythagoreanTripleConfig v)| :=
          abs_sub_le _ _ _
      _ ≤ dist (y u) (pythagoreanTripleConfig u) +
            dist (y v) (pythagoreanTripleConfig v) := by
          refine add_le_add (abs_dist_sub_le _ _ _) ?_
          rw [dist_comm (pythagoreanTripleConfig u) (y v),
            dist_comm (pythagoreanTripleConfig u) (pythagoreanTripleConfig v)]
          exact abs_dist_sub_le _ _ _
      _ < β + β := add_lt_add hu hv
      _ = 2 * β := (two_mul β).symm
  rw [areWeaklyIsotonic_iff]
  intro a b c
  by_cases hbc : b = c
  · subst hbc; simp
  · have hgap := min_edge_diff_pythagoreanTripleConfig a b c hbc
    have hab := hpair a b
    have hac := hpair a c
    rw [abs_lt] at hab hac
    cases abs_cases (dist (pythagoreanTripleConfig a) (pythagoreanTripleConfig b) -
        dist (pythagoreanTripleConfig a) (pythagoreanTripleConfig c)) <;>
      (constructor <;> intro h <;> linarith)

/-- High-dimensional counterexample (`d = 100`, `n = 3`, `β = 2 / 5 > 3⁻¹`): the injective
three-point configuration `pythagoreanTripleConfig` in `unitCube 100` satisfies `3⁻¹ < 2 / 5`, yet
its random `(2 / 5)`-ball perturbation is weakly isotonic with probability `1 > exp(-3 * c)` for
every `c > 0`. -/
theorem pr_random_counterexample_high_dim :
    Function.Injective pythagoreanTripleConfig ∧
      (∀ i, pythagoreanTripleConfig i ∈ unitCube 100) ∧
      ((3 : ℝ)⁻¹ < (2 / 5 : ℝ)) ∧
      ballPerturbationMeasure pythagoreanTripleConfig (2 / 5)
        { y | AreWeaklyIsotonic pythagoreanTripleConfig y } = 1 ∧
      ∀ c : ℝ, 0 < c →
        Real.exp (-c * (3 : ℝ)) <
          (ballPerturbationMeasure pythagoreanTripleConfig (2 / 5)
            { y | AreWeaklyIsotonic pythagoreanTripleConfig y }).toReal := by
  have hd : 0 < 100 := by decide
  have hβ : (0 : ℝ) < 2 / 5 := by norm_num
  have : IsProbabilityMeasure (ballPerturbationMeasure pythagoreanTripleConfig (2 / 5)) :=
    isProbabilityMeasure_ballPerturbationMeasure hd pythagoreanTripleConfig hβ
  have hballs_sub : (Set.univ.pi fun i : Fin 3 ↦ Metric.ball (pythagoreanTripleConfig i) (2 / 5)) ⊆
      { y | AreWeaklyIsotonic pythagoreanTripleConfig y } := fun y hy ↦
    areWeaklyIsotonic_pythagoreanTripleConfig_of_mem_balls (by norm_num) fun i ↦
      hy i (Set.mem_univ i)
  have hprob : ballPerturbationMeasure pythagoreanTripleConfig (2 / 5)
      { y | AreWeaklyIsotonic pythagoreanTripleConfig y } = 1 := by
    refine le_antisymm (prob_le_one) ?_
    calc (1 : ℝ≥0∞)
        = ballPerturbationMeasure pythagoreanTripleConfig (2 / 5)
            (Set.univ.pi fun i ↦ Metric.ball (pythagoreanTripleConfig i) (2 / 5)) :=
          (ballPerturbationMeasure_univ_pi_balls hd pythagoreanTripleConfig hβ).symm
      _ ≤ ballPerturbationMeasure pythagoreanTripleConfig (2 / 5)
            { y | AreWeaklyIsotonic pythagoreanTripleConfig y } :=
          measure_mono hballs_sub
  refine ⟨injective_pythagoreanTripleConfig, pythagoreanTripleConfig_mem_unitCube,
    by norm_num, hprob, fun c hc ↦ ?_⟩
  rw [hprob, ENNReal.toReal_one, Real.exp_lt_one_iff]
  linarith

end Counterexamples

end Papers.arxiv_1904_12994
