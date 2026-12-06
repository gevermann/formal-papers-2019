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

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_1909_04351.ProblemDefs
public import TauCeti.Analysis.Convex.SubgradientImage

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Subgradients, Domain Regularity, and Minimizer Existence

Foundational convex-analytic and geometric lemmas supporting the distributed subgradient averaging
algorithm over heterogeneous compact convex constraint sets.

## Main declarations

* **Simplex characterization & compactness**: `convexHull_union_eq_simplex_sum`,
  `mem_convexHull_union_iff_simplex_sum`, `isCompact_convexHull_union`.
* **Subgradients, Lipschitz continuity & minimizers**: `convex_hilbertSubdiff_nonempty`,
  `lipschitzOn_of_subgradBoundOn_convex`, `totalObj_lipschitzOn_feasibleSet`,
  `ConvexCompactProblem.isCompact_feasibleSet`, `ConvexCompactProblem.continuous_totalObj`,
  `exists_minimizer_of_convexCompactProblem`, `exists_individual_subgradBoundOn_convexHull`,
  `total_subgradBoundOn_of_convexCompactProblem`.
* **Sum vs. individual subgradient separation witness**:
  `sum_subgrad_bound_zero_individual_nonzero_witness`.
* **Extended-real domain regularity**: `erealSum`, `BoundedSubgradDomainAssump`,
  `erealSum_ne_bot`, `setOf_erealSum_ne_top`, `convex_epigraph_erealSum`,
  `bounded_subdifferential_of_domain_dist`,
  `subgradientImage_nonempty_and_bounded_of_domain_dist`,
  `boundedSubgradDomainAssump_witness`.

## Source correspondence

Formalizes the convex hull and Lipschitz results of Section 2.1 (Lemma 1) and Appendix 7.1, the
domain-distance sufficient condition for bounded subdifferentials in Appendix 7.2 (Assumption 5 and
Lemma 2), and the local subgradient bound and separation witness for Appendix 7.4 of Romao,
Margellos, Notarstefano, and Papachristodoulou (`arXiv:1909.04351v2`).

## Formalization notes

Assumption 1(iii) bounds subgradients of the total objective `totalObj f` on `⋃ i, X i`, whereas
Appendix 7.4 (Lemma 4) treats the same constant `L` as a bound on individual local subgradients
`g_i` over `convexHull ℝ (⋃ j, X j)`. `sum_subgrad_bound_zero_individual_nonzero_witness` shows that
`L = 0` can hold for `totalObj f` while local subgradients have norm `1`;
`exists_individual_subgradBoundOn_convexHull` proves that a finite uniform local bound `L_ind ≥ 0`
always exists under `ConvexCompactProblem`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1909_04351

/-! ### 1. Convex Hull of Union, Subgradient Bounds, and Minimizer Existence -/

section SubgradientsAndMinimizers

/-- Characterization of the convex hull of a finite union of nonempty convex sets in `ℝⁿ` as
simplex-weighted sums `∑ i, γ i • x i` with `γ i ≥ 0`, `∑ i, γ i = 1`, and `x i ∈ X i`. -/
theorem convexHull_union_eq_simplex_sum {m n : ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hX : ∀ i, (X i).Nonempty ∧ Convex ℝ (X i)) :
    convexHull ℝ (⋃ i, X i) =
      {z | ∃ (γ : Fin m → ℝ) (x : Fin m → EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ γ i) ∧ (∑ i, γ i = 1) ∧ (∀ i, x i ∈ X i) ∧ z = ∑ i, γ i • x i} := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | ∃ (γ : Fin m → ℝ) (x : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ γ i) ∧ (∑ i, γ i = 1) ∧ (∀ i, x i ∈ X i) ∧ z = ∑ i, γ i • x i}
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · intro y hy
    obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hy
    let x₀ : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ (hX j).1.some
    refine ⟨fun j ↦ if j = i then 1 else 0, fun j ↦ if j = i then y else x₀ j,
      fun j ↦ by by_cases hj : j = i <;> simp [hj], by simp, fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using hyi
      · simpa [hj] using (hX j).1.some_mem
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
  · rintro _ ⟨γ, x, hγ₀, hγ₁, hx, rfl⟩ _ ⟨β, y, hβ₀, hβ₁, hy, rfl⟩ a b ha hb hab
    have hex : ∀ i, ∃ u ∈ X i,
        (a * γ i + b * β i) • u = (a * γ i) • x i + (b * β i) • y i :=
      fun i ↦ (hX i).2.exists_mem_add_smul_eq (hx i) (hy i)
        (mul_nonneg ha (hγ₀ i)) (mul_nonneg hb (hβ₀ i))
    choose u hu hcomb using hex
    refine ⟨fun i ↦ a * γ i + b * β i, u,
      fun i ↦ add_nonneg (mul_nonneg ha (hγ₀ i)) (mul_nonneg hb (hβ₀ i)), ?_, hu, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hγ₁, hβ₁, mul_one, hab]
    · simp only [hcomb, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  · rintro _ ⟨γ, x, hγ₀, hγ₁, hx, rfl⟩
    exact (convex_convexHull ℝ (⋃ i, X i)).sum_mem (fun i _ ↦ hγ₀ i) hγ₁
      (fun i _ ↦ subset_convexHull ℝ (⋃ j, X j) (Set.mem_iUnion.mpr ⟨i, hx i⟩))

/-- Membership characterization for `convexHull ℝ (⋃ i, X i)` as a simplex-weighted sum across
nonempty convex constraint sets. -/
theorem mem_convexHull_union_iff_simplex_sum {m n : ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hX : ∀ i, (X i).Nonempty ∧ Convex ℝ (X i)) {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ convexHull ℝ (⋃ i, X i) ↔
      ∃ (γ : Fin m → ℝ) (x : Fin m → EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ γ i) ∧ (∑ i, γ i = 1) ∧ (∀ i, x i ∈ X i) ∧ z = ∑ i, γ i • x i := by
  rw [convexHull_union_eq_simplex_sum hX, Set.mem_ofPred_eq]

/-- Compactness of the convex hull of a finite union of compact convex sets in `ℝⁿ`. -/
theorem isCompact_convexHull_union {m n : ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hX : ∀ i, IsCompact (X i) ∧ Convex ℝ (X i)) :
    IsCompact (convexHull ℝ (⋃ i, X i)) :=
  (isCompact_iUnion fun i ↦ (hX i).1).convexHull

/-- Every real-valued function convex on all of `ℝⁿ` has a nonempty Hilbert subdifferential at
every point. -/
theorem convex_hilbertSubdiff_nonempty {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Optimization.hilbertSubdiff g x).Nonempty := by
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (g p.1 : EReal) ≤ p.2} := by
    simpa only [Set.mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg
  have hx : x ∈ interior {z | (g z : EReal) ≠ ⊤} := by
    simp [EReal.coe_ne_top]
  simpa only [Optimization.hilbertSubdiff_def] using
    TauCeti.nonempty_subdifferential_of_mem_interior hepi (fun z ↦ EReal.coe_ne_bot (g z)) hx

/-- A real-valued convex function on `ℝⁿ` whose Hilbert subgradients on `K` have norm bounded by
`L` is `L`-Lipschitz on `K`. -/
theorem lipschitzOn_of_subgradBoundOn_convex {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {K : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hL : SubgradBoundOn g K L) :
    ∀ u ∈ K, ∀ w ∈ K, |g u - g w| ≤ L * ‖u - w‖ := by
  intro u hu w hw
  obtain ⟨ξu, hξu⟩ := convex_hilbertSubdiff_nonempty hg u
  obtain ⟨ξw, hξw⟩ := convex_hilbertSubdiff_nonempty hg w
  have h1 : g u - g w ≤ L * ‖u - w‖ := by
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hξu w
    have hin : g u - g w ≤ ⟪ξu, u - w⟫_ℝ := by
      have : -⟪ξu, w - u⟫_ℝ = ⟪ξu, u - w⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hcs : ⟪ξu, u - w⟫_ℝ ≤ ‖ξu‖ * ‖u - w‖ := real_inner_le_norm ξu (u - w)
    have hbd : ‖ξu‖ * ‖u - w‖ ≤ L * ‖u - w‖ :=
      mul_le_mul_of_nonneg_right (hL.norm_le hu hξu) (norm_nonneg _)
    linarith
  have h2 : g w - g u ≤ L * ‖u - w‖ := by
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hξw u
    have hin : g w - g u ≤ ⟪ξw, w - u⟫_ℝ := by
      have : -⟪ξw, u - w⟫_ℝ = ⟪ξw, w - u⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hcs : ⟪ξw, w - u⟫_ℝ ≤ ‖ξw‖ * ‖w - u‖ := real_inner_le_norm ξw (w - u)
    have hbd : ‖ξw‖ * ‖w - u‖ ≤ L * ‖u - w‖ := by
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (hL.norm_le hw hξw) (norm_nonneg _)
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- If `totalObj f` has subgradients bounded by `L` on `⋃ i, X i`, then `totalObj f` is
`L`-Lipschitz on `feasibleSet X`. -/
theorem totalObj_lipschitzOn_feasibleSet {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    (hf : ConvexCompactProblem f X)
    (hL : SubgradBoundOn (totalObj f) (⋃ i, X i) L) :
    ∀ x ∈ feasibleSet X, ∀ y ∈ feasibleSet X, |totalObj f x - totalObj f y| ≤ L * ‖x - y‖ := by
  intro x hx y hy
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [totalObj_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_self, abs_zero]
    exact mul_nonneg hL.nonneg (norm_nonneg _)
  · have hsub : feasibleSet X ⊆ ⋃ i, X i :=
      (feasibleSet_subset X ⟨0, hm⟩).trans (Set.subset_iUnion X ⟨0, hm⟩)
    exact lipschitzOn_of_subgradBoundOn_convex hf.convexOn_totalObj (hL.mono hsub) x hx y hy

/-- Under `ConvexCompactProblem` with `m ≥ 1`, the feasible set `feasibleSet X` is compact. -/
theorem ConvexCompactProblem.isCompact_feasibleSet {m n : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} (h : ConvexCompactProblem f X) :
    IsCompact (feasibleSet X) :=
  (h.isCompact 0).of_isClosed_subset h.isClosed_feasibleSet (feasibleSet_subset X 0)

/-- Under `ConvexCompactProblem`, `totalObj f` is continuous on all of `ℝⁿ`. -/
theorem ConvexCompactProblem.continuous_totalObj {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} (h : ConvexCompactProblem f X) :
    Continuous (totalObj f) := by
  rw [← continuousOn_univ, ← interior_univ]
  exact h.convexOn_totalObj.continuousOn_interior

/-- Every `ConvexCompactProblem` with `m ≥ 1` admits a global minimizer `xStar` on
`feasibleSet X`. -/
theorem exists_minimizer_of_convexCompactProblem {m n : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} (h : ConvexCompactProblem f X) :
    ∃ xStar, IsMinimizer f X xStar :=
  h.isCompact_feasibleSet.exists_isMinOn h.nonempty_inter h.continuous_totalObj.continuousOn

/-- Under `ConvexCompactProblem` with `m ≥ 1`, all local objectives `f i` admit a uniform
subgradient norm bound `L_ind ≥ 0` over the compact set `convexHull ℝ (⋃ j, X j)`. -/
theorem exists_individual_subgradBoundOn_convexHull {m n : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} (h : ConvexCompactProblem f X) :
    ∃ L_ind ≥ 0, ∀ i : Fin m, SubgradBoundOn (f i) (convexHull ℝ (⋃ j, X j)) L_ind := by
  set K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (⋃ j, X j)
  have hK : IsCompact K := isCompact_convexHull_union fun j ↦ ⟨h.isCompact j, h.convex j⟩
  have hbound : ∀ i : Fin m, ∃ R : ℝ,
      ∀ x ∈ K, ∀ ξ ∈ Optimization.hilbertSubdiff (f i) x, ‖ξ‖ ≤ R := by
    intro i
    have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (f i p.1 : EReal) ≤ p.2} := by
      simpa only [Set.mem_univ, ite_true] using
        TauCeti.convexOn_iff_convex_epigraph_ite.1 (h.convexOn i)
    have hKD : K ⊆ interior {z | (f i z : EReal) ≠ ⊤} := by
      simp [EReal.coe_ne_top]
    simpa only [Optimization.hilbertSubdiff_def] using
      TauCeti.exists_norm_le_of_mem_subdifferential hepi
        (fun z ↦ EReal.coe_ne_bot (f i z)) hK hKD
  choose R hR using hbound
  let L_ind : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (R i) 0)
  have hL0 : 0 ≤ L_ind :=
    le_trans (le_max_right (R 0) 0)
      (Finset.le_sup' (fun i ↦ max (R i) 0) (Finset.mem_univ (0 : Fin m)))
  refine ⟨L_ind, hL0, fun i ↦ ⟨hL0, fun x hx ξ hξ ↦ ?_⟩⟩
  exact (hR i x hx ξ hξ).trans
    ((le_max_left (R i) 0).trans
      (Finset.le_sup' (fun j ↦ max (R j) 0) (Finset.mem_univ i)))

/-- Under `ConvexCompactProblem`, `totalObj f` has uniformly bounded Hilbert subgradients on
`⋃ i, X i`. -/
theorem total_subgradBoundOn_of_convexCompactProblem {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} (h : ConvexCompactProblem f X) :
    ∃ L ≥ 0, SubgradBoundOn (totalObj f) (⋃ i, X i) L := by
  have hK : IsCompact (⋃ i, X i) := isCompact_iUnion fun i ↦ h.isCompact i
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (totalObj f p.1 : EReal) ≤ p.2} := by
    simpa only [Set.mem_univ, ite_true] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 h.convexOn_totalObj
  have hKD : (⋃ i, X i) ⊆ interior {z | (totalObj f z : EReal) ≠ ⊤} := by
    simp [EReal.coe_ne_top]
  obtain ⟨R, hR⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hepi
    (fun z ↦ EReal.coe_ne_bot (totalObj f z)) hK hKD
  refine ⟨max R 0, le_max_right R 0, le_max_right R 0, fun x hx ξ hξ ↦ ?_⟩
  rw [Optimization.hilbertSubdiff_def] at hξ
  exact (hR x hx ξ hξ).trans (le_max_left R 0)

end SubgradientsAndMinimizers

/-! ### 2. Sum vs. Individual Subgradients Witness -/

section SeparationWitness

/-- Explicit two-agent witness on `ℝ` (`X₀ = X₁ = [-1, 1]`, `f₀(x) = x`, `f₁(x) = -x`) showing that
the total objective `totalObj f = 0` has subgradient bound `L = 0` on `⋃ i, X i`, while the local
objective `f₀` has a subgradient of norm `1` and Lipschitz variation `1` on
`convexHull ℝ (⋃ i, X i)`. -/
theorem sum_subgrad_bound_zero_individual_nonzero_witness :
    let X : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Metric.closedBall 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ if i = 0 then x 0 else -(x 0)
    ConvexCompactProblem f X ∧
      SubgradBoundOn (totalObj f) (⋃ i, X i) 0 ∧
      (∃ g₀ ∈ Optimization.hilbertSubdiff (f 0) 0, ‖g₀‖ = 1) ∧
      ∃ u ∈ convexHull ℝ (⋃ i, X i), |f 0 u - f 0 0| = 1 := by
  intro X f
  have hconv : ∀ i, ConvexOn ℝ Set.univ (f i) := by
    intro i
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    by_cases hi : i = 0
    · simp [f, hi, smul_eq_mul]
    · simp only [f, hi, ite_false, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  have hcomp : ∀ i, IsCompact (X i) ∧ Convex ℝ (X i) :=
    fun _ ↦ ⟨isCompact_closedBall 0 1, convex_closedBall 0 1⟩
  have hint : (interior (feasibleSet X)).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, fun z hz ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩⟩
    exact mem_feasibleSet_iff.mpr fun _ ↦ Metric.ball_subset_closedBall hz
  have htot : ∀ z, totalObj f z = 0 := fun z ↦ by
    simp [totalObj_apply, f, Fin.sum_univ_two]
  have hbd : SubgradBoundOn (totalObj f) (⋃ i, X i) 0 := by
    refine ⟨le_rfl, fun x _ ξ hξ ↦ ?_⟩
    have hle := Optimization.mem_hilbertSubdiff_iff.mp hξ (x + ξ)
    rw [htot, htot, add_sub_cancel_left, zero_add] at hle
    have hsq : ‖ξ‖ ^ 2 ≤ 0 := by
      simpa only [real_inner_self_eq_norm_sq] using hle
    have hnorm0 : ‖ξ‖ = 0 := by
      nlinarith [sq_nonneg ‖ξ‖, norm_nonneg ξ]
    exact hnorm0.le
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).norm_eq_one 0
  have he₀_sub : e₀ ∈ Optimization.hilbertSubdiff (f 0) 0 := by
    refine Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_
    simp [f, e₀, EuclideanSpace.inner_single_left]
  have he₀_mem : e₀ ∈ convexHull ℝ (⋃ i, X i) := by
    refine subset_convexHull ℝ (⋃ i, X i) (Set.mem_iUnion.mpr ⟨0, ?_⟩)
    simp [X, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have he₀_diff : |f 0 e₀ - f 0 0| = 1 := by
    have hv : e₀ 0 = 1 := by simp [e₀]
    simp [f, hv]
  exact ⟨⟨hconv, hcomp, hint⟩, hbd, ⟨e₀, he₀_sub, he₀_norm⟩, ⟨e₀, he₀_mem, he₀_diff⟩⟩

end SeparationWitness

/-! ### 3. Extended-Real Domain Condition for Bounded Subdifferentials -/

section ExtendedRealDomain

/-- Extended-real sum `∑ i, f i x` of local extended-real objectives. -/
@[expose] noncomputable def erealSum {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ∑ i, f i x

/-- Definitional unfolding of `erealSum`. -/
theorem erealSum_def {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → EReal) :
    erealSum f = fun x ↦ ∑ i, f i x := rfl

/-- Evaluation of `erealSum` as a finite sum in `EReal`. -/
@[simp, grind =]
theorem erealSum_apply {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : erealSum f x = ∑ i, f i x := rfl

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hg i (Finset.mem_insert_self i s), ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)⟩

private lemma finset_sum_ereal_ne_top_iff {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊥) : (∑ i ∈ s, g i ≠ ⊤) ↔ ∀ i ∈ s, g i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hgi : g i ≠ ⊥ := hg i (Finset.mem_insert_self i s)
    have hgs : ∑ j ∈ s, g j ≠ ⊥ :=
      finset_sum_ereal_ne_bot s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [EReal.add_ne_top_iff_ne_top₂ hgi hgs,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj), Finset.forall_mem_insert]

private lemma finset_sum_coe_ereal {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ s, (g i : EReal) = ((∑ i ∈ s, g i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]

/-- A finite sum of extended-real functions that never attain `⊥` also never attains `⊥`. -/
theorem erealSum_ne_bot {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ i x, f i x ≠ ⊥) (x : EuclideanSpace ℝ (Fin n)) : erealSum f x ≠ ⊥ :=
  finset_sum_ereal_ne_bot Finset.univ fun i _ ↦ hbot i x

/-- The effective domain of `erealSum f` equals the intersection of the local effective domains
when no `f i` attains `⊥`. -/
theorem setOf_erealSum_ne_top {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ i x, f i x ≠ ⊥) :
    {z | erealSum f z ≠ ⊤} = ⋂ j, {z | f j z ≠ ⊤} := by
  ext z
  simp only [Set.mem_ofPred_eq, erealSum_apply, Set.mem_iInter]
  simpa only [Finset.mem_univ, forall_true_left] using
    finset_sum_ereal_ne_top_iff Finset.univ fun i _ ↦ hbot i z

/-- If every `f i` never attains `⊥` and has convex real epigraph, then `erealSum f` has convex
real epigraph. -/
theorem convex_epigraph_erealSum {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ i x, f i x ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f i p.1 ≤ p.2}) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | erealSum f p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, erealSum_apply] at hp₁ hp₂ ⊢
  have hnt₁ : erealSum f p₁.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top p₁.2) hp₁
  have hnt₂ : erealSum f p₂.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top p₂.2) hp₂
  have hmem₁ : ∀ i, f i p₁.1 ≠ ⊤ := by
    have h := (setOf_erealSum_ne_top hbot).subset hnt₁
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using h
  have hmem₂ : ∀ i, f i p₂.1 ≠ ⊤ := by
    have h := (setOf_erealSum_ne_top hbot).subset hnt₂
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using h
  have hpt : ∀ i, f i (a • p₁.1 + b • p₂.1) ≤
      ((a * (f i p₁.1).toReal + b * (f i p₂.1).toReal : ℝ) : EReal) :=
    fun i ↦ TauCeti.le_coe_of_convex_epigraph (hconv i) (hmem₁ i) (hmem₂ i) ha hb hab
  have hsum_le : ∑ i, f i (a • p₁.1 + b • p₂.1) ≤
      ∑ i, ((a * (f i p₁.1).toReal + b * (f i p₂.1).toReal : ℝ) : EReal) :=
    Finset.sum_le_sum fun i _ ↦ hpt i
  rw [finset_sum_coe_ereal] at hsum_le
  have hr₁ : ∑ i, (f i p₁.1).toReal ≤ p₁.2 := by
    have hcoe : ((∑ i, (f i p₁.1).toReal : ℝ) : EReal) ≤ (p₁.2 : EReal) := by
      rw [← finset_sum_coe_ereal]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) hp₁
      exact EReal.coe_toReal (hmem₁ i) (hbot i p₁.1)
    exact EReal.coe_le_coe_iff.mp hcoe
  have hr₂ : ∑ i, (f i p₂.1).toReal ≤ p₂.2 := by
    have hcoe : ((∑ i, (f i p₂.1).toReal : ℝ) : EReal) ≤ (p₂.2 : EReal) := by
      rw [← finset_sum_coe_ereal]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) hp₂
      exact EReal.coe_toReal (hmem₂ i) (hbot i p₂.1)
    exact EReal.coe_le_coe_iff.mp hcoe
  have hreal : ∑ i, (a * (f i p₁.1).toReal + b * (f i p₂.1).toReal) ≤ a * p₁.2 + b * p₂.2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith [hr₁, hr₂]
  exact hsum_le.trans (EReal.coe_le_coe_iff.mpr hreal)

/-- Sufficient domain-separation condition guaranteeing nonempty and uniformly bounded
subdifferentials of `erealSum f` over `convexHull ℝ (⋃ i, X i)`. -/
@[expose] def BoundedSubgradDomainAssump {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → EReal)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ i x, f i x ≠ ⊥) ∧
    (∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f i p.1 ≤ p.2}) ∧
    (∃ δ > 0, ∀ x ∈ ⋃ i, X i, ∀ y ∈ (interior {z | erealSum f z ≠ ⊤})ᶜ, δ ≤ dist x y ^ 2) ∧
    (∀ i, X i ⊆ ⋂ j, interior {z | f j z ≠ ⊤})

/-- Definitional unfolding of `BoundedSubgradDomainAssump`. -/
theorem boundedSubgradDomainAssump_def {m n : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EReal)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    BoundedSubgradDomainAssump f X ↔
      (∀ i x, f i x ≠ ⊥) ∧
        (∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f i p.1 ≤ p.2}) ∧
        (∃ δ > 0, ∀ x ∈ ⋃ i, X i, ∀ y ∈ (interior {z | erealSum f z ≠ ⊤})ᶜ, δ ≤ dist x y ^ 2) ∧
        (∀ i, X i ⊆ ⋂ j, interior {z | f j z ≠ ⊤}) :=
  Iff.rfl

/-- Characterization of `BoundedSubgradDomainAssump`. -/
theorem boundedSubgradDomainAssump_iff {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EReal}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} :
    BoundedSubgradDomainAssump f X ↔
      (∀ i x, f i x ≠ ⊥) ∧
        (∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f i p.1 ≤ p.2}) ∧
        (∃ δ > 0, ∀ x ∈ ⋃ i, X i, ∀ y ∈ (interior {z | erealSum f z ≠ ⊤})ᶜ, δ ≤ dist x y ^ 2) ∧
        (∀ i, X i ⊆ ⋂ j, interior {z | f j z ≠ ⊤}) :=
  Iff.rfl

theorem BoundedSubgradDomainAssump.ne_bot {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EReal}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (h : BoundedSubgradDomainAssump f X) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    f i x ≠ ⊥ :=
  h.1 i x

theorem BoundedSubgradDomainAssump.convex_epigraph {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EReal}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (h : BoundedSubgradDomainAssump f X) (i : Fin m) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f i p.1 ≤ p.2} :=
  h.2.1 i

theorem BoundedSubgradDomainAssump.subset_interior_dom {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EReal}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (h : BoundedSubgradDomainAssump f X) (i : Fin m) :
    X i ⊆ ⋂ j, interior {z | f j z ≠ ⊤} :=
  h.2.2.2 i

/-- Under compact convex constraint sets and `BoundedSubgradDomainAssump`, the subdifferential of
`erealSum f` is nonempty at every point of `convexHull ℝ (⋃ i, X i)` and the subgradient image of
`convexHull ℝ (⋃ i, X i)` is norm-bounded. -/
theorem bounded_subdifferential_of_domain_dist {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EReal}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hX : ∀ i, IsCompact (X i) ∧ Convex ℝ (X i))
    (hf : BoundedSubgradDomainAssump f X) :
    (∀ x ∈ convexHull ℝ (⋃ i, X i),
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (erealSum f) x).Nonempty) ∧
    ∃ L ≥ 0, ∀ y ∈ TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin n))) (erealSum f)
      (convexHull ℝ (⋃ i, X i)), ‖y‖ ≤ L := by
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | erealSum f p.1 ≤ p.2} :=
    convex_epigraph_erealSum hf.1 hf.2.1
  have hbot : ∀ x, erealSum f x ≠ ⊥ := erealSum_ne_bot hf.1
  have hint_eq : ⋂ j, interior {z | f j z ≠ ⊤} = interior {z | erealSum f z ≠ ⊤} := by
    rw [setOf_erealSum_ne_top hf.1, interior_iInter_of_finite]
  have hunion_sub : (⋃ i, X i) ⊆ interior {z | erealSum f z ≠ ⊤} := by
    refine Set.iUnion_subset fun i ↦ ?_
    rw [← hint_eq]
    exact hf.subset_interior_dom i
  have hconv_int : Convex ℝ (interior {z | erealSum f z ≠ ⊤}) :=
    (TauCeti.convex_setOf_ne_top hepi).interior
  have hK_sub : convexHull ℝ (⋃ i, X i) ⊆ interior {z | erealSum f z ≠ ⊤} :=
    convexHull_min hunion_sub hconv_int
  have hK_comp : IsCompact (convexHull ℝ (⋃ i, X i)) := isCompact_convexHull_union hX
  refine ⟨fun x hx ↦ TauCeti.nonempty_subdifferential_of_mem_interior hepi hbot (hK_sub hx), ?_⟩
  obtain ⟨R, hR⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hepi hbot hK_comp hK_sub
  refine ⟨max R 0, le_max_right R 0, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ :=
    (TauCeti.mem_subgradientImage_iff (innerₗ (EuclideanSpace ℝ (Fin n)))).mp hy
  exact (hR x hx y hxy).trans (le_max_left R 0)

/-- When `m ≥ 1`, the local constraint sets are compact and convex with nonempty common feasible
interior, and `BoundedSubgradDomainAssump f X` holds, the subgradient image of `erealSum f` over
`convexHull ℝ (⋃ i, X i)` is both nonempty and bounded in norm. -/
theorem subgradientImage_nonempty_and_bounded_of_domain_dist {m n : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EReal}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hX : ∀ i, IsCompact (X i) ∧ Convex ℝ (X i))
    (hint : (interior (feasibleSet X)).Nonempty)
    (hf : BoundedSubgradDomainAssump f X) :
    (TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin n))) (erealSum f)
      (convexHull ℝ (⋃ i, X i))).Nonempty ∧
    Bornology.IsBounded (TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin n))) (erealSum f)
      (convexHull ℝ (⋃ i, X i))) := by
  obtain ⟨hnonempty, L, _, hL⟩ := bounded_subdifferential_of_domain_dist hX hf
  obtain ⟨x₀, hx₀⟩ := hint.mono interior_subset
  have hx₀_ch : x₀ ∈ convexHull ℝ (⋃ i, X i) :=
    subset_convexHull ℝ (⋃ i, X i) (Set.mem_iUnion.mpr ⟨0, feasibleSet_subset X 0 hx₀⟩)
  obtain ⟨ξ₀, hξ₀⟩ := hnonempty x₀ hx₀_ch
  refine ⟨⟨ξ₀, (TauCeti.mem_subgradientImage_iff (innerₗ (EuclideanSpace ℝ (Fin n)))).mpr
    ⟨x₀, hx₀_ch, hξ₀⟩⟩, isBounded_iff_forall_norm_le.mpr ⟨L, hL⟩⟩

/-- Concrete two-agent witness on `ℝ²` with distinct compact convex constraint balls, nonempty
common feasible interior, and proper bounded effective domain (`(interior {z | erealSum f z ≠ ⊤})ᶜ`
nonempty) satisfying `BoundedSubgradDomainAssump`. -/
theorem boundedSubgradDomainAssump_witness :
    ∃ (X : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EReal),
      X 0 ≠ X 1 ∧
        (∀ i, IsCompact (X i) ∧ Convex ℝ (X i)) ∧
        (interior (feasibleSet X)).Nonempty ∧
        (interior {z | erealSum f z ≠ ⊤})ᶜ.Nonempty ∧
        BoundedSubgradDomainAssump f X := by
  classical
  let c₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, 0]
  let c₁ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  let X : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ if i = 0 then Metric.closedBall c₀ 1 else Metric.closedBall c₁ 1
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EReal :=
    fun _ x ↦ if x ∈ Metric.ball 0 3 then ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : EReal) else ⊤
  refine ⟨X, f, ?_⟩
  have hc₀_norm : ‖c₀‖ = 1 / 2 := by
    have hsq : ‖c₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [c₀]
    nlinarith [norm_nonneg c₀]
  have hc₁_norm : ‖c₁‖ = 1 / 2 := by
    have hsq : ‖c₁‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [c₁]
    nlinarith [norm_nonneg c₁]
  have hX_ne : X 0 ≠ X 1 := by
    intro heq
    let p : EuclideanSpace ℝ (Fin 2) := !₂[-3 / 2, 0]
    have hp0 : p ∈ X 0 := by
      simp only [X, ↓reduceIte, Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖p - c₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [p, c₀]; norm_num
      nlinarith [norm_nonneg (p - c₀)]
    have hp1 : p ∈ X 1 := heq ▸ hp0
    simp only [X, one_ne_zero, ↓reduceIte, Metric.mem_closedBall, dist_eq_norm] at hp1
    have hsq : ‖p - c₁‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [p, c₁]; norm_num
    nlinarith [norm_nonneg (p - c₁)]
  have hX_comp : ∀ i, IsCompact (X i) ∧ Convex ℝ (X i) := fun i ↦ by
    by_cases hi : i = 0 <;>
      simp [X, hi, isCompact_closedBall, convex_closedBall]
  have hint_feas : (interior (feasibleSet X)).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 2), fun z hz ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [mem_feasibleSet_iff]
    intro i
    by_cases hi : i = 0
    · simp only [X, hi, ↓reduceIte, Metric.mem_closedBall, dist_eq_norm]
      calc ‖z - c₀‖ ≤ ‖z‖ + ‖c₀‖ := norm_sub_le z c₀
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hz.le hc₀_norm.le
        _ = 1 := by norm_num
    · simp only [X, hi, ↓reduceIte, Metric.mem_closedBall, dist_eq_norm]
      calc ‖z - c₁‖ ≤ ‖z‖ + ‖c₁‖ := norm_sub_le z c₁
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hz.le hc₁_norm.le
        _ = 1 := by norm_num
  have hbot : ∀ i x, f i x ≠ ⊥ := fun i x ↦ by
    dsimp only [f]
    split_ifs
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  have hdom_i : ∀ j, {z | f j z ≠ ⊤} = Metric.ball 0 3 := fun j ↦ by
    ext z
    simp only [Set.mem_ofPred_eq, f]
    split_ifs with hz
    · exact ⟨fun _ ↦ hz, fun _ ↦ EReal.coe_ne_top _⟩
    · exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (hz h)⟩
  have hint_i : ∀ j, interior {z | f j z ≠ ⊤} = Metric.ball 0 3 := fun j ↦ by
    rw [hdom_i j, Metric.isOpen_ball.interior_eq]
  have hint_sum : interior {z | erealSum f z ≠ ⊤} = Metric.ball 0 3 := by
    rw [setOf_erealSum_ne_top hbot, interior_iInter_of_finite]
    ext z
    simp [hint_i]
  have hcompl_ne : (interior {z | erealSum f z ≠ ⊤})ᶜ.Nonempty := by
    refine ⟨!₂[3, 0], ?_⟩
    rw [hint_sum, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right]
    have hsq : ‖(!₂[3, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 9 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
    intro hlt
    nlinarith [norm_nonneg (!₂[3, 0] : EuclideanSpace ℝ (Fin 2))]
  have hX_norm : ∀ i, ∀ x ∈ X i, ‖x‖ ≤ 3 / 2 := fun i x hx ↦ by
    by_cases hi : i = 0
    · simp only [X, hi, ↓reduceIte, Metric.mem_closedBall, dist_eq_norm] at hx
      calc ‖x‖ = ‖(x - c₀) + c₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - c₀‖ + ‖c₀‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 2 := add_le_add hx hc₀_norm.le
        _ = 3 / 2 := by norm_num
    · simp only [X, hi, ↓reduceIte, Metric.mem_closedBall, dist_eq_norm] at hx
      calc ‖x‖ = ‖(x - c₁) + c₁‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - c₁‖ + ‖c₁‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 2 := add_le_add hx hc₁_norm.le
        _ = 3 / 2 := by norm_num
  have hconv_epi : ∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f i p.1 ≤ p.2} := fun i ↦ by
    have hcu : ConvexOn ℝ (Metric.ball 0 3)
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2) := by
      refine ⟨convex_ball 0 3, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hb_eq : b = 1 - a := by linarith
      have hdiff :
          a * (u 0 ^ 2 + u 1 ^ 2) + b * (v 0 ^ 2 + v 1 ^ 2) -
              ((a * u 0 + b * v 0) ^ 2 + (a * u 1 + b * v 1) ^ 2) =
            a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
        rw [hb_eq]; ring
      have hnn : 0 ≤ a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by positivity
      linarith
    exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hcu
  refine ⟨hX_ne, hX_comp, hint_feas, hcompl_ne, hbot, hconv_epi, ⟨9 / 4, by norm_num, ?_⟩, ?_⟩
  · intro x hx y hy
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    have hx_le : ‖x‖ ≤ 3 / 2 := hX_norm i x hxi
    rw [hint_sum, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
    have hdiff_ge : 3 / 2 ≤ dist x y := by
      rw [dist_comm, dist_eq_norm]
      have htri := norm_sub_norm_le y x
      linarith
    nlinarith
  · intro i x hxi
    rw [Set.mem_iInter]
    intro j
    rw [hint_i j, Metric.mem_ball, dist_zero_right]
    linarith [hX_norm i x hxi]

end ExtendedRealDomain

end Papers.arxiv_1909_04351
