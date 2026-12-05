module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poonam Kesarwani, Pradyuman K. Shukla,
   Joydeep Dutta, and Kalyanmoy Deb, "Approximations for Pareto and Proper Pareto solutions and
   their KKT conditions", arXiv:1909.00714 (v1), https://arxiv.org/abs/1909.00714. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_1909_00714.Foundations

/-!
# Preset-Bound Approximate Geoffrion Proper Efficiency, Saddle Points, and Approximate KKT Rules

This module formalizes Section 4 ("Approximate $\hat{M}$-Geoffrion solutions, Saddle points, and
KKT conditions") of Kesarwani, Shukla, Dutta, and Deb, `arXiv:1909.00714v1`:

- **Inconsistency characterization and weighted-sum scalarization**:
  `geoffrionSystemSol` ($\mathcal{Q}_i(x_0)$),
  `mem_presetEpsGeoffrionSet_iff_forall_not_exists_geoffrionSystemSol`, `IsWeightedEpsMin`,
  `weightedEpsSolSet` ($\mathrm{Sol}_\epsilon(P(s^*))$), and
  `mem_presetEpsGeoffrionSet_of_isWeightedEpsMin`.
- **Discrete four-point three-objective benchmark**: `discreteThreeObjSet` on
  `EuclideanSpace ℝ (Fin 3)` and exact evaluations of `presetGeoffrionSet` at $M = 2$, $M = 1$, and
  all $M < 1$.
- **Convex weighted-sum necessity and solution-set sandwich**:
  `exists_pos_weights_isWeightedEpsMin_of_mem_presetEpsGeoffrionSet`,
  `exists_pos_weights_isWeightedEpsMin_ineqFeasibleSet`,
  `exists_pos_weights_isWeightedEpsMin_of_isEpsGeoffrionProper`,
  `exists_pos_weights_weightedEpsSolSet_subset_and_subset_biUnion`, and
  `not_exists_weightedEpsSolSet_subset_presetEpsGeoffrionSet_of_lt_card_sub_one`.
- **Individual-objective Lagrangian, saddle points, and approximate subdifferential conditions**:
  `unitSimplex`, `geoffrionLagrangian`, `geoffrionModEps`,
  `geoffrion_saddle_of_mem_presetEpsGeoffrionSet`,
  `mem_presetEpsGeoffrionSet_of_geoffrion_saddle`, `mem_presetEpsGeoffrionSet_of_simple_saddle`,
  `exists_epsGradSubdiff_sum_of_mem_presetEpsGeoffrionSet`,
  `mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum`,
  `mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum_card_two`,
  `not_theorem_4_8_necessity_without_slater`, and
  `not_theorem_4_8_converse_printed_bound_fin3`.

## Main declarations

- `geoffrionSystemSol`, `mem_presetEpsGeoffrionSet_iff_forall_not_exists_geoffrionSystemSol`.
- `IsWeightedEpsMin`, `weightedEpsSolSet`, `mem_presetEpsGeoffrionSet_of_isWeightedEpsMin`,
  `exists_pos_weights_isWeightedEpsMin_of_mem_presetEpsGeoffrionSet`,
  `exists_pos_weights_isWeightedEpsMin_ineqFeasibleSet`.
- `discreteThreeObjSet`, `presetGeoffrionSet_discreteThreeObjSet_two`,
  `presetGeoffrionSet_discreteThreeObjSet_one`,
  `presetGeoffrionSet_discreteThreeObjSet_eq_empty_of_lt_one`.
- `exists_pos_weights_weightedEpsSolSet_subset_and_subset_biUnion`,
  `not_exists_weightedEpsSolSet_subset_presetEpsGeoffrionSet_of_lt_card_sub_one`.
- `unitSimplex`, `geoffrionLagrangian`, `geoffrionModEps`,
  `geoffrion_saddle_of_mem_presetEpsGeoffrionSet`,
  `mem_presetEpsGeoffrionSet_self_of_geoffrion_saddle`,
  `mem_presetEpsGeoffrionSet_of_geoffrion_saddle`, `mem_presetEpsGeoffrionSet_of_simple_saddle`.
- `exists_epsGradSubdiff_sum_of_mem_presetEpsGeoffrionSet`,
  `not_theorem_4_8_necessity_without_slater`, `mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum`,
  `mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum_card_two`,
  `not_theorem_4_8_converse_printed_bound_fin3`.

## Source correspondence

Anchored to Section 4 of `main.tex` (`arXiv:1909.00714v1`, lines 328–614):

- Proposition 4.1 (lines 330–341): `geoffrionSystemSol`,
  `isPresetEpsGeoffrionProper_iff_geoffrionSystemSol`,
  `mem_presetEpsGeoffrionSet_iff_forall_not_exists_geoffrionSystemSol`.
- Theorem 4.2 (lines 342–367): `IsWeightedEpsMin`, `weightedEpsSolSet`,
  `mem_presetEpsGeoffrionSet_of_isWeightedEpsMin_forall`,
  `mem_presetEpsGeoffrionSet_of_isWeightedEpsMin`.
- Example 4.3 (lines 370–377): `discreteThreeObjPt1`..`discreteThreeObjPt4`, `discreteThreeObjSet`,
  `presetGeoffrionSet_discreteThreeObjSet_two`, `presetGeoffrionSet_discreteThreeObjSet_one`,
  `discreteThreeObjPt4_notMem_presetGeoffrionSet_one`,
  `presetGeoffrionSet_discreteThreeObjSet_eq_empty_of_lt_one`.
- Theorem 4.4 (lines 380–382) & Remark 4.5 (lines 399–402):
  `exists_pos_weights_isWeightedEpsMin_of_mem_presetEpsGeoffrionSet`,
  `exists_pos_weights_isWeightedEpsMin_ineqFeasibleSet`,
  `exists_pos_weights_isWeightedEpsMin_of_isEpsGeoffrionProper`,
  `exists_pos_weights_weightedEpsSolSet_subset_and_subset_biUnion`,
  `not_exists_weightedEpsSolSet_subset_presetEpsGeoffrionSet_of_lt_card_sub_one`.
- Eq. (4.2) & Theorem 4.6 (lines 404–543): `unitSimplex`, `geoffrionLagrangian`,
  `convexOn_geoffrionLagrangian`, `geoffrionModEps`, `le_geoffrionModEps`, `geoffrionModEps_nonneg`,
  `geoffrion_saddle_of_mem_presetEpsGeoffrionSet`,
  `mem_presetEpsGeoffrionSet_self_of_geoffrion_saddle`,
  `mem_presetEpsGeoffrionSet_of_geoffrion_saddle`.
- Remark 4.7, Eq. (4.11), & Theorem 4.8 (lines 544–613):
  `mem_presetEpsGeoffrionSet_of_simple_saddle`,
  `zero_mem_epsGradSubdiff_geoffrionLagrangian_of_saddle`,
  `exists_epsGradSubdiff_sum_of_mem_presetEpsGeoffrionSet`,
  `not_theorem_4_8_necessity_without_slater`, `mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum`,
  `mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum_card_two`,
  `not_theorem_4_8_converse_printed_bound_fin3`.

## Formalization notes

- **Lower bound $m - 1 \le \hat{M}$ in Remark 4.5 (`arXiv:1909.00714v1`, lines 399–402)**:
  Line 401 asserts $\mathrm{Sol}_\epsilon(P(s^*)) \subseteq \mathcal{G}_{\hat{M}, \epsilon}(f, X)$
  for a given $\hat{M} > 0$; as noted on line 369, Theorem 4.2 requires $m - 1 \le \hat{M}$. We
  prove the sandwich under $m - 1 \le \hat{M}$ in
  `exists_pos_weights_weightedEpsSolSet_subset_and_subset_biUnion` and refute it for
  $0 < \hat{M} < m - 1$ at $m = 2$, $\hat{M} = 1 / 2$ under Slater's condition in
  `not_exists_weightedEpsSolSet_subset_presetEpsGeoffrionSet_of_lt_card_sub_one`.
- **Slater constraint qualification and trade-off constant in Theorem 4.8 (`arXiv:1909.00714v1`,
  lines 568–613)**:
  (1) Theorem 4.8 omits Slater's constraint qualification in its statement while delegating
  necessity on line 579 to Theorem 4.6; `not_theorem_4_8_necessity_without_slater` exhibits a
  convex counterexample on $\mathbb{R}^1$ ($m = 2$, $g_0(x) = x^2$), and
  `exists_epsGradSubdiff_sum_of_mem_presetEpsGeoffrionSet` proves necessity under Slater's
  condition. (2) In lines 605–612, exchanging $\sum_i \sum_{j \ne i} \bar{\tau}^i_j \hat{M} f_j$
  gives weights $s_j = 1 + \hat{M} \sum_{i \ne j} \bar{\tau}^i_j$, yielding the printed bound
  $(1 + \hat{M})(m - 1)$ at $m = 2$ (`mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum_card_two`)
  and the sharp bound $(m - 1) + m \hat{M}$ for general $m \ge 1$
  (`mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum`), with sharpness at $m = 3$, $\hat{M} = 2$
  established under Slater's condition in `not_theorem_4_8_converse_printed_bound_fin3`. (3) Minor
  typos appear on lines 412 ($\mathbb{R}^m_+$ for $\mathbb{R}^l_+$), 417 ($\tau^i_j$ for
  $\bar{\tau}^i_j$), 555 ($2\bar{\epsilon}$ for $2\epsilon$), and 584 ($x$ for $x_0$).
-/

@[expose] public section

namespace Papers.arxiv_1909_00714

open Multiobjective
open Set
open scoped InnerProductSpace Pointwise

/-! ### Shared finite-sum helpers -/

section Helpers

private lemma sum_erase_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ι → ℝ) :
    (∑ i : ι, ∑ j ∈ Finset.univ.erase i, a i j) =
      ∑ j : ι, ∑ i ∈ Finset.univ.erase j, a i j := by
  have hexp : ∀ (k : ι) (φ : ι → ℝ),
      ∑ l ∈ Finset.univ.erase k, φ l = ∑ l : ι, if l = k then 0 else φ l := fun k φ ↦ by
    rw [← Finset.sum_erase_add Finset.univ (fun l ↦ if l = k then 0 else φ l) (Finset.mem_univ k)]
    simp only [↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.mem_erase.mp hl).1]
  calc (∑ i : ι, ∑ j ∈ Finset.univ.erase i, a i j)
      = ∑ i : ι, ∑ j : ι, if j = i then 0 else a i j :=
        Finset.sum_congr rfl fun i _ ↦ hexp i (a i)
    _ = ∑ j : ι, ∑ i : ι, if i = j then 0 else a i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
    _ = ∑ j : ι, ∑ i ∈ Finset.univ.erase j, a i j :=
        Finset.sum_congr rfl fun j _ ↦ (hexp j (fun i ↦ a i j)).symm

private lemma sum_ite_geoffrion_terms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (M : ℝ) (i : ι) (d : ι → ℝ) :
    (∑ j : ι, w j * (if j = i then d i else d i + M * d j)) =
      (∑ j : ι, w j) * d i + ∑ j ∈ Finset.univ.erase i, w j * M * d j := by
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ w j * (if j = i then d i else d i + M * d j)) (Finset.mem_univ i)]
  have hher : ∑ j ∈ Finset.univ.erase i, w j * (if j = i then d i else d i + M * d j) =
      (∑ j ∈ Finset.univ.erase i, w j) * d i + ∑ j ∈ Finset.univ.erase i, w j * M * d j := by
    calc ∑ j ∈ Finset.univ.erase i, w j * (if j = i then d i else d i + M * d j)
        = ∑ j ∈ Finset.univ.erase i, (w j * d i + w j * M * d j) :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]; ring
      _ = (∑ j ∈ Finset.univ.erase i, w j) * d i + ∑ j ∈ Finset.univ.erase i, w j * M * d j := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [↓reduceIte, hher]
  have htot := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
  calc w i * d i + ((∑ j ∈ Finset.univ.erase i, w j) * d i +
        ∑ j ∈ Finset.univ.erase i, w j * M * d j)
      = (w i + ∑ j ∈ Finset.univ.erase i, w j) * d i +
          ∑ j ∈ Finset.univ.erase i, w j * M * d j := by ring
    _ = (∑ j : ι, w j) * d i + ∑ j ∈ Finset.univ.erase i, w j * M * d j := by rw [htot]

private lemma one_le_one_add_mul_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ} (hM : 0 ≤ M) {lam : ι → ι → ℝ} (hlam : ∀ i j, 0 ≤ lam i j) (j : ι) :
    1 ≤ 1 + M * ∑ i ∈ Finset.univ.erase j, lam i j := by
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j, lam i j := Finset.sum_nonneg fun i _ ↦ hlam i j
  linarith [mul_nonneg hM hnn]

end Helpers

/-! ### Trade-off inequality system and weighted-sum scalarization -/

section InequalitySystemAndWeightedSum

/-- Feasibility of `x` for the $i$-th trade-off inequality system $\mathcal{Q}_i(x_0)$ on `S`:
`x ∈ S`, `-f x₀ i + f x i + ε i < 0`, and
`-f x₀ i + f x i + ε i < M * (f x₀ j - f x j - ε j)` for every `j ≠ i`. -/
def geoffrionSystemSol {U ι : Type*} (S : Set U) (f : U → ι → ℝ) (M : ℝ) (ε : ι → ℝ)
    (x₀ : U) (i : ι) (x : U) : Prop :=
  x ∈ S ∧ -f x₀ i + f x i + ε i < 0 ∧
    ∀ j, j ≠ i → -f x₀ i + f x i + ε i < M * (f x₀ j - f x j - ε j)

theorem geoffrionSystemSol_def {U ι : Type*} (S : Set U) (f : U → ι → ℝ) (M : ℝ) (ε : ι → ℝ)
    (x₀ : U) (i : ι) (x : U) :
    geoffrionSystemSol S f M ε x₀ i x =
      (x ∈ S ∧ -f x₀ i + f x i + ε i < 0 ∧
        ∀ j, j ≠ i → -f x₀ i + f x i + ε i < M * (f x₀ j - f x j - ε j)) := rfl

@[simp, grind =]
theorem geoffrionSystemSol_iff {U ι : Type*} {S : Set U} {f : U → ι → ℝ} {M : ℝ} {ε : ι → ℝ}
    {x₀ : U} {i : ι} {x : U} :
    geoffrionSystemSol S f M ε x₀ i x ↔
      x ∈ S ∧ -f x₀ i + f x i + ε i < 0 ∧
        ∀ j, j ≠ i → -f x₀ i + f x i + ε i < M * (f x₀ j - f x j - ε j) := Iff.rfl

/-- Full characterization of `presetEpsGeoffrionSet S f M ε` via positivity of `M`, feasibility of
`x₀`, and inconsistency of `geoffrionSystemSol S f M ε x₀ i` for every criterion `i`. -/
theorem isPresetEpsGeoffrionProper_iff_geoffrionSystemSol {U ι : Type*} {S : Set U}
    {f : U → ι → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : U} :
    x₀ ∈ presetEpsGeoffrionSet S f M ε ↔
      0 < M ∧ x₀ ∈ S ∧ ∀ i, ¬ ∃ x, geoffrionSystemSol S f M ε x₀ i x := by
  rw [mem_presetEpsGeoffrionSet_iff, isPresetEpsGeoffrionProper_iff_mem_and_mul]
  refine and_congr_right fun hM ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro hbound i ⟨x, hx, hi, hall⟩
    obtain ⟨j, hj, hle⟩ := hbound x hx i (by linarith)
    linarith [hall j fun h ↦ by subst h; linarith]
  · intro hincons x hx i hi
    by_contra hno; push Not at hno
    refine hincons i ⟨x, hx, by linarith, fun j _ ↦ ?_⟩
    by_cases hlt : f x₀ j - ε j < f x j
    · linarith [hno j hlt]
    · linarith [mul_nonneg hM.le (by linarith : 0 ≤ f x₀ j - f x j - ε j)]

/-- For `0 < M` and a feasible point `x₀ ∈ S`, `x₀` belongs to `presetEpsGeoffrionSet S f M ε`
if and only if the inequality system `geoffrionSystemSol S f M ε x₀ i` has no solution for every
`i : ι`. -/
theorem mem_presetEpsGeoffrionSet_iff_forall_not_exists_geoffrionSystemSol {U ι : Type*}
    {S : Set U} {f : U → ι → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : U} (hM : 0 < M) (hx₀ : x₀ ∈ S) :
    x₀ ∈ presetEpsGeoffrionSet S f M ε ↔ ∀ i, ¬ ∃ x, geoffrionSystemSol S f M ε x₀ i x := by
  rw [isPresetEpsGeoffrionProper_iff_geoffrionSystemSol]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hM, hx₀, h⟩⟩

private lemma mem_presetEpsGeoffrionSet_of_subsingleton {U ι : Type*} [Subsingleton ι]
    {S : Set U} {f : U → ι → ℝ} {M₁ M₂ : ℝ} {ε : ι → ℝ} {x₀ : U}
    (hx₀ : x₀ ∈ presetEpsGeoffrionSet S f M₁ ε) (hM₂ : 0 < M₂) :
    x₀ ∈ presetEpsGeoffrionSet S f M₂ ε := by
  rw [isPresetEpsGeoffrionProper_iff_geoffrionSystemSol] at hx₀ ⊢
  exact ⟨hM₂, hx₀.2.1, fun i ⟨x, hx, hi, _⟩ ↦
    hx₀.2.2 i ⟨x, hx, hi, fun j hji ↦ absurd (Subsingleton.elim j i) hji⟩⟩

/-- Approximate weighted-sum optimality ($\langle s, \epsilon \rangle$-minimality for the scalar
problem $P(s) : \min_{x \in S} \langle s, f(x) \rangle$): `x₀ ∈ S` and
`weightedObj s f x₀ - ∑ i, s i * ε i ≤ weightedObj s f x` for every `x ∈ S`. -/
def IsWeightedEpsMin {U ι : Type*} [Fintype ι] (S : Set U) (f : U → ι → ℝ)
    (s ε : ι → ℝ) (x₀ : U) : Prop :=
  x₀ ∈ S ∧ ∀ x ∈ S, weightedObj s f x₀ - ∑ i, s i * ε i ≤ weightedObj s f x

theorem isWeightedEpsMin_def {U ι : Type*} [Fintype ι] (S : Set U) (f : U → ι → ℝ)
    (s ε : ι → ℝ) (x₀ : U) :
    IsWeightedEpsMin S f s ε x₀ =
      (x₀ ∈ S ∧ ∀ x ∈ S, weightedObj s f x₀ - ∑ i, s i * ε i ≤ weightedObj s f x) := rfl

@[simp, grind =]
theorem isWeightedEpsMin_iff {U ι : Type*} [Fintype ι] {S : Set U} {f : U → ι → ℝ}
    {s ε : ι → ℝ} {x₀ : U} :
    IsWeightedEpsMin S f s ε x₀ ↔
      x₀ ∈ S ∧ ∀ x ∈ S, weightedObj s f x₀ - ∑ i, s i * ε i ≤ weightedObj s f x := Iff.rfl

/-- Feasibility projection for `IsWeightedEpsMin`. -/
theorem IsWeightedEpsMin.mem {U ι : Type*} [Fintype ι] {S : Set U} {f : U → ι → ℝ}
    {s ε : ι → ℝ} {x₀ : U} (h : IsWeightedEpsMin S f s ε x₀) : x₀ ∈ S := h.1

/-- At `ε = 0`, `IsWeightedEpsMin S f s 0 x₀` reduces to `x₀ ∈ S ∧ IsMinOn (weightedObj s f) S x₀`.
-/
theorem isWeightedEpsMin_zero_iff {U ι : Type*} [Fintype ι] {S : Set U} {f : U → ι → ℝ}
    {s : ι → ℝ} {x₀ : U} :
    IsWeightedEpsMin S f s 0 x₀ ↔ x₀ ∈ S ∧ IsMinOn (weightedObj s f) S x₀ := by
  simp only [isWeightedEpsMin_iff, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
    isMinOn_iff]

/-- Every positive-weight approximate weighted-sum minimizer is $\epsilon$-Pareto optimal. -/
theorem IsWeightedEpsMin.isEpsEfficient {U ι : Type*} [Fintype ι] {S : Set U} {f : U → ι → ℝ}
    {s ε : ι → ℝ} {x₀ : U} (h : IsWeightedEpsMin S f s ε x₀) (hs : ∀ i, 0 < s i) :
    IsEpsEfficient S f ε x₀ := isEpsEfficient_of_weightedObj_le h.1 hs h.2

/-- The solution set $\mathrm{Sol}_\epsilon(P(s))$ of all $\langle s, \epsilon \rangle$-minimizers
of `weightedObj s f` on `S`. -/
def weightedEpsSolSet {U ι : Type*} [Fintype ι] (S : Set U) (f : U → ι → ℝ) (s ε : ι → ℝ) : Set U :=
  {x₀ | IsWeightedEpsMin S f s ε x₀}

theorem weightedEpsSolSet_def {U ι : Type*} [Fintype ι] (S : Set U) (f : U → ι → ℝ) (s ε : ι → ℝ) :
    weightedEpsSolSet S f s ε = {x₀ | IsWeightedEpsMin S f s ε x₀} := rfl

@[simp, grind =]
theorem mem_weightedEpsSolSet_iff {U ι : Type*} [Fintype ι] {S : Set U} {f : U → ι → ℝ}
    {s ε : ι → ℝ} {x₀ : U} :
    x₀ ∈ weightedEpsSolSet S f s ε ↔ IsWeightedEpsMin S f s ε x₀ := Iff.rfl

/-- Every point of `weightedEpsSolSet S f s ε` belongs to `S`. -/
theorem weightedEpsSolSet_subset {U ι : Type*} [Fintype ι] (S : Set U) (f : U → ι → ℝ)
    (s ε : ι → ℝ) : weightedEpsSolSet S f s ε ⊆ S := fun _ hx ↦ hx.mem

/-- **Master weighted-sum trade-off lemma**: if `x₀` is an $\langle s, \epsilon \rangle$-minimizer
of `weightedObj s f` on `S` with `∀ i, 0 < s i`, `0 < M`, and `(∑ k, s k - s i) ≤ M * s i` for
every `i`, then `x₀ ∈ presetEpsGeoffrionSet S f M ε`. -/
theorem mem_presetEpsGeoffrionSet_of_isWeightedEpsMin_sum_erase {U ι : Type*} [Fintype ι]
    {S : Set U} {f : U → ι → ℝ} {s ε : ι → ℝ} {M : ℝ} {x₀ : U}
    (hs : ∀ i, 0 < s i) (hM : 0 < M) (hmin : IsWeightedEpsMin S f s ε x₀)
    (hbound : ∀ i, ∑ k, s k - s i ≤ M * s i) :
    x₀ ∈ presetEpsGeoffrionSet S f M ε := by
  classical
  rw [mem_presetEpsGeoffrionSet_iff_forall_not_exists_geoffrionSystemSol hM hmin.mem]
  rintro i ⟨x, hx, hi, hall⟩
  have hlow := hmin.2 x hx; simp only [weightedObj_apply] at hlow
  have hsum_nonneg : 0 ≤ ∑ j, s j * (f x j - f x₀ j + ε j) := by
    have heq : ∑ j, s j * (f x j - f x₀ j + ε j) =
        ∑ j, s j * f x j - (∑ j, s j * f x₀ j - ∑ j, s j * ε j) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    linarith
  have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ s j * (f x j - f x₀ j + ε j))
    (Finset.mem_univ i)).symm
  set A : ℝ := f x₀ i - f x i - ε i
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have herase_ge : s i * A ≤ ∑ j ∈ Finset.univ.erase i, s j * (f x j - f x₀ j + ε j) := by
    have : s i * (f x i - f x₀ i + ε i) = -(s i * A) := by dsimp [A]; ring
    linarith
  rcases (Finset.univ.erase i).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty] at herase_ge; linarith [mul_pos (hs i) hA_pos]
  · have hsum_lt : ∑ j ∈ Finset.univ.erase i, s j * (f x j - f x₀ j + ε j) <
        (∑ j ∈ Finset.univ.erase i, s j) * (A / M) := by
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ mul_lt_mul_of_pos_left ?_ (hs j)
      rw [lt_div_iff₀ hM]; dsimp [A]; linarith [hall j (Finset.mem_erase.mp hj).1]
    have herase_sum : ∑ j ∈ Finset.univ.erase i, s j = ∑ k, s k - s i := by
      linarith [Finset.add_sum_erase Finset.univ s (Finset.mem_univ i)]
    have hcap : (∑ j ∈ Finset.univ.erase i, s j) * (A / M) ≤ s i * A := by
      rw [herase_sum]
      calc (∑ k, s k - s i) * (A / M)
          ≤ (M * s i) * (A / M) := mul_le_mul_of_nonneg_right (hbound i) (div_pos hA_pos hM).le
        _ = s i * A := by field_simp [hM.ne']
    linarith

/-- Pairwise-ratio form of **weighted-sum sufficiency for $(M, \epsilon)$-Geoffrion proper
efficiency**: if `∀ i, 0 < s i`, `0 < M`, `IsWeightedEpsMin S f s ε x₀`, and
`((Fintype.card ι : ℝ) - 1) * (s i / s j) ≤ M` for all `i, j`, then
`x₀ ∈ presetEpsGeoffrionSet S f M ε`. -/
theorem mem_presetEpsGeoffrionSet_of_isWeightedEpsMin_forall {U ι : Type*} [Fintype ι]
    {S : Set U} {f : U → ι → ℝ} {s ε : ι → ℝ} {M : ℝ} {x₀ : U}
    (hs : ∀ i, 0 < s i) (hM : 0 < M) (hmin : IsWeightedEpsMin S f s ε x₀)
    (hM_ge : ∀ i j, ((Fintype.card ι : ℝ) - 1) * (s i / s j) ≤ M) :
    x₀ ∈ presetEpsGeoffrionSet S f M ε := by
  classical
  refine mem_presetEpsGeoffrionSet_of_isWeightedEpsMin_sum_erase hs hM hmin fun i ↦ ?_
  have herase_sum : ∑ k, s k - s i = ∑ j ∈ Finset.univ.erase i, s j := by
    linarith [Finset.add_sum_erase Finset.univ s (Finset.mem_univ i)]
  rw [herase_sum]
  by_cases hcard : 2 ≤ Fintype.card ι
  · have hm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard; linarith
    have hj_le : ∀ j ∈ Finset.univ.erase i, s j ≤ M * s i / ((Fintype.card ι : ℝ) - 1) :=
      fun j _ ↦ (le_div_iff₀ hm1_pos).mpr <|
        calc s j * ((Fintype.card ι : ℝ) - 1)
            = ((Fintype.card ι : ℝ) - 1) * (s j / s i) * s i := by field_simp [(hs i).ne']
          _ ≤ M * s i := mul_le_mul_of_nonneg_right (hM_ge j i) (hs i).le
    have hcard_erase : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
    calc ∑ j ∈ Finset.univ.erase i, s j
        ≤ ∑ _j ∈ Finset.univ.erase i, (M * s i / ((Fintype.card ι : ℝ) - 1)) :=
          Finset.sum_le_sum hj_le
      _ = ((Finset.univ.erase i).card : ℝ) * (M * s i / ((Fintype.card ι : ℝ) - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = M * s i := by rw [hcard_erase, mul_div_cancel₀ _ hm1_pos.ne']
  · have hemp : Finset.univ.erase i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
      hcard (Fintype.one_lt_card_iff.mpr ⟨j, i, (Finset.mem_erase.mp hj).1⟩)
    rw [hemp, Finset.sum_empty]; exact mul_nonneg hM.le (hs i).le

/-- **Weighted-sum sufficiency for $(M, \epsilon)$-Geoffrion proper efficiency**: on `[Nonempty ι]`,
if `x₀` is an $\langle s^*, \epsilon \rangle$-minimizer of `weightedObj sStar f` on `S` with
`∀ i, 0 < sStar i`, `0 < M`, and `(card ι - 1) * max_{i, j} (sStar i / sStar j) ≤ M`, then
`x₀ ∈ presetEpsGeoffrionSet S f M ε`. -/
theorem mem_presetEpsGeoffrionSet_of_isWeightedEpsMin {U ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set U} {f : U → ι → ℝ} {sStar ε : ι → ℝ} {M : ℝ} {x₀ : U}
    (hs : ∀ i, 0 < sStar i) (hM : 0 < M) (hmin : IsWeightedEpsMin S f sStar ε x₀)
    (hM_ge : ((Fintype.card ι : ℝ) - 1) *
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        (fun pq : ι × ι ↦ sStar pq.1 / sStar pq.2) ≤ M) :
    x₀ ∈ presetEpsGeoffrionSet S f M ε := by
  refine mem_presetEpsGeoffrionSet_of_isWeightedEpsMin_forall hs hM hmin fun i j ↦ ?_
  have hle_sup := Finset.le_sup' (s := Finset.univ ×ˢ Finset.univ)
    (f := fun pq : ι × ι ↦ sStar pq.1 / sStar pq.2) (b := (i, j))
    (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
  have hcard_nn : 0 ≤ (Fintype.card ι : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  exact (mul_le_mul_of_nonneg_left hle_sup hcard_nn).trans hM_ge

end InequalitySystemAndWeightedSum

/-! ### Discrete four-point three-objective example -/

section DiscreteThreeObjExample

/-- First standard basis point $(0, 0, 1)^\top$ in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def discreteThreeObjPt1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

/-- Second standard basis point $(0, 1, 0)^\top$ in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def discreteThreeObjPt2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]

/-- Third standard basis point $(1, 0, 0)^\top$ in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def discreteThreeObjPt3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]

/-- Equal-coordinate unit-sphere point $(1/\sqrt{3}, 1/\sqrt{3}, 1/\sqrt{3})^\top$ in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def discreteThreeObjPt4 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun _ ↦ 1 / Real.sqrt 3

/-- The discrete four-point set
$\{(0, 0, 1)^\top, (0, 1, 0)^\top, (1, 0, 0)^\top, (1/\sqrt{3}, 1/\sqrt{3}, 1/\sqrt{3})^\top\}$ in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def discreteThreeObjSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {discreteThreeObjPt1, discreteThreeObjPt2, discreteThreeObjPt3, discreteThreeObjPt4}

theorem discreteThreeObjSet_def :
    discreteThreeObjSet =
      {discreteThreeObjPt1, discreteThreeObjPt2, discreteThreeObjPt3, discreteThreeObjPt4} := rfl

@[simp, grind =]
theorem mem_discreteThreeObjSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ discreteThreeObjSet ↔
      x = discreteThreeObjPt1 ∨ x = discreteThreeObjPt2 ∨
      x = discreteThreeObjPt3 ∨ x = discreteThreeObjPt4 := by simp [discreteThreeObjSet]

private noncomputable def stdBasis3 (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Pi.single k (1 : ℝ))

private lemma stdBasis3_apply_eq (k : Fin 3) : (stdBasis3 k).ofLp k = 1 := by simp [stdBasis3]

private lemma stdBasis3_apply_ne {k i : Fin 3} (h : i ≠ k) : (stdBasis3 k).ofLp i = 0 := by
  simp [stdBasis3, h]

private lemma stdBasis3_apply_nonneg (k i : Fin 3) : 0 ≤ (stdBasis3 k).ofLp i := by
  by_cases h : i = k
  · subst h; rw [stdBasis3_apply_eq]; exact zero_le_one
  · rw [stdBasis3_apply_ne h]

private lemma inv_sqrt_three_bounds :
    0 < (Real.sqrt 3)⁻¹ ∧ (Real.sqrt 3)⁻¹ < 1 ∧
      1 - (Real.sqrt 3)⁻¹ < (Real.sqrt 3)⁻¹ ∧
      (Real.sqrt 3)⁻¹ ≤ 2 * (1 - (Real.sqrt 3)⁻¹) := by
  have hsq3_gt_one : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq3_lt_two : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := by linarith
  have hsub_lt : 1 - (Real.sqrt 3)⁻¹ < (Real.sqrt 3)⁻¹ := by
    have hdiv := div_lt_div_of_pos_right (by linarith : Real.sqrt 3 - 1 < 1) hsq3_pos
    rwa [sub_div, div_self hsq3_pos.ne', one_div] at hdiv
  have htwo : (Real.sqrt 3)⁻¹ ≤ 2 * (1 - (Real.sqrt 3)⁻¹) := by
    have hsq3_ge : (3 : ℝ) / 2 ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hdiv : (3 : ℝ) / 2 / Real.sqrt 3 ≤ 1 := (div_le_one hsq3_pos).mpr hsq3_ge
    linarith [show (3 : ℝ) / 2 / Real.sqrt 3 = 3 * (Real.sqrt 3)⁻¹ / 2 by ring]
  exact ⟨inv_pos.mpr hsq3_pos, inv_lt_one_of_one_lt₀ hsq3_gt_one, hsub_lt, htwo⟩

private lemma basis_eq_stdBasis3 :
    discreteThreeObjPt1 = stdBasis3 2 ∧
    discreteThreeObjPt2 = stdBasis3 1 ∧
    discreteThreeObjPt3 = stdBasis3 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp [discreteThreeObjPt1, discreteThreeObjPt2, discreteThreeObjPt3, stdBasis3])

private lemma discreteThreeObj_basis_mem_of_one_le {M : ℝ} (hM : 1 ≤ M) :
    discreteThreeObjPt1 ∈ presetGeoffrionSet discreteThreeObjSet WithLp.ofLp M ∧
    discreteThreeObjPt2 ∈ presetGeoffrionSet discreteThreeObjSet WithLp.ofLp M ∧
    discreteThreeObjPt3 ∈ presetGeoffrionSet discreteThreeObjSet WithLp.ofLp M := by
  obtain ⟨hpos, -, hsub_lt, -⟩ := inv_sqrt_three_bounds
  obtain ⟨heq1, heq2, heq3⟩ := basis_eq_stdBasis3
  have hpt4 : ∀ j : Fin 3, discreteThreeObjPt4.ofLp j = (Real.sqrt 3)⁻¹ := fun _ ↦ one_div _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hgen : ∀ k : Fin 3, stdBasis3 k ∈ discreteThreeObjSet →
      stdBasis3 k ∈ presetGeoffrionSet discreteThreeObjSet WithLp.ofLp M := fun k hk_mem ↦ by
    rw [mem_presetGeoffrionSet_iff, isPresetEpsGeoffrionProper_iff_mem_and_mul]
    refine ⟨hM_pos, hk_mem, fun x hx i hi ↦ ?_⟩
    simp only [Pi.zero_apply, sub_zero, add_zero] at hi ⊢
    have hx_nn : 0 ≤ x.ofLp i := by
      rcases mem_discreteThreeObjSet_iff.mp hx with rfl | rfl | rfl | rfl
      · rw [heq1]; exact stdBasis3_apply_nonneg 2 i
      · rw [heq2]; exact stdBasis3_apply_nonneg 1 i
      · rw [heq3]; exact stdBasis3_apply_nonneg 0 i
      · rw [hpt4]; exact hpos.le
    have hik : i = k := by by_contra hne; linarith [stdBasis3_apply_ne hne]
    subst hik
    have hunit : ∀ m : Fin 3, x = stdBasis3 m →
        ∃ j, (stdBasis3 i).ofLp j < x.ofLp j ∧
          (stdBasis3 i).ofLp i - x.ofLp i ≤ M * (x.ofLp j - (stdBasis3 i).ofLp j) := fun m hm ↦ by
      subst hm
      have hmi : m ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hi
      refine ⟨m, by rw [stdBasis3_apply_ne hmi, stdBasis3_apply_eq]; exact zero_lt_one, ?_⟩
      rw [stdBasis3_apply_eq, stdBasis3_apply_ne hmi.symm, stdBasis3_apply_eq,
        stdBasis3_apply_ne hmi]
      linarith
    rcases mem_discreteThreeObjSet_iff.mp hx with rfl | rfl | rfl | rfl
    · exact hunit 2 heq1
    · exact hunit 1 heq2
    · exact hunit 0 heq3
    · have hne : i + 1 ≠ i := by fin_cases i <;> decide
      refine ⟨i + 1, by rw [stdBasis3_apply_ne hne, hpt4]; exact hpos, ?_⟩
      rw [stdBasis3_apply_eq, hpt4, hpt4, stdBasis3_apply_ne hne, sub_zero]; nlinarith
  exact ⟨heq1 ▸ hgen 2 (heq1 ▸ by simp),
    heq2 ▸ hgen 1 (heq2 ▸ by simp),
    heq3 ▸ hgen 0 (heq3 ▸ by simp)⟩

/-- On the discrete four-point three-objective set `discreteThreeObjSet` with coordinate identity
objective `WithLp.ofLp`, every feasible point is $2$-Geoffrion proper:
`presetGeoffrionSet discreteThreeObjSet WithLp.ofLp 2 = discreteThreeObjSet`. -/
theorem presetGeoffrionSet_discreteThreeObjSet_two :
    presetGeoffrionSet discreteThreeObjSet WithLp.ofLp 2 = discreteThreeObjSet := by
  refine Subset.antisymm (presetEpsGeoffrionSet_subset _ _ _ _) fun x hx ↦ ?_
  obtain ⟨h1, h2, h3⟩ := discreteThreeObj_basis_mem_of_one_le (by norm_num : (1 : ℝ) ≤ 2)
  rcases mem_discreteThreeObjSet_iff.mp hx with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · obtain ⟨-, hlt_one, -, htwo⟩ := inv_sqrt_three_bounds
    obtain ⟨heq1, heq2, heq3⟩ := basis_eq_stdBasis3
    have hpt4 : ∀ j : Fin 3, discreteThreeObjPt4.ofLp j = (Real.sqrt 3)⁻¹ := fun _ ↦ one_div _
    rw [mem_presetGeoffrionSet_iff, isPresetEpsGeoffrionProper_iff_mem_and_mul]
    refine ⟨by norm_num, by simp, fun y hy i hi ↦ ?_⟩
    simp only [Pi.zero_apply, sub_zero, add_zero] at hi ⊢
    have hunit : ∀ m : Fin 3, y = stdBasis3 m →
        ∃ j, discreteThreeObjPt4.ofLp j < y.ofLp j ∧
          discreteThreeObjPt4.ofLp i - y.ofLp i ≤ 2 * (y.ofLp j - discreteThreeObjPt4.ofLp j) :=
      fun m hm ↦ by
        subst hm
        have him : i ≠ m := fun h ↦ by subst h; rw [stdBasis3_apply_eq, hpt4] at hi; linarith
        refine ⟨m, by rw [hpt4, stdBasis3_apply_eq]; exact hlt_one, ?_⟩
        rw [hpt4, stdBasis3_apply_ne him, stdBasis3_apply_eq, hpt4]; linarith
    rcases mem_discreteThreeObjSet_iff.mp hy with rfl | rfl | rfl | rfl
    · exact hunit 2 heq1
    · exact hunit 1 heq2
    · exact hunit 0 heq3
    · exact absurd hi (lt_irrefl _)

/-- The equal-coordinate point $(1/\sqrt{3}, 1/\sqrt{3}, 1/\sqrt{3})^\top$ is not $1$-Geoffrion
proper on `discreteThreeObjSet` because $(0, 0, 1)^\top$ improves coordinate `0` with trade-off
ratio $(\sqrt{3} + 1) / 2 > 1$. -/
theorem discreteThreeObjPt4_notMem_presetGeoffrionSet_one :
    discreteThreeObjPt4 ∉ presetGeoffrionSet discreteThreeObjSet WithLp.ofLp 1 := by
  obtain ⟨hpos, -, hsub_lt, -⟩ := inv_sqrt_three_bounds
  have hpt4 : ∀ j : Fin 3, discreteThreeObjPt4.ofLp j = (Real.sqrt 3)⁻¹ := fun _ ↦ one_div _
  rw [mem_presetGeoffrionSet_iff, isPresetEpsGeoffrionProper_iff_mem_and_mul]
  rintro ⟨-, -, hbound⟩
  have h0_lt : discreteThreeObjPt1.ofLp 0 < discreteThreeObjPt4.ofLp 0 - (0 : Fin 3 → ℝ) 0 := by
    rw [Pi.zero_apply, sub_zero, hpt4]; simp [discreteThreeObjPt1]
  obtain ⟨j, hj, hle⟩ := hbound discreteThreeObjPt1 (by simp) 0 h0_lt
  simp only [Pi.zero_apply, sub_zero, add_zero, one_mul, hpt4] at hj hle
  fin_cases j <;> simp [discreteThreeObjPt1] at hj hle <;> linarith [Real.sqrt_nonneg 3]

/-- At trade-off bound $M = 1$, `presetGeoffrionSet discreteThreeObjSet WithLp.ofLp 1` consists of
the three standard basis points `{discreteThreeObjPt1, discreteThreeObjPt2, discreteThreeObjPt3}`.
-/
theorem presetGeoffrionSet_discreteThreeObjSet_one :
    presetGeoffrionSet discreteThreeObjSet WithLp.ofLp 1 =
      {discreteThreeObjPt1, discreteThreeObjPt2, discreteThreeObjPt3} := by
  obtain ⟨h1, h2, h3⟩ := discreteThreeObj_basis_mem_of_one_le le_rfl
  ext x; simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
  rcases mem_discreteThreeObjSet_iff.mp (presetEpsGeoffrionSet_subset _ _ _ _ hx) with
    rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact False.elim (discreteThreeObjPt4_notMem_presetGeoffrionSet_one hx)

/-- For every $M < 1$, `presetGeoffrionSet discreteThreeObjSet WithLp.ofLp M` is empty, so $M = 1$
is the minimum trade-off bound for which `presetGeoffrionSet discreteThreeObjSet WithLp.ofLp M` is
nonempty. -/
theorem presetGeoffrionSet_discreteThreeObjSet_eq_empty_of_lt_one {M : ℝ} (hM : M < 1) :
    presetGeoffrionSet discreteThreeObjSet WithLp.ofLp M = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  by_cases hM0 : 0 < M
  · have hx1 : x ∈ presetGeoffrionSet discreteThreeObjSet WithLp.ofLp 1 :=
      presetEpsGeoffrionSet_mono_bound hM.le hx
    rw [mem_presetGeoffrionSet_iff, isPresetEpsGeoffrionProper_iff_mem_and_mul] at hx
    obtain ⟨-, -, hbound⟩ := hx
    rw [presetGeoffrionSet_discreteThreeObjSet_one] at hx1
    rcases hx1 with rfl | rfl | rfl
    · obtain ⟨j, hj, hle⟩ := hbound discreteThreeObjPt2 (by simp) 2
        (by simp [discreteThreeObjPt1, discreteThreeObjPt2])
      fin_cases j <;> simp [discreteThreeObjPt1, discreteThreeObjPt2] at hj hle <;> linarith
    · obtain ⟨j, hj, hle⟩ := hbound discreteThreeObjPt1 (by simp) 1
        (by simp [discreteThreeObjPt2, discreteThreeObjPt1])
      fin_cases j <;> simp [discreteThreeObjPt2, discreteThreeObjPt1] at hj hle <;> linarith
    · obtain ⟨j, hj, hle⟩ := hbound discreteThreeObjPt1 (by simp) 0
        (by simp [discreteThreeObjPt3, discreteThreeObjPt1])
      fin_cases j <;> simp [discreteThreeObjPt3, discreteThreeObjPt1] at hj hle <;> linarith
  · exact hM0 hx.pos

end DiscreteThreeObjExample

/-! ### Convex weighted-sum necessity and solution-set inclusions -/

section ConvexWeightedSumNecessity

/-- **Convex weighted-sum necessity for $(M, \epsilon)$-Geoffrion proper efficiency**: if `S` is
convex, each `f · i` is convex on `S`, and `x₀ ∈ presetEpsGeoffrionSet S f M ε` over `[Fintype ι]`
`[Nonempty ι]`, then there exist strictly positive weights `s : ι → ℝ` (`∀ i, 0 < s i`) such that
`IsWeightedEpsMin S f s ε x₀`. -/
theorem exists_pos_weights_isWeightedEpsMin_of_mem_presetEpsGeoffrionSet
    {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    {S : Set E} {f : E → ι → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : E}
    (hS : Convex ℝ S) (hf : ∀ i, ConvexOn ℝ S (fun x ↦ f x i))
    (hx₀ : x₀ ∈ presetEpsGeoffrionSet S f M ε) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ IsWeightedEpsMin S f s ε x₀ := by
  classical
  have hM : 0 < M := hx₀.pos; have hx₀S : x₀ ∈ S := hx₀.mem
  have hincons :=
    (mem_presetEpsGeoffrionSet_iff_forall_not_exists_geoffrionSystemSol hM hx₀S).mp hx₀
  have hex_lam : ∀ i : ι, ∃ lam : ι → ℝ, (∀ j, 0 ≤ lam j) ∧
      ∀ x ∈ S, 0 ≤ (f x i - f x₀ i + ε i) +
        M * ∑ j ∈ Finset.univ.erase i, lam j * (f x j - f x₀ j + ε j) := fun i ↦ by
    let h : ι → E → ℝ := fun j x ↦
      if j = i then f x i + (-f x₀ i + ε i)
      else (f x i + (-f x₀ i + ε i)) + M • (f x j + (-f x₀ j + ε j))
    have hh_conv : ∀ j, ConvexOn ℝ S (h j) := fun j ↦ by
      dsimp only [h]; split_ifs
      · exact (hf i).add_const (-f x₀ i + ε i)
      · exact ((hf i).add_const (-f x₀ i + ε i)).add
          (((hf j).add_const (-f x₀ j + ε j)).smul hM.le)
    have hno : ¬ ∃ x ∈ S, ∀ j, h j x < 0 := by
      rintro ⟨x, hx, hlt⟩
      refine hincons i ⟨x, hx, ?_, fun j hji ↦ ?_⟩
      · have hi := hlt i; simp only [h, ↓reduceIte] at hi; linarith
      · have hj := hlt j; simp only [h, hji, ↓reduceIte, smul_eq_mul] at hj; linarith
    obtain ⟨lam, hlam_nn, hlam_sum, hnonneg⟩ :=
      exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt hS hh_conv hno
    refine ⟨lam, hlam_nn, fun x hx ↦ ?_⟩
    have hx_sum : 0 ≤ ∑ j, lam j * h j x := hnonneg x hx
    have heq : ∑ j, lam j * h j x = (∑ j, lam j) * (f x i - f x₀ i + ε i) +
        ∑ j ∈ Finset.univ.erase i, lam j * M * (f x j - f x₀ j + ε j) := by
      rw [← sum_ite_geoffrion_terms lam M i (fun j ↦ f x j - f x₀ j + ε j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [h]; split_ifs
      · ring
      · simp only [smul_eq_mul]; ring
    rw [heq, hlam_sum, one_mul] at hx_sum
    have hmul_er : M * ∑ j ∈ Finset.univ.erase i, lam j * (f x j - f x₀ j + ε j) =
        ∑ j ∈ Finset.univ.erase i, lam j * M * (f x j - f x₀ j + ε j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  choose lam hlam_nn hlam_ineq using hex_lam
  let s : ι → ℝ := fun j ↦ 1 + M * ∑ i ∈ Finset.univ.erase j, lam i j
  have hs_pos : ∀ j, 0 < s j := fun j ↦
    zero_lt_one.trans_le (one_le_one_add_mul_sum_erase hM.le hlam_nn j)
  refine ⟨s, hs_pos, hx₀S, fun x hx ↦ ?_⟩
  have hsum_i : 0 ≤ ∑ i : ι, ((f x i - f x₀ i + ε i) +
      M * ∑ j ∈ Finset.univ.erase i, lam i j * (f x j - f x₀ j + ε j)) :=
    Finset.sum_nonneg fun i _ ↦ hlam_ineq i x hx
  set Δ : ι → ℝ := fun j ↦ f x j - f x₀ j + ε j
  have hsΔ : 0 ≤ ∑ j : ι, s j * Δ j := by
    have heq : (∑ i : ι, (Δ i + M * ∑ j ∈ Finset.univ.erase i, lam i j * Δ j)) =
        ∑ j : ι, s j * Δ j := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_erase_comm (fun i j ↦ lam i j * Δ j)]
      have hmul : (∑ j : ι, ∑ i ∈ Finset.univ.erase j, lam i j * Δ j) =
          ∑ j : ι, (∑ i ∈ Finset.univ.erase j, lam i j) * Δ j :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
      rw [hmul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [s]; ring
    linarith
  simp only [weightedObj_apply]
  have hexp : ∑ j : ι, s j * Δ j =
      ∑ j : ι, s j * f x j - (∑ j : ι, s j * f x₀ j - ∑ j : ι, s j * ε j) := by
    simp only [Δ, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  linarith

/-- Inequality-constrained specialization of convex weighted-sum necessity: if every `f · i` and
`g r` is convex on `Set.univ` and `x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f M ε` over
`[Fintype ι] [Nonempty ι]`, then `IsWeightedEpsMin (ineqFeasibleSet g) f s ε x₀` holds for some
strictly positive `s : ι → ℝ`. -/
theorem exists_pos_weights_isWeightedEpsMin_ineqFeasibleSet
    {E ι κ : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    {f : E → ι → ℝ} {g : κ → E → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i)) (hg : ∀ r, ConvexOn ℝ Set.univ (g r))
    (hx₀ : x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f M ε) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ IsWeightedEpsMin (ineqFeasibleSet g) f s ε x₀ :=
  have hX : Convex ℝ (ineqFeasibleSet g) := convex_ineqFeasibleSet hg
  exists_pos_weights_isWeightedEpsMin_of_mem_presetEpsGeoffrionSet hX
    (fun i ↦ (hf i).subset (subset_univ _) hX) hx₀

/-- Convex weighted-sum necessity for $\epsilon$-Geoffrion proper efficiency (`IsEpsGeoffrionProper`
with an existential bound): any $\epsilon$-Geoffrion proper solution on a convex set `S` with
componentwise convex objectives is an $\langle s, \epsilon \rangle$-minimizer for some strictly
positive weight vector `s`. -/
theorem exists_pos_weights_isWeightedEpsMin_of_isEpsGeoffrionProper
    {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    {S : Set E} {f : E → ι → ℝ} {ε : ι → ℝ} {x₀ : E}
    (hS : Convex ℝ S) (hf : ∀ i, ConvexOn ℝ S (fun x ↦ f x i))
    (hx₀ : IsEpsGeoffrionProper S f ε x₀) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ IsWeightedEpsMin S f s ε x₀ := by
  obtain ⟨M, hM⟩ := isEpsGeoffrionProper_iff_exists_isPresetEpsGeoffrionProper.mp hx₀
  exact exists_pos_weights_isWeightedEpsMin_of_mem_presetEpsGeoffrionSet hS hf hM

/-- **Weighted-sum sandwich inclusion**: for convex `S`, componentwise convex `f · i` on `S`,
`0 < M`, and `(Fintype.card ι : ℝ) - 1 ≤ M`, there exists a strictly positive weight vector `sStar`
(namely `constVec ι 1`) such that
`weightedEpsSolSet S f sStar ε ⊆ presetEpsGeoffrionSet S f M ε` and
`presetEpsGeoffrionSet S f M ε ⊆ ⋃ s ∈ {s : ι → ℝ | ∀ i, 0 < s i}, weightedEpsSolSet S f s ε`. -/
theorem exists_pos_weights_weightedEpsSolSet_subset_and_subset_biUnion
    {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    {S : Set E} {f : E → ι → ℝ} {M : ℝ} (ε : ι → ℝ) (hS : Convex ℝ S)
    (hf : ∀ i, ConvexOn ℝ S (fun x ↦ f x i)) (hM_pos : 0 < M)
    (hM_ge : (Fintype.card ι : ℝ) - 1 ≤ M) :
    ∃ sStar : ι → ℝ, (∀ i, 0 < sStar i) ∧
      weightedEpsSolSet S f sStar ε ⊆ presetEpsGeoffrionSet S f M ε ∧
      presetEpsGeoffrionSet S f M ε ⊆
        ⋃ s ∈ {s : ι → ℝ | ∀ i, 0 < s i}, weightedEpsSolSet S f s ε := by
  refine ⟨constVec ι 1, fun _ ↦ zero_lt_one, fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · refine mem_presetEpsGeoffrionSet_of_isWeightedEpsMin_forall (fun _ ↦ zero_lt_one) hM_pos hx₀
      fun _ _ ↦ by simpa only [constVec_apply, div_one, mul_one] using hM_ge
  · obtain ⟨s, hs, hmin⟩ :=
      exists_pos_weights_isWeightedEpsMin_of_mem_presetEpsGeoffrionSet hS hf hx₀
    exact mem_biUnion hs hmin

private lemma convexOn_coord_euclidean {d : ℕ} (i : Fin d) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact le_rfl⟩

/-- **Sharpness of `(Fintype.card ι : ℝ) - 1 ≤ M` for the left sandwich inclusion**: on
`EuclideanSpace ℝ (Fin 2)` (`m = 2`) with convex linear objectives `WithLp.ofLp`, convex linear
constraints `g` satisfying Slater's constraint qualification, `M = 1 / 2` (`0 < M < 2 - 1`), and
`ε = 0`, `presetEpsGeoffrionSet (ineqFeasibleSet g) WithLp.ofLp M 0` is empty whereas
`weightedEpsSolSet (ineqFeasibleSet g) WithLp.ofLp s 0` is nonempty for every strictly positive
`s : Fin 2 → ℝ`; consequently no `sStar > 0` satisfies
`weightedEpsSolSet (ineqFeasibleSet g) WithLp.ofLp sStar 0 ⊆
  presetEpsGeoffrionSet (ineqFeasibleSet g) WithLp.ofLp M 0`. -/
theorem not_exists_weightedEpsSolSet_subset_presetEpsGeoffrionSet_of_lt_card_sub_one :
    ∃ (g : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ),
      (∀ i : Fin 2, ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i)) ∧
      (∀ r : Fin 3, ConvexOn ℝ Set.univ (g r)) ∧ (∃ xHat ∈ ineqFeasibleSet g, ∀ r, g r xHat < 0) ∧
      0 < M ∧ M < (Fintype.card (Fin 2) : ℝ) - 1 ∧
      presetEpsGeoffrionSet (ineqFeasibleSet g) WithLp.ofLp M 0 = ∅ ∧
      (∀ s : Fin 2 → ℝ, (∀ i, 0 < s i) →
        (weightedEpsSolSet (ineqFeasibleSet g) WithLp.ofLp s 0).Nonempty) ∧
      ¬ ∃ sStar : Fin 2 → ℝ, (∀ i, 0 < sStar i) ∧
        weightedEpsSolSet (ineqFeasibleSet g) WithLp.ofLp sStar 0 ⊆
          presetEpsGeoffrionSet (ineqFeasibleSet g) WithLp.ofLp M 0 := by
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun r x ↦
    match r with | 0 => -x.ofLp 0 | 1 => -x.ofLp 1 | 2 => 1 - x.ofLp 0 - x.ofLp 1
  have hg_conv : ∀ r : Fin 3, ConvexOn ℝ Set.univ (g r) := fun r ↦
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ hab ↦ by
      fin_cases r <;>
        simp only [g, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] <;> linarith⟩
  have hSlater : ∃ xHat ∈ ineqFeasibleSet g, ∀ r, g r xHat < 0 :=
    ⟨WithLp.toLp 2 ![1, 1], fun r ↦ by fin_cases r <;> simp [g],
      fun r ↦ by fin_cases r <;> simp [g]⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₀_mem : e₀ ∈ ineqFeasibleSet g := fun r ↦ by fin_cases r <;> simp [g, e₀]
  have he₁_mem : e₁ ∈ ineqFeasibleSet g := fun r ↦ by fin_cases r <;> simp [g, e₁]
  have hemp : presetEpsGeoffrionSet (ineqFeasibleSet g) WithLp.ofLp (1 / 2) 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hx_mem : x ∈ ineqFeasibleSet g := hx.mem
    have hx0 : 0 ≤ x.ofLp 0 := by have h := hx_mem 0; simp [g] at h; linarith
    have hxsum : 1 ≤ x.ofLp 0 + x.ofLp 1 := by have h := hx_mem 2; simp [g] at h; linarith
    rw [mem_presetEpsGeoffrionSet_iff, isPresetEpsGeoffrionProper_iff_mem_and_mul] at hx
    obtain ⟨-, -, hbound⟩ := hx
    by_cases hpos0 : 0 < x.ofLp 0
    · obtain ⟨j, hj, hle⟩ := hbound e₁ he₁_mem 0 (by simpa [e₁] using hpos0)
      fin_cases j <;> simp [e₁] at hj hle <;> linarith
    · have hx0_eq : x.ofLp 0 = 0 := le_antisymm (not_lt.mp hpos0) hx0
      obtain ⟨j, hj, hle⟩ := hbound e₀ he₀_mem 1 (by simpa [e₀] using (by linarith : 0 < x.ofLp 1))
      fin_cases j <;> simp [e₀] at hj hle <;> linarith
  have hsol_ne : ∀ s : Fin 2 → ℝ, (∀ i, 0 < s i) →
      (weightedEpsSolSet (ineqFeasibleSet g) WithLp.ofLp s 0).Nonempty := fun s hs ↦ by
    by_cases hle : s 0 ≤ s 1
    · refine ⟨e₀, he₀_mem, fun x hx ↦ ?_⟩
      have hx1 : 0 ≤ x.ofLp 1 := by have h := hx 1; simp [g] at h; linarith
      have hxsum : 1 ≤ x.ofLp 0 + x.ofLp 1 := by have h := hx 2; simp [g] at h; linarith
      simp only [weightedObj_fin_two, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, e₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, add_zero]; nlinarith [hs 0]
    · refine ⟨e₁, he₁_mem, fun x hx ↦ ?_⟩
      have hx0 : 0 ≤ x.ofLp 0 := by have h := hx 0; simp [g] at h; linarith
      have hxsum : 1 ≤ x.ofLp 0 + x.ofLp 1 := by have h := hx 2; simp [g] at h; linarith
      simp only [weightedObj_fin_two, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, e₁,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, zero_add]; nlinarith [hs 1]
  refine ⟨g, 1 / 2, convexOn_coord_euclidean, hg_conv, hSlater, by norm_num, by norm_num,
    hemp, hsol_ne, ?_⟩
  rintro ⟨sStar, hsStar, hsub⟩; obtain ⟨x, hx⟩ := hsol_ne sStar hsStar
  have hx_empty : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 2))) := hemp ▸ hsub hx
  exact hx_empty

end ConvexWeightedSumNecessity

/-! ### Individual-objective Lagrangian, saddle points, and approximate subdifferentials -/

section LagrangianSaddleAndSubdiff

/-- The unit simplex $S^\iota = \{\tau : \iota \to \mathbb{R} \mid (\forall i, 0 \le \tau_i) \land
\sum_i \tau_i = 1\}$ of nonnegative weight vectors summing to $1$. -/
def unitSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {τ | (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i = 1}

theorem unitSimplex_def (ι : Type*) [Fintype ι] :
    unitSimplex ι = {τ | (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i = 1} := rfl

@[simp, grind =]
theorem mem_unitSimplex_iff {ι : Type*} [Fintype ι] {τ : ι → ℝ} :
    τ ∈ unitSimplex ι ↔ (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i = 1 := Iff.rfl

/-- Every coordinate of `τ ∈ unitSimplex ι` is at most `1`. -/
theorem apply_le_one_of_mem_unitSimplex {ι : Type*} [Fintype ι] {τ : ι → ℝ}
    (hτ : τ ∈ unitSimplex ι) (i : ι) : τ i ≤ 1 :=
  hτ.2 ▸ Finset.single_le_sum (fun j _ ↦ hτ.1 j) (Finset.mem_univ i)

/-- Equivalence of `unitSimplex ι` with `{τ : ι → ℝ | (∀ i, 0 ≤ τ i ∧ τ i ≤ 1) ∧ ∑ i, τ i = 1}`. -/
theorem mem_unitSimplex_iff_Icc_and_sum {ι : Type*} [Fintype ι] {τ : ι → ℝ} :
    τ ∈ unitSimplex ι ↔ (∀ i, 0 ≤ τ i ∧ τ i ≤ 1) ∧ ∑ i, τ i = 1 :=
  ⟨fun hτ ↦ ⟨fun i ↦ ⟨hτ.1 i, apply_le_one_of_mem_unitSimplex hτ i⟩, hτ.2⟩,
    fun ⟨hIcc, hsum⟩ ↦ ⟨fun i ↦ (hIcc i).1, hsum⟩⟩

/-- On `Fin m`, `unitSimplex (Fin m)` is definitionally equal to `stdSimplexSet m`. -/
theorem unitSimplex_fin_eq_stdSimplexSet (m : ℕ) :
    unitSimplex (Fin m) = stdSimplexSet m := rfl

/-- Exact identification of `unitSimplex ι` with the weight vectors of `Convexity.StdSimplex ℝ ι`.
-/
theorem unitSimplex_eq_range_weights (ι : Type*) [Fintype ι] :
    unitSimplex ι = Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext τ; simp [unitSimplex]

/-- The $(M, i)$-Lagrangian
$L_i^M(x, \tau, \mu) = f_i(x) + \sum_{j \ne i} \tau_j M f_j(x) + \sum_r \mu_r g_r(x)$
associated with a multiobjective inequality-constrained problem. -/
noncomputable def geoffrionLagrangian {U ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : U → ι → ℝ) (g : κ → U → ℝ) (M : ℝ) (i : ι) (x : U) (τ : ι → ℝ) (μ : κ → ℝ) : ℝ := by
  classical
  exact f x i + ∑ j ∈ Finset.univ.erase i, τ j * M * f x j + ∑ r, μ r * g r x

theorem geoffrionLagrangian_def {U ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : U → ι → ℝ) (g : κ → U → ℝ) (M : ℝ) (i : ι) (x : U) (τ : ι → ℝ) (μ : κ → ℝ) :
    geoffrionLagrangian f g M i x τ μ =
      f x i + ∑ j ∈ Finset.univ.erase i, τ j * M * f x j + ∑ r, μ r * g r x := by
  unfold geoffrionLagrangian; congr 2
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

@[simp, grind =]
theorem geoffrionLagrangian_apply {U ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : U → ι → ℝ) (g : κ → U → ℝ) (M : ℝ) (i : ι) (x : U) (τ : ι → ℝ) (μ : κ → ℝ) :
    geoffrionLagrangian f g M i x τ μ =
      f x i + ∑ j ∈ Finset.univ.erase i, τ j * M * f x j + ∑ r, μ r * g r x :=
  geoffrionLagrangian_def f g M i x τ μ

/-- Convexity of `x ↦ geoffrionLagrangian f g M i x τ μ` on `Set.univ` when `f · j` and `g r` are
convex and `0 ≤ M`, `0 ≤ τ`, `0 ≤ μ`. -/
theorem convexOn_geoffrionLagrangian {E ι κ : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] [Fintype κ] {f : E → ι → ℝ} {g : κ → E → ℝ} {M : ℝ} (i : ι)
    {τ : ι → ℝ} {μ : κ → ℝ} (hf : ∀ j, ConvexOn ℝ Set.univ (fun x ↦ f x j))
    (hg : ∀ r, ConvexOn ℝ Set.univ (g r)) (hM : 0 ≤ M)
    (hτ : ∀ j, 0 ≤ τ j) (hμ : ∀ r, 0 ≤ μ r) :
    ConvexOn ℝ Set.univ (fun x ↦ geoffrionLagrangian f g M i x τ μ) := by
  classical
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [geoffrionLagrangian_apply, smul_eq_mul]
  have h1 : f (a • x + b • y) i ≤ a * f x i + b * f y i :=
    (hf i).2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 : ∑ j ∈ Finset.univ.erase i, τ j * M * f (a • x + b • y) j ≤
      a * ∑ j ∈ Finset.univ.erase i, τ j * M * f x j +
        b * ∑ j ∈ Finset.univ.erase i, τ j * M * f y j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := mul_le_mul_of_nonneg_left
      ((hf j).2 (mem_univ x) (mem_univ y) ha hb hab) (mul_nonneg (hτ j) hM)
    simp only [smul_eq_mul] at hj; linarith
  have h3 : ∑ r, μ r * g r (a • x + b • y) ≤
      a * ∑ r, μ r * g r x + b * ∑ r, μ r * g r y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hr := mul_le_mul_of_nonneg_left ((hg r).2 (mem_univ x) (mem_univ y) ha hb hab) (hμ r)
    simp only [smul_eq_mul] at hr; linarith
  linarith

/-- The modified tolerance $\bar{\epsilon}_i = \epsilon_i + \sum_{j \ne i} \tau_j M \epsilon_j$
associated with `geoffrionLagrangian`. -/
noncomputable def geoffrionModEps {ι : Type*} [Fintype ι] (M : ℝ) (ε : ι → ℝ) (i : ι)
    (τ : ι → ℝ) : ℝ := by
  classical
  exact ε i + ∑ j ∈ Finset.univ.erase i, τ j * M * ε j

theorem geoffrionModEps_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℝ) (ε : ι → ℝ) (i : ι)
    (τ : ι → ℝ) :
    geoffrionModEps M ε i τ = ε i + ∑ j ∈ Finset.univ.erase i, τ j * M * ε j := by
  unfold geoffrionModEps; congr 1
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

@[simp, grind =]
theorem geoffrionModEps_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℝ) (ε : ι → ℝ) (i : ι)
    (τ : ι → ℝ) :
    geoffrionModEps M ε i τ = ε i + ∑ j ∈ Finset.univ.erase i, τ j * M * ε j :=
  geoffrionModEps_def M ε i τ

/-- At `ε = 0`, `geoffrionModEps M 0 i τ = 0`. -/
@[simp]
theorem geoffrionModEps_zero {ι : Type*} [Fintype ι] (M : ℝ) (i : ι) (τ : ι → ℝ) :
    geoffrionModEps M 0 i τ = 0 := by
  classical simp [geoffrionModEps_apply]

/-- Lower bound `ε i ≤ geoffrionModEps M ε i τ` when `0 ≤ M`, `0 ≤ ε`, and `0 ≤ τ`. -/
theorem le_geoffrionModEps {ι : Type*} [Fintype ι] {M : ℝ} {ε : ι → ℝ} (i : ι) {τ : ι → ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hτ : ∀ j, 0 ≤ τ j) :
    ε i ≤ geoffrionModEps M ε i τ := by
  classical
  rw [geoffrionModEps_apply]
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, τ j * M * ε j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hτ j) hM) (hε j)
  linarith

/-- Nonnegativity of `geoffrionModEps M ε i τ` when `0 ≤ M`, `0 ≤ ε`, and `0 ≤ τ`. -/
theorem geoffrionModEps_nonneg {ι : Type*} [Fintype ι] {M : ℝ} {ε : ι → ℝ} (i : ι) {τ : ι → ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hτ : ∀ j, 0 ≤ τ j) :
    0 ≤ geoffrionModEps M ε i τ :=
  (hε i).trans (le_geoffrionModEps i hM hε hτ)

/-- **Saddle-point necessity for $(M, \epsilon)$-Geoffrion proper efficiency**: for convex
objectives `f · j` and convex constraint functions `g r` satisfying Slater's constraint
qualification `∃ xHat ∈ ineqFeasibleSet g, ∀ r, g r xHat < 0`, if
`x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f M ε`, then for each `i : ι` there exist
`τBar ∈ unitSimplex ι` and `μBar : κ → ℝ` (`∀ r, 0 ≤ μBar r`) satisfying the approximate
saddle-point inequalities and approximate complementary slackness with tolerance
`geoffrionModEps M ε i τBar`. -/
theorem geoffrion_saddle_of_mem_presetEpsGeoffrionSet
    {E ι κ : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Fintype κ]
    {f : E → ι → ℝ} {g : κ → E → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : E}
    (hf : ∀ j, ConvexOn ℝ Set.univ (fun x ↦ f x j))
    (hg : ∀ r, ConvexOn ℝ Set.univ (g r))
    (hSlater : ∃ xHat ∈ ineqFeasibleSet g, ∀ r, g r xHat < 0)
    (hx₀ : x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f M ε) (i : ι) :
    ∃ τBar ∈ unitSimplex ι, ∃ μBar : κ → ℝ, (∀ r, 0 ≤ μBar r) ∧
      (∀ (x : E) (μ : κ → ℝ), (∀ r, 0 ≤ μ r) →
        geoffrionLagrangian f g M i x₀ τBar μ - geoffrionModEps M ε i τBar ≤
          geoffrionLagrangian f g M i x₀ τBar μBar ∧
        geoffrionLagrangian f g M i x₀ τBar μBar ≤
          geoffrionLagrangian f g M i x τBar μBar + geoffrionModEps M ε i τBar) ∧
      -geoffrionModEps M ε i τBar ≤ ∑ r, μBar r * g r x₀ := by
  classical
  have hM : 0 < M := hx₀.pos; have hx₀_feas : x₀ ∈ ineqFeasibleSet g := hx₀.mem
  have hincons :=
    (mem_presetEpsGeoffrionSet_iff_forall_not_exists_geoffrionSystemSol hM hx₀_feas).mp hx₀ i
  have : Nonempty (ι ⊕ κ) := ⟨Sum.inl i⟩
  let h : ι ⊕ κ → E → ℝ := fun a x ↦
    match a with
    | Sum.inl j =>
      if j = i then f x i + (-f x₀ i + ε i)
      else (f x i + (-f x₀ i + ε i)) + M • (f x j + (-f x₀ j + ε j))
    | Sum.inr r => g r x
  have hh_conv : ∀ a, ConvexOn ℝ Set.univ (h a) := fun a ↦ by
    cases a with
    | inl j =>
      dsimp only [h]; split_ifs
      · exact (hf i).add_const (-f x₀ i + ε i)
      · exact ((hf i).add_const (-f x₀ i + ε i)).add
          (((hf j).add_const (-f x₀ j + ε j)).smul hM.le)
    | inr r => exact hg r
  have hno : ¬ ∃ x ∈ (Set.univ : Set E), ∀ a, h a x < 0 := by
    rintro ⟨x, -, hlt⟩
    refine hincons ⟨x, fun r ↦ (hlt (Sum.inr r)).le, ?_, fun j hji ↦ ?_⟩
    · have hi := hlt (Sum.inl i); simp only [h, ↓reduceIte] at hi; linarith
    · have hj := hlt (Sum.inl j); simp only [h, hji, ↓reduceIte, smul_eq_mul] at hj; linarith
  obtain ⟨ω, hω_nn, hω_sum, hω_ineq⟩ :=
    exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt convex_univ hh_conv hno
  let τ : ι → ℝ := fun j ↦ ω (Sum.inl j); let μ : κ → ℝ := fun r ↦ ω (Sum.inr r)
  have hτ_nn : ∀ j, 0 ≤ τ j := fun j ↦ hω_nn (Sum.inl j)
  have hμ_nn : ∀ r, 0 ≤ μ r := fun r ↦ hω_nn (Sum.inr r)
  have hsum_ω : ∑ j, τ j + ∑ r, μ r = 1 := by simpa only [Fintype.sum_sum_type, τ, μ] using hω_sum
  have hexpand : ∀ x : E, 0 ≤ (∑ j, τ j) * (f x i - f x₀ i + ε i) +
      ∑ j ∈ Finset.univ.erase i, τ j * M * (f x j - f x₀ j + ε j) + ∑ r, μ r * g r x := fun x ↦ by
    have hx_raw := hω_ineq x (mem_univ x); rw [Fintype.sum_sum_type] at hx_raw
    have hinl : ∑ j : ι, ω (Sum.inl j) * h (Sum.inl j) x =
        (∑ j, τ j) * (f x i - f x₀ i + ε i) +
          ∑ j ∈ Finset.univ.erase i, τ j * M * (f x j - f x₀ j + ε j) := by
      rw [← sum_ite_geoffrion_terms τ M i (fun j ↦ f x j - f x₀ j + ε j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [h, τ]; split_ifs
      · ring
      · simp only [smul_eq_mul]; ring
    linarith [show ∑ r : κ, ω (Sum.inr r) * h (Sum.inr r) x = ∑ r, μ r * g r x from rfl]
  set Sτ : ℝ := ∑ j, τ j
  have hSτ_pos : 0 < Sτ := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hτ_nn j) fun hzero ↦ ?_
    have hτ_eq0 : ∀ j, τ j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hτ_nn k).mp hzero.symm j (Finset.mem_univ j)
    have hex_r : ∃ r₀, 0 < μ r₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ r, μ r = 0 := Finset.sum_eq_zero fun r _ ↦ le_antisymm (hall r) (hμ_nn r)
      linarith
    obtain ⟨r₀, hr₀⟩ := hex_r; obtain ⟨xHat, -, hxHat_neg⟩ := hSlater
    have hhat := hexpand xHat
    simp only [← hzero, zero_mul, zero_add, hτ_eq0, Finset.sum_const_zero] at hhat
    have hneg_sum : ∑ r, μ r * g r xHat < ∑ _r : κ, (0 : ℝ) :=
      Finset.sum_lt_sum (fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nn r) (hxHat_neg r).le)
        ⟨r₀, Finset.mem_univ r₀, mul_neg_of_pos_of_neg hr₀ (hxHat_neg r₀)⟩
    simp only [Finset.sum_const_zero] at hneg_sum; linarith
  let τBar : ι → ℝ := fun j ↦ τ j / Sτ; let μBar : κ → ℝ := fun r ↦ μ r / Sτ
  have hτBar_mem : τBar ∈ unitSimplex ι :=
    ⟨fun j ↦ div_nonneg (hτ_nn j) hSτ_pos.le,
      by dsimp [τBar]; rw [← Finset.sum_div, div_self hSτ_pos.ne']⟩
  have hμBar_nn : ∀ r, 0 ≤ μBar r := fun r ↦ div_nonneg (hμ_nn r) hSτ_pos.le
  have hnorm_ineq : ∀ x : E, 0 ≤ (f x i - f x₀ i) +
      ∑ j ∈ Finset.univ.erase i, τBar j * M * (f x j - f x₀ j) +
      ∑ r, μBar r * g r x + geoffrionModEps M ε i τBar := fun x ↦ by
    have hdiv := div_nonneg (hexpand x) hSτ_pos.le
    have hident : ((Sτ * (f x i - f x₀ i + ε i) +
        ∑ j ∈ Finset.univ.erase i, τ j * M * (f x j - f x₀ j + ε j) + ∑ r, μ r * g r x) / Sτ) =
        (f x i - f x₀ i) + ∑ j ∈ Finset.univ.erase i, τBar j * M * (f x j - f x₀ j) +
          ∑ r, μBar r * g r x + geoffrionModEps M ε i τBar := by
      rw [geoffrionModEps_apply, add_div, add_div, mul_div_cancel_left₀ _ hSτ_pos.ne',
        Finset.sum_div, Finset.sum_div]
      have h1 : ∑ j ∈ Finset.univ.erase i, τ j * M * (f x j - f x₀ j + ε j) / Sτ =
          ∑ j ∈ Finset.univ.erase i, τBar j * M * (f x j - f x₀ j) +
            ∑ j ∈ Finset.univ.erase i, τBar j * M * ε j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [τBar]; field_simp [hSτ_pos.ne']
      have h2 : ∑ r, μ r * g r x / Sτ = ∑ r, μBar r * g r x :=
        Finset.sum_congr rfl fun r _ ↦ by dsimp only [μBar]; ring
      rw [h1, h2]; ring
    linarith
  have hslack : -geoffrionModEps M ε i τBar ≤ ∑ r, μBar r * g r x₀ := by
    have hx0 := hnorm_ineq x₀
    simp only [sub_self, mul_zero, Finset.sum_const_zero, zero_add] at hx0; linarith
  have hμBar_nonpos : ∑ r, μBar r * g r x₀ ≤ 0 :=
    Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμBar_nn r) (hx₀_feas r)
  refine ⟨τBar, hτBar_mem, μBar, hμBar_nn, fun x μ' hμ' ↦ ⟨?_, ?_⟩, hslack⟩
  · have hμ'_nonpos : ∑ r, μ' r * g r x₀ ≤ 0 :=
      Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ' r) (hx₀_feas r)
    simp only [geoffrionLagrangian_apply]; linarith
  · have hx := hnorm_ineq x; simp only [geoffrionLagrangian_apply]
    have hsplit : ∑ j ∈ Finset.univ.erase i, τBar j * M * (f x j - f x₀ j) =
        ∑ j ∈ Finset.univ.erase i, τBar j * M * f x j -
          ∑ j ∈ Finset.univ.erase i, τBar j * M * f x₀ j := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    linarith

/-- Sharpened **saddle-point sufficiency** preserving the original trade-off bound `M`: on
`[Nonempty ι]`, if `0 < M` and `x₀` admits `(τBar, μBar)` satisfying the approximate saddle-point
and slackness conditions for every `i : ι`, then
`x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f M (2 • ε)` (without convexity or Slater's
condition). -/
theorem mem_presetEpsGeoffrionSet_self_of_geoffrion_saddle
    {U ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {f : U → ι → ℝ} {g : κ → U → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : U} (hM : 0 < M)
    (hsaddle : ∀ i : ι, ∃ τBar ∈ unitSimplex ι, ∃ μBar : κ → ℝ, (∀ r, 0 ≤ μBar r) ∧
      (∀ (x : U) (μ : κ → ℝ), (∀ r, 0 ≤ μ r) →
        geoffrionLagrangian f g M i x₀ τBar μ - geoffrionModEps M ε i τBar ≤
          geoffrionLagrangian f g M i x₀ τBar μBar ∧
        geoffrionLagrangian f g M i x₀ τBar μBar ≤
          geoffrionLagrangian f g M i x τBar μBar + geoffrionModEps M ε i τBar) ∧
      -geoffrionModEps M ε i τBar ≤ ∑ r, μBar r * g r x₀) :
    x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f M (2 • ε) := by
  classical
  have hx₀_feas : x₀ ∈ ineqFeasibleSet g := fun r₀ ↦ by
    by_contra hpos; push Not at hpos
    let i₀ : ι := Classical.arbitrary ι
    obtain ⟨τBar, -, μBar, -, hL, -⟩ := hsaddle i₀
    let B : ℝ := ∑ r, μBar r * g r x₀ + geoffrionModEps M ε i₀ τBar
    let c : ℝ := max 0 (B / g r₀ x₀) + 1
    have hc_pos : 0 < c := by positivity
    let μ : κ → ℝ := Pi.single r₀ c
    have hμ_nn : ∀ r, 0 ≤ μ r := fun r ↦ by
      by_cases hr : r = r₀
      · subst hr; simp [μ, hc_pos.le]
      · simp [μ, Pi.single_eq_of_ne hr]
    have hleft := (hL x₀ μ hμ_nn).1; simp only [geoffrionLagrangian_apply] at hleft
    have hsum_single : ∑ r, μ r * g r x₀ = c * g r₀ x₀ := by simp [μ, Pi.single_apply]
    have hgt : B < c * g r₀ x₀ :=
      (div_lt_iff₀ hpos).mp ((le_max_right 0 (B / g r₀ x₀)).trans_lt (lt_add_one _))
    dsimp only [B] at hgt; linarith
  rw [mem_presetEpsGeoffrionSet_iff_forall_not_exists_geoffrionSystemSol hM hx₀_feas]
  rintro i ⟨x, hx, hi, hall⟩
  obtain ⟨τBar, hτBar, μBar, hμBar_nn, hL, hslack⟩ := hsaddle i
  have hright := (hL x μBar hμBar_nn).2
  have hx_nonpos : ∑ r, μBar r * g r x ≤ 0 :=
    Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμBar_nn r) (hx r)
  simp only [geoffrionLagrangian_apply, geoffrionModEps_apply] at hright hslack
  have hge0 : 0 ≤ (f x i - f x₀ i + 2 * ε i) +
      ∑ j ∈ Finset.univ.erase i, τBar j * M * (f x j - f x₀ j + 2 * ε j) := by
    have hsum_er : ∑ j ∈ Finset.univ.erase i, τBar j * M * (f x j - f x₀ j + 2 * ε j) =
        ∑ j ∈ Finset.univ.erase i, τBar j * M * f x j -
          ∑ j ∈ Finset.univ.erase i, τBar j * M * f x₀ j +
          2 * ∑ j ∈ Finset.univ.erase i, τBar j * M * ε j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  let φ : ι → ℝ := fun j ↦
    if j = i then f x i - f x₀ i + 2 * ε i
    else (f x i - f x₀ i + 2 * ε i) + M * (f x j - f x₀ j + 2 * ε j)
  have hφ_neg : ∀ j, φ j < 0 := fun j ↦ by
    dsimp only [φ]; split_ifs with hji
    · simp only [Pi.smul_apply, two_nsmul] at hi; linarith
    · have hj := hall j hji; simp only [Pi.smul_apply, two_nsmul] at hj; linarith
  have hex_pos : ∃ j₀, 0 < τBar j₀ := by
    by_contra hall0; push Not at hall0
    have h0 : ∑ j, τBar j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall0 j) (hτBar.1 j)
    linarith [hτBar.2]
  obtain ⟨j₀, hj₀⟩ := hex_pos
  have hsum_neg : ∑ j, τBar j * φ j < ∑ _j : ι, (0 : ℝ) :=
    Finset.sum_lt_sum (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hτBar.1 j) (hφ_neg j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_neg_of_pos_of_neg hj₀ (hφ_neg j₀)⟩
  simp only [Finset.sum_const_zero] at hsum_neg
  have hite := sum_ite_geoffrion_terms τBar M i (fun j ↦ f x j - f x₀ j + 2 * ε j)
  rw [hτBar.2, one_mul] at hite; linarith

/-- **Saddle-point sufficiency** with trade-off bound `MTil ≥ (1 + M) * (Fintype.card ι - 1)`
(`0 < MTil`): if `x₀` satisfies the per-objective approximate saddle-point and slackness
conditions, then `x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f MTil (2 • ε)`. -/
theorem mem_presetEpsGeoffrionSet_of_geoffrion_saddle
    {U ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {f : U → ι → ℝ} {g : κ → U → ℝ} {M MTil : ℝ} {ε : ι → ℝ} {x₀ : U}
    (hM : 0 < M) (hMTil_pos : 0 < MTil) (hMTil_ge : (1 + M) * ((Fintype.card ι : ℝ) - 1) ≤ MTil)
    (hsaddle : ∀ i : ι, ∃ τBar ∈ unitSimplex ι, ∃ μBar : κ → ℝ, (∀ r, 0 ≤ μBar r) ∧
      (∀ (x : U) (μ : κ → ℝ), (∀ r, 0 ≤ μ r) →
        geoffrionLagrangian f g M i x₀ τBar μ - geoffrionModEps M ε i τBar ≤
          geoffrionLagrangian f g M i x₀ τBar μBar ∧
        geoffrionLagrangian f g M i x₀ τBar μBar ≤
          geoffrionLagrangian f g M i x τBar μBar + geoffrionModEps M ε i τBar) ∧
      -geoffrionModEps M ε i τBar ≤ ∑ r, μBar r * g r x₀) :
    x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f MTil (2 • ε) := by
  have hx₀M := mem_presetEpsGeoffrionSet_self_of_geoffrion_saddle hM hsaddle
  by_cases hcard : 2 ≤ Fintype.card ι
  · have hm1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard; linarith
    exact presetEpsGeoffrionSet_mono_bound (by nlinarith : M ≤ MTil) hx₀M
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact mem_presetEpsGeoffrionSet_of_subsingleton hx₀M hMTil_pos

/-- **Simplified-tolerance saddle-point sufficiency**: if `0 ≤ ε`, `0 < M`, `0 < MTil`,
`(1 + M) * (Fintype.card ι - 1) ≤ MTil`, and for every `i : ι` there exist `τBar ∈ unitSimplex ι`
and `μBar ≥ 0` satisfying the saddle-point and slackness inequalities with the uncoupled tolerance
`ε i` in place of `geoffrionModEps M ε i τBar`, then
`x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f MTil (2 • ε)`. -/
theorem mem_presetEpsGeoffrionSet_of_simple_saddle
    {U ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {f : U → ι → ℝ} {g : κ → U → ℝ} {M MTil : ℝ} {ε : ι → ℝ} {x₀ : U}
    (hε : 0 ≤ ε) (hM : 0 < M) (hMTil_pos : 0 < MTil)
    (hMTil_ge : (1 + M) * ((Fintype.card ι : ℝ) - 1) ≤ MTil)
    (hsimple : ∀ i : ι, ∃ τBar ∈ unitSimplex ι, ∃ μBar : κ → ℝ, (∀ r, 0 ≤ μBar r) ∧
      (∀ (x : U) (μ : κ → ℝ), (∀ r, 0 ≤ μ r) →
        geoffrionLagrangian f g M i x₀ τBar μ - ε i ≤
          geoffrionLagrangian f g M i x₀ τBar μBar ∧
        geoffrionLagrangian f g M i x₀ τBar μBar ≤
          geoffrionLagrangian f g M i x τBar μBar + ε i) ∧
      -ε i ≤ ∑ r, μBar r * g r x₀) :
    x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f MTil (2 • ε) := by
  refine mem_presetEpsGeoffrionSet_of_geoffrion_saddle hM hMTil_pos hMTil_ge fun i ↦ ?_
  obtain ⟨τBar, hτBar, μBar, hμBar, hL, hslack⟩ := hsimple i
  have hle_eps : ε i ≤ geoffrionModEps M ε i τBar := le_geoffrionModEps i hM.le hε hτBar.1
  refine ⟨τBar, hτBar, μBar, hμBar, fun x μ hμ ↦ ?_, by linarith⟩
  obtain ⟨h1, h2⟩ := hL x μ hμ; exact ⟨by linarith, by linarith⟩

/-- Approximate-minimizer bridge from the primal saddle inequality of `geoffrionLagrangian` to
`(0 : E) ∈ epsGradSubdiff (geoffrionModEps M ε i τBar) (fun x ↦ geoffrionLagrangian ...) x₀`. -/
theorem zero_mem_epsGradSubdiff_geoffrionLagrangian_of_saddle
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Fintype κ]
    {f : E → ι → ℝ} {g : κ → E → ℝ} {M : ℝ} {ε : ι → ℝ} {i : ι} {x₀ : E}
    {τBar : ι → ℝ} {μBar : κ → ℝ}
    (hmin : ∀ x : E, geoffrionLagrangian f g M i x₀ τBar μBar ≤
      geoffrionLagrangian f g M i x τBar μBar + geoffrionModEps M ε i τBar) :
    (0 : E) ∈ epsGradSubdiff (geoffrionModEps M ε i τBar)
      (fun x ↦ geoffrionLagrangian f g M i x τBar μBar) x₀ :=
  zero_mem_epsGradSubdiff_iff.mpr fun y ↦ by linarith [hmin y]

/-- **Per-objective $\varepsilon$-subdifferential necessity**: under convex `f · j` and `g r` and
Slater's constraint qualification, any `x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f M ε`
admits `τBar : ι → ι → ℝ` (`∀ i, τBar i ∈ unitSimplex ι`) and `μBar : ι → κ → ℝ` (`∀ i r,
0 ≤ μBar i r`) such that `(0 : E)` belongs to each individual
`epsGradSubdiff (geoffrionModEps M ε i (τBar i)) (fun x ↦ geoffrionLagrangian ...) x₀` as well as
their Minkowski sum, together with approximate complementary slackness. -/
theorem exists_epsGradSubdiff_sum_of_mem_presetEpsGeoffrionSet
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Fintype κ]
    {f : E → ι → ℝ} {g : κ → E → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : E}
    (hf : ∀ j, ConvexOn ℝ Set.univ (fun x ↦ f x j)) (hg : ∀ r, ConvexOn ℝ Set.univ (g r))
    (hSlater : ∃ xHat ∈ ineqFeasibleSet g, ∀ r, g r xHat < 0)
    (hx₀ : x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f M ε) :
    ∃ (τBar : ι → ι → ℝ) (μBar : ι → κ → ℝ),
      (∀ i, τBar i ∈ unitSimplex ι) ∧ (∀ i r, 0 ≤ μBar i r) ∧
      (∀ i, (0 : E) ∈ epsGradSubdiff (geoffrionModEps M ε i (τBar i))
        (fun x ↦ geoffrionLagrangian f g M i x (τBar i) (μBar i)) x₀) ∧
      (0 : E) ∈ ∑ i : ι, epsGradSubdiff (geoffrionModEps M ε i (τBar i))
        (fun x ↦ geoffrionLagrangian f g M i x (τBar i) (μBar i)) x₀ ∧
      ∀ i, -geoffrionModEps M ε i (τBar i) ≤ ∑ r, μBar i r * g r x₀ := by
  choose τBar hτBar μBar hμBar hL hslack using
    fun i ↦ geoffrion_saddle_of_mem_presetEpsGeoffrionSet hf hg hSlater hx₀ i
  have hzero_each : ∀ i, (0 : E) ∈ epsGradSubdiff (geoffrionModEps M ε i (τBar i))
      (fun x ↦ geoffrionLagrangian f g M i x (τBar i) (μBar i)) x₀ := fun i ↦
    zero_mem_epsGradSubdiff_geoffrionLagrangian_of_saddle fun x ↦ (hL i x (μBar i) (hμBar i)).2
  exact ⟨τBar, μBar, hτBar, hμBar, hzero_each,
    (Set.mem_fintype_sum _ _).mpr ⟨fun _ ↦ 0, hzero_each, by simp⟩, hslack⟩

/-- **Counterexample to approximate subdifferential KKT necessity without Slater's constraint
qualification**: on `E = EuclideanSpace ℝ (Fin 1)` with two convex objectives `f x = (x₀, x₀)`,
one convex constraint `g₀ x = x₀ ^ 2` (so `ineqFeasibleSet g = {0}`), `M = 1 > 0`, `ε = 0 ≥ 0`,
and `x₀ = 0 ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f 1 0`, there do not exist
`τBar : Fin 2 → Fin 2 → ℝ` (`∀ i, τBar i ∈ unitSimplex (Fin 2)`) and `μBar : Fin 2 → Fin 1 → ℝ`
(`∀ i r, 0 ≤ μBar i r`) such that `(0 : E)` belongs to the Minkowski sum of the approximate
subdifferentials of `geoffrionLagrangian`. -/
theorem not_theorem_4_8_necessity_without_slater :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (M : ℝ) (ε : Fin 2 → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i)) ∧ (∀ r, ConvexOn ℝ Set.univ (g r)) ∧
      0 < M ∧ 0 ≤ ε ∧ x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f M ε ∧
      ¬ ∃ (τBar : Fin 2 → Fin 2 → ℝ) (μBar : Fin 2 → Fin 1 → ℝ),
          (∀ i, τBar i ∈ unitSimplex (Fin 2)) ∧ (∀ i r, 0 ≤ μBar i r) ∧
          (0 : EuclideanSpace ℝ (Fin 1)) ∈ ∑ i : Fin 2,
            epsGradSubdiff (geoffrionModEps M ε i (τBar i))
              (fun x ↦ geoffrionLagrangian f g M i x (τBar i) (μBar i)) x₀ := by
  let f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x _ ↦ x.ofLp 0
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (x.ofLp 0) ^ 2
  have hg_conv : ∀ r : Fin 1, ConvexOn ℝ Set.univ (g r) := fun _ ↦
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [g, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hdiff : 0 ≤ a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by positivity
      calc (a * x.ofLp 0 + b * y.ofLp 0) ^ 2
          = (a + b) * (a * x.ofLp 0 ^ 2 + b * y.ofLp 0 ^ 2) -
              a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by ring
        _ = a * x.ofLp 0 ^ 2 + b * y.ofLp 0 ^ 2 - a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
            rw [hab, one_mul]
        _ ≤ a * x.ofLp 0 ^ 2 + b * y.ofLp 0 ^ 2 := by linarith⟩
  have hx0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      presetEpsGeoffrionSet (ineqFeasibleSet g) f 1 0 := by
    rw [mem_presetEpsGeoffrionSet_iff, isPresetEpsGeoffrionProper_iff_mem_and_mul]
    refine ⟨zero_lt_one, fun _ ↦ by simp [g], fun x hx _ hi ↦ ?_⟩
    have hx_eq : x.ofLp 0 = 0 := by nlinarith [hx 0, sq_nonneg (x.ofLp 0)]
    simp [f, hx_eq] at hi
  refine ⟨f, g, 1, 0, 0, fun _ ↦ convexOn_coord_euclidean 0, hg_conv, zero_lt_one, le_rfl,
    hx0_mem, ?_⟩
  rintro ⟨τBar, μBar, hτBar, hμBar, hzero⟩
  rw [Set.mem_fintype_sum] at hzero
  obtain ⟨v, hv, hv_sum⟩ := hzero
  rw [Fin.sum_univ_two] at hv_sum
  let a : ℝ := 2 + τBar 0 1 + τBar 1 0
  let b : ℝ := μBar 0 0 + μBar 1 0
  have ha_ge : 2 ≤ a := by dsimp [a]; linarith [(hτBar 0).1 1, (hτBar 1).1 0]
  have hb_nn : 0 ≤ b := add_nonneg (hμBar 0 0) (hμBar 1 0)
  let t : ℝ := -1 / (b + 1)
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ t
  have h0 := hv 0 y; have h1 := hv 1 y
  simp only [geoffrionModEps_zero, sub_zero] at h0 h1
  have hinn : ⟪v 0, y⟫_ℝ + ⟪v 1, y⟫_ℝ = 0 := by rw [← inner_add_left, hv_sum, inner_zero_left]
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hL0 : geoffrionLagrangian f g 1 0 0 (τBar 0) (μBar 0) = 0 := by
    simp [geoffrionLagrangian_apply, her0, f, g]
  have hL1 : geoffrionLagrangian f g 1 1 0 (τBar 1) (μBar 1) = 0 := by
    simp [geoffrionLagrangian_apply, her1, f, g]
  have hLy : geoffrionLagrangian f g 1 0 y (τBar 0) (μBar 0) +
      geoffrionLagrangian f g 1 1 y (τBar 1) (μBar 1) = a * t + b * t ^ 2 := by
    simp only [geoffrionLagrangian_apply, her0, her1, Finset.sum_singleton, Fin.sum_univ_one,
      f, g, y, a, b]; ring
  have hb1_pos : 0 < b + 1 := by linarith
  have hquad_neg : a * t + b * t ^ 2 < 0 := by
    have heq : a * t + b * t ^ 2 = -(a * (b + 1) - b) / (b + 1) ^ 2 := by
      dsimp only [t]; field_simp [hb1_pos.ne']; ring
    rw [heq]; exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hb1_pos)
  linarith

private lemma isWeightedEpsMin_of_epsGradSubdiff_sum
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {f : E → ι → ℝ} {g : κ → E → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : E}
    {τBar : ι → ι → ℝ} {μBar : ι → κ → ℝ} (hμBar : ∀ i r, 0 ≤ μBar i r)
    (hx₀ : x₀ ∈ ineqFeasibleSet g)
    (hA : (0 : E) ∈ ∑ i : ι, epsGradSubdiff (geoffrionModEps M ε i (τBar i))
      (fun x ↦ geoffrionLagrangian f g M i x (τBar i) (μBar i)) x₀)
    (hB : ∀ i, -geoffrionModEps M ε i (τBar i) ≤ ∑ r, μBar i r * g r x₀) :
    IsWeightedEpsMin (ineqFeasibleSet g) f
      (fun j ↦ 1 + M * ∑ i ∈ Finset.univ.erase j, τBar i j) (2 • ε) x₀ := by
  rw [Set.mem_fintype_sum] at hA
  obtain ⟨v, hv, hv_sum⟩ := hA
  let s : ι → ℝ := fun j ↦ 1 + M * ∑ i ∈ Finset.univ.erase j, τBar i j
  have hswap : ∀ φ : ι → ℝ,
      (∑ i : ι, (φ i + ∑ j ∈ Finset.univ.erase i, τBar i j * M * φ j)) =
        ∑ j : ι, s j * φ j := fun φ ↦ by
    rw [Finset.sum_add_distrib, sum_erase_comm (fun i j ↦ τBar i j * M * φ j)]
    have hmul : (∑ j : ι, ∑ i ∈ Finset.univ.erase j, τBar i j * M * φ j) =
        ∑ j : ι, (∑ i ∈ Finset.univ.erase j, τBar i j) * (M * φ j) :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [s]; ring
  refine ⟨hx₀, fun x hx ↦ ?_⟩
  have hsum_L : ∑ i : ι, geoffrionLagrangian f g M i x₀ (τBar i) (μBar i) -
      ∑ i : ι, geoffrionModEps M ε i (τBar i) ≤
      ∑ i : ι, geoffrionLagrangian f g M i x (τBar i) (μBar i) := by
    have hstep := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hv i x
    have hinn0 : ∑ i : ι, ⟪v i, x - x₀⟫_ℝ = 0 := by rw [← sum_inner, hv_sum, inner_zero_left]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hinn0, add_zero] at hstep
    exact hstep
  have hg_x_nonpos : ∑ i : ι, ∑ r, μBar i r * g r x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμBar i r) (hx r)
  have hg_x₀_ge : -∑ i : ι, geoffrionModEps M ε i (τBar i) ≤
      ∑ i : ι, ∑ r, μBar i r * g r x₀ := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i _ ↦ hB i
  have hf_ineq : ∑ i : ι, (f x₀ i + ∑ j ∈ Finset.univ.erase i, τBar i j * M * f x₀ j) -
      2 * ∑ i : ι, geoffrionModEps M ε i (τBar i) ≤
      ∑ i : ι, (f x i + ∑ j ∈ Finset.univ.erase i, τBar i j * M * f x j) := by
    simp only [geoffrionLagrangian_apply, Finset.sum_add_distrib] at hsum_L ⊢; linarith
  have heps_sum : 2 * ∑ i : ι, geoffrionModEps M ε i (τBar i) = ∑ j : ι, s j * (2 • ε) j := by
    simp only [geoffrionModEps_apply]; rw [hswap ε, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, two_nsmul]; ring
  rw [hswap (f x₀), hswap (f x), heps_sum] at hf_ineq
  simpa only [weightedObj_apply] using hf_ineq

/-- **Repaired approximate subdifferential KKT sufficiency**: on `[Nonempty ι]`, if `0 < M`,
`((Fintype.card ι : ℝ) - 1) + (Fintype.card ι : ℝ) * M ≤ MTil`, `x₀ ∈ ineqFeasibleSet g`, and
there exist `τBar : ι → ι → ℝ` (`∀ i, τBar i ∈ unitSimplex ι`) and `μBar : ι → κ → ℝ`
(`∀ i r, 0 ≤ μBar i r`) satisfying Condition (A) (`0 ∈ ∑ i, ∂_{ε̄_i} L_i^M(x₀, τBar i, μBar i)`)
and Condition (B) (`-ε̄_i ≤ ∑ r, μBar i r * g r x₀`), then
`x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f MTil (2 • ε)` (even without convexity or
Slater's condition). -/
theorem mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Nonempty ι] [Fintype κ]
    {f : E → ι → ℝ} {g : κ → E → ℝ} {M MTil : ℝ} {ε : ι → ℝ} {x₀ : E} (hM : 0 < M)
    (hMTil : ((Fintype.card ι : ℝ) - 1) + (Fintype.card ι : ℝ) * M ≤ MTil)
    (hx₀ : x₀ ∈ ineqFeasibleSet g)
    (hkkt : ∃ (τBar : ι → ι → ℝ) (μBar : ι → κ → ℝ),
      (∀ i, τBar i ∈ unitSimplex ι) ∧ (∀ i r, 0 ≤ μBar i r) ∧
      (0 : E) ∈ ∑ i : ι, epsGradSubdiff (geoffrionModEps M ε i (τBar i))
        (fun x ↦ geoffrionLagrangian f g M i x (τBar i) (μBar i)) x₀ ∧
      ∀ i, -geoffrionModEps M ε i (τBar i) ≤ ∑ r, μBar i r * g r x₀) :
    x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f MTil (2 • ε) := by
  classical
  obtain ⟨τBar, μBar, hτBar, hμBar, hA, hB⟩ := hkkt
  let s : ι → ℝ := fun j ↦ 1 + M * ∑ i ∈ Finset.univ.erase j, τBar i j
  have hs_le : ∀ j, 1 ≤ s j := fun j ↦
    one_le_one_add_mul_sum_erase hM.le (fun i k ↦ (hτBar i).1 k) j
  have hs_pos : ∀ j, 0 < s j := fun j ↦ zero_lt_one.trans_le (hs_le j)
  have hcard_ge1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hMTil_pos : 0 < MTil := by nlinarith
  have hmin := isWeightedEpsMin_of_epsGradSubdiff_sum hμBar hx₀ hA hB
  refine mem_presetEpsGeoffrionSet_of_isWeightedEpsMin_sum_erase hs_pos hMTil_pos hmin fun i₀ ↦ ?_
  have hsum_s : ∑ j : ι, s j = (Fintype.card ι : ℝ) + M * ∑ i : ι, (1 - τBar i i) := by
    have herase1 : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, τBar i j = 1 - τBar i i := fun i ↦ by
      linarith [Finset.add_sum_erase Finset.univ (τBar i) (Finset.mem_univ i), (hτBar i).2]
    simp only [s, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, sum_erase_comm (fun j i ↦ τBar i j), herase1]
  have hsum_le : ∑ j : ι, s j ≤ (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) * M := by
    rw [hsum_s]
    have hle1 : ∑ i : ι, (1 - τBar i i) ≤ ∑ _i : ι, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by linarith [(hτBar i).1 i]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle1; nlinarith
  calc ∑ j : ι, s j - s i₀
      ≤ ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) * M) - 1 := by linarith [hs_le i₀]
    _ = ((Fintype.card ι : ℝ) - 1) + (Fintype.card ι : ℝ) * M := by ring
    _ ≤ MTil := hMTil
    _ ≤ MTil * s i₀ := le_mul_of_one_le_right hMTil_pos.le (hs_le i₀)

/-- **Two-objective exactness of the printed bound `(1 + M) * (Fintype.card ι - 1)`**: when
`Fintype.card ι = 2`, Conditions (A) and (B) imply
`x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f ((1 + M) * (Fintype.card ι - 1)) (2 • ε)`. -/
theorem mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum_card_two
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Fintype κ]
    {f : E → ι → ℝ} {g : κ → E → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : E}
    (hcard : Fintype.card ι = 2) (hM : 0 < M) (hx₀ : x₀ ∈ ineqFeasibleSet g)
    (hkkt : ∃ (τBar : ι → ι → ℝ) (μBar : ι → κ → ℝ),
      (∀ i, τBar i ∈ unitSimplex ι) ∧ (∀ i r, 0 ≤ μBar i r) ∧
      (0 : E) ∈ ∑ i : ι, epsGradSubdiff (geoffrionModEps M ε i (τBar i))
        (fun x ↦ geoffrionLagrangian f g M i x (τBar i) (μBar i)) x₀ ∧
      ∀ i, -geoffrionModEps M ε i (τBar i) ≤ ∑ r, μBar i r * g r x₀) :
    x₀ ∈ presetEpsGeoffrionSet (ineqFeasibleSet g) f
      ((1 + M) * ((Fintype.card ι : ℝ) - 1)) (2 • ε) := by
  classical
  obtain ⟨τBar, μBar, hτBar, hμBar, hA, hB⟩ := hkkt
  let s : ι → ℝ := fun j ↦ 1 + M * ∑ i ∈ Finset.univ.erase j, τBar i j
  have hs_le : ∀ j, 1 ≤ s j := fun j ↦
    one_le_one_add_mul_sum_erase hM.le (fun i k ↦ (hτBar i).1 k) j
  have hs_pos : ∀ j, 0 < s j := fun j ↦ zero_lt_one.trans_le (hs_le j)
  have hMTil_eq : (1 + M) * ((Fintype.card ι : ℝ) - 1) = 1 + M := by rw [hcard]; norm_num
  have hMTil_pos : 0 < (1 + M) * ((Fintype.card ι : ℝ) - 1) := by linarith
  have hmin := isWeightedEpsMin_of_epsGradSubdiff_sum hμBar hx₀ hA hB
  refine mem_presetEpsGeoffrionSet_of_isWeightedEpsMin_sum_erase hs_pos hMTil_pos hmin fun i₀ ↦ ?_
  rw [hMTil_eq]
  have herase_card : (Finset.univ.erase i₀).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp herase_card
  have herase_j₀ : Finset.univ.erase j₀ = {i₀} := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk; rw [Finset.mem_singleton]; by_contra hki₀
      have hk_er : k ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hki₀, Finset.mem_univ k⟩
      rw [hj₀_eq, Finset.mem_singleton] at hk_er; exact (Finset.mem_erase.mp hk).1 hk_er
    · rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, hcard]
  have hsum_erase : ∑ j : ι, s j - s i₀ = s j₀ := by
    have hsplit := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i₀)
    rw [hj₀_eq, Finset.sum_singleton] at hsplit; linarith
  have hsj₀_le : s j₀ ≤ 1 + M := by
    dsimp only [s]; rw [herase_j₀, Finset.sum_singleton]
    nlinarith [apply_le_one_of_mem_unitSimplex (hτBar i₀) j₀]
  calc ∑ j : ι, s j - s i₀
      = s j₀ := hsum_erase
    _ ≤ 1 + M := hsj₀_le
    _ ≤ (1 + M) * s i₀ := le_mul_of_one_le_right (by linarith) (hs_le i₀)

/-- **Counterexample to the printed sufficiency bound `(1 + M) * (m - 1)` for `m = 3` and sharpness
of `(m - 1) + m * M`**: on `E = EuclideanSpace ℝ (Fin 3)` with three linear convex objectives
`f x = x.ofLp`, one linear convex constraint `g₀ x = -(x₀ + 5 x₁ + 3 x₂)` satisfying Slater's
constraint qualification, `M = 2 > 0`, `ε = 0`, and `x₀ = 0 ∈ ineqFeasibleSet g`, there exist
`τBar : Fin 3 → Fin 3 → ℝ` (`∀ i, τBar i ∈ unitSimplex (Fin 3)`) and `μBar : Fin 3 → Fin 1 → ℝ`
(`∀ i r, 0 ≤ μBar i r`) satisfying Conditions (A) and (B), yet for every `MTil < 8` (in particular
for `MTil = (1 + M) * (Fintype.card (Fin 3) - 1) = 6`),
`x₀ ∉ presetEpsGeoffrionSet (ineqFeasibleSet g) f MTil (2 • ε)`. -/
theorem not_theorem_4_8_converse_printed_bound_fin3 :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ) (M : ℝ) (ε : Fin 3 → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 3)) (τBar : Fin 3 → Fin 3 → ℝ) (μBar : Fin 3 → Fin 1 → ℝ),
      (∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i)) ∧ (∀ r, ConvexOn ℝ Set.univ (g r)) ∧
      (∃ xHat ∈ ineqFeasibleSet g, ∀ r, g r xHat < 0) ∧ 0 < M ∧ 0 ≤ ε ∧ x₀ ∈ ineqFeasibleSet g ∧
      (∀ i, τBar i ∈ unitSimplex (Fin 3)) ∧ (∀ i r, 0 ≤ μBar i r) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ ∑ i : Fin 3,
        epsGradSubdiff (geoffrionModEps M ε i (τBar i))
          (fun x ↦ geoffrionLagrangian f g M i x (τBar i) (μBar i)) x₀ ∧
      (∀ i, -geoffrionModEps M ε i (τBar i) ≤ ∑ r, μBar i r * g r x₀) ∧
      (∀ MTil < 8, x₀ ∉ presetEpsGeoffrionSet (ineqFeasibleSet g) f MTil (2 • ε)) ∧
      x₀ ∉ presetEpsGeoffrionSet (ineqFeasibleSet g) f
        ((1 + M) * ((Fintype.card (Fin 3) : ℝ) - 1)) (2 • ε) := by
  let f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun x j ↦ x.ofLp j
  let g : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ x ↦
    -(x.ofLp 0 + 5 * x.ofLp 1 + 3 * x.ofLp 2)
  let τBar : Fin 3 → Fin 3 → ℝ := fun i ↦
    match i with | 0 => ![0, 1, 0] | 1 => ![0, 0, 1] | 2 => ![0, 1, 0]
  let μBar : Fin 3 → Fin 1 → ℝ := fun i ↦ match i with | 0 => ![1] | 1 => ![0] | 2 => ![0]
  have hg_conv : ∀ r : Fin 1, ConvexOn ℝ Set.univ (g r) := fun _ ↦
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [g, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith⟩
  have hSlater : ∃ xHat ∈ ineqFeasibleSet g, ∀ r, g r xHat < 0 :=
    ⟨WithLp.toLp 2 ![1, 1, 1], fun r ↦ by fin_cases r; simp [g]; norm_num,
      fun r ↦ by fin_cases r; simp [g]; norm_num⟩
  have hx0_feas : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ineqFeasibleSet g := fun _ ↦ by simp [g]
  have hτBar_mem : ∀ i, τBar i ∈ unitSimplex (Fin 3) := fun i ↦ by
    fin_cases i <;>
      refine ⟨fun j ↦ by fin_cases j <;> norm_num [τBar], by simp [Fin.sum_univ_three, τBar]⟩
  have hμBar_nn : ∀ i r, 0 ≤ μBar i r := fun i r ↦ by
    fin_cases i <;> fin_cases r <;> norm_num [μBar]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    match i with
    | 0 => WithLp.toLp 2 ![0, -3, -3]
    | 1 => WithLp.toLp 2 ![0, 1, 2]
    | 2 => WithLp.toLp 2 ![0, 2, 1]
  have her0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have her1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have her2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  have hv_mem : ∀ i : Fin 3, v i ∈ epsGradSubdiff (geoffrionModEps 2 0 i (τBar i))
      (fun x ↦ geoffrionLagrangian f g 2 i x (τBar i) (μBar i)) 0 := fun i y ↦ by
    simp only [geoffrionModEps_zero, sub_zero, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [geoffrionLagrangian_apply, her0, her1, her2, f, g, τBar, μBar, v] <;>
      linarith
  have hv_sum : ∑ i : Fin 3, v i = 0 := by
    ext j; simp only [Fin.sum_univ_three, WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply,
      Pi.zero_apply]
    fin_cases j <;> simp [v] <;> norm_num
  have hA : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ∑ i : Fin 3,
      epsGradSubdiff (geoffrionModEps 2 0 i (τBar i))
        (fun x ↦ geoffrionLagrangian f g 2 i x (τBar i) (μBar i)) 0 :=
    (Set.mem_fintype_sum _ _).mpr ⟨v, hv_mem, hv_sum⟩
  have hB : ∀ i : Fin 3, -geoffrionModEps 2 0 i (τBar i) ≤ ∑ r, μBar i r * g r 0 := fun _ ↦ by
    simp [g]
  have hnot_lt8 : ∀ MTil < 8,
      (0 : EuclideanSpace ℝ (Fin 3)) ∉
        presetEpsGeoffrionSet (ineqFeasibleSet g) f MTil (2 • 0) := fun MTil hMTil hx ↦ by
    rw [smul_zero, mem_presetEpsGeoffrionSet_iff, isPresetEpsGeoffrionProper_iff_mem_and_mul] at hx
    obtain ⟨-, -, hbound⟩ := hx
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-8, 1, 1]
    have hx_feas : x ∈ ineqFeasibleSet g := fun _ ↦ by simp [g, x]; norm_num
    obtain ⟨j, hj, hle⟩ := hbound x hx_feas 0 (by simp [f, x])
    fin_cases j <;> simp [f, x] at hj hle <;> linarith
  refine ⟨f, g, 2, 0, 0, τBar, μBar, convexOn_coord_euclidean, hg_conv, hSlater, by norm_num,
    le_rfl, hx0_feas, hτBar_mem, hμBar_nn, hA, hB, hnot_lt8, hnot_lt8 _ (by norm_num)⟩

end LagrangianSaddleAndSubdiff

end Papers.arxiv_1909_00714

end
