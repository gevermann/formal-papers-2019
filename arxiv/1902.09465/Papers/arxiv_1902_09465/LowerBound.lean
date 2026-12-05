module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel LeJeune, Richard G. Baraniuk,
   Reinhard Heckel, "Adaptive Estimation for Approximate k-Nearest-Neighbor Computations",
   arXiv:1902.09465, https://arxiv.org/abs/1902.09465. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1902_09465.BanditKL
public import Papers.arxiv_1902_09465.BinaryKLBounds
public import Papers.arxiv_1902_09465.Concentration
public import Papers.arxiv_1902_09465.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Necessary Sample Complexity, LP Analysis, and Repaired Theorem 2

This module analyzes Theorem 2 (`thm:necessity`, `main.tex:516-529`) and its Section 7 /
Appendix B proof (`main.tex:689-845, 1131-1158`) in LeJeune, Baraniuk, and Heckel
(`arXiv:1902.09465`).

Specifically, we prove under standard Lean axioms:

1. **Binary-half dataset bandit model** (`datasetBandit`): uniform coordinate sampling on a
   `{-1/2, 1/2}^m` dataset yields exact `bernoulliMeasure (datasetDist x X i)` arm distributions,
   and arbitrary integer-count distance profiles are realized in `{-1/2, 1/2}^{r * m}`.
2. **LP counterexample (`lp_minimization_counterexample`)**: the linear-program claim in
   Section 7 (`main.tex:827-836`) and Appendix B (`main.tex:1145`) is false for every `h ≥ 1`:
   setting `e_ℓ = C / ((h + 1) * kl_ℓ)` across `S_2` is feasible and strictly smaller than the
   claimed minimum `∑_{ℓ ≥ k+1+h} C / kl_ℓ` (e.g. `2 < 3` at `n = 6, k = 2, h = 1`).
3. **Sharp repaired LP lower bound (`lp_minimization_repaired_lower_bound`)**: every feasible
   solution satisfies `(C / (h + 1)) * ∑_{j ∈ S_big} (w j)⁻¹ ≤ ∑_{i ∈ S} e i`, which is exact
   at `h = 0`.
4. **Repaired Theorem 2 (`theorem_necessity_repaired`)** and **Exact `h = 0` Theorem 2
   (`theorem_necessity_exact`)**: for any algorithm that is `(h, δ)`-correct on all `{-1/2, 1/2}^m`
   datasets with unique `k`-NNs (`δ ∈ (0, 0.14]`, `h < k`, `k + h < n`),
   `(1 / (h + 1)) * N_low(x, X, h) ≤ 𝔼[ξ]` (and literally `N_low(x, X, 0) ≤ 𝔼[ξ]` at `h = 0`).

A full counterexample refuting the literal unscaled `h ≥ 1` statement of Theorem 2 is constructed
in `Papers.arxiv_1902_09465.Counterexample`.

## Main definitions

* `Papers.arxiv_1902_09465.datasetBandit`: coordinate-sampling `n`-arm bandit law induced by
  `(x, X)`.
* `Papers.arxiv_1902_09465.IsValidBinaryHalfApproxKNNAlg`: universal `(h, δ)`-correctness across
  all finite-dimensional `{-1/2, 1/2}^m` datasets with unique `k`-NNs.

## Main results

* `Papers.arxiv_1902_09465.lp_minimization_counterexample`: refutation of the Section 7 LP claim
  (`main.tex:827-836`) for `h ≥ 1`.
* `Papers.arxiv_1902_09465.lp_minimization_repaired_lower_bound`: sharp `1 / (h + 1)` LP lower
  bound.
* `Papers.arxiv_1902_09465.theorem_necessity_repaired`: sharp `(1 / (h + 1)) * N_low` lower
  bound for all `0 ≤ h < k`, `k + h < n`, `δ ∈ (0, 0.14]`.
* `Papers.arxiv_1902_09465.theorem_necessity_exact`: exact literal Theorem 2 for `h = 0`.
-/

public section

namespace Papers.arxiv_1902_09465

open Finset MeasureTheory ProbabilityTheory InformationTheory Real Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Binary-Half Dataset Bandit Law and Realizability -/

/-- Arm reward distributions induced by uniform coordinate sampling on dataset `(x, X)`
(`main.tex:313-317, 701-703`). -/
noncomputable def datasetBandit {n m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) : Fin n → Measure ℝ :=
  fun i ↦ (uniformFinMeasure hm).map (coordSqDiff x (X i))

/-- Each arm of `datasetBandit` is a probability measure. -/
instance isProbabilityMeasure_datasetBandit {n m : ℕ} (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin m)) (X : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    IsProbabilityMeasure (datasetBandit hm x X i) := by
  rw [datasetBandit]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- On a binary-half dataset (`x, X_i ∈ {-1/2, 1/2}^m`), each arm of `datasetBandit` has exact law
`bernoulliMeasure (datasetDist x X i)` (`main.tex:702-703`). -/
theorem datasetBandit_eq_bernoulliMeasure {n m : ℕ} (hm : 0 < m)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsBinaryHalf x) (hX : ∀ i, IsBinaryHalf (X i)) (i : Fin n) :
    datasetBandit hm x X i = bernoulliMeasure (datasetDist x X i) := by
  classical
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h01 : ∀ j : Fin m, coordSqDiff x (X i) j = 0 ∨ coordSqDiff x (X i) j = 1 :=
    fun j ↦ coordSqDiff_zero_or_one_of_isBinaryHalf hx (hX i) j
  let s1 : Finset (Fin m) := Finset.univ.filter fun j ↦ coordSqDiff x (X i) j = 1
  let s0 : Finset (Fin m) := Finset.univ.filter fun j ↦ coordSqDiff x (X i) j = 0
  have hd_eq : datasetDist x X i = (s1.card : ℝ) / (m : ℝ) := by
    rw [datasetDist_apply, normalizedSqDist_eq_avg]
    congr 1
    calc ∑ j : Fin m, coordSqDiff x (X i) j
        = ∑ j : Fin m, if coordSqDiff x (X i) j = 1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rcases h01 j with h0 | h1
            · rw [h0]; norm_num
            · rw [h1]; norm_num
      _ = (s1.card : ℝ) := by simp [s1]
  have hs0_card : s0.card = m - s1.card := by
    have hdisj : Disjoint s0 s1 := by
      rw [Finset.disjoint_left]
      intro j h0 h1
      linarith [(mem_filter.mp h0).2, (mem_filter.mp h1).2]
    have hunion : s0 ∪ s1 = Finset.univ := by
      ext j
      simp only [s0, s1, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact h01 j
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hs1_le : s1.card ≤ m := (Finset.card_le_univ s1).trans_eq (Fintype.card_fin m)
  have h1d_eq : 1 - datasetDist x X i = (s0.card : ℝ) / (m : ℝ) := by
    rw [hd_eq, hs0_card, Nat.cast_sub hs1_le, sub_div, div_self hmR.ne']
  refine Measure.ext fun A hA ↦ ?_
  rw [datasetBandit, Measure.map_apply (measurable_of_countable _) hA, bernoulliMeasure_apply _ hA]
  have hpart : coordSqDiff x (X i) ⁻¹' A =
      (if (1 : ℝ) ∈ A then (s1 : Set (Fin m)) else ∅) ∪
      (if (0 : ℝ) ∈ A then (s0 : Set (Fin m)) else ∅) := by
    ext j
    simp only [Set.mem_preimage, Set.mem_union]
    rcases h01 j with h0 | h1
    · have hj0 : j ∈ s0 := mem_filter.mpr ⟨mem_univ j, h0⟩
      have hj1 : j ∉ s1 := fun h ↦ by have := (mem_filter.mp h).2; linarith
      rw [h0]
      split_ifs <;> simp_all
    · have hj1 : j ∈ s1 := mem_filter.mpr ⟨mem_univ j, h1⟩
      have hj0 : j ∉ s0 := fun h ↦ by have := (mem_filter.mp h).2; linarith
      rw [h1]
      split_ifs <;> simp_all
  have hdisj : Disjoint
      (if (1 : ℝ) ∈ A then (s1 : Set (Fin m)) else ∅)
      (if (0 : ℝ) ∈ A then (s0 : Set (Fin m)) else ∅) := by
    rw [Set.disjoint_left]
    intro j h1 h2
    split_ifs at h1 h2
    · linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
    · exact h2
    · exact h1
    · exact h1
  have hm0 : MeasurableSet (if (0 : ℝ) ∈ A then (s0 : Set (Fin m)) else ∅) :=
    MeasurableSpace.measurableSet_top
  rw [hpart, measure_union hdisj hm0]
  have ht1 : uniformFinMeasure hm (if (1 : ℝ) ∈ A then (s1 : Set (Fin m)) else ∅) =
      ENNReal.ofReal (datasetDist x X i) * A.indicator 1 1 := by
    by_cases h1A : (1 : ℝ) ∈ A
    · rw [ite_eq_left h1A, Set.indicator_of_mem h1A, Pi.one_apply, mul_one,
        uniformFinMeasure_apply_finset, hd_eq]
    · rw [ite_eq_right h1A, Set.indicator_of_notMem h1A, mul_zero, measure_empty]
  have ht0 : uniformFinMeasure hm (if (0 : ℝ) ∈ A then (s0 : Set (Fin m)) else ∅) =
      ENNReal.ofReal (1 - datasetDist x X i) * A.indicator 1 0 := by
    by_cases h0A : (0 : ℝ) ∈ A
    · rw [ite_eq_left h0A, Set.indicator_of_mem h0A, Pi.one_apply, mul_one,
        uniformFinMeasure_apply_finset, h1d_eq]
    · rw [ite_eq_right h0A, Set.indicator_of_notMem h0A, mul_zero, measure_empty]
  rw [ht1, ht0]

/-- Realizability of any integer-count distance profile `c : Fin n → ℕ` (`c i ≤ m`) as an explicit
binary-half dataset `(x, X)` in `{-1/2, 1/2}^m`. -/
theorem exists_binaryHalf_dataset_of_counts {n m : ℕ}
    (c : Fin n → ℕ) (hc : ∀ i, c i ≤ m) :
    ∃ (x : EuclideanSpace ℝ (Fin m)) (X : Fin n → EuclideanSpace ℝ (Fin m)),
      IsBinaryHalf x ∧ (∀ i, IsBinaryHalf (X i)) ∧
      (∀ i, datasetDist x X i = (c i : ℝ) / (m : ℝ)) := by
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ) / 2)
  let X : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦
    WithLp.toLp 2 (fun j : Fin m ↦ if j.1 < c i then -((1 : ℝ) / 2) else (1 : ℝ) / 2)
  refine ⟨x, X, ?_, ?_, ?_⟩
  · rw [isBinaryHalf_iff]; intro j; exact Or.inr rfl
  · intro i; rw [isBinaryHalf_iff]; intro j
    dsimp only [X]
    split_ifs with hj
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro i
    rw [datasetDist_apply, normalizedSqDist_eq_avg]
    congr 1
    have hterm : ∀ j : Fin m, coordSqDiff x (X i) j = if j.1 < c i then (1 : ℝ) else 0 := by
      intro j
      rw [coordSqDiff_eq]
      dsimp only [x, X]
      split_ifs <;> norm_num
    simp_rw [hterm, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun j : Fin m ↦ j.1 < c i).card = c i := by
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (c i))))
        (fun j hj ↦ ⟨j.1, (mem_filter.mp hj).2⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_).trans (Fintype.card_fin (c i))
      intro b _
      exact ⟨⟨b.1, b.2.trans_le (hc i)⟩, mem_filter.mpr ⟨mem_univ _, b.2⟩, rfl⟩
    rw [hcard]

/-- Universal `(h, δ)`-correctness across all finite-dimensional `{-1/2, 1/2}^m` datasets with
unique `k`-nearest neighbors (`main.tex:516-520`). -/
def IsValidBinaryHalfApproxKNNAlg {n : ℕ} (A : BanditAlgorithm n)
    (k h : ℕ) (hk : 1 ≤ k) (hkn : k < n) (δ : ℝ) : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m))
    (X : Fin n → EuclideanSpace ℝ (Fin m)),
    IsBinaryHalf x → (∀ i, IsBinaryHalf (X i)) →
    HasUniqueKNN (datasetDist x X) k hk hkn →
    A.IsApproxKNNCorrect (datasetBandit hm x X) (datasetDist x X) k h δ

/-- Characterization of `IsValidBinaryHalfApproxKNNAlg`. -/
theorem isValidBinaryHalfApproxKNNAlg_iff {n : ℕ} (A : BanditAlgorithm n)
    (k h : ℕ) (hk : 1 ≤ k) (hkn : k < n) (δ : ℝ) :
    IsValidBinaryHalfApproxKNNAlg A k h hk hkn δ ↔
      ∀ (m : ℕ) (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m))
        (X : Fin n → EuclideanSpace ℝ (Fin m)),
        IsBinaryHalf x → (∀ i, IsBinaryHalf (X i)) →
        HasUniqueKNN (datasetDist x X) k hk hkn →
        A.IsApproxKNNCorrect (datasetBandit hm x X) (datasetDist x X) k h δ := by
  rw [IsValidBinaryHalfApproxKNNAlg]

/-! ### 2. LP Minimization Counterexample and Sharp `1 / (h + 1)` Repair -/

/-- **Counterexample to the Section 7 LP minimization claim (`main.tex:827-836`, Appendix B
`main.tex:1145`)**: for `n = 6, k = 2, h = 1` (`S_2` of size `4`), unit KL weights `w ≡ 1`,
and `C = 1`, setting `e_ℓ = 1 / 2` for all `ℓ ∈ S_2` satisfies every `(h + 1)`-subset constraint
`∑_{ℓ ∈ M} w_ℓ e_ℓ ≥ 1`, yet achieves objective
`∑_{ℓ ∈ S_2} e_ℓ = 2 < 3 = ∑_{ℓ ≥ k+1+h} C / w_ℓ`. -/
theorem lp_minimization_counterexample :
    ∃ (S : Finset (Fin 6)) (S_big : Finset (Fin 6)) (e : Fin 6 → ℝ),
      S.card = 4 ∧ S_big ⊆ S ∧ S_big.card = 3 ∧
      (∀ i ∈ S, 0 ≤ e i) ∧
      (∀ M ⊆ S, M.card = 2 → (1 : ℝ) ≤ ∑ i ∈ M, e i) ∧
      (∑ i ∈ S, e i) < (S_big.card : ℝ) := by
  let S : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ 2 ≤ i.1
  let S_big : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ 3 ≤ i.1
  let e : Fin 6 → ℝ := fun _ ↦ (1 : ℝ) / 2
  refine ⟨S, S_big, e, by decide, by decide, by decide, fun _ _ ↦ by norm_num [e], ?_, ?_⟩
  · intro M _ hM
    simp [e, hM]
  · have hS : S.card = 4 := by decide
    have hSb : S_big.card = 3 := by decide
    simp only [e, Finset.sum_const, nsmul_eq_mul, hS, hSb]
    norm_num

/-- **Sharp Repaired LP Lower Bound**: if `S = S_small ∪ S_big` (disjoint) with `S_small.card = h`,
positive weights `w` satisfying `w i ≤ w j` for `i ∈ S_small, j ∈ S_big`, nonnegative `e`, and
`C ≤ ∑_{i ∈ M} w i * e i` for every `(h + 1)`-element subset `M ⊆ S`, then
`(C / (h + 1)) * ∑_{j ∈ S_big} (w j)⁻¹ ≤ ∑_{i ∈ S} e i`. At `h = 0` this is exact. -/
theorem lp_minimization_repaired_lower_bound {ι : Type*} [DecidableEq ι]
    {S S_small S_big : Finset ι} {h : ℕ}
    (hpart : S = S_small ∪ S_big) (hdisj : Disjoint S_small S_big)
    (hsmall_card : S_small.card = h)
    {w e : ι → ℝ} (hw_pos : ∀ i ∈ S, 0 < w i) (he_nn : ∀ i ∈ S, 0 ≤ e i)
    (hw_order : ∀ i ∈ S_small, ∀ j ∈ S_big, w i ≤ w j)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hfeas : ∀ M ⊆ S, M.card = h + 1 → C ≤ ∑ i ∈ M, w i * e i) :
    (C / ((h + 1 : ℕ) : ℝ)) * ∑ j ∈ S_big, (w j)⁻¹ ≤ ∑ i ∈ S, e i := by
  classical
  have hh1_pos : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by positivity
  let B : Finset ι := S.filter fun i ↦ w i * e i < C / ((h + 1 : ℕ) : ℝ)
  have hB_sub : B ⊆ S := Finset.filter_subset _ S
  have hB_card : B.card ≤ h := by
    by_contra hgt
    push Not at hgt
    obtain ⟨M, hMB, hMcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    have hlt : ∑ i ∈ M, w i * e i < ∑ _i ∈ M, (C / ((h + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun i hi ↦ ?_
      exact (mem_filter.mp (hMB hi)).2
    rw [Finset.sum_const, hMcard, nsmul_eq_mul, mul_div_cancel₀ _ hh1_pos.ne'] at hlt
    linarith [hfeas M (hMB.trans hB_sub) hMcard]
  have hsum_inv : ∑ j ∈ S_big, (w j)⁻¹ ≤ ∑ i ∈ S \ B, (w i)⁻¹ := by
    have hSbig_split : S_big = (S_big \ B) ∪ (S_big ∩ B) := by
      ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have hSB_split : S \ B = (S_big \ B) ∪ (S_small \ B) := by
      ext x; rw [hpart]; simp only [mem_sdiff, mem_union]; tauto
    have hd1 : Disjoint (S_big \ B) (S_big ∩ B) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    have hd2 : Disjoint (S_big \ B) (S_small \ B) :=
      Disjoint.mono sdiff_subset sdiff_subset hdisj.symm
    rw [hSbig_split, Finset.sum_union hd1, hSB_split, Finset.sum_union hd2]
    refine add_le_add le_rfl ?_
    by_cases hne : (S_big ∩ B).Nonempty
    · have hcard_le : (S_big ∩ B).card ≤ (S_small \ B).card := by
        have hB_eq : B = (S_small ∩ B) ∪ (S_big ∩ B) := by
          ext x
          simp only [mem_union, mem_inter]
          constructor
          · intro hx
            have hxS := hB_sub hx
            rw [hpart, mem_union] at hxS
            rcases hxS with h1 | h2
            · exact Or.inl ⟨h1, hx⟩
            · exact Or.inr ⟨h2, hx⟩
          · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
        have hdB : Disjoint (S_small ∩ B) (S_big ∩ B) :=
          Disjoint.mono inter_subset_left inter_subset_left hdisj
        have hB_sum : (S_small ∩ B).card + (S_big ∩ B).card ≤ h := by
          rw [← Finset.card_union_of_disjoint hdB, ← hB_eq]; exact hB_card
        have hSm_sum : (S_small ∩ B).card + (S_small \ B).card = h := by
          rw [← hsmall_card, add_comm]
          exact Finset.card_sdiff_add_card_inter S_small B
        omega
      let f : ι → ℝ := fun x ↦ (w x)⁻¹
      obtain ⟨j0, hj0, hj0_max⟩ := Finset.exists_max_image (S_big ∩ B) f hne
      have hj0_big : j0 ∈ S_big := (mem_inter.mp hj0).1
      have hj0_S : j0 ∈ S := hpart ▸ mem_union_right _ hj0_big
      have hM_nn : 0 ≤ f j0 := inv_nonneg.mpr (hw_pos j0 hj0_S).le
      calc ∑ j ∈ S_big ∩ B, (w j)⁻¹
          ≤ ∑ _j ∈ S_big ∩ B, f j0 := Finset.sum_le_sum fun j hj ↦ hj0_max j hj
        _ = ((S_big ∩ B).card : ℝ) * f j0 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((S_small \ B).card : ℝ) * f j0 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hM_nn
        _ = ∑ _i ∈ S_small \ B, f j0 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S_small \ B, (w i)⁻¹ := Finset.sum_le_sum fun i hi ↦ by
            have hi_small : i ∈ S_small := (mem_sdiff.mp hi).1
            have hi_S : i ∈ S := hpart ▸ mem_union_left _ hi_small
            exact inv_anti₀ (hw_pos i hi_S) (hw_order i hi_small j0 hj0_big)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun i hi ↦
        inv_nonneg.mpr (hw_pos i (hpart ▸ mem_union_left _ (mem_sdiff.mp hi).1)).le
  calc (C / ((h + 1 : ℕ) : ℝ)) * ∑ j ∈ S_big, (w j)⁻¹
      ≤ (C / ((h + 1 : ℕ) : ℝ)) * ∑ i ∈ S \ B, (w i)⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_inv (div_nonneg hC_nn hh1_pos.le)
    _ = ∑ i ∈ S \ B, (C / ((h + 1 : ℕ) : ℝ)) * (w i)⁻¹ := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ S \ B, e i := Finset.sum_le_sum fun i hi ↦ by
        have hiS : i ∈ S := (mem_sdiff.mp hi).1
        have hinB : i ∉ B := (mem_sdiff.mp hi).2
        have hge : C / ((h + 1 : ℕ) : ℝ) ≤ w i * e i := by
          by_contra hlt
          push Not at hlt
          exact hinB (mem_filter.mpr ⟨hiS, hlt⟩)
        rw [← div_eq_mul_inv, div_le_iff₀ (hw_pos i hiS)]
        linarith
    _ ≤ ∑ i ∈ S, e i := Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ ↦ he_nn i hi)

/-! ### 3. Perturbation, Cardinality, and Change-of-Measure Helpers -/

private theorem card_rank_interval {n : ℕ} (d : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦
      a ≤ ((Tuple.sort d).symm i).1 ∧ ((Tuple.sort d).symm i).1 < b).card = b - a := by
  have heq : (Finset.univ.filter fun i : Fin n ↦
      a ≤ ((Tuple.sort d).symm i).1 ∧ ((Tuple.sort d).symm i).1 < b) =
      (Finset.univ.filter fun r : Fin n ↦ a ≤ r.1 ∧ r.1 < b).image (Tuple.sort d) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h ↦ ⟨(Tuple.sort d).symm i, h, by simp⟩,
      by rintro ⟨r, hr, rfl⟩; simpa using hr⟩
  rw [heq, Finset.card_image_of_injective _ (Tuple.sort d).injective]
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (b - a))))
    (fun r hr ↦ ⟨r.1 - a, by have := (mem_filter.mp hr).2; omega⟩) (fun _ _ ↦ mem_univ _)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ by
      have h1 := (mem_filter.mp hr₁).2
      have h2 := (mem_filter.mp hr₂).2
      have hv := Fin.mk.inj heq
      exact Fin.ext (by omega))
    (fun j _ ↦ ⟨⟨a + j.1, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩)).trans (Fintype.card_fin (b - a))

private theorem card_rank_lt {n : ℕ} (d : Fin n → ℝ) {b : ℕ} (hbn : b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort d).symm i).1 < b).card = b := by
  have heq : (Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort d).symm i).1 < b) =
      Finset.univ.filter fun i : Fin n ↦
        0 ≤ ((Tuple.sort d).symm i).1 ∧ ((Tuple.sort d).symm i).1 < b := by
    ext i; simp
  rw [heq, card_rank_interval d (Nat.zero_le b) hbn, Nat.sub_zero]

private theorem disjoint_approxKNN_events {n k h : ℕ} {S₁ S₁' : Finset (Fin n)}
    (hunion : k + h + 1 ≤ (S₁ ∪ S₁').card) :
    Disjoint
      {S : Finset (Fin n) | S.card = k + h ∧ S₁ ⊆ S}
      {S : Finset (Fin n) | S.card = k + h ∧ S₁' ⊆ S} := by
  rw [Set.disjoint_left]
  rintro S ⟨hcard, h1⟩ ⟨_, h2⟩
  have hle := Finset.card_le_card (Finset.union_subset h1 h2)
  omega

private theorem hasUniqueKNN_and_canonical_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {d : Fin n → ℝ} {S₁ : Finset (Fin n)} (hcard : S₁.card = k)
    (hsep : ∀ i ∈ S₁, ∀ j ∉ S₁, d i < d j) :
    HasUniqueKNN d k hk hkn ∧ canonicalKNNSet d k = S₁ := by
  have hrank_lt : ∀ i ∈ S₁, ((Tuple.sort d).symm i).1 < k := by
    intro i hi
    by_contra hge
    push Not at hge
    have hex : ∃ j ∉ S₁, ((Tuple.sort d).symm j).1 < k := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ.filter fun j : Fin n ↦ ((Tuple.sort d).symm j).1 < k) ⊆
          S₁.erase i := by
        intro j hj
        rw [mem_erase]
        have hj_lt := (mem_filter.mp hj).2
        refine ⟨fun hji ↦ by rw [hji] at hj_lt; omega, ?_⟩
        by_contra hjS
        have := hall j hjS
        omega
      have hle := Finset.card_le_card hsub
      rw [card_rank_lt d hkn.le, Finset.card_erase_of_mem hi, hcard] at hle
      omega
    obtain ⟨j, hjS, hj_lt⟩ := hex
    have hle : (Tuple.sort d).symm j ≤ (Tuple.sort d).symm i := Fin.le_def.mpr (by omega)
    have hm := monotone_sortedDist d hle
    rw [sortedDist_apply, sortedDist_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hm
    linarith [hsep i hi j hjS]
  have hcanon : canonicalKNNSet d k = S₁ := by
    refine (Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_)
      (by rw [canonicalKNNSet_card d hkn.le, hcard])).symm
    rw [mem_canonicalKNNSet_iff]
    exact hrank_lt i hi
  have huniq : HasUniqueKNN d k hk hkn := by
    rw [hasUniqueKNN_iff, sortedDist_apply, sortedDist_apply]
    have h1 : Tuple.sort d ⟨k - 1, by omega⟩ ∈ canonicalKNNSet d k := by
      rw [mem_canonicalKNNSet_iff]; simp; omega
    have h2 : Tuple.sort d ⟨k, hkn⟩ ∉ canonicalKNNSet d k := by
      rw [mem_canonicalKNNSet_iff]; simp
    rw [hcanon] at h1 h2
    exact hsep _ h1 _ h2
  exact ⟨huniq, hcanon⟩

private theorem exists_counts_of_binaryHalf {n m : ℕ}
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsBinaryHalf x) (hX : ∀ i, IsBinaryHalf (X i)) :
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ m) ∧ (∀ i, datasetDist x X i = (c i : ℝ) / (m : ℝ)) := by
  let c : Fin n → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin m ↦ coordSqDiff x (X i) j = 1).card
  refine ⟨c, fun i ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin m), fun i ↦ ?_⟩
  rw [datasetDist_apply, normalizedSqDist_eq_avg]
  congr 1
  have h01 := fun j ↦ coordSqDiff_zero_or_one_of_isBinaryHalf hx (hX i) j
  calc ∑ j : Fin m, coordSqDiff x (X i) j
      = ∑ j : Fin m, if coordSqDiff x (X i) j = 1 then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases h01 j with h0 | h1
          · rw [h0]; norm_num
          · rw [h1]; norm_num
    _ = (c i : ℝ) := by simp [c]

/-- Continuous limit helper for perturbed binary KL sums as dimension multiplier `r → ∞`. -/
private theorem limit_kl_perturbation {n m : ℕ} {M T : Finset (Fin n)}
    {d e : Fin n → ℝ} {p C s₁ s₂ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hm : 0 < m)
    (hbound : ∀ᶠ r : ℕ in Filter.atTop,
      C ≤ (∑ i ∈ M, e i * binaryKL (d i) (p + s₁ / ((r * m : ℕ) : ℝ))) +
          (∑ j ∈ T, e j * binaryKL p (p + s₂ / ((r * m : ℕ) : ℝ)))) :
    C ≤ ∑ i ∈ M, e i * binaryKL (d i) p := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrm : Filter.Tendsto (fun r : ℕ ↦ ((r * m : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : (fun r : ℕ ↦ ((r * m : ℕ) : ℝ)) = fun r : ℕ ↦ (r : ℝ) * (m : ℝ) := by
      funext r; push_cast; rfl
    rw [h1]
    exact Filter.Tendsto.atTop_mul_const hmR tendsto_natCast_atTop_atTop
  have ht1 : Filter.Tendsto (fun r : ℕ ↦ p + s₁ / ((r * m : ℕ) : ℝ)) Filter.atTop (nhds p) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hrm)
  have ht2 : Filter.Tendsto (fun r : ℕ ↦ p + s₂ / ((r * m : ℕ) : ℝ)) Filter.atTop (nhds p) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hrm)
  have hcont_right : ∀ a : ℝ, ContinuousAt (fun q ↦ binaryKL a q) p := by
    intro a
    have hdef : (fun q ↦ binaryKL a q) = fun q ↦
        q * klFun (a / q) + (1 - q) * klFun ((1 - a) / (1 - q)) :=
      funext fun q ↦ binaryKL_def a q
    rw [hdef]
    have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
    exact (continuousAt_id.mul (continuous_klFun.continuousAt.comp
      (continuousAt_const.div continuousAt_id hp0.ne'))).add
      ((continuousAt_const.sub continuousAt_id).mul (continuous_klFun.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1p)))
  have htend_sum : ∀ (S : Finset (Fin n)) (f : Fin n → ℕ → ℝ) (g : Fin n → ℝ),
      (∀ i ∈ S, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) →
      Filter.Tendsto (fun r ↦ ∑ i ∈ S, f i r) Filter.atTop (nhds (∑ i ∈ S, g i)) := by
    intro S f g hfg
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hfg a (mem_insert_self a s)).add
        (ih fun i hi ↦ hfg i (mem_insert_of_mem hi))
  have htend_rhs : Filter.Tendsto
      (fun r : ℕ ↦
        (∑ i ∈ M, e i * binaryKL (d i) (p + s₁ / ((r * m : ℕ) : ℝ))) +
        (∑ j ∈ T, e j * binaryKL p (p + s₂ / ((r * m : ℕ) : ℝ))))
      Filter.atTop (nhds (∑ i ∈ M, e i * binaryKL (d i) p)) := by
    have ha := htend_sum M _ _ fun i _ ↦
      (tendsto_const_nhds (x := e i)).mul ((hcont_right (d i)).tendsto.comp ht1)
    have hb : Filter.Tendsto
        (fun r : ℕ ↦ ∑ j ∈ T, e j * binaryKL p (p + s₂ / ((r * m : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have h0 : ∑ j ∈ T, e j * binaryKL p p = 0 := by simp [binaryKL_self]
      rw [← h0]
      exact htend_sum T _ _ fun j _ ↦
        (tendsto_const_nhds (x := e j)).mul ((hcont_right p).tendsto.comp ht2)
    simpa using ha.add hb
  exact ge_of_tendsto htend_rhs hbound

/-- Change-of-measure lower bound for any alternative binary-half dataset `(x', X')` whose unique
`k`-NN set `S1'` satisfies `k + h + 1 ≤ (S1 ∪ S1').card`. -/
private theorem change_of_measure_perturbed {n m m' k h : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (hk : h < k) (hkhn : k + h < n)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsBinaryHalf x) (hX : ∀ i, IsBinaryHalf (X i))
    (huniq : HasUniqueKNN (datasetDist x X) k (by omega) (by omega))
    {x' : EuclideanSpace ℝ (Fin m')} {X' : Fin n → EuclideanSpace ℝ (Fin m')}
    (hx' : IsBinaryHalf x') (hX' : ∀ i, IsBinaryHalf (X' i))
    (huniq' : HasUniqueKNN (datasetDist x' X') k (by omega) (by omega))
    (hsep_card : k + h + 1 ≤
      (canonicalKNNSet (datasetDist x X) k ∪ canonicalKNNSet (datasetDist x' X') k).card)
    (hd'_open : ∀ i : Fin n, datasetDist x' X' i ≠ datasetDist x X i →
      0 < datasetDist x' X' i ∧ datasetDist x' X' i < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ (7 : ℝ) / 50)
    (A : BanditAlgorithm n)
    (hA : IsValidBinaryHalfApproxKNNAlg A k h (by omega) (by omega) δ)
    (hpull_ne : ∀ i : Fin n, A.expectedPulls (datasetBandit hm x X) i ≠ ⊤) :
    Real.log (1 / (2 * δ)) ≤
      ∑ i : Fin n, (A.expectedPulls (datasetBandit hm x X) i).toReal *
        (if datasetDist x' X' i = datasetDist x X i then 0
         else binaryKL (datasetDist x X i) (datasetDist x' X' i)) := by
  classical
  set ν := datasetBandit hm x X
  set ν' := datasetBandit hm' x' X'
  set d := datasetDist x X
  set d' := datasetDist x' X'
  set e : Fin n → ℝ := fun i ↦ (A.expectedPulls ν i).toReal
  have he_nn : ∀ i : Fin n, 0 ≤ e i := fun _ ↦ ENNReal.toReal_nonneg
  have hd_mem : ∀ i : Fin n, d i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [d]; rw [datasetDist_apply]
    exact normalizedSqDist_mem_Icc hm (isHalfBounded_of_isBinaryHalf hx)
      (isHalfBounded_of_isBinaryHalf (hX i))
  set E : Set (Finset (Fin n)) := {S : Finset (Fin n) | S.card = k + h ∧ canonicalKNNSet d k ⊆ S}
  set E' : Set (Finset (Fin n)) := {S : Finset (Fin n) | S.card = k + h ∧ canonicalKNNSet d' k ⊆ S}
  have hE_prob : ENNReal.ofReal (1 - δ) ≤ A.outputProb ν E := by
    have hcorr := ((A.isApproxKNNCorrect_iff ν d k h δ).mp (hA m hm x X hx hX huniq)).2
    refine hcorr.trans (A.outputProb_mono ν fun S hS ↦ ?_)
    rcases hS with ⟨hcard, Sstar, hSstar, hsub⟩
    rw [eq_canonicalKNNSet_of_hasUniqueKNN huniq hSstar] at hsub
    exact ⟨hcard, hsub⟩
  have hE'_prob : ENNReal.ofReal (1 - δ) ≤ A.outputProb ν' E' := by
    have hcorr' := ((A.isApproxKNNCorrect_iff ν' d' k h δ).mp (hA m' hm' x' X' hx' hX' huniq')).2
    refine hcorr'.trans (A.outputProb_mono ν' fun S hS ↦ ?_)
    rcases hS with ⟨hcard, Sstar, hSstar, hsub⟩
    rw [eq_canonicalKNNSet_of_hasUniqueKNN huniq' hSstar] at hsub
    exact ⟨hcard, hsub⟩
  have hdisjE : Disjoint E E' := disjoint_approxKNN_events hsep_card
  have hsum_le1 : A.outputProb ν' E + A.outputProb ν' E' ≤ 1 :=
    A.outputProb_add_le_one_of_disjoint ν' hdisjE
  have hE_le_δ : A.outputProb ν' E ≤ ENNReal.ofReal δ := by
    have h1 : A.outputProb ν' E + ENNReal.ofReal (1 - δ) ≤ 1 :=
      (add_le_add le_rfl hE'_prob).trans hsum_le1
    have hsub := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h1
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)] at hsub
    have hsimp : (1 : ℝ) - (1 - δ) = δ := by ring
    rwa [hsimp] at hsub
  have hq_le_δ : (A.outputProb ν' E).toReal ≤ δ :=
    (ENNReal.le_ofReal_iff_toReal_le
      (ne_top_of_le_ne_top ENNReal.one_ne_top (A.outputProb_le_one ν' E)) hδ0.le).mp hE_le_δ
  have hp_ge : 1 - δ ≤ (A.outputProb ν E).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (A.outputProb_le_one ν E))).mp hE_prob
  have hp_le1 : (A.outputProb ν E).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using A.outputProb_le_one ν E)
  have hq_lt1 : (A.outputProb ν' E).toReal < 1 := by linarith
  have hkl_sum : ∀ i : Fin n,
      A.expectedPulls ν i * klDiv (ν i) (ν' i) =
        ENNReal.ofReal (e i * (if d' i = d i then 0 else binaryKL (d i) (d' i))) := by
    intro i
    dsimp only [ν, ν', d, d']
    rw [datasetBandit_eq_bernoulliMeasure hm hx hX i,
      datasetBandit_eq_bernoulliMeasure hm' hx' hX' i]
    by_cases heq : datasetDist x' X' i = datasetDist x X i
    · have := isProbabilityMeasure_bernoulliMeasure (hd_mem i)
      rw [ite_eq_left heq, heq, klDiv_self, mul_zero, mul_zero, ENNReal.ofReal_zero]
    · have hopen := hd'_open i heq
      rw [ite_eq_right heq, klDiv_bernoulliMeasure (hd_mem i) hopen.1 hopen.2,
        ← ENNReal.ofReal_toReal (hpull_ne i), ← ENNReal.ofReal_mul (he_nn i)]
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ e i * (if d' i = d i then 0 else binaryKL (d i) (d' i)) := by
    intro i _
    split_ifs with heq
    · simp
    · have hopen := hd'_open i heq
      exact mul_nonneg (he_nn i) (binaryKL_nonneg (hd_mem i) ⟨hopen.1.le, hopen.2.le⟩)
  by_cases hq_pos : 0 < (A.outputProb ν' E).toReal
  · have hlem7 := lemma_changemeasure A ν ν' E hq_pos hq_lt1
    simp_rw [hkl_sum] at hlem7
    rw [← ENNReal.ofReal_sum_of_nonneg hterm_nn] at hlem7
    have hreal := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg hterm_nn)).mp hlem7
    exact (binaryKL_ge_log_inv_two_mul hδ0 hδ14).trans
      ((binaryKL_mono_of_ge_le hδ0 (by linarith) hp_ge hp_le1 hq_pos hq_le_δ).trans hreal)
  · have hq_z : (A.outputProb ν' E).toReal = 0 :=
      le_antisymm (not_lt.mp hq_pos) ENNReal.toReal_nonneg
    have hq_eq0 : A.outputProb ν' E = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hq_z).resolve_right
        (ne_top_of_le_ne_top ENNReal.one_ne_top (A.outputProb_le_one ν' E))
    have hp_pos : 0 < A.outputProb ν E :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by linarith)) hE_prob
    have htop_eq := A.sum_expectedPulls_mul_klDiv_eq_top_of_pos_zero ν ν' E hp_pos hq_eq0
    simp_rw [hkl_sum] at htop_eq
    rw [← ENNReal.ofReal_sum_of_nonneg hterm_nn] at htop_eq
    exact absurd htop_eq ENNReal.ofReal_ne_top

/-! ### 4. Lower Bounds on `S_2` and `S_1`, Repaired Theorem 2, and Exact `h = 0` Theorem 2 -/

/-- Part A (`S_2` lower bound): expected pulls on `S_2 = {i | rank i ≥ k}`. -/
private theorem lower_bound_S2 {n m k h : ℕ} (hm : 0 < m)
    (hk : h < k) (hkhn : k + h < n)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsBinaryHalf x) (hX : ∀ i, IsBinaryHalf (X i))
    (huniq : HasUniqueKNN (datasetDist x X) k (by omega) (by omega))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ (7 : ℝ) / 50)
    (A : BanditAlgorithm n)
    (hA : IsValidBinaryHalfApproxKNNAlg A k h (by omega) (by omega) δ)
    (hpull_ne : ∀ i : Fin n, A.expectedPulls (datasetBandit hm x X) i ≠ ⊤) :
    let d := datasetDist x X
    let ds := sortedDist d
    let dLow := ds ⟨k - h - 1, by omega⟩
    let S2 := Finset.univ.filter fun i : Fin n ↦ k ≤ ((Tuple.sort d).symm i).1
    (Real.log (1 / (2 * δ)) * (dLow * (1 - dLow)) / ((h + 1 : ℕ) : ℝ)) *
      (∑ a ∈ Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1, ((dLow - ds a) ^ 2)⁻¹) ≤
      ∑ i ∈ S2, (A.expectedPulls (datasetBandit hm x X) i).toReal := by
  classical
  intro d ds dLow S2
  set ν := datasetBandit hm x X
  set e : Fin n → ℝ := fun i ↦ (A.expectedPulls ν i).toReal
  have he_nn : ∀ i : Fin n, 0 ≤ e i := fun _ ↦ ENNReal.toReal_nonneg
  have hlog_nn : 0 ≤ Real.log (1 / (2 * δ)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  have hd_mem : ∀ i : Fin n, d i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [d]; rw [datasetDist_apply]
    exact normalizedSqDist_mem_Icc hm (isHalfBounded_of_isBinaryHalf hx)
      (isHalfBounded_of_isBinaryHalf (hX i))
  have hdLow_mem : dLow ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [dLow, ds]; rw [sortedDist_apply]; exact hd_mem _
  by_cases hdLow_open : 0 < dLow ∧ dLow < 1
  · obtain ⟨c, hc_le, hc_eq⟩ := exists_counts_of_binaryHalf hx hX
    set S1 : Finset (Fin n) := canonicalKNNSet d k
    have hS1_card : S1.card = k := canonicalKNNSet_card d (by omega)
    have hS12_disj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [mem_canonicalKNNSet_iff] at h1
      have h2' := (mem_filter.mp h2).2
      omega
    have hS12_part : (Finset.univ : Finset (Fin n)) = S1 ∪ S2 := by
      ext i; simp only [S1, S2, mem_univ, mem_union, mem_canonicalKNNSet_iff, mem_filter, true_and,
        true_iff]; omega
    set S2_small : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n ↦
        k ≤ ((Tuple.sort d).symm i).1 ∧ ((Tuple.sort d).symm i).1 < k + h
    set S2_big : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n ↦ k + h ≤ ((Tuple.sort d).symm i).1
    have hS2_part : S2 = S2_small ∪ S2_big := by
      ext i; simp only [S2, S2_small, S2_big, mem_union, mem_filter, mem_univ, true_and]; omega
    have hS2_disj : Disjoint S2_small S2_big := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [S2_small, S2_big, mem_filter] at h1 h2; omega
    have hS2_small_card : S2_small.card = h := by
      simpa using card_rank_interval d (by omega : k ≤ k + h) hkhn.le
    have huniq_lt : ds ⟨k - 1, by omega⟩ < ds ⟨k, by omega⟩ := by
      rw [hasUniqueKNN_iff] at huniq; exact huniq
    have hdLow_le_dk : dLow ≤ ds ⟨k - 1, by omega⟩ :=
      monotone_sortedDist d (Fin.le_def.mpr (by dsimp; omega))
    have hd_gt_dLow : ∀ i ∈ S2, dLow < d i := by
      intro i hi
      have hle : (⟨k, by omega⟩ : Fin n) ≤ (Tuple.sort d).symm i :=
        Fin.le_def.mpr (mem_filter.mp hi).2
      have hm1 := monotone_sortedDist d hle
      rw [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hm1
      linarith
    let w2 : Fin n → ℝ := fun i ↦ (d i - dLow) ^ 2 / (dLow * (1 - dLow))
    have hw2_pos : ∀ i ∈ S2, 0 < w2 i := fun i hi ↦
      div_pos (sq_pos_of_pos (sub_pos.mpr (hd_gt_dLow i hi)))
        (mul_pos hdLow_open.1 (sub_pos.mpr hdLow_open.2))
    have hw2_ord : ∀ i ∈ S2_small, ∀ j ∈ S2_big, w2 i ≤ w2 j := by
      intro i hi j hj
      have hle_rank : (Tuple.sort d).symm i ≤ (Tuple.sort d).symm j :=
        Fin.le_def.mpr (by have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega)
      have hdi_le_dj : d i ≤ d j := by
        have hm1 := monotone_sortedDist d hle_rank
        rwa [sortedDist_apply, sortedDist_apply, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] at hm1
      have hiS2 : i ∈ S2 := hS2_part ▸ mem_union_left _ hi
      refine div_le_div_of_nonneg_right ?_ (mul_pos hdLow_open.1 (sub_pos.mpr hdLow_open.2)).le
      exact pow_le_pow_left₀ (sub_pos.mpr (hd_gt_dLow i hiS2)).le (by linarith) 2
    have hfeas2 : ∀ M ⊆ S2, M.card = h + 1 →
        Real.log (1 / (2 * δ)) ≤ ∑ i ∈ M, w2 i * e i := by
      intro M hMS2 hMcard
      set cLow : ℕ := c (Tuple.sort d ⟨k - h - 1, by omega⟩)
      have hcLow_eq : dLow = (cLow : ℝ) / (m : ℝ) := by
        dsimp only [dLow, ds, cLow]; rw [sortedDist_apply]; exact hc_eq _
      have hcLow_pos : 1 ≤ cLow := by
        by_contra h0; push Not at h0
        have hcz : cLow = 0 := by omega
        rw [hcz, Nat.cast_zero, zero_div] at hcLow_eq
        linarith [hdLow_open.1]
      have hcLow_lt_m : cLow < m := by
        by_contra hge; push Not at hge
        have hcm : (m : ℝ) ≤ (cLow : ℝ) := by exact_mod_cast hge
        have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have : 1 ≤ dLow := by rw [hcLow_eq, one_le_div hmR]; exact hcm
        linarith [hdLow_open.2]
      let S1_lt : Finset (Fin n) := S1.filter fun i ↦ d i < dLow
      let S1_eq : Finset (Fin n) := S1.filter fun i ↦ d i = dLow
      have hS1_lt_card : S1_lt.card ≤ k - h - 1 := by
        have hsub : S1_lt ⊆ Finset.univ.filter fun i : Fin n ↦
            ((Tuple.sort d).symm i).1 < k - h - 1 := by
          intro i hi
          refine mem_filter.mpr ⟨mem_univ i, ?_⟩
          by_contra hge; push Not at hge
          have hle : (⟨k - h - 1, by omega⟩ : Fin n) ≤ (Tuple.sort d).symm i :=
            Fin.le_def.mpr (by dsimp; omega)
          have hm1 := monotone_sortedDist d hle
          rw [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hm1
          linarith [(mem_filter.mp hi).2]
        exact (Finset.card_le_card hsub).trans_eq (card_rank_lt d (by omega))
      have hS1_le_card : k - h ≤ (S1_lt ∪ S1_eq).card := by
        have hsub : (Finset.univ.filter fun i : Fin n ↦
            ((Tuple.sort d).symm i).1 < k - h) ⊆ S1_lt ∪ S1_eq := by
          intro i hi
          have hi_lt := (mem_filter.mp hi).2
          have hiS1 : i ∈ S1 := (mem_canonicalKNNSet_iff).mpr (by omega)
          have hle : (Tuple.sort d).symm i ≤ ⟨k - h - 1, by omega⟩ :=
            Fin.le_def.mpr (by dsimp; omega)
          have hm1 := monotone_sortedDist d hle
          rw [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hm1
          rcases lt_or_eq_of_le hm1 with hlt | heq
          · exact mem_union_left _ (mem_filter.mpr ⟨hiS1, hlt⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hiS1, heq⟩)
        exact (card_rank_lt d (b := k - h) (by omega)) ▸ Finset.card_le_card hsub
      have hS1_disj : Disjoint S1_lt S1_eq := by
        rw [Finset.disjoint_left]; intro i h1 h2
        linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
      rw [Finset.card_union_of_disjoint hS1_disj] at hS1_le_card
      obtain ⟨T_tie, hT_sub, hT_card⟩ :=
        Finset.exists_subset_card_eq (s := S1_eq) (n := (k - h - 1) - S1_lt.card) (by omega)
      have hM_disj_S1 : Disjoint M S1 := Disjoint.mono_left hMS2 hS12_disj.symm
      have hdisj_MT : Disjoint M T_tie :=
        Disjoint.mono_right (hT_sub.trans (Finset.filter_subset _ S1)) hM_disj_S1
      have hbound_ev : ∀ᶠ r : ℕ in Filter.atTop,
          Real.log (1 / (2 * δ)) ≤
            (∑ i ∈ M, e i * binaryKL (d i) (dLow + (-1 : ℝ) / ((r * m : ℕ) : ℝ))) +
            (∑ j ∈ T_tie, e j * binaryKL dLow (dLow + (-1 : ℝ) / ((r * m : ℕ) : ℝ))) := by
        rw [Filter.eventually_atTop]
        refine ⟨2, fun r hr ↦ ?_⟩
        have hr_pos : 0 < r := by omega
        have hm'_pos : 0 < r * m := Nat.mul_pos hr_pos hm
        have hm'R : (0 : ℝ) < ((r * m : ℕ) : ℝ) := Nat.cast_pos.mpr hm'_pos
        let c' : Fin n → ℕ := fun i ↦ if i ∈ M ∪ T_tie then r * cLow - 1 else r * c i
        have hc'_le : ∀ i, c' i ≤ r * m := fun i ↦ by
          dsimp only [c']
          split_ifs
          · have : r * cLow ≤ r * m := Nat.mul_le_mul_left r hcLow_lt_m.le
            omega
          · exact Nat.mul_le_mul_left r (hc_le i)
        obtain ⟨x', X', hx', hX', hd'_eq⟩ := exists_binaryHalf_dataset_of_counts c' hc'_le
        have hd'_val : ∀ i : Fin n,
            datasetDist x' X' i =
              if i ∈ M ∪ T_tie then dLow + (-1 : ℝ) / ((r * m : ℕ) : ℝ) else d i := by
          intro i
          rw [hd'_eq i]
          dsimp only [c']
          have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
          have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          split_ifs with hmem
          · have h1 : 1 ≤ r * cLow := by nlinarith
            rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one, hcLow_eq]
            push_cast; field_simp [hrR, hmR]; ring
          · dsimp only [d]; rw [hc_eq i]
            push_cast; field_simp [hrR, hmR]
        let S1' : Finset (Fin n) := S1_lt ∪ M ∪ T_tie
        have hd_lt_M : Disjoint S1_lt M :=
          Disjoint.mono_left (Finset.filter_subset _ S1) hM_disj_S1.symm
        have hd_ltM_T : Disjoint (S1_lt ∪ M) T_tie := by
          rw [Finset.disjoint_union_left]
          exact ⟨Disjoint.mono_right hT_sub hS1_disj, hdisj_MT⟩
        have hS1'_card : S1'.card = k := by
          dsimp only [S1']
          rw [Finset.card_union_of_disjoint hd_ltM_T, Finset.card_union_of_disjoint hd_lt_M,
            hMcard, hT_card]
          omega
        have hsep' : ∀ i ∈ S1', ∀ j ∉ S1', datasetDist x' X' i < datasetDist x' X' j := by
          intro i hi j hj
          have hj_not_MT : j ∉ M ∪ T_tie := fun h ↦ hj (by
            dsimp only [S1']
            rcases mem_union.mp h with hM | hT
            · exact mem_union_left _ (mem_union_right _ hM)
            · exact mem_union_right _ hT)
          have hj_not_lt : j ∉ S1_lt := fun h ↦ hj (mem_union_left _ (mem_union_left _ h))
          have hdj_ge : dLow ≤ d j := by
            by_cases hjS1 : j ∈ S1
            · by_contra hlt; push Not at hlt
              exact hj_not_lt (mem_filter.mpr ⟨hjS1, hlt⟩)
            · have hjS2 : j ∈ S2 := by
                have := Finset.mem_univ j; rw [hS12_part, mem_union] at this
                exact this.resolve_left hjS1
              exact (hd_gt_dLow j hjS2).le
          rw [hd'_val j, ite_eq_right hj_not_MT]
          by_cases hi_MT : i ∈ M ∪ T_tie
          · rw [hd'_val i, ite_eq_left hi_MT]
            have hneg : (-1 : ℝ) / ((r * m : ℕ) : ℝ) < 0 :=
              div_neg_of_neg_of_pos (by norm_num) hm'R
            linarith
          · have hi_lt : i ∈ S1_lt := by
              dsimp only [S1'] at hi
              rw [mem_union, mem_union] at hi
              rcases hi with (h1 | h2) | h3
              · exact h1
              · exact absurd (mem_union_left _ h2) hi_MT
              · exact absurd (mem_union_right _ h3) hi_MT
            rw [hd'_val i, ite_eq_right hi_MT]
            linarith [(mem_filter.mp hi_lt).2]
        obtain ⟨huniq', hcanon'⟩ := hasUniqueKNN_and_canonical_eq (by omega) (by omega)
          hS1'_card hsep'
        have hsep_card : k + h + 1 ≤ (S1 ∪ canonicalKNNSet (datasetDist x' X') k).card := by
          rw [hcanon']
          have hsub : S1 ∪ M ⊆ S1 ∪ S1' :=
            Finset.union_subset_union_right (fun a ha ↦ mem_union_left _ (mem_union_right _ ha))
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hM_disj_S1.symm, hS1_card, hMcard] at hle
          exact hle
        have hd'_open : ∀ i : Fin n, datasetDist x' X' i ≠ d i →
            0 < datasetDist x' X' i ∧ datasetDist x' X' i < 1 := by
          intro i hne
          have hi_MT : i ∈ M ∪ T_tie := by
            by_contra hnot; exact hne (by rw [hd'_val i, ite_eq_right hnot])
          rw [hd'_eq i]; dsimp only [c']; rw [ite_eq_left hi_MT]
          have h1 : 1 ≤ r * cLow - 1 := by
            have h2 : 2 ≤ r * cLow := by nlinarith
            omega
          have h2 : r * cLow - 1 < r * m := by
            have : r * cLow < r * m := Nat.mul_lt_mul_of_pos_left hcLow_lt_m hr_pos
            omega
          exact ⟨div_pos (by exact_mod_cast h1) hm'R,
            (div_lt_one hm'R).mpr (by exact_mod_cast h2)⟩
        have hkl := change_of_measure_perturbed hm hm'_pos hk hkhn hx hX huniq hx' hX' huniq'
          hsep_card hd'_open hδ0 hδ14 A hA hpull_ne
        refine hkl.trans (le_of_eq ?_)
        have hsplit : (Finset.univ : Finset (Fin n)) =
            (M ∪ T_tie) ∪ (Finset.univ \ (M ∪ T_tie)) := by
          ext i; simp only [mem_univ, mem_union, mem_sdiff, true_and, true_iff]; tauto
        have hsum_zero : ∑ i ∈ (Finset.univ \ (M ∪ T_tie)),
            e i * (if datasetDist x' X' i = d i then 0
              else binaryKL (d i) (datasetDist x' X' i)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hin : i ∉ M ∪ T_tie := (mem_sdiff.mp hi).2
          rw [hd'_val i, ite_eq_right hin, ite_eq_left rfl, mul_zero]
        change ∑ i : Fin n, e i * (if datasetDist x' X' i = d i then 0
          else binaryKL (d i) (datasetDist x' X' i)) = _
        rw [hsplit, Finset.sum_union disjoint_sdiff_self_right, hsum_zero, add_zero,
          Finset.sum_union hdisj_MT]
        have hneg : (-1 : ℝ) / ((r * m : ℕ) : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hm'R
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hd'_val i, ite_eq_left (mem_union_left _ hi),
            ite_eq_right (by linarith [hd_gt_dLow i (hMS2 hi)])]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hdj : d j = dLow := (mem_filter.mp (hT_sub hj)).2
          rw [hd'_val j, ite_eq_left (mem_union_right _ hj), ite_eq_right (by linarith), hdj]
      have hlim := limit_kl_perturbation hdLow_open.1 hdLow_open.2 hm hbound_ev
      refine hlim.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [mul_comm (w2 i) (e i)]
      exact mul_le_mul_of_nonneg_left
        (binaryKL_le_sq_div_var (hd_mem i) hdLow_open.1 hdLow_open.2) (he_nn i)
    have hlp := lp_minimization_repaired_lower_bound hS2_part hS2_disj hS2_small_card
      hw2_pos (fun i _ ↦ he_nn i) hw2_ord hlog_nn hfeas2
    have hsum_eq : (Real.log (1 / (2 * δ)) / ((h + 1 : ℕ) : ℝ)) * ∑ j ∈ S2_big, (w2 j)⁻¹ =
        (Real.log (1 / (2 * δ)) * (dLow * (1 - dLow)) / ((h + 1 : ℕ) : ℝ)) *
          (∑ a ∈ Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1, ((dLow - ds a) ^ 2)⁻¹) := by
      have himg : S2_big =
          (Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1).image (Tuple.sort d) := by
        ext i; simp only [S2_big, mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun h ↦ ⟨(Tuple.sort d).symm i, h, by simp⟩,
          by rintro ⟨a, ha, rfl⟩; simpa using ha⟩
      rw [himg, Finset.sum_image (fun _ _ _ _ heq ↦ (Tuple.sort d).injective heq)]
      have hterm : ∀ a : Fin n, (w2 (Tuple.sort d a))⁻¹ =
          (dLow * (1 - dLow)) * ((dLow - ds a) ^ 2)⁻¹ := by
        intro a; dsimp only [w2, ds]; rw [sortedDist_apply, inv_div, div_eq_mul_inv]
        congr 2; ring
      simp_rw [hterm, ← Finset.mul_sum]; ring
    rwa [← hsum_eq]
  · have hz : dLow * (1 - dLow) = 0 := by
      rcases eq_or_lt_of_le hdLow_mem.1 with h0 | hpos
      · rw [← h0, zero_mul]
      · have h1 : dLow = 1 := le_antisymm hdLow_mem.2 (not_lt.mp fun hlt ↦ hdLow_open ⟨hpos, hlt⟩)
        rw [h1]; ring
    rw [hz, mul_zero, zero_div, zero_mul]
    exact Finset.sum_nonneg fun i _ ↦ he_nn i

/-- Part B (`S_1` lower bound): expected pulls on `S_1 = {i | rank i < k}`. -/
private theorem lower_bound_S1 {n m k h : ℕ} (hm : 0 < m)
    (hk : h < k) (hkhn : k + h < n)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsBinaryHalf x) (hX : ∀ i, IsBinaryHalf (X i))
    (huniq : HasUniqueKNN (datasetDist x X) k (by omega) (by omega))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ (7 : ℝ) / 50)
    (A : BanditAlgorithm n)
    (hA : IsValidBinaryHalfApproxKNNAlg A k h (by omega) (by omega) δ)
    (hpull_ne : ∀ i : Fin n, A.expectedPulls (datasetBandit hm x X) i ≠ ⊤) :
    let d := datasetDist x X
    let ds := sortedDist d
    let dHigh := ds ⟨k + h, hkhn⟩
    let S1 := canonicalKNNSet d k
    (Real.log (1 / (2 * δ)) * (dHigh * (1 - dHigh)) / ((h + 1 : ℕ) : ℝ)) *
      (∑ a ∈ Finset.univ.filter fun a : Fin n ↦ a.1 < k - h, ((ds a - dHigh) ^ 2)⁻¹) ≤
      ∑ i ∈ S1, (A.expectedPulls (datasetBandit hm x X) i).toReal := by
  classical
  intro d ds dHigh S1
  set ν := datasetBandit hm x X
  set e : Fin n → ℝ := fun i ↦ (A.expectedPulls ν i).toReal
  have he_nn : ∀ i : Fin n, 0 ≤ e i := fun _ ↦ ENNReal.toReal_nonneg
  have hlog_nn : 0 ≤ Real.log (1 / (2 * δ)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  have hd_mem : ∀ i : Fin n, d i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [d]; rw [datasetDist_apply]
    exact normalizedSqDist_mem_Icc hm (isHalfBounded_of_isBinaryHalf hx)
      (isHalfBounded_of_isBinaryHalf (hX i))
  have hdHigh_mem : dHigh ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [dHigh, ds]; rw [sortedDist_apply]; exact hd_mem _
  by_cases hdHigh_open : 0 < dHigh ∧ dHigh < 1
  · obtain ⟨c, hc_le, hc_eq⟩ := exists_counts_of_binaryHalf hx hX
    set S2 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k ≤ ((Tuple.sort d).symm i).1
    have hS1_card : S1.card = k := canonicalKNNSet_card d (by omega)
    have hS12_disj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [mem_canonicalKNNSet_iff] at h1
      have h2' := (mem_filter.mp h2).2
      omega
    have hS12_part : (Finset.univ : Finset (Fin n)) = S1 ∪ S2 := by
      ext i; simp only [S1, S2, mem_univ, mem_union, mem_canonicalKNNSet_iff, mem_filter, true_and,
        true_iff]; omega
    set S1_small : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n ↦
        k - h ≤ ((Tuple.sort d).symm i).1 ∧ ((Tuple.sort d).symm i).1 < k
    set S1_big : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort d).symm i).1 < k - h
    have hS1_part : S1 = S1_small ∪ S1_big := by
      ext i; simp only [S1, S1_small, S1_big, mem_union, mem_canonicalKNNSet_iff, mem_filter,
        mem_univ, true_and]; omega
    have hS1_disj : Disjoint S1_small S1_big := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [S1_small, S1_big, mem_filter] at h1 h2; omega
    have hS1_small_card : S1_small.card = h := by
      have h1 : S1_small.card = k - (k - h) :=
        card_rank_interval d (by omega : k - h ≤ k) (by omega)
      omega
    have huniq_lt : ds ⟨k - 1, by omega⟩ < ds ⟨k, by omega⟩ := by
      rw [hasUniqueKNN_iff] at huniq; exact huniq
    have hd_lt_dHigh : ∀ i ∈ S1, d i < dHigh := by
      intro i hi
      have hi' : ((Tuple.sort d).symm i).1 < k := mem_canonicalKNNSet_iff.mp hi
      have hm1 := monotone_sortedDist d (Fin.le_def.mpr (by dsimp; omega) :
        (Tuple.sort d).symm i ≤ ⟨k - 1, by omega⟩)
      have hm2 := monotone_sortedDist d (Fin.le_def.mpr (by dsimp; omega) :
        (⟨k, by omega⟩ : Fin n) ≤ ⟨k + h, hkhn⟩)
      rw [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hm1
      linarith
    let w1 : Fin n → ℝ := fun i ↦ (d i - dHigh) ^ 2 / (dHigh * (1 - dHigh))
    have hw1_pos : ∀ i ∈ S1, 0 < w1 i := fun i hi ↦ by
      have hsq : 0 < (d i - dHigh) ^ 2 := by
        have hpos : 0 < dHigh - d i := sub_pos.mpr (hd_lt_dHigh i hi)
        rw [show (d i - dHigh) ^ 2 = (dHigh - d i) ^ 2 by ring]
        exact sq_pos_of_pos hpos
      exact div_pos hsq (mul_pos hdHigh_open.1 (sub_pos.mpr hdHigh_open.2))
    have hw1_ord : ∀ i ∈ S1_small, ∀ j ∈ S1_big, w1 i ≤ w1 j := by
      intro i hi j hj
      have hle_rank : (Tuple.sort d).symm j ≤ (Tuple.sort d).symm i :=
        Fin.le_def.mpr (by have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega)
      have hdj_le_di : d j ≤ d i := by
        have hm1 := monotone_sortedDist d hle_rank
        rwa [sortedDist_apply, sortedDist_apply, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] at hm1
      have hiS1 : i ∈ S1 := hS1_part ▸ mem_union_left _ hi
      refine div_le_div_of_nonneg_right ?_ (mul_pos hdHigh_open.1 (sub_pos.mpr hdHigh_open.2)).le
      rw [show (d i - dHigh) ^ 2 = (dHigh - d i) ^ 2 by ring,
        show (d j - dHigh) ^ 2 = (dHigh - d j) ^ 2 by ring]
      exact pow_le_pow_left₀ (sub_pos.mpr (hd_lt_dHigh i hiS1)).le (by linarith) 2
    have hfeas1 : ∀ M ⊆ S1, M.card = h + 1 →
        Real.log (1 / (2 * δ)) ≤ ∑ i ∈ M, w1 i * e i := by
      intro M hMS1 hMcard
      set cHigh : ℕ := c (Tuple.sort d ⟨k + h, hkhn⟩)
      have hcHigh_eq : dHigh = (cHigh : ℝ) / (m : ℝ) := by
        dsimp only [dHigh, ds, cHigh]; rw [sortedDist_apply]; exact hc_eq _
      have hcHigh_pos : 1 ≤ cHigh := by
        by_contra h0; push Not at h0
        have hcz : cHigh = 0 := by omega
        rw [hcz, Nat.cast_zero, zero_div] at hcHigh_eq
        linarith [hdHigh_open.1]
      have hcHigh_lt_m : cHigh < m := by
        by_contra hge; push Not at hge
        have hcm : (m : ℝ) ≤ (cHigh : ℝ) := by exact_mod_cast hge
        have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have : 1 ≤ dHigh := by rw [hcHigh_eq, one_le_div hmR]; exact hcm
        linarith [hdHigh_open.2]
      let S2_lt : Finset (Fin n) := S2.filter fun i ↦ d i < dHigh
      let S2_eq : Finset (Fin n) := S2.filter fun i ↦ d i = dHigh
      have hS2_lt_card : S2_lt.card ≤ h := by
        have hsub : S2_lt ⊆ Finset.univ.filter fun i : Fin n ↦
            k ≤ ((Tuple.sort d).symm i).1 ∧ ((Tuple.sort d).symm i).1 < k + h := by
          intro i hi
          have hiS2 := (mem_filter.mp hi).1
          refine mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hiS2).2, ?_⟩
          by_contra hge; push Not at hge
          have hle : (⟨k + h, hkhn⟩ : Fin n) ≤ (Tuple.sort d).symm i :=
            Fin.le_def.mpr (by dsimp; omega)
          have hm1 := monotone_sortedDist d hle
          rw [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hm1
          linarith [(mem_filter.mp hi).2]
        have hcard_r := card_rank_interval d (by omega : k ≤ k + h) hkhn.le
        exact (Finset.card_le_card hsub).trans (by omega)
      have hS2_le_card : h + 1 ≤ (S2_lt ∪ S2_eq).card := by
        have hsub : (Finset.univ.filter fun i : Fin n ↦
            k ≤ ((Tuple.sort d).symm i).1 ∧ ((Tuple.sort d).symm i).1 < k + h + 1) ⊆
            S2_lt ∪ S2_eq := by
          intro i hi
          have ⟨hi1, hi2⟩ := (mem_filter.mp hi).2
          have hiS2 : i ∈ S2 := mem_filter.mpr ⟨mem_univ i, hi1⟩
          have hle : (Tuple.sort d).symm i ≤ ⟨k + h, hkhn⟩ :=
            Fin.le_def.mpr (by dsimp; omega)
          have hm1 := monotone_sortedDist d hle
          rw [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hm1
          rcases lt_or_eq_of_le hm1 with hlt | heq
          · exact mem_union_left _ (mem_filter.mpr ⟨hiS2, hlt⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hiS2, heq⟩)
        have hcard_r := card_rank_interval d (by omega : k ≤ k + h + 1) (by omega)
        have hle := Finset.card_le_card hsub
        omega
      have hS2_disj : Disjoint S2_lt S2_eq := by
        rw [Finset.disjoint_left]; intro i h1 h2
        linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
      rw [Finset.card_union_of_disjoint hS2_disj] at hS2_le_card
      obtain ⟨T_tie, hT_sub, hT_card⟩ :=
        Finset.exists_subset_card_eq (s := S2_eq) (n := (h + 1) - S2_lt.card) (by omega)
      have hM_disj_S2 : Disjoint M S2 := Disjoint.mono_left hMS1 hS12_disj
      have hdisj_MT : Disjoint M T_tie :=
        Disjoint.mono_right (hT_sub.trans (Finset.filter_subset _ S2)) hM_disj_S2
      have hbound_ev : ∀ᶠ r : ℕ in Filter.atTop,
          Real.log (1 / (2 * δ)) ≤
            (∑ i ∈ M, e i * binaryKL (d i) (dHigh + (1 : ℝ) / ((r * m : ℕ) : ℝ))) +
            (∑ j ∈ T_tie, e j * binaryKL dHigh (dHigh + (-1 : ℝ) / ((r * m : ℕ) : ℝ))) := by
        rw [Filter.eventually_atTop]
        refine ⟨2, fun r hr ↦ ?_⟩
        have hr_pos : 0 < r := by omega
        have hm'_pos : 0 < r * m := Nat.mul_pos hr_pos hm
        have hm'R : (0 : ℝ) < ((r * m : ℕ) : ℝ) := Nat.cast_pos.mpr hm'_pos
        let c' : Fin n → ℕ := fun i ↦
          if i ∈ M then r * cHigh + 1
          else if i ∈ T_tie then r * cHigh - 1
          else r * c i
        have hc'_le : ∀ i, c' i ≤ r * m := fun i ↦ by
          dsimp only [c']
          split_ifs
          · have : r * cHigh < r * m := Nat.mul_lt_mul_of_pos_left hcHigh_lt_m hr_pos
            omega
          · have : r * cHigh ≤ r * m := Nat.mul_le_mul_left r hcHigh_lt_m.le
            omega
          · exact Nat.mul_le_mul_left r (hc_le i)
        obtain ⟨x', X', hx', hX', hd'_eq⟩ := exists_binaryHalf_dataset_of_counts c' hc'_le
        have hd'_val : ∀ i : Fin n,
            datasetDist x' X' i =
              if i ∈ M then dHigh + (1 : ℝ) / ((r * m : ℕ) : ℝ)
              else if i ∈ T_tie then dHigh + (-1 : ℝ) / ((r * m : ℕ) : ℝ)
              else d i := by
          intro i
          rw [hd'_eq i]; dsimp only [c']
          have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
          have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          split_ifs with hM hT
          · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hcHigh_eq]
            push_cast; field_simp [hrR, hmR]
          · have h1 : 1 ≤ r * cHigh := by nlinarith
            rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one, hcHigh_eq]
            push_cast; field_simp [hrR, hmR]; ring
          · dsimp only [d]; rw [hc_eq i]
            push_cast; field_simp [hrR, hmR]
        let S1' : Finset (Fin n) := (S1 \ M) ∪ S2_lt ∪ T_tie
        have hd1 : Disjoint (S1 \ M) S2_lt :=
          Disjoint.mono sdiff_subset (Finset.filter_subset _ S2) hS12_disj
        have hd2 : Disjoint ((S1 \ M) ∪ S2_lt) T_tie := by
          rw [Finset.disjoint_union_left]
          exact ⟨Disjoint.mono sdiff_subset (hT_sub.trans (Finset.filter_subset _ S2)) hS12_disj,
            Disjoint.mono_right hT_sub hS2_disj⟩
        have hS1'_card : S1'.card = k := by
          dsimp only [S1']
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            Finset.card_sdiff, Finset.inter_eq_left.mpr hMS1, hS1_card, hMcard, hT_card]
          omega
        have hsep' : ∀ i ∈ S1', ∀ j ∉ S1', datasetDist x' X' i < datasetDist x' X' j := by
          intro i hi j hj
          have hpos_eps : (0 : ℝ) < (1 : ℝ) / ((r * m : ℕ) : ℝ) := div_pos one_pos hm'R
          have hneg_eps : (-1 : ℝ) / ((r * m : ℕ) : ℝ) < 0 :=
            div_neg_of_neg_of_pos (by norm_num) hm'R
          have hi_lt : datasetDist x' X' i < dHigh := by
            dsimp only [S1'] at hi
            rw [mem_union, mem_union] at hi
            rcases hi with (h1 | h2) | h3
            · have h1M : i ∉ M := (mem_sdiff.mp h1).2
              have h1T : i ∉ T_tie := fun h ↦
                Finset.disjoint_left.mp hS12_disj (mem_sdiff.mp h1).1
                  ((Finset.filter_subset _ S2) (hT_sub h))
              rw [hd'_val i, ite_eq_right h1M, ite_eq_right h1T]
              exact hd_lt_dHigh i (mem_sdiff.mp h1).1
            · have h2M : i ∉ M :=
                Finset.disjoint_right.mp hM_disj_S2 (Finset.filter_subset _ S2 h2)
              have h2T : i ∉ T_tie :=
                Finset.disjoint_left.mp (Disjoint.mono_right hT_sub hS2_disj) h2
              rw [hd'_val i, ite_eq_right h2M, ite_eq_right h2T]
              exact (mem_filter.mp h2).2
            · have h3M : i ∉ M := Finset.disjoint_right.mp hdisj_MT h3
              rw [hd'_val i, ite_eq_right h3M, ite_eq_left h3]
              linarith
          have hj_ge : dHigh ≤ datasetDist x' X' j := by
            by_cases hjM : j ∈ M
            · rw [hd'_val j, ite_eq_left hjM]; linarith
            · have hjT : j ∉ T_tie := fun h ↦ hj (mem_union_right _ h)
              rw [hd'_val j, ite_eq_right hjM, ite_eq_right hjT]
              have hjS2 : j ∈ S2 := by
                have hnotS1 : j ∉ S1 := fun h ↦
                  hj (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨h, hjM⟩)))
                have := Finset.mem_univ j; rw [hS12_part, mem_union] at this
                exact this.resolve_left hnotS1
              by_contra hlt; push Not at hlt
              exact hj (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hjS2, hlt⟩)))
          linarith
        obtain ⟨huniq', hcanon'⟩ := hasUniqueKNN_and_canonical_eq (by omega) (by omega)
          hS1'_card hsep'
        have hsep_card : k + h + 1 ≤ (S1 ∪ canonicalKNNSet (datasetDist x' X') k).card := by
          rw [hcanon']
          have hsub : S1 ∪ (S2_lt ∪ T_tie) ⊆ S1 ∪ S1' :=
            Finset.union_subset_union_right fun a ha ↦ by
              dsimp only [S1']
              rcases mem_union.mp ha with h1 | h2
              · exact mem_union_left _ (mem_union_right _ h1)
              · exact mem_union_right _ h2
          have hdS1_2 : Disjoint S1 (S2_lt ∪ T_tie) := by
            rw [Finset.disjoint_union_right]
            exact ⟨Disjoint.mono_right (Finset.filter_subset _ S2) hS12_disj,
              Disjoint.mono_right (hT_sub.trans (Finset.filter_subset _ S2)) hS12_disj⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdS1_2,
            Finset.card_union_of_disjoint (Disjoint.mono_right hT_sub hS2_disj),
            hS1_card, hT_card] at hle
          omega
        have hd'_open : ∀ i : Fin n, datasetDist x' X' i ≠ d i →
            0 < datasetDist x' X' i ∧ datasetDist x' X' i < 1 := by
          intro i hne
          rw [hd'_eq i]; dsimp only [c']
          by_cases hiM : i ∈ M
          · rw [ite_eq_left hiM]
            have h1 : 1 ≤ r * cHigh + 1 := by omega
            have h2 : r * cHigh + 1 < r * m := by
              have : r * cHigh + r ≤ r * m := by
                have := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hcHigh_lt_m)
                linarith
              omega
            exact ⟨div_pos (by exact_mod_cast h1) hm'R,
              (div_lt_one hm'R).mpr (by exact_mod_cast h2)⟩
          · by_cases hiT : i ∈ T_tie
            · rw [ite_eq_right hiM, ite_eq_left hiT]
              have h1 : 1 ≤ r * cHigh - 1 := by
                have h2 : 2 ≤ r * cHigh := by nlinarith
                omega
              have h2 : r * cHigh - 1 < r * m := by
                have : r * cHigh < r * m := Nat.mul_lt_mul_of_pos_left hcHigh_lt_m hr_pos
                omega
              exact ⟨div_pos (by exact_mod_cast h1) hm'R,
                (div_lt_one hm'R).mpr (by exact_mod_cast h2)⟩
            · exact absurd (by rw [hd'_val i, ite_eq_right hiM, ite_eq_right hiT]) hne
        have hkl := change_of_measure_perturbed hm hm'_pos hk hkhn hx hX huniq hx' hX' huniq'
          hsep_card hd'_open hδ0 hδ14 A hA hpull_ne
        refine hkl.trans (le_of_eq ?_)
        have hsplit : (Finset.univ : Finset (Fin n)) =
            (M ∪ T_tie) ∪ (Finset.univ \ (M ∪ T_tie)) := by
          ext i; simp only [mem_univ, mem_union, mem_sdiff, true_and, true_iff]; tauto
        have hsum_zero : ∑ i ∈ (Finset.univ \ (M ∪ T_tie)),
            e i * (if datasetDist x' X' i = d i then 0
              else binaryKL (d i) (datasetDist x' X' i)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hin : i ∉ M ∪ T_tie := (mem_sdiff.mp hi).2
          have hM' : i ∉ M := fun h ↦ hin (mem_union_left _ h)
          have hT' : i ∉ T_tie := fun h ↦ hin (mem_union_right _ h)
          rw [hd'_val i, ite_eq_right hM', ite_eq_right hT', ite_eq_left rfl, mul_zero]
        change ∑ i : Fin n, e i * (if datasetDist x' X' i = d i then 0
          else binaryKL (d i) (datasetDist x' X' i)) = _
        rw [hsplit, Finset.sum_union disjoint_sdiff_self_right, hsum_zero, add_zero,
          Finset.sum_union hdisj_MT]
        have hpos_eps : (0 : ℝ) < (1 : ℝ) / ((r * m : ℕ) : ℝ) := div_pos one_pos hm'R
        have hneg_eps : (-1 : ℝ) / ((r * m : ℕ) : ℝ) < 0 :=
          div_neg_of_neg_of_pos (by norm_num) hm'R
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hd'_val i, ite_eq_left hi, ite_eq_right (by linarith [hd_lt_dHigh i (hMS1 hi)])]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjM : j ∉ M := Finset.disjoint_right.mp hdisj_MT hj
          have hdj : d j = dHigh := (mem_filter.mp (hT_sub hj)).2
          rw [hd'_val j, ite_eq_right hjM, ite_eq_left hj, ite_eq_right (by linarith), hdj]
      have hlim := limit_kl_perturbation hdHigh_open.1 hdHigh_open.2 hm hbound_ev
      refine hlim.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [mul_comm (w1 i) (e i)]
      exact mul_le_mul_of_nonneg_left
        (binaryKL_le_sq_div_var (hd_mem i) hdHigh_open.1 hdHigh_open.2) (he_nn i)
    have hlp := lp_minimization_repaired_lower_bound hS1_part hS1_disj hS1_small_card
      hw1_pos (fun i _ ↦ he_nn i) hw1_ord hlog_nn hfeas1
    have hsum_eq : (Real.log (1 / (2 * δ)) / ((h + 1 : ℕ) : ℝ)) * ∑ j ∈ S1_big, (w1 j)⁻¹ =
        (Real.log (1 / (2 * δ)) * (dHigh * (1 - dHigh)) / ((h + 1 : ℕ) : ℝ)) *
          (∑ a ∈ Finset.univ.filter fun a : Fin n ↦ a.1 < k - h, ((ds a - dHigh) ^ 2)⁻¹) := by
      have himg : S1_big =
          (Finset.univ.filter fun a : Fin n ↦ a.1 < k - h).image (Tuple.sort d) := by
        ext i; simp only [S1_big, mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun h ↦ ⟨(Tuple.sort d).symm i, h, by simp⟩,
          by rintro ⟨a, ha, rfl⟩; simpa using ha⟩
      rw [himg, Finset.sum_image (fun _ _ _ _ heq ↦ (Tuple.sort d).injective heq)]
      have hterm : ∀ a : Fin n, (w1 (Tuple.sort d a))⁻¹ =
          (dHigh * (1 - dHigh)) * ((ds a - dHigh) ^ 2)⁻¹ := by
        intro a; dsimp only [w1, ds]; rw [sortedDist_apply, inv_div, div_eq_mul_inv]
      simp_rw [hterm, ← Finset.mul_sum]; ring
    rwa [← hsum_eq]
  · have hz : dHigh * (1 - dHigh) = 0 := by
      rcases eq_or_lt_of_le hdHigh_mem.1 with h0 | hpos
      · rw [← h0, zero_mul]
      · have h1 : dHigh = 1 :=
          le_antisymm hdHigh_mem.2 (not_lt.mp fun hlt ↦ hdHigh_open ⟨hpos, hlt⟩)
        rw [h1]; ring
    rw [hz, mul_zero, zero_div, zero_mul]
    exact Finset.sum_nonneg fun i _ ↦ he_nn i

/-- **Theorem 2 — Sharp Repaired General Lower Bound (`thm:necessity`, `main.tex:516-529`)**:
for any `{-1/2, 1/2}^m` dataset `(x, X)` with unique `k`-NNs (`h < k`, `k + h < n`,
`δ ∈ (0, 0.14]`), any algorithm that is `(h, δ)`-correct on all `{-1/2, 1/2}^{m'}` datasets
with unique `k`-NNs satisfies
`(1 / (h + 1)) * N_low(x, X, h) ≤ 𝔼[ξ]`. -/
theorem theorem_necessity_repaired {n m k h : ℕ} (hm : 0 < m)
    (hk : h < k) (hkhn : k + h < n)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsBinaryHalf x) (hX : ∀ i, IsBinaryHalf (X i))
    (huniq : HasUniqueKNN (datasetDist x X) k (by omega) (by omega))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ (7 : ℝ) / 50)
    (A : BanditAlgorithm n)
    (hA : IsValidBinaryHalfApproxKNNAlg A k h (by omega) (by omega) δ) :
    ENNReal.ofReal ((1 / ((h + 1 : ℕ) : ℝ)) * lowerComplexityBound x X k h hk hkhn δ) ≤
      A.expectedSamples (datasetBandit hm x X) := by
  classical
  set ν := datasetBandit hm x X
  by_cases htop : A.expectedSamples ν = ⊤
  · rw [htop]; exact le_top
  have hpull_ne : ∀ i : Fin n, A.expectedPulls ν i ≠ ⊤ := by
    intro i hti
    apply htop
    rw [BanditAlgorithm.expectedSamples_eq_sum]
    exact top_unique (hti ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (mem_univ i))
  set e : Fin n → ℝ := fun i ↦ (A.expectedPulls ν i).toReal
  have hsamples_toReal : (A.expectedSamples ν).toReal = ∑ i : Fin n, e i := by
    rw [BanditAlgorithm.expectedSamples_eq_sum, ENNReal.toReal_sum (fun i _ ↦ hpull_ne i)]
  rw [ENNReal.ofReal_le_iff_le_toReal htop, hsamples_toReal]
  set d := datasetDist x X
  set ds := sortedDist d
  set dLow := ds ⟨k - h - 1, by omega⟩
  set dHigh := ds ⟨k + h, hkhn⟩
  set S1 := canonicalKNNSet d k
  set S2 := Finset.univ.filter fun i : Fin n ↦ k ≤ ((Tuple.sort d).symm i).1
  have hS12_part : (Finset.univ : Finset (Fin n)) = S1 ∪ S2 := by
    ext i; simp only [S1, S2, mem_univ, mem_union, mem_canonicalKNNSet_iff, mem_filter, true_and,
      true_iff]; omega
  have hS12_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rw [mem_canonicalKNNSet_iff] at h1
    have h2' := (mem_filter.mp h2).2
    omega
  have hsum_split : ∑ i : Fin n, e i = (∑ i ∈ S1, e i) + (∑ i ∈ S2, e i) := by
    rw [← Finset.sum_union hS12_disj, ← hS12_part]
  have hbound_S1 := lower_bound_S1 hm hk hkhn hx hX huniq hδ0 hδ14 A hA hpull_ne
  have hbound_S2 := lower_bound_S2 hm hk hkhn hx hX huniq hδ0 hδ14 A hA hpull_ne
  rw [lowerComplexityBound_eq, hsum_split]
  set mVar := min (dLow * (1 - dLow)) (dHigh * (1 - dHigh))
  have hlog_nn : 0 ≤ Real.log (1 / (2 * δ)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  have hh1_pos : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by positivity
  have hsum1_nn : 0 ≤ ∑ a ∈ Finset.univ.filter fun a : Fin n ↦ a.1 < k - h,
      ((ds a - dHigh) ^ 2)⁻¹ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have hsum2_nn : 0 ≤ ∑ a ∈ Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1,
      ((dLow - ds a) ^ 2)⁻¹ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have h1 : (Real.log (1 / (2 * δ)) * mVar / ((h + 1 : ℕ) : ℝ)) *
      (∑ a ∈ Finset.univ.filter fun a : Fin n ↦ a.1 < k - h, ((ds a - dHigh) ^ 2)⁻¹) ≤
      ∑ i ∈ S1, e i :=
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hlog_nn)
        hh1_pos.le)
      hsum1_nn).trans hbound_S1
  have h2 : (Real.log (1 / (2 * δ)) * mVar / ((h + 1 : ℕ) : ℝ)) *
      (∑ a ∈ Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1, ((dLow - ds a) ^ 2)⁻¹) ≤
      ∑ i ∈ S2, e i :=
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hlog_nn)
        hh1_pos.le)
      hsum2_nn).trans hbound_S2
  have hcomb : (1 / ((h + 1 : ℕ) : ℝ)) * (Real.log (1 / (2 * δ)) * mVar *
      ((∑ a ∈ Finset.univ.filter fun a : Fin n ↦ a.1 < k - h, ((ds a - dHigh) ^ 2)⁻¹) +
       (∑ a ∈ Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1, ((dLow - ds a) ^ 2)⁻¹))) =
      (Real.log (1 / (2 * δ)) * mVar / ((h + 1 : ℕ) : ℝ)) *
        (∑ a ∈ Finset.univ.filter fun a : Fin n ↦ a.1 < k - h, ((ds a - dHigh) ^ 2)⁻¹) +
      (Real.log (1 / (2 * δ)) * mVar / ((h + 1 : ℕ) : ℝ)) *
        (∑ a ∈ Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1, ((dLow - ds a) ^ 2)⁻¹) := by
    ring
  dsimp only
  rw [hcomb]
  exact add_le_add h1 h2

/-- **Theorem 2 — Exact `h = 0` Lower Bound (`thm:necessity`, `main.tex:516-529`)**:
when `h = 0` (exact `k`-NN identification), the paper's literal lower bound `N_low(x, X, 0) ≤ 𝔼[ξ]`
holds without any factor loss. -/
theorem theorem_necessity_exact {n m k : ℕ} (hm : 0 < m)
    (hk : 0 < k) (hkn : k < n)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsBinaryHalf x) (hX : ∀ i, IsBinaryHalf (X i))
    (huniq : HasUniqueKNN (datasetDist x X) k hk hkn)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ (7 : ℝ) / 50)
    (A : BanditAlgorithm n)
    (hA : IsValidBinaryHalfApproxKNNAlg A k 0 hk hkn δ) :
    ENNReal.ofReal (lowerComplexityBound x X k 0 hk (by omega) δ) ≤
      A.expectedSamples (datasetBandit hm x X) := by
  have h := theorem_necessity_repaired hm hk (by omega : k + 0 < n) hx hX huniq hδ0 hδ14 A hA
  simpa using h

end Papers.arxiv_1902_09465
