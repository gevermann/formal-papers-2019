module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_12795.RosenauFormulation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Broken 1D Poincaré, Inverse Trace, and Mixed-Order Integration-by-Parts Bounds

Companion to `Papers.arxiv_1911_12795.RosenauFormulation`, establishing:

1. Broken 1D Poincaré and `L^∞` cell-trace bounds on `BrokenHs hx s` (`s > 7/2`, `β ≥ 1`)
   for `γ`-quasi-uniform meshes:
   `∑_i ∫_{I_i} (v')² + ‖v.1‖² + sup |v|² ≤ C ‖v‖_ℰ²`.
2. Broken polynomial inverse trace inequalities for `nodeAvg hx 0` and `nodeJump hx 0` on
   `BrokenHsPolySpace hx s k`.
3. Mixed-order fourth-order integration by parts (`u ∈ W^{4, 2}(a, b)` paired with
   `v ∈ BrokenHs hx s`, `s > 7/2`) and consistency of `rosenauBilinear`.

## Main declarations

* `exists_broken_poincare_le`
* `exists_broken_poly_trace_sq_le_L2`
* `mixed_setIntegral_fourthDeriv_mul_eq_ibp`, `mixed_sum_fourthDeriv_eq_bilinear`,
  `rosenauBilinear_consistency`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`):
  - Eq. (2.5)–Eq. (2.7) (lines 195–244): `mixed_setIntegral_fourthDeriv_mul_eq_ibp`,
    `mixed_sum_fourthDeriv_eq_bilinear`, `rosenauBilinear_consistency`.
  - Section 3.1 (lines 418–423) & Section 3.2 (lines 660–703): `exists_broken_poincare_le`,
    `exists_broken_poly_trace_sq_le_L2`.

-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Polynomial Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. First-Order Sobolev Slice Helper -/

private noncomputable def wkpFirstOrderSliceLocal {a b : ℝ} :
    ∀ (m : ℕ), ℕ → TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m →
      TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2
  | 0, _, _ => 0
  | m + 1, 0, w => TauCeti.Wkp.firstOrder m w
  | m + 1, l + 1, w => wkpFirstOrderSliceLocal m l (wkpIntervalDerivStep a b m w)

private lemma wkpFirstOrderSliceLocal_props {a b : ℝ} (hab : a < b) :
    ∀ (m l : ℕ) (_ : l + 1 ≤ m) (w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m),
      wkpIntervalDeriv a b m l w = TauCeti.W1p.value (wkpFirstOrderSliceLocal m l w) ∧
      wkpIntervalDeriv a b m (l + 1) w = TauCeti.W1p.gradient (wkpFirstOrderSliceLocal m l w) ∧
      wkpIntervalTrace hab m l w =
        TauCeti.W1p.intervalRepresentativeL hab (wkpFirstOrderSliceLocal m l w)
  | m + 1, 0, _, w => by
      dsimp [wkpFirstOrderSliceLocal]
      refine ⟨?_, ?_, ?_⟩
      · rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_firstOrder]
      · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, wkpIntervalDeriv_zero,
          TauCeti.Wkp.valueL_apply, wkpIntervalDerivStep_def]
      · rw [wkpIntervalTrace_succ_zero, ContinuousLinearMap.comp_apply,
          TauCeti.Wkp.firstOrderL_apply]
  | m + 1, l + 1, hl, w => by
      dsimp [wkpFirstOrderSliceLocal]
      obtain ⟨hval, hgrad, htr⟩ :=
        wkpFirstOrderSliceLocal_props hab m l (Nat.le_of_succ_le_succ hl)
          (wkpIntervalDerivStep a b m w)
      refine ⟨?_, ?_, ?_⟩
      · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hval]
      · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hgrad]
      · rw [wkpIntervalTrace_succ_succ, ContinuousLinearMap.comp_apply, htr]

/-- The open mesh cells cover `(a, b)` up to the finite set of mesh nodes (a.e. equal). -/
lemma iUnion_cells_ae_eq_Ioo {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) :
    (⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ)) =ᵐ[volume] Ioo a b := by
  refine EventuallyEqSet.symm (ae_eq_set.mpr ⟨?_, ?_⟩)
  · have hsub : Ioo a b \ ⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ) ⊆ Set.range x := by
      intro t ⟨ht_ab, ht_not⟩
      by_contra hnot
      let S := Finset.univ.filter (fun n : Fin (N + 1) ↦ x n < t)
      have h0 : (0 : Fin (N + 1)) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
          hx.isIntervalSubdivision.apply_zero]; exact ht_ab.1
      set m := S.max' ⟨0, h0⟩
      have hxm_lt : x m < t := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2
      have hm_lt : m.1 < N := by
        by_contra hge
        have hmeq : m = Fin.last N := Fin.ext (by rw [Fin.val_last]; have := m.2; omega)
        rw [hmeq, hx.isIntervalSubdivision.apply_last] at hxm_lt; linarith [ht_ab.2]
      have hnot_lt : ¬(x ⟨m.1 + 1, by omega⟩ < t) := fun hlt' ↦
        absurd (Finset.le_max' S ⟨m.1 + 1, by omega⟩ (by simp [S, hlt']))
          (not_le.mpr (Nat.lt_succ_self m.1))
      exact ht_not (Set.mem_iUnion.mpr ⟨⟨m.1, hm_lt⟩, hxm_lt,
        lt_of_le_of_ne (not_lt.mp hnot_lt) (fun heq ↦ hnot ⟨_, heq.symm⟩)⟩)
    exact measure_mono_null hsub ((Set.toFinite (Set.range x)).measure_zero volume)
  · rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun i ↦ cell_subset_Ioo hx i), measure_empty]

/-! ### 2. Broken 1D Poincaré and `L^∞` Trace Bounds (`β ≥ 1`) -/

private lemma broken_telescope_step {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 7 / 2 < s) {j : ℕ}
    (hj : j + 1 ≤ ⌊s⌋₊) (v : BrokenHs hx s) :
    (∀ i : Fin N, ∀ p : Icc (x i.castSucc) (x i.succ),
      (brokenCellTrace hx j i v p) ^ 2 ≤
        2 * (b - a) * (∑ m : Fin N, ∫ t in Ioo (x m.castSucc) (x m.succ),
          (wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t) ^ 2) +
        2 * (N : ℝ) * ∑ n : Fin (N + 1), (nodeJump hx j n v) ^ 2) ∧
    (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i v).1 t) ^ 2) ≤
      2 * (b - a) ^ 2 * (∑ m : Fin N, ∫ t in Ioo (x m.castSucc) (x m.succ),
        (wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t) ^ 2) +
      2 * (b - a) * (N : ℝ) * ∑ n : Fin (N + 1), (nodeJump hx j n v) ^ 2 := by
  have hs0 : 0 ≤ s := by linarith
  have hjlt : j < ⌊s⌋₊ := by omega
  have hcell_ftc : ∀ (m : Fin N) (p q : Icc (x m.castSucc) (x m.succ)),
      brokenCellTrace hx j m v q - brokenCellTrace hx j m v p =
        ∫ t in p.1..q.1,
          wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t := by
    intro m p q
    have hlt := hx.apply_castSucc_lt_succ m
    obtain ⟨_, hgrad, htr⟩ := wkpFirstOrderSliceLocal_props hlt ⌊s⌋₊ j hj (brokenCell hx m v).1
    rw [brokenCellTrace_def, LinearMap.comp_apply, intervalHsTrace_of_lt hlt hjlt, htr, hgrad]
    exact (TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hlt _ p q).symm
  have hcell_abs : ∀ (m : Fin N) (p q : Icc (x m.castSucc) (x m.succ)), p.1 ≤ q.1 →
      |brokenCellTrace hx j m v q - brokenCellTrace hx j m v p| ≤
        ∫ t in Ioo (x m.castSucc) (x m.succ),
          |wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t| := by
    intro m p q hpq
    rw [hcell_ftc m p q, intervalIntegral.integral_of_le hpq]
    set g := wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1
    have hmem2 : MemLp g 2 (volume.restrict (Ioo (x m.castSucc) (x m.succ))) := Lp.memLp g
    have hfin : IsFiniteMeasure (volume.restrict (Ioo (x m.castSucc) (x m.succ))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hint1 : IntegrableOn (fun t ↦ |g t|) (Ioo (x m.castSucc) (x m.succ)) volume :=
      (hmem2.integrable one_le_two).norm
    refine (abs_integral_le_integral_abs).trans ?_
    have hsub : Ioc p.1 q.1 ⊆ Icc (x m.castSucc) (x m.succ) := fun t ht ↦
      ⟨p.2.1.trans ht.1.le, ht.2.trans q.2.2⟩
    have h_ae_sub : Ioc p.1 q.1 ≤ᵐ[volume] Ioo (x m.castSucc) (x m.succ) := by
      have h1 : Ioc p.1 q.1 ≤ᵐ[volume] Icc (x m.castSucc) (x m.succ) :=
        ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty])
      exact h1.trans Ioo_ae_eq_Icc.superset
    exact setIntegral_mono_set hint1 (ae_of_all _ fun _ ↦ abs_nonneg _) h_ae_sub
  have hpt_abs : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
      |brokenCellTrace hx j i v p| ≤
        (∑ m : Fin N, ∫ t in Ioo (x m.castSucc) (x m.succ),
          |wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t|) +
        ∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 < N), |nodeJump hx j n v| := by
    intro i p
    let A : Fin N → ℝ := fun m ↦ ∫ t in Ioo (x m.castSucc) (x m.succ),
      |wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t|
    let J : Fin (N + 1) → ℝ := fun n ↦ |nodeJump hx j n v|
    have hA_nn : ∀ m, 0 ≤ A m := fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    have hJ_nn : ∀ n, 0 ≤ J n := fun _ ↦ abs_nonneg _
    have hind : ∀ (k : ℕ) (hk : k < N),
        |brokenCellTrace hx j ⟨k, hk⟩ v
          ⟨x (⟨k, hk⟩ : Fin N).castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨k, hk⟩).le⟩| ≤
        (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 < k), A m) +
        (∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 ≤ k), J n) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : brokenCellTrace hx j ⟨0, hk⟩ v
            ⟨x (⟨0, hk⟩ : Fin N).castSucc,
              left_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨0, hk⟩).le⟩ =
            -nodeJump hx j 0 v := by
          rw [nodeJump_zero_node, neg_neg]
          exact (brokenTraceRight_apply hx j (0 : Fin (N + 1)) (NeZero.pos N) v).symm
        rw [h0, abs_neg]
        have hJ0 : |nodeJump hx j 0 v| ≤
            ∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 ≤ 0), J n :=
          Finset.single_le_sum (fun n _ ↦ hJ_nn n) (by simp)
        have hA0 : 0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 < 0), A m :=
          Finset.sum_nonneg fun m _ ↦ hA_nn m
        linarith
      | succ k ih =>
        intro hk
        have hk' : k < N := Nat.lt_of_succ_lt hk
        have ih' := ih hk'
        let iL : Fin N := ⟨k, hk'⟩
        let iR : Fin N := ⟨k + 1, hk⟩
        let n_mid : Fin (N + 1) := ⟨k + 1, by omega⟩
        have hjump : brokenCellTrace hx j iR v
            ⟨x iR.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iR).le⟩ =
            brokenCellTrace hx j iL v
              ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩ -
            nodeJump hx j n_mid v := by
          rw [nodeJump_def]
          have hne0 : n_mid.1 ≠ 0 := Nat.succ_ne_zero k
          have hltN : n_mid.1 < N := hk
          simp only [hne0, hltN, ↓reduceDIte, LinearMap.sub_apply, brokenTraceLeft_apply,
            brokenTraceRight_apply]
          have hL_eq : (⟨n_mid.1 - 1, by omega⟩ : Fin N) = iL := Fin.ext (by simp [n_mid, iL])
          have hR_eq : (⟨n_mid.1, hltN⟩ : Fin N) = iR := Fin.ext (by simp [n_mid, iR])
          have htrL : brokenCellTrace hx j ⟨n_mid.1 - 1, by omega⟩ v
                ⟨x (⟨n_mid.1 - 1, by omega⟩ : Fin N).succ,
                  right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩ =
              brokenCellTrace hx j iL v
                ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩ := by
            cases hL_eq; rfl
          have htrR : brokenCellTrace hx j ⟨n_mid.1, hltN⟩ v
                ⟨x (⟨n_mid.1, hltN⟩ : Fin N).castSucc,
                  left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩ =
              brokenCellTrace hx j iR v
                ⟨x iR.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iR).le⟩ := by
            cases hR_eq; rfl
          rw [htrL, htrR]; ring
        have hstep := hcell_abs iL
          ⟨x iL.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩
          ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩
          (hx.apply_castSucc_lt_succ iL).le
        have htri : |brokenCellTrace hx j iR v
            ⟨x iR.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iR).le⟩| ≤
            |brokenCellTrace hx j iL v
              ⟨x iL.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩| +
            A iL + J n_mid := by
          rw [hjump]
          have h1 := abs_sub (brokenCellTrace hx j iL v
            ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩)
            (nodeJump hx j n_mid v)
          have h2 : |brokenCellTrace hx j iL v
              ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩| ≤
              |brokenCellTrace hx j iL v
                ⟨x iL.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩| + A iL := by
            have := abs_add_le
              (brokenCellTrace hx j iL v
                ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩ -
               brokenCellTrace hx j iL v
                ⟨x iL.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩)
              (brokenCellTrace hx j iL v
                ⟨x iL.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩)
            simp only [sub_add_cancel] at this; linarith
          linarith
        have hA_split : (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 < k + 1), A m) =
            (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 < k), A m) + A iL := by
          have hdisj : iL ∉ Finset.univ.filter (fun m : Fin N ↦ m.1 < k) := by simp [iL]
          have heq_set : Finset.univ.filter (fun m : Fin N ↦ m.1 < k + 1) =
              insert iL (Finset.univ.filter (fun m : Fin N ↦ m.1 < k)) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, iL]; omega
          rw [heq_set, Finset.sum_insert hdisj, add_comm]
        have hJ_split : (∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 ≤ k + 1), J n) =
            (∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 ≤ k), J n) + J n_mid := by
          have hdisj : n_mid ∉ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 ≤ k) := by
            simp [n_mid]
          have heq_set : Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 ≤ k + 1) =
              insert n_mid (Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 ≤ k)) := by
            ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, n_mid]; omega
          rw [heq_set, Finset.sum_insert hdisj, add_comm]
        rw [hA_split, hJ_split]
        exact htri.trans (by linarith [ih'])
    have hbase : |brokenCellTrace hx j i v
        ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩| ≤
        (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 < i.1), A m) +
        (∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 ≤ i.1), J n) := by
      simpa only [Fin.eta] using hind i.1 i.2
    have hstep := hcell_abs i
      ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ p p.2.1
    have hA_sub : (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 < i.1), A m) + A i ≤
        ∑ m : Fin N, A m := by
      have hnot : i ∉ Finset.univ.filter (fun m : Fin N ↦ m.1 < i.1) := by simp
      rw [add_comm, ← Finset.sum_insert hnot]
      exact Finset.sum_le_univ_sum_of_nonneg hA_nn
    have hJ_sub : (∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 ≤ i.1), J n) ≤
        ∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 < N), J n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun n _ _ ↦ hJ_nn n)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
      exact lt_of_le_of_lt hn i.2
    have htri : |brokenCellTrace hx j i v p| ≤
        |brokenCellTrace hx j i v
          ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩| + A i := by
      have := abs_add_le
        (brokenCellTrace hx j i v p - brokenCellTrace hx j i v
          ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)
        (brokenCellTrace hx j i v
          ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)
      simp only [sub_add_cancel] at this; linarith
    change |brokenCellTrace hx j i v p| ≤ (∑ m : Fin N, A m) +
      ∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 < N), J n
    linarith
  have hA_cs : (∑ m : Fin N, ∫ t in Ioo (x m.castSucc) (x m.succ),
      |wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t|) ^ 2 ≤
      (b - a) * ∑ m : Fin N, ∫ t in Ioo (x m.castSucc) (x m.succ),
        (wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t) ^ 2 := by
    have hcell_cs : ∀ m : Fin N,
        (∫ t in Ioo (x m.castSucc) (x m.succ),
          |wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t|) ≤
        Real.sqrt (cellWidth hx m) * Real.sqrt (∫ t in Ioo (x m.castSucc) (x m.succ),
          (wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1)
            (brokenCell hx m v).1 t) ^ 2) := by
      intro m
      set g := wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1
      have hfin : IsFiniteMeasure (volume.restrict (Ioo (x m.castSucc) (x m.succ))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have hbound := Lp.integral_norm_le_mul_norm g
      have hvol_rpow : ((volume.restrict (Ioo (x m.castSucc) (x m.succ))) Set.univ ^
          (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt (cellWidth hx m) := by
        rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofNat,
          ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
            (sub_nonneg.mpr (hx.apply_castSucc_lt_succ m).le),
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow, cellWidth_def]
      have hng : ‖g‖ = Real.sqrt (∫ t in Ioo (x m.castSucc) (x m.succ), (g t) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg g), ← Lp.integral_norm_sq_eq_norm_sq g]
        congr 1; exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs])
      rw [hvol_rpow, hng] at hbound
      simpa only [Real.norm_eq_abs] using hbound
    have hsum_le : ∑ m : Fin N, ∫ t in Ioo (x m.castSucc) (x m.succ),
        |wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t| ≤
        ∑ m : Fin N, Real.sqrt (cellWidth hx m) * Real.sqrt (∫ t in Ioo (x m.castSucc) (x m.succ),
          (wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t) ^ 2) :=
      Finset.sum_le_sum fun m _ ↦ hcell_cs m
    have hsum_nn : 0 ≤ ∑ m : Fin N, ∫ t in Ioo (x m.castSucc) (x m.succ),
        |wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t| :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    calc (∑ m : Fin N, _) ^ 2
        ≤ (∑ m : Fin N, Real.sqrt (cellWidth hx m) *
            Real.sqrt (∫ t in Ioo (x m.castSucc) (x m.succ),
              (wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1)
                (brokenCell hx m v).1 t) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hsum_nn hsum_le 2
      _ ≤ (∑ m : Fin N, (Real.sqrt (cellWidth hx m)) ^ 2) *
          (∑ m : Fin N, (Real.sqrt (∫ t in Ioo (x m.castSucc) (x m.succ),
            (wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1)
              (brokenCell hx m v).1 t) ^ 2)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (b - a) * ∑ m : Fin N, ∫ t in Ioo (x m.castSucc) (x m.succ),
            (wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1)
              (brokenCell hx m v).1 t) ^ 2 := by
          congr 1
          · rw [← sum_cellWidth_eq_sub hx]
            exact Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (cellWidth_pos hx m).le
          · exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hJ_cs : (∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 < N),
      |nodeJump hx j n v|) ^ 2 ≤
      (N : ℝ) * ∑ n : Fin (N + 1), (nodeJump hx j n v) ^ 2 := by
    have hcard : (Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 < N)).card = N := by
      have heq : Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 < N) =
          Finset.univ.map Fin.castSuccEmb := by
        ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        exact ⟨fun hlt ↦ ⟨⟨n.1, hlt⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.2⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 < N))
      (fun _ ↦ (1 : ℝ)) (fun n ↦ |nodeJump hx j n v|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs, hcard] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg N))
  have hpt_sq : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
      (brokenCellTrace hx j i v p) ^ 2 ≤
        2 * (b - a) * (∑ m : Fin N, ∫ t in Ioo (x m.castSucc) (x m.succ),
          (wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t) ^ 2) +
        2 * (N : ℝ) * ∑ n : Fin (N + 1), (nodeJump hx j n v) ^ 2 := by
    intro i p
    have hsq : (brokenCellTrace hx j i v p) ^ 2 ≤
        ((∑ m : Fin N, ∫ t in Ioo (x m.castSucc) (x m.succ),
          |wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t|) +
        ∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ n.1 < N), |nodeJump hx j n v|) ^ 2 := by
      rw [← sq_abs (brokenCellTrace hx j i v p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt_abs i p) 2
    have h2 : ∀ X Y : ℝ, (X + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := fun X Y ↦ by
      nlinarith [sq_nonneg (X - Y)]
    linarith [hsq.trans (h2 _ _), hA_cs, hJ_cs]
  refine ⟨hpt_sq, ?_⟩
  set M := 2 * (b - a) * (∑ m : Fin N, ∫ t in Ioo (x m.castSucc) (x m.succ),
      (wkpIntervalDeriv (x m.castSucc) (x m.succ) ⌊s⌋₊ (j + 1) (brokenCell hx m v).1 t) ^ 2) +
    2 * (N : ℝ) * ∑ n : Fin (N + 1), (nodeJump hx j n v) ^ 2
  have hcell_int : ∀ i : Fin N,
      ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i v).1 t) ^ 2 ≤
      cellWidth hx i * M := by
    intro i
    have hlt := hx.apply_castSucc_lt_succ i
    have hj_s : (j : ℝ) + 1 / 2 < s := by
      have h1 : (j : ℝ) + 1 ≤ (⌊s⌋₊ : ℝ) := by exact_mod_cast hj
      have h2 : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs0
      linarith
    have hae := wkpIntervalDeriv_ae_eq_intervalHsTrace hlt hs0 hj_s (brokenCell hx i v)
    have hae_sq : (fun t ↦
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i v).1 t) ^ 2) =ᵐ[
        volume.restrict (Ioo (x i.castSucc) (x i.succ))]
        fun t ↦ (brokenCellTrace hx j i v (projIcc (x i.castSucc) (x i.succ) hlt.le t)) ^ 2 := by
      filter_upwards [hae] with t ht
      rw [ht, brokenCellTrace_def, LinearMap.comp_apply]
    rw [integral_congr_ae hae_sq]
    have hfin : IsFiniteMeasure (volume.restrict (Ioo (x i.castSucc) (x i.succ))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hconst : ∫ _t in Ioo (x i.castSucc) (x i.succ), M = cellWidth hx i * M := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le), cellWidth_def]
    rw [← hconst]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_const M) (ae_of_all _ fun t ↦ hpt_sq i _)
  calc ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i v).1 t) ^ 2
      ≤ ∑ i : Fin N, cellWidth hx i * M := Finset.sum_le_sum fun i _ ↦ hcell_int i
    _ = (∑ i : Fin N, cellWidth hx i) * M := (Finset.sum_mul ..).symm
    _ = (b - a) * M := by rw [sum_cellWidth_eq_sub hx]
    _ = _ := by dsimp [M]; ring

/-- **Broken 1D Poincaré and `L^∞` trace bounds** for `β ≥ 1` on `γ`-quasi-uniform meshes:
there exists `C > 0` depending only on `(a, b, γ, β, σ₀, σ₁)` such that for every
`v ∈ BrokenHs hx s` (`s > 7/2`):
1. `∑_i ∫_{I_i} (v')² ≤ C ‖v‖_ℰ²`,
2. `‖v.1‖_{L²(a, b)}² ≤ C ‖v‖_ℰ²`,
3. `(brokenCellTrace hx 0 i v p)² ≤ C ‖v‖_ℰ²` for every cell `i` and `p ∈ [x_i, x_{i+1}]`. -/
theorem exists_broken_poincare_le {a b γ β σ₀ σ₁ : ℝ} (hab : a < b) (hγ_pos : 0 < γ)
    (hβ : 1 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      ∀ {s : ℝ} (_hs : 7 / 2 < s) (v : BrokenHs hx s),
        (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 t) ^ 2) ≤
            C * rosenauEnergyNormSq hx β σ₀ σ₁ v ∧
        ‖v.1‖ ^ 2 ≤ C * rosenauEnergyNormSq hx β σ₀ σ₁ v ∧
        (∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
          (brokenCellTrace hx 0 i v p) ^ 2 ≤ C * rosenauEnergyNormSq hx β σ₀ σ₁ v) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmax_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C₁ := 2 * (b - a) ^ 2 + 2 * (b - a) ^ 2 * γ / σ₁
  set Kβ := (max (b - a) 1) ^ (β - 1)
  set C_inf := 2 * (b - a) * C₁ + 2 * γ * (b - a) * Kβ / σ₀
  set C_L2 := (b - a) * C_inf
  set C := max C₁ (max C_L2 C_inf)
  have hC₁_pos : 0 < C₁ := by positivity
  have hKβ_pos : 0 < Kβ := by positivity
  have hCinf_pos : 0 < C_inf := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun {N} _ {x} hx hγ {s} hs v ↦ ?_⟩
  have hfl3 : 3 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hh := meshSize_pos hx
  have hpow : 0 < (meshSize hx) ^ β := Real.rpow_pos_of_pos hh β
  have hE_nn := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le v
  have hN_le : (N : ℝ) ≤ γ * (b - a) / meshSize hx := by
    rw [le_div_iff₀ hh]; exact hγ.card_mul_meshSize_le
  have hVol_le : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) ^ 2) ≤
      rosenauEnergyNormSq hx β σ₀ σ₁ v := by
    rw [rosenauEnergyNormSq_def]
    linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) ↦
      show (0 : ℝ) ≤ σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v) ^ 2 +
        σ₁ / meshSize hx * (nodeJump hx 1 n v) ^ 2 by positivity]
  have hJ1_le : (∑ n : Fin (N + 1), (nodeJump hx 1 n v) ^ 2) ≤
      (meshSize hx / σ₁) * rosenauEnergyNormSq hx β σ₀ σ₁ v := by
    have hsum : ∑ n : Fin (N + 1), σ₁ / meshSize hx * (nodeJump hx 1 n v) ^ 2 ≤
        rosenauEnergyNormSq hx β σ₀ σ₁ v := by
      rw [rosenauEnergyNormSq_def]
      have h1 : 0 ≤ ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have h2 : ∑ n : Fin (N + 1), σ₁ / meshSize hx * (nodeJump hx 1 n v) ^ 2 ≤
          ∑ n : Fin (N + 1), (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v) ^ 2 +
            σ₁ / meshSize hx * (nodeJump hx 1 n v) ^ 2) :=
        Finset.sum_le_sum fun n _ ↦ by
          have hnn : 0 ≤ σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v) ^ 2 := by positivity
          linarith
      linarith
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ meshSize hx / σ₁ by positivity)
    refine le_trans ?_ hmul
    have hid : meshSize hx / σ₁ * (σ₁ / meshSize hx) = 1 := by field_simp [hσ₁.ne', hh.ne']
    rw [← mul_assoc, hid, one_mul]
  have hJ0_le : (∑ n : Fin (N + 1), (nodeJump hx 0 n v) ^ 2) ≤
      ((meshSize hx) ^ β / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ v := by
    have hsum : ∑ n : Fin (N + 1), σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v) ^ 2 ≤
        rosenauEnergyNormSq hx β σ₀ σ₁ v := by
      rw [rosenauEnergyNormSq_def]
      have h1 : 0 ≤ ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have h2 : ∑ n : Fin (N + 1), σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v) ^ 2 ≤
          ∑ n : Fin (N + 1), (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v) ^ 2 +
            σ₁ / meshSize hx * (nodeJump hx 1 n v) ^ 2) :=
        Finset.sum_le_sum fun n _ ↦ by
          have hnn : 0 ≤ σ₁ / meshSize hx * (nodeJump hx 1 n v) ^ 2 := by positivity
          linarith
      linarith
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum
      (show (0 : ℝ) ≤ (meshSize hx) ^ β / σ₀ by positivity)
    refine le_trans ?_ hmul
    have hid : (meshSize hx) ^ β / σ₀ * (σ₀ / (meshSize hx) ^ β) = 1 := by
      field_simp [hσ₀.ne', hpow.ne']
    rw [← mul_assoc, hid, one_mul]
  have hstep1 := (broken_telescope_step hx hs (j := 1) (by omega) v).2
  have hV1 : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 t) ^ 2) ≤
      C₁ * rosenauEnergyNormSq hx β σ₀ σ₁ v := by
    have hNJ1 : (N : ℝ) * ∑ n : Fin (N + 1), (nodeJump hx 1 n v) ^ 2 ≤
        (γ * (b - a) / σ₁) * rosenauEnergyNormSq hx β σ₀ σ₁ v := by
      calc (N : ℝ) * ∑ n : Fin (N + 1), (nodeJump hx 1 n v) ^ 2
          ≤ (γ * (b - a) / meshSize hx) *
              ((meshSize hx / σ₁) * rosenauEnergyNormSq hx β σ₀ σ₁ v) :=
            mul_le_mul hN_le hJ1_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (γ * (b - a) / σ₁) * rosenauEnergyNormSq hx β σ₀ σ₁ v := by
            field_simp [hh.ne', hσ₁.ne']
    calc ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 t) ^ 2
        ≤ 2 * (b - a) ^ 2 * rosenauEnergyNormSq hx β σ₀ σ₁ v +
          2 * (b - a) * ((γ * (b - a) / σ₁) * rosenauEnergyNormSq hx β σ₀ σ₁ v) := by
          linarith [mul_le_mul_of_nonneg_left hVol_le (by positivity : (0 : ℝ) ≤ 2 * (b - a) ^ 2),
            mul_le_mul_of_nonneg_left hNJ1 (by positivity : (0 : ℝ) ≤ 2 * (b - a))]
      _ = C₁ * rosenauEnergyNormSq hx β σ₀ σ₁ v := by dsimp [C₁]; ring
  have hNJ0 : (N : ℝ) * ∑ n : Fin (N + 1), (nodeJump hx 0 n v) ^ 2 ≤
      (γ * (b - a) * Kβ / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ v := by
    have hpow_le : (meshSize hx) ^ β / meshSize hx ≤ Kβ := by
      have hsplit : (meshSize hx) ^ β = meshSize hx * (meshSize hx) ^ (β - 1) := by
        conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hh, Real.rpow_one]
      rw [hsplit, mul_div_cancel_left₀ _ hh.ne']
      exact Real.rpow_le_rpow hh.le ((meshSize_le_sub hx).trans (le_max_left _ _)) (by linarith)
    calc (N : ℝ) * ∑ n : Fin (N + 1), (nodeJump hx 0 n v) ^ 2
        ≤ (γ * (b - a) / meshSize hx) *
            (((meshSize hx) ^ β / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ v) :=
          mul_le_mul hN_le hJ0_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (γ * (b - a) / σ₀) * ((meshSize hx) ^ β / meshSize hx) *
            rosenauEnergyNormSq hx β σ₀ σ₁ v := by ring
      _ ≤ (γ * (b - a) / σ₀) * Kβ * rosenauEnergyNormSq hx β σ₀ σ₁ v := by gcongr
      _ = (γ * (b - a) * Kβ / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ v := by ring
  have hstep0 := broken_telescope_step hx hs (j := 0) (by omega) v
  have hinf : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
      (brokenCellTrace hx 0 i v p) ^ 2 ≤ C_inf * rosenauEnergyNormSq hx β σ₀ σ₁ v := by
    intro i p
    calc (brokenCellTrace hx 0 i v p) ^ 2
        ≤ 2 * (b - a) * (C₁ * rosenauEnergyNormSq hx β σ₀ σ₁ v) +
          2 * ((γ * (b - a) * Kβ / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ v) := by
          linarith [hstep0.1 i p,
            mul_le_mul_of_nonneg_left hV1 (by positivity : (0 : ℝ) ≤ 2 * (b - a)),
            mul_le_mul_of_nonneg_left hNJ0 (by norm_num : (0 : ℝ) ≤ 2)]
      _ = C_inf * rosenauEnergyNormSq hx β σ₀ σ₁ v := by dsimp [C_inf]; ring
  have hL2 : ‖v.1‖ ^ 2 ≤ C_L2 * rosenauEnergyNormSq hx β σ₀ σ₁ v := by
    have hnorm_eq : ‖v.1‖ ^ 2 = ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 t) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq v.1]
      have hint : IntegrableOn (fun t ↦ ‖v.1 t‖ ^ 2) (Ioo a b) volume :=
        ((Lp.memLp v.1).integrable_mul (Lp.memLp v.1)).congr (ae_of_all _ fun t ↦ by
          simp [sq, Real.norm_eq_abs])
      rw [← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
        ← sum_setIntegral_Ioo_eq_biUnion hx hint]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine integral_congr_ae ?_
      filter_upwards [brokenCell_value_ae_eq hx i v] with t ht
      rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, ht]
      simp [Real.norm_eq_abs]
    rw [hnorm_eq]
    calc ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 t) ^ 2
        ≤ 2 * (b - a) ^ 2 * (C₁ * rosenauEnergyNormSq hx β σ₀ σ₁ v) +
          2 * (b - a) * ((γ * (b - a) * Kβ / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ v) := by
          linarith [hstep0.2,
            mul_le_mul_of_nonneg_left hV1 (by positivity : (0 : ℝ) ≤ 2 * (b - a) ^ 2),
            mul_le_mul_of_nonneg_left hNJ0 (by positivity : (0 : ℝ) ≤ 2 * (b - a))]
      _ = C_L2 * rosenauEnergyNormSq hx β σ₀ σ₁ v := by dsimp [C_L2, C_inf]; ring
  refine ⟨hV1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE_nn),
    hL2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hE_nn),
    fun i p ↦ (hinf i p).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hE_nn)⟩

/-! ### 3. Broken Polynomial Inverse Trace Bound -/

/-- Inverse trace inequality on `BrokenHsPolySpace hx s k`: for every polynomial degree `k` and
quasi-uniformity constant `γ > 0`, there exists `C > 0` such that
`∑_n (nodeAvg hx 0 n v.1)² ≤ C * (meshSize hx)⁻¹ * ‖v.1‖²` and
`∑_n (nodeJump hx 0 n v.1)² ≤ C * (meshSize hx)⁻¹ * ‖v.1‖²`. -/
theorem exists_broken_poly_trace_sq_le_L2 (k : ℕ) {γ : ℝ} (hγ_pos : 0 < γ) :
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      ∀ {s : ℝ} (_hs : 7 / 2 < s) (v : BrokenHsPolySpace hx s k),
        (∑ n : Fin (N + 1), (nodeAvg hx 0 n v.1) ^ 2) ≤ C * (meshSize hx)⁻¹ * ‖v.1‖ ^ 2 ∧
        (∑ n : Fin (N + 1), (nodeJump hx 0 n v.1) ^ 2) ≤ C * (meshSize hx)⁻¹ * ‖v.1‖ ^ 2 := by
  obtain ⟨C_pt, hCpt_pos, hpt⟩ := exists_eval_iteratedDeriv_poly_sq_le k 0
  refine ⟨4 * C_pt * γ, by positivity, fun {N} _ {a b x} hx hγ {s} hs v ↦ ?_⟩
  have hs0 : 0 ≤ s := by linarith
  have hh := meshSize_pos hx
  obtain ⟨P, hP⟩ := brokenPolyOfTuple_surjective hx s k v
  subst hP
  let Icell : Fin N → ℝ := fun i ↦
    ∫ t in Ioo (x i.castSucc) (x i.succ), ((P i).1.eval t) ^ 2
  have hIcell_nn : ∀ i : Fin N, 0 ≤ Icell i := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_Icell_le : ∑ i : Fin N, Icell i ≤ ‖(brokenPolyOfTuple hx s k P).1.1‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (brokenPolyOfTuple hx s k P).1.1]
    set f := (brokenPolyOfTuple hx s k P).1.1
    have hint : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Ioo a b) volume :=
      ((Lp.memLp f).integrable_mul (Lp.memLp f)).congr (ae_of_all _ fun t ↦ by
        simp [sq, Real.norm_eq_abs])
    have hcell_eq : ∀ i : Fin N,
        Icell i = ∫ t in Ioo (x i.castSucc) (x i.succ), ‖f t‖ ^ 2 := fun i ↦ by
      have hae1 := brokenCell_value_ae_eq hx i (brokenPolyOfTuple hx s k P).1
      have hae2 : (TauCeti.Wkp.value ⌊s⌋₊ (brokenCell hx i (brokenPolyOfTuple hx s k P).1).1 :
          ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))] fun t ↦ (P i).1.eval t := by
        rw [brokenCell_brokenPolyOfTuple hx P i]
        exact intervalHsOfPolynomial_value_ae_eq _ _ _ _
      refine integral_congr_ae ?_
      filter_upwards [hae1, hae2] with t h1 h2
      rw [← h2, h1]; simp [f, Real.norm_eq_abs]
    simp_rw [hcell_eq]
    exact sum_setIntegral_Ioo_subdivision_le hx (fun _ ↦ sq_nonneg _) hint
  have hcell_end : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
      (brokenCellTrace hx 0 i (brokenPolyOfTuple hx s k P).1 p) ^ 2 ≤
        C_pt * γ * (meshSize hx)⁻¹ * Icell i := by
    intro i p
    rw [brokenCellTrace_brokenPolyOfTuple hx hs0 (by linarith) P i p]
    simp only [Function.iterate_zero, id_eq]
    have h1 := hpt (hx.apply_castSucc_lt_succ i) (P i).1 (P i).2 p.1 p.2
    simp only [Function.iterate_zero, id_eq, mul_zero, zero_add, pow_one] at h1
    have hinv : (x i.succ - x i.castSucc)⁻¹ ≤ γ * (meshSize hx)⁻¹ := by
      have hcw := cellWidth_pos hx i
      rw [← cellWidth_def hx i, inv_le_iff_one_le_mul₀ hcw]
      calc (1 : ℝ) = meshSize hx * (meshSize hx)⁻¹ := (mul_inv_cancel₀ hh.ne').symm
        _ ≤ (γ * cellWidth hx i) * (meshSize hx)⁻¹ :=
            mul_le_mul_of_nonneg_right (((isQuasiUniform_iff hx γ).mp hγ).2 i)
              (inv_nonneg.mpr hh.le)
        _ = γ * (meshSize hx)⁻¹ * cellWidth hx i := by ring
    exact h1.trans (by
      have h2 := mul_le_mul_of_nonneg_left hinv hCpt_pos.le
      have h3 := mul_le_mul_of_nonneg_right h2 (hIcell_nn i)
      linarith [show C_pt * (γ * (meshSize hx)⁻¹) * Icell i =
        C_pt * γ * (meshSize hx)⁻¹ * Icell i by ring])
  have hsum_LR : (∑ n : Fin (N + 1),
      ((if hn0 : n.1 = 0 then 0 else Icell ⟨n.1 - 1, by have := n.2; omega⟩) +
        (if hnN : n.1 < N then Icell ⟨n.1, hnN⟩ else 0))) = 2 * ∑ i : Fin N, Icell i := by
    rw [Finset.sum_add_distrib]
    have hL : (∑ n : Fin (N + 1),
        if hn0 : n.1 = 0 then 0 else Icell ⟨n.1 - 1, by have := n.2; omega⟩) =
        ∑ i : Fin N, Icell i := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_sub_cancel, Fin.eta]
    have hR : (∑ n : Fin (N + 1),
        if hnN : n.1 < N then Icell ⟨n.1, hnN⟩ else 0) = ∑ i : Fin N, Icell i := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
        lt_self_iff_false, add_zero]
    rw [hL, hR]; ring
  have hnode_both : ∀ n : Fin (N + 1),
      (nodeAvg hx 0 n (brokenPolyOfTuple hx s k P).1) ^ 2 ≤
        2 * C_pt * γ * (meshSize hx)⁻¹ *
          ((if hn0 : n.1 = 0 then 0 else Icell ⟨n.1 - 1, by have := n.2; omega⟩) +
            (if hnN : n.1 < N then Icell ⟨n.1, hnN⟩ else 0)) ∧
      (nodeJump hx 0 n (brokenPolyOfTuple hx s k P).1) ^ 2 ≤
        2 * C_pt * γ * (meshSize hx)⁻¹ *
          ((if hn0 : n.1 = 0 then 0 else Icell ⟨n.1 - 1, by have := n.2; omega⟩) +
            (if hnN : n.1 < N then Icell ⟨n.1, hnN⟩ else 0)) := by
    intro n
    rw [nodeAvg_def, nodeJump_def]
    by_cases hn0 : n.1 = 0
    · have hn_eq : n = 0 := Fin.ext hn0
      subst hn_eq
      have h0N : (0 : ℕ) < N := NeZero.pos N
      simp only [Fin.val_zero, h0N, ↓reduceDIte, zero_add, brokenTraceRight_apply,
        LinearMap.neg_apply, neg_sq]
      have hb := hcell_end ⟨0, h0N⟩
        ⟨x (⟨0, h0N⟩ : Fin N).castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩
      have hnn : 0 ≤ C_pt * γ * (meshSize hx)⁻¹ * Icell ⟨0, h0N⟩ := by
        have := hIcell_nn ⟨0, h0N⟩; positivity
      have hb2 : ((brokenCellTrace hx 0 ⟨0, h0N⟩) (brokenPolyOfTuple hx s k P).1)
          ⟨x (⟨0, h0N⟩ : Fin N).castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩ ^ 2 ≤
          2 * C_pt * γ * (meshSize hx)⁻¹ * Icell ⟨0, h0N⟩ := by
        calc _ ≤ C_pt * γ * (meshSize hx)⁻¹ * Icell ⟨0, h0N⟩ := hb
          _ ≤ 2 * (C_pt * γ * (meshSize hx)⁻¹ * Icell ⟨0, h0N⟩) := by linarith
          _ = 2 * C_pt * γ * (meshSize hx)⁻¹ * Icell ⟨0, h0N⟩ := by ring
      exact ⟨hb2, hb2⟩
    · by_cases hnN : n.1 < N
      · simp only [hn0, hnN, ↓reduceDIte, LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.sub_apply, smul_eq_mul, brokenTraceLeft_apply, brokenTraceRight_apply]
        set L := brokenCellTrace hx 0 ⟨n.1 - 1, by have := n.2; omega⟩
          (brokenPolyOfTuple hx s k P).1
          ⟨x (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N).succ,
            right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩
        set R := brokenCellTrace hx 0 ⟨n.1, hnN⟩ (brokenPolyOfTuple hx s k P).1
          ⟨x (⟨n.1, hnN⟩ : Fin N).castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩
        have hL := hcell_end ⟨n.1 - 1, by have := n.2; omega⟩
          ⟨x (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N).succ,
            right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩
        have hR := hcell_end ⟨n.1, hnN⟩
          ⟨x (⟨n.1, hnN⟩ : Fin N).castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩
        have havg_sq : ((1 / 2 : ℝ) * (L + R)) ^ 2 ≤ 2 * (L ^ 2 + R ^ 2) := by
          nlinarith [sq_nonneg (L - R), sq_nonneg L, sq_nonneg R]
        have hjmp_sq : (L - R) ^ 2 ≤ 2 * (L ^ 2 + R ^ 2) := by
          nlinarith [sq_nonneg (L + R)]
        constructor <;> linarith
      · simp only [hn0, hnN, ↓reduceDIte, add_zero, brokenTraceLeft_apply]
        have hb := hcell_end ⟨n.1 - 1, by have := n.2; omega⟩
          ⟨x (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N).succ,
            right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩
        have hnn : 0 ≤ C_pt * γ * (meshSize hx)⁻¹ * Icell ⟨n.1 - 1, by have := n.2; omega⟩ := by
          have := hIcell_nn ⟨n.1 - 1, by have := n.2; omega⟩; positivity
        constructor <;> linarith
  constructor
  · calc ∑ n : Fin (N + 1), (nodeAvg hx 0 n (brokenPolyOfTuple hx s k P).1) ^ 2
        ≤ ∑ n : Fin (N + 1), 2 * C_pt * γ * (meshSize hx)⁻¹ *
            ((if hn0 : n.1 = 0 then 0 else Icell ⟨n.1 - 1, by have := n.2; omega⟩) +
              (if hnN : n.1 < N then Icell ⟨n.1, hnN⟩ else 0)) :=
          Finset.sum_le_sum fun n _ ↦ (hnode_both n).1
      _ = 2 * C_pt * γ * (meshSize hx)⁻¹ * (2 * ∑ i : Fin N, Icell i) := by
          rw [← Finset.mul_sum, hsum_LR]
      _ = 4 * C_pt * γ * (meshSize hx)⁻¹ * ∑ i : Fin N, Icell i := by ring
      _ ≤ 4 * C_pt * γ * (meshSize hx)⁻¹ * ‖(brokenPolyOfTuple hx s k P).1.1‖ ^ 2 := by gcongr
  · calc ∑ n : Fin (N + 1), (nodeJump hx 0 n (brokenPolyOfTuple hx s k P).1) ^ 2
        ≤ ∑ n : Fin (N + 1), 2 * C_pt * γ * (meshSize hx)⁻¹ *
            ((if hn0 : n.1 = 0 then 0 else Icell ⟨n.1 - 1, by have := n.2; omega⟩) +
              (if hnN : n.1 < N then Icell ⟨n.1, hnN⟩ else 0)) :=
          Finset.sum_le_sum fun n _ ↦ (hnode_both n).2
      _ = 2 * C_pt * γ * (meshSize hx)⁻¹ * (2 * ∑ i : Fin N, Icell i) := by
          rw [← Finset.mul_sum, hsum_LR]
      _ = 4 * C_pt * γ * (meshSize hx)⁻¹ * ∑ i : Fin N, Icell i := by ring
      _ ≤ 4 * C_pt * γ * (meshSize hx)⁻¹ * ‖(brokenPolyOfTuple hx s k P).1.1‖ ^ 2 := by gcongr

/-! ### 4. Mixed-Order Fourth-Order Integration by Parts and Consistency -/

/-- Mixed-order single-interval fourth-order integration by parts: for `u ∈ W^{4, 2}(a, b)` and
`v ∈ W^{m, 2}(a, b)` with `2 ≤ m`,
`∫_a^b u'''' v = ∫_a^b u'' v'' + [u''' v - u'' v']_a^b`. -/
theorem mixed_setIntegral_fourthDeriv_mul_eq_ibp {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 2 ≤ m)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4)
    (v : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
    let pt_b : Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
    ∫ t in Ioo a b, wkpIntervalDeriv a b 4 4 u t * wkpIntervalDeriv a b m 0 v t =
      (∫ t in Ioo a b, wkpIntervalDeriv a b 4 2 u t * wkpIntervalDeriv a b m 2 v t) +
      (wkpIntervalTrace hab 4 3 u pt_b * wkpIntervalTrace hab m 0 v pt_b -
        wkpIntervalTrace hab 4 3 u pt_a * wkpIntervalTrace hab m 0 v pt_a) -
      (wkpIntervalTrace hab 4 2 u pt_b * wkpIntervalTrace hab m 1 v pt_b -
        wkpIntervalTrace hab 4 2 u pt_a * wkpIntervalTrace hab m 1 v pt_a) := by
  intro pt_a pt_b
  have step_ibp : ∀ (ju jv : ℕ) (_ : ju + 1 ≤ 4) (_ : jv + 1 ≤ m),
      ∫ t in Ioo a b, wkpIntervalDeriv a b 4 (ju + 1) u t * wkpIntervalDeriv a b m jv v t =
        wkpIntervalTrace hab 4 ju u pt_b * wkpIntervalTrace hab m jv v pt_b -
          wkpIntervalTrace hab 4 ju u pt_a * wkpIntervalTrace hab m jv v pt_a -
        ∫ t in Ioo a b, wkpIntervalDeriv a b 4 ju u t * wkpIntervalDeriv a b m (jv + 1) v t := by
    intro ju jv hju hjv
    obtain ⟨hu_val, hu_grad, hu_tr⟩ := wkpFirstOrderSliceLocal_props hab 4 ju hju u
    obtain ⟨hv_val, hv_grad, hv_tr⟩ := wkpFirstOrderSliceLocal_props hab m jv hjv v
    set u₁ := wkpFirstOrderSliceLocal 4 ju u
    set v₁ := wkpFirstOrderSliceLocal m jv v
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab v₁ u₁
    rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply] at hibp
    have hae_L : (fun t ↦ wkpIntervalDeriv a b 4 (ju + 1) u t * wkpIntervalDeriv a b m jv v t) =ᵐ[
        volume.restrict (Ioo a b)]
        fun t ↦ TauCeti.W1p.intervalRepresentativeL hab v₁ (projIcc a b hab.le t) *
          TauCeti.W1p.gradient u₁ t := by
      rw [hu_grad, hv_val]
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab v₁] with t ht
      rw [ht]; ring
    have hae_R : (fun t ↦ wkpIntervalDeriv a b 4 ju u t * wkpIntervalDeriv a b m (jv + 1) v t) =ᵐ[
        volume.restrict (Ioo a b)]
        fun t ↦ TauCeti.W1p.gradient v₁ t *
          TauCeti.W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le t) := by
      rw [hu_val, hv_grad]
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u₁] with t ht
      rw [ht]; ring
    rw [integral_congr_ae hae_L, integral_congr_ae hae_R,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      hibp, hu_tr, hv_tr]
    ring
  have h1 := step_ibp 3 0 (by omega) (by omega)
  have h2 := step_ibp 2 1 (by omega) (by omega)
  linarith

private lemma wkpIntervalTrace_restrictL_eq {a b c d : ℝ} (hab : a < b) (hca : a ≤ c)
    (hcd : c < d) (hdb : d ≤ b) (m j : ℕ) (hjm : j < m)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) (p : Icc c d) :
    wkpIntervalTrace hcd m j
      (TauCeti.Wkp.restrictL (show (⟨Ioo c d, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤
        ⟨Ioo a b, isOpen_Ioo⟩ from Ioo_subset_Ioo hca hdb) m u) p =
      wkpIntervalTrace hab m j u ⟨p.1, hca.trans p.2.1, p.2.2.trans hdb⟩ := by
  let w₁ : C(Icc c d, ℝ) := wkpIntervalTrace hcd m j
    (TauCeti.Wkp.restrictL (Ioo_subset_Ioo hca hdb) m u)
  let w₂ : C(Icc c d, ℝ) :=
    (wkpIntervalTrace hab m j u).comp
      ⟨fun q : Icc c d ↦ ⟨q.1, hca.trans q.2.1, q.2.2.trans hdb⟩,
        continuous_subtype_val.subtype_mk _⟩
  suffices h : w₁ = w₂ from congrFun (congrArg DFunLike.coe h) p
  have hae1 := wkpIntervalDeriv_ae_eq_wkpIntervalTrace hcd m j hjm
    (TauCeti.Wkp.restrictL (Ioo_subset_Ioo hca hdb) m u)
  have hae2 := wkpIntervalDeriv_restrictL_ae hca hdb m j hjm.le u
  have hae3 : (wkpIntervalDeriv a b m j u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)]
      fun t ↦ wkpIntervalTrace hab m j u (projIcc a b hab.le t) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hca hdb)
      (wkpIntervalDeriv_ae_eq_wkpIntervalTrace hab m j hjm u)
  have hae_eq : (fun t ↦ w₁ (projIcc c d hcd.le t)) =ᵐ[volume.restrict (Ioo c d)]
      fun t ↦ w₂ (projIcc c d hcd.le t) := by
    filter_upwards [hae1, hae2, hae3, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 ht
    have hcd_eq : (projIcc c d hcd.le t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem hcd.le (Ioo_subset_Icc_self ht))
    have hab_eq : (projIcc a b hab.le t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem hab.le (Ioo_subset_Icc_self (Ioo_subset_Ioo hca hdb ht)))
    have hsub : (⟨(projIcc c d hcd.le t).1,
        hca.trans (projIcc c d hcd.le t).2.1,
        (projIcc c d hcd.le t).2.2.trans hdb⟩ : Icc a b) = projIcc a b hab.le t :=
      Subtype.ext (hcd_eq.trans hab_eq.symm)
    calc w₁ (projIcc c d hcd.le t)
        = wkpIntervalDeriv c d m j (TauCeti.Wkp.restrictL (Ioo_subset_Ioo hca hdb) m u) t := h1.symm
      _ = wkpIntervalDeriv a b m j u t := h2
      _ = wkpIntervalTrace hab m j u (projIcc a b hab.le t) := h3
      _ = w₂ (projIcc c d hcd.le t) := by dsimp [w₂]; rw [hsub]
  ext q
  by_contra hne
  have hopen : IsOpen (Ioo c d ∩ {t : ℝ | w₁ (projIcc c d hcd.le t) ≠
      w₂ (projIcc c d hcd.le t)}) :=
    isOpen_Ioo.inter (isOpen_ne_fun (w₁.continuous.comp continuous_projIcc)
      (w₂.continuous.comp continuous_projIcc))
  have hnonempty : (Ioo c d ∩ {t : ℝ | w₁ (projIcc c d hcd.le t) ≠
      w₂ (projIcc c d hcd.le t)}).Nonempty := by
    have hcont : Continuous (fun t : ℝ ↦ w₁ (projIcc c d hcd.le t) -
        w₂ (projIcc c d hcd.le t)) :=
      (w₁.continuous.comp continuous_projIcc).sub (w₂.continuous.comp continuous_projIcc)
    have hq_ne : w₁ (projIcc c d hcd.le q.1) - w₂ (projIcc c d hcd.le q.1) ≠ 0 := by
      rw [projIcc_of_mem hcd.le q.2]; exact sub_ne_zero.mpr hne
    have hnhds : ∀ᶠ t in 𝓝 q.1, w₁ (projIcc c d hcd.le t) - w₂ (projIcc c d hcd.le t) ≠ 0 :=
      hcont.continuousAt.eventually_ne hq_ne
    have hmem_closure : q.1 ∈ closure (Ioo c d) := by rw [closure_Ioo hcd.ne]; exact q.2
    obtain ⟨t, ht_ne, ht_Ioo⟩ := mem_closure_iff_nhds.mp hmem_closure _ hnhds
    exact ⟨t, ht_Ioo, sub_ne_zero.mp ht_ne⟩
  have hpos : 0 < volume (Ioo c d ∩ {t : ℝ | w₁ (projIcc c d hcd.le t) ≠
      w₂ (projIcc c d hcd.le t)}) := hopen.measure_pos volume hnonempty
  have hzero : volume (Ioo c d ∩ {t : ℝ | w₁ (projIcc c d hcd.le t) ≠
      w₂ (projIcc c d hcd.le t)}) = 0 := by
    have h' : volume.restrict (Ioo c d) {t : ℝ | w₁ (projIcc c d hcd.le t) ≠
        w₂ (projIcc c d hcd.le t)} = 0 := ae_iff.mp hae_eq
    rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at h'
    exact h'
  exact hpos.ne' hzero

/-- Mixed-order fourth-order broken consistency: for a global function `u ∈ W^{4, 2}(a, b)`
and any broken test function `v ∈ BrokenHs hx s` with `s > 7/2`,
`∫_a^b u'''' v = ∑_i ∫_{I_i} u'' v'' + ∑_n u'''(x_n)[v(x_n)] - ∑_n u''(x_n)[v'(x_n)]`. -/
theorem mixed_sum_fourthDeriv_eq_bilinear {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 7 / 2 < s)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4)
    (v : BrokenHs hx s) :
    let hab := hx.lt_of_pos (NeZero.pos N)
    ∫ t in Ioo a b, wkpIntervalDeriv a b 4 4 u t * v.1 t =
      (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv a b 4 2 u t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) +
      (∑ n : Fin (N + 1),
        wkpIntervalTrace hab 4 3 u ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ *
          nodeJump hx 0 n v) -
      (∑ n : Fin (N + 1),
        wkpIntervalTrace hab 4 2 u ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ *
          nodeJump hx 1 n v) := by
  intro hab
  have hfl3 : 3 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hint_glob : IntegrableOn (fun t ↦ wkpIntervalDeriv a b 4 4 u t * v.1 t) (Ioo a b) volume :=
    (Lp.memLp (wkpIntervalDeriv a b 4 4 u)).integrable_mul (Lp.memLp v.1)
  have hsplit : ∫ t in Ioo a b, wkpIntervalDeriv a b 4 4 u t * v.1 t =
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv a b 4 4 u t * v.1 t := by
    rw [← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
      sum_setIntegral_Ioo_eq_biUnion hx hint_glob]
  rw [hsplit]
  have hcell_ibp : ∀ i : Fin N,
      ∫ t in Ioo (x i.castSucc) (x i.succ), wkpIntervalDeriv a b 4 4 u t * v.1 t =
        (∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv a b 4 2 u t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) +
        (wkpIntervalTrace hab 4 3 u ⟨x i.succ, hx.isIntervalSubdivision.mem_Icc i.succ⟩ *
            brokenCellTrace hx 0 i v
              ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
          wkpIntervalTrace hab 4 3 u ⟨x i.castSucc, hx.isIntervalSubdivision.mem_Icc i.castSucc⟩ *
            brokenCellTrace hx 0 i v
              ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) -
        (wkpIntervalTrace hab 4 2 u ⟨x i.succ, hx.isIntervalSubdivision.mem_Icc i.succ⟩ *
            brokenCellTrace hx 1 i v
              ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
          wkpIntervalTrace hab 4 2 u ⟨x i.castSucc, hx.isIntervalSubdivision.mem_Icc i.castSucc⟩ *
            brokenCellTrace hx 1 i v
              ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) := by
    intro i
    have hlt := hx.apply_castSucc_lt_succ i
    have hca : a ≤ x i.castSucc := (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
    have hdb : x i.succ ≤ b := (hx.isIntervalSubdivision.mem_Icc i.succ).2
    let ui := TauCeti.Wkp.restrictL (show (⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ :
      TopologicalSpace.Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from Ioo_subset_Ioo hca hdb) 4 u
    have hibp := mixed_setIntegral_fourthDeriv_mul_eq_ibp hlt (by omega : 2 ≤ ⌊s⌋₊) ui
      (brokenCell hx i v).1
    have hL : ∫ t in Ioo (x i.castSucc) (x i.succ), wkpIntervalDeriv a b 4 4 u t * v.1 t =
        ∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 4 ui t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 t := by
      refine integral_congr_ae ?_
      filter_upwards [wkpIntervalDeriv_restrictL_ae hca hdb 4 4 le_rfl u,
        brokenCell_value_ae_eq hx i v] with t h1 h2
      rw [h1, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, h2]
    have hR : ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 2 ui t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t =
        ∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv a b 4 2 u t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t := by
      refine integral_congr_ae ?_
      filter_upwards [wkpIntervalDeriv_restrictL_ae hca hdb 4 2 (by omega) u] with t h1
      rw [h1]
    have ht3R := wkpIntervalTrace_restrictL_eq hab hca hlt hdb 4 3 (by omega) u
      ⟨x i.succ, right_mem_Icc.mpr hlt.le⟩
    have ht3L := wkpIntervalTrace_restrictL_eq hab hca hlt hdb 4 3 (by omega) u
      ⟨x i.castSucc, left_mem_Icc.mpr hlt.le⟩
    have ht2R := wkpIntervalTrace_restrictL_eq hab hca hlt hdb 4 2 (by omega) u
      ⟨x i.succ, right_mem_Icc.mpr hlt.le⟩
    have ht2L := wkpIntervalTrace_restrictL_eq hab hca hlt hdb 4 2 (by omega) u
      ⟨x i.castSucc, left_mem_Icc.mpr hlt.le⟩
    rw [hL, hibp, hR]
    simp only [brokenCellTrace_def, LinearMap.comp_apply,
      intervalHsTrace_of_lt hlt (by omega : 0 < ⌊s⌋₊),
      intervalHsTrace_of_lt hlt (by omega : 1 < ⌊s⌋₊)]
    change _ + (wkpIntervalTrace hlt 4 3 ui _ * _ - wkpIntervalTrace hlt 4 3 ui _ * _) -
      (wkpIntervalTrace hlt 4 2 ui _ * _ - wkpIntervalTrace hlt 4 2 ui _ * _) = _
    rw [ht3R, ht3L, ht2R, ht2L]
  have hbdry : ∀ (j k : ℕ),
      (∑ i : Fin N,
        (wkpIntervalTrace hab 4 j u ⟨x i.succ, hx.isIntervalSubdivision.mem_Icc i.succ⟩ *
            brokenCellTrace hx k i v
              ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
          wkpIntervalTrace hab 4 j u ⟨x i.castSucc, hx.isIntervalSubdivision.mem_Icc i.castSucc⟩ *
            brokenCellTrace hx k i v
              ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) =
      ∑ n : Fin (N + 1),
        wkpIntervalTrace hab 4 j u ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ *
          nodeJump hx k n v := by
    intro j k
    let pL : Fin N → ℝ := fun i ↦
      wkpIntervalTrace hab 4 j u ⟨x i.castSucc, hx.isIntervalSubdivision.mem_Icc i.castSucc⟩
    let pR : Fin N → ℝ := fun i ↦
      wkpIntervalTrace hab 4 j u ⟨x i.succ, hx.isIntervalSubdivision.mem_Icc i.succ⟩
    let qL : Fin N → ℝ := fun i ↦
      brokenCellTrace hx k i v ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
    let qR : Fin N → ℝ := fun i ↦
      brokenCellTrace hx k i v ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
    change (∑ i : Fin N, (pR i * qR i - pL i * qL i)) = _
    rw [sum_cell_boundary_eq_jump_avg pL pR qL qR]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [nodeJump_def]
    by_cases hn0 : n.1 = 0
    · have hn_eq : n = 0 := Fin.ext hn0
      subst hn_eq
      simp only [Fin.val_zero, ↓reduceDIte, LinearMap.neg_apply, brokenTraceRight_apply, pL, qL]
      rfl
    · by_cases hnN : n.1 < N
      · simp only [hn0, hnN, ↓reduceDIte, LinearMap.sub_apply, brokenTraceLeft_apply,
          brokenTraceRight_apply, pL, pR, qL, qR]
        have h1 : (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N).succ = n :=
          Fin.ext (by simp; omega)
        have h2 : (⟨n.1, hnN⟩ : Fin N).castSucc = n := Fin.ext rfl
        have hp_eq : wkpIntervalTrace hab 4 j u
              ⟨x (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N).succ,
                hx.isIntervalSubdivision.mem_Icc _⟩ =
            wkpIntervalTrace hab 4 j u ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ := by
          congr 1; exact Subtype.ext (congrArg x h1)
        have hp_eq' : wkpIntervalTrace hab 4 j u
              ⟨x (⟨n.1, hnN⟩ : Fin N).castSucc, hx.isIntervalSubdivision.mem_Icc _⟩ =
            wkpIntervalTrace hab 4 j u ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ := by
          exact congrArg (wkpIntervalTrace hab 4 j u) (Subtype.ext (congrArg x h2))
        rw [hp_eq, hp_eq']; ring
      · have hn_eq : n = Fin.last N := Fin.ext (by
          rw [Fin.val_last]; have := n.2; omega)
        subst hn_eq
        simp only [Fin.val_last, NeZero.ne N, lt_self_iff_false, ↓reduceDIte,
          brokenTraceLeft_apply, pR, qR]
        have h1 : (⟨N - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ = Fin.last N :=
          Fin.ext (by simp; have := NeZero.pos N; omega)
        have hp_eq : wkpIntervalTrace hab 4 j u
              ⟨x (⟨N - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ,
                hx.isIntervalSubdivision.mem_Icc _⟩ =
            wkpIntervalTrace hab 4 j u
              ⟨x (Fin.last N), hx.isIntervalSubdivision.mem_Icc (Fin.last N)⟩ := by
          congr 1; exact Subtype.ext (congrArg x h1)
        rw [hp_eq]
  calc ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ), wkpIntervalDeriv a b 4 4 u t * v.1 t
      = ∑ i : Fin N,
          ((∫ t in Ioo (x i.castSucc) (x i.succ),
              wkpIntervalDeriv a b 4 2 u t *
                wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) +
            (wkpIntervalTrace hab 4 3 u ⟨x i.succ, hx.isIntervalSubdivision.mem_Icc i.succ⟩ *
                brokenCellTrace hx 0 i v
                  ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
              wkpIntervalTrace hab 4 3 u
                  ⟨x i.castSucc, hx.isIntervalSubdivision.mem_Icc i.castSucc⟩ *
                brokenCellTrace hx 0 i v
                  ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) -
            (wkpIntervalTrace hab 4 2 u ⟨x i.succ, hx.isIntervalSubdivision.mem_Icc i.succ⟩ *
                brokenCellTrace hx 1 i v
                  ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
              wkpIntervalTrace hab 4 2 u
                  ⟨x i.castSucc, hx.isIntervalSubdivision.mem_Icc i.castSucc⟩ *
                brokenCellTrace hx 1 i v
                  ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) :=
        Finset.sum_congr rfl fun i _ ↦ hcell_ibp i
    _ = (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv a b 4 2 u t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) +
        (∑ i : Fin N,
          (wkpIntervalTrace hab 4 3 u ⟨x i.succ, hx.isIntervalSubdivision.mem_Icc i.succ⟩ *
              brokenCellTrace hx 0 i v
                ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
            wkpIntervalTrace hab 4 3 u
                ⟨x i.castSucc, hx.isIntervalSubdivision.mem_Icc i.castSucc⟩ *
              brokenCellTrace hx 0 i v
                ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) -
        (∑ i : Fin N,
          (wkpIntervalTrace hab 4 2 u ⟨x i.succ, hx.isIntervalSubdivision.mem_Icc i.succ⟩ *
              brokenCellTrace hx 1 i v
                ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
            wkpIntervalTrace hab 4 2 u
                ⟨x i.castSucc, hx.isIntervalSubdivision.mem_Icc i.castSucc⟩ *
              brokenCellTrace hx 1 i v
                ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = _ := by rw [hbdry 3 0, hbdry 2 1]

/-- Consistency of `rosenauBilinear` on `BrokenHs hx s` (`4 ≤ s`): for a clamped global function
`u ∈ IntervalHs a b s` and any `v ∈ BrokenHs hx s`,
`rosenauBilinear hx β σ₀ σ₁ (brokenHsOfGlobal hx s u) v = ∑_i ∫_{I_i} u'''' v`. -/
theorem rosenauBilinear_consistency {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} (hs : 4 ≤ s)
    (u : IntervalHs a b s)
    (hua0 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub0 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hua1 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub1 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (v : BrokenHs hx s) :
    rosenauBilinear hx β σ₀ σ₁ (brokenHsOfGlobal hx s u) v =
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 4
          (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t * v.1 t := by
  obtain ⟨hj0, hj1⟩ := nodeJump_brokenHsOfGlobal_clamped_eq_zero hx hs u hua0 hub0 hua1 hub1
  have hcons := biharmonicIPBilinear_consistency hx (-1) 0 0 hs u hua0 hub0 hua1 hub1 v
  rw [rosenauBilinear_apply]
  rw [biharmonicIPBilinear_apply] at hcons
  have hpen : ∑ n : Fin (N + 1),
      (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n (brokenHsOfGlobal hx s u) * nodeJump hx 0 n v) +
        σ₁ / meshSize hx * (nodeJump hx 1 n (brokenHsOfGlobal hx s u) * nodeJump hx 1 n v)) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [hj0 n, hj1 n]; ring
  have hsum3 : ∑ n : Fin (N + 1),
      (nodeAvg hx 3 n (brokenHsOfGlobal hx s u) * nodeJump hx 0 n v +
        nodeAvg hx 3 n v * nodeJump hx 0 n (brokenHsOfGlobal hx s u)) =
      ∑ n : Fin (N + 1),
        (nodeAvg hx 3 n (brokenHsOfGlobal hx s u) * nodeJump hx 0 n v -
          (-1 : ℝ) * (nodeAvg hx 3 n v * nodeJump hx 0 n (brokenHsOfGlobal hx s u))) :=
    Finset.sum_congr rfl fun n _ ↦ by ring
  have hsum2 : ∑ n : Fin (N + 1),
      (nodeAvg hx 2 n (brokenHsOfGlobal hx s u) * nodeJump hx 1 n v +
        nodeAvg hx 2 n v * nodeJump hx 1 n (brokenHsOfGlobal hx s u)) =
      ∑ n : Fin (N + 1),
        (nodeAvg hx 2 n (brokenHsOfGlobal hx s u) * nodeJump hx 1 n v -
          (-1 : ℝ) * (nodeAvg hx 2 n v * nodeJump hx 1 n (brokenHsOfGlobal hx s u))) :=
    Finset.sum_congr rfl fun n _ ↦ by ring
  simp only [zero_mul, add_zero, Finset.sum_const_zero] at hcons
  rw [hpen, add_zero, hsum3, hsum2]
  exact hcons

end Papers.arxiv_1911_12795
