/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, Rémy Sanchis,
   "Agglomeration in a preferential attachment random graph with edge-steps",
   arXiv:1901.02486 (v1), https://arxiv.org/abs/1901.02486. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1901_02486.TriangleBounds

/-!
# Expected Number of Triangles in Preferential Attachment with Edge-Steps

This module proves Proposition 4.2 (`\label{prop:exptriangle}`, `clus_arxiv.tex:400–778`) of
Alves–Ribeiro–Sanchis (`arXiv:1901.02486v1`): for every `0 ≤ p ≤ 1`, there exists `C > 0` such that
for all `t ≥ 2`,
`∫ ω, (numTriangles (paGraph p t ω) : ℝ) ∂paMeasure ≤ C * (t : ℝ) ^ (3 * alpha p) *
(Real.log (t : ℝ)) ^ 8`.

## Main declarations

* `numTriangles_paGraph_le`: combinatorial injection of triangles in `paGraph p t ω` into ordered
  vertex triples `1 ≤ i < j < k ≤ t` (`Triples t`).
* `prop_expected_triangles`: Proposition 4.2 (`\label{prop:exptriangle}`) bounding the expected
  triangle count `𝔼[𝒯(G_t)]` by `C t^{3α} (log t)^8`.

## Source correspondence

Compiled source `clus_arxiv.tex`:
* Section 4 (`\label{prop:exptriangle}`, lines 400–778): `numTriangles_paGraph_le`,
  `prop_expected_triangles`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph Function BigOperators

namespace Papers.arxiv_1901_02486

private lemma integrable_finset_sum_mem {ι : Type*} (I : Finset ι)
    (f : ι → PAOmega → ℝ) (hf : ∀ i ∈ I, Integrable (f i) paMeasure) :
    Integrable (fun ω ↦ ∑ i ∈ I, f i ω) paMeasure := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I' hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x I')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_mem {ι : Type*} (I : Finset ι)
    (A : Set PAOmega) (f : ι → PAOmega → ℝ)
    (hf : ∀ i ∈ I, Integrable (f i) paMeasure) :
    ∫ ω in A, ∑ i ∈ I, f i ω ∂paMeasure = ∑ i ∈ I, ∫ ω in A, f i ω ∂paMeasure := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I' hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [integral_add (hf x (Finset.mem_insert_self x I')).integrableOn
      (integrable_finset_sum_mem I' f
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).integrableOn,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Combinatorial Injection from Triangles to Ordered Vertex Triples -/

/-- Every triangle in `paGraph p t ω` (`1 ≤ t`) corresponds to an ordered vertex triple
`1 ≤ i < j < k ≤ t` in `Triples t`. -/
lemma numTriangles_paGraph_le (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    (numTriangles (paGraph p t ω) : ℝ) ≤
      ∑ x ∈ Triples t,
        adjInd p t x.1 x.2.1 ω * adjInd p t x.2.1 x.2.2 ω * adjInd p t x.1 x.2.2 ω := by
  classical
  let S_tri : Set (Finset ℕ) :=
    {s : Finset ℕ | s.card = 3 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (paGraph p t ω).Adj u v}
  let F_tri : Finset (ℕ × ℕ × ℕ) :=
    (Triples t).filter fun x ↦
      (paGraph p t ω).Adj x.1 x.2.1 ∧ (paGraph p t ω).Adj x.2.1 x.2.2 ∧
        (paGraph p t ω).Adj x.1 x.2.2
  let toFinset : ℕ × ℕ × ℕ → Finset ℕ := fun x ↦ {x.1, x.2.1, x.2.2}
  have hV_sub : V(paGraph p t ω) ⊆ Set.Icc 1 t := by
    rw [paGraph_vertexSet p ht ω]
    exact Set.Icc_subset_Icc_right (paNumVertices_le p ht ω)
  have hsub : S_tri ⊆ (F_tri.image toFinset : Set (Finset ℕ)) := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.1
    have hsort : ∃ i j k : ℕ, i < j ∧ j < k ∧ ({a, b, c} : Finset ℕ) = {i, j, k} := by
      rcases lt_trichotomy a b with hab_lt | rfl | hba_lt
      · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
        · exact ⟨a, b, c, hab_lt, hbc_lt, rfl⟩
        · exact absurd rfl hbc
        · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
          · refine ⟨a, c, b, hac_lt, hcb_lt, ?_⟩
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · exact absurd rfl hac
          · refine ⟨c, a, b, hca_lt, hab_lt, ?_⟩
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact absurd rfl hab
      · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
        · refine ⟨b, a, c, hba_lt, hac_lt, ?_⟩
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · exact absurd rfl hac
        · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
          · refine ⟨b, c, a, hbc_lt, hca_lt, ?_⟩
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · exact absurd rfl hbc
          · refine ⟨c, b, a, hcb_lt, hba_lt, ?_⟩
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨i, j, k, hij, hjk, heq_s⟩ := hsort
    have hadj_ij : (paGraph p t ω).Adj i j := by
      apply hs.2 i _ j _ (by omega) <;> rw [heq_s] <;> simp
    have hadj_jk : (paGraph p t ω).Adj j k := by
      apply hs.2 j _ k _ (by omega) <;> rw [heq_s] <;> simp
    have hadj_ik : (paGraph p t ω).Adj i k := by
      apply hs.2 i _ k _ (by omega) <;> rw [heq_s] <;> simp
    have hi_mem : i ∈ Finset.Icc 1 t :=
      Finset.mem_Icc.mpr (hV_sub hadj_ij.left_mem)
    have hj_mem : j ∈ Finset.Icc 1 t :=
      Finset.mem_Icc.mpr (hV_sub hadj_ij.right_mem)
    have hk_mem : k ∈ Finset.Icc 1 t :=
      Finset.mem_Icc.mpr (hV_sub hadj_jk.right_mem)
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, F_tri, triples_def,
      Finset.mem_filter, Finset.mem_product]
    exact ⟨(i, j, k), ⟨⟨⟨hi_mem, hj_mem, hk_mem⟩, hij, hjk⟩, hadj_ij, hadj_jk, hadj_ik⟩,
      heq_s.symm⟩
  have hncard : S_tri.ncard ≤ F_tri.card := by
    calc S_tri.ncard ≤ (F_tri.image toFinset : Set (Finset ℕ)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (F_tri.image toFinset).card := Set.ncard_coe_finset _
      _ ≤ F_tri.card := Finset.card_image_le
  rw [numTriangles_def]
  have hcast : (S_tri.ncard : ℝ) ≤ (F_tri.card : ℝ) := Nat.cast_le.mpr hncard
  refine hcast.trans_eq ?_
  dsimp [F_tri]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [adjInd_def]
  split_ifs <;> simp_all

/-! ### Main Expected-Triangles Theorem (`\label{prop:exptriangle}`) -/

/-- **Expected number of triangles (`\label{prop:exptriangle}`, `clus_arxiv.tex:400–778`)**:
for every `0 ≤ p ≤ 1`, there exists a constant `C > 0` such that for all `t ≥ 2`,
`𝔼[𝒯(G_t)] ≤ C t^{3α} (log t)^8`. -/
theorem prop_expected_triangles {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t : ℕ, 2 ≤ t →
        ∫ ω, (numTriangles (paGraph p t ω) : ℝ) ∂paMeasure ≤
          C * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
  classical
  rcases hp0.eq_or_lt with rfl | hp0'
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := by omega
    have hB_meas : MeasurableSet (Set.Iic (0 : ℝ))ᶜ := (measurableSet_Iic (a := (0 : ℝ))).compl
    have hprob1 := paMeasure_real_forall_coord_zero hB_meas
      (by
        convert unitUniform_gt_p le_rfl zero_le_one using 2
        · ext x; simp
        · norm_num) t
    have hE_meas : MeasurableSet
        {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ (Set.Iic (0 : ℝ))ᶜ} := by
      rw [show {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ (Set.Iic (0 : ℝ))ᶜ} =
          ⋂ s ∈ Finset.Ico 1 t, (fun ω : PAOmega ↦ ω (s, 0)) ⁻¹' (Set.Iic (0 : ℝ))ᶜ by
        ext ω; simp]
      exact Finset.measurableSet_biInter _ fun s _ ↦ (measurable_pi_apply (s, 0)) hB_meas
    have hcompl0 : paMeasure
        {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ (Set.Iic (0 : ℝ))ᶜ}ᶜ = 0 := by
      have hsum := (measureReal_add_measureReal_compl (μ := paMeasure) hE_meas).trans probReal_univ
      have hmr0 : paMeasure.real
          {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ (Set.Iic (0 : ℝ))ᶜ}ᶜ = 0 := by
        linarith [hprob1]
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hmr0
      exact hmr0.resolve_right (measure_ne_top _ _)
    have hae : (fun ω ↦ (numTriangles (paGraph 0 t ω) : ℝ)) =ᵐ[paMeasure] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) hcompl0
      intro hforall
      apply hω
      have hn1 := paNumVertices_p_zero_eq_one ht1 (fun s hs ↦ hforall s hs)
      simp [paGraph_p_zero_numTriangles_eq_zero ht1 hn1]
    rw [integral_eq_zero_of_ae hae]
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have hlog_nonneg : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr ht1)
    positivity
  rcases hp1.eq_or_lt with rfl | hp1'
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := by omega
    have hB_meas : MeasurableSet (Set.Iic (1 : ℝ)) := measurableSet_Iic
    have hprob1 := paMeasure_real_forall_coord_zero hB_meas
      (unitUniform_le_p zero_le_one le_rfl) t
    have hE_meas : MeasurableSet
        {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ Set.Iic (1 : ℝ)} := by
      rw [show {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ Set.Iic (1 : ℝ)} =
          ⋂ s ∈ Finset.Ico 1 t, (fun ω : PAOmega ↦ ω (s, 0)) ⁻¹' Set.Iic (1 : ℝ) by
        ext ω; simp]
      exact Finset.measurableSet_biInter _ fun s _ ↦ (measurable_pi_apply (s, 0)) hB_meas
    have hcompl0 :
        paMeasure {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ Set.Iic (1 : ℝ)}ᶜ = 0 := by
      have hsum := (measureReal_add_measureReal_compl (μ := paMeasure) hE_meas).trans probReal_univ
      have hmr0 : paMeasure.real
          {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ Set.Iic (1 : ℝ)}ᶜ = 0 := by
        linarith [hprob1]
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hmr0
      exact hmr0.resolve_right (measure_ne_top _ _)
    have hae : (fun ω ↦ (numTriangles (paGraph 1 t ω) : ℝ)) =ᵐ[paMeasure] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) hcompl0
      intro hforall
      apply hω
      have htree := (paGraph_p_one_tree_invariants ht1 (fun s hs ↦ hforall s hs)).2
      simp [isTreeStepEdges_numTriangles_eq_zero ht1 htree]
    rw [integral_eq_zero_of_ae hae]
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have hlog_nonneg : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr ht1)
    positivity
  obtain ⟨Ca1, hCa1, h_arr1⟩ := sum_inv_pow_numVertices_add_le hp0' hp1'
  obtain ⟨Ca2, hCa2, h_arr2⟩ := sum_inv_pow_two_numVertices_le hp0' hp1'
  let L2 : ℝ := 1 + 2 / Real.log 2
  let P1 : ℝ := 1 + 1 / (1 - p)
  let P2 : ℝ := 2 + 1 / (1 - p)
  let Cp : ℝ := constCp p
  have hL2 : 0 < L2 := by dsimp [L2]; have := Real.log_pos one_lt_two; positivity
  have hP1 : 0 < P1 := by dsimp [P1]; have : 0 < 1 - p := sub_pos.mpr hp1'; positivity
  have hP2 : 0 < P2 := by dsimp [P2]; have : 0 < 1 - p := sub_pos.mpr hp1'; positivity
  have hCp : 0 < Cp := constCp_pos hp0'.le hp1'.le
  let K_T1 : ℝ := L2 ^ 2 * (1 / (Real.log 2) ^ 6)
  let K_bad : ℝ := 3 * (1 / (Real.log 2) ^ 8)
  let K_0 : ℝ := 4 * Cp ^ 6 * P1 ^ 3 * (P1 * L2 ^ 2)
  let K_1a : ℝ := 4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2) * (1 / Real.log 2)
  let K_1b : ℝ := 4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2) * (1 / Real.log 2)
  let K_2 : ℝ := 4 * 36 * Ca2 * Cp ^ 4 * P1 * (P1 * L2 ^ 2) * (1 / (Real.log 2) ^ 2)
  refine ⟨K_T1 + K_bad + K_0 + K_1a + 2 * K_1b + 2 * K_2, by positivity, ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogt : Real.log 2 ≤ Real.log (t : ℝ) :=
    Real.log_le_log zero_lt_two (Nat.cast_le.mpr ht)
  let triInd : ℕ × ℕ × ℕ → PAOmega → ℝ := fun x ω ↦
    if (paGraph p t ω).Adj x.1 x.2.1 ∧ (paGraph p t ω).Adj x.2.1 x.2.2 ∧
        (paGraph p t ω).Adj x.1 x.2.2
    then (1 : ℝ) else 0
  have h_num_int : Integrable (fun ω ↦ (numTriangles (paGraph p t ω) : ℝ)) paMeasure := by
    have hfin : SimpleAdapted (paFiltration t) (fun ω ↦ (numTriangles (paGraph p t ω) : ℝ)) := by
      have heq : (fun ω : PAOmega ↦ (numTriangles (paGraph p t ω) : ℝ)) =
          fun ω ↦ (numTriangles (paState p t ω).1 : ℝ) := by ext ω; rw [paGraph_def]
      rw [heq]; exact (paState_simpleAdapted p t).comp fun st ↦ (numTriangles st.1 : ℝ)
    exact hfin.integrable_paMeasure (paFiltration.le t)
  have h_triInd_int : ∀ x : ℕ × ℕ × ℕ, Integrable (triInd x) paMeasure := by
    intro x
    have hfin : SimpleAdapted (paFiltration t) (triInd x) := by
      have heq : triInd x = fun ω ↦
          if (paState p t ω).1.Adj x.1 x.2.1 ∧ (paState p t ω).1.Adj x.2.1 x.2.2 ∧
              (paState p t ω).1.Adj x.1 x.2.2
          then (1 : ℝ) else 0 := by ext ω; simp [triInd, paGraph_def]
      rw [heq]
      exact (paState_simpleAdapted p t).comp fun st ↦
        if st.1.Adj x.1 x.2.1 ∧ st.1.Adj x.2.1 x.2.2 ∧ st.1.Adj x.1 x.2.2
        then (1 : ℝ) else 0
    exact hfin.integrable_paMeasure (paFiltration.le t)
  have h_triInd_eq : ∀ x ω,
      triInd x ω = adjInd p t x.1 x.2.1 ω * adjInd p t x.2.1 x.2.2 ω * adjInd p t x.1 x.2.2 ω :=
    fun x ω ↦ by
      dsimp [triInd]; simp only [adjInd_def]
      split_ifs <;> simp_all
  -- Step 1: Bound `𝔼[numTriangles]` via `Triples t` and split into `T1Set` + `T2Set`
  have h_split_triples : ∫ ω, (numTriangles (paGraph p t ω) : ℝ) ∂paMeasure ≤
      (∑ x ∈ T1Set p t, ∫ ω, triInd x ω ∂paMeasure) +
      (∑ x ∈ T2Set p t, ∫ ω, triInd x ω ∂paMeasure) := by
    have h1 : ∫ ω, (numTriangles (paGraph p t ω) : ℝ) ∂paMeasure ≤
        ∫ ω, ∑ x ∈ Triples t, triInd x ω ∂paMeasure :=
      integral_mono h_num_int (integrable_finset_sum_mem _ _ fun x _ ↦ h_triInd_int x)
        (fun ω ↦ (numTriangles_paGraph_le p ht1 ω).trans_eq
          (Finset.sum_congr rfl fun x _ ↦ (h_triInd_eq x ω).symm))
    rw [← setIntegral_univ (f := fun ω ↦ ∑ x ∈ Triples t, triInd x ω),
      integral_finset_sum_mem (Triples t) Set.univ triInd fun x _ ↦ h_triInd_int x] at h1
    simp_rw [setIntegral_univ] at h1
    refine h1.trans_eq ?_
    rw [t1Set_def, t2Set_def]
    simp_rw [← not_le]
    exact (Finset.sum_filter_add_sum_filter_not (Triples t)
      (fun x ↦ (x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ) ≤ (t : ℝ) ^ (3 * alpha p))
      (fun x ↦ ∫ ω, triInd x ω ∂paMeasure)).symm
  -- Step 2: Deterministic bound on `T1Set p t`
  have h_T1_bound : ∑ x ∈ T1Set p t, ∫ ω, triInd x ω ∂paMeasure ≤
      K_T1 * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
    have hterm : ∀ x ∈ T1Set p t, ∫ ω, triInd x ω ∂paMeasure ≤ 1 := by
      intro x _
      have hle1 : ∫ ω, triInd x ω ∂paMeasure ≤ ∫ _ω : PAOmega, (1 : ℝ) ∂paMeasure :=
        integral_mono (h_triInd_int x) (integrable_const (1 : ℝ))
          (fun ω ↦ by dsimp [triInd]; split_ifs <;> norm_num)
      simpa [probReal_univ] using hle1
    have hsum1 : ∑ x ∈ T1Set p t, ∫ ω, triInd x ω ∂paMeasure ≤ ((T1Set p t).card : ℝ) := by
      calc ∑ x ∈ T1Set p t, ∫ ω, triInd x ω ∂paMeasure
          ≤ ∑ _x ∈ T1Set p t, (1 : ℝ) := Finset.sum_le_sum hterm
        _ = ((T1Set p t).card : ℝ) := by simp
    have hcard := card_T1Set_le p ht
    have hup := rpow_mul_log_pow_le_target (p := p) (t := t) (m := 2)
      (a := 3 * alpha p) ht le_rfl (by omega)
    calc ∑ x ∈ T1Set p t, ∫ ω, triInd x ω ∂paMeasure
        ≤ L2 ^ 2 * ((t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 2) := by
          linarith [hsum1.trans hcard]
      _ ≤ L2 ^ 2 * ((1 / (Real.log 2) ^ (8 - 2)) * (t : ℝ) ^ (3 * alpha p) *
            (Real.log (t : ℝ)) ^ 8) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ = K_T1 * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
          dsimp [K_T1]; norm_num; ring
  -- Step 3: For each `x = (i, j, k) ∈ T2Set p t`, split on `GoodUpTo` vs `(GoodUpTo)ᶜ`
  have hT2_card : ((T2Set p t).card : ℝ) ≤ (t : ℝ) ^ 3 := by
    have hsub : T2Set p t ⊆ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) := by
      intro x hx
      rw [t2Set_def, triples_def] at hx
      simp only [Finset.mem_filter] at hx; exact hx.1.1
    have hc : (T2Set p t).card ≤ t ^ 3 := by
      calc (T2Set p t).card
          ≤ ((Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t)).card :=
            Finset.card_le_card hsub
        _ = t * (t * t) := by simp [Finset.card_product]
        _ = t ^ 3 := by ring
    exact_mod_cast hc
  have h_T2_decomp : ∀ x ∈ T2Set p t,
      ∫ ω, triInd x ω ∂paMeasure ≤
        3 * (t : ℝ) ^ (-10 : ℝ) +
        4 * ∑ s ∈ DistinctSteps t,
          (stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p false false false s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
           stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p true false false s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
           stepBar p t false s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p false true false s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
           stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t true s.2.2 x.1 x.2.2 *
            vertFactorBound p false false true s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
           stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t true s.2.2 x.1 x.2.2 *
            vertFactorBound p true false true s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
           stepBar p t true s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p true true false s.1 s.2.1 s.2.2 x.2.1 x.2.2) := by
    intro x hx
    rw [t2Set_def, triples_def] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨hi, hj, hk⟩, hij, hjk⟩, _⟩
    let i := x.1; let j := x.2.1; let k := x.2.2
    let G_good : Set PAOmega := GoodUpTo p t i j k t
    have hG_meas : MeasurableSet G_good := paFiltration.le t _ (measurableSet_goodUpTo p t i j k t)
    rw [← integral_add_compl hG_meas (h_triInd_int x)]
    have h_compl : ∫ ω in G_goodᶜ, triInd x ω ∂paMeasure ≤ 3 * (t : ℝ) ^ (-10 : ℝ) := by
      have h1 : ∫ ω in G_goodᶜ, triInd x ω ∂paMeasure ≤
          ∫ _ω in G_goodᶜ, (1 : ℝ) ∂paMeasure :=
        setIntegral_mono_ae (h_triInd_int x).integrableOn
          ((integrable_const (1 : ℝ)).integrableOn)
          (ae_of_all _ fun ω ↦ by dsimp [triInd]; split_ifs <;> norm_num)
      rw [setIntegral_const, smul_eq_mul, mul_one] at h1
      exact h1.trans (measureReal_compl_goodUpTo_le hp0' hp1' ht hi.1 hj.1 hk.1)
    let term_fn : (Bool × Bool × Bool) → (ℕ × ℕ × ℕ) → PAOmega → ℝ := fun b s ω ↦
      stepFactor p t b.1 s.1 i j ω * stepFactor p t b.2.1 s.2.1 j k ω *
        stepFactor p t b.2.2 s.2.2 i k ω
    have h_term_int : ∀ b s, Integrable (term_fn b s) paMeasure := fun b s ↦
      ((((stepFactor_simpleAdapted p t b.1 s.1 i j).mono (paFiltration.le (s.1 + 1))).mul
        ((stepFactor_simpleAdapted p t b.2.1 s.2.1 j k).mono (paFiltration.le (s.2.1 + 1)))).mul
        ((stepFactor_simpleAdapted p t b.2.2 s.2.2 i k).mono
          (paFiltration.le (s.2.2 + 1)))).integrable_paMeasure le_rfl
    have h_pt_good : ∀ ω : PAOmega, triInd x ω ≤
        ∑ s ∈ DistinctSteps t,
          (term_fn (false, false, false) s ω + term_fn (true, false, false) s ω +
           term_fn (false, true, false) s ω + term_fn (false, false, true) s ω +
           term_fn (true, false, true) s ω + term_fn (true, true, false) s ω) := by
      intro ω
      rw [h_triInd_eq x ω]
      refine (triple_adj_le_six_terms p ht1 hij hjk ω).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      have hge_ij := edgeStepPair_le_domEdgeStep p t s.1 i j ω
      have hge_jk := edgeStepPair_le_domEdgeStep p t s.2.1 j k ω
      have hge_ik := edgeStepPair_le_domEdgeStep p t s.2.2 i k ω
      have hve_ij := vertexStepPair_le_domVertexStep p t s.1 i j ω
      have hve_jk := vertexStepPair_le_domVertexStep p t s.2.1 j k ω
      have hve_ik := vertexStepPair_le_domVertexStep p t s.2.2 i k ω
      have hg0_ij := edgeStepPair_nonneg p s.1 i j ω
      have hg0_jk := edgeStepPair_nonneg p s.2.1 j k ω
      have hg0_ik := edgeStepPair_nonneg p s.2.2 i k ω
      have hv0_ij := vertexStepPair_nonneg p s.1 i j ω
      have hv0_jk := vertexStepPair_nonneg p s.2.1 j k ω
      have hv0_ik := vertexStepPair_nonneg p s.2.2 i k ω
      dsimp [term_fn]
      simp only [stepFactor_def, Bool.false_eq_true, ↓reduceIte]
      have m1 : edgeStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * edgeStepPair p s.2.2 i k ω ≤
          domEdgeStep p t s.1 i j ω * domEdgeStep p t s.2.1 j k ω * domEdgeStep p t s.2.2 i k ω :=
        mul_le_mul (mul_le_mul hge_ij hge_jk hg0_jk (domEdgeStep_nonneg p t s.1 i j ω))
          hge_ik hg0_ik (mul_nonneg (domEdgeStep_nonneg p t s.1 i j ω)
            (domEdgeStep_nonneg p t s.2.1 j k ω))
      have m2 :
          vertexStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * edgeStepPair p s.2.2 i k ω ≤
          domVertexStep p t s.1 i j ω * domEdgeStep p t s.2.1 j k ω * domEdgeStep p t s.2.2 i k ω :=
        mul_le_mul (mul_le_mul hve_ij hge_jk hg0_jk (domVertexStep_nonneg p t s.1 i j ω))
          hge_ik hg0_ik (mul_nonneg (domVertexStep_nonneg p t s.1 i j ω)
            (domEdgeStep_nonneg p t s.2.1 j k ω))
      have m3 :
          edgeStepPair p s.1 i j ω * vertexStepPair p s.2.1 j k ω * edgeStepPair p s.2.2 i k ω ≤
          domEdgeStep p t s.1 i j ω * domVertexStep p t s.2.1 j k ω * domEdgeStep p t s.2.2 i k ω :=
        mul_le_mul (mul_le_mul hge_ij hve_jk hv0_jk (domEdgeStep_nonneg p t s.1 i j ω))
          hge_ik hg0_ik (mul_nonneg (domEdgeStep_nonneg p t s.1 i j ω)
            (domVertexStep_nonneg p t s.2.1 j k ω))
      have m4 :
          edgeStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * vertexStepPair p s.2.2 i k ω ≤
          domEdgeStep p t s.1 i j ω * domEdgeStep p t s.2.1 j k ω * domVertexStep p t s.2.2 i k ω :=
        mul_le_mul (mul_le_mul hge_ij hge_jk hg0_jk (domEdgeStep_nonneg p t s.1 i j ω))
          hve_ik hv0_ik (mul_nonneg (domEdgeStep_nonneg p t s.1 i j ω)
            (domEdgeStep_nonneg p t s.2.1 j k ω))
      have m5 :
          vertexStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * vertexStepPair p s.2.2 i k ω ≤
          domVertexStep p t s.1 i j ω * domEdgeStep p t s.2.1 j k ω *
            domVertexStep p t s.2.2 i k ω :=
        mul_le_mul (mul_le_mul hve_ij hge_jk hg0_jk (domVertexStep_nonneg p t s.1 i j ω))
          hve_ik hv0_ik (mul_nonneg (domVertexStep_nonneg p t s.1 i j ω)
            (domEdgeStep_nonneg p t s.2.1 j k ω))
      have m6 :
          vertexStepPair p s.1 i j ω * vertexStepPair p s.2.1 j k ω * edgeStepPair p s.2.2 i k ω ≤
          domVertexStep p t s.1 i j ω * domVertexStep p t s.2.1 j k ω *
            domEdgeStep p t s.2.2 i k ω :=
        mul_le_mul (mul_le_mul hve_ij hve_jk hv0_jk (domVertexStep_nonneg p t s.1 i j ω))
          hge_ik hg0_ik (mul_nonneg (domVertexStep_nonneg p t s.1 i j ω)
            (domVertexStep_nonneg p t s.2.1 j k ω))
      linarith
    have h_good : ∫ ω in G_good, triInd x ω ∂paMeasure ≤
        4 * ∑ s ∈ DistinctSteps t,
          (stepBar p t false s.1 i j * stepBar p t false s.2.1 j k *
            stepBar p t false s.2.2 i k *
            vertFactorBound p false false false s.1 s.2.1 s.2.2 j k +
           stepBar p t true s.1 i j * stepBar p t false s.2.1 j k *
            stepBar p t false s.2.2 i k * vertFactorBound p true false false s.1 s.2.1 s.2.2 j k +
           stepBar p t false s.1 i j * stepBar p t true s.2.1 j k *
            stepBar p t false s.2.2 i k * vertFactorBound p false true false s.1 s.2.1 s.2.2 j k +
           stepBar p t false s.1 i j * stepBar p t false s.2.1 j k *
            stepBar p t true s.2.2 i k * vertFactorBound p false false true s.1 s.2.1 s.2.2 j k +
           stepBar p t true s.1 i j * stepBar p t false s.2.1 j k *
            stepBar p t true s.2.2 i k * vertFactorBound p true false true s.1 s.2.1 s.2.2 j k +
           stepBar p t true s.1 i j * stepBar p t true s.2.1 j k *
            stepBar p t false s.2.2 i k *
            vertFactorBound p true true false s.1 s.2.1 s.2.2 j k) := by
      have hint_s : ∀ s, Integrable (fun ω ↦
          term_fn (false, false, false) s ω + term_fn (true, false, false) s ω +
          term_fn (false, true, false) s ω + term_fn (false, false, true) s ω +
          term_fn (true, false, true) s ω + term_fn (true, true, false) s ω) paMeasure := fun s ↦
        (((((h_term_int (false, false, false) s).add (h_term_int (true, false, false) s)).add
          (h_term_int (false, true, false) s)).add (h_term_int (false, false, true) s)).add
          (h_term_int (true, false, true) s)).add (h_term_int (true, true, false) s)
      have hint_sum : Integrable (fun ω ↦ ∑ s ∈ DistinctSteps t,
          (term_fn (false, false, false) s ω + term_fn (true, false, false) s ω +
           term_fn (false, true, false) s ω + term_fn (false, false, true) s ω +
           term_fn (true, false, true) s ω + term_fn (true, true, false) s ω)) paMeasure :=
        integrable_finset_sum_mem _ _ fun s _ ↦ hint_s s
      calc ∫ ω in G_good, triInd x ω ∂paMeasure
          ≤ ∫ ω in G_good, ∑ s ∈ DistinctSteps t,
              (term_fn (false, false, false) s ω + term_fn (true, false, false) s ω +
               term_fn (false, true, false) s ω + term_fn (false, false, true) s ω +
               term_fn (true, false, true) s ω + term_fn (true, true, false) s ω) ∂paMeasure :=
            setIntegral_mono_ae (h_triInd_int x).integrableOn hint_sum.integrableOn
              (ae_of_all _ h_pt_good)
        _ = ∑ s ∈ DistinctSteps t,
              (∫ ω in G_good, term_fn (false, false, false) s ω ∂paMeasure +
               ∫ ω in G_good, term_fn (true, false, false) s ω ∂paMeasure +
               ∫ ω in G_good, term_fn (false, true, false) s ω ∂paMeasure +
               ∫ ω in G_good, term_fn (false, false, true) s ω ∂paMeasure +
               ∫ ω in G_good, term_fn (true, false, true) s ω ∂paMeasure +
               ∫ ω in G_good, term_fn (true, true, false) s ω ∂paMeasure) := by
            rw [integral_finset_sum_mem (DistinctSteps t) G_good _ fun s _ ↦ hint_s s]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have i1 := (h_term_int (false, false, false) s).integrableOn (s := G_good)
            have i2 := (h_term_int (true, false, false) s).integrableOn (s := G_good)
            have i3 := (h_term_int (false, true, false) s).integrableOn (s := G_good)
            have i4 := (h_term_int (false, false, true) s).integrableOn (s := G_good)
            have i5 := (h_term_int (true, false, true) s).integrableOn (s := G_good)
            have i6 := (h_term_int (true, true, false) s).integrableOn (s := G_good)
            have h12 := integral_add i1 i2
            have h123 := integral_add (i1.add i2) i3
            have h1234 := integral_add ((i1.add i2).add i3) i4
            have h12345 := integral_add (((i1.add i2).add i3).add i4) i5
            have h123456 := integral_add ((((i1.add i2).add i3).add i4).add i5) i6
            dsimp only [Pi.add_apply] at h12 h123 h1234 h12345 h123456
            linarith
        _ ≤ 4 * ∑ s ∈ DistinctSteps t,
              (stepBar p t false s.1 i j * stepBar p t false s.2.1 j k *
                stepBar p t false s.2.2 i k *
                vertFactorBound p false false false s.1 s.2.1 s.2.2 j k +
               stepBar p t true s.1 i j * stepBar p t false s.2.1 j k *
                stepBar p t false s.2.2 i k *
                vertFactorBound p true false false s.1 s.2.1 s.2.2 j k +
               stepBar p t false s.1 i j * stepBar p t true s.2.1 j k *
                stepBar p t false s.2.2 i k *
                vertFactorBound p false true false s.1 s.2.1 s.2.2 j k +
               stepBar p t false s.1 i j * stepBar p t false s.2.1 j k *
                stepBar p t true s.2.2 i k *
                vertFactorBound p false false true s.1 s.2.1 s.2.2 j k +
               stepBar p t true s.1 i j * stepBar p t false s.2.1 j k *
                stepBar p t true s.2.2 i k *
                vertFactorBound p true false true s.1 s.2.1 s.2.2 j k +
               stepBar p t true s.1 i j * stepBar p t true s.2.1 j k *
                stepBar p t false s.2.2 i k *
                vertFactorBound p true true false s.1 s.2.1 s.2.2 j k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have p1 := three_step_peel_distinct hp0' hp1' ht hi.1 hij hjk hk.2 hs
              false false false (by decide)
            have p2 := three_step_peel_distinct hp0' hp1' ht hi.1 hij hjk hk.2 hs
              true false false (by decide)
            have p3 := three_step_peel_distinct hp0' hp1' ht hi.1 hij hjk hk.2 hs
              false true false (by decide)
            have p4 := three_step_peel_distinct hp0' hp1' ht hi.1 hij hjk hk.2 hs
              false false true (by decide)
            have p5 := three_step_peel_distinct hp0' hp1' ht hi.1 hij hjk hk.2 hs
              true false true (by decide)
            have p6 := three_step_peel_distinct hp0' hp1' ht hi.1 hij hjk hk.2 hs
              true true false (by decide)
            dsimp [term_fn, G_good]
            linarith
    linarith
  -- Step 4: Sum over `x ∈ T2Set p t` and evaluate the 6 step-sums
  have h_sum_T2 : ∑ x ∈ T2Set p t, ∫ ω, triInd x ω ∂paMeasure ≤
      (K_bad + K_0 + K_1a + 2 * K_1b + 2 * K_2) *
        (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
    have h_bad_sum : ∑ _x ∈ T2Set p t, 3 * (t : ℝ) ^ (-10 : ℝ) ≤
        K_bad * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
      have h1 : (t : ℝ) ^ (3 : ℝ) * (t : ℝ) ^ (-10 : ℝ) = (t : ℝ) ^ (-7 : ℝ) := by
        rw [← Real.rpow_add ht_pos]; congr 1; norm_num
      have h2 : (t : ℝ) ^ (-7 : ℝ) ≤ (t : ℝ) ^ (3 * alpha p) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr ht1)
          (by have := alpha_pos hp1'; linarith)
      have h3 : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 8) * (Real.log (t : ℝ)) ^ 8 := by
        have hpow : (Real.log 2) ^ 8 ≤ (Real.log (t : ℝ)) ^ 8 :=
          pow_le_pow_left₀ hlog2.le hlogt 8
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hlog2 8)]
        linarith
      calc ∑ _x ∈ T2Set p t, 3 * (t : ℝ) ^ (-10 : ℝ)
          = ((T2Set p t).card : ℝ) * (3 * (t : ℝ) ^ (-10 : ℝ)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (t : ℝ) ^ 3 * (3 * (t : ℝ) ^ (-10 : ℝ)) :=
              mul_le_mul_of_nonneg_right hT2_card (by positivity)
        _ = 3 * ((t : ℝ) ^ (3 : ℝ) * (t : ℝ) ^ (-10 : ℝ)) := by norm_cast; ring
        _ = 3 * (t : ℝ) ^ (-7 : ℝ) := by rw [h1]
        _ ≤ 3 * ((t : ℝ) ^ (3 * alpha p) * ((1 / (Real.log 2) ^ 8) * (Real.log (t : ℝ)) ^ 8)) :=
              mul_le_mul_of_nonneg_left
                ((mul_one _).symm.trans_le
                  (mul_le_mul h2 h3 zero_le_one (Real.rpow_nonneg ht_pos.le _)))
                (by norm_num : (0 : ℝ) ≤ 3)
        _ = K_bad * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by dsimp [K_bad]; ring
    have h_t0 : 4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p false false false s.1 s.2.1 s.2.2 x.2.1 x.2.2 ≤
        K_0 * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
      simpa only [K_0, Cp, P1, L2] using sum_T2_term0_le hp0' hp1' ht
    have h_t1a : 4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p true false false s.1 s.2.1 s.2.2 x.2.1 x.2.2 ≤
        K_1a * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
      simpa only [K_1a, Cp, P1, P2, L2] using sum_T2_term1a_le hp0' hp1' ht hCa1 h_arr1
    have h_t1b_1 : 4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t false s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p false true false s.1 s.2.1 s.2.2 x.2.1 x.2.2 ≤
        K_1b * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
      simpa only [K_1b, Cp, P1, P2, L2] using
        sum_T2_term1b_le hp0' hp1' ht hCa1 h_arr1 true false (Or.inl ⟨rfl, rfl⟩)
    have h_t1b_2 : 4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t true s.2.2 x.1 x.2.2 *
            vertFactorBound p false false true s.1 s.2.1 s.2.2 x.2.1 x.2.2 ≤
        K_1b * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
      simpa only [K_1b, Cp, P1, P2, L2] using
        sum_T2_term1b_le hp0' hp1' ht hCa1 h_arr1 false true (Or.inr ⟨rfl, rfl⟩)
    have h_t2_1 : 4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t true s.2.2 x.1 x.2.2 *
            vertFactorBound p true false true s.1 s.2.1 s.2.2 x.2.1 x.2.2 ≤
        K_2 * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
      simpa only [K_2, Cp, P1, L2] using
        sum_T2_term2_le hp0' hp1' ht hCa2 h_arr2 false true (Or.inl ⟨rfl, rfl⟩)
    have h_t2_2 : 4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t true s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p true true false s.1 s.2.1 s.2.2 x.2.1 x.2.2 ≤
        K_2 * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
      simpa only [K_2, Cp, P1, L2] using
        sum_T2_term2_le hp0' hp1' ht hCa2 h_arr2 true false (Or.inr ⟨rfl, rfl⟩)
    let M : ℝ := (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8
    have h_sum1 : ∑ x ∈ T2Set p t, ∫ ω, triInd x ω ∂paMeasure ≤
        (∑ _x ∈ T2Set p t, 3 * (t : ℝ) ^ (-10 : ℝ)) +
          4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
            (stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
              stepBar p t false s.2.2 x.1 x.2.2 *
              vertFactorBound p false false false s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
             stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
              stepBar p t false s.2.2 x.1 x.2.2 *
              vertFactorBound p true false false s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
             stepBar p t false s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
              stepBar p t false s.2.2 x.1 x.2.2 *
              vertFactorBound p false true false s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
             stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
              stepBar p t true s.2.2 x.1 x.2.2 *
              vertFactorBound p false false true s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
             stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
              stepBar p t true s.2.2 x.1 x.2.2 *
              vertFactorBound p true false true s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
             stepBar p t true s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
              stepBar p t false s.2.2 x.1 x.2.2 *
              vertFactorBound p true true false s.1 s.2.1 s.2.2 x.2.1 x.2.2) := by
      refine (Finset.sum_le_sum h_T2_decomp).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have h_dist : 4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          (stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p false false false s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
           stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p true false false s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
           stepBar p t false s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p false true false s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
           stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t true s.2.2 x.1 x.2.2 *
            vertFactorBound p false false true s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
           stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t true s.2.2 x.1 x.2.2 *
            vertFactorBound p true false true s.1 s.2.1 s.2.2 x.2.1 x.2.2 +
           stepBar p t true s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p true true false s.1 s.2.1 s.2.2 x.2.1 x.2.2) =
        (4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p false false false s.1 s.2.1 s.2.2 x.2.1 x.2.2) +
        (4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p true false false s.1 s.2.1 s.2.2 x.2.1 x.2.2) +
        (4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t false s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p false true false s.1 s.2.1 s.2.2 x.2.1 x.2.2) +
        (4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t true s.2.2 x.1 x.2.2 *
            vertFactorBound p false false true s.1 s.2.1 s.2.2 x.2.1 x.2.2) +
        (4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t true s.2.2 x.1 x.2.2 *
            vertFactorBound p true false true s.1 s.2.1 s.2.2 x.2.1 x.2.2) +
        (4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t true s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p true true false s.1 s.2.1 s.2.2 x.2.1 x.2.2) := by
      simp_rw [Finset.sum_add_distrib, mul_add]
    have h_add6 : (∑ _x ∈ T2Set p t, 3 * (t : ℝ) ^ (-10 : ℝ)) +
        ((4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p false false false s.1 s.2.1 s.2.2 x.2.1 x.2.2) +
         (4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p true false false s.1 s.2.1 s.2.2 x.2.1 x.2.2) +
         (4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t false s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p false true false s.1 s.2.1 s.2.2 x.2.1 x.2.2) +
         (4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t true s.2.2 x.1 x.2.2 *
            vertFactorBound p false false true s.1 s.2.1 s.2.2 x.2.1 x.2.2) +
         (4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t true s.2.2 x.1 x.2.2 *
            vertFactorBound p true false true s.1 s.2.1 s.2.2 x.2.1 x.2.2) +
         (4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
          stepBar p t true s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p true true false s.1 s.2.1 s.2.2 x.2.1 x.2.2)) ≤
        K_bad * M + (K_0 * M + K_1a * M + K_1b * M + K_1b * M + K_2 * M + K_2 * M) := by
      dsimp only [M]
      simp_rw [← mul_assoc]
      exact add_le_add h_bad_sum (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add h_t0 h_t1a) h_t1b_1) h_t1b_2) h_t2_1) h_t2_2)
    refine (h_sum1.trans_eq (congrArg _ h_dist)).trans (h_add6.trans_eq ?_)
    dsimp [M]; ring
  calc ∫ ω, (numTriangles (paGraph p t ω) : ℝ) ∂paMeasure
      ≤ (∑ x ∈ T1Set p t, ∫ ω, triInd x ω ∂paMeasure) +
          (∑ x ∈ T2Set p t, ∫ ω, triInd x ω ∂paMeasure) := h_split_triples
    _ ≤ K_T1 * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 +
          (K_bad + K_0 + K_1a + 2 * K_1b + 2 * K_2) *
            (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 :=
        add_le_add h_T1_bound h_sum_T2
    _ = (K_T1 + K_bad + K_0 + K_1a + 2 * K_1b + 2 * K_2) *
          (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by ring

end Papers.arxiv_1901_02486
