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

public import Papers.arxiv_1901_02486.TriangleDomination

/-!
# Three-Step Distinct Peeling Bounds

This module proves the unified three-step peeling bound across all six orderings of distinct
steps (`three_step_peel_distinct`, `\label{eq:hprod}`, `\label{eq:hfprod}`, `\label{eq:ghdom}`,
`\label{eq:ghefdom}`) for Section 4 (`clus_arxiv.tex:489–600`) of Alves–Ribeiro–Sanchis
(`arXiv:1901.02486v1`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph Function BigOperators

namespace Papers.arxiv_1901_02486

/-! ### Future-Adaptedness, Fiber Integration, and One-Step Peeling with Past Factor -/

private lemma simpleAdapted_const {ℱ : MeasurableSpace PAOmega} (c : ℝ) :
    SimpleAdapted ℱ (fun _ : PAOmega ↦ c) := by
  rw [simpleAdapted_def]
  refine ⟨({c} : Finset ℝ), fun _ ↦ by simp, fun y ↦ ?_⟩
  by_cases hy : y = c
  · have : {ω : PAOmega | c = y} = Set.univ := by ext; simp [hy]
    rw [this]; exact @MeasurableSet.univ PAOmega ℱ
  · have : {ω : PAOmega | c = y} = ∅ := by ext; simp [Ne.symm hy]
    rw [this]; exact @MeasurableSet.empty PAOmega ℱ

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

lemma postVertices_simpleAdapted (p : ℝ) (a b m : ℕ) :
    SimpleAdapted (futureSigma a)
      (fun ω : PAOmega ↦ if postVertices p a b ω = m then (1 : ℝ) else 0) := by
  have hsum_fin : ∀ I : Finset ℕ, (∀ r ∈ I, a ≤ r) →
      SimpleAdapted (futureSigma a)
        (fun ω : PAOmega ↦ ∑ r ∈ I, if ω (r, 0) ≤ p then (1 : ℝ) else 0) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro _
      simpa using (simpleAdapted_const (ℱ := futureSigma a) 0)
    | @insert x I' hx ih =>
      intro hI
      have hterm : SimpleAdapted (futureSigma a)
          (fun ω : PAOmega ↦ if ω (x, 0) ≤ p then (1 : ℝ) else 0) :=
        simpleAdapted_ite_one_zero
          ((measurable_coord_futureSigma (hI x (Finset.mem_insert_self x I')) 0) measurableSet_Iic)
      have hrest := ih fun r hr ↦ hI r (Finset.mem_insert_of_mem hr)
      have heq : (fun ω : PAOmega ↦ ∑ r ∈ insert x I', if ω (r, 0) ≤ p then (1 : ℝ) else 0) =
          fun ω ↦ (if ω (x, 0) ≤ p then (1 : ℝ) else 0) +
            ∑ r ∈ I', if ω (r, 0) ≤ p then (1 : ℝ) else 0 := by
        ext ω; exact Finset.sum_insert hx
      rw [heq]
      exact (hterm.prod hrest).comp fun ⟨u, v⟩ ↦ u + v
  have hcast_eq : (fun ω : PAOmega ↦ (postVertices p a b ω : ℝ)) =
      fun ω ↦ ∑ r ∈ Finset.Ico a b, if ω (r, 0) ≤ p then (1 : ℝ) else 0 := by
    ext ω
    rw [postVertices_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  have hpost_real :
      SimpleAdapted (futureSigma a) (fun ω : PAOmega ↦ (postVertices p a b ω : ℝ)) := by
    rw [hcast_eq]
    exact hsum_fin (Finset.Ico a b) fun r hr ↦ (Finset.mem_Ico.mp hr).1
  have hcomp := hpost_real.comp (fun x : ℝ ↦ if x = (m : ℝ) then (1 : ℝ) else 0)
  convert hcomp using 1
  ext ω; simp [Nat.cast_inj]

lemma postVertices_le_sub (p : ℝ) (a b : ℕ) (ω : PAOmega) :
    postVertices p a b ω ≤ b - a := by
  rw [postVertices_def]
  calc ∑ r ∈ Finset.Ico a b, (if ω (r, 0) ≤ p then (1 : ℕ) else 0)
      ≤ ∑ _r ∈ Finset.Ico a b, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = b - a := by simp

lemma SimpleAdapted.integrable_mul {ℱ : MeasurableSpace PAOmega} (hle : ℱ ≤ MeasurableSpace.pi)
    {X : PAOmega → ℝ} (hX : SimpleAdapted ℱ X) {f : PAOmega → ℝ} (hf : Integrable f paMeasure) :
    Integrable (fun ω ↦ X ω * f ω) paMeasure := by
  rw [simpleAdapted_def] at hX
  obtain ⟨S, hS, hmS⟩ := hX
  have heq : (fun ω ↦ X ω * f ω) =
      fun ω ↦ ∑ y ∈ S, y * (({ω' | X ω' = y}.indicator f) ω) := by
    ext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro y _ hy; simp [Set.indicator_of_notMem, Ne.symm hy]
    · intro hnot; exact absurd (hS ω) hnot
  rw [heq]
  clear hS heq
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S' hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact ((hf.indicator (hle _ (hmS x))).const_mul x).add ih

/-- Pulls a non-negative `SimpleAdapted ℱ` multiplier `X` through a set-integral inequality
verified on each fiber `A ∩ {ω' | X ω' = x}`. -/
theorem setIntegral_simple_mul {ℱ : MeasurableSpace PAOmega} (hle : ℱ ≤ MeasurableSpace.pi)
    {A : Set PAOmega} (hA : MeasurableSet[ℱ] A)
    {X : PAOmega → ℝ} {S : Finset ℝ} (hS : ∀ ω, X ω ∈ S)
    (hmS : ∀ y, MeasurableSet[ℱ] {ω | X ω = y}) (hX_nn : ∀ ω, 0 ≤ X ω)
    {f g : PAOmega → ℝ} (hf : Integrable f paMeasure) (hg : Integrable g paMeasure)
    (hfg : ∀ x ∈ S,
      ∫ ω in A ∩ {ω' | X ω' = x}, f ω ∂paMeasure ≤
        ∫ ω in A ∩ {ω' | X ω' = x}, g ω ∂paMeasure) :
    ∫ ω in A, X ω * f ω ∂paMeasure ≤ ∫ ω in A, X ω * g ω ∂paMeasure := by
  have hX : SimpleAdapted ℱ X := (simpleAdapted_def ℱ X).mpr ⟨S, hS, hmS⟩
  have hXf_int := hX.integrable_mul hle hf
  have hXg_int := hX.integrable_mul hle hg
  have hdisj : (S : Set ℝ).PairwiseDisjoint (fun x ↦ A ∩ {ω' | X ω' = x}) := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  have hunion : A = ⋃ x ∈ S, A ∩ {ω' | X ω' = x} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h ↦ ⟨X ω, hS ω, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hpart : ∀ h : PAOmega → ℝ, Integrable h paMeasure →
      ∫ ω in A, h ω ∂paMeasure =
        ∑ x ∈ S, ∫ ω in A ∩ {ω' | X ω' = x}, h ω ∂paMeasure := by
    intro h hh
    conv_lhs => rw [hunion]
    exact integral_biUnion_finset _ (fun x _ ↦ (hle _ hA).inter (hle _ (hmS x)))
      hdisj (fun _ _ ↦ hh.integrableOn)
  rw [hpart _ hXf_int, hpart _ hXg_int]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  let Ax := A ∩ {ω' | X ω' = x}
  have hAx_meas : MeasurableSet[MeasurableSpace.pi] Ax := (hle _ hA).inter (hle _ (hmS x))
  by_cases hne : Ax.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [Ax, hne]
  obtain ⟨ω₀, hω₀⟩ := hne
  have hx_nn : 0 ≤ x := hω₀.2 ▸ hX_nn ω₀
  have hcongr : ∀ h : PAOmega → ℝ,
      ∫ ω in Ax, X ω * h ω ∂paMeasure = x * ∫ ω in Ax, h ω ∂paMeasure := fun h ↦
    (setIntegral_congr_fun hAx_meas fun ω hω ↦ congrArg (· * h ω) hω.2).trans
      (integral_const_mul x h)
  rw [hcongr f, hcongr g]
  exact mul_le_mul_of_nonneg_left (hfg x hx) hx_nn

/-- One-step peeling inequality with a non-negative `SimpleAdapted (paFiltration s)` past
multiplier `X` and `SimpleAdapted (futureSigma (s + 1))` future multiplier `B`. -/
theorem peel_stepFactor_with_past {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t)
    {s u v : ℕ} (hs1 : 1 ≤ s) (hu1 : 1 ≤ u) (huv : u < v) (isVert : Bool)
    {A : Set PAOmega} (hA : MeasurableSet[paFiltration s] A)
    (hA_good : ∀ ω ∈ A,
      ((paGraph p s ω).degree u : ℝ) ≤
        constCp p * (s : ℝ) ^ (cp p) * Real.log (t : ℝ) / (u : ℝ) ^ (cp p) ∧
      ((paGraph p s ω).degree v : ℝ) ≤
        constCp p * (s : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p))
    {X : PAOmega → ℝ} (hX : SimpleAdapted (paFiltration s) X) (hX_nn : ∀ ω, 0 ≤ X ω)
    {B : PAOmega → ℝ} (hB : SimpleAdapted (futureSigma (s + 1)) B) :
    ∫ ω in A, X ω * stepFactor p t isVert s u v ω * B ω ∂paMeasure ≤
      stepBar p t isVert s u v * ∫ ω in A, X ω * stepInd p isVert s v ω * B ω ∂paMeasure := by
  have hle_s : paFiltration s ≤ MeasurableSpace.pi := paFiltration.le s
  have hle_succ : paFiltration (s + 1) ≤ MeasurableSpace.pi := paFiltration.le (s + 1)
  have hle_fut : futureSigma (s + 1) ≤ MeasurableSpace.pi := futureSigma_le (s + 1)
  have hB_pi : SimpleAdapted MeasurableSpace.pi B := hB.mono hle_fut
  have hf_int : Integrable (fun ω ↦ stepFactor p t isVert s u v ω * B ω) paMeasure :=
    (((stepFactor_simpleAdapted p t isVert s u v).mono hle_succ).mul hB_pi).integrable_paMeasure
      le_rfl
  have hind_fin : SimpleAdapted (paFiltration s) (stepInd p isVert s v) := by
    cases isVert
    · have heq : stepInd p false s v = fun _ ↦ (1 : ℝ) := by ext; simp [stepInd_def]
      rw [heq]; exact simpleAdapted_const 1
    · have heq : stepInd p true s v =
          fun ω ↦ if (paState p s ω).2 + 1 = v then (1 : ℝ) else 0 := by
        ext ω; simp [stepInd_def, indArr_def, paNumVertices_def]
      rw [heq]
      exact (paState_simpleAdapted p s).comp fun st ↦ if st.2 + 1 = v then (1 : ℝ) else 0
  have hg_int : Integrable (fun ω ↦ stepInd p isVert s v ω * B ω) paMeasure :=
    ((hind_fin.mono hle_s).mul hB_pi).integrable_paMeasure le_rfl
  obtain ⟨SX, hSX, hmSX⟩ := (simpleAdapted_def (paFiltration s) X).mp hX
  simp_rw [mul_assoc]
  calc ∫ ω in A, X ω * (stepFactor p t isVert s u v ω * B ω) ∂paMeasure
      ≤ ∫ ω in A,
          X ω * (stepBar p t isVert s u v * (stepInd p isVert s v ω * B ω)) ∂paMeasure := by
        refine setIntegral_simple_mul hle_s hA hSX hmSX hX_nn hf_int
          (hg_int.const_mul (stepBar p t isVert s u v)) fun x _ ↦ ?_
        rw [integral_const_mul]
        exact peel_stepFactor hp0 hp1 ht hs1 hu1 huv isVert
          (hA.inter (hmSX x)) (fun ω hω ↦ hA_good ω hω.1) hB
    _ = stepBar p t isVert s u v *
          ∫ ω in A, X ω * (stepInd p isVert s v ω * B ω) ∂paMeasure := by
        have hcomm : (fun ω : PAOmega ↦
              X ω * (stepBar p t isVert s u v * (stepInd p isVert s v ω * B ω))) =
            fun ω ↦ stepBar p t isVert s u v * (X ω * (stepInd p isVert s v ω * B ω)) := by
          ext ω; ring
        rw [hcomm, integral_const_mul]

/-! ### Step-Indicator Expansion Across Future Steps -/

/-- Decomposes `stepInd p isVert r v ω` across step `s < r` into `paFiltration s` and
`futureSigma (s + 1)` indicators. -/
lemma stepInd_le_decomp (p : ℝ) {s r : ℕ} (hs : 1 ≤ s) (hsr : s < r) (isVert : Bool) (v : ℕ)
    (ω : PAOmega) :
    stepInd p isVert r v ω ≤
      ∑ ε ∈ ({0, 1} : Finset ℕ), ∑ m ∈ Finset.Icc 0 (r - (s + 1)),
        (if isVert then (if paNumVertices p s ω + m + 1 + ε = v then (1 : ℝ) else 0) else 1) *
        (if postVertices p (s + 1) r ω = m then (1 : ℝ) else 0) := by
  let ε₀ : ℕ := if ω (s, 0) ≤ p then 1 else 0
  let m₀ : ℕ := postVertices p (s + 1) r ω
  have hε₀ : ε₀ ∈ ({0, 1} : Finset ℕ) := by dsimp [ε₀]; split_ifs <;> simp
  have hm₀ : m₀ ∈ Finset.Icc 0 (r - (s + 1)) :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, postVertices_le_sub p (s + 1) r ω⟩
  have hterm_le : stepInd p isVert r v ω ≤
      (if isVert then (if paNumVertices p s ω + m₀ + 1 + ε₀ = v then (1 : ℝ) else 0) else 1) *
      (if postVertices p (s + 1) r ω = m₀ then (1 : ℝ) else 0) := by
    rw [ite_eq_left (rfl : postVertices p (s + 1) r ω = m₀), mul_one]
    cases isVert
    · simp [stepInd_def]
    · simp only [stepInd_def, indArr_def, ↓reduceIte]
      have hnum : paNumVertices p r ω = paNumVertices p s ω + ε₀ + m₀ := by
        rw [paNumVertices_eq_add_postVertices p (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ r) ω,
          paNumVertices_succ p hs ω]
      by_cases hv : paNumVertices p r ω + 1 = v
      · rw [ite_eq_left hv, ite_eq_left (by omega)]
      · rw [ite_eq_right hv, ite_eq_right (by omega)]
  refine hterm_le.trans ?_
  have hinner :
      (if isVert then (if paNumVertices p s ω + m₀ + 1 + ε₀ = v then (1 : ℝ) else 0) else 1) *
        (if postVertices p (s + 1) r ω = m₀ then (1 : ℝ) else 0) ≤
      ∑ m ∈ Finset.Icc 0 (r - (s + 1)),
        (if isVert then (if paNumVertices p s ω + m + 1 + ε₀ = v then (1 : ℝ) else 0) else 1) *
        (if postVertices p (s + 1) r ω = m then (1 : ℝ) else 0) :=
    Finset.single_le_sum
      (f := fun m ↦
        (if isVert then (if paNumVertices p s ω + m + 1 + ε₀ = v then (1 : ℝ) else 0) else 1) *
        (if postVertices p (s + 1) r ω = m then (1 : ℝ) else 0))
      (fun m _ ↦ mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) hm₀
  exact hinner.trans (Finset.single_le_sum
    (f := fun ε ↦ ∑ m ∈ Finset.Icc 0 (r - (s + 1)),
      (if isVert then (if paNumVertices p s ω + m + 1 + ε = v then (1 : ℝ) else 0) else 1) *
      (if postVertices p (s + 1) r ω = m then (1 : ℝ) else 0))
    (fun ε _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) hε₀)

/-! ### Ordered and Distinct-Step Three-Step Peeling (`\label{eq:ghdom}`, `\label{eq:ghefdom}`) -/

/-- Arrival-probability factor for sorted steps `a < b < c`. -/
noncomputable def orderedVertBound (p : ℝ) (ba bb bc : Bool) (a b c va vb vc : ℕ) : ℝ :=
  match ba, bb, bc with
  | false, false, false => 1
  | true, false, false =>
    ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p a ω + d = va + 2}
  | false, true, false =>
    ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p b ω + d = vb + 2}
  | false, false, true =>
    ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p c ω + d = vc + 2}
  | true, true, false =>
    ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
      paMeasure.real ({ω | paNumVertices p a ω + d₁ = va + 2} ∩
        {ω | paNumVertices p b ω + d₂ = vb + 2})
  | true, false, true =>
    ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
      paMeasure.real ({ω | paNumVertices p a ω + d₁ = va + 2} ∩
        {ω | paNumVertices p c ω + d₂ = vc + 2})
  | false, true, true =>
    ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
      paMeasure.real ({ω | paNumVertices p b ω + d₁ = vb + 2} ∩
        {ω | paNumVertices p c ω + d₂ = vc + 2})
  | true, true, true => 0

/-- Helper: `SimpleAdapted (paFiltration s)` for
`ω ↦ if isVert then (if paNumVertices p s ω + k = v then 1 else 0) else 1`. -/
private lemma simpleAdapted_numVert_ite (p : ℝ) (s : ℕ) (isVert : Bool) (k v : ℕ) :
    SimpleAdapted (paFiltration s)
      (fun ω : PAOmega ↦
        if isVert then (if paNumVertices p s ω + k = v then (1 : ℝ) else 0) else 1) := by
  have heq : (fun ω : PAOmega ↦
      if isVert then (if paNumVertices p s ω + k = v then (1 : ℝ) else 0) else 1) =
      fun ω ↦ if isVert then (if (paState p s ω).2 + k = v then (1 : ℝ) else 0) else 1 := by
    ext ω; simp [paNumVertices_def]
  rw [heq]
  exact (paState_simpleAdapted p s).comp fun st ↦
    if isVert then (if st.2 + k = v then (1 : ℝ) else 0) else 1

/-- Three-step peeling bound for sorted steps `1 ≤ a < b < c < t`. -/
theorem three_step_peel_ordered {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t)
    {i j k : ℕ} {a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hct : c < t)
    (ba bb bc : Bool) {ua va ub vb uc vc : ℕ}
    (hua1 : 1 ≤ ua) (huava : ua < va) (hub1 : 1 ≤ ub) (hubvb : ub < vb)
    (huc1 : 1 ≤ uc) (hucvc : uc < vc)
    (hua_mem : ua ∈ ({i, j, k} : Finset ℕ)) (hva_mem : va ∈ ({i, j, k} : Finset ℕ))
    (hub_mem : ub ∈ ({i, j, k} : Finset ℕ)) (hvb_mem : vb ∈ ({i, j, k} : Finset ℕ))
    (huc_mem : uc ∈ ({i, j, k} : Finset ℕ)) (hvc_mem : vc ∈ ({i, j, k} : Finset ℕ))
    (hnot3 : ¬ (ba = true ∧ bb = true ∧ bc = true)) :
    ∫ ω in GoodUpTo p t i j k t,
      stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
        stepFactor p t bc c uc vc ω ∂paMeasure ≤
      4 * stepBar p t ba a ua va * stepBar p t bb b ub vb * stepBar p t bc c uc vc *
        orderedVertBound p ba bb bc a b c va vb vc := by
  have hle_pi : ∀ r : ℕ, paFiltration r ≤ MeasurableSpace.pi := paFiltration.le
  have hfa_pi : SimpleAdapted MeasurableSpace.pi (stepFactor p t ba a ua va) :=
    (stepFactor_simpleAdapted p t ba a ua va).mono (hle_pi (a + 1))
  have hfb_pi : SimpleAdapted MeasurableSpace.pi (stepFactor p t bb b ub vb) :=
    (stepFactor_simpleAdapted p t bb b ub vb).mono (hle_pi (b + 1))
  have hfc_pi : SimpleAdapted MeasurableSpace.pi (stepFactor p t bc c uc vc) :=
    (stepFactor_simpleAdapted p t bc c uc vc).mono (hle_pi (c + 1))
  have hfab_b1 : SimpleAdapted (paFiltration (b + 1))
      (fun ω ↦ stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω) :=
    ((stepFactor_simpleAdapted p t ba a ua va).mono
      (paFiltration.mono (by omega : a + 1 ≤ b + 1))).mul
      (stepFactor_simpleAdapted p t bb b ub vb)
  have hfab_c : SimpleAdapted (paFiltration c)
      (fun ω ↦ stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω) :=
    hfab_b1.mono (paFiltration.mono (by omega : b + 1 ≤ c))
  have hsf_nn : ∀ (isVert : Bool) (r u v : ℕ) (ω : PAOmega),
      0 ≤ stepFactor p t isVert r u v ω := by
    intro isVert r u v ω; cases isVert
    · simp only [stepFactor_def, Bool.false_eq_true, ↓reduceIte]
      exact domEdgeStep_nonneg p t r u v ω
    · simp only [stepFactor_def, ↓reduceIte]
      exact domVertexStep_nonneg p t r u v ω
  have hbar_nn : ∀ (isVert : Bool) (r u v : ℕ), 0 ≤ stepBar p t isVert r u v := by
    intro isVert r u v; cases isVert
    · simp only [stepBar_def, Bool.false_eq_true, ↓reduceIte]
      exact probEdgeBar_nonneg p t u v r
    · simp only [stepBar_def, ↓reduceIte]
      exact probVertBar_nonneg hp0 hp1 ht u r
  have hind_nn : ∀ (isVert : Bool) (r v : ℕ) (ω : PAOmega), 0 ≤ stepInd p isVert r v ω := by
    intro isVert r v ω; cases isVert
    · simp [stepInd_def]
    · simp only [stepInd_def, ↓reduceIte]; exact indArr_nonneg p r v ω
  have hgood_cond : ∀ r u v : ℕ, 1 ≤ r →
      u ∈ ({i, j, k} : Finset ℕ) → v ∈ ({i, j, k} : Finset ℕ) →
      ∀ ω ∈ GoodUpTo p t i j k r,
        ((paGraph p r ω).degree u : ℝ) ≤
          constCp p * (r : ℝ) ^ (cp p) * Real.log (t : ℝ) / (u : ℝ) ^ (cp p) ∧
        ((paGraph p r ω).degree v : ℝ) ≤
          constCp p * (r : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p) := by
    intro r u v hr hu hv ω hω
    rw [goodUpTo_def] at hω
    exact ⟨hω r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩) u hu,
      hω r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩) v hv⟩
  have hstepInd_simple : ∀ (r : ℕ) (isVert : Bool) (v : ℕ),
      SimpleAdapted (paFiltration r) (stepInd p isVert r v) := by
    intro r isVert v
    have heq : stepInd p isVert r v =
        fun ω ↦ if isVert then (if paNumVertices p r ω + 1 = v then (1 : ℝ) else 0) else 1 := by
      ext ω; simp [stepInd_def, indArr_def]
    rw [heq]; exact simpleAdapted_numVert_ite p r isVert 1 v
  -- Step 1: peel `c` on `Ac` and shrink `Ac` to `Ab`
  let Ac : Set PAOmega := GoodUpTo p t i j k c
  let Ab : Set PAOmega := GoodUpTo p t i j k b
  let Aa : Set PAOmega := GoodUpTo p t i j k a
  have h1 : ∫ ω in GoodUpTo p t i j k t,
        stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
          stepFactor p t bc c uc vc ω ∂paMeasure ≤
      stepBar p t bc c uc vc *
        ∫ ω in Ab,
          stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
            stepInd p bc c vc ω ∂paMeasure := by
    have hint_all := ((hfa_pi.mul hfb_pi).mul hfc_pi).integrable_paMeasure le_rfl
    have hmono1 : ∫ ω in GoodUpTo p t i j k t,
          stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
            stepFactor p t bc c uc vc ω ∂paMeasure ≤
        ∫ ω in Ac,
          stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
            stepFactor p t bc c uc vc ω ∂paMeasure :=
      setIntegral_mono_set hint_all.integrableOn (ae_of_all _ fun ω ↦
        mul_nonneg (mul_nonneg (hsf_nn ba a ua va ω) (hsf_nn bb b ub vb ω)) (hsf_nn bc c uc vc ω))
        (Filter.Eventually.of_forall (goodUpTo_anti p t i j k (by omega : c ≤ t)))
    have hpeel_c := peel_stepFactor_with_past hp0 hp1 ht (by omega : 1 ≤ c) huc1 hucvc bc
      (measurableSet_goodUpTo p t i j k c) (hgood_cond c uc vc (by omega) huc_mem hvc_mem)
      hfab_c (fun ω ↦ mul_nonneg (hsf_nn ba a ua va ω) (hsf_nn bb b ub vb ω))
      (simpleAdapted_const 1)
    simp only [mul_one] at hpeel_c
    have hint_bc : Integrable (fun ω ↦
        stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
          stepInd p bc c vc ω) paMeasure :=
      ((hfab_c.mul (hstepInd_simple c bc vc)).mono (hle_pi c)).integrable_paMeasure le_rfl
    have hmono2 : ∫ ω in Ac,
          stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
            stepInd p bc c vc ω ∂paMeasure ≤
        ∫ ω in Ab,
          stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
            stepInd p bc c vc ω ∂paMeasure :=
      setIntegral_mono_set hint_bc.integrableOn (ae_of_all _ fun ω ↦
        mul_nonneg (mul_nonneg (hsf_nn ba a ua va ω) (hsf_nn bb b ub vb ω)) (hind_nn bc c vc ω))
        (Filter.Eventually.of_forall (goodUpTo_anti p t i j k (by omega : b ≤ c)))
    exact hmono1.trans (hpeel_c.trans (mul_le_mul_of_nonneg_left hmono2 (hbar_nn bc c uc vc)))
  -- Step 2: expand `stepInd_c` across `b < c`, peel `b` on `Ab`, and shrink `Ab` to `Aa`
  let Ic : Finset ℕ := Finset.Icc 0 (c - (b + 1))
  let Ib : Finset ℕ := Finset.Icc 0 (b - (a + 1))
  let X₂ : ℕ → ℕ → PAOmega → ℝ := fun ε₂ m₂ ω ↦
    stepFactor p t ba a ua va ω *
      (if bc then (if paNumVertices p b ω + (m₂ + 1 + ε₂) = vc then (1 : ℝ) else 0) else 1)
  let B₂ : ℕ → PAOmega → ℝ := fun m₂ ω ↦ if postVertices p (b + 1) c ω = m₂ then (1 : ℝ) else 0
  have hX₂_fin : ∀ ε₂ m₂, SimpleAdapted (paFiltration b) (X₂ ε₂ m₂) := fun ε₂ m₂ ↦
    ((stepFactor_simpleAdapted p t ba a ua va).mono
      (paFiltration.mono (by omega : a + 1 ≤ b))).mul
      (simpleAdapted_numVert_ite p b bc (m₂ + 1 + ε₂) vc)
  have hB₂_fin : ∀ m₂, SimpleAdapted (futureSigma (b + 1)) (B₂ m₂) := fun m₂ ↦
    postVertices_simpleAdapted p (b + 1) c m₂
  have h2 : ∫ ω in Ab,
        stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
          stepInd p bc c vc ω ∂paMeasure ≤
      stepBar p t bb b ub vb *
        ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
          ∫ ω in Aa, X₂ ε₂ m₂ ω * stepInd p bb b vb ω * B₂ m₂ ω ∂paMeasure := by
    have hpt : ∀ ω : PAOmega,
        stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω * stepInd p bc c vc ω ≤
          ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
            X₂ ε₂ m₂ ω * stepFactor p t bb b ub vb ω * B₂ m₂ ω := by
      intro ω
      have hdecomp := stepInd_le_decomp p (by omega : 1 ≤ b) hbc bc vc ω
      calc stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω * stepInd p bc c vc ω
          ≤ (stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω) *
              ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
                (if bc then (if paNumVertices p b ω + m₂ + 1 + ε₂ = vc then (1 : ℝ) else 0)
                  else 1) * B₂ m₂ ω :=
            mul_le_mul_of_nonneg_left hdecomp
              (mul_nonneg (hsf_nn ba a ua va ω) (hsf_nn bb b ub vb ω))
        _ = ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
              X₂ ε₂ m₂ ω * stepFactor p t bb b ub vb ω * B₂ m₂ ω := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ε₂ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
            dsimp [X₂]
            have hassoc : paNumVertices p b ω + (m₂ + 1 + ε₂) =
                paNumVertices p b ω + m₂ + 1 + ε₂ := by omega
            rw [hassoc]; ring
    have hint_l : Integrable (fun ω ↦
        stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
          stepInd p bc c vc ω) paMeasure :=
      ((hfab_c.mul (hstepInd_simple c bc vc)).mono (hle_pi c)).integrable_paMeasure le_rfl
    have hint_term : ∀ ε₂ m₂, Integrable (fun ω ↦
        X₂ ε₂ m₂ ω * stepFactor p t bb b ub vb ω * B₂ m₂ ω) paMeasure := fun ε₂ m₂ ↦
      ((((hX₂_fin ε₂ m₂).mono (hle_pi b)).mul hfb_pi).mul
        ((hB₂_fin m₂).mono (futureSigma_le (b + 1)))).integrable_paMeasure le_rfl
    have hint_r : Integrable (fun ω ↦ ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
        X₂ ε₂ m₂ ω * stepFactor p t bb b ub vb ω * B₂ m₂ ω) paMeasure :=
      integrable_finset_sum_mem _ _ fun ε₂ _ ↦
        integrable_finset_sum_mem _ _ fun m₂ _ ↦ hint_term ε₂ m₂
    calc ∫ ω in Ab,
          stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
            stepInd p bc c vc ω ∂paMeasure
        ≤ ∫ ω in Ab, ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
            X₂ ε₂ m₂ ω * stepFactor p t bb b ub vb ω * B₂ m₂ ω ∂paMeasure :=
          setIntegral_mono_ae hint_l.integrableOn hint_r.integrableOn (ae_of_all _ hpt)
      _ = ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
            ∫ ω in Ab, X₂ ε₂ m₂ ω * stepFactor p t bb b ub vb ω * B₂ m₂ ω ∂paMeasure := by
          rw [integral_finset_sum_mem _ _ _ fun ε₂ _ ↦
            integrable_finset_sum_mem _ _ fun m₂ _ ↦ hint_term ε₂ m₂]
          refine Finset.sum_congr rfl fun ε₂ _ ↦ ?_
          rw [integral_finset_sum_mem _ _ _ fun m₂ _ ↦ hint_term ε₂ m₂]
      _ ≤ ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
            stepBar p t bb b ub vb *
              ∫ ω in Ab, X₂ ε₂ m₂ ω * stepInd p bb b vb ω * B₂ m₂ ω ∂paMeasure := by
          refine Finset.sum_le_sum fun ε₂ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ ?_
          exact peel_stepFactor_with_past hp0 hp1 ht (by omega : 1 ≤ b) hub1 hubvb bb
            (measurableSet_goodUpTo p t i j k b) (hgood_cond b ub vb (by omega) hub_mem hvb_mem)
            (hX₂_fin ε₂ m₂) (fun ω ↦ mul_nonneg (hsf_nn ba a ua va ω) (by split_ifs <;> norm_num))
            (hB₂_fin m₂)
      _ = stepBar p t bb b ub vb *
            ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
              ∫ ω in Ab, X₂ ε₂ m₂ ω * stepInd p bb b vb ω * B₂ m₂ ω ∂paMeasure := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ε₂ _ ↦ by rw [Finset.mul_sum]
      _ ≤ stepBar p t bb b ub vb *
            ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
              ∫ ω in Aa, X₂ ε₂ m₂ ω * stepInd p bb b vb ω * B₂ m₂ ω ∂paMeasure := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε₂ _ ↦
            Finset.sum_le_sum fun m₂ _ ↦ ?_) (hbar_nn bb b ub vb)
          have hi_ab : Integrable (fun ω ↦
              X₂ ε₂ m₂ ω * stepInd p bb b vb ω * B₂ m₂ ω) paMeasure :=
            ((((hX₂_fin ε₂ m₂).mono (hle_pi b)).mul
              ((hstepInd_simple b bb vb).mono (hle_pi b))).mul
              ((hB₂_fin m₂).mono (futureSigma_le (b + 1)))).integrable_paMeasure le_rfl
          exact setIntegral_mono_set hi_ab.integrableOn
            (ae_of_all _ fun ω ↦ mul_nonneg
              (mul_nonneg (mul_nonneg (hsf_nn ba a ua va ω) (by split_ifs <;> norm_num))
                (hind_nn bb b vb ω)) (by dsimp [B₂]; split_ifs <;> norm_num))
            (Filter.Eventually.of_forall (goodUpTo_anti p t i j k (by omega : a ≤ b)))
  -- Step 3: expand across `a < b`, peel `a` on `Aa`, enlarge to `Set.univ`, and evaluate
  let P₃ : ℕ → ℕ → ℕ → ℕ → PAOmega → ℝ := fun ε₁ ε₂ m₁ m₂ ω ↦
    (if bb then (if paNumVertices p a ω + (m₁ + 1 + ε₁) = vb then (1 : ℝ) else 0) else 1) *
    (if bc then (if paNumVertices p a ω + (m₁ + m₂ + 1 + ε₁ + ε₂) = vc then (1 : ℝ) else 0) else 1)
  let F₃ : ℕ → ℕ → PAOmega → ℝ := fun m₁ m₂ ω ↦
    (if postVertices p (a + 1) b ω = m₁ then (1 : ℝ) else 0) * B₂ m₂ ω
  have hP₃_fin : ∀ ε₁ ε₂ m₁ m₂, SimpleAdapted (paFiltration a) (P₃ ε₁ ε₂ m₁ m₂) :=
    fun ε₁ ε₂ m₁ m₂ ↦
      (simpleAdapted_numVert_ite p a bb (m₁ + 1 + ε₁) vb).mul
        (simpleAdapted_numVert_ite p a bc (m₁ + m₂ + 1 + ε₁ + ε₂) vc)
  have hF₃_fin : ∀ m₁ m₂, SimpleAdapted (futureSigma (a + 1)) (F₃ m₁ m₂) := fun m₁ m₂ ↦
    (postVertices_simpleAdapted p (a + 1) b m₁).mul
      ((hB₂_fin m₂).mono (futureSigma_anti (by omega : a + 1 ≤ b + 1)))
  have h3_term : ∀ ε₂ ∈ ({0, 1} : Finset ℕ), ∀ m₂ ∈ Ic,
      ∫ ω in Aa, X₂ ε₂ m₂ ω * stepInd p bb b vb ω * B₂ m₂ ω ∂paMeasure ≤
        stepBar p t ba a ua va *
          ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
            ∫ ω in Set.univ, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure := by
    intro ε₂ _ m₂ _
    have hpt : ∀ ω : PAOmega,
        X₂ ε₂ m₂ ω * stepInd p bb b vb ω * B₂ m₂ ω ≤
          ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
            P₃ ε₁ ε₂ m₁ m₂ ω * stepFactor p t ba a ua va ω * F₃ m₁ m₂ ω := by
      intro ω
      let ε₁₀ : ℕ := if ω (a, 0) ≤ p then 1 else 0
      let m₁₀ : ℕ := postVertices p (a + 1) b ω
      have hε₁₀ : ε₁₀ ∈ ({0, 1} : Finset ℕ) := by dsimp [ε₁₀]; split_ifs <;> simp
      have hm₁₀ : m₁₀ ∈ Ib :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, postVertices_le_sub p (a + 1) b ω⟩
      have hnum_b : paNumVertices p b ω = paNumVertices p a ω + ε₁₀ + m₁₀ := by
        rw [paNumVertices_eq_add_postVertices p (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ b) ω,
          paNumVertices_succ p ha ω]
      have hterm0 : X₂ ε₂ m₂ ω * stepInd p bb b vb ω * B₂ m₂ ω ≤
          P₃ ε₁₀ ε₂ m₁₀ m₂ ω * stepFactor p t ba a ua va ω * F₃ m₁₀ m₂ ω := by
        dsimp [X₂, P₃, F₃]
        rw [ite_eq_left (rfl : postVertices p (a + 1) b ω = m₁₀), one_mul]
        have hvc_eq :
            (if bc then (if paNumVertices p b ω + (m₂ + 1 + ε₂) = vc then (1 : ℝ) else 0) else 1) =
            (if bc then
              (if paNumVertices p a ω + (m₁₀ + m₂ + 1 + ε₁₀ + ε₂) = vc then (1 : ℝ) else 0)
            else 1) := by
          cases bc
          · rfl
          · simp only [↓reduceIte]
            by_cases h : paNumVertices p b ω + (m₂ + 1 + ε₂) = vc
            · rw [ite_eq_left h, ite_eq_left (by omega)]
            · rw [ite_eq_right h, ite_eq_right (by omega)]
        have hvb_eq : stepInd p bb b vb ω =
            (if bb then
              (if paNumVertices p a ω + (m₁₀ + 1 + ε₁₀) = vb then (1 : ℝ) else 0)
            else 1) := by
          cases bb
          · simp [stepInd_def]
          · simp only [stepInd_def, indArr_def, ↓reduceIte]
            by_cases h : paNumVertices p b ω + 1 = vb
            · rw [ite_eq_left h, ite_eq_left (by omega)]
            · rw [ite_eq_right h, ite_eq_right (by omega)]
        rw [hvc_eq, hvb_eq]
        ring_nf
        exact le_rfl
      have hnn_term : ∀ ε₁ m₁, 0 ≤
          P₃ ε₁ ε₂ m₁ m₂ ω * stepFactor p t ba a ua va ω * F₃ m₁ m₂ ω := fun ε₁ m₁ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          (hsf_nn ba a ua va ω))
          (mul_nonneg (by split_ifs <;> norm_num) (by dsimp [B₂]; split_ifs <;> norm_num))
      exact hterm0.trans ((Finset.single_le_sum
        (f := fun m₁ ↦ P₃ ε₁₀ ε₂ m₁ m₂ ω * stepFactor p t ba a ua va ω * F₃ m₁ m₂ ω)
        (fun m₁ _ ↦ hnn_term ε₁₀ m₁) hm₁₀).trans
        (Finset.single_le_sum
          (f := fun ε₁ ↦ ∑ m₁ ∈ Ib, P₃ ε₁ ε₂ m₁ m₂ ω * stepFactor p t ba a ua va ω * F₃ m₁ m₂ ω)
          (fun ε₁ _ ↦ Finset.sum_nonneg fun m₁ _ ↦ hnn_term ε₁ m₁) hε₁₀))
    have hint_l : Integrable (fun ω ↦
        X₂ ε₂ m₂ ω * stepInd p bb b vb ω * B₂ m₂ ω) paMeasure :=
      ((((hX₂_fin ε₂ m₂).mono (hle_pi b)).mul
        ((hstepInd_simple b bb vb).mono (hle_pi b))).mul
        ((hB₂_fin m₂).mono (futureSigma_le (b + 1)))).integrable_paMeasure le_rfl
    have hint_term : ∀ ε₁ m₁, Integrable (fun ω ↦
        P₃ ε₁ ε₂ m₁ m₂ ω * stepFactor p t ba a ua va ω * F₃ m₁ m₂ ω) paMeasure := fun ε₁ m₁ ↦
      ((((hP₃_fin ε₁ ε₂ m₁ m₂).mono (hle_pi a)).mul hfa_pi).mul
        ((hF₃_fin m₁ m₂).mono (futureSigma_le (a + 1)))).integrable_paMeasure le_rfl
    have hint_r : Integrable (fun ω ↦ ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
        P₃ ε₁ ε₂ m₁ m₂ ω * stepFactor p t ba a ua va ω * F₃ m₁ m₂ ω) paMeasure :=
      integrable_finset_sum_mem _ _ fun ε₁ _ ↦
        integrable_finset_sum_mem _ _ fun m₁ _ ↦ hint_term ε₁ m₁
    calc ∫ ω in Aa, X₂ ε₂ m₂ ω * stepInd p bb b vb ω * B₂ m₂ ω ∂paMeasure
        ≤ ∫ ω in Aa, ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
            P₃ ε₁ ε₂ m₁ m₂ ω * stepFactor p t ba a ua va ω * F₃ m₁ m₂ ω ∂paMeasure :=
          setIntegral_mono_ae hint_l.integrableOn hint_r.integrableOn (ae_of_all _ hpt)
      _ = ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
            ∫ ω in Aa, P₃ ε₁ ε₂ m₁ m₂ ω * stepFactor p t ba a ua va ω * F₃ m₁ m₂ ω ∂paMeasure := by
          rw [integral_finset_sum_mem _ _ _ fun ε₁ _ ↦
            integrable_finset_sum_mem _ _ fun m₁ _ ↦ hint_term ε₁ m₁]
          refine Finset.sum_congr rfl fun ε₁ _ ↦ ?_
          rw [integral_finset_sum_mem _ _ _ fun m₁ _ ↦ hint_term ε₁ m₁]
      _ ≤ ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
            stepBar p t ba a ua va *
              ∫ ω in Aa, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure := by
          refine Finset.sum_le_sum fun ε₁ _ ↦ Finset.sum_le_sum fun m₁ _ ↦ ?_
          exact peel_stepFactor_with_past hp0 hp1 ht ha hua1 huava ba
            (measurableSet_goodUpTo p t i j k a) (hgood_cond a ua va ha hua_mem hva_mem)
            (hP₃_fin ε₁ ε₂ m₁ m₂)
            (fun ω ↦ mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
            (hF₃_fin m₁ m₂)
      _ = stepBar p t ba a ua va *
            ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
              ∫ ω in Aa, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ε₁ _ ↦ by rw [Finset.mul_sum]
      _ ≤ stepBar p t ba a ua va *
            ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
              ∫ ω in Set.univ, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε₁ _ ↦
            Finset.sum_le_sum fun m₁ _ ↦ ?_) (hbar_nn ba a ua va)
          have hi_univ : Integrable (fun ω ↦
              P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω) paMeasure :=
            ((((hP₃_fin ε₁ ε₂ m₁ m₂).mono (hle_pi a)).mul
              ((hstepInd_simple a ba va).mono (hle_pi a))).mul
              ((hF₃_fin m₁ m₂).mono (futureSigma_le (a + 1)))).integrable_paMeasure le_rfl
          exact setIntegral_mono_set hi_univ.integrableOn
            (ae_of_all _ fun ω ↦ mul_nonneg
              (mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
                (hind_nn ba a va ω))
              (mul_nonneg (by split_ifs <;> norm_num) (by dsimp [B₂]; split_ifs <;> norm_num)))
            (Filter.Eventually.of_forall (Set.subset_univ _))
  -- Step 4: collapse `m₁, m₂` sums on `Set.univ` and bound each `(ε₁, ε₂)` by `orderedVertBound`
  have h4 : ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
        ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
          ∫ ω in Set.univ, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure ≤
      4 * orderedVertBound p ba bb bc a b c va vb vc := by
    have hswap :
        ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
          ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
            ∫ ω in Set.univ, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure =
        ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ ε₁ ∈ ({0, 1} : Finset ℕ),
          ∫ ω in Set.univ,
            ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
              P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure := by
      refine Finset.sum_congr rfl fun ε₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε₁ _ ↦ ?_
      have hi_term : ∀ m₂ m₁, Integrable (fun ω ↦
          P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω) paMeasure :=
        fun m₂ m₁ ↦ ((((hP₃_fin ε₁ ε₂ m₁ m₂).mono (hle_pi a)).mul
          ((hstepInd_simple a ba va).mono (hle_pi a))).mul
          ((hF₃_fin m₁ m₂).mono (futureSigma_le (a + 1)))).integrable_paMeasure le_rfl
      conv_rhs =>
        rw [integral_finset_sum_mem _ _ _ fun m₂ _ ↦
          integrable_finset_sum_mem _ _ fun m₁ _ ↦ hi_term m₂ m₁]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      exact (integral_finset_sum_mem _ _ _ fun m₁ _ ↦ hi_term m₂ m₁).symm
    have hinner_bound : ∀ ε₂ ∈ ({0, 1} : Finset ℕ), ∀ ε₁ ∈ ({0, 1} : Finset ℕ),
        ∫ ω in Set.univ,
          ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
            P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure ≤
          orderedVertBound p ba bb bc a b c va vb vc := by
      intro ε₂ hε₂ ε₁ hε₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hε₁ hε₂
      have hcoll : ∀ ω : PAOmega,
          ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
            P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω =
          P₃ ε₁ ε₂ (postVertices p (a + 1) b ω) (postVertices p (b + 1) c ω) ω *
            stepInd p ba a va ω := by
        intro ω
        have hm₁₀ : postVertices p (a + 1) b ω ∈ Ib :=
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, postVertices_le_sub p (a + 1) b ω⟩
        have hm₂₀ : postVertices p (b + 1) c ω ∈ Ic :=
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, postVertices_le_sub p (b + 1) c ω⟩
        rw [Finset.sum_eq_single (postVertices p (b + 1) c ω),
          Finset.sum_eq_single (postVertices p (a + 1) b ω)]
        · dsimp [F₃, B₂]; simp
        · intro m₁ _ hm₁; dsimp [F₃]; simp [Ne.symm hm₁]
        · intro hnot; exact absurd hm₁₀ hnot
        · intro m₂ _ hm₂
          refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
          dsimp [F₃, B₂]; simp [Ne.symm hm₂]
        · intro hnot; exact absurd hm₂₀ hnot
      have hmeas_int : ∀ S : Set PAOmega, MeasurableSet S →
          ∫ ω in Set.univ, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂paMeasure = paMeasure.real S := by
        intro S hS
        rw [setIntegral_univ, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
      have h_ind_le : ∀ (ω : PAOmega) (S : Set PAOmega) (x : ℝ),
          (x = 0 ∨ x = 1) → (x = 1 → ω ∈ S) →
          x ≤ S.indicator (fun _ ↦ (1 : ℝ)) ω := by
        intro ω S x hx hmem
        rcases hx with rfl | rfl
        · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
        · rw [Set.indicator_of_mem (hmem rfl)]
      have h_rel_b : ∀ ω : PAOmega,
          paNumVertices p a ω + (postVertices p (a + 1) b ω + 1 + ε₁) = vb →
          ∃ d₁ ∈ Finset.Icc 0 5, paNumVertices p b ω + d₁ = vb + 2 := by
        intro ω h
        have hb_eq : paNumVertices p b ω =
            paNumVertices p a ω + (if ω (a, 0) ≤ p then 1 else 0) +
              postVertices p (a + 1) b ω := by
          rw [paNumVertices_eq_add_postVertices p (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ b) ω,
            paNumVertices_succ p ha ω]
        split_ifs at hb_eq
        · exact ⟨2 + ε₁, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨3 + ε₁, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have h_rel_c : ∀ ω : PAOmega,
          paNumVertices p a ω +
            (postVertices p (a + 1) b ω + postVertices p (b + 1) c ω + 1 + ε₁ + ε₂) = vc →
          ∃ d₂ ∈ Finset.Icc 0 5, paNumVertices p c ω + d₂ = vc + 2 := by
        intro ω h
        have hc_eq : paNumVertices p c ω =
            paNumVertices p a ω + (if ω (a, 0) ≤ p then 1 else 0) +
              postVertices p (a + 1) b ω + (if ω (b, 0) ≤ p then 1 else 0) +
              postVertices p (b + 1) c ω := by
          rw [paNumVertices_eq_add_postVertices p (by omega : 1 ≤ b + 1) (by omega : b + 1 ≤ c) ω,
            paNumVertices_succ p (by omega : 1 ≤ b) ω,
            paNumVertices_eq_add_postVertices p (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ b) ω,
            paNumVertices_succ p ha ω]
        split_ifs at hc_eq
        · exact ⟨1 + ε₁ + ε₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨2 + ε₁ + ε₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨2 + ε₁ + ε₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨3 + ε₁ + ε₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hmeas_nv : ∀ (r k w : ℕ), MeasurableSet {ω : PAOmega | paNumVertices p r ω + k = w} := by
        intro r k w
        have hfin := simpleAdapted_numVert_ite p r true k w
        have heq : {ω : PAOmega | paNumVertices p r ω + k = w} =
            (fun ω ↦ if true then (if paNumVertices p r ω + k = w then (1 : ℝ) else 0) else 1) ⁻¹'
              {1} := by
          ext ω; simp
        rw [heq]
        exact (hle_pi r) _ (hfin.stronglyMeasurable.measurable (measurableSet_singleton 1))
      have hint_lhs : Integrable (fun ω ↦
          ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
            P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω) paMeasure :=
        integrable_finset_sum_mem _ _ fun m₂ _ ↦ integrable_finset_sum_mem _ _ fun m₁ _ ↦
          ((((hP₃_fin ε₁ ε₂ m₁ m₂).mono (hle_pi a)).mul
            ((hstepInd_simple a ba va).mono (hle_pi a))).mul
            ((hF₃_fin m₁ m₂).mono (futureSigma_le (a + 1)))).integrable_paMeasure le_rfl
      cases ba <;> cases bb <;> cases bc
      · -- false, false, false
        have heq : (fun ω ↦ ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
            P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p false a va ω * F₃ m₁ m₂ ω) =
            Set.univ.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; rw [hcoll ω]; simp [P₃, stepInd_def]
        rw [setIntegral_congr_fun MeasurableSet.univ fun ω _ ↦ congrFun heq ω,
          hmeas_int Set.univ MeasurableSet.univ, probReal_univ]
        simp [orderedVertBound]
      · -- false, false, true
        let Sc : Set PAOmega := ⋃ d ∈ Finset.Icc 0 5, {ω | paNumVertices p c ω + d = vc + 2}
        have hSc : MeasurableSet Sc :=
          Finset.measurableSet_biUnion _ fun d _ ↦ hmeas_nv c d (vc + 2)
        have hle_ae : ∀ ω : PAOmega,
            ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p false a va ω * F₃ m₁ m₂ ω ≤
              Sc.indicator (fun _ ↦ (1 : ℝ)) ω := by
          intro ω; rw [hcoll ω]; dsimp [P₃, Sc]
          simp only [Bool.false_eq_true, ↓reduceIte, stepInd_def, one_mul, mul_one]
          refine h_ind_le ω _ _ (by split_ifs <;> simp) fun h1 ↦ ?_
          have hcond : paNumVertices p a ω +
              (postVertices p (a + 1) b ω + postVertices p (b + 1) c ω + 1 + ε₁ + ε₂) = vc := by
            by_contra hne; rw [ite_eq_right hne] at h1; norm_num at h1
          obtain ⟨d, hd, hcd⟩ := h_rel_c ω hcond
          exact Set.mem_biUnion hd hcd
        calc ∫ ω in Set.univ, ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
              P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p false a va ω * F₃ m₁ m₂ ω ∂paMeasure
            ≤ ∫ ω in Set.univ, Sc.indicator (fun _ ↦ (1 : ℝ)) ω ∂paMeasure :=
              setIntegral_mono_ae hint_lhs.integrableOn
                ((integrable_const (1 : ℝ)).indicator hSc).integrableOn (ae_of_all _ hle_ae)
          _ = paMeasure.real Sc := hmeas_int Sc hSc
          _ ≤ ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p c ω + d = vc + 2} :=
              measureReal_biUnion_finset_le _ _
          _ = orderedVertBound p false false true a b c va vb vc := rfl
      · -- false, true, false
        let Sb : Set PAOmega := ⋃ d ∈ Finset.Icc 0 5, {ω | paNumVertices p b ω + d = vb + 2}
        have hSb : MeasurableSet Sb :=
          Finset.measurableSet_biUnion _ fun d _ ↦ hmeas_nv b d (vb + 2)
        have hle_ae : ∀ ω : PAOmega,
            ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
              P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p false a va ω * F₃ m₁ m₂ ω ≤
              Sb.indicator (fun _ ↦ (1 : ℝ)) ω := by
          intro ω; rw [hcoll ω]; dsimp [P₃, Sb]
          simp only [Bool.false_eq_true, ↓reduceIte, stepInd_def, mul_one]
          refine h_ind_le ω _ _ (by split_ifs <;> simp) fun h1 ↦ ?_
          have hcond : paNumVertices p a ω + (postVertices p (a + 1) b ω + 1 + ε₁) = vb := by
            by_contra hne; rw [ite_eq_right hne] at h1; norm_num at h1
          obtain ⟨d, hd, hbd⟩ := h_rel_b ω hcond
          exact Set.mem_biUnion hd hbd
        calc ∫ ω in Set.univ, ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
              P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p false a va ω * F₃ m₁ m₂ ω ∂paMeasure
            ≤ ∫ ω in Set.univ, Sb.indicator (fun _ ↦ (1 : ℝ)) ω ∂paMeasure :=
              setIntegral_mono_ae hint_lhs.integrableOn
                ((integrable_const (1 : ℝ)).indicator hSb).integrableOn (ae_of_all _ hle_ae)
          _ = paMeasure.real Sb := hmeas_int Sb hSb
          _ ≤ ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p b ω + d = vb + 2} :=
              measureReal_biUnion_finset_le _ _
          _ = orderedVertBound p false true false a b c va vb vc := rfl
      · -- false, true, true
        let Sbc : Set PAOmega :=
          ⋃ d₁ ∈ Finset.Icc 0 5, ⋃ d₂ ∈ Finset.Icc 0 5,
            ({ω | paNumVertices p b ω + d₁ = vb + 2} ∩ {ω | paNumVertices p c ω + d₂ = vc + 2})
        have hSbc : MeasurableSet Sbc :=
          Finset.measurableSet_biUnion _ fun d₁ _ ↦ Finset.measurableSet_biUnion _ fun d₂ _ ↦
            (hmeas_nv b d₁ (vb + 2)).inter (hmeas_nv c d₂ (vc + 2))
        have hle_ae : ∀ ω : PAOmega,
            ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p false a va ω * F₃ m₁ m₂ ω ≤
              Sbc.indicator (fun _ ↦ (1 : ℝ)) ω := by
          intro ω; rw [hcoll ω]; dsimp [P₃, Sbc]
          simp only [Bool.false_eq_true, ↓reduceIte, stepInd_def, mul_one]
          refine h_ind_le ω _ _ (by split_ifs <;> norm_num) fun h1 ↦ ?_
          have hcond_b : paNumVertices p a ω + (postVertices p (a + 1) b ω + 1 + ε₁) = vb := by
            by_contra hne; rw [ite_eq_right hne] at h1; norm_num at h1
          have hcond_c : paNumVertices p a ω +
              (postVertices p (a + 1) b ω + postVertices p (b + 1) c ω + 1 + ε₁ + ε₂) = vc := by
            by_contra hne; rw [ite_eq_right hne] at h1; norm_num at h1
          obtain ⟨d₁, hd₁, hbd₁⟩ := h_rel_b ω hcond_b
          obtain ⟨d₂, hd₂, hcd₂⟩ := h_rel_c ω hcond_c
          exact Set.mem_biUnion hd₁ (Set.mem_biUnion hd₂ ⟨hbd₁, hcd₂⟩)
        calc ∫ ω in Set.univ, ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
              P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p false a va ω * F₃ m₁ m₂ ω ∂paMeasure
            ≤ ∫ ω in Set.univ, Sbc.indicator (fun _ ↦ (1 : ℝ)) ω ∂paMeasure :=
              setIntegral_mono_ae hint_lhs.integrableOn
                ((integrable_const (1 : ℝ)).indicator hSbc).integrableOn (ae_of_all _ hle_ae)
          _ = paMeasure.real Sbc := hmeas_int Sbc hSbc
          _ ≤ ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
                paMeasure.real ({ω | paNumVertices p b ω + d₁ = vb + 2} ∩
                  {ω | paNumVertices p c ω + d₂ = vc + 2}) :=
              (measureReal_biUnion_finset_le _ _).trans
                (Finset.sum_le_sum fun d₁ _ ↦ measureReal_biUnion_finset_le _ _)
          _ = orderedVertBound p false true true a b c va vb vc := rfl
      · -- true, false, false
        let Sa : Set PAOmega := ⋃ d ∈ Finset.Icc 0 5, {ω | paNumVertices p a ω + d = va + 2}
        have hSa : MeasurableSet Sa :=
          Finset.measurableSet_biUnion _ fun d _ ↦ hmeas_nv a d (va + 2)
        have hle_ae : ∀ ω : PAOmega,
            ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p true a va ω * F₃ m₁ m₂ ω ≤
              Sa.indicator (fun _ ↦ (1 : ℝ)) ω := by
          intro ω; rw [hcoll ω]; dsimp [P₃, Sa]
          simp only [↓reduceIte, stepInd_def, indArr_def, one_mul]
          refine h_ind_le ω _ _ (by split_ifs <;> simp) fun h1 ↦ ?_
          have hcond : paNumVertices p a ω + 1 = va := by
            by_contra hne; rw [ite_eq_right hne] at h1; norm_num at h1
          have had : paNumVertices p a ω + 3 = va + 2 := by omega
          exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) had
        calc ∫ ω in Set.univ, ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
              P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p true a va ω * F₃ m₁ m₂ ω ∂paMeasure
            ≤ ∫ ω in Set.univ, Sa.indicator (fun _ ↦ (1 : ℝ)) ω ∂paMeasure :=
              setIntegral_mono_ae hint_lhs.integrableOn
                ((integrable_const (1 : ℝ)).indicator hSa).integrableOn (ae_of_all _ hle_ae)
          _ = paMeasure.real Sa := hmeas_int Sa hSa
          _ ≤ ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p a ω + d = va + 2} :=
              measureReal_biUnion_finset_le _ _
          _ = orderedVertBound p true false false a b c va vb vc := rfl
      · -- true, false, true
        let Sac : Set PAOmega :=
          ⋃ d₁ ∈ Finset.Icc 0 5, ⋃ d₂ ∈ Finset.Icc 0 5,
            ({ω | paNumVertices p a ω + d₁ = va + 2} ∩ {ω | paNumVertices p c ω + d₂ = vc + 2})
        have hSac : MeasurableSet Sac :=
          Finset.measurableSet_biUnion _ fun d₁ _ ↦ Finset.measurableSet_biUnion _ fun d₂ _ ↦
            (hmeas_nv a d₁ (va + 2)).inter (hmeas_nv c d₂ (vc + 2))
        have hle_ae : ∀ ω : PAOmega,
            ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p true a va ω * F₃ m₁ m₂ ω ≤
              Sac.indicator (fun _ ↦ (1 : ℝ)) ω := by
          intro ω; rw [hcoll ω]; dsimp [P₃, Sac]
          simp only [↓reduceIte, stepInd_def, indArr_def, one_mul]
          refine h_ind_le ω _ _ (by split_ifs <;> norm_num) fun h1 ↦ ?_
          have hcond_a : paNumVertices p a ω + 1 = va := by
            by_contra hne; rw [ite_eq_right hne] at h1; norm_num at h1
          have hcond_c : paNumVertices p a ω +
              (postVertices p (a + 1) b ω + postVertices p (b + 1) c ω + 1 + ε₁ + ε₂) = vc := by
            by_contra hne; rw [ite_eq_right hne] at h1; norm_num at h1
          obtain ⟨d₂, hd₂, hcd₂⟩ := h_rel_c ω hcond_c
          have had : paNumVertices p a ω + 3 = va + 2 := by omega
          exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (Set.mem_biUnion hd₂ ⟨had, hcd₂⟩)
        calc ∫ ω in Set.univ, ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
              P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p true a va ω * F₃ m₁ m₂ ω ∂paMeasure
            ≤ ∫ ω in Set.univ, Sac.indicator (fun _ ↦ (1 : ℝ)) ω ∂paMeasure :=
              setIntegral_mono_ae hint_lhs.integrableOn
                ((integrable_const (1 : ℝ)).indicator hSac).integrableOn (ae_of_all _ hle_ae)
          _ = paMeasure.real Sac := hmeas_int Sac hSac
          _ ≤ ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
                paMeasure.real ({ω | paNumVertices p a ω + d₁ = va + 2} ∩
                  {ω | paNumVertices p c ω + d₂ = vc + 2}) :=
              (measureReal_biUnion_finset_le _ _).trans
                (Finset.sum_le_sum fun d₁ _ ↦ measureReal_biUnion_finset_le _ _)
          _ = orderedVertBound p true false true a b c va vb vc := rfl
      · -- true, true, false
        let Sab : Set PAOmega :=
          ⋃ d₁ ∈ Finset.Icc 0 5, ⋃ d₂ ∈ Finset.Icc 0 5,
            ({ω | paNumVertices p a ω + d₁ = va + 2} ∩ {ω | paNumVertices p b ω + d₂ = vb + 2})
        have hSab : MeasurableSet Sab :=
          Finset.measurableSet_biUnion _ fun d₁ _ ↦ Finset.measurableSet_biUnion _ fun d₂ _ ↦
            (hmeas_nv a d₁ (va + 2)).inter (hmeas_nv b d₂ (vb + 2))
        have hle_ae : ∀ ω : PAOmega,
            ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p true a va ω * F₃ m₁ m₂ ω ≤
              Sab.indicator (fun _ ↦ (1 : ℝ)) ω := by
          intro ω; rw [hcoll ω]; dsimp [P₃, Sab]
          simp only [↓reduceIte, stepInd_def, indArr_def, mul_one]
          refine h_ind_le ω _ _ (by split_ifs <;> norm_num) fun h1 ↦ ?_
          have hcond_a : paNumVertices p a ω + 1 = va := by
            by_contra hne; rw [ite_eq_right hne] at h1; norm_num at h1
          have hcond_b : paNumVertices p a ω + (postVertices p (a + 1) b ω + 1 + ε₁) = vb := by
            by_contra hne; rw [ite_eq_right hne] at h1; norm_num at h1
          obtain ⟨d₂, hd₂, hbd₂⟩ := h_rel_b ω hcond_b
          have had : paNumVertices p a ω + 3 = va + 2 := by omega
          exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (Set.mem_biUnion hd₂ ⟨had, hbd₂⟩)
        calc ∫ ω in Set.univ, ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
              P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p true a va ω * F₃ m₁ m₂ ω ∂paMeasure
            ≤ ∫ ω in Set.univ, Sab.indicator (fun _ ↦ (1 : ℝ)) ω ∂paMeasure :=
              setIntegral_mono_ae hint_lhs.integrableOn
                ((integrable_const (1 : ℝ)).indicator hSab).integrableOn (ae_of_all _ hle_ae)
          _ = paMeasure.real Sab := hmeas_int Sab hSab
          _ ≤ ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
                paMeasure.real ({ω | paNumVertices p a ω + d₁ = va + 2} ∩
                  {ω | paNumVertices p b ω + d₂ = vb + 2}) :=
              (measureReal_biUnion_finset_le _ _).trans
                (Finset.sum_le_sum fun d₁ _ ↦ measureReal_biUnion_finset_le _ _)
          _ = orderedVertBound p true true false a b c va vb vc := rfl
      · exact absurd ⟨rfl, rfl, rfl⟩ hnot3
    have h4_sum : ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ ε₁ ∈ ({0, 1} : Finset ℕ),
          ∫ ω in Set.univ,
            ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
              P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure ≤
        4 * orderedVertBound p ba bb bc a b c va vb vc := by
      have hcard2 : (({0, 1} : Finset ℕ).card : ℝ) = 2 := by simp
      calc ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ ε₁ ∈ ({0, 1} : Finset ℕ),
            ∫ ω in Set.univ, ∑ m₂ ∈ Ic, ∑ m₁ ∈ Ib,
              P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure
          ≤ ∑ _ε₂ ∈ ({0, 1} : Finset ℕ), ∑ _ε₁ ∈ ({0, 1} : Finset ℕ),
              orderedVertBound p ba bb bc a b c va vb vc :=
            Finset.sum_le_sum fun ε₂ hε₂ ↦ Finset.sum_le_sum fun ε₁ hε₁ ↦
              hinner_bound ε₂ hε₂ ε₁ hε₁
        _ = 4 * orderedVertBound p ba bb bc a b c va vb vc := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard2]; ring
    exact hswap.trans_le h4_sum
  calc ∫ ω in GoodUpTo p t i j k t,
        stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
          stepFactor p t bc c uc vc ω ∂paMeasure
      ≤ stepBar p t bc c uc vc *
          ∫ ω in Ab,
            stepFactor p t ba a ua va ω * stepFactor p t bb b ub vb ω *
              stepInd p bc c vc ω ∂paMeasure := h1
    _ ≤ stepBar p t bc c uc vc * (stepBar p t bb b ub vb *
          ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
            ∫ ω in Aa, X₂ ε₂ m₂ ω * stepInd p bb b vb ω * B₂ m₂ ω ∂paMeasure) :=
        mul_le_mul_of_nonneg_left h2 (hbar_nn bc c uc vc)
    _ ≤ stepBar p t bc c uc vc * (stepBar p t bb b ub vb *
          ∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
            stepBar p t ba a ua va *
              ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
                ∫ ω in Set.univ, P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ε₂ hε₂ ↦ Finset.sum_le_sum fun m₂ hm₂ ↦ h3_term ε₂ hε₂ m₂ hm₂)
          (hbar_nn bb b ub vb)) (hbar_nn bc c uc vc)
    _ = stepBar p t ba a ua va * stepBar p t bb b ub vb * stepBar p t bc c uc vc *
          (∑ ε₂ ∈ ({0, 1} : Finset ℕ), ∑ m₂ ∈ Ic,
            ∑ ε₁ ∈ ({0, 1} : Finset ℕ), ∑ m₁ ∈ Ib,
              ∫ ω in Set.univ,
                P₃ ε₁ ε₂ m₁ m₂ ω * stepInd p ba a va ω * F₃ m₁ m₂ ω ∂paMeasure) := by
        simp_rw [← Finset.mul_sum]; ring
    _ ≤ stepBar p t ba a ua va * stepBar p t bb b ub vb * stepBar p t bc c uc vc *
          (4 * orderedVertBound p ba bb bc a b c va vb vc) :=
        mul_le_mul_of_nonneg_left h4
          (mul_nonneg (mul_nonneg (hbar_nn ba a ua va) (hbar_nn bb b ub vb)) (hbar_nn bc c uc vc))
    _ = 4 * stepBar p t ba a ua va * stepBar p t bb b ub vb * stepBar p t bc c uc vc *
          orderedVertBound p ba bb bc a b c va vb vc := by ring

/-- Permutation-invariant arrival-probability factor for distinct steps `(s₁, s₂, s₃)`. -/
noncomputable def vertFactorBound (p : ℝ) (b₁ b₂ b₃ : Bool) (s₁ s₂ s₃ j k : ℕ) : ℝ :=
  match b₁, b₂, b₃ with
  | false, false, false => 1
  | true, false, false =>
    ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p s₁ ω + d = j + 2}
  | false, true, false =>
    ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p s₂ ω + d = k + 2}
  | false, false, true =>
    ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p s₃ ω + d = k + 2}
  | true, true, false =>
    ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
      paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
        {ω | paNumVertices p s₂ ω + d₂ = k + 2})
  | true, false, true =>
    ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
      paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
        {ω | paNumVertices p s₃ ω + d₂ = k + 2})
  | false, true, true => 0
  | true, true, true => 0

theorem vertFactorBound_def (p : ℝ) (b₁ b₂ b₃ : Bool) (s₁ s₂ s₃ j k : ℕ) :
    vertFactorBound p b₁ b₂ b₃ s₁ s₂ s₃ j k =
      match b₁, b₂, b₃ with
      | false, false, false => 1
      | true, false, false =>
        ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p s₁ ω + d = j + 2}
      | false, true, false =>
        ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p s₂ ω + d = k + 2}
      | false, false, true =>
        ∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p s₃ ω + d = k + 2}
      | true, true, false =>
        ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
          paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
            {ω | paNumVertices p s₂ ω + d₂ = k + 2})
      | true, false, true =>
        ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
          paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
            {ω | paNumVertices p s₃ ω + d₂ = k + 2})
      | false, true, true => 0
      | true, true, true => 0 := by
  unfold vertFactorBound; rfl

/-- Unified three-step peeling bound across all six strict orderings of `(s₁, s₂, s₃) ∈
DistinctSteps t` (`\label{eq:ghdom}`, `\label{eq:ghefdom}`, `clus_arxiv.tex:540–600`). -/
theorem three_step_peel_distinct {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t)
    {i j k : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (_hkt : k ≤ t)
    {s₁ s₂ s₃ : ℕ} (hs : (s₁, s₂, s₃) ∈ DistinctSteps t)
    (b₁ b₂ b₃ : Bool) (hno_k2 : ¬ (b₂ = true ∧ b₃ = true)) :
    ∫ ω in GoodUpTo p t i j k t,
      stepFactor p t b₁ s₁ i j ω * stepFactor p t b₂ s₂ j k ω *
        stepFactor p t b₃ s₃ i k ω ∂paMeasure ≤
      4 * stepBar p t b₁ s₁ i j * stepBar p t b₂ s₂ j k * stepBar p t b₃ s₃ i k *
        vertFactorBound p b₁ b₂ b₃ s₁ s₂ s₃ j k := by
  rw [distinctSteps_def] at hs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hs
  rcases hs with ⟨⟨hs₁, hs₂, hs₃⟩, h12, h13, h23⟩
  have hik : i < k := hij.trans hjk
  have hi_mem : i ∈ ({i, j, k} : Finset ℕ) := by simp
  have hj_mem : j ∈ ({i, j, k} : Finset ℕ) := by simp
  have hk_mem : k ∈ ({i, j, k} : Finset ℕ) := by simp
  have hinter_symm : ∀ (r₁ r₂ v₁ v₂ : ℕ),
      (∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
        paMeasure.real ({ω | paNumVertices p r₁ ω + d₁ = v₁ + 2} ∩
          {ω | paNumVertices p r₂ ω + d₂ = v₂ + 2})) =
      ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
        paMeasure.real ({ω | paNumVertices p r₂ ω + d₁ = v₂ + 2} ∩
          {ω | paNumVertices p r₁ ω + d₂ = v₁ + 2}) := by
    intro r₁ r₂ v₁ v₂
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Set.inter_comm]
  rcases lt_trichotomy s₁ s₂ with h12_lt | rfl | h21_lt
  · rcases lt_trichotomy s₂ s₃ with h23_lt | rfl | h32_lt
    · have h := three_step_peel_ordered hp0 hp1 ht hs₁.1 h12_lt h23_lt hs₃.2
        b₁ b₂ b₃ hi hij (by omega) hjk hi hik hi_mem hj_mem hj_mem hk_mem hi_mem hk_mem
        (fun ⟨_, h2, h3⟩ ↦ hno_k2 ⟨h2, h3⟩)
      have hv : orderedVertBound p b₁ b₂ b₃ s₁ s₂ s₃ j k k =
          vertFactorBound p b₁ b₂ b₃ s₁ s₂ s₃ j k := by
        cases b₁ <;> cases b₂ <;> cases b₃
        all_goals first | rfl | exact absurd ⟨rfl, rfl⟩ hno_k2
      rwa [hv] at h
    · exact absurd rfl h23
    · rcases lt_trichotomy s₁ s₃ with h13_lt | rfl | h31_lt
      · have h := three_step_peel_ordered hp0 hp1 ht hs₁.1 h13_lt h32_lt hs₂.2
          b₁ b₃ b₂ hi hij hi hik (by omega) hjk hi_mem hj_mem hi_mem hk_mem hj_mem hk_mem
          (fun ⟨_, h3, h2⟩ ↦ hno_k2 ⟨h2, h3⟩)
        have hv : orderedVertBound p b₁ b₃ b₂ s₁ s₃ s₂ j k k =
            vertFactorBound p b₁ b₂ b₃ s₁ s₂ s₃ j k := by
          cases b₁ <;> cases b₂ <;> cases b₃
          all_goals first | rfl | exact absurd ⟨rfl, rfl⟩ hno_k2
        have hmul_eq : ∀ ω : PAOmega,
            stepFactor p t b₁ s₁ i j ω * stepFactor p t b₂ s₂ j k ω *
              stepFactor p t b₃ s₃ i k ω =
            stepFactor p t b₁ s₁ i j ω * stepFactor p t b₃ s₃ i k ω *
              stepFactor p t b₂ s₂ j k ω := fun ω ↦ by ring
        simp_rw [hmul_eq]
        refine h.trans_eq ?_
        rw [hv]; ring
      · exact absurd rfl h13
      · have h := three_step_peel_ordered hp0 hp1 ht hs₃.1 h31_lt h12_lt hs₂.2
          b₃ b₁ b₂ hi hik hi hij (by omega) hjk hi_mem hk_mem hi_mem hj_mem hj_mem hk_mem
          (fun ⟨h3, _, h2⟩ ↦ hno_k2 ⟨h2, h3⟩)
        have hv : orderedVertBound p b₃ b₁ b₂ s₃ s₁ s₂ k j k =
            vertFactorBound p b₁ b₂ b₃ s₁ s₂ s₃ j k := by
          cases b₁ <;> cases b₂ <;> cases b₃
          all_goals
            first | rfl | exact absurd ⟨rfl, rfl⟩ hno_k2 | exact hinter_symm s₃ s₁ k j
        have hmul_eq : ∀ ω : PAOmega,
            stepFactor p t b₁ s₁ i j ω * stepFactor p t b₂ s₂ j k ω *
              stepFactor p t b₃ s₃ i k ω =
            stepFactor p t b₃ s₃ i k ω * stepFactor p t b₁ s₁ i j ω *
              stepFactor p t b₂ s₂ j k ω := fun ω ↦ by ring
        simp_rw [hmul_eq]
        refine h.trans_eq ?_
        rw [hv]; ring
  · exact absurd rfl h12
  · rcases lt_trichotomy s₁ s₃ with h13_lt | rfl | h31_lt
    · have h := three_step_peel_ordered hp0 hp1 ht hs₂.1 h21_lt h13_lt hs₃.2
        b₂ b₁ b₃ (by omega) hjk hi hij hi hik hj_mem hk_mem hi_mem hj_mem hi_mem hk_mem
        (fun ⟨h2, _, h3⟩ ↦ hno_k2 ⟨h2, h3⟩)
      have hv : orderedVertBound p b₂ b₁ b₃ s₂ s₁ s₃ k j k =
          vertFactorBound p b₁ b₂ b₃ s₁ s₂ s₃ j k := by
        cases b₁ <;> cases b₂ <;> cases b₃
        all_goals
          first | rfl | exact absurd ⟨rfl, rfl⟩ hno_k2 | exact hinter_symm s₂ s₁ k j
      have hmul_eq : ∀ ω : PAOmega,
          stepFactor p t b₁ s₁ i j ω * stepFactor p t b₂ s₂ j k ω *
            stepFactor p t b₃ s₃ i k ω =
          stepFactor p t b₂ s₂ j k ω * stepFactor p t b₁ s₁ i j ω *
            stepFactor p t b₃ s₃ i k ω := fun ω ↦ by ring
      simp_rw [hmul_eq]
      refine h.trans_eq ?_
      rw [hv]; ring
    · exact absurd rfl h13
    · rcases lt_trichotomy s₂ s₃ with h23_lt | rfl | h32_lt
      · have h := three_step_peel_ordered hp0 hp1 ht hs₂.1 h23_lt h31_lt hs₁.2
          b₂ b₃ b₁ (by omega) hjk hi hik hi hij hj_mem hk_mem hi_mem hk_mem hi_mem hj_mem
          (fun ⟨h2, h3, _⟩ ↦ hno_k2 ⟨h2, h3⟩)
        have hv : orderedVertBound p b₂ b₃ b₁ s₂ s₃ s₁ k k j =
            vertFactorBound p b₁ b₂ b₃ s₁ s₂ s₃ j k := by
          cases b₁ <;> cases b₂ <;> cases b₃
          all_goals
            first | rfl | exact absurd ⟨rfl, rfl⟩ hno_k2 |
              exact hinter_symm s₂ s₁ k j | exact hinter_symm s₃ s₁ k j
        have hmul_eq : ∀ ω : PAOmega,
            stepFactor p t b₁ s₁ i j ω * stepFactor p t b₂ s₂ j k ω *
              stepFactor p t b₃ s₃ i k ω =
            stepFactor p t b₂ s₂ j k ω * stepFactor p t b₃ s₃ i k ω *
              stepFactor p t b₁ s₁ i j ω := fun ω ↦ by ring
        simp_rw [hmul_eq]
        refine h.trans_eq ?_
        rw [hv]; ring
      · exact absurd rfl h23
      · have h := three_step_peel_ordered hp0 hp1 ht hs₃.1 h32_lt h21_lt hs₁.2
          b₃ b₂ b₁ hi hik (by omega) hjk hi hij hi_mem hk_mem hj_mem hk_mem hi_mem hj_mem
          (fun ⟨h3, h2, _⟩ ↦ hno_k2 ⟨h2, h3⟩)
        have hv : orderedVertBound p b₃ b₂ b₁ s₃ s₂ s₁ k k j =
            vertFactorBound p b₁ b₂ b₃ s₁ s₂ s₃ j k := by
          cases b₁ <;> cases b₂ <;> cases b₃
          all_goals
            first | rfl | exact absurd ⟨rfl, rfl⟩ hno_k2 |
              exact hinter_symm s₃ s₁ k j | exact hinter_symm s₂ s₁ k j
        have hmul_eq : ∀ ω : PAOmega,
            stepFactor p t b₁ s₁ i j ω * stepFactor p t b₂ s₂ j k ω *
              stepFactor p t b₃ s₃ i k ω =
            stepFactor p t b₃ s₃ i k ω * stepFactor p t b₂ s₂ j k ω *
              stepFactor p t b₁ s₁ i j ω := fun ω ↦ by ring
        simp_rw [hmul_eq]
        refine h.trans_eq ?_
        rw [hv]; ring

end Papers.arxiv_1901_02486
