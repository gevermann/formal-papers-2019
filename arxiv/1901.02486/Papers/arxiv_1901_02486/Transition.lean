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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1901_02486.Process

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Basic

/-!
# Preferential Attachment Transition Law, Measurability, and Conditional Expectations

This module proves the exact `unitUniform` selection probabilities for `pickByDegree`, finite-range
adaptedness of `paState` with respect to `paFiltration`, independence of step coordinates
`(s, 0), (s, 1), (s, 2), (s, 3)` from `paFiltration s`, and the one-step conditional expectation
identities for vertex degrees (`clus_arxiv.tex`, Sections 1.1, 2, 4).

## Main declarations

* `unitUniform_pickByDegree`, `unitUniform_le_p`, `unitUniform_gt_p`: exact preferential-attachment
  selection probabilities under `unitUniform`.
* `FinAdapted`, `paState_finAdapted`: for every `t`, `paState p t` takes values in a finite set
  with `paFiltration t`-measurable fibers, yielding automatic `StronglyMeasurable[paFiltration t]`
  and `Integrable` properties for all graph observables.
* `paMeasure_inter_step_events`: exact factorization of one-step probabilities over
  `paFiltration s` sets into `unitUniform` factors.
* `condExp_degree_succ`: exact one-step conditional expectation
  `paMeasure[fun ω ↦ (paGraph p (s + 1) ω).degree v | paFiltration s]`.

## Source correspondence

Compiled source `clus_arxiv.tex`:
* Section 1.1 (`eq:PArule`, lines 162–170): `unitUniform_pickByDegree`,
  `paMeasure_inter_step_events`.
* Section 2.1 & 2.2 (lines 242–248, 287–325): `condExp_degree_succ`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph Function

namespace Papers.arxiv_1901_02486

/-- `paMeasure` is a probability measure on `PAOmega`. -/
noncomputable instance instIsProbabilityMeasurePaMeasure : IsProbabilityMeasure paMeasure := by
  rw [paMeasure_def]
  infer_instance

/-! ### `unitUniform` Interval and Preferential-Attachment Measures -/

/-- For `0 ≤ b ≤ 1`, `unitUniform.real (Set.Icc 0 b) = b`. -/
lemma unitUniform_Icc_zero_right {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    unitUniform.real (Set.Icc 0 b) = b := by
  have hsub : Set.Icc (0 : ℝ) b ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hb1
  rw [unitUniform_def, Measure.real, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr hsub, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hb0]

/-- For `0 ≤ a ≤ b ≤ 1`, `unitUniform.real (Set.Ico a b) = b - a`. -/
lemma unitUniform_Ico {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    unitUniform.real (Set.Ico a b) = b - a := by
  have hsub : Set.Ico a b ⊆ Set.Icc 0 1 :=
    Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ha0 hb1)
  rw [unitUniform_def, Measure.real, Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr hsub, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- For `0 ≤ p ≤ 1`, `unitUniform.real {x : ℝ | x ≤ p} = p`. -/
lemma unitUniform_le_p {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unitUniform.real {x : ℝ | x ≤ p} = p := by
  have heq : Set.Iic p ∩ Set.Icc 0 1 = Set.Icc 0 p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hp1⟩
  have hset : {x : ℝ | x ≤ p} = Set.Iic p := rfl
  rw [hset, unitUniform_def, Measure.real, Measure.restrict_apply measurableSet_Iic, heq,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hp0]

/-- For `0 ≤ p ≤ 1`, `unitUniform.real {x : ℝ | ¬ x ≤ p} = 1 - p`. -/
lemma unitUniform_gt_p {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unitUniform.real {x : ℝ | ¬ x ≤ p} = 1 - p := by
  have hcompl : {x : ℝ | ¬ x ≤ p} = (Set.Iic p)ᶜ := rfl
  have hsum := measureReal_add_measureReal_compl (μ := unitUniform)
    (measurableSet_Iic (a := p))
  rw [probReal_univ] at hsum
  have hle : unitUniform.real (Set.Iic p) = p := unitUniform_le_p hp0 hp1
  rw [hcompl]
  linarith

/-- Measurability of the fiber `{x : ℝ | pickByDegree G n s x = u}`. -/
lemma measurableSet_pickByDegree_eq (G : Graph ℕ ℕ) (n s u : ℕ) :
    MeasurableSet {x : ℝ | pickByDegree G n s x = u} := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hno : ∀ x : ℝ, ¬ ∃ w ∈ Finset.Icc 1 n,
        (cumDeg G (w - 1) : ℝ) / (2 * ((0 : ℕ) : ℝ)) ≤ x ∧
          x < (cumDeg G w : ℝ) / (2 * ((0 : ℕ) : ℝ)) := by
      rintro x ⟨w, _, h1, h2⟩
      simp only [Nat.cast_zero, mul_zero, div_zero] at h1 h2
      linarith
    have heq : {x : ℝ | pickByDegree G n 0 x = u} = {x : ℝ | (1 : ℕ) = u} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [pickByDegree_def, dite_eq_right (hno x)]
    rw [heq]
    by_cases hu : (1 : ℕ) = u <;> simp [hu]
  · have hs_pos : (0 : ℝ) < 2 * (s : ℝ) := by positivity
    have hmono : Monotone (cumDeg G) := by
      intro a b hab
      rw [cumDeg_def, cumDeg_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
        fun _ _ _ ↦ Nat.zero_le _
    have huniq : ∀ v₁ v₂ : ℕ, ∀ x : ℝ,
        (cumDeg G (v₁ - 1) : ℝ) / (2 * (s : ℝ)) ≤ x →
        x < (cumDeg G v₁ : ℝ) / (2 * (s : ℝ)) →
        (cumDeg G (v₂ - 1) : ℝ) / (2 * (s : ℝ)) ≤ x →
        x < (cumDeg G v₂ : ℝ) / (2 * (s : ℝ)) →
        v₁ = v₂ := by
      intro v₁ v₂ x ha1 hb1 ha2 hb2
      have h12 : cumDeg G (v₁ - 1) < cumDeg G v₂ := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hs_pos).mp (ha1.trans_lt hb2)
      have h21 : cumDeg G (v₂ - 1) < cumDeg G v₁ := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hs_pos).mp (ha2.trans_lt hb1)
      have hle1 : v₁ ≤ v₂ := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge (hmono (by omega : v₂ ≤ v₁ - 1)) h12
      have hle2 : v₂ ≤ v₁ := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge (hmono (by omega : v₁ ≤ v₂ - 1)) h21
      omega
    let E : Set ℝ := ⋃ w ∈ Finset.Icc 1 n,
      Set.Ico ((cumDeg G (w - 1) : ℝ) / (2 * (s : ℝ)))
        ((cumDeg G w : ℝ) / (2 * (s : ℝ)))
    have hEm : MeasurableSet E :=
      Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico
    let Iu : Set ℝ := if u ∈ Finset.Icc 1 n then
      Set.Ico ((cumDeg G (u - 1) : ℝ) / (2 * (s : ℝ)))
        ((cumDeg G u : ℝ) / (2 * (s : ℝ)))
      else ∅
    have hIum : MeasurableSet Iu := by
      dsimp [Iu]; split_ifs
      · exact measurableSet_Ico
      · exact MeasurableSet.empty
    have heq : {x : ℝ | pickByDegree G n s x = u} =
        Iu ∪ (if u = 1 then Eᶜ else ∅) := by
      ext x
      rw [Set.mem_ofPred_eq, pickByDegree_def]
      have hex_iff : (∃ w ∈ Finset.Icc 1 n,
          (cumDeg G (w - 1) : ℝ) / (2 * (s : ℝ)) ≤ x ∧
            x < (cumDeg G w : ℝ) / (2 * (s : ℝ))) ↔ x ∈ E := by
        simp only [E, Set.mem_iUnion, Set.mem_Ico, exists_prop]
      by_cases h : ∃ w ∈ Finset.Icc 1 n,
          (cumDeg G (w - 1) : ℝ) / (2 * (s : ℝ)) ≤ x ∧
            x < (cumDeg G w : ℝ) / (2 * (s : ℝ))
      · rw [dite_eq_left h]
        have hxE : x ∈ E := hex_iff.mp h
        have hspec := Classical.choose_spec h
        simp only [Set.mem_union, Iu]
        constructor
        · intro hch
          left
          have hmem := hspec.1
          rw [hch] at hmem
          simp only [hmem, ↓reduceIte, Set.mem_Ico]
          rw [← hch]
          exact hspec.2
        · rintro (hleft | hright)
          · by_cases hu_mem : u ∈ Finset.Icc 1 n
            · simp only [hu_mem, ↓reduceIte, Set.mem_Ico] at hleft
              exact huniq _ u x hspec.2.1 hspec.2.2 hleft.1 hleft.2
            · simp [hu_mem] at hleft
          · by_cases hu1 : u = 1
            · simp only [hu1, ↓reduceIte, Set.mem_compl_iff] at hright
              exact absurd hxE hright
            · simp [hu1] at hright
      · rw [dite_eq_right h]
        have hnxE : x ∉ E := fun hxE ↦ h (hex_iff.mpr hxE)
        simp only [Set.mem_union, Iu]
        constructor
        · rintro rfl
          right
          simp [hnxE]
        · rintro (hleft | hright)
          · by_cases hu_mem : u ∈ Finset.Icc 1 n
            · simp only [hu_mem, ↓reduceIte] at hleft
              exact absurd (hex_iff.mp ⟨u, hu_mem, hleft⟩) hnxE
            · simp [hu_mem] at hleft
          · by_cases hu1 : u = 1
            · exact hu1.symm
            · simp [hu1] at hright
    rw [heq]
    refine hIum.union ?_
    split_ifs
    · exact hEm.compl
    · exact MeasurableSet.empty

/-- For `x ∈ Set.Ioo 0 1` and `G` with `∑ v ∈ Finset.Icc 1 n, G.degree v = 2 * s` (`1 ≤ s`),
`pickByDegree G n s x = u` (for `u ∈ Finset.Icc 1 n`) iff `x` lies in the `u`-th interval
`[cumDeg G (u - 1) / (2 * s), cumDeg G u / (2 * s))`. -/
lemma pickByDegree_eq_iff_mem_Ico {G : Graph ℕ ℕ} {n s u : ℕ} (hs : 1 ≤ s)
    (hsum : ∑ v ∈ Finset.Icc 1 n, G.degree v = 2 * s) (hu : u ∈ Finset.Icc 1 n)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    pickByDegree G n s x = u ↔
      x ∈ Set.Ico ((cumDeg G (u - 1) : ℝ) / (2 * (s : ℝ)))
        ((cumDeg G u : ℝ) / (2 * (s : ℝ))) := by
  have hs_pos : (0 : ℝ) < 2 * (s : ℝ) := by positivity
  have hmono : Monotone (cumDeg G) := by
    intro a b hab
    rw [cumDeg_def, cumDeg_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
      fun _ _ _ ↦ Nat.zero_le _
  have hex : ∃ v ∈ Finset.Icc 1 n,
      (cumDeg G (v - 1) : ℝ) / (2 * (s : ℝ)) ≤ x ∧
        x < (cumDeg G v : ℝ) / (2 * (s : ℝ)) := by
    let S := (Finset.Icc 1 n).filter fun v ↦ x < (cumDeg G v : ℝ) / (2 * (s : ℝ))
    have hne : S.Nonempty := by
      refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1.trans
        (Finset.mem_Icc.mp hu).2, le_rfl⟩, ?_⟩⟩
      have hn_eq : (cumDeg G n : ℝ) / (2 * (s : ℝ)) = 1 := by
        rw [cumDeg_def, hsum, Nat.cast_mul, Nat.cast_ofNat, div_self hs_pos.ne']
      linarith
    let v₀ := S.min' hne
    have hv₀_mem := Finset.mem_filter.mp (S.min'_mem hne)
    refine ⟨v₀, hv₀_mem.1, ?_, hv₀_mem.2⟩
    have hv₀_ge1 : 1 ≤ v₀ := (Finset.mem_Icc.mp hv₀_mem.1).1
    by_cases hv₀_eq1 : v₀ = 1
    · rw [hv₀_eq1]
      have hc0 : cumDeg G (1 - 1) = 0 := by simp [cumDeg_def]
      rw [hc0, Nat.cast_zero, zero_div]
      exact hx0.le
    · by_contra hlt
      push Not at hlt
      have hv₀_pred_mem : v₀ - 1 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
          (Nat.sub_le v₀ 1).trans (Finset.mem_Icc.mp hv₀_mem.1).2⟩, hlt⟩
      have hle := S.min'_le (v₀ - 1) hv₀_pred_mem
      omega
  have huniq : ∀ v₁ v₂ : ℕ,
      (cumDeg G (v₁ - 1) : ℝ) / (2 * (s : ℝ)) ≤ x →
      x < (cumDeg G v₁ : ℝ) / (2 * (s : ℝ)) →
      (cumDeg G (v₂ - 1) : ℝ) / (2 * (s : ℝ)) ≤ x →
      x < (cumDeg G v₂ : ℝ) / (2 * (s : ℝ)) →
      v₁ = v₂ := by
    intro v₁ v₂ ha1 hb1 ha2 hb2
    have h12 : cumDeg G (v₁ - 1) < cumDeg G v₂ := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hs_pos).mp (ha1.trans_lt hb2)
    have h21 : cumDeg G (v₂ - 1) < cumDeg G v₁ := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hs_pos).mp (ha2.trans_lt hb1)
    have hle1 : v₁ ≤ v₂ := by
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge (hmono (by omega : v₂ ≤ v₁ - 1)) h12
    have hle2 : v₂ ≤ v₁ := by
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge (hmono (by omega : v₁ ≤ v₂ - 1)) h21
    omega
  rw [pickByDegree_def, dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  simp only [Set.mem_Ico]
  constructor
  · rintro rfl
    exact hspec.2
  · rintro ⟨hlo, hhi⟩
    exact huniq _ u hspec.2.1 hspec.2.2 hlo hhi

/-- Under `unitUniform`, `pickByDegree G n s` chooses vertex `u ∈ Finset.Icc 1 n` with exact
preferential-attachment probability `G.degree u / (2 * s)`. -/
lemma unitUniform_pickByDegree {G : Graph ℕ ℕ} {n s u : ℕ} (hs : 1 ≤ s)
    (hsum : ∑ v ∈ Finset.Icc 1 n, G.degree v = 2 * s) (hu : u ∈ Finset.Icc 1 n) :
    unitUniform.real {x : ℝ | pickByDegree G n s x = u} =
      (G.degree u : ℝ) / (2 * (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < 2 * (s : ℝ) := by positivity
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
  have hun : u ≤ n := (Finset.mem_Icc.mp hu).2
  have hstep : cumDeg G u = cumDeg G (u - 1) + G.degree u := by
    rw [cumDeg_def, cumDeg_def]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    simp only [Nat.succ_sub_one]
    exact Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) _
  have hle_n : cumDeg G u ≤ 2 * s := by
    rw [← hsum, cumDeg_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hun)
      fun _ _ _ ↦ Nat.zero_le _
  let a : ℝ := (cumDeg G (u - 1) : ℝ) / (2 * (s : ℝ))
  let b : ℝ := (cumDeg G u : ℝ) / (2 * (s : ℝ))
  have ha0 : 0 ≤ a := by positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    rw [div_le_div_iff_of_pos_right hs_pos]
    exact_mod_cast (by omega : cumDeg G (u - 1) ≤ cumDeg G u)
  have hb1 : b ≤ 1 := by
    dsimp [b]
    rw [div_le_one hs_pos]
    exact_mod_cast hle_n
  have hae : {x : ℝ | pickByDegree G n s x = u} =ᵐ[unitUniform] Set.Ico a b := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ ae unitUniform := by
      rw [mem_ae_iff, unitUniform_def, Measure.restrict_apply measurableSet_Ioo.compl]
      have hdiff : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = {0, 1} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioo, Set.mem_Icc,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hnot, h1, h2⟩
          by_cases hx0 : x = 0
          · exact Or.inl hx0
          · by_cases hx1 : x = 1
            · exact Or.inr hx1
            · exact absurd ⟨lt_of_le_of_ne h1 (Ne.symm hx0), lt_of_le_of_ne h2 hx1⟩ hnot
        · rintro (rfl | rfl) <;> simp
      rw [hdiff]
      exact (Set.toFinite _).measure_zero volume
    filter_upwards [hIoo] with x hx
    exact pickByDegree_eq_iff_mem_Ico hs hsum hu hx.1 hx.2
  rw [measureReal_congr hae, unitUniform_Ico ha0 hab hb1]
  dsimp [a, b]
  rw [← sub_div, hstep, Nat.cast_add, add_sub_cancel_left]

/-! ### Adaptedness and Finite-Fiber Structure of `paState` -/

/-- A random variable `X : PAOmega → α` is `FinAdapted ℱ` if it takes values in a `Finset α` and
each level set `{ω | X ω = y}` is measurable with respect to `ℱ`. -/
def FinAdapted {α : Type*} (ℱ : MeasurableSpace PAOmega) (X : PAOmega → α) : Prop :=
  ∃ S : Finset α, (∀ ω, X ω ∈ S) ∧ ∀ y, MeasurableSet[ℱ] {ω | X ω = y}

/-- Composition with any function `f : α → β` preserves `FinAdapted`. -/
lemma FinAdapted.comp {α β : Type*} {ℱ : MeasurableSpace PAOmega}
    {X : PAOmega → α} (hX : FinAdapted ℱ X) (f : α → β) :
    FinAdapted ℱ (fun ω ↦ f (X ω)) := by
  classical
  obtain ⟨S, hS, hmeas⟩ := hX
  refine ⟨S.image f, fun ω ↦ Finset.mem_image_of_mem f (hS ω), fun y ↦ ?_⟩
  have heq : {ω | f (X ω) = y} = ⋃ a ∈ S.filter (fun a ↦ f a = y), {ω | X ω = a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · intro h; exact ⟨X ω, ⟨hS ω, h⟩, rfl⟩
    · rintro ⟨a, ⟨_, rfl⟩, rfl⟩; rfl
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ hmeas a

/-- Pairing two `FinAdapted` variables preserves `FinAdapted`. -/
lemma FinAdapted.prod {α β : Type*} {ℱ : MeasurableSpace PAOmega}
    {X : PAOmega → α} {Y : PAOmega → β} (hX : FinAdapted ℱ X) (hY : FinAdapted ℱ Y) :
    FinAdapted ℱ (fun ω ↦ (X ω, Y ω)) := by
  classical
  obtain ⟨SX, hSX, hmX⟩ := hX
  obtain ⟨SY, hSY, hmY⟩ := hY
  refine ⟨SX ×ˢ SY, fun ω ↦ Finset.mem_product.mpr ⟨hSX ω, hSY ω⟩, fun ⟨a, b⟩ ↦ ?_⟩
  have heq : {ω | (X ω, Y ω) = (a, b)} = {ω | X ω = a} ∩ {ω | Y ω = b} := by
    ext ω; simp [Prod.mk.injEq]
  rw [heq]
  exact (hmX a).inter (hmY b)

/-- Monotonicity of `FinAdapted` along sub-`σ`-algebras. -/
lemma FinAdapted.mono {α : Type*} {ℱ₁ ℱ₂ : MeasurableSpace PAOmega} (hle : ℱ₁ ≤ ℱ₂)
    {X : PAOmega → α} (hX : FinAdapted ℱ₁ X) :
    FinAdapted ℱ₂ X := by
  obtain ⟨S, hS, hmeas⟩ := hX
  exact ⟨S, hS, fun y ↦ hle _ (hmeas y)⟩

/-- Any real-valued `FinAdapted` function is `StronglyMeasurable` with respect to `ℱ`. -/
lemma FinAdapted.stronglyMeasurable {ℱ : MeasurableSpace PAOmega} {X : PAOmega → ℝ}
    (hX : FinAdapted ℱ X) :
    StronglyMeasurable[ℱ] X := by
  obtain ⟨S, hS, hmeas⟩ := hX
  have heq : X = fun ω ↦ ∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ ↦ y)) ω := by
    ext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro y _ hy
      simp [Set.indicator_of_notMem, Ne.symm hy]
    · intro hnot
      exact absurd (hS ω) hnot
  rw [heq]
  have hsum_sm : StronglyMeasurable[ℱ]
      (∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ : PAOmega ↦ y))) :=
    Finset.stronglyMeasurable_sum S fun y _ ↦
      (stronglyMeasurable_const : StronglyMeasurable[ℱ] (fun _ : PAOmega ↦ y)).indicator
        (hmeas y)
  have hfn_eq : (∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ : PAOmega ↦ y))) =
      fun ω ↦ ∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ ↦ y)) ω := by
    ext ω; exact Finset.sum_apply ω S _
  rwa [← hfn_eq]

/-- Any real-valued `FinAdapted` function belongs to `MemLp · 2 paMeasure`. -/
lemma FinAdapted.memLp_two_paMeasure {ℱ : MeasurableSpace PAOmega}
    (hle : ℱ ≤ MeasurableSpace.pi)
    {X : PAOmega → ℝ} (hX : FinAdapted ℱ X) :
    MemLp X 2 paMeasure := by
  obtain ⟨S, hS, hmeas⟩ := hX
  let ω₀ : PAOmega := fun _ ↦ (0 : ℝ)
  let C : ℝ := S.sup' ⟨X ω₀, hS ω₀⟩ (fun y : ℝ ↦ |y|)
  have hsm : @AEStronglyMeasurable PAOmega ℝ _ MeasurableSpace.pi _ X paMeasure :=
    ((FinAdapted.stronglyMeasurable ⟨S, hS, hmeas⟩).mono hle).aestronglyMeasurable
  refine MemLp.of_bound hsm C (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.le_sup' (fun y : ℝ ↦ |y|) (hS ω)

/-- Any real-valued `FinAdapted` function is `Integrable` under `paMeasure`. -/
lemma FinAdapted.integrable_paMeasure {ℱ : MeasurableSpace PAOmega}
    (hle : ℱ ≤ MeasurableSpace.pi)
    {X : PAOmega → ℝ} (hX : FinAdapted ℱ X) :
    Integrable X paMeasure :=
  (FinAdapted.memLp_two_paMeasure hle hX).integrable one_le_two

/-- Coordinate evaluation `ω ↦ ω (s, j)` is `Measurable` with respect to `paFiltration t`
whenever `s < t`. -/
lemma measurable_coord_paFiltration {s t : ℕ} (hst : s < t) (j : Fin 4) :
    Measurable[paFiltration t] (fun ω : PAOmega ↦ ω (s, j)) := by
  rw [paFiltration_apply]
  exact (measurable_iff_comap_le (m₁ := ⨆ (q : ℕ × Fin 4) (_ : q.1 < t),
    MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance)).mpr
    (le_iSup₂ (f := fun (q : ℕ × Fin 4) (_ : q.1 < t) ↦
      MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance) (s, j) hst)

/-- `paState p t` is `FinAdapted (paFiltration t)` for every `t : ℕ`. -/
lemma paState_finAdapted (p : ℝ) (t : ℕ) :
    FinAdapted (paFiltration t) (paState p t) := by
  classical
  induction t with
  | zero =>
    refine ⟨{(Graph.bouquet 1 {1}, 1)}, fun ω ↦ by simp, fun y ↦ ?_⟩
    by_cases hy : y = (Graph.bouquet 1 {1}, 1)
    · subst hy
      have : {ω : PAOmega | paState p 0 ω = (Graph.bouquet 1 {1}, 1)} = Set.univ := by ext; simp
      rw [this]; exact @MeasurableSet.univ PAOmega (paFiltration 0)
    · have : {ω : PAOmega | paState p 0 ω = y} = ∅ := by
        ext ω; simp [Ne.symm hy]
      rw [this]; exact @MeasurableSet.empty PAOmega (paFiltration 0)
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨{(Graph.bouquet 1 {1}, 1)}, fun ω ↦ by simp, fun y ↦ ?_⟩
      by_cases hy : y = (Graph.bouquet 1 {1}, 1)
      · subst hy
        have : {ω : PAOmega | paState p 1 ω = (Graph.bouquet 1 {1}, 1)} = Set.univ := by ext; simp
        rw [this]; exact @MeasurableSet.univ PAOmega (paFiltration 1)
      · have : {ω : PAOmega | paState p 1 ω = y} = ∅ := by
          ext ω; simp [Ne.symm hy]
        rw [this]; exact @MeasurableSet.empty PAOmega (paFiltration 1)
    | succ s =>
      have hs1 : 1 ≤ s + 1 := by omega
      have hcoord0 : Measurable[paFiltration (s + 2)] (fun ω : PAOmega ↦ ω (s + 1, 0)) :=
        measurable_coord_paFiltration (by omega) 0
      have hc_fin : FinAdapted (paFiltration (s + 2))
          (fun ω : PAOmega ↦ decide (ω (s + 1, 0) ≤ p)) := by
        refine ⟨Finset.univ, fun _ ↦ Finset.mem_univ _, fun b ↦ ?_⟩
        cases b
        · have heq : {ω : PAOmega | decide (ω (s + 1, 0) ≤ p) = false} =
              (fun ω : PAOmega ↦ ω (s + 1, 0)) ⁻¹' Set.Ioi p := by
            ext ω; simp
          rw [heq]; exact hcoord0 measurableSet_Ioi
        · have heq : {ω : PAOmega | decide (ω (s + 1, 0) ≤ p) = true} =
              (fun ω : PAOmega ↦ ω (s + 1, 0)) ⁻¹' Set.Iic p := by
            ext ω; simp
          rw [heq]; exact hcoord0 measurableSet_Iic
      have hpick_fin : ∀ (G : Graph ℕ ℕ) (n : ℕ) (j : Fin 4),
          FinAdapted (paFiltration (s + 2))
            (fun ω : PAOmega ↦ pickByDegree G n (s + 1) (ω (s + 1, j))) := by
        intro G n j
        have hj : Measurable[paFiltration (s + 2)] (fun ω : PAOmega ↦ ω (s + 1, j)) :=
          measurable_coord_paFiltration (by omega) j
        refine ⟨Finset.Icc 1 (max 1 n), fun ω ↦ ?_, fun u ↦ ?_⟩
        · simp only [Finset.mem_Icc]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [pickByDegree_def]
          · have hm := pickByDegree_mem (G := G) hn (s + 1) (ω (s + 1, j))
            rw [Set.mem_Icc] at hm
            exact ⟨hm.1, hm.2.trans (le_max_right _ _)⟩
        · exact hj (measurableSet_pickByDegree_eq G n (s + 1) u)
      let fStep : (Graph ℕ ℕ × ℕ) × Bool × ℕ × ℕ → Graph ℕ ℕ × ℕ := fun ⟨⟨G, n⟩, b, u, w⟩ ↦
        if h : V(G) = Set.Icc 1 n ∧ E(G) = Set.Icc 1 (s + 1) ∧ 1 ≤ n ∧
            u ∈ Set.Icc 1 n ∧ w ∈ Set.Icc 1 n then
          have he : s + 1 + 1 ∉ E(G) := by rw [h.2.1]; simp
          if b then
            (addSingleEdge G (Set.Icc 1 (n + 1)) (s + 1 + 1) (n + 1) u
              (h.1 ▸ Set.Icc_subset_Icc_right (Nat.le_succ n))
              (Set.right_mem_Icc.mpr (by omega))
              (Set.Icc_subset_Icc_right (Nat.le_succ n) h.2.2.2.1) he, n + 1)
          else
            (addSingleEdge G (Set.Icc 1 n) (s + 1 + 1) u w (h.1 ▸ Subset.rfl)
              h.2.2.2.1 h.2.2.2.2 he, n)
        else (G, n)
      have ih_mono := FinAdapted.mono (paFiltration.mono (Nat.le_succ (s + 1))) ih
      have htuple : FinAdapted (paFiltration (s + 2))
          (fun ω ↦ (paState p (s + 1) ω, decide (ω (s + 1, 0) ≤ p),
            pickByDegree (paState p (s + 1) ω).1
              (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 1)),
            pickByDegree (paState p (s + 1) ω).1
              (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 2)))) := by
        obtain ⟨S0, hS0, hmS0⟩ := ih_mono
        obtain ⟨Sb, hSb, hmSb⟩ := hc_fin
        let SU := S0.biUnion fun st ↦ Finset.Icc 1 (max 1 st.2)
        refine ⟨S0 ×ˢ Sb ×ˢ SU ×ˢ SU, fun ω ↦ ?_, fun ⟨st, b, u, w⟩ ↦ ?_⟩
        · refine Finset.mem_product.mpr ⟨hS0 ω, Finset.mem_product.mpr ⟨hSb ω,
            Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
          · refine Finset.mem_biUnion.mpr ⟨paState p (s + 1) ω, hS0 ω, ?_⟩
            simp only [Finset.mem_Icc]
            rcases Nat.eq_zero_or_pos (paState p (s + 1) ω).2 with hn0 | hn
            · simp [pickByDegree_def, hn0]
            · have hm := pickByDegree_mem (G := (paState p (s + 1) ω).1) hn (s + 1) (ω (s + 1, 1))
              rw [Set.mem_Icc] at hm
              exact ⟨hm.1, hm.2.trans (le_max_right _ _)⟩
          · refine Finset.mem_biUnion.mpr ⟨paState p (s + 1) ω, hS0 ω, ?_⟩
            simp only [Finset.mem_Icc]
            rcases Nat.eq_zero_or_pos (paState p (s + 1) ω).2 with hn0 | hn
            · simp [pickByDegree_def, hn0]
            · have hm := pickByDegree_mem (G := (paState p (s + 1) ω).1) hn (s + 1) (ω (s + 1, 2))
              rw [Set.mem_Icc] at hm
              exact ⟨hm.1, hm.2.trans (le_max_right _ _)⟩
        · obtain ⟨_, _, hm1⟩ := hpick_fin st.1 st.2 1
          obtain ⟨_, _, hm2⟩ := hpick_fin st.1 st.2 2
          have heq : {ω : PAOmega | (paState p (s + 1) ω, decide (ω (s + 1, 0) ≤ p),
              pickByDegree (paState p (s + 1) ω).1
                (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 1)),
              pickByDegree (paState p (s + 1) ω).1
                (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 2))) =
              (st, b, u, w)} =
              {ω | paState p (s + 1) ω = st} ∩ {ω | decide (ω (s + 1, 0) ≤ p) = b} ∩
              {ω | pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 1)) = u} ∩
              {ω | pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 2)) = w} := by
            ext ω
            simp only [Prod.mk.injEq, Set.mem_ofPred_eq, Set.mem_inter_iff]
            constructor
            · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
            · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
              simp only [h1, h2, h3, h4, and_self]
          rw [heq]
          exact (((hmS0 st).inter (hmSb b)).inter (hm1 u)).inter (hm2 w)
      have heq_fn : paState p (s + 2) = fun ω ↦ fStep
          (paState p (s + 1) ω, decide (ω (s + 1, 0) ≤ p),
            pickByDegree (paState p (s + 1) ω).1
              (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 1)),
            pickByDegree (paState p (s + 1) ω).1
              (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 2))) := by
        funext ω
        rw [paState_succ p hs1 ω, stepGraph_def, paGraph_def, paNumVertices_def]
        dsimp only [fStep]
        have hinv := paState_invariants p (s + 1) hs1 ω
        rw [paGraph_def, paNumVertices_def] at hinv
        have hcond1 : V((paState p (s + 1) ω).1) = Set.Icc 1 (paState p (s + 1) ω).2 ∧
            E((paState p (s + 1) ω).1) = Set.Icc 1 (s + 1) ∧ 1 ≤ (paState p (s + 1) ω).2 :=
          ⟨hinv.1, hinv.2.1, hinv.2.2.1⟩
        have hcond2 : V((paState p (s + 1) ω).1) = Set.Icc 1 (paState p (s + 1) ω).2 ∧
            E((paState p (s + 1) ω).1) = Set.Icc 1 (s + 1) ∧ 1 ≤ (paState p (s + 1) ω).2 ∧
            pickByDegree (paState p (s + 1) ω).1 (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 1)) ∈
              Set.Icc 1 (paState p (s + 1) ω).2 ∧
            pickByDegree (paState p (s + 1) ω).1 (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 2)) ∈
              Set.Icc 1 (paState p (s + 1) ω).2 :=
          ⟨hinv.1, hinv.2.1, hinv.2.2.1,
            pickByDegree_mem (G := (paState p (s + 1) ω).1) hinv.2.2.1 _ _,
            pickByDegree_mem (G := (paState p (s + 1) ω).1) hinv.2.2.1 _ _⟩
        rw [dite_eq_left hcond1, dite_eq_left hcond2]
        by_cases hc : ω (s + 1, 0) ≤ p
        · simp [hc]
        · simp [hc]
      rw [heq_fn]
      exact FinAdapted.comp htuple fStep

/-! ### Independence of Step Coordinates and One-Step Conditional Expectations -/

/-- Any `A ∈ paFiltration s` is measurable with respect to the projection onto `coordSetLt s`. -/
lemma measurableSet_paFiltration_iff_comap (s : ℕ) {A : Set PAOmega} :
    MeasurableSet[paFiltration s] A ↔
      ∃ B : Set (coordSetLt s → ℝ), MeasurableSet B ∧
        (fun ω : PAOmega ↦ (fun j : coordSetLt s ↦ ω j.1)) ⁻¹' B = A := by
  rw [paFiltration_apply, ← MeasurableSpace.measurableSet_comap]
  congr! 1
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun q hq ↦ ?_
    have hmem : q ∈ coordSetLt s := by rw [coordSetLt_def]; exact hq
    have hcomp : (fun ω : PAOmega ↦ ω q) =
        (fun f : coordSetLt s → ℝ ↦ f ⟨q, hmem⟩) ∘
          (fun ω : PAOmega ↦ (fun j : coordSetLt s ↦ ω j.1)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨q, hmem⟩ : coordSetLt s)).comap_le
  · refine measurable_iff_comap_le.mp ((@measurable_pi_iff PAOmega (coordSetLt s) (fun _ ↦ ℝ)
        (⨆ (q : ℕ × Fin 4) (_ : q.1 < s),
          MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance)
        (fun _ ↦ inferInstance) _).mpr fun j ↦ ?_)
    have hq : j.1.1 < s := by
      have hm := j.2
      simp only [coordSetLt_def, Set.mem_ofPred_eq] at hm
      exact hm
    exact (measurable_iff_comap_le
      (m₁ := ⨆ (q : ℕ × Fin 4) (_ : q.1 < s),
        MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance)).mpr
      (le_iSup₂ (f := fun (q : ℕ × Fin 4) (_ : q.1 < s) ↦
        MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance) j.1 hq)

/-- Exact product-measure factorization for a `paFiltration s`-measurable event `A` intersected
with indicator events on `(s, 0)`, `(s, 1)`, `(s, 2)`. -/
lemma paMeasure_inter_step_events (s : ℕ) {A : Set PAOmega}
    (hA : MeasurableSet[paFiltration s] A)
    {E₀ E₁ E₂ : Set ℝ} (hE₀ : MeasurableSet E₀) (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    paMeasure.real (A ∩ {ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩ {ω | ω (s, 2) ∈ E₂}) =
      paMeasure.real A * unitUniform.real E₀ * unitUniform.real E₁ * unitUniform.real E₂ := by
  obtain ⟨B, hB, rfl⟩ := (measurableSet_paFiltration_iff_comap s).mp hA
  have hind_coord : iIndepFun (fun (q : ℕ × Fin 4) (ω : PAOmega) ↦ ω q) paMeasure := by
    rw [paMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (by fun_prop)
  have hST : Disjoint (coordSetLt s) ({(s, 0), (s, 1), (s, 2)} : Set (ℕ × Fin 4)) := by
    rw [Set.disjoint_left]
    intro q hqS hqT
    rw [coordSetLt_def] at hqS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqT
    rcases hqT with hqT | hqT | hqT
    · rw [hqT] at hqS; simp at hqS
    · rw [hqT] at hqS; simp at hqS
    · rw [hqT] at hqS; simp at hqS
  have hind_ST : IndepFun (fun ω (j : coordSetLt s) ↦ ω j.1)
      (fun ω (j : ({(s, 0), (s, 1), (s, 2)} : Set (ℕ × Fin 4))) ↦ ω j.1) paMeasure :=
    hind_coord.indepFun_set _ _ hST (fun q ↦ measurable_pi_apply q)
  let q0 : ({(s, 0), (s, 1), (s, 2)} : Set (ℕ × Fin 4)) := ⟨(s, 0), by simp⟩
  let q1 : ({(s, 0), (s, 1), (s, 2)} : Set (ℕ × Fin 4)) := ⟨(s, 1), by simp⟩
  let q2 : ({(s, 0), (s, 1), (s, 2)} : Set (ℕ × Fin 4)) := ⟨(s, 2), by simp⟩
  have hmul1 : paMeasure (((fun ω (j : coordSetLt s) ↦ ω j.1) ⁻¹' B) ∩
      ({ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩ {ω | ω (s, 2) ∈ E₂})) =
      paMeasure ((fun ω (j : coordSetLt s) ↦ ω j.1) ⁻¹' B) *
        paMeasure ({ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩ {ω | ω (s, 2) ∈ E₂}) := by
    have hpreC :
        (fun ω (j : ({(s, 0), (s, 1), (s, 2)} : Set (ℕ × Fin 4))) ↦ ω j.1) ⁻¹'
          ({g : ({(s, 0), (s, 1), (s, 2)} : Set (ℕ × Fin 4)) → ℝ | g q0 ∈ E₀} ∩
            {g | g q1 ∈ E₁} ∩ {g | g q2 ∈ E₂}) =
        ({ω : PAOmega | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩ {ω | ω (s, 2) ∈ E₂}) := by
      ext ω; simp [q0, q1, q2, Set.mem_inter_iff]
    rw [← hpreC]
    refine hind_ST.measure_inter_preimage_eq_mul B _ hB ?_
    exact (((measurable_pi_apply q0) hE₀).inter ((measurable_pi_apply q1) hE₁)).inter
      ((measurable_pi_apply q2) hE₂)
  let F : Finset (ℕ × Fin 4) := {(s, 0), (s, 1), (s, 2)}
  let E : (ℕ × Fin 4) → Set ℝ := fun q ↦
    if q = (s, 0) then E₀ else if q = (s, 1) then E₁ else E₂
  have hEm : ∀ q ∈ F, MeasurableSet (E q) := by
    intro q hq
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp [E, hE₀, hE₁, hE₂]
  have hmul2 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_coord) F hEm
  have hinter2 : (⋂ q ∈ F, (fun ω : PAOmega ↦ ω q) ⁻¹' E q) =
      {ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩ {ω | ω (s, 2) ∈ E₂} := by
    ext ω
    simp only [F, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [E] using h (s, 0) (Or.inl rfl)
      · simpa [E] using h (s, 1) (Or.inr (Or.inl rfl))
      · simpa [E] using h (s, 2) (Or.inr (Or.inr rfl))
    · rintro ⟨⟨h0, h1⟩, h2⟩ q hq
      rcases hq with rfl | rfl | rfl <;> simp [E, h0, h1, h2]
  rw [hinter2] at hmul2
  simp only [F, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    E, ↓reduceIte] at hmul2
  have hcoord : ∀ (j : ℕ × Fin 4) {G : Set ℝ}, MeasurableSet G →
      paMeasure ((fun ω : PAOmega ↦ ω j) ⁻¹' G) = unitUniform G := by
    intro j G hG
    rw [paMeasure_def, ← Measure.map_apply (measurable_pi_apply j) hG,
      Measure.infinitePi_map_eval]
  rw [hcoord (s, 0) hE₀, hcoord (s, 1) hE₁, hcoord (s, 2) hE₂] at hmul2
  have hall : paMeasure (((fun ω (j : coordSetLt s) ↦ ω j.1) ⁻¹' B) ∩
      {ω : PAOmega | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩ {ω | ω (s, 2) ∈ E₂}) =
      paMeasure ((fun ω (j : coordSetLt s) ↦ ω j.1) ⁻¹' B) *
        (unitUniform E₀ * (unitUniform E₁ * unitUniform E₂)) := by
    have hinter4 : ∀ (W X Y Z : Set PAOmega), W ∩ X ∩ Y ∩ Z = W ∩ (X ∩ Y ∩ Z) := by
      intro W X Y Z; ext ω; simp [and_assoc]
    rw [hinter4, hmul1, hmul2]
  have hreal := congrArg ENNReal.toReal hall
  simp only [ENNReal.toReal_mul] at hreal
  change paMeasure.real _ = paMeasure.real _ * (unitUniform.real _ *
    (unitUniform.real _ * unitUniform.real _)) at hreal
  linarith

/-- Exact one-step conditional expectation of vertex degree `d_{s+1}(v)` given `paFiltration s`
for `1 ≤ s` and `0 ≤ p ≤ 1`:
`paMeasure[fun ω ↦ (paGraph p (s + 1) ω).degree v | paFiltration s] =ᵐ[paMeasure]
  fun ω ↦ (1 + cp p / s) * (paGraph p s ω).degree v +
    if paNumVertices p s ω + 1 = v then p else 0`. -/
theorem condExp_degree_succ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {s : ℕ} (hs : 1 ≤ s) (v : ℕ) :
    paMeasure[fun ω ↦ ((paGraph p (s + 1) ω).degree v : ℝ) | paFiltration s] =ᵐ[paMeasure]
      fun ω ↦ (1 + cp p / (s : ℝ)) * ((paGraph p s ω).degree v : ℝ) +
        if paNumVertices p s ω + 1 = v then p else 0 := by
  have hle_s : paFiltration s ≤ MeasurableSpace.pi := paFiltration.le s
  have hle_succ : paFiltration (s + 1) ≤ MeasurableSpace.pi := paFiltration.le (s + 1)
  have hst_fin := paState_finAdapted p s
  have hst_succ_fin := paState_finAdapted p (s + 1)
  have hdeg_succ_fin : FinAdapted (paFiltration (s + 1))
      (fun ω ↦ ((paGraph p (s + 1) ω).degree v : ℝ)) := by
    have heq : (fun ω ↦ ((paGraph p (s + 1) ω).degree v : ℝ)) =
        fun ω ↦ ((paState p (s + 1) ω).1.degree v : ℝ) := by
      ext ω; rw [paGraph_def]
    rw [heq]
    exact FinAdapted.comp hst_succ_fin (fun st ↦ (st.1.degree v : ℝ))
  let rhs : PAOmega → ℝ := fun ω ↦ (1 + cp p / (s : ℝ)) * ((paGraph p s ω).degree v : ℝ) +
    if paNumVertices p s ω + 1 = v then p else 0
  have hrhs_fin : FinAdapted (paFiltration s) rhs := by
    have heq : rhs = fun ω ↦ (1 + cp p / (s : ℝ)) * ((paState p s ω).1.degree v : ℝ) +
        if (paState p s ω).2 + 1 = v then p else 0 := by
      ext ω; dsimp [rhs]; rw [paGraph_def, paNumVertices_def]
    rw [heq]
    exact FinAdapted.comp hst_fin (fun st ↦ (1 + cp p / (s : ℝ)) * (st.1.degree v : ℝ) +
      if st.2 + 1 = v then p else 0)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle_s
    (FinAdapted.integrable_paMeasure hle_succ hdeg_succ_fin)
    (fun A _ _ ↦ (FinAdapted.integrable_paMeasure hle_s hrhs_fin).integrableOn)
    (fun A hA _ ↦ ?_)
    (FinAdapted.stronglyMeasurable hrhs_fin).aestronglyMeasurable
  obtain ⟨S, hS, hmS⟩ := hst_fin
  have hpart : ∀ (f : PAOmega → ℝ), Integrable f paMeasure →
      ∫ ω in A, f ω ∂paMeasure =
        ∑ st ∈ S, ∫ ω in A ∩ {ω' | paState p s ω' = st}, f ω ∂paMeasure := by
    intro f hf
    have hdisj : (S : Set (Graph ℕ ℕ × ℕ)).PairwiseDisjoint
        (fun st ↦ A ∩ {ω' | paState p s ω' = st}) := by
      intro st₁ _ st₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro ω ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
    have hunion : A = ⋃ st ∈ S, A ∩ {ω' | paState p s ω' = st} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun h ↦ ⟨paState p s ω, hS ω, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
    conv_lhs => rw [hunion]
    exact integral_biUnion_finset S (fun st _ ↦ (hle_s _ hA).inter (hle_s _ (hmS st)))
      hdisj (fun st _ ↦ hf.integrableOn)
  rw [hpart _ (FinAdapted.integrable_paMeasure hle_succ hdeg_succ_fin),
    hpart rhs (FinAdapted.integrable_paMeasure hle_s hrhs_fin)]
  refine Finset.sum_congr rfl fun st hst_mem ↦ ?_
  let Ast := A ∩ {ω' | paState p s ω' = st}
  have hAst_meas : MeasurableSet[paFiltration s] Ast := hA.inter (hmS st)
  by_cases hne_Ast : Ast.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne_Ast
    simp [Ast, hne_Ast]
  obtain ⟨ω₀, hω₀⟩ := hne_Ast
  have hst_eq : paState p s ω₀ = st := hω₀.2
  have hinv := paState_invariants p s hs ω₀
  rw [paGraph_def, paNumVertices_def, hst_eq] at hinv
  obtain ⟨hV_st, hE_st, hn_st, _⟩ := hinv
  have hsum_st : ∑ u ∈ Finset.Icc 1 st.2, st.1.degree u = 2 * s := by
    have := paGraph_sum_degree p hs ω₀
    rw [paGraph_def, paNumVertices_def, hst_eq, cumDeg_def] at this
    exact this
  have hrhs_int : ∫ ω in Ast, rhs ω ∂paMeasure =
      paMeasure.real Ast * ((1 + cp p / (s : ℝ)) * (st.1.degree v : ℝ) +
        if st.2 + 1 = v then p else 0) := by
    have hcongr : Set.EqOn rhs (fun _ ↦ (1 + cp p / (s : ℝ)) * (st.1.degree v : ℝ) +
        if st.2 + 1 = v then p else 0) Ast := by
      intro ω hω
      dsimp only [rhs]
      rw [paGraph_def, paNumVertices_def, hω.2]
    rw [setIntegral_congr_fun (hle_s _ hAst_meas) hcongr, setIntegral_const, smul_eq_mul]
  let I := Finset.Icc 1 st.2
  have hlhs_decomp : ∀ ω ∈ Ast, ((paGraph p (s + 1) ω).degree v : ℝ) =
      (st.1.degree v : ℝ) +
        ({ω' | ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          (if st.2 + 1 = v then (1 : ℝ) else 0) +
        ∑ u ∈ I, ({ω' | ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          ({ω' | pickByDegree st.1 st.2 s (ω' (s, 1)) = u}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          (if u = v then (1 : ℝ) else 0) +
        ∑ u ∈ I, ∑ w ∈ I,
          ({ω' | ¬ ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          ({ω' | pickByDegree st.1 st.2 s (ω' (s, 1)) = u}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          ({ω' | pickByDegree st.1 st.2 s (ω' (s, 2)) = w}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          ((if u = v then (1 : ℝ) else 0) + (if w = v then (1 : ℝ) else 0)) := by
    intro ω hω
    have hdeg := paGraph_degree_succ p hs v ω
    rw [paGraph_def, paNumVertices_def, hω.2] at hdeg
    have hu_mem : pickByDegree st.1 st.2 s (ω (s, 1)) ∈ I :=
      Finset.mem_Icc.mpr (pickByDegree_mem (G := st.1) hn_st s _)
    have hw_mem : pickByDegree st.1 st.2 s (ω (s, 2)) ∈ I :=
      Finset.mem_Icc.mpr (pickByDegree_mem (G := st.1) hn_st s _)
    rw [Finset.sum_eq_single (pickByDegree st.1 st.2 s (ω (s, 1)))]
    · rw [Finset.sum_eq_single (pickByDegree st.1 st.2 s (ω (s, 1)))]
      · rw [Finset.sum_eq_single (pickByDegree st.1 st.2 s (ω (s, 2)))]
        · rw [hdeg]
          have hind1 : {ω' : PAOmega |
              pickByDegree st.1 st.2 s (ω' (s, 1)) = pickByDegree st.1 st.2 s (ω (s, 1))}.indicator
              (fun _ ↦ (1 : ℝ)) ω = 1 :=
            Set.indicator_of_mem (by simp) _
          have hind2 : {ω' : PAOmega |
              pickByDegree st.1 st.2 s (ω' (s, 2)) = pickByDegree st.1 st.2 s (ω (s, 2))}.indicator
              (fun _ ↦ (1 : ℝ)) ω = 1 :=
            Set.indicator_of_mem (by simp) _
          rw [hind1, hind2]
          by_cases hc : ω (s, 0) ≤ p
          · have hnotc : ω ∉ {ω' : PAOmega | ¬ ω' (s, 0) ≤ p} := by simp [hc]
            have hc_mem : ω ∈ {ω' : PAOmega | ω' (s, 0) ≤ p} := hc
            rw [Set.indicator_of_mem hc_mem, Set.indicator_of_notMem hnotc, ite_eq_left hc]
            simp only [one_mul, zero_mul, add_zero]
            by_cases h1 : v = pickByDegree st.1 st.2 s (ω (s, 1))
            · rw [ite_eq_left h1, ite_eq_left h1.symm]
              by_cases hnew : st.2 + 1 = v
              · rw [ite_eq_left hnew.symm, ite_eq_left hnew]; push_cast; ring
              · rw [ite_eq_right (Ne.symm hnew), ite_eq_right hnew]; push_cast; ring
            · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]
              by_cases hnew : st.2 + 1 = v
              · rw [ite_eq_left hnew.symm, ite_eq_left hnew]; push_cast; ring
              · rw [ite_eq_right (Ne.symm hnew), ite_eq_right hnew]; push_cast; ring
          · have hnotc : ω ∈ {ω' : PAOmega | ¬ ω' (s, 0) ≤ p} := hc
            have hc_mem : ω ∉ {ω' : PAOmega | ω' (s, 0) ≤ p} := hc
            rw [Set.indicator_of_notMem hc_mem, Set.indicator_of_mem hnotc, ite_eq_right hc]
            simp only [one_mul, zero_mul, add_zero]
            by_cases h1 : v = pickByDegree st.1 st.2 s (ω (s, 1)) <;>
              by_cases h2 : v = pickByDegree st.1 st.2 s (ω (s, 2))
            · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1.symm, ite_eq_left h2.symm]
              push_cast; ring
            · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1.symm, ite_eq_right (Ne.symm h2)]
              push_cast; ring
            · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (Ne.symm h1), ite_eq_left h2.symm]
              push_cast; ring
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (Ne.symm h1),
                ite_eq_right (Ne.symm h2)]
              push_cast; ring
        · intro w _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
        · intro hnot; exact absurd hw_mem hnot
      · intro u _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro hnot; exact absurd hu_mem hnot
    · intro u _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro hnot; exact absurd hu_mem hnot
  have hint_rect : ∀ (E₀ E₁ E₂ : Set ℝ), MeasurableSet E₀ → MeasurableSet E₁ → MeasurableSet E₂ →
      ∫ ω in Ast, ({ω' | ω' (s, 0) ∈ E₀}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | ω' (s, 1) ∈ E₁}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | ω' (s, 2) ∈ E₂}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂paMeasure =
      paMeasure.real Ast * unitUniform.real E₀ * unitUniform.real E₁ * unitUniform.real E₂ := by
    intro E₀ E₁ E₂ hE₀ hE₁ hE₂
    have hprod_ind : (fun ω : PAOmega ↦ ({ω' | ω' (s, 0) ∈ E₀}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | ω' (s, 1) ∈ E₁}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | ω' (s, 2) ∈ E₂}.indicator (fun _ ↦ (1 : ℝ)) ω)) =
        ({ω' | ω' (s, 0) ∈ E₀} ∩ {ω' | ω' (s, 1) ∈ E₁} ∩ {ω' | ω' (s, 2) ∈ E₂}).indicator
          (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h0 : ω (s, 0) ∈ E₀ <;> by_cases h1 : ω (s, 1) ∈ E₁ <;>
        by_cases h2 : ω (s, 2) ∈ E₂ <;> simp [h0, h1, h2]
    have hm_inter : MeasurableSet
        ({ω' : PAOmega | ω' (s, 0) ∈ E₀} ∩ {ω' | ω' (s, 1) ∈ E₁} ∩ {ω' | ω' (s, 2) ∈ E₂}) :=
      (((measurable_pi_apply (s, 0)) hE₀).inter ((measurable_pi_apply (s, 1)) hE₁)).inter
        ((measurable_pi_apply (s, 2)) hE₂)
    rw [hprod_ind, integral_indicator hm_inter, Measure.restrict_restrict hm_inter,
      setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm _ Ast, ← Set.inter_assoc,
      ← Set.inter_assoc]
    exact paMeasure_inter_step_events s hAst_meas hE₀ hE₁ hE₂
  have hint_finset_sum : ∀ (J : Finset ℕ) (f : ℕ → PAOmega → ℝ),
      (∀ u ∈ J, Integrable (f u) paMeasure) →
      Integrable (fun ω ↦ ∑ u ∈ J, f u ω) paMeasure := by
    intro J f hf
    induction J using Finset.induction_on with
    | empty => simp
    | @insert a J' ha ih =>
      have hfn : (fun ω ↦ ∑ u ∈ insert a J', f u ω) = fun ω ↦ f a ω + ∑ u ∈ J', f u ω := by
        ext ω; exact Finset.sum_insert ha
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a J')).add
        (ih fun u hu ↦ hf u (Finset.mem_insert_of_mem hu))
  have hsum_setInt : ∀ (J : Finset ℕ) (f : ℕ → PAOmega → ℝ),
      (∀ u ∈ J, Integrable (f u) paMeasure) →
      ∫ ω in Ast, ∑ u ∈ J, f u ω ∂paMeasure = ∑ u ∈ J, ∫ ω in Ast, f u ω ∂paMeasure := by
    intro J f hf
    induction J using Finset.induction_on with
    | empty => simp
    | @insert a J' ha ih =>
      rw [Finset.sum_insert ha]
      have hfn : (fun ω ↦ ∑ u ∈ insert a J', f u ω) = fun ω ↦ f a ω + ∑ u ∈ J', f u ω := by
        ext ω; exact Finset.sum_insert ha
      rw [hfn, integral_add (hf a (Finset.mem_insert_self a J')).integrableOn
        (hint_finset_sum J' f fun u hu ↦ hf u (Finset.mem_insert_of_mem hu)).integrableOn,
        ih (fun u hu ↦ hf u (Finset.mem_insert_of_mem hu))]
  have hint_ind_prod : ∀ (E₀ E₁ E₂ : Set ℝ),
      MeasurableSet E₀ → MeasurableSet E₁ → MeasurableSet E₂ →
      Integrable (fun ω : PAOmega ↦
        ({ω' | ω' (s, 0) ∈ E₀}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | ω' (s, 1) ∈ E₁}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | ω' (s, 2) ∈ E₂}.indicator (fun _ ↦ (1 : ℝ)) ω)) paMeasure := by
    intro E₀ E₁ E₂ hE₀ hE₁ hE₂
    have hprod_ind : (fun ω : PAOmega ↦ ({ω' | ω' (s, 0) ∈ E₀}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | ω' (s, 1) ∈ E₁}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | ω' (s, 2) ∈ E₂}.indicator (fun _ ↦ (1 : ℝ)) ω)) =
        ({ω' | ω' (s, 0) ∈ E₀} ∩ {ω' | ω' (s, 1) ∈ E₁} ∩ {ω' | ω' (s, 2) ∈ E₂}).indicator
          (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h0 : ω (s, 0) ∈ E₀ <;> by_cases h1 : ω (s, 1) ∈ E₁ <;>
        by_cases h2 : ω (s, 2) ∈ E₂ <;> simp [h0, h1, h2]
    have hm_inter : MeasurableSet
        ({ω' : PAOmega | ω' (s, 0) ∈ E₀} ∩ {ω' | ω' (s, 1) ∈ E₁} ∩ {ω' | ω' (s, 2) ∈ E₂}) :=
      (((measurable_pi_apply (s, 0)) hE₀).inter ((measurable_pi_apply (s, 1)) hE₁)).inter
        ((measurable_pi_apply (s, 2)) hE₂)
    rw [hprod_ind]
    exact (integrable_const (1 : ℝ)).indicator hm_inter
  rw [setIntegral_congr_fun (hle_s _ hAst_meas) hlhs_decomp]
  have h_int_const : ∫ _ in Ast, (st.1.degree v : ℝ) ∂paMeasure =
      paMeasure.real Ast * (st.1.degree v : ℝ) := by
    rw [setIntegral_const, smul_eq_mul]
  have h_int_new : ∫ ω in Ast, ({ω' | ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      (if st.2 + 1 = v then (1 : ℝ) else 0) ∂paMeasure =
      paMeasure.real Ast * (if st.2 + 1 = v then p else 0) := by
    have h1 := hint_rect {x | x ≤ p} Set.univ Set.univ measurableSet_Iic
      MeasurableSet.univ MeasurableSet.univ
    simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ, mul_one,
      probReal_univ] at h1
    rw [integral_mul_const, show {ω' : PAOmega | ω' (s, 0) ≤ p} =
      {ω' : PAOmega | ω' (s, 0) ∈ {x | x ≤ p}} from rfl, h1, unitUniform_le_p hp0 hp1]
    split_ifs <;> ring
  have h_int_vert : ∫ ω in Ast, ∑ u ∈ I,
      ({ω' | ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | pickByDegree st.1 st.2 s (ω' (s, 1)) = u}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      (if u = v then (1 : ℝ) else 0) ∂paMeasure =
      paMeasure.real Ast * (p * (st.1.degree v : ℝ) / (2 * (s : ℝ))) := by
    rw [hsum_setInt]
    · have hsum_eval : ∑ u ∈ I, ∫ ω in Ast,
          ({ω' | ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          ({ω' | pickByDegree st.1 st.2 s (ω' (s, 1)) = u}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          (if u = v then (1 : ℝ) else 0) ∂paMeasure =
          ∑ u ∈ I, paMeasure.real Ast * p *
            ((st.1.degree u : ℝ) / (2 * (s : ℝ))) * (if u = v then 1 else 0) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [integral_mul_const]
        have h1 := hint_rect {x | x ≤ p} {x | pickByDegree st.1 st.2 s x = u} Set.univ
          measurableSet_Iic (measurableSet_pickByDegree_eq st.1 st.2 s u) MeasurableSet.univ
        simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ, mul_one,
          probReal_univ] at h1
        rw [show {ω' : PAOmega | ω' (s, 0) ≤ p} = {ω' : PAOmega | ω' (s, 0) ∈ {x | x ≤ p}} from rfl,
          show {ω' : PAOmega | pickByDegree st.1 st.2 s (ω' (s, 1)) = u} =
            {ω' : PAOmega | ω' (s, 1) ∈ {x | pickByDegree st.1 st.2 s x = u}} from rfl,
          h1, unitUniform_le_p hp0 hp1, unitUniform_pickByDegree hs hsum_st hu]
      rw [hsum_eval]
      by_cases hvI : v ∈ I
      · rw [Finset.sum_eq_single v]
        · simp only [↓reduceIte]; ring
        · intro u _ hne; simp [hne]
        · intro hnot; exact absurd hvI hnot
      · have hv_deg0 : st.1.degree v = 0 := by
          apply st.1.degree_eq_zero_of_notMem
          rw [hV_st]
          simpa [I] using hvI
        have hsum0 : ∑ u ∈ I, paMeasure.real Ast * p *
            ((st.1.degree u : ℝ) / (2 * (s : ℝ))) * (if u = v then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have hne : u ≠ v := fun h ↦ hvI (h ▸ hu)
          simp [hne]
        rw [hsum0, hv_deg0]; ring
    · intro u _
      have h1 := hint_ind_prod {x | x ≤ p} {x | pickByDegree st.1 st.2 s x = u} Set.univ
        measurableSet_Iic (measurableSet_pickByDegree_eq st.1 st.2 s u) MeasurableSet.univ
      simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ, mul_one] at h1
      exact h1.mul_const _
  have h_int_edge : ∫ ω in Ast, ∑ u ∈ I, ∑ w ∈ I,
      ({ω' | ¬ ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | pickByDegree st.1 st.2 s (ω' (s, 1)) = u}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | pickByDegree st.1 st.2 s (ω' (s, 2)) = w}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ((if u = v then (1 : ℝ) else 0) + (if w = v then (1 : ℝ) else 0)) ∂paMeasure =
      paMeasure.real Ast * ((1 - p) * (st.1.degree v : ℝ) / (s : ℝ)) := by
    have hterm_int : ∀ u ∈ I, ∀ w ∈ I, Integrable (fun ω : PAOmega ↦
        ({ω' | ¬ ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | pickByDegree st.1 st.2 s (ω' (s, 1)) = u}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | pickByDegree st.1 st.2 s (ω' (s, 2)) = w}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ((if u = v then (1 : ℝ) else 0) + (if w = v then (1 : ℝ) else 0))) paMeasure := by
      intro u _ w _
      exact (hint_ind_prod {x | ¬ x ≤ p} {x | pickByDegree st.1 st.2 s x = u}
        {x | pickByDegree st.1 st.2 s x = w}
        measurableSet_Iic.compl (measurableSet_pickByDegree_eq st.1 st.2 s u)
        (measurableSet_pickByDegree_eq st.1 st.2 s w)).mul_const _
    rw [hsum_setInt _ _ (fun u hu ↦ hint_finset_sum I _ fun w hw ↦ hterm_int u hu w hw)]
    have hsum_eval : ∑ u ∈ I, ∫ ω in Ast, ∑ w ∈ I,
        ({ω' | ¬ ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | pickByDegree st.1 st.2 s (ω' (s, 1)) = u}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ({ω' | pickByDegree st.1 st.2 s (ω' (s, 2)) = w}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ((if u = v then (1 : ℝ) else 0) + (if w = v then (1 : ℝ) else 0)) ∂paMeasure =
        ∑ u ∈ I, ∑ w ∈ I, paMeasure.real Ast * (1 - p) *
          ((st.1.degree u : ℝ) / (2 * (s : ℝ))) * ((st.1.degree w : ℝ) / (2 * (s : ℝ))) *
          ((if u = v then (1 : ℝ) else 0) + (if w = v then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hsum_setInt _ _ (fun w hw ↦ hterm_int u hu w hw)]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [integral_mul_const,
        show {ω' : PAOmega | ¬ ω' (s, 0) ≤ p} = {ω' : PAOmega | ω' (s, 0) ∈ {x | ¬ x ≤ p}} from rfl,
        show {ω' : PAOmega | pickByDegree st.1 st.2 s (ω' (s, 1)) = u} =
          {ω' : PAOmega | ω' (s, 1) ∈ {x | pickByDegree st.1 st.2 s x = u}} from rfl,
        show {ω' : PAOmega | pickByDegree st.1 st.2 s (ω' (s, 2)) = w} =
          {ω' : PAOmega | ω' (s, 2) ∈ {x | pickByDegree st.1 st.2 s x = w}} from rfl,
        hint_rect {x | ¬ x ≤ p} {x | pickByDegree st.1 st.2 s x = u}
          {x | pickByDegree st.1 st.2 s x = w}
          measurableSet_Iic.compl (measurableSet_pickByDegree_eq st.1 st.2 s u)
          (measurableSet_pickByDegree_eq st.1 st.2 s w),
        unitUniform_gt_p hp0 hp1, unitUniform_pickByDegree hs hsum_st hu,
        unitUniform_pickByDegree hs hsum_st hw]
    rw [hsum_eval]
    have hsum_deg_real : ∑ u ∈ I, (st.1.degree u : ℝ) / (2 * (s : ℝ)) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hsum_st, Nat.cast_mul, Nat.cast_ofNat,
        div_self (by positivity)]
    have hsplit : ∑ u ∈ I, ∑ w ∈ I, paMeasure.real Ast * (1 - p) *
        ((st.1.degree u : ℝ) / (2 * (s : ℝ))) * ((st.1.degree w : ℝ) / (2 * (s : ℝ))) *
        ((if u = v then (1 : ℝ) else 0) + (if w = v then (1 : ℝ) else 0)) =
        paMeasure.real Ast * (1 - p) *
          ((∑ u ∈ I, ((st.1.degree u : ℝ) / (2 * (s : ℝ))) * (if u = v then 1 else 0)) *
            (∑ w ∈ I, (st.1.degree w : ℝ) / (2 * (s : ℝ))) +
           (∑ u ∈ I, (st.1.degree u : ℝ) / (2 * (s : ℝ))) *
            (∑ w ∈ I, ((st.1.degree w : ℝ) / (2 * (s : ℝ))) * (if w = v then 1 else 0))) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul_sum, Finset.mul_sum]
      congr 1 <;>
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        refine Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hsplit, hsum_deg_real, mul_one, one_mul]
    by_cases hvI : v ∈ I
    · rw [Finset.sum_eq_single v]
      · simp only [↓reduceIte, mul_one]
        have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hs0]; ring
      · intro u _ hne; simp [hne]
      · intro hnot; exact absurd hvI hnot
    · have hv_deg0 : st.1.degree v = 0 := by
        apply st.1.degree_eq_zero_of_notMem
        rw [hV_st]
        simpa [I] using hvI
      have hsum0 :
          ∑ u ∈ I, ((st.1.degree u : ℝ) / (2 * (s : ℝ))) * (if u = v then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hne : u ≠ v := fun h ↦ hvI (h ▸ hu)
        simp [hne]
      rw [hsum0, hv_deg0]; ring
  have hint_const : Integrable (fun _ : PAOmega ↦ (st.1.degree v : ℝ)) paMeasure :=
    integrable_const _
  have hint_new : Integrable (fun ω : PAOmega ↦
      ({ω' | ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      (if st.2 + 1 = v then (1 : ℝ) else 0)) paMeasure :=
    ((integrable_const (1 : ℝ)).indicator
      ((measurable_pi_apply (s, 0)) measurableSet_Iic)).mul_const _
  have hint_vert : Integrable (fun ω : PAOmega ↦ ∑ u ∈ I,
      ({ω' | ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | pickByDegree st.1 st.2 s (ω' (s, 1)) = u}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      (if u = v then (1 : ℝ) else 0)) paMeasure := by
    refine hint_finset_sum I _ fun u _ ↦ ?_
    have h1 := hint_ind_prod {x | x ≤ p} {x | pickByDegree st.1 st.2 s x = u} Set.univ
      measurableSet_Iic (measurableSet_pickByDegree_eq st.1 st.2 s u) MeasurableSet.univ
    simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ, mul_one] at h1
    exact h1.mul_const _
  have hint_edge : Integrable (fun ω : PAOmega ↦ ∑ u ∈ I, ∑ w ∈ I,
      ({ω' | ¬ ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | pickByDegree st.1 st.2 s (ω' (s, 1)) = u}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | pickByDegree st.1 st.2 s (ω' (s, 2)) = w}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ((if u = v then (1 : ℝ) else 0) + (if w = v then (1 : ℝ) else 0))) paMeasure := by
    refine hint_finset_sum I _ fun u _ ↦ hint_finset_sum I _ fun w _ ↦ ?_
    exact (hint_ind_prod {x | ¬ x ≤ p} {x | pickByDegree st.1 st.2 s x = u}
      {x | pickByDegree st.1 st.2 s x = w}
      measurableSet_Iic.compl (measurableSet_pickByDegree_eq st.1 st.2 s u)
      (measurableSet_pickByDegree_eq st.1 st.2 s w)).mul_const _
  have hint_12 : Integrable (fun ω : PAOmega ↦ (st.1.degree v : ℝ) +
      ({ω' | ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      (if st.2 + 1 = v then (1 : ℝ) else 0)) paMeasure := hint_const.add hint_new
  have hint_123 : Integrable (fun ω : PAOmega ↦ ((st.1.degree v : ℝ) +
      ({ω' | ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      (if st.2 + 1 = v then (1 : ℝ) else 0)) + ∑ u ∈ I,
      ({ω' | ω' (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | pickByDegree st.1 st.2 s (ω' (s, 1)) = u}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      (if u = v then (1 : ℝ) else 0)) paMeasure := hint_12.add hint_vert
  rw [hrhs_int, integral_add hint_123.integrableOn hint_edge.integrableOn,
    integral_add hint_12.integrableOn hint_vert.integrableOn,
    integral_add hint_const.integrableOn hint_new.integrableOn,
    h_int_const, h_int_new, h_int_vert, h_int_edge, cp_def]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hs0]; ring

/-- Under `paMeasure`, if `unitUniform.real B = 1` for a measurable set `B : Set ℝ`, then
`ω (s, 0) ∈ B` holds for all `s ∈ Finset.Ico 1 t` with `paMeasure.real`-probability `1`. -/
lemma paMeasure_real_forall_coord_zero {B : Set ℝ} (hB_meas : MeasurableSet B)
    (hB_one : unitUniform.real B = 1) (t : ℕ) :
    paMeasure.real {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ B} = 1 := by
  let A : ℕ → Set PAOmega := fun s ↦ (fun ω : PAOmega ↦ ω (s, 0)) ⁻¹' B
  have hA_meas : ∀ s, MeasurableSet (A s) := fun s ↦ (measurable_pi_apply (s, 0)) hB_meas
  have hA_one : ∀ s, paMeasure.real (A s) = 1 := by
    intro s
    have hmap : paMeasure (A s) = unitUniform B := by
      rw [paMeasure_def, ← Measure.map_apply (measurable_pi_apply (s, 0)) hB_meas,
        Measure.infinitePi_map_eval]
    rw [measureReal_def, hmap]
    exact hB_one
  have hA_compl : ∀ s, paMeasure.real (A s)ᶜ = 0 := by
    intro s
    have hsum := (measureReal_add_measureReal_compl (μ := paMeasure) (hA_meas s)).trans
      probReal_univ
    linarith [hA_one s]
  let E : Set PAOmega := ⋂ s ∈ Finset.Ico 1 t, A s
  have hE_eq : {ω : PAOmega | ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ∈ B} = E := by
    ext ω; simp [E, A]
  have hE_meas : MeasurableSet E := Finset.measurableSet_biInter _ fun s _ ↦ hA_meas s
  have hcompl_le : paMeasure.real Eᶜ ≤ 0 := by
    have hcompl_eq : Eᶜ = ⋃ s ∈ Finset.Ico 1 t, (A s)ᶜ := by
      ext ω; simp [E]
    rw [hcompl_eq]
    have hsum_le : paMeasure.real (⋃ s ∈ Finset.Ico 1 t, (A s)ᶜ) ≤
        ∑ s ∈ Finset.Ico 1 t, paMeasure.real (A s)ᶜ :=
      measureReal_biUnion_finset_le (Finset.Ico 1 t) (fun s ↦ (A s)ᶜ)
    simp only [hA_compl, Finset.sum_const_zero] at hsum_le
    exact hsum_le
  have hsum := (measureReal_add_measureReal_compl (μ := paMeasure) hE_meas).trans probReal_univ
  have hnonneg : 0 ≤ paMeasure.real Eᶜ := measureReal_nonneg
  rw [hE_eq]
  linarith

end Papers.arxiv_1901_02486
