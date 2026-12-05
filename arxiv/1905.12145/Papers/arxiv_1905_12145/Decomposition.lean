module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Stefanie Jegelka, "Optimal
   approximation for unconstrained non-submodular minimization", arXiv:1905.12145 (v4),
   https://arxiv.org/abs/1905.12145. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_12145.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Weakly DR-Modular Decomposition and Parametric Example

This module formalizes Section 3 (`algorithm.tex:1-48`) and Appendix B (`appendix.tex:28-61`) of
El Halabi and Jegelka (`arXiv:1905.12145v4`): the general set-function decomposition into the
difference of a non-decreasing `α`-weakly DR-submodular function and a non-decreasing
`(α, β)`-weakly DR-modular function (Proposition 1), together with the quadratic-cardinality
`(1, β)`-weakly DR-modular strictly submodular construction (Proposition 2).

## Main declarations

* `canonQuadraticMod`: the `(1, β)`-weakly DR-modular strictly submodular cardinality function
  `G'(S) = (1/2) a |S|^2 + (1 - (1/2) a) |S|` with `a = (β - 1) / (d - 1)` (Proposition 2).
* `canonQuadraticMod_properties`: monotonicity, `(1, β)`-weak DR-modularity, submodularity, and
  strict submodularity violation `ε_{G'} = -a > 0` (when `2 ≤ Fintype.card V` and `0 < β < 1`,
  ensuring the denominator `d - 1` is nonzero).
* `prop_decomposition_alpha_gen`: every set function `H : Finset V → ℝ` decomposes as
  `H = F - G` with `F` non-decreasing `α`-weakly DR-submodular and `G` non-decreasing
  `(α, β)`-weakly DR-modular (preserving `F ∅ = H ∅` and `G ∅ = 0`) for any `α, β ∈ (0, 1]`
  with `α * β < 1` (Proposition 1).

## Source correspondence

* `algorithm.tex:11-28`, `appendix.tex:30-42` (Proposition 1): `prop_decomposition_alpha_gen`,
  `not_exists_strict_wdr_submodular_one_one`.
* `algorithm.tex:35-38`, `appendix.tex:44-61` (Proposition 2): `canonQuadraticMod`,
  `canonQuadraticMod_properties`, `canonQuadraticMod_isLeast_gap`.
-/

public section

namespace Papers.arxiv_1905_12145

section QuadraticModExample

/-- Parametric cardinality function `G'(S) = (1/2) a |S|^2 + (1 - (1/2) a) |S|` with
`a = (β - 1) / (Fintype.card V - 1)`. -/
@[expose] noncomputable def canonQuadraticMod (V : Type*) [Fintype V] (β : ℝ)
    (S : Finset V) : ℝ :=
  let a : ℝ := (β - 1) / ((Fintype.card V : ℝ) - 1)
  (1 / 2 : ℝ) * a * (S.card : ℝ) ^ 2 + (1 - (1 / 2 : ℝ) * a) * (S.card : ℝ)

variable {V : Type*} [Fintype V]

theorem canonQuadraticMod_def (β : ℝ) (S : Finset V) :
    canonQuadraticMod V β S =
      (1 / 2 : ℝ) * ((β - 1) / ((Fintype.card V : ℝ) - 1)) * (S.card : ℝ) ^ 2 +
        (1 - (1 / 2 : ℝ) * ((β - 1) / ((Fintype.card V : ℝ) - 1))) * (S.card : ℝ) :=
  rfl

@[simp]
theorem canonQuadraticMod_empty (β : ℝ) : canonQuadraticMod V β ∅ = 0 := by
  simp [canonQuadraticMod_def]

@[simp]
theorem marginalReturn_canonQuadraticMod_of_notMem [DecidableEq V] (β : ℝ) {i : V} {S : Finset V}
    (hi : i ∉ S) :
    marginalReturn (canonQuadraticMod V β) i S =
      1 + ((β - 1) / ((Fintype.card V : ℝ) - 1)) * (S.card : ℝ) := by
  rw [marginalReturn_def, canonQuadraticMod_def, canonQuadraticMod_def,
    Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
  ring

/-- For `2 ≤ d` and `β ∈ (0, 1)`, `canonQuadraticMod V β` is normalized, strictly monotone
(non-decreasing), `(1, β)`-weakly DR-modular, submodular, and strictly submodular with
gap `-a = (1 - β) / (d - 1) > 0`. -/
theorem canonQuadraticMod_properties [DecidableEq V] (hd : 2 ≤ Fintype.card V) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    let a : ℝ := (β - 1) / ((Fintype.card V : ℝ) - 1)
    canonQuadraticMod V β ∅ = 0 ∧
      Monotone (canonQuadraticMod V β) ∧
      IsWeaklyDRModular (canonQuadraticMod V β) 1 β ∧
      TauCeti.IsSubmodular (canonQuadraticMod V β) ∧
      0 < -a ∧
      ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊂ B → i ∉ B →
        -a ≤ marginalReturn (canonQuadraticMod V β) i A -
          marginalReturn (canonQuadraticMod V β) i B := by
  have hd1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hd
    linarith
  set a : ℝ := (β - 1) / ((Fintype.card V : ℝ) - 1)
  have ha_neg : a < 0 := div_neg_of_neg_of_pos (by linarith) hd1
  have ha_mul : a * ((Fintype.card V : ℝ) - 1) = β - 1 := div_mul_cancel₀ _ hd1.ne'
  have hmarg_bounds : ∀ {i : V} {S : Finset V}, i ∉ S →
      β ≤ marginalReturn (canonQuadraticMod V β) i S ∧
        marginalReturn (canonQuadraticMod V β) i S ≤ 1 := by
    intro i S hi
    rw [marginalReturn_canonQuadraticMod_of_notMem β hi]
    have hS_le : (S.card : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have hcard : S.card + 1 ≤ Fintype.card V := by
        rw [← Finset.card_insert_of_notMem hi]
        exact Finset.card_le_univ _
      have : (S.card : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
      linarith
    have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hlow : a * ((Fintype.card V : ℝ) - 1) ≤ a * (S.card : ℝ) :=
      mul_le_mul_of_nonpos_left hS_le ha_neg.le
    have hhi : a * (S.card : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_neg.le hS_nn
    refine ⟨?_, ?_⟩ <;> linarith
  have hmono : Monotone (canonQuadraticMod V β) :=
    monotone_iff_marginalReturn_nonneg.mpr fun S i hi ↦ hβ0.le.trans (hmarg_bounds hi).1
  have hsubmod_wdr : IsWeaklyDRSubmodular (canonQuadraticMod V β) 1 := by
    refine isWeaklyDRSubmodular_iff.mpr ⟨one_pos, fun A B i hAB hiB ↦ ?_⟩
    have hiA : i ∉ A := fun h ↦ hiB (hAB h)
    rw [one_mul, marginalReturn_canonQuadraticMod_of_notMem β hiA,
      marginalReturn_canonQuadraticMod_of_notMem β hiB]
    have hcard : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hAB
    nlinarith
  have hsupmod_wdr : IsWeaklyDRSupermodular (canonQuadraticMod V β) β := by
    refine isWeaklyDRSupermodular_iff.mpr ⟨hβ0, fun A B i hAB hiB ↦ ?_⟩
    have hiA : i ∉ A := fun h ↦ hiB (hAB h)
    calc β * marginalReturn (canonQuadraticMod V β) i A
      _ ≤ β * 1 := mul_le_mul_of_nonneg_left (hmarg_bounds hiA).2 hβ0.le
      _ = β := mul_one β
      _ ≤ marginalReturn (canonQuadraticMod V β) i B := (hmarg_bounds hiB).1
  have hsubmod : TauCeti.IsSubmodular (canonQuadraticMod V β) :=
    isWeaklyDRSubmodular_one_iff_isSubmodular.mp hsubmod_wdr
  refine ⟨canonQuadraticMod_empty β, hmono,
    isWeaklyDRModular_iff.mpr ⟨hsubmod_wdr, hsupmod_wdr⟩, hsubmod, by linarith,
    fun A B i hAB hiB ↦ ?_⟩
  have hiA : i ∉ A := fun h ↦ hiB (hAB.subset h)
  rw [marginalReturn_canonQuadraticMod_of_notMem β hiA,
    marginalReturn_canonQuadraticMod_of_notMem β hiB]
  have hlt : A.card + 1 ≤ B.card := Finset.card_lt_card hAB
  have hlt' : (A.card : ℝ) + 1 ≤ (B.card : ℝ) := by exact_mod_cast hlt
  nlinarith

/-- The minimum gap `min_{i, A ⊂ B ⊆ V \ {i}} (G'(i | A) - G'(i | B))` equals `-a`. -/
theorem canonQuadraticMod_isLeast_gap [DecidableEq V] (hd : 2 ≤ Fintype.card V) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    let a : ℝ := (β - 1) / ((Fintype.card V : ℝ) - 1)
    IsLeast
      {r : ℝ | ∃ (A B : Finset V) (i : V), A ⊂ B ∧ i ∉ B ∧
        marginalReturn (canonQuadraticMod V β) i A -
          marginalReturn (canonQuadraticMod V β) i B = r}
      (-a) := by
  have hprops := canonQuadraticMod_properties (V := V) hd hβ0 hβ1
  have ⟨i, j, hij⟩ : ∃ i j : V, i ≠ j := by
    have : 1 < Fintype.card V := by omega
    exact Fintype.one_lt_card_iff.mp this
  refine ⟨⟨∅, {j}, i, Finset.empty_ssubset.mpr ⟨j, Finset.mem_singleton_self j⟩,
    Finset.notMem_singleton.mpr hij, ?_⟩, fun r ⟨A, B, k, hAB, hkB, hr⟩ ↦ ?_⟩
  · rw [marginalReturn_canonQuadraticMod_of_notMem β (Finset.notMem_empty i),
      marginalReturn_canonQuadraticMod_of_notMem β (Finset.notMem_singleton.mpr hij),
      Finset.card_empty, Finset.card_singleton]
    ring
  · subst hr
    exact hprops.2.2.2.2.2 hAB hkB

end QuadraticModExample

section GeneralDecomposition

variable {V : Type*} [Finite V] [DecidableEq V]

private lemma exists_decomposition_base {H G' : Finset V → ℝ} {α β εG' : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hG'0 : G' ∅ = 0) (hG'mono : Monotone G') (hG'mod : IsWeaklyDRModular G' α β)
    (hε_pos : 0 < εG')
    (hε_gap : ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊂ B → i ∉ B →
      εG' ≤ marginalReturn G' i A - α * marginalReturn G' i B) :
    ∃ F G : Finset V → ℝ,
      F ∅ = H ∅ ∧ G ∅ = 0 ∧
      Monotone F ∧ IsWeaklyDRSubmodular F α ∧
      Monotone G ∧ IsWeaklyDRModular G α β ∧
      ∀ S : Finset V, H S = F S - G S := by
  let _ := Fintype.ofFinite V
  let gapSet : Finset (Finset V × Finset V × V) :=
    Finset.univ.filter fun p ↦ p.1 ⊂ p.2.1 ∧ p.2.2 ∉ p.2.1
  let M : ℝ := ∑ p ∈ gapSet, max 0 (α * marginalReturn H p.2.2 p.2.1 -
    marginalReturn H p.2.2 p.1)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hM_bound : ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊂ B → i ∉ B →
      α * marginalReturn H i B - marginalReturn H i A ≤ M := fun A B i hAB hiB ↦ by
    have hmem : (A, B, i) ∈ gapSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB, hiB⟩
    exact (le_max_right 0 _).trans
      (Finset.single_le_sum
        (f := fun p : Finset V × Finset V × V ↦
          max 0 (α * marginalReturn H p.2.2 p.2.1 - marginalReturn H p.2.2 p.1))
        (fun _ _ ↦ le_max_left _ _) hmem)
  let c : ℝ := M / εG'
  have hc_nn : 0 ≤ c := div_nonneg hM_nn hε_pos.le
  let F' : Finset V → ℝ := fun S ↦ H S + c * G' S
  have hF'_gap : ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊂ B → i ∉ B →
      α * marginalReturn F' i B ≤ marginalReturn F' i A := fun A B i hAB hiB ↦ by
    have hH := hM_bound hAB hiB
    have hG' := hε_gap hAB hiB
    have hcε : c * εG' = M := div_mul_cancel₀ M hε_pos.ne'
    have hcG' : M ≤ c * marginalReturn G' i A - α * (c * marginalReturn G' i B) := by
      calc M = c * εG' := hcε.symm
        _ ≤ c * (marginalReturn G' i A - α * marginalReturn G' i B) :=
          mul_le_mul_of_nonneg_left hG' hc_nn
        _ = c * marginalReturn G' i A - α * (c * marginalReturn G' i B) := by ring
    have h1 : marginalReturn (fun S ↦ c * G' S) i A = c * marginalReturn G' i A := by
      simp only [marginalReturn_def]; ring
    have h2 : marginalReturn (fun S ↦ c * G' S) i B = c * marginalReturn G' i B := by
      simp only [marginalReturn_def]; ring
    simp only [F', marginalReturn_add, h1, h2]
    linarith
  let w : V → ℝ := fun i ↦ if marginalReturn F' i (Finset.univ.erase i) < 0 then
    -marginalReturn F' i (Finset.univ.erase i) else 0
  have hw_nn : ∀ i : V, 0 ≤ w i := fun i ↦ by
    dsimp only [w]
    split_ifs with h
    · linarith
    · exact le_rfl
  let F : Finset V → ℝ := fun S ↦ F' S + ∑ j ∈ S, w j
  let G : Finset V → ℝ := fun S ↦ c * G' S + ∑ j ∈ S, w j
  have hF0 : F ∅ = H ∅ := by simp [F, F', hG'0]
  have hG0 : G ∅ = 0 := by simp [G, hG'0]
  have hF_marg_nn : ∀ (S : Finset V) (i : V), i ∉ S → 0 ≤ marginalReturn F i S := by
    intro S i hiS
    rw [show marginalReturn F i S = marginalReturn F' i S + w i from by
      simp only [F, marginalReturn_add, marginalReturn_finsetSum_of_notMem w hiS]]
    have hS_sub : S ⊆ Finset.univ.erase i := Finset.subset_erase.mpr ⟨Finset.subset_univ S, hiS⟩
    by_cases hneg : marginalReturn F' i (Finset.univ.erase i) < 0
    · simp only [w, hneg, ↓reduceIte]
      rcases eq_or_ssubset_of_subset hS_sub with rfl | hssub
      · linarith
      · have hgap := hF'_gap hssub (Finset.notMem_erase i Finset.univ)
        nlinarith
    · simp only [w, hneg, ↓reduceIte, add_zero]
      push Not at hneg
      rcases eq_or_ssubset_of_subset hS_sub with rfl | hssub
      · exact hneg
      · have hgap := hF'_gap hssub (Finset.notMem_erase i Finset.univ)
        nlinarith
  have hFmono : Monotone F := monotone_iff_marginalReturn_nonneg.mpr hF_marg_nn
  have hFsub : IsWeaklyDRSubmodular F α := by
    refine isWeaklyDRSubmodular_iff.mpr ⟨hα0, fun A B i hAB hiB ↦ ?_⟩
    have hiA : i ∉ A := fun h ↦ hiB (hAB h)
    rcases eq_or_ssubset_of_subset hAB with rfl | hssub
    · exact mul_le_of_le_one_left (hF_marg_nn A i hiB) hα1
    · rw [show marginalReturn F i A = marginalReturn F' i A + w i from by
        simp only [F, marginalReturn_add, marginalReturn_finsetSum_of_notMem w hiA]]
      rw [show marginalReturn F i B = marginalReturn F' i B + w i from by
        simp only [F, marginalReturn_add, marginalReturn_finsetSum_of_notMem w hiB]]
      have hgap := hF'_gap hssub hiB
      have hwi := hw_nn i
      nlinarith
  have hGmono : Monotone G := by
    intro A B hAB
    exact add_le_add (mul_le_mul_of_nonneg_left (hG'mono hAB) hc_nn)
      (Finset.sum_le_sum_of_subset_of_nonneg hAB fun j _ _ ↦ hw_nn j)
  have hGmod : IsWeaklyDRModular G α β := by
    rcases eq_or_lt_of_le hc_nn with hc0 | hcpos
    · have hGeq : G = fun S ↦ ∑ j ∈ S, w j := by
        ext S; simp [G, ← hc0]
      rw [hGeq]
      have h11 := isWeaklyDRModular_finsetSum w
      have hmono_w : Monotone (fun S : Finset V ↦ ∑ j ∈ S, w j) :=
        fun _ _ hAB ↦ Finset.sum_le_sum_of_subset_of_nonneg hAB fun j _ _ ↦ hw_nn j
      exact isWeaklyDRModular_iff.mpr
        ⟨h11.submodular.mono_param_of_monotone hmono_w hα0 hα1,
         h11.supermodular.mono_param_of_monotone hmono_w hβ0 hβ1⟩
    · have hcG' : IsWeaklyDRModular (fun S ↦ c * G' S) α β := hG'mod.smul_pos hcpos
      exact isWeaklyDRModular_iff.mpr
        ⟨hcG'.submodular.add_finsetSum w hw_nn hα1,
         hcG'.supermodular.add_finsetSum w hw_nn hβ1⟩
  refine ⟨F, G, hF0, hG0, hFmono, hFsub, hGmono, hGmod, fun S ↦ ?_⟩
  simp only [F, G, F']
  ring

omit [Finite V] in
/-- No `(1, 1)`-weakly DR-modular function can be strictly `1`-weakly DR-submodular
(`algorithm.tex:19`), since `G'(i | B) ≥ G'(i | A)` contradicts `G'(i | A) - G'(i | B) > 0`. -/
theorem not_exists_strict_wdr_submodular_one_one {G' : Finset V → ℝ}
    (hG' : IsWeaklyDRModular G' 1 1) :
    ¬ ∃ (A B : Finset V) (i : V), A ⊂ B ∧ i ∉ B ∧
      0 < marginalReturn G' i A - 1 * marginalReturn G' i B := by
  rintro ⟨A, B, i, hAB, hiB, hlt⟩
  have hsup := hG'.supermodular.apply hAB.subset hiB
  linarith

/-- **General decomposition theorem**: given any set
function `H : Finset V → ℝ` and `α, β ∈ (0, 1]` with `α * β < 1`, there exist non-decreasing
functions `F, G : Finset V → ℝ` with `F ∅ = H ∅`, `G ∅ = 0`, `F` `α`-weakly DR-submodular,
`G` `(α, β)`-weakly DR-modular, and `H S = F S - G S` for all `S`. (In particular, when `H ∅ = 0`,
both `F` and `G` are normalized.) -/
theorem prop_decomposition_alpha_gen (H : Finset V → ℝ) {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hαβ : α * β < 1) :
    ∃ F G : Finset V → ℝ,
      F ∅ = H ∅ ∧ G ∅ = 0 ∧
      Monotone F ∧ IsWeaklyDRSubmodular F α ∧
      Monotone G ∧ IsWeaklyDRModular G α β ∧
      ∀ S : Finset V, H S = F S - G S := by
  let _ := Fintype.ofFinite V
  by_cases hd2 : 2 ≤ Fintype.card V
  · by_cases hαlt : α < 1
    · let G' : Finset V → ℝ := fun S ↦ ∑ _j ∈ S, (1 : ℝ)
      have hG'0 : G' ∅ = 0 := by simp [G']
      have hG'mono : Monotone G' :=
        fun _ _ hAB ↦ Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ zero_le_one
      have h11 := isWeaklyDRModular_finsetSum (fun _ : V ↦ (1 : ℝ))
      have hG'mod : IsWeaklyDRModular G' α β := isWeaklyDRModular_iff.mpr
        ⟨h11.submodular.mono_param_of_monotone hG'mono hα0 hα1,
         h11.supermodular.mono_param_of_monotone hG'mono hβ0 hβ1⟩
      refine exists_decomposition_base hα0 hα1 hβ0 hβ1 hG'0 hG'mono hG'mod (sub_pos.mpr hαlt)
        (fun A B i hAB hiB ↦ ?_)
      have hiA : i ∉ A := fun h ↦ hiB (hAB.subset h)
      simp only [G', marginalReturn_finsetSum_of_notMem _ hiA,
        marginalReturn_finsetSum_of_notMem _ hiB, mul_one, le_refl]
    · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.mp hαlt)
      subst hα_eq
      have hβlt : β < 1 := by linarith
      have hprops := canonQuadraticMod_properties (V := V) hd2 hβ0 hβlt
      exact exists_decomposition_base one_pos le_rfl hβ0 hβ1 hprops.1 hprops.2.1 hprops.2.2.1
        hprops.2.2.2.2.1 fun A B i hAB hiB ↦ by simpa only [one_mul] using hprops.2.2.2.2.2 hAB hiB
  · have hd_le : Fintype.card V ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hd2)
    let w : V → ℝ := fun i ↦ max 0 (-marginalReturn H i ∅)
    have hw_nn : ∀ i : V, 0 ≤ w i := fun i ↦ le_max_left _ _
    let F : Finset V → ℝ := fun S ↦ H S + ∑ j ∈ S, w j
    let G : Finset V → ℝ := fun S ↦ ∑ j ∈ S, w j
    have no_ssub : ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → i ∉ B → A = ∅ ∧ B = ∅ := by
      intro A B i hAB hiB
      have hB_le : B.card ≤ 0 := by
        have h1 : B.card + 1 ≤ Fintype.card V := by
          rw [← Finset.card_insert_of_notMem hiB]
          exact Finset.card_le_univ _
        omega
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB_le)
      subst hB0
      exact ⟨Finset.subset_empty.mp hAB, rfl⟩
    have hFmarg : ∀ (S : Finset V) (i : V), i ∉ S → 0 ≤ marginalReturn F i S := by
      intro S i hiS
      have hS0 : S = ∅ := (no_ssub (Finset.Subset.refl S) hiS).2
      subst hS0
      simp only [F, marginalReturn_add,
        marginalReturn_finsetSum_of_notMem w (Finset.notMem_empty i), w]
      exact le_trans le_rfl (by linarith [le_max_right 0 (-marginalReturn H i ∅)])
    have hFmono : Monotone F := monotone_iff_marginalReturn_nonneg.mpr hFmarg
    have hFsub : IsWeaklyDRSubmodular F α := by
      refine isWeaklyDRSubmodular_iff.mpr ⟨hα0, fun A B i hAB hiB ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := no_ssub hAB hiB
      exact mul_le_of_le_one_left (hFmarg ∅ i hiB) hα1
    have hGmono : Monotone G :=
      fun _ _ hAB ↦ Finset.sum_le_sum_of_subset_of_nonneg hAB fun j _ _ ↦ hw_nn j
    have h11 := isWeaklyDRModular_finsetSum w
    have hGmod : IsWeaklyDRModular G α β := isWeaklyDRModular_iff.mpr
      ⟨h11.submodular.mono_param_of_monotone hGmono hα0 hα1,
       h11.supermodular.mono_param_of_monotone hGmono hβ0 hβ1⟩
    refine ⟨F, G, by simp [F], by simp [G], hFmono, hFsub, hGmono, hGmod, fun S ↦ ?_⟩
    simp only [F, G]
    ring

end GeneralDecomposition

end Papers.arxiv_1905_12145
