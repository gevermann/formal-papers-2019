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

public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import PaperLib.Optimization.SubmodularityRatio.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weakly DR-Submodular, DR-Supermodular, and DR-Modular Set Functions

This module formalizes the foundational definitions and basic algebraic and greedy-chain
properties from Section 2 (`preliminaries.tex:1-77`) of El Halabi and Jegelka
(`arXiv:1905.12145v4`), built on the canonical `TauCeti.IsSubmodular`, `marginalReturn`,
`chainPrefix`, `greedyVec`, `lovaszExtension`, and `submodularityRatio` carriers.

## Main declarations

* `IsWeaklyDRSubmodularOn`, `IsWeaklyDRSupermodularOn`, `IsWeaklyDRModularOn`: restricted weak
  diminishing-returns definitions on a subset `U : Finset V`.
* `IsWeaklyDRSubmodular`, `IsWeaklyDRSupermodular`, `IsWeaklyDRModular`: global weak
  diminishing-returns definitions (Definition 1, `preliminaries.tex:18-24`).
* `isWeaklyDRSubmodular_one_iff_isSubmodular`, `isWeaklyDRSupermodular_iff_neg`,
  `isWeaklyDRModular_one_one_iff_modular`, and parameter-range bounds for monotone functions.
* `le_submodularityRatio_of_isWeaklyDRSubmodular`,
  `mul_sum_marginalReturn_le_contractSetFn_of_isWeaklyDRSupermodular`: inclusion of weakly
  DR-submodular/supermodular functions in weakly submodular/supermodular classes
  (Figure 1, `preliminaries.tex:45, 47-52`).
* `isWeaklyDRSubmodular_comp_compl`, `isWeaklyDRSupermodular_comp_compl`: complement duality
  for non-increasing functions.
* `lovaszExtension_eq_sum_chainPrefix`, `mul_sum_greedyVec_le_of_isWeaklyDRSubmodular`,
  `mul_sub_le_sum_greedyVec_of_isWeaklyDRSupermodular`: Lovász extension sum-of-sets expansion
  (Definition 2, `preliminaries.tex:60-66`) and modular bounds on greedy vectors.

## Source correspondence

* `preliminaries.tex:18-26` (Definition 1): `IsWeaklyDRSubmodular`,
  `IsWeaklyDRSupermodular`, `IsWeaklyDRModular`, and `IsWeaklyDR*On` variants.
* `preliminaries.tex:45, 47-52` (Figure 1): weakly DR-submodular/supermodular/modular class
  inclusions.
* `preliminaries.tex:60-69` (Definition 2): `lovaszExtension` (reused from
  `PaperLib.Optimization.Combinatorial.LovaszExtension`) and
  `lovaszExtension_eq_sum_chainPrefix`.
-/

public section

namespace Papers.arxiv_1905_12145

section WeakDRDefs

variable {V : Type*} [DecidableEq V]

/-- A set function `F : Finset V → ℝ` is `α`-weakly DR-submodular on a subset `U : Finset V`
(with `α > 0`) if `F(i | A) ≥ α * F(i | B)` for all `A ⊆ B ⊆ U` and `i ∈ U \ B`. -/
def IsWeaklyDRSubmodularOn (F : Finset V → ℝ) (α : ℝ) (U : Finset V) : Prop :=
  0 < α ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → B ⊆ U → i ∈ U → i ∉ B →
    α * marginalReturn F i B ≤ marginalReturn F i A

theorem isWeaklyDRSubmodularOn_def (F : Finset V → ℝ) (α : ℝ) (U : Finset V) :
    IsWeaklyDRSubmodularOn F α U ↔
      0 < α ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → B ⊆ U → i ∈ U → i ∉ B →
        α * marginalReturn F i B ≤ marginalReturn F i A :=
  Iff.rfl

theorem isWeaklyDRSubmodularOn_iff {F : Finset V → ℝ} {α : ℝ} {U : Finset V} :
    IsWeaklyDRSubmodularOn F α U ↔
      0 < α ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → B ⊆ U → i ∈ U → i ∉ B →
        α * marginalReturn F i B ≤ marginalReturn F i A :=
  Iff.rfl

/-- A set function `G : Finset V → ℝ` is `β`-weakly DR-supermodular on a subset `U : Finset V`
(with `β > 0`) if `G(i | B) ≥ β * G(i | A)` for all `A ⊆ B ⊆ U` and `i ∈ U \ B`. -/
def IsWeaklyDRSupermodularOn (G : Finset V → ℝ) (β : ℝ) (U : Finset V) : Prop :=
  0 < β ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → B ⊆ U → i ∈ U → i ∉ B →
    β * marginalReturn G i A ≤ marginalReturn G i B

theorem isWeaklyDRSupermodularOn_def (G : Finset V → ℝ) (β : ℝ) (U : Finset V) :
    IsWeaklyDRSupermodularOn G β U ↔
      0 < β ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → B ⊆ U → i ∈ U → i ∉ B →
        β * marginalReturn G i A ≤ marginalReturn G i B :=
  Iff.rfl

theorem isWeaklyDRSupermodularOn_iff {G : Finset V → ℝ} {β : ℝ} {U : Finset V} :
    IsWeaklyDRSupermodularOn G β U ↔
      0 < β ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → B ⊆ U → i ∈ U → i ∉ B →
        β * marginalReturn G i A ≤ marginalReturn G i B :=
  Iff.rfl

/-- A set function `F : Finset V → ℝ` is `(α, β)`-weakly DR-modular on `U : Finset V` if it is
both `α`-weakly DR-submodular and `β`-weakly DR-supermodular on `U`. -/
def IsWeaklyDRModularOn (F : Finset V → ℝ) (α β : ℝ) (U : Finset V) : Prop :=
  IsWeaklyDRSubmodularOn F α U ∧ IsWeaklyDRSupermodularOn F β U

theorem isWeaklyDRModularOn_def (F : Finset V → ℝ) (α β : ℝ) (U : Finset V) :
    IsWeaklyDRModularOn F α β U ↔
      IsWeaklyDRSubmodularOn F α U ∧ IsWeaklyDRSupermodularOn F β U :=
  Iff.rfl

theorem isWeaklyDRModularOn_iff {F : Finset V → ℝ} {α β : ℝ} {U : Finset V} :
    IsWeaklyDRModularOn F α β U ↔
      IsWeaklyDRSubmodularOn F α U ∧ IsWeaklyDRSupermodularOn F β U :=
  Iff.rfl

/-- A set function `F : Finset V → ℝ` is `α`-weakly DR-submodular (with `α > 0`) if
`F(i | A) ≥ α * F(i | B)` for all `A ⊆ B` and `i ∉ B`. -/
def IsWeaklyDRSubmodular (F : Finset V → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → i ∉ B →
    α * marginalReturn F i B ≤ marginalReturn F i A

theorem isWeaklyDRSubmodular_def (F : Finset V → ℝ) (α : ℝ) :
    IsWeaklyDRSubmodular F α ↔
      0 < α ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → i ∉ B →
        α * marginalReturn F i B ≤ marginalReturn F i A :=
  Iff.rfl

theorem isWeaklyDRSubmodular_iff {F : Finset V → ℝ} {α : ℝ} :
    IsWeaklyDRSubmodular F α ↔
      0 < α ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → i ∉ B →
        α * marginalReturn F i B ≤ marginalReturn F i A :=
  Iff.rfl

/-- A set function `G : Finset V → ℝ` is `β`-weakly DR-supermodular (with `β > 0`) if
`G(i | B) ≥ β * G(i | A)` for all `A ⊆ B` and `i ∉ B`. -/
def IsWeaklyDRSupermodular (G : Finset V → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → i ∉ B →
    β * marginalReturn G i A ≤ marginalReturn G i B

theorem isWeaklyDRSupermodular_def (G : Finset V → ℝ) (β : ℝ) :
    IsWeaklyDRSupermodular G β ↔
      0 < β ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → i ∉ B →
        β * marginalReturn G i A ≤ marginalReturn G i B :=
  Iff.rfl

theorem isWeaklyDRSupermodular_iff {G : Finset V → ℝ} {β : ℝ} :
    IsWeaklyDRSupermodular G β ↔
      0 < β ∧ ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → i ∉ B →
        β * marginalReturn G i A ≤ marginalReturn G i B :=
  Iff.rfl

/-- A set function `F : Finset V → ℝ` is `(α, β)`-weakly DR-modular if it is both
`α`-weakly DR-submodular and `β`-weakly DR-supermodular. -/
def IsWeaklyDRModular (F : Finset V → ℝ) (α β : ℝ) : Prop :=
  IsWeaklyDRSubmodular F α ∧ IsWeaklyDRSupermodular F β

theorem isWeaklyDRModular_def (F : Finset V → ℝ) (α β : ℝ) :
    IsWeaklyDRModular F α β ↔ IsWeaklyDRSubmodular F α ∧ IsWeaklyDRSupermodular F β :=
  Iff.rfl

theorem isWeaklyDRModular_iff {F : Finset V → ℝ} {α β : ℝ} :
    IsWeaklyDRModular F α β ↔ IsWeaklyDRSubmodular F α ∧ IsWeaklyDRSupermodular F β :=
  Iff.rfl

namespace IsWeaklyDRSubmodularOn

theorem pos {F : Finset V → ℝ} {α : ℝ} {U : Finset V}
    (hF : IsWeaklyDRSubmodularOn F α U) : 0 < α := hF.1

theorem apply {F : Finset V → ℝ} {α : ℝ} {U : Finset V}
    (hF : IsWeaklyDRSubmodularOn F α U) {A B : Finset V} {i : V}
    (hAB : A ⊆ B) (hBU : B ⊆ U) (hiU : i ∈ U) (hiB : i ∉ B) :
    α * marginalReturn F i B ≤ marginalReturn F i A :=
  hF.2 hAB hBU hiU hiB

theorem mono_subset {F : Finset V → ℝ} {α : ℝ} {U₁ U₂ : Finset V}
    (hF : IsWeaklyDRSubmodularOn F α U₂) (hU : U₁ ⊆ U₂) :
    IsWeaklyDRSubmodularOn F α U₁ :=
  ⟨hF.1, fun _ _ _ hAB hBU₁ hiU₁ hiB ↦ hF.2 hAB (hBU₁.trans hU) (hU hiU₁) hiB⟩

end IsWeaklyDRSubmodularOn

namespace IsWeaklyDRSupermodularOn

theorem pos {G : Finset V → ℝ} {β : ℝ} {U : Finset V}
    (hG : IsWeaklyDRSupermodularOn G β U) : 0 < β := hG.1

theorem apply {G : Finset V → ℝ} {β : ℝ} {U : Finset V}
    (hG : IsWeaklyDRSupermodularOn G β U) {A B : Finset V} {i : V}
    (hAB : A ⊆ B) (hBU : B ⊆ U) (hiU : i ∈ U) (hiB : i ∉ B) :
    β * marginalReturn G i A ≤ marginalReturn G i B :=
  hG.2 hAB hBU hiU hiB

theorem mono_subset {G : Finset V → ℝ} {β : ℝ} {U₁ U₂ : Finset V}
    (hG : IsWeaklyDRSupermodularOn G β U₂) (hU : U₁ ⊆ U₂) :
    IsWeaklyDRSupermodularOn G β U₁ :=
  ⟨hG.1, fun _ _ _ hAB hBU₁ hiU₁ hiB ↦ hG.2 hAB (hBU₁.trans hU) (hU hiU₁) hiB⟩

end IsWeaklyDRSupermodularOn

namespace IsWeaklyDRModularOn

theorem submodular {F : Finset V → ℝ} {α β : ℝ} {U : Finset V}
    (hF : IsWeaklyDRModularOn F α β U) : IsWeaklyDRSubmodularOn F α U := hF.1

theorem supermodular {F : Finset V → ℝ} {α β : ℝ} {U : Finset V}
    (hF : IsWeaklyDRModularOn F α β U) : IsWeaklyDRSupermodularOn F β U := hF.2

theorem mono_subset {F : Finset V → ℝ} {α β : ℝ} {U₁ U₂ : Finset V}
    (hF : IsWeaklyDRModularOn F α β U₂) (hU : U₁ ⊆ U₂) :
    IsWeaklyDRModularOn F α β U₁ :=
  ⟨hF.1.mono_subset hU, hF.2.mono_subset hU⟩

end IsWeaklyDRModularOn

namespace IsWeaklyDRSubmodular

theorem pos {F : Finset V → ℝ} {α : ℝ} (hF : IsWeaklyDRSubmodular F α) : 0 < α := hF.1

theorem apply {F : Finset V → ℝ} {α : ℝ} (hF : IsWeaklyDRSubmodular F α)
    {A B : Finset V} {i : V} (hAB : A ⊆ B) (hiB : i ∉ B) :
    α * marginalReturn F i B ≤ marginalReturn F i A :=
  hF.2 hAB hiB

theorem on_finset {F : Finset V → ℝ} {α : ℝ} (hF : IsWeaklyDRSubmodular F α) (U : Finset V) :
    IsWeaklyDRSubmodularOn F α U :=
  ⟨hF.1, fun _ _ _ hAB _ _ hiB ↦ hF.2 hAB hiB⟩

theorem add {F₁ F₂ : Finset V → ℝ} {α : ℝ} (h₁ : IsWeaklyDRSubmodular F₁ α)
    (h₂ : IsWeaklyDRSubmodular F₂ α) :
    IsWeaklyDRSubmodular (fun S ↦ F₁ S + F₂ S) α := by
  refine ⟨h₁.pos, fun A B i hAB hiB ↦ ?_⟩
  rw [marginalReturn_add, marginalReturn_add, mul_add]
  exact add_le_add (h₁.apply hAB hiB) (h₂.apply hAB hiB)

theorem smul_pos {F : Finset V → ℝ} {α c : ℝ} (hF : IsWeaklyDRSubmodular F α) (hc : 0 < c) :
    IsWeaklyDRSubmodular (fun S ↦ c * F S) α := by
  refine ⟨hF.pos, fun A B i hAB hiB ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hF.apply hAB hiB) hc.le
  simpa only [marginalReturn_def, mul_sub, mul_left_comm] using h1

theorem add_finsetSum {F : Finset V → ℝ} {α : ℝ} (hF : IsWeaklyDRSubmodular F α)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hα : α ≤ 1) :
    IsWeaklyDRSubmodular (fun S ↦ F S + ∑ j ∈ S, w j) α := by
  refine ⟨hF.pos, fun A B i hAB hiB ↦ ?_⟩
  have hiA : i ∉ A := fun h ↦ hiB (hAB h)
  rw [marginalReturn_add, marginalReturn_add, marginalReturn_finsetSum_of_notMem w hiA,
    marginalReturn_finsetSum_of_notMem w hiB, mul_add]
  exact add_le_add (hF.apply hAB hiB) (mul_le_of_le_one_left (hw i) hα)

theorem add_finsetSum_of_ge_one {F : Finset V → ℝ} {α : ℝ} (hF : IsWeaklyDRSubmodular F α)
    (w : V → ℝ) (hw : ∀ i, w i ≤ 0) (hα : 1 ≤ α) :
    IsWeaklyDRSubmodular (fun S ↦ F S + ∑ j ∈ S, w j) α := by
  refine ⟨hF.pos, fun A B i hAB hiB ↦ ?_⟩
  have hiA : i ∉ A := fun h ↦ hiB (hAB h)
  rw [marginalReturn_add, marginalReturn_add, marginalReturn_finsetSum_of_notMem w hiA,
    marginalReturn_finsetSum_of_notMem w hiB, mul_add]
  have hw' : α * w i ≤ w i := by nlinarith [hw i]
  exact add_le_add (hF.apply hAB hiB) hw'

theorem mono_param_of_monotone {F : Finset V → ℝ} {α α' : ℝ}
    (hF : IsWeaklyDRSubmodular F α) (hmono : Monotone F) (hα' : 0 < α') (hle : α' ≤ α) :
    IsWeaklyDRSubmodular F α' := by
  refine ⟨hα', fun A B i hAB hiB ↦ ?_⟩
  have hm : 0 ≤ marginalReturn F i B := by
    rw [marginalReturn_def, sub_nonneg]
    exact hmono (Finset.subset_insert i B)
  exact (mul_le_mul_of_nonneg_right hle hm).trans (hF.apply hAB hiB)

end IsWeaklyDRSubmodular

namespace IsWeaklyDRSupermodular

theorem pos {G : Finset V → ℝ} {β : ℝ} (hG : IsWeaklyDRSupermodular G β) : 0 < β := hG.1

theorem apply {G : Finset V → ℝ} {β : ℝ} (hG : IsWeaklyDRSupermodular G β)
    {A B : Finset V} {i : V} (hAB : A ⊆ B) (hiB : i ∉ B) :
    β * marginalReturn G i A ≤ marginalReturn G i B :=
  hG.2 hAB hiB

theorem on_finset {G : Finset V → ℝ} {β : ℝ} (hG : IsWeaklyDRSupermodular G β) (U : Finset V) :
    IsWeaklyDRSupermodularOn G β U :=
  ⟨hG.1, fun _ _ _ hAB _ _ hiB ↦ hG.2 hAB hiB⟩

theorem add {G₁ G₂ : Finset V → ℝ} {β : ℝ} (h₁ : IsWeaklyDRSupermodular G₁ β)
    (h₂ : IsWeaklyDRSupermodular G₂ β) :
    IsWeaklyDRSupermodular (fun S ↦ G₁ S + G₂ S) β := by
  refine ⟨h₁.pos, fun A B i hAB hiB ↦ ?_⟩
  rw [marginalReturn_add, marginalReturn_add, mul_add]
  exact add_le_add (h₁.apply hAB hiB) (h₂.apply hAB hiB)

theorem smul_pos {G : Finset V → ℝ} {β c : ℝ} (hG : IsWeaklyDRSupermodular G β) (hc : 0 < c) :
    IsWeaklyDRSupermodular (fun S ↦ c * G S) β := by
  refine ⟨hG.pos, fun A B i hAB hiB ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hG.apply hAB hiB) hc.le
  simpa only [marginalReturn_def, mul_sub, mul_left_comm] using h1

theorem add_finsetSum {G : Finset V → ℝ} {β : ℝ} (hG : IsWeaklyDRSupermodular G β)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hβ : β ≤ 1) :
    IsWeaklyDRSupermodular (fun S ↦ G S + ∑ j ∈ S, w j) β := by
  refine ⟨hG.pos, fun A B i hAB hiB ↦ ?_⟩
  have hiA : i ∉ A := fun h ↦ hiB (hAB h)
  rw [marginalReturn_add, marginalReturn_add, marginalReturn_finsetSum_of_notMem w hiA,
    marginalReturn_finsetSum_of_notMem w hiB, mul_add]
  exact add_le_add (hG.apply hAB hiB) (mul_le_of_le_one_left (hw i) hβ)

theorem mono_param_of_monotone {G : Finset V → ℝ} {β β' : ℝ}
    (hG : IsWeaklyDRSupermodular G β) (hmono : Monotone G) (hβ' : 0 < β') (hle : β' ≤ β) :
    IsWeaklyDRSupermodular G β' := by
  refine ⟨hβ', fun A B i hAB hiB ↦ ?_⟩
  have hm : 0 ≤ marginalReturn G i A := by
    rw [marginalReturn_def, sub_nonneg]
    exact hmono (Finset.subset_insert i A)
  exact (mul_le_mul_of_nonneg_right hle hm).trans (hG.apply hAB hiB)

end IsWeaklyDRSupermodular

namespace IsWeaklyDRModular

theorem submodular {F : Finset V → ℝ} {α β : ℝ} (hF : IsWeaklyDRModular F α β) :
    IsWeaklyDRSubmodular F α := hF.1

theorem supermodular {F : Finset V → ℝ} {α β : ℝ} (hF : IsWeaklyDRModular F α β) :
    IsWeaklyDRSupermodular F β := hF.2

theorem on_finset {F : Finset V → ℝ} {α β : ℝ} (hF : IsWeaklyDRModular F α β) (U : Finset V) :
    IsWeaklyDRModularOn F α β U :=
  ⟨hF.1.on_finset U, hF.2.on_finset U⟩

theorem smul_pos {F : Finset V → ℝ} {α β c : ℝ} (hF : IsWeaklyDRModular F α β) (hc : 0 < c) :
    IsWeaklyDRModular (fun S ↦ c * F S) α β :=
  ⟨hF.1.smul_pos hc, hF.2.smul_pos hc⟩

end IsWeaklyDRModular

/-- A set function is `β`-weakly DR-supermodular on `U` iff `-G` is `β⁻¹`-weakly DR-submodular
on `U`. -/
theorem isWeaklyDRSupermodularOn_iff_neg {G : Finset V → ℝ} {β : ℝ} {U : Finset V} :
    IsWeaklyDRSupermodularOn G β U ↔ IsWeaklyDRSubmodularOn (fun S ↦ -G S) β⁻¹ U := by
  constructor
  · rintro ⟨hβ, hG⟩
    refine ⟨inv_pos.mpr hβ, fun A B i hAB hBU hiU hiB ↦ ?_⟩
    rw [marginalReturn_neg, marginalReturn_neg, mul_neg, neg_le_neg_iff]
    exact (le_inv_mul_iff₀ hβ).mpr (hG hAB hBU hiU hiB)
  · rintro ⟨hβinv, hG⟩
    have hβ : 0 < β := inv_pos.mp hβinv
    refine ⟨hβ, fun A B i hAB hBU hiU hiB ↦ ?_⟩
    have h1 := hG hAB hBU hiU hiB
    rw [marginalReturn_neg, marginalReturn_neg, mul_neg, neg_le_neg_iff] at h1
    exact (le_inv_mul_iff₀ hβ).mp h1

/-- A set function `G` is `β`-weakly DR-supermodular iff `-G` is `β⁻¹`-weakly DR-submodular. -/
theorem isWeaklyDRSupermodular_iff_neg {G : Finset V → ℝ} {β : ℝ} :
    IsWeaklyDRSupermodular G β ↔ IsWeaklyDRSubmodular (fun S ↦ -G S) β⁻¹ := by
  constructor
  · rintro ⟨hβ, hG⟩
    refine ⟨inv_pos.mpr hβ, fun A B i hAB hiB ↦ ?_⟩
    rw [marginalReturn_neg, marginalReturn_neg, mul_neg, neg_le_neg_iff]
    exact (le_inv_mul_iff₀ hβ).mpr (hG hAB hiB)
  · rintro ⟨hβinv, hG⟩
    have hβ : 0 < β := inv_pos.mp hβinv
    refine ⟨hβ, fun A B i hAB hiB ↦ ?_⟩
    have h1 := hG hAB hiB
    rw [marginalReturn_neg, marginalReturn_neg, mul_neg, neg_le_neg_iff] at h1
    exact (le_inv_mul_iff₀ hβ).mp h1

/-- `1`-weak DR-submodularity coincides with standard submodularity `TauCeti.IsSubmodular`. -/
theorem isWeaklyDRSubmodular_one_iff_isSubmodular {F : Finset V → ℝ} :
    IsWeaklyDRSubmodular F 1 ↔ TauCeti.IsSubmodular F := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  refine ⟨fun h A B hAB i hiB ↦ ?_, fun h ↦ ⟨one_pos, fun A B i hAB hiB ↦ ?_⟩⟩
  · simpa only [one_mul] using h.apply hAB hiB
  · simpa only [one_mul] using h hAB hiB

/-- `1`-weak DR-supermodularity coincides with submodularity of `-G`. -/
theorem isWeaklyDRSupermodular_one_iff_isSubmodular_neg {G : Finset V → ℝ} :
    IsWeaklyDRSupermodular G 1 ↔ TauCeti.IsSubmodular (fun S ↦ -G S) := by
  rw [isWeaklyDRSupermodular_iff_neg, inv_one, isWeaklyDRSubmodular_one_iff_isSubmodular]

/-- A modular additive weight function `S ↦ ∑ i ∈ S, w i` is `(1, 1)`-weakly DR-modular. -/
theorem isWeaklyDRModular_finsetSum (w : V → ℝ) :
    IsWeaklyDRModular (fun S : Finset V ↦ ∑ j ∈ S, w j) 1 1 := by
  refine ⟨⟨one_pos, fun A B i hAB hiB ↦ ?_⟩, ⟨one_pos, fun A B i hAB hiB ↦ ?_⟩⟩
  · have hiA : i ∉ A := fun h ↦ hiB (hAB h)
    rw [marginalReturn_finsetSum_of_notMem w hiA, marginalReturn_finsetSum_of_notMem w hiB, one_mul]
  · have hiA : i ∉ A := fun h ↦ hiB (hAB h)
    rw [marginalReturn_finsetSum_of_notMem w hiA, marginalReturn_finsetSum_of_notMem w hiB, one_mul]

/-- `(1, 1)`-weak DR-modularity characterizes modular set functions (constant marginal returns). -/
theorem isWeaklyDRModular_one_one_iff_modular {F : Finset V → ℝ} :
    IsWeaklyDRModular F 1 1 ↔
      ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊆ B → i ∉ B → marginalReturn F i A = marginalReturn F i B := by
  refine ⟨fun h A B i hAB hiB ↦ le_antisymm ?_ ?_, fun h ↦
    ⟨⟨one_pos, fun A B i hAB hiB ↦ by rw [one_mul, h hAB hiB]⟩,
     ⟨one_pos, fun A B i hAB hiB ↦ by rw [one_mul, h hAB hiB]⟩⟩⟩
  · simpa only [one_mul] using h.supermodular.apply hAB hiB
  · simpa only [one_mul] using h.submodular.apply hAB hiB

/-- If `F` is `α`-weakly DR-submodular and admits a strictly positive marginal gain `0 < F(i | B)`
with `i ∉ B` (in particular, if `F` is non-decreasing and non-constant), then `α ≤ 1`. -/
theorem le_one_of_isWeaklyDRSubmodular_of_marginalReturn_pos {F : Finset V → ℝ} {α : ℝ}
    (hF : IsWeaklyDRSubmodular F α) {B : Finset V} {i : V} (hiB : i ∉ B)
    (hpos : 0 < marginalReturn F i B) : α ≤ 1 := by
  have h1 := hF.apply (Finset.Subset.refl B) hiB
  nlinarith

/-- If `G` is `β`-weakly DR-supermodular and admits a strictly positive marginal gain `0 < G(i | B)`
with `i ∉ B` (in particular, if `G` is non-decreasing and non-constant), then `β ≤ 1`. -/
theorem le_one_of_isWeaklyDRSupermodular_of_marginalReturn_pos {G : Finset V → ℝ} {β : ℝ}
    (hG : IsWeaklyDRSupermodular G β) {B : Finset V} {i : V} (hiB : i ∉ B)
    (hpos : 0 < marginalReturn G i B) : β ≤ 1 := by
  have h1 := hG.apply (Finset.Subset.refl B) hiB
  nlinarith

/-- If `F` is `α`-weakly DR-submodular and admits a strictly negative marginal gain `F(i | B) < 0`
with `i ∉ B` (in particular, if `F` is non-increasing and non-constant), then `1 ≤ α`. -/
theorem one_le_of_isWeaklyDRSubmodular_of_marginalReturn_neg {F : Finset V → ℝ} {α : ℝ}
    (hF : IsWeaklyDRSubmodular F α) {B : Finset V} {i : V} (hiB : i ∉ B)
    (hneg : marginalReturn F i B < 0) : 1 ≤ α := by
  have h1 := hF.apply (Finset.Subset.refl B) hiB
  nlinarith

/-- If `G` is `β`-weakly DR-supermodular and admits a strictly negative marginal gain
`G(i | B) < 0` with `i ∉ B` (in particular, if `G` is non-increasing and non-constant), then
`1 ≤ β`. -/
theorem one_le_of_isWeaklyDRSupermodular_of_marginalReturn_neg {G : Finset V → ℝ} {β : ℝ}
    (hG : IsWeaklyDRSupermodular G β) {B : Finset V} {i : V} (hiB : i ∉ B)
    (hneg : marginalReturn G i B < 0) : 1 ≤ β := by
  have h1 := hG.apply (Finset.Subset.refl B) hiB
  nlinarith

/-- Weak DR-submodularity implies weak submodularity (`preliminaries.tex:45, 47-52`,
Figure 1): for disjoint `L, S`, `α * contractSetFn F L S ≤ ∑ x ∈ S, F(x | L)`. -/
theorem mul_contractSetFn_le_sum_marginalReturn_of_isWeaklyDRSubmodular {F : Finset V → ℝ} {α : ℝ}
    (hF : IsWeaklyDRSubmodular F α) {L S : Finset V} (hLS : Disjoint L S) :
    α * contractSetFn F L S ≤ ∑ x ∈ S, marginalReturn F x L := by
  induction S using Finset.induction_on with
  | empty => simp [contractSetFn_def]
  | insert a S ha ih =>
    have haL : a ∉ L := Finset.disjoint_right.mp hLS (Finset.mem_insert_self a S)
    have hLS' : Disjoint L S := hLS.mono_right (Finset.subset_insert a S)
    have haSL : a ∉ S ∪ L := by simp [ha, haL]
    have hstep := hF.apply (Finset.subset_union_right (s₁ := S) (s₂ := L)) haSL
    have hsplit : contractSetFn F L (insert a S) =
        marginalReturn F a (S ∪ L) + contractSetFn F L S := by
      simp only [contractSetFn_def, marginalReturn_def, Finset.insert_union]; ring
    rw [hsplit, mul_add, Finset.sum_insert ha]
    exact add_le_add hstep (ih hLS')

/-- Weak DR-supermodularity implies weak supermodularity (`preliminaries.tex:45, 47-52`,
Figure 1): for disjoint `L, S`, `β * ∑ x ∈ S, G(x | L) ≤ contractSetFn G L S`. -/
theorem mul_sum_marginalReturn_le_contractSetFn_of_isWeaklyDRSupermodular {G : Finset V → ℝ}
    {β : ℝ} (hG : IsWeaklyDRSupermodular G β) {L S : Finset V} (hLS : Disjoint L S) :
    β * ∑ x ∈ S, marginalReturn G x L ≤ contractSetFn G L S := by
  induction S using Finset.induction_on with
  | empty => simp [contractSetFn_def]
  | insert a S ha ih =>
    have haL : a ∉ L := Finset.disjoint_right.mp hLS (Finset.mem_insert_self a S)
    have hLS' : Disjoint L S := hLS.mono_right (Finset.subset_insert a S)
    have haSL : a ∉ S ∪ L := by simp [ha, haL]
    have hstep := hG.apply (Finset.subset_union_right (s₁ := S) (s₂ := L)) haSL
    have hsplit : contractSetFn G L (insert a S) =
        marginalReturn G a (S ∪ L) + contractSetFn G L S := by
      simp only [contractSetFn_def, marginalReturn_def, Finset.insert_union]; ring
    rw [hsplit, Finset.sum_insert ha, mul_add]
    exact add_le_add hstep (ih hLS')

private lemma exists_marginalReturn_pos_of_lt {F : Finset V → ℝ}
    {S : Finset V} (hlt : F ∅ < F S) :
    ∃ (B : Finset V) (i : V), i ∉ B ∧ 0 < marginalReturn F i B := by
  by_contra hno
  push Not at hno
  have hle : ∀ T : Finset V, F T ≤ F ∅ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact le_rfl
    | insert a s ha ih =>
      have h1 : marginalReturn F a s ≤ 0 := hno s a ha
      rw [marginalReturn_def, sub_nonpos] at h1
      exact h1.trans ih
  exact absurd (hle S) (not_le_of_gt hlt)

private lemma exists_marginalReturn_neg_of_lt {F : Finset V → ℝ}
    {S : Finset V} (hlt : F S < F ∅) :
    ∃ (B : Finset V) (i : V), i ∉ B ∧ marginalReturn F i B < 0 := by
  by_contra hno
  push Not at hno
  have hle : ∀ T : Finset V, F ∅ ≤ F T := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact le_rfl
    | insert a s ha ih =>
      have h1 : 0 ≤ marginalReturn F a s := hno s a ha
      rw [marginalReturn_def, sub_nonneg] at h1
      exact ih.trans h1
  exact absurd (hle S) (not_le_of_gt hlt)

/-- If `F` is non-decreasing, non-constant (`∃ S, F S ≠ F ∅`), and `α`-weakly DR-submodular,
then `α ∈ Set.Ioc 0 1` (`0 < α ∧ α ≤ 1`). -/
theorem isWeaklyDRSubmodular_mem_Ioc_of_monotone {F : Finset V → ℝ} {α : ℝ}
    (hF : IsWeaklyDRSubmodular F α) (hmono : Monotone F) (hne : ∃ S : Finset V, F S ≠ F ∅) :
    α ∈ Set.Ioc 0 1 := by
  obtain ⟨S, hS⟩ := hne
  have hlt : F ∅ < F S := lt_of_le_of_ne (hmono (Finset.empty_subset S)) (Ne.symm hS)
  obtain ⟨B, i, hiB, hpos⟩ := exists_marginalReturn_pos_of_lt hlt
  exact ⟨hF.pos, le_one_of_isWeaklyDRSubmodular_of_marginalReturn_pos hF hiB hpos⟩

/-- If `G` is non-decreasing, non-constant (`∃ S, G S ≠ G ∅`), and `β`-weakly DR-supermodular,
then `β ∈ Set.Ioc 0 1` (`0 < β ∧ β ≤ 1`). -/
theorem isWeaklyDRSupermodular_mem_Ioc_of_monotone {G : Finset V → ℝ} {β : ℝ}
    (hG : IsWeaklyDRSupermodular G β) (hmono : Monotone G) (hne : ∃ S : Finset V, G S ≠ G ∅) :
    β ∈ Set.Ioc 0 1 := by
  obtain ⟨S, hS⟩ := hne
  have hlt : G ∅ < G S := lt_of_le_of_ne (hmono (Finset.empty_subset S)) (Ne.symm hS)
  obtain ⟨B, i, hiB, hpos⟩ := exists_marginalReturn_pos_of_lt hlt
  exact ⟨hG.pos, le_one_of_isWeaklyDRSupermodular_of_marginalReturn_pos hG hiB hpos⟩

/-- If `F` is non-increasing, non-constant (`∃ S, F S ≠ F ∅`), and `α`-weakly DR-submodular,
then `1 ≤ α`. -/
theorem one_le_of_isWeaklyDRSubmodular_of_antitone {F : Finset V → ℝ} {α : ℝ}
    (hF : IsWeaklyDRSubmodular F α) (hanti : Antitone F) (hne : ∃ S : Finset V, F S ≠ F ∅) :
    1 ≤ α := by
  obtain ⟨S, hS⟩ := hne
  have hlt : F S < F ∅ := lt_of_le_of_ne (hanti (Finset.empty_subset S)) hS
  obtain ⟨B, i, hiB, hneg⟩ := exists_marginalReturn_neg_of_lt hlt
  exact one_le_of_isWeaklyDRSubmodular_of_marginalReturn_neg hF hiB hneg

/-- If `G` is non-increasing, non-constant (`∃ S, G S ≠ G ∅`), and `β`-weakly DR-supermodular,
then `1 ≤ β`. -/
theorem one_le_of_isWeaklyDRSupermodular_of_antitone {G : Finset V → ℝ} {β : ℝ}
    (hG : IsWeaklyDRSupermodular G β) (hanti : Antitone G) (hne : ∃ S : Finset V, G S ≠ G ∅) :
    1 ≤ β := by
  obtain ⟨S, hS⟩ := hne
  have hlt : G S < G ∅ := lt_of_le_of_ne (hanti (Finset.empty_subset S)) hS
  obtain ⟨B, i, hiB, hneg⟩ := exists_marginalReturn_neg_of_lt hlt
  exact one_le_of_isWeaklyDRSupermodular_of_marginalReturn_neg hG hiB hneg

/-- A set function `F : Finset V → ℝ` is `(1, 1)`-weakly DR-modular iff it is an additive
modular set function `F S = c + ∑ i ∈ S, w i` (`preliminaries.tex:11, 26`). -/
theorem isWeaklyDRModular_one_one_iff_eq_add_finsetSum {F : Finset V → ℝ} :
    IsWeaklyDRModular F 1 1 ↔
      ∃ (c : ℝ) (w : V → ℝ), ∀ S : Finset V, F S = c + ∑ i ∈ S, w i := by
  constructor
  · intro h
    refine ⟨F ∅, fun i ↦ marginalReturn F i ∅, fun S ↦ ?_⟩
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hmarg : marginalReturn F a ∅ = marginalReturn F a s :=
        isWeaklyDRModular_one_one_iff_modular.mp h (Finset.empty_subset s) ha
      rw [Finset.sum_insert ha, marginalReturn_def]
      rw [marginalReturn_def, marginalReturn_def] at hmarg
      linarith
  · rintro ⟨c, w, hF⟩
    rw [isWeaklyDRModular_one_one_iff_modular]
    intro A B i hAB hiB
    have hiA : i ∉ A := fun h ↦ hiB (hAB h)
    rw [marginalReturn_def, marginalReturn_def, hF (insert i A), hF A, hF (insert i B), hF B,
      Finset.sum_insert hiA, Finset.sum_insert hiB]
    ring

/-- Weak DR-modularity implies weak modularity (`preliminaries.tex:45, 47-52`, Figure 1):
for any disjoint `L, S`, `α * F(S | L) ≤ ∑ x ∈ S, F(x | L)` and
`β * ∑ x ∈ S, F(x | L) ≤ F(S | L)`. -/
theorem weaklyModular_of_isWeaklyDRModular {F : Finset V → ℝ} {α β : ℝ}
    (hF : IsWeaklyDRModular F α β) {L S : Finset V} (hLS : Disjoint L S) :
    α * contractSetFn F L S ≤ ∑ x ∈ S, marginalReturn F x L ∧
      β * ∑ x ∈ S, marginalReturn F x L ≤ contractSetFn F L S :=
  ⟨mul_contractSetFn_le_sum_marginalReturn_of_isWeaklyDRSubmodular hF.submodular hLS,
   mul_sum_marginalReturn_le_contractSetFn_of_isWeaklyDRSupermodular hF.supermodular hLS⟩

section FintypeFacts

variable [Fintype V]

/-- Every monotone `α`-weakly DR-submodular function with `α ≤ 1` has submodularity ratio at
least `α` (`preliminaries.tex:45, 47-52`, Figure 1). -/
theorem le_submodularityRatio_of_isWeaklyDRSubmodular {F : Finset V → ℝ} {α : ℝ}
    (hF : IsWeaklyDRSubmodular F α) (hFmono : Monotone F) (hα1 : α ≤ 1)
    (U : Finset V) (k : ℕ) : α ≤ submodularityRatio F U k := by
  refine le_submodularityRatio_of_le_one hα1 fun L S _ _ hLS hne0 ↦ ?_
  have hpos : 0 < contractSetFn F L S := by
    refine lt_of_le_of_ne ?_ (Ne.symm hne0)
    rw [contractSetFn_def]
    exact sub_nonneg.mpr (hFmono Finset.subset_union_right)
  exact (le_div_iff₀ hpos).mpr
    (mul_contractSetFn_le_sum_marginalReturn_of_isWeaklyDRSubmodular hF hLS)

theorem isWeaklyDRSubmodular_iff_on_univ {F : Finset V → ℝ} {α : ℝ} :
    IsWeaklyDRSubmodular F α ↔ IsWeaklyDRSubmodularOn F α Finset.univ := by
  refine ⟨fun h ↦ h.on_finset Finset.univ, fun h ↦ ⟨h.1, fun A B i hAB hiB ↦ ?_⟩⟩
  exact h.2 hAB (Finset.subset_univ B) (Finset.mem_univ i) hiB

theorem isWeaklyDRSupermodular_iff_on_univ {G : Finset V → ℝ} {β : ℝ} :
    IsWeaklyDRSupermodular G β ↔ IsWeaklyDRSupermodularOn G β Finset.univ := by
  refine ⟨fun h ↦ h.on_finset Finset.univ, fun h ↦ ⟨h.1, fun A B i hAB hiB ↦ ?_⟩⟩
  exact h.2 hAB (Finset.subset_univ B) (Finset.mem_univ i) hiB

theorem isWeaklyDRModular_iff_on_univ {F : Finset V → ℝ} {α β : ℝ} :
    IsWeaklyDRModular F α β ↔ IsWeaklyDRModularOn F α β Finset.univ := by
  rw [isWeaklyDRModular_def, isWeaklyDRModularOn_def,
    isWeaklyDRSubmodular_iff_on_univ, isWeaklyDRSupermodular_iff_on_univ]

private lemma insert_compl_eq_sdiff {S : Finset V} {i : V} (hi : i ∉ S) :
    insert i (insert i S)ᶜ = Sᶜ := by
  ext x
  by_cases hxi : x = i
  · subst hxi; simp [hi]
  · simp [hxi]

private lemma marginalReturn_compl {F : Finset V → ℝ} {S : Finset V} {i : V} (hi : i ∉ S) :
    marginalReturn (fun T ↦ F Tᶜ) i S = -marginalReturn F i (insert i S)ᶜ := by
  rw [marginalReturn_def, marginalReturn_def, insert_compl_eq_sdiff hi]
  ring

/-- Complementing the input set flips a non-increasing function to a non-decreasing one. -/
theorem monotone_comp_compl_of_antitone {F : Finset V → ℝ} (hF : Antitone F) :
    Monotone (fun S : Finset V ↦ F Sᶜ) :=
  fun _ _ hAB ↦ hF (Finset.compl_subset_compl.mpr hAB)

/-- If `F` is `α`-weakly DR-submodular, then `S ↦ F Sᶜ` is `α⁻¹`-weakly DR-submodular. -/
theorem isWeaklyDRSubmodular_comp_compl {F : Finset V → ℝ} {α : ℝ}
    (hF : IsWeaklyDRSubmodular F α) :
    IsWeaklyDRSubmodular (fun S ↦ F Sᶜ) α⁻¹ := by
  refine ⟨inv_pos.mpr hF.pos, fun A B i hAB hiB ↦ ?_⟩
  have hiA : i ∉ A := fun h ↦ hiB (hAB h)
  rw [marginalReturn_compl hiA, marginalReturn_compl hiB]
  have hsub : (insert i B)ᶜ ⊆ (insert i A)ᶜ :=
    Finset.compl_subset_compl.mpr (Finset.insert_subset_insert i hAB)
  have hnotmem : i ∉ (insert i A)ᶜ := by simp
  have h1 := hF.apply hsub hnotmem
  rw [mul_neg, neg_le_neg_iff]
  exact (le_inv_mul_iff₀ hF.pos).mpr h1

/-- If `G` is `β`-weakly DR-supermodular, then `S ↦ G Sᶜ` is `β⁻¹`-weakly DR-supermodular. -/
theorem isWeaklyDRSupermodular_comp_compl {G : Finset V → ℝ} {β : ℝ}
    (hG : IsWeaklyDRSupermodular G β) :
    IsWeaklyDRSupermodular (fun S ↦ G Sᶜ) β⁻¹ := by
  rw [isWeaklyDRSupermodular_iff_neg]
  have hneg : IsWeaklyDRSubmodular (fun S ↦ -G S) β⁻¹ := isWeaklyDRSupermodular_iff_neg.mp hG
  simpa only [inv_inv] using isWeaklyDRSubmodular_comp_compl hneg

end FintypeFacts

end WeakDRDefs

section LovaszAndGreedyHelpers

variable {V : Type*}

/-- `lovaszExtension` distributes over pointwise subtraction of set functions. -/
theorem lovaszExtension_sub_left [Fintype V] (F G : Finset V → ℝ) (s : V → ℝ) :
    lovaszExtension (fun S ↦ F S - G S) s = lovaszExtension F s - lovaszExtension G s := by
  classical
  have hadd : (fun S ↦ F S - G S) = fun S ↦ F S + (-G S) := by ext S; ring
  have hneg : lovaszExtension (fun S ↦ -G S) s = -lovaszExtension G s := by
    simp only [lovaszExtension_def, greedyVec_apply, marginalReturn_neg, mul_neg,
      Finset.sum_neg_distrib]
  rw [hadd, lovaszExtension_add_left, hneg, sub_eq_add_neg]

/-- `lovaszExtension` commutes with pointwise negation of set functions. -/
theorem lovaszExtension_neg_left [Fintype V] (G : Finset V → ℝ) (s : V → ℝ) :
    lovaszExtension (fun S ↦ -G S) s = -lovaszExtension G s := by
  classical
  simp only [lovaszExtension_def, greedyVec_apply, marginalReturn_neg, mul_neg,
    Finset.sum_neg_distrib]

/-- Expansion of `lovaszExtension F s` as a convex-like combination of superlevel-set values along
a nonincreasing permutation `σ : Fin (m + 1) ≃ V` when `F ∅ = 0`. -/
theorem lovaszExtension_eq_sum_chainPrefix [Fintype V] {m : ℕ} {F : Finset V → ℝ}
    (h0 : F ∅ = 0) {s : V → ℝ} {σ : Fin (m + 1) ≃ V} (hσ : Antitone (s ∘ σ)) :
    lovaszExtension F s =
      (∑ j : Fin m, (s (σ j.castSucc) - s (σ j.succ)) * F (chainPrefix σ j.castSucc.succ)) +
        s (σ (Fin.last m)) * F Finset.univ := by
  classical
  rw [lovaszExtension_eq_sum_greedyVec F hσ,
    sum_mul_eq_sum_sub_mul_chainPrefix σ s (greedyVec F σ)]
  simp_rw [sum_greedyVec_chainPrefix_of_map_empty h0, sum_greedyVec_univ_of_map_empty h0]

private lemma sum_ite_mem_marginalReturn_inter [DecidableEq V] (F : Finset V → ℝ) {n : ℕ}
    (σ : Fin n ≃ V) (A : Finset V) (k : Fin (n + 1)) :
    (∑ i : Fin n with i.val < k.val,
        if σ i ∈ A then marginalReturn F (σ i) (A ∩ chainPrefix σ i.castSucc) else 0) =
      F (A ∩ chainPrefix σ k) - F ∅ := by
  induction k using Fin.induction with
  | zero =>
    simp only [Fin.val_zero, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty,
      chainPrefix_zero, Finset.inter_empty, sub_self]
  | succ j ih =>
    have hsplit : (Finset.univ.filter (fun i : Fin n ↦ i.val < (j.succ).val)) =
        insert j (Finset.univ.filter (fun i : Fin n ↦ i.val < (j.castSucc).val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
      constructor
      · intro hi
        rcases Nat.lt_or_eq_of_le hi with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · exact le_rfl
        · exact hlt.le
    have hj_not : j ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < (j.castSucc).val) := by
      simp [Fin.val_castSucc]
    rw [hsplit, Finset.sum_insert hj_not, ih]
    rw [chainPrefix_succ]
    by_cases hjA : σ j ∈ A
    · have hinter : A ∩ insert (σ j) (chainPrefix σ j.castSucc) =
          insert (σ j) (A ∩ chainPrefix σ j.castSucc) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hxA, rfl | hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxA, hx⟩
        · rintro (rfl | ⟨hxA, hx⟩)
          · exact ⟨hjA, Or.inl rfl⟩
          · exact ⟨hxA, Or.inr hx⟩
      simp only [hjA, ↓reduceIte, marginalReturn_def, hinter]
      ring
    · have hinter : A ∩ insert (σ j) (chainPrefix σ j.castSucc) = A ∩ chainPrefix σ j.castSucc := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hxA, rfl | hx⟩
          · exact False.elim (hjA hxA)
          · exact ⟨hxA, hx⟩
        · rintro ⟨hxA, hx⟩
          exact ⟨hxA, Or.inr hx⟩
      simp only [hjA, ↓reduceIte, hinter, zero_add]

/-- For an `α`-weakly DR-submodular function `F`, the greedy vector modular sum on `A` satisfies
`α * ∑ e ∈ A, greedyVec F σ e ≤ F A - F ∅`. -/
theorem mul_sum_greedyVec_le_of_isWeaklyDRSubmodular [DecidableEq V] {F : Finset V → ℝ} {α : ℝ}
    (hF : IsWeaklyDRSubmodular F α) {n : ℕ} (σ : Fin n ≃ V) (A : Finset V) :
    α * ∑ e ∈ A, greedyVec F σ e ≤ F A - F ∅ := by
  have hsum_eq : ∑ e ∈ A, greedyVec F σ e =
      ∑ i : Fin n, if σ i ∈ A then greedyVec F σ (σ i) else 0 := by
    let _ : Fintype V := Fintype.ofEquiv (Fin n) σ
    rw [← Fintype.sum_equiv σ.symm (fun e ↦ if e ∈ A then greedyVec F σ e else 0)
      (fun i ↦ if σ i ∈ A then greedyVec F σ (σ i) else 0) (fun e ↦ by simp)]
    simp
  have htel := sum_ite_mem_marginalReturn_inter F σ A (Fin.last n)
  have hfilter : Finset.univ.filter (fun i : Fin n ↦ i.val < (Fin.last n).val) = Finset.univ := by
    ext i
    simp [Fin.val_last]
  have hchain_last : A ∩ chainPrefix σ (Fin.last n) = A := by
    ext e
    simp only [Finset.mem_inter, mem_chainPrefix_iff, Fin.val_last, and_iff_left_iff_imp]
    intro _
    exact (σ.symm e).isLt
  rw [hfilter, hchain_last] at htel
  rw [hsum_eq, Finset.mul_sum, ← htel]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : σ i ∈ A
  · simp only [hi, ↓reduceIte, greedyVec_sigma_eq_marginalReturn]
    exact hF.apply Finset.inter_subset_right (notMem_chainPrefix_castSucc σ i)
  · simp [hi]

/-- Equivalent inverse form of `mul_sum_greedyVec_le_of_isWeaklyDRSubmodular`. -/
theorem sum_greedyVec_le_inv_mul_of_isWeaklyDRSubmodular [DecidableEq V] {F : Finset V → ℝ}
    {α : ℝ} (hF : IsWeaklyDRSubmodular F α) {n : ℕ} (σ : Fin n ≃ V) (A : Finset V) :
    ∑ e ∈ A, greedyVec F σ e ≤ α⁻¹ * (F A - F ∅) :=
  (le_inv_mul_iff₀ hF.pos).mpr (by simpa [mul_comm] using
    mul_sum_greedyVec_le_of_isWeaklyDRSubmodular hF σ A)

/-- For a `β`-weakly DR-supermodular function `G`, the greedy vector modular sum on `A` satisfies
`β * (G A - G ∅) ≤ ∑ e ∈ A, greedyVec G σ e`. -/
theorem mul_sub_le_sum_greedyVec_of_isWeaklyDRSupermodular [DecidableEq V] {G : Finset V → ℝ}
    {β : ℝ} (hG : IsWeaklyDRSupermodular G β) {n : ℕ} (σ : Fin n ≃ V) (A : Finset V) :
    β * (G A - G ∅) ≤ ∑ e ∈ A, greedyVec G σ e := by
  have hneg := mul_sum_greedyVec_le_of_isWeaklyDRSubmodular
    (isWeaklyDRSupermodular_iff_neg.mp hG) σ A
  have hsum_neg : ∑ e ∈ A, greedyVec (fun S ↦ -G S) σ e = -∑ e ∈ A, greedyVec G σ e := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [greedyVec_apply]
  rw [hsum_neg] at hneg
  have h1 : β⁻¹ * -(∑ e ∈ A, greedyVec G σ e) ≤ -(G A - G ∅) := by
    calc β⁻¹ * -(∑ e ∈ A, greedyVec G σ e) ≤ -G A - -G ∅ := hneg
      _ = -(G A - G ∅) := by ring
  have h2 : G A - G ∅ ≤ β⁻¹ * ∑ e ∈ A, greedyVec G σ e := by linarith
  exact (le_inv_mul_iff₀ hG.pos).mp h2

end LovaszAndGreedyHelpers

end Papers.arxiv_1905_12145
