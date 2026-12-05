module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_1906_11166.Chains
public import Papers.arxiv_1906_11166.PolynomialFunctors

import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic

/-!
# Worrell's Terminal Coalgebra Theorem (`ν F = F^{ω+ω} 1`), Remark 3.10, and Lemma 3.11(2)

Formalization of Remark 3.8 (`\label{R:W}`, Worrell's theorem), Remark 3.9, Remark 3.10, Lemma
3.11(2), and Example 3.3(1) of `arXiv:1906.11166`
("On Free Completely Iterative Algebras" by Jiří Adámek).

## Main definitions

* `Papers.arxiv_1906_11166.stepOmega`: the connecting morphism `t_{ω+1, ω} : F(F^ω 1) ⟶ F^ω 1`.
* `Papers.arxiv_1906_11166.postOmegaChain`, `terminalCoalgCarrier`, `termEmbed`:
  the post-`ω` chain `F^{ω+n} 1`, its limit `ν F = F^{ω+ω} 1`, and `t_{ω+ω, ω} : ν F ⟶ F^ω 1`.
* `Papers.arxiv_1906_11166.terminalCoalg`: the terminal coalgebra `(ν F, τ)`.
* `Papers.arxiv_1906_11166.initToTerm`: the canonical algebra homomorphism `m : μ F ⟶ ν F`.
* `Papers.arxiv_1906_11166.kHat`: the coalgebra homomorphism `k̂ = ε̂_{ω+ω} : ν H ⟶ ν F`.
* `Papers.arxiv_1906_11166.polyToOmegaOrderIso`: order isomorphism `ν H_Σ ≃o H_Σ^ω 1`.

## Main results

* `Papers.arxiv_1906_11166.finitary_exists_finset`, `setFunctor_binary_inter`,
  `finitary_preserves_nonempty_iInter`: finite-support and nonempty-intersection preservation for
  finitary set endofunctors.
* `Papers.arxiv_1906_11166.stepOmega_injective`: `t_{ω+1, ω}` is injective (Worrell).
* `Papers.arxiv_1906_11166.isTerminal_terminalCoalg`: Worrell's theorem (`ν F = F^{ω+ω} 1`).
* `Papers.arxiv_1906_11166.isIso_termEmbed_of_bicontinuous`: `ν F ≅ F^ω 1` when `F` preserves
  `ωᵒᵖ`-limits.
* `Papers.arxiv_1906_11166.initToTerm_injective`: Remark 3.10 (`m : μ F ⟶ ν F` is injective).
* `Papers.arxiv_1906_11166.initToTerm_comp_kHat`: Lemma 3.11(2) (`k̂ ∘ m' = m ∘ ε̃_ω`).
-/

public section

namespace Papers.arxiv_1906_11166

open CategoryTheory Limits TypeCat Opposite

universe u

/-! ## The connecting morphism `t_{ω+1, ω} : F(F^ω 1) ⟶ F^ω 1` -/

/-- The cone with vertex `F(F^ω 1)` over `terminalOmegaChain F`. -/
noncomputable abbrev stepOmegaCone (F : Type u ⥤ Type u) : Cone (terminalOmegaChain F) :=
  mkOpSeqCone (F.obj (terminalOmegaLimit F))
    (fun n ↦
      match n with
      | 0 => toUnit (F.obj (terminalOmegaLimit F))
      | k + 1 => F.map (termProj F k))
    (fun n ↦ by
      cases n with
      | zero => exact toUnit_eq _ _
      | succ k =>
        change F.map (termProj F (k + 1)) ≫ F.map (iterCoStep F (toUnit (F.obj PUnit)) k) =
          F.map (termProj F k)
        rw [← F.map_comp, termProj_step])

/-- Connecting morphism `t_{ω+1, ω} : F(F^ω 1) ⟶ F^ω 1` (Notation 3.5 / Remark 3.8). -/
noncomputable def stepOmega (F : Type u ⥤ Type u) :
    F.obj (terminalOmegaLimit F) ⟶ terminalOmegaLimit F :=
  limit.lift (terminalOmegaChain F) (stepOmegaCone F)

theorem stepOmega_comp_termProj_zero (F : Type u ⥤ Type u) :
    stepOmega F ≫ termProj F 0 = toUnit (F.obj (terminalOmegaLimit F)) :=
  toUnit_eq _ _

theorem stepOmega_comp_termProj_succ (F : Type u ⥤ Type u) (n : ℕ) :
    stepOmega F ≫ termProj F (n + 1) = F.map (termProj F n) :=
  limit.lift_π (stepOmegaCone F) (op (n + 1))

theorem map_comp_stepOmega_comp_termProj_succ (F : Type u ⥤ Type u) {X : Type u}
    (f : X ⟶ terminalOmegaLimit F) (n : ℕ) :
    F.map f ≫ stepOmega F ≫ termProj F (n + 1) = F.map (f ≫ termProj F n) := by
  have h1 : F.map f ≫ stepOmega F ≫ termProj F (n + 1) = F.map f ≫ F.map (termProj F n) :=
    congrArg (F.map f ≫ ·) (stepOmega_comp_termProj_succ F n)
  exact h1.trans (F.map_comp f (termProj F n)).symm

/-! ## Finite-support and nonempty-intersection preservation for finitary set functors -/

/-- The filtered diagram of finite subsets of a type `X`. -/
@[expose]
def finsetDiagram (X : Type u) : Finset X ⥤ Type u where
  obj S := (S : Set X)
  map f := ↾fun x ↦ ⟨x.1, leOfHom f x.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical cocone from `finsetDiagram X` to `X`. -/
abbrev finsetCocone (X : Type u) : Cocone (finsetDiagram X) where
  pt := X
  ι :=
    { app := fun _ ↦ ↾Subtype.val
      naturality := fun {_ _} _ ↦ rfl }

/-- Every set `X` is the filtered colimit of its finite subsets. -/
def isColimitFinsetCocone (X : Type u) : IsColimit (finsetCocone X) where
  desc s := ↾fun x ↦ s.ι.app {x} ⟨x, Finset.mem_singleton_self x⟩
  fac s S := by
    apply ConcreteCategory.ext_apply
    intro ⟨x, hx⟩
    have hsub : ({x} : Finset X) ≤ S := Finset.singleton_subset_iff.mpr hx
    have hw := ConcreteCategory.congr_hom (s.w (homOfLE hsub)) ⟨x, Finset.mem_singleton_self x⟩
    exact hw.symm
  uniq s m hm := by
    apply ConcreteCategory.ext_apply
    intro x
    have := ConcreteCategory.congr_hom (hm {x}) ⟨x, Finset.mem_singleton_self x⟩
    exact this

private lemma isFiltered_finset (X : Type u) : IsFiltered (Finset X) := by
  classical
  exact
    { cocone_objs := fun S T ↦
        ⟨S ∪ T, homOfLE Finset.subset_union_left, homOfLE Finset.subset_union_right, trivial⟩
      cocone_maps := fun _ T _ _ ↦ ⟨T, 𝟙 T, Subsingleton.elim _ _⟩
      nonempty := ⟨∅⟩ }

/-- Every element of `F X` (for finitary `F`) comes from `F S` for some finite `S : Finset X`. -/
theorem finitary_exists_finset (F : Type u ⥤ Type u) [PreservesFilteredColimits F] {X : Type u}
    (x : F.obj X) :
    ∃ (S : Finset X) (y : F.obj (S : Set X)), F.map (↾Subtype.val) y = x := by
  have : IsFiltered (Finset X) := isFiltered_finset X
  have : PreservesFilteredColimitsOfSize.{0, u} F :=
    preservesFilteredColimitsOfSize_of_univLE.{u, u, 0, u} F
  have hc : IsColimit (F.mapCocone (finsetCocone X)) :=
    isColimitOfPreserves F (isColimitFinsetCocone X)
  exact Types.jointly_surjective_of_isColimit hc x

/-- Any two elements of `F X` (for finitary `F`) come from a common finite subset `S : Finset X`. -/
theorem finitary_exists_finset₂ (F : Type u ⥤ Type u) [PreservesFilteredColimits F] {X : Type u}
    (x₁ x₂ : F.obj X) :
    ∃ (S : Finset X) (y₁ y₂ : F.obj (S : Set X)),
      F.map (↾Subtype.val) y₁ = x₁ ∧ F.map (↾Subtype.val) y₂ = x₂ := by
  classical
  obtain ⟨S₁, z₁, hz₁⟩ := finitary_exists_finset F x₁
  obtain ⟨S₂, z₂, hz₂⟩ := finitary_exists_finset F x₂
  let i₁ : ((S₁ : Set X) : Type u) ⟶ ((S₁ ∪ S₂ : Finset X) : Set X) :=
    ↾fun a ↦ ⟨a.1, Finset.mem_union_left S₂ a.2⟩
  let i₂ : ((S₂ : Set X) : Type u) ⟶ ((S₁ ∪ S₂ : Finset X) : Set X) :=
    ↾fun a ↦ ⟨a.1, Finset.mem_union_right S₁ a.2⟩
  refine ⟨S₁ ∪ S₂, F.map i₁ z₁, F.map i₂ z₂, ?_, ?_⟩
  · have hc : i₁ ≫ (↾Subtype.val : (((S₁ ∪ S₂ : Finset X) : Set X) : Type u) ⟶ X) =
        ↾Subtype.val := rfl
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hc, hz₁]
  · have hc : i₂ ≫ (↾Subtype.val : (((S₁ ∪ S₂ : Finset X) : Set X) : Type u) ⟶ X) =
        ↾Subtype.val := rfl
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hc, hz₂]

/-- Every set functor preserves injective maps with nonempty domain. -/
theorem setFunctor_map_injective (F : Type u ⥤ Type u) {X Y : Type u} (f : X ⟶ Y)
    (hf : Function.Injective f) (hne : Nonempty X) : Function.Injective (F.map f) := by
  classical
  obtain ⟨x₀⟩ := hne
  let r : Y ⟶ X := ↾fun y ↦ if h : ∃ x, f x = y then Classical.choose h else x₀
  have hrf : f ≫ r = 𝟙 X := by
    ext x
    change (if h : ∃ x', f x' = f x then Classical.choose h else x₀) = x
    have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
    rw [dite_eq_left hex]
    exact hf (Classical.choose_spec hex)
  intro u v huv
  have h := congrArg (F.map r) huv
  have h' : F.map (f ≫ r) u = F.map (f ≫ r) v := by
    simpa only [F.map_comp, ConcreteCategory.comp_apply] using h
  rw [hrf, F.map_id] at h'
  exact h'

/-- Trnková's lemma: every set endofunctor preserves nonempty binary intersections. -/
theorem setFunctor_binary_inter (F : Type u ⥤ Type u) {X : Type u} (A B : Set X)
    (hne : (A ∩ B).Nonempty) {a : F.obj A} {b : F.obj B}
    (hab : F.map (↾Subtype.val : (A : Type u) ⟶ X) a =
      F.map (↾Subtype.val : (B : Type u) ⟶ X) b) :
    ∃ c : F.obj ↥(A ∩ B),
      F.map (↾fun z : ↥(A ∩ B) ↦ (⟨z.1, z.2.1⟩ : A)) c = a ∧
      F.map (↾fun z : ↥(A ∩ B) ↦ (⟨z.1, z.2.2⟩ : B)) c = b := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  let iA : (A : Type u) ⟶ X := ↾Subtype.val
  let iB : (B : Type u) ⟶ X := ↾Subtype.val
  let jA : (↥(A ∩ B) : Type u) ⟶ A := ↾fun z ↦ ⟨z.1, z.2.1⟩
  let jB : (↥(A ∩ B) : Type u) ⟶ B := ↾fun z ↦ ⟨z.1, z.2.2⟩
  let r : X ⟶ A := ↾fun x ↦ if hx : x ∈ A then ⟨x, hx⟩ else ⟨z₀, hz₀.1⟩
  let q : (B : Type u) ⟶ ↥(A ∩ B) :=
    ↾fun y ↦ if hy : y.1 ∈ A then ⟨y.1, hy, y.2⟩ else ⟨z₀, hz₀⟩
  have hriA : iA ≫ r = 𝟙 (A : Type u) := by
    apply ConcreteCategory.ext_apply
    intro ⟨x, hx⟩
    change (if h : x ∈ A then (⟨x, h⟩ : A) else ⟨z₀, hz₀.1⟩) = ⟨x, hx⟩
    rw [dite_eq_left hx]
  have hriB : iB ≫ r = q ≫ jA := by
    apply ConcreteCategory.ext_apply
    intro ⟨x, hx⟩
    change (if h : x ∈ A then (⟨x, h⟩ : A) else ⟨z₀, hz₀.1⟩) =
      jA (if h : x ∈ A then (⟨x, h, hx⟩ : ↥(A ∩ B)) else ⟨z₀, hz₀⟩)
    by_cases h : x ∈ A
    · rw [dite_eq_left h, dite_eq_left h]; rfl
    · rw [dite_eq_right h, dite_eq_right h]; rfl
  let c : F.obj ↥(A ∩ B) := F.map q b
  have hcA : F.map jA c = a := by
    calc F.map jA c = F.map (q ≫ jA) b := by
          rw [F.map_comp, ConcreteCategory.comp_apply]
      _ = F.map (iB ≫ r) b := by rw [← hriB]
      _ = F.map r (F.map iB b) := by rw [F.map_comp, ConcreteCategory.comp_apply]
      _ = F.map r (F.map iA a) := by rw [hab]
      _ = F.map (iA ≫ r) a := by rw [F.map_comp, ConcreteCategory.comp_apply]
      _ = a := by rw [hriA, F.map_id]; rfl
  have hcB : F.map jB c = b := by
    have hinj : Function.Injective (F.map iB) :=
      setFunctor_map_injective F iB Subtype.val_injective ⟨⟨z₀, hz₀.2⟩⟩
    apply hinj
    have hsq : jB ≫ iB = jA ≫ iA := rfl
    calc F.map iB (F.map jB c) = F.map (jB ≫ iB) c := by
          rw [F.map_comp, ConcreteCategory.comp_apply]
      _ = F.map (jA ≫ iA) c := by rw [hsq]
      _ = F.map iA (F.map jA c) := by rw [F.map_comp, ConcreteCategory.comp_apply]
      _ = F.map iA a := by rw [hcA]
      _ = F.map iB b := hab
  exact ⟨c, hcA, hcB⟩

/-- Every finitary set endofunctor preserves arbitrary nonempty intersections (Worrell [W]). -/
theorem finitary_preserves_nonempty_iInter (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    {I : Type*} {X : Type u} (A : I → Set X) (hne : (⋂ i, A i).Nonempty)
    {x : F.obj X} (hx : ∀ i, ∃ y : F.obj (A i), F.map (↾Subtype.val) y = x) :
    ∃ z : F.obj ↥(⋂ i, A i), F.map (↾Subtype.val) z = x := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨S₀, y₀, hy₀⟩ := finitary_exists_finset F x
  let S : Finset X := insert z₀ S₀
  let incS : ((S₀ : Set X) : Type u) ⟶ (S : Set X) :=
    ↾fun a ↦ ⟨a.1, Finset.mem_insert_of_mem a.2⟩
  let yS : F.obj (S : Set X) := F.map incS y₀
  have hyS : F.map (↾Subtype.val : ((S : Set X) : Type u) ⟶ X) yS = x := by
    have hc : incS ≫ (↾Subtype.val : ((S : Set X) : Type u) ⟶ X) = ↾Subtype.val := rfl
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hc, hy₀]
  have hz₀S : z₀ ∈ (S : Set X) := Finset.mem_insert_self z₀ S₀
  have hfin : ∀ K : Finset I,
      ∃ w : F.obj ↥((S : Set X) ∩ ⋂ i ∈ K, A i), F.map (↾Subtype.val) w = x := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      let e : ((S : Set X) : Type u) ⟶ ↥((S : Set X) ∩ ⋂ i ∈ (∅ : Finset I), A i) :=
        ↾fun a ↦ ⟨a.1, a.2, by simp⟩
      refine ⟨F.map e yS, ?_⟩
      have hc : e ≫ (↾Subtype.val :
          (↥((S : Set X) ∩ ⋂ i ∈ (∅ : Finset I), A i) : Type u) ⟶ X) = ↾Subtype.val := rfl
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, hc, hyS]
    | @insert j K _ ih =>
      obtain ⟨wK, hwK⟩ := ih
      obtain ⟨yj, hyj⟩ := hx j
      let B : Set X := (S : Set X) ∩ ⋂ i ∈ K, A i
      have hneB : (B ∩ A j).Nonempty := by
        refine ⟨z₀, ⟨hz₀S, ?_⟩, Set.mem_iInter.mp hz₀ j⟩
        simp only [Set.mem_iInter]
        intro i _
        exact Set.mem_iInter.mp hz₀ i
      obtain ⟨c, hcB, _⟩ := setFunctor_binary_inter F B (A j) hneB (hwK.trans hyj.symm)
      let e : (↥(B ∩ A j) : Type u) ⟶ ↥((S : Set X) ∩ ⋂ i ∈ insert j K, A i) :=
        ↾fun a ↦ ⟨a.1, a.2.1.1, by
          simp only [Finset.mem_insert, Set.mem_iInter]
          rintro i (rfl | hi)
          · exact a.2.2
          · exact Set.mem_iInter₂.mp a.2.1.2 i hi⟩
      refine ⟨F.map e c, ?_⟩
      have hc1 : e ≫ (↾Subtype.val :
          (↥((S : Set X) ∩ ⋂ i ∈ insert j K, A i) : Type u) ⟶ X) =
          (↾fun z : ↥(B ∩ A j) ↦ (⟨z.1, z.2.1⟩ : B)) ≫ (↾Subtype.val : (B : Type u) ⟶ X) := rfl
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, hc1, F.map_comp,
        ConcreteCategory.comp_apply, hcB, hwK]
  let bad : Finset X := S.filter (fun a ↦ a ∉ ⋂ i, A i)
  have hpick : ∀ a : X, a ∈ bad → ∃ i : I, a ∉ A i := by
    intro a ha
    have hnot : a ∉ ⋂ i, A i := (Finset.mem_filter.mp ha).2
    simpa only [Set.mem_iInter, not_forall] using hnot
  let K : Finset I := bad.attach.image (fun a ↦ Classical.choose (hpick a.1 a.2))
  obtain ⟨w, hw⟩ := hfin K
  have hsub : (S : Set X) ∩ ⋂ i ∈ K, A i ⊆ ⋂ i, A i := by
    intro a ⟨haS, haK⟩
    by_contra hnot
    have habad : a ∈ bad := Finset.mem_filter.mpr ⟨haS, hnot⟩
    let j : I := Classical.choose (hpick a habad)
    have hjK : j ∈ K := Finset.mem_image.mpr ⟨⟨a, habad⟩, Finset.mem_attach _ _, rfl⟩
    have haj : a ∈ A j := Set.mem_iInter₂.mp haK j hjK
    exact Classical.choose_spec (hpick a habad) haj
  let inc : (↥((S : Set X) ∩ ⋂ i ∈ K, A i) : Type u) ⟶ ↥(⋂ i, A i) :=
    ↾fun a ↦ ⟨a.1, hsub a.2⟩
  refine ⟨F.map inc w, ?_⟩
  have hc : inc ≫ (↾Subtype.val : (↥(⋂ i, A i) : Type u) ⟶ X) = ↾Subtype.val := rfl
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, hc, hw]

/-! ## Worrell's Theorem (`ν F = F^{ω+ω} 1`, Remark 3.8) -/

/-- Worrell's injectivity lemma: for every finitary set functor `F`,
`t_{ω+1, ω} : F(F^ω 1) ⟶ F^ω 1` is injective. -/
theorem stepOmega_injective (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    Function.Injective (stepOmega F) := by
  classical
  intro u₁ u₂ hu
  obtain ⟨S₀, v₁, v₂, hv₁, hv₂⟩ := finitary_exists_finset₂ F u₁ u₂
  let w₀ : terminalOmegaLimit F := stepOmega F u₁
  let S : Finset (terminalOmegaLimit F) := insert w₀ S₀
  let inc : ((S₀ : Set (terminalOmegaLimit F)) : Type u) ⟶ (S : Set (terminalOmegaLimit F)) :=
    ↾fun a ↦ ⟨a.1, Finset.mem_insert_of_mem a.2⟩
  let z₁ : F.obj (S : Set (terminalOmegaLimit F)) := F.map inc v₁
  let z₂ : F.obj (S : Set (terminalOmegaLimit F)) := F.map inc v₂
  have hz₁ : F.map (↾Subtype.val : ((S : Set _) : Type u) ⟶ terminalOmegaLimit F) z₁ = u₁ := by
    have hc : inc ≫ (↾Subtype.val : ((S : Set _) : Type u) ⟶ terminalOmegaLimit F) =
        ↾Subtype.val := rfl
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hc, hv₁]
  have hz₂ : F.map (↾Subtype.val : ((S : Set _) : Type u) ⟶ terminalOmegaLimit F) z₂ = u₂ := by
    have hc : inc ≫ (↾Subtype.val : ((S : Set _) : Type u) ⟶ terminalOmegaLimit F) =
        ↾Subtype.val := rfl
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hc, hv₂]
  have hsep : ∀ p : terminalOmegaLimit F × terminalOmegaLimit F,
      p.1 ≠ p.2 → ∃ n : ℕ, termProj F n p.1 ≠ termProj F n p.2 := by
    intro p hne
    by_contra hall
    push Not at hall
    apply hne
    apply (Types.limitEquivSections (terminalOmegaChain F)).injective
    apply Subtype.ext
    funext k
    exact hall k.unop
  let M : ℕ := (S ×ˢ S).sup (fun p ↦ if h : p.1 ≠ p.2 then Classical.choose (hsep p h) else 0)
  have hinjM : Function.Injective
      ((↾Subtype.val : ((S : Set _) : Type u) ⟶ terminalOmegaLimit F) ≫ termProj F M) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Subtype.ext
    by_contra hne
    have hmem : (a, b) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨ha, hb⟩
    let n := Classical.choose (hsep (a, b) hne)
    have hle : n ≤ M := by
      have hsup := Finset.le_sup (f := fun p : terminalOmegaLimit F × terminalOmegaLimit F ↦
        if h : p.1 ≠ p.2 then Classical.choose (hsep p h) else 0) hmem
      simpa only [dite_eq_left hne] using hsup
    have hw : termProj F M ≫ termChainMap F hle = termProj F n :=
      limit.w (terminalOmegaChain F) (homOfLE hle).op
    have hna : termProj F n a = termChainMap F hle (termProj F M a) :=
      (ConcreteCategory.congr_hom hw a).symm
    have hnb : termProj F n b = termChainMap F hle (termProj F M b) :=
      (ConcreteCategory.congr_hom hw b).symm
    exact Classical.choose_spec (hsep (a, b) hne) (hna.trans ((congrArg _ hab).trans hnb.symm))
  have hFMap : Function.Injective
      (F.map ((↾Subtype.val : ((S : Set _) : Type u) ⟶ terminalOmegaLimit F) ≫ termProj F M)) :=
    setFunctor_map_injective F _ hinjM ⟨⟨w₀, Finset.mem_insert_self w₀ S₀⟩⟩
  have hEqM : F.map (termProj F M) u₁ = F.map (termProj F M) u₂ := by
    have h1 := ConcreteCategory.congr_hom (stepOmega_comp_termProj_succ F M) u₁
    have h2 := ConcreteCategory.congr_hom (stepOmega_comp_termProj_succ F M) u₂
    exact h1.symm.trans ((congrArg (termProj F (M + 1)) hu).trans h2)
  have hzEq : z₁ = z₂ := by
    apply hFMap
    simp only [F.map_comp, ConcreteCategory.comp_apply, hz₁, hz₂, hEqM]
  rw [← hz₁, ← hz₂, hzEq]

/-- The `n`-th object `F^{ω+n} 1 = F^n (F^ω 1)` of the post-`ω` terminal chain. -/
noncomputable abbrev postOmegaObj (F : Type u ⥤ Type u) (n : ℕ) : Type u :=
  iterObj F n (terminalOmegaLimit F)

/-- The `n`-th step morphism `t_{ω+n+1, ω+n} = F^n t_{ω+1, ω} : F^{ω+n+1} 1 ⟶ F^{ω+n} 1`. -/
noncomputable abbrev postOmegaStep (F : Type u ⥤ Type u) (n : ℕ) :
    postOmegaObj F (n + 1) ⟶ postOmegaObj F n :=
  iterCoStep F (stepOmega F) n

/-- The post-`ω` terminal chain `F^ω 1 ← F^{ω+1} 1 ← F^{ω+2} 1 ← ⋯`. -/
noncomputable abbrev postOmegaChain (F : Type u ⥤ Type u) : ℕᵒᵖ ⥤ Type u :=
  opSeqFunctor (postOmegaObj F) (postOmegaStep F)

/-- Transition map `F^{ω+n} 1 ⟶ F^{ω+m} 1` (for `m ≤ n`) in `postOmegaChain F`. -/
noncomputable abbrev postOmegaChainMap (F : Type u ⥤ Type u) {n m : ℕ} (h : m ≤ n) :
    postOmegaObj F n ⟶ postOmegaObj F m :=
  opSeqMap (postOmegaObj F) (postOmegaStep F) h

/-- The carrier `ν F = F^{ω+ω} 1` of the terminal coalgebra (Remark 3.8). -/
noncomputable abbrev terminalCoalgCarrier (F : Type u ⥤ Type u) : Type u :=
  limit (postOmegaChain F)

/-- The `n`-th projection `t_{ω+ω, ω+n} : F^{ω+ω} 1 ⟶ F^{ω+n} 1`. -/
noncomputable abbrev postOmegaProj (F : Type u ⥤ Type u) (n : ℕ) :
    terminalCoalgCarrier F ⟶ postOmegaObj F n :=
  limit.π (postOmegaChain F) (op n)

/-- The canonical embedding `t_{ω+ω, ω} : ν F = F^{ω+ω} 1 ⟶ F^ω 1` (Remark 3.8). -/
noncomputable abbrev termEmbed (F : Type u ⥤ Type u) :
    terminalCoalgCarrier F ⟶ terminalOmegaLimit F :=
  postOmegaProj F 0

theorem postOmegaProj_step (F : Type u ⥤ Type u) (n : ℕ) :
    postOmegaProj F (n + 1) ≫ postOmegaStep F n = postOmegaProj F n := by
  have hw := limit.w (postOmegaChain F) (homOfLE (Nat.le_succ n)).op
  change postOmegaProj F (n + 1) ≫ postOmegaChainMap F (Nat.le_succ n) = postOmegaProj F n at hw
  rwa [postOmegaChainMap, opSeqMap_succ] at hw

/-- Every connecting morphism `t_{ω+n+1, ω+n}` in the post-`ω` chain is injective. -/
theorem postOmegaStep_injective (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    ∀ n : ℕ, Function.Injective (postOmegaStep F n)
  | 0 => stepOmega_injective F
  | n + 1 => by
    by_cases hne : Nonempty (postOmegaObj F (n + 1))
    · exact setFunctor_map_injective F (postOmegaStep F n) (postOmegaStep_injective F n) hne
    · rw [not_nonempty_iff] at hne
      intro u _ _
      exact hne.elim (postOmegaStep F (n + 1) u)

/-- Every transition morphism `t_{ω+n, ω+m}` in the post-`ω` chain is injective. -/
theorem postOmegaChainMap_injective (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    {n m : ℕ} (h : m ≤ n) : Function.Injective (postOmegaChainMap F h) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp h
    rw [postOmegaChainMap, opSeqMap_refl]
    exact Function.injective_id
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [postOmegaChainMap, opSeqMap_refl]
      exact Function.injective_id
    · have hmn : m ≤ n := Nat.le_of_lt_succ hlt
      rw [postOmegaChainMap, opSeqMap_step _ _ hmn]
      exact (ih hmn).comp (postOmegaStep_injective F n)

/-- The embedding `t_{ω+ω, ω} : ν F ⟶ F^ω 1` is injective (Remark 3.8). -/
theorem termEmbed_injective (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    Function.Injective (termEmbed F) := by
  intro x y hxy
  apply (Types.limitEquivSections (postOmegaChain F)).injective
  apply Subtype.ext
  funext k
  cases k with | op n =>
  change postOmegaProj F n x = postOmegaProj F n y
  have hw : postOmegaProj F n ≫ postOmegaChainMap F (Nat.zero_le n) = termEmbed F :=
    limit.w (postOmegaChain F) (homOfLE (Nat.zero_le n)).op
  apply postOmegaChainMap_injective F (Nat.zero_le n)
  have hx := ConcreteCategory.congr_hom hw x
  have hy := ConcreteCategory.congr_hom hw y
  simpa only [ConcreteCategory.comp_apply] using hx.trans (hxy.trans hy.symm)

/-- Cone with vertex `F(F^{ω+ω} 1)` over `postOmegaChain F`. -/
noncomputable abbrev stepOmegaOmegaCone (F : Type u ⥤ Type u) : Cone (postOmegaChain F) :=
  mkOpSeqCone (F.obj (terminalCoalgCarrier F))
    (fun n ↦
      match n with
      | 0 => F.map (termEmbed F) ≫ stepOmega F
      | k + 1 => F.map (postOmegaProj F k))
    (fun n ↦ by
      cases n with
      | zero => rfl
      | succ k =>
        change F.map (postOmegaProj F (k + 1)) ≫ F.map (postOmegaStep F k) =
          F.map (postOmegaProj F k)
        rw [← F.map_comp, postOmegaProj_step])

/-- Connecting morphism `t_{ω+ω+1, ω+ω} : F(F^{ω+ω} 1) ⟶ F^{ω+ω} 1` (inverse of `τ`). -/
noncomputable def stepOmegaOmega (F : Type u ⥤ Type u) :
    F.obj (terminalCoalgCarrier F) ⟶ terminalCoalgCarrier F :=
  limit.lift (postOmegaChain F) (stepOmegaOmegaCone F)

theorem stepOmegaOmega_comp_termEmbed (F : Type u ⥤ Type u) :
    stepOmegaOmega F ≫ termEmbed F = F.map (termEmbed F) ≫ stepOmega F :=
  limit.lift_π (stepOmegaOmegaCone F) (op 0)

theorem stepOmegaOmega_comp_postOmegaProj_succ (F : Type u ⥤ Type u) (n : ℕ) :
    stepOmegaOmega F ≫ postOmegaProj F (n + 1) = F.map (postOmegaProj F n) :=
  limit.lift_π (stepOmegaOmegaCone F) (op (n + 1))

theorem map_comp_stepOmegaOmega_comp_postOmegaProj_succ (F : Type u ⥤ Type u) {X : Type u}
    (f : X ⟶ terminalCoalgCarrier F) (n : ℕ) :
    F.map f ≫ stepOmegaOmega F ≫ postOmegaProj F (n + 1) = F.map (f ≫ postOmegaProj F n) := by
  have h1 : F.map f ≫ stepOmegaOmega F ≫ postOmegaProj F (n + 1) =
      F.map f ≫ F.map (postOmegaProj F n) :=
    congrArg (F.map f ≫ ·) (stepOmegaOmega_comp_postOmegaProj_succ F n)
  exact h1.trans (F.map_comp f (postOmegaProj F n)).symm

theorem stepOmegaOmega_injective (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    Function.Injective (stepOmegaOmega F) := by
  by_cases hne : Nonempty (terminalCoalgCarrier F)
  · have hcomp : Function.Injective (stepOmegaOmega F ≫ termEmbed F) := by
      rw [stepOmegaOmega_comp_termEmbed]
      exact (stepOmega_injective F).comp
        (setFunctor_map_injective F (termEmbed F) (termEmbed_injective F) hne)
    intro u v huv
    exact hcomp (congrArg (termEmbed F) huv)
  · rw [not_nonempty_iff] at hne
    intro u _ _
    exact hne.elim (stepOmegaOmega F u)

/-- Worrell's convergence theorem (`[W]`, Remark 3.8): for every finitary set endofunctor `F`,
`t_{ω+ω+1, ω+ω} : F(F^{ω+ω} 1) ⟶ F^{ω+ω} 1` is bijective. -/
theorem stepOmegaOmega_bijective (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    Function.Bijective (stepOmegaOmega F) := by
  refine ⟨stepOmegaOmega_injective F, fun x ↦ ?_⟩
  let A : ℕ → Set (terminalOmegaLimit F) :=
    fun n ↦ Set.range (postOmegaChainMap F (Nat.zero_le n))
  have hrange : Set.range (termEmbed F) = ⋂ n : ℕ, A n := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      simp only [Set.mem_iInter, A]
      intro n
      refine ⟨postOmegaProj F n w, ?_⟩
      have hw : postOmegaProj F n ≫ postOmegaChainMap F (Nat.zero_le n) = termEmbed F :=
        limit.w (postOmegaChain F) (homOfLE (Nat.zero_le n)).op
      exact ConcreteCategory.congr_hom hw w
    · intro hz
      simp only [Set.mem_iInter, A] at hz
      let y : ∀ n : ℕ, postOmegaObj F n := fun n ↦ Classical.choose (hz n)
      have hy : ∀ n : ℕ, postOmegaChainMap F (Nat.zero_le n) (y n) = z :=
        fun n ↦ Classical.choose_spec (hz n)
      have hsec : (fun k : ℕᵒᵖ ↦ y k.unop) ∈ (postOmegaChain F).sections := by
        intro n m g
        have hle : m.unop ≤ n.unop := leOfHom g.unop
        apply postOmegaChainMap_injective F (Nat.zero_le m.unop)
        change postOmegaChainMap F (Nat.zero_le m.unop) (postOmegaChainMap F hle (y n.unop)) =
          postOmegaChainMap F (Nat.zero_le m.unop) (y m.unop)
        rw [← ConcreteCategory.comp_apply, postOmegaChainMap, postOmegaChainMap, ← opSeqMap_comp]
        exact (hy n.unop).trans (hy m.unop).symm
      let w : terminalCoalgCarrier F :=
        (Types.limitEquivSections (postOmegaChain F)).symm ⟨_, hsec⟩
      refine ⟨w, ?_⟩
      have hw0 : termEmbed F w = y 0 :=
        Types.isLimitEquivSections_symm_apply (limit.isLimit _) ⟨_, hsec⟩ (op 0)
      rw [hw0]
      exact hy 0
  let u : F.obj (terminalOmegaLimit F) := postOmegaProj F 1 x
  have huA : ∀ n : ℕ, ∃ y : F.obj (A n), F.map (↾Subtype.val) y = u := by
    intro n
    let g : postOmegaObj F n ⟶ A n :=
      ↾fun a ↦ ⟨postOmegaChainMap F (Nat.zero_le n) a, ⟨a, rfl⟩⟩
    let pnx : F.obj (postOmegaObj F n) := postOmegaProj F (n + 1) x
    refine ⟨F.map g pnx, ?_⟩
    have hcomp : g ≫ (↾Subtype.val : (A n : Type u) ⟶ terminalOmegaLimit F) =
        postOmegaChainMap F (Nat.zero_le n) := rfl
    have hmap : F.map (↾Subtype.val : (A n : Type u) ⟶ terminalOmegaLimit F) (F.map g pnx) =
        F.map (postOmegaChainMap F (Nat.zero_le n)) pnx := by
      have hfm : F.map g ≫ F.map (↾Subtype.val : (A n : Type u) ⟶ terminalOmegaLimit F) =
          F.map (postOmegaChainMap F (Nat.zero_le n)) := by
        rw [← F.map_comp, hcomp]
        rfl
      exact ConcreteCategory.congr_hom hfm pnx
    rw [hmap]
    apply stepOmega_injective F
    have h1 : F.map (postOmegaChainMap F (Nat.zero_le n)) ≫ stepOmega F =
        postOmegaChainMap F (Nat.zero_le (n + 1)) := by
      rw [postOmegaChainMap, map_opSeqMap_iterCoStep, postOmegaChainMap]
      have hstep := opSeqMap_comp (postOmegaObj F) (postOmegaStep F)
        (Nat.zero_le 1) (Nat.add_le_add_right (Nat.zero_le n) 1)
      rw [opSeqMap_succ] at hstep
      exact hstep.symm
    have h2 : postOmegaProj F (n + 1) ≫ postOmegaChainMap F (Nat.zero_le (n + 1)) =
        termEmbed F :=
      limit.w (postOmegaChain F) (homOfLE (Nat.zero_le (n + 1))).op
    have h3 : postOmegaProj F 1 ≫ stepOmega F = termEmbed F := postOmegaProj_step F 0
    have hl : stepOmega F (F.map (postOmegaChainMap F (Nat.zero_le n)) pnx) =
        postOmegaChainMap F (Nat.zero_le (n + 1)) (postOmegaProj F (n + 1) x) :=
      ConcreteCategory.congr_hom h1 pnx
    have hm : postOmegaChainMap F (Nat.zero_le (n + 1)) (postOmegaProj F (n + 1) x) =
        termEmbed F x := ConcreteCategory.congr_hom h2 x
    have hr : stepOmega F u = termEmbed F x := ConcreteCategory.congr_hom h3 x
    exact hl.trans (hm.trans hr.symm)
  have hne : (⋂ n : ℕ, A n).Nonempty := by
    rw [← hrange]
    exact ⟨termEmbed F x, ⟨x, rfl⟩⟩
  obtain ⟨v, hv⟩ := finitary_preserves_nonempty_iInter F A hne huA
  have heq : ∀ z : ↥(⋂ n : ℕ, A n), ∃! w : terminalCoalgCarrier F, termEmbed F w = z.1 := by
    intro z
    have hz : z.1 ∈ Set.range (termEmbed F) := by rw [hrange]; exact z.2
    obtain ⟨w, hw⟩ := hz
    exact ⟨w, hw, fun w' hw' ↦ termEmbed_injective F (hw'.trans hw.symm)⟩
  let eInv : (↥(⋂ n : ℕ, A n) : Type u) ⟶ terminalCoalgCarrier F :=
    ↾fun z ↦ Classical.choose (heq z)
  have heInv : eInv ≫ termEmbed F = ↾Subtype.val := by
    apply ConcreteCategory.ext_apply
    intro z
    exact (Classical.choose_spec (heq z)).1
  refine ⟨F.map eInv v, ?_⟩
  apply termEmbed_injective F
  have h1 : termEmbed F (stepOmegaOmega F (F.map eInv v)) =
      stepOmega F (F.map (termEmbed F) (F.map eInv v)) :=
    ConcreteCategory.congr_hom (stepOmegaOmega_comp_termEmbed F) (F.map eInv v)
  have h2 : F.map (termEmbed F) (F.map eInv v) = u := by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, heInv, hv]
  have h3 : stepOmega F u = termEmbed F x :=
    ConcreteCategory.congr_hom (postOmegaProj_step F 0) x
  exact h1.trans ((congrArg (stepOmega F) h2).trans h3)

/-- The terminal coalgebra structure `τ = t_{ω+ω+1, ω+ω}⁻¹ : ν F ⟶ F(ν F)` (Remark 3.8). -/
noncomputable def terminalCoalgStr (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    terminalCoalgCarrier F ⟶ F.obj (terminalCoalgCarrier F) :=
  ↾(Equiv.ofBijective (stepOmegaOmega F) (stepOmegaOmega_bijective F)).symm

theorem stepOmegaOmega_comp_terminalCoalgStr (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    stepOmegaOmega F ≫ terminalCoalgStr F = 𝟙 (F.obj (terminalCoalgCarrier F)) := by
  apply ConcreteCategory.ext_apply
  intro x
  exact (Equiv.ofBijective (stepOmegaOmega F) (stepOmegaOmega_bijective F)).symm_apply_apply x

theorem terminalCoalgStr_comp_stepOmegaOmega (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    terminalCoalgStr F ≫ stepOmegaOmega F = 𝟙 (terminalCoalgCarrier F) := by
  apply ConcreteCategory.ext_apply
  intro x
  exact (Equiv.ofBijective (stepOmegaOmega F) (stepOmegaOmega_bijective F)).apply_symm_apply x

/-- The terminal coalgebra `ν F = (F^{ω+ω} 1, τ)` of a finitary set endofunctor `F` (Remark 3.8). -/
@[expose]
noncomputable def terminalCoalg (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    Endofunctor.Coalgebra F where
  V := terminalCoalgCarrier F
  str := terminalCoalgStr F

/-- The `n`-th step morphism `C.V ⟶ F^n 1` from any `F`-coalgebra `C`. -/
def coalgToTermStep (F : Type u ⥤ Type u) (C : Endofunctor.Coalgebra F) :
    ∀ n : ℕ, C.V ⟶ iterObj F n PUnit
  | 0 => toUnit C.V
  | n + 1 => C.str ≫ F.map (coalgToTermStep F C n)

theorem coalgToTermStep_compat (F : Type u ⥤ Type u) (C : Endofunctor.Coalgebra F) :
    ∀ n : ℕ, coalgToTermStep F C (n + 1) ≫ iterCoStep F (toUnit (F.obj PUnit)) n =
      coalgToTermStep F C n
  | 0 => toUnit_eq _ _
  | n + 1 => by
    change (C.str ≫ F.map (coalgToTermStep F C (n + 1))) ≫
        F.map (iterCoStep F (toUnit (F.obj PUnit)) n) =
      C.str ≫ F.map (coalgToTermStep F C n)
    rw [Category.assoc, ← F.map_comp, coalgToTermStep_compat F C n]

/-- Canonical morphism `C.V ⟶ F^ω 1` from any `F`-coalgebra `C`. -/
noncomputable def coalgToTermOmega (F : Type u ⥤ Type u) (C : Endofunctor.Coalgebra F) :
    C.V ⟶ terminalOmegaLimit F :=
  limit.lift (terminalOmegaChain F)
    (mkOpSeqCone C.V (coalgToTermStep F C) (coalgToTermStep_compat F C))

theorem coalgToTermOmega_comp_termProj (F : Type u ⥤ Type u) (C : Endofunctor.Coalgebra F)
    (n : ℕ) : coalgToTermOmega F C ≫ termProj F n = coalgToTermStep F C n :=
  limit.lift_π _ (op n)

theorem coalgToTermOmega_eq (F : Type u ⥤ Type u) (C : Endofunctor.Coalgebra F) :
    C.str ≫ F.map (coalgToTermOmega F C) ≫ stepOmega F = coalgToTermOmega F C := by
  apply limit.hom_ext
  intro k
  cases k with | op n =>
  cases n with
  | zero => exact toUnit_eq _ _
  | succ n =>
    change C.str ≫ F.map (coalgToTermOmega F C) ≫ stepOmega F ≫ termProj F (n + 1) =
      coalgToTermOmega F C ≫ termProj F (n + 1)
    rw [map_comp_stepOmega_comp_termProj_succ, coalgToTermOmega_comp_termProj,
      coalgToTermOmega_comp_termProj]
    rfl

/-- The `n`-th step morphism `C.V ⟶ F^{ω+n} 1` from any `F`-coalgebra `C`. -/
noncomputable def coalgToPostStep (F : Type u ⥤ Type u) (C : Endofunctor.Coalgebra F) :
    ∀ n : ℕ, C.V ⟶ postOmegaObj F n
  | 0 => coalgToTermOmega F C
  | n + 1 => C.str ≫ F.map (coalgToPostStep F C n)

theorem coalgToPostStep_compat (F : Type u ⥤ Type u) (C : Endofunctor.Coalgebra F) :
    ∀ n : ℕ, coalgToPostStep F C (n + 1) ≫ postOmegaStep F n = coalgToPostStep F C n
  | 0 => by
    change (C.str ≫ F.map (coalgToTermOmega F C)) ≫ stepOmega F = coalgToTermOmega F C
    rw [Category.assoc, coalgToTermOmega_eq]
  | n + 1 => by
    change (C.str ≫ F.map (coalgToPostStep F C (n + 1))) ≫ F.map (postOmegaStep F n) =
      C.str ≫ F.map (coalgToPostStep F C n)
    rw [Category.assoc, ← F.map_comp, coalgToPostStep_compat F C n]

/-- Canonical morphism `C.V ⟶ ν F = F^{ω+ω} 1` from any `F`-coalgebra `C`. -/
noncomputable def coalgToTerm (F : Type u ⥤ Type u) (C : Endofunctor.Coalgebra F) :
    C.V ⟶ terminalCoalgCarrier F :=
  limit.lift (postOmegaChain F)
    (mkOpSeqCone C.V (coalgToPostStep F C) (coalgToPostStep_compat F C))

theorem coalgToTerm_comp_postOmegaProj (F : Type u ⥤ Type u) (C : Endofunctor.Coalgebra F)
    (n : ℕ) : coalgToTerm F C ≫ postOmegaProj F n = coalgToPostStep F C n :=
  limit.lift_π _ (op n)

theorem coalgToTerm_comp_termEmbed (F : Type u ⥤ Type u) (C : Endofunctor.Coalgebra F) :
    coalgToTerm F C ≫ termEmbed F = coalgToTermOmega F C :=
  coalgToTerm_comp_postOmegaProj F C 0

/-- Worrell's theorem (Remark 3.8 `\label{R:W}`, `[W]`): for every finitary set functor `F`,
`terminalCoalg F = (F^{ω+ω} 1, τ)` is the terminal `F`-coalgebra. -/
noncomputable def isTerminal_terminalCoalg (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    IsTerminal (terminalCoalg F) :=
  IsTerminal.ofUniqueHom
    (fun C ↦
      { f := coalgToTerm F C
        h := by
          have hstep : C.str ≫ F.map (coalgToTerm F C) ≫ stepOmegaOmega F = coalgToTerm F C := by
            apply limit.hom_ext
            intro k
            cases k with | op n =>
            cases n with
            | zero =>
              change C.str ≫ F.map (coalgToTerm F C) ≫ stepOmegaOmega F ≫ termEmbed F =
                coalgToTerm F C ≫ termEmbed F
              rw [stepOmegaOmega_comp_termEmbed, ← Category.assoc (F.map (coalgToTerm F C)),
                ← F.map_comp, coalgToTerm_comp_termEmbed]
              exact coalgToTermOmega_eq F C
            | succ n =>
              change C.str ≫ F.map (coalgToTerm F C) ≫ stepOmegaOmega F ≫ postOmegaProj F (n + 1) =
                coalgToTerm F C ≫ postOmegaProj F (n + 1)
              rw [map_comp_stepOmegaOmega_comp_postOmegaProj_succ,
                coalgToTerm_comp_postOmegaProj, coalgToTerm_comp_postOmegaProj]
              rfl
          calc C.str ≫ F.map (coalgToTerm F C)
              = C.str ≫ F.map (coalgToTerm F C) ≫ stepOmegaOmega F ≫ terminalCoalgStr F := by
                rw [stepOmegaOmega_comp_terminalCoalgStr, Category.comp_id]
            _ = (C.str ≫ F.map (coalgToTerm F C) ≫ stepOmegaOmega F) ≫ terminalCoalgStr F := by
                simp only [Category.assoc]
            _ = coalgToTerm F C ≫ terminalCoalgStr F := by rw [hstep] })
    (fun C m ↦ by
      apply Endofunctor.Coalgebra.Hom.ext
      let mf : C.V ⟶ terminalCoalgCarrier F := m.f
      have hm : C.str ≫ F.map mf = mf ≫ terminalCoalgStr F := m.h
      have hms : C.str ≫ F.map mf ≫ stepOmegaOmega F = mf := by
        rw [← Category.assoc, hm, Category.assoc, terminalCoalgStr_comp_stepOmegaOmega,
          Category.comp_id]
      have hterm : mf ≫ termEmbed F = coalgToTermOmega F C := by
        apply limit.hom_ext
        intro k
        cases k with | op n =>
        change mf ≫ termEmbed F ≫ termProj F n = coalgToTermOmega F C ≫ termProj F n
        rw [coalgToTermOmega_comp_termProj]
        induction n with
        | zero => exact toUnit_eq _ _
        | succ n ih =>
          have h1 : mf ≫ termEmbed F ≫ termProj F (n + 1) =
              C.str ≫ F.map (mf ≫ termEmbed F) ≫ stepOmega F ≫ termProj F (n + 1) := by
            calc mf ≫ termEmbed F ≫ termProj F (n + 1)
                = (C.str ≫ F.map mf ≫ stepOmegaOmega F) ≫ termEmbed F ≫ termProj F (n + 1) := by
                  rw [hms]
              _ = C.str ≫ F.map mf ≫ (stepOmegaOmega F ≫ termEmbed F) ≫ termProj F (n + 1) := by
                  simp only [Category.assoc]
              _ = C.str ≫ F.map mf ≫ F.map (termEmbed F) ≫ stepOmega F ≫ termProj F (n + 1) := by
                  rw [stepOmegaOmega_comp_termEmbed, Category.assoc]
              _ = C.str ≫ F.map (mf ≫ termEmbed F) ≫ stepOmega F ≫ termProj F (n + 1) := by
                  rw [F.map_comp, Category.assoc]
          have h2 : C.str ≫ F.map (mf ≫ termEmbed F) ≫ stepOmega F ≫ termProj F (n + 1) =
              coalgToTermStep F C (n + 1) := by
            rw [map_comp_stepOmega_comp_termProj_succ, Category.assoc, ih]
            rfl
          exact h1.trans h2
      change mf = coalgToTerm F C
      apply ConcreteCategory.ext_apply
      intro x
      apply termEmbed_injective F
      have hl := ConcreteCategory.congr_hom hterm x
      have hr := ConcreteCategory.congr_hom (coalgToTerm_comp_termEmbed F C) x
      exact hl.trans hr.symm)

/-! ## Bicontinuous case: `F^ω 1 = ν F` (Remark 3.8 & Remark 3.9) -/

/-- If `F` preserves `ωᵒᵖ`-limits, then `t_{ω+1, ω} : F(F^ω 1) ⟶ F^ω 1` is an isomorphism. -/
theorem isIso_stepOmega_of_bicontinuous (F : Type u ⥤ Type u)
    [PreservesLimitsOfShape ℕᵒᵖ F] : IsIso (stepOmega F) := by
  have hlim : IsLimit (F.mapCone (limit.cone (terminalOmegaChain F))) :=
    isLimitOfPreserves F (limit.isLimit (terminalOmegaChain F))
  have hbi : Function.Bijective (stepOmega F) := by
    constructor
    · intro u₁ u₂ hu
      apply (Types.isLimitEquivSections hlim).injective
      apply Subtype.ext
      funext k
      cases k with | op n =>
      change F.map (termProj F n) u₁ = F.map (termProj F n) u₂
      have h1 := ConcreteCategory.congr_hom (stepOmega_comp_termProj_succ F n) u₁
      have h2 := ConcreteCategory.congr_hom (stepOmega_comp_termProj_succ F n) u₂
      exact h1.symm.trans ((congrArg (termProj F (n + 1)) hu).trans h2)
    · intro x
      have hsec : (fun k : ℕᵒᵖ ↦ termProj F (k.unop + 1) x) ∈
          (terminalOmegaChain F ⋙ F).sections := by
        intro n m g
        have hle : m.unop ≤ n.unop := leOfHom g.unop
        change F.map (termChainMap F hle) (termProj F (n.unop + 1) x) =
          termProj F (m.unop + 1) x
        rw [map_termChainMap_eq]
        exact ConcreteCategory.congr_hom
          (limit.w (terminalOmegaChain F) (homOfLE (Nat.add_le_add_right hle 1)).op) x
      let u : F.obj (terminalOmegaLimit F) := (Types.isLimitEquivSections hlim).symm ⟨_, hsec⟩
      refine ⟨u, ?_⟩
      apply (Types.limitEquivSections (terminalOmegaChain F)).injective
      apply Subtype.ext
      funext k
      cases k with | op n =>
      cases n with
      | zero => exact PUnit.ext _ _
      | succ n =>
        change termProj F (n + 1) (stepOmega F u) = termProj F (n + 1) x
        have h1 := ConcreteCategory.congr_hom (stepOmega_comp_termProj_succ F n) u
        have h2 : F.map (termProj F n) u = termProj F (n + 1) x :=
          Types.isLimitEquivSections_symm_apply hlim ⟨_, hsec⟩ (op n)
        exact h1.trans h2
  exact (isIso_iff_bijective (stepOmega F)).mpr hbi

/-- If `F` preserves `ωᵒᵖ`-limits, then `t_{ω+ω, ω} : ν F ⟶ F^ω 1` is an isomorphism
(so `ν F ≅ F^ω 1`, Remark 3.8). -/
theorem isIso_termEmbed_of_bicontinuous (F : Type u ⥤ Type u)
    [PreservesLimitsOfShape ℕᵒᵖ F] : IsIso (termEmbed F) := by
  have : IsIso (stepOmega F) := isIso_stepOmega_of_bicontinuous F
  have hstepIso : ∀ n : ℕ, IsIso (postOmegaStep F n) := by
    intro n
    induction n with
    | zero => exact inferInstanceAs (IsIso (stepOmega F))
    | succ n ih => exact Functor.map_isIso F (postOmegaStep F n)
  have hmapIso : ∀ {n m : ℕ} (h : m ≤ n), IsIso (postOmegaChainMap F h) := by
    intro n m h
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp h
      rw [postOmegaChainMap, opSeqMap_refl]
      exact inferInstance
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · rw [postOmegaChainMap, opSeqMap_refl]
        exact inferInstance
      · have hmn : m ≤ n := Nat.le_of_lt_succ hlt
        rw [postOmegaChainMap, opSeqMap_step _ _ hmn]
        have := hstepIso n
        have := ih hmn
        exact inferInstance
  have hbi : Function.Bijective (termEmbed F) := by
    constructor
    · intro x y hxy
      apply (Types.limitEquivSections (postOmegaChain F)).injective
      apply Subtype.ext
      funext k
      cases k with | op n =>
      have := hmapIso (Nat.zero_le n)
      have hinj : Function.Injective (postOmegaChainMap F (Nat.zero_le n)) :=
        ((isIso_iff_bijective _).mp inferInstance).1
      have hw : postOmegaProj F n ≫ postOmegaChainMap F (Nat.zero_le n) = termEmbed F :=
        limit.w (postOmegaChain F) (homOfLE (Nat.zero_le n)).op
      apply hinj
      have hx := ConcreteCategory.congr_hom hw x
      have hy := ConcreteCategory.congr_hom hw y
      exact hx.trans (hxy.trans hy.symm)
    · intro z
      let y : ∀ n : ℕ, postOmegaObj F n := fun n ↦
        have := hmapIso (Nat.zero_le n)
        inv (postOmegaChainMap F (Nat.zero_le n)) z
      have hy : ∀ n : ℕ, postOmegaChainMap F (Nat.zero_le n) (y n) = z := by
        intro n
        have := hmapIso (Nat.zero_le n)
        exact ConcreteCategory.congr_hom
          (IsIso.inv_hom_id (postOmegaChainMap F (Nat.zero_le n))) z
      have hsec : (fun k : ℕᵒᵖ ↦ y k.unop) ∈ (postOmegaChain F).sections := by
        intro n m g
        have hle : m.unop ≤ n.unop := leOfHom g.unop
        have := hmapIso (Nat.zero_le m.unop)
        have hinj : Function.Injective (postOmegaChainMap F (Nat.zero_le m.unop)) :=
          ((isIso_iff_bijective _).mp inferInstance).1
        apply hinj
        change postOmegaChainMap F (Nat.zero_le m.unop) (postOmegaChainMap F hle (y n.unop)) =
          postOmegaChainMap F (Nat.zero_le m.unop) (y m.unop)
        rw [← ConcreteCategory.comp_apply, postOmegaChainMap, postOmegaChainMap, ← opSeqMap_comp]
        exact (hy n.unop).trans (hy m.unop).symm
      let w : terminalCoalgCarrier F :=
        (Types.limitEquivSections (postOmegaChain F)).symm ⟨_, hsec⟩
      refine ⟨w, ?_⟩
      have hw0 : termEmbed F w = y 0 :=
        Types.isLimitEquivSections_symm_apply (limit.isLimit _) ⟨_, hsec⟩ (op 0)
      rw [hw0]
      exact hy 0
  exact (isIso_iff_bijective (termEmbed F)).mpr hbi

/-! ## Remark 3.10 (`m : μ F ⟶ ν F` is injective) and Lemma 3.11(2) (`k̂ ∘ m' = m ∘ ε̃_ω`) -/

/-- The terminal coalgebra `ν F` regarded as an `F`-algebra via `τ⁻¹ = stepOmegaOmega F`. -/
@[expose]
noncomputable def terminalCoalgAsAlg (F : Type u ⥤ Type u) : Endofunctor.Algebra F where
  a := terminalCoalgCarrier F
  str := stepOmegaOmega F

/-- The canonical morphism `m : μ F ⟶ ν F` (Remark 3.10 `\label{R:inj}`): the unique
`F`-algebra homomorphism `(μ F, φ) ⟶ (ν F, τ⁻¹)` (equivalently the unique `F`-coalgebra
homomorphism `(μ F, φ⁻¹) ⟶ (ν F, τ)`). -/
noncomputable def initToTerm (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    initialOmegaColimit F ⟶ terminalCoalgCarrier F :=
  ((isInitial_initialOmegaAlg F).to (terminalCoalgAsAlg F)).f

theorem initToTerm_isAlgHom (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    initialOmegaStr F ≫ initToTerm F = F.map (initToTerm F) ≫ stepOmegaOmega F :=
  (((isInitial_initialOmegaAlg F).to (terminalCoalgAsAlg F)).h).symm

theorem initToTerm_isCoalgHom (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    initialOmegaStrInv F ≫ F.map (initToTerm F) = initToTerm F ≫ terminalCoalgStr F := by
  calc initialOmegaStrInv F ≫ F.map (initToTerm F)
      = initialOmegaStrInv F ≫ F.map (initToTerm F) ≫ stepOmegaOmega F ≫
          terminalCoalgStr F := by
        rw [stepOmegaOmega_comp_terminalCoalgStr, Category.comp_id]
    _ = initialOmegaStrInv F ≫ (F.map (initToTerm F) ≫ stepOmegaOmega F) ≫
          terminalCoalgStr F := by simp only [Category.assoc]
    _ = initialOmegaStrInv F ≫ (initialOmegaStr F ≫ initToTerm F) ≫ terminalCoalgStr F := by
        rw [initToTerm_isAlgHom]
    _ = (initialOmegaStrInv F ≫ initialOmegaStr F) ≫ initToTerm F ≫ terminalCoalgStr F := by
        simp only [Category.assoc]
    _ = initToTerm F ≫ terminalCoalgStr F := by
        rw [initialOmegaStrInv_comp_str, Category.id_comp]

/-- Remark 3.10: `t_{ω+ω, ω} ∘ m = ū`. -/
theorem initToTerm_comp_termEmbed (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    initToTerm F ≫ termEmbed F = uBar F := by
  apply uBar_unique
  intro n
  induction n with
  | zero => exact fromEmpty_eq _ _
  | succ n ih =>
    have h0 : initIn F (n + 1) ≫ (initToTerm F ≫ termEmbed F) ≫ termProj F (n + 1) =
        F.map (initIn F n) ≫ initialOmegaStr F ≫ initToTerm F ≫ termEmbed F ≫
          termProj F (n + 1) := by
      have hmap := map_initIn_comp_initialOmegaStr F n
      have hcong := congrArg (· ≫ (initToTerm F ≫ termEmbed F) ≫ termProj F (n + 1)) hmap.symm
      have h0' : (F.map (initIn F n) ≫ initialOmegaStr F) ≫
            (initToTerm F ≫ termEmbed F) ≫ termProj F (n + 1) =
          F.map (initIn F n) ≫ initialOmegaStr F ≫ initToTerm F ≫ termEmbed F ≫
            termProj F (n + 1) := by
        simp only [Category.assoc]
      exact hcong.trans h0'
    have h1 : F.map (initIn F n) ≫ initialOmegaStr F ≫ initToTerm F ≫ termEmbed F ≫
          termProj F (n + 1) =
        F.map (initIn F n ≫ initToTerm F ≫ termEmbed F) ≫ stepOmega F ≫ termProj F (n + 1) := by
      calc F.map (initIn F n) ≫ initialOmegaStr F ≫ initToTerm F ≫ termEmbed F ≫
              termProj F (n + 1)
          = F.map (initIn F n) ≫ (initialOmegaStr F ≫ initToTerm F) ≫ termEmbed F ≫
              termProj F (n + 1) := by simp only [Category.assoc]
        _ = F.map (initIn F n) ≫ F.map (initToTerm F) ≫ (stepOmegaOmega F ≫ termEmbed F) ≫
              termProj F (n + 1) := by rw [initToTerm_isAlgHom]; simp only [Category.assoc]
        _ = F.map (initIn F n) ≫ F.map (initToTerm F) ≫ F.map (termEmbed F) ≫
              stepOmega F ≫ termProj F (n + 1) := by
            rw [stepOmegaOmega_comp_termEmbed, Category.assoc]
        _ = F.map (initIn F n ≫ initToTerm F ≫ termEmbed F) ≫ stepOmega F ≫ termProj F (n + 1) := by
            simp only [F.map_comp, Category.assoc]
    have h2 : F.map (initIn F n ≫ initToTerm F ≫ termEmbed F) ≫ stepOmega F ≫ termProj F (n + 1) =
        iterMap F (n + 1) (fromEmpty PUnit) := by
      rw [map_comp_stepOmega_comp_termProj_succ]
      have hassoc : (initIn F n ≫ initToTerm F ≫ termEmbed F) ≫ termProj F n =
          initIn F n ≫ (initToTerm F ≫ termEmbed F) ≫ termProj F n := by
        simp only [Category.assoc]
      rw [hassoc, ih]
      rfl
    exact h0.trans (h1.trans h2)

/-- Remark 3.10 (`\label{R:inj}`, `[A2, Prop. 5.1]`): for every finitary set functor `F`,
the canonical morphism `m : μ F ⟶ ν F` is injective. -/
theorem initToTerm_injective (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    Function.Injective (initToTerm F) := by
  intro x y hxy
  apply uBar_injective F
  have hl := ConcreteCategory.congr_hom (initToTerm_comp_termEmbed F) x
  have hr := ConcreteCategory.congr_hom (initToTerm_comp_termEmbed F) y
  exact hl.symm.trans ((congrArg (termEmbed F) hxy).trans hr)

/-- The canonical coalgebra homomorphism `k̂ = ε̂_{ω+ω} : ν H ⟶ ν F` induced by a natural
transformation `ε : H ⟶ F` between finitary set functors (Lemma 3.11(2) & Lemma 4.7). -/
noncomputable def kHat {H F : Type u ⥤ Type u}
    [PreservesFilteredColimits H] [PreservesFilteredColimits F] (ε : H ⟶ F) :
    terminalCoalgCarrier H ⟶ terminalCoalgCarrier F :=
  ((isTerminal_terminalCoalg F).from
    ((Endofunctor.Coalgebra.functorOfNatTrans ε).obj (terminalCoalg H))).f

theorem kHat_isCoalgHom {H F : Type u ⥤ Type u}
    [PreservesFilteredColimits H] [PreservesFilteredColimits F] (ε : H ⟶ F) :
    terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫ F.map (kHat ε) =
      kHat ε ≫ terminalCoalgStr F := by
  have h := ((isTerminal_terminalCoalg F).from
    ((Endofunctor.Coalgebra.functorOfNatTrans ε).obj (terminalCoalg H))).h
  change (terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H)) ≫ F.map (kHat ε) =
    kHat ε ≫ terminalCoalgStr F at h
  rwa [Category.assoc] at h

theorem kHat_isAlgHom {H F : Type u ⥤ Type u}
    [PreservesFilteredColimits H] [PreservesFilteredColimits F] (ε : H ⟶ F) :
    stepOmegaOmega H ≫ kHat ε =
      ε.app (terminalCoalgCarrier H) ≫ F.map (kHat ε) ≫ stepOmegaOmega F := by
  calc stepOmegaOmega H ≫ kHat ε
      = stepOmegaOmega H ≫ kHat ε ≫ terminalCoalgStr F ≫ stepOmegaOmega F := by
        rw [terminalCoalgStr_comp_stepOmegaOmega, Category.comp_id]
    _ = stepOmegaOmega H ≫ (kHat ε ≫ terminalCoalgStr F) ≫ stepOmegaOmega F := by
        simp only [Category.assoc]
    _ = stepOmegaOmega H ≫
          (terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫ F.map (kHat ε)) ≫
          stepOmegaOmega F := by rw [← kHat_isCoalgHom]
    _ = (stepOmegaOmega H ≫ terminalCoalgStr H) ≫
          ε.app (terminalCoalgCarrier H) ≫ F.map (kHat ε) ≫ stepOmegaOmega F := by
        simp only [Category.assoc]
    _ = ε.app (terminalCoalgCarrier H) ≫ F.map (kHat ε) ≫ stepOmegaOmega F := by
        rw [stepOmegaOmega_comp_terminalCoalgStr, Category.id_comp]

/-- Compatibility of `k̂` with `ε̂_ω` (used in Theorem 4.5 and Step 2 of Theorem 4.12):
`t_{ω+ω, ω} ∘ k̂ = ε̂_ω ∘ t'_{ω+ω, ω}`. -/
theorem kHat_comp_termEmbed {H F : Type u ⥤ Type u}
    [PreservesFilteredColimits H] [PreservesFilteredColimits F] (ε : H ⟶ F) :
    kHat ε ≫ termEmbed F = termEmbed H ≫ natTransTermOmega ε := by
  apply limit.hom_ext
  intro k
  cases k with | op n =>
  change kHat ε ≫ termEmbed F ≫ termProj F n =
    termEmbed H ≫ natTransTermOmega ε ≫ termProj F n
  rw [natTransTermOmega_comp_termProj]
  induction n with
  | zero => exact toUnit_eq _ _
  | succ n ih =>
    have hL : kHat ε ≫ termEmbed F ≫ termProj F (n + 1) =
        terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫
          F.map (kHat ε ≫ termEmbed F ≫ termProj F n) := by
      have hL1 : kHat ε ≫ termEmbed F ≫ termProj F (n + 1) =
          terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫
            F.map (kHat ε ≫ termEmbed F) ≫ stepOmega F ≫ termProj F (n + 1) := by
        calc kHat ε ≫ termEmbed F ≫ termProj F (n + 1)
            = (kHat ε ≫ terminalCoalgStr F ≫ stepOmegaOmega F) ≫ termEmbed F ≫
                termProj F (n + 1) := by
              rw [terminalCoalgStr_comp_stepOmegaOmega, Category.comp_id]
          _ = ((kHat ε ≫ terminalCoalgStr F) ≫ stepOmegaOmega F) ≫ termEmbed F ≫
                termProj F (n + 1) := by simp only [Category.assoc]
          _ = (terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫ F.map (kHat ε)) ≫
                (stepOmegaOmega F ≫ termEmbed F) ≫ termProj F (n + 1) := by
              rw [← kHat_isCoalgHom]; simp only [Category.assoc]
          _ = terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫
                F.map (kHat ε) ≫ F.map (termEmbed F) ≫ stepOmega F ≫ termProj F (n + 1) := by
              rw [stepOmegaOmega_comp_termEmbed]; simp only [Category.assoc]
          _ = terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫
                F.map (kHat ε ≫ termEmbed F) ≫ stepOmega F ≫ termProj F (n + 1) := by
              rw [F.map_comp]; simp only [Category.assoc]
      have hL2 : terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫
            F.map (kHat ε ≫ termEmbed F) ≫ stepOmega F ≫ termProj F (n + 1) =
          terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫
            F.map (kHat ε ≫ termEmbed F ≫ termProj F n) := by
        rw [map_comp_stepOmega_comp_termProj_succ, Category.assoc]
        rfl
      exact hL1.trans hL2
    have hR : termEmbed H ≫ termProj H (n + 1) ≫ natTransTermStep ε (n + 1) =
        terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫
          F.map (termEmbed H ≫ termProj H n ≫ natTransTermStep ε n) := by
      have hH : termEmbed H ≫ termProj H (n + 1) =
          terminalCoalgStr H ≫ H.map (termEmbed H ≫ termProj H n) := by
        have hH1 : termEmbed H ≫ termProj H (n + 1) =
            terminalCoalgStr H ≫ H.map (termEmbed H) ≫ stepOmega H ≫ termProj H (n + 1) := by
          calc termEmbed H ≫ termProj H (n + 1)
              = (terminalCoalgStr H ≫ stepOmegaOmega H) ≫ termEmbed H ≫ termProj H (n + 1) := by
                rw [terminalCoalgStr_comp_stepOmegaOmega, Category.id_comp]
            _ = terminalCoalgStr H ≫ (stepOmegaOmega H ≫ termEmbed H) ≫ termProj H (n + 1) := by
                simp only [Category.assoc]
            _ = terminalCoalgStr H ≫ H.map (termEmbed H) ≫ stepOmega H ≫ termProj H (n + 1) := by
                rw [stepOmegaOmega_comp_termEmbed, Category.assoc]
        have hH2 : terminalCoalgStr H ≫ H.map (termEmbed H) ≫ stepOmega H ≫ termProj H (n + 1) =
            terminalCoalgStr H ≫ H.map (termEmbed H ≫ termProj H n) := by
          rw [map_comp_stepOmega_comp_termProj_succ]
          rfl
        exact hH1.trans hH2
      have hR1 : termEmbed H ≫ termProj H (n + 1) ≫ natTransTermStep ε (n + 1) =
          (terminalCoalgStr H ≫ H.map (termEmbed H ≫ termProj H n)) ≫
            ε.app (iterObj H n PUnit) ≫ F.map (natTransTermStep ε n) := by
        rw [← Category.assoc, hH]; rfl
      have hR2 : (terminalCoalgStr H ≫ H.map (termEmbed H ≫ termProj H n)) ≫
            ε.app (iterObj H n PUnit) ≫ F.map (natTransTermStep ε n) =
          terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫
            F.map (termEmbed H ≫ termProj H n ≫ natTransTermStep ε n) := by
        calc (terminalCoalgStr H ≫ H.map (termEmbed H ≫ termProj H n)) ≫
              ε.app (iterObj H n PUnit) ≫ F.map (natTransTermStep ε n)
            = terminalCoalgStr H ≫
                (H.map (termEmbed H ≫ termProj H n) ≫ ε.app (iterObj H n PUnit)) ≫
                F.map (natTransTermStep ε n) := by simp only [Category.assoc]
          _ = terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫
                F.map (termEmbed H ≫ termProj H n) ≫ F.map (natTransTermStep ε n) := by
              rw [ε.naturality, Category.assoc]
          _ = terminalCoalgStr H ≫ ε.app (terminalCoalgCarrier H) ≫
                F.map (termEmbed H ≫ termProj H n ≫ natTransTermStep ε n) := by
              rw [← F.map_comp, Category.assoc]
      exact hR1.trans hR2
    rw [hL, ih, ← hR]

/-- Lemma 3.11(2) (`\label{L:basic}`, `main.tex:446–468`): `k̂ ∘ m' = m ∘ ε̃_ω`. -/
theorem initToTerm_comp_kHat {H F : Type u ⥤ Type u}
    [PreservesFilteredColimits H] [PreservesFilteredColimits F] (ε : H ⟶ F) :
    initToTerm H ≫ kHat ε = natTransInitOmega ε ≫ initToTerm F := by
  let B : Endofunctor.Algebra H :=
    { a := terminalCoalgCarrier F
      str := ε.app (terminalCoalgCarrier F) ≫ stepOmegaOmega F }
  let lhs : initialOmegaAlg H ⟶ B :=
    { f := initToTerm H ≫ kHat ε
      h := by
        change H.map (initToTerm H ≫ kHat ε) ≫ ε.app (terminalCoalgCarrier F) ≫
            stepOmegaOmega F =
          initialOmegaStr H ≫ initToTerm H ≫ kHat ε
        calc H.map (initToTerm H ≫ kHat ε) ≫ ε.app (terminalCoalgCarrier F) ≫
              stepOmegaOmega F
            = H.map (initToTerm H) ≫ (H.map (kHat ε) ≫ ε.app (terminalCoalgCarrier F)) ≫
                stepOmegaOmega F := by rw [H.map_comp]; simp only [Category.assoc]
          _ = H.map (initToTerm H) ≫ ε.app (terminalCoalgCarrier H) ≫ F.map (kHat ε) ≫
                stepOmegaOmega F := by rw [ε.naturality, Category.assoc]
          _ = H.map (initToTerm H) ≫ stepOmegaOmega H ≫ kHat ε := by rw [← kHat_isAlgHom]
          _ = (H.map (initToTerm H) ≫ stepOmegaOmega H) ≫ kHat ε := (Category.assoc _ _ _).symm
          _ = initialOmegaStr H ≫ initToTerm H ≫ kHat ε := by
              rw [← initToTerm_isAlgHom, Category.assoc] }
  let rhs : initialOmegaAlg H ⟶ B :=
    { f := natTransInitOmega ε ≫ initToTerm F
      h := by
        change H.map (natTransInitOmega ε ≫ initToTerm F) ≫ ε.app (terminalCoalgCarrier F) ≫
            stepOmegaOmega F =
          initialOmegaStr H ≫ natTransInitOmega ε ≫ initToTerm F
        calc H.map (natTransInitOmega ε ≫ initToTerm F) ≫ ε.app (terminalCoalgCarrier F) ≫
              stepOmegaOmega F
            = H.map (natTransInitOmega ε) ≫
                (H.map (initToTerm F) ≫ ε.app (terminalCoalgCarrier F)) ≫
                stepOmegaOmega F := by rw [H.map_comp]; simp only [Category.assoc]
          _ = H.map (natTransInitOmega ε) ≫ ε.app (initialOmegaColimit F) ≫
                F.map (initToTerm F) ≫ stepOmegaOmega F := by
              rw [ε.naturality, Category.assoc]
          _ = H.map (natTransInitOmega ε) ≫ ε.app (initialOmegaColimit F) ≫
                initialOmegaStr F ≫ initToTerm F := by rw [← initToTerm_isAlgHom]
          _ = (H.map (natTransInitOmega ε) ≫ ε.app (initialOmegaColimit F) ≫
                initialOmegaStr F) ≫ initToTerm F := by simp only [Category.assoc]
          _ = (initialOmegaStr H ≫ natTransInitOmega ε) ≫ initToTerm F := by
              rw [← natTransInitOmega_isAlgHom]
          _ = initialOmegaStr H ≫ natTransInitOmega ε ≫ initToTerm F := Category.assoc _ _ _ }
  exact congrArg Endofunctor.Algebra.Hom.f ((isInitial_initialOmegaAlg H).hom_ext lhs rhs)

/-! ## Example 3.3(1): `H_Σ^ω 1` and its cutting order agree with `ν H_Σ` -/

/-- Canonical isomorphism `μ H_Σ (F^ω 0) ≅ W_Σ` for a polynomial functor `H_Σ`. -/
noncomputable def polyInitIso (S : Signature.{u}) :
    initialOmegaColimit S.functor ≅ PFunctor.W S.toPFunctor :=
  have := S.preservesFilteredColimits
  (Endofunctor.Algebra.forget S.functor).mapIso
    ((isInitial_initialOmegaAlg S.functor).uniqueUpToIso S.isInitialInitAlg)

theorem polyInitIso_inv_isAlgHom (S : Signature.{u}) :
    S.initAlg.str ≫ (polyInitIso S).inv =
      S.functor.map (polyInitIso S).inv ≫ initialOmegaStr S.functor :=
  have := S.preservesFilteredColimits
  (((isInitial_initialOmegaAlg S.functor).uniqueUpToIso S.isInitialInitAlg).inv).h.symm

/-- Canonical coalgebra carrier isomorphism `M_Σ ≅ ν H_Σ` (`F^{ω+ω} 1`). -/
noncomputable def polyTermCoalgIso (S : Signature.{u}) :
    PFunctor.M S.toPFunctor ≅ terminalCoalgCarrier S.functor :=
  have := S.preservesFilteredColimits
  (Endofunctor.Coalgebra.forget S.functor).mapIso
    (S.isTerminalTermCoalg.uniqueUpToIso (isTerminal_terminalCoalg S.functor))

theorem polyTermCoalgIso_hom_isCoalgHom (S : Signature.{u}) :
    (polyTermCoalgIso S).hom ≫ terminalCoalgStr S.functor =
      S.termCoalg.str ≫ S.functor.map (polyTermCoalgIso S).hom :=
  have := S.preservesFilteredColimits
  ((S.isTerminalTermCoalg.uniqueUpToIso (isTerminal_terminalCoalg S.functor)).hom).h.symm

/-- Canonical coalgebra isomorphism `M_Σ ≅ H_Σ^ω 1` for a polynomial functor `H_Σ`
(Example 3.3(1), `main.tex:305`). -/
noncomputable def polyTermIso (S : Signature.{u}) :
    PFunctor.M S.toPFunctor ≅ terminalOmegaLimit S.functor :=
  have := S.preservesFilteredColimits
  have := S.preservesOmegaOpLimits
  have hIso : IsIso (termEmbed S.functor) := isIso_termEmbed_of_bicontinuous S.functor
  polyTermCoalgIso S ≪≫
    (@asIso _ _ (terminalCoalgCarrier S.functor) (terminalOmegaLimit S.functor)
      (termEmbed S.functor) hIso)

theorem polyTermCoalgIso_hom_comp_termEmbed (S : Signature.{u}) :
    (polyTermCoalgIso S).hom ≫ termEmbed S.functor = (polyTermIso S).hom := by
  rfl

/-- The point `p ∈ H_Σ 0` associated to a nullary operation `p ∈ Σ_0`. -/
@[expose]
def Signature.nullaryPoint {S : Signature.{u}} (p : S.ops 0) : S.functor.obj PEmpty.{u + 1} :=
  ⟨⟨0, p⟩, Fin.elim0⟩

theorem polyTermIso_hom_eq_coalgToTermOmega (S : Signature.{u}) :
    (polyTermIso S).hom = coalgToTermOmega S.functor S.termCoalg := by
  have := S.preservesFilteredColimits
  have := S.preservesOmegaOpLimits
  have := isIso_termEmbed_of_bicontinuous S.functor
  have huniq : (S.isTerminalTermCoalg.uniqueUpToIso (isTerminal_terminalCoalg S.functor)).hom =
      (isTerminal_terminalCoalg S.functor).from S.termCoalg :=
    (isTerminal_terminalCoalg S.functor).hom_ext _ _
  have hdef : (polyTermIso S).hom =
      ((S.isTerminalTermCoalg.uniqueUpToIso (isTerminal_terminalCoalg S.functor)).hom).f ≫
        termEmbed S.functor := rfl
  rw [hdef, huniq]
  exact coalgToTerm_comp_termEmbed S.functor S.termCoalg

theorem polyInitIso_inv_comp_uBar (S : Signature.{u}) :
    (polyInitIso S).inv ≫ uBar S.functor = (↾embedW S) ≫ (polyTermIso S).hom := by
  have := S.preservesFilteredColimits
  have := S.preservesOmegaOpLimits
  have := isIso_termEmbed_of_bicontinuous S.functor
  have h1 : (polyInitIso S).hom ≫ (↾embedW S) ≫ (polyTermIso S).hom = uBar S.functor := by
    rw [polyTermIso_hom_eq_coalgToTermOmega]
    apply uBar_unique
    intro n
    induction n with
    | zero => exact fromEmpty_eq _ _
    | succ n ih =>
      let eW : S.initAlg.a ⟶ S.termCoalg.V := ↾embedW S
      let phiH : initialOmegaColimit S.functor ⟶ S.initAlg.a := (polyInitIso S).hom
      have halg : initialOmegaStr S.functor ≫ phiH = S.functor.map phiH ≫ S.initAlg.str :=
        (((isInitial_initialOmegaAlg S.functor).uniqueUpToIso S.isInitialInitAlg).hom).h.symm
      have hemb : S.initAlg.str ≫ eW ≫ S.termCoalg.str = S.functor.map eW := by
        apply ConcreteCategory.ext_apply
        intro ⟨a, f⟩
        let t : PFunctor.W S.toPFunctor := WType.mk a f
        exact dest_embedW S t
      have hstep1 : initIn S.functor (n + 1) ≫
            (phiH ≫ eW ≫ coalgToTermOmega S.functor S.termCoalg) ≫ termProj S.functor (n + 1) =
          (S.functor.map (initIn S.functor n) ≫ initialOmegaStr S.functor) ≫
            phiH ≫ eW ≫ (coalgToTermOmega S.functor S.termCoalg ≫ termProj S.functor (n + 1)) := by
        have hmap := map_initIn_comp_initialOmegaStr S.functor n
        have hcong := congrArg
          (· ≫ (phiH ≫ eW ≫ coalgToTermOmega S.functor S.termCoalg) ≫ termProj S.functor (n + 1))
          hmap.symm
        have hre : (S.functor.map (initIn S.functor n) ≫ initialOmegaStr S.functor) ≫
              (phiH ≫ eW ≫ coalgToTermOmega S.functor S.termCoalg) ≫
              termProj S.functor (n + 1) =
            (S.functor.map (initIn S.functor n) ≫ initialOmegaStr S.functor) ≫
              phiH ≫ eW ≫
              (coalgToTermOmega S.functor S.termCoalg ≫ termProj S.functor (n + 1)) := by
          simp only [Category.assoc]
        exact hcong.trans hre
      have hstep2 : (S.functor.map (initIn S.functor n) ≫ initialOmegaStr S.functor) ≫
            phiH ≫ eW ≫ (coalgToTermOmega S.functor S.termCoalg ≫ termProj S.functor (n + 1)) =
          S.functor.map (initIn S.functor n) ≫
            S.functor.map phiH ≫ S.functor.map eW ≫
            S.functor.map (coalgToTermStep S.functor S.termCoalg n) := by
        have hcs : coalgToTermOmega S.functor S.termCoalg ≫ termProj S.functor (n + 1) =
            S.termCoalg.str ≫ S.functor.map (coalgToTermStep S.functor S.termCoalg n) :=
          coalgToTermOmega_comp_termProj S.functor S.termCoalg (n + 1)
        rw [hcs]
        calc (S.functor.map (initIn S.functor n) ≫ initialOmegaStr S.functor) ≫
              phiH ≫ eW ≫ S.termCoalg.str ≫ S.functor.map (coalgToTermStep S.functor S.termCoalg n)
            = S.functor.map (initIn S.functor n) ≫
                (initialOmegaStr S.functor ≫ phiH) ≫ eW ≫
                S.termCoalg.str ≫ S.functor.map (coalgToTermStep S.functor S.termCoalg n) := by
              simp only [Category.assoc]
          _ = S.functor.map (initIn S.functor n) ≫
                S.functor.map phiH ≫ (S.initAlg.str ≫ eW ≫ S.termCoalg.str) ≫
                S.functor.map (coalgToTermStep S.functor S.termCoalg n) := by
              rw [halg]; simp only [Category.assoc]
          _ = S.functor.map (initIn S.functor n) ≫
                S.functor.map phiH ≫ S.functor.map eW ≫
                S.functor.map (coalgToTermStep S.functor S.termCoalg n) := by rw [hemb]
      have hB : S.functor.map (initIn S.functor n) ≫
            S.functor.map phiH ≫ S.functor.map eW ≫
            S.functor.map (coalgToTermStep S.functor S.termCoalg n) =
          iterMap S.functor (n + 1) (fromEmpty PUnit) := by
        have hstepEq : coalgToTermStep S.functor S.termCoalg n =
            coalgToTermOmega S.functor S.termCoalg ≫ termProj S.functor n :=
          (coalgToTermOmega_comp_termProj S.functor S.termCoalg n).symm
        have hcomp : initIn S.functor n ≫
              phiH ≫ eW ≫ coalgToTermOmega S.functor S.termCoalg ≫ termProj S.functor n =
            iterMap S.functor n (fromEmpty PUnit) := by
          have ih' : initIn S.functor n ≫
              (phiH ≫ eW ≫ coalgToTermOmega S.functor S.termCoalg) ≫ termProj S.functor n =
              iterMap S.functor n (fromEmpty PUnit) := ih
          simpa only [Category.assoc] using ih'
        rw [hstepEq, ← S.functor.map_comp, ← S.functor.map_comp, ← S.functor.map_comp]
        exact congrArg (S.functor.map ·) hcomp
      exact hstep1.trans (hstep2.trans hB)
  rw [← h1, ← Category.assoc, (polyInitIso S).inv_hom_id, Category.id_comp]

/-- Example 3.3(1) (`main.tex:305`): the cutting operation `r_n` on `H_Σ^ω 1` agrees under the
canonical isomorphism `M_Σ ≅ H_Σ^ω 1` with the tree-cutting operation `cutM p n`. -/
theorem poly_cutOp_eq_cutM (S : Signature.{u}) (p : S.ops 0) (n : ℕ)
    (t : PFunctor.M S.toPFunctor) :
    cutOp S.functor (Signature.nullaryPoint p) n ((polyTermIso S).hom t) =
      (polyTermIso S).hom (cutM p n t) := by
  have := S.preservesFilteredColimits
  have := S.preservesOmegaOpLimits
  have := isIso_termEmbed_of_bicontinuous S.functor
  rw [polyTermIso_hom_eq_coalgToTermOmega]
  have hmain : ∀ (k : ℕ) (s : PFunctor.M S.toPFunctor),
      (polyInitIso S).hom (cutToInit S.functor (Signature.nullaryPoint p) k
        (coalgToTermOmega S.functor S.termCoalg s)) = cutW p k s := by
    intro k
    induction k with
    | zero =>
      intro s
      rw [cutW_zero]
      have h0 : cutToInit S.functor (Signature.nullaryPoint p) 0
          (coalgToTermOmega S.functor S.termCoalg s) =
          initIn S.functor 1 (Signature.nullaryPoint p) := rfl
      rw [h0]
      have h2 : initIn S.functor 1 (Signature.nullaryPoint p) =
          initialOmegaStr S.functor
            (S.functor.map (initIn S.functor 0) (Signature.nullaryPoint p)) :=
        ConcreteCategory.congr_hom (map_initIn_comp_initialOmegaStr S.functor 0).symm
          (Signature.nullaryPoint p)
      have h3 := ConcreteCategory.congr_hom
        (((isInitial_initialOmegaAlg S.functor).uniqueUpToIso S.isInitialInitAlg).hom).h
        (S.functor.map (initIn S.functor 0) (Signature.nullaryPoint p))
      have h4 : (polyInitIso S).hom
          (initialOmegaStr S.functor (S.functor.map (initIn S.functor 0)
            (Signature.nullaryPoint p))) =
          S.initAlg.str (S.functor.map (polyInitIso S).hom
            (S.functor.map (initIn S.functor 0) (Signature.nullaryPoint p))) := h3.symm
      rw [h2, h4]
      change WType.mk (β := S.toPFunctor.B) ⟨0, p⟩ (fun i ↦ _) =
        WType.mk (β := S.toPFunctor.B) ⟨0, p⟩ Fin.elim0
      congr 1
      funext i
      exact Fin.elim0 i
    | succ k ih =>
      intro s
      have hcomp : coalgToTermOmega S.functor S.termCoalg ≫
          cutToInit S.functor (Signature.nullaryPoint p) (k + 1) =
          S.termCoalg.str ≫
            S.functor.map (coalgToTermOmega S.functor S.termCoalg ≫
              cutToInit S.functor (Signature.nullaryPoint p) k) ≫
            initialOmegaStr S.functor := by
        have hA : coalgToTermOmega S.functor S.termCoalg ≫
              cutToInit S.functor (Signature.nullaryPoint p) (k + 1) =
            S.termCoalg.str ≫
              (S.functor.map (coalgToTermStep S.functor S.termCoalg k) ≫
                S.functor.map (iterStep S.functor (pointHom (Signature.nullaryPoint p)) k) ≫
                S.functor.map (initIn S.functor (k + 1))) ≫
              initialOmegaStr S.functor := by
          have h1 : coalgToTermOmega S.functor S.termCoalg ≫ termProj S.functor (k + 1) =
              S.termCoalg.str ≫ S.functor.map (coalgToTermStep S.functor S.termCoalg k) :=
            coalgToTermOmega_comp_termProj S.functor S.termCoalg (k + 1)
          have h2 : initIn S.functor (k + 2) =
              S.functor.map (initIn S.functor (k + 1)) ≫ initialOmegaStr S.functor :=
            (map_initIn_comp_initialOmegaStr S.functor (k + 1)).symm
          change coalgToTermOmega S.functor S.termCoalg ≫ termProj S.functor (k + 1) ≫
              S.functor.map (iterStep S.functor (pointHom (Signature.nullaryPoint p)) k) ≫
              initIn S.functor (k + 2) = _
          rw [← Category.assoc (coalgToTermOmega S.functor S.termCoalg), h1, h2]
          simp only [Category.assoc]
          rfl
        have hB : S.functor.map (coalgToTermStep S.functor S.termCoalg k) ≫
              S.functor.map (iterStep S.functor (pointHom (Signature.nullaryPoint p)) k) ≫
              S.functor.map (initIn S.functor (k + 1)) =
            S.functor.map (coalgToTermOmega S.functor S.termCoalg ≫
              cutToInit S.functor (Signature.nullaryPoint p) k) := by
          rw [← S.functor.map_comp, ← S.functor.map_comp, ← coalgToTermOmega_comp_termProj,
            cutToInit_eq]
          simp only [Category.assoc]
        rw [hA, hB]
      have hstep := ConcreteCategory.congr_hom hcomp s
      change (polyInitIso S).hom ((coalgToTermOmega S.functor S.termCoalg ≫
        cutToInit S.functor (Signature.nullaryPoint p) (k + 1)) s) = cutW p (k + 1) s
      rw [hstep, cutW_succ]
      have hhom := ConcreteCategory.congr_hom
        (((isInitial_initialOmegaAlg S.functor).uniqueUpToIso S.isInitialInitAlg).hom).h
        (S.functor.map (coalgToTermOmega S.functor S.termCoalg ≫
          cutToInit S.functor (Signature.nullaryPoint p) k) (PFunctor.M.dest s))
      have h5 : (polyInitIso S).hom (initialOmegaStr S.functor
          (S.functor.map (coalgToTermOmega S.functor S.termCoalg ≫
            cutToInit S.functor (Signature.nullaryPoint p) k) (PFunctor.M.dest s))) =
          S.initAlg.str (S.functor.map (polyInitIso S).hom
            (S.functor.map (coalgToTermOmega S.functor S.termCoalg ≫
              cutToInit S.functor (Signature.nullaryPoint p) k) (PFunctor.M.dest s))) := hhom.symm
      change (polyInitIso S).hom (initialOmegaStr S.functor
        (S.functor.map (coalgToTermOmega S.functor S.termCoalg ≫
          cutToInit S.functor (Signature.nullaryPoint p) k) (PFunctor.M.dest s))) =
        WType.mk (PFunctor.M.dest s).1 (fun i ↦ cutW p k ((PFunctor.M.dest s).2 i))
      rw [h5]
      change WType.mk (PFunctor.M.dest s).1
        (fun i ↦ (polyInitIso S).hom (cutToInit S.functor (Signature.nullaryPoint p) k
          (coalgToTermOmega S.functor S.termCoalg ((PFunctor.M.dest s).2 i)))) =
        WType.mk (PFunctor.M.dest s).1 (fun i ↦ cutW p k ((PFunctor.M.dest s).2 i))
      congr 1
      funext i
      exact ih ((PFunctor.M.dest s).2 i)
  have h1 := ConcreteCategory.congr_hom
    (cutOp_eq_cutToInit_comp_uBar S.functor (Signature.nullaryPoint p) n)
    (coalgToTermOmega S.functor S.termCoalg t)
  have h2 := congrArg ((polyInitIso S).inv ≫ uBar S.functor) (hmain n t)
  have h3 := ConcreteCategory.congr_hom (polyInitIso_inv_comp_uBar S) (cutW p n t)
  rw [polyTermIso_hom_eq_coalgToTermOmega] at h3
  have h4 : uBar S.functor (cutToInit S.functor (Signature.nullaryPoint p) n
      (coalgToTermOmega S.functor S.termCoalg t)) =
      ((polyInitIso S).inv ≫ uBar S.functor)
        ((polyInitIso S).hom (cutToInit S.functor (Signature.nullaryPoint p) n
          (coalgToTermOmega S.functor S.termCoalg t))) := by
    have hcancel := ConcreteCategory.congr_hom (polyInitIso S).hom_inv_id
      (cutToInit S.functor (Signature.nullaryPoint p) n (coalgToTermOmega S.functor S.termCoalg t))
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      congrArg (uBar S.functor) hcancel.symm
  exact h1.trans (h4.trans (h2.trans h3))

/-- Example 3.3(1) (`main.tex:305`): `ν H_Σ = M_Σ` (with the tree-cutting order from Section 2)
is order-isomorphic to `H_Σ^ω 1` (with the `ω`-chain cutting order from Theorem 3.2). -/
noncomputable def polyToOmegaOrderIso (S : Signature.{u}) (p : S.ops 0) :
    @OrderIso (PFunctor.M S.toPFunctor) (terminalOmegaLimit S.functor)
      (treeCutSystem S p).partialOrder.toLE
      (omegaLimitCutSystem S.functor (Signature.nullaryPoint p)).partialOrder.toLE where
  toEquiv := (polyTermIso S).toEquiv
  map_rel_iff' {s t} := by
    change (omegaLimitCutSystem S.functor (Signature.nullaryPoint p)).le
        ((polyTermIso S).hom s) ((polyTermIso S).hom t) ↔
      (treeCutSystem S p).le s t
    simp only [CutSystem.le_iff, omegaLimitCutSystem_cut, treeCutSystem_cut, poly_cutOp_eq_cutM]
    constructor
    · rintro (h | ⟨n, hn⟩)
      · exact Or.inl ((polyTermIso S).toEquiv.injective h)
      · exact Or.inr ⟨n, (polyTermIso S).toEquiv.injective hn⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨n, rfl⟩

end Papers.arxiv_1906_11166
