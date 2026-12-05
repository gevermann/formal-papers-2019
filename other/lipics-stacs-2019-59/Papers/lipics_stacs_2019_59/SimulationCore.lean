module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "A ZPP ${ }^{\text {NP
   }[1]}$ Lifting Theorem", lipics-stacs-2019-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.59. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_59.SimulationHelpers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core combinators, arithmetic bounds, and inductive bundle for Lemma 10

This module provides the foundational infrastructure for the unconditional proof of Lemma 10:
1. Structural leaf membership (`leafMem`, `randLeafMem`), `RandDT.map`, and `toOptTranscript`.
2. Protocol and `RandDT` combinators (`protoMapUnit`, `assignUpdateList`, `bobQueryAssign`,
   `randQueryAssign`, `switchPrefix`, and `aliceSwitch` lemmas).
3. Numerical and potential helpers (`logb2_le_ten_rpow`, `root_bob_deficiency_bound`,
   `root_tv_error_small`, `projDeficiency_nonneg_of_fixed`, `projDeficiency_peel_step`,
   `deficiency_filter_le`).
4. The inductive simulation bundle `SimData`, the base case `simStepOutput`, and conditioning
   identities `slice_bob_bind_eq`, `slice_partition_bind_eq`, `isTVClose_one`.
-/

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Probability Finset

/-! ### Structural leaf membership and `RandDT.map` -/

section LeafMembership

/-- `leafMem b t` holds when `b` appears at some structural leaf of the decision tree `t`. -/
@[expose] public def leafMem {ι β : Type*} (b : β) : DecisionTree ι β → Prop
  | .leaf b' => b = b'
  | .node _ t₀ t₁ => leafMem b t₀ ∨ leafMem b t₁

public theorem leafMem_eval {ι β : Type*} (t : DecisionTree ι β) (z : ι → Bool) :
    leafMem (t.eval z) t := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval_node, leafMem]
    cases z i
    · exact Or.inl ih₀
    · exact Or.inr ih₁

public theorem leafMem_map_iff {ι β γ : Type*} (f : β → γ) (t : DecisionTree ι β) (c : γ) :
    leafMem c (t.map f) ↔ ∃ b, leafMem b t ∧ f b = c := by
  induction t with
  | leaf b =>
    simp only [DecisionTree.map, leafMem]
    exact ⟨fun h => ⟨b, rfl, h.symm⟩, fun ⟨_, hb, hfc⟩ => by subst hb; exact hfc.symm⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.map, leafMem, ih₀, ih₁]
    exact ⟨fun h => h.elim (fun ⟨b, hb, hfc⟩ => ⟨b, Or.inl hb, hfc⟩)
        (fun ⟨b, hb, hfc⟩ => ⟨b, Or.inr hb, hfc⟩),
      fun ⟨b, hb, hfc⟩ => hb.elim (fun h => Or.inl ⟨b, h, hfc⟩) (fun h => Or.inr ⟨b, h, hfc⟩)⟩

/-- `randLeafMem b T` holds when `b` appears at some structural leaf of `T : RandDT n β`. -/
@[expose] public def randLeafMem {n : ℕ} {β : Type*} (b : β) : RandDT n β → Prop
  | .leaf b' => b = b'
  | .query _ t₀ t₁ => randLeafMem b t₀ ∨ randLeafMem b t₁
  | .branch _ _ _ sub => ∃ j, randLeafMem b (sub j)

public theorem leafMem_of_mem_toPMF_support {n : ℕ} {β : Type*} (T : RandDT n β)
    {d : DecisionTree (Fin n) β} (hd : d ∈ T.toPMF.support) {b : β} (hb : leafMem b d) :
    randLeafMem b T := by
  induction T generalizing d with
  | leaf b' =>
    simp only [RandDT.toPMF_leaf, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd; exact hb
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [RandDT.toPMF_query, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hd
    obtain ⟨d₀, hd₀, d₁, hd₁, rfl⟩ := hd
    rcases hb with h0 | h1
    · exact Or.inl (ih₀ hd₀ h0)
    · exact Or.inr (ih₁ hd₁ h1)
  | branch w hw hsum sub ih =>
    simp only [RandDT.toPMF_branch, PMF.mem_support_bind_iff] at hd
    obtain ⟨j, _, hdj⟩ := hd
    exact ⟨j, ih j hdj hb⟩

/-- Relabeling leaves of a probabilistic decision tree. -/
@[expose] public def RandDT.map {n : ℕ} {β γ : Type*} (f : β → γ) : RandDT n β → RandDT n γ
  | .leaf b => .leaf (f b)
  | .query i t₀ t₁ => .query i (t₀.map f) (t₁.map f)
  | .branch w hw hsum sub => .branch w hw hsum fun j => (sub j).map f

public theorem RandDT.depth_map {n : ℕ} {β γ : Type*} (f : β → γ) (T : RandDT n β) :
    (T.map f).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | query _ _ _ ih₀ ih₁ => simp [RandDT.map, RandDT.depth_query, ih₀, ih₁]
  | branch _ _ _ _ ih => simp [RandDT.map, RandDT.depth_branch, ih]

public theorem RandDT.evalPMF_map {n : ℕ} {β γ : Type*} (f : β → γ) (T : RandDT n β)
    (z : Fin n → Bool) :
    (T.map f).evalPMF z = (T.evalPMF z).map f := by
  induction T with
  | leaf b => simp [RandDT.map, RandDT.evalPMF_leaf]
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [RandDT.map, RandDT.evalPMF_query]
    cases z i <;> simp [ih₀, ih₁]
  | branch w hw hsum sub ih =>
    simp only [RandDT.map, RandDT.evalPMF_branch, PMF.map_bind, ih]

public theorem randLeafMem_map_iff {n : ℕ} {β γ : Type*} (f : β → γ) (T : RandDT n β) (c : γ) :
    randLeafMem c (T.map f) ↔ ∃ b, randLeafMem b T ∧ f b = c := by
  induction T with
  | leaf b =>
    simp only [RandDT.map, randLeafMem]
    exact ⟨fun h => ⟨b, rfl, h.symm⟩, fun ⟨_, hb, hfc⟩ => by subst hb; exact hfc.symm⟩
  | query _ _ _ ih₀ ih₁ =>
    simp only [RandDT.map, randLeafMem, ih₀, ih₁]
    exact ⟨fun h => h.elim (fun ⟨b, hb, hfc⟩ => ⟨b, Or.inl hb, hfc⟩)
        (fun ⟨b, hb, hfc⟩ => ⟨b, Or.inr hb, hfc⟩),
      fun ⟨b, hb, hfc⟩ => hb.elim (fun h => Or.inl ⟨b, h, hfc⟩) (fun h => Or.inr ⟨b, h, hfc⟩)⟩
  | branch _ _ _ _ ih =>
    simp only [RandDT.map, randLeafMem, ih]
    exact ⟨fun ⟨j, b, hb, hfc⟩ => ⟨b, ⟨j, hb⟩, hfc⟩, fun ⟨b, ⟨j, hb⟩, hfc⟩ => ⟨j, b, hb, hfc⟩⟩

/-- Map an `Option (List Bool)` into `Option (ProtoTranscript pBar)`. -/
@[expose] public noncomputable def toOptTranscript {X Y β : Type*} (pBar : Protocol X Y β) :
    Option (List Bool) → Option (ProtoTranscript pBar)
  | none => none
  | some t =>
    if h : t ∈ protoLeafPaths pBar then some ⟨t, h⟩ else none

end LeafMembership

/-! ### Protocol and `RandDT` assignment-query combinators -/

section Combinators

/-- Replace all output labels of a protocol with `Unit`. -/
@[expose] public def protoMapUnit {X Y α : Type*} : Protocol X Y α → Protocol X Y Unit
  | .output _ => .output ()
  | .alice s p₀ p₁ => .alice s (protoMapUnit p₀) (protoMapUnit p₁)
  | .bob s p₀ p₁ => .bob s (protoMapUnit p₀) (protoMapUnit p₁)

public theorem protoLeafPaths_mapUnit {X Y α : Type*} (p : Protocol X Y α) :
    protoLeafPaths (protoMapUnit p) = protoLeafPaths p := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [protoMapUnit, protoLeafPaths_alice, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [protoMapUnit, protoLeafPaths_bob, ih₀, ih₁]

public theorem protoRectAux_mapUnit {X Y α : Type*} [DecidableEq X] [DecidableEq Y]
    (p : Protocol X Y α) (A : Finset X) (B : Finset Y) (t : List Bool) :
    protoRectAux (protoMapUnit p) A B t = protoRectAux p A B t := by
  induction p generalizing A B t with
  | output _ => cases t <;> rfl
  | alice _ _ _ ih₀ ih₁ =>
    cases t with
    | nil => rfl
    | cons b t' => cases b <;> simp [protoMapUnit, protoRectAux_alice_false,
      protoRectAux_alice_true, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ =>
    cases t with
    | nil => rfl
    | cons b t' => cases b <;> simp [protoMapUnit, protoRectAux_bob_false, protoRectAux_bob_true,
      ih₀, ih₁]

public theorem isRefinementOn_mapUnit {X Y α : Type*} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (p : Protocol X Y α) :
    IsRefinementOn A B (protoMapUnit p) p := by
  intro t ht
  rw [protoLeafPaths_mapUnit] at ht
  exact ⟨t, ht, by rw [protoRectAux_mapUnit], by rw [protoRectAux_mapUnit]⟩

public theorem protoRectAux_mono {X Y α : Type*} [DecidableEq X] [DecidableEq Y]
    (p : Protocol X Y α) {A₁ A₂ : Finset X} {B₁ B₂ : Finset Y}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (t : List Bool) :
    (protoRectAux p A₁ B₁ t).1 ⊆ (protoRectAux p A₂ B₂ t).1 ∧
    (protoRectAux p A₁ B₁ t).2 ⊆ (protoRectAux p A₂ B₂ t).2 := by
  induction p generalizing A₁ A₂ B₁ B₂ t with
  | output _ => cases t <;> simp [protoRectAux_output_nil, protoRectAux_output_cons, hA, hB]
  | alice s _ _ ih₀ ih₁ =>
    cases t with
    | nil => simp [protoRectAux_alice_nil]
    | cons b t' =>
      cases b
      · exact ih₀ (filter_subset_filter _ hA) hB t'
      · exact ih₁ (filter_subset_filter _ hA) hB t'
  | bob s _ _ ih₀ ih₁ =>
    cases t with
    | nil => simp [protoRectAux_bob_nil]
    | cons b t' =>
      cases b
      · exact ih₀ hA (filter_subset_filter _ hB) t'
      · exact ih₁ hA (filter_subset_filter _ hB) t'

/-- Update a partial assignment `ρ` along a list of coordinates `I` using values from `z`. -/
@[expose] public def assignUpdateList {n : ℕ} :
    List (Fin n) → PartialAssignment n → (Fin n → Bool) → PartialAssignment n
  | [], ρ, _ => ρ
  | i :: rest, ρ, z => assignUpdateList rest (Function.update ρ i (some (z i))) z

public theorem assignUpdateList_apply {n : ℕ} (I : List (Fin n)) (ρ : PartialAssignment n)
    (z : Fin n → Bool) (j : Fin n) :
    assignUpdateList I ρ z j = if j ∈ I then some (z j) else ρ j := by
  induction I generalizing ρ with
  | nil => simp [assignUpdateList]
  | cons i rest ih =>
    simp only [assignUpdateList, ih, List.mem_cons]
    by_cases hjr : j ∈ rest
    · simp [hjr]
    · by_cases hji : j = i
      · subst hji; simp [hjr]
      · simp [hjr, hji, Function.update_of_ne]

public theorem assignUpdateList_eq_extendAssign {n : ℕ} (I : List (Fin n))
    (ρ : PartialAssignment n) (z : Fin n → Bool) :
    assignUpdateList I ρ z = extendAssign ρ I.toFinset z := by
  funext j
  simp [assignUpdateList_apply, extendAssign_apply]

/-- Bob queries pointer bits `y i (α i)` for `i ∈ I`, updating `σ` and continuing with `cont`. -/
@[expose] public def bobQueryAssign {n m : ℕ} {β : Type*} :
    List (Fin n) → (Fin n → Fin m) → PartialAssignment n →
      (PartialAssignment n → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β) →
      Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β
  | [], _, σ, cont => cont σ
  | i :: rest, α, σ, cont =>
    Protocol.bob (fun y => y i (α i))
      (bobQueryAssign rest α (Function.update σ i (some false)) cont)
      (bobQueryAssign rest α (Function.update σ i (some true)) cont)

public theorem protoTrace_bobQueryAssign {n m : ℕ} {β : Type*}
    (I : List (Fin n)) (α : Fin n → Fin m) (σ : PartialAssignment n)
    (cont : PartialAssignment n → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β)
    (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    protoTrace (bobQueryAssign I α σ cont) x y =
      I.map (fun i => y i (α i)) ++
        protoTrace (cont (assignUpdateList I σ fun i => y i (α i))) x y := by
  induction I generalizing σ with
  | nil => rfl
  | cons i rest ih =>
    simp only [bobQueryAssign, protoTrace_bob, List.map_cons, List.cons_append, assignUpdateList]
    cases y i (α i) <;> simp [ih]

public theorem protoLeafPaths_bobQueryAssign_mem {n m : ℕ} {β : Type*}
    (I : List (Fin n)) (α : Fin n → Fin m) (σ : PartialAssignment n)
    (cont : PartialAssignment n → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β)
    (z : Fin n → Bool) {t : List Bool}
    (ht : t ∈ protoLeafPaths (cont (assignUpdateList I σ z))) :
    I.map z ++ t ∈ protoLeafPaths (bobQueryAssign I α σ cont) := by
  induction I generalizing σ with
  | nil => simpa [bobQueryAssign, assignUpdateList] using ht
  | cons i rest ih =>
    simp only [bobQueryAssign, protoLeafPaths_bob, List.map_cons, List.cons_append,
      mem_union, mem_image]
    simp only [assignUpdateList] at ht
    cases hz : z i with
    | false =>
      rw [hz] at ht
      exact Or.inl ⟨_, ih _ ht, rfl⟩
    | true =>
      rw [hz] at ht
      exact Or.inr ⟨_, ih _ ht, rfl⟩

public theorem protoRectAux_bobQueryAssign {n m : ℕ} {β : Type*}
    (I : List (Fin n)) (α : Fin n → Fin m) (σ : PartialAssignment n)
    (cont : PartialAssignment n → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β)
    (A : Finset (Fin n → Fin m)) (B : Finset (Fin n → Fin m → Bool))
    (z : Fin n → Bool) (t : List Bool) :
    protoRectAux (bobQueryAssign I α σ cont) A B (I.map z ++ t) =
      protoRectAux (cont (assignUpdateList I σ z)) A
        (B.filter fun y => ∀ i ∈ I, y i (α i) = z i) t := by
  induction I generalizing σ B with
  | nil => simp [bobQueryAssign, assignUpdateList]
  | cons i rest ih =>
    simp only [bobQueryAssign, List.map_cons, List.cons_append, assignUpdateList]
    have hfilt : (B.filter fun y => y i (α i) = z i).filter
        (fun y => ∀ j ∈ rest, y j (α j) = z j) =
        B.filter fun y => ∀ j ∈ i :: rest, y j (α j) = z j := by
      ext y
      simp only [mem_filter, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    cases hz : z i with
    | false =>
      simp only [protoRectAux_bob_false, ih]
      congr 1; simpa [hz] using hfilt
    | true =>
      simp only [protoRectAux_bob_true, ih]
      congr 1; simpa [hz] using hfilt

public theorem isRefinementOn_bobQueryAssign {n m : ℕ} {α β : Type*}
    (I : List (Fin n)) (hnd : I.Nodup) (ptr : Fin n → Fin m) (σ : PartialAssignment n)
    (cont : PartialAssignment n → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β)
    (A : Finset (Fin n → Fin m)) (B : Finset (Fin n → Fin m → Bool))
    (p : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α)
    (hcont : ∀ z : Fin n → Bool,
      IsRefinementOn A (B.filter fun y => ∀ i ∈ I, y i (ptr i) = z i)
        (cont (assignUpdateList I σ z)) p) :
    IsRefinementOn A B (bobQueryAssign I ptr σ cont) p := by
  induction I generalizing σ B with
  | nil =>
    simpa [bobQueryAssign, assignUpdateList] using hcont (fun _ => false)
  | cons i rest ih =>
    obtain ⟨hi_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd
    intro t ht
    simp only [bobQueryAssign, protoLeafPaths_bob, mem_union, mem_image] at ht
    rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · have hrec := ih hnd_rest (Function.update σ i (some false))
        (B.filter fun y => y i (ptr i) = false) (fun z => by
          have hz := hcont (Function.update z i false)
          have hupd : assignUpdateList rest (Function.update σ i (some false)) z =
              assignUpdateList (i :: rest) σ (Function.update z i false) := by
            simp only [assignUpdateList, Function.update_self]
            funext j
            rw [assignUpdateList_apply, assignUpdateList_apply]
            by_cases hj : j ∈ rest
            · have hne : j ≠ i := fun h => hi_not_mem (h ▸ hj)
              simp [hj, Function.update_of_ne hne]
            · simp [hj]
          have hbf : ((B.filter fun y => y i (ptr i) = false).filter
              fun y => ∀ j ∈ rest, y j (ptr j) = z j) =
              B.filter fun y => ∀ j ∈ i :: rest, y j (ptr j) = Function.update z i false j := by
            ext y
            simp only [mem_filter, List.mem_cons, forall_eq_or_imp, Function.update_self]
            constructor
            · rintro ⟨⟨hyB, hyi⟩, hyr⟩
              refine ⟨hyB, hyi, fun j hj => ?_⟩
              have hne : j ≠ i := fun h => hi_not_mem (h ▸ hj)
              rw [Function.update_of_ne hne]; exact hyr j hj
            · rintro ⟨hyB, hyi, hyr⟩
              refine ⟨⟨hyB, hyi⟩, fun j hj => ?_⟩
              have hne : j ≠ i := fun h => hi_not_mem (h ▸ hj)
              simpa [Function.update_of_ne hne] using hyr j hj
          rw [hupd, hbf]; exact hz)
      obtain ⟨t'', ht'', hsub1, hsub2⟩ := hrec t' ht'
      simp only [bobQueryAssign, protoRectAux_bob_false]
      exact ⟨t'', ht'',
        hsub1.trans (protoRectAux_mono p subset_rfl (filter_subset _ _) t'').1,
        hsub2.trans (protoRectAux_mono p subset_rfl (filter_subset _ _) t'').2⟩
    · have hrec := ih hnd_rest (Function.update σ i (some true))
        (B.filter fun y => y i (ptr i) = true) (fun z => by
          have hz := hcont (Function.update z i true)
          have hupd : assignUpdateList rest (Function.update σ i (some true)) z =
              assignUpdateList (i :: rest) σ (Function.update z i true) := by
            simp only [assignUpdateList, Function.update_self]
            funext j
            rw [assignUpdateList_apply, assignUpdateList_apply]
            by_cases hj : j ∈ rest
            · have hne : j ≠ i := fun h => hi_not_mem (h ▸ hj)
              simp [hj, Function.update_of_ne hne]
            · simp [hj]
          have hbf : ((B.filter fun y => y i (ptr i) = true).filter
              fun y => ∀ j ∈ rest, y j (ptr j) = z j) =
              B.filter fun y => ∀ j ∈ i :: rest, y j (ptr j) = Function.update z i true j := by
            ext y
            simp only [mem_filter, List.mem_cons, forall_eq_or_imp, Function.update_self]
            constructor
            · rintro ⟨⟨hyB, hyi⟩, hyr⟩
              refine ⟨hyB, hyi, fun j hj => ?_⟩
              have hne : j ≠ i := fun h => hi_not_mem (h ▸ hj)
              rw [Function.update_of_ne hne]; exact hyr j hj
            · rintro ⟨hyB, hyi, hyr⟩
              refine ⟨⟨hyB, hyi⟩, fun j hj => ?_⟩
              have hne : j ≠ i := fun h => hi_not_mem (h ▸ hj)
              simpa [Function.update_of_ne hne] using hyr j hj
          rw [hupd, hbf]; exact hz)
      obtain ⟨t'', ht'', hsub1, hsub2⟩ := hrec t' ht'
      simp only [bobQueryAssign, protoRectAux_bob_true]
      exact ⟨t'', ht'',
        hsub1.trans (protoRectAux_mono p subset_rfl (filter_subset _ _) t'').1,
        hsub2.trans (protoRectAux_mono p subset_rfl (filter_subset _ _) t'').2⟩

/-- `RandDT` version of `bobQueryAssign`: queries `i ∈ I`, updating `σ` and continuing. -/
@[expose] public def randQueryAssign {n : ℕ} {β : Type*} :
    List (Fin n) → PartialAssignment n → (PartialAssignment n → RandDT n β) → RandDT n β
  | [], σ, cont => cont σ
  | i :: rest, σ, cont =>
    RandDT.query i
      (randQueryAssign rest (Function.update σ i (some false)) cont)
      (randQueryAssign rest (Function.update σ i (some true)) cont)

public theorem randQueryAssign_depth {n : ℕ} {β : Type*} (I : List (Fin n)) (hnd : I.Nodup)
    (σ : PartialAssignment n) (cont : PartialAssignment n → RandDT n β) (d : ℕ)
    (hd : ∀ z : Fin n → Bool, (cont (assignUpdateList I σ z)).depth ≤ d) :
    (randQueryAssign I σ cont).depth ≤ I.length + d := by
  induction I generalizing σ with
  | nil => simpa [randQueryAssign, assignUpdateList] using hd (fun _ => false)
  | cons i rest ih =>
    obtain ⟨hi_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd
    simp only [randQueryAssign, RandDT.depth_query, List.length_cons]
    have h0 := ih hnd_rest (Function.update σ i (some false)) fun z => by
      have hupd : assignUpdateList rest (Function.update σ i (some false)) z =
          assignUpdateList (i :: rest) σ (Function.update z i false) := by
        simp only [assignUpdateList, Function.update_self]
        funext j; rw [assignUpdateList_apply, assignUpdateList_apply]
        by_cases hj : j ∈ rest
        · have hne : j ≠ i := fun h => hi_not_mem (h ▸ hj)
          simp [hj, Function.update_of_ne hne]
        · simp [hj]
      rw [hupd]; exact hd _
    have h1 := ih hnd_rest (Function.update σ i (some true)) fun z => by
      have hupd : assignUpdateList rest (Function.update σ i (some true)) z =
          assignUpdateList (i :: rest) σ (Function.update z i true) := by
        simp only [assignUpdateList, Function.update_self]
        funext j; rw [assignUpdateList_apply, assignUpdateList_apply]
        by_cases hj : j ∈ rest
        · have hne : j ≠ i := fun h => hi_not_mem (h ▸ hj)
          simp [hj, Function.update_of_ne hne]
        · simp [hj]
      rw [hupd]; exact hd _
    omega

public theorem randQueryAssign_evalPMF {n : ℕ} {β : Type*} (I : List (Fin n))
    (σ : PartialAssignment n) (cont : PartialAssignment n → RandDT n β) (z : Fin n → Bool) :
    (randQueryAssign I σ cont).evalPMF z = (cont (assignUpdateList I σ z)).evalPMF z := by
  induction I generalizing σ with
  | nil => rfl
  | cons i rest ih =>
    simp only [randQueryAssign, RandDT.evalPMF_query, assignUpdateList]
    cases z i <;> simp [ih]

public theorem randLeafMem_randQueryAssign {n : ℕ} {β : Type*} (I : List (Fin n)) (hnd : I.Nodup)
    (σ : PartialAssignment n) (cont : PartialAssignment n → RandDT n β) (b : β) :
    randLeafMem b (randQueryAssign I σ cont) →
      ∃ z : Fin n → Bool, randLeafMem b (cont (assignUpdateList I σ z)) := by
  induction I generalizing σ with
  | nil => intro h; exact ⟨fun _ => false, h⟩
  | cons i rest ih =>
    obtain ⟨hi_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd
    intro h
    rcases h with h0 | h1
    · obtain ⟨z, hz⟩ := ih hnd_rest _ h0
      refine ⟨Function.update z i false, ?_⟩
      have hupd : assignUpdateList rest (Function.update σ i (some false)) z =
          assignUpdateList (i :: rest) σ (Function.update z i false) := by
        simp only [assignUpdateList, Function.update_self]
        funext j; rw [assignUpdateList_apply, assignUpdateList_apply]
        by_cases hj : j ∈ rest
        · have hne : j ≠ i := fun h => hi_not_mem (h ▸ hj)
          simp [hj, Function.update_of_ne hne]
        · simp [hj]
      rwa [← hupd]
    · obtain ⟨z, hz⟩ := ih hnd_rest _ h1
      refine ⟨Function.update z i true, ?_⟩
      have hupd : assignUpdateList rest (Function.update σ i (some true)) z =
          assignUpdateList (i :: rest) σ (Function.update z i true) := by
        simp only [assignUpdateList, Function.update_self]
        funext j; rw [assignUpdateList_apply, assignUpdateList_apply]
        by_cases hj : j ∈ rest
        · have hne : j ≠ i := fun h => hi_not_mem (h ▸ hj)
          simp [hj, Function.update_of_ne hne]
        · simp [hj]
      rwa [← hupd]

/-- Transcript prefix of the `j`-th branch in `aliceSwitch`: `j` `false`s followed by `true`. -/
@[expose] public def switchPrefix (j : ℕ) : List Bool :=
  List.replicate j false ++ [true]

public theorem switchPrefix_injective {j₁ j₂ : ℕ} {t₁ t₂ : List Bool}
    (h : switchPrefix j₁ ++ t₁ = switchPrefix j₂ ++ t₂) : j₁ = j₂ ∧ t₁ = t₂ := by
  induction j₁ generalizing j₂ with
  | zero =>
    cases j₂ with
    | zero => simpa [switchPrefix] using h
    | succ j₂' => simp [switchPrefix, List.replicate_succ] at h
  | succ j₁' ih =>
    cases j₂ with
    | zero => simp [switchPrefix, List.replicate_succ] at h
    | succ j₂' =>
      simp only [switchPrefix, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hj, ht⟩ := ih h
      exact ⟨by omega, ht⟩

public theorem protoTrace_aliceSwitch_get {X Y β : Type*} [DecidableEq X]
    (cases : List (Finset X × Protocol X Y β)) (fb : Protocol X Y β)
    (hPW : cases.Pairwise fun a b => Disjoint a.1 b.1)
    {j : ℕ} (hj : j < cases.length) {x : X} (hx : x ∈ (cases[j]'hj).1) (y : Y) :
    protoTrace (aliceSwitch cases fb) x y =
      switchPrefix j ++ protoTrace (cases[j]'hj).2 x y := by
  induction cases generalizing j with
  | nil => cases hj
  | cons hd rest ih =>
    cases j with
    | zero =>
      simp only [aliceSwitch_cons, protoTrace_alice, switchPrefix, List.replicate_zero,
        List.nil_append,
        List.singleton_append, List.getElem_cons_zero] at hx ⊢
      simp [hx]
    | succ j' =>
      simp only [List.getElem_cons_succ] at hx
      have hdisj : Disjoint hd.1 (rest[j']'(Nat.lt_of_succ_lt_succ hj)).1 :=
        (List.pairwise_cons.mp hPW).1 _ (List.getElem_mem _)
      have hnot : x ∉ hd.1 := disjoint_right.mp hdisj hx
      simp only [aliceSwitch_cons, protoTrace_alice, hnot, decide_false, Bool.false_eq_true,
        ↓reduceIte,
        switchPrefix, List.replicate_succ, List.cons_append, List.getElem_cons_succ]
      congr 1
      exact ih (List.pairwise_cons.mp hPW).2 (Nat.lt_of_succ_lt_succ hj) hx

public theorem protoLeafPaths_aliceSwitch_get {X Y β : Type*} [DecidableEq X]
    (cases : List (Finset X × Protocol X Y β)) (fb : Protocol X Y β)
    {j : ℕ} (hj : j < cases.length) {t : List Bool}
    (ht : t ∈ protoLeafPaths (cases[j]'hj).2) :
    switchPrefix j ++ t ∈ protoLeafPaths (aliceSwitch cases fb) := by
  induction cases generalizing j with
  | nil => cases hj
  | cons hd rest ih =>
    cases j with
    | zero =>
      simp only [aliceSwitch_cons, protoLeafPaths_alice, switchPrefix, List.replicate_zero,
        List.nil_append,
        List.singleton_append, mem_union, mem_image, List.getElem_cons_zero] at ht ⊢
      exact Or.inr ⟨t, ht, rfl⟩
    | succ j' =>
      simp only [aliceSwitch_cons, protoLeafPaths_alice, switchPrefix, List.replicate_succ,
        List.cons_append,
        mem_union, mem_image, List.getElem_cons_succ] at ht ⊢
      exact Or.inl ⟨_, ih (Nat.lt_of_succ_lt_succ hj) ht, rfl⟩

public theorem protoRectAux_aliceSwitch_get {X Y β : Type*} [DecidableEq X] [DecidableEq Y]
    (cases : List (Finset X × Protocol X Y β)) (fb : Protocol X Y β)
    (A : Finset X) (B : Finset Y)
    (hsub : ∀ c ∈ cases, c.1 ⊆ A) (hPW : cases.Pairwise fun a b => Disjoint a.1 b.1)
    {j : ℕ} (hj : j < cases.length) (t : List Bool) :
    protoRectAux (aliceSwitch cases fb) A B (switchPrefix j ++ t) =
      protoRectAux (cases[j]'hj).2 (cases[j]'hj).1 B t := by
  induction cases generalizing A j with
  | nil => cases hj
  | cons hd rest ih =>
    cases j with
    | zero =>
      simp only [aliceSwitch_cons, switchPrefix, List.replicate_zero, List.nil_append,
        List.singleton_append, protoRectAux_alice_true, List.getElem_cons_zero]
      have hfeq : A.filter (fun x => decide (x ∈ hd.1) = true) = hd.1 := by
        ext x; simp only [mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hsub hd List.mem_cons_self h, h⟩⟩
      rw [hfeq]
    | succ j' =>
      simp only [aliceSwitch_cons, switchPrefix, List.replicate_succ, List.cons_append,
        protoRectAux_alice_false,
        List.getElem_cons_succ]
      have hrest_sub : ∀ c ∈ rest, c.1 ⊆ A.filter (fun x => decide (x ∈ hd.1) = false) :=
        fun c hc => by
          intro x hxc
          have hdisj := (List.pairwise_cons.mp hPW).1 c hc
          exact mem_filter.mpr ⟨hsub c (List.mem_cons_of_mem _ hc) hxc,
            by simp [disjoint_right.mp hdisj hxc]⟩
      exact ih (A.filter fun x => decide (x ∈ hd.1) = false) hrest_sub
        (List.pairwise_cons.mp hPW).2 (Nat.lt_of_succ_lt_succ hj)

public theorem isRefinementOn_aliceSwitch {X Y α β : Type*} [DecidableEq X] [DecidableEq Y]
    (cases : List (Finset X × Protocol X Y β)) (fb : Protocol X Y β)
    (A : Finset X) (B : Finset Y) (p : Protocol X Y α)
    (hsub : ∀ c ∈ cases, c.1 ⊆ A) (hPW : cases.Pairwise fun a b => Disjoint a.1 b.1)
    (hcases : ∀ c ∈ cases, IsRefinementOn c.1 B c.2 p)
    (hfb : ∀ A', A' ⊆ A → IsRefinementOn A' B fb p) :
    IsRefinementOn A B (aliceSwitch cases fb) p := by
  induction cases generalizing A with
  | nil => exact hfb A subset_rfl
  | cons hd rest ih =>
    intro t ht
    simp only [aliceSwitch_cons, protoLeafPaths_alice, mem_union, mem_image] at ht
    rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · have hA' : A.filter (fun x => decide (x ∈ hd.1) = false) ⊆ A := filter_subset _ _
      have hrest_sub : ∀ c ∈ rest,
          c.1 ⊆ A.filter (fun x => decide (x ∈ hd.1) = false) := fun c hc =>
        fun x hxc => mem_filter.mpr ⟨hsub c (List.mem_cons_of_mem _ hc) hxc,
          by simp [disjoint_right.mp ((List.pairwise_cons.mp hPW).1 c hc) hxc]⟩
      have hrec := ih (A.filter fun x => decide (x ∈ hd.1) = false) hrest_sub
        (List.pairwise_cons.mp hPW).2 (fun c hc => hcases c (List.mem_cons_of_mem _ hc))
        (fun A'' hA'' => hfb A'' (hA''.trans hA'))
      obtain ⟨t'', ht'', h1, h2⟩ := hrec t' ht'
      simp only [aliceSwitch_cons, protoRectAux_alice_false]
      exact ⟨t'', ht'', h1.trans (protoRectAux_mono p hA' subset_rfl t'').1,
        h2.trans (protoRectAux_mono p hA' subset_rfl t'').2⟩
    · have hfeq : A.filter (fun x => decide (x ∈ hd.1) = true) = hd.1 := by
        ext x; simp only [mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hsub hd List.mem_cons_self h, h⟩⟩
      obtain ⟨t'', ht'', h1, h2⟩ := hcases hd List.mem_cons_self t' ht'
      simp only [aliceSwitch_cons, protoRectAux_alice_true, hfeq]
      have hmono := protoRectAux_mono p (hsub hd List.mem_cons_self) (subset_rfl (a := B)) t''
      exact ⟨t'', ht'', h1.trans hmono.1, h2.trans hmono.2⟩

end Combinators

/-! ### Numerical and potential helpers for Lemma 10 -/

section Arithmetic

public theorem logb2_le_ten_rpow {n : ℕ} (hn : 1024 ≤ n) :
    Real.logb 2 n ≤ 10 * ((n : ℝ) / 1024) ^ (1 / 4 : ℝ) := by
  have hq_ge : (1 : ℝ) ≤ (n : ℝ) / 1024 := by
    rw [one_le_div (by norm_num)]; exact_mod_cast hn
  have hq_pos : (0 : ℝ) < (n : ℝ) / 1024 := by positivity
  set t := ((n : ℝ) / 1024) ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hq_pos _
  have ht_ge : 1 ≤ t := Real.one_le_rpow hq_ge (by norm_num)
  have hlog_n : Real.log (n : ℝ) = 10 * Real.log 2 + 4 * Real.log t := by
    have h1 : (n : ℝ) = (2 : ℝ) ^ (10 : ℕ) * ((n : ℝ) / 1024) := by ring
    have h2 : Real.log ((n : ℝ) / 1024) = 4 * Real.log t := by
      rw [Real.log_rpow hq_pos]; ring
    rw [h1, Real.log_mul (by norm_num) hq_pos.ne', Real.log_pow, h2]; push_cast; rfl
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb, hlog_n, div_le_iff₀ (Real.log_pos (by norm_num))]
  have h4 : 4 * Real.log t ≤ 4 * (t - 1) := by linarith
  have h6 : 4 * (t - 1) ≤ 6 * Real.log 2 * (t - 1) := by nlinarith
  nlinarith

public theorem root_bob_deficiency_bound {n m c : ℕ} (hn : 1024 ≤ n) (hm : m = n ^ 30)
    (hc : (c : ℝ) ≤ (n : ℝ) * Real.logb 2 m) :
    5 * (c : ℝ) * Real.logb 2 n + (c : ℝ) + (n : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq_ge : (1 : ℝ) ≤ (n : ℝ) / 1024 := by
    rw [one_le_div (by norm_num)]; exact_mod_cast hn
  have hq_pos : (0 : ℝ) < (n : ℝ) / 1024 := by positivity
  have hlogm : Real.logb 2 m = 30 * Real.logb 2 n := by
    rw [hm, Nat.cast_pow, Real.logb_pow]; ring
  rw [hlogm] at hc
  set L := Real.logb 2 n
  have hL_nn : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  set t := ((n : ℝ) / 1024) ^ (1 / 4 : ℝ)
  have ht_ge : 1 ≤ t := Real.one_le_rpow hq_ge (by norm_num)
  have hL_le : L ≤ 10 * t := logb2_le_ten_rpow hn
  have hnt : (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) * (32768 * t ^ 6) := by
    have ht6 : t ^ 6 = ((n : ℝ) / 1024) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast t 6, ← Real.rpow_mul hq_pos.le]; norm_num
    have h1024 : (1024 : ℝ) ^ (3 / 2 : ℝ) = 32768 := by
      have : (1024 : ℝ) = (32 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast (32 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [ht6, Real.div_rpow hn_pos.le (by norm_num), h1024]
    have hmul : (n : ℝ) * ((n : ℝ) ^ (3 / 2 : ℝ)) = (n : ℝ) ^ (5 / 2 : ℝ) := by
      calc (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + 3 / 2) := (Real.rpow_add hn_pos 1 (3 / 2)).symm
        _ = (n : ℝ) ^ (5 / 2 : ℝ) := by norm_num
    field_simp; linarith
  have hpoly : 150 * L ^ 2 + 30 * L + 1 ≤ 32768 * t ^ 6 := by
    have h1 : L ^ 2 ≤ 100 * t ^ 2 := by nlinarith
    have h2 : t ≤ t ^ 2 := by nlinarith
    have h3 : t ^ 2 ≤ t ^ 6 := by
      have : t ^ 6 = t ^ 2 * (t ^ 2 * t ^ 2) := by ring
      have : 1 ≤ t ^ 2 := by nlinarith
      nlinarith
    nlinarith
  rw [hnt]
  have hc' : 5 * (c : ℝ) * L + (c : ℝ) + (n : ℝ) ≤ (n : ℝ) * (150 * L ^ 2 + 30 * L + 1) := by
    nlinarith
  exact hc'.trans (mul_le_mul_of_nonneg_left hpoly hn_pos.le)

public theorem root_tv_error_small {n m c : ℕ} (hn : 1024 ≤ n) (hm : m = n ^ 30)
    (hc : (c : ℝ) ≤ (n : ℝ) * Real.logb 2 m) :
    (c : ℝ) * (400 / (n : ℝ) ^ 5) ≤ 1 / 128 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogm : Real.logb 2 m = 30 * Real.logb 2 n := by
    rw [hm, Nat.cast_pow, Real.logb_pow]; ring
  rw [hlogm] at hc
  have hL_le_n : Real.logb 2 n ≤ n := by
    have h1 : Real.log ((n : ℝ) / 2) ≤ (n : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_eq : Real.log (n : ℝ) = Real.log ((n : ℝ) / 2) + Real.log 2 := by
      rw [Real.log_div hn_pos.ne' (by norm_num)]; ring
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have : (1024 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hc_le : (c : ℝ) ≤ 30 * (n : ℝ) ^ 2 := by nlinarith
  have hnum : (c : ℝ) * 400 * 128 ≤ (n : ℝ) ^ 5 := by
    have hn_ge : (1024 : ℝ) ≤ n := by exact_mod_cast hn
    have hn3 : (1024 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn_ge 3
    have h3 : (1536000 : ℝ) ≤ (n : ℝ) ^ 3 := by linarith [show (1536000 : ℝ) ≤ 1024 ^ 3 by norm_num]
    have : (n : ℝ) ^ 5 = (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by ring
    nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

public theorem projDeficiency_nonneg_of_fixed {n m : ℕ} (_hm : 1 ≤ m)
    {ρ : PartialAssignment n} {X : Finset (Fin n → Fin m)}
    (hX : X.Nonempty) (hfix : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ fixPos ρ, x i = x' i) :
    0 ≤ projDeficiency (freePos ρ) X := by
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hcard : (X.card : ℝ) ≤ (m : ℝ) ^ (freePos ρ).card := by
    have h := card_le_pow_of_fixed (J := fixPos ρ) hfix
    rw [fixPos_eq_compl_freePos, compl_compl] at h
    exact_mod_cast h
  rw [projDeficiency_eq]
  have hlog : Real.logb 2 (X.card : ℝ) ≤ (freePos ρ).card * Real.logb 2 m := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hXpos hcard
    rwa [Real.logb_pow] at h1
  linarith

public theorem projDeficiency_peel_step {n m : ℕ} (hn : 1024 ≤ n) (hm : m = n ^ 30)
    {F I : Finset (Fin n)} (hIF : I ⊆ F)
    {X P : Finset (Fin n → Fin m)} {wBefore : ℕ}
    (hXne : X.Nonempty) (hPne : P.Nonempty) (hwpos : 0 < wBefore)
    (hcard : (wBefore : ℝ) ≤ (P.card : ℝ) * ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card) :
    projDeficiency (F \ I) P + 3 * (I.card : ℝ) * Real.logb 2 n ≤
      projDeficiency F X + Real.logb 2 ((X.card : ℝ) / (wBefore : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by rw [hm]; positivity
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hPne.card_pos
  have hwposR : (0 : ℝ) < wBefore := by exact_mod_cast hwpos
  have hlogm : Real.logb 2 m = 30 * Real.logb 2 n := by
    rw [hm, Nat.cast_pow, Real.logb_pow]; ring
  have hlogw : Real.logb 2 (wBefore : ℝ) ≤
      Real.logb 2 (P.card : ℝ) + (9 / 10 : ℝ) * (I.card : ℝ) * Real.logb 2 m := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hwposR hcard
    rw [Real.logb_mul hPpos.ne' (by positivity), Real.logb_pow,
      Real.logb_rpow_eq_mul_logb_of_pos hm_pos] at h1
    linarith
  have hFsplit : ((F \ I).card : ℝ) + (I.card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hIF
  rw [projDeficiency_eq, projDeficiency_eq]
  rw [Real.logb_div hXpos.ne' hwposR.ne', ← hFsplit]
  rw [hlogm] at hlogw ⊢
  nlinarith

public theorem deficiency_filter_le {α : Type*} [Fintype α]
    {Y Y' : Finset α} (hY : Y.Nonempty) (hY' : Y'.Nonempty) {c : ℝ}
    (hc : (Y.card : ℝ) ≤ (2 : ℝ) ^ c * Y'.card) :
    deficiency Y' ≤ deficiency Y + c := by
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hY'pos : (0 : ℝ) < Y'.card := by exact_mod_cast hY'.card_pos
  have hlog : Real.logb 2 (Y.card : ℝ) ≤ c + Real.logb 2 (Y'.card : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hYpos hc
    rw [Real.logb_mul (by positivity) hY'pos.ne', Real.logb_rpow (by norm_num) (by norm_num)] at h1
    exact h1
  rw [deficiency_eq, deficiency_eq]; linarith

end Arithmetic

/-! ### Inductive simulation bundle, base case, and conditioning helpers -/

section SimBundle

/-- Inductive bundle returned at each node of the protocol `P` on a `ρ`-structured rectangle
`X × Y`. -/
public structure SimData {n m : ℕ} {α : Type*}
    (P : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α)
    (ρ : PartialAssignment n)
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) where
  /-- Refined unit-valued protocol whose leaf rectangles refine `P` on `X × Y`. -/
  pBar : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit
  /-- Partial assignment attached to each leaf transcript of `pBar`. -/
  ρOf : List Bool → PartialAssignment n
  /-- Accumulated deficiency potential attached to each leaf transcript of `pBar`. -/
  potOf : List Bool → ℝ
  /-- Untruncated randomized decision tree simulating `pBar`. -/
  rawT : RandDT n (Option (List Bool))
  /-- Budget-truncated randomized decision tree parameterized by remaining potential `b`. -/
  truncT : ℝ → RandDT n (Option (List Bool))
  hRef : IsRefinementOn X Y pBar P
  hPotNN : ∀ t, 0 ≤ potOf t
  hLeaf : ∀ (b : ℝ) (t : List Bool), 0 ≤ b → randLeafMem (some t) (truncT b) →
    t ∈ protoLeafPaths pBar ∧
    IsRhoStructured (ρOf t) (protoRectAux pBar X Y t).1 (protoRectAux pBar X Y t).2 ∧
    deficiency (protoRectAux pBar X Y t).2 ≤ (n : ℝ) ^ (5 / 2 : ℝ) ∧
    projDeficiency (freePos (ρOf t)) (protoRectAux pBar X Y t).1 ≤
      projDeficiency (freePos ρ) X + potOf t ∧
    potOf t ≤ b
  hCons : ∀ z, ConsistentWith z ρ → ∀ t, (rawT.evalPMF z) (some t) ≠ 0 →
    ConsistentWith z (ρOf t)
  hRawLeaf : ∀ z, ConsistentWith z ρ → ∀ t, (rawT.evalPMF z) (some t) ≠ 0 →
    t ∈ protoLeafPaths pBar
  hDepth : ∀ b : ℝ, 0 ≤ b →
    ((truncT b).depth : ℝ) * (3 * Real.logb 2 n) ≤ projDeficiency (freePos ρ) X + b
  hTruncEq : ∀ z, ConsistentWith z ρ → ∀ b : ℝ, 0 ≤ b → ∀ t : List Bool,
    ((truncT b).evalPMF z) (some t) = if potOf t ≤ b then (rawT.evalPMF z) (some t) else 0
  hExp : ∀ z, ConsistentWith z ρ →
    ∑ t ∈ protoLeafPaths pBar, ((rawT.evalPMF z) (some t)).toReal * (2 : ℝ) ^ (potOf t / 2) ≤
      (4 : ℝ) ^ P.depth
  hTV : ∀ z, ConsistentWith z ρ →
    ∃ hne : ((X ×ˢ Y).filter fun p => ind p.1 p.2 = z).Nonempty,
      IsTVClose ((P.depth : ℝ) * (400 / (n : ℝ) ^ 5))
        ((rawT.evalPMF z).map (toOptTranscript pBar))
        ((PMF.uniformOfFinset ((X ×ˢ Y).filter fun p => ind p.1 p.2 = z) hne).map
          fun p => some (protoTranscriptOf pBar p.1 p.2))

/-- Helper: TV distance of any PMF to itself is at most any `ε ≥ 0`. -/
public theorem isTVClose_self {α : Type*} [Fintype α] {ε : ℝ} (hε : 0 ≤ ε) (μ : PMF α) :
    IsTVClose ε μ μ := by
  rw [isTVClose_iff]
  simp [hε]

/-- Base case (`P = .output a`). -/
public noncomputable def simStepOutput {n m : ℕ} {α : Type*}
    (hn : 1024 ≤ n) (hm : m = n ^ 30) (a : α)
    {ρ : PartialAssignment n} {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (hstruct : IsRhoStructured ρ X Y)
    (hYD : deficiency Y + 5 * ((Protocol.output (X := Fin n → Fin m)
      (Y := Fin n → Fin m → Bool) a).depth : ℝ) * Real.logb 2 n +
      ((Protocol.output (X := Fin n → Fin m) (Y := Fin n → Fin m → Bool) a).depth : ℝ) +
      (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ)) :
    SimData (.output a) ρ X Y where
  pBar := .output ()
  ρOf := fun _ => ρ
  potOf := fun _ => 0
  rawT := .leaf (some [])
  truncT := fun _ => .leaf (some [])
  hRef := fun t ht => by
    have ht0 : t = [] := by simpa [protoLeafPaths_output, protoLeafPaths_alice,
      protoLeafPaths_bob] using ht
    subst ht0; exact ⟨[], by simp [protoLeafPaths_output], subset_rfl, subset_rfl⟩
  hPotNN := fun _ => le_rfl
  hLeaf := fun b t hb hmem => by
    have ht0 : some t = some [] := hmem
    injection ht0 with ht0'
    subst ht0'
    refine ⟨by simp [protoLeafPaths_output], hstruct, ?_, by simp [protoRectAux_output_nil], hb⟩
    simp only [Protocol.depth, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hYD
    simp only [protoRectAux_output_nil]
    have : (0 : ℝ) ≤ (freePos ρ).card := by positivity
    linarith
  hCons := fun z hz _ _ => hz
  hRawLeaf := fun z _ t ht => by
    simp only [RandDT.evalPMF_leaf, PMF.pure_apply] at ht
    by_cases h : some t = some []
    · injection h with ht'; subst ht'; simp [protoLeafPaths_output]
    · simp [h] at ht
  hDepth := fun b hb => by
    simp only [RandDT.depth_leaf, Nat.cast_zero, zero_mul]
    have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow 30 n (by omega)
    linarith [projDeficiency_nonneg_of_fixed hm1 hstruct.1 hstruct.2.2.2.1]
  hTruncEq := fun _ _ b hb _ => by simp [hb]
  hExp := fun _ _ => by simp [protoLeafPaths_output, RandDT.evalPMF_leaf]
  hTV := fun z hz => by
    have hYD3 : deficiency Y ≤ (n : ℝ) ^ 3 := by
      simp only [Protocol.depth, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hYD
      have : (0 : ℝ) ≤ (freePos ρ).card := by positivity
      linarith [rpow_five_halves_add_le_cube hn]
    obtain ⟨hne, _, _⟩ := (lemma8 (by omega) hm hstruct hYD3).1 z hz
    refine ⟨hne, ?_⟩
    let p0 : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit := .output ()
    let t0 : ProtoTranscript p0 := ⟨[], by simp [p0, protoLeafPaths_output]⟩
    have h1 : ((RandDT.leaf (some []) : RandDT n (Option (List Bool))).evalPMF z).map
        (toOptTranscript p0) = PMF.pure (some t0) := by
      have ht : toOptTranscript p0 (some []) = some t0 := by
        simp [toOptTranscript, p0, protoLeafPaths_output, t0]
      ext o
      simp only [RandDT.evalPMF_leaf, PMF.map_apply, PMF.pure_apply]
      rw [tsum_eq_single (some ([] : List Bool))]
      · simp [ht]
      · intro b hb; simp [hb]
    have h2 : (PMF.uniformOfFinset ((X ×ˢ Y).filter fun p => ind p.1 p.2 = z) hne).map
        (fun p => some (protoTranscriptOf p0 p.1 p.2)) = PMF.pure (some t0) := by
      have hconst : (fun p : (Fin n → Fin m) × (Fin n → Fin m → Bool) =>
          some (protoTranscriptOf p0 p.1 p.2)) = Function.const _ (some t0) := by
        funext p; rfl
      rw [hconst, PMF.map_const]
    have hmu : ((RandDT.leaf (some []) : RandDT n (Option (List Bool))).evalPMF z).map
        (toOptTranscript p0) =
        (PMF.uniformOfFinset ((X ×ˢ Y).filter fun p => ind p.1 p.2 = z) hne).map
          (fun p => some (protoTranscriptOf p0 p.1 p.2)) := h1.trans h2.symm
    rw [hmu]
    exact isTVClose_self (by positivity) _

/-- Helper: TV distance of any two PMFs on a finite type is at most `1`. -/
public theorem isTVClose_one {α : Type*} [Fintype α] (μ ν : PMF α) :
    IsTVClose 1 μ ν := by
  rw [isTVClose_iff_forall_finset]
  intro E
  have h1 : ∑ a ∈ E, (μ a).toReal ≤ 1 := by
    calc ∑ a ∈ E, (μ a).toReal ≤ ∑ a : α, (μ a).toReal :=
          sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := by
        rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a)]
        have h := μ.tsum_coe; rw [tsum_fintype] at h; rw [h, ENNReal.toReal_one]
  have h2 : 0 ≤ ∑ a ∈ E, (ν a).toReal := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  linarith

/-- Helper: conditioning `Unif(slice)` on a finite partition `part : α × β → ι`. -/
public theorem slice_cond_bind_eq {α β ι γ : Type*} [DecidableEq ι]
    {slice : Finset (α × β)} (hne : slice.Nonempty)
    (part : α × β → ι) (obs : α × β → γ) (fallback : PMF γ) :
    let qPart : PMF ι := (PMF.uniformOfFinset slice hne).map part
    let condPMF : ι → PMF γ := fun i =>
      let sl_i := slice.filter fun p => part p = i
      if h : sl_i.Nonempty then (PMF.uniformOfFinset sl_i h).map obs else fallback
    (PMF.uniformOfFinset slice hne).map obs = qPart.bind condPMF := by
  classical
  intro qPart condPMF
  ext out
  have hLHS : ((PMF.uniformOfFinset slice hne).map obs) out =
      ∑ p ∈ slice, if out = obs p then ((slice.card : ENNReal))⁻¹ else 0 := by
    rw [PMF.map_apply, tsum_eq_sum (s := slice) fun p hp => by
      split_ifs <;> simp [PMF.uniformOfFinset_apply, hp]]
    refine sum_congr rfl fun p hp => by simp [PMF.uniformOfFinset_apply, hp]
  have hpart : ∀ i : ι,
      qPart i * condPMF i out =
        ∑ p ∈ slice.filter (fun p => part p = i),
          if out = obs p then ((slice.card : ENNReal))⁻¹ else 0 := by
    intro i
    set sl_i := slice.filter fun p => part p = i
    have hqi : qPart i = (sl_i.card : ENNReal) * ((slice.card : ENNReal))⁻¹ := by
      dsimp only [qPart]
      rw [PMF.map_apply, tsum_eq_sum (s := slice) fun p hp => by
        split_ifs <;> simp [PMF.uniformOfFinset_apply, hp]]
      refine (sum_congr rfl fun p hp => show _ =
          if part p = i then ((slice.card : ENNReal))⁻¹ else 0 by
        by_cases h2 : part p = i
        · simp [hp, h2, PMF.uniformOfFinset_apply]
        · have h2' : i ≠ part p := Ne.symm h2; simp [h2, h2']).trans ?_
      rw [sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero]
    by_cases hnei : sl_i.Nonempty
    · have hcond : condPMF i = (PMF.uniformOfFinset sl_i hnei).map obs := by
        simp only [condPMF, sl_i, hnei, ↓reduceDIte]
      rw [hqi, hcond, PMF.map_apply, tsum_eq_sum (s := sl_i) fun p hp => by
        split_ifs <;> simp [PMF.uniformOfFinset_apply, hp]]
      have hne0 : (sl_i.card : ENNReal) ≠ 0 := by exact_mod_cast hnei.card_pos.ne'
      have hntop : (sl_i.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hsum : (∑ p ∈ sl_i, if out = obs p then PMF.uniformOfFinset sl_i hnei p else 0) =
          (sl_i.card : ENNReal)⁻¹ * ∑ p ∈ sl_i, if out = obs p then (1 : ENNReal) else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp => by
          by_cases h2 : out = obs p <;> simp [hp, h2, PMF.uniformOfFinset_apply]
      rw [hsum, mul_comm ((sl_i.card : ENNReal)) ((slice.card : ENNReal))⁻¹,
        mul_assoc, ← mul_assoc ((sl_i.card : ENNReal)), ENNReal.mul_inv_cancel hne0 hntop,
        one_mul, mul_sum]
      refine sum_congr rfl fun p _ => by split_ifs <;> simp
    · have hempty : sl_i = ∅ := not_nonempty_iff_eq_empty.mp hnei
      simp [hqi, hempty]
  rw [hLHS, PMF.bind_apply, tsum_eq_sum (s := slice.image part) fun i hi => by
    rw [hpart i]
    have hempty : slice.filter (fun p => part p = i) = ∅ := by
      rw [filter_eq_empty_iff]; intro p hp hpi
      exact hi (mem_image.mpr ⟨p, hp, hpi⟩)
    simp [hempty]]
  simp_rw [hpart]
  rw [← sum_biUnion]
  · congr 1; ext p
    simp only [mem_biUnion, mem_image, mem_filter]
    exact ⟨fun hp => ⟨part p, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
  · intro i₁ _ i₂ _ hne'
    rw [Function.onFun, disjoint_left]; intro p h1 h2
    exact hne' ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

end SimBundle

/-! ### Semantic characterization lemmas -/

public theorem toOptTranscript_none {X Y β : Type*} (pBar : Protocol X Y β) :
    toOptTranscript pBar none = none := rfl

public theorem toOptTranscript_some {X Y β : Type*} (pBar : Protocol X Y β) (t : List Bool) :
    toOptTranscript pBar (some t) =
      if h : t ∈ protoLeafPaths pBar then some ⟨t, h⟩ else none := rfl

public theorem assignUpdateList_nil {n : ℕ} (ρ : PartialAssignment n) (z : Fin n → Bool) :
    assignUpdateList [] ρ z = ρ := rfl

public theorem assignUpdateList_cons {n : ℕ} (i : Fin n) (rest : List (Fin n))
    (ρ : PartialAssignment n) (z : Fin n → Bool) :
    assignUpdateList (i :: rest) ρ z =
      assignUpdateList rest (Function.update ρ i (some (z i))) z := rfl

public theorem bobQueryAssign_nil {n m : ℕ} {β : Type*} (α : Fin n → Fin m)
    (σ : PartialAssignment n)
    (cont : PartialAssignment n → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β) :
    bobQueryAssign [] α σ cont = cont σ := rfl

public theorem bobQueryAssign_cons {n m : ℕ} {β : Type*} (i : Fin n) (rest : List (Fin n))
    (α : Fin n → Fin m) (σ : PartialAssignment n)
    (cont : PartialAssignment n → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β) :
    bobQueryAssign (i :: rest) α σ cont =
      Protocol.bob (fun y => y i (α i))
        (bobQueryAssign rest α (Function.update σ i (some false)) cont)
        (bobQueryAssign rest α (Function.update σ i (some true)) cont) := rfl

public theorem switchPrefix_eq (j : ℕ) :
    switchPrefix j = List.replicate j false ++ [true] := rfl

end Papers.lipics_stacs_2019_59
