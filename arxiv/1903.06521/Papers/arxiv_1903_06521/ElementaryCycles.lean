module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Caucal, "On Cayley graphs of basic
   algebraic structures", arXiv:1903.06521 (v1), https://arxiv.org/abs/1903.06521v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1903_06521.CommutationAndPropagation

/-!
# Elementary Cycles and Forward Vertex-Transitivity

This module formalizes Proposition `\ref{ForwardVertexTransitive}` (parts (a)–(e)) from Section 3
of Didier Caucal, *On Cayley graphs of basic algebraic structures* (`arXiv:1903.06521v1`), under
standard Lean axioms:

- `LabeledGraph.hasConfluentWord_of_elementaryCycle` and
  `LabeledGraph.hasConfluentWord_one_of_elementaryCycle_one`.
- `LabeledGraph.isPropagating_iff_elementaryCycle_imp` (part (a)).
- `LabeledGraph.isPropagating_iff_isElementaryPropagating` (part (b)).
- `LabeledGraph.isPropagating_iff_isForwardVertexTransitive` (part (c)).
- `LabeledGraph.isPropagating_iff_step_confluent` (part (d)).
- `LabeledGraph.isPropagating_iff_root_propagating` (part (e)).

## Source correspondence

- Section 3 (`cayleyter.tex`, lines 614–694):
  - Proposition `\ref{ForwardVertexTransitive}` (lines 614–629):
    `isPropagating_iff_elementaryCycle_imp`, `isPropagating_iff_isElementaryPropagating`,
    `isPropagating_iff_isForwardVertexTransitive`, `isPropagating_iff_step_confluent`,
    `isPropagating_iff_root_propagating`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

namespace LabeledGraph

universe u v

section ElementaryCyclesAndForwardTransitivity

variable {V : Type u} {A : Type v}

private theorem mkConf {G : LabeledGraph V A} {s t : V} {u v : FreeMonoid A}
    (hu : G.StepWord s u t) (hv : G.StepWord s v t) : G.HasConfluentWord s u v :=
  (G.hasConfluentWord_iff s u v).mpr ⟨t, (G.confluentWord_iff s u v t).mpr ⟨hu, hv⟩⟩

private theorem elimConf {G : LabeledGraph V A} {s : V} {u v : FreeMonoid A}
    (h : G.HasConfluentWord s u v) : ∃ t : V, G.StepWord s u t ∧ G.StepWord s v t := by
  obtain ⟨t, ht⟩ := (G.hasConfluentWord_iff s u v).mp h
  exact ⟨t, (G.confluentWord_iff s u v t).mp ht⟩

private theorem stepWord_iff_exists_labeledWalk (G : LabeledGraph V A) (s : V) (u : FreeMonoid A)
    (t : V) :
    G.StepWord s u t ↔ ∃ vs : List V, G.LabeledWalk s (FreeMonoid.toList u) vs t := by
  induction u using FreeMonoid.inductionOn' generalizing s with
  | one =>
    rw [stepWord_one]
    simp only [FreeMonoid.toList_one]
    exact ⟨fun h ↦ h ▸ ⟨[], LabeledWalk.nil s⟩, fun ⟨_, hw⟩ ↦ by cases hw; rfl⟩
  | of_mul a u ih =>
    rw [stepWord_of_mul]
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
    refine ⟨fun ⟨x, he, hxt⟩ ↦ ?_, fun ⟨_, hw⟩ ↦ ?_⟩
    · obtain ⟨vs, hw⟩ := (ih x).mp hxt
      exact ⟨x :: vs, LabeledWalk.cons he hw⟩
    · cases hw with
      | cons he hw' => exact ⟨_, he, (ih _).mpr ⟨_, hw'⟩⟩

private theorem labeledWalk_length {G : LabeledGraph V A} {s t : V} {w : List A} {vs : List V}
    (hw : G.LabeledWalk s w vs t) : vs.length = w.length := by
  induction hw with
  | nil _ => rfl
  | cons _ _ ih => simp [ih]

private theorem labeledWalk_of_append_words {G : LabeledGraph V A} {s t : V} {w₁ w₂ : List A}
    {vs : List V} (hw : G.LabeledWalk s (w₁ ++ w₂) vs t) :
    ∃ (x : V) (vs₁ vs₂ : List V),
      vs = vs₁ ++ vs₂ ∧ G.LabeledWalk s w₁ vs₁ x ∧ G.LabeledWalk x w₂ vs₂ t := by
  induction w₁ generalizing s vs with
  | nil => exact ⟨s, [], vs, rfl, LabeledWalk.nil s, hw⟩
  | cons a w₁ ih =>
    cases hw with
    | cons he hw' =>
      obtain ⟨x, vs₁, vs₂, rfl, h₁, h₂⟩ := ih hw'
      exact ⟨x, _ :: vs₁, vs₂, rfl, LabeledWalk.cons he h₁, h₂⟩

private theorem labeledWalk_of_append_vertices {G : LabeledGraph V A} {s x t : V} {w : List A}
    {vs₁ vs₂ : List V} (hw : G.LabeledWalk s w (vs₁ ++ x :: vs₂) t) :
    ∃ w₁ w₂ : List A,
      w = w₁ ++ w₂ ∧ w₁ ≠ [] ∧ G.LabeledWalk s w₁ (vs₁ ++ [x]) x ∧ G.LabeledWalk x w₂ vs₂ t := by
  induction vs₁ generalizing s w with
  | nil =>
    cases hw with
    | cons he hw' =>
      exact ⟨[_], _, rfl, List.cons_ne_nil _ _, LabeledWalk.cons he (LabeledWalk.nil x), hw'⟩
  | cons y vs₁ ih =>
    cases hw with
    | cons he hw' =>
      obtain ⟨w₁, w₂, rfl, _, h₁, h₂⟩ := ih hw'
      exact ⟨_ :: w₁, w₂, rfl, List.cons_ne_nil _ _, LabeledWalk.cons he h₁, h₂⟩

private theorem labeledWalk_dropLast_of_ne_nil {G : LabeledGraph V A} {s t : V} {w : List A}
    {vs : List V} (hw : G.LabeledWalk s w vs t) (hne : w ≠ []) :
    ∃ (w₀ : List A) (a : A) (y : V),
      w = w₀ ++ [a] ∧ vs = vs.dropLast ++ [t] ∧
        G.LabeledWalk s w₀ vs.dropLast y ∧ G.Edge y a t := by
  induction hw with
  | nil _ => exact absurd rfl hne
  | @cons s₀ x t₀ b w' vs' he hw' ih =>
    cases w' with
    | nil =>
      cases hw'
      exact ⟨[], b, s₀, rfl, rfl, LabeledWalk.nil s₀, he⟩
    | cons c w'' =>
      obtain ⟨w₀, a, y, hw_eq, hvs_eq, hwalk₀, hedge⟩ := ih (List.cons_ne_nil c w'')
      have hne_vs' : vs' ≠ [] := fun hnil ↦ by
        have hlen := labeledWalk_length hw'
        simp [hnil] at hlen
      have hdrop : (x :: vs').dropLast = x :: vs'.dropLast := List.dropLast_cons_of_ne_nil hne_vs'
      refine ⟨b :: w₀, a, y, by simp [hw_eq], ?_, ?_, hedge⟩
      · rw [hdrop, List.cons_append, ← hvs_eq]
      · rw [hdrop]
        exact LabeledWalk.cons he hwalk₀

private theorem stepWord_ofList_of_labeledWalk {G : LabeledGraph V A} {s t : V} {w : List A}
    {vs : List V} (hw : G.LabeledWalk s w vs t) : G.StepWord s (FreeMonoid.ofList w) t :=
  (stepWord_iff_exists_labeledWalk G s (FreeMonoid.ofList w) t).mpr ⟨vs, by simpa using hw⟩

/-- Every elementary cycle gives a confluent pair of paths. -/
theorem hasConfluentWord_of_elementaryCycle {G : LabeledGraph V A} {s : V}
    {u v : FreeMonoid A} (h : G.ElementaryCycle s u v) : G.HasConfluentWord s u v := by
  obtain ⟨_, m, vs₁, vs₂, hw₁, hw₂, _⟩ := (G.elementaryCycle_iff s u v).mp h
  exact mkConf ((stepWord_iff_exists_labeledWalk G s u m).mpr ⟨vs₁, hw₁⟩)
    ((stepWord_iff_exists_labeledWalk G s v m).mpr ⟨vs₂, hw₂⟩)

private theorem not_nodup_split {α : Type*} :
    ∀ {l : List α}, ¬ l.Nodup → ∃ (a : α) (l₁ l₂ l₃ : List α), l = l₁ ++ a :: l₂ ++ a :: l₃
  | [], h => absurd List.nodup_nil h
  | a :: l, h => by
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ l
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem ha
      exact ⟨a, [], l₂, l₃, rfl⟩
    · obtain ⟨b, l₁, l₂, l₃, rfl⟩ := not_nodup_split (fun hl ↦ h ⟨ha, hl⟩)
      exact ⟨b, a :: l₁, l₂, l₃, by simp [List.cons_append, List.append_assoc]⟩

private theorem exists_loop_of_not_nodup {G : LabeledGraph V A} {s t : V} {w : List A}
    {vs : List V} (hw : G.LabeledWalk s w vs t) (hnd : ¬ (s :: vs).Nodup) :
    ∃ (x : V) (w₁ w_loop w₂ : List A),
      w = w₁ ++ w_loop ++ w₂ ∧ w_loop ≠ [] ∧
        G.StepWord s (FreeMonoid.ofList w₁) x ∧
        G.StepWord x (FreeMonoid.ofList w_loop) x ∧
        G.StepWord x (FreeMonoid.ofList w₂) t := by
  rw [List.nodup_cons] at hnd
  by_cases hs : s ∈ vs
  · obtain ⟨vs₁, vs₂, rfl⟩ := List.append_of_mem hs
    obtain ⟨w_loop, w₂, rfl, hne, hloop, hrest⟩ := labeledWalk_of_append_vertices hw
    exact ⟨s, [], w_loop, w₂, rfl, hne, (G.stepWord_one s s).mpr rfl,
      stepWord_ofList_of_labeledWalk hloop, stepWord_ofList_of_labeledWalk hrest⟩
  · obtain ⟨x, vs₀, vs₁, vs₂, hvs_eq⟩ := not_nodup_split (fun h ↦ hnd ⟨hs, h⟩)
    rw [List.append_assoc] at hvs_eq
    subst hvs_eq
    obtain ⟨w₁, w_rem, rfl, _, hw₁, hw_rem⟩ := labeledWalk_of_append_vertices hw
    obtain ⟨w_loop, w₂, rfl, hne, hloop, hrest⟩ := labeledWalk_of_append_vertices hw_rem
    exact ⟨x, w₁, w_loop, w₂, by simp [List.append_assoc], hne,
      stepWord_ofList_of_labeledWalk hw₁, stepWord_ofList_of_labeledWalk hloop,
      stepWord_ofList_of_labeledWalk hrest⟩

private theorem find_first_mem {α : Type*} (S : List α) :
    ∀ {L : List α}, (∃ x ∈ L, x ∈ S) →
      ∃ (x : α) (L₁ L₂ : List α), L = L₁ ++ x :: L₂ ∧ x ∈ S ∧ ∀ z ∈ L₁, z ∉ S
  | [], ⟨_, hx, _⟩ => nomatch hx
  | a :: L, h => by
    classical
    by_cases ha : a ∈ S
    · exact ⟨a, [], L, rfl, ha, fun _ hz ↦ nomatch hz⟩
    · have hL : ∃ x ∈ L, x ∈ S := by
        obtain ⟨x, hx, hxS⟩ := h
        rcases List.mem_cons.mp hx with rfl | hxL
        · exact absurd hxS ha
        · exact ⟨x, hxL, hxS⟩
      obtain ⟨x, L₁, L₂, rfl, hxS, hdisj⟩ := find_first_mem S hL
      refine ⟨x, a :: L₁, L₂, rfl, hxS, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzL
      · exact ha
      · exact hdisj z hzL

private theorem nodup_elementary_split {s : V} {vs₁ vs₂ : List V}
    (h₁ : (s :: vs₁).Nodup) (h₂ : (s :: vs₂).Nodup)
    (hnot : ¬ (s :: (vs₁ ++ vs₂.dropLast)).Nodup) :
    ∃ (x : V) (M₁ M₂ L₁ L₂ : List V),
      vs₁ = M₁ ++ x :: M₂ ∧ vs₂ = L₁ ++ x :: L₂ ∧ L₂ ≠ [] ∧
        (s :: ((M₁ ++ [x]) ++ L₁)).Nodup := by
  have h₁_cons := List.nodup_cons.mp h₁
  have h₂_cons := List.nodup_cons.mp h₂
  have hdrop_sub : ∀ z ∈ vs₂.dropLast, z ∈ vs₂ := fun z hz ↦ List.dropLast_subset vs₂ hz
  have hdrop_nd : vs₂.dropLast.Nodup := h₂_cons.2.sublist (List.dropLast_sublist vs₂)
  have hs_not_drop : s ∉ vs₂.dropLast := fun hs ↦ h₂_cons.1 (hdrop_sub s hs)
  have hex : ∃ x ∈ vs₂.dropLast, x ∈ vs₁ := by
    by_contra hno
    push Not at hno
    apply hnot
    rw [List.nodup_cons]
    refine ⟨fun hs ↦ ?_, List.nodup_append.mpr ⟨h₁_cons.2, hdrop_nd,
      fun z hz₁ w hz₂ hzw ↦ by subst hzw; exact hno z hz₂ hz₁⟩⟩
    rcases List.mem_append.mp hs with hs₁ | hs₂
    · exact h₁_cons.1 hs₁
    · exact hs_not_drop hs₂
  obtain ⟨x, L₁, L_rem, hdrop_eq, hx_vs₁, hL₁_disj⟩ := find_first_mem vs₁ hex
  obtain ⟨M₁, M₂, hvs₁_eq⟩ := List.append_of_mem hx_vs₁
  have hvs₂_ne : vs₂ ≠ [] := fun hnil ↦ by simp [hnil] at hdrop_eq
  have hvs₂_last : vs₂ = vs₂.dropLast ++ [vs₂.getLast hvs₂_ne] :=
    (List.dropLast_append_getLast hvs₂_ne).symm
  refine ⟨x, M₁, M₂, L₁, L_rem ++ [vs₂.getLast hvs₂_ne], hvs₁_eq, ?_, by simp, ?_⟩
  · conv_lhs => rw [hvs₂_last, hdrop_eq]
    simp [List.append_assoc]
  · have hM₁x_sub : ∀ z ∈ M₁ ++ [x], z ∈ vs₁ := fun z hz ↦ by
      rw [hvs₁_eq]
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_append_left _ hz
      · rw [List.mem_singleton.mp hz]
        exact List.mem_append_right _ List.mem_cons_self
    have hM₁x_nd : (M₁ ++ [x]).Nodup := by
      have hnd := h₁_cons.2
      rw [hvs₁_eq] at hnd
      exact hnd.sublist (List.Sublist.append_left
        (List.cons_sublist_cons.mpr (List.nil_sublist M₂)) M₁)
    have hL₁_nd : L₁.Nodup := by
      rw [hdrop_eq] at hdrop_nd
      exact (List.nodup_append.mp hdrop_nd).1
    have hL₁_sub_drop : ∀ z ∈ L₁, z ∈ vs₂.dropLast := fun z hz ↦ by
      rw [hdrop_eq]
      exact List.mem_append_left _ hz
    rw [List.nodup_cons]
    refine ⟨fun hs ↦ ?_, List.nodup_append.mpr ⟨hM₁x_nd, hL₁_nd,
      fun z hzM w hzL hzw ↦ by subst hzw; exact hL₁_disj z hzL (hM₁x_sub z hzM)⟩⟩
    rcases List.mem_append.mp hs with hsM | hsL
    · exact h₁_cons.1 (hM₁x_sub s hsM)
    · exact hs_not_drop (hL₁_sub_drop s hsL)

private theorem splice_loop_stepWord {G : LabeledGraph V A} {t m : V} {u : FreeMonoid A}
    {w₁ w_loop w₂ : List A} (hu_eq : FreeMonoid.toList u = w₁ ++ w_loop ++ w₂)
    (ht_short : G.StepWord t (FreeMonoid.ofList (w₁ ++ w₂)) m)
    (hloop : ∀ z : V, G.HasConfluentWord z 1 (FreeMonoid.ofList w_loop)) :
    G.StepWord t u m := by
  rw [FreeMonoid.ofList_append, G.stepWord_mul] at ht_short
  obtain ⟨z, htz, hzm⟩ := ht_short
  obtain ⟨mz, hmz1, hmz_loop⟩ := elimConf (hloop z)
  rw [G.stepWord_one] at hmz1
  subst hmz1
  have hu_val :
      u = FreeMonoid.ofList w₁ * FreeMonoid.ofList w_loop * FreeMonoid.ofList w₂ := by
    calc
      u = FreeMonoid.ofList (FreeMonoid.toList u) := (FreeMonoid.ofList_toList u).symm
      _ = FreeMonoid.ofList (w₁ ++ w_loop ++ w₂) := by rw [hu_eq]
      _ = _ := by simp [FreeMonoid.ofList_append, mul_assoc]
  rw [hu_val, G.stepWord_mul]
  exact ⟨z, (G.stepWord_mul t z _ _).mpr ⟨z, htz, hmz_loop⟩, hzm⟩

private theorem hasConfluentWord_one_loop_propagates {G : LabeledGraph V A}
    (helem : ∀ (s t : V) (w : FreeMonoid A),
      G.ElementaryCycle s 1 w → G.HasConfluentWord t 1 w) :
    ∀ (n : ℕ) (w : FreeMonoid A), (FreeMonoid.toList w).length = n →
      ∀ s t : V, G.HasConfluentWord s 1 w → G.HasConfluentWord t 1 w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hlen s t hconf
    obtain ⟨m, hm1, hmw⟩ := elimConf hconf
    rw [G.stepWord_one] at hm1
    subst hm1
    by_cases hw_one : w = 1
    · subst hw_one
      exact mkConf ((G.stepWord_one t t).mpr rfl) ((G.stepWord_one t t).mpr rfl)
    · obtain ⟨vs, hwalk⟩ := (stepWord_iff_exists_labeledWalk G s w s).mp hmw
      by_cases hnd : (s :: vs.dropLast).Nodup
      · exact helem s t w ((G.elementaryCycle_iff s 1 w).mpr ⟨by simpa using hw_one,
          s, [], vs, LabeledWalk.nil s, hwalk, by simpa using hnd⟩)
      · have hw_ne : FreeMonoid.toList w ≠ [] := fun hnil ↦ hw_one <| by
          rw [← FreeMonoid.ofList_toList w, hnil, FreeMonoid.ofList_nil]
        obtain ⟨w₀, a, y, hw_eq, _, hwalk₀, hedge⟩ := labeledWalk_dropLast_of_ne_nil hwalk hw_ne
        obtain ⟨x, w₁, w_loop, w₂', hw₀_eq, hloop_ne, hs_w₁, hx_loop, hx_w₂'⟩ :=
          exists_loop_of_not_nodup hwalk₀ hnd
        let w₂ := w₂' ++ [a]
        have hx_w₂ : G.StepWord x (FreeMonoid.ofList w₂) s := by
          rw [FreeMonoid.ofList_append]
          exact (G.stepWord_mul_of x s (FreeMonoid.ofList w₂') a).mpr ⟨y, hx_w₂', hedge⟩
        have hw_decomp : FreeMonoid.toList w = w₁ ++ w_loop ++ w₂ := by
          rw [hw_eq, hw₀_eq]
          simp [w₂, List.append_assoc]
        have hloop_pos : 0 < w_loop.length := List.length_pos_of_ne_nil hloop_ne
        have hlen_eq : n = w₁.length + w_loop.length + w₂.length := by
          rw [← hlen, hw_decomp]
          simp [Nat.add_assoc]
        have hs_short : G.HasConfluentWord s 1 (FreeMonoid.ofList (w₁ ++ w₂)) :=
          mkConf ((G.stepWord_one s s).mpr rfl) (by
            rw [FreeMonoid.ofList_append]
            exact (G.stepWord_mul s s _ _).mpr ⟨x, hs_w₁, hx_w₂⟩)
        obtain ⟨mt, hmt1, hmt_step⟩ := elimConf <|
          ih (w₁ ++ w₂).length (by simp only [List.length_append]; omega)
            (FreeMonoid.ofList (w₁ ++ w₂)) (by simp) s t hs_short
        rw [G.stepWord_one] at hmt1
        subst hmt1
        refine mkConf ((G.stepWord_one t t).mpr rfl)
          (splice_loop_stepWord hw_decomp hmt_step fun z ↦ ?_)
        have hw₂_pos : 0 < w₂.length := by simp [w₂]
        exact ih w_loop.length (by omega)
          (FreeMonoid.ofList w_loop) (by simp) x z
          (mkConf ((G.stepWord_one x x).mpr rfl) hx_loop)

/-- Propagation of elementary cycles `(1, w)` implies propagation of all closed paths `(1, w)`. -/
theorem hasConfluentWord_one_of_elementaryCycle_one {G : LabeledGraph V A}
    (helem : ∀ (s t : V) (w : FreeMonoid A),
      G.ElementaryCycle s 1 w → G.HasConfluentWord t 1 w)
    {w : FreeMonoid A} {s t : V} (h : G.HasConfluentWord s 1 w) :
    G.HasConfluentWord t 1 w :=
  hasConfluentWord_one_loop_propagates helem (FreeMonoid.toList w).length w rfl s t h

/-- A source-complete graph `G` is propagating if and only if every elementary cycle propagates to
a confluent word pair at every vertex. -/
theorem isPropagating_iff_elementaryCycle_imp {G : LabeledGraph V A} (hsc : G.IsSourceComplete) :
    G.IsPropagating ↔
      ∀ (s t : V) (u v : FreeMonoid A), G.ElementaryCycle s u v → G.HasConfluentWord t u v := by
  refine ⟨fun hprop s t u v hc ↦
    ((G.isPropagatingVertex_iff s).mp ((G.isPropagating_iff.mp hprop) s))
      (hasConfluentWord_of_elementaryCycle hc) t, fun helem ↦ ?_⟩
  have hloop : ∀ (w : FreeMonoid A) (s t : V),
      G.HasConfluentWord s 1 w → G.HasConfluentWord t 1 w :=
    fun w s t h ↦ hasConfluentWord_one_of_elementaryCycle_one (fun x y u hc ↦ helem x y 1 u hc) h
  have hsymm : ∀ {x : V} {p q : FreeMonoid A},
      G.HasConfluentWord x p q ↔ G.HasConfluentWord x q p := by
    intro x p q
    simp only [hasConfluentWord_iff, confluentWord_iff, and_comm]
  have hmain : ∀ (n : ℕ) (u v : FreeMonoid A),
      (FreeMonoid.toList u).length + (FreeMonoid.toList v).length = n →
      ∀ s t : V, G.HasConfluentWord s u v → G.HasConfluentWord t u v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u v hlen s t hconf
      have hdrop_left : ∀ {p q : FreeMonoid A} {m : V} {vs : List V},
          (FreeMonoid.toList p).length + (FreeMonoid.toList q).length = n →
          G.LabeledWalk s (FreeMonoid.toList p) vs m → G.StepWord s q m →
          ¬ (s :: vs).Nodup → G.HasConfluentWord t p q := by
        intro p q m vs hlen' hwp hsq hnd
        obtain ⟨x, w₁, w_loop, w₂, hp_eq, hloop_ne, hs_w₁, hx_loop, hx_w₂⟩ :=
          exists_loop_of_not_nodup hwp hnd
        have hloop_pos : 0 < w_loop.length := List.length_pos_of_ne_nil hloop_ne
        have hlt : (w₁ ++ w₂).length + (FreeMonoid.toList q).length < n := by
          rw [← hlen', hp_eq]
          simp only [List.length_append]
          omega
        have hs_short : G.HasConfluentWord s (FreeMonoid.ofList (w₁ ++ w₂)) q :=
          mkConf (by
            rw [FreeMonoid.ofList_append]
            exact (G.stepWord_mul s m _ _).mpr ⟨x, hs_w₁, hx_w₂⟩) hsq
        obtain ⟨m', hm'p, hm'q⟩ := elimConf
          (ih _ hlt (FreeMonoid.ofList (w₁ ++ w₂)) q (by simp) s t hs_short)
        exact mkConf (splice_loop_stepWord hp_eq hm'p fun z ↦
          hloop (FreeMonoid.ofList w_loop) x z
            (mkConf ((G.stepWord_one x x).mpr rfl) hx_loop)) hm'q
      by_cases hu1 : u = 1
      · subst hu1
        exact hloop v s t hconf
      · by_cases hv1 : v = 1
        · subst hv1
          exact hsymm.mpr (hloop u s t (hsymm.mp hconf))
        · obtain ⟨m, hmu, hmv⟩ := elimConf hconf
          by_cases hshared : ∃ (a : A) (u' v' : FreeMonoid A) (s' : V),
              u = FreeMonoid.of a * u' ∧ v = FreeMonoid.of a * v' ∧
                G.Edge s a s' ∧ G.ConfluentWord s' u' v' m
          · obtain ⟨a, u', v', s', rfl, rfl, hsa, hs'_conf⟩ := hshared
            obtain ⟨t', hta⟩ := (G.isSourceCompleteVertex_iff t).mp
              ((G.isSourceComplete_iff.mp hsc) t) a ((G.mem_labels_iff a).mpr ⟨s, s', hsa⟩)
            have hlt : (FreeMonoid.toList u').length + (FreeMonoid.toList v').length < n := by
              rw [← hlen]
              simp [FreeMonoid.toList_mul]
              omega
            obtain ⟨m', hm'u, hm'v⟩ := elimConf <|
              ih _ hlt u' v' rfl s' t' ((G.hasConfluentWord_iff s' u' v').mpr ⟨m, hs'_conf⟩)
            exact mkConf ((G.stepWord_of_mul t m' a u').mpr ⟨t', hta, hm'u⟩)
              ((G.stepWord_of_mul t m' a v').mpr ⟨t', hta, hm'v⟩)
          · obtain ⟨vs₁, hw₁⟩ := (stepWord_iff_exists_labeledWalk G s u m).mp hmu
            obtain ⟨vs₂, hw₂⟩ := (stepWord_iff_exists_labeledWalk G s v m).mp hmv
            by_cases hnd₁ : (s :: vs₁).Nodup
            · by_cases hnd₂ : (s :: vs₂).Nodup
              · by_cases hnd_all : (s :: (vs₁ ++ vs₂.dropLast)).Nodup
                · have huv_ne : u * v ≠ 1 := fun huv ↦ hu1 <| by
                    have := congrArg FreeMonoid.toList huv
                    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one,
                      List.append_eq_nil_iff] at this
                    rw [← FreeMonoid.ofList_toList u, this.1, FreeMonoid.ofList_nil]
                  exact helem s t u v
                    ((G.elementaryCycle_iff s u v).mpr ⟨huv_ne, m, vs₁, vs₂, hw₁, hw₂, hnd_all⟩)
                · obtain ⟨x, M₁, M₂, L₁, L₂, hvs₁_eq, hvs₂_eq, hL₂_ne, hnd_prefix⟩ :=
                    nodup_elementary_split hnd₁ hnd₂ hnd_all
                  subst hvs₁_eq hvs₂_eq
                  obtain ⟨u₁_l, u₂_l, hu_eq, hu₁_ne, hw_u₁, hw_u₂⟩ :=
                    labeledWalk_of_append_vertices hw₁
                  obtain ⟨v₁_l, v₂_l, hv_eq, hv₁_ne, hw_v₁, hw_v₂⟩ :=
                    labeledWalk_of_append_vertices hw₂
                  have hv₂_pos : 0 < v₂_l.length := by
                    rw [← labeledWalk_length hw_v₂]
                    exact List.length_pos_of_ne_nil hL₂_ne
                  have hu₁_pos : 0 < u₁_l.length := List.length_pos_of_ne_nil hu₁_ne
                  have hv₁_pos : 0 < v₁_l.length := List.length_pos_of_ne_nil hv₁_ne
                  have hlen_total :
                      n = u₁_l.length + u₂_l.length + (v₁_l.length + v₂_l.length) := by
                    rw [← hlen, hu_eq, hv_eq, List.length_append, List.length_append]
                  let u' := FreeMonoid.ofList u₁_l
                  let u'' := FreeMonoid.ofList u₂_l
                  let v' := FreeMonoid.ofList v₁_l
                  let v'' := FreeMonoid.ofList v₂_l
                  have hc_prefix : G.ElementaryCycle s u' v' := by
                    refine (G.elementaryCycle_iff s u' v').mpr ⟨?_, x, M₁ ++ [x], L₁ ++ [x],
                      by simpa [u'] using hw_u₁, by simpa [v'] using hw_v₁,
                      by simpa using hnd_prefix⟩
                    intro h1
                    have := congrArg FreeMonoid.toList h1
                    simp only [u', v', FreeMonoid.toList_mul, FreeMonoid.toList_one,
                      List.append_eq_nil_iff] at this
                    exact hu₁_ne (by simpa using this.1)
                  obtain ⟨t', ht'u, ht'v⟩ := elimConf (helem s t u' v' hc_prefix)
                  have hlt_rem :
                      (FreeMonoid.toList u'').length + (FreeMonoid.toList v'').length < n := by
                    simp only [u'', v'']
                    omega
                  obtain ⟨m', hm'u, hm'v⟩ := elimConf <| ih _ hlt_rem u'' v'' rfl x t'
                    (mkConf (stepWord_ofList_of_labeledWalk hw_u₂)
                      (stepWord_ofList_of_labeledWalk hw_v₂))
                  have hu_mul : u = u' * u'' := by
                    rw [← FreeMonoid.ofList_toList u, hu_eq, FreeMonoid.ofList_append]
                  have hv_mul : v = v' * v'' := by
                    rw [← FreeMonoid.ofList_toList v, hv_eq, FreeMonoid.ofList_append]
                  rw [hu_mul, hv_mul]
                  exact mkConf ((G.stepWord_mul t m' u' u'').mpr ⟨t', ht'u, hm'u⟩)
                    ((G.stepWord_mul t m' v' v'').mpr ⟨t', ht'v, hm'v⟩)
              · exact hsymm.mpr (hdrop_left (by omega) hw₂ hmu hnd₂)
            · exact hdrop_left hlen hw₁ hmv hnd₁
  rw [isPropagating_iff]
  intro r
  rw [isPropagatingVertex_iff]
  exact fun u v hconf s ↦ hmain _ u v rfl r s hconf

private theorem nodup_of_propagating_labeledWalk {G : LabeledGraph V A}
    (hdet : G.IsDeterministic) (hprop : G.IsPropagating)
    {s t m m' : V} {w : List A} {vs ws : List V}
    (hw_s : G.LabeledWalk s w vs m) (hw_t : G.LabeledWalk t w ws m')
    (hnd : (s :: vs).Nodup) : (t :: ws).Nodup := by
  by_contra hnot
  obtain ⟨y, w₁, w_loop, w₂, hw_eq, hloop_ne, _, hy_loop, _⟩ :=
    exists_loop_of_not_nodup hw_t hnot
  rw [List.append_assoc] at hw_eq
  subst hw_eq
  obtain ⟨x, vs₁, vs_rem, rfl, hwalk_s₁, hwalk_s_rem⟩ := labeledWalk_of_append_words hw_s
  obtain ⟨x', vs_loop, vs₂, rfl, hwalk_s_loop, _⟩ := labeledWalk_of_append_words hwalk_s_rem
  obtain ⟨mx, hmx1, hmx_loop⟩ := elimConf <|
    ((G.isPropagatingVertex_iff y).mp ((G.isPropagating_iff.mp hprop) y))
      (mkConf ((G.stepWord_one y y).mpr rfl) hy_loop) x
  rw [G.stepWord_one] at hmx1
  subst hmx1
  cases hdet.stepWord_unique (stepWord_ofList_of_labeledWalk hwalk_s_loop) hmx_loop
  obtain ⟨_, _, _, _, hloop_last, _, _⟩ := labeledWalk_dropLast_of_ne_nil hwalk_s_loop hloop_ne
  have hx_in_loop : x ∈ vs_loop := by
    rw [hloop_last]
    simp
  cases w₁ with
  | nil =>
    cases hwalk_s₁
    rw [List.nil_append, List.nodup_cons] at hnd
    exact hnd.1 (List.mem_append_left _ hx_in_loop)
  | cons a w₁' =>
    obtain ⟨_, _, _, _, hvs₁_last, _, _⟩ :=
      labeledWalk_dropLast_of_ne_nil hwalk_s₁ (List.cons_ne_nil a w₁')
    have hx_in_vs₁ : x ∈ vs₁ := by
      rw [hvs₁_last]
      simp
    have hnd_vs := (List.nodup_cons.mp hnd).2
    exact (List.nodup_append.mp hnd_vs).2.2 x hx_in_vs₁ x
      (List.mem_append_left _ hx_in_loop) rfl

private theorem nodup_dropLast_of_propagating_labeledWalk {G : LabeledGraph V A}
    (hdet : G.IsDeterministic) (hprop : G.IsPropagating)
    {s t m m' : V} {w : List A} {vs ws : List V}
    (hw_s : G.LabeledWalk s w vs m) (hw_t : G.LabeledWalk t w ws m')
    (hnd : (s :: vs.dropLast).Nodup) : (t :: ws.dropLast).Nodup := by
  by_cases hw_nil : w = []
  · subst hw_nil
    cases hw_t
    simp
  · obtain ⟨w₀, _, _, hw_eq₁, _, hwalk_s₀, _⟩ := labeledWalk_dropLast_of_ne_nil hw_s hw_nil
    obtain ⟨w₀', _, _, hw_eq₂, _, hwalk_t₀, _⟩ := labeledWalk_dropLast_of_ne_nil hw_t hw_nil
    have hw₀_eq : w₀' = w₀ := List.append_inj_left' (hw_eq₂.symm.trans hw_eq₁) (by simp)
    subst hw₀_eq
    exact nodup_of_propagating_labeledWalk hdet hprop hwalk_s₀ hwalk_t₀ hnd

/-- A deterministic source-complete graph is propagating if and only if it is
elementary-propagating. -/
theorem isPropagating_iff_isElementaryPropagating {G : LabeledGraph V A}
    (hdet : G.IsDeterministic) (hsc : G.IsSourceComplete) :
    G.IsPropagating ↔ G.IsElementaryPropagating := by
  refine ⟨fun hprop ↦ ?_, fun helem ↦ ?_⟩
  · rw [isElementaryPropagating_iff]
    intro s
    rw [isElementaryPropagatingVertex_iff]
    intro u v hc t
    obtain ⟨huv, m, vs₁, vs₂, hw₁, hw₂, hnd⟩ := (G.elementaryCycle_iff s u v).mp hc
    obtain ⟨m', hm'u, hm'v⟩ := elimConf <|
      ((G.isPropagatingVertex_iff s).mp ((G.isPropagating_iff.mp hprop) s))
        (hasConfluentWord_of_elementaryCycle hc) t
    obtain ⟨ws₁, tw₁⟩ := (stepWord_iff_exists_labeledWalk G t u m').mp hm'u
    obtain ⟨ws₂, tw₂⟩ := (stepWord_iff_exists_labeledWalk G t v m').mp hm'v
    refine (G.elementaryCycle_iff t u v).mpr ⟨huv, m', ws₁, ws₂, tw₁, tw₂, ?_⟩
    have hs_cons := List.nodup_cons.mp hnd
    have hs_app := List.nodup_append.mp hs_cons.2
    have ht_cons₁ := List.nodup_cons.mp <| nodup_of_propagating_labeledWalk hdet hprop hw₁ tw₁
      (List.nodup_cons.mpr ⟨fun h ↦ hs_cons.1 (List.mem_append_left _ h), hs_app.1⟩)
    have ht_cons₂ := List.nodup_cons.mp <|
      nodup_dropLast_of_propagating_labeledWalk hdet hprop hw₂ tw₂
        (List.nodup_cons.mpr ⟨fun h ↦ hs_cons.1 (List.mem_append_right _ h), hs_app.2.1⟩)
    rw [List.nodup_cons]
    refine ⟨fun h ↦ ?_,
      List.nodup_append.mpr ⟨ht_cons₁.2, ht_cons₂.2, fun y hy₁ y' hy₂ hyy' ↦ ?_⟩⟩
    · rcases List.mem_append.mp h with h₁ | h₂
      · exact ht_cons₁.1 h₁
      · exact ht_cons₂.1 h₂
    · subst hyy'
      obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hy₁
      obtain ⟨u₁, u₂, hu_eq, hu₁_ne, tw_u₁, _⟩ := labeledWalk_of_append_vertices tw₁
      have hws₂_ne : ws₂ ≠ [] := fun hnil ↦ by simp [hnil] at hy₂
      obtain ⟨B₁, B₂, hdrop_eq⟩ := List.append_of_mem hy₂
      have hws₂_split : ws₂ = B₁ ++ y :: (B₂ ++ [ws₂.getLast hws₂_ne]) := by
        conv_lhs => rw [(List.dropLast_append_getLast hws₂_ne).symm, hdrop_eq]
        simp [List.append_assoc]
      rw [hws₂_split] at tw₂
      obtain ⟨v₁, v₂, hv_eq, hv₁_ne, tw_v₁, tw_v₂⟩ := labeledWalk_of_append_vertices tw₂
      have hv₂_ne : v₂ ≠ [] := fun hnil ↦ by
        have hlen := labeledWalk_length tw_v₂
        simp [hnil] at hlen
      obtain ⟨z, hzu, hzv⟩ := elimConf <|
        ((G.isPropagatingVertex_iff t).mp ((G.isPropagating_iff.mp hprop) t))
          (mkConf (stepWord_ofList_of_labeledWalk tw_u₁) (stepWord_ofList_of_labeledWalk tw_v₁)) s
      rw [hu_eq] at hw₁
      obtain ⟨z₁, C₁, C₂, rfl, hw_u₁, _⟩ := labeledWalk_of_append_words hw₁
      cases hdet.stepWord_unique (stepWord_ofList_of_labeledWalk hw_u₁) hzu
      obtain ⟨_, _, _, _, hC₁_last, _, _⟩ := labeledWalk_dropLast_of_ne_nil hw_u₁ hu₁_ne
      have hz_in_C₁ : z ∈ C₁ := by
        rw [hC₁_last]
        simp
      rw [hv_eq] at hw₂
      obtain ⟨z₂, D₁, D₂, rfl, hw_v₁, hw_v₂⟩ := labeledWalk_of_append_words hw₂
      cases hdet.stepWord_unique (stepWord_ofList_of_labeledWalk hw_v₁) hzv
      obtain ⟨_, _, _, _, hD₁_last, _, _⟩ := labeledWalk_dropLast_of_ne_nil hw_v₁ hv₁_ne
      have hz_in_D₁ : z ∈ D₁ := by
        rw [hD₁_last]
        simp
      have hD₂_ne : D₂ ≠ [] := fun hnil ↦ by
        have hlen := labeledWalk_length hw_v₂
        rw [hnil] at hlen
        exact hv₂_ne (List.length_eq_zero_iff.mp hlen.symm)
      have hz_in_drop : z ∈ (D₁ ++ D₂).dropLast := by
        rw [List.dropLast_append_of_ne_nil hD₂_ne]
        exact List.mem_append_left _ hz_in_D₁
      exact hs_app.2.2 z (List.mem_append_left _ hz_in_C₁) z hz_in_drop rfl
  · rw [isPropagating_iff_elementaryCycle_imp hsc]
    intro s t u v hc
    exact hasConfluentWord_of_elementaryCycle
      (((G.isElementaryPropagatingVertex_iff s).mp
        ((G.isElementaryPropagating_iff.mp helem) s)) hc t)

/-- A deterministic graph is propagating if and only if it is forward vertex-transitive. -/
theorem isPropagating_iff_isForwardVertexTransitive {G : LabeledGraph V A}
    (hdet : G.IsDeterministic) :
    G.IsPropagating ↔ G.IsForwardVertexTransitive := by
  rw [isPropagating_iff, isForwardVertexTransitive_iff]
  simp only [isPropagatingVertex_iff, accessibleIso_iff_confluent hdet]
  exact ⟨fun h s t u v ↦ ⟨fun hs ↦ h s hs t, fun ht ↦ h t ht s⟩,
    fun h r u v hr s ↦ (h r s u v).mp hr⟩

/-- A deterministic graph `G` with root `r` is propagating iff `r` and every immediate successor
`s` of `r` share the same confluent words. -/
theorem isPropagating_iff_step_confluent {G : LabeledGraph V A} {r : V}
    (hdet : G.IsDeterministic) (hr : G.IsRoot r) :
    G.IsPropagating ↔
      ∀ s : V, G.UnlabeledAdj r s →
        ∀ u v : FreeMonoid A, G.HasConfluentWord r u v ↔ G.HasConfluentWord s u v := by
  rw [isPropagating_iff_isForwardVertexTransitive hdet, isForwardVertexTransitive_iff_adj_root hr]
  simp only [accessibleIso_iff_confluent hdet]

private theorem exists_preimage_stepWord_of_isTargetComplete {G : LabeledGraph V A}
    (htc : G.IsTargetComplete) {r s : V} {w : FreeMonoid A} (hstep : G.StepWord r w s)
    (target : V) : ∃ r₀ : V, G.StepWord r₀ w target := by
  induction w using FreeMonoid.inductionOn' generalizing r target with
  | one => exact ⟨target, (G.stepWord_one target target).mpr rfl⟩
  | of_mul a w ih =>
    obtain ⟨r₁, hra, hr₁w⟩ := (G.stepWord_of_mul r s a w).mp hstep
    obtain ⟨r₀', hr₀'w⟩ := ih hr₁w target
    have htc' := (G.isTargetCompleteVertex_iff r₀').mp ((G.isTargetComplete_iff.mp htc) r₀')
    obtain ⟨r₀, hr₀a⟩ := (G.reverse.isSourceCompleteVertex_iff r₀').mp htc' a
      ((G.reverse.mem_labels_iff a).mpr ⟨r₁, r, (G.reverse_edge r₁ a r).mpr hra⟩)
    exact ⟨r₀, (G.stepWord_of_mul r₀ target a w).mpr
      ⟨r₀', (G.reverse_edge r₀' a r₀).mp hr₀a, hr₀'w⟩⟩

/-- A deterministic target-complete graph with root `r` is propagating if and only if `r` is a
propagating vertex. -/
theorem isPropagating_iff_root_propagating {G : LabeledGraph V A} {r : V}
    (hdet : G.IsDeterministic) (htc : G.IsTargetComplete) (hr : G.IsRoot r) :
    G.IsPropagating ↔ G.IsPropagatingVertex r := by
  rw [isPropagating_iff]
  refine ⟨fun h ↦ h r, fun hrprop s ↦ (G.isPropagatingVertex_iff s).mpr fun u v hs_conf t ↦ ?_⟩
  obtain ⟨w, hrws⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hr s)
  obtain ⟨r₀, hr₀wr⟩ := exists_preimage_stepWord_of_isTargetComplete htc hrws r
  obtain ⟨m, hsu, hsv⟩ := elimConf hs_conf
  have hr_wu_wv := mkConf ((G.stepWord_mul r m w u).mpr ⟨s, hrws, hsu⟩)
    ((G.stepWord_mul r m w v).mpr ⟨s, hrws, hsv⟩)
  obtain ⟨m', hr₀_wu, hr₀_wv⟩ := elimConf (((G.isPropagatingVertex_iff r).mp hrprop) hr_wu_wv r₀)
  obtain ⟨r₁, hr₀_w₁, hr₁_u⟩ := (G.stepWord_mul r₀ m' w u).mp hr₀_wu
  obtain ⟨r₂, hr₀_w₂, hr₂_v⟩ := (G.stepWord_mul r₀ m' w v).mp hr₀_wv
  cases hdet.stepWord_unique hr₀_w₁ hr₀wr
  cases hdet.stepWord_unique hr₀_w₂ hr₀wr
  exact ((G.isPropagatingVertex_iff r).mp hrprop) (mkConf hr₁_u hr₂_v) t

end ElementaryCyclesAndForwardTransitivity

end LabeledGraph

end Papers.arxiv_1903_06521
