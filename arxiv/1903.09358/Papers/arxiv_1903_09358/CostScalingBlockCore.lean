module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09358.CostScalingSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Core for 4-BCP Blocking Flow DFS (Section 3.3)

Establishes the graph-theoretic machinery underlying the `O(k * B)` blocking-flow DFS in `Refine`
(`main.tex:1058-1122`):
* `IsStrictAdmissibleResFlow`, `flipArc`, `flipArcs`, `addResArc`, `addResArcs`: flipping disjoint
  strictly admissible (`c_π < 0`) residual trails and cycles without ever flipping an arc twice.
* `imbalance_flipArcs`, `unitDegreeInv_flipArcs`, `totalExcess_flipArcs_path`: exact imbalance,
  total excess, `UnitDegreeInv`, and `IsThetaOptimal` preservation for paths and cycles.
* `AliveStep`, `DeadUnusedInv`, `DeadClosedInv`, `exists_strict_step_of_reach`: length-1/2/3 alive
  steps through unused dead vertices and dead-vertex saturation/blocking invariants.
-/

namespace Papers.arxiv_1903_09358

public section

variable {r n : ℕ}

/-! ### Residual Arc Geometry & Strict Admissible Residual Pseudoflows -/

theorem ResArc.src_ne_dst (e : ResArc r n) : e.src ≠ e.dst := by
  rcases e with ⟨arc, fwd⟩
  cases fwd <;> cases arc <;> simp [ResArc.src_eq_ite, ResArc.dst_eq_ite]

theorem ResArc.ext_src_dst {e₁ e₂ : ResArc r n} (hs : e₁.src = e₂.src) (hd : e₁.dst = e₂.dst) :
    e₁ = e₂ := by
  rcases e₁ with ⟨a₁, f₁⟩
  rcases e₂ with ⟨a₂, f₂⟩
  cases f₁ <;> cases f₂ <;> cases a₁ <;> cases a₂ <;>
    simp_all [ResArc.src_eq_ite, ResArc.dst_eq_ite]

/-- A residual pseudoflow `g` is strictly admissible for `(f₀, π)` if every active residual arc
`e` of `g` lies in `N_{f₀}` and has strictly negative reduced cost `c_π(e) < 0`. -/
@[expose] def IsStrictAdmissibleResFlow (c : Fin r × Fin n → ℝ) (f₀ : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (g : ResPseudoflow r n) : Prop :=
  ∀ e : ResArc r n, g e = true → IsStrictAdmissibleResArc c f₀ π e

theorem IsStrictAdmissibleResFlow.isAdmissible {c : Fin r × Fin n → ℝ} {f₀ : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {g : ResPseudoflow r n} (hg : IsStrictAdmissibleResFlow c f₀ π g) :
    IsAdmissibleResFlow c f₀ π g :=
  fun e he => ⟨(hg e he).1, le_of_lt (hg e he).2⟩

theorem isStrictAdmissibleResFlow_zero (c : Fin r × Fin n → ℝ) (f₀ : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) : IsStrictAdmissibleResFlow c f₀ π (fun _ => false) := by
  intro _ h; cases h

/-- Flip a single residual arc `e` in pseudoflow `f`. -/
@[expose] def flipArc (f : IntPseudoflow r n) (e : ResArc r n) : IntPseudoflow r n :=
  Function.update f e.arc e.forward

/-- Add a single residual arc `e` to residual pseudoflow `g`. -/
@[expose] def addResArc (g : ResPseudoflow r n) (e : ResArc r n) : ResPseudoflow r n :=
  Function.update g e true

theorem addResArc_eq_update (g : ResPseudoflow r n) (e : ResArc r n) :
    addResArc g e = Function.update g e true := rfl

/-- Flip a list of residual arcs sequentially. -/
@[expose] def flipArcs (f : IntPseudoflow r n) (es : List (ResArc r n)) : IntPseudoflow r n :=
  es.foldl flipArc f

/-- Add a list of residual arcs sequentially to a residual pseudoflow. -/
@[expose] def addResArcs (g : ResPseudoflow r n) (es : List (ResArc r n)) : ResPseudoflow r n :=
  es.foldl addResArc g

theorem addResArcs_eq_foldl (g : ResPseudoflow r n) (es : List (ResArc r n)) :
    addResArcs g es = es.foldl addResArc g := rfl

theorem flipArc_self (f : IntPseudoflow r n) (e : ResArc r n) :
    flipArc f e e.arc = e.forward :=
  Function.update_self _ _ _

theorem flipArc_of_ne (f : IntPseudoflow r n) (e : ResArc r n) {a : NetArc r n} (h : a ≠ e.arc) :
    flipArc f e a = f a :=
  Function.update_of_ne h _ _

theorem flipArc_strict_shrink {c : Fin r × Fin n → ℝ} {f : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {e e' : ResArc r n}
    (he : IsStrictAdmissibleResArc c f π e) (he' : IsStrictAdmissibleResArc c (flipArc f e) π e') :
    IsStrictAdmissibleResArc c f π e' := by
  refine ⟨?_, he'.2⟩
  by_cases ha : e'.arc = e.arc
  · exfalso
    rcases e with ⟨a, fwd⟩
    rcases e' with ⟨a', fwd'⟩
    dsimp only at ha
    rcases ha with rfl
    have hres := he'.1
    simp only [ResArc.inResidual_eq_ite, flipArc, Function.update_self] at hres
    cases fwd <;> cases fwd'
    · simp at hres
    · have hrev := ResArc.reducedCost_rev c π ⟨a', false⟩
      simp only [ResArc.rev_eq, Bool.not_false] at hrev
      linarith [he.2, he'.2]
    · have hrev := ResArc.reducedCost_rev c π ⟨a', true⟩
      simp only [ResArc.rev_eq, Bool.not_true] at hrev
      linarith [he.2, he'.2]
    · simp at hres
  · have hres := he'.1
    cases hf : e'.forward <;>
      simpa [ResArc.inResidual_eq_ite, hf, flipArc_of_ne f e ha] using hres

theorem flipArc_augmentFlow {c : Fin r × Fin n → ℝ} {f₀ : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {g : ResPseudoflow r n} {e : ResArc r n}
    (hg : IsStrictAdmissibleResFlow c f₀ π g)
    (he : IsStrictAdmissibleResArc c (augmentFlow f₀ g) π e) :
    g e = false ∧ g ⟨e.arc, !e.forward⟩ = false ∧
    IsStrictAdmissibleResArc c f₀ π e ∧
    flipArc (augmentFlow f₀ g) e = augmentFlow f₀ (addResArc g e) ∧
    IsStrictAdmissibleResFlow c f₀ π (addResArc g e) ∧
    (resSupp (addResArc g e)).card = (resSupp g).card + 1 := by
  have hge : g e = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    have hres0 := (hg e h).1
    have hres := he.1
    rcases e with ⟨a, fwd⟩
    cases fwd
    · simp only [ResArc.inResidual_eq_ite, Bool.false_eq_true, ↓reduceIte,
        augmentFlow_eq_ite] at hres0 hres
      have hno : g ⟨a, true⟩ = false := Bool.eq_false_iff.mpr fun h2 => by
        have := (hg ⟨a, true⟩ h2).1
        simp [ResArc.inResidual_eq_ite, hres0] at this
      simp [hno, h] at hres
    · simp only [ResArc.inResidual_eq_ite, ↓reduceIte, augmentFlow_eq_ite] at hres0 hres
      simp [h, hres0] at hres
  have hgrev : g ⟨e.arc, !e.forward⟩ = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    have hlt := (hg ⟨e.arc, !e.forward⟩ h).2
    have hrev := ResArc.reducedCost_rev c π e
    simp only [ResArc.rev_eq] at hrev
    linarith [he.2]
  have hf_eq : augmentFlow f₀ g e.arc = f₀ e.arc := by
    rcases e with ⟨a, fwd⟩
    cases fwd
    · simp only [Bool.not_false] at hgrev
      simp [augmentFlow_eq_ite, hge, hgrev]
    · simp only [Bool.not_true] at hgrev
      simp [augmentFlow_eq_ite, hge, hgrev]
  have he0 : IsStrictAdmissibleResArc c f₀ π e := by
    refine ⟨?_, he.2⟩
    rcases e with ⟨a, fwd⟩
    cases fwd <;> simpa [ResArc.inResidual_eq_ite, hf_eq] using he.1
  have haug_eq : flipArc (augmentFlow f₀ g) e = augmentFlow f₀ (addResArc g e) := by
    ext a
    by_cases ha : a = e.arc
    · subst ha
      rw [flipArc_self]
      rcases e with ⟨a, fwd⟩
      cases fwd
      · have hne : (⟨a, true⟩ : ResArc r n) ≠ ⟨a, false⟩ := by simp
        simp only [augmentFlow_eq_ite, addResArc, Function.update_of_ne hne, Function.update_self]
        simp only [Bool.not_false] at hgrev
        have hft : f₀ a = true := by simpa [ResArc.inResidual_eq_ite] using he0.1
        simp [hgrev, hft]
      · have hff : f₀ a = false := by simpa [ResArc.inResidual_eq_ite] using he0.1
        simp [augmentFlow_eq_ite, addResArc, hff]
    · rw [flipArc_of_ne _ _ ha]
      have hne1 : (⟨a, true⟩ : ResArc r n) ≠ e := fun h => ha (congrArg ResArc.arc h)
      have hne2 : (⟨a, false⟩ : ResArc r n) ≠ e := fun h => ha (congrArg ResArc.arc h)
      simp [augmentFlow_eq_ite, addResArc, Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hg' : IsStrictAdmissibleResFlow c f₀ π (addResArc g e) := by
    intro e' he'
    by_cases hEq : e' = e
    · subst hEq; exact he0
    · rw [addResArc, Function.update_of_ne hEq] at he'
      exact hg e' he'
  have hsupp_eq : resSupp (addResArc g e) = insert e (resSupp g) := by
    ext e'
    simp only [mem_resSupp, Finset.mem_insert, addResArc]
    by_cases hEq : e' = e
    · subst hEq; simp
    · simp [hEq]
  have hnotmem : e ∉ resSupp g := by simp [mem_resSupp, hge]
  refine ⟨hge, hgrev, he0, haug_eq, hg', ?_⟩
  rw [hsupp_eq, Finset.card_insert_of_notMem hnotmem]

theorem imbalance_flipArc (k : ℕ) {f : IntPseudoflow r n} {e : ResArc r n}
    (hres : e.inResidual f) (v : NetVertex r n) :
    imbalance k (flipArc f e) v =
      imbalance k f v + (if v = e.dst then 1 else 0) - (if v = e.src then 1 else 0) := by
  have hdiff : ∀ a : NetArc r n, flowVal (flipArc f e a) - flowVal (f a) =
      if a = e.arc then (if e.forward then 1 else -1) else 0 := by
    intro a
    by_cases ha : a = e.arc
    · subst ha
      rw [flipArc_self]
      cases hf : e.forward
      · have hft : f e.arc = true := by simpa [ResArc.inResidual_eq_ite, hf] using hres
        simp [hft, flowVal_eq_ite]
      · have hff : f e.arc = false := by simpa [ResArc.inResidual_eq_ite, hf] using hres
        simp [hff, flowVal_eq_ite]
    · simp [flipArc_of_ne f e ha, ha]
  have hsum_in :
      (∑ a ∈ Finset.univ.filter (fun a : NetArc r n => a.dst = v),
          flowVal (flipArc f e a)) -
        (∑ a ∈ Finset.univ.filter (fun a : NetArc r n => a.dst = v), flowVal (f a)) =
        if e.arc.dst = v then (if e.forward then 1 else -1) else 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hdiff]
    by_cases hd : e.arc.dst = v
    · rw [Finset.sum_eq_single e.arc]
      · simp [hd]
      · intro b _ hb; simp [hb]
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
    · rw [Finset.sum_eq_zero]
      · simp [hd]
      · intro b hb
        have hne : b ≠ e.arc := fun h => hd (h ▸ (Finset.mem_filter.mp hb).2)
        simp [hne]
  have hsum_out :
      (∑ a ∈ Finset.univ.filter (fun a : NetArc r n => a.src = v),
          flowVal (flipArc f e a)) -
        (∑ a ∈ Finset.univ.filter (fun a : NetArc r n => a.src = v), flowVal (f a)) =
        if e.arc.src = v then (if e.forward then 1 else -1) else 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hdiff]
    by_cases hs : e.arc.src = v
    · rw [Finset.sum_eq_single e.arc]
      · simp [hs]
      · intro b _ hb; simp [hb]
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    · rw [Finset.sum_eq_zero]
      · simp [hs]
      · intro b hb
        have hne : b ≠ e.arc := fun h => hs (h ▸ (Finset.mem_filter.mp hb).2)
        simp [hne]
  have himb_diff : imbalance k (flipArc f e) v - imbalance k f v =
      (if e.arc.dst = v then (if e.forward then 1 else -1) else 0) -
      (if e.arc.src = v then (if e.forward then 1 else -1) else 0) := by
    simp only [imbalance_eq_sub]
    linarith
  rcases e with ⟨arc, fwd⟩
  have hne_arc : arc.src ≠ arc.dst := ResArc.src_ne_dst ⟨arc, true⟩
  cases fwd <;>
    simp only [ResArc.src_eq_ite, ResArc.dst_eq_ite, Bool.false_eq_true,
      ↓reduceIte] at himb_diff ⊢
  · by_cases hs : arc.src = v
    · subst hs
      simp only [↓reduceIte, hne_arc, hne_arc.symm] at himb_diff ⊢; linarith
    · by_cases hd : arc.dst = v
      · subst hd
        simp only [↓reduceIte, hne_arc, hne_arc.symm] at himb_diff ⊢; linarith
      · have hs' : v ≠ arc.src := fun h => hs h.symm
        have hd' : v ≠ arc.dst := fun h => hd h.symm
        simp only [hs, hd, ↓reduceIte] at himb_diff
        simp only [hs', hd', ↓reduceIte]; linarith
  · by_cases hs : arc.src = v
    · subst hs
      simp only [↓reduceIte, hne_arc, hne_arc.symm] at himb_diff ⊢; linarith
    · by_cases hd : arc.dst = v
      · subst hd
        simp only [↓reduceIte, hne_arc, hne_arc.symm] at himb_diff ⊢; linarith
      · have hs' : v ≠ arc.src := fun h => hs h.symm
        have hd' : v ≠ arc.dst := fun h => hd h.symm
        simp only [hs, hd, ↓reduceIte] at himb_diff
        simp only [hs', hd', ↓reduceIte]; linarith

/-! ### Directed Residual Trails, Path Augmentation & Cycle Canceling -/

/-- A list of residual arcs `es` forms a directed trail from `u` to `w`. -/
@[expose] def IsResTrail : List (ResArc r n) → NetVertex r n → NetVertex r n → Prop
  | [], u, w => u = w
  | e :: es, u, w => e.src = u ∧ IsResTrail es e.dst w

theorem isResTrail_append {es₁ es₂ : List (ResArc r n)} {u v w : NetVertex r n}
    (h1 : IsResTrail es₁ u v) (h2 : IsResTrail es₂ v w) :
    IsResTrail (es₁ ++ es₂) u w := by
  induction es₁ generalizing u with
  | nil => simp only [IsResTrail] at h1; subst h1; exact h2
  | cons e rest ih => exact ⟨h1.1, ih h1.2⟩

theorem arc_nodup_of_strict_nodup {c : Fin r × Fin n → ℝ} {π : NetVertex r n → ℝ}
    {es : List (ResArc r n)} (hnd : es.Nodup) (hneg : ∀ e ∈ es, e.reducedCost c π < 0) :
    (es.map ResArc.arc).Nodup := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2 (fun x hx => hneg x (List.mem_cons_of_mem e hx))⟩
    rintro ⟨e', he', ha⟩
    have h1 := hneg e List.mem_cons_self
    have h2 := hneg e' (List.mem_cons_of_mem e he')
    rcases e with ⟨a, f1⟩; rcases e' with ⟨a', f2⟩
    dsimp only at ha; rcases ha with rfl
    cases f1 <;> cases f2
    · exact hnd.1 he'
    · have hrev := ResArc.reducedCost_rev c π ⟨a', false⟩
      simp only [ResArc.rev_eq, Bool.not_false] at hrev; linarith
    · have hrev := ResArc.reducedCost_rev c π ⟨a', true⟩
      simp only [ResArc.rev_eq, Bool.not_true] at hrev; linarith
    · exact hnd.1 he'

/-- Core induction lemma for flipping a strictly admissible arc-disjoint residual trail `es`:
preserves strict admissibility of `g`, grows `resSupp g` by `es.length`, only shrinks strictly
admissible arcs, and shifts `imbalance` by `+1` at `w` and `-1` at `u`. -/
theorem flipArcs_trail_props {c : Fin r × Fin n → ℝ} {k : ℕ} {f₀ : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} :
    ∀ (es : List (ResArc r n)) (g : ResPseudoflow r n) (u w : NetVertex r n),
      IsStrictAdmissibleResFlow c f₀ π g →
      (es.map ResArc.arc).Nodup →
      (∀ e ∈ es, IsStrictAdmissibleResArc c (augmentFlow f₀ g) π e) →
      IsResTrail es u w →
      flipArcs (augmentFlow f₀ g) es = augmentFlow f₀ (addResArcs g es) ∧
      IsStrictAdmissibleResFlow c f₀ π (addResArcs g es) ∧
      (resSupp (addResArcs g es)).card = (resSupp g).card + es.length ∧
      (∀ e', IsStrictAdmissibleResArc c (flipArcs (augmentFlow f₀ g) es) π e' →
        IsStrictAdmissibleResArc c (augmentFlow f₀ g) π e') ∧
      (∀ v, imbalance k (flipArcs (augmentFlow f₀ g) es) v =
        imbalance k (augmentFlow f₀ g) v + (if v = w then 1 else 0) - (if v = u then 1 else 0)) ∧
      (∀ a, a ∉ es.map ResArc.arc → flipArcs (augmentFlow f₀ g) es a = augmentFlow f₀ g a) ∧
      (∀ e ∈ es, flipArcs (augmentFlow f₀ g) es e.arc = e.forward)
  | [], g, u, w, hg, _, _, htr => by
    simp only [IsResTrail] at htr; subst htr
    refine ⟨rfl, hg, by simp [addResArcs], fun _ h => h, fun v => by simp [flipArcs],
      fun _ _ => rfl, fun _ h => by cases h⟩
  | e :: rest, g, u, w, hg, hnd, hstr, htr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have he : IsStrictAdmissibleResArc c (augmentFlow f₀ g) π e := hstr e List.mem_cons_self
    obtain ⟨_, _, _, haug1, hg1, hcard1⟩ := flipArc_augmentFlow hg he
    have hrest_str :
        ∀ e' ∈ rest, IsStrictAdmissibleResArc c (augmentFlow f₀ (addResArc g e)) π e' := by
      intro e' he'
      have hne : e'.arc ≠ e.arc := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨e', he', rfl⟩)
      have hs' := hstr e' (List.mem_cons_of_mem e he')
      rw [← haug1]
      refine ⟨?_, hs'.2⟩
      cases hf : e'.forward <;>
        simpa [ResArc.inResidual_eq_ite, hf, flipArc_of_ne _ e hne] using hs'.1
    obtain ⟨haug2, hg2, hcard2, hshr2, himb2, hoth2, hset2⟩ :=
      flipArcs_trail_props rest (addResArc g e) e.dst w hg1 hnd.2 hrest_str htr.2
    simp only [flipArcs, addResArcs, List.foldl_cons] at haug2 hg2 hcard2 hshr2 himb2 hoth2 hset2 ⊢
    rw [haug1]
    refine ⟨haug2, hg2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcard2, hcard1]; simp; omega
    · intro e' he'
      have h1 := hshr2 e' he'
      rw [← haug1] at h1
      exact flipArc_strict_shrink he h1
    · intro v
      rw [himb2 v, ← haug1, imbalance_flipArc k he.1 v, htr.1]
      split_ifs <;> ring
    · intro a ha
      simp only [List.map_cons, List.mem_cons, not_or] at ha
      rw [hoth2 a ha.2, ← haug1, flipArc_of_ne _ e ha.1]
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | hmem
      · rw [hoth2 e'.arc hnd.1, ← haug1, flipArc_self]
      · exact hset2 e' hmem

/-- **Unit left-degree preservation** for flipping any strictly admissible trail `es` that never
enters a deficit vertex except possibly at its final endpoint `w` (with `u ≠ w`). -/
theorem unitDegreeInv_flipArcs {c : Fin r × Fin n → ℝ} {k : ℕ} {f₀ : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {g : ResPseudoflow r n} {es : List (ResArc r n)}
    {u w : NetVertex r n}
    (hg : IsStrictAdmissibleResFlow c f₀ π g)
    (hunit : UnitDegreeInv (augmentFlow f₀ g))
    (hnd : (es.map ResArc.arc).Nodup)
    (hstr : ∀ e ∈ es, IsStrictAdmissibleResArc c (augmentFlow f₀ g) π e)
    (htr : IsResTrail es u w)
    (hend : u = w ∨ (IsExcess k (augmentFlow f₀ g) u ∧ IsDeficit k (augmentFlow f₀ g) w))
    (hno_def : ∀ e ∈ es, IsDeficit k (augmentFlow f₀ g) e.dst → e.dst = w ∧ u ≠ w) :
    UnitDegreeInv (flipArcs (augmentFlow f₀ g) es) := by
  obtain ⟨_, _, _, _, himb, hoth, _⟩ := flipArcs_trail_props (k := k) es g u w hg hnd hstr htr
  set f := augmentFlow f₀ g
  set f' := flipArcs f es
  intro a
  by_cases hnn : 0 ≤ imbalance k f' (.left a)
  · have hl := imbalance_left k f' a
    cases f' (.srcToLeft a) <;> simp only [flowVal_eq_ite] at hl <;> omega
  · push Not at hnn
    have himb_a : imbalance k f' (.left a) =
        imbalance k f (.left a) + (if (.left a : NetVertex r n) = w then 1 else 0) -
          (if (.left a : NetVertex r n) = u then 1 else 0) := himb (.left a)
    have hcases : imbalance k f (.left a) = -1 ∧ f (.srcToLeft a) = false ∧
        ¬((.left a : NetVertex r n) = w ∧ u ≠ w) ∧ imbalance k f' (.left a) = -1 := by
      have hl_f := imbalance_left k f a
      have hdeg_f := hunit a
      rcases hend with rfl | ⟨hu, _⟩
      · have hEq : imbalance k f' (.left a) = imbalance k f (.left a) := by
          split_ifs at himb_a <;> linarith
        have hsrc : f (.srcToLeft a) = false := by
          cases hfa : f (.srcToLeft a)
          · rfl
          · simp only [hfa, flowVal_eq_ite, ↓reduceIte] at hl_f; omega
        simp only [hsrc, flowVal_eq_ite, Bool.false_eq_true, ↓reduceIte] at hl_f
        refine ⟨by omega, hsrc, fun h => h.2 rfl, by omega⟩
      · have hnot_u : (.left a : NetVertex r n) ≠ u := by
          intro hEq
          have hpos : 0 < imbalance k f (.left a) := hEq ▸ hu
          split_ifs at himb_a <;> omega
        have hdef_lt : imbalance k f (.left a) < 0 := by
          split_ifs at himb_a <;> omega
        have hsrc : f (.srcToLeft a) = false := by
          cases hfa : f (.srcToLeft a)
          · rfl
          · simp only [hfa, flowVal_eq_ite, ↓reduceIte] at hl_f; omega
        simp only [hsrc, flowVal_eq_ite, Bool.false_eq_true, ↓reduceIte] at hl_f
        have hneg1 : imbalance k f (.left a) = -1 := by omega
        have hnot_w : (.left a : NetVertex r n) ≠ w := by
          intro hw
          split_ifs at himb_a; omega
        have himb_f'_eq : imbalance k f' (.left a) = -1 := by
          simp only [hnot_w, hnot_u, ↓reduceIte] at himb_a; omega
        exact ⟨hneg1, hsrc, fun h => hnot_w h.1, himb_f'_eq⟩
    obtain ⟨himb_f_eq, hsrc_f, hnot_w_ne, himb_f'_eq⟩ := hcases
    have hdef_f : IsDeficit k f (.left a) := by rw [isDeficit_iff]; omega
    have hnot_src_arc : NetArc.srcToLeft a ∉ es.map ResArc.arc := by
      intro hm
      obtain ⟨e, he, hae⟩ := List.mem_map.mp hm
      have hres := (hstr e he).1
      rcases e with ⟨arc, fwd⟩
      dsimp only at hae; rcases hae with rfl
      cases fwd
      · simp [ResArc.inResidual_eq_ite, hsrc_f] at hres
      · exact hnot_w_ne (hno_def ⟨.srcToLeft a, true⟩ he hdef_f)
    have hsrc_f' : f' (.srcToLeft a) = false := (hoth (.srcToLeft a) hnot_src_arc).trans hsrc_f
    have hl_f' := imbalance_left k f' a
    simp only [hsrc_f', flowVal_eq_ite, Bool.false_eq_true, ↓reduceIte] at hl_f'
    omega

/-- Path augmentation drops `totalExcess` by exactly `1` and preserves `excessSub`/`deficitSub`. -/
theorem totalExcess_flipArcs_path {c : Fin r × Fin n → ℝ} {k : ℕ} {f₀ : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {g : ResPseudoflow r n} {es : List (ResArc r n)}
    {u w : NetVertex r n}
    (hg : IsStrictAdmissibleResFlow c f₀ π g)
    (hnd : (es.map ResArc.arc).Nodup)
    (hstr : ∀ e ∈ es, IsStrictAdmissibleResArc c (augmentFlow f₀ g) π e)
    (htr : IsResTrail es u w)
    (hu : IsExcess k (augmentFlow f₀ g) u) (hw : IsDeficit k (augmentFlow f₀ g) w) :
    let f := augmentFlow f₀ g
    let f' := flipArcs f es
    totalExcess k f' + 1 = totalExcess k f ∧
    (∀ v, IsExcess k f' v → IsExcess k f v) ∧
    (∀ v, IsDeficit k f' v → IsDeficit k f v) := by
  dsimp only
  obtain ⟨_, _, _, _, himb, _, _⟩ := flipArcs_trail_props (k := k) es g u w hg hnd hstr htr
  set f := augmentFlow f₀ g
  set f' := flipArcs f es
  have huw : u ≠ w := fun h => by
    subst h
    have h1 : 0 < imbalance k f u := hu
    have h2 : imbalance k f u < 0 := hw
    omega
  have hpoint : ∀ v : NetVertex r n,
      (imbalance k f' v).toNat + (if v = u then 1 else 0) = (imbalance k f v).toNat := by
    intro v
    have hv : imbalance k f' v =
        imbalance k f v + (if v = w then 1 else 0) - (if v = u then 1 else 0) := himb v
    by_cases hvu : v = u
    · subst hvu
      have h1 : 0 < imbalance k f v := hu
      simp only [huw, ↓reduceIte] at hv ⊢
      omega
    · by_cases hvw : v = w
      · subst hvw
        have h2 : imbalance k f v < 0 := hw
        simp only [hvu, ↓reduceIte] at hv ⊢
        omega
      · simp only [hvu, hvw, ↓reduceIte] at hv ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [totalExcess_eq_sum]
    have hsum : (∑ v : NetVertex r n, ((imbalance k f' v).toNat + (if v = u then 1 else 0))) =
        ∑ v : NetVertex r n, (imbalance k f v).toNat :=
      Finset.sum_congr rfl fun v _ => hpoint v
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simpa using hsum
  · intro v hv
    have hv' : imbalance k f' v =
        imbalance k f v + (if v = w then 1 else 0) - (if v = u then 1 else 0) := himb v
    have hvpos : 0 < imbalance k f' v := hv
    simp only [isExcess_iff]
    by_cases hvu : v = u
    · subst hvu; exact hu
    · by_cases hvw : v = w
      · subst hvw; have h2 : imbalance k f v < 0 := hw; simp only [hvu, ↓reduceIte] at hv'; omega
      · simp only [hvu, hvw, ↓reduceIte] at hv'; omega
  · intro v hv
    have hv' : imbalance k f' v =
        imbalance k f v + (if v = w then 1 else 0) - (if v = u then 1 else 0) := himb v
    have hvneg : imbalance k f' v < 0 := hv
    simp only [isDeficit_iff]
    by_cases hvu : v = u
    · subst hvu; have h1 : 0 < imbalance k f v := hu; simp only [huw, ↓reduceIte] at hv'; omega
    · by_cases hvw : v = w
      · subst hvw; exact hw
      · simp only [hvu, hvw, ↓reduceIte] at hv'; omega

/-- Cycle canceling preserves `imbalance`, `totalExcess`, `IsExcess`, and `IsDeficit`. -/
theorem totalExcess_flipArcs_cycle {c : Fin r × Fin n → ℝ} {k : ℕ} {f₀ : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {g : ResPseudoflow r n} {es : List (ResArc r n)}
    {u : NetVertex r n}
    (hg : IsStrictAdmissibleResFlow c f₀ π g)
    (hnd : (es.map ResArc.arc).Nodup)
    (hstr : ∀ e ∈ es, IsStrictAdmissibleResArc c (augmentFlow f₀ g) π e)
    (htr : IsResTrail es u u) :
    (∀ v, imbalance k (flipArcs (augmentFlow f₀ g) es) v = imbalance k (augmentFlow f₀ g) v) ∧
    totalExcess k (flipArcs (augmentFlow f₀ g) es) = totalExcess k (augmentFlow f₀ g) := by
  obtain ⟨_, _, _, _, himb, _, _⟩ := flipArcs_trail_props (k := k) es g u u hg hnd hstr htr
  have hEq : ∀ v, imbalance k (flipArcs (augmentFlow f₀ g) es) v =
      imbalance k (augmentFlow f₀ g) v := fun v => by
    have := himb v; split_ifs at this <;> linarith
  exact ⟨hEq, by
    rw [totalExcess_eq_sum, totalExcess_eq_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [hEq v]⟩

/-! ### Alive Steps Through Unused Dead Vertices & Reachability Decomposition -/

/-- A single alive-to-alive step of length 1, 2, or 3 used by the 4-BCP blocking flow DFS. -/
inductive AliveStep (r n : ℕ) : Type
  | direct (e : ResArc r n)
  | deadLeft (a : Fin r) (b : Fin n)
  | deadRight (a : Fin r) (b : Fin n)
  | deadBoth (a : Fin r) (b : Fin n)

/-- Source alive vertex of an `AliveStep`. -/
@[expose] def AliveStep.src : AliveStep r n → NetVertex r n
  | .direct e => e.src
  | .deadLeft _ _ => .source
  | .deadRight a _ => .left a
  | .deadBoth _ _ => .source

@[simp] theorem AliveStep.src_direct (e : ResArc r n) : (AliveStep.direct e).src = e.src := rfl
@[simp] theorem AliveStep.src_deadLeft (a : Fin r) (b : Fin n) :
    (AliveStep.deadLeft a b).src = .source := rfl
@[simp] theorem AliveStep.src_deadRight (a : Fin r) (b : Fin n) :
    (AliveStep.deadRight a b).src = .left a := rfl
@[simp] theorem AliveStep.src_deadBoth (a : Fin r) (b : Fin n) :
    (AliveStep.deadBoth a b).src = .source := rfl

/-- Destination alive vertex of an `AliveStep`. -/
@[expose] def AliveStep.dst : AliveStep r n → NetVertex r n
  | .direct e => e.dst
  | .deadLeft _ b => .right b
  | .deadRight _ _ => .sink
  | .deadBoth _ _ => .sink

@[simp] theorem AliveStep.dst_direct (e : ResArc r n) : (AliveStep.direct e).dst = e.dst := rfl
@[simp] theorem AliveStep.dst_deadLeft (a : Fin r) (b : Fin n) :
    (AliveStep.deadLeft a b).dst = .right b := rfl
@[simp] theorem AliveStep.dst_deadRight (a : Fin r) (b : Fin n) :
    (AliveStep.deadRight a b).dst = .sink := rfl
@[simp] theorem AliveStep.dst_deadBoth (a : Fin r) (b : Fin n) :
    (AliveStep.deadBoth a b).dst = .sink := rfl

/-- Expanded list of residual arcs (length 1, 2, or 3) of an `AliveStep`. -/
@[expose] def AliveStep.arcs : AliveStep r n → List (ResArc r n)
  | .direct e => [e]
  | .deadLeft a b => [⟨.srcToLeft a, true⟩, ⟨.bip a b, true⟩]
  | .deadRight a b => [⟨.bip a b, true⟩, ⟨.rightToSink b, true⟩]
  | .deadBoth a b => [⟨.srcToLeft a, true⟩, ⟨.bip a b, true⟩, ⟨.rightToSink b, true⟩]

@[simp] theorem AliveStep.arcs_direct (e : ResArc r n) : (AliveStep.direct e).arcs = [e] := rfl
@[simp] theorem AliveStep.arcs_deadLeft (a : Fin r) (b : Fin n) :
    (AliveStep.deadLeft a b).arcs = [⟨.srcToLeft a, true⟩, ⟨.bip a b, true⟩] := rfl
@[simp] theorem AliveStep.arcs_deadRight (a : Fin r) (b : Fin n) :
    (AliveStep.deadRight a b).arcs = [⟨.bip a b, true⟩, ⟨.rightToSink b, true⟩] := rfl
@[simp] theorem AliveStep.arcs_deadBoth (a : Fin r) (b : Fin n) :
    (AliveStep.deadBoth a b).arcs =
      [⟨.srcToLeft a, true⟩, ⟨.bip a b, true⟩, ⟨.rightToSink b, true⟩] := rfl

/-- Optional `deadA` vertex consumed by an `AliveStep`. -/
@[expose] def AliveStep.deadAOpt : AliveStep r n → Option (Fin r)
  | .direct _ => none
  | .deadLeft a _ => some a
  | .deadRight _ _ => none
  | .deadBoth a _ => some a

@[simp] theorem AliveStep.deadAOpt_direct (e : ResArc r n) :
    (AliveStep.direct e).deadAOpt = none := rfl
@[simp] theorem AliveStep.deadAOpt_deadLeft (a : Fin r) (b : Fin n) :
    (AliveStep.deadLeft a b).deadAOpt = some a := rfl
@[simp] theorem AliveStep.deadAOpt_deadRight (a : Fin r) (b : Fin n) :
    (AliveStep.deadRight a b).deadAOpt = none := rfl
@[simp] theorem AliveStep.deadAOpt_deadBoth (a : Fin r) (b : Fin n) :
    (AliveStep.deadBoth a b).deadAOpt = some a := rfl

/-- Optional `deadB` vertex consumed by an `AliveStep`. -/
@[expose] def AliveStep.deadBOpt : AliveStep r n → Option (Fin n)
  | .direct _ => none
  | .deadLeft _ _ => none
  | .deadRight _ b => some b
  | .deadBoth _ b => some b

@[simp] theorem AliveStep.deadBOpt_direct (e : ResArc r n) :
    (AliveStep.direct e).deadBOpt = none := rfl
@[simp] theorem AliveStep.deadBOpt_deadLeft (a : Fin r) (b : Fin n) :
    (AliveStep.deadLeft a b).deadBOpt = none := rfl
@[simp] theorem AliveStep.deadBOpt_deadRight (a : Fin r) (b : Fin n) :
    (AliveStep.deadRight a b).deadBOpt = some b := rfl
@[simp] theorem AliveStep.deadBOpt_deadBoth (a : Fin r) (b : Fin n) :
    (AliveStep.deadBoth a b).deadBOpt = some b := rfl

theorem AliveStep.src_ne_dst (st : AliveStep r n) : st.src ≠ st.dst := by
  cases st with
  | direct e => exact e.src_ne_dst
  | deadLeft _ _ => simp [AliveStep.src, AliveStep.dst]
  | deadRight _ _ => simp [AliveStep.src, AliveStep.dst]
  | deadBoth _ _ => simp [AliveStep.src, AliveStep.dst]

theorem AliveStep.isResTrail (st : AliveStep r n) : IsResTrail st.arcs st.src st.dst := by
  cases st <;> simp [AliveStep.arcs, AliveStep.src, AliveStep.dst, IsResTrail, ResArc.src_eq_ite,
    ResArc.dst_eq_ite]

theorem AliveStep.arcs_length_pos (st : AliveStep r n) : 1 ≤ st.arcs.length := by
  cases st <;> simp [AliveStep.arcs]

theorem AliveStep.arcs_length_ge_two_of_deadB {st : AliveStep r n} (h : st.deadBOpt.isSome) :
    2 ≤ st.arcs.length := by
  cases st <;> simp [AliveStep.deadBOpt, AliveStep.arcs] at h ⊢

/-- Invariant on unused dead sets during blocking flow: every `a ∈ unusedDeadA` (resp.
`b ∈ unusedDeadB`) is still completely unsaturated in `f` with strict dead potential. -/
structure DeadUnusedInv (k : ℕ) (θ : ℝ) (f₀ f : IntPseudoflow r n) (π : NetVertex r n → ℝ)
    (unusedDeadA : Finset (Fin r)) (unusedDeadB : Finset (Fin n)) : Prop where
  subA : unusedDeadA ⊆ deadA k f₀
  subB : unusedDeadB ⊆ deadB k f₀
  idleSrcA : ∀ a ∈ unusedDeadA, f (.srcToLeft a) = false
  idleBipA : ∀ a ∈ unusedDeadA, ∀ b : Fin n, f (.bip a b) = false
  potA : ∀ a ∈ unusedDeadA, π (.left a) = π .source - θ
  idleSnkB : ∀ b ∈ unusedDeadB, f (.rightToSink b) = false
  idleBipB : ∀ b ∈ unusedDeadB, ∀ a : Fin r, f (.bip a b) = false
  potB : ∀ b ∈ unusedDeadB, π (.right b) = π .sink + θ

/-- Closedness invariant for already-consumed dead vertices during blocking flow:
every `a ∈ deadA k f₀ \ unusedDeadA` has no incoming strictly admissible arc in `N_f`, and
every `b ∈ deadB k f₀ \ unusedDeadB` has no outgoing strictly admissible arc in `N_f`. -/
structure DeadClosedInv (c : Fin r × Fin n → ℝ) (k : ℕ) (f₀ f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (unusedDeadA : Finset (Fin r)) (unusedDeadB : Finset (Fin n)) :
    Prop where
  noInA : ∀ a ∈ deadA k f₀, a ∉ unusedDeadA →
    ∀ e : ResArc r n, IsStrictAdmissibleResArc c f π e → e.dst ≠ .left a
  noOutB : ∀ b ∈ deadB k f₀, b ∉ unusedDeadB →
    ∀ e : ResArc r n, IsStrictAdmissibleResArc c f π e → e.src ≠ .right b

theorem deadUnusedInv_init {k : ℕ} {θ : ℝ} {f₀ : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    (hdead : DeadPotStrictInv k θ f₀ π) :
    DeadUnusedInv k θ f₀ f₀ π (deadA k f₀) (deadB k f₀) := by
  refine ⟨Finset.Subset.rfl, Finset.Subset.rfl, ?_, ?_, hdead.1, ?_, ?_, hdead.2⟩
  · intro a ha
    have hda := (mem_deadA_iff k f₀ a).mp ha
    exact Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.srcToLeft a) (mem_supp.mpr h)).2 rfl
  · intro a ha b
    have hda := (mem_deadA_iff k f₀ a).mp ha
    exact Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.bip a b) (mem_supp.mpr h)).1 rfl
  · intro b hb
    have hdb := (mem_deadB_iff k f₀ b).mp hb
    exact Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.rightToSink b) (mem_supp.mpr h)).1 rfl
  · intro b hb a
    have hdb := (mem_deadB_iff k f₀ b).mp hb
    exact Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.bip a b) (mem_supp.mpr h)).2 rfl

theorem deadClosedInv_init (c : Fin r × Fin n → ℝ) (k : ℕ) (f₀ : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) :
    DeadClosedInv c k f₀ f₀ π (deadA k f₀) (deadB k f₀) :=
  ⟨fun _ ha hna => absurd ha hna, fun _ hb hnb => absurd hb hnb⟩

/-- Validity of an `AliveStep` relative to current `(f, unusedDeadA, unusedDeadB)`. -/
@[expose] def AliveStep.Valid (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f₀ f : IntPseudoflow r n) (π : NetVertex r n → ℝ)
    (unusedDeadA : Finset (Fin r)) (unusedDeadB : Finset (Fin n)) : AliveStep r n → Prop
  | .direct e => IsStrictAdmissibleResArc c f π e ∧
      e.src ∈ aliveVerts k f₀ ∧ e.dst ∈ aliveVerts k f₀
  | .deadLeft a b => a ∈ unusedDeadA ∧ b ∈ aliveB k f₀ ∧
      c (a, b) - (π .source - θ) + π (.right b) < 0
  | .deadRight a b => a ∈ aliveA k f₀ ∧ b ∈ unusedDeadB ∧
      c (a, b) - π (.left a) + (π .sink + θ) < 0
  | .deadBoth a b => a ∈ unusedDeadA ∧ b ∈ unusedDeadB ∧
      c (a, b) - (π .source - θ) + (π .sink + θ) < 0

theorem AliveStep.Valid.src_dst_alive {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)} {st : AliveStep r n}
    (hv : st.Valid c k θ f₀ f π uA uB) :
    st.src ∈ aliveVerts k f₀ ∧ st.dst ∈ aliveVerts k f₀ := by
  cases st with
  | direct e => exact ⟨hv.2.1, hv.2.2⟩
  | deadLeft a b =>
    exact ⟨(mem_aliveVerts_iff k f₀ _).mpr (isAlive_source k f₀),
      (mem_aliveVerts_iff k f₀ _).mpr ((mem_aliveB_iff k f₀ b).mp hv.2.1)⟩
  | deadRight a b =>
    exact ⟨(mem_aliveVerts_iff k f₀ _).mpr ((mem_aliveA_iff k f₀ a).mp hv.1),
      (mem_aliveVerts_iff k f₀ _).mpr (isAlive_sink k f₀)⟩
  | deadBoth a b =>
    exact ⟨(mem_aliveVerts_iff k f₀ _).mpr (isAlive_source k f₀),
      (mem_aliveVerts_iff k f₀ _).mpr (isAlive_sink k f₀)⟩

theorem AliveStep.Valid.arcs_strict {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)}
    (hu : DeadUnusedInv k θ f₀ f π uA uB) {st : AliveStep r n}
    (hv : st.Valid c k θ f₀ f π uA uB) :
    ∀ e ∈ st.arcs, IsStrictAdmissibleResArc c f π e := by
  cases st with
  | direct e =>
    intro e' he'; simp only [AliveStep.arcs, List.mem_singleton] at he'; subst he'; exact hv.1
  | deadLeft a b =>
    intro e' he'
    simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · refine ⟨by simp [ResArc.inResidual_eq_ite, hu.idleSrcA a hv.1], ?_⟩
      simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_srcToLeft, hu.potA a hv.1]
      linarith
    · refine ⟨by simp [ResArc.inResidual_eq_ite, hu.idleBipA a hv.1 b], ?_⟩
      simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
        hu.potA a hv.1] using hv.2.2
  | deadRight a b =>
    intro e' he'
    simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · refine ⟨by simp [ResArc.inResidual_eq_ite, hu.idleBipB b hv.2.1 a], ?_⟩
      simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
        hu.potB b hv.2.1] using hv.2.2
    · refine ⟨by simp [ResArc.inResidual_eq_ite, hu.idleSnkB b hv.2.1], ?_⟩
      simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_rightToSink, hu.potB b hv.2.1]
      linarith
  | deadBoth a b =>
    intro e' he'
    simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · refine ⟨by simp [ResArc.inResidual_eq_ite, hu.idleSrcA a hv.1], ?_⟩
      simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_srcToLeft, hu.potA a hv.1]
      linarith
    · refine ⟨by simp [ResArc.inResidual_eq_ite, hu.idleBipA a hv.1 b], ?_⟩
      simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
        hu.potA a hv.1, hu.potB b hv.2.1] using hv.2.2
    · refine ⟨by simp [ResArc.inResidual_eq_ite, hu.idleSnkB b hv.2.1], ?_⟩
      simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_rightToSink, hu.potB b hv.2.1]
      linarith

/-- **Reachability Decomposition Lemma**: if `u, v ∈ aliveVerts k f₀` with `u ≠ v` and
`StrictAdmissibleReach c f π u v`, then under `DeadUnusedInv` and `DeadClosedInv` there exists a
valid `AliveStep` leaving `u` whose alive destination still strictly reaches `v`. -/
theorem exists_strict_step_of_reach {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)}
    (hu : DeadUnusedInv k θ f₀ f π uA uB)
    (hcl : DeadClosedInv c k f₀ f π uA uB)
    {u v : NetVertex r n} (huA : u ∈ aliveVerts k f₀) (hvA : v ∈ aliveVerts k f₀) (hne : u ≠ v)
    (hreach : StrictAdmissibleReach c f π u v) :
    ∃ step : AliveStep r n, step.src = u ∧ step.Valid c k θ f₀ f π uA uB ∧
      StrictAdmissibleReach c f π step.dst v := by
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨y, hstep, hyz⟩
  · exact absurd rfl hne
  · rcases hstep with ⟨e, he_str, he_src, he_dst⟩
    by_cases hyA : y ∈ aliveVerts k f₀
    · exact ⟨.direct e, he_src, ⟨he_str, he_src.symm ▸ huA, he_dst.symm ▸ hyA⟩,
        by rw [AliveStep.dst, he_dst]; exact hyz⟩
    · have hyd : IsDead k f₀ y := by
        simpa [mem_aliveVerts_iff, isAlive_iff] using hyA
      cases y with
      | source => exact absurd hyd (isAlive_source k f₀)
      | sink => exact absurd hyd (isAlive_sink k f₀)
      | left a =>
        have ha_dead : a ∈ deadA k f₀ := (mem_deadA_iff k f₀ a).mpr hyd
        have ha_u : a ∈ uA := by
          by_contra hnot
          exact hcl.noInA a ha_dead hnot e he_str he_dst
        -- Only incoming residual arc to `a ∈ uA` is `⟨.srcToLeft a, true⟩` (since all incident
        -- arcs are unsaturated in `f`).
        have hx_src : u = .source := by
          rcases e with ⟨arc, fwd⟩
          cases fwd
          · exfalso
            cases arc with
            | srcToLeft a' => simp [ResArc.dst_eq_ite] at he_dst
            | rightToSink _ => simp [ResArc.dst_eq_ite] at he_dst
            | bip a' b =>
              have ha' : a' = a := by simpa [ResArc.dst_eq_ite] using he_dst
              subst ha'
              have hf1 : f (.bip a' b) = true := by simpa [ResArc.inResidual_eq_ite] using he_str.1
              rw [hu.idleBipA a' ha_u b] at hf1; cases hf1
          · cases arc with
            | srcToLeft _ => simpa [ResArc.src_eq_ite] using he_src.symm
            | bip _ _ => simp [ResArc.dst_eq_ite] at he_dst
            | rightToSink _ => simp [ResArc.dst_eq_ite] at he_dst
        -- Since `v ∈ aliveVerts k f₀` and `.left a ∉ aliveVerts k f₀`, take the next step from `a`
        rcases Relation.ReflTransGen.cases_head hyz with hEq | ⟨z, hstep2, hzv⟩
        · exact absurd (hEq ▸ hvA) hyA
        · rcases hstep2 with ⟨e₂, he2_str, he2_src, he2_dst⟩
          -- Only outgoing residual arcs from `a ∈ uA` are `⟨.bip a b, true⟩`
          obtain ⟨b, hb_eq, hz_eq⟩ : ∃ b : Fin n, e₂ = ⟨.bip a b, true⟩ ∧ z = .right b := by
            rcases e₂ with ⟨arc2, fwd2⟩
            cases fwd2
            · exfalso
              cases arc2 with
              | srcToLeft a' =>
                have ha' : a' = a := by simpa [ResArc.src_eq_ite] using he2_src
                subst ha'
                have hf1 : f (.srcToLeft a') = true := by
                  simpa [ResArc.inResidual_eq_ite] using he2_str.1
                rw [hu.idleSrcA a' ha_u] at hf1; cases hf1
              | bip _ _ => simp [ResArc.src_eq_ite] at he2_src
              | rightToSink _ => simp [ResArc.src_eq_ite] at he2_src
            · cases arc2 with
              | bip a' b =>
                have ha' : a' = a := by simpa [ResArc.src_eq_ite] using he2_src
                subst ha'
                exact ⟨b, rfl, by simpa [ResArc.dst_eq_ite] using he2_dst.symm⟩
              | srcToLeft _ => simp [ResArc.src_eq_ite] at he2_src
              | rightToSink _ => simp [ResArc.src_eq_ite] at he2_src
          subst hb_eq; subst hz_eq
          by_cases hbA : b ∈ aliveB k f₀
          · refine ⟨.deadLeft a b, hx_src.symm, ⟨ha_u, hbA, ?_⟩, hzv⟩
            simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
              hu.potA a ha_u] using he2_str.2
          · have hb_dead : b ∈ deadB k f₀ :=
              (mem_deadB_iff k f₀ b).mpr (by simpa [mem_aliveB_iff, isAlive_iff] using hbA)
            have hb_notAl : NetVertex.right (r := r) b ∉ aliveVerts k f₀ := by
              simpa [mem_aliveVerts_iff, ← mem_aliveB_iff] using hbA
            rcases Relation.ReflTransGen.cases_head hzv with hEq | ⟨z3, hstep3, hz3v⟩
            · exact absurd (hEq ▸ hvA) hb_notAl
            · rcases hstep3 with ⟨e₃, he3_str, he3_src, he3_dst⟩
              have hb_u : b ∈ uB := by
                by_contra hnot
                exact hcl.noOutB b hb_dead hnot e₃ he3_str he3_src
              have hz3_snk : z3 = .sink := by
                rcases e₃ with ⟨arc3, fwd3⟩
                cases fwd3
                · exfalso
                  cases arc3 with
                  | bip a' b' =>
                    have hb' : b' = b := by simpa [ResArc.src_eq_ite] using he3_src
                    subst hb'
                    have hf1 : f (.bip a' b') = true := by
                      simpa [ResArc.inResidual_eq_ite] using he3_str.1
                    rw [hu.idleBipB b' hb_u a'] at hf1; cases hf1
                  | srcToLeft _ => simp [ResArc.src_eq_ite] at he3_src
                  | rightToSink _ => simp [ResArc.src_eq_ite] at he3_src
                · cases arc3 with
                  | rightToSink _ => simpa [ResArc.dst_eq_ite] using he3_dst.symm
                  | srcToLeft _ => simp [ResArc.src_eq_ite] at he3_src
                  | bip _ _ => simp [ResArc.src_eq_ite] at he3_src
              refine ⟨.deadBoth a b, hx_src.symm, ⟨ha_u, hb_u, ?_⟩,
                by rw [AliveStep.dst, ← hz3_snk]; exact hz3v⟩
              simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
                hu.potA a ha_u, hu.potB b hb_u] using he2_str.2
      | right b =>
        have hb_dead : b ∈ deadB k f₀ := (mem_deadB_iff k f₀ b).mpr hyd
        rcases Relation.ReflTransGen.cases_head hyz with hEq | ⟨z, hstep2, hzv⟩
        · exact absurd (hEq ▸ hvA) hyA
        · rcases hstep2 with ⟨e₂, he2_str, he2_src, he2_dst⟩
          have hb_u : b ∈ uB := by
            by_contra hnot
            exact hcl.noOutB b hb_dead hnot e₂ he2_str he2_src
          have hz_snk : z = .sink := by
            rcases e₂ with ⟨arc2, fwd2⟩
            cases fwd2
            · exfalso
              cases arc2 with
              | bip a' b' =>
                have hb' : b' = b := by simpa [ResArc.src_eq_ite] using he2_src
                subst hb'
                have hf1 : f (.bip a' b') = true := by
                  simpa [ResArc.inResidual_eq_ite] using he2_str.1
                rw [hu.idleBipB b' hb_u a'] at hf1; cases hf1
              | srcToLeft _ => simp [ResArc.src_eq_ite] at he2_src
              | rightToSink _ => simp [ResArc.src_eq_ite] at he2_src
            · cases arc2 with
              | rightToSink _ => simpa [ResArc.dst_eq_ite] using he2_dst.symm
              | srcToLeft _ => simp [ResArc.src_eq_ite] at he2_src
              | bip _ _ => simp [ResArc.src_eq_ite] at he2_src
          -- Only incoming residual arc to `b ∈ uB` is `⟨.bip a b, true⟩`
          obtain ⟨a, ha_eq, hx_eq⟩ : ∃ a : Fin r, e = ⟨.bip a b, true⟩ ∧ u = .left a := by
            rcases e with ⟨arc, fwd⟩
            cases fwd
            · exfalso
              cases arc with
              | rightToSink b' =>
                have hb' : b' = b := by simpa [ResArc.dst_eq_ite] using he_dst
                subst hb'
                have hf1 : f (.rightToSink b') = true := by
                  simpa [ResArc.inResidual_eq_ite] using he_str.1
                rw [hu.idleSnkB b' hb_u] at hf1; cases hf1
              | srcToLeft _ => simp [ResArc.dst_eq_ite] at he_dst
              | bip _ _ => simp [ResArc.dst_eq_ite] at he_dst
            · cases arc with
              | bip a b' =>
                have hb' : b' = b := by simpa [ResArc.dst_eq_ite] using he_dst
                subst hb'
                exact ⟨a, rfl, by simpa [ResArc.src_eq_ite] using he_src.symm⟩
              | srcToLeft _ => simp [ResArc.dst_eq_ite] at he_dst
              | rightToSink _ => simp [ResArc.dst_eq_ite] at he_dst
          subst ha_eq; subst hx_eq
          have haA : a ∈ aliveA k f₀ :=
            (mem_aliveA_iff k f₀ a).mpr ((mem_aliveVerts_iff k f₀ _).mp huA)
          refine ⟨.deadRight a b, rfl, ⟨haA, hb_u, ?_⟩,
            by rw [AliveStep.dst, ← hz_snk]; exact hzv⟩
          simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
            hu.potB b hb_u] using he_str.2

/-! ### Step-Chain Disjointness & Dead-Vertex Saturation -/

/-- A list of `AliveStep`s forms a valid simple alive chain from `u` to `w` (distinct alive
sources, valid steps). -/
@[expose] def IsStepChain (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f₀ f : IntPseudoflow r n) (π : NetVertex r n → ℝ)
    (uA : Finset (Fin r)) (uB : Finset (Fin n)) :
    List (AliveStep r n) → NetVertex r n → NetVertex r n → Prop
  | [], u, w => u = w
  | st :: rest, u, w =>
      st.src = u ∧ st.Valid c k θ f₀ f π uA uB ∧ IsStepChain c k θ f₀ f π uA uB rest st.dst w

@[simp] theorem isStepChain_nil (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f₀ f : IntPseudoflow r n) (π : NetVertex r n → ℝ)
    (uA : Finset (Fin r)) (uB : Finset (Fin n)) (u w : NetVertex r n) :
    IsStepChain c k θ f₀ f π uA uB [] u w ↔ u = w := Iff.rfl

theorem isStepChain_cons (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f₀ f : IntPseudoflow r n) (π : NetVertex r n → ℝ)
    (uA : Finset (Fin r)) (uB : Finset (Fin n)) (st : AliveStep r n)
    (rest : List (AliveStep r n)) (u w : NetVertex r n) :
    IsStepChain c k θ f₀ f π uA uB (st :: rest) u w ↔
      st.src = u ∧ st.Valid c k θ f₀ f π uA uB ∧ IsStepChain c k θ f₀ f π uA uB rest st.dst w :=
  Iff.rfl

theorem isStepChain_arcs_trail {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)} :
    ∀ (steps : List (AliveStep r n)) (u w : NetVertex r n),
      IsStepChain c k θ f₀ f π uA uB steps u w →
      IsResTrail (steps.flatMap AliveStep.arcs) u w
  | [], _, _, h => by simpa [IsStepChain, IsResTrail] using h
  | st :: rest, u, w, ⟨hsrc, _, hrest⟩ => by
    simp only [List.flatMap_cons]
    exact isResTrail_append (hsrc ▸ st.isResTrail) (isStepChain_arcs_trail rest st.dst w hrest)

theorem isStepChain_arcs_strict {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)}
    (hu : DeadUnusedInv k θ f₀ f π uA uB) :
    ∀ (steps : List (AliveStep r n)) (u w : NetVertex r n),
      IsStepChain c k θ f₀ f π uA uB steps u w →
      ∀ e ∈ steps.flatMap AliveStep.arcs, IsStrictAdmissibleResArc c f π e
  | [], _, _, _, _, he => by cases he
  | st :: rest, _, _, ⟨_, hval, hrest⟩, e, he => by
    simp only [List.flatMap_cons, List.mem_append] at he
    rcases he with h1 | h2
    · exact hval.arcs_strict hθ hu e h1
    · exact isStepChain_arcs_strict hθ hu rest _ _ hrest e h2

theorem IsStepChain.valid_of_mem {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)} :
    ∀ {steps : List (AliveStep r n)} {u w : NetVertex r n},
      IsStepChain c k θ f₀ f π uA uB steps u w →
      ∀ s ∈ steps, s.Valid c k θ f₀ f π uA uB
  | [], _, _, _, _, h => by cases h
  | _ :: _, _, _, ⟨_, hval, hrest⟩, _, hs => by
    rcases List.mem_cons.mp hs with rfl | hm
    · exact hval
    · exact IsStepChain.valid_of_mem hrest _ hm

/-- Every expanded arc of a simple step chain (distinct `AliveStep.src` and distinct
`AliveStep.dst`) is pairwise distinct. -/
theorem isStepChain_arcs_nodup {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)}
    (hu : DeadUnusedInv k θ f₀ f π uA uB) {steps : List (AliveStep r n)} {u w : NetVertex r n}
    (hch : IsStepChain c k θ f₀ f π uA uB steps u w)
    (hsrc_nd : (steps.map AliveStep.src).Nodup)
    (hdst_nd : (steps.map AliveStep.dst).Nodup) :
    (steps.flatMap AliveStep.arcs).Nodup := by
  have hsingle_nd : ∀ st : AliveStep r n, st.arcs.Nodup := fun st => by
    cases st <;> simp [AliveStep.arcs]
  have hdisj : ∀ (s₁ s₂ : AliveStep r n),
      s₁.Valid c k θ f₀ f π uA uB → s₂.Valid c k θ f₀ f π uA uB →
      s₁.src ≠ s₂.src → s₁.dst ≠ s₂.dst →
      ∀ e ∈ s₁.arcs, e ∉ s₂.arcs := by
    intro s₁ s₂ hv₁ hv₂ hs hd e h1 h2
    cases s₁ with
    | direct e₁ =>
      simp only [AliveStep.arcs, List.mem_singleton] at h1; subst h1
      cases s₂ with
      | direct e₂ =>
        simp only [AliveStep.arcs, List.mem_singleton] at h2; subst h2
        exact hs rfl
      | deadLeft a b =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · have hda : a ∈ deadA k f₀ := hu.subA hv₂.1
          exact ((mem_aliveVerts_iff k f₀ _).mp hv₁.2.2) ((mem_deadA_iff k f₀ a).mp hda)
        · have hda : a ∈ deadA k f₀ := hu.subA hv₂.1
          exact ((mem_aliveVerts_iff k f₀ _).mp hv₁.2.1) ((mem_deadA_iff k f₀ a).mp hda)
      | deadRight a b =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · have hdb : b ∈ deadB k f₀ := hu.subB hv₂.2.1
          exact ((mem_aliveVerts_iff k f₀ _).mp hv₁.2.2) ((mem_deadB_iff k f₀ b).mp hdb)
        · have hdb : b ∈ deadB k f₀ := hu.subB hv₂.2.1
          exact ((mem_aliveVerts_iff k f₀ _).mp hv₁.2.1) ((mem_deadB_iff k f₀ b).mp hdb)
      | deadBoth a b =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · have hda : a ∈ deadA k f₀ := hu.subA hv₂.1
          exact ((mem_aliveVerts_iff k f₀ _).mp hv₁.2.2) ((mem_deadA_iff k f₀ a).mp hda)
        · have hda : a ∈ deadA k f₀ := hu.subA hv₂.1
          exact ((mem_aliveVerts_iff k f₀ _).mp hv₁.2.1) ((mem_deadA_iff k f₀ a).mp hda)
        · have hdb : b ∈ deadB k f₀ := hu.subB hv₂.2.1
          exact ((mem_aliveVerts_iff k f₀ _).mp hv₁.2.1) ((mem_deadB_iff k f₀ b).mp hdb)
    | deadLeft a₁ b₁ =>
      simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at h1
      cases s₂ with
      | direct e₂ =>
        simp only [AliveStep.arcs, List.mem_singleton] at h2; subst h2
        have hda : a₁ ∈ deadA k f₀ := hu.subA hv₁.1
        rcases h1 with rfl | rfl
        · exact ((mem_aliveVerts_iff k f₀ _).mp hv₂.2.2) ((mem_deadA_iff k f₀ a₁).mp hda)
        · exact ((mem_aliveVerts_iff k f₀ _).mp hv₂.2.1) ((mem_deadA_iff k f₀ a₁).mp hda)
      | deadLeft _ _ => exact hs rfl
      | deadBoth _ _ => exact hs rfl
      | deadRight a₂ b₂ =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h1 with rfl | rfl <;> rcases h2 with hEq | hEq
        · cases hEq
        · cases hEq
        · have hda : a₁ ∈ deadA k f₀ := hu.subA hv₁.1
          have ha_eq : a₁ = a₂ := by cases hEq; rfl
          subst ha_eq
          exact ((mem_aliveA_iff k f₀ a₁).mp hv₂.1) ((mem_deadA_iff k f₀ a₁).mp hda)
        · cases hEq
    | deadRight a₁ b₁ =>
      simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at h1
      cases s₂ with
      | direct e₂ =>
        simp only [AliveStep.arcs, List.mem_singleton] at h2; subst h2
        have hdb : b₁ ∈ deadB k f₀ := hu.subB hv₁.2.1
        rcases h1 with rfl | rfl
        · exact ((mem_aliveVerts_iff k f₀ _).mp hv₂.2.2) ((mem_deadB_iff k f₀ b₁).mp hdb)
        · exact ((mem_aliveVerts_iff k f₀ _).mp hv₂.2.1) ((mem_deadB_iff k f₀ b₁).mp hdb)
      | deadRight _ _ => exact hd rfl
      | deadBoth _ _ => exact hd rfl
      | deadLeft a₂ b₂ =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h1 with rfl | rfl <;> rcases h2 with hEq | hEq
        · cases hEq
        · have hda : a₂ ∈ deadA k f₀ := hu.subA hv₂.1
          have ha_eq : a₁ = a₂ := by cases hEq; rfl
          subst ha_eq
          exact ((mem_aliveA_iff k f₀ a₁).mp hv₁.1) ((mem_deadA_iff k f₀ a₁).mp hda)
        · cases hEq
        · cases hEq
    | deadBoth a₁ b₁ =>
      simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at h1
      cases s₂ with
      | direct e₂ =>
        simp only [AliveStep.arcs, List.mem_singleton] at h2; subst h2
        rcases h1 with rfl | rfl | rfl
        · exact ((mem_aliveVerts_iff k f₀ _).mp hv₂.2.2)
            ((mem_deadA_iff k f₀ a₁).mp (hu.subA hv₁.1))
        · exact ((mem_aliveVerts_iff k f₀ _).mp hv₂.2.1)
            ((mem_deadA_iff k f₀ a₁).mp (hu.subA hv₁.1))
        · exact ((mem_aliveVerts_iff k f₀ _).mp hv₂.2.1)
            ((mem_deadB_iff k f₀ b₁).mp (hu.subB hv₁.2.1))
      | deadLeft _ _ => exact hs rfl
      | deadRight _ _ => exact hd rfl
      | deadBoth _ _ => exact hs rfl
  -- Proved by induction on `steps` using `hsingle_nd` and `hdisj`
  have hvalid_all : ∀ s ∈ steps, s.Valid c k θ f₀ f π uA uB := by
    clear hsrc_nd hdst_nd
    induction steps generalizing u with
    | nil => intro _ h; cases h
    | cons st rest ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hm
      · exact hch.2.1
      · exact ih hch.2.2 s hm
  clear hch
  induction steps with
  | nil => simp
  | cons st rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hsrc_nd hdst_nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hsingle_nd st,
      ih hsrc_nd.2 hdst_nd.2 (fun s hs => hvalid_all s (List.mem_cons_of_mem st hs)),
      fun e he1 e' he2 hEq => ?_⟩
    subst hEq
    obtain ⟨s₂, hs₂, he2'⟩ := List.mem_flatMap.mp he2
    exact hdisj st s₂ (hvalid_all st List.mem_cons_self)
      (hvalid_all s₂ (List.mem_cons_of_mem st hs₂))
      (fun h => hsrc_nd.1 ⟨s₂, hs₂, h.symm⟩) (fun h => hdst_nd.1 ⟨s₂, hs₂, h.symm⟩) e he1 he2'

/-- Set of `deadA` vertices consumed by a list of `AliveStep`s. -/
@[expose] def usedDeadAOf (steps : List (AliveStep r n)) : Finset (Fin r) :=
  (steps.filterMap AliveStep.deadAOpt).toFinset

theorem usedDeadAOf_eq (steps : List (AliveStep r n)) :
    usedDeadAOf steps = (steps.filterMap AliveStep.deadAOpt).toFinset := rfl

/-- Set of `deadB` vertices consumed by a list of `AliveStep`s. -/
@[expose] def usedDeadBOf (steps : List (AliveStep r n)) : Finset (Fin n) :=
  (steps.filterMap AliveStep.deadBOpt).toFinset

theorem usedDeadBOf_eq (steps : List (AliveStep r n)) :
    usedDeadBOf steps = (steps.filterMap AliveStep.deadBOpt).toFinset := rfl

/-- Flipping a simple valid step chain preserves `DeadUnusedInv` and `DeadClosedInv` after
removing `usedDeadAOf steps` from `uA` and `usedDeadBOf steps` from `uB`. -/
theorem dead_invs_flipArcs_chain {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {f₀ : IntPseudoflow r n} {π : NetVertex r n → ℝ} {g : ResPseudoflow r n}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)}
    (hg : IsStrictAdmissibleResFlow c f₀ π g)
    (hu : DeadUnusedInv k θ f₀ (augmentFlow f₀ g) π uA uB)
    (hcl : DeadClosedInv c k f₀ (augmentFlow f₀ g) π uA uB)
    {steps : List (AliveStep r n)} {u w : NetVertex r n}
    (hch : IsStepChain c k θ f₀ (augmentFlow f₀ g) π uA uB steps u w)
    (hsrc_nd : (steps.map AliveStep.src).Nodup)
    (hdst_nd : (steps.map AliveStep.dst).Nodup) :
    let es := steps.flatMap AliveStep.arcs
    let f' := flipArcs (augmentFlow f₀ g) es
    DeadUnusedInv k θ f₀ f' π (uA \ usedDeadAOf steps) (uB \ usedDeadBOf steps) ∧
    DeadClosedInv c k f₀ f' π (uA \ usedDeadAOf steps) (uB \ usedDeadBOf steps) := by
  dsimp only
  set f := augmentFlow f₀ g
  set es := steps.flatMap AliveStep.arcs
  set f' := flipArcs f es
  have hstr : ∀ e ∈ es, IsStrictAdmissibleResArc c f π e :=
    isStepChain_arcs_strict hθ hu steps u w hch
  have htr : IsResTrail es u w := isStepChain_arcs_trail steps u w hch
  have hnd_e : es.Nodup := isStepChain_arcs_nodup hu hch hsrc_nd hdst_nd
  have hnd_a : (es.map ResArc.arc).Nodup :=
    arc_nodup_of_strict_nodup hnd_e (fun e he => (hstr e he).2)
  obtain ⟨_, _, _, hshr, _, hoth, hset⟩ := flipArcs_trail_props (k := k) es g u w hg hnd_a hstr htr
  have hval_all : ∀ s ∈ steps, s.Valid c k θ f₀ f π uA uB := IsStepChain.valid_of_mem hch
  -- No arc in `es` touches any vertex in `uA \ usedDeadAOf steps` or `uB \ usedDeadBOf steps`
  have hno_touchA : ∀ a ∈ uA \ usedDeadAOf steps,
      NetArc.srcToLeft a ∉ es.map ResArc.arc ∧ ∀ b, NetArc.bip a b ∉ es.map ResArc.arc := by
    intro a ha
    obtain ⟨ha_u, ha_nu⟩ := Finset.mem_sdiff.mp ha
    have ha_dead : a ∈ deadA k f₀ := hu.subA ha_u
    have hnot_in : ∀ s ∈ steps, s.deadAOpt ≠ some a := fun s hs hEq =>
      ha_nu (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨s, hs, hEq⟩))
    refine ⟨?_, fun b => ?_⟩
    · intro hm
      obtain ⟨e, he, hae⟩ := List.mem_map.mp hm
      obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
      have hvs := hval_all s hs
      cases s with
      | direct e₀ =>
        simp only [AliveStep.arcs, List.mem_singleton] at hes; rcases hes with rfl
        rcases e with ⟨arc0, fwd0⟩; dsimp only at hae; rcases hae with rfl
        cases fwd0
        · exact ((mem_aliveVerts_iff k f₀ _).mp hvs.2.1) ((mem_deadA_iff k f₀ a).mp ha_dead)
        · exact ((mem_aliveVerts_iff k f₀ _).mp hvs.2.2) ((mem_deadA_iff k f₀ a).mp ha_dead)
      | deadLeft a' b' =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl
        · have : a' = a := by cases hae; rfl
          exact hnot_in _ hs (by simp [AliveStep.deadAOpt, this])
        · cases hae
      | deadRight _ _ =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl <;> cases hae
      | deadBoth a' b' =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl | rfl
        · have : a' = a := by cases hae; rfl
          exact hnot_in _ hs (by simp [AliveStep.deadAOpt, this])
        · cases hae
        · cases hae
    · intro hm
      obtain ⟨e, he, hae⟩ := List.mem_map.mp hm
      obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
      have hvs := hval_all s hs
      cases s with
      | direct e₀ =>
        simp only [AliveStep.arcs, List.mem_singleton] at hes; rcases hes with rfl
        rcases e with ⟨arc0, fwd0⟩; dsimp only at hae; rcases hae with rfl
        cases fwd0
        · exact ((mem_aliveVerts_iff k f₀ _).mp hvs.2.2) ((mem_deadA_iff k f₀ a).mp ha_dead)
        · exact ((mem_aliveVerts_iff k f₀ _).mp hvs.2.1) ((mem_deadA_iff k f₀ a).mp ha_dead)
      | deadLeft a' b' =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl
        · cases hae
        · have : a' = a := by cases hae; rfl
          exact hnot_in _ hs (by simp [AliveStep.deadAOpt, this])
      | deadRight a' b' =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl
        · have : a' = a := by cases hae; rfl
          subst this
          exact ((mem_aliveA_iff k f₀ a').mp hvs.1) ((mem_deadA_iff k f₀ a').mp ha_dead)
        · cases hae
      | deadBoth a' b' =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl | rfl
        · cases hae
        · have : a' = a := by cases hae; rfl
          exact hnot_in _ hs (by simp [AliveStep.deadAOpt, this])
        · cases hae
  have hno_touchB : ∀ b ∈ uB \ usedDeadBOf steps,
      NetArc.rightToSink b ∉ es.map ResArc.arc ∧ ∀ a, NetArc.bip a b ∉ es.map ResArc.arc := by
    intro b hb
    obtain ⟨hb_u, hb_nu⟩ := Finset.mem_sdiff.mp hb
    have hb_dead : b ∈ deadB k f₀ := hu.subB hb_u
    have hnot_in : ∀ s ∈ steps, s.deadBOpt ≠ some b := fun s hs hEq =>
      hb_nu (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨s, hs, hEq⟩))
    refine ⟨?_, fun a => ?_⟩
    · intro hm
      obtain ⟨e, he, hae⟩ := List.mem_map.mp hm
      obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
      have hvs := hval_all s hs
      cases s with
      | direct e₀ =>
        simp only [AliveStep.arcs, List.mem_singleton] at hes; rcases hes with rfl
        rcases e with ⟨arc0, fwd0⟩; dsimp only at hae; rcases hae with rfl
        cases fwd0
        · exact ((mem_aliveVerts_iff k f₀ _).mp hvs.2.2) ((mem_deadB_iff k f₀ b).mp hb_dead)
        · exact ((mem_aliveVerts_iff k f₀ _).mp hvs.2.1) ((mem_deadB_iff k f₀ b).mp hb_dead)
      | deadLeft _ _ =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl <;> cases hae
      | deadRight a' b' =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl
        · cases hae
        · have : b' = b := by cases hae; rfl
          exact hnot_in _ hs (by simp [AliveStep.deadBOpt, this])
      | deadBoth a' b' =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl | rfl
        · cases hae
        · cases hae
        · have : b' = b := by cases hae; rfl
          exact hnot_in _ hs (by simp [AliveStep.deadBOpt, this])
    · intro hm
      obtain ⟨e, he, hae⟩ := List.mem_map.mp hm
      obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
      have hvs := hval_all s hs
      cases s with
      | direct e₀ =>
        simp only [AliveStep.arcs, List.mem_singleton] at hes; rcases hes with rfl
        rcases e with ⟨arc0, fwd0⟩; dsimp only at hae; rcases hae with rfl
        cases fwd0
        · exact ((mem_aliveVerts_iff k f₀ _).mp hvs.2.1) ((mem_deadB_iff k f₀ b).mp hb_dead)
        · exact ((mem_aliveVerts_iff k f₀ _).mp hvs.2.2) ((mem_deadB_iff k f₀ b).mp hb_dead)
      | deadLeft a' b' =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl
        · cases hae
        · have : b' = b := by cases hae; rfl
          subst this
          exact ((mem_aliveB_iff k f₀ b').mp hvs.2.1) ((mem_deadB_iff k f₀ b').mp hb_dead)
      | deadRight a' b' =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl
        · have : b' = b := by cases hae; rfl
          exact hnot_in _ hs (by simp [AliveStep.deadBOpt, this])
        · cases hae
      | deadBoth a' b' =>
        simp only [AliveStep.arcs, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl | rfl
        · cases hae
        · have : b' = b := by cases hae; rfl
          exact hnot_in _ hs (by simp [AliveStep.deadBOpt, this])
        · cases hae
  refine ⟨⟨Finset.sdiff_subset.trans hu.subA, Finset.sdiff_subset.trans hu.subB, ?_, ?_,
      fun a ha => hu.potA a (Finset.mem_sdiff.mp ha).1, ?_, ?_,
      fun b hb => hu.potB b (Finset.mem_sdiff.mp hb).1⟩, ⟨?_, ?_⟩⟩
  · intro a ha
    exact (hoth _ (hno_touchA a ha).1).trans (hu.idleSrcA a (Finset.mem_sdiff.mp ha).1)
  · intro a ha b
    exact (hoth _ ((hno_touchA a ha).2 b)).trans (hu.idleBipA a (Finset.mem_sdiff.mp ha).1 b)
  · intro b hb
    exact (hoth _ (hno_touchB b hb).1).trans (hu.idleSnkB b (Finset.mem_sdiff.mp hb).1)
  · intro b hb a
    exact (hoth _ ((hno_touchB b hb).2 a)).trans (hu.idleBipB b (Finset.mem_sdiff.mp hb).1 a)
  · -- `DeadClosedInv.noInA`: every newly consumed `a` has `f'(.srcToLeft a) = true`
    -- and every `e ∈ N_{f'}` strictly admissible was already strictly admissible in `f`!
    intro a ha_dead ha_nu e he_str he_dst
    by_cases ha_old : a ∈ uA
    · have ha_used : a ∈ usedDeadAOf steps := by
        by_contra hnot; exact ha_nu (Finset.mem_sdiff.mpr ⟨ha_old, hnot⟩)
      obtain ⟨s, hs, hopt⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ha_used)
      have hsrc_mem : (⟨.srcToLeft a, true⟩ : ResArc r n) ∈ es := by
        refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
        cases s with
        | direct _ => simp [AliveStep.deadAOpt] at hopt
        | deadRight _ _ => simp [AliveStep.deadAOpt] at hopt
        | deadLeft a' b' =>
          have : a' = a := Option.some.inj hopt; subst this; simp [AliveStep.arcs]
        | deadBoth a' b' =>
          have : a' = a := Option.some.inj hopt; subst this; simp [AliveStep.arcs]
      have hsrc_true : f' (.srcToLeft a) = true := hset ⟨.srcToLeft a, true⟩ hsrc_mem
      have he_old : IsStrictAdmissibleResArc c f π e := hshr e he_str
      rcases e with ⟨arc, fwd⟩
      cases fwd
      · cases arc with
        | srcToLeft _ => simp [ResArc.dst_eq_ite] at he_dst
        | rightToSink _ => simp [ResArc.dst_eq_ite] at he_dst
        | bip a' b =>
          have ha' : a' = a := by simpa [ResArc.dst_eq_ite] using he_dst
          subst ha'
          have hf1 : f (.bip a' b) = true := by simpa [ResArc.inResidual_eq_ite] using he_old.1
          rw [hu.idleBipA a' ha_old b] at hf1; cases hf1
      · cases arc with
        | srcToLeft a' =>
          have ha' : a' = a := by simpa [ResArc.dst_eq_ite] using he_dst
          subst ha'
          have hf'0 : f' (.srcToLeft a') = false := by
            simpa [ResArc.inResidual_eq_ite] using he_str.1
          rw [hsrc_true] at hf'0; cases hf'0
        | bip _ _ => simp [ResArc.dst_eq_ite] at he_dst
        | rightToSink _ => simp [ResArc.dst_eq_ite] at he_dst
    · exact hcl.noInA a ha_dead ha_old e (hshr e he_str) he_dst
  · -- `DeadClosedInv.noOutB`
    intro b hb_dead hb_nu e he_str he_src
    by_cases hb_old : b ∈ uB
    · have hb_used : b ∈ usedDeadBOf steps := by
        by_contra hnot; exact hb_nu (Finset.mem_sdiff.mpr ⟨hb_old, hnot⟩)
      obtain ⟨s, hs, hopt⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hb_used)
      have hsnk_mem : (⟨.rightToSink b, true⟩ : ResArc r n) ∈ es := by
        refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
        cases s with
        | direct _ => simp [AliveStep.deadBOpt] at hopt
        | deadLeft _ _ => simp [AliveStep.deadBOpt] at hopt
        | deadRight a' b' =>
          have : b' = b := Option.some.inj hopt; subst this; simp [AliveStep.arcs]
        | deadBoth a' b' =>
          have : b' = b := Option.some.inj hopt; subst this; simp [AliveStep.arcs]
      have hsnk_true : f' (.rightToSink b) = true := hset ⟨.rightToSink b, true⟩ hsnk_mem
      have he_old : IsStrictAdmissibleResArc c f π e := hshr e he_str
      rcases e with ⟨arc, fwd⟩
      cases fwd
      · cases arc with
        | bip a b' =>
          have hb' : b' = b := by simpa [ResArc.src_eq_ite] using he_src
          subst hb'
          have hf1 : f (.bip a b') = true := by simpa [ResArc.inResidual_eq_ite] using he_old.1
          rw [hu.idleBipB b' hb_old a] at hf1; cases hf1
        | srcToLeft _ => simp [ResArc.src_eq_ite] at he_src
        | rightToSink _ => simp [ResArc.src_eq_ite] at he_src
      · cases arc with
        | rightToSink b' =>
          have hb' : b' = b := by simpa [ResArc.src_eq_ite] using he_src
          subst hb'
          have hf'0 : f' (.rightToSink b') = false := by
            simpa [ResArc.inResidual_eq_ite] using he_str.1
          rw [hsnk_true] at hf'0; cases hf'0
        | srcToLeft _ => simp [ResArc.src_eq_ite] at he_src
        | bip _ _ => simp [ResArc.src_eq_ite] at he_src
    · exact hcl.noOutB b hb_dead hb_old e (hshr e he_str) he_src

/-- Blocking-set invariant: no vertex in `blocked` can reach any deficit vertex via strictly
admissible arcs. -/
@[expose] def BlockInv (c : Fin r × Fin n → ℝ) (k : ℕ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (blocked : Finset (NetVertex r n)) : Prop :=
  ∀ u ∈ blocked, ∀ d : NetVertex r n, IsDeficit k f d → ¬StrictAdmissibleReach c f π u d

theorem blockInv_insert {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    {uA : Finset (Fin r)} {uB : Finset (Fin n)} {blocked : Finset (NetVertex r n)}
    (hu : DeadUnusedInv k θ f₀ f π uA uB) (hcl : DeadClosedInv c k f₀ f π uA uB)
    (hdef_sub : ∀ d, IsDeficit k f d → IsDeficit k f₀ d)
    (hblk : BlockInv c k f π blocked) {u : NetVertex r n}
    (huA : u ∈ aliveVerts k f₀) (hnd : ¬IsDeficit k f u)
    (hdeadend : ∀ step : AliveStep r n, step.src = u → step.Valid c k θ f₀ f π uA uB →
      step.dst ∈ blocked) :
    BlockInv c k f π (insert u blocked) := by
  intro v hv d hd hreach
  rcases Finset.mem_insert.mp hv with rfl | hv_old
  · have hne : v ≠ d := fun h => hnd (h ▸ hd)
    have hdA : d ∈ aliveVerts k f₀ := (mem_aliveVerts_iff k f₀ d).mpr
      (isAlive_of_isDeficit (hdef_sub d hd))
    obtain ⟨step, hsrc, hval, hreach'⟩ :=
      exists_strict_step_of_reach hu hcl huA hdA hne hreach
    exact hblk step.dst (hdeadend step hsrc hval) d hd hreach'
  · exact hblk v hv_old d hd hreach

theorem blockInv_monotone {c : Fin r × Fin n → ℝ} {k : ℕ} {f f' : IntPseudoflow r n}
    {π : NetVertex r n → ℝ} {blocked : Finset (NetVertex r n)}
    (hshr : ∀ e, IsStrictAdmissibleResArc c f' π e → IsStrictAdmissibleResArc c f π e)
    (hdef : ∀ d, IsDeficit k f' d → IsDeficit k f d)
    (hblk : BlockInv c k f π blocked) :
    BlockInv c k f' π blocked := by
  intro u hu d hd hreach
  have hmono : ∀ x, StrictAdmissibleReach c f' π u x → StrictAdmissibleReach c f π u x := by
    intro x hux
    induction hux with
    | refl => exact .refl
    | tail _ h ih =>
      rcases h with ⟨e, he, hs, hd'⟩
      exact ih.tail ⟨e, hshr e he, hs, hd'⟩
  exact hblk u hu d (hdef d hd) (hmono d hreach)

theorem no_strict_augPath_of_all_exc_blocked {c : Fin r × Fin n → ℝ} {k : ℕ}
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ} {blocked : Finset (NetVertex r n)}
    (hblk : BlockInv c k f π blocked)
    (hall : ∀ u, IsExcess k f u → u ∈ blocked) :
    ¬HasStrictAdmissibleAugPath c k f π := by
  rintro ⟨u, d, hu, hd, hreach⟩
  exact hblk u (hall u hu) d hd hreach

end

end Papers.arxiv_1903_09358
