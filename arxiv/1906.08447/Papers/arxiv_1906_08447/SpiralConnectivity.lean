module

public import Papers.arxiv_1906_08447.SpiralConstruction

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Malen, Érika Roldán, "Polyiamonds
   Attaining Extremal Topological Properties, Part II", arXiv:1906.08447,
   https://arxiv.org/abs/1906.08447. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Connectivity of Spiral Polyiamonds $Spir_k$

This module proves that the inductive spiral polyiamonds `spirPolyiamond k` ($Spir_k$) from
Section 3 of Greg Malen and Érika Roldán, *Polyiamonds Attaining Extremal Topological Properties,
Part I* (`arXiv:1906.08447`), are connected $n_k$-iamonds whose dual graphs are trees for all
$k \ge 2$.

## Main declarations
- `Papers.arxiv_1906_08447.isPolyiamond_spirPolyiamond`: connectedness of `spirPolyiamond k`
  for all $k \ge 2$.
- `Papers.arxiv_1906_08447.isNiamond_spirPolyiamond`: `spirPolyiamond k` is a `tileSeq k`-iamond
  for all $k \ge 2$.
- `Papers.arxiv_1906_08447.isTree_polyiamondGraph_spirPolyiamond`: the dual graph
  `polyiamondGraph (spirPolyiamond k)` is a tree for all $k \ge 2$.

## Source correspondence
- `main.tex`: Section , connectedness
  and tree dual-graph property of $Spir_k$ used in Lemma  and Theorem
  .

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_1906_08447

open Combinatorics.Grid

section LayerConnectivity

private lemma isPolyiamond_of_sdiff_singleton {P C : Finset TriTile} {q : TriTile}
    (hP : IsPolyiamond P) (hC : IsPolyiamond C) (hCP : C ⊆ P \ {q})
    (hnb : ∀ w ∈ triTileNeighbors q, w ∈ P → w ∈ C) :
    IsPolyiamond (P \ {q}) := by
  obtain ⟨c0, hc0⟩ := hC.nonempty
  have : Nonempty ↥(P \ {q}) := ⟨⟨c0, hCP hc0⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  let incl : polyiamondGraph C →g polyiamondGraph (P \ {q}) :=
    ⟨fun x ↦ ⟨x.1, hCP x.2⟩, fun h ↦ h⟩
  have hwalk : ∀ (n : ℕ) {a b : P} (w : (polyiamondGraph P).Walk a b), w.length ≤ n →
      ∀ (ha : a.1 ∈ P \ {q}) (hb : b.1 ∈ P \ {q}),
      (polyiamondGraph (P \ {q})).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro n
    induction n with
    | zero =>
      intro a b w hw ha hb
      cases w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons _ _ => simp at hw
    | succ m ih =>
      intro a b w hw ha hb
      cases w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons _ x _ hax w' =>
        by_cases hx : x.1 = q
        · cases w' with
          | nil => exact absurd (Finset.mem_singleton.mpr hx) (Finset.mem_sdiff.mp hb).2
          | @cons _ y _ hxy w'' =>
            have hy_ne : y.1 ≠ q := fun hy ↦ by
              have hloop : triTileGraph.Adj x.1 y.1 := hxy
              rw [hx, hy] at hloop
              exact triTileAdj_irrefl _ hloop
            have hyS : y.1 ∈ P \ {q} :=
              Finset.mem_sdiff.mpr ⟨y.2, Finset.notMem_singleton.mpr hy_ne⟩
            have haC : a.1 ∈ C := hnb a.1 (triTileGraph_adj.mp (hx ▸ hax.symm)) a.2
            have hyC : y.1 ∈ C := hnb y.1 (triTileGraph_adj.mp (hx ▸ hxy)) y.2
            have hay : (polyiamondGraph (P \ {q})).Reachable ⟨a.1, ha⟩ ⟨y.1, hyS⟩ :=
              (hC.preconnected ⟨a.1, haC⟩ ⟨y.1, hyC⟩).map incl
            have hlen : w''.length ≤ m := by
              simp only [SimpleGraph.Walk.length_cons] at hw; omega
            exact hay.trans (ih w'' hlen hyS hb)
        · have hxS : x.1 ∈ P \ {q} := Finset.mem_sdiff.mpr ⟨x.2, Finset.notMem_singleton.mpr hx⟩
          have hadj : (polyiamondGraph (P \ {q})).Adj ⟨a.1, ha⟩ ⟨x.1, hxS⟩ := hax
          have hlen : w'.length ≤ m := by
            simp only [SimpleGraph.Walk.length_cons] at hw; omega
          exact hadj.reachable.trans (ih w' hlen hxS hb)
  obtain ⟨w⟩ := hP.preconnected ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩
    ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
  exact hwalk w.length w le_rfl u.2 v.2

private lemma hexLayerTile_add_period {m r : ℕ} (hm : 1 ≤ m) :
    hexLayerTile m (r + (12 * m - 6)) = hexLayerTile m r := by
  let w := 2 * m - 1
  have hw : 0 < w := by omega
  have hper : 12 * m - 6 = w * 6 := by omega
  rw [hexLayerTile_def, hexLayerTile_def, hper, Nat.add_mul_div_left r 6 hw,
    show (r + w * 6) % (2 * m - 1) = r % (2 * m - 1) from
      by dsimp only [w]; exact Nat.add_mul_mod_self_left r (2 * m - 1) 6,
    Function.iterate_add_apply, triTileRot60_iterate_six]

private lemma hexLayerTile_arc_reachable {S : Finset TriTile} {m a b : ℕ} (hm : 1 ≤ m)
    (harc : ∀ r, a ≤ r → r ≤ b → hexLayerTile m r ∈ S) (hab : a ≤ b) :
    (polyiamondGraph S).Reachable ⟨hexLayerTile m a, harc a le_rfl hab⟩
      ⟨hexLayerTile m b, harc b hab le_rfl⟩ := by
  suffices h : ∀ d : ℕ, ∀ (harc : ∀ r, a ≤ r → r ≤ a + d → hexLayerTile m r ∈ S),
      (polyiamondGraph S).Reachable
        ⟨hexLayerTile m a, harc a le_rfl (Nat.le_add_right a d)⟩
        ⟨hexLayerTile m (a + d), harc (a + d) (Nat.le_add_right a d) le_rfl⟩ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact h d harc
  intro d
  induction d with
  | zero =>
    intro harc'
    exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    intro harc'
    have harc_n : ∀ r, a ≤ r → r ≤ a + n → hexLayerTile m r ∈ S :=
      fun r hr1 hr2 ↦ harc' r hr1 (by omega)
    have hstep : (polyiamondGraph S).Adj
        ⟨hexLayerTile m (a + n), harc' (a + n) (by omega) (by omega)⟩
        ⟨hexLayerTile m (a + (n + 1)), harc' (a + (n + 1)) (by omega) le_rfl⟩ :=
      triTileGraph_adj_hexLayerTile hm
    exact (ih harc_n).trans hstep.reachable

private lemma isPolyiamond_hexLayer_sdiff_singleton {m : ℕ} (hm : 1 ≤ m) {v : TriTile}
    (hv : v ∈ hexLayer m) : IsPolyiamond (hexLayer m \ {v}) := by
  have hv_img : v ∈ (Finset.range (12 * m - 6)).image (hexLayerTile m) :=
    (image_hexLayerTile_eq_hexLayer hm).symm ▸ hv
  obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hv_img
  have hr0_lt : r0 < 12 * m - 6 := Finset.mem_range.mp hr0
  let N := 12 * m - 6
  have hN : 6 ≤ N := by omega
  have harc : ∀ r, r0 + 1 ≤ r → r ≤ r0 + N - 1 →
      hexLayerTile m r ∈ hexLayer m \ {hexLayerTile m r0} := by
    intro r hr1 hr2
    refine Finset.mem_sdiff.mpr ⟨hexLayerTile_mem_hexLayer hm, Finset.notMem_singleton.mpr ?_⟩
    by_cases hlt : r < N
    · intro h
      have := hexLayerTile_injOn hm (Finset.mem_range.mpr hlt) hr0 h
      omega
    · have hper : hexLayerTile m r = hexLayerTile m (r - N) := by
        conv_lhs => rw [show r = (r - N) + N by omega]
        exact hexLayerTile_add_period hm
      rw [hper]
      intro h
      have := hexLayerTile_injOn hm (Finset.mem_range.mpr (by omega)) hr0 h
      omega
  have hbase : hexLayerTile m (r0 + 1) ∈ hexLayer m \ {hexLayerTile m r0} :=
    harc (r0 + 1) le_rfl (by omega)
  have : Nonempty ↥(hexLayer m \ {hexLayerTile m r0}) := ⟨⟨_, hbase⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ x : ↥(hexLayer m \ {hexLayerTile m r0}),
      (polyiamondGraph (hexLayer m \ {hexLayerTile m r0})).Reachable
        ⟨hexLayerTile m (r0 + 1), hbase⟩ x := by
    rintro ⟨x, hx⟩
    have hxL := (Finset.mem_sdiff.mp hx).1
    have hx_ne := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx).2
    have hx_img : x ∈ (Finset.range N).image (hexLayerTile m) :=
      (image_hexLayerTile_eq_hexLayer hm).symm ▸ hxL
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx_img
    have hr_lt : r < N := Finset.mem_range.mp hr
    have hr_ne : r ≠ r0 := fun h ↦ hx_ne (h ▸ rfl)
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · have hreach' := hexLayerTile_arc_reachable hm
        (fun s hs1 hs2 ↦ harc s hs1 (by omega)) (by omega : r0 + 1 ≤ r + N)
      have hper : hexLayerTile m (r + N) = hexLayerTile m r := hexLayerTile_add_period hm
      have heq : (⟨hexLayerTile m (r + N), harc (r + N) (by omega) (by omega)⟩ :
          ↥(hexLayer m \ {hexLayerTile m r0})) = ⟨hexLayerTile m r, hx⟩ := Subtype.ext hper
      rwa [heq] at hreach'
    · exact hexLayerTile_arc_reachable hm (fun s hs1 hs2 ↦ harc s hs1 (by omega))
        (by omega : r0 + 1 ≤ r)
  exact (hreach u).symm.trans (hreach v)

private lemma hexLayerTile_br1 {m : ℕ} (hm : 2 ≤ m) :
    hexLayerTile m (2 * m - 3) = br1 m := by
  have hlt : 2 * m - 3 < 2 * m - 1 := by omega
  rw [hexLayerTile_def, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Function.iterate_zero_apply,
    side0Tile_def, br1_def]
  have hdiv : (2 * m - 3) / 2 = m - 2 := by omega
  have hmod : (2 * m - 3) % 2 = 1 := by omega
  simp only [hdiv, hmod, decide_true]
  refine TriTile.ext rfl ?_ rfl
  zify [hm]
  ring

private lemma hexLayerTile_br2 {m : ℕ} (hm : 1 ≤ m) :
    hexLayerTile m (2 * m - 2) = br2 m := by
  have hlt : 2 * m - 2 < 2 * m - 1 := by omega
  rw [hexLayerTile_def, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Function.iterate_zero_apply,
    side0Tile_def, br2_def]
  have hdiv : (2 * m - 2) / 2 = m - 1 := by omega
  have hmod : (2 * m - 2) % 2 = 0 := by omega
  simp only [hdiv, hmod, show ¬ (0 : ℕ) = 1 by decide, decide_false]
  refine TriTile.ext rfl ?_ rfl
  zify [hm]
  ring

private lemma isPolyiamond_hexLayer_sdiff_br {m : ℕ} (hm : 2 ≤ m) :
    IsPolyiamond (hexLayer m \ {br1 m, br2 m}) := by
  let N := 12 * m - 6
  have hN : 18 ≤ N := by omega
  have harc : ∀ r, 2 * m - 1 ≤ r → r ≤ 14 * m - 10 →
      hexLayerTile m r ∈ hexLayer m \ {br1 m, br2 m} := by
    intro r hr1 hr2
    refine Finset.mem_sdiff.mpr ⟨hexLayerTile_mem_hexLayer (by omega), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    rw [← hexLayerTile_br1 hm, ← hexLayerTile_br2 (by omega)]
    by_cases hlt : r < N
    · constructor <;> intro h <;>
        have := hexLayerTile_injOn (by omega) (Finset.mem_range.mpr hlt)
          (Finset.mem_range.mpr (by omega)) h <;> omega
    · have hper : hexLayerTile m r = hexLayerTile m (r - N) := by
        conv_lhs => rw [show r = (r - N) + N by omega]
        exact hexLayerTile_add_period (by omega)
      rw [hper]
      constructor <;> intro h <;>
        have := hexLayerTile_injOn (by omega) (Finset.mem_range.mpr (by omega))
          (Finset.mem_range.mpr (by omega)) h <;> omega
  have hbase : hexLayerTile m (2 * m - 1) ∈ hexLayer m \ {br1 m, br2 m} :=
    harc (2 * m - 1) le_rfl (by omega)
  have : Nonempty ↥(hexLayer m \ {br1 m, br2 m}) := ⟨⟨_, hbase⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ x : ↥(hexLayer m \ {br1 m, br2 m}),
      (polyiamondGraph (hexLayer m \ {br1 m, br2 m})).Reachable
        ⟨hexLayerTile m (2 * m - 1), hbase⟩ x := by
    rintro ⟨x, hx⟩
    have hxL := (Finset.mem_sdiff.mp hx).1
    have hxB := (Finset.mem_sdiff.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxB
    have hx_img : x ∈ (Finset.range N).image (hexLayerTile m) :=
      (image_hexLayerTile_eq_hexLayer (by omega : 1 ≤ m)).symm ▸ hxL
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx_img
    have hr_lt : r < N := Finset.mem_range.mp hr
    have hr_ne1 : r ≠ 2 * m - 3 := fun h ↦ hxB.1 (h ▸ hexLayerTile_br1 hm)
    have hr_ne2 : r ≠ 2 * m - 2 := fun h ↦ hxB.2 (h ▸ hexLayerTile_br2 (by omega))
    rcases (by omega : r < 2 * m - 3 ∨ 2 * m - 1 ≤ r) with hlt | hge
    · have hreach' := hexLayerTile_arc_reachable (by omega : 1 ≤ m)
        (fun s hs1 hs2 ↦ harc s hs1 (by omega)) (by omega : 2 * m - 1 ≤ r + N)
      have hper : hexLayerTile m (r + N) = hexLayerTile m r := hexLayerTile_add_period (by omega)
      have heq : (⟨hexLayerTile m (r + N), harc (r + N) (by omega) (by omega)⟩ :
          ↥(hexLayer m \ {br1 m, br2 m})) = ⟨hexLayerTile m r, hx⟩ := Subtype.ext hper
      rwa [heq] at hreach'
    · exact hexLayerTile_arc_reachable (by omega : 1 ≤ m)
        (fun s hs1 hs2 ↦ harc s hs1 (by omega)) hge
  exact (hreach u).symm.trans (hreach v)

end LayerConnectivity

section BaseConnectivity

private def tileAdjBool (a b : TriTile) : Bool :=
  if a.isUp then
    !b.isUp && ((b.s1 == a.s1 - 1 && b.s2 == a.s2) ||
      (b.s1 == a.s1 && b.s2 == a.s2 + 1) || (b.s1 == a.s1 && b.s2 == a.s2))
  else
    b.isUp && ((b.s1 == a.s1 + 1 && b.s2 == a.s2) ||
      (b.s1 == a.s1 && b.s2 == a.s2 - 1) || (b.s1 == a.s1 && b.s2 == a.s2))

private lemma adj_of_tileAdjBool {a b : TriTile} (h : tileAdjBool a b = true) :
    triTileGraph.Adj a b := by
  rcases a with ⟨a1, a2, au⟩
  rcases b with ⟨b1, b2, bu⟩
  cases au <;> cases bu
  · simp [tileAdjBool] at h
  · simp only [tileAdjBool, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> simp
  · simp only [tileAdjBool, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> simp
  · simp [tileAdjBool] at h

private def checkTreeSteps (seen : List TriTile) : List (TriTile × TriTile) → Bool
  | [] => true
  | (u, p) :: rest =>
      decide (p ∈ seen) && tileAdjBool u p && checkTreeSteps (u :: seen) rest

private lemma reach_of_checkTreeSteps {S : Finset TriTile} {root : TriTile}
    (hroot : root ∈ S) (steps : List (TriTile × TriTile)) (seen : List TriTile)
    (hseen_sub : ∀ x ∈ seen, x ∈ S)
    (hseen_reach : ∀ x ∈ seen, ∀ hx : x ∈ S,
      (polyiamondGraph S).Reachable ⟨x, hx⟩ ⟨root, hroot⟩)
    (hsteps_sub : ∀ p ∈ steps, p.1 ∈ S)
    (hchk : checkTreeSteps seen steps = true) :
    ∀ x ∈ seen ++ steps.map Prod.fst, ∀ hx : x ∈ S,
      (polyiamondGraph S).Reachable ⟨x, hx⟩ ⟨root, hroot⟩ := by
  induction steps generalizing seen with
  | nil =>
    simpa only [List.map_nil, List.append_nil] using hseen_reach
  | cons hd tl ih =>
    rcases hd with ⟨u, p⟩
    simp only [checkTreeSteps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hp_seen, hadj_b⟩, hchk_tl⟩
    have huS : u ∈ S := hsteps_sub (u, p) (by simp)
    have hpS : p ∈ S := hseen_sub p hp_seen
    have hadj : (polyiamondGraph S).Adj ⟨u, huS⟩ ⟨p, hpS⟩ := adj_of_tileAdjBool hadj_b
    have hu_reach : (polyiamondGraph S).Reachable ⟨u, huS⟩ ⟨root, hroot⟩ :=
      hadj.reachable.trans (hseen_reach p hp_seen hpS)
    have hseen'_sub : ∀ x ∈ u :: seen, x ∈ S := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact huS
      · exact hseen_sub x hx'
    have hseen'_reach : ∀ x ∈ u :: seen, ∀ hx : x ∈ S,
        (polyiamondGraph S).Reachable ⟨x, hx⟩ ⟨root, hroot⟩ := by
      intro x hx hxS
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu_reach
      · exact hseen_reach x hx' hxS
    have ih_res := ih (u :: seen) hseen'_sub hseen'_reach
      (fun q hq ↦ hsteps_sub q (List.mem_cons_of_mem _ hq)) hchk_tl
    intro x hx hxS
    apply ih_res x _ hxS
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hx ⊢
    rcases hx with h1 | ⟨a, ha, rfl⟩
    · exact Or.inl (Or.inr h1)
    · rcases ha with rfl | ha'
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨a, ha', rfl⟩

private lemma isPolyiamond_of_bfs {S : Finset TriTile} (root : TriTile)
    (steps : List (TriTile × TriTile)) (hroot : root ∈ S)
    (hsteps_sub : ∀ p ∈ steps, p.1 ∈ S)
    (hnodup : (root :: steps.map Prod.fst).Nodup)
    (hlen : (root :: steps.map Prod.fst).length = S.card)
    (hchk : checkTreeSteps [root] steps = true) :
    IsPolyiamond S := by
  let L := root :: steps.map Prod.fst
  have hLsub : L.toFinset ⊆ S := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hroot
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx'
      exact hsteps_sub p hp
  have hLeq : L.toFinset = S := by
    refine Finset.eq_of_subset_of_card_le hLsub ?_
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hreach_L : ∀ x ∈ [root] ++ steps.map Prod.fst, ∀ hx : x ∈ S,
      (polyiamondGraph S).Reachable ⟨x, hx⟩ ⟨root, hroot⟩ :=
    reach_of_checkTreeSteps hroot steps [root]
      (fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact hroot)
      (fun x hx hxS ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact SimpleGraph.Reachable.refl _)
      hsteps_sub hchk
  have : Nonempty S := ⟨⟨root, hroot⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have huL : u.1 ∈ [root] ++ steps.map Prod.fst :=
    List.mem_toFinset.mp (hLeq.symm ▸ u.2)
  have hvL : v.1 ∈ [root] ++ steps.map Prod.fst :=
    List.mem_toFinset.mp (hLeq.symm ▸ v.2)
  exact (hreach_L u.1 huL u.2).trans (hreach_L v.1 hvL v.2).symm

private def inHexBool (k : ℕ) (t : TriTile) : Bool :=
  decide (-(k : ℤ) ≤ t.s1) && decide (t.s1 < (k : ℤ)) &&
  decide (-(k : ℤ) ≤ t.s2) && decide (t.s2 < (k : ℤ)) &&
  decide (-(k : ℤ) ≤ t.s3) && decide (t.s3 < (k : ℤ))

private lemma inHexBool_eq_true_iff (k : ℕ) (t : TriTile) :
    inHexBool k t = true ↔ t ∈ hexPolyiamond k := by
  simp only [inHexBool, Bool.and_eq_true, decide_eq_true_eq, mem_hexPolyiamond, and_assoc]

private def inSpir2Bool (t : TriTile) : Bool :=
  inHexBool 2 t && !(t == br1 2) && !(t == br2 2) &&
    !(t == ⟨0, 0, true⟩) && !(t == ⟨0, -1, true⟩) && !(t == ⟨-1, -1, true⟩)

private lemma mem_spir2_of_inSpir2Bool {t : TriTile} (h : inSpir2Bool t = true) :
    t ∈ spirPolyiamond 2 := by
  simp only [inSpir2Bool, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    inHexBool_eq_true_iff] at h
  rw [spirPolyiamond_two, Finset.mem_sdiff, spirShell_def, Finset.mem_sdiff, spirHoles2_def]
  refine ⟨⟨h.1.1.1.1.1, ?_⟩, ?_⟩
  · simp [h.1.1.1.1.2, h.1.1.1.2]
  · simp [h.1.1.2, h.1.2, h.2]

private def inSpir3Bool (t : TriTile) : Bool :=
  inHexBool 3 t && !(t == br1 3) && !(t == br2 3) &&
    !((inHexBool 2 t && !inHexBool 1 t && t.isUp &&
      !(t == ⟨1, 0, true⟩) && !(t == ⟨1, 1, true⟩)) ||
      (t == ⟨0, 0, false⟩) || (t == ⟨1, 1, false⟩))

private lemma mem_spir3_of_inSpir3Bool {t : TriTile} (h : inSpir3Bool t = true) :
    t ∈ spirPolyiamond 3 := by
  simp only [inSpir3Bool, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, inHexBool_eq_true_iff] at h
  rcases h with ⟨⟨⟨h3, hbr1⟩, hbr2⟩, ⟨hL2, hne00⟩, hne11⟩
  rw [spirPolyiamond_three, Finset.mem_sdiff, spirShell_def, Finset.mem_sdiff, spirHoles3_def]
  refine ⟨⟨h3, by simp [hbr1, hbr2]⟩, ?_⟩
  rw [Finset.mem_union, not_or]
  refine ⟨?_, by simp [hne00, hne11]⟩
  intro hS
  obtain ⟨hF, hnot⟩ := Finset.mem_sdiff.mp hS
  obtain ⟨hL, hup⟩ := Finset.mem_filter.mp hF
  rw [hexLayer_def, Finset.mem_sdiff] at hL
  have h2b : inHexBool 2 t = true := (inHexBool_eq_true_iff 2 t).mpr hL.1
  have h1b : inHexBool 1 t = false := Bool.eq_false_iff.mpr fun hc ↦
    hL.2 ((inHexBool_eq_true_iff 1 t).mp hc)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  have htru : (inHexBool 2 t && !inHexBool 1 t && t.isUp &&
      !(t == ⟨1, 0, true⟩) && !(t == ⟨1, 1, true⟩)) = true := by
    simp [h2b, h1b, hup, hnot.1, hnot.2]
  rw [htru] at hL2
  exact Bool.noConfusion hL2

private def steps2 : List (TriTile × TriTile) :=
  [(⟨-1, 0, false⟩, ⟨-1, 0, true⟩), (⟨-1, 1, false⟩, ⟨-1, 0, true⟩),
   (⟨0, 1, true⟩, ⟨-1, 1, false⟩), (⟨0, 1, false⟩, ⟨0, 1, true⟩),
   (⟨1, 1, true⟩, ⟨0, 1, false⟩), (⟨1, 1, false⟩, ⟨1, 1, true⟩),
   (⟨1, 0, true⟩, ⟨1, 1, false⟩), (⟨0, 0, false⟩, ⟨1, 0, true⟩),
   (⟨1, 0, false⟩, ⟨1, 0, true⟩), (⟨1, -1, true⟩, ⟨1, 0, false⟩),
   (⟨0, -1, false⟩, ⟨1, -1, true⟩), (⟨0, -2, true⟩, ⟨0, -1, false⟩),
   (⟨-1, -2, false⟩, ⟨0, -2, true⟩), (⟨-1, -2, true⟩, ⟨-1, -2, false⟩),
   (⟨-2, -2, false⟩, ⟨-1, -2, true⟩), (⟨-1, -1, false⟩, ⟨-1, -2, true⟩),
   (⟨-2, -2, true⟩, ⟨-2, -2, false⟩), (⟨-2, -1, false⟩, ⟨-2, -2, true⟩)]

private def steps3 : List (TriTile × TriTile) :=
  [(⟨-1, -1, false⟩, ⟨0, -1, true⟩), (⟨0, -1, false⟩, ⟨0, -1, true⟩),
   (⟨-1, -1, true⟩, ⟨-1, -1, false⟩), (⟨-2, -1, false⟩, ⟨-1, -1, true⟩),
   (⟨-1, 0, false⟩, ⟨-1, -1, true⟩), (⟨0, 0, true⟩, ⟨-1, 0, false⟩),
   (⟨0, 1, false⟩, ⟨0, 0, true⟩), (⟨1, 1, true⟩, ⟨0, 1, false⟩),
   (⟨1, 2, false⟩, ⟨1, 1, true⟩), (⟨1, 2, true⟩, ⟨1, 2, false⟩),
   (⟨2, 2, true⟩, ⟨1, 2, false⟩), (⟨0, 2, false⟩, ⟨1, 2, true⟩),
   (⟨2, 2, false⟩, ⟨2, 2, true⟩), (⟨0, 2, true⟩, ⟨0, 2, false⟩),
   (⟨2, 1, true⟩, ⟨2, 2, false⟩), (⟨-1, 2, false⟩, ⟨0, 2, true⟩),
   (⟨2, 1, false⟩, ⟨2, 1, true⟩), (⟨-1, 1, true⟩, ⟨-1, 2, false⟩),
   (⟨2, 0, true⟩, ⟨2, 1, false⟩), (⟨-2, 1, false⟩, ⟨-1, 1, true⟩),
   (⟨-1, 1, false⟩, ⟨-1, 1, true⟩), (⟨1, 0, false⟩, ⟨2, 0, true⟩),
   (⟨2, 0, false⟩, ⟨2, 0, true⟩), (⟨-2, 0, true⟩, ⟨-2, 1, false⟩),
   (⟨1, 0, true⟩, ⟨1, 0, false⟩), (⟨2, -1, true⟩, ⟨2, 0, false⟩),
   (⟨-2, 0, false⟩, ⟨-2, 0, true⟩), (⟨1, -1, false⟩, ⟨2, -1, true⟩),
   (⟨1, -2, true⟩, ⟨1, -1, false⟩), (⟨0, -2, false⟩, ⟨1, -2, true⟩),
   (⟨0, -3, true⟩, ⟨0, -2, false⟩), (⟨-1, -3, false⟩, ⟨0, -3, true⟩),
   (⟨-1, -3, true⟩, ⟨-1, -3, false⟩), (⟨-2, -3, false⟩, ⟨-1, -3, true⟩),
   (⟨-1, -2, false⟩, ⟨-1, -3, true⟩), (⟨-2, -3, true⟩, ⟨-2, -3, false⟩),
   (⟨-3, -3, false⟩, ⟨-2, -3, true⟩), (⟨-2, -2, false⟩, ⟨-2, -3, true⟩),
   (⟨-3, -3, true⟩, ⟨-3, -3, false⟩), (⟨-3, -2, false⟩, ⟨-3, -3, true⟩),
   (⟨-3, -2, true⟩, ⟨-3, -2, false⟩), (⟨-3, -1, false⟩, ⟨-3, -2, true⟩)]

private lemma isPolyiamond_spirPolyiamond_two : IsPolyiamond (spirPolyiamond 2) := by
  have hroot : inSpir2Bool ⟨-1, 0, true⟩ = true := by decide
  have hall : steps2.all (fun p ↦ inSpir2Bool p.1) = true := by decide
  have hnodup : ((⟨-1, 0, true⟩ : TriTile) :: steps2.map Prod.fst).Nodup := by decide
  have hlen : ((⟨-1, 0, true⟩ : TriTile) :: steps2.map Prod.fst).length =
      (spirPolyiamond 2).card := by
    rw [card_spirPolyiamond (by omega), tileSeq_two]
    decide
  have hchk : checkTreeSteps [⟨-1, 0, true⟩] steps2 = true := by decide
  exact isPolyiamond_of_bfs ⟨-1, 0, true⟩ steps2 (mem_spir2_of_inSpir2Bool hroot)
    (fun p hp ↦ mem_spir2_of_inSpir2Bool (List.all_eq_true.mp hall p hp)) hnodup hlen hchk

private lemma isPolyiamond_spirPolyiamond_three : IsPolyiamond (spirPolyiamond 3) := by
  have hroot : inSpir3Bool ⟨0, -1, true⟩ = true := by decide
  have hall : steps3.all (fun p ↦ inSpir3Bool p.1) = true := by decide
  have hnodup : ((⟨0, -1, true⟩ : TriTile) :: steps3.map Prod.fst).Nodup := by decide
  have hlen : ((⟨0, -1, true⟩ : TriTile) :: steps3.map Prod.fst).length =
      (spirPolyiamond 3).card := by
    rw [card_spirPolyiamond (by omega), tileSeq_three]
    decide
  have hchk : checkTreeSteps [⟨0, -1, true⟩] steps3 = true := by decide
  exact isPolyiamond_of_bfs ⟨0, -1, true⟩ steps3 (mem_spir3_of_inSpir3Bool hroot)
    (fun p hp ↦ mem_spir3_of_inSpir3Bool (List.all_eq_true.mp hall p hp)) hnodup hlen hchk

end BaseConnectivity

section InductiveConnectivity

private lemma down_hexLayer_neighbor_in_spiral {k : ℕ} (hk : 2 ≤ k) {d : TriTile}
    (hd : d ∈ (hexLayer (k + 1)).filter (fun t ↦ t.isUp = false)) :
    ∃ w ∈ triTileNeighbors d,
      w ∈ (hexLayer k \ {pen k}) ∪ (hexLayer (k + 2) \ {br1 (k + 2), br2 (k + 2)}) ∪
        {pen (k + 1)} := by
  rcases d with ⟨s1, s2, u⟩
  obtain ⟨hdL, hdu⟩ := Finset.mem_filter.mp hd
  dsimp only at hdu
  subst hdu
  rw [hexLayer_def, Nat.add_sub_cancel, Finset.mem_sdiff, mem_hexPolyiamond, mem_hexPolyiamond,
    TriTile.s3_down] at hdL
  dsimp only at hdL
  rcases hdL with ⟨h1, h2⟩
  let n1 : TriTile := ⟨s1 + 1, s2, true⟩
  let n2 : TriTile := ⟨s1, s2 - 1, true⟩
  let n3 : TriTile := ⟨s1, s2, true⟩
  have hn1 : n1 ∈ triTileNeighbors ⟨s1, s2, false⟩ := by simp [n1]
  have hn2 : n2 ∈ triTileNeighbors ⟨s1, s2, false⟩ := by simp [n2]
  have hn3 : n3 ∈ triTileNeighbors ⟨s1, s2, false⟩ := by simp [n3]
  by_cases hs1p : s1 = (k : ℤ)
  · refine ⟨n1, hn1, Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
    rw [Finset.mem_sdiff, hexLayer_def, show k + 2 - 1 = k + 1 by omega, Finset.mem_sdiff,
      mem_hexPolyiamond, mem_hexPolyiamond]
    refine ⟨⟨by simp [n1, TriTile.s3_up]; omega, by simp [n1]; omega⟩, ?_⟩
    simp [n1, br1_def, br2_def]; omega
  · by_cases hs2n : s2 = -((k : ℤ) + 1)
    · refine ⟨n2, hn2, Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
      rw [Finset.mem_sdiff, hexLayer_def, show k + 2 - 1 = k + 1 by omega, Finset.mem_sdiff,
        mem_hexPolyiamond, mem_hexPolyiamond]
      refine ⟨⟨by simp [n2, TriTile.s3_up]; omega, by simp [n2]; omega⟩, ?_⟩
      simp [n2, br1_def, br2_def]; omega
    · by_cases hs3p : s2 - s1 - 1 = (k : ℤ)
      · refine ⟨n3, hn3, Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
        rw [Finset.mem_sdiff, hexLayer_def, show k + 2 - 1 = k + 1 by omega, Finset.mem_sdiff,
          mem_hexPolyiamond, mem_hexPolyiamond]
        refine ⟨⟨by simp [n3, TriTile.s3_up]; omega, by simp [n3, TriTile.s3_up]; omega⟩, ?_⟩
        simp [n3, br1_def, br2_def]; omega
      · by_cases hs2p : s2 = (k : ℤ)
        · refine ⟨n2, hn2, Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
          rw [Finset.mem_sdiff, hexLayer_def, Finset.mem_sdiff, mem_hexPolyiamond,
            mem_hexPolyiamond]
          refine ⟨⟨by simp [n2, TriTile.s3_up]; omega, by simp [n2]; omega⟩, ?_⟩
          simp [n2, pen_def]; omega
        · by_cases hs3n : s2 - s1 - 1 = -((k : ℤ) + 1)
          · refine ⟨n3, hn3, Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
            rw [Finset.mem_sdiff, hexLayer_def, Finset.mem_sdiff, mem_hexPolyiamond,
              mem_hexPolyiamond]
            refine ⟨⟨by simp [n3, TriTile.s3_up]; omega, by simp [n3, TriTile.s3_up]; omega⟩, ?_⟩
            simp [n3, pen_def]; omega
          · have hs1n : s1 = -((k : ℤ) + 1) := by omega
            by_cases hs2m2 : s2 = -2
            · refine ⟨n3, hn3, Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)⟩
              simp [n3, pen_def, hs1n, hs2m2]
            · refine ⟨n1, hn1, Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
              rw [Finset.mem_sdiff, hexLayer_def, Finset.mem_sdiff, mem_hexPolyiamond,
                mem_hexPolyiamond]
              refine ⟨⟨by simp [n1, TriTile.s3_up]; omega, by simp [n1]; omega⟩, ?_⟩
              simp [n1, pen_def]; omega

/-- For $k \ge 2$, `spirPolyiamond k` is a connected polyiamond. -/
theorem isPolyiamond_spirPolyiamond {k : ℕ} (hk : 2 ≤ k) : IsPolyiamond (spirPolyiamond k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · exact isPolyiamond_spirPolyiamond_two
    · exact isPolyiamond_spirPolyiamond_three
    · let p := k - 2
      have hkm : p + 2 = k := by omega
      have hp2 : 2 ≤ p := by omega
      have hp21 : p + 2 - 1 = p + 1 := by omega
      rw [← hkm, spirPolyiamond_add_two hp2, spirStep_def, Nat.add_sub_cancel, hp21]
      let P_prev := spirPolyiamond p
      let A := P_prev ∪ {br1 p, br2 p}
      let T_inner := A \ {pen p}
      let T_outer := hexLayer (p + 2) \ {br1 (p + 2), br2 (p + 2)}
      let D_mid := (hexLayer (p + 1)).filter (fun t ↦ t.isUp = false)
      let base := pen (p + 1)
      let S := insert base ((A ∪ D_mid ∪ T_outer) \ {pen p})
      change IsPolyiamond S
      have hS_eq : S = insert base (T_inner ∪ D_mid ∪ T_outer) := by
        ext t
        have hpen_D : pen p ∉ D_mid := by
          intro h
          have hL := (Finset.mem_filter.mp h).1
          exact (Finset.mem_sdiff.mp (hexLayer_def (p + 1) ▸ hL)).2
            (pen_mem_hexPolyiamond hp2)
        have hpen_O : pen p ∉ T_outer := by
          intro h
          have hL := (Finset.mem_sdiff.mp h).1
          exact (Finset.mem_sdiff.mp (hexLayer_def (p + 2) ▸ hL)).2
            (hexPolyiamond_mono (by omega) (pen_mem_hexPolyiamond hp2))
        dsimp only [S, T_inner]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        by_cases ht : t = pen p
        · subst ht; simp [hpen_D, hpen_O]
        · simp [ht, or_assoc]
      have hP_conn : IsPolyiamond P_prev := ih p (by omega) hp2
      have hw_hex_in : (⟨-((p : ℤ) - 1), 0, true⟩ : TriTile) ∈ P_prev := by
        rw [show P_prev = spirPolyiamond p from rfl, spirPolyiamond_eq_spirShell_sdiff hp2,
          Finset.mem_sdiff, spirShell_def, Finset.mem_sdiff]
        refine ⟨⟨by simp only [mem_hexPolyiamond, TriTile.s3_up]; omega, ?_⟩, fun hH ↦ ?_⟩
        · simp [br1_def, br2_def]
        · have hsub := spirHoles_subset_hexPred hp2 hH
          simp only [mem_hexPolyiamond, TriTile.s3_up] at hsub
          omega
      have hadj_br2 : triTileGraph.Adj (br2 p) ⟨-((p : ℤ) - 1), 0, true⟩ := by
        rw [br2_def, triTileGraph_adj, triTileNeighbors_down]
        simp only [Finset.mem_insert, Finset.mem_singleton, TriTile.mk.injEq, and_true]
        left; omega
      have hadj_br1 : triTileGraph.Adj (br1 p) (br2 p) := by
        simp [br1_def, br2_def]
      have hA_eq : A = insert (br1 p) (insert (br2 p) P_prev) := by
        ext t
        dsimp only [A]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
      have hA_conn : IsPolyiamond A := by
        rw [hA_eq]
        exact (hP_conn.insert_of_adj hw_hex_in hadj_br2).insert_of_adj
          (Finset.mem_insert_self _ _) hadj_br1
      have hLp_sub_A : hexLayer p ⊆ A := by
        intro t ht
        by_cases hbr : t = br1 p ∨ t = br2 p
        · rcases hbr with rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · refine Finset.mem_union_left _ ?_
          rw [show P_prev = spirPolyiamond p from rfl, spirPolyiamond_eq_spirShell_sdiff hp2,
            Finset.mem_sdiff, spirShell_def, Finset.mem_sdiff]
          have htP := (Finset.mem_sdiff.mp (hexLayer_def p ▸ ht)).1
          have htNot := (Finset.mem_sdiff.mp (hexLayer_def p ▸ ht)).2
          refine ⟨⟨htP, fun h ↦ hbr (by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using h)⟩, fun hH ↦ ?_⟩
          exact htNot (spirHoles_subset_hexPred hp2 hH)
      have hA_sub_hex : A ⊆ hexPolyiamond p := by
        intro t ht
        rcases Finset.mem_union.mp ht with hP | hB
        · rw [show P_prev = spirPolyiamond p from rfl, spirPolyiamond_eq_spirShell_sdiff hp2,
            Finset.mem_sdiff, spirShell_def, Finset.mem_sdiff] at hP
          exact hP.1.1
        · rcases Finset.mem_insert.mp hB with rfl | hB'
          · exact br1_mem_hexPolyiamond (by omega)
          · rw [Finset.mem_singleton.mp hB']
            exact br2_mem_hexPolyiamond (by omega)
      have hTinner_conn : IsPolyiamond T_inner := by
        refine isPolyiamond_of_sdiff_singleton hA_conn
          (isPolyiamond_hexLayer_sdiff_singleton (by omega : 1 ≤ p) (pen_mem_hexLayer hp2))
          (Finset.sdiff_subset_sdiff hLp_sub_A (Finset.Subset.refl _)) fun w hw hwA ↦ ?_
        have hwP := hA_sub_hex hwA
        rw [pen_def, triTileNeighbors_up] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr ?_⟩
        · rcases hw with rfl | rfl | rfl
          · exfalso; rw [mem_hexPolyiamond] at hwP; dsimp at hwP; omega
          · rw [hexLayer_def, Finset.mem_sdiff]
            exact ⟨hwP, by simp only [mem_hexPolyiamond, TriTile.s3_down]; omega⟩
          · rw [hexLayer_def, Finset.mem_sdiff]
            exact ⟨hwP, by simp only [mem_hexPolyiamond, TriTile.s3_down]; omega⟩
        · rcases hw with rfl | rfl | rfl <;> simp [pen_def]
      have hTouter_conn : IsPolyiamond T_outer :=
        isPolyiamond_hexLayer_sdiff_br (by omega : 2 ≤ p + 2)
      have hbase_S : base ∈ S := Finset.mem_insert_self _ _
      have hTinner_sub : T_inner ⊆ S := by
        intro t ht
        rw [hS_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
      have hDmid_sub : D_mid ⊆ S := by
        intro t ht
        rw [hS_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ ht))
      have hTouter_sub : T_outer ⊆ S := by
        intro t ht
        rw [hS_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ht)
      let u_out : TriTile := ⟨-((p : ℤ) + 2), -2, false⟩
      let u_mid : TriTile := ⟨-((p : ℤ) + 1), -1, false⟩
      have hu_out : u_out ∈ T_outer := by
        rw [Finset.mem_sdiff, hexLayer_def, hp21, Finset.mem_sdiff,
          mem_hexPolyiamond, mem_hexPolyiamond]
        refine ⟨⟨by simp [u_out, TriTile.s3_down]; omega, by simp [u_out]⟩, ?_⟩
        simp [u_out, br1_def, br2_def]
      have hu_mid : u_mid ∈ D_mid := by
        rw [Finset.mem_filter, hexLayer_def, Nat.add_sub_cancel, Finset.mem_sdiff,
          mem_hexPolyiamond, mem_hexPolyiamond]
        exact ⟨⟨by simp [u_mid, TriTile.s3_down]; omega, by simp [u_mid]⟩, rfl⟩
      have hbr1_in : br1 p ∈ T_inner := by
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
          Finset.notMem_singleton.mpr (by simp [br1_def, pen_def])⟩
      have hadj_base_out : (polyiamondGraph S).Adj ⟨base, hbase_S⟩ ⟨u_out, hTouter_sub hu_out⟩ := by
        simp [base, pen_def, u_out]; omega
      have hadj_base_mid : (polyiamondGraph S).Adj ⟨base, hbase_S⟩ ⟨u_mid, hDmid_sub hu_mid⟩ := by
        simp [base, pen_def, u_mid]
      have hadj_mid_br1 : (polyiamondGraph S).Adj ⟨u_mid, hDmid_sub hu_mid⟩
          ⟨br1 p, hTinner_sub hbr1_in⟩ := by
        simp [u_mid, br1_def]
      let inclOuter : polyiamondGraph T_outer →g polyiamondGraph S :=
        ⟨fun x ↦ ⟨x.1, hTouter_sub x.2⟩, fun h ↦ h⟩
      let inclInner : polyiamondGraph T_inner →g polyiamondGraph S :=
        ⟨fun x ↦ ⟨x.1, hTinner_sub x.2⟩, fun h ↦ h⟩
      have hreach_outer : ∀ t, ∀ ht : t ∈ T_outer,
          (polyiamondGraph S).Reachable ⟨t, hTouter_sub ht⟩ ⟨base, hbase_S⟩ := fun t ht ↦
        ((hTouter_conn.preconnected ⟨t, ht⟩ ⟨u_out, hu_out⟩).map inclOuter).trans
          hadj_base_out.symm.reachable
      have hreach_inner : ∀ t, ∀ ht : t ∈ T_inner,
          (polyiamondGraph S).Reachable ⟨t, hTinner_sub ht⟩ ⟨base, hbase_S⟩ := fun t ht ↦
        ((hTinner_conn.preconnected ⟨t, ht⟩ ⟨br1 p, hbr1_in⟩).map inclInner).trans
          (hadj_mid_br1.symm.reachable.trans hadj_base_mid.symm.reachable)
      have : Nonempty S := ⟨⟨base, hbase_S⟩⟩
      refine ⟨fun u v ↦ ?_⟩
      have hto_base : ∀ x : S, (polyiamondGraph S).Reachable x ⟨base, hbase_S⟩ := by
        rintro ⟨x, hx⟩
        rw [hS_eq] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact SimpleGraph.Reachable.refl _
        · rcases Finset.mem_union.mp hx' with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact hreach_inner x h1
            · obtain ⟨w, hw_nb, hw_tgt⟩ := down_hexLayer_neighbor_in_spiral hp2 h2
              rcases Finset.mem_union.mp hw_tgt with hw12 | hw3
              · rcases Finset.mem_union.mp hw12 with hw1 | hw2
                · have hwIn : w ∈ T_inner :=
                    Finset.sdiff_subset_sdiff hLp_sub_A (Finset.Subset.refl _) hw1
                  have hadjw : (polyiamondGraph S).Adj ⟨x, hDmid_sub h2⟩ ⟨w, hTinner_sub hwIn⟩ :=
                    triTileGraph_adj.mpr hw_nb
                  exact hadjw.reachable.trans (hreach_inner w hwIn)
                · have hadjw : (polyiamondGraph S).Adj ⟨x, hDmid_sub h2⟩ ⟨w, hTouter_sub hw2⟩ :=
                    triTileGraph_adj.mpr hw_nb
                  exact hadjw.reachable.trans (hreach_outer w hw2)
              · rw [Finset.mem_singleton.mp hw3] at hw_nb
                have hadjw : (polyiamondGraph S).Adj ⟨x, hDmid_sub h2⟩ ⟨base, hbase_S⟩ :=
                  triTileGraph_adj.mpr hw_nb
                exact hadjw.reachable
          · exact hreach_outer x h3
      exact (hto_base u).trans (hto_base v).symm

/-- For $k \ge 2$, `spirPolyiamond k` is a `tileSeq k`-iamond. -/
theorem isNiamond_spirPolyiamond {k : ℕ} (hk : 2 ≤ k) :
    IsNiamond (tileSeq k) (spirPolyiamond k) :=
  ⟨isPolyiamond_spirPolyiamond hk, card_spirPolyiamond hk⟩

/-- For $k \ge 2$, the dual graph of `spirPolyiamond k` is a tree. -/
theorem isTree_polyiamondGraph_spirPolyiamond {k : ℕ} (hk : 2 ≤ k) :
    (polyiamondGraph (spirPolyiamond k)).IsTree := by
  rw [isTree_polyiamondGraph_iff (isPolyiamond_spirPolyiamond hk),
    polyiamondInternalEdges_spirPolyiamond hk, card_spirPolyiamond hk]

end InductiveConnectivity

end Papers.arxiv_1906_08447
