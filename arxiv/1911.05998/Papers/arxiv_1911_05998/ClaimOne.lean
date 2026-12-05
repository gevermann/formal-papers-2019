module

public import Papers.arxiv_1911_05998.Structure

/-!
# Section 4, Claim 1 (`arXiv:1911.05998`)

Formalization of Claim 1 and shared cyclic-subpath / degree-counting helpers for Case 2 of
Theorem D from Samvel Kh. Darbinyan, *Cycles of many lengths in digraphs with Meyniel-like
condition* (`arXiv:1911.05998`, `main.tex`, lines 249–301), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Ordered-component path construction (`exists_directedPathFromTo_in_A_of_le`)**:
   constructs a directed `(u, v)`-path inside `A_{l..q}` whenever `l ≤ q`, `u ∈ A_l`, and
   `v ∈ A_q`.
2. **Claim 1 (`theoremD_claim1`)**:
   under `E(B_k → A_{≤k}) = E(A_{≥k} → B_k) = ∅` with `x_a u, v x_b ∈ E(D)`, proves
   `1 ≤ |B_k|`, `l = k = q`, completeness of `D⟨A_k⟩` and `D⟨B_k⟩`, exact cycle degrees,
   `d(z) ≤ p - 1`, `|A_k| ≤ |B_k|`, endpoint/neighbor dominations, and non-insertability into
   `C[x_b, x_a]`.

## Main declarations

- `Papers.arxiv_1911_05998.exists_directedPathFromTo_in_A_of_le`
- `Papers.arxiv_1911_05998.theoremD_claim1`

## Source correspondence

- `main.tex` (`arXiv:1911.05998`, Section 4, lines 249–301):
  `exists_directedPathFromTo_in_A_of_le`, `theoremD_claim1`.
-/

public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation

/-! ### Directed Paths Across Ordered SCCs and Shared Bounds -/

section ClaimOneHelpers

variable {V : Type*}

/-- Given an ordered strong-component partition `A_part : Fin h → Finset V` with consecutive
forward arcs `A_i → A_{i+1}`, any `l ≤ q`, `u ∈ A_part l`, and `v ∈ A_part q` are joined by a
directed path `R` whose vertices lie in `⋃_{l ≤ j ≤ q} A_part j`. -/
theorem exists_directedPathFromTo_in_A_of_le {D : Digraph V} {h : ℕ}
    {A_part : Fin h → Finset V}
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    {l q : Fin h} (hlq : l ≤ q) {u v : V} (hu : u ∈ A_part l) (hv : v ∈ A_part q) :
    ∃ R : List V, D.IsDirectedPathFromTo R u v ∧
      ∀ w ∈ R, ∃ j : Fin h, l ≤ j ∧ j ≤ q ∧ w ∈ A_part j := by
  suffices key : ∀ d : ℕ, ∀ l q : Fin h, l ≤ q → q.val - l.val = d →
      ∀ u ∈ A_part l, ∀ v ∈ A_part q,
      ∃ R : List V, D.IsDirectedPathFromTo R u v ∧
        ∀ w ∈ R, ∃ j : Fin h, l ≤ j ∧ j ≤ q ∧ w ∈ A_part j from
    key (q.val - l.val) l q hlq rfl u hu v hv
  intro d; induction d with
  | zero =>
    intro l q hlq hdiff u hu v hv
    have hEq : l = q := Fin.ext (by omega)
    subst hEq
    obtain ⟨Rsub, hRsub⟩ := exists_directedPathFromTo_of_reflTransGen
      ((hsc l) ⟨u, hu⟩ ⟨v, hv⟩)
    refine ⟨Rsub.map Subtype.val, hRsub.map_subtypeVal, fun w hw ↦ ?_⟩
    rw [List.mem_map] at hw
    obtain ⟨⟨w', hw'⟩, _, rfl⟩ := hw
    exact ⟨l, le_rfl, le_rfl, hw'⟩
  | succ d ih =>
    intro l q hlq hdiff u hu v hv
    have hlt : l.val + 1 < h := by omega
    let l' : Fin h := ⟨l.val + 1, hlt⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hstep l hlt
    obtain ⟨R₁sub, hR₁sub⟩ := exists_directedPathFromTo_of_reflTransGen
      ((hsc l) ⟨u, hu⟩ ⟨x, hx⟩)
    let R₁ := R₁sub.map Subtype.val
    have hR₁ : D.IsDirectedPathFromTo R₁ u x := hR₁sub.map_subtypeVal
    have hR₁A : ∀ w ∈ R₁, w ∈ A_part l := fun w hw ↦ by
      rw [List.mem_map] at hw; obtain ⟨⟨w', hw'⟩, _, rfl⟩ := hw; exact hw'
    have hl'q : l' ≤ q := Fin.le_def.mpr (by dsimp [l']; omega)
    obtain ⟨R₂, hR₂, hR₂A⟩ := ih l' q hl'q (by dsimp [l']; omega) y hy v hv
    have hRdisj : List.Disjoint R₁ R₂ := by
      intro w hw₁ hw₂
      obtain ⟨j, hj1, _, hwj⟩ := hR₂A w hw₂
      have hne : l ≠ j :=
        Fin.ne_of_lt (lt_of_lt_of_le (Fin.lt_def.mpr (by dsimp [l']; omega)) hj1)
      exact Finset.disjoint_left.mp (hdisj hne) (hR₁A w hw₁) hwj
    refine ⟨R₁ ++ R₂, isDirectedPathFromTo_append_of_adj hR₁ hR₂ hRdisj hxy, fun w hw ↦ ?_⟩
    rcases List.mem_append.mp hw with hw₁ | hw₂
    · exact ⟨l, le_rfl, hlq, hR₁A w hw₁⟩
    · obtain ⟨j, hj1, hj2, hwj⟩ := hR₂A w hw₂
      exact ⟨j, le_trans (Fin.le_def.mpr (by dsimp [l']; omega)) hj1, hj2, hwj⟩

/-- Every member `v ∈ C` on a nonempty list `C` equals `cycleGet C hne i` for some
`i < C.length`. -/
theorem exists_cycleGet_eq_of_mem {C : List V} (hne : C ≠ []) {v : V} (hv : v ∈ C) :
    ∃ i < C.length, cycleGet C hne i = v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact ⟨i, hi, by simp only [cycleGet_def, Nat.mod_eq_of_lt hi]⟩

/-- Length partition `P_ba.length + B_k.length = C.length` and `2 ≤ P_ba.length` when
`a % C.length ≠ b % C.length`. -/
theorem cycleSubpath_ba_length_spec {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {a b : ℕ} (hab : a % C.length ≠ b % C.length) :
    2 ≤ (cycleSubpath C hC.ne_nil b a).length ∧
      (cycleSubpath C hC.ne_nil b a).length +
        (cycleOpenBetween C hC.ne_nil a b).length = C.length := by
  classical
  have hpos := hC.isDirectedPath.length_pos
  have hne0 : cyclicDist C.length b a ≠ 0 := fun hz ↦
    hab ((cyclicDist_eq_zero_iff hpos b a).mp hz).symm
  have hlen : 2 ≤ (cycleSubpath C hC.ne_nil b a).length := by
    rw [cycleSubpath_length_cyclicDist]; omega
  have hdisj := cycleSubpath_disjoint_cycleOpenBetween hC.nodup hC.ne_nil hab
  have hunion := cycleSubpath_union_cycleOpenBetween hC.nodup hC.ne_nil hab
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, List.toFinset_card_of_nodup (cycleSubpath_nodup hC.nodup hC.ne_nil b a),
    List.toFinset_card_of_nodup (cycleOpenBetween_nodup hC.nodup hC.ne_nil a b),
    List.toFinset_card_of_nodup hC.nodup] at hc
  exact ⟨hlen, hc.symm⟩

/-- Expresses `univ \ C.toFinset` as the disjoint `biUnion` of `A_part`, with matching card
and degree sums. -/
theorem degreeOn_sdiff_eq_sum_part [Fintype V] [DecidableEq V] {D : Digraph V}
    {C : List V} (hC_nd : C.Nodup) {h : ℕ} {A_part : Fin h → Finset V}
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part)) :
    (Finset.univ \ C.toFinset) = Finset.univ.biUnion A_part ∧
      (∑ i : Fin h, #(A_part i)) = Fintype.card V - C.length ∧
      ∀ x : V, D.degreeOn (Finset.univ \ C.toFinset) x =
        ∑ i : Fin h, D.degreeOn (A_part i) x := by
  have hA_eq : Finset.univ \ C.toFinset = Finset.univ.biUnion A_part := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and,
      Finset.mem_biUnion, hpart_mem]
  have hcardA : (Finset.univ \ C.toFinset).card = Fintype.card V - C.length := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      List.toFinset_card_of_nodup hC_nd]
  have hsum_card : (∑ i : Fin h, #(A_part i)) = Fintype.card V - C.length := by
    rw [← hcardA, hA_eq, Finset.card_biUnion (hdisj.set_pairwise _)]
  refine ⟨hA_eq, hsum_card, fun x ↦ ?_⟩
  rw [hA_eq, degreeOn_biUnion_pairwiseDisjoint D Finset.univ A_part (hdisj.set_pairwise _) x]

/-- Component-wise upper bound on `D.degreeOn (univ \ C.toFinset) z` for `z ∈ A_part k`. -/
theorem degreeOn_A_le_at_comp [Fintype V] [DecidableEq V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hC_nd : C.Nodup) {h : ℕ} {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    {k : Fin h} {z : V} (hz : z ∈ A_part k) :
    D.degreeOn (Finset.univ \ C.toFinset) z ≤
        ∑ i : Fin h, (if i = k then 2 * (#(A_part k) - 1) else #(A_part i)) ∧
      ∑ i : Fin h, (if i = k then 2 * (#(A_part k) - 1) else #(A_part i)) + 2 =
        #(Finset.univ \ C.toFinset) + #(A_part k) := by
  obtain ⟨_, hsum_card, hdegA_sum⟩ := degreeOn_sdiff_eq_sum_part hC_nd hpart_mem hdisj
  have hcardA : #(Finset.univ \ C.toFinset) = Fintype.card V - C.length := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      List.toFinset_card_of_nodup hC_nd]
  have hterm : ∀ i : Fin h,
      D.degreeOn (A_part i) z ≤ if i = k then 2 * (#(A_part k) - 1) else #(A_part i) := by
    intro i; rcases lt_trichotomy i k with hlt | rfl | hgt
    · simp only [ne_of_lt hlt, ↓reduceIte]
      exact degreeOn_le_card_of_not_adj_out D fun w hw ↦ hno_back i k hlt z hz w hw
    · simp only [↓reduceIte]; exact D.degreeOn_le_two_mul_card_sub_one hloop hz
    · simp only [ne_of_gt hgt, ↓reduceIte]
      exact degreeOn_le_card_of_not_adj_in D fun w hw ↦ hno_back k i hgt w hw z hz
  have hsum_le : D.degreeOn (Finset.univ \ C.toFinset) z ≤
      ∑ i : Fin h, (if i = k then 2 * (#(A_part k) - 1) else #(A_part i)) := by
    rw [hdegA_sum z]; exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hk_pos : 1 ≤ #(A_part k) := Finset.card_pos.mpr (hAne k)
  have hite : ∀ i : Fin h,
      (if i = k then 2 * (#(A_part k) - 1) else #(A_part i)) + (if i = k then 2 else 0) =
        #(A_part i) + (if i = k then #(A_part k) else 0) := fun i ↦ by
    split_ifs with hEq
    · subst hEq; omega
    · omega
  have hs := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hite i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ k (fun _ ↦ 2),
    Finset.sum_ite_eq' Finset.univ k (fun _ ↦ #(A_part k)), hsum_card] at hs
  simp only [Finset.mem_univ, ↓reduceIte] at hs
  exact ⟨hsum_le, by omega⟩

/-- Maximum-length `(x_b, x_a)`-path `Q` containing `C[x_b, x_a]` inside `C`, yielding
equation `(5)` on vertices of `C \ V(Q) ⊆ B_k`. -/
theorem exists_max_ba_subpath_outside_deg [DecidableEq V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {h : ℕ} {A_part : Fin h → Finset V}
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    {l q : Fin h} (hlq : l ≤ q) {a b : ℕ} (hab : a % C.length ≠ b % C.length)
    {u v : V} (hu : u ∈ A_part l) (hv : v ∈ A_part q)
    (hxu : D.Adj (cycleGet C hC.ne_nil a) u) (hvx : D.Adj v (cycleGet C hC.ne_nil b)) :
    ∃ Q : List V,
      D.IsDirectedPathFromTo Q (cycleGet C hC.ne_nil b) (cycleGet C hC.ne_nil a) ∧
      (cycleSubpath C hC.ne_nil b a).toFinset ⊆ Q.toFinset ∧
      Q.toFinset ⊆ C.toFinset ∧
      (∀ Q' : List V,
        D.IsDirectedPathFromTo Q' (cycleGet C hC.ne_nil b) (cycleGet C hC.ne_nil a) →
        (cycleSubpath C hC.ne_nil b a).toFinset ⊆ Q'.toFinset →
        Q'.toFinset ⊆ C.toFinset → Q'.length ≤ Q.length) ∧
      (C.toFinset \ Q.toFinset) ⊆ (cycleOpenBetween C hC.ne_nil a b).toFinset ∧
      1 ≤ #(C.toFinset \ Q.toFinset) ∧
      Q.length + #(C.toFinset \ Q.toFinset) = C.length ∧
      ∀ y ∈ C.toFinset \ Q.toFinset,
        D.degreeOn Q.toFinset y ≤ Q.length + 1 ∧
        D.degreeOn C.toFinset y ≤ C.length + #(C.toFinset \ Q.toFinset) - 1 := by
  classical
  let P := cycleSubpath C hC.ne_nil b a
  let B := cycleOpenBetween C hC.ne_nil a b
  let xa := cycleGet C hC.ne_nil a
  let xb := cycleGet C hC.ne_nil b
  have hP := cycleSubpath_isDirectedPathFromTo hC b a
  have hPsub : P.toFinset ⊆ C.toFinset := fun w hw ↦
    List.mem_toFinset.mpr (cycleSubpath_subset hC.ne_nil b a w (List.mem_toFinset.mp hw))
  let S_len : Finset ℕ := (Finset.range (C.length + 1)).filter fun n ↦
    ∃ Q : List V, Q.length = n ∧ D.IsDirectedPathFromTo Q xb xa ∧
      P.toFinset ⊆ Q.toFinset ∧ Q.toFinset ⊆ C.toFinset
  have hPlen_le : P.length ≤ C.length := by
    have hc := Finset.card_le_card hPsub
    rwa [List.toFinset_card_of_nodup hP.1.nodup, List.toFinset_card_of_nodup hC.nodup] at hc
  have hSne : S_len.Nonempty := ⟨P.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), P, rfl, hP, subset_rfl, hPsub⟩⟩
  have hm_mem := Finset.max'_mem S_len hSne
  obtain ⟨Q, hQlen_eq, hQ, hPQ, hQC⟩ := (Finset.mem_filter.mp hm_mem).2
  have hQmax : ∀ Q' : List V, D.IsDirectedPathFromTo Q' xb xa →
      P.toFinset ⊆ Q'.toFinset → Q'.toFinset ⊆ C.toFinset → Q'.length ≤ Q.length := by
    intro Q' hQ' hPQ' hQ'C
    have hQ'le : Q'.length ≤ C.length := by
      have hc := Finset.card_le_card hQ'C
      rwa [List.toFinset_card_of_nodup hQ'.1.nodup, List.toFinset_card_of_nodup hC.nodup] at hc
    have hmem' : Q'.length ∈ S_len := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Q', rfl, hQ', hPQ', hQ'C⟩
    have hle := Finset.le_max' S_len Q'.length hmem'
    omega
  obtain ⟨R, hR, hRA⟩ := exists_directedPathFromTo_in_A_of_le hdisj hsc hstep hlq hu hv
  have hRC : ∀ w ∈ R, w ∉ C := fun w hw ↦ by
    obtain ⟨j, _, _, hwj⟩ := hRA w hw; exact (hpart_mem w).mpr ⟨j, hwj⟩
  have hQR_disj : List.Disjoint Q R := fun w hwQ hwR ↦
    hRC w hwR (List.mem_toFinset.mp (hQC (List.mem_toFinset.mpr hwQ)))
  have hQR_cyc : D.IsDirectedCycle (Q ++ R) :=
    isDirectedCycle_of_isDirectedPathFromTo
      (isDirectedPathFromTo_append_of_adj hQ hR hQR_disj hxu) hvx
  have hQR_le := hmax (Q ++ R) hQR_cyc
  have hRpos := hR.1.length_pos
  have hQlt : Q.length < C.length := by rw [List.length_append] at hQR_le; omega
  let Y := C.toFinset \ Q.toFinset
  have hYC_card : #Y + Q.length = C.length := by
    have hc := Finset.card_sdiff_add_card_eq_card hQC
    rwa [List.toFinset_card_of_nodup hQ.1.nodup, List.toFinset_card_of_nodup hC.nodup] at hc
  have hY1 : 1 ≤ #Y := by omega
  have hYB : Y ⊆ B.toFinset := by
    intro y hy
    have hyC := (Finset.mem_sdiff.mp hy).1
    have hyQ := (Finset.mem_sdiff.mp hy).2
    rw [← cycleSubpath_union_cycleOpenBetween hC.nodup hC.ne_nil hab, Finset.mem_union] at hyC
    exact hyC.resolve_left fun hyP ↦ hyQ (hPQ hyP)
  refine ⟨Q, hQ, hPQ, hQC, hQmax, hYB, hY1, by dsimp only [Y] at hYC_card; omega, fun y hyY ↦ ?_⟩
  have hyQ : y ∉ Q := fun h ↦ (Finset.mem_sdiff.mp hyY).2 (List.mem_toFinset.mpr h)
  have hyC : y ∈ C.toFinset := (Finset.mem_sdiff.mp hyY).1
  have hnoins : ∀ i : Fin (Q.length - 1),
      ¬ (D.Adj (Q[i.val]'(by omega)) y ∧ D.Adj y (Q[i.val + 1]'(by omega))) := by
    intro i ⟨h1, h2⟩
    obtain ⟨Q', hQ', hQ'len, hQ'mem⟩ := insert_into_directedPathFromTo hQ hyQ i h1 h2
    have hPQ' : P.toFinset ⊆ Q'.toFinset := fun w hw ↦
      List.mem_toFinset.mpr ((hQ'mem w).mpr (.inl (List.mem_toFinset.mp (hPQ hw))))
    have hQ'C : Q'.toFinset ⊆ C.toFinset := fun w hw ↦ by
      rcases (hQ'mem w).mp (List.mem_toFinset.mp hw) with hwQ | rfl
      · exact hQC (List.mem_toFinset.mpr hwQ)
      · exact hyC
    have hle := hQmax Q' hQ' hPQ' hQ'C
    omega
  have hdegQ : D.degreeOn Q.toFinset y ≤ Q.length + 1 :=
    degreeOn_directedPath_le_add_one hQ.1 hyQ hnoins
  have hdegY : D.degreeOn Y y ≤ 2 * (#Y - 1) :=
    D.degreeOn_le_two_mul_card_sub_one hloop hyY
  have hunionQY : Q.toFinset ∪ Y = C.toFinset := Finset.union_sdiff_of_subset hQC
  have hsplit : D.degreeOn C.toFinset y = D.degreeOn Q.toFinset y + D.degreeOn Y y := by
    rw [← hunionQY, degreeOn_union_disjoint D disjoint_sdiff_self_right y]
  dsimp only [Y] at hdegY hsplit hYC_card hY1
  exact ⟨hdegQ, by omega⟩

/-- A vertex `z ∉ C` with no arcs to/from `B_k` cannot be inserted into `C[x_b, x_a]` and
satisfies `d(z, C) ≤ |C| - |B_k| + 1`. -/
theorem not_insert_ba_and_degreeOn_cycle_le [DecidableEq V] {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {a b : ℕ} (hab : a % C.length ≠ b % C.length) {z : V} (hzC : z ∉ C)
    (hzB : ∀ y ∈ cycleOpenBetween C hC.ne_nil a b, ¬ D.Adj y z ∧ ¬ D.Adj z y) :
    (∀ i : Fin ((cycleSubpath C hC.ne_nil b a).length - 1),
      ¬ (D.Adj ((cycleSubpath C hC.ne_nil b a)[i.val]'(
          Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))) z ∧
        D.Adj z ((cycleSubpath C hC.ne_nil b a)[i.val + 1]'(
          Nat.add_lt_of_lt_sub i.isLt)))) ∧
      D.degreeOn (cycleSubpath C hC.ne_nil b a).toFinset z ≤
        (cycleSubpath C hC.ne_nil b a).length + 1 ∧
      D.degreeOn C.toFinset z = D.degreeOn (cycleSubpath C hC.ne_nil b a).toFinset z ∧
      D.degreeOn C.toFinset z ≤ C.length - (cycleOpenBetween C hC.ne_nil a b).length + 1 := by
  let P := cycleSubpath C hC.ne_nil b a
  let B := cycleOpenBetween C hC.ne_nil a b
  have hP := cycleSubpath_isDirectedPathFromTo hC b a
  obtain ⟨_, hPBlen⟩ := cycleSubpath_ba_length_spec hC hab
  have hzP : z ∉ P := fun h ↦ hzC (cycleSubpath_subset hC.ne_nil b a z h)
  have hnoins : ∀ i : Fin (P.length - 1),
      ¬ (D.Adj (P[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))) z ∧
        D.Adj z (P[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) := by
    intro i ⟨h1, h2⟩
    obtain ⟨P', hP', hP'len, hP'mem⟩ := insert_into_directedPathFromTo hP hzP i h1 h2
    have hP'B : ∀ w ∈ P', w ∉ B := fun w hw hwB ↦ by
      rcases (hP'mem w).mp hw with hwP | rfl
      · exact Finset.disjoint_left.mp
          (cycleSubpath_disjoint_cycleOpenBetween hC.nodup hC.ne_nil hab)
          (List.mem_toFinset.mpr hwP) (List.mem_toFinset.mpr hwB)
      · exact hzC (cycleOpenBetween_subset hC.ne_nil a b w hwB)
    obtain ⟨C', hC', hC'len⟩ := exists_isDirectedCycle_of_replace_cycleSubpath_ba hC hab hP' hP'B
    have hle := hmax C' hC'
    omega
  have hdegP : D.degreeOn P.toFinset z ≤ P.length + 1 :=
    degreeOn_directedPath_le_add_one hP.1 hzP hnoins
  have hdegB : D.degreeOn B.toFinset z = 0 :=
    degreeOn_eq_zero_of_not_adj D fun y hy ↦ (hzB y (List.mem_toFinset.mp hy)).symm
  have hsplit : D.degreeOn C.toFinset z = D.degreeOn P.toFinset z := by
    rw [← cycleSubpath_union_cycleOpenBetween hC.nodup hC.ne_nil hab,
      degreeOn_union_disjoint D (cycleSubpath_disjoint_cycleOpenBetween hC.nodup hC.ne_nil hab),
      hdegB, add_zero]
  refine ⟨hnoins, hdegP, hsplit, ?_⟩
  dsimp only [P, B] at hdegP hsplit
  omega

end ClaimOneHelpers

/-! ### Claim 1 (`main.tex` lines 251–301) -/

section ClaimOne

variable {V : Type*}

/-- **Claim 1** (`main.tex` lines 251–301): if `u ∈ A_l`, `v ∈ A_q`, `l ≤ k ≤ q`, `x_a ≠ x_b`,
`x_a u, v x_b ∈ E(D)`, and `E(B_k → A_{≤k}) = E(A_{≥k} → B_k) = ∅`, then `|B_k| ≥ 1`, `l = k = q`,
`D⟨A_k⟩` and `D⟨B_k⟩` are complete, the cycle and total degree formulas hold, `|A_k| ≤ |B_k|`,
`A_{<k} → A_k ∪ B_k → A_{>k}`, `x_a → A_k ∪ B_k → x_b`, and no vertex of `A_k ∪ B_k` can be
inserted into `C[x_b, x_a]`. -/
theorem theoremD_claim1 [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    {h : ℕ} {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    {l k q : Fin h} (hlk : l ≤ k) (hkq : k ≤ q)
    {a b : ℕ} (hab : a % C.length ≠ b % C.length)
    {u v : V} (hu : u ∈ A_part l) (hv : v ∈ A_part q)
    (hxu : D.Adj (cycleGet C hC.ne_nil a) u) (hvx : D.Adj v (cycleGet C hC.ne_nil b))
    (hBout : ∀ y ∈ cycleOpenBetween C hC.ne_nil a b, ∀ j ≤ k, ∀ z ∈ A_part j, ¬ D.Adj y z)
    (hBin : ∀ y ∈ cycleOpenBetween C hC.ne_nil a b,
      ∀ j : Fin h, k ≤ j → ∀ z ∈ A_part j, ¬ D.Adj z y) :
    1 ≤ (cycleOpenBetween C hC.ne_nil a b).length ∧
      l = k ∧
      k = q ∧
      D.IsCompleteOn (A_part k : Set V) ∧
      D.IsCompleteOn {v : V | v ∈ cycleOpenBetween C hC.ne_nil a b} ∧
      (∀ y ∈ cycleOpenBetween C hC.ne_nil a b,
        D.degreeOn (by classical exact C.toFinset) y =
          C.length + (cycleOpenBetween C hC.ne_nil a b).length - 1) ∧
      (∀ z ∈ A_part k,
        D.degreeOn (by classical exact C.toFinset) z =
          C.length - (cycleOpenBetween C hC.ne_nil a b).length + 1) ∧
      (∀ z ∈ A_part k, D.totalDegree z ≤ Fintype.card V - 1) ∧
      #(A_part k) ≤ (cycleOpenBetween C hC.ne_nil a b).length ∧
      (∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil a b) →
        D.Adj (cycleGet C hC.ne_nil a) w ∧ D.Adj w (cycleGet C hC.ne_nil b)) ∧
      (∀ j : Fin h, j < k → ∀ u' ∈ A_part j,
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil a b) → D.Adj u' w) ∧
      (∀ j : Fin h, k < j →
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil a b) →
          ∀ v' ∈ A_part j, D.Adj w v') ∧
      (∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil a b) →
        ∀ i : Fin ((cycleSubpath C hC.ne_nil b a).length - 1),
          ¬ (D.Adj ((cycleSubpath C hC.ne_nil b a)[i.val]'(
              Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))) w ∧
            D.Adj w ((cycleSubpath C hC.ne_nil b a)[i.val + 1]'(
              Nat.add_lt_of_lt_sub i.isLt)))) := by
  classical
  let P := cycleSubpath C hC.ne_nil b a
  let B := cycleOpenBetween C hC.ne_nil a b
  let xa := cycleGet C hC.ne_nil a
  let xb := cycleGet C hC.ne_nil b
  let A := Finset.univ \ C.toFinset
  have hP : D.IsDirectedPathFromTo P xb xa := cycleSubpath_isDirectedPathFromTo hC b a
  have hBnd : B.Nodup := cycleOpenBetween_nodup hC.nodup hC.ne_nil a b
  have hPBlen : P.length + B.length = C.length := (cycleSubpath_ba_length_spec hC hab).2
  have hB_le_C : B.length ≤ C.length := by omega
  obtain ⟨hA_eq, hsum_card, hdegA_sum⟩ := degreeOn_sdiff_eq_sum_part hC.nodup hpart_mem hdisj
  obtain ⟨Q, hQ, hPQ, hQC, hQmax, hYB, hY1, hQYlen, hYdeg⟩ :=
    exists_max_ba_subpath_outside_deg hloop hC hmax hpart_mem hdisj hsc hstep (hlk.trans hkq)
      hab hu hv hxu hvx
  let Y := C.toFinset \ Q.toFinset
  have hYleB : #Y ≤ B.length := by
    have hc := Finset.card_le_card hYB
    rwa [List.toFinset_card_of_nodup hBnd] at hc
  have hB1 : 1 ≤ B.length := le_trans hY1 hYleB
  have hBk_pos : 1 ≤ #(A_part k) := Finset.card_pos.mpr (hAne k)
  have hBk_le_A : #(A_part k) ≤ #A := by
    change #(A_part k) ≤ #(Finset.univ \ C.toFinset)
    rw [hA_eq]
    exact Finset.card_le_card (Finset.subset_biUnion_of_mem A_part (Finset.mem_univ k))
  have hCm_le : C.length ≤ Fintype.card V := hC.nodup.length_le_card
  have hC_pos : 1 ≤ C.length := hC.isDirectedPath.length_pos
  have hA_card : #A = Fintype.card V - C.length := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      List.toFinset_card_of_nodup hC.nodup]
  have hy_A_bound : ∀ y ∈ B,
      D.degreeOn A y ≤ ∑ i : Fin h, (if i = k then 0 else #(A_part i)) ∧
      ∑ i : Fin h, (if i = k then 0 else #(A_part i)) + #(A_part k) = #A := by
    intro y hyB
    have hterm : ∀ i : Fin h, D.degreeOn (A_part i) y ≤ if i = k then 0 else #(A_part i) := by
      intro i; rcases lt_trichotomy i k with hlt | rfl | hgt
      · simp only [ne_of_lt hlt, ↓reduceIte]
        exact degreeOn_le_card_of_not_adj_out D fun w hw ↦ hBout y hyB i (le_of_lt hlt) w hw
      · simp only [↓reduceIte]
        exact le_of_eq (degreeOn_eq_zero_of_not_adj D fun w hw ↦
          ⟨hBout y hyB i le_rfl w hw, hBin y hyB i le_rfl w hw⟩)
      · simp only [ne_of_gt hgt, ↓reduceIte]
        exact degreeOn_le_card_of_not_adj_in D fun w hw ↦ hBin y hyB i (le_of_lt hgt) w hw
    have hsum_le : D.degreeOn A y ≤ ∑ i : Fin h, (if i = k then 0 else #(A_part i)) := by
      change D.degreeOn (Finset.univ \ C.toFinset) y ≤ _
      rw [hdegA_sum y]; exact Finset.sum_le_sum fun i _ ↦ hterm i
    have hsum_eq : ∑ i : Fin h, (if i = k then 0 else #(A_part i)) + #(A_part k) = #A := by
      have hite : ∀ i : Fin h, (if i = k then 0 else #(A_part i)) +
          (if i = k then #(A_part k) else 0) = #(A_part i) := fun i ↦ by
        split_ifs with hEq <;> simp [hEq]
      have hs := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hite i
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k (fun _ ↦ #(A_part k)),
        hsum_card] at hs
      simp only [Finset.mem_univ, ↓reduceIte] at hs
      omega
    exact ⟨hsum_le, hsum_eq⟩
  have hpair_eq : ∀ y ∈ Y, ∀ z ∈ A_part k,
      #Y = B.length ∧
      D.degreeOn Q.toFinset y = Q.length + 1 ∧
      D.degreeOn Y y = 2 * (#Y - 1) ∧
      D.degreeOn C.toFinset y = C.length + B.length - 1 ∧
      D.degreeOn A y = ∑ i : Fin h, (if i = k then 0 else #(A_part i)) ∧
      D.degreeOn C.toFinset z = C.length - B.length + 1 ∧
      D.degreeOn A z = ∑ i : Fin h, (if i = k then 2 * (#(A_part k) - 1) else #(A_part i)) := by
    intro y hyY z hz
    have hyB : y ∈ B := List.mem_toFinset.mp (hYB hyY)
    have hzC : z ∉ C := (hpart_mem z).mpr ⟨k, hz⟩
    have hyC : y ∈ C := List.mem_toFinset.mp (Finset.mem_sdiff.mp hyY).1
    have hyz : y ≠ z := fun hEq ↦ hzC (hEq ▸ hyC)
    have hM := hmey hyz (hBout y hyB k le_rfl z hz) (hBin y hyB k le_rfl z hz)
    have hty : D.totalDegree y = D.degreeOn C.toFinset y + D.degreeOn A y :=
      totalDegree_eq_degreeOn_add_compl D C.toFinset y
    have htz : D.totalDegree z = D.degreeOn C.toFinset z + D.degreeOn A z :=
      totalDegree_eq_degreeOn_add_compl D C.toFinset z
    obtain ⟨hdegQy, hdegCy⟩ := hYdeg y hyY
    have hdegYy : D.degreeOn Y y ≤ 2 * (#Y - 1) :=
      D.degreeOn_le_two_mul_card_sub_one hloop hyY
    have hunionQY : Q.toFinset ∪ Y = C.toFinset := Finset.union_sdiff_of_subset hQC
    have hsplit_y : D.degreeOn C.toFinset y = D.degreeOn Q.toFinset y + D.degreeOn Y y := by
      rw [← hunionQY, degreeOn_union_disjoint D disjoint_sdiff_self_right y]
    obtain ⟨_, hdegPz, hCz_split, hdegCz⟩ := not_insert_ba_and_degreeOn_cycle_le hC hmax hab hzC
      fun y' hy' ↦ ⟨hBout y' hy' k le_rfl z hz, hBin y' hy' k le_rfl z hz⟩
    obtain ⟨hyA_le, hyA_sum⟩ := hy_A_bound y hyB
    obtain ⟨hzA_le, hzA_sum⟩ := degreeOn_A_le_at_comp hloop hC.nodup hAne hpart_mem hdisj
      hno_back hz
    change D.degreeOn A z ≤ _ at hzA_le
    change _ + 2 = #A + #(A_part k) at hzA_sum
    change D.degreeOn C.toFinset y ≤ C.length + #Y - 1 at hdegCy
    change Q.length + #Y = C.length at hQYlen
    change D.degreeOn C.toFinset z ≤ C.length - B.length + 1 at hdegCz
    have hY_eq : #Y = B.length := by omega
    refine ⟨hY_eq, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hY1
  obtain ⟨z₀, hz₀⟩ := hAne k
  have hY_eq_Blen : #Y = B.length := (hpair_eq y₀ hy₀ z₀ hz₀).1
  have hQlen_eq_P : Q.length = P.length := by
    change Q.length + #Y = C.length at hQYlen
    omega
  have hPQ_eq : P.toFinset = Q.toFinset := Finset.eq_of_subset_of_card_le hPQ (by
    rw [List.toFinset_card_of_nodup hQ.1.nodup,
      List.toFinset_card_of_nodup hP.1.nodup, hQlen_eq_P])
  have hQP_fin : Q.toFinset = P.toFinset := hPQ_eq.symm
  have hY_eq_B : Y = B.toFinset := by
    refine Finset.eq_of_subset_of_card_le hYB ?_
    rw [List.toFinset_card_of_nodup hBnd, hY_eq_Blen]
  have hB_comp : D.IsCompleteOn {v : V | v ∈ B} := fun y₁ hy₁ y₂ hy₂ hne ↦ by
    have hdegY := (hpair_eq y₁ (hY_eq_B ▸ List.mem_toFinset.mpr hy₁) z₀ hz₀).2.2.1
    rw [hY_eq_B] at hdegY
    exact (adj_both_of_mem_of_degreeOn_eq_two_mul_card_sub_one hloop
      (List.mem_toFinset.mpr hy₁) hdegY (List.mem_toFinset.mpr hy₂) hne.symm).1
  have hA_comp : D.IsCompleteOn (A_part k : Set V) := fun z₁ hz₁ z₂ hz₂ hne ↦ by
    have hdegAk := (hpair_eq y₀ hy₀ z₁ hz₁).2.2.2.2.2.2
    have hsum_eq : ∑ i : Fin h, D.degreeOn (A_part i) z₁ =
        ∑ i : Fin h, (if i = k then 2 * (#(A_part k) - 1) else #(A_part i)) := by
      change D.degreeOn (Finset.univ \ C.toFinset) z₁ = _ at hdegAk
      rwa [← hdegA_sum z₁]
    have hle_i : ∀ i ∈ Finset.univ,
        D.degreeOn (A_part i) z₁ ≤ if i = k then 2 * (#(A_part k) - 1) else #(A_part i) := by
      intro i _; rcases lt_trichotomy i k with hlt | rfl | hgt
      · simp only [ne_of_lt hlt, ↓reduceIte]
        exact degreeOn_le_card_of_not_adj_out D fun w hw ↦ hno_back i k hlt z₁ hz₁ w hw
      · simp only [↓reduceIte]; exact D.degreeOn_le_two_mul_card_sub_one hloop hz₁
      · simp only [ne_of_gt hgt, ↓reduceIte]
        exact degreeOn_le_card_of_not_adj_in D fun w hw ↦ hno_back k i hgt w hw z₁ hz₁
    have heq_k := (Finset.sum_eq_sum_iff_of_le hle_i).mp hsum_eq k (Finset.mem_univ k)
    simp only [↓reduceIte] at heq_k
    exact (adj_both_of_mem_of_degreeOn_eq_two_mul_card_sub_one hloop hz₁ heq_k hz₂ hne.symm).1
  have hB_deg : ∀ y ∈ B, D.degreeOn C.toFinset y = C.length + B.length - 1 := fun y hy ↦
    (hpair_eq y (hY_eq_B ▸ List.mem_toFinset.mpr hy) z₀ hz₀).2.2.2.1
  have hA_deg : ∀ z ∈ A_part k, D.degreeOn C.toFinset z = C.length - B.length + 1 := fun z hz ↦
    (hpair_eq y₀ hy₀ z hz).2.2.2.2.2.1
  have hprev : ∀ j : Fin h, j < k → ∀ u' ∈ A_part j,
      ∀ w, (w ∈ A_part k ∨ w ∈ B) → D.Adj u' w := by
    intro j hj u' hu' w hw
    rcases hw with hwA | hwB
    · have hdegAk := (hpair_eq y₀ hy₀ w hwA).2.2.2.2.2.2
      change D.degreeOn (Finset.univ \ C.toFinset) w = _ at hdegAk
      rw [hdegA_sum w] at hdegAk
      have hle_i : ∀ i ∈ Finset.univ,
          D.degreeOn (A_part i) w ≤ if i = k then 2 * (#(A_part k) - 1) else #(A_part i) := by
        intro i _; rcases lt_trichotomy i k with hlt | rfl | hgt
        · simp only [ne_of_lt hlt, ↓reduceIte]
          exact degreeOn_le_card_of_not_adj_out D fun x hx ↦ hno_back i k hlt w hwA x hx
        · simp only [↓reduceIte]; exact D.degreeOn_le_two_mul_card_sub_one hloop hwA
        · simp only [ne_of_gt hgt, ↓reduceIte]
          exact degreeOn_le_card_of_not_adj_in D fun x hx ↦ hno_back k i hgt x hx w hwA
      have heq_j := (Finset.sum_eq_sum_iff_of_le hle_i).mp hdegAk j (Finset.mem_univ j)
      simp only [ne_of_lt hj, ↓reduceIte] at heq_j
      exact forall_adj_in_of_degreeOn_eq_card D
        (fun x hx ↦ hno_back j k hj w hwA x hx) heq_j u' hu'
    · have hdegAy := (hpair_eq w (hY_eq_B ▸ List.mem_toFinset.mpr hwB) z₀ hz₀).2.2.2.2.1
      change D.degreeOn (Finset.univ \ C.toFinset) w = _ at hdegAy
      rw [hdegA_sum w] at hdegAy
      have hle_i : ∀ i ∈ Finset.univ,
          D.degreeOn (A_part i) w ≤ if i = k then 0 else #(A_part i) := by
        intro i _; rcases lt_trichotomy i k with hlt | rfl | hgt
        · simp only [ne_of_lt hlt, ↓reduceIte]
          exact degreeOn_le_card_of_not_adj_out D fun x hx ↦ hBout w hwB i (le_of_lt hlt) x hx
        · simp only [↓reduceIte]
          exact le_of_eq (degreeOn_eq_zero_of_not_adj D fun x hx ↦
            ⟨hBout w hwB i le_rfl x hx, hBin w hwB i le_rfl x hx⟩)
        · simp only [ne_of_gt hgt, ↓reduceIte]
          exact degreeOn_le_card_of_not_adj_in D fun x hx ↦ hBin w hwB i (le_of_lt hgt) x hx
      have heq_j := (Finset.sum_eq_sum_iff_of_le hle_i).mp hdegAy j (Finset.mem_univ j)
      simp only [ne_of_lt hj, ↓reduceIte] at heq_j
      exact forall_adj_in_of_degreeOn_eq_card D
        (fun x hx ↦ hBout w hwB j (le_of_lt hj) x hx) heq_j u' hu'
  have hnext : ∀ j : Fin h, k < j →
      ∀ w, (w ∈ A_part k ∨ w ∈ B) → ∀ v' ∈ A_part j, D.Adj w v' := by
    intro j hj w hw v' hv'
    rcases hw with hwA | hwB
    · have hdegAk := (hpair_eq y₀ hy₀ w hwA).2.2.2.2.2.2
      change D.degreeOn (Finset.univ \ C.toFinset) w = _ at hdegAk
      rw [hdegA_sum w] at hdegAk
      have hle_i : ∀ i ∈ Finset.univ,
          D.degreeOn (A_part i) w ≤ if i = k then 2 * (#(A_part k) - 1) else #(A_part i) := by
        intro i _; rcases lt_trichotomy i k with hlt | rfl | hgt
        · simp only [ne_of_lt hlt, ↓reduceIte]
          exact degreeOn_le_card_of_not_adj_out D fun x hx ↦ hno_back i k hlt w hwA x hx
        · simp only [↓reduceIte]; exact D.degreeOn_le_two_mul_card_sub_one hloop hwA
        · simp only [ne_of_gt hgt, ↓reduceIte]
          exact degreeOn_le_card_of_not_adj_in D fun x hx ↦ hno_back k i hgt x hx w hwA
      have heq_j := (Finset.sum_eq_sum_iff_of_le hle_i).mp hdegAk j (Finset.mem_univ j)
      simp only [ne_of_gt hj, ↓reduceIte] at heq_j
      exact forall_adj_out_of_degreeOn_eq_card D
        (fun x hx ↦ hno_back k j hj x hx w hwA) heq_j v' hv'
    · have hdegAy := (hpair_eq w (hY_eq_B ▸ List.mem_toFinset.mpr hwB) z₀ hz₀).2.2.2.2.1
      change D.degreeOn (Finset.univ \ C.toFinset) w = _ at hdegAy
      rw [hdegA_sum w] at hdegAy
      have hle_i : ∀ i ∈ Finset.univ,
          D.degreeOn (A_part i) w ≤ if i = k then 0 else #(A_part i) := by
        intro i _; rcases lt_trichotomy i k with hlt | rfl | hgt
        · simp only [ne_of_lt hlt, ↓reduceIte]
          exact degreeOn_le_card_of_not_adj_out D fun x hx ↦ hBout w hwB i (le_of_lt hlt) x hx
        · simp only [↓reduceIte]
          exact le_of_eq (degreeOn_eq_zero_of_not_adj D fun x hx ↦
            ⟨hBout w hwB i le_rfl x hx, hBin w hwB i le_rfl x hx⟩)
        · simp only [ne_of_gt hgt, ↓reduceIte]
          exact degreeOn_le_card_of_not_adj_in D fun x hx ↦ hBin w hwB i (le_of_lt hgt) x hx
      have heq_j := (Finset.sum_eq_sum_iff_of_le hle_i).mp hdegAy j (Finset.mem_univ j)
      simp only [ne_of_gt hj, ↓reduceIte] at heq_j
      exact forall_adj_out_of_degreeOn_eq_card D
        (fun x hx ↦ hBin w hwB j (le_of_lt hj) x hx) heq_j v' hv'
  have hnoins : ∀ w, (w ∈ A_part k ∨ w ∈ B) →
      ∀ i : Fin (P.length - 1),
        ¬ (D.Adj (P[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))) w ∧
          D.Adj w (P[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) := by
    intro w hw i ⟨h1, h2⟩
    rcases hw with hwA | hwB
    · exact (not_insert_ba_and_degreeOn_cycle_le hC hmax hab ((hpart_mem w).mpr ⟨k, hwA⟩)
        fun y' hy' ↦ ⟨hBout y' hy' k le_rfl w hwA, hBin y' hy' k le_rfl w hwA⟩).1 i ⟨h1, h2⟩
    · have hwP : w ∉ P := fun hm ↦ Finset.disjoint_left.mp
        (cycleSubpath_disjoint_cycleOpenBetween hC.nodup hC.ne_nil hab)
        (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hwB)
      obtain ⟨P', hP', hP'len, hP'mem⟩ := insert_into_directedPathFromTo hP hwP i h1 h2
      have hPP' : P.toFinset ⊆ P'.toFinset := fun x hx ↦
        List.mem_toFinset.mpr ((hP'mem x).mpr (.inl (List.mem_toFinset.mp hx)))
      have hP'C : P'.toFinset ⊆ C.toFinset := fun x hx ↦ by
        rcases (hP'mem x).mp (List.mem_toFinset.mp hx) with hxP | rfl
        · exact List.mem_toFinset.mpr (cycleSubpath_subset hC.ne_nil b a x hxP)
        · exact List.mem_toFinset.mpr (cycleOpenBetween_subset hC.ne_nil a b x hwB)
      have hle := (hQmax P' hP' hPP' hP'C).trans_eq hQlen_eq_P
      omega
  have hends : ∀ w, (w ∈ A_part k ∨ w ∈ B) → D.Adj xa w ∧ D.Adj w xb := by
    intro w hw
    have hwP : w ∉ P := by
      rcases hw with hwA | hwB
      · exact fun hm ↦ (hpart_mem w).mpr ⟨k, hwA⟩ (cycleSubpath_subset hC.ne_nil b a w hm)
      · exact fun hm ↦ Finset.disjoint_left.mp
          (cycleSubpath_disjoint_cycleOpenBetween hC.nodup hC.ne_nil hab)
          (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hwB)
    have hdegPw : D.degreeOn P.toFinset w = P.length + 1 := by
      rcases hw with hwA | hwB
      · have hsplit := (not_insert_ba_and_degreeOn_cycle_le hC hmax hab
          ((hpart_mem w).mpr ⟨k, hwA⟩)
          fun y' hy' ↦ ⟨hBout y' hy' k le_rfl w hwA, hBin y' hy' k le_rfl w hwA⟩).2.2.1
        have hdw := hA_deg w hwA
        change D.degreeOn C.toFinset w = D.degreeOn P.toFinset w at hsplit
        omega
      · have hdq := (hpair_eq w (hY_eq_B ▸ List.mem_toFinset.mpr hwB) z₀ hz₀).2.1
        rw [hQP_fin, hQlen_eq_P] at hdq
        exact hdq
    have hadj := adj_endpoints_of_not_insert_of_degreeOn_eq_add_one hP.1 hwP (hnoins w hw) hdegPw
    rw [cycleSubpath_head hC.ne_nil b a hP.1.ne_nil,
      cycleSubpath_getLast hC.nodup hC.ne_nil b a hP.1.ne_nil] at hadj
    exact hadj.symm
  have hBcard : #B.toFinset = B.length := List.toFinset_card_of_nodup hBnd
  obtain ⟨y₁, hy₁, y₂, hy₂, H_B, hHB, hHBlen, hHBmem⟩ :=
    exists_isDirectedPathFromTo_of_isCompleteOn (D := D) (S := B.toFinset)
      (by simpa [List.coe_toFinset] using hB_comp) (by omega)
  rw [hBcard] at hHBlen
  have hy₁B : y₁ ∈ B := List.mem_toFinset.mp hy₁
  have hy₂B : y₂ ∈ B := List.mem_toFinset.mp hy₂
  have hPB_disj : List.Disjoint P H_B := fun w hwP hwH ↦
    Finset.disjoint_left.mp (cycleSubpath_disjoint_cycleOpenBetween hC.nodup hC.ne_nil hab)
      (List.mem_toFinset.mpr hwP) (hHBmem w hwH)
  have hlk_eq : l = k := by
    by_contra hne
    have hlt : l < k := lt_of_le_of_ne hlk hne
    have huy₁ : D.Adj u y₁ := hprev l hlt u hu y₁ (.inr hy₁B)
    have hy₂x : D.Adj y₂ xb := (hends y₂ (.inr hy₂B)).2
    have huP : u ∉ P := fun hm ↦
      (hpart_mem u).mpr ⟨l, hu⟩ (cycleSubpath_subset hC.ne_nil b a u hm)
    have huHB : u ∉ H_B := fun hm ↦ (hpart_mem u).mpr ⟨l, hu⟩
      (cycleOpenBetween_subset hC.ne_nil a b u (List.mem_toFinset.mp (hHBmem u hm)))
    have hcyc := isDirectedCycle_of_isDirectedPathFromTo
      (isDirectedPathFromTo_append_of_adj hP
        (isDirectedPathFromTo_append_of_adj (isDirectedPathFromTo_singleton D u) hHB
          (by simp [huHB]) huy₁)
        (fun w hwP hwR ↦ by
          rcases List.mem_cons.mp hwR with rfl | hwH
          · exact huP hwP
          · exact hPB_disj hwP hwH)
        hxu)
      hy₂x
    have hle := hmax _ hcyc
    simp only [List.length_append, List.length_cons, List.length_nil] at hle
    omega
  have hkq_eq : k = q := by
    by_contra hne
    have hlt : k < q := lt_of_le_of_ne hkq hne
    have hy₂v : D.Adj y₂ v := hnext q hlt y₂ (.inr hy₂B) v hv
    have hxy₁ : D.Adj xa y₁ := (hends y₁ (.inr hy₁B)).1
    have hvP : v ∉ P := fun hm ↦
      (hpart_mem v).mpr ⟨q, hv⟩ (cycleSubpath_subset hC.ne_nil b a v hm)
    have hvHB : v ∉ H_B := fun hm ↦ (hpart_mem v).mpr ⟨q, hv⟩
      (cycleOpenBetween_subset hC.ne_nil a b v (List.mem_toFinset.mp (hHBmem v hm)))
    have hcyc := isDirectedCycle_of_isDirectedPathFromTo
      (isDirectedPathFromTo_append_of_adj hP
        (isDirectedPathFromTo_append_of_adj hHB (isDirectedPathFromTo_singleton D v)
          (by simp [hvHB]) hy₂v)
        (fun w hwP hwR ↦ by
          rcases List.mem_append.mp hwR with hwH | hwV
          · exact hPB_disj hwP hwH
          · rw [List.mem_singleton.mp hwV] at hwP; exact hvP hwP)
        hxy₁)
      hvx
    have hle := hmax _ hcyc
    simp only [List.length_append, List.length_cons, List.length_nil] at hle
    omega
  have hAk_le_Bk : #(A_part k) ≤ B.length := by
    obtain ⟨z₁, hz₁, z₂, hz₂, H_A, hHA, hHAlen, hHAmem⟩ :=
      exists_isDirectedPathFromTo_of_isCompleteOn (D := D) (S := A_part k) hA_comp hBk_pos
    have hPA_disj : List.Disjoint P H_A := fun w hwP hwH ↦
      (hpart_mem w).mpr ⟨k, hHAmem w hwH⟩ (cycleSubpath_subset hC.ne_nil b a w hwP)
    have hcyc := isDirectedCycle_of_isDirectedPathFromTo
      (isDirectedPathFromTo_append_of_adj hP hHA hPA_disj (hends z₁ (.inl hz₁)).1)
      (hends z₂ (.inl hz₂)).2
    have hle := hmax _ hcyc
    rw [List.length_append, hHAlen] at hle
    omega
  have hdeg_tot : ∀ z ∈ A_part k, D.totalDegree z ≤ Fintype.card V - 1 := by
    intro z hz
    have htz : D.totalDegree z = D.degreeOn C.toFinset z + D.degreeOn A z :=
      totalDegree_eq_degreeOn_add_compl D C.toFinset z
    have hCz := hA_deg z hz
    obtain ⟨hAz_le, hAz_sum⟩ := degreeOn_A_le_at_comp hloop hC.nodup hAne hpart_mem hdisj
      hno_back hz
    change D.degreeOn A z ≤ _ at hAz_le
    change _ + 2 = #A + #(A_part k) at hAz_sum
    omega
  exact ⟨hB1, hlk_eq, hkq_eq, hA_comp, hB_comp, hB_deg, hA_deg, hdeg_tot, hAk_le_Bk,
    hends, hprev, hnext, hnoins⟩

end ClaimOne

end Papers.arxiv_1911_05998
