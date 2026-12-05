module

public import Papers.arxiv_1911_05998.Structure
public import Papers.arxiv_1911_05998.UnitIntervalClaims

/-!
# Large-Interval Cycle Lengths and Unit-Interval Setup (`arXiv:1911.05998`)

Formalization of the first half of Statement IV of Theorem D from Section 4 of Samvel Kh.
Darbinyan, *Cycles of many lengths in digraphs with Meyniel-like condition* (`arXiv:1911.05998`,
`main.tex`, lines 457–506), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Large attachment interval (`theoremD_part4_of_two_le_card_B`)**:
   if `2 ≤ |B_k|` for some `k` in an attachment decomposition, then `D` contains directed cycles
   of every length `r ∈ [2, |C|]`.
2. **Unit-interval structure (`unit_interval_three_le_length`, `unit_interval_card_A_eq_one`,
   `unit_interval_x_degree`)**:
   when `|B_k| = 1` for all `k`, `3 ≤ |C|`, every `A_k` is a singleton, `D⟨V \ V(C)⟩` is a
   transitive tournament, and `{x} = A_0` satisfies `d(x, V(C)) = |C|` and `d(x) = |V| - 1`.
3. **Non-adjacent indices, gap paths, and `(18)–(20)` (`nonAdjCycleIndices`, `nonAdjGapPath`,
   `unit_interval_eq18`, `unit_interval_eq19`, `unit_interval_eq20`)**:
   enumerates `N_x := {y ∈ V(C) | E(x, y) = ∅}` along `C`, defines the maximal adjacent gap paths
   `Q_i`, and proves `(18)` (`x_{t_i}^- x, x x_{t_i}^+ ∈ E(D)`), `(19)`
   (`d(x, Q_i) = |Q_i| + 1` with a monotone cut `l_i`), and `(20)` (`d(x_{t_i}, V(C)) = |C|`,
   `d(x_{t_i}) = |V| - 1`, `x_{t_i} → A \ {x}`, `E(A → x_{t_i}) = ∅`).
4. **Single non-adjacent vertex (`theoremD_part4_of_n_eq_one`)**:
   when `|N_x| = 1`, `D` contains directed cycles of every length `r ∈ [2, |C|]`.

## Main declarations

- `Papers.arxiv_1911_05998.theoremD_part4_of_two_le_card_B`
- `Papers.arxiv_1911_05998.unit_interval_three_le_length`,
  `Papers.arxiv_1911_05998.unit_interval_card_A_eq_one`,
  `Papers.arxiv_1911_05998.unit_interval_x_degree`
- `Papers.arxiv_1911_05998.nonAdjCycleIndices`,
  `Papers.arxiv_1911_05998.nonAdjGapPath`
- `Papers.arxiv_1911_05998.unit_interval_eq18`,
  `Papers.arxiv_1911_05998.unit_interval_eq19`,
  `Papers.arxiv_1911_05998.unit_interval_eq20`
- `Papers.arxiv_1911_05998.theoremD_part4_of_n_eq_one`

## Source correspondence

- `main.tex` (`arXiv:1911.05998`, Section 4, lines 457–506):
  - Lines 462–468: `theoremD_part4_of_two_le_card_B`.
  - Lines 470–474: `unit_interval_card_A_eq_one`, `unit_interval_x_degree`.
  - Lines 491–505: `nonAdjCycleIndices`, `nonAdjGapPath`, `unit_interval_eq18`,
    `unit_interval_eq19`, `unit_interval_eq20`.
  - Line 506: `theoremD_part4_of_n_eq_one`.
-/

public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation

section Helpers

variable {V : Type*}

private lemma list_getElem_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) :
    l[i]'hi = l[j]'hj := by subst h; rfl

private lemma isDirectedCycle_cons_of_pathFromTo {D : Digraph V} {Q : List V} {u a b : V}
    (hQ : D.IsDirectedPathFromTo Q b a) (huQ : u ∉ Q) (hub : D.Adj u b) (hau : D.Adj a u) :
    D.IsDirectedCycle (u :: Q) := by
  refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨huQ, hQ.1.nodup⟩, ?_, ?_⟩
  · obtain ⟨q₀, qs, rfl⟩ := List.exists_cons_of_ne_nil hQ.1.ne_nil
    have hq₀ : q₀ = b := by simpa using hQ.2.1
    exact List.isChain_cons_cons.mpr ⟨hq₀ ▸ hub, hQ.1.isChain⟩
  · rw [List.getLast_cons hQ.1.ne_nil, List.head_cons]
    have hgl : Q.getLast hQ.1.ne_nil = a := by
      simpa [List.getLast?_eq_some_getLast hQ.1.ne_nil] using hQ.2.2
    rw [hgl]; exact hau

private lemma degreeOn_le_card_of_forall_not_both (D : Digraph V)
    (S : Finset V) (x : V) (h : ∀ w ∈ S, ¬ D.Adj x w ∨ ¬ D.Adj w x) :
    D.degreeOn S x ≤ #S := by
  classical
  rw [degreeOn_eq_sum]
  calc ∑ w ∈ S, ((if D.Adj x w then 1 else 0) + (if D.Adj w x then 1 else 0))
      ≤ ∑ _w ∈ S, 1 := Finset.sum_le_sum fun w hw ↦ by
        rcases h w hw with h1 | h2 <;>
          [by_cases h' : D.Adj w x <;> simp [h1, h']; by_cases h' : D.Adj x w <;> simp [h2, h']]
    _ = #S := by simp

private lemma split_path_at_nonadj [DecidableEq V] {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) {k : ℕ} (hk : k < P.length) {z : V}
    (hn1 : ¬ D.Adj z (P[k]'hk)) (hn2 : ¬ D.Adj (P[k]'hk) z) :
    D.degreeOn (P.take k).toFinset z + D.degreeOn (P.drop (k + 1)).toFinset z =
      D.degreeOn P.toFinset z := by
  let P₁ := P.take k; let P₂ := P.drop (k + 1)
  have hdisj : Disjoint P₁.toFinset P₂.toFinset := by
    rw [Finset.disjoint_left]; intro w hw1 hw2; rw [List.mem_toFinset] at hw1 hw2
    obtain ⟨i₁, hi₁, hEq₁⟩ := List.getElem_of_mem hw1
    obtain ⟨i₂, hi₂, hEq₂⟩ := List.getElem_of_mem hw2
    simp only [P₁, P₂, List.length_take, List.length_drop, List.getElem_take,
      List.getElem_drop] at hi₁ hi₂ hEq₁ hEq₂
    have := (List.Nodup.getElem_inj_iff hP.nodup).mp
      (hEq₁.trans hEq₂.symm : P[i₁]'(by omega) = P[k + 1 + i₂]'(by omega)); omega
  have hp_not : P[k]'hk ∉ P₁.toFinset ∪ P₂.toFinset := by
    intro hmem; rcases Finset.mem_union.mp hmem with hw | hw <;> rw [List.mem_toFinset] at hw
    · obtain ⟨i₁, hi₁, hEq₁⟩ := List.getElem_of_mem hw
      simp only [P₁, List.length_take, List.getElem_take] at hi₁ hEq₁
      have := (List.Nodup.getElem_inj_iff hP.nodup).mp (hEq₁ : P[i₁]'(by omega) = P[k]'hk); omega
    · obtain ⟨i₂, hi₂, hEq₂⟩ := List.getElem_of_mem hw
      simp only [P₂, List.length_drop, List.getElem_drop] at hi₂ hEq₂
      have := (List.Nodup.getElem_inj_iff hP.nodup).mp
        (hEq₂ : P[k + 1 + i₂]'(by omega) = P[k]'hk); omega
  have hPsub : P.toFinset = insert (P[k]'hk) (P₁.toFinset ∪ P₂.toFinset) := by
    ext w; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hw; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hw
      rcases lt_trichotomy t k with hlt | rfl | hgt
      · have hidx : t < P₁.length := by simp [P₁]; omega
        exact .inr (.inl ((List.getElem_take (i := t) (h := hidx)).symm ▸ List.getElem_mem hidx))
      · exact .inl rfl
      · have hidx : t - (k + 1) < P₂.length := by simp [P₂]; omega
        have hget : P₂[t - (k + 1)]'hidx = P[t]'ht := by
          simp [P₂, List.getElem_drop]; congr 1; omega
        exact .inr (.inr (hget ▸ List.getElem_mem hidx))
    · rintro (rfl | hw | hw)
      exacts [List.getElem_mem _, List.mem_of_mem_take hw, List.mem_of_mem_drop hw]
  rw [hPsub, Finset.insert_eq,
    degreeOn_union_disjoint D (Finset.disjoint_singleton_left.mpr hp_not),
    (degreeOn_singleton_eq_zero_iff D).mpr ⟨hn1, hn2⟩, zero_add,
    degreeOn_union_disjoint D hdisj z]

private lemma not_insert_cycleSubpath {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (a b : ℕ) :
    ∀ i : Fin ((cycleSubpath C hC.ne_nil a b).length - 1),
      ¬ (D.Adj ((cycleSubpath C hC.ne_nil a b)[i.val]'(by omega)) x ∧
        D.Adj x ((cycleSubpath C hC.ne_nil a b)[i.val + 1]'(by omega))) := by
  have hpos := hC.isDirectedPath.length_pos
  have hdlt : cyclicDist C.length a b < C.length := cyclicDist_lt hpos a b
  have hPfull_len : (cycleSubpath C hC.ne_nil a (a + C.length - 1)).length = C.length := by
    rw [cycleSubpath_length_cyclicDist, show a + C.length - 1 = a + (C.length - 1) by omega,
      cyclicDist_add_self hpos a (C.length - 1) (by omega)]; omega
  have hno := not_insert_into_cycleSubpath_full hC hmax hxC a
  have hlen := cycleSubpath_length_cyclicDist hC.ne_nil a b
  have hg : ∀ (j : ℕ) (hj1 : j < (cycleSubpath C hC.ne_nil a b).length)
      (hj2 : j < (cycleSubpath C hC.ne_nil a (a + C.length - 1)).length),
      (cycleSubpath C hC.ne_nil a b)[j]'hj1 =
        (cycleSubpath C hC.ne_nil a (a + C.length - 1))[j]'hj2 := fun _ _ _ ↦ by
    simp only [cycleSubpath_eq_map_range, List.getElem_map, List.getElem_range]
  intro i ⟨h1, h2⟩
  exact hno ⟨i.val, by omega⟩
    ⟨(hg i.val (by omega) (by omega)) ▸ h1, (hg (i.val + 1) (by omega) (by omega)) ▸ h2⟩

private lemma replace_vertex_in_directedPathFromTo {D : Digraph V} {P R : List V}
    {x_b x_a y₀ y₁ : V} (hP : D.IsDirectedPathFromTo P x_b x_a)
    (hR : D.IsDirectedPathFromTo R y₀ y₁) (hRP : ∀ w ∈ R, w ∉ P)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < P.length)
    (hl : D.Adj (P[j - 1]'(by omega)) y₀) (hr : D.Adj y₁ (P[j + 1]'hj2)) :
    D.IsDirectedPathFromTo (P.take j ++ R ++ P.drop (j + 1)) x_b x_a ∧
      (P.take j ++ R ++ P.drop (j + 1)).length = P.length - 1 + R.length ∧
      ∀ w ∈ P.take j ++ R ++ P.drop (j + 1), w ∈ P ∨ w ∈ R := by
  let P₁ := P.take j; let P₂ := P.drop (j + 1)
  have hP₁ne : P₁ ≠ [] := List.ne_nil_of_length_pos (by simp [P₁]; omega)
  have hP₂ne : P₂ ≠ [] := List.ne_nil_of_length_pos (by simp [P₂]; omega)
  have hP₁len : P₁.length = j := by simp [P₁]; omega
  have hP₂len : P₂.length = P.length - (j + 1) := by simp [P₂]
  have hdisj12 : List.Disjoint P₁ P₂ := fun w hw1 hw2 ↦ by
    obtain ⟨i₁, hi₁, hEq₁⟩ := List.getElem_of_mem hw1
    obtain ⟨i₂, hi₂, hEq₂⟩ := List.getElem_of_mem hw2
    simp only [P₁, P₂, List.length_take, List.length_drop, List.getElem_take,
      List.getElem_drop] at hi₁ hi₂ hEq₁ hEq₂
    have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp
      (hEq₁.trans hEq₂.symm : P[i₁]'(by omega) = P[j + 1 + i₂]'(by omega)); omega
  have hP₁ : D.IsDirectedPathFromTo P₁ x_b (P[j - 1]'(by omega)) := by
    refine ⟨hP.1.take hj1, ?_, ?_⟩
    · rw [List.head?_eq_some_head hP₁ne, List.head_eq_getElem_zero]
      have h0 : P₁[0]'(List.length_pos_iff.mpr hP₁ne) = P[0]'hP.1.length_pos := by simp [P₁]
      rw [h0, ← List.head_eq_getElem_zero (hl := hP.1.ne_nil),
        ← List.head?_eq_some_head hP.1.ne_nil]; exact hP.2.1
    · rw [List.getLast?_eq_some_getLast hP₁ne, List.getLast_eq_getElem]
      simp only [P₁, List.getElem_take, hP₁len]
  have hP₂ : D.IsDirectedPathFromTo P₂ (P[j + 1]'hj2) x_a := by
    refine ⟨hP.1.drop hj2, ?_, ?_⟩
    · rw [List.head?_eq_some_head hP₂ne, List.head_eq_getElem_zero]
      simp only [P₂, List.getElem_drop]
    · rw [List.getLast?_eq_some_getLast hP₂ne, List.getLast_eq_getElem]
      have hlast : P₂[P₂.length - 1]'(by omega) = P[P.length - 1]'(by omega) := by
        simp only [P₂, List.getElem_drop, hP₂len]; congr 1; omega
      rw [hlast, ← List.getLast_eq_getElem (h := hP.1.ne_nil),
        ← List.getLast?_eq_some_getLast hP.1.ne_nil]; exact hP.2.2
  have hP₁R := isDirectedPathFromTo_append_of_adj hP₁ hR
    (fun w hw1 hwR ↦ hRP w hwR (List.mem_of_mem_take hw1)) hl
  have hdisj1R2 : List.Disjoint (P₁ ++ R) P₂ := fun w hw1R hw2 ↦
    (List.mem_append.mp hw1R).elim (fun hw1 ↦ hdisj12 hw1 hw2)
      fun hwR ↦ hRP w hwR (List.mem_of_mem_drop hw2)
  refine ⟨isDirectedPathFromTo_append_of_adj hP₁R hP₂ hdisj1R2 hr, ?_, fun w hw ↦ ?_⟩
  · simp only [List.length_append, List.length_take, List.length_drop]; omega
  · rcases List.mem_append.mp hw with h12 | h3
    · exact (List.mem_append.mp h12).elim (fun h1 ↦ .inl (List.mem_of_mem_take h1)) .inr
    · exact .inl (List.mem_of_mem_drop h3)

private lemma cycles_of_path_cut_complete {D : Digraph V} {P B : List V}
    (hP : D.IsDirectedPath P) (hBne : B ≠ []) (hBnd : B.Nodup)
    (hBcomp : D.IsCompleteOn {v : V | v ∈ B}) (hBP : List.Disjoint B P)
    (l : Fin P.length)
    (hcut : ∀ y ∈ B,
      (∀ i : Fin P.length, D.Adj y P[i.val] ↔ i.val ≤ l.val) ∧
      (∀ i : Fin P.length, D.Adj P[i.val] y ↔ l.val ≤ i.val)) :
    ∀ r : ℕ, 2 ≤ r → r ≤ P.length + B.length →
      ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r := by
  intro r hr2 hrPB
  by_cases hrB : r ≤ B.length
  · let R := B.take r
    have hRne : R ≠ [] := List.ne_nil_of_length_pos (by simp [R]; omega)
    have hRnd : R.Nodup := hBnd.sublist (List.take_sublist r B)
    have hRsub : ∀ w ∈ R, w ∈ B := fun _ hw ↦ List.mem_of_mem_take hw
    have hRpath : D.IsDirectedPath R := complete_list_directedPath hRne hRnd
      fun u hu v hv huv ↦ hBcomp (hRsub u hu) (hRsub v hv) huv
    have hRne_ends : R.getLast hRne ≠ R.head hRne := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      intro hEq; have := (List.Nodup.getElem_inj_iff hRnd).mp hEq
      simp [R, Nat.min_eq_left hrB] at this; omega
    exact ⟨R, ⟨hRne, hRnd, hRpath.isChain,
      hBcomp (hRsub _ (List.getLast_mem hRne)) (hRsub _ (List.head_mem hRne)) hRne_ends⟩,
      by simp [R, Nat.min_eq_left hrB]⟩
  · let d_len := r - B.length
    have hd1 : 1 ≤ d_len := by omega
    have hdP : d_len ≤ P.length := by omega
    let start := min l.val (P.length - d_len)
    have hstart_le_l : start ≤ l.val := Nat.min_le_left _ _
    have hend_lt : start + d_len ≤ P.length := by
      have := Nat.min_le_right l.val (P.length - d_len); omega
    have hl_le_end : l.val ≤ start + d_len - 1 := by
      dsimp [start]; rw [Nat.min_def]; split_ifs <;> omega
    let Q := (P.drop start).take d_len
    have hQlen : Q.length = d_len := by simp [Q]; omega
    have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hQpath : D.IsDirectedPath Q := (hP.drop (by omega : start < P.length)).take hd1
    have hQhead : Q.head hQne = P[start]'(by omega) := by
      rw [List.head_eq_getElem_zero]; simp [Q]
    have hQlast : Q.getLast hQne = P[start + d_len - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]; simp only [Q, List.getElem_take, List.getElem_drop, hQlen]
      exact list_getElem_eq _ _ (by omega)
    have hBQ_disj : List.Disjoint B Q := fun w hwB hwQ ↦
      hBP hwB (List.mem_of_mem_drop (List.mem_of_mem_take hwQ))
    have hBQ_ch : (B ++ Q).IsChain D.Adj := by
      rw [List.isChain_append]
      refine ⟨(complete_list_directedPath hBne hBnd hBcomp).isChain, hQpath.isChain,
        fun u hu v hv ↦ ?_⟩
      have hu' : B.getLast hBne = u := by simpa [List.getLast?_eq_some_getLast hBne] using hu
      have hv' : Q.head hQne = v := by simpa [List.head?_eq_some_head hQne] using hv
      rw [← hu', ← hv', hQhead]
      exact ((hcut _ (List.getLast_mem hBne)).1 ⟨start, by omega⟩).mpr hstart_le_l
    have hBQne : B ++ Q ≠ [] := List.append_ne_nil_of_left_ne_nil hBne Q
    have hBQclose : D.Adj ((B ++ Q).getLast hBQne) ((B ++ Q).head hBQne) := by
      rw [List.getLast_append_of_ne_nil _ hQne, List.head_append_of_ne_nil hBne, hQlast]
      exact ((hcut _ (List.head_mem hBne)).2 ⟨start + d_len - 1, by omega⟩).mpr hl_le_end
    refine ⟨B ++ Q, ⟨hBQne, List.nodup_append.mpr ⟨hBnd, hQpath.nodup,
      fun _ ha _ hb hEq ↦ hBQ_disj ha (hEq ▸ hb)⟩, hBQ_ch, hBQclose⟩, ?_⟩
    rw [List.length_append, hQlen]; omega

private lemma cycles_of_path_cut_singleton {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) {x : V} (hxP : x ∉ P) (l : Fin P.length)
    (hl_out : ∀ i : Fin P.length, D.Adj x P[i.val] ↔ i.val ≤ l.val)
    (hl_in : ∀ i : Fin P.length, D.Adj P[i.val] x ↔ l.val ≤ i.val) :
    ∀ r : ℕ, 2 ≤ r → r ≤ P.length + 1 →
      ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r := fun r hr2 hrP ↦
  cycles_of_path_cut_complete hP (List.cons_ne_nil x []) (List.nodup_singleton x)
    (fun _ hu _ hv huv ↦ absurd ((List.mem_singleton.mp hu).trans
      (List.mem_singleton.mp hv).symm) huv)
    (fun _ hw hwP ↦ hxP (List.mem_singleton.mp hw ▸ hwP)) l
    (fun _ hy ↦ List.mem_singleton.mp hy ▸ ⟨hl_out, hl_in⟩) r hr2
    (by rw [List.length_singleton]; exact hrP)

private lemma step_missing_of_no_insert {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) {w : V} (hwP : w ∉ P)
    (hdw : D.degreeOn (by classical exact P.toFinset) w = P.length + 1)
    (hnoinsw : ∀ i : Fin (P.length - 1),
      ¬ (D.Adj (P[i.val]'(by omega)) w ∧ D.Adj w (P[i.val + 1]'(by omega))))
    (hendsw : D.Adj w (P.head hP.ne_nil) ∧ D.Adj (P.getLast hP.ne_nil) w)
    {j : Fin P.length} (hwn1 : ¬ D.Adj w P[j.val]) (hwn2 : ¬ D.Adj P[j.val] w) :
    ∃ h12 : 1 ≤ j.val ∧ j.val + 1 < P.length,
      D.Adj (P[j.val - 1]'(by omega)) w ∧ D.Adj w (P[j.val + 1]'h12.2) := by
  classical
  have hj0 : j.val ≠ 0 := fun h0 ↦ hwn1 (by
    rw [list_getElem_eq j.isLt hP.length_pos h0, ← List.head_eq_getElem_zero]; exact hendsw.1)
  have hjm : j.val ≠ P.length - 1 := fun hm ↦ hwn2 (by
    rw [list_getElem_eq j.isLt (Nat.sub_lt hP.length_pos Nat.zero_lt_one) hm,
      ← List.getLast_eq_getElem]; exact hendsw.2)
  have hj1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj0
  have hj2 : j.val + 1 < P.length := by omega
  let P₁ := P.take j.val; let P₂ := P.drop (j.val + 1)
  have hP₁ : D.IsDirectedPath P₁ := hP.take hj1
  have hP₂ : D.IsDirectedPath P₂ := hP.drop hj2
  have hP₁len : P₁.length = j.val := by simp [P₁]
  have hP₂len : P₂.length = P.length - (j.val + 1) := by simp [P₂]
  have hwP₁ : w ∉ P₁ := (hwP <| List.mem_of_mem_take ·)
  have hwP₂ : w ∉ P₂ := (hwP <| List.mem_of_mem_drop ·)
  have hnoins₁ : ∀ i : Fin (P₁.length - 1),
      ¬ (D.Adj (P₁[i.val]'(by omega)) w ∧ D.Adj w (P₁[i.val + 1]'(by omega))) := fun i ⟨h1, h2⟩ ↦
    hnoinsw ⟨i.val, by omega⟩ ⟨(List.getElem_take (i := i.val)) ▸ h1,
      (List.getElem_take (i := i.val + 1)) ▸ h2⟩
  have hnoins₂ : ∀ i : Fin (P₂.length - 1),
      ¬ (D.Adj (P₂[i.val]'(by omega)) w ∧ D.Adj w (P₂[i.val + 1]'(by omega))) := fun i ⟨h1, h2⟩ ↦
    have hg1 : P₂[i.val]'(by omega) = P[j.val + 1 + i.val]'(by omega) := List.getElem_drop
    have hg2 : P₂[i.val + 1]'(by omega) = P[(j.val + 1 + i.val) + 1]'(by omega) := by
      rw [List.getElem_drop]; exact list_getElem_eq _ _ (by omega)
    hnoinsw ⟨j.val + 1 + i.val, by omega⟩ ⟨hg1 ▸ h1, hg2 ▸ h2⟩
  have hsplit := split_path_at_nonadj hP j.isLt hwn1 hwn2
  change D.degreeOn P₁.toFinset w + D.degreeOn P₂.toFinset w = D.degreeOn P.toFinset w at hsplit
  have hd1 := degreeOn_directedPath_le_add_one hP₁ hwP₁ hnoins₁
  have hd2 := degreeOn_directedPath_le_add_one hP₂ hwP₂ hnoins₂
  have h1ends := adj_endpoints_of_not_insert_of_degreeOn_eq_add_one hP₁ hwP₁ hnoins₁ (by omega)
  have h2ends := adj_endpoints_of_not_insert_of_degreeOn_eq_add_one hP₂ hwP₂ hnoins₂ (by omega)
  have hP₁last : P₁.getLast hP₁.ne_nil = P[j.val - 1]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp [P₁, hP₁len]
  have hP₂head : P₂.head hP₂.ne_nil = P[j.val + 1]'hj2 := by
    rw [List.head_eq_getElem_zero]; simp [P₂]
  exact ⟨⟨hj1, hj2⟩, hP₁last ▸ h1ends.2, hP₂head ▸ h2ends.1⟩

private lemma cyclicDist_lt_sub {m a c : ℕ} (hm : 0 < m) (ha : a ≤ c) (hc : c < m) :
    cyclicDist m a c = c - a := by
  have h := cyclicDist_add_self hm a (c - a) (by omega)
  rwa [show a + (c - a) = c by omega] at h

private lemma cyclicDist_wrap {m a c : ℕ} (hm : 0 < m) (hc : c < m) (hca : c < a) (ha : a < m) :
    cyclicDist m a c = c + m - a := by
  have hmod : c % m = (a + (c + m - a)) % m := by
    rw [show a + (c + m - a) = c + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  rw [← cyclicDist_mod_right, hmod, cyclicDist_mod_right,
    cyclicDist_add_self hm a (c + m - a) (by omega)]

end Helpers

/-! ### Large Attachment Interval (`main.tex` lines 462–468) -/

section LargeInterval

variable {V : Type*}

private lemma unit_component_adj_all [Fintype V] [DecidableEq V] {D : Digraph V}
    {C P B : List V} (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0) (hloop : D.IsLoopless)
    {h : ℕ} {A_part : Fin h → Finset V} {k : Fin h} {uA xb xa : V}
    (hAmem : ∀ v : V, v ∉ C ↔ ∃ j : Fin h, v ∈ A_part j)
    (hA_lt : ∀ i j : Fin h, i < j → ∀ u ∈ A_part i, ∀ v ∈ A_part j, D.Adj u v)
    (hA_no_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    (huAk : uA ∈ A_part k) (hAk_card : #(A_part k) = 1)
    (hP : D.IsDirectedPathFromTo P xb xa)
    (hBne : B ≠ []) (hB2 : 2 ≤ B.length) (hBnd : B.Nodup)
    (hBcomp : D.IsCompleteOn {v : V | v ∈ B})
    (hP_sub : ∀ w ∈ P, w ∈ C) (hB_sub : ∀ w ∈ B, w ∈ C)
    (hdisjPB : Disjoint P.toFinset B.toFinset) (hunionPB : P.toFinset ∪ B.toFinset = C.toFinset)
    (hPBlen : P.length + B.length = C.length)
    (huA_degC : D.degreeOn C.toFinset uA = C.length - B.length + 1)
    (huA_B0 : ∀ w ∈ B, ¬ D.Adj uA w ∧ ¬ D.Adj w uA)
    (huA_ends : D.Adj uA (P.head hP.1.ne_nil) ∧ D.Adj (P.getLast hP.1.ne_nil) uA)
    (hB_ends : D.Adj xa (B.head hBne) ∧ D.Adj (B.getLast hBne) xb)
    (huA_noins : ∀ i : Fin (P.length - 1),
      ¬ (D.Adj (P[i.val]'(by omega)) uA ∧ D.Adj uA (P[i.val + 1]'(by omega)))) :
    ∀ j : Fin P.length, D.Adj uA P[j.val] ∨ D.Adj P[j.val] uA := by
  classical
  have hAk_uniq : ∀ v ∈ A_part k, v = uA := fun v hv ↦
    Finset.card_le_one.mp hAk_card.le _ hv _ huAk
  have huA_not_C : uA ∉ C := (hAmem uA).mpr ⟨k, huAk⟩
  have huA_not_P : uA ∉ P := (huA_not_C <| hP_sub uA ·)
  have huA_not_B : uA ∉ B := (huA_not_C <| hB_sub uA ·)
  have hBP : List.Disjoint B P := fun w hwB hwP ↦
    Finset.disjoint_left.mp hdisjPB (List.mem_toFinset.mpr hwP) (List.mem_toFinset.mpr hwB)
  have hBpath : D.IsDirectedPathFromTo B (B.head hBne) (B.getLast hBne) :=
    ⟨complete_list_directedPath hBne hBnd hBcomp,
      List.head?_eq_some_head hBne, List.getLast?_eq_some_getLast hBne⟩
  have huA_degP : D.degreeOn P.toFinset uA = P.length + 1 := by
    have huAB0 : D.degreeOn B.toFinset uA = 0 :=
      degreeOn_eq_zero_of_not_adj D fun w hw ↦ huA_B0 w (List.mem_toFinset.mp hw)
    rw [← hunionPB, degreeOn_union_disjoint D hdisjPB uA] at huA_degC; omega
  have hno_pair_ins : ∀ {y₀ y₁ : V} {idx : ℕ},
      y₀ ∉ P → y₁ ∉ P → y₀ ∉ B → y₁ ∉ B → y₀ ≠ y₁ → D.Adj y₀ y₁ →
      (hidx1 : 1 ≤ idx) → (hidx2 : idx < P.length) →
      D.Adj (P[idx - 1]'(by omega)) y₀ → D.Adj y₁ (P[idx]'hidx2) → False := by
    intro y₀ y₁ idx hy₀P hy₁P hy₀B hy₁B hne hy₀₁ hidx1 hidx2 hl hr
    have hR : D.IsDirectedPathFromTo [y₀, y₁] y₀ y₁ :=
      ⟨⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨by simp [hne], List.nodup_singleton _⟩,
        List.isChain_cons_cons.mpr ⟨hy₀₁, List.isChain_singleton _⟩⟩, rfl, rfl⟩
    have hRP : ∀ w ∈ [y₀, y₁], w ∉ P := fun w hw ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      exact hw.elim (· ▸ hy₀P) (· ▸ hy₁P)
    have hQ2B_disj : List.Disjoint (P.take idx ++ [y₀, y₁] ++ P.drop idx) B := fun w hwQ hwB ↦ by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwQ
      rcases hwQ with (h1 | (rfl | rfl)) | h3
      exacts [hBP hwB (List.mem_of_mem_take h1), hy₀B hwB, hy₁B hwB,
        hBP hwB (List.mem_of_mem_drop h3)]
    have hcyc2 := isDirectedCycle_of_isDirectedPathFromTo (isDirectedPathFromTo_append_of_adj
      (insert_path_into_directedPathFromTo hP hR hRP hidx1 hidx2 hl hr) hBpath hQ2B_disj
      hB_ends.1) hB_ends.2
    have hlen2 : (P.take idx ++ [y₀, y₁] ++ P.drop idx ++ B).length = C.length + 2 := by
      simp [List.length_take, List.length_drop]; omega
    have := hmax _ hcyc2; omega
  intro j; by_contra hnot; push Not at hnot
  obtain ⟨⟨hj1, hj2⟩, hlu, hru⟩ := step_missing_of_no_insert hP.1 huA_not_P
    (by convert huA_degP) huA_noins huA_ends hnot.1 hnot.2
  obtain ⟨hQ, hQlen, hQsub⟩ := replace_vertex_in_directedPathFromTo hP
    (isDirectedPathFromTo_singleton D uA)
    (fun w hw ↦ (List.mem_singleton.mp hw) ▸ huA_not_P) hj1 hj2 hlu hru
  have hQB_disj : List.Disjoint (P.take j.val ++ [uA] ++ P.drop (j.val + 1)) B :=
    fun w hwQ hwB ↦ (hQsub w hwQ).elim (fun hwP ↦ hBP hwB hwP)
      fun hwU ↦ huA_not_B (List.mem_singleton.mp hwU ▸ hwB)
  have hC'' := isDirectedCycle_of_isDirectedPathFromTo
    (isDirectedPathFromTo_append_of_adj hQ hBpath hQB_disj hB_ends.1) hB_ends.2
  set C'' := P.take j.val ++ [uA] ++ P.drop (j.val + 1) ++ B
  have hC''len : C''.length = C.length := by
    simp only [C'', List.length_append, hQlen, List.length_singleton]; omega
  have hpj_not_C'' : P[j.val] ∉ C'' := by
    intro hmem; rcases List.mem_append.mp hmem with hwQ | hwB
    · rcases List.mem_append.mp hwQ with h1U | hdrop
      · rcases List.mem_append.mp h1U with htake | hU
        · obtain ⟨t, ht, hEq⟩ := List.getElem_of_mem htake
          simp only [List.length_take, List.getElem_take] at ht hEq
          have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp
            (hEq : P[t]'(by omega) = P[j.val]'j.isLt); omega
        · exact huA_not_P (List.mem_singleton.mp hU ▸ List.getElem_mem j.isLt)
      · obtain ⟨t, ht, hEq⟩ := List.getElem_of_mem hdrop
        simp only [List.length_drop, List.getElem_drop] at ht hEq
        have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp
          (hEq : P[j.val + 1 + t]'(by omega) = P[j.val]'j.isLt); omega
    · exact hBP hwB (List.getElem_mem j.isLt)
  have hdegC'' : D.degreeOn C''.toFinset P[j.val] ≤ C.length := by
    rw [← hC''len]; convert degreeOn_cycle_le_of_not_mem
      hC'' (fun C' hC' ↦ hC''len ▸ hmax C' hC') hpj_not_C''
  have hCer_sub : C.toFinset.erase P[j.val] ⊆ C''.toFinset := by
    intro w hw; obtain ⟨hwne, hwC⟩ := Finset.mem_erase.mp hw
    rw [← hunionPB, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hwC
    rw [List.mem_toFinset]
    rcases hwC with hwP | hwB
    · obtain ⟨t, ht, hEq⟩ := List.getElem_of_mem hwP
      rcases lt_trichotomy t j.val with hlt | rfl | hgt
      · have hi : t < (P.take j.val).length := by rw [List.length_take]; omega
        exact List.mem_append_left B (List.mem_append_left _ (List.mem_append_left [uA]
          (hEq ▸ (List.getElem_take (i := t) (h := hi)).symm ▸ List.getElem_mem hi)))
      · exact absurd hEq.symm hwne
      · have hi : t - (j.val + 1) < (P.drop (j.val + 1)).length := by
          rw [List.length_drop]; omega
        have hget : (P.drop (j.val + 1))[t - (j.val + 1)]'hi = P[t]'ht := by
          simp [List.getElem_drop]; congr 1; omega
        exact List.mem_append_left B (List.mem_append_right _ (hEq ▸ hget ▸ List.getElem_mem hi))
    · exact List.mem_append_right _ hwB
  have hdeg_pj_C : D.degreeOn C.toFinset P[j.val] ≤ C.length := by
    have hpj_memC : P[j.val] ∈ C.toFinset :=
      List.mem_toFinset.mpr (hP_sub _ (List.getElem_mem j.isLt))
    rw [← Finset.insert_erase hpj_memC, Finset.insert_eq,
      degreeOn_union_disjoint D (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)),
      (degreeOn_singleton_eq_zero_iff D).mpr ⟨hloop _, hloop _⟩, zero_add]
    exact (degreeOn_mono_set D hCer_sub P[j.val]).trans hdegC''
  let A : Finset V := Finset.univ \ C.toFinset
  have huA_memA : uA ∈ A :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ huA_not_C (List.mem_toFinset.mp h)⟩
  have hAcard : #A = Fintype.card V - C.length := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      List.toFinset_card_of_nodup hC.nodup]
  have hCm : C.length < Fintype.card V := by
    have := hC.nodup.length_le_card; have := Finset.card_pos.mpr ⟨uA, huA_memA⟩; omega
  have hdeg_A_bound : ∀ {z : V}, (¬ D.Adj z uA ∧ ¬ D.Adj uA z) →
      (∀ v ∈ A.erase uA, ¬ D.Adj z v ∨ ¬ D.Adj v z) →
      D.degreeOn A z ≤ Fintype.card V - C.length - 1 := by
    intro z hzu hforall
    rw [← Finset.insert_erase huA_memA, Finset.insert_eq,
      degreeOn_union_disjoint D (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)),
      (degreeOn_singleton_eq_zero_iff D).mpr hzu, zero_add]
    have hle := degreeOn_le_card_of_forall_not_both D (A.erase uA) z hforall
    rwa [Finset.card_erase_of_mem huA_memA, hAcard] at hle
  have hA_other : ∀ v ∈ A.erase uA, v ≠ uA ∧ v ∉ C ∧ ∃ k' ≠ k, v ∈ A_part k' := by
    intro v hv
    have hvne : v ≠ uA := (Finset.mem_erase.mp hv).1
    have hvC : v ∉ C := fun h ↦
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2 (List.mem_toFinset.mpr h)
    obtain ⟨k', hk'⟩ := (hAmem v).mp hvC
    exact ⟨hvne, hvC, k', fun hEq ↦ hvne (hAk_uniq v (hEq ▸ hk')), hk'⟩
  have hdeg_pj_A := hdeg_A_bound ⟨hnot.2, hnot.1⟩ fun v hv ↦ by
    obtain ⟨hvne, hvC, k', hkk', hk'⟩ := hA_other v hv
    rcases lt_or_gt_of_ne hkk' with hlt | hlt
    · exact .inl fun hpjv ↦ hno_pair_ins (fun h ↦ hvC (hP_sub v h)) huA_not_P
        (fun h ↦ hvC (hB_sub v h)) huA_not_B hvne (hA_lt k' k hlt v hk' uA huAk)
        (by omega) hj2 (by convert hpjv using 2; omega) hru
    · exact .inr fun hvpj ↦ hno_pair_ins huA_not_P (fun h ↦ hvC (hP_sub v h))
        huA_not_B (fun h ↦ hvC (hB_sub v h)) hvne.symm (hA_lt k k' hlt uA huAk v hk')
        hj1 j.isLt hlu hvpj
  have hdeg_uA_A := hdeg_A_bound ⟨hloop uA, hloop uA⟩ fun v hv ↦ by
    obtain ⟨_, _, k', hkk', hk'⟩ := hA_other v hv
    rcases lt_or_gt_of_ne hkk' with hlt | hlt
    · exact .inl (hA_no_back k' k hlt uA huAk v hk')
    · exact .inr (hA_no_back k k' hlt v hk' uA huAk)
  have hA_def : Finset.univ \ C.toFinset = A := rfl
  have htot_pj := totalDegree_eq_degreeOn_add_compl D C.toFinset P[j.val]
  have htot_uA := totalDegree_eq_degreeOn_add_compl D C.toFinset uA
  rw [hA_def] at htot_pj htot_uA
  have hM := hmey (fun hEq : P[j.val] = uA ↦ huA_not_P (hEq ▸ List.getElem_mem j.isLt))
    hnot.2 hnot.1
  omega

/-- **Theorem D, Statement IV (Large-interval case, `main.tex` lines 462–468)**:
if `2 ≤ |B_k|` for some `k` in an attachment decomposition, then `D` contains directed cycles of
every length `r ∈ [2, |C|]`. -/
theorem theoremD_part4_of_two_le_card_B [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (hB2 : ∃ k : Fin h, 2 ≤ (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length) :
    ∀ r : ℕ, 2 ≤ r → r ≤ C.length → ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r := by
  classical
  obtain ⟨_, hmax, _, hmey, hloop, _, hAne, hAmem, _, hAcomp, hA_lt, hA_no_back, hidx_ne, hatt_in,
    _, _, hBcomp, hBA_no, hAB_no, hB_deg, hA_deg, _, _, hend_adj, _, _, hno_ins⟩ :=
    isAttachmentDecomp_iff.mp hdec
  obtain ⟨k, hs2⟩ := hB2
  set a := idx_a k; set b := idx_b k
  set B := cycleOpenBetween C hC.ne_nil a b; set P := cycleSubpath C hC.ne_nil b a
  have hpos := hC.isDirectedPath.length_pos
  have hP := cycleSubpath_isDirectedPathFromTo hC b a
  have hBnd : B.Nodup := cycleOpenBetween_nodup hC.nodup hC.ne_nil a b
  have hBne : B ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hdisjPB := cycleSubpath_disjoint_cycleOpenBetween hC.nodup hC.ne_nil (hidx_ne k)
  have hunionPB := cycleSubpath_union_cycleOpenBetween hC.nodup hC.ne_nil (hidx_ne k)
  have hPBlen : P.length + B.length = C.length := by
    have hc := Finset.card_union_of_disjoint hdisjPB
    rw [hunionPB, List.toFinset_card_of_nodup hP.1.nodup, List.toFinset_card_of_nodup hBnd,
      List.toFinset_card_of_nodup hC.nodup] at hc; exact hc.symm
  have hP2 : 2 ≤ P.length := by
    have hcd := cyclicDist_pos_of_ne hpos (hidx_ne k).symm
    change 0 < cyclicDist C.length b a at hcd
    have hlen := cycleSubpath_length_cyclicDist hC.ne_nil b a
    change P.length = cyclicDist C.length b a + 1 at hlen; omega
  have hBk_comp : D.IsCompleteOn {v : V | v ∈ B} := hBcomp k
  have hB_disj_P : ∀ y ∈ B, y ∉ P := fun y hyB hyP ↦
    Finset.disjoint_left.mp hdisjPB (List.mem_toFinset.mpr hyP) (List.mem_toFinset.mpr hyB)
  have hy_degP : ∀ y ∈ B, D.degreeOn P.toFinset y = P.length + 1 := by
    intro y hyB
    have hyC : D.degreeOn C.toFinset y = C.length + B.length - 1 := hB_deg k y hyB
    have hyB_deg : D.degreeOn B.toFinset y = 2 * (B.length - 1) := by
      have hcomp' : D.IsCompleteOn (B.toFinset : Set V) := by
        simpa [List.coe_toFinset] using hBk_comp
      have hdeg := IsCompleteOn.toFinset_degreeOn_eq hloop hcomp' (List.mem_toFinset.mpr hyB)
      rwa [List.toFinset_card_of_nodup hBnd] at hdeg
    have hsplit : D.degreeOn C.toFinset y = D.degreeOn P.toFinset y +
      D.degreeOn B.toFinset y := by rw [← hunionPB, degreeOn_union_disjoint D hdisjPB y]
    omega
  have hnoinsB : ∀ y ∈ B, ∀ i : Fin (P.length - 1),
      ¬ (D.Adj (P[i.val]'(by omega)) y ∧ D.Adj y (P[i.val + 1]'(by omega))) := fun y hyB i ↦
    hno_ins k y (.inr hyB) i
  have hendsB : ∀ y ∈ B, D.Adj y (P.head hP.1.ne_nil) ∧ D.Adj (P.getLast hP.1.ne_nil) y :=
    fun y hyB ↦ adj_endpoints_of_not_insert_of_degreeOn_eq_add_one hP.1 (hB_disj_P y hyB)
      (hnoinsB y hyB) (hy_degP y hyB)
  obtain ⟨uA, huAk, hxau⟩ := hatt_in k
  have huA_not_C : uA ∉ C := (hAmem uA).mpr ⟨k, huAk⟩
  have huxb : D.Adj uA (cycleGet C hC.ne_nil b) := (hend_adj k uA (.inl huAk)).2
  have hno_span_insert : ∀ {y₀ y₁ : V} (hy₀ : y₀ ∈ B) (hy₁ : y₁ ∈ B) (hne : y₀ ≠ y₁)
      (idx : ℕ) (hidx1 : 1 ≤ idx) (hidx2 : idx < P.length),
      ¬ (D.Adj (P[idx - 1]'(by omega)) y₀ ∧ D.Adj y₁ (P[idx]'(by omega))) := by
    intro y₀ y₁ hy₀ hy₁ hne idx hidx1 hidx2 ⟨hl, hr⟩
    obtain ⟨H, hH, hHlen, hHmem⟩ :=
      exists_complete_hamilton_path_endpoints hBnd hBk_comp hy₀ hy₁ hne
    have hQ := insert_path_into_directedPathFromTo hP hH
      (fun w hw ↦ hB_disj_P w ((hHmem w).mp hw)) hidx1 hidx2 hl hr
    have huA_not_Q : uA ∉ P.take idx ++ H ++ P.drop idx := by
      intro hmem; simp only [List.mem_append] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact huA_not_C (cycleSubpath_subset hC.ne_nil b a uA (List.mem_of_mem_take h1))
      · exact huA_not_C (cycleOpenBetween_subset hC.ne_nil a b uA ((hHmem uA).mp h2))
      · exact huA_not_C (cycleSubpath_subset hC.ne_nil b a uA (List.mem_of_mem_drop h3))
    have hcyc := isDirectedCycle_cons_of_pathFromTo hQ huA_not_Q huxb hxau
    have hle := hmax _ hcyc
    change (uA :: (P.take idx ++ H ++ P.drop idx)).length ≤ C.length at hle
    rw [List.length_cons, List.length_append, List.length_append,
      List.length_take, List.length_drop, hHlen] at hle
    have := hPBlen; omega
  have hmiss_all : ∀ {j : Fin P.length} {y : V}, y ∈ B →
      ¬ D.Adj y P[j.val] → ¬ D.Adj P[j.val] y →
      ∀ z ∈ B, ¬ D.Adj z P[j.val] ∧ ¬ D.Adj P[j.val] z := by
    intro j y hyB hyn1 hyn2 z hzB
    by_cases hzy : z = y
    · exact hzy ▸ ⟨hyn1, hyn2⟩
    · obtain ⟨⟨hj1, hj2⟩, hly, hry⟩ := step_missing_of_no_insert hP.1 (hB_disj_P y hyB)
        (hy_degP y hyB) (hnoinsB y hyB) (hendsB y hyB) hyn1 hyn2
      refine ⟨fun hzj ↦ hno_span_insert hyB hzB (Ne.symm hzy) j.val hj1 j.isLt ⟨hly, hzj⟩,
        fun hjz ↦ hno_span_insert hzB hyB hzy (j.val + 1) (by omega) hj2 ⟨hjz, hry⟩⟩
  have cut_of_hadj_all :
      (∀ y ∈ B, ∀ j : Fin P.length, D.Adj y P[j.val] ∨ D.Adj P[j.val] y) →
      ∀ r : ℕ, 2 ≤ r → r ≤ C.length → ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r := by
    intro hadj_all r hr2 hrC
    have h_each : ∀ y ∈ B, ∃ l : Fin P.length,
        (∀ i : Fin P.length, D.Adj y P[i.val] ↔ i.val ≤ l.val) ∧
        (∀ i : Fin P.length, D.Adj P[i.val] y ↔ l.val ≤ i.val) := fun y hyB ↦
      single_vertex_cut_of_no_insert hP.1 (hB_disj_P y hyB)
        (fun w hw ↦ by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw; exact hadj_all y hyB ⟨j, hj⟩)
        (hnoinsB y hyB) (hy_degP y hyB)
    let y₀ := B.head hBne; have hy₀B : y₀ ∈ B := List.head_mem hBne
    choose f_l hf_l using fun y : {v : V // v ∈ B} ↦ h_each y.1 y.2
    have hl_eq : ∀ y : {v : V // v ∈ B}, f_l y = f_l ⟨y₀, hy₀B⟩ := by
      intro y; by_cases hy0 : y.1 = y₀
      · congr 1; exact Subtype.ext hy0
      · set l0 := f_l ⟨y₀, hy₀B⟩; set ly := f_l y
        have hlt_y := ly.isLt; have hlt_y0 := l0.isLt
        have hle1 : ly.val ≤ l0.val := by
          by_contra hlt
          exact hno_span_insert hy₀B y.2 (Ne.symm hy0) (l0.val + 1) (by omega) (by omega)
            ⟨((hf_l ⟨y₀, hy₀B⟩).2 ⟨l0.val, hlt_y0⟩).mpr le_rfl,
              ((hf_l y).1 ⟨l0.val + 1, by omega⟩).mpr (by dsimp; omega)⟩
        have hle2 : l0.val ≤ ly.val := by
          by_contra hlt
          exact hno_span_insert y.2 hy₀B hy0 (ly.val + 1) (by omega) (by omega)
            ⟨((hf_l y).2 ⟨ly.val, hlt_y⟩).mpr le_rfl,
              ((hf_l ⟨y₀, hy₀B⟩).1 ⟨ly.val + 1, by omega⟩).mpr (by dsimp; omega)⟩
        exact Fin.ext (by omega)
    refine cycles_of_path_cut_complete hP.1 hBne hBnd hBk_comp hB_disj_P (f_l ⟨y₀, hy₀B⟩)
      (fun y hyB ↦ hl_eq ⟨y, hyB⟩ ▸ hf_l ⟨y, hyB⟩) r hr2 (by rw [hPBlen]; exact hrC)
  by_cases hA2 : 2 ≤ #(A_part k)
  · have hadj_all : ∀ y ∈ B, ∀ j : Fin P.length, D.Adj y P[j.val] ∨ D.Adj P[j.val] y := by
      intro y hyB j; by_contra hnot; push Not at hnot
      obtain ⟨⟨hj1, hj2⟩, hly, _⟩ := step_missing_of_no_insert hP.1 (hB_disj_P y hyB)
        (hy_degP y hyB) (hnoinsB y hyB) (hendsB y hyB) hnot.1 hnot.2
      have hpos_er : 0 < #(B.toFinset.erase y) := by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hyB),
          List.toFinset_card_of_nodup hBnd]; omega
      obtain ⟨y', hy'mem⟩ := Finset.card_pos.mp hpos_er
      have hy'ne : y' ≠ y := (Finset.mem_erase.mp hy'mem).1
      have hy'B : y' ∈ B := List.mem_toFinset.mp (Finset.mem_erase.mp hy'mem).2
      have hy'_na := hmiss_all hyB hnot.1 hnot.2 y' hy'B
      obtain ⟨_, _, hry'⟩ := step_missing_of_no_insert hP.1 (hB_disj_P y' hy'B)
        (hy_degP y' hy'B) (hnoinsB y' hy'B) (hendsB y' hy'B) hy'_na.1 hy'_na.2
      obtain ⟨H_B, hHB, hHBlen, hHBmem⟩ :=
        exists_complete_hamilton_path_endpoints hBnd hBk_comp hyB hy'B hy'ne.symm
      obtain ⟨u₁, hu₁, u₂, hu₂, H_A, hHA, hHAlen, hHAmem⟩ :=
        exists_isDirectedPathFromTo_of_isCompleteOn (hAcomp k) (by omega)
      obtain ⟨hQ, hQlen, hQsub⟩ := replace_vertex_in_directedPathFromTo hP hHB
        (fun w hw ↦ hB_disj_P w ((hHBmem w).mp hw)) hj1 hj2 hly hry'
      have hQ_HA_disj : List.Disjoint (P.take j.val ++ H_B ++ P.drop (j.val + 1)) H_A := by
        intro w hwQ hwA
        have hwC : w ∈ C := (hQsub w hwQ).elim (cycleSubpath_subset hC.ne_nil b a w)
          fun hwB ↦ cycleOpenBetween_subset hC.ne_nil a b w ((hHBmem w).mp hwB)
        exact ((hAmem w).mpr ⟨k, hHAmem w hwA⟩) hwC
      have hcyc := isDirectedCycle_of_isDirectedPathFromTo
        (isDirectedPathFromTo_append_of_adj hQ hHA hQ_HA_disj (hend_adj k u₁ (.inl hu₁)).1)
        (hend_adj k u₂ (.inl hu₂)).2
      have hle := hmax _ hcyc
      change (P.take j.val ++ H_B ++ P.drop (j.val + 1) ++ H_A).length ≤ C.length at hle
      rw [List.length_append, hQlen, hHBlen, hHAlen] at hle
      dsimp only [P, B] at hPBlen hle ⊢; omega
    exact cut_of_hadj_all hadj_all
  · have hAk_card : #(A_part k) = 1 := by have := (hAne k).card_pos; omega
    have huA_not_P : uA ∉ P := fun h ↦ huA_not_C (cycleSubpath_subset hC.ne_nil b a uA h)
    have huA_ends : D.Adj uA (P.head hP.1.ne_nil) ∧ D.Adj (P.getLast hP.1.ne_nil) uA := by
      rw [cycleSubpath_head hC.ne_nil b a hP.1.ne_nil,
        cycleSubpath_getLast hC.nodup hC.ne_nil b a hP.1.ne_nil]; exact ⟨huxb, hxau⟩
    have huA_adj_all : ∀ j : Fin P.length, D.Adj uA P[j.val] ∨ D.Adj P[j.val] uA :=
      unit_component_adj_all hC hmax hmey hloop hAmem hA_lt hA_no_back huAk hAk_card hP hBne hs2
        hBnd hBk_comp (cycleSubpath_subset hC.ne_nil b a) (cycleOpenBetween_subset hC.ne_nil a b)
        hdisjPB hunionPB hPBlen (hA_deg k uA huAk)
        (fun w hw ↦ ⟨hAB_no k w hw k le_rfl uA huAk, hBA_no k w hw k le_rfl uA huAk⟩)
        huA_ends ⟨(hend_adj k _ (.inr (List.head_mem hBne))).1,
          (hend_adj k _ (.inr (List.getLast_mem hBne))).2⟩ (fun i ↦ hno_ins k uA (.inl huAk) i)
    have huA_degP : D.degreeOn P.toFinset uA = P.length + 1 := by
      have huAC := hA_deg k uA huAk
      change D.degreeOn C.toFinset uA = C.length - B.length + 1 at huAC
      have huAB0 : D.degreeOn B.toFinset uA = 0 := degreeOn_eq_zero_of_not_adj D fun w hw ↦
        ⟨hAB_no k w (List.mem_toFinset.mp hw) k le_rfl uA huAk,
          hBA_no k w (List.mem_toFinset.mp hw) k le_rfl uA huAk⟩
      have hsplit : D.degreeOn C.toFinset uA = D.degreeOn P.toFinset uA +
          D.degreeOn B.toFinset uA := by rw [← hunionPB, degreeOn_union_disjoint D hdisjPB uA]
      omega
    obtain ⟨l_A, hlA_out, hlA_in⟩ := single_vertex_cut_of_no_insert hP.1 huA_not_P
      (fun w hw ↦ by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw; exact huA_adj_all ⟨j, hj⟩)
      (fun i ↦ hno_ins k uA (.inl huAk) i) huA_degP
    intro r hr2 hrC
    by_cases hrP : r ≤ P.length + 1
    · exact cycles_of_path_cut_singleton hP.1 huA_not_P l_A hlA_out hlA_in r hr2 hrP
    · by_cases hadj : ∀ y ∈ B, ∀ j : Fin P.length, D.Adj y P[j.val] ∨ D.Adj P[j.val] y
      · exact cut_of_hadj_all hadj r hr2 hrC
      · push Not at hadj; obtain ⟨y, hyB, j, hyn1, hyn2⟩ := hadj
        obtain ⟨⟨hj1, hj2⟩, _⟩ := step_missing_of_no_insert hP.1 (hB_disj_P y hyB)
          (hy_degP y hyB) (hnoinsB y hyB) (hendsB y hyB) hyn1 hyn2
        let c := r - P.length
        have hc1 : 1 ≤ c := by omega
        have hcB : c ≤ B.length := by omega
        let Bsub := B.take c
        have hBsub_len : Bsub.length = c := by simp [Bsub, Nat.min_eq_left hcB]
        have hBsub_ne : Bsub ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hBsub_nd : Bsub.Nodup := hBnd.sublist (List.take_sublist c B)
        have hBsub_sub : ∀ w ∈ Bsub, w ∈ B := fun _ hw ↦ List.mem_of_mem_take hw
        have hBsub_path :
            D.IsDirectedPathFromTo Bsub (Bsub.head hBsub_ne) (Bsub.getLast hBsub_ne) :=
          ⟨complete_list_directedPath hBsub_ne hBsub_nd
            (fun u hu v hv ↦ hBk_comp (hBsub_sub u hu) (hBsub_sub v hv)),
            List.head?_eq_some_head hBsub_ne, List.getLast?_eq_some_getLast hBsub_ne⟩
        have hhead_mem := hBsub_sub _ (List.head_mem hBsub_ne)
        have hlast_mem := hBsub_sub _ (List.getLast_mem hBsub_ne)
        have hhead_na := hmiss_all hyB hyn1 hyn2 _ hhead_mem
        have hlast_na := hmiss_all hyB hyn1 hyn2 _ hlast_mem
        obtain ⟨_, hl_head, _⟩ := step_missing_of_no_insert hP.1 (hB_disj_P _ hhead_mem)
          (hy_degP _ hhead_mem) (hnoinsB _ hhead_mem) (hendsB _ hhead_mem) hhead_na.1 hhead_na.2
        obtain ⟨_, _, hr_last⟩ := step_missing_of_no_insert hP.1 (hB_disj_P _ hlast_mem)
          (hy_degP _ hlast_mem) (hnoinsB _ hlast_mem) (hendsB _ hlast_mem) hlast_na.1 hlast_na.2
        obtain ⟨hQ, hQlen, hQsub⟩ := replace_vertex_in_directedPathFromTo hP hBsub_path
          (fun w hw ↦ hB_disj_P w (hBsub_sub w hw)) hj1 hj2 hl_head hr_last
        change (P.take j.val ++ Bsub ++ P.drop (j.val + 1)).length =
          P.length - 1 + Bsub.length at hQlen
        have huA_not_Q : uA ∉ P.take j.val ++ Bsub ++ P.drop (j.val + 1) := fun hmem ↦
          (hQsub uA hmem).elim huA_not_P
            (huA_not_C <| cycleOpenBetween_subset hC.ne_nil a b uA <| hBsub_sub uA ·)
        refine ⟨uA :: (P.take j.val ++ Bsub ++ P.drop (j.val + 1)),
          isDirectedCycle_cons_of_pathFromTo hQ huA_not_Q huxb hxau, ?_⟩
        rw [List.length_cons, hQlen, hBsub_len]; omega

end LargeInterval

/-! ### Unit-Interval Setup, Equations (18)–(20), and `n = 1` (`main.tex` lines 470–506) -/

section UnitInterval

variable {V : Type*}

/-- In the unit-interval regime (`|B_k| = 1` for all `k`), the longest cycle `C` has length at
least `3`. -/
theorem unit_interval_three_le_length [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (hB1 : ∀ k : Fin h, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1) :
    3 ≤ C.length := by
  obtain ⟨hh, _⟩ := isAttachmentDecomp_iff.mp hdec
  have hb := hB1 ⟨0, hh⟩
  rw [cycleOpenBetween_length_cyclicDist] at hb
  have hlt := cyclicDist_lt hC.isDirectedPath.length_pos (idx_a ⟨0, hh⟩) (idx_b ⟨0, hh⟩)
  omega

/-- **Unit-interval `A` structure (`main.tex` lines 470–473)**: if `|B_k| = 1` for all `k`, then
every `A_part k` is a singleton (`#(A_part k) = 1`) and `D⟨V \ V(C)⟩` is a transitive
tournament. -/
theorem unit_interval_card_A_eq_one [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (hB1 : ∀ k : Fin h, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1) :
    (∀ k : Fin h, #(A_part k) = 1) ∧ IsTransitiveTournament (D.induce {v : V | v ∉ C}) := by
  obtain ⟨_, _, _, _, hloop, _, hAne, hAmem, _, _, hA_lt, hA_no_back, _, _, _, _, _, _, _, _, _,
    hAB_le, _⟩ := isAttachmentDecomp_iff.mp hdec
  have hcard1 : ∀ k : Fin h, #(A_part k) = 1 := fun k ↦ by
    have h1 := (hAne k).card_pos; have h2 := hAB_le k; rw [hB1 k] at h2; omega
  have huniq : ∀ {k : Fin h} {u v : V}, u ∈ A_part k → v ∈ A_part k → u = v := fun {k} _ _ hu hv ↦
    Finset.card_le_one.mp (hcard1 k).le _ hu _ hv
  refine ⟨hcard1, isTransitiveTournament_iff.mpr ⟨?_, ⟨?_⟩⟩⟩
  · rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hloop.induce _, fun u v huv ↦ ?_⟩
    obtain ⟨ku, hku⟩ := (hAmem u.1).mp u.2; obtain ⟨kv, hkv⟩ := (hAmem v.1).mp v.2
    have hne : ku ≠ kv := fun hEq ↦ huv (Subtype.ext (huniq hku (hEq ▸ hkv)))
    simp only [Digraph.induce_adj]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact iff_of_true (hA_lt ku kv hlt u.1 hku v.1 hkv)
        (hA_no_back ku kv hlt v.1 hkv u.1 hku)
    · exact iff_of_false (hA_no_back kv ku hlt u.1 hku v.1 hkv)
        (not_not.mpr (hA_lt kv ku hlt v.1 hkv u.1 hku))
  · intro u v w huv hvw
    obtain ⟨ku, hku⟩ := (hAmem u.1).mp u.2; obtain ⟨kv, hkv⟩ := (hAmem v.1).mp v.2
    obtain ⟨kw, hkw⟩ := (hAmem w.1).mp w.2
    have huv' : D.Adj u.1 v.1 := Digraph.induce_adj.mp huv
    have hvw' : D.Adj v.1 w.1 := Digraph.induce_adj.mp hvw
    have hlt_uv : ku < kv := by
      by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with hEq | hlt
      · exact hloop u.1 (huniq hku (hEq ▸ hkv) ▸ huv')
      · exact hA_no_back kv ku hlt u.1 hku v.1 hkv huv'
    have hlt_vw : kv < kw := by
      by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with hEq | hlt
      · exact hloop v.1 (huniq hkv (hEq ▸ hkw) ▸ hvw')
      · exact hA_no_back kw kv hlt v.1 hkv w.1 hkw hvw'
    exact Digraph.induce_adj.mpr (hA_lt ku kw (hlt_uv.trans hlt_vw) u.1 hku w.1 hkw)

/-- **Unit-interval `A_0 = {x}` degrees (`main.tex` line 474)**: if `|B_k| = 1` for all `k` and
`x ∈ A_0`, then `A_0 = {x}`, `x ∉ C`, `d(x, V(C)) = |C|`, `d(x) = |V| - 1`, and `x → A \ {x}`
with no backward arcs `A \ {x} → x`. -/
theorem unit_interval_x_degree [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (hB1 : ∀ k : Fin h, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1)
    {k₀ : Fin h} (hk₀ : k₀.val = 0) {x : V} (hx : x ∈ A_part k₀) :
    A_part k₀ = {x} ∧ x ∉ C ∧
      D.degreeOn (by classical exact C.toFinset) x = C.length ∧
      D.totalDegree x = Fintype.card V - 1 ∧
      (∀ z : V, z ∉ C → z ≠ x → D.Adj x z ∧ ¬ D.Adj z x) := by
  classical
  obtain ⟨_, _, _, _, hloop, _, _, hAmem, _, _, hA_lt, hA_no_back, _, _, _, _, _, _, _, _,
    hA_deg, _⟩ := isAttachmentDecomp_iff.mp hdec
  have hm3 := unit_interval_three_le_length hdec hB1
  have hcard1 := (unit_interval_card_A_eq_one hdec hB1).1
  have hAk₀ : A_part k₀ = {x} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hx, fun y hy ↦ Finset.card_le_one.mp (hcard1 k₀).le _ hy _ hx⟩
  have hxC : x ∉ C := (hAmem x).mpr ⟨k₀, hx⟩
  have hdegC : D.degreeOn C.toFinset x = C.length := by
    have hd := hA_deg k₀ x hx; rw [hB1 k₀] at hd; omega
  have hA_adj : ∀ z : V, z ∉ C → z ≠ x → D.Adj x z ∧ ¬ D.Adj z x := by
    intro z hzC hzx
    obtain ⟨j, hj⟩ := (hAmem z).mp hzC
    have hkj : k₀ < j := Fin.lt_def.mpr (by
      rw [hk₀]; refine Nat.pos_of_ne_zero fun hj0 ↦ hzx ?_
      rw [Fin.ext (hj0.trans hk₀.symm), hAk₀, Finset.mem_singleton] at hj; exact hj)
    exact ⟨hA_lt k₀ j hkj x hx z hj, hA_no_back k₀ j hkj z hj x hx⟩
  have htot : D.totalDegree x = Fintype.card V - 1 := by
    let A : Finset V := Finset.univ \ C.toFinset
    have hxA : x ∈ A :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hxC (List.mem_toFinset.mp h)⟩
    have hAcard : #A = Fintype.card V - C.length := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        List.toFinset_card_of_nodup hC.nodup]
    have hCm : C.length < Fintype.card V := by
      have := hC.nodup.length_le_card; have := Finset.card_pos.mpr ⟨x, hxA⟩; omega
    have hAer : D.degreeOn (A.erase x) x = #(A.erase x) := by
      rw [degreeOn_eq_card_filter, Finset.filter_eq_self.mpr fun z hz ↦ (hA_adj z
          (fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz).2).2 (List.mem_toFinset.mpr h))
          (Finset.mem_erase.mp hz).1).1,
        Finset.filter_eq_empty_iff.mpr fun z hz ↦ (hA_adj z
          (fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz).2).2 (List.mem_toFinset.mpr h))
          (Finset.mem_erase.mp hz).1).2,
        Finset.card_empty, add_zero]
    have hdegA : D.degreeOn A x = Fintype.card V - C.length - 1 := by
      rw [← Finset.insert_erase hxA, Finset.insert_eq,
        degreeOn_union_disjoint D (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x A)),
        (degreeOn_singleton_eq_zero_iff D).mpr ⟨hloop x, hloop x⟩, zero_add, hAer,
        Finset.card_erase_of_mem hxA, hAcard]
    have hA_def : Finset.univ \ C.toFinset = A := rfl
    rw [totalDegree_eq_degreeOn_add_compl D C.toFinset x, hA_def]; omega
  exact ⟨hAk₀, hxC, hdegC, htot, hA_adj⟩

/-- Ordered indices `t ∈ [0, C.length)` along `C` where `E(x, C[t]) = ∅`, corresponding to
`t_1 < t_2 < ... < t_n` in `main.tex` line 492. -/
noncomputable def nonAdjCycleIndices (D : Digraph V) (C : List V) (hne : C ≠ [])
    (x : V) : List ℕ :=
  let _inst := Classical.propDecidable
  (List.range C.length).filter fun t ↦
    decide (¬ D.Adj x (cycleGet C hne t) ∧ ¬ D.Adj (cycleGet C hne t) x)

theorem mem_nonAdjCycleIndices {D : Digraph V} {C : List V} (hne : C ≠ []) {x : V} {t : ℕ} :
    t ∈ nonAdjCycleIndices D C hne x ↔
      t < C.length ∧ ¬ D.Adj x (cycleGet C hne t) ∧ ¬ D.Adj (cycleGet C hne t) x := by
  simp [nonAdjCycleIndices]

theorem nonAdjCycleIndices_pairwise_lt (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) :
    (nonAdjCycleIndices D C hne x).Pairwise (· < ·) := List.pairwise_lt_range.filter _

theorem nonAdjCycleIndices_nodup (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) :
    (nonAdjCycleIndices D C hne x).Nodup :=
  (nonAdjCycleIndices_pairwise_lt D C hne x).imp Nat.ne_of_lt

theorem nonAdjCycleIndices_mono {D : Digraph V} {C : List V} {hne : C ≠ []} {x : V}
    {i j : Fin (nonAdjCycleIndices D C hne x).length} (hij : i.val < j.val) :
    (nonAdjCycleIndices D C hne x)[i.val] < (nonAdjCycleIndices D C hne x)[j.val] :=
  List.pairwise_iff_getElem.mp
    (nonAdjCycleIndices_pairwise_lt D C hne x) i.val j.val i.isLt j.isLt hij

private lemma nonAdjCycleIndices_le_of_le {D : Digraph V} {C : List V} {hne : C ≠ []} {x : V}
    {i j : ℕ} (hi : i < (nonAdjCycleIndices D C hne x).length)
    (hj : j < (nonAdjCycleIndices D C hne x).length) (hij : i ≤ j) :
    (nonAdjCycleIndices D C hne x)[i] ≤ (nonAdjCycleIndices D C hne x)[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  exacts [le_rfl, le_of_lt (nonAdjCycleIndices_mono (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hlt)]

theorem nonAdjCycleIndices_nonempty [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (hB1 : ∀ k : Fin h, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1)
    {k₀ : Fin h} (_hk₀ : k₀.val = 0) {x : V} (hx : x ∈ A_part k₀) :
    nonAdjCycleIndices D C hC.ne_nil x ≠ [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBA_no, hAB_no, _⟩ :=
    isAttachmentDecomp_iff.mp hdec
  have hpos := hC.isDirectedPath.length_pos
  have hb := hB1 k₀; rw [cycleOpenBetween_length_cyclicDist] at hb
  have hy_mem : cycleGet C hC.ne_nil (idx_a k₀ + 1) ∈
      cycleOpenBetween C hC.ne_nil (idx_a k₀) (idx_b k₀) :=
    (mem_cycleOpenBetween_iff hC.ne_nil).mpr ⟨0, by omega, by simp⟩
  have hna1 : ¬ D.Adj x (cycleGet C hC.ne_nil ((idx_a k₀ + 1) % C.length)) := by
    rw [cycleGet_mod]; exact hAB_no k₀ _ hy_mem k₀ le_rfl x hx
  have hna2 : ¬ D.Adj (cycleGet C hC.ne_nil ((idx_a k₀ + 1) % C.length)) x := by
    rw [cycleGet_mod]; exact hBA_no k₀ _ hy_mem k₀ le_rfl x hx
  exact List.ne_nil_of_mem
    ((mem_nonAdjCycleIndices hC.ne_nil).mpr ⟨Nat.mod_lt _ hpos, hna1, hna2⟩)

theorem nonAdjCycleIndices_succ_notMem {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    {t : ℕ} (ht : t ∈ nonAdjCycleIndices D C hC.ne_nil x) :
    (t + 1) % C.length ∉ nonAdjCycleIndices D C hC.ne_nil x := by
  intro ht1
  have hax := ((proposition1 hloop hC hmax hxC hdegx t).2.2
    ((mem_nonAdjCycleIndices hC.ne_nil).mp ht).2).2
  have ht1_na := ((mem_nonAdjCycleIndices hC.ne_nil).mp ht1).2.1
  rw [cycleGet_mod] at ht1_na; exact ht1_na hax

/-- The `i`-th cyclic gap path `Q_i := C[x_{t_i + 1}, x_{t_{i+1} - 1}]` between consecutive
indices in `nonAdjCycleIndices D C hne x` (`main.tex` lines 496–500). -/
noncomputable def nonAdjGapPath (D : Digraph V) (C : List V) (hne : C ≠ [])
    (x : V) (i : ℕ) : List V :=
  let ts := nonAdjCycleIndices D C hne x
  let a := ts.getD (i % ts.length) 0
  let b := ts.getD ((i + 1) % ts.length) 0
  cycleSubpath C hne (a + 1) (b + C.length - 1)

theorem nonAdjGapPath_mod (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) (i : ℕ) :
    nonAdjGapPath D C hne x (i % (nonAdjCycleIndices D C hne x).length) =
      nonAdjGapPath D C hne x i := by
  by_cases h0 : (nonAdjCycleIndices D C hne x).length = 0
  · simp [h0]
  · simp only [nonAdjGapPath, Nat.mod_mod _ _, Nat.mod_add_mod]

theorem nonAdjGapPath_eq_cycleSubpath {D : Digraph V} {C : List V} (hne : C ≠ []) {x : V}
    (hts : nonAdjCycleIndices D C hne x ≠ []) (i : ℕ) :
    nonAdjGapPath D C hne x i =
      cycleSubpath C hne
        ((nonAdjCycleIndices D C hne x)[i % (nonAdjCycleIndices D C hne x).length]'
          (Nat.mod_lt _ (List.length_pos_iff.mpr hts)) + 1)
        ((nonAdjCycleIndices D C hne x)[(i + 1) % (nonAdjCycleIndices D C hne x).length]'
          (Nat.mod_lt _ (List.length_pos_iff.mpr hts)) + C.length - 1) := by
  have hpos := List.length_pos_iff.mpr hts
  simp only [nonAdjGapPath, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt _ hpos), Option.getD_some]

private lemma two_le_cyclicDist_nonAdj {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (h2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length) (i : ℕ) :
    let ts := nonAdjCycleIndices D C hC.ne_nil x
    let a := ts[i % ts.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) h2))
    let b := ts[(i + 1) % ts.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) h2))
    a % C.length ≠ b % C.length ∧ 2 ≤ cyclicDist C.length a b := by
  intro ts a b
  have hpos := hC.isDirectedPath.length_pos
  have hts2 : 2 ≤ ts.length := h2
  have ha_lt : a < C.length := ((mem_nonAdjCycleIndices hC.ne_nil).mp (List.getElem_mem _)).1
  have hb_lt : b < C.length := ((mem_nonAdjCycleIndices hC.ne_nil).mp (List.getElem_mem _)).1
  have hk_ne : i % ts.length ≠ (i + 1) % ts.length := by
    rw [← Nat.mod_add_mod]
    by_cases hlt : i % ts.length + 1 < ts.length
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have := Nat.mod_lt i (by omega : 0 < ts.length)
      rw [show i % ts.length + 1 = ts.length by omega, Nat.mod_self]; omega
  have hab_ne : a ≠ b := fun hEq ↦ hk_ne ((List.Nodup.getElem_inj_iff
    (nonAdjCycleIndices_nodup D C hC.ne_nil x)).mp hEq)
  have hab_mod : a % C.length ≠ b % C.length := by
    rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
  have hd_pos := cyclicDist_pos_of_ne hpos hab_mod
  have hd_ne1 : cyclicDist C.length a b ≠ 1 := fun h1 ↦ by
    have hmod := mod_add_cyclicDist hpos a b
    rw [h1, Nat.mod_eq_of_lt hb_lt] at hmod
    have hm : b ∈ ts := List.getElem_mem _
    have hb_mem : (a + 1) % C.length ∈ ts := by rwa [← hmod] at hm
    exact nonAdjCycleIndices_succ_notMem hloop hC hmax hxC hdegx (List.getElem_mem _) hb_mem
  exact ⟨hab_mod, by omega⟩

theorem nonAdjGapPath_eq_cycleOpenBetween {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (h2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length) (i : ℕ) :
    nonAdjGapPath D C hC.ne_nil x i = cycleOpenBetween C hC.ne_nil
      ((nonAdjCycleIndices D C hC.ne_nil x)[i % (nonAdjCycleIndices D C hC.ne_nil x).length]'
        (Nat.mod_lt _ (by omega)))
      ((nonAdjCycleIndices D C hC.ne_nil x)[(i + 1) %
        (nonAdjCycleIndices D C hC.ne_nil x).length]'(Nat.mod_lt _ (by omega))) := by
  have hpos := hC.isDirectedPath.length_pos
  have hm2 := hC.two_le_length_of_isLoopless hloop
  have hts : nonAdjCycleIndices D C hC.ne_nil x ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hab_mod, hd2⟩ := two_le_cyclicDist_nonAdj hloop hC hmax hxC hdegx h2 i
  set ts := nonAdjCycleIndices D C hC.ne_nil x
  have hts_pos : 0 < ts.length := List.length_pos_iff.mpr hts
  set a := ts[i % ts.length]'(Nat.mod_lt _ hts_pos)
  set b := ts[(i + 1) % ts.length]'(Nat.mod_lt _ hts_pos)
  rw [nonAdjGapPath_eq_cycleSubpath hC.ne_nil hts i,
    cycleOpenBetween_eq_cycleSubpath hC.ne_nil hd2]
  have hneq : a % C.length ≠ (b + C.length - 1) % C.length := fun hEq ↦ by
    have hmod : (b + C.length - 1 + 1) % C.length = b % C.length := by
      rw [show b + C.length - 1 + 1 = b + C.length by omega, Nat.add_mod_right]
    have h1 : (a + 1) % C.length = b % C.length := by
      rw [← hmod, Nat.add_mod a 1, hEq, ← Nat.add_mod (b + C.length - 1) 1]
    have hcd : cyclicDist C.length a b = 1 := by
      rw [← cyclicDist_mod_right, ← h1, cyclicDist_mod_right]
      exact cyclicDist_add_self hpos a 1 (by omega)
    omega
  have hd_left :
      cyclicDist C.length (a + 1) (b + C.length - 1) = cyclicDist C.length a b - 2 := by
    rw [cyclicDist_succ_left hpos a (b + C.length - 1) hneq,
      cyclicDist_pred_right hpos a b hab_mod]; omega
  have hd_right : cyclicDist C.length (a + 1) (a + cyclicDist C.length a b - 1) =
      cyclicDist C.length a b - 2 := by
    have hd_lt := cyclicDist_lt hpos a b
    rw [show a + cyclicDist C.length a b - 1 = (a + 1) + (cyclicDist C.length a b - 2) by omega]
    exact cyclicDist_add_self hpos (a + 1) (cyclicDist C.length a b - 2) (by omega)
  rw [cycleSubpath_eq_map_range, cycleSubpath_eq_map_range, hd_left, hd_right]

theorem nonAdjGapPath_length_of_length_eq_one {D : Digraph V} {C : List V} (hne : C ≠ [])
    (hm2 : 2 ≤ C.length) {x : V} (h1 : (nonAdjCycleIndices D C hne x).length = 1) (i : ℕ) :
    (nonAdjGapPath D C hne x i).length = C.length - 1 := by
  have hpos := List.length_pos_iff.mpr hne
  have hts : nonAdjCycleIndices D C hne x ≠ [] := List.ne_nil_of_length_pos (by omega)
  set ts := nonAdjCycleIndices D C hne x
  have hts_pos : 0 < ts.length := List.length_pos_iff.mpr hts
  set a := ts[i % ts.length]'(Nat.mod_lt _ hts_pos)
  set b := ts[(i + 1) % ts.length]'(Nat.mod_lt _ hts_pos)
  have heq : b = a := list_getElem_eq _ _ (by rw [h1, Nat.mod_one, Nat.mod_one])
  rw [nonAdjGapPath_eq_cycleSubpath hne hts i, cycleSubpath_length_cyclicDist]
  change cyclicDist C.length (a + 1) (b + C.length - 1) + 1 = C.length - 1
  rw [heq, show a + C.length - 1 = (a + 1) + (C.length - 2) by omega,
    cyclicDist_add_self hpos _ (C.length - 2) (by omega)]
  omega

theorem nonAdjGapPath_isDirectedPathFromTo {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {x : V} (hts : nonAdjCycleIndices D C hC.ne_nil x ≠ []) (i : ℕ) :
    D.IsDirectedPathFromTo (nonAdjGapPath D C hC.ne_nil x i)
      (cycleGet C hC.ne_nil ((nonAdjCycleIndices D C hC.ne_nil x)[i %
        (nonAdjCycleIndices D C hC.ne_nil x).length]'(Nat.mod_lt _
          (List.length_pos_iff.mpr hts)) + 1))
      (cycleGet C hC.ne_nil ((nonAdjCycleIndices D C hC.ne_nil x)[(i + 1) %
        (nonAdjCycleIndices D C hC.ne_nil x).length]'(Nat.mod_lt _
          (List.length_pos_iff.mpr hts)) + C.length - 1)) := by
  rw [nonAdjGapPath_eq_cycleSubpath hC.ne_nil hts i]
  exact cycleSubpath_isDirectedPathFromTo hC _ _

theorem nonAdjGapPath_subset {D : Digraph V} {C : List V} (hne : C ≠ []) (x : V) (i : ℕ) :
    ∀ w ∈ nonAdjGapPath D C hne x i, w ∈ C := fun w hw ↦ cycleSubpath_subset hne _ _ w hw

theorem nonAdjGapPath_nodup {D : Digraph V} {C : List V} (hnd : C.Nodup) (hne : C ≠ [])
    (x : V) (i : ℕ) : (nonAdjGapPath D C hne x i).Nodup := cycleSubpath_nodup hnd hne _ _

theorem nonAdjGapPath_length_pos (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) (i : ℕ) :
    1 ≤ (nonAdjGapPath D C hne x i).length := by
  dsimp only [nonAdjGapPath]; rw [cycleSubpath_length_cyclicDist]; omega

private lemma in_gap_iff_ge2 {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (h2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length)
    (k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length) {c : ℕ} (hc : c < C.length) :
    cycleGet C hC.ne_nil c ∈ nonAdjGapPath D C hC.ne_nil x k.val ↔
      if hk : k.val + 1 < (nonAdjCycleIndices D C hC.ne_nil x).length then
        (nonAdjCycleIndices D C hC.ne_nil x)[k.val] < c ∧
          c < (nonAdjCycleIndices D C hC.ne_nil x)[k.val + 1]
      else
        (nonAdjCycleIndices D C hC.ne_nil x)[k.val] < c ∨
          c < (nonAdjCycleIndices D C hC.ne_nil x)[0]'(by omega) := by
  have hpos := hC.isDirectedPath.length_pos
  have hk_lt := k.isLt
  have hget_k : (nonAdjCycleIndices D C hC.ne_nil x)[k.val %
      (nonAdjCycleIndices D C hC.ne_nil x).length]'(Nat.mod_lt _ (by omega)) =
      (nonAdjCycleIndices D C hC.ne_nil x)[k.val]'hk_lt :=
    list_getElem_eq _ _ (Nat.mod_eq_of_lt hk_lt)
  rw [nonAdjGapPath_eq_cycleOpenBetween hloop hC hmax hxC hdegx h2 k.val, hget_k,
    cycleGet_mem_cycleOpenBetween_iff hC.nodup hC.ne_nil]
  have hmem_lt : ∀ t ∈ nonAdjCycleIndices D C hC.ne_nil x, t < C.length := fun _ ht ↦
    ((mem_nonAdjCycleIndices hC.ne_nil).mp ht).1
  have ha_lt := hmem_lt _ (List.getElem_mem hk_lt)
  split_ifs with hk
  · have hget_k1 : (nonAdjCycleIndices D C hC.ne_nil x)[(k.val + 1) %
        (nonAdjCycleIndices D C hC.ne_nil x).length]'(Nat.mod_lt _ (by omega)) =
        (nonAdjCycleIndices D C hC.ne_nil x)[k.val + 1]'hk :=
      list_getElem_eq _ _ (Nat.mod_eq_of_lt hk)
    have hb_lt := hmem_lt _ (List.getElem_mem hk)
    have hab := nonAdjCycleIndices_mono (i := k) (j := ⟨k.val + 1, hk⟩) (by dsimp; omega)
    dsimp only at hab; rw [hget_k1, cyclicDist_lt_sub hpos hab.le hb_lt]; constructor
    · rintro ⟨hc1, hcb⟩; by_cases hca : (nonAdjCycleIndices D C hC.ne_nil x)[k.val] < c
      · rw [cyclicDist_lt_sub hpos hca.le hc] at hcb; exact ⟨hca, by omega⟩
      · rcases eq_or_lt_of_le (not_lt.mp hca) with hEq | hlt_ca
        · rw [hEq, (cyclicDist_eq_zero_iff hpos _ _).mpr rfl] at hc1; omega
        · rw [cyclicDist_wrap hpos hc hlt_ca ha_lt] at hcb; omega
    · rintro ⟨hca, hcb⟩; rw [cyclicDist_lt_sub hpos hca.le hc]; omega
  · have h0_lt : 0 < (nonAdjCycleIndices D C hC.ne_nil x).length := by omega
    have hget_0 : (nonAdjCycleIndices D C hC.ne_nil x)[(k.val + 1) %
        (nonAdjCycleIndices D C hC.ne_nil x).length]'(Nat.mod_lt _ h0_lt) =
        (nonAdjCycleIndices D C hC.ne_nil x)[0]'h0_lt :=
      list_getElem_eq _ _ (by
        rw [show k.val + 1 = (nonAdjCycleIndices D C hC.ne_nil x).length by omega, Nat.mod_self])
    have hb_lt := hmem_lt _ (List.getElem_mem h0_lt)
    have hba := nonAdjCycleIndices_mono (i := ⟨0, h0_lt⟩) (j := k) (by dsimp; omega)
    dsimp only at hba; rw [hget_0, cyclicDist_wrap hpos hb_lt hba ha_lt]; constructor
    · rintro ⟨hc1, hcb⟩; by_cases hca : (nonAdjCycleIndices D C hC.ne_nil x)[k.val] < c
      · exact .inl hca
      · rcases eq_or_lt_of_le (not_lt.mp hca) with hEq | hlt_ca
        · rw [hEq, (cyclicDist_eq_zero_iff hpos _ _).mpr rfl] at hc1; omega
        · rw [cyclicDist_wrap hpos hc hlt_ca ha_lt] at hcb; exact .inr (by omega)
    · rintro (hca | hcb)
      · rw [cyclicDist_lt_sub hpos hca.le hc]; omega
      · rw [cyclicDist_wrap hpos hc (hcb.trans hba) ha_lt]; omega

private lemma mem_nonAdjGapPath_of_length_eq_one {D : Digraph V} {C : List V}
    (hnd : C.Nodup) (hne : C ≠ []) (hm2 : 2 ≤ C.length) {x : V}
    (h1 : (nonAdjCycleIndices D C hne x).length = 1)
    (k : Fin (nonAdjCycleIndices D C hne x).length) {c : ℕ} (hc : c < C.length) :
    cycleGet C hne c ∈ nonAdjGapPath D C hne x k.val ↔
      c ≠ (nonAdjCycleIndices D C hne x)[0]'(by omega) := by
  have hpos := List.length_pos_iff.mpr hne
  have hts : nonAdjCycleIndices D C hne x ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hts_pos : 0 < (nonAdjCycleIndices D C hne x).length := List.length_pos_iff.mpr hts
  have hk0 : k.val = 0 := by omega
  have heq1 : (nonAdjCycleIndices D C hne x)[k.val %
      (nonAdjCycleIndices D C hne x).length]'(Nat.mod_lt _ hts_pos) =
      (nonAdjCycleIndices D C hne x)[0]'(by omega) := list_getElem_eq _ _ (by simp [hk0])
  have heq2 : (nonAdjCycleIndices D C hne x)[(k.val + 1) %
      (nonAdjCycleIndices D C hne x).length]'(Nat.mod_lt _ hts_pos) =
      (nonAdjCycleIndices D C hne x)[0]'(by omega) := list_getElem_eq _ _ (by simp [hk0, h1])
  rw [nonAdjGapPath_eq_cycleSubpath hne hts k.val, heq1, heq2,
    cycleGet_mem_cycleSubpath_iff hnd hne]
  set t₀ := (nonAdjCycleIndices D C hne x)[0]'(by omega)
  have hd1 : cyclicDist C.length (t₀ + 1) (t₀ + C.length - 1) = C.length - 2 := by
    rw [show t₀ + C.length - 1 = (t₀ + 1) + (C.length - 2) by omega]
    exact cyclicDist_add_self hpos _ (C.length - 2) (by omega)
  have ht0_lt : t₀ < C.length := ((mem_nonAdjCycleIndices hne).mp (List.getElem_mem hts_pos)).1
  have hd_t0 : cyclicDist C.length (t₀ + 1) t₀ = C.length - 1 := by
    have hmod : t₀ % C.length = (t₀ + 1 + (C.length - 1)) % C.length := by
      rw [show t₀ + 1 + (C.length - 1) = t₀ + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt ht0_lt]
    rw [← cyclicDist_mod_right, hmod, cyclicDist_mod_right]
    exact cyclicDist_add_self hpos _ (C.length - 1) (by omega)
  rw [hd1]; constructor
  · intro hle hEq; subst hEq; omega
  · intro hc_ne
    have hne' : cyclicDist C.length (t₀ + 1) c ≠ C.length - 1 := fun hEq ↦ by
      have hmod1 := mod_add_cyclicDist hpos (t₀ + 1) c
      have hmod2 := mod_add_cyclicDist hpos (t₀ + 1) t₀
      rw [hEq] at hmod1; rw [hd_t0] at hmod2
      have hmod := hmod1.symm.trans hmod2
      rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt ht0_lt] at hmod; exact hc_ne hmod
    have := cyclicDist_lt hpos (t₀ + 1) c; omega

private lemma not_insert_nonAdjGapPath {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hts : nonAdjCycleIndices D C hC.ne_nil x ≠ []) (i : ℕ) :
    ∀ j : Fin ((nonAdjGapPath D C hC.ne_nil x i).length - 1),
      ¬ (D.Adj ((nonAdjGapPath D C hC.ne_nil x i)[j.val]'(by omega)) x ∧
        D.Adj x ((nonAdjGapPath D C hC.ne_nil x i)[j.val + 1]'(by omega))) := by
  intro j ⟨h1, h2⟩
  have hEq := nonAdjGapPath_eq_cycleSubpath hC.ne_nil hts i
  have hg1 : (nonAdjGapPath D C hC.ne_nil x i)[j.val]'(by omega) =
      (cycleSubpath C hC.ne_nil _ _)[j.val]'(by rw [← hEq]; omega) := by simp only [hEq]
  have hg2 : (nonAdjGapPath D C hC.ne_nil x i)[j.val + 1]'(by omega) =
      (cycleSubpath C hC.ne_nil _ _)[j.val + 1]'(by rw [← hEq]; omega) := by simp only [hEq]
  exact not_insert_cycleSubpath hC hmax hxC _ _ ⟨j.val, by rw [← hEq]; exact j.isLt⟩
    ⟨hg1 ▸ h1, hg2 ▸ h2⟩

private lemma nonAdjGapPath_partition_deg {D : Digraph V} (hloop : D.IsLoopless)
    {C : List V} (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hts : nonAdjCycleIndices D C hC.ne_nil x ≠ []) :
    (∀ k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length,
      ∀ w ∈ nonAdjGapPath D C hC.ne_nil x k.val, D.Adj x w ∨ D.Adj w x) ∧
    (∀ k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length,
      D.degreeOn (by classical exact (nonAdjGapPath D C hC.ne_nil x k.val).toFinset) x =
        (nonAdjGapPath D C hC.ne_nil x k.val).length + 1) := by
  classical
  have hm2 := hC.two_le_length_of_isLoopless hloop
  have hts_pos : 0 < (nonAdjCycleIndices D C hC.ne_nil x).length := List.length_pos_iff.mpr hts
  have hget_c : ∀ w ∈ C, ∃ c < C.length, cycleGet C hC.ne_nil c = w := fun w hw ↦ by
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hw
    exact ⟨c, hc, by rw [cycleGet_def]; congr 1; exact Nat.mod_eq_of_lt hc⟩
  let gap : Fin (nonAdjCycleIndices D C hC.ne_nil x).length → List V :=
    fun k ↦ nonAdjGapPath D C hC.ne_nil x k.val
  let Nx : Finset V := (nonAdjCycleIndices D C hC.ne_nil x).toFinset.image (cycleGet C hC.ne_nil)
  have hNx_card : #Nx = (nonAdjCycleIndices D C hC.ne_nil x).length := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hEq ↦ by
      have ha' := ((mem_nonAdjCycleIndices hC.ne_nil).mp (List.mem_toFinset.mp ha)).1
      have hb' := ((mem_nonAdjCycleIndices hC.ne_nil).mp (List.mem_toFinset.mp hb)).1
      have hmod := (cycleGet_inj_mod hC.nodup hC.ne_nil).mp hEq
      rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod),
      List.toFinset_card_of_nodup (nonAdjCycleIndices_nodup D C hC.ne_nil x)]
  have hNx_mem : ∀ c < C.length,
      cycleGet C hC.ne_nil c ∈ Nx ↔ c ∈ nonAdjCycleIndices D C hC.ne_nil x := fun c hc ↦ by
    simp only [Nx, Finset.mem_image, List.mem_toFinset]; constructor
    · rintro ⟨t, ht, hEq⟩
      have ht' := ((mem_nonAdjCycleIndices hC.ne_nil).mp ht).1
      have hmod := (cycleGet_inj_mod hC.nodup hC.ne_nil).mp hEq
      rw [Nat.mod_eq_of_lt ht', Nat.mod_eq_of_lt hc] at hmod; rwa [← hmod]
    · exact fun hc_ts ↦ ⟨c, hc_ts, rfl⟩
  have hNx_sub : Nx ⊆ C.toFinset := fun _ hw ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw; exact List.mem_toFinset.mpr (cycleGet_mem _ _ t)
  have hgap_disj :
      ((Finset.univ : Finset (Fin (nonAdjCycleIndices D C hC.ne_nil x).length)) :
        Set _).PairwiseDisjoint fun k ↦ (gap k).toFinset := by
    by_cases h1 : (nonAdjCycleIndices D C hC.ne_nil x).length = 1
    · intro k₁ _ k₂ _ hne; exact (hne (Fin.ext (by omega))).elim
    · have h2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length := by omega
      intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro w hw1 hw2; rw [List.mem_toFinset] at hw1 hw2
      obtain ⟨c, hc, rfl⟩ := hget_c w (nonAdjGapPath_subset hC.ne_nil x k₁.val w hw1)
      have hpair : ∀ {a b : Fin (nonAdjCycleIndices D C hC.ne_nil x).length}, a.val < b.val →
          ¬ (cycleGet C hC.ne_nil c ∈ nonAdjGapPath D C hC.ne_nil x a.val ∧
            cycleGet C hC.ne_nil c ∈ nonAdjGapPath D C hC.ne_nil x b.val) := by
        intro a b hab ⟨ha, hb⟩
        have hga := (in_gap_iff_ge2 hloop hC hmax hxC hdegx h2 a hc).mp ha
        have hgb := (in_gap_iff_ge2 hloop hC hmax hxC hdegx h2 b hc).mp hb
        have hka : a.val + 1 < (nonAdjCycleIndices D C hC.ne_nil x).length := by omega
        split_ifs at hga
        have hle_ab := nonAdjCycleIndices_le_of_le (x := x) hka b.isLt (by omega)
        split_ifs at hgb
        · omega
        · have hle0 := nonAdjCycleIndices_le_of_le (x := x) (by omega) a.isLt (Nat.zero_le _)
          omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      exacts [hpair hlt ⟨hw1, hw2⟩, hpair hlt ⟨hw2, hw1⟩]
  have hgap_disj_Nx : Disjoint Nx
      (Finset.univ.biUnion fun k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length ↦
        (gap k).toFinset) := by
    rw [Finset.disjoint_left]; intro w hwNx hwG
    rw [Finset.mem_biUnion] at hwG; obtain ⟨k, _, hwk⟩ := hwG; rw [List.mem_toFinset] at hwk
    obtain ⟨c, hc, rfl⟩ := hget_c w (nonAdjGapPath_subset hC.ne_nil x k.val w hwk)
    obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem ((hNx_mem c hc).mp hwNx)
    by_cases h1 : (nonAdjCycleIndices D C hC.ne_nil x).length = 1
    · exact (mem_nonAdjGapPath_of_length_eq_one hC.nodup hC.ne_nil hm2 h1 k hc).mp hwk
        (hcj ▸ list_getElem_eq _ _ (by omega : j = 0))
    · have h2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length := by omega
      have hg := (in_gap_iff_ge2 hloop hC hmax hxC hdegx h2 k hc).mp hwk
      split_ifs at hg with hk
      · rcases lt_trichotomy j k.val with hjk | rfl | hjk
        · have := nonAdjCycleIndices_mono (i := ⟨j, hj⟩) (j := k) hjk; dsimp at this; omega
        · omega
        · have := nonAdjCycleIndices_le_of_le (x := x) hk hj (by omega); omega
      · rcases hg with hlt | hlt
        · have := nonAdjCycleIndices_le_of_le (x := x) hj k.isLt (by omega); omega
        · have := nonAdjCycleIndices_le_of_le (x := x) (by omega) hj (Nat.zero_le _); omega
  have hC_part : C.toFinset = Nx ∪ Finset.univ.biUnion
      fun k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length ↦ (gap k).toFinset := by
    ext w; simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · intro hwC; by_cases hwNx : w ∈ Nx
      · exact .inl hwNx
      · right; obtain ⟨c, hc, rfl⟩ := hget_c w hwC
        have hc_not_ts : c ∉ nonAdjCycleIndices D C hC.ne_nil x := fun h ↦
          hwNx ((hNx_mem c hc).mpr h)
        by_cases h1 : (nonAdjCycleIndices D C hC.ne_nil x).length = 1
        · exact ⟨⟨0, hts_pos⟩, (mem_nonAdjGapPath_of_length_eq_one hC.nodup hC.ne_nil hm2 h1
            ⟨0, hts_pos⟩ hc).mpr fun hEq ↦ hc_not_ts (hEq ▸ List.getElem_mem hts_pos)⟩
        · have h2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length := by omega
          by_cases hwrap : c < (nonAdjCycleIndices D C hC.ne_nil x)[0]'(by omega) ∨
              (nonAdjCycleIndices D C hC.ne_nil x)[
                (nonAdjCycleIndices D C hC.ne_nil x).length - 1]'(by omega) < c
          · refine ⟨⟨(nonAdjCycleIndices D C hC.ne_nil x).length - 1, by omega⟩,
              (in_gap_iff_ge2 hloop hC hmax hxC hdegx h2 _ hc).mpr ?_⟩
            split_ifs with hlt
            · dsimp at hlt; omega
            · exact hwrap.symm
          · rw [not_or, not_lt, not_lt] at hwrap
            have h0_lt : (nonAdjCycleIndices D C hC.ne_nil x)[0]'(by omega) < c :=
              Nat.lt_of_le_of_ne hwrap.1 fun hEq ↦ hc_not_ts (hEq ▸ List.getElem_mem (by omega))
            let S := Finset.univ.filter fun j : Fin (nonAdjCycleIndices D C hC.ne_nil x).length ↦
              (nonAdjCycleIndices D C hC.ne_nil x)[j.val] < c
            obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image (fun j ↦ j.val)
              ⟨⟨0, hts_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_lt⟩⟩
            have htk_lt := (Finset.mem_filter.mp hkS).2
            have hk_lt_last : k.val + 1 < (nonAdjCycleIndices D C hC.ne_nil x).length := by
              by_contra hge; have := list_getElem_eq k.isLt (by omega :
                (nonAdjCycleIndices D C hC.ne_nil x).length - 1 <
                (nonAdjCycleIndices D C hC.ne_nil x).length) (by omega); omega
            have hnot_gt : ¬ ((nonAdjCycleIndices D C hC.ne_nil x)[k.val + 1] < c) := fun hlt ↦ by
              have := hkmax ⟨k.val + 1, hk_lt_last⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              dsimp at this; omega
            have hc_ne : (nonAdjCycleIndices D C hC.ne_nil x)[k.val + 1] ≠ c := fun hEq ↦
              hc_not_ts (hEq ▸ List.getElem_mem hk_lt_last)
            refine ⟨k, (in_gap_iff_ge2 hloop hC hmax hxC hdegx h2 k hc).mpr ?_⟩
            split_ifs; omega
    · exact fun h ↦ h.elim (fun hwNx ↦ List.mem_toFinset.mp (hNx_sub hwNx))
        fun ⟨k, hwk⟩ ↦ nonAdjGapPath_subset hC.ne_nil x k.val w hwk
  have hadj_gaps : ∀ k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length,
      ∀ w ∈ gap k, D.Adj x w ∨ D.Adj w x := fun k w hw ↦ by
    by_contra hnot; push Not at hnot
    obtain ⟨c, hc, rfl⟩ := hget_c w (nonAdjGapPath_subset hC.ne_nil x k.val w hw)
    have hwNx : cycleGet C hC.ne_nil c ∈ Nx :=
      (hNx_mem c hc).mpr ((mem_nonAdjCycleIndices hC.ne_nil).mpr ⟨hc, hnot⟩)
    exact Finset.disjoint_left.mp hgap_disj_Nx hwNx
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, List.mem_toFinset.mpr hw⟩)
  have hgap_card_sum :
      ∑ k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length, ((gap k).length + 1) = C.length := by
    have hcard := congrArg Finset.card hC_part
    rw [List.toFinset_card_of_nodup hC.nodup, Finset.card_union_of_disjoint hgap_disj_Nx,
      Finset.card_biUnion (fun a ha b hb h ↦ hgap_disj ha hb h), hNx_card] at hcard
    have hglen : ∑ k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length, #(gap k).toFinset =
        ∑ k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length, (gap k).length :=
      Finset.sum_congr rfl fun k _ ↦
        List.toFinset_card_of_nodup (nonAdjGapPath_nodup hC.nodup hC.ne_nil x k.val)
    rw [hglen] at hcard
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]; omega
  have hle_all : ∀ k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length,
      D.degreeOn (gap k).toFinset x ≤ (gap k).length + 1 := fun k ↦
    degreeOn_directedPath_le_add_one (nonAdjGapPath_isDirectedPathFromTo hC hts k.val).1
      (fun h ↦ hxC (nonAdjGapPath_subset hC.ne_nil x k.val x h))
      (not_insert_nonAdjGapPath hC hmax hxC hts k.val)
  have hsum_eq : ∑ k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length,
      D.degreeOn (gap k).toFinset x =
      ∑ k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length, ((gap k).length + 1) := by
    have hN0 : D.degreeOn Nx x = 0 := degreeOn_eq_zero_of_not_adj D fun w hw ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      exact ((mem_nonAdjCycleIndices hC.ne_nil).mp (List.mem_toFinset.mp ht)).2
    rw [hgap_card_sum, ← hdegx, hC_part, degreeOn_union_disjoint D hgap_disj_Nx x, hN0, zero_add,
      degreeOn_biUnion_pairwiseDisjoint D Finset.univ (fun k ↦ (gap k).toFinset) hgap_disj x]
  exact ⟨hadj_gaps, fun k ↦
    ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle_all j)).mp hsum_eq) k (Finset.mem_univ k)⟩

/-- **Equation (18) (`main.tex` line 494)**: for every `t ∈ nonAdjCycleIndices D C _ x`,
`x_t^- → x` and `x → x_t^+`. -/
theorem unit_interval_eq18 [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (hB1 : ∀ k : Fin h, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1)
    {k₀ : Fin h} (hk₀ : k₀.val = 0) {x : V} (hx : x ∈ A_part k₀)
    {t : ℕ} (ht : t ∈ nonAdjCycleIndices D C hC.ne_nil x) :
    D.Adj (cycleGet C hC.ne_nil (t + C.length - 1)) x ∧
      D.Adj x (cycleGet C hC.ne_nil (t + 1)) := by
  obtain ⟨_, hmax, _, _, hloop, _⟩ := isAttachmentDecomp_iff.mp hdec
  obtain ⟨_, hxC, hdegC, _⟩ := unit_interval_x_degree hdec hB1 hk₀ hx
  exact (proposition1 hloop hC hmax hxC hdegC t).2.2 ((mem_nonAdjCycleIndices hC.ne_nil).mp ht).2

/-- **Equation (19) (`main.tex` lines 498–500)**: for every gap index `i : ℕ`, `x` satisfies
`d(x, Q_i) = |Q_i| + 1` and admits a monotone cut `l_i : Fin Q_i.length` separating `O(x, Q_i)`
from `I(x, Q_i)`. -/
theorem unit_interval_eq19 [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (hB1 : ∀ k : Fin h, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1)
    {k₀ : Fin h} (hk₀ : k₀.val = 0) {x : V} (hx : x ∈ A_part k₀) (i : ℕ) :
    D.degreeOn (by classical exact (nonAdjGapPath D C hC.ne_nil x i).toFinset) x =
      (nonAdjGapPath D C hC.ne_nil x i).length + 1 ∧
    ∃ l : Fin (nonAdjGapPath D C hC.ne_nil x i).length,
      (∀ j : Fin (nonAdjGapPath D C hC.ne_nil x i).length,
        D.Adj x ((nonAdjGapPath D C hC.ne_nil x i)[j.val]) ↔ j.val ≤ l.val) ∧
      (∀ j : Fin (nonAdjGapPath D C hC.ne_nil x i).length,
        D.Adj ((nonAdjGapPath D C hC.ne_nil x i)[j.val]) x ↔ l.val ≤ j.val) := by
  classical
  obtain ⟨_, hmax, _, _, hloop, _⟩ := isAttachmentDecomp_iff.mp hdec
  obtain ⟨_, hxC, hdegC, _⟩ := unit_interval_x_degree hdec hB1 hk₀ hx
  have hts := nonAdjCycleIndices_nonempty hdec hB1 hk₀ hx
  let k : Fin (nonAdjCycleIndices D C hC.ne_nil x).length :=
    ⟨i % _, Nat.mod_lt _ (List.length_pos_iff.mpr hts)⟩
  obtain ⟨hadj, hdeg⟩ := nonAdjGapPath_partition_deg hloop hC hmax hxC hdegC hts
  have hmod := nonAdjGapPath_mod D C hC.ne_nil x i
  have hdeg_i : D.degreeOn (nonAdjGapPath D C hC.ne_nil x i).toFinset x =
      (nonAdjGapPath D C hC.ne_nil x i).length + 1 := by rw [← hmod]; exact hdeg k
  exact ⟨hdeg_i, single_vertex_cut_of_no_insert (nonAdjGapPath_isDirectedPathFromTo hC hts i).1
    (fun h ↦ hxC (nonAdjGapPath_subset hC.ne_nil x i x h))
    (fun w hw ↦ by rw [← hmod] at hw; exact hadj k w hw)
    (not_insert_nonAdjGapPath hC hmax hxC hts i) hdeg_i⟩

/-- **Equation (20) (`main.tex` line 504)**: every non-adjacent cycle vertex `y = x_{t_i}`
satisfies `d(y, V(C)) = |C|`, `d(y) = |V| - 1`, `y → A \ {x}`, and `E(A → y) = ∅`. -/
theorem unit_interval_eq20 [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (hB1 : ∀ k : Fin h, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1)
    {k₀ : Fin h} (hk₀ : k₀.val = 0) {x : V} (hx : x ∈ A_part k₀)
    {t : ℕ} (ht : t ∈ nonAdjCycleIndices D C hC.ne_nil x) :
    D.degreeOn (by classical exact C.toFinset) (cycleGet C hC.ne_nil t) = C.length ∧
    D.totalDegree (cycleGet C hC.ne_nil t) = Fintype.card V - 1 ∧
    (∀ w : V, w ∉ C → w ≠ x → D.Adj (cycleGet C hC.ne_nil t) w) ∧
    (∀ w : V, w ∉ C → ¬ D.Adj w (cycleGet C hC.ne_nil t)) := by
  classical
  obtain ⟨_, hmax, _, hmey, hloop, _⟩ := isAttachmentDecomp_iff.mp hdec
  obtain ⟨_, hxC, _, _, hxA⟩ := unit_interval_x_degree hdec hB1 hk₀ hx
  have hm3 := unit_interval_three_le_length hdec hB1
  have hpos := hC.isDirectedPath.length_pos
  set y := cycleGet C hC.ne_nil t
  have hyC : y ∈ C := cycleGet_mem C hC.ne_nil t
  have hy_na : ¬ D.Adj x y ∧ ¬ D.Adj y x := ((mem_nonAdjCycleIndices hC.ne_nil).mp ht).2
  obtain ⟨hpred_x, hx_succ⟩ := unit_interval_eq18 hdec hB1 hk₀ hx ht
  set P := cycleSubpath C hC.ne_nil (t + 1) (t + C.length - 1)
  have hP := cycleSubpath_isDirectedPathFromTo hC (t + 1) (t + C.length - 1)
  have hd_P : cyclicDist C.length (t + 1) (t + C.length - 1) = C.length - 2 := by
    rw [show t + C.length - 1 = (t + 1) + (C.length - 2) by omega]
    exact cyclicDist_add_self hpos _ (C.length - 2) (by omega)
  have hPlen : P.length = C.length - 1 := by rw [cycleSubpath_length_cyclicDist, hd_P]; omega
  have hy_not_P : y ∉ P := by
    dsimp only [P, y]; rw [cycleGet_mem_cycleSubpath_iff hC.nodup hC.ne_nil]
    have hmod : t % C.length = (t + 1 + (C.length - 1)) % C.length := by
      rw [show t + 1 + (C.length - 1) = t + C.length by omega, Nat.add_mod_right]
    rw [← cyclicDist_mod_right, hmod, cyclicDist_mod_right,
      cyclicDist_add_self hpos _ (C.length - 1) (by omega), hd_P]; omega
  have hPsub : ∀ w ∈ P, w ∈ C := cycleSubpath_subset hC.ne_nil _ _
  have hC_fin : C.toFinset = insert y P.toFinset := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨List.mem_toFinset.mpr hyC, fun _ hw ↦ List.mem_toFinset.mpr
        (hPsub _ (List.mem_toFinset.mp hw))⟩) ?_).symm
    rw [Finset.card_insert_of_notMem (by simpa using hy_not_P),
      List.toFinset_card_of_nodup hP.1.nodup, List.toFinset_card_of_nodup hC.nodup, hPlen]; omega
  have hnoins_P_y : ∀ i : Fin (P.length - 1),
      ¬ (D.Adj (P[i.val]'(by omega)) y ∧ D.Adj y (P[i.val + 1]'(by omega))) := by
    intro i ⟨h1, h2⟩
    obtain ⟨Q, hQ, hQlen, hQsub⟩ := insert_into_directedPathFromTo hP hy_not_P i h1 h2
    have hxQ : x ∉ Q := fun hx_mem ↦ hxC (((hQsub x).mp hx_mem).elim (hPsub x) (· ▸ hyC))
    have hcyc := isDirectedCycle_cons_of_pathFromTo hQ hxQ hx_succ hpred_x
    have := hmax (x :: Q) hcyc; rw [List.length_cons, hQlen, hPlen] at this; omega
  have hdegC_le : D.degreeOn C.toFinset y ≤ C.length := by
    have hdP := degreeOn_directedPath_le_add_one hP.1 hy_not_P hnoins_P_y
    change D.degreeOn P.toFinset y ≤ P.length + 1 at hdP
    rw [hC_fin, Finset.insert_eq, degreeOn_union_disjoint D
      (Finset.disjoint_singleton_left.mpr (by simpa using hy_not_P)),
      (degreeOn_singleton_eq_zero_iff D).mpr ⟨hloop y, hloop y⟩, zero_add]; omega
  have hno_in_A : ∀ w : V, w ∉ C → ¬ D.Adj w y := by
    intro w hwC hwy
    have hwx : w ≠ x := fun hEq ↦ hy_na.1 (hEq ▸ hwy)
    have hdisj : List.Disjoint P [x, w, y] := fun z hzP hz3 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz3
      rcases hz3 with rfl | rfl | rfl; exacts [hxC (hPsub _ hzP), hwC (hPsub _ hzP), hy_not_P hzP]
    have hR : D.IsDirectedPathFromTo [x, w, y] x y :=
      ⟨⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨by
          simp [hwx.symm, show x ≠ y from fun h ↦ hxC (h ▸ hyC)],
          List.nodup_cons.mpr ⟨by simp [show w ≠ y from fun h ↦ hwC (h ▸ hyC)],
            List.nodup_singleton _⟩⟩,
        List.isChain_cons_cons.mpr ⟨(hxA w hwC hwx).1,
          List.isChain_cons_cons.mpr ⟨hwy, List.isChain_singleton _⟩⟩⟩, rfl, rfl⟩
    have hcyc := isDirectedCycle_of_isDirectedPathFromTo
      (isDirectedPathFromTo_append_of_adj hP hR hdisj hpred_x) (adj_cycleGet hC t)
    have := hmax (P ++ [x, w, y]) hcyc
    rw [List.length_append, hPlen] at this; simp at this; omega
  let A : Finset V := Finset.univ \ C.toFinset
  have hxA_mem : x ∈ A :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hxC (List.mem_toFinset.mp h)⟩
  have hAcard : #A = Fintype.card V - C.length := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      List.toFinset_card_of_nodup hC.nodup]
  have hCm : C.length < Fintype.card V := by
    have := hC.nodup.length_le_card; have := Finset.card_pos.mpr ⟨x, hxA_mem⟩; omega
  have hdegA_split : D.degreeOn A y = D.degreeOn (A.erase x) y := by
    conv_lhs => rw [← Finset.insert_erase hxA_mem, Finset.insert_eq]
    rw [degreeOn_union_disjoint D (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x A)),
      (degreeOn_singleton_eq_zero_iff D).mpr ⟨hy_na.2, hy_na.1⟩, zero_add]
  have hAer_le : D.degreeOn (A.erase x) y ≤ Fintype.card V - C.length - 1 := by
    have hle := degreeOn_le_card_of_not_adj_in D (S := A.erase x) (x := y) fun w hw ↦ hno_in_A w
      fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw).2).2 (List.mem_toFinset.mpr h)
    rwa [Finset.card_erase_of_mem hxA_mem, hAcard] at hle
  have htot_split := totalDegree_eq_degreeOn_add_compl D C.toFinset y
  change D.totalDegree y = D.degreeOn C.toFinset y + D.degreeOn A y at htot_split
  have hM := hmey (fun hEq : x = y ↦ hxC (hEq ▸ hyC)) hy_na.1 hy_na.2
  have htot_y : D.totalDegree y = Fintype.card V - 1 := by omega
  have hdegC : D.degreeOn C.toFinset y = C.length := by omega
  have hAer_eq : D.degreeOn (A.erase x) y = #(A.erase x) := by
    rw [Finset.card_erase_of_mem hxA_mem, hAcard]; omega
  have hy_out_A := forall_adj_out_of_degreeOn_eq_card D (fun w hw ↦ hno_in_A w
    fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw).2).2 (List.mem_toFinset.mpr h)) hAer_eq
  refine ⟨hdegC, htot_y, fun w hwC hwx ↦ hy_out_A w (Finset.mem_erase.mpr
    ⟨hwx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hwC (List.mem_toFinset.mp h)⟩⟩),
    hno_in_A⟩

/-- **Theorem D, Statement IV (`n = 1` case, `main.tex` line 506)**: in the unit-interval regime,
if `x ∈ A_0` has a unique non-adjacent vertex on `C` (`(nonAdjCycleIndices D C _ x).length = 1`),
then `D` contains directed cycles of every length `r ∈ [2, |C|]`. -/
theorem theoremD_part4_of_n_eq_one [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (hB1 : ∀ k : Fin h, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1)
    {k₀ : Fin h} (hk₀ : k₀.val = 0) {x : V} (hx : x ∈ A_part k₀)
    (hn1 : (nonAdjCycleIndices D C hC.ne_nil x).length = 1) :
    ∀ r : ℕ, 2 ≤ r → r ≤ C.length → ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r := by
  have hm3 := unit_interval_three_le_length hdec hB1
  obtain ⟨_, hxC, _⟩ := unit_interval_x_degree hdec hB1 hk₀ hx
  have hts : nonAdjCycleIndices D C hC.ne_nil x ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hQlen : (nonAdjGapPath D C hC.ne_nil x 0).length = C.length - 1 :=
    nonAdjGapPath_length_of_length_eq_one hC.ne_nil (by omega) hn1 0
  have hQ := nonAdjGapPath_isDirectedPathFromTo hC hts 0
  obtain ⟨_, l, hl_out, hl_in⟩ := unit_interval_eq19 hdec hB1 hk₀ hx 0
  exact fun r hr2 hrC ↦ cycles_of_path_cut_singleton hQ.1
    (hxC <| nonAdjGapPath_subset hC.ne_nil x 0 x ·) l hl_out hl_in r hr2 (by omega)

end UnitInterval

end Papers.arxiv_1911_05998
