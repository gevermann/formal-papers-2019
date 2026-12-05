module

public import Papers.arxiv_1911_05998.CycleCalculus

/-!
# Unit-Interval Neighborhood Claims (`arXiv:1911.05998`)

Formalization of the single-vertex path-cut helper, Proposition 1, Claim 3, and Claim 4 from
Section 4 of Samvel Kh. Darbinyan, *Cycles of many lengths in digraphs with Meyniel-like
condition* (`arXiv:1911.05998`, `main.tex`, lines 476–598), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Single-vertex attachment cut (`single_vertex_cut_of_no_insert`)**:
   if `x ∉ P` is adjacent to every vertex of a directed path `P`, cannot be inserted into `P`,
   and has `d(x, V(P)) = |P| + 1`, then `x` has a monotone cut splitting `P` into `O(x, V(P))`
   and `I(x, V(P))`.
2. **Proposition 1 (`proposition1`)**:
   if `C` is a longest cycle and `x ∉ C` has `d(x, V(C)) = |C|`, non-adjacency to `x_i` forces
   `x_{i-1} → x` or `x → x_{i+1}`.
3. **Claim 3 (`theoremD_claim3`)**:
   two distinct non-adjacent vertices `x_a, x_b ∈ N` with `d(x_a, V(C)) = d(x_b, V(C)) = |C|`
   produce the four bridging arcs `x_{b-1}x_a`, `x_ax_{b+1}`, `x_bx_{a+1}`, and `x_{a-1}x_b`.
4. **Claim 4 (`theoremD_claim4`)**:
   if `N` contains a non-adjacent pair, then `N` is an independent set and every `y ∈ N` has the
   same out- and in-neighborhoods on `C` as `x`.

## Main declarations

- `Papers.arxiv_1911_05998.single_vertex_cut_of_no_insert`
- `Papers.arxiv_1911_05998.proposition1`
- `Papers.arxiv_1911_05998.theoremD_claim3`
- `Papers.arxiv_1911_05998.theoremD_claim4`

## Source correspondence

- `main.tex` (`arXiv:1911.05998`, Section 4, lines 476–598):
  - Lines 476–489: `proposition1`.
  - Lines 497–501, 578–598: `single_vertex_cut_of_no_insert`.
  - Lines 510–527: `theoremD_claim3`.
  - Lines 529–598: `theoremD_claim4`.
-/

public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation

section UnitIntervalClaims

variable {V : Type*}

private lemma card_fin_ge_eq {n k : ℕ} (hk : k ≤ n) :
    #{j : Fin n | k ≤ j.val} = n - k := by
  rw [← Finset.card_range (n - k)]
  refine Finset.card_bij (fun j _ ↦ j.val - k)
    (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
    (fun a ha b hb hEq ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega))
    fun t ht ↦ ⟨⟨k + t, by have := Finset.mem_range.mp ht; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩

private lemma degreeOn_split_at_nonadj [DecidableEq V] {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) {k : ℕ} (hk : k < P.length) {y : V}
    (hn1 : ¬ D.Adj y (P[k]'hk)) (hn2 : ¬ D.Adj (P[k]'hk) y) :
    D.degreeOn (P.take k).toFinset y + D.degreeOn (P.drop (k + 1)).toFinset y =
      D.degreeOn P.toFinset y := by
  let P₁ := P.take k; let P₂ := P.drop (k + 1)
  have hdisj : Disjoint P₁.toFinset P₂.toFinset := by
    rw [Finset.disjoint_left]; intro w hw1 hw2; rw [List.mem_toFinset] at hw1 hw2
    obtain ⟨i₁, hi₁, hEq₁⟩ := List.getElem_of_mem hw1
    obtain ⟨i₂, hi₂, hEq₂⟩ := List.getElem_of_mem hw2
    simp only [P₁, P₂, List.length_take, List.length_drop, List.getElem_take,
      List.getElem_drop] at hi₁ hi₂ hEq₁ hEq₂
    have := (List.Nodup.getElem_inj_iff hP.nodup).mp
      (hEq₁.trans hEq₂.symm : P[i₁]'(by omega) = P[k + 1 + i₂]'(by omega))
    omega
  have hnot : P[k]'hk ∉ P₁.toFinset ∪ P₂.toFinset := by
    intro hmem; rcases Finset.mem_union.mp hmem with hw | hw <;> rw [List.mem_toFinset] at hw
    · obtain ⟨i₁, hi₁, hEq₁⟩ := List.getElem_of_mem hw
      simp only [P₁, List.length_take, List.getElem_take] at hi₁ hEq₁
      have := (List.Nodup.getElem_inj_iff hP.nodup).mp
        (hEq₁ : P[i₁]'(by omega) = P[k]'hk); omega
    · obtain ⟨i₂, hi₂, hEq₂⟩ := List.getElem_of_mem hw
      simp only [P₂, List.length_drop, List.getElem_drop] at hi₂ hEq₂
      have := (List.Nodup.getElem_inj_iff hP.nodup).mp
        (hEq₂ : P[k + 1 + i₂]'(by omega) = P[k]'hk); omega
  have hsub : P.toFinset = insert (P[k]'hk) (P₁.toFinset ∪ P₂.toFinset) := by
    ext w; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hw; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hw
      rcases lt_trichotomy t k with hlt | rfl | hgt
      · refine .inr (.inl ?_)
        have hidx : t < P₁.length := by simp [P₁]; omega
        exact (List.getElem_take (i := t) (h := hidx)).symm ▸ List.getElem_mem hidx
      · exact .inl rfl
      · refine .inr (.inr ?_)
        have hidx : t - (k + 1) < P₂.length := by simp [P₂]; omega
        have hget : P₂[t - (k + 1)]'hidx = P[t]'ht := by
          simp [P₂, List.getElem_drop]; congr 1; omega
        exact hget ▸ List.getElem_mem hidx
    · rintro (rfl | hw | hw)
      exacts [List.getElem_mem _, List.mem_of_mem_take hw, List.mem_of_mem_drop hw]
  rw [hsub, Finset.insert_eq, degreeOn_union_disjoint D (Finset.disjoint_singleton_left.mpr hnot),
    (degreeOn_singleton_eq_zero_iff D).mpr ⟨hn1, hn2⟩, zero_add,
    degreeOn_union_disjoint D hdisj y]

private lemma cycleSubpath_length_of_le {C : List V} (hne : C ≠ []) {a b : ℕ}
    (hab : a ≤ b) (hb : b < C.length) :
    (cycleSubpath C hne a b).length = b - a + 1 := by
  have hpos := List.length_pos_iff.mpr hne
  rw [cycleSubpath_length_cyclicDist, show b = a + (b - a) by omega,
    cyclicDist_add_self hpos a (b - a) (by omega)]
  omega

private lemma cycleSubpath_disjoint_of_lt {C : List V} (hnd : C.Nodup) (hne : C ≠ [])
    {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ ≤ b₁) (h2 : b₁ < a₂) (h3 : a₂ ≤ b₂) (h4 : b₂ < C.length) :
    List.Disjoint (cycleSubpath C hne a₁ b₁) (cycleSubpath C hne a₂ b₂) := by
  have hpos := List.length_pos_iff.mpr hne
  have hd1 : cyclicDist C.length a₁ b₁ = b₁ - a₁ := by
    have h := cyclicDist_add_self hpos a₁ (b₁ - a₁) (by omega)
    rwa [show a₁ + (b₁ - a₁) = b₁ by omega] at h
  have hd2 : cyclicDist C.length a₁ a₂ = a₂ - a₁ := by
    have h := cyclicDist_add_self hpos a₁ (a₂ - a₁) (by omega)
    rwa [show a₁ + (a₂ - a₁) = a₂ by omega] at h
  have hd3 : cyclicDist C.length a₂ b₂ = b₂ - a₂ := by
    have h := cyclicDist_add_self hpos a₂ (b₂ - a₂) (by omega)
    rwa [show a₂ + (b₂ - a₂) = b₂ by omega] at h
  exact cycleSubpath_disjoint_of_cyclicDist hnd hne (by omega) (by omega)

private lemma cycleSubpath_disjoint_ne {C : List V} (hnd : C.Nodup) (hne : C ≠ [])
    {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ ≤ b₁) (hb₁ : b₁ < C.length) (h2 : a₂ ≤ b₂)
    (hb₂ : b₂ < C.length) (hsep : b₁ < a₂ ∨ b₂ < a₁) :
    List.Disjoint (cycleSubpath C hne a₁ b₁) (cycleSubpath C hne a₂ b₂) := by
  rcases hsep with h | h
  · exact cycleSubpath_disjoint_of_lt hnd hne h1 h h2 hb₂
  · exact (cycleSubpath_disjoint_of_lt hnd hne h2 h h1 hb₁).symm

private lemma cycleLast_notMem_cycleSubpath {C : List V} (hnd : C.Nodup) (hne : C ≠ [])
    {a b : ℕ} (hab : a ≤ b) (hb : b + 2 ≤ C.length) :
    C[C.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one) ∉
      cycleSubpath C hne a b := by
  have hpos := List.length_pos_iff.mpr hne
  have hlast : C[C.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) =
      cycleGet C hne (C.length - 1) := by
    rw [cycleGet_def]; congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [hlast, cycleGet_mem_cycleSubpath_iff hnd hne]
  have hd1 : cyclicDist C.length a b = b - a := by
    have h := cyclicDist_add_self hpos a (b - a) (by omega)
    rwa [show a + (b - a) = b by omega] at h
  have hd2 : cyclicDist C.length a (C.length - 1) = C.length - 1 - a := by
    have h := cyclicDist_add_self hpos a (C.length - 1 - a) (by omega)
    rwa [show a + (C.length - 1 - a) = C.length - 1 by omega] at h
  omega

private lemma cycleGet_pred_lt {C : List V} (hne : C ≠ []) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < C.length) :
    cycleGet C hne (k + C.length - 1) = C[k - 1]'(by omega) := by
  have hmod : (k + C.length - 1) % C.length = (k - 1) % C.length := by
    rw [show k + C.length - 1 = (k - 1) + C.length by omega, Nat.add_mod_right]
  rw [cycleGet_congr hne hmod, cycleGet_def]; congr 1; exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGet_succ_last {C : List V} (hne : C ≠ []) (hm : 0 < C.length) :
    cycleGet C hne (C.length - 1 + 1) = C[0]'hm := by
  have hmod : (C.length - 1 + 1) % C.length = 0 % C.length := by
    rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self, Nat.zero_mod]
  rw [cycleGet_congr hne hmod, cycleGet_def]; simp [Nat.zero_mod]

private lemma not_insert_into_cycleSubpath {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (a b : ℕ) :
    ∀ i : Fin ((cycleSubpath C hC.ne_nil a b).length - 1),
      ¬ (D.Adj ((cycleSubpath C hC.ne_nil a b)[i.val]'(by omega)) x ∧
        D.Adj x ((cycleSubpath C hC.ne_nil a b)[i.val + 1]'(by omega))) := by
  have hpos := hC.isDirectedPath.length_pos
  have hdlt : cyclicDist C.length a b < C.length := cyclicDist_lt hpos a b
  let Pfull := cycleSubpath C hC.ne_nil a (a + C.length - 1)
  have hPfull_len : Pfull.length = C.length := by
    dsimp only [Pfull]; rw [cycleSubpath_length_cyclicDist,
      show a + C.length - 1 = a + (C.length - 1) by omega,
      cyclicDist_add_self hpos a (C.length - 1) (by omega)]; omega
  have hno := not_insert_into_cycleSubpath_full hC hmax hxC a
  intro i ⟨h1, h2⟩
  have hil : i.val < (cycleSubpath C hC.ne_nil a b).length - 1 := i.isLt
  have hlen : (cycleSubpath C hC.ne_nil a b).length = cyclicDist C.length a b + 1 :=
    cycleSubpath_length_cyclicDist hC.ne_nil a b
  have hget1 : (cycleSubpath C hC.ne_nil a b)[i.val]'(by omega) =
      Pfull[i.val]'(by omega) := by
    simp only [Pfull, cycleSubpath_eq_map_range, List.getElem_map, List.getElem_range]
  have hget2 : (cycleSubpath C hC.ne_nil a b)[i.val + 1]'(by omega) =
      Pfull[i.val + 1]'(by omega) := by
    simp only [Pfull, cycleSubpath_eq_map_range, List.getElem_map, List.getElem_range]
  dsimp only [Pfull] at hPfull_len
  exact hno ⟨i.val, by omega⟩ ⟨hget1 ▸ h1, hget2 ▸ h2⟩

/-- **Single-vertex attachment cut**: if `x ∉ P` is adjacent to every vertex of a directed path
`P`, cannot be inserted into `P`, and satisfies `d(x, V(P)) = |P| + 1`, then there is a cut
index `l : Fin P.length` such that `O(x, V(P)) = {P[0], ..., P[l]}` and
`I(x, V(P)) = {P[l], ..., P[|P|-1]}`. -/
theorem single_vertex_cut_of_no_insert [DecidableEq V] {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) {x : V} (hxP : x ∉ P)
    (hadj : ∀ w ∈ P, D.Adj x w ∨ D.Adj w x)
    (hnoins : ∀ i : Fin (P.length - 1),
      ¬ (D.Adj (P[i.val]'(by omega)) x ∧ D.Adj x (P[i.val + 1]'(by omega))))
    (hdeg : D.degreeOn P.toFinset x = P.length + 1) :
    ∃ l : Fin P.length,
      (∀ i : Fin P.length, D.Adj x P[i.val] ↔ i.val ≤ l.val) ∧
      (∀ i : Fin P.length, D.Adj P[i.val] x ↔ l.val ≤ i.val) := by
  classical
  have hends := adj_endpoints_of_not_insert_of_degreeOn_eq_add_one hP hxP hnoins hdeg
  have hadj_idx : ∀ i : Fin P.length, D.Adj x P[i.val] ∨ D.Adj P[i.val] x :=
    fun i ↦ hadj _ (List.getElem_mem i.isLt)
  have hmono_out : ∀ {i j : Fin P.length}, j.val ≤ i.val →
      D.Adj x P[i.val] → D.Adj x P[j.val] := by
    intro i j hji hxi; by_contra hnxj
    let S : Finset (Fin P.length) := Finset.univ.filter fun t ↦
      j.val ≤ t.val ∧ t.val ≤ i.val ∧ ¬ D.Adj x P[t.val]
    obtain ⟨t, htS, htmax⟩ := S.exists_max_image (fun t ↦ t.val)
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hji, hnxj⟩⟩
    obtain ⟨_, hti, hnxt⟩ := (Finset.mem_filter.mp htS).2
    have hlt_i : t.val < i.val := lt_of_le_of_ne hti fun hEq ↦ hnxt (by simpa [hEq] using hxi)
    have hxt1 : D.Adj x P[t.val + 1] := by
      by_contra hnx
      have := htmax ⟨t.val + 1, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hnx⟩)
      dsimp at this; omega
    exact hnoins ⟨t.val, by omega⟩ ⟨(hadj_idx t).resolve_left hnxt, hxt1⟩
  have hmono_in : ∀ {i j : Fin P.length}, i.val ≤ j.val →
      D.Adj P[i.val] x → D.Adj P[j.val] x := by
    intro i j hij hix; by_contra hnjx
    let S : Finset (Fin P.length) := Finset.univ.filter fun t ↦
      i.val ≤ t.val ∧ t.val ≤ j.val ∧ ¬ D.Adj P[t.val] x
    obtain ⟨t, htS, htmin⟩ := S.exists_min_image (fun t ↦ t.val)
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, le_rfl, hnjx⟩⟩
    obtain ⟨hit, _, hntx⟩ := (Finset.mem_filter.mp htS).2
    have hlt_i : i.val < t.val := lt_of_le_of_ne hit fun hEq ↦ hntx (by simpa [← hEq] using hix)
    have hxt : D.Adj x P[t.val] := (hadj_idx t).resolve_right hntx
    have ht1x : D.Adj (P[t.val - 1]'(by omega)) x := by
      by_contra hn
      have := htmin ⟨t.val - 1, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hn⟩)
      dsimp at this; omega
    have hxt' : D.Adj x (P[(⟨t.val - 1, by omega⟩ : Fin (P.length - 1)).val + 1]'(by omega)) :=
      by convert hxt using 2; simp only [Nat.sub_add_cancel (by omega : 1 ≤ t.val)]
    exact hnoins ⟨t.val - 1, by omega⟩ ⟨ht1x, hxt'⟩
  let Out : Finset (Fin P.length) := Finset.univ.filter fun i ↦ D.Adj x P[i.val]
  have h0Out : (⟨0, hP.length_pos⟩ : Fin P.length) ∈ Out :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (List.head_eq_getElem_zero hP.ne_nil).symm ▸ hends.1⟩
  obtain ⟨l, hlOut, hlmax⟩ :=
    Out.exists_max_image (fun i ↦ i.val) ⟨⟨0, hP.length_pos⟩, h0Out⟩
  have hOut_iff : ∀ i : Fin P.length, D.Adj x P[i.val] ↔ i.val ≤ l.val := fun i ↦
    ⟨fun hi ↦ hlmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
     fun hle ↦ hmono_out hle (Finset.mem_filter.mp hlOut).2⟩
  have hdeg_split : D.degreeOn P.toFinset x =
      ∑ i : Fin P.length,
        ((if D.Adj x P[i.val] then 1 else 0) + (if D.Adj P[i.val] x then 1 else 0)) := by
    rw [degreeOn_eq_sum D P.toFinset x]; symm
    refine Finset.sum_bij (fun i _ ↦ P[i.val])
      (fun i _ ↦ List.mem_toFinset.mpr (List.getElem_mem i.isLt))
      (fun _ _ _ _ hEq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hP.nodup).mp hEq))
      (fun w hw ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
        exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  have hsum_out : (∑ i : Fin P.length, if D.Adj x P[i.val] then 1 else 0) = l.val + 1 := by
    have heq : (∑ i : Fin P.length, if D.Adj x P[i.val] then 1 else 0) =
        #{i : Fin P.length | i.val ≤ l.val} := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : D.Adj x P[i.val]
      · simp [h, (hOut_iff i).mp h]
      · simp [h, mt (hOut_iff i).mpr h]
    rw [heq, ← Finset.card_range (l.val + 1)]
    refine Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ hEq ↦ Fin.ext hEq)
      fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_range.mp hj; dsimp; omega⟩, rfl⟩
  have hsum_in : (∑ i : Fin P.length, if D.Adj P[i.val] x then 1 else 0) = P.length - l.val := by
    rw [Finset.sum_add_distrib] at hdeg_split; omega
  have h_not_in_lt : ∀ i : Fin P.length, i.val < l.val → ¬ D.Adj P[i.val] x := by
    intro i hlt hix
    have hcard_le := Finset.card_le_card
      (s := Finset.univ.filter fun j : Fin P.length ↦ i.val ≤ j.val)
      (t := Finset.univ.filter fun j : Fin P.length ↦ D.Adj P[j.val] x) fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono_in (Finset.mem_filter.mp hj).2 hix⟩
    have hc1 : #{j : Fin P.length | D.Adj P[j.val] x} = P.length - l.val := by
      rw [Finset.card_filter]; exact hsum_in
    have hc2 : #{j : Fin P.length | i.val ≤ j.val} = P.length - i.val := card_fin_ge_eq (by omega)
    omega
  have hlx : D.Adj P[l.val] x := by
    by_contra hnlx
    have hcard_le := Finset.card_le_card
      (s := Finset.univ.filter fun j : Fin P.length ↦ D.Adj P[j.val] x)
      (t := Finset.univ.filter fun j : Fin P.length ↦ l.val + 1 ≤ j.val) fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hjx := (Finset.mem_filter.mp hj).2
      by_contra hle
      rcases Nat.lt_or_eq_of_le (by omega : j.val ≤ l.val) with hlt | hEq
      · exact h_not_in_lt j hlt hjx
      · exact hnlx (Fin.ext hEq ▸ hjx)
    have hc1 : #{j : Fin P.length | D.Adj P[j.val] x} = P.length - l.val := by
      rw [Finset.card_filter]; exact hsum_in
    have hc2 : #{j : Fin P.length | l.val + 1 ≤ j.val} = P.length - (l.val + 1) :=
      card_fin_ge_eq (by omega)
    omega
  refine ⟨l, hOut_iff, fun i ↦ ⟨fun hix ↦ ?_, fun hle ↦ hmono_in hle hlx⟩⟩
  by_contra hlt; exact h_not_in_lt i (by omega) hix

/-- **Proposition 1 (`main.tex` lines 476–489)**: if `C` is a longest cycle in a loopless digraph
`D` and `x ∉ C` satisfies `d(x, V(C)) = |C|`, then for every index `i : ℕ`:
(i) `x_i x ∉ E(D) → x x_{i+1} ∈ E(D)`,
(ii) `x x_i ∉ E(D) → x_{i-1} x ∈ E(D)`,
(iii) `E(x, x_i) = ∅ → x_{i-1} x ∈ E(D) ∧ x x_{i+1} ∈ E(D)`. -/
theorem proposition1 {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdeg : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (i : ℕ) :
    (¬ D.Adj (cycleGet C hC.ne_nil i) x → D.Adj x (cycleGet C hC.ne_nil (i + 1))) ∧
    (¬ D.Adj x (cycleGet C hC.ne_nil i) → D.Adj (cycleGet C hC.ne_nil (i + C.length - 1)) x) ∧
    (¬ D.Adj x (cycleGet C hC.ne_nil i) ∧ ¬ D.Adj (cycleGet C hC.ne_nil i) x →
      D.Adj (cycleGet C hC.ne_nil (i + C.length - 1)) x ∧
        D.Adj x (cycleGet C hC.ne_nil (i + 1))) := by
  classical
  have hpos := hC.isDirectedPath.length_pos
  have h2 := hC.two_le_length_of_isLoopless hloop
  have hfull : ∀ s : ℕ, ¬ D.Adj x (cycleGet C hC.ne_nil s) →
      ¬ D.Adj (cycleGet C hC.ne_nil (s + C.length - 1)) x → False := by
    intro s hxs hpx
    let P := cycleSubpath C hC.ne_nil s (s + C.length - 1)
    have hP : D.IsDirectedPathFromTo P (cycleGet C hC.ne_nil s)
        (cycleGet C hC.ne_nil (s + C.length - 1)) :=
      cycleSubpath_isDirectedPathFromTo hC s (s + C.length - 1)
    have hdist : cyclicDist C.length s (s + C.length - 1) = C.length - 1 := by
      have h := cyclicDist_add_self hpos s (C.length - 1) (by omega)
      rwa [show s + (C.length - 1) = s + C.length - 1 by omega] at h
    have hPlen : P.length = C.length := by
      dsimp only [P]; rw [cycleSubpath_length_cyclicDist, hdist]; omega
    have hPfin : P.toFinset = C.toFinset :=
      cycleSubpath_toFinset_eq_of_dist_eq_sub_one hC.nodup hC.ne_nil hdist
    have hxP : x ∉ P := fun hmem ↦
      hxC (List.mem_toFinset.mp (hPfin ▸ List.mem_toFinset.mpr hmem))
    have hhead : P.head hP.1.ne_nil = cycleGet C hC.ne_nil s :=
      cycleSubpath_head hC.ne_nil s (s + C.length - 1) hP.1.ne_nil
    have hlast : P.getLast hP.1.ne_nil = cycleGet C hC.ne_nil (s + C.length - 1) :=
      cycleSubpath_getLast hC.nodup hC.ne_nil s (s + C.length - 1) hP.1.ne_nil
    obtain ⟨idx, hi1, hi2⟩ := path_insertion_lemma2 hP.1 (by omega) hxP
      (.inr (.inr ⟨by rw [hPfin, hPlen]; omega,
        by rw [hhead]; exact hxs, by rw [hlast]; exact hpx⟩))
    exact not_insert_into_cycleSubpath_full hC hmax hxC s idx ⟨hi1, hi2⟩
  have h1 : ¬ D.Adj (cycleGet C hC.ne_nil i) x → D.Adj x (cycleGet C hC.ne_nil (i + 1)) := by
    intro hix; by_contra hxi1
    have hmod : (i + 1 + C.length - 1) % C.length = i % C.length := by
      rw [show i + 1 + C.length - 1 = i + C.length by omega, Nat.add_mod_right]
    exact hfull (i + 1) hxi1 (by rwa [cycleGet_congr hC.ne_nil hmod])
  have h2p : ¬ D.Adj x (cycleGet C hC.ne_nil i) →
      D.Adj (cycleGet C hC.ne_nil (i + C.length - 1)) x := fun hxi ↦ by
    by_contra hp; exact hfull i hxi hp
  exact ⟨h1, h2p, fun ⟨hxi, hix⟩ ↦ ⟨h2p hxi, h1 hix⟩⟩

private lemma cyclicDist_succ_pred {m : ℕ} (hm : 2 ≤ m) {u v : ℕ} (huv : u % m ≠ v % m)
    (h1 : cyclicDist m u v ≠ 1) :
    cyclicDist m (u + 1) (v + m - 1) = cyclicDist m u v - 2 := by
  have hpos : 0 < m := by omega
  have hneq : u % m ≠ (v + m - 1) % m := fun hEq ↦ by
    apply h1
    have hmod : (v + m - 1 + 1) % m = v % m := by
      rw [show v + m - 1 + 1 = v + m by omega, Nat.add_mod_right]
    have hmod2 : (u + 1) % m = v % m := by
      rw [← hmod, Nat.add_mod u 1, hEq, ← Nat.add_mod (v + m - 1) 1]
    rw [← cyclicDist_mod_right, ← hmod2, cyclicDist_mod_right]
    exact cyclicDist_add_self hpos u 1 (by omega)
  rw [cyclicDist_succ_left hpos u (v + m - 1) hneq, cyclicDist_pred_right hpos u v huv]
  omega

/-- **Theorem D, Claim 3 (`main.tex` lines 510–527)**: suppose `C` is a longest cycle in a
loopless digraph `D`, `x ∉ C` has `d(x, V(C)) = |C|`, and `x_a, x_b` are two distinct non-adjacent
vertices of `C` with `E(x, {x_a, x_b}) = ∅` and `d(x_a, V(C)) = d(x_b, V(C)) = |C|`. Then the four
bridging arcs `x_{b-1} x_a`, `x_a x_{b+1}`, `x_b x_{a+1}`, `x_{a-1} x_b` all belong to `E(D)`. -/
theorem theoremD_claim3 {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    {a b : ℕ} (hab : a % C.length ≠ b % C.length)
    (hxa_nonadj : ¬ D.Adj x (cycleGet C hC.ne_nil a) ∧ ¬ D.Adj (cycleGet C hC.ne_nil a) x)
    (hxb_nonadj : ¬ D.Adj x (cycleGet C hC.ne_nil b) ∧ ¬ D.Adj (cycleGet C hC.ne_nil b) x)
    (hab_nonadj : ¬ D.Adj (cycleGet C hC.ne_nil a) (cycleGet C hC.ne_nil b) ∧
      ¬ D.Adj (cycleGet C hC.ne_nil b) (cycleGet C hC.ne_nil a))
    (hdega : D.degreeOn (by classical exact C.toFinset) (cycleGet C hC.ne_nil a) = C.length)
    (hdegb : D.degreeOn (by classical exact C.toFinset) (cycleGet C hC.ne_nil b) = C.length) :
    D.Adj (cycleGet C hC.ne_nil (b + C.length - 1)) (cycleGet C hC.ne_nil a) ∧
    D.Adj (cycleGet C hC.ne_nil a) (cycleGet C hC.ne_nil (b + 1)) ∧
    D.Adj (cycleGet C hC.ne_nil b) (cycleGet C hC.ne_nil (a + 1)) ∧
    D.Adj (cycleGet C hC.ne_nil (a + C.length - 1)) (cycleGet C hC.ne_nil b) := by
  classical
  have hpos := hC.isDirectedPath.length_pos
  have hm2 := hC.two_le_length_of_isLoopless hloop
  have hhalf : ∀ (u v : ℕ), u % C.length ≠ v % C.length →
      (¬ D.Adj x (cycleGet C hC.ne_nil u) ∧ ¬ D.Adj (cycleGet C hC.ne_nil u) x) →
      (¬ D.Adj x (cycleGet C hC.ne_nil v) ∧ ¬ D.Adj (cycleGet C hC.ne_nil v) x) →
      (¬ D.Adj (cycleGet C hC.ne_nil u) (cycleGet C hC.ne_nil v) ∧
        ¬ D.Adj (cycleGet C hC.ne_nil v) (cycleGet C hC.ne_nil u)) →
      D.degreeOn C.toFinset (cycleGet C hC.ne_nil v) = C.length →
      D.Adj (cycleGet C hC.ne_nil v) (cycleGet C hC.ne_nil (u + 1)) ∧
        D.Adj (cycleGet C hC.ne_nil (u + C.length - 1)) (cycleGet C hC.ne_nil v) := by
    intro u v huv _hxu hxv huv_na hdegv
    have hdist_sum := cyclicDist_add_symm hpos huv
    have hd_uv_ne0 : cyclicDist C.length u v ≠ 0 := fun hz ↦
      huv ((cyclicDist_eq_zero_iff hpos u v).mp hz)
    have hd_vu_ne0 : cyclicDist C.length v u ≠ 0 := fun hz ↦
      huv ((cyclicDist_eq_zero_iff hpos v u).mp hz).symm
    have hd_uv_ne1 : cyclicDist C.length u v ≠ 1 := fun h1 ↦ huv_na.1 (by
      have hmod : (u + 1) % C.length = v % C.length := by
        simpa [h1] using mod_add_cyclicDist hpos u v
      rw [← cycleGet_congr hC.ne_nil hmod]; exact adj_cycleGet hC u)
    have hd_vu_ne1 : cyclicDist C.length v u ≠ 1 := fun h1 ↦ huv_na.2 (by
      have hmod : (v + 1) % C.length = u % C.length := by
        simpa [h1] using mod_add_cyclicDist hpos v u
      rw [← cycleGet_congr hC.ne_nil hmod]; exact adj_cycleGet hC v)
    let P₁ := cycleSubpath C hC.ne_nil (u + 1) (v + C.length - 1)
    let P₂ := cycleSubpath C hC.ne_nil (v + 1) (u + C.length - 1)
    have hP₁ : D.IsDirectedPathFromTo P₁ (cycleGet C hC.ne_nil (u + 1))
        (cycleGet C hC.ne_nil (v + C.length - 1)) :=
      cycleSubpath_isDirectedPathFromTo hC (u + 1) (v + C.length - 1)
    have hP₂ : D.IsDirectedPathFromTo P₂ (cycleGet C hC.ne_nil (v + 1))
        (cycleGet C hC.ne_nil (u + C.length - 1)) :=
      cycleSubpath_isDirectedPathFromTo hC (v + 1) (u + C.length - 1)
    have hd1 := cyclicDist_succ_pred hm2 huv hd_uv_ne1
    have hd2 := cyclicDist_succ_pred hm2 huv.symm hd_vu_ne1
    have hP₁len : P₁.length = cyclicDist C.length u v - 1 := by
      dsimp only [P₁]; rw [cycleSubpath_length_cyclicDist, hd1]; omega
    have hP₂len : P₂.length = cyclicDist C.length v u - 1 := by
      dsimp only [P₂]; rw [cycleSubpath_length_cyclicDist, hd2]; omega
    let P_avoid := cycleSubpath C hC.ne_nil (v + 1) (v + C.length - 1)
    have hPavoid : D.IsDirectedPathFromTo P_avoid (cycleGet C hC.ne_nil (v + 1))
        (cycleGet C hC.ne_nil (v + C.length - 1)) :=
      cycleSubpath_isDirectedPathFromTo hC (v + 1) (v + C.length - 1)
    have hd_av : cyclicDist C.length (v + 1) (v + C.length - 1) = C.length - 2 := by
      have h := cyclicDist_add_self hpos (v + 1) (C.length - 2) (by omega)
      rwa [show (v + 1) + (C.length - 2) = v + C.length - 1 by omega] at h
    have hPavoid_len : P_avoid.length = C.length - 1 := by
      dsimp only [P_avoid]; rw [cycleSubpath_length_cyclicDist, hd_av]; omega
    have hyv_not_Pavoid : cycleGet C hC.ne_nil v ∉ P_avoid := by
      rw [cycleGet_mem_cycleSubpath_iff hC.nodup hC.ne_nil]
      have hmod_v : v % C.length = (v + 1 + (C.length - 1)) % C.length := by
        rw [show v + 1 + (C.length - 1) = v + C.length by omega, Nat.add_mod_right]
      rw [← cyclicDist_mod_right, hmod_v, cyclicDist_mod_right,
        cyclicDist_add_self hpos (v + 1) (C.length - 1) (by omega), hd_av]; omega
    have hP₂_eq : P₂ = P_avoid.take (cyclicDist C.length v u - 1) := by
      apply List.ext_getElem (by simp [P₂, P_avoid, hPavoid_len, hP₂len]; omega)
      intro j _ _
      simp only [P₂, P_avoid, cycleSubpath_eq_map_range, List.getElem_take, List.getElem_map,
        List.getElem_range]
    have hP₁_eq : P₁ = P_avoid.drop (cyclicDist C.length v u) := by
      apply List.ext_getElem (by simp [P₁, P_avoid, hPavoid_len, hP₁len]; omega)
      intro j _ _
      simp only [P₁, P_avoid, cycleSubpath_eq_map_range, List.getElem_drop, List.getElem_map,
        List.getElem_range]
      apply cycleGet_congr hC.ne_nil
      have hmod_vu : (v + 1 + (cyclicDist C.length v u - 1)) % C.length = u % C.length := by
        rw [show v + 1 + (cyclicDist C.length v u - 1) = v + cyclicDist C.length v u by omega]
        exact mod_add_cyclicDist hpos v u
      rw [show v + 1 + (cyclicDist C.length v u + j) =
          (v + 1 + (cyclicDist C.length v u - 1)) + (1 + j) by omega,
        Nat.add_mod (v + 1 + (cyclicDist C.length v u - 1)), hmod_vu, ← Nat.add_mod u]
      congr 1; omega
    have hyu_eq : P_avoid[P₂.length]'(by omega) = cycleGet C hC.ne_nil u := by
      simp only [P_avoid, cycleSubpath_eq_map_range, List.getElem_map, List.getElem_range]
      apply cycleGet_congr hC.ne_nil
      rw [hP₂len,
        show v + 1 + (cyclicDist C.length v u - 1) = v + cyclicDist C.length v u by omega]
      exact mod_add_cyclicDist hpos v u
    obtain ⟨hpred_x, hx_succ⟩ := ((proposition1 hloop hC hmax hxC hdegx v).2.2) hxv
    have hnoins_Pavoid : ∀ j : Fin (P_avoid.length - 1),
        ¬ (D.Adj (P_avoid[j.val]'(by omega)) (cycleGet C hC.ne_nil v) ∧
          D.Adj (cycleGet C hC.ne_nil v) (P_avoid[j.val + 1]'(by omega))) := by
      intro j ⟨h1, h2⟩
      obtain ⟨Q, hQ, hQlen, hQsub⟩ :=
        insert_into_directedPathFromTo hPavoid hyv_not_Pavoid j h1 h2
      have hQne := hQ.1.ne_nil
      have hxQ : x ∉ Q := fun hx ↦ by
        rcases (hQsub x).mp hx with h | rfl
        · exact hxC (cycleSubpath_subset hC.ne_nil _ _ x h)
        · exact hxC (cycleGet_mem C hC.ne_nil v)
      have hQhead : Q.head hQne = cycleGet C hC.ne_nil (v + 1) := by
        simpa [List.head?_eq_some_head hQne] using hQ.2.1
      have hQlast : Q.getLast hQne = cycleGet C hC.ne_nil (v + C.length - 1) := by
        simpa [List.getLast?_eq_some_getLast hQne] using hQ.2.2
      have hcyc : D.IsDirectedCycle (x :: Q) := by
        refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hxQ, hQ.1.nodup⟩, ?_, ?_⟩
        · rcases hQeq : Q with _ | ⟨q₀, qs⟩
          · exact absurd hQeq hQne
          · have hq₀ : q₀ = cycleGet C hC.ne_nil (v + 1) := by rw [← hQhead]; simp [hQeq]
            exact List.isChain_cons_cons.mpr ⟨hq₀ ▸ hx_succ, hQeq ▸ hQ.1.isChain⟩
        · rw [List.getLast_cons hQne, List.head_cons, hQlast]; exact hpred_x
      have := hmax (x :: Q) hcyc; rw [List.length_cons, hQlen, hPavoid_len] at this; omega
    have hnoins₁ : ∀ j : Fin (P₁.length - 1),
        ¬ (D.Adj (P₁[j.val]'(by omega)) (cycleGet C hC.ne_nil v) ∧
          D.Adj (cycleGet C hC.ne_nil v) (P₁[j.val + 1]'(by omega))) := by
      intro j ⟨h1, h2⟩
      simp only [hP₁_eq, List.getElem_drop] at h1 h2
      have h2' : D.Adj (cycleGet C hC.ne_nil v)
          (P_avoid[(cyclicDist C.length v u + j.val) + 1]'(by omega)) := by
        convert h2 using 2
      exact hnoins_Pavoid ⟨cyclicDist C.length v u + j.val, by omega⟩ ⟨h1, h2'⟩
    have hnoins₂ : ∀ j : Fin (P₂.length - 1),
        ¬ (D.Adj (P₂[j.val]'(by omega)) (cycleGet C hC.ne_nil v) ∧
          D.Adj (cycleGet C hC.ne_nil v) (P₂[j.val + 1]'(by omega))) := by
      intro j ⟨h1, h2⟩
      simp only [hP₂_eq, List.getElem_take] at h1 h2
      exact hnoins_Pavoid ⟨j.val, by omega⟩ ⟨h1, h2⟩
    have hC_fin : C.toFinset = insert (cycleGet C hC.ne_nil v) P_avoid.toFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
        rw [Finset.mem_insert, List.mem_toFinset]
        by_cases htv : t = v % C.length
        · left; simp [cycleGet_def, htv]
        · right; rw [mem_cycleSubpath_iff]
          refine ⟨cyclicDist C.length (v + 1) t, ?_, ?_⟩
          · have hd_vt := cyclicDist_lt hpos v t
            have hd_vt0 : cyclicDist C.length v t ≠ 0 := fun hz ↦ htv (by
              rw [← Nat.mod_eq_of_lt ht]
              exact ((cyclicDist_eq_zero_iff hpos v t).mp hz).symm)
            rw [cyclicDist_succ_left hpos v t fun hEq ↦
              htv (by rw [← Nat.mod_eq_of_lt ht]; exact hEq.symm), hd_av]
            omega
          · have hct : cycleGet C hC.ne_nil t = C[t]'ht := by
              rw [cycleGet_def]; congr 1; exact Nat.mod_eq_of_lt ht
            rw [← hct]
            exact (cycleGet_inj_mod hC.nodup hC.ne_nil).mpr (mod_add_cyclicDist hpos (v + 1) t)
      · rw [Finset.card_insert_of_notMem (by simpa using hyv_not_Pavoid),
          List.toFinset_card_of_nodup hPavoid.1.nodup, List.toFinset_card_of_nodup hC.nodup,
          hPavoid_len]; omega
    have hdeg_split : D.degreeOn P₂.toFinset (cycleGet C hC.ne_nil v) +
        D.degreeOn P₁.toFinset (cycleGet C hC.ne_nil v) = C.length := by
      have hsplit := degreeOn_split_at_nonadj hPavoid.1 (k := P₂.length) (by omega)
        (by rw [hyu_eq]; exact huv_na.2) (by rw [hyu_eq]; exact huv_na.1)
      have hP₂_eq' : P₂ = P_avoid.take P₂.length := by rw [hP₂len]; exact hP₂_eq
      have hP₁_eq' : P₁ = P_avoid.drop (P₂.length + 1) := by
        rw [show P₂.length + 1 = cyclicDist C.length v u by omega]; exact hP₁_eq
      rw [← hP₂_eq', ← hP₁_eq'] at hsplit
      have h0v : D.degreeOn {cycleGet C hC.ne_nil v} (cycleGet C hC.ne_nil v) = 0 :=
        (degreeOn_singleton_eq_zero_iff D).mpr ⟨hloop _, hloop _⟩
      have hdegv' := hdegv
      have hdisj_v : Disjoint ({cycleGet C hC.ne_nil v} : Finset V) P_avoid.toFinset :=
        Finset.disjoint_singleton_left.mpr (by simpa using hyv_not_Pavoid)
      rw [hC_fin, Finset.insert_eq, degreeOn_union_disjoint D hdisj_v, h0v, zero_add] at hdegv'
      rw [hsplit, hdegv']
    have hyv_not_P₁ : cycleGet C hC.ne_nil v ∉ P₁ := fun hmem ↦ by
      rw [hP₁_eq] at hmem; exact hyv_not_Pavoid (List.mem_of_mem_drop hmem)
    have hyv_not_P₂ : cycleGet C hC.ne_nil v ∉ P₂ := fun hmem ↦ by
      rw [hP₂_eq] at hmem; exact hyv_not_Pavoid (List.mem_of_mem_take hmem)
    have hd1_le := degreeOn_directedPath_le_add_one hP₁.1 hyv_not_P₁ hnoins₁
    have hd2_le := degreeOn_directedPath_le_add_one hP₂.1 hyv_not_P₂ hnoins₂
    have hlen12 : P₁.length + P₂.length = C.length - 2 := by omega
    have hd1_eq : D.degreeOn P₁.toFinset (cycleGet C hC.ne_nil v) = P₁.length + 1 := by omega
    have hd2_eq : D.degreeOn P₂.toFinset (cycleGet C hC.ne_nil v) = P₂.length + 1 := by omega
    have h1_ends :=
      adj_endpoints_of_not_insert_of_degreeOn_eq_add_one hP₁.1 hyv_not_P₁ hnoins₁ hd1_eq
    have h2_ends :=
      adj_endpoints_of_not_insert_of_degreeOn_eq_add_one hP₂.1 hyv_not_P₂ hnoins₂ hd2_eq
    have hP₁head : P₁.head hP₁.1.ne_nil = cycleGet C hC.ne_nil (u + 1) :=
      cycleSubpath_head hC.ne_nil (u + 1) (v + C.length - 1) hP₁.1.ne_nil
    have hP₂last : P₂.getLast hP₂.1.ne_nil = cycleGet C hC.ne_nil (u + C.length - 1) :=
      cycleSubpath_getLast hC.nodup hC.ne_nil (v + 1) (u + C.length - 1) hP₂.1.ne_nil
    exact ⟨hP₁head ▸ h1_ends.1, hP₂last ▸ h2_ends.2⟩
  obtain ⟨h3, h4⟩ := hhalf a b hab hxa_nonadj hxb_nonadj hab_nonadj hdegb
  obtain ⟨h2, h1⟩ := hhalf b a hab.symm hxb_nonadj hxa_nonadj ⟨hab_nonadj.2, hab_nonadj.1⟩ hdega
  exact ⟨h1, h2, h3, h4⟩

private lemma claim4_rotated_avoidance {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    {N : Finset V} (hN : ∀ y : V, y ∈ N ↔ y ∈ C ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (hdegN : ∀ y ∈ N, D.degreeOn (by classical exact C.toFinset) y = C.length)
    {y_a y_b : V} (hy_a : y_a ∈ N) (hy_b : y_b ∈ N) (hab : y_a ≠ y_b)
    (hna : ¬ D.Adj y_a y_b ∧ ¬ D.Adj y_b y_a) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = C.length ∧ (∀ w, w ∈ C' ↔ w ∈ C) ∧
      (∀ hpos : 0 < C'.length, C'[C'.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = y_a) ∧
      ∃ _ : 4 ≤ C'.length,
        D.Adj (C'[C'.length - 2]'(by omega)) x ∧ D.Adj x (C'[0]'(by omega)) ∧
        (∀ j : ℕ, (hj : j ≤ C'.length - 3) →
          D.Adj (C'[j]'(by omega)) x → ¬ D.Adj y_a (C'[j + 1]'(by omega))) ∧
        (∀ j : ℕ, 1 ≤ j → (hj : j ≤ C'.length - 2) →
          D.Adj x (C'[j]'(by omega)) → ¬ D.Adj (C'[j - 1]'(by omega)) y_a) := by
  classical
  obtain ⟨C', hC', hlen, hmem, hlast⟩ :=
    exists_isDirectedCycle_rotate_last hC ((hN y_a).mp hy_a).1
  set m := C'.length
  have hm_pos : 0 < m := hC'.isDirectedPath.length_pos
  have hy_a_eq : C'[m - 1]'(Nat.sub_lt hm_pos Nat.zero_lt_one) = y_a := hlast hm_pos
  have hC'fin : C'.toFinset = C.toFinset := by ext w; simp [hmem]
  have hxC' : x ∉ C' := fun h ↦ hxC ((hmem x).mp h)
  have hmax' : ∀ C'' : List V, D.IsDirectedCycle C'' → C''.length ≤ m := fun C'' h ↦
    hlen ▸ hmax C'' h
  have hdegx' : D.degreeOn C'.toFinset x = m := by rw [hlen, hC'fin]; exact hdegx
  have hdegN' : ∀ z ∈ N, D.degreeOn C'.toFinset z = m := fun z hz ↦ by
    rw [hlen, hC'fin]; exact hdegN z hz
  have hget_eq : ∀ (k : ℕ) (hk : k < m), cycleGet C' hC'.ne_nil k = C'[k]'hk := fun k hk ↦ by
    rw [cycleGet_def]; congr 1; exact Nat.mod_eq_of_lt hk
  obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem ((hmem y_b).mpr ((hN y_b).mp hy_b).1)
  have hq_ne_last : q ≠ m - 1 := fun hEq ↦ hab (by
    rw [← hy_a_eq, ← hq_eq]; congr 1; exact hEq.symm)
  have hq_ne_zero : q ≠ 0 := fun h0 ↦ hna.1 (by
    have hcl := hC'.adj_getLast_head
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, hy_a_eq] at hcl
    have h0' : C'[0]'hm_pos = y_b := by rw [← hq_eq]; congr 1; exact h0.symm
    exact h0' ▸ hcl)
  have hq_ne_penult : q ≠ m - 2 := fun hp ↦ hna.2 (by
    have hm2 := hC'.two_le_length_of_isLoopless hloop
    have hadj := List.isChain_iff_getElem.mp hC'.isChain (m - 2) (by omega)
    have h1 : C'[m - 2]'(by omega) = y_b := by rw [← hq_eq]; congr 1; exact hp.symm
    have h2 : C'[m - 2 + 1]'(by omega) = y_a := by rw [← hy_a_eq]; congr 1; omega
    rwa [h1, h2] at hadj)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq_ne_zero
  have hq3 : q ≤ m - 3 := by omega
  have hm4 : 4 ≤ m := by omega
  have hm1_p1 := (proposition1 hloop hC' hmax' hxC' hdegx' (m - 1)).2.2
    (by rw [hget_eq (m - 1) (by omega), hy_a_eq]; exact ((hN y_a).mp hy_a).2)
  have hc3 := theoremD_claim3 hloop hC' hmax' hxC' hdegx' (a := q) (b := m - 1)
    (by rw [Nat.mod_eq_of_lt hq_lt, Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [hget_eq q hq_lt, hq_eq]; exact ((hN y_b).mp hy_b).2)
    (by rw [hget_eq (m - 1) (by omega), hy_a_eq]; exact ((hN y_a).mp hy_a).2)
    (by rw [hget_eq q hq_lt, hget_eq (m - 1) (by omega), hq_eq, hy_a_eq]; exact ⟨hna.2, hna.1⟩)
    (by rw [hget_eq q hq_lt, hq_eq]; exact hdegN' y_b hy_b)
    (by rw [hget_eq (m - 1) (by omega), hy_a_eq]; exact hdegN' y_a hy_a)
  have hpred : cycleGet C' hC'.ne_nil (m - 1 + C'.length - 1) = C'[m - 2]'(by omega) := by
    rw [cycleGet_pred_lt hC'.ne_nil (by omega : 1 ≤ m - 1) (by omega)]; congr 1
  have hsucc : cycleGet C' hC'.ne_nil (m - 1 + 1) = C'[0]'hm_pos := by
    dsimp only [m]; exact cycleGet_succ_last hC'.ne_nil hm_pos
  have hm2_x : D.Adj (C'[m - 2]'(by omega)) x := hpred ▸ hm1_p1.1
  have hx_0 : D.Adj x (C'[0]'hm_pos) := hsucc ▸ hm1_p1.2
  have hm2_q : D.Adj (C'[m - 2]'(by omega)) y_b := by
    rw [← hpred, ← hq_eq, ← hget_eq q hq_lt]; exact hc3.1
  have hq_0 : D.Adj y_b (C'[0]'hm_pos) := by
    rw [← hsucc, ← hq_eq, ← hget_eq q hq_lt]; exact hc3.2.1
  have hya_q1 : D.Adj y_a (C'[q + 1]'(by omega)) := by
    rw [← hy_a_eq, ← hget_eq (m - 1) (by omega), ← hget_eq (q + 1) (by omega)]
    exact hc3.2.2.1
  have hq1_ya : D.Adj (C'[q - 1]'(by omega)) y_a := by
    have hp := cycleGet_pred_lt hC'.ne_nil hq1 hq_lt
    rw [← hp, ← hy_a_eq, ← hget_eq (m - 1) (by omega)]; exact hc3.2.2.2
  have hq_p1 := (proposition1 hloop hC' hmax' hxC' hdegx' q).2.2
    (by rw [hget_eq q hq_lt, hq_eq]; exact ((hN y_b).mp hy_b).2)
  have hq1_x : D.Adj (C'[q - 1]'(by omega)) x := by
    have hp := cycleGet_pred_lt hC'.ne_nil hq1 hq_lt
    rw [← hp]; exact hq_p1.1
  have hx_q1 : D.Adj x (C'[q + 1]'(by omega)) := by
    rw [← hget_eq (q + 1) (by omega)]; exact hq_p1.2
  have hya_0 : D.Adj y_a (C'[0]'hm_pos) := by
    have hcl := hC'.adj_getLast_head
    rwa [List.getLast_eq_getElem, List.head_eq_getElem_zero, hy_a_eq] at hcl
  have hdisj_x : ∀ {a b : ℕ}, List.Disjoint (cycleSubpath C' hC'.ne_nil a b) [x] := by
    intro a b w hw hwx
    rw [List.mem_singleton.mp hwx] at hw; exact hxC' (cycleSubpath_subset hC'.ne_nil _ _ x hw)
  have hdisj_y : ∀ {a b : ℕ}, a ≤ b → b ≤ m - 2 →
      List.Disjoint (cycleSubpath C' hC'.ne_nil a b) [y_a] := by
    intro a b hab hb w hw hwy
    rw [List.mem_singleton.mp hwy, ← hy_a_eq] at hw
    exact cycleLast_notMem_cycleSubpath hC'.nodup hC'.ne_nil hab (by omega) hw
  have hdisj_xy : List.Disjoint [x] [y_a] := fun {w} hwx hwy ↦ by
    rw [List.mem_singleton] at hwx hwy; subst hwx; subst hwy
    exact hxC' ((hmem _).mpr ((hN _).mp hy_a).1)
  have hRya := isDirectedPathFromTo_singleton D y_a
  have hRx := isDirectedPathFromTo_singleton D x
  have hcontra_24 : ∀ (p₁ p₂ : ℕ) {u v : V} (hp12 : p₁ + 1 ≤ p₂) (hp2m : p₂ + 1 ≤ m - 2),
      (∀ {a b : ℕ}, a ≤ b → b ≤ m - 2 → List.Disjoint (cycleSubpath C' hC'.ne_nil a b) [u]) →
      (∀ {a b : ℕ}, a ≤ b → b ≤ m - 2 → List.Disjoint (cycleSubpath C' hC'.ne_nil a b) [v]) →
      List.Disjoint [u] [v] →
      D.Adj (C'[p₁]'(by omega)) u → D.Adj u (C'[p₂ + 1]'(by omega)) →
      D.Adj (C'[m - 2]'(by omega)) (C'[p₁ + 1]'(by omega)) →
      D.Adj (C'[p₂]'(by omega)) v → D.Adj v (C'[0]'hm_pos) → False := by
    intro p₁ p₂ u v hp12 hp2m hdu hdv hduv h1 h2 h3 h4 h5
    let P₁ := cycleSubpath C' hC'.ne_nil 0 p₁
    let P₂ := cycleSubpath C' hC'.ne_nil (p₂ + 1) (m - 2)
    let P₃ := cycleSubpath C' hC'.ne_nil (p₁ + 1) p₂
    have hd12 : List.Disjoint P₁ P₂ := cycleSubpath_disjoint_ne hC'.nodup hC'.ne_nil
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hd13 : List.Disjoint P₁ P₃ := cycleSubpath_disjoint_ne hC'.nodup hC'.ne_nil
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hd23 : List.Disjoint P₂ P₃ := cycleSubpath_disjoint_ne hC'.nodup hC'.ne_nil
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hP1u := isDirectedPathFromTo_append_of_adj
      (cycleSubpath_isDirectedPathFromTo hC' 0 p₁) (isDirectedPathFromTo_singleton D u)
      (hdu (by omega) (by omega)) (by rwa [hget_eq p₁ (by omega)])
    have hP23 := isDirectedPathFromTo_append_of_adj
      (cycleSubpath_isDirectedPathFromTo hC' (p₂ + 1) (m - 2))
      (cycleSubpath_isDirectedPathFromTo hC' (p₁ + 1) p₂) hd23
      (by rwa [hget_eq (m - 2) (by omega), hget_eq (p₁ + 1) (by omega)])
    have hP1u23 := isDirectedPathFromTo_append_of_adj hP1u hP23
      (List.disjoint_append_right.mpr
        ⟨List.disjoint_append_left.mpr ⟨hd12, (hdu (by omega) (by omega)).symm⟩,
         List.disjoint_append_left.mpr ⟨hd13, (hdu (by omega) (by omega)).symm⟩⟩)
      (by rwa [hget_eq (p₂ + 1) (by omega)])
    have hP1u23v := isDirectedPathFromTo_append_of_adj hP1u23
      (isDirectedPathFromTo_singleton D v)
      (List.disjoint_append_left.mpr
        ⟨List.disjoint_append_left.mpr ⟨hdv (by omega) (by omega), hduv⟩,
         List.disjoint_append_left.mpr ⟨hdv (by omega) (by omega), hdv (by omega) (by omega)⟩⟩)
      (by rwa [hget_eq p₂ (by omega)])
    have hcyc := isDirectedCycle_of_isDirectedPathFromTo hP1u23v (by rwa [hget_eq 0 hm_pos])
    have hlen1 := cycleSubpath_length_of_le hC'.ne_nil (a := 0) (b := p₁) (by omega) (by omega)
    have hlen2 :=
      cycleSubpath_length_of_le hC'.ne_nil (a := p₂ + 1) (b := m - 2) (by omega) (by omega)
    have hlen3 :=
      cycleSubpath_length_of_le hC'.ne_nil (a := p₁ + 1) (b := p₂) (by omega) (by omega)
    have hle := hmax' _ hcyc
    change (((P₁ ++ [u]) ++ (P₂ ++ P₃)) ++ [v]).length ≤ m at hle
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_singleton, List.length_singleton] at hle
    dsimp only [P₁, P₂, P₃] at hlen1 hlen2 hlen3 hle; omega
  have hpart_i : ∀ j : ℕ, (hj : j ≤ m - 3) →
      D.Adj (C'[j]'(by omega)) x → ¬ D.Adj y_a (C'[j + 1]'(by omega)) := by
    intro j hj hjx hyaj1
    rcases lt_trichotomy j q with hlt | rfl | hgt
    · let P₁ := cycleSubpath C' hC'.ne_nil 0 j
      let P₂ := cycleSubpath C' hC'.ne_nil (q + 1) (m - 1)
      let P₃ := cycleSubpath C' hC'.ne_nil (j + 1) q
      have hd12 : List.Disjoint P₁ P₂ := cycleSubpath_disjoint_ne hC'.nodup hC'.ne_nil
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hd13 : List.Disjoint P₁ P₃ := cycleSubpath_disjoint_ne hC'.nodup hC'.ne_nil
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hd23 : List.Disjoint P₂ P₃ := cycleSubpath_disjoint_ne hC'.nodup hC'.ne_nil
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have h1x := isDirectedPathFromTo_append_of_adj
        (cycleSubpath_isDirectedPathFromTo hC' 0 j) hRx hdisj_x (by rwa [hget_eq j (by omega)])
      have h23 := isDirectedPathFromTo_append_of_adj
        (cycleSubpath_isDirectedPathFromTo hC' (q + 1) (m - 1))
        (cycleSubpath_isDirectedPathFromTo hC' (j + 1) q) hd23
        (by rwa [hget_eq (m - 1) (by omega), hget_eq (j + 1) (by omega), hy_a_eq])
      have h1x23 := isDirectedPathFromTo_append_of_adj h1x h23
        (List.disjoint_append_right.mpr
          ⟨List.disjoint_append_left.mpr ⟨hd12, hdisj_x.symm⟩,
           List.disjoint_append_left.mpr ⟨hd13, hdisj_x.symm⟩⟩)
        (by rwa [hget_eq (q + 1) (by omega)])
      have hcyc := isDirectedCycle_of_isDirectedPathFromTo h1x23
        (by rwa [hget_eq q hq_lt, hget_eq 0 hm_pos, hq_eq])
      have hlen1 := cycleSubpath_length_of_le hC'.ne_nil (a := 0) (b := j) (by omega) (by omega)
      have hlen2 :=
        cycleSubpath_length_of_le hC'.ne_nil (a := q + 1) (b := m - 1) (by omega) (by omega)
      have hlen3 :=
        cycleSubpath_length_of_le hC'.ne_nil (a := j + 1) (b := q) (by omega) (by omega)
      have hle := hmax' _ hcyc
      change ((P₁ ++ [x]) ++ (P₂ ++ P₃)).length ≤ m at hle
      rw [List.length_append, List.length_append, List.length_append,
        List.length_singleton] at hle
      dsimp only [P₁, P₂, P₃] at hlen1 hlen2 hlen3 hle; omega
    · exact ((hN y_b).mp hy_b).2.2 (hq_eq ▸ hjx)
    · have hm2_q' : D.Adj (C'[m - 2]'(by omega)) (C'[q - 1 + 1]'(by omega)) := by
        simpa [Nat.sub_add_cancel hq1, ← hq_eq] using hm2_q
      exact hcontra_24 (q - 1) j (by omega) (by omega) (fun ha hb ↦ hdisj_y ha hb)
        (fun _ _ ↦ hdisj_x) hdisj_xy.symm hq1_ya hyaj1 hm2_q' hjx hx_0
  have hpart_ii : ∀ j : ℕ, 1 ≤ j → (hj : j ≤ m - 2) →
      D.Adj x (C'[j]'(by omega)) → ¬ D.Adj (C'[j - 1]'(by omega)) y_a := by
    intro j hj1 hj2 hxj hj1ya
    rcases lt_trichotomy j q with hlt | rfl | hgt
    · let P₁ := cycleSubpath C' hC'.ne_nil 0 (j - 1)
      let P₂ := cycleSubpath C' hC'.ne_nil (q + 1) (m - 2)
      let P₃ := cycleSubpath C' hC'.ne_nil j q
      have hd12 : List.Disjoint P₁ P₂ := cycleSubpath_disjoint_ne hC'.nodup hC'.ne_nil
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hd13 : List.Disjoint P₁ P₃ := cycleSubpath_disjoint_ne hC'.nodup hC'.ne_nil
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hd23 : List.Disjoint P₂ P₃ := cycleSubpath_disjoint_ne hC'.nodup hC'.ne_nil
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have h1y := isDirectedPathFromTo_append_of_adj
        (cycleSubpath_isDirectedPathFromTo hC' 0 (j - 1)) hRya (hdisj_y (by omega) (by omega))
        (by rwa [hget_eq (j - 1) (by omega)])
      have h2x := isDirectedPathFromTo_append_of_adj
        (cycleSubpath_isDirectedPathFromTo hC' (q + 1) (m - 2)) hRx hdisj_x
        (by rwa [hget_eq (m - 2) (by omega)])
      have h2x3 := isDirectedPathFromTo_append_of_adj h2x
        (cycleSubpath_isDirectedPathFromTo hC' j q)
        (List.disjoint_append_left.mpr ⟨hd23, hdisj_x.symm⟩) (by rwa [hget_eq j (by omega)])
      have h1y2x3 := isDirectedPathFromTo_append_of_adj h1y h2x3
        (List.disjoint_append_right.mpr
          ⟨List.disjoint_append_right.mpr
            ⟨List.disjoint_append_left.mpr ⟨hd12, (hdisj_y (by omega) (by omega)).symm⟩,
             List.disjoint_append_left.mpr ⟨hdisj_x, hdisj_xy.symm⟩⟩,
           List.disjoint_append_left.mpr ⟨hd13, (hdisj_y (by omega) (by omega)).symm⟩⟩)
        (by rwa [hget_eq (q + 1) (by omega)])
      have hcyc := isDirectedCycle_of_isDirectedPathFromTo h1y2x3
        (by rwa [hget_eq q hq_lt, hget_eq 0 hm_pos, hq_eq])
      have hlen1 :=
        cycleSubpath_length_of_le hC'.ne_nil (a := 0) (b := j - 1) (by omega) (by omega)
      have hlen2 :=
        cycleSubpath_length_of_le hC'.ne_nil (a := q + 1) (b := m - 2) (by omega) (by omega)
      have hlen3 := cycleSubpath_length_of_le hC'.ne_nil (a := j) (b := q) (by omega) (by omega)
      have hle := hmax' _ hcyc
      change ((P₁ ++ [y_a]) ++ ((P₂ ++ [x]) ++ P₃)).length ≤ m at hle
      rw [List.length_append, List.length_append, List.length_append, List.length_append,
        List.length_singleton, List.length_singleton] at hle
      dsimp only [P₁, P₂, P₃] at hlen1 hlen2 hlen3 hle; omega
    · exact ((hN y_b).mp hy_b).2.1 (hq_eq ▸ hxj)
    · have hm2_q' : D.Adj (C'[m - 2]'(by omega)) (C'[q - 1 + 1]'(by omega)) := by
        simpa [Nat.sub_add_cancel hq1, ← hq_eq] using hm2_q
      exact hcontra_24 (q - 1) (j - 1) (by omega) (by omega) (fun _ _ ↦ hdisj_x)
        (fun ha hb ↦ hdisj_y ha hb) hdisj_xy hq1_x
        (by convert hxj using 2; omega) hm2_q' hj1ya hya_0
  exact ⟨C', hC', hlen, hmem, hlast, hm4, hm2_x, hx_0, hpart_i, hpart_ii⟩

private lemma claim4_nonadj_of_anchor {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    {N : Finset V} (hN : ∀ y : V, y ∈ N ↔ y ∈ C ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (hdegN : ∀ y ∈ N, D.degreeOn (by classical exact C.toFinset) y = C.length)
    {y_a y_b : V} (hy_a : y_a ∈ N) (hy_b : y_b ∈ N) (hab : y_a ≠ y_b)
    (hna : ¬ D.Adj y_a y_b ∧ ¬ D.Adj y_b y_a) :
    ∀ y ∈ N, y ≠ y_a → ¬ D.Adj y_a y ∧ ¬ D.Adj y y_a := by
  classical
  obtain ⟨C', hC', hlen, hmem, hlast, hm4, hm2_x, hx_0, hpart_i, hpart_ii⟩ :=
    claim4_rotated_avoidance hloop hC hmax hxC hdegx hN hdegN hy_a hy_b hab hna
  set m := C'.length
  have hm_pos : 0 < m := hC'.isDirectedPath.length_pos
  have hy_a_eq : C'[m - 1]'(Nat.sub_lt hm_pos Nat.zero_lt_one) = y_a := hlast hm_pos
  have hC'fin : C'.toFinset = C.toFinset := by ext w; simp [hmem]
  have hxC' : x ∉ C' := fun h ↦ hxC ((hmem x).mp h)
  have hmax' : ∀ C'' : List V, D.IsDirectedCycle C'' → C''.length ≤ m := fun C'' h ↦
    hlen ▸ hmax C'' h
  have hdegx' : D.degreeOn C'.toFinset x = m := by rw [hlen, hC'fin]; exact hdegx
  have hget_eq : ∀ (k : ℕ) (hk : k < m), cycleGet C' hC'.ne_nil k = C'[k]'hk := fun k hk ↦ by
    rw [cycleGet_def]; congr 1; exact Nat.mod_eq_of_lt hk
  intro y hy hy_ne
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem ((hmem y).mpr ((hN y).mp hy).1)
  have hy_na := ((hN y).mp hy).2
  have hj_ne_last : j ≠ m - 1 := fun hEq ↦ hy_ne (by rw [← hj_eq, ← hy_a_eq]; congr 1)
  have hj_ne_0 : j ≠ 0 := fun h0 ↦ hy_na.1 (by
    have h0' : C'[0]'hm_pos = y := by rw [← hj_eq]; congr 1; exact h0.symm
    exact h0' ▸ hx_0)
  have hj_ne_m2 : j ≠ m - 2 := fun hp ↦ hy_na.2 (by
    have hp' : C'[m - 2]'(by omega) = y := by rw [← hj_eq]; congr 1; exact hp.symm
    exact hp' ▸ hm2_x)
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj_ne_0
  have hj3 : j ≤ m - 3 := by omega
  have hj_p1 := (proposition1 hloop hC' hmax' hxC' hdegx' j).2.2 (by
    rw [hget_eq j hj_lt, hj_eq]; exact hy_na)
  have hj1_x : D.Adj (C'[j - 1]'(by omega)) x := by
    simpa [cycleGet_pred_lt hC'.ne_nil hj1 hj_lt] using hj_p1.1
  have hx_j1 : D.Adj x (C'[j + 1]'(by omega)) := by
    simpa [hget_eq (j + 1) (by omega)] using hj_p1.2
  refine ⟨?_, ?_⟩
  · have h1 := hpart_i (j - 1) (by omega) hj1_x
    have heq : C'[(j - 1) + 1]'(by omega) = y := by rw [← hj_eq]; congr 1; omega
    rwa [heq] at h1
  · have h2 := hpart_ii (j + 1) (by omega) (by omega) hx_j1
    have heq : C'[(j + 1) - 1]'(by omega) = y := by rw [← hj_eq]; congr 1
    rwa [heq] at h2

private lemma list_getElem_eq_of_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) :
    l[i]'hi = l[j]'hj := by subst h; rfl

private lemma claim4_gap_agree [DecidableEq V] {D : Digraph V} {C' Q : List V} {x y : V}
    {s e : ℕ} (hm4 : 4 ≤ C'.length) (hs_le : s ≤ e) (he_le : e ≤ C'.length - 2)
    (hQ : D.IsDirectedPath Q) (hQ_len : Q.length = e - s + 1)
    (hQ_get : ∀ (i : ℕ) (hi : i < Q.length), Q[i]'hi = C'[s + i]'(by omega))
    (hxQ : x ∉ Q) (hyQ : y ∉ Q) (hadj_xQ : ∀ z ∈ Q, D.Adj x z ∨ D.Adj z x)
    (hnoins_x : ∀ i : Fin (Q.length - 1),
      ¬ (D.Adj (Q[i.val]'(by omega)) x ∧ D.Adj x (Q[i.val + 1]'(by omega))))
    (hdeg_x : D.degreeOn Q.toFinset x = Q.length + 1)
    (hnoins_y : ∀ i : Fin (Q.length - 1),
      ¬ (D.Adj (Q[i.val]'(by omega)) y ∧ D.Adj y (Q[i.val + 1]'(by omega))))
    (hdeg_y : D.degreeOn Q.toFinset y = Q.length + 1)
    (hpart_i : ∀ (j : ℕ) (hj : j ≤ C'.length - 3),
      D.Adj (C'[j]'(by omega)) x → ¬ D.Adj y (C'[j + 1]'(by omega)))
    (hpart_ii : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ C'.length - 2),
      D.Adj x (C'[j]'(by omega)) → ¬ D.Adj (C'[j - 1]'(by omega)) y) :
    ∀ w ∈ Q, (D.Adj x w ↔ D.Adj y w) ∧ (D.Adj w x ↔ D.Adj w y) := by
  classical
  obtain ⟨l, hl_out, hl_in⟩ := single_vertex_cut_of_no_insert hQ hxQ hadj_xQ hnoins_x hdeg_x
  have hy_ends := adj_endpoints_of_not_insert_of_degreeOn_eq_add_one hQ hyQ hnoins_y hdeg_y
  have hadj_yQ : ∀ i : Fin Q.length, D.Adj y Q[i.val] ∨ D.Adj Q[i.val] y := by
    intro i; by_contra hnot; push Not at hnot
    have hi0 : i.val ≠ 0 := fun h0 ↦ hnot.1 (by
      rcases i with ⟨iv, hiv⟩; dsimp at h0; subst h0
      rw [← List.head_eq_getElem_zero hQ.ne_nil]; exact hy_ends.1)
    have him : i.val ≠ Q.length - 1 := fun hm ↦ hnot.2 (by
      rcases i with ⟨iv, hiv⟩; dsimp at hm; subst hm
      rw [← List.getLast_eq_getElem hQ.ne_nil]; exact hy_ends.2)
    have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi0
    have hi2 : i.val + 1 < Q.length := by omega
    let Q₁ := Q.take i.val; let Q₂ := Q.drop (i.val + 1)
    have hQ₁ : D.IsDirectedPath Q₁ := hQ.take hi1
    have hQ₂ : D.IsDirectedPath Q₂ := hQ.drop hi2
    have hQ₁len : Q₁.length = i.val := by dsimp only [Q₁]; rw [List.length_take]; omega
    have hQ₂len : Q₂.length = Q.length - (i.val + 1) := by dsimp only [Q₂]; rw [List.length_drop]
    have hyQ₁ : y ∉ Q₁ := fun h ↦ hyQ (List.mem_of_mem_take h)
    have hyQ₂ : y ∉ Q₂ := fun h ↦ hyQ (List.mem_of_mem_drop h)
    have hnoins₁ : ∀ t : Fin (Q₁.length - 1),
        ¬ (D.Adj (Q₁[t.val]'(by omega)) y ∧ D.Adj y (Q₁[t.val + 1]'(by omega))) := by
      intro t ⟨h1, h2⟩; simp only [Q₁, List.getElem_take] at h1 h2
      exact hnoins_y ⟨t.val, by omega⟩ ⟨h1, h2⟩
    have hnoins₂ : ∀ t : Fin (Q₂.length - 1),
        ¬ (D.Adj (Q₂[t.val]'(by omega)) y ∧ D.Adj y (Q₂[t.val + 1]'(by omega))) := by
      intro t ⟨h1, h2⟩; simp only [Q₂, List.getElem_drop] at h1 h2
      have h1' : D.Adj (Q[i.val + 1 + t.val]'(by omega)) y := h1
      have h2' : D.Adj y (Q[(i.val + 1 + t.val) + 1]'(by omega)) := by convert h2 using 2
      exact hnoins_y ⟨i.val + 1 + t.val, by omega⟩ ⟨h1', h2'⟩
    have hsplit := degreeOn_split_at_nonadj hQ i.isLt hnot.1 hnot.2
    have hd1 := degreeOn_directedPath_le_add_one hQ₁ hyQ₁ hnoins₁
    have hd2 := degreeOn_directedPath_le_add_one hQ₂ hyQ₂ hnoins₂
    change D.degreeOn Q₁.toFinset y + D.degreeOn Q₂.toFinset y = D.degreeOn Q.toFinset y at hsplit
    have hd1_eq : D.degreeOn Q₁.toFinset y = Q₁.length + 1 := by omega
    have hd2_eq : D.degreeOn Q₂.toFinset y = Q₂.length + 1 := by omega
    by_cases hle_l : i.val ≤ l.val
    · have hxi : D.Adj x (C'[s + i.val]'(by omega)) := by
        rw [← hQ_get i.val i.isLt]; exact (hl_out i).mpr hle_l
      have hn_prev := hpart_ii (s + i.val) (by omega) (by omega) hxi
      have hlast1 : Q₁.getLast hQ₁.ne_nil = C'[s + i.val - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]; simp only [Q₁, List.getElem_take, hQ₁len]
        rw [hQ_get _ (by omega)]
        exact list_getElem_eq_of_eq _ _ (by omega)
      have hend1 := (adj_endpoints_of_not_insert_of_degreeOn_eq_add_one
        hQ₁ hyQ₁ hnoins₁ hd1_eq).2
      rw [hlast1] at hend1; exact hn_prev hend1
    · have hix : D.Adj (C'[s + i.val]'(by omega)) x := by
        rw [← hQ_get i.val i.isLt]; exact (hl_in i).mpr (by omega)
      have hn_next := hpart_i (s + i.val) (by omega) hix
      have hhead2 : Q₂.head hQ₂.ne_nil = C'[s + i.val + 1]'(by omega) := by
        rw [List.head_eq_getElem_zero]; simp only [Q₂, List.getElem_drop, Nat.add_zero]
        rw [hQ_get _ (by omega)]
        exact list_getElem_eq_of_eq _ _ (by omega)
      have hend2 := (adj_endpoints_of_not_insert_of_degreeOn_eq_add_one
        hQ₂ hyQ₂ hnoins₂ hd2_eq).1
      rw [hhead2] at hend2; exact hn_next hend2
  have hnot_out_gt : ∀ i : Fin Q.length, l.val < i.val → ¬ D.Adj y Q[i.val] := by
    intro i hgt
    have hi1_x : D.Adj (C'[s + i.val - 1]'(by omega)) x := by
      have h1 : Q[i.val - 1]'(by omega) = C'[s + i.val - 1]'(by omega) := by
        rw [hQ_get _ (by omega)]
        exact list_getElem_eq_of_eq _ _ (by omega)
      rw [← h1]; exact (hl_in ⟨i.val - 1, by omega⟩).mpr (by dsimp; omega)
    have hn := hpart_i (s + i.val - 1) (by omega) hi1_x
    have hget' : C'[(s + i.val - 1) + 1]'(by omega) = Q[i.val] := by
      rw [hQ_get i.val i.isLt]
      exact list_getElem_eq_of_eq _ _ (by omega)
    rwa [hget'] at hn
  have hnot_in_lt : ∀ i : Fin Q.length, i.val < l.val → ¬ D.Adj Q[i.val] y := by
    intro i hlt
    have hx_i1 : D.Adj x (C'[s + i.val + 1]'(by omega)) := by
      have h1 : Q[i.val + 1]'(by omega) = C'[s + i.val + 1]'(by omega) := by
        rw [hQ_get _ (by omega)]
        exact list_getElem_eq_of_eq _ _ (by omega)
      rw [← h1]; exact (hl_out ⟨i.val + 1, by omega⟩).mpr (by dsimp; omega)
    have hn := hpart_ii (s + i.val + 1) (by omega) (by omega) hx_i1
    have hget' : C'[(s + i.val + 1) - 1]'(by omega) = Q[i.val] := by
      rw [hQ_get i.val i.isLt]
      exact list_getElem_eq_of_eq _ _ (by omega)
    rwa [hget'] at hn
  have hadj_yQ_mem : ∀ z ∈ Q, D.Adj y z ∨ D.Adj z y := fun z hz ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz; exact hadj_yQ ⟨i, hi⟩
  obtain ⟨l', hl'_out, hl'_in⟩ := single_vertex_cut_of_no_insert hQ hyQ hadj_yQ_mem
    hnoins_y hdeg_y
  have hl_eq : l' = l := Fin.ext (by
    have h1 : l'.val ≤ l.val :=
      not_lt.mp fun hlt ↦ hnot_out_gt l' hlt ((hl'_out l').mpr le_rfl)
    have h2 : l.val ≤ l'.val :=
      not_lt.mp fun hlt ↦ hnot_in_lt l' hlt ((hl'_in l').mpr le_rfl)
    omega)
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  exact ⟨(hl_out ⟨i, hi⟩).trans (by rw [← hl_eq]; exact (hl'_out ⟨i, hi⟩).symm),
    (hl_in ⟨i, hi⟩).trans (by rw [← hl_eq]; exact (hl'_in ⟨i, hi⟩).symm)⟩

/-- **Theorem D, Claim 4 (`main.tex` lines 529–598)**: if `N := {y ∈ C | E(x, y) = ∅}` (where each
`y ∈ N` satisfies `d(y, C) = |C|`) contains two distinct non-adjacent vertices, then `N` is an
independent set and every `y ∈ N` satisfies `O(x, C) = O(y, C)` and `I(x, C) = I(y, C)`. -/
theorem theoremD_claim4 {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    {N : Finset V} (hN : ∀ y : V, y ∈ N ↔ y ∈ C ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (hdegN : ∀ y ∈ N, D.degreeOn (by classical exact C.toFinset) y = C.length)
    {y₀ y₁ : V} (hy₀ : y₀ ∈ N) (hy₁ : y₁ ∈ N) (hy₀₁ : y₀ ≠ y₁)
    (hna₀₁ : ¬ D.Adj y₀ y₁ ∧ ¬ D.Adj y₁ y₀) :
    (∀ u ∈ N, ∀ v ∈ N, u ≠ v → ¬ D.Adj u v ∧ ¬ D.Adj v u) ∧
    (∀ y ∈ N, ∀ w ∈ C, (D.Adj x w ↔ D.Adj y w) ∧ (D.Adj w x ↔ D.Adj w y)) := by
  classical
  have hindep : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → ¬ D.Adj u v ∧ ¬ D.Adj v u := by
    intro u hu v hv huv
    have hy₀_na := claim4_nonadj_of_anchor hloop hC hmax hxC hdegx hN hdegN hy₀ hy₁ hy₀₁ hna₀₁
    by_cases huy0 : u = y₀
    · subst huy0; exact hy₀_na v hv huv.symm
    · by_cases hvy0 : v = y₀
      · subst hvy0; have h := hy₀_na u hu huy0; exact ⟨h.2, h.1⟩
      · have huy0_na := hy₀_na u hu huy0
        exact claim4_nonadj_of_anchor hloop hC hmax hxC hdegx hN hdegN hu hy₀ huy0
          ⟨huy0_na.2, huy0_na.1⟩ v hv huv.symm
  refine ⟨hindep, fun y hy w hwC ↦ ?_⟩
  by_cases hwN : w ∈ N
  · have hxw := ((hN w).mp hwN).2
    have hyw : ¬ D.Adj y w ∧ ¬ D.Adj w y := by
      by_cases hyw_eq : y = w
      · subst hyw_eq; exact ⟨hloop y, hloop y⟩
      · exact hindep y hy w hwN hyw_eq
    exact ⟨⟨fun h ↦ (hxw.1 h).elim, fun h ↦ (hyw.1 h).elim⟩,
      ⟨fun h ↦ (hxw.2 h).elim, fun h ↦ (hyw.2 h).elim⟩⟩
  · let y' := if y = y₀ then y₁ else y₀
    have hy' : y' ∈ N := by dsimp [y']; split_ifs <;> assumption
    have hy_ne_y' : y ≠ y' := by dsimp [y']; split_ifs with h <;> [exact h ▸ hy₀₁; exact h]
    obtain ⟨C', hC', hlen, hmem, hlast, hm4, hm2_x, hx_0, hpart_i, hpart_ii⟩ :=
      claim4_rotated_avoidance hloop hC hmax hxC hdegx hN hdegN hy hy' hy_ne_y'
        (hindep y hy y' hy' hy_ne_y')
    set m := C'.length
    have hm_pos : 0 < m := hC'.isDirectedPath.length_pos
    have hy_eq : C'[m - 1]'(Nat.sub_lt hm_pos Nat.zero_lt_one) = y := hlast hm_pos
    have hC'fin : C'.toFinset = C.toFinset := by ext z; simp [hmem]
    have hxC' : x ∉ C' := fun h ↦ hxC ((hmem x).mp h)
    have hmax' : ∀ C'' : List V, D.IsDirectedCycle C'' → C''.length ≤ m := fun C'' h ↦
      hlen ▸ hmax C'' h
    have hdegx' : D.degreeOn C'.toFinset x = m := by rw [hlen, hC'fin]; exact hdegx
    have hdegy' : D.degreeOn C'.toFinset y = m := by rw [hlen, hC'fin]; exact hdegN y hy
    have hget_eq : ∀ (k : ℕ) (hk : k < m), cycleGet C' hC'.ne_nil k = C'[k]'hk := fun k hk ↦ by
      rw [cycleGet_def]; congr 1; exact Nat.mod_eq_of_lt hk
    let ts : List ℕ := (List.range m).filter fun t ↦ decide (cycleGet C' hC'.ne_nil t ∈ N)
    have hts_mem : ∀ t, t ∈ ts ↔ t < m ∧ cycleGet C' hC'.ne_nil t ∈ N := fun t ↦ by simp [ts]
    have hts_pw : ts.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hts_nd : ts.Nodup := hts_pw.imp Nat.ne_of_lt
    have hts_mono : ∀ {i j : Fin ts.length}, i.val < j.val → ts[i.val] < ts[j.val] :=
      fun {i j} hij ↦ List.pairwise_iff_getElem.mp hts_pw i.val j.val i.isLt j.isLt hij
    have hm1_ts : m - 1 ∈ ts :=
      (hts_mem (m - 1)).mpr ⟨by omega, by rwa [hget_eq (m - 1) (by omega), hy_eq]⟩
    have hts_ne : ts ≠ [] := List.ne_nil_of_mem hm1_ts
    have hts_len_pos : 0 < ts.length := List.length_pos_iff.mpr hts_ne
    have hts_last : ts[ts.length - 1]'(Nat.sub_lt hts_len_pos Nat.zero_lt_one) = m - 1 := by
      obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hm1_ts
      have hlast_lt : ts[ts.length - 1]'(Nat.sub_lt hts_len_pos Nat.zero_lt_one) < m :=
        ((hts_mem _).mp (List.getElem_mem _)).1
      by_contra hne
      have hk_lt : k < ts.length - 1 := lt_of_le_of_ne (by omega) fun hEq ↦ hne (hEq ▸ hk_eq)
      have hlt := hts_mono (i := ⟨k, hk⟩) (j := ⟨ts.length - 1, by omega⟩) hk_lt
      dsimp at hlt; omega
    have h0_not_ts : 0 ∉ ts := fun h ↦ by
      have h1 := ((hts_mem 0).mp h).2; rw [hget_eq 0 hm_pos] at h1
      exact ((hN _).mp h1).2.1 hx_0
    have hts_pos0 : 1 ≤ ts[0]'hts_len_pos := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
      h0_not_ts (h0 ▸ List.getElem_mem hts_len_pos)
    have hsucc_not_ts : ∀ t ∈ ts, t + 1 < m → t + 1 ∉ ts := by
      intro t ht ht1 ht1_mem
      have ht_na := ((hN _).mp ((hts_mem t).mp ht).2).2
      have hax := ((proposition1 hloop hC' hmax' hxC' hdegx' t).2.2 ht_na).2
      exact ((hN _).mp ((hts_mem (t + 1)).mp ht1_mem).2).2.1 hax
    have hts_len : ts.length = #N := by
      rw [← List.toFinset_card_of_nodup hts_nd]
      refine Finset.card_bij (fun t _ ↦ cycleGet C' hC'.ne_nil t)
        (fun _ ht ↦ ((hts_mem _).mp (List.mem_toFinset.mp ht)).2)
        (fun a ha b hb hEq ↦ by
          have ha' := ((hts_mem a).mp (List.mem_toFinset.mp ha)).1
          have hb' := ((hts_mem b).mp (List.mem_toFinset.mp hb)).1
          have hmod := (cycleGet_inj_mod hC'.nodup hC'.ne_nil).mp hEq
          rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod)
        fun z hz ↦ by
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ((hmem z).mpr ((hN z).mp hz).1)
          exact ⟨t, List.mem_toFinset.mpr ((hts_mem t).mpr ⟨ht, by rwa [hget_eq t ht]⟩),
            hget_eq t ht⟩
    have hts_ge2 : 2 ≤ ts.length := by
      rw [hts_len]
      have h2 := Finset.card_le_card
        (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hy'))
      rwa [Finset.card_pair hy_ne_y'] at h2
    let s₀ : Fin ts.length → ℕ := fun k ↦ if k.val = 0 then 0 else ts[k.val - 1] + 1
    let e₀ : Fin ts.length → ℕ := fun k ↦ ts[k.val] - 1
    let gap : Fin ts.length → List V := fun k ↦ cycleSubpath C' hC'.ne_nil (s₀ k) (e₀ k)
    have hgap_bounds : ∀ k : Fin ts.length, s₀ k ≤ e₀ k ∧ e₀ k ≤ m - 2 := by
      intro k
      have hk_lt_last : ts[k.val] ≤ m - 1 := by
        rcases lt_or_eq_of_le (by omega : k.val ≤ ts.length - 1) with hlt | hEq
        · exact le_of_lt (hts_last ▸ hts_mono (i := k) (j := ⟨ts.length - 1, by omega⟩) hlt)
        · have : ts[k.val] = ts[ts.length - 1]'(by omega) := by congr 1
          omega
      by_cases hk0 : k.val = 0
      · have h0_eq : ts[k.val] = ts[0]'hts_len_pos := by congr 1
        have hlt_last :=
          hts_mono (i := ⟨0, hts_len_pos⟩) (j := ⟨ts.length - 1, by omega⟩) (by dsimp; omega)
        dsimp at hlt_last; rw [hts_last] at hlt_last
        simp only [s₀, e₀, hk0, ↓reduceIte]; omega
      · have hprev_mem : ts[k.val - 1] ∈ ts := List.getElem_mem (by omega)
        have hlt_prev := hts_mono (i := ⟨k.val - 1, by omega⟩) (j := k) (by dsimp; omega)
        dsimp at hlt_prev
        have hne_succ : ts[k.val - 1] + 1 ≠ ts[k.val] := fun hEq ↦
          hsucc_not_ts _ hprev_mem (by omega) (hEq ▸ List.getElem_mem k.isLt)
        simp only [s₀, e₀, hk0, ↓reduceIte]; omega
    have hgap_get : ∀ (k : Fin ts.length) (i : ℕ) (hi : i < (gap k).length),
        (gap k)[i]'hi = C'[s₀ k + i]'(by
          have hb := hgap_bounds k
          have hlen_eq := cycleSubpath_length_of_le hC'.ne_nil hb.1 (by omega)
          dsimp [gap] at hi; rw [hlen_eq] at hi; omega) := fun k i hi ↦ by
      simp only [gap, cycleSubpath_eq_map_range, List.getElem_map, List.getElem_range]
      exact hget_eq (s₀ k + i) _
    have hgap_disj :
        ((Finset.univ : Finset (Fin ts.length)) : Set (Fin ts.length)).PairwiseDisjoint
          fun k ↦ (gap k).toFinset := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro z hz1 hz2; rw [List.mem_toFinset] at hz1 hz2
      have hsep : ∀ p q : Fin ts.length, p.val < q.val → List.Disjoint (gap p) (gap q) :=
        fun p q hpq ↦ by
          have hbp := hgap_bounds p; have hbq := hgap_bounds q
          have hq0 : q.val ≠ 0 := by omega
          have hle_pq : ts[p.val] ≤ ts[q.val - 1] := by
            rcases lt_or_eq_of_le (by omega : p.val ≤ q.val - 1) with hlt | hEq
            · exact le_of_lt (hts_mono (i := p) (j := ⟨q.val - 1, by omega⟩) hlt)
            · exact le_of_eq (by congr 1)
          have hp_pos : 1 ≤ ts[p.val] := by
            rcases Nat.eq_zero_or_pos p.val with hp0 | hppos
            · have : ts[p.val] = ts[0]'hts_len_pos := by congr 1
              omega
            · have := hts_mono (i := ⟨0, hts_len_pos⟩) (j := p) hppos; dsimp at this; omega
          have hlt_s : e₀ p < s₀ q := by dsimp [e₀, s₀]; simp only [hq0, ↓reduceIte]; omega
          exact cycleSubpath_disjoint_ne hC'.nodup hC'.ne_nil hbp.1 (by omega) hbq.1 (by omega)
            (.inl hlt_s)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hsep k₁ k₂ h hz1 hz2
      · exact hsep k₂ k₁ h hz2 hz1
    have hgap_disj_N :
        Disjoint N (Finset.univ.biUnion fun k : Fin ts.length ↦ (gap k).toFinset) := by
      rw [Finset.disjoint_left]; intro z hzN hzB
      rw [Finset.mem_biUnion] at hzB; obtain ⟨k, _, hzk⟩ := hzB
      obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hzk)
      have hbk := hgap_bounds k
      have hlen_eq := cycleSubpath_length_of_le hC'.ne_nil hbk.1 (by omega)
      have hi' : i < e₀ k - s₀ k + 1 := by dsimp [gap] at hi; rw [hlen_eq] at hi; exact hi
      have hget' : (gap k)[i]'hi = C'[s₀ k + i]'(by omega) := hgap_get k i hi
      have ht_ts : s₀ k + i ∈ ts := (hts_mem _).mpr ⟨by omega, by
        rw [hget_eq (s₀ k + i) (by omega), ← hget', hEq]; exact hzN⟩
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ht_ts
      rcases Nat.lt_or_ge j k.val with hjk | hkj
      · have hk0 : k.val ≠ 0 := by omega
        have hle_j : ts[j]'hj ≤ ts[k.val - 1]'(by omega) := by
          rcases lt_or_eq_of_le (by omega : j ≤ k.val - 1) with hlt | hEq'
          · exact le_of_lt (hts_mono (i := ⟨j, hj⟩) (j := ⟨k.val - 1, by omega⟩) hlt)
          · exact le_of_eq (by congr 1)
        dsimp [s₀] at hj_eq; simp only [hk0, ↓reduceIte] at hj_eq; omega
      · have hk_pos : 1 ≤ ts[k.val] := by
          rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
          · have : ts[k.val] = ts[0]'hts_len_pos := by congr 1
            omega
          · have := hts_mono (i := ⟨0, hts_len_pos⟩) (j := k) hkpos; dsimp at this; omega
        have hle_k : ts[k.val] ≤ ts[j]'hj := by
          rcases lt_or_eq_of_le hkj with hlt | hEq'
          · exact le_of_lt (hts_mono (i := k) (j := ⟨j, hj⟩) hlt)
          · exact le_of_eq (by simp only [hEq'])
        rw [hj_eq] at hle_k
        have he₀ : e₀ k = ts[k.val] - 1 := rfl
        rw [he₀] at hi'; omega
    have hC'_part :
        C'.toFinset = N ∪ Finset.univ.biUnion fun k : Fin ts.length ↦ (gap k).toFinset := by
      ext z; simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · intro hzC'
        by_cases hzN : z ∈ N
        · exact .inl hzN
        · right; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hzC'
          have ht_not_ts : t ∉ ts := fun h ↦ hzN (by
            have hmemN := ((hts_mem t).mp h).2; rwa [hget_eq t ht] at hmemN)
          have ht_lt_m1 : t < m - 1 := lt_of_le_of_ne (by omega) fun hEq ↦
            ht_not_ts (hEq ▸ hm1_ts)
          let S_gt : Finset (Fin ts.length) := Finset.univ.filter fun k ↦ t < ts[k.val]
          obtain ⟨k, hkS, hkmin⟩ := S_gt.exists_min_image (fun k ↦ k.val)
            ⟨⟨ts.length - 1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
          have htk : t < ts[k.val] := (Finset.mem_filter.mp hkS).2
          have hsk : s₀ k ≤ t := by
            by_cases hk0 : k.val = 0
            · simp [s₀, hk0]
            · have hnot : ¬ (t < ts[k.val - 1]) := fun hlt ↦ by
                have := hkmin ⟨k.val - 1, by omega⟩
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                dsimp at this; omega
              have hne_prev : ts[k.val - 1] ≠ t := fun hEq ↦
                ht_not_ts (hEq ▸ List.getElem_mem (by omega))
              simp only [s₀, hk0, ↓reduceIte]; omega
          have hbk := hgap_bounds k
          have hlen_eq := cycleSubpath_length_of_le hC'.ne_nil hbk.1 (by omega)
          have hi : t - s₀ k < (gap k).length := by rw [hlen_eq]; dsimp [e₀]; omega
          refine ⟨k, ?_⟩
          have hget' : (gap k)[t - s₀ k]'hi = C'[t]'ht := by
            rw [hgap_get k (t - s₀ k) hi]; congr 1; omega
          exact hget' ▸ List.getElem_mem hi
      · rintro (hzN | ⟨k, hzk⟩)
        · exact (hmem z).mpr ((hN z).mp hzN).1
        · exact cycleSubpath_subset hC'.ne_nil _ _ _ hzk
    have hgap_card_sum : ∑ k : Fin ts.length, ((gap k).length + 1) = m := by
      have hcard := congrArg Finset.card hC'_part
      rw [List.toFinset_card_of_nodup hC'.nodup, Finset.card_union_of_disjoint hgap_disj_N,
        Finset.card_biUnion (fun a ha b hb h ↦ hgap_disj ha hb h)] at hcard
      have hglen : ∑ k : Fin ts.length, #(gap k).toFinset = ∑ k : Fin ts.length, (gap k).length :=
        Finset.sum_congr rfl fun k _ ↦
          List.toFinset_card_of_nodup (cycleSubpath_nodup hC'.nodup hC'.ne_nil _ _)
      rw [hglen, ← hts_len] at hcard
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]; change m = _ at hcard; omega
    have hdeg_gap_x :
        ∀ k : Fin ts.length, D.degreeOn (gap k).toFinset x = (gap k).length + 1 := by
      have hle_all : ∀ k : Fin ts.length, D.degreeOn (gap k).toFinset x ≤ (gap k).length + 1 :=
        fun k ↦ degreeOn_directedPath_le_add_one
          (cycleSubpath_isDirectedPathFromTo hC' (s₀ k) (e₀ k)).1
          (fun h ↦ hxC' (cycleSubpath_subset hC'.ne_nil _ _ x h))
          (not_insert_into_cycleSubpath hC' hmax' hxC' (s₀ k) (e₀ k))
      have hsum_eq : ∑ k : Fin ts.length, D.degreeOn (gap k).toFinset x =
          ∑ k : Fin ts.length, ((gap k).length + 1) := by
        have hN0 : D.degreeOn N x = 0 := degreeOn_eq_zero_of_not_adj D fun z hz ↦ ((hN z).mp hz).2
        rw [hgap_card_sum, ← hdegx', hC'_part, degreeOn_union_disjoint D hgap_disj_N x, hN0,
          zero_add, degreeOn_biUnion_pairwiseDisjoint D Finset.univ (fun k ↦ (gap k).toFinset)
            hgap_disj x]
      exact fun k ↦ ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle_all j)).mp hsum_eq)
        k (Finset.mem_univ k)
    have hPavoid := cycleSubpath_isDirectedPathFromTo hC' 0 (m - 2)
    have hPavoid_len : (cycleSubpath C' hC'.ne_nil 0 (m - 2)).length = m - 1 := by
      rw [cycleSubpath_length_of_le hC'.ne_nil (a := 0) (b := m - 2)
        (by omega) (Nat.sub_lt hm_pos Nat.zero_lt_two)]
      omega
    have hy_not_Pavoid : y ∉ cycleSubpath C' hC'.ne_nil 0 (m - 2) :=
      hy_eq ▸ cycleLast_notMem_cycleSubpath hC'.nodup hC'.ne_nil (by omega) (by omega)
    have hnoins_Pavoid_y : ∀ i : Fin ((cycleSubpath C' hC'.ne_nil 0 (m - 2)).length - 1),
        ¬ (D.Adj ((cycleSubpath C' hC'.ne_nil 0 (m - 2))[i.val]'(by omega)) y ∧
          D.Adj y ((cycleSubpath C' hC'.ne_nil 0 (m - 2))[i.val + 1]'(by omega))) := by
      intro i ⟨h1, h2⟩
      obtain ⟨Q, hQ, hQlen, hQsub⟩ :=
        insert_into_directedPathFromTo hPavoid hy_not_Pavoid i h1 h2
      have hxQ : x ∉ Q := fun hx ↦ hxC' (by
        rcases (hQsub x).mp hx with h | rfl
        · exact cycleSubpath_subset hC'.ne_nil _ _ x h
        · exact (hmem _).mpr ((hN _).mp hy).1)
      have hQhead : Q.head hQ.1.ne_nil = C'[0]'hm_pos := by
        simpa [List.head?_eq_some_head hQ.1.ne_nil, hget_eq 0 hm_pos] using hQ.2.1
      have hQlast : Q.getLast hQ.1.ne_nil = C'[m - 2]'(by omega) := by
        simpa [List.getLast?_eq_some_getLast hQ.1.ne_nil,
          hget_eq (m - 2) (by omega)] using hQ.2.2
      have hcyc : D.IsDirectedCycle (x :: Q) := by
        refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hxQ, hQ.1.nodup⟩, ?_, ?_⟩
        · rcases hQeq : Q with _ | ⟨q₀, qs⟩
          · exact absurd hQeq hQ.1.ne_nil
          · have hq₀ : q₀ = C'[0]'hm_pos := by rw [← hQhead]; simp [hQeq]
            exact List.isChain_cons_cons.mpr ⟨hq₀ ▸ hx_0, hQeq ▸ hQ.1.isChain⟩
        · rw [List.getLast_cons hQ.1.ne_nil, List.head_cons, hQlast]; exact hm2_x
      have := hmax' (x :: Q) hcyc; rw [List.length_cons, hQlen, hPavoid_len] at this; omega
    have hnoins_gap_y : ∀ k : Fin ts.length, ∀ i : Fin ((gap k).length - 1),
        ¬ (D.Adj ((gap k)[i.val]'(by omega)) y ∧ D.Adj y ((gap k)[i.val + 1]'(by omega))) := by
      intro k i ⟨h1, h2⟩
      have hb := hgap_bounds k
      have hlen_k := cycleSubpath_length_of_le hC'.ne_nil hb.1 (by omega)
      have hget_Pavoid : ∀ (t : ℕ) (ht : t < m - 1),
          (cycleSubpath C' hC'.ne_nil 0 (m - 2))[t]'(by omega) = C'[t]'(by omega) := fun t ht ↦ by
        simp only [cycleSubpath_eq_map_range, List.getElem_map, List.getElem_range, Nat.zero_add]
        exact hget_eq t (by omega)
      have hi_lt : i.val < e₀ k - s₀ k + 1 - 1 :=
        Nat.lt_of_lt_of_eq i.isLt (congrArg (· - 1) hlen_k)
      have hi1 : s₀ k + i.val < (cycleSubpath C' hC'.ne_nil 0 (m - 2)).length - 1 := by
        rw [hPavoid_len]; omega
      have h1' : D.Adj ((cycleSubpath C' hC'.ne_nil 0 (m - 2))[s₀ k + i.val]'(by omega)) y := by
        have hEq := (hget_Pavoid (s₀ k + i.val) (by omega)).trans
          (hgap_get k i.val (by omega)).symm
        rwa [hEq]
      have h2' :
          D.Adj y ((cycleSubpath C' hC'.ne_nil 0 (m - 2))[s₀ k + i.val + 1]'(by omega)) := by
        have hEq : (cycleSubpath C' hC'.ne_nil 0 (m - 2))[s₀ k + i.val + 1]'(by omega) =
            (gap k)[i.val + 1]'(by omega) := by
          rw [hget_Pavoid (s₀ k + i.val + 1) (by omega), hgap_get k (i.val + 1) (by omega)]
          exact list_getElem_eq_of_eq _ _ (by omega)
        rwa [hEq]
      exact hnoins_Pavoid_y ⟨s₀ k + i.val, hi1⟩ ⟨h1', h2'⟩
    have hdeg_gap_y :
        ∀ k : Fin ts.length, D.degreeOn (gap k).toFinset y = (gap k).length + 1 := by
      have hle_all : ∀ k : Fin ts.length, D.degreeOn (gap k).toFinset y ≤ (gap k).length + 1 :=
        fun k ↦ degreeOn_directedPath_le_add_one
          (cycleSubpath_isDirectedPathFromTo hC' (s₀ k) (e₀ k)).1
          (fun h ↦ by
            have hb := hgap_bounds k
            obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem h
            have hlen_eq := cycleSubpath_length_of_le hC'.ne_nil hb.1 (by omega)
            have hi' : i < e₀ k - s₀ k + 1 := Nat.lt_of_lt_of_eq hi hlen_eq
            have hEq' : C'[s₀ k + i]'(by omega) = C'[m - 1]'(Nat.sub_lt hm_pos Nat.zero_lt_one) :=
              (hgap_get k i hi).symm.trans (hEq.trans hy_eq.symm)
            have := (List.Nodup.getElem_inj_iff hC'.nodup).mp hEq'
            omega)
          (hnoins_gap_y k)
      have hsum_eq : ∑ k : Fin ts.length, D.degreeOn (gap k).toFinset y =
          ∑ k : Fin ts.length, ((gap k).length + 1) := by
        have hN0 : D.degreeOn N y = 0 := degreeOn_eq_zero_of_not_adj D fun z hz ↦ by
          by_cases hyz : y = z
          · subst hyz; exact ⟨hloop y, hloop y⟩
          · exact hindep y hy z hz hyz
        rw [hgap_card_sum, ← hdegy', hC'_part, degreeOn_union_disjoint D hgap_disj_N y, hN0,
          zero_add, degreeOn_biUnion_pairwiseDisjoint D Finset.univ (fun k ↦ (gap k).toFinset)
            hgap_disj y]
      exact fun k ↦ ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle_all j)).mp hsum_eq)
        k (Finset.mem_univ k)
    have hw_C' : w ∈ C'.toFinset := List.mem_toFinset.mpr ((hmem w).mpr hwC)
    rw [hC'_part, Finset.mem_union, Finset.mem_biUnion] at hw_C'
    obtain ⟨k, _, hwk⟩ := hw_C'.resolve_left hwN
    rw [List.mem_toFinset] at hwk
    have hQ := cycleSubpath_isDirectedPathFromTo hC' (s₀ k) (e₀ k)
    have hb_k := hgap_bounds k
    have hQ_len_eq : (gap k).length = e₀ k - s₀ k + 1 :=
      cycleSubpath_length_of_le hC'.ne_nil hb_k.1 (by omega)
    have hxQ : x ∉ gap k := fun h ↦ hxC' (cycleSubpath_subset hC'.ne_nil _ _ x h)
    have hyQ : y ∉ gap k := fun h ↦ by
      obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem h
      have hi' : i < e₀ k - s₀ k + 1 := Nat.lt_of_lt_of_eq hi hQ_len_eq
      have hEq' : C'[s₀ k + i]'(by omega) = C'[m - 1]'(Nat.sub_lt hm_pos Nat.zero_lt_one) :=
        (hgap_get k i hi).symm.trans (hEq.trans hy_eq.symm)
      have := (List.Nodup.getElem_inj_iff hC'.nodup).mp hEq'
      omega
    have hadj_xQ : ∀ z ∈ gap k, D.Adj x z ∨ D.Adj z x := fun z hzQ ↦ by
      by_contra hnot; push Not at hnot
      have hzN : z ∈ N :=
        (hN z).mpr ⟨(hmem z).mp (cycleSubpath_subset hC'.ne_nil _ _ z hzQ), hnot⟩
      exact Finset.disjoint_left.mp hgap_disj_N hzN
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, List.mem_toFinset.mpr hzQ⟩)
    exact claim4_gap_agree hm4 hb_k.1 hb_k.2 hQ.1 hQ_len_eq (fun i hi ↦ hgap_get k i hi) hxQ hyQ
      hadj_xQ (not_insert_into_cycleSubpath hC' hmax' hxC' (s₀ k) (e₀ k)) (hdeg_gap_x k)
      (hnoins_gap_y k) (hdeg_gap_y k) hpart_i hpart_ii w hwk

end UnitIntervalClaims

end Papers.arxiv_1911_05998
