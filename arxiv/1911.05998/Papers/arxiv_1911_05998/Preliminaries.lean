module

public import PaperLib.Combinatorics.Digraph.GhouilaHouri
public import PaperLib.Combinatorics.Digraph.MeynielExt
public import Papers.arxiv_1911_05998.Notation

/-!
# Section 1 & Section 3 Preliminary Theorems and Lemmas (`arXiv:1911.05998`)

Preliminary theorems and insertion lemmas for Samvel Kh. Darbinyan, *Cycles of many lengths in
digraphs with Meyniel-like condition* (`arXiv:1911.05998`):

1. **Theorem A (Ghouila–Houri 1960)**:
   `ghouilaHouri_hamiltonCycle`.
2. **Theorem B (Meyniel 1973) and Corollary**:
   `meyniel_hamiltonCycle` (`M_1`) and `meyniel_hamiltonPath` (`M_{-1}`).
3. **Lemma 1 (Häggkvist–Thomassen 1976)**:
   `cycle_insertion_lemma1`.
4. **Lemma 2 (Bondy–Thomassen 1977)** and non-insertability degree bound:
   `path_insertion_lemma2`, `degreeOn_directedPath_le_add_one`.
5. **Lemma 3 (longest `(x_1, x_m)`-path attachment characterization)**:
   `longestPath_attachment`, proved following `main.tex` (`lines 205–217`).

## Main declarations

- `Papers.arxiv_1911_05998.ghouilaHouri_hamiltonCycle`
- `Papers.arxiv_1911_05998.meyniel_hamiltonCycle`,
  `Papers.arxiv_1911_05998.meyniel_hamiltonPath`
- `Papers.arxiv_1911_05998.cycle_insertion_lemma1`,
  `Papers.arxiv_1911_05998.path_insertion_lemma2`,
  `Papers.arxiv_1911_05998.degreeOn_directedPath_le_add_one`
- `Papers.arxiv_1911_05998.longestPath_attachment`

## Source correspondence

- `main.tex` (`arXiv:1911.05998`):
  - Section 1 (`lines 68–84`): `ghouilaHouri_hamiltonCycle` (Theorem A),
    `meyniel_hamiltonCycle` (Theorem B), `meyniel_hamiltonPath` (Corollary).
  - Section 3 (`lines 186–217`): `cycle_insertion_lemma1` (Lemma 1),
    `path_insertion_lemma2` (Lemma 2), `longestPath_attachment` (Lemma 3).
-/

@[expose] public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation

section Prelims

variable {V : Type*}

/-- **Theorem A** (Ghouila–Houri 1960): Every strongly connected loopless digraph `D` of order
`p ≥ 2` with `d(x) ≥ p` for all vertices `x` is Hamiltonian. -/
theorem ghouilaHouri_hamiltonCycle [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    (hcard : 2 ≤ Fintype.card V) (hstrong : D.IsStronglyConnected)
    (hdeg : ∀ x : V, Fintype.card V ≤ D.totalDegree x) :
    D.HasDirectedHamiltonCycle :=
  hasDirectedHamiltonCycle_of_isStronglyConnected_totalDegree hloop hcard hstrong hdeg

/-- **Theorem B** (Meyniel 1973): Every strongly connected loopless digraph `D` of order `p ≥ 2`
satisfying condition `M_1` is Hamiltonian. -/
theorem meyniel_hamiltonCycle [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    (hcard : 2 ≤ Fintype.card V) (hstrong : D.IsStronglyConnected)
    (hmey : D.HasMeynielCondition 1) :
    D.HasDirectedHamiltonCycle :=
  hasDirectedHamiltonCycle_of_isStronglyConnected_hasMeynielCondition hloop hcard hstrong hmey

/-- **Corollary of Theorem B**: Every loopless digraph `D` of order `p ≥ 2` satisfying
`d(x) + d(y) ≥ 2p - 3` (condition `M_{-1}`) for every pair of distinct non-adjacent vertices `x, y`
contains a directed Hamilton path. -/
theorem meyniel_hamiltonPath [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    (hcard : 2 ≤ Fintype.card V) (hmey : D.HasMeynielCondition (-1)) :
    D.HasDirectedHamiltonPath :=
  hasDirectedHamiltonPath_of_hasMeynielCondition hloop hcard hmey

/-- **Lemma 1** (Häggkvist–Thomassen 1976): If a finite loopless digraph `D` of order `p ≥ 3`
contains a cycle `C_m` of length `m ∈ [2, p - 1]` and a vertex `x ∉ V(C_m)` has
`d(x, V(C_m)) ≥ m + 1`, then for every `k ∈ [2, m + 1]`, `D` contains a cycle `C_k` including
`x`. -/
theorem cycle_insertion_lemma1 [DecidableEq V] {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {x : V} (hxC : x ∉ C)
    (hdeg : C.length + 1 ≤ D.degreeOn C.toFinset x) {k : ℕ} (hk2 : 2 ≤ k)
    (hkm : k ≤ C.length + 1) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = k ∧ x ∈ C' :=
  exists_isDirectedCycle_length_mem_of_degreeOn hC hxC hdeg hk2 hkm

/-- **Lemma 2** (Bondy–Thomassen 1977): If a path `P = x_1 ... x_m` (`m ≥ 2`) avoids vertex `x`
and `d(x, V(P))` satisfies any of (i) `≥ m + 2`, (ii) `≥ m + 1` with `xx_1 ∉ E` or `x_m x ∉ E`,
or (iii) `≥ m` with `xx_1 ∉ E` and `x_m x ∉ E`, then `x` can be inserted into `P`. -/
theorem path_insertion_lemma2 [DecidableEq V] {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) (h2 : 2 ≤ P.length) {x : V} (hxP : x ∉ P)
    (hdeg : P.length + 2 ≤ D.degreeOn P.toFinset x ∨
      (P.length + 1 ≤ D.degreeOn P.toFinset x ∧
        (¬ D.Adj x (P.head hP.ne_nil) ∨ ¬ D.Adj (P.getLast hP.ne_nil) x)) ∨
      (P.length ≤ D.degreeOn P.toFinset x ∧
        ¬ D.Adj x (P.head hP.ne_nil) ∧ ¬ D.Adj (P.getLast hP.ne_nil) x)) :
    ∃ i : Fin (P.length - 1),
      D.Adj (P[i.val]'(by omega)) x ∧ D.Adj x (P[i.val + 1]'(by omega)) :=
  exists_insert_into_directedPath_of_degreeOn hP h2 hxP hdeg

private lemma deg_split_at_missing_vertex [DecidableEq V] {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < P.length) {x : V}
    (hnadj1 : ¬ D.Adj x (P[k]'(by omega))) (hnadj2 : ¬ D.Adj (P[k]'(by omega)) x) :
    D.degreeOn (P.take k).toFinset x + D.degreeOn (P.drop (k + 1)).toFinset x =
      D.degreeOn P.toFinset x := by
  have hdisj : Disjoint (P.take k).toFinset (P.drop (k + 1)).toFinset := by
    rw [Finset.disjoint_left]; intro w hw1 hw2; rw [List.mem_toFinset] at hw1 hw2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw1
    obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hw2
    simp only [List.length_take, List.length_drop, List.getElem_take,
      List.getElem_drop] at hi hj hEq
    have := (List.Nodup.getElem_inj_iff hP.nodup).mp
      (hEq.symm : P[i]'(by omega) = P[k + 1 + j]'(by omega))
    omega
  rw [← degreeOn_union_disjoint D hdisj x]
  have hsub : P.toFinset = insert (P[k]'(by omega))
      ((P.take k).toFinset ∪ (P.drop (k + 1)).toFinset) := by
    ext w; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hw; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · refine .inr (.inl ?_)
        have hidx : j < (P.take k).length := by simp [List.length_take]; omega
        exact (List.getElem_take (i := j) (h := hidx)).symm ▸ List.getElem_mem hidx
      · exact .inl rfl
      · refine .inr (.inr ?_)
        have hidx : j - (k + 1) < (P.drop (k + 1)).length := by simp [List.length_drop]; omega
        have hget : (P.drop (k + 1))[j - (k + 1)]'hidx = P[j]'hj := by
          simp [List.getElem_drop]; congr 1; omega
        exact hget ▸ List.getElem_mem hidx
    · rintro (rfl | hw | hw)
      exacts [List.getElem_mem _, List.mem_of_mem_take hw, List.mem_of_mem_drop hw]
  rw [hsub]
  have hnotmem : P[k]'(by omega) ∉ (P.take k).toFinset ∪ (P.drop (k + 1)).toFinset := by
    intro h; rcases Finset.mem_union.mp h with hw | hw <;> rw [List.mem_toFinset] at hw
    · obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hw
      simp only [List.length_take, List.getElem_take] at hi hEq
      have := (List.Nodup.getElem_inj_iff hP.nodup).mp
        (hEq : P[i]'(by omega) = P[k]'(by omega)); omega
    · obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hw
      simp only [List.length_drop, List.getElem_drop] at hj hEq
      have := (List.Nodup.getElem_inj_iff hP.nodup).mp
        (hEq : P[k + 1 + j]'(by omega) = P[k]'(by omega)); omega
  rw [Finset.insert_eq, degreeOn_union_disjoint D (Finset.disjoint_singleton_left.mpr hnotmem),
    (degreeOn_singleton_eq_zero_iff D).mpr ⟨hnadj1, hnadj2⟩, zero_add]

/-- Degree bound for a non-insertable vertex `x ∉ P` into a nonempty directed path `P`:
`D.degreeOn P.toFinset x ≤ P.length + 1`. -/
theorem degreeOn_directedPath_le_add_one [DecidableEq V] {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) {x : V} (hxP : x ∉ P)
    (hnoins : ∀ i : Fin (P.length - 1),
      ¬ (D.Adj (P[i.val]'(by omega)) x ∧ D.Adj x (P[i.val + 1]'(by omega)))) :
    D.degreeOn P.toFinset x ≤ P.length + 1 := by
  by_cases h1 : P.length = 1
  · have := D.degreeOn_le_two_mul_card P.toFinset x
    rw [List.toFinset_card_of_nodup hP.nodup] at this; omega
  · have h2 : 2 ≤ P.length := by have := hP.length_pos; omega
    by_contra hgt
    obtain ⟨i, hi1, hi2⟩ := path_insertion_lemma2 hP h2 hxP (.inl (by omega))
    exact hnoins i ⟨hi1, hi2⟩

private lemma exists_directedPathFromTo_of_reflTransGen {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : ∃ P : List V, D.IsDirectedPathFromTo P u v := by
  classical
  have hsplit : ∀ {L : List V} {y : V}, y ∈ L → ∃ A B : List V, L = A ++ y :: B := by
    intro L y hyL
    induction L with
    | nil => simp at hyL
    | cons a t ihL =>
      by_cases haw : a = y
      · exact haw ▸ ⟨[], t, rfl⟩
      · obtain ⟨A, B, hEq⟩ := ihL ((List.mem_cons.mp hyL).resolve_left (Ne.symm haw))
        exact ⟨a :: A, B, by rw [hEq]; rfl⟩
  induction h with
  | refl => exact ⟨[u], ⟨isDirectedPath_singleton D u, rfl, rfl⟩⟩
  | @tail x y _ hxy ih =>
    obtain ⟨P, hP⟩ := ih
    if hy : y ∈ P then
      obtain ⟨A, B, hEq⟩ := hsplit hy
      have hsub : List.Sublist (A ++ [y]) P := by
        rw [hEq]; exact (List.Sublist.refl A).append (List.Sublist.cons_cons y (List.nil_sublist B))
      have hpref : A ++ [y] <+: P := ⟨B, by rw [hEq]; simp [List.append_assoc]⟩
      have hhead : (A ++ [y]).head? = some u := by
        cases A <;> { have hh := hP.2.1; rw [hEq] at hh; simpa using hh }
      exact ⟨A ++ [y], ⟨⟨by simp, hP.1.nodup.sublist hsub, hP.1.isChain.prefix hpref⟩,
        hhead, List.getLast?_concat⟩⟩
    else
      have hyx : x ≠ y := fun hEq ↦ hy (hEq ▸ List.mem_of_getLast? hP.2.2)
      have hpair : D.IsDirectedPathFromTo [x, y] x y :=
        ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [hyx], List.nodup_singleton _⟩,
          List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton _⟩⟩, rfl, rfl⟩
      exact ⟨P ++ [y], hP.append_tail hpair (by simp [hy])⟩

private lemma insert_path_between_take_drop {D : Digraph V} {P R : List V} {x₁ xₘ y₀ y₁ : V}
    (hP : D.IsDirectedPathFromTo P x₁ xₘ) (hR : D.IsDirectedPathFromTo R y₀ y₁)
    (hRA : ∀ w ∈ R, w ∉ P) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < P.length)
    (hleft : D.Adj (P[k₁ - 1]'(by omega)) y₀) (hright : D.Adj y₁ (P[k₂]'(by omega))) :
    D.IsDirectedPathFromTo (P.take k₁ ++ R ++ P.drop k₂) x₁ xₘ := by
  let A := P.take k₁
  let B := P.drop k₂
  have hAne : A ≠ [] := List.ne_nil_of_length_pos (by simp [A]; omega)
  have hBne : B ≠ [] := List.ne_nil_of_length_pos (by simp [B]; omega)
  have hPnd : P.Nodup := hP.1.nodup
  have hA_sub : A <+: P := List.take_prefix k₁ P
  have hB_suf : B <:+ P := List.drop_suffix k₂ P
  have hAB_disj : List.Disjoint A B := fun w hwA hwB ↦ by
    obtain ⟨i, hi, hEq1⟩ := List.getElem_of_mem hwA
    obtain ⟨j, hj, hEq2⟩ := List.getElem_of_mem hwB
    simp only [A, List.length_take, List.getElem_take] at hi hEq1
    simp only [B, List.length_drop, List.getElem_drop] at hj hEq2
    have := (List.Nodup.getElem_inj_iff hPnd).mp
      (hEq1.trans hEq2.symm : P[i]'(by omega) = P[k₂ + j]'(by omega))
    omega
  have hA : D.IsDirectedPathFromTo A x₁ (P[k₁ - 1]'(by omega)) := by
    refine ⟨hP.1.take hk₁, ?_, ?_⟩
    · rw [List.head?_eq_some_head hAne, List.head_eq_getElem_zero]
      have h0 : A[0]'(List.length_pos_iff.mpr hAne) = P[0]'hP.1.length_pos := by simp [A]
      rw [h0, ← List.head_eq_getElem_zero (hl := hP.1.ne_nil),
        ← List.head?_eq_some_head hP.1.ne_nil]
      exact hP.2.1
    · rw [List.getLast?_eq_some_getLast hAne, List.getLast_eq_getElem]
      have hAlen : A.length = k₁ := by simp [A]; omega
      have h1 : A[A.length - 1]'(by omega) = P[k₁ - 1]'(by omega) := by
        simp only [A, List.getElem_take, hAlen]
      rw [h1]
  have hB : D.IsDirectedPathFromTo B (P[k₂]'(by omega)) xₘ := by
    refine ⟨hP.1.drop hk₂, ?_, ?_⟩
    · rw [List.head?_eq_some_head hBne, List.head_eq_getElem_zero]
      have h0 : B[0]'(List.length_pos_iff.mpr hBne) = P[k₂]'(by omega) := by simp [B]
      rw [h0]
    · rw [List.getLast?_eq_some_getLast hBne, List.getLast_eq_getElem]
      have hBlen : B.length = P.length - k₂ := by simp [B]
      have h1 : B[B.length - 1]'(by omega) = P[P.length - 1]'(by omega) := by
        simp only [B, List.getElem_drop, hBlen]; congr 1; omega
      rw [h1, ← List.getLast_eq_getElem (h := hP.1.ne_nil),
        ← List.getLast?_eq_some_getLast hP.1.ne_nil]
      exact hP.2.2
  have hAR_nd : (A ++ R).Nodup := List.nodup_append.mpr
    ⟨hA.1.nodup, hR.1.nodup, fun _ hwA z hwR hEq ↦ hRA z hwR (hEq ▸ hA_sub.subset hwA)⟩
  have hAR_ch : (A ++ R).IsChain D.Adj := by
    rw [List.isChain_append]
    refine ⟨hA.1.isChain, hR.1.isChain, fun u hu v hv ↦ ?_⟩
    have hu' : P[k₁ - 1]'(by omega) = u := by simpa [hA.2.2] using hu
    have hv' : y₀ = v := by simpa [hR.2.1] using hv
    rw [← hu', ← hv']; exact hleft
  have hAR : D.IsDirectedPathFromTo (A ++ R) x₁ y₁ :=
    ⟨⟨List.append_ne_nil_of_left_ne_nil hAne R, hAR_nd, hAR_ch⟩,
      by rw [List.head?_append_of_ne_nil _ hAne]; exact hA.2.1,
      by rw [List.getLast?_append_of_ne_nil _ hR.1.ne_nil]; exact hR.2.2⟩
  have hARB_nd : ((A ++ R) ++ B).Nodup := List.nodup_append.mpr ⟨hAR_nd, hB.1.nodup,
    fun w hwAR z hwB hEq ↦ by
      rcases List.mem_append.mp hwAR with hwA | hwR
      · exact hAB_disj hwA (hEq ▸ hwB)
      · exact hRA w hwR (hEq ▸ hB_suf.subset hwB)⟩
  have hARB_ch : ((A ++ R) ++ B).IsChain D.Adj := by
    rw [List.isChain_append]
    refine ⟨hAR_ch, hB.1.isChain, fun u hu v hv ↦ ?_⟩
    have hu' : y₁ = u := by simpa [hAR.2.2] using hu
    have hv' : P[k₂]'(by omega) = v := by simpa [hB.2.1] using hv
    rw [← hu', ← hv']; exact hright
  exact ⟨⟨List.append_ne_nil_of_right_ne_nil _ hBne, hARB_nd, hARB_ch⟩,
    by rw [List.head?_append_of_ne_nil _ hAR.1.ne_nil]; exact hAR.2.1,
    by rw [List.getLast?_append_of_ne_nil _ hBne]; exact hB.2.2⟩

/-- **Lemma 3** (`main.tex` lines 205–217): Suppose `P = x_1 ... x_m` (`m ∈ [2, p - 2]`) is a
longest `(x_1, x_m)`-path in `D`, `D⟨V \ V(P)⟩` is strongly connected, and `d(x, V(P)) = m + 1`
for every `x ∈ V \ V(P)`. Then there exists `l ∈ [0, m - 1]` (corresponding to 1-based
`l ∈ [1, m]`) such that for every `x ∈ V \ V(P)`,
`O(x, V(P)) = {x_0, ..., x_l}` and `I(x, V(P)) = {x_l, ..., x_{m-1}}`. -/
theorem longestPath_attachment [Fintype V] [DecidableEq V] {D : Digraph V} {P : List V}
    {x₁ xₘ : V} (hP : D.IsDirectedPathFromTo P x₁ xₘ) (hP2 : 2 ≤ P.length)
    (hPm : P.length ≤ Fintype.card V - 2)
    (hmax : ∀ Q : List V, D.IsDirectedPathFromTo Q x₁ xₘ → Q.length ≤ P.length)
    (hstrongA : (D.induce {v : V | v ∉ P}).IsStronglyConnected)
    (hdeg : ∀ x : V, x ∉ P → D.degreeOn P.toFinset x = P.length + 1) :
    ∃ l : Fin P.length, ∀ x : V, x ∉ P →
      (∀ i : Fin P.length, D.Adj x P[i.val] ↔ i.val ≤ l.val) ∧
      (∀ i : Fin P.length, D.Adj P[i.val] x ↔ l.val ≤ i.val) := by
  classical
  have hPne := hP.1.ne_nil
  have hP0 : P[0]'(by omega) = x₁ := by
    simpa [List.head?_eq_some_head hPne, List.head_eq_getElem_zero] using hP.2.1
  have hPlast : P[P.length - 1]'(by omega) = xₘ := by
    simpa [List.getLast?_eq_some_getLast hPne, List.getLast_eq_getElem] using hP.2.2
  have hnoins : ∀ x : V, x ∉ P → ∀ i : Fin (P.length - 1),
      ¬ (D.Adj (P[i.val]'(by omega)) x ∧ D.Adj x (P[i.val + 1]'(by omega))) := by
    intro x hxP i ⟨h1, h2⟩
    obtain ⟨Q, hQ, hQlen, _⟩ := insert_into_directedPathFromTo hP hxP i h1 h2
    exact absurd (hmax Q hQ) (by omega)
  have hends : ∀ x : V, x ∉ P → D.Adj x x₁ ∧ D.Adj xₘ x := by
    intro x hxP; have hdx := hdeg x hxP
    have hhead : P.head hPne = x₁ := by simpa [List.head?_eq_some_head hPne] using hP.2.1
    have hlast : P.getLast hPne = xₘ := by simpa [List.getLast?_eq_some_getLast hPne] using hP.2.2
    refine ⟨?_, ?_⟩
    · by_contra hn
      obtain ⟨i, hi1, hi2⟩ :=
        path_insertion_lemma2 hP.1 hP2 hxP (.inr (.inl ⟨by omega, .inl (hhead ▸ hn)⟩))
      exact hnoins x hxP i ⟨hi1, hi2⟩
    · by_contra hn
      obtain ⟨i, hi1, hi2⟩ :=
        path_insertion_lemma2 hP.1 hP2 hxP (.inr (.inl ⟨by omega, .inr (hlast ▸ hn)⟩))
      exact hnoins x hxP i ⟨hi1, hi2⟩
  have hadj_all : ∀ x : V, x ∉ P → ∀ k : Fin P.length, D.Adj x P[k.val] ∨ D.Adj P[k.val] x := by
    intro x hxP k; by_contra hk_not; push Not at hk_not
    have hk0 : k.val ≠ 0 := fun h0 ↦ hk_not.1 (by
      have hP0' : P[k.val] = x₁ := by simpa [h0] using hP0
      exact hP0'.symm ▸ (hends x hxP).1)
    have hkm : k.val ≠ P.length - 1 := fun hm ↦ hk_not.2 (by
      have hPl' : P[k.val] = xₘ := by simpa [hm] using hPlast
      exact hPl'.symm ▸ (hends x hxP).2)
    have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk0
    have hk2 : k.val + 1 < P.length := by omega
    have hstep_missing : ∀ z : V, z ∉ P → ¬ D.Adj z P[k.val] → ¬ D.Adj P[k.val] z →
        D.Adj (P[k.val - 1]'(by omega)) z ∧ D.Adj z (P[k.val + 1]'(by omega)) := by
      intro z hzP hzk1 hzk2
      let P₁ := P.take k.val; let P₂ := P.drop (k.val + 1)
      have hP₁ : D.IsDirectedPath P₁ := hP.1.take hk1
      have hP₂ : D.IsDirectedPath P₂ := hP.1.drop hk2
      have hP₁_len : P₁.length = k.val := by simp [P₁]
      have hP₂_len : P₂.length = P.length - (k.val + 1) := by simp [P₂]
      have hzP₁ : z ∉ P₁ := fun h ↦ hzP (List.mem_of_mem_take h)
      have hzP₂ : z ∉ P₂ := fun h ↦ hzP (List.mem_of_mem_drop h)
      have hnoins₁ : ∀ i : Fin (P₁.length - 1),
          ¬ (D.Adj (P₁[i.val]'(by omega)) z ∧ D.Adj z (P₁[i.val + 1]'(by omega))) := by
        intro i ⟨h1, h2⟩
        have h1' : D.Adj (P[i.val]'(by omega)) z := by simpa [P₁, List.getElem_take] using h1
        have h2' : D.Adj z (P[i.val + 1]'(by omega)) := by simpa [P₁, List.getElem_take] using h2
        exact hnoins z hzP ⟨i.val, by omega⟩ ⟨h1', h2'⟩
      have hnoins₂ : ∀ i : Fin (P₂.length - 1),
          ¬ (D.Adj (P₂[i.val]'(by omega)) z ∧ D.Adj z (P₂[i.val + 1]'(by omega))) := by
        intro i ⟨h1, h2⟩
        have h1' : D.Adj (P[k.val + 1 + i.val]'(by omega)) z := by
          simpa [P₂, List.getElem_drop, Nat.add_assoc] using h1
        have h2' : D.Adj z (P[(k.val + 1 + i.val) + 1]'(by omega)) := by
          simpa [P₂, List.getElem_drop, Nat.add_assoc] using h2
        exact hnoins z hzP ⟨k.val + 1 + i.val, by omega⟩ ⟨h1', h2'⟩
      have hsplit := deg_split_at_missing_vertex hP.1 hk1 hk2 hzk1 hzk2
      have hd1 := degreeOn_directedPath_le_add_one hP₁ hzP₁ hnoins₁
      have hd2 := degreeOn_directedPath_le_add_one hP₂ hzP₂ hnoins₂
      have hdz := hdeg z hzP
      change D.degreeOn P₁.toFinset z + D.degreeOn P₂.toFinset z = D.degreeOn P.toFinset z
        at hsplit
      have hd1_eq : D.degreeOn P₁.toFinset z = P₁.length + 1 := by omega
      have hd2_eq : D.degreeOn P₂.toFinset z = P₂.length + 1 := by omega
      refine ⟨?_, ?_⟩
      · by_cases hk1_eq : k.val = 1
        · have hP₁head : P₁ = [P[0]'(by omega)] := by
            dsimp [P₁]; rw [hk1_eq, List.take_one, List.head?_eq_some_head hPne,
              List.head_eq_getElem_zero]; rfl
          have hP₁fin : P₁.toFinset = {x₁} := by rw [hP₁head, ← hP0]; simp
          have hdeg0 : D.degreeOn {x₁} z = 2 := by simpa [hP₁fin, hP₁_len, hk1_eq] using hd1_eq
          have hadj := (adj_both_of_degreeOn_eq_two_mul_card (by simpa using hdeg0)
            (Finset.mem_singleton_self x₁)).2
          simpa [hk1_eq, hP0] using hadj
        · have hP₁2 : 2 ≤ P₁.length := by omega
          by_contra hnot
          have hlast1 : P₁.getLast hP₁.ne_nil = P[k.val - 1]'(by omega) := by
            rw [List.getLast_eq_getElem]; simp [P₁, hP₁_len]
          obtain ⟨i, hi1, hi2⟩ := path_insertion_lemma2 hP₁ hP₁2 hzP₁
            (.inr (.inl ⟨by omega, .inr (hlast1 ▸ hnot)⟩))
          exact hnoins₁ i ⟨hi1, hi2⟩
      · by_cases hk2_eq : k.val + 2 = P.length
        · have hP₂sub : P₂ = [P[k.val + 1]'(by omega)] := by
            dsimp [P₂]; rw [List.drop_eq_getElem_cons (by omega)]
            simp [List.drop_of_length_le (by omega : P.length ≤ k.val + 2)]
          have hP₂fin : P₂.toFinset = {P[k.val + 1]'(by omega)} := by rw [hP₂sub]; simp
          have hdeg0 : D.degreeOn {P[k.val + 1]'(by omega)} z = 2 := by
            have hd2' := hd2_eq
            rw [hP₂_len, show P.length - (k.val + 1) + 1 = 2 by omega] at hd2'
            simpa [hP₂fin] using hd2'
          exact (adj_both_of_degreeOn_eq_two_mul_card (by simpa using hdeg0)
            (Finset.mem_singleton_self _)).1
        · have hP₂2 : 2 ≤ P₂.length := by omega
          by_contra hnot
          have hhead2 : P₂.head hP₂.ne_nil = P[k.val + 1]'(by omega) := by
            rw [List.head_eq_getElem_zero]; simp [P₂]
          obtain ⟨i, hi1, hi2⟩ := path_insertion_lemma2 hP₂ hP₂2 hzP₂
            (.inr (.inl ⟨by omega, .inl (hhead2 ▸ hnot)⟩))
          exact hnoins₂ i ⟨hi1, hi2⟩
    have hx_lr := hstep_missing x hxP hk_not.1 hk_not.2
    have hnot_adj_allA : ∀ y : V, y ∉ P → ¬ D.Adj y P[k.val] ∧ ¬ D.Adj P[k.val] y := by
      intro y hyP; refine ⟨fun hyk ↦ ?_, fun hky ↦ ?_⟩
      · obtain ⟨R_sub, hR_sub⟩ := exists_directedPathFromTo_of_reflTransGen
          (hstrongA ⟨x, hxP⟩ ⟨y, hyP⟩)
        let R := R_sub.map Subtype.val
        have hR : D.IsDirectedPathFromTo R x y := hR_sub.map_subtypeVal
        have hRA : ∀ w ∈ R, w ∉ P := fun w hw ↦ by
          rw [List.mem_map] at hw; obtain ⟨⟨w', hw'⟩, _, rfl⟩ := hw; exact hw'
        have hQ := insert_path_between_take_drop hP hR hRA hk1 le_rfl k.isLt hx_lr.1 hyk
        have hRpos := hR.1.length_pos
        have hQlen : P.length < (P.take k.val ++ R ++ P.drop k.val).length := by
          simp [List.length_take, List.length_drop]; omega
        exact absurd (hmax _ hQ) (by omega)
      · obtain ⟨R_sub, hR_sub⟩ := exists_directedPathFromTo_of_reflTransGen
          (hstrongA ⟨y, hyP⟩ ⟨x, hxP⟩)
        let R := R_sub.map Subtype.val
        have hR : D.IsDirectedPathFromTo R y x := hR_sub.map_subtypeVal
        have hRA : ∀ w ∈ R, w ∉ P := fun w hw ↦ by
          rw [List.mem_map] at hw; obtain ⟨⟨w', hw'⟩, _, rfl⟩ := hw; exact hw'
        have hQ := insert_path_between_take_drop hP hR hRA (k₁ := k.val + 1) (k₂ := k.val + 1)
          (by omega) le_rfl hk2 hky hx_lr.2
        have hRpos := hR.1.length_pos
        have hQlen : P.length < (P.take (k.val + 1) ++ R ++ P.drop (k.val + 1)).length := by
          simp [List.length_take, List.length_drop]; omega
        exact absurd (hmax _ hQ) (by omega)
    have hA_card : 2 ≤ #(Finset.univ \ P.toFinset) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        List.toFinset_card_of_nodup hP.1.nodup]
      omega
    obtain ⟨z, hzU, hzx⟩ : ∃ z ∈ Finset.univ \ P.toFinset, z ≠ x := by
      have hxU : x ∈ Finset.univ \ P.toFinset :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hxP (List.mem_toFinset.mp h)⟩
      have hpos : 0 < #((Finset.univ \ P.toFinset).erase x) := by
        rw [Finset.card_erase_of_mem hxU]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      exact ⟨z, (Finset.mem_erase.mp hz).2, (Finset.mem_erase.mp hz).1⟩
    have hzP : z ∉ P := fun h ↦ (Finset.mem_sdiff.mp hzU).2 (by simpa using List.mem_toFinset.mpr h)
    have hnz := hnot_adj_allA z hzP; have hz_lr := hstep_missing z hzP hnz.1 hnz.2
    obtain ⟨R_sub, hR_sub⟩ := exists_directedPathFromTo_of_reflTransGen
      (hstrongA ⟨x, hxP⟩ ⟨z, hzP⟩)
    let R := R_sub.map Subtype.val
    have hR : D.IsDirectedPathFromTo R x z := hR_sub.map_subtypeVal
    have hRA : ∀ w ∈ R, w ∉ P := fun w hw ↦ by
      rw [List.mem_map] at hw; obtain ⟨⟨w', hw'⟩, _, rfl⟩ := hw; exact hw'
    have hQ := insert_path_between_take_drop hP hR hRA hk1 (by omega) hk2 hx_lr.1 hz_lr.2
    have hR2 : 2 ≤ R.length := by
      have hxR : x ∈ R.toFinset := List.mem_toFinset.mpr (List.mem_of_head? hR.2.1)
      have hzR : z ∈ R.toFinset := List.mem_toFinset.mpr (List.mem_of_getLast? hR.2.2)
      have hc := Finset.card_le_card
        (Finset.insert_subset hxR (Finset.singleton_subset_iff.mpr hzR))
      rw [Finset.card_pair hzx.symm, List.toFinset_card_of_nodup hR.1.nodup] at hc
      exact hc
    have hQlen : P.length < (P.take k.val ++ R ++ P.drop (k.val + 1)).length := by
      simp [List.length_take, List.length_drop]; omega
    exact absurd (hmax _ hQ) (by omega)
  have hmono_out : ∀ x : V, x ∉ P → ∀ {i j : Fin P.length}, j.val ≤ i.val →
      D.Adj x P[i.val] → D.Adj x P[j.val] := by
    intro x hxP i j hji hxi; by_contra hnxj
    let S : Finset (Fin P.length) := Finset.univ.filter fun t ↦
      j.val ≤ t.val ∧ t.val ≤ i.val ∧ ¬ D.Adj x P[t.val]
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hji, hnxj⟩
    obtain ⟨t, htS, htmax⟩ := S.exists_max_image (fun t ↦ t.val) ⟨j, hjS⟩
    obtain ⟨_, hti, hnxt⟩ := (Finset.mem_filter.mp htS).2
    have hlt_i : t.val < i.val := lt_of_le_of_ne hti fun hEq ↦ hnxt (by simpa [hEq] using hxi)
    have ht1_lt : t.val + 1 < P.length := by omega
    have hxt1 : D.Adj x P[t.val + 1] := by
      by_contra hnx
      have ht1S : (⟨t.val + 1, ht1_lt⟩ : Fin P.length) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hnx⟩
      have := htmax _ ht1S; dsimp at this; omega
    exact hnoins x hxP ⟨t.val, by omega⟩ ⟨(hadj_all x hxP t).resolve_left hnxt, hxt1⟩
  have hmono_in : ∀ x : V, x ∉ P → ∀ {i j : Fin P.length}, i.val ≤ j.val →
      D.Adj P[i.val] x → D.Adj P[j.val] x := by
    intro x hxP i j hij hix; by_contra hnjx
    let S : Finset (Fin P.length) := Finset.univ.filter fun t ↦
      i.val ≤ t.val ∧ t.val ≤ j.val ∧ ¬ D.Adj P[t.val] x
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, le_rfl, hnjx⟩
    obtain ⟨t, htS, htmin⟩ := S.exists_min_image (fun t ↦ t.val) ⟨j, hjS⟩
    obtain ⟨hit, _, hntx⟩ := (Finset.mem_filter.mp htS).2
    have hlt_i : i.val < t.val := lt_of_le_of_ne hit fun hEq ↦ hntx (by simpa [← hEq] using hix)
    have hxt : D.Adj x P[t.val] := (hadj_all x hxP t).resolve_right hntx
    have ht1x : D.Adj (P[t.val - 1]'(by omega)) x := by
      by_contra hn
      have ht1S : (⟨t.val - 1, by omega⟩ : Fin P.length) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hn⟩
      have := htmin _ ht1S; dsimp at this; omega
    have hxt' : D.Adj x (P[(⟨t.val - 1, by omega⟩ : Fin (P.length - 1)).val + 1]'(by omega)) := by
      convert hxt using 2; simp only [Nat.sub_add_cancel (by omega : 1 ≤ t.val)]
    exact hnoins x hxP ⟨t.val - 1, by omega⟩ ⟨ht1x, hxt'⟩
  have h_each : ∀ x : V, x ∉ P → ∃ l : Fin P.length,
      (∀ i : Fin P.length, D.Adj x P[i.val] ↔ i.val ≤ l.val) ∧
      (∀ i : Fin P.length, D.Adj P[i.val] x ↔ l.val ≤ i.val) := by
    intro x hxP
    let Out : Finset (Fin P.length) := Finset.univ.filter fun i ↦ D.Adj x P[i.val]
    have h0Out : (⟨0, hP.1.length_pos⟩ : Fin P.length) ∈ Out :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0.symm ▸ (hends x hxP).1⟩
    obtain ⟨l, hlOut, hlmax⟩ := Out.exists_max_image (fun i ↦ i.val) ⟨⟨0, hP.1.length_pos⟩, h0Out⟩
    have hxl : D.Adj x P[l.val] := (Finset.mem_filter.mp hlOut).2
    have hOut_iff : ∀ i : Fin P.length, D.Adj x P[i.val] ↔ i.val ≤ l.val := fun i ↦
      ⟨fun hi ↦ hlmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
       fun hle ↦ hmono_out x hxP hle hxl⟩
    have hdeg_split : D.degreeOn P.toFinset x =
        ∑ i : Fin P.length, ((if D.Adj x P[i.val] then 1 else 0) +
          (if D.Adj P[i.val] x then 1 else 0)) := by
      rw [degreeOn_eq_sum D P.toFinset x]; symm
      refine Finset.sum_bij (fun i _ ↦ P[i.val])
        (fun i _ ↦ List.mem_toFinset.mpr (List.getElem_mem i.isLt))
        (fun _ _ _ _ hEq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hP.1.nodup).mp hEq))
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
      rw [Finset.sum_add_distrib] at hdeg_split; have hdx := hdeg x hxP; omega
    have h_not_in_lt : ∀ i : Fin P.length, i.val < l.val → ¬ D.Adj P[i.val] x := by
      intro i hlt hix
      have hsub : Finset.univ.filter (fun j : Fin P.length ↦ i.val ≤ j.val) ⊆
          Finset.univ.filter (fun j : Fin P.length ↦ D.Adj P[j.val] x) := fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono_in x hxP (Finset.mem_filter.mp hj).2 hix⟩
      have hcard_le := Finset.card_le_card hsub
      have hc1 : #{j : Fin P.length | D.Adj P[j.val] x} = P.length - l.val := by
        rw [Finset.card_filter]; exact hsum_in
      have hc2 : #{j : Fin P.length | i.val ≤ j.val} = P.length - i.val := by
        rw [← Finset.card_range (P.length - i.val)]
        refine Finset.card_bij (fun j _ ↦ j.val - i.val)
          (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
          (fun a ha b hb hEq ↦ by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega))
          fun k hk ↦ ⟨⟨i.val + k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      omega
    have hlx : D.Adj P[l.val] x := by
      by_contra hnlx
      have hsub : Finset.univ.filter (fun j : Fin P.length ↦ D.Adj P[j.val] x) ⊆
          Finset.univ.filter (fun j : Fin P.length ↦ l.val + 1 ≤ j.val) := fun j hj ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hjx := (Finset.mem_filter.mp hj).2
        by_contra hle
        rcases Nat.lt_or_eq_of_le (by omega : j.val ≤ l.val) with hlt | hEq
        · exact h_not_in_lt j hlt hjx
        · exact hnlx (Fin.ext hEq ▸ hjx)
      have hcard_le := Finset.card_le_card hsub
      have hc1 : #{j : Fin P.length | D.Adj P[j.val] x} = P.length - l.val := by
        rw [Finset.card_filter]; exact hsum_in
      have hc2 : #{j : Fin P.length | l.val + 1 ≤ j.val} = P.length - (l.val + 1) := by
        rw [← Finset.card_range (P.length - (l.val + 1))]
        refine Finset.card_bij (fun j _ ↦ j.val - (l.val + 1))
          (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
          (fun a ha b hb hEq ↦ by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega))
          fun k hk ↦ ⟨⟨l.val + 1 + k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      omega
    refine ⟨l, hOut_iff, fun i ↦ ⟨fun hix ↦ ?_, fun hle ↦ hmono_in x hxP hle hlx⟩⟩
    by_contra hlt; exact h_not_in_lt i (by omega) hix
  have hA_ne : ∃ x₀ : V, x₀ ∉ P := by
    have hcard_pos : 0 < #(Finset.univ \ P.toFinset) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        List.toFinset_card_of_nodup hP.1.nodup]; omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨x₀, fun h ↦ (Finset.mem_sdiff.mp hx₀).2 (List.mem_toFinset.mpr h)⟩
  obtain ⟨x₀, hx₀P⟩ := hA_ne
  choose f_l hf_l using fun x : {v : V // v ∉ P} ↦ h_each x.1 x.2
  have hl_adj : ∀ y x : {v : V // v ∉ P}, D.Adj y.1 x.1 → (f_l x).val ≤ (f_l y).val := by
    intro y x hyx; by_contra hlt
    have hlt' : (f_l y).val < (f_l x).val := by omega
    have hyk : D.Adj (P[(f_l y).val]'(f_l y).isLt) y.1 :=
      ((hf_l y).2 ⟨(f_l y).val, (f_l y).isLt⟩).mpr le_rfl
    have hxk1 : D.Adj x.1 (P[(f_l y).val + 1]'(by omega)) :=
      ((hf_l x).1 ⟨(f_l y).val + 1, by omega⟩).mpr (by dsimp; omega)
    let R : List V := [y.1, x.1]
    have hne_yx : y.1 ≠ x.1 := fun hEq ↦ by
      have hxEq : x = y := Subtype.ext hEq.symm; rw [hxEq] at hlt'; omega
    have hR : D.IsDirectedPathFromTo R y.1 x.1 :=
      ⟨⟨by simp [R], List.nodup_cons.mpr ⟨by simp [hne_yx], List.nodup_singleton _⟩,
        List.isChain_cons_cons.mpr ⟨hyx, List.isChain_singleton _⟩⟩, rfl, rfl⟩
    have hRA : ∀ w ∈ R, w ∉ P := fun w hw ↦ by
      simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hw
      exact hw.elim (fun h ↦ h ▸ y.2) (fun h ↦ h ▸ x.2)
    have hQ := insert_path_between_take_drop hP hR hRA (k₁ := (f_l y).val + 1)
      (k₂ := (f_l y).val + 1) (by omega) le_rfl (by omega) hyk hxk1
    have hQlen : P.length <
        (P.take ((f_l y).val + 1) ++ R ++ P.drop ((f_l y).val + 1)).length := by
      simp [R, List.length_take, List.length_drop]; omega
    exact absurd (hmax _ hQ) (by omega)
  have hl_reach : ∀ u v : {v : V // v ∉ P},
      ReflTransGen (D.induce {v : V | v ∉ P}).Adj u v → (f_l v).val ≤ (f_l u).val := by
    intro u v huv; induction huv with | refl => exact le_rfl | @tail _ _ _ hab ih =>
      exact (hl_adj _ _ (induce_adj.mp hab)).trans ih
  refine ⟨f_l ⟨x₀, hx₀P⟩, fun x hxP ↦ ?_⟩
  have h1 := hl_reach ⟨x₀, hx₀P⟩ ⟨x, hxP⟩ (hstrongA ⟨x₀, hx₀P⟩ ⟨x, hxP⟩)
  have h2 := hl_reach ⟨x, hxP⟩ ⟨x₀, hx₀P⟩ (hstrongA ⟨x, hxP⟩ ⟨x₀, hx₀P⟩)
  have hEq : f_l ⟨x, hxP⟩ = f_l ⟨x₀, hx₀P⟩ := Fin.ext (by omega)
  simpa [hEq] using hf_l ⟨x, hxP⟩

end Prelims

end Papers.arxiv_1911_05998
