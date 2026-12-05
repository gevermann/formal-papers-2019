module

public import Papers.arxiv_1911_05998.CycleLengths

/-!
# Section 4, Claim 6, Wraparound Witness, and Tournament-`N` Contradiction (`arXiv:1911.05998`)

Formalization of Claim 6(i)–(ii) and the final tournament-`N` contradiction for Statement IV of
Theorem D from Section 4 of Samvel Kh. Darbinyan, *Cycles of many lengths in digraphs with
Meyniel-like condition* (`arXiv:1911.05998`, `main.tex`, lines 694–736), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Claim 6(i) (`theoremD_claim6_part1`)**:
   when `N := {y ∈ C | E(x, y) = ∅}` induces a tournament on `C`, any distinct `y_i, y_j ∈ N`
   with `y_j y_i ∉ E(D)` satisfy `y_i y_j ∈ E(D)` and `y_i y_j^+ ∈ E(D)`.
2. **Literal Claim 6(ii) disproof (`theoremD_claim6_part2_literal_false`) and non-vacuity witness
   (`claim6CounterexampleDigraph`, `theoremD_claim6_literal_false_nonvacuous`)**:
   disproves the unguarded literal Claim 6(ii) (`∀ l ≥ 1, y_0 y_{lq}, y_0 y_{lq}^+ ∈ E(D)`) at
   `l₀ = n / gcd n q`, and exhibits an explicit `5`-vertex non-Hamiltonian `M_0`-digraph
   (`0 = x`, `C = [1, 2, 3, 4]`, `n = 2`, `q = 1`, `r = 3`) satisfying all standing Theorem D and
   Claim 6 hypotheses except `¬ ∃ C_3` while failing literal Claim 6(ii) at `l = 2`.
3. **Repaired Claim 6(ii) (`theoremD_claim6_part2`) and tournament-`N` contradiction
   (`tournament_N_contradiction`)**:
   proves Claim 6(ii) under the explicit non-wraparound bound
   `∀ s, 1 ≤ s → s ≤ l → (s * q) % n ≠ 0` for any injective cyclic enumeration
   `ts : Fin n → ℕ` of `nonAdjCycleIndices`, and applies it at `l₀ - 1` (for minimal
   `l₀ ∈ [2, n]` with `(l₀ * q) % n = 0`) to contradict `¬ ∃ C_r`.

## Main declarations

- `Papers.arxiv_1911_05998.theoremD_claim6_part1`
- `Papers.arxiv_1911_05998.theoremD_claim6_part2_literal_false`
- `Papers.arxiv_1911_05998.claim6CounterexampleDigraph`,
  `Papers.arxiv_1911_05998.theoremD_claim6_literal_false_nonvacuous`
- `Papers.arxiv_1911_05998.theoremD_claim6_part2`
- `Papers.arxiv_1911_05998.tournament_N_contradiction`

## Source correspondence

- `main.tex` (`arXiv:1911.05998`, Section 4, lines 694–736):
  - Lines 698, 702–710: `theoremD_claim6_part1`.
  - Line 700: `theoremD_claim6_part2_literal_false`, `claim6CounterexampleDigraph`,
    `theoremD_claim6_literal_false_nonvacuous`.
  - Lines 700, 711–731: `theoremD_claim6_part2`.
  - Lines 733–736: `tournament_N_contradiction`.

## Formalization notes

- Claim 6(ii) (`main.tex` line 700, `arXiv:1911.05998`): states literally that for every integer
  `l ≥ 1`, `y_n y_{lq} ∈ E(D)` and `y_n y_{lq}^+ ∈ E(D)` (subscripts modulo `n`). Whenever
  `n ∣ l * q` (e.g., at `l = n`), `y_{lq} = y_n`, which is impossible in a loopless digraph.
  Disproved literally in `theoremD_claim6_part2_literal_false`, shown non-vacuous modulo
  `¬ ∃ C_3` via `claim6CounterexampleDigraph` and `theoremD_claim6_literal_false_nonvacuous`, and
  repaired in `theoremD_claim6_part2` by requiring `∀ s, 1 ≤ s → s ≤ l → (s * q) % n ≠ 0`
  (which suffices for `tournament_N_contradiction` at `l₀ - 1`).
-/

public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation

/-! ### Private Arithmetic and Subpath Helpers -/

section Helpers

variable {V : Type*}

private lemma list_getElem_congr {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) :
    l[i]'hi = l[j]'hj := by subst h; rfl

private lemma cyclicDist_shift_one {m : ℕ} (hm : 0 < m) (u v : ℕ) :
    cyclicDist m (u + 1) (v + 1) = cyclicDist m u v := by
  have hmod : (v + 1) % m = (u + 1 + cyclicDist m u v) % m := by
    rw [show u + 1 + cyclicDist m u v = u + cyclicDist m u v + 1 by omega,
      Nat.add_mod v 1, Nat.add_mod (u + cyclicDist m u v) 1, mod_add_cyclicDist hm u v]
  rw [← cyclicDist_mod_right, hmod, cyclicDist_mod_right,
    cyclicDist_add_self hm _ _ (cyclicDist_lt hm u v)]

private lemma list_getElem_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂)
    {i : ℕ} (h1 : i < L₁.length) (h2 : i < L₂.length) :
    L₁[i]'h1 = L₂[i]'h2 := by subst h; rfl

private lemma finset_card_filter_eq_two {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (a b : α) (hab : a ≠ b)
    (h : ∀ w : α, P w ↔ w = a ∨ w = b) :
    #(Finset.univ.filter P) = 2 := by
  classical
  have hEq : Finset.univ.filter P = {a, b} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact h w
  rw [hEq, Finset.card_pair hab]

end Helpers

/-! ### Claim 6(i) (`main.tex` lines 698, 702–710) -/

section ClaimSixPartOne

variable {V : Type*}

/-- **Theorem D, Claim 6(i)** (`main.tex` lines 698, 702–710): when `N` induces a tournament on
`C` (every distinct pair in `N` is adjacent), if `y_i, y_j ∈ N` are distinct (`i % m ≠ j % m`)
and `y_j y_i ∉ E(D)`, then `y_i y_j ∈ E(D)` and `y_i y_j^+ ∈ E(D)`. -/
theorem theoremD_claim6_part1 {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    {N : Finset V} (hN : ∀ y : V, y ∈ N ↔ y ∈ C ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (hdegN : ∀ y ∈ N, D.degreeOn (by classical exact C.toFinset) y = C.length)
    (hN_adj : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → D.Adj u v ∨ D.Adj v u)
    {i j : ℕ} (hij : i % C.length ≠ j % C.length)
    (hi : cycleGet C hC.ne_nil i ∈ N) (hj : cycleGet C hC.ne_nil j ∈ N)
    (hnji : ¬ D.Adj (cycleGet C hC.ne_nil j) (cycleGet C hC.ne_nil i)) :
    D.Adj (cycleGet C hC.ne_nil i) (cycleGet C hC.ne_nil j) ∧
      D.Adj (cycleGet C hC.ne_nil i) (cycleGet C hC.ne_nil (j + 1)) := by
  classical
  have hpos := hC.isDirectedPath.length_pos
  have hm2 := hC.two_le_length_of_isLoopless hloop
  set y_i := cycleGet C hC.ne_nil i
  set y_j := cycleGet C hC.ne_nil j
  have hy_ne : y_i ≠ y_j := fun hEq ↦ hij ((cycleGet_inj_mod hC.nodup hC.ne_nil).mp hEq)
  have hy_ij : D.Adj y_i y_j := (hN_adj y_i hi y_j hj hy_ne).resolve_right hnji
  have hyi_na : ¬ D.Adj x y_i ∧ ¬ D.Adj y_i x := ((hN y_i).mp hi).2
  have hyj_na : ¬ D.Adj x y_j ∧ ¬ D.Adj y_j x := ((hN y_j).mp hj).2
  obtain ⟨hpred_x, hx_succ⟩ := (proposition1 hloop hC hmax hxC hdegx i).2.2 hyi_na
  have hj_ne_succ : j % C.length ≠ (i + 1) % C.length := fun hEq ↦
    hyj_na.1 (by rw [show y_j = cycleGet C hC.ne_nil j from rfl,
      cycleGet_congr hC.ne_nil hEq]; exact hx_succ)
  have hj_ne_pred : j % C.length ≠ (i + C.length - 1) % C.length := fun hEq ↦
    hyj_na.2 (by rw [show y_j = cycleGet C hC.ne_nil j from rfl,
      cycleGet_congr hC.ne_nil hEq]; exact hpred_x)
  have hd_ij_ne0 : cyclicDist C.length i j ≠ 0 := fun hz ↦
    hij ((cyclicDist_eq_zero_iff hpos i j).mp hz)
  have hd_ij_ne1 : cyclicDist C.length i j ≠ 1 := fun h1 ↦ hj_ne_succ (by
    simpa [h1] using (mod_add_cyclicDist hpos i j).symm)
  have hd_ji_ne0 : cyclicDist C.length j i ≠ 0 := fun hz ↦
    hij ((cyclicDist_eq_zero_iff hpos j i).mp hz).symm
  have hd_ji_ne1 : cyclicDist C.length j i ≠ 1 := fun h1 ↦ hj_ne_pred (by
    have hmod : (j + 1) % C.length = i % C.length := by
      simpa [h1] using mod_add_cyclicDist hpos j i
    have hadd : (j + 1 + (C.length - 1)) % C.length = (i + (C.length - 1)) % C.length := by
      rw [Nat.add_mod (j + 1), hmod, ← Nat.add_mod i]
    rw [show j + 1 + (C.length - 1) = j + C.length by omega, Nat.add_mod_right,
      show i + (C.length - 1) = i + C.length - 1 by omega] at hadd
    exact hadd)
  have hdist_symm := cyclicDist_add_symm hpos hij
  have hm4 : 4 ≤ C.length := by omega
  let P := cycleSubpath C hC.ne_nil (i + 1) (i + C.length - 1)
  let P₁ := cycleSubpath C hC.ne_nil (i + 1) j
  let P₂ := cycleSubpath C hC.ne_nil (j + 1) (i + C.length - 1)
  have hP := cycleSubpath_isDirectedPathFromTo hC (i + 1) (i + C.length - 1)
  have hP₁ := cycleSubpath_isDirectedPathFromTo hC (i + 1) j
  have hP₂ := cycleSubpath_isDirectedPathFromTo hC (j + 1) (i + C.length - 1)
  have hd_P : cyclicDist C.length (i + 1) (i + C.length - 1) = C.length - 2 := by
    rw [show i + C.length - 1 = (i + 1) + (C.length - 2) by omega]
    exact cyclicDist_add_self hpos (i + 1) (C.length - 2) (by omega)
  have hPlen : P.length = C.length - 1 := by rw [cycleSubpath_length_cyclicDist, hd_P]; omega
  have hd_P₁ : cyclicDist C.length (i + 1) j = cyclicDist C.length i j - 1 :=
    cyclicDist_succ_left hpos i j hij
  have hP₁len : P₁.length = cyclicDist C.length i j := by
    rw [cycleSubpath_length_cyclicDist, hd_P₁]; omega
  have hP₁_eq : P₁ = P.take P₁.length := by
    refine List.ext_getElem (by simp [List.length_take, hPlen, hP₁len]; omega) fun t ht1 ht2 ↦ ?_
    simp only [P₁, P, cycleSubpath_eq_map_range, List.getElem_take, List.getElem_map,
      List.getElem_range]
  have hP₂_eq : P₂ = P.drop P₁.length := by
    have hd_P₂ : cyclicDist C.length (j + 1) (i + C.length - 1) =
        C.length - 2 - cyclicDist C.length i j := by
      have hsp := cyclicDist_split hpos (i + 1) j (i + C.length - 1) (by omega)
      have hsp2 := cyclicDist_split hpos j (j + 1) (i + C.length - 1) (by
        rw [cyclicDist_add_self hpos j 1 (by omega)]; exact cyclicDist_pos_of_ne hpos hj_ne_pred)
      rw [cyclicDist_add_self hpos j 1 (by omega)] at hsp2; omega
    have hP₂len : P₂.length = C.length - 1 - cyclicDist C.length i j := by
      rw [cycleSubpath_length_cyclicDist, hd_P₂]; omega
    refine List.ext_getElem (by simp [List.length_drop, hPlen, hP₁len, hP₂len]) fun t ht1 ht2 ↦ ?_
    simp only [P₂, P, cycleSubpath_eq_map_range, List.getElem_drop, List.getElem_map,
      List.getElem_range]
    apply cycleGet_congr hC.ne_nil
    have hmod_j : (i + 1 + cyclicDist C.length (i + 1) j) % C.length = j % C.length :=
      mod_add_cyclicDist hpos (i + 1) j
    have hstep : i + 1 + (P₁.length + t) =
        (i + 1 + cyclicDist C.length (i + 1) j) + (1 + t) := by
      rw [hP₁len, hd_P₁]; omega
    rw [hstep, Nat.add_mod (i + 1 + cyclicDist _ _ _), hmod_j, ← Nat.add_mod j]
    congr 1; omega
  have hyi_not_P : y_i ∉ P := by
    dsimp only [P, y_i]; rw [cycleGet_mem_cycleSubpath_iff hC.nodup hC.ne_nil, hd_P]
    have hmod : i % C.length = (i + 1 + (C.length - 1)) % C.length := by
      rw [show i + 1 + (C.length - 1) = i + C.length by omega, Nat.add_mod_right]
    rw [← cyclicDist_mod_right, hmod, cyclicDist_mod_right,
      cyclicDist_add_self hpos (i + 1) (C.length - 1) (by omega)]; omega
  have hyi_not_P₁ : y_i ∉ P₁ := fun h ↦ hyi_not_P (List.mem_of_mem_take (hP₁_eq ▸ h))
  have hyi_not_P₂ : y_i ∉ P₂ := fun h ↦ hyi_not_P (List.mem_of_mem_drop (hP₂_eq ▸ h))
  have hnoins_P : ∀ t : Fin (P.length - 1),
      ¬ (D.Adj (P[t.val]'(by omega)) y_i ∧ D.Adj y_i (P[t.val + 1]'(by omega))) := by
    intro t ⟨h1, h2⟩
    obtain ⟨Q, hQ, hQlen, hQsub⟩ := insert_into_directedPathFromTo hP hyi_not_P t h1 h2
    have hxQ : x ∉ Q := fun hx ↦ hxC (((hQsub x).mp hx).elim
      (cycleSubpath_subset hC.ne_nil _ _ x) (· ▸ cycleGet_mem C hC.ne_nil i))
    have hcyc := isDirectedCycle_of_isDirectedPathFromTo
      (isDirectedPathFromTo_append_of_adj (isDirectedPathFromTo_singleton D x) hQ
        (fun w hw1 hw2 ↦ hxQ (List.mem_singleton.mp hw1 ▸ hw2)) hx_succ)
      hpred_x
    have hle := hmax ([x] ++ Q) hcyc
    rw [List.length_append, List.length_singleton, hQlen, hPlen] at hle; omega
  have hlen_sum : P₁.length + P₂.length = C.length - 1 := by
    have := congrArg List.length (List.take_append_drop P₁.length P)
    rw [List.length_append, ← hP₁_eq, ← hP₂_eq, hPlen] at this; exact this
  have hnoins₁ : ∀ t : Fin (P₁.length - 1),
      ¬ (D.Adj (P₁[t.val]'(by omega)) y_i ∧ D.Adj y_i (P₁[t.val + 1]'(by omega))) := by
    intro t ⟨h1, h2⟩
    have htake : (P.take P₁.length).length = P₁.length := by rw [← hP₁_eq]
    have h1' : D.Adj (P[t.val]'(by omega)) y_i := by
      have hg := list_getElem_of_eq hP₁_eq (i := t.val) (by omega) (by rw [htake]; omega)
      rw [List.getElem_take] at hg; exact hg ▸ h1
    have h2' : D.Adj y_i (P[t.val + 1]'(by omega)) := by
      have hg := list_getElem_of_eq hP₁_eq (i := t.val + 1) (by omega) (by rw [htake]; omega)
      rw [List.getElem_take] at hg; exact hg ▸ h2
    exact hnoins_P ⟨t.val, by omega⟩ ⟨h1', h2'⟩
  have hnoins₂ : ∀ t : Fin (P₂.length - 1),
      ¬ (D.Adj (P₂[t.val]'(by omega)) y_i ∧ D.Adj y_i (P₂[t.val + 1]'(by omega))) := by
    intro t ⟨h1, h2⟩
    have hdrop : (P.drop P₁.length).length = P₂.length := by rw [← hP₂_eq]
    have h1' : D.Adj (P[P₁.length + t.val]'(by omega)) y_i := by
      have hg := list_getElem_of_eq hP₂_eq (i := t.val) (by omega) (by rw [hdrop]; omega)
      rw [List.getElem_drop] at hg; exact hg ▸ h1
    have h2' : D.Adj y_i (P[(P₁.length + t.val) + 1]'(by omega)) := by
      have hg := list_getElem_of_eq hP₂_eq (i := t.val + 1) (by omega) (by rw [hdrop]; omega)
      rw [List.getElem_drop] at hg
      exact list_getElem_congr (l := P) (i := P₁.length + (t.val + 1))
        (j := (P₁.length + t.val) + 1) (by omega) (by omega) (by omega) ▸ (hg ▸ h2)
    exact hnoins_P ⟨P₁.length + t.val, by omega⟩ ⟨h1', h2'⟩
  have hC_fin : C.toFinset = insert y_i P.toFinset := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨List.mem_toFinset.mpr (cycleGet_mem C hC.ne_nil i), fun w hw ↦
        List.mem_toFinset.mpr (cycleSubpath_subset hC.ne_nil _ _ w
          (List.mem_toFinset.mp hw))⟩) ?_).symm
    rw [Finset.card_insert_of_notMem (by simpa using hyi_not_P),
      List.toFinset_card_of_nodup hP.1.nodup, List.toFinset_card_of_nodup hC.nodup, hPlen]; omega
  have hdegP : D.degreeOn P.toFinset y_i = C.length := by
    have hdy := hdegN y_i hi
    rw [hC_fin, Finset.insert_eq, degreeOn_union_disjoint D
      (Finset.disjoint_singleton_left.mpr (by simpa using hyi_not_P)),
      (degreeOn_singleton_eq_zero_iff D).mpr ⟨hloop y_i, hloop y_i⟩, zero_add] at hdy
    exact hdy
  have hdisj₁₂ : Disjoint P₁.toFinset P₂.toFinset := by
    rw [Finset.disjoint_left]; intro w hw1 hw2; rw [List.mem_toFinset] at hw1 hw2
    rw [hP₁_eq] at hw1; rw [hP₂_eq] at hw2
    obtain ⟨t₁, ht₁, hEq₁⟩ := List.getElem_of_mem hw1
    obtain ⟨t₂, ht₂, hEq₂⟩ := List.getElem_of_mem hw2
    simp only [List.length_take, List.length_drop, List.getElem_take,
      List.getElem_drop] at ht₁ ht₂ hEq₁ hEq₂
    have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp
      (hEq₁.trans hEq₂.symm : P[t₁]'(by omega) = P[P₁.length + t₂]'(by omega))
    omega
  have hunion₁₂ : P.toFinset = P₁.toFinset ∪ P₂.toFinset := by
    rw [← List.toFinset_append, ← List.take_append_drop P₁.length P, ← hP₁_eq, ← hP₂_eq]
  have hd₁_le : D.degreeOn P₁.toFinset y_i ≤ P₁.length := by
    by_contra hgt
    have hlast : P₁.getLast hP₁.1.ne_nil = y_j :=
      cycleSubpath_getLast hC.nodup hC.ne_nil (i + 1) j hP₁.1.ne_nil
    have hP₁ge2 : 2 ≤ (cycleSubpath C hC.ne_nil (i + 1) j).length := by
      change 2 ≤ P₁.length; omega
    have hgt' : (cycleSubpath C hC.ne_nil (i + 1) j).length + 1 ≤
        D.degreeOn (cycleSubpath C hC.ne_nil (i + 1) j).toFinset y_i := by
      change P₁.length + 1 ≤ D.degreeOn P₁.toFinset y_i; omega
    obtain ⟨t, ht1, ht2⟩ := path_insertion_lemma2 hP₁.1 hP₁ge2 hyi_not_P₁
      (.inr (.inl ⟨hgt', .inr (hlast ▸ hnji)⟩))
    exact hnoins₁ t ⟨ht1, ht2⟩
  have hd₂_le : D.degreeOn P₂.toFinset y_i ≤ P₂.length + 1 :=
    degreeOn_directedPath_le_add_one hP₂.1 hyi_not_P₂ hnoins₂
  have hsplit : D.degreeOn P.toFinset y_i =
      D.degreeOn P₁.toFinset y_i + D.degreeOn P₂.toFinset y_i := by
    rw [hunion₁₂, degreeOn_union_disjoint D hdisj₁₂ y_i]
  have hd₂_eq : D.degreeOn P₂.toFinset y_i = P₂.length + 1 := by omega
  have hhead₂ : P₂.head hP₂.1.ne_nil = cycleGet C hC.ne_nil (j + 1) :=
    cycleSubpath_head hC.ne_nil (j + 1) (i + C.length - 1) hP₂.1.ne_nil
  exact ⟨hy_ij, hhead₂ ▸
    (adj_endpoints_of_not_insert_of_degreeOn_eq_add_one hP₂.1 hyi_not_P₂ hnoins₂ hd₂_eq).1⟩

end ClaimSixPartOne

/-! ### Claim 6(ii) Wraparound Discrepancy: Literal Disproof and Witness (`main.tex` line 700) -/

section ClaimSixWraparound

/-- **Claim 6(ii) wraparound discrepancy** (`main.tex` line 700): the unguarded
quantification `∀ l ≥ 1, y_0 y_{lq} ∈ E(D) ∧ y_0 y_{lq}^+ ∈ E(D)` (with indices modulo `n`) fails
because at `l₀ = n / gcd n q ≥ 1` we have `(l₀ * q) % n = 0`, contradicting `D.IsLoopless`. -/
theorem theoremD_claim6_part2_literal_false {V : Type*} {D : Digraph V} (hloop : D.IsLoopless)
    {n q : ℕ} (hn2 : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (y y_succ : Fin n → V) :
    ¬ ∀ l : ℕ, 1 ≤ l →
      D.Adj (y ⟨0, by omega⟩) (y ⟨(l * q) % n, Nat.mod_lt _ (by omega)⟩) ∧
      D.Adj (y ⟨0, by omega⟩) (y_succ ⟨(l * q) % n, Nat.mod_lt _ (by omega)⟩) := by
  intro h
  set g := Nat.gcd n q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n (by omega)
  have hg_lt_n : g < n := lt_of_le_of_lt (Nat.gcd_le_right n (by omega)) hqn
  obtain ⟨kn, hkn⟩ := Nat.gcd_dvd_left n q
  obtain ⟨kq, hkq⟩ := Nat.gcd_dvd_right n q
  have hkn_2 : 2 ≤ kn := by
    by_contra hlt
    have h1 : kn ≤ 1 := by omega
    have hle : n ≤ g := calc
      n = g * kn := hkn
      _ ≤ g * 1 := Nat.mul_le_mul_left g h1
      _ = g := Nat.mul_one g
    exact absurd hg_lt_n (not_lt.mpr hle)
  have hkn_pos : 1 ≤ kn := Nat.le_trans (by decide : 1 ≤ 2) hkn_2
  have hl₀_eq : n / g = kn := by rw [hkn, Nat.mul_div_cancel_left _ hg_pos]
  have hmod : ((n / g) * q) % n = 0 := by
    rw [hl₀_eq, hkq, ← Nat.mul_assoc, Nat.mul_comm kn g, ← hkn, Nat.mul_mod_right]
  have h1 := (h (n / g) (by rw [hl₀_eq]; exact hkn_pos)).1
  have hidx : (⟨((n / g) * q) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
    Fin.ext hmod
  rw [hidx] at h1
  exact hloop _ h1

/-- Explicit `5`-vertex non-Hamiltonian strongly connected `M_0`-digraph (`0 = x`,
`C = [1, 2, 3, 4]`, plus symmetric pairs `0 ↔ 1`, `0 ↔ 3`, and `2 ↔ 4`) witnessing that all
standing Theorem D and Claim 6 hypotheses except `¬ ∃ C_3` are jointly satisfiable, while the
literal unguarded Claim 6(ii) fails at `l = 2`. -/
def claim6CounterexampleDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)

/-- Adjacency characterization of `claim6CounterexampleDigraph`. -/
@[simp] theorem claim6CounterexampleDigraph_adj (u v : Fin 5) :
    claim6CounterexampleDigraph.Adj u v ↔
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) := .rfl

private lemma counterexample_not_ham :
    ¬ claim6CounterexampleDigraph.HasDirectedHamiltonCycle := by
  intro hham
  obtain ⟨C', hC', hlen⟩ :=
    exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
  rw [Fintype.card_fin] at hlen
  have h0_mem : (0 : Fin 5) ∈ C' := by
    by_contra h0
    have hsub : C'.toFinset ⊆ Finset.univ.erase (0 : Fin 5) := fun w hw ↦
      Finset.mem_erase.mpr ⟨fun hEq ↦ h0 (hEq ▸ List.mem_toFinset.mp hw), Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hC'.nodup, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at hc; omega
  obtain ⟨R, hR, hRlen, _, hRlast⟩ := exists_isDirectedCycle_rotate_last hC' h0_mem
  have hR5 : R.length = 5 := hRlen.trans hlen
  rcases hReq : R with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  all_goals try (simp [hReq] at hR5; done)
  have ht : t = [] := by simpa [hReq] using hR5
  subst ht
  have he0 : e = 0 := by simpa [hReq] using hRlast (by simp [hReq])
  subst he0
  have hch := hR.isChain; have hcl := hR.adj_getLast_head; have hnd := hR.nodup
  simp only [hReq, List.getLast_cons_cons, List.getLast_singleton, List.head_cons,
    List.isChain_cons_cons, List.isChain_singleton, and_true, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, claim6CounterexampleDigraph_adj] at hch hcl hnd
  rcases hcl with ⟨h0, ha⟩ | ⟨h0, ha⟩ | ⟨h0, ha⟩ | ⟨h0, ha⟩ | ⟨h0, ha⟩ |
    ⟨h0, ha⟩ | ⟨h0, ha⟩ | ⟨h0, ha⟩ | ⟨h0, ha⟩ | ⟨h0, ha⟩
  all_goals try exact absurd h0 (by decide)
  · subst ha; rcases hch.2.2.2 with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, h0'⟩ |
      ⟨hd, _⟩ | ⟨hd, h0'⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ <;> simp_all
  · subst ha; rcases hch.2.2.2 with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, h0'⟩ |
      ⟨hd, _⟩ | ⟨hd, h0'⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ <;> simp_all

private lemma counterexample_totalDegree (v : Fin 5) :
    claim6CounterexampleDigraph.totalDegree v = 4 := by
  classical
  rw [totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter]
  fin_cases v
  · rw [finset_card_filter_eq_two _ 1 3 (by decide) (fun w ↦ by fin_cases w <;> simp),
      finset_card_filter_eq_two _ 1 3 (by decide) (fun w ↦ by fin_cases w <;> simp)]
  · rw [finset_card_filter_eq_two _ 2 0 (by decide) (fun w ↦ by fin_cases w <;> simp),
      finset_card_filter_eq_two _ 4 0 (by decide) (fun w ↦ by fin_cases w <;> simp)]
  · rw [finset_card_filter_eq_two _ 3 4 (by decide) (fun w ↦ by fin_cases w <;> simp),
      finset_card_filter_eq_two _ 1 4 (by decide) (fun w ↦ by fin_cases w <;> simp)]
  · rw [finset_card_filter_eq_two _ 4 0 (by decide) (fun w ↦ by fin_cases w <;> simp),
      finset_card_filter_eq_two _ 2 0 (by decide) (fun w ↦ by fin_cases w <;> simp)]
  · rw [finset_card_filter_eq_two _ 1 2 (by decide) (fun w ↦ by fin_cases w <;> simp),
      finset_card_filter_eq_two _ 3 2 (by decide) (fun w ↦ by fin_cases w <;> simp)]

private lemma counterexample_strong :
    claim6CounterexampleDigraph.IsStronglyConnected := by
  let D := claim6CounterexampleDigraph
  have h0_to : ∀ v : Fin 5, ReflTransGen D.Adj 0 v := fun v ↦ by
    fin_cases v
    · exact .refl
    · exact ReflTransGen.single (by simp [D])
    · exact (ReflTransGen.single (show D.Adj 0 1 by simp [D])).tail (by simp [D])
    · exact ReflTransGen.single (by simp [D])
    · exact (ReflTransGen.single (show D.Adj 0 3 by simp [D])).tail (by simp [D])
  have hto_0 : ∀ u : Fin 5, ReflTransGen D.Adj u 0 := fun u ↦ by
    fin_cases u
    · exact .refl
    · exact ReflTransGen.single (by simp [D])
    · exact (ReflTransGen.single (show D.Adj 2 3 by simp [D])).tail (by simp [D])
    · exact ReflTransGen.single (by simp [D])
    · exact (ReflTransGen.single (show D.Adj 4 1 by simp [D])).tail (by simp [D])
  exact fun u v ↦ (hto_0 u).trans (h0_to v)

/-- **Non-vacuity witness for the Claim 6(ii) wraparound discrepancy**:
`claim6CounterexampleDigraph` on `Fin 5` (`0 = x`, `C = [1, 2, 3, 4]`, `B_0 = [2]`, `N = {2, 4}`
pairwise adjacent, `n = 2`, `q = 1`, `r = 3`) satisfies every standing Theorem D and Claim 6
hypothesis except `¬ ∃ C_3`, and literally falsifies Claim 6(ii) at `l = 2`. -/
theorem theoremD_claim6_literal_false_nonvacuous :
    let D := claim6CounterexampleDigraph
    let C : List (Fin 5) := [1, 2, 3, 4]
    let x : Fin 5 := 0
    let N : Finset (Fin 5) := {2, 4}
    let A_part : Fin 1 → Finset (Fin 5) := fun _ ↦ {0}
    let idx_a : Fin 1 → ℕ := fun _ ↦ 0
    let idx_b : Fin 1 → ℕ := fun _ ↦ 2
    let ts : Fin 2 → ℕ := ![3, 1]
    ∃ hC : D.IsDirectedCycle C,
      C.length = 4 ∧
      (∀ C' : List (Fin 5), D.IsDirectedCycle C' → C'.length ≤ C.length) ∧
      D.IsLoopless ∧
      D.IsStronglyConnected ∧
      ¬ D.HasDirectedHamiltonCycle ∧
      D.HasMeynielCondition 0 ∧
      (∀ v : Fin 5, D.totalDegree v = 4) ∧
      x ∉ C ∧
      D.degreeOn (by classical exact C.toFinset) x = C.length ∧
      IsAttachmentDecomp D hC 1 A_part idx_a idx_b ∧
      (cycleOpenBetween C hC.ne_nil (idx_a 0) (idx_b 0)).length = 1 ∧
      (∀ y : Fin 5, y ∈ N ↔ y ∈ C ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x) ∧
      (∀ y ∈ N, D.degreeOn (by classical exact C.toFinset) y = C.length) ∧
      (∀ u ∈ N, ∀ v ∈ N, u ≠ v → D.Adj u v ∨ D.Adj v u) ∧
      (nonAdjCycleIndices D C hC.ne_nil x).length = 2 ∧
      (∀ i : Fin 2, ts i ∈ nonAdjCycleIndices D C hC.ne_nil x) ∧
      Function.Injective ts ∧
      (∀ t ∈ nonAdjCycleIndices D C hC.ne_nil x,
        D.Adj (cycleGet C hC.ne_nil (t + C.length - 1)) x ∧
          D.Adj x (cycleGet C hC.ne_nil (t + 1))) ∧
      (∀ i : ℕ,
        D.degreeOn (by classical exact (nonAdjGapPath D C hC.ne_nil x i).toFinset) x =
          (nonAdjGapPath D C hC.ne_nil x i).length + 1) ∧
      (∀ t ∈ nonAdjCycleIndices D C hC.ne_nil x,
        D.degreeOn (by classical exact C.toFinset) (cycleGet C hC.ne_nil t) = C.length ∧
          D.totalDegree (cycleGet C hC.ne_nil t) = 4) ∧
      (∀ s : ℕ,
        (cycleSubpath C hC.ne_nil (ts ⟨s % 2, Nat.mod_lt _ (by decide)⟩)
          (ts ⟨(s + 1) % 2, Nat.mod_lt _ (by decide)⟩)).length = 3) ∧
      (∃ C₃ : List (Fin 5), D.IsDirectedCycle C₃ ∧ C₃.length = 3) ∧
      ¬ (D.Adj (cycleGet C hC.ne_nil (ts ⟨0, by decide⟩))
          (cycleGet C hC.ne_nil (ts ⟨(2 * 1) % 2, Nat.mod_lt _ (by decide)⟩)) ∧
        D.Adj (cycleGet C hC.ne_nil (ts ⟨0, by decide⟩))
          (cycleGet C hC.ne_nil (ts ⟨(2 * 1) % 2, Nat.mod_lt _ (by decide)⟩ + 1))) := by
  let D := claim6CounterexampleDigraph
  let C : List (Fin 5) := [1, 2, 3, 4]
  let x : Fin 5 := 0
  let N : Finset (Fin 5) := {2, 4}
  let A_part : Fin 1 → Finset (Fin 5) := fun _ ↦ {0}
  let idx_a : Fin 1 → ℕ := fun _ ↦ 0
  let idx_b : Fin 1 → ℕ := fun _ ↦ 2
  let ts : Fin 2 → ℕ := ![3, 1]
  have hC : D.IsDirectedCycle C := by
    refine ⟨by decide, by decide, ?_, by simp [C, D]⟩; simp [C, D]
  have hloop : D.IsLoopless := fun v ↦ by fin_cases v <;> simp [D]
  have hnotHam : ¬ D.HasDirectedHamiltonCycle := counterexample_not_ham
  have hmax : ∀ C' : List (Fin 5), D.IsDirectedCycle C' → C'.length ≤ C.length := fun C' hC' ↦ by
    have hle := hC'.nodup.length_le_card; rw [Fintype.card_fin] at hle
    have hne : C'.length ≠ 5 := fun h5 ↦ hnotHam
      (exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mp
        ⟨C', hC', by simpa using h5⟩)
    change C'.length ≤ 4; omega
  have hmey : D.HasMeynielCondition 0 := hasMeynielCondition_zero_of_forall_totalDegree_ge
    fun v ↦ by rw [counterexample_totalDegree v, Fintype.card_fin]
  have hdeg_C_of_na0_base : ∀ v : Fin 5,
      (¬ D.Adj v 0 ∧ ¬ D.Adj 0 v) → D.degreeOn C.toFinset v = 4 := fun v hv ↦ by
    have hcompl : Finset.univ \ C.toFinset = ({0} : Finset (Fin 5)) := by
      ext w; fin_cases w <;> simp [C]
    have htot := totalDegree_eq_degreeOn_add_compl D C.toFinset v
    rw [hcompl, (degreeOn_singleton_eq_zero_iff D).mpr hv, add_zero] at htot
    rw [← htot, counterexample_totalDegree v]
  have hdeg_C_of_na0 : ∀ (d : DecidableEq (Fin 5)) (v : Fin 5),
      (¬ D.Adj v 0 ∧ ¬ D.Adj 0 v) → D.degreeOn (@List.toFinset (Fin 5) d C) v = 4 :=
    fun d v hv ↦ Subsingleton.elim d (instDecidableEqFin 5) ▸ hdeg_C_of_na0_base v hv
  have hB0_eq : cycleOpenBetween C hC.ne_nil (idx_a 0) (idx_b 0) = [2] := by
    rw [cycleOpenBetween_eq_map_range]
    have hd : cyclicDist C.length 0 2 = 2 := cyclicDist_add_self (by decide) 0 2 (by decide)
    rw [show idx_a 0 = 0 from rfl, show idx_b 0 = 2 from rfl, hd]
    simp [C, cycleGet_def]
  have hP0_eq : cycleSubpath C hC.ne_nil (idx_b 0) (idx_a 0) = [3, 4, 1] := by
    rw [cycleSubpath_eq_map_range]
    have hmod : (0 : ℕ) % C.length = (2 + 2) % C.length := by decide
    have hd : cyclicDist C.length 2 0 = 2 := by
      rw [← cyclicDist_mod_right, hmod, cyclicDist_mod_right]
      exact cyclicDist_add_self (by decide) 2 2 (by decide)
    rw [show idx_a 0 = 0 from rfl, show idx_b 0 = 2 from rfl, hd]
    rw [show List.range 3 = [0, 1, 2] from rfl]; simp [C, cycleGet_def]
  have hdec : IsAttachmentDecomp D hC 1 A_part idx_a idx_b := by
    rw [isAttachmentDecomp_iff]
    refine ⟨le_rfl, hmax, counterexample_strong, hmey, hloop, hnotHam,
      (fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩),
      (fun v ↦ by fin_cases v <;> simp [C, A_part]),
      (fun i j hij ↦ absurd (Fin.ext (by omega)) hij),
      (fun _ u hu v hv huv ↦ by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff, A_part] at hu hv
        exact absurd (hu.trans hv.symm) huv),
      (fun i j hij ↦ by omega), (fun i j hij ↦ by omega),
      (fun _ ↦ by simp [idx_a, idx_b, C]),
      (fun _ ↦ ⟨0, Finset.mem_singleton_self 0, by simp [idx_a, cycleGet_def, C, D]⟩),
      (fun _ ↦ ⟨0, Finset.mem_singleton_self 0, by simp [idx_b, cycleGet_def, C, D]⟩),
      (fun _ ↦ by rw [hB0_eq]; simp),
      (fun _ u hu v hv huv ↦ by
        rw [hB0_eq] at hu hv
        simp only [Set.mem_ofPred_eq, List.mem_singleton] at hu hv
        exact absurd (hu.trans hv.symm) huv),
      (fun _ y hy j _ z hz ↦ by
        rw [hB0_eq, List.mem_singleton] at hy; simp only [A_part, Finset.mem_singleton] at hz
        subst hy; subst hz; simp [D]),
      (fun _ y hy j _ z hz ↦ by
        rw [hB0_eq, List.mem_singleton] at hy; simp only [A_part, Finset.mem_singleton] at hz
        subst hy; subst hz; simp [D]),
      (fun _ y hy ↦ by
        rw [hB0_eq] at hy; rw [hB0_eq]; simp only [List.mem_singleton] at hy
        subst hy; rw [hdeg_C_of_na0 _ 2 (by simp [D])]; simp [C]),
      (fun _ z hz ↦ by
        simp only [A_part, Finset.mem_singleton] at hz; subst hz; rw [hB0_eq]
        rw [hdeg_C_of_na0 _ 0 (by simp [D])]; simp [C]),
      (fun _ ↦ by rw [hB0_eq]; simp [A_part]),
      (fun _ z hz ↦ by
        simp only [A_part, Finset.mem_singleton] at hz; subst hz
        rw [counterexample_totalDegree 0, Fintype.card_fin]),
      (fun _ w hw ↦ by
        rw [hB0_eq, List.mem_singleton] at hw; simp only [A_part, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [idx_a, idx_b, cycleGet_def, C, D]),
      (fun k j hj ↦ by omega), (fun k j hj ↦ by omega),
      (fun k w hw t ↦ by
        have hk0 : k = 0 := Fin.eq_zero k
        subst hk0
        rw [hB0_eq, List.mem_singleton] at hw
        simp only [A_part, Finset.mem_singleton] at hw
        have hlen3 : (cycleSubpath C hC.ne_nil (idx_b 0) (idx_a 0)).length = 3 := by
          rw [hP0_eq]; rfl
        have ht_lt : t.val < 2 := by have := t.isLt; omega
        have h341 : ([3, 4, 1] : List (Fin 5)).length = 3 := rfl
        have hget : ∀ (j : ℕ) (hj1 : j < (cycleSubpath C hC.ne_nil (idx_b 0) (idx_a 0)).length)
            (hj2 : j < ([3, 4, 1] : List (Fin 5)).length),
            (cycleSubpath C hC.ne_nil (idx_b 0) (idx_a 0))[j]'hj1 =
              ([3, 4, 1] : List (Fin 5))[j]'hj2 := fun j hj1 hj2 ↦ by
          have := congrArg (·[j]?) hP0_eq
          rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at this
          exact Option.some.inj this
        rintro ⟨h1, h2⟩
        rw [hget t.val _ (by rw [h341]; omega)] at h1
        rw [hget (t.val + 1) _ (by rw [h341]; omega)] at h2
        have ht01 : t.val = 0 ∨ t.val = 1 := by omega
        rcases ht01 with ht0 | ht1
        · have ha := list_getElem_congr (l := ([3, 4, 1] : List (Fin 5)))
            (i := t.val) (j := 0) (by rw [h341]; omega) (by decide) ht0 ▸ h1
          have hb := list_getElem_congr (l := ([3, 4, 1] : List (Fin 5)))
            (i := t.val + 1) (j := 1) (by rw [h341]; omega) (by decide) (by omega) ▸ h2
          rcases hw with rfl | rfl <;> simp [D] at ha hb
        · have ha := list_getElem_congr (l := ([3, 4, 1] : List (Fin 5)))
            (i := t.val) (j := 1) (by rw [h341]; omega) (by decide) ht1 ▸ h1
          have hb := list_getElem_congr (l := ([3, 4, 1] : List (Fin 5)))
            (i := t.val + 1) (j := 2) (by rw [h341]; omega) (by decide) (by omega) ▸ h2
          rcases hw with rfl | rfl <;> simp [D] at ha hb)⟩
  have hB1 : ∀ k : Fin 1, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1 :=
    fun k ↦ by rw [Fin.eq_zero k, hB0_eq]; simp
  obtain ⟨_, _, hdegx, _, _⟩ :=
    unit_interval_x_degree hdec hB1 (k₀ := (0 : Fin 1)) rfl (Finset.mem_singleton_self 0)
  have hN_iff : ∀ y : Fin 5, y ∈ N ↔ y ∈ C ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x := fun y ↦ by
    fin_cases y <;> simp [N, C, x, D]
  have hts_mem_13 : (nonAdjCycleIndices D C hC.ne_nil x).toFinset = ({1, 3} : Finset ℕ) := by
    ext t; simp only [List.mem_toFinset, mem_nonAdjCycleIndices hC.ne_nil, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨ht, hna1, hna2⟩
      dsimp only [C] at ht; change t < 4 at ht
      interval_cases t <;> simp_all [cycleGet_def, C, x, D]
    · rintro (rfl | rfl) <;> simp [cycleGet_def, C, x, D]
  have hts_len : (nonAdjCycleIndices D C hC.ne_nil x).length = 2 := by
    rw [← List.toFinset_card_of_nodup (nonAdjCycleIndices_nodup D C hC.ne_nil x), hts_mem_13]
    decide
  have hts_mem : ∀ i : Fin 2, ts i ∈ nonAdjCycleIndices D C hC.ne_nil x := fun i ↦ by
    fin_cases i <;> simp [ts, mem_nonAdjCycleIndices hC.ne_nil, cycleGet_def, C, x, D]
  have hC3 : D.IsDirectedCycle [1, 2, 4] := by
    refine ⟨by decide, by decide, ?_, by simp [D]⟩; simp [D]
  refine ⟨hC, rfl, hmax, hloop, counterexample_strong, hnotHam, hmey, counterexample_totalDegree,
    by simp, by convert hdegx, hdec, by rw [hB0_eq]; rfl, hN_iff,
    (fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact hdeg_C_of_na0 _ _ (by simp [D])),
    (fun u hu v hv huv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [D]),
    hts_len, hts_mem, (fun i j hEq ↦ by fin_cases i <;> fin_cases j <;> simp_all [ts]),
    (fun t ht ↦ unit_interval_eq18 hdec hB1 (k₀ := (0 : Fin 1)) rfl
      (Finset.mem_singleton_self 0) ht),
    (fun i ↦ by
      convert (unit_interval_eq19 hdec hB1 (k₀ := (0 : Fin 1)) rfl
        (Finset.mem_singleton_self 0) i).1),
    (fun t ht ↦ ⟨by convert (unit_interval_eq20 hdec hB1 (k₀ := (0 : Fin 1)) rfl
        (Finset.mem_singleton_self 0) ht).1,
      by simpa using (unit_interval_eq20 hdec hB1 (k₀ := (0 : Fin 1)) rfl
        (Finset.mem_singleton_self 0) ht).2.1⟩),
    (fun s ↦ by
      rw [cycleSubpath_length_cyclicDist]
      have hs2 : s % 2 = 0 ∨ s % 2 = 1 := by omega
      rcases hs2 with h0 | h1
      · have h1' : (s + 1) % 2 = 1 := by omega
        have hs0 : (⟨s % 2, Nat.mod_lt s (by decide)⟩ : Fin 2) = 0 := Fin.ext h0
        have hs1 : (⟨(s + 1) % 2, Nat.mod_lt (s + 1) (by decide)⟩ : Fin 2) = 1 := Fin.ext h1'
        rw [hs0, hs1]
        have hEq : cyclicDist C.length (ts 0) (ts 1) = cyclicDist 4 3 1 := rfl
        rw [hEq]; decide
      · have h0' : (s + 1) % 2 = 0 := by omega
        have hs1 : (⟨s % 2, Nat.mod_lt s (by decide)⟩ : Fin 2) = 1 := Fin.ext h1
        have hs0 : (⟨(s + 1) % 2, Nat.mod_lt (s + 1) (by decide)⟩ : Fin 2) = 0 := Fin.ext h0'
        rw [hs1, hs0]
        have hEq : cyclicDist C.length (ts 1) (ts 0) = cyclicDist 4 1 3 := rfl
        rw [hEq]; decide),
    ⟨[1, 2, 4], hC3, rfl⟩, ?_⟩
  intro ⟨hbad, _⟩
  exact hloop _ hbad

end ClaimSixWraparound

/-! ### Repaired Claim 6(ii) and Tournament-`N` Contradiction (`main.tex` lines 700, 711–736) -/

section ClaimSixRepaired

variable {V : Type*}

/-- **Theorem D, Claim 6(ii) (repaired)** (`main.tex` lines 700, 711–731): under the explicit
non-wraparound bound `∀ s, 1 ≤ s → s ≤ l → (s * q) % n ≠ 0` (preventing `y_{lq} = y_0`), if
`ts : Fin n → ℕ` injectively indexes the vertices of `N` with cyclic period `r` along `C` and
`D` contains no directed cycle of length `r`, then `y_0 → y_{lq}` and `y_0 → y_{lq}^+`. -/
theorem theoremD_claim6_part2 {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    {N : Finset V} (hN : ∀ y : V, y ∈ N ↔ y ∈ C ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (hdegN : ∀ y ∈ N, D.degreeOn (by classical exact C.toFinset) y = C.length)
    (hN_adj : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → D.Adj u v ∨ D.Adj v u)
    {n q : ℕ} (hn2 : 2 ≤ n) (ts : Fin n → ℕ)
    (hts_mem : ∀ i : Fin n, ts i ∈ nonAdjCycleIndices D C hC.ne_nil x)
    (hts_inj : Function.Injective ts)
    {r : ℕ} (hr2 : 2 ≤ r) (hno_r : ¬ ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r)
    (hperiod : ∀ s : ℕ,
      (cycleSubpath C hC.ne_nil (ts ⟨s % n, Nat.mod_lt _ (by omega)⟩)
        (ts ⟨(s + q) % n, Nat.mod_lt _ (by omega)⟩)).length = r)
    {l : ℕ} (hl : 1 ≤ l) (hnowrap : ∀ s : ℕ, 1 ≤ s → s ≤ l → (s * q) % n ≠ 0) :
    D.Adj (cycleGet C hC.ne_nil (ts ⟨0, by omega⟩))
        (cycleGet C hC.ne_nil (ts ⟨(l * q) % n, Nat.mod_lt _ (by omega)⟩)) ∧
      D.Adj (cycleGet C hC.ne_nil (ts ⟨0, by omega⟩))
        (cycleGet C hC.ne_nil (ts ⟨(l * q) % n, Nat.mod_lt _ (by omega)⟩ + 1)) := by
  classical
  have hpos := hC.isDirectedPath.length_pos
  have hm2 := hC.two_le_length_of_isLoopless hloop
  set m := C.length
  set y : Fin n → V := fun i ↦ cycleGet C hC.ne_nil (ts i)
  let idx₀ : Fin n := ⟨0, by omega⟩
  have hts_lt : ∀ i : Fin n, ts i < m := fun i ↦
    ((mem_nonAdjCycleIndices hC.ne_nil).mp (hts_mem i)).1
  have hy_na : ∀ i : Fin n, ¬ D.Adj x (y i) ∧ ¬ D.Adj (y i) x := fun i ↦
    ((mem_nonAdjCycleIndices hC.ne_nil).mp (hts_mem i)).2
  have hy_N : ∀ i : Fin n, y i ∈ N := fun i ↦
    (hN (y i)).mpr ⟨cycleGet_mem C hC.ne_nil (ts i), hy_na i⟩
  have hts_mod_inj : ∀ i j : Fin n, i ≠ j → ts i % m ≠ ts j % m := fun i j hij hmod ↦
    hij (hts_inj (by rwa [Nat.mod_eq_of_lt (hts_lt i), Nat.mod_eq_of_lt (hts_lt j)] at hmod))
  have hprop : ∀ i : Fin n,
      D.Adj (cycleGet C hC.ne_nil (ts i + m - 1)) x ∧
        D.Adj x (cycleGet C hC.ne_nil (ts i + 1)) := fun i ↦
    (proposition1 hloop hC hmax hxC hdegx (ts i)).2.2 (hy_na i)
  have hsucc_ne : ∀ i j : Fin n, (ts i + 1) % m ≠ ts j % m := fun i j hEq ↦
    (hy_na j).1 (by rw [show y j = cycleGet C hC.ne_nil (ts j) from rfl,
      ← cycleGet_congr hC.ne_nil hEq]; exact (hprop i).2)
  have hpred_ne : ∀ i j : Fin n, (ts i + m - 1) % m ≠ ts j % m := fun i j hEq ↦
    (hy_na j).2 (by rw [show y j = cycleGet C hC.ne_nil (ts j) from rfl,
      ← cycleGet_congr hC.ne_nil hEq]; exact (hprop i).1)
  have hdist_ge2 : ∀ i j : Fin n, i ≠ j → 2 ≤ cyclicDist m (ts i) (ts j) := by
    intro i j hij
    have hne0 : cyclicDist m (ts i) (ts j) ≠ 0 := fun hz ↦
      hts_mod_inj i j hij ((cyclicDist_eq_zero_iff hpos (ts i) (ts j)).mp hz)
    have hne1 : cyclicDist m (ts i) (ts j) ≠ 1 := fun h1 ↦ hsucc_ne i j (by
      simpa [h1] using mod_add_cyclicDist hpos (ts i) (ts j))
    omega
  have hdist_le : ∀ i j : Fin n, i ≠ j → cyclicDist m (ts i) (ts j) ≤ m - 2 := by
    intro i j hij
    have hsum := cyclicDist_add_symm hpos (hts_mod_inj i j hij)
    have hge := hdist_ge2 j i hij.symm
    omega
  induction l with
  | zero => omega
  | succ l' ih =>
    by_cases hl'0 : l' = 0
    · subst hl'0
      let b : Fin n := ⟨(1 * q) % n, Nat.mod_lt _ (by omega)⟩
      have hb_ne : b ≠ idx₀ := fun hEq ↦ hnowrap 1 le_rfl hl (congrArg Fin.val hEq)
      have hnba : ¬ D.Adj (y b) (y idx₀) := by
        intro hba
        have hper := hperiod 0
        have hidx0 : (⟨0 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = idx₀ :=
          Fin.ext (Nat.zero_mod n)
        have hidxq : (⟨(0 + q) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b :=
          Fin.ext (by simp [b])
        rw [hidx0, hidxq] at hper
        have hQ := cycleSubpath_isDirectedPathFromTo hC (ts idx₀) (ts b)
        exact hno_r ⟨cycleSubpath C hC.ne_nil (ts idx₀) (ts b),
          isDirectedCycle_of_isDirectedPathFromTo hQ hba, hper⟩
      exact theoremD_claim6_part1 hloop hC hmax hxC hdegx hN hdegN hN_adj
        (hts_mod_inj idx₀ b hb_ne.symm) (hy_N idx₀) (hy_N b) hnba
    · have hl'1 : 1 ≤ l' := Nat.one_le_iff_ne_zero.mpr hl'0
      have hnowrap' : ∀ s : ℕ, 1 ≤ s → s ≤ l' → (s * q) % n ≠ 0 :=
        fun s hs1 hsl ↦ hnowrap s hs1 (by omega)
      obtain ⟨_, ha1_adj⟩ := ih hl'1 hnowrap'
      let a : Fin n := ⟨(l' * q) % n, Nat.mod_lt _ (by omega)⟩
      let b : Fin n := ⟨((l' + 1) * q) % n, Nat.mod_lt _ (by omega)⟩
      have ha_ne : a ≠ idx₀ := fun hEq ↦ hnowrap l' hl'1 (by omega) (congrArg Fin.val hEq)
      have hb_ne : b ≠ idx₀ := fun hEq ↦ hnowrap (l' + 1) (by omega) le_rfl (congrArg Fin.val hEq)
      have hper : (cycleSubpath C hC.ne_nil (ts a) (ts b)).length = r := by
        have h1 : (⟨(l' * q) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a := rfl
        have h2 : (⟨(l' * q + q) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b :=
          Fin.ext (by simp [b, Nat.succ_mul])
        simpa [h1, h2] using hperiod (l' * q)
      have hd_ab : cyclicDist m (ts a) (ts b) = r - 1 := by
        rw [cycleSubpath_length_cyclicDist] at hper; dsimp only [m]; omega
      have hab_mod : ts a % m ≠ ts b % m := fun hEq ↦ by
        have := (cyclicDist_eq_zero_iff hpos (ts a) (ts b)).mpr hEq; omega
      have hab_ne : a ≠ b := fun hEq ↦ hab_mod (congrArg (fun k ↦ ts k % m) hEq)
      have hd_ab_ge2 : 2 ≤ cyclicDist m (ts a) (ts b) := hdist_ge2 a b hab_ne
      have hd_ab_ne_a0 : cyclicDist m (ts a) (ts b) ≠ cyclicDist m (ts a) (ts idx₀) := by
        intro hEq
        have hm1 := mod_add_cyclicDist hpos (ts a) (ts b)
        have hm2 := mod_add_cyclicDist hpos (ts a) (ts idx₀)
        rw [hEq] at hm1
        exact hts_mod_inj b idx₀ hb_ne (hm1.symm.trans hm2)
      have hnba : ¬ D.Adj (y b) (y idx₀) := by
        intro hba
        rcases lt_or_gt_of_ne hd_ab_ne_a0 with hlt | hlt
        · let P := cycleSubpath C hC.ne_nil (ts a + 1) (ts b)
          have hP := cycleSubpath_isDirectedPathFromTo hC (ts a + 1) (ts b)
          have hd_a1_b : cyclicDist m (ts a + 1) (ts b) = cyclicDist m (ts a) (ts b) - 1 :=
            cyclicDist_succ_left hpos (ts a) (ts b) hab_mod
          have hd_a1_0 : cyclicDist m (ts a + 1) (ts idx₀) = cyclicDist m (ts a) (ts idx₀) - 1 :=
            cyclicDist_succ_left hpos (ts a) (ts idx₀) (hts_mod_inj a idx₀ ha_ne)
          have hy0_not_P : y idx₀ ∉ P := by
            have hd_a0_pos := cyclicDist_pos_of_ne hpos (hts_mod_inj a idx₀ ha_ne)
            dsimp [P, y]; rw [cycleGet_mem_cycleSubpath_iff hC.nodup hC.ne_nil]
            dsimp only [m] at hd_a1_b hd_a1_0 hlt hd_ab_ge2; omega
          have hP0 := isDirectedPathFromTo_append_of_adj
            (isDirectedPathFromTo_singleton D (y idx₀))
            hP (fun w hw1 hw2 ↦ hy0_not_P (List.mem_singleton.mp hw1 ▸ hw2)) ha1_adj
          have hcyc := isDirectedCycle_of_isDirectedPathFromTo hP0 hba
          have hlen : ([y idx₀] ++ P).length = r := by
            rw [List.length_append, List.length_singleton, cycleSubpath_length_cyclicDist]
            dsimp only [m] at hd_ab hd_a1_b; omega
          exact hno_r ⟨[y idx₀] ++ P, hcyc, hlen⟩
        · let P₁ := cycleSubpath C hC.ne_nil (ts idx₀ + 1) (ts b)
          let P₂ := cycleSubpath C hC.ne_nil (ts a + 1) (ts idx₀ + m - 1)
          have hP₁ := cycleSubpath_isDirectedPathFromTo hC (ts idx₀ + 1) (ts b)
          have hP₂ := cycleSubpath_isDirectedPathFromTo hC (ts a + 1) (ts idx₀ + m - 1)
          have hsp := cyclicDist_split hpos (ts a) (ts idx₀) (ts b) hlt.le
          have hd_0b_ge2 : 2 ≤ cyclicDist m (ts idx₀) (ts b) := hdist_ge2 idx₀ b hb_ne.symm
          have hd_0b_le : cyclicDist m (ts idx₀) (ts b) ≤ m - 2 := hdist_le idx₀ b hb_ne.symm
          have hd_a0_ge2 : 2 ≤ cyclicDist m (ts a) (ts idx₀) := hdist_ge2 a idx₀ ha_ne
          have hd_P₁ : cyclicDist m (ts idx₀ + 1) (ts b) = cyclicDist m (ts idx₀) (ts b) - 1 :=
            cyclicDist_succ_left hpos (ts idx₀) (ts b) (hts_mod_inj idx₀ b hb_ne.symm)
          have hd_P₂ : cyclicDist m (ts a + 1) (ts idx₀ + m - 1) =
              cyclicDist m (ts a) (ts idx₀) - 2 := by
            rw [cyclicDist_succ_left hpos (ts a) (ts idx₀ + m - 1) (hpred_ne idx₀ a).symm,
              cyclicDist_pred_right hpos (ts a) (ts idx₀) (hts_mod_inj a idx₀ ha_ne)]
            omega
          have hd_0a_sum := cyclicDist_add_symm hpos (hts_mod_inj idx₀ a ha_ne.symm)
          have hd_ab_lt : cyclicDist m (ts a) (ts b) < m := cyclicDist_lt hpos (ts a) (ts b)
          have h1_disj :
              cyclicDist m (ts idx₀ + 1) (ts b) < cyclicDist m (ts idx₀ + 1) (ts a + 1) := by
            rw [hd_P₁, cyclicDist_shift_one hpos]; omega
          have h2_disj :
              cyclicDist m (ts idx₀ + 1) (ts a + 1) +
                cyclicDist m (ts a + 1) (ts idx₀ + m - 1) < m := by
            rw [cyclicDist_shift_one hpos, hd_P₂]; omega
          have hdisj₁₂ := cycleSubpath_disjoint_of_cyclicDist hC.nodup hC.ne_nil h1_disj h2_disj
          have hx_not_P₁ : x ∉ P₁ := fun h ↦ hxC (cycleSubpath_subset hC.ne_nil _ _ x h)
          have hx_not_P₂ : x ∉ P₂ := fun h ↦ hxC (cycleSubpath_subset hC.ne_nil _ _ x h)
          have hy0_not_P₁ : y idx₀ ∉ P₁ := by
            dsimp [P₁, y]; rw [cycleGet_mem_cycleSubpath_iff hC.nodup hC.ne_nil, hd_P₁]
            have hmod : ts idx₀ % m = (ts idx₀ + 1 + (m - 1)) % m := by
              rw [show ts idx₀ + 1 + (m - 1) = ts idx₀ + m by omega, Nat.add_mod_right]
            rw [← cyclicDist_mod_right, hmod, cyclicDist_mod_right,
              cyclicDist_add_self hpos (ts idx₀ + 1) (m - 1) (by omega)]; omega
          have hy0_not_P₂ : y idx₀ ∉ P₂ := by
            dsimp [P₂, y]; rw [cycleGet_mem_cycleSubpath_iff hC.nodup hC.ne_nil, hd_P₂,
              cyclicDist_succ_left hpos (ts a) (ts idx₀) (hts_mod_inj a idx₀ ha_ne)]; omega
          have hxy₀ : x ≠ y idx₀ := fun hEq ↦ hxC (hEq ▸ cycleGet_mem C hC.ne_nil (ts idx₀))
          have hxP₁ := isDirectedPathFromTo_append_of_adj (isDirectedPathFromTo_singleton D x) hP₁
            (fun w hw1 hw2 ↦ hx_not_P₁ (List.mem_singleton.mp hw1 ▸ hw2)) (hprop idx₀).2
          have hyP₂ := isDirectedPathFromTo_append_of_adj
            (isDirectedPathFromTo_singleton D (y idx₀)) hP₂
            (fun w hw1 hw2 ↦ hy0_not_P₂ (List.mem_singleton.mp hw1 ▸ hw2)) ha1_adj
          have hdisj_all : List.Disjoint ([x] ++ P₁) ([y idx₀] ++ P₂) := by
            refine List.disjoint_append_right.mpr
              ⟨List.disjoint_append_left.mpr ⟨fun w hw1 hw2 ↦
                hxy₀ ((List.mem_singleton.mp hw1).symm.trans (List.mem_singleton.mp hw2)),
                fun w hw1 hw2 ↦ hy0_not_P₁ (List.mem_singleton.mp hw2 ▸ hw1)⟩,
               List.disjoint_append_left.mpr ⟨fun w hw1 hw2 ↦
                hx_not_P₂ (List.mem_singleton.mp hw1 ▸ hw2), hdisj₁₂⟩⟩
          have hPfull := isDirectedPathFromTo_append_of_adj hxP₁ hyP₂ hdisj_all hba
          have hcyc := isDirectedCycle_of_isDirectedPathFromTo hPfull (hprop idx₀).1
          have hlen : (([x] ++ P₁) ++ ([y idx₀] ++ P₂)).length = r := by
            dsimp only [P₁, P₂]
            dsimp only [m] at hd_P₁ hd_P₂ hd_0b_ge2 hd_a0_ge2 hsp hd_ab ⊢
            simp only [List.length_append, List.length_singleton,
              cycleSubpath_length_cyclicDist, hd_P₁, hd_P₂]
            omega
          exact hno_r ⟨([x] ++ P₁) ++ ([y idx₀] ++ P₂), hcyc, hlen⟩
      exact theoremD_claim6_part1 hloop hC hmax hxC hdegx hN hdegN hN_adj
        (hts_mod_inj idx₀ b hb_ne.symm) (hy_N idx₀) (hy_N b) hnba

/-- **Tournament-`N` contradiction** (`main.tex` lines 733–736): combining the repaired
`theoremD_claim6_part2` at `l₀ - 1` (where `l₀ ∈ [2, n]` is minimal with `(l₀ * q) % n = 0`)
with the period `r` subpath from `y_{(l₀ - 1)q}` to `y_0` yields a directed cycle of length `r`,
contradicting `hno_r`. -/
theorem tournament_N_contradiction {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    {N : Finset V} (hN : ∀ y : V, y ∈ N ↔ y ∈ C ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (hdegN : ∀ y ∈ N, D.degreeOn (by classical exact C.toFinset) y = C.length)
    (hN_adj : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → D.Adj u v ∨ D.Adj v u)
    {n q : ℕ} (hn2 : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (ts : Fin n → ℕ)
    (hts_mem : ∀ i : Fin n, ts i ∈ nonAdjCycleIndices D C hC.ne_nil x)
    (hts_inj : Function.Injective ts)
    {r : ℕ} (hr2 : 2 ≤ r) (hno_r : ¬ ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r)
    (hperiod : ∀ s : ℕ,
      (cycleSubpath C hC.ne_nil (ts ⟨s % n, Nat.mod_lt _ (by omega)⟩)
        (ts ⟨(s + q) % n, Nat.mod_lt _ (by omega)⟩)).length = r) :
    False := by
  classical
  let S : Finset ℕ := (Finset.Icc 2 n).filter fun l ↦ (l * q) % n = 0
  have hnS : n ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hn2, le_rfl⟩, Nat.mul_mod_right n q⟩
  let l₀ := S.min' ⟨n, hnS⟩
  have hl₀_mem := Finset.min'_mem S ⟨n, hnS⟩
  obtain ⟨hl₀_icc, hl₀_mod⟩ := Finset.mem_filter.mp hl₀_mem
  obtain ⟨hl₀_2, _⟩ := Finset.mem_Icc.mp hl₀_icc
  have hnowrap : ∀ s : ℕ, 1 ≤ s → s ≤ l₀ - 1 → (s * q) % n ≠ 0 := by
    intro s hs1 hsl hmod
    by_cases hs1' : s = 1
    · subst hs1'; rw [one_mul, Nat.mod_eq_of_lt hqn] at hmod; omega
    · have hs_mem : s ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hl₀_icc).2; omega⟩, hmod⟩
      have hle := Finset.min'_le S s hs_mem
      omega
  have hadj := (theoremD_claim6_part2 hloop hC hmax hxC hdegx hN hdegN hN_adj hn2 ts hts_mem
    hts_inj hr2 hno_r hperiod (by omega : 1 ≤ l₀ - 1) hnowrap).1
  have hper := hperiod ((l₀ - 1) * q)
  have hright_mod : (((l₀ - 1) * q + q) % n) = 0 := by
    rw [show (l₀ - 1) * q + q = l₀ * q by
      calc (l₀ - 1) * q + q = ((l₀ - 1) + 1) * q := by rw [Nat.add_mul, one_mul]
        _ = l₀ * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ l₀)]]
    exact hl₀_mod
  have hright_idx : (⟨((l₀ - 1) * q + q) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
      ⟨0, by omega⟩ := Fin.ext hright_mod
  rw [hright_idx] at hper
  have hQ := cycleSubpath_isDirectedPathFromTo hC
    (ts ⟨((l₀ - 1) * q) % n, Nat.mod_lt _ (by omega)⟩) (ts ⟨0, by omega⟩)
  exact hno_r ⟨cycleSubpath C hC.ne_nil
      (ts ⟨((l₀ - 1) * q) % n, Nat.mod_lt _ (by omega)⟩) (ts ⟨0, by omega⟩),
    isDirectedCycle_of_isDirectedPathFromTo hQ hadj, hper⟩

end ClaimSixRepaired

end Papers.arxiv_1911_05998
