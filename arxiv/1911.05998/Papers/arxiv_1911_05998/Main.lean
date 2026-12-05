module

public import Papers.arxiv_1911_05998.ClaimSix
public import Papers.arxiv_1911_05998.Periodicity
public import Papers.arxiv_1911_05998.StructuralParts

/-!
# Main Theorems and Corollaries (`arXiv:1911.05998`)

Top-level formalization of Samvel Kh. Darbinyan, *Cycles of many lengths in digraphs with
Meyniel-like condition* (`arXiv:1911.05998`, `main.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Statement IV of Theorem D (`theoremD_part4_case2`, `theoremD_part4`)**:
   completes the cycle-spectrum dichotomy across Case 1 and Case 2 (`|B_k| ≥ 2`, `n = 1`, and
   `n ≥ 2` split into non-adjacent pairs yielding
   `K^*_{\lfloor p/2 \rfloor, \lfloor p/2 \rfloor + 1}` vs tournament-`N` contradiction via
   `ClaimSix` and `Periodicity`).
2. **Full Theorem D (`theoremD`, `theoremD_exists_decomposition`)**:
   packages Statements I–IV together on any ordered strong-component decomposition of
   `D⟨V \ V(C)⟩` (deriving consecutive component arcs and boundary cycle attachments directly from
   the anti-ordering and strong connectivity).
3. **Minimum-Degree Corollary (`corollary_minTotalDegree`) and Thomassen's Theorem C
   (`thomassen_theoremC`)**:
   deduces both parts of the `δ(D) ≥ p - 1` corollary and Thomassen's structural theorem from
   Theorem D.
4. **Joint non-vacuity and sharpness witnesses**:
   concrete `5`-vertex intended-domain witnesses for Case 1 (`twoCliqueJoinApex 2 2`), the
   `2`-strongly connected complete bipartite exception (`completeBipartiteDigraph 2 3`), and a
   Case 2 unit-interval non-Hamiltonian `M_0`-digraph (`claim6CounterexampleDigraph`).

## Main declarations

- `Papers.arxiv_1911_05998.theoremD_part4_case2`
- `Papers.arxiv_1911_05998.theoremD_part4`
- `Papers.arxiv_1911_05998.theoremD`
- `Papers.arxiv_1911_05998.theoremD_exists_decomposition`
- `Papers.arxiv_1911_05998.corollary_minTotalDegree`
- `Papers.arxiv_1911_05998.thomassen_theoremC`
- `Papers.arxiv_1911_05998.theoremD_case1_nonvacuous`
- `Papers.arxiv_1911_05998.theoremD_bipartite_nonvacuous`
- `Papers.arxiv_1911_05998.theoremD_case2_cycles_nonvacuous`

## Source correspondence

- `main.tex` (`arXiv:1911.05998`):
  - Section 1 (`lines 94–95`): `thomassen_theoremC` (Theorem C).
  - Section 1 (`lines 108–135`) and Section 4 (`lines 600–736`):
    `theoremD_part4_case2`, `theoremD_part4`, `theoremD`, `theoremD_exists_decomposition`
    (Theorem D, Statements I–IV).
  - Section 4 (`lines 739–744`): `corollary_minTotalDegree` (Corollary).

## Formalization notes

- None in `Main.lean` itself; the Claim 6(ii) statement discrepancy (`main.tex` line 700) is
  disproved and repaired in `Papers/arxiv_1911_05998/ClaimSix.lean`.
-/

public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation

section Helpers

variable {V : Type*}

private lemma list_getElem_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) :
    l[i]'hi = l[j]'hj := by subst h; rfl

private lemma cyclic_shift_inj {n : ℕ} (k : ℕ) :
    Function.Injective fun i : Fin n ↦ (k + i.val) % n := by
  intro i j hEq
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
  have h1 : ((k + i.val) % n + (n - k % n)) % n =
      ((k + j.val) % n + (n - k % n)) % n :=
    congrArg (fun x ↦ (x + (n - k % n)) % n) hEq
  have hsimp : ∀ t : Fin n, ((k + t.val) % n + (n - k % n)) % n = t.val := fun t ↦ by
    rw [Nat.mod_add_mod, show k + t.val + (n - k % n) = t.val + (k - k % n + n) by
        have := Nat.mod_le k n; have := Nat.mod_lt k hn; omega,
      show k - k % n + n = n * (k / n + 1) by
        have hdiv := Nat.div_add_mod k n; rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
  rw [hsimp i, hsimp j] at h1
  exact Fin.ext h1

private lemma attach_step_and_ends [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v) :
    (∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y) ∧
    (∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u) ∧
    (∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, ∃ y ∈ C, D.Adj v y) := by
  classical
  have hmem_uniq : ∀ {v : V} {i j : Fin h}, v ∈ A_part i → v ∈ A_part j → i = j := by
    intro v i j hi hj; by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hi hj
  have hC_to_A0 : ∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u := by
    let S : Set V := (A_part ⟨0, hh⟩ : Set V)ᶜ
    have hSne : S.Nonempty := ⟨C.head hC.ne_nil, fun hmem ↦
      (hpart_mem _).mpr ⟨⟨0, hh⟩, hmem⟩ (List.head_mem hC.ne_nil)⟩
    have hSnu : S ≠ Set.univ := fun huniv ↦ by
      obtain ⟨u₀, hu₀⟩ := hAne ⟨0, hh⟩
      have hu₀S : u₀ ∈ S := huniv ▸ Set.mem_univ _
      exact hu₀S hu₀
    obtain ⟨x, hxS, u, huS, hxu⟩ := hstrong.exists_adj_mem_notMem hSne hSnu
    have huA0 : u ∈ A_part ⟨0, hh⟩ := by by_contra h; exact huS h
    have hxC : x ∈ C := by
      by_contra hxA
      obtain ⟨j, hj⟩ := (hpart_mem x).mp hxA
      have hj0 : (⟨0, hh⟩ : Fin h) < j := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦
        hxS ((Fin.ext h0.symm : ⟨0, hh⟩ = j) ▸ hj))
      exact hno_back ⟨0, hh⟩ j hj0 x hj u huA0 hxu
    exact ⟨x, hxC, u, huA0, hxu⟩
  have hAh_to_C : ∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩,
      ∃ y ∈ C, D.Adj v y := by
    let last : Fin h := ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩
    obtain ⟨v₀, hv₀⟩ := hAne last
    have hne : (A_part last : Set V) ≠ Set.univ := fun hEq ↦ by
      have : C.head hC.ne_nil ∈ (A_part last : Set V) := hEq ▸ trivial
      exact (hpart_mem _).mpr ⟨last, this⟩ (List.head_mem hC.ne_nil)
    obtain ⟨v, hv, y, hy_not, hvy⟩ := hstrong.exists_adj_mem_notMem ⟨v₀, hv₀⟩ hne
    refine ⟨v, hv, y, by_contra fun hyC ↦ ?_, hvy⟩
    obtain ⟨j, hj⟩ := (hpart_mem y).mp hyC
    have hj_lt : j < last := Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt j.isLt)
      fun hEq ↦ hy_not ((Fin.ext hEq : j = last) ▸ hj))
    exact hno_back j last hj_lt v hv y hj hvy
  have hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y := by
    intro i hi
    have hham := hasDirectedHamiltonPath_induce_sdiff hloop hnotHam hC hmax hmey
    obtain ⟨_, ψ, hψ⟩ := hasDirectedHamiltonPath_iff.mp hham
    let nA := Fintype.card {v : V | v ∉ C}
    let compOf : Fin nA → Fin h := fun t ↦ ((hpart_mem (ψ t).1).mp (ψ t).2).choose
    have hcompOf_mem : ∀ t : Fin nA, (ψ t).1 ∈ A_part (compOf t) :=
      fun t ↦ ((hpart_mem (ψ t).1).mp (ψ t).2).choose_spec
    have hmono : ∀ t₁ t₂ : Fin nA, t₁.val ≤ t₂.val → compOf t₁ ≤ compOf t₂ := by
      intro t₁ t₂ hle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      suffices ∀ (k : ℕ) (a : ℕ) (ha : a + k < nA),
          compOf ⟨a, by omega⟩ ≤ compOf ⟨a + k, ha⟩ by
        have h' := this d t₁.val (by omega)
        have ht₂ : (⟨t₁.val + d, by omega⟩ : Fin nA) = t₂ := Fin.ext hd.symm
        rwa [← ht₂]
      intro k; induction k with
      | zero => intro a ha; exact le_rfl
      | succ k ih =>
        intro a ha
        have ih' := ih a (by omega)
        have hadj : D.Adj (ψ ⟨a + k, by omega⟩).1 (ψ ⟨a + k + 1, ha⟩).1 :=
          induce_adj.mp (hψ (a + k) ha)
        have hle_step : compOf ⟨a + k, by omega⟩ ≤ compOf ⟨a + k + 1, ha⟩ := by
          by_contra hlt
          exact hno_back _ _ (lt_of_not_ge hlt) _ (hcompOf_mem ⟨a + k, by omega⟩)
            _ (hcompOf_mem ⟨a + k + 1, ha⟩) hadj
        exact le_trans ih' hle_step
    have hex_comp : ∀ k : Fin h, ∃ t : Fin nA, compOf t = k := fun k ↦ by
      obtain ⟨u, hu⟩ := hAne k
      have huC : u ∉ C := (hpart_mem u).mpr ⟨k, hu⟩
      refine ⟨ψ.symm ⟨u, huC⟩, hmem_uniq ?_ hu⟩
      simpa using hcompOf_mem (ψ.symm ⟨u, huC⟩)
    obtain ⟨t₁, ht₁⟩ := hex_comp i
    obtain ⟨t₂, ht₂⟩ := hex_comp ⟨i.val + 1, hi⟩
    let S : Finset (Fin nA) := Finset.univ.filter fun t ↦ compOf t ≤ i
    have ht₁S : t₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₁ ▸ le_rfl⟩
    let t₀ := S.max' ⟨t₁, ht₁S⟩
    have ht₀_le : compOf t₀ ≤ i := (Finset.mem_filter.mp (Finset.max'_mem S ⟨t₁, ht₁S⟩)).2
    have ht₀_eq : compOf t₀ = i := by
      have h12 : t₁ ≤ t₀ := Finset.le_max' S t₁ ht₁S
      exact le_antisymm ht₀_le (ht₁ ▸ hmono t₁ t₀ (Fin.le_def.mp h12))
    have ht₀_lt_t₂ : t₀.val < t₂.val := by
      by_contra hge
      have := hmono t₂ t₀ (Nat.le_of_not_gt hge)
      rw [ht₀_eq, ht₂] at this; exact absurd (Fin.le_def.mp this) (by dsimp; omega)
    let t₀' : Fin nA := ⟨t₀.val + 1, by omega⟩
    have ht₀'_notS : t₀' ∉ S := fun hm ↦ by
      have := Fin.le_def.mp (Finset.le_max' S t₀' hm)
      dsimp [t₀'] at this; omega
    have hi_lt_t₀' : i < compOf t₀' :=
      lt_of_not_ge fun hle ↦ ht₀'_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have ht₀'_le_t₂ : compOf t₀' ≤ ⟨i.val + 1, hi⟩ :=
      ht₂ ▸ hmono t₀' t₂ (by dsimp [t₀']; omega)
    have ht₀'_eq : compOf t₀' = ⟨i.val + 1, hi⟩ :=
      Fin.ext (show (compOf t₀').val = i.val + 1 from by
        have h1 : i.val < (compOf t₀').val := Fin.lt_def.mp hi_lt_t₀'
        have h2 : (compOf t₀').val ≤ i.val + 1 := Fin.le_def.mp ht₀'_le_t₂
        omega)
    have hadj : D.Adj (ψ t₀).1 (ψ t₀').1 := induce_adj.mp (hψ t₀.val t₀'.isLt)
    exact ⟨(ψ t₀).1, ht₀_eq ▸ hcompOf_mem t₀, (ψ t₀').1, ht₀'_eq ▸ hcompOf_mem t₀', hadj⟩
  exact ⟨hstep, hC_to_A0, hAh_to_C⟩

end Helpers

/-! ### Statement IV and Full Theorem D (`main.tex` lines 108–135, 600–744) -/

section MainTheorems

variable {V : Type*}

/-- Completes the Case 2 cycle-length dichotomy for an attachment decomposition: either `D`
contains directed cycles of every length `r ∈ [2, |C|]`, or `|V|` is odd and `D` is isomorphic to
the complete bipartite digraph `K^*_{\lfloor p/2 \rfloor, \lfloor p/2 \rfloor + 1}`. -/
theorem theoremD_part4_case2 [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b) :
    (∀ r : ℕ, 2 ≤ r → r ≤ C.length → ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r) ∨
      (Odd (Fintype.card V) ∧
        IsIso D (completeBipartiteDigraph (Fintype.card V / 2) (Fintype.card V / 2 + 1))) := by
  classical
  by_cases hB2 : ∃ k : Fin h, 2 ≤ (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length
  · exact .inl (theoremD_part4_of_two_le_card_B hdec hB2)
  · obtain ⟨hh, hmax, _, _, hloop, _, hAne, _, _, _, _, _, _, _, _, hBpos, _⟩ :=
      isAttachmentDecomp_iff.mp hdec
    have hB1 : ∀ k : Fin h, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1 :=
      fun k ↦ by have h1 := hBpos k; have h2 : ¬ (2 ≤ (cycleOpenBetween C hC.ne_nil
        (idx_a k) (idx_b k)).length) := fun hk ↦ hB2 ⟨k, hk⟩; omega
    let k₀ : Fin h := ⟨0, hh⟩
    obtain ⟨x, hx⟩ := hAne k₀
    have hts_ne := nonAdjCycleIndices_nonempty hdec hB1 rfl hx
    set ts := nonAdjCycleIndices D C hC.ne_nil x
    by_cases hn1 : ts.length = 1
    · exact .inl (theoremD_part4_of_n_eq_one hdec hB1 rfl hx hn1)
    · have hts2 : 2 ≤ ts.length := by have := List.length_pos_iff.mpr hts_ne; omega
      by_cases hcycles :
          ∀ r : ℕ, 2 ≤ r → r ≤ C.length → ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r
      · exact .inl hcycles
      · push Not at hcycles
        obtain ⟨r, hr2, hrC, hno_r⟩ := hcycles
        have hno_r' : ¬ ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r :=
          fun ⟨C', hC', hlen⟩ ↦ hno_r C' hC' hlen
        have hrm : r ≤ C.length - 1 := by
          have hr_ne : r ≠ C.length := fun hEq ↦ hno_r C hC hEq.symm
          omega
        by_cases hnonadj : ∃ t₁ ∈ ts, ∃ t₂ ∈ ts, t₁ ≠ t₂ ∧
            ¬ D.Adj (cycleGet C hC.ne_nil t₁) (cycleGet C hC.ne_nil t₂) ∧
            ¬ D.Adj (cycleGet C hC.ne_nil t₂) (cycleGet C hC.ne_nil t₁)
        · exact .inr (nonadj_pair_case_of_unitInterval hdec hB1 rfl hx hts2 hr2 hrm hno_r'
            hnonadj)
        · exfalso
          obtain ⟨_, hxC, hdegx, _⟩ := unit_interval_x_degree hdec hB1 rfl hx
          let N : Finset V := ts.toFinset.image (cycleGet C hC.ne_nil)
          have hN_iff : ∀ y : V, y ∈ N ↔ y ∈ C ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x := fun y ↦ by
            simp only [N, Finset.mem_image, List.mem_toFinset]
            exact ⟨fun ⟨t, ht, hEq⟩ ↦
                ⟨hEq ▸ cycleGet_mem C hC.ne_nil t,
                  hEq ▸ ((mem_nonAdjCycleIndices hC.ne_nil).mp ht).2⟩,
              fun ⟨hyC, hna⟩ ↦ by
                obtain ⟨t, ht, hEq⟩ := List.getElem_of_mem hyC
                have hgt : cycleGet C hC.ne_nil t = y := by
                  simp only [cycleGet_def, Nat.mod_eq_of_lt ht]
                  exact hEq
                exact ⟨t, (mem_nonAdjCycleIndices hC.ne_nil).mpr ⟨ht, hgt.symm ▸ hna⟩, hgt⟩⟩
          have hdegN : ∀ y ∈ N, D.degreeOn C.toFinset y = C.length := fun y hy ↦ by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
            exact (unit_interval_eq20 hdec hB1 rfl hx (List.mem_toFinset.mp ht)).1
          have hN_adj : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → D.Adj u v ∨ D.Adj v u := by
            intro u hu v hv huv
            obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hv
            have ht₁' := List.mem_toFinset.mp ht₁
            have ht₂' := List.mem_toFinset.mp ht₂
            have ht_ne : t₁ ≠ t₂ := fun hEq ↦ huv (congrArg _ hEq)
            by_contra hnot; push Not at hnot
            exact hnonadj ⟨t₁, ht₁', t₂, ht₂', ht_ne, hnot.1, hnot.2⟩
          have hcuts := hasGapCuts_of_unitInterval hdec hB1 rfl hx
          rcases periodicity_primal_or_reverse hloop hC hts2 hcuts with
              ⟨k_max, hk_max⟩ | ⟨k_max, hk_max⟩
          · obtain ⟨q, hq1, hqn, _, _, _, hper⟩ := periodicity_of_max_first_half hloop hC hmax hxC
              hdegx hts2 hcuts k_max hk_max hr2 hrm hno_r'
            let ts_shift : Fin ts.length → ℕ :=
              fun i ↦ ts[(k_max.val + i.val) % ts.length]'(Nat.mod_lt _ (by omega))
            have hts_mem : ∀ i : Fin ts.length, ts_shift i ∈ ts := fun i ↦ List.getElem_mem _
            have hts_inj : Function.Injective ts_shift := fun i j hEq ↦
              cyclic_shift_inj k_max.val ((List.Nodup.getElem_inj_iff
                (nonAdjCycleIndices_nodup D C hC.ne_nil x)).mp hEq)
            have hperiod : ∀ s : ℕ,
                (cycleSubpath C hC.ne_nil (ts_shift ⟨s % ts.length, Nat.mod_lt _ (by omega)⟩)
                  (ts_shift ⟨(s + q) % ts.length, Nat.mod_lt _ (by omega)⟩)).length = r := by
              intro s
              have hper_s := hper s
              have h1 : ts_shift ⟨s % ts.length, Nat.mod_lt _ (by omega)⟩ =
                  ts[(k_max.val + s) % ts.length]'(Nat.mod_lt _ (by omega)) :=
                list_getElem_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                  (Nat.add_mod_mod _ _ _)
              have h2 : ts_shift ⟨(s + q) % ts.length, Nat.mod_lt _ (by omega)⟩ =
                  ts[(k_max.val + s + q) % ts.length]'(Nat.mod_lt _ (by omega)) :=
                list_getElem_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by
                  rw [Nat.add_mod_mod, Nat.add_assoc])
              rwa [h1, h2]
            exact tournament_N_contradiction hloop hC hmax hxC hdegx hN_iff hdegN hN_adj hts2
              hq1 hqn ts_shift hts_mem hts_inj hr2 hno_r' hperiod
          · let D_rev := D.reverse
            let C_rev := C.reverse
            have hCrev : D_rev.IsDirectedCycle C_rev := isDirectedCycle_reverse_iff.mpr hC
            let ts_rev := nonAdjCycleIndices D_rev C_rev hCrev.ne_nil x
            have hloop_rev : D_rev.IsLoopless := fun v hv ↦ hloop v hv
            have hmax_rev : ∀ C' : List V, D_rev.IsDirectedCycle C' → C'.length ≤ C_rev.length :=
              fun C' hC' ↦ by
                obtain ⟨C'', hC'', hlen''⟩ := exists_isDirectedCycle_length_reverse_iff.mp
                  ⟨C', hC', rfl⟩
                have hle := hmax C'' hC''
                simpa [C_rev, hlen''] using hle
            have hxC_rev : x ∉ C_rev := by simpa [C_rev] using hxC
            have hdegx_rev : D_rev.degreeOn C_rev.toFinset x = C_rev.length := by
              simpa [D_rev, C_rev] using hdegx
            have hts2_rev : 2 ≤ ts_rev.length := by
              change 2 ≤ (nonAdjCycleIndices D.reverse C.reverse hCrev.ne_nil x).length
              rw [nonAdjCycleIndices_reverse_length]; exact hts2
            have hcuts_rev := hasGapCuts_reverse hloop hC hts_ne hcuts
            have hrm_rev : r ≤ C_rev.length - 1 := by simpa [C_rev] using hrm
            have hno_r_rev : ¬ ∃ C' : List V, D_rev.IsDirectedCycle C' ∧ C'.length = r := by
              rintro ⟨C', hC', hlen'⟩
              obtain ⟨C'', hC'', hlen''⟩ := exists_isDirectedCycle_length_reverse_iff.mp
                ⟨C', hC', hlen'⟩
              exact hno_r C'' hC'' hlen''
            have hN_rev : ∀ y : V, y ∈ N ↔ y ∈ C_rev ∧ ¬ D_rev.Adj x y ∧ ¬ D_rev.Adj y x := by
              intro y; rw [hN_iff y]; simp [D_rev, C_rev, and_comm]
            have hdegN_rev : ∀ y ∈ N, D_rev.degreeOn C_rev.toFinset y = C_rev.length :=
              fun y hy ↦ by simpa [D_rev, C_rev] using hdegN y hy
            have hN_adj_rev : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → D_rev.Adj u v ∨ D_rev.Adj v u :=
              fun u hu v hv huv ↦ (hN_adj u hu v hv huv).symm
            obtain ⟨q, hq1, hqn, _, _, _, hper⟩ := periodicity_of_max_first_half hloop_rev hCrev
              hmax_rev hxC_rev hdegx_rev hts2_rev hcuts_rev k_max hk_max hr2 hrm_rev hno_r_rev
            let ts_shift : Fin ts_rev.length → ℕ :=
              fun i ↦ ts_rev[(k_max.val + i.val) % ts_rev.length]'(Nat.mod_lt _ (by omega))
            have hts_mem : ∀ i : Fin ts_rev.length, ts_shift i ∈ ts_rev :=
              fun i ↦ List.getElem_mem _
            have hts_inj : Function.Injective ts_shift := fun i j hEq ↦
              cyclic_shift_inj k_max.val ((List.Nodup.getElem_inj_iff
                (nonAdjCycleIndices_nodup D_rev C_rev hCrev.ne_nil x)).mp hEq)
            have hperiod : ∀ s : ℕ,
                (cycleSubpath C_rev hCrev.ne_nil
                  (ts_shift ⟨s % ts_rev.length, Nat.mod_lt _ (by omega)⟩)
                  (ts_shift ⟨(s + q) % ts_rev.length, Nat.mod_lt _ (by omega)⟩)).length = r := by
              intro s
              have hper_s := hper s
              have h1 : ts_shift ⟨s % ts_rev.length, Nat.mod_lt _ (by omega)⟩ =
                  ts_rev[(k_max.val + s) % ts_rev.length]'(Nat.mod_lt _ (by omega)) :=
                list_getElem_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                  (Nat.add_mod_mod _ _ _)
              have h2 : ts_shift ⟨(s + q) % ts_rev.length, Nat.mod_lt _ (by omega)⟩ =
                  ts_rev[(k_max.val + s + q) % ts_rev.length]'(Nat.mod_lt _ (by omega)) :=
                list_getElem_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by
                  rw [Nat.add_mod_mod, Nat.add_assoc])
              rwa [h1, h2]
            exact tournament_N_contradiction hloop_rev hCrev hmax_rev hxC_rev hdegx_rev hN_rev
              hdegN_rev hN_adj_rev hts2_rev hq1 hqn ts_shift hts_mem hts_inj hr2 hno_r_rev
              hperiod

/-- Cycle-spectrum characterization for every strongly connected non-Hamiltonian loopless
digraph `D` satisfying Meyniel's condition `M_0` with longest cycle `C`: either `D` contains
directed cycles of every length `r ∈ [2, |C|]`, or `|V|` is odd and `D` is isomorphic to
`K^*_{\lfloor p/2 \rfloor, \lfloor p/2 \rfloor + 1}`. -/
theorem theoremD_part4 [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0) :
    (∀ r : ℕ, 2 ≤ r → r ≤ C.length → ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r) ∨
      (Odd (Fintype.card V) ∧
        IsIso D (completeBipartiteDigraph (Fintype.card V / 2) (Fintype.card V / 2 + 1))) := by
  by_cases hcase1 : ∃! x : V, x ∈ C ∧ ∃ z : V, z ∉ C ∧ (D.Adj x z ∨ D.Adj z x)
  · exact .inl fun r hr2 hrC ↦ theoremD_case1_cycles hloop hnotHam hC hmax hmey hcase1 hr2 hrC
  · obtain ⟨h, hh, A_part, hAne, hpart_mem, hdisj, hsc, hno_back, hstep, hC_to_A0, hAh_to_C⟩ :=
      exists_scc_anti_order_sdiff hloop hstrong hnotHam hC hmax hmey
    obtain ⟨_, _, hdec⟩ := exists_attachmentDecomp_case2 hloop hstrong hnotHam hC hmax hmey hh
      hAne hpart_mem hdisj hsc hno_back hstep hC_to_A0 hAh_to_C
      (exists_two_adj_cycle_sdiff hloop hstrong hnotHam hC hmax hmey hcase1)
    exact theoremD_part4_case2 hdec

/-- Combined formalization of all four structural and cycle-spectrum statements for a strongly
connected non-Hamiltonian loopless `M_0`-digraph `D` relative to a longest cycle `C` and any
anti-ordered strong-component decomposition `A_part` of `D⟨V \ V(C)⟩`. -/
theorem theoremD [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v) :
    ((∀ u : V, u ∉ C → ∀ v : V, v ∉ C → u ≠ v → D.Adj u v ∨ D.Adj v u) ∧
      (∀ z : V, z ∉ C → D.totalDegree z ≤ Fintype.card V - 1) ∧
      (∀ k : Fin h, D.IsCompleteOn (A_part k : Set V))) ∧
    (¬ IsIso D (twoCliqueJoinApex (Fintype.card V - C.length) (C.length - 1)) →
      ∃ idx_a idx_b : Fin h → ℕ, IsAttachmentDecomp D hC h A_part idx_a idx_b) ∧
    (IsKStronglyConnected D 2 → IsTransitiveTournament (D.induce {v : V | v ∉ C})) ∧
    ((∀ r : ℕ, 2 ≤ r → r ≤ C.length → ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r) ∨
      (Odd (Fintype.card V) ∧
        IsIso D (completeBipartiteDigraph (Fintype.card V / 2) (Fintype.card V / 2 + 1)))) := by
  obtain ⟨hstep, hC_to_A0, hAh_to_C⟩ := attach_step_and_ends hloop hstrong hnotHam hC hmax hmey
    hh hAne hpart_mem hdisj hno_back
  refine ⟨theoremD_part1 hloop hstrong hnotHam hC hmax hmey hh hAne hpart_mem hdisj hsc hno_back
      hstep hC_to_A0 hAh_to_C,
    fun hnotIso ↦ theoremD_part2_exists hloop hstrong hnotHam hC hmax hmey hnotIso hh hAne
      hpart_mem hdisj hsc hno_back hstep hC_to_A0 hAh_to_C,
    fun h2sc ↦ theoremD_part3_of_isKStronglyConnected hloop hstrong hnotHam hC hmax hmey h2sc,
    theoremD_part4 hloop hstrong hnotHam hC hmax hmey⟩

/-- Existence form constructing an anti-ordered strong-component partition of `D⟨V \ V(C)⟩`
satisfying all four statements (including the full unpacked `theoremD_part2` properties) for any
strongly connected non-Hamiltonian loopless `M_0`-digraph `D` with longest cycle `C`. -/
theorem theoremD_exists_decomposition [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0) :
    ∃ (h : ℕ) (A_part : Fin h → Finset V),
      1 ≤ h ∧
      (∀ i : Fin h, (A_part i).Nonempty) ∧
      (∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i) ∧
      Pairwise (Disjoint on A_part) ∧
      (∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected) ∧
      (∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v) ∧
      (∀ u : V, u ∉ C → ∀ v : V, v ∉ C → u ≠ v → D.Adj u v ∨ D.Adj v u) ∧
      (∀ z : V, z ∉ C → D.totalDegree z ≤ Fintype.card V - 1) ∧
      (∀ k : Fin h, D.IsCompleteOn (A_part k : Set V)) ∧
      (¬ IsIso D (twoCliqueJoinApex (Fintype.card V - C.length) (C.length - 1)) →
        ∃ idx_a idx_b : Fin h → ℕ, IsAttachmentDecomp D hC h A_part idx_a idx_b) ∧
      (IsKStronglyConnected D 2 → IsTransitiveTournament (D.induce {v : V | v ∉ C})) ∧
      ((∀ r : ℕ, 2 ≤ r → r ≤ C.length → ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r) ∨
        (Odd (Fintype.card V) ∧
          IsIso D (completeBipartiteDigraph (Fintype.card V / 2)
            (Fintype.card V / 2 + 1)))) := by
  obtain ⟨h, hh, A_part, hAne, hpart_mem, hdisj, hsc, hno_back, _⟩ :=
    exists_scc_anti_order_sdiff hloop hstrong hnotHam hC hmax hmey
  obtain ⟨⟨h1, h2, h3⟩, hp2, hp3, hp4⟩ := theoremD hloop hstrong hnotHam hC hmax hmey hh hAne
    hpart_mem hdisj hsc hno_back
  exact ⟨h, A_part, hh, hAne, hpart_mem, hdisj, hsc, hno_back, h1, h2, h3, hp2, hp3, hp4⟩

/-- Minimum-degree corollary: every strongly connected non-Hamiltonian loopless digraph `D` of
order `p` with `δ(D) ≥ p - 1` and longest cycle `C` contains directed cycles of every length
`r ∈ [2, |C|]` unless `p` is odd and `D ≅ K^*_{\lfloor p/2 \rfloor, \lfloor p/2 \rfloor + 1}`,
and if `D` is `2`-strongly connected then `D⟨V \ V(C)⟩` is a transitive tournament. -/
theorem corollary_minTotalDegree [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle)
    (hdeg : Fintype.card V - 1 ≤ D.minTotalDegree)
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length) :
    ((∀ r : ℕ, 2 ≤ r → r ≤ C.length → ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r) ∨
      (Odd (Fintype.card V) ∧
        IsIso D (completeBipartiteDigraph (Fintype.card V / 2) (Fintype.card V / 2 + 1)))) ∧
    (IsKStronglyConnected D 2 → IsTransitiveTournament (D.induce {v : V | v ∉ C})) := by
  have : Nonempty V := ⟨C.head hC.ne_nil⟩
  have hmey := hasMeynielCondition_zero_of_minTotalDegree hdeg
  exact ⟨theoremD_part4 hloop hstrong hnotHam hC hmax hmey,
    theoremD_part3_of_isKStronglyConnected hloop hstrong hnotHam hC hmax hmey⟩

/-- Thomassen's structural characterization of strongly connected non-Hamiltonian loopless
digraphs `D` of order `p` with minimum degree at least `p - 1` and longest cycle `S`: vertices
outside `S` are pairwise adjacent and all have total degree `p - 1` in `D`, every strongly
connected subset (and in particular every strong component) of `D⟨V \ V(S)⟩` is complete, and
when `D` is `2`-strongly connected there exists a longest cycle whose complement induces a
transitive tournament. -/
theorem thomassen_theoremC [Fintype V] {D : Digraph V} {S : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle)
    (hdeg : Fintype.card V - 1 ≤ D.minTotalDegree)
    (hS : D.IsDirectedCycle S)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ S.length) :
    (∀ u : V, u ∉ S → ∀ v : V, v ∉ S → u ≠ v → D.Adj u v ∨ D.Adj v u) ∧
    (∀ z : V, z ∉ S → D.totalDegree z = Fintype.card V - 1) ∧
    (∀ K : Finset V, (∀ z ∈ K, z ∉ S) →
      (D.induce (K : Set V)).IsStronglyConnected → D.IsCompleteOn (K : Set V)) ∧
    (IsKStronglyConnected D 2 → ∃ S' : List V, D.IsDirectedCycle S' ∧
      (∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ S'.length) ∧
      IsTransitiveTournament (D.induce {v : V | v ∉ S'})) := by
  have : Nonempty V := ⟨S.head hS.ne_nil⟩
  have hmey := hasMeynielCondition_zero_of_minTotalDegree hdeg
  obtain ⟨h, A_part, hh, hAne, hpart_mem, hdisj, _, hno_back, h1, h2, h3, _, hp3, _⟩ :=
    theoremD_exists_decomposition hloop hstrong hnotHam hS hmax hmey
  refine ⟨h1, fun z hzS ↦ Nat.le_antisymm (h2 z hzS) (hdeg.trans (D.minTotalDegree_le z)),
    fun K hKS hKsc u hu v hv huv ↦ ?_, fun h2sc ↦ ⟨S, hS, hmax, hp3 h2sc⟩⟩
  obtain ⟨ku, hku⟩ := (hpart_mem u).mp (hKS u hu)
  obtain ⟨kv, hkv⟩ := (hpart_mem v).mp (hKS v hv)
  have hlift : ∀ x y : ↑(K : Set V),
      ReflTransGen (D.induce (K : Set V)).Adj x y →
      ∀ {ix iy : Fin h}, x.1 ∈ A_part ix → y.1 ∈ A_part iy → ix ≤ iy := by
    intro x y hxy
    induction hxy with
    | refl =>
      intro ix iy hx hy
      have hEq : ix = iy := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) hx hy
      exact hEq ▸ le_rfl
    | @tail a b hab hbc ih =>
      intro ix ib hx hb
      obtain ⟨ia, ha⟩ := (hpart_mem a.1).mp (hKS a.1 a.2)
      have h1 : ix ≤ ia := ih hx ha
      have h2 : ia ≤ ib := by
        by_contra hlt
        exact hno_back ib ia (lt_of_not_ge hlt) a.1 ha b.1 hb (induce_adj.mp hbc)
      exact le_trans h1 h2
  have hle₁ := hlift ⟨u, hu⟩ ⟨v, hv⟩ (hKsc ⟨u, hu⟩ ⟨v, hv⟩) hku hkv
  have hle₂ := hlift ⟨v, hv⟩ ⟨u, hu⟩ (hKsc ⟨v, hv⟩ ⟨u, hu⟩) hkv hku
  have hk_eq : ku = kv := le_antisymm hle₁ hle₂
  exact h3 ku hku (hk_eq ▸ hkv) huv

end MainTheorems

/-! ### Joint Non-Vacuity and Sharpness Witnesses (`main.tex` lines 94–135, 739–744) -/

section NonVacuity

private lemma card_twoCliqueJoinApex_filter_eq (x : (Fin 2 ⊕ Fin 2) ⊕ Unit)
    (hx : x = .inl (.inl 0) ∨ x = .inl (.inl 1) ∨ x = .inl (.inr 0) ∨ x = .inl (.inr 1)) :
    (twoCliqueJoinApex 2 2).totalDegree x = 4 := by
  classical
  rw [totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter]
  rcases hx with rfl | rfl | rfl | rfl
  · have hS : Finset.univ.filter (fun w ↦ (twoCliqueJoinApex 2 2).Adj (.inl (.inl 0)) w) =
        {.inl (.inl 1), .inr ()} := by
      ext w; rcases w with (i | i) | ⟨⟩
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · simp [twoCliqueJoinApex_adj]
    have hT : Finset.univ.filter (fun w ↦ (twoCliqueJoinApex 2 2).Adj w (.inl (.inl 0))) =
        {.inl (.inl 1), .inr ()} := by
      ext w; rcases w with (i | i) | ⟨⟩
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · simp [twoCliqueJoinApex_adj]
    rw [hS, hT]; decide
  · have hS : Finset.univ.filter (fun w ↦ (twoCliqueJoinApex 2 2).Adj (.inl (.inl 1)) w) =
        {.inl (.inl 0), .inr ()} := by
      ext w; rcases w with (i | i) | ⟨⟩
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · simp [twoCliqueJoinApex_adj]
    have hT : Finset.univ.filter (fun w ↦ (twoCliqueJoinApex 2 2).Adj w (.inl (.inl 1))) =
        {.inl (.inl 0), .inr ()} := by
      ext w; rcases w with (i | i) | ⟨⟩
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · simp [twoCliqueJoinApex_adj]
    rw [hS, hT]; decide
  · have hS : Finset.univ.filter (fun w ↦ (twoCliqueJoinApex 2 2).Adj (.inl (.inr 0)) w) =
        {.inl (.inr 1), .inr ()} := by
      ext w; rcases w with (i | i) | ⟨⟩
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · simp [twoCliqueJoinApex_adj]
    have hT : Finset.univ.filter (fun w ↦ (twoCliqueJoinApex 2 2).Adj w (.inl (.inr 0))) =
        {.inl (.inr 1), .inr ()} := by
      ext w; rcases w with (i | i) | ⟨⟩
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · simp [twoCliqueJoinApex_adj]
    rw [hS, hT]; decide
  · have hS : Finset.univ.filter (fun w ↦ (twoCliqueJoinApex 2 2).Adj (.inl (.inr 1)) w) =
        {.inl (.inr 0), .inr ()} := by
      ext w; rcases w with (i | i) | ⟨⟩
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · simp [twoCliqueJoinApex_adj]
    have hT : Finset.univ.filter (fun w ↦ (twoCliqueJoinApex 2 2).Adj w (.inl (.inr 1))) =
        {.inl (.inr 0), .inr ()} := by
      ext w; rcases w with (i | i) | ⟨⟩
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · fin_cases i <;> simp [twoCliqueJoinApex_adj]
      · simp [twoCliqueJoinApex_adj]
    rw [hS, hT]; decide

private lemma twoCliqueJoinApex_cycle_le_three {C' : List ((Fin 2 ⊕ Fin 2) ⊕ Unit)}
    (hC' : (twoCliqueJoinApex 2 2).IsDirectedCycle C') : C'.length ≤ 3 := by
  let D := twoCliqueJoinApex 2 2
  have hchain_side : ∀ {L : List ((Fin 2 ⊕ Fin 2) ⊕ Unit)}, L.IsChain D.Adj →
      (.inr () ∉ L) →
      (∀ w ∈ L, ∃ i : Fin 2, w = .inl (.inl i)) ∨
        (∀ w ∈ L, ∃ i : Fin 2, w = .inl (.inr i)) := by
    intro L hL hnot
    induction L with
    | nil => exact .inl fun _ hw ↦ (List.not_mem_nil hw).elim
    | cons a t ih =>
      have ha_ne : a ≠ .inr () := fun hEq ↦ hnot (hEq ▸ List.mem_cons_self)
      have hnot_t : .inr () ∉ t := fun hm ↦ hnot (List.mem_cons_of_mem _ hm)
      rcases t with _ | ⟨b, ts⟩
      · rcases a with (i | i) | ⟨⟩
        · exact .inl fun w hw ↦ (List.mem_singleton.mp hw).symm ▸ ⟨i, rfl⟩
        · exact .inr fun w hw ↦ (List.mem_singleton.mp hw).symm ▸ ⟨i, rfl⟩
        · exact (ha_ne rfl).elim
      · have hab := (List.isChain_cons_cons.mp hL).1
        rcases ih (List.isChain_cons_cons.mp hL).2 hnot_t with h1 | h2
        · obtain ⟨jb, hjb⟩ := h1 b List.mem_cons_self
          have ha_inl : ∃ ia : Fin 2, a = .inl (.inl ia) := by
            simp only [D, twoCliqueJoinApex_adj] at hab
            rcases a with (ia | ia) | ⟨⟩
            · exact ⟨ia, rfl⟩
            · rw [hjb] at hab; exact False.elim hab.2
            · exact (ha_ne rfl).elim
          exact .inl fun w hw ↦ (List.mem_cons.mp hw).elim (fun h ↦ h ▸ ha_inl) (h1 w)
        · obtain ⟨jb, hjb⟩ := h2 b List.mem_cons_self
          have ha_inr : ∃ ia : Fin 2, a = .inl (.inr ia) := by
            simp only [D, twoCliqueJoinApex_adj] at hab
            rcases a with (ia | ia) | ⟨⟩
            · rw [hjb] at hab; exact False.elim hab.2
            · exact ⟨ia, rfl⟩
            · exact (ha_ne rfl).elim
          exact .inr fun w hw ↦ (List.mem_cons.mp hw).elim (fun h ↦ h ▸ ha_inr) (h2 w)
  have hsame_side : ∀ {P : List ((Fin 2 ⊕ Fin 2) ⊕ Unit)}, D.IsDirectedPath P → P.Nodup →
      (.inr () ∉ P) → P.length ≤ 2 := by
    intro P hP hPnd hnot
    rcases hchain_side hP.isChain hnot with h1 | h2
    · have hsub : P.toFinset ⊆ {.inl (.inl 0), .inl (.inl 1)} := fun w hw ↦ by
        obtain ⟨i, rfl⟩ := h1 w (List.mem_toFinset.mp hw)
        fin_cases i <;> simp
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hPnd] at hc
      exact hc.trans Finset.card_le_two
    · have hsub : P.toFinset ⊆ {.inl (.inr 0), .inl (.inr 1)} := fun w hw ↦ by
        obtain ⟨i, rfl⟩ := h2 w (List.mem_toFinset.mp hw)
        fin_cases i <;> simp
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hPnd] at hc
      exact hc.trans Finset.card_le_two
  by_cases hmem : (.inr () : (Fin 2 ⊕ Fin 2) ⊕ Unit) ∈ C'
  · obtain ⟨R, hR, hRlen, _, hRlast⟩ := exists_isDirectedCycle_rotate_last hC' hmem
    have hRne := hR.ne_nil
    have hRpos := hR.isDirectedPath.length_pos
    have hdl_not : (.inr () : (Fin 2 ⊕ Fin 2) ⊕ Unit) ∉ R.dropLast := fun hm ↦ by
      have hnd := hR.nodup
      rw [← List.dropLast_append_getLast hRne] at hnd
      have hlast : R.getLast hRne = .inr () := by
        rw [List.getLast_eq_getElem]; exact hRlast hRpos
      rw [hlast] at hnd
      exact (List.nodup_append.mp hnd).2.2 (.inr ()) hm (.inr ()) (List.mem_singleton.mpr rfl) rfl
    rcases hdl : R.dropLast with _ | ⟨r₀, rs⟩
    · have hR1 : R.length = 1 := by
        have := congrArg List.length (List.dropLast_append_getLast hRne)
        rw [hdl] at this; simp at this; exact this.symm
      rw [← hRlen, hR1]; omega
    · have hdl_path : D.IsDirectedPath R.dropLast :=
        ⟨by simp [hdl], hR.nodup.sublist (List.dropLast_sublist R),
          hR.isChain.prefix (List.dropLast_prefix R)⟩
      have hle2 := hsame_side hdl_path hdl_path.nodup hdl_not
      have hlenR : R.length = R.dropLast.length + 1 := by
        rw [List.length_dropLast]; omega
      omega
  · exact (hsame_side hC'.isDirectedPath hC'.nodup hmem).trans (by omega)

/-- **Joint non-vacuity witness (Case 1, non-`2`-strongly connected)**: `twoCliqueJoinApex 2 2`
(`[(K_2 ∪ K_2) + K_1]^*` on `5` vertices) jointly satisfies every standing hypothesis of
`theoremD_exists_decomposition` and Case 1 (`C = [.inl (.inl 0), .inl (.inl 1), .inr ()]`,
`|A| = 2`, `¬ IsKStronglyConnected D 2`), confirming that `2`-strong connectivity in Statement III
is essential (`D⟨V \ V(C)⟩` is complete `K_2^*`, not a transitive tournament). -/
theorem theoremD_case1_nonvacuous :
    let D := twoCliqueJoinApex 2 2
    let C : List ((Fin 2 ⊕ Fin 2) ⊕ Unit) := [.inl (.inl 0), .inl (.inl 1), .inr ()]
    D.IsLoopless ∧ D.IsStronglyConnected ∧ ¬ D.HasDirectedHamiltonCycle ∧
      D.IsDirectedCycle C ∧ (∀ C', D.IsDirectedCycle C' → C'.length ≤ C.length) ∧
      D.HasMeynielCondition 0 ∧ ¬ IsKStronglyConnected D 2 ∧
      ¬ IsTransitiveTournament (D.induce {v | v ∉ C}) ∧
      (∀ r : ℕ, 2 ≤ r → r ≤ C.length → ∃ C', D.IsDirectedCycle C' ∧ C'.length = r) := by
  let D := twoCliqueJoinApex 2 2
  let C : List ((Fin 2 ⊕ Fin 2) ⊕ Unit) := [.inl (.inl 0), .inl (.inl 1), .inr ()]
  have hloop : D.IsLoopless := isLoopless_twoCliqueJoinApex 2 2
  have hstrong : D.IsStronglyConnected := fun u v ↦ by
    by_cases huv : u = v
    · exact huv ▸ .refl
    · by_cases hu : u = .inr ()
      · exact ReflTransGen.single ⟨huv, by subst hu; trivial⟩
      · by_cases hv : v = .inr ()
        · subst hv; exact ReflTransGen.single ⟨huv, by rcases u with (_ | _) | ⟨⟩ <;> trivial⟩
        · exact (ReflTransGen.single (show D.Adj u (.inr ()) from ⟨hu, by
            rcases u with (_ | _) | ⟨⟩ <;> trivial⟩)).tail
            ⟨Ne.symm hv, by rcases v with (_ | _) | ⟨⟩ <;> trivial⟩
  have hC : D.IsDirectedCycle C := by
    refine ⟨by decide, by decide, ?_, by simp [C, D, twoCliqueJoinApex_adj]⟩
    simp [C, D, twoCliqueJoinApex_adj]
  have hmax : ∀ C', D.IsDirectedCycle C' → C'.length ≤ C.length := fun C' hC' ↦
    (twoCliqueJoinApex_cycle_le_three hC').trans (by simp [C])
  have hnotHam : ¬ D.HasDirectedHamiltonCycle := by
    intro hham
    obtain ⟨C', hC', hlen⟩ :=
      exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
    have hle := hmax C' hC'
    have hcard : Fintype.card ((Fin 2 ⊕ Fin 2) ⊕ Unit) = 5 := by decide
    simp [C, hcard] at hle hlen; omega
  have hmey : D.HasMeynielCondition 0 := fun u v huv h1 h2 ↦ by
    have hcard : Fintype.card ((Fin 2 ⊕ Fin 2) ⊕ Unit) = 5 := by decide
    have hu_ne : u ≠ .inr () := fun hEq ↦ h1 ⟨huv, by subst hEq; trivial⟩
    have hv_ne : v ≠ .inr () := fun hEq ↦ h2 ⟨huv.symm, by subst hEq; trivial⟩
    have hmem : ∀ w : (Fin 2 ⊕ Fin 2) ⊕ Unit, w ≠ .inr () →
        w = .inl (.inl 0) ∨ w = .inl (.inl 1) ∨ w = .inl (.inr 0) ∨ w = .inl (.inr 1) := by
      rintro ((i | i) | ⟨⟩) hw
      · fin_cases i <;> simp
      · fin_cases i <;> simp
      · exact (hw rfl).elim
    have hdu := card_twoCliqueJoinApex_filter_eq u (hmem u hu_ne)
    have hdv := card_twoCliqueJoinApex_filter_eq v (hmem v hv_ne)
    rw [hcard, hdu, hdv]; omega
  have hnot2 : ¬ IsKStronglyConnected D 2 := not_isKStronglyConnected_two_twoCliqueJoinApex
    (by decide) (by decide)
  have hnot_tt : ¬ IsTransitiveTournament (D.induce {v | v ∉ C}) := by
    intro htt
    have htour := (isTransitiveTournament_iff.mp htt).1.isOriented
    have h0 : (.inl (.inr 0) : (Fin 2 ⊕ Fin 2) ⊕ Unit) ∈ {v | v ∉ C} := by simp [C]
    have h1 : (.inl (.inr 1) : (Fin 2 ⊕ Fin 2) ⊕ Unit) ∈ {v | v ∉ C} := by simp [C]
    have hadj01 : D.Adj (.inl (.inr 0)) (.inl (.inr 1)) := by simp [D, twoCliqueJoinApex_adj]
    have hadj10 : D.Adj (.inl (.inr 1)) (.inl (.inr 0)) := by simp [D, twoCliqueJoinApex_adj]
    have hadj01' : (D.induce {v | v ∉ C}).Adj ⟨_, h0⟩ ⟨_, h1⟩ := Digraph.induce_adj.mpr hadj01
    have hadj10' : (D.induce {v | v ∉ C}).Adj ⟨_, h1⟩ ⟨_, h0⟩ := Digraph.induce_adj.mpr hadj10
    exact htour.not_adj_symm hadj01' hadj10'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hp4⟩ :=
    theoremD_exists_decomposition hloop hstrong hnotHam hC hmax hmey
  refine ⟨hloop, hstrong, hnotHam, hC, hmax, hmey, hnot2, hnot_tt, fun r hr2 hrC ↦ ?_⟩
  rcases hp4 with hcyc | ⟨_, ⟨φ⟩⟩
  · exact hcyc r hr2 hrC
  · exfalso
    have hcard2 : Fintype.card ((Fin 2 ⊕ Fin 2) ⊕ Unit) / 2 = 2 := by decide
    rw [hcard2] at φ
    obtain ⟨C3, hC3, hlen3⟩ := Iso.exists_isDirectedCycle_of φ.symm hC
    exact not_exists_isDirectedCycle_odd_completeBipartiteDigraph (a := 2) (b := 3)
      ⟨1, rfl⟩ ⟨C3, hC3, by simpa [C] using hlen3⟩

/-- **Joint non-vacuity and sharpness witness (`K^*_{2,3}` bipartite exception, `2`-strongly
connected, Corollary, and Theorem C)**: `completeBipartiteDigraph 2 3` on `Fin 2 ⊕ Fin 3` (`5`
vertices) satisfies `IsLoopless`, `IsStronglyConnected`, `¬ HasDirectedHamiltonCycle`,
`4 ≤ minTotalDegree`, `HasMeynielCondition 0`, `IsKStronglyConnected D 2`, longest cycle
`C = [.inl 0, .inr 0, .inl 1, .inr 1]` of length `4`, realizes the `K^*_{\lfloor p/2 \rfloor,
\lfloor p/2 \rfloor + 1}` alternative of Statement IV and `corollary_minTotalDegree`, and has no
`3`-cycles. -/
theorem theoremD_bipartite_nonvacuous :
    let D := completeBipartiteDigraph 2 3
    let C : List (Fin 2 ⊕ Fin 3) := [.inl 0, .inr 0, .inl 1, .inr 1]
    D.IsLoopless ∧ D.IsStronglyConnected ∧ ¬ D.HasDirectedHamiltonCycle ∧
      D.IsDirectedCycle C ∧ (∀ C', D.IsDirectedCycle C' → C'.length ≤ C.length) ∧
      Fintype.card (Fin 2 ⊕ Fin 3) - 1 ≤ D.minTotalDegree ∧ D.HasMeynielCondition 0 ∧
      IsKStronglyConnected D 2 ∧ IsTransitiveTournament (D.induce {v | v ∉ C}) ∧
      ¬ (∃ C', D.IsDirectedCycle C' ∧ C'.length = 3) ∧
      IsIso D (completeBipartiteDigraph (Fintype.card (Fin 2 ⊕ Fin 3) / 2)
        (Fintype.card (Fin 2 ⊕ Fin 3) / 2 + 1)) := by
  let D := completeBipartiteDigraph 2 3
  let C : List (Fin 2 ⊕ Fin 3) := [.inl 0, .inr 0, .inl 1, .inr 1]
  have hloop : D.IsLoopless := isLoopless_completeBipartiteDigraph 2 3
  have hstrong : D.IsStronglyConnected := fun u v ↦ by
    rcases u with u | u <;> rcases v with v | v
    · exact (ReflTransGen.single (show D.Adj (.inl u) (.inr 0) by
        simp [D, completeBipartiteDigraph_adj])).tail (by simp [D, completeBipartiteDigraph_adj])
    · exact ReflTransGen.single (by simp [D, completeBipartiteDigraph_adj])
    · exact ReflTransGen.single (by simp [D, completeBipartiteDigraph_adj])
    · exact (ReflTransGen.single (show D.Adj (.inr u) (.inl 0) by
        simp [D, completeBipartiteDigraph_adj])).tail (by simp [D, completeBipartiteDigraph_adj])
  have hnotHam : ¬ D.HasDirectedHamiltonCycle := by
    intro hham
    obtain ⟨C', hC', hlen⟩ :=
      exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
    have h5 : C'.length = 5 := by simpa using hlen
    exact not_exists_isDirectedCycle_odd_completeBipartiteDigraph ⟨2, rfl⟩ ⟨C', hC', h5⟩
  have hC : D.IsDirectedCycle C := by
    refine ⟨by decide, by decide, ?_, by simp [C, D, completeBipartiteDigraph_adj]⟩
    simp [C, D, completeBipartiteDigraph_adj]
  have hmax : ∀ C', D.IsDirectedCycle C' → C'.length ≤ C.length := fun C' hC' ↦ by
    have hle5 : C'.length ≤ 5 := by simpa using hC'.nodup.length_le_card
    have hne5 : C'.length ≠ 5 := fun h5 ↦
      not_exists_isDirectedCycle_odd_completeBipartiteDigraph ⟨2, rfl⟩ ⟨C', hC', h5⟩
    simp [C]; omega
  have hdeg4 : ∀ v : Fin 2 ⊕ Fin 3, 4 ≤ D.totalDegree v := by
    classical
    intro v; rw [totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter]
    rcases v with i | j
    · have hS : Finset.univ.filter (fun w ↦ D.Adj (.inl i) w) = {.inr 0, .inr 1, .inr 2} := by
        ext w; rcases w with a | b
        · simp [D]
        · fin_cases b <;> simp [D]
      have hT : Finset.univ.filter (fun w ↦ D.Adj w (.inl i)) = {.inr 0, .inr 1, .inr 2} := by
        ext w; rcases w with a | b
        · simp [D]
        · fin_cases b <;> simp [D]
      rw [hS, hT]; simp
    · have hS : Finset.univ.filter (fun w ↦ D.Adj (.inr j) w) = {.inl 0, .inl 1} := by
        ext w; rcases w with a | b
        · fin_cases a <;> simp [D]
        · simp [D]
      have hT : Finset.univ.filter (fun w ↦ D.Adj w (.inr j)) = {.inl 0, .inl 1} := by
        ext w; rcases w with a | b
        · fin_cases a <;> simp [D]
        · simp [D]
      rw [hS, hT]; simp
  have hminDeg : Fintype.card (Fin 2 ⊕ Fin 3) - 1 ≤ D.minTotalDegree := by
    rw [show Fintype.card (Fin 2 ⊕ Fin 3) - 1 = 4 by decide]
    exact le_minTotalDegree_iff.mpr hdeg4
  have hmey : D.HasMeynielCondition 0 :=
    hasMeynielCondition_zero_of_minTotalDegree hminDeg
  have h2sc : IsKStronglyConnected D 2 := by
    rw [isKStronglyConnected_two_iff]
    refine ⟨by decide, fun v a b ↦ ?_⟩
    rcases v with v | v
    · let v' : Fin 2 := if v = 0 then 1 else 0
      have hv' : (.inl v' : Fin 2 ⊕ Fin 3) ∈ ({.inl v} : Set (Fin 2 ⊕ Fin 3))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Sum.inl.injEq, v']
        fin_cases v <;> decide
      have hto_v' : ∀ x : ↑({.inl v} : Set (Fin 2 ⊕ Fin 3))ᶜ,
          ReflTransGen (D.induce ({.inl v} : Set _)ᶜ).Adj x ⟨.inl v', hv'⟩ := fun x ↦ by
        rcases x with ⟨xa | xb, hx⟩
        · have hx_eq : xa = v' := by fin_cases v <;> fin_cases xa <;> simp_all [v']
          subst hx_eq; exact .refl
        · exact ReflTransGen.single
            (Digraph.induce_adj.mpr (by simp [D, completeBipartiteDigraph_adj]))
      have hv'_to : ∀ y : ↑({.inl v} : Set (Fin 2 ⊕ Fin 3))ᶜ,
          ReflTransGen (D.induce ({.inl v} : Set _)ᶜ).Adj ⟨.inl v', hv'⟩ y := fun y ↦ by
        rcases y with ⟨ya | yb, hy⟩
        · have hy_eq : ya = v' := by fin_cases v <;> fin_cases ya <;> simp_all [v']
          subst hy_eq; exact .refl
        · exact ReflTransGen.single
            (Digraph.induce_adj.mpr (by simp [D, completeBipartiteDigraph_adj]))
      exact (hto_v' a).trans (hv'_to b)
    · let j' : Fin 3 := if v = 0 then 1 else 0
      have hj' : (.inr j' : Fin 2 ⊕ Fin 3) ∈ ({.inr v} : Set (Fin 2 ⊕ Fin 3))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Sum.inr.injEq, j']
        fin_cases v <;> decide
      have h0 : (.inl 0 : Fin 2 ⊕ Fin 3) ∈ ({.inr v} : Set (Fin 2 ⊕ Fin 3))ᶜ := by simp
      have hto_j' : ∀ x : ↑({.inr v} : Set (Fin 2 ⊕ Fin 3))ᶜ,
          ReflTransGen (D.induce ({.inr v} : Set _)ᶜ).Adj x ⟨.inr j', hj'⟩ := fun x ↦ by
        rcases x with ⟨xa | xb, hx⟩
        · exact ReflTransGen.single
            (Digraph.induce_adj.mpr (by simp [D, completeBipartiteDigraph_adj]))
        · have hstep1 : ReflTransGen (D.induce ({.inr v} : Set _)ᶜ).Adj
              ⟨.inr xb, hx⟩ ⟨.inl 0, h0⟩ :=
            ReflTransGen.single
              (Digraph.induce_adj.mpr (by simp [D, completeBipartiteDigraph_adj]))
          exact hstep1.tail
            (Digraph.induce_adj.mpr (by simp [D, completeBipartiteDigraph_adj]))
      have hj'_to : ∀ y : ↑({.inr v} : Set (Fin 2 ⊕ Fin 3))ᶜ,
          ReflTransGen (D.induce ({.inr v} : Set _)ᶜ).Adj ⟨.inr j', hj'⟩ y := fun y ↦ by
        rcases y with ⟨ya | yb, hy⟩
        · exact ReflTransGen.single
            (Digraph.induce_adj.mpr (by simp [D, completeBipartiteDigraph_adj]))
        · have hstep1 : ReflTransGen (D.induce ({.inr v} : Set _)ᶜ).Adj
              ⟨.inr j', hj'⟩ ⟨.inl 0, h0⟩ :=
            ReflTransGen.single
              (Digraph.induce_adj.mpr (by simp [D, completeBipartiteDigraph_adj]))
          exact hstep1.tail
            (Digraph.induce_adj.mpr (by simp [D, completeBipartiteDigraph_adj]))
      exact (hto_j' a).trans (hj'_to b)
  refine ⟨hloop, hstrong, hnotHam, hC, hmax, hminDeg, hmey, h2sc,
    (corollary_minTotalDegree hloop hstrong hnotHam hminDeg hC hmax).2 h2sc,
    not_exists_isDirectedCycle_odd_completeBipartiteDigraph ⟨1, rfl⟩, ?_⟩
  rw [show Fintype.card (Fin 2 ⊕ Fin 3) / 2 = 2 by decide]
  exact ⟨RelIso.refl _⟩

/-- **Joint non-vacuity witness (Case 2 unit-interval pancyclic up to `m`)**:
`claim6CounterexampleDigraph` on `Fin 5` jointly satisfies all Theorem D and
`corollary_minTotalDegree` hypotheses with `C = [1, 2, 3, 4]` and realizes directed cycles of
every length `r ∈ [2, 4]`. -/
theorem theoremD_case2_cycles_nonvacuous :
    let D := claim6CounterexampleDigraph
    let C : List (Fin 5) := [1, 2, 3, 4]
    D.IsLoopless ∧ D.IsStronglyConnected ∧ ¬ D.HasDirectedHamiltonCycle ∧
      D.IsDirectedCycle C ∧ (∀ C', D.IsDirectedCycle C' → C'.length ≤ C.length) ∧
      D.HasMeynielCondition 0 ∧ Fintype.card (Fin 5) - 1 ≤ D.minTotalDegree ∧
      (∀ r : ℕ, 2 ≤ r → r ≤ C.length → ∃ C', D.IsDirectedCycle C' ∧ C'.length = r) := by
  obtain ⟨hC, _, hmax, hloop, hstrong, hnotHam, hmey, htot, _⟩ :=
    theoremD_claim6_literal_false_nonvacuous
  have hminDeg : Fintype.card (Fin 5) - 1 ≤ claim6CounterexampleDigraph.minTotalDegree := by
    rw [Fintype.card_fin]
    exact le_minTotalDegree_iff.mpr fun v ↦ by rw [htot v]
  refine ⟨hloop, hstrong, hnotHam, hC, hmax, hmey, hminDeg, fun r hr2 hrC ↦ ?_⟩
  rcases theoremD_part4 hloop hstrong hnotHam hC hmax hmey with hcyc | ⟨_, ⟨φ⟩⟩
  · exact hcyc r hr2 hrC
  · exfalso
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        ⟨C3, hC3, hlen3⟩, _⟩ := theoremD_claim6_literal_false_nonvacuous
    have hcard2 : Fintype.card (Fin 5) / 2 = 2 := by decide
    rw [hcard2] at φ
    obtain ⟨C3', hC3', hlen3'⟩ := Iso.exists_isDirectedCycle_of φ.symm hC3
    exact not_exists_isDirectedCycle_odd_completeBipartiteDigraph (a := 2) (b := 3)
      ⟨1, rfl⟩ ⟨C3', hC3', hlen3'.trans hlen3⟩

end NonVacuity

end Papers.arxiv_1911_05998


