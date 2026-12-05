module

public import Papers.arxiv_1911_05998.ClaimTwo

/-!
# Section 4, Statements I–III of Theorem D (`arXiv:1911.05998`)

Formalization of Statements I, II, and III of Theorem D from Samvel Kh. Darbinyan,
*Cycles of many lengths in digraphs with Meyniel-like condition* (`arXiv:1911.05998`, `main.tex`,
lines 112–133 and 397–455), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- `exists_uniform_cut_of_complete_no_insert`: uniform attachment-cut lemma on `(x_b, x_a)`-path
  `P` for `S ⊆ V \ V(P)` (`|S| ≥ 2`, `d(w, P) = |P| + 1`, non-insertable, no spanning detour).
- `theoremD_part1_of_attachmentDecomp`, `theoremD_part1_case2`, `theoremD_part1` (Statement I),
  `theoremD_part2`, `theoremD_part2_exists` (Statement II, when
  `D ≇ [(K_{p-m} ∪ K_{m-1}) + K_1]^*`).
- `theoremD_part3`, `theoremD_part3_of_isKStronglyConnected` (Statement III: `2`-strongly
  connected implies every `A_part k` is a singleton and `D⟨V \ V(C)⟩` is a transitive
  tournament).

## Main declarations

- `Papers.arxiv_1911_05998.exists_uniform_cut_of_complete_no_insert`
- `Papers.arxiv_1911_05998.theoremD_part1_of_attachmentDecomp`,
  `Papers.arxiv_1911_05998.theoremD_part1_case2`, `Papers.arxiv_1911_05998.theoremD_part1`
- `Papers.arxiv_1911_05998.theoremD_part2`, `Papers.arxiv_1911_05998.theoremD_part2_exists`
- `Papers.arxiv_1911_05998.theoremD_part3`,
  `Papers.arxiv_1911_05998.theoremD_part3_of_isKStronglyConnected`

## Source correspondence (`main.tex`)

- Lines 112–133, 397: `theoremD_part1_of_attachmentDecomp`, `theoremD_part1_case2`,
  `theoremD_part1`, `theoremD_part2`, `theoremD_part2_exists`.
- Lines 399–455: `exists_uniform_cut_of_complete_no_insert`, `theoremD_part3`,
  `theoremD_part3_of_isKStronglyConnected`.
-/

public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation

/-! ### Uniform Attachment-Cut Lemma on Non-Insertable Paths -/

section UniformCut

variable {V : Type*}

private lemma sum_fin_eq_sum_range {m : ℕ} (f : ℕ → ℕ) :
    (∑ i : Fin m, f i.val) = ∑ i ∈ Finset.range m, f i :=
  Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

/-- Given a directed `(x_b, x_a)`-path `P` of length `≥ 2` and `S ⊆ V \ V(P)` (`|S| ≥ 2`) whose
vertices each have `d(w, P) = |P| + 1`, cannot be inserted into `P`, and admit no adjacent
`k₁ ≤ k₂ ≤ k₁ + 1` spanning arc `P[k₁ - 1] → y₀` and `y₁ → P[k₂]` for distinct `y₀, y₁ ∈ S`,
there is a uniform cut index `l : Fin P.length` separating out-neighbors and in-neighbors of every
`w ∈ S` along `P`. -/
theorem exists_uniform_cut_of_complete_no_insert [DecidableEq V] {D : Digraph V} {P : List V}
    {x_b x_a : V} (hP : D.IsDirectedPathFromTo P x_b x_a) (hP2 : 2 ≤ P.length)
    {S : Finset V} (hS2 : 2 ≤ #S) (hSP : ∀ w ∈ S, w ∉ P)
    (hdeg : ∀ w ∈ S, D.degreeOn P.toFinset w = P.length + 1)
    (hnoins : ∀ w ∈ S, ∀ i : Fin (P.length - 1),
      ¬ (D.Adj (P[i.val]'(by omega)) w ∧ D.Adj w (P[i.val + 1]'(by omega))))
    (hnospan : ∀ y₀ ∈ S, ∀ y₁ ∈ S, y₀ ≠ y₁ → ∀ k₁ k₂ : ℕ,
      ∀ (_ : 1 ≤ k₁) (_ : k₁ ≤ k₂) (_ : k₂ ≤ k₁ + 1) (hk₂ : k₂ < P.length),
        ¬ (D.Adj (P[k₁ - 1]'(by omega)) y₀ ∧ D.Adj y₁ (P[k₂]'hk₂))) :
    ∃ l : Fin P.length, ∀ w ∈ S,
      (∀ i : Fin P.length, D.Adj w (P[i.val]'i.isLt) ↔ i.val ≤ l.val) ∧
      (∀ i : Fin P.length, D.Adj (P[i.val]'i.isLt) w ↔ l.val ≤ i.val) := by
  classical
  obtain ⟨y₀, hy₀, y₁, hy₁, hy₀₁⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
  have hxor : ∀ w ∈ S, D.Adj w (P[0]'(by omega)) ∧ D.Adj (P[P.length - 1]'(by omega)) w ∧
      ∀ (i : ℕ) (hi : i + 1 < P.length),
        (D.Adj (P[i]'(by omega)) w ↔ ¬ D.Adj w (P[i + 1]'hi)) := by
    intro w hw
    have hend := adj_endpoints_of_not_insert_of_degreeOn_eq_add_one hP.1 (hSP w hw)
      (hnoins w hw) (hdeg w hw)
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem] at hend
    let outI : ℕ → ℕ := fun i ↦ if hi : i < P.length then
      (if D.Adj w (P[i]'hi) then 1 else 0) else 0
    let inI : ℕ → ℕ := fun i ↦ if hi : i < P.length then
      (if D.Adj (P[i]'hi) w then 1 else 0) else 0
    let term : ℕ → ℕ := fun i ↦ inI i + outI (i + 1)
    have hbij : D.degreeOn P.toFinset w =
        (outI 0 + inI (P.length - 1)) + ∑ i ∈ Finset.range (P.length - 1), term i := by
      have h1 : D.degreeOn P.toFinset w = ∑ i ∈ Finset.range P.length, (outI i + inI i) := by
        rw [degreeOn_eq_sum D P.toFinset w, ← sum_fin_eq_sum_range]
        symm; refine Finset.sum_bij (fun i _ ↦ P[i.val]'i.isLt)
          (fun i _ ↦ List.mem_toFinset.mpr (List.getElem_mem i.isLt))
          (fun _ _ _ _ hEq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hP.1.nodup).mp hEq))
          (fun u hu ↦ let ⟨i, hi, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
            ⟨⟨i, hi⟩, Finset.mem_univ _, heq⟩)
          fun i _ ↦ by simp [outI, inI, i.isLt]
      rw [h1, Finset.sum_add_distrib]
      conv_lhs => arg 1; rw [show P.length = (P.length - 1) + 1 by omega, Finset.sum_range_succ']
      conv_lhs => arg 2; rw [show P.length = (P.length - 1) + 1 by omega, Finset.sum_range_succ]
      simp only [term, Finset.sum_add_distrib]; omega
    have hsum_eq : ∑ i ∈ Finset.range (P.length - 1), term i = P.length - 1 := by
      have hdw := hdeg w hw
      have hout0 : outI 0 = 1 := by simp [outI, show 0 < P.length by omega, hend.1]
      have hinL : inI (P.length - 1) = 1 := by
        simp [inI, show P.length - 1 < P.length by omega, hend.2]
      rw [hbij, hout0, hinL] at hdw; omega
    have hterm_le : ∀ i ∈ Finset.range (P.length - 1), term i ≤ 1 := fun i hi ↦ by
      rw [Finset.mem_range] at hi; have hn := hnoins w hw ⟨i, hi⟩
      simp only [term, inI, outI, show i < P.length by omega, show i + 1 < P.length by omega,
        ↓reduceDIte]
      by_cases h1 : D.Adj (P[i]'(by omega)) w <;> by_cases h2 : D.Adj w (P[i + 1]'(by omega))
      · exact absurd ⟨h1, h2⟩ hn
      all_goals simp [h1, h2]
    refine ⟨hend.1, hend.2, fun i hi ↦ ?_⟩
    have hi_mem : i ∈ Finset.range (P.length - 1) := Finset.mem_range.mpr (by omega)
    have hsplit := Finset.add_sum_erase (Finset.range (P.length - 1)) term hi_mem
    have her_le := Finset.sum_le_card_nsmul ((Finset.range (P.length - 1)).erase i) term 1
      fun j hj ↦ hterm_le j (Finset.mem_of_mem_erase hj)
    rw [Finset.card_erase_of_mem hi_mem, Finset.card_range, smul_eq_mul, mul_one] at her_le
    have hcard_er : P.length - 1 - 1 + 1 = P.length - 1 := by omega
    have hti1 := hterm_le i hi_mem; have hti : term i = 1 := by linarith
    simp only [term, inI, outI, show i < P.length by omega, hi, ↓reduceDIte] at hti
    by_cases h1 : D.Adj (P[i]'(by omega)) w <;> by_cases h2 : D.Adj w (P[i + 1]'hi)
    · exact absurd ⟨h1, h2⟩ (hnoins w hw ⟨i, by omega⟩)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2] at hti
  have hagree_pair : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → ∀ (i : ℕ) (hi : i + 1 < P.length),
      (D.Adj (P[i]'(by omega)) w₁ ↔ D.Adj (P[i]'(by omega)) w₂) ∧
      (D.Adj w₁ (P[i + 1]'hi) ↔ D.Adj w₂ (P[i + 1]'hi)) := by
    intro w₁ hw₁ w₂ hw₂ hne i hi
    have hdir : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → D.Adj (P[i]'(by omega)) u → D.Adj (P[i]'(by omega)) v :=
      fun u hu v hv huv hau ↦ ((hxor v hv).2.2 i hi).mpr fun hvu ↦
        hnospan u hu v hv huv (i + 1) (i + 1) (by omega) le_rfl (by omega) hi ⟨hau, hvu⟩
    have hin : D.Adj (P[i]'(by omega)) w₁ ↔ D.Adj (P[i]'(by omega)) w₂ :=
      ⟨hdir w₁ hw₁ w₂ hw₂ hne, hdir w₂ hw₂ w₁ hw₁ hne.symm⟩
    exact ⟨hin, by
      rw [← not_iff_not, ← (hxor w₁ hw₁).2.2 i hi, ← (hxor w₂ hw₂).2.2 i hi]; exact hin⟩
  have hagree : ∀ w ∈ S, ∀ i : Fin P.length,
      (D.Adj (P[i.val]'i.isLt) w ↔ D.Adj (P[i.val]'i.isLt) y₀) ∧
      (D.Adj w (P[i.val]'i.isLt) ↔ D.Adj y₀ (P[i.val]'i.isLt)) := fun w hw i ↦ by
    by_cases hwy : w = y₀
    · subst hwy; exact ⟨Iff.rfl, Iff.rfl⟩
    refine ⟨?_, ?_⟩
    · by_cases hil : i.val = P.length - 1
      · simp only [hil]; exact iff_of_true (hxor w hw).2.1 (hxor y₀ hy₀).2.1
      · exact (hagree_pair w hw y₀ hy₀ hwy i.val (by omega)).1
    · by_cases hi0 : i.val = 0
      · simp only [hi0]; exact iff_of_true (hxor w hw).1 (hxor y₀ hy₀).1
      · have hi' : (i.val - 1) + 1 < P.length := by omega
        have hcongr : P[(i.val - 1) + 1]'hi' = P[i.val]'i.isLt := by congr 1; omega
        exact hcongr ▸ (hagree_pair w hw y₀ hy₀ hwy (i.val - 1) hi').2
  have hmono_step : ∀ (i : ℕ) (hi : i + 2 < P.length),
      D.Adj (P[i]'(by omega)) y₀ → D.Adj (P[i + 1]'(by omega)) y₀ := fun i hi hiy ↦ by
    by_contra hni1
    have hy0_2 := not_not.mp (((hxor y₀ hy₀).2.2 (i + 1) hi).not.mp hni1)
    exact hnospan y₀ hy₀ y₁ hy₁ hy₀₁ (i + 1) (i + 2) (by omega) (by omega) (by omega) hi
      ⟨hiy, (hagree y₁ hy₁ ⟨i + 2, hi⟩).2.mpr hy0_2⟩
  have hmono : ∀ {i j : Fin P.length}, i.val ≤ j.val →
      D.Adj (P[i.val]'i.isLt) y₀ → D.Adj (P[j.val]'j.isLt) y₀ := fun {i j} hij hiy ↦ by
    have hj_lt := j.isLt
    by_cases hj_last : j.val = P.length - 1
    · simpa only [hj_last] using (hxor y₀ hy₀).2.1
    · have hrec : ∀ (d : ℕ) (_ : i.val + d < P.length - 1),
          D.Adj (P[i.val + d]'(by omega)) y₀ := fun d ↦ by
        induction d with
        | zero => exact fun _ ↦ hiy
        | succ d ih => exact fun hd ↦ hmono_step (i.val + d) (by omega) (ih (by omega))
      have hcongr : P[i.val + (j.val - i.val)]'(by omega) = P[j.val]'j.isLt := by congr 1; omega
      exact hcongr ▸ hrec (j.val - i.val) (by omega)
  let InY₀ : Finset (Fin P.length) := Finset.univ.filter fun i ↦ D.Adj (P[i.val]'i.isLt) y₀
  have hlast_mem : (⟨P.length - 1, by omega⟩ : Fin P.length) ∈ InY₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hxor y₀ hy₀).2.1⟩
  let l := InY₀.min' ⟨⟨P.length - 1, by omega⟩, hlast_mem⟩
  have hl_adj : D.Adj (P[l.val]'l.isLt) y₀ :=
    (Finset.mem_filter.mp (Finset.min'_mem InY₀ ⟨_, hlast_mem⟩)).2
  have hin_y₀ : ∀ i : Fin P.length, D.Adj (P[i.val]'i.isLt) y₀ ↔ l.val ≤ i.val := fun i ↦
    ⟨fun hi ↦ Fin.le_def.mp
      (Finset.min'_le InY₀ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)),
     fun hli ↦ hmono hli hl_adj⟩
  have hout_y₀ : ∀ i : Fin P.length, D.Adj y₀ (P[i.val]'i.isLt) ↔ i.val ≤ l.val := fun i ↦ by
    by_cases hi0 : i.val = 0
    · simp only [hi0]; exact iff_of_true (hxor y₀ hy₀).1 (Nat.zero_le _)
    · have hi' : (i.val - 1) + 1 < P.length := by omega
      have hx := (hxor y₀ hy₀).2.2 (i.val - 1) hi'
      have hcongr : P[(i.val - 1) + 1]'hi' = P[i.val]'i.isLt := by congr 1; omega
      rw [hcongr, hin_y₀ ⟨i.val - 1, by omega⟩] at hx
      by_cases hadj : D.Adj y₀ (P[i.val]'i.isLt) <;>
        simp only [hadj, not_true_eq_false, not_false_eq_true, iff_false, iff_true,
          true_iff, false_iff] at hx ⊢ <;> omega
  exact ⟨l, fun w hw ↦ ⟨fun i ↦ (hagree w hw i).2.trans (hout_y₀ i),
    fun i ↦ (hagree w hw i).1.trans (hin_y₀ i)⟩⟩

end UniformCut

/-! ### Statements I and II of Theorem D (`main.tex` lines 112–131, 397) -/

section StatementsOneAndTwo

variable {V : Type*}

/-- **Theorem D, Statement I (from `IsAttachmentDecomp`)**: every pair of distinct vertices in
`A := V \ V(C)` is adjacent, `d(z) ≤ p - 1` for all `z ∈ A`, and every strong component
`A_part k` is complete. -/
theorem theoremD_part1_of_attachmentDecomp [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V} {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b) :
    (∀ u : V, u ∉ C → ∀ v : V, v ∉ C → u ≠ v → D.Adj u v ∨ D.Adj v u) ∧
      (∀ z : V, z ∉ C → D.totalDegree z ≤ Fintype.card V - 1) ∧
      (∀ k : Fin h, D.IsCompleteOn (A_part k : Set V)) := by
  obtain ⟨_, _, _, _, _, _, _, hmem, _, hAcomp, hAadj, _, _, _, _, _, _, _, _, _, _, _, hAtot,
    _⟩ := isAttachmentDecomp_iff.mp hdec
  refine ⟨fun u hu v hv huv ↦ ?_, fun z hz ↦ ?_, hAcomp⟩
  · obtain ⟨i, hi⟩ := (hmem u).mp hu; obtain ⟨j, hj⟩ := (hmem v).mp hv
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact .inl (hAadj i j hlt u hi v hj)
    · exact .inl (hAcomp i hi hj huv)
    · exact .inr (hAadj j i hgt v hj u hi)
  · obtain ⟨k, hk⟩ := (hmem z).mp hz; exact hAtot k z hk

/-- **Theorem D, Statement I (Case 2)**: when at least two vertices on `C` are adjacent to `A`,
Statement I holds for the ordered strong-component partition `A_part`. -/
theorem theoremD_part1_case2 [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    (hC_to_A0 : ∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u)
    (hAh_to_C : ∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, ∃ y ∈ C, D.Adj v y)
    (h2adj : ∃ x₁ ∈ C, ∃ x₂ ∈ C, x₁ ≠ x₂ ∧
      (∃ z₁ : V, z₁ ∉ C ∧ (D.Adj x₁ z₁ ∨ D.Adj z₁ x₁)) ∧
      (∃ z₂ : V, z₂ ∉ C ∧ (D.Adj x₂ z₂ ∨ D.Adj z₂ x₂))) :
    (∀ u : V, u ∉ C → ∀ v : V, v ∉ C → u ≠ v → D.Adj u v ∨ D.Adj v u) ∧
      (∀ z : V, z ∉ C → D.totalDegree z ≤ Fintype.card V - 1) ∧
      (∀ k : Fin h, D.IsCompleteOn (A_part k : Set V)) := by
  obtain ⟨_, _, hdec⟩ := exists_attachmentDecomp_case2 hloop hstrong hnotHam hC hmax hmey hh hAne
    hpart_mem hdisj hsc hno_back hstep hC_to_A0 hAh_to_C h2adj
  exact theoremD_part1_of_attachmentDecomp hdec

/-- **Theorem D, Statement I (unconditional)**: for any ordered strong-component partition
`A_part` of `D⟨V \ V(C)⟩`, Statement I holds across both Case 1 and Case 2. -/
theorem theoremD_part1 [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    (hC_to_A0 : ∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u)
    (hAh_to_C : ∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, ∃ y ∈ C, D.Adj v y) :
    (∀ u : V, u ∉ C → ∀ v : V, v ∉ C → u ≠ v → D.Adj u v ∨ D.Adj v u) ∧
      (∀ z : V, z ∉ C → D.totalDegree z ≤ Fintype.card V - 1) ∧
      (∀ k : Fin h, D.IsCompleteOn (A_part k : Set V)) := by
  by_cases hcase1 : ∃! x : V, x ∈ C ∧ ∃ z : V, z ∉ C ∧ (D.Adj x z ∨ D.Adj z x)
  · obtain ⟨_, ⟨_, _, hAx_comp⟩, _, _, hdeg_z⟩ := theoremD_case1 hloop hnotHam hC hmax hmey hcase1
    refine ⟨fun u hu v hv huv ↦ .inl (hAx_comp (.inr hu) (.inr hv) huv), hdeg_z,
      fun k u hu v hv huv ↦ hAx_comp (.inr ((hpart_mem u).mpr ⟨k, hu⟩))
        (.inr ((hpart_mem v).mpr ⟨k, hv⟩)) huv⟩
  · exact theoremD_part1_case2 hloop hstrong hnotHam hC hmax hmey hh hAne hpart_mem hdisj hsc
      hno_back hstep hC_to_A0 hAh_to_C
      (exists_two_adj_cycle_sdiff hloop hstrong hnotHam hC hmax hmey hcase1)

/-- **Theorem D, Statement II (from `IsAttachmentDecomp`)**: unpacks the complete Claim 1–2
cyclic attachment structure for every strong component `A_part k`. -/
theorem theoremD_part2 [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V} {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b) :
    ∀ k : Fin h,
      idx_a k % C.length ≠ idx_b k % C.length ∧
      (∃ u ∈ A_part k, D.Adj (cycleGet C hC.ne_nil (idx_a k)) u) ∧
      (∃ v ∈ A_part k, D.Adj v (cycleGet C hC.ne_nil (idx_b k))) ∧
      (∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
        ∀ j ≤ k, ∀ z ∈ A_part j, ¬ D.Adj y z) ∧
      (∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
        ∀ j : Fin h, k ≤ j → ∀ z ∈ A_part j, ¬ D.Adj z y) ∧
      1 ≤ (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length ∧
      D.IsCompleteOn {v : V | v ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)} ∧
      (∀ j : Fin h, j < k → ∀ u' ∈ A_part j,
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) → D.Adj u' w) ∧
      (∀ j : Fin h, k < j →
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
          ∀ v' ∈ A_part j, D.Adj w v') ∧
      (∀ z ∈ A_part k, D.degreeOn (by classical exact C.toFinset) z =
        C.length - (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length + 1) ∧
      (∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
        D.degreeOn (by classical exact C.toFinset) y =
          C.length + (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length - 1) ∧
      #(A_part k) ≤ (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length ∧
      (∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
        D.Adj (cycleGet C hC.ne_nil (idx_a k)) w ∧ D.Adj w (cycleGet C hC.ne_nil (idx_b k))) ∧
      (∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
        ∀ i : Fin ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k)).length - 1),
          ¬ (D.Adj ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k))[i.val]'(
              Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))) w ∧
            D.Adj w ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k))[i.val + 1]'(
              Nat.add_lt_of_lt_sub i.isLt)))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hidx_ne, hatt_in, hatt_out, hBpos, hBcomp, hBout,
    hBin, hBdeg, hAdeg, hAkBk, _, hends, hprev, hnext, hnoins⟩ := isAttachmentDecomp_iff.mp hdec
  exact fun k ↦ ⟨hidx_ne k, hatt_in k, hatt_out k, hBout k, hBin k, hBpos k, hBcomp k, hprev k,
    hnext k, hAdeg k, hBdeg k, hAkBk k, hends k, hnoins k⟩

/-- **Theorem D, Statement II (existence)**: whenever `D` is strongly connected, non-Hamiltonian,
satisfies `M_0`, and `D ≇ [(K_{p-m} ∪ K_{m-1}) + K_1]^*`, any ordered strong-component partition
`A_part` of `D⟨V \ V(C)⟩` extends to a full `IsAttachmentDecomp` witness. -/
theorem theoremD_part2_exists [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    (hnotIso : ¬ IsIso D (twoCliqueJoinApex (Fintype.card V - C.length) (C.length - 1)))
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    (hC_to_A0 : ∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u)
    (hAh_to_C : ∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, ∃ y ∈ C, D.Adj v y) :
    ∃ idx_a idx_b : Fin h → ℕ, IsAttachmentDecomp D hC h A_part idx_a idx_b := by
  have hnotCase1 : ¬ ∃! x : V, x ∈ C ∧ ∃ z : V, z ∉ C ∧ (D.Adj x z ∨ D.Adj z x) := fun h1 ↦
    hnotIso (theoremD_case1 hloop hnotHam hC hmax hmey h1).2.2.1
  exact exists_attachmentDecomp_case2 hloop hstrong hnotHam hC hmax hmey hh hAne hpart_mem hdisj
    hsc hno_back hstep hC_to_A0 hAh_to_C
    (exists_two_adj_cycle_sdiff hloop hstrong hnotHam hC hmax hmey hnotCase1)

end StatementsOneAndTwo

/-! ### Statement III of Theorem D (`main.tex` lines 399–455) -/

section StatementThree

variable {V : Type*}

private lemma isKStronglyConnected_two_reverse [Fintype V] {D : Digraph V}
    (h2 : IsKStronglyConnected D 2) : IsKStronglyConnected D.reverse 2 := by
  rw [isKStronglyConnected_two_iff] at h2 ⊢
  refine ⟨h2.1, fun v u w ↦ ?_⟩
  induction isStronglyConnected_reverse_iff.mpr (h2.2 v) u w with
  | refl => exact .refl
  | @tail _ _ _ hab ih =>
    have hba : (D.induce ({v} : Set V)ᶜ).Adj _ _ := hab
    exact ih.tail (induce_adj.mpr ((@induce_adj V D ({v} : Set V)ᶜ _ _).mp hba))

private lemma getElem_eq_of_eq_reverse {L₁ L₂ : List V} (h : L₁ = L₂.reverse) {j : ℕ}
    (hj : j < L₁.length) :
    L₁[j]'hj = L₂[L₂.length - 1 - j]'(by subst h; simp at hj; omega) := by
  subst h; exact List.getElem_reverse _

private lemma isDirectedPathFromTo_take_drop {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) {a b : ℕ} (hab : a < b) (hb : b ≤ P.length) :
    D.IsDirectedPathFromTo ((P.take b).drop a) (P[a]'(by omega)) (P[b - 1]'(by omega)) ∧
      ((P.take b).drop a).length = b - a ∧
      ∀ w ∈ (P.take b).drop a, ∃ (t : ℕ) (ht : t < P.length), a ≤ t ∧ t < b ∧ P[t]'ht = w := by
  let S := (P.take b).drop a
  have hTb : (P.take b).length = b := List.length_take_of_le hb
  have hSlen : S.length = b - a := by simp [S, List.length_drop, hTb]
  have hSne : S ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hhd : S.head? = some (P[a]'(by omega)) := by
    rw [List.head?_eq_some_head hSne, List.head_eq_getElem_zero]; simp [S]
  have hgl : S.getLast? = some (P[b - 1]'(by omega)) := by
    rw [List.getLast?_eq_some_getLast hSne, List.getLast_eq_getElem]
    simp only [S, List.getElem_drop, List.getElem_take, hSlen]; congr 2; omega
  refine ⟨⟨(hP.take (by omega : 1 ≤ b)).drop (by omega), hhd, hgl⟩, hSlen, fun w hw ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw; rw [hSlen] at hj
  exact ⟨a + j, by omega, by omega, by omega, by simp⟩

private lemma insert_path_between_take_drop {D : Digraph V} {P R : List V} {x₁ xₘ y₀ y₁ : V}
    (hP : D.IsDirectedPathFromTo P x₁ xₘ) (hR : D.IsDirectedPathFromTo R y₀ y₁)
    (hRA : ∀ w ∈ R, w ∉ P) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < P.length)
    (hleft : D.Adj (P[k₁ - 1]'(by omega)) y₀) (hright : D.Adj y₁ (P[k₂]'(by omega))) :
    D.IsDirectedPathFromTo (P.take k₁ ++ R ++ P.drop k₂) x₁ xₘ := by
  obtain ⟨hA, _, hAmem⟩ := isDirectedPathFromTo_take_drop hP.1 (by omega : 0 < k₁) (by omega)
  obtain ⟨hB, _, hBmem⟩ := isDirectedPathFromTo_take_drop hP.1 hk₂ le_rfl
  rw [List.drop_zero] at hA hAmem; rw [List.take_length] at hB hBmem
  have h0 : P[0]'hP.1.length_pos = x₁ := by
    rw [← List.head_eq_getElem_zero hP.1.ne_nil, ← Option.some_inj,
      ← List.head?_eq_some_head hP.1.ne_nil]; exact hP.2.1
  have hl : P[P.length - 1]'(by omega) = xₘ := by
    rw [← List.getLast_eq_getElem hP.1.ne_nil, ← Option.some_inj,
      ← List.getLast?_eq_some_getLast hP.1.ne_nil]; exact hP.2.2
  have hAB : List.Disjoint (P.take k₁) (P.drop k₂) := fun w hwA hwB ↦ by
    obtain ⟨_, _, _, _, hEq1⟩ := hAmem w hwA; obtain ⟨_, _, _, _, hEq2⟩ := hBmem w hwB
    have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp (hEq1.trans hEq2.symm); omega
  have hAR := isDirectedPathFromTo_append_of_adj ⟨hA.1, h0 ▸ hA.2.1, hA.2.2⟩ hR
    (fun w hwA hwR ↦ hRA w hwR ((List.take_prefix k₁ P).subset hwA)) hleft
  exact isDirectedPathFromTo_append_of_adj hAR ⟨hB.1, hB.2.1, hl ▸ hB.2.2⟩ (fun w hwAR hwB ↦
    (List.mem_append.mp hwAR).elim (fun h ↦ hAB h hwB)
      fun h ↦ hRA w h ((List.drop_suffix k₂ P).subset hwB)) hright

private lemma not_isStronglyConnected_of_closed {D : Digraph V} (v_del : V) (S_out : V → Prop)
    {u₀ w₀ : V} (hu_ne : u₀ ≠ v_del) (hu_out : S_out u₀)
    (hw_ne : w₀ ≠ v_del) (hw_not : ¬ S_out w₀)
    (hclosed : ∀ x y : V, x ≠ v_del → y ≠ v_del → S_out x → D.Adj x y → S_out y) :
    ¬ (D.induce ({v_del} : Set V)ᶜ).IsStronglyConnected := fun hsc ↦ by
  have hreach : ∀ z : ↑({v_del} : Set V)ᶜ,
      ReflTransGen (D.induce ({v_del} : Set V)ᶜ).Adj ⟨u₀, hu_ne⟩ z → S_out z.1 := by
    intro z hr; induction hr with
    | refl => exact hu_out
    | @tail a b _ hab ih => exact hclosed a.1 b.1 a.2 b.2 ih (induce_adj.mp hab)
  exact hw_not (hreach ⟨w₀, hw_ne⟩ (hsc ⟨u₀, hu_ne⟩ ⟨w₀, hw_ne⟩))

private abbrev IsPathCut (D : Digraph V) (P : List V) (S : V → Prop) (l : Fin P.length) : Prop :=
  ∀ w, S w → (∀ i : Fin P.length, D.Adj w (P[i.val]'i.isLt) ↔ i.val ≤ l.val) ∧
    (∀ i : Fin P.length, D.Adj (P[i.val]'i.isLt) w ↔ l.val ≤ i.val)

private lemma exists_cut_at_component [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V} {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b) {k : Fin h}
    (hAk2 : 2 ≤ #(A_part k)) :
    let P := cycleSubpath C hC.ne_nil (idx_b k) (idx_a k)
    let B := cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)
    (∃ lA : Fin P.length, IsPathCut D P (· ∈ A_part k) lA) ∧
    (∃ lB : Fin P.length, IsPathCut D P (· ∈ B) lB) := by
  classical
  obtain ⟨_, hmax, _, _, hloop, _, _, hmem, _, hAcomp, _, _, hidx_ne, _, _, _, hBcomp, hBout,
    hBin, hBdeg, hAdeg, hAkBk, _, hends, _, _, hnoins⟩ := isAttachmentDecomp_iff.mp hdec
  let P := cycleSubpath C hC.ne_nil (idx_b k) (idx_a k)
  let B := cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)
  have hP : D.IsDirectedPathFromTo P (cycleGet C hC.ne_nil (idx_b k))
      (cycleGet C hC.ne_nil (idx_a k)) := cycleSubpath_isDirectedPathFromTo hC (idx_b k) (idx_a k)
  have hP2 : 2 ≤ P.length := (cycleSubpath_ba_length_spec hC (hidx_ne k)).1
  have hPB_len : P.length + B.length = C.length := (cycleSubpath_ba_length_spec hC (hidx_ne k)).2
  have hBnd : B.Nodup := cycleOpenBetween_nodup hC.nodup hC.ne_nil (idx_a k) (idx_b k)
  have hAkBk' : #(A_part k) ≤ B.length := hAkBk k; have hB2 : 2 ≤ B.length := by omega
  have hPB_disj : Disjoint P.toFinset B.toFinset :=
    cycleSubpath_disjoint_cycleOpenBetween hC.nodup hC.ne_nil (hidx_ne k)
  have hPB_un : P.toFinset ∪ B.toFinset = C.toFinset :=
    cycleSubpath_union_cycleOpenBetween hC.nodup hC.ne_nil (hidx_ne k)
  have hdegA : ∀ w ∈ A_part k, D.degreeOn P.toFinset w = P.length + 1 := fun w hw ↦ by
    have hdw : D.degreeOn C.toFinset w = C.length - B.length + 1 := hAdeg k w hw
    have h0 : D.degreeOn B.toFinset w = 0 := degreeOn_eq_zero_of_not_adj D fun y hy ↦
      ⟨hBin k y (List.mem_toFinset.mp hy) k le_rfl w hw,
       hBout k y (List.mem_toFinset.mp hy) k le_rfl w hw⟩
    rw [← hPB_un, degreeOn_union_disjoint D hPB_disj, h0, add_zero] at hdw; omega
  have hnospanA : ∀ y₀ ∈ A_part k, ∀ y₁ ∈ A_part k, y₀ ≠ y₁ → ∀ k₁ k₂ : ℕ,
      ∀ (_ : 1 ≤ k₁) (_ : k₁ ≤ k₂) (_ : k₂ ≤ k₁ + 1) (hk₂ : k₂ < P.length),
        ¬ (D.Adj (P[k₁ - 1]'(by omega)) y₀ ∧ D.Adj y₁ (P[k₂]'hk₂)) := by
    intro y₀ hy₀ y₁ hy₁ hne k₁ k₂ hk₁ hk₁₂ hk₂ k₂_lt ⟨h1, h2⟩
    have hR : D.IsDirectedPathFromTo [y₀, y₁] y₀ y₁ :=
      ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [hne], List.nodup_singleton _⟩,
        List.isChain_cons_cons.mpr ⟨hAcomp k hy₀ hy₁ hne, List.isChain_singleton _⟩⟩, rfl, rfl⟩
    have hRC : ∀ w ∈ [y₀, y₁], w ∉ C := fun w hw ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact (hmem _).mpr ⟨k, ‹_›⟩
    have hQ := insert_path_between_take_drop hP hR
      (fun w hw hm ↦ hRC w hw (cycleSubpath_subset hC.ne_nil _ _ w hm)) hk₁ hk₁₂ k₂_lt h1 h2
    have hQB : ∀ w ∈ P.take k₁ ++ [y₀, y₁] ++ P.drop k₂, w ∉ B := fun w hw hm ↦ by
      simp only [List.mem_append] at hw
      rcases hw with (h1 | hR) | h2
      · exact Finset.disjoint_left.mp hPB_disj
          (List.mem_toFinset.mpr ((List.take_prefix k₁ P).subset h1)) (List.mem_toFinset.mpr hm)
      · exact hRC w hR (cycleOpenBetween_subset hC.ne_nil _ _ w hm)
      · exact Finset.disjoint_left.mp hPB_disj
          (List.mem_toFinset.mpr ((List.drop_suffix k₂ P).subset h2)) (List.mem_toFinset.mpr hm)
    obtain ⟨C', hC', hC'len⟩ :=
      exists_isDirectedCycle_of_replace_cycleSubpath_ba hC (hidx_ne k) hQ hQB
    have hC'len' : C'.length = (P.take k₁ ++ [y₀, y₁] ++ P.drop k₂).length + B.length := hC'len
    have hQlen : (P.take k₁ ++ [y₀, y₁] ++ P.drop k₂).length = k₁ + 2 + (P.length - k₂) := by
      simp [List.length_take, List.length_drop]; omega
    have hle := hmax C' hC'; omega
  have hdegB : ∀ w ∈ B.toFinset, D.degreeOn P.toFinset w = P.length + 1 := fun w hw ↦ by
    have hdw : D.degreeOn C.toFinset w = C.length + B.length - 1 :=
      hBdeg k w (List.mem_toFinset.mp hw)
    have hBcomp' : D.IsCompleteOn (B.toFinset : Set V) := fun u hu v hv huv ↦
      hBcomp k (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) huv
    have hBw := IsCompleteOn.toFinset_degreeOn_eq hloop hBcomp' hw
    rw [← hPB_un, degreeOn_union_disjoint D hPB_disj, hBw,
      List.toFinset_card_of_nodup hBnd] at hdw; omega
  have hnospanB : ∀ y₀ ∈ B.toFinset, ∀ y₁ ∈ B.toFinset, y₀ ≠ y₁ → ∀ k₁ k₂ : ℕ,
      ∀ (_ : 1 ≤ k₁) (_ : k₁ ≤ k₂) (_ : k₂ ≤ k₁ + 1) (hk₂ : k₂ < P.length),
        ¬ (D.Adj (P[k₁ - 1]'(by omega)) y₀ ∧ D.Adj y₁ (P[k₂]'hk₂)) := by
    intro y₀ hy₀ y₁ hy₁ hne k₁ k₂ hk₁ hk₁₂ hk₂ k₂_lt ⟨h1, h2⟩
    obtain ⟨H_B, hHB, hHBlen, hHBmem⟩ := exists_complete_hamilton_path_endpoints hBnd
      (hBcomp k) (List.mem_toFinset.mp hy₀) (List.mem_toFinset.mp hy₁) hne
    have hHBlen' : H_B.length = B.length := hHBlen
    have hQ := insert_path_between_take_drop hP hHB (fun w hw hm ↦ Finset.disjoint_left.mp
      hPB_disj (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr ((hHBmem w).mp hw)))
      hk₁ hk₁₂ k₂_lt h1 h2
    obtain ⟨z₁, hz₁, z₂, hz₂, H_A, hHA, hHAlen, hHAmem⟩ :=
      exists_isDirectedPathFromTo_of_isCompleteOn (hAcomp k) (by omega)
    have hQA : List.Disjoint (P.take k₁ ++ H_B ++ P.drop k₂) H_A := fun w hwQ hwA ↦
      (hmem w).mpr ⟨k, hHAmem w hwA⟩ (by
        simp only [List.mem_append] at hwQ
        rcases hwQ with (hw1 | hwB) | hw2
        · exact cycleSubpath_subset hC.ne_nil _ _ w ((List.take_prefix k₁ P).subset hw1)
        · exact cycleOpenBetween_subset hC.ne_nil _ _ w ((hHBmem w).mp hwB)
        · exact cycleSubpath_subset hC.ne_nil _ _ w ((List.drop_suffix k₂ P).subset hw2))
    have hcyc := isDirectedCycle_of_isDirectedPathFromTo
      (isDirectedPathFromTo_append_of_adj hQ hHA hQA (hends k z₁ (.inl hz₁)).1)
      (hends k z₂ (.inl hz₂)).2
    have hQlen : (P.take k₁ ++ H_B ++ P.drop k₂).length = k₁ + B.length + (P.length - k₂) := by
      simp [List.length_take, List.length_drop, hHBlen']; omega
    have hle := hmax _ hcyc; rw [List.length_append, hQlen, hHAlen] at hle; omega
  have hBfin2 : 2 ≤ #B.toFinset := by rw [List.toFinset_card_of_nodup hBnd]; exact hB2
  obtain ⟨lA, hlA⟩ := exists_uniform_cut_of_complete_no_insert hP hP2 hAk2
    (fun w hw hm ↦ (hmem w).mpr ⟨k, hw⟩ (cycleSubpath_subset hC.ne_nil _ _ w hm))
    hdegA (fun w hw i ↦ hnoins k w (.inl hw) i) hnospanA
  obtain ⟨lB, hlB⟩ := exists_uniform_cut_of_complete_no_insert hP hP2 hBfin2
    (fun w hw hm ↦ Finset.disjoint_left.mp hPB_disj (List.mem_toFinset.mpr hm) hw)
    hdegB (fun w hw i ↦ hnoins k w (.inr (List.mem_toFinset.mp hw)) i) hnospanB
  exact ⟨⟨lA, hlA⟩, ⟨lB, fun w hw ↦ hlB w (List.mem_toFinset.mpr hw)⟩⟩

private lemma not_isKStronglyConnected_two_of_cut_le [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V} {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b) {k : Fin h} (hAk2 : 2 ≤ #(A_part k))
    (lA lB : Fin (cycleSubpath C hC.ne_nil (idx_b k) (idx_a k)).length)
    (hlA_raw : IsPathCut D (cycleSubpath C hC.ne_nil (idx_b k) (idx_a k)) (· ∈ A_part k) lA)
    (hlB_raw : IsPathCut D (cycleSubpath C hC.ne_nil (idx_b k) (idx_a k))
      (· ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) lB)
    (hle : lA.val ≤ lB.val) :
    ¬ IsKStronglyConnected D 2 := by
  classical
  obtain ⟨_, hmax, _, _, _, _, hAne, hmem, hdisj, hAcomp, hAadj, hAno, hidx_ne, _, _, _, hBcomp,
    _, hBin, _, _, hAkBk, _, hends, hprev, _, _⟩ := isAttachmentDecomp_iff.mp hdec
  let P := cycleSubpath C hC.ne_nil (idx_b k) (idx_a k)
  let B := cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)
  have hP : D.IsDirectedPathFromTo P (cycleGet C hC.ne_nil (idx_b k))
      (cycleGet C hC.ne_nil (idx_a k)) := cycleSubpath_isDirectedPathFromTo hC (idx_b k) (idx_a k)
  have hlA : IsPathCut D P (· ∈ A_part k) lA := hlA_raw
  have hlB : IsPathCut D P (· ∈ B) lB := hlB_raw
  have hP2 : 2 ≤ P.length := (cycleSubpath_ba_length_spec hC (hidx_ne k)).1
  have hPB_len : P.length + B.length = C.length := (cycleSubpath_ba_length_spec hC (hidx_ne k)).2
  have hAkBk' : #(A_part k) ≤ B.length := hAkBk k; have hB2 : 2 ≤ B.length := by omega
  have hlA_lt : lA.val < P.length := lA.isLt; have hlB_lt : lB.val < P.length := lB.isLt
  have hPB_disj : Disjoint P.toFinset B.toFinset :=
    cycleSubpath_disjoint_cycleOpenBetween hC.nodup hC.ne_nil (hidx_ne k)
  have hPB_un : P.toFinset ∪ B.toFinset = C.toFinset :=
    cycleSubpath_union_cycleOpenBetween hC.nodup hC.ne_nil (hidx_ne k)
  obtain ⟨z₀, hz₀⟩ := hAne k
  have hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected := fun i u v ↦
    if huv : u = v then huv ▸ .refl
    else .single (induce_adj.mpr (hAcomp i u.2 v.2 (Subtype.val_injective.ne huv)))
  have hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y := fun i hi ↦ by
    obtain ⟨x, hx⟩ := hAne i; obtain ⟨y, hy⟩ := hAne ⟨i.val + 1, hi⟩
    exact ⟨x, hx, y, hy, hAadj i ⟨i.val + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) x hx y hy⟩
  have hP_get : ∀ (t : ℕ) (ht : t < P.length), P[t]'ht = cycleGet C hC.ne_nil (idx_b k + t) :=
    fun t ht ↦ by simp only [P, cycleSubpath_eq_map_range, List.getElem_map, List.getElem_range]
  have hno_P_to_A : ∀ i : Fin P.length, i.val < lA.val →
      ∀ j ≤ k, ∀ z ∈ A_part j, ¬ D.Adj (P[i.val]'i.isLt) z := by
    intro i hi j hj z hz hPz
    obtain ⟨R, hR, hRA⟩ := exists_directedPathFromTo_in_A_of_le hdisj hsc hstep hj hz hz₀
    have hi1 : i.val + 1 < P.length := by omega
    have hu_adj : D.Adj z₀ (cycleGet C hC.ne_nil (idx_b k + i.val + 1)) := by
      rw [show idx_b k + i.val + 1 = idx_b k + (i.val + 1) by omega, ← hP_get (i.val + 1) hi1]
      exact ((hlA z₀ hz₀).1 ⟨i.val + 1, hi1⟩).mpr (by dsimp only; omega)
    obtain ⟨C', hC', hC'len⟩ := exists_isDirectedCycle_of_insert_arc hC hR
      (fun w hw ↦ let ⟨j', _, _, hj'⟩ := hRA w hw; (hmem w).mpr ⟨j', hj'⟩)
      (idx_b k + i.val) ((hP_get i.val i.isLt) ▸ hPz) hu_adj
    have := hmax C' hC'; have := hR.1.length_pos; omega
  have hno_A_to_P : ∀ i : Fin P.length, lA.val < i.val →
      ∀ j : Fin h, k ≤ j → ∀ z ∈ A_part j, ¬ D.Adj z (P[i.val]'i.isLt) := by
    intro i hi j hj z hz hzP
    obtain ⟨R, hR, hRA⟩ := exists_directedPathFromTo_in_A_of_le hdisj hsc hstep hj hz₀ hz
    have hi1 : i.val - 1 < P.length := by omega
    have hu_adj : D.Adj (cycleGet C hC.ne_nil (idx_b k + (i.val - 1))) z₀ := by
      rw [← hP_get (i.val - 1) hi1]; exact ((hlA z₀ hz₀).2 ⟨i.val - 1, hi1⟩).mpr (by dsimp; omega)
    have hzP' : D.Adj z (cycleGet C hC.ne_nil (idx_b k + (i.val - 1) + 1)) := by
      rw [show idx_b k + (i.val - 1) + 1 = idx_b k + i.val by omega, ← hP_get i.val i.isLt]
      exact hzP
    obtain ⟨C', hC', hC'len⟩ := exists_isDirectedCycle_of_insert_arc hC hR
      (fun w hw ↦ let ⟨j', _, _, hj'⟩ := hRA w hw; (hmem w).mpr ⟨j', hj'⟩)
      (idx_b k + (i.val - 1)) hu_adj hzP'
    have := hmax C' hC'; have := hR.1.length_pos; omega
  have hBnd : B.Nodup := cycleOpenBetween_nodup hC.nodup hC.ne_nil (idx_a k) (idx_b k)
  have hBlen : #B.toFinset = B.length := List.toFinset_card_of_nodup hBnd
  obtain ⟨uB, huB, vB, hvB, HB, hHB, hHBlen_raw, hHBmem⟩ :=
    exists_isDirectedPathFromTo_of_isCompleteOn (D := D) (S := B.toFinset)
      (by simpa [List.coe_toFinset] using hBcomp k) (by rw [hBlen]; omega)
  have hHBlen : HB.length = B.length := by rwa [hBlen] at hHBlen_raw
  have huB' : uB ∈ B := List.mem_toFinset.mp huB; have hvB' : vB ∈ B := List.mem_toFinset.mp hvB
  have hno_jump : ∀ i j : Fin P.length, i.val + 2 ≤ j.val → i.val + 1 ≤ lB.val →
      lA.val ≤ j.val - 1 → ¬ D.Adj (P[i.val]'i.isLt) (P[j.val]'j.isLt) := by
    intro i j hij2 hib hja hadj
    have hi_lt := i.isLt; have hj_lt := j.isLt
    obtain ⟨hS₁, _, hS₁mem⟩ := isDirectedPathFromTo_take_drop hP.1 (by omega : 0 < i.val + 1)
      (by omega)
    obtain ⟨hS₂, _, hS₂mem⟩ := isDirectedPathFromTo_take_drop hP.1 j.isLt le_rfl
    obtain ⟨hS₃, _, hS₃mem⟩ := isDirectedPathFromTo_take_drop hP.1
      (by omega : i.val + 1 < j.val) (by omega)
    rw [List.drop_zero] at hS₁ hS₁mem; rw [List.take_length] at hS₂ hS₂mem
    have hxa_eq : P[P.length - 1]'(by omega) = cycleGet C hC.ne_nil (idx_a k) := by
      rw [← List.getLast_eq_getElem (h := hP.1.ne_nil),
        cycleSubpath_getLast hC.nodup hC.ne_nil (idx_b k) (idx_a k) hP.1.ne_nil]
    have h₁₂ : List.Disjoint (P.take (i.val + 1)) (P.drop j.val) := fun w h1 h2 ↦ by
      obtain ⟨_, _, _, _, hEq1⟩ := hS₁mem w h1; obtain ⟨_, _, _, _, hEq2⟩ := hS₂mem w h2
      have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp (hEq1.trans hEq2.symm); omega
    have h₁₂_B : List.Disjoint (P.take (i.val + 1) ++ P.drop j.val) HB := fun w h12 hwB ↦
      Finset.disjoint_left.mp hPB_disj (List.mem_toFinset.mpr ((List.mem_append.mp h12).elim
        (fun h ↦ (List.take_prefix _ P).subset h) (fun h ↦ (List.drop_suffix _ P).subset h)))
        (hHBmem w hwB)
    have hS₁₂B := isDirectedPathFromTo_append_of_adj
      (isDirectedPathFromTo_append_of_adj hS₁ hS₂ h₁₂ hadj) hHB h₁₂_B
      (hxa_eq ▸ (hends k uB (.inr huB')).1)
    have hdisj_3 : List.Disjoint ((P.take (i.val + 1) ++ P.drop j.val) ++ HB)
        ((P.take j.val).drop (i.val + 1)) := fun w hwL hw3 ↦ by
      obtain ⟨t₃, ht₃, _, _, hEq3⟩ := hS₃mem w hw3; simp only [List.mem_append] at hwL
      rcases hwL with (hw1 | hw2) | hwB
      · obtain ⟨_, _, _, _, hEq1⟩ := hS₁mem w hw1
        have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp (hEq3.trans hEq1.symm); omega
      · obtain ⟨_, _, _, _, hEq2⟩ := hS₂mem w hw2
        have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp (hEq3.trans hEq2.symm); omega
      · exact Finset.disjoint_left.mp hPB_disj
          (List.mem_toFinset.mpr (hEq3 ▸ List.getElem_mem ht₃)) (hHBmem w hwB)
    have hS₁₂B₃ := isDirectedPathFromTo_append_of_adj hS₁₂B hS₃ hdisj_3
      (((hlB vB hvB').1 ⟨i.val + 1, by omega⟩).mpr (by dsimp only; omega))
    have hdisj_z : List.Disjoint (((P.take (i.val + 1) ++ P.drop j.val) ++ HB) ++
        (P.take j.val).drop (i.val + 1)) [z₀] := fun w hwL hwz ↦ by
      rw [List.mem_singleton.mp hwz] at hwL; simp only [List.mem_append] at hwL
      refine (hmem z₀).mpr ⟨k, hz₀⟩ ?_
      rcases hwL with ((hw1 | hw2) | hwB) | hw3
      · exact cycleSubpath_subset hC.ne_nil _ _ _ ((List.take_prefix _ P).subset hw1)
      · exact cycleSubpath_subset hC.ne_nil _ _ _ ((List.drop_suffix _ P).subset hw2)
      · exact cycleOpenBetween_subset hC.ne_nil _ _ _ (List.mem_toFinset.mp (hHBmem _ hwB))
      · exact cycleSubpath_subset hC.ne_nil _ _ _
          ((List.take_prefix _ P).subset (List.mem_of_mem_drop hw3))
    have hcyc := isDirectedCycle_of_isDirectedPathFromTo
      (isDirectedPathFromTo_append_of_adj hS₁₂B₃ (isDirectedPathFromTo_singleton D z₀) hdisj_z
        (((hlA z₀ hz₀).2 ⟨j.val - 1, by omega⟩).mpr (by dsimp only; omega)))
      (((hlA z₀ hz₀).1 ⟨0, hP.1.length_pos⟩).mpr (Nat.zero_le _))
    have hmax' := hmax _ hcyc
    simp only [List.length_append, List.length_singleton, List.length_drop, List.length_take,
      hHBlen] at hmax'; omega
  rw [isKStronglyConnected_two_iff]; rintro ⟨_, h2sc⟩
  obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil B (List.length_pos_iff.mp (by omega))
  have hw₀C : w₀ ∈ C := cycleOpenBetween_subset hC.ne_nil _ _ w₀ hw₀
  have hw₀_not_P : w₀ ∉ P := fun hm ↦
    Finset.disjoint_left.mp hPB_disj (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hw₀)
  by_cases hlA_pos : 0 < lA.val
  · let v_del := P[lA.val]'lA.isLt
    let S_out : V → Prop := fun x ↦
      (∃ i : Fin P.length, i.val < lA.val ∧ x = P[i.val]'i.isLt) ∨
      (∃ j : Fin h, k < j ∧ x ∈ A_part j)
    refine not_isStronglyConnected_of_closed v_del S_out (u₀ := P[0]'hP.1.length_pos) (w₀ := w₀)
      (fun hEq ↦ by have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp hEq; omega)
      (.inl ⟨⟨0, hP.1.length_pos⟩, hlA_pos, rfl⟩)
      (fun hEq ↦ hw₀_not_P (hEq ▸ List.getElem_mem lA.isLt))
      (fun hso ↦ hso.elim (fun ⟨i, _, hEq⟩ ↦ hw₀_not_P (hEq ▸ List.getElem_mem i.isLt))
        fun ⟨j, _, hj⟩ ↦ (hmem w₀).mpr ⟨j, hj⟩ hw₀C)
      (fun x y _ hy_ne hx hxy ↦ ?_) (h2sc v_del)
    by_cases hyC : y ∈ C
    · rcases Finset.mem_union.mp (hPB_un ▸ List.mem_toFinset.mpr hyC) with hyP | hyB
      · obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hyP)
        have hi'_ne : i' ≠ lA.val := fun hEq ↦ hy_ne (by dsimp only [v_del]; subst hEq; rfl)
        by_cases hi'_lt : i' < lA.val
        · exact .inl ⟨⟨i', hi'⟩, hi'_lt, rfl⟩
        · exfalso; rcases hx with ⟨i, _, rfl⟩ | ⟨j, hj, hxj⟩
          · exact hno_jump i ⟨i', hi'⟩ (by have := i.isLt; dsimp; omega) (by omega)
              (by dsimp; omega) hxy
          · exact hno_A_to_P ⟨i', hi'⟩ (by dsimp; omega) j (le_of_lt hj) x hxj hxy
      · exfalso; rcases hx with ⟨i, _, rfl⟩ | ⟨j, hj, hxj⟩
        · have := ((hlB y (List.mem_toFinset.mp hyB)).2 i).mp hxy; omega
        · exact hBin k y (List.mem_toFinset.mp hyB) j (le_of_lt hj) x hxj hxy
    · obtain ⟨j, hj⟩ := (hmem y).mp hyC
      by_cases hkj : k < j
      · exact .inr ⟨j, hkj, hj⟩
      · exfalso; rcases hx with ⟨i, hi_lt, rfl⟩ | ⟨j', hj', hxj'⟩
        · exact hno_P_to_A i hi_lt j (le_of_not_gt hkj) y hj hxy
        · exact hAno j j' (lt_of_le_of_lt (le_of_not_gt hkj) hj') x hxj' y hj hxy
  · by_cases hlB_pos : 0 < lB.val
    · let v_del := P[1]'(by omega)
      let S_out : V → Prop := fun x ↦
        x = P[0]'hP.1.length_pos ∨ (∃ j : Fin h, k ≤ j ∧ x ∈ A_part j)
      have hno_P0_prev : ∀ j : Fin h, j < k → ∀ u ∈ A_part j,
          ¬ D.Adj (P[0]'hP.1.length_pos) u := by
        intro j hj u hu hP0u; have huC : u ∉ C := (hmem u).mpr ⟨j, hu⟩
        obtain ⟨hSt, _, hStmem⟩ :=
          isDirectedPathFromTo_take_drop hP.1 (a := 1) (b := P.length) (by omega) le_rfl
        rw [List.take_length] at hSt hStmem
        have hdisj_1 : List.Disjoint [P[0]'hP.1.length_pos, u] HB := fun w h1 hwB ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact Finset.disjoint_left.mp hPB_disj
              (List.mem_toFinset.mpr (List.getElem_mem hP.1.length_pos)) (hHBmem _ hwB)
          · exact huC (cycleOpenBetween_subset hC.ne_nil _ _ _
              (List.mem_toFinset.mp (hHBmem _ hwB)))
        have hP0_ne_u : P[0]'hP.1.length_pos ≠ u := fun hEq ↦ huC (by
          rw [← hEq, ← List.head_eq_getElem_zero hP.1.ne_nil,
            cycleSubpath_head hC.ne_nil (idx_b k) (idx_a k) hP.1.ne_nil]
          exact cycleGet_mem C hC.ne_nil (idx_b k))
        have hA_B := isDirectedPathFromTo_append_of_adj
          ⟨⟨by simp, List.nodup_cons.mpr ⟨by simpa using hP0_ne_u, List.nodup_singleton _⟩,
            List.isChain_cons_cons.mpr ⟨hP0u, List.isChain_singleton _⟩⟩, rfl, rfl⟩
          hHB hdisj_1 (hprev k j hj u hu uB (.inr huB'))
        have hdisj_2 : List.Disjoint ([P[0]'hP.1.length_pos, u] ++ HB) (P.drop 1) := by
          intro w hwL hwR; obtain ⟨t, ht, _, _, hEq⟩ := hStmem w hwR
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwL
          rcases hwL with (rfl | rfl) | hwB
          · have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp hEq; omega
          · exact huC (cycleSubpath_subset hC.ne_nil _ _ _ (hEq ▸ List.getElem_mem ht))
          · exact Finset.disjoint_left.mp hPB_disj
              (List.mem_toFinset.mpr (hEq ▸ List.getElem_mem ht)) (hHBmem _ hwB)
        have hAB_P := isDirectedPathFromTo_append_of_adj hA_B hSt hdisj_2
          (((hlB vB hvB').1 ⟨1, by omega⟩).mpr (by dsimp only; omega))
        have hdisj_3 : List.Disjoint (([P[0]'hP.1.length_pos, u] ++ HB) ++ P.drop 1) [z₀] := by
          intro w hwL hwz; rw [List.mem_singleton.mp hwz] at hwL
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwL
          rcases hwL with ((hEq | hEq) | hwB) | hwR
          · exact (hmem z₀).mpr ⟨k, hz₀⟩ (cycleSubpath_subset hC.ne_nil _ _ _
              (hEq ▸ List.getElem_mem hP.1.length_pos))
          · exact Finset.disjoint_left.mp (hdisj (Fin.ne_of_lt hj)) hu (hEq ▸ hz₀)
          · exact (hmem z₀).mpr ⟨k, hz₀⟩ (cycleOpenBetween_subset hC.ne_nil _ _ _
              (List.mem_toFinset.mp (hHBmem _ hwB)))
          · exact (hmem z₀).mpr ⟨k, hz₀⟩ (cycleSubpath_subset hC.ne_nil _ _ _
              ((List.drop_suffix 1 P).subset hwR))
        have hP_tail_eq : P[P.length - 1]'(by omega) = cycleGet C hC.ne_nil (idx_a k) := by
          rw [← List.getLast_eq_getElem (h := hP.1.ne_nil),
            cycleSubpath_getLast hC.nodup hC.ne_nil (idx_b k) (idx_a k) hP.1.ne_nil]
        have hmax' := hmax _ (isDirectedCycle_of_isDirectedPathFromTo
          (isDirectedPathFromTo_append_of_adj hAB_P (isDirectedPathFromTo_singleton D z₀)
            hdisj_3 (hP_tail_eq ▸ (hends k z₀ (.inl hz₀)).1))
          (((hlA z₀ hz₀).1 ⟨0, hP.1.length_pos⟩).mpr (Nat.zero_le _)))
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop,
          hHBlen] at hmax'; omega
      refine not_isStronglyConnected_of_closed v_del S_out (u₀ := P[0]'hP.1.length_pos) (w₀ := w₀)
        (fun hEq ↦ by have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp hEq; omega) (.inl rfl)
        (fun hEq ↦ hw₀_not_P (hEq ▸ List.getElem_mem (by omega)))
        (fun hso ↦ hso.elim (fun hEq ↦ hw₀_not_P (hEq ▸ List.getElem_mem hP.1.length_pos))
          fun ⟨j, _, hj⟩ ↦ (hmem w₀).mpr ⟨j, hj⟩ hw₀C)
        (fun x y _ hy_ne hx hxy ↦ ?_) (h2sc v_del)
      by_cases hyC : y ∈ C
      · rcases Finset.mem_union.mp (hPB_un ▸ List.mem_toFinset.mpr hyC) with hyP | hyB
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hyP)
          have hi_ne1 : i ≠ 1 := fun hEq ↦ hy_ne (by dsimp only [v_del]; subst hEq; rfl)
          by_cases hi0 : i = 0
          · exact .inl (by subst hi0; rfl)
          · exfalso; rcases hx with rfl | ⟨j, hj, hxj⟩
            · exact hno_jump ⟨0, hP.1.length_pos⟩ ⟨i, hi⟩ (by dsimp; omega) (by dsimp; omega)
                (by dsimp; omega) hxy
            · exact hno_A_to_P ⟨i, hi⟩ (by dsimp; omega) j hj x hxj hxy
        · exfalso; rcases hx with rfl | ⟨j, hj, hxj⟩
          · have h1 := ((hlB y (List.mem_toFinset.mp hyB)).2 ⟨0, hP.1.length_pos⟩).mp hxy
            dsimp only at h1; omega
          · exact hBin k y (List.mem_toFinset.mp hyB) j hj x hxj hxy
      · obtain ⟨j, hj⟩ := (hmem y).mp hyC
        by_cases hkj : k ≤ j
        · exact .inr ⟨j, hkj, hj⟩
        · exfalso; rcases hx with rfl | ⟨j', hj', hxj'⟩
          · exact hno_P0_prev j (lt_of_not_ge hkj) y hj hxy
          · exact hAno j j' (lt_of_lt_of_le (lt_of_not_ge hkj) hj') x hxj' y hj hxy
    · let v_del := P[0]'hP.1.length_pos
      let S_out : V → Prop := fun x ↦ ∃ j : Fin h, k ≤ j ∧ x ∈ A_part j
      refine not_isStronglyConnected_of_closed v_del S_out (u₀ := z₀) (w₀ := w₀)
        (fun hEq ↦ (hmem z₀).mpr ⟨k, hz₀⟩
          (hEq ▸ cycleSubpath_subset hC.ne_nil _ _ _ (List.getElem_mem hP.1.length_pos)))
        ⟨k, le_rfl, hz₀⟩ (fun hEq ↦ hw₀_not_P (hEq ▸ List.getElem_mem hP.1.length_pos))
        (fun ⟨j, _, hj⟩ ↦ (hmem w₀).mpr ⟨j, hj⟩ hw₀C)
        (fun x y _ hy_ne ⟨j', hj', hxj'⟩ hxy ↦ ?_) (h2sc v_del)
      by_cases hyC : y ∈ C
      · exfalso; rcases Finset.mem_union.mp (hPB_un ▸ List.mem_toFinset.mpr hyC) with hyP | hyB
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hyP)
          have hi0 : i ≠ 0 := fun hEq ↦ hy_ne (by dsimp only [v_del]; subst hEq; rfl)
          exact hno_A_to_P ⟨i, hi⟩ (by dsimp; omega) j' hj' x hxj' hxy
        · exact hBin k y (List.mem_toFinset.mp hyB) j' hj' x hxj' hxy
      · obtain ⟨j, hj⟩ := (hmem y).mp hyC
        by_cases hkj : k ≤ j
        · exact ⟨j, hkj, hj⟩
        · exact absurd hxy (hAno j j' (lt_of_lt_of_le (lt_of_not_ge hkj) hj') x hxj' y hj)

/-- **Theorem D, Statement III (from `IsAttachmentDecomp`)**: if `D` is `2`-strongly
connected, then every strong component `A_part k` of `D⟨V \ V(C)⟩` is a singleton and
`D⟨V \ V(C)⟩` is a transitive tournament. -/
theorem theoremD_part3 [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V} {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (h2sc : IsKStronglyConnected D 2) :
    (∀ k : Fin h, #(A_part k) = 1) ∧
      IsTransitiveTournament (D.induce {v : V | v ∉ C}) := by
  classical
  obtain ⟨_, _, _, _, hloop, _, hAne, hmem, _, _, hAadj, hAno, _⟩ :=
    isAttachmentDecomp_iff.mp hdec
  have hsing : ∀ k : Fin h, #(A_part k) = 1 := by
    intro k; by_contra hne1
    have hAk2 : 2 ≤ #(A_part k) := by have := Finset.card_pos.mpr (hAne k); omega
    obtain ⟨⟨lA, hlA⟩, ⟨lB, hlB⟩⟩ := exists_cut_at_component hdec hAk2
    rcases le_or_gt lA.val lB.val with hle | hgt
    · exact not_isKStronglyConnected_two_of_cut_le hdec hAk2 lA lB hlA hlB hle h2sc
    · have hdecrev := isAttachmentDecomp_reverse hdec
      let hCrev := isDirectedCycle_reverse_iff.mpr hC
      let P := cycleSubpath C hC.ne_nil (idx_b k) (idx_a k)
      let P' := cycleSubpath C.reverse hCrev.ne_nil
        (C.length - 1 - idx_a k.rev.rev % C.length)
        (C.length - 1 - idx_b k.rev.rev % C.length)
      have hlA_lt : lA.val < P.length := lA.isLt; have hlB_lt : lB.val < P.length := lB.isLt
      have hPeq : P' = P.reverse := by
        dsimp only [P', P]
        simpa [Fin.rev_rev] using cycleSubpath_reverse_eq_reverse hC.ne_nil (idx_a k) (idx_b k)
      have hPlen : P'.length = P.length := by rw [hPeq, List.length_reverse]
      have hP_rev_get : ∀ j : Fin P'.length, P'[j.val]'j.isLt =
          P[P.length - 1 - j.val]'(by omega) := fun j ↦ getElem_eq_of_eq_reverse hPeq j.isLt
      let lA' : Fin P'.length := ⟨P.length - 1 - lA.val, by omega⟩
      let lB' : Fin P'.length := ⟨P.length - 1 - lB.val, by omega⟩
      have hrev_cut : ∀ {S₀ : V → Prop} {l : Fin P.length} {l' : Fin P'.length},
          l'.val = P.length - 1 - l.val → IsPathCut D P S₀ l → IsPathCut D.reverse P' S₀ l' := by
        intro S₀ l l' hl' hl w hw
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
          (have hlt : P.length - 1 - j.val < P.length := by omega
           rw [reverse_adj, hP_rev_get j])
        · rw [(hl w hw).2 ⟨P.length - 1 - j.val, hlt⟩]; dsimp; omega
        · rw [(hl w hw).1 ⟨P.length - 1 - j.val, hlt⟩]; dsimp; omega
      have hB_rev : ∀ w, w ∈ cycleOpenBetween C.reverse hCrev.ne_nil
          (C.length - 1 - idx_b k.rev.rev % C.length)
          (C.length - 1 - idx_a k.rev.rev % C.length) ↔
          w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k) := fun w ↦ by
        simp only [Fin.rev_rev, cycleOpenBetween_reverse_eq_reverse hC.ne_nil, List.mem_reverse]
      exact not_isKStronglyConnected_two_of_cut_le hdecrev (k := k.rev)
        (by simpa using hAk2) lA' lB'
        (fun w hw ↦ hrev_cut rfl hlA w (by simpa using hw))
        (fun w hw ↦ hrev_cut rfl hlB w ((hB_rev w).mp hw))
        (by dsimp only [lA', lB']; omega) (isKStronglyConnected_two_reverse h2sc)
  refine ⟨hsing, isTransitiveTournament_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hloop.induce _, fun u v huv ↦ ?_⟩
    obtain ⟨i, hi⟩ := (hmem u.1).mp u.2; obtain ⟨j, hj⟩ := (hmem v.1).mp v.2
    have hij : i ≠ j := fun hEq ↦ huv (Subtype.ext (Finset.card_le_one.mp
      (le_of_eq (hsing i)) u.1 hi v.1 (hEq ▸ hj)))
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact iff_of_true (induce_adj.mpr (hAadj i j hlt u.1 hi v.1 hj))
        (fun hadj ↦ hAno i j hlt v.1 hj u.1 hi (induce_adj.mp hadj))
    · exact iff_of_false (fun hadj ↦ hAno j i hgt u.1 hi v.1 hj (induce_adj.mp hadj))
        (not_not.mpr (induce_adj.mpr (hAadj j i hgt v.1 hj u.1 hi)))
  · refine ⟨fun u v w huv hvw ↦ ?_⟩
    obtain ⟨i, hi⟩ := (hmem u.1).mp u.2; obtain ⟨j, hj⟩ := (hmem v.1).mp v.2
    obtain ⟨l, hl⟩ := (hmem w.1).mp w.2
    have hlt_comp : ∀ {a b : V} {ia ib : Fin h}, D.Adj a b →
        a ∈ A_part ia → b ∈ A_part ib → ia < ib := fun {a b ia ib} hab ha hb ↦ by
      rcases lt_trichotomy ia ib with hlt | rfl | hgt
      · exact hlt
      · exact absurd ((Finset.card_le_one.mp (le_of_eq (hsing ia)) a ha b hb) ▸ hab) (hloop b)
      · exact absurd hab (hAno ib ia hgt a ha b hb)
    exact induce_adj.mpr (hAadj i l (lt_trans (hlt_comp (induce_adj.mp huv) hi hj)
      (hlt_comp (induce_adj.mp hvw) hj hl)) u.1 hi w.1 hl)

/-- **Theorem D, Statement III (top-level)**: every `2`-strongly connected non-Hamiltonian
`M_0`-digraph `D` with longest cycle `C` has `D⟨V \ V(C)⟩` isomorphic to a transitive
tournament. -/
theorem theoremD_part3_of_isKStronglyConnected [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    (h2sc : IsKStronglyConnected D 2) :
    IsTransitiveTournament (D.induce {v : V | v ∉ C}) := by
  obtain ⟨h, hh, A_part, hAne, hpart_mem, hdisj, hsc_ind, hno_back, hstep, hC_to_A0, hAh_to_C⟩ :=
    exists_scc_anti_order_sdiff hloop hstrong hnotHam hC hmax hmey
  have hnotIso : ¬ IsIso D (twoCliqueJoinApex (Fintype.card V - C.length) (C.length - 1)) := by
    rintro ⟨φ⟩
    have h2 : IsKStronglyConnected
        (twoCliqueJoinApex (Fintype.card V - C.length) (C.length - 1)) 2 := by
      rw [isKStronglyConnected_two_iff] at h2sc ⊢
      refine ⟨by rw [← Fintype.card_congr φ.toEquiv]; exact h2sc.1, fun v a b ↦ ?_⟩
      have hsc_inv := h2sc.2 (φ.symm v)
      have hlift : ∀ x y : ↑({φ.symm v} : Set V)ᶜ,
          ReflTransGen (D.induce ({φ.symm v} : Set V)ᶜ).Adj x y →
          ReflTransGen ((twoCliqueJoinApex _ _).induce ({v} : Set _)ᶜ).Adj
            ⟨φ x.1, fun hx ↦ x.2 (by rw [← φ.symm_apply_apply x.1, hx]; rfl)⟩
            ⟨φ y.1, fun hy ↦ y.2 (by rw [← φ.symm_apply_apply y.1, hy]; rfl)⟩ := fun x y hr ↦ by
        induction hr with
        | refl => exact .refl
        | @tail _ _ _ hpq ih =>
          exact ih.tail (induce_adj.mpr (φ.map_rel_iff.mpr (induce_adj.mp hpq)))
      simpa using hlift ⟨φ.symm a.1, fun h ↦ a.2 (φ.symm.injective h)⟩
        ⟨φ.symm b.1, fun h ↦ b.2 (φ.symm.injective h)⟩
        (hsc_inv ⟨φ.symm a.1, fun h ↦ a.2 (φ.symm.injective h)⟩
          ⟨φ.symm b.1, fun h ↦ b.2 (φ.symm.injective h)⟩)
    have hCm_lt : C.length < Fintype.card V := lt_of_le_of_ne hC.nodup.length_le_card fun hEq ↦
      hnotHam (exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mp ⟨C, hC, hEq⟩)
    exact not_isKStronglyConnected_two_twoCliqueJoinApex (by omega)
      (by have := hC.two_le_length_of_isLoopless hloop; omega) h2
  obtain ⟨_, _, hdec⟩ := theoremD_part2_exists hloop hstrong hnotHam hC hmax hmey hnotIso
    hh hAne hpart_mem hdisj hsc_ind hno_back hstep hC_to_A0 hAh_to_C
  exact (theoremD_part3 hdec h2sc).2

end StatementThree

end Papers.arxiv_1911_05998
