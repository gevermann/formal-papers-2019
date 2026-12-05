module

public import Papers.arxiv_1911_05998.CycleCalculus

/-!
# Section 4 Setup and Case 1 (`arXiv:1911.05998`)

Formalization of the Section 4 setup and Case 1 of Theorem D from Samvel Kh. Darbinyan,
*Cycles of many lengths in digraphs with Meyniel-like condition* (`arXiv:1911.05998`, `main.tex`,
lines 220–246), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Setup on `A := V(D) \ V(C)`**:
   longest-cycle degree bound `degreeOn_cycle_le_of_not_mem` (`d(y, C) ≤ |C|`), induced Meyniel
   condition `hasMeynielCondition_induce_sdiff`, induced Hamilton path
   `hasDirectedHamiltonPath_induce_sdiff`, anti-topological strong-component decomposition
   `exists_scc_anti_order_sdiff`, and the Case 1 / Case 2 dichotomy `exists_two_adj_cycle_sdiff`.
2. **Case 1 (`theoremD_case1`, `theoremD_case1_cycles`)**:
   when exactly one vertex `x ∈ V(C)` is adjacent to `A`, proves `D⟨C⟩` and `D⟨A ∪ {x}⟩` are
   complete, `D ≅ [(K_{p-m} ∪ K_{m-1}) + K_1]^*`, `D` is not `2`-strongly connected,
   `d(z) ≤ p - 1` for all `z ∈ A`, and `D` contains directed cycles of every length `r ∈ [2, |C|]`.
3. **Case 2 attachment decomposition predicate (`IsAttachmentDecomp`)**:
   packages the Claim 1 & Claim 2 decomposition of `V \ V(C)` into ordered complete strong
   components `A_0, ..., A_{h-1}` and open cyclic attachment intervals `B_k` along `C`.

## Main declarations

- `Papers.arxiv_1911_05998.degreeOn_cycle_le_of_not_mem`,
  `Papers.arxiv_1911_05998.hasMeynielCondition_induce_sdiff`,
  `Papers.arxiv_1911_05998.hasDirectedHamiltonPath_induce_sdiff`,
  `Papers.arxiv_1911_05998.exists_scc_anti_order_sdiff`,
  `Papers.arxiv_1911_05998.exists_two_adj_cycle_sdiff`
- `Papers.arxiv_1911_05998.theoremD_case1`,
  `Papers.arxiv_1911_05998.theoremD_case1_cycles`
- `Papers.arxiv_1911_05998.IsAttachmentDecomp`,
  `Papers.arxiv_1911_05998.isAttachmentDecomp_iff`

## Source correspondence

- `main.tex` (`arXiv:1911.05998`, Section 4, lines 220–397):
  - Lines 223–233: `degreeOn_cycle_le_of_not_mem`, `hasMeynielCondition_induce_sdiff`,
    `hasDirectedHamiltonPath_induce_sdiff`, `exists_scc_anti_order_sdiff`.
  - Lines 235–246: `theoremD_case1`, `theoremD_case1_cycles`.
  - Lines 251–397: `IsAttachmentDecomp`, `isAttachmentDecomp_iff`.
-/

public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation

/-! ### Section 4 Setup: Degrees, Induced Hamilton Path, and SCC Ordering -/

section Setup

variable {V : Type*}

/-- **Setup (degree bound into `C`)**: since `C` is a longest directed cycle in `D`, every vertex
`y ∉ C` has `d(y, V(C)) ≤ |C|` (`main.tex` line 223, via Lemma 1). -/
theorem degreeOn_cycle_le_of_not_mem {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {y : V} (hyC : y ∉ C) :
    D.degreeOn (by classical exact C.toFinset) y ≤ C.length := by
  classical
  have hpos := hC.isDirectedPath.length_pos
  by_contra hgt
  obtain ⟨C', hC', hlen, _⟩ :=
    cycle_insertion_lemma1 hC hyC (by omega) (k := C.length + 1) (by omega) le_rfl
  have hle := hmax C' hC'; omega

/-- **Setup (`M_0` on `D⟨V \ V(C)⟩`)**: the subdigraph induced on `A := V \ V(C)` satisfies
Meyniel's condition `M_0` (`main.tex` lines 224–227). -/
theorem hasMeynielCondition_induce_sdiff [Fintype V] [DecidableEq V] {D : Digraph V}
    {C : List V} (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0) :
    (D.induce {v : V | v ∉ C}).HasMeynielCondition 0 := by
  intro y z hyz hn1 hn2
  have hyz' : y.1 ≠ z.1 := fun h ↦ hyz (Subtype.ext h)
  have hD := hmey hyz' (fun h ↦ hn1 (induce_adj.mpr h)) (fun h ↦ hn2 (induce_adj.mpr h))
  have hsplit : ∀ w : {v : V | v ∉ C},
      D.totalDegree w.1 = D.degreeOn C.toFinset w.1 + (D.induce {v : V | v ∉ C}).totalDegree w := by
    intro w
    have hcomp : Finset.univ \ C.toFinset = Finset.univ.filter (fun v : V ↦ v ∉ C) := by
      ext u; simp
    rw [totalDegree_eq_degreeOn_add_compl D C.toFinset w.1, hcomp,
      degreeOn_filter_eq_totalDegree_induce D (fun v : V ↦ v ∉ C) w.2]
  have hdy : D.degreeOn C.toFinset y.1 ≤ C.length := by
    convert degreeOn_cycle_le_of_not_mem hC hmax y.2
  have hdz : D.degreeOn C.toFinset z.1 ≤ C.length := by
    convert degreeOn_cycle_le_of_not_mem hC hmax z.2
  have hsy := hsplit y; have hsz := hsplit z
  have hcardA : Fintype.card {v : V | v ∉ C} = Fintype.card V - C.length := by
    have hf : Finset.univ.filter (· ∈ {v : V | v ∉ C}) = Finset.univ \ C.toFinset := by
      ext u; simp
    rw [Fintype.card_subtype, hf, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, List.toFinset_card_of_nodup hC.nodup]
  have hCm : C.length ≤ Fintype.card V := hC.nodup.length_le_card
  omega

/-- **Setup (Hamilton path in `D⟨V \ V(C)⟩`)**: the induced subdigraph on `A := V \ V(C)` contains
a directed Hamilton path (`main.tex` line 227, via Corollary of Theorem B). -/
theorem hasDirectedHamiltonPath_induce_sdiff [Fintype V] [DecidableEq V] {D : Digraph V}
    {C : List V} (hloop : D.IsLoopless) (hnotHam : ¬ D.HasDirectedHamiltonCycle)
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0) :
    (D.induce {v : V | v ∉ C}).HasDirectedHamiltonPath := by
  have hCm : C.length < Fintype.card V := by
    refine lt_of_le_of_ne hC.nodup.length_le_card fun hEq ↦ hnotHam ?_
    exact exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mp ⟨C, hC, hEq⟩
  have hcardA : Fintype.card {v : V | v ∉ C} = Fintype.card V - C.length := by
    have hf : Finset.univ.filter (· ∈ {v : V | v ∉ C}) = Finset.univ \ C.toFinset := by
      ext u; simp
    rw [Fintype.card_subtype, hf, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, List.toFinset_card_of_nodup hC.nodup]
  by_cases h1 : Fintype.card {v : V | v ∉ C} = 1
  · rw [hasDirectedHamiltonPath_iff]
    refine ⟨Fintype.card_pos_iff.mp (by omega),
      (finCongr h1).trans (Fintype.equivFinOfCardEq h1).symm, fun i hi ↦ ?_⟩
    omega
  · exact meyniel_hamiltonPath (hloop.induce _) (by omega)
      ((hasMeynielCondition_induce_sdiff hC hmax hmey).mono_int (by omega))

/-- **Setup (ordered SCC partition of `D⟨V \ V(C)⟩`)**: orders the strong components
`A_0, ..., A_{h-1}` of `D⟨V \ V(C)⟩` so that no arc goes from `A_j` to `A_i` for `i < j`,
every consecutive pair has an arc `A_i → A_{i+1}`, and `E(C → A_0) ≠ ∅` and `E(A_{h-1} → C) ≠ ∅`
(`main.tex` lines 108–109, 227–232). -/
theorem exists_scc_anti_order_sdiff [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle)
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0) :
    ∃ (h : ℕ) (hh : 1 ≤ h) (A_part : Fin h → Finset V),
      (∀ i : Fin h, (A_part i).Nonempty) ∧
      (∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i) ∧
      Pairwise (Disjoint on A_part) ∧
      (∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected) ∧
      (∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v) ∧
      (∀ i : Fin h, ∀ hi : i.val + 1 < h,
        ∃ u ∈ A_part i, ∃ v ∈ A_part ⟨i.val + 1, hi⟩, D.Adj u v) ∧
      (∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u) ∧
      (∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, ∃ y ∈ C, D.Adj v y) := by
  classical
  let DA := D.induce {v : V | v ∉ C}
  let _ : Fintype DA.SCC := Fintype.ofFinite DA.SCC
  have hham := hasDirectedHamiltonPath_induce_sdiff hloop hnotHam hC hmax hmey
  obtain ⟨hneA, ψ, hψ⟩ := hasDirectedHamiltonPath_iff.mp hham
  obtain ⟨e, _, _, hle_e⟩ := exists_scc_equiv_fin_anti_fintype (D := DA)
  let h := Fintype.card DA.SCC
  have hh : 1 ≤ h := Fintype.card_pos_iff.mpr ⟨DA.toSCC (Classical.arbitrary _)⟩
  let A_part : Fin h → Finset V := fun i ↦ (e.symm i.rev).finset.image Subtype.val
  have hmemA : ∀ (i : Fin h) (v : V), v ∈ A_part i ↔
      ∃ hv : v ∉ C, DA.toSCC ⟨v, hv⟩ = e.symm i.rev := by
    intro i v; simp only [A_part, Finset.mem_image, SCC.mem_finset]
    exact ⟨fun ⟨⟨w, hw⟩, hsc, hEq⟩ ↦ ⟨hEq ▸ hw, by subst hEq; exact hsc⟩,
      fun ⟨hv, hsc⟩ ↦ ⟨⟨v, hv⟩, hsc, rfl⟩⟩
  have hAne : ∀ i : Fin h, (A_part i).Nonempty := fun i ↦ by
    obtain ⟨u, hu⟩ := (e.symm i.rev).finset_nonempty
    exact ⟨u.1, (hmemA i u.1).mpr ⟨u.2, SCC.mem_finset.mp hu⟩⟩
  have hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i := fun v ↦ by
    refine ⟨fun hv ↦ ⟨(e (DA.toSCC ⟨v, hv⟩)).rev, (hmemA _ v).mpr ⟨hv, by simp⟩⟩, ?_⟩
    rintro ⟨i, hi⟩; exact ((hmemA i v).mp hi).1
  have hdisj : Pairwise (Disjoint on A_part) := by
    intro i j hij
    change Disjoint (A_part i) (A_part j)
    rw [Finset.disjoint_left]; intro v hvi hvj
    obtain ⟨_, hs1⟩ := (hmemA i v).mp hvi
    obtain ⟨_, hs2⟩ := (hmemA j v).mp hvj
    exact hij (Fin.rev_injective (e.symm.injective (hs1.symm.trans hs2)))
  have hsc_ind : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected := by
    intro i u v
    obtain ⟨huC, hsu⟩ := (hmemA i u.1).mp u.2
    obtain ⟨hvC, hsv⟩ := (hmemA i v.1).mp v.2
    have hreach := isStronglyConnected_induce_scc (e.symm i.rev) ⟨⟨u.1, huC⟩, hsu⟩
      ⟨⟨v.1, hvC⟩, hsv⟩
    have hlift : ∀ x y : ↑(e.symm i.rev).carrier,
        ReflTransGen (DA.induce (e.symm i.rev).carrier).Adj x y →
        ReflTransGen (D.induce (A_part i : Set V)).Adj
          ⟨x.1.1, (hmemA i x.1.1).mpr ⟨x.1.2, x.2⟩⟩
          ⟨y.1.1, (hmemA i y.1.1).mpr ⟨y.1.2, y.2⟩⟩ := by
      intro x y hxy; induction hxy with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        have h1 : DA.Adj a.1 b.1 := induce_adj.mp hab
        have h2 : D.Adj a.1.1 b.1.1 := induce_adj.mp h1
        exact ih.tail (induce_adj.mpr h2)
    exact hlift _ _ hreach
  have hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v := by
    intro i j hij u hu v hv huv
    obtain ⟨huC, hsu⟩ := (hmemA j u).mp hu
    obtain ⟨hvC, hsv⟩ := (hmemA i v).mp hv
    have hle : DA.toSCC ⟨u, huC⟩ ≤ DA.toSCC ⟨v, hvC⟩ := toSCC_le_of_adj (induce_adj.mpr huv)
    rw [hsu, hsv] at hle
    have hrev := hle_e hle
    simp only [Equiv.apply_symm_apply] at hrev
    have hlt_rev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    exact not_le_of_gt hlt_rev hrev
  have hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ u ∈ A_part i, ∃ v ∈ A_part ⟨i.val + 1, hi⟩, D.Adj u v := by
    intro i hi
    let nA := Fintype.card {v : V | v ∉ C}
    let idx : Fin nA → Fin h := fun t ↦ (e (DA.toSCC (ψ t))).rev
    have hidx_mono : ∀ t : ℕ, (ht : t + 1 < nA) →
        (idx ⟨t, by omega⟩).val ≤ (idx ⟨t + 1, ht⟩).val := by
      intro t ht
      have hle : DA.toSCC (ψ ⟨t, by omega⟩) ≤ DA.toSCC (ψ ⟨t + 1, ht⟩) :=
        toSCC_le_of_adj (hψ t ht)
      have hanti := hle_e hle
      exact Fin.le_def.mp (Fin.rev_le_rev.mpr hanti)
    have hidx_surj : ∀ k : Fin h, ∃ t : Fin nA, (idx t).val = k.val := by
      intro k
      obtain ⟨w, hw⟩ := DA.toSCC_surjective (e.symm k.rev)
      refine ⟨ψ.symm w, ?_⟩
      simp only [idx, Equiv.apply_symm_apply, hw, Fin.rev_rev]
    obtain ⟨t₀, ht₀⟩ := hidx_surj i
    obtain ⟨t₁, ht₁⟩ := hidx_surj ⟨i.val + 1, hi⟩
    have hmono_range : ∀ a b : Fin nA, a.val ≤ b.val → (idx a).val ≤ (idx b).val := by
      rintro ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hab
      change a ≤ b at hab
      have hrec : ∀ (d : ℕ) (hd : a + d < nA),
          (idx ⟨a, ha_lt⟩).val ≤ (idx ⟨a + d, hd⟩).val := by
        intro d; induction d with
        | zero => intro _; exact le_rfl
        | succ d ihd =>
          intro hlt
          exact (ihd (by omega)).trans (hidx_mono (a + d) hlt)
      have hb := hrec (b - a) (by omega)
      have heq : (⟨a + (b - a), by omega⟩ : Fin nA) = ⟨b, hb_lt⟩ :=
        Fin.ext (Nat.add_sub_of_le hab)
      rwa [heq] at hb
    have ht₀₁ : t₀.val < t₁.val := by
      by_contra hge
      have hle := hmono_range t₁ t₀ (Nat.le_of_not_lt hge)
      have ht₁' : (idx t₁).val = i.val + 1 := ht₁
      omega
    let S_le : Finset (Fin nA) := Finset.univ.filter fun t ↦ t.val ≤ t₁.val ∧ (idx t).val ≤ i.val
    have ht₀S : t₀ ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt ht₀₁, by omega⟩
    obtain ⟨t, htS, htmax⟩ := S_le.exists_max_image (fun t ↦ t.val) ⟨t₀, ht₀S⟩
    obtain ⟨ht_le_t₁, hidx_t⟩ := (Finset.mem_filter.mp htS).2
    have ht_lt_t₁ : t.val < t₁.val := lt_of_le_of_ne ht_le_t₁ fun hEq ↦ by
      have : idx t = idx t₁ := congrArg idx (Fin.ext hEq)
      have hval := congrArg Fin.val this
      have ht₁' : (idx t₁).val = i.val + 1 := ht₁
      omega
    have ht1_lt : t.val + 1 < nA := lt_of_le_of_lt (Nat.succ_le_of_lt ht_lt_t₁) t₁.isLt
    have hidx_t1_gt : i.val < (idx ⟨t.val + 1, ht1_lt⟩).val := by
      by_contra hle_i
      have ht1S : (⟨t.val + 1, ht1_lt⟩ : Fin nA) ∈ S_le :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Nat.lt_succ_of_le ht_lt_t₁),
          Nat.not_lt.mp hle_i⟩
      have hmax_le := htmax _ ht1S
      change t.val + 1 ≤ t.val at hmax_le
      omega
    have hidx_t1_le : (idx ⟨t.val + 1, ht1_lt⟩).val ≤ i.val + 1 := by
      have hle := hmono_range ⟨t.val + 1, ht1_lt⟩ t₁ ht_lt_t₁
      have ht₁' : (idx t₁).val = i.val + 1 := ht₁
      omega
    have hidx_t_ge : i.val ≤ (idx t).val := by
      have ht₀_le : t₀.val ≤ t.val := htmax t₀ ht₀S
      have hle := hmono_range t₀ t ht₀_le
      omega
    have heq_t : (e (DA.toSCC (ψ t))).rev = i := Fin.ext (by
      have h1 : (idx t).val = i.val := by omega
      exact h1)
    have heq_t1 : (e (DA.toSCC (ψ ⟨t.val + 1, ht1_lt⟩))).rev = ⟨i.val + 1, hi⟩ := Fin.ext (by
      have h1 : (idx ⟨t.val + 1, ht1_lt⟩).val = i.val + 1 := by omega
      exact h1)
    refine ⟨(ψ t).1, (hmemA i _).mpr ⟨(ψ t).2, e.injective (Fin.rev_injective (by simp [heq_t]))⟩,
      (ψ ⟨t.val + 1, ht1_lt⟩).1,
      (hmemA ⟨i.val + 1, hi⟩ _).mpr ⟨(ψ ⟨t.val + 1, ht1_lt⟩).2,
        e.injective (Fin.rev_injective (by simp [heq_t1]))⟩,
      induce_adj.mp (hψ t ht1_lt)⟩
  have hC_to_A0 : ∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u := by
    let S : Set V := (A_part ⟨0, hh⟩ : Set V)ᶜ
    have hSne : S.Nonempty := ⟨C.head hC.ne_nil, fun hmem ↦
      ((hmemA ⟨0, hh⟩ _).mp hmem).1 (List.head_mem hC.ne_nil)⟩
    have hSnu : S ≠ Set.univ := by
      obtain ⟨u₀, hu₀⟩ := hAne ⟨0, hh⟩
      intro huniv
      have hu₀S : u₀ ∈ S := huniv ▸ Set.mem_univ _
      exact hu₀S hu₀
    obtain ⟨x, hxS, u, huS, hxu⟩ := hstrong.exists_adj_mem_notMem hSne hSnu
    have huA0 : u ∈ A_part ⟨0, hh⟩ := by by_contra h; exact huS h
    have hxC : x ∈ C := by
      by_contra hxA
      obtain ⟨j, hj⟩ := (hpart_mem x).mp hxA
      have hj0 : (⟨0, hh⟩ : Fin h) < j :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦
          hxS (by have hEq : j = ⟨0, hh⟩ := Fin.ext h0; rw [← hEq]; exact hj))
      exact hno_back ⟨0, hh⟩ j hj0 x hj u huA0 hxu
    exact ⟨x, hxC, u, huA0, hxu⟩
  have hAh_to_C : ∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, ∃ y ∈ C, D.Adj v y := by
    let last : Fin h := ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩
    let S : Set V := (A_part last : Set V)
    have hSne : S.Nonempty := hAne last
    have hSnu : S ≠ Set.univ := fun huniv ↦ by
      have hcS : C.head hC.ne_nil ∈ S := huniv ▸ Set.mem_univ _
      exact ((hmemA last _).mp hcS).1 (List.head_mem hC.ne_nil)
    obtain ⟨v, hvS, y, hyS, hvy⟩ := hstrong.exists_adj_mem_notMem hSne hSnu
    have hyC : y ∈ C := by
      by_contra hyA
      obtain ⟨i, hi⟩ := (hpart_mem y).mp hyA
      have hih : i < last := lt_of_le_of_ne
        (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt i.isLt))
        fun hEq ↦ hyS (by dsimp [S]; rw [← hEq]; exact hi)
      exact hno_back i last hih v hvS y hi hvy
    exact ⟨v, hvS, y, hyC, hvy⟩
  exact ⟨h, hh, A_part, hAne, hpart_mem, hdisj, hsc_ind, hno_back, hstep, hC_to_A0, hAh_to_C⟩

/-- **Case 1 / Case 2 dichotomy**: if a strongly connected non-Hamiltonian `M_0`-digraph `D`
does not fall in Case 1 (uniqueness of a vertex on `C` adjacent to `A`), then at least two
distinct vertices on `C` are adjacent to vertices outside `C` (`main.tex` line 247). -/
theorem exists_two_adj_cycle_sdiff [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle)
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    (hnotCase1 : ¬ ∃! x : V, x ∈ C ∧ ∃ z : V, z ∉ C ∧ (D.Adj x z ∨ D.Adj z x)) :
    ∃ x₁ ∈ C, ∃ x₂ ∈ C, x₁ ≠ x₂ ∧
      (∃ z₁ : V, z₁ ∉ C ∧ (D.Adj x₁ z₁ ∨ D.Adj z₁ x₁)) ∧
      (∃ z₂ : V, z₂ ∉ C ∧ (D.Adj x₂ z₂ ∨ D.Adj z₂ x₂)) := by
  obtain ⟨h, hh, A_part, _, hpart_mem, _, _, _, _, hC_to_A0, _⟩ :=
    exists_scc_anti_order_sdiff hloop hstrong hnotHam hC hmax hmey
  obtain ⟨x₁, hx₁C, u₁, hu₁A, hx₁u₁⟩ := hC_to_A0
  have hu₁C : u₁ ∉ C := (hpart_mem u₁).mpr ⟨⟨0, hh⟩, hu₁A⟩
  have hex₁ : ∃ z₁ : V, z₁ ∉ C ∧ (D.Adj x₁ z₁ ∨ D.Adj z₁ x₁) := ⟨u₁, hu₁C, .inl hx₁u₁⟩
  by_contra hno
  apply hnotCase1
  refine ⟨x₁, ⟨hx₁C, hex₁⟩, fun y ⟨hyC, hyz⟩ ↦ ?_⟩
  by_contra hyx₁
  exact hno ⟨x₁, hx₁C, y, hyC, Ne.symm hyx₁, hex₁, hyz⟩

end Setup

/-! ### Section 4, Case 1 (`main.tex` lines 235–246) -/

section CaseOne

variable {V : Type*}

/-- **Theorem D, Case 1** (`main.tex` lines 235–246): if `C` is a longest cycle in a strongly
connected non-Hamiltonian `M_0`-digraph `D` and exactly one vertex `x ∈ V(C)` is adjacent to
`A := V(D) \ V(C)`, then `D⟨C⟩` and `D⟨A ∪ {x}⟩` are complete digraphs,
`D ≅ [(K_{p-m} ∪ K_{m-1}) + K_1]^*`, `D` is not `2`-strongly connected, and `d(z) ≤ p - 1` for every
`z ∈ A`. -/
theorem theoremD_case1 [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hnotHam : ¬ D.HasDirectedHamiltonCycle)
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    (huniq : ∃! x : V, x ∈ C ∧ ∃ z : V, z ∉ C ∧ (D.Adj x z ∨ D.Adj z x)) :
    D.IsCompleteOn {v : V | v ∈ C} ∧
      (∃ x : V, x ∈ C ∧ D.IsCompleteOn {v : V | v = x ∨ v ∉ C}) ∧
      IsIso D (twoCliqueJoinApex (Fintype.card V - C.length) (C.length - 1)) ∧
      ¬ IsKStronglyConnected D 2 ∧
      ∀ z : V, z ∉ C → D.totalDegree z ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨x, ⟨hxC, _⟩, hx_uniq⟩ := huniq
  have hno_cross : ∀ y ∈ C, y ≠ x → ∀ z : V, z ∉ C → ¬ D.Adj y z ∧ ¬ D.Adj z y := by
    intro y hyC hyx z hzC
    refine ⟨fun hyz ↦ hyx (hx_uniq y ⟨hyC, z, hzC, .inl hyz⟩),
      fun hzy ↦ hyx (hx_uniq y ⟨hyC, z, hzC, .inr hzy⟩)⟩
  let A : Finset V := Finset.univ \ C.toFinset
  let C_er : Finset V := C.toFinset.erase x
  have hC2 : 2 ≤ C.length := hC.two_le_length_of_isLoopless hloop
  have hCm : C.length < Fintype.card V := by
    refine lt_of_le_of_ne hC.nodup.length_le_card fun hEq ↦ hnotHam ?_
    exact exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mp ⟨C, hC, hEq⟩
  have hAcard : #A = Fintype.card V - C.length := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      List.toFinset_card_of_nodup hC.nodup]
  have hCercard : #C_er = C.length - 1 := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hxC), List.toFinset_card_of_nodup hC.nodup]
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hCerne : C_er.Nonempty := Finset.card_pos.mp (by omega)
  have heq_all : ∀ y ∈ C_er, ∀ z ∈ A,
      D.degreeOn C.toFinset y = 2 * (C.length - 1) ∧
      D.degreeOn {x} z = 2 ∧
      D.degreeOn A z = 2 * (Fintype.card V - C.length - 1) := by
    intro y hy z hz
    have hyC : y ∈ C := List.mem_toFinset.mp (Finset.mem_erase.mp hy).2
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hzC : z ∉ C := fun h ↦ (Finset.mem_sdiff.mp hz).2 (List.mem_toFinset.mpr h)
    have hyz : y ≠ z := fun hEq ↦ hzC (hEq ▸ hyC)
    have hnc := hno_cross y hyC hyx z hzC
    have hM := hmey hyz hnc.1 hnc.2
    have hty : D.totalDegree y = D.degreeOn C.toFinset y + D.degreeOn A y :=
      totalDegree_eq_degreeOn_add_compl D C.toFinset y
    have hAy0 : D.degreeOn A y = 0 := degreeOn_eq_zero_of_not_adj D fun w hw ↦ by
      have hwC : w ∉ C := fun h ↦ (Finset.mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)
      exact ⟨(hno_cross y hyC hyx w hwC).1, (hno_cross y hyC hyx w hwC).2⟩
    have hdy_ub : D.degreeOn C.toFinset y ≤ 2 * (C.length - 1) := by
      have := D.degreeOn_le_two_mul_card_sub_one hloop (List.mem_toFinset.mpr hyC)
      rwa [List.toFinset_card_of_nodup hC.nodup] at this
    have htz : D.totalDegree z = D.degreeOn C.toFinset z + D.degreeOn A z :=
      totalDegree_eq_degreeOn_add_compl D C.toFinset z
    have hC_eq : C.toFinset = {x} ∪ C_er := by
      rw [← Finset.insert_erase (List.mem_toFinset.mpr hxC), Finset.insert_eq]
    have hCz_split : D.degreeOn C.toFinset z = D.degreeOn {x} z + D.degreeOn C_er z := by
      rw [hC_eq, degreeOn_union_disjoint D
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x _)) z]
    have hCerz0 : D.degreeOn C_er z = 0 := degreeOn_eq_zero_of_not_adj D fun w hw ↦ by
      have hwC : w ∈ C := List.mem_toFinset.mp (Finset.mem_erase.mp hw).2
      have hwx : w ≠ x := (Finset.mem_erase.mp hw).1
      exact ⟨(hno_cross w hwC hwx z hzC).2, (hno_cross w hwC hwx z hzC).1⟩
    have hxz_ub : D.degreeOn {x} z ≤ 2 := by
      have := D.degreeOn_le_two_mul_card {x} z; simpa using this
    have hdz_ub : D.degreeOn A z ≤ 2 * (Fintype.card V - C.length - 1) := by
      have := D.degreeOn_le_two_mul_card_sub_one hloop hz; rwa [hAcard] at this
    omega
  have hC_comp : D.IsCompleteOn {v : V | v ∈ C} := by
    intro u hu v hv huv
    obtain ⟨z₀, hz₀⟩ := hAne
    by_cases hux : u = x
    · subst hux
      have hvEr : v ∈ C_er := Finset.mem_erase.mpr ⟨huv.symm, List.mem_toFinset.mpr hv⟩
      have hdeg := (heq_all v hvEr z₀ hz₀).1
      rw [← List.toFinset_card_of_nodup hC.nodup] at hdeg
      exact (adj_both_of_mem_of_degreeOn_eq_two_mul_card_sub_one hloop
        (List.mem_toFinset.mpr hv) hdeg (List.mem_toFinset.mpr hu) huv).2
    · have huEr : u ∈ C_er := Finset.mem_erase.mpr ⟨hux, List.mem_toFinset.mpr hu⟩
      have hdeg := (heq_all u huEr z₀ hz₀).1
      rw [← List.toFinset_card_of_nodup hC.nodup] at hdeg
      exact (adj_both_of_mem_of_degreeOn_eq_two_mul_card_sub_one hloop
        (List.mem_toFinset.mpr hu) hdeg (List.mem_toFinset.mpr hv) huv.symm).1
  have hxA_adj : ∀ z : V, z ∉ C → D.Adj x z ∧ D.Adj z x := by
    intro z hzC
    obtain ⟨y₀, hy₀⟩ := hCerne
    have hzA : z ∈ A :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hzC (List.mem_toFinset.mp h)⟩
    have hdeg := (heq_all y₀ hy₀ z hzA).2.1
    have hadj := adj_both_of_degreeOn_eq_two_mul_card (by simpa using hdeg)
      (Finset.mem_singleton_self x)
    exact ⟨hadj.2, hadj.1⟩
  have hAx_comp : D.IsCompleteOn {v : V | v = x ∨ v ∉ C} := by
    intro u hu v hv huv
    rcases hu with rfl | huC <;> rcases hv with rfl | hvC
    · exact (huv rfl).elim
    · exact (hxA_adj v hvC).1
    · exact (hxA_adj u huC).2
    · obtain ⟨y₀, hy₀⟩ := hCerne
      have huA : u ∈ A :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ huC (List.mem_toFinset.mp h)⟩
      have hvA : v ∈ A :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hvC (List.mem_toFinset.mp h)⟩
      have hdeg := (heq_all y₀ hy₀ u huA).2.2
      rw [← hAcard] at hdeg
      exact (adj_both_of_mem_of_degreeOn_eq_two_mul_card_sub_one hloop huA hdeg hvA huv.symm).1
  let n₁ := Fintype.card V - C.length
  let n₂ := C.length - 1
  let eA : A ≃ Fin n₁ := Fintype.equivFinOfCardEq (by simp [hAcard, n₁])
  let eC : C_er ≃ Fin n₂ := Fintype.equivFinOfCardEq (by simp [hCercard, n₂])
  let toApex : V → (Fin n₁ ⊕ Fin n₂) ⊕ Unit := fun v ↦
    if hvA : v ∈ A then .inl (.inl (eA ⟨v, hvA⟩))
    else if hvC : v ∈ C_er then .inl (.inr (eC ⟨v, hvC⟩))
    else .inr ()
  let fromApex : (Fin n₁ ⊕ Fin n₂) ⊕ Unit → V := fun s ↦
    match s with
    | .inl (.inl i) => (eA.symm i).1
    | .inl (.inr j) => (eC.symm j).1
    | .inr () => x
  have h_eq_x : ∀ v : V, v ∉ A → v ∉ C_er → v = x := fun v hvA hvC ↦ by
    have hv_memC : v ∈ C := by
      by_contra h
      exact hvA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ h (List.mem_toFinset.mp hm)⟩)
    by_contra hvx
    exact hvC (Finset.mem_erase.mpr ⟨hvx, List.mem_toFinset.mpr hv_memC⟩)
  have hleft : LeftInverse fromApex toApex := fun v ↦ by
    dsimp [toApex]
    split_ifs with hvA hvC
    · simp [fromApex]
    · simp [fromApex]
    · exact (h_eq_x v hvA hvC).symm
  have hright : RightInverse fromApex toApex := fun s ↦ by
    rcases s with (i | j) | ⟨⟩
    · have hi : (eA.symm i).1 ∈ A := (eA.symm i).2
      simp [fromApex, toApex, hi]
    · have hj : (eC.symm j).1 ∈ C_er := (eC.symm j).2
      have hnotA : (eC.symm j).1 ∉ A := fun hA ↦
        (Finset.mem_sdiff.mp hA).2 (Finset.mem_erase.mp hj).2
      simp [fromApex, toApex, hj, hnotA]
    · have hnotA : x ∉ A := fun hA ↦ (Finset.mem_sdiff.mp hA).2 (List.mem_toFinset.mpr hxC)
      have hnotC : x ∉ C_er := Finset.notMem_erase x _
      simp [fromApex, toApex, hnotA, hnotC]
  let φ : V ≃ (Fin n₁ ⊕ Fin n₂) ⊕ Unit := ⟨toApex, fromApex, hleft, hright⟩
  have hto_A : ∀ {v : V} (hv : v ∈ A), toApex v = .inl (.inl (eA ⟨v, hv⟩)) := fun {v} hv ↦ by
    simp [toApex, hv]
  have hto_C : ∀ {v : V} (hv : v ∈ C_er), toApex v = .inl (.inr (eC ⟨v, hv⟩)) := fun {v} hv ↦ by
    have hnotA : v ∉ A := fun hA ↦ (Finset.mem_sdiff.mp hA).2 (Finset.mem_erase.mp hv).2
    simp [toApex, hnotA, hv]
  have hto_x : toApex x = .inr () := by
    have hnotA : x ∉ A := fun hA ↦ (Finset.mem_sdiff.mp hA).2 (List.mem_toFinset.mpr hxC)
    have hnotC : x ∉ C_er := Finset.notMem_erase x _
    simp [toApex, hnotA, hnotC]
  have hmem_cases : ∀ v : V, v ∈ A ∨ v ∈ C_er ∨ v = x := fun v ↦ by
    by_cases hvA : v ∈ A
    · exact .inl hvA
    · by_cases hvC : v ∈ C_er
      · exact .inr (.inl hvC)
      · exact .inr (.inr (h_eq_x v hvA hvC))
  have hiso : D.Iso (twoCliqueJoinApex n₁ n₂) :=
    ⟨φ, fun {u v} ↦ by
      simp only [twoCliqueJoinApex_adj, ne_eq, φ, Equiv.coe_fn_mk]
      rcases hmem_cases u with huA | huC | hux <;> rcases hmem_cases v with hvA | hvC | hvx
      · have huC : u ∉ C := fun h ↦ (Finset.mem_sdiff.mp huA).2 (List.mem_toFinset.mpr h)
        have hvC : v ∉ C := fun h ↦ (Finset.mem_sdiff.mp hvA).2 (List.mem_toFinset.mpr h)
        rw [hto_A huA, hto_A hvA]
        refine ⟨fun ⟨hne, _⟩ ↦ hAx_comp (.inr huC) (.inr hvC) fun hEq ↦ hne (by subst hEq; rfl),
          fun huv ↦ ⟨fun hEq ↦ hloop u ?_, trivial⟩⟩
        have hEq' : (⟨u, huA⟩ : A) = ⟨v, hvA⟩ := eA.injective (Sum.inl.inj (Sum.inl.inj hEq))
        have huv_eq : u = v := Subtype.ext_iff.mp hEq'
        exact huv_eq ▸ huv
      · have huC : u ∉ C := fun h ↦ (Finset.mem_sdiff.mp huA).2 (List.mem_toFinset.mpr h)
        have hvC_mem : v ∈ C := List.mem_toFinset.mp (Finset.mem_erase.mp hvC).2
        have hvx : v ≠ x := (Finset.mem_erase.mp hvC).1
        rw [hto_A huA, hto_C hvC]
        exact ⟨fun ⟨_, hf⟩ ↦ False.elim hf,
          fun huv ↦ False.elim ((hno_cross v hvC_mem hvx u huC).2 huv)⟩
      · have huC : u ∉ C := fun h ↦ (Finset.mem_sdiff.mp huA).2 (List.mem_toFinset.mpr h)
        rw [hto_A huA, hvx, hto_x]
        exact ⟨fun _ ↦ (hxA_adj u huC).2, fun _ ↦ ⟨by simp, trivial⟩⟩
      · have huC_mem : u ∈ C := List.mem_toFinset.mp (Finset.mem_erase.mp huC).2
        have hux : u ≠ x := (Finset.mem_erase.mp huC).1
        have hvC : v ∉ C := fun h ↦ (Finset.mem_sdiff.mp hvA).2 (List.mem_toFinset.mpr h)
        rw [hto_C huC, hto_A hvA]
        exact ⟨fun ⟨_, hf⟩ ↦ False.elim hf,
          fun huv ↦ False.elim ((hno_cross u huC_mem hux v hvC).1 huv)⟩
      · have huC_mem : u ∈ C := List.mem_toFinset.mp (Finset.mem_erase.mp huC).2
        have hvC_mem : v ∈ C := List.mem_toFinset.mp (Finset.mem_erase.mp hvC).2
        rw [hto_C huC, hto_C hvC]
        refine ⟨fun ⟨hne, _⟩ ↦ hC_comp huC_mem hvC_mem fun hEq ↦ hne (by subst hEq; rfl),
          fun huv ↦ ⟨fun hEq ↦ hloop u ?_, trivial⟩⟩
        have hEq' : (⟨u, huC⟩ : C_er) = ⟨v, hvC⟩ := eC.injective (Sum.inr.inj (Sum.inl.inj hEq))
        have huv_eq : u = v := Subtype.ext_iff.mp hEq'
        exact huv_eq ▸ huv
      · have huC_mem : u ∈ C := List.mem_toFinset.mp (Finset.mem_erase.mp huC).2
        have hux : u ≠ x := (Finset.mem_erase.mp huC).1
        rw [hto_C huC, hvx, hto_x]
        exact ⟨fun _ ↦ hC_comp huC_mem hxC hux, fun _ ↦ ⟨by simp, trivial⟩⟩
      · have hvC : v ∉ C := fun h ↦ (Finset.mem_sdiff.mp hvA).2 (List.mem_toFinset.mpr h)
        rw [hux, hto_x, hto_A hvA]
        exact ⟨fun _ ↦ (hxA_adj v hvC).1, fun _ ↦ ⟨by simp, trivial⟩⟩
      · have hvC_mem : v ∈ C := List.mem_toFinset.mp (Finset.mem_erase.mp hvC).2
        have hvx : v ≠ x := (Finset.mem_erase.mp hvC).1
        rw [hux, hto_x, hto_C hvC]
        exact ⟨fun _ ↦ hC_comp hxC hvC_mem hvx.symm, fun _ ↦ ⟨by simp, trivial⟩⟩
      · rw [hux, hvx, hto_x]
        exact ⟨fun ⟨hne, _⟩ ↦ False.elim (hne rfl), fun hxx ↦ False.elim (hloop x hxx)⟩⟩
  have hnot2 : ¬ IsKStronglyConnected D 2 := by
    rw [isKStronglyConnected_two_iff]; rintro ⟨_, h2⟩
    obtain ⟨z₀, hz₀⟩ := hAne
    obtain ⟨y₀, hy₀⟩ := hCerne
    have hz_ne_x : z₀ ≠ x := fun hEq ↦ (Finset.mem_sdiff.mp hz₀).2
      (hEq ▸ List.mem_toFinset.mpr hxC)
    have hy_ne_x : y₀ ≠ x := (Finset.mem_erase.mp hy₀).1
    have hreach : ∀ w : ↑({x} : Set V)ᶜ,
        ReflTransGen (D.induce ({x} : Set V)ᶜ).Adj ⟨z₀, hz_ne_x⟩ w → w.1 ∈ A := by
      intro w hr; induction hr with
      | refl => exact hz₀
      | @tail a b _ hab ih =>
        have haC : a.1 ∉ C := fun h ↦ (Finset.mem_sdiff.mp ih).2 (List.mem_toFinset.mpr h)
        by_contra hbA
        have hbC : b.1 ∈ C := by
          by_contra h
          exact hbA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ h (List.mem_toFinset.mp hm)⟩)
        exact (hno_cross b.1 hbC b.2 a.1 haC).2 (induce_adj.mp hab)
    have hyA := hreach ⟨y₀, hy_ne_x⟩ (h2 x ⟨z₀, hz_ne_x⟩ ⟨y₀, hy_ne_x⟩)
    exact (Finset.mem_sdiff.mp hyA).2 (Finset.mem_erase.mp hy₀).2
  have hAx_card : #(insert x A) = Fintype.card V - C.length + 1 := by
    rw [Finset.card_insert_of_notMem
      (fun h ↦ (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hxC)), hAcard]
  obtain ⟨CAx, hCAx, hCAx_len, _⟩ := exists_isDirectedCycle_of_isCompleteOn (S := insert x A)
    (fun u hu v hv huv ↦ by
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, A, Finset.mem_sdiff,
        Finset.mem_univ, List.mem_toFinset, true_and] at hu hv
      exact hAx_comp hu hv huv) (by omega)
  have hm_ge : Fintype.card V - C.length + 1 ≤ C.length := by
    have := hmax CAx hCAx; omega
  have hdeg_z : ∀ z : V, z ∉ C → D.totalDegree z ≤ Fintype.card V - 1 := by
    intro z hzC
    obtain ⟨y₀, hy₀⟩ := hCerne
    have hzA : z ∈ A :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hzC (List.mem_toFinset.mp h)⟩
    have heq := heq_all y₀ hy₀ z hzA
    have htz : D.totalDegree z = D.degreeOn C.toFinset z + D.degreeOn A z :=
      totalDegree_eq_degreeOn_add_compl D C.toFinset z
    have hC_eq : C.toFinset = {x} ∪ C_er := by
      rw [← Finset.insert_erase (List.mem_toFinset.mpr hxC), Finset.insert_eq]
    have hCz_split : D.degreeOn C.toFinset z = D.degreeOn {x} z + D.degreeOn C_er z := by
      rw [hC_eq, degreeOn_union_disjoint D
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x _)) z]
    have hCerz0 : D.degreeOn C_er z = 0 := degreeOn_eq_zero_of_not_adj D fun w hw ↦ by
      have hwC : w ∈ C := List.mem_toFinset.mp (Finset.mem_erase.mp hw).2
      have hwx : w ≠ x := (Finset.mem_erase.mp hw).1
      exact ⟨(hno_cross w hwC hwx z hzC).2, (hno_cross w hwC hwx z hzC).1⟩
    omega
  exact ⟨hC_comp, ⟨x, hxC, hAx_comp⟩, ⟨hiso⟩, hnot2, hdeg_z⟩

/-- **Theorem D, Case 1 cycle lengths**: in Case 1, since `D⟨C⟩` is complete, `D` contains directed
cycles of every length `r ∈ [2, |C|]`. -/
theorem theoremD_case1_cycles [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hnotHam : ¬ D.HasDirectedHamiltonCycle)
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    (huniq : ∃! x : V, x ∈ C ∧ ∃ z : V, z ∉ C ∧ (D.Adj x z ∨ D.Adj z x))
    {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ C.length) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r := by
  classical
  have hC_comp := (theoremD_case1 hloop hnotHam hC hmax hmey huniq).1
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
    (s := C.toFinset) (n := r) (by rwa [List.toFinset_card_of_nodup hC.nodup])
  obtain ⟨C', hC', hlen, _⟩ := exists_isDirectedCycle_of_isCompleteOn (S := S)
    (fun u hu v hv huv ↦ hC_comp (List.mem_toFinset.mp (hSsub hu))
      (List.mem_toFinset.mp (hSsub hv)) huv) (by omega)
  exact ⟨C', hC', hlen.trans hScard⟩

end CaseOne

/-! ### Case 2 Attachment Decomposition Predicate (`main.tex` Claims 1 & 2) -/

section AttachmentDecomp

variable {V : Type*}

/-- Predicate expressing the Claim 1 & Claim 2 Case 2 structural decomposition of `V \ V(C)`
into ordered complete strong components `A_part k` (`0 ≤ k < h`) together with their cyclic
attachment intervals `B_k = cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)` along a longest
directed cycle `C` (`main.tex` lines 251–397). -/
def IsAttachmentDecomp [Fintype V] (D : Digraph V) {C : List V} (hC : D.IsDirectedCycle C)
    (h : ℕ) (A_part : Fin h → Finset V) (idx_a idx_b : Fin h → ℕ) : Prop :=
  1 ≤ h ∧
  (∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length) ∧
  D.IsStronglyConnected ∧
  D.HasMeynielCondition 0 ∧
  D.IsLoopless ∧
  ¬ D.HasDirectedHamiltonCycle ∧
  (∀ i : Fin h, (A_part i).Nonempty) ∧
  (∀ v : V, v ∉ C ↔ ∃ k : Fin h, v ∈ A_part k) ∧
  Pairwise (Disjoint on A_part) ∧
  (∀ k : Fin h, D.IsCompleteOn (A_part k : Set V)) ∧
  (∀ i j : Fin h, i < j → ∀ u ∈ A_part i, ∀ v ∈ A_part j, D.Adj u v) ∧
  (∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v) ∧
  (∀ k : Fin h, idx_a k % C.length ≠ idx_b k % C.length) ∧
  (∀ k : Fin h, ∃ u ∈ A_part k, D.Adj (cycleGet C hC.ne_nil (idx_a k)) u) ∧
  (∀ k : Fin h, ∃ v ∈ A_part k, D.Adj v (cycleGet C hC.ne_nil (idx_b k))) ∧
  (∀ k : Fin h, 1 ≤ (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length) ∧
  (∀ k : Fin h,
    D.IsCompleteOn {v : V | v ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)}) ∧
  (∀ k : Fin h, ∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
    ∀ j ≤ k, ∀ z ∈ A_part j, ¬ D.Adj y z) ∧
  (∀ k : Fin h, ∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
    ∀ j : Fin h, k ≤ j → ∀ z ∈ A_part j, ¬ D.Adj z y) ∧
  (∀ k : Fin h, ∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
    D.degreeOn (by classical exact C.toFinset) y =
      C.length + (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length - 1) ∧
  (∀ k : Fin h, ∀ z ∈ A_part k,
    D.degreeOn (by classical exact C.toFinset) z =
      C.length - (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length + 1) ∧
  (∀ k : Fin h, #(A_part k) ≤ (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length) ∧
  (∀ k : Fin h, ∀ z ∈ A_part k, D.totalDegree z ≤ Fintype.card V - 1) ∧
  (∀ k : Fin h,
    ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
      D.Adj (cycleGet C hC.ne_nil (idx_a k)) w ∧ D.Adj w (cycleGet C hC.ne_nil (idx_b k))) ∧
  (∀ k j : Fin h, j < k → ∀ u' ∈ A_part j,
    ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) → D.Adj u' w) ∧
  (∀ k j : Fin h, k < j →
    ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
      ∀ v' ∈ A_part j, D.Adj w v') ∧
  (∀ k : Fin h,
    ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
      ∀ i : Fin ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k)).length - 1),
        ¬ (D.Adj ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k))[i.val]'(
            Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))) w ∧
          D.Adj w ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k))[i.val + 1]'(
            Nat.add_lt_of_lt_sub i.isLt))))

lemma isAttachmentDecomp_def [Fintype V] (D : Digraph V) {C : List V} (hC : D.IsDirectedCycle C)
    (h : ℕ) (A_part : Fin h → Finset V) (idx_a idx_b : Fin h → ℕ) :
    IsAttachmentDecomp D hC h A_part idx_a idx_b =
      (1 ≤ h ∧
      (∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length) ∧
      D.IsStronglyConnected ∧
      D.HasMeynielCondition 0 ∧
      D.IsLoopless ∧
      ¬ D.HasDirectedHamiltonCycle ∧
      (∀ i : Fin h, (A_part i).Nonempty) ∧
      (∀ v : V, v ∉ C ↔ ∃ k : Fin h, v ∈ A_part k) ∧
      Pairwise (Disjoint on A_part) ∧
      (∀ k : Fin h, D.IsCompleteOn (A_part k : Set V)) ∧
      (∀ i j : Fin h, i < j → ∀ u ∈ A_part i, ∀ v ∈ A_part j, D.Adj u v) ∧
      (∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v) ∧
      (∀ k : Fin h, idx_a k % C.length ≠ idx_b k % C.length) ∧
      (∀ k : Fin h, ∃ u ∈ A_part k, D.Adj (cycleGet C hC.ne_nil (idx_a k)) u) ∧
      (∀ k : Fin h, ∃ v ∈ A_part k, D.Adj v (cycleGet C hC.ne_nil (idx_b k))) ∧
      (∀ k : Fin h, 1 ≤ (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length) ∧
      (∀ k : Fin h,
        D.IsCompleteOn {v : V | v ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)}) ∧
      (∀ k : Fin h, ∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
        ∀ j ≤ k, ∀ z ∈ A_part j, ¬ D.Adj y z) ∧
      (∀ k : Fin h, ∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
        ∀ j : Fin h, k ≤ j → ∀ z ∈ A_part j, ¬ D.Adj z y) ∧
      (∀ k : Fin h, ∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
        D.degreeOn (by classical exact C.toFinset) y =
          C.length + (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length - 1) ∧
      (∀ k : Fin h, ∀ z ∈ A_part k,
        D.degreeOn (by classical exact C.toFinset) z =
          C.length - (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length + 1) ∧
      (∀ k : Fin h, #(A_part k) ≤ (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length) ∧
      (∀ k : Fin h, ∀ z ∈ A_part k, D.totalDegree z ≤ Fintype.card V - 1) ∧
      (∀ k : Fin h,
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
          D.Adj (cycleGet C hC.ne_nil (idx_a k)) w ∧ D.Adj w (cycleGet C hC.ne_nil (idx_b k))) ∧
      (∀ k j : Fin h, j < k → ∀ u' ∈ A_part j,
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) → D.Adj u' w) ∧
      (∀ k j : Fin h, k < j →
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
          ∀ v' ∈ A_part j, D.Adj w v') ∧
      (∀ k : Fin h,
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
          ∀ i : Fin ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k)).length - 1),
            ¬ (D.Adj ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k))[i.val]'(
                Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))) w ∧
              D.Adj w ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k))[i.val + 1]'(
                Nat.add_lt_of_lt_sub i.isLt))))) := by rfl

theorem isAttachmentDecomp_iff [Fintype V] {D : Digraph V} {C : List V} {hC : D.IsDirectedCycle C}
    {h : ℕ} {A_part : Fin h → Finset V} {idx_a idx_b : Fin h → ℕ} :
    IsAttachmentDecomp D hC h A_part idx_a idx_b ↔
      1 ≤ h ∧
      (∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length) ∧
      D.IsStronglyConnected ∧
      D.HasMeynielCondition 0 ∧
      D.IsLoopless ∧
      ¬ D.HasDirectedHamiltonCycle ∧
      (∀ i : Fin h, (A_part i).Nonempty) ∧
      (∀ v : V, v ∉ C ↔ ∃ k : Fin h, v ∈ A_part k) ∧
      Pairwise (Disjoint on A_part) ∧
      (∀ k : Fin h, D.IsCompleteOn (A_part k : Set V)) ∧
      (∀ i j : Fin h, i < j → ∀ u ∈ A_part i, ∀ v ∈ A_part j, D.Adj u v) ∧
      (∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v) ∧
      (∀ k : Fin h, idx_a k % C.length ≠ idx_b k % C.length) ∧
      (∀ k : Fin h, ∃ u ∈ A_part k, D.Adj (cycleGet C hC.ne_nil (idx_a k)) u) ∧
      (∀ k : Fin h, ∃ v ∈ A_part k, D.Adj v (cycleGet C hC.ne_nil (idx_b k))) ∧
      (∀ k : Fin h, 1 ≤ (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length) ∧
      (∀ k : Fin h,
        D.IsCompleteOn {v : V | v ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)}) ∧
      (∀ k : Fin h, ∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
        ∀ j ≤ k, ∀ z ∈ A_part j, ¬ D.Adj y z) ∧
      (∀ k : Fin h, ∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
        ∀ j : Fin h, k ≤ j → ∀ z ∈ A_part j, ¬ D.Adj z y) ∧
      (∀ k : Fin h, ∀ y ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k),
        D.degreeOn (by classical exact C.toFinset) y =
          C.length + (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length - 1) ∧
      (∀ k : Fin h, ∀ z ∈ A_part k,
        D.degreeOn (by classical exact C.toFinset) z =
          C.length - (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length + 1) ∧
      (∀ k : Fin h, #(A_part k) ≤ (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length) ∧
      (∀ k : Fin h, ∀ z ∈ A_part k, D.totalDegree z ≤ Fintype.card V - 1) ∧
      (∀ k : Fin h,
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
          D.Adj (cycleGet C hC.ne_nil (idx_a k)) w ∧ D.Adj w (cycleGet C hC.ne_nil (idx_b k))) ∧
      (∀ k j : Fin h, j < k → ∀ u' ∈ A_part j,
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) → D.Adj u' w) ∧
      (∀ k j : Fin h, k < j →
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
          ∀ v' ∈ A_part j, D.Adj w v') ∧
      (∀ k : Fin h,
        ∀ w, (w ∈ A_part k ∨ w ∈ cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)) →
          ∀ i : Fin ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k)).length - 1),
            ¬ (D.Adj ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k))[i.val]'(
                Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))) w ∧
              D.Adj w ((cycleSubpath C hC.ne_nil (idx_b k) (idx_a k))[i.val + 1]'(
                Nat.add_lt_of_lt_sub i.isLt)))) := by rfl

end AttachmentDecomp

end Papers.arxiv_1911_05998
