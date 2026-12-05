module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titus Dose, "P-Optimal Proof Systems for
   Each NP-Set but no Complete Disjoint NP-Pairs Relative to an Oracle", lipics-mfcs-2019-47,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.47. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_47.QueryClosure
import Mathlib.Tactic.Linarith

/-!
# Diagonalization Step: Claim 15 and Existence of `Task.triple` Stages

This module proves Claim 15 and the Hartmanis–Hemachandra double-counting contradiction, showing
that every diagonalization stage `taskEnum s = Task.triple i j r` of the oracle construction
succeeds (`StagePrefix.step_triple_exists`).

## Main results

* `StagePrefix.step_triple_exists`: every `Task.triple i j r` stage succeeds.
-/

public section

namespace Papers.lipics_mfcs_2019_47

/-! ### Helper: inserting `((i, j) ↦ 0)` into `t_prev` preserves validity when witnessed -/

private theorem isValid_insert_pair_zero_offdiag {t_prev : ReqTable} {v : PartialOracle}
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (hnot : Sum.inr (i, j) ∉ t_prev.dom)
    (hv : IsValid t_prev v) {x : List Bool} (h1 : DefAccepts v i x) (h2 : DefAccepts v j x) :
    ∃ t0 : ReqTable, t_prev.Extends t0 ∧ t0.dom = insert (.inr (i, j)) t_prev.dom ∧
      t0.val (.inr (i, j)) = 0 ∧ IsValid t0 v := by
  have hrange : if i = j then (0 : ℤ) = 0 ∨ ∃ q, IsPrimeMod4One q ∧ (0 : ℤ) = -(q : ℤ)
      else (0 : ℤ) = 0 ∨ ∃ p, IsPrimeMod4Three p ∧ (0 : ℤ) = -(p : ℤ) := by
    simp [hij]
  let t0 : ReqTable := t_prev.insert (.inr (i, j)) 0 hnot ⟨hi, hj⟩ (fun h => absurd rfl h) hrange
  have ht0_dom : t0.dom = insert (.inr (i, j)) t_prev.dom := t_prev.insert_dom _ _ _ _ _ _
  refine ⟨t0, t_prev.extends_insert _ _ _ _ _ _, ht0_dom, by rw [t_prev.insert_val]; simp, ?_⟩
  refine {
    v1 := hv.v1
    v2 := fun i' j' hij' hmem hval => by
      rw [ht0_dom] at hmem
      rcases Finset.mem_insert.mp hmem with heq | hm'
      · injection heq with hp; injection hp with hi' hj'; subst hi'; subst hj'
        exact ⟨x, h1, h2⟩
      · have hne : Sum.inr (i', j') ≠ Sum.inr (i, j) := fun h => hnot (h ▸ hm')
        rw [t_prev.insert_val] at hval
        exact hv.v2 i' j' hij' hm' (by simpa [hne] using hval)
    v3 := fun i' j' p' hij' hmem hp'3 hval => by
      rw [ht0_dom] at hmem
      rcases Finset.mem_insert.mp hmem with heq | hm'
      · rw [heq, t_prev.insert_val] at hval; simp only [↓reduceIte] at hval
        have := hp'3.ge_three; omega
      · have hne : Sum.inr (i', j') ≠ Sum.inr (i, j) := fun h => hnot (h ▸ hm')
        rw [t_prev.insert_val] at hval
        exact hv.v3 i' j' p' hij' hm' hp'3 (by simpa [hne] using hval)
    v4 := fun i' hmem hval => by
      rw [ht0_dom] at hmem
      have hne : Sum.inl i' ≠ Sum.inr (i, j) := Sum.inl_ne_inr
      have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
      rw [t_prev.insert_val] at hval
      exact hv.v4 i' hm' (by simpa [hne] using hval)
    v5 := fun i' x' hmem hpos hlo hhi => by
      rw [ht0_dom] at hmem
      have hne : Sum.inl i' ≠ Sum.inr (i, j) := Sum.inl_ne_inr
      have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
      have hveq : t0.val (.inl i') = t_prev.val (.inl i') := by rw [t_prev.insert_val]; simp [hne]
      rw [hveq] at hpos hlo
      exact hv.v5 i' x' hm' hpos hlo hhi
    v6 := fun i' hmem hval => by
      rw [ht0_dom] at hmem
      have hne : (Sum.inr (i', i') : ReqKey) ≠ Sum.inr (i, j) := by
        intro heq; injection heq with hp; injection hp with h1' h2'; exact hij (h1'.symm.trans h2')
      have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
      rw [t_prev.insert_val] at hval
      exact hv.v6 i' hm' (by simpa [hne] using hval)
    v7 := fun i' q' hmem hq'1 hval => by
      rw [ht0_dom] at hmem
      have hne : (Sum.inr (i', i') : ReqKey) ≠ Sum.inr (i, j) := by
        intro heq; injection heq with hp; injection hp with h1' h2'; exact hij (h1'.symm.trans h2')
      have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
      rw [t_prev.insert_val] at hval
      exact hv.v7 i' q' hm' hq'1 (by simpa [hne] using hval) }

private theorem isValid_insert_pair_zero_diag {t_prev : ReqTable} {v : PartialOracle}
    {i : ℕ} (hi : 1 ≤ i) (hnot : Sum.inr (i, i) ∉ t_prev.dom)
    (hv : IsValid t_prev v) {x : List Bool} (htwo : DefTwoPaths v i x) :
    ∃ t0 : ReqTable, t_prev.Extends t0 ∧ t0.dom = insert (.inr (i, i)) t_prev.dom ∧
      t0.val (.inr (i, i)) = 0 ∧ IsValid t0 v := by
  have hrange : if i = i then (0 : ℤ) = 0 ∨ ∃ q, IsPrimeMod4One q ∧ (0 : ℤ) = -(q : ℤ)
      else (0 : ℤ) = 0 ∨ ∃ p, IsPrimeMod4Three p ∧ (0 : ℤ) = -(p : ℤ) := by
    simp
  let t0 : ReqTable := t_prev.insert (.inr (i, i)) 0 hnot ⟨hi, hi⟩ (fun h => absurd rfl h) hrange
  have ht0_dom : t0.dom = insert (.inr (i, i)) t_prev.dom := t_prev.insert_dom _ _ _ _ _ _
  refine ⟨t0, t_prev.extends_insert _ _ _ _ _ _, ht0_dom, by rw [t_prev.insert_val]; simp, ?_⟩
  refine {
    v1 := hv.v1
    v2 := fun i' j' hij' hmem hval => by
      rw [ht0_dom] at hmem
      have hne : (Sum.inr (i', j') : ReqKey) ≠ Sum.inr (i, i) := by
        intro heq; injection heq with hp; injection hp with h1' h2'; exact hij' (h1'.trans h2'.symm)
      have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
      rw [t_prev.insert_val] at hval
      exact hv.v2 i' j' hij' hm' (by simpa [hne] using hval)
    v3 := fun i' j' p' hij' hmem hp'3 hval => by
      rw [ht0_dom] at hmem
      have hne : (Sum.inr (i', j') : ReqKey) ≠ Sum.inr (i, i) := by
        intro heq; injection heq with hp; injection hp with h1' h2'; exact hij' (h1'.trans h2'.symm)
      have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
      rw [t_prev.insert_val] at hval
      exact hv.v3 i' j' p' hij' hm' hp'3 (by simpa [hne] using hval)
    v4 := fun i' hmem hval => by
      rw [ht0_dom] at hmem
      have hne : Sum.inl i' ≠ Sum.inr (i, i) := Sum.inl_ne_inr
      have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
      rw [t_prev.insert_val] at hval
      exact hv.v4 i' hm' (by simpa [hne] using hval)
    v5 := fun i' x' hmem hpos hlo hhi => by
      rw [ht0_dom] at hmem
      have hne : Sum.inl i' ≠ Sum.inr (i, i) := Sum.inl_ne_inr
      have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
      have hveq : t0.val (.inl i') = t_prev.val (.inl i') := by rw [t_prev.insert_val]; simp [hne]
      rw [hveq] at hpos hlo
      exact hv.v5 i' x' hm' hpos hlo hhi
    v6 := fun i' hmem hval => by
      rw [ht0_dom] at hmem
      rcases Finset.mem_insert.mp hmem with heq | hm'
      · injection heq with hp; injection hp with hi' _; subst hi'
        exact ⟨x, htwo⟩
      · have hne : Sum.inr (i', i') ≠ Sum.inr (i, i) := fun h => hnot (h ▸ hm')
        rw [t_prev.insert_val] at hval
        exact hv.v6 i' hm' (by simpa [hne] using hval)
    v7 := fun i' q' hmem hq'1 hval => by
      rw [ht0_dom] at hmem
      rcases Finset.mem_insert.mp hmem with heq | hm'
      · rw [heq, t_prev.insert_val] at hval; simp only [↓reduceIte] at hval
        have := hq'1.ge_three; omega
      · have hne : Sum.inr (i', i') ≠ Sum.inr (i, i) := fun h => hnot (h ▸ hm')
        rw [t_prev.insert_val] at hval
        exact hv.v7 i' q' hm' hq'1 (by simpa [hne] using hval) }

/-! ### Helper lemmas for Claim 15 Case 2 and Hartmanis–Hemachandra double counting -/

private theorem base_ne_of_queryClosureOrig_ne {u u_a u_b : PartialOracle} {n γ : ℕ}
    {U_a U_b : Finset (List Bool)} (hn : 1 ≤ n) (hu_len : u.length = 2 ^ n - 1)
    (hea : Extends u u_a) (heb : Extends u u_b)
    (hUa_len : ∀ q ∈ U_a, n ≤ q.length) (hUa_sum : sumWordLen U_a ≤ γ)
    (hUb_len : ∀ q ∈ U_b, n ≤ q.length) (hUb_sum : sumWordLen U_b ≤ γ)
    (hnc : ¬QuerySetsConflict u_a u_b
      (queryClosure (stepOrig u_a n) γ U_a) (queryClosure (stepOrig u_b n) γ U_b))
    (hne : queryClosure (stepOrig u_a n) γ U_a ≠ queryClosure (stepOrig u_b n) γ U_b) :
    U_a ≠ U_b := by
  classical
  have hneq_seq : ∃ m, queryClosureSeq (stepOrig u_a n) U_a m ≠
      queryClosureSeq (stepOrig u_b n) U_b m := by
    by_contra hall
    push Not at hall
    apply hne
    ext q
    simp only [mem_queryClosure_iff, hall]
  let κ := Nat.find hneq_seq
  have hκ_neq : queryClosureSeq (stepOrig u_a n) U_a κ ≠
      queryClosureSeq (stepOrig u_b n) U_b κ := Nat.find_spec hneq_seq
  have hκ_zero : κ = 0 := by
    by_contra hκ_pos
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hκ_pos
    have hm_eq_seq : queryClosureSeq (stepOrig u_a n) U_a m =
        queryClosureSeq (stepOrig u_b n) U_b m :=
      not_not.mp (Nat.find_min hneq_seq (by omega))
    have hdiff_el : ∃ α,
        (α ∈ queryClosureSeq (stepOrig u_a n) U_a (m + 1) ∧
          α ∉ queryClosureSeq (stepOrig u_b n) U_b (m + 1)) ∨
        (α ∈ queryClosureSeq (stepOrig u_b n) U_b (m + 1) ∧
          α ∉ queryClosureSeq (stepOrig u_a n) U_a (m + 1)) := by
      by_contra hall
      push Not at hall
      apply hκ_neq
      rw [hm_eq]
      ext α
      exact ⟨fun h => (hall α).1 h, fun h => (hall α).2 h⟩
    have hstep_conf : ∀ (ua ub : PartialOracle) (Ua Ub : Finset (List Bool)),
        queryClosureSeq (stepOrig ua n) Ua m = queryClosureSeq (stepOrig ub n) Ub m →
        Extends u ua → Extends u ub →
        (∃ α, α ∈ queryClosureSeq (stepOrig ua n) Ua (m + 1) ∧
          α ∉ queryClosureSeq (stepOrig ub n) Ub (m + 1)) →
        ∃ β, β ∈ queryClosureSeq (stepOrig ua n) Ua (m + 1) ∧
          β ∈ queryClosureSeq (stepOrig ub n) Ub (m + 1) ∧
          ¬(β ∈ toOracle ua ↔ β ∈ toOracle ub) := by
      intro ua ub Ua Ub hmeq hua hub ⟨α, hα_in, hα_out⟩
      obtain ⟨cw, hcw_m, hα_cw⟩ := mem_queryClosureSeq_succ.mp hα_in
      rw [stepOrig_eq] at hα_cw
      obtain ⟨i', x', y', hi', hcw_eq, hα_q, hα_ge⟩ := mem_codewordChildrenF_iff.mp hα_cw
      have hα_not_b : α ∉ queriesF (toOracle ub) i' x' := by
        intro hmem_b
        apply hα_out
        refine mem_queryClosureSeq_succ.mpr ⟨cw, hmeq ▸ hcw_m, ?_⟩
        rw [stepOrig_eq]
        exact mem_codewordChildrenF_iff.mpr ⟨i', x', y', hi', hcw_eq, hmem_b, hα_ge⟩
      have hq_ne : queriesF (toOracle ua) i' x' ≠ queriesF (toOracle ub) i' x' :=
        fun heq => hα_not_b (heq ▸ hα_q)
      obtain ⟨β, hβa, hβb, hβdiff⟩ := exists_common_diff_query_of_evalF_ne (Or.inr hq_ne)
      have hβ_ge : n ≤ β.length := by
        by_contra hlt
        have hβ_u : dyad β < u.length := by
          rw [hu_len]; exact dyad_lt_two_pow_of_length_lt (by omega)
        exact hβdiff ((toOracle_mem_iff_of_extends hua hβ_u).trans
          (toOracle_mem_iff_of_extends hub hβ_u).symm)
      refine ⟨β, mem_queryClosureSeq_succ.mpr ⟨cw, hcw_m, ?_⟩,
        mem_queryClosureSeq_succ.mpr ⟨cw, hmeq ▸ hcw_m, ?_⟩, hβdiff⟩
      · rw [stepOrig_eq]
        exact mem_codewordChildrenF_iff.mpr ⟨i', x', y', hi', hcw_eq, hβa, hβ_ge⟩
      · rw [stepOrig_eq]
        exact mem_codewordChildrenF_iff.mpr ⟨i', x', y', hi', hcw_eq, hβb, hβ_ge⟩
    have hβ_ex : ∃ β, β ∈ queryClosureSeq (stepOrig u_a n) U_a (m + 1) ∧
        β ∈ queryClosureSeq (stepOrig u_b n) U_b (m + 1) ∧
        ¬(β ∈ toOracle u_a ↔ β ∈ toOracle u_b) := by
      rcases hdiff_el with ⟨α, h1 | h2⟩
      · exact hstep_conf u_a u_b U_a U_b hm_eq_seq hea heb ⟨α, h1⟩
      · obtain ⟨β, h1, h2, hd⟩ := hstep_conf u_b u_a U_b U_a hm_eq_seq.symm heb hea ⟨α, h2⟩
        exact ⟨β, h2, h1, fun h => hd h.symm⟩
    obtain ⟨β, hβ1, hβ2, hβdiff⟩ := hβ_ex
    have hmem_orig : ∀ (uw : PartialOracle) (Uw : Finset (List Bool)),
        (∀ q ∈ Uw, n ≤ q.length) → sumWordLen Uw ≤ γ →
        ∀ q, q ∈ queryClosureSeq (stepOrig uw n) Uw (m + 1) →
          q ∈ queryClosure (stepOrig uw n) γ Uw := by
      intro uw Uw hUlen hUsum q hq
      by_cases hm_lt : m + 1 < γ + 1
      · exact mem_queryClosure_iff.mpr ⟨m + 1, hm_lt, hq⟩
      · have hge := claim12_general (step := stepOrig uw n) (n := n) (γ := γ) (U := Uw)
          hn hUlen hUsum (fun α q hq => mem_codewordChildrenF_length_ge (stepOrig_eq uw n α ▸ hq))
          (two_mul_sumWordLen_stepOrig_le uw n)
        have hq_pos : 1 ≤ sumWordLen (queryClosureSeq (stepOrig uw n) Uw (m + 1)) :=
          le_trans hn (le_trans (hge.1 (m + 1) q hq) (single_le_sumWordLen hq))
        have hpow := pow_two_mul_halving_le
          (fun t0 => sumWordLen (queryClosureSeq (stepOrig uw n) Uw t0)) hge.2.1 (m + 1)
        rw [queryClosureSeq_zero] at hpow
        have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
        nlinarith
    exact hnc (querySetsConflict_iff.mpr
      ⟨β, hmem_orig u_a U_a hUa_len hUa_sum β hβ1,
        hmem_orig u_b U_b hUb_len hUb_sum β hβ2, hβdiff⟩)
  simpa [hκ_zero, queryClosureSeq_zero] using hκ_neq

private theorem double_count_contradiction {n γ : ℕ} (hn3 : 3 ≤ n)
    (Q : List Bool → Finset (List Bool)) (hcard : ∀ z, (Q z).card ≤ 2 * γ)
    (hcover : ∀ z ∈ oddWordsOfLength n, ∀ z' ∈ evenWordsOfLength n, z' ∈ Q z ∨ z ∈ Q z')
    (hcount_lt : 2 ^ (n + 1) * γ < 2 ^ (2 * n - 2)) : False := by
  classical
  let P_set : Finset (List Bool × List Bool) := oddWordsOfLength n ×ˢ evenWordsOfLength n
  have hP_card : P_set.card = 2 ^ (2 * n - 2) := by
    rw [Finset.card_product, card_oddWordsOfLength (by omega), card_evenWordsOfLength (by omega),
      ← pow_add]
    congr 1; omega
  have hP_cover : P_set ⊆
      (P_set.filter fun pr => pr.2 ∈ Q pr.1) ∪ (P_set.filter fun pr => pr.1 ∈ Q pr.2) := by
    intro ⟨z, z'⟩ hmem
    obtain ⟨hz_m, hz'_m⟩ := Finset.mem_product.mp hmem
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hcover z hz_m z' hz'_m with h1 | h2
    · exact Or.inl ⟨hmem, h1⟩
    · exact Or.inr ⟨hmem, h2⟩
  have hcard1 : (P_set.filter fun pr => pr.2 ∈ Q pr.1).card ≤ 2 ^ n * γ := by
    have hbi : P_set.filter (fun pr => pr.2 ∈ Q pr.1) =
        (oddWordsOfLength n).biUnion fun z =>
          ((evenWordsOfLength n).filter fun z' => z' ∈ Q z).image (fun z' => (z, z')) := by
      ext ⟨z, z'⟩; simp [P_set, and_assoc]
    rw [hbi]
    calc ((oddWordsOfLength n).biUnion fun z =>
            ((evenWordsOfLength n).filter fun z' => z' ∈ Q z).image (fun z' => (z, z'))).card
        ≤ (oddWordsOfLength n).sum fun z =>
            (((evenWordsOfLength n).filter fun z' => z' ∈ Q z).image (fun z' => (z, z'))).card :=
          Finset.card_biUnion_le
      _ ≤ (oddWordsOfLength n).sum fun _ => 2 * γ := by
          refine Finset.sum_le_sum fun z _ => ?_
          calc (((evenWordsOfLength n).filter fun z' => z' ∈ Q z).image (fun z' => (z, z'))).card
              ≤ ((evenWordsOfLength n).filter fun z' => z' ∈ Q z).card := Finset.card_image_le
            _ ≤ (Q z).card := Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
            _ ≤ 2 * γ := hcard z
      _ = 2 ^ (n - 1) * (2 * γ) := by
          rw [Finset.sum_const, smul_eq_mul, card_oddWordsOfLength (by omega)]
      _ = 2 ^ n * γ := by
          have : 2 ^ (n - 1) * 2 = 2 ^ n := by rw [← pow_succ]; congr 1; omega
          calc 2 ^ (n - 1) * (2 * γ) = (2 ^ (n - 1) * 2) * γ := by ring
            _ = 2 ^ n * γ := by rw [this]
  have hcard2 : (P_set.filter fun pr => pr.1 ∈ Q pr.2).card ≤ 2 ^ n * γ := by
    have hbi : P_set.filter (fun pr => pr.1 ∈ Q pr.2) =
        (evenWordsOfLength n).biUnion fun z' =>
          ((oddWordsOfLength n).filter fun z => z ∈ Q z').image (fun z => (z, z')) := by
      ext ⟨z, z'⟩; simp [P_set]; tauto
    rw [hbi]
    calc ((evenWordsOfLength n).biUnion fun z' =>
            ((oddWordsOfLength n).filter fun z => z ∈ Q z').image (fun z => (z, z'))).card
        ≤ (evenWordsOfLength n).sum fun z' =>
            (((oddWordsOfLength n).filter fun z => z ∈ Q z').image (fun z => (z, z'))).card :=
          Finset.card_biUnion_le
      _ ≤ (evenWordsOfLength n).sum fun _ => 2 * γ := by
          refine Finset.sum_le_sum fun z' _ => ?_
          calc (((oddWordsOfLength n).filter fun z => z ∈ Q z').image (fun z => (z, z'))).card
              ≤ ((oddWordsOfLength n).filter fun z => z ∈ Q z').card := Finset.card_image_le
            _ ≤ (Q z').card := Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
            _ ≤ 2 * γ := hcard z'
      _ = 2 ^ (n - 1) * (2 * γ) := by
          rw [Finset.sum_const, smul_eq_mul, card_evenWordsOfLength (by omega)]
      _ = 2 ^ n * γ := by
          have : 2 ^ (n - 1) * 2 = 2 ^ n := by rw [← pow_succ]; congr 1; omega
          calc 2 ^ (n - 1) * (2 * γ) = (2 ^ (n - 1) * 2) * γ := by ring
            _ = 2 ^ n * γ := by rw [this]
  have h1 := Finset.card_le_card hP_cover
  have h2 := Finset.card_union_le (P_set.filter fun pr => pr.2 ∈ Q pr.1)
    (P_set.filter fun pr => pr.1 ∈ Q pr.2)
  rw [hP_card] at h1
  have h3 : 2 ^ n * γ + 2 ^ n * γ = 2 ^ (n + 1) * γ := by rw [pow_succ]; ring
  omega

/-! ### Main diagonalization theorem `StagePrefix.step_triple_exists` -/

namespace StagePrefix

/-- Existence of the next stage when `taskEnum s = Task.triple i j r` (Claim 15 + double counting,
completing the inductive construction of Theorem 6). -/
theorem step_triple_exists {s : ℕ} (P : StagePrefix s) {i j r : ℕ}
    (hτ : taskEnum s = .triple i j r) :
    ∃ (t' : ReqTable) (w' : PartialOracle),
      (P.t ⟨s, by omega⟩).Extends t' ∧
      Extends (P.w ⟨s, by omega⟩) w' ∧ (P.w ⟨s, by omega⟩).length < w'.length ∧
      IsValid t' w' ∧
      StepSpec (.triple i j r) (P.t ⟨s, by omega⟩) (P.w ⟨s, by omega⟩) t' w' := by
  classical
  obtain ⟨hi, hj, hr⟩ : 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ r :=
    Task.valid_triple_iff.mp (by have := taskEnum_valid s; rw [hτ] at this; exact this)
  have hidx_tr : taskIdx (.triple i j r) = s := by rw [← hτ, taskIdx_taskEnum]
  let s' : ℕ := taskIdx (.pair i j)
  have hs'_lt : s' < s := by
    have := taskIdx_pair_lt_triple i j r; omega
  let t_s := P.t ⟨s, by omega⟩
  let w_s := P.w ⟨s, by omega⟩
  have hw_s_valid : IsValid t_s w_s := P.valid ⟨s, by omega⟩
  have hsound_s : SoundPosF t_s w_s := P.soundPosF ⟨s, by omega⟩
  have hmem_ij : Sum.inr (i, j) ∈ t_s.dom :=
    ((P.dom_iff_taskIdx_lt le_rfl).2 i j).mpr ⟨hi, hj, hs'_lt⟩
  -- Trivial case: `t_s(i, j) = 0`, extend by any single valid bit.
  by_cases hval0 : t_s.val (.inr (i, j)) = 0
  · obtain ⟨b, hwb⟩ := exists_oneBitExt hsound_s hw_s_valid (extends_refl w_s)
    refine ⟨t_s, w_s ++ [b], ReqTable.extends_refl t_s, extends_append w_s [b],
      by simp [w_s], hwb, stepSpec_triple_iff.mpr ⟨rfl, fun p hp hp0 => ?_⟩⟩
    change t_s.val (.inr (i, j)) = -(p : ℤ) at hp
    omega
  -- Active case: `t_s(i, j) = -p` with `p ∈ ℙ₁` (if `i = j`) or `p ∈ ℙ₃` (if `i ≠ j`).
  · have hτ_pair : taskEnum s' = .pair i j :=
      taskEnum_taskIdx (Task.valid_pair_iff.mpr ⟨hi, hj⟩)
    have hsp' := P.step_spec s' (by omega)
    rw [hτ_pair, stepSpec_pair_iff] at hsp'
    let t_prev := P.t ⟨s', by omega⟩
    let w_prev := P.w ⟨s', by omega⟩
    have ht_prev_ext : t_prev.Extends t_s := P.t_mono_le (a := s') (b := s) (by omega) le_rfl
    have hw_prev_ext : Extends w_prev w_s := P.w_mono_le (a := s') (b := s) (by omega) le_rfl
    have hsound_prev : SoundPosF t_prev w_prev := P.soundPosF ⟨s', by omega⟩
    have hmem_after : Sum.inr (i, j) ∈ (P.t ⟨s' + 1, by omega⟩).dom :=
      ((P.dom_iff_taskIdx_lt (by omega)).2 i j).mpr ⟨hi, hj, Nat.lt_succ_self s'⟩
    have hval_after : t_s.val (.inr (i, j)) = (P.t ⟨s' + 1, by omega⟩).val (.inr (i, j)) :=
      (P.t_mono_le (a := s' + 1) (b := s) (by omega) le_rfl).val_eq hmem_after
    have hnot_prev : Sum.inr (i, j) ∉ t_prev.dom := hsp'.1
    have hsp2 := hsp'.2.resolve_left fun ⟨_, _, h0⟩ => hval0 (hval_after.trans h0)
    obtain ⟨hno_pair, p, hp_kind, _, hp_gt_neg, _, _, hp_val_after⟩ := hsp2
    have hp_val : t_s.val (.inr (i, j)) = -(p : ℤ) := hval_after.trans hp_val_after
    have hp_kind_or : IsPrimeMod4One p ∨ IsPrimeMod4Three p := by
      split_ifs at hp_kind with hij
      · exact Or.inl hp_kind
      · exact Or.inr hp_kind
    have hp_ge3 : 3 ≤ p := by
      rcases hp_kind_or with h1 | h3
      · exact h1.ge_three
      · exact h3.ge_three
    have hp_prime : Nat.Prime p := by
      rcases hp_kind_or with h1 | h3
      · exact h1.prime
      · exact h3.prime
    have hp_odd : p % 2 = 1 := by
      rcases hp_kind_or with h1 | h3
      · have := h1.mod_four; omega
      · have := h3.mod_four; omega
    have hpt_s : t_s.hasNegPrime p := ReqTable.hasNegPrime_iff.mpr ⟨.inr (i, j), hmem_ij, hp_val⟩
    -- Choose `k ≥ 1`, `n = p ^ k`, `γ = gamma i j r n`.
    obtain ⟨k, hk1, hn3, hw_s_le, hcount_lt⟩ :=
      exists_diag_len (i := i) (j := j) hr hp_ge3 w_s.length
    set n : ℕ := p ^ k
    set γ : ℕ := gamma i j r n
    have hγ_gt : n < γ := lt_gamma hi hj hr hn3
    have hγ_left : (n ^ r + r) + ((n ^ r + r) ^ i + i) ≤ γ :=
      sum_runtime_le_gamma_left hi hj hr hn3
    have hγ_right : (n ^ r + r) + ((n ^ r + r) ^ j + j) ≤ γ :=
      sum_runtime_le_gamma_right hi hj hr hn3
    let x0 : List Bool := List.replicate n false
    have hx0_len : x0.length = n := List.length_replicate
    -- Any `v` of length `2^(γ+1) - 1` makes `F_r(x0)`, `M_i(F_r(x0))`, `M_j(F_r(x0))` defined.
    have hdef_all : ∀ (v : PartialOracle), v.length = 2 ^ (γ + 1) - 1 →
        TransducerDefined v r x0 ∧
        (MAccepts (toOracle v) i (evalF (toOracle v) r x0) →
          DefAccepts v i (evalF (toOracle v) r x0)) ∧
        (¬MAccepts (toOracle v) i (evalF (toOracle v) r x0) →
          DefRejects v i (evalF (toOracle v) r x0)) ∧
        (MAccepts (toOracle v) j (evalF (toOracle v) r x0) →
          DefAccepts v j (evalF (toOracle v) r x0)) ∧
        (¬MAccepts (toOracle v) j (evalF (toOracle v) r x0) →
          DefRejects v j (evalF (toOracle v) r x0)) := by
      intro v hv_len
      have hdyad_γ : ∀ q : List Bool, q.length ≤ γ → dyad q < v.length := by
        intro q hql
        rw [hv_len]
        have := dyad_lt_two_pow_succ_sub_one q
        have h2 : 2 ^ (q.length + 1) ≤ 2 ^ (γ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hy_len : (evalF (toOracle v) r x0).length ≤ n ^ r + r := by
        simpa [hx0_len] using length_evalF_le (toOracle v) r x0
      have htr : TransducerDefined v r x0 := transducerDefined_iff.mpr fun q hq =>
        hdyad_γ q ((length_mem_queriesF_le hq).trans (by rw [hx0_len]; omega))
      have hMi_q : ∀ w q, q ∈ pathQueriesM (toOracle v) i (evalF (toOracle v) r x0) w →
          dyad q < v.length := by
        intro w q hq
        have h1 := length_mem_pathQueriesM_le hq
        have h2 : (evalF (toOracle v) r x0).length ^ i ≤ (n ^ r + r) ^ i :=
          Nat.pow_le_pow_left hy_len i
        exact hdyad_γ q (by omega)
      have hMj_q : ∀ w q, q ∈ pathQueriesM (toOracle v) j (evalF (toOracle v) r x0) w →
          dyad q < v.length := by
        intro w q hq
        have h1 := length_mem_pathQueriesM_le hq
        have h2 : (evalF (toOracle v) r x0).length ^ j ≤ (n ^ r + r) ^ j :=
          Nat.pow_le_pow_left hy_len j
        exact hdyad_γ q (by omega)
      refine ⟨htr, ?_, ?_, ?_, ?_⟩
      · intro hacc; obtain ⟨w, hw⟩ := (mAccepts_iff _ _ _).mp hacc
        exact defAccepts_iff.mpr ⟨w, defAcceptsPath_iff.mpr ⟨hw, fun q hq => hMi_q w q hq⟩⟩
      · intro hnot; exact defRejects_iff.mpr fun w _ =>
          ⟨fun h => hnot ((mAccepts_iff _ _ _).mpr ⟨w, h⟩), fun q hq => hMi_q w q hq⟩
      · intro hacc; obtain ⟨w, hw⟩ := (mAccepts_iff _ _ _).mp hacc
        exact defAccepts_iff.mpr ⟨w, defAcceptsPath_iff.mpr ⟨hw, fun q hq => hMj_q w q hq⟩⟩
      · intro hnot; exact defRejects_iff.mpr fun w _ =>
          ⟨fun h => hnot ((mAccepts_iff _ _ _).mpr ⟨w, h⟩), fun q hq => hMj_q w q hq⟩
    -- If some `t_s`-valid `v ⊒ w_s` of length `2^(γ+1) - 1` witnesses `DiagSucceeded`, we win.
    have hwin : ∀ (v : PartialOracle), Extends w_s v → v.length = 2 ^ (γ + 1) - 1 →
        IsValid t_s v → DiagSucceeded i j r p v →
        ∃ (t' : ReqTable) (w' : PartialOracle),
          t_s.Extends t' ∧ Extends w_s w' ∧ w_s.length < w'.length ∧
          IsValid t' w' ∧ StepSpec (.triple i j r) t_s w_s t' w' := by
      intro v hwv hvlen hvvalid hdiag
      have hlt_len : w_s.length < v.length := by
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hpow : 2 ^ n < 2 ^ (γ + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      refine ⟨t_s, v, ReqTable.extends_refl t_s, hwv, hlt_len, hvvalid,
        stepSpec_triple_iff.mpr ⟨rfl, fun p' hp' _ => ?_⟩⟩
      have hpeq : p' = p := by omega
      subst p'
      exact hdiag
    -- Assume for contradiction that no `t_s`-valid `v ⊒ w_s` of length `2^(γ+1) - 1` succeeds.
    by_cases hwin_ex : ∃ v : PartialOracle, Extends w_s v ∧ v.length = 2 ^ (γ + 1) - 1 ∧
        IsValid t_s v ∧ DiagSucceeded i j r p v
    · obtain ⟨v, h1, h2, h3, h4⟩ := hwin_ex
      exact hwin v h1 h2 h3 h4
    exfalso
    -- Construct `u`: `t_s`-valid extension of `w_s` of length `2^n - 1`.
    obtain ⟨u, hwu_s, hu_len, hu_valid⟩ :=
      exists_valid_ext_of_len hsound_s hw_s_valid (extends_refl w_s) hw_s_le
    -- For each `z ∈ wordsOfLength n`, construct `lexKey`-minimal `u_z ⊒ u` of length `2^(γ+1) - 1`.
    have huz_ex : ∀ z : List Bool, z.length = n →
        ∃ u_z : PartialOracle, u_z.length = 2 ^ (γ + 1) - 1 ∧
          (Extends u u_z ∧ IsValid t_s u_z ∧ z ∈ toOracle u_z) ∧
          ∀ v : PartialOracle, v.length = 2 ^ (γ + 1) - 1 →
            (Extends u v ∧ IsValid t_s v ∧ z ∈ toOracle v) → lexKey u_z ≤ lexKey v := by
      intro z hz
      apply exists_lexMin_of_len (2 ^ (γ + 1) - 1)
        (fun v => Extends u v ∧ IsValid t_s v ∧ z ∈ toOracle v)
      let u1 := extendLevel u n {z}
      have hu1_valid : IsValid t_s u1 :=
        isValid_extendLevel_singleton_primePow hk1 hp_kind_or hpt_s hu_len hu_valid hz
      have hu1_len : u1.length = 2 ^ (n + 1) - 1 := length_extendLevel hu_len {z}
      have hu1_le : u1.length ≤ 2 ^ (γ + 1) - 1 := by
        rw [hu1_len]
        have hpow : 2 ^ (n + 1) ≤ 2 ^ (γ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      obtain ⟨v, hv_ext, hv_len, hv_valid⟩ :=
        exists_valid_ext_of_len hsound_s hu1_valid
          (extends_trans hwu_s (extends_extendLevel u n {z})) hu1_le
      have hz_u1 : z ∈ toOracle u1 :=
        (mem_toOracle_extendLevel_of_length hu_len {z} hz).mpr (Finset.mem_singleton_self z)
      have hz_lt : dyad z < u1.length := by
        rw [hu1_len]; exact (length_eq_iff_dyad_bounds z n).mp hz |>.2
      exact ⟨v, hv_len, ⟨extends_trans (extends_extendLevel u n {z}) hv_ext, hv_valid,
        (toOracle_mem_iff_of_extends hv_ext hz_lt).mpr hz_u1⟩⟩
    let uz (z : List Bool) : PartialOracle :=
      if h : z.length = n then Classical.choose (huz_ex z h) else u
    have huz_spec : ∀ z (hz : z.length = n),
        (uz z).length = 2 ^ (γ + 1) - 1 ∧
        Extends u (uz z) ∧ IsValid t_s (uz z) ∧ z ∈ toOracle (uz z) ∧
        (∀ v : PartialOracle, v.length = 2 ^ (γ + 1) - 1 →
          (Extends u v ∧ IsValid t_s v ∧ z ∈ toOracle v) → lexKey (uz z) ≤ lexKey v) := by
      intro z hz
      have hsp := Classical.choose_spec (huz_ex z hz)
      have heq : uz z = Classical.choose (huz_ex z hz) := by simp [uz, hz]
      rw [heq]
      exact ⟨hsp.1, hsp.2.1.1, hsp.2.1.2.1, hsp.2.1.2.2, hsp.2.2⟩
    -- At length `n`, `wordsAtLen (uz z) n = {z}`.
    have huz_at_n : ∀ z (hz : z.length = n), wordsAtLen (uz z) n = {z} := by
      intro z hz
      obtain ⟨_, _, hv, hz_mem, _⟩ := huz_spec z hz
      have hcard_le : (wordsAtLen (uz z) n).card ≤ 1 := by
        by_cases hij : i = j
        · subst hij
          have hq1 : IsPrimeMod4One p := by simpa using hp_kind
          exact hv.v7 i p hmem_ij hq1 hp_val k hk1
        · have hp3 : IsPrimeMod4Three p := by simpa [hij] using hp_kind
          exact (hv.v3 i j p hij hmem_ij hp3 hp_val k hk1).1
      have hzm : z ∈ wordsAtLen (uz z) n := mem_wordsAtLen.mpr ⟨hz, hz_mem⟩
      have hcard_pos : 1 ≤ (wordsAtLen (uz z) n).card := Finset.card_pos.mpr ⟨z, hzm⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le hcard_pos)
      rw [ha, Finset.mem_singleton] at hzm
      rwa [← hzm] at ha
    -- Early-exit check: all odd `z` accept `M_i^{u_z}(F_r^{u_z}(x0))`, all even `z` accept `M_j`.
    have hacc_odd : ∀ z, z.length = n → dyad z % 2 = 1 →
        MAccepts (toOracle (uz z)) i (evalF (toOracle (uz z)) r x0) := by
      intro z hz hodd
      by_contra hrej
      obtain ⟨huz_l, huz_e, huz_v, hz_m, _⟩ := huz_spec z hz
      obtain ⟨htr, _, hdefRej, _, _⟩ := hdef_all (uz z) huz_l
      have hz_lt : dyad z < (uz z).length := by
        rw [huz_l]
        have h1 := (length_eq_iff_dyad_bounds z n).mp hz |>.2
        have h2 : 2 ^ (n + 1) ≤ 2 ^ (γ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      apply hwin_ex
      refine ⟨uz z, extends_trans hwu_s huz_e, huz_l, huz_v, diagSucceeded_iff.mpr ⟨k, hk1, ?_⟩⟩
      dsimp only
      split_ifs with hij
      · left
        refine ⟨htr, fun O hO => mem_langA_iff.mpr (Or.inl ⟨k, hk1, rfl, z, hz, hodd,
          (totalExtends_apply hO hz_lt).mpr hz_m⟩), hdefRej hrej⟩
      · left
        refine ⟨htr, fun O hO => mem_langC_iff.mpr ⟨k, hk1, rfl, z, hz,
          (totalExtends_apply hO hz_lt).mpr hz_m⟩, hdefRej hrej⟩
    have hacc_even : ∀ z, z.length = n → dyad z % 2 = 0 →
        MAccepts (toOracle (uz z)) j (evalF (toOracle (uz z)) r x0) := by
      intro z hz heven
      by_contra hrej
      obtain ⟨huz_l, huz_e, huz_v, hz_m, _⟩ := huz_spec z hz
      obtain ⟨htr, _, _, _, hdefRej⟩ := hdef_all (uz z) huz_l
      have hz_lt : dyad z < (uz z).length := by
        rw [huz_l]
        have h1 := (length_eq_iff_dyad_bounds z n).mp hz |>.2
        have h2 : 2 ^ (n + 1) ≤ 2 ^ (γ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      apply hwin_ex
      refine ⟨uz z, extends_trans hwu_s huz_e, huz_l, huz_v, diagSucceeded_iff.mpr ⟨k, hk1, ?_⟩⟩
      dsimp only
      split_ifs with hij
      · right
        refine ⟨htr, fun O hO => mem_langB_iff.mpr ⟨k, hk1, rfl, z, hz, heven,
          (totalExtends_apply hO hz_lt).mpr hz_m⟩, hdefRej hrej⟩
      · have heq_ij : i = j := not_not.mp hij
        subst heq_ij
        left
        refine ⟨htr, fun O hO => mem_langC_iff.mpr ⟨k, hk1, rfl, z, hz,
          (totalExtends_apply hO hz_lt).mpr hz_m⟩, hdefRej hrej⟩
    -- Define the chosen accepting path `pathZ z` and base query set `Uz z` for each `z ∈ Σ^n`.
    let mIdx (z : List Bool) : ℕ := if dyad z % 2 = 1 then i else j
    have hmAcc : ∀ z (hz : z.length = n),
        ∃ p0, PathAcceptsM (toOracle (uz z)) (mIdx z) (evalF (toOracle (uz z)) r x0) p0 := by
      intro z hz
      rw [← mAccepts_iff]
      dsimp only [mIdx]
      split_ifs with hodd
      · exact hacc_odd z hz hodd
      · exact hacc_even z hz (by omega)
    let pathZ (z : List Bool) : List Bool :=
      if hz : z.length = n then Classical.choose (hmAcc z hz) else []
    have hpathZ_acc : ∀ z (hz : z.length = n),
        PathAcceptsM (toOracle (uz z)) (mIdx z) (evalF (toOracle (uz z)) r x0) (pathZ z) := by
      intro z hz
      have heq : pathZ z = Classical.choose (hmAcc z hz) := by simp [pathZ, hz]
      rw [heq]
      exact Classical.choose_spec (hmAcc z hz)
    let Uz (z : List Bool) : Finset (List Bool) :=
      ((queriesF (toOracle (uz z)) r x0).filter fun q => decide (n ≤ q.length)).toFinset ∪
        ((pathQueriesM (toOracle (uz z)) (mIdx z) (evalF (toOracle (uz z)) r x0) (pathZ z)).filter
          fun q => decide (n ≤ q.length)).toFinset
    have hUz_len : ∀ z q, q ∈ Uz z → n ≤ q.length := by
      intro z q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at h1; exact h1.2
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at h2; exact h2.2
    have hUz_sum : ∀ z, sumWordLen (Uz z) ≤ γ := by
      intro z
      have h1 := sumWordLen_union_le
        ((queriesF (toOracle (uz z)) r x0).filter fun q => decide (n ≤ q.length)).toFinset
        ((pathQueriesM (toOracle (uz z)) (mIdx z) (evalF (toOracle (uz z)) r x0) (pathZ z)).filter
          fun q => decide (n ≤ q.length)).toFinset
      have hF : sumWordLen ((queriesF (toOracle (uz z)) r x0).filter
          fun q => decide (n ≤ q.length)).toFinset ≤ n ^ r + r := by
        refine (sumWordLen_toFinset_le _).trans ?_
        have hsub : List.Sublist
            (((queriesF (toOracle (uz z)) r x0).filter
              fun q => decide (n ≤ q.length)).map List.length)
            ((queriesF (toOracle (uz z)) r x0).map List.length) :=
          (List.filter_sublist).map List.length
        exact (List.Sublist.sum_le_sum hsub fun _ _ => Nat.zero_le _).trans
          (by simpa [hx0_len] using sum_length_queriesF_le (toOracle (uz z)) r x0)
      have hM : sumWordLen ((pathQueriesM (toOracle (uz z)) (mIdx z)
          (evalF (toOracle (uz z)) r x0) (pathZ z)).filter
          fun q => decide (n ≤ q.length)).toFinset ≤ (n ^ r + r) ^ mIdx z + mIdx z := by
        refine (sumWordLen_toFinset_le _).trans ?_
        have hsub : List.Sublist
            (((pathQueriesM (toOracle (uz z)) (mIdx z)
              (evalF (toOracle (uz z)) r x0) (pathZ z)).filter
              fun q => decide (n ≤ q.length)).map List.length)
            ((pathQueriesM (toOracle (uz z)) (mIdx z)
              (evalF (toOracle (uz z)) r x0) (pathZ z)).map List.length) :=
          (List.filter_sublist).map List.length
        have h2 := (List.Sublist.sum_le_sum hsub fun _ _ => Nat.zero_le _).trans
          (sum_length_pathQueriesM_le (toOracle (uz z)) (mIdx z)
            (evalF (toOracle (uz z)) r x0) (pathZ z))
        have hy : (evalF (toOracle (uz z)) r x0).length ≤ n ^ r + r := by
          simpa [hx0_len] using length_evalF_le (toOracle (uz z)) r x0
        have hpow := Nat.pow_le_pow_left hy (mIdx z)
        omega
      have hbound : (n ^ r + r) + ((n ^ r + r) ^ mIdx z + mIdx z) ≤ γ := by
        dsimp only [mIdx]
        split_ifs
        · exact hγ_left
        · exact hγ_right
      exact h1.trans ((Nat.add_le_add hF hM).trans hbound)
    -- Define `Q_orig(z)` and `Q_full(z)` and extract Claim 12 properties!
    let Qorig (z : List Bool) : Finset (List Bool) := queryClosure (stepOrig (uz z) n) γ (Uz z)
    let Qfull (z : List Bool) : Finset (List Bool) := queryClosure (stepFull (uz z) n) γ (Uz z)
    have hUz_sub_orig : ∀ z, Uz z ⊆ Qorig z := fun z q hq =>
      mem_queryClosure_iff.mpr ⟨0, Nat.succ_pos γ, by rwa [queryClosureSeq_zero]⟩
    have hOrig_sub_full : ∀ z, Qorig z ⊆ Qfull z := fun z =>
      queryClosure_orig_subset_full (uz z) n γ (Uz z)
    have h12_orig : ∀ z,
        (∀ q ∈ Qorig z, n ≤ q.length ∧ q.length ≤ γ) ∧
        (Qorig z).card ≤ 2 * γ ∧
        (∀ q ∈ Qorig z, stepOrig (uz z) n q ⊆ Qorig z) := by
      intro z
      have h := claim12_general (step := stepOrig (uz z) n) (n := n) (γ := γ) (U := Uz z)
        (by omega) (hUz_len z) (hUz_sum z)
        (fun α q hq => mem_codewordChildrenF_length_ge (stepOrig_eq (uz z) n α ▸ hq))
        (two_mul_sumWordLen_stepOrig_le (uz z) n)
      exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    have h12_full : ∀ z,
        (∀ q ∈ Qfull z, n ≤ q.length ∧ q.length ≤ γ) ∧
        (Qfull z).card ≤ 2 * γ ∧
        (∀ q ∈ Qfull z, stepFull (uz z) n q ⊆ Qfull z) := by
      intro z
      have h := claim12_general (step := stepFull (uz z) n) (n := n) (γ := γ) (U := Uz z)
        (by omega) (hUz_len z) (hUz_sum z)
        (fun α q hq => by
          rcases mem_stepFull_iff.mp hq with h1 | h2
          · exact mem_codewordChildrenF_length_ge h1
          · exact mem_codewordChildrenK_length_ge h2)
        (two_mul_sumWordLen_stepFull_le (uz z) n)
      exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    -- Agreement with `uz z` on `Uz z` transfers `F_r^v(x0)` and `pathZ z` to `v`.
    have htransfer : ∀ z (hz : z.length = n) (v : PartialOracle),
        Extends u v → v.length = 2 ^ (γ + 1) - 1 →
        (∀ q ∈ Uz z, dyad q < v.length → (q ∈ toOracle v ↔ q ∈ toOracle (uz z))) →
        evalF (toOracle v) r x0 = evalF (toOracle (uz z)) r x0 ∧
        queriesF (toOracle v) r x0 = queriesF (toOracle (uz z)) r x0 ∧
        PathAcceptsM (toOracle v) (mIdx z) (evalF (toOracle v) r x0) (pathZ z) ∧
        pathQueriesM (toOracle v) (mIdx z) (evalF (toOracle v) r x0) (pathZ z) =
          pathQueriesM (toOracle (uz z)) (mIdx z) (evalF (toOracle (uz z)) r x0) (pathZ z) := by
      intro z hz v hv_u hv_l hv_ag
      obtain ⟨_, huz_e, _, _, _⟩ := huz_spec z hz
      have hdyad_v : ∀ q : List Bool, q.length ≤ γ → dyad q < v.length := by
        intro q hql
        rw [hv_l]
        have := dyad_lt_two_pow_succ_sub_one q
        have h2 : 2 ^ (q.length + 1) ≤ 2 ^ (γ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hF_ag : ∀ q ∈ queriesF (toOracle (uz z)) r x0, q ∈ toOracle v ↔ q ∈ toOracle (uz z) := by
        intro q hq
        have hql : q.length ≤ γ := (length_mem_queriesF_le hq).trans (by rw [hx0_len]; omega)
        by_cases hqn : n ≤ q.length
        · have hqU : q ∈ Uz z := Finset.mem_union_left _
            (by simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; exact ⟨hq, hqn⟩)
          exact hv_ag q hqU (hdyad_v q hql)
        · have hqu : dyad q < u.length := by
            rw [hu_len]; exact dyad_lt_two_pow_of_length_lt (by omega)
          exact (toOracle_mem_iff_of_extends hv_u hqu).trans
            (toOracle_mem_iff_of_extends huz_e hqu).symm
      obtain ⟨heval, hqF⟩ := evalF_congr hF_ag
      have hM_ag : ∀ q ∈ pathQueriesM (toOracle (uz z)) (mIdx z)
          (evalF (toOracle (uz z)) r x0) (pathZ z), q ∈ toOracle v ↔ q ∈ toOracle (uz z) := by
        intro q hq
        have hy : (evalF (toOracle (uz z)) r x0).length ≤ n ^ r + r := by
          simpa [hx0_len] using length_evalF_le (toOracle (uz z)) r x0
        have hql : q.length ≤ γ := by
          have h1 := length_mem_pathQueriesM_le hq
          have h2 := Nat.pow_le_pow_left hy (mIdx z)
          dsimp only [mIdx] at h1 h2 ⊢
          split_ifs at h1 h2 ⊢ <;> omega
        by_cases hqn : n ≤ q.length
        · have hqU : q ∈ Uz z := Finset.mem_union_right _
            (by simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; exact ⟨hq, hqn⟩)
          exact hv_ag q hqU (hdyad_v q hql)
        · have hqu : dyad q < u.length := by
            rw [hu_len]; exact dyad_lt_two_pow_of_length_lt (by omega)
          exact (toOracle_mem_iff_of_extends hv_u hqu).trans
            (toOracle_mem_iff_of_extends huz_e hqu).symm
      obtain ⟨hpath_iff, hqM⟩ := pathAcceptsM_congr hM_ag
      refine ⟨heval, hqF, ?_, ?_⟩
      · rw [heval]; exact hpath_iff.mpr (hpathZ_acc z hz)
      · rw [heval]; exact hqM
    -- **Claim 15 Half 1**: for every `α ∈ Σ^n`, `α ∈ Qorig α`!
    have hself_mem : ∀ α : List Bool, α.length = n → α ∈ Qorig α := by
      intro α hα_len
      by_contra hnot_in
      obtain ⟨huz_l, huz_e, huz_v, hα_m, hmin_α⟩ := huz_spec α hα_len
      have hQ_F : ∀ i' x' y', 1 ≤ i' → codeword i' x' y' ∈ Qorig α →
          ∀ q ∈ queriesF (toOracle (uz α)) i' x', n ≤ q.length → q ∈ Qorig α := by
        intro i' x' y' hi' hcw q hq hqn
        apply (h12_orig α).2.2 _ hcw
        rw [stepOrig_eq, codewordChildrenF_codeword (uz α) n hi' x' y']
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hq, hqn⟩
      have hQ_K : ∀ i' x' y', 1 ≤ i' → n < (codeword i' x' y').length →
          codeword i' x' y' ∈ Qorig α → codeword i' x' y' ∈ toOracle (uz α) →
          (Sum.inl i' ∈ t_s.dom ∧ 0 < t_s.val (.inl i') ∧
              (t_s.val (.inl i')).toNat ≤ dyad (codeword i' x' y')) ∨
            ∃ a b d p, 1 ≤ a ∧ y' = pair3 (List.replicate a false) (List.replicate b false) d ∧
              PathAcceptsWithin (toOracle (uz α)) a b d p ∧
              ∀ q ∈ pathQueriesWithin (toOracle (uz α)) a b d p, n ≤ q.length → q ∈ Qorig α := by
        intro i' x' y' hi' hgt hcw hmem
        left
        have hle := ((h12_orig α).1 _ hcw).2
        rcases claim11_1 hsound_s hwu_s hu_valid hu_len huz_e huz_v huz_l hα_len hα_m hmin_α
          hgt hle hmem with ⟨p', k', hp'3, _, _, hrep⟩ | ⟨i'', x'', hdom, hpos, hlo, heq⟩
        · exact absurd (by rw [hrep, List.length_replicate])
            (claim7_codeword_ne_prime_pow i' x' y' (by have := hp'3.mod_four; omega))
        · obtain ⟨rfl, _, _⟩ := claim7_codeword_inj heq
          exact ⟨hdom, hpos, hlo⟩
      have hnc_self : ¬QuerySetsConflict (uz α) (uz α) (Qorig α) (Qorig α) := by
        intro h; obtain ⟨q, _, _, hdiff⟩ := querySetsConflict_iff.mp h; exact hdiff Iff.rfl
      by_cases hij : i = j
      · -- `i = j`: extend `u` by `∅` on `Σ^n`, apply Claim 14 on `(t_s, Qorig α)`.
        subst hij
        have hq1 : IsPrimeMod4One p := by simpa using hp_kind
        let u' := extendLevel u n ∅
        have hu'_valid : IsValid t_s u' :=
          isValid_extendLevel_empty_mod4One hk1 hq1 hpt_s hu_len hu_valid
        have hu'_len : u'.length = 2 ^ (n + 1) - 1 := length_extendLevel hu_len ∅
        have hu'_ag : ∀ q ∈ Qorig α, dyad q < u'.length →
            (q ∈ toOracle u' ↔ q ∈ toOracle (uz α)) := by
          intro q hq hqlt
          have hq_ge := ((h12_orig α).1 q hq).1
          have hq_len : q.length = n := by
            refine le_antisymm ?_ hq_ge
            by_contra hgt
            have h1 : 2 ^ (n + 1) ≤ 2 ^ q.length :=
              Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
            have h2 := two_pow_sub_one_le_dyad q
            rw [hu'_len] at hqlt
            exact not_lt.mpr ((Nat.sub_le_sub_right h1 1).trans h2) hqlt
          have hq_ne : q ≠ α := fun heq => hnot_in (heq ▸ hq)
          have hnot_u' : q ∉ toOracle u' := by
            rw [mem_toOracle_extendLevel_of_length hu_len ∅ hq_len]; exact Finset.notMem_empty q
          have hnot_uz : q ∉ toOracle (uz α) := by
            intro hm
            have : q ∈ wordsAtLen (uz α) n := mem_wordsAtLen.mpr ⟨hq_len, hm⟩
            rw [huz_at_n α hα_len, Finset.mem_singleton] at this
            exact hq_ne this
          simp [hnot_u', hnot_uz]
        obtain ⟨v, huv', hv_l, hv_v, hv_ag, _⟩ :=
          claim14_extend (ReqTable.extends_refl t_s) hsound_s hwu_s hsound_s hwu_s hu_valid hu_len
            (le_of_lt hγ_gt) huz_e huz_v huz_l hα_len hα_m hmin_α
            huz_e huz_v huz_l hα_len hα_m hmin_α hQ_F hQ_F hQ_K hQ_K hnc_self
            (extends_extendLevel u n ∅) hu'_len hu'_valid hu'_ag hu'_ag
        have hv_u : Extends u v := extends_trans (extends_extendLevel u n ∅) huv'
        obtain ⟨_, _, hpath_v, _⟩ := htransfer α hα_len v hv_u hv_l
          (fun q hq hlt => hv_ag q (hUz_sub_orig α hq) hlt)
        have hm_eq : mIdx α = i := by dsimp only [mIdx]; split_ifs <;> omega
        rw [hm_eq] at hpath_v
        obtain ⟨htr, hdefAcc, _, _, _⟩ := hdef_all v hv_l
        apply hwin_ex
        refine ⟨v, extends_trans hwu_s hv_u, hv_l, hv_v, diagSucceeded_iff.mpr ⟨k, hk1, ?_⟩⟩
        dsimp only
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        right
        refine ⟨htr, fun O hO hmemC => ?_, hdefAcc ((mAccepts_iff _ _ _).mpr ⟨pathZ α, hpath_v⟩)⟩
        obtain ⟨k', hk', hrep, x, hxlen, hxO⟩ := mem_langC_iff.mp hmemC
        have hlen_eq : n = p ^ k' := by
          have := congrArg List.length hrep; simpa [x0] using this
        have hx_lt : dyad x < u'.length := by
          rw [hu'_len]; exact (length_eq_iff_dyad_bounds x n).mp (by omega) |>.2
        have hx_u' : x ∈ toOracle u' :=
          (totalExtends_apply (totalExtends_of_extends huv' hO) hx_lt).mp hxO
        rw [mem_toOracle_extendLevel_of_length hu_len ∅ (by omega)] at hx_u'
        exact Finset.notMem_empty x hx_u'
      · -- `i ≠ j`: pick `α' ∈ Σ^n` of opposite parity not in `Qorig α`, set `u' = u ∪ {α'}`.
        have h2γ_lt : 2 * γ < 2 ^ (n - 1) := by
          have h1 : 2 ^ (n + 1) * γ = 2 ^ (n - 1) * (4 * γ) := by
            have : 2 ^ (n + 1) = 2 ^ (n - 1) * 4 := by
              have heq : n + 1 = (n - 1) + 2 := by omega
              rw [heq, pow_add]; norm_num
            rw [this]; ring
          have h2 : 2 ^ (2 * n - 2) = 2 ^ (n - 1) * 2 ^ (n - 1) := by
            rw [← pow_add]; congr 1; omega
          have hpos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _
          rw [h1, h2] at hcount_lt
          have := Nat.lt_of_mul_lt_mul_left hcount_lt
          omega
        have hα'_ex : ∃ α' : List Bool, α'.length = n ∧
            (dyad α' % 2 = if dyad α % 2 = 1 then 0 else 1) ∧ α' ∉ Qorig α := by
          let S_opp := if dyad α % 2 = 1 then evenWordsOfLength n else oddWordsOfLength n
          have hScard : S_opp.card = 2 ^ (n - 1) := by
            dsimp only [S_opp]; split_ifs
            · exact card_evenWordsOfLength (by omega)
            · exact card_oddWordsOfLength (by omega)
          have hdiff_pos : 0 < (S_opp \ Qorig α).card := by
            have h1 := Finset.card_sdiff_add_card_inter S_opp (Qorig α)
            have h2 : (S_opp ∩ Qorig α).card ≤ (Qorig α).card :=
              Finset.card_le_card Finset.inter_subset_right
            have h3 := (h12_orig α).2.1
            omega
          obtain ⟨α', hα'm⟩ := Finset.card_pos.mp hdiff_pos
          obtain ⟨hα'S, hα'not⟩ := Finset.mem_sdiff.mp hα'm
          refine ⟨α', ?_, ?_, hα'not⟩
          · dsimp only [S_opp] at hα'S
            split_ifs at hα'S
            · exact (mem_evenWordsOfLength.mp hα'S).1
            · exact (mem_oddWordsOfLength.mp hα'S).1
          · dsimp only [S_opp] at hα'S
            split_ifs at hα'S ⊢
            · exact (mem_evenWordsOfLength.mp hα'S).2
            · exact (mem_oddWordsOfLength.mp hα'S).2
        obtain ⟨α', hα'_len, hα'_par, hα'_not⟩ := hα'_ex
        let u' := extendLevel u n {α'}
        have hu'_valid : IsValid t_s u' :=
          isValid_extendLevel_singleton_primePow hk1 hp_kind_or hpt_s hu_len hu_valid hα'_len
        have hu'_len : u'.length = 2 ^ (n + 1) - 1 := length_extendLevel hu_len {α'}
        have hu'_ag : ∀ q ∈ Qorig α, dyad q < u'.length →
            (q ∈ toOracle u' ↔ q ∈ toOracle (uz α)) := by
          intro q hq hqlt
          have hq_ge := ((h12_orig α).1 q hq).1
          have hq_len : q.length = n := by
            refine le_antisymm ?_ hq_ge
            by_contra hgt
            have h1 : 2 ^ (n + 1) ≤ 2 ^ q.length :=
              Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
            have h2 := two_pow_sub_one_le_dyad q
            rw [hu'_len] at hqlt
            exact not_lt.mpr ((Nat.sub_le_sub_right h1 1).trans h2) hqlt
          have hq_ne1 : q ≠ α := fun heq => hnot_in (heq ▸ hq)
          have hq_ne2 : q ≠ α' := fun heq => hα'_not (heq ▸ hq)
          have hnot_u' : q ∉ toOracle u' := by
            rw [mem_toOracle_extendLevel_of_length hu_len {α'} hq_len, Finset.mem_singleton]
            exact hq_ne2
          have hnot_uz : q ∉ toOracle (uz α) := by
            intro hm
            have : q ∈ wordsAtLen (uz α) n := mem_wordsAtLen.mpr ⟨hq_len, hm⟩
            rw [huz_at_n α hα_len, Finset.mem_singleton] at this
            exact hq_ne1 this
          simp [hnot_u', hnot_uz]
        obtain ⟨v, huv', hv_l, hv_v, hv_ag, _⟩ :=
          claim14_extend (ReqTable.extends_refl t_s) hsound_s hwu_s hsound_s hwu_s hu_valid hu_len
            (le_of_lt hγ_gt) huz_e huz_v huz_l hα_len hα_m hmin_α
            huz_e huz_v huz_l hα_len hα_m hmin_α hQ_F hQ_F hQ_K hQ_K hnc_self
            (extends_extendLevel u n {α'}) hu'_len hu'_valid hu'_ag hu'_ag
        have hv_u : Extends u v := extends_trans (extends_extendLevel u n {α'}) huv'
        obtain ⟨_, _, hpath_v, _⟩ := htransfer α hα_len v hv_u hv_l
          (fun q hq hlt => hv_ag q (hUz_sub_orig α hq) hlt)
        obtain ⟨htr, hdefAccI, hdefRejI, hdefAccJ, hdefRejJ⟩ := hdef_all v hv_l
        have hα'_lt : dyad α' < u'.length := by
          rw [hu'_len]; exact (length_eq_iff_dyad_bounds α' n).mp hα'_len |>.2
        have hα'_u' : α' ∈ toOracle u' :=
          (mem_toOracle_extendLevel_of_length hu_len {α'} hα'_len).mpr (Finset.mem_singleton_self _)
        have hprev_lt : w_prev.length < v.length := by
          have h1 := extends_length_le hw_prev_ext
          have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          have h2 : 2 ^ n < 2 ^ (γ + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        by_cases hα_odd : dyad α % 2 = 1
        · have hm_eq : mIdx α = i := by simp [mIdx, hα_odd]
          rw [hm_eq] at hpath_v
          have hα'_even : dyad α' % 2 = 0 := by simpa [hα_odd] using hα'_par
          by_cases hMj : MAccepts (toOracle v) j (evalF (toOracle v) r x0)
          · obtain ⟨t0, ht0_e, ht0_d, ht0_v, hv_t0⟩ :=
              isValid_insert_pair_zero_offdiag hi hj hij hnot_prev
                (hv_v.of_reqExtends ht_prev_ext)
                (hdefAccI ((mAccepts_iff _ _ _).mpr ⟨pathZ α, hpath_v⟩)) (hdefAccJ hMj)
            exact hno_pair ⟨t0, v, ht0_e, ht0_d, ht0_v,
              extends_trans hw_prev_ext (extends_trans hwu_s hv_u), hprev_lt, hv_t0⟩
          · apply hwin_ex
            refine ⟨v, extends_trans hwu_s hv_u, hv_l, hv_v, diagSucceeded_iff.mpr ⟨k, hk1, ?_⟩⟩
            dsimp only
            simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
            right
            exact ⟨htr, fun O hO => mem_langB_iff.mpr ⟨k, hk1, rfl, α', hα'_len, hα'_even,
              (totalExtends_apply (totalExtends_of_extends huv' hO) hα'_lt).mpr hα'_u'⟩,
              hdefRejJ hMj⟩
        · have hm_eq : mIdx α = j := by simp [mIdx, hα_odd]
          rw [hm_eq] at hpath_v
          have hα'_odd : dyad α' % 2 = 1 := by simpa [hα_odd] using hα'_par
          by_cases hMi : MAccepts (toOracle v) i (evalF (toOracle v) r x0)
          · obtain ⟨t0, ht0_e, ht0_d, ht0_v, hv_t0⟩ :=
              isValid_insert_pair_zero_offdiag hi hj hij hnot_prev
                (hv_v.of_reqExtends ht_prev_ext) (hdefAccI hMi)
                (hdefAccJ ((mAccepts_iff _ _ _).mpr ⟨pathZ α, hpath_v⟩))
            exact hno_pair ⟨t0, v, ht0_e, ht0_d, ht0_v,
              extends_trans hw_prev_ext (extends_trans hwu_s hv_u), hprev_lt, hv_t0⟩
          · apply hwin_ex
            refine ⟨v, extends_trans hwu_s hv_u, hv_l, hv_v, diagSucceeded_iff.mpr ⟨k, hk1, ?_⟩⟩
            dsimp only
            simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
            left
            exact ⟨htr, fun O hO => mem_langA_iff.mpr (Or.inl ⟨k, hk1, rfl, α', hα'_len, hα'_odd,
              (totalExtends_apply (totalExtends_of_extends huv' hO) hα'_lt).mpr hα'_u'⟩),
              hdefRejI hMi⟩
    -- **Claim 15 Half 2**: odd `z` and even `z'` of length `n` have conflicting `Qfull`.
    have hconflict : ∀ z z' : List Bool, z.length = n → z'.length = n →
        dyad z % 2 = 1 → dyad z' % 2 = 0 →
        QuerySetsConflict (uz z) (uz z') (Qfull z) (Qfull z') := by
      intro z z' hz hz' hodd heven
      by_contra hnc_full
      have hnc_orig : ¬QuerySetsConflict (uz z) (uz z') (Qorig z) (Qorig z') := by
        intro h; obtain ⟨q, h1, h2, hdiff⟩ := querySetsConflict_iff.mp h
        exact hnc_full (querySetsConflict_iff.mpr
          ⟨q, hOrig_sub_full z h1, hOrig_sub_full z' h2, hdiff⟩)
      obtain ⟨huz_l, huz_e, huz_v, hz_m, hmin_z⟩ := huz_spec z hz
      obtain ⟨huz'_l, huz'_e, huz'_v, hz'_m, hmin_z'⟩ := huz_spec z' hz'
      have hne_zz' : z ≠ z' := fun heq => by rw [heq] at hodd; omega
      have hz_in_orig : z ∈ Qorig z := hself_mem z hz
      have hz'_in_orig : z' ∈ Qorig z' := hself_mem z' hz'
      have hz_not_uz' : z ∉ toOracle (uz z') := by
        intro hm
        have : z ∈ wordsAtLen (uz z') n := mem_wordsAtLen.mpr ⟨hz, hm⟩
        rw [huz_at_n z' hz', Finset.mem_singleton] at this
        exact hne_zz' this
      have hz'_not_uz : z' ∉ toOracle (uz z) := by
        intro hm
        have : z' ∈ wordsAtLen (uz z) n := mem_wordsAtLen.mpr ⟨hz', hm⟩
        rw [huz_at_n z hz, Finset.mem_singleton] at this
        exact hne_zz' this.symm
      have hz_not_Qfull' : z ∉ Qfull z' := fun hm =>
        hnc_full (querySetsConflict_iff.mpr
          ⟨z, hOrig_sub_full z hz_in_orig, hm, fun h => hz_not_uz' (h.mp hz_m)⟩)
      have hz'_not_Qfull : z' ∉ Qfull z := fun hm =>
        hnc_full (querySetsConflict_iff.mpr
          ⟨z', hm, hOrig_sub_full z' hz'_in_orig, fun h => hz'_not_uz (h.mpr hz'_m)⟩)
      -- Build `u' = u ∪ {z, z'}` (`t_prev`-valid by Claim 10.2a!).
      let u' := extendLevel u n {z, z'}
      have hodd_n : n % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hp_odd))
      have hnp_prev : ∀ q' l', t_prev.hasNegPrime q' → 1 ≤ l' → n ≠ q' ^ l' := by
        intro q' l' hq't hl' heq
        have hq'0 : q' ≠ 0 := by
          intro h0; subst h0; rw [zero_pow (by omega)] at heq; omega
        have hq'_prime : Nat.Prime q' := by
          rcases ReqTable.hasNegPrime_cases hq't hq'0 with ⟨h1, _⟩ | ⟨h3, _⟩
          · exact h1.prime
          · exact h3.prime
        obtain ⟨hpq, _⟩ := prime_pow_eq_iff hp_prime hq'_prime hk1 heq
        have := hp_gt_neg q' hq't
        omega
      have hu'_valid : IsValid t_prev u' :=
        isValid_extendLevel_free_odd hodd_n hnp_prev hu_len (hu_valid.of_reqExtends ht_prev_ext)
          {z, z'}
      have hu'_len : u'.length = 2 ^ (n + 1) - 1 := length_extendLevel hu_len {z, z'}
      have hu'_ag1 : ∀ q ∈ Qfull z, dyad q < u'.length →
          (q ∈ toOracle u' ↔ q ∈ toOracle (uz z)) := by
        intro q hq hqlt
        have hq_ge := ((h12_full z).1 q hq).1
        have hq_len : q.length = n := by
          rw [length_eq_iff_dyad_bounds]
          have h1 := two_pow_sub_one_le_dyad q
          have h2 : 2 ^ n ≤ 2 ^ q.length := Nat.pow_le_pow_right (by omega) hq_ge
          omega
        rw [mem_toOracle_extendLevel_of_length hu_len {z, z'} hq_len, Finset.mem_insert,
          Finset.mem_singleton]
        have hqz : q ∈ toOracle (uz z) ↔ q = z := by
          have : q ∈ wordsAtLen (uz z) n ↔ q = z := by rw [huz_at_n z hz, Finset.mem_singleton]
          rw [← this, mem_wordsAtLen]; exact ⟨fun h => ⟨hq_len, h⟩, fun h => h.2⟩
        rw [hqz]
        have hne_z' : q ≠ z' := fun heq => hz'_not_Qfull (heq ▸ hq)
        simp [hne_z']
      have hu'_ag2 : ∀ q ∈ Qfull z', dyad q < u'.length →
          (q ∈ toOracle u' ↔ q ∈ toOracle (uz z')) := by
        intro q hq hqlt
        have hq_ge := ((h12_full z').1 q hq).1
        have hq_len : q.length = n := by
          rw [length_eq_iff_dyad_bounds]
          have h1 := two_pow_sub_one_le_dyad q
          have h2 : 2 ^ n ≤ 2 ^ q.length := Nat.pow_le_pow_right (by omega) hq_ge
          omega
        rw [mem_toOracle_extendLevel_of_length hu_len {z, z'} hq_len, Finset.mem_insert,
          Finset.mem_singleton]
        have hqz' : q ∈ toOracle (uz z') ↔ q = z' := by
          have : q ∈ wordsAtLen (uz z') n ↔ q = z' := by rw [huz_at_n z' hz', Finset.mem_singleton]
          rw [← this, mem_wordsAtLen]; exact ⟨fun h => ⟨hq_len, h⟩, fun h => h.2⟩
        rw [hqz']
        have hne_z : q ≠ z := fun heq => hz_not_Qfull' (heq ▸ hq)
        simp [hne_z]
      -- Apply Repaired Claim 14 on `(t_prev, Qfull z, Qfull z')`!
      have hQF_full : ∀ w0, ∀ i' x' y', 1 ≤ i' → codeword i' x' y' ∈ Qfull w0 →
          ∀ q ∈ queriesF (toOracle (uz w0)) i' x', n ≤ q.length → q ∈ Qfull w0 := by
        intro w0 i' x' y' hi' hcw q hq hqn
        apply (h12_full w0).2.2 _ hcw
        refine mem_stepFull_iff.mpr (Or.inl ?_)
        rw [codewordChildrenF_codeword (uz w0) n hi' x' y']
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hq, hqn⟩
      have hQK_full : ∀ w0 (hw0 : w0.length = n), ∀ i' x' y', 1 ≤ i' →
          n < (codeword i' x' y').length →
          codeword i' x' y' ∈ Qfull w0 → codeword i' x' y' ∈ toOracle (uz w0) →
          (Sum.inl i' ∈ t_prev.dom ∧ 0 < t_prev.val (.inl i') ∧
              (t_prev.val (.inl i')).toNat ≤ dyad (codeword i' x' y')) ∨
            ∃ a b d p, 1 ≤ a ∧ y' = pair3 (List.replicate a false) (List.replicate b false) d ∧
              PathAcceptsWithin (toOracle (uz w0)) a b d p ∧
              ∀ q ∈ pathQueriesWithin (toOracle (uz w0)) a b d p, n ≤ q.length → q ∈ Qfull w0 := by
        intro w0 hw0 i' x' y' hi' _ hcw hmem
        right
        have hyK : y' ∈ K_lang (toOracle (uz w0)) :=
          ((huz_spec w0 hw0).2.2.1.v1 i' x' y' hi' hmem).2
        obtain ⟨a, b, d, p0, ha1, hy_eq, hpath, hqK⟩ := codewordChildrenK_spec hi' hmem hyK
        exact ⟨a, b, d, p0, ha1, hy_eq, hpath, fun q hq hqn =>
          (h12_full w0).2.2 _ hcw (mem_stepFull_iff.mpr (Or.inr (hqK q hq hqn)))⟩
      obtain ⟨v, huv', hv_l, hv_v, hv_ag1, hv_ag2⟩ :=
        claim14_extend ht_prev_ext hsound_prev (extends_trans hw_prev_ext hwu_s)
          hsound_s hwu_s hu_valid hu_len (le_of_lt hγ_gt)
          huz_e huz_v huz_l hz hz_m hmin_z huz'_e huz'_v huz'_l hz' hz'_m hmin_z'
          (hQF_full z) (hQF_full z') (hQK_full z hz) (hQK_full z' hz') hnc_full
          (extends_extendLevel u n {z, z'}) hu'_len hu'_valid hu'_ag1 hu'_ag2
      have hv_u : Extends u v := extends_trans (extends_extendLevel u n {z, z'}) huv'
      have hprev_lt : w_prev.length < v.length := by
        have h1 := extends_length_le hw_prev_ext
        have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have h2 : 2 ^ n < 2 ^ (γ + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      obtain ⟨heval1, hqF1, hpath1, hqM1⟩ := htransfer z hz v hv_u hv_l
        (fun q hq hlt => hv_ag1 q (hOrig_sub_full z (hUz_sub_orig z hq)) hlt)
      obtain ⟨heval2, hqF2, hpath2, hqM2⟩ := htransfer z' hz' v hv_u hv_l
        (fun q hq hlt => hv_ag2 q (hOrig_sub_full z' (hUz_sub_orig z' hq)) hlt)
      have hm1 : mIdx z = i := by simp [mIdx, hodd]
      have hm2 : mIdx z' = j := by simp [mIdx, heven]
      rw [hm1] at hpath1 hqM1
      rw [hm2] at hpath2 hqM2
      by_cases hij : i = j
      · -- Case 2 (`i = j`): minimal `κ` on `Q_orig` gives `Uz z ≠ Uz z'`, so `pathZ z ≠ pathZ z'`.
        subst hij
        have hz_not_orig' : z ∉ Qorig z' := fun hm => hz_not_Qfull' (hOrig_sub_full z' hm)
        have hQorig_ne : Qorig z ≠ Qorig z' := fun heq => hz_not_orig' (heq ▸ hz_in_orig)
        have hUz_neq : Uz z ≠ Uz z' :=
          base_ne_of_queryClosureOrig_ne (by omega) hu_len huz_e huz'_e
            (hUz_len z) (hUz_sum z) (hUz_len z') (hUz_sum z') hnc_orig hQorig_ne
        have hpath_neq : pathZ z ≠ pathZ z' := by
          intro hpeq
          apply hUz_neq
          have hqF_eq : queriesF (toOracle (uz z)) r x0 = queriesF (toOracle (uz z')) r x0 :=
            hqF1.symm.trans hqF2
          have hqM_eq : pathQueriesM (toOracle (uz z)) i (evalF (toOracle (uz z)) r x0) (pathZ z) =
              pathQueriesM (toOracle (uz z')) i (evalF (toOracle (uz z')) r x0) (pathZ z') := by
            rw [← hqM1, ← hqM2, hpeq]
          dsimp only [Uz]
          rw [hm1, hm2, hqF_eq, hqM_eq]
        have hdyad_v : ∀ q : List Bool, q.length ≤ γ → dyad q < v.length := by
          intro q hql
          rw [hv_l]
          have := dyad_lt_two_pow_succ_sub_one q
          have h2 : 2 ^ (q.length + 1) ≤ 2 ^ (γ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hy_v_len : (evalF (toOracle v) r x0).length ≤ n ^ r + r := by
          simpa [hx0_len] using length_evalF_le (toOracle v) r x0
        have hq_def : ∀ w q, q ∈ pathQueriesM (toOracle v) i (evalF (toOracle v) r x0) w →
            dyad q < v.length := by
          intro w q hq
          have h1 := length_mem_pathQueriesM_le hq
          have h2 := Nat.pow_le_pow_left hy_v_len i
          exact hdyad_v q (by omega)
        have htwo : DefTwoPaths v i (evalF (toOracle v) r x0) :=
          defTwoPaths_iff.mpr ⟨pathZ z, pathZ z', hpath_neq,
            defAcceptsPath_iff.mpr ⟨hpath1, fun q hq => hq_def _ q hq⟩,
            defAcceptsPath_iff.mpr ⟨hpath2, fun q hq => hq_def _ q hq⟩⟩
        obtain ⟨t0, ht0_e, ht0_d, ht0_v, hv_t0⟩ :=
          isValid_insert_pair_zero_diag hi hnot_prev hv_v htwo
        exact hno_pair ⟨t0, v, ht0_e, ht0_d, ht0_v,
          extends_trans hw_prev_ext (extends_trans hwu_s hv_u), hprev_lt, hv_t0⟩
      · -- Case 1 (`i ≠ j`): both `M_i^v(F_r^v(x0))` and `M_j^v(F_r^v(x0))` definitely accept!
        obtain ⟨_, hdefAccI, _, hdefAccJ, _⟩ := hdef_all v hv_l
        obtain ⟨t0, ht0_e, ht0_d, ht0_v, hv_t0⟩ :=
          isValid_insert_pair_zero_offdiag hi hj hij hnot_prev hv_v
            (hdefAccI ((mAccepts_iff _ _ _).mpr ⟨pathZ z, hpath1⟩))
            (hdefAccJ ((mAccepts_iff _ _ _).mpr ⟨pathZ z', hpath2⟩))
        exact hno_pair ⟨t0, v, ht0_e, ht0_d, ht0_v,
          extends_trans hw_prev_ext (extends_trans hwu_s hv_u), hprev_lt, hv_t0⟩
    -- **Hartmanis–Hemachandra double-counting contradiction**!
    refine double_count_contradiction hn3 Qfull (fun z => (h12_full z).2.1) ?_ hcount_lt
    intro z hz_m z' hz'_m
    obtain ⟨hz, hodd⟩ := mem_oddWordsOfLength.mp hz_m
    obtain ⟨hz', heven⟩ := mem_evenWordsOfLength.mp hz'_m
    obtain ⟨huz_l, huz_e, huz_v, hz_o, hmin_z⟩ := huz_spec z hz
    obtain ⟨huz'_l, huz'_e, huz'_v, hz'_o, hmin_z'⟩ := huz_spec z' hz'
    have hQF : ∀ w0, ∀ i' x' y', 1 ≤ i' → codeword i' x' y' ∈ Qfull w0 →
        ∀ q ∈ queriesF (toOracle (uz w0)) i' x', n ≤ q.length → q ∈ Qfull w0 := by
      intro w0 i' x' y' hi' hcw q hq hqn
      apply (h12_full w0).2.2 _ hcw
      refine mem_stepFull_iff.mpr (Or.inl ?_)
      rw [codewordChildrenF_codeword (uz w0) n hi' x' y']
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨hq, hqn⟩
    obtain ⟨α, hα_len, hα1, hα2, hαdiff⟩ :=
      claim13_conflict_at_n hsound_s hwu_s hu_valid hu_len
        huz_e huz_v huz_l hz hz_o hmin_z huz'_e huz'_v huz'_l hz' hz'_o hmin_z'
        (h12_full z).1 (hQF z) (hQF z')
        (hconflict z z' hz hz' hodd heven)
    by_cases hα_in : α ∈ toOracle (uz z)
    · have hα_eq : α = z := by
        have : α ∈ wordsAtLen (uz z) n := mem_wordsAtLen.mpr ⟨hα_len, hα_in⟩
        rwa [huz_at_n z hz, Finset.mem_singleton] at this
      exact Or.inr (hα_eq ▸ hα2)
    · have hα_in' : α ∈ toOracle (uz z') := by
        by_contra hn; exact hαdiff ⟨fun h => absurd h hα_in, fun h => absurd h hn⟩
      have hα_eq : α = z' := by
        have : α ∈ wordsAtLen (uz z') n := mem_wordsAtLen.mpr ⟨hα_len, hα_in'⟩
        rwa [huz_at_n z' hz', Finset.mem_singleton] at this
      exact Or.inl (hα_eq ▸ hα1)

end StagePrefix

end Papers.lipics_mfcs_2019_47
