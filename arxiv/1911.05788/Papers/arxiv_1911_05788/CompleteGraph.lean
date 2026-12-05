module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixie Yu, Kai Zhou, P. Jeffrey Brantingham,
   Yevgeniy Vorobeychik, "Computing Equilibria in Binary Networked Public Goods Games",
   arXiv:1911.05788, https://arxiv.org/abs/1911.05788. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_05788.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Binary Networked Public Goods Games on Complete Graphs

Formalizes Section 3.1 (Proposition `\ref{P:psne}`, `main.tex:308-358`) and the complete-graph
social-welfare identity from Section 4 (`main.tex:635`) of *Computing Equilibria in Binary
Networked Public Goods Games* (`arXiv:1911.05788`).

## Main definitions

* `Papers.arxiv_1911_05788.BNPG.alwaysInvestSet`: the set `I₊(k) = {i | c_i < Δg_i(k)}`.
* `Papers.arxiv_1911_05788.BNPG.neverInvestSet`: the set `I₋(k) = {i | c_i > Δg_i(k - 1)}`.
* `Papers.arxiv_1911_05788.BNPG.indifferentSet`: the set `T(k) = V \ (I₊(k) ∪ I₋(k))`.
* `Papers.arxiv_1911_05788.completeGraphSolve`: explicit `O(n²)` algorithm deciding PSNE
  existence and constructing a PSNE on `K_n` while counting primitive comparisons.

## Main results

* `Papers.arxiv_1911_05788.BNPG.completeGraph_exists_nonTrivialPSNE_card_iff`: Proposition 3.2
  (`\ref{P:psne}`), characterizing non-trivial PSNEs with `k ∈ (0, n)` investing players on `K_n`.
* `Papers.arxiv_1911_05788.BNPG.completeGraph_not_exists_psne_of_gap`: impossibility when some
  player satisfies `Δg_i(k - 1) < c_i < Δg_i(k)`.
* `Papers.arxiv_1911_05788.completeGraphSolve_spec`: soundness, completeness, and `≤ 2n² + 2n`
  step bound of the complete-graph PSNE algorithm (`main.tex:355-358`).
* `Papers.arxiv_1911_05788.BNPG.completeGraph_homogeneous_socialWelfare_eq` and
  `Papers.arxiv_1911_05788.BNPG.completeGraph_homogeneous_optimal_k_psne`:
  social welfare formula and socially optimal `k`-investor PSNE on `K_n` for homogeneous BNPGs.
-/

public section

namespace Papers.arxiv_1911_05788

open Finset

namespace BNPG

section CompleteGraph

variable {V : Type*} [Fintype V] (G : BNPG V)

/-- Players who strictly prefer investing when `k` other players invest:
`I₊(k) = {i ∈ V | c_i < Δg_i(k)}` (`main.tex:314`). -/
noncomputable def alwaysInvestSet (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun i ↦ G.cost i < G.deltaExternality i k

/-- Players who strictly prefer not investing when `k - 1` other players invest:
`I₋(k) = {i ∈ V | c_i > Δg_i(k - 1)}` (`main.tex:315`). -/
noncomputable def neverInvestSet (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun i ↦ G.deltaExternality i (k - 1) < G.cost i

/-- Remaining players `T(k) = V \ (I₊(k) ∪ I₋(k))` (`main.tex:345`). -/
noncomputable def indifferentSet (k : ℕ) : Finset V := by
  classical
  exact Finset.univ \ (G.alwaysInvestSet k ∪ G.neverInvestSet k)

theorem mem_alwaysInvestSet {k : ℕ} {i : V} :
    i ∈ G.alwaysInvestSet k ↔ G.cost i < G.deltaExternality i k := by
  classical
  simp [alwaysInvestSet]

theorem mem_neverInvestSet {k : ℕ} {i : V} :
    i ∈ G.neverInvestSet k ↔ G.deltaExternality i (k - 1) < G.cost i := by
  classical
  simp [neverInvestSet]

theorem mem_indifferentSet {k : ℕ} {i : V} :
    i ∈ G.indifferentSet k ↔
      G.deltaExternality i k ≤ G.cost i ∧ G.cost i ≤ G.deltaExternality i (k - 1) := by
  classical
  simp only [indifferentSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
    mem_alwaysInvestSet, mem_neverInvestSet, true_and, not_or, not_lt]

/-- Cardinality of `T(k)` when `I₊(k)` and `I₋(k)` are disjoint. -/
theorem card_indifferentSet_of_disjoint {k : ℕ}
    (hdisj : Disjoint (G.alwaysInvestSet k) (G.neverInvestSet k)) :
    (G.indifferentSet k).card =
      Fintype.card V - ((G.alwaysInvestSet k).card + (G.neverInvestSet k).card) := by
  classical
  have heq : G.indifferentSet k = Finset.univ \ (G.alwaysInvestSet k ∪ G.neverInvestSet k) := by
    ext i
    simp [mem_indifferentSet, mem_alwaysInvestSet, mem_neverInvestSet, not_or, not_lt]
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_union_of_disjoint hdisj]

/-- On the complete graph, `investingNeighbors x i` equals `investingCount x - 1` if `x i = true`,
and `investingCount x` if `x i = false`. -/
theorem completeGraph_investingNeighbors_eq [DecidableRel G.graph.Adj]
    (hK : G.graph = ⊤) (x : V → Bool) (i : V) :
    G.investingNeighbors x i = investingCount x - (x i).toNat := by
  classical
  have hN : G.graph.neighborFinset i = Finset.univ.erase i := by
    ext j
    simp [SimpleGraph.mem_neighborFinset, hK, ne_comm]
  rw [G.investingNeighbors_eq_card, investingCount_eq_card, hN]
  have hfilt :
      ((Finset.univ.erase i).filter fun j ↦ x j = true) =
        (Finset.univ.filter fun j ↦ x j = true).erase i := by
    ext j
    simp
  rw [hfilt]
  cases hxi : x i with
  | false =>
    have hni : i ∉ Finset.univ.filter fun j ↦ x j = true := by simp [hxi]
    rw [Finset.erase_eq_of_notMem hni]
    simp
  | true =>
    have hi : i ∈ Finset.univ.filter fun j ↦ x j = true := by simp [hxi]
    rw [Finset.card_erase_of_mem hi]
    simp

/-- On the complete graph, a profile `x` with `k` investing players is a PSNE iff every
player in `I₊(k)` invests and no player in `I₋(k)` invests. -/
theorem completeGraph_isPSNE_iff_sets [DecidableRel G.graph.Adj]
    (hK : G.graph = ⊤) {k : ℕ} {x : V → Bool} (hxk : investingCount x = k) :
    G.IsPSNE x ↔
      (∀ i ∈ G.alwaysInvestSet k, x i = true) ∧ (∀ i ∈ G.neverInvestSet k, x i = false) := by
  rw [G.isPSNE_iff_delta]
  constructor
  · intro h
    constructor
    · intro i hi
      rw [mem_alwaysInvestSet] at hi
      by_contra hne
      have hxf : x i = false := Bool.eq_false_iff.mpr hne
      have hle := (h i).2 hxf
      rw [G.completeGraph_investingNeighbors_eq hK, hxk, hxf] at hle
      simp only [Bool.toNat_false, Nat.sub_zero] at hle
      exact (not_le_of_gt hi) hle
    · intro i hi
      rw [mem_neverInvestSet] at hi
      by_contra hne
      have hxt : x i = true := by
        cases hxi : x i
        · exact False.elim (hne hxi)
        · rfl
      have hle := (h i).1 hxt
      rw [G.completeGraph_investingNeighbors_eq hK, hxk, hxt] at hle
      simp only [Bool.toNat_true] at hle
      exact (not_le_of_gt hi) hle
  · rintro ⟨hpos, hneg⟩ i
    rw [G.completeGraph_investingNeighbors_eq hK, hxk]
    constructor
    · intro hxt
      simp only [hxt, Bool.toNat_true]
      by_contra hlt
      push Not at hlt
      have hxf := hneg i (G.mem_neverInvestSet.mpr hlt)
      rw [hxt] at hxf
      exact Bool.noConfusion hxf
    · intro hxf
      simp only [hxf, Bool.toNat_false, Nat.sub_zero]
      by_contra hlt
      push Not at hlt
      have hxt := hpos i (G.mem_alwaysInvestSet.mpr hlt)
      rw [hxf] at hxt
      exact Bool.noConfusion hxt

/-- If some player `i` satisfies `Δg_i(k - 1) < c_i < Δg_i(k)` on `K_n`, then no PSNE with `k`
investing players exists. -/
theorem completeGraph_not_exists_psne_of_gap [DecidableRel G.graph.Adj]
    (hK : G.graph = ⊤) {k : ℕ}
    (hgap : ∃ i : V, G.deltaExternality i (k - 1) < G.cost i ∧
      G.cost i < G.deltaExternality i k) :
    ¬ ∃ x : V → Bool, G.IsPSNE x ∧ investingCount x = k := by
  rintro ⟨x, hx, hxk⟩
  obtain ⟨i, hneg, hpos⟩ := hgap
  have ⟨h1, h2⟩ := (G.completeGraph_isPSNE_iff_sets hK hxk).mp hx
  have ht := h1 i (G.mem_alwaysInvestSet.mpr hpos)
  have hf := h2 i (G.mem_neverInvestSet.mpr hneg)
  rw [ht] at hf
  exact Bool.noConfusion hf

/-- **Proposition 3.2 (`\ref{P:psne}`, `main.tex:331-353`)**:
On a complete graph `K_n`, assuming no player satisfies `Δg_i(k - 1) < c_i < Δg_i(k)`, a
heterogeneous BNPG has a non-trivial PSNE with `k ∈ (0, n)` investing players if and only if
`|I₊(k)| ≤ k`, `|I₋(k)| ≤ n - k`, and `|V \ (I₊(k) ∪ I₋(k))| ≥ k - |I₊(k)|`. -/
theorem completeGraph_exists_nonTrivialPSNE_card_iff [DecidableRel G.graph.Adj]
    (hK : G.graph = ⊤) {k : ℕ} (hk0 : 0 < k) (hkn : k < Fintype.card V)
    (hNoGap : ∀ i : V, ¬ (G.deltaExternality i (k - 1) < G.cost i ∧
      G.cost i < G.deltaExternality i k)) :
    (∃ x : V → Bool, G.IsNonTrivialPSNE x ∧ investingCount x = k) ↔
      (G.alwaysInvestSet k).card ≤ k ∧
      (G.neverInvestSet k).card ≤ Fintype.card V - k ∧
      k - (G.alwaysInvestSet k).card ≤ (G.indifferentSet k).card := by
  classical
  have hdisj : Disjoint (G.alwaysInvestSet k) (G.neverInvestSet k) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact hNoGap i ⟨G.mem_neverInvestSet.mp hi2, G.mem_alwaysInvestSet.mp hi1⟩
  have hindCard := G.card_indifferentSet_of_disjoint hdisj
  constructor
  · rintro ⟨x, hxnt, hxk⟩
    have ⟨hpos, hneg⟩ := (G.completeGraph_isPSNE_iff_sets hK hxk).mp hxnt.isPSNE
    let S : Finset V := Finset.univ.filter fun i ↦ x i = true
    have hScard : S.card = k := by rw [← investingCount_eq_card x]; exact hxk
    have hsub1 : G.alwaysInvestSet k ⊆ S := fun i hi ↦ by
      simp [S, hpos i hi]
    have hsub2 : G.neverInvestSet k ⊆ Finset.univ \ S := fun i hi ↦ by
      simp [S, hneg i hi]
    have hcard1 : (G.alwaysInvestSet k).card ≤ k := by
      calc (G.alwaysInvestSet k).card ≤ S.card := Finset.card_le_card hsub1
        _ = k := hScard
    have hcard2 : (G.neverInvestSet k).card ≤ Fintype.card V - k := by
      have hcomp : (Finset.univ \ S).card = Fintype.card V - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hScard]
      exact hcomp ▸ Finset.card_le_card hsub2
    refine ⟨hcard1, hcard2, ?_⟩
    omega
  · rintro ⟨hcard1, _, hcard3⟩
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcard3
    let S : Finset V := G.alwaysInvestSet k ∪ A
    have hdisjA : Disjoint (G.alwaysInvestSet k) A := by
      rw [Finset.disjoint_left]
      intro i hi1 hiA
      have hiT := G.mem_indifferentSet.mp (hAsub hiA)
      exact (not_le_of_gt (G.mem_alwaysInvestSet.mp hi1)) hiT.1
    have hScard : S.card = k := by
      rw [Finset.card_union_of_disjoint hdisjA, hAcard]
      omega
    let x : V → Bool := fun i ↦ decide (i ∈ S)
    have hxk : investingCount x = k := by
      have hfilt : (Finset.univ.filter fun i ↦ x i = true) = S := by
        ext i; simp [x]
      rw [investingCount_eq_card, hfilt, hScard]
    refine ⟨x, ?_, hxk⟩
    rw [G.isNonTrivialPSNE_iff_card, hxk]
    refine ⟨(G.completeGraph_isPSNE_iff_sets hK hxk).mpr ⟨?_, ?_⟩, hk0, hkn⟩
    · intro i hi
      simp [x, S, hi]
    · intro i hi
      simp only [x, decide_eq_false_iff_not, S, Finset.mem_union, not_or]
      refine ⟨fun h1 ↦ Finset.disjoint_left.mp hdisj h1 hi, fun hA ↦ ?_⟩
      have hiT := G.mem_indifferentSet.mp (hAsub hA)
      exact (not_le_of_gt (G.mem_neverInvestSet.mp hi)) hiT.2

/-- Trivial all-zero profile is a PSNE on `K_n` iff `Δg_i(0) ≤ c_i` for every player `i`. -/
theorem completeGraph_isPSNE_allFalse_iff [DecidableRel G.graph.Adj] (hK : G.graph = ⊤) :
    G.IsPSNE (fun _ ↦ false) ↔ ∀ i : V, G.deltaExternality i 0 ≤ G.cost i := by
  rw [G.isPSNE_iff_delta]
  constructor
  · intro h i
    have hi := (h i).2 rfl
    rwa [G.completeGraph_investingNeighbors_eq hK, investingCount_const_false] at hi
  · intro h i
    rw [G.completeGraph_investingNeighbors_eq hK, investingCount_const_false]
    simp [h i]

/-- Trivial all-one profile is a PSNE on `K_n` iff `c_i ≤ Δg_i(n - 1)` for every player `i`. -/
theorem completeGraph_isPSNE_allTrue_iff [DecidableRel G.graph.Adj] (hK : G.graph = ⊤) :
    G.IsPSNE (fun _ ↦ true) ↔ ∀ i : V, G.cost i ≤ G.deltaExternality i (Fintype.card V - 1) := by
  rw [G.isPSNE_iff_delta]
  constructor
  · intro h i
    have hi := (h i).1 rfl
    rwa [G.completeGraph_investingNeighbors_eq hK, investingCount_const_true] at hi
  · intro h i
    rw [G.completeGraph_investingNeighbors_eq hK, investingCount_const_true]
    simp [h i]

/-! ### Complete-Graph Social Welfare for Homogeneous BNPGs (`main.tex:635`) -/

/-- On a complete graph `K_n`, in any homogeneous BNPG with shared externality `g`, the social
welfare of an action profile `x` with `k` investing players equals
`n * g(k) - ∑_{i : x_i = 1} c_i`. -/
theorem completeGraph_homogeneous_socialWelfare_eq [DecidableRel G.graph.Adj]
    (hK : G.graph = ⊤) {g : ℕ → ℝ} (hg : ∀ i : V, G.externality i = g) (x : V → Bool) :
    G.socialWelfare x =
      (Fintype.card V : ℝ) * g (investingCount x) -
        ∑ i ∈ Finset.univ.filter (fun i ↦ x i = true), G.cost i := by
  rw [G.socialWelfare_eq_sum]
  have hterm : ∀ i : V,
      G.utility i x = g (investingCount x) - if x i = true then G.cost i else 0 := by
    intro i
    rw [G.utility_eq_localUtility, G.completeGraph_investingNeighbors_eq hK]
    cases hxi : x i with
    | false =>
      simp [hg i]
    | true =>
      have hpos : 1 ≤ investingCount x := by
        rw [investingCount_eq_card]
        exact Finset.card_pos.mpr ⟨i, by simp [hxi]⟩
      simp only [localUtility_true, Bool.toNat_true, hg i, ↓reduceIte]
      have hsub : investingCount x - 1 + 1 = investingCount x := Nat.sub_add_cancel hpos
      rw [hsub]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_filter]

/-- Existence of a socially optimal PSNE among all PSNEs on a complete graph whenever at least one
PSNE exists (`main.tex:145, 635`). -/
theorem completeGraph_exists_sociallyOptimal_psne [DecidableRel G.graph.Adj]
    (hex : ∃ x : V → Bool, G.IsPSNE x) :
    ∃ x : V → Bool, G.IsPSNE x ∧
      ∀ y : V → Bool, G.IsPSNE y → G.socialWelfare y ≤ G.socialWelfare x := by
  classical
  let P : Finset (V → Bool) := Finset.univ.filter fun x ↦ G.IsPSNE x
  have hPne : P.Nonempty := by
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, by simp [P, hx]⟩
  obtain ⟨x, hxP, hxmax⟩ := Finset.exists_max_image P G.socialWelfare hPne
  exact ⟨x, (Finset.mem_filter.mp hxP).2,
    fun y hy ↦ hxmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)⟩

/-- For a homogeneous BNPG on `K_n`, if a PSNE with `k ∈ (0, n)` investing players exists, then
choosing `I₊(k)` together with the `k - |I₊(k)|` minimum-cost players in `T(k)` yields a PSNE
maximizing social welfare among all PSNEs with `k` investing players (`main.tex:635`). -/
theorem completeGraph_homogeneous_optimal_k_psne [DecidableRel G.graph.Adj]
    (hK : G.graph = ⊤) {g : ℕ → ℝ} (hg : ∀ i : V, G.externality i = g)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < Fintype.card V)
    (hex : ∃ x : V → Bool, G.IsPSNE x ∧ investingCount x = k) :
    ∃ A : Finset V,
      A ⊆ G.indifferentSet k ∧
      A.card = k - (G.alwaysInvestSet k).card ∧
      (∀ B ⊆ G.indifferentSet k, B.card = k - (G.alwaysInvestSet k).card →
        ∑ i ∈ A, G.cost i ≤ ∑ i ∈ B, G.cost i) ∧
      let x : V → Bool := fun i ↦ by classical exact decide (i ∈ G.alwaysInvestSet k ∪ A)
      G.IsNonTrivialPSNE x ∧ investingCount x = k ∧
        ∀ y : V → Bool, G.IsPSNE y → investingCount y = k →
          G.socialWelfare y ≤ G.socialWelfare x := by
  classical
  have hNoGap : ∀ i : V, ¬ (G.deltaExternality i (k - 1) < G.cost i ∧
      G.cost i < G.deltaExternality i k) := fun i hi ↦
    G.completeGraph_not_exists_psne_of_gap hK ⟨i, hi⟩ hex
  have hdisj : Disjoint (G.alwaysInvestSet k) (G.neverInvestSet k) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact hNoGap i ⟨G.mem_neverInvestSet.mp hi2, G.mem_alwaysInvestSet.mp hi1⟩
  have hcond :
      (G.alwaysInvestSet k).card ≤ k ∧
      (G.neverInvestSet k).card ≤ Fintype.card V - k ∧
      k - (G.alwaysInvestSet k).card ≤ (G.indifferentSet k).card := by
    apply (G.completeGraph_exists_nonTrivialPSNE_card_iff hK hk0 hkn hNoGap).mp
    obtain ⟨x, hx, hxk⟩ := hex
    exact ⟨x, (G.isNonTrivialPSNE_iff_card x).mpr ⟨hx, hxk.symm ▸ hk0, hxk.symm ▸ hkn⟩, hxk⟩
  let r := k - (G.alwaysInvestSet k).card
  let Cands : Finset (Finset V) := (G.indifferentSet k).powersetCard r
  have hCandsNe : Cands.Nonempty := by
    obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq hcond.2.2
    exact ⟨A₀, Finset.mem_powersetCard.mpr ⟨hA₀sub, hA₀card⟩⟩
  obtain ⟨A, hAmem, hAmin⟩ := Finset.exists_min_image Cands (fun B ↦ ∑ i ∈ B, G.cost i) hCandsNe
  obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hAmem
  have hdisjA : Disjoint (G.alwaysInvestSet k) A := by
    rw [Finset.disjoint_left]
    intro i hi1 hiA
    have hiT := G.mem_indifferentSet.mp (hAsub hiA)
    exact (not_le_of_gt (G.mem_alwaysInvestSet.mp hi1)) hiT.1
  refine ⟨A, hAsub, hAcard, fun B hBsub hBcard ↦
    hAmin B (Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩), ?_⟩
  dsimp only
  set x : V → Bool := fun i ↦ decide (i ∈ G.alwaysInvestSet k ∪ A)
  have hfiltX : (Finset.univ.filter fun i ↦ x i = true) = G.alwaysInvestSet k ∪ A := by
    ext i; simp [x]
  have hxk : investingCount x = k := by
    rw [investingCount_eq_card, hfiltX, Finset.card_union_of_disjoint hdisjA, hAcard]
    omega
  have hxPSNE : G.IsPSNE x := by
    refine (G.completeGraph_isPSNE_iff_sets hK hxk).mpr ⟨?_, ?_⟩
    · intro i hi; simp [x, hi]
    · intro i hi
      simp only [x, decide_eq_false_iff_not, Finset.mem_union, not_or]
      refine ⟨fun h1 ↦ Finset.disjoint_left.mp hdisj h1 hi, fun hA ↦ ?_⟩
      have hiT := G.mem_indifferentSet.mp (hAsub hA)
      exact (not_le_of_gt (G.mem_neverInvestSet.mp hi)) hiT.2
  refine ⟨(G.isNonTrivialPSNE_iff_card x).mpr ⟨hxPSNE, hxk.symm ▸ hk0, hxk.symm ▸ hkn⟩, hxk, ?_⟩
  intro y hy hyk
  rw [G.completeGraph_homogeneous_socialWelfare_eq hK hg y,
    G.completeGraph_homogeneous_socialWelfare_eq hK hg x, hyk, hxk]
  have hle : ∑ i ∈ Finset.univ.filter (fun i ↦ x i = true), G.cost i ≤
      ∑ i ∈ Finset.univ.filter (fun i ↦ y i = true), G.cost i := by
    let Sy := Finset.univ.filter (fun i ↦ y i = true)
    have ⟨hpos, hneg⟩ := (G.completeGraph_isPSNE_iff_sets hK hyk).mp hy
    have hIsub : G.alwaysInvestSet k ⊆ Sy := fun i hi ↦ by simp [Sy, hpos i hi]
    let B := Sy \ G.alwaysInvestSet k
    have hBsub : B ⊆ G.indifferentSet k := fun i hi ↦ by
      obtain ⟨hiSy, hiNotPos⟩ := Finset.mem_sdiff.mp hi
      have hyi : y i = true := (Finset.mem_filter.mp hiSy).2
      have hiNotNeg : i ∉ G.neverInvestSet k := fun hni ↦ by
        have := hneg i hni
        rw [hyi] at this
        exact Bool.noConfusion this
      rw [G.mem_indifferentSet]
      exact ⟨not_lt.mp (fun hlt ↦ hiNotPos (G.mem_alwaysInvestSet.mpr hlt)),
        not_lt.mp (fun hlt ↦ hiNotNeg (G.mem_neverInvestSet.mpr hlt))⟩
    have hSyCard : Sy.card = k := by rw [← investingCount_eq_card y]; exact hyk
    have hBcard : B.card = r := by
      rw [Finset.card_sdiff_of_subset hIsub, hSyCard]
    have hSyEq : Sy = G.alwaysInvestSet k ∪ B := (Finset.union_sdiff_of_subset hIsub).symm
    have hdisjB : Disjoint (G.alwaysInvestSet k) B := Finset.disjoint_sdiff
    rw [hfiltX, Finset.sum_union hdisjA]
    change (∑ i ∈ G.alwaysInvestSet k, G.cost i) + ∑ i ∈ A, G.cost i ≤ ∑ i ∈ Sy, G.cost i
    rw [hSyEq, Finset.sum_union hdisjB]
    exact add_le_add le_rfl (hAmin B (Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩))
  linarith

end CompleteGraph

end BNPG

/-! ### Explicit `O(n²)` Complete-Graph PSNE Algorithm (`main.tex:355-358`) -/

section CompleteGraphAlgorithm

/-- Scan players `0, …, n - 1` for a candidate count `k ∈ (0, n)` on `K_n`, classifying each player
into `I₊(k)`, `I₋(k)`, or `T(k)` using `2` oracle queries per player (`2n` queries total).
Returns `(option_profile, query_count)`. -/
def completeGraphCheckK (n : ℕ) (brLe brGe : Fin n → ℕ → Bool) (k : ℕ) :
    Option (Fin n → Bool) × ℕ :=
  let players := List.finRange n
  let gap := players.any fun i ↦ !brLe i k && !brGe i (k - 1)
  if gap then
    (none, 2 * n)
  else
    let posList := players.filter fun i ↦ !brLe i k
    let negList := players.filter fun i ↦ !brGe i (k - 1)
    let indList := players.filter fun i ↦ brLe i k && brGe i (k - 1)
    if posList.length ≤ k && negList.length ≤ n - k then
      let chosen := posList ++ indList.take (k - posList.length)
      (some fun i ↦ decide (i ∈ chosen), 2 * n)
    else
      (none, 2 * n)

private def completeGraphLoop (n : ℕ) (brLe brGe : Fin n → ℕ → Bool) :
    List ℕ → Option (Fin n → Bool) × ℕ
  | [] => (none, 0)
  | k :: ks =>
    let (res, c₁) := completeGraphCheckK n brLe brGe k
    match res with
    | some x => (some x, c₁)
    | none =>
      let (res₂, c₂) := completeGraphLoop n brLe brGe ks
      (res₂, c₁ + c₂)

/-- Complete-graph PSNE algorithm (`main.tex:355-358`): checks trivial profiles `0` and `1`
(`2n` queries), then tests `k = 1, …, n - 1` via Proposition 3.2 (`2n` queries each).
Returns `(option_PSNE, total_queries)` with `total_queries ≤ 2n² + 2n`. -/
def completeGraphSolve (n : ℕ) (brLe brGe : Fin n → ℕ → Bool) :
    Option (Fin n → Bool) × ℕ :=
  let players := List.finRange n
  if players.all fun i ↦ brLe i 0 then
    (some fun _ ↦ false, n)
  else if players.all fun i ↦ brGe i (n - 1) then
    (some fun _ ↦ true, 2 * n)
  else
    let ks := (List.range (n - 1)).map (· + 1)
    let (res, c) := completeGraphLoop n brLe brGe ks
    (res, 2 * n + c)

private theorem completeGraphCheckK_steps (n : ℕ) (brLe brGe : Fin n → ℕ → Bool) (k : ℕ) :
    (completeGraphCheckK n brLe brGe k).2 = 2 * n := by
  unfold completeGraphCheckK
  dsimp only
  split_ifs <;> rfl

private theorem completeGraphLoop_steps_le (n : ℕ) (brLe brGe : Fin n → ℕ → Bool) (ks : List ℕ) :
    (completeGraphLoop n brLe brGe ks).2 ≤ ks.length * (2 * n) := by
  induction ks with
  | nil => simp [completeGraphLoop]
  | cons k ks ih =>
    simp only [completeGraphLoop, List.length_cons]
    have hc : (completeGraphCheckK n brLe brGe k).2 = 2 * n :=
      completeGraphCheckK_steps n brLe brGe k
    cases h : (completeGraphCheckK n brLe brGe k).1 with
    | some x =>
      simp only [hc]
      nlinarith
    | none =>
      simp only [hc]
      nlinarith

private theorem completeGraphCheckK_sound_complete {n : ℕ} (G : BNPG (Fin n))
    [DecidableRel G.graph.Adj] (hK : G.graph = ⊤)
    {brLe brGe : Fin n → ℕ → Bool}
    (hLe : ∀ i m, brLe i m = true ↔ G.deltaExternality i m ≤ G.cost i)
    (hGe : ∀ i m, brGe i m = true ↔ G.cost i ≤ G.deltaExternality i m)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (∀ x, (completeGraphCheckK n brLe brGe k).1 = some x →
      G.IsNonTrivialPSNE x ∧ investingCount x = k) ∧
    ((completeGraphCheckK n brLe brGe k).1 = none →
      ¬ ∃ x, G.IsPSNE x ∧ investingCount x = k) := by
  have hNotLe (i : Fin n) (m : ℕ) : (!brLe i m) = true ↔ G.cost i < G.deltaExternality i m := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hLe, not_le]
  have hNotGe (i : Fin n) (m : ℕ) : (!brGe i m) = true ↔ G.deltaExternality i m < G.cost i := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hGe, not_le]
  have hPosList :
      ((List.finRange n).filter fun i ↦ !brLe i k).toFinset = G.alwaysInvestSet k := by
    ext i
    simp [hNotLe, BNPG.mem_alwaysInvestSet]
  have hNegList :
      ((List.finRange n).filter fun i ↦ !brGe i (k - 1)).toFinset = G.neverInvestSet k := by
    ext i
    simp [hNotGe, BNPG.mem_neverInvestSet]
  have hIndList :
      ((List.finRange n).filter fun i ↦ brLe i k && brGe i (k - 1)).toFinset =
        G.indifferentSet k := by
    ext i
    simp [hLe, hGe, BNPG.mem_indifferentSet]
  have hPosNodup : ((List.finRange n).filter fun i ↦ !brLe i k).Nodup :=
    (List.nodup_finRange n).filter _
  have hNegNodup : ((List.finRange n).filter fun i ↦ !brGe i (k - 1)).Nodup :=
    (List.nodup_finRange n).filter _
  have hIndNodup : ((List.finRange n).filter fun i ↦ brLe i k && brGe i (k - 1)).Nodup :=
    (List.nodup_finRange n).filter _
  have hPosLen :
      ((List.finRange n).filter fun i ↦ !brLe i k).length = (G.alwaysInvestSet k).card := by
    rw [← hPosList, List.toFinset_card_of_nodup hPosNodup]
  have hNegLen :
      ((List.finRange n).filter fun i ↦ !brGe i (k - 1)).length = (G.neverInvestSet k).card := by
    rw [← hNegList, List.toFinset_card_of_nodup hNegNodup]
  have hIndLen :
      ((List.finRange n).filter fun i ↦ brLe i k && brGe i (k - 1)).length =
        (G.indifferentSet k).card := by
    rw [← hIndList, List.toFinset_card_of_nodup hIndNodup]
  unfold completeGraphCheckK
  dsimp only
  split_ifs with hgap hcond
  · refine ⟨(fun _ h ↦ False.elim (by simp at h)), fun _ ↦ ?_⟩
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at hgap
    obtain ⟨i, h1, h2⟩ := hgap
    exact G.completeGraph_not_exists_psne_of_gap hK
      ⟨i, (hNotGe i (k - 1)).mp h2, (hNotLe i k).mp h1⟩
  · refine ⟨?_, (fun h ↦ False.elim (by simp at h))⟩
    intro x hx
    injection hx with hx
    subst hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hNoGap : ∀ i : Fin n, ¬ (G.deltaExternality i (k - 1) < G.cost i ∧
        G.cost i < G.deltaExternality i k) := by
      intro i ⟨h1, h2⟩
      apply hgap
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      exact ⟨i, (hNotLe i k).mpr h2, (hNotGe i (k - 1)).mpr h1⟩
    have hdisj : Disjoint (G.alwaysInvestSet k) (G.neverInvestSet k) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact hNoGap i ⟨G.mem_neverInvestSet.mp hi2, G.mem_alwaysInvestSet.mp hi1⟩
    have hindCard :
        (G.indifferentSet k).card =
          n - ((G.alwaysInvestSet k).card + (G.neverInvestSet k).card) := by
      simpa [Fintype.card_fin] using G.card_indifferentSet_of_disjoint hdisj
    set posL := (List.finRange n).filter fun i ↦ !brLe i k
    set indL := (List.finRange n).filter fun i ↦ brLe i k && brGe i (k - 1)
    set chosen := posL ++ indL.take (k - posL.length)
    have hchosenNodup : chosen.Nodup := by
      refine List.nodup_append.mpr ⟨hPosNodup, hIndNodup.take, fun a ha b hb hab ↦ ?_⟩
      subst hab
      have h1 : (!brLe a k) = true := (List.mem_filter.mp ha).2
      have h2 : (brLe a k && brGe a (k - 1)) = true :=
        (List.mem_filter.mp (List.mem_of_mem_take hb)).2
      simp only [Bool.and_eq_true] at h2
      simp [h2.1] at h1
    have hchosenLen : chosen.length = k := by
      rw [List.length_append, List.length_take]
      have htake : min (k - posL.length) indL.length = k - posL.length := by
        apply Nat.min_eq_left
        omega
      rw [htake]
      omega
    have hcnt : investingCount (fun i : Fin n ↦ decide (i ∈ chosen)) = k := by
      have hfilt :
          (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ chosen) = true) = chosen.toFinset := by
        ext i; simp
      rw [investingCount_eq_card, hfilt, List.toFinset_card_of_nodup hchosenNodup, hchosenLen]
    have hpsne : G.IsPSNE (fun i : Fin n ↦ decide (i ∈ chosen)) := by
      refine (G.completeGraph_isPSNE_iff_sets hK hcnt).mpr ⟨?_, ?_⟩
      · intro i hi
        simp only [decide_eq_true_eq, chosen, List.mem_append]
        left
        exact List.mem_filter.mpr
          ⟨List.mem_finRange i, (hNotLe i k).mpr (G.mem_alwaysInvestSet.mp hi)⟩
      · intro i hi
        simp only [decide_eq_false_iff_not, chosen, List.mem_append, not_or]
        refine ⟨fun hp ↦ ?_, fun hind ↦ ?_⟩
        · have h1 := (hNotLe i k).mp (List.mem_filter.mp hp).2
          exact hNoGap i ⟨G.mem_neverInvestSet.mp hi, h1⟩
        · have h2 := (List.mem_filter.mp (List.mem_of_mem_take hind)).2
          simp only [Bool.and_eq_true] at h2
          exact (not_le_of_gt (G.mem_neverInvestSet.mp hi)) ((hGe i (k - 1)).mp h2.2)
    refine ⟨(G.isNonTrivialPSNE_iff_card _).mpr ⟨hpsne, ?_, ?_⟩, hcnt⟩
    · rw [hcnt]; exact hk0
    · rw [hcnt, Fintype.card_fin]; exact hkn
  · refine ⟨(fun _ h ↦ False.elim (by simp at h)), fun _ ↦ ?_⟩
    rintro ⟨x, hx, hxk⟩
    have hNoGap : ∀ i : Fin n, ¬ (G.deltaExternality i (k - 1) < G.cost i ∧
        G.cost i < G.deltaExternality i k) := by
      intro i ⟨h1, h2⟩
      apply hgap
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      exact ⟨i, (hNotLe i k).mpr h2, (hNotGe i (k - 1)).mpr h1⟩
    have hnt : G.IsNonTrivialPSNE x :=
      (G.isNonTrivialPSNE_iff_card x).mpr
        ⟨hx, hxk.symm ▸ hk0, by rw [hxk, Fintype.card_fin]; exact hkn⟩
    have hiff := (G.completeGraph_exists_nonTrivialPSNE_card_iff hK hk0
      (by rw [Fintype.card_fin]; exact hkn) hNoGap).mp ⟨x, hnt, hxk⟩
    apply hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, hPosLen, hNegLen]
    exact ⟨hiff.1, by simpa [Fintype.card_fin] using hiff.2.1⟩

/-- **Complete-graph PSNE algorithm specification (`main.tex:355-358`)**:
given oracle predicates `brLe i m = (Δg_i(m) ≤ c_i)` and `brGe i m = (c_i ≤ Δg_i(m))` for a
heterogeneous BNPG on `K_n`, `completeGraphSolve` returns a PSNE if and only if one exists,
using at most `2n² + 2n` (`O(n²)`) primitive comparisons. -/
theorem completeGraphSolve_spec {n : ℕ} (G : BNPG (Fin n))
    [DecidableRel G.graph.Adj] (hK : G.graph = ⊤)
    {brLe brGe : Fin n → ℕ → Bool}
    (hLe : ∀ i m, brLe i m = true ↔ G.deltaExternality i m ≤ G.cost i)
    (hGe : ∀ i m, brGe i m = true ↔ G.cost i ≤ G.deltaExternality i m) :
    (∀ x, (completeGraphSolve n brLe brGe).1 = some x → G.IsPSNE x) ∧
    ((completeGraphSolve n brLe brGe).1 = none → ¬ ∃ x, G.IsPSNE x) ∧
    (completeGraphSolve n brLe brGe).2 ≤ 2 * n * n + 2 * n := by
  have hLoop : ∀ ks : List ℕ, (∀ k ∈ ks, 0 < k ∧ k < n) →
      (∀ x, (completeGraphLoop n brLe brGe ks).1 = some x → G.IsPSNE x) ∧
      ((completeGraphLoop n brLe brGe ks).1 = none →
        ∀ k ∈ ks, ¬ ∃ x, G.IsPSNE x ∧ investingCount x = k) := by
    intro ks hks
    induction ks with
    | nil => simp [completeGraphLoop]
    | cons k ks ih =>
      have hk := hks k (by simp)
      have hks' : ∀ j ∈ ks, 0 < j ∧ j < n := fun j hj ↦ hks j (by simp [hj])
      have hsc := completeGraphCheckK_sound_complete G hK hLe hGe hk.1 hk.2
      have hih := ih hks'
      simp only [completeGraphLoop]
      cases hck : (completeGraphCheckK n brLe brGe k).1 with
      | some x =>
        refine ⟨fun y hy ↦ ?_, (fun h ↦ False.elim (by simp at h))⟩
        injection hy with hy
        subst hy
        exact (hsc.1 x hck).1.isPSNE
      | none =>
        refine ⟨hih.1, fun hnone j hj ↦ ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hsc.2 hck
        · exact hih.2 hnone j hj'
  unfold completeGraphSolve
  dsimp only
  split_ifs with h0 h1
  · refine ⟨fun x hx ↦ ?_, (fun h ↦ False.elim (by simp at h)), by nlinarith⟩
    injection hx with hx
    subst hx
    rw [G.completeGraph_isPSNE_allFalse_iff hK]
    intro i
    exact (hLe i 0).mp (List.all_eq_true.mp h0 i (List.mem_finRange i))
  · refine ⟨fun x hx ↦ ?_, (fun h ↦ False.elim (by simp at h)), by nlinarith⟩
    injection hx with hx
    subst hx
    rw [G.completeGraph_isPSNE_allTrue_iff hK]
    intro i
    have hi := (hGe i (n - 1)).mp (List.all_eq_true.mp h1 i (List.mem_finRange i))
    simpa [Fintype.card_fin] using hi
  · set ks := (List.range (n - 1)).map (· + 1)
    have hks : ∀ k ∈ ks, 0 < k ∧ k < n := by
      intro k hk
      simp only [ks, List.mem_map, List.mem_range] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      omega
    have hL := hLoop ks hks
    have hsteps := completeGraphLoop_steps_le n brLe brGe ks
    have hkslen : ks.length = n - 1 := by simp [ks]
    refine ⟨hL.1, fun hnone ↦ ?_, ?_⟩
    · rintro ⟨x, hx⟩
      by_cases htriv : IsTrivialProfile x
      · rcases (isTrivialProfile_iff x).mp htriv with hf | ht
        · have hx' : x = fun _ ↦ false := funext hf
          rw [hx', G.completeGraph_isPSNE_allFalse_iff hK] at hx
          apply h0
          rw [List.all_eq_true]
          intro i _
          exact (hLe i 0).mpr (hx i)
        · have hx' : x = fun _ ↦ true := funext ht
          rw [hx', G.completeGraph_isPSNE_allTrue_iff hK] at hx
          apply h1
          rw [List.all_eq_true]
          intro i _
          exact (hGe i (n - 1)).mpr (by simpa [Fintype.card_fin] using hx i)
      · have hcard := (not_isTrivialProfile_iff_card x).mp htriv
        rw [Fintype.card_fin] at hcard
        have hmem : investingCount x ∈ ks := by
          simp only [ks, List.mem_map, List.mem_range]
          exact ⟨investingCount x - 1, by omega, by omega⟩
        exact hL.2 hnone (investingCount x) hmem ⟨x, hx, rfl⟩
    · rw [hkslen] at hsteps
      have hmul : (n - 1) * (2 * n) ≤ 2 * n * n := by
        calc (n - 1) * (2 * n) ≤ n * (2 * n) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
          _ = 2 * n * n := by ring
      omega

end CompleteGraphAlgorithm

/-! ### Non-Degenerate Joint-Hypothesis Witness for Proposition 3.2 -/

/-- Concrete 3-player heterogeneous BNPG on `K₃` witnessing joint satisfiability of all hypotheses
of Proposition 3.2 (`completeGraph_exists_nonTrivialPSNE_card_iff`) for `k = 2`. -/
theorem proposition_completeGraph_nonvacuity :
    ∃ (G : BNPG (Fin 3)) (_ : DecidableRel G.graph.Adj),
      G.graph = ⊤ ∧
      (∀ i : Fin 3, ¬ (G.deltaExternality i (2 - 1) < G.cost i ∧
        G.cost i < G.deltaExternality i 2)) ∧
      (G.alwaysInvestSet 2).card ≤ 2 ∧
      (G.neverInvestSet 2).card ≤ Fintype.card (Fin 3) - 2 ∧
      2 - (G.alwaysInvestSet 2).card ≤ (G.indifferentSet 2).card ∧
      ∃ x : Fin 3 → Bool, G.IsNonTrivialPSNE x ∧ investingCount x = 2 := by
  let extFn : Fin 3 → ℕ → ℝ := fun i m ↦ if i = 1 then (2 * m : ℝ) else (m : ℝ)
  let costFn : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 1
  let G : BNPG (Fin 3) :=
    { graph := ⊤
      externality := extFn
      externality_mono := fun i a b hab ↦ by
        simp only [extFn]
        split_ifs
        · linarith [Nat.cast_le (α := ℝ).mpr hab]
        · exact Nat.cast_le.mpr hab
      cost := costFn }
  have hdelta : ∀ i m, G.deltaExternality i m = if i = 1 then 2 else 1 := by
    intro i m
    rw [BNPG.deltaExternality_eq]
    simp only [G, extFn]
    split_ifs <;> push_cast <;> ring
  have hNoGap : ∀ i : Fin 3, ¬ (G.deltaExternality i (2 - 1) < G.cost i ∧
      G.cost i < G.deltaExternality i 2) := by
    intro i ⟨h1, h2⟩
    rw [hdelta] at h1 h2
    linarith
  let x : Fin 3 → Bool := fun i ↦ decide (i ≠ 2)
  have hcnt : investingCount x = 2 := by
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ x i = true) = {0, 1} := by
      ext i; fin_cases i <;> simp [x]
    rw [investingCount_eq_card, hfilt]
    decide
  have hpsne : G.IsPSNE x := by
    refine (G.completeGraph_isPSNE_iff_sets rfl hcnt).mpr ⟨?_, ?_⟩
    · intro i hi
      rw [BNPG.mem_alwaysInvestSet, hdelta] at hi
      fin_cases i
      · simp [x]
      · simp [x]
      · simp only [G, costFn] at hi; norm_num at hi
    · intro i hi
      rw [BNPG.mem_neverInvestSet, hdelta] at hi
      fin_cases i
      · simp only [G, costFn] at hi; norm_num at hi
      · simp only [G, costFn] at hi; norm_num at hi
      · simp [x]
  have hnt : G.IsNonTrivialPSNE x :=
    (G.isNonTrivialPSNE_iff_card x).mpr ⟨hpsne, by omega, by simp [hcnt]⟩
  have hcond := (G.completeGraph_exists_nonTrivialPSNE_card_iff rfl (by omega)
    (by simp) hNoGap).mp ⟨x, hnt, hcnt⟩
  exact ⟨G, inferInstance, rfl, hNoGap, hcond.1, hcond.2.1, hcond.2.2, ⟨x, hnt, hcnt⟩⟩

end Papers.arxiv_1911_05788
