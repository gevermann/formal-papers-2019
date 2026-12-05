module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanveer Iqbal, Syed Ahtsham Ul Haq Bokhary,
   "Paired domination and 2- distance Paired domination of the flower graph $f_{n\times m}$",
   arXiv:1907.01210 (v1), https://arxiv.org/abs/1907.01210. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_01210.FlowerGraph
public import Papers.arxiv_1907_01210.PairedDomination

import Mathlib.Tactic.Ring

/-!
# Parametric Witness Constructions and Upper Bounds for $f_{n \times m}$

Constructs explicit pairwise vertex-disjoint edge sets and induced-matching $k$-distance paired
dominating finsets in the flower graph $f_{n \times m}$ under standard Lean axioms for all
$n \ge 3$, $k \ge 1$, and $m \ge \max(3, k + 1)$, proving the unified parametric upper bound on
$\gamma_p^k(f_{n \times m})$ (`distPairedDomNum_flowerGraph_le`) together with all specialized
upper bounds for $\gamma_p(f_{n \times m})$ ($k = 1$) and $\gamma_p^2(f_{n \times m})$ ($k = 2$)
across every residue class of $m$ modulo $4$ and $6$.

## Main declarations

- **Parametric upper-bound formula and explicit witnesses**:
  - `Papers.arxiv_1907_01210.distPairedDomBound`,
    `Papers.arxiv_1907_01210.distPairedDomBound_def`
  - `Papers.arxiv_1907_01210.witnessDistPairedEdges`,
    `Papers.arxiv_1907_01210.witnessDistPairedSet`
  - `Papers.arxiv_1907_01210.isDisjointEdgeCover_witnessDistPairedSet`,
    `Papers.arxiv_1907_01210.isDistPairedDominatingSet_witnessDistPairedSet`,
    `Papers.arxiv_1907_01210.card_witnessDistPairedSet`
- **Unified $k$-distance paired domination upper bound**:
  - `Papers.arxiv_1907_01210.distPairedDomNum_flowerGraph_le`,
    `Papers.arxiv_1907_01210.distPairedDomNum_flowerGraph_le_bound`
- **Specialized upper bounds for $k = 1$ ($\gamma_p$) and $k = 2$ ($\gamma_p^2$)**:
  - `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_le_of_mod_four_eq_zero`,
    `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_le_of_mod_four_eq_one_or_two`,
    `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_le_of_mod_four_eq_three`
  - `Papers.arxiv_1907_01210.distPairedDomNum_two_flowerGraph_le_of_mod_six_eq_zero_or_five`,
    `Papers.arxiv_1907_01210.distPairedDomNum_two_flowerGraph_le_of_mod_six_eq_one_or_two`,
    `Papers.arxiv_1907_01210.distPairedDomNum_two_flowerGraph_le_of_mod_six_eq_three`,
    `Papers.arxiv_1907_01210.distPairedDomNum_two_flowerGraph_le_of_mod_six_eq_four`

## Source correspondence

Formalizes the witness constructions and upper-bound inequalities of `arXiv:1907.01210v1`
(`Paired_domination_and_2_paired_domination_of_flower_graph.tex`), Section 2 (Theorem 2.2,
Equations 1, 3, 5, 7; lines 159–320) and Section 3 (Theorem 3.1, Equations 9, 11, 13, 15, 17, 19;
lines 364–682), unified into a single parametric construction handling all $n \ge 3$, $k \ge 1$,
and $m \ge \max(3, k + 1)$ without residue subcases on $n$.

## Implementation notes

The upper-bound values match the theorem statements verbatim; individual witness typos for small
$n$ or $m$ in the prose casework of `arXiv:1907.01210v1` are bypassed by the uniform
stride-and-offset construction proved here.
-/

public section

namespace Papers.arxiv_1907_01210

/-! ### 1. Disjoint-Pair Edge-Cover Combinators and Distance Helpers -/

private def DisjointEndpoints {V ι : Type*} (u w : ι → V) : Prop :=
  ∀ ⦃x y : ι⦄, x ≠ y → u x ≠ u y ∧ u x ≠ w y ∧ w x ≠ u y ∧ w x ≠ w y

private def pairEdgeSet {V ι : Type*} [DecidableEq V] [Fintype ι] (u w : ι → V) :
    Finset (Sym2 V) :=
  Finset.univ.image (fun x ↦ s(u x, w x))

private def pairVertSet {V ι : Type*} [DecidableEq V] [Fintype ι] (u w : ι → V) : Finset V :=
  (pairEdgeSet u w).biUnion Sym2.toFinset

private lemma pairEdge_injective {V ι : Type*} {u w : ι → V} (hdisj : DisjointEndpoints u w) :
    Function.Injective (fun x : ι ↦ s(u x, w x)) := by
  intro x y hxy
  by_contra hne
  have hd := hdisj hne
  rcases Sym2.eq_iff.mp hxy with ⟨h₁, _⟩ | ⟨h₁, _⟩
  · exact hd.1 h₁
  · exact hd.2.1 h₁

private lemma card_pairEdgeSet {V ι : Type*} [DecidableEq V] [Fintype ι] {u w : ι → V}
    (hdisj : DisjointEndpoints u w) : (pairEdgeSet u w).card = Fintype.card ι := by
  rw [pairEdgeSet, Finset.card_image_of_injective _ (pairEdge_injective hdisj), Finset.card_univ]

private lemma isDisjointEdgeCover_pairVertSet {V ι : Type*} [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {u w : ι → V} (hadj : ∀ x : ι, G.Adj (u x) (w x))
    (hdisj : DisjointEndpoints u w) :
    IsDisjointEdgeCover G (pairEdgeSet u w) (pairVertSet u w) := by
  rw [isDisjointEdgeCover_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact G.mem_edgeSet.mpr (hadj x)
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨y, _, rfl⟩
    have hxy : x ≠ y := fun h ↦ hne (h ▸ rfl)
    have hd := hdisj hxy
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
    · exact hd.1 h
    · exact hd.2.1 h
    · exact hd.2.2.1 h
    · exact hd.2.2.2 h
  · ext v
    simp [pairVertSet, Sym2.mem_toFinset]

private lemma card_pairVertSet {V ι : Type*} [DecidableEq V] [Fintype ι] {G : SimpleGraph V}
    {u w : ι → V} (hadj : ∀ x : ι, G.Adj (u x) (w x)) (hdisj : DisjointEndpoints u w) :
    (pairVertSet u w).card = 2 * Fintype.card ι :=
  (isDisjointEdgeCover_pairVertSet hadj hdisj).card_eq_two_mul.trans
    (by rw [card_pairEdgeSet hdisj])

private lemma isDistPairedDominatingSet_pairVertSet {V ι : Type*} [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {k : ℕ} {u w : ι → V} (hadj : ∀ x : ι, G.Adj (u x) (w x))
    (hdisj : DisjointEndpoints u w)
    (hdom : ∀ v : V, ∃ x : ι, G.edist v (u x) ≤ k ∨ G.edist v (w x) ≤ k) :
    IsDistPairedDominatingSet G k (pairVertSet u w : Set V) := by
  refine isDistPairedDominatingSet_of_isDisjointEdgeCover
    (isDisjointEdgeCover_pairVertSet hadj hdisj) fun v ↦ ?_
  obtain ⟨x, hx | hx⟩ := hdom v
  · exact ⟨s(u x, w x), Finset.mem_image_of_mem _ (Finset.mem_univ x),
      u x, Sym2.mem_mk_left _ _, hx⟩
  · exact ⟨s(u x, w x), Finset.mem_image_of_mem _ (Finset.mem_univ x),
      w x, Sym2.mem_mk_right _ _, hx⟩

private lemma disjointEndpoints_sum {V ι₁ ι₂ : Type*} {u₁ w₁ : ι₁ → V} {u₂ w₂ : ι₂ → V}
    (h₁ : DisjointEndpoints u₁ w₁) (h₂ : DisjointEndpoints u₂ w₂)
    (hcross : ∀ (x : ι₁) (y : ι₂), u₁ x ≠ u₂ y ∧ u₁ x ≠ w₂ y ∧ w₁ x ≠ u₂ y ∧ w₁ x ≠ w₂ y) :
    DisjointEndpoints (Sum.elim u₁ u₂) (Sum.elim w₁ w₂) := by
  rintro (x | y) (x' | y') hne
  · exact h₁ (fun h ↦ hne (congrArg Sum.inl h))
  · exact hcross x y'
  · obtain ⟨h1, h2, h3, h4⟩ := hcross x' y
    exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
  · exact h₂ (fun h ↦ hne (congrArg Sum.inr h))

private lemma edist_petal_le_of_bounds {n m k : ℕ} (i : Fin n) (p q : Fin (m - 2))
    (h₁ : q.val ≤ p.val + k) (h₂ : p.val ≤ q.val + k) :
    (flowerGraph n m).edist (.petal i p) (.petal i q) ≤ k := by
  have habs : Int.natAbs ((p.val : ℤ) - q.val) ≤ k := by omega
  exact (edist_petal_petal_le i p q).trans (Nat.cast_le.mpr habs)

private lemma edist_petal_pair_le {n m k : ℕ} (i : Fin n) (p j₁ j₂ : Fin (m - 2))
    (hj : j₂.val = j₁.val + 1) (hlo : j₁.val ≤ p.val + k) (hhi : p.val ≤ j₂.val + k) :
    (flowerGraph n m).edist (.petal i p) (.petal i j₁) ≤ k ∨
      (flowerGraph n m).edist (.petal i p) (.petal i j₂) ≤ k := by
  by_cases hp : p.val ≤ j₁.val
  · exact Or.inl (edist_petal_le_of_bounds i p j₁ hlo (by omega))
  · exact Or.inr (edist_petal_le_of_bounds i p j₂ (by omega) hhi)

private lemma edist_petal_center_le_left {n m k : ℕ} (hn : 3 ≤ n) (i u : Fin n)
    (p : Fin (m - 2)) (h : (p.val + 1) + cycleDist i u ≤ k) :
    (flowerGraph n m).edist (.petal i p) (.center u) ≤ k := by
  calc (flowerGraph n m).edist (.petal i p) (.center u)
      ≤ (flowerGraph n m).edist (.petal i p) (.center i) +
          (flowerGraph n m).edist (.center i) (.center u) := SimpleGraph.edist_triangle
    _ ≤ ((p.val + 1 : ℕ) : ℕ∞) + (cycleDist i u : ℕ∞) := by
        rw [SimpleGraph.edist_comm, edist_center_center_eq hn]
        exact add_le_add (by simpa [Nat.cast_add] using edist_center_petal_le_left i p) le_rfl
    _ = (((p.val + 1) + cycleDist i u : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ k := Nat.cast_le.mpr h

private lemma edist_petal_center_le_right {n m k : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (i u : Fin n)
    (p : Fin (m - 2)) (h : (m - 2 - p.val) + cycleDist (nextCenter i) u ≤ k) :
    (flowerGraph n m).edist (.petal i p) (.center u) ≤ k := by
  calc (flowerGraph n m).edist (.petal i p) (.center u)
      ≤ (flowerGraph n m).edist (.petal i p) (.center (nextCenter i)) +
          (flowerGraph n m).edist (.center (nextCenter i)) (.center u) :=
        SimpleGraph.edist_triangle
    _ ≤ ((m - 2 - p.val : ℕ) : ℕ∞) + (cycleDist (nextCenter i) u : ℕ∞) := by
        rw [SimpleGraph.edist_comm, edist_center_center_eq hn]
        exact add_le_add (by exact_mod_cast edist_center_petal_le_right hm i p) le_rfl
    _ = (((m - 2 - p.val) + cycleDist (nextCenter i) u : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ k := Nat.cast_le.mpr h

private lemma div_lt_of_lt_mul {x M b : ℕ} (h : x < M * b) : x / M < b := by
  by_contra hge
  have hdiv := Nat.div_add_mod x M
  have hmul : M * b ≤ M * (x / M) := Nat.mul_le_mul_left M (by omega)
  omega

/-! ### 2. Regime 1: `m % (2 * (k + 1)) = 1` -/

private lemma regimeOne_idx_lt {m k : ℕ} (hk : 1 ≤ k) (hr : m % (2 * (k + 1)) = 1)
    (j : Fin (m / (2 * (k + 1)))) : 2 * (k + 1) * j.val + k < m - 2 := by
  have hdiv := Nat.div_add_mod m (2 * (k + 1))
  have hmul : 2 * (k + 1) * (j.val + 1) ≤ 2 * (k + 1) * (m / (2 * (k + 1))) :=
    Nat.mul_le_mul_left _ j.isLt
  have hexp : 2 * (k + 1) * (j.val + 1) = 2 * (k + 1) * j.val + 2 * k + 2 := by ring
  omega

private def regimeOneU (n m k : ℕ) (hk : 1 ≤ k) (hr : m % (2 * (k + 1)) = 1)
    (x : Fin n × Fin (m / (2 * (k + 1)))) : FlowerVert n m :=
  have hlt := regimeOne_idx_lt hk hr x.2
  .petal x.1 ⟨2 * (k + 1) * x.2.val + (k - 1), by omega⟩

private def regimeOneW (n m k : ℕ) (hk : 1 ≤ k) (hr : m % (2 * (k + 1)) = 1)
    (x : Fin n × Fin (m / (2 * (k + 1)))) : FlowerVert n m :=
  .petal x.1 ⟨2 * (k + 1) * x.2.val + k, regimeOne_idx_lt hk hr x.2⟩

private lemma regimeOne_adj {n m k : ℕ} (hk : 1 ≤ k) (hr : m % (2 * (k + 1)) = 1)
    (x : Fin n × Fin (m / (2 * (k + 1)))) :
    (flowerGraph n m).Adj (regimeOneU n m k hk hr x) (regimeOneW n m k hk hr x) := by
  rw [regimeOneU, regimeOneW, adj_petal_petal_iff]
  exact ⟨rfl, Or.inl (by dsimp; omega)⟩

private lemma regimeOne_disjoint {n m k : ℕ} (hk : 1 ≤ k) (hr : m % (2 * (k + 1)) = 1) :
    DisjointEndpoints (regimeOneU n m k hk hr) (regimeOneW n m k hk hr) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  dsimp [regimeOneU, regimeOneW]
  by_cases hi : i₁ = i₂
  · subst hi
    have hjne : j₁.val ≠ j₂.val := fun h ↦ hne (Prod.ext rfl (Fin.ext h))
    have hsep : ∀ a b : ℕ, a < b → 2 * (k + 1) * a + k < 2 * (k + 1) * b + (k - 1) := by
      intro a b hlt
      have hle : 2 * (k + 1) * (a + 1) ≤ 2 * (k + 1) * b := Nat.mul_le_mul_left _ hlt
      have hexp : 2 * (k + 1) * (a + 1) = 2 * (k + 1) * a + 2 * k + 2 := by ring
      omega
    rcases Nat.lt_or_gt_of_ne hjne with hlt | hgt
    · have := hsep j₁.val j₂.val hlt
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [FlowerVert.petal.injEq, Fin.ext_iff, true_and] <;>
        omega
    · have := hsep j₂.val j₁.val hgt
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [FlowerVert.petal.injEq, Fin.ext_iff, true_and] <;>
        omega
  · simp [hi]

private lemma regimeOne_dom {n m k : ℕ} (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m)
    (hr : m % (2 * (k + 1)) = 1) (v : FlowerVert n m) :
    ∃ x : Fin n × Fin (m / (2 * (k + 1))),
      (flowerGraph n m).edist v (regimeOneU n m k hk hr x) ≤ k ∨
        (flowerGraph n m).edist v (regimeOneW n m k hk hr x) ≤ k := by
  have hdiv : 2 * (k + 1) * (m / (2 * (k + 1))) + 1 = m := by
    have := Nat.div_add_mod m (2 * (k + 1)); omega
  have hm3 : 3 ≤ m := le_trans (le_max_left 3 (k + 1)) hm
  have ht_pos : 0 < m / (2 * (k + 1)) := by
    rcases Nat.eq_zero_or_pos (m / (2 * (k + 1))) with ht0 | hpos
    · rw [ht0, Nat.mul_zero] at hdiv; omega
    · exact hpos
  cases v with
  | center i =>
    refine ⟨(i, ⟨0, ht_pos⟩), Or.inl ((edist_center_petal_le_left i _).trans ?_)⟩
    have hj₀ : (⟨2 * (k + 1) * 0 + (k - 1),
        by have := regimeOne_idx_lt hk hr ⟨0, ht_pos⟩; omega⟩ : Fin (m - 2)).val + 1 ≤ k := by
      dsimp; omega
    exact_mod_cast hj₀
  | petal i p =>
    have hp_lt : p.val < 2 * (k + 1) * (m / (2 * (k + 1))) - 1 := by have := p.isLt; omega
    let q := p.val / (2 * (k + 1))
    let rem := p.val % (2 * (k + 1))
    have hq_div : 2 * (k + 1) * q + rem = p.val := Nat.div_add_mod p.val (2 * (k + 1))
    have hrem_lt : rem < 2 * k + 2 := by
      have := Nat.mod_lt p.val (show 0 < 2 * (k + 1) by omega); dsimp [rem]; omega
    have hq_lt : q < m / (2 * (k + 1)) := div_lt_of_lt_mul (by omega)
    by_cases hrem : rem ≤ 2 * k
    · refine ⟨(i, ⟨q, hq_lt⟩), ?_⟩
      dsimp [regimeOneU, regimeOneW]
      exact edist_petal_pair_le i p _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    · have hrem_eq : rem = 2 * k + 1 := by omega
      have hq1_lt : q + 1 < m / (2 * (k + 1)) := by
        by_contra hge
        have hqe : q + 1 = m / (2 * (k + 1)) := by omega
        have hmul : 2 * (k + 1) * (q + 1) = 2 * (k + 1) * q + 2 * k + 2 := by ring
        rw [hqe] at hmul; omega
      refine ⟨(i, ⟨q + 1, hq1_lt⟩), ?_⟩
      dsimp [regimeOneU, regimeOneW]
      have hstep : 2 * (k + 1) * (q + 1) = 2 * (k + 1) * q + 2 * k + 2 := by ring
      exact edist_petal_pair_le i p _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

private def regimeOneEdges (n m k : ℕ) (hk : 1 ≤ k) (hr : m % (2 * (k + 1)) = 1) :
    Finset (Sym2 (FlowerVert n m)) :=
  pairEdgeSet (regimeOneU n m k hk hr) (regimeOneW n m k hk hr)

/-! ### 3. Regime 2: `m % (2 * (k + 1)) = 0` -/

private lemma regimeZero_pos_t {m k : ℕ} (hm : max 3 (k + 1) ≤ m) (hr : m % (2 * (k + 1)) = 0) :
    1 ≤ m / (2 * (k + 1)) := by
  have hdiv := Nat.div_add_mod m (2 * (k + 1))
  have hm3 : 3 ≤ m := le_trans (le_max_left 3 (k + 1)) hm
  rcases Nat.eq_zero_or_pos (m / (2 * (k + 1))) with ht0 | hpos
  · rw [ht0, Nat.mul_zero, hr] at hdiv; omega
  · exact hpos

private lemma regimeZero_two_le_petal {m k : ℕ} (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m)
    (hr : m % (2 * (k + 1)) = 0) : 2 * k ≤ m - 2 := by
  have ht := regimeZero_pos_t hm hr
  have hdiv := Nat.div_add_mod m (2 * (k + 1))
  have hmul : 2 * (k + 1) * 1 ≤ 2 * (k + 1) * (m / (2 * (k + 1))) := Nat.mul_le_mul_left _ ht
  omega

private def regimeZeroCenterU (n m : ℕ) (hn : 3 ≤ n) (l : Fin ((n + 1) / 2)) : FlowerVert n m :=
  if h : 2 * l.val + 1 < n then .center ⟨2 * l.val, by omega⟩ else .center ⟨n - 1, by omega⟩

private def regimeZeroCenterW (n m k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m)
    (hr : m % (2 * (k + 1)) = 0) (l : Fin ((n + 1) / 2)) : FlowerVert n m :=
  if h : 2 * l.val + 1 < n then .center ⟨2 * l.val + 1, h⟩
  else .petal ⟨n - 1, by omega⟩ ⟨0, by have := regimeZero_two_le_petal hk hm hr; omega⟩

private lemma regimeZeroCenter_adj {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hm : max 3 (k + 1) ≤ m) (hr : m % (2 * (k + 1)) = 0) (l : Fin ((n + 1) / 2)) :
    (flowerGraph n m).Adj (regimeZeroCenterU n m hn l)
      (regimeZeroCenterW n m k hn hk hm hr l) := by
  dsimp [regimeZeroCenterU, regimeZeroCenterW]
  split_ifs with h
  · rw [adj_center_center_iff_of_two_le (by omega)]
    exact Or.inl (Fin.ext (by rw [val_nextCenter]; simp [h]))
  · exact adj_center_petal_iff.mpr (Or.inl ⟨rfl, rfl⟩)

private lemma regimeZeroCenter_disjoint {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hm : max 3 (k + 1) ≤ m) (hr : m % (2 * (k + 1)) = 0) :
    DisjointEndpoints (regimeZeroCenterU n m hn) (regimeZeroCenterW n m k hn hk hm hr) := by
  intro l₁ l₂ hne
  have hl₁ := l₁.isLt; have hl₂ := l₂.isLt
  have hval_ne : l₁.val ≠ l₂.val := fun h ↦ hne (Fin.ext h)
  dsimp [regimeZeroCenterU, regimeZeroCenterW]
  split_ifs with h₁ h₂
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [FlowerVert.center.injEq, Fin.ext_iff] <;> omega
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  · exfalso; omega

private lemma regimeZeroPetal_idx_lt {m k : ℕ} (hk : 1 ≤ k) (hr : m % (2 * (k + 1)) = 0)
    (j : Fin (m / (2 * (k + 1)) - 1)) : 2 * (k + 1) * j.val + 2 * k + 2 < m - 2 := by
  have hdiv := Nat.div_add_mod m (2 * (k + 1))
  have hj : j.val + 2 ≤ m / (2 * (k + 1)) := by have := j.isLt; omega
  have hmul : 2 * (k + 1) * (j.val + 2) ≤ 2 * (k + 1) * (m / (2 * (k + 1))) :=
    Nat.mul_le_mul_left _ hj
  have hexp : 2 * (k + 1) * (j.val + 2) = 2 * (k + 1) * j.val + 4 * k + 4 := by ring
  omega

private def regimeZeroPetalStart (n k : ℕ) (i : Fin n) (j : ℕ) : ℕ :=
  if i.val < 2 * (n / 2) then 2 * (k + 1) * j + 2 * k else 2 * (k + 1) * j + 2 * k + 1

private def regimeZeroPetalU (n m k : ℕ) (hk : 1 ≤ k) (hr : m % (2 * (k + 1)) = 0)
    (x : Fin n × Fin (m / (2 * (k + 1)) - 1)) : FlowerVert n m :=
  have hlt := regimeZeroPetal_idx_lt hk hr x.2
  .petal x.1 ⟨regimeZeroPetalStart n k x.1 x.2.val,
    by dsimp [regimeZeroPetalStart]; split_ifs <;> omega⟩

private def regimeZeroPetalW (n m k : ℕ) (hk : 1 ≤ k) (hr : m % (2 * (k + 1)) = 0)
    (x : Fin n × Fin (m / (2 * (k + 1)) - 1)) : FlowerVert n m :=
  have hlt := regimeZeroPetal_idx_lt hk hr x.2
  .petal x.1 ⟨regimeZeroPetalStart n k x.1 x.2.val + 1,
    by dsimp [regimeZeroPetalStart]; split_ifs <;> omega⟩

private lemma regimeZeroPetal_adj {n m k : ℕ} (hk : 1 ≤ k) (hr : m % (2 * (k + 1)) = 0)
    (x : Fin n × Fin (m / (2 * (k + 1)) - 1)) :
    (flowerGraph n m).Adj (regimeZeroPetalU n m k hk hr x) (regimeZeroPetalW n m k hk hr x) := by
  rw [regimeZeroPetalU, regimeZeroPetalW, adj_petal_petal_iff]
  exact ⟨rfl, Or.inl rfl⟩

private lemma regimeZeroPetal_disjoint {n m k : ℕ} (hk : 1 ≤ k) (hr : m % (2 * (k + 1)) = 0) :
    DisjointEndpoints (regimeZeroPetalU n m k hk hr) (regimeZeroPetalW n m k hk hr) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  dsimp [regimeZeroPetalU, regimeZeroPetalW]
  by_cases hi : i₁ = i₂
  · subst hi
    have hjne : j₁.val ≠ j₂.val := fun h ↦ hne (Prod.ext rfl (Fin.ext h))
    have hsep : ∀ a b : ℕ, a < b →
        regimeZeroPetalStart n k i₁ a + 1 < regimeZeroPetalStart n k i₁ b := by
      intro a b hlt
      have hmul : 2 * (k + 1) * (a + 1) ≤ 2 * (k + 1) * b := Nat.mul_le_mul_left _ hlt
      have hexp : 2 * (k + 1) * (a + 1) = 2 * (k + 1) * a + 2 * k + 2 := by ring
      dsimp [regimeZeroPetalStart]; split_ifs <;> omega
    rcases Nat.lt_or_gt_of_ne hjne with hlt | hgt
    · have := hsep j₁.val j₂.val hlt
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [FlowerVert.petal.injEq, Fin.ext_iff, true_and] <;>
        omega
    · have := hsep j₂.val j₁.val hgt
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [FlowerVert.petal.injEq, Fin.ext_iff, true_and] <;>
        omega
  · simp [hi]

private lemma regimeZero_cross {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m)
    (hr : m % (2 * (k + 1)) = 0) (l : Fin ((n + 1) / 2))
    (x : Fin n × Fin (m / (2 * (k + 1)) - 1)) :
    let u₁ := regimeZeroCenterU n m hn l
    let w₁ := regimeZeroCenterW n m k hn hk hm hr l
    let u₂ := regimeZeroPetalU n m k hk hr x
    let w₂ := regimeZeroPetalW n m k hk hr x
    u₁ ≠ u₂ ∧ u₁ ≠ w₂ ∧ w₁ ≠ u₂ ∧ w₁ ≠ w₂ := by
  have hpos : 0 < regimeZeroPetalStart n k x.1 x.2.val := by
    dsimp [regimeZeroPetalStart]; split_ifs <;> omega
  dsimp [regimeZeroCenterU, regimeZeroCenterW, regimeZeroPetalU, regimeZeroPetalW]
  split_ifs
  · simp
  · refine ⟨by simp, by simp, ?_, ?_⟩ <;>
      simp only [FlowerVert.petal.injEq, Fin.ext_iff, not_and] <;> omega

private lemma regimeZero_center_covered {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hm : max 3 (k + 1) ≤ m) (hr : m % (2 * (k + 1)) = 0) (a : Fin n) :
    ∃ l : Fin ((n + 1) / 2),
      regimeZeroCenterU n m hn l = .center a ∨
        regimeZeroCenterW n m k hn hk hm hr l = .center a := by
  have ha := a.isLt
  by_cases hlt : a.val < 2 * (n / 2)
  · let l : Fin ((n + 1) / 2) := ⟨a.val / 2, by omega⟩
    have hl : 2 * l.val + 1 < n := by dsimp [l]; omega
    refine ⟨l, ?_⟩
    dsimp [regimeZeroCenterU, regimeZeroCenterW]; simp only [hl, ↓reduceDIte]
    by_cases hmod : a.val % 2 = 0
    · exact Or.inl (congrArg FlowerVert.center (Fin.ext (by dsimp [l]; omega)))
    · exact Or.inr (congrArg FlowerVert.center (Fin.ext (by dsimp [l]; omega)))
  · let l : Fin ((n + 1) / 2) := ⟨n / 2, by omega⟩
    have hl : ¬ (2 * l.val + 1 < n) := by dsimp [l]; omega
    refine ⟨l, Or.inl ?_⟩
    dsimp [regimeZeroCenterU]; simp only [hl, ↓reduceDIte]
    exact congrArg FlowerVert.center (Fin.ext (by dsimp; omega))

private lemma regimeZero_dom {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m)
    (hr : m % (2 * (k + 1)) = 0) (v : FlowerVert n m) :
    let ι := Fin ((n + 1) / 2) ⊕ (Fin n × Fin (m / (2 * (k + 1)) - 1))
    let u := Sum.elim (regimeZeroCenterU n m hn) (regimeZeroPetalU n m k hk hr)
    let w := Sum.elim (regimeZeroCenterW n m k hn hk hm hr) (regimeZeroPetalW n m k hk hr)
    ∃ x : ι, (flowerGraph n m).edist v (u x) ≤ k ∨ (flowerGraph n m).edist v (w x) ≤ k := by
  intro ι u w
  have hm3 : 3 ≤ m := le_trans (le_max_left 3 (k + 1)) hm
  have hdiv : 2 * (k + 1) * (m / (2 * (k + 1))) = m := by
    have := Nat.div_add_mod m (2 * (k + 1)); omega
  have ht_pos : 1 ≤ m / (2 * (k + 1)) := regimeZero_pos_t hm hr
  have hcenter : ∀ a : Fin n, ∃ l : Fin ((n + 1) / 2),
      u (.inl l) = .center a ∨ w (.inl l) = .center a := regimeZero_center_covered hn hk hm hr
  cases v with
  | center a =>
    obtain ⟨l, hl | hl⟩ := hcenter a
    · exact ⟨.inl l, Or.inl (by rw [hl]; simp)⟩
    · exact ⟨.inl l, Or.inr (by rw [hl]; simp)⟩
  | petal i p =>
    have hp_lt : p.val < m - 2 := p.isLt
    by_cases hright : 2 * (k + 1) * (m / (2 * (k + 1)) - 1) + k ≤ p.val
    · have hdist : m - 2 - p.val ≤ k := by
        have hmul : 2 * (k + 1) * ((m / (2 * (k + 1)) - 1) + 1) =
            2 * (k + 1) * (m / (2 * (k + 1))) := congrArg (2 * (k + 1) * ·) (by omega)
        have hexp : 2 * (k + 1) * ((m / (2 * (k + 1)) - 1) + 1) =
            2 * (k + 1) * (m / (2 * (k + 1)) - 1) + 2 * k + 2 := by ring
        omega
      have hed := edist_petal_center_le_right (k := k) hn hm3 i (nextCenter i) p
        (by rw [cycleDist_self]; omega)
      obtain ⟨l, hl | hl⟩ := hcenter (nextCenter i)
      · exact ⟨.inl l, Or.inl (hl ▸ hed)⟩
      · exact ⟨.inl l, Or.inr (hl ▸ hed)⟩
    · by_cases hi : i.val < 2 * (n / 2)
      · by_cases hleft : p.val < k
        · have hed := edist_petal_center_le_left (k := k) hn i i p
            (by rw [cycleDist_self]; omega)
          obtain ⟨l, hl | hl⟩ := hcenter i
          · exact ⟨.inl l, Or.inl (hl ▸ hed)⟩
          · exact ⟨.inl l, Or.inr (hl ▸ hed)⟩
        · let q := (p.val - k) / (2 * (k + 1))
          let rem := (p.val - k) % (2 * (k + 1))
          have hq_div : 2 * (k + 1) * q + rem = p.val - k :=
            Nat.div_add_mod (p.val - k) (2 * (k + 1))
          have hrem_lt : rem < 2 * k + 2 := by
            have := Nat.mod_lt (p.val - k) (show 0 < 2 * (k + 1) by omega); dsimp [rem]; omega
          have hq_lt : q < m / (2 * (k + 1)) - 1 := div_lt_of_lt_mul (by omega)
          refine ⟨.inr (i, ⟨q, hq_lt⟩), ?_⟩
          dsimp [u, w, regimeZeroPetalU, regimeZeroPetalW]
          have hst : regimeZeroPetalStart n k i q = 2 * (k + 1) * q + 2 * k := by
            dsimp [regimeZeroPetalStart]; simp [hi]
          exact edist_petal_pair_le i p _ _ rfl (by dsimp; omega) (by dsimp; omega)
      · by_cases hleft : p.val ≤ k
        · let l : Fin ((n + 1) / 2) := ⟨n / 2, by omega⟩
          have hl : ¬ (2 * l.val + 1 < n) := by dsimp [l]; omega
          have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          refine ⟨.inl l, Or.inr ?_⟩
          dsimp [w, regimeZeroCenterW]; simp only [hl, ↓reduceDIte]; rw [hi_eq]
          exact edist_petal_le_of_bounds _ _ _ (by dsimp; omega) (by dsimp; omega)
        · let q := (p.val - (k + 1)) / (2 * (k + 1))
          let rem := (p.val - (k + 1)) % (2 * (k + 1))
          have hq_div : 2 * (k + 1) * q + rem = p.val - (k + 1) :=
            Nat.div_add_mod (p.val - (k + 1)) (2 * (k + 1))
          have hrem_lt : rem < 2 * k + 2 := by
            have := Nat.mod_lt (p.val - (k + 1)) (show 0 < 2 * (k + 1) by omega); dsimp [rem]; omega
          have hq_lt : q < m / (2 * (k + 1)) - 1 := div_lt_of_lt_mul (by omega)
          refine ⟨.inr (i, ⟨q, hq_lt⟩), ?_⟩
          dsimp [u, w, regimeZeroPetalU, regimeZeroPetalW]
          have hst : regimeZeroPetalStart n k i q = 2 * (k + 1) * q + 2 * k + 1 := by
            dsimp [regimeZeroPetalStart]; simp [hi]
          exact edist_petal_pair_le i p _ _ rfl (by dsimp; omega) (by dsimp; omega)

private def regimeZeroEdges (n m k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m)
    (hr : m % (2 * (k + 1)) = 0) : Finset (Sym2 (FlowerVert n m)) :=
  pairEdgeSet (Sum.elim (regimeZeroCenterU n m hn) (regimeZeroPetalU n m k hk hr))
    (Sum.elim (regimeZeroCenterW n m k hn hk hm hr) (regimeZeroPetalW n m k hk hr))

/-! ### 4. Regime 3: `2 ≤ m % (2 * (k + 1))` (Cyclic Stride & Offset Matching) -/

private lemma cycleDist_le_sub_of_le {n : ℕ} {a b : Fin n} (h : a.val ≤ b.val) :
    cycleDist a b ≤ b.val - a.val := by
  rw [cycleDist_def]; exact (Nat.min_le_left _ _).trans (by simp [h])

private lemma cycleDist_le_sub_of_ge {n : ℕ} {a b : Fin n} (h : b.val ≤ a.val) :
    cycleDist a b ≤ a.val - b.val := by
  rw [cycleDist_comm]; exact cycleDist_le_sub_of_le h

private lemma cycleDist_zero_le_sub {n : ℕ} (a z : Fin n) (hz : z.val = 0) :
    cycleDist a z ≤ n - a.val := by
  rw [cycleDist_def]; refine (Nat.min_le_left _ _).trans ?_; split_ifs with h <;> omega

private lemma cycleDist_nextCenter_zero_le {n : ℕ} (i z : Fin n) (hz : z.val = 0) :
    cycleDist (nextCenter i) z ≤ n - (i.val + 1) := by
  by_cases h : i.val + 1 < n
  · have hval : (nextCenter i).val = i.val + 1 := by rw [val_nextCenter]; simp [h]
    exact (cycleDist_zero_le_sub (nextCenter i) z hz).trans (by omega)
  · have heq : nextCenter i = z := Fin.ext (by rw [val_nextCenter, hz]; simp [h])
    rw [heq, cycleDist_self]; omega

private lemma stride_div_bounds {n s : ℕ} (hn : 3 ≤ n) (hs : 3 ≤ s) :
    1 ≤ (n + s - 1) / s ∧ n ≤ s * ((n + s - 1) / s) ∧ s * ((n + s - 1) / s - 1) ≤ n - 1 := by
  have hdiv := Nat.div_add_mod (n + s - 1) s
  have hmod : (n + s - 1) % s < s := Nat.mod_lt _ (by omega)
  have hqc_pos : 1 ≤ (n + s - 1) / s := by
    rcases Nat.eq_zero_or_pos ((n + s - 1) / s) with hqc0 | hpos
    · rw [hqc0, Nat.mul_zero, Nat.zero_add] at hdiv; omega
    · exact hpos
  have hmul : s * ((n + s - 1) / s - 1) + s = s * ((n + s - 1) / s) := by
    have : s * (((n + s - 1) / s - 1) + 1) = s * ((n + s - 1) / s) :=
      congrArg (s * ·) (by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  exact ⟨hqc_pos, by omega, by omega⟩

private def strideAnchor (n s : ℕ) (hn : 3 ≤ n) (l : Fin ((n + s - 1) / s)) : Fin n :=
  ⟨min (s * l.val) (n - 2), by omega⟩

private lemma val_nextCenter_strideAnchor {n s : ℕ} (hn : 3 ≤ n) (l : Fin ((n + s - 1) / s)) :
    (nextCenter (strideAnchor n s hn l)).val = (strideAnchor n s hn l).val + 1 := by
  rw [val_nextCenter]
  have : (strideAnchor n s hn l).val + 1 < n := by dsimp [strideAnchor]; omega
  simp [this]

private lemma strideAnchor_step_props {n s : ℕ} (hn : 3 ≤ n) (hs : 3 ≤ s)
    {l₁ l₂ : Fin ((n + s - 1) / s)} (hlt : l₁.val < l₂.val) :
    (strideAnchor n s hn l₁).val = s * l₁.val ∧
      (strideAnchor n s hn l₁).val + 1 < (strideAnchor n s hn l₂).val := by
  obtain ⟨_, _, hup⟩ := stride_div_bounds hn hs
  have hl₁_le : l₁.val + 1 ≤ (n + s - 1) / s - 1 := by have := l₂.isLt; omega
  have hmul₁ : s * (l₁.val + 1) ≤ s * ((n + s - 1) / s - 1) := Nat.mul_le_mul_left s hl₁_le
  have hexp₁ : s * (l₁.val + 1) = s * l₁.val + s := by rw [Nat.mul_add, Nat.mul_one]
  have hmul₂ : s * (l₁.val + 1) ≤ s * l₂.val := Nat.mul_le_mul_left s hlt
  dsimp [strideAnchor]; exact ⟨by omega, by omega⟩

private lemma strideAnchor_consec_gap {n s : ℕ} (hn : 3 ≤ n) (hs : 3 ≤ s)
    (l : Fin ((n + s - 1) / s)) (hnext : l.val + 1 < (n + s - 1) / s) :
    let l' : Fin ((n + s - 1) / s) := ⟨l.val + 1, hnext⟩
    (strideAnchor n s hn l').val - ((strideAnchor n s hn l).val + 1) ≤ s - 1 := by
  intro l'
  obtain ⟨hval, _⟩ := strideAnchor_step_props hn hs (l₁ := l) (l₂ := l') (by dsimp [l']; omega)
  have hle : (strideAnchor n s hn l').val ≤ s * (l.val + 1) := by
    dsimp [strideAnchor, l']; exact Nat.min_le_left _ _
  have hexp : s * (l.val + 1) = s * l.val + s := by rw [Nat.mul_add, Nat.mul_one]
  omega

private lemma strideAnchor_wrap_gap {n s : ℕ} (hn : 3 ≤ n) (hs : 3 ≤ s)
    (l : Fin ((n + s - 1) / s)) (hlast : ¬ (l.val + 1 < (n + s - 1) / s)) :
    n - ((strideAnchor n s hn l).val + 1) ≤ s - 1 := by
  obtain ⟨hqc, hlo, _⟩ := stride_div_bounds hn hs
  have hl_eq : l.val = (n + s - 1) / s - 1 := by have := l.isLt; omega
  have hmul : s * l.val + s = s * ((n + s - 1) / s) := by
    have : s * (l.val + 1) = s * ((n + s - 1) / s) := congrArg (s * ·) (by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  dsimp [strideAnchor]; omega

private def strideCenterU (n m s : ℕ) (hn : 3 ≤ n) (l : Fin ((n + s - 1) / s)) :
    FlowerVert n m := .center (strideAnchor n s hn l)

private def strideCenterW (n m s : ℕ) (hn : 3 ≤ n) (l : Fin ((n + s - 1) / s)) :
    FlowerVert n m := .center (nextCenter (strideAnchor n s hn l))

private lemma strideCenter_adj {n m s : ℕ} (hn : 3 ≤ n) (l : Fin ((n + s - 1) / s)) :
    (flowerGraph n m).Adj (strideCenterU n m s hn l) (strideCenterW n m s hn l) := by
  rw [strideCenterU, strideCenterW, adj_center_center_iff_of_two_le (by omega)]; exact Or.inl rfl

private lemma strideCenter_disjoint {n m s : ℕ} (hn : 3 ≤ n) (hs : 3 ≤ s) :
    DisjointEndpoints (strideCenterU n m s hn) (strideCenterW n m s hn) := by
  intro l₁ l₂ hne
  have hval_ne : l₁.val ≠ l₂.val := fun h ↦ hne (Fin.ext h)
  dsimp [strideCenterU, strideCenterW]
  have hv₁ := val_nextCenter_strideAnchor hn l₁; have hv₂ := val_nextCenter_strideAnchor hn l₂
  rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
  · obtain ⟨_, hstep⟩ := strideAnchor_step_props hn hs hlt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [FlowerVert.center.injEq, Fin.ext_iff] <;> omega
  · obtain ⟨_, hstep⟩ := strideAnchor_step_props hn hs hgt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [FlowerVert.center.injEq, Fin.ext_iff] <;> omega

private def strideSelVerts (n s : ℕ) (hn : 3 ≤ n) : Finset (Fin n) :=
  Finset.univ.biUnion fun l : Fin ((n + s - 1) / s) ↦
    {strideAnchor n s hn l, nextCenter (strideAnchor n s hn l)}

private lemma strideSelVerts_nonempty {n s : ℕ} (hn : 3 ≤ n) (hs : 3 ≤ s) :
    (strideSelVerts n s hn).Nonempty := by
  let l₀ : Fin ((n + s - 1) / s) := ⟨0, (stride_div_bounds hn hs).1⟩
  exact ⟨strideAnchor n s hn l₀, Finset.mem_biUnion.mpr ⟨l₀, Finset.mem_univ _, by simp⟩⟩

private def centerDistSel {n s : ℕ} (hn : 3 ≤ n) (hs : 3 ≤ s) (i : Fin n) : ℕ :=
  (strideSelVerts n s hn).inf' (strideSelVerts_nonempty hn hs) (cycleDist i)

private lemma centerDistSel_le_of_mem {n s : ℕ} (hn : 3 ≤ n) (hs : 3 ≤ s) (i : Fin n)
    {u : Fin n} (hu : u ∈ strideSelVerts n s hn) : centerDistSel hn hs i ≤ cycleDist i u :=
  Finset.inf'_le _ hu

private lemma exists_mem_strideSelVerts_eq {n s : ℕ} (hn : 3 ≤ n) (hs : 3 ≤ s) (i : Fin n) :
    ∃ l : Fin ((n + s - 1) / s),
      (cycleDist i (strideAnchor n s hn l) = centerDistSel hn hs i) ∨
        (cycleDist i (nextCenter (strideAnchor n s hn l)) = centerDistSel hn hs i) := by
  obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' (strideSelVerts_nonempty hn hs) (cycleDist i)
  obtain ⟨l, _, hul⟩ := Finset.mem_biUnion.mp hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hul
  rcases hul with rfl | rfl
  · exact ⟨l, Or.inl heq.symm⟩
  · exact ⟨l, Or.inr heq.symm⟩

private lemma centerDistSel_gap_bounds {n s : ℕ} (hn : 3 ≤ n) (hs : 3 ≤ s) (i : Fin n) :
    centerDistSel hn hs i ≤ (s - 1) / 2 ∧
      centerDistSel hn hs i + centerDistSel hn hs (nextCenter i) ≤ s - 2 := by
  let l₀ : Fin ((n + s - 1) / s) := ⟨0, (stride_div_bounds hn hs).1⟩
  have hl₀_val : (strideAnchor n s hn l₀).val = 0 := by dsimp [strideAnchor, l₀]; omega
  have hmemL : ∀ l, strideAnchor n s hn l ∈ strideSelVerts n s hn := fun l ↦
    Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by simp⟩
  have hmemR : ∀ l, nextCenter (strideAnchor n s hn l) ∈ strideSelVerts n s hn := fun l ↦
    Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by simp⟩
  by_cases hanch : ∃ l, i = strideAnchor n s hn l
  · obtain ⟨l, rfl⟩ := hanch
    have hd₁ : centerDistSel hn hs (strideAnchor n s hn l) = 0 :=
      Nat.eq_zero_of_le_zero ((centerDistSel_le_of_mem hn hs _ (hmemL l)).trans_eq
        (cycleDist_self _))
    have hd₂ : centerDistSel hn hs (nextCenter (strideAnchor n s hn l)) = 0 :=
      Nat.eq_zero_of_le_zero ((centerDistSel_le_of_mem hn hs _ (hmemR l)).trans_eq
        (cycleDist_self _))
    rw [hd₁, hd₂]; omega
  · push Not at hanch
    have hi_pos : 1 ≤ i.val := by
      have : i.val ≠ 0 := fun h ↦ hanch l₀ (Fin.ext (by omega)); omega
    let S : Finset (Fin ((n + s - 1) / s)) :=
      Finset.univ.filter fun l ↦ (strideAnchor n s hn l).val < i.val
    have hS_ne : S.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    let l := S.max' hS_ne
    have hl_lt : (strideAnchor n s hn l).val < i.val := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    let uL := nextCenter (strideAnchor n s hn l)
    have huL_val : uL.val = (strideAnchor n s hn l).val + 1 := val_nextCenter_strideAnchor hn l
    have huL_le : uL.val ≤ i.val := by omega
    have hd_i_uL : centerDistSel hn hs i ≤ i.val - uL.val :=
      (centerDistSel_le_of_mem hn hs i (hmemR l)).trans (cycleDist_le_sub_of_ge huL_le)
    by_cases hnext : l.val + 1 < (n + s - 1) / s
    · let l' : Fin ((n + s - 1) / s) := ⟨l.val + 1, hnext⟩
      have hl'_notMem : l' ∉ S := fun hm ↦ by
        have hle : l' ≤ l := S.le_max' l' hm
        change l'.val ≤ l.val at hle; dsimp [l'] at hle; omega
      have hi_le_l' : i.val ≤ (strideAnchor n s hn l').val := by
        simpa [S] using hl'_notMem
      have hi_lt_l' : i.val + 1 ≤ (strideAnchor n s hn l').val := by
        have : i.val ≠ (strideAnchor n s hn l').val := fun h ↦ hanch l' (Fin.ext h); omega
      let uR := strideAnchor n s hn l'
      have hgap : uR.val - uL.val ≤ s - 1 := by
        have := strideAnchor_consec_gap hn hs l hnext; dsimp [uR, l'] at *; omega
      have hd_i_uR : centerDistSel hn hs i ≤ uR.val - i.val :=
        (centerDistSel_le_of_mem hn hs i (hmemL l')).trans (cycleDist_le_sub_of_le hi_le_l')
      have hnext_i_val : (nextCenter i).val = i.val + 1 := by
        rw [val_nextCenter]
        have : i.val + 1 < n := by have := uR.isLt; dsimp [uR] at this; omega
        simp [this]
      have hd_ni_uR : centerDistSel hn hs (nextCenter i) ≤ uR.val - (i.val + 1) :=
        (centerDistSel_le_of_mem hn hs (nextCenter i) (hmemL l')).trans
          ((cycleDist_le_sub_of_le (by rw [hnext_i_val]; exact hi_lt_l')).trans (by omega))
      exact ⟨by omega, by omega⟩
    · let uR := strideAnchor n s hn l₀
      have hgap : n - uL.val ≤ s - 1 := by rw [huL_val]; exact strideAnchor_wrap_gap hn hs l hnext
      have hd_i_uR : centerDistSel hn hs i ≤ n - i.val :=
        (centerDistSel_le_of_mem hn hs i (hmemL l₀)).trans (cycleDist_zero_le_sub i uR hl₀_val)
      have hd_ni_uR : centerDistSel hn hs (nextCenter i) ≤ n - (i.val + 1) :=
        (centerDistSel_le_of_mem hn hs (nextCenter i) (hmemL l₀)).trans
          (cycleDist_nextCenter_zero_le i uR hl₀_val)
      have hi_lt_n : i.val + 1 ≤ n := i.isLt
      exact ⟨by omega, by omega⟩

private lemma regimeTwo_stride_bounds {m k : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ m % (2 * (k + 1))) :
    let s := 2 * (k + 1) + 2 - m % (2 * (k + 1))
    3 ≤ s ∧ (s - 1) / 2 ≤ k ∧ s - 2 = 2 * k + 2 - m % (2 * (k + 1)) := by
  have hmod : m % (2 * (k + 1)) < 2 * (k + 1) := Nat.mod_lt m (by omega)
  dsimp; exact ⟨by omega, by omega, by omega⟩

private lemma regimeTwoPetal_idx_lt {m k : ℕ} (hr : 2 ≤ m % (2 * (k + 1))) (offset : ℕ)
    (hoff : offset ≤ k) (j : Fin (m / (2 * (k + 1)))) :
    2 * (k + 1) * j.val + offset + k + 1 < m - 2 := by
  have hdiv := Nat.div_add_mod m (2 * (k + 1))
  have hmul : 2 * (k + 1) * (j.val + 1) ≤ 2 * (k + 1) * (m / (2 * (k + 1))) :=
    Nat.mul_le_mul_left _ j.isLt
  have hexp : 2 * (k + 1) * (j.val + 1) = 2 * (k + 1) * j.val + 2 * k + 2 := by ring
  omega

private def regimeTwoOffset (n m k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hr : 2 ≤ m % (2 * (k + 1))) (i : Fin n) : ℕ :=
  k - centerDistSel hn (regimeTwo_stride_bounds hk hr).1 i

private def regimeTwoPetalU (n m k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hr : 2 ≤ m % (2 * (k + 1))) (x : Fin n × Fin (m / (2 * (k + 1)))) : FlowerVert n m :=
  have hlt := regimeTwoPetal_idx_lt hr (regimeTwoOffset n m k hn hk hr x.1)
    (by dsimp [regimeTwoOffset]; omega) x.2
  .petal x.1 ⟨2 * (k + 1) * x.2.val + regimeTwoOffset n m k hn hk hr x.1 + k, by omega⟩

private def regimeTwoPetalW (n m k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hr : 2 ≤ m % (2 * (k + 1))) (x : Fin n × Fin (m / (2 * (k + 1)))) : FlowerVert n m :=
  have hlt := regimeTwoPetal_idx_lt hr (regimeTwoOffset n m k hn hk hr x.1)
    (by dsimp [regimeTwoOffset]; omega) x.2
  .petal x.1 ⟨2 * (k + 1) * x.2.val + regimeTwoOffset n m k hn hk hr x.1 + k + 1, hlt⟩

private lemma regimeTwoPetal_adj {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hr : 2 ≤ m % (2 * (k + 1))) (x : Fin n × Fin (m / (2 * (k + 1)))) :
    (flowerGraph n m).Adj (regimeTwoPetalU n m k hn hk hr x)
      (regimeTwoPetalW n m k hn hk hr x) := by
  rw [regimeTwoPetalU, regimeTwoPetalW, adj_petal_petal_iff]; exact ⟨rfl, Or.inl rfl⟩

private lemma regimeTwoPetal_disjoint {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hr : 2 ≤ m % (2 * (k + 1))) :
    DisjointEndpoints (regimeTwoPetalU n m k hn hk hr) (regimeTwoPetalW n m k hn hk hr) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  dsimp [regimeTwoPetalU, regimeTwoPetalW]
  by_cases hi : i₁ = i₂
  · subst hi
    have hjne : j₁.val ≠ j₂.val := fun h ↦ hne (Prod.ext rfl (Fin.ext h))
    have hsep : ∀ a b : ℕ, a < b →
        2 * (k + 1) * a + regimeTwoOffset n m k hn hk hr i₁ + k + 1 <
          2 * (k + 1) * b + regimeTwoOffset n m k hn hk hr i₁ + k := by
      intro a b hlt
      have hmul : 2 * (k + 1) * (a + 1) ≤ 2 * (k + 1) * b := Nat.mul_le_mul_left _ hlt
      have hexp : 2 * (k + 1) * (a + 1) = 2 * (k + 1) * a + 2 * k + 2 := by ring
      omega
    rcases Nat.lt_or_gt_of_ne hjne with hlt | hgt
    · have := hsep j₁.val j₂.val hlt
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [FlowerVert.petal.injEq, Fin.ext_iff, true_and] <;>
        omega
    · have := hsep j₂.val j₁.val hgt
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [FlowerVert.petal.injEq, Fin.ext_iff, true_and] <;>
        omega
  · simp [hi]

private lemma regimeTwo_dom {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m)
    (hr : 2 ≤ m % (2 * (k + 1))) (v : FlowerVert n m) :
    let s := 2 * (k + 1) + 2 - m % (2 * (k + 1))
    let ι := Fin ((n + s - 1) / s) ⊕ (Fin n × Fin (m / (2 * (k + 1))))
    let u := Sum.elim (strideCenterU n m s hn) (regimeTwoPetalU n m k hn hk hr)
    let w := Sum.elim (strideCenterW n m s hn) (regimeTwoPetalW n m k hn hk hr)
    ∃ x : ι, (flowerGraph n m).edist v (u x) ≤ k ∨ (flowerGraph n m).edist v (w x) ≤ k := by
  intro s ι u w
  obtain ⟨hs3, hs_half, hs_sum⟩ := regimeTwo_stride_bounds hk hr
  have hm3 : 3 ≤ m := le_trans (le_max_left 3 (k + 1)) hm
  have hdiv := Nat.div_add_mod m (2 * (k + 1))
  have hr_lt : m % (2 * (k + 1)) < 2 * k + 2 := by
    have := Nat.mod_lt m (show 0 < 2 * (k + 1) by omega); omega
  cases v with
  | center i =>
    have hd_le : centerDistSel hn hs3 i ≤ k :=
      (centerDistSel_gap_bounds hn hs3 i).1.trans hs_half
    obtain ⟨l, hl | hl⟩ := exists_mem_strideSelVerts_eq hn hs3 i
    · exact ⟨.inl l, Or.inl (by
        dsimp [u, strideCenterU]; rw [edist_center_center_eq hn, hl]; exact Nat.cast_le.mpr hd_le)⟩
    · exact ⟨.inl l, Or.inr (by
        dsimp [w, strideCenterW]; rw [edist_center_center_eq hn, hl]; exact Nat.cast_le.mpr hd_le)⟩
  | petal i p =>
    obtain ⟨hd₀_half, hd_sum⟩ := centerDistSel_gap_bounds hn hs3 i
    have hd₀_le : centerDistSel hn hs3 i ≤ k := hd₀_half.trans hs_half
    let off := regimeTwoOffset n m k hn hk hr i
    have hoff_eq : off = k - centerDistSel hn hs3 i := rfl
    by_cases hleft : p.val < off
    · obtain ⟨l, hl | hl⟩ := exists_mem_strideSelVerts_eq hn hs3 i
      · exact ⟨.inl l, Or.inl (edist_petal_center_le_left (k := k) hn i _ p (by rw [hl]; omega))⟩
      · exact ⟨.inl l, Or.inr (edist_petal_center_le_left (k := k) hn i _ p (by rw [hl]; omega))⟩
    · by_cases hmid : p.val < off + 2 * (k + 1) * (m / (2 * (k + 1)))
      · let q := (p.val - off) / (2 * (k + 1))
        let rem := (p.val - off) % (2 * (k + 1))
        have hq_div : 2 * (k + 1) * q + rem = p.val - off :=
          Nat.div_add_mod (p.val - off) (2 * (k + 1))
        have hrem_lt : rem < 2 * k + 2 := by
          have := Nat.mod_lt (p.val - off) (show 0 < 2 * (k + 1) by omega); dsimp [rem]; omega
        have hq_lt : q < m / (2 * (k + 1)) := div_lt_of_lt_mul (by omega)
        refine ⟨.inr (i, ⟨q, hq_lt⟩), ?_⟩
        dsimp [u, w, regimeTwoPetalU, regimeTwoPetalW]
        exact edist_petal_pair_le i p _ _ rfl (by dsimp; omega) (by dsimp; omega)
      · have hp_lt : p.val < m - 2 := p.isLt
        have hsum_r : centerDistSel hn hs3 i + centerDistSel hn hs3 (nextCenter i) ≤
            2 * k + 2 - m % (2 * (k + 1)) := hd_sum.trans_eq hs_sum
        have hmid_off : k - centerDistSel hn hs3 i + 2 * (k + 1) * (m / (2 * (k + 1))) ≤ p.val :=
          by omega
        have hright_bound : (m - 2 - p.val) + centerDistSel hn hs3 (nextCenter i) ≤ k := by omega
        obtain ⟨l, hl | hl⟩ := exists_mem_strideSelVerts_eq hn hs3 (nextCenter i)
        · exact ⟨.inl l, Or.inl
            (edist_petal_center_le_right (k := k) hn hm3 i _ p (by rw [hl]; exact hright_bound))⟩
        · exact ⟨.inl l, Or.inr
            (edist_petal_center_le_right (k := k) hn hm3 i _ p (by rw [hl]; exact hright_bound))⟩

private def regimeTwoEdges (n m k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hr : 2 ≤ m % (2 * (k + 1))) : Finset (Sym2 (FlowerVert n m)) :=
  let s := 2 * (k + 1) + 2 - m % (2 * (k + 1))
  pairEdgeSet (Sum.elim (strideCenterU n m s hn) (regimeTwoPetalU n m k hn hk hr))
    (Sum.elim (strideCenterW n m s hn) (regimeTwoPetalW n m k hn hk hr))

/-! ### 5. Unified Parametric Witness Finset and Upper Bound Theorem -/

/-- Closed-form parametric bound for the `k`-distance paired domination number of $f_{n \times m}$
for `3 ≤ n`, `1 ≤ k`, and `max 3 (k + 1) ≤ m`. -/
def distPairedDomBound (n m k : ℕ) : ℕ :=
  let M := 2 * (k + 1)
  let t := m / M
  let r := m % M
  if r = 0 then 2 * (n * (t - 1) + (n + 1) / 2)
  else if r = 1 then 2 * (n * t)
  else
    let s := M + 2 - r
    2 * (n * t + (n + s - 1) / s)

/-- Definitional expansion of `distPairedDomBound`. -/
theorem distPairedDomBound_def (n m k : ℕ) :
    distPairedDomBound n m k =
      let M := 2 * (k + 1)
      let t := m / M
      let r := m % M
      if r = 0 then 2 * (n * (t - 1) + (n + 1) / 2)
      else if r = 1 then 2 * (n * t)
      else
        let s := M + 2 - r
        2 * (n * t + (n + s - 1) / s) := by
  unfold distPairedDomBound; rfl

/-- Explicit pairwise vertex-disjoint edge finset witnessing the upper bound on the `k`-distance
paired domination number of the flower graph $f_{n \times m}$ for `3 ≤ n`, `1 ≤ k`, and
`max 3 (k + 1) ≤ m`. -/
def witnessDistPairedEdges (n m k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hm : max 3 (k + 1) ≤ m) : Finset (Sym2 (FlowerVert n m)) :=
  if hr0 : m % (2 * (k + 1)) = 0 then regimeZeroEdges n m k hn hk hm hr0
  else if hr1 : m % (2 * (k + 1)) = 1 then regimeOneEdges n m k hk hr1
  else regimeTwoEdges n m k hn hk (by omega)

/-- Explicit `k`-distance paired dominating vertex finset of $f_{n \times m}$ achieving the
parametric upper bound for `3 ≤ n`, `1 ≤ k`, and `max 3 (k + 1) ≤ m`. -/
def witnessDistPairedSet (n m k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hm : max 3 (k + 1) ≤ m) : Finset (FlowerVert n m) :=
  (witnessDistPairedEdges n m k hn hk hm).biUnion Sym2.toFinset

private lemma regimeZero_adj_disj {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hm : max 3 (k + 1) ≤ m) (hr : m % (2 * (k + 1)) = 0) :
    let u := Sum.elim (regimeZeroCenterU n m hn) (regimeZeroPetalU n m k hk hr)
    let w := Sum.elim (regimeZeroCenterW n m k hn hk hm hr) (regimeZeroPetalW n m k hk hr)
    (∀ x, (flowerGraph n m).Adj (u x) (w x)) ∧ DisjointEndpoints u w :=
  ⟨fun x ↦ by cases x with
    | inl l => exact regimeZeroCenter_adj hn hk hm hr l
    | inr y => exact regimeZeroPetal_adj hk hr y,
    disjointEndpoints_sum (regimeZeroCenter_disjoint hn hk hm hr)
      (regimeZeroPetal_disjoint hk hr) (regimeZero_cross hn hk hm hr)⟩

private lemma regimeTwo_adj_disj {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hr : 2 ≤ m % (2 * (k + 1))) :
    let s := 2 * (k + 1) + 2 - m % (2 * (k + 1))
    let u := Sum.elim (strideCenterU n m s hn) (regimeTwoPetalU n m k hn hk hr)
    let w := Sum.elim (strideCenterW n m s hn) (regimeTwoPetalW n m k hn hk hr)
    (∀ x, (flowerGraph n m).Adj (u x) (w x)) ∧ DisjointEndpoints u w :=
  ⟨fun x ↦ by cases x with
    | inl l => exact strideCenter_adj hn l
    | inr y => exact regimeTwoPetal_adj hn hk hr y,
    disjointEndpoints_sum (strideCenter_disjoint hn (regimeTwo_stride_bounds hk hr).1)
      (regimeTwoPetal_disjoint hn hk hr)
      (fun _ _ ↦ ⟨by simp [strideCenterU, regimeTwoPetalU],
        by simp [strideCenterU, regimeTwoPetalW],
        by simp [strideCenterW, regimeTwoPetalU],
        by simp [strideCenterW, regimeTwoPetalW]⟩)⟩

/-- The edge set `witnessDistPairedEdges` forms a disjoint-edge cover of `witnessDistPairedSet` in
$f_{n \times m}$. -/
theorem isDisjointEdgeCover_witnessDistPairedSet {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hm : max 3 (k + 1) ≤ m) :
    IsDisjointEdgeCover (flowerGraph n m) (witnessDistPairedEdges n m k hn hk hm)
      (witnessDistPairedSet n m k hn hk hm) := by
  dsimp [witnessDistPairedSet, witnessDistPairedEdges]; split_ifs with hr0 hr1
  · obtain ⟨hadj, hdisj⟩ := regimeZero_adj_disj hn hk hm hr0
    exact isDisjointEdgeCover_pairVertSet hadj hdisj
  · exact isDisjointEdgeCover_pairVertSet (regimeOne_adj hk hr1) (regimeOne_disjoint hk hr1)
  · obtain ⟨hadj, hdisj⟩ := regimeTwo_adj_disj (m := m) hn hk (by omega)
    exact isDisjointEdgeCover_pairVertSet hadj hdisj

/-- The explicit witness `witnessDistPairedSet n m k hn hk hm` is a `k`-distance paired dominating
set of the flower graph $f_{n \times m}$. -/
theorem isDistPairedDominatingSet_witnessDistPairedSet {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hm : max 3 (k + 1) ≤ m) :
    IsDistPairedDominatingSet (flowerGraph n m) k
      (witnessDistPairedSet n m k hn hk hm : Set (FlowerVert n m)) := by
  dsimp [witnessDistPairedSet, witnessDistPairedEdges]; split_ifs with hr0 hr1
  · obtain ⟨hadj, hdisj⟩ := regimeZero_adj_disj hn hk hm hr0
    exact isDistPairedDominatingSet_pairVertSet hadj hdisj (regimeZero_dom hn hk hm hr0)
  · exact isDistPairedDominatingSet_pairVertSet (regimeOne_adj hk hr1)
      (regimeOne_disjoint hk hr1) (regimeOne_dom hk hm hr1)
  · have hr2 : 2 ≤ m % (2 * (k + 1)) := by omega
    obtain ⟨hadj, hdisj⟩ := regimeTwo_adj_disj hn hk hr2
    exact isDistPairedDominatingSet_pairVertSet hadj hdisj (regimeTwo_dom hn hk hm hr2)

/-- Exact cardinality of `witnessDistPairedSet n m k hn hk hm` across all three residue regimes. -/
theorem card_witnessDistPairedSet {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hm : max 3 (k + 1) ≤ m) :
    (witnessDistPairedSet n m k hn hk hm).card = distPairedDomBound n m k := by
  rw [distPairedDomBound_def]
  dsimp [witnessDistPairedSet, witnessDistPairedEdges]; split_ifs with hr0 hr1
  · obtain ⟨hadj, hdisj⟩ := regimeZero_adj_disj hn hk hm hr0
    simpa [pairVertSet, regimeZeroEdges, Nat.add_comm] using card_pairVertSet hadj hdisj
  · simpa [pairVertSet, regimeOneEdges] using
      card_pairVertSet (regimeOne_adj hk hr1) (regimeOne_disjoint hk hr1)
  · obtain ⟨hadj, hdisj⟩ := regimeTwo_adj_disj (m := m) hn hk (by omega)
    simpa [pairVertSet, regimeTwoEdges, Nat.add_comm] using card_pairVertSet hadj hdisj

/-- Unified parametric upper bound on the `k`-distance paired domination number of the flower graph
$f_{n \times m}$ for all `3 ≤ n`, `1 ≤ k`, and `max 3 (k + 1) ≤ m`. -/
theorem distPairedDomNum_flowerGraph_le {n m k : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m) :
    distPairedDomNum (flowerGraph n m) k ≤
      let M := 2 * (k + 1)
      let t := m / M
      let r := m % M
      if r = 0 then 2 * (n * (t - 1) + (n + 1) / 2)
      else if r = 1 then 2 * (n * t)
      else
        let s := M + 2 - r
        2 * (n * t + (n + s - 1) / s) :=
  (distPairedDomNum_le_of_isDistPairedDominatingSet
    (isDistPairedDominatingSet_witnessDistPairedSet hn hk hm)).trans_eq
    ((card_witnessDistPairedSet hn hk hm).trans (distPairedDomBound_def n m k))

/-- Unified upper bound on `distPairedDomNum (flowerGraph n m) k` in terms of
`distPairedDomBound n m k`. -/
theorem distPairedDomNum_flowerGraph_le_bound {n m k : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m) :
    distPairedDomNum (flowerGraph n m) k ≤ distPairedDomBound n m k := by
  rw [distPairedDomBound_def]; exact distPairedDomNum_flowerGraph_le hn hk hm

/-! ### 6. Specialized Upper Bounds for `k = 1` ($\gamma_p$) and `k = 2` ($\gamma_p^2$) -/

/-- For `k = 1`, `witnessDistPairedSet n m 1 hn le_rfl (by omega)` is a paired dominating set of
$f_{n \times m}$ whenever `3 ≤ n` and `3 ≤ m`. -/
theorem isPairedDominatingSet_witnessDistPairedSet_one {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    IsPairedDominatingSet (flowerGraph n m)
      (witnessDistPairedSet n m 1 hn le_rfl (by omega) : Set (FlowerVert n m)) :=
  (isDistPairedDominatingSet_one_iff (flowerGraph n m) _).mp
    (isDistPairedDominatingSet_witnessDistPairedSet (m := m) (k := 1) hn le_rfl (by omega))

/-- Upper bound on the paired domination number $\gamma_p(f_{n \times m})$ when `m % 4 = 0`. -/
theorem pairedDomNum_flowerGraph_le_of_mod_four_eq_zero {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 4 = 0) :
    pairedDomNum (flowerGraph n m) ≤ 2 * ((n * m - 2 * n + 3) / 4) := by
  have hle := distPairedDomNum_flowerGraph_le (n := n) (m := m) (k := 1) hn le_rfl (by omega)
  rw [distPairedDomNum_one] at hle
  have hm_eq : m = 4 * (m / 4 - 1) + 4 := by have := Nat.div_add_mod m 4; omega
  have hnm : n * m - 2 * n + 3 = 4 * (n * (m / 4 - 1)) + (2 * n + 3) := by
    have : n * m = 4 * (n * (m / 4 - 1)) + 4 * n := by (conv_lhs => rw [hm_eq]); ring
    omega
  have hq : (n * m - 2 * n + 3) / 4 = n * (m / 4 - 1) + (n + 1) / 2 := by
    rw [hnm, Nat.mul_add_div (by omega)]; omega
  dsimp at hle; simp only [hmod, ↓reduceIte] at hle; omega

/-- Upper bound on the paired domination number $\gamma_p(f_{n \times m})$ when `m % 4 = 1` or
`m % 4 = 2`. -/
theorem pairedDomNum_flowerGraph_le_of_mod_four_eq_one_or_two {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 4 = 1 ∨ m % 4 = 2) :
    pairedDomNum (flowerGraph n m) ≤ 2 * ((n * m - n + 3) / 4) := by
  have hle := distPairedDomNum_flowerGraph_le (n := n) (m := m) (k := 1) hn le_rfl (by omega)
  rw [distPairedDomNum_one] at hle; dsimp at hle
  have hdiv := Nat.div_add_mod m 4
  rcases hmod with h1 | h2
  · have hnm : n * m - n + 3 = 4 * (n * (m / 4)) + 3 := by
      have hm_eq : m = 4 * (m / 4) + 1 := by omega
      have : n * m = 4 * (n * (m / 4)) + n := by (conv_lhs => rw [hm_eq]); ring
      omega
    have hq : (n * m - n + 3) / 4 = n * (m / 4) := by rw [hnm, Nat.mul_add_div (by omega)]; omega
    simp only [h1, Nat.one_ne_zero, ↓reduceIte] at hle; omega
  · have hnm : n * m - n + 3 = 4 * (n * (m / 4)) + (n + 3) := by
      have hm_eq : m = 4 * (m / 4) + 2 := by omega
      have : n * m = 4 * (n * (m / 4)) + 2 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    have hq : (n * m - n + 3) / 4 = n * (m / 4) + (n + 3) / 4 := by
      rw [hnm, Nat.mul_add_div (by omega)]
    simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hle; omega

/-- Upper bound on the paired domination number $\gamma_p(f_{n \times m})$ when `m % 4 = 3`. -/
theorem pairedDomNum_flowerGraph_le_of_mod_four_eq_three {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 4 = 3) :
    pairedDomNum (flowerGraph n m) ≤ 2 * ((3 * n * m - 5 * n + 11) / 12) := by
  have hle := distPairedDomNum_flowerGraph_le (n := n) (m := m) (k := 1) hn le_rfl (by omega)
  rw [distPairedDomNum_one] at hle; dsimp at hle
  have hnm : 3 * n * m - 5 * n + 11 = 12 * (n * (m / 4)) + (4 * n + 11) := by
    have hm_eq : m = 4 * (m / 4) + 3 := by have := Nat.div_add_mod m 4; omega
    have : 3 * n * m = 12 * (n * (m / 4)) + 9 * n := by (conv_lhs => rw [hm_eq]); ring
    omega
  have hq : (3 * n * m - 5 * n + 11) / 12 = n * (m / 4) + (n + 2) / 3 := by
    rw [hnm, Nat.mul_add_div (by omega)]; omega
  simp only [hmod, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hle; omega

/-- Upper bound on the `2`-distance paired domination number $\gamma_p^2(f_{n \times m})$ when
`m % 6 = 0` or `m % 6 = 5`. -/
theorem distPairedDomNum_two_flowerGraph_le_of_mod_six_eq_zero_or_five {n m : ℕ} (hn : 3 ≤ n)
    (hm : 3 ≤ m) (hmod : m % 6 = 0 ∨ m % 6 = 5) :
    distPairedDomNum (flowerGraph n m) 2 ≤ 2 * ((n * m - 3 * n + 5) / 6) := by
  have hle := distPairedDomNum_flowerGraph_le (n := n) (m := m) (k := 2) hn (by omega) (by omega)
  dsimp at hle
  have hdiv := Nat.div_add_mod m 6
  rcases hmod with h0 | h5
  · have hnm : n * m - 3 * n + 5 = 6 * (n * (m / 6 - 1)) + (3 * n + 5) := by
      have hm_eq : m = 6 * (m / 6 - 1) + 6 := by omega
      have : n * m = 6 * (n * (m / 6 - 1)) + 6 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    have hq : (n * m - 3 * n + 5) / 6 = n * (m / 6 - 1) + (n + 1) / 2 := by
      rw [hnm, Nat.mul_add_div (by omega)]; omega
    simp only [h0, ↓reduceIte] at hle; omega
  · have hnm : n * m - 3 * n + 5 = 6 * (n * (m / 6)) + (2 * n + 5) := by
      have hm_eq : m = 6 * (m / 6) + 5 := by omega
      have : n * m = 6 * (n * (m / 6)) + 5 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    have hq : (n * m - 3 * n + 5) / 6 = n * (m / 6) + (n + 2) / 3 := by
      rw [hnm, Nat.mul_add_div (by omega)]; omega
    simp only [h5, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hle; omega

/-- Upper bound on the `2`-distance paired domination number $\gamma_p^2(f_{n \times m})$ when
`m % 6 = 1` or `m % 6 = 2`. -/
theorem distPairedDomNum_two_flowerGraph_le_of_mod_six_eq_one_or_two {n m : ℕ} (hn : 3 ≤ n)
    (hm : 3 ≤ m) (hmod : m % 6 = 1 ∨ m % 6 = 2) :
    distPairedDomNum (flowerGraph n m) 2 ≤ 2 * ((n * m - n + 5) / 6) := by
  have hle := distPairedDomNum_flowerGraph_le (n := n) (m := m) (k := 2) hn (by omega) (by omega)
  dsimp at hle
  have hdiv := Nat.div_add_mod m 6
  rcases hmod with h1 | h2
  · have hnm : n * m - n + 5 = 6 * (n * (m / 6)) + 5 := by
      have hm_eq : m = 6 * (m / 6) + 1 := by omega
      have : n * m = 6 * (n * (m / 6)) + n := by (conv_lhs => rw [hm_eq]); ring
      omega
    have hq : (n * m - n + 5) / 6 = n * (m / 6) := by rw [hnm, Nat.mul_add_div (by omega)]; omega
    simp only [h1, Nat.one_ne_zero, ↓reduceIte] at hle; omega
  · have hnm : n * m - n + 5 = 6 * (n * (m / 6)) + (n + 5) := by
      have hm_eq : m = 6 * (m / 6) + 2 := by omega
      have : n * m = 6 * (n * (m / 6)) + 2 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    have hq : (n * m - n + 5) / 6 = n * (m / 6) + (n + 5) / 6 := by
      rw [hnm, Nat.mul_add_div (by omega)]
    simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hle; omega

/-- Upper bound on the `2`-distance paired domination number $\gamma_p^2(f_{n \times m})$ when
`m % 6 = 3`. -/
theorem distPairedDomNum_two_flowerGraph_le_of_mod_six_eq_three {n m : ℕ} (hn : 3 ≤ n)
    (hm : 3 ≤ m) (hmod : m % 6 = 3) :
    distPairedDomNum (flowerGraph n m) 2 ≤ 2 * ((5 * n * m - 9 * n + 29) / 30) := by
  have hle := distPairedDomNum_flowerGraph_le (n := n) (m := m) (k := 2) hn (by omega) (by omega)
  dsimp at hle
  have hnm : 5 * n * m - 9 * n + 29 = 30 * (n * (m / 6)) + (6 * n + 29) := by
    have hm_eq : m = 6 * (m / 6) + 3 := by have := Nat.div_add_mod m 6; omega
    have : 5 * n * m = 30 * (n * (m / 6)) + 15 * n := by (conv_lhs => rw [hm_eq]); ring
    omega
  have hq : (5 * n * m - 9 * n + 29) / 30 = n * (m / 6) + (n + 4) / 5 := by
    rw [hnm, Nat.mul_add_div (by omega)]; omega
  simp only [hmod, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hle; omega

/-- Upper bound on the `2`-distance paired domination number $\gamma_p^2(f_{n \times m})$ when
`m % 6 = 4`. -/
theorem distPairedDomNum_two_flowerGraph_le_of_mod_six_eq_four {n m : ℕ} (hn : 3 ≤ n)
    (hm : 3 ≤ m) (hmod : m % 6 = 4) :
    distPairedDomNum (flowerGraph n m) 2 ≤ 2 * ((2 * n * m - 5 * n + 11) / 12) := by
  have hle := distPairedDomNum_flowerGraph_le (n := n) (m := m) (k := 2) hn (by omega) (by omega)
  dsimp at hle
  have hnm : 2 * n * m - 5 * n + 11 = 12 * (n * (m / 6)) + (3 * n + 11) := by
    have hm_eq : m = 6 * (m / 6) + 4 := by have := Nat.div_add_mod m 6; omega
    have : 2 * n * m = 12 * (n * (m / 6)) + 8 * n := by (conv_lhs => rw [hm_eq]); ring
    omega
  have hq : (2 * n * m - 5 * n + 11) / 12 = n * (m / 6) + (n + 3) / 4 := by
    rw [hnm, Nat.mul_add_div (by omega)]; omega
  simp only [hmod, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hle; omega

end Papers.arxiv_1907_01210
