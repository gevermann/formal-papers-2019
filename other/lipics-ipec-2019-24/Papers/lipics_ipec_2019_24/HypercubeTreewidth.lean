module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.lipics_ipec_2019_24.HammingLower
public import Papers.lipics_ipec_2019_24.HarperIsoperimetry
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Section 5.4: Treewidth of $Q_d$ and $K_q^d$, Harper's Theorem, and $\kappa(Q_d) \ll
\mathrm{tw}(Q_d)$

This module formalizes Section 5.4 of Rosenthal (IPEC 2019) unconditionally under standard Lean
axioms:

1. **Path decomposition upper bound for `Q_d`** (`treewidth_hypercubeGraph_le_two_mul_choose`,
   `treewidth_hypercubeGraph_le`): grouping adjacent Hamming-weight layers
   `U_k = {x ∈ Q_d | wt(x) ∈ {k, k + 1}}` yields `tw(Q_d) ≤ 2 · Nat.choose d (d / 2) - 1` and
   `tw(Q_d) ≤ 2 · 2^d / √d`.
2. **Blow-up treewidth bound** (`treewidth_blowup_le`, `treewidth_uniformHammingGraph_even_le`):
   `tw(G^{(p)}) + 1 ≤ p · (tw(G) + 1)`, yielding `tw(K_{2p}^d) ≤ 2 · (2p)^d / √d`.
3. **Robertson–Seymour balanced-separator to vertex-boundary bound**
   (`exists_balanced_set_vertexBoundary_le_treewidth_add_one`): via Helly's subtree theorem on a
   width-`G.treewidth` tree decomposition, every finite graph `G` on `N` vertices satisfies either
   `N ≤ 4 · (G.treewidth + 1)` or admits `A : Finset V` with `N / 4 ≤ A.card ≤ N / 2` and
   `(vertexBoundary G A).card ≤ G.treewidth + 1`.
4. **Harper's Vertex Isoperimetric Theorem for `Q_d`** (`harper_closedNeighborhood_card_le`):
   proved completely unconditionally via codimension-1 simplicial-order compressions `C_i`! Among
   all subsets `A ⊆ Q_d` of cardinality `m`, the simplicial-order initial segment
   `simplicialInit d m` minimizes `|N[A]| = |A ∪ ∂(A)|`.
5. **Treewidth lower bound and separation (`treewidth_hypercubeGraph_ge`,
   `treewidth_hypercubeGraph_theta`, `kappa_vs_treewidth_hypercubeGraph`)**: combining Harper's
   theorem with level-edge double counting and the exact binomial variance identity
   `∑_j (2j - d)^2 · C(d, j) = d · 2^d` yields `tw(Q_d) = Θ(2^d / √d)` and
   `κ(Q_d) / tw(Q_d) = Θ(1 / √d) = Θ(1 / √(log tw(Q_d)))`.
-/

open SimpleGraph

namespace Papers.lipics_ipec_2019_24

public section

/-! ### Part 1: Hamming Weight, Path Decomposition of $Q_d$, and Blow-up Treewidth -/

section TreewidthUpper

/-- **Section 5.4 (path decomposition of `Q_d`)**: grouping consecutive Hamming-weight layers
`U_k = {x | wt(x) ∈ {k, k + 1}}` (`0 ≤ k < d`) yields `tw(Q_d) ≤ 2 · Nat.choose d (d / 2) - 1`. -/
theorem treewidth_hypercubeGraph_le_two_mul_choose (d : ℕ) (hd : 1 ≤ d) :
    (hypercubeGraph d).treewidth ≤ 2 * d.choose (d / 2) - 1 := by
  classical
  rw [SimpleGraph.treewidth_le_iff]
  refine ⟨d, SimpleGraph.pathGraph d,
    fun k : Fin d => {x : Fin d → Bool | hammingWeight x = k.val ∨ hammingWeight x = k.val + 1},
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact SimpleGraph.isTree_pathGraph.mpr (by omega)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hle := hammingWeight_le x
    by_cases hlt : hammingWeight x < d
    · exact ⟨⟨hammingWeight x, hlt⟩, Or.inl rfl⟩
    · refine ⟨⟨d - 1, by omega⟩, Or.inr ?_⟩
      change hammingWeight x = (d - 1 : ℕ) + 1
      omega
  · intro x y hadj
    rcases hammingWeight_adj_diff hadj with hxy | hyx
    · have hy_lt : hammingWeight y < d := by have := hammingWeight_le x; omega
      exact ⟨⟨hammingWeight y, hy_lt⟩, Or.inr hxy, Or.inl rfl⟩
    · have hx_lt : hammingWeight x < d := by have := hammingWeight_le y; omega
      exact ⟨⟨hammingWeight x, hx_lt⟩, Or.inl rfl, Or.inr hyx⟩
  · intro x
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    -- Every `k` in the fiber has `k.val ∈ {wt(x) - 1, wt(x)}`, so `|a.val - b.val| ≤ 1`!
    simp only [Set.mem_ofPred_eq] at ha hb
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl _
    · have hadj : (SimpleGraph.pathGraph d).Adj a b := by
        rw [SimpleGraph.pathGraph_adj]
        have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        omega
      exact SimpleGraph.Adj.reachable hadj
  · intro k
    refine ⟨Set.toFinite _, ?_⟩
    let S0 := Finset.univ.filter fun x : Fin d → Bool => hammingWeight x = k.val
    let S1 := Finset.univ.filter fun x : Fin d → Bool => hammingWeight x = k.val + 1
    have hset : {x : Fin d → Bool | hammingWeight x = k.val ∨ hammingWeight x = k.val + 1} =
        ((S0 ∪ S1 : Finset (Fin d → Bool)) : Set (Fin d → Bool)) := by
      ext x; simp [S0, S1]
    change ({x : Fin d → Bool | hammingWeight x = k.val ∨ hammingWeight x = k.val + 1}).ncard ≤
      2 * d.choose (d / 2) - 1 + 1
    rw [hset, Set.ncard_coe_finset]
    have hcard_le : (S0 ∪ S1).card ≤ S0.card + S1.card := Finset.card_union_le S0 S1
    have h0 : S0.card ≤ d.choose (d / 2) := by
      rw [card_hammingLayer]; exact Nat.choose_le_middle k.val d
    have h1 : S1.card ≤ d.choose (d / 2) := by
      rw [card_hammingLayer]; exact Nat.choose_le_middle (k.val + 1) d
    have hpos : 1 ≤ d.choose (d / 2) := Nat.choose_pos (Nat.div_le_self d 2)
    omega

/-- **Blow-up treewidth bound**: replacing each vertex of `G` by `p ≥ 1` twins multiplies
`tw(G) + 1` by at most `p`: `tw(G^{(p)}) + 1 ≤ p · (tw(G) + 1)`. -/
theorem treewidth_blowup_le {V : Type*} [Finite V] (G : SimpleGraph V) (p : ℕ) (hp : 1 ≤ p) :
    (blowup G p).treewidth + 1 ≤ p * (G.treewidth + 1) := by
  have hle : (blowup G p).treewidth ≤ p * (G.treewidth + 1) - 1 := by
    rw [SimpleGraph.treewidth_le_iff]
    obtain ⟨n, T, X, hTD, hbags⟩ := G.hasTreewidthLe_treewidth
    refine ⟨n, T, fun t => {z : V × Fin p | z.1 ∈ X t}, ⟨hTD.isTree, ?_, ?_, ?_⟩, ?_⟩
    · ext ⟨v, i⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hTD.exists_mem_of_vertex v
    · intro ⟨u, i⟩ ⟨v, j⟩ hadj
      rw [blowup_adj] at hadj
      rcases hadj.2 with rfl | huv
      · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex u
        exact ⟨t, ht, ht⟩
      · exact hTD.exists_bag_of_adj huv
    · intro ⟨v, i⟩
      exact hTD.preconnected_fiber v
    · intro t
      have hfin : (X t).Finite := (hbags t).1
      have hprod : {z : V × Fin p | z.1 ∈ X t} = X t ×ˢ (Set.univ : Set (Fin p)) := by
        ext ⟨v, i⟩; simp
      change ({z : V × Fin p | z.1 ∈ X t}).Finite ∧
        ({z : V × Fin p | z.1 ∈ X t}).ncard ≤ p * (G.treewidth + 1) - 1 + 1
      rw [hprod]
      refine ⟨hfin.prod Set.finite_univ, ?_⟩
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
      have h1 : (X t).ncard ≤ G.treewidth + 1 := (hbags t).2
      have h2 : (X t).ncard * p ≤ (G.treewidth + 1) * p := Nat.mul_le_mul_right p h1
      have hpos : 1 ≤ p * (G.treewidth + 1) := Nat.mul_pos hp (Nat.succ_pos _)
      have hcomm : (G.treewidth + 1) * p = p * (G.treewidth + 1) := Nat.mul_comm _ _
      omega
  have hpos : 1 ≤ p * (G.treewidth + 1) := Nat.mul_pos hp (Nat.succ_pos _)
  omega

/-- Elementary upper bound on the central binomial coefficient:
`Nat.choose d (d / 2) ≤ 2^d / √d` (proved via `(2m + 1) · C(2m, m)^2 ≤ 4^(2m)`). -/
theorem centralBinom_sq_mul_le (m : ℕ) :
    (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- Use `(m + 1) * C(2m + 2, m + 1) = (4m + 2) * C(2m, m)`!
    have hrec : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have h3 : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have hsym := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
        simpa [show 2 * m + 1 - m = m + 1 by omega] using hsym
      have h6' : (m + 1) * Nat.choose (2 * m + 2) (m + 1) =
          (2 * m + 2) * Nat.choose (2 * m + 1) m := by
        have h := Nat.add_one_mul_choose_eq (2 * m + 1) m
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega] at h
        linarith
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      have h4' : (2 * m + 1) * Nat.choose (2 * m) m = (m + 1) * Nat.choose (2 * m + 1) m := by
        rw [← h3]
        have h := Nat.add_one_mul_choose_eq (2 * m) m
        linarith
      have h7 : (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) =
          (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by
        calc (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1))
            = (m + 1) * ((2 * m + 2) * Nat.choose (2 * m + 1) m) := by rw [h6']
          _ = (2 * m + 2) * ((m + 1) * Nat.choose (2 * m + 1) m) := by ring
          _ = (2 * m + 2) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [← h4']
          _ = (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h7
    -- Multiply goal by `(m + 1)^2` and compare `(2m + 3)(2m + 1) ≤ 4(m + 1)^2`!
    have hmul : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) ≤
        (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
      have hsq : ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 =
          4 * (2 * m + 1) ^ 2 * (Nat.choose (2 * m) m) ^ 2 := by
        rw [hrec]; ring
      have hpow : 4 ^ (2 * (m + 1)) = 16 * 4 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num; ring
      have hkey : (2 * m + 3) * (2 * m + 1) ≤ 4 * (m + 1) ^ 2 := by nlinarith
      calc (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2)
          = (2 * m + 3) * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 := by ring
        _ = (2 * m + 3) * (4 * (2 * m + 1) ^ 2 * (Nat.choose (2 * m) m) ^ 2) := by rw [hsq]
        _ = 4 * ((2 * m + 3) * (2 * m + 1)) * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := by ring
        _ ≤ 4 * (4 * (m + 1) ^ 2) * 4 ^ (2 * m) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hkey) ih
        _ = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by rw [hpow]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- For every `d ≥ 1`, `Nat.choose d (d / 2) ≤ 2^d / √d`. -/
theorem choose_middle_le_two_pow_div_sqrt (d : ℕ) (hd : 1 ≤ d) :
    (d.choose (d / 2) : ℝ) ≤ (2 : ℝ) ^ d / Real.sqrt (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  rw [le_div_iff₀ hsq_pos]
  have hsq_le : ((d.choose (d / 2) : ℝ) * Real.sqrt (d : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ d) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd_pos.le, ← pow_mul, mul_comm d 2, pow_mul]
    have hnat : d * (d.choose (d / 2)) ^ 2 ≤ 4 ^ d := by
      rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have heq : m + m = 2 * m := by omega
        rw [heq]
        have hdiv : (2 * m) / 2 = m := by omega
        rw [hdiv]
        calc 2 * m * (Nat.choose (2 * m) m) ^ 2
            ≤ (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
          _ ≤ 4 ^ (2 * m) := centralBinom_sq_mul_le m
      · have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [hdiv]
        -- `2 * C(2m + 1, m) = C(2m + 2, m + 1)`!
        have hpas : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            have h := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
            simpa [show 2 * m + 1 - m = m + 1 by omega] using h
          rw [Nat.choose_succ_succ, hsym]; ring
        have hbound := centralBinom_sq_mul_le (m + 1)
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, hpas] at hbound
        have hpow : 4 ^ (2 * m + 2) = 4 * 4 ^ (2 * m + 1) := by rw [pow_succ]; ring
        rw [hpow] at hbound
        have hmul4 : 4 * ((2 * m + 1) * (Nat.choose (2 * m + 1) m) ^ 2) ≤ 4 * 4 ^ (2 * m + 1) := by
          calc 4 * ((2 * m + 1) * (Nat.choose (2 * m + 1) m) ^ 2)
              ≤ (2 * m + 3) * (2 * Nat.choose (2 * m + 1) m) ^ 2 := by nlinarith
            _ ≤ 4 * 4 ^ (2 * m + 1) := hbound
        exact Nat.le_of_mul_le_mul_left hmul4 (by omega)
    have hR : ((d : ℝ) * (d.choose (d / 2) : ℝ) ^ 2) ≤ (4 : ℝ) ^ d := by exact_mod_cast hnat
    simpa [mul_comm, show (2 : ℝ) ^ 2 = 4 by norm_num] using hR
  nlinarith [sq_nonneg ((d.choose (d / 2) : ℝ) * Real.sqrt (d : ℝ) - (2 : ℝ) ^ d),
    show (0 : ℝ) ≤ (d.choose (d / 2) : ℝ) * Real.sqrt (d : ℝ) by positivity,
    show (0 : ℝ) ≤ (2 : ℝ) ^ d by positivity]

/-- **Section 5.4 (hypercube treewidth upper bound)**: for every `d ≥ 1`,
`tw(Q_d) ≤ 2 · 2^d / √d`. -/
theorem treewidth_hypercubeGraph_le (d : ℕ) (hd : 1 ≤ d) :
    ((hypercubeGraph d).treewidth : ℝ) ≤ 2 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) := by
  have h1 : (hypercubeGraph d).treewidth ≤ 2 * d.choose (d / 2) :=
    (treewidth_hypercubeGraph_le_two_mul_choose d hd).trans (Nat.sub_le _ 1)
  have h1R : ((hypercubeGraph d).treewidth : ℝ) ≤ 2 * (d.choose (d / 2) : ℝ) := by exact_mod_cast h1
  have h2 := choose_middle_le_two_pow_div_sqrt d hd
  linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2),
    show 2 * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ)) = 2 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) by ring]

/-- **Section 5.4 (Hamming-graph treewidth upper bound for even `q = 2p`)**: for `d ≥ 1, p ≥ 1`,
`tw(K_{2p}^d) ≤ 2 · (2p)^d / √d`. -/
theorem treewidth_uniformHammingGraph_even_le (d p : ℕ) (hd : 1 ≤ d) (hp : 1 ≤ p) :
    ((uniformHammingGraph d (2 * p)).treewidth : ℝ) ≤
      2 * ((2 * p : ℕ) : ℝ) ^ d / Real.sqrt (d : ℝ) := by
  have hminor := uniformHammingGraph_isMinor_blowup_hypercubeGraph d p hp
  have htw1 : (uniformHammingGraph d (2 * p)).treewidth ≤
      (blowup (hypercubeGraph d) (p ^ d)).treewidth :=
    hminor.treewidth_le
  have htw2 : (blowup (hypercubeGraph d) (p ^ d)).treewidth + 1 ≤
      p ^ d * ((hypercubeGraph d).treewidth + 1) :=
    treewidth_blowup_le (hypercubeGraph d) (p ^ d) (Nat.one_le_pow d p hp)
  have htw3 : (hypercubeGraph d).treewidth + 1 ≤ 2 * d.choose (d / 2) := by
    have h := treewidth_hypercubeGraph_le_two_mul_choose d hd
    have hpos : 1 ≤ d.choose (d / 2) := Nat.choose_pos (Nat.div_le_self d 2)
    omega
  have hnat : (uniformHammingGraph d (2 * p)).treewidth ≤ p ^ d * (2 * d.choose (d / 2)) := by
    have : (blowup (hypercubeGraph d) (p ^ d)).treewidth + 1 ≤ p ^ d * (2 * d.choose (d / 2)) :=
      htw2.trans (Nat.mul_le_mul_left _ htw3)
    omega
  have hR : ((uniformHammingGraph d (2 * p)).treewidth : ℝ) ≤
      (p : ℝ) ^ d * (2 * (d.choose (d / 2) : ℝ)) := by exact_mod_cast hnat
  have hch := choose_middle_le_two_pow_div_sqrt d hd
  have hmul : (p : ℝ) ^ d * (2 * (d.choose (d / 2) : ℝ)) ≤
      (p : ℝ) ^ d * (2 * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hch (by norm_num)) (by positivity)
  refine hR.trans (hmul.trans ?_)
  have h2p : ((2 * p : ℕ) : ℝ) ^ d = (2 : ℝ) ^ d * (p : ℝ) ^ d := by
    push_cast; rw [mul_pow]
  rw [h2p]; ring_nf; exact le_rfl

end TreewidthUpper

/-! ### Part 2: Robertson–Seymour Balanced Separator to Vertex Boundary -/

section VertexBoundaryAndTreewidth

/-- **Robertson–Seymour Treewidth-to-Vertex-Boundary Lemma**: for every finite simple graph `G` on
`N = Fintype.card V` vertices, either `N ≤ 4 · (G.treewidth + 1)` OR there exists a vertex subset
`A : Finset V` with `N ≤ 4 · A.card`, `2 · A.card ≤ N`, and
`(vertexBoundary G A).card ≤ G.treewidth + 1`. -/
theorem exists_balanced_set_vertexBoundary_le_treewidth_add_one
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ 4 * (G.treewidth + 1) ∨
      ∃ A : Finset V,
        Fintype.card V ≤ 4 * A.card ∧
        2 * A.card ≤ Fintype.card V ∧
        (vertexBoundary G A).card ≤ G.treewidth + 1 := by
  classical
  -- Obtain a width-`G.treewidth` tree decomposition and find a `1/2`-balanced separator bag
  -- via Helly's subtree theorem (`IsTree.iInter_nonempty_of_preconnected`).
  obtain ⟨m, T, X, hTD, hbags⟩ := G.hasTreewidthLe_treewidth
  have hex_bag : ∃ t : Fin m,
      ∀ C : (G.induce (X t)ᶜ).ConnectedComponent,
        2 * (Subtype.val '' C.supp).toFinset.card ≤ Fintype.card V := by
    by_contra hnone
    push Not at hnone
    choose C hC using hnone
    let S (t : Fin m) : Set V := Subtype.val '' (C t).supp
    let F (t : Fin m) : Set (Fin m) := SimpleGraph.bagFiber X (S t)
    have hS_conn : ∀ t : Fin m, (G.induce (S t)).Preconnected := by
      intro t ⟨u, hu⟩ ⟨v, hv⟩
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu' hv'
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (hu'.trans hv'.symm)
      have hwalk : ∀ {a b : ↥(X t)ᶜ}
          (ha : (G.induce (X t)ᶜ).connectedComponentMk a = C t)
          (q : (G.induce (X t)ᶜ).Walk a b),
          (G.induce (S t)).Reachable
            ⟨a.1, ⟨a, (SimpleGraph.ConnectedComponent.mem_supp_iff (C t) a).mpr ha, rfl⟩⟩
            ⟨b.1, ⟨b, (SimpleGraph.ConnectedComponent.mem_supp_iff (C t) b).mpr
              ((SimpleGraph.ConnectedComponent.eq.mpr ⟨q⟩).symm.trans ha), rfl⟩⟩ := by
        intro a b ha q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy q' ih =>
          have hy : (G.induce (X t)ᶜ).connectedComponentMk y = C t :=
            (SimpleGraph.ConnectedComponent.eq.mpr ⟨hxy.toWalk⟩).symm.trans ha
          have hadjS : (G.induce (S t)).Adj
              ⟨x.1, ⟨x, (SimpleGraph.ConnectedComponent.mem_supp_iff (C t) x).mpr ha, rfl⟩⟩
              ⟨y.1, ⟨y, (SimpleGraph.ConnectedComponent.mem_supp_iff (C t) y).mpr hy, rfl⟩⟩ := hxy
          exact hadjS.reachable.trans (ih hy)
      exact hwalk hu' p
    have hF_conn : ∀ t : Fin m, (T.induce (F t)).Preconnected :=
      fun t => hTD.preconnected_bagFiber (hS_conn t)
    have hF_inter : ∀ t₁ t₂ : Fin m, (F t₁ ∩ F t₂).Nonempty := by
      intro t₁ t₂
      refine hTD.bagFiber_inter_nonempty (Or.inl ?_)
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint (S t₁).toFinset (S t₂).toFinset := by
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        have : v ∈ S t₁ ∩ S t₂ := ⟨Set.mem_toFinset.mp hv₁, Set.mem_toFinset.mp hv₂⟩
        rw [hempty] at this
        exact this
      have hunion_le : ((S t₁).toFinset ∪ (S t₂).toFinset).card ≤ Fintype.card V :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj] at hunion_le
      have h1 := hC t₁
      have h2 := hC t₂
      dsimp only [S] at hunion_le
      omega
    obtain ⟨t₀, ht₀⟩ := hTD.isTree.iInter_nonempty_of_preconnected hF_conn hF_inter
    have ht₀_self : t₀ ∈ F t₀ := Set.mem_iInter.mp ht₀ t₀
    obtain ⟨v, hvX, hvS⟩ := ht₀_self
    obtain ⟨v', _, rfl⟩ := hvS
    exact v'.2 hvX
  obtain ⟨t₀, ht₀⟩ := hex_bag
  let S : Set V := X t₀
  let Sf : Finset V := S.toFinset
  have hSf_card : Sf.card ≤ G.treewidth + 1 := by
    have h := (hbags t₀).2
    simpa [Sf, S, Set.ncard_eq_toFinset_card'] using h
  by_cases hSbig : Fintype.card V ≤ 4 * Sf.card
  · left; omega
  right
  -- Every connected component `C` of `G - S` has size `≤ N / 2`.
  let compSet (C : (G.induce Sᶜ).ConnectedComponent) : Finset V :=
    (Subtype.val '' C.supp).toFinset
  have hcomp_card : ∀ C, 2 * (compSet C).card ≤ Fintype.card V := fun C => ht₀ C
  -- Every union of components has its vertex boundary contained in `Sf`!
  have hbd_sub : ∀ (ℱ : Finset (G.induce Sᶜ).ConnectedComponent),
      vertexBoundary G (ℱ.biUnion compSet) ⊆ Sf := by
    intro ℱ v hv
    rw [mem_vertexBoundary_iff] at hv
    obtain ⟨hv_not, u, hu, huv⟩ := hv
    by_contra hvS
    have hvSc : v ∈ Sᶜ := fun h => hvS (Set.mem_toFinset.mpr h)
    obtain ⟨C, hCℱ, huC⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨u', hu'C, rfl⟩ := Set.mem_toFinset.mp huC
    have hadj_ind : (G.induce Sᶜ).Adj u' ⟨v, hvSc⟩ := huv
    have hvC : ⟨v, hvSc⟩ ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu'C ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr ⟨hadj_ind.toWalk⟩).symm.trans hu'C
    have hv_in : v ∈ ℱ.biUnion compSet :=
      Finset.mem_biUnion.mpr ⟨C, hCℱ, Set.mem_toFinset.mpr ⟨⟨v, hvSc⟩, hvC, rfl⟩⟩
    exact hv_not hv_in
  -- Check whether any single component already has `N ≤ 4 * |C|`.
  by_cases hex : ∃ C : (G.induce Sᶜ).ConnectedComponent, Fintype.card V ≤ 4 * (compSet C).card
  · obtain ⟨C, hC⟩ := hex
    refine ⟨compSet C, hC, hcomp_card C, ?_⟩
    have hsub : vertexBoundary G (compSet C) ⊆ Sf := by
      simpa using hbd_sub {C}
    exact (Finset.card_le_card hsub).trans hSf_card
  · push Not at hex
    -- Every component has `4 * |C| < N`, and the union of ALL components is `Sfᶜ` with `4 * |Sfᶜ| >
    -- 3N`.
    have : Fintype (G.induce Sᶜ).ConnectedComponent :=
      Fintype.ofFinite (G.induce Sᶜ).ConnectedComponent
    let allC : Finset (G.induce Sᶜ).ConnectedComponent := Finset.univ
    have hdisj : (allC : Set (G.induce Sᶜ).ConnectedComponent).PairwiseDisjoint compSet := by
      intro C₁ _ C₂ _ hne
      change Disjoint (compSet C₁) (compSet C₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨u₁, hu₁, rfl⟩ := Set.mem_toFinset.mp hv₁
      obtain ⟨u₂, hu₂, hEq⟩ := Set.mem_toFinset.mp hv₂
      have hu : u₁ = u₂ := Subtype.ext hEq.symm
      subst hu
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu₁ hu₂
      exact hne (hu₁.symm.trans hu₂)
    have huniv : allC.biUnion compSet = Sfᶜ := by
      ext v
      simp only [Finset.mem_biUnion, allC, Finset.mem_univ, true_and, compSet, Set.mem_toFinset,
        Set.mem_image, Finset.mem_compl, Sf]
      constructor
      · rintro ⟨C, u, _, rfl⟩; exact u.2
      · intro hv
        refine ⟨(G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩, ?_, rfl⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    -- Choose a minimal subset `ℱ ⊆ allC` with `Fintype.card V ≤ 4 * (ℱ.biUnion compSet).card`!
    have hall_big : Fintype.card V ≤ 4 * (allC.biUnion compSet).card := by
      rw [huniv, Finset.card_compl]; omega
    have hmin_ex : ∃ n : ℕ, ∃ ℱ : Finset (G.induce Sᶜ).ConnectedComponent,
        ℱ.card = n ∧ Fintype.card V ≤ 4 * (ℱ.biUnion compSet).card :=
      ⟨allC.card, allC, rfl, hall_big⟩
    let n0 := Nat.find hmin_ex
    obtain ⟨ℱ, hℱcard, hℱbig⟩ := Nat.find_spec hmin_ex
    have hℱne : ℱ.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp only [Finset.biUnion_empty, Finset.card_empty, mul_zero] at hℱbig
      -- If `Fintype.card V = 0`, `hSbig` was already true!
      omega
    obtain ⟨C0, hC0⟩ := hℱne
    let ℱ' := ℱ.erase C0
    have hℱ'_small : 4 * (ℱ'.biUnion compSet).card < Fintype.card V := by
      by_contra hge
      push Not at hge
      have hcard' : ℱ'.card < n0 := by
        change ℱ'.card < Nat.find hmin_ex
        rw [← hℱcard]; exact Finset.card_erase_lt_of_mem hC0
      exact Nat.find_min hmin_ex hcard' ⟨ℱ', rfl, hge⟩
    have hunion_eq : ℱ.biUnion compSet = ℱ'.biUnion compSet ∪ compSet C0 := by
      have : ℱ = insert C0 ℱ' := (Finset.insert_erase hC0).symm
      conv_lhs => rw [this, Finset.biUnion_insert, Finset.union_comm]
    have hcard_le : (ℱ.biUnion compSet).card ≤ (ℱ'.biUnion compSet).card + (compSet C0).card := by
      rw [hunion_eq]; exact Finset.card_union_le _ _
    have hC0_small := hex C0
    refine ⟨ℱ.biUnion compSet, hℱbig, by omega, (Finset.card_le_card (hbd_sub ℱ)).trans hSf_card⟩

end VertexBoundaryAndTreewidth

/-! ### Part 3: Harper's Vertex Isoperimetric Theorem for $Q_d$ -/

section TreewidthLowerAndSeparation

/-- Exact binomial variance identity: `∑_{j=0}^d (2j - d)^2 · C(d, j) = d · 2^d` (stated in `ℤ`
so subtraction is exact). -/
theorem sum_sq_sub_choose (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), ((2 * (j : ℤ) - (d : ℤ)) ^ 2) * (d.choose j : ℤ) =
      (d : ℤ) * 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    -- Use Pascal's rule `C(d+1, j) = C(d, j-1) + C(d, j)` (summing over `j ∈ range (d+1)` shifted):
    have hsplit : ∑ j ∈ Finset.range (d + 2),
          ((2 * (j : ℤ) - ((d + 1 : ℕ) : ℤ)) ^ 2) * ((d + 1).choose j : ℤ) =
        ∑ j ∈ Finset.range (d + 1),
          (((2 * (j : ℤ) - (d : ℤ) - 1) ^ 2 + (2 * (j : ℤ) - (d : ℤ) + 1) ^ 2)) *
            (d.choose j : ℤ) := by
      -- Split `j = 0`, `1 ≤ j ≤ d`, `j = d + 1` via `Finset.sum_range_succ'` and
      -- `Finset.sum_range_succ`!
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, zero_sub]
      have hmid : ∑ k ∈ Finset.range (d + 1),
            (2 * ((k + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ)) ^ 2 * ((d + 1).choose (k + 1) : ℤ) =
          ∑ k ∈ Finset.range (d + 1),
            (2 * (k : ℤ) - (d : ℤ) + 1) ^ 2 * (d.choose k : ℤ) +
          ∑ k ∈ Finset.range (d + 1),
            (2 * (k : ℤ) - (d : ℤ) + 1) ^ 2 * (d.choose (k + 1) : ℤ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]; push_cast; ring
      rw [hmid]
      -- Reindex `∑_{k=0}^d ... * C(d, k+1)` plus the `j = 0` term!
      have hshift : ∑ k ∈ Finset.range (d + 1),
            (2 * (k : ℤ) - (d : ℤ) + 1) ^ 2 * (d.choose (k + 1) : ℤ) +
            (-((d + 1 : ℕ) : ℤ)) ^ 2 =
          ∑ j ∈ Finset.range (d + 1),
            (2 * (j : ℤ) - (d : ℤ) - 1) ^ 2 * (d.choose j : ℤ) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d),
          Nat.cast_zero, mul_zero, add_zero]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, zero_sub]
        have h1 : (-(d : ℤ) - 1) ^ 2 = (-((d + 1 : ℕ) : ℤ)) ^ 2 := by push_cast; ring
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      have hcomb : ∑ j ∈ Finset.range (d + 1),
            ((2 * (j : ℤ) - (d : ℤ) - 1) ^ 2 + (2 * (j : ℤ) - (d : ℤ) + 1) ^ 2) *
              (d.choose j : ℤ) =
          ∑ j ∈ Finset.range (d + 1), (2 * (j : ℤ) - (d : ℤ) - 1) ^ 2 * (d.choose j : ℤ) +
          ∑ j ∈ Finset.range (d + 1), (2 * (j : ℤ) - (d : ℤ) + 1) ^ 2 * (d.choose j : ℤ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hsplit]
    have hsum_choose : ∑ j ∈ Finset.range (d + 1), (d.choose j : ℤ) = 2 ^ d := by
      exact_mod_cast Nat.sum_range_choose d
    have hsimp : ∑ j ∈ Finset.range (d + 1),
          ((2 * (j : ℤ) - (d : ℤ) - 1) ^ 2 + (2 * (j : ℤ) - (d : ℤ) + 1) ^ 2) *
            (d.choose j : ℤ) =
        2 * (∑ j ∈ Finset.range (d + 1), (2 * (j : ℤ) - (d : ℤ)) ^ 2 * (d.choose j : ℤ)) +
        2 * (∑ j ∈ Finset.range (d + 1), (d.choose j : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsimp, ih, hsum_choose, pow_succ]
    push_cast; ring

/-- Tail bound from Chebyshev on `Bin(d, 1/2)`: for every `d ≥ 1`,
`8 · ∑_{j : 2j ≤ d ∧ 4d ≤ (d - 2j)^2} C(d, j) ≤ 2^d`. -/
theorem sum_choose_lower_tail_le (d : ℕ) (hd : 1 ≤ d) :
    8 * ∑ j ∈ (Finset.range (d + 1)).filter (fun j => 2 * j ≤ d ∧ 4 * d ≤ (d - 2 * j) ^ 2),
        d.choose j ≤ 2 ^ d := by
  let L := (Finset.range (d + 1)).filter (fun j => 2 * j ≤ d ∧ 4 * d ≤ (d - 2 * j) ^ 2)
  let R := (Finset.range (d + 1)).filter (fun j => d < 2 * j ∧ 4 * d ≤ (2 * j - d) ^ 2)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2.1
    have := (Finset.mem_filter.mp h2).2.1
    omega
  have hLR_eq : ∑ j ∈ L, d.choose j = ∑ j ∈ R, d.choose j := by
    refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjr, hle, hsq⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range] at hjr
      have hlt : 2 * j < d := by
        by_contra hge
        have heq : d - 2 * j = 0 := by omega
        rw [heq] at hsq; simp at hsq; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      rwa [show 2 * (d - j) - d = d - 2 * j by omega]
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      omega
    · intro k hk
      obtain ⟨hkr, hgt, hsq⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hkr
      refine ⟨d - k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩,
        by omega⟩
      rwa [show d - 2 * (d - k) = 2 * k - d by omega]
    · intro j hj
      have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact (Nat.choose_symm (by omega)).symm
  have hvarZ := sum_sq_sub_choose d
  have hsub : L ∪ R ⊆ Finset.range (d + 1) :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hleZ : (4 * (d : ℤ)) * ∑ j ∈ L ∪ R, (d.choose j : ℤ) ≤ (d : ℤ) * 2 ^ d := by
    rw [← hvarZ, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rcases Finset.mem_union.mp hj with hL | hR
    · obtain ⟨_, hle, hsq⟩ := Finset.mem_filter.mp hL
      have h1 : (4 * (d : ℤ)) ≤ ((d - 2 * j : ℕ) : ℤ) ^ 2 := by exact_mod_cast hsq
      have h2 : ((d - 2 * j : ℕ) : ℤ) = (d : ℤ) - 2 * (j : ℤ) := by omega
      rw [h2] at h1
      have h3 : (2 * (j : ℤ) - (d : ℤ)) ^ 2 = ((d : ℤ) - 2 * (j : ℤ)) ^ 2 := by ring
      linarith
    · obtain ⟨_, hgt, hsq⟩ := Finset.mem_filter.mp hR
      have h1 : (4 * (d : ℤ)) ≤ ((2 * j - d : ℕ) : ℤ) ^ 2 := by exact_mod_cast hsq
      have h2 : ((2 * j - d : ℕ) : ℤ) = 2 * (j : ℤ) - (d : ℤ) := by omega
      rw [h2] at h1; exact h1
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr (by omega)
  have h4le : 4 * ∑ j ∈ L ∪ R, (d.choose j : ℤ) ≤ 2 ^ d := by
    nlinarith
  have h4nat : 4 * ∑ j ∈ L ∪ R, d.choose j ≤ 2 ^ d := by exact_mod_cast h4le
  rw [Finset.sum_union hdisj, ← hLR_eq] at h4nat
  change 8 * ∑ j ∈ L, d.choose j ≤ 2 ^ d
  omega

/-- Central binomial lower bound from Chebyshev: for every `d ≥ 1`,
`(2 : ℝ)^d / (4 * Real.sqrt d) ≤ d.choose (d / 2)`. -/
theorem choose_middle_ge_two_pow_div_four_sqrt (d : ℕ) (hd : 1 ≤ d) :
    (2 : ℝ) ^ d / (4 * Real.sqrt (d : ℝ)) ≤ (d.choose (d / 2) : ℝ) := by
  let L := (Finset.range (d + 1)).filter (fun j => 2 * j ≤ d ∧ 4 * d ≤ (d - 2 * j) ^ 2)
  let R := (Finset.range (d + 1)).filter (fun j => d < 2 * j ∧ 4 * d ≤ (2 * j - d) ^ 2)
  let M := (Finset.range (d + 1)).filter (fun j =>
    (2 * j ≤ d ∧ (d - 2 * j) ^ 2 < 4 * d) ∨ (d < 2 * j ∧ (2 * j - d) ^ 2 < 4 * d))
  have hL8 : 8 * ∑ j ∈ L, d.choose j ≤ 2 ^ d := sum_choose_lower_tail_le d hd
  have hLR : ∑ j ∈ L, d.choose j = ∑ j ∈ R, d.choose j := by
    refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjr, hle, hsq⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range] at hjr
      have hlt : 2 * j < d := by
        by_contra hge
        have heq : d - 2 * j = 0 := by omega
        rw [heq] at hsq; simp at hsq; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      rwa [show 2 * (d - j) - d = d - 2 * j by omega]
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      omega
    · intro k hk
      obtain ⟨hkr, hgt, hsq⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hkr
      refine ⟨d - k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩,
        by omega⟩
      rwa [show d - 2 * (d - k) = 2 * k - d by omega]
    · intro j hj
      have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact (Nat.choose_symm (by omega)).symm
  have hpart : Finset.range (d + 1) = M ∪ (L ∪ R) := by
    ext j; simp only [M, L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      by_cases h : 2 * j ≤ d
      · by_cases hs : (d - 2 * j) ^ 2 < 4 * d
        · exact Or.inl ⟨hj, Or.inl ⟨h, hs⟩⟩
        · exact Or.inr (Or.inl ⟨hj, h, by omega⟩)
      · by_cases hs : (2 * j - d) ^ 2 < 4 * d
        · exact Or.inl ⟨hj, Or.inr ⟨by omega, hs⟩⟩
        · exact Or.inr (Or.inr ⟨hj, by omega, by omega⟩)
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj1 : Disjoint M (L ∪ R) := by
    rw [Finset.disjoint_left]; intro j hM hLR'
    have hm := (Finset.mem_filter.mp hM).2
    rcases Finset.mem_union.mp hLR' with hL | hR
    · have hl := (Finset.mem_filter.mp hL).2
      rcases hm with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> omega
    · have hr := (Finset.mem_filter.mp hR).2
      rcases hm with ⟨hle, _⟩ | ⟨_, hlt⟩ <;> omega
  have hdisj2 : Disjoint L R := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  have hsum_all : ∑ j ∈ Finset.range (d + 1), d.choose j = 2 ^ d := Nat.sum_range_choose d
  have hsum_M : 3 * 2 ^ d ≤ 4 * ∑ j ∈ M, d.choose j := by
    rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2, ← hLR] at hsum_all
    omega
  -- Bound `∑_{j ∈ M} C(d, j) ≤ M.card * C(d, d / 2)`!
  have hM_sum_le : ∑ j ∈ M, d.choose j ≤ M.card * d.choose (d / 2) := by
    calc ∑ j ∈ M, d.choose j
        ≤ ∑ _j ∈ M, d.choose (d / 2) := Finset.sum_le_sum fun j _ => Nat.choose_le_middle j d
      _ = M.card * d.choose (d / 2) := by rw [Finset.sum_const, smul_eq_mul]
  -- Bound `M.card ≤ 3 * √d` (in `ℝ`)!
  have hM_card : (M.card : ℝ) ≤ 3 * Real.sqrt (d : ℝ) := by
    by_cases hMne : M.Nonempty
    · obtain ⟨jmin, hjmin, hmin⟩ := Finset.exists_min_image M id hMne
      obtain ⟨jmax, hjmax, hmax⟩ := Finset.exists_max_image M id hMne
      have hsub : M ⊆ Finset.Icc jmin jmax := fun j hj =>
        Finset.mem_Icc.mpr ⟨hmin j hj, hmax j hj⟩
      have hcard_le : M.card ≤ jmax - jmin + 1 := by
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h1
        have hjle : jmin ≤ jmax := hmin jmax hjmax
        omega
      have hbound_j : ∀ j ∈ M, |(2 * (j : ℝ) - (d : ℝ))| ≤ 2 * Real.sqrt (d : ℝ) := by
        intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        have hsq : (2 * (j : ℝ) - (d : ℝ)) ^ 2 ≤ (2 * Real.sqrt (d : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          rcases hlt with ⟨hle, h1⟩ | ⟨hgt, h1⟩
          · have h1R : ((d - 2 * j : ℕ) : ℝ) ^ 2 ≤ 4 * (d : ℝ) := by exact_mod_cast le_of_lt h1
            have h2R : ((d - 2 * j : ℕ) : ℝ) = (d : ℝ) - 2 * (j : ℝ) := by
              rw [Nat.cast_sub hle]; push_cast; ring
            rw [h2R] at h1R
            nlinarith
          · have h1R : ((2 * j - d : ℕ) : ℝ) ^ 2 ≤ 4 * (d : ℝ) := by exact_mod_cast le_of_lt h1
            have h2R : ((2 * j - d : ℕ) : ℝ) = 2 * (j : ℝ) - (d : ℝ) := by
              rw [Nat.cast_sub (le_of_lt hgt)]; push_cast; ring
            rw [h2R] at h1R
            nlinarith
        exact abs_le_of_sq_le_sq hsq (by positivity)
      have hmin_b := hbound_j jmin hjmin
      have hmax_b := hbound_j jmax hjmax
      rw [abs_le] at hmin_b hmax_b
      have hdiff : ((jmax : ℝ) - (jmin : ℝ)) ≤ 2 * Real.sqrt (d : ℝ) := by linarith
      have hjle : jmin ≤ jmax := hmin jmax hjmax
      have hcardR : (M.card : ℝ) ≤ ((jmax : ℝ) - (jmin : ℝ)) + 1 := by
        have h1 : (M.card : ℝ) ≤ ((jmax - jmin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        rw [Nat.cast_add, Nat.cast_sub hjle, Nat.cast_one] at h1
        exact h1
      have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hMne
      rw [hMne, Finset.card_empty, Nat.cast_zero]; positivity
  have hsq_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [div_le_iff₀ (show (0 : ℝ) < 4 * Real.sqrt (d : ℝ) by positivity)]
  have h1 : 3 * (2 : ℝ) ^ d ≤ 4 * ((M.card : ℝ) * (d.choose (d / 2) : ℝ)) := by
    have : 3 * 2 ^ d ≤ 4 * (M.card * d.choose (d / 2)) :=
      hsum_M.trans (Nat.mul_le_mul_left 4 hM_sum_le)
    exact_mod_cast this
  have h2 : (M.card : ℝ) * (d.choose (d / 2) : ℝ) ≤
      (3 * Real.sqrt (d : ℝ)) * (d.choose (d / 2) : ℝ) :=
    mul_le_mul_of_nonneg_right hM_card (Nat.cast_nonneg _)
  nlinarith

/-- Near-central binomial lower bound: for every `d ≥ 1` and `r ≤ d / 2` with `(d - 2r)^2 < 4d`,
`Real.exp (-8) / 4 * (2 : ℝ)^d / Real.sqrt d ≤ d.choose r`. -/
theorem choose_near_middle_ge (d r : ℕ) (hd : 1 ≤ d) (hr : 2 * r ≤ d)
    (hnear : (d - 2 * r) ^ 2 < 4 * d) :
    Real.exp (-8) / 4 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤ (d.choose r : ℝ) := by
  by_cases hd16 : d < 16
  · -- For `1 ≤ d < 16`, `C(d, r) ≥ 1` and `exp(-8) / 4 * 2^d / √d ≤ exp(-8) * 2^13 ≤ 1`!
    have hch1 : (1 : ℝ) ≤ (d.choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    refine le_trans ?_ hch1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
    have h2le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (15 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hexp1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hexp8 : (65 / 24 : ℝ) ^ 8 ≤ Real.exp 8 := by
      calc (65 / 24 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) hexp1 8
        _ = Real.exp (8 * 1) := (Real.exp_nat_mul 1 8).symm
        _ = Real.exp 8 := by norm_num
    have hdiv_le : (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤ 4 * (65 / 24 : ℝ) ^ 8 := by
      by_cases hd9 : d < 9
      · have h2 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (8 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h1 : (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ d := div_le_self (by positivity) hsq1
        refine h1.trans (h2.trans ?_); norm_num
      · have hsq3 : (3 : ℝ) ≤ Real.sqrt (d : ℝ) := by
          have h9 : (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          rw [h9]
          exact Real.sqrt_le_sqrt (by exact_mod_cast show 3 ^ 2 ≤ d by omega)
        have h1 : (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) / 3 :=
          div_le_div₀ (by positivity) h2le (by norm_num) hsq3
        refine h1.trans ?_; norm_num
    rw [Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    have hpos : (0 : ℝ) < Real.exp 8 := Real.exp_pos 8
    have h4 : (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤ 4 * Real.exp 8 := hdiv_le.trans (by linarith)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))] at h4
    have hsq_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have h5 : (Real.exp 8)⁻¹ * (4 : ℝ)⁻¹ * (2 : ℝ) ^ d * (Real.sqrt (d : ℝ))⁻¹ ≤ 1 := by
      have : (Real.exp 8)⁻¹ * (4 : ℝ)⁻¹ * (2 : ℝ) ^ d * (Real.sqrt (d : ℝ))⁻¹ =
          (2 : ℝ) ^ d / (4 * Real.exp 8 * Real.sqrt (d : ℝ)) := by field_simp
      rw [this, div_le_one (by positivity)]
      linarith
    linarith
  · -- `d ≥ 16`: compare `C(d, d/2) / C(d, r) ≤ exp(8)`!
    push Not at hd16
    have hr_le : r ≤ d / 2 := by omega
    have hr_ge : d ≤ 4 * r := by
      by_contra hlt
      have hgt : d + 1 ≤ 2 * (d - 2 * r) := by omega
      have hsq1 : (d + 1) ^ 2 ≤ (2 * (d - 2 * r)) ^ 2 := Nat.pow_le_pow_left hgt 2
      have hsq2 : (2 * (d - 2 * r)) ^ 2 = 4 * (d - 2 * r) ^ 2 := by ring
      have hsq3 : 4 * (d - 2 * r) ^ 2 < 16 * d := by omega
      nlinarith
    -- Induction on `k = d / 2 - r`: `C(d, r + k) ≤ (1 + 8 / √d)^k * C(d, r)`!
    have hstep : ∀ k : ℕ, r + k ≤ d / 2 →
        (d.choose (r + k) : ℝ) ≤ (1 + 8 / Real.sqrt (d : ℝ)) ^ k * (d.choose r : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        have hrec := Nat.choose_succ_right_eq d (r + k)
        have hrecR : (d.choose (r + k + 1) : ℝ) * ((r + k + 1 : ℕ) : ℝ) =
            (d.choose (r + k) : ℝ) * ((d - (r + k) : ℕ) : ℝ) := by exact_mod_cast hrec
        have hratio : ((d - (r + k) : ℕ) : ℝ) / ((r + k + 1 : ℕ) : ℝ) ≤
            1 + 8 / Real.sqrt (d : ℝ) := by
          have hpos_den : (0 : ℝ) < ((r + k + 1 : ℕ) : ℝ) := by positivity
          have hsq_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by positivity)
          rw [div_le_iff₀ hpos_den]
          have hdiff_le : ((d - (r + k) : ℕ) : ℝ) - ((r + k + 1 : ℕ) : ℝ) ≤
            2 * Real.sqrt (d : ℝ) := by
            have hle1 : r + k ≤ d := by omega
            rw [Nat.cast_sub hle1]
            have h1 : ((d - 2 * r : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
              have hsq : ((d - 2 * r : ℕ) : ℝ) ^ 2 ≤ (2 * Real.sqrt (d : ℝ)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
                exact_mod_cast le_of_lt hnear
              exact le_of_sq_le_sq hsq (by positivity)
            rw [Nat.cast_sub hr] at h1
            push_cast at h1 ⊢
            linarith
          have hden_ge : (d : ℝ) / 4 ≤ ((r + k + 1 : ℕ) : ℝ) := by
            have h1 : (d : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hr_ge
            push_cast; linarith
          have hmul_ge : 2 * Real.sqrt (d : ℝ) ≤
              (8 / Real.sqrt (d : ℝ)) * ((r + k + 1 : ℕ) : ℝ) := by
            have h1 : (8 / Real.sqrt (d : ℝ)) * ((d : ℝ) / 4) = 2 * Real.sqrt (d : ℝ) := by
              have hne : Real.sqrt (d : ℝ) ≠ 0 := hsq_pos.ne'
              have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
                Real.mul_self_sqrt (Nat.cast_nonneg d)
              calc (8 / Real.sqrt (d : ℝ)) * ((d : ℝ) / 4)
                  = 2 * ((Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) / Real.sqrt (d : ℝ)) := by
                      rw [hsq]; ring
                _ = 2 * Real.sqrt (d : ℝ) := by rw [mul_div_cancel_right₀ _ hne]
            rw [← h1]
            exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
          linarith
        have hch_next : (d.choose (r + k + 1) : ℝ) ≤
            (1 + 8 / Real.sqrt (d : ℝ)) * (d.choose (r + k) : ℝ) := by
          have hpos_den : (0 : ℝ) < ((r + k + 1 : ℕ) : ℝ) := by positivity
          have h1 : (d.choose (r + k + 1) : ℝ) =
              (d.choose (r + k) : ℝ) * ((d - (r + k) : ℕ) : ℝ) / ((r + k + 1 : ℕ) : ℝ) := by
            rw [eq_div_iff hpos_den.ne']; exact hrecR
          rw [h1, mul_div_assoc, mul_comm (1 + 8 / Real.sqrt (d : ℝ))]
          exact mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
        have hih := ihk (by omega)
        calc (d.choose (r + (k + 1)) : ℝ)
            = (d.choose (r + k + 1) : ℝ) := by rw [Nat.add_assoc]
          _ ≤ (1 + 8 / Real.sqrt (d : ℝ)) * (d.choose (r + k) : ℝ) := hch_next
          _ ≤ (1 + 8 / Real.sqrt (d : ℝ)) * ((1 + 8 / Real.sqrt (d : ℝ)) ^ k * (d.choose r : ℝ)) :=
              mul_le_mul_of_nonneg_left hih (by positivity)
          _ = (1 + 8 / Real.sqrt (d : ℝ)) ^ (k + 1) * (d.choose r : ℝ) := by rw [pow_succ']; ring
    set k := d / 2 - r
    have hk_le : (k : ℝ) ≤ Real.sqrt (d : ℝ) := by
      have h2k : 2 * k ≤ d - 2 * r := by omega
      have hsq : ((2 * k : ℕ) : ℝ) ^ 2 ≤ (2 * Real.sqrt (d : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        have : (2 * k) ^ 2 ≤ (d - 2 * r) ^ 2 := Nat.pow_le_pow_left h2k 2
        exact_mod_cast le_trans this (le_of_lt hnear)
      have h2kR : ((2 * k : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := le_of_sq_le_sq hsq (by positivity)
      push_cast at h2kR; linarith
    have hpow_le : (1 + 8 / Real.sqrt (d : ℝ)) ^ k ≤ Real.exp 8 := by
      calc (1 + 8 / Real.sqrt (d : ℝ)) ^ k
          ≤ (Real.exp (8 / Real.sqrt (d : ℝ))) ^ k := by
            refine pow_le_pow_left₀ (by positivity) ?_ k
            linarith [Real.add_one_le_exp (8 / Real.sqrt (d : ℝ))]
        _ = Real.exp ((k : ℝ) * (8 / Real.sqrt (d : ℝ))) := (Real.exp_nat_mul _ k).symm
        _ ≤ Real.exp 8 := by
            refine Real.exp_le_exp.mpr ?_
            have hsq_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by positivity)
            rw [mul_div_assoc', div_le_iff₀ hsq_pos]
            linarith
    have hmid_le : (d.choose (d / 2) : ℝ) ≤ Real.exp 8 * (d.choose r : ℝ) := by
      have h := hstep k (by omega)
      rw [show r + k = d / 2 by omega] at h
      exact h.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
    have hmid_ge := choose_middle_ge_two_pow_div_four_sqrt d hd
    have hexp_pos : (0 : ℝ) < Real.exp 8 := Real.exp_pos 8
    have h1 : Real.exp (-8) * (d.choose (d / 2) : ℝ) ≤ (d.choose r : ℝ) := by
      rw [Real.exp_neg]
      have := mul_le_mul_of_nonneg_left hmid_le (inv_nonneg.mpr hexp_pos.le)
      rwa [inv_mul_cancel_left₀ hexp_pos.ne'] at this
    refine le_trans ?_ h1
    have h2 : Real.exp (-8) * ((2 : ℝ) ^ d / (4 * Real.sqrt (d : ℝ))) ≤
        Real.exp (-8) * (d.choose (d / 2) : ℝ) :=
      mul_le_mul_of_nonneg_left hmid_ge (Real.exp_pos (-8)).le
    refine le_trans ?_ h2
    have : Real.exp (-8) / 4 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) =
        Real.exp (-8) * ((2 : ℝ) ^ d / (4 * Real.sqrt (d : ℝ))) := by ring
    rw [this]

private lemma fiber_card_le_wt {d : ℕ} (y : Fin d → Bool) (r : ℕ) (hyr1 : hammingWeight y = r + 1)
    (A_r U E : Finset _)
    (hE_eq : E = (A_r ×ˢ U).filter fun p : (Fin d → Bool) × (Fin d → Bool) =>
      (hypercubeGraph d).Adj p.1 p.2)
    (hAr_wt : ∀ x ∈ A_r, hammingWeight x = r) :
    (E.filter fun p => p.2 = y).card ≤ r + 1 := by
  classical
  rw [← hyr1]
  change (E.filter fun p => p.2 = y).card ≤
    (Finset.univ.filter fun i : Fin d => y i = true).card
  refine Finset.card_le_card_of_injOn
    (fun p : (Fin d → Bool) × (Fin d → Bool) =>
      if h : (hypercubeGraph d).Adj p.1 p.2 then h.choose else ⟨0, by
        cases h0 : d
        · subst h0; simp [hammingWeight_eq] at hyr1
        · omega⟩) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe] at hp ⊢
    obtain ⟨hpE, hpy⟩ := Finset.mem_filter.mp hp
    rw [hE_eq] at hpE
    obtain ⟨hpprod, hadj⟩ := Finset.mem_filter.mp hpE
    have hxAr := (Finset.mem_product.mp hpprod).1
    have hxr : hammingWeight p.1 = r := hAr_wt p.1 hxAr
    simp only [hadj, ↓reduceDIte]
    set i := hadj.choose
    have hispec := hadj.choose_spec
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases hxi : p.1 i <;> cases hyi : p.2 i
    · exact (hispec.1 (hxi.trans hyi.symm)).elim
    · rw [← hpy]; exact hyi
    · have hs : (Finset.univ.filter fun j => p.1 j = true) =
          insert i (Finset.univ.filter fun j => p.2 j = true) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hj : j = i
        · subst hj; simp [hxi, hyi]
        · simp [hj, hispec.2 j hj]
      have hnot : i ∉ Finset.univ.filter fun j => p.2 j = true := by simp [hyi]
      have hwt : hammingWeight p.1 = hammingWeight p.2 + 1 := by
        simp only [hammingWeight_eq, hs, Finset.card_insert_of_notMem hnot]
      rw [hpy] at hwt; omega
    · exact (hispec.1 (hxi.trans hyi.symm)).elim
  · intro p₁ hp₁ p₂ hp₂ hEq
    rw [Finset.mem_coe] at hp₁ hp₂
    obtain ⟨hpE1, hpy1⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hpE2, hpy2⟩ := Finset.mem_filter.mp hp₂
    rw [hE_eq] at hpE1 hpE2
    have hadj1 := (Finset.mem_filter.mp hpE1).2
    have hadj2 := (Finset.mem_filter.mp hpE2).2
    simp only [hadj1, hadj2, ↓reduceDIte] at hEq
    set i := hadj1.choose
    have hs1 := hadj1.choose_spec
    have hs2 := hadj2.choose_spec
    have hs2' : p₂.1 i ≠ p₂.2 i ∧ ∀ j : Fin d, j ≠ i → p₂.1 j = p₂.2 j :=
      hEq ▸ hs2
    refine Prod.ext (funext fun j => ?_) (hpy1.trans hpy2.symm)
    by_cases hj : j = i
    · rw [hj]
      have hy1i : p₁.2 i = y i := congrFun hpy1 i
      have hy2i : p₂.2 i = y i := congrFun hpy2 i
      have hne1 : p₁.1 i ≠ p₁.2 i := hs1.1
      have hne2 : p₂.1 i ≠ p₂.2 i := hs2'.1
      cases h1 : p₁.1 i <;> cases h2 : p₂.1 i <;> cases hy : y i <;>
        simp_all only [ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
          not_true_eq_false]
    · have h1 := hs1.2 j hj
      have h2 := hs2'.2 j hj
      rw [h1, h2, hpy1, hpy2]

/-- **Vertex boundary lower bound for balanced simplicial initial segments**: for `d ≥ 2` and
`2^d / 4 ≤ m ≤ 2^d / 2` (stated as `2^d ≤ 4m ∧ 2m ≤ 2^d`),
`Real.exp (-8) / 8 * 2^d / √d ≤ (vertexBoundary (hypercubeGraph d) (simplicialInit d m)).card`. -/
theorem vertexBoundary_simplicialInit_ge (d m : ℕ) (hd : 2 ≤ d)
    (hlo : 2 ^ d ≤ 4 * m) (hhi : 2 * m ≤ 2 ^ d) :
    Real.exp (-8) / 8 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤
      ((vertexBoundary (hypercubeGraph d) (simplicialInit d m)).card : ℝ) := by
  let I := simplicialInit d m
  have hm_le : m ≤ 2 ^ d := by omega
  have hIcard : I.card = m := card_simplicialInit d m hm_le
  have hIne : I.Nonempty := Finset.card_pos.mp (by
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    omega)
  obtain ⟨xmax, hxmax_I, hxmax_max⟩ := Finset.exists_max_image I simplicialRank hIne
  let r := hammingWeight xmax
  have hsub_lt : ∀ z : Fin d → Bool, hammingWeight z < r → z ∈ I := fun z hz =>
    mem_simplicialInit_downward hxmax_I (Or.inl hz)
  have hsub_le : ∀ z ∈ I, hammingWeight z ≤ r := by
    intro z hz
    by_contra hgt
    push Not at hgt
    have hlt := simplicialRank_lt_iff.mpr (Or.inl hgt)
    have := hxmax_max z hz
    omega
  let L_r := Finset.univ.filter fun x : Fin d → Bool => hammingWeight x = r
  let L_r1 := Finset.univ.filter fun x : Fin d → Bool => hammingWeight x = r + 1
  let A_r := I ∩ L_r
  have hm_le_sum : m ≤ ∑ j ∈ Finset.range (r + 1), d.choose j := by
    rw [← hIcard]
    have hsub : I ⊆ (Finset.range (r + 1)).biUnion
        (fun j => Finset.univ.filter fun x : Fin d → Bool => hammingWeight x = j) := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨hammingWeight x,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub_le x hx)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc I.card
        ≤ ((Finset.range (r + 1)).biUnion
            (fun j => Finset.univ.filter fun x : Fin d → Bool => hammingWeight x = j)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.range (r + 1),
            (Finset.univ.filter fun x : Fin d → Bool => hammingWeight x = j).card :=
          Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range (r + 1), d.choose j :=
          Finset.sum_congr rfl fun j _ => card_hammingLayer d j
  have hsum_lt_m : ∑ j ∈ Finset.range r, d.choose j < m := by
    rw [← hIcard]
    let below := (Finset.range r).biUnion
      (fun j => Finset.univ.filter fun x : Fin d → Bool => hammingWeight x = j)
    have hpw : (Finset.range r : Set ℕ).PairwiseDisjoint
        (fun j => Finset.univ.filter fun x : Fin d → Bool => hammingWeight x = j) := by
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x h1 h2
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
    have hcard_below : below.card = ∑ j ∈ Finset.range r, d.choose j := by
      rw [Finset.card_biUnion hpw]
      exact Finset.sum_congr rfl fun j _ => card_hammingLayer d j
    rw [← hcard_below]
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
      exact hsub_lt x ((Finset.mem_filter.mp hxj).2.symm ▸ Finset.mem_range.mp hj)
    · have := hsub hxmax_I
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp this
      have := (Finset.mem_filter.mp hxj).2
      have := Finset.mem_range.mp hj
      omega
  have hr_le : 2 * r ≤ d := by
    by_contra hgt
    push Not at hgt
    have hhalf : 2 ^ d ≤ 2 * ∑ j ∈ Finset.range r, d.choose j := by
      have htot := Nat.sum_range_choose d
      have hcompl : ∑ j ∈ (Finset.range (d + 1)) \ Finset.range r, d.choose j ≤
          ∑ j ∈ Finset.range r, d.choose j := by
        have h1 : ∑ j ∈ (Finset.range (d + 1)) \ Finset.range r, d.choose j =
            ∑ j ∈ ((Finset.range (d + 1)) \ Finset.range r).image (fun j => d - j), d.choose j := by
          symm
          refine Finset.sum_image' (fun j => d.choose j) ?_
          intro j hj
          have h1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
          have h2 : ((Finset.range (d + 1)) \ Finset.range r).filter (fun k => d - k = d - j) =
            {j} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range,
              Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hk1, _⟩, hEq⟩; omega
            · rintro rfl
              have hs := Finset.mem_sdiff.mp hj
              exact ⟨⟨Finset.mem_range.mp hs.1, fun h => hs.2 (Finset.mem_range.mpr h)⟩, rfl⟩
          rw [h2, Finset.sum_singleton]
          exact Nat.choose_symm (by omega)
        rw [h1]
        refine Finset.sum_le_sum_of_subset fun k hk => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        have h1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
        have h2 : ¬ j < r := fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_range.mpr h)
        exact Finset.mem_range.mpr (by omega)
      have hsub : Finset.range r ⊆ Finset.range (d + 1) :=
        Finset.range_mono (Nat.le_succ_of_le (hammingWeight_le xmax))
      have hadd := Finset.sum_sdiff hsub (f := fun j => d.choose j)
      omega
    omega
  have hnear : (d - 2 * r) ^ 2 < 4 * d := by
    by_contra hbig
    push Not at hbig
    have hsubL : Finset.range (r + 1) ⊆
        (Finset.range (d + 1)).filter (fun j => 2 * j ≤ d ∧ 4 * d ≤ (d - 2 * j) ^ 2) := by
      intro j hj
      rw [Finset.mem_range] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      have h1 : d - 2 * r ≤ d - 2 * j := by omega
      exact hbig.trans (Nat.pow_le_pow_left h1 2)
    have hsum_le := Finset.sum_le_sum_of_subset (f := fun j => d.choose j) hsubL
    have h8 := sum_choose_lower_tail_le d (by omega)
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    omega
  let B0 := L_r \ A_r
  let U := L_r1.filter fun y => ∃ x ∈ A_r, (hypercubeGraph d).Adj x y
  have hB0_sub : B0 ⊆ vertexBoundary (hypercubeGraph d) I := by
    intro y hy
    obtain ⟨hyL, hynot⟩ := Finset.mem_sdiff.mp hy
    have hyr : hammingWeight y = r := (Finset.mem_filter.mp hyL).2
    have hynotI : y ∉ I := fun hyI => hynot (Finset.mem_inter.mpr ⟨hyI, hyL⟩)
    rw [mem_vertexBoundary_iff]
    refine ⟨hynotI, ?_⟩
    have hrpos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have hcard1 : L_r.card = 1 := by rw [card_hammingLayer, hr0, Nat.choose_zero_right]
      have hxeq : xmax ∈ L_r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hyeq : y = xmax := by
        have h1 : L_r = {xmax} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hxeq, fun z hz => by
            by_contra hne
            have h2 : ({xmax, z} : Finset _).card ≤ L_r.card :=
              Finset.card_le_card (by
                intro a ha
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl <;> [exact hxeq; exact hz])
            rw [Finset.card_pair (Ne.symm hne), hcard1] at h2; omega⟩
        rw [h1, Finset.mem_singleton] at hyL; exact hyL
      exact hynotI (hyeq ▸ hxmax_I)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < hammingWeight y)
    have hyi : y i = true := (Finset.mem_filter.mp hi).2
    let u : Fin d → Bool := Function.update y i false
    have hwt_u : hammingWeight u + 1 = hammingWeight y := by
      have hs : (Finset.univ.filter fun j => y j = true) =
          insert i (Finset.univ.filter fun j => u j = true) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, u]
        by_cases hj : j = i
        · subst hj; simp [hyi]
        · simp [hj]
      have hnot : i ∉ Finset.univ.filter fun j => u j = true := by simp [u]
      simp only [hammingWeight_eq, hs, Finset.card_insert_of_notMem hnot]
    exact ⟨u, hsub_lt u (by omega), ⟨i, by simp [u, hyi], fun j hj => by simp [u, hj]⟩⟩
  have hU_sub : U ⊆ vertexBoundary (hypercubeGraph d) I := by
    intro y hy
    obtain ⟨hyL1, x, hxAr, hxy⟩ := Finset.mem_filter.mp hy
    have hynotI : y ∉ I := fun hyI => by
      have := hsub_le y hyI
      have := (Finset.mem_filter.mp hyL1).2
      omega
    rw [mem_vertexBoundary_iff]
    exact ⟨hynotI, x, (Finset.mem_inter.mp hxAr).1, hxy⟩
  have hdisj_BU : Disjoint B0 U := by
    rw [Finset.disjoint_left]; intro y h1 h2
    have e1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
    have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    omega
  have hdouble : (d - r) * A_r.card ≤ (r + 1) * U.card := by
    let E := (A_r ×ˢ U).filter fun p => (hypercubeGraph d).Adj p.1 p.2
    have hleft : (d - r) * A_r.card ≤ E.card := by
      have hfib : E.card = ∑ x ∈ A_r, (E.filter fun p => p.1 = x).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
      rw [hfib]
      calc (d - r) * A_r.card
          = ∑ _x ∈ A_r, (d - r) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ A_r, (E.filter fun p => p.1 = x).card := Finset.sum_le_sum fun x hx => by
            have hxr : hammingWeight x = r := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
            let zeros := Finset.univ.filter fun i : Fin d => x i = false
            have hzcard : zeros.card = d - r := by
              have hcomp : zeros = (Finset.univ.filter fun i : Fin d => x i = true)ᶜ := by
                ext i; simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_compl]; cases x i <;> simp
              have hxr' : (Finset.univ.filter fun i : Fin d => x i = true).card = r := hxr
              rw [hcomp, Finset.card_compl, Fintype.card_fin, hxr']
            rw [← hzcard]
            refine Finset.card_le_card_of_injOn
              (fun i : Fin d => (x, Function.update x i true)) ?_ ?_
            · intro i hi
              rw [Finset.mem_coe] at hi ⊢
              have hxi : x i = false := (Finset.mem_filter.mp hi).2
              let y := Function.update x i true
              have hxy : (hypercubeGraph d).Adj x y :=
                ⟨i, by simp [y, hxi], fun j hj => by simp [y, hj]⟩
              have hwy : hammingWeight y = r + 1 := by
                have hs : (Finset.univ.filter fun j => y j = true) =
                    insert i (Finset.univ.filter fun j => x j = true) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, y]
                  by_cases hj : j = i
                  · subst hj; simp [hxi]
                  · simp [hj]
                have hnot : i ∉ Finset.univ.filter fun j => x j = true := by simp [hxi]
                change (Finset.univ.filter fun j => y j = true).card = r + 1
                rw [hs, Finset.card_insert_of_notMem hnot]
                change hammingWeight x + 1 = r + 1
                rw [hxr]
              have hyU : y ∈ U :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩, x, hx, hxy⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hyU⟩,
                hxy⟩, rfl⟩
            · intro i₁ hi₁ i₂ hi₂ hEq
              rw [Finset.mem_coe] at hi₁ hi₂
              have h1 : x i₁ = false := (Finset.mem_filter.mp hi₁).2
              have hy := congrFun (Prod.mk.inj hEq).2 i₁
              by_contra hne
              simp [Function.update, hne, h1] at hy
    have hright : E.card ≤ (r + 1) * U.card := by
      have hfib : E.card = ∑ y ∈ U, (E.filter fun p => p.2 = y).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
      rw [hfib]
      calc ∑ y ∈ U, (E.filter fun p => p.2 = y).card
          ≤ ∑ _y ∈ U, (r + 1) := Finset.sum_le_sum fun y hy =>
            fiber_card_le_wt y r (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2 A_r U E rfl
              (fun x hx => (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2)
        _ = (r + 1) * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact hleft.trans hright
  have hbd_ge : B0.card + U.card ≤ (vertexBoundary (hypercubeGraph d) I).card := by
    rw [← Finset.card_union_of_disjoint hdisj_BU]
    exact Finset.card_le_card (Finset.union_subset hB0_sub hU_sub)
  have hB0_add : B0.card + A_r.card = d.choose r := by
    have hsub : A_r ⊆ L_r := Finset.inter_subset_right
    have := Finset.card_sdiff_add_card_eq_card hsub
    rwa [card_hammingLayer] at this
  have hAr_le : A_r.card ≤ 2 * U.card := by
    have hcoef : r + 1 ≤ 2 * (d - r) := by omega
    have h1 : (d - r) * A_r.card ≤ 2 * (d - r) * U.card :=
      hdouble.trans (Nat.mul_le_mul_right _ hcoef)
    have hpos : 0 < d - r := by omega
    have h2 : (d - r) * A_r.card ≤ (d - r) * (2 * U.card) := by linarith
    exact Nat.le_of_mul_le_mul_left h2 hpos
  have hch_le_2bd : d.choose r ≤ 2 * (vertexBoundary (hypercubeGraph d) I).card := by omega
  have hch_ge := choose_near_middle_ge d r (by omega) hr_le hnear
  have hch_leR : (d.choose r : ℝ) ≤ 2 * ((vertexBoundary (hypercubeGraph d) I).card : ℝ) := by
    exact_mod_cast hch_le_2bd
  have hdiv2 : Real.exp (-8) / 8 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) =
      (Real.exp (-8) / 4 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ)) / 2 := by ring
  linarith

/-- **Section 5.4 (hypercube treewidth lower bound)**: for every `d ≥ 2`,
`Real.exp (-8) / 8 * 2^d / √d - 1 ≤ tw(Q_d)` (and cleanly `Real.exp (-8) / 16 * 2^d / √d ≤ tw(Q_d)`
for all `d ≥ 2`). -/
theorem treewidth_hypercubeGraph_ge (d : ℕ) (hd : 2 ≤ d) :
    Real.exp (-8) / 16 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤ ((hypercubeGraph d).treewidth : ℝ) := by
  have htw1 : Real.exp (-8) / 8 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤
      ((hypercubeGraph d).treewidth + 1 : ℝ) := by
    rcases exists_balanced_set_vertexBoundary_le_treewidth_add_one (hypercubeGraph d) with
      hbig | ⟨A, hlo, hhi, hbd⟩
    · have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by
        simp [Fintype.card_fin]
      rw [hcard] at hbig
      have hbigR : (2 : ℝ) ^ d ≤ 4 * (((hypercubeGraph d).treewidth : ℝ) + 1) := by
        exact_mod_cast hbig
      have hexp : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ d))
      have hdiv : (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ d := div_le_self (by positivity) hsq1
      have hmul : Real.exp (-8) / 8 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ d / 4 := by
        have h1 : Real.exp (-8) / 8 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) =
            (Real.exp (-8) / 8) * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ)) := by ring
        rw [h1]
        have h2 : Real.exp (-8) / 8 ≤ 1 / 4 := by linarith
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ d / Real.sqrt (d : ℝ) by positivity]
      linarith
    · have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by
        simp [Fintype.card_fin]
      rw [hcard] at hlo hhi
      -- By Harper's theorem, `|∂(I(A.card))| ≤ |∂(A)| ≤ tw(Q_d) + 1`!
      have hharper := harper_closedNeighborhood_card_le d A
      rw [card_closedNeighborhood_eq, card_closedNeighborhood_eq,
        card_simplicialInit d A.card (by omega)] at hharper
      have hbdI : (vertexBoundary (hypercubeGraph d) (simplicialInit d A.card)).card ≤
          (hypercubeGraph d).treewidth + 1 := by omega
      have hbdI_R : ((vertexBoundary (hypercubeGraph d) (simplicialInit d A.card)).card : ℝ) ≤
          ((hypercubeGraph d).treewidth : ℝ) + 1 := by exact_mod_cast hbdI
      exact (vertexBoundary_simplicialInit_ge d A.card hd hlo hhi).trans hbdI_R
  have htw_pos : 1 ≤ (hypercubeGraph d).treewidth := by
    by_contra h0
    have htw0 : (hypercubeGraph d).treewidth = 0 := by omega
    rw [SimpleGraph.treewidth_eq_zero_iff] at htw0
    let x0 : Fin d → Bool := fun _ => false
    let x1 : Fin d → Bool := Function.update x0 ⟨0, by omega⟩ true
    have hadj : (hypercubeGraph d).Adj x0 x1 :=
      ⟨⟨0, by omega⟩, by simp [x0, x1], fun j hj => by simp [x0, x1, hj]⟩
    exact (htw0.symm ▸ hadj : (⊥ : SimpleGraph (Fin d → Bool)).Adj x0 x1)
  have htw_posR : (1 : ℝ) ≤ ((hypercubeGraph d).treewidth : ℝ) := by exact_mod_cast htw_pos
  have hhalf : Real.exp (-8) / 16 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) =
      (Real.exp (-8) / 8 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ)) / 2 := by ring
  linarith

/-- **Section 5.4 ($\mathrm{tw}(Q_d) = \Theta(2^d / \sqrt{d})$)**: for every `d ≥ 2`,
`(exp(-8) / 16) · 2^d / √d ≤ tw(Q_d) ≤ 2 · 2^d / √d`. -/
theorem treewidth_hypercubeGraph_theta (d : ℕ) (hd : 2 ≤ d) :
    Real.exp (-8) / 16 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤ ((hypercubeGraph d).treewidth : ℝ) ∧
      ((hypercubeGraph d).treewidth : ℝ) ≤ 2 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ) :=
  ⟨treewidth_hypercubeGraph_ge d hd, treewidth_hypercubeGraph_le d (by omega)⟩

/-- **Headline separation between $\kappa(Q_d)$ and $\mathrm{tw}(Q_d)$ (Theorem 1.1 / §5.4)**:
for every `d ≥ 2`,
`(1 / 12) · tw(Q_d) / √d ≤ κ(Q_d) ≤ (64 · exp 8) · tw(Q_d) / √d`.
In particular, since `log₂(tw(Q_d)) = Θ(d)`, we have `κ(Q_d) = Θ(tw(Q_d) / √(log tw(Q_d)))`,
beating the worst-case treewidth exponent by an unbounded `Θ(√(log tw))` factor. -/
theorem kappa_vs_treewidth_hypercubeGraph (d : ℕ) (hd : 2 ≤ d) :
    (1 / 12 : ℝ) * ((hypercubeGraph d).treewidth : ℝ) / Real.sqrt (d : ℝ) ≤
        kappa (hypercubeGraph d) ∧
      kappa (hypercubeGraph d) ≤
        (64 * Real.exp 8) * ((hypercubeGraph d).treewidth : ℝ) / Real.sqrt (d : ℝ) := by
  obtain ⟨hk_lo, hk_hi⟩ := kappa_hypercubeGraph_theta d hd
  obtain ⟨htw_lo, htw_hi⟩ := treewidth_hypercubeGraph_theta d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsq_sq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
  constructor
  · have h1 : (1 / 12 : ℝ) * ((hypercubeGraph d).treewidth : ℝ) / Real.sqrt (d : ℝ) ≤
        (1 / 12 : ℝ) * (2 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ)) / Real.sqrt (d : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htw_hi (by norm_num)) hsq_pos.le
    refine h1.trans (le_trans ?_ hk_lo)
    have : (1 / 12 : ℝ) * (2 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ)) / Real.sqrt (d : ℝ) =
        (1 / 6 : ℝ) * (2 : ℝ) ^ d / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by ring
    rw [this, hsq_sq]
  · refine hk_hi.trans ?_
    have h1 : (64 * Real.exp 8) * (Real.exp (-8) / 16 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ)) /
          Real.sqrt (d : ℝ) ≤
        (64 * Real.exp 8) * ((hypercubeGraph d).treewidth : ℝ) / Real.sqrt (d : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left htw_lo (by positivity)) hsq_pos.le
    refine le_trans ?_ h1
    have hexp_mul : Real.exp 8 * Real.exp (-8) = 1 := by rw [← Real.exp_add]; norm_num
    have : (64 * Real.exp 8) * (Real.exp (-8) / 16 * (2 : ℝ) ^ d / Real.sqrt (d : ℝ)) /
          Real.sqrt (d : ℝ) =
        4 * (Real.exp 8 * Real.exp (-8)) * (2 : ℝ) ^ d / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))
          := by
      ring
    rw [this, hexp_mul, mul_one, hsq_sq]

end TreewidthLowerAndSeparation

end

end Papers.lipics_ipec_2019_24
