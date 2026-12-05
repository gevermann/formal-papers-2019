module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_12503.ProbabilisticBounds
public import Papers.arxiv_1904_12503.TreewidthAlgorithm

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Main Theorem: Solving Vertex Cover in Polynomial Time on Hyperbolic Random Graphs

This module combines the probabilistic outer-band pathwidth and tie-broken dominance bounds
(`ProbabilisticBounds`) with our uniform deterministic multi-tape Turing machines for
dominance-reduced bounded-treewidth Vertex Cover (`TreewidthAlgorithm`) to prove the paper's main
result (**Theorem `thm:vertex-cover-poly`**, `hyperbolic_vertex_cover_arxiv.tex:411-416, 812-833`):

* `hrgToComplexityGraph` and `hrgToComplexityGraph_iso`: canonical binary-encoded adjacency
  representation (`Cslib.Complexity.Graph`) of `hrgGraph R ω`, with encoded bit-length
  `≤ 16 * (n + 1) ^ 3` (`length_encGraph_hrgToComplexityGraph_le`).
* `vertex_cover_poly_time_whp`: one fixed deterministic `Turing.MultiTapeTM` computes
  `Graph.vertexCoverNum` exactly on every finite graph and, for every `α ∈ (1/2, 1)` and
  `kbar > 0`, halts in polynomial time and space `≤ C * (n + 1) ^ D` with probability `1 - O(n⁻¹)`
  on `hrgToComplexityGraph (hrgRadius kbar n) ω`, outputting
  `(hrgGraph (hrgRadius kbar n) ω).vertexCoverNum`.
* `vertex_cover_decision_poly_time_whp`: one fixed deterministic `Turing.MultiTapeTM` decides the
  canonical language `Cslib.Complexity.VertexCover` on every instance and, for every `α ∈ (1/2, 1)`
  and `kbar > 0`, runs in polynomial time and space `≤ C * (n + 1) ^ D` uniformly over all budgets
  `b ≤ n` with probability `1 - O(n⁻¹)` on hyperbolic random graphs.
* `vertex_cover_witness_poly_time_whp`: one fixed deterministic `Turing.MultiTapeTM` outputs an
  explicit minimum-cardinality vertex cover on every finite graph and runs in polynomial time and
  space `≤ C * (n + 1) ^ D` with probability `1 - O(n⁻¹)` on hyperbolic random graphs.
* `joint_nonvacuity_hrg_vertex_cover`: unconditional non-degenerate witness validating all
  hypotheses, HRG probability measures, strict dominance reduction, and nontrivial minimum vertex
  covers on concrete hyperbolic configurations.
-/

public section

namespace Papers.arxiv_1904_12503

open MeasureTheory Filter SimpleGraph Real Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Canonical `Cslib.Complexity.Graph` Encoding of Hyperbolic Random Graphs -/

/-- Canonical vertex-and-edge-list representation (`Cslib.Complexity.Graph`) of the `n`-vertex
hyperbolic random graph `hrgGraph R ω` with vertex set `List.range n = [0, 1, …, n - 1]`. -/
noncomputable def hrgToComplexityGraph (R : ℝ) {n : ℕ} (ω : Fin n → PolarPoint) : Graph where
  vertices := List.range n
  edges := (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j =>
      decide ((hrgGraph R ω).Adj i j)).map fun j => (i.1, j.1)

@[simp]
lemma hrgToComplexityGraph_vertices (R : ℝ) {n : ℕ} (ω : Fin n → PolarPoint) :
    (hrgToComplexityGraph R ω).vertices = List.range n := by rfl

private lemma idxOf_range {n i : ℕ} (hi : i < n) : (List.range n).idxOf i = i := by
  have hlt := List.idxOf_lt_length_of_mem (List.mem_range.mpr hi)
  have h := List.getElem_idxOf hlt
  rwa [List.getElem_range] at h


lemma hrgToComplexityGraph_distinctVertices (R : ℝ) {n : ℕ} (ω : Fin n → PolarPoint) :
    (hrgToComplexityGraph R ω).distinctVertices = List.range n := by
  change selectDistinct (List.range n) (List.replicate (List.range n).length true) = List.range n
  unfold selectDistinct
  have hflt : ((List.range n).zipIdx.filter fun e =>
      (List.replicate (List.range n).length true).getD e.2 false &&
        decide ((List.range n).idxOf e.1 = e.2)) = (List.range n).zipIdx := by
    refine List.filter_eq_self.mpr fun ⟨u, i⟩ hmem => ?_
    have hget := List.mem_zipIdx_iff_getElem?.mp hmem
    have hi : i < n := by
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at hget
      cases hget
    rw [List.getElem?_range hi] at hget
    obtain rfl : i = u := Option.some.inj hget
    simp [List.getD_eq_getElem?_getD, hi, idxOf_range hi]
  rw [hflt]; simp

/-- Canonical graph isomorphism between `(hrgToComplexityGraph R ω).induced` and `hrgGraph R ω`. -/
noncomputable def hrgToComplexityGraph_iso (R : ℝ) {n : ℕ} (ω : Fin n → PolarPoint) :
    (hrgToComplexityGraph R ω).induced ≃g hrgGraph R ω where
  toFun x := ⟨x.1, List.mem_range.mp x.2⟩
  invFun i := ⟨i.1, List.mem_range.mpr i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    let i : Fin n := ⟨a.1, List.mem_range.mp a.2⟩
    let j : Fin n := ⟨b.1, List.mem_range.mp b.2⟩
    change (hrgGraph R ω).Adj i j ↔
      (hrgToComplexityGraph R ω).toSimpleGraph.Adj a.1 b.1
    rw [Graph.toSimpleGraph_adj]
    have hmem_edge : ∀ u v : Fin n,
        (u.1, v.1) ∈ (hrgToComplexityGraph R ω).edges ↔ u ≠ v ∧ hypDist (ω u) (ω v) ≤ R := by
      intro u v
      simp only [hrgToComplexityGraph, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.mem_filter, Prod.mk.injEq, decide_eq_true_eq]
      constructor
      · rintro ⟨u', v', hd, hu, hv⟩
        have hu' : u' = u := Fin.ext hu
        have hv' : v' = v := Fin.ext hv
        subst hu' hv'
        exact hd
      · intro h
        exact ⟨u, v, h, rfl, rfl⟩
    change (i ≠ j ∧ hypDist (ω i) (ω j) ≤ R) ↔
      a.1 ≠ b.1 ∧ ((i.1, j.1) ∈ (hrgToComplexityGraph R ω).edges ∨
        (j.1, i.1) ∈ (hrgToComplexityGraph R ω).edges)
    rw [hmem_edge i j, hmem_edge j i]
    constructor
    · rintro ⟨hne, hd⟩
      exact ⟨fun h => hne (Fin.ext h), Or.inl ⟨hne, hd⟩⟩
    · rintro ⟨_, ⟨hne, hd⟩ | ⟨hne, hd⟩⟩
      · exact ⟨hne, hd⟩
      · exact ⟨hne.symm, by rwa [hypDist_comm]⟩

private lemma treewidth_le_of_iso {A B : Type*} [Finite A] [Finite B]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (f : GA ≃g GB) :
    GA.treewidth ≤ GB.treewidth := by
  classical
  cases nonempty_fintype A; cases nonempty_fintype B
  obtain ⟨m, R, hR⟩ := (SimpleGraph.treewidth_le_iff_exists_rooted (G := GB)).mp le_rfl
  rw [RootedTreeDecomposition.width_le_iff] at hR
  let R' : GA.RootedTreeDecomposition m :=
    { parent := R.parent
      parent_zero := R.parent_zero
      parent_lt := R.parent_lt
      bag := fun i => (R.bag i).map f.symm.toEquiv.toEmbedding
      exists_mem_bag := fun u => by
        obtain ⟨i, hi⟩ := R.exists_mem_bag (f u)
        exact ⟨i, by simpa using Finset.mem_map_of_mem f.symm.toEquiv.toEmbedding hi⟩
      exists_adj_mem_bag := fun u v huv => by
        obtain ⟨i, hu, hv⟩ := R.exists_adj_mem_bag (f.map_rel_iff.mpr huv)
        exact ⟨i, by simpa using Finset.mem_map_of_mem f.symm.toEquiv.toEmbedding hu,
          by simpa using Finset.mem_map_of_mem f.symm.toEquiv.toEmbedding hv⟩
      top_unique := fun u i j hi hti hj htj => by
        have mem_iff : ∀ l, u ∈ (R.bag l).map f.symm.toEquiv.toEmbedding ↔ f u ∈ R.bag l := by
          intro l
          simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply]
          exact ⟨fun ⟨y, hy, he⟩ => by simpa [← he] using hy,
            fun h => ⟨f u, h, f.symm_apply_apply u⟩⟩
        exact R.top_unique (f u) i j ((mem_iff i).mp hi)
          (hti.imp_right fun hn hm => hn ((mem_iff _).mpr hm))
          ((mem_iff j).mp hj)
          (htj.imp_right fun hn hm => hn ((mem_iff _).mpr hm)) }
  exact (SimpleGraph.treewidth_le_iff_exists_rooted (G := GA)).mpr
    ⟨m, R', (RootedTreeDecomposition.width_le_iff (R := R')).mpr fun i => by simpa [R'] using hR i⟩

/-- Treewidth is invariant under graph isomorphism. -/
lemma treewidth_congr {A B : Type*} [Finite A] [Finite B]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (e : GA ≃g GB) :
    GA.treewidth = GB.treewidth :=
  le_antisymm (treewidth_le_of_iso e) (treewidth_le_of_iso e.symm)

lemma vertexCoverNum_hrgToComplexityGraph (R : ℝ) {n : ℕ} (ω : Fin n → PolarPoint) :
    (hrgToComplexityGraph R ω).vertexCoverNum = (hrgGraph R ω).vertexCoverNum.toNat :=
  congrArg ENat.toNat (SimpleGraph.vertexCoverNum_congr (hrgToComplexityGraph_iso R ω))

lemma mem_vertexCover_hrgToComplexityGraph_iff (R : ℝ) {n b : ℕ} (ω : Fin n → PolarPoint)
    (hb : b ≤ n) :
    ({ graph := hrgToComplexityGraph R ω, k := b } : VertexCoverInstance) ∈ VertexCover ↔
      ∃ S : Finset (Fin n), (hrgGraph R ω).IsVertexCover (S : Set (Fin n)) ∧ S.card ≤ b := by
  classical
  rw [← decideVertexCoverFromNum_eq_true_iff]
  simp only [decideVertexCoverFromNum_spec,
    hrgToComplexityGraph_distinctVertices, List.length_range, hb, and_true,
    vertexCoverNum_hrgToComplexityGraph]
  constructor
  · intro hle
    obtain ⟨s, hs_card, hs_cov⟩ := (hrgGraph R ω).vertexCoverNum_exists
    refine ⟨s.toFinset, by simpa using hs_cov, ?_⟩
    rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs_card
    have hcard : s.toFinset.card = (hrgGraph R ω).vertexCoverNum.toNat :=
      (ENat.toNat_natCast _).symm.trans (congrArg ENat.toNat hs_card)
    omega
  · rintro ⟨S, hcov, hcard⟩
    have hle := hcov.vertexCoverNum_le
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    exact (ENat.toNat_le_of_le_natCast hle).trans hcard

/-- Post-dominance treewidth of `hrgToComplexityGraph R ω` is at most the pathwidth of
`(hrgGraph R ω).induce (orderedDominantSetᶜ)`. -/
lemma dominanceResidual_treewidth_le_hrg_pathwidth (R : ℝ) {n : ℕ} (ω : Fin n → PolarPoint) :
    (dominanceResidual (hrgToComplexityGraph R ω)).induced.treewidth ≤
      pathwidth ((hrgGraph R ω).induce
        (((@orderedDominantSet (Fin n) _ _ (hrgGraph R ω)
          (Classical.decRel _) : Finset (Fin n)) : Set (Fin n))ᶜ)) := by
  classical
  have hord : ∀ a b : {v // v ∈ (hrgToComplexityGraph R ω).vertices},
      (hrgToComplexityGraph R ω).distinctVertices.idxOf a.1 <
        (hrgToComplexityGraph R ω).distinctVertices.idxOf b.1 ↔
      hrgToComplexityGraph_iso R ω a < hrgToComplexityGraph_iso R ω b := by
    intro a b
    have ha : a.1 < n := List.mem_range.mp a.2
    have hb : b.1 < n := List.mem_range.mp b.2
    rw [hrgToComplexityGraph_distinctVertices, idxOf_range ha, idxOf_range hb]
    rfl
  obtain ⟨_, ⟨iso⟩⟩ := dominanceResidual_iso_of_orderIso (hrgToComplexityGraph_iso R ω) hord
  rw [treewidth_congr iso]
  exact treewidth_le_pathwidth _

private lemma length_encNat_le_self (a : ℕ) : (encNat a).length ≤ a := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- Binary encoding size of `hrgToComplexityGraph R ω` is cubic in `n + 1`. -/
lemma length_encGraph_hrgToComplexityGraph_le (R : ℝ) {n : ℕ} (ω : Fin n → PolarPoint) :
    (encGraph (hrgToComplexityGraph R ω)).length ≤ 16 * (n + 1) ^ 3 := by
  set G := hrgToComplexityGraph R ω
  have hv : (encList encNat G.vertices).length ≤ n * (2 * n + 1) :=
    (length_encList_le (b := n) encNat (List.range n) fun a ha =>
      (length_encNat_le_self a).trans (List.mem_range.mp ha).le).trans_eq (by simp)
  have he_len : G.edges.length ≤ n * n := by
    dsimp only [G, hrgToComplexityGraph]
    rw [List.length_flatMap]
    have hle : ∀ i : Fin n, (((List.finRange n).filter fun j =>
        decide ((hrgGraph R ω).Adj i j)).map
          fun j => (i.1, j.1)).length ≤ n := by
      intro i
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans_eq List.length_finRange
    calc ((List.finRange n).map _).sum
        ≤ ((List.finRange n).map fun _ => n).sum := List.sum_le_sum fun i _ => hle i
      _ = n * n := by simp
  have he_elem : ∀ e ∈ G.edges, (encPair encNat encNat e).length ≤ 3 * n + 1 := by
    intro e he
    simp only [G, hrgToComplexityGraph, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map, List.mem_filter] at he
    obtain ⟨i, j, _, rfl⟩ := he
    have hi : (encNat i.1).length ≤ n := (length_encNat_le_self i.1).trans i.2.le
    have hj : (encNat j.1).length ≤ n := (length_encNat_le_self j.1).trans j.2.le
    simp only [length_encPair]; omega
  have he : (encList (encPair encNat encNat) G.edges).length ≤ (n * n) * (6 * n + 3) :=
    (length_encList_le (b := 3 * n + 1) (encPair encNat encNat) G.edges he_elem).trans
      (Nat.mul_le_mul he_len (by omega))
  simp only [encGraph_apply, length_encPair]
  nlinarith

/-- Convert a logarithmic treewidth bound `tw ≤ C₀ * log n` into a polynomial upper bound on
`2 ^ (C₂ * tw)`. -/
private lemma two_pow_mul_le_pow_of_le_mul_log {C₂ tw n : ℕ} {C₀ : ℝ}
    (_ : 0 ≤ C₀) (hn : 1 ≤ n) (htw : (tw : ℝ) ≤ C₀ * Real.log (n : ℝ)) :
    2 ^ (C₂ * tw) ≤ (n + 1) ^ Nat.ceil ((C₂ : ℝ) * C₀) := by
  set E : ℕ := Nat.ceil ((C₂ : ℝ) * C₀)
  suffices h : ((2 : ℝ) ^ (C₂ * tw)) ≤ ((n + 1 : ℕ) : ℝ) ^ E by exact_mod_cast h
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog_mono : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
  have hE : (C₂ : ℝ) * C₀ ≤ (E : ℝ) := Nat.le_ceil _
  rw [← Real.rpow_natCast 2, ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn1_pos]
  refine Real.exp_le_exp.mpr ?_
  calc Real.log 2 * ((C₂ * tw : ℕ) : ℝ)
      ≤ 1 * ((C₂ : ℝ) * (tw : ℝ)) := by
        push_cast; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    _ ≤ (C₂ : ℝ) * (C₀ * Real.log (n : ℝ)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left htw (Nat.cast_nonneg C₂)
    _ = ((C₂ : ℝ) * C₀) * Real.log (n : ℝ) := by ring
    _ ≤ (E : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul hE hlog_mono hlog_nn (Nat.cast_nonneg E)
    _ = Real.log ((n + 1 : ℕ) : ℝ) * (E : ℝ) := mul_comm _ _

/-! ### Part 2: Main Theorem (`thm:vertex-cover-poly`) -/

private lemma holdsWhp_of_pathwidth_after_dominance {α kbar : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar)
    {C₁ C₂ C₃ M : ℕ} (h1 : 1 ≤ C₁) (h3 : 1 ≤ C₃) (hM : 1 ≤ M)
    (P : ∀ n : ℕ, (Fin n → PolarPoint) → ℕ → Prop)
    (hstep : ∀ (C₀ : ℝ), 0 ≤ C₀ → ∀ n : ℕ, 1 ≤ n → 0 < hrgRadius kbar n →
      ∀ ω : Fin n → PolarPoint,
        ((pathwidth ((hrgGraph (hrgRadius kbar n) ω).induce
          ((orderedDominantSet (hrgGraph (hrgRadius kbar n) ω) : Set (Fin n))ᶜ)) : ℝ) ≤
          C₀ * Real.log (n : ℝ)) →
        P n ω (C₁ * M ^ C₃ * (n + 1) ^ (Nat.ceil ((C₂ : ℝ) * C₀) + 3 * C₃))) :
    ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ HoldsWhp kbar α (fun n ω => P n ω (C * (n + 1) ^ D)) := by
  obtain ⟨C₀, hC₀, Cp, hwhp⟩ := whp_pathwidth_after_dominance hα_lo hα_hi hκ
  refine ⟨C₁ * M ^ C₃, Nat.ceil ((C₂ : ℝ) * C₀) + 3 * C₃,
    Nat.mul_pos h1 (Nat.one_le_pow _ _ hM), by omega, Cp, ?_⟩
  filter_upwards [hwhp, (tendsto_hrgRadius_atTop hκ).eventually_gt_atTop 0,
    eventually_ge_atTop 1] with n hn hR_pos hn1
  have _ := isProbabilityMeasure_hrgMeasure hR_pos (by linarith : 0 < α)
  refine (measureReal_mono ?_).trans hn
  intro ω (hnot : ¬ P n ω _) hpw
  exact hnot (hstep C₀ hC₀.le n hn1 hR_pos ω hpw)

/-- **Main Theorem (`thm:vertex-cover-poly`, optimization form,
`hyperbolic_vertex_cover_arxiv.tex:411-416, 812-833`)**:
there exists a single deterministic multi-tape Turing machine `tm` that computes the exact
minimum vertex-cover number `Graph.vertexCoverNum` on every finite graph `G`, and for every
power-law parameter `α ∈ (1/2, 1)` and average-degree parameter `kbar > 0`, there exist constants
`C, D ≥ 1` such that with probability `1 - O(n⁻¹)` over `ω ~ hrgMeasure kbar α n`, `tm` computes
`(hrgGraph (hrgRadius kbar n) ω).vertexCoverNum` on `hrgToComplexityGraph (hrgRadius kbar n) ω` in
at most `C * (n + 1) ^ D` steps and `C * (n + 1) ^ D` tape cells. -/
theorem vertex_cover_poly_time_whp :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      (∀ G : Graph, ∃ t s : ℕ,
        tm.ComputesInTimeAndSpace (encGraph G) (encNat G.vertexCoverNum) t s) ∧
      ∀ {α kbar : ℝ}, 1 / 2 < α → α < 1 → 0 < kbar →
        ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧
          HoldsWhp kbar α fun n ω =>
            let R := hrgRadius kbar n
            let G := hrgToComplexityGraph R ω
            tm.ComputesInTimeAndSpace (encGraph G)
              (encNat (hrgGraph R ω).vertexCoverNum.toNat)
              (C * (n + 1) ^ D) (C * (n + 1) ^ D) := by
  obtain ⟨C₁, C₂, C₃, h1, _, h3, k, State, hfin, tm, htm⟩ :=
    exists_tm_vertexCoverNum_after_dominance
  refine ⟨k, State, hfin, tm, fun G => ⟨_, _, htm G⟩, fun {α kbar} hα_lo hα_hi hκ => ?_⟩
  refine holdsWhp_of_pathwidth_after_dominance hα_lo hα_hi hκ h1 h3 (C₂ := C₂) (M := 17) (by decide)
    (fun n ω B =>
      let R := hrgRadius kbar n
      let G := hrgToComplexityGraph R ω
      tm.ComputesInTimeAndSpace (encGraph G)
        (encNat (hrgGraph R ω).vertexCoverNum.toNat) B B)
    fun C₀ hC₀_nn n hn1 _ ω hpw => ?_
  have hC₀ : 0 ≤ C₀ := hC₀_nn
  let E : ℕ := Nat.ceil ((C₂ : ℝ) * C₀)
  let C : ℕ := C₁ * 17 ^ C₃
  let D : ℕ := E + 3 * C₃
  dsimp only
  let R := hrgRadius kbar n
  let G := hrgToComplexityGraph R ω
  have htw_r : ((dominanceResidual G).induced.treewidth : ℝ) ≤ C₀ * Real.log (n : ℝ) :=
    (Nat.cast_le.mpr (dominanceResidual_treewidth_le_hrg_pathwidth R ω)).trans hpw
  have hpow : 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) ≤ (n + 1) ^ E :=
    two_pow_mul_le_pow_of_le_mul_log hC₀ hn1 htw_r
  have hlen : (encGraph G).length + 1 ≤ 17 * (n + 1) ^ 3 :=
    (add_le_add (length_encGraph_hrgToComplexityGraph_le R ω)
      (Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n))).trans_eq (by ring)
  have hbd : C₁ * 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) *
      ((encGraph G).length + 1) ^ C₃ ≤ C * (n + 1) ^ D := by
    calc C₁ * 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) *
          ((encGraph G).length + 1) ^ C₃
        ≤ C₁ * (n + 1) ^ E * (17 * (n + 1) ^ 3) ^ C₃ :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) (Nat.pow_le_pow_left hlen C₃)
      _ = C * (n + 1) ^ D := by
          dsimp only [C, D]; rw [Nat.mul_pow, ← pow_mul, pow_add]; ring
  rw [← vertexCoverNum_hrgToComplexityGraph R ω]
  exact ⟨(htm G).1, (htm G).2.1.mono hbd, (htm G).2.2.mono hbd⟩

/-- **Main Theorem (`thm:vertex-cover-poly`, decision form on `Cslib.Complexity.VertexCover`,
`hyperbolic_vertex_cover_arxiv.tex:411-416, 812-833`)**:
there exists a single deterministic multi-tape Turing machine `tm` deciding the canonical language
`Cslib.Complexity.VertexCover` on every instance, and for every `α ∈ (1/2, 1)` and `kbar > 0`,
there exist `C, D ≥ 1` such that with probability `1 - O(n⁻¹)`, uniformly for all budgets `b ≤ n`,
`tm` decides whether `hrgGraph (hrgRadius kbar n) ω` admits a vertex cover of cardinality `≤ b` in
time and space `≤ C * (n + 1) ^ D`. -/
theorem vertex_cover_decision_poly_time_whp :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      (∀ x : VertexCoverInstance, ∃ t s : ℕ,
        tm.ComputesInTimeAndSpace (encVertexCoverInstance x)
          [indicator VertexCover x] t s) ∧
      ∀ {α kbar : ℝ}, 1 / 2 < α → α < 1 → 0 < kbar →
        ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧
          HoldsWhp kbar α fun n ω =>
            let R := hrgRadius kbar n
            let G := hrgToComplexityGraph R ω
            ∀ b ≤ n,
              let x : VertexCoverInstance := { graph := G, k := b }
              (x ∈ VertexCover ↔
                ∃ S : Finset (Fin n), (hrgGraph R ω).IsVertexCover (S : Set (Fin n)) ∧
                  S.card ≤ b) ∧
              tm.ComputesInTimeAndSpace (encVertexCoverInstance x)
                [indicator VertexCover x] (C * (n + 1) ^ D) (C * (n + 1) ^ D) := by
  obtain ⟨C₁, C₂, C₃, h1, _, h3, k, State, hfin, tm, htm⟩ :=
    exists_tm_decide_vertexCover_after_dominance
  refine ⟨k, State, hfin, tm, fun x => ⟨_, _, htm x⟩, fun {α kbar} hα_lo hα_hi hκ => ?_⟩
  refine holdsWhp_of_pathwidth_after_dominance hα_lo hα_hi hκ h1 h3 (C₂ := C₂) (M := 35) (by decide)
    (fun n ω B =>
      let R := hrgRadius kbar n
      let G := hrgToComplexityGraph R ω
      ∀ b ≤ n,
        let x : VertexCoverInstance := { graph := G, k := b }
        (x ∈ VertexCover ↔
          ∃ S : Finset (Fin n), (hrgGraph R ω).IsVertexCover (S : Set (Fin n)) ∧
            S.card ≤ b) ∧
        tm.ComputesInTimeAndSpace (encVertexCoverInstance x)
          [indicator VertexCover x] B B)
    fun C₀ hC₀_nn n hn1 _ ω hpw => ?_
  have hC₀ : 0 ≤ C₀ := hC₀_nn
  let E : ℕ := Nat.ceil ((C₂ : ℝ) * C₀)
  let C : ℕ := C₁ * 35 ^ C₃
  let D : ℕ := E + 3 * C₃
  dsimp only; intro b hb
  let R := hrgRadius kbar n
  let G := hrgToComplexityGraph R ω
  let x : VertexCoverInstance := { graph := G, k := b }
  refine ⟨mem_vertexCover_hrgToComplexityGraph_iff R ω hb, ?_⟩
  have htw_r : ((dominanceResidual x.graph).induced.treewidth : ℝ) ≤ C₀ * Real.log (n : ℝ) :=
    (Nat.cast_le.mpr (dominanceResidual_treewidth_le_hrg_pathwidth R ω)).trans hpw
  have hpow : 2 ^ (C₂ * (dominanceResidual x.graph).induced.treewidth) ≤ (n + 1) ^ E :=
    two_pow_mul_le_pow_of_le_mul_log hC₀ hn1 htw_r
  have hlen : (encVertexCoverInstance x).length + 1 ≤ 35 * (n + 1) ^ 3 := by
    have hG := length_encGraph_hrgToComplexityGraph_le R ω
    have hb_len : (encNat b).length ≤ n := (length_encNat_le_self b).trans hb
    have h1n : n + 2 ≤ 3 * (n + 1) ^ 3 :=
      (show n + 2 ≤ 3 * (n + 1) by omega).trans
        (Nat.mul_le_mul_left 3 (Nat.le_self_pow (by decide) (n + 1)))
    have hx_eq : (encVertexCoverInstance x).length =
        2 * (encGraph G).length + 1 + (encNat b).length :=
      length_encPair (G, b)
    calc (encVertexCoverInstance x).length + 1
        = 2 * (encGraph G).length + (encNat b).length + 2 := by rw [hx_eq]; ring
      _ ≤ 2 * (16 * (n + 1) ^ 3) + n + 2 :=
          add_le_add (add_le_add (Nat.mul_le_mul_left 2 hG) hb_len) le_rfl
      _ = 32 * (n + 1) ^ 3 + (n + 2) := by ring
      _ ≤ 32 * (n + 1) ^ 3 + 3 * (n + 1) ^ 3 := add_le_add le_rfl h1n
      _ = 35 * (n + 1) ^ 3 := by ring
  have hbd : C₁ * 2 ^ (C₂ * (dominanceResidual x.graph).induced.treewidth) *
      ((encVertexCoverInstance x).length + 1) ^ C₃ ≤ C * (n + 1) ^ D := by
    calc C₁ * 2 ^ (C₂ * (dominanceResidual x.graph).induced.treewidth) *
          ((encVertexCoverInstance x).length + 1) ^ C₃
        ≤ C₁ * (n + 1) ^ E * (35 * (n + 1) ^ 3) ^ C₃ :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) (Nat.pow_le_pow_left hlen C₃)
      _ = C * (n + 1) ^ D := by
          dsimp only [C, D]; rw [Nat.mul_pow, ← pow_mul, pow_add]; ring
  exact ⟨(htm x).1, (htm x).2.1.mono hbd, (htm x).2.2.mono hbd⟩

/-- **Main Theorem (`thm:vertex-cover-poly`, explicit minimum vertex-cover construction form,
`hyperbolic_vertex_cover_arxiv.tex:411-416, 812-833`)**:
there exists a single deterministic multi-tape Turing machine `tm` computing `minVertexCoverList`
on every finite graph `G`, and for every `α ∈ (1/2, 1)` and `kbar > 0`, there exist `C, D ≥ 1`
such that with probability `1 - O(n⁻¹)`, `tm` outputs an explicit minimum-cardinality vertex cover
of `hrgGraph (hrgRadius kbar n) ω` in time and space `≤ C * (n + 1) ^ D`. -/
theorem vertex_cover_witness_poly_time_whp :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      (∀ G : Graph, (minVertexCoverList G).Nodup ∧
        (∀ v ∈ minVertexCoverList G, v ∈ G.vertices) ∧
        VertexCover.isCover G (minVertexCoverList G) = true ∧
        (minVertexCoverList G).length = G.vertexCoverNum ∧
        ∃ t s : ℕ, tm.ComputesInTimeAndSpace (encGraph G)
          (encList encNat (minVertexCoverList G)) t s) ∧
      ∀ {α kbar : ℝ}, 1 / 2 < α → α < 1 → 0 < kbar →
        ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧
          HoldsWhp kbar α fun n ω =>
            let R := hrgRadius kbar n
            let G := hrgToComplexityGraph R ω
            let S : Finset (Fin n) :=
              Finset.univ.filter fun i : Fin n => i.1 ∈ minVertexCoverList G
            (hrgGraph R ω).IsVertexCover (S : Set (Fin n)) ∧
              (S.card : ℕ∞) = (hrgGraph R ω).vertexCoverNum ∧
              tm.ComputesInTimeAndSpace (encGraph G)
                (encList encNat (minVertexCoverList G))
                (C * (n + 1) ^ D) (C * (n + 1) ^ D) := by
  obtain ⟨C₁, C₂, C₃, h1, _, h3, hspec, k, State, hfin, tm, htm⟩ :=
    exists_tm_minVertexCover_after_dominance
  refine ⟨k, State, hfin, tm,
    fun G => ⟨(hspec G).1, (hspec G).2.1, (hspec G).2.2.1, (hspec G).2.2.2, _, _, htm G⟩,
    fun {α kbar} hα_lo hα_hi hκ => ?_⟩
  refine holdsWhp_of_pathwidth_after_dominance hα_lo hα_hi hκ h1 h3 (C₂ := C₂) (M := 17) (by decide)
    (fun n ω B =>
      let R := hrgRadius kbar n
      let G := hrgToComplexityGraph R ω
      let S : Finset (Fin n) :=
        Finset.univ.filter fun i : Fin n => i.1 ∈ minVertexCoverList G
      (hrgGraph R ω).IsVertexCover (S : Set (Fin n)) ∧
        (S.card : ℕ∞) = (hrgGraph R ω).vertexCoverNum ∧
        tm.ComputesInTimeAndSpace (encGraph G)
          (encList encNat (minVertexCoverList G)) B B)
    fun C₀ hC₀_nn n hn1 _ ω hpw => ?_
  have hC₀ : 0 ≤ C₀ := hC₀_nn
  let E : ℕ := Nat.ceil ((C₂ : ℝ) * C₀)
  let C : ℕ := C₁ * 17 ^ C₃
  let D : ℕ := E + 3 * C₃
  dsimp only
  let R := hrgRadius kbar n
  let G := hrgToComplexityGraph R ω
  obtain ⟨hnd, hsub, hcov, hlen_vc⟩ := hspec G
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 ∈ minVertexCoverList G
  have hS_cov : (hrgGraph R ω).IsVertexCover (S : Set (Fin n)) := by
    intro u v huv
    have hadj : G.toSimpleGraph.Adj u.1 v.1 :=
      (hrgToComplexityGraph_iso R ω).symm.map_rel_iff.mpr huv
    rcases (VertexCover.isCover_eq_true_iff.mp hcov) u.1 (List.mem_range.mpr u.2)
        v.1 (List.mem_range.mpr v.2) hadj with hu | hv
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩))
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))
  have hS_card : S.card = (hrgGraph R ω).vertexCoverNum.toNat := by
    rw [← vertexCoverNum_hrgToComplexityGraph R ω, ← hlen_vc,
      ← List.toFinset_card_of_nodup hnd]
    let f : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    rw [← Finset.card_map f]
    congr 1; ext a
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, f, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi,
      fun ha => ⟨⟨a, List.mem_range.mp (hsub a ha)⟩, ha, rfl⟩⟩
  have hS_card_enat : (S.card : ℕ∞) = (hrgGraph R ω).vertexCoverNum := by
    rw [hS_card, ENat.natCast_toNat SimpleGraph.vertexCoverNum_ne_top_of_finite]
  have htw_r : ((dominanceResidual G).induced.treewidth : ℝ) ≤ C₀ * Real.log (n : ℝ) :=
    (Nat.cast_le.mpr (dominanceResidual_treewidth_le_hrg_pathwidth R ω)).trans hpw
  have hpow : 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) ≤ (n + 1) ^ E :=
    two_pow_mul_le_pow_of_le_mul_log hC₀ hn1 htw_r
  have hlen : (encGraph G).length + 1 ≤ 17 * (n + 1) ^ 3 :=
    (add_le_add (length_encGraph_hrgToComplexityGraph_le R ω)
      (Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n))).trans_eq (by ring)
  have hbd : C₁ * 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) *
      ((encGraph G).length + 1) ^ C₃ ≤ C * (n + 1) ^ D := by
    calc C₁ * 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) *
          ((encGraph G).length + 1) ^ C₃
        ≤ C₁ * (n + 1) ^ E * (17 * (n + 1) ^ 3) ^ C₃ :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) (Nat.pow_le_pow_left hlen C₃)
      _ = C * (n + 1) ^ D := by
          dsimp only [C, D]; rw [Nat.mul_pow, ← pow_mul, pow_add]; ring
  exact ⟨hS_cov, hS_card_enat, ⟨(htm G).1, (htm G).2.1.mono hbd, (htm G).2.2.mono hbd⟩⟩

/-! ### Part 3: Unconditional Joint Non-Vacuity Witness -/

/-- **Unconditional non-degenerate joint non-vacuity witness**:
1. At concrete parameters `α = 3 / 4 ∈ (1/2, 1)` and `kbar = 8 > 0`, the polynomial-time Vertex
   Cover high-probability event has probability at least `1 / 2` (and in particular admits
   concrete `n`-vertex hyperbolic random graph realizations) for all sufficiently large `n`.
2. On an explicit 4-vertex hyperbolic configuration `ω : Fin 4 → PolarPoint` inside the disk of
   radius `R = 2` (forming the paw graph: triangle `{0, 1, 2}` plus pendant edge `{0, 3}`),
   tie-broken dominance strictly removes vertex `0` while keeping vertex `3`, the minimum vertex
   cover size is `2`,
     and `minVertexCoverList` constructs a genuine 2-element minimum vertex cover. -/
theorem joint_nonvacuity_hrg_vertex_cover :
    (∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State) (C D : ℕ),
      ∀ᶠ n : ℕ in atTop,
        4 ≤ n ∧
        (1 / 2 : ℝ) ≤ (hrgMeasure 8 (3 / 4) n).real
          {ω | let R := hrgRadius 8 n
               let G := hrgToComplexityGraph R ω
               tm.ComputesInTimeAndSpace (encGraph G)
                 (encNat (hrgGraph R ω).vertexCoverNum.toNat)
                 (C * (n + 1) ^ D) (C * (n + 1) ^ D)} ∧
        ∃ ω : Fin n → PolarPoint,
          tm.ComputesInTimeAndSpace (encGraph (hrgToComplexityGraph (hrgRadius 8 n) ω))
            (encNat (hrgGraph (hrgRadius 8 n) ω).vertexCoverNum.toNat)
            (C * (n + 1) ^ D) (C * (n + 1) ^ D)) ∧
    (∃ ω : Fin 4 → PolarPoint,
      (∀ i, InDisk 2 (ω i)) ∧
      (0 : Fin 4) ∈ @orderedDominantSet (Fin 4) _ _ (hrgGraph 2 ω) (Classical.decRel _) ∧
      (3 : Fin 4) ∉ @orderedDominantSet (Fin 4) _ _ (hrgGraph 2 ω) (Classical.decRel _) ∧
      (hrgGraph 2 ω).vertexCoverNum = 2 ∧
      (minVertexCoverList (hrgToComplexityGraph 2 ω)).length = 2 ∧
      VertexCover.isCover (hrgToComplexityGraph 2 ω)
        (minVertexCoverList (hrgToComplexityGraph 2 ω)) = true) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨k, State, hfin, tm, _, hwhp⟩ := vertex_cover_poly_time_whp
    obtain ⟨C, D, _, _, Cp, hev⟩ := hwhp (α := 3 / 4) (kbar := 8)
      (by norm_num) (by norm_num) (by norm_num)
    refine ⟨k, State, hfin, tm, C, D, ?_⟩
    have hsmall : ∀ᶠ n : ℕ in atTop, Cp / (n : ℝ) ≤ 1 / 2 := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (2 * max Cp 0) + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hn_pos]
      have h1 : 2 * max Cp 0 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 * max Cp 0) ≤ n by omega))
      have h2 : Cp ≤ max Cp 0 := le_max_left _ _
      linarith
    filter_upwards [hev, hsmall,
      (tendsto_hrgRadius_atTop (show (0 : ℝ) < 8 by norm_num)).eventually_gt_atTop 0,
      eventually_ge_atTop 4] with n hbad hsm hR_pos hn4
    have _ := isProbabilityMeasure_hrgMeasure (n := n) hR_pos (show (0 : ℝ) < 3 / 4 by norm_num)
    let E : Set (Fin n → PolarPoint) :=
      {ω | tm.ComputesInTimeAndSpace (encGraph (hrgToComplexityGraph (hrgRadius 8 n) ω))
        (encNat (hrgGraph (hrgRadius 8 n) ω).vertexCoverNum.toNat)
        (C * (n + 1) ^ D) (C * (n + 1) ^ D)}
    have hprob : (1 / 2 : ℝ) ≤ (hrgMeasure 8 (3 / 4) n).real E := by
      have huniv : (1 : ℝ) ≤ (hrgMeasure 8 (3 / 4) n).real E +
          (hrgMeasure 8 (3 / 4) n).real Eᶜ := by
        have h := measureReal_union_le (μ := hrgMeasure 8 (3 / 4) n) E Eᶜ
        rwa [Set.union_compl_self, probReal_univ] at h
      have hc : (hrgMeasure 8 (3 / 4) n).real Eᶜ ≤ 1 / 2 := hbad.trans hsm
      linarith
    have hne : E.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hprob
      linarith
    obtain ⟨ω, hE⟩ := hne
    exact ⟨hn4, hprob, ω, hE⟩
  · -- Concrete 4-vertex paw graph in `B_O(2)`:
    -- `ω 0 = ⟨0, 0⟩`, `ω 1 = ⟨3/2, 0⟩`, `ω 2 = ⟨3/2, 0⟩`, `ω 3 = ⟨3/2, π⟩`.
    let ω : Fin 4 → PolarPoint :=
      ![⟨0, 0⟩, ⟨3 / 2, 0⟩, ⟨3 / 2, 0⟩, ⟨3 / 2, Real.pi⟩]
    have hin : ∀ i : Fin 4, InDisk 2 (ω i) := by
      intro i; fin_cases i <;>
        exact ⟨by dsimp [ω]; norm_num, by dsimp [ω]; norm_num,
          ⟨by dsimp [ω]; positivity, by dsimp [ω]; linarith [Real.pi_pos]⟩⟩
    have hd0 : ∀ j : Fin 4, j ≠ 0 → hypDist (ω 0) (ω j) ≤ 2 := by
      intro j hj
      have hr : (ω j).r = 3 / 2 := by fin_cases j <;> simp [ω] at hj ⊢
      simp [hypDist_eq_arcosh, ω, hr, Real.cosh_zero, Real.sinh_zero,
        Real.arcosh_cosh (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
      norm_num
    have hd12 : hypDist (ω 1) (ω 2) ≤ 2 := by simp [ω]
    have hd13 : ¬ hypDist (ω 1) (ω 3) ≤ 2 := by
      have hpi : angularDist (0 : ℝ) Real.pi = Real.pi :=
        angularDist_eq_self_of_mem_Icc Real.pi_pos.le le_rfl
      have hadd : cosh (3 / 2 : ℝ) * cosh (3 / 2) + sinh (3 / 2) * sinh (3 / 2) = cosh 3 := by
        simpa [show (3 / 2 : ℝ) + 3 / 2 = 3 by ring] using (Real.cosh_add (3 / 2) (3 / 2)).symm
      have heq : hypDist (ω 1) (ω 3) = 3 := by
        simp [hypDist_eq_arcosh, ω, hpi, Real.cos_pi, sub_neg_eq_add, hadd,
          Real.arcosh_cosh (show (0 : ℝ) ≤ 3 by norm_num)]
      linarith
    have hd23 : ¬ hypDist (ω 2) (ω 3) ≤ 2 := hd13
    set H := hrgGraph 2 ω
    have hadj : ∀ i j : Fin 4, H.Adj i j ↔
        (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [H, hrgGraph_adj, hd0, hd12, hd13, hd23, hypDist_comm (ω 3) (ω 1),
          hypDist_comm (ω 3) (ω 2), hypDist_comm (ω 1) (ω 0), hypDist_comm (ω 2) (ω 0),
          hypDist_comm (ω 3) (ω 0), hypDist_comm (ω 2) (ω 1)]
    have hdom03 : Dominates H 0 3 :=
      ⟨(hadj 0 3).mpr (Or.inl ⟨rfl, by decide⟩), fun w h3w hw0 => by
        rw [hadj] at h3w; rcases h3w with ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · exact absurd rfl hw0
        · cases h
        · cases h⟩
    have hdeg3_lt : H.degree 3 < H.degree 0 := by
      have hn3 : H.neighborFinset 3 = {0} := by
        ext w; fin_cases w <;> simp [SimpleGraph.mem_neighborFinset, hadj]
      have hn0 : H.neighborFinset 0 = {1, 2, 3} := by
        ext w; fin_cases w <;> simp [SimpleGraph.mem_neighborFinset, hadj]
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hn3, hn0]; decide
    have h0_in : (0 : Fin 4) ∈ orderedDominantSet H := by
      rw [mem_orderedDominantSet_iff]
      exact ⟨3, hdom03.1, hdom03.2, Or.inl hdeg3_lt⟩
    have h3_out : (3 : Fin 4) ∉ orderedDominantSet H := by
      rw [mem_orderedDominantSet_iff]
      rintro ⟨v, h3v, hdom, _⟩
      have hv0 : v = 0 := by
        rcases (hadj 3 v).mp h3v with ⟨h, _⟩ | ⟨hv, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · exact hv
        · cases h
        · cases h
      subst hv0
      have h31 := hdom 1 ((hadj 0 1).mpr (Or.inl ⟨rfl, by decide⟩)) (by decide)
      rw [hadj] at h31
      rcases h31 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    have hvc2 : H.vertexCoverNum = 2 := by
      apply le_antisymm
      · have hcov01 : H.IsVertexCover (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
          intro u v huv
          rw [hadj] at huv
          rcases huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp
        exact hcov01.vertexCoverNum_le.trans_eq (by
          rw [Set.encard_coe_eq_coe_finsetCard]; decide)
      · obtain ⟨s, hs_card, hs_cov⟩ := H.vertexCoverNum_exists
        rw [← hs_card, ← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard]
        have h03 := hs_cov ((hadj 0 3).mpr (Or.inl ⟨rfl, by decide⟩))
        have h12 := hs_cov ((hadj 1 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have hsub2 : ∃ a b : Fin 4, a ≠ b ∧ a ∈ s.toFinset ∧ b ∈ s.toFinset := by
          rcases h03 with ha | ha <;> rcases h12 with hb | hb
          · exact ⟨0, 1, by decide, Set.mem_toFinset.mpr ha, Set.mem_toFinset.mpr hb⟩
          · exact ⟨0, 2, by decide, Set.mem_toFinset.mpr ha, Set.mem_toFinset.mpr hb⟩
          · exact ⟨3, 1, by decide, Set.mem_toFinset.mpr ha, Set.mem_toFinset.mpr hb⟩
          · exact ⟨3, 2, by decide, Set.mem_toFinset.mpr ha, Set.mem_toFinset.mpr hb⟩
        obtain ⟨a, b, hab, ha, hb⟩ := hsub2
        have h2le : 2 ≤ s.toFinset.card :=
          (Finset.card_pair hab).symm.trans_le (Finset.card_le_card fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact ha
            · exact (Finset.mem_singleton.mp hx) ▸ hb)
        exact_mod_cast h2le
    have hsp := minVertexCoverList_spec (hrgToComplexityGraph 2 ω)
    refine ⟨ω, hin, h0_in, h3_out, hvc2, ?_, hsp.2.2.1⟩
    rw [hsp.2.2.2.1, vertexCoverNum_hrgToComplexityGraph 2 ω, hvc2]; rfl

end Papers.arxiv_1904_12503

end
