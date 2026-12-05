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

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_1907_01210.FlowerGraph
public import Papers.arxiv_1907_01210.PairedDomination

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Petal Packing Bounds, Counterexample on $f_{3 \times 5}$, and Parametric Lower Bound

Formalizes the per-petal packing bounds and unified parametric lower bound for $k$-distance paired
domination of the flower graph $f_{n \times m}$ under standard Lean axioms.

## Main declarations

- **Decidability of petal-incident edges**:
  - `Papers.arxiv_1907_01210.instDecidablePredIsPetalIncidentEdge`
- **Counterexample on $f_{3 \times 5}$**:
  - `Papers.arxiv_1907_01210.counterexampleEdges35`,
    `Papers.arxiv_1907_01210.counterexampleDp35`
  - `Papers.arxiv_1907_01210.isPairedDominatingSet_counterexampleDp35`,
    `Papers.arxiv_1907_01210.card_counterexampleDp35`,
    `Papers.arxiv_1907_01210.counterexample_petal_vertex_bound`
- **Per-petal checkpoint packing and repaired vertex-count bounds**:
  - `Papers.arxiv_1907_01210.ceil_le_card_petalIncident_of_isDisjointEdgeCover`
  - `Papers.arxiv_1907_01210.two_mul_ceil_le_card_matched_petalIncident`
  - `Papers.arxiv_1907_01210.petal_vertex_card_add_one_ge`
  - `Papers.arxiv_1907_01210.petal_vertex_card_ge_of_mod_ne_one`
- **Unified parametric lower bound across all residue classes**:
  - `Papers.arxiv_1907_01210.flowerDistPairedTarget`,
    `Papers.arxiv_1907_01210.flowerDistPairedTarget_def`
  - `Papers.arxiv_1907_01210.flowerDistPairedTarget_le_distPairedDomNum`

## Source correspondence

Corresponds to `arXiv:1907.01210v1`,
`Paired_domination_and_2_paired_domination_of_flower_graph.tex`:
- Section 2, Lemma 2.1 (lines 141–153): per-petal lower bound on vertices and matched
  pairs required to $k$-dominate the degree-$2$ petal sets $V_i$.
- Section 2 (lines 195–349) and Section 3 (lines 402–719): lower-bound arguments for
  $\gamma_p(f_{n \times m})$ ($k = 1$) and $\gamma_p^2(f_{n \times m})$ ($k = 2$), unified here
  into a parametric lower bound valid for every distance threshold $k \ge 1$ and all residue
  classes of $m \bmod 2(k + 1)$.

## Formalization notes

In `arXiv:1907.01210v1`, Lemma 2.1 states that any ($k$-distance) paired dominating set
$D_p$ of $f_{n \times m}$ contains at least $2 \lceil \frac{m - 2(k + 1)}{2(k + 1)} \rceil$
vertices from each degree-$2$ petal set $V_i$. When $m \equiv 1 \pmod{2(k + 1)}$ with
$m \ge 2k + 3$, a boundary petal vertex $v_{i, 1} \in V_i$ can be matched in $\langle D_p \rangle$
to the adjacent inner-cycle vertex $u_i \notin V_i$, contributing $1$ vertex rather than $2$ to
$D_p \cap V_i$. For $(n, m, k) = (3, 5, 1)$, `counterexampleDp35` is a paired dominating set of
cardinality $6$ with $|D_p \cap V_i| = 1 < 2 = 2 \lceil \frac{5 - 4}{4} \rceil$ for every
$i \in \{0, 1, 2\}$. The matched-pair count of edges of the perfect matching incident to $V_i$ is
always at least $\lceil \frac{m - 2(k + 1)}{2(k + 1)} \rceil$
(`ceil_le_card_petalIncident_of_isDisjointEdgeCover`), while $|D_p \cap V_i|$ satisfies
$|D_p \cap V_i| + 1 \ge 2 \lceil \frac{m - 2(k + 1)}{2(k + 1)} \rceil$ unconditionally
(`petal_vertex_card_add_one_ge`) and
$|D_p \cap V_i| \ge 2 \lceil \frac{m - 2(k + 1)}{2(k + 1)} \rceil$ whenever
$m \not\equiv 1 \pmod{2(k + 1)}$ (`petal_vertex_card_ge_of_mod_ne_one`).
-/

@[expose] public section

namespace Papers.arxiv_1907_01210

/-! ### 1. Decidability and Ceiling Arithmetic Preliminaries -/

/-- Decidability of `IsPetalIncidentEdge i` on `Sym2 (FlowerVert n m)`. -/
instance instDecidablePredIsPetalIncidentEdge {n m : ℕ} (i : Fin n) :
    DecidablePred (IsPetalIncidentEdge (n := n) (m := m) i) := fun e ↦
  decidable_of_iff
    (e ∈ (flowerGraph n m).edgeSet ∧ ∃ j : Fin (m - 2), .petal i j ∈ e)
    (by
      rw [isPetalIncidentEdge_iff]
      refine and_congr Iff.rfl
        ⟨fun ⟨j, hj⟩ ↦ ⟨.petal i j, mem_petalSet_iff.mpr ⟨j, rfl⟩, hj⟩, fun ⟨v, hv, hve⟩ ↦ ?_⟩
      obtain ⟨j, rfl⟩ := mem_petalSet_iff.mp hv
      exact ⟨j, hve⟩)

private lemma natCeil_petal_eq_div (m k : ℕ) :
    ⌈((m : ℚ) - 2 * (k + 1)) / (2 * (k + 1))⌉₊ = (m - 1) / (2 * (k + 1)) := by
  let M : ℕ := 2 * (k + 1)
  have hM_def : M = 2 * (k + 1) := rfl
  have hM_cast : (M : ℚ) = 2 * ((k : ℚ) + 1) := by simp [M]
  have hM_pos : (0 : ℚ) < (M : ℚ) := by positivity
  rw [← hM_cast]
  by_cases hm : m ≤ M
  · have hdiv : (m - 1) / M = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv, Nat.ceil_eq_zero, div_nonpos_iff]
    exact Or.inr ⟨sub_nonpos.mpr (Nat.cast_le.mpr hm), hM_pos.le⟩
  · push Not at hm
    let q : ℕ := (m - 1) / M
    have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
    have hmod : M * q + (m - 1) % M = m - 1 := Nat.div_add_mod (m - 1) M
    have hrem_lt : (m - 1) % M < M := Nat.mod_lt (m - 1) (by omega)
    have hmul : M * q = M * (q - 1) + M := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega]
      rw [Nat.mul_add, Nat.mul_one]
    have hnat1 : M * (q - 1) < m - M := by omega
    have hnat2 : m - M ≤ M * q := by omega
    rw [show (m - 1) / M = q from rfl, Nat.ceil_eq_iff (by omega),
      Nat.cast_sub hq_pos, Nat.cast_one, lt_div_iff₀ hM_pos, div_le_iff₀ hM_pos]
    refine ⟨?_, ?_⟩
    · have hq1 : ((M * (q - 1) : ℕ) : ℚ) = ((q : ℚ) - 1) * (M : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_sub hq_pos, Nat.cast_one, mul_comm]
      have hmM : ((m - M : ℕ) : ℚ) = (m : ℚ) - (M : ℚ) := Nat.cast_sub hm.le
      exact hq1 ▸ hmM ▸ Nat.cast_lt.mpr hnat1
    · have hq2 : ((M * q : ℕ) : ℚ) = (q : ℚ) * (M : ℚ) := by rw [Nat.cast_mul, mul_comm]
      have hmM : ((m - M : ℕ) : ℚ) = (m : ℚ) - (M : ℚ) := Nat.cast_sub hm.le
      exact hq2 ▸ hmM ▸ Nat.cast_le.mpr hnat2

private lemma sub_one_div_eq_ite {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    (m - 1) / M = if m % M = 0 then m / M - 1 else m / M := by
  have hdm := Nat.div_add_mod m M
  have hlt := Nat.mod_lt m hM
  split_ifs with hr
  · have hq : 1 ≤ m / M := by
      rcases Nat.eq_zero_or_pos (m / M) with h0 | hp
      · rw [h0, Nat.mul_zero, hr] at hdm; omega
      · exact hp
    have hm1 : m - 1 = (M - 1) + M * (m / M - 1) := by
      have hmul : M * (m / M) = M * (m / M - 1) + M := by
        conv_lhs => rw [show m / M = (m / M - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hm1, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · have hm1 : m - 1 = (m % M - 1) + M * (m / M) := by omega
    rw [hm1, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-! ### 2. Counterexample on $f_{3 \times 5}$ -/

/-- The three boundary matching edges `{u_0, v_{0,0}}, {u_1, v_{1,0}}, {u_2, v_{2,0}}` in
$f_{3 \times 5}$. -/
def counterexampleEdges35 : Finset (Sym2 (FlowerVert 3 5)) :=
  {s(.center 0, .petal 0 ⟨0, by decide⟩),
   s(.center 1, .petal 1 ⟨0, by decide⟩),
   s(.center 2, .petal 2 ⟨0, by decide⟩)}

/-- Definitional expansion of `counterexampleEdges35`. -/
theorem counterexampleEdges35_def :
    counterexampleEdges35 =
      {s(.center 0, .petal 0 ⟨0, by decide⟩),
       s(.center 1, .petal 1 ⟨0, by decide⟩),
       s(.center 2, .petal 2 ⟨0, by decide⟩)} := rfl

/-- The `6`-vertex paired dominating set of $f_{3 \times 5}$ spanned by `counterexampleEdges35`. -/
def counterexampleDp35 : Finset (FlowerVert 3 5) :=
  counterexampleEdges35.biUnion Sym2.toFinset

/-- Definitional expansion of `counterexampleDp35`. -/
theorem counterexampleDp35_def :
    counterexampleDp35 = counterexampleEdges35.biUnion Sym2.toFinset := rfl

private lemma isDisjointEdgeCover_counterexample35 :
    IsDisjointEdgeCover (flowerGraph 3 5) counterexampleEdges35 counterexampleDp35 := by
  rw [isDisjointEdgeCover_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, ?_⟩
  · simp only [counterexampleEdges35, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      exact (SimpleGraph.mem_edgeSet _).mpr (adj_center_petal_iff.mpr (Or.inl ⟨rfl, rfl⟩))
  · simp only [counterexampleEdges35, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he₁ he₂
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
    all_goals first | exact hne rfl | (simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂; grind)
  · ext v
    simp [counterexampleDp35, Sym2.mem_toFinset]

/-- `counterexampleDp35` is a paired dominating set of $f_{3 \times 5}$. -/
theorem isPairedDominatingSet_counterexampleDp35 :
    IsPairedDominatingSet (flowerGraph 3 5) (counterexampleDp35 : Set (FlowerVert 3 5)) := by
  rw [← isDistPairedDominatingSet_one_iff]
  refine isDistPairedDominatingSet_of_isDisjointEdgeCover isDisjointEdgeCover_counterexample35 ?_
  intro v
  cases v with
  | center i =>
    refine ⟨s(.center i, .petal i ⟨0, by decide⟩), ?_, .center i, Sym2.mem_mk_left _ _, by simp⟩
    fin_cases i <;> simp [counterexampleEdges35]
  | petal i j =>
    fin_cases j
    · refine ⟨s(.center i, .petal i ⟨0, by decide⟩), ?_, .petal i ⟨0, by decide⟩,
        Sym2.mem_mk_right _ _, by simp⟩
      fin_cases i <;> simp [counterexampleEdges35]
    · refine ⟨s(.center i, .petal i ⟨0, by decide⟩), ?_, .petal i ⟨0, by decide⟩,
        Sym2.mem_mk_right _ _, ?_⟩
      · fin_cases i <;> simp [counterexampleEdges35]
      · simpa using edist_petal_petal_le (n := 3) (m := 5) i ⟨1, by decide⟩ ⟨0, by decide⟩
    · refine ⟨s(.center (nextCenter i), .petal (nextCenter i) ⟨0, by decide⟩), ?_,
        .center (nextCenter i), Sym2.mem_mk_left _ _, ?_⟩
      · fin_cases i <;> · rw [nextCenter_def]; simp [counterexampleEdges35]
      · rw [SimpleGraph.edist_comm]
        exact edist_center_petal_le_right (n := 3) (m := 5) (by decide) i ⟨2, by decide⟩

/-- `counterexampleDp35` has cardinality `6`. -/
theorem card_counterexampleDp35 : counterexampleDp35.card = 6 := by
  rw [isDisjointEdgeCover_counterexample35.card_eq_two_mul]
  decide

/-- Every petal $V_i$ of $f_{3 \times 5}$ contains exactly `1` vertex of `counterexampleDp35`,
strictly less than $2 \lceil \frac{5 - 4}{4} \rceil = 2$. -/
theorem counterexample_petal_vertex_bound (i : Fin 3) :
    (counterexampleDp35 ∩ petalFinset 3 5 i).card = 1 ∧
      (counterexampleDp35 ∩ petalFinset 3 5 i).card <
        2 * ⌈((5 : ℚ) - 2 * (1 + 1)) / (2 * (1 + 1))⌉₊ := by
  have hcard : (counterexampleDp35 ∩ petalFinset 3 5 i).card = 1 := by
    have heq : counterexampleDp35 ∩ petalFinset 3 5 i = {.petal i ⟨0, by decide⟩} := by
      ext v
      simp only [Finset.mem_inter, counterexampleDp35, counterexampleEdges35, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton, Sym2.mem_toFinset]
      cases v with
      | center a =>
        simp
      | petal a j =>
        simp only [mem_petalFinset_petal_iff, FlowerVert.petal.injEq]
        fin_cases i <;> fin_cases a <;> fin_cases j <;> decide
    rw [heq, Finset.card_singleton]
  refine ⟨hcard, ?_⟩
  have hceil := natCeil_petal_eq_div 5 1
  norm_num at hceil ⊢
  omega

/-! ### 3. Per-Petal Checkpoint Packing and Repaired Vertex-Count Bounds -/

private lemma interior_petal_mem_petalSet {n m k : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    {i : Fin n} {j : Fin (m - 2)} (hj_lo : k ≤ j.val) (hj_hi : j.val + k < m - 2)
    {u : FlowerVert n m} (hdist : (flowerGraph n m).edist (.petal i j) u ≤ k) :
    u ∈ petalSet n m i := by
  by_contra hnot
  rw [edist_petal_eq_of_notMem_petalSet hn hm i j hnot] at hdist
  have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ (flowerGraph n m).edist (.center i) u + (j.val + 1 : ℕ) :=
    (Nat.cast_le.mpr (by omega : k + 1 ≤ j.val + 1)).trans le_add_self
  have h2 : ((k + 1 : ℕ) : ℕ∞) ≤
      (flowerGraph n m).edist (.center (nextCenter i)) u + (m - 2 - j.val : ℕ) :=
    (Nat.cast_le.mpr (by omega : k + 1 ≤ m - 2 - j.val)).trans le_add_self
  exact absurd (Nat.cast_le.mp ((le_min h1 h2).trans hdist)) (by omega)

/-- **Per-Petal Checkpoint Packing Bound**: in any disjoint-edge cover `E` of `D` in
$f_{n \times m}$ whose endpoints `k`-dominate every vertex (`3 ≤ n`, `3 ≤ m`, `1 ≤ k`), at least
$\lceil \frac{m - 2(k + 1)}{2(k + 1)} \rceil$ edges of `E` are incident to `petalSet n m i`. -/
theorem ceil_le_card_petalIncident_of_isDisjointEdgeCover {n m k : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 1 ≤ k)
    {E : Finset (Sym2 (FlowerVert n m))} {D : Finset (FlowerVert n m)}
    (hcov : IsDisjointEdgeCover (flowerGraph n m) E D)
    (hdom : ∀ v, ∃ e ∈ E, ∃ u ∈ e, (flowerGraph n m).edist v u ≤ k) (i : Fin n) :
    ⌈((m : ℚ) - 2 * (k + 1)) / (2 * (k + 1))⌉₊ ≤ (E.filter (IsPetalIncidentEdge i)).card := by
  rw [natCeil_petal_eq_div]
  let M : ℕ := 2 * (k + 1)
  have hM_def : M = 2 * (k + 1) := rfl
  let q₀ : ℕ := (m - 1) / M
  by_cases hq : q₀ = 0
  · change q₀ ≤ _; omega
  have hMq : M * q₀ ≤ m - 1 := Nat.mul_div_le (m - 1) M
  have hchk_bound : ∀ r : Fin q₀, M * r.val + 2 * (k + 1) ≤ m - 1 := fun r ↦ by
    have := (Nat.mul_le_mul_left M r.isLt).trans hMq
    rw [Nat.mul_succ] at this; omega
  let chkIdx (r : Fin q₀) : Fin (m - 2) := ⟨M * r.val + k, by have := hchk_bound r; omega⟩
  have hchk_cover : ∀ r : Fin q₀, ∃ e ∈ E.filter (IsPetalIncidentEdge i),
      ∃ u ∈ e, (flowerGraph n m).edist (.petal i (chkIdx r)) u ≤ k := fun r ↦ by
    obtain ⟨e, heE, u, hue, hdist⟩ := hdom (.petal i (chkIdx r))
    have hcr := hchk_bound r
    have hu_pet := interior_petal_mem_petalSet hn hm (j := chkIdx r)
      (by dsimp [chkIdx]; omega) (by dsimp [chkIdx]; omega) hdist
    exact ⟨e, Finset.mem_filter.mpr ⟨heE, (isDisjointEdgeCover_iff.mp hcov).1 e heE, u, hu_pet,
      hue⟩, u, hue, hdist⟩
  choose f hf using hchk_cover
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    by_contra hne
    obtain ⟨hf₁, u₁, hu₁, hd₁⟩ := hf r₁
    obtain ⟨_, u₂, hu₂, hd₂⟩ := hf r₂
    rw [heq] at hu₁
    have he_edge : f r₂ ∈ (flowerGraph n m).edgeSet :=
      (isDisjointEdgeCover_iff.mp hcov).1 _ (Finset.mem_filter.mp (heq ▸ hf₁)).1
    have hu₁₂ : (flowerGraph n m).edist u₁ u₂ ≤ 1 := by
      induction hr₂ : f r₂ using Sym2.ind with | _ x y =>
      rw [hr₂] at hu₁ hu₂ he_edge; rw [SimpleGraph.mem_edgeSet] at he_edge
      rcases Sym2.mem_iff.mp hu₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hu₂ with rfl | rfl
      · simp
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr he_edge).le
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr he_edge.symm).le
      · simp
    have htri : (flowerGraph n m).edist (.petal i (chkIdx r₁)) (.petal i (chkIdx r₂)) ≤
        ((2 * k + 1 : ℕ) : ℕ∞) := by
      calc (flowerGraph n m).edist (.petal i (chkIdx r₁)) (.petal i (chkIdx r₂))
          ≤ (flowerGraph n m).edist (.petal i (chkIdx r₁)) u₁ +
              ((flowerGraph n m).edist u₁ u₂ +
                (flowerGraph n m).edist u₂ (.petal i (chkIdx r₂))) :=
            SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
        _ ≤ (k : ℕ∞) + (1 + (k : ℕ∞)) := by
            rw [SimpleGraph.edist_comm (u := u₂)]; exact add_le_add hd₁ (add_le_add hu₁₂ hd₂)
        _ = ((2 * k + 1 : ℕ) : ℕ∞) := by
            have : (k : ℕ∞) + (1 + (k : ℕ∞)) = (((k + (1 + k)) : ℕ) : ℕ∞) := by push_cast; rfl
            exact this.trans (by exact_mod_cast (by omega : k + (1 + k) = 2 * k + 1))
    rw [edist_petal_petal_eq hn hm] at htri
    have hnat := Nat.cast_le.mp htri
    have hr₁_lt := hchk_bound r₁; have hr₂_lt := hchk_bound r₂
    rcases lt_or_gt_of_ne (fun h : r₁.val = r₂.val ↦ hne (Fin.ext h)) with hlt | hgt
    · have hdiff : M * r₁.val + M ≤ M * r₂.val := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left M hlt
      have hval : Int.natAbs (((chkIdx r₁).val : ℤ) - (chkIdx r₂).val) = M * r₂.val - M * r₁.val :=
        by dsimp [chkIdx]; omega
      rw [hval] at hnat; omega
    · have hdiff : M * r₂.val + M ≤ M * r₁.val := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left M hgt
      have hval : Int.natAbs (((chkIdx r₁).val : ℤ) - (chkIdx r₂).val) = M * r₁.val - M * r₂.val :=
        by dsimp [chkIdx]; omega
      rw [hval] at hnat; omega
  simpa [q₀, M] using Finset.card_le_card_of_injOn f (s := Finset.univ)
    (fun r _ ↦ (hf r).1) (fun _ _ _ _ h ↦ hf_inj h)

/-- **Matched-Endpoint Bound**: in any disjoint-edge cover `E` of `D` in $f_{n \times m}$ whose
endpoints `k`-dominate every vertex (`3 ≤ n`, `3 ≤ m`, `1 ≤ k`), the matched edges of `E` incident
to `petalSet n m i` span at least $2 \lceil \frac{m - 2(k + 1)}{2(k + 1)} \rceil$ vertices of `D`.
-/
theorem two_mul_ceil_le_card_matched_petalIncident {n m k : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 1 ≤ k)
    {E : Finset (Sym2 (FlowerVert n m))} {D : Finset (FlowerVert n m)}
    (hcov : IsDisjointEdgeCover (flowerGraph n m) E D)
    (hdom : ∀ v, ∃ e ∈ E, ∃ u ∈ e, (flowerGraph n m).edist v u ≤ k) (i : Fin n) :
    2 * ⌈((m : ℚ) - 2 * (k + 1)) / (2 * (k + 1))⌉₊ ≤
      ((E.filter (IsPetalIncidentEdge i)).biUnion Sym2.toFinset).card := by
  set E_i := E.filter (IsPetalIncidentEdge i)
  have hcov_sub : IsDisjointEdgeCover (flowerGraph n m) E_i (E_i.biUnion Sym2.toFinset) := by
    rw [isDisjointEdgeCover_iff]
    refine ⟨fun e he ↦ (isDisjointEdgeCover_iff.mp hcov).1 e (Finset.mem_filter.mp he).1,
      (isDisjointEdgeCover_iff.mp hcov).2.1.mono (fun _ he ↦ (Finset.mem_filter.mp he).1), ?_⟩
    ext v; simp [Sym2.mem_toFinset]
  rw [hcov_sub.card_eq_two_mul]
  exact Nat.mul_le_mul_left 2
    (ceil_le_card_petalIncident_of_isDisjointEdgeCover hn hm hk hcov hdom i)

/-- Decomposition helper bounding interior petal coverage by boundary and interior matching edges.
-/
private lemma petal_interior_cover_decomp {n m k : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 1 ≤ k) (hm_gt : 2 * (k + 1) < m)
    {D : Finset (FlowerVert n m)}
    (hD : IsDistPairedDominatingSet (flowerGraph n m) k (D : Set (FlowerVert n m))) (i : Fin n) :
    ∃ b p : ℕ, b ≤ 2 ∧
      (D ∩ petalFinset n m i).card = b + 2 * p ∧
      m - 2 * (k + 1) ≤ b + 2 * (k + 1) * p := by
  obtain ⟨E, hcov, hdom⟩ := hD.exists_isDisjointEdgeCover
  let eL : Sym2 (FlowerVert n m) := s(.center i, .petal i ⟨0, by omega⟩)
  let eR : Sym2 (FlowerVert n m) := s(.petal i ⟨m - 3, by omega⟩, .center (nextCenter i))
  let E_pet := E.filter (IsPetalIncidentEdge i)
  let E_bdry := E_pet.filter (fun e ↦ e = eL ∨ e = eR)
  let E_int := E_pet.filter (fun e ↦ ¬(e = eL ∨ e = eR))
  have hb_le : E_bdry.card ≤ 2 :=
    (Finset.card_le_card (s := E_bdry) (t := ({eL, eR} : Finset (Sym2 (FlowerVert n m))))
      fun e he ↦ by rcases (Finset.mem_filter.mp he).2 with rfl | rfl <;> simp).trans
      Finset.card_le_two
  have hpart_vert : D ∩ petalFinset n m i =
      E_pet.biUnion (fun e ↦ e.toFinset ∩ petalFinset n m i) := by
    ext v; simp only [Finset.mem_inter, Finset.mem_biUnion, Sym2.mem_toFinset]
    refine ⟨fun ⟨hvD, hvp⟩ ↦ ?_, fun ⟨e, he, hve, hvp⟩ ↦
      ⟨(hcov.mem_iff v).mpr ⟨e, (Finset.mem_filter.mp he).1, hve⟩, hvp⟩⟩
    obtain ⟨e, heE, hve⟩ := (hcov.mem_iff v).mp hvD
    exact ⟨e, Finset.mem_filter.mpr ⟨heE, (isDisjointEdgeCover_iff.mp hcov).1 e heE, v,
      by rwa [← coe_petalFinset, Finset.mem_coe], hve⟩, hve, hvp⟩
  have hdisj_pet : (E_pet : Set (Sym2 (FlowerVert n m))).PairwiseDisjoint
      (fun e ↦ e.toFinset ∩ petalFinset n m i) := fun e₁ he₁ e₂ he₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ Set.disjoint_left.mp
      ((isDisjointEdgeCover_iff.mp hcov).2.1
        (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne)
      (Sym2.mem_toFinset.mp (Finset.mem_inter.mp hv₁).1)
      (Sym2.mem_toFinset.mp (Finset.mem_inter.mp hv₂).1)
  have hcard_bdry : ∀ e ∈ E_bdry, (e.toFinset ∩ petalFinset n m i).card = 1 := fun e he ↦ by
    rcases (Finset.mem_filter.mp he).2 with rfl | rfl
    · rw [show eL.toFinset ∩ petalFinset n m i = {.petal i ⟨0, by omega⟩} by
        ext v; cases v <;> simp [eL]; grind, Finset.card_singleton]
    · rw [show eR.toFinset ∩ petalFinset n m i = {.petal i ⟨m - 3, by omega⟩} by
        ext v; cases v <;> simp [eR]; grind, Finset.card_singleton]
  have hcard_int : ∀ e ∈ E_int, (e.toFinset ∩ petalFinset n m i).card = 2 := fun e he ↦ by
    obtain ⟨he_pet, hnot_bdry⟩ := Finset.mem_filter.mp he
    rcases (isPetalIncidentEdge_iff_cases hm i e).mp (Finset.mem_filter.mp he_pet).2 with
      hL | ⟨j₁, j₂, hj, rfl⟩ | hR
    · exact absurd (Or.inl hL) hnot_bdry
    · rw [show (s(.petal i j₁, .petal i j₂) : Sym2 _).toFinset ∩ petalFinset n m i =
          {.petal i j₁, .petal i j₂} by ext v; cases v <;> simp; grind]
      exact Finset.card_pair fun h ↦ by have := congrArg Fin.val (FlowerVert.petal.inj h).2; omega
    · exact absurd (Or.inr hR) hnot_bdry
  have hD_card : (D ∩ petalFinset n m i).card = E_bdry.card + 2 * E_int.card := by
    rw [hpart_vert, Finset.card_biUnion hdisj_pet,
      ← Finset.sum_filter_add_sum_filter_not E_pet (fun e ↦ e = eL ∨ e = eR),
      Finset.sum_congr rfl hcard_bdry, Finset.sum_congr rfl hcard_int,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm _ 2]
  let I_int : Finset (Fin (m - 2)) :=
    Finset.univ.filter (fun j : Fin (m - 2) ↦ k ≤ j.val ∧ j.val + k < m - 2)
  have hI_card : I_int.card = m - 2 * (k + 1) := by
    have hmap : I_int.map ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico k (m - 2 - k) := by
      ext x
      simp only [I_int, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_Ico]
      exact ⟨fun ⟨j, ⟨h1, h2⟩, hx⟩ ↦ ⟨hx ▸ h1, by omega⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨x, by omega⟩, ⟨h1, by dsimp; omega⟩, rfl⟩⟩
    have hc := congrArg Finset.card hmap; rw [Finset.card_map, Nat.card_Ico] at hc; omega
  let covSet (e : Sym2 (FlowerVert n m)) : Finset (Fin (m - 2)) :=
    I_int.filter (fun j ↦ ∃ u ∈ e, u ∈ petalFinset n m i ∧
      (flowerGraph n m).edist (.petal i j) u ≤ k)
  have hI_sub : I_int ⊆ E_pet.biUnion covSet := fun j hj ↦ by
    obtain ⟨hj_lo, hj_hi⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨e, heE, u, hue, hdist⟩ := hdom (.petal i j)
    have hu_pet := interior_petal_mem_petalSet hn hm hj_lo hj_hi hdist
    exact Finset.mem_biUnion.mpr ⟨e,
      Finset.mem_filter.mpr ⟨heE, (isDisjointEdgeCover_iff.mp hcov).1 e heE, u, hu_pet, hue⟩,
      Finset.mem_filter.mpr ⟨hj, u, hue, by rwa [← Finset.mem_coe, coe_petalFinset], hdist⟩⟩
  have hno_wrap : ∀ j ∈ I_int, ∀ j' : Fin (m - 2),
      (flowerGraph n m).edist (.petal i j) (.petal i j') ≤ k →
        Int.natAbs ((j.val : ℤ) - j'.val) ≤ k := fun j hj j' hdist ↦ by
    obtain ⟨hj_lo, hj_hi⟩ := (Finset.mem_filter.mp hj).2
    rw [edist_petal_petal_eq hn hm] at hdist
    have hnat := Nat.cast_le.mp hdist; have hj'_lt := j'.isLt; omega
  have hcov_bdry : ∀ e ∈ E_bdry, (covSet e).card ≤ 1 := fun e he ↦ by
    rcases (Finset.mem_filter.mp he).2 with rfl | rfl
    · refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ Fin.ext ?_
      have hval : ∀ j ∈ covSet eL, j.val = k := fun j hj ↦ by
        obtain ⟨hjI, u, hue, hup, hdist⟩ := Finset.mem_filter.mp hj
        obtain ⟨hj_lo, _⟩ := (Finset.mem_filter.mp hjI).2
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact absurd hup (notMem_petalFinset_center i i)
        · have habs := hno_wrap j hjI ⟨0, by omega⟩ hdist; dsimp at habs; omega
      rw [hval j₁ hj₁, hval j₂ hj₂]
    · refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ Fin.ext ?_
      have hval : ∀ j ∈ covSet eR, j.val = m - 3 - k := fun j hj ↦ by
        obtain ⟨hjI, u, hue, hup, hdist⟩ := Finset.mem_filter.mp hj
        obtain ⟨_, hj_hi⟩ := (Finset.mem_filter.mp hjI).2
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · have habs := hno_wrap j hjI ⟨m - 3, by omega⟩ hdist; dsimp at habs; omega
        · exact absurd hup (notMem_petalFinset_center i (nextCenter i))
      rw [hval j₁ hj₁, hval j₂ hj₂]
  have hcov_int : ∀ e ∈ E_int, (covSet e).card ≤ 2 * (k + 1) := fun e he ↦ by
    obtain ⟨he_pet, hnot_bdry⟩ := Finset.mem_filter.mp he
    rcases (isPetalIncidentEdge_iff_cases hm i e).mp (Finset.mem_filter.mp he_pet).2 with
      hL | ⟨j₁, j₂, hj₁₂, rfl⟩ | hR
    · exact absurd (Or.inl hL) hnot_bdry
    · let emb : Fin (m - 2) ↪ ℕ := ⟨fun j ↦ j.val + k, fun a b h ↦ Fin.ext (by dsimp at h; omega)⟩
      have hsub : (covSet s(.petal i j₁, .petal i j₂)).map emb ⊆
          Finset.Ico j₁.val (j₁.val + 2 * (k + 1)) := fun x hx ↦ by
        obtain ⟨j, hjcov, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨hjI, u, hue, _, hdist⟩ := Finset.mem_filter.mp hjcov
        rw [Finset.mem_Ico]; change j₁.val ≤ j.val + k ∧ j.val + k < j₁.val + 2 * (k + 1)
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
          · have habs := hno_wrap j hjI _ hdist; omega
      calc (covSet s(.petal i j₁, .petal i j₂)).card
          = ((covSet s(.petal i j₁, .petal i j₂)).map emb).card := (Finset.card_map emb).symm
        _ ≤ (Finset.Ico j₁.val (j₁.val + 2 * (k + 1))).card := Finset.card_le_card hsub
        _ = 2 * (k + 1) := by rw [Nat.card_Ico]; omega
    · exact absurd (Or.inr hR) hnot_bdry
  have hcov_total : m - 2 * (k + 1) ≤ E_bdry.card + 2 * (k + 1) * E_int.card := by
    calc m - 2 * (k + 1) = I_int.card := hI_card.symm
      _ ≤ (E_pet.biUnion covSet).card := Finset.card_le_card hI_sub
      _ ≤ ∑ e ∈ E_pet, (covSet e).card := Finset.card_biUnion_le
      _ = (∑ e ∈ E_bdry, (covSet e).card) + ∑ e ∈ E_int, (covSet e).card :=
          (Finset.sum_filter_add_sum_filter_not E_pet (fun e ↦ e = eL ∨ e = eR) _).symm
      _ ≤ (∑ _e ∈ E_bdry, 1) + ∑ _e ∈ E_int, 2 * (k + 1) :=
          Nat.add_le_add (Finset.sum_le_sum hcov_bdry) (Finset.sum_le_sum hcov_int)
      _ = E_bdry.card + 2 * (k + 1) * E_int.card := by
          simp [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨E_bdry.card, E_int.card, hb_le, hD_card, hcov_total⟩

private lemma two_mul_div_le_of_cover {m M b p : ℕ} (hM : 4 ≤ M) (hm : M < m) (hb : b ≤ 2)
    (hcov : m - M ≤ b + M * p) :
    2 * ((m - 1) / M) ≤ b + 2 * p + 1 ∧ (m % M ≠ 1 → 2 * ((m - 1) / M) ≤ b + 2 * p) := by
  let q₀ : ℕ := (m - 1) / M
  have hq_pos : 1 ≤ q₀ := Nat.div_pos (by omega) (by omega)
  have hdm : M * q₀ + (m - 1) % M = m - 1 := Nat.div_add_mod (m - 1) M
  have hrem : (m - 1) % M < M := Nat.mod_lt (m - 1) (by omega)
  have hcore : 2 * q₀ ≤ b + 2 * p + 1 ∧ ((m - 1) % M ≠ 0 → 2 * q₀ ≤ b + 2 * p) := by
    by_cases hp : q₀ ≤ p
    · exact ⟨by omega, fun _ ↦ by omega⟩
    · have hmul : M * p + M ≤ M * q₀ := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left M (by omega)
      by_cases hp_eq : p + 1 = q₀
      · subst q₀; exact ⟨by omega, fun _ ↦ by omega⟩
      · have hmul2 : M * p + 2 * M ≤ M * q₀ := by
          have := Nat.mul_le_mul_left M (by omega : p + 2 ≤ q₀)
          rwa [Nat.mul_add, Nat.mul_comm M 2] at this
        omega
  refine ⟨hcore.1, fun hmod ↦ hcore.2 fun h0 ↦ hmod ?_⟩
  rw [show m = 1 + M * q₀ by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **Unconditional Repaired Petal Vertex-Count Bound**: for any `k`-distance paired dominating set
`D` of $f_{n \times m}$ (`3 ≤ n`, `3 ≤ m`, `1 ≤ k`) and any petal `i : Fin n`,
$2 \lceil \frac{m - 2(k + 1)}{2(k + 1)} \rceil \le |D \cap V_i| + 1$. -/
theorem petal_vertex_card_add_one_ge {n m k : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 1 ≤ k)
    {D : Finset (FlowerVert n m)}
    (hD : IsDistPairedDominatingSet (flowerGraph n m) k (D : Set (FlowerVert n m))) (i : Fin n) :
    2 * ⌈((m : ℚ) - 2 * (k + 1)) / (2 * (k + 1))⌉₊ ≤ (D ∩ petalFinset n m i).card + 1 := by
  rw [natCeil_petal_eq_div]
  by_cases hm_le : m ≤ 2 * (k + 1)
  · rw [Nat.div_eq_of_lt (by omega)]; omega
  · obtain ⟨b, p, hb, hcard, hcov⟩ := petal_interior_cover_decomp hn hm hk (by omega) hD i
    rw [hcard]
    exact (two_mul_div_le_of_cover (by omega) (by omega) hb hcov).1

/-- **Exact Petal Vertex-Count Bound away from $m \equiv 1 \pmod{2(k + 1)}$**: whenever
`m % (2 * (k + 1)) ≠ 1`, every `k`-distance paired dominating set `D` of $f_{n \times m}$
(`3 ≤ n`, `3 ≤ m`, `1 ≤ k`) contains at least $2 \lceil \frac{m - 2(k + 1)}{2(k + 1)} \rceil$
vertices from each petal `petalFinset n m i`. -/
theorem petal_vertex_card_ge_of_mod_ne_one {n m k : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 1 ≤ k) (hmod : m % (2 * (k + 1)) ≠ 1)
    {D : Finset (FlowerVert n m)}
    (hD : IsDistPairedDominatingSet (flowerGraph n m) k (D : Set (FlowerVert n m))) (i : Fin n) :
    2 * ⌈((m : ℚ) - 2 * (k + 1)) / (2 * (k + 1))⌉₊ ≤ (D ∩ petalFinset n m i).card := by
  rw [natCeil_petal_eq_div]
  by_cases hm_le : m ≤ 2 * (k + 1)
  · rw [Nat.div_eq_of_lt (by omega)]; omega
  · obtain ⟨b, p, hb, hcard, hcov⟩ := petal_interior_cover_decomp hn hm hk (by omega) hD i
    rw [hcard]
    exact (two_mul_div_le_of_cover (by omega) (by omega) hb hcov).2 hmod

/-! ### 4. Unified Parametric Lower Bound Across All Residue Classes -/

private lemma card_filter_lt_or_ge_sub_le {N a b : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (h : ∀ j : Fin N, P j → j.val < a ∨ N - b ≤ j.val) :
    (Finset.univ.filter P).card ≤ a + b := by
  have hsub : (Finset.univ.filter P).map ⟨Fin.val, Fin.val_injective⟩ ⊆
      Finset.Ico 0 a ∪ Finset.Ico (N - b) N := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    rcases h j (Finset.mem_filter.mp hj).2 with h1 | h2
    · exact Or.inl ⟨Nat.zero_le _, h1⟩
    · exact Or.inr ⟨h2, j.isLt⟩
  calc (Finset.univ.filter P).card
      = ((Finset.univ.filter P).map ⟨Fin.val, Fin.val_injective⟩).card :=
          (Finset.card_map _).symm
    _ ≤ (Finset.Ico 0 a ∪ Finset.Ico (N - b) N).card := Finset.card_le_card hsub
    _ ≤ (Finset.Ico 0 a).card + (Finset.Ico (N - b) N).card := Finset.card_union_le _ _
    _ ≤ a + b := by rw [Nat.card_Ico, Nat.card_Ico]; omega

private lemma edist_center_nextCenter_eq_one {n m : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (flowerGraph n m).edist (.center i) (.center (nextCenter i)) = 1 :=
  SimpleGraph.edist_eq_one_iff_adj.mpr
    ((adj_center_center_iff_of_two_le (Nat.le_of_succ_le hn)).mpr (Or.inl rfl))

private lemma card_petal_covered_by_edge_le {n m k : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 1 ≤ k) (i : Fin n) {e : Sym2 (FlowerVert n m)}
    (he : IsPetalIncidentEdge i e) :
    (Finset.univ.filter (fun j : Fin (m - 2) ↦
      ∃ u ∈ e, (flowerGraph n m).edist (.petal i j) u ≤ k)).card ≤ 2 * (k + 1) := by
  classical
  by_cases hm_small : m - 2 ≤ 2 * (k + 1)
  · calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (m - 2))).card :=
          Finset.card_filter_le _ _
      _ = m - 2 := by simp
      _ ≤ 2 * (k + 1) := hm_small
  push Not at hm_small
  rcases (isPetalIncidentEdge_iff_cases hm i e).mp he with rfl | ⟨j₁, j₂, hj₁₂, rfl⟩ | rfl
  · refine (card_filter_lt_or_ge_sub_le (a := k + 1) (b := k - 1) _ fun j ⟨u, hue, hdist⟩ ↦
      ?_).trans (by omega)
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · rw [edist_petal_eq_of_notMem_petalSet hn hm i j (notMem_petalSet_center i i),
        SimpleGraph.edist_self, zero_add, SimpleGraph.edist_comm,
        edist_center_nextCenter_eq_one hn i] at hdist
      have h1 : ((min (j.val + 1) (1 + (m - 2 - j.val)) : ℕ) : ℕ∞) ≤
          min ((j.val + 1 : ℕ) : ℕ∞) (1 + ((m - 2 - j.val : ℕ) : ℕ∞)) :=
        le_min (by exact_mod_cast Nat.min_le_left _ _) (by exact_mod_cast Nat.min_le_right _ _)
      have hmin := Nat.cast_le.mp (h1.trans hdist)
      have := j.isLt; omega
    · rw [edist_petal_petal_eq hn hm] at hdist
      have hnat := Nat.cast_le.mp hdist
      dsimp at hnat; have := j.isLt; omega
  · let shift (j : Fin (m - 2)) : ℕ :=
      if j₁.val ≤ j.val + k then
        if j.val + k - j₁.val < m then j.val + k - j₁.val else j.val + k - j₁.val - m
      else j.val + m + k - j₁.val
    have hshift_inj : Function.Injective shift := by
      intro a b hab
      apply Fin.ext
      dsimp [shift] at hab
      have := a.isLt; have := b.isLt; have := j₁.isLt
      split_ifs at hab <;> omega
    let emb : Fin (m - 2) ↪ ℕ := ⟨shift, hshift_inj⟩
    have hsub : (Finset.univ.filter (fun j : Fin (m - 2) ↦
        ∃ u ∈ (s(.petal i j₁, .petal i j₂) : Sym2 (FlowerVert n m)),
          (flowerGraph n m).edist (.petal i j) u ≤ k)).map emb ⊆
        Finset.Ico 0 (2 * (k + 1)) := by
      intro x hx
      obtain ⟨j, hjf, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨_, u, hue, hdist⟩ := Finset.mem_filter.mp hjf
      rw [Finset.mem_Ico]
      change 0 ≤ shift j ∧ shift j < 2 * (k + 1)
      have hj_lt := j.isLt; have hj₁_lt := j₁.isLt; have hj₂_lt := j₂.isLt
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · rw [edist_petal_petal_eq hn hm] at hdist
        have hnat := Nat.cast_le.mp hdist
        dsimp [shift]; split_ifs <;> omega
      · rw [edist_petal_petal_eq hn hm] at hdist
        have hnat := Nat.cast_le.mp hdist
        dsimp [shift]; split_ifs <;> omega
    calc (Finset.univ.filter _).card
        = ((Finset.univ.filter _).map emb).card := (Finset.card_map emb).symm
      _ ≤ (Finset.Ico 0 (2 * (k + 1))).card := Finset.card_le_card hsub
      _ = 2 * (k + 1) := by simp
  · refine (card_filter_lt_or_ge_sub_le (a := k - 1) (b := k + 1) _ fun j ⟨u, hue, hdist⟩ ↦
      ?_).trans (by omega)
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · rw [edist_petal_petal_eq hn hm] at hdist
      have hnat := Nat.cast_le.mp hdist
      dsimp at hnat; have := j.isLt; omega
    · rw [edist_petal_eq_of_notMem_petalSet hn hm i j
        (notMem_petalSet_center i (nextCenter i)),
        edist_center_nextCenter_eq_one hn i, SimpleGraph.edist_self, zero_add] at hdist
      have h1 : ((min (1 + (j.val + 1)) (m - 2 - j.val) : ℕ) : ℕ∞) ≤
          min (1 + ((j.val + 1 : ℕ) : ℕ∞)) ((m - 2 - j.val : ℕ) : ℕ∞) :=
        le_min (by exact_mod_cast Nat.min_le_left _ _) (by exact_mod_cast Nat.min_le_right _ _)
      have hmin := Nat.cast_le.mp (h1.trans hdist)
      have := j.isLt; omega

private lemma mem_isPetalIncidentEdge_cases {n m : ℕ} (hm : 3 ≤ m) {i : Fin n}
    {e : Sym2 (FlowerVert n m)} (he : IsPetalIncidentEdge i e) {w : FlowerVert n m} (hw : w ∈ e) :
    w = .center i ∨ w = .center (nextCenter i) ∨ ∃ j, w = .petal i j := by
  rcases (isPetalIncidentEdge_iff_cases hm i e).mp he with rfl | ⟨_, _, _, rfl⟩ | rfl
  · rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> exact Or.inr (Or.inr ⟨_, rfl⟩)
  · rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inl rfl)

private lemma edist_center_outerCycle_eq_min {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (a i : Fin n) {w : FlowerVert n m} {e : Sym2 (FlowerVert n m)}
    (he : IsPetalIncidentEdge i e) (hw : w ∈ e) :
    (flowerGraph n m).edist (.center a) w =
      min ((flowerGraph n m).edist (.center a) (.center i) +
            (flowerGraph n m).edist (.center i) w)
          ((flowerGraph n m).edist (.center a) (.center (nextCenter i)) +
            (flowerGraph n m).edist (.center (nextCenter i)) w) := by
  refine le_antisymm (le_min SimpleGraph.edist_triangle SimpleGraph.edist_triangle) ?_
  rcases mem_isPetalIncidentEdge_cases hm he hw with rfl | rfl | ⟨j, rfl⟩
  · exact (min_le_left _ _).trans_eq (by simp)
  · exact (min_le_right _ _).trans_eq (by simp)
  · rw [SimpleGraph.edist_comm (u := FlowerVert.center a) (v := .petal i j),
      edist_petal_eq_of_notMem_petalSet hn hm i j (notMem_petalSet_center i a)]
    refine min_le_min ?_ ?_
    · rw [SimpleGraph.edist_comm (u := FlowerVert.center i) (v := .center a)]
      exact add_le_add le_rfl (by simpa [Nat.cast_add] using edist_center_petal_le_left i j)
    · rw [SimpleGraph.edist_comm (u := FlowerVert.center (nextCenter i)) (v := .center a)]
      exact add_le_add le_rfl (by exact_mod_cast edist_center_petal_le_right hm i j)

private lemma tight_petal_deficit_contradiction {n m k t₀ a b : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 1 ≤ k) (hmt : 2 * (k + 1) * t₀ ≤ m - 2)
    {E : Finset (Sym2 (FlowerVert n m))} {D : Finset (FlowerVert n m)}
    (hcov : IsDisjointEdgeCover (flowerGraph n m) E D)
    (hdom : ∀ v, ∃ e ∈ E, ∃ u ∈ e, (flowerGraph n m).edist v u ≤ k)
    {i : Fin n} (htight : (E.filter (IsPetalIncidentEdge i)).card ≤ t₀)
    {e₀ : Sym2 (FlowerVert n m)} (he₀ : e₀ ∈ E.filter (IsPetalIncidentEdge i))
    (hab : a + b ≤ 2 * k + 1)
    (hP : ∀ j : Fin (m - 2),
      ((∃ u ∈ e₀, (flowerGraph n m).edist (.petal i j) u ≤ k) ∨
        ∃ z ∈ D, z ∉ petalSet n m i ∧ (flowerGraph n m).edist (.petal i j) z ≤ k) →
      j.val < a ∨ m - 2 - b ≤ j.val) : False := by
  classical
  have ht₀_pos : 1 ≤ t₀ := (Finset.card_pos.mpr ⟨e₀, he₀⟩).trans_le htight
  let P (j : Fin (m - 2)) : Prop :=
    (∃ u ∈ e₀, (flowerGraph n m).edist (.petal i j) u ≤ k) ∨
      ∃ z ∈ D, z ∉ petalSet n m i ∧ (flowerGraph n m).edist (.petal i j) z ≤ k
  have hP_card : (Finset.univ.filter P).card ≤ 2 * k + 1 :=
    (card_filter_lt_or_ge_sub_le P hP).trans hab
  let covE (e : Sym2 (FlowerVert n m)) : Finset (Fin (m - 2)) :=
    Finset.univ.filter (fun j : Fin (m - 2) ↦
      ∃ u ∈ e, (flowerGraph n m).edist (.petal i j) u ≤ k)
  have huniv_sub : (Finset.univ : Finset (Fin (m - 2))) ⊆
      Finset.univ.filter P ∪ ((E.filter (IsPetalIncidentEdge i)).erase e₀).biUnion covE := by
    intro j _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    obtain ⟨e, heE, u, hue, hdist⟩ := hdom (.petal i j)
    by_cases hu_pet : u ∈ petalSet n m i
    · have he_pet : e ∈ E.filter (IsPetalIncidentEdge i) := Finset.mem_filter.mpr
        ⟨heE, (isDisjointEdgeCover_iff.mp hcov).1 e heE, u, hu_pet, hue⟩
      by_cases he_eq : e = e₀
      · exact Or.inl ⟨Finset.mem_univ _, Or.inl ⟨u, he_eq ▸ hue, hdist⟩⟩
      · exact Or.inr ⟨e, Finset.mem_erase.mpr ⟨he_eq, he_pet⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hue, hdist⟩⟩
    · exact Or.inl ⟨Finset.mem_univ _,
        Or.inr ⟨u, (hcov.mem_iff u).mpr ⟨e, heE, hue⟩, hu_pet, hdist⟩⟩
  have herase_card : ((E.filter (IsPetalIncidentEdge i)).erase e₀).card ≤ t₀ - 1 := by
    have hc := Finset.card_erase_of_mem he₀
    have hpos : 1 ≤ (E.filter (IsPetalIncidentEdge i)).card := Finset.card_pos.mpr ⟨e₀, he₀⟩
    omega
  have hrest_card :
      (((E.filter (IsPetalIncidentEdge i)).erase e₀).biUnion covE).card ≤
        (t₀ - 1) * (2 * (k + 1)) := by
    calc (((E.filter (IsPetalIncidentEdge i)).erase e₀).biUnion covE).card
        ≤ ∑ e ∈ (E.filter (IsPetalIncidentEdge i)).erase e₀, (covE e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ (E.filter (IsPetalIncidentEdge i)).erase e₀, 2 * (k + 1) :=
          Finset.sum_le_sum fun e he ↦ card_petal_covered_by_edge_le hn hm hk i
            (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
      _ = ((E.filter (IsPetalIncidentEdge i)).erase e₀).card * (2 * (k + 1)) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (t₀ - 1) * (2 * (k + 1)) := Nat.mul_le_mul_right _ herase_card
  have htot : m - 2 ≤ (2 * k + 1) + (t₀ - 1) * (2 * (k + 1)) := by
    calc m - 2 = (Finset.univ : Finset (Fin (m - 2))).card := by simp
      _ ≤ (Finset.univ.filter P ∪
            ((E.filter (IsPetalIncidentEdge i)).erase e₀).biUnion covE).card :=
          Finset.card_le_card huniv_sub
      _ ≤ (Finset.univ.filter P).card +
            (((E.filter (IsPetalIncidentEdge i)).erase e₀).biUnion covE).card :=
          Finset.card_union_le _ _
      _ ≤ (2 * k + 1) + (t₀ - 1) * (2 * (k + 1)) := Nat.add_le_add hP_card hrest_card
  have hmul_id : 2 * (k + 1) * (t₀ - 1) + 2 * (k + 1) = 2 * (k + 1) * t₀ := by
    rw [← Nat.mul_succ, show (t₀ - 1).succ = t₀ by omega]
  rw [Nat.mul_comm (t₀ - 1) (2 * (k + 1))] at htot
  omega

private lemma edist_petal_notMem_le_iff_or {n m k : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    {i : Fin n} {j : Fin (m - 2)} {z : FlowerVert n m} (hz : z ∉ petalSet n m i)
    (hdist : (flowerGraph n m).edist (.petal i j) z ≤ k) :
    ((flowerGraph n m).edist (.center i) z + (j.val + 1 : ℕ) ≤ k) ∨
      ((flowerGraph n m).edist (.center (nextCenter i)) z + (m - 2 - j.val : ℕ) ≤ k) := by
  rw [edist_petal_eq_of_notMem_petalSet hn hm i j hz] at hdist
  rcases le_total ((flowerGraph n m).edist (.center i) z + (j.val + 1 : ℕ))
    ((flowerGraph n m).edist (.center (nextCenter i)) z + (m - 2 - j.val : ℕ)) with hle | hle
  · rw [min_eq_left hle] at hdist; exact Or.inl hdist
  · rw [min_eq_right hle] at hdist; exact Or.inr hdist

private lemma tight_petal_edge_eq_interior {n m k t₀ : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 1 ≤ k) (hmt : 2 * (k + 1) * t₀ ≤ m - 2)
    {E : Finset (Sym2 (FlowerVert n m))} {D : Finset (FlowerVert n m)}
    (hcov : IsDisjointEdgeCover (flowerGraph n m) E D)
    (hdom : ∀ v, ∃ e ∈ E, ∃ u ∈ e, (flowerGraph n m).edist v u ≤ k)
    {i : Fin n} (htight : (E.filter (IsPetalIncidentEdge i)).card ≤ t₀)
    {e₀ : Sym2 (FlowerVert n m)} (he₀ : e₀ ∈ E.filter (IsPetalIncidentEdge i)) :
    ∃ j₁ j₂ : Fin (m - 2), j₂.val = j₁.val + 1 ∧ e₀ = s(.petal i j₁, .petal i j₂) := by
  have ht₀_pos : 1 ≤ t₀ := (Finset.card_pos.mpr ⟨e₀, he₀⟩).trans_le htight
  have hm_ge : 2 * (k + 1) ≤ m - 2 := by
    have := Nat.mul_le_mul_left (2 * (k + 1)) ht₀_pos; omega
  rcases (isPetalIncidentEdge_iff_cases hm i e₀).mp (Finset.mem_filter.mp he₀).2 with
    rfl | hinter | rfl
  · exfalso
    refine tight_petal_deficit_contradiction hn hm hk hmt hcov hdom htight he₀
      (a := k + 1) (b := k) (by omega) fun j hj ↦ ?_
    rcases hj with ⟨u, hue, hdist⟩ | ⟨z, _, hz_not, hdist⟩
    · rcases Sym2.mem_iff.mp hue with rfl | rfl
      · rcases edist_petal_notMem_le_iff_or hn hm (notMem_petalSet_center i i) hdist with h1 | h2
        · have := Nat.cast_le.mp (le_add_self.trans h1); omega
        · have := Nat.cast_le.mp (le_add_self.trans h2); have := j.isLt; omega
      · rw [edist_petal_petal_eq hn hm] at hdist
        have hnat := Nat.cast_le.mp hdist; dsimp at hnat; have := j.isLt; omega
    · rcases edist_petal_notMem_le_iff_or hn hm hz_not hdist with h1 | h2
      · have := Nat.cast_le.mp (le_add_self.trans h1); omega
      · have := Nat.cast_le.mp (le_add_self.trans h2); have := j.isLt; omega
  · exact hinter
  · exfalso
    refine tight_petal_deficit_contradiction hn hm hk hmt hcov hdom htight he₀
      (a := k) (b := k + 1) (by omega) fun j hj ↦ ?_
    rcases hj with ⟨u, hue, hdist⟩ | ⟨z, _, hz_not, hdist⟩
    · rcases Sym2.mem_iff.mp hue with rfl | rfl
      · rw [edist_petal_petal_eq hn hm] at hdist
        have hnat := Nat.cast_le.mp hdist; dsimp at hnat; have := j.isLt; omega
      · rcases edist_petal_notMem_le_iff_or hn hm
          (notMem_petalSet_center i (nextCenter i)) hdist with h1 | h2
        · have := Nat.cast_le.mp (le_add_self.trans h1); omega
        · have := Nat.cast_le.mp (le_add_self.trans h2); have := j.isLt; omega
    · rcases edist_petal_notMem_le_iff_or hn hm hz_not hdist with h1 | h2
      · have := Nat.cast_le.mp (le_add_self.trans h1); omega
      · have := Nat.cast_le.mp (le_add_self.trans h2); have := j.isLt; omega

private lemma tight_petal_exists_lt_right {n m k t₀ : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 1 ≤ k) (hmt : 2 * (k + 1) * t₀ ≤ m - 2)
    {E : Finset (Sym2 (FlowerVert n m))} {D : Finset (FlowerVert n m)}
    (hcov : IsDisjointEdgeCover (flowerGraph n m) E D)
    (hdom : ∀ v, ∃ e ∈ E, ∃ u ∈ e, (flowerGraph n m).edist v u ≤ k)
    {i : Fin n} (htight : (E.filter (IsPetalIncidentEdge i)).card ≤ t₀)
    {e₀ : Sym2 (FlowerVert n m)} (he₀ : e₀ ∈ E.filter (IsPetalIncidentEdge i))
    {w : FlowerVert n m} (hw : w ∈ e₀) {d₀ : ℕ} (hd₀ : d₀ ≤ k)
    (hw_left : (flowerGraph n m).edist (.center i) w = d₀)
    (hw_le : (d₀ : ℕ∞) ≤ (flowerGraph n m).edist (.center (nextCenter i)) w) :
    ∃ z ∈ D, z ∉ petalSet n m i ∧ (flowerGraph n m).edist (.center (nextCenter i)) z < d₀ := by
  by_contra hall
  push Not at hall
  obtain ⟨j₁, j₂, hj₁₂, rfl⟩ := tight_petal_edge_eq_interior hn hm hk hmt hcov hdom htight he₀
  have ht₀_pos : 1 ≤ t₀ := (Finset.card_pos.mpr ⟨_, he₀⟩).trans_le htight
  have hm_ge : 2 * (k + 1) ≤ m - 2 := by
    have := Nat.mul_le_mul_left (2 * (k + 1)) ht₀_pos; omega
  obtain ⟨jw, rfl, hjw_pair⟩ : ∃ jw, w = .petal i jw ∧ (jw = j₁ ∨ jw = j₂) := by
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact ⟨j₁, rfl, Or.inl rfl⟩
    · exact ⟨j₂, rfl, Or.inr rfl⟩
  have hjw_val : jw.val + 1 = d₀ := by
    have heq := hw_left
    rw [SimpleGraph.edist_comm,
      edist_petal_eq_of_notMem_petalSet hn hm i jw (notMem_petalSet_center i i),
      SimpleGraph.edist_self, zero_add, SimpleGraph.edist_comm,
      edist_center_nextCenter_eq_one hn i] at heq
    have hle_r : (d₀ : ℕ∞) ≤ ((m - 2 - jw.val : ℕ) : ℕ∞) := by
      have hw_r := hw_le
      rw [SimpleGraph.edist_comm,
        edist_petal_eq_of_notMem_petalSet hn hm i jw
          (notMem_petalSet_center i (nextCenter i)),
        SimpleGraph.edist_self, zero_add] at hw_r
      exact hw_r.trans (min_le_right _ _)
    have hnat_r : d₀ ≤ m - 2 - jw.val := Nat.cast_le.mp hle_r
    have hright_gt : (d₀ : ℕ∞) < 1 + ((m - 2 - jw.val : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : d₀ < 1 + (m - 2 - jw.val))
    rcases le_total ((jw.val + 1 : ℕ) : ℕ∞) (1 + ((m - 2 - jw.val : ℕ) : ℕ∞)) with hle | hle
    · rw [min_eq_left hle] at heq; exact Nat.cast_injective heq
    · rw [min_eq_right hle] at heq; exact absurd (heq ▸ hright_gt) (lt_irrefl _)
  refine tight_petal_deficit_contradiction hn hm hk hmt hcov hdom htight he₀
    (a := d₀ + k + 1) (b := k - d₀) (by omega) fun j hj ↦ ?_
  rcases hj with ⟨u, hue, hdist⟩ | ⟨z, hzD, hz_not, hdist⟩
  · rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
      · rw [edist_petal_petal_eq hn hm] at hdist
        have hnat := Nat.cast_le.mp hdist
        have := j.isLt; have := j₁.isLt; have := j₂.isLt
        rcases hjw_pair with rfl | rfl <;> omega
  · rcases edist_petal_notMem_le_iff_or hn hm hz_not hdist with h1 | h2
    · have := Nat.cast_le.mp (le_add_self.trans h1); omega
    · have h2' : ((d₀ + (m - 2 - j.val) : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
        rw [Nat.cast_add]; exact (add_le_add (hall z hzD hz_not) le_rfl).trans h2
      have := Nat.cast_le.mp h2'; have := j.isLt; omega

private lemma tight_petal_exists_lt_left {n m k t₀ : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 1 ≤ k) (hmt : 2 * (k + 1) * t₀ ≤ m - 2)
    {E : Finset (Sym2 (FlowerVert n m))} {D : Finset (FlowerVert n m)}
    (hcov : IsDisjointEdgeCover (flowerGraph n m) E D)
    (hdom : ∀ v, ∃ e ∈ E, ∃ u ∈ e, (flowerGraph n m).edist v u ≤ k)
    {i : Fin n} (htight : (E.filter (IsPetalIncidentEdge i)).card ≤ t₀)
    {e₀ : Sym2 (FlowerVert n m)} (he₀ : e₀ ∈ E.filter (IsPetalIncidentEdge i))
    {w : FlowerVert n m} (hw : w ∈ e₀) {d₀ : ℕ} (hd₀ : d₀ ≤ k)
    (hw_right : (flowerGraph n m).edist (.center (nextCenter i)) w = d₀)
    (hw_le : (d₀ : ℕ∞) ≤ (flowerGraph n m).edist (.center i) w) :
    ∃ z ∈ D, z ∉ petalSet n m i ∧ (flowerGraph n m).edist (.center i) z < d₀ := by
  by_contra hall
  push Not at hall
  obtain ⟨j₁, j₂, hj₁₂, rfl⟩ := tight_petal_edge_eq_interior hn hm hk hmt hcov hdom htight he₀
  have ht₀_pos : 1 ≤ t₀ := (Finset.card_pos.mpr ⟨_, he₀⟩).trans_le htight
  have hm_ge : 2 * (k + 1) ≤ m - 2 := by
    have := Nat.mul_le_mul_left (2 * (k + 1)) ht₀_pos; omega
  obtain ⟨jw, rfl, hjw_pair⟩ : ∃ jw, w = .petal i jw ∧ (jw = j₁ ∨ jw = j₂) := by
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact ⟨j₁, rfl, Or.inl rfl⟩
    · exact ⟨j₂, rfl, Or.inr rfl⟩
  have hjw_val : m - 2 - jw.val = d₀ := by
    have heq := hw_right
    rw [SimpleGraph.edist_comm,
      edist_petal_eq_of_notMem_petalSet hn hm i jw (notMem_petalSet_center i (nextCenter i)),
      edist_center_nextCenter_eq_one hn i, SimpleGraph.edist_self, zero_add] at heq
    have hle_l := hw_le.trans (edist_center_petal_le_left i jw)
    have hnat_l : d₀ ≤ jw.val + 1 := Nat.cast_le.mp (by simpa [Nat.cast_add] using hle_l)
    have hleft_gt : (d₀ : ℕ∞) < 1 + ((jw.val + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : d₀ < 1 + (jw.val + 1))
    rcases le_total (1 + ((jw.val + 1 : ℕ) : ℕ∞)) ((m - 2 - jw.val : ℕ) : ℕ∞) with hle | hle
    · rw [min_eq_left hle] at heq; exact absurd (heq ▸ hleft_gt) (lt_irrefl _)
    · rw [min_eq_right hle] at heq; exact Nat.cast_injective heq
  refine tight_petal_deficit_contradiction hn hm hk hmt hcov hdom htight he₀
    (a := k - d₀) (b := d₀ + k + 1) (by omega) fun j hj ↦ ?_
  rcases hj with ⟨u, hue, hdist⟩ | ⟨z, hzD, hz_not, hdist⟩
  · rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
      · rw [edist_petal_petal_eq hn hm] at hdist
        have hnat := Nat.cast_le.mp hdist
        have := j.isLt; have := j₁.isLt; have := j₂.isLt
        rcases hjw_pair with rfl | rfl <;> omega
  · rcases edist_petal_notMem_le_iff_or hn hm hz_not hdist with h1 | h2
    · have h1' : ((d₀ + (j.val + 1) : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
        rw [Nat.cast_add]; exact (add_le_add (hall z hzD hz_not) le_rfl).trans h1
      have := Nat.cast_le.mp h1'; omega
    · have := Nat.cast_le.mp (le_add_self.trans h2); have := j.isLt; omega

private def IsCoreEdge {n m : ℕ} (t₀ : ℕ) (E : Finset (Sym2 (FlowerVert n m)))
    (e : Sym2 (FlowerVert n m)) : Prop :=
  e ∈ E ∧ ((∃ i : Fin n, e = centerEdge n m i) ∨
    ∃ i : Fin n, t₀ + 1 ≤ (E.filter (IsPetalIncidentEdge i)).card ∧ IsPetalIncidentEdge i e)

private lemma min_adj_branch {c₁ c₂ d : ℕ} {x y : ℕ∞}
    (hc₁ : c₁ ≤ c₂ + 1) (hc₂ : c₂ ≤ c₁ + 1)
    (hmin : min ((c₁ : ℕ∞) + x) ((c₂ : ℕ∞) + y) ≤ d) :
    ((c₁ : ℕ∞) + x ≤ d ∧ x ≤ y) ∨ ((c₂ : ℕ∞) + y ≤ d ∧ y ≤ x) := by
  rcases le_total x y with hxy | hyx
  · rcases le_total ((c₁ : ℕ∞) + x) ((c₂ : ℕ∞) + y) with hs | hs
    · rw [min_eq_left hs] at hmin; exact Or.inl ⟨hmin, hxy⟩
    · rw [min_eq_right hs] at hmin
      have hy : y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) (le_add_self.trans hmin)
      have hx : x ≠ ⊤ := ne_top_of_le_ne_top hy hxy
      lift x to ℕ using hx with nx
      lift y to ℕ using hy with ny
      have h1 : nx ≤ ny := Nat.cast_le.mp hxy
      have h2 : c₂ + ny ≤ c₁ + nx := Nat.cast_le.mp (by simpa [Nat.cast_add] using hs)
      have hd_nat : c₂ + ny ≤ d := Nat.cast_le.mp (by simpa [Nat.cast_add] using hmin)
      by_cases h_eq : ny ≤ nx
      · exact Or.inr ⟨hmin, Nat.cast_le.mpr h_eq⟩
      · exact Or.inl ⟨by exact_mod_cast (by omega : c₁ + nx ≤ d), hxy⟩
  · rcases le_total ((c₁ : ℕ∞) + x) ((c₂ : ℕ∞) + y) with hs | hs
    · rw [min_eq_left hs] at hmin
      have hx : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) (le_add_self.trans hmin)
      have hy : y ≠ ⊤ := ne_top_of_le_ne_top hx hyx
      lift x to ℕ using hx with nx
      lift y to ℕ using hy with ny
      have h1 : ny ≤ nx := Nat.cast_le.mp hyx
      have h2 : c₁ + nx ≤ c₂ + ny := Nat.cast_le.mp (by simpa [Nat.cast_add] using hs)
      have hd_nat : c₁ + nx ≤ d := Nat.cast_le.mp (by simpa [Nat.cast_add] using hmin)
      by_cases h_eq : nx ≤ ny
      · exact Or.inl ⟨hmin, Nat.cast_le.mpr h_eq⟩
      · exact Or.inr ⟨by exact_mod_cast (by omega : c₂ + ny ≤ d), hyx⟩
    · rw [min_eq_right hs] at hmin; exact Or.inr ⟨hmin, hyx⟩

private lemma exists_core_edge_center_le {n m k t₀ : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 1 ≤ k) (hmt : 2 * (k + 1) * t₀ ≤ m - 2)
    {E : Finset (Sym2 (FlowerVert n m))} {D : Finset (FlowerVert n m)}
    (hcov : IsDisjointEdgeCover (flowerGraph n m) E D)
    (hdom : ∀ v, ∃ e ∈ E, ∃ u ∈ e, (flowerGraph n m).edist v u ≤ k) :
    ∀ (d : ℕ), d ≤ k → ∀ (a : Fin n),
      (∃ w ∈ D, (flowerGraph n m).edist (.center a) w ≤ d) →
        ∃ e, IsCoreEdge t₀ E e ∧ ∃ u ∈ e, (flowerGraph n m).edist (.center a) u ≤ d := by
  intro d
  refine Nat.strong_induction_on d fun d ih hdk a ⟨w, hwD, hdist⟩ ↦ ?_
  obtain ⟨e₀, he₀E, hwe₀⟩ := (hcov.mem_iff w).mp hwD
  have he₀_edge : e₀ ∈ (flowerGraph n m).edgeSet := (isDisjointEdgeCover_iff.mp hcov).1 e₀ he₀E
  rcases (mem_edgeSet_iff_centerEdge_or_isPetalIncidentEdge
    (Nat.le_of_succ_le hn) e₀).mp he₀_edge with hc | ⟨i, hi⟩
  · exact ⟨e₀, ⟨he₀E, Or.inl hc⟩, w, hwe₀, hdist⟩
  · by_cases hsurp : t₀ + 1 ≤ (E.filter (IsPetalIncidentEdge i)).card
    · exact ⟨e₀, ⟨he₀E, Or.inr ⟨i, hsurp, hi⟩⟩, w, hwe₀, hdist⟩
    · have htight : (E.filter (IsPetalIncidentEdge i)).card ≤ t₀ := by omega
      have he₀_pet : e₀ ∈ E.filter (IsPetalIncidentEdge i) := Finset.mem_filter.mpr ⟨he₀E, hi⟩
      rw [edist_center_outerCycle_eq_min hn hm a i hi hwe₀,
        edist_center_center_eq hn, edist_center_center_eq hn] at hdist
      have h_adj1 : cycleDist a i ≤ cycleDist a (nextCenter i) + 1 := by
        have := cycleDist_triangle a (nextCenter i) i
        rw [cycleDist_comm (nextCenter i) i] at this
        exact this.trans (Nat.add_le_add_left (cycleDist_nextCenter_le_one i) _)
      have h_adj2 : cycleDist a (nextCenter i) ≤ cycleDist a i + 1 :=
        (cycleDist_triangle a i (nextCenter i)).trans
          (Nat.add_le_add_left (cycleDist_nextCenter_le_one i) _)
      rcases min_adj_branch h_adj1 h_adj2 hdist with ⟨hL, hle_w⟩ | ⟨hR, hle_w⟩
      · have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top d) (le_add_self.trans hL)
        lift (flowerGraph n m).edist (.center i) w to ℕ using hfin with d₀ hd₀_eq
        have hsum_d : cycleDist a i + d₀ ≤ d := Nat.cast_le.mp (by simpa [Nat.cast_add] using hL)
        obtain ⟨z, hzD, _, hz_lt⟩ := tight_petal_exists_lt_right hn hm hk hmt hcov hdom htight
          he₀_pet hwe₀ (by omega : d₀ ≤ k) hd₀_eq.symm hle_w
        lift (flowerGraph n m).edist (.center (nextCenter i)) z to ℕ using ne_top_of_lt hz_lt
          with dz hdz
        have hdz_lt : dz < d₀ := Nat.cast_lt.mp hz_lt
        obtain ⟨e, he_core, u, hue, hu_le⟩ := ih (d₀ - 1) (by omega) (by omega) (nextCenter i)
          ⟨z, hzD, hdz.symm.le.trans (Nat.cast_le.mpr (by omega))⟩
        refine ⟨e, he_core, u, hue, ?_⟩
        calc (flowerGraph n m).edist (.center a) u
            ≤ (flowerGraph n m).edist (.center a) (.center i) +
                ((flowerGraph n m).edist (.center i) (.center (nextCenter i)) +
                  (flowerGraph n m).edist (.center (nextCenter i)) u) :=
              SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
          _ ≤ (cycleDist a i : ℕ∞) + (1 + ((d₀ - 1 : ℕ) : ℕ∞)) := by
              rw [edist_center_center_eq hn, edist_center_nextCenter_eq_one hn]
              exact add_le_add le_rfl (add_le_add le_rfl hu_le)
          _ ≤ (d : ℕ∞) := by
              have h1 : (cycleDist a i : ℕ∞) + (1 + ((d₀ - 1 : ℕ) : ℕ∞)) =
                  ((cycleDist a i + (1 + (d₀ - 1)) : ℕ) : ℕ∞) := by push_cast; rfl
              exact h1 ▸ Nat.cast_le.mpr (by omega)
      · have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top d) (le_add_self.trans hR)
        lift (flowerGraph n m).edist (.center (nextCenter i)) w to ℕ using hfin with d₀ hd₀_eq
        have hsum_d : cycleDist a (nextCenter i) + d₀ ≤ d :=
          Nat.cast_le.mp (by simpa [Nat.cast_add] using hR)
        obtain ⟨z, hzD, _, hz_lt⟩ := tight_petal_exists_lt_left hn hm hk hmt hcov hdom htight
          he₀_pet hwe₀ (by omega : d₀ ≤ k) hd₀_eq.symm hle_w
        lift (flowerGraph n m).edist (.center i) z to ℕ using ne_top_of_lt hz_lt with dz hdz
        have hdz_lt : dz < d₀ := Nat.cast_lt.mp hz_lt
        obtain ⟨e, he_core, u, hue, hu_le⟩ := ih (d₀ - 1) (by omega) (by omega) i
          ⟨z, hzD, hdz.symm.le.trans (Nat.cast_le.mpr (by omega))⟩
        refine ⟨e, he_core, u, hue, ?_⟩
        calc (flowerGraph n m).edist (.center a) u
            ≤ (flowerGraph n m).edist (.center a) (.center (nextCenter i)) +
                ((flowerGraph n m).edist (.center (nextCenter i)) (.center i) +
                  (flowerGraph n m).edist (.center i) u) :=
              SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
          _ ≤ (cycleDist a (nextCenter i) : ℕ∞) + (1 + ((d₀ - 1 : ℕ) : ℕ∞)) := by
              rw [edist_center_center_eq hn,
                SimpleGraph.edist_comm (u := FlowerVert.center (nextCenter i)) (v := .center i),
                edist_center_nextCenter_eq_one hn]
              exact add_le_add le_rfl (add_le_add le_rfl hu_le)
          _ ≤ (d : ℕ∞) := by
              have h1 : (cycleDist a (nextCenter i) : ℕ∞) + (1 + ((d₀ - 1 : ℕ) : ℕ∞)) =
                  ((cycleDist a (nextCenter i) + (1 + (d₀ - 1)) : ℕ) : ℕ∞) := by push_cast; rfl
              exact h1 ▸ Nat.cast_le.mpr (by omega)

private lemma prevCenter_iterate_nextCenter_iterate {n : ℕ} (x : Fin n) :
    ∀ d : ℕ, prevCenter^[d] (nextCenter^[d] x) = x
  | 0 => rfl
  | d + 1 => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply' (@nextCenter n),
      prevCenter_nextCenter, prevCenter_iterate_nextCenter_iterate x d]

private lemma nextCenter_iterate_prevCenter_iterate {n : ℕ} (x : Fin n) :
    ∀ d : ℕ, nextCenter^[d] (prevCenter^[d] x) = x
  | 0 => rfl
  | d + 1 => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply' (@prevCenter n),
      nextCenter_prevCenter, nextCenter_iterate_prevCenter_iterate x d]

private lemma val_nextCenter_iterate {n : ℕ} (x : Fin n) :
    ∀ d : ℕ, (nextCenter^[d] x).val = (x.val + d) % n
  | 0 => (Nat.mod_eq_of_lt x.isLt).symm
  | d + 1 => by
    rw [Function.iterate_succ_apply', nextCenter_def, val_nextCenter_iterate x d]
    dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma cycleDist_le_exists_iterate {n : ℕ} (a b : Fin n) {q : ℕ}
    (h : cycleDist a b ≤ q) :
    ∃ d ≤ q, a = prevCenter^[d] b ∨ a = nextCenter^[d] b := by
  rw [cycleDist_def] at h
  have ha := a.isLt; have hb := b.isLt
  rcases le_total
    (if a.val ≤ b.val then b.val - a.val else b.val + n - a.val)
    (if b.val ≤ a.val then a.val - b.val else a.val + n - b.val) with hle | hle
  · rw [min_eq_left hle] at h
    let d := if a.val ≤ b.val then b.val - a.val else b.val + n - a.val
    have hnext : nextCenter^[d] a = b := by
      apply Fin.ext; rw [val_nextCenter_iterate]; dsimp [d]
      split_ifs with hab
      · rw [Nat.add_sub_of_le hab, Nat.mod_eq_of_lt hb]
      · rw [show a.val + (b.val + n - a.val) = b.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    exact ⟨d, h, Or.inl (by rw [← hnext, prevCenter_iterate_nextCenter_iterate])⟩
  · rw [min_eq_right hle] at h
    let d := if b.val ≤ a.val then a.val - b.val else a.val + n - b.val
    have hnext : nextCenter^[d] b = a := by
      apply Fin.ext; rw [val_nextCenter_iterate]; dsimp [d]
      split_ifs with hba
      · rw [Nat.add_sub_of_le hba, Nat.mod_eq_of_lt ha]
      · rw [show b.val + (a.val + n - b.val) = a.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    exact ⟨d, h, Or.inr hnext.symm⟩

private lemma cyclic_arc_cover_bound {n B : ℕ} {S : Finset (Fin n)} {hS : Fin n → ℕ}
    (hstep : ∀ a : Fin n, hS a ≤ hS (prevCenter a) + 1)
    (hsum : ∀ a : Fin n, hS a + hS (nextCenter a) ≤ B)
    (hwit : ∀ a : Fin n, ∃ i ∈ S, cycleDist a i ≤ hS a ∨ cycleDist a (nextCenter i) ≤ hS a) :
    n ≤ (B + 2) * S.card := by
  let q : ℕ := B / 2
  let s₀ : ℕ := B - q
  let arc (i : Fin n) : Finset (Fin n) :=
    (Finset.range (B + 2)).image (fun t ↦ nextCenter^[t] (prevCenter^[s₀] i))
  have h_in_arc : ∀ (x i : Fin n),
      (cycleDist x i ≤ q ∨ cycleDist x (nextCenter i) ≤ q) →
        ∃ t, (B = 2 * q + 1 → 1 ≤ t) ∧ t < B + 2 ∧
          x = nextCenter^[t] (prevCenter^[s₀] i) := by
    intro x i hdist
    let st := prevCenter^[s₀] i
    have hi_st : i = nextCenter^[s₀] st := (nextCenter_iterate_prevCenter_iterate i s₀).symm
    have hni_st : nextCenter i = nextCenter^[s₀ + 1] st := by
      rw [Function.iterate_succ_apply', ← hi_st]
    rcases hdist with h1 | h2
    · obtain ⟨d, hdq, hxd | hxd⟩ := cycleDist_le_exists_iterate x i h1
      · refine ⟨s₀ - d, fun _ ↦ by omega, by omega, ?_⟩
        change x = nextCenter^[s₀ - d] st
        rw [hxd, hi_st]
        conv_lhs => rw [show s₀ = d + (s₀ - d) by omega]
        rw [Function.iterate_add_apply, prevCenter_iterate_nextCenter_iterate]
      · refine ⟨s₀ + d, fun _ ↦ by omega, by omega, ?_⟩
        change x = nextCenter^[s₀ + d] st
        rw [hxd, hi_st, ← Function.iterate_add_apply, add_comm d s₀]
    · obtain ⟨d, hdq, hxd | hxd⟩ := cycleDist_le_exists_iterate x (nextCenter i) h2
      · refine ⟨s₀ + 1 - d, fun _ ↦ by omega, by omega, ?_⟩
        change x = nextCenter^[s₀ + 1 - d] st
        rw [hxd, hni_st]
        conv_lhs => rw [show s₀ + 1 = d + (s₀ + 1 - d) by omega]
        rw [Function.iterate_add_apply, prevCenter_iterate_nextCenter_iterate]
      · refine ⟨s₀ + 1 + d, fun _ ↦ by omega, by omega, ?_⟩
        change x = nextCenter^[s₀ + 1 + d] st
        rw [hxd, hni_st, ← Function.iterate_add_apply, add_comm d (s₀ + 1)]
  have huniv : (Finset.univ : Finset (Fin n)) ⊆ S.biUnion arc := by
    intro a _
    rw [Finset.mem_biUnion]
    by_cases ha_le : hS a ≤ q
    · obtain ⟨i, hiS, hci⟩ := hwit a
      obtain ⟨t, -, ht_lt, hxt⟩ := h_in_arc a i
        (hci.imp (fun h ↦ h.trans ha_le) (fun h ↦ h.trans ha_le))
      exact ⟨i, hiS, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht_lt, hxt.symm⟩⟩
    · have hsum_prev : hS (prevCenter a) + hS a ≤ B := by simpa using hsum (prevCenter a)
      have hstep_a := hstep a
      have hB_odd : B = 2 * q + 1 := by omega
      have hna_le : hS (nextCenter a) ≤ q := by have := hsum a; omega
      obtain ⟨i, hiS, hci⟩ := hwit (nextCenter a)
      obtain ⟨t, ht1, ht_lt, hxt⟩ := h_in_arc (nextCenter a) i
        (hci.imp (fun h ↦ h.trans hna_le) (fun h ↦ h.trans hna_le))
      have ht_pos : 1 ≤ t := ht1 hB_odd
      have ha_eq : a = nextCenter^[t - 1] (prevCenter^[s₀] i) := by
        apply nextCenter_injective
        have hsucc : nextCenter (nextCenter^[t - 1] (prevCenter^[s₀] i)) =
            nextCenter^[t] (prevCenter^[s₀] i) := by
          rw [← Function.iterate_succ_apply' (@nextCenter n), show (t - 1).succ = t by omega]
        exact hxt.trans hsucc.symm
      exact ⟨i, hiS, Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), ha_eq.symm⟩⟩
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (S.biUnion arc).card := Finset.card_le_card huniv
    _ ≤ ∑ i ∈ S, (arc i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, (B + 2) := Finset.sum_le_sum fun i _ ↦
        Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = (B + 2) * S.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Parametric target value for the `k`-distance paired domination number
$\gamma_p^k(f_{n \times m})$ across all residue classes of `m` modulo `2 * (k + 1)`. -/
def flowerDistPairedTarget (n m k : ℕ) : ℕ :=
  let M := 2 * (k + 1)
  let t := m / M
  let r := m % M
  if r = 0 then 2 * (n * (t - 1) + (n + 1) / 2)
  else if r = 1 then 2 * (n * t)
  else
    let s := M + 2 - r
    2 * (n * t + (n + s - 1) / s)

/-- Definitional expansion of `flowerDistPairedTarget`. -/
theorem flowerDistPairedTarget_def (n m k : ℕ) :
    flowerDistPairedTarget n m k =
      (let M := 2 * (k + 1)
       let t := m / M
       let r := m % M
       if r = 0 then 2 * (n * (t - 1) + (n + 1) / 2)
       else if r = 1 then 2 * (n * t)
       else
         let s := M + 2 - r
         2 * (n * t + (n + s - 1) / s)) := rfl

/-- **Unified Parametric Lower Bound**: for `3 ≤ n`, `1 ≤ k`, and `max 3 (k + 1) ≤ m`, every
`k`-distance paired dominating set of $f_{n \times m}$ has cardinality at least
`flowerDistPairedTarget n m k`, so
`flowerDistPairedTarget n m k ≤ distPairedDomNum (flowerGraph n m) k`. -/
theorem flowerDistPairedTarget_le_distPairedDomNum {n m k : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m) :
    flowerDistPairedTarget n m k ≤ distPairedDomNum (flowerGraph n m) k := by
  classical
  have hm3 : 3 ≤ m := (le_max_left 3 (k + 1)).trans hm
  have hmk : k + 1 ≤ m := (le_max_right 3 (k + 1)).trans hm
  rw [le_distPairedDomNum_iff (hasNoIsolatedVertices_flowerGraph hn hm3) hk]
  intro D hD
  obtain ⟨E, hcov, hdom⟩ := hD.exists_isDisjointEdgeCover
  rw [hcov.card_eq_two_mul]
  let M : ℕ := 2 * (k + 1)
  have hM_def : M = 2 * (k + 1) := rfl
  let t : ℕ := m / M
  let r : ℕ := m % M
  let t₀ : ℕ := if r = 0 then t - 1 else t
  let E_cen := E.filter (fun e ↦ ∃ i : Fin n, e = centerEdge n m i)
  let E_pet (i : Fin n) := E.filter (IsPetalIncidentEdge i)
  have hE_part : E.card = E_cen.card + ∑ i : Fin n, (E_pet i).card := by
    have hdisj_pet : (((Finset.univ : Finset (Fin n)) : Set (Fin n))).PairwiseDisjoint E_pet :=
      fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun e hi hj ↦
        hij (isPetalIncidentEdge_unique (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    have hdisj_cen : Disjoint E_cen (Finset.univ.biUnion E_pet) := by
      refine Finset.disjoint_left.mpr fun e hc hp ↦ ?_
      obtain ⟨_, i, rfl⟩ := Finset.mem_filter.mp hc
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
      exact not_isPetalIncidentEdge_centerEdge j i (Finset.mem_filter.mp hj).2
    have hunion : E = E_cen ∪ Finset.univ.biUnion E_pet := by
      ext e
      simp only [E_cen, E_pet, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      refine ⟨fun heE ↦ ?_, fun h ↦ by rcases h with ⟨heE, _⟩ | ⟨_, heE, _⟩ <;> exact heE⟩
      rcases (mem_edgeSet_iff_centerEdge_or_isPetalIncidentEdge (Nat.le_of_succ_le hn) e).mp
        ((isDisjointEdgeCover_iff.mp hcov).1 e heE) with hc | ⟨i, hi⟩
      · exact Or.inl ⟨heE, hc⟩
      · exact Or.inr ⟨i, heE, hi⟩
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj_cen, Finset.card_biUnion hdisj_pet]
  have ht₀_le : ∀ i : Fin n, t₀ ≤ (E_pet i).card := by
    intro i
    have hceil := ceil_le_card_petalIncident_of_isDisjointEdgeCover hn hm3 hk hcov hdom i
    rw [natCeil_petal_eq_div, show 2 * (k + 1) = M from rfl,
      sub_one_div_eq_ite (by omega) (by omega)] at hceil
    exact hceil
  by_cases hr1 : r = 1
  · have htarget : flowerDistPairedTarget n m k = 2 * (n * t) := by
      simp [flowerDistPairedTarget, M, t, r, hr1]
    rw [htarget]
    refine Nat.mul_le_mul_left 2 ?_
    have ht₀_eq : t₀ = t := by simp [t₀, hr1]
    calc n * t = ∑ _i : Fin n, t₀ := by simp [ht₀_eq, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i : Fin n, (E_pet i).card := Finset.sum_le_sum fun i _ ↦ ht₀_le i
      _ ≤ E_cen.card + ∑ i : Fin n, (E_pet i).card := Nat.le_add_left _ _
      _ = E.card := hE_part.symm
  · let r' : ℕ := if r = 0 then M else r
    have hr'_bounds : 2 ≤ r' ∧ r' ≤ M := by
      have hlt : r < M := Nat.mod_lt m (by omega)
      dsimp [r']; split_ifs <;> omega
    have hm_decomp : m - 2 = M * t₀ + (r' - 2) := by
      have hdm : M * t + r = m := Nat.div_add_mod m M
      dsimp [t₀, r']
      split_ifs with hr0
      · have ht_pos : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with h0 | hp
          · rw [h0, Nat.mul_zero, hr0] at hdm; omega
          · exact hp
        have hmul : M * t = M * (t - 1) + M := by
          conv_lhs => rw [show t = (t - 1).succ by omega]
          rw [Nat.mul_succ]
        omega
      · omega
    have hmt : 2 * (k + 1) * t₀ ≤ m - 2 := by rw [← hM_def]; omega
    let S_cen : Finset (Fin n) := Finset.univ.filter (fun i ↦ centerEdge n m i ∈ E)
    let S_surp : Finset (Fin n) := Finset.univ.filter (fun i ↦ t₀ + 1 ≤ (E_pet i).card)
    let S : Finset (Fin n) := S_cen ∪ S_surp
    have hScen_card : S_cen.card = E_cen.card := by
      have himg : S_cen.image (centerEdge n m) = E_cen := by
        ext e
        simp only [S_cen, E_cen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hiE, heq⟩ ↦ ⟨heq ▸ hiE, i, heq.symm⟩,
          fun ⟨heE, i, heq⟩ ↦ ⟨i, heq ▸ heE, heq.symm⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (centerEdge_injective hn)]
    have hS_le_E : n * t₀ + S.card ≤ E.card := by
      have hsurp_sum : n * t₀ + S_surp.card ≤ ∑ i : Fin n, (E_pet i).card := by
        have hpt : ∀ i : Fin n, t₀ + (if i ∈ S_surp then 1 else 0) ≤ (E_pet i).card := by
          intro i
          by_cases hi : i ∈ S_surp
          · simp only [hi, ↓reduceIte]; exact (Finset.mem_filter.mp hi).2
          · simp only [hi, ↓reduceIte, add_zero]; exact ht₀_le i
        calc n * t₀ + S_surp.card
            = (∑ _i : Fin n, t₀) + ∑ i : Fin n, (if i ∈ S_surp then 1 else 0) := by
                simp [Finset.sum_const, smul_eq_mul]
          _ = ∑ i : Fin n, (t₀ + if i ∈ S_surp then 1 else 0) := Finset.sum_add_distrib.symm
          _ ≤ ∑ i : Fin n, (E_pet i).card := Finset.sum_le_sum fun i _ ↦ hpt i
      have hScard : S.card ≤ S_cen.card + S_surp.card := Finset.card_union_le _ _
      omega
    have hcore_to_S : ∀ (a : Fin n) {e : Sym2 (FlowerVert n m)} {u : FlowerVert n m},
        IsCoreEdge t₀ E e → u ∈ e →
          ∃ i ∈ S, (cycleDist a i : ℕ∞) ≤ (flowerGraph n m).edist (.center a) u ∨
            (cycleDist a (nextCenter i) : ℕ∞) ≤ (flowerGraph n m).edist (.center a) u := by
      intro a e u ⟨heE, hcore⟩ hue
      rcases hcore with ⟨i, rfl⟩ | ⟨i, hsurp, hi⟩
      · have hiS : i ∈ S := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heE⟩)
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact ⟨i, hiS, Or.inl (edist_center_center_eq hn a i).ge⟩
        · exact ⟨i, hiS, Or.inr (edist_center_center_eq hn a (nextCenter i)).ge⟩
      · have hiS : i ∈ S :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurp⟩)
        rw [edist_center_outerCycle_eq_min hn hm3 a i hi hue,
          edist_center_center_eq hn, edist_center_center_eq hn]
        rcases le_total
          ((cycleDist a i : ℕ∞) + (flowerGraph n m).edist (.center i) u)
          ((cycleDist a (nextCenter i) : ℕ∞) +
            (flowerGraph n m).edist (.center (nextCenter i)) u) with hle | hle
        · exact ⟨i, hiS, Or.inl ((le_add_of_nonneg_right zero_le).trans_eq (min_eq_left hle).symm)⟩
        · exact ⟨i, hiS, Or.inr ((le_add_of_nonneg_right zero_le).trans_eq (min_eq_right hle).symm)⟩
    let U_S : Finset (Fin n) := S.biUnion (fun i ↦ {i, nextCenter i})
    have hUS_ne : U_S.Nonempty := by
      let a₀ : Fin n := ⟨0, by omega⟩
      obtain ⟨e₀, he₀E, w₀, hw₀, hd₀⟩ := hdom (.center a₀)
      obtain ⟨ec, hec, uc, huc, _⟩ := exists_core_edge_center_le hn hm3 hk hmt hcov hdom
        k le_rfl a₀ ⟨w₀, (hcov.mem_iff w₀).mpr ⟨e₀, he₀E, hw₀⟩, hd₀⟩
      obtain ⟨i, hiS, _⟩ := hcore_to_S a₀ hec huc
      exact ⟨i, Finset.mem_biUnion.mpr ⟨i, hiS, by simp⟩⟩
    let hS (a : Fin n) : ℕ := U_S.inf' hUS_ne (cycleDist a)
    have hhS_le_z : ∀ (a : Fin n) {z : FlowerVert n m}, z ∈ D →
        (flowerGraph n m).edist (.center a) z ≤ k →
          (hS a : ℕ∞) ≤ (flowerGraph n m).edist (.center a) z := by
      intro a z hzD hzk
      have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hzk
      lift (flowerGraph n m).edist (.center a) z to ℕ using hfin with dz hdz
      obtain ⟨ec, hec, uc, huc, hduc⟩ := exists_core_edge_center_le hn hm3 hk hmt hcov hdom
        dz (Nat.cast_le.mp hzk) a ⟨z, hzD, hdz.symm.le⟩
      obtain ⟨i, hiS, hi_le | hni_le⟩ := hcore_to_S a hec huc
      · have hiU : i ∈ U_S := Finset.mem_biUnion.mpr ⟨i, hiS, by simp⟩
        exact (Nat.cast_le.mpr (Finset.inf'_le _ hiU)).trans (hi_le.trans hduc)
      · have hniU : nextCenter i ∈ U_S := Finset.mem_biUnion.mpr ⟨i, hiS, by simp⟩
        exact (Nat.cast_le.mpr (Finset.inf'_le _ hniU)).trans (hni_le.trans hduc)
    have hhS_le_k : ∀ a : Fin n, hS a ≤ k := by
      intro a
      obtain ⟨e₀, he₀E, w₀, hw₀, hd₀⟩ := hdom (.center a)
      exact Nat.cast_le.mp
        ((hhS_le_z a ((hcov.mem_iff w₀).mpr ⟨e₀, he₀E, hw₀⟩) hd₀).trans hd₀)
    have hhS_step : ∀ a : Fin n, hS a ≤ hS (prevCenter a) + 1 := by
      intro a
      obtain ⟨b, hbU, hb_eq⟩ := Finset.exists_mem_eq_inf' hUS_ne (cycleDist (prevCenter a))
      change hS (prevCenter a) = cycleDist (prevCenter a) b at hb_eq
      calc hS a ≤ cycleDist a b := Finset.inf'_le _ hbU
        _ ≤ cycleDist a (prevCenter a) + cycleDist (prevCenter a) b := cycleDist_triangle _ _ _
        _ ≤ 1 + hS (prevCenter a) := by
            have h1 : cycleDist a (prevCenter a) ≤ 1 := by
              simpa [cycleDist_comm] using cycleDist_nextCenter_le_one (prevCenter a)
            omega
        _ = hS (prevCenter a) + 1 := Nat.add_comm _ _
    have hhS_wit : ∀ a : Fin n,
        ∃ i ∈ S, cycleDist a i ≤ hS a ∨ cycleDist a (nextCenter i) ≤ hS a := by
      intro a
      obtain ⟨b, hbU, hb_eq⟩ := Finset.exists_mem_eq_inf' hUS_ne (cycleDist a)
      change hS a = cycleDist a b at hb_eq
      obtain ⟨i, hiS, hbi⟩ := Finset.mem_biUnion.mp hbU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbi
      rcases hbi with hbi | hbi <;> subst b
      · exact ⟨i, hiS, Or.inl hb_eq.symm.le⟩
      · exact ⟨i, hiS, Or.inr hb_eq.symm.le⟩
    let B : ℕ := M - r'
    have hhS_sum : ∀ a : Fin n, hS a + hS (nextCenter a) ≤ B := by
      intro a
      by_cases haS : a ∈ S
      · have haU : a ∈ U_S := Finset.mem_biUnion.mpr ⟨a, haS, by simp⟩
        have hnaU : nextCenter a ∈ U_S := Finset.mem_biUnion.mpr ⟨a, haS, by simp⟩
        have h1 : hS a ≤ 0 := (Finset.inf'_le _ haU).trans_eq (cycleDist_self a)
        have h2 : hS (nextCenter a) ≤ 0 :=
          (Finset.inf'_le _ hnaU).trans_eq (cycleDist_self (nextCenter a))
        omega
      · by_cases hr'2 : r' = 2
        · have := hhS_le_k a; have := hhS_le_k (nextCenter a); omega
        · have htight_a : (E_pet a).card ≤ t₀ := by
            by_contra hgt
            exact haS (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
          let P_ext (j : Fin (m - 2)) : Prop :=
            ∃ z ∈ D, z ∉ petalSet n m a ∧ (flowerGraph n m).edist (.petal a j) z ≤ k
          have hP_ext_card :
              (Finset.univ.filter P_ext).card ≤ (k - hS a) + (k - hS (nextCenter a)) := by
            refine card_filter_lt_or_ge_sub_le P_ext fun j ⟨z, hzD, hz_not, hdist⟩ ↦ ?_
            rcases edist_petal_notMem_le_iff_or hn hm3 hz_not hdist with h1 | h2
            · have hhS_z := hhS_le_z a hzD ((le_add_of_nonneg_right zero_le).trans h1)
              have hsum : ((hS a + (j.val + 1) : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
                rw [Nat.cast_add]; exact (add_le_add hhS_z le_rfl).trans h1
              have := Nat.cast_le.mp hsum; omega
            · have hhS_z := hhS_le_z (nextCenter a) hzD
                ((le_add_of_nonneg_right zero_le).trans h2)
              have hsum : ((hS (nextCenter a) + (m - 2 - j.val) : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
                rw [Nat.cast_add]; exact (add_le_add hhS_z le_rfl).trans h2
              have := Nat.cast_le.mp hsum; have := j.isLt; omega
          let covA (e : Sym2 (FlowerVert n m)) : Finset (Fin (m - 2)) :=
            Finset.univ.filter (fun j : Fin (m - 2) ↦
              ∃ u ∈ e, (flowerGraph n m).edist (.petal a j) u ≤ k)
          have huniv_a : (Finset.univ : Finset (Fin (m - 2))) ⊆
              Finset.univ.filter P_ext ∪ (E_pet a).biUnion covA := by
            intro j _
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
            obtain ⟨e, heE, u, hue, hdist⟩ := hdom (.petal a j)
            by_cases hu_pet : u ∈ petalSet n m a
            · exact Or.inr ⟨e, Finset.mem_filter.mpr
                ⟨heE, (isDisjointEdgeCover_iff.mp hcov).1 e heE, u, hu_pet, hue⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hue, hdist⟩⟩
            · exact Or.inl ⟨Finset.mem_univ _,
                ⟨u, (hcov.mem_iff u).mpr ⟨e, heE, hue⟩, hu_pet, hdist⟩⟩
          have hpet_card : ((E_pet a).biUnion covA).card ≤ M * t₀ := by
            calc ((E_pet a).biUnion covA).card
                ≤ ∑ e ∈ E_pet a, (covA e).card := Finset.card_biUnion_le
              _ ≤ ∑ _e ∈ E_pet a, M := Finset.sum_le_sum fun e he ↦
                  card_petal_covered_by_edge_le hn hm3 hk a (Finset.mem_filter.mp he).2
              _ = (E_pet a).card * M := by simp [Finset.sum_const, smul_eq_mul]
              _ ≤ t₀ * M := Nat.mul_le_mul_right M htight_a
              _ = M * t₀ := Nat.mul_comm _ _
          have htot_a : m - 2 ≤ (k - hS a) + (k - hS (nextCenter a)) + M * t₀ := by
            calc m - 2 = (Finset.univ : Finset (Fin (m - 2))).card := by simp
              _ ≤ (Finset.univ.filter P_ext ∪ (E_pet a).biUnion covA).card :=
                  Finset.card_le_card huniv_a
              _ ≤ (Finset.univ.filter P_ext).card + ((E_pet a).biUnion covA).card :=
                  Finset.card_union_le _ _
              _ ≤ (k - hS a) + (k - hS (nextCenter a)) + M * t₀ :=
                  Nat.add_le_add hP_ext_card hpet_card
          have := hhS_le_k a; have := hhS_le_k (nextCenter a); omega
    have hn_le : n ≤ (B + 2) * S.card := cyclic_arc_cover_bound hhS_step hhS_sum hhS_wit
    have hdiv_le : (n + (B + 2) - 1) / (B + 2) ≤ S.card := by
      have hlt : n + (B + 2) - 1 < (S.card + 1) * (B + 2) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
      have hdiv_lt : (n + (B + 2) - 1) / (B + 2) < S.card + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
      omega
    by_cases hr0 : r = 0
    · have htarget : flowerDistPairedTarget n m k = 2 * (n * (t - 1) + (n + 1) / 2) := by
        simp [flowerDistPairedTarget, M, t, r, hr0]
      have ht₀_eq : t₀ = t - 1 := by simp [t₀, hr0]
      have hB2_eq : B + 2 = 2 := by dsimp [B, r']; split_ifs; omega
      have hn1 : n + 2 - 1 = n + 1 := by omega
      rw [hB2_eq, hn1] at hdiv_le
      rw [ht₀_eq] at hS_le_E
      rw [htarget]
      exact Nat.mul_le_mul_left 2 (by omega)
    · have htarget :
          flowerDistPairedTarget n m k =
            2 * (n * t + (n + (M + 2 - r) - 1) / (M + 2 - r)) := by
        simp [flowerDistPairedTarget, M, t, r, hr0, hr1]
      have ht₀_eq : t₀ = t := by simp [t₀, hr0]
      have hB2_eq : B + 2 = M + 2 - r := by
        have hlt : r < M := Nat.mod_lt m (by omega)
        dsimp [B, r']; split_ifs; omega
      rw [hB2_eq] at hdiv_le
      rw [ht₀_eq] at hS_le_E
      rw [htarget]
      exact Nat.mul_le_mul_left 2 (by omega)

end Papers.arxiv_1907_01210
