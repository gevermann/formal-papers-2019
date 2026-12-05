module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1911_07154.CongestCovers
public import Papers.arxiv_1911_07154.HuangPettie
public import Papers.arxiv_1911_07154.Rounding
public import Papers.arxiv_1911_07154.SourceDetection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacency-Matrix Algebra, Algorithm 1 Parameters, and Single-Scale Hopset Size

This module provides the deterministic adjacency-row algebra, Algorithm 1 parameter definitions,
cluster/center helpers, scale-`κ` hopset adjacency matrix `scaleHopsetAdj`, and its edge-count
bound (`main.tex:87, 252-283`) for Yasamin Nazari, *Sparse Hopsets in Congested Clique*
(`arXiv:1911.07154`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Adjacency-Weight Matrix Algebra -/

/-- Reconstruct an undirected graph from an adjacency-weight matrix `A : V → V → ℝ≥0∞`: an edge
`{u, v}` is present iff `u ≠ v` and both `A u v < ⊤` and `A v u < ⊤`. -/
def graphOfAdj {V : Type u} (A : V → V → ℝ≥0∞) : SimpleGraph V where
  Adj u v := u ≠ v ∧ A u v < ⊤ ∧ A v u < ⊤
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Reconstruct symmetric real edge weights from `A : V → V → ℝ≥0∞` via `min (A u v) (A v u)`. -/
noncomputable def weightOfAdj {V : Type u} (A : V → V → ℝ≥0∞) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (min (A u v) (A v u)).toReal, fun u v ↦ by
    dsimp only; rw [min_comm]⟩

/-- Adjacency characterization for `graphOfAdj`. -/
theorem graphOfAdj_adj_iff {V : Type u} {A : V → V → ℝ≥0∞} {u v : V} :
    (graphOfAdj A).Adj u v ↔ u ≠ v ∧ A u v < ⊤ ∧ A v u < ⊤ := by
  exact Iff.rfl

/-- Evaluation of `weightOfAdj` on an unordered pair `s(u, v)`. -/
theorem weightOfAdj_mk {V : Type u} (A : V → V → ℝ≥0∞) (u v : V) :
    weightOfAdj A s(u, v) = (min (A u v) (A v u)).toReal := by
  unfold weightOfAdj; simp only [Sym2.lift_mk]

/-- Pointwise minimum of two adjacency-weight matrices `A` and `B`. -/
@[expose]
def minAdj {V : Type u} (A B : V → V → ℝ≥0∞) (u v : V) : ℝ≥0∞ :=
  min (A u v) (B u v)

/-- Evaluation of `minAdj` as the pointwise minimum of entries. -/
theorem minAdj_eq_min {V : Type u} (A B : V → V → ℝ≥0∞) (u v : V) :
    minAdj A B u v = min (A u v) (B u v) :=
  rfl

/-- Associativity of pointwise minimum on adjacency-weight matrices. -/
theorem minAdj_assoc {V : Type u} (A B C : V → V → ℝ≥0∞) :
    minAdj (minAdj A B) C = minAdj A (minAdj B C) := by
  funext u v; exact min_assoc _ _ _

/-- Empty-graph adjacency-weight matrix (`0` on diagonal, `⊤` off-diagonal). -/
@[expose]
def botAdj (V : Type u) [DecidableEq V] (u v : V) : ℝ≥0∞ :=
  if u = v then 0 else ⊤

/-- Diagonal entry of `botAdj` is `0`. -/
theorem botAdj_self (V : Type u) [DecidableEq V] (u : V) : botAdj V u u = 0 := by
  simp [botAdj]

/-- Off-diagonal entry of `botAdj` is `⊤`. -/
theorem botAdj_ne {V : Type u} [DecidableEq V] {u v : V} (h : u ≠ v) : botAdj V u v = ⊤ := by
  simp [botAdj, h]

/-- Symmetry of `botAdj`. -/
theorem botAdj_symm (V : Type u) [DecidableEq V] (u v : V) : botAdj V u v = botAdj V v u := by
  unfold botAdj; by_cases h : u = v <;> simp [h, Ne.symm]

/-- The graph induced by `botAdj` is the empty graph `⊥`. -/
theorem graphOfAdj_botAdj (V : Type u) [DecidableEq V] : graphOfAdj (botAdj V) = ⊥ := by
  ext u v; rw [graphOfAdj_adj_iff]
  by_cases h : u = v <;> simp [botAdj, h]

/-- `botAdj` is a right identity for `minAdj` on zero-diagonal matrices. -/
theorem minAdj_botAdj_right {V : Type u} [DecidableEq V] {A : V → V → ℝ≥0∞}
    (hA : ∀ u, A u u = 0) : minAdj A (botAdj V) = A := by
  funext u v; unfold minAdj botAdj
  by_cases h : u = v
  · subst h; simp [hA u]
  · simp [h]

/-- Pointwise minimum preserves matrix symmetry. -/
theorem minAdj_symm {V : Type u} {A B : V → V → ℝ≥0∞}
    (hA : ∀ u v, A u v = A v u) (hB : ∀ u v, B u v = B v u) (u v : V) :
    minAdj A B u v = minAdj A B v u := by
  unfold minAdj; rw [hA u v, hB u v]

/-- Pointwise minimum preserves zero diagonal entries. -/
theorem minAdj_diag {V : Type u} {A B : V → V → ℝ≥0∞}
    (hA : ∀ u, A u u = 0) (hB : ∀ u, B u u = 0) (u : V) :
    minAdj A B u u = 0 := by
  unfold minAdj; rw [hA u, hB u, min_self]

/-- The adjacency-weight matrix of the empty graph `⊥` is `botAdj V`. -/
theorem adjWeight_bot {V : Type u} [DecidableEq V] (w : Sym2 V → ℝ) :
    adjWeight (⊥ : SimpleGraph V) w = botAdj V := by
  funext u v
  unfold botAdj
  by_cases h : u = v
  · subst h; simp [adjWeight_self]
  · simp [h, adjWeight_of_not_adj]

/-- The adjacency-weight matrix of a graph union `(G ⊔ H, unionWeight G H w wH)` equals the
pointwise minimum `minAdj (adjWeight G w) (adjWeight H wH)`. -/
theorem adjWeight_union_eq_min {V : Type u} {G H : SimpleGraph V} {w wH : Sym2 V → ℝ}
    (u v : V) :
    adjWeight (G ⊔ H) (unionWeight G H w wH) u v =
      minAdj (adjWeight G w) (adjWeight H wH) u v := by
  unfold minAdj
  by_cases huv : u = v
  · subst huv; simp [adjWeight_self]
  · by_cases hG : G.Adj u v <;> by_cases hH : H.Adj u v
    · rw [adjWeight_of_adj (Or.inl hG), adjWeight_of_adj hG, adjWeight_of_adj hH,
        unionWeight_of_adj_both G H w wH hG hH]
      rcases le_total (w s(u, v)) (wH s(u, v)) with hle | hle
      · rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_ofReal hle)]
      · rw [min_eq_right hle, min_eq_right (ENNReal.ofReal_le_ofReal hle)]
    · rw [adjWeight_of_adj (Or.inl hG), adjWeight_of_adj hG, adjWeight_of_not_adj huv hH,
        min_top_right, unionWeight_of_adj_left_only G H w wH hG hH]
    · rw [adjWeight_of_adj (Or.inr hH), adjWeight_of_not_adj huv hG, adjWeight_of_adj hH,
        min_top_left, unionWeight_of_adj_right_only G H w wH hG hH]
    · have hU : ¬ (G ⊔ H).Adj u v := fun h ↦ h.elim hG hH
      rw [adjWeight_of_not_adj huv hU, adjWeight_of_not_adj huv hG, adjWeight_of_not_adj huv hH,
        min_self]

/-- Round-trip identity `adjWeight (graphOfAdj A) (weightOfAdj A) = A` for symmetric
zero-diagonal matrices. -/
theorem adjWeight_graphOfAdj {V : Type u} {A : V → V → ℝ≥0∞}
    (hsym : ∀ u v, A u v = A v u) (hdiag : ∀ u, A u u = 0) :
    adjWeight (graphOfAdj A) (weightOfAdj A) = A := by
  funext u v
  by_cases huv : u = v
  · subst huv; rw [adjWeight_self, hdiag]
  · by_cases hfin : A u v < ⊤
    · have hadj : (graphOfAdj A).Adj u v := ⟨huv, hfin, hsym u v ▸ hfin⟩
      rw [adjWeight_of_adj hadj, weightOfAdj_mk, hsym v u, min_self,
        ENNReal.ofReal_toReal hfin.ne]
    · have htop : A u v = ⊤ := top_unique (le_of_not_gt hfin)
      have hnadj : ¬ (graphOfAdj A).Adj u v := fun h ↦ hfin h.2.1
      rw [adjWeight_of_not_adj huv hnadj, htop]

/-- Round-trip identity `graphOfAdj (adjWeight G w) = G`. -/
theorem graphOfAdj_adjWeight {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    graphOfAdj (adjWeight G w) = G := by
  ext u v
  rw [graphOfAdj_adj_iff]
  constructor
  · rintro ⟨hne, hlt, _⟩
    by_contra hnadj
    rw [adjWeight_of_not_adj hne hnadj] at hlt
    exact lt_irrefl ⊤ hlt
  · intro hadj
    refine ⟨G.ne_of_adj hadj, ?_, ?_⟩
    · rw [adjWeight_of_adj hadj]; exact ENNReal.ofReal_lt_top
    · rw [adjWeight_of_adj hadj.symm]; exact ENNReal.ofReal_lt_top

/-- Taking the pointwise minimum of symmetric adjacency matrices corresponds to graph union. -/
theorem graphOfAdj_minAdj {V : Type u} {A B : V → V → ℝ≥0∞}
    (hAsym : ∀ u v, A u v = A v u) (hBsym : ∀ u v, B u v = B v u) :
    graphOfAdj (minAdj A B) = graphOfAdj A ⊔ graphOfAdj B := by
  ext u v
  simp only [SimpleGraph.sup_adj, graphOfAdj_adj_iff, minAdj, min_lt_iff]
  constructor
  · rintro ⟨hne, hA | hB, _⟩
    · exact Or.inl ⟨hne, hA, hAsym u v ▸ hA⟩
    · exact Or.inr ⟨hne, hB, hBsym u v ▸ hB⟩
  · rintro (⟨hne, hA, hA'⟩ | ⟨hne, hB, hB'⟩)
    · exact ⟨hne, Or.inl hA, Or.inl hA'⟩
    · exact ⟨hne, Or.inr hB, Or.inr hB'⟩

/-- On every edge of `graphOfAdj A ⊔ graphOfAdj B`, `weightOfAdj (minAdj A B)` agrees with
`unionWeight`. -/
theorem weightOfAdj_minAdj_eq_unionWeight {V : Type u} {A B : V → V → ℝ≥0∞}
    (hAsym : ∀ u v, A u v = A v u) (hBsym : ∀ u v, B u v = B v u)
    ⦃u v : V⦄ (hadj : (graphOfAdj A ⊔ graphOfAdj B).Adj u v) :
    weightOfAdj (minAdj A B) s(u, v) =
      unionWeight (graphOfAdj A) (graphOfAdj B) (weightOfAdj A) (weightOfAdj B) s(u, v) := by
  rw [weightOfAdj_mk]
  simp only [minAdj, hAsym v u, hBsym v u, min_self]
  by_cases hA : (graphOfAdj A).Adj u v
  · by_cases hB : (graphOfAdj B).Adj u v
    · rw [unionWeight_of_adj_both _ _ _ _ hA hB, weightOfAdj_mk, weightOfAdj_mk,
        hAsym v u, hBsym v u, min_self, min_self]
      have hAfin : A u v ≠ ⊤ := hA.2.1.ne
      have hBfin : B u v ≠ ⊤ := hB.2.1.ne
      rcases le_total (A u v) (B u v) with hle | hle
      · rw [min_eq_left hle, min_eq_left (ENNReal.toReal_mono hBfin hle)]
      · rw [min_eq_right hle, min_eq_right (ENNReal.toReal_mono hAfin hle)]
    · have hBtop : B u v = ⊤ := by
        by_contra hnt
        exact hB ⟨hA.1, lt_top_iff_ne_top.mpr hnt, hBsym u v ▸ lt_top_iff_ne_top.mpr hnt⟩
      rw [unionWeight_of_adj_left_only _ _ _ _ hA hB, hBtop, min_top_right,
        weightOfAdj_mk, hAsym v u, min_self]
  · rcases hadj with hA' | hB
    · exact absurd hA' hA
    · have hAtop : A u v = ⊤ := by
        by_contra hnt
        exact hA ⟨hB.1, lt_top_iff_ne_top.mpr hnt, hAsym u v ▸ lt_top_iff_ne_top.mpr hnt⟩
      rw [unionWeight_of_adj_right_only _ _ _ _ hA hB, hAtop, min_top_left,
        weightOfAdj_mk, hBsym v u, min_self]

/-- Two weight functions that agree on every edge of `G` induce identical `hopDist`. -/
theorem hopDist_eq_of_adj_eq {V : Type u} {G : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    (heq : ∀ ⦃a b : V⦄, G.Adj a b → w₁ s(a, b) = w₂ s(a, b)) (ℓ : ℕ) (u v : V) :
    hopDist G w₁ ℓ u v = hopDist G w₂ ℓ u v :=
  le_antisymm
    (hopDist_mono_graph le_rfl (fun _ _ h ↦ (heq h).le) ℓ u v)
    (hopDist_mono_graph le_rfl (fun _ _ h ↦ (heq h).symm.le) ℓ u v)

/-- Two weight functions that agree on every edge of `G` induce identical `graphDist`. -/
theorem graphDist_eq_of_adj_eq {V : Type u} {G : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    (heq : ∀ ⦃a b : V⦄, G.Adj a b → w₁ s(a, b) = w₂ s(a, b)) (u v : V) :
    graphDist G w₁ u v = graphDist G w₂ u v :=
  le_antisymm
    (graphDist_mono_graph le_rfl (fun _ _ h ↦ (heq h).le) u v)
    (graphDist_mono_graph le_rfl (fun _ _ h ↦ (heq h).symm.le) u v)

/-- Subadditivity of `edgeCount` under graph union. -/
theorem edgeCount_sup_le {V : Type u} [Finite V] (G₁ G₂ : SimpleGraph V) :
    edgeCount (G₁ ⊔ G₂) ≤ edgeCount G₁ + edgeCount G₂ := by
  rw [edgeCount_eq, edgeCount_eq, edgeCount_eq]
  have hsub : (G₁ ⊔ G₂).edgeSet ⊆ G₁.edgeSet ∪ G₂.edgeSet := fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b => exact he
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)

/-! ### Algorithm 1 Parameters (`main.tex:87, 252-276`) -/

/-- Number of doubling distance scales `Rmax = ⌈log₂(n * Wmax)⌉` (`= O(log n)` for polynomial
weights; `main.tex:253`). -/
@[expose]
noncomputable def alg1ScaleCount (n : ℕ) (Wmax : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil ((n : ℝ) * Wmax))

/-- Rescaled per-scale error parameter `ε' = ε / (4 * (Rmax + 1))` (`main.tex:245, 252`), ensuring
`(1 + ε')^(Rmax + 1) ≤ 1 + ε`. -/
@[expose]
noncomputable def alg1EpsPrime (n : ℕ) (Wmax ε : ℝ) : ℝ :=
  ε / (4 * ((alg1ScaleCount n Wmax + 1 : ℕ) : ℝ))

/-- Number of segments `S_seg = ⌈1536 * (log n + 3) / ε'⌉ = O(log n / ε')` into which a
`(2β + 1)`-hop path of length `≤ 4 * R` is partitioned at each scale (`main.tex:274`). -/
@[expose]
noncomputable def alg1SegCount (n : ℕ) (Wmax ε : ℝ) : ℕ :=
  Nat.ceil (1536 * (Real.log (n : ℝ) + 3) / alg1EpsPrime n Wmax ε)

/-- Explicit hopbound `β = S_seg * (β' + 1) + 5` of Algorithm 1 (`main.tex:87, 276`), where
`S_seg = O(log n / ε') = O(log n * log(n * Wmax) / ε)` and
`β' = hpHopBound k (ε' / 4) = O((log k / ε')^{log₂(k+1) - 1})`. For polynomial weights
`Wmax = n^{O(1)}`, `β = O((log² n / ε) * (log n * log k / ε)^{log₂(k+1) - 1})`. -/
@[expose]
noncomputable def alg1HopBound (n k : ℕ) (Wmax ε : ℝ) : ℕ :=
  alg1SegCount n Wmax ε * (hpHopBound k (alg1EpsPrime n Wmax ε / 4) + 1) + 5

/-- Explicit formula for `alg1HopBound`. -/
theorem alg1HopBound_eq (n k : ℕ) (Wmax ε : ℝ) :
    alg1HopBound n k Wmax ε =
      alg1SegCount n Wmax ε * (hpHopBound k (alg1EpsPrime n Wmax ε / 4) + 1) + 5 :=
  rfl

/-- Algorithm 1's hopbound is always at least `1`. -/
theorem one_le_alg1HopBound (n k : ℕ) (Wmax ε : ℝ) : 1 ≤ alg1HopBound n k Wmax ε := by
  unfold alg1HopBound; omega

/-- Pairwise cover radius parameter `W = ε' * R / (384 * (log n + 3))` at scale `R = 2^κ`
(`main.tex:254`), giving strong cluster diameter `≤ 24 * W * (log n + 3) = ε' * R / 16`. -/
@[expose]
noncomputable def alg1CoverRadius (n : ℕ) (Wmax ε : ℝ) (κ : ℕ) : ℝ :=
  alg1EpsPrime n Wmax ε * (2 : ℝ) ^ κ / (384 * (Real.log (n : ℝ) + 3))

/-- Explicit formula for `alg1CoverRadius`. -/
theorem alg1CoverRadius_eq (n : ℕ) (Wmax ε : ℝ) (κ : ℕ) :
    alg1CoverRadius n Wmax ε κ =
      alg1EpsPrime n Wmax ε * (2 : ℝ) ^ κ / (384 * (Real.log (n : ℝ) + 3)) :=
  rfl

/-- Augmented weight cap `16 * n * Wmax` preserved across every scale of Algorithm 1. -/
@[expose]
def alg1AugWmax (n : ℕ) (Wmax : ℝ) : ℝ :=
  16 * (n : ℝ) * Wmax

/-- Explicit formula for `alg1AugWmax`. -/
theorem alg1AugWmax_eq (n : ℕ) (Wmax : ℝ) : alg1AugWmax n Wmax = 16 * (n : ℝ) * Wmax :=
  rfl

/-- Nonnegativity of the augmented weight cap `alg1AugWmax`. -/
theorem alg1AugWmax_nonneg (n : ℕ) {Wmax : ℝ} (hW : 0 ≤ Wmax) : 0 ≤ alg1AugWmax n Wmax := by
  unfold alg1AugWmax; positivity

/-- Positivity of the per-scale stretch parameter `alg1EpsPrime`. -/
theorem alg1EpsPrime_pos (n : ℕ) (Wmax : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < alg1EpsPrime n Wmax ε := by
  unfold alg1EpsPrime; positivity

/-- Upper bound `alg1EpsPrime ≤ 1 / 2` whenever `ε ≤ 1`. -/
theorem alg1EpsPrime_le_half (n : ℕ) (Wmax : ℝ) {ε : ℝ} (hε1 : ε ≤ 1) :
    alg1EpsPrime n Wmax ε ≤ 1 / 2 := by
  unfold alg1EpsPrime
  have hden : (4 : ℝ) ≤ 4 * ((alg1ScaleCount n Wmax + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((alg1ScaleCount n Wmax + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Compounding `(1 + ε')` across all `alg1ScaleCount n Wmax + 1` scales yields stretch
`≤ 1 + ε`. -/
theorem alg1_compound_stretch (n : ℕ) (Wmax : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (1 + alg1EpsPrime n Wmax ε) ^ (alg1ScaleCount n Wmax + 1) ≤ 1 + ε := by
  let R := alg1ScaleCount n Wmax
  let ε' := alg1EpsPrime n Wmax ε
  have hε'0 : 0 < ε' := alg1EpsPrime_pos n Wmax hε0
  have hR_pos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos R)
  have hmul : ((R + 1 : ℕ) : ℝ) * ε' = ε / 4 := by
    dsimp only [ε', alg1EpsPrime, R]; field_simp
  have hexp_le : (1 + ε') ^ (R + 1) ≤ Real.exp (((R + 1 : ℕ) : ℝ) * ε') := by
    calc (1 + ε') ^ (R + 1) ≤ (Real.exp ε') ^ (R + 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε']) _
      _ = Real.exp (((R + 1 : ℕ) : ℝ) * ε') := (Real.exp_nat_mul ε' (R + 1)).symm
  rw [hmul] at hexp_le
  have h4 : Real.exp (ε / 4) ≤ 1 + ε := by
    have h1 : 1 - ε / 4 ≤ Real.exp (-(ε / 4)) := by
      have := Real.add_one_le_exp (-(ε / 4)); linarith
    have hpos : 0 < 1 - ε / 4 := by linarith
    have hinv : Real.exp (ε / 4) ≤ (1 - ε / 4)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hpos]
      have hmul' : Real.exp (ε / 4) * Real.exp (-(ε / 4)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (ε / 4)]
    have hrat : (1 - ε / 4)⁻¹ ≤ 1 + ε := by
      rw [inv_le_comm₀ hpos (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    exact hinv.trans hrat
  exact hexp_le.trans h4

/-- Positivity of the cover radius `alg1CoverRadius` for `n ≥ 2` and `ε > 0`. -/
theorem alg1CoverRadius_pos {n : ℕ} (hn : 2 ≤ n) (Wmax : ℝ) {ε : ℝ} (hε0 : 0 < ε) (κ : ℕ) :
    0 < alg1CoverRadius n Wmax ε κ := by
  unfold alg1CoverRadius
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hε' : 0 < alg1EpsPrime n Wmax ε := alg1EpsPrime_pos n Wmax hε0
  positivity

/-- Upper bound `2^κ ≤ 3 * n * Wmax` for every scale `κ ≤ alg1ScaleCount n Wmax`. -/
theorem alg1_two_pow_scale_le {n : ℕ} (hn : 2 ≤ n) {Wmax : ℝ} (hW : 1 ≤ Wmax)
    {κ : ℕ} (hκ : κ ≤ alg1ScaleCount n Wmax) :
    (2 : ℝ) ^ κ ≤ 3 * (n : ℝ) * Wmax := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnW : (2 : ℝ) ≤ (n : ℝ) * Wmax := by nlinarith
  have hne1 : 1 < Nat.ceil ((n : ℝ) * Wmax) := by
    have h2 : (2 : ℝ) ≤ (Nat.ceil ((n : ℝ) * Wmax) : ℝ) := hnW.trans (Nat.le_ceil _)
    have h2N : 2 ≤ Nat.ceil ((n : ℝ) * Wmax) := by exact_mod_cast h2
    omega
  have hclog_pos : 1 ≤ alg1ScaleCount n Wmax := by
    unfold alg1ScaleCount
    have := Nat.clog_pos (b := 2) (by omega) hne1; omega
  have hprev : 2 ^ (alg1ScaleCount n Wmax - 1) < Nat.ceil ((n : ℝ) * Wmax) := by
    unfold alg1ScaleCount
    exact Nat.pow_pred_clog_lt_self 2 hne1
  have hpow_le : 2 ^ alg1ScaleCount n Wmax ≤ 2 * Nat.ceil ((n : ℝ) * Wmax) := by
    have hs : alg1ScaleCount n Wmax = (alg1ScaleCount n Wmax - 1) + 1 := by omega
    rw [hs, pow_succ']; omega
  have hR1 : (2 : ℝ) ^ κ ≤ ((2 ^ alg1ScaleCount n Wmax : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hκ
  have hR2 : ((2 ^ alg1ScaleCount n Wmax : ℕ) : ℝ) ≤ 2 * (Nat.ceil ((n : ℝ) * Wmax) : ℝ) := by
    exact_mod_cast hpow_le
  have hceil_lt : (Nat.ceil ((n : ℝ) * Wmax) : ℝ) < (n : ℝ) * Wmax + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

/-! ### Canonical Local Huang–Pettie, Clusters, and Scale-`κ` Hopset Matrix -/

/-- Canonical deterministic Huang–Pettie hopset chosen via `Classical.choice` from
`huang_pettie_hopset_exists` on any finite positively weighted graph (used locally at each small
cluster center in Algorithm 1, `main.tex:258`). -/
noncomputable def canonicalHP {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (k : ℕ) (ε : ℝ) : SimpleGraph V × (Sym2 V → ℝ) := by
  classical
  exact if h : (∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) ∧ 2 ≤ k ∧ 0 < ε ∧ ε ≤ 1 then
    let ex := huang_pettie_hopset_exists G w h.1 h.2.1 h.2.2.1 h.2.2.2
    (ex.choose, ex.choose_spec.choose)
  else (⊥, fun _ ↦ 1)

/-- Specification of `canonicalHP`: returns a `(hpHopBound k ε, ε)`-hopset of size
`≤ 7 · |V|^{1 + 1/k}`. -/
theorem canonicalHP_spec {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let res := canonicalHP G w k ε
    IsHopset G w res.1 res.2 (hpHopBound k ε) ε ∧
    (edgeCount res.1 : ℝ) ≤ 7 * (Fintype.card V : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  classical
  have hc : (∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) ∧ 2 ≤ k ∧ 0 < ε ∧ ε ≤ 1 :=
    ⟨hw, hk, hε0, hε1⟩
  dsimp only [canonicalHP]
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  exact (huang_pettie_hopset_exists G w hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).choose_spec.choose_spec

/-- Cluster assigned to label `c` in repetition `t : Fin T` of a multi-run LDD output
`out : V → Fin T → V`. -/
@[expose]
def runCluster {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (out : V → Fin T → V) (t : Fin T) (c : V) : Finset V :=
  Finset.univ.filter fun u : V ↦ out u t = c

/-- Membership characterization for `runCluster`. -/
theorem mem_runCluster_iff {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    {out : V → Fin T → V} {t : Fin T} {c u : V} :
    u ∈ runCluster out t c ↔ out u t = c := by
  simp [runCluster]

/-- Canonical center of a nonempty cluster `C` under `[LinearOrder V]`, guaranteed to lie in `C`. -/
def canonicalCenter {V : Type u} [LinearOrder V] (C : Finset V) (h : C.Nonempty) : V :=
  C.min' h

/-- The canonical center of a nonempty cluster `C` belongs to `C`. -/
theorem canonicalCenter_mem {V : Type u} [LinearOrder V] {C : Finset V} (h : C.Nonempty) :
    canonicalCenter C h ∈ C :=
  Finset.min'_mem C h

/-- Set of canonical centers of big clusters (`|C| ≥ ⌊√n⌋`) across all `T` runs of `out`. -/
def bigCentersOf {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (out : V → Fin T → V) : Finset V :=
  Finset.univ.filter fun z : V ↦
    ∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
      Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧ canonicalCenter _ h = z

/-- Membership characterization for `bigCentersOf out`. -/
theorem mem_bigCentersOf_iff {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    {out : V → Fin T → V} {z : V} :
    z ∈ bigCentersOf out ↔
      ∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
        Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧ canonicalCenter _ h = z := by
  simp [bigCentersOf]

/-- Cardinality bound `|bigCentersOf out| ≤ 3 * T * ⌊√n⌋`. -/
theorem card_bigCentersOf_le {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (hn : 1 ≤ Fintype.card V) (out : V → Fin T → V) :
    (bigCentersOf out).card ≤ 3 * T * Nat.sqrt (Fintype.card V) := by
  let n := Fintype.card V
  let m := Nat.sqrt n
  have hm_pos : 0 < m := Nat.sqrt_pos.mpr hn
  have hn_le_3m2 : n ≤ 3 * m * m := by
    have hlt := Nat.lt_succ_sqrt n
    have hm1 : 1 ≤ m := hm_pos
    nlinarith
  let perRun : Fin T → Finset V := fun t ↦
    Finset.univ.filter fun c : V ↦ m ≤ (runCluster out t c).card
  have hperRun_card : ∀ t : Fin T, (perRun t).card ≤ 3 * m := by
    intro t
    have hdisj : Set.PairwiseDisjoint (perRun t : Set V) (fun c ↦ runCluster out t c) := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [runCluster, Finset.mem_filter] at hu1 hu2
      exact hne (hu1.2.symm.trans hu2.2)
    have hsum : ∑ c ∈ perRun t, (runCluster out t c).card ≤ n := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_univ _
    have hlow : (perRun t).card * m ≤ ∑ c ∈ perRun t, (runCluster out t c).card := by
      calc (perRun t).card * m = ∑ _c ∈ perRun t, m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ perRun t, (runCluster out t c).card :=
            Finset.sum_le_sum fun c hc ↦ (Finset.mem_filter.mp hc).2
    have : (perRun t).card * m ≤ 3 * m * m := hlow.trans (hsum.trans hn_le_3m2)
    exact Nat.le_of_mul_le_mul_right this hm_pos
  have hsub : bigCentersOf out ⊆ (Finset.univ : Finset (Fin T)).biUnion fun t ↦
      (perRun t).image fun c ↦
        if h : (runCluster out t c).Nonempty then canonicalCenter _ h else c := by
    intro z hz
    rw [mem_bigCentersOf_iff] at hz
    rcases hz with ⟨t, c, hne, hbig, hcz⟩
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hbig⟩, ?_⟩⟩
    rw [dite_eq_left_of_eq_true (eq_true hne), hcz]
  calc (bigCentersOf out).card
      ≤ ((Finset.univ : Finset (Fin T)).biUnion _).card := Finset.card_le_card hsub
    _ ≤ ∑ t : Fin T, ((perRun t).image _).card := Finset.card_biUnion_le
    _ ≤ ∑ t : Fin T, (perRun t).card := Finset.sum_le_sum fun t _ ↦ Finset.card_image_le
    _ ≤ ∑ _t : Fin T, 3 * m := Finset.sum_le_sum fun t _ ↦ hperRun_card t
    _ = 3 * T * m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Helper: adjacency matrix of the Huang–Pettie hopset computed on a single small cluster `C`
(retaining only edges of weight at most `Wcap`, symmetric with `0` on the diagonal). -/
@[expose]
noncomputable def smallClusterHPAdj {V : Type u} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ≥0∞) (C : Finset V) (k : ℕ) (ε_hp Wcap : ℝ) (u v : V) : ℝ≥0∞ := by
  classical
  exact if u = v then 0
  else if h : C.card < Nat.sqrt (Fintype.card V) ∧ u ∈ C ∧ v ∈ C then
    let G_C := (graphOfAdj A).induce (C : Set V)
    let w_C := inducedWeight (C := (C : Set V)) (weightOfAdj A)
    let res := canonicalHP G_C w_C k ε_hp
    let a : (C : Set V) := ⟨u, h.2.1⟩
    let b : (C : Set V) := ⟨v, h.2.2⟩
    if res.1.Adj a b ∧ res.2 s(a, b) ≤ Wcap then ENNReal.ofReal (res.2 s(a, b)) else ⊤
  else ⊤

/-- Combined adjacency matrix of all small-cluster Huang–Pettie hopsets across `T` runs of `out`. -/
@[expose]
noncomputable def scaleSmallAdj {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (k : ℕ) (ε_hp Wcap : ℝ) (u v : V) : ℝ≥0∞ :=
  if u = v then 0
  else ⨅ (t : Fin T) (c : V), smallClusterHPAdj A (runCluster out t c) k ε_hp Wcap u v

/-- Combined adjacency matrix of all big-cluster `(2β+1)`-hop star edges across `T` runs of `out`
(capped at `Wcap`). -/
@[expose]
noncomputable def scaleStarAdj {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_bf : ℕ) (Wcap : ℝ) (u v : V) : ℝ≥0∞ := by
  classical
  exact if u = v then 0
  else if (∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
      Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧
      ((u = canonicalCenter _ h ∧ v ∈ runCluster out t c) ∨
       (v = canonicalCenter _ h ∧ u ∈ runCluster out t c))) ∧
      hopDist (graphOfAdj A) (weightOfAdj A) ℓ_bf u v ≤ ENNReal.ofReal Wcap then
    hopDist (graphOfAdj A) (weightOfAdj A) ℓ_bf u v
  else ⊤

/-- Adjacency matrix of the `(1 + ε'/4)`-approximate clique between big cluster centers
`bigCentersOf out` (symmetrized via `min (est u v) (est v u)` and capped at `Wcap`). -/
@[expose]
noncomputable def scaleBigCliqueAdj {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (out : V → Fin T → V) (est : V → V → ℝ≥0∞) (Wcap : ℝ) (u v : V) : ℝ≥0∞ := by
  classical
  exact if u = v then 0
  else if u ∈ bigCentersOf out ∧ v ∈ bigCentersOf out ∧
      min (est u v) (est v u) ≤ ENNReal.ofReal Wcap then
    min (est u v) (est v u)
  else ⊤

/-- Full scale-`κ` hopset adjacency matrix `H_κ` combining small-cluster Huang–Pettie hopsets,
big-cluster stars, and the big-center clique (`main.tex:256-265`). -/
@[expose]
noncomputable def scaleHopsetAdj {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (est : V → V → ℝ≥0∞)
    (k ℓ_bf : ℕ) (ε_hp Wcap : ℝ) (u v : V) : ℝ≥0∞ :=
  minAdj (scaleSmallAdj A out k ε_hp Wcap)
    (minAdj (scaleStarAdj A out ℓ_bf Wcap) (scaleBigCliqueAdj out est Wcap)) u v

/-- Evaluation of `smallClusterHPAdj` on distinct vertices joined by a capped Huang–Pettie edge in
a small cluster `C`. -/
theorem smallClusterHPAdj_of_adj {V : Type u} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ≥0∞) (C : Finset V) (k : ℕ) (ε_hp Wcap : ℝ) {u v : V} (huv : u ≠ v)
    (h : C.card < Nat.sqrt (Fintype.card V) ∧ u ∈ C ∧ v ∈ C)
    (hres :
      let res := canonicalHP ((graphOfAdj A).induce (C : Set V))
        (inducedWeight (C := (C : Set V)) (weightOfAdj A)) k ε_hp
      res.1.Adj ⟨u, h.2.1⟩ ⟨v, h.2.2⟩ ∧ res.2 s(⟨u, h.2.1⟩, ⟨v, h.2.2⟩) ≤ Wcap) :
    smallClusterHPAdj A C k ε_hp Wcap u v =
      ENNReal.ofReal ((canonicalHP ((graphOfAdj A).induce (C : Set V))
        (inducedWeight (C := (C : Set V)) (weightOfAdj A)) k ε_hp).2
        s(⟨u, h.2.1⟩, ⟨v, h.2.2⟩)) := by
  classical
  unfold smallClusterHPAdj
  simp only [huv, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true h), ite_eq_left_iff.mpr fun h' ↦ (h' hres).elim]

/-- `smallClusterHPAdj` is `⊤` on distinct vertices in a small cluster when no capped Huang–Pettie
edge connects them. -/
theorem smallClusterHPAdj_eq_top_of_not_adj {V : Type u} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ≥0∞) (C : Finset V) (k : ℕ) (ε_hp Wcap : ℝ) {u v : V} (huv : u ≠ v)
    (h : C.card < Nat.sqrt (Fintype.card V) ∧ u ∈ C ∧ v ∈ C)
    (hres : ¬ (
      let res := canonicalHP ((graphOfAdj A).induce (C : Set V))
        (inducedWeight (C := (C : Set V)) (weightOfAdj A)) k ε_hp
      res.1.Adj ⟨u, h.2.1⟩ ⟨v, h.2.2⟩ ∧ res.2 s(⟨u, h.2.1⟩, ⟨v, h.2.2⟩) ≤ Wcap)) :
    smallClusterHPAdj A C k ε_hp Wcap u v = ⊤ := by
  classical
  unfold smallClusterHPAdj
  simp only [huv, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true h), ite_eq_right_iff.mpr fun h' ↦ (hres h').elim]

/-- `smallClusterHPAdj` is `⊤` on distinct vertices when the small-cluster membership test fails. -/
theorem smallClusterHPAdj_eq_top_of_not_mem {V : Type u} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ≥0∞) (C : Finset V) (k : ℕ) (ε_hp Wcap : ℝ) {u v : V} (huv : u ≠ v)
    (h : ¬ (C.card < Nat.sqrt (Fintype.card V) ∧ u ∈ C ∧ v ∈ C)) :
    smallClusterHPAdj A C k ε_hp Wcap u v = ⊤ := by
  classical
  unfold smallClusterHPAdj
  simp only [huv, ↓reduceIte]
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Any finite off-diagonal entry of `smallClusterHPAdj` is bounded by `Wcap`. -/
theorem smallClusterHPAdj_le_cap_of_lt_top {V : Type u} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ≥0∞) (C : Finset V) (k : ℕ) (ε_hp Wcap : ℝ) {u v : V} (huv : u ≠ v)
    (hfin : smallClusterHPAdj A C k ε_hp Wcap u v < ⊤) :
    smallClusterHPAdj A C k ε_hp Wcap u v ≤ ENNReal.ofReal Wcap := by
  classical
  by_cases h : C.card < Nat.sqrt (Fintype.card V) ∧ u ∈ C ∧ v ∈ C
  · by_cases hres :
        let res := canonicalHP ((graphOfAdj A).induce (C : Set V))
          (inducedWeight (C := (C : Set V)) (weightOfAdj A)) k ε_hp
        res.1.Adj ⟨u, h.2.1⟩ ⟨v, h.2.2⟩ ∧ res.2 s(⟨u, h.2.1⟩, ⟨v, h.2.2⟩) ≤ Wcap
    · rw [smallClusterHPAdj_of_adj A C k ε_hp Wcap huv h hres]
      exact ENNReal.ofReal_le_ofReal hres.2
    · rw [smallClusterHPAdj_eq_top_of_not_adj A C k ε_hp Wcap huv h hres] at hfin
      exact absurd hfin (lt_irrefl _)
  · rw [smallClusterHPAdj_eq_top_of_not_mem A C k ε_hp Wcap huv h] at hfin
    exact absurd hfin (lt_irrefl _)

/-- Diagonal entry of `scaleSmallAdj` is `0`. -/
theorem scaleSmallAdj_self {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (k : ℕ) (ε_hp Wcap : ℝ) (u : V) :
    scaleSmallAdj A out k ε_hp Wcap u u = 0 := by
  simp [scaleSmallAdj]

/-- Off-diagonal entry of `scaleSmallAdj` as the infimum over runs and clusters. -/
theorem scaleSmallAdj_of_ne {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (k : ℕ) (ε_hp Wcap : ℝ) {u v : V} (huv : u ≠ v) :
    scaleSmallAdj A out k ε_hp Wcap u v =
      ⨅ (t : Fin T) (c : V), smallClusterHPAdj A (runCluster out t c) k ε_hp Wcap u v := by
  simp [scaleSmallAdj, huv]

/-- Diagonal entry of `scaleStarAdj` is `0`. -/
theorem scaleStarAdj_self {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_bf : ℕ) (Wcap : ℝ) (u : V) :
    scaleStarAdj A out ℓ_bf Wcap u u = 0 := by
  simp [scaleStarAdj]

/-- Any off-diagonal entry of `scaleStarAdj` is lower-bounded by `graphDist`. -/
theorem graphDist_le_scaleStarAdj {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_bf : ℕ) (Wcap : ℝ) {u v : V} (huv : u ≠ v) :
    graphDist (graphOfAdj A) (weightOfAdj A) u v ≤ scaleStarAdj A out ℓ_bf Wcap u v := by
  classical
  unfold scaleStarAdj
  simp only [huv, ↓reduceIte]
  split_ifs
  · exact graphDist_le_hopDist (graphOfAdj A) (weightOfAdj A) ℓ_bf u v
  · exact le_top

/-- Any finite off-diagonal entry of `scaleStarAdj` is bounded by `Wcap` and comes from a big
cluster star witness. -/
theorem scaleStarAdj_lt_top_imp {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_bf : ℕ) (Wcap : ℝ) {u v : V} (huv : u ≠ v)
    (hfin : scaleStarAdj A out ℓ_bf Wcap u v < ⊤) :
    (∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
        Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧
        ((u = canonicalCenter _ h ∧ v ∈ runCluster out t c) ∨
         (v = canonicalCenter _ h ∧ u ∈ runCluster out t c))) ∧
      scaleStarAdj A out ℓ_bf Wcap u v ≤ ENNReal.ofReal Wcap := by
  classical
  unfold scaleStarAdj at hfin ⊢
  simp only [huv, ↓reduceIte] at hfin ⊢
  split_ifs at hfin ⊢ with hcond
  · exact ⟨hcond.1, hcond.2⟩
  · exact absurd hfin (lt_irrefl _)

/-- When `u ≠ v` satisfies the big-cluster star membership and weight cap conditions,
`scaleStarAdj` equals `hopDist`. -/
theorem scaleStarAdj_eq_hopDist {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_bf : ℕ) (Wcap : ℝ) {u v : V} (huv : u ≠ v)
    (hmem : ∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
      Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧
      ((u = canonicalCenter _ h ∧ v ∈ runCluster out t c) ∨
       (v = canonicalCenter _ h ∧ u ∈ runCluster out t c)))
    (hcap : hopDist (graphOfAdj A) (weightOfAdj A) ℓ_bf u v ≤ ENNReal.ofReal Wcap) :
    scaleStarAdj A out ℓ_bf Wcap u v = hopDist (graphOfAdj A) (weightOfAdj A) ℓ_bf u v := by
  classical
  unfold scaleStarAdj
  have hc : (∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
      Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧
      ((u = canonicalCenter _ h ∧ v ∈ runCluster out t c) ∨
       (v = canonicalCenter _ h ∧ u ∈ runCluster out t c))) ∧
      hopDist (graphOfAdj A) (weightOfAdj A) ℓ_bf u v ≤ ENNReal.ofReal Wcap := ⟨hmem, hcap⟩
  simp only [huv, ↓reduceIte]
  exact ite_eq_left_iff.mpr fun h' ↦ (h' hc).elim

/-- When `u ≠ v` fails the big-cluster star membership or weight cap condition, `scaleStarAdj` is
`⊤`. -/
theorem scaleStarAdj_eq_top_of_not {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_bf : ℕ) (Wcap : ℝ) {u v : V} (huv : u ≠ v)
    (hnot : ¬ ((∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
      Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧
      ((u = canonicalCenter _ h ∧ v ∈ runCluster out t c) ∨
       (v = canonicalCenter _ h ∧ u ∈ runCluster out t c))) ∧
      hopDist (graphOfAdj A) (weightOfAdj A) ℓ_bf u v ≤ ENNReal.ofReal Wcap)) :
    scaleStarAdj A out ℓ_bf Wcap u v = ⊤ := by
  classical
  unfold scaleStarAdj
  simp only [huv, hnot, ↓reduceIte]

/-- Any finite off-diagonal entry of `scaleBigCliqueAdj` is bounded by `Wcap`. -/
theorem scaleBigCliqueAdj_le_cap_of_lt_top {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (out : V → Fin T → V) (est : V → V → ℝ≥0∞) (Wcap : ℝ) {u v : V} (huv : u ≠ v)
    (hfin : scaleBigCliqueAdj out est Wcap u v < ⊤) :
    scaleBigCliqueAdj out est Wcap u v ≤ ENNReal.ofReal Wcap := by
  classical
  unfold scaleBigCliqueAdj at hfin ⊢
  simp only [huv, ↓reduceIte] at hfin ⊢
  split_ifs at hfin ⊢ with hc
  · exact hc.2.2
  · exact absurd hfin (lt_irrefl _)

/-- Lower bound on `scaleBigCliqueAdj` from a lower bound on `est` for big-center endpoints. -/
theorem le_scaleBigCliqueAdj {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (out : V → Fin T → V) (est : V → V → ℝ≥0∞) (Wcap : ℝ) {u v : V} (huv : u ≠ v) {d : ℝ≥0∞}
    (h : u ∈ bigCentersOf out → v ∈ bigCentersOf out → d ≤ min (est u v) (est v u)) :
    d ≤ scaleBigCliqueAdj out est Wcap u v := by
  classical
  unfold scaleBigCliqueAdj
  simp only [huv, ↓reduceIte]
  split_ifs with hc
  · exact h hc.1 hc.2.1
  · exact le_top

/-- Evaluation of `scaleBigCliqueAdj` on distinct big centers within the weight cap. -/
theorem scaleBigCliqueAdj_of_mem {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (out : V → Fin T → V) (est : V → V → ℝ≥0∞) (Wcap : ℝ) {u v : V} (huv : u ≠ v)
    (hu : u ∈ bigCentersOf out) (hv : v ∈ bigCentersOf out)
    (hcap : min (est u v) (est v u) ≤ ENNReal.ofReal Wcap) :
    scaleBigCliqueAdj out est Wcap u v = min (est u v) (est v u) := by
  classical
  unfold scaleBigCliqueAdj
  have hc : u ∈ bigCentersOf out ∧ v ∈ bigCentersOf out ∧
      min (est u v) (est v u) ≤ ENNReal.ofReal Wcap := ⟨hu, hv, hcap⟩
  simp only [huv, ↓reduceIte]
  exact ite_eq_left_iff.mpr fun h' ↦ (h' hc).elim

/-- Componentwise expansion of `scaleHopsetAdj`. -/
theorem scaleHopsetAdj_eq_min {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (est : V → V → ℝ≥0∞)
    (k ℓ_bf : ℕ) (ε_hp Wcap : ℝ) (u v : V) :
    scaleHopsetAdj A out est k ℓ_bf ε_hp Wcap u v =
      min (scaleSmallAdj A out k ε_hp Wcap u v)
        (min (scaleStarAdj A out ℓ_bf Wcap u v) (scaleBigCliqueAdj out est Wcap u v)) :=
  rfl

/-- Symmetry of `smallClusterHPAdj`. -/
theorem smallClusterHPAdj_symm {V : Type u} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ≥0∞) (C : Finset V) (k : ℕ) (ε_hp Wcap : ℝ) (u v : V) :
    smallClusterHPAdj A C k ε_hp Wcap u v = smallClusterHPAdj A C k ε_hp Wcap v u := by
  classical
  unfold smallClusterHPAdj
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte]
    by_cases h1 : C.card < Nat.sqrt (Fintype.card V) ∧ u ∈ C ∧ v ∈ C
    · have h2 : C.card < Nat.sqrt (Fintype.card V) ∧ v ∈ C ∧ u ∈ C := ⟨h1.1, h1.2.2, h1.2.1⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      refine if_congr (and_congr (SimpleGraph.adj_comm _ _ _) ?_) ?_ rfl
      · rw [Sym2.eq_swap]
      · rw [Sym2.eq_swap]
    · have h2 : ¬ (C.card < Nat.sqrt (Fintype.card V) ∧ v ∈ C ∧ u ∈ C) :=
        fun h ↦ h1 ⟨h.1, h.2.2, h.2.1⟩
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

/-- Symmetry of `scaleSmallAdj`. -/
theorem scaleSmallAdj_symm {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (k : ℕ) (ε_hp Wcap : ℝ) (u v : V) :
    scaleSmallAdj A out k ε_hp Wcap u v = scaleSmallAdj A out k ε_hp Wcap v u := by
  unfold scaleSmallAdj
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, Ne.symm huv, ↓reduceIte]
    exact iInf_congr fun t ↦ iInf_congr fun c ↦ smallClusterHPAdj_symm A _ k ε_hp Wcap u v

/-- Symmetry of `scaleStarAdj`. -/
theorem scaleStarAdj_symm {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_bf : ℕ) (Wcap : ℝ) (u v : V) :
    scaleStarAdj A out ℓ_bf Wcap u v = scaleStarAdj A out ℓ_bf Wcap v u := by
  classical
  unfold scaleStarAdj
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, Ne.symm huv, ↓reduceIte,
      hopDist_comm (graphOfAdj A) (weightOfAdj A) ℓ_bf v u]
    have hiff : (∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
        Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧
        ((u = canonicalCenter _ h ∧ v ∈ runCluster out t c) ∨
         (v = canonicalCenter _ h ∧ u ∈ runCluster out t c))) ↔
      (∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
        Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧
        ((v = canonicalCenter _ h ∧ u ∈ runCluster out t c) ∨
         (u = canonicalCenter _ h ∧ v ∈ runCluster out t c))) :=
      ⟨fun ⟨t, c, h, hb, ho⟩ ↦ ⟨t, c, h, hb, ho.symm⟩,
       fun ⟨t, c, h, hb, ho⟩ ↦ ⟨t, c, h, hb, ho.symm⟩⟩
    exact if_congr (and_congr hiff Iff.rfl) rfl rfl

/-- Symmetry of `scaleBigCliqueAdj`. -/
theorem scaleBigCliqueAdj_symm {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (out : V → Fin T → V) (est : V → V → ℝ≥0∞) (Wcap : ℝ) (u v : V) :
    scaleBigCliqueAdj out est Wcap u v = scaleBigCliqueAdj out est Wcap v u := by
  classical
  unfold scaleBigCliqueAdj
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, Ne.symm huv, ↓reduceIte, min_comm (est v u) (est u v), and_left_comm]

/-- Symmetry of `scaleHopsetAdj`. -/
theorem scaleHopsetAdj_symm {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (est : V → V → ℝ≥0∞)
    (k ℓ_bf : ℕ) (ε_hp Wcap : ℝ) (u v : V) :
    scaleHopsetAdj A out est k ℓ_bf ε_hp Wcap u v =
      scaleHopsetAdj A out est k ℓ_bf ε_hp Wcap v u :=
  minAdj_symm (scaleSmallAdj_symm A out k ε_hp Wcap)
    (minAdj_symm (scaleStarAdj_symm A out ℓ_bf Wcap) (scaleBigCliqueAdj_symm out est Wcap)) u v

/-- Zero-diagonal property of `scaleHopsetAdj`. -/
theorem scaleHopsetAdj_diag {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (est : V → V → ℝ≥0∞)
    (k ℓ_bf : ℕ) (ε_hp Wcap : ℝ) (u : V) :
    scaleHopsetAdj A out est k ℓ_bf ε_hp Wcap u u = 0 :=
  minAdj_diag (by intro x; simp [scaleSmallAdj])
    (minAdj_diag (by intro x; simp [scaleStarAdj]) (by intro x; simp [scaleBigCliqueAdj])) u

/-! ### Edge-Count Bound for One Scale (`main.tex:279-283`) -/

private theorem edgeCount_smallClusterHP_le {V : Type u} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ≥0∞) (C : Finset V) (k : ℕ) (hk : 2 ≤ k)
    {ε_hp Wcap : ℝ} (hε0 : 0 < ε_hp) (hε1 : ε_hp ≤ 1)
    (hwA : ∀ ⦃a b : V⦄, (graphOfAdj A).Adj a b → 0 < weightOfAdj A s(a, b)) :
    (edgeCount (graphOfAdj (smallClusterHPAdj A C k ε_hp Wcap)) : ℝ) ≤
      if C.card < Nat.sqrt (Fintype.card V) then
        7 * (C.card : ℝ) ^ (1 + 1 / (k : ℝ))
      else 0 := by
  classical
  let H := graphOfAdj (smallClusterHPAdj A C k ε_hp Wcap)
  by_cases hsm : C.card < Nat.sqrt (Fintype.card V)
  · simp only [hsm, ↓reduceIte]
    let G_C := (graphOfAdj A).induce (C : Set V)
    let w_C := inducedWeight (C := (C : Set V)) (weightOfAdj A)
    have hwC : ∀ ⦃a b : (C : Set V)⦄, G_C.Adj a b → 0 < w_C s(a, b) :=
      fun _ _ h ↦ by dsimp only [w_C]; rw [inducedWeight_mk]; exact hwA h
    have hspec := canonicalHP_spec G_C w_C hwC hk hε0 hε1
    let res := canonicalHP G_C w_C k ε_hp
    have hmap_sub : H.edgeFinset ⊆ res.1.edgeFinset.image (Sym2.map Subtype.val) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hadj : H.Adj a b := he
        rw [graphOfAdj_adj_iff] at hadj
        have hlt := hadj.2.1
        unfold smallClusterHPAdj at hlt
        simp only [hadj.1, ↓reduceIte] at hlt
        by_cases hc : C.card < Nat.sqrt (Fintype.card V) ∧ a ∈ C ∧ b ∈ C
        · rw [dite_eq_left_of_eq_true (eq_true hc)] at hlt
          split_ifs at hlt with hadj_res
          · refine Finset.mem_image.mpr ⟨s(⟨a, hc.2.1⟩, ⟨b, hc.2.2⟩), ?_, rfl⟩
            rw [SimpleGraph.mem_edgeFinset]
            exact hadj_res.1
          · exact absurd hlt (lt_irrefl _)
        · rw [dite_eq_right_of_eq_false (eq_false hc)] at hlt
          exact absurd hlt (lt_irrefl _)
    have heq_ncard : edgeCount H = H.edgeFinset.card := by
      have h1 : (H.edgeFinset : Set (Sym2 V)) = H.edgeSet := by ext e; simp
      rw [edgeCount_eq, ← h1, Set.ncard_coe_finset]
    have heq_res : edgeCount res.1 = res.1.edgeFinset.card := by
      have h1 : (res.1.edgeFinset : Set (Sym2 (C : Set V))) = res.1.edgeSet := by ext e; simp
      rw [edgeCount_eq, ← h1, Set.ncard_coe_finset]
    have hcard_le : edgeCount H ≤ edgeCount res.1 := by
      rw [heq_ncard, heq_res]
      exact (Finset.card_le_card hmap_sub).trans Finset.card_image_le
    have hcard_C : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
    calc (edgeCount H : ℝ) ≤ (edgeCount res.1 : ℝ) := by exact_mod_cast hcard_le
      _ ≤ 7 * (Fintype.card (C : Set V) : ℝ) ^ (1 + 1 / (k : ℝ)) := hspec.2
      _ = 7 * (C.card : ℝ) ^ (1 + 1 / (k : ℝ)) := by rw [hcard_C]
  · simp only [hsm, ↓reduceIte]
    have hemp : H.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
        intro hadj
        rw [graphOfAdj_adj_iff] at hadj
        have hlt := hadj.2.1
        unfold smallClusterHPAdj at hlt
        simp only [hadj.1, ↓reduceIte] at hlt
        have hn : ¬ (C.card < Nat.sqrt (Fintype.card V) ∧ a ∈ C ∧ b ∈ C) := fun h ↦ hsm h.1
        rw [dite_eq_right_of_eq_false (eq_false hn)] at hlt
        exact lt_irrefl ⊤ hlt
    rw [edgeCount_eq, hemp, Set.ncard_empty, Nat.cast_zero]

/-- Single-scale hopset size bound (`main.tex:279-283`, including the exact `T`-run cover overlap):
`edgeCount H_κ ≤ 7 · T · n^{1 + 1/(2k)} + T · n + 9 · T² · n`. -/
theorem edgeCount_scaleHopsetAdj_le {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (hn : 2 ≤ Fintype.card V) (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (est : V → V → ℝ≥0∞)
    {k : ℕ} (hk : 2 ≤ k) (ℓ_bf : ℕ) {ε_hp Wcap : ℝ} (hε0 : 0 < ε_hp) (hε1 : ε_hp ≤ 1)
    (hwA : ∀ ⦃a b : V⦄, (graphOfAdj A).Adj a b → 0 < weightOfAdj A s(a, b)) :
    let n := Fintype.card V
    (edgeCount (graphOfAdj (scaleHopsetAdj A out est k ℓ_bf ε_hp Wcap)) : ℝ) ≤
      7 * (T : ℝ) * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) +
      (T : ℝ) * (n : ℝ) +
      9 * (T : ℝ) ^ 2 * (n : ℝ) := by
  classical
  intro n
  have hn1 : 1 ≤ n := by omega
  have h1 : graphOfAdj (scaleHopsetAdj A out est k ℓ_bf ε_hp Wcap) =
      graphOfAdj (scaleSmallAdj A out k ε_hp Wcap) ⊔
      (graphOfAdj (scaleStarAdj A out ℓ_bf Wcap) ⊔
       graphOfAdj (scaleBigCliqueAdj out est Wcap)) := by
    unfold scaleHopsetAdj
    rw [graphOfAdj_minAdj (scaleSmallAdj_symm A out k ε_hp Wcap)
          (minAdj_symm (scaleStarAdj_symm A out ℓ_bf Wcap) (scaleBigCliqueAdj_symm out est Wcap)),
        graphOfAdj_minAdj (scaleStarAdj_symm A out ℓ_bf Wcap) (scaleBigCliqueAdj_symm out est Wcap)]
  have hsplit : edgeCount (graphOfAdj (scaleHopsetAdj A out est k ℓ_bf ε_hp Wcap)) ≤
      edgeCount (graphOfAdj (scaleSmallAdj A out k ε_hp Wcap)) +
      edgeCount (graphOfAdj (scaleStarAdj A out ℓ_bf Wcap)) +
      edgeCount (graphOfAdj (scaleBigCliqueAdj out est Wcap)) := by
    rw [h1]
    have hsup1 := edgeCount_sup_le (graphOfAdj (scaleSmallAdj A out k ε_hp Wcap))
      (graphOfAdj (scaleStarAdj A out ℓ_bf Wcap) ⊔ graphOfAdj (scaleBigCliqueAdj out est Wcap))
    have hsup2 := edgeCount_sup_le (graphOfAdj (scaleStarAdj A out ℓ_bf Wcap))
      (graphOfAdj (scaleBigCliqueAdj out est Wcap))
    omega
  -- 1. Small clusters: `≤ 7 * T * n^{1 + 1/(2k)}`
  have hsmall_le : (edgeCount (graphOfAdj (scaleSmallAdj A out k ε_hp Wcap)) : ℝ) ≤
      7 * (T : ℝ) * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) := by
    let Hsm := graphOfAdj (scaleSmallAdj A out k ε_hp Wcap)
    have hsub : Hsm.edgeFinset ⊆ (Finset.univ : Finset (Fin T)).biUnion fun t ↦
        (Finset.univ : Finset V).biUnion fun c ↦
          (graphOfAdj (smallClusterHPAdj A (runCluster out t c) k ε_hp Wcap)).edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hadj : Hsm.Adj a b := he
        rw [graphOfAdj_adj_iff] at hadj
        have hlt := hadj.2.1
        unfold scaleSmallAdj at hlt
        simp only [hadj.1, ↓reduceIte, iInf_lt_iff] at hlt
        rcases hlt with ⟨t, c, hlt_tc⟩
        refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_univ c, ?_⟩⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact ⟨hadj.1, hlt_tc, smallClusterHPAdj_symm A _ k ε_hp Wcap a b ▸ hlt_tc⟩
    have hnat : edgeCount Hsm ≤ ∑ t : Fin T, ∑ c : V,
        edgeCount (graphOfAdj (smallClusterHPAdj A (runCluster out t c) k ε_hp Wcap)) := by
      have heq_f : ∀ H : SimpleGraph V, edgeCount H = H.edgeFinset.card := fun H ↦ by
        have h' : (H.edgeFinset : Set (Sym2 V)) = H.edgeSet := by ext e; simp
        rw [edgeCount_eq, ← h', Set.ncard_coe_finset]
      rw [heq_f]
      simp_rw [heq_f]
      exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun t _ ↦ Finset.card_biUnion_le))
    have hper_t : ∀ t : Fin T,
        ∑ c : V, (edgeCount (graphOfAdj (smallClusterHPAdj A (runCluster out t c) k ε_hp Wcap)) :
          ℝ) ≤ 7 * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) := by
      intro t
      have hterm : ∀ c : V,
          (edgeCount (graphOfAdj (smallClusterHPAdj A (runCluster out t c) k ε_hp Wcap)) : ℝ) ≤
            7 * ((runCluster out t c).card : ℝ) * (n : ℝ) ^ (1 / (2 * (k : ℝ))) := by
        intro c
        refine (edgeCount_smallClusterHP_le A (runCluster out t c) k hk hε0 hε1 hwA).trans ?_
        split_ifs with hlt
        · have hC0 : (0 : ℝ) ≤ ((runCluster out t c).card : ℝ) := Nat.cast_nonneg _
          by_cases hCzero : (runCluster out t c).card = 0
          · rw [hCzero, Nat.cast_zero, mul_zero, zero_mul]
            have hpos_exp : (0 : ℝ) < 1 + 1 / (k : ℝ) := by positivity
            rw [Real.zero_rpow hpos_exp.ne', mul_zero]
          · have hC_pos : (0 : ℝ) < ((runCluster out t c).card : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCzero)
            have hC_sq_le : ((runCluster out t c).card : ℝ) ^ 2 ≤ (n : ℝ) := by
              have hle_sqrt : (runCluster out t c).card ≤ Nat.sqrt n := hlt.le
              have hnat_sq : (runCluster out t c).card * (runCluster out t c).card ≤ n :=
                (Nat.mul_le_mul hle_sqrt hle_sqrt).trans (Nat.sqrt_le n)
              rw [sq]; exact_mod_cast hnat_sq
            have hC_le_rpow : ((runCluster out t c).card : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
              calc ((runCluster out t c).card : ℝ)
                  = (((runCluster out t c).card : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                    rw [← Real.rpow_mul hC0]; norm_num
                _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
                    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
                    simpa only [Real.rpow_two] using hC_sq_le
            have h1k : ((runCluster out t c).card : ℝ) ^ (1 / (k : ℝ)) ≤
                (n : ℝ) ^ (1 / (2 * (k : ℝ))) := by
              calc ((runCluster out t c).card : ℝ) ^ (1 / (k : ℝ))
                  ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / (k : ℝ)) :=
                    Real.rpow_le_rpow hC0 hC_le_rpow (by positivity)
                _ = (n : ℝ) ^ (1 / (2 * (k : ℝ))) := by
                    rw [← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring
            calc 7 * ((runCluster out t c).card : ℝ) ^ (1 + 1 / (k : ℝ))
                = 7 * (((runCluster out t c).card : ℝ) *
                    ((runCluster out t c).card : ℝ) ^ (1 / (k : ℝ))) := by
                  rw [Real.rpow_add hC_pos, Real.rpow_one]
              _ ≤ 7 * (((runCluster out t c).card : ℝ) * (n : ℝ) ^ (1 / (2 * (k : ℝ)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1k hC0) (by norm_num)
              _ = 7 * ((runCluster out t c).card : ℝ) * (n : ℝ) ^ (1 / (2 * (k : ℝ))) := by ring
        · positivity
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset V) : Set V)
          (fun c ↦ runCluster out t c) := by
        intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [runCluster, Finset.mem_filter] at hu1 hu2
        exact hne (hu1.2.symm.trans hu2.2)
      have hsum_cards : ∑ c : V, (runCluster out t c).card = n := by
        rw [← Finset.card_biUnion hdisj]
        have huniv : Finset.univ.biUnion (fun c : V ↦ runCluster out t c) = Finset.univ := by
          ext u; simp [runCluster]
        rw [huniv, Finset.card_univ]
      calc ∑ c : V,
          (edgeCount (graphOfAdj (smallClusterHPAdj A (runCluster out t c) k ε_hp Wcap)) : ℝ)
          ≤ ∑ c : V, 7 * ((runCluster out t c).card : ℝ) * (n : ℝ) ^ (1 / (2 * (k : ℝ))) :=
            Finset.sum_le_sum fun c _ ↦ hterm c
        _ = 7 * ((∑ c : V, (runCluster out t c).card : ℕ) : ℝ) *
              (n : ℝ) ^ (1 / (2 * (k : ℝ))) := by
            rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
        _ = 7 * ((n : ℝ) * (n : ℝ) ^ (1 / (2 * (k : ℝ)))) := by rw [hsum_cards]; ring
        _ = 7 * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
            rw [Real.rpow_add hn_pos, Real.rpow_one]
    calc (edgeCount Hsm : ℝ)
        ≤ ((∑ t : Fin T, ∑ c : V,
            edgeCount (graphOfAdj (smallClusterHPAdj A (runCluster out t c) k ε_hp Wcap)) : ℕ) :
              ℝ) := by exact_mod_cast hnat
      _ = ∑ t : Fin T, ∑ c : V,
            (edgeCount (graphOfAdj (smallClusterHPAdj A (runCluster out t c) k ε_hp Wcap)) :
              ℝ) := by push_cast; rfl
      _ ≤ ∑ _t : Fin T, 7 * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) :=
          Finset.sum_le_sum fun t _ ↦ hper_t t
      _ = 7 * (T : ℝ) * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- 2. Big cluster stars: `≤ T * n`
  have hstar_le : (edgeCount (graphOfAdj (scaleStarAdj A out ℓ_bf Wcap)) : ℝ) ≤
      (T : ℝ) * (n : ℝ) := by
    let Hst := graphOfAdj (scaleStarAdj A out ℓ_bf Wcap)
    have hsub : Hst.edgeFinset ⊆ (Finset.univ : Finset (Fin T)).biUnion fun t ↦
        (Finset.univ : Finset V).image fun u ↦
          if h : (runCluster out t (out u t)).Nonempty then
            s(canonicalCenter _ h, u)
          else s(u, u) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hadj : Hst.Adj a b := he
        rw [graphOfAdj_adj_iff] at hadj
        have hlt := hadj.2.1
        unfold scaleStarAdj at hlt
        simp only [hadj.1, ↓reduceIte] at hlt
        split_ifs at hlt with hcond
        · rcases hcond.1 with ⟨t, c, hne, _, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩
          · have hcb : out b t = c := (Finset.mem_filter.mp hb).2
            refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
              Finset.mem_image.mpr ⟨b, Finset.mem_univ b, ?_⟩⟩
            subst hcb
            rw [dite_eq_left_of_eq_true (eq_true hne)]
          · have hca : out a t = c := (Finset.mem_filter.mp ha).2
            refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
              Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩⟩
            subst hca
            rw [dite_eq_left_of_eq_true (eq_true hne), Sym2.eq_swap]
        · exact absurd hlt (lt_irrefl _)
    have hnat : edgeCount Hst ≤ T * n := by
      have h1 : (Hst.edgeFinset : Set (Sym2 V)) = Hst.edgeSet := by ext e; simp
      rw [edgeCount_eq, ← h1, Set.ncard_coe_finset]
      calc Hst.edgeFinset.card
          ≤ ((Finset.univ : Finset (Fin T)).biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ t : Fin T, ((Finset.univ : Finset V).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ _t : Fin T, (Finset.univ : Finset V).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = T * n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_univ, smul_eq_mul]
    exact_mod_cast hnat
  -- 3. Big center clique: `≤ |bigCentersOf out|^2 ≤ 9 * T^2 * n`
  have hclq_le : (edgeCount (graphOfAdj (scaleBigCliqueAdj out est Wcap)) : ℝ) ≤
      9 * (T : ℝ) ^ 2 * (n : ℝ) := by
    let Hcl := graphOfAdj (scaleBigCliqueAdj out est Wcap)
    let B := bigCentersOf out
    have hsub : Hcl.edgeFinset ⊆ (B ×ˢ B).image fun p ↦ s(p.1, p.2) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hadj : Hcl.Adj a b := he
        rw [graphOfAdj_adj_iff] at hadj
        have hlt := hadj.2.1
        unfold scaleBigCliqueAdj at hlt
        simp only [hadj.1, ↓reduceIte] at hlt
        split_ifs at hlt with hc
        · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨hc.1, hc.2.1⟩, rfl⟩
        · exact absurd hlt (lt_irrefl _)
    have hnat : edgeCount Hcl ≤ 9 * T ^ 2 * n := by
      have h1 : (Hcl.edgeFinset : Set (Sym2 V)) = Hcl.edgeSet := by ext e; simp
      rw [edgeCount_eq, ← h1, Set.ncard_coe_finset]
      have hB := card_bigCentersOf_le hn1 out
      have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      calc Hcl.edgeFinset.card
          ≤ ((B ×ˢ B).image fun p ↦ s(p.1, p.2)).card := Finset.card_le_card hsub
        _ ≤ (B ×ˢ B).card := Finset.card_image_le
        _ = B.card * B.card := Finset.card_product B B
        _ ≤ (3 * T * Nat.sqrt n) * (3 * T * Nat.sqrt n) := Nat.mul_le_mul hB hB
        _ = 9 * T ^ 2 * (Nat.sqrt n * Nat.sqrt n) := by ring
        _ ≤ 9 * T ^ 2 * n := Nat.mul_le_mul_left _ hsq
    have : (edgeCount Hcl : ℝ) ≤ ((9 * T ^ 2 * n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this; exact this
  have hcast : (edgeCount (graphOfAdj (scaleHopsetAdj A out est k ℓ_bf ε_hp Wcap)) : ℝ) ≤
      (edgeCount (graphOfAdj (scaleSmallAdj A out k ε_hp Wcap)) : ℝ) +
      (edgeCount (graphOfAdj (scaleStarAdj A out ℓ_bf Wcap)) : ℝ) +
      (edgeCount (graphOfAdj (scaleBigCliqueAdj out est Wcap)) : ℝ) := by exact_mod_cast hsplit
  linarith

end Papers.arxiv_1911_07154

end
