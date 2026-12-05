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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1911_07154.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1911_07154.NearestSquaringMath

/-!
# Centralized Sparse Hopsets (Thorup–Zwick / Huang–Pettie)

This module proves the unconditional existence of centralized sparse `(β', ε)`-hopsets used as the
local small-cluster subroutine in Algorithm 1 (`main.tex:258, 268, 274, 279`, citing Huang–Pettie
2019 / Thorup–Zwick 2006) of Yasamin Nazari, *Sparse Hopsets in Congested Clique*
(`arXiv:1911.07154`):

* `hpLevels`: hierarchy depth `L = Nat.clog 2 (k + 1) - 1` (`2^L ≤ k ≤ 2^{L+1} - 1`).
* `hpHopBound`: explicit hopbound `(2 * ⌈16 * L / ε⌉ + 3)^L = O((log k / ε)^{log₂(k+1) - 1})`.
* `huang_pettie_hopset_exists`: on any finite undirected graph `G` with `s = |V|` vertices,
  strictly positive edge weights `w`, `k ≥ 2`, and `0 < ε ≤ 1`, there deterministically exists a
  `(hpHopBound k ε, ε)`-hopset `(H, wH)` with `edgeCount H ≤ 7 * s^{1 + 1 / k}` edges.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Parameters and Hopbound Recurrence -/

/-- Hierarchy depth `L = Nat.clog 2 (k + 1) - 1` (`L ≥ 1` and `k ≤ 2^{L+1} - 1` for `k ≥ 2`). -/
@[expose]
def hpLevels (k : ℕ) : ℕ :=
  Nat.clog 2 (k + 1) - 1

/-- Segment count `M = ⌈16 * L / ε⌉` used at each inductive level of the hopset stretch proof. -/
@[expose]
noncomputable def hpSegments (k : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (16 * (hpLevels k : ℝ) / ε)

/-- Explicit hopbound `β' = (2 * M + 3)^L = O((log k / ε)^{log₂(k+1) - 1})` of the centralized
Huang–Pettie / Thorup–Zwick hopset (`main.tex:258, 274`). -/
@[expose]
noncomputable def hpHopBound (k : ℕ) (ε : ℝ) : ℕ :=
  (2 * hpSegments k ε + 3) ^ hpLevels k

/-- The Huang–Pettie hopbound is always at least `1`. -/
theorem one_le_hpHopBound (k : ℕ) (ε : ℝ) : 1 ≤ hpHopBound k ε := by
  unfold hpHopBound; exact Nat.one_le_pow _ _ (by omega)

theorem one_le_hpLevels {k : ℕ} (hk : 2 ≤ k) : 1 ≤ hpLevels k := by
  unfold hpLevels
  have h2 : 1 < Nat.clog 2 (k + 1) := by
    by_contra hle
    have hpow := Nat.le_pow_clog (b := 2) (by omega) (k + 1)
    have hle1 : Nat.clog 2 (k + 1) ≤ 1 := Nat.le_of_not_lt hle
    have hpow2 : 2 ^ Nat.clog 2 (k + 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
    omega
  omega

theorem le_two_pow_hpLevels_succ_sub_one {k : ℕ} (hk : 2 ≤ k) :
    k ≤ 2 ^ (hpLevels k + 1) - 1 := by
  have h1 : 1 ≤ hpLevels k := one_le_hpLevels hk
  have heq : hpLevels k + 1 = Nat.clog 2 (k + 1) := by
    unfold hpLevels at h1 ⊢; omega
  rw [heq]
  have hpow := Nat.le_pow_clog (b := 2) (by omega) (k + 1)
  omega

private def hpBeta (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => M * (hpBeta M i + 1) + 2 * hpBeta M i + 1

private theorem one_le_hpBeta (M i : ℕ) : 1 ≤ hpBeta M i := by
  cases i <;> simp [hpBeta]

private theorem hpBeta_le_pow (M i : ℕ) : hpBeta M i ≤ (2 * M + 3) ^ i := by
  induction i with
  | zero => simp [hpBeta]
  | succ i ih =>
    have h1 : 1 ≤ hpBeta M i := one_le_hpBeta M i
    calc hpBeta M (i + 1) = M * (hpBeta M i + 1) + 2 * hpBeta M i + 1 := rfl
      _ ≤ (2 * M + 3) * hpBeta M i := by nlinarith
      _ ≤ (2 * M + 3) * (2 * M + 3) ^ i := Nat.mul_le_mul_left _ ih
      _ = (2 * M + 3) ^ (i + 1) := by rw [pow_succ']

/-! ### Hierarchy, Bunches, Pivots, and Hopset Graph -/

/-- Vertices promoted to at least level `i` under level assignment `ℓ : V → Fin (L + 1)`. -/
def hpLevelSet {V : Type u} [Fintype V] {L : ℕ} (ℓ : V → Fin (L + 1)) (i : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ i ≤ (ℓ v).val

private theorem hpLevelSet_zero {V : Type u} [Fintype V] {L : ℕ} (ℓ : V → Fin (L + 1)) :
    hpLevelSet ℓ 0 = Finset.univ := by
  ext v; simp [hpLevelSet]

private theorem hpLevelSet_top {V : Type u} [Fintype V] {L : ℕ} (ℓ : V → Fin (L + 1)) :
    hpLevelSet ℓ (L + 1) = ∅ := by
  ext v; simp only [hpLevelSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_le]
  exact (ℓ v).isLt

private theorem mem_hpLevelSet_iff {V : Type u} [Fintype V] {L : ℕ} {ℓ : V → Fin (L + 1)}
    {i : ℕ} {v : V} : v ∈ hpLevelSet ℓ i ↔ i ≤ (ℓ v).val := by
  simp [hpLevelSet]

/-- Distance from `u` to the next hierarchy level `A_{i+1}` (`⊤` when unreachable or `i = L`). -/
noncomputable def hpDistNext {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {L : ℕ} (ℓ : V → Fin (L + 1)) (i : ℕ) (u : V) : ℝ≥0∞ :=
  ⨅ (v : V) (_ : v ∈ hpLevelSet ℓ (i + 1)), graphDist G w u v

private theorem hpDistNext_top {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {L : ℕ} (ℓ : V → Fin (L + 1)) (u : V) :
    hpDistNext G w ℓ L u = ⊤ := by
  unfold hpDistNext
  rw [hpLevelSet_top]
  exact top_unique (le_iInf₂ fun _ hv ↦ (Finset.notMem_empty _ hv).elim)

private theorem hpDistNext_le {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {L : ℕ} (ℓ : V → Fin (L + 1)) (i : ℕ) (u : V) {v : V} (hv : v ∈ hpLevelSet ℓ (i + 1)) :
    hpDistNext G w ℓ i u ≤ graphDist G w u v :=
  iInf₂_le v hv

/-- Level-`i` bunch `B_i(u) = {v ∈ A_i | d_G(u, v) < d_G(u, A_{i+1})}` (`A_L` clique at `i = L`). -/
noncomputable def hpBunch {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {L : ℕ} (ℓ : V → Fin (L + 1)) (i : ℕ) (u : V) : Finset V := by
  classical
  exact (hpLevelSet ℓ i).filter fun v ↦ graphDist G w u v < hpDistNext G w ℓ i u

/-- Canonical closest pivot `p_{i+1}(u) ∈ A_{i+1}` when `d_G(u, A_{i+1}) < ⊤`. -/
noncomputable def hpPivot {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {L : ℕ} (ℓ : V → Fin (L + 1)) (i : ℕ) (u : V) : Option V := by
  classical
  exact if h : ∃ v ∈ hpLevelSet ℓ (i + 1),
      graphDist G w u v = hpDistNext G w ℓ i u ∧ graphDist G w u v < ⊤ then
    some h.choose
  else none

private theorem hpPivot_some_of_lt_top {V : Type u} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) {L : ℕ} (ℓ : V → Fin (L + 1)) (i : ℕ) (u : V)
    (hlt : hpDistNext G w ℓ i u < ⊤) :
    ∃ p : V, hpPivot G w ℓ i u = some p ∧ p ∈ hpLevelSet ℓ (i + 1) ∧
      graphDist G w u p = hpDistNext G w ℓ i u := by
  classical
  have hne : (hpLevelSet ℓ (i + 1)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : hpDistNext G w ℓ i u = ⊤ := by
      unfold hpDistNext; rw [hemp]
      exact top_unique (le_iInf₂ fun _ hv ↦ (Finset.notMem_empty _ hv).elim)
    exact hlt.ne htop
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    Finset.exists_min_image (hpLevelSet ℓ (i + 1)) (graphDist G w u) hne
  have hp₀_eq : graphDist G w u p₀ = hpDistNext G w ℓ i u :=
    le_antisymm (le_iInf₂ fun v hv ↦ hp₀_min v hv) (hpDistNext_le G w ℓ i u hp₀_mem)
  have hex : ∃ v ∈ hpLevelSet ℓ (i + 1),
      graphDist G w u v = hpDistNext G w ℓ i u ∧ graphDist G w u v < ⊤ :=
    ⟨p₀, hp₀_mem, hp₀_eq, hp₀_eq.symm ▸ hlt⟩
  refine ⟨hex.choose, ?_, hex.choose_spec.1, hex.choose_spec.2.1⟩
  unfold hpPivot
  rw [dite_eq_left_of_eq_true (eq_true hex)]

private def hpDirEdge {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {L : ℕ} (ℓ : V → Fin (L + 1)) (i : ℕ) (u v : V) : Prop :=
  u ≠ v ∧ graphDist G w u v < ⊤ ∧ u ∈ hpLevelSet ℓ i ∧
    (v ∈ hpBunch G w ℓ i u ∨ hpPivot G w ℓ i u = some v)

/-- Undirected sparse hopset graph induced by a level assignment `ℓ : V → Fin (L + 1)`. -/
noncomputable def hpGraph {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {L : ℕ} (ℓ : V → Fin (L + 1)) : SimpleGraph V where
  Adj u v := ∃ i < L + 1, hpDirEdge G w ℓ i u v ∨ hpDirEdge G w ℓ i v u
  symm := ⟨fun _ _ ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ by rcases h with h | h <;> exact h.1 rfl⟩

/-- Exact shortest-path edge weight function for `hpGraph G w ℓ`. -/
noncomputable def hpWeight {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (graphDist G w u v).toReal, fun u v ↦ by
    dsimp only; rw [graphDist_comm]⟩

private theorem graphDist_pos_of_ne {V : Type u} [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) {u v : V} (hne : u ≠ v) :
    0 < graphDist G w u v := by
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ (hw h).le
  by_cases hr : G.Reachable u v
  · obtain ⟨p, -, hp⟩ := exists_isPath_eq_graphDist hw0 hr
    rw [← hp]
    cases p with
    | nil => exact absurd rfl hne
    | cons hadj q =>
      rw [SimpleGraph.walkLength_cons]
      have hpos : 0 < w s(_, _) + SimpleGraph.walkLength w q :=
        add_pos_of_pos_of_nonneg (hw hadj) (SimpleGraph.walkLength_nonneg w hw0 q)
      exact ENNReal.ofReal_pos.mpr hpos
  · rw [graphDist_eq_top_of_not_reachable hr]
    exact ENNReal.zero_lt_top

private theorem hpWeight_pos {V : Type u} [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) {L : ℕ} {ℓ : V → Fin (L + 1)}
    ⦃u v : V⦄ (hadj : (hpGraph G w ℓ).Adj u v) : 0 < hpWeight G w s(u, v) := by
  rcases hadj with ⟨i, _, h | h⟩
  · unfold hpWeight; simp only [Sym2.lift_mk]
    exact ENNReal.toReal_pos (graphDist_pos_of_ne hw h.1).ne' h.2.1.ne
  · unfold hpWeight; simp only [Sym2.lift_mk]
    rw [graphDist_comm]
    exact ENNReal.toReal_pos (graphDist_pos_of_ne hw h.1).ne' h.2.1.ne

private theorem graphDist_le_hp_union {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {L : ℕ} (ℓ : V → Fin (L + 1)) (β : ℕ) (u v : V) :
    graphDist G w u v ≤
      hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w)) β u v := by
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ (hw h).le
  refine (graphDist_le_union_of_ge hw0 (fun a b h ↦ (hpWeight_pos hw h).le) ?_ u v).trans
    (graphDist_le_hopDist _ _ β u v)
  intro a b hadj
  rcases hadj with ⟨_, _, h | h⟩
  · unfold hpWeight; simp only [Sym2.lift_mk, ENNReal.ofReal_toReal h.2.1.ne, le_rfl]
  · unfold hpWeight; simp only [Sym2.lift_mk]; rw [graphDist_comm]
    simp only [ENNReal.ofReal_toReal h.2.1.ne, le_rfl]

private theorem hp_one_hop_of_dir {V : Type u} [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {L : ℕ} {ℓ : V → Fin (L + 1)} {i : ℕ} (hi : i < L + 1) {u v : V}
    (hfin : graphDist G w u v < ⊤) (hu : u ∈ hpLevelSet ℓ i)
    (hv : v ∈ hpBunch G w ℓ i u ∨ hpPivot G w ℓ i u = some v) :
    hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w)) 1 u v ≤
      graphDist G w u v := by
  by_cases huv : u = v
  · subst huv; simp
  · have hadjH : (hpGraph G w ℓ).Adj u v := ⟨i, hi, Or.inl ⟨huv, hfin, hu, hv⟩⟩
    have hadjU : (G ⊔ hpGraph G w ℓ).Adj u v := Or.inr hadjH
    refine (hopDist_adj_le (ℓ := 1) le_rfl hadjU).trans ?_
    refine (ENNReal.ofReal_le_ofReal (unionWeight_le_right G _ w _ hadjH)).trans ?_
    unfold hpWeight; simp only [Sym2.lift_mk, ENNReal.ofReal_toReal hfin.ne, le_rfl]

/-! ### Deterministic Stretch and Hopbound Analysis (Upward Level Induction) -/

private theorem walk_split_threshold {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {u v : V} (p : G.Walk u v) : ∀ {B : ℝ}, 0 < B → B < SimpleGraph.walkLength w p →
      ∃ (z z' : V) (p₁ : G.Walk u z) (hadj : G.Adj z z') (p₂ : G.Walk z' v),
        p = p₁.append (.cons hadj p₂) ∧
        SimpleGraph.walkLength w p₁ < B ∧
        B ≤ SimpleGraph.walkLength w p₁ + w s(z, z') := by
  induction p with
  | nil => intro B hB hlt; simp at hlt; linarith
  | cons hadj q ih =>
    rename_i a b c
    intro B hB hlt
    rw [SimpleGraph.walkLength_cons] at hlt
    by_cases h1 : B ≤ w s(a, b)
    · exact ⟨a, b, .nil, hadj, q, rfl, by simpa using hB, by simpa using h1⟩
    · have hB' : 0 < B - w s(a, b) := by linarith
      obtain ⟨z, z', q₁, hadj', q₂, hq, hlt1, hge1⟩ := ih hB' (by linarith)
      refine ⟨z, z', .cons hadj q₁, hadj', q₂, by simp [hq], ?_, ?_⟩
      · rw [SimpleGraph.walkLength_cons]; linarith
      · rw [SimpleGraph.walkLength_cons]; linarith

private theorem walk_decompose_or_portal {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {L : ℕ} (ℓ : V → Fin (L + 1)) (M i : ℕ) {eps B : ℝ}
    (heps0 : 0 ≤ eps) (hB : 0 < B)
    (hIH : ∀ x y : V, graphDist G w x y ≤ ENNReal.ofReal B →
      hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w))
        (hpBeta M i) x y ≤ ENNReal.ofReal (1 + eps) * graphDist G w x y ∨
      ∃ z ∈ hpLevelSet ℓ (i + 1),
        hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w))
          (hpBeta M i) x z ≤ ENNReal.ofReal (4 * B)) :
    ∀ (m : ℕ) {u v : V} (p : G.Walk u v),
      SimpleGraph.walkLength w p ≤ (m : ℝ) * B →
      hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w))
        (m * (hpBeta M i + 1)) u v ≤
        ENNReal.ofReal (1 + eps) * ENNReal.ofReal (SimpleGraph.walkLength w p) ∨
      ∃ (h₁ h₂ : ℕ) (x₁ x₂ : V) (L₁ Lmid L₂ : ℝ),
        h₁ + h₂ ≤ m * (hpBeta M i + 1) ∧
        0 ≤ L₁ ∧ 0 ≤ Lmid ∧ 0 ≤ L₂ ∧
        L₁ + Lmid + L₂ = SimpleGraph.walkLength w p ∧
        graphDist G w u x₁ ≤ ENNReal.ofReal L₁ ∧
        graphDist G w x₁ x₂ ≤ ENNReal.ofReal Lmid ∧
        hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w)) h₁ u x₁ ≤
          ENNReal.ofReal (1 + eps) * ENNReal.ofReal L₁ ∧
        hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w)) h₂ x₂ v ≤
          ENNReal.ofReal (1 + eps) * ENNReal.ofReal L₂ ∧
        (∃ z₁ ∈ hpLevelSet ℓ (i + 1),
          hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w))
            (hpBeta M i) x₁ z₁ ≤ ENNReal.ofReal (4 * B)) ∧
        (∃ z₂ ∈ hpLevelSet ℓ (i + 1),
          hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w))
            (hpBeta M i) x₂ z₂ ≤ ENNReal.ofReal (4 * B)) := by
  let G' := G ⊔ hpGraph G w ℓ
  let w' := unionWeight G (hpGraph G w ℓ) w (hpWeight G w)
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ (hw h).le
  have hw'0 : ∀ ⦃a b : V⦄, G'.Adj a b → 0 ≤ w' s(a, b) :=
    unionWeight_nonneg hw0 (fun a b h ↦ (hpWeight_pos hw h).le)
  have hedge : ∀ {a b : V} (hab : G.Adj a b),
      hopDist G' w' 1 a b ≤ ENNReal.ofReal (1 + eps) * ENNReal.ofReal (w s(a, b)) := by
    intro a b hab
    have hle1 : hopDist G' w' 1 a b ≤ ENNReal.ofReal (w s(a, b)) :=
      (hopDist_adj_le (ℓ := 1) le_rfl (Or.inl hab)).trans
        (ENNReal.ofReal_le_ofReal (unionWeight_le_left G _ w _ hab))
    refine hle1.trans ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hw hab])
  intro m
  induction m with
  | zero =>
    intro u v p hp
    simp only [Nat.cast_zero, zero_mul] at hp
    have hp0 : SimpleGraph.walkLength w p = 0 :=
      le_antisymm hp (SimpleGraph.walkLength_nonneg w hw0 p)
    cases p with
    | nil => left; simp
    | cons hadj q =>
      rw [SimpleGraph.walkLength_cons] at hp0
      linarith [hw hadj, SimpleGraph.walkLength_nonneg w hw0 q]
  | succ m ih =>
    intro u v p hp
    by_cases hleB : SimpleGraph.walkLength w p ≤ B
    · have hd_le : graphDist G w u v ≤ ENNReal.ofReal B :=
        (graphDist_le_of_walk (w := w) p).trans (ENNReal.ofReal_le_ofReal hleB)
      rcases hIH u v hd_le with hcov | hz1
      · left
        have hstep : hpBeta M i ≤ (m + 1) * (hpBeta M i + 1) := by nlinarith
        calc hopDist G' w' ((m + 1) * (hpBeta M i + 1)) u v
            ≤ hopDist G' w' (hpBeta M i) u v := hopDist_anti_hops hstep u v
          _ ≤ ENNReal.ofReal (1 + eps) * graphDist G w u v := hcov
          _ ≤ ENNReal.ofReal (1 + eps) * ENNReal.ofReal (SimpleGraph.walkLength w p) :=
              mul_le_mul_right (graphDist_le_of_walk (w := w) p) _
      · rcases hIH v u (graphDist_comm G w v u ▸ hd_le) with hcov' | hz2
        · left
          have hstep : hpBeta M i ≤ (m + 1) * (hpBeta M i + 1) := by nlinarith
          rw [hopDist_comm G' w' (hpBeta M i) v u, graphDist_comm G w v u] at hcov'
          calc hopDist G' w' ((m + 1) * (hpBeta M i + 1)) u v
              ≤ hopDist G' w' (hpBeta M i) u v := hopDist_anti_hops hstep u v
            _ ≤ ENNReal.ofReal (1 + eps) * graphDist G w u v := hcov'
            _ ≤ ENNReal.ofReal (1 + eps) * ENNReal.ofReal (SimpleGraph.walkLength w p) :=
                mul_le_mul_right (graphDist_le_of_walk (w := w) p) _
        · right
          exact ⟨0, 0, u, v, 0, SimpleGraph.walkLength w p, 0, by omega,
            le_rfl, SimpleGraph.walkLength_nonneg w hw0 p, le_rfl, by ring,
            by simp, graphDist_le_of_walk (w := w) p, by simp, by simp, hz1, hz2⟩
    · have hgtB : B < SimpleGraph.walkLength w p := lt_of_not_ge hleB
      obtain ⟨z, z', p₁, hadj, p₂, hp_eq, hp1_lt, hcross⟩ := walk_split_threshold p hB hgtB
      have hp_sum : SimpleGraph.walkLength w p =
          SimpleGraph.walkLength w p₁ + w s(z, z') + SimpleGraph.walkLength w p₂ := by
        rw [hp_eq, SimpleGraph.walkLength_append, SimpleGraph.walkLength_cons]; ring
      have hp1_nonneg : 0 ≤ SimpleGraph.walkLength w p₁ := SimpleGraph.walkLength_nonneg w hw0 p₁
      have hp2_nonneg : 0 ≤ SimpleGraph.walkLength w p₂ := SimpleGraph.walkLength_nonneg w hw0 p₂
      have hp2_le : SimpleGraph.walkLength w p₂ ≤ (m : ℝ) * B := by
        push_cast at hp; linarith
      have hd1_le : graphDist G w u z ≤ ENNReal.ofReal B :=
        (graphDist_le_of_walk (w := w) p₁).trans (ENNReal.ofReal_le_ofReal hp1_lt.le)
      have hcov1_or :
          hopDist G' w' (hpBeta M i) u z ≤
            ENNReal.ofReal (1 + eps) * ENNReal.ofReal (SimpleGraph.walkLength w p₁) ∨
          ((∃ z₁ ∈ hpLevelSet ℓ (i + 1),
              hopDist G' w' (hpBeta M i) u z₁ ≤ ENNReal.ofReal (4 * B)) ∧
           (∃ z₂ ∈ hpLevelSet ℓ (i + 1),
              hopDist G' w' (hpBeta M i) z z₂ ≤ ENNReal.ofReal (4 * B))) := by
        rcases hIH u z hd1_le with hc1 | hz1
        · exact Or.inl (hc1.trans (mul_le_mul_right (graphDist_le_of_walk (w := w) p₁) _))
        · rcases hIH z u (graphDist_comm G w z u ▸ hd1_le) with hc2 | hz2
          · rw [hopDist_comm G' w' (hpBeta M i) z u, graphDist_comm G w z u] at hc2
            exact Or.inl (hc2.trans (mul_le_mul_right (graphDist_le_of_walk (w := w) p₁) _))
          · exact Or.inr ⟨hz1, hz2⟩
      rcases hcov1_or with hcov1 | ⟨hz1_u, hz2_z⟩
      · rcases ih p₂ hp2_le with hcov2 |
            ⟨h₁, h₂, x₁, x₂, L₁, Lmid, L₂, hhs, hL1, hLm, hL2, hsum2, hdL1, hdmid,
              hx1, hx2, hp1, hp2⟩
        · left
          have hhop : (m + 1) * (hpBeta M i + 1) =
              hpBeta M i + (1 + m * (hpBeta M i + 1)) := by ring
          rw [hhop]
          calc hopDist G' w' (hpBeta M i + (1 + m * (hpBeta M i + 1))) u v
              ≤ hopDist G' w' (hpBeta M i) u z +
                hopDist G' w' (1 + m * (hpBeta M i + 1)) z v :=
                hopDist_triangle_add hw'0 _ _ u z v
            _ ≤ hopDist G' w' (hpBeta M i) u z +
                (hopDist G' w' 1 z z' + hopDist G' w' (m * (hpBeta M i + 1)) z' v) :=
                add_le_add le_rfl (hopDist_triangle_add hw'0 _ _ z z' v)
            _ ≤ ENNReal.ofReal (1 + eps) * ENNReal.ofReal (SimpleGraph.walkLength w p₁) +
                (ENNReal.ofReal (1 + eps) * ENNReal.ofReal (w s(z, z')) +
                 ENNReal.ofReal (1 + eps) * ENNReal.ofReal (SimpleGraph.walkLength w p₂)) :=
                add_le_add hcov1 (add_le_add (hedge hadj) hcov2)
            _ = ENNReal.ofReal (1 + eps) * ENNReal.ofReal (SimpleGraph.walkLength w p) := by
                rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (hw hadj).le hp2_nonneg,
                  ← ENNReal.ofReal_add hp1_nonneg (add_nonneg (hw hadj).le hp2_nonneg),
                  hp_sum, add_assoc]
        · right
          have hd_ux1 : graphDist G w u x₁ ≤
              ENNReal.ofReal (SimpleGraph.walkLength w p₁ + w s(z, z') + L₁) := by
            calc graphDist G w u x₁
                ≤ graphDist G w u z + graphDist G w z x₁ := graphDist_triangle hw0 u z x₁
              _ ≤ graphDist G w u z + (graphDist G w z z' + graphDist G w z' x₁) :=
                  add_le_add le_rfl (graphDist_triangle hw0 z z' x₁)
              _ ≤ ENNReal.ofReal (SimpleGraph.walkLength w p₁) +
                  (ENNReal.ofReal (w s(z, z')) + ENNReal.ofReal L₁) :=
                  add_le_add (graphDist_le_of_walk (w := w) p₁)
                    (add_le_add (graphDist_adj_le (w := w) hadj) hdL1)
              _ = ENNReal.ofReal (SimpleGraph.walkLength w p₁ + w s(z, z') + L₁) := by
                  rw [← ENNReal.ofReal_add (hw hadj).le hL1,
                    ← ENNReal.ofReal_add hp1_nonneg (add_nonneg (hw hadj).le hL1), add_assoc]
          refine ⟨hpBeta M i + 1 + h₁, h₂, x₁, x₂,
            SimpleGraph.walkLength w p₁ + w s(z, z') + L₁, Lmid, L₂,
            by nlinarith, by linarith [hw hadj], hLm, hL2, by linarith, hd_ux1, hdmid,
            ?_, hx2, hp1, hp2⟩
          calc hopDist G' w' (hpBeta M i + 1 + h₁) u x₁
              ≤ hopDist G' w' (hpBeta M i) u z + hopDist G' w' (1 + h₁) z x₁ := by
                rw [add_assoc]; exact hopDist_triangle_add hw'0 _ _ u z x₁
            _ ≤ hopDist G' w' (hpBeta M i) u z + (hopDist G' w' 1 z z' + hopDist G' w' h₁ z' x₁) :=
                add_le_add le_rfl (hopDist_triangle_add hw'0 _ _ z z' x₁)
            _ ≤ ENNReal.ofReal (1 + eps) * ENNReal.ofReal (SimpleGraph.walkLength w p₁) +
                (ENNReal.ofReal (1 + eps) * ENNReal.ofReal (w s(z, z')) +
                 ENNReal.ofReal (1 + eps) * ENNReal.ofReal L₁) :=
                add_le_add hcov1 (add_le_add (hedge hadj) hx1)
            _ = ENNReal.ofReal (1 + eps) *
                  ENNReal.ofReal (SimpleGraph.walkLength w p₁ + w s(z, z') + L₁) := by
                rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (hw hadj).le hL1,
                  ← ENNReal.ofReal_add hp1_nonneg (add_nonneg (hw hadj).le hL1), add_assoc]
      · rcases ih p₂ hp2_le with hcov2 |
            ⟨h₁, h₂, x₁, x₂, L₁, Lmid, L₂, hhs, hL1, hLm, hL2, hsum2, hdL1, hdmid,
              _, hx2, _, hp2⟩
        · right
          have hhop : 0 + (1 + m * (hpBeta M i + 1)) ≤ (m + 1) * (hpBeta M i + 1) := by
            have := one_le_hpBeta M i; nlinarith
          refine ⟨0, 1 + m * (hpBeta M i + 1), u, z, 0, SimpleGraph.walkLength w p₁,
            w s(z, z') + SimpleGraph.walkLength w p₂, hhop, le_rfl, hp1_nonneg,
            add_nonneg (hw hadj).le hp2_nonneg, by linarith, by simp,
            graphDist_le_of_walk (w := w) p₁, by simp, ?_, hz1_u, hz2_z⟩
          calc hopDist G' w' (1 + m * (hpBeta M i + 1)) z v
              ≤ hopDist G' w' 1 z z' + hopDist G' w' (m * (hpBeta M i + 1)) z' v :=
                hopDist_triangle_add hw'0 _ _ z z' v
            _ ≤ ENNReal.ofReal (1 + eps) * ENNReal.ofReal (w s(z, z')) +
                ENNReal.ofReal (1 + eps) * ENNReal.ofReal (SimpleGraph.walkLength w p₂) :=
                add_le_add (hedge hadj) hcov2
            _ = ENNReal.ofReal (1 + eps) *
                  ENNReal.ofReal (w s(z, z') + SimpleGraph.walkLength w p₂) := by
                rw [← mul_add, ← ENNReal.ofReal_add (hw hadj).le hp2_nonneg]
        · right
          have hhop : 0 + h₂ ≤ (m + 1) * (hpBeta M i + 1) := by nlinarith
          have hd_ux2 : graphDist G w u x₂ ≤
              ENNReal.ofReal (SimpleGraph.walkLength w p₁ + w s(z, z') + L₁ + Lmid) := by
            calc graphDist G w u x₂
                ≤ graphDist G w u z + graphDist G w z x₂ := graphDist_triangle hw0 u z x₂
              _ ≤ graphDist G w u z + (graphDist G w z z' + graphDist G w z' x₂) :=
                  add_le_add le_rfl (graphDist_triangle hw0 z z' x₂)
              _ ≤ graphDist G w u z +
                  (graphDist G w z z' + (graphDist G w z' x₁ + graphDist G w x₁ x₂)) :=
                  add_le_add le_rfl (add_le_add le_rfl (graphDist_triangle hw0 z' x₁ x₂))
              _ ≤ ENNReal.ofReal (SimpleGraph.walkLength w p₁) +
                  (ENNReal.ofReal (w s(z, z')) + (ENNReal.ofReal L₁ + ENNReal.ofReal Lmid)) :=
                  add_le_add (graphDist_le_of_walk (w := w) p₁)
                    (add_le_add (graphDist_adj_le (w := w) hadj) (add_le_add hdL1 hdmid))
              _ = ENNReal.ofReal (SimpleGraph.walkLength w p₁ + w s(z, z') + L₁ + Lmid) := by
                  rw [← ENNReal.ofReal_add hL1 hLm,
                    ← ENNReal.ofReal_add (hw hadj).le (add_nonneg hL1 hLm),
                    ← ENNReal.ofReal_add hp1_nonneg
                      (add_nonneg (hw hadj).le (add_nonneg hL1 hLm)),
                    add_assoc, add_assoc]
          exact ⟨0, h₂, u, x₂, 0, SimpleGraph.walkLength w p₁ + w s(z, z') + L₁ + Lmid, L₂,
            hhop, le_rfl, by linarith [hw hadj], hL2, by linarith, by simp, hd_ux2, by simp,
            hx2, hz1_u, hp2⟩

/-- **Inductive Stretch Lemma**: For every hierarchy level `i ≤ L` (`16 ≤ M`, `16 * L ≤ M`) and
every pair `(u, v)` with `d_G(u, v) < ⊤`, either `u` and `v` are connected within `hpBeta M i` hops
with stretch `1 + 16 * i / M`, or `u` has a portal `z ∈ A_{i+1}` within `hpBeta M i` hops and
distance `4 * d_G(u, v)`. -/
private theorem hp_level_stretch {V : Type u} [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {L M : ℕ} (hM16 : 16 ≤ M) (hML : 16 * L ≤ M) (ℓ : V → Fin (L + 1)) :
    ∀ i ≤ L, ∀ u v : V, graphDist G w u v < ⊤ →
      hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w))
        (hpBeta M i) u v ≤
        ENNReal.ofReal (1 + (16 * i : ℝ) / (M : ℝ)) * graphDist G w u v ∨
      ∃ z ∈ hpLevelSet ℓ (i + 1),
        hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w))
          (hpBeta M i) u z ≤ ENNReal.ofReal 4 * graphDist G w u v := by
  let G' := G ⊔ hpGraph G w ℓ
  let w' := unionWeight G (hpGraph G w ℓ) w (hpWeight G w)
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ (hw h).le
  have hw'0 : ∀ ⦃a b : V⦄, G'.Adj a b → 0 ≤ w' s(a, b) :=
    unionWeight_nonneg hw0 (fun a b h ↦ (hpWeight_pos hw h).le)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
  intro i
  induction i with
  | zero =>
    intro _ u v hfin
    by_cases hlt : graphDist G w u v < hpDistNext G w ℓ 0 u
    · left
      have hu0 : u ∈ hpLevelSet ℓ 0 := by rw [hpLevelSet_zero]; exact Finset.mem_univ u
      have hv0 : v ∈ hpLevelSet ℓ 0 := by rw [hpLevelSet_zero]; exact Finset.mem_univ v
      have hbv : v ∈ hpBunch G w ℓ 0 u := by
        unfold hpBunch; exact Finset.mem_filter.mpr ⟨hv0, hlt⟩
      simpa [hpBeta] using hp_one_hop_of_dir (Nat.zero_lt_succ L) hfin hu0 (Or.inl hbv)
    · right
      have hle : hpDistNext G w ℓ 0 u ≤ graphDist G w u v := le_of_not_gt hlt
      obtain ⟨p, hp_piv, hp_mem, hp_eq⟩ :=
        hpPivot_some_of_lt_top G w ℓ 0 u (lt_of_le_of_lt hle hfin)
      have hu0 : u ∈ hpLevelSet ℓ 0 := by rw [hpLevelSet_zero]; exact Finset.mem_univ u
      have h1 : hopDist G' w' 1 u p ≤ graphDist G w u p :=
        hp_one_hop_of_dir (Nat.zero_lt_succ L) (hp_eq.symm ▸ lt_of_le_of_lt hle hfin) hu0
          (Or.inr hp_piv)
      refine ⟨p, hp_mem, ?_⟩
      change hopDist G' w' 1 u p ≤ _
      calc hopDist G' w' 1 u p ≤ graphDist G w u p := h1
        _ = hpDistNext G w ℓ 0 u := hp_eq
        _ ≤ graphDist G w u v := hle
        _ = 1 * graphDist G w u v := (one_mul _).symm
        _ ≤ ENNReal.ofReal 4 * graphDist G w u v :=
            mul_le_mul_left (by norm_num) _
  | succ i ih =>
    intro hiL u v hfin
    have hi_lt : i < L := Nat.lt_of_succ_le hiL
    have hih := ih hi_lt.le
    by_cases huv : u = v
    · left; subst huv; simp
    · have hreach : G.Reachable u v := by
        by_contra hnr; exact hfin.ne (graphDist_eq_top_of_not_reachable hnr)
      obtain ⟨p, -, hpeq⟩ := exists_isPath_eq_graphDist hw0 hreach
      let D : ℝ := SimpleGraph.walkLength w p
      have hD_pos : 0 < D := by
        have hpos : 0 < graphDist G w u v := graphDist_pos_of_ne hw huv
        rw [← hpeq] at hpos
        exact ENNReal.ofReal_pos.mp hpos
      let B : ℝ := D / (M : ℝ)
      have hB_pos : 0 < B := div_pos hD_pos hM_pos
      let eps : ℝ := (16 * i : ℝ) / (M : ℝ)
      have heps0 : 0 ≤ eps := by positivity
      have heps1 : eps ≤ 1 := by
        dsimp only [eps]
        rw [div_le_one hM_pos]
        have : 16 * i ≤ M := by omega
        exact_mod_cast this
      have hMB : SimpleGraph.walkLength w p ≤ (M : ℝ) * B := by
        dsimp only [B, D]; rw [mul_div_cancel₀ _ hM_pos.ne']
      have hIH_B : ∀ x y : V, graphDist G w x y ≤ ENNReal.ofReal B →
          hopDist G' w' (hpBeta M i) x y ≤ ENNReal.ofReal (1 + eps) * graphDist G w x y ∨
          ∃ z ∈ hpLevelSet ℓ (i + 1),
            hopDist G' w' (hpBeta M i) x z ≤ ENNReal.ofReal (4 * B) := by
        intro x y hxy
        rcases hih x y (lt_of_le_of_lt hxy ENNReal.ofReal_lt_top) with h1 | ⟨z, hz, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨z, hz, h2.trans ?_⟩
          calc ENNReal.ofReal 4 * graphDist G w x y
              ≤ ENNReal.ofReal 4 * ENNReal.ofReal B := mul_le_mul_right hxy _
            _ = ENNReal.ofReal (4 * B) := (ENNReal.ofReal_mul (by norm_num)).symm
      rcases walk_decompose_or_portal hw ℓ M i heps0 hB_pos hIH_B M p hMB with hcov |
          ⟨h₁, h₂, x₁, x₂, L₁, Lmid, L₂, hhs, hL1, hLm, hL2, hsumL, hdL1, hdmid,
            hx1, hx2, ⟨z₁, hz₁_mem, hz₁_le⟩, ⟨z₂, hz₂_mem, hz₂_le⟩⟩
      · left
        have hstep : M * (hpBeta M i + 1) ≤ hpBeta M (i + 1) := by dsimp only [hpBeta]; omega
        have heps_le : 1 + eps ≤ 1 + (16 * (i + 1 : ℕ) : ℝ) / (M : ℝ) := by
          dsimp only [eps]; push_cast
          have h1 : (16 * (i : ℝ)) / (M : ℝ) ≤ (16 * ((i : ℝ) + 1)) / (M : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hM_pos.le
          linarith
        calc hopDist G' w' (hpBeta M (i + 1)) u v
            ≤ hopDist G' w' (M * (hpBeta M i + 1)) u v := hopDist_anti_hops hstep u v
          _ ≤ ENNReal.ofReal (1 + eps) * ENNReal.ofReal D := hcov
          _ ≤ ENNReal.ofReal (1 + (16 * (i + 1 : ℕ) : ℝ) / (M : ℝ)) * ENNReal.ofReal D :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal heps_le) _
          _ = ENNReal.ofReal (1 + (16 * (i + 1 : ℕ) : ℝ) / (M : ℝ)) * graphDist G w u v := by
              rw [hpeq]
      · have hdz1_x1 : graphDist G w z₁ x₁ ≤ ENNReal.ofReal (4 * B) :=
          (graphDist_le_hp_union hw ℓ (hpBeta M i) z₁ x₁).trans
            (hopDist_comm G' w' (hpBeta M i) z₁ x₁ ▸ hz₁_le)
        have hdx2_z2 : graphDist G w x₂ z₂ ≤ ENNReal.ofReal (4 * B) :=
          (graphDist_le_hp_union hw ℓ (hpBeta M i) x₂ z₂).trans hz₂_le
        have hdz1_z2 : graphDist G w z₁ z₂ ≤ ENNReal.ofReal (Lmid + 8 * B) := by
          calc graphDist G w z₁ z₂
              ≤ graphDist G w z₁ x₁ + graphDist G w x₁ z₂ := graphDist_triangle hw0 z₁ x₁ z₂
            _ ≤ graphDist G w z₁ x₁ + (graphDist G w x₁ x₂ + graphDist G w x₂ z₂) :=
                add_le_add le_rfl (graphDist_triangle hw0 x₁ x₂ z₂)
            _ ≤ ENNReal.ofReal (4 * B) + (ENNReal.ofReal Lmid + ENNReal.ofReal (4 * B)) :=
                add_le_add hdz1_x1 (add_le_add hdmid hdx2_z2)
            _ = ENNReal.ofReal (Lmid + 8 * B) := by
                rw [← ENNReal.ofReal_add hLm (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
        have hdz1_z2_fin : graphDist G w z₁ z₂ < ⊤ :=
          lt_of_le_of_lt hdz1_z2 ENNReal.ofReal_lt_top
        by_cases hlt_next : graphDist G w z₁ z₂ < hpDistNext G w ℓ (i + 1) z₁
        · left
          have hbz2 : z₂ ∈ hpBunch G w ℓ (i + 1) z₁ := by
            unfold hpBunch; exact Finset.mem_filter.mpr ⟨hz₂_mem, hlt_next⟩
          have h1hop : hopDist G' w' 1 z₁ z₂ ≤ ENNReal.ofReal (Lmid + 8 * B) :=
            (hp_one_hop_of_dir (Nat.lt_succ_of_le hiL) hdz1_z2_fin hz₁_mem
              (Or.inl hbz2)).trans hdz1_z2
          have hhop_tot : h₁ + hpBeta M i + 1 + hpBeta M i + h₂ ≤ hpBeta M (i + 1) := by
            dsimp only [hpBeta]; omega
          calc hopDist G' w' (hpBeta M (i + 1)) u v
              ≤ hopDist G' w' (h₁ + (hpBeta M i + (1 + (hpBeta M i + h₂)))) u v :=
                hopDist_anti_hops (by omega) u v
            _ ≤ hopDist G' w' h₁ u x₁ +
                (hopDist G' w' (hpBeta M i) x₁ z₁ +
                  (hopDist G' w' 1 z₁ z₂ +
                    (hopDist G' w' (hpBeta M i) z₂ x₂ + hopDist G' w' h₂ x₂ v))) :=
                (hopDist_triangle_add hw'0 _ _ u x₁ v).trans
                  (add_le_add le_rfl ((hopDist_triangle_add hw'0 _ _ x₁ z₁ v).trans
                    (add_le_add le_rfl ((hopDist_triangle_add hw'0 _ _ z₁ z₂ v).trans
                      (add_le_add le_rfl (hopDist_triangle_add hw'0 _ _ z₂ x₂ v))))))
            _ ≤ ENNReal.ofReal (1 + eps) * ENNReal.ofReal L₁ +
                (ENNReal.ofReal (4 * B) +
                  (ENNReal.ofReal (Lmid + 8 * B) +
                    (ENNReal.ofReal (4 * B) + ENNReal.ofReal (1 + eps) * ENNReal.ofReal L₂))) :=
                add_le_add hx1 (add_le_add hz₁_le (add_le_add h1hop
                  (add_le_add (hopDist_comm G' w' (hpBeta M i) z₂ x₂ ▸ hz₂_le) hx2)))
            _ = ENNReal.ofReal ((1 + eps) * L₁ + 4 * B + (Lmid + 8 * B) + 4 * B +
                  (1 + eps) * L₂) := by
                rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
                  ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
            _ ≤ ENNReal.ofReal ((1 + (16 * (i + 1 : ℕ) : ℝ) / (M : ℝ)) * D) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hBD : 16 * B = (16 / (M : ℝ)) * D := by dsimp only [B]; ring
                have hsumD : L₁ + Lmid + L₂ = D := hsumL
                have hstep_alg : (1 + (16 * (i + 1 : ℕ) : ℝ) / (M : ℝ)) * D =
                    (1 + eps) * D + 16 * B := by
                  dsimp only [eps]; rw [hBD]; push_cast; field_simp; ring
                nlinarith
            _ = ENNReal.ofReal (1 + (16 * (i + 1 : ℕ) : ℝ) / (M : ℝ)) * graphDist G w u v := by
                rw [ENNReal.ofReal_mul (by positivity), hpeq]
        · right
          have hle_next : hpDistNext G w ℓ (i + 1) z₁ ≤ graphDist G w z₁ z₂ :=
            le_of_not_gt hlt_next
          obtain ⟨zStar, hzS_piv, hzS_mem, hzS_eq⟩ :=
            hpPivot_some_of_lt_top G w ℓ (i + 1) z₁ (lt_of_le_of_lt hle_next hdz1_z2_fin)
          have h1hop : hopDist G' w' 1 z₁ zStar ≤ ENNReal.ofReal (Lmid + 8 * B) := by
            refine (hp_one_hop_of_dir (Nat.lt_succ_of_le hiL)
              (hzS_eq.symm ▸ lt_of_le_of_lt hle_next hdz1_z2_fin) hz₁_mem
              (Or.inr hzS_piv)).trans ?_
            rw [hzS_eq]
            exact hle_next.trans hdz1_z2
          refine ⟨zStar, hzS_mem, ?_⟩
          have hhop_tot : h₁ + (hpBeta M i + 1) ≤ hpBeta M (i + 1) := by
            dsimp only [hpBeta]; omega
          calc hopDist G' w' (hpBeta M (i + 1)) u zStar
              ≤ hopDist G' w' (h₁ + (hpBeta M i + 1)) u zStar := hopDist_anti_hops hhop_tot _ _
            _ ≤ hopDist G' w' h₁ u x₁ +
                (hopDist G' w' (hpBeta M i) x₁ z₁ + hopDist G' w' 1 z₁ zStar) :=
                (hopDist_triangle_add hw'0 _ _ u x₁ zStar).trans
                  (add_le_add le_rfl (hopDist_triangle_add hw'0 _ _ x₁ z₁ zStar))
            _ ≤ ENNReal.ofReal (1 + eps) * ENNReal.ofReal L₁ +
                (ENNReal.ofReal (4 * B) + ENNReal.ofReal (Lmid + 8 * B)) :=
                add_le_add hx1 (add_le_add hz₁_le h1hop)
            _ = ENNReal.ofReal ((1 + eps) * L₁ + 4 * B + (Lmid + 8 * B)) := by
                rw [← ENNReal.ofReal_mul (by linarith),
                  ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
            _ ≤ ENNReal.ofReal (4 * D) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have h12B : 12 * B ≤ D := by
                  dsimp only [B]
                  have : 12 * (D / (M : ℝ)) = (12 / (M : ℝ)) * D := by ring
                  rw [this]
                  have h12M : (12 : ℝ) / (M : ℝ) ≤ 1 := by rw [div_le_one hM_pos]; linarith
                  nlinarith
                have hL1Lmid : L₁ + Lmid ≤ D := by linarith
                nlinarith
            _ = ENNReal.ofReal 4 * graphDist G w u v := by
                rw [ENNReal.ofReal_mul (by norm_num), hpeq]

/-- Every level assignment `ℓ : V → Fin (L + 1)` deterministically yields a valid
`(hpHopBound k ε, ε)`-hopset for `(G, w)` (regardless of edge count). -/
theorem hpGraph_isHopset {V : Type u} [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ℓ : V → Fin (hpLevels k + 1)) :
    IsHopset G w (hpGraph G w ℓ) (hpWeight G w) (hpHopBound k ε) ε := by
  let L := hpLevels k
  let M := hpSegments k ε
  have hL1 : 1 ≤ L := one_le_hpLevels hk
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil : 16 * (L : ℝ) / ε ≤ (M : ℝ) := Nat.le_ceil _
  have hML_real : 16 * (L : ℝ) ≤ (M : ℝ) := by
    have : 16 * (L : ℝ) ≤ 16 * (L : ℝ) / ε := by
      rw [le_div_iff₀ hε0]; nlinarith
    linarith
  have hML : 16 * L ≤ M := by exact_mod_cast hML_real
  have hM16 : 16 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h16L_eps : (16 * (L : ℝ)) / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ hM_pos]
    have := (div_le_iff₀ hε0).mp hceil
    linarith
  refine ⟨fun u v hadj ↦ hpWeight_pos hw hadj, fun u v ↦ ⟨graphDist_le_hp_union hw ℓ _ u v, ?_⟩⟩
  by_cases hfin : graphDist G w u v < ⊤
  · rcases hp_level_stretch hw hM16 hML ℓ L le_rfl u v hfin with hcov | ⟨z, hz, _⟩
    · calc hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w))
            (hpHopBound k ε) u v
          ≤ hopDist (G ⊔ hpGraph G w ℓ) (unionWeight G (hpGraph G w ℓ) w (hpWeight G w))
              (hpBeta M L) u v := hopDist_anti_hops (hpBeta_le_pow M L) u v
        _ ≤ ENNReal.ofReal (1 + (16 * (L : ℝ)) / (M : ℝ)) * graphDist G w u v := hcov
        _ ≤ ENNReal.ofReal (1 + ε) * graphDist G w u v :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
    · rw [hpLevelSet_top] at hz
      exact (Finset.notMem_empty z hz).elim
  · have htop : graphDist G w u v = ⊤ := top_unique (le_of_not_gt hfin)
    rw [htop]
    have h1p : ENNReal.ofReal (1 + ε) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    rw [ENNReal.mul_top h1p]
    exact le_top

/-! ### First-Moment Existence of a Sparse Level Assignment (`edgeCount ≤ 7 * s^{1 + 1 / k}`) -/

private noncomputable def hpProb (s L i : ℕ) : ℝ :=
  if i ≤ L then
    (2 : ℝ)⁻¹ ^ i * (s : ℝ) ^ (-((2 ^ i - 1 : ℕ) : ℝ) / ((2 ^ (L + 1) - 1 : ℕ) : ℝ))
  else 0

private theorem hpProb_zero (s L : ℕ) : hpProb s L 0 = 1 := by
  unfold hpProb
  simp only [Nat.zero_le, ↓reduceIte, pow_zero, Nat.sub_self, Nat.cast_zero, neg_zero, zero_div,
    Real.rpow_zero, mul_one]

private theorem hpProb_pos {s L i : ℕ} (hs : 1 ≤ s) (hi : i ≤ L) : 0 < hpProb s L i := by
  unfold hpProb
  simp only [hi, ↓reduceIte]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  positivity

private theorem hpProb_succ_le {s L i : ℕ} (hs : 1 ≤ s) : hpProb s L (i + 1) ≤ hpProb s L i := by
  by_cases hi1 : i + 1 ≤ L
  · have hi : i ≤ L := by omega
    unfold hpProb
    simp only [hi1, hi, ↓reduceIte]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hpow2 : (2 : ℝ)⁻¹ ^ (i + 1) ≤ (2 : ℝ)⁻¹ ^ i := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) i]
    have hexp_le : -((2 ^ (i + 1) - 1 : ℕ) : ℝ) / ((2 ^ (L + 1) - 1 : ℕ) : ℝ) ≤
        -((2 ^ i - 1 : ℕ) : ℝ) / ((2 ^ (L + 1) - 1 : ℕ) : ℝ) := by
      have hden : (0 : ℝ) < ((2 ^ (L + 1) - 1 : ℕ) : ℝ) := by
        have h2 : 2 ≤ 2 ^ (L + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.cast_pos.mpr (by omega)
      refine div_le_div_of_nonneg_right ?_ hden.le
      have hle_nat : 2 ^ i - 1 ≤ 2 ^ (i + 1) - 1 :=
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
      have hle_real : ((2 ^ i - 1 : ℕ) : ℝ) ≤ ((2 ^ (i + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    have hrpow : (s : ℝ) ^ (-((2 ^ (i + 1) - 1 : ℕ) : ℝ) / ((2 ^ (L + 1) - 1 : ℕ) : ℝ)) ≤
        (s : ℝ) ^ (-((2 ^ i - 1 : ℕ) : ℝ) / ((2 ^ (L + 1) - 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hs1 hexp_le
    exact mul_le_mul hpow2 hrpow (by positivity) (by positivity)
  · unfold hpProb
    simp only [hi1, ↓reduceIte]
    by_cases hi : i ≤ L
    · simp only [hi, ↓reduceIte]
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
      positivity
    · simp only [hi, ↓reduceIte, le_rfl]

private noncomputable def hpLevelWeight (s L : ℕ) (i : Fin (L + 1)) : ℝ :=
  hpProb s L i.val - hpProb s L (i.val + 1)

private theorem hpLevelWeight_nonneg {s L : ℕ} (hs : 1 ≤ s) (i : Fin (L + 1)) :
    0 ≤ hpLevelWeight s L i :=
  sub_nonneg.mpr (hpProb_succ_le hs)

private theorem sum_hpLevelWeight_ge {s L : ℕ} (j : ℕ) (hj : j ≤ L + 1) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ j ≤ i.val), hpLevelWeight s L i =
      hpProb s L j := by
  have htel : ∀ m ≤ L + 1,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ m ≤ i.val), hpLevelWeight s L i =
        hpProb s L m := by
    intro m hm
    obtain ⟨d, hd⟩ : ∃ d, m + d = L + 1 := ⟨L + 1 - m, by omega⟩
    induction d generalizing m with
    | zero =>
      have hm_eq : m = L + 1 := by omega
      subst hm_eq
      have hemp : Finset.univ.filter (fun i : Fin (L + 1) ↦ L + 1 ≤ i.val) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]; exact i.isLt
      rw [hemp, Finset.sum_empty]
      unfold hpProb; simp
    | succ d ih =>
      have hm_lt : m < L + 1 := by omega
      let fm : Fin (L + 1) := ⟨m, hm_lt⟩
      have hsplit : Finset.univ.filter (fun i : Fin (L + 1) ↦ m ≤ i.val) =
          insert fm (Finset.univ.filter (fun i : Fin (L + 1) ↦ m + 1 ≤ i.val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          fm]
        omega
      have hnotmem : fm ∉ Finset.univ.filter (fun i : Fin (L + 1) ↦ m + 1 ≤ i.val) := by
        simp [fm]
      rw [hsplit, Finset.sum_insert hnotmem, ih (m + 1) (by omega) (by omega)]
      dsimp only [hpLevelWeight, fm]; ring
  exact htel j hj

private theorem sum_hpLevelWeight_univ (s L : ℕ) :
    ∑ i : Fin (L + 1), hpLevelWeight s L i = 1 := by
  have h := sum_hpLevelWeight_ge (s := s) (L := L) 0 (Nat.zero_le _)
  have huniv : Finset.univ.filter (fun i : Fin (L + 1) ↦ 0 ≤ i.val) = Finset.univ := by
    ext i; simp
  rw [huniv, hpProb_zero] at h
  exact h

private theorem sum_hpLevelWeight_le {s L : ℕ} (j : ℕ) (hj : j ≤ L) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ i.val ≤ j), hpLevelWeight s L i =
      1 - hpProb s L (j + 1) := by
  have hpart : ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ i.val ≤ j), hpLevelWeight s L i +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ j + 1 ≤ i.val), hpLevelWeight s L i =
      ∑ i : Fin (L + 1), hpLevelWeight s L i := by
    rw [← Finset.sum_union]
    · congr 1; ext i; simp; omega
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  rw [sum_hpLevelWeight_ge (j + 1) (by omega), sum_hpLevelWeight_univ] at hpart
  linarith

private theorem sum_prod_marginal {V : Type u} [Fintype V] [DecidableEq V] {L : ℕ}
    (wL : Fin (L + 1) → ℝ) (hw1 : ∑ i : Fin (L + 1), wL i = 1)
    (S : Finset V) (P : V → Fin (L + 1) → Prop) [∀ v i, Decidable (P v i)] :
    ∑ ℓ : V → Fin (L + 1),
      (∏ v : V, wL (ℓ v)) * (if ∀ v ∈ S, P v (ℓ v) then (1 : ℝ) else 0) =
      ∏ v ∈ S, ∑ i ∈ Finset.univ.filter (fun i ↦ P v i), wL i := by
  let F : V → Fin (L + 1) → ℝ := fun v i ↦ if v ∈ S ∧ ¬ P v i then 0 else wL i
  have hrew : ∀ ℓ : V → Fin (L + 1),
      (∏ v : V, wL (ℓ v)) * (if ∀ v ∈ S, P v (ℓ v) then (1 : ℝ) else 0) =
      ∏ v : V, F v (ℓ v) := by
    intro ℓ
    split_ifs with hP
    · rw [mul_one]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ S <;> simp [F, hv, hP]
    · rw [mul_zero]
      push Not at hP
      rcases hP with ⟨v₀, hv₀S, hv₀P⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [F, hv₀S, hv₀P])
  simp_rw [hrew]
  rw [(Fintype.prod_sum F).symm, ← Finset.prod_mul_prod_compl S]
  have hcompl : ∏ v ∈ Sᶜ, ∑ i : Fin (L + 1), F v i = 1 := by
    refine Finset.prod_eq_one fun v hv ↦ ?_
    have hvS : v ∉ S := Finset.mem_compl.mp hv
    simp only [F, hvS, false_and, ↓reduceIte]
    exact hw1
  rw [hcompl, mul_one]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpi : P v i <;> simp [F, hv, hpi]

private theorem geom_sum_le_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (N : ℕ) :
    ∑ r ∈ Finset.range N, (1 - p) ^ r ≤ 1 / p := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hmul : p * ∑ r ∈ Finset.range N, (1 - p) ^ r = 1 - (1 - p) ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀' hp0, hmul]
  linarith [pow_nonneg hq0 N]

private theorem hp_algebra_level {s L i : ℕ} (hs : 1 ≤ s) (hi : i < L) :
    (s : ℝ) * (hpProb s L i) ^ 2 / hpProb s L (i + 1) =
      2 * (2 : ℝ)⁻¹ ^ i * (s : ℝ) ^ (1 + 1 / ((2 ^ (L + 1) - 1 : ℕ) : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  let δ : ℝ := 1 / ((2 ^ (L + 1) - 1 : ℕ) : ℝ)
  have hPi : hpProb s L i = (2 : ℝ)⁻¹ ^ i * (s : ℝ) ^ (-((2 ^ i - 1 : ℕ) : ℝ) * δ) := by
    unfold hpProb; simp only [hi.le, ↓reduceIte]; congr 2; dsimp only [δ]; ring
  have hPi1 : hpProb s L (i + 1) =
      (2 : ℝ)⁻¹ ^ (i + 1) * (s : ℝ) ^ (-((2 ^ (i + 1) - 1 : ℕ) : ℝ) * δ) := by
    unfold hpProb; simp only [Nat.succ_le_of_lt hi, ↓reduceIte]; congr 2; dsimp only [δ]; ring
  rw [hPi, hPi1, mul_pow]
  have hrpow_sq : ((s : ℝ) ^ (-((2 ^ i - 1 : ℕ) : ℝ) * δ)) ^ 2 =
      (s : ℝ) ^ (2 * (-((2 ^ i - 1 : ℕ) : ℝ) * δ)) := by
    rw [sq, ← Real.rpow_add hs_pos]; congr 1; ring
  have hpow_nat : ((2 ^ (i + 1) - 1 : ℕ) : ℝ) - 2 * ((2 ^ i - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow, pow_succ]; push_cast; ring
  have hexp : 1 + 2 * (-((2 ^ i - 1 : ℕ) : ℝ) * δ) - (-((2 ^ (i + 1) - 1 : ℕ) : ℝ) * δ) =
      1 + δ := by
    have : 2 * (-((2 ^ i - 1 : ℕ) : ℝ) * δ) - (-((2 ^ (i + 1) - 1 : ℕ) : ℝ) * δ) =
        (((2 ^ (i + 1) - 1 : ℕ) : ℝ) - 2 * ((2 ^ i - 1 : ℕ) : ℝ)) * δ := by ring
    rw [add_sub_assoc, this, hpow_nat, one_mul]
  rw [hrpow_sq]
  have h2pow : ((2 : ℝ)⁻¹ ^ i) ^ 2 / (2 : ℝ)⁻¹ ^ (i + 1) = 2 * (2 : ℝ)⁻¹ ^ i := by
    rw [sq, pow_succ]; field_simp
  have hspow : (s : ℝ) * (s : ℝ) ^ (2 * (-((2 ^ i - 1 : ℕ) : ℝ) * δ)) /
      (s : ℝ) ^ (-((2 ^ (i + 1) - 1 : ℕ) : ℝ) * δ) = (s : ℝ) ^ (1 + δ) := by
    conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (s : ℝ)]
    rw [← Real.rpow_add hs_pos, ← Real.rpow_sub hs_pos, hexp]
  calc (s : ℝ) * (((2 : ℝ)⁻¹ ^ i) ^ 2 * (s : ℝ) ^ (2 * (-((2 ^ i - 1 : ℕ) : ℝ) * δ))) /
        ((2 : ℝ)⁻¹ ^ (i + 1) * (s : ℝ) ^ (-((2 ^ (i + 1) - 1 : ℕ) : ℝ) * δ))
      = (((2 : ℝ)⁻¹ ^ i) ^ 2 / (2 : ℝ)⁻¹ ^ (i + 1)) *
        ((s : ℝ) * (s : ℝ) ^ (2 * (-((2 ^ i - 1 : ℕ) : ℝ) * δ)) /
          (s : ℝ) ^ (-((2 ^ (i + 1) - 1 : ℕ) : ℝ) * δ)) := by ring
    _ = 2 * (2 : ℝ)⁻¹ ^ i * (s : ℝ) ^ (1 + δ) := by rw [h2pow, hspow]

private theorem hp_algebra_top {s L : ℕ} (hs : 1 ≤ s) :
    (s : ℝ) ^ 2 * (hpProb s L L) ^ 2 ≤
      (s : ℝ) ^ (1 + 1 / ((2 ^ (L + 1) - 1 : ℕ) : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hden_pos : (0 : ℝ) < ((2 ^ (L + 1) - 1 : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ (L + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.cast_pos.mpr (by omega)
  let δ : ℝ := 1 / ((2 ^ (L + 1) - 1 : ℕ) : ℝ)
  have hPL : hpProb s L L = (2 : ℝ)⁻¹ ^ L * (s : ℝ) ^ (-((2 ^ L - 1 : ℕ) : ℝ) * δ) := by
    unfold hpProb; simp only [le_rfl, ↓reduceIte]; congr 2; dsimp only [δ]; ring
  rw [hPL, mul_pow]
  have h2L : ((2 : ℝ)⁻¹ ^ L) ^ 2 ≤ 1 := by
    have h1 : (2 : ℝ)⁻¹ ^ L ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) L]
  have hrpow : (s : ℝ) ^ 2 * ((s : ℝ) ^ (-((2 ^ L - 1 : ℕ) : ℝ) * δ)) ^ 2 =
      (s : ℝ) ^ (1 + δ) := by
    have hs2 : (s : ℝ) ^ 2 = (s : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have hsq : ((s : ℝ) ^ (-((2 ^ L - 1 : ℕ) : ℝ) * δ)) ^ 2 =
        (s : ℝ) ^ (2 * (-((2 ^ L - 1 : ℕ) : ℝ) * δ)) := by
      rw [sq, ← Real.rpow_add hs_pos]; congr 1; ring
    rw [hs2, hsq, ← Real.rpow_add hs_pos]
    congr 1
    have hnum : 2 * ((2 ^ L - 1 : ℕ) : ℝ) = ((2 ^ (L + 1) - 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow,
        pow_succ]; push_cast; ring
    have hmul : ((2 ^ (L + 1) - 1 : ℕ) : ℝ) * δ = 1 := by dsimp only [δ]; field_simp
    calc 2 + 2 * (-((2 ^ L - 1 : ℕ) : ℝ) * δ)
        = 2 - (2 * ((2 ^ L - 1 : ℕ) : ℝ)) * δ := by ring
      _ = 2 - (((2 ^ (L + 1) - 1 : ℕ) : ℝ) - 1) * δ := by rw [hnum]
      _ = 2 - (((2 ^ (L + 1) - 1 : ℕ) : ℝ) * δ - δ) := by ring
      _ = 1 + δ := by rw [hmul]; ring
  calc (s : ℝ) ^ 2 * (((2 : ℝ)⁻¹ ^ L) ^ 2 * ((s : ℝ) ^ (-((2 ^ L - 1 : ℕ) : ℝ) * δ)) ^ 2)
      = ((2 : ℝ)⁻¹ ^ L) ^ 2 * ((s : ℝ) ^ 2 * ((s : ℝ) ^ (-((2 ^ L - 1 : ℕ) : ℝ) * δ)) ^ 2) := by
        ring
    _ = ((2 : ℝ)⁻¹ ^ L) ^ 2 * (s : ℝ) ^ (1 + δ) := by rw [hrpow]
    _ ≤ 1 * (s : ℝ) ^ (1 + δ) := mul_le_mul_of_nonneg_right h2L (by positivity)
    _ = (s : ℝ) ^ (1 + δ) := one_mul _

private noncomputable def hpRank {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : V ↦ distLt d x v).card

private theorem hpRank_lt_of_distLt {V : Type u} [Fintype V] {d : V → ℝ≥0∞} {x y : V}
    (h : distLt d x y) : hpRank d x < hpRank d y := by
  classical
  unfold hpRank
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, distLt_trans (Finset.mem_filter.mp hz).2 h⟩
  · have hmem : x ∈ Finset.univ.filter fun z : V ↦ distLt d z y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
    rw [← heq] at hmem
    exact distLt_irrefl d x (Finset.mem_filter.mp hmem).2

private theorem hpRank_injective {V : Type u} [Fintype V] (d : V → ℝ≥0∞) :
    Function.Injective (hpRank d) := by
  intro x y h
  rcases distLt_trichotomous d x y with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (hpRank_lt_of_distLt hlt))
  · rfl
  · exact absurd h (ne_of_gt (hpRank_lt_of_distLt hgt))

private theorem hpRank_lt_card {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (v : V) :
    hpRank d v < Fintype.card V := by
  classical
  unfold hpRank
  have hsub : (Finset.univ.filter fun x : V ↦ distLt d x v) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩
    have hv : v ∈ Finset.univ.filter fun x : V ↦ distLt d x v := h.symm ▸ Finset.mem_univ v
    exact distLt_irrefl d v (Finset.mem_filter.mp hv).2
  simpa only [Finset.card_univ] using Finset.card_lt_card hsub

/-- **Existence of Centralized Sparse Hopsets (Thorup–Zwick / Huang–Pettie, `main.tex:258, 279`)**:
On any finite undirected graph `G` with `s = |V|` vertices, strictly positive edge weights `w`,
integer parameter `k ≥ 2`, and `0 < ε ≤ 1`, there exists a `(hpHopBound k ε, ε)`-hopset `(H, wH)`
with at most `7 * s^{1 + 1 / k}` edges. -/
theorem huang_pettie_hopset_exists {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (H : SimpleGraph V) (wH : Sym2 V → ℝ),
      IsHopset G w H wH (hpHopBound k ε) ε ∧
      (edgeCount H : ℝ) ≤ 7 * (Fintype.card V : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  classical
  let s := Fintype.card V
  let L := hpLevels k
  by_cases hs0 : s = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hs0
    refine ⟨⊥, fun _ ↦ 1, ⟨fun _ _ h ↦ h.elim, fun u ↦ (IsEmpty.false u).elim⟩, ?_⟩
    rw [edgeCount_eq]
    have hemp : (⊥ : SimpleGraph V).edgeSet = ∅ := SimpleGraph.edgeSet_bot
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    positivity
  · have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hL1 : 1 ≤ L := one_le_hpLevels hk
    let wL : Fin (L + 1) → ℝ := hpLevelWeight s L
    have hwL_nonneg : ∀ i, 0 ≤ wL i := hpLevelWeight_nonneg hs
    have hwL_sum : ∑ i : Fin (L + 1), wL i = 1 := sum_hpLevelWeight_univ s L
    let W : (V → Fin (L + 1)) → ℝ := fun ℓ ↦ ∏ v : V, wL (ℓ v)
    have hW_nonneg : ∀ ℓ, 0 ≤ W ℓ := fun ℓ ↦ Finset.prod_nonneg fun v _ ↦ hwL_nonneg (ℓ v)
    have hW_sum : ∑ ℓ : V → Fin (L + 1), W ℓ = 1 := by
      dsimp only [W]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ ↦ hwL_sum
    let bunchInd : ℕ → V → V → (V → Fin (L + 1)) → ℝ := fun i u v ℓ ↦
      if u ≠ v ∧ u ∈ hpLevelSet ℓ i ∧ v ∈ hpBunch G w ℓ i u then 1 else 0
    let pivInd : ℕ → V → (V → Fin (L + 1)) → ℝ := fun i u ℓ ↦
      if u ∈ hpLevelSet ℓ i then 1 else 0
    let topInd : V → V → (V → Fin (L + 1)) → ℝ := fun u v ℓ ↦
      if u ≠ v ∧ u ∈ hpLevelSet ℓ L ∧ v ∈ hpLevelSet ℓ L then 1 else 0
    have hedge_le : ∀ ℓ : V → Fin (L + 1),
        (edgeCount (hpGraph G w ℓ) : ℝ) ≤
          (∑ i ∈ Finset.range L, ∑ u : V, ∑ v : V, bunchInd i u v ℓ) +
          (∑ i ∈ Finset.range L, ∑ u : V, pivInd i u ℓ) +
          (∑ u : V, ∑ v : V, topInd u v ℓ) := by
      intro ℓ
      let S1 : Finset (Sym2 V) := (Finset.range L).biUnion fun i ↦
        Finset.univ.biUnion fun u : V ↦
          (Finset.univ.filter fun v : V ↦ u ≠ v ∧ u ∈ hpLevelSet ℓ i ∧
            v ∈ hpBunch G w ℓ i u).image fun v ↦ s(u, v)
      let S2 : Finset (Sym2 V) := (Finset.range L).biUnion fun i ↦
        (Finset.univ.filter fun u : V ↦ u ∈ hpLevelSet ℓ i ∧ (hpPivot G w ℓ i u).isSome).image
          fun u ↦ s(u, (hpPivot G w ℓ i u).getD u)
      let S3 : Finset (Sym2 V) := Finset.univ.biUnion fun u : V ↦
        (Finset.univ.filter fun v : V ↦ u ≠ v ∧ u ∈ hpLevelSet ℓ L ∧
          v ∈ hpLevelSet ℓ L).image fun v ↦ s(u, v)
      have hdir_mem : ∀ {i : ℕ} {a b : V}, i < L + 1 → hpDirEdge G w ℓ i a b →
          s(a, b) ∈ S1 ∪ S2 ∪ S3 := by
        rintro i a b hi ⟨hne, _, hu, hbv | hpiv⟩
        · by_cases hiL : i < L
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_range.mpr hiL, Finset.mem_biUnion.mpr
                ⟨a, Finset.mem_univ a, Finset.mem_image.mpr
                  ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne, hu, hbv⟩, rfl⟩⟩⟩))
          · have hiEq : i = L := by omega
            subst hiEq
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨a, Finset.mem_univ a, Finset.mem_image.mpr
                ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne, hu,
                  (Finset.mem_filter.mp hbv).1⟩,
                  rfl⟩⟩)
        · have hiL : i < L := by
            by_contra hge
            have hiEq : i = L := by omega
            subst hiEq
            unfold hpPivot at hpiv
            split_ifs at hpiv with h'
            rcases h' with ⟨v, hv, _, _⟩
            rw [hpLevelSet_top] at hv; exact Finset.notMem_empty v hv
          refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_range.mpr hiL, Finset.mem_image.mpr
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hu, by simp [hpiv]⟩, by simp [hpiv]⟩⟩))
      have hsub : (hpGraph G w ℓ).edgeFinset ⊆ S1 ∪ S2 ∪ S3 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset] at he
          rcases he with ⟨i, hi, hdir | hdir⟩
          · exact hdir_mem hi hdir
          · rw [Sym2.eq_swap]; exact hdir_mem hi hdir
      have hcard_le : edgeCount (hpGraph G w ℓ) ≤ S1.card + S2.card + S3.card := by
        have heq : ((hpGraph G w ℓ).edgeFinset : Set (Sym2 V)) = (hpGraph G w ℓ).edgeSet := by
          ext e; simp
        rw [edgeCount_eq, ← heq, Set.ncard_coe_finset]
        calc (hpGraph G w ℓ).edgeFinset.card
            ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
          _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
          _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      have hS1 : (S1.card : ℝ) ≤ ∑ i ∈ Finset.range L, ∑ u : V, ∑ v : V, bunchInd i u v ℓ := by
        have hnat : S1.card ≤ ∑ i ∈ Finset.range L, ∑ u : V,
            (Finset.univ.filter fun v : V ↦ u ≠ v ∧ u ∈ hpLevelSet ℓ i ∧
              v ∈ hpBunch G w ℓ i u).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ ↦ Finset.card_image_le))
        calc (S1.card : ℝ) ≤ ((∑ i ∈ Finset.range L, ∑ u : V,
              (Finset.univ.filter fun v : V ↦ u ≠ v ∧ u ∈ hpLevelSet ℓ i ∧
                v ∈ hpBunch G w ℓ i u).card : ℕ) : ℝ) := by exact_mod_cast hnat
          _ = ∑ i ∈ Finset.range L, ∑ u : V, ∑ v : V, bunchInd i u v ℓ := by
              push_cast
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases h : u ≠ v ∧ u ∈ hpLevelSet ℓ i ∧ v ∈ hpBunch G w ℓ i u <;>
                simp [bunchInd, h]
      have hS2 : (S2.card : ℝ) ≤ ∑ i ∈ Finset.range L, ∑ u : V, pivInd i u ℓ := by
        have hnat : S2.card ≤ ∑ i ∈ Finset.range L,
            (Finset.univ.filter fun u : V ↦ u ∈ hpLevelSet ℓ i).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦
            Finset.card_image_le.trans (Finset.card_le_card fun u hu ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩))
        calc (S2.card : ℝ) ≤ ((∑ i ∈ Finset.range L,
              (Finset.univ.filter fun u : V ↦ u ∈ hpLevelSet ℓ i).card : ℕ) : ℝ) := by
                exact_mod_cast hnat
          _ = ∑ i ∈ Finset.range L, ∑ u : V, pivInd i u ℓ := by
              push_cast
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases h : u ∈ hpLevelSet ℓ i <;> simp [pivInd, h]
      have hS3 : (S3.card : ℝ) ≤ ∑ u : V, ∑ v : V, topInd u v ℓ := by
        have hnat : S3.card ≤ ∑ u : V,
            (Finset.univ.filter fun v : V ↦ u ≠ v ∧ u ∈ hpLevelSet ℓ L ∧
              v ∈ hpLevelSet ℓ L).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ ↦ Finset.card_image_le)
        calc (S3.card : ℝ) ≤ ((∑ u : V,
              (Finset.univ.filter fun v : V ↦ u ≠ v ∧ u ∈ hpLevelSet ℓ L ∧
                v ∈ hpLevelSet ℓ L).card : ℕ) : ℝ) := by exact_mod_cast hnat
          _ = ∑ u : V, ∑ v : V, topInd u v ℓ := by
              push_cast
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases h : u ≠ v ∧ u ∈ hpLevelSet ℓ L ∧ v ∈ hpLevelSet ℓ L <;>
                simp [topInd, h]
      have hcard_real : (edgeCount (hpGraph G w ℓ) : ℝ) ≤
          (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by exact_mod_cast hcard_le
      linarith
    -- Now bound the expectation of each of the 3 terms under `W`:
    -- Term 1: bunch edges at level `i < L`
    have hE_bunch : ∀ i ∈ Finset.range L,
        ∑ ℓ : V → Fin (L + 1), W ℓ * (∑ u : V, ∑ v : V, bunchInd i u v ℓ) ≤
          (s : ℝ) * (hpProb s L i) ^ 2 / hpProb s L (i + 1) := by
      intro i hi_mem
      have hi : i < L := Finset.mem_range.mp hi_mem
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hper_u : ∀ u : V,
          ∑ ℓ : V → Fin (L + 1), ∑ v : V, W ℓ * bunchInd i u v ℓ ≤
            (hpProb s L i) ^ 2 / hpProb s L (i + 1) := by
        intro u
        rw [Finset.sum_comm]
        have hper_v : ∀ v : V,
            ∑ ℓ : V → Fin (L + 1), W ℓ * bunchInd i u v ℓ ≤
              if u = v then 0 else
                (hpProb s L i) ^ 2 * (1 - hpProb s L (i + 1)) ^
                  (hpRank (graphDist G w u) v - 1) := by
          intro v
          by_cases huv : u = v
          · subst huv
            simp only [↓reduceIte, bunchInd, ne_eq, not_true_eq_false, false_and, mul_zero,
              Finset.sum_const_zero, le_rfl]
          · simp only [huv, ↓reduceIte]
            let Slt : Finset V := Finset.univ.filter fun x : V ↦ distLt (graphDist G w u) x v
            let S : Finset V := insert v Slt
            have hu_in_Slt : u ∈ Slt := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ u, ?_⟩
              have hpos := graphDist_pos_of_ne hw huv
              rcases distLt_trichotomous (graphDist G w u) u v with h1 | rfl | h2
              · exact h1
              · exact absurd rfl huv
              · have hle := le_of_distLt h2
                rw [graphDist_self] at hle
                exact absurd hle (not_le_of_gt hpos)
            have hv_not_Slt : v ∉ Slt := by
              rw [Finset.mem_filter]; rintro ⟨_, h⟩; exact distLt_irrefl _ _ h
            let P : V → Fin (L + 1) → Prop := fun x lv ↦
              if x = u ∨ x = v then lv.val = i else lv.val ≤ i
            have himp : ∀ ℓ : V → Fin (L + 1),
                bunchInd i u v ℓ ≤ if ∀ x ∈ S, P x (ℓ x) then (1 : ℝ) else 0 := by
              intro ℓ
              dsimp only [bunchInd]
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso; apply h2
                rcases h1 with ⟨_, hu_mem, hv_bunch⟩
                have hv_mem : v ∈ hpLevelSet ℓ i := (Finset.mem_filter.mp hv_bunch).1
                have hv_lt : graphDist G w u v < hpDistNext G w ℓ i u :=
                  (Finset.mem_filter.mp hv_bunch).2
                have hle_i : ∀ x : V, graphDist G w u x ≤ graphDist G w u v → (ℓ x).val ≤ i := by
                  intro x hx
                  by_contra hgt
                  have hx1 : x ∈ hpLevelSet ℓ (i + 1) := mem_hpLevelSet_iff.mpr (by omega)
                  exact not_lt_of_ge ((hpDistNext_le G w ℓ i u hx1).trans hx) hv_lt
                intro x hxS
                dsimp only [P]
                split_ifs with hxe
                · rcases hxe with hxu | hxv
                  · rw [hxu]
                    have h1 := mem_hpLevelSet_iff.mp hu_mem
                    have h2 := hle_i u (by simp)
                    omega
                  · rw [hxv]
                    have h1 := mem_hpLevelSet_iff.mp hv_mem
                    have h2 := hle_i v le_rfl
                    omega
                · have hx_Slt : x ∈ Slt := by
                    rcases Finset.mem_insert.mp hxS with rfl | hmem
                    · exact (hxe (Or.inr rfl)).elim
                    · exact hmem
                  exact hle_i x (le_of_distLt (Finset.mem_filter.mp hx_Slt).2)
              · norm_num
              · exact le_rfl
            calc ∑ ℓ : V → Fin (L + 1), W ℓ * bunchInd i u v ℓ
                ≤ ∑ ℓ : V → Fin (L + 1), W ℓ * (if ∀ x ∈ S, P x (ℓ x) then (1 : ℝ) else 0) :=
                  Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (himp ℓ) (hW_nonneg ℓ)
              _ = ∏ x ∈ S, ∑ lv ∈ Finset.univ.filter (fun lv ↦ P x lv), wL lv :=
                  sum_prod_marginal wL hwL_sum S P
              _ = (wL ⟨i, by omega⟩) * (wL ⟨i, by omega⟩) *
                    (1 - hpProb s L (i + 1)) ^ (Slt.erase u).card := by
                  have hu_not_erase : u ∉ Slt.erase u := Finset.notMem_erase u Slt
                  have hS_eq : S = insert v (insert u (Slt.erase u)) := by
                    dsimp only [S]; rw [Finset.insert_erase hu_in_Slt]
                  rw [hS_eq, Finset.prod_insert (by simp [Ne.symm huv, hv_not_Slt]),
                    Finset.prod_insert hu_not_erase]
                  have hsingle : ∀ x : V, x = u ∨ x = v →
                      ∑ lv ∈ Finset.univ.filter (fun lv : Fin (L + 1) ↦ P x lv), wL lv =
                        wL ⟨i, by omega⟩ := by
                    intro x hx
                    have hfilt : Finset.univ.filter (fun lv : Fin (L + 1) ↦ P x lv) =
                        {⟨i, by omega⟩} := by
                      ext lv
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_singleton, Fin.ext_iff, P, hx, ↓reduceIte]
                    rw [hfilt, Finset.sum_singleton]
                  have hrest : ∏ x ∈ Slt.erase u,
                        ∑ lv ∈ Finset.univ.filter (fun lv : Fin (L + 1) ↦ P x lv), wL lv =
                      (1 - hpProb s L (i + 1)) ^ (Slt.erase u).card := by
                    have hconst : ∀ x ∈ Slt.erase u,
                        ∑ lv ∈ Finset.univ.filter (fun lv : Fin (L + 1) ↦ P x lv), wL lv =
                          1 - hpProb s L (i + 1) := by
                      intro x hx
                      have hne_u : x ≠ u := Finset.ne_of_mem_erase hx
                      have hne_v : x ≠ v := fun h ↦ hv_not_Slt (h ▸ Finset.mem_of_mem_erase hx)
                      have hnot : ¬ (x = u ∨ x = v) := by tauto
                      simp only [P, hnot, ↓reduceIte]
                      exact sum_hpLevelWeight_le i hi.le
                    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
                  rw [hsingle v (Or.inr rfl), hsingle u (Or.inl rfl), hrest]; ring
              _ ≤ (hpProb s L i) ^ 2 * (1 - hpProb s L (i + 1)) ^
                    (hpRank (graphDist G w u) v - 1) := by
                  have hcard_er : (Slt.erase u).card = hpRank (graphDist G w u) v - 1 := by
                    rw [Finset.card_erase_of_mem hu_in_Slt]; rfl
                  rw [hcard_er]
                  have hw_le : wL ⟨i, by omega⟩ ≤ hpProb s L i := by
                    dsimp only [wL, hpLevelWeight]
                    linarith [(hpProb_pos hs (Nat.succ_le_of_lt hi)).le]
                  have h1p_nn : 0 ≤ 1 - hpProb s L (i + 1) := by
                    have hmono : ∀ t, hpProb s L t ≤ hpProb s L 0 := by
                      intro t; induction t with
                      | zero => exact le_rfl
                      | succ t iht => exact (hpProb_succ_le hs).trans iht
                    linarith [hmono (i + 1), hpProb_zero s L]
                  have hsq : wL ⟨i, by omega⟩ * wL ⟨i, by omega⟩ ≤ (hpProb s L i) ^ 2 := by
                    rw [sq]; exact mul_le_mul hw_le hw_le (hwL_nonneg _) (hpProb_pos hs hi.le).le
                  exact mul_le_mul_of_nonneg_right hsq (pow_nonneg h1p_nn _)
        calc ∑ v : V, ∑ ℓ : V → Fin (L + 1), W ℓ * bunchInd i u v ℓ
            ≤ ∑ v : V, (if u = v then 0 else
                (hpProb s L i) ^ 2 * (1 - hpProb s L (i + 1)) ^
                  (hpRank (graphDist G w u) v - 1)) :=
              Finset.sum_le_sum fun v _ ↦ hper_v v
          _ = (hpProb s L i) ^ 2 * ∑ v ∈ Finset.univ.erase u,
                (1 - hpProb s L (i + 1)) ^ (hpRank (graphDist G w u) v - 1) := by
              rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
              simp only [↓reduceIte, zero_add]
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              simp [(Finset.ne_of_mem_erase hv).symm]
          _ ≤ (hpProb s L i) ^ 2 * ∑ r ∈ Finset.range s, (1 - hpProb s L (i + 1)) ^ r := by
              have h1p_nn : 0 ≤ 1 - hpProb s L (i + 1) := by
                have hmono : ∀ t, hpProb s L t ≤ hpProb s L 0 := by
                  intro t; induction t with
                  | zero => exact le_rfl
                  | succ t iht => exact (hpProb_succ_le hs).trans iht
                linarith [hmono (i + 1), hpProb_zero s L]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              let g : V → ℕ := fun v ↦ hpRank (graphDist G w u) v - 1
              have hpos_rank : ∀ v : V, u ≠ v → 1 ≤ hpRank (graphDist G w u) v := by
                intro v hne
                have hpos := graphDist_pos_of_ne hw hne
                have hlt : distLt (graphDist G w u) u v := by
                  rcases distLt_trichotomous (graphDist G w u) u v with h1 | rfl | h2
                  · exact h1
                  · exact absurd rfl hne
                  · have := le_of_distLt h2; rw [graphDist_self] at this
                    exact absurd this (not_le_of_gt hpos)
                have := hpRank_lt_of_distLt hlt; omega
              have hginj : Set.InjOn g (Finset.univ.erase u : Set V) := by
                intro v₁ hv₁ v₂ hv₂ heq
                have h1 := hpos_rank v₁ (Finset.ne_of_mem_erase (Finset.mem_coe.mp hv₁)).symm
                have h2 := hpos_rank v₂ (Finset.ne_of_mem_erase (Finset.mem_coe.mp hv₂)).symm
                exact hpRank_injective (graphDist G w u) (by dsimp only [g] at heq; omega)
              have himg := Finset.sum_image (f := fun r : ℕ ↦ (1 - hpProb s L (i + 1)) ^ r)
                (s := Finset.univ.erase u) (g := g) hginj
              rw [← himg]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ pow_nonneg h1p_nn _)
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨v, _, rfl⟩
              have hlt := hpRank_lt_card (graphDist G w u) v
              exact Finset.mem_range.mpr (by dsimp only [g]; omega)
          _ ≤ (hpProb s L i) ^ 2 * (1 / hpProb s L (i + 1)) := by
              have hp_pos := hpProb_pos hs (Nat.succ_le_of_lt hi)
              have hp_le1 : hpProb s L (i + 1) ≤ 1 := by
                have hmono : ∀ t, hpProb s L t ≤ hpProb s L 0 := by
                  intro t; induction t with
                  | zero => exact le_rfl
                  | succ t iht => exact (hpProb_succ_le hs).trans iht
                simpa [hpProb_zero] using hmono (i + 1)
              exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hp_pos hp_le1 s) (sq_nonneg _)
          _ = (hpProb s L i) ^ 2 / hpProb s L (i + 1) := by ring
      calc ∑ u : V, ∑ ℓ : V → Fin (L + 1), ∑ v : V, W ℓ * bunchInd i u v ℓ
          ≤ ∑ _u : V, (hpProb s L i) ^ 2 / hpProb s L (i + 1) :=
            Finset.sum_le_sum fun u _ ↦ hper_u u
        _ = (s : ℝ) * (hpProb s L i) ^ 2 / hpProb s L (i + 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hE_piv : ∀ i ∈ Finset.range L,
        ∑ ℓ : V → Fin (L + 1), W ℓ * (∑ u : V, pivInd i u ℓ) = (s : ℝ) * hpProb s L i := by
      intro i hi_mem
      have hi : i < L := Finset.mem_range.mp hi_mem
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hper_u : ∀ u : V, ∑ ℓ : V → Fin (L + 1), W ℓ * pivInd i u ℓ = hpProb s L i := by
        intro u
        have hrew : ∀ ℓ : V → Fin (L + 1),
            pivInd i u ℓ = if ∀ x ∈ ({u} : Finset V), i ≤ (ℓ x).val then (1 : ℝ) else 0 := by
          intro ℓ; simp [pivInd, mem_hpLevelSet_iff]
        simp_rw [hrew]
        rw [sum_prod_marginal wL hwL_sum {u} (fun _ lv ↦ i ≤ lv.val), Finset.prod_singleton]
        exact sum_hpLevelWeight_ge i (by omega)
      simp_rw [hper_u]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hE_top : ∑ ℓ : V → Fin (L + 1), W ℓ * (∑ u : V, ∑ v : V, topInd u v ℓ) ≤
        (s : ℝ) ^ 2 * (hpProb s L L) ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hper_u : ∀ u : V,
          ∑ ℓ : V → Fin (L + 1), ∑ v : V, W ℓ * topInd u v ℓ ≤ (s : ℝ) * (hpProb s L L) ^ 2 := by
        intro u
        rw [Finset.sum_comm]
        have hper_v : ∀ v : V,
            ∑ ℓ : V → Fin (L + 1), W ℓ * topInd u v ℓ ≤ (hpProb s L L) ^ 2 := by
          intro v
          by_cases huv : u = v
          · subst huv
            simp only [topInd, ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero,
              Finset.sum_const_zero]
            exact sq_nonneg _
          · have hrew : ∀ ℓ : V → Fin (L + 1),
                topInd u v ℓ =
                  if ∀ x ∈ ({u, v} : Finset V), L ≤ (ℓ x).val then (1 : ℝ) else 0 := by
              intro ℓ
              simp [topInd, huv, mem_hpLevelSet_iff]
            simp_rw [hrew]
            rw [sum_prod_marginal wL hwL_sum {u, v} (fun _ lv ↦ L ≤ lv.val),
              Finset.prod_pair huv, sum_hpLevelWeight_ge L (by omega), sq]
        calc ∑ v : V, ∑ ℓ : V → Fin (L + 1), W ℓ * topInd u v ℓ
            ≤ ∑ _v : V, (hpProb s L L) ^ 2 := Finset.sum_le_sum fun v _ ↦ hper_v v
          _ = (s : ℝ) * (hpProb s L L) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc ∑ u : V, ∑ ℓ : V → Fin (L + 1), ∑ v : V, W ℓ * topInd u v ℓ
          ≤ ∑ _u : V, (s : ℝ) * (hpProb s L L) ^ 2 := Finset.sum_le_sum fun u _ ↦ hper_u u
        _ = (s : ℝ) ^ 2 * (hpProb s L L) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    let δ : ℝ := 1 / ((2 ^ (L + 1) - 1 : ℕ) : ℝ)
    have hE_tot : ∑ ℓ : V → Fin (L + 1), W ℓ * (edgeCount (hpGraph G w ℓ) : ℝ) ≤
        7 * (s : ℝ) ^ (1 + δ) := by
      have h1 : ∑ ℓ : V → Fin (L + 1), W ℓ * (edgeCount (hpGraph G w ℓ) : ℝ) ≤
          (∑ i ∈ Finset.range L,
            ∑ ℓ : V → Fin (L + 1), W ℓ * (∑ u : V, ∑ v : V, bunchInd i u v ℓ)) +
          (∑ i ∈ Finset.range L,
            ∑ ℓ : V → Fin (L + 1), W ℓ * (∑ u : V, pivInd i u ℓ)) +
          (∑ ℓ : V → Fin (L + 1), W ℓ * (∑ u : V, ∑ v : V, topInd u v ℓ)) := by
        calc ∑ ℓ : V → Fin (L + 1), W ℓ * (edgeCount (hpGraph G w ℓ) : ℝ)
            ≤ ∑ ℓ : V → Fin (L + 1), W ℓ *
                ((∑ i ∈ Finset.range L, ∑ u : V, ∑ v : V, bunchInd i u v ℓ) +
                 (∑ i ∈ Finset.range L, ∑ u : V, pivInd i u ℓ) +
                 (∑ u : V, ∑ v : V, topInd u v ℓ)) :=
              Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hedge_le ℓ) (hW_nonneg ℓ)
          _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; congr 1 <;> rw [Finset.sum_comm]
      have hgeom2 : ∑ i ∈ Finset.range L, (2 : ℝ)⁻¹ ^ i ≤ 2 := by
        have h := geom_sum_le_inv (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) L
        norm_num at h
        simpa only [one_div] using h
      have hT1 : ∑ i ∈ Finset.range L,
            ∑ ℓ : V → Fin (L + 1), W ℓ * (∑ u : V, ∑ v : V, bunchInd i u v ℓ) ≤
          4 * (s : ℝ) ^ (1 + δ) := by
        calc ∑ i ∈ Finset.range L,
              ∑ ℓ : V → Fin (L + 1), W ℓ * (∑ u : V, ∑ v : V, bunchInd i u v ℓ)
            ≤ ∑ i ∈ Finset.range L, (s : ℝ) * (hpProb s L i) ^ 2 / hpProb s L (i + 1) :=
              Finset.sum_le_sum fun i hi ↦ hE_bunch i hi
          _ = ∑ i ∈ Finset.range L, 2 * (2 : ℝ)⁻¹ ^ i * (s : ℝ) ^ (1 + δ) :=
              Finset.sum_congr rfl fun i hi ↦ hp_algebra_level hs (Finset.mem_range.mp hi)
          _ = (2 * ∑ i ∈ Finset.range L, (2 : ℝ)⁻¹ ^ i) * (s : ℝ) ^ (1 + δ) := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ 4 * (s : ℝ) ^ (1 + δ) := by
              have : 0 ≤ (s : ℝ) ^ (1 + δ) := by positivity
              nlinarith
      have hT2 : ∑ i ∈ Finset.range L,
            ∑ ℓ : V → Fin (L + 1), W ℓ * (∑ u : V, pivInd i u ℓ) ≤
          2 * (s : ℝ) ^ (1 + δ) := by
        have hterm : ∀ i ∈ Finset.range L,
            (s : ℝ) * hpProb s L i ≤ (2 : ℝ)⁻¹ ^ i * (s : ℝ) ^ (1 + δ) := by
          intro i hi
          have hiL : i ≤ L := (Finset.mem_range.mp hi).le
          unfold hpProb; simp only [hiL, ↓reduceIte]
          have h2i_nn : (0 : ℝ) ≤ ((2 ^ i - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hden_nn : (0 : ℝ) ≤ ((2 ^ (L + 1) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hneg : -((2 ^ i - 1 : ℕ) : ℝ) / ((2 ^ (L + 1) - 1 : ℕ) : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hden_nn
          have hδ0 : 0 ≤ δ := by positivity
          have hs_eq : (s : ℝ) * (s : ℝ) ^ (-((2 ^ i - 1 : ℕ) : ℝ) / ((2 ^ (L + 1) - 1 : ℕ) : ℝ)) ≤
              (s : ℝ) ^ (1 + δ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (s : ℝ)]
            rw [← Real.rpow_add hs_pos]
            exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
          calc (s : ℝ) * ((2 : ℝ)⁻¹ ^ i *
                (s : ℝ) ^ (-((2 ^ i - 1 : ℕ) : ℝ) / ((2 ^ (L + 1) - 1 : ℕ) : ℝ)))
              = (2 : ℝ)⁻¹ ^ i * ((s : ℝ) *
                  (s : ℝ) ^ (-((2 ^ i - 1 : ℕ) : ℝ) / ((2 ^ (L + 1) - 1 : ℕ) : ℝ))) := by ring
            _ ≤ (2 : ℝ)⁻¹ ^ i * (s : ℝ) ^ (1 + δ) :=
                mul_le_mul_of_nonneg_left hs_eq (by positivity)
        calc ∑ i ∈ Finset.range L, ∑ ℓ : V → Fin (L + 1), W ℓ * (∑ u : V, pivInd i u ℓ)
            = ∑ i ∈ Finset.range L, (s : ℝ) * hpProb s L i :=
              Finset.sum_congr rfl fun i hi ↦ hE_piv i hi
          _ ≤ ∑ i ∈ Finset.range L, (2 : ℝ)⁻¹ ^ i * (s : ℝ) ^ (1 + δ) :=
              Finset.sum_le_sum hterm
          _ = (∑ i ∈ Finset.range L, (2 : ℝ)⁻¹ ^ i) * (s : ℝ) ^ (1 + δ) := by
              rw [Finset.sum_mul]
          _ ≤ 2 * (s : ℝ) ^ (1 + δ) := mul_le_mul_of_nonneg_right hgeom2 (by positivity)
      have hT3 : ∑ ℓ : V → Fin (L + 1), W ℓ * (∑ u : V, ∑ v : V, topInd u v ℓ) ≤
          (s : ℝ) ^ (1 + δ) := hE_top.trans (hp_algebra_top hs)
      linarith
    -- First-moment existence of `ℓ₀ : V → Fin (L + 1)` achieving the expected bound!
    have hex_ℓ : ∃ ℓ₀ : V → Fin (L + 1),
        (edgeCount (hpGraph G w ℓ₀) : ℝ) ≤ 7 * (s : ℝ) ^ (1 + δ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ ℓ : V → Fin (L + 1), W ℓ * (7 * (s : ℝ) ^ (1 + δ)) <
          ∑ ℓ : V → Fin (L + 1), W ℓ * (edgeCount (hpGraph G w ℓ) : ℝ) := by
        have hex_pos : ∃ ℓ₁ : V → Fin (L + 1), 0 < W ℓ₁ := by
          by_contra hno
          push Not at hno
          have h0 : ∑ ℓ : V → Fin (L + 1), W ℓ ≤ 0 :=
            Finset.sum_nonpos fun ℓ _ ↦ hno ℓ
          linarith
        rcases hex_pos with ⟨ℓ₁, hW₁⟩
        refine Finset.sum_lt_sum (fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hall ℓ).le (hW_nonneg ℓ))
          ⟨ℓ₁, Finset.mem_univ ℓ₁, mul_lt_mul_of_pos_left (hall ℓ₁) hW₁⟩
      rw [← Finset.sum_mul, hW_sum, one_mul] at hlt
      linarith
    rcases hex_ℓ with ⟨ℓ₀, hℓ₀⟩
    have hδ_le_k : δ ≤ 1 / (k : ℝ) := by
      dsimp only [δ]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_le : (k : ℝ) ≤ ((2 ^ (L + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast le_two_pow_hpLevels_succ_sub_one hk
      exact one_div_le_one_div_of_le hk_pos hk_le
    have hrpow_k : (s : ℝ) ^ (1 + δ) ≤ (s : ℝ) ^ (1 + 1 / (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    refine ⟨hpGraph G w ℓ₀, hpWeight G w, hpGraph_isHopset hw hk hε0 hε1 ℓ₀, ?_⟩
    exact hℓ₀.trans (mul_le_mul_of_nonneg_left hrpow_k (by norm_num))

end Papers.arxiv_1911_07154

end
