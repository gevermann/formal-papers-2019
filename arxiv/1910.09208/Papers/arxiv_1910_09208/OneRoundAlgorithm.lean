module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1910_09208.DegreeMeasure

import Mathlib.Tactic
import Papers.arxiv_1910_09208.GeometricLemma

/-!
# Weight-Vector Operator and One-Round Container Algorithm

This module formalizes the weight-vector operator, the single-round query algorithm, its basic
consistency properties, and the edge-count dichotomy lemmas from Balogh and Samotij,
*An efficient container lemma* (`arXiv:1910.09208v2`):

1. **Weight-vector operator (eq. (3))**: `alphaStar ε p α` mapping `α : Fin r → ℝ`
   to `(1 + ε)^10 * (α, 0) + (50(r + 1)/(ε^2 p)) * (0, α) : Fin (r + 1) → ℝ`, with coordinate
   evaluation lemmas, nonnegativity, and `weightedDegMeasureNormSq_alphaStar`.
2. **One-round query algorithm (Section 4.5)**: multiplicity scaling
   (eq. (6)), initial high-degree pruning via `lemma_delta_del`, seed hypergraph
   `m • complete r V`, deterministic vertex selection via minimum-degree pruning
   (`fact_min_avg_degree`) and greedy norm minimization, and freezing iteration.
3. **Basic properties, consistency, and edge dichotomy (Section 4.6,
   Section 4.8)**:
   - `obs_algorithm_basic_properties` (Observation 4.7)
   - `obs_algorithm_consistency` (Observation 4.8)
   - `lemma_S_greedy_property` (Lemma 4.9)
   - `lemma_few_edges_left` (Lemma 4.13)
   - `lemma_many_edges_left` (Lemma 4.14)

## Main declarations

- `Papers.arxiv_1910_09208.alphaStar`: lifted weight-vector operator.
- `Papers.arxiv_1910_09208.weightedDegMeasureNormSq_alphaStar`: squared-norm expansion at
  `alphaStar`.
- `Papers.arxiv_1910_09208.scaling_exists`: multiplicity scaling (eq. (6)).
- `Papers.arxiv_1910_09208.algScaledGraph`,
  `Papers.arxiv_1910_09208.algInitGstar`,
  `Papers.arxiv_1910_09208.algB`,
  `Papers.arxiv_1910_09208.algSigma`,
  `Papers.arxiv_1910_09208.algStopStep`,
  `Papers.arxiv_1910_09208.algOutL`,
  `Papers.arxiv_1910_09208.algFingerprint`,
  `Papers.arxiv_1910_09208.algOutA`,
  `Papers.arxiv_1910_09208.algOutGstar`: algorithm setup and outputs.
- `Papers.arxiv_1910_09208.obs_algorithm_basic_properties`,
  `Papers.arxiv_1910_09208.obs_algorithm_consistency`,
  `Papers.arxiv_1910_09208.lemma_S_greedy_property`: query injectivity, termination,
  independence, and fingerprint consistency.
- `Papers.arxiv_1910_09208.lemma_few_edges_left`,
  `Papers.arxiv_1910_09208.lemma_many_edges_left`: stopping-time and output-edge dichotomy.

## Implementation notes

In `algSigma`, we retain the exact product factor `σ := ((1 - ε)(1 - 2ε))⁻¹ ‖σ_α(G')‖` from the
pruning bound `e(Ahat^(j)) ≥ (1 - ε)(1 - 2ε) e(G')` rather than relaxing `(1 - ε)(1 - 2ε)` to
`1 - 3ε` prematurely; together with `lemma_many_edges_left_tight` (`e(Gstar) ≥ 2(1 - 2ε) p e(G')`),
this yields `(1 + (9/14)ε)² (1 + ε) / ((1 - ε)(1 - 2ε))² ≤ (1 + ε)^10` uniformly over the full
interval `ε ∈ (0, 1/(9r))` (including `r = 1`), establishing Lemma 4.10 and
Lemma 4.1 verbatim as stated in `arXiv:1910.09208v2`.

## Source correspondence

- eq. (3) → `alphaStar`, `algB`
- eq. (6) → `scaling_exists`
- Section 4.5 → `algScaledGraph`, `algInitGstar`, `algSigma`, `algStopStep`,
  `algOutL`, `algOutA`, `algOutGstar`
- eq. (8) → `algFingerprint`
- Observation 4.7 → `obs_algorithm_basic_properties`
- Observation 4.8 → `obs_algorithm_consistency`
- Lemma 4.9 → `lemma_S_greedy_property`
- Lemma 4.13 → `lemma_few_edges_left`
- Lemma 4.14 → `lemma_many_edges_left`

-/

public section

namespace Papers.arxiv_1910_09208

open Finset

/-! ### 1. Weight-Vector Operator `alphaStar` -/

section AlphaStar

/-- The lifted weight vector `alphaStar ε p α : Fin (r + 1) → ℝ` defined by
`(1 + ε)^10 * (α, 0) + (50 * (r + 1) / (ε^2 * p)) * (0, α)` (eq. (3)). -/
@[expose] noncomputable def alphaStar {r : ℕ} (ε p : ℝ) (α : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  fun t ↦
    (if h1 : t.1 < r then (1 + ε) ^ 10 * α ⟨t.1, h1⟩ else 0) +
      (if h2 : 0 < t.1 then (50 * ((r : ℝ) + 1) / (ε ^ 2 * p)) * α ⟨t.1 - 1, by omega⟩ else 0)

lemma alphaStar_def {r : ℕ} (ε p : ℝ) (α : Fin r → ℝ) (t : Fin (r + 1)) :
    alphaStar ε p α t =
      (if h1 : t.1 < r then (1 + ε) ^ 10 * α ⟨t.1, h1⟩ else 0) +
        (if h2 : 0 < t.1 then
          (50 * ((r : ℝ) + 1) / (ε ^ 2 * p)) * α ⟨t.1 - 1, by omega⟩
        else 0) := rfl

@[simp]
lemma alphaStar_zero {r : ℕ} (ε p : ℝ) (α : Fin (r + 1) → ℝ) :
    alphaStar ε p α 0 = (1 + ε) ^ 10 * α 0 := by
  simp [alphaStar_def]

@[simp]
lemma alphaStar_succ {r : ℕ} (ε p : ℝ) (α : Fin r → ℝ) (t : Fin r) :
    alphaStar ε p α t.succ =
      (if h : t.1 + 1 < r then (1 + ε) ^ 10 * α ⟨t.1 + 1, h⟩ else 0) +
        (50 * ((r : ℝ) + 1) / (ε ^ 2 * p)) * α t := by
  simp [alphaStar_def]

@[simp]
lemma alphaStar_last {r : ℕ} (ε p : ℝ) (α : Fin (r + 1) → ℝ) :
    alphaStar ε p α (Fin.last (r + 1)) =
      (50 * (((r + 1 : ℕ) : ℝ) + 1) / (ε ^ 2 * p)) * α (Fin.last r) := by
  simp only [alphaStar_def, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Nat.add_pos_right,
    Nat.zero_lt_one, Nat.add_one_sub_one, zero_add]
  rfl

lemma alphaStar_castSucc {r : ℕ} (ε p : ℝ) (α : Fin r → ℝ) (t : Fin r) :
    alphaStar ε p α t.castSucc =
      (1 + ε) ^ 10 * α t +
        (if h : 0 < t.1 then
          (50 * ((r : ℝ) + 1) / (ε ^ 2 * p)) * α ⟨t.1 - 1, by omega⟩
        else 0) := by
  simp [alphaStar_def, t.2]

/-- Nonnegativity of `alphaStar ε p α` when `0 ≤ ε`, `0 ≤ p`, and `α` is entrywise nonnegative. -/
lemma alphaStar_nonneg {r : ℕ} {ε p : ℝ} (hε : 0 ≤ ε) (hp : 0 ≤ p)
    {α : Fin r → ℝ} (hα : ∀ t, 0 ≤ α t) (t : Fin (r + 1)) :
    0 ≤ alphaStar ε p α t := by
  rw [alphaStar_def]
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact mul_nonneg (pow_nonneg (by linarith) 10) (hα _)
    · exact le_rfl
  · split_ifs
    · refine mul_nonneg (div_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hp)) (hα _)
    · exact le_rfl

/-- Expansion of `weightedDegMeasureNormSq` at `alphaStar ε p α`. -/
lemma weightedDegMeasureNormSq_alphaStar {r m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformMultiHypergraph m V) (ε p : ℝ) (α : Fin r → ℝ) :
    G.weightedDegMeasureNormSq (alphaStar ε p α) =
      (1 + ε) ^ 10 * G.weightedDegMeasureNormSq α +
        (50 * ((r : ℝ) + 1) / (ε ^ 2 * p)) *
          ∑ t : Fin r, α t * G.degMeasureNormSq (t.1 + 2) := by
  rw [UniformMultiHypergraph.weightedDegMeasureNormSq_def,
    UniformMultiHypergraph.weightedDegMeasureNormSq_def]
  have hsplit : ∑ s : Fin (r + 1), alphaStar ε p α s * G.degMeasureNormSq (s.1 + 1) =
      (∑ s : Fin (r + 1),
        (if h1 : s.1 < r then (1 + ε) ^ 10 * α ⟨s.1, h1⟩ else 0) *
          G.degMeasureNormSq (s.1 + 1)) +
      (∑ s : Fin (r + 1),
        (if h2 : 0 < s.1 then (50 * ((r : ℝ) + 1) / (ε ^ 2 * p)) * α ⟨s.1 - 1, by omega⟩ else 0) *
          G.degMeasureNormSq (s.1 + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [alphaStar_def, add_mul]
  have h1 : ∑ s : Fin (r + 1),
      (if h1 : s.1 < r then (1 + ε) ^ 10 * α ⟨s.1, h1⟩ else 0) *
        G.degMeasureNormSq (s.1 + 1) =
      (1 + ε) ^ 10 * ∑ t : Fin r, α t * G.degMeasureNormSq (t.1 + 1) := by
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [t.2, ↓reduceDIte, Fin.eta]
    ring
  have h2 : ∑ s : Fin (r + 1),
      (if h2 : 0 < s.1 then (50 * ((r : ℝ) + 1) / (ε ^ 2 * p)) * α ⟨s.1 - 1, by omega⟩ else 0) *
        G.degMeasureNormSq (s.1 + 1) =
      (50 * ((r : ℝ) + 1) / (ε ^ 2 * p)) * ∑ t : Fin r, α t * G.degMeasureNormSq (t.1 + 2) := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ,
      Nat.add_pos_right, Nat.zero_lt_one, Nat.add_one_sub_one, Fin.eta]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsplit, h1, h2]

/-- Upper bound linking `(1 + ε)^10 ‖σ_α(G)‖² + (4a/(p e(G))) Del_α(G)` to
`‖σ_{alphaStar ε p α}(G)‖²` for nonempty `G : UniformMultiHypergraph (r + 1) V`. -/
lemma weightedDegMeasureNormSq_alphaStar_ge {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) {α : Fin r → ℝ} (hα : ∀ t, 0 ≤ α t) :
    (1 + ε) ^ 10 * G.weightedDegMeasureNormSq α +
        (4 * (25 / ε ^ 2) / (p * (G.numEdges : ℝ))) * G.hatDeltaWeighted α ≤
      G.weightedDegMeasureNormSq (alphaStar ε p α) := by
  rw [weightedDegMeasureNormSq_alphaStar]
  refine add_le_add le_rfl ?_
  rw [UniformMultiHypergraph.hatDeltaWeighted_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [UniformMultiHypergraph.hatDelta_def]
  have he : (0 : ℝ) < (G.numEdges : ℝ) := G.numEdges_cast_pos hG
  have hden : (0 : ℝ) < ((t.1 + 2 : ℕ) : ℝ) := by positivity
  have h2 : (2 : ℝ) ≤ ((t.1 + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ t.1 + 2)
  have hcoef : (4 * (25 / ε ^ 2) / (p * (G.numEdges : ℝ))) *
      ((((r + 1 : ℕ) : ℝ) / ((t.1 + 2 : ℕ) : ℝ)) * (G.numEdges : ℝ)) ≤
      50 * ((r : ℝ) + 1) / (ε ^ 2 * p) := by
    have hcalc : (4 * (25 / ε ^ 2) / (p * (G.numEdges : ℝ))) *
        ((((r + 1 : ℕ) : ℝ) / ((t.1 + 2 : ℕ) : ℝ)) * (G.numEdges : ℝ)) =
        (100 / ((t.1 + 2 : ℕ) : ℝ)) * (((r : ℝ) + 1) / (ε ^ 2 * p)) := by
      push_cast
      field_simp [ne_of_gt hε, ne_of_gt hp, ne_of_gt he, ne_of_gt hden]
      ring
    rw [hcalc]
    have h100 : 100 / ((t.1 + 2 : ℕ) : ℝ) ≤ 50 := by
      rw [div_le_iff₀ hden]
      linarith
    have hpos : 0 ≤ ((r : ℝ) + 1) / (ε ^ 2 * p) := by positivity
    calc (100 / ((t.1 + 2 : ℕ) : ℝ)) * (((r : ℝ) + 1) / (ε ^ 2 * p))
        ≤ 50 * (((r : ℝ) + 1) / (ε ^ 2 * p)) := mul_le_mul_of_nonneg_right h100 hpos
      _ = 50 * ((r : ℝ) + 1) / (ε ^ 2 * p) := by ring
  have hterm : (4 * (25 / ε ^ 2) / (p * (G.numEdges : ℝ))) *
      (α t * ((((r + 1 : ℕ) : ℝ) / ((t.1 + 2 : ℕ) : ℝ)) *
        (G.numEdges : ℝ) * G.degMeasureNormSq (t.1 + 2))) =
      ((4 * (25 / ε ^ 2) / (p * (G.numEdges : ℝ))) *
        ((((r + 1 : ℕ) : ℝ) / ((t.1 + 2 : ℕ) : ℝ)) * (G.numEdges : ℝ))) *
        (α t * G.degMeasureNormSq (t.1 + 2)) := by ring
  rw [hterm]
  exact mul_le_mul_of_nonneg_right hcoef (mul_nonneg (hα t) (G.degMeasureNormSq_nonneg _))

end AlphaStar

/-! ### 2. Scaling and One-Round Query Algorithm (Section 4.5) -/

/-- Algorithm threshold `b = ⌈(2p/ε)|V|⌉` (eq. (3)). -/
noncomputable def algB (V : Type*) [Fintype V] (ε p : ℝ) : ℕ :=
  Nat.ceil ((2 * p / ε) * (Fintype.card V : ℝ))

lemma algB_def (V : Type*) [Fintype V] (ε p : ℝ) :
    algB V ε p = Nat.ceil ((2 * p / ε) * (Fintype.card V : ℝ)) := by rfl

section Algorithm

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma card_ge_of_isNonempty {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty) :
    r + 1 ≤ Fintype.card V := by
  have hsum : ∑ e ∈ (Finset.univ : Finset V).powersetCard (r + 1), G.mult e ≠ 0 := by
    rw [← UniformMultiHypergraph.numEdges_def]
    exact Nat.ne_of_gt hG
  rcases Finset.exists_ne_zero_of_sum_ne_zero hsum with ⟨e, he, _⟩
  rw [Finset.mem_powersetCard] at he
  calc r + 1 = e.card := he.2.symm
    _ ≤ Fintype.card V := Finset.card_le_univ e

omit [DecidableEq V] in
private lemma nonempty_of_isNonempty {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty) :
    Nonempty V :=
  Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.succ_pos r) (card_ge_of_isNonempty hG))

omit [Fintype V] [DecidableEq V] in
private lemma hr_of_eps_lt {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) : 1 ≤ r := by
  by_contra h0
  have hr0 : r = 0 := by omega
  simp [hr0] at hε_lt; linarith

omit [Fintype V] [DecidableEq V] in
private lemma eps_lt_one_ninth {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) :
    ε < 1 / 9 := by
  have hr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_of_eps_lt hε_pos hε_lt
  have hdiv : 1 / (9 * (r : ℝ)) ≤ 1 / 9 :=
    (one_div_le_one_div (by positivity) (by norm_num)).mpr (by linarith)
  linarith

/-- Scaling existence (eq. (6)): scaling `G` by a positive integer `k` places
`Del_1(k • G)` in `[(m / (2a)) C(|V|, r), (m / a) C(|V|, r)]` for a positive integer `m` with
`a = 25 / ε^2`. -/
theorem scaling_exists {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧
      (m : ℝ) / (2 * (25 / ε ^ 2)) * ((Fintype.card V).choose r : ℝ) ≤ (k • G).hatDelta 1 ∧
      (k • G).hatDelta 1 ≤ (m : ℝ) / (25 / ε ^ 2) * ((Fintype.card V).choose r : ℝ) := by
  have hch_pos : (0 : ℝ) < ((Fintype.card V).choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_succ_le (card_ge_of_isNonempty hG)))
  have he_pos : (0 : ℝ) < (G.numEdges : ℝ) := G.numEdges_cast_pos hG
  have hnorm_pos : (0 : ℝ) < G.degMeasureNormSq 1 := by
    have hlow := (fact_codegree_measure_norm_bounds hG (by omega : 1 ≤ r + 1)).1
    have hr_pos : (0 : ℝ) < ((r + 1).choose 1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega : 1 ≤ r + 1))
    exact lt_of_lt_of_le (lt_of_lt_of_le (div_pos one_pos (mul_pos hr_pos he_pos))
      (le_max_right _ _)) hlow
  have hdel_pos : 0 < G.hatDelta 1 := by rw [UniformMultiHypergraph.hatDelta_def]; positivity
  set a : ℝ := 25 / ε ^ 2
  have ha_pos : 0 < a := by positivity
  set x0 : ℝ := a * G.hatDelta 1 / ((Fintype.card V).choose r : ℝ)
  have hx0_pos : 0 < x0 := div_pos (mul_pos ha_pos hdel_pos) hch_pos
  set k : ℕ := Nat.ceil (x0⁻¹) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hkx0_ge : 1 ≤ (k : ℝ) * x0 := by
    have hk_ge : x0⁻¹ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (x0⁻¹)))
    calc (1 : ℝ) = x0⁻¹ * x0 := (inv_mul_cancel₀ (ne_of_gt hx0_pos)).symm
      _ ≤ (k : ℝ) * x0 := mul_le_mul_of_nonneg_right hk_ge (le_of_lt hx0_pos)
  set m : ℕ := Nat.ceil ((k : ℝ) * x0)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hkx0_ge)
  have hm_ge : (k : ℝ) * x0 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < (k : ℝ) * x0 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hkx0_eq : ((k : ℝ) * x0 / a) * ((Fintype.card V).choose r : ℝ) = (k : ℝ) * G.hatDelta 1 := by
    dsimp only [x0]; field_simp [ne_of_gt ha_pos, ne_of_gt hch_pos]
  refine ⟨k, m, hk_pos, hm_pos, ?_, ?_⟩
  · rw [UniformMultiHypergraph.hatDelta_smul hk_pos]
    have hdiv : (m : ℝ) / (2 * a) ≤ (k : ℝ) * x0 / a := by
      rw [div_le_div_iff₀ (by positivity) ha_pos]; nlinarith
    linarith [mul_le_mul_of_nonneg_right hdiv (le_of_lt hch_pos)]
  · rw [UniformMultiHypergraph.hatDelta_smul hk_pos]
    linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_ge (le_of_lt ha_pos))
      (le_of_lt hch_pos)]

/-- State of the one-round algorithm after `j` iterations (Section 4.5). -/
@[ext]
private structure AlgState (r : ℕ) (V : Type*) where
  A : UniformMultiHypergraph (r + 1) V
  Gstar : UniformMultiHypergraph r V
  L : Finset ℕ

/-- Canonical scaling factor `k ≥ 1` chosen in eq. (6). -/
private noncomputable def algScaleFactor {G : UniformMultiHypergraph (r + 1) V}
    (hG : G.IsNonempty) {ε : ℝ} (hε : 0 < ε) : ℕ :=
  Classical.choose (scaling_exists hG hε)

/-- Canonical seed multiplicity `m ≥ 1` chosen in eq. (6). -/
private noncomputable def algSeedMult {G : UniformMultiHypergraph (r + 1) V}
    (hG : G.IsNonempty) {ε : ℝ} (hε : 0 < ε) : ℕ :=
  Classical.choose (Classical.choose_spec (scaling_exists hG hε))

private lemma algScale_spec {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) :
    let k := algScaleFactor hG hε
    let m := algSeedMult hG hε
    0 < k ∧ 0 < m ∧
      (m : ℝ) / (2 * (25 / ε ^ 2)) * ((Fintype.card V).choose r : ℝ) ≤ (k • G).hatDelta 1 ∧
      (k • G).hatDelta 1 ≤ (m : ℝ) / (25 / ε ^ 2) * ((Fintype.card V).choose r : ℝ) :=
  Classical.choose_spec (Classical.choose_spec (scaling_exists hG hε))

/-- Scaled input hypergraph `G' = k • G` (eq. (6)). -/
noncomputable def algScaledGraph {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) : UniformMultiHypergraph (r + 1) V :=
  algScaleFactor hG hε • G

/-- Initial seed hypergraph `Gstar^(0) = m • complete r V` (Section 4.5). -/
noncomputable def algInitGstar {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) : UniformMultiHypergraph r V :=
  algSeedMult hG hε • UniformMultiHypergraph.complete r V

/-- Nonemptiness of the scaled input hypergraph `algScaledGraph hG hε`. -/
lemma algScaledGraph_isNonempty {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) : (algScaledGraph hG hε).IsNonempty :=
  (UniformMultiHypergraph.isNonempty_smul_iff (algScale_spec hG hε).1 G).mpr hG

/-- Scaling invariance of `degMeasureNormSq` for `algScaledGraph`. -/
@[simp]
lemma algScaledGraph_degMeasureNormSq {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) (t : ℕ) :
    (algScaledGraph hG hε).degMeasureNormSq t = G.degMeasureNormSq t :=
  UniformMultiHypergraph.degMeasureNormSq_smul (algScale_spec hG hε).1 G t

/-- Scaling invariance of `weightedDegMeasureNormSq` for `algScaledGraph`. -/
@[simp]
lemma algScaledGraph_weightedDegMeasureNormSq {k : ℕ} {G : UniformMultiHypergraph (r + 1) V}
    (hG : G.IsNonempty) {ε : ℝ} (hε : 0 < ε) (α : Fin k → ℝ) :
    (algScaledGraph hG hε).weightedDegMeasureNormSq α = G.weightedDegMeasureNormSq α :=
  UniformMultiHypergraph.weightedDegMeasureNormSq_smul (algScale_spec hG hε).1 G α

/-- Scaling invariance of `weightedDegMeasureNorm` for `algScaledGraph`. -/
@[simp]
lemma algScaledGraph_weightedDegMeasureNorm {k : ℕ} {G : UniformMultiHypergraph (r + 1) V}
    (hG : G.IsNonempty) {ε : ℝ} (hε : 0 < ε) (α : Fin k → ℝ) :
    (algScaledGraph hG hε).weightedDegMeasureNorm α = G.weightedDegMeasureNorm α :=
  UniformMultiHypergraph.weightedDegMeasureNorm_smul (algScale_spec hG hε).1 G α

/-- Ratio invariance `hatDeltaWeighted α / numEdges` under `algScaledGraph`. -/
lemma algScaledGraph_hatDeltaWeighted_div_numEdges {G : UniformMultiHypergraph (r + 1) V}
    (hG : G.IsNonempty) {ε : ℝ} (hε : 0 < ε) (α : Fin r → ℝ) :
    (algScaledGraph hG hε).hatDeltaWeighted α / ((algScaledGraph hG hε).numEdges : ℝ) =
      G.hatDeltaWeighted α / (G.numEdges : ℝ) := by
  have hk : 0 < algScaleFactor hG hε := (algScale_spec hG hε).1
  have hkR : (algScaleFactor hG hε : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  rw [algScaledGraph, UniformMultiHypergraph.hatDeltaWeighted_smul hk,
    UniformMultiHypergraph.numEdges_smul, Nat.cast_mul]
  exact mul_div_mul_left _ _ hkR

/-- Nonemptiness of the initial seed hypergraph `algInitGstar hG hε`. -/
lemma algInitGstar_isNonempty {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) : (algInitGstar hG hε).IsNonempty := by
  rw [algInitGstar, UniformMultiHypergraph.isNonempty_smul_iff (algScale_spec hG hε).2.1,
    UniformMultiHypergraph.isNonempty_iff, UniformMultiHypergraph.numEdges_complete]
  exact Nat.choose_pos (Nat.le_of_succ_le (card_ge_of_isNonempty hG))

/-- Upper bound `e(Gstar^(0)) ≤ 2a * Del_1(G')` from eq. (6). -/
lemma algInitGstar_numEdges_le {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ((algInitGstar hG hε).numEdges : ℝ) ≤
      2 * (25 / ε ^ 2) * (algScaledGraph hG hε).hatDelta 1 := by
  have hm := (algScale_spec hG hε).2.2.1
  have ha_pos : (0 : ℝ) < 2 * (25 / ε ^ 2) := by positivity
  have hnum : ((algInitGstar hG hε).numEdges : ℝ) =
      (algSeedMult hG hε : ℝ) * ((Fintype.card V).choose r : ℝ) := by
    rw [algInitGstar, UniformMultiHypergraph.numEdges_smul,
      UniformMultiHypergraph.numEdges_complete, Nat.cast_mul]
  rw [hnum]
  have hmul := mul_le_mul_of_nonneg_left hm (le_of_lt ha_pos)
  have hlhs : 2 * (25 / ε ^ 2) *
      ((algSeedMult hG hε : ℝ) / (2 * (25 / ε ^ 2)) * ((Fintype.card V).choose r : ℝ)) =
      (algSeedMult hG hε : ℝ) * ((Fintype.card V).choose r : ℝ) := by
    field_simp [ne_of_gt hε]
  rwa [hlhs] at hmul

/-- Upper bound `Del_1(G') ≤ e(Gstar^(0)) / a` from eq. (6). -/
lemma algScaledGraph_hatDelta_one_le {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) :
    (algScaledGraph hG hε).hatDelta 1 ≤
      ((algInitGstar hG hε).numEdges : ℝ) / (25 / ε ^ 2) := by
  have hm := (algScale_spec hG hε).2.2.2
  have hnum : ((algInitGstar hG hε).numEdges : ℝ) =
      (algSeedMult hG hε : ℝ) * ((Fintype.card V).choose r : ℝ) := by
    rw [algInitGstar, UniformMultiHypergraph.numEdges_smul,
      UniformMultiHypergraph.numEdges_complete, Nat.cast_mul]
  rw [hnum, show (algSeedMult hG hε : ℝ) * ((Fintype.card V).choose r : ℝ) / (25 / ε ^ 2) =
    (algSeedMult hG hε : ℝ) / (25 / ε ^ 2) * ((Fintype.card V).choose r : ℝ) by ring]
  exact hm

/-- Squared `t`-degree measure norm of the initial seed `algInitGstar hG hε` for `t ≤ r`. -/
lemma algInitGstar_degMeasureNormSq {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : t ≤ r) :
    (algInitGstar hG hε).degMeasureNormSq t = ((Fintype.card V).choose t : ℝ)⁻¹ := by
  rw [algInitGstar, UniformMultiHypergraph.degMeasureNormSq_smul (algScale_spec hG hε).2.1,
    UniformMultiHypergraph.degMeasureNormSq_complete ht
      (Nat.le_of_succ_le (card_ge_of_isNonempty hG))]

private lemma algInitA_exists {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) :
    ∃ A0 : UniformMultiHypergraph (r + 1) V, A0 ≤ algScaledGraph hG hε_pos ∧
      (1 - ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) < (A0.numEdges : ℝ) ∧
      (A0.maxDeg 1 : ℝ) ≤ (((r : ℝ) + 1) / ε) * (algScaledGraph hG hε_pos).hatDelta 1 := by
  have hε9 := eps_lt_one_ninth hε_pos hε_lt
  have hR : ((r + 1 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) / ε := by
    push_cast; rw [le_div_iff₀ hε_pos]; nlinarith
  rcases lemma_delta_del (algScaledGraph_isNonempty hG hε_pos) (by omega : 1 ≤ r + 1) hR with
    ⟨A0, hle, hnum, hdeg⟩
  have heq : 1 - ((r + 1 : ℕ) : ℝ) / (((r : ℝ) + 1) / ε) = 1 - ε := by
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hr1, ne_of_gt hε_pos]
  rw [heq] at hnum
  exact ⟨A0, hle, hnum, hdeg⟩

/-- Initial pruned subhypergraph `A^(0) ≤ G'` from `lemma_delta_del`
(eq. (7)). -/
private noncomputable def algInitA {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) :
    UniformMultiHypergraph (r + 1) V :=
  Classical.choose (algInitA_exists hG hε_pos hε_lt)

private lemma algInitA_spec {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) :
    algInitA hG hε_pos hε_lt ≤ algScaledGraph hG hε_pos ∧
      (1 - ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) <
        ((algInitA hG hε_pos hε_lt).numEdges : ℝ) ∧
      ((algInitA hG hε_pos hε_lt).maxDeg 1 : ℝ) ≤
        (((r : ℝ) + 1) / ε) * (algScaledGraph hG hε_pos).hatDelta 1 :=
  Classical.choose_spec (algInitA_exists hG hε_pos hε_lt)

/-- Algorithm target norm `σ = ((1 - ε)(1 - 2ε))⁻¹ ‖σ_α(G')‖`. -/
noncomputable def algSigma {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) (α : Fin r → ℝ) : ℝ :=
  ((1 - ε) * (1 - 2 * ε))⁻¹ * (algScaledGraph hG hε).weightedDegMeasureNorm α

lemma algSigma_def {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) (α : Fin r → ℝ) :
    algSigma hG hε α =
      ((1 - ε) * (1 - 2 * ε))⁻¹ * (algScaledGraph hG hε).weightedDegMeasureNorm α := by rfl

/-- Stopping condition `(S1)` of the main loop: `|L| = b ∨ e(A) < (1 - 2ε) e(G')`. -/
private noncomputable def algStopCond {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) (st : AlgState r V) : Prop :=
  st.L.card = algB V ε p ∨
    (st.A.numEdges : ℝ) < (1 - 2 * ε) * ((algScaledGraph hG hε).numEdges : ℝ)

/-- Existence of the minimum-degree pruned subhypergraph `Ahat` (`fact_min_avg_degree`) when
`A` is nonempty. -/
private lemma algPrune_exists {A : UniformMultiHypergraph (r + 1) V} (hA : A.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ahat : UniformMultiHypergraph (r + 1) V, Ahat ≤ A ∧
      (1 - ε) * (A.numEdges : ℝ) ≤ (Ahat.numEdges : ℝ) ∧
      ∀ v : V, Ahat.vdeg v = 0 ∨ ε * (A.numEdges : ℝ) / (Fintype.card V : ℝ) ≤ (Ahat.vdeg v : ℝ) :=
  fact_min_avg_degree hA (by omega : 1 ≤ r + 1) hε

/-- Canonical minimum-degree pruned subhypergraph `gcA^(j)` in step `(S2)`, depending only on
`(A, ε)`. -/
private noncomputable def algPrune (A : UniformMultiHypergraph (r + 1) V) (ε : ℝ) :
    UniformMultiHypergraph (r + 1) V :=
  by
    classical
    exact if h : A.IsNonempty ∧ 0 < ε then Classical.choose (algPrune_exists h.1 h.2) else 0

private lemma algPrune_spec {A : UniformMultiHypergraph (r + 1) V} (hA : A.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) :
    algPrune A ε ≤ A ∧
      (1 - ε) * (A.numEdges : ℝ) ≤ ((algPrune A ε).numEdges : ℝ) ∧
      ∀ v : V, (algPrune A ε).vdeg v = 0 ∨
        ε * (A.numEdges : ℝ) / (Fintype.card V : ℝ) ≤ ((algPrune A ε).vdeg v : ℝ) := by
  classical
  have h : A.IsNonempty ∧ 0 < ε := ⟨hA, hε⟩
  simp only [algPrune, h]
  exact Classical.choose_spec (algPrune_exists hA hε)

private lemma algPrune_isNonempty {A : UniformMultiHypergraph (r + 1) V} (hA : A.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε1 : ε < 1) : (algPrune A ε).IsNonempty := by
  have hnum := (algPrune_spec hA hε_pos).2.1
  have hpos : (0 : ℝ) < (1 - ε) * (A.numEdges : ℝ) :=
    mul_pos (sub_pos.mpr hε1) (A.numEdges_cast_pos hA)
  exact_mod_cast lt_of_lt_of_le hpos hnum

/-- Objective quantity `e(Gstar + Ahat_v) * (‖σ_α(Gstar + Ahat_v)‖² - (1 + ε) σ²)` minimized over
nonzero-degree vertices in step `(S2)` (Step (b) of Section 4.5). -/
noncomputable def algObj (Ahat : UniformMultiHypergraph (r + 1) V)
    (Gstar : UniformMultiHypergraph r V) (ε σ : ℝ) (α : Fin r → ℝ) (v : V) : ℝ :=
  ((Gstar + Ahat.link v).numEdges : ℝ) *
    ((Gstar + Ahat.link v).weightedDegMeasureNormSq α - (1 + ε) * σ ^ 2)

lemma algObj_def (Ahat : UniformMultiHypergraph (r + 1) V)
    (Gstar : UniformMultiHypergraph r V) (ε σ : ℝ) (α : Fin r → ℝ) (v : V) :
    algObj Ahat Gstar ε σ α v =
      ((Gstar + Ahat.link v).numEdges : ℝ) *
        ((Gstar + Ahat.link v).weightedDegMeasureNormSq α - (1 + ε) * σ ^ 2) := by rfl

/-- Existence of a minimizer over eligible vertices `0 < Ahat.vdeg v`. -/
private lemma algVertex_exists (Ahat : UniformMultiHypergraph (r + 1) V)
    (hAhat : Ahat.IsNonempty) (Gstar : UniformMultiHypergraph r V) (ε σ : ℝ) (α : Fin r → ℝ) :
    ∃ v : V, 0 < Ahat.vdeg v ∧
      ∀ u : V, 0 < Ahat.vdeg u →
        algObj Ahat Gstar ε σ α v ≤ algObj Ahat Gstar ε σ α u := by
  classical
  let elig : Finset V := Finset.univ.filter (fun v : V ↦ 0 < Ahat.vdeg v)
  have helig : elig.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hall : ∀ v : V, Ahat.vdeg v = 0 := by
      intro v
      by_contra hpos
      have hv : v ∈ elig := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.pos_of_ne_zero hpos⟩
      rw [h0] at hv
      exact Finset.notMem_empty v hv
    have hsum := Ahat.sum_vdeg
    simp only [hall, Finset.sum_const_zero] at hsum
    have hpos : 0 < (r + 1) * Ahat.numEdges := Nat.mul_pos (Nat.succ_pos r) hAhat
    omega
  rcases Finset.exists_min_image elig (algObj Ahat Gstar ε σ α) helig with ⟨v, hv, hmin⟩
  refine ⟨v, (Finset.mem_filter.mp hv).2, fun u hu ↦ ?_⟩
  exact hmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

/-- Canonical vertex `v_j` selected in step `(S2)`, depending only on `(A, Gstar, ε, σ, α)` (and
independent of `I`). -/
private noncomputable def algChooseVertex (hV : Nonempty V) (A : UniformMultiHypergraph (r + 1) V)
    (Gstar : UniformMultiHypergraph r V) (ε σ : ℝ) (α : Fin r → ℝ) : V :=
  by
    classical
    let Ahat := algPrune A ε
    exact if h : Ahat.IsNonempty then
      Classical.choose (algVertex_exists Ahat h Gstar ε σ α)
    else
      Classical.arbitrary V

private lemma algChooseVertex_spec (hV : Nonempty V) {A : UniformMultiHypergraph (r + 1) V}
    (hA : A.IsNonempty) (Gstar : UniformMultiHypergraph r V) {ε : ℝ} (hε_pos : 0 < ε)
    (hε1 : ε < 1) (σ : ℝ) (α : Fin r → ℝ) :
    let Ahat := algPrune A ε
    let v := algChooseVertex hV A Gstar ε σ α
    0 < Ahat.vdeg v ∧
      ∀ u : V, 0 < Ahat.vdeg u →
        algObj Ahat Gstar ε σ α v ≤ algObj Ahat Gstar ε σ α u := by
  classical
  have hAhat : (algPrune A ε).IsNonempty := algPrune_isNonempty hA hε_pos hε1
  dsimp only
  simp only [algChooseVertex, hAhat, ↓reduceDIte]
  exact Classical.choose_spec (algVertex_exists (algPrune A ε) hAhat Gstar ε σ α)

/-- One step `(S1)`–`(S4)` of the algorithm (freezing once `algStopCond` holds). -/
private noncomputable def algStep {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε : 0 < ε) (p σ : ℝ) (α : Fin r → ℝ) (I : Finset V) (j : ℕ)
    (st : AlgState r V) : AlgState r V :=
  by
    classical
    exact if algStopCond hG hε p st then
      st
    else
      let Ahat := algPrune st.A ε
      let v := algChooseVertex (nonempty_of_isNonempty hG) st.A st.Gstar ε σ α
      { A := st.A.deleteVert v
        Gstar := if v ∈ I then st.Gstar + Ahat.link v else st.Gstar
        L := if v ∈ I then insert j st.L else st.L }

/-- Execution trace `j ↦ (A^(j), Gstar^(j), L^(j))` of the algorithm on input `I`. -/
private noncomputable def algTrace {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) : ℕ → AlgState r V
  | 0 => ⟨algInitA hG hε_pos hε_lt, algInitGstar hG hε_pos, ∅⟩
  | j + 1 => algStep hG hε_pos p (algSigma hG hε_pos α) α I j
      (algTrace hG hε_pos hε_lt p α I j)

/-- Vertex queried at step `j` during execution on `I`. -/
noncomputable def algQuery {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) (j : ℕ) : V :=
  let st := algTrace hG hε_pos hε_lt p α I j
  algChooseVertex (nonempty_of_isNonempty hG) st.A st.Gstar ε (algSigma hG hε_pos α) α

/-- Pruned subhypergraph `gcA^(j)` at step `j`. -/
noncomputable def algAhat {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) (j : ℕ) : UniformMultiHypergraph (r + 1) V :=
  algPrune (algTrace hG hε_pos hε_lt p α I j).A ε

/-- Hypergraph `A^(j)` at step `j`. -/
noncomputable def algA {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) (j : ℕ) : UniformMultiHypergraph (r + 1) V :=
  (algTrace hG hε_pos hε_lt p α I j).A

/-- Seeded hypergraph `Gstar^(j)` at step `j`. -/
noncomputable def algGstarSeq {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) (j : ℕ) : UniformMultiHypergraph r V :=
  (algTrace hG hε_pos hε_lt p α I j).Gstar

section AlgTraceHelpers

variable {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
  {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)

private lemma algTrace_succ_of_stop (I : Finset V) {j : ℕ}
    (hstop : algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j)) :
    algTrace hG hε_pos hε_lt p α I (j + 1) = algTrace hG hε_pos hε_lt p α I j := by
  classical
  change algStep hG hε_pos p (algSigma hG hε_pos α) α I j
    (algTrace hG hε_pos hε_lt p α I j) = _
  simp only [algStep, hstop, ↓reduceIte]

private lemma algTrace_succ_of_not_stop (I : Finset V) {j : ℕ}
    (hnot : ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j)) :
    let st := algTrace hG hε_pos hε_lt p α I j
    let Ahat := algAhat hG hε_pos hε_lt p α I j
    let v := algQuery hG hε_pos hε_lt p α I j
    algTrace hG hε_pos hε_lt p α I (j + 1) =
      { A := st.A.deleteVert v
        Gstar := if v ∈ I then st.Gstar + Ahat.link v else st.Gstar
        L := if v ∈ I then insert j st.L else st.L } := by
  classical
  change algStep hG hε_pos p (algSigma hG hε_pos α) α I j
    (algTrace hG hε_pos hε_lt p α I j) = _
  simp only [algStep, hnot, ↓reduceIte]
  rfl

private lemma algTrace_step_mono_A (I : Finset V) (j : ℕ) :
    (algTrace hG hε_pos hε_lt p α I (j + 1)).A ≤ (algTrace hG hε_pos hε_lt p α I j).A := by
  by_cases hstop : algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j)
  · rw [algTrace_succ_of_stop hG hε_pos hε_lt p α I hstop]
  · rw [algTrace_succ_of_not_stop hG hε_pos hε_lt p α I hstop]
    exact UniformMultiHypergraph.deleteVert_le _ _

private lemma algTrace_A_le_of_le (I : Finset V) {i j : ℕ} (hij : i ≤ j) :
    (algTrace hG hε_pos hε_lt p α I j).A ≤ (algTrace hG hε_pos hε_lt p α I i).A := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (algTrace_step_mono_A hG hε_pos hε_lt p α I _).trans ih

private lemma algTrace_A_le_init (I : Finset V) (j : ℕ) :
    (algTrace hG hε_pos hε_lt p α I j).A ≤ algInitA hG hε_pos hε_lt :=
  algTrace_A_le_of_le hG hε_pos hε_lt p α I (Nat.zero_le j)

private lemma algTrace_A_le_scaled (I : Finset V) (j : ℕ) :
    (algTrace hG hε_pos hε_lt p α I j).A ≤ algScaledGraph hG hε_pos :=
  (algTrace_A_le_init hG hε_pos hε_lt p α I j).trans (algInitA_spec hG hε_pos hε_lt).1

private lemma algTrace_step_mono_Gstar (I : Finset V) (j : ℕ) :
    (algTrace hG hε_pos hε_lt p α I j).Gstar ≤
      (algTrace hG hε_pos hε_lt p α I (j + 1)).Gstar := by
  by_cases hstop : algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j)
  · rw [algTrace_succ_of_stop hG hε_pos hε_lt p α I hstop]
  · rw [algTrace_succ_of_not_stop hG hε_pos hε_lt p α I hstop]
    dsimp only
    split_ifs
    · exact UniformMultiHypergraph.le_add_right _ _
    · exact le_rfl

private lemma algTrace_Gstar_le_of_le (I : Finset V) {i j : ℕ} (hij : i ≤ j) :
    (algTrace hG hε_pos hε_lt p α I i).Gstar ≤ (algTrace hG hε_pos hε_lt p α I j).Gstar := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (algTrace_step_mono_Gstar hG hε_pos hε_lt p α I _)

private lemma algTrace_initGstar_le (I : Finset V) (j : ℕ) :
    algInitGstar hG hε_pos ≤ (algTrace hG hε_pos hε_lt p α I j).Gstar :=
  algTrace_Gstar_le_of_le hG hε_pos hε_lt p α I (Nat.zero_le j)

private lemma algTrace_Gstar_isNonempty (I : Finset V) (j : ℕ) :
    (algTrace hG hε_pos hε_lt p α I j).Gstar.IsNonempty :=
  lt_of_lt_of_le (algInitGstar_isNonempty hG hε_pos)
    (UniformMultiHypergraph.numEdges_mono (algTrace_initGstar_le hG hε_pos hε_lt p α I j))

private lemma algTrace_eq_of_stop (I : Finset V) {i j : ℕ} (hij : i ≤ j)
    (hstop : algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I i)) :
    algTrace hG hε_pos hε_lt p α I j = algTrace hG hε_pos hε_lt p α I i := by
  induction hij with
  | refl => rfl
  | @step m _ ih =>
    rw [algTrace_succ_of_stop hG hε_pos hε_lt p α I (ih.symm ▸ hstop), ih]

private lemma algTrace_not_stop_of_le (I : Finset V) {i j : ℕ} (hij : i ≤ j)
    (hnot : ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j)) :
    ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I i) := fun hstop ↦
  hnot (by rw [algTrace_eq_of_stop hG hε_pos hε_lt p α I hij hstop]; exact hstop)

private lemma algTrace_A_isNonempty_of_not_stop (I : Finset V) {j : ℕ}
    (hnot : ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j)) :
    (algTrace hG hε_pos hε_lt p α I j).A.IsNonempty := by
  rw [algStopCond, not_or, not_lt] at hnot
  have hε9 : ε < 1 / 9 := eps_lt_one_ninth hε_pos hε_lt
  have he_pos : (0 : ℝ) < ((algScaledGraph hG hε_pos).numEdges : ℝ) :=
    (algScaledGraph hG hε_pos).numEdges_cast_pos (algScaledGraph_isNonempty hG hε_pos)
  exact_mod_cast lt_of_lt_of_le (mul_pos (by linarith) he_pos) hnot.2

private lemma algTrace_vdeg_zero_of_lt (I : Finset V) {i j : ℕ} (hij : i < j)
    (hnot : ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j)) :
    (algTrace hG hε_pos hε_lt p α I j).A.vdeg (algQuery hG hε_pos hε_lt p α I i) = 0 := by
  have hnot_i := algTrace_not_stop_of_le hG hε_pos hε_lt p α I (le_of_lt hij) hnot
  have hstep : (algTrace hG hε_pos hε_lt p α I (i + 1)).A =
      (algTrace hG hε_pos hε_lt p α I i).A.deleteVert (algQuery hG hε_pos hε_lt p α I i) := by
    rw [algTrace_succ_of_not_stop hG hε_pos hε_lt p α I hnot_i]
  have hle := UniformMultiHypergraph.vdeg_mono
    (algTrace_A_le_of_le hG hε_pos hε_lt p α I hij) (algQuery hG hε_pos hε_lt p α I i)
  rw [hstep, UniformMultiHypergraph.deleteVert_vdeg_self] at hle
  omega

private lemma algTrace_query_vdeg_pos (I : Finset V) {j : ℕ}
    (hnot : ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j)) :
    0 < (algAhat hG hε_pos hε_lt p α I j).vdeg (algQuery hG hε_pos hε_lt p α I j) ∧
      0 < (algTrace hG hε_pos hε_lt p α I j).A.vdeg (algQuery hG hε_pos hε_lt p α I j) := by
  have hA := algTrace_A_isNonempty_of_not_stop hG hε_pos hε_lt p α I hnot
  have hε9 : ε < 1 / 9 := eps_lt_one_ninth hε_pos hε_lt
  have hspec := algChooseVertex_spec (nonempty_of_isNonempty hG) hA
    (algTrace hG hε_pos hε_lt p α I j).Gstar hε_pos (by linarith) (algSigma hG hε_pos α) α
  have hle := UniformMultiHypergraph.vdeg_mono (algPrune_spec hA hε_pos).1
    (algQuery hG hε_pos hε_lt p α I j)
  exact ⟨hspec.1, lt_of_lt_of_le hspec.1 hle⟩

private lemma algTrace_query_inj (I : Finset V) {i j : ℕ}
    (hi : ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I i))
    (hj : ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j))
    (heq : algQuery hG hε_pos hε_lt p α I i = algQuery hG hε_pos hε_lt p α I j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hz := algTrace_vdeg_zero_of_lt hG hε_pos hε_lt p α I hlt hj
    have hp := (algTrace_query_vdeg_pos hG hε_pos hε_lt p α I hj).2
    rw [← heq] at hp; omega
  · rfl
  · have hz := algTrace_vdeg_zero_of_lt hG hε_pos hε_lt p α I hgt hi
    have hp := (algTrace_query_vdeg_pos hG hε_pos hε_lt p α I hi).2
    rw [heq] at hp; omega

private lemma algTrace_stop_at_card (I : Finset V) :
    algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I (Fintype.card V)) := by
  by_contra hnot
  let q := algQuery hG hε_pos hε_lt p α I
  have hinj : Set.InjOn q (Finset.range (Fintype.card V + 1) : Set ℕ) := by
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact algTrace_query_inj hG hε_pos hε_lt p α I
      (algTrace_not_stop_of_le hG hε_pos hε_lt p α I (Nat.le_of_lt_succ hi) hnot)
      (algTrace_not_stop_of_le hG hε_pos hε_lt p α I (Nat.le_of_lt_succ hj) hnot) heq
  have hcard_eq := Finset.card_image_of_injOn hinj
  rw [Finset.card_range] at hcard_eq
  have hle := Finset.card_le_univ ((Finset.range (Fintype.card V + 1)).image q)
  omega

private lemma algStop_exists (I : Finset V) :
    ∃ j : ℕ, algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j) :=
  ⟨Fintype.card V, algTrace_stop_at_card hG hε_pos hε_lt p α I⟩

end AlgTraceHelpers

/-- Stopping iteration `J` (Section 4.5). -/
noncomputable def algStopStep {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) : ℕ :=
  by
    classical
    exact Nat.find (algStop_exists hG hε_pos hε_lt p α I)

/-- Output index set `L` (Section 4.5). -/
noncomputable def algOutL {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) : Finset ℕ :=
  (algTrace hG hε_pos hε_lt p α I (algStopStep hG hε_pos hε_lt p α I)).L

/-- Output fingerprint set `S_I = {v_j : j ∈ L}` (eq. (8)). -/
noncomputable def algFingerprint {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) : Finset V :=
  (algOutL hG hε_pos hε_lt p α I).image (algQuery hG hε_pos hε_lt p α I)

lemma algFingerprint_def {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) :
    algFingerprint hG hε_pos hε_lt p α I =
      (algOutL hG hε_pos hε_lt p α I).image (algQuery hG hε_pos hε_lt p α I) := by rfl

/-- Output residual `(r + 1)`-uniform hypergraph `A = A^(J)` (Section 4.5). -/
noncomputable def algOutA {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) : UniformMultiHypergraph (r + 1) V :=
  (algTrace hG hε_pos hε_lt p α I (algStopStep hG hε_pos hε_lt p α I)).A

/-- Output `r`-uniform hypergraph `Gstar = Gstar^(J) - Gstar^(0)` (Section 4.5). -/
noncomputable def algOutGstar {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) : UniformMultiHypergraph r V :=
  (algTrace hG hε_pos hε_lt p α I (algStopStep hG hε_pos hε_lt p α I)).Gstar -
    algInitGstar hG hε_pos

section AlgOutHelpers

variable {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
  {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)

private lemma algStopStep_spec (I : Finset V) :
    algStopCond hG hε_pos p
      (algTrace hG hε_pos hε_lt p α I (algStopStep hG hε_pos hε_lt p α I)) := by
  classical
  exact Nat.find_spec (algStop_exists hG hε_pos hε_lt p α I)

private lemma algStopStep_min (I : Finset V) {j : ℕ}
    (hj : j < algStopStep hG hε_pos hε_lt p α I) :
    ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j) := by
  classical
  exact Nat.find_min (algStop_exists hG hε_pos hε_lt p α I) hj

private lemma algStopStep_le_card (I : Finset V) :
    algStopStep hG hε_pos hε_lt p α I ≤ Fintype.card V := by
  classical
  exact Nat.find_le (algTrace_stop_at_card hG hε_pos hε_lt p α I)

@[simp]
lemma algGstarSeq_zero (I : Finset V) :
    algGstarSeq hG hε_pos hε_lt p α I 0 = algInitGstar hG hε_pos := by rfl

lemma algGstarSeq_succ_of_lt (I : Finset V) {j : ℕ}
    (hj : j < algStopStep hG hε_pos hε_lt p α I) :
    algGstarSeq hG hε_pos hε_lt p α I (j + 1) =
      if algQuery hG hε_pos hε_lt p α I j ∈ I then
        algGstarSeq hG hε_pos hε_lt p α I j +
          (algAhat hG hε_pos hε_lt p α I j).link (algQuery hG hε_pos hε_lt p α I j)
      else algGstarSeq hG hε_pos hε_lt p α I j := by
  have hnot := algStopStep_min hG hε_pos hε_lt p α I hj
  simp only [algGstarSeq, algTrace_succ_of_not_stop hG hε_pos hε_lt p α I hnot]

lemma algInitGstar_le_algGstarSeq (I : Finset V) (j : ℕ) :
    algInitGstar hG hε_pos ≤ algGstarSeq hG hε_pos hε_lt p α I j :=
  algTrace_initGstar_le hG hε_pos hε_lt p α I j

lemma algGstarSeq_isNonempty (I : Finset V) (j : ℕ) :
    (algGstarSeq hG hε_pos hε_lt p α I j).IsNonempty :=
  algTrace_Gstar_isNonempty hG hε_pos hε_lt p α I j

lemma algAhat_le_scaled_of_lt (I : Finset V) {j : ℕ}
    (hj : j < algStopStep hG hε_pos hε_lt p α I) :
    algAhat hG hε_pos hε_lt p α I j ≤ algScaledGraph hG hε_pos := by
  have hnot := algStopStep_min hG hε_pos hε_lt p α I hj
  have hA := algTrace_A_isNonempty_of_not_stop hG hε_pos hε_lt p α I hnot
  exact (algPrune_spec hA hε_pos).1.trans (algTrace_A_le_scaled hG hε_pos hε_lt p α I j)

lemma algAhat_isNonempty_of_lt (I : Finset V) {j : ℕ}
    (hj : j < algStopStep hG hε_pos hε_lt p α I) :
    (algAhat hG hε_pos hε_lt p α I j).IsNonempty := by
  have hnot := algStopStep_min hG hε_pos hε_lt p α I hj
  have hA := algTrace_A_isNonempty_of_not_stop hG hε_pos hε_lt p α I hnot
  have hε9 := eps_lt_one_ninth hε_pos hε_lt
  exact algPrune_isNonempty hA hε_pos (by linarith)

lemma algAhat_numEdges_ge_of_lt (I : Finset V) {j : ℕ}
    (hj : j < algStopStep hG hε_pos hε_lt p α I) :
    (1 - ε) * (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) ≤
      ((algAhat hG hε_pos hε_lt p α I j).numEdges : ℝ) := by
  have hnot := algStopStep_min hG hε_pos hε_lt p α I hj
  have hAj_ne := algTrace_A_isNonempty_of_not_stop hG hε_pos hε_lt p α I hnot
  have hε9 := eps_lt_one_ninth hε_pos hε_lt
  have h1 := (algPrune_spec hAj_ne hε_pos).2.1
  have h2 : (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) ≤
      ((algTrace hG hε_pos hε_lt p α I j).A.numEdges : ℝ) := by
    rw [algStopCond, not_or, not_lt] at hnot; exact hnot.2
  calc (1 - ε) * (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ)
      = (1 - ε) * ((1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ)) := by ring
    _ ≤ (1 - ε) * ((algTrace hG hε_pos hε_lt p α I j).A.numEdges : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ ((algAhat hG hε_pos hε_lt p α I j).numEdges : ℝ) := h1

lemma algAhat_vdeg_le_of_lt (I : Finset V) {j : ℕ}
    (hj : j < algStopStep hG hε_pos hε_lt p α I) (v : V) :
    ((algAhat hG hε_pos hε_lt p α I j).vdeg v : ℝ) ≤
      (((r : ℝ) + 1) / ε) * (algScaledGraph hG hε_pos).hatDelta 1 := by
  have hnot := algStopStep_min hG hε_pos hε_lt p α I hj
  have hAj_ne := algTrace_A_isNonempty_of_not_stop hG hε_pos hε_lt p α I hnot
  have hAhat_init : algAhat hG hε_pos hε_lt p α I j ≤ algInitA hG hε_pos hε_lt :=
    (algPrune_spec hAj_ne hε_pos).1.trans (algTrace_A_le_init hG hε_pos hε_lt p α I j)
  have hv1 : ((algAhat hG hε_pos hε_lt p α I j).vdeg v : ℝ) ≤
      ((algInitA hG hε_pos hε_lt).maxDeg 1 : ℝ) := by
    exact_mod_cast (UniformMultiHypergraph.vdeg_mono hAhat_init v).trans
      ((algInitA hG hε_pos hε_lt).vdeg_le_maxDeg_one v)
  exact hv1.trans (algInitA_spec hG hε_pos hε_lt).2.2

lemma algQuery_obj_le_of_lt (I : Finset V) {j : ℕ}
    (hj : j < algStopStep hG hε_pos hε_lt p α I) {u : V}
    (hu : 0 < (algAhat hG hε_pos hε_lt p α I j).vdeg u) :
    algObj (algAhat hG hε_pos hε_lt p α I j) (algGstarSeq hG hε_pos hε_lt p α I j) ε
        (algSigma hG hε_pos α) α (algQuery hG hε_pos hε_lt p α I j) ≤
      algObj (algAhat hG hε_pos hε_lt p α I j) (algGstarSeq hG hε_pos hε_lt p α I j) ε
        (algSigma hG hε_pos α) α u := by
  have hnot := algStopStep_min hG hε_pos hε_lt p α I hj
  have hAj_ne := algTrace_A_isNonempty_of_not_stop hG hε_pos hε_lt p α I hnot
  have hε9 := eps_lt_one_ninth hε_pos hε_lt
  exact (algChooseVertex_spec (nonempty_of_isNonempty hG) hAj_ne
    (algTrace hG hε_pos hε_lt p α I j).Gstar hε_pos (by linarith) (algSigma hG hε_pos α) α).2 u hu

lemma algOutGstar_le_stop (I : Finset V) :
    algOutGstar hG hε_pos hε_lt p α I ≤
      algGstarSeq hG hε_pos hε_lt p α I (algStopStep hG hε_pos hε_lt p α I) :=
  UniformMultiHypergraph.sub_le _ _

lemma algGstarSeq_stop_numEdges (I : Finset V) :
    ((algGstarSeq hG hε_pos hε_lt p α I (algStopStep hG hε_pos hε_lt p α I)).numEdges : ℝ) =
      ((algOutGstar hG hε_pos hε_lt p α I).numEdges : ℝ) +
        ((algInitGstar hG hε_pos).numEdges : ℝ) := by
  have hle := algTrace_initGstar_le hG hε_pos hε_lt p α I (algStopStep hG hε_pos hε_lt p α I)
  have hadd : algInitGstar hG hε_pos + algOutGstar hG hε_pos hε_lt p α I =
      algGstarSeq hG hε_pos hε_lt p α I (algStopStep hG hε_pos hε_lt p α I) :=
    UniformMultiHypergraph.add_sub_cancel_of_le hle
  have hnum := congr_arg (fun H ↦ (H.numEdges : ℝ)) hadd
  simp only [UniformMultiHypergraph.numEdges_add, Nat.cast_add] at hnum
  linarith

private lemma algTrace_lt_stop_of_not_stop (I : Finset V) {k : ℕ}
    (hnot : ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I k)) :
    k < algStopStep hG hε_pos hε_lt p α I := by
  by_contra hge
  rw [not_lt] at hge
  have heq := algTrace_eq_of_stop hG hε_pos hε_lt p α I hge
    (algStopStep_spec hG hε_pos hε_lt p α I)
  exact hnot (by rw [heq]; exact algStopStep_spec hG hε_pos hε_lt p α I)

private lemma algTrace_L_eq (I : Finset V) :
    ∀ j ≤ algStopStep hG hε_pos hε_lt p α I,
      (algTrace hG hε_pos hε_lt p α I j).L =
        (Finset.range j).filter (fun i ↦ algQuery hG hε_pos hε_lt p α I i ∈ I) := by
  classical
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hlt := Nat.lt_of_succ_le hj
    have hnot := algStopStep_min hG hε_pos hε_lt p α I hlt
    have hstep : (algTrace hG hε_pos hε_lt p α I (j + 1)).L =
        if algQuery hG hε_pos hε_lt p α I j ∈ I then
          insert j (algTrace hG hε_pos hε_lt p α I j).L
        else (algTrace hG hε_pos hε_lt p α I j).L := by
      rw [algTrace_succ_of_not_stop hG hε_pos hε_lt p α I hnot]
    rw [hstep, ih (le_of_lt hlt), Finset.range_add_one, Finset.filter_insert]

private lemma algTrace_L_card_le (I : Finset V) (j : ℕ) :
    (algTrace hG hε_pos hε_lt p α I j).L.card ≤ algB V ε p := by
  classical
  induction j with
  | zero => simp [algTrace]
  | succ j ih =>
    by_cases hstop : algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j)
    · rw [algTrace_succ_of_stop hG hε_pos hε_lt p α I hstop]; exact ih
    · rw [algTrace_succ_of_not_stop hG hε_pos hε_lt p α I hstop]
      dsimp only
      split_ifs
      · have hne : (algTrace hG hε_pos hε_lt p α I j).L.card ≠ algB V ε p := fun heq ↦
          hstop (Or.inl heq)
        exact (Finset.card_insert_le _ _).trans (lt_of_le_of_ne ih hne)
      · exact ih

omit [Fintype V] [DecidableEq V] in
private lemma add_sub_assoc_of_le {H0 H1 H2 : UniformMultiHypergraph r V} (h : H0 ≤ H1) :
    (H1 + H2) - H0 = (H1 - H0) + H2 := by
  ext e
  simp only [UniformMultiHypergraph.sub_mult, UniformMultiHypergraph.add_mult]
  have he := h e; omega

private lemma algTrace_Gstar_sub_indep {I : Finset V} (hI : G.IsIndep I) (j : ℕ) :
    ((algTrace hG hε_pos hε_lt p α I j).Gstar - algInitGstar hG hε_pos).IsIndep I := by
  classical
  induction j with
  | zero =>
    have h0 : (algTrace hG hε_pos hε_lt p α I 0).Gstar - algInitGstar hG hε_pos = 0 := by
      ext e; simp [algTrace]
    rw [h0]
    intro e he; simp at he
  | succ j ih =>
    have hle := algTrace_initGstar_le hG hε_pos hε_lt p α I j
    by_cases hstop : algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I j)
    · rw [algTrace_succ_of_stop hG hε_pos hε_lt p α I hstop]; exact ih
    · rw [algTrace_succ_of_not_stop hG hε_pos hε_lt p α I hstop]
      dsimp only
      split_ifs with hmem
      · rw [add_sub_assoc_of_le hle, UniformMultiHypergraph.isIndep_add_iff]
        refine ⟨ih, ?_⟩
        have hA := algTrace_A_isNonempty_of_not_stop hG hε_pos hε_lt p α I hstop
        have hAhat_le : algAhat hG hε_pos hε_lt p α I j ≤ algScaledGraph hG hε_pos :=
          (algPrune_spec hA hε_pos).1.trans (algTrace_A_le_scaled hG hε_pos hε_lt p α I j)
        have hscaled_indep : (algScaledGraph hG hε_pos).IsIndep I := by
          rw [algScaledGraph, UniformMultiHypergraph.isIndep_smul_iff (algScale_spec hG hε_pos).1]
          exact hI
        exact (hscaled_indep.anti hAhat_le).link hmem
      · exact ih

/-- Every fingerprint `S_I` is a subset of `I` (eq. (8)). -/
lemma algFingerprint_subset (I : Finset V) :
    algFingerprint hG hε_pos hε_lt p α I ⊆ I := by
  intro u hu
  rw [algFingerprint_def, Finset.mem_image] at hu
  rcases hu with ⟨j, hj, rfl⟩
  rw [algOutL, algTrace_L_eq hG hε_pos hε_lt p α I _ le_rfl, Finset.mem_filter] at hj
  exact hj.2

/-- Upper bound `|S_I| ≤ b` on the fingerprint cardinality (eq. (8)). -/
lemma algFingerprint_card_le (I : Finset V) :
    (algFingerprint hG hε_pos hε_lt p α I).card ≤ algB V ε p :=
  Finset.card_image_le.trans (algTrace_L_card_le hG hε_pos hε_lt p α I _)

end AlgOutHelpers

/-! ### 3. Basic Properties and Consistency (Section 4.6) -/

/-- Basic properties of the algorithm (Observation 4.7): queried vertices
`v_0, ..., v_{J-1}` are distinct, `J ≤ |V|`, `I` is independent in `Gstar`, `|S_I| ≤ b`,
and `L = {j < J | v_j ∈ I}`. -/
theorem obs_algorithm_basic_properties {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    {I : Finset V} (hI : G.IsIndep I) :
    let J := algStopStep hG hε_pos hε_lt p α I
    let v := algQuery hG hε_pos hε_lt p α I
    let L := algOutL hG hε_pos hε_lt p α I
    let S_I := algFingerprint hG hε_pos hε_lt p α I
    let Gstar := algOutGstar hG hε_pos hε_lt p α I
    J ≤ Fintype.card V ∧
      (∀ i j : ℕ, i < J → j < J → v i = v j → i = j) ∧
      Gstar.IsIndep I ∧
      L = (Finset.range J).filter (fun j ↦ v j ∈ I) ∧
      S_I.card ≤ algB V ε p := by
  refine ⟨algStopStep_le_card hG hε_pos hε_lt p α I, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj heq
    exact algTrace_query_inj hG hε_pos hε_lt p α I
      (algStopStep_min hG hε_pos hε_lt p α I hi)
      (algStopStep_min hG hε_pos hε_lt p α I hj) heq
  · exact algTrace_Gstar_sub_indep hG hε_pos hε_lt p α hI _
  · exact algTrace_L_eq hG hε_pos hε_lt p α I _ le_rfl
  · exact algFingerprint_card_le hG hε_pos hε_lt p α I

section ConsistencyHelpers

variable {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
  {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)

private lemma mem_algOutL_iff {I : Finset V} {k : ℕ}
    (hk : k < algStopStep hG hε_pos hε_lt p α I) :
    k ∈ algOutL hG hε_pos hε_lt p α I ↔ algQuery hG hε_pos hε_lt p α I k ∈ I := by
  rw [algOutL, algTrace_L_eq hG hε_pos hε_lt p α I _ le_rfl, Finset.mem_filter, Finset.mem_range]
  exact and_iff_right hk

private lemma algTrace_eq_of_L_prefix_eq {I I' : Finset V} {j : ℕ}
    (hpref : ∀ i < j,
      (i ∈ algOutL hG hε_pos hε_lt p α I ↔ i ∈ algOutL hG hε_pos hε_lt p α I')) :
    ∀ k ≤ j, algTrace hG hε_pos hε_lt p α I k = algTrace hG hε_pos hε_lt p α I' k := by
  classical
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkj : k < j := Nat.lt_of_succ_le hk
    have ihk := ih (le_of_lt hkj)
    by_cases hstop : algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I k)
    · have hstop' : algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I' k) := ihk ▸ hstop
      rw [algTrace_succ_of_stop hG hε_pos hε_lt p α I hstop,
        algTrace_succ_of_stop hG hε_pos hε_lt p α I' hstop', ihk]
    · have hstop' : ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I' k) :=
        ihk ▸ hstop
      rw [algTrace_succ_of_not_stop hG hε_pos hε_lt p α I hstop,
        algTrace_succ_of_not_stop hG hε_pos hε_lt p α I' hstop']
      have hk_J := algTrace_lt_stop_of_not_stop hG hε_pos hε_lt p α I hstop
      have hk_J' := algTrace_lt_stop_of_not_stop hG hε_pos hε_lt p α I' hstop'
      have hq : algQuery hG hε_pos hε_lt p α I k = algQuery hG hε_pos hε_lt p α I' k := by
        simp only [algQuery, ihk]
      have hAhat : algAhat hG hε_pos hε_lt p α I k = algAhat hG hε_pos hε_lt p α I' k := by
        simp only [algAhat, ihk]
      have hmem_iff : algQuery hG hε_pos hε_lt p α I k ∈ I ↔
          algQuery hG hε_pos hε_lt p α I' k ∈ I' := by
        have hiff := hpref k hkj
        rwa [mem_algOutL_iff hG hε_pos hε_lt p α hk_J,
          mem_algOutL_iff hG hε_pos hε_lt p α hk_J'] at hiff
      by_cases hmem : algQuery hG hε_pos hε_lt p α I k ∈ I
      · have hmem' := hmem_iff.mp hmem
        simp only [hmem, hmem', ↓reduceIte]; rw [ihk, hq, hAhat]
      · have hmem' : algQuery hG hε_pos hε_lt p α I' k ∉ I' := fun h ↦ hmem (hmem_iff.mpr h)
        simp only [hmem, hmem', ↓reduceIte]; rw [ihk, hq]

private lemma not_S_subset_of_min_diff {I I' : Finset V} {j : ℕ}
    (hpref : ∀ i < j,
      (i ∈ algOutL hG hε_pos hε_lt p α I ↔ i ∈ algOutL hG hε_pos hε_lt p α I'))
    (hj1 : j ∈ algOutL hG hε_pos hε_lt p α I) (hj2 : j ∉ algOutL hG hε_pos hε_lt p α I') :
    ¬ algFingerprint hG hε_pos hε_lt p α I ⊆ I' := by
  intro hsub
  have htr := algTrace_eq_of_L_prefix_eq hG hε_pos hε_lt p α hpref j le_rfl
  have hj_lt : j < algStopStep hG hε_pos hε_lt p α I := by
    rw [algOutL, algTrace_L_eq hG hε_pos hε_lt p α I _ le_rfl, Finset.mem_filter,
      Finset.mem_range] at hj1
    exact hj1.1
  have hnot : ¬ algStopCond hG hε_pos p (algTrace hG hε_pos hε_lt p α I' j) :=
    htr ▸ algStopStep_min hG hε_pos hε_lt p α I hj_lt
  have hj_lt' := algTrace_lt_stop_of_not_stop hG hε_pos hε_lt p α I' hnot
  have hq : algQuery hG hε_pos hε_lt p α I j = algQuery hG hε_pos hε_lt p α I' j := by
    simp only [algQuery, htr]
  have hv_I' : algQuery hG hε_pos hε_lt p α I' j ∈ I' :=
    hq ▸ hsub (Finset.mem_image_of_mem _ hj1)
  exact hj2 ((mem_algOutL_iff hG hε_pos hε_lt p α hj_lt').mpr hv_I')

end ConsistencyHelpers

/-- Observation on algorithm consistency (Observation 4.8): if two inputs `I`
and `I'` yield the same set `L`, then `J`, `Gstar`, `A`, and the query sequence `v_0, ..., v_{J-1}`
are identical. -/
theorem obs_algorithm_consistency {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    {I I' : Finset V} (hL : algOutL hG hε_pos hε_lt p α I = algOutL hG hε_pos hε_lt p α I') :
    algStopStep hG hε_pos hε_lt p α I = algStopStep hG hε_pos hε_lt p α I' ∧
      algOutGstar hG hε_pos hε_lt p α I = algOutGstar hG hε_pos hε_lt p α I' ∧
      algOutA hG hε_pos hε_lt p α I = algOutA hG hε_pos hε_lt p α I' ∧
      ∀ j : ℕ, algQuery hG hε_pos hε_lt p α I j = algQuery hG hε_pos hε_lt p α I' j := by
  have htr : ∀ j : ℕ, algTrace hG hε_pos hε_lt p α I j = algTrace hG hε_pos hε_lt p α I' j :=
    fun j ↦ algTrace_eq_of_L_prefix_eq hG hε_pos hε_lt p α (fun i _ ↦ by rw [hL]) j le_rfl
  have hJ : algStopStep hG hε_pos hε_lt p α I = algStopStep hG hε_pos hε_lt p α I' := by
    classical
    simp only [algStopStep, htr]
  exact ⟨hJ, by simp only [algOutGstar, hJ, htr], by simp only [algOutA, hJ, htr],
    fun j ↦ by simp only [algQuery, htr]⟩

/-- Greedy consistency property (Lemma 4.9): if `S_I ⊆ I'` and `S_{I'} ⊆ I`,
then the algorithm outputs the same index set `L` (and hence the same `S_I`, `J`, `Gstar`, `A`, and
queried vertices) for `I` and `I'`. -/
theorem lemma_S_greedy_property {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    {I I' : Finset V}
    (h1 : algFingerprint hG hε_pos hε_lt p α I ⊆ I')
    (h2 : algFingerprint hG hε_pos hε_lt p α I' ⊆ I) :
    algOutL hG hε_pos hε_lt p α I = algOutL hG hε_pos hε_lt p α I' := by
  by_contra hne
  let L1 := algOutL hG hε_pos hε_lt p α I
  let L2 := algOutL hG hε_pos hε_lt p α I'
  let D : Finset ℕ := (L1 \ L2) ∪ (L2 \ L1)
  have hD : D.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hne; ext x
    have hx : x ∉ D := by rw [h0]; exact Finset.notMem_empty x
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hx
    exact ⟨fun hx1 ↦ hx.1 hx1, fun hx2 ↦ hx.2 hx2⟩
  let j := D.min' hD
  have hjD : j ∈ D := Finset.min'_mem D hD
  have hpref : ∀ i < j, (i ∈ L1 ↔ i ∈ L2) := by
    intro i hij
    have hiD : i ∉ D := fun hi ↦ absurd (Finset.min'_le D i hi) (not_le.mpr hij)
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hiD
    exact ⟨fun h ↦ hiD.1 h, fun h ↦ hiD.2 h⟩
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hjD
  rcases hjD with ⟨hj1, hj2⟩ | ⟨hj2, hj1⟩
  · exact not_S_subset_of_min_diff hG hε_pos hε_lt p α hpref hj1 hj2 h1
  · exact not_S_subset_of_min_diff hG hε_pos hε_lt p α (fun i hi ↦ (hpref i hi).symm) hj2 hj1 h2

/-- Fingerprint consistency corollary: if `S_I ⊆ I'` and `S_{I'} ⊆ I`, then `S_I = S_{I'}` and the
algorithm outputs `L`, `J`, `Gstar`, `A`, and `algQuery` are identical on `I` and `I'`. -/
lemma algFingerprint_consistency {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    {I I' : Finset V}
    (h1 : algFingerprint hG hε_pos hε_lt p α I ⊆ I')
    (h2 : algFingerprint hG hε_pos hε_lt p α I' ⊆ I) :
    algFingerprint hG hε_pos hε_lt p α I = algFingerprint hG hε_pos hε_lt p α I' ∧
      algStopStep hG hε_pos hε_lt p α I = algStopStep hG hε_pos hε_lt p α I' ∧
      algOutGstar hG hε_pos hε_lt p α I = algOutGstar hG hε_pos hε_lt p α I' ∧
      algOutA hG hε_pos hε_lt p α I = algOutA hG hε_pos hε_lt p α I' ∧
      algQuery hG hε_pos hε_lt p α I = algQuery hG hε_pos hε_lt p α I' := by
  have hL := lemma_S_greedy_property hG hε_pos hε_lt p α h1 h2
  have hcons := obs_algorithm_consistency hG hε_pos hε_lt p α hL
  have hq : algQuery hG hε_pos hε_lt p α I = algQuery hG hε_pos hε_lt p α I' :=
    funext hcons.2.2.2
  refine ⟨?_, hcons.1, hcons.2.1, hcons.2.2.1, hq⟩
  rw [algFingerprint_def, algFingerprint_def, hL, hq]

/-! ### 4. Edge-Count Dichotomy (Section 4.8) -/

private lemma algTrace_numEdges_loss {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) :
    ∀ j ≤ algStopStep hG hε_pos hε_lt p α I,
      ((algInitA hG hε_pos hε_lt).numEdges : ℝ) -
          ((algTrace hG hε_pos hε_lt p α I j).A.numEdges : ℝ) ≤
        (j : ℝ) * ((algInitA hG hε_pos hε_lt).maxDeg 1 : ℝ) := by
  intro j
  induction j with
  | zero => intro _; simp [algTrace]
  | succ j ih =>
    intro hj
    have hlt := Nat.lt_of_succ_le hj
    have hnot := algStopStep_min hG hε_pos hε_lt p α I hlt
    have hstep : (algTrace hG hε_pos hε_lt p α I (j + 1)).A =
        (algTrace hG hε_pos hε_lt p α I j).A.deleteVert (algQuery hG hε_pos hε_lt p α I j) := by
      rw [algTrace_succ_of_not_stop hG hε_pos hε_lt p α I hnot]
    have hdel : ((algTrace hG hε_pos hε_lt p α I (j + 1)).A.numEdges : ℝ) +
        ((algTrace hG hε_pos hε_lt p α I j).A.vdeg (algQuery hG hε_pos hε_lt p α I j) : ℝ) =
        ((algTrace hG hε_pos hε_lt p α I j).A.numEdges : ℝ) := by
      rw [hstep]
      exact_mod_cast (algTrace hG hε_pos hε_lt p α I j).A.numEdges_deleteVert _
    have hdeg_le : ((algTrace hG hε_pos hε_lt p α I j).A.vdeg
          (algQuery hG hε_pos hε_lt p α I j) : ℝ) ≤
        ((algInitA hG hε_pos hε_lt).maxDeg 1 : ℝ) := by
      exact_mod_cast (UniformMultiHypergraph.vdeg_mono
        (algTrace_A_le_init hG hε_pos hε_lt p α I j) _).trans
        ((algInitA hG hε_pos hε_lt).vdeg_le_maxDeg_one _)
    have ihj := ih (le_of_lt hlt)
    push_cast
    linarith

/-- Lower bound on the stopping time when few edges remain in `A`
(Lemma 4.13). -/
theorem lemma_few_edges_left {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    {I : Finset V}
    (hA : ((algOutA hG hε_pos hε_lt p α I).numEdges : ℝ) <
      (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ)) :
    (ε ^ 2 / ((r : ℝ) + 1) ^ 2) * ((algScaledGraph hG hε_pos).degMeasureNormSq 1)⁻¹ ≤
      (algStopStep hG hε_pos hε_lt p α I : ℝ) := by
  have hloss := algTrace_numEdges_loss hG hε_pos hε_lt p α I _ le_rfl
  change ((algInitA hG hε_pos hε_lt).numEdges : ℝ) -
      ((algOutA hG hε_pos hε_lt p α I).numEdges : ℝ) ≤ _ at hloss
  have hinit := algInitA_spec hG hε_pos hε_lt
  have hG'_pos : (0 : ℝ) < ((algScaledGraph hG hε_pos).numEdges : ℝ) :=
    (algScaledGraph hG hε_pos).numEdges_cast_pos (algScaledGraph_isNonempty hG hε_pos)
  have hnorm_pos : (0 : ℝ) < (algScaledGraph hG hε_pos).degMeasureNormSq 1 := by
    have hlow := (fact_codegree_measure_norm_bounds (algScaledGraph_isNonempty hG hε_pos)
      (by omega : 1 ≤ r + 1)).1
    have hch : (0 : ℝ) < ((r + 1).choose 1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega : 1 ≤ r + 1))
    exact lt_of_lt_of_le (lt_of_lt_of_le (div_pos one_pos (mul_pos hch hG'_pos))
      (le_max_right _ _)) hlow
  have hdel : (algScaledGraph hG hε_pos).hatDelta 1 =
      ((r : ℝ) + 1) * ((algScaledGraph hG hε_pos).numEdges : ℝ) *
        (algScaledGraph hG hε_pos).degMeasureNormSq 1 := by
    rw [UniformMultiHypergraph.hatDelta_def]
    push_cast
    ring
  have hJ_mul : ε * ((algScaledGraph hG hε_pos).numEdges : ℝ) <
      (algStopStep hG hε_pos hε_lt p α I : ℝ) *
        ((((r : ℝ) + 1) ^ 2 / ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) *
          (algScaledGraph hG hε_pos).degMeasureNormSq 1) := by
    have h1 : ε * ((algScaledGraph hG hε_pos).numEdges : ℝ) <
        ((algInitA hG hε_pos hε_lt).numEdges : ℝ) -
          ((algOutA hG hε_pos hε_lt p α I).numEdges : ℝ) := by linarith [hinit.2.1, hA]
    have h2 : (algStopStep hG hε_pos hε_lt p α I : ℝ) *
          ((algInitA hG hε_pos hε_lt).maxDeg 1 : ℝ) ≤
        (algStopStep hG hε_pos hε_lt p α I : ℝ) *
          ((((r : ℝ) + 1) / ε) * (algScaledGraph hG hε_pos).hatDelta 1) :=
      mul_le_mul_of_nonneg_left hinit.2.2 (Nat.cast_nonneg _)
    have h3 := (h1.trans_le hloss).trans_le h2
    rw [hdel] at h3
    rw [show (((r : ℝ) + 1) / ε) * (((r : ℝ) + 1) * ((algScaledGraph hG hε_pos).numEdges : ℝ) *
        (algScaledGraph hG hε_pos).degMeasureNormSq 1) =
        (((r : ℝ) + 1) ^ 2 / ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) *
          (algScaledGraph hG hε_pos).degMeasureNormSq 1 by ring] at h3
    exact h3
  rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hnorm_pos,
    div_le_iff₀ (by positivity : (0 : ℝ) < ((r : ℝ) + 1) ^ 2)]
  rw [show (algStopStep hG hε_pos hε_lt p α I : ℝ) *
      ((((r : ℝ) + 1) ^ 2 / ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) *
        (algScaledGraph hG hε_pos).degMeasureNormSq 1) =
      (((algStopStep hG hε_pos hε_lt p α I : ℝ) * (algScaledGraph hG hε_pos).degMeasureNormSq 1 *
        ((r : ℝ) + 1) ^ 2) / ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) by ring] at hJ_mul
  have hstep2 : ε <
      ((algStopStep hG hε_pos hε_lt p α I : ℝ) * (algScaledGraph hG hε_pos).degMeasureNormSq 1 *
        ((r : ℝ) + 1) ^ 2) / ε :=
    lt_of_mul_lt_mul_right hJ_mul (le_of_lt hG'_pos)
  rw [lt_div_iff₀ hε_pos, ← sq] at hstep2
  exact le_of_lt hstep2

private lemma algTrace_Gstar_numEdges_ge {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (I : Finset V) :
    ∀ j ≤ algStopStep hG hε_pos hε_lt p α I,
      ((algTrace hG hε_pos hε_lt p α I j).L.card : ℝ) *
          (ε * (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) / (Fintype.card V : ℝ)) ≤
        ((algTrace hG hε_pos hε_lt p α I j).Gstar.numEdges : ℝ) -
          ((algInitGstar hG hε_pos).numEdges : ℝ) := by
  intro j
  induction j with
  | zero => intro _; simp [algTrace]
  | succ j ih =>
    intro hj
    have hlt := Nat.lt_of_succ_le hj
    have hnot := algStopStep_min hG hε_pos hε_lt p α I hlt
    have ihj := ih (le_of_lt hlt)
    rw [algTrace_succ_of_not_stop hG hε_pos hε_lt p α I hnot]
    dsimp only
    split_ifs with hmem
    · have hj_not_mem : j ∉ (algTrace hG hε_pos hε_lt p α I j).L := by
        rw [algTrace_L_eq hG hε_pos hε_lt p α I j (le_of_lt hlt), Finset.mem_filter,
          Finset.mem_range]
        exact fun h ↦ lt_irrefl j h.1
      have hcard : ((insert j (algTrace hG hε_pos hε_lt p α I j).L).card : ℝ) =
          ((algTrace hG hε_pos hε_lt p α I j).L.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem hj_not_mem, Nat.cast_add, Nat.cast_one]
      have hnum : (((algTrace hG hε_pos hε_lt p α I j).Gstar +
            (algAhat hG hε_pos hε_lt p α I j).link (algQuery hG hε_pos hε_lt p α I j)).numEdges :
            ℝ) =
          ((algTrace hG hε_pos hε_lt p α I j).Gstar.numEdges : ℝ) +
            ((algAhat hG hε_pos hε_lt p α I j).vdeg (algQuery hG hε_pos hε_lt p α I j) : ℝ) := by
        rw [UniformMultiHypergraph.numEdges_add, UniformMultiHypergraph.numEdges_link, Nat.cast_add]
      have hA := algTrace_A_isNonempty_of_not_stop hG hε_pos hε_lt p α I hnot
      have hv_pos := (algTrace_query_vdeg_pos hG hε_pos hε_lt p α I hnot).1
      change 0 < (algPrune (algTrace hG hε_pos hε_lt p α I j).A ε).vdeg
        (algQuery hG hε_pos hε_lt p α I j) at hv_pos
      have hv_ge : ε * ((algTrace hG hε_pos hε_lt p α I j).A.numEdges : ℝ) / (Fintype.card V : ℝ) ≤
          ((algAhat hG hε_pos hε_lt p α I j).vdeg (algQuery hG hε_pos hε_lt p α I j) : ℝ) := by
        rcases (algPrune_spec hA hε_pos).2.2 (algQuery hG hε_pos hε_lt p α I j) with hz | hge
        · exfalso; omega
        · exact hge
      have hA_ge : (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) ≤
          ((algTrace hG hε_pos hε_lt p α I j).A.numEdges : ℝ) := by
        rw [algStopCond, not_or, not_lt] at hnot; exact hnot.2
      have hstep_ge : ε * (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) /
            (Fintype.card V : ℝ) ≤
          ((algAhat hG hε_pos hε_lt p α I j).vdeg (algQuery hG hε_pos hε_lt p α I j) : ℝ) := by
        have hmul := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA_ge (le_of_lt hε_pos))
          (Nat.cast_nonneg (Fintype.card V))
        rw [show ε * ((1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ)) /
            (Fintype.card V : ℝ) =
          ε * (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) /
            (Fintype.card V : ℝ) by ring] at hmul
        exact hmul.trans hv_ge
      rw [hcard, hnum]; linarith
    · exact ihj

/-- Unrelaxed lower bound `e(Gstar) ≥ 2(1 - 2ε) p e(G')` when `e(A) ≥ (1 - 2ε) e(G')`. -/
lemma lemma_many_edges_left_tight {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ)
    (α : Fin r → ℝ) {I : Finset V}
    (hA : (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) ≤
      ((algOutA hG hε_pos hε_lt p α I).numEdges : ℝ)) :
    2 * (1 - 2 * ε) * p * ((algScaledGraph hG hε_pos).numEdges : ℝ) ≤
      ((algOutGstar hG hε_pos hε_lt p α I).numEdges : ℝ) := by
  have hstop := algStopStep_spec hG hε_pos hε_lt p α I
  have hL : (algOutL hG hε_pos hε_lt p α I).card = algB V ε p := by
    rcases hstop with hL | hlt
    · exact hL
    · exact absurd hlt (not_lt.mpr hA)
  have hge := algTrace_Gstar_numEdges_ge hG hε_pos hε_lt p α I _ le_rfl
  change ((algOutL hG hε_pos hε_lt p α I).card : ℝ) * _ ≤ _ at hge
  have hsub : ((algOutGstar hG hε_pos hε_lt p α I).numEdges : ℝ) =
      ((algTrace hG hε_pos hε_lt p α I (algStopStep hG hε_pos hε_lt p α I)).Gstar.numEdges : ℝ) -
        ((algInitGstar hG hε_pos).numEdges : ℝ) := by
    rw [algOutGstar, UniformMultiHypergraph.numEdges_sub_of_le
      (algTrace_initGstar_le hG hε_pos hε_lt p α I _)]
    have hle := UniformMultiHypergraph.numEdges_mono
      (algTrace_initGstar_le hG hε_pos hε_lt p α I (algStopStep hG hε_pos hε_lt p α I))
    rw [Nat.cast_sub hle]
  have hL_ge : (2 * p / ε) * (Fintype.card V : ℝ) ≤
      ((algOutL hG hε_pos hε_lt p α I).card : ℝ) := by
    rw [hL, algB]
    exact Nat.le_ceil _
  have hε9 := eps_lt_one_ninth hε_pos hε_lt
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos r) (card_ge_of_isNonempty hG))
  have hcoef_nn : 0 ≤ ε * (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) /
      (Fintype.card V : ℝ) := by
    have h1 : 0 ≤ 1 - 2 * ε := by linarith
    positivity
  have hprod := mul_le_mul_of_nonneg_right hL_ge hcoef_nn
  have heq : (2 * p / ε) * (Fintype.card V : ℝ) *
      (ε * (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) / (Fintype.card V : ℝ)) =
      2 * (1 - 2 * ε) * p * ((algScaledGraph hG hε_pos).numEdges : ℝ) := by
    field_simp [ne_of_gt hε_pos, ne_of_gt hV_pos]
  rw [hsub]
  linarith

/-- Lower bound on `e(Gstar)` when many edges remain in `A` (Lemma 4.14). -/
theorem lemma_many_edges_left {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) {p : ℝ} (hp_pos : 0 < p)
    (α : Fin r → ℝ) {I : Finset V}
    (hA : (1 - 2 * ε) * ((algScaledGraph hG hε_pos).numEdges : ℝ) ≤
      ((algOutA hG hε_pos hε_lt p α I).numEdges : ℝ)) :
    p * ((algScaledGraph hG hε_pos).numEdges : ℝ) ≤
      ((algOutGstar hG hε_pos hε_lt p α I).numEdges : ℝ) := by
  have htight := lemma_many_edges_left_tight hG hε_pos hε_lt p α hA
  have hε9 := eps_lt_one_ninth hε_pos hε_lt
  have h1 : (1 : ℝ) ≤ 2 * (1 - 2 * ε) := by linarith
  have hnn : 0 ≤ p * ((algScaledGraph hG hε_pos).numEdges : ℝ) := by positivity
  calc p * ((algScaledGraph hG hε_pos).numEdges : ℝ)
      ≤ (2 * (1 - 2 * ε)) * (p * ((algScaledGraph hG hε_pos).numEdges : ℝ)) :=
        le_mul_of_one_le_left hnn h1
    _ ≤ ((algOutGstar hG hε_pos hε_lt p α I).numEdges : ℝ) := by linarith

end Algorithm

end Papers.arxiv_1910_09208

end
