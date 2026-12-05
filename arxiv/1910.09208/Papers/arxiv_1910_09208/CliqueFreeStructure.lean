module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1910_09208.CliqueFreeContainers
public import Papers.arxiv_1910_09208.ColorableCount
public import Papers.arxiv_1910_09208.MonochromaticMatching

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Typical Structure of `K_{r+1}`-Free Graphs

This module formalizes Section 1.1 (Theorem 1.2) and Section 6.7 (Claim 6.10) of
Balogh and Samotij, *An efficient container lemma* (`arXiv:1910.09208v2`), proving that whenever
`2 ≤ r(n) ≤ log n / (121 * log (log n))`, almost all `K_{r+1}`-free subgraphs of `K_n` are
`r`-partite (`r`-colorable).

## Main declarations

- `Papers.arxiv_1910_09208.cliqueFreeGraphs`, `Papers.arxiv_1910_09208.optMonoDist`,
  `Papers.arxiv_1910_09208.optPartition`, `Papers.arxiv_1910_09208.ftPartGraphs`: `K_r`-free
  graph family, optimal `r`-partition monochromatic distance, and balanced fibers.
- `Papers.arxiv_1910_09208.claim_FtPart_upper`: balanced fiber upper bound
  (Claim 6.10, proved for the slightly broader `120` / `-13` range covering v2's `121` / `-15`).
- `Papers.arxiv_1910_09208.thm_clique_free_quantitative`: quantitative finite-`n` estimate
  (Section 6.7).
- `Papers.arxiv_1910_09208.thm_clique_free`: asymptotic typical-structure theorem for
  `K_{r+1}`-free graphs (Theorem 1.2), accompanied by the unboundedly growing schedule
  witness `Papers.arxiv_1910_09208.exists_growing_clique_free_schedule`.

## Source correspondence

Corresponds to `balogh2020.tex` (`arXiv:1910.09208v2`): Claim 6.10 (Section 6.7, lines 1671–1722),
the quantitative bound in Section 6.7 (lines 1644–1648), and Theorem 1.2 (Section 1.1,
lines 168–171).

-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open Finset SimpleGraph

/-! ### 1. `K_r`-Free Graph Family, Optimal `r`-Partition, and Balanced Fibers -/

section GraphFamilies

/-- The finite family of all `K_r`-free simple graphs on `Fin n`. -/
noncomputable def cliqueFreeGraphs (n r : ℕ) : Finset (SimpleGraph (Fin n)) :=
  @Finset.filter (SimpleGraph (Fin n)) (fun G ↦ G.CliqueFree r) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `cliqueFreeGraphs`. -/
lemma cliqueFreeGraphs_def (n r : ℕ) :
    cliqueFreeGraphs n r = @Finset.filter (SimpleGraph (Fin n)) (fun G ↦ G.CliqueFree r)
      (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `cliqueFreeGraphs`. -/
@[simp, grind =]
lemma mem_cliqueFreeGraphs_iff (n r : ℕ) (G : SimpleGraph (Fin n)) :
    G ∈ cliqueFreeGraphs n r ↔ G.CliqueFree r := by
  dsimp only [cliqueFreeGraphs]
  rw [@Finset.mem_filter _ _ (Classical.decPred _), and_iff_right (Finset.mem_univ G)]

/-- Every `r`-colorable simple graph on `Fin n` is `K_{r+1}`-free. -/
theorem colorableGraphs_subset_cliqueFreeGraphs (n r : ℕ) :
    colorableGraphs n r ⊆ cliqueFreeGraphs n (r + 1) := by
  intro G hG; obtain ⟨c⟩ := (mem_colorableGraphs_iff n r G).mp hG
  rw [mem_cliqueFreeGraphs_iff]; intro s hs
  have hcard : (Finset.univ : Finset (Fin r)).card < s.card := by simp [hs.card_eq]
  obtain ⟨u, hu, v, hv, huv, hceq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard fun x _ ↦ Finset.mem_univ (c x)
  exact c.valid (hs.isClique hu hv huv) hceq

/-- `rPartitions n r` is nonempty whenever `1 ≤ n` and `1 ≤ r`. -/
lemma rPartitions_nonempty {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (rPartitions n r).Nonempty := by
  refine ⟨{Finset.univ}, (mem_rPartitions_iff n r _).mpr ⟨by simp [hr], ?_, ?_, by simp⟩⟩
  · intro P hP; rw [Finset.mem_singleton] at hP; subst hP; exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  · rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _

/-- Minimum number `t(G)` of monochromatic edges `e(G \ K_π)` over all `π ∈ rPartitions n r`. -/
noncomputable def optMonoDist (n r : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  if h : (rPartitions n r).Nonempty then
    (rPartitions n r).inf' h fun π ↦ (graphToEdges (G \ completePartiteGraph π)).card
  else 0

/-- Definitional unfolding of `optMonoDist`. -/
lemma optMonoDist_def (n r : ℕ) (G : SimpleGraph (Fin n)) :
    optMonoDist n r G = if h : (rPartitions n r).Nonempty then
      (rPartitions n r).inf' h fun π ↦ (graphToEdges (G \ completePartiteGraph π)).card
    else 0 := rfl

/-- An `r`-partition `Π(G) ∈ rPartitions n r` achieving `optMonoDist n r G`. -/
noncomputable def optPartition (n r : ℕ) (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) :=
  if h : (rPartitions n r).Nonempty then
    Classical.choose (Finset.exists_mem_eq_inf' h
      fun π ↦ (graphToEdges (G \ completePartiteGraph π)).card)
  else ∅

/-- Definitional unfolding of `optPartition`. -/
lemma optPartition_def (n r : ℕ) (G : SimpleGraph (Fin n)) :
    optPartition n r G = if h : (rPartitions n r).Nonempty then
      Classical.choose (Finset.exists_mem_eq_inf' h
        fun π ↦ (graphToEdges (G \ completePartiteGraph π)).card)
    else ∅ := rfl

/-- When `1 ≤ n` and `1 ≤ r`, `optPartition n r G` belongs to `rPartitions n r`. -/
lemma optPartition_mem {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (G : SimpleGraph (Fin n)) :
    optPartition n r G ∈ rPartitions n r := by
  have hne := rPartitions_nonempty hn hr
  rw [optPartition_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact (Classical.choose_spec (Finset.exists_mem_eq_inf' hne
    fun π ↦ (graphToEdges (G \ completePartiteGraph π)).card)).1

/-- When `1 ≤ n` and `1 ≤ r`, `optPartition n r G` attains `optMonoDist n r G`. -/
lemma card_graphToEdges_sdiff_optPartition {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (G : SimpleGraph (Fin n)) :
    (graphToEdges (G \ completePartiteGraph (optPartition n r G))).card = optMonoDist n r G := by
  have hne := rPartitions_nonempty hn hr
  rw [optPartition_def, optMonoDist_def, dite_eq_left_of_eq_true (eq_true hne),
    dite_eq_left_of_eq_true (eq_true hne)]
  exact (Classical.choose_spec (Finset.exists_mem_eq_inf' hne
    fun π ↦ (graphToEdges (G \ completePartiteGraph π)).card)).2.symm

/-- Edge-finset form of `card_graphToEdges_sdiff_optPartition`. -/
lemma card_edgeFinset_sdiff_optPartition {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (G : SimpleGraph (Fin n)) [Fintype (G \ completePartiteGraph (optPartition n r G)).edgeSet] :
    (G \ completePartiteGraph (optPartition n r G)).edgeFinset.card = optMonoDist n r G := by
  classical
  refine Eq.trans ?_ (card_graphToEdges_sdiff_optPartition hn hr G)
  convert (card_graphToEdges (G \ completePartiteGraph (optPartition n r G))).symm

/-- `optMonoDist n r G` is bounded above by `e(G \ K_π)` for every `π ∈ rPartitions n r`. -/
lemma optMonoDist_le_card_graphToEdges {n r : ℕ} (G : SimpleGraph (Fin n))
    {π : Finset (Finset (Fin n))} (hπ : π ∈ rPartitions n r) :
    optMonoDist n r G ≤ (graphToEdges (G \ completePartiteGraph π)).card := by
  rw [optMonoDist_def]; split_ifs with h
  · exact Finset.inf'_le (fun π' ↦ (graphToEdges (G \ completePartiteGraph π')).card) hπ
  · exact absurd ⟨π, hπ⟩ h

/-- Edge-finset form of `optMonoDist_le_card_graphToEdges`. -/
lemma optMonoDist_le_card_sdiff {n r : ℕ} (G : SimpleGraph (Fin n))
    {π : Finset (Finset (Fin n))} (hπ : π ∈ rPartitions n r)
    [Fintype (G \ completePartiteGraph π).edgeSet] :
    optMonoDist n r G ≤ (G \ completePartiteGraph π).edgeFinset.card := by
  classical
  refine (optMonoDist_le_card_graphToEdges G hπ).trans_eq ?_
  convert card_graphToEdges (G \ completePartiteGraph π)

/-- When `1 ≤ n` and `1 ≤ r`, `optMonoDist n r G = 0` if and only if `G` is `r`-colorable. -/
lemma optMonoDist_eq_zero_iff_mem_colorableGraphs {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (G : SimpleGraph (Fin n)) :
    optMonoDist n r G = 0 ↔ G ∈ colorableGraphs n r := by
  rw [mem_colorableGraphs_iff]; constructor
  · intro h0
    have hemp : graphToEdges (G \ completePartiteGraph (optPartition n r G)) = ∅ :=
      Finset.card_eq_zero.mp (by rw [card_graphToEdges_sdiff_optPartition hn hr G, h0])
    have hle : G ≤ completePartiteGraph (optPartition n r G) := fun u v huv ↦ by
      by_contra hnot
      exact Finset.notMem_empty _ (hemp ▸ (mem_graphToEdges_iff _ _).mpr
        ((SimpleGraph.sdiff_adj _ _ u v).mpr ⟨huv, hnot⟩ :
          (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr (G.ne_of_adj huv)⟩ : OffDiagSym2 n).1 ∈ _))
    obtain ⟨c⟩ := colorable_completePartiteGraph
      ((mem_rPartitions_iff n r _).mp (optPartition_mem hn hr G))
    exact ⟨c.comp (SimpleGraph.Hom.ofLE hle)⟩
  · intro hcol; obtain ⟨π, hπ, hle⟩ := exists_rPartition_of_colorable hcol
    have hle0 := optMonoDist_le_card_graphToEdges G ((mem_rPartitions_iff n r π).mpr hπ)
    have hemp : graphToEdges (G \ completePartiteGraph π) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨s, _⟩ he
      induction s using Sym2.ind with | _ u v =>
      rw [mem_graphToEdges_iff, SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj] at he
      exact he.2 (hle he.1)
    rw [hemp, Finset.card_empty] at hle0; omega

/-- For any coloring `c : Fin n → Fin r`, `optMonoDist n r G ≤ (monoEdgeFinset G c).card`. -/
lemma optMonoDist_le_monoEdgeFinset_card {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) :
    optMonoDist n r G ≤ (monoEdgeFinset G c).card := by
  classical
  let cls : Fin r → Finset (Fin n) := fun i ↦ Finset.univ.filter fun v ↦ c v = i
  let π : Finset (Finset (Fin n)) := Finset.univ.image fun v : Fin n ↦ cls (c v)
  have hπ : π ∈ rPartitions n r := by
    rw [mem_rPartitions_iff]; refine ⟨?_, ?_, ?_, ?_⟩
    · have hsub : π ⊆ (Finset.univ : Finset (Fin r)).image cls := fun P hP ↦ by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
        exact Finset.mem_image_of_mem cls (Finset.mem_univ (c v))
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    · intro P hP; obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
    · intro P₁ hP₁ P₂ hP₂ hne
      obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₁)
      obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₂)
      rw [Function.onFun, Finset.disjoint_left]; intro w hw₁ hw₂
      exact hne (congrArg cls
        ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2))
    · ext v; simp only [π, cls, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
        id_eq, iff_true]
      exact ⟨cls (c v), ⟨v, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  refine (optMonoDist_le_card_sdiff G hπ).trans (Finset.card_le_card fun e he ↦ ?_)
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj,
    completePartiteGraph_adj] at he
  rw [mem_monoEdgeFinset_iff]; refine ⟨he.1, ?_⟩; by_contra hne
  refine he.2 ⟨G.ne_of_adj he.1, fun P hP ⟨hu, hv⟩ ↦ ?_⟩
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hP
  exact hne ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

/-- The balanced fiber `ℱ_{t, Π}` (Section 6.7). -/
noncomputable def ftPartGraphs (n r t : ℕ) (π : Finset (Finset (Fin n))) :
    Finset (SimpleGraph (Fin n)) :=
  (cliqueFreeGraphs n (r + 1)).filter fun G ↦ optMonoDist n r G = t ∧ optPartition n r G = π

/-- Definitional unfolding of `ftPartGraphs`. -/
lemma ftPartGraphs_def (n r t : ℕ) (π : Finset (Finset (Fin n))) :
    ftPartGraphs n r t π =
      (cliqueFreeGraphs n (r + 1)).filter fun G ↦ optMonoDist n r G = t ∧ optPartition n r G = π :=
  rfl

/-- Membership characterization for `ftPartGraphs`. -/
@[simp, grind =]
lemma mem_ftPartGraphs_iff {n r t : ℕ} {π : Finset (Finset (Fin n))} (G : SimpleGraph (Fin n)) :
    G ∈ ftPartGraphs n r t π ↔
      G.CliqueFree (r + 1) ∧ optMonoDist n r G = t ∧ optPartition n r G = π := by
  simp [ftPartGraphs]

end GraphFamilies

/-! ### 2. Balanced Fiber Upper Bound (Claim 6.10) -/

section ClaimFtPart

private lemma cliqueThresholdN₀_bounds {n : ℕ}
    (hn : Nat.ceil (Real.exp (Real.exp 30)) + 1 ≤ n) :
    Real.exp (Real.exp 30) ≤ (n : ℝ) ∧ (10 : ℝ) ^ 9 ≤ Real.log n ∧
      (3 : ℝ) * 2 ^ 37 / 2 ≤ Real.log n ∧ 30 ≤ Real.log (Real.log n) ∧ 4 ≤ n := by
  have hexp : Real.exp (Real.exp 30) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.exp 30)) ≤ n))
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hlog_ge_exp30 : Real.exp 30 ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr hexp
  have hloglog_ge30 : 30 ≤ Real.log (Real.log n) :=
    (Real.le_log_iff_exp_le (Real.exp_pos 30 |>.trans_le hlog_ge_exp30)).mpr hlog_ge_exp30
  have h52_exp30 : (5 / 2 : ℝ) ^ 30 ≤ Real.exp 30 :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_gt_d9] : (5 / 2 : ℝ) ≤ Real.exp 1)
      30).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have h3_237_le : (3 : ℝ) * 2 ^ 37 / 2 ≤ Real.log n :=
    (by norm_num : (3 : ℝ) * 2 ^ 37 / 2 ≤ (5 / 2 : ℝ) ^ 30).trans (h52_exp30.trans hlog_ge_exp30)
  have hlog_ge : (10 : ℝ) ^ 9 ≤ Real.log n :=
    (by norm_num : (10 : ℝ) ^ 9 ≤ (3 : ℝ) * 2 ^ 37 / 2).trans h3_237_le
  have hn4 : 4 ≤ n := by
    exact_mod_cast (by linarith [Real.add_one_le_exp (Real.log n), Real.exp_log hn_pos] :
      (4 : ℝ) ≤ n)
  exact ⟨hexp, hlog_ge, h3_237_le, hloglog_ge30, hn4⟩

private lemma two_pow_r_le_n_pow_inv60 {n r : ℕ} (hn1 : 1 ≤ n)
    (hlog_pos : 0 < Real.log n) (hloglog_ge : 30 ≤ Real.log (Real.log n))
    (hr_ub : (r : ℝ) ≤ Real.log n / (120 * Real.log (Real.log n))) :
    (2 : ℝ) ^ r ≤ (n : ℝ) ^ (1 / 3600 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hr_mul : (r : ℝ) * Real.log 2 ≤ Real.log n / 3600 := calc
    (r : ℝ) * Real.log 2 ≤ (Real.log n / (120 * Real.log (Real.log n))) * 1 := by gcongr
    _ ≤ Real.log n / (120 * 30) := by
      rw [mul_one]; exact div_le_div_of_nonneg_left hlog_pos.le (by norm_num) (by linarith)
    _ = Real.log n / 3600 := by ring
  calc (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
    _ ≤ Real.exp (Real.log n / 3600) := Real.exp_le_exp.mpr hr_mul
    _ = (n : ℝ) ^ (1 / 3600 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring

private lemma log_pow_k_le_n_pow_inv40 {n k : ℕ} (hn1 : 1 ≤ n) (hk : k ≤ 20)
    (hlog_ge : (10 : ℝ) ^ 9 ≤ Real.log n) :
    (Real.log n) ^ k ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hloglog : Real.log (Real.log n) ≤ Real.log n / 800 := by
    refine (Real.log_le_iff_le_exp hlog_pos).mpr ?_
    have hpow := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (Real.log n / 8000)] :
        Real.log n / 8000 ≤ Real.exp (Real.log n / 8000)) 10
    rw [← Real.exp_nat_mul, show (10 : ℕ) * (Real.log n / 8000) = Real.log n / 800 by ring] at hpow
    have hnum := (by norm_num : (8000 : ℝ) ^ 10 ≤ ((10 : ℝ) ^ 9) ^ 9).trans
      (pow_le_pow_left₀ (by positivity) hlog_ge 9)
    refine ((le_div_iff₀ (by positivity)).mpr ?_).trans (div_pow (Real.log n) 8000 10 ▸ hpow)
    calc Real.log n * (8000 : ℝ) ^ 10 ≤ Real.log n * (Real.log n) ^ 9 := by gcongr
      _ = (Real.log n) ^ 10 := by ring
  have hk_mul : (k : ℝ) * Real.log (Real.log n) ≤ Real.log n / 40 := calc
    (k : ℝ) * Real.log (Real.log n) ≤ 20 * (Real.log n / 800) :=
      mul_le_mul (by exact_mod_cast hk) hloglog
        (Real.log_nonneg (le_trans (by norm_num) hlog_ge)) (by positivity)
    _ = Real.log n / 40 := by ring
  calc (Real.log n) ^ k = Real.exp ((k : ℝ) * Real.log (Real.log n)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlog_pos, mul_comm]
    _ ≤ Real.exp (Real.log n / 40) := Real.exp_le_exp.mpr hk_mul
    _ = (n : ℝ) ^ (1 / 40 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring

private lemma exists_part_mono_edges_ge {n r t : ℕ} (hn1 : 1 ≤ n)
    {π : Finset (Finset (Fin n))} (hπ : IsRPartition n r π) {B : Finset (OffDiagSym2 n)}
    (hB_sub : B ⊆ graphToEdges (⊤ \ completePartiteGraph π)) (hB_card : B.card = t) :
    ∃ P ∈ π, (t + r - 1) / r ≤ (B.filter fun e ↦ ∀ x ∈ e.1, x ∈ P).card := by
  let f : Finset (Fin n) → Finset (OffDiagSym2 n) := fun P ↦ B.filter fun e ↦ ∀ x ∈ e.1, x ∈ P
  have hcover : B ⊆ π.biUnion f := fun ⟨s, _⟩ he ↦ by
    have he' := (mem_graphToEdges_iff _ _).mp (hB_sub he)
    induction s using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj, SimpleGraph.top_adj,
      completePartiteGraph_adj] at he'
    push Not at he'; obtain ⟨P, hP, huP, hvP⟩ := he'.2 he'.1
    refine Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_filter.mpr ⟨he, fun x hx ↦ ?_⟩⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  obtain ⟨P0, hP0, _⟩ := Finset.mem_biUnion.mp (hπ.2.2.2 ▸ Finset.mem_univ (⟨0, hn1⟩ : Fin n))
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image π (fun P ↦ (f P).card) ⟨P0, hP0⟩
  refine ⟨P, hP, ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp
    · exact (Nat.div_eq_of_lt (by omega : 0 + r - 1 < r)).symm ▸ Nat.zero_le _
  · have hr_pos : 0 < r := lt_of_lt_of_le (Finset.card_pos.mpr ⟨P0, hP0⟩) hπ.1
    have htm : t ≤ r * (f P).card :=
      ((hB_card ▸ Finset.card_le_card hcover).trans Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun Q hQ ↦ hmax Q hQ).trans
          ((by simp : ∑ _Q ∈ π, (f P).card = π.card * (f P).card).trans_le
            (Nat.mul_le_mul_right _ hπ.1)))
    rw [Nat.div_le_iff_le_mul_add_pred hr_pos]
    nlinarith [Nat.sub_add_cancel ht_pos, Nat.sub_add_cancel hr_pos,
      show t + r - 1 = (t - 1) + r by omega]

private lemma swap_vertex_rPartition {n r : ℕ} {π : Finset (Finset (Fin n))}
    (hπ : IsRPartition n r π) {P Q : Finset (Fin n)} (hP : P ∈ π) (hQ : Q ∈ π) (hPQ : P ≠ Q)
    {v : Fin n} (hvP : v ∈ P) (hP2 : 2 ≤ P.card) :
    let π' := insert (insert v Q) (insert (P.erase v) ((π.erase P).erase Q))
    IsRPartition n r π' ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        [Fintype (G \ completePartiteGraph π').edgeSet]
        [Fintype (G \ completePartiteGraph π).edgeSet],
        (G \ completePartiteGraph π').edgeFinset.card + (P.filter (G.Adj v)).card =
          (G \ completePartiteGraph π).edgeFinset.card + (Q.filter (G.Adj v)).card := by
  classical
  intro π'
  have hP_erase_ne : (P.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hvP]; omega
  have h_rest_disj : ∀ R ∈ (π.erase P).erase Q,
      Disjoint (insert v Q) R ∧ Disjoint (P.erase v) R := fun R hR ↦ by
    have hRP := Finset.mem_erase.mp (Finset.mem_erase.mp hR).2
    exact ⟨Finset.disjoint_insert_left.mpr ⟨fun hvR ↦
        Finset.disjoint_left.mp (hπ.2.2.1 hP hRP.2 hRP.1.symm) hvP hvR,
      hπ.2.2.1 hQ hRP.2 (Finset.mem_erase.mp hR).1.symm⟩,
      Disjoint.mono_left (Finset.erase_subset v P) (hπ.2.2.1 hP hRP.2 hRP.1.symm)⟩
  have hPQ_disj : Disjoint (insert v Q) (P.erase v) := Finset.disjoint_insert_left.mpr
    ⟨Finset.notMem_erase v P, Disjoint.mono_right (Finset.erase_subset v P)
      (hπ.2.2.1 hQ hP hPQ.symm)⟩
  have hπ'_mem : IsRPartition n r π' := by
    refine ⟨?_, fun R hR ↦ ?_, fun R₁ hR₁ R₂ hR₂ hne ↦ ?_, ?_⟩
    · have hc3 : ((π.erase P).erase Q).card = π.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hPQ.symm, hQ⟩),
          Finset.card_erase_of_mem hP]; omega
      have hcP2 : 2 ≤ π.card := (Finset.card_pair hPQ).symm.trans_le (Finset.card_le_card fun x hx ↦
        (Finset.mem_insert.mp hx).elim (· ▸ hP) fun hx' ↦ (Finset.mem_singleton.mp hx') ▸ hQ)
      have := Finset.card_insert_le (insert v Q) (insert (P.erase v) ((π.erase P).erase Q))
      have := Finset.card_insert_le (P.erase v) ((π.erase P).erase Q)
      have := hπ.1; dsimp only [π']; omega
    · exact (Finset.mem_insert.mp hR).elim (fun h ↦ h ▸ ⟨v, Finset.mem_insert_self v Q⟩) fun hR1 ↦
        (Finset.mem_insert.mp hR1).elim (· ▸ hP_erase_ne)
          fun hR2 ↦ hπ.2.1 R (Finset.mem_erase.mp (Finset.mem_erase.mp hR2).2).2
    · rw [Finset.mem_coe] at hR₁ hR₂
      rcases Finset.mem_insert.mp hR₁ with rfl | hR₁' <;>
        rcases Finset.mem_insert.mp hR₂ with rfl | hR₂'
      · exact absurd rfl hne
      · exact (Finset.mem_insert.mp hR₂').elim (· ▸ hPQ_disj) fun h ↦ (h_rest_disj R₂ h).1
      · exact (Finset.mem_insert.mp hR₁').elim (· ▸ hPQ_disj.symm) fun h ↦ (h_rest_disj R₁ h).1.symm
      · rcases Finset.mem_insert.mp hR₁' with rfl | hR₁'' <;>
          rcases Finset.mem_insert.mp hR₂' with rfl | hR₂''
        · exact absurd rfl hne
        · exact (h_rest_disj R₂ hR₂'').2
        · exact (h_rest_disj R₁ hR₁'').2.symm
        · exact hπ.2.2.1 (Finset.mem_erase.mp (Finset.mem_erase.mp hR₁'').2).2
            (Finset.mem_erase.mp (Finset.mem_erase.mp hR₂'').2).2 hne
    · ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      obtain ⟨R, hR, hxR⟩ := Finset.mem_biUnion.mp (hπ.2.2.2 ▸ Finset.mem_univ x)
      by_cases hxv : x = v
      · exact ⟨insert v Q, Finset.mem_insert_self _ _, hxv ▸ Finset.mem_insert_self _ _⟩
      · by_cases hRP : R = P
        · exact ⟨P.erase v, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.mem_erase.mpr ⟨hxv, hRP ▸ hxR⟩⟩
        · by_cases hRQ : R = Q
          · exact ⟨insert v Q, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hRQ ▸ hxR)⟩
          · exact ⟨R, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hRQ, Finset.mem_erase.mpr ⟨hRP, hR⟩⟩)), hxR⟩
  refine ⟨hπ'_mem, fun G _ hF' hF ↦ ?_⟩
  let E_π := @SimpleGraph.edgeFinset _ (G \ completePartiteGraph π) hF
  let E_π' := @SimpleGraph.edgeFinset _ (G \ completePartiteGraph π') hF'
  let S_P : Finset (Sym2 (Fin n)) := (P.filter (G.Adj v)).image fun u ↦ s(v, u)
  let S_Q : Finset (Sym2 (Fin n)) := (Q.filter (G.Adj v)).image fun u ↦ s(v, u)
  have hS_inj : ∀ A : Finset (Fin n),
      Set.InjOn (fun u ↦ s(v, u)) ((A.filter (G.Adj v)) : Set (Fin n)) := fun A u₁ hu₁ u₂ _ h ↦ by
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl h1.ne
  have hS_P_card : S_P.card = (P.filter (G.Adj v)).card := Finset.card_image_of_injOn (hS_inj P)
  have hS_Q_card : S_Q.card = (Q.filter (G.Adj v)).card := Finset.card_image_of_injOn (hS_inj Q)
  have hS_sub : ∀ {A B : Finset (Fin n)} {π₀ : Finset (Finset (Fin n))}
      [hF₀ : Fintype (G \ completePartiteGraph π₀).edgeSet] (hAB : A ⊆ B) (hB : B ∈ π₀)
      (hvB : v ∈ B), (A.filter (G.Adj v)).image (fun u ↦ s(v, u)) ⊆
        @SimpleGraph.edgeFinset _ (G \ completePartiteGraph π₀) hF₀ :=
    fun hAB hB hvB e he ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he; rw [Finset.mem_filter] at hu
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj,
        completePartiteGraph_adj]
      exact ⟨hu.2, fun hnot ↦ hnot.2 _ hB ⟨hvB, hAB hu.1⟩⟩
  have hS_P_sub : S_P ⊆ E_π := @hS_sub P P π hF Subset.rfl hP hvP
  have hS_Q_sub : S_Q ⊆ E_π' := @hS_sub Q (insert v Q) π' hF' (Finset.subset_insert v Q)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have hdiff_eq : E_π' \ S_Q = E_π \ S_P := by
    have hdisj_Pv : ∀ {R : Finset (Fin n)}, R ∈ (π.erase P).erase Q → v ∉ R := fun hR hvR ↦
      Finset.disjoint_left.mp (hπ.2.2.1 hP (Finset.mem_erase.mp (Finset.mem_erase.mp hR).2).2
        (Finset.mem_erase.mp (Finset.mem_erase.mp hR).2).1.symm) hvP hvR
    have h_notK_iff : ∀ a b : Fin n, a ≠ v → b ≠ v →
        (¬ (completePartiteGraph π').Adj a b ↔ ¬ (completePartiteGraph π).Adj a b) := by
      intro a b hav hbv; simp only [completePartiteGraph_adj, not_and, not_forall, not_not]
      refine ⟨fun h hab ↦ ?_, fun h hab ↦ ?_⟩
      · obtain ⟨R, hR, haR, hbR⟩ := h hab
        rcases Finset.mem_insert.mp hR with rfl | hR1
        · exact ⟨Q, hQ, (Finset.mem_insert.mp haR).resolve_left hav,
            (Finset.mem_insert.mp hbR).resolve_left hbv⟩
        · exact (Finset.mem_insert.mp hR1).elim
            (fun h ↦ ⟨P, hP, (Finset.mem_erase.mp (h ▸ haR)).2, (Finset.mem_erase.mp (h ▸ hbR)).2⟩)
            fun hR2 ↦ ⟨R, (Finset.mem_erase.mp (Finset.mem_erase.mp hR2).2).2, haR, hbR⟩
      · obtain ⟨R, hR, haR, hbR⟩ := h hab
        by_cases hRP : R = P
        · exact ⟨P.erase v, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.mem_erase.mpr ⟨hav, hRP ▸ haR⟩, Finset.mem_erase.mpr ⟨hbv, hRP ▸ hbR⟩⟩
        · by_cases hRQ : R = Q
          · exact ⟨insert v Q, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (hRQ ▸ haR), Finset.mem_insert_of_mem (hRQ ▸ hbR)⟩
          · exact ⟨R, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hRQ, Finset.mem_erase.mpr ⟨hRP, hR⟩⟩)), haR, hbR⟩
    have hmem_S_iff : ∀ (A : Finset (Fin n)) (a b : Fin n),
        s(a, b) ∈ (A.filter (G.Adj v)).image (fun u ↦ s(v, u)) ↔
          (a = v ∧ b ∈ A ∧ G.Adj v b) ∨ (b = v ∧ a ∈ A ∧ G.Adj v a) := fun A a b ↦ by
      simp only [Finset.mem_image, Finset.mem_filter, Sym2.eq_iff]
      exact ⟨fun ⟨u, ⟨huA, hGvu⟩, h⟩ ↦
          h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2 ▸ huA, h2 ▸ hGvu⟩)
            fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2 ▸ huA, h2 ▸ hGvu⟩,
        fun h ↦ h.elim (fun ⟨h1, hbA, hGvb⟩ ↦ ⟨b, ⟨hbA, hGvb⟩, Or.inl ⟨h1.symm, rfl⟩⟩)
          fun ⟨h1, haA, hGva⟩ ↦ ⟨a, ⟨haA, hGva⟩, Or.inr ⟨h1.symm, rfl⟩⟩⟩
    have hv_adj_ne : ∀ w : Fin n, ¬ (completePartiteGraph π').Adj v w ↔ (w = v ∨ w ∈ Q) :=
      fun w ↦ by
        rw [completePartiteGraph_adj]; refine ⟨fun hnot ↦ ?_, fun h ⟨hne, f⟩ ↦ ?_⟩
        · by_cases hwv : w = v
          · exact Or.inl hwv
          · push Not at hnot; obtain ⟨R, hR, hvR, hwR⟩ := hnot (Ne.symm hwv)
            exact (Finset.mem_insert.mp hR).elim
              (fun h ↦ (Finset.mem_insert.mp (h ▸ hwR)).elim Or.inl Or.inr)
              fun hR1 ↦ (Finset.mem_insert.mp hR1).elim
                (fun h ↦ absurd (h ▸ hvR) (Finset.notMem_erase v P))
                fun hR2 ↦ absurd hvR (hdisj_Pv hR2)
        · exact h.elim (fun hw ↦ hne hw.symm) fun hwQ ↦ f (insert v Q) (Finset.mem_insert_self _ _)
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hwQ⟩
    have hv_adj_π : ∀ w : Fin n, ¬ (completePartiteGraph π).Adj v w ↔ w ∈ P := fun w ↦ by
      rw [completePartiteGraph_adj]; refine ⟨fun hnot ↦ ?_, fun hwP ⟨_, h⟩ ↦ h P hP ⟨hvP, hwP⟩⟩
      by_cases hwv : w = v
      · exact hwv ▸ hvP
      · push Not at hnot; obtain ⟨R, hR, hvR, hwR⟩ := hnot (Ne.symm hwv)
        by_cases hRP : R = P
        · exact hRP ▸ hwR
        · exact absurd hvR (Finset.disjoint_left.mp (hπ.2.2.1 hP hR (Ne.symm hRP)) hvP)
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_sdiff, E_π, E_π', SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.sdiff_adj]
    rw [hmem_S_iff Q, hmem_S_iff P]
    by_cases hav : a = v
    · subst hav; rw [hv_adj_ne b, hv_adj_π b]
      exact ⟨fun ⟨⟨hab, hb⟩, hnot⟩ ↦ hb.elim (fun h ↦ absurd h (G.ne_of_adj hab).symm)
          fun hbQ ↦ absurd (Or.inl ⟨rfl, hbQ, hab⟩) hnot,
        fun ⟨⟨hab, hbP⟩, hnot⟩ ↦ absurd (Or.inl ⟨rfl, hbP, hab⟩) hnot⟩
    · by_cases hbv : b = v
      · subst hbv; rw [SimpleGraph.adj_comm (completePartiteGraph π') a b,
          SimpleGraph.adj_comm (completePartiteGraph π) a b, hv_adj_ne a, hv_adj_π a]
        exact ⟨fun ⟨⟨hab, ha⟩, hnot⟩ ↦ ha.elim (fun h ↦ absurd h (G.ne_of_adj hab))
            fun haQ ↦ absurd (Or.inr ⟨rfl, haQ, hab.symm⟩) hnot,
          fun ⟨⟨hab, haP⟩, hnot⟩ ↦ absurd (Or.inr ⟨rfl, haP, hab.symm⟩) hnot⟩
      · have hQf : ¬ ((a = v ∧ b ∈ Q ∧ G.Adj v b) ∨ (b = v ∧ a ∈ Q ∧ G.Adj v a)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩) <;> contradiction
        have hPf : ¬ ((a = v ∧ b ∈ P ∧ G.Adj v b) ∨ (b = v ∧ a ∈ P ∧ G.Adj v a)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩) <;> contradiction
        simp only [hQf, hPf, not_false_eq_true, and_true]; rw [h_notK_iff a b hav hbv]
  have h1 := Finset.card_sdiff_add_card_eq_card hS_Q_sub
  have h2 := Finset.card_sdiff_add_card_eq_card hS_P_sub
  change (E_π' \ S_Q).card + S_Q.card = (G \ completePartiteGraph π').edgeFinset.card at h1
  change (E_π \ S_P).card + S_P.card = (G \ completePartiteGraph π).edgeFinset.card at h2
  rw [hdiff_eq] at h1; omega

private lemma optPartition_star_degree_ge {n r D : ℕ}
    {π : Finset (Finset (Fin n))} (hπ : IsRPartition n r π)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hopt : optPartition n r G = π)
    {P : Finset (Fin n)} (hP : P ∈ π) {v : Fin n} (hvP : v ∈ P)
    (hdegP : D ≤ (P.filter (G.Adj v)).card) (hD1 : 1 ≤ D)
    {Q : Finset (Fin n)} (hQ : Q ∈ π.erase P) :
    D ≤ (Q.filter (G.Adj v)).card := by
  classical
  have hPQ : P ≠ Q := (Finset.mem_erase.mp hQ).1.symm
  have hQ_mem : Q ∈ π := (Finset.mem_erase.mp hQ).2
  have hP2 : 2 ≤ P.card := by
    have hv_not : v ∉ P.filter (G.Adj v) := fun hm ↦ G.loopless.irrefl v (Finset.mem_filter.mp hm).2
    have hc := (Finset.card_insert_of_notMem hv_not).symm.trans_le
      (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hvP, Finset.filter_subset _ _⟩))
    omega
  obtain ⟨hπ'_mem, hcard_eq⟩ := swap_vertex_rPartition hπ hP hQ_mem hPQ hvP hP2
  have hPn : P.card ≤ n := by simpa using Finset.card_le_univ P
  have hn1 : 1 ≤ n := by omega
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr fun hr0 ↦ by
    subst hr0; have := hπ.1; simp only [Nat.le_zero, Finset.card_eq_zero] at this
    subst this; exact Finset.notMem_empty P hP
  have hmin := (card_edgeFinset_sdiff_optPartition hn1 hr1 G).symm ▸
    optMonoDist_le_card_sdiff G ((mem_rPartitions_iff n r _).mpr hπ'_mem)
  rw [hopt] at hmin; have := hcard_eq G; omega

private lemma card_powersetCard_top_le {n t : ℕ} :
    (((graphToEdges (⊤ : SimpleGraph (Fin n))).powersetCard t).card : ℝ) ≤ ((n : ℝ) ^ 2) ^ t := by
  rw [Finset.card_powersetCard, card_graphToEdges,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hch : n.choose 2 ≤ n ^ 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hle : n * (n - 1) ≤ n ^ 2 := (Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm
    omega
  exact_mod_cast (Nat.choose_le_pow (n.choose 2) t).trans (Nat.pow_le_pow_left hch t)

private lemma choose_two_choose_le_exp_div {n t : ℕ} (ht1 : 1 ≤ t) :
    (((graphToEdges (⊤ : SimpleGraph (Fin n))).powersetCard t).card : ℝ) ≤
      (Real.exp 1 * (n : ℝ) ^ 2 / (2 * (t : ℝ))) ^ t := by
  rw [Finset.card_powersetCard, card_graphToEdges,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hch_fac : ((n.choose 2).choose t : ℝ) * (t.factorial : ℝ) ≤ (n.choose 2 : ℝ) ^ t := by
    have h1 : (n.choose 2).choose t * t.factorial = (n.choose 2).descFactorial t := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast h1 ▸ Nat.descFactorial_le_pow (n.choose 2) t
  have hfac_pos : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have ht_le_exp : (t : ℝ) ^ t ≤ (t.factorial : ℝ) * (Real.exp 1) ^ t := by
    have h1 := (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp (t : ℝ) ht_pos.le t)
    rwa [show Real.exp (t : ℝ) = (Real.exp 1) ^ t by rw [← Real.exp_nat_mul, mul_one], mul_comm]
      at h1
  have hdiv : ((n.choose 2).choose t : ℝ) ≤ (Real.exp 1 * (n.choose 2 : ℝ) / (t : ℝ)) ^ t := by
    rw [div_pow, le_div_iff₀ (pow_pos ht_pos t)]
    calc ((n.choose 2).choose t : ℝ) * (t : ℝ) ^ t
        ≤ ((n.choose 2).choose t : ℝ) * ((t.factorial : ℝ) * (Real.exp 1) ^ t) := by gcongr
      _ = (((n.choose 2).choose t : ℝ) * (t.factorial : ℝ)) * (Real.exp 1) ^ t := by ring
      _ ≤ (n.choose 2 : ℝ) ^ t * (Real.exp 1) ^ t := by gcongr
      _ = ((Real.exp 1) * (n.choose 2 : ℝ)) ^ t := by rw [← mul_pow]; ring
  have hch2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hcast : (2 * n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast h2 ▸ (Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm
    linarith
  refine hdiv.trans (pow_le_pow_left₀ (by positivity) ?_ t)
  calc Real.exp 1 * (n.choose 2 : ℝ) / (t : ℝ)
      ≤ Real.exp 1 * ((n : ℝ) ^ 2 / 2) / (t : ℝ) := by gcongr
    _ = Real.exp 1 * (n : ℝ) ^ 2 / (2 * (t : ℝ)) := by ring

private lemma real_le_two_pow_two_mul_log {x : ℝ} (hx1 : 1 ≤ x) :
    x ≤ (2 : ℝ) ^ (2 * Real.log x) := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le.trans' (by norm_num)
  calc x = Real.exp (Real.log x) := (Real.exp_log (lt_of_lt_of_le zero_lt_one hx1)).symm
    _ ≤ Real.exp (2 * Real.log 2 * Real.log x) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (2 : ℝ) ^ (2 * Real.log x) := by rw [Real.rpow_def_of_pos zero_lt_two]; ring_nf

private lemma kr_pow_le_n_of_bounds {n r : ℕ}
    (hn : Nat.ceil (Real.exp (Real.exp 30)) + 1 ≤ n)
    (hr2 : 2 ≤ r) (hr_ub : (r : ℝ) ≤ Real.log n / (120 * Real.log (Real.log n))) :
    r ^ 2 * 2 ^ (r + 3) ≤ n := by
  obtain ⟨_, hlog_ge, _, hloglog_ge, _⟩ := cliqueThresholdN₀_bounds hn
  have hn1 : 1 ≤ n := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
  have hr_le_log : (r : ℝ) ≤ Real.log n := hr_ub.trans (div_le_self hlog_pos.le (by linarith))
  have h2r := two_pow_r_le_n_pow_inv60 hn1 hlog_pos hloglog_ge hr_ub
  have hr2_le := (pow_le_pow_left₀ hr_pos.le hr_le_log 2).trans
    (log_pow_k_le_n_pow_inv40 hn1 (by norm_num) hlog_ge)
  have h8_le := ((by norm_num : (8 : ℝ) ≤ ((10 : ℝ) ^ 9) ^ 2).trans
    (pow_le_pow_left₀ (by positivity) hlog_ge 2)).trans
    (log_pow_k_le_n_pow_inv40 hn1 (by norm_num) hlog_ge)
  have hprod_r : ((r ^ 2 * 2 ^ (r + 3) : ℕ) : ℝ) ≤ n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    push_cast; rw [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num]
    calc (r : ℝ) ^ 2 * ((2 : ℝ) ^ r * 8)
        ≤ (n : ℝ) ^ (1 / 40 : ℝ) * ((n : ℝ) ^ (1 / 3600 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (1 / 40 + (1 / 3600 + 1 / 40 : ℝ)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ ≤ n := (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) (by norm_num)).trans_eq (Real.rpow_one _)
  exact_mod_cast hprod_r

private lemma injOn_inf_of_graphToEdges_eq {n : ℕ} (K : SimpleGraph (Fin n))
    (ℱ : Finset (SimpleGraph (Fin n))) (B : Finset (OffDiagSym2 n)) :
    Set.InjOn (fun G : SimpleGraph (Fin n) ↦ G ⊓ K)
      (ℱ.filter (fun G ↦ graphToEdges (G \ K) = B) : Set (SimpleGraph (Fin n))) := by
  intro G₁ hG₁ G₂ hG₂ heq
  have hdiff : G₁ \ K = G₂ \ K := by
    rw [← edgesToGraph_graphToEdges (G₁ \ K), ← edgesToGraph_graphToEdges (G₂ \ K),
      (Finset.mem_filter.mp (Finset.mem_coe.mp hG₁)).2,
      (Finset.mem_filter.mp (Finset.mem_coe.mp hG₂)).2]
  ext u v
  have h_inf : (G₁ ⊓ K).Adj u v ↔ (G₂ ⊓ K).Adj u v := by simp [heq]
  have h_sdiff : (G₁ \ K).Adj u v ↔ (G₂ \ K).Adj u v := by simp [hdiff]
  simp only [SimpleGraph.inf_adj, SimpleGraph.sdiff_adj] at h_inf h_sdiff
  by_cases hK : K.Adj u v
  · exact ⟨fun h ↦ (h_inf.mp ⟨h, hK⟩).1, fun h ↦ (h_inf.mpr ⟨h, hK⟩).1⟩
  · exact ⟨fun h ↦ (h_sdiff.mp ⟨h, hK⟩).1, fun h ↦ (h_sdiff.mpr ⟨h, hK⟩).1⟩

private lemma star_fiber_le {n r t D : ℕ}
    {π : Finset (Finset (Fin n))} (hπ : π ∈ balancedPartitions n r)
    (hD_2rr : 2 ^ r * r ≤ D) (hD1 : 1 ≤ D) {B : Finset (OffDiagSym2 n)}
    (hB_star : ∃ P ∈ π, ∃ v ∈ P, D ≤ (P.filter fun u ↦ ∃ e ∈ B, e.1 = s(v, u)).card) :
    (((ftPartGraphs n r t π).filter
        fun G ↦ graphToEdges (G \ completePartiteGraph π) = B).card : ℝ) ≤
      (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
        (D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2)) := by
  classical
  have hπ_bal := (mem_balancedPartitions_iff n r π).mp hπ
  have hπ_part : IsRPartition n r π := hπ_bal.1
  let K := completePartiteGraph π
  let fib := (ftPartGraphs n r t π).filter fun G ↦ graphToEdges (G \ K) = B
  obtain ⟨P, hP, v, hvP, hdegB⟩ := hB_star
  obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq hdegB
  have hLP : L ⊆ P.erase v := fun u hu ↦ by
    obtain ⟨huP, ⟨e, _, he_eq⟩⟩ := Finset.mem_filter.mp (hLsub hu)
    exact Finset.mem_erase.mpr ⟨fun huv ↦ e.2 (he_eq ▸ huv ▸ Sym2.diag_isDiag v), huP⟩
  have hsub_star : fib.image (fun G ↦ G ⊓ K) ⊆
      krFreeStarGraphs r D π P v (starGraphOn v L) := fun G₀ hG₀ ↦ by
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hG₀
    obtain ⟨hGm, hG_B⟩ := Finset.mem_filter.mp hG
    rw [mem_ftPartGraphs_iff] at hGm; rw [mem_krFreeStarGraphs_iff]
    have h_sup_le : G ⊓ K ⊔ starGraphOn v L ≤ G := fun x y hxy ↦ hxy.elim (·.1) fun hS ↦ by
      rw [starGraphOn_adj] at hS
      rcases hS.2 with ⟨rfl, hyL⟩ | ⟨rfl, hxL⟩
      · obtain ⟨e, heB, he_eq⟩ := (Finset.mem_filter.mp (hLsub hyL)).2
        have hmem := (mem_graphToEdges_iff (G \ K) e).mp (hG_B ▸ heB)
        rw [he_eq, SimpleGraph.mem_edgeSet] at hmem; exact hmem.1
      · obtain ⟨e, heB, he_eq⟩ := (Finset.mem_filter.mp (hLsub hxL)).2
        have hmem := (mem_graphToEdges_iff (G \ K) e).mp (hG_B ▸ heB)
        rw [he_eq, SimpleGraph.mem_edgeSet] at hmem; exact hmem.1.symm
    refine ⟨inf_le_right, hGm.1.anti h_sup_le, fun Q hQ ↦ ?_⟩
    have hP_deg_G : D ≤ (P.filter (G.Adj v)).card := hdegB.trans (Finset.card_le_card fun u hu ↦ by
      obtain ⟨huP, e, heB, he_eq⟩ := Finset.mem_filter.mp hu
      have hadj := (mem_graphToEdges_iff (G \ K) e).mp (hG_B ▸ heB)
      rw [he_eq, SimpleGraph.mem_edgeSet] at hadj; exact Finset.mem_filter.mpr ⟨huP, hadj.1⟩)
    refine (optPartition_star_degree_ge hπ_part hGm.2.2 hP hvP hP_deg_G hD1 hQ).trans_eq
      (congrArg Finset.card (Finset.ext fun u ↦ ?_))
    simp only [Finset.mem_filter, SimpleGraph.inf_adj]
    exact ⟨fun ⟨huQ, hGvu⟩ ↦ ⟨huQ, hGvu, completePartiteGraph_adj_of_mem hπ_part.2.2.1 hP
      (Finset.mem_erase.mp hQ).2 (Finset.mem_erase.mp hQ).1.symm hvP huQ⟩,
      fun ⟨huQ, hGvu, _⟩ ↦ ⟨huQ, hGvu⟩⟩
  have hcard_le : fib.card ≤ (krFreeStarGraphs r D π P v (starGraphOn v L)).card := by
    rw [← Finset.card_image_of_injOn (injOn_inf_of_graphToEdges_eq K (ftPartGraphs n r t π) B)]
    exact Finset.card_le_card hsub_star
  have hbound := lemma_Kr_free_large_degree_starGraphOn hD_2rr hπ_bal.2.1 hπ_part.2.2.1 hP hvP
    hLP hLcard
  exact (Nat.cast_le.mpr hcard_le).trans hbound

private lemma match_fiber_le {n r t D : ℕ} (hn1 : 1 ≤ n) (hr_pow_le_n : r ^ 2 * 2 ^ (r + 3) ≤ n)
    {π : Finset (Finset (Fin n))} (hπ : π ∈ balancedPartitions n r)
    (ht1 : 1 ≤ t) (hD1 : 1 ≤ D) {B : Finset (OffDiagSym2 n)}
    (hB_sub : B ⊆ graphToEdges (⊤ \ completePartiteGraph π)) (hB_card : B.card = t)
    (hB_no_star : ¬ ∃ P ∈ π, ∃ v ∈ P, D ≤ (P.filter fun u ↦ ∃ e ∈ B, e.1 = s(v, u)).card) :
    ∃ m : ℕ, 1 ≤ m ∧ t ≤ m * (D * r) ∧
      ((((ftPartGraphs n r t π).filter
          fun G ↦ graphToEdges (G \ completePartiteGraph π) = B).card : ℝ) ≤
        (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
          (m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4))) := by
  classical
  have hπ_bal := (mem_balancedPartitions_iff n r π).mp hπ
  have hπ_part : IsRPartition n r π := hπ_bal.1
  have hr1 : 1 ≤ r := by
    obtain ⟨P0, hP0, _⟩ := Finset.mem_biUnion.mp
      (hπ_part.2.2.2 ▸ Finset.mem_univ (⟨0, hn1⟩ : Fin n))
    exact (Finset.card_pos.mpr ⟨P0, hP0⟩).trans_le hπ_part.1
  let K := completePartiteGraph π
  let fib := (ftPartGraphs n r t π).filter fun G ↦ graphToEdges (G \ K) = B
  obtain ⟨P, hP, hP_edges⟩ := exists_part_mono_edges_ge hn1 hπ_part hB_sub hB_card
  let BP : Finset (OffDiagSym2 n) := B.filter fun e ↦ ∀ x ∈ e.1, x ∈ P
  let HB : SimpleGraph (Fin n) := edgesToGraph BP
  have hHB_edge : HB.edgeFinset.card = BP.card := card_edgeFinset_edgesToGraph BP
  have hHB_deg_lt : ∀ v : Fin n, HB.degree v < D := fun v ↦ by
    by_contra hge; push Not at hge
    have hvP : v ∈ P := by
      by_contra hv_not
      have h0 : HB.degree v = 0 := by
        rw [SimpleGraph.degree_eq_zero]; intro u huv
        obtain ⟨_, he⟩ := (edgesToGraph_adj BP v u).mp huv
        exact hv_not ((Finset.mem_filter.mp he).2 v (Sym2.mem_mk_left v u))
      omega
    refine hB_no_star ⟨P, hP, v, hvP, hge.trans (Finset.card_le_card fun u hu ↦ ?_)⟩
    rw [SimpleGraph.mem_neighborFinset] at hu
    obtain ⟨hne, heBP⟩ := (edgesToGraph_adj BP v u).mp hu
    have he := Finset.mem_filter.mp heBP
    exact Finset.mem_filter.mpr ⟨he.2 u (Sym2.mem_mk_right v u),
      ⟨⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hne⟩, he.1, rfl⟩⟩
  rcases exists_maxDegree_ge_or_matching_ge HB hD1 with ⟨v, hvD⟩ | ⟨M, _, hM_le, hM_deg, hM_card⟩
  · exact absurd hvD (not_le_of_gt (hHB_deg_lt v))
  · let m := M.edgeFinset.card
    have hP_pos : 1 ≤ BP.card :=
      ((Nat.le_div_iff_mul_le hr1).mpr (by omega : 1 * r ≤ t + r - 1)).trans hP_edges
    have hm1 : 1 ≤ m := by
      by_contra hm0; have h0 : M.edgeFinset.card = 0 := by omega
      rw [h0, mul_zero, hHB_edge] at hM_card; omega
    have htm : t ≤ m * (D * r) := by
      have htm1 : t ≤ BP.card * r := by
        have h1 : (t + r - 1) / r * r ≤ BP.card * r := Nat.mul_le_mul_right r hP_edges
        have h2 := Nat.div_add_mod (t + r - 1) r; rw [Nat.mul_comm] at h2
        have h3 := Nat.mod_lt (t + r - 1) hr1; omega
      calc t ≤ BP.card * r := htm1
        _ ≤ D * m * r := Nat.mul_le_mul_right r (hHB_edge ▸ hM_card)
        _ = m * (D * r) := by ring
    have hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P := fun u v huv ↦ by
      obtain ⟨_, heBP⟩ := (edgesToGraph_adj BP u v).mp (hM_le huv)
      have he := Finset.mem_filter.mp heBP
      exact ⟨he.2 u (Sym2.mem_mk_left u v), he.2 v (Sym2.mem_mk_right u v)⟩
    have hsub_match : fib.image (fun G ↦ G ⊓ K) ⊆ krFreeMatchingGraphs r π M := by
      intro G₀ hG₀; obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hG₀
      obtain ⟨hGf, hG_B⟩ := Finset.mem_filter.mp hG
      rw [mem_krFreeMatchingGraphs_iff]
      have h_sup_le : G ⊓ K ⊔ M ≤ G := fun x y hxy ↦ hxy.elim (·.1) fun hMxy ↦ by
        obtain ⟨_, heBP⟩ := (edgesToGraph_adj BP x y).mp (hM_le hMxy)
        have hmem := (mem_graphToEdges_iff (G \ K) _).mp (hG_B ▸ (Finset.mem_filter.mp heBP).1)
        rw [SimpleGraph.mem_edgeSet] at hmem; exact hmem.1
      exact ⟨inf_le_right, ((mem_ftPartGraphs_iff G).mp hGf).1.anti h_sup_le⟩
    have hcard_le : fib.card ≤ (krFreeMatchingGraphs r π M).card := by
      rw [← Finset.card_image_of_injOn (injOn_inf_of_graphToEdges_eq K (ftPartGraphs n r t π) B)]
      exact Finset.card_le_card hsub_match
    have hbound := lemma_Kr_free_matching hr_pow_le_n hπ_bal.2.1 hπ_part.2.2.1 hπ_bal.2.2 hP M
      rfl hM_in_P hM_deg
    exact ⟨m, hm1, htm, (Nat.cast_le.mpr hcard_le).trans hbound⟩

private lemma claim_FtPart_fiber_bound {n r t D : ℕ}
    (hn : Nat.ceil (Real.exp (Real.exp 30)) + 1 ≤ n)
    (hr2 : 2 ≤ r) (hr_ub : (r : ℝ) ≤ Real.log n / (120 * Real.log (Real.log n)))
    (π : Finset (Finset (Fin n))) (hπ : π ∈ balancedPartitions n r)
    (ht1 : 1 ≤ t) (hD_2rr : 2 ^ r * r ≤ D) (hD1 : 1 ≤ D)
    (hB_ent_S : (((graphToEdges (⊤ : SimpleGraph (Fin n))).powersetCard t).card : ℝ) ≤
      (2 : ℝ) ^ ((D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) - (n : ℝ) / (8 * (r : ℝ)) ^ 4 -
        (t : ℝ) - 1))
    (hB_ent_M : ∀ m : ℕ, 1 ≤ m → t ≤ m * (D * r) →
      (((graphToEdges (⊤ : SimpleGraph (Fin n))).powersetCard t).card : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4) -
          (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (t : ℝ) - 1)) :
    ((ftPartGraphs n r t π).card : ℝ) ≤
      (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
        (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (t : ℝ)) := by
  classical
  have hn1 : 1 ≤ n := by have := (cliqueThresholdN₀_bounds hn).2.2.2.2; omega
  have hr1 : 1 ≤ r := by omega
  have hr_pow_le_n := kr_pow_le_n_of_bounds hn hr2 hr_ub
  let K := completePartiteGraph π
  let E : ℝ := (K.edgeFinset.card : ℝ) - (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (t : ℝ)
  let BTop := (graphToEdges (⊤ : SimpleGraph (Fin n))).powersetCard t
  let BAll := (graphToEdges (⊤ \ K)).powersetCard t
  have hBAll_sub : BAll ⊆ BTop := fun B hB ↦ by
    rw [Finset.mem_powersetCard] at hB ⊢
    exact ⟨hB.1.trans (graphToEdges_subset_iff.mpr sdiff_le), hB.2⟩
  let ℱ := ftPartGraphs n r t π
  let fiber : Finset (OffDiagSym2 n) → Finset (SimpleGraph (Fin n)) := fun B ↦
    ℱ.filter fun G ↦ graphToEdges (G \ K) = B
  have hℱ_maps : ∀ G ∈ ℱ, graphToEdges (G \ K) ∈ BAll := fun G hG ↦ by
    rw [mem_ftPartGraphs_iff] at hG; rw [Finset.mem_powersetCard]
    have h_card : (graphToEdges (G \ K)).card = t := by
      have h_eq : K = completePartiteGraph (optPartition n r G) := by rw [hG.2.2]
      rw [h_eq, card_graphToEdges_sdiff_optPartition hn1 hr1 G, hG.2.1]
    exact ⟨graphToEdges_subset_iff.mpr (sdiff_le_sdiff_right le_top), h_card⟩
  have hℱ_sum : (ℱ.card : ℝ) = ∑ B ∈ BAll, ((fiber B).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hℱ_maps
  let B_S := BAll.filter fun B ↦
    ∃ P ∈ π, ∃ v ∈ P, D ≤ (P.filter fun u ↦ ∃ e ∈ B, e.1 = s(v, u)).card
  let B_M := BAll \ B_S
  have hBAll_split : ∑ B ∈ BAll, ((fiber B).card : ℝ) =
      ∑ B ∈ B_S, ((fiber B).card : ℝ) + ∑ B ∈ B_M, ((fiber B).card : ℝ) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hS_sum : ∑ B ∈ B_S, ((fiber B).card : ℝ) ≤ (2 : ℝ) ^ (E - 1) := by
    have hB_S_le : (B_S.card : ℝ) ≤
        (2 : ℝ) ^ ((D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) - (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (t : ℝ) - 1) :=
      (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ BAll)).trans
        (Finset.card_le_card hBAll_sub))).trans hB_ent_S
    calc ∑ B ∈ B_S, ((fiber B).card : ℝ)
        ≤ ∑ _B ∈ B_S, (2 : ℝ) ^ ((K.edgeFinset.card : ℝ) - (D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun B hB ↦ star_fiber_le hπ hD_2rr hD1 (Finset.mem_filter.mp hB).2
      _ = (B_S.card : ℝ) *
            (2 : ℝ) ^ ((K.edgeFinset.card : ℝ) - (D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ ((D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) - (n : ℝ) / (8 * (r : ℝ)) ^ 4 -
              (t : ℝ) - 1) *
            (2 : ℝ) ^ ((K.edgeFinset.card : ℝ) - (D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2)) := by gcongr
      _ = (2 : ℝ) ^ (E - 1) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  have hM_term : ∀ B ∈ B_M, ((fiber B).card : ℝ) ≤ (2 : ℝ) ^ (E - 1) / (BTop.card : ℝ) :=
    fun B hB ↦ by
      have hBm := Finset.mem_sdiff.mp hB
      have hBp := Finset.mem_powersetCard.mp hBm.1
      obtain ⟨m, hm1, htm, hfib_B⟩ := match_fiber_le hn1 hr_pow_le_n hπ ht1 hD1 hBp.1 hBp.2
        fun h ↦ hBm.2 (Finset.mem_filter.mpr ⟨hBm.1, h⟩)
      have hcard_pos : (0 : ℝ) < BTop.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨B, hBAll_sub hBm.1⟩
      rw [le_div_iff₀ hcard_pos]
      calc ((fiber B).card : ℝ) * (BTop.card : ℝ)
          ≤ (2 : ℝ) ^ ((K.edgeFinset.card : ℝ) - (m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4)) *
              (2 : ℝ) ^ ((m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4) -
                (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (t : ℝ) - 1) :=
              mul_le_mul hfib_B (hB_ent_M m hm1 htm) (Nat.cast_nonneg _)
                (Real.rpow_nonneg zero_le_two _)
        _ = (2 : ℝ) ^ (E - 1) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  have hM_sum : ∑ B ∈ B_M, ((fiber B).card : ℝ) ≤ (2 : ℝ) ^ (E - 1) := by
    have hBM_le : (B_M.card : ℝ) ≤ BTop.card :=
      Nat.cast_le.mpr
        ((Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_le_card hBAll_sub))
    calc ∑ B ∈ B_M, ((fiber B).card : ℝ)
        ≤ ∑ _B ∈ B_M, (2 : ℝ) ^ (E - 1) / (BTop.card : ℝ) := Finset.sum_le_sum hM_term
      _ = (B_M.card : ℝ) * ((2 : ℝ) ^ (E - 1) / (BTop.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (BTop.card : ℝ) * ((2 : ℝ) ^ (E - 1) / (BTop.card : ℝ)) := by gcongr
      _ ≤ (2 : ℝ) ^ (E - 1) := by
            rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) BTop.card) with hc0 | hc_pos
            · rw [← hc0]; simp [Real.rpow_nonneg zero_le_two]
            · rw [mul_div_cancel₀ _ hc_pos.ne']
  have h_pow2 : (2 : ℝ) ^ (E - 1) + (2 : ℝ) ^ (E - 1) = (2 : ℝ) ^ E := by
    calc (2 : ℝ) ^ (E - 1) + (2 : ℝ) ^ (E - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (E - 1) := by
            rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ E := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  calc (ℱ.card : ℝ)
      = ∑ B ∈ B_S, ((fiber B).card : ℝ) + ∑ B ∈ B_M, ((fiber B).card : ℝ) := by
          rw [hℱ_sum, hBAll_split]
    _ ≤ (2 : ℝ) ^ E := by linarith [add_le_add hS_sum hM_sum]

private lemma floor_div_rpow_log_bounds {n r k : ℕ} (hk : k ≤ 5)
    (hn : Nat.ceil (Real.exp (Real.exp 30)) + 1 ≤ n)
    (hr2 : 2 ≤ r) (hr_ub : (r : ℝ) ≤ Real.log n / (120 * Real.log (Real.log n))) :
    let D := Nat.floor ((n : ℝ) / (2 ^ 14 * (r : ℝ) ^ k * Real.log n))
    (n : ℝ) / (2 ^ 15 * (r : ℝ) ^ k * Real.log n) ≤ (D : ℝ) ∧ 2 ^ r * r ≤ D ∧ 1 ≤ D := by
  intro D
  obtain ⟨_, hlog_ge, _, hloglog_ge, hn4⟩ := cliqueThresholdN₀_bounds hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hr_le_log : (r : ℝ) ≤ Real.log n := hr_ub.trans (div_le_self hlog_pos.le (by linarith))
  have h_denom : 2 ^ 14 * (r : ℝ) ^ k * Real.log n ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
    have hrk := pow_le_pow_left₀ hr_pos.le hr_le_log k
    have h14 := (by norm_num : (2 : ℝ) ^ 14 ≤ ((10 : ℝ) ^ 9) ^ 5).trans
      (pow_le_pow_left₀ (by positivity) hlog_ge 5)
    calc 2 ^ 14 * (r : ℝ) ^ k * Real.log n ≤ (Real.log n) ^ 5 * (Real.log n) ^ k * Real.log n := by
          gcongr
      _ = (Real.log n) ^ (k + 6) := by ring
      _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) := log_pow_k_le_n_pow_inv40 hn1 (by omega) hlog_ge
  have h_pow : (n : ℝ) ^ (39 / 40 : ℝ) ≤ (n : ℝ) / (2 ^ 14 * (r : ℝ) ^ k * Real.log n) := by
    rw [le_div_iff₀ (by positivity)]
    calc (n : ℝ) ^ (39 / 40 : ℝ) * (2 ^ 14 * (r : ℝ) ^ k * Real.log n)
        ≤ (n : ℝ) ^ (39 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) := by gcongr
      _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have h12 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h4 := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn4 : (4 : ℝ) ≤ n)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h4; exact (Real.le_sqrt_of_sq_le (by norm_num)).trans h4
  have hlt := Nat.lt_floor_add_one ((n : ℝ) / (2 ^ 14 * (r : ℝ) ^ k * Real.log n))
  have h_x_ge2 : (2 : ℝ) ≤ (n : ℝ) / (2 ^ 14 * (r : ℝ) ^ k * Real.log n) :=
    h12.trans ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)).trans h_pow)
  have hD_half : (n : ℝ) / (2 ^ 15 * (r : ℝ) ^ k * Real.log n) ≤ (D : ℝ) := by
    have h2 : (n : ℝ) / (2 ^ 15 * (r : ℝ) ^ k * Real.log n) =
        (n : ℝ) / (2 ^ 14 * (r : ℝ) ^ k * Real.log n) / 2 := by ring
    dsimp only [D]; linarith
  have hD_2rr : 2 ^ r * r ≤ D := by
    have h1 : ((2 ^ r * r : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3600 + 1 / 40 : ℝ) := by
      push_cast
      have hr1 : (r : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
        hr_le_log.trans ((pow_one (Real.log n)).symm.trans_le
          (log_pow_k_le_n_pow_inv40 (k := 1) hn1 (by norm_num) hlog_ge))
      calc (2 : ℝ) ^ r * (r : ℝ) ≤ (n : ℝ) ^ (1 / 3600 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) := by
            gcongr; exact two_pow_r_le_n_pow_inv60 hn1 hlog_pos hloglog_ge hr_ub
        _ = (n : ℝ) ^ (1 / 3600 + 1 / 40 : ℝ) := (Real.rpow_add hn_pos _ _).symm
    have h2 : (n : ℝ) ^ (1 / 3600 + 1 / 40 : ℝ) ≤ (n : ℝ) ^ (39 / 40 : ℝ) / 2 := by
      rw [le_div_iff₀ zero_lt_two]
      have hgap := h12.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1
        (by norm_num : (1 / 2 : ℝ) ≤ 39 / 40 - (1 / 3600 + 1 / 40)))
      calc (n : ℝ) ^ (1 / 3600 + 1 / 40 : ℝ) * 2
          ≤ (n : ℝ) ^ (1 / 3600 + 1 / 40 : ℝ) *
              (n : ℝ) ^ ((39 / 40 : ℝ) - (1 / 3600 + 1 / 40)) := by gcongr
        _ = (n : ℝ) ^ (39 / 40 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h3 : ((2 ^ r * r : ℕ) : ℝ) ≤ (D : ℝ) := by dsimp only [D] at hlt ⊢; linarith
    exact_mod_cast h3
  have hD_pos : 1 ≤ D := by
    have : 4 ≤ 2 ^ r := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hr2)
    nlinarith
  exact ⟨hD_half, hD_2rr, hD_pos⟩

/-- **Balanced fiber upper bound (Claim 6.10):** for all
sufficiently large `n`, all `2 ≤ r ≤ log n / (120 * log (log n))`, every balanced `r`-partition
`π ∈ balancedPartitions n r`, and every integer `1 ≤ t ≤ (8 * log n) ^ (-13) * n ^ 2`,
`|(ftPartGraphs n r t π)| ≤ 2 ^ (e(K_π) - n / (8 * r) ^ 4 - t)`. -/
theorem claim_FtPart_upper :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ r : ℕ,
      2 ≤ r → (r : ℝ) ≤ Real.log n / (120 * Real.log (Real.log n)) →
      ∀ π ∈ balancedPartitions n r, ∀ t : ℕ,
        1 ≤ t → (t : ℝ) ≤ (8 * Real.log n) ^ (-(13 : ℝ)) * (n : ℝ) ^ 2 →
        ((ftPartGraphs n r t π).card : ℝ) ≤
          (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
            (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (t : ℝ)) := by
  refine ⟨Nat.ceil (Real.exp (Real.exp 30)) + 1, fun n hn r hr2 hr_ub π hπ t ht1 ht_ub ↦ ?_⟩
  obtain ⟨_, hlog_ge, h3_237_le, _, hn4⟩ := cliqueThresholdN₀_bounds hn
  have hn1 : 1 ≤ n := by omega
  have hr1 : 1 ≤ r := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
  have hr_le_log : (r : ℝ) ≤ Real.log n := hr_ub.trans (div_le_self hlog_pos.le (by linarith))
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_n2_pow : (((graphToEdges (⊤ : SimpleGraph (Fin n))).powersetCard t).card : ℝ) ≤
      (2 : ℝ) ^ (4 * (t : ℝ) * Real.log n) := by
    calc (((graphToEdges (⊤ : SimpleGraph (Fin n))).powersetCard t).card : ℝ)
        ≤ ((n : ℝ) ^ 2) ^ t := card_powersetCard_top_le
      _ ≤ (((2 : ℝ) ^ (2 * Real.log n)) ^ 2) ^ t := by
          gcongr; exact real_le_two_pow_two_mul_log hn_ge1
      _ = (2 : ℝ) ^ (4 * (t : ℝ) * Real.log n) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast _ t, ← Real.rpow_mul zero_le_two]; congr 1; ring
  have h_rem_le : ∀ {m : ℕ}, 1 ≤ m →
      (n : ℝ) / (8 * (r : ℝ)) ^ 4 + 1 ≤ (m : ℝ) * (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) := by
    intro m hm1
    have hm_half : (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) ≤
        (m : ℝ) * (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) := by
      simpa [one_mul, mul_div_assoc'] using mul_le_mul_of_nonneg_right
        (by exact_mod_cast hm1 : (1 : ℝ) ≤ m) (by positivity : 0 ≤ (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4))
    have h_dom : (1 : ℝ) ≤ (n : ℝ) / (2 ^ 12 * (r : ℝ) ^ 4) := by
      rw [one_le_div (by positivity)]
      have hr4 := pow_le_pow_left₀ hr_pos.le hr_le_log 4
      have h212 := (by norm_num : (2 : ℝ) ^ 12 ≤ ((10 : ℝ) ^ 9) ^ 4).trans
        (pow_le_pow_left₀ (by positivity) hlog_ge 4)
      calc (2 : ℝ) ^ 12 * (r : ℝ) ^ 4 ≤ (Real.log n) ^ 4 * (Real.log n) ^ 4 := by gcongr
        _ = (Real.log n) ^ 8 := by ring
        _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) := log_pow_k_le_n_pow_inv40 hn1 (by norm_num) hlog_ge
        _ ≤ n := (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)).trans_eq (Real.rpow_one _)
    linarith [show (n : ℝ) / (8 * (r : ℝ)) ^ 4 + (n : ℝ) / (2 ^ 12 * (r : ℝ) ^ 4) =
        (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) by ring]
  have hn_s : (n : ℝ) / (8 * (r : ℝ)) ^ 4 + 1 ≤ n := by
    have h1 := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 2 ^ 12)
      (by nlinarith [one_le_pow₀ (n := 4) (by exact_mod_cast hr1 : (1 : ℝ) ≤ r)] :
        (2 : ℝ) ^ 12 ≤ (8 * (r : ℝ)) ^ 4)
    linarith [show (4 : ℝ) ≤ n from by exact_mod_cast hn4]
  by_cases ht_small : (t : ℝ) ≤ (n : ℝ) ^ 2 / (2 ^ 37 * (Real.log n) ^ 15)
  · let D₁ : ℕ := Nat.floor ((n : ℝ) / (2 ^ 14 * (r : ℝ) ^ 5 * Real.log n))
    obtain ⟨hD1_half, hD1_2rr, hD1_pos⟩ :=
      floor_div_rpow_log_bounds (k := 5) (by norm_num) hn hr2 hr_ub
    have h_S_exp : 4 * (t : ℝ) * Real.log n ≤
        (D₁ : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) - (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (t : ℝ) - 1 := by
      have hD_sq : (n : ℝ) ^ 2 / (2 ^ 33 * (Real.log n) ^ 14) ≤ (D₁ : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) :=
        calc (n : ℝ) ^ 2 / (2 ^ 33 * (Real.log n) ^ 14)
            ≤ (n : ℝ) ^ 2 / (2 ^ 33 * (r : ℝ) ^ 12 * (Real.log n) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (by nlinarith [pow_le_pow_left₀ hr_pos.le hr_le_log 12, pow_nonneg hlog_pos.le 2])
          _ = ((n : ℝ) / (2 ^ 15 * (r : ℝ) ^ 5 * Real.log n)) ^ 2 / (8 * (r : ℝ) ^ 2) := by
                field_simp [hr_pos.ne', hlog_pos.ne']; ring
          _ ≤ (D₁ : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) := by gcongr
      have ht5 : 4 * (t : ℝ) * Real.log n + (t : ℝ) ≤
          5 * (n : ℝ) ^ 2 / (2 ^ 37 * (Real.log n) ^ 14) := calc
        4 * (t : ℝ) * Real.log n + (t : ℝ) = (t : ℝ) * (4 * Real.log n + 1) := by ring
        _ ≤ ((n : ℝ) ^ 2 / (2 ^ 37 * (Real.log n) ^ 15)) * (5 * Real.log n) :=
            mul_le_mul ht_small (by linarith) (by positivity) (by positivity)
        _ = 5 * (n : ℝ) ^ 2 / (2 ^ 37 * (Real.log n) ^ 14) := by field_simp [hlog_pos.ne']
      have hn_small : (n : ℝ) / (8 * (r : ℝ)) ^ 4 + 1 ≤
          (n : ℝ) ^ 2 / (2 ^ 34 * (Real.log n) ^ 14) := by
        have h_n2 : 2 ^ 34 * (Real.log n) ^ 14 ≤ n := by
          have h234 := (by norm_num : (2 : ℝ) ^ 34 ≤ ((10 : ℝ) ^ 9) ^ 4).trans
            (pow_le_pow_left₀ (by positivity) hlog_ge 4)
          calc 2 ^ 34 * (Real.log n) ^ 14 ≤ (Real.log n) ^ 4 * (Real.log n) ^ 14 := by gcongr
            _ = (Real.log n) ^ 18 := by ring
            _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) := log_pow_k_le_n_pow_inv40 hn1 (by norm_num) hlog_ge
            _ ≤ n := (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)).trans_eq
                (Real.rpow_one _)
        exact hn_s.trans ((le_div_iff₀ (by positivity)).mpr (by rw [sq]; gcongr))
      have hnn : 0 ≤ (3 / 16 : ℝ) * ((n : ℝ) ^ 2 / (2 ^ 33 * (Real.log n) ^ 14)) := by positivity
      linarith [show (n : ℝ) ^ 2 / (2 ^ 33 * (Real.log n) ^ 14) -
          (5 * (n : ℝ) ^ 2 / (2 ^ 37 * (Real.log n) ^ 14) +
            (n : ℝ) ^ 2 / (2 ^ 34 * (Real.log n) ^ 14)) =
          (3 / 16 : ℝ) * ((n : ℝ) ^ 2 / (2 ^ 33 * (Real.log n) ^ 14)) by ring]
    have h_M_exp : ∀ m : ℕ, 1 ≤ m → t ≤ m * (D₁ * r) →
        4 * (t : ℝ) * Real.log n ≤ (m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4) -
          (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (t : ℝ) - 1 := fun m hm1 htm ↦ by
      have htm_r : (t : ℝ) ≤ (m : ℝ) * ((D₁ : ℝ) * r) := by exact_mod_cast htm
      have hDr : (D₁ : ℝ) * r * (8 * Real.log n) ≤ (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) := by
        have hD1_ub : (D₁ : ℝ) ≤ (n : ℝ) / (2 ^ 14 * (r : ℝ) ^ 5 * Real.log n) :=
          Nat.floor_le (by positivity)
        calc (D₁ : ℝ) * r * (8 * Real.log n)
            ≤ ((n : ℝ) / (2 ^ 14 * (r : ℝ) ^ 5 * Real.log n)) * r * (8 * Real.log n) := by gcongr
          _ = (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) := by field_simp [hr_pos.ne', hlog_pos.ne']; ring
      have ht_bound : 4 * (t : ℝ) * Real.log n + (t : ℝ) ≤
          (m : ℝ) * (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) := calc
        4 * (t : ℝ) * Real.log n + (t : ℝ) = (t : ℝ) * (4 * Real.log n + 1) := by ring
        _ ≤ (m : ℝ) * ((D₁ : ℝ) * r) * (8 * Real.log n) :=
            mul_le_mul htm_r (by linarith) (by positivity) (by positivity)
        _ = (m : ℝ) * ((D₁ : ℝ) * r * (8 * Real.log n)) := by ring
        _ ≤ (m : ℝ) * ((n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4)) := by gcongr
        _ = (m : ℝ) * (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) := by ring
      linarith [h_rem_le hm1, show (m : ℝ) * (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) +
          (m : ℝ) * (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) =
          (m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4) by ring]
    exact claim_FtPart_fiber_bound hn hr2 hr_ub π hπ ht1 hD1_2rr hD1_pos
      (h_n2_pow.trans (Real.rpow_le_rpow_of_exponent_le one_le_two h_S_exp))
      (fun m hm1 htm ↦ h_n2_pow.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
        (h_M_exp m hm1 htm)))
  · push Not at ht_small
    let D₂ : ℕ := Nat.floor ((n : ℝ) / (2 ^ 14 * (r : ℝ) ^ 4 * Real.log n))
    obtain ⟨hD2_half, hD2_2rr, hD2_pos⟩ :=
      floor_div_rpow_log_bounds (k := 4) (by norm_num) hn hr2 hr_ub
    have h_S_exp : 4 * (t : ℝ) * Real.log n ≤
        (D₂ : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) - (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (t : ℝ) - 1 := by
      have hD_sq : (n : ℝ) ^ 2 / (2 ^ 33 * (r : ℝ) ^ 10 * (Real.log n) ^ 2) ≤
          (D₂ : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) := calc
        (n : ℝ) ^ 2 / (2 ^ 33 * (r : ℝ) ^ 10 * (Real.log n) ^ 2)
            = ((n : ℝ) / (2 ^ 15 * (r : ℝ) ^ 4 * Real.log n)) ^ 2 / (8 * (r : ℝ) ^ 2) := by
                field_simp [hr_pos.ne', hlog_pos.ne']; ring
          _ ≤ (D₂ : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) := by gcongr
      have h_8log12 : (n : ℝ) ^ 2 / (8 * Real.log n) ^ 12 ≤
          (n : ℝ) ^ 2 / (2 ^ 33 * (r : ℝ) ^ 10 * (Real.log n) ^ 2) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hr10 := pow_le_pow_left₀ hr_pos.le hr_le_log 10
        calc 2 ^ 33 * (r : ℝ) ^ 10 * (Real.log n) ^ 2
            ≤ (2 : ℝ) ^ 33 * (Real.log n) ^ 10 * (Real.log n) ^ 2 := by gcongr
          _ = (2 : ℝ) ^ 33 * (Real.log n) ^ 12 := by ring
          _ ≤ (8 : ℝ) ^ 12 * (Real.log n) ^ 12 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (8 * Real.log n) ^ 12 := by ring
      have ht_8log : 8 * (t : ℝ) * Real.log n ≤ (n : ℝ) ^ 2 / (8 * Real.log n) ^ 12 := by
        rw [Real.rpow_neg (by positivity), Real.rpow_ofNat] at ht_ub
        calc 8 * (t : ℝ) * Real.log n = (8 * Real.log n) * t := by ring
          _ ≤ (8 * Real.log n) * (((8 * Real.log n) ^ 13)⁻¹ * (n : ℝ) ^ 2) := by gcongr
          _ = (n : ℝ) ^ 2 / (8 * Real.log n) ^ 12 := by
              field_simp [show (0 : ℝ) < 8 * Real.log n by positivity]
      have ht_dom : (t : ℝ) + 4 * (t : ℝ) * Real.log n ≤
          (5 / 8 : ℝ) * ((n : ℝ) ^ 2 / (8 * Real.log n) ^ 12) := by
        have : (t : ℝ) + 4 * (t : ℝ) * Real.log n ≤ (5 / 8 : ℝ) * (8 * (t : ℝ) * Real.log n) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) t]
        linarith [mul_le_mul_of_nonneg_left ht_8log (by norm_num : (0 : ℝ) ≤ 5 / 8)]
      have hn_le_rem : (n : ℝ) ≤ (3 / 8 : ℝ) * ((n : ℝ) ^ 2 / (8 * Real.log n) ^ 12) := by
        have h8log12_le_n : (8 * Real.log n) ^ 12 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have h812 := (by norm_num : (8 : ℝ) ^ 12 ≤ ((10 : ℝ) ^ 9) ^ 3).trans
            (pow_le_pow_left₀ (by positivity) hlog_ge 3)
          calc (8 * Real.log n) ^ 12 = (8 : ℝ) ^ 12 * (Real.log n) ^ 12 := by ring
            _ ≤ (Real.log n) ^ 3 * (Real.log n) ^ 12 := by gcongr
            _ = (Real.log n) ^ 15 := by ring
            _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) := log_pow_k_le_n_pow_inv40 hn1 (by norm_num) hlog_ge
            _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
        have hn_half_ge : (8 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have hn8 : (8 : ℝ) ≤ n := (by linarith : (8 : ℝ) ≤ Real.log n + 1).trans
            ((Real.add_one_le_exp (Real.log n)).trans_eq (Real.exp_log hn_pos))
          have h2 : (8 / 3 : ℝ) ≤ (8 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by norm_num)
          exact h2.trans (Real.rpow_le_rpow (by norm_num) hn8 (by norm_num))
        have hmul : (8 / 3 : ℝ) * (8 * Real.log n) ^ 12 ≤ n :=
          (mul_le_mul hn_half_ge h8log12_le_n (by positivity) (by positivity)).trans_eq
            (by rw [← Real.rpow_add hn_pos]; norm_num)
        have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < (8 * Real.log n) ^ 12)).mpr
          (by nlinarith : (8 / 3 : ℝ) * (n : ℝ) * (8 * Real.log n) ^ 12 ≤ (n : ℝ) ^ 2)
        linarith
      linarith
    have h_ent_sharp :
        (((graphToEdges (⊤ : SimpleGraph (Fin n))).powersetCard t).card : ℝ) ≤
          (2 : ℝ) ^ (32 * (t : ℝ) * Real.log (Real.log n)) := by
      have h_ratio : Real.exp 1 * (n : ℝ) ^ 2 / (2 * (t : ℝ)) ≤ (Real.log n) ^ 16 := by
        have he_le3 := Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
        have ht_inv : ((t : ℝ))⁻¹ ≤ 2 ^ 37 * (Real.log n) ^ 15 / (n : ℝ) ^ 2 := by
          rw [inv_le_iff_one_le_mul₀ ht_pos, div_mul_eq_mul_div,
            one_le_div (by positivity : (0 : ℝ) < (n : ℝ) ^ 2), mul_comm]
          exact ((div_lt_iff₀ (by positivity : 0 < 2 ^ 37 * (Real.log n) ^ 15)).mp ht_small).le
        calc Real.exp 1 * (n : ℝ) ^ 2 / (2 * (t : ℝ))
            = (Real.exp 1 / 2) * ((n : ℝ) ^ 2 * ((t : ℝ))⁻¹) := by ring
          _ ≤ (3 / 2 : ℝ) * ((n : ℝ) ^ 2 * (2 ^ 37 * (Real.log n) ^ 15 / (n : ℝ) ^ 2)) := by gcongr
          _ = (3 * 2 ^ 37 / 2) * (Real.log n) ^ 15 := by field_simp [hn_pos.ne']
          _ ≤ Real.log n * (Real.log n) ^ 15 := by gcongr
          _ = (Real.log n) ^ 16 := by ring
      calc (((graphToEdges (⊤ : SimpleGraph (Fin n))).powersetCard t).card : ℝ)
          ≤ (Real.exp 1 * (n : ℝ) ^ 2 / (2 * (t : ℝ))) ^ t := choose_two_choose_le_exp_div ht1
        _ ≤ ((Real.log n) ^ 16) ^ t := pow_le_pow_left₀ (by positivity) h_ratio t
        _ ≤ (((2 : ℝ) ^ (2 * Real.log (Real.log n))) ^ 16) ^ t := by
            gcongr; exact real_le_two_pow_two_mul_log (le_trans (by norm_num) hlog_ge)
        _ = (2 : ℝ) ^ (32 * (t : ℝ) * Real.log (Real.log n)) := by
            rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast _ t, ← Real.rpow_mul zero_le_two]; congr 1; ring
    have h_M_exp : ∀ m : ℕ, 1 ≤ m → t ≤ m * (D₂ * r) →
        32 * (t : ℝ) * Real.log (Real.log n) ≤ (m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4) -
          (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (t : ℝ) - 1 := fun m hm1 htm ↦ by
      have htm_r : (t : ℝ) ≤ (m : ℝ) * ((D₂ : ℝ) * r) := by exact_mod_cast htm
      have hlog_r_ge : 120 * Real.log (Real.log n) ≤ Real.log n / (r : ℝ) := by
        rw [le_div_iff₀ hr_pos]
        linarith [(le_div_iff₀ (by positivity : 0 < 120 * Real.log (Real.log n))).mp hr_ub]
      have h_n_div : (D₂ : ℝ) * r * (8 * (Real.log n / r)) ≤ (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) := by
        have hD2_ub : (D₂ : ℝ) ≤ (n : ℝ) / (2 ^ 14 * (r : ℝ) ^ 4 * Real.log n) :=
          Nat.floor_le (by positivity)
        calc (D₂ : ℝ) * r * (8 * (Real.log n / r))
            ≤ ((n : ℝ) / (2 ^ 14 * (r : ℝ) ^ 4 * Real.log n)) * r * (8 * (Real.log n / r)) := by
              gcongr
          _ = (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) := by field_simp [hr_pos.ne', hlog_pos.ne']; ring
      have h_t_half : 32 * (t : ℝ) * Real.log (Real.log n) + (t : ℝ) ≤
          (m : ℝ) * (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) := calc
        32 * (t : ℝ) * Real.log (Real.log n) + (t : ℝ)
            = (t : ℝ) * (32 * Real.log (Real.log n) + 1) := by ring
        _ ≤ (m : ℝ) * ((D₂ : ℝ) * r) * (8 * (Real.log n / r)) :=
            mul_le_mul htm_r (by linarith) (by positivity) (by positivity)
        _ = (m : ℝ) * ((D₂ : ℝ) * r * (8 * (Real.log n / r))) := by ring
        _ ≤ (m : ℝ) * ((n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4)) := by gcongr
        _ = (m : ℝ) * (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) := by ring
      linarith [h_rem_le hm1, show (m : ℝ) * (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) +
          (m : ℝ) * (n : ℝ) / (2 ^ 11 * (r : ℝ) ^ 4) =
          (m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4) by ring]
    exact claim_FtPart_fiber_bound hn hr2 hr_ub π hπ ht1 hD2_2rr hD2_pos
      (h_n2_pow.trans (Real.rpow_le_rpow_of_exponent_le one_le_two h_S_exp))
      (fun m hm1 htm ↦ h_ent_sharp.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
        (h_M_exp m hm1 htm)))

end ClaimFtPart

/-! ### 3. Quantitative and Asymptotic Structure Theorems (Theorem 1.2) -/

section CliqueFreeMain

/-- **Quantitative typical-structure bound** (Section 6.7): for all sufficiently large `n` and all
`2 ≤ r ≤ log n / (121 * log (log n))`, the number of non-`r`-partite `K_{r+1}`-free subgraphs of
`K_n` satisfies `|(cliqueFreeGraphs n (r + 1) \ colorableGraphs n r)| ≤`
`2 ^ (-n / (10 * r) ^ 4) * |(colorableGraphs n r)|`. -/
theorem thm_clique_free_quantitative :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ r : ℕ,
      2 ≤ r → (r : ℝ) ≤ Real.log n / (121 * Real.log (Real.log n)) →
      (((@SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _))
          (cliqueFreeGraphs n (r + 1)) (colorableGraphs n r)).card : ℝ) ≤
        (2 : ℝ) ^ (-(n : ℝ) / (10 * (r : ℝ)) ^ 4) * ((colorableGraphs n r).card : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := thm_almost_all_almost_partite
  obtain ⟨N₂, hN₂⟩ := lemma_number_graphs_close_to_unbalanced
  obtain ⟨N₃, hN₃⟩ := lemma_number_r_col
  obtain ⟨N₄, hN₄⟩ := claim_FtPart_upper
  let N₀ := max (max N₁ N₂) (max N₃ (max N₄ (Nat.ceil (Real.exp (Real.exp 30)) + 1)))
  refine ⟨N₀, fun n hn r hr2 hr_ub ↦ ?_⟩
  classical
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : N₄ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  obtain ⟨_, hlog_ge, _, hloglog_ge, _⟩ := cliqueThresholdN₀_bounds
    (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn)
  have hn_pos1 : 1 ≤ n := by omega
  have hr_pos1 : 1 ≤ r := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos1
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos1
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
  have hloglog_pos : 0 < Real.log (Real.log n) := lt_of_lt_of_le (by positivity) hloglog_ge
  have hr_ub120 : (r : ℝ) ≤ Real.log n / (120 * Real.log (Real.log n)) :=
    hr_ub.trans (div_le_div_of_nonneg_left hlog_pos.le (by positivity) (by linarith))
  have hr_le_log : (r : ℝ) ≤ Real.log n := hr_ub120.trans (div_le_self hlog_pos.le (by linarith))
  let δ : ℝ := (8 * Real.log n) ^ (-(15 : ℝ))
  let T : ℕ := Nat.floor (δ * (n : ℝ) ^ 2)
  let Fbal := (balancedPartitions n r).biUnion fun π ↦
    (Finset.Icc 1 T).biUnion fun t ↦ ftPartGraphs n r t π
  let Dset := @SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _))
    (cliqueFreeGraphs n (r + 1)) (colorableGraphs n r)
  have hcover : Dset ⊆ farCliqueFreeGraphs n r ∪ graphsCloseToUnbalanced n r ∪ Fbal := by
    intro G hG; rw [Finset.mem_sdiff, mem_cliqueFreeGraphs_iff] at hG
    rcases hG with ⟨hG_cf, hG_ncol⟩
    have ht_pos : 1 ≤ optMonoDist n r G := by
      by_contra ht0
      exact hG_ncol ((optMonoDist_eq_zero_iff_mem_colorableGraphs hn_pos1 hr_pos1 G).mp (by omega))
    by_cases hfar : δ * (n : ℝ) ^ 2 < (optMonoDist n r G : ℝ)
    · refine Finset.mem_union_left _ (Finset.mem_union_left _
        ((mem_farCliqueFreeGraphs_iff G).mpr ⟨hG_cf, fun c ↦
          hfar.trans_le (by exact_mod_cast optMonoDist_le_monoEdgeFinset_card G c)⟩))
    · push Not at hfar
      let π := optPartition n r G
      by_cases hbal : π ∈ balancedPartitions n r
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨π, hbal, Finset.mem_biUnion.mpr
          ⟨optMonoDist n r G, Finset.mem_Icc.mpr ⟨ht_pos, Nat.le_floor hfar⟩,
            (mem_ftPartGraphs_iff G).mpr ⟨hG_cf, rfl, rfl⟩⟩⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_graphsCloseToUnbalanced_iff n r G).mpr ⟨π, ?_, ?_⟩))
        · rw [← rPartitions_sdiff_balancedPartitions n r, Finset.mem_sdiff]
          exact ⟨optPartition_mem hn_pos1 hr_pos1 G, hbal⟩
        · have h_eq_card : (G \ completePartiteGraph π).edgeFinset.card = optMonoDist n r G := by
            convert @card_edgeFinset_sdiff_optPartition n r hn_pos1 hr_pos1 G
              (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _))
          rw [h_eq_card]; refine hfar.trans ?_
          rw [show δ = ((8 * Real.log n) ^ 15)⁻¹ by
            dsimp only [δ]; rw [Real.rpow_neg (by positivity), Real.rpow_ofNat], inv_mul_eq_div]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          have hr2_log := pow_le_pow_left₀ hr_pos.le hr_le_log 2
          calc ((r : ℝ) * Real.log n) ^ 2 = (r : ℝ) ^ 2 * (Real.log n) ^ 2 := by ring
            _ ≤ (Real.log n) ^ 2 * (Real.log n) ^ 2 := by gcongr
            _ = (Real.log n) ^ 4 := by ring
            _ ≤ (8 : ℝ) ^ 15 * (Real.log n) ^ 11 := by
                have hge1 : 1 ≤ (8 : ℝ) ^ 15 * (Real.log n) ^ 7 :=
                  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
                linarith [mul_le_mul_of_nonneg_left hge1 (pow_nonneg hlog_pos.le 4),
                  show (Real.log n) ^ 4 * ((8 : ℝ) ^ 15 * (Real.log n) ^ 7) =
                    (8 : ℝ) ^ 15 * (Real.log n) ^ 11 by ring]
            _ ≤ (8 : ℝ) ^ 15 * (Real.log n) ^ 15 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num))
                  (by positivity)
            _ = (8 * Real.log n) ^ 15 := by ring
  have hcard_union : (Dset.card : ℝ) ≤ ((farCliqueFreeGraphs n r).card : ℝ) +
      ((graphsCloseToUnbalanced n r).card : ℝ) + (Fbal.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcol_ge_turan :
      (2 : ℝ) ^ (SimpleGraph.turanNumber n r : ℝ) ≤ ((colorableGraphs n r).card : ℝ) := by
    have h_nat := two_pow_turanNumber_le_card_colorable n r hr_pos1
    have h_eq : ((Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G ↦ G.Colorable r)) =
        colorableGraphs n r := by ext G; simp [mem_colorableGraphs_iff]
    rw [h_eq] at h_nat
    simpa [Real.rpow_natCast] using
      (Nat.cast_le.mpr h_nat : ((2 ^ SimpleGraph.turanNumber n r : ℕ) : ℝ) ≤ _)
  have hfar_col : ((farCliqueFreeGraphs n r).card : ℝ) ≤
      (2 : ℝ) ^ (-(n : ℝ)) * ((colorableGraphs n r).card : ℝ) := calc
    ((farCliqueFreeGraphs n r).card : ℝ) ≤ (2 : ℝ) ^ ((SimpleGraph.turanNumber n r : ℝ) - n) :=
        hN₁ n hn1 r hr2 hr_ub
    _ = (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (SimpleGraph.turanNumber n r : ℝ) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-(n : ℝ)) * ((colorableGraphs n r).card : ℝ) := by gcongr
  have hunbal_col : ((graphsCloseToUnbalanced n r).card : ℝ) ≤
      (2 : ℝ) ^ (-(n : ℝ)) * ((colorableGraphs n r).card : ℝ) := calc
    ((graphsCloseToUnbalanced n r).card : ℝ) ≤ (2 : ℝ) ^ ((SimpleGraph.turanNumber n r : ℝ) - n) :=
        hN₂ n hn2 r hr2 hr_le_log
    _ = (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (SimpleGraph.turanNumber n r : ℝ) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-(n : ℝ)) * ((colorableGraphs n r).card : ℝ) := by gcongr
  have hFbal_bound : (Fbal.card : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / (8 * (r : ℝ)) ^ 4) *
      ∑ π ∈ rPartitions n r, (2 : ℝ) ^ ((completePartiteGraph π).edgeFinset.card : ℝ) := by
    have hcard_bi : (Fbal.card : ℝ) ≤ ∑ π ∈ balancedPartitions n r,
        ∑ t ∈ Finset.Icc 1 T, ((ftPartGraphs n r t π).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : Fbal.card ≤ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
    have h_geom : ∑ t ∈ Finset.Icc 1 T, (2 : ℝ) ^ (-(t : ℝ)) ≤ 1 := by
      have hIcc : Finset.Icc 1 T = (Finset.range T).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨t - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
      have h_sub : ∑ t ∈ Finset.Icc 1 T, (2 : ℝ) ^ (-(t : ℝ)) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k := by
        rw [hIcc, Finset.sum_map, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow,
          show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, pow_succ']
      have h_geo : ∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k ≤ 2 := by
        induction T with
        | zero => norm_num
        | succ m ih =>
            rw [Finset.sum_range_succ']
            linarith [show ∑ x ∈ Finset.range m, (1 / 2 : ℝ) ^ (x + 1) =
                (1 / 2 : ℝ) * ∑ x ∈ Finset.range m, (1 / 2 : ℝ) ^ x by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      linarith
    have h_inner : ∀ π ∈ balancedPartitions n r,
        ∑ t ∈ Finset.Icc 1 T, ((ftPartGraphs n r t π).card : ℝ) ≤
          (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
            (n : ℝ) / (8 * (r : ℝ)) ^ 4) := fun π hπ ↦ by
      have hterm : ∀ t ∈ Finset.Icc 1 T, ((ftPartGraphs n r t π).card : ℝ) ≤
          (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
            (n : ℝ) / (8 * (r : ℝ)) ^ 4) * (2 : ℝ) ^ (-(t : ℝ)) := fun t ht ↦ by
        rw [Finset.mem_Icc] at ht
        have hδ_le : δ ≤ (8 * Real.log n) ^ (-(13 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have ht_le13 : (t : ℝ) ≤ (8 * Real.log n) ^ (-(13 : ℝ)) * (n : ℝ) ^ 2 :=
          ((Nat.cast_le.mpr ht.2).trans (Nat.floor_le (by positivity))).trans
            (mul_le_mul_of_nonneg_right hδ_le (by positivity))
        refine (hN₄ n hn4 r hr2 hr_ub120 π hπ t ht.1 ht_le13).trans_eq ?_
        rw [← Real.rpow_add zero_lt_two]; rfl
      exact (Finset.sum_le_sum hterm).trans ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_of_le_one_right (Real.rpow_nonneg zero_le_two _) h_geom))
    calc (Fbal.card : ℝ)
        ≤ ∑ π ∈ balancedPartitions n r,
            (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
              (n : ℝ) / (8 * (r : ℝ)) ^ 4) := hcard_bi.trans (Finset.sum_le_sum h_inner)
      _ = (2 : ℝ) ^ (-(n : ℝ) / (8 * (r : ℝ)) ^ 4) * ∑ π ∈ balancedPartitions n r,
            (2 : ℝ) ^ ((completePartiteGraph π).edgeFinset.card : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) / (8 * (r : ℝ)) ^ 4) * ∑ π ∈ rPartitions n r,
            (2 : ℝ) ^ ((completePartiteGraph π).edgeFinset.card : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (balancedPartitions_subset_rPartitions n r) fun _ _ _ ↦ Real.rpow_nonneg zero_le_two _)
            (Real.rpow_nonneg zero_le_two _)
  have hcol_sum_2 :
      ∑ π ∈ rPartitions n r, (2 : ℝ) ^ ((completePartiteGraph π).edgeFinset.card : ℝ) ≤
        2 * ((colorableGraphs n r).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun π _ ↦ Real.rpow_natCast (2 : ℝ) _)]
    have hexp : -(n : ℝ) / (5 * (r : ℝ) ^ 4) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn_pos.le) (by positivity)
    exact (hN₃ n hn3 r hr2 hr_le_log).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two hexp]) (Nat.cast_nonneg _))
  have hFbal_col : (Fbal.card : ℝ) ≤
      (2 : ℝ) ^ (-(n : ℝ) / (8 * (r : ℝ)) ^ 4 + 1) * ((colorableGraphs n r).card : ℝ) :=
    (hFbal_bound.trans (mul_le_mul_of_nonneg_left hcol_sum_2
      (Real.rpow_nonneg zero_le_two _))).trans_eq
      (by rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring)
  have h_coeff : 2 * (2 : ℝ) ^ (-(n : ℝ)) + (2 : ℝ) ^ (-(n : ℝ) / (8 * (r : ℝ)) ^ 4 + 1) ≤
      (2 : ℝ) ^ (-(n : ℝ) / (10 * (r : ℝ)) ^ 4) := by
    have hr4_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hr_pos1)
    have h1 : (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ) / (8 * (r : ℝ)) ^ 4) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [neg_div, neg_le_neg_iff]; exact div_le_self hn_pos.le (by nlinarith)
    have h_21 : 2 * (2 : ℝ) ^ (-(n : ℝ)) + (2 : ℝ) ^ (-(n : ℝ) / (8 * (r : ℝ)) ^ 4 + 1) ≤
        (2 : ℝ) ^ (-(n : ℝ) / (8 * (r : ℝ)) ^ 4 + 2) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_ofNat]
      linarith
    refine h_21.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have hn_ge_10r4 : 2 ≤ (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (n : ℝ) / (10 * (r : ℝ)) ^ 4 := by
      have h_diff : (n : ℝ) / (8 * (r : ℝ)) ^ 4 - (n : ℝ) / (10 * (r : ℝ)) ^ 4 =
          ((10 ^ 4 - 8 ^ 4 : ℝ) / (8 ^ 4 * 10 ^ 4)) * ((n : ℝ) / (r : ℝ) ^ 4) := by
        field_simp [hr_pos.ne']
      have h_r4 := (pow_le_pow_left₀ hr_pos.le hr_le_log 4).trans
        (log_pow_k_le_n_pow_inv40 hn_pos1 (by norm_num) hlog_ge)
      have hn_r4 : 10 ^ 5 * (r : ℝ) ^ 4 ≤ n := by
        have h105 := (by norm_num : (10 ^ 5 : ℝ) ≤ ((10 : ℝ) ^ 9) ^ 2).trans
          (pow_le_pow_left₀ (by positivity) hlog_ge 2)
        calc (10 ^ 5 : ℝ) * (r : ℝ) ^ 4 ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) := by
              gcongr; exact h105.trans (log_pow_k_le_n_pow_inv40 hn_pos1 (by norm_num) hlog_ge)
          _ = (n : ℝ) ^ (1 / 40 + 1 / 40 : ℝ) := (Real.rpow_add hn_pos _ _).symm
          _ ≤ n := (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast hn_pos1 : (1 : ℝ) ≤ n) (by norm_num)).trans_eq (Real.rpow_one _)
      have hdiv_ge : 10 ^ 5 ≤ (n : ℝ) / (r : ℝ) ^ 4 := (le_div_iff₀ (by positivity)).mpr hn_r4
      rw [h_diff]; nlinarith
    rw [neg_div, neg_div]; linarith
  calc (Dset.card : ℝ)
      ≤ ((farCliqueFreeGraphs n r).card : ℝ) + ((graphsCloseToUnbalanced n r).card : ℝ) +
          (Fbal.card : ℝ) := hcard_union
    _ ≤ (2 * (2 : ℝ) ^ (-(n : ℝ)) + (2 : ℝ) ^ (-(n : ℝ) / (8 * (r : ℝ)) ^ 4 + 1)) *
          ((colorableGraphs n r).card : ℝ) := by linarith [hfar_col, hunbal_col, hFbal_col]
    _ ≤ (2 : ℝ) ^ (-(n : ℝ) / (10 * (r : ℝ)) ^ 4) * ((colorableGraphs n r).card : ℝ) :=
        mul_le_mul_of_nonneg_right h_coeff (Nat.cast_nonneg _)

/-- **Theorem 1.2 (Section 1.1):** If `r : ℕ → ℕ` satisfies
`2 ≤ r n ≤ log n / (121 * log (log n))` for all sufficiently large `n`, then almost all
`K_{r(n) + 1}`-free subgraphs of `K_n` are `r(n)`-partite, in the sense that
`|(colorableGraphs n (r n))| / |(cliqueFreeGraphs n (r n + 1))| → 1` as `n → ∞`. -/
theorem thm_clique_free (r : ℕ → ℕ)
    (hr : ∀ᶠ n in Filter.atTop,
      2 ≤ r n ∧ (r n : ℝ) ≤ Real.log n / (121 * Real.log (Real.log n))) :
    Filter.Tendsto
      (fun n ↦ ((colorableGraphs n (r n)).card : ℝ) /
        ((cliqueFreeGraphs n (r n + 1)).card : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  obtain ⟨N₀, hN₀⟩ := thm_clique_free_quantitative
  let ε : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n : ℝ) / (10 * (r n : ℝ)) ^ 4)
  have h_ev := (Filter.eventually_ge_atTop (max N₀ (Nat.ceil (Real.exp (Real.exp 30)) + 1))).and hr
  have h_squeeze : ∀ᶠ n : ℕ in Filter.atTop,
      1 - ε n ≤ ((colorableGraphs n (r n)).card : ℝ) / ((cliqueFreeGraphs n (r n + 1)).card : ℝ) ∧
      ((colorableGraphs n (r n)).card : ℝ) / ((cliqueFreeGraphs n (r n + 1)).card : ℝ) ≤ 1 := by
    refine h_ev.mono fun n ⟨hn, hr2, hr_ub⟩ ↦ ?_
    have hsub := colorableGraphs_subset_cliqueFreeGraphs n (r n)
    have hcol_pos : 0 < (colorableGraphs n (r n)).card :=
      Finset.card_pos.mpr ⟨⊥, (mem_colorableGraphs_iff _ _ _).mpr
        ⟨SimpleGraph.Coloring.mk (fun _ ↦ ⟨0, by omega⟩) fun hadj _ ↦ hadj⟩⟩
    have hcf_pos := lt_of_lt_of_le hcol_pos (Finset.card_le_card hsub)
    have hcol_rpos : (0 : ℝ) < ((colorableGraphs n (r n)).card : ℝ) := Nat.cast_pos.mpr hcol_pos
    have hcf_rpos : (0 : ℝ) < ((cliqueFreeGraphs n (r n + 1)).card : ℝ) := Nat.cast_pos.mpr hcf_pos
    let Dset := @SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _))
      (cliqueFreeGraphs n (r n + 1)) (colorableGraphs n (r n))
    have hcard_split : ((cliqueFreeGraphs n (r n + 1)).card : ℝ) =
        ((colorableGraphs n (r n)).card : ℝ) + (Dset.card : ℝ) := by
      change _ = _ + ((cliqueFreeGraphs n (r n + 1) \ colorableGraphs n (r n)).card : ℝ)
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card hsub).symm |>.trans (add_comm _ _)
    have hq : (Dset.card : ℝ) ≤ ε n * ((colorableGraphs n (r n)).card : ℝ) :=
      hN₀ n (le_trans (le_max_left _ _) hn) (r n) hr2 hr_ub
    have h_ratio_le : ((cliqueFreeGraphs n (r n + 1)).card : ℝ) ≤
        (1 + ε n) * ((colorableGraphs n (r n)).card : ℝ) := by linarith
    have h_inv_ge : 1 - ε n ≤
        ((colorableGraphs n (r n)).card : ℝ) / ((cliqueFreeGraphs n (r n + 1)).card : ℝ) := by
      rw [le_div_iff₀ hcf_rpos]
      rcases le_or_gt (1 - ε n) 0 with hle0 | hgt0
      · exact (mul_nonpos_of_nonpos_of_nonneg hle0 hcf_rpos.le).trans hcol_rpos.le
      · calc (1 - ε n) * ((cliqueFreeGraphs n (r n + 1)).card : ℝ)
            ≤ (1 - ε n) * ((1 + ε n) * ((colorableGraphs n (r n)).card : ℝ)) :=
              mul_le_mul_of_nonneg_left h_ratio_le hgt0.le
          _ = (1 - (ε n) ^ 2) * ((colorableGraphs n (r n)).card : ℝ) := by ring
          _ ≤ 1 * ((colorableGraphs n (r n)).card : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (ε n)]) hcol_rpos.le
          _ = ((colorableGraphs n (r n)).card : ℝ) := one_mul _
    exact ⟨h_inv_ge, (div_le_one hcf_rpos).mpr (by exact_mod_cast Finset.card_le_card hsub)⟩
  have h_err_to_zero : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have h_sqrt_to_zero :
        Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-Real.sqrt (n : ℝ))) Filter.atTop (nhds 0) := by
      refine (Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).atBot_mul_const
        (Real.log_pos one_lt_two))).congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) (-Real.sqrt (n : ℝ))]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg zero_le_two _) ?_
      h_sqrt_to_zero
    refine h_ev.mono fun n ⟨hn, hr2, hr_ub⟩ ↦ ?_
    obtain ⟨_, hlog_ge, _, _, _⟩ := cliqueThresholdN₀_bounds (le_trans (le_max_right _ _) hn)
    have hn1 : 1 ≤ n := by omega
    have hr1 : 1 ≤ r n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hr_pos : (0 : ℝ) < r n := Nat.cast_pos.mpr hr1
    have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
    have hr_le_log := hr_ub.trans (div_le_self hlog_pos.le (by linarith))
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h104 := (by norm_num : (10 : ℝ) ^ 4 ≤ ((10 : ℝ) ^ 9) ^ 2).trans
      (pow_le_pow_left₀ (by positivity) hlog_ge 2)
    have hr4 := pow_le_pow_left₀ hr_pos.le hr_le_log 4
    have h6 : (10 : ℝ) ^ 4 * (r n : ℝ) ^ 4 ≤ (n : ℝ) ^ (1 / 40 : ℝ) := calc
      (10 : ℝ) ^ 4 * (r n : ℝ) ^ 4 ≤ (Real.log n) ^ 2 * (Real.log n) ^ 4 := by gcongr
      _ = (Real.log n) ^ 6 := by ring
      _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) := log_pow_k_le_n_pow_inv40 hn1 (by norm_num) hlog_ge
    calc Real.sqrt (n : ℝ) * (10 * (r n : ℝ)) ^ 4
        = Real.sqrt (n : ℝ) * ((10 : ℝ) ^ 4 * (r n : ℝ) ^ 4) := by ring
      _ ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) := by gcongr
      _ ≤ n := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
          exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
            (by norm_num)).trans_eq (Real.rpow_one _)
  have h_lower_lim : Filter.Tendsto (fun n : ℕ ↦ 1 - ε n) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h_err_to_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_lim tendsto_const_nhds
    (h_squeeze.mono fun _ h ↦ h.1) (h_squeeze.mono fun _ h ↦ h.2)

/-- Non-vacuity witness for `thm_clique_free`: the schedule
`r n = max 2 ⌊log n / (121 * log (log n))⌋₊` satisfies both `2 ≤ r n ≤ log n / (121 * log (log n))`
for all sufficiently large `n` and `r n → ∞` as `n → ∞`. -/
theorem exists_growing_clique_free_schedule :
    ∃ r : ℕ → ℕ,
      (∀ᶠ n in Filter.atTop,
        2 ≤ r n ∧ (r n : ℝ) ≤ Real.log n / (121 * Real.log (Real.log n))) ∧
      Filter.Tendsto (fun n ↦ (r n : ℝ)) Filter.atTop Filter.atTop := by
  let r : ℕ → ℕ := fun n ↦ max 2 (Nat.floor (Real.log n / (121 * Real.log (Real.log n))))
  have hlog_div : Filter.Tendsto (fun n : ℕ ↦ Real.log n / (121 * Real.log (Real.log n)))
      Filter.atTop Filter.atTop := by
    have h_sqrt := Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (h_sqrt.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 242))
    refine (Filter.eventually_ge_atTop (Nat.ceil (Real.exp (Real.exp 30)) + 1)).mono fun n hn ↦ ?_
    obtain ⟨_, hlog_ge, _, hloglog_ge, _⟩ := cliqueThresholdN₀_bounds hn
    have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
    have hloglog_pos : 0 < Real.log (Real.log n) := lt_of_lt_of_le (by positivity) hloglog_ge
    have hloglog_le : Real.log (Real.log n) ≤ 2 * Real.sqrt (Real.log n) := by
      have hy := (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlog_pos)).trans
        (by linarith : Real.sqrt (Real.log n) - 1 ≤ Real.sqrt (Real.log n))
      have h_twice : Real.log (Real.log n) = 2 * Real.log (Real.sqrt (Real.log n)) := by
        rw [← Real.sq_sqrt hlog_pos.le, Real.log_pow]; norm_num
      linarith
    calc (1 / 242 : ℝ) * Real.sqrt (Real.log n)
        = Real.log n / (242 * Real.sqrt (Real.log n)) := by
            have hsq := Real.mul_self_sqrt hlog_pos.le
            field_simp [(Real.sqrt_pos.mpr hlog_pos).ne']; linarith
      _ ≤ Real.log n / (121 * Real.log (Real.log n)) :=
            div_le_div_of_nonneg_left hlog_pos.le (by positivity) (by linarith)
  refine ⟨r, ?_, ?_⟩
  · refine ((Filter.eventually_ge_atTop (Nat.ceil (Real.exp (Real.exp 30)) + 1)).and
        (hlog_div.eventually (Filter.eventually_ge_atTop (2 : ℝ)))).mono fun n ⟨hn, h2⟩ ↦ ?_
    have hr_eq : r n = Nat.floor (Real.log n / (121 * Real.log (Real.log n))) :=
      max_eq_right (Nat.le_floor h2)
    exact ⟨le_max_left _ _, hr_eq ▸ Nat.floor_le (by positivity)⟩
  · rw [Filter.tendsto_atTop]; intro B
    refine (hlog_div.eventually (Filter.eventually_ge_atTop (B + 1 : ℝ))).mono fun n hn ↦ ?_
    have hlt := Nat.lt_floor_add_one (Real.log n / (121 * Real.log (Real.log n)))
    exact (by linarith : B ≤ (Nat.floor (Real.log n / (121 * Real.log (Real.log n))) : ℝ)).trans
      (Nat.cast_le.mpr (le_max_right _ _))

end CliqueFreeMain

end Papers.arxiv_1910_09208

end
