module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Coviello Gonzalez, Marek Chrobak, "A
   Waste-Efficient Algorithm for Single-Droplet Sample Preparation on Microfluidic Chips",
   arXiv:1908.09618, https://arxiv.org/abs/1908.09618. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_1908_09618.Converters
public import Papers.arxiv_1908_09618.ConvertersOne
public import Papers.arxiv_1908_09618.Coupling
public import Papers.arxiv_1908_09618.Dyadic
public import Papers.arxiv_1908_09618.MixingGraph
public import Papers.arxiv_1908_09618.StepBuilder

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm RPR-IS, Claim 1, Lemma 1, and Theorem 1 (Sections 3 and 5)

This module formalizes Algorithm `RPR-IS` (Recursive Precision Reduction with Initial Shift)
and its complete waste analysis from Sections 3 and 5 of Coviello Gonzalez and Chrobak
(`arXiv:1908.09618`).

## Main definitions

- `Papers.arxiv_1908_09618.IntervalIdx`: the five length-`1/4` intervals `S₁, …, S₅`.
- `Papers.arxiv_1908_09618.IsBaseTarget` and `baseGraph`: base set `ℬ` and graphs `B₁, …, B₄`
  (plus symmetric twins).
- `Papers.arxiv_1908_09618.rprGraph` and `rprTrace`: the Recursive Precision Reduction (RPR)
  process and its converter-call trace.
- `Papers.arxiv_1908_09618.initialShiftConverter`: the `(i : 0, j : 1 / 2 ^ k)`-converter `C₀`
  of the Initial Shift (IS) procedure.
- `Papers.arxiv_1908_09618.rprisGraph`: the full Algorithm `RPR-IS`.

## Main results

- `Papers.arxiv_1908_09618.claim_unused_converters`: **Claim 1** (`cla: unused converters`) —
  converters `C¹_{6,1}`, `C¹_{3,2}` (and symmetric `C⁵_{1,6}`, `C⁵_{2,3}`, plus all `C^k_{1,1}`)
  are never used in the RPR construction of `G₀`.
- `Papers.arxiv_1908_09618.rprTrace_at_most_one_waste_two`: Lemma 1 step (iii) — at most one
  waste-2 converter (`C¹_{1,3}` or `C⁵_{3,1}`) is used across the entire RPR recursion.
- `Papers.arxiv_1908_09618.lemma_rpr_numSinks_le`: **Lemma 1** (`lem: sink nodes in hatG'`) —
  for every dyadic `t₀ ∈ [1/4, 3/4]`, `((rprGraph t₀).numSinks : ℚ) ≤ (precision t₀ : ℚ) / 2 + 3`.
- `Papers.arxiv_1908_09618.theorem_waste_bound`: **Theorem 1** (`thm: waste bound`) — for every
  dyadic `t ∈ (0, 1)`, `rprisGraph t` has binary inputs, produces `t`, and has waste at most
  `(precision t + leadingBits t : ℚ) / 2 + 2`.
-/

public section

namespace Papers.arxiv_1908_09618

/-! ### Helper Lemmas for Binary-Input Relabeling and Symmetry -/

/-- Input configuration of an affine relabeling `c ↦ a + b * c` of a binary-input mixing graph. -/
theorem inputConfig_relabel_of_binary {G : MixingGraph} (hbin : G.HasBinaryInputs) (a b : ℚ) :
    (G.relabel a b).inputConfig =
      Multiset.replicate (G.inputConfig.count 0) a +
        Multiset.replicate (G.inputConfig.count 1) (a + b) := by
  conv_lhs =>
    rw [MixingGraph.inputConfig_relabel, MixingGraph.inputConfig_eq_replicate_of_binary hbin,
      Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate]
  simp only [mul_zero, add_zero, mul_one]

/-- Affine relabeling preserves production of the relabeled target concentration. -/
theorem produces_relabel_of_produces {G : MixingGraph} {t : ℚ} (h : G.Produces t) (a b : ℚ) :
    (G.relabel a b).Produces (a + b * t) := by
  rw [MixingGraph.produces_iff, MixingGraph.outputConfig_relabel]
  exact Multiset.mem_map_of_mem _ ((MixingGraph.produces_iff G t).mp h)

/-- Symmetric counterpart of `not_mem_open_half_one_of_count_one_le_one`:
any binary-input mixing graph with at most one `0` input cannot produce any output in `(0, 1/2)`.
-/
theorem not_mem_open_zero_half_of_count_zero_le_one {G : MixingGraph} (hbin : G.HasBinaryInputs)
    (hc0 : G.inputConfig.count 0 ≤ 1) {x : ℚ} (hx : x ∈ G.outputConfig) :
    ¬(0 < x ∧ x < 1 / 2) := by
  rintro ⟨h0, hhalf⟩
  have hx' : 1 - x ∈ G.complement.outputConfig := by
    rw [MixingGraph.outputConfig_complement]
    exact Multiset.mem_map_of_mem _ hx
  have hc1' : G.complement.inputConfig.count 1 ≤ 1 := by
    rw [MixingGraph.count_one_complement]
    exact hc0
  exact MixingGraph.not_mem_open_half_one_of_count_one_le_one
    (MixingGraph.hasBinaryInputs_complement hbin) hc1' hx' ⟨by linarith, by linarith⟩

/-- Symmetric counterpart of `three_le_count_one_of_seven_eighths`:
any binary-input mixing graph producing `1/8` uses at least `3` buffer (`0`) input droplets. -/
theorem three_le_count_zero_of_one_eighth {G : MixingGraph} (hbin : G.HasBinaryInputs)
    (h18 : (1 / 8 : ℚ) ∈ G.outputConfig) : 3 ≤ G.inputConfig.count 0 := by
  have h78 : (7 / 8 : ℚ) ∈ G.complement.outputConfig := by
    rw [MixingGraph.outputConfig_complement]
    have heq : (7 / 8 : ℚ) = 1 - 1 / 8 := by norm_num
    rw [heq]
    exact Multiset.mem_map_of_mem _ h18
  have h := MixingGraph.three_le_count_one_of_seven_eighths
    (MixingGraph.hasBinaryInputs_complement hbin) h78
  rwa [MixingGraph.count_one_complement] at h

/-! ### Base Cases `ℬ` and Graphs `B₁, B₂, B₃, B₄` (Section 3) -/

/-- The seven base-case concentrations `ℬ = {1/2, 1/4, 3/4, 3/8, 5/8, 5/16, 11/16}`. -/
def IsBaseTarget (t : ℚ) : Prop :=
  t = 1 / 2 ∨ t = 1 / 4 ∨ t = 3 / 4 ∨ t = 3 / 8 ∨ t = 5 / 8 ∨ t = 5 / 16 ∨ t = 11 / 16

theorem isBaseTarget_iff (t : ℚ) :
    IsBaseTarget t ↔
      t = 1 / 2 ∨ t = 1 / 4 ∨ t = 3 / 4 ∨ t = 3 / 8 ∨ t = 5 / 8 ∨ t = 5 / 16 ∨ t = 11 / 16 :=
  Iff.rfl

private def isBaseTargetBool (t : ℚ) : Bool :=
  decide (t = 1 / 2 ∨ t = 1 / 4 ∨ t = 3 / 4 ∨ t = 3 / 8 ∨ t = 5 / 8 ∨ t = 5 / 16 ∨ t = 11 / 16)

private theorem isBaseTargetBool_eq_true (t : ℚ) :
    isBaseTargetBool t = true ↔ IsBaseTarget t := by
  simp [isBaseTargetBool, IsBaseTarget]

private def baseB1 : MixingGraph :=
  ofNatSteps 2 [0, 2] [(0, 1)] (by decide)

private def baseB2 : MixingGraph :=
  ofNatSteps 4 [0, 0, 4] [(0, 2), (0, 1)] (by decide)

private def baseB3 : MixingGraph :=
  ofNatSteps 8 [0, 0, 8] [(0, 2), (0, 1), (0, 2)] (by decide)

private def baseB4 : MixingGraph :=
  ofNatSteps 16 [0, 0, 16] [(0, 2), (0, 1), (0, 2), (0, 1)] (by decide)

/-- Base mixing graph for `t ∈ ℬ` (Figure 5: `B₁, B₂, B₃, B₄` and symmetric complements). -/
def baseGraph (t : ℚ) : MixingGraph :=
  if t = 1 / 2 then baseB1
  else if t = 1 / 4 then baseB2
  else if t = 3 / 4 then baseB2.complement
  else if t = 3 / 8 then baseB3
  else if t = 5 / 8 then baseB3.complement
  else if t = 5 / 16 then baseB4
  else baseB4.complement

private theorem verify_base_nat (D : ℕ) (hD : D ≠ 0) (v : List ℕ) (steps : List (ℕ × ℕ))
    (hvalid : listStepsValid v.length steps = true) (heven : listStepsEven v steps = true)
    (a k0 k1 s m : ℕ) (ha0 : a ≠ 0) (t : ℚ) (ht : (a : ℚ) / (D : ℚ) = t)
    (hbin : v.all (fun x => decide (x = 0 ∨ x = D)) = true)
    (ha : 1 ≤ (listEvalNat v steps).count a)
    (hint : (listEvalNat v steps).all (fun x => decide (0 < x ∧ x < D)) = true)
    (hk0 : v.count 0 = k0) (hk1 : v.count D = k1)
    (hs : v.length = s) (hm : steps.length = m) :
    let G := ofNatSteps D v steps hvalid
    G.HasBinaryInputs ∧ G.Produces t ∧ G.numSources = s ∧ G.numMixers = m := by
  have h := verify_nat_converter (G := ofNatSteps D v steps hvalid) (D := D) hD v steps
    hvalid rfl heven (i := 1) (j := 0) (a := a) (b := 0)
    (k0 := k0) (k1 := k1) (s := s) (m := m)
    ha0 hbin hint ha (Nat.zero_le _) hk0 hk1 hs hm
  have hq : scaleQ D a = t := by rw [scaleQ_eq_div, ht]
  rw [hq] at h
  refine ⟨h.1.hasBinaryInputs, ?_, h.2.2.2.2.1, h.2.2.2.2.2⟩
  rw [MixingGraph.produces_iff]
  have hmem : t ∈ Multiset.replicate 1 t + Multiset.replicate 0 (scaleQ D 0) :=
    Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by decide, rfl⟩))
  exact Multiset.mem_of_le h.1.output_le hmem

private theorem baseB1_spec :
    baseB1.HasBinaryInputs ∧ baseB1.Produces (1 / 2) ∧
      baseB1.numSources = 2 ∧ baseB1.numMixers = 1 :=
  verify_base_nat 2 (by decide) [0, 2] [(0, 1)] (by decide) (by decide) 1 1 1 2 1 (by decide)
    (1 / 2) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private theorem baseB2_spec :
    baseB2.HasBinaryInputs ∧ baseB2.Produces (1 / 4) ∧
      baseB2.numSources = 3 ∧ baseB2.numMixers = 2 :=
  verify_base_nat 4 (by decide) [0, 0, 4] [(0, 2), (0, 1)] (by decide) (by decide) 1 2 1 3 2
    (by decide) (1 / 4) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem baseB3_spec :
    baseB3.HasBinaryInputs ∧ baseB3.Produces (3 / 8) ∧
      baseB3.numSources = 3 ∧ baseB3.numMixers = 3 :=
  verify_base_nat 8 (by decide) [0, 0, 8] [(0, 2), (0, 1), (0, 2)] (by decide) (by decide)
    3 2 1 3 3 (by decide) (3 / 8) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem baseB4_spec :
    baseB4.HasBinaryInputs ∧ baseB4.Produces (5 / 16) ∧
      baseB4.numSources = 3 ∧ baseB4.numMixers = 4 :=
  verify_base_nat 16 (by decide) [0, 0, 16] [(0, 2), (0, 1), (0, 2), (0, 1)] (by decide)
    (by decide) 5 2 1 3 4 (by decide) (5 / 16) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Specification of all seven base mixing graphs in `ℬ` (Lemma 1 step (i)):
binary inputs, produces `t`, at most `3` sinks/sources, and at most `4` micro-mixers. -/
theorem baseGraph_spec {t : ℚ} (hb : IsBaseTarget t) :
    (baseGraph t).HasBinaryInputs ∧ (baseGraph t).Produces t ∧
      (baseGraph t).numSources ≤ 3 ∧ (baseGraph t).numMixers ≤ 4 := by
  have hcomp_prod : ∀ {G : MixingGraph} {c : ℚ}, G.Produces c → G.complement.Produces (1 - c) := by
    intro G c h
    rw [MixingGraph.produces_iff, MixingGraph.outputConfig_complement]
    exact Multiset.mem_map_of_mem _ ((MixingGraph.produces_iff G c).mp h)
  rcases baseB1_spec with ⟨b1_bin, b1_prod, b1_src, b1_mix⟩
  rcases baseB2_spec with ⟨b2_bin, b2_prod, b2_src, b2_mix⟩
  rcases baseB3_spec with ⟨b3_bin, b3_prod, b3_src, b3_mix⟩
  rcases baseB4_spec with ⟨b4_bin, b4_prod, b4_src, b4_mix⟩
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold baseGraph; norm_num only; simp only [↓reduceIte]
    exact ⟨b1_bin, b1_prod, by omega, by omega⟩
  · unfold baseGraph; norm_num only; simp only [↓reduceIte]
    exact ⟨b2_bin, b2_prod, by omega, by omega⟩
  · unfold baseGraph; norm_num only; simp only [↓reduceIte]
    refine ⟨MixingGraph.hasBinaryInputs_complement b2_bin, ?_, ?_, ?_⟩
    · have hp := hcomp_prod b2_prod; norm_num at hp; exact hp
    · rw [MixingGraph.numSources_complement]; omega
    · rw [MixingGraph.numMixers_complement]; omega
  · unfold baseGraph; norm_num only; simp only [↓reduceIte]
    exact ⟨b3_bin, b3_prod, by omega, by omega⟩
  · unfold baseGraph; norm_num only; simp only [↓reduceIte]
    refine ⟨MixingGraph.hasBinaryInputs_complement b3_bin, ?_, ?_, ?_⟩
    · have hp := hcomp_prod b3_prod; norm_num at hp; exact hp
    · rw [MixingGraph.numSources_complement]; omega
    · rw [MixingGraph.numMixers_complement]; omega
  · unfold baseGraph; norm_num only; simp only [↓reduceIte]
    exact ⟨b4_bin, b4_prod, by omega, by omega⟩
  · unfold baseGraph; norm_num only; simp only [↓reduceIte]
    refine ⟨MixingGraph.hasBinaryInputs_complement b4_bin, ?_, ?_, ?_⟩
    · have hp := hcomp_prod b4_prod; norm_num at hp; exact hp
    · rw [MixingGraph.numSources_complement]; omega
    · rw [MixingGraph.numMixers_complement]; omega

/-! ### Five RPR Intervals `S₁, …, S₅` and Recursive Precision Reduction (Section 3) -/

/-- The five length-`1/4` intervals `S_k = [k/8, k/8 + 1/4]` for `k ∈ {1, 2, 3, 4, 5}`. -/
inductive IntervalIdx : Type
  | s1
  | s2
  | s3
  | s4
  | s5
  deriving DecidableEq, Repr

/-- Numerator `k ∈ {1, 2, 3, 4, 5}` of the left endpoint `k / 8` of `S_k`. -/
def IntervalIdx.index : IntervalIdx → ℕ
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3
  | .s4 => 4
  | .s5 => 5

/-- Left endpoint `l_k = k / 8` of interval `S_k`. -/
def intervalLeft (k : IntervalIdx) : ℚ :=
  (k.index : ℚ) / 8

/-- Converter `C^k_{i,j}` for interval `S_k = [l_k, l_k + 1/4]`. -/
def converter (k : IntervalIdx) (i j : ℕ) : MixingGraph :=
  match k with
  | .s1 => converter1 i j
  | .s2 => converter2 i j
  | .s3 => converter3 i j
  | .s4 => converter4 i j
  | .s5 => converter5 i j

/-- Symmetric interval selector for `t ∈ [1/4, 3/4] \ ℬ` (Section 3, Step (rpr1)):
- `(1/4, 5/16) → S₁ = [1/8, 3/8]`
- `(5/16, 7/16) → S₂ = [1/4, 1/2]`
- `[7/16, 9/16] → S₃ = [3/8, 5/8]`
- `(9/16, 11/16) → S₄ = [1/2, 3/4]`
- `(11/16, 3/4) → S₅ = [5/8, 7/8]`. -/
def chooseInterval (t : ℚ) : IntervalIdx :=
  if t < 5 / 16 then .s1
  else if t < 7 / 16 then .s2
  else if t ≤ 9 / 16 then .s3
  else if t < 11 / 16 then .s4
  else .s5

/-- Rescaled target `t' = 4 * (t - l_k)` for Step (rpr2) of the RPR process. -/
def nextTarget (k : IntervalIdx) (t : ℚ) : ℚ :=
  4 * (t - intervalLeft k)

/-- Every dyadic target `t ∈ [1/4, 3/4] \ ℬ` has precision at least `4` (Lemma 1 step (ii)). -/
theorem four_le_precision_of_not_base {t : ℚ} (ht : IsDyadic t) (hlo : 1 / 4 ≤ t) (hhi : t ≤ 3 / 4)
    (hnb : ¬IsBaseTarget t) : 4 ≤ precision t := by
  by_contra hlt
  have hle3 : precision t ≤ 3 := by omega
  have h0 : 0 < t := by linarith
  have h1 : t < 1 := by linarith
  have hd1 : 1 ≤ precision t := one_le_precision ht h0 h1
  rcases dyadic_unit_num_props ht h0 h1 with ⟨ha0, ha1, hodd, hrepr⟩
  have hcases : precision t = 1 ∨ precision t = 2 ∨ precision t = 3 := by omega
  rcases hcases with hd | hd | hd
  · rw [hd] at ha1 hrepr
    have ha : t.num = 1 := by omega
    rw [ha] at hrepr; norm_num at hrepr
    exact hnb (Or.inl hrepr)
  · rw [hd] at ha1 hrepr
    have ha : t.num = 1 ∨ t.num = 3 := by rcases hodd with ⟨k, hk⟩; omega
    rcases ha with ha | ha
    · rw [ha] at hrepr; norm_num at hrepr; exact hnb (Or.inr (Or.inl hrepr))
    · rw [ha] at hrepr; norm_num at hrepr; exact hnb (Or.inr (Or.inr (Or.inl hrepr)))
  · rw [hd] at ha1 hrepr
    have ha : t.num = 1 ∨ t.num = 3 ∨ t.num = 5 ∨ t.num = 7 := by
      rcases hodd with ⟨k, hk⟩; omega
    rcases ha with ha | ha | ha | ha
    · rw [ha] at hrepr; norm_num at hrepr; linarith
    · rw [ha] at hrepr; norm_num at hrepr; exact hnb (Or.inr (Or.inr (Or.inr (Or.inl hrepr))))
    · rw [ha] at hrepr; norm_num at hrepr
      exact hnb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrepr)))))
    · rw [ha] at hrepr; norm_num at hrepr; linarith

/-- Properties of one RPR step on `t ∈ [1/4, 3/4] \ ℬ`:
`nextTarget (chooseInterval t) t` is dyadic, lies in `[1/4, 3/4]`, has precision `precision t - 2`,
and never equals `1/2`. -/
theorem rprStep_target_props {t : ℚ} (ht : IsDyadic t) (hlo : 1 / 4 ≤ t) (hhi : t ≤ 3 / 4)
    (hnb : ¬IsBaseTarget t) :
    let k := chooseInterval t
    let t' := nextTarget k t
    IsDyadic t' ∧ 1 / 4 ≤ t' ∧ t' ≤ 3 / 4 ∧ precision t' = precision t - 2 ∧ t' ≠ 1 / 2 ∧
      (k = .s1 → 1 / 2 < t' ∧ t' < 3 / 4) ∧
      (k = .s5 → 1 / 4 < t' ∧ t' < 1 / 2) := by
  have hd4 : 4 ≤ precision t := four_le_precision_of_not_base ht hlo hhi hnb
  have hne14 : t ≠ 1 / 4 := fun h => hnb (Or.inr (Or.inl h))
  have hne34 : t ≠ 3 / 4 := fun h => hnb (Or.inr (Or.inr (Or.inl h)))
  have hne38 : t ≠ 3 / 8 := fun h => hnb (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hne12 : t ≠ 1 / 2 := fun h => hnb (Or.inl h)
  have hne58 : t ≠ 5 / 8 := fun h => hnb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hne516 : t ≠ 5 / 16 := fun h => hnb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hne1116 : t ≠ 11 / 16 :=
    fun h => hnb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have hprec : ∀ k : IntervalIdx,
      IsDyadic (nextTarget k t) ∧ precision (nextTarget k t) = precision t - 2 := by
    intro k
    have hp := precision_four_mul_sub ht (by linarith) (by linarith) hd4 (k.index : ℤ)
    simpa [nextTarget, intervalLeft] using hp
  dsimp only
  unfold chooseInterval
  split_ifs with h1 h2 h3 h4
  · -- s1: t ∈ (1/4, 5/16)
    rcases hprec .s1 with ⟨hdy, hpr⟩
    refine ⟨hdy, ?_, ?_, hpr, ?_, ?_, False.elim⟩
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; intro h; apply hne14; linarith
    · intro _; simp only [nextTarget, intervalLeft, IntervalIdx.index]
      exact ⟨by linarith [lt_of_le_of_ne hlo hne14.symm], by linarith⟩
  · -- s2: t ∈ (5/16, 7/16)
    rcases hprec .s2 with ⟨hdy, hpr⟩
    refine ⟨hdy, ?_, ?_, hpr, ?_, False.elim, False.elim⟩
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; intro h; apply hne38; linarith
  · -- s3: t ∈ [7/16, 9/16]
    rcases hprec .s3 with ⟨hdy, hpr⟩
    refine ⟨hdy, ?_, ?_, hpr, ?_, False.elim, False.elim⟩
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; intro h; apply hne12; linarith
  · -- s4: t ∈ (9/16, 11/16)
    rcases hprec .s4 with ⟨hdy, hpr⟩
    refine ⟨hdy, ?_, ?_, hpr, ?_, False.elim, False.elim⟩
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; intro h; apply hne58; linarith
  · -- s5: t ∈ (11/16, 3/4)
    rcases hprec .s5 with ⟨hdy, hpr⟩
    refine ⟨hdy, ?_, ?_, hpr, ?_, False.elim, ?_⟩
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
    · simp only [nextTarget, intervalLeft, IntervalIdx.index]; intro h; apply hne34; linarith
    · intro _; simp only [nextTarget, intervalLeft, IntervalIdx.index]
      have hgt : 11 / 16 < t := lt_of_le_of_ne (not_lt.mp h4) hne1116.symm
      have hlt : t < 3 / 4 := lt_of_le_of_ne hhi hne34
      exact ⟨by linarith, by linarith⟩

/-- Unified specification of `converter k i j` across all five intervals `S₁, …, S₅`. -/
theorem converter_spec (k : IntervalIdx) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    IsConverter (converter k i j) i (intervalLeft k) j (intervalLeft k + 1 / 4) ∧
      HasInteriorOutputs (converter k i j) ∧
      (converter k i j).numMixers ≤ 4 * (i + j) + 11 := by
  cases k with
  | s1 =>
    dsimp only [converter]
    rcases converter1_spec hi hj with ⟨hconv, hint, _, hmix⟩
    refine ⟨?_, hint, by omega⟩
    have hl : intervalLeft .s1 = 1 / 8 := by norm_num [intervalLeft, IntervalIdx.index]
    have hr : intervalLeft .s1 + 1 / 4 = 3 / 8 := by norm_num [intervalLeft, IntervalIdx.index]
    rwa [hr, hl]
  | s2 =>
    dsimp only [converter]
    rcases converter2_spec hi hj with ⟨hconv, hint, _, _, hmix⟩
    refine ⟨?_, hint, by omega⟩
    have hl : intervalLeft .s2 = 1 / 4 := by norm_num [intervalLeft, IntervalIdx.index]
    have hr : intervalLeft .s2 + 1 / 4 = 1 / 2 := by norm_num [intervalLeft, IntervalIdx.index]
    rwa [hr, hl]
  | s3 =>
    dsimp only [converter]
    rcases converter3_spec hi hj with ⟨hconv, hint, _, _, _, hmix⟩
    refine ⟨?_, hint, by omega⟩
    have hl : intervalLeft .s3 = 3 / 8 := by norm_num [intervalLeft, IntervalIdx.index]
    have hr : intervalLeft .s3 + 1 / 4 = 5 / 8 := by norm_num [intervalLeft, IntervalIdx.index]
    rwa [hr, hl]
  | s4 =>
    dsimp only [converter]
    rcases converter4_spec hi hj with ⟨hconv, hint, _, _, hmix⟩
    refine ⟨?_, hint, by omega⟩
    have hl : intervalLeft .s4 = 1 / 2 := by norm_num [intervalLeft, IntervalIdx.index]
    have hr : intervalLeft .s4 + 1 / 4 = 3 / 4 := by norm_num [intervalLeft, IntervalIdx.index]
    rwa [hr, hl]
  | s5 =>
    dsimp only [converter]
    rcases converter5_spec hi hj with ⟨hconv, hint, _, hmix⟩
    refine ⟨?_, hint, by omega⟩
    have hl : intervalLeft .s5 = 5 / 8 := by norm_num [intervalLeft, IntervalIdx.index]
    have hr : intervalLeft .s5 + 1 / 4 = 7 / 8 := by norm_num [intervalLeft, IntervalIdx.index]
    rwa [hr, hl]

private def rprGraphFuel : ℕ → ℚ → MixingGraph
  | 0, t => baseGraph t
  | fuel + 1, t =>
    if isBaseTargetBool t then
      baseGraph t
    else
      let k := chooseInterval t
      let t' := nextTarget k t
      let G' := rprGraphFuel fuel t'
      let i := G'.inputConfig.count 0
      let j := G'.inputConfig.count 1
      let C := converter k i j
      let G'_relabel := G'.relabel (intervalLeft k) (1 / 4)
      MixingGraph.couple G'_relabel C

/-- Mixing graph `G₀` constructed by the Recursive Precision Reduction (RPR) process
(Section 3) for any dyadic target `t₀ ∈ [1/4, 3/4]`. -/
def rprGraph (t : ℚ) : MixingGraph :=
  rprGraphFuel (precision t) t

private def rprTraceFuel : ℕ → ℚ → List (IntervalIdx × ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, t =>
    if isBaseTargetBool t then
      []
    else
      let k := chooseInterval t
      let t' := nextTarget k t
      let G' := rprGraphFuel fuel t'
      let i := G'.inputConfig.count 0
      let j := G'.inputConfig.count 1
      (k, i, j) :: rprTraceFuel fuel t'

/-- Ordered list of converter calls `(k, i, j)` made during the RPR process for `t₀`. -/
def rprTrace (t : ℚ) : List (IntervalIdx × ℕ × ℕ) :=
  rprTraceFuel (precision t) t

private theorem rprGraphFuel_eq_of_ge {fuel₁ fuel₂ : ℕ} {t : ℚ} (ht : IsDyadic t)
    (hlo : 1 / 4 ≤ t) (hhi : t ≤ 3 / 4) (h1 : precision t ≤ fuel₁) (h2 : precision t ≤ fuel₂) :
    rprGraphFuel fuel₁ t = rprGraphFuel fuel₂ t := by
  induction hd : precision t using Nat.strong_induction_on generalizing t fuel₁ fuel₂ with
  | _ d ih =>
    by_cases hb : IsBaseTarget t
    · have hb_true : isBaseTargetBool t = true := (isBaseTargetBool_eq_true t).mpr hb
      cases fuel₁ <;> cases fuel₂ <;> simp [rprGraphFuel, hb_true]
    · have hd4 : 4 ≤ precision t := four_le_precision_of_not_base ht hlo hhi hb
      obtain ⟨f₁, rfl⟩ : ∃ f₁, fuel₁ = f₁ + 1 := ⟨fuel₁ - 1, by omega⟩
      obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
      have hb_false : isBaseTargetBool t = false :=
        Bool.eq_false_iff.mpr (fun h => hb ((isBaseTargetBool_eq_true t).mp h))
      simp only [rprGraphFuel, hb_false, Bool.false_eq_true, ↓reduceIte]
      rcases rprStep_target_props ht hlo hhi hb with ⟨ht', hlo', hhi', hpr', _, _, _⟩
      have hG' : rprGraphFuel f₁ (nextTarget (chooseInterval t) t) =
          rprGraphFuel f₂ (nextTarget (chooseInterval t) t) :=
        ih (precision (nextTarget (chooseInterval t) t)) (by omega) ht' hlo' hhi'
          (by omega) (by omega) rfl
      rw [hG']

private theorem rprTraceFuel_eq_of_ge {fuel₁ fuel₂ : ℕ} {t : ℚ} (ht : IsDyadic t)
    (hlo : 1 / 4 ≤ t) (hhi : t ≤ 3 / 4) (h1 : precision t ≤ fuel₁) (h2 : precision t ≤ fuel₂) :
    rprTraceFuel fuel₁ t = rprTraceFuel fuel₂ t := by
  induction hd : precision t using Nat.strong_induction_on generalizing t fuel₁ fuel₂ with
  | _ d ih =>
    by_cases hb : IsBaseTarget t
    · have hb_true : isBaseTargetBool t = true := (isBaseTargetBool_eq_true t).mpr hb
      cases fuel₁ <;> cases fuel₂ <;> simp [rprTraceFuel, hb_true]
    · have hd4 : 4 ≤ precision t := four_le_precision_of_not_base ht hlo hhi hb
      obtain ⟨f₁, rfl⟩ : ∃ f₁, fuel₁ = f₁ + 1 := ⟨fuel₁ - 1, by omega⟩
      obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
      have hb_false : isBaseTargetBool t = false :=
        Bool.eq_false_iff.mpr (fun h => hb ((isBaseTargetBool_eq_true t).mp h))
      simp only [rprTraceFuel, hb_false, Bool.false_eq_true, ↓reduceIte]
      rcases rprStep_target_props ht hlo hhi hb with ⟨ht', hlo', hhi', hpr', _, _, _⟩
      have hG' : rprGraphFuel f₁ (nextTarget (chooseInterval t) t) =
          rprGraphFuel f₂ (nextTarget (chooseInterval t) t) :=
        rprGraphFuel_eq_of_ge ht' hlo' hhi' (by omega) (by omega)
      have hT' : rprTraceFuel f₁ (nextTarget (chooseInterval t) t) =
          rprTraceFuel f₂ (nextTarget (chooseInterval t) t) :=
        ih (precision (nextTarget (chooseInterval t) t)) (by omega) ht' hlo' hhi'
          (by omega) (by omega) rfl
      rw [hG', hT']

theorem rprGraph_base {t : ℚ} (hb : IsBaseTarget t) : rprGraph t = baseGraph t := by
  unfold rprGraph
  have hb_true : isBaseTargetBool t = true := (isBaseTargetBool_eq_true t).mpr hb
  cases precision t <;> simp [rprGraphFuel, hb_true]

theorem rprTrace_base {t : ℚ} (hb : IsBaseTarget t) : rprTrace t = [] := by
  unfold rprTrace
  have hb_true : isBaseTargetBool t = true := (isBaseTargetBool_eq_true t).mpr hb
  cases precision t <;> simp [rprTraceFuel, hb_true]

private theorem rprStep_fuel_setup {t : ℚ} (ht : IsDyadic t) (hlo : 1 / 4 ≤ t) (hhi : t ≤ 3 / 4)
    (hnb : ¬IsBaseTarget t) :
    ∃ f, precision t = f + 1 ∧ isBaseTargetBool t = false ∧
      rprGraphFuel f (nextTarget (chooseInterval t) t) =
        rprGraph (nextTarget (chooseInterval t) t) ∧
      rprTraceFuel f (nextTarget (chooseInterval t) t) =
        rprTrace (nextTarget (chooseInterval t) t) := by
  have hd4 : 4 ≤ precision t := four_le_precision_of_not_base ht hlo hhi hnb
  have hb_false : isBaseTargetBool t = false :=
    Bool.eq_false_iff.mpr (fun h => hnb ((isBaseTargetBool_eq_true t).mp h))
  rcases rprStep_target_props ht hlo hhi hnb with ⟨ht', hlo', hhi', hpr', _, _, _⟩
  refine ⟨precision t - 1, by omega, hb_false, ?_, ?_⟩
  · exact rprGraphFuel_eq_of_ge ht' hlo' hhi' (by omega) le_rfl
  · exact rprTraceFuel_eq_of_ge ht' hlo' hhi' (by omega) le_rfl

theorem rprGraph_step {t : ℚ} (ht : IsDyadic t) (hlo : 1 / 4 ≤ t) (hhi : t ≤ 3 / 4)
    (hnb : ¬IsBaseTarget t) :
    let k := chooseInterval t
    let G' := rprGraph (nextTarget k t)
    rprGraph t = MixingGraph.couple (G'.relabel (intervalLeft k) (1 / 4))
      (converter k (G'.inputConfig.count 0) (G'.inputConfig.count 1)) := by
  rcases rprStep_fuel_setup ht hlo hhi hnb with ⟨f, hf, hb_false, hG', _⟩
  dsimp only
  rw [rprGraph, hf]
  simp only [rprGraphFuel, hb_false, Bool.false_eq_true, ↓reduceIte, hG']

theorem rprTrace_step {t : ℚ} (ht : IsDyadic t) (hlo : 1 / 4 ≤ t) (hhi : t ≤ 3 / 4)
    (hnb : ¬IsBaseTarget t) :
    let k := chooseInterval t
    let t' := nextTarget k t
    rprTrace t =
      (k, (rprGraph t').inputConfig.count 0, (rprGraph t').inputConfig.count 1) ::
        rprTrace t' := by
  rcases rprStep_fuel_setup ht hlo hhi hnb with ⟨f, hf, hb_false, hG', hT'⟩
  dsimp only
  rw [rprTrace, hf]
  simp only [rprTraceFuel, hb_false, Bool.false_eq_true, ↓reduceIte, hG', hT']

/-- Core correctness invariant of RPR: for every dyadic `t ∈ [1/4, 3/4]`, `rprGraph t` has binary
inputs, produces `t`, uses at least one `0` and one `1`, and at every recursive step `t ∉ ℬ`
has input configuration equal to the outer converter's input configuration. -/
theorem rprGraph_correct {t : ℚ} (ht : IsDyadic t) (hlo : 1 / 4 ≤ t) (hhi : t ≤ 3 / 4) :
    (rprGraph t).HasBinaryInputs ∧ (rprGraph t).Produces t ∧
      1 ≤ (rprGraph t).inputConfig.count 0 ∧ 1 ≤ (rprGraph t).inputConfig.count 1 := by
  induction hd : precision t using Nat.strong_induction_on generalizing t with
  | _ d ih =>
    by_cases hb : IsBaseTarget t
    · rw [rprGraph_base hb]
      rcases baseGraph_spec hb with ⟨hbin, hprod, _, _⟩
      exact ⟨hbin, hprod,
        MixingGraph.one_le_count_zero_of_lt_one_output hbin hprod (by linarith),
        MixingGraph.one_le_count_one_of_pos_output hbin hprod (by linarith)⟩
    · have hd4 : 4 ≤ precision t := four_le_precision_of_not_base ht hlo hhi hb
      rcases rprStep_target_props ht hlo hhi hb with ⟨ht', hlo', hhi', hpr', _, _, _⟩
      set k := chooseInterval t
      set t' := nextTarget k t
      rcases ih (precision t') (by omega) ht' hlo' hhi' rfl with ⟨hbin', hprod', hc0', hc1'⟩
      set G' := rprGraph t'
      set i := G'.inputConfig.count 0
      set j := G'.inputConfig.count 1
      rcases converter_spec k hc0' hc1' with ⟨hconv, _, _⟩
      have hle : (G'.relabel (intervalLeft k) (1 / 4)).inputConfig ≤
          (converter k i j).outputConfig := by
        rw [inputConfig_relabel_of_binary hbin']; exact hconv.output_le
      have hstep := rprGraph_step ht hlo hhi hb
      dsimp only at hstep
      have hin : (rprGraph t).inputConfig = (converter k i j).inputConfig := by
        rw [hstep, MixingGraph.inputConfig_couple_of_le hle]
      have hbin : (rprGraph t).HasBinaryInputs := by
        rw [MixingGraph.hasBinaryInputs_iff_forall_mem, hin]
        exact (MixingGraph.hasBinaryInputs_iff_forall_mem _).mp hconv.hasBinaryInputs
      have hprod : (rprGraph t).Produces t := by
        rw [hstep]
        have hrel := produces_relabel_of_produces hprod' (intervalLeft k) (1 / 4)
        have ht_eq : intervalLeft k + 1 / 4 * t' = t := by
          simp only [t', nextTarget]; ring
        rw [ht_eq] at hrel
        exact MixingGraph.produces_couple_of_produces hrel
      exact ⟨hbin, hprod,
        MixingGraph.one_le_count_zero_of_lt_one_output hbin hprod (by linarith),
        MixingGraph.one_le_count_one_of_pos_output hbin hprod (by linarith)⟩

/-- Exact input-configuration and source-count equations for one RPR recursive step. -/
theorem rprGraph_step_counts {t : ℚ} (ht : IsDyadic t) (hlo : 1 / 4 ≤ t) (hhi : t ≤ 3 / 4)
    (hnb : ¬IsBaseTarget t) :
    let k := chooseInterval t
    let t' := nextTarget k t
    let G' := rprGraph t'
    let i := G'.inputConfig.count 0
    let j := G'.inputConfig.count 1
    (rprGraph t).inputConfig = (converter k i j).inputConfig ∧
      (rprGraph t).numSources = (converter k i j).numSources ∧
      (rprGraph t).numMixers = G'.numMixers + (converter k i j).numMixers ∧
      i + j = G'.numSources ∧
      G'.numSources ≤ (rprGraph t).numSources := by
  rcases rprStep_target_props ht hlo hhi hnb with ⟨ht', hlo', hhi', _, _, _, _⟩
  rcases rprGraph_correct ht' hlo' hhi' with ⟨hbin', _, hc0', hc1'⟩
  set k := chooseInterval t
  set t' := nextTarget k t
  set G' := rprGraph t'
  set i := G'.inputConfig.count 0
  set j := G'.inputConfig.count 1
  rcases converter_spec k hc0' hc1' with ⟨hconv, _, _⟩
  have hle : (G'.relabel (intervalLeft k) (1 / 4)).inputConfig ≤
      (converter k i j).outputConfig := by
    rw [inputConfig_relabel_of_binary hbin']; exact hconv.output_le
  have hstep := rprGraph_step ht hlo hhi hnb
  dsimp only at hstep
  have hin : (rprGraph t).inputConfig = (converter k i j).inputConfig := by
    rw [hstep, MixingGraph.inputConfig_couple_of_le hle]
  have hsrc : (rprGraph t).numSources = (converter k i j).numSources := by
    rw [hstep, MixingGraph.numSources_couple_of_le hle]
  have hmix : (rprGraph t).numMixers = G'.numMixers + (converter k i j).numMixers := by
    rw [hstep, MixingGraph.numMixers_couple, MixingGraph.numMixers_relabel, add_comm]
  have hij : i + j = G'.numSources := MixingGraph.count_zero_add_count_one_eq_numSources hbin'
  have hle_src : G'.numSources ≤ (rprGraph t).numSources := by
    rw [hsrc, ← hij]; exact hconv.le_numSources
  exact ⟨hin, hsrc, hmix, hij, hle_src⟩

/-! ### Claim 1: Unused Converters (Section 5) -/

/-- No RPR step on any dyadic `t ∈ [1/4, 3/4] \ ℬ` ever calls a `(1, 1)` converter (Lemma 1
step (iii), first observation). -/
private theorem rprStep_ne_one_one {t : ℚ} (ht : IsDyadic t) (hlo : 1 / 4 ≤ t) (hhi : t ≤ 3 / 4)
    (hnb : ¬IsBaseTarget t) :
    let G' := rprGraph (nextTarget (chooseInterval t) t)
    ¬(G'.inputConfig.count 0 = 1 ∧ G'.inputConfig.count 1 = 1) := by
  dsimp only
  rintro ⟨hc0, hc1⟩
  rcases rprStep_target_props ht hlo hhi hnb with ⟨ht', hlo', hhi', _, hne12, _, _⟩
  rcases rprGraph_correct ht' hlo' hhi' with ⟨hbin', hprod', _, _⟩
  have hmem := (MixingGraph.produces_iff _ _).mp hprod'
  rcases lt_trichotomy (nextTarget (chooseInterval t) t) (1 / 2) with hlt | heq | hgt
  · exact not_mem_open_zero_half_of_count_zero_le_one hbin' (by omega) hmem
      ⟨by linarith, hlt⟩
  · exact hne12 heq
  · exact MixingGraph.not_mem_open_half_one_of_count_one_le_one hbin' (by omega) hmem
      ⟨hgt, by linarith⟩

/-- Single-step exclusion for **Claim 1**: no RPR step on `t ∈ [1/4, 3/4] \ ℬ` uses `C¹_{6,1}`,
`C¹_{3,2}`, or symmetric `C⁵_{1,6}`, `C⁵_{2,3}`. -/
private theorem rprStep_unused_converters {t : ℚ} (ht : IsDyadic t) (hlo : 1 / 4 ≤ t)
    (hhi : t ≤ 3 / 4) (hnb : ¬IsBaseTarget t) :
    let k := chooseInterval t
    let G' := rprGraph (nextTarget k t)
    let i := G'.inputConfig.count 0
    let j := G'.inputConfig.count 1
    (k, i, j) ≠ (.s1, 6, 1) ∧ (k, i, j) ≠ (.s1, 3, 2) ∧
      (k, i, j) ≠ (.s5, 1, 6) ∧ (k, i, j) ≠ (.s5, 2, 3) := by
  rcases rprStep_target_props ht hlo hhi hnb with ⟨ht', hlo', hhi', _, _, hs1, hs5⟩
  set k := chooseInterval t
  set t' := nextTarget k t
  rcases rprGraph_correct ht' hlo' hhi' with ⟨hbin', hprod', hc0', hc1'⟩
  set G' := rprGraph t'
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Exclude (.s1, 6, 1)
    intro h
    have hk : k = .s1 := congrArg Prod.fst h
    have hj : G'.inputConfig.count 1 = 1 := congrArg (fun p => p.2.2) h
    rcases hs1 hk with ⟨hgt12, hlt34⟩
    exact MixingGraph.not_mem_open_half_one_of_count_one_le_one hbin' (by omega)
      ((MixingGraph.produces_iff _ _).mp hprod') ⟨hgt12, by linarith⟩
  · -- Exclude (.s1, 3, 2): Claim 1 Cases 1–3
    intro h
    have hk : k = .s1 := congrArg Prod.fst h
    have hi : G'.inputConfig.count 0 = 3 := congrArg (fun p => p.2.1) h
    have hj : G'.inputConfig.count 1 = 2 := congrArg (fun p => p.2.2) h
    rcases hs1 hk with ⟨hgt12, hlt34⟩
    have hsrc5 : G'.numSources = 5 := by
      have htot := MixingGraph.count_zero_add_count_one_eq_numSources hbin'
      omega
    have hnb' : ¬IsBaseTarget t' := by
      intro hb'
      have hs3 : G'.numSources ≤ 3 := by
        change (rprGraph t').numSources ≤ 3
        rw [rprGraph_base hb']
        exact (baseGraph_spec hb').2.2.1
      omega
    rcases rprGraph_step_counts ht' hlo' hhi' hnb' with ⟨hin', _, _, _, _⟩
    change G'.inputConfig = _ at hin'
    rcases rprStep_target_props ht' hlo' hhi' hnb' with ⟨ht'', hlo'', hhi'', _, _, _, _⟩
    rcases rprGraph_correct ht'' hlo'' hhi'' with ⟨hbin'', hprod'', hc0'', hc1''⟩
    set k' := chooseInterval t'
    set G'' := rprGraph (nextTarget k' t')
    set i' := G''.inputConfig.count 0
    set j' := G''.inputConfig.count 1
    have hcases : k' = .s3 ∨ k' = .s4 ∨ k' = .s5 := by
      simp only [k', chooseInterval]
      split_ifs <;> first | linarith | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr rfl)
    rcases hcases with hk' | hk' | hk'
    · -- Case 1: S₃
      rw [hk'] at hin'
      have hc0_conv : (converter3 i' j').inputConfig.count 0 = 3 := by
        change (converter .s3 i' j').inputConfig.count 0 = 3; rw [← hin']; exact hi
      have hc1_conv : (converter3 i' j').inputConfig.count 1 = 2 := by
        change (converter .s3 i' j').inputConfig.count 1 = 2; rw [← hin']; exact hj
      rcases (converter3_spec hc0'' hc1'').2.2.2.1 ⟨hc0_conv, hc1_conv⟩ with ⟨_, hj'1⟩
      have ht''_gt : 1 / 2 < nextTarget k' t' := by
        rw [hk']; simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
      exact MixingGraph.not_mem_open_half_one_of_count_one_le_one hbin'' (by omega)
        ((MixingGraph.produces_iff _ _).mp hprod'') ⟨ht''_gt, by linarith⟩
    · -- Case 2: S₄
      rw [hk'] at hin'
      have hbal := (converter4_spec hc0'' hc1'').2.2.2.1
      change (converter .s4 i' j').inputConfig.count 0 ≤
        (converter .s4 i' j').inputConfig.count 1 at hbal
      rw [← hin'] at hbal
      omega
    · -- Case 3: S₅
      rw [hk'] at hin'
      have hconv5 := (converter5_spec hc0'' hc1'').1
      have h78 : (7 / 8 : ℚ) ∈ (converter5 i' j').outputConfig := by
        have hm : (7 / 8 : ℚ) ∈ Multiset.replicate i' (5 / 8 : ℚ) +
            Multiset.replicate j' (7 / 8 : ℚ) :=
          Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
        exact Multiset.mem_of_le hconv5.output_le hm
      have h3 := MixingGraph.three_le_count_one_of_seven_eighths hconv5.hasBinaryInputs h78
      change 3 ≤ (converter .s5 i' j').inputConfig.count 1 at h3
      rw [← hin'] at h3
      omega
  · -- Exclude (.s5, 1, 6) (symmetric to (.s1, 6, 1))
    intro h
    have hk : k = .s5 := congrArg Prod.fst h
    have hi : G'.inputConfig.count 0 = 1 := congrArg (fun p => p.2.1) h
    rcases hs5 hk with ⟨hgt14, hlt12⟩
    exact not_mem_open_zero_half_of_count_zero_le_one hbin' (by omega)
      ((MixingGraph.produces_iff _ _).mp hprod') ⟨by linarith, hlt12⟩
  · -- Exclude (.s5, 2, 3) (symmetric to (.s1, 3, 2))
    intro h
    have hk : k = .s5 := congrArg Prod.fst h
    have hi : G'.inputConfig.count 0 = 2 := congrArg (fun p => p.2.1) h
    have hj : G'.inputConfig.count 1 = 3 := congrArg (fun p => p.2.2) h
    rcases hs5 hk with ⟨hgt14, hlt12⟩
    have hsrc5 : G'.numSources = 5 := by
      have htot := MixingGraph.count_zero_add_count_one_eq_numSources hbin'
      omega
    have hnb' : ¬IsBaseTarget t' := by
      intro hb'
      have hs3 : G'.numSources ≤ 3 := by
        change (rprGraph t').numSources ≤ 3
        rw [rprGraph_base hb']
        exact (baseGraph_spec hb').2.2.1
      omega
    rcases rprGraph_step_counts ht' hlo' hhi' hnb' with ⟨hin', _, _, _, _⟩
    change G'.inputConfig = _ at hin'
    rcases rprStep_target_props ht' hlo' hhi' hnb' with ⟨ht'', hlo'', hhi'', _, _, _, _⟩
    rcases rprGraph_correct ht'' hlo'' hhi'' with ⟨hbin'', hprod'', hc0'', hc1''⟩
    set k' := chooseInterval t'
    set G'' := rprGraph (nextTarget k' t')
    set i' := G''.inputConfig.count 0
    set j' := G''.inputConfig.count 1
    have hcases : k' = .s1 ∨ k' = .s2 ∨ k' = .s3 := by
      simp only [k', chooseInterval]
      split_ifs <;> first | linarith | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr rfl)
    rcases hcases with hk' | hk' | hk'
    · -- Symmetric Case 3: S₁
      rw [hk'] at hin'
      have hconv1 := (converter1_spec hc0'' hc1'').1
      have h18 : (1 / 8 : ℚ) ∈ (converter1 i' j').outputConfig := by
        have hm : (1 / 8 : ℚ) ∈ Multiset.replicate i' (1 / 8 : ℚ) +
            Multiset.replicate j' (3 / 8 : ℚ) :=
          Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
        exact Multiset.mem_of_le hconv1.output_le hm
      have h3 := three_le_count_zero_of_one_eighth hconv1.hasBinaryInputs h18
      change 3 ≤ (converter .s1 i' j').inputConfig.count 0 at h3
      rw [← hin'] at h3
      omega
    · -- Symmetric Case 2: S₂
      rw [hk'] at hin'
      have hbal := (converter2_spec hc0'' hc1'').2.2.2.1
      change (converter .s2 i' j').inputConfig.count 1 ≤
        (converter .s2 i' j').inputConfig.count 0 at hbal
      rw [← hin'] at hbal
      omega
    · -- Symmetric Case 1: S₃
      rw [hk'] at hin'
      have hc0_conv : (converter3 i' j').inputConfig.count 0 = 2 := by
        change (converter .s3 i' j').inputConfig.count 0 = 2; rw [← hin']; exact hi
      have hc1_conv : (converter3 i' j').inputConfig.count 1 = 3 := by
        change (converter .s3 i' j').inputConfig.count 1 = 3; rw [← hin']; exact hj
      rcases (converter3_spec hc0'' hc1'').2.2.2.2.1 ⟨hc0_conv, hc1_conv⟩ with ⟨hi'1, _⟩
      have ht''_lt : nextTarget k' t' < 1 / 2 := by
        rw [hk']; simp only [nextTarget, intervalLeft, IntervalIdx.index]; linarith
      exact not_mem_open_zero_half_of_count_zero_le_one hbin'' (by omega)
        ((MixingGraph.produces_iff _ _).mp hprod'') ⟨by linarith, ht''_lt⟩

/-- **Claim 1** (`cla: unused converters`, Section 5):
converters `C¹_{6,1}` and `C¹_{3,2}` (together with symmetric `C⁵_{1,6}`, `C⁵_{2,3}` and all
`C^k_{1,1}`) are never used by Algorithm `RPR-IS` in the construction of `G₀` for any dyadic
`t₀ ∈ [1/4, 3/4]`. -/
theorem claim_unused_converters {t₀ : ℚ} (ht : IsDyadic t₀) (hlo : 1 / 4 ≤ t₀) (hhi : t₀ ≤ 3 / 4) :
    (.s1, 6, 1) ∉ rprTrace t₀ ∧ (.s1, 3, 2) ∉ rprTrace t₀ ∧
      (.s5, 1, 6) ∉ rprTrace t₀ ∧ (.s5, 2, 3) ∉ rprTrace t₀ ∧
      ∀ k : IntervalIdx, (k, 1, 1) ∉ rprTrace t₀ := by
  induction hd : precision t₀ using Nat.strong_induction_on generalizing t₀ with
  | _ d ih =>
    by_cases hb : IsBaseTarget t₀
    · rw [rprTrace_base hb]; simp
    · have hd4 : 4 ≤ precision t₀ := four_le_precision_of_not_base ht hlo hhi hb
      rcases rprStep_target_props ht hlo hhi hb with ⟨ht', hlo', hhi', hpr', _, _, _⟩
      have htr := rprTrace_step ht hlo hhi hb
      dsimp only at htr
      rw [htr]
      rcases ih (precision (nextTarget (chooseInterval t₀) t₀)) (by omega) ht' hlo' hhi' rfl with
        ⟨h1, h2, h3, h4, h5⟩
      rcases rprStep_unused_converters ht hlo hhi hb with ⟨u1, u2, u3, u4⟩
      have u11 := rprStep_ne_one_one ht hlo hhi hb
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [Ne.symm u1, h1]
      · simp [Ne.symm u2, h2]
      · simp [Ne.symm u3, h3]
      · simp [Ne.symm u4, h4]
      · intro k hk
        rcases List.mem_cons.mp hk with heq | hmem
        · exact u11 ⟨congrArg (fun p => p.2.1) heq.symm, congrArg (fun p => p.2.2) heq.symm⟩
        · exact h5 k hmem

/-- Lemma 1 step (iii): at most one waste-2 converter (`C¹_{1,3}` or `C⁵_{3,1}`) appears in
`rprTrace t₀` for any dyadic `t₀ ∈ [1/4, 3/4]`, because any step using one drops the source count
from `6` to `4` while source counts are non-increasing along the recursion. -/
theorem rprTrace_at_most_one_waste_two {t₀ : ℚ} (ht : IsDyadic t₀) (hlo : 1 / 4 ≤ t₀)
    (hhi : t₀ ≤ 3 / 4) :
    ((rprTrace t₀).filter (fun e => e == (.s1, 1, 3) || e == (.s5, 3, 1))).length ≤ 1 ∧
      ((rprGraph t₀).numSources ≤ 4 →
        ((rprTrace t₀).filter (fun e => e == (.s1, 1, 3) || e == (.s5, 3, 1))).length = 0) := by
  induction hd : precision t₀ using Nat.strong_induction_on generalizing t₀ with
  | _ d ih =>
    by_cases hb : IsBaseTarget t₀
    · rw [rprTrace_base hb]; simp
    · have hd4 : 4 ≤ precision t₀ := four_le_precision_of_not_base ht hlo hhi hb
      rcases rprStep_target_props ht hlo hhi hb with ⟨ht', hlo', hhi', hpr', _, _, _⟩
      rcases rprGraph_step_counts ht hlo hhi hb with ⟨_, hsrc, _, hij, hle_src⟩
      have htr := rprTrace_step ht hlo hhi hb
      dsimp only at htr
      rw [htr]
      set k := chooseInterval t₀
      set t' := nextTarget k t₀
      set G' := rprGraph t'
      set i := G'.inputConfig.count 0
      set j := G'.inputConfig.count 1
      rcases ih (precision t') (by omega) ht' hlo' hhi' rfl with ⟨ih1, ih0⟩
      by_cases hw2 : (k, i, j) = (.s1, 1, 3) ∨ (k, i, j) = (.s5, 3, 1)
      · have hbool : ((k, i, j) == (.s1, 1, 3) || (k, i, j) == (.s5, 3, 1)) = true := by
          rcases hw2 with h | h <;> simp [h]
        have hG'4 : G'.numSources ≤ 4 := by
          change i + j = G'.numSources at hij
          rcases hw2 with h | h
          · rcases Prod.mk.inj h with ⟨_, h2⟩
            rcases Prod.mk.inj h2 with ⟨hi, hj⟩
            omega
          · rcases Prod.mk.inj h with ⟨_, h2⟩
            rcases Prod.mk.inj h2 with ⟨hi, hj⟩
            omega
        have hG6 : (rprGraph t₀).numSources = 6 := by
          rw [hsrc]
          rcases hw2 with h | h
          · rcases Prod.mk.inj h with ⟨hk, h2⟩
            rcases Prod.mk.inj h2 with ⟨hi, hj⟩
            rw [hk, hi, hj]; exact converter1_1_3_numSources
          · rcases Prod.mk.inj h with ⟨hk, h2⟩
            rcases Prod.mk.inj h2 with ⟨hi, hj⟩
            rw [hk, hi, hj]; exact converter5_3_1_numSources
        rw [List.filter_cons, hbool]
        simp only [↓reduceIte, List.length_cons]
        rw [ih0 hG'4]
        exact ⟨le_rfl, fun hle4 => by omega⟩
      · have hbool : ((k, i, j) == (.s1, 1, 3) || (k, i, j) == (.s5, 3, 1)) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨fun h => hw2 (Or.inl h), fun h => hw2 (Or.inr h)⟩
        rw [List.filter_cons, hbool]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨ih1, fun hle4 => ih0 (le_trans hle_src hle4)⟩

/-! ### Lemma 1: Sink-Count Bound on `G₀` (Section 5) -/

/-- Exact integer form of **Lemma 1** (`lem: sink nodes in hatG'`, Section 5):
for every dyadic target `t₀ ∈ [1/4, 3/4]`, `2 * (rprGraph t₀).numSinks ≤ precision t₀ + 6`. -/
theorem lemma_rpr_two_mul_numSinks_le {t₀ : ℚ} (ht : IsDyadic t₀) (hlo : 1 / 4 ≤ t₀)
    (hhi : t₀ ≤ 3 / 4) :
    2 * (rprGraph t₀).numSinks ≤ precision t₀ + 6 := by
  rw [MixingGraph.numSinks_eq_numSources]
  induction hd : precision t₀ using Nat.strong_induction_on generalizing t₀ with
  | _ d ih =>
    by_cases hb : IsBaseTarget t₀
    · rw [rprGraph_base hb]
      have hs3 := (baseGraph_spec hb).2.2.1
      omega
    · have hd4 : 4 ≤ precision t₀ := four_le_precision_of_not_base ht hlo hhi hb
      rcases rprStep_target_props ht hlo hhi hb with ⟨ht', hlo', hhi', hpr', _, _, _⟩
      rcases rprGraph_correct ht' hlo' hhi' with ⟨hbin', _, hc0', hc1'⟩
      rcases rprGraph_step_counts ht hlo hhi hb with ⟨_, hsrc, _, hij, _⟩
      rcases rprStep_unused_converters ht hlo hhi hb with ⟨u1, u2, u3, u4⟩
      have u11 := rprStep_ne_one_one ht hlo hhi hb
      set k := chooseInterval t₀
      set t' := nextTarget k t₀
      set G' := rprGraph t'
      set i := G'.inputConfig.count 0
      set j := G'.inputConfig.count 1
      have hih : 2 * G'.numSources ≤ precision t' + 6 :=
        ih (precision t') (by omega) ht' hlo' hhi' rfl
      have hconv_waste :
          converterWaste (converter k i j) i j ≤ 1 ∨
            ((k = .s1 ∧ i = 1 ∧ j = 3) ∨ (k = .s5 ∧ i = 3 ∧ j = 1)) := by
        cases hk : k with
        | s1 =>
          have hw := (converter1_spec hc0' hc1').2.2.1
          by_cases h13 : i = 1 ∧ j = 3
          · exact Or.inr (Or.inl ⟨rfl, h13.1, h13.2⟩)
          · left
            have hnot : ¬((i, j) = (1, 1) ∨ (i, j) = (1, 3) ∨ (i, j) = (3, 2) ∨ (i, j) = (6, 1)) :=
              by
                rintro (h | h | h | h)
                · exact u11 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
                · exact h13 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
                · exact u2 (Prod.ext hk (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
                · exact u1 (Prod.ext hk (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hw
            exact hw
        | s2 =>
          exact Or.inl (converter2_spec hc0' hc1').2.2.1
        | s3 =>
          have hw := (converter3_spec hc0' hc1').2.2.1
          have hnot : (i, j) ≠ (1, 1) :=
            fun h => u11 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hw
          exact Or.inl hw
        | s4 =>
          exact Or.inl (converter4_spec hc0' hc1').2.2.1
        | s5 =>
          have hw := (converter5_spec hc0' hc1').2.2.1
          by_cases h31 : i = 3 ∧ j = 1
          · exact Or.inr (Or.inr ⟨rfl, h31.1, h31.2⟩)
          · left
            have hnot : ¬((i, j) = (1, 1) ∨ (i, j) = (3, 1) ∨ (i, j) = (2, 3) ∨ (i, j) = (1, 6)) :=
              by
                rintro (h | h | h | h)
                · exact u11 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
                · exact h31 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
                · exact u4 (Prod.ext hk (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
                · exact u3 (Prod.ext hk (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hw
            exact hw
      rcases hconv_waste with hw1 | (⟨hk, hi1, hj3⟩ | ⟨hk, hi3, hj1⟩)
      · have hle_s : (rprGraph t₀).numSources ≤ G'.numSources + 1 := by
          rw [hsrc, ← hij]
          have hadd := add_converterWaste_eq_numSources (converter_spec k hc0' hc1').1
          omega
        omega
      · have hG'4 : G'.numSources = 4 := by change i + j = G'.numSources at hij; omega
        have hnb' : ¬IsBaseTarget t' := by
          intro hb'
          have hs3 : G'.numSources ≤ 3 := by
            change (rprGraph t').numSources ≤ 3
            rw [rprGraph_base hb']
            exact (baseGraph_spec hb').2.2.1
          omega
        have hd4' : 4 ≤ precision t' := four_le_precision_of_not_base ht' hlo' hhi' hnb'
        have hG6 : (rprGraph t₀).numSources = 6 := by
          rw [hsrc, hk, hi1, hj3]; exact converter1_1_3_numSources
        omega
      · have hG'4 : G'.numSources = 4 := by change i + j = G'.numSources at hij; omega
        have hnb' : ¬IsBaseTarget t' := by
          intro hb'
          have hs3 : G'.numSources ≤ 3 := by
            change (rprGraph t').numSources ≤ 3
            rw [rprGraph_base hb']
            exact (baseGraph_spec hb').2.2.1
          omega
        have hd4' : 4 ≤ precision t' := four_le_precision_of_not_base ht' hlo' hhi' hnb'
        have hG6 : (rprGraph t₀).numSources = 6 := by
          rw [hsrc, hk, hi3, hj1]; exact converter5_3_1_numSources
        omega

/-- **Lemma 1** (`lem: sink nodes in hatG'`, Section 5):
for every dyadic concentration `t₀ ∈ [1/4, 3/4]`, the mixing graph `G₀ = rprGraph t₀` has at most
`d₀ / 2 + 3` sink nodes, where `d₀ = precision t₀`. -/
theorem lemma_rpr_numSinks_le {t₀ : ℚ} (ht : IsDyadic t₀) (hlo : 1 / 4 ≤ t₀) (hhi : t₀ ≤ 3 / 4) :
    ((rprGraph t₀).numSinks : ℚ) ≤ (precision t₀ : ℚ) / 2 + 3 := by
  have h := lemma_rpr_two_mul_numSinks_le ht hlo hhi
  have hq : (2 : ℚ) * ((rprGraph t₀).numSinks : ℚ) ≤ (precision t₀ : ℚ) + 6 := by
    exact_mod_cast h
  linarith

/-! ### Initial Shift (IS) Converter `C₀` and Full Algorithm `RPR-IS` (Section 3) -/

private def halveLayerSrc (m : ℕ) (c : ℚ) : Fin (2 * m) → ℚ :=
  fun x => if x.val < m then 0 else c

private def halveLayerStepsAux (m : ℕ) : (r : ℕ) → r ≤ m → List (Fin (2 * m) × Fin (2 * m))
  | 0, _ => []
  | r + 1, hr =>
    (⟨r, by omega⟩, ⟨m + r, by omega⟩) :: halveLayerStepsAux m r (by omega)

private theorem halveLayerStepsAux_length (m r : ℕ) (hr : r ≤ m) :
    (halveLayerStepsAux m r hr).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [halveLayerStepsAux, ih]

private theorem halveLayerStepsAux_ne (m r : ℕ) (hr : r ≤ m) :
    ∀ p ∈ halveLayerStepsAux m r hr, p.1 ≠ p.2 := by
  induction r with
  | zero => intro _ h; cases h
  | succ r ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    · exact ih (by omega) p hmem

private theorem evalSteps_halveLayerStepsAux (m r : ℕ) (hr : r ≤ m) (c : ℚ) :
    ∀ (v : Fin (2 * m) → ℚ),
      (∀ x : Fin (2 * m), x.val < r → v x = 0) →
      (∀ x : Fin (2 * m), m ≤ x.val → x.val < m + r → v x = c) →
      ∀ x : Fin (2 * m),
        MixingGraph.evalSteps v (halveLayerStepsAux m r hr) x =
          if x.val < r ∨ (m ≤ x.val ∧ x.val < m + r) then c / 2 else v x := by
  induction r with
  | zero =>
    intro v _ _ x
    simp [halveLayerStepsAux, MixingGraph.evalSteps_nil]
  | succ r ih =>
    intro v h0 hc x
    simp only [halveLayerStepsAux, MixingGraph.evalSteps_cons]
    let j₀ : Fin (2 * m) := ⟨r, by omega⟩
    let j₁ : Fin (2 * m) := ⟨m + r, by omega⟩
    let v' := MixingGraph.stepVec v j₀ j₁
    have hv'0 : ∀ y : Fin (2 * m), y.val < r → v' y = 0 := by
      intro y hy
      have hne0 : y ≠ j₀ := fun h => by have := congrArg Fin.val h; dsimp [j₀] at this; omega
      have hne1 : y ≠ j₁ := fun h => by have := congrArg Fin.val h; dsimp [j₁] at this; omega
      simp [v', MixingGraph.stepVec_apply, hne0, hne1, h0 y (by omega)]
    have hv'c : ∀ y : Fin (2 * m), m ≤ y.val → y.val < m + r → v' y = c := by
      intro y hy1 hy2
      have hne0 : y ≠ j₀ := fun h => by have := congrArg Fin.val h; dsimp [j₀] at this; omega
      have hne1 : y ≠ j₁ := fun h => by have := congrArg Fin.val h; dsimp [j₁] at this; omega
      simp [v', MixingGraph.stepVec_apply, hne0, hne1, hc y hy1 (by omega)]
    rw [ih (by omega) v' hv'0 hv'c x]
    by_cases hlt : x.val < r ∨ (m ≤ x.val ∧ x.val < m + r)
    · have hlt' : x.val < r + 1 ∨ (m ≤ x.val ∧ x.val < m + (r + 1)) := by omega
      simp [hlt, hlt']
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      by_cases hx : x = j₀ ∨ x = j₁
      · have hx_val : x.val < r + 1 ∨ (m ≤ x.val ∧ x.val < m + (r + 1)) := by
          rcases hx with rfl | rfl <;> simp [j₀, j₁]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hx_val)]
        simp only [v', MixingGraph.stepVec_apply, hx, ↓reduceIte]
        rw [h0 j₀ (by simp [j₀]), hc j₁ (by simp [j₁]) (by simp [j₁]), zero_add]
      · have hx_val : ¬(x.val < r + 1 ∨ (m ≤ x.val ∧ x.val < m + (r + 1))) := by
          intro h
          apply hx
          by_cases h1 : x.val = r
          · exact Or.inl (Fin.ext h1)
          · by_cases h2 : x.val = m + r
            · exact Or.inr (Fin.ext h2)
            · omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hx_val)]
        simp [v', MixingGraph.stepVec_apply, hx]

/-- Single parallel halving layer: mixes `m` buffer droplets (`0`) with `m` droplets of
concentration `c` in `m` disjoint mixers, producing `2 * m` droplets of `c / 2`. -/
private def halveLayer (m : ℕ) (c : ℚ) : MixingGraph :=
  MixingGraph.ofSteps (halveLayerSrc m c) (halveLayerStepsAux m m le_rfl)
    (halveLayerStepsAux_ne m m le_rfl)

private theorem halveLayer_spec (m : ℕ) (c : ℚ) :
    (halveLayer m c).inputConfig =
        Multiset.replicate m (0 : ℚ) + Multiset.replicate m c ∧
      (halveLayer m c).outputConfig = Multiset.replicate (2 * m) (c / 2) ∧
      (halveLayer m c).numSources = 2 * m ∧
      (halveLayer m c).numMixers = m := by
  refine ⟨?_, ?_, MixingGraph.numSources_ofSteps .., ?_⟩
  · rw [halveLayer, MixingGraph.inputConfig_ofSteps]
    have hsplit : (Finset.univ : Finset (Fin (2 * m))).val =
        (Finset.univ.filter (fun x : Fin (2 * m) => x.val < m)).val +
          (Finset.univ.filter (fun x : Fin (2 * m) => ¬x.val < m)).val := by
      have hdisj : Disjoint (Finset.univ.filter (fun x : Fin (2 * m) => x.val < m))
          (Finset.univ.filter (fun x : Fin (2 * m) => ¬x.val < m)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hunion : Finset.univ.filter (fun x : Fin (2 * m) => x.val < m) ∪
          Finset.univ.filter (fun x : Fin (2 * m) => ¬x.val < m) = Finset.univ := by
        ext x; simp; omega
      rw [← Finset.disjUnion_val _ _ hdisj, Finset.disjUnion_eq_union, hunion]
    have hcard1 : (Finset.univ.filter (fun x : Fin (2 * m) => x.val < m)).card = m := by
      refine (Finset.card_bij (fun (x : Fin m) _ => (⟨x.val, by omega⟩ : Fin (2 * m)))
        (fun x _ => by simp [x.isLt])
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val (n := 2 * m)) h))
        (fun y hy => ⟨⟨y.val, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)).symm.trans
        (by simp)
    have hcard2 : (Finset.univ.filter (fun x : Fin (2 * m) => ¬x.val < m)).card = m := by
      have htot := congrArg Multiset.card hsplit
      rw [Multiset.card_add, Finset.card_val, Finset.card_val, Finset.card_val,
        Finset.card_fin, hcard1] at htot
      omega
    rw [hsplit, Multiset.map_add]
    have hm1 : (Finset.univ.filter (fun x : Fin (2 * m) => x.val < m)).val.map
        (halveLayerSrc m c) = Multiset.replicate m (0 : ℚ) := by
      rw [Multiset.eq_replicate]
      refine ⟨by rw [Multiset.card_map, Finset.card_val, hcard1], ?_⟩
      intro q hq
      rcases Multiset.mem_map.mp hq with ⟨x, hx, rfl⟩
      have hx' := (Finset.mem_filter.mp (Finset.mem_val.mp hx)).2
      simp [halveLayerSrc, hx']
    have hm2 : (Finset.univ.filter (fun x : Fin (2 * m) => ¬x.val < m)).val.map
        (halveLayerSrc m c) = Multiset.replicate m c := by
      rw [Multiset.eq_replicate]
      refine ⟨by rw [Multiset.card_map, Finset.card_val, hcard2], ?_⟩
      intro q hq
      rcases Multiset.mem_map.mp hq with ⟨x, hx, rfl⟩
      have hx' := (Finset.mem_filter.mp (Finset.mem_val.mp hx)).2
      simp [halveLayerSrc, hx']
    rw [hm1, hm2]
  · rw [halveLayer, MixingGraph.outputConfig_ofSteps, Multiset.eq_replicate]
    refine ⟨by simp, ?_⟩
    intro q hq
    rcases Multiset.mem_map.mp hq with ⟨x, _, rfl⟩
    rw [evalSteps_halveLayerStepsAux m m le_rfl c (halveLayerSrc m c)
      (fun y hy => by simp [halveLayerSrc, hy])
      (fun y hy1 _ => by simp [halveLayerSrc, Nat.not_lt.mpr hy1]) x]
    have hx_cond : x.val < m ∨ (m ≤ x.val ∧ x.val < m + m) := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx_cond)]
  · rw [halveLayer, MixingGraph.numMixers_ofSteps, halveLayerStepsAux_length]

/-- Pure halving network producing at least `j` droplets of concentration `1 / 2 ^ k`
from binary inputs for `k ≥ 1`, using at most `j + k` sources and `j + k` mixers. -/
private def pureHalvingGraph : ℕ → ℕ → MixingGraph
  | 0, j => MixingGraph.identityGraph (fun _ : Fin j => (1 : ℚ))
  | 1, j => halveLayer ((j + 1) / 2) 1
  | k + 2, j =>
    let j' := (j + 1) / 2
    MixingGraph.couple (halveLayer j' (1 / (2 : ℚ) ^ (k + 1))) (pureHalvingGraph (k + 1) j')

private theorem pureHalvingGraph_spec (k : ℕ) (hk : 1 ≤ k) :
    ∀ j : ℕ, 1 ≤ j →
      (pureHalvingGraph k j).HasBinaryInputs ∧
        HasInteriorOutputs (pureHalvingGraph k j) ∧
        Multiset.replicate j (1 / (2 : ℚ) ^ k) ≤ (pureHalvingGraph k j).outputConfig ∧
        (pureHalvingGraph k j).numSources ≤ j + k ∧
        (pureHalvingGraph k j).numMixers ≤ j + k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro j hj
      set j' := (j + 1) / 2
      rcases halveLayer_spec j' 1 with ⟨hin, hout, hsrc, hmix⟩
      have hbin : (halveLayer j' 1).HasBinaryInputs := by
        rw [MixingGraph.hasBinaryInputs_iff_forall_mem, hin]
        intro x hx
        simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hint : HasInteriorOutputs (halveLayer j' 1) := by
        rw [hasInteriorOutputs_iff]
        intro x hx
        rw [hout, Multiset.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩
        norm_num
      refine ⟨hbin, hint, ?_, ?_, ?_⟩
      · change Multiset.replicate j (1 / (2 : ℚ) ^ 1) ≤ (halveLayer j' 1).outputConfig
        rw [hout, pow_one]
        exact (Multiset.replicate_le_replicate _).mpr (by omega)
      · change (halveLayer j' 1).numSources ≤ j + 1; omega
      · change (halveLayer j' 1).numMixers ≤ j + 1; omega
    | succ k' =>
      intro j hj
      set j' := (j + 1) / 2
      have hj' : 1 ≤ j' := by omega
      rcases ih (by omega) j' hj' with ⟨hbin0, hint0, hle0, hsrc0, hmix0⟩
      set X := halveLayer j' (1 / (2 : ℚ) ^ (k' + 1))
      rcases halveLayer_spec j' (1 / (2 : ℚ) ^ (k' + 1)) with ⟨hXin, hXout, _, hXmix⟩
      have hXin' : X.inputConfig = Multiset.replicate j' (0 : ℚ) + Multiset.replicate 0 (1 : ℚ) +
          Multiset.replicate j' (1 / (2 : ℚ) ^ (k' + 1)) := by
        change (halveLayer j' (1 / (2 : ℚ) ^ (k' + 1))).inputConfig = _
        rw [hXin, Multiset.replicate_zero, add_zero]
      have hhalf_eq : (1 / (2 : ℚ) ^ (k' + 1)) / 2 = 1 / (2 : ℚ) ^ (k' + 2) := by
        rw [div_div, ← pow_succ]
      have hXint : HasInteriorOutputs X := by
        rw [hasInteriorOutputs_iff]
        intro x hx
        change x ∈ (halveLayer j' (1 / (2 : ℚ) ^ (k' + 1))).outputConfig at hx
        rw [hXout, Multiset.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩
        rw [hhalf_eq]
        have hpow_gt : (1 : ℚ) < (2 : ℚ) ^ (k' + 2) := by
          have h2 : 1 < 2 ^ (k' + 2) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ k' + 2 by omega)
            omega
          exact_mod_cast h2
        exact ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
      rcases couple_extender_spec hbin0 hint0 hXint hXin' hle0 with
        ⟨hbin', hint', _, hout', hsrc', hmix'⟩
      refine ⟨hbin', hint', ?_, ?_, ?_⟩
      · change Multiset.replicate j (1 / (2 : ℚ) ^ (k' + 2)) ≤
          (MixingGraph.couple X (pureHalvingGraph (k' + 1) j')).outputConfig
        rw [hout', hXout, hhalf_eq]
        exact le_trans ((Multiset.replicate_le_replicate _).mpr (by omega))
          (Multiset.le_add_left _ _)
      · change (MixingGraph.couple X (pureHalvingGraph (k' + 1) j')).numSources ≤ j + (k' + 2)
        omega
      · change (MixingGraph.couple X (pureHalvingGraph (k' + 1) j')).numMixers ≤ j + (k' + 2)
        change X.numMixers = j' at hXmix
        omega

/-- Initial Shift converter `C₀` (Section 3): an `(i : 0, j : 1 / 2 ^ k)`-converter for `k ≥ 1`
producing at most `k` waste droplets and using at most `j + k` micro-mixers. -/
def initialShiftConverter (k i j : ℕ) : MixingGraph :=
  MixingGraph.couple (MixingGraph.identityGraph (fun _ : Fin i => (0 : ℚ))) (pureHalvingGraph k j)

/-- Exact specification of the Initial Shift converter `C₀` (Section 3, lines 791–803). -/
theorem initialShiftConverter_spec {k i j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    IsConverter (initialShiftConverter k i j) i 0 j (1 / (2 : ℚ) ^ k) ∧
      converterWaste (initialShiftConverter k i j) i j ≤ k ∧
      (initialShiftConverter k i j).numSources ≤ i + j + k ∧
      (initialShiftConverter k i j).numMixers ≤ j + k := by
  rcases pureHalvingGraph_spec k hk j hj with ⟨hbinH, hintH, hleH, hsrcH, hmixH⟩
  set Z := MixingGraph.identityGraph (fun _ : Fin i => (0 : ℚ))
  set H := pureHalvingGraph k j
  have hZin : Z.inputConfig = Multiset.replicate i (0 : ℚ) := by
    rw [MixingGraph.inputConfig_identityGraph, Multiset.eq_replicate]
    refine ⟨by simp, ?_⟩
    intro q hq
    rcases Multiset.mem_map.mp hq with ⟨_, _, rfl⟩
    rfl
  have hZout : Z.outputConfig = Multiset.replicate i (0 : ℚ) := by
    rw [MixingGraph.outputConfig_identityGraph, Multiset.eq_replicate]
    refine ⟨by simp, ?_⟩
    intro q hq
    rcases Multiset.mem_map.mp hq with ⟨_, _, rfl⟩
    rfl
  have hH0 : H.outputConfig.count 0 = 0 :=
    Multiset.count_eq_zero.mpr (fun h => by linarith [(hasInteriorOutputs_iff.mp hintH 0 h).1])
  have hsub_in : Z.inputConfig - H.outputConfig = Multiset.replicate i (0 : ℚ) := by
    rw [hZin, Multiset.ext]
    intro x
    rw [Multiset.count_sub, Multiset.count_replicate]
    by_cases hx : x = 0
    · subst hx; simp [hH0]
    · have h0x : (0 : ℚ) ≠ x := Ne.symm hx
      simp [h0x]
  have hsub_out : H.outputConfig - Z.inputConfig = H.outputConfig := by
    rw [hZin, Multiset.ext]
    intro x
    rw [Multiset.count_sub, Multiset.count_replicate]
    by_cases hx : x = 0
    · subst hx; simp [hH0]
    · have h0x : (0 : ℚ) ≠ x := Ne.symm hx
      simp [h0x]
  have hin : (initialShiftConverter k i j).inputConfig =
      H.inputConfig + Multiset.replicate i (0 : ℚ) := by
    unfold initialShiftConverter
    rw [MixingGraph.inputConfig_couple, hsub_in]
  have hout : (initialShiftConverter k i j).outputConfig =
      H.outputConfig + Multiset.replicate i (0 : ℚ) := by
    unfold initialShiftConverter
    rw [MixingGraph.outputConfig_couple, hsub_out, hZout]
  have hbin : (initialShiftConverter k i j).HasBinaryInputs := by
    rw [MixingGraph.hasBinaryInputs_iff_forall_mem, hin]
    intro x hx
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with hH | ⟨_, rfl⟩
    · exact (MixingGraph.hasBinaryInputs_iff_forall_mem H).mp hbinH x hH
    · exact Or.inl rfl
  have hconv : IsConverter (initialShiftConverter k i j) i 0 j (1 / (2 : ℚ) ^ k) := by
    refine isConverter_mk hbin ?_
    rw [hout, add_comm]
    exact add_le_add hleH le_rfl
  have hsrc : (initialShiftConverter k i j).numSources = H.numSources + i := by
    have hc := congrArg Multiset.card hin
    rw [MixingGraph.card_inputConfig, Multiset.card_add, MixingGraph.card_inputConfig,
      Multiset.card_replicate] at hc
    exact hc
  have hmix : (initialShiftConverter k i j).numMixers = H.numMixers := by
    unfold initialShiftConverter
    rw [MixingGraph.numMixers_couple, MixingGraph.numMixers_identityGraph, add_zero]
  refine ⟨hconv, ?_, by omega, by omega⟩
  rw [converterWaste_eq]
  omega

/-- Auxiliary half of Algorithm `RPR-IS` for `t ≤ 3 / 4`. -/
private def rprisGraphLeThreeFourths (t : ℚ) : MixingGraph :=
  if t < 1 / 4 then
    let γ := leadingBits t
    let σ := if (3 / 8 : ℚ) < (2 : ℚ) ^ (γ - 1) * t then 1 else 0
    let k := γ - σ
    let t₀ := (2 : ℚ) ^ k * t
    let G₀ := rprGraph t₀
    let i := G₀.inputConfig.count 0
    let j := G₀.inputConfig.count 1
    let C₀ := initialShiftConverter k i j
    let G₀' := G₀.relabel 0 (1 / (2 : ℚ) ^ k)
    MixingGraph.couple G₀' C₀
  else
    rprGraph t

/-- Full **Algorithm RPR-IS** (Section 3 of `arXiv:1908.09618`):
for any dyadic target concentration `t ∈ (0, 1)`, constructs a binary-input mixing graph producing
`t` with waste at most `(precision t + leadingBits t) / 2 + 2`. -/
def rprisGraph (t : ℚ) : MixingGraph :=
  if t ≤ 3 / 4 then
    rprisGraphLeThreeFourths t
  else
    (rprisGraphLeThreeFourths (1 - t)).complement

theorem rprisGraph_of_lt_quarter {t : ℚ} (hlt : t < 1 / 4) :
    let γ := leadingBits t
    let σ := if (3 / 8 : ℚ) < (2 : ℚ) ^ (γ - 1) * t then 1 else 0
    let k := γ - σ
    let t₀ := (2 : ℚ) ^ k * t
    let G₀ := rprGraph t₀
    let i := G₀.inputConfig.count 0
    let j := G₀.inputConfig.count 1
    rprisGraph t =
      MixingGraph.couple (G₀.relabel 0 (1 / (2 : ℚ) ^ k)) (initialShiftConverter k i j) := by
  have hle : t ≤ 3 / 4 := by linarith
  unfold rprisGraph rprisGraphLeThreeFourths
  rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ite_eq_left_of_eq_true _ _ (eq_true hlt)]

theorem rprisGraph_of_mid {t : ℚ} (hlo : 1 / 4 ≤ t) (hhi : t ≤ 3 / 4) :
    rprisGraph t = rprGraph t := by
  have hnlt : ¬t < 1 / 4 := not_lt.mpr hlo
  unfold rprisGraph rprisGraphLeThreeFourths
  rw [ite_eq_left_of_eq_true _ _ (eq_true hhi), ite_eq_right_of_eq_false _ _ (eq_false hnlt)]

theorem rprisGraph_of_gt_three_fourths {t : ℚ} (hgt : 3 / 4 < t) :
    rprisGraph t = (rprisGraph (1 - t)).complement := by
  have hnle : ¬t ≤ 3 / 4 := not_le.mpr hgt
  have hcomp_le : 1 - t ≤ 3 / 4 := by linarith
  unfold rprisGraph
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnle), ite_eq_left_of_eq_true _ _ (eq_true hcomp_le)]

/-! ### Theorem 1: Waste Bound of Algorithm `RPR-IS` (Section 5) -/

private theorem rprisGraphLeThreeFourths_spec {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t)
    (hhi : t ≤ 3 / 4) :
    (rprisGraphLeThreeFourths t).HasBinaryInputs ∧
      (rprisGraphLeThreeFourths t).Produces t ∧
      2 * (rprisGraphLeThreeFourths t).waste ≤ precision t + leadingBits t + 4 := by
  unfold rprisGraphLeThreeFourths
  by_cases hlt : t < 1 / 4
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    dsimp only
    rcases leadingBits_of_lt_quarter ht h0 hlt with ⟨hγ2, hlo1, hhi1⟩
    have hγlt : leadingBits t < precision t := leadingBits_lt_precision ht h0 (by linarith)
    set γ := leadingBits t
    set σ := if (3 / 8 : ℚ) < (2 : ℚ) ^ (γ - 1) * t then 1 else 0
    set k := γ - σ
    set t₀ := (2 : ℚ) ^ k * t
    have hk1 : 1 ≤ k := by simp only [k, σ]; split_ifs <;> omega
    have hk_le : k ≤ γ := by omega
    have hk_lt : k < precision t := by omega
    have ht₀_bounds : 1 / 4 ≤ t₀ ∧ t₀ ≤ 3 / 4 := by
      simp only [t₀, k, σ]
      split_ifs with h38
      · exact ⟨by linarith, by linarith⟩
      · push Not at h38
        have hpow : (2 : ℚ) ^ γ = 2 * (2 : ℚ) ^ (γ - 1) := by
          have : γ = (γ - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [Nat.sub_zero, hpow, mul_assoc]
        exact ⟨by linarith, by linarith⟩
    rcases precision_two_pow_mul ht h0 (by linarith) hk_lt with ⟨ht₀_dy, ht₀_prec⟩
    rcases rprGraph_correct ht₀_dy ht₀_bounds.1 ht₀_bounds.2 with ⟨hbin0, hprod0, hc0, hc1⟩
    have hlem1 := lemma_rpr_two_mul_numSinks_le ht₀_dy ht₀_bounds.1 ht₀_bounds.2
    rw [MixingGraph.numSinks_eq_numSources, ht₀_prec] at hlem1
    set G₀ := rprGraph t₀
    set i := G₀.inputConfig.count 0
    set j := G₀.inputConfig.count 1
    have hij : i + j = G₀.numSources := MixingGraph.count_zero_add_count_one_eq_numSources hbin0
    rcases initialShiftConverter_spec hk1 hc1 (i := i) with ⟨hconv0, _, hsrc0, _⟩
    have hle : (G₀.relabel 0 (1 / (2 : ℚ) ^ k)).inputConfig ≤
        (initialShiftConverter k i j).outputConfig := by
      rw [inputConfig_relabel_of_binary hbin0, zero_add]
      exact hconv0.output_le
    have hbin : (MixingGraph.couple (G₀.relabel 0 (1 / (2 : ℚ) ^ k))
        (initialShiftConverter k i j)).HasBinaryInputs := by
      rw [MixingGraph.hasBinaryInputs_iff_forall_mem, MixingGraph.inputConfig_couple_of_le hle]
      exact (MixingGraph.hasBinaryInputs_iff_forall_mem _).mp hconv0.hasBinaryInputs
    have hprod : (MixingGraph.couple (G₀.relabel 0 (1 / (2 : ℚ) ^ k))
        (initialShiftConverter k i j)).Produces t := by
      have hrel := produces_relabel_of_produces hprod0 0 (1 / (2 : ℚ) ^ k)
      have ht_eq : 0 + 1 / (2 : ℚ) ^ k * t₀ = t := by
        simp only [t₀]
        have hne : (2 : ℚ) ^ k ≠ 0 := by positivity
        field_simp
        ring
      rw [ht_eq] at hrel
      exact MixingGraph.produces_couple_of_produces hrel
    have hsrc : (MixingGraph.couple (G₀.relabel 0 (1 / (2 : ℚ) ^ k))
        (initialShiftConverter k i j)).numSources = (initialShiftConverter k i j).numSources :=
      MixingGraph.numSources_couple_of_le hle
    have hge1 : 1 ≤ (initialShiftConverter k i j).numSources := by
      have := hconv0.le_numSources; omega
    refine ⟨hbin, hprod, ?_⟩
    rw [MixingGraph.waste_eq, hsrc]
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
    have hlo : 1 / 4 ≤ t := not_lt.mp hlt
    rcases rprGraph_correct ht hlo hhi with ⟨hbin, hprod, hc0, hc1⟩
    have hlem1 := lemma_rpr_two_mul_numSinks_le ht hlo hhi
    rw [MixingGraph.numSinks_eq_numSources] at hlem1
    have htot := MixingGraph.count_zero_add_count_one_eq_numSources hbin
    refine ⟨hbin, hprod, ?_⟩
    rw [MixingGraph.waste_eq]
    omega

/-- Exact integer form of **Theorem 1** (`thm: waste bound`, Section 5):
for every dyadic target concentration `t ∈ (0, 1)`, `rprisGraph t` has binary inputs, produces `t`,
and satisfies `2 * (rprisGraph t).waste ≤ precision t + leadingBits t + 4`. -/
theorem theorem_waste_bound_nat {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t) (h1 : t < 1) :
    (rprisGraph t).HasBinaryInputs ∧ (rprisGraph t).Produces t ∧
      2 * (rprisGraph t).waste ≤ precision t + leadingBits t + 4 := by
  unfold rprisGraph
  by_cases hle : t ≤ 3 / 4
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
    exact rprisGraphLeThreeFourths_spec ht h0 hle
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]
    have hcomp_dy : IsDyadic (1 - t) := isDyadic_one.sub ht
    rcases rprisGraphLeThreeFourths_spec hcomp_dy (by linarith) (by linarith) with
      ⟨hbin, hprod, hw⟩
    refine ⟨MixingGraph.hasBinaryInputs_complement hbin, ?_, ?_⟩
    · rw [MixingGraph.produces_iff, MixingGraph.outputConfig_complement]
      have hmem : 1 - t ∈ (rprisGraphLeThreeFourths (1 - t)).outputConfig :=
        (MixingGraph.produces_iff _ _).mp hprod
      have hmap := Multiset.mem_map_of_mem (fun c : ℚ => 1 - c) hmem
      have ht_eq : 1 - (1 - t) = t := by ring
      rwa [ht_eq] at hmap
    · rw [MixingGraph.waste_eq, MixingGraph.numSources_complement, ← MixingGraph.waste_eq]
      rw [precision_one_sub ht h0 h1, leadingBits_one_sub ht h0 h1] at hw
      exact hw

/-- **Theorem 1** (`thm: waste bound`, Section 5 of `arXiv:1908.09618`):
for every dyadic target concentration `t ∈ (0, 1)`, the mixing graph `G = rprisGraph t` computed
by Algorithm `RPR-IS` has binary inputs, produces `t`, and produces at most
`(precision t + leadingBits t) / 2 + 2` waste droplets. -/
theorem theorem_waste_bound {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t) (h1 : t < 1) :
    (rprisGraph t).HasBinaryInputs ∧ (rprisGraph t).Produces t ∧
      ((rprisGraph t).waste : ℚ) ≤ (precision t + leadingBits t : ℚ) / 2 + 2 := by
  rcases theorem_waste_bound_nat ht h0 h1 with ⟨hbin, hprod, hw⟩
  refine ⟨hbin, hprod, ?_⟩
  have hq : (2 : ℚ) * ((rprisGraph t).waste : ℚ) ≤ (precision t : ℚ) + (leadingBits t : ℚ) + 4 := by
    exact_mod_cast hw
  linarith

end Papers.arxiv_1908_09618
