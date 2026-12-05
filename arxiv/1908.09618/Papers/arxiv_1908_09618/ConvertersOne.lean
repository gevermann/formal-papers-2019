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
public import Mathlib.Data.Set.Defs
public import Papers.arxiv_1908_09618.Converters
public import Papers.arxiv_1908_09618.Coupling
public import Papers.arxiv_1908_09618.MixingGraph

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Converters for Intervals `S₁` and `S₅` and Observation 1 (Section 4.3)

This module formalizes Section 4.3 of Coviello Gonzalez and Chrobak (`arXiv:1908.09618`):
Observation 1 (the lattice decomposition of pairs `(i, j) ∉ 𝒥¹ ∪ {(6, 1)}` using the extender
steps `(-1, 3)` and `(3, -1)`), the `(i : 1/8, j : 3/8)`-converters `C¹_{i,j}`, and the symmetric
`(i : 5/8, j : 7/8)`-converters `C⁵_{i,j}`.

## Main definitions

- `Papers.arxiv_1908_09618.initJ1`: the initial index set `𝒥¹ = {1,2,3}² ∪ {(4,2), (2,5)}`.
- `Papers.arxiv_1908_09618.converter1`: explicit `(i : 1/8, j : 3/8)`-converter `C¹_{i,j}`.
- `Papers.arxiv_1908_09618.converter5`: symmetric `(i : 5/8, j : 7/8)`-converter `C⁵_{i,j}`.

## Main results

- `Papers.arxiv_1908_09618.observation_one`: Observation 1 (`cla: pairs (i,j) for k=2`).
- `Papers.arxiv_1908_09618.converter1_spec` and `converter5_spec`: validity, waste `≤ 1`
  outside the four exceptional pairs (`{(1,1), (1,3), (3,2), (6,1)}` and symmetric twins),
  exact source count `6` for `C¹_{1,3}` and `C⁵_{3,1}`, and linear mixer count `O(i + j)`.
-/

public section

namespace Papers.arxiv_1908_09618

/-! ### Initial Index Set `𝒥¹` and Observation 1 -/

/-- Initial index set `𝒥¹ = {1, 2, 3}² ∪ {(4, 2), (2, 5)}` (Section 4.3). -/
def initJ1 : Set (ℕ × ℕ) :=
  { p | (1 ≤ p.1 ∧ p.1 ≤ 3 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3) ∨ p = (4, 2) ∨ p = (2, 5) }

theorem mem_initJ1_iff (p : ℕ × ℕ) :
    p ∈ initJ1 ↔ (1 ≤ p.1 ∧ p.1 ≤ 3 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3) ∨ p = (4, 2) ∨ p = (2, 5) :=
  Iff.rfl

/-- Computable lattice decomposition `(i', j', φ, ψ)` for `C¹_{i,j}` implementing the proof of
Observation 1 (Section 4.3). -/
private def decomp1 (i j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let r := (i + 3 * j) % 8
  if r = 0 then (2, 2, (i + 3 * j - 8) / 8, (3 * i + j - 8) / 8)
  else if r = 1 then (2, 5, (i + 3 * j - 9) / 8 - 1, (3 * i + j - 11) / 8)
  else if r = 2 then (4, 2, (i + 3 * j - 10) / 8, (3 * i + j - 6) / 8 - 1)
  else if r = 3 then (2, 3, (i + 3 * j - 11) / 8, (3 * i + j - 9) / 8)
  else if r = 4 then (3, 3, (i + 3 * j - 4) / 8 - 1, (3 * i + j - 4) / 8 - 1)
  else if r = 5 then (2, 1, (i + 3 * j - 5) / 8, (3 * i + j - 7) / 8)
  else if r = 6 then (3, 1, (i + 3 * j - 6) / 8, (3 * i + j - 10) / 8)
  else (1, 2, (i + 3 * j - 7) / 8, (3 * i + j - 5) / 8)

private theorem decomp1_spec {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hnot : (i, j) ∉ initJ1) (hne61 : (i, j) ≠ (6, 1)) :
    let d := decomp1 i j
    let i' := d.1
    let j' := d.2.1
    let φ := d.2.2.1
    let ψ := d.2.2.2
    (i', j') ∈ initJ1 ∧ (i', j') ≠ (1, 1) ∧ (i', j') ≠ (1, 3) ∧ (i', j') ≠ (3, 2) ∧
      (i : ℤ) = (i' : ℤ) - φ + 3 * ψ ∧ (j : ℤ) = (j' : ℤ) + 3 * φ - ψ := by
  have hmem : ∀ a b, (a, b) ∈ initJ1 ↔
      (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3) ∨ (a = 4 ∧ b = 2) ∨ (a = 2 ∧ b = 5) := by
    intro a b; simp [initJ1, Prod.ext_iff]
  rw [hmem] at hnot
  have h61 : ¬(i = 6 ∧ j = 1) := fun h => hne61 (Prod.ext h.1 h.2)
  unfold decomp1
  have hmod : (i + 3 * j) % 8 < 8 := Nat.mod_lt _ (by decide)
  have hr : (i + 3 * j) % 8 = 0 ∨ (i + 3 * j) % 8 = 1 ∨ (i + 3 * j) % 8 = 2 ∨
      (i + 3 * j) % 8 = 3 ∨ (i + 3 * j) % 8 = 4 ∨ (i + 3 * j) % 8 = 5 ∨
      (i + 3 * j) % 8 = 6 ∨ (i + 3 * j) % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;>
  · dsimp only; rw [hr]; norm_num only; simp only [↓reduceIte]; rw [hmem]
    refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩ <;> omega

/-- **Observation 1** (`cla: pairs (i,j) for k=2`, Section 4.3):
if `i, j ≥ 1` and `(i, j) ∉ 𝒥¹ ∪ {(6, 1)}`, then there exist integers `φ, ψ ≥ 0` and
`(i', j') ∈ 𝒥¹ \ {(1, 1), (1, 3), (3, 2)}` such that
`(i, j) = (i', j') + φ(-1, 3) + ψ(3, -1)`. -/
theorem observation_one {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hnot : (i, j) ∉ initJ1) (hne61 : (i, j) ≠ (6, 1)) :
    ∃ (i' j' φ ψ : ℕ),
      (i', j') ∈ initJ1 ∧ (i', j') ≠ (1, 1) ∧ (i', j') ≠ (1, 3) ∧ (i', j') ≠ (3, 2) ∧
      (i : ℤ) = (i' : ℤ) - φ + 3 * ψ ∧ (j : ℤ) = (j' : ℤ) + 3 * φ - ψ := by
  have h := decomp1_spec hi hj hnot hne61
  exact ⟨(decomp1 i j).1, (decomp1 i j).2.1, (decomp1 i j).2.2.1, (decomp1 i j).2.2.2, h⟩

/-! ### Initial Converters and Extenders for `S₁ = [1/8, 3/8]` -/

private def c1_2_2 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 8] [(0, 3), (0, 1), (0, 3), (1, 2)] (by decide)

private def c1_2_3 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 0, 8, 8]
    [(0, 4), (0, 1), (0, 4), (1, 2), (0, 1), (0, 5), (0, 2), (1, 3)] (by decide)

private def c1_2_5 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 0, 0, 8, 8, 8]
    [(0, 5), (0, 1), (0, 2), (5, 6), (3, 5), (6, 7), (3, 6), (0, 3), (2, 6), (1, 4)] (by decide)

private def c1_3_1 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 0, 8]
    [(0, 4), (0, 1), (0, 2), (1, 4), (0, 1), (0, 3)] (by decide)

private def c1_3_3 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 0, 0, 8, 8]
    [(0, 5), (0, 1), (0, 5), (1, 2), (0, 1), (0, 3), (4, 6), (1, 4)] (by decide)

private def c1_4_2 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 0, 0, 8, 8]
    [(0, 5), (0, 1), (0, 2), (1, 3), (5, 6), (4, 5)] (by decide)

private def ext1_1 : MixingGraph :=
  ofNatSteps 8 [0, 0, 1, 3] [(2, 3), (0, 2), (1, 3)] (by decide)

private def ext1_2 : MixingGraph :=
  ofNatSteps 16 [0, 16, 2, 6] [(0, 2), (1, 3), (0, 1), (2, 3)] (by decide)

private theorem ext1_1_spec :
    ext1_1.inputConfig =
        Multiset.replicate 2 (0 : ℚ) + Multiset.replicate 0 (1 : ℚ) +
          (Multiset.replicate 1 (1 / 8 : ℚ) + Multiset.replicate 1 (3 / 8 : ℚ)) ∧
      ext1_1.outputConfig = Multiset.replicate 4 (1 / 8 : ℚ) ∧
      HasInteriorOutputs ext1_1 ∧ ext1_1.numMixers = 3 := by
  have h := ofNatSteps_spec 8 [0, 0, 1, 3] [(2, 3), (0, 2), (1, 3)] (by decide) (by decide)
  have hint : HasInteriorOutputs ext1_1 :=
    verify_nat_interior (by decide) [0, 0, 1, 3] [(2, 3), (0, 2), (1, 3)]
      (by decide) (by decide) (by decide)
  have hout_eval : listEvalNat [0, 0, 1, 3] [(2, 3), (0, 2), (1, 3)] = [1, 1, 1, 1] := by decide
  refine ⟨?_, ?_, hint, h.2.2.2⟩
  · change (ofNatSteps 8 [0, 0, 1, 3] [(2, 3), (0, 2), (1, 3)] _).inputConfig = _
    rw [h.1]
    simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
      List.map_cons, List.map_nil, scaleQ_eq_div]
    norm_num
    change (0 : ℚ) ::ₘ (0 : ℚ) ::ₘ (1 / 8 : ℚ) ::ₘ {(3 / 8 : ℚ)} =
      (1 / 8 : ℚ) ::ₘ (0 : ℚ) ::ₘ (0 : ℚ) ::ₘ {(3 / 8 : ℚ)}
    rw [Multiset.cons_swap (0 : ℚ) (1 / 8), Multiset.cons_swap (0 : ℚ) (1 / 8)]
  · change (ofNatSteps 8 [0, 0, 1, 3] [(2, 3), (0, 2), (1, 3)] _).outputConfig = _
    rw [h.2.1, hout_eval]
    simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
      List.map_cons, List.map_nil, scaleQ_eq_div]
    norm_num

private theorem ext1_2_spec :
    ext1_2.inputConfig =
        Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 1 (1 : ℚ) +
          (Multiset.replicate 1 (1 / 8 : ℚ) + Multiset.replicate 1 (3 / 8 : ℚ)) ∧
      ext1_2.outputConfig = Multiset.replicate 4 (3 / 8 : ℚ) ∧
      HasInteriorOutputs ext1_2 ∧ ext1_2.numMixers = 4 := by
  have h := ofNatSteps_spec 16 [0, 16, 2, 6] [(0, 2), (1, 3), (0, 1), (2, 3)]
    (by decide) (by decide)
  have hint : HasInteriorOutputs ext1_2 :=
    verify_nat_interior (by decide) [0, 16, 2, 6] [(0, 2), (1, 3), (0, 1), (2, 3)]
      (by decide) (by decide) (by decide)
  have hout_eval :
      listEvalNat [0, 16, 2, 6] [(0, 2), (1, 3), (0, 1), (2, 3)] = [6, 6, 6, 6] := by decide
  refine ⟨?_, ?_, hint, h.2.2.2⟩
  · change (ofNatSteps 16 [0, 16, 2, 6] [(0, 2), (1, 3), (0, 1), (2, 3)] _).inputConfig = _
    rw [h.1]
    simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
      List.map_cons, List.map_nil, scaleQ_eq_div]
    norm_num
    change (0 : ℚ) ::ₘ (1 : ℚ) ::ₘ (1 / 8 : ℚ) ::ₘ {(3 / 8 : ℚ)} =
      (1 / 8 : ℚ) ::ₘ (0 : ℚ) ::ₘ (1 : ℚ) ::ₘ {(3 / 8 : ℚ)}
    rw [Multiset.cons_swap (1 : ℚ) (1 / 8), Multiset.cons_swap (0 : ℚ) (1 / 8)]
  · change (ofNatSteps 16 [0, 16, 2, 6] [(0, 2), (1, 3), (0, 1), (2, 3)] _).outputConfig = _
    rw [h.2.1, hout_eval]
    simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
      List.map_cons, List.map_nil, scaleQ_eq_div]
    norm_num

private def converter1Init (i' j' : ℕ) : MixingGraph :=
  match i', j' with
  | 1, 1 => c1_2_2
  | 1, 2 => c1_2_2
  | 2, 1 => c1_2_2
  | 2, 2 => c1_2_2
  | 1, 3 => c1_2_3
  | 2, 3 => c1_2_3
  | 2, 5 => c1_2_5
  | 3, 1 => c1_3_1
  | 3, 2 => c1_4_2
  | 3, 3 => c1_3_3
  | 4, 2 => c1_4_2
  | _, _ => c1_2_2

private theorem couple_ext1_1_spec {G : MixingGraph} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hconv : IsConverter G a (1 / 8) b (3 / 8)) (hint : HasInteriorOutputs G) :
    IsConverter (MixingGraph.couple ext1_1 G) (a + 3) (1 / 8) (b - 1) (3 / 8) ∧
      HasInteriorOutputs (MixingGraph.couple ext1_1 G) ∧
      converterWaste (MixingGraph.couple ext1_1 G) (a + 3) (b - 1) = converterWaste G a b ∧
      (MixingGraph.couple ext1_1 G).numMixers = G.numMixers + 3 := by
  have hCle : Multiset.replicate 1 (1 / 8 : ℚ) + Multiset.replicate 1 (3 / 8 : ℚ) ≤
      G.outputConfig :=
    le_trans (add_le_add ((Multiset.replicate_le_replicate _).mpr ha)
      ((Multiset.replicate_le_replicate _).mpr (by omega))) hconv.output_le
  rcases couple_extender_spec hconv.hasBinaryInputs hint ext1_1_spec.2.2.1 ext1_1_spec.1 hCle with
    ⟨hbin', hint', _, hout', hsrc', hmix'⟩
  have hconv' : IsConverter (MixingGraph.couple ext1_1 G) (a + 3) (1 / 8) (b - 1) (3 / 8) := by
    refine isConverter_mk hbin' ?_
    rw [hout', ext1_1_spec.2.1]
    apply replicate_add_replicate_le_of_count (by norm_num)
    · rw [Multiset.count_add, Multiset.count_sub, Multiset.count_add,
        Multiset.count_replicate, Multiset.count_replicate, Multiset.count_replicate]
      have ha_cnt := Multiset.le_iff_count.mp hconv.output_le (1 / 8)
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate] at ha_cnt
      have hne : (3 / 8 : ℚ) ≠ 1 / 8 := by norm_num
      simp only [hne, ↓reduceIte, add_zero] at ha_cnt ⊢
      omega
    · rw [Multiset.count_add, Multiset.count_sub, Multiset.count_add,
        Multiset.count_replicate, Multiset.count_replicate, Multiset.count_replicate]
      have hb_cnt := Multiset.le_iff_count.mp hconv.output_le (3 / 8)
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate] at hb_cnt
      have hne : (1 / 8 : ℚ) ≠ 3 / 8 := by norm_num
      simp only [hne, ↓reduceIte, zero_add] at hb_cnt ⊢
      omega
  refine ⟨hconv', hint', ?_, ?_⟩
  · rw [converterWaste_eq, converterWaste_eq]; omega
  · rw [hmix', ext1_1_spec.2.2.2]

private theorem couple_ext1_2_spec {G : MixingGraph} {a b : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hconv : IsConverter G a (1 / 8) b (3 / 8)) (hint : HasInteriorOutputs G) :
    IsConverter (MixingGraph.couple ext1_2 G) (a - 1) (1 / 8) (b + 3) (3 / 8) ∧
      HasInteriorOutputs (MixingGraph.couple ext1_2 G) ∧
      converterWaste (MixingGraph.couple ext1_2 G) (a - 1) (b + 3) = converterWaste G a b ∧
      (MixingGraph.couple ext1_2 G).numMixers = G.numMixers + 4 := by
  have hCle : Multiset.replicate 1 (1 / 8 : ℚ) + Multiset.replicate 1 (3 / 8 : ℚ) ≤
      G.outputConfig :=
    le_trans (add_le_add ((Multiset.replicate_le_replicate _).mpr (by omega))
      ((Multiset.replicate_le_replicate _).mpr hb)) hconv.output_le
  rcases couple_extender_spec hconv.hasBinaryInputs hint ext1_2_spec.2.2.1 ext1_2_spec.1 hCle with
    ⟨hbin', hint', _, hout', hsrc', hmix'⟩
  have hconv' : IsConverter (MixingGraph.couple ext1_2 G) (a - 1) (1 / 8) (b + 3) (3 / 8) := by
    refine isConverter_mk hbin' ?_
    rw [hout', ext1_2_spec.2.1]
    apply replicate_add_replicate_le_of_count (by norm_num)
    · rw [Multiset.count_add, Multiset.count_sub, Multiset.count_add,
        Multiset.count_replicate, Multiset.count_replicate, Multiset.count_replicate]
      have ha_cnt := Multiset.le_iff_count.mp hconv.output_le (1 / 8)
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate] at ha_cnt
      have hne : (3 / 8 : ℚ) ≠ 1 / 8 := by norm_num
      simp only [hne, ↓reduceIte, add_zero] at ha_cnt ⊢
      omega
    · rw [Multiset.count_add, Multiset.count_sub, Multiset.count_add,
        Multiset.count_replicate, Multiset.count_replicate, Multiset.count_replicate]
      have hb_cnt := Multiset.le_iff_count.mp hconv.output_le (3 / 8)
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate] at hb_cnt
      have hne : (1 / 8 : ℚ) ≠ 3 / 8 := by norm_num
      simp only [hne, ↓reduceIte, zero_add] at hb_cnt ⊢
      omega
  refine ⟨hconv', hint', ?_, ?_⟩
  · rw [converterWaste_eq, converterWaste_eq]; omega
  · rw [hmix', ext1_2_spec.2.2.2]

private def extend1 : ℕ → ℕ → ℕ → ℕ → MixingGraph → MixingGraph
  | 0, _, _, _, G => G
  | n + 1, a, b, φ, G =>
    if 1 ≤ φ ∧ 2 ≤ a then
      extend1 n (a - 1) (b + 3) (φ - 1) (MixingGraph.couple ext1_2 G)
    else
      extend1 n (a + 3) (b - 1) φ (MixingGraph.couple ext1_1 G)

private theorem extend1_spec (n : ℕ) :
    ∀ (a b φ i j : ℕ) (G : MixingGraph),
      φ ≤ n → 1 ≤ a → 1 ≤ b → 3 ≤ a + b →
      1 ≤ i → 1 ≤ j →
      (i : ℤ) = (a : ℤ) - φ + 3 * (n - φ : ℕ) →
      (j : ℤ) = (b : ℤ) + 3 * φ - (n - φ : ℕ) →
      IsConverter G a (1 / 8) b (3 / 8) → HasInteriorOutputs G →
      IsConverter (extend1 n a b φ G) i (1 / 8) j (3 / 8) ∧
        HasInteriorOutputs (extend1 n a b φ G) ∧
        converterWaste (extend1 n a b φ G) i j = converterWaste G a b ∧
        (extend1 n a b φ G).numMixers ≤ G.numMixers + 4 * n := by
  induction n with
  | zero =>
    intro a b φ i j G hφ _ _ _ _ _ hi hj hconv hint
    have ha : a = i := by omega
    have hb : b = j := by omega
    subst ha; subst hb
    exact ⟨hconv, hint, rfl, by simp [extend1]⟩
  | succ n ih =>
    intro a b φ i j G hφ ha hb hab hi hj hi_eq hj_eq hconv hint
    dsimp only [extend1]
    split_ifs with hcond
    · rcases couple_ext1_2_spec hcond.2 hb hconv hint with ⟨hconv', hint', hw', hmix'⟩
      rcases ih (a - 1) (b + 3) (φ - 1) i j (MixingGraph.couple ext1_2 G)
          (by omega) (by omega) (by omega) (by omega) hi hj (by omega) (by omega)
          hconv' hint' with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3.trans hw', by omega⟩
    · have hφ_le : φ ≤ n := by
        by_contra hgt
        have hφ_eq : φ = n + 1 := by omega
        have ha1 : a = 1 := by omega
        omega
      have hb2 : 2 ≤ b := by
        by_contra hlt
        have hb1 : b = 1 := by omega
        have ha2 : 2 ≤ a := by omega
        have hφ0 : φ = 0 := by omega
        omega
      rcases couple_ext1_1_spec ha hb2 hconv hint with ⟨hconv', hint', hw', hmix'⟩
      rcases ih (a + 3) (b - 1) φ i j (MixingGraph.couple ext1_1 G)
          hφ_le (by omega) (by omega) (by omega) hi hj (by omega) (by omega)
          hconv' hint' with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3.trans hw', by omega⟩

private theorem verify_c1_nat (v : List ℕ) (steps : List (ℕ × ℕ))
    (hvalid : listStepsValid v.length steps = true)
    (heven : listStepsEven v steps = true)
    (i j k0 k1 s m : ℕ)
    (hbin : v.all (fun x => decide (x = 0 ∨ x = 8)) = true)
    (hi : i ≤ (listEvalNat v steps).count 1)
    (hj : j ≤ (listEvalNat v steps).count 3)
    (hint : (listEvalNat v steps).all (fun x => decide (0 < x ∧ x < 8)) = true)
    (hk0 : v.count 0 = k0) (hk1 : v.count 8 = k1)
    (hs : v.length = s) (hm : steps.length = m) :
    let G := ofNatSteps 8 v steps hvalid
    IsConverter G i (1 / 8) j (3 / 8) ∧ HasInteriorOutputs G ∧
      G.inputConfig.count 0 = k0 ∧ G.inputConfig.count 1 = k1 ∧
      G.numSources = s ∧ G.numMixers = m := by
  have h := verify_nat_converter (G := ofNatSteps 8 v steps hvalid) (D := 8) (by decide)
    v steps hvalid rfl heven (i := i) (j := j) (a := 1) (b := 3)
    (k0 := k0) (k1 := k1) (s := s) (m := m)
    (by decide) hbin hint hi hj hk0 hk1 hs hm
  have hq1 : scaleQ 8 1 = 1 / 8 := by rw [scaleQ_eq_div]; norm_num
  have hq3 : scaleQ 8 3 = 3 / 8 := by rw [scaleQ_eq_div]; norm_num
  rwa [hq1, hq3] at h

private theorem c1_2_2_spec :
    IsConverter c1_2_2 2 (1 / 8) 2 (3 / 8) ∧ HasInteriorOutputs c1_2_2 ∧
      c1_2_2.inputConfig.count 0 = 3 ∧ c1_2_2.inputConfig.count 1 = 1 ∧
      c1_2_2.numSources = 4 ∧ c1_2_2.numMixers = 4 :=
  verify_c1_nat [0, 0, 0, 8] [(0, 3), (0, 1), (0, 3), (1, 2)] (by decide) (by decide)
    2 2 3 1 4 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem c1_2_3_spec :
    IsConverter c1_2_3 2 (1 / 8) 3 (3 / 8) ∧ HasInteriorOutputs c1_2_3 ∧
      c1_2_3.inputConfig.count 0 = 4 ∧ c1_2_3.inputConfig.count 1 = 2 ∧
      c1_2_3.numSources = 6 ∧ c1_2_3.numMixers = 8 :=
  verify_c1_nat [0, 0, 0, 0, 8, 8]
    [(0, 4), (0, 1), (0, 4), (1, 2), (0, 1), (0, 5), (0, 2), (1, 3)] (by decide) (by decide)
    2 3 4 2 6 8 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem c1_2_5_spec :
    IsConverter c1_2_5 2 (1 / 8) 5 (3 / 8) ∧ HasInteriorOutputs c1_2_5 ∧
      c1_2_5.inputConfig.count 0 = 5 ∧ c1_2_5.inputConfig.count 1 = 3 ∧
      c1_2_5.numSources = 8 ∧ c1_2_5.numMixers = 10 :=
  verify_c1_nat [0, 0, 0, 0, 0, 8, 8, 8]
    [(0, 5), (0, 1), (0, 2), (5, 6), (3, 5), (6, 7), (3, 6), (0, 3), (2, 6), (1, 4)]
    (by decide) (by decide) 2 5 5 3 8 10 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem c1_3_1_spec :
    IsConverter c1_3_1 3 (1 / 8) 1 (3 / 8) ∧ HasInteriorOutputs c1_3_1 ∧
      c1_3_1.inputConfig.count 0 = 4 ∧ c1_3_1.inputConfig.count 1 = 1 ∧
      c1_3_1.numSources = 5 ∧ c1_3_1.numMixers = 6 :=
  verify_c1_nat [0, 0, 0, 0, 8] [(0, 4), (0, 1), (0, 2), (1, 4), (0, 1), (0, 3)]
    (by decide) (by decide) 3 1 4 1 5 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem c1_3_3_spec :
    IsConverter c1_3_3 3 (1 / 8) 3 (3 / 8) ∧ HasInteriorOutputs c1_3_3 ∧
      c1_3_3.inputConfig.count 0 = 5 ∧ c1_3_3.inputConfig.count 1 = 2 ∧
      c1_3_3.numSources = 7 ∧ c1_3_3.numMixers = 8 :=
  verify_c1_nat [0, 0, 0, 0, 0, 8, 8]
    [(0, 5), (0, 1), (0, 5), (1, 2), (0, 1), (0, 3), (4, 6), (1, 4)]
    (by decide) (by decide) 3 3 5 2 7 8 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem c1_4_2_spec :
    IsConverter c1_4_2 4 (1 / 8) 2 (3 / 8) ∧ HasInteriorOutputs c1_4_2 ∧
      c1_4_2.inputConfig.count 0 = 5 ∧ c1_4_2.inputConfig.count 1 = 2 ∧
      c1_4_2.numSources = 7 ∧ c1_4_2.numMixers = 6 :=
  verify_c1_nat [0, 0, 0, 0, 0, 8, 8] [(0, 5), (0, 1), (0, 2), (1, 3), (5, 6), (4, 5)]
    (by decide) (by decide) 4 2 5 2 7 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem converter1Init_spec {i' j' : ℕ} (hmem : (i', j') ∈ initJ1) :
    IsConverter (converter1Init i' j') i' (1 / 8) j' (3 / 8) ∧
      HasInteriorOutputs (converter1Init i' j') ∧
      (converterWaste (converter1Init i' j') i' j' ≤
        if (i', j') = (1, 1) ∨ (i', j') = (1, 3) ∨ (i', j') = (3, 2) then 2 else 1) ∧
      (converter1Init i' j').numMixers ≤ 10 := by
  have h22 := c1_2_2_spec
  have h23 := c1_2_3_spec
  have h25 := c1_2_5_spec
  have h31 := c1_3_1_spec
  have h33 := c1_3_3_spec
  have h42 := c1_4_2_spec
  simp only [initJ1, Set.mem_ofPred_eq, Prod.ext_iff] at hmem
  rcases hmem with ⟨h1, h2, h3, h4⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hi' : i' = 1 ∨ i' = 2 ∨ i' = 3 := by omega
    have hj' : j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
    · -- (1, 1)
      have hconv : IsConverter c1_2_2 1 (1 / 8) 1 (3 / 8) :=
        isConverter_mk h22.1.hasBinaryInputs
          (le_trans (add_le_add ((Multiset.replicate_le_replicate _).mpr (by decide))
            ((Multiset.replicate_le_replicate _).mpr (by decide))) h22.1.output_le)
      refine ⟨hconv, h22.2.1, ?_, ?_⟩ <;>
        simp [converter1Init, converterWaste_eq, h22.2.2.2.2.1, h22.2.2.2.2.2]
    · -- (1, 2)
      have hconv : IsConverter c1_2_2 1 (1 / 8) 2 (3 / 8) :=
        isConverter_mk h22.1.hasBinaryInputs
          (le_trans (add_le_add ((Multiset.replicate_le_replicate _).mpr (by decide)) le_rfl)
            h22.1.output_le)
      refine ⟨hconv, h22.2.1, ?_, ?_⟩ <;>
        simp [converter1Init, converterWaste_eq, h22.2.2.2.2.1, h22.2.2.2.2.2]
    · -- (1, 3)
      have hconv : IsConverter c1_2_3 1 (1 / 8) 3 (3 / 8) :=
        isConverter_mk h23.1.hasBinaryInputs
          (le_trans (add_le_add ((Multiset.replicate_le_replicate _).mpr (by decide)) le_rfl)
            h23.1.output_le)
      refine ⟨hconv, h23.2.1, ?_, ?_⟩ <;>
        simp [converter1Init, converterWaste_eq, h23.2.2.2.2.1, h23.2.2.2.2.2]
    · -- (2, 1)
      have hconv : IsConverter c1_2_2 2 (1 / 8) 1 (3 / 8) :=
        isConverter_mk h22.1.hasBinaryInputs
          (le_trans (add_le_add le_rfl ((Multiset.replicate_le_replicate _).mpr (by decide)))
            h22.1.output_le)
      refine ⟨hconv, h22.2.1, ?_, ?_⟩ <;>
        simp [converter1Init, converterWaste_eq, h22.2.2.2.2.1, h22.2.2.2.2.2]
    · -- (2, 2)
      refine ⟨h22.1, h22.2.1, ?_, ?_⟩ <;>
        simp [converter1Init, converterWaste_eq, h22.2.2.2.2.1, h22.2.2.2.2.2]
    · -- (2, 3)
      refine ⟨h23.1, h23.2.1, ?_, ?_⟩ <;>
        simp [converter1Init, converterWaste_eq, h23.2.2.2.2.1, h23.2.2.2.2.2]
    · -- (3, 1)
      refine ⟨h31.1, h31.2.1, ?_, ?_⟩ <;>
        simp [converter1Init, converterWaste_eq, h31.2.2.2.2.1, h31.2.2.2.2.2]
    · -- (3, 2)
      have hconv : IsConverter c1_4_2 3 (1 / 8) 2 (3 / 8) :=
        isConverter_mk h42.1.hasBinaryInputs
          (le_trans (add_le_add ((Multiset.replicate_le_replicate _).mpr (by decide)) le_rfl)
            h42.1.output_le)
      refine ⟨hconv, h42.2.1, ?_, ?_⟩ <;>
        simp [converter1Init, converterWaste_eq, h42.2.2.2.2.1, h42.2.2.2.2.2]
    · -- (3, 3)
      refine ⟨h33.1, h33.2.1, ?_, ?_⟩ <;>
        simp [converter1Init, converterWaste_eq, h33.2.2.2.2.1, h33.2.2.2.2.2]
  · -- (4, 2)
    refine ⟨h42.1, h42.2.1, ?_, ?_⟩ <;>
      simp [converter1Init, converterWaste_eq, h42.2.2.2.2.1, h42.2.2.2.2.2]
  · -- (2, 5)
    refine ⟨h25.1, h25.2.1, ?_, ?_⟩ <;>
      simp [converter1Init, converterWaste_eq, h25.2.2.2.2.1, h25.2.2.2.2.2]

private def inInitJ1Bool (i j : ℕ) : Bool :=
  (1 ≤ i && i ≤ 3 && 1 ≤ j && j ≤ 3) || (i == 4 && j == 2) || (i == 2 && j == 5)

private theorem inInitJ1Bool_eq_true (i j : ℕ) :
    inInitJ1Bool i j = true ↔ (i, j) ∈ initJ1 := by
  simp [inInitJ1Bool, initJ1, Prod.ext_iff, and_assoc, or_assoc]

/-- Explicit `(i : 1/8, j : 3/8)`-converter `C¹_{i,j}` for all `i, j ≥ 1` (Section 4.3). -/
def converter1 (i j : ℕ) : MixingGraph :=
  if inInitJ1Bool i j then
    converter1Init i j
  else if i = 6 ∧ j = 1 then
    MixingGraph.couple ext1_1 (converter1Init 3 2)
  else
    let d := decomp1 i j
    extend1 (d.2.2.1 + d.2.2.2) d.1 d.2.1 d.2.2.1 (converter1Init d.1 d.2.1)

/-- Symmetric `(i : 5/8, j : 7/8)`-converter `C⁵_{i,j}` obtained by complementing `C¹_{j,i}`. -/
def converter5 (i j : ℕ) : MixingGraph :=
  (converter1 j i).complement

/-- Exact source count of `C¹_{1,3}` (Section 5, proof of Lemma 1 step (iii)). -/
theorem converter1_1_3_numSources : (converter1 1 3).numSources = 6 := by
  have h : converter1 1 3 = c1_2_3 := by rfl
  rw [h]
  exact (ofNatSteps_spec 8 [0, 0, 0, 0, 8, 8]
    [(0, 4), (0, 1), (0, 4), (1, 2), (0, 1), (0, 5), (0, 2), (1, 3)]
    (by decide) (by decide)).2.2.1

/-- Exact source count of symmetric `C⁵_{3,1}` (Section 5, proof of Lemma 1 step (iii)). -/
theorem converter5_3_1_numSources : (converter5 3 1).numSources = 6 := by
  rw [converter5, MixingGraph.numSources_complement]
  exact converter1_1_3_numSources

/-- Full specification of `(i : 1/8, j : 3/8)`-converters `C¹_{i,j}` (Section 4.3):
for all `i, j ≥ 1`, `converter1 i j` is a valid converter with interior outputs, waste `≤ 1`
except for the four pairs `(1,1), (1,3), (3,2), (6,1)` (where waste is `≤ 2`), and at most
`2 * (i + j) + 10` micro-mixers. -/
theorem converter1_spec {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    IsConverter (converter1 i j) i (1 / 8) j (3 / 8) ∧
      HasInteriorOutputs (converter1 i j) ∧
      (converterWaste (converter1 i j) i j ≤
        if (i, j) = (1, 1) ∨ (i, j) = (1, 3) ∨ (i, j) = (3, 2) ∨ (i, j) = (6, 1)
        then 2 else 1) ∧
      (converter1 i j).numMixers ≤ 2 * (i + j) + 10 := by
  unfold converter1
  by_cases hinit : inInitJ1Bool i j = true
  · simp only [hinit, ↓reduceIte]
    have hmem : (i, j) ∈ initJ1 := (inInitJ1Bool_eq_true i j).mp hinit
    rcases converter1Init_spec hmem with ⟨hconv, hint, hw, hmix⟩
    have hne61 : (i, j) ≠ (6, 1) := by
      intro h; cases h; simp [initJ1] at hmem
    refine ⟨hconv, hint, ?_, by omega⟩
    split_ifs at hw ⊢ <;> first | exact hw | omega | tauto
  · simp only [hinit, Bool.false_eq_true, ↓reduceIte]
    by_cases h61 : i = 6 ∧ j = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h61)]
      rcases h61 with ⟨rfl, rfl⟩
      have h32 : ((3, 2) : ℕ × ℕ) ∈ initJ1 := Or.inl ⟨by decide, by decide, by decide, by decide⟩
      rcases converter1Init_spec h32 with ⟨hconv0, hint0, hw0, hmix0⟩
      rcases couple_ext1_1_spec (by decide : 1 ≤ 3) (by decide : 2 ≤ 2) hconv0 hint0 with
        ⟨hconv, hint, hw, hmix⟩
      rw [show (3 + 3 : ℕ) = 6 from rfl, show (2 - 1 : ℕ) = 1 from rfl] at hw
      refine ⟨hconv, hint, ?_, by omega⟩
      have hcond : ((6, 1) = (1, 1) ∨ (6, 1) = (1, 3) ∨ (6, 1) = (3, 2) ∨ (6, 1) = (6, 1)) :=
        Or.inr (Or.inr (Or.inr rfl))
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      have h32c : ((3, 2) = (1, 1) ∨ (3, 2) = (1, 3) ∨ (3, 2) = (3, 2)) := Or.inr (Or.inr rfl)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h32c)] at hw0
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h61)]
      have hnot : (i, j) ∉ initJ1 := fun hm => hinit ((inInitJ1Bool_eq_true i j).mpr hm)
      have hne61 : (i, j) ≠ (6, 1) := fun h => h61 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      rcases decomp1_spec hi hj hnot hne61 with ⟨hmem', hne11, hne13, hne32, hi_eq, hj_eq⟩
      set i' := (decomp1 i j).1
      set j' := (decomp1 i j).2.1
      set φ := (decomp1 i j).2.2.1
      set ψ := (decomp1 i j).2.2.2
      have hbounds' : 1 ≤ i' ∧ 1 ≤ j' ∧ 3 ≤ i' + j' := by
        simp only [initJ1, Set.mem_ofPred_eq, Prod.ext_iff] at hmem'
        have h11 : ¬(i' = 1 ∧ j' = 1) := fun h => hne11 (Prod.ext h.1 h.2)
        omega
      rcases converter1Init_spec hmem' with ⟨hconv0, hint0, hw0, hmix0⟩
      have hnot_ex0 : ¬((i', j') = (1, 1) ∨ (i', j') = (1, 3) ∨ (i', j') = (3, 2)) := by
        tauto
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_ex0)] at hw0
      have hsub : φ + ψ - φ = ψ := Nat.add_sub_cancel_left φ ψ
      rcases extend1_spec (φ + ψ) i' j' φ i j (converter1Init i' j')
          (Nat.le_add_right φ ψ) hbounds'.1 hbounds'.2.1 hbounds'.2.2 hi hj
          (by rw [hsub]; exact hi_eq) (by rw [hsub]; exact hj_eq) hconv0 hint0 with
        ⟨hconv, hint, hw, hmix⟩
      have hnot_ex : ¬((i, j) = (1, 1) ∨ (i, j) = (1, 3) ∨ (i, j) = (3, 2) ∨ (i, j) = (6, 1)) := by
        rintro (h | h | h | h)
        · exact hnot (h ▸ Or.inl ⟨by decide, by decide, by decide, by decide⟩)
        · exact hnot (h ▸ Or.inl ⟨by decide, by decide, by decide, by decide⟩)
        · exact hnot (h ▸ Or.inl ⟨by decide, by decide, by decide, by decide⟩)
        · exact hne61 h
      refine ⟨hconv, hint, ?_, ?_⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_ex)]
        exact le_trans hw.le hw0
      · have hsum : 2 * (φ + ψ) ≤ i + j := by omega
        exact le_trans hmix (by omega)

/-- Full specification of symmetric `(i : 5/8, j : 7/8)`-converters `C⁵_{i,j}` (Section 4.3). -/
theorem converter5_spec {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    IsConverter (converter5 i j) i (5 / 8) j (7 / 8) ∧
      HasInteriorOutputs (converter5 i j) ∧
      (converterWaste (converter5 i j) i j ≤
        if (i, j) = (1, 1) ∨ (i, j) = (3, 1) ∨ (i, j) = (2, 3) ∨ (i, j) = (1, 6)
        then 2 else 1) ∧
      (converter5 i j).numMixers ≤ 2 * (i + j) + 10 := by
  rcases converter1_spec hj hi with ⟨hconv, hint, hw, hmix⟩
  refine ⟨?_, hasInteriorOutputs_complement hint, ?_, ?_⟩
  · have hcomp := isConverter_complement hconv
    norm_num at hcomp
    exact hcomp
  · rw [converter5, converterWaste_complement]
    have hiff : ((i, j) = (1, 1) ∨ (i, j) = (3, 1) ∨ (i, j) = (2, 3) ∨ (i, j) = (1, 6)) ↔
        ((j, i) = (1, 1) ∨ (j, i) = (1, 3) ∨ (j, i) = (3, 2) ∨ (j, i) = (6, 1)) := by
      simp [Prod.ext_iff]; tauto
    simpa only [hiff] using hw
  · rw [converter5, MixingGraph.numMixers_complement]
    omega

end Papers.arxiv_1908_09618
