module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixie Yu, Kai Zhou, P. Jeffrey Brantingham,
   Yevgeniy Vorobeychik, "Computing Equilibria in Binary Networked Public Goods Games",
   arXiv:1911.05788, https://arxiv.org/abs/1911.05788. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_05788.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Existence Counterexamples for Heterogeneous and Homogeneous BNPGs

Formalizes the two explicit counterexamples showing that pure-strategy Nash equilibria need not
exist in binary networked public goods games (`arXiv:1911.05788`):

1. **Section 3 (`main.tex:246-250`)**: a 2-player heterogeneous BNPG on `K₂` with parameters
   `0 < ε ≤ min c_A c_B` admitting no PSNE.
2. **Section 4.1 (`main.tex:640-645`)**: a 3-player homogeneous BNPG on the path `P₃` with costs
   `c₁ = 1, c₂ = 2, c₃ = 3` and shared externality `g(0) = 4.5, g(1) = 6, g(2) = 9.5, g(x) = 10`
   (`x ≥ 3`) admitting no PSNE.

## Main definitions

* `Papers.arxiv_1911_05788.twoPlayerNoPSNE`: the parameterized 2-player heterogeneous BNPG.
* `Papers.arxiv_1911_05788.threePlayerHomogeneousNoPSNE`: the 3-player homogeneous BNPG on `P₃`.

## Main results

* `Papers.arxiv_1911_05788.twoPlayerNoPSNE_not_exists_psne`: no PSNE exists in `twoPlayerNoPSNE`.
* `Papers.arxiv_1911_05788.threePlayerHomogeneousNoPSNE_isHomogeneous`: the 3-player game is
  homogeneous.
* `Papers.arxiv_1911_05788.threePlayerHomogeneousNoPSNE_not_exists_psne`: no PSNE exists in
  `threePlayerHomogeneousNoPSNE`.
-/

public section

namespace Papers.arxiv_1911_05788

open Finset

/-! ### Section 3: Two-Player Heterogeneous BNPG Without a PSNE -/

private def twoPlayerExtA (ε cA : ℝ) : ℕ → ℝ
  | 0 => ε
  | 1 => cA
  | _ + 2 => 2 * cA + ε

private def twoPlayerExtB (ε cB : ℝ) : ℕ → ℝ
  | 0 => ε
  | 1 => cB + 2 * ε
  | _ + 2 => 2 * cB + ε

private theorem twoPlayerExtA_mono {ε cA : ℝ} (hε : 0 < ε) (hA : ε ≤ cA) :
    Monotone (twoPlayerExtA ε cA) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  match m with
  | 0 => exact hA
  | 1 => simp only [twoPlayerExtA]; linarith
  | _ + 2 => exact le_rfl

private theorem twoPlayerExtB_mono {ε cB : ℝ} (hε : 0 < ε) (hB : ε ≤ cB) :
    Monotone (twoPlayerExtB ε cB) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  match m with
  | 0 => simp only [twoPlayerExtB]; linarith
  | 1 => simp only [twoPlayerExtB]; linarith
  | _ + 2 => exact le_rfl

/-- Parameterized 2-player heterogeneous BNPG on `K₂` (`main.tex:246-250`) with
`g_A(0) = ε`, `g_A(1) = cA`, `g_A(2) = 2*cA + ε` and `g_B(0) = ε`, `g_B(1) = cB + 2*ε`,
`g_B(2) = 2*cB + ε`. -/
def twoPlayerNoPSNE (ε cA cB : ℝ) (hε : 0 < ε) (hA : ε ≤ cA) (hB : ε ≤ cB) : BNPG (Fin 2) where
  graph := ⊤
  externality i := if i = 0 then twoPlayerExtA ε cA else twoPlayerExtB ε cB
  externality_mono i := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact twoPlayerExtA_mono hε hA
    · simp only [hi, ↓reduceIte]; exact twoPlayerExtB_mono hε hB
  cost i := if i = 0 then cA else cB

/-- Decidable adjacency for `twoPlayerNoPSNE`. -/
instance instDecidableRelTwoPlayerNoPSNE (ε cA cB : ℝ) (hε : 0 < ε) (hA : ε ≤ cA) (hB : ε ≤ cB) :
    DecidableRel (twoPlayerNoPSNE ε cA cB hε hA hB).graph.Adj :=
  fun i j ↦ decidable_of_iff (i ≠ j) (by simp [twoPlayerNoPSNE])

private theorem twoPlayerNoPSNE_investingNeighbors_zero (ε cA cB : ℝ) (hε : 0 < ε)
    (hA : ε ≤ cA) (hB : ε ≤ cB) (x : Fin 2 → Bool) :
    (twoPlayerNoPSNE ε cA cB hε hA hB).investingNeighbors x 0 = (x 1).toNat := by
  rw [BNPG.investingNeighbors_eq_sum]
  have hN : (twoPlayerNoPSNE ε cA cB hε hA hB).graph.neighborFinset 0 = {1} := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    fin_cases j <;> simp [twoPlayerNoPSNE]
  rw [hN, Finset.sum_singleton]

private theorem twoPlayerNoPSNE_investingNeighbors_one (ε cA cB : ℝ) (hε : 0 < ε)
    (hA : ε ≤ cA) (hB : ε ≤ cB) (x : Fin 2 → Bool) :
    (twoPlayerNoPSNE ε cA cB hε hA hB).investingNeighbors x 1 = (x 0).toNat := by
  rw [BNPG.investingNeighbors_eq_sum]
  have hN : (twoPlayerNoPSNE ε cA cB hε hA hB).graph.neighborFinset 1 = {0} := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    fin_cases j <;> simp [twoPlayerNoPSNE]
  rw [hN, Finset.sum_singleton]

/-- The 2-player heterogeneous BNPG of Section 3 (`main.tex:246-250`) has no PSNE whenever
`0 < ε ≤ cA` and `ε ≤ cB`. -/
theorem twoPlayerNoPSNE_not_exists_psne {ε cA cB : ℝ} (hε : 0 < ε) (hA : ε ≤ cA) (hB : ε ≤ cB) :
    ¬ ∃ x : Fin 2 → Bool, (twoPlayerNoPSNE ε cA cB hε hA hB).IsPSNE x := by
  rintro ⟨x, hx⟩
  rw [BNPG.isPSNE_iff_delta] at hx
  have h0 := hx 0
  have h1 := hx 1
  rw [twoPlayerNoPSNE_investingNeighbors_zero] at h0
  rw [twoPlayerNoPSNE_investingNeighbors_one] at h1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases hx0 : x 0 <;> cases hx1 : x 1
  · have := h1.2 hx1
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx0, Bool.toNat_false, twoPlayerNoPSNE, h10, ↓reduceIte, twoPlayerExtB] at this
    linarith
  · have := h0.2 hx0
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx1, Bool.toNat_true, twoPlayerNoPSNE, ↓reduceIte, twoPlayerExtA] at this
    linarith
  · have := h0.1 hx0
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx1, Bool.toNat_false, twoPlayerNoPSNE, ↓reduceIte, twoPlayerExtA] at this
    linarith
  · have := h1.1 hx1
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx0, Bool.toNat_true, twoPlayerNoPSNE, h10, ↓reduceIte, twoPlayerExtB] at this
    linarith

/-- Existence of a 2-player heterogeneous BNPG admitting no PSNE. -/
theorem exists_heterogeneous_no_psne :
    ∃ G : BNPG (Fin 2), ∀ [DecidableRel G.graph.Adj], ¬ ∃ x, G.IsPSNE x := by
  refine ⟨twoPlayerNoPSNE 1 2 2 (by norm_num) (by norm_num) (by norm_num), ?_⟩
  intro inst
  have hinst : inst = instDecidableRelTwoPlayerNoPSNE 1 2 2
      (by norm_num) (by norm_num) (by norm_num) := Subsingleton.elim _ _
  rw [hinst]
  exact twoPlayerNoPSNE_not_exists_psne (ε := 1) (cA := 2) (cB := 2)
    (by norm_num) (by norm_num) (by norm_num)

/-! ### Section 4.1: Three-Player Homogeneous BNPG Without a PSNE -/

private noncomputable def threePlayerExt : ℕ → ℝ
  | 0 => (9 : ℝ) / 2
  | 1 => 6
  | 2 => (19 : ℝ) / 2
  | _ + 3 => 10

private theorem threePlayerExt_mono : Monotone threePlayerExt := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  match m with
  | 0 => simp only [threePlayerExt]; norm_num
  | 1 => simp only [threePlayerExt]; norm_num
  | 2 => simp only [threePlayerExt]; norm_num
  | _ + 3 => exact le_rfl

/-- The 3-player homogeneous BNPG on the path `P₃` (`main.tex:640-645`) with costs
`c₁ = 1, c₂ = 2, c₃ = 3` and shared externality `g(0) = 4.5, g(1) = 6, g(2) = 9.5, g(x) = 10`
for `x ≥ 3`. -/
noncomputable def threePlayerHomogeneousNoPSNE : BNPG (Fin 3) where
  graph := SimpleGraph.pathGraph 3
  externality _ := threePlayerExt
  externality_mono _ := threePlayerExt_mono
  cost i := (i.val + 1 : ℝ)

/-- Decidable adjacency for `threePlayerHomogeneousNoPSNE`. -/
instance instDecidableRelThreePlayerHomogeneousNoPSNE :
    DecidableRel threePlayerHomogeneousNoPSNE.graph.Adj :=
  fun i j ↦ decidable_of_iff (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (by simp [threePlayerHomogeneousNoPSNE, SimpleGraph.pathGraph_adj])

/-- `threePlayerHomogeneousNoPSNE` is a homogeneous BNPG. -/
theorem threePlayerHomogeneousNoPSNE_isHomogeneous :
    threePlayerHomogeneousNoPSNE.IsHomogeneous := by
  rw [BNPG.isHomogeneous_iff]
  intro _ _
  rfl

private theorem path3_neighbors_0 :
    (SimpleGraph.pathGraph 3).neighborFinset 0 = {1} := by
  ext j
  fin_cases j <;> simp [SimpleGraph.pathGraph_adj]

private theorem path3_neighbors_1 :
    (SimpleGraph.pathGraph 3).neighborFinset 1 = {0, 2} := by
  ext j
  fin_cases j <;> simp [SimpleGraph.pathGraph_adj]

private theorem path3_neighbors_2 :
    (SimpleGraph.pathGraph 3).neighborFinset 2 = {1} := by
  ext j
  fin_cases j <;> simp [SimpleGraph.pathGraph_adj]

/-- The 3-player homogeneous BNPG of Section 4.1 (`main.tex:640-645`) has no PSNE. -/
theorem threePlayerHomogeneousNoPSNE_not_exists_psne :
    ¬ ∃ x : Fin 3 → Bool, threePlayerHomogeneousNoPSNE.IsPSNE x := by
  rintro ⟨x, hx⟩
  rw [BNPG.isPSNE_iff_delta] at hx
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have hn0 : threePlayerHomogeneousNoPSNE.investingNeighbors x 0 = (x 1).toNat := by
    rw [BNPG.investingNeighbors_eq_sum]
    change ∑ j ∈ (SimpleGraph.pathGraph 3).neighborFinset 0, (x j).toNat = _
    rw [path3_neighbors_0, Finset.sum_singleton]
  have hn1 : threePlayerHomogeneousNoPSNE.investingNeighbors x 1 = (x 0).toNat + (x 2).toNat := by
    rw [BNPG.investingNeighbors_eq_sum]
    change ∑ j ∈ (SimpleGraph.pathGraph 3).neighborFinset 1, (x j).toNat = _
    rw [path3_neighbors_1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
  have hn2 : threePlayerHomogeneousNoPSNE.investingNeighbors x 2 = (x 1).toNat := by
    rw [BNPG.investingNeighbors_eq_sum]
    change ∑ j ∈ (SimpleGraph.pathGraph 3).neighborFinset 2, (x j).toNat = _
    rw [path3_neighbors_2, Finset.sum_singleton]
  rw [hn0] at h0
  rw [hn1] at h1
  rw [hn2] at h2
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2
  · have := h0.2 hx0
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx1, Bool.toNat_false, threePlayerHomogeneousNoPSNE, threePlayerExt] at this
    norm_num at this
  · have := h0.2 hx0
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx1, Bool.toNat_false, threePlayerHomogeneousNoPSNE, threePlayerExt] at this
    norm_num at this
  · have := h0.2 hx0
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx1, Bool.toNat_true, threePlayerHomogeneousNoPSNE, threePlayerExt] at this
    norm_num at this
  · have := h0.2 hx0
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx1, Bool.toNat_true, threePlayerHomogeneousNoPSNE, threePlayerExt] at this
    norm_num at this
  · have := h1.2 hx1
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx0, hx2, Bool.toNat_true, Bool.toNat_false,
      threePlayerHomogeneousNoPSNE, threePlayerExt] at this
    norm_num at this
  · have := h2.1 hx2
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx1, Bool.toNat_false, threePlayerHomogeneousNoPSNE, threePlayerExt] at this
    norm_num at this
  · have := h2.2 hx2
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx1, Bool.toNat_true, threePlayerHomogeneousNoPSNE, threePlayerExt] at this
    norm_num at this
  · have := h1.1 hx1
    rw [BNPG.deltaExternality_eq] at this
    simp only [hx0, hx2, Bool.toNat_true, threePlayerHomogeneousNoPSNE, threePlayerExt] at this
    norm_num at this

end Papers.arxiv_1911_05788
