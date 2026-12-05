module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Amplification with One NP
   Oracle Query", lipics-icalp-2019-96, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.96.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_96.Defs
public import Papers.lipics_icalp_2019_96.SeparationTools

/-!
# Two-Sided Decision-Tree Separation for Even `q, k` (Lemmas 4–5, Theorem 1(iii))

This module formalizes the `k`-rung ladder function `ladderFn`, **Lemma 4**, **Lemma 5**, and
the decision-tree separation **Theorem 1(iii)** of Watson (ICALP 2019, Section 3.2.1).

## Main definitions

* `Papers.«lipics-icalp-2019-96».ladderFn`, `ladderWtX`, `ladderWtY`.

## Main results

* `Papers.«lipics-icalp-2019-96».lemma4_ladder_ub`:
  `bppNPdtCost 1 (1 / (k - 1)) (ladderFn k N) ≤ k / 2`.
* `Papers.«lipics-icalp-2019-96».lemma5_ladder_lb`:
  `δ * N ≤ 12 * k * (q + 2) * T.cost`.
* `Papers.«lipics-icalp-2019-96».theorem1_iii_dt`:
  `BPPNPdt 1 (fun _ => 1 / (k - 1)) ⊈ BPPNPdtAbove q (q / k)`.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Logic.PL
open scoped BigOperators

public section

/-! ### The `k`-Rung Ladder Function -/

/-- Hamming weight of the even-indexed half (`x`-coordinates) of `α : Fin N → Bool`. -/
def ladderWtX {N : ℕ} (α : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin N => j.val % 2 = 0 ∧ α j = true).card

/-- Characterization of `ladderWtX`. -/
theorem ladderWtX_eq {N : ℕ} (α : Fin N → Bool) :
    ladderWtX α = (Finset.univ.filter fun j : Fin N => j.val % 2 = 0 ∧ α j = true).card := by rfl

/-- Hamming weight of the odd-indexed half (`y`-coordinates) of `α : Fin N → Bool`. -/
def ladderWtY {N : ℕ} (α : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin N => j.val % 2 = 1 ∧ α j = true).card

/-- Characterization of `ladderWtY`. -/
theorem ladderWtY_eq {N : ℕ} (α : Fin N → Bool) :
    ladderWtY α = (Finset.univ.filter fun j : Fin N => j.val % 2 = 1 ∧ α j = true).card := by rfl

/-- The `k`-rung ladder partial Boolean function on `Fin N` (Section 3.2.1):
`f(x, y) = 1` if `wt(x) = wt(y) + 1 ≤ k / 2`, and `f(x, y) = 0` if `wt(x) = wt(y) ≤ k / 2 - 1`. -/
def ladderFn (k N : ℕ) : PartialBoolFn (Fin N) where
  dom := {α | (ladderWtX α = ladderWtY α + 1 ∧ ladderWtX α ≤ k / 2) ∨
    (ladderWtX α = ladderWtY α ∧ ladderWtX α ≤ k / 2 - 1)}
  val α := decide (ladderWtX α = ladderWtY α + 1)

/-- Domain membership characterization for `ladderFn`. -/
theorem mem_ladderFn_dom_iff {k N : ℕ} {α : Fin N → Bool} :
    α ∈ (ladderFn k N).dom ↔
      (ladderWtX α = ladderWtY α + 1 ∧ ladderWtX α ≤ k / 2) ∨
      (ladderWtX α = ladderWtY α ∧ ladderWtX α ≤ k / 2 - 1) := by rfl

/-- Value characterization for `ladderFn`. -/
theorem ladderFn_val_eq (k N : ℕ) (α : Fin N → Bool) :
    (ladderFn k N).val α = decide (ladderWtX α = ladderWtY α + 1) := by rfl

/-- The all-`false` assignment is always in `(ladderFn k N).dom` for `k ≥ 2`. -/
theorem allFalse_mem_ladderFn_dom {k : ℕ} (_hk : 2 ≤ k) (N : ℕ) :
    (fun _ : Fin N => false) ∈ (ladderFn k N).dom := by
  right
  simp only [ladderWtX, ladderWtY, Bool.false_eq_true, and_false, Finset.filter_false,
    Finset.card_empty]
  exact ⟨trivial, Nat.zero_le _⟩

/-! ### Lemma 4: Decision-Tree Upper Bound -/

/-- **Lemma 4** (Watson, ICALP 2019): for even `k ≥ 2` and every `N : ℕ`,
`BPP_{1/(k-1)}^{NP[1]dt}(ladderFn k N) ≤ k / 2`. -/
theorem lemma4_ladder_ub {k N : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    bppNPdtCost 1 (1 / ((k : ℝ) - 1)) (ladderFn k N) ≤ (k / 2 : ℕ) := by
  obtain ⟨h, rfl⟩ := heven
  have hh : 1 ≤ h := by omega
  let SX : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val % 2 = 0
  let SY : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val % 2 = 1
  let T : RandNPOracleDTree (Fin N) 1 Bool :=
    { size := 2 * h - 1
      size_pos := by omega
      tree := fun s => .leaf
        ⟨fun _ => if s.val < h then thresholdDNF SX (s.val + 1)
          else thresholdDNF SY (s.val - h + 1),
         fun ans => if s.val < h then ans 0 else !ans 0⟩ }
  have hcost : T.cost ≤ h := by
    have hh0 : T.height ≤ 0 := by
      rw [RandNPOracleDTree.height_le_iff]; intro s; rfl
    have hw : T.maxWidth ≤ h := by
      rw [RandNPOracleDTree.maxWidth_le_iff]; intro s
      simp only [T, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff]
      intro _
      split_ifs with hs
      · exact (dnfWidth_thresholdDNF_le SX _).trans (by omega)
      · exact (dnfWidth_thresholdDNF_le SY _).trans (by omega)
    rw [RandNPOracleDTree.cost_eq]; omega
  have hcomp : T.ComputesBPP (1 / (((h + h : ℕ) : ℝ) - 1)) (ladderFn (h + h) N) := by
    intro α hα
    have hSX : (SX.filter fun j => α j = true).card = ladderWtX α := by
      simp [SX, ladderWtX, Finset.filter_filter]
    have hSY : (SY.filter fun j => α j = true).card = ladderWtY α := by
      simp [SY, ladderWtY, Finset.filter_filter]
    have heval : ∀ s : Fin (2 * h - 1),
        npOracleDTreeEval (T.tree s) α =
          if s.val < h then decide (s.val + 1 ≤ ladderWtX α)
          else !(decide (s.val - h + 1 ≤ ladderWtY α)) := by
      intro s
      simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq]
      split_ifs with hs
      · rw [Bool.eq_iff_iff, eval_thresholdDNF_iff, hSX, decide_eq_true_eq]
      · rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff,
          Bool.eq_false_iff, not_iff_not, eval_thresholdDNF_iff, hSY, decide_eq_true_eq]
    have h2h : (h + h) / 2 = h := by omega
    have hcard_ge : h ≤ (Finset.univ.filter fun s : Fin T.size =>
        npOracleDTreeEval (T.tree s) α = (ladderFn (h + h) N).val α).card := by
      rcases hα with ⟨hxy, hxle⟩ | ⟨hxy, hxle⟩
      · rw [h2h] at hxle
        have hval : (ladderFn (h + h) N).val α = true := by simp [ladderFn, hxy]
        have hset : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
            npOracleDTreeEval (T.tree s) α = true) =
            (Finset.univ.filter fun s : Fin (2 * h - 1) => s.val < ladderWtX α) ∪
            (Finset.univ.filter fun s : Fin (2 * h - 1) =>
              h ≤ s.val ∧ ladderWtY α < s.val - h + 1) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, heval s]
          split_ifs with hs
          · simp only [decide_eq_true_eq]
            omega
          · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            omega
        have hdisj : Disjoint
            (Finset.univ.filter fun s : Fin (2 * h - 1) => s.val < ladderWtX α)
            (Finset.univ.filter fun s : Fin (2 * h - 1) =>
              h ≤ s.val ∧ ladderWtY α < s.val - h + 1) := by
          rw [Finset.disjoint_left]; intro s hs1 hs2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
          omega
        have hc1 : (Finset.univ.filter fun s : Fin (2 * h - 1) => s.val < ladderWtX α).card =
            ladderWtX α := by
          have hbij : (Finset.univ.filter fun s : Fin (2 * h - 1) => s.val < ladderWtX α).card =
              (Finset.range (ladderWtX α)).card := by
            refine Finset.card_bij (fun s _ => s.val) (fun s hs => by simp_all)
              (fun _ _ _ _ he => Fin.ext he) (fun m hm => ?_)
            simp only [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
          rw [hbij, Finset.card_range]
        have hc2 : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
            h ≤ s.val ∧ ladderWtY α < s.val - h + 1).card = h - ladderWtX α := by
          have hbij : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
              h ≤ s.val ∧ ladderWtY α < s.val - h + 1).card =
              (Finset.range (h - ladderWtX α)).card := by
            refine Finset.card_bij (fun s _ => s.val - h - ladderWtY α) (fun s hs => ?_)
              (fun s₁ hs₁ s₂ hs₂ he => ?_) (fun m hm => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
              omega
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
              exact Fin.ext (by omega)
            · simp only [Finset.mem_range] at hm
              refine ⟨⟨h + ladderWtY α + m, by omega⟩, ?_, by dsimp only; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hbij, Finset.card_range]
        rw [hval]
        change h ≤ (Finset.univ.filter fun s : Fin (2 * h - 1) =>
          npOracleDTreeEval (T.tree s) α = true).card
        rw [hset, Finset.card_union_of_disjoint hdisj, hc1, hc2]
        omega
      · rw [h2h] at hxle
        have hval : (ladderFn (h + h) N).val α = false := by
          simp only [ladderFn, decide_eq_false_iff_not]; omega
        have hset : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
            npOracleDTreeEval (T.tree s) α = false) =
            (Finset.univ.filter fun s : Fin (2 * h - 1) =>
              ladderWtX α ≤ s.val ∧ s.val < h) ∪
            (Finset.univ.filter fun s : Fin (2 * h - 1) =>
              h ≤ s.val ∧ s.val - h + 1 ≤ ladderWtY α) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, heval s]
          split_ifs with hs
          · simp only [decide_eq_false_iff_not]; omega
          · simp only [Bool.not_eq_false', decide_eq_true_eq]; omega
        have hdisj : Disjoint
            (Finset.univ.filter fun s : Fin (2 * h - 1) => ladderWtX α ≤ s.val ∧ s.val < h)
            (Finset.univ.filter fun s : Fin (2 * h - 1) =>
              h ≤ s.val ∧ s.val - h + 1 ≤ ladderWtY α) := by
          rw [Finset.disjoint_left]; intro s hs1 hs2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
          omega
        have hc1 : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
            ladderWtX α ≤ s.val ∧ s.val < h).card = h - ladderWtX α := by
          have hbij : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
              ladderWtX α ≤ s.val ∧ s.val < h).card =
              (Finset.range (h - ladderWtX α)).card := by
            refine Finset.card_bij (fun s _ => s.val - ladderWtX α) (fun s hs => ?_)
              (fun s₁ hs₁ s₂ hs₂ he => ?_) (fun m hm => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
              omega
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
              exact Fin.ext (by omega)
            · simp only [Finset.mem_range] at hm
              refine ⟨⟨ladderWtX α + m, by omega⟩, ?_, by dsimp only; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hbij, Finset.card_range]
        have hc2 : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
            h ≤ s.val ∧ s.val - h + 1 ≤ ladderWtY α).card = ladderWtY α := by
          have hbij : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
              h ≤ s.val ∧ s.val - h + 1 ≤ ladderWtY α).card =
              (Finset.range (ladderWtY α)).card := by
            refine Finset.card_bij (fun s _ => s.val - h) (fun s hs => ?_)
              (fun s₁ hs₁ s₂ hs₂ he => ?_) (fun m hm => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
              omega
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
              exact Fin.ext (by omega)
            · simp only [Finset.mem_range] at hm
              refine ⟨⟨h + m, by omega⟩, ?_, by dsimp only; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hbij, Finset.card_range]
        rw [hval]
        change h ≤ (Finset.univ.filter fun s : Fin (2 * h - 1) =>
          npOracleDTreeEval (T.tree s) α = false).card
        rw [hset, Finset.card_union_of_disjoint hdisj, hc1, hc2]
        omega
    have hsz : (T.size : ℝ) = ((h + h : ℕ) : ℝ) - 1 := by
      dsimp only [T]
      have : (2 * h - 1 : ℕ) + 1 = h + h := by omega
      have hcast : ((2 * h - 1 : ℕ) : ℝ) + 1 = ((h + h : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hne : ((h + h : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ ((h + h : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ h + h)
      linarith
    have hlhs : ((1 : ℝ) / 2 + 1 / 2 * (1 / (((h + h : ℕ) : ℝ) - 1))) * (T.size : ℝ) =
        (h : ℝ) := by
      rw [hsz]
      have hhh : ((h + h : ℕ) : ℝ) = 2 * (h : ℝ) := by push_cast; ring
      rw [hhh] at hne ⊢
      field_simp [hne]
      ring
    rw [hlhs]
    exact_mod_cast hcard_ge
  have h2h : (h + h) / 2 = h := by omega
  rw [h2h]
  exact (bppNPdtCost_le T hcomp).trans (Nat.cast_le.mpr hcost)

/-! ### Lemma 5: Decision-Tree Lower Bound -/

/-- **Lemma 5** (Watson, ICALP 2019): for even `1 ≤ q < k`, `δ > 0`, and `N ≥ 4 * (k + 1)^2`,
every `BPP_{q/k + δ}^{NP||[q]dt}` decision tree computing `ladderFn k N` has cost at least
`δ * N / (12 * k * (q + 2))`. -/
theorem lemma5_ladder_lb {q k N : ℕ} {δ : ℝ}
    (hq1 : 1 ≤ q) (hqk : q < k) (hq_even : Even q) (hk_even : Even k) (hδ : 0 < δ)
    (hN : 4 * k * k ≤ N) (T : RandNPOracleDTree (Fin N) q Bool)
    (hT : T.ComputesBPP ((q : ℝ) / (k : ℝ) + δ) (ladderFn k N)) :
    δ * (N : ℝ) ≤ 12 * (k : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) := by
  classical
  have hk2 : 2 ≤ k := by omega
  let m : ℕ := N / 2
  have hm_ge : 2 * k * k ≤ m := by
    have : 4 * k * k = 2 * (2 * k * k) := by ring
    omega
  have hm_pos : 0 < m := by nlinarith
  let embX : Fin m → Fin N := fun p => ⟨2 * p.val, by omega⟩
  let embY : Fin m → Fin N := fun p => ⟨2 * p.val + 1, by omega⟩
  have hembX_inj : Function.Injective embX := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [embX] at this; omega)
  have hembY_inj : Function.Injective embY := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [embY] at this; omega)
  let embAt (t : ℕ) : Fin m → Fin N := if t % 2 = 0 then embX else embY
  have hembAt_inj : ∀ t, Function.Injective (embAt t) := fun t => by
    dsimp only [embAt]; split_ifs
    · exact hembX_inj
    · exact hembY_inj
  let rungInput (π : Fin (k - 1) → Fin m) (r : Fin k) : Fin N → Bool :=
    fun j => decide (∃ t : Fin (k - 1), t.val < r.val ∧ embAt t.val (π t) = j)
  have hrung_dom_val : ∀ (π : Fin (k - 1) → Fin m), Function.Injective π → ∀ r : Fin k,
      rungInput π r ∈ (ladderFn k N).dom ∧
        (ladderFn k N).val (rungInput π r) = decide (r.val % 2 = 1) := by
    intro π hπ r
    have hX : ladderWtX (rungInput π r) = (r.val + 1) / 2 := by
      have hbij : (Finset.univ.filter fun j : Fin N =>
            j.val % 2 = 0 ∧ rungInput π r j = true).card =
          (Finset.univ.filter fun t : Fin (k - 1) => t.val < r.val ∧ t.val % 2 = 0).card := by
        refine Finset.card_bij (fun j hj => ?_) (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ h => ?_)
          (fun t ht => ?_)
        · have hmem := (Finset.mem_filter.mp hj).2.2
          simp only [rungInput, decide_eq_true_eq] at hmem
          exact Classical.choose hmem
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hmem : ∃ t : Fin (k - 1), t.val < r.val ∧ embAt t.val (π t) = j :=
            of_decide_eq_true hj.2
          have hspec := Classical.choose_spec hmem
          refine ⟨hspec.1, ?_⟩
          by_contra hodd
          have hmod : (Classical.choose hmem).val % 2 = 1 := by omega
          have hjval := congrArg Fin.val hspec.2
          simp only [embAt, hodd, ↓reduceIte, embY] at hjval
          omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have h1 := Classical.choose_spec (of_decide_eq_true hj₁.2)
          have h2 := Classical.choose_spec (of_decide_eq_true hj₂.2)
          rw [← h1.2, ← h2.2, h]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨embX (π t), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, embX, rungInput,
              decide_eq_true_eq]
            exact ⟨by omega, ⟨t, ht.1, by simp [embAt, ht.2, embX]⟩⟩
          · have hmem : ∃ u : Fin (k - 1), u.val < r.val ∧ embAt u.val (π u) = embX (π t) :=
              ⟨t, ht.1, by simp [embAt, ht.2]⟩
            have hspec := Classical.choose_spec hmem
            have hu_even : (Classical.choose hmem).val % 2 = 0 := by
              by_contra hodd
              have hv := congrArg Fin.val hspec.2
              simp only [embAt, hodd, ↓reduceIte, embY, embX] at hv
              omega
            have heqX : embX (π (Classical.choose hmem)) = embX (π t) := by
              simpa [embAt, hu_even] using hspec.2
            exact hπ (hembX_inj heqX)
      rw [ladderWtX, hbij]
      have hcnt : (Finset.univ.filter fun t : Fin (k - 1) => t.val < r.val ∧ t.val % 2 = 0).card =
          (Finset.range ((r.val + 1) / 2)).card := by
        refine Finset.card_bij (fun t _ => t.val / 2) (fun t ht => ?_)
          (fun t₁ ht₁ t₂ ht₂ h => ?_) (fun u hu => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ht ⊢; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          exact Fin.ext (by omega)
        · simp only [Finset.mem_range] at hu
          refine ⟨⟨2 * u, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hcnt, Finset.card_range]
    have hY : ladderWtY (rungInput π r) = r.val / 2 := by
      have hbij : (Finset.univ.filter fun j : Fin N =>
            j.val % 2 = 1 ∧ rungInput π r j = true).card =
          (Finset.univ.filter fun t : Fin (k - 1) => t.val < r.val ∧ t.val % 2 = 1).card := by
        refine Finset.card_bij (fun j hj => ?_) (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ h => ?_)
          (fun t ht => ?_)
        · have hmem := (Finset.mem_filter.mp hj).2.2
          simp only [rungInput, decide_eq_true_eq] at hmem
          exact Classical.choose hmem
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hmem : ∃ t : Fin (k - 1), t.val < r.val ∧ embAt t.val (π t) = j :=
            of_decide_eq_true hj.2
          have hspec := Classical.choose_spec hmem
          refine ⟨hspec.1, ?_⟩
          by_contra hnot
          have hev : (Classical.choose hmem).val % 2 = 0 := by omega
          have hjval := congrArg Fin.val hspec.2
          simp only [embAt, hev, ↓reduceIte, embX] at hjval
          omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have h1 := Classical.choose_spec (of_decide_eq_true hj₁.2)
          have h2 := Classical.choose_spec (of_decide_eq_true hj₂.2)
          rw [← h1.2, ← h2.2, h]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨embY (π t), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, embY, rungInput,
              decide_eq_true_eq]
            exact ⟨by omega, ⟨t, ht.1, by simp [embAt, ht.2, embY]⟩⟩
          · have hmem : ∃ u : Fin (k - 1), u.val < r.val ∧ embAt u.val (π u) = embY (π t) :=
              ⟨t, ht.1, by simp [embAt, ht.2]⟩
            have hspec := Classical.choose_spec hmem
            have hu_odd : ¬ ((Classical.choose hmem).val % 2 = 0) := by
              intro hev
              have hv := congrArg Fin.val hspec.2
              simp only [embAt, hev, ↓reduceIte, embX, embY] at hv
              omega
            have heqY : embY (π (Classical.choose hmem)) = embY (π t) := by
              simpa [embAt, hu_odd] using hspec.2
            exact hπ (hembY_inj heqY)
      rw [ladderWtY, hbij]
      have hcnt : (Finset.univ.filter fun t : Fin (k - 1) => t.val < r.val ∧ t.val % 2 = 1).card =
          (Finset.range (r.val / 2)).card := by
        refine Finset.card_bij (fun t _ => t.val / 2) (fun t ht => ?_)
          (fun t₁ ht₁ t₂ ht₂ h => ?_) (fun u hu => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ht ⊢; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          exact Fin.ext (by omega)
        · simp only [Finset.mem_range] at hu
          refine ⟨⟨2 * u + 1, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hcnt, Finset.card_range]
    obtain ⟨hk_half, rfl⟩ := hk_even
    have hrlt := r.isLt
    constructor
    · by_cases hodd : r.val % 2 = 1
      · left; rw [hX, hY]; omega
      · right; rw [hX, hY]; omega
    · simp only [ladderFn, hX, hY]
      rw [decide_eq_decide]; omega
  let Inj : Finset (Fin (k - 1) → Fin m) :=
    Finset.univ.filter fun π : Fin (k - 1) → Fin m => Function.Injective π
  let good (t : NPOracleDTree (Fin N) q Bool) (π : Fin (k - 1) → Fin m) : Prop :=
    (∀ u : Fin (k - 1), embAt u.val (π u) ∉ allZeroPath t) ∧
    (∀ (r : Fin (k - 1)) (i : Fin q),
      ((allZeroLeaf t).dnfs i).eval (rungInput π ⟨r.val, by omega⟩) = true →
        ((allZeroLeaf t).dnfs i).eval (rungInput π ⟨r.val + 1, by omega⟩) = true)
  have hbad_le : ∀ s : Fin T.size,
      (Inj.filter fun π => ¬ good (T.tree s) π).card ≤
        (k - 1) * (q + 2) * T.cost * m ^ (k - 2) := by
    intro s
    let t := T.tree s
    let SX : Finset (Fin m) := Finset.univ.filter fun p => embX p ∈ allZeroPath t
    let SY : Finset (Fin m) := Finset.univ.filter fun p => embY p ∈ allZeroPath t
    have hSX_card : SX.card ≤ T.cost := by
      calc SX.card = (SX.image embX).card := (Finset.card_image_of_injective _ hembX_inj).symm
        _ ≤ (allZeroPath t).card := Finset.card_le_card fun j hj => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj; exact (Finset.mem_filter.mp hp).2
        _ ≤ t.depth := card_allZeroPath_le t
        _ ≤ T.cost := (Nat.le_add_right _ _).trans (T.tree_cost_le s)
    have hSY_card : SY.card ≤ T.cost := by
      calc SY.card = (SY.image embY).card := (Finset.card_image_of_injective _ hembY_inj).symm
        _ ≤ (allZeroPath t).card := Finset.card_le_card fun j hj => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj; exact (Finset.mem_filter.mp hp).2
        _ ≤ t.depth := card_allZeroPath_le t
        _ ≤ T.cost := (Nat.le_add_right _ _).trans (T.tree_cost_le s)
    have hsub : (Inj.filter fun π => ¬ good t π) ⊆
        (Finset.univ.filter fun π : Fin (k - 1) → Fin m => ∃ u, π u ∈ SX) ∪
        (Finset.univ.filter fun π : Fin (k - 1) → Fin m => ∃ u, π u ∈ SY) ∪
        ((Finset.univ : Finset (Fin (k - 1) × Fin q)).biUnion fun ri =>
          Finset.univ.filter fun π : Fin (k - 1) → Fin m =>
            Function.Injective π ∧
              ((allZeroLeaf t).dnfs ri.2).eval (rungInput π ⟨ri.1.val, by omega⟩) = true ∧
              ((allZeroLeaf t).dnfs ri.2).eval (rungInput π ⟨ri.1.val + 1, by omega⟩) = false) := by
      intro π hπ
      simp only [Inj, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      obtain ⟨hπinj, hngood⟩ := hπ
      simp only [good, not_and_or, not_forall, not_not, exists_prop] at hngood
      rcases hngood with ⟨u, hu⟩ | ⟨r, i, h0, h1⟩
      · apply Finset.mem_union_left
        dsimp only [embAt] at hu
        split_ifs at hu with hev
        · exact Finset.mem_union_left _ (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SX]; exact ⟨u, hu⟩)
        · exact Finset.mem_union_right _ (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SY]; exact ⟨u, hu⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨(r, i), Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hπinj, h0, Bool.eq_false_iff.mpr h1⟩
    have hhitX := card_hits_finset_le (k - 1) m SX
    have hhitY := card_hits_finset_le (k - 1) m SY
    have hmono_b : ∀ ri : Fin (k - 1) × Fin q,
        (Finset.univ.filter fun π : Fin (k - 1) → Fin m =>
          Function.Injective π ∧
            ((allZeroLeaf t).dnfs ri.2).eval (rungInput π ⟨ri.1.val, by omega⟩) = true ∧
            ((allZeroLeaf t).dnfs ri.2).eval (rungInput π ⟨ri.1.val + 1, by omega⟩) = false).card ≤
          T.cost * m ^ (k - 2) := by
      intro ⟨r, i⟩
      have hle := card_monotone_fail_le (k - 1) m r (embAt r.val) (hembAt_inj r.val)
        (fun π => rungInput π ⟨r.val, by omega⟩)
        (fun π => rungInput π ⟨r.val + 1, by omega⟩)
        (fun π₁ π₂ heq => by
          funext j
          simp only [rungInput]
          rw [decide_eq_decide]
          refine exists_congr fun u => and_congr_right fun hur => ?_
          have hne : u ≠ r := fun h => by subst h; omega
          rw [heq u hne])
        (fun π _ j hj => by
          simp only [rungInput]
          rw [decide_eq_decide]
          constructor
          · rintro ⟨u, hu, heq⟩; exact ⟨u, by omega, heq⟩
          · rintro ⟨u, hu, heq⟩
            by_cases hur : u.val = r.val
            · have hueq : u = r := Fin.ext hur
              subst hueq; exact absurd heq.symm hj
            · exact ⟨u, by omega, heq⟩)
        ((allZeroLeaf t).dnfs i)
      have hw : dnfWidth ((allZeroLeaf t).dnfs i) ≤ T.cost :=
        ((allZeroLeaf t).dnfWidth_le_maxWidth i).trans
          ((allZeroLeaf_maxWidth_le t).trans
            ((Nat.le_add_left _ _).trans (T.tree_cost_le s)))
      have hksub : k - 1 - 1 = k - 2 := by omega
      rw [hksub] at hle
      exact hle.trans (Nat.mul_le_mul_right _ hw)
    have hcard_u := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le))
    have hsum_m : (∑ ri : Fin (k - 1) × Fin q,
        (Finset.univ.filter fun π : Fin (k - 1) → Fin m =>
          Function.Injective π ∧
            ((allZeroLeaf t).dnfs ri.2).eval (rungInput π ⟨ri.1.val, by omega⟩) = true ∧
            ((allZeroLeaf t).dnfs ri.2).eval (rungInput π ⟨ri.1.val + 1, by omega⟩) = false).card) ≤
        (k - 1) * q * T.cost * m ^ (k - 2) := by
      calc _ ≤ ∑ _ : Fin (k - 1) × Fin q, T.cost * m ^ (k - 2) :=
              Finset.sum_le_sum fun ri _ => hmono_b ri
        _ = (k - 1) * q * T.cost * m ^ (k - 2) := by
            simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
    have hksub : k - 1 - 1 = k - 2 := by omega
    rw [hksub] at hhitX hhitY
    have h1 : (k - 1) * SX.card * m ^ (k - 2) ≤ (k - 1) * T.cost * m ^ (k - 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSX_card)
    have h2 : (k - 1) * SY.card * m ^ (k - 2) ≤ (k - 1) * T.cost * m ^ (k - 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSY_card)
    have htot : (k - 1) * T.cost * m ^ (k - 2) + (k - 1) * T.cost * m ^ (k - 2) +
        (k - 1) * q * T.cost * m ^ (k - 2) = (k - 1) * (q + 2) * T.cost * m ^ (k - 2) := by ring
    dsimp only [t] at hcard_u hsum_m
    omega
  have hgood_bound : ∀ (s : Fin T.size) (π : Fin (k - 1) → Fin m),
      good (T.tree s) π →
      2 * (Finset.univ.filter fun r : Fin k =>
        npOracleDTreeEval (T.tree s) (rungInput π r) = decide (r.val % 2 = 1)).card ≤ k + q := by
    intro s π ⟨hpath, hmono⟩
    let φ : Fin k → Fin q → Bool := fun r i =>
      ((allZeroLeaf (T.tree s)).dnfs i).eval (rungInput π r)
    have hφ_mono : ∀ (r₁ r₂ : Fin k), r₁.val ≤ r₂.val → ∀ i : Fin q,
        φ r₁ i = true → φ r₂ i = true := by
      intro r₁ r₂ hle i
      obtain ⟨d, hd⟩ : ∃ d, r₂.val = r₁.val + d := ⟨r₂.val - r₁.val, by omega⟩
      induction d generalizing r₂ with
      | zero =>
        have : r₁ = r₂ := Fin.ext (by omega)
        subst this; exact id
      | succ d ih =>
        intro h1
        let rmid : Fin k := ⟨r₁.val + d, by omega⟩
        have hmid := ih rmid (by dsimp [rmid]; omega) rfl h1
        have hstep := hmono ⟨r₁.val + d, by omega⟩ i hmid
        have hr2 : (⟨r₁.val + d + 1, by omega⟩ : Fin k) = r₂ := Fin.ext (by dsimp only; omega)
        rwa [hr2] at hstep
    have heval_eq : ∀ r : Fin k,
        npOracleDTreeEval (T.tree s) (rungInput π r) = (allZeroLeaf (T.tree s)).out (φ r) := by
      intro r
      rw [npOracleDTreeEval_eq, eval_eq_allZeroLeaf_of_false]
      · rfl
      · intro j hj
        simp only [rungInput, decide_eq_false_iff_not, not_exists, not_and]
        intro u _ heq
        exact hpath u (heq.symm ▸ hj)
    have hfilt : (Finset.univ.filter fun r : Fin k =>
        npOracleDTreeEval (T.tree s) (rungInput π r) = decide (r.val % 2 = 1)) =
        (Finset.univ.filter fun r : Fin k =>
          (allZeroLeaf (T.tree s)).out (φ r) = decide (r.val % 2 = 1)) := by
      ext r; simp [heval_eq r]
    rw [hfilt]
    exact monotone_segment_bound_even hk_even hq_even φ hφ_mono (allZeroLeaf (T.tree s)).out
  let Total : ℕ := ∑ π ∈ Inj, ∑ r : Fin k,
    (Finset.univ.filter fun s : Fin T.size =>
      npOracleDTreeEval (T.tree s) (rungInput π r) = decide (r.val % 2 = 1)).card
  have hTotal_lb : ((1 : ℝ) / 2 + (1 / 2) * ((q : ℝ) / (k : ℝ) + δ)) * (T.size : ℝ) *
      (k : ℝ) * (Inj.card : ℝ) ≤ (Total : ℝ) := by
    have hinner : ∀ π ∈ Inj, ∀ r : Fin k,
        ((1 : ℝ) / 2 + (1 / 2) * ((q : ℝ) / (k : ℝ) + δ)) * (T.size : ℝ) ≤
          ((Finset.univ.filter fun s : Fin T.size =>
            npOracleDTreeEval (T.tree s) (rungInput π r) = decide (r.val % 2 = 1)).card : ℝ) := by
      intro π hπ r
      have hπinj : Function.Injective π := (Finset.mem_filter.mp hπ).2
      obtain ⟨hdom, hval⟩ := hrung_dom_val π hπinj r
      simpa only [hval] using hT (rungInput π r) hdom
    calc ((1 : ℝ) / 2 + (1 / 2) * ((q : ℝ) / (k : ℝ) + δ)) * (T.size : ℝ) *
            (k : ℝ) * (Inj.card : ℝ)
        = ∑ _ ∈ Inj, ∑ _ : Fin k,
            ((1 : ℝ) / 2 + (1 / 2) * ((q : ℝ) / (k : ℝ) + δ)) * (T.size : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ π ∈ Inj, ∑ r : Fin k,
            ((Finset.univ.filter fun s : Fin T.size =>
              npOracleDTreeEval (T.tree s) (rungInput π r) =
                decide (r.val % 2 = 1)).card : ℝ) :=
          Finset.sum_le_sum fun π hπ => Finset.sum_le_sum fun r _ => hinner π hπ r
      _ = (Total : ℝ) := by simp [Total]
  have hTotal_ub : 2 * Total ≤
      T.size * ((k + q) * Inj.card + 2 * k * ((k - 1) * (q + 2) * T.cost * m ^ (k - 2))) := by
    have hswap' : Total = ∑ s : Fin T.size, ∑ π ∈ Inj,
        (Finset.univ.filter fun r : Fin k =>
          npOracleDTreeEval (T.tree s) (rungInput π r) = decide (r.val % 2 = 1)).card := by
      simp only [Total, Finset.card_filter]
      trans ∑ π ∈ Inj, ∑ s : Fin T.size, ∑ r : Fin k,
          if npOracleDTreeEval (T.tree s) (rungInput π r) = decide (r.val % 2 = 1) then 1 else 0
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap', Finset.mul_sum]
    calc ∑ s : Fin T.size, 2 * ∑ π ∈ Inj,
            (Finset.univ.filter fun r : Fin k =>
              npOracleDTreeEval (T.tree s) (rungInput π r) = decide (r.val % 2 = 1)).card
        ≤ ∑ _ : Fin T.size,
            ((k + q) * Inj.card + 2 * k * ((k - 1) * (q + 2) * T.cost * m ^ (k - 2))) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [Finset.mul_sum]
          have hle_per : ∀ π ∈ Inj,
              2 * (Finset.univ.filter fun r : Fin k =>
                npOracleDTreeEval (T.tree s) (rungInput π r) = decide (r.val % 2 = 1)).card ≤
                (k + q) + (if ¬ good (T.tree s) π then 2 * k else 0) := by
            intro π _
            by_cases hg : good (T.tree s) π
            · simp only [hg, not_true_eq_false, ↓reduceIte, add_zero]
              exact hgood_bound s π hg
            · simp only [hg, not_false_eq_true, ↓reduceIte]
              have hcard_le : (Finset.univ.filter fun r : Fin k =>
                  npOracleDTreeEval (T.tree s) (rungInput π r) = decide (r.val % 2 = 1)).card ≤ k :=
                (Finset.card_filter_le _ _).trans (by simp)
              omega
          calc ∑ π ∈ Inj, 2 * (Finset.univ.filter fun r : Fin k =>
                  npOracleDTreeEval (T.tree s) (rungInput π r) = decide (r.val % 2 = 1)).card
              ≤ ∑ π ∈ Inj, ((k + q) + if ¬ good (T.tree s) π then 2 * k else 0) :=
                Finset.sum_le_sum hle_per
            _ = (k + q) * Inj.card + 2 * k * (Inj.filter fun π => ¬ good (T.tree s) π).card := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm Inj.card,
                  Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
                  mul_comm _ (2 * k)]
            _ ≤ (k + q) * Inj.card + 2 * k * ((k - 1) * (q + 2) * T.cost * m ^ (k - 2)) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ (hbad_le s)) _
      _ = T.size * ((k + q) * Inj.card + 2 * k * ((k - 1) * (q + 2) * T.cost * m ^ (k - 2))) := by
          simp [Finset.sum_const, smul_eq_mul]
  have hInj_ge : m ^ (k - 1) ≤ 2 * Inj.card := by
    have hcompl : Inj.card + (Finset.univ.filter fun π : Fin (k - 1) → Fin m =>
        ¬ Function.Injective π).card = m ^ (k - 1) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (k - 1) → Fin m))) (fun π => Function.Injective π)
      simpa [Inj, Fintype.card_fun, Fintype.card_fin] using h
    have hnot := card_not_injective_le (k - 1) m
    have hksub : k - 1 - 1 = k - 2 := by omega
    rw [hksub] at hnot
    have hpow : m ^ (k - 1) = m * m ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    have h2le : 2 * ((k - 1) * (k - 1)) ≤ m := by
      have : (k - 1) * (k - 1) ≤ k * k := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le k 1)
      nlinarith
    have hnot2 : 2 * (Finset.univ.filter fun π : Fin (k - 1) → Fin m =>
        ¬ Function.Injective π).card ≤ m ^ (k - 1) := by
      calc 2 * _ ≤ 2 * ((k - 1) * (k - 1) * m ^ (k - 2)) := Nat.mul_le_mul_left 2 hnot
        _ = (2 * ((k - 1) * (k - 1))) * m ^ (k - 2) := by ring
        _ ≤ m * m ^ (k - 2) := Nat.mul_le_mul_right _ h2le
        _ = m ^ (k - 1) := hpow.symm
    omega
  have hTotal_ubR : 2 * (Total : ℝ) ≤
      (T.size : ℝ) * (((k : ℝ) + (q : ℝ)) * (Inj.card : ℝ) +
        2 * (k : ℝ) * (((k - 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) *
          (m : ℝ) ^ (k - 2))) := by
    exact_mod_cast hTotal_ub
  have hsz_pos : (0 : ℝ) < (T.size : ℝ) := Nat.cast_pos.mpr T.size_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep1 : δ * (k : ℝ) * (Inj.card : ℝ) ≤
      2 * (k : ℝ) * (((k - 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) *
        (m : ℝ) ^ (k - 2)) := by
    have h2lb : ((k : ℝ) + (q : ℝ) + δ * (k : ℝ)) * (T.size : ℝ) * (Inj.card : ℝ) ≤
        2 * (Total : ℝ) := by
      have heq : ((k : ℝ) + (q : ℝ) + δ * (k : ℝ)) * (T.size : ℝ) * (Inj.card : ℝ) =
          2 * (((1 : ℝ) / 2 + (1 / 2) * ((q : ℝ) / (k : ℝ) + δ)) * (T.size : ℝ) *
            (k : ℝ) * (Inj.card : ℝ)) := by
        field_simp [ne_of_gt hk_pos]; ring
      rw [heq]; linarith
    have hcomb : (T.size : ℝ) * (δ * (k : ℝ) * (Inj.card : ℝ)) ≤
        (T.size : ℝ) * (2 * (k : ℝ) * (((k - 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) *
          (m : ℝ) ^ (k - 2))) := by
      nlinarith
    exact le_of_mul_le_mul_left hcomb hsz_pos
  have hstep2 : δ * (Inj.card : ℝ) ≤
      2 * (((k - 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) * (m : ℝ) ^ (k - 2)) := by
    have : (k : ℝ) * (δ * (Inj.card : ℝ)) ≤
        (k : ℝ) * (2 * (((k - 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) *
          (m : ℝ) ^ (k - 2))) := by linarith
    exact le_of_mul_le_mul_left this hk_pos
  have hInj_geR : (m : ℝ) ^ (k - 1) ≤ 2 * (Inj.card : ℝ) := by exact_mod_cast hInj_ge
  have hpowR : (m : ℝ) ^ (k - 1) = (m : ℝ) * (m : ℝ) ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (k - 2) := pow_pos (Nat.cast_pos.mpr hm_pos) _
  have hstep3 : δ * (m : ℝ) ≤ 4 * (k : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) := by
    have h1 : δ * ((m : ℝ) * (m : ℝ) ^ (k - 2)) ≤
        4 * (((k - 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) * (m : ℝ) ^ (k - 2)) := by
      nlinarith
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have h2 : (m : ℝ) ^ (k - 2) * (δ * (m : ℝ)) ≤
        (m : ℝ) ^ (k - 2) * (4 * (k : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ)) := by
      have hnonneg : (0 : ℝ) ≤ ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) * (m : ℝ) ^ (k - 2) := by
        positivity
      nlinarith
    exact le_of_mul_le_mul_left h2 hpow_pos
  have hN_le : (N : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : N ≤ 3 * m)
  nlinarith

/-! ### Theorem 1(iii): Decision-Tree Separation -/

/-- **Theorem 1(iii) (Decision-Tree Separation)** (Watson, ICALP 2019):
for even `1 ≤ q ≤ k`, `BPP_{1/(k-1)}^{NP[1]dt} ⊈ BPP_{>q/k}^{NP||[q]dt}`. -/
theorem theorem1_iii_dt {q k : ℕ} (hq1 : 1 ≤ q) (hqk : q ≤ k) (hq_even : Even q)
    (hk_even : Even k) :
    ¬ (BPPNPdt 1 (fun _ => 1 / ((k : ℝ) - 1)) ⊆ BPPNPdtAbove q ((q : ℝ) / (k : ℝ))) := by
  have hk2 : 2 ≤ k := by obtain ⟨a, rfl⟩ := hk_even; omega
  by_cases hqeq : q = k
  · subst hqeq
    intro hsub
    have hconst : (fun N => (⟨Set.univ, fun _ => false⟩ : PartialBoolFn (Fin N))) ∈
        BPPNPdt 1 (fun _ => 1 / ((q : ℝ) - 1)) := by
      rw [mem_BPPNPdt_iff]
      refine ⟨1, 0, fun N _ => ?_⟩
      let T : RandNPOracleDTree (Fin N) 1 Bool :=
        ⟨1, Nat.one_pos, fun _ => .leaf ⟨fun _ => [], fun _ => false⟩⟩
      have hcomp : T.ComputesBPP (1 / ((q : ℝ) - 1)) ⟨Set.univ, fun _ => false⟩ := by
        intro α _
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hk2
        have hinv : 1 / ((q : ℝ) - 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
          Finset.filter_true, Finset.card_univ, Fintype.card_fin, Nat.cast_one, mul_one]
        linarith
      have hT0 : T.cost ≤ 0 := by
        have hh0 : T.height ≤ 0 := by
          rw [RandNPOracleDTree.height_le_iff]; intro _; rfl
        have hw0 : T.maxWidth ≤ 0 := by
          rw [RandNPOracleDTree.maxWidth_le_iff]; intro _
          simp only [T, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff]
          intro _; rw [dnfWidth_le_iff]; intro _ hm; cases hm
        rw [RandNPOracleDTree.cost_eq]; omega
      exact (bppNPdtCost_le T hcomp).trans (Nat.cast_le.mpr (hT0.trans (Nat.zero_le _)))
    have habove := hsub hconst
    rw [mem_BPPNPdtAbove_iff] at habove
    obtain ⟨c, N₀, hdt⟩ := habove
    rw [mem_BPPNPdt_iff] at hdt
    obtain ⟨C, N₁, hbound⟩ := hdt
    let n := max (max N₀ N₁) 2
    have hn_ge0 : N₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
    have hn_ge1 : N₁ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
    have hn2 : 2 ≤ n := le_max_right _ _
    have hcost := hbound n hn_ge1
    have hnotlt : ¬ n < N₀ := by omega
    simp only [hnotlt, ↓reduceIte] at hcost
    have hdiv1 : (q : ℝ) / (q : ℝ) = 1 := div_self (by positivity)
    rw [hdiv1] at hcost
    have hlb : (((Nat.log 2 n + 1) ^ C + 1 : ℕ) : ℕ∞) ≤
        bppNPdtCost q (1 + ((Nat.log 2 n : ℝ) ^ c)⁻¹)
          (⟨Set.univ, fun _ => false⟩ : PartialBoolFn (Fin n)) := by
      refine le_bppNPdtCost fun T hT => ?_
      exfalso
      have h0 := hT (fun _ => false) (Set.mem_univ _)
      have hle_sz : ((Finset.univ.filter fun s : Fin T.size =>
          npOracleDTreeEval (T.tree s) (fun _ => false) = false).card : ℝ) ≤ (T.size : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hlog_pos : (0 : ℝ) < (Nat.log 2 n : ℝ) := by
        have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
        exact_mod_cast (by omega : 0 < Nat.log 2 n)
      have hinv_pos : (0 : ℝ) < ((Nat.log 2 n : ℝ) ^ c)⁻¹ := by positivity
      have hsz_pos : (0 : ℝ) < (T.size : ℝ) := Nat.cast_pos.mpr T.size_pos
      nlinarith
    have hle_nat := Nat.cast_le.mp (hlb.trans hcost)
    omega
  · have hqlt : q < k := lt_of_le_of_ne hqk hqeq
    intro hsub
    have hmem : ladderFn k ∈ BPPNPdt 1 (fun _ => 1 / ((k : ℝ) - 1)) := by
      rw [mem_BPPNPdt_iff]
      refine ⟨k / 2, 2, fun N hN => ?_⟩
      have h1 : bppNPdtCost 1 (1 / ((k : ℝ) - 1)) (ladderFn k N) ≤ (k / 2 : ℕ) :=
        lemma4_ladder_ub hk2 hk_even
      have hlog : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
      have hpow : k / 2 ≤ (Nat.log 2 N + 1) ^ (k / 2) := by
        calc k / 2 ≤ 2 ^ (k / 2) := le_of_lt (Nat.lt_two_pow_self)
          _ ≤ (Nat.log 2 N + 1) ^ (k / 2) := Nat.pow_le_pow_left (by omega) _
      exact h1.trans (Nat.cast_le.mpr hpow)
    have habove := hsub hmem
    rw [mem_BPPNPdtAbove_iff] at habove
    obtain ⟨c, N₀, hdt⟩ := habove
    rw [mem_BPPNPdt_iff] at hdt
    obtain ⟨C, N₁, hbound⟩ := hdt
    obtain ⟨ℓ, hℓge, hℓgt⟩ :=
      exists_large_two_pow_gt_deg (12 * k * (q + 2)) C c (max (max N₀ N₁) (4 * k * k))
    have h2ge : ℓ ≤ 2 ^ ℓ := le_of_lt Nat.lt_two_pow_self
    have hn0 : N₀ ≤ 2 ^ ℓ :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans
        (hℓge.trans h2ge)
    have hn1 : N₁ ≤ 2 ^ ℓ :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans
        (hℓge.trans h2ge)
    have hn4 : 4 * k * k ≤ 2 ^ ℓ :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (hℓge.trans h2ge)
    have hcost := hbound (2 ^ ℓ) hn1
    have hnotlt : ¬ 2 ^ ℓ < N₀ := by omega
    simp only [hnotlt, ↓reduceIte, Nat.log_pow (by decide : 1 < 2)] at hcost
    have hlb_cost : (((ℓ + 1) ^ C + 1 : ℕ) : ℕ∞) ≤
        bppNPdtCost q ((q : ℝ) / (k : ℝ) + ((ℓ : ℝ) ^ c)⁻¹) (ladderFn k (2 ^ ℓ)) := by
      refine le_bppNPdtCost fun T hT => ?_
      by_contra hTlt
      push Not at hTlt
      have hTcost : T.cost ≤ (ℓ + 1) ^ C := Nat.lt_succ_iff.mp hTlt
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hδ_pos : (0 : ℝ) < ((ℓ : ℝ) ^ c)⁻¹ := by positivity
      have hlb := lemma5_ladder_lb hq1 hqlt hq_even hk_even hδ_pos hn4 T hT
      have hmul : ((2 ^ ℓ : ℕ) : ℝ) ≤
          12 * (k : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) * (ℓ : ℝ) ^ c := by
        have hpos : (0 : ℝ) < (ℓ : ℝ) ^ c := by positivity
        have h1 := mul_le_mul_of_nonneg_right hlb (le_of_lt hpos)
        rw [mul_comm (((ℓ : ℝ) ^ c)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at h1
        exact h1
      have hle_nat : 2 ^ ℓ ≤ 12 * k * (q + 2) * T.cost * ℓ ^ c := by exact_mod_cast hmul
      have hle_big : 12 * k * (q + 2) * T.cost * ℓ ^ c ≤
          12 * k * (q + 2) * ((ℓ + 1) ^ C + 1) * (ℓ ^ c + 1) := by
        have h1 : T.cost ≤ (ℓ + 1) ^ C + 1 := hTcost.trans (Nat.le_succ _)
        have h2 : ℓ ^ c ≤ ℓ ^ c + 1 := Nat.le_succ _
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      omega
    have hcontra := Nat.cast_le.mp (hlb_cost.trans hcost)
    omega


end

end Papers.lipics_icalp_2019_96
