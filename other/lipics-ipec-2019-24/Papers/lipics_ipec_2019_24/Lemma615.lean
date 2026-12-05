module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_24.UnionLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 10): Lemma 6.15 (`lemma_6_15`)

This module proves **Lemma 6.15** of Rosenthal (IPEC 2019): given subgraphs `H, H' ≤ G` and
vertex orderings `π` of `H`, `π'` of `H'`, and `πU` of `H ⊔ H'`, there exists a constant-depth
randomized AC⁰ circuit combining `(T(H, π), T(H', π'))` into `T(H ⊔ H', πU)` with wire count
`Õ(n^{max(Δ(H), Δ(H'), Δ(H ⊔ H')) + 2})` and failure probability
`Õ(n^{max(Δ(H), Δ(H'), Δ(H ⊔ H')) + 2}) · (1/2)^{rLog n}` on every good host graph `X`.
-/

open SimpleGraph
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

variable {V : Type*} [Fintype V] [DecidableEq V]

section Lemma615

private lemma comp_wireCount_real_le {n m k : ℕ} (R₂ : RandAC0 m k) (R₁ : RandAC0 n m)
    {W₁ W₂ : ℝ} (h1 : ∀ ω, (wireCount (R₁.circ ω) : ℝ) ≤ W₁)
    (h2 : ∀ ω, (wireCount (R₂.circ ω) : ℝ) ≤ W₂) (ω : (R₂.comp R₁).Ω) :
    (wireCount ((R₂.comp R₁).circ ω) : ℝ) ≤ W₁ + W₂ := by
  have hcw : wireCount ((R₂.comp R₁).circ ω) =
      wireCount (R₁.circ ω.1) + wireCount (R₂.circ ω.2) := wireCount_comp _ _
  rw [hcw, Nat.cast_add]; linarith [h1 ω.1, h2 ω.2]

private lemma lemma_6_15_stage1 {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H H' : G.Subgraph}
    {π π' A B C : List V} (hπ : IsVertOrdering H π) (hπ' : IsVertOrdering H' π')
    (hAB : IsVertOrdering H (A ++ B)) (hAC : IsVertOrdering H' (A ++ C)) :
    let w := vertWordBits n
    let P := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
    let M := max (max (Δ.delta H) (Δ.delta H')) (Δ.delta (H ⊔ H'))
    let cV := Fintype.card V
    ∃ R : RandAC0 (treeBits w (treeShape Δ n H π) + treeBits w (treeShape Δ n H' π'))
        (treeBits w (treeShape Δ n H (A ++ B)) + treeBits w (treeShape Δ n H' (A ++ C))),
      (∀ ω, (R.circ ω).depth ≤ 16 * cV ^ 2) ∧
      (∀ ω, (wireCount (R.circ ω) : ℝ) ≤
        20000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) *
          P ^ (cV + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2)) ∧
      (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
        ∀ u, ValidTree X H π (pairFst u) → ValidTree X H' π' (pairSnd u) →
        R.failProb u (fun z =>
          ValidTree X H (A ++ B) (pairFst z) ∧ ValidTree X H' (A ++ C) (pairSnd z)) ≤
          200 * (((cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
            (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n)) := by
  intro w P M cV
  have hπ_le : π.length ≤ cV := by simpa [cV] using hπ.1.length_le_card
  have hπ'_le : π'.length ≤ cV := by simpa [cV] using hπ'.1.length_le_card
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (rLog n : ℝ) := by exact_mod_cast one_le_rLog n
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  have hP1 : (1 : ℝ) ≤ P := by dsimp only [P]; nlinarith [one_le_pow₀ hr1 (n := 2)]
  have hHM : Δ.delta H ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hH'M : Δ.delta H' ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨R₁, hD₁, hW₁, hE₁⟩ := lemma_6_14 Δ n hn hπ hAB
  obtain ⟨R₂, hD₂, hW₂, hE₂⟩ := lemma_6_14 Δ n hn hπ' hAC
  let inL := treeBits w (treeShape Δ n H π)
  let inR := treeBits w (treeShape Δ n H' π')
  let fstW : AC0Circuit (inL + inR) inL := Circuit.wiring Unbounded.signature (Fin.castAdd inR)
  let sndW : AC0Circuit (inL + inR) inR := Circuit.wiring Unbounded.signature (Fin.natAdd inL)
  let stage1 := (R₁.comp (RandAC0.det fstW)).pair (R₂.comp (RandAC0.det sndW))
  refine ⟨stage1, fun ω => ?_, fun ω => ?_, fun X hGood u h1 h2 => ?_⟩
  · have h1d : ∀ ω', ((R₁.comp (RandAC0.det fstW)).circ ω').depth ≤ 16 * cV ^ 2 := fun ω' => by
      have hc := RandAC0.comp_depth_le R₁ (RandAC0.det fstW)
        (fun _ => by change (Circuit.wiring Unbounded.signature _).depth ≤ 0
                     rw [depth_wiring_eq_zero]) hD₁ ω'
      have hsq : π.length ^ 2 ≤ cV ^ 2 := Nat.pow_le_pow_left hπ_le 2
      omega
    have h2d : ∀ ω', ((R₂.comp (RandAC0.det sndW)).circ ω').depth ≤ 16 * cV ^ 2 := fun ω' => by
      have hc := RandAC0.comp_depth_le R₂ (RandAC0.det sndW)
        (fun _ => by change (Circuit.wiring Unbounded.signature _).depth ≤ 0
                     rw [depth_wiring_eq_zero]) hD₂ ω'
      have hsq : π'.length ^ 2 ≤ cV ^ 2 := Nat.pow_le_pow_left hπ'_le 2
      omega
    exact (RandAC0.pair_depth_le _ _ h1d h2d ω).trans (max_le le_rfl le_rfl)
  · have hw1 : wireCount (stage1.circ ω) =
        wireCount (R₁.circ ω.1.2) + wireCount (R₂.circ ω.2.2) := by
      change wireCount (((R₁.circ ω.1.2).comp fstW).append ((R₂.circ ω.2.2).comp sndW)) = _
      simp [wireCount_append, wireCount_comp, fstW, sndW, wireCount_wiring]
    rw [hw1, Nat.cast_add]
    have h1' : (wireCount (R₁.circ ω.1.2) : ℝ) ≤
        10000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) *
          P ^ (cV + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2) := by
      have hlen3 : ((π.length ^ 2 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) ≤
          (((cV + 1) ^ 3 : ℕ) : ℝ) := by
        have : π.length ^ 2 * (π.length + 1) ≤ (cV + 1) ^ 3 := by
          have := Nat.pow_le_pow_left (show π.length ≤ cV + 1 by omega) 2
          nlinarith
        exact_mod_cast this
      calc (wireCount (R₁.circ ω.1.2) : ℝ)
          ≤ ((π.length ^ 2 : ℕ) : ℝ) * (10000 * ((w + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
              P ^ (π.length + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (Δ.delta H + 2)) := hW₁ _
        _ = 10000 * (((π.length ^ 2 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ)) *
              ((w + 1 : ℕ) : ℝ) * P ^ (π.length + 3) * ((rLog n : ℝ) ^ 3) *
              (n : ℝ) ^ (Δ.delta H + 2) := by ring
        _ ≤ 10000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) *
              ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2) := by gcongr
    have h2' : (wireCount (R₂.circ ω.2.2) : ℝ) ≤
        10000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) *
          P ^ (cV + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2) := by
      have hlen3 : ((π'.length ^ 2 : ℕ) : ℝ) * ((π'.length + 1 : ℕ) : ℝ) ≤
          (((cV + 1) ^ 3 : ℕ) : ℝ) := by
        have : π'.length ^ 2 * (π'.length + 1) ≤ (cV + 1) ^ 3 := by
          have := Nat.pow_le_pow_left (show π'.length ≤ cV + 1 by omega) 2
          nlinarith
        exact_mod_cast this
      calc (wireCount (R₂.circ ω.2.2) : ℝ)
          ≤ ((π'.length ^ 2 : ℕ) : ℝ) * (10000 * ((w + 1 : ℕ) : ℝ) * ((π'.length + 1 : ℕ) : ℝ) *
              P ^ (π'.length + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (Δ.delta H' + 2)) := hW₂ _
        _ = 10000 * (((π'.length ^ 2 : ℕ) : ℝ) * ((π'.length + 1 : ℕ) : ℝ)) *
              ((w + 1 : ℕ) : ℝ) * P ^ (π'.length + 3) * ((rLog n : ℝ) ^ 3) *
              (n : ℝ) ^ (Δ.delta H' + 2) := by ring
        _ ≤ 10000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) *
              ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2) := by gcongr
    linarith
  · have h1a : (R₁.comp (RandAC0.det fstW)).failProb u (ValidTree X H (A ++ B)) ≤
        100 * (((cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
          (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n) := by
      have h0 : (RandAC0.det fstW).failProb u (fun z => z = pairFst u) = 0 := by
        rw [RandAC0.det_failProb_eq]
        have heq : ac0Eval fstW u = pairFst u := by
          funext i
          change (Circuit.wiring Unbounded.signature _).eval _ u i = _
          rw [Circuit.eval_wiring]; rfl
        simp [heq]
      have hc := RandAC0.comp_failProb_le R₁ (RandAC0.det fstW) u (fun z => z = pairFst u)
        (ValidTree X H (A ++ B))
        (ε₂ := ((π.length ^ 2 : ℕ) : ℝ) *
          (100 * P ^ (π.length + 2) * (n : ℝ) ^ (Δ.delta H + 2) * (1 / 2 : ℝ) ^ (rLog n)))
        (by positivity) h0.le (fun z hz => by rw [hz]; exact hE₁ X hGood (pairFst u) h1)
      have hsq : ((π.length ^ 2 : ℕ) : ℝ) ≤ (((cV + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_left (show π.length ≤ cV + 1 by omega) 2
      calc _ ≤ ((π.length ^ 2 : ℕ) : ℝ) * (100 * P ^ (π.length + 2) *
            (n : ℝ) ^ (Δ.delta H + 2) * (1 / 2 : ℝ) ^ (rLog n)) := by linarith
        _ = 100 * ((π.length ^ 2 : ℕ) : ℝ) * P ^ (π.length + 2) *
              (n : ℝ) ^ (Δ.delta H + 2) * (1 / 2 : ℝ) ^ (rLog n) := by ring
        _ ≤ 100 * (((cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
              (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n) := by gcongr
    have h2a : (R₂.comp (RandAC0.det sndW)).failProb u (ValidTree X H' (A ++ C)) ≤
        100 * (((cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
          (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n) := by
      have h0 : (RandAC0.det sndW).failProb u (fun z => z = pairSnd u) = 0 := by
        rw [RandAC0.det_failProb_eq]
        have heq : ac0Eval sndW u = pairSnd u := by
          funext i
          change (Circuit.wiring Unbounded.signature _).eval _ u i = _
          rw [Circuit.eval_wiring]; rfl
        simp [heq]
      have hc := RandAC0.comp_failProb_le R₂ (RandAC0.det sndW) u (fun z => z = pairSnd u)
        (ValidTree X H' (A ++ C))
        (ε₂ := ((π'.length ^ 2 : ℕ) : ℝ) *
          (100 * P ^ (π'.length + 2) * (n : ℝ) ^ (Δ.delta H' + 2) * (1 / 2 : ℝ) ^ (rLog n)))
        (by positivity) h0.le (fun z hz => by rw [hz]; exact hE₂ X hGood (pairSnd u) h2)
      have hsq : ((π'.length ^ 2 : ℕ) : ℝ) ≤ (((cV + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_left (show π'.length ≤ cV + 1 by omega) 2
      calc _ ≤ ((π'.length ^ 2 : ℕ) : ℝ) * (100 * P ^ (π'.length + 2) *
            (n : ℝ) ^ (Δ.delta H' + 2) * (1 / 2 : ℝ) ^ (rLog n)) := by linarith
        _ = 100 * ((π'.length ^ 2 : ℕ) : ℝ) * P ^ (π'.length + 2) *
              (n : ℝ) ^ (Δ.delta H' + 2) * (1 / 2 : ℝ) ^ (rLog n) := by ring
        _ ≤ 100 * (((cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
              (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n) := by gcongr
    exact (RandAC0.pair_failProb_le (R₁.comp (RandAC0.det fstW)) (R₂.comp (RandAC0.det sndW))
      u (ValidTree X H (A ++ B)) (ValidTree X H' (A ++ C)) h1a h2a).trans (by linarith)

private lemma lemma_6_15_middle {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H H' : G.Subgraph}
    {A B C : List V}
    (hAB : IsVertOrdering H (A ++ B)) (hAC : IsVertOrdering H' (A ++ C))
    (hABC : IsVertOrdering (H ⊔ H') (A ++ B ++ C))
    (hA_mem : ∀ v ∈ A, v ∈ H.verts ∧ v ∈ H'.verts)
    (hB_disj : ∀ v ∈ B, v ∉ H'.verts) (hC_disj : ∀ v ∈ C, v ∉ H.verts)
    (hA_sh : ∀ v : V, v ∈ H.verts → v ∈ H'.verts → v ∈ A) :
    let w := vertWordBits n
    let P := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
    let M := max (max (Δ.delta H) (Δ.delta H')) (Δ.delta (H ⊔ H'))
    let cV := Fintype.card V
    ∃ R : RandAC0
        (treeBits w (treeShape Δ n H (A ++ B)) + treeBits w (treeShape Δ n H' (A ++ C)))
        (treeBits w (treeShape Δ n (H ⊔ H') (A ++ B ++ C))),
      (∀ ω, (R.circ ω).depth ≤ 20 * cV + 3) ∧
      (∀ ω, (wireCount (R.circ ω) : ℝ) ≤
        6000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) *
          P ^ (cV + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2)) ∧
      (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
        ∀ z, ValidTree X H (A ++ B) (pairFst z) → ValidTree X H' (A ++ C) (pairSnd z) →
        R.failProb z (ValidTree X (H ⊔ H') (A ++ B ++ C)) ≤
          10 * (((cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
            (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n)) := by
  intro w P M cV
  have hK_le : (A ++ B ++ C).length ≤ cV := by simpa [cV] using hABC.1.length_le_card
  have hAB_le : (A ++ B).length ≤ cV := by simpa [cV] using hAB.1.length_le_card
  have hAC_le : (A ++ C).length ≤ cV := by simpa [cV] using hAC.1.length_le_card
  have hA_le : A.length ≤ cV := by
    have : A.length ≤ (A ++ B ++ C).length := by simp
    omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (rLog n : ℝ) := by exact_mod_cast one_le_rLog n
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  have hP1 : (1 : ℝ) ≤ P := by dsimp only [P]; nlinarith [one_le_pow₀ hr1 (n := 2)]
  have hHM : Δ.delta H ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hH'M : Δ.delta H' ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hUM : Δ.delta (H ⊔ H') ≤ M := le_max_right _ _
  -- Stage 2: Top-down matching + hashing along `A`.
  obtain ⟨Rtd0, hDtd, hWtd, hEtd⟩ := exists_topDownMatchRand Δ n hn hAB hAC A.length le_rfl
  let bsB := (treeShape Δ n H (A ++ B)).drop A.length
  let bsC := (treeShape Δ n H' (A ++ C)).drop A.length
  let bsM := bsMin Δ n H H' A B C
  let bsUA := (treeShape Δ n (H ⊔ H') (A ++ B ++ C)).take A.length
  have hbsM_eq : bsM.take A.length = bsM.take A.length ++ bsUA.drop A.length := by
    rw [List.drop_eq_nil_of_le (by simp [bsUA]), List.append_nil]
  let stage2 := Rtd0.cast rfl (congrArg (genTreeBits w (treeBits w bsB + treeBits w bsC)) hbsM_eq)
  -- Stage 3: Bottom-up pruning + hashing along `A`.
  obtain ⟨Rbu, hDbu, hWbu, hEbu⟩ :=
    exists_bottomUpPruneRand Δ n hn hAB hAC hABC hA_mem A.length le_rfl
  -- Stage 4: Deterministic leaf grafting `graftLeavesCircuit`.
  have hShapeEq : treeBits w (treeShape Δ n (H ⊔ H') (A ++ B ++ C)) =
      genTreeBits w (treeBits w (bsB ++ bsC)) (bsUA.take bsUA.length ++ []) := by
    rw [treeShape_sup_eq Δ n hAB hAC hABC hA_sh hB_disj hC_disj,
      List.take_length, List.append_nil, genTreeBits_treeBits, List.append_assoc]
  let stage4 := (RandAC0.det (graftLeavesCircuit w bsUA bsB bsC)).cast rfl hShapeEq.symm
  let R23 := Rbu.comp stage2
  let R := stage4.comp R23
  let Bw : ℝ := ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2)
  have hBw_nn : 0 ≤ Bw := by positivity
  have hcV1_le : ∀ k : ℕ, k ≤ cV → k + 1 ≤ (cV + 1) ^ 3 := fun k hk => by
    have : 1 ≤ (cV + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos cV)
    nlinarith
  have hstep_le : (A.length : ℝ) * (2500 * ((w + 1 : ℕ) : ℝ) *
        (((A ++ B ++ C).length + 1 : ℕ) : ℝ) * P ^ ((A ++ B ++ C).length + 1) *
        ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1)) ≤
      2500 * (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
    have hlen : A.length * ((A ++ B ++ C).length + 1) ≤ (cV + 1) ^ 3 := by
      have h1 : A.length ≤ cV + 1 := by omega
      have h2 : (A ++ B ++ C).length + 1 ≤ cV + 1 := by omega
      have h3 : (1 : ℕ) ≤ cV + 1 := by omega
      nlinarith [Nat.mul_le_mul h1 h2]
    have hlenR : (A.length : ℝ) * (((A ++ B ++ C).length + 1 : ℕ) : ℝ) ≤
        (((cV + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hlen
    calc _ = 2500 * ((A.length : ℝ) * (((A ++ B ++ C).length + 1 : ℕ) : ℝ)) *
            ((w + 1 : ℕ) : ℝ) * P ^ ((A ++ B ++ C).length + 1) * ((rLog n : ℝ) ^ 3) *
            (n : ℝ) ^ (M + 1) := by ring
      _ ≤ 2500 * (((cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) *
            ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2) := by gcongr <;> [omega; linarith]
      _ = _ := by dsimp only [Bw]; ring
  have hW_s2 : ∀ ω, (wireCount (stage2.circ ω) : ℝ) ≤ 3000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
    intro ω
    have h2cast : wireCount (stage2.circ ω) = wireCount (Rtd0.circ ω) := by
      dsimp only [stage2]; rw [RandAC0.cast_circ, wireCount_castCircuit]
    rw [h2cast]
    have htb1 : (treeBits w (treeShape Δ n H (A ++ B)) : ℝ) ≤ (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
      have hlen : ((A ++ B).length + 1 : ℕ) ≤ (cV + 1) ^ 3 := hcV1_le _ hAB_le
      calc (treeBits w (treeShape Δ n H (A ++ B)) : ℝ)
          ≤ ((w + 1 : ℕ) : ℝ) * (((A ++ B).length + 1 : ℕ) : ℝ) *
              P ^ (A ++ B).length * (n : ℝ) ^ (Δ.delta H) := lemma_6_13 Δ n hn hAB
        _ ≤ ((w + 1 : ℕ) : ℝ) * (((cV + 1) ^ 3 : ℕ) : ℝ) * P ^ (cV + 3) * (n : ℝ) ^ (M + 2) := by
            gcongr <;> [omega; linarith]
        _ ≤ (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
            have hr3 : (1 : ℝ) ≤ (rLog n : ℝ) ^ 3 := one_le_pow₀ hr1
            have h1 := le_mul_of_one_le_right (show (0 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) *
              (((cV + 1) ^ 3 : ℕ) : ℝ) * P ^ (cV + 3) * (n : ℝ) ^ (M + 2) by positivity) hr3
            have hring : ((w + 1 : ℕ) : ℝ) * (((cV + 1) ^ 3 : ℕ) : ℝ) * P ^ (cV + 3) *
                (n : ℝ) ^ (M + 2) * (rLog n : ℝ) ^ 3 = (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
              dsimp only [Bw]; ring
            linarith
    have htb2 : (treeBits w (treeShape Δ n H' (A ++ C)) : ℝ) ≤ (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
      have hlen : ((A ++ C).length + 1 : ℕ) ≤ (cV + 1) ^ 3 := hcV1_le _ hAC_le
      calc (treeBits w (treeShape Δ n H' (A ++ C)) : ℝ)
          ≤ ((w + 1 : ℕ) : ℝ) * (((A ++ C).length + 1 : ℕ) : ℝ) *
              P ^ (A ++ C).length * (n : ℝ) ^ (Δ.delta H') := lemma_6_13 Δ n hn hAC
        _ ≤ ((w + 1 : ℕ) : ℝ) * (((cV + 1) ^ 3 : ℕ) : ℝ) * P ^ (cV + 3) * (n : ℝ) ^ (M + 2) := by
            gcongr <;> [omega; linarith]
        _ ≤ (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
            have hr3 : (1 : ℝ) ≤ (rLog n : ℝ) ^ 3 := one_le_pow₀ hr1
            have h1 := le_mul_of_one_le_right (show (0 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) *
              (((cV + 1) ^ 3 : ℕ) : ℝ) * P ^ (cV + 3) * (n : ℝ) ^ (M + 2) by positivity) hr3
            have hring : ((w + 1 : ℕ) : ℝ) * (((cV + 1) ^ 3 : ℕ) : ℝ) * P ^ (cV + 3) *
                (n : ℝ) ^ (M + 2) * (rLog n : ℝ) ^ 3 = (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
              dsimp only [Bw]; ring
            linarith
    have h2_le : (2 : ℝ) ≤ (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
      have h1 : (1 : ℝ) ≤ (((cV + 1) ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow 3 (cV + 1) (Nat.succ_pos cV)
      have h2' : (2 : ℝ) ≤ P ^ (cV + 3) := by
        have hP16 : (16 : ℝ) ≤ P := by dsimp only [P]; nlinarith [one_le_pow₀ hr1 (n := 2)]
        linarith [le_trans hP16 (le_self_pow₀ hP1 (by omega : cV + 3 ≠ 0))]
      have hw1 : (1 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos w
      have hr3 : (1 : ℝ) ≤ (rLog n : ℝ) ^ 3 := one_le_pow₀ hr1
      have hnM : (1 : ℝ) ≤ (n : ℝ) ^ (M + 2) :=
        Real.one_le_rpow hn1 (by linarith [Δ.delta_nonneg' H])
      have hprod1 : (2 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) := by
        nlinarith [mul_le_mul hw1 h2' (by positivity) (by positivity)]
      have hprod2 : (1 : ℝ) ≤ (rLog n : ℝ) ^ 3 * (n : ℝ) ^ (M + 2) :=
        one_le_mul_of_one_le_of_one_le hr3 hnM
      have hBw2 : (2 : ℝ) ≤ Bw := by
        dsimp only [Bw]
        calc (2 : ℝ) = 2 * 1 := by ring
          _ ≤ (((w + 1 : ℕ) : ℝ) * P ^ (cV + 3)) * ((rLog n : ℝ) ^ 3 * (n : ℝ) ^ (M + 2)) :=
              mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
          _ = _ := by ring
      nlinarith
    have hwtd : (wireCount (Rtd0.circ ω) : ℝ) ≤
        2 * ((treeBits w (treeShape Δ n H (A ++ B)) : ℝ) +
          (treeBits w (treeShape Δ n H' (A ++ C)) : ℝ)) + 2 +
        (A.length : ℝ) * (2500 * ((w + 1 : ℕ) : ℝ) *
          (((A ++ B ++ C).length + 1 : ℕ) : ℝ) * P ^ ((A ++ B ++ C).length + 1) *
          ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1)) := by
      have h := hWtd ω
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
    have hCB_nn : (0 : ℝ) ≤ (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by positivity
    linarith
  have hW_s3 : ∀ ω, (wireCount (Rbu.circ ω) : ℝ) ≤ 2500 * (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw :=
    fun ω => (hWbu ω).trans hstep_le
  have hW_s4 : ∀ ω, (wireCount (stage4.circ ω) : ℝ) ≤ 10 * (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
    intro ω
    dsimp only [stage4]
    rw [RandAC0.cast_det_circ, wireCount_castCircuit]
    have hposC : ∀ b ∈ bsC, 1 ≤ b := fun b hb => by
      have hmem := List.mem_of_mem_drop hb
      rw [treeShape_eq, List.mem_ofFn] at hmem; obtain ⟨i, rfl⟩ := hmem
      exact one_le_branchWidth _ _ _ _ _
    have htbC := treeBits_le w bsC hposC
    have hprod_all : bsUA.prod * bsB.prod * bsC.prod =
        (treeShape Δ n (H ⊔ H') (A ++ B ++ C)).prod := by
      rw [treeShape_sup_eq Δ n hAB hAC hABC hA_sh hB_disj hC_disj,
        List.prod_append, List.prod_append]
    have hnat : wireCount (graftLeavesCircuit w bsUA bsB bsC) ≤
        2 * (w + 1) * (bsC.length + 1) * (treeShape Δ n (H ⊔ H') (A ++ B ++ C)).prod := by
      calc wireCount (graftLeavesCircuit w bsUA bsB bsC)
          ≤ bsUA.prod * (2 * bsB.prod * treeBits w bsC) :=
            wireCount_graftLeavesCircuit_le w bsUA bsB bsC
        _ ≤ bsUA.prod * (2 * bsB.prod * ((w + 1) * (bsC.length + 1) * bsC.prod)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htbC)
        _ = 2 * (w + 1) * (bsC.length + 1) * (bsUA.prod * bsB.prod * bsC.prod) := by ring
        _ = _ := by rw [hprod_all]
    have hprodU : (((treeShape Δ n (H ⊔ H') (A ++ B ++ C)).prod : ℕ) : ℝ) ≤
        P ^ (A ++ B ++ C).length * (n : ℝ) ^ (Δ.delta (H ⊔ H')) := by
      have htake : (treeShape Δ n (H ⊔ H') (A ++ B ++ C)).take (A ++ B ++ C).length =
          treeShape Δ n (H ⊔ H') (A ++ B ++ C) := by simp
      rw [← htake]
      exact prod_take_treeShape_le Δ n hn hABC (A ++ B ++ C).length le_rfl
    have hlenC : bsC.length + 1 ≤ (cV + 1) ^ 3 := hcV1_le bsC.length (by
      simp only [bsC, List.length_drop, treeShape_length, List.length_append] at hAC_le ⊢
      omega)
    calc (wireCount (graftLeavesCircuit w bsUA bsB bsC) : ℝ)
        ≤ 2 * ((w + 1 : ℕ) : ℝ) * ((bsC.length + 1 : ℕ) : ℝ) *
            (((treeShape Δ n (H ⊔ H') (A ++ B ++ C)).prod : ℕ) : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hnat
      _ ≤ 2 * ((w + 1 : ℕ) : ℝ) * (((cV + 1) ^ 3 : ℕ) : ℝ) *
            (P ^ (cV + 3) * (n : ℝ) ^ (M + 2)) := by
          have h1 : (((treeShape Δ n (H ⊔ H') (A ++ B ++ C)).prod : ℕ) : ℝ) ≤
              P ^ (cV + 3) * (n : ℝ) ^ (M + 2) :=
            hprodU.trans (by gcongr <;> [omega; linarith])
          have hlenR : ((bsC.length + 1 : ℕ) : ℝ) ≤ (((cV + 1) ^ 3 : ℕ) : ℝ) := by
            exact_mod_cast hlenC
          gcongr
      _ ≤ 10 * (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
          have hr3 : (1 : ℝ) ≤ (rLog n : ℝ) ^ 3 := one_le_pow₀ hr1
          have h1 := le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 * ((w + 1 : ℕ) : ℝ) *
            (((cV + 1) ^ 3 : ℕ) : ℝ) * (P ^ (cV + 3) * (n : ℝ) ^ (M + 2)) by positivity) hr3
          have hring : 2 * ((w + 1 : ℕ) : ℝ) * (((cV + 1) ^ 3 : ℕ) : ℝ) *
              (P ^ (cV + 3) * (n : ℝ) ^ (M + 2)) * (rLog n : ℝ) ^ 3 =
              2 * (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by dsimp only [Bw]; ring
          have hCB_nn : (0 : ℝ) ≤ (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by positivity
          linarith
  refine ⟨R, fun ω => ?_, fun ω => ?_, fun X hGood z hz1 hz2 => ?_⟩
  · have hD2 : ∀ ω', (stage2.circ ω').depth ≤ 2 + 12 * cV := fun ω' => by
      dsimp only [stage2]; rw [RandAC0.cast_circ, depth_castCircuit]
      exact (hDtd ω').trans (by omega)
    have hD3 : ∀ ω', (Rbu.circ ω').depth ≤ 8 * cV := fun ω' => (hDbu ω').trans (by omega)
    have hD4 : ∀ ω', (stage4.circ ω').depth ≤ 1 := fun ω' => by
      dsimp only [stage4]; rw [RandAC0.cast_det_circ, depth_castCircuit]
      exact depth_graftLeavesCircuit_le w bsUA bsB bsC
    have hd23 := RandAC0.comp_depth_le Rbu stage2 hD2 hD3
    have hd234 := RandAC0.comp_depth_le stage4 R23 hd23 hD4 ω
    change ((stage4.comp R23).circ ω).depth ≤ 20 * cV + 3
    omega
  · have hw23 := comp_wireCount_real_le Rbu stage2 hW_s2 hW_s3
    have hw234 := comp_wireCount_real_le stage4 R23 hw23 hW_s4 ω
    have hring : 6000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) *
        P ^ (cV + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2) =
        6000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by dsimp only [Bw]; ring
    have hCB_nn : (0 : ℝ) ≤ (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by positivity
    change (wireCount ((stage4.comp R23).circ ω) : ℝ) ≤ _
    rw [hring]; linarith
  · let Be : ℝ := P ^ (cV + 2) * (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n)
    have hBe_nn : 0 ≤ Be := by positivity
    have hE_s2 : stage2.failProb z (ValidPairedTree X H H' w B C bsB bsC (fun _ => none) A.length A
          (bsM.take A.length ++ bsUA.drop A.length)) ≤
        3 * (((cV + 1) ^ 2 : ℕ) : ℝ) * Be := by
      have hcast : stage2.failProb z
            (ValidPairedTree X H H' w B C bsB bsC (fun _ => none) A.length A
            (bsM.take A.length ++ bsUA.drop A.length)) ≤
          Rtd0.failProb z (ValidPairedTree X H H' w ((A ++ B).drop A.length)
            ((A ++ C).drop A.length) bsB bsC (fun _ => none) (A.length + 1)
            (A.take A.length) (bsM.take A.length)) := by
        dsimp only [stage2]
        rw [RandAC0.cast_failProb]
        simp only [RandAC0.failProb_eq]
        refine Finset.sum_le_sum fun ω _ => ?_
        split_ifs with h1' h2' h2'
        · exact le_rfl
        · exact ENNReal.toReal_nonneg
        · exfalso; apply h1'
          have h2'' : ValidPairedTree X H H' w B C bsB bsC (fun _ => none) (A.length + 1) A
              (bsM.take A.length) (ac0Eval (Rtd0.circ ω) z) := by
            simpa only [List.drop_left, List.take_length] using h2'
          have hex := validPairedTree_exactFrom_length
            (fun v hv1 hv2 => Or.inr (hA_sh v hv1 hv2)) h2''
          have htr : ∀ (bs₁ bs₂ : List ℕ) (hb : bs₁ = bs₂)
              (t0 : Fin (genTreeBits w (treeBits w bsB + treeBits w bsC) bs₁) → Bool),
              ValidPairedTree X H H' w B C bsB bsC (fun _ => none) A.length A bs₁ t0 →
              ValidPairedTree X H H' w B C bsB bsC (fun _ => none) A.length A bs₂
                (fun idx => t0 (Fin.cast (congrArg (genTreeBits w _) hb.symm) idx)) := by
            rintro _ _ rfl t0 ht0; exact ht0
          have hev : ac0Eval (castCircuit rfl
                (congrArg (genTreeBits w (treeBits w bsB + treeBits w bsC)) hbsM_eq)
                (Rtd0.circ ω)) z =
              fun idx => ac0Eval (Rtd0.circ ω) z
                (Fin.cast (congrArg (genTreeBits w _) hbsM_eq.symm) idx) := by
            funext idx; rw [eval_castCircuit]; rfl
          rw [hev]; exact htr _ _ hbsM_eq _ hex
        · exact le_rfl
      have hlen : (A.length : ℝ) ≤ (((cV + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast (show A.length ≤ (cV + 1) ^ 2 by nlinarith)
      calc stage2.failProb z _
          ≤ (A.length : ℝ) * (3 * P ^ (A ++ B ++ C).length * (n : ℝ) ^ M *
              (1 / 2 : ℝ) ^ (rLog n)) := hcast.trans (hEtd X hGood z hz1 hz2)
        _ = 3 * (A.length : ℝ) * P ^ (A ++ B ++ C).length * (n : ℝ) ^ M *
              (1 / 2 : ℝ) ^ (rLog n) := by ring
        _ ≤ 3 * (((cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) * (n : ℝ) ^ (M + 2) *
              (1 / 2 : ℝ) ^ (rLog n) := by gcongr <;> [omega; linarith]
        _ = _ := by dsimp only [Be]; ring
    have hE_s3 : ∀ t, ValidPairedTree X H H' w B C bsB bsC (fun _ => none) A.length A
          (bsM.take A.length ++ bsUA.drop A.length) t →
        Rbu.failProb t (ValidPairedTree X H H' w B C bsB bsC (fun _ => none) 0 A bsUA) ≤
        3 * (((cV + 1) ^ 2 : ℕ) : ℝ) * Be := fun t ht => by
      have hlen : (A.length : ℝ) ≤ (((cV + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast (show A.length ≤ (cV + 1) ^ 2 by nlinarith)
      calc Rbu.failProb t _
          ≤ (A.length : ℝ) * (3 * P ^ (A ++ B ++ C).length * (n : ℝ) ^ M *
              (1 / 2 : ℝ) ^ (rLog n)) := hEbu X hGood t ht
        _ = 3 * (A.length : ℝ) * P ^ (A ++ B ++ C).length * (n : ℝ) ^ M *
              (1 / 2 : ℝ) ^ (rLog n) := by ring
        _ ≤ 3 * (((cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) * (n : ℝ) ^ (M + 2) *
              (1 / 2 : ℝ) ^ (rLog n) := by gcongr <;> [omega; linarith]
        _ = _ := by dsimp only [Be]; ring
    have hE_s4 : ∀ t, ValidPairedTree X H H' w B C bsB bsC (fun _ => none) 0 A bsUA t →
        stage4.failProb t (ValidTree X (H ⊔ H') (A ++ B ++ C)) ≤ 0 := fun t ht => by
      have h0 : stage4.failProb t (ValidTree X (H ⊔ H') (A ++ B ++ C)) = 0 := by
        have hval : ValidTree X (H ⊔ H') (A ++ B ++ C)
            (ac0Eval (castCircuit rfl hShapeEq.symm (graftLeavesCircuit w bsUA bsB bsC)) t) := by
          have hg := (eval_mapGenAtDepth_graft_valid (X := X) (H := H) (H' := H')
            (by simp [bsUA]) (by simp [bsB]) (by simp [bsC])
            hABC.1 (fun v hv1 hv2 => Or.inr (hA_sh v hv1 hv2)) (fun _ _ => rfl)
            hB_disj hC_disj ht).2
          have htr : ∀ (s₁ s₂ : List ℕ) (hs : s₁ = s₂) (z0 : Fin (treeBits w s₁) → Bool),
              ValidSubtree X (H ⊔ H') w (fun _ => none) (A ++ B ++ C) s₁ z0 →
              ValidSubtree X (H ⊔ H') w (fun _ => none) (A ++ B ++ C) s₂
                (fun idx => z0 (Fin.cast (by rw [hs]) idx)) := by
            rintro _ _ rfl z0 hz0; exact hz0
          have hEq := (treeShape_sup_eq Δ n hAB hAC hABC hA_sh hB_disj hC_disj).symm
          have hEq2 : treeBits w (bsUA ++ bsB ++ bsC) =
              genTreeBits w (treeBits w (bsB ++ bsC)) (bsUA.take bsUA.length ++ []) := by
            rw [List.take_length, List.append_nil, genTreeBits_treeBits, List.append_assoc]
          have hev : ac0Eval (castCircuit rfl hShapeEq.symm (graftLeavesCircuit w bsUA bsB bsC)) t =
              fun idx => (fun idx' => ac0Eval (graftLeavesCircuit w bsUA bsB bsC) t
                (Fin.cast hEq2 idx')) (Fin.cast (by rw [hEq]) idx) := by
            funext idx; rw [eval_castCircuit]; congr 1
          rw [validTree_iff, hev]
          exact htr _ _ hEq _ hg
        exact RandAC0.cast_det_failProb rfl hShapeEq.symm _ t _ hval
      exact h0.le
    have hc23 := RandAC0.comp_failProb_le Rbu stage2 z _ _ (by positivity) hE_s2 hE_s3
    have hc234 := RandAC0.comp_failProb_le stage4 R23 z _ _ le_rfl hc23 hE_s4
    have hring : 10 * (((cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
        (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n) = 10 * (((cV + 1) ^ 2 : ℕ) : ℝ) * Be := by
      dsimp only [Be]; ring
    have hCE_nn : (0 : ℝ) ≤ (((cV + 1) ^ 2 : ℕ) : ℝ) * Be := by positivity
    change (stage4.comp R23).failProb z _ ≤ _
    rw [hring]; linarith

private def Lemma615Spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (H H' : G.Subgraph) (π π' πU : List V) : Prop :=
  let w := vertWordBits n
  let P := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
  let M := max (max (Δ.delta H) (Δ.delta H')) (Δ.delta (H ⊔ H'))
  let cV := Fintype.card V
  ∃ R : RandAC0 (treeBits w (treeShape Δ n H π) + treeBits w (treeShape Δ n H' π'))
      (treeBits w (treeShape Δ n (H ⊔ H') πU)),
    (∀ ω, (R.circ ω).depth ≤ 32 * cV ^ 2 + 20 * cV + 5) ∧
    (∀ ω, (wireCount (R.circ ω) : ℝ) ≤
      ((40000 * (cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) *
        P ^ (cV + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2)) ∧
    (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
      ∀ u, ValidTree X H π (pairFst u) → ValidTree X H' π' (pairSnd u) →
      R.failProb u (ValidTree X (H ⊔ H') πU) ≤
        ((400 * (cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
          (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n))

private lemma lemma_6_15_of_split {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H H' : G.Subgraph}
    {π π' πU A B C : List V} (hπ : IsVertOrdering H π) (hπ' : IsVertOrdering H' π')
    (hπU : IsVertOrdering (H ⊔ H') πU)
    (hAB : IsVertOrdering H (A ++ B)) (hAC : IsVertOrdering H' (A ++ C))
    (hABC : IsVertOrdering (H ⊔ H') (A ++ B ++ C))
    (hA_mem : ∀ v ∈ A, v ∈ H.verts ∧ v ∈ H'.verts)
    (hB_disj : ∀ v ∈ B, v ∉ H'.verts) (hC_disj : ∀ v ∈ C, v ∉ H.verts)
    (hA_sh : ∀ v : V, v ∈ H.verts → v ∈ H'.verts → v ∈ A) :
    Lemma615Spec Δ n H H' π π' πU := by
  unfold Lemma615Spec
  intro w P M cV
  have hK_le : (A ++ B ++ C).length ≤ cV := by simpa [cV] using hABC.1.length_le_card
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (rLog n : ℝ) := by exact_mod_cast one_le_rLog n
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  have hP1 : (1 : ℝ) ≤ P := by dsimp only [P]; nlinarith [one_le_pow₀ hr1 (n := 2)]
  have hUM : Δ.delta (H ⊔ H') ≤ M := le_max_right _ _
  obtain ⟨S1, hD1, hW1, hE1⟩ := lemma_6_15_stage1 Δ n hn hπ hπ' hAB hAC
  obtain ⟨Sm, hDm, hWm, hEm⟩ :=
    lemma_6_15_middle Δ n hn hAB hAC hABC hA_mem hB_disj hC_disj hA_sh
  obtain ⟨R₅, hD₅, hW₅, hE₅⟩ := lemma_6_14 Δ n hn hABC hπU
  let R1m := Sm.comp S1
  let R := R₅.comp R1m
  let Bw : ℝ := ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2)
  have hBw_nn : 0 ≤ Bw := by positivity
  have hD_s5 : ∀ ω, (R₅.circ ω).depth ≤ 16 * cV ^ 2 := fun ω =>
    (hD₅ ω).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hK_le 2))
  have hW_s5 : ∀ ω, (wireCount (R₅.circ ω) : ℝ) ≤ 10000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
    intro ω
    have hlen3 : (((A ++ B ++ C).length ^ 2 : ℕ) : ℝ) * (((A ++ B ++ C).length + 1 : ℕ) : ℝ) ≤
        (((cV + 1) ^ 3 : ℕ) : ℝ) := by
      have : (A ++ B ++ C).length ^ 2 * ((A ++ B ++ C).length + 1) ≤ (cV + 1) ^ 3 := by
        have := Nat.pow_le_pow_left (show (A ++ B ++ C).length ≤ cV + 1 by omega) 2
        nlinarith
      exact_mod_cast this
    calc (wireCount (R₅.circ ω) : ℝ)
        ≤ (((A ++ B ++ C).length ^ 2 : ℕ) : ℝ) * (10000 * ((w + 1 : ℕ) : ℝ) *
            (((A ++ B ++ C).length + 1 : ℕ) : ℝ) * P ^ ((A ++ B ++ C).length + 3) *
            ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (Δ.delta (H ⊔ H') + 2)) := hW₅ ω
      _ = 10000 * ((((A ++ B ++ C).length ^ 2 : ℕ) : ℝ) * (((A ++ B ++ C).length + 1 : ℕ) : ℝ)) *
            ((w + 1 : ℕ) : ℝ) * P ^ ((A ++ B ++ C).length + 3) * ((rLog n : ℝ) ^ 3) *
            (n : ℝ) ^ (Δ.delta (H ⊔ H') + 2) := by ring
      _ ≤ 10000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) *
            ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2) := by gcongr
      _ = _ := by dsimp only [Bw]; ring
  refine ⟨R, fun ω => ?_, fun ω => ?_, fun X hGood u h1 h2 => ?_⟩
  · have hd1m := RandAC0.comp_depth_le Sm S1 hD1 hDm
    have hdAll := RandAC0.comp_depth_le R₅ R1m hd1m hD_s5 ω
    change ((R₅.comp R1m).circ ω).depth ≤ _
    linarith
  · have hw1m := comp_wireCount_real_le Sm S1 hW1 hWm
    have hwAll := comp_wireCount_real_le R₅ R1m hw1m hW_s5 ω
    have h40 : (((40000 * (cV + 1) ^ 3 : ℕ) : ℝ)) * ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) *
        ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2) = 40000 * (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; dsimp only [Bw]; ring
    have hCB_nn : (0 : ℝ) ≤ (((cV + 1) ^ 3 : ℕ) : ℝ) * Bw := by positivity
    change (wireCount ((R₅.comp R1m).circ ω) : ℝ) ≤ _
    rw [h40]; dsimp only [Bw, cV, w, P, M] at hwAll hCB_nn ⊢; linarith
  · let Be : ℝ := P ^ (cV + 2) * (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n)
    have hBe_nn : 0 ≤ Be := by positivity
    have hE_s5 : ∀ t, ValidTree X (H ⊔ H') (A ++ B ++ C) t →
        R₅.failProb t (ValidTree X (H ⊔ H') πU) ≤ 100 * (((cV + 1) ^ 2 : ℕ) : ℝ) * Be :=
      fun t ht => by
        have hsq : (((A ++ B ++ C).length ^ 2 : ℕ) : ℝ) ≤ (((cV + 1) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_left (show (A ++ B ++ C).length ≤ cV + 1 by omega) 2
        calc R₅.failProb t _
            ≤ (((A ++ B ++ C).length ^ 2 : ℕ) : ℝ) * (100 * P ^ ((A ++ B ++ C).length + 2) *
                (n : ℝ) ^ (Δ.delta (H ⊔ H') + 2) * (1 / 2 : ℝ) ^ (rLog n)) := hE₅ X hGood t ht
          _ = 100 * (((A ++ B ++ C).length ^ 2 : ℕ) : ℝ) * P ^ ((A ++ B ++ C).length + 2) *
                (n : ℝ) ^ (Δ.delta (H ⊔ H') + 2) * (1 / 2 : ℝ) ^ (rLog n) := by ring
          _ ≤ 100 * (((cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
                (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n) := by gcongr
          _ = _ := by dsimp only [Be]; ring
    have hc1m := RandAC0.comp_failProb_le Sm S1 u _ _ (by positivity)
      (hE1 X hGood u h1 h2) (fun z hz => hEm X hGood z hz.1 hz.2)
    have hcAll := RandAC0.comp_failProb_le R₅ R1m u _ _ (by positivity) hc1m hE_s5
    have h400 : (((400 * (cV + 1) ^ 2 : ℕ) : ℝ)) * P ^ (cV + 2) * (n : ℝ) ^ (M + 2) *
        (1 / 2 : ℝ) ^ (rLog n) = 400 * (((cV + 1) ^ 2 : ℕ) : ℝ) * Be := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; dsimp only [Be]; ring
    have hCE_nn : (0 : ℝ) ≤ (((cV + 1) ^ 2 : ℕ) : ℝ) * Be := by positivity
    change (R₅.comp R1m).failProb u _ ≤ _
    rw [h400]; dsimp only [Be, cV, P, M] at hcAll hCE_nn ⊢; linarith

/-- **Lemma 6.15 (Rosenthal IPEC 2019)**: for any subgraphs `H, H' ≤ G` and vertex orderings
`π` of `H`, `π'` of `H'`, and `πU` of `H ⊔ H'`, there exists a randomized AC⁰ circuit `R`
combining `(T(H, π), T(H', π'))` into `T(H ⊔ H', πU)` with:
- Constant depth `≤ 32 * |V|^2 + 20 * |V| + 5` (independent of `n`),
- Wire count `≤ Õ(n^{max(Δ(H), Δ(H'), Δ(H ⊔ H')) + 2})`,
- Failure probability `≤ Õ(n^{max(Δ(H), Δ(H'), Δ(H ⊔ H')) + 2}) · (1/2)^{rLog n}` on every
  `goodBound G n`-good host graph `X`. -/
theorem lemma_6_15 {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H H' : G.Subgraph}
    {π π' πU : List V} (hπ : IsVertOrdering H π) (hπ' : IsVertOrdering H' π')
    (hπU : IsVertOrdering (H ⊔ H') πU) :
    let w := vertWordBits n
    let P := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
    let M := max (max (Δ.delta H) (Δ.delta H')) (Δ.delta (H ⊔ H'))
    let cV := Fintype.card V
    ∃ R : RandAC0 (treeBits w (treeShape Δ n H π) + treeBits w (treeShape Δ n H' π'))
        (treeBits w (treeShape Δ n (H ⊔ H') πU)),
      (∀ ω, (R.circ ω).depth ≤ 32 * cV ^ 2 + 20 * cV + 5) ∧
      (∀ ω, (wireCount (R.circ ω) : ℝ) ≤
        ((40000 * (cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) *
          P ^ (cV + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 2)) ∧
      (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
        ∀ u, ValidTree X H π (pairFst u) → ValidTree X H' π' (pairSnd u) →
        R.failProb u (ValidTree X (H ⊔ H') πU) ≤
          ((400 * (cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
            (n : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (rLog n)) := by
  obtain ⟨hAB, hAC, hABC, hA_mem, hB_mem, hC_mem, hA_sh⟩ := isVertOrdering_union_split hπ hπ'
  exact lemma_6_15_of_split Δ n hn hπ hπ' hπU hAB hAC hABC hA_mem
    (fun v hv => (hB_mem v hv).2) (fun v hv => (hC_mem v hv).2) hA_sh

end Lemma615

end

end Papers.lipics_ipec_2019_24
