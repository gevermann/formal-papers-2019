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

public import Papers.lipics_ipec_2019_24.SwapGadget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 5b): Randomized Adjacent Swaps and Lemma 6.14

This module completes **Lemma 6.14** of Rosenthal (IPEC 2019) using `swap2DetCircuit` from
`SwapGadget`: randomized adjacent-level swaps (`swapAdjRand`), bubble-sort permutation
decomposition (`exists_swapAdj_chain`), and `lemma_6_14`.
-/

open SimpleGraph
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

/-! ### Part 2: Randomized Adjacent Swap (`swapAdjRand`) -/

section SwapAdjRand

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma list_drop_two_cons {α : Type*} (L : List α) {d : ℕ} (hd : d + 1 < L.length) :
    L.drop d = L[d] :: L[d + 1] :: L.drop (d + 2) := by
  rw [← List.cons_getElem_drop_succ (h := by omega), ← List.cons_getElem_drop_succ (h := hd)]

omit [Fintype V] [DecidableEq V] in
lemma swapAdj_split (π : List V) {d : ℕ} (hd : d + 1 < π.length) :
    swapAdj π d = π.take d ++ (π[d + 1] :: π[d] :: π.drop (d + 2)) := by
  rw [swapAdj_eq]
  have h1 : (π.drop d).take 1 = [π[d]] := by
    rw [← List.cons_getElem_drop_succ (h := by omega)]; rfl
  have h2 : (π.drop (d + 1)).take 1 = [π[d + 1]] := by
    rw [← List.cons_getElem_drop_succ (h := hd)]; rfl
  rw [h1, h2]; simp [List.append_assoc]

omit [DecidableEq V] in
lemma treeShape_swapAdj_eq {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V)
    {d : ℕ} (hd : d + 1 < π.length) :
    treeShape Δ n H (swapAdj π d) =
      (treeShape Δ n H π).take d ++
      (branchWidth Δ n H (swapAdj π d) ⟨d, by rw [swapAdj_length π hd]; omega⟩ ::
       branchWidth Δ n H (swapAdj π d) ⟨d + 1, by rw [swapAdj_length π hd]; omega⟩ ::
       (treeShape Δ n H π).drop (d + 2)) := by
  have hlenS : (swapAdj π d).length = π.length := swapAdj_length π hd
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp only [treeShape_length, List.length_append, List.length_take, List.length_cons,
      List.length_drop, hlenS]
    omega
  · have hi_lt : i < π.length := by simpa [hlenS] using hi1
    simp only [treeShape_getElem]
    have htake_len : ((treeShape Δ n H π).take d).length = d := by
      simp [List.length_take]; omega
    by_cases h1 : i < d
    · rw [List.getElem_append_left (by omega), List.getElem_take, treeShape_getElem]
      rw [branchWidth_eq, branchWidth_eq, branchCap_eq, branchCap_eq]
      have hphi := phiExp_swapAdj_eq Δ H π hd ⟨i, hi_lt⟩ (by dsimp only; omega)
        (by dsimp only; omega)
      simp only [hphi]
    · have htake_le : ((treeShape Δ n H π).take d).length ≤ i := by omega
      simp only [List.getElem_append_right htake_le, htake_len]
      by_cases h2 : i = d
      · subst h2; simp
      · by_cases h3 : i = d + 1
        · subst h3; simp
        · have hge : d + 2 ≤ i := by omega
          have hsub : i - d = (i - (d + 2)) + 2 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop, treeShape_getElem]
          have hidx : d + 2 + (i - (d + 2)) = i := by omega
          rw [branchWidth_eq, branchWidth_eq, branchCap_eq, branchCap_eq]
          have hphi := phiExp_swapAdj_eq Δ H π hd ⟨i, hi_lt⟩ (by dsimp only; omega)
            (by dsimp only; omega)
          simp only [hidx, hphi]

/-- Randomized 2-level swap on a depth-`d` subtree:
1. `swap2DetCircuit`: `b₁ :: b₂ :: bs_tail → n₂ :: b₁ :: bs_tail` (depth `≤ 4`),
2. `hashChildren` at level 0: `n₂ → m₀' * hashBuckets r` (depth `≤ 6`),
3. `mapAtDepth 1` of `hashChildren` at level 1: `b₁ → m₁' * hashBuckets r` (depth `≤ 6`).
Total depth `≤ 16`. -/
noncomputable def swap2Rand (w b₁ b₂ n₂ m₀' m₁' r : ℕ) (bs_tail : List ℕ)
    (hm₀ : 0 < m₀') (hm₁ : 0 < m₁') (hr : 1 ≤ r) :
    RandAC0 (treeBits w (b₁ :: b₂ :: bs_tail))
      (treeBits w (m₀' * hashBuckets r :: m₁' * hashBuckets r :: bs_tail)) :=
  let b₁' := m₀' * hashBuckets r
  let b₂' := m₁' * hashBuckets r
  let s0 := RandAC0.det (swap2DetCircuit w b₁ b₂ n₂ bs_tail)
  let s1 := RandAC0.hashChildren w n₂ m₀' r (b₁ :: bs_tail) hm₀ hr
  let s2 := (RandAC0.hashChildren w b₁ m₁' r bs_tail hm₁ hr).mapAtDepth
    w 1 (b₁' :: b₁ :: bs_tail) (b₂' :: bs_tail)
  s2.comp (s1.comp s0)

lemma swap2Rand_depth_le (w b₁ b₂ n₂ m₀' m₁' r : ℕ) (bs_tail : List ℕ)
    (hm₀ : 0 < m₀') (hm₁ : 0 < m₁') (hr : 1 ≤ r)
    (ω : (swap2Rand w b₁ b₂ n₂ m₀' m₁' r bs_tail hm₀ hm₁ hr).Ω) :
    ((swap2Rand w b₁ b₂ n₂ m₀' m₁' r bs_tail hm₀ hm₁ hr).circ ω).depth ≤ 16 := by
  dsimp only [swap2Rand]
  refine RandAC0.comp_depth_le _ _ (D₁ := 10) (D₂ := 6) ?_ ?_ ω
  · intro ω₁
    refine RandAC0.comp_depth_le _ _ (D₁ := 4) (D₂ := 6) ?_ ?_ ω₁
    · intro _; exact depth_swap2DetCircuit_le w b₁ b₂ n₂ bs_tail
    · intro ω₂; exact RandAC0.hashChildren_depth_le _ _ _ _ _ _ _ ω₂
  · intro ω₂
    exact RandAC0.mapAtDepth_depth_le _ _ _ _ _
      (fun ω' => RandAC0.hashChildren_depth_le _ _ _ _ _ _ _ ω') ω₂

lemma swap2Rand_wireCount_le (w b₁ b₂ n₂ m₀' m₁' r : ℕ) (bs_tail : List ℕ)
    (hm₀ : 0 < m₀') (hm₁ : 0 < m₁') (hr : 1 ≤ r)
    (ω : (swap2Rand w b₁ b₂ n₂ m₀' m₁' r bs_tail hm₀ hm₁ hr).Ω) :
    wireCount ((swap2Rand w b₁ b₂ n₂ m₀' m₁' r bs_tail hm₀ hm₁ hr).circ ω) ≤
      10 * n₂ * (b₁ + 1) * (b₂ + 1) * treeBits w bs_tail +
      200 * r ^ 3 * (n₂ + m₀') * (n₂ + treeBits w (b₁ :: bs_tail) + 1) +
      (m₀' * hashBuckets r) * (200 * r ^ 3 * (b₁ + m₁') * (b₁ + treeBits w bs_tail + 1)) := by
  dsimp only [swap2Rand]
  refine RandAC0.comp_wireCount_le _ _
    (fun ω₁ => RandAC0.comp_wireCount_le _ _
      (fun _ => wireCount_swap2DetCircuit_le w b₁ b₂ n₂ bs_tail)
      (fun ω₂ => RandAC0.hashChildren_wireCount_le _ _ _ _ _ _ _ ω₂) ω₁)
    (fun ω₂ => by
      have h := RandAC0.mapAtDepth_wireCount_le w 1 (m₀' * hashBuckets r :: b₁ :: bs_tail)
        (m₁' * hashBuckets r :: bs_tail) _
        (fun ω' => RandAC0.hashChildren_wireCount_le _ _ _ _ _ _ _ ω') ω₂
      simpa using h) ω

lemma swap2Rand_allFalse (w b₁ b₂ n₂ m₀' m₁' r : ℕ) (bs_tail : List ℕ)
    (hm₀ : 0 < m₀') (hm₁ : 0 < m₁') (hr : 1 ≤ r)
    (u : Fin (treeBits w (b₁ :: b₂ :: bs_tail)) → Bool) (hu : ∀ k, u k = false)
    (ω : (swap2Rand w b₁ b₂ n₂ m₀' m₁' r bs_tail hm₀ hm₁ hr).Ω)
    (idx : Fin (treeBits w (m₀' * hashBuckets r :: m₁' * hashBuckets r :: bs_tail))) :
    ac0Eval ((swap2Rand w b₁ b₂ n₂ m₀' m₁' r bs_tail hm₀ hm₁ hr).circ ω) u idx = false := by
  let s0 := RandAC0.det (swap2DetCircuit w b₁ b₂ n₂ bs_tail)
  let s1 := RandAC0.hashChildren w n₂ m₀' r (b₁ :: bs_tail) hm₀ hr
  let s2 := (RandAC0.hashChildren w b₁ m₁' r bs_tail hm₁ hr).mapAtDepth
    w 1 (m₀' * hashBuckets r :: b₁ :: bs_tail) (m₁' * hashBuckets r :: bs_tail)
  have hstep : ac0Eval ((swap2Rand w b₁ b₂ n₂ m₀' m₁' r bs_tail hm₀ hm₁ hr).circ ω) u =
      ac0Eval (s2.circ ω.2) (ac0Eval (s1.circ ω.1.2)
        (ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) u)) :=
    (Circuit.eval_comp _ _ u).trans (congrArg _ (Circuit.eval_comp _ _ u))
  rw [hstep]
  have h0 : ∀ k, ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) u k = false :=
    eval_swap2DetCircuit_allFalse w b₁ b₂ n₂ bs_tail u hu
  have h1 : ∀ k, ac0Eval (s1.circ ω.1.2)
      (ac0Eval (swap2DetCircuit w b₁ b₂ n₂ bs_tail) u) k = false :=
    RandAC0.hashChildren_allFalse w n₂ m₀' r (b₁ :: bs_tail) hm₀ hr _ h0 ω.1.2
  exact RandAC0.mapAtDepth_allFalse w 1 (m₀' * hashBuckets r :: b₁ :: bs_tail)
    (m₁' * hashBuckets r :: bs_tail) (RandAC0.hashChildren w b₁ m₁' r bs_tail hm₁ hr)
    (RandAC0.hashChildren_allFalse w b₁ m₁' r bs_tail hm₁ hr) _ h1 ω.2 idx

/-- Randomized depth-`≤ 16` AC⁰ circuit swapping adjacent levels `d, d + 1` in `T(H, π)` to
produce `T(H, swapAdj π d)`. -/
noncomputable def swapAdjRand {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V)
    {d : ℕ} (hd : d + 1 < π.length) :
    RandAC0 (treeBits (vertWordBits n) (treeShape Δ n H π))
      (treeBits (vertWordBits n) (treeShape Δ n H (swapAdj π d))) :=
  let w := vertWordBits n
  let bs := treeShape Δ n H π
  have hd_bs : d + 1 < bs.length := by simpa [bs] using hd
  have hdrop : bs.drop d = bs[d] :: bs[d + 1] :: bs.drop (d + 2) :=
    list_drop_two_cons bs hd_bs
  let m₀' := branchCap Δ n H (swapAdj π d) ⟨d, by rw [swapAdj_length π hd]; omega⟩
  let m₁' := branchCap Δ n H (swapAdj π d) ⟨d + 1, by rw [swapAdj_length π hd]; omega⟩
  let r := rLog n
  have hm₀ : 0 < m₀' := one_le_branchCap _ _ _ _ _
  have hm₁ : 0 < m₁' := one_le_branchCap _ _ _ _ _
  have hr : 1 ≤ r := one_le_rLog n
  let subR : RandAC0 (treeBits w (bs.drop d))
      (treeBits w (m₀' * hashBuckets r :: m₁' * hashBuckets r :: bs.drop (d + 2))) :=
    (swap2Rand w bs[d] bs[d + 1] (partSize Δ n π[d + 1]) m₀' m₁' r (bs.drop (d + 2))
      hm₀ hm₁ hr).cast (by rw [hdrop]) rfl
  let mapped := subR.mapAtDepth w d bs
    (m₀' * hashBuckets r :: m₁' * hashBuckets r :: bs.drop (d + 2))
  have hshape : bs.take d ++ (m₀' * hashBuckets r :: m₁' * hashBuckets r :: bs.drop (d + 2)) =
      treeShape Δ n H (swapAdj π d) :=
    (treeShape_swapAdj_eq Δ n H π hd).symm
  mapped.cast rfl (by rw [hshape])

omit [DecidableEq V] in
lemma swapAdjRand_depth_le {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V)
    {d : ℕ} (hd : d + 1 < π.length) (ω : (swapAdjRand Δ n H π hd).Ω) :
    ((swapAdjRand Δ n H π hd).circ ω).depth ≤ 16 := by
  change (castCircuit rfl _ _).depth ≤ 16
  rw [depth_castCircuit]
  refine RandAC0.mapAtDepth_depth_le _ _ _ _ _ (fun ω' => ?_) ω
  rw [RandAC0.cast_circ, depth_castCircuit]
  exact swap2Rand_depth_le _ _ _ _ _ _ _ _ _ _ _ ω'

private lemma swapAdjRand_wireCount_combine
    {wc P B₀ B₁ SB N₂ M₀W m₀' m₁' w r : ℕ} {n A T : ℝ}
    (hn1 : 1 ≤ n) (hr1 : (1 : ℝ) ≤ (r : ℝ)) (hA1 : 1 ≤ A) (hT_nn : 0 ≤ T)
    (hb0_pos : 0 < B₀) (hb1_pos : 0 < B₁) (hSB_pos : 0 < SB)
    (hn2_le : (N₂ : ℝ) ≤ n) (hb0_le : (B₀ : ℝ) ≤ A * n)
    (hm0'_le : (m₀' : ℝ) ≤ A * n) (hm1'_le : (m₁' : ℝ) ≤ A * n)
    (hP_le : (P : ℝ) ≤ T) (hPw_le : ((P * (w + 1) : ℕ) : ℝ) ≤ T)
    (hprod_bs : ((P * B₀ * B₁ * SB : ℕ) : ℝ) ≤ T)
    (hprod_bs' : ((P * M₀W * SB : ℕ) : ℝ) ≤ T)
    (hwc : wc ≤ P * (10 * N₂ * (B₀ + 1) * (B₁ + 1) * SB +
      200 * r ^ 3 * (N₂ + m₀') * (N₂ + (w + 1 + B₀ * SB) + 1) +
      M₀W * (200 * r ^ 3 * (B₀ + m₁') * (B₀ + SB + 1)))) :
    (wc : ℝ) ≤ 10000 * T * A ^ 3 * (r : ℝ) ^ 3 * n ^ 2 := by
  have hterm1 : (((P * (10 * N₂ * (B₀ + 1) * (B₁ + 1) * SB) : ℕ) : ℝ)) ≤ 40 * T * n := by
    have h1 : (B₀ + 1) * (B₁ + 1) ≤ 4 * B₀ * B₁ := by nlinarith
    have hnat : P * (10 * N₂ * (B₀ + 1) * (B₁ + 1) * SB) ≤ 40 * N₂ * (P * B₀ * B₁ * SB) := by
      calc P * (10 * N₂ * (B₀ + 1) * (B₁ + 1) * SB)
          = 10 * N₂ * ((B₀ + 1) * (B₁ + 1)) * (P * SB) := by ring
        _ ≤ 10 * N₂ * (4 * B₀ * B₁) * (P * SB) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
        _ = 40 * N₂ * (P * B₀ * B₁ * SB) := by ring
    have hR : (((P * (10 * N₂ * (B₀ + 1) * (B₁ + 1) * SB) : ℕ) : ℝ)) ≤
        40 * (N₂ : ℝ) * (((P * B₀ * B₁ * SB : ℕ) : ℝ)) := by exact_mod_cast hnat
    have hmul : (N₂ : ℝ) * (((P * B₀ * B₁ * SB : ℕ) : ℝ)) ≤ n * T :=
      mul_le_mul hn2_le hprod_bs (Nat.cast_nonneg _) (by linarith)
    linarith
  have hterm2 : (((P * (200 * r ^ 3 * (N₂ + m₀') * (N₂ + (w + 1 + B₀ * SB) + 1)) : ℕ) : ℝ)) ≤
      2000 * T * A * (r : ℝ) ^ 3 * n ^ 2 := by
    have hB0_le : P * (B₀ * SB) ≤ P * B₀ * B₁ * SB := by
      have h1 : B₀ ≤ B₀ * B₁ := Nat.le_mul_of_pos_right _ hb1_pos
      calc P * (B₀ * SB) = P * B₀ * SB := by ring
        _ ≤ P * (B₀ * B₁) * SB := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
        _ = P * B₀ * B₁ * SB := by ring
    have hfac1 : ((N₂ + m₀' : ℕ) : ℝ) ≤ 2 * A * n := by
      push_cast; nlinarith
    have hfac2 : (((P * (N₂ + (w + 1 + B₀ * SB) + 1) : ℕ) : ℝ)) ≤ 4 * T * n := by
      have hnat : P * (N₂ + (w + 1 + B₀ * SB) + 1) ≤
          P * N₂ + P * (w + 1) + P * B₀ * B₁ * SB + P := by nlinarith
      have hR : (((P * (N₂ + (w + 1 + B₀ * SB) + 1) : ℕ) : ℝ)) ≤
          (P : ℝ) * (N₂ : ℝ) + (((P * (w + 1) : ℕ) : ℝ)) +
          (((P * B₀ * B₁ * SB : ℕ) : ℝ)) + (P : ℝ) := by exact_mod_cast hnat
      have hmul : (P : ℝ) * (N₂ : ℝ) ≤ T * n :=
        mul_le_mul hP_le hn2_le (Nat.cast_nonneg _) hT_nn
      have hTn : T ≤ T * n := le_mul_of_one_le_right hT_nn hn1
      linarith
    have hEq : (((P * (200 * r ^ 3 * (N₂ + m₀') * (N₂ + (w + 1 + B₀ * SB) + 1)) : ℕ) : ℝ)) =
        200 * (r : ℝ) ^ 3 * ((N₂ + m₀' : ℕ) : ℝ) *
          (((P * (N₂ + (w + 1 + B₀ * SB) + 1) : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hEq]
    have hmul := mul_le_mul hfac1 hfac2 (Nat.cast_nonneg _) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 200 * (r : ℝ) ^ 3)
    linarith
  have hterm3 : (((P * (M₀W * (200 * r ^ 3 * (B₀ + m₁') * (B₀ + SB + 1))) : ℕ) : ℝ)) ≤
      4000 * T * A ^ 3 * (r : ℝ) ^ 3 * n ^ 2 := by
    have htake_m0_le : (((P * M₀W : ℕ) : ℝ)) ≤ T :=
      ((Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_of_pos_right _ hSB_pos)).trans hprod_bs'
    have hfac1 : ((B₀ + m₁' : ℕ) : ℝ) ≤ 2 * A * n := by
      push_cast; linarith
    have hfac2 : (((P * M₀W * (B₀ + SB + 1) : ℕ) : ℝ)) ≤ 3 * T * A * n := by
      have hEq2 : (((P * M₀W * (B₀ + SB + 1) : ℕ) : ℝ)) =
          (((P * M₀W : ℕ) : ℝ)) * (B₀ : ℝ) + (((P * M₀W * SB : ℕ) : ℝ)) +
          (((P * M₀W : ℕ) : ℝ)) := by push_cast; ring
      rw [hEq2]
      have hmul1 : (((P * M₀W : ℕ) : ℝ)) * (B₀ : ℝ) ≤ T * (A * n) :=
        mul_le_mul htake_m0_le hb0_le (Nat.cast_nonneg _) hT_nn
      have hAn1 : 1 ≤ A * n := by nlinarith
      have hTAn : T ≤ T * A * n := by
        have := le_mul_of_one_le_right hT_nn hAn1; linarith
      linarith
    have hEq : (((P * (M₀W * (200 * r ^ 3 * (B₀ + m₁') * (B₀ + SB + 1))) : ℕ) : ℝ)) =
        200 * (r : ℝ) ^ 3 * ((B₀ + m₁' : ℕ) : ℝ) * (((P * M₀W * (B₀ + SB + 1) : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hEq]
    have hmul := mul_le_mul hfac1 hfac2 (Nat.cast_nonneg _) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 200 * (r : ℝ) ^ 3)
    have hA23 : A ^ 2 ≤ A ^ 3 := by nlinarith
    have hstep := mul_le_mul_of_nonneg_left hA23
      (by positivity : 0 ≤ 1200 * T * (r : ℝ) ^ 3 * n ^ 2)
    linarith
  have hnat2 : wc ≤ P * (10 * N₂ * (B₀ + 1) * (B₁ + 1) * SB) +
      P * (200 * r ^ 3 * (N₂ + m₀') * (N₂ + (w + 1 + B₀ * SB) + 1)) +
      P * (M₀W * (200 * r ^ 3 * (B₀ + m₁') * (B₀ + SB + 1))) := by
    calc wc ≤ _ := hwc
      _ = _ := by ring
  have hwcR : (wc : ℝ) ≤ 40 * T * n + 2000 * T * A * (r : ℝ) ^ 3 * n ^ 2 +
      4000 * T * A ^ 3 * (r : ℝ) ^ 3 * n ^ 2 := by
    have hR : (wc : ℝ) ≤
        (((P * (10 * N₂ * (B₀ + 1) * (B₁ + 1) * SB) : ℕ) : ℝ)) +
        (((P * (200 * r ^ 3 * (N₂ + m₀') * (N₂ + (w + 1 + B₀ * SB) + 1)) : ℕ) : ℝ)) +
        (((P * (M₀W * (200 * r ^ 3 * (B₀ + m₁') * (B₀ + SB + 1))) : ℕ) : ℝ)) := by
      exact_mod_cast hnat2
    linarith
  have hr3_1 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr1
  have hA3_1 : (1 : ℝ) ≤ A ^ 3 := one_le_pow₀ hA1
  have hA13 : A ≤ A ^ 3 := by
    have hA2 : A ≤ A ^ 2 := by nlinarith only [hA1]
    have hA23 : A ^ 2 ≤ A ^ 3 := by nlinarith only [hA1, hA2]
    linarith only [hA2, hA23]
  have hn12 : n ≤ n ^ 2 := by nlinarith only [hn1]
  have h1 : T * n ≤ T * A ^ 3 * (r : ℝ) ^ 3 * n ^ 2 := by
    have hAr3 : 1 ≤ A ^ 3 * (r : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hA3_1 hr3_1
    have hm1 : n ≤ A ^ 3 * (r : ℝ) ^ 3 * n ^ 2 := by nlinarith only [hn1, hAr3, hn12]
    have hmul := mul_le_mul_of_nonneg_left hm1 hT_nn
    linarith only [hmul]
  have h2 : T * A * (r : ℝ) ^ 3 * n ^ 2 ≤ T * A ^ 3 * (r : ℝ) ^ 3 * n ^ 2 := by
    have hm2 : 0 ≤ T * (r : ℝ) ^ 3 * n ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hA13 hm2
    linarith only [hmul]
  have hTnn2 : (0 : ℝ) ≤ T * A ^ 3 * (r : ℝ) ^ 3 * n ^ 2 := by positivity
  linarith only [hwcR, h1, h2, hTnn2]

omit [DecidableEq V] in
/-- Clean wire-count bound for `swapAdjRand`: `Õ(n^{Δ(H) + 2})`. -/
lemma swapAdjRand_wireCount_le {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H : G.Subgraph} {π : List V}
    (hπ : IsVertOrdering H π) {d : ℕ} (hd : d + 1 < π.length)
    (ω : (swapAdjRand Δ n H π hd).Ω) :
    (wireCount ((swapAdjRand Δ n H π hd).circ ω) : ℝ) ≤
      (10000 : ℝ) * ((vertWordBits n + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
        (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (π.length + 3) *
        ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (Δ.delta H + 2) := by
  let w := vertWordBits n
  let bs := treeShape Δ n H π
  let bs' := treeShape Δ n H (swapAdj π d)
  let r := rLog n
  have hπ' : IsVertOrdering H (swapAdj π d) := isVertOrdering_swapAdj hπ hd
  have hd_bs : d + 1 < bs.length := by simpa [bs] using hd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast one_le_rLog n
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  let A : ℝ := 16 * goodBound G n * ((r : ℝ) ^ 2)
  have hA1 : (1 : ℝ) ≤ A := by
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
    dsimp only [A]; nlinarith
  have hw1 : (1 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ w + 1)
  have hplen1 : (1 : ℝ) ≤ ((π.length + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ π.length + 1)
  have hΔ_nn : (0 : ℝ) ≤ Δ.delta H := Δ.delta_nonneg' H
  have hnd : (1 : ℝ) ≤ (n : ℝ) ^ (Δ.delta H) := Real.one_le_rpow hn1 hΔ_nn
  -- Base Nat wire-count inequality from `mapAtDepth` + `swap2Rand_wireCount_le`
  let m₀' := branchCap Δ n H (swapAdj π d) ⟨d, by rw [swapAdj_length π hd]; omega⟩
  let m₁' := branchCap Δ n H (swapAdj π d) ⟨d + 1, by rw [swapAdj_length π hd]; omega⟩
  have hwc_nat :
      wireCount ((swapAdjRand Δ n H π hd).circ ω) ≤
        (bs.take d).prod * (
          10 * partSize Δ n π[d + 1] * (bs[d] + 1) * (bs[d + 1] + 1) * treeBits w (bs.drop (d +
            2)) +
          200 * r ^ 3 * (partSize Δ n π[d + 1] + m₀') *
            (partSize Δ n π[d + 1] + treeBits w (bs[d] :: bs.drop (d + 2)) + 1) +
          (m₀' * hashBuckets r) * (200 * r ^ 3 * (bs[d] + m₁') *
            (bs[d] + treeBits w (bs.drop (d + 2)) + 1))) := by
    change wireCount (castCircuit rfl _ _) ≤ _
    rw [wireCount_castCircuit]
    refine RandAC0.mapAtDepth_wireCount_le w d bs _ _ (fun ω' => ?_) ω
    rw [RandAC0.cast_circ, wireCount_castCircuit]
    exact swap2Rand_wireCount_le _ _ _ _ _ _ _ _ _ _ _ ω'
  have hpos_bs : ∀ b ∈ bs, 1 ≤ b := by
    intro b hb; dsimp only [bs] at hb; rw [treeShape_eq, List.mem_ofFn] at hb; obtain ⟨i, rfl⟩ := hb
    exact one_le_branchWidth Δ n H π i
  have hb0_pos : 1 ≤ bs[d] := hpos_bs _ (List.getElem_mem _)
  have hb1_pos : 1 ≤ bs[d + 1] := hpos_bs _ (List.getElem_mem _)
  have hbw_le : ∀ {π₀ : List V} (hπ₀ : IsVertOrdering H π₀) (i : Fin π₀.length),
      (branchWidth Δ n H π₀ i : ℝ) ≤ A * (n : ℝ) := by
    intro π₀ hπ₀ i
    rw [branchWidth_eq, hashBuckets_eq]
    push_cast
    have hbc := branchCap_le_real Δ n hn hπ₀ i
    have hφ1 := (lemma_6_12 Δ hπ₀ i).2
    have hrp : (n : ℝ) ^ (phiExp Δ H π₀ i) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 hφ1).trans_eq (Real.rpow_one _)
    have hbc' : (branchCap Δ n H π₀ i : ℝ) ≤ 2 * goodBound G n * (n : ℝ) := by nlinarith
    have hr2 : (0 : ℝ) ≤ 8 * (r : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hbc' hr2
    dsimp only [A]; linarith
  have hb0_le : (bs[d] : ℝ) ≤ A * (n : ℝ) := by
    have : bs[d] = branchWidth Δ n H π ⟨d, by omega⟩ := by simp [bs]
    rw [this]; exact hbw_le hπ _
  have hhb_pos : 0 < hashBuckets r := by
    rw [hashBuckets_eq]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (one_le_rLog n))
  have hm0'_le : (m₀' : ℝ) ≤ A * (n : ℝ) := by
    have h1 : m₀' ≤ branchWidth Δ n H (swapAdj π d) ⟨d, by rw [swapAdj_length π hd]; omega⟩ := by
      rw [branchWidth_eq]; exact Nat.le_mul_of_pos_right _ hhb_pos
    exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (hbw_le hπ' _)
  have hm1'_le : (m₁' : ℝ) ≤ A * (n : ℝ) := by
    have h1 : m₁' ≤ branchWidth Δ n H (swapAdj π d)
        ⟨d + 1, by rw [swapAdj_length π hd]; omega⟩ := by
      rw [branchWidth_eq]; exact Nat.le_mul_of_pos_right _ hhb_pos
    exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (hbw_le hπ' _)
  have hn2_le : (partSize Δ n π[d + 1] : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast partSize_le_n Δ hn π[d + 1]
  let P : ℕ := (bs.take d).prod
  let B₀ : ℕ := bs[d]
  let B₁ : ℕ := bs[d + 1]
  let SB : ℕ := treeBits w (bs.drop (d + 2))
  let N₂ : ℕ := partSize Δ n π[d + 1]
  let M₀W : ℕ := m₀' * hashBuckets r
  let T : ℝ := ((w + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) * A ^ π.length * (n : ℝ) ^ (Δ.delta H)
  have hT_nn : 0 ≤ T := by positivity
  have htake_le : (P : ℝ) ≤ A ^ π.length * (n : ℝ) ^ (Δ.delta H) := by
    have h1 := prod_take_treeShape_le Δ n hn hπ d (by omega)
    have hpow : A ^ d ≤ A ^ π.length := pow_le_pow_right₀ hA1 (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  have hprod_bs : (((P * B₀ * B₁ * SB : ℕ) : ℝ)) ≤ T := by
    have hsub_le := treeBits_le w (bs.drop (d + 2)) fun b hb => hpos_bs b (List.mem_of_mem_drop hb)
    have hlen_drop : (bs.drop (d + 2)).length ≤ π.length := by simp [bs]
    have hprod_eq : P * B₀ * B₁ * (bs.drop (d + 2)).prod = bs.prod := by
      have h1 : bs = bs.take d ++ (bs[d] :: bs[d + 1] :: bs.drop (d + 2)) := by
        rw [← list_drop_two_cons bs hd_bs, List.take_append_drop]
      conv_rhs => rw [h1]
      dsimp only [P, B₀, B₁]
      rw [List.prod_append, List.prod_cons, List.prod_cons]; ring
    have hnat : P * B₀ * B₁ * SB ≤ (w + 1) * (π.length + 1) * bs.prod := by
      calc P * B₀ * B₁ * SB
          ≤ P * B₀ * B₁ * ((w + 1) * ((bs.drop (d + 2)).length + 1) * (bs.drop (d + 2)).prod) :=
            Nat.mul_le_mul_left _ hsub_le
        _ = (w + 1) * ((bs.drop (d + 2)).length + 1) * (P * B₀ * B₁ * (bs.drop (d + 2)).prod) := by
            ring
        _ = (w + 1) * ((bs.drop (d + 2)).length + 1) * bs.prod := by rw [hprod_eq]
        _ ≤ (w + 1) * (π.length + 1) * bs.prod :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlen_drop 1))
    have hbs_prod : ((bs.prod : ℕ) : ℝ) ≤ A ^ π.length * (n : ℝ) ^ (Δ.delta H) := by
      have htake_all : bs.take π.length = bs := by simp [bs]
      have h := prod_take_treeShape_le Δ n hn hπ π.length le_rfl
      rwa [htake_all] at h
    calc (((P * B₀ * B₁ * SB : ℕ) : ℝ))
        ≤ ((w + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) * ((bs.prod : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ ≤ ((w + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) * (A ^ π.length * (n : ℝ) ^ (Δ.delta H)) :=
          mul_le_mul_of_nonneg_left hbs_prod (by positivity)
      _ = T := by dsimp only [T]; ring
  have hprod_bs' : (((P * M₀W * SB : ℕ) : ℝ)) ≤ T := by
    have hsub_le := treeBits_le w (bs.drop (d + 2)) fun b hb => hpos_bs b (List.mem_of_mem_drop hb)
    have hlen_drop : (bs.drop (d + 2)).length ≤ π.length := by simp [bs]
    have hprod_le_bs' : P * M₀W * (bs.drop (d + 2)).prod ≤ bs'.prod := by
      have hsp := treeShape_swapAdj_eq Δ n H π hd
      have hb2_pos : 1 ≤ m₁' * hashBuckets r := Nat.mul_pos (one_le_branchCap _ _ _ _ _) hhb_pos
      have hEq : bs'.prod = P * M₀W * (m₁' * hashBuckets r) * (bs.drop (d + 2)).prod := by
        change (treeShape Δ n H (swapAdj π d)).prod = _
        rw [hsp]
        dsimp only [P, M₀W, bs, m₀', m₁', r]
        rw [List.prod_append, List.prod_cons, List.prod_cons]
        rw [branchWidth_eq, branchWidth_eq]; ring
      rw [hEq]
      calc P * M₀W * (bs.drop (d + 2)).prod
          = P * M₀W * 1 * (bs.drop (d + 2)).prod := by ring
        _ ≤ P * M₀W * (m₁' * hashBuckets r) * (bs.drop (d + 2)).prod :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb2_pos)
    have hnat : P * M₀W * SB ≤ (w + 1) * (π.length + 1) * bs'.prod := by
      calc P * M₀W * SB
          ≤ P * M₀W * ((w + 1) * ((bs.drop (d + 2)).length + 1) * (bs.drop (d + 2)).prod) :=
            Nat.mul_le_mul_left _ hsub_le
        _ = (w + 1) * ((bs.drop (d + 2)).length + 1) * (P * M₀W * (bs.drop (d + 2)).prod) := by ring
        _ ≤ (w + 1) * (π.length + 1) * bs'.prod :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlen_drop 1)) hprod_le_bs'
    have hbs'_prod : ((bs'.prod : ℕ) : ℝ) ≤ A ^ π.length * (n : ℝ) ^ (Δ.delta H) := by
      have hlen' : (swapAdj π d).length = π.length := swapAdj_length π hd
      have htake_all : bs'.take (swapAdj π d).length = bs' := by simp [bs']
      have h := prod_take_treeShape_le Δ n hn hπ' (swapAdj π d).length le_rfl
      rw [htake_all, hlen'] at h
      exact h
    calc (((P * M₀W * SB : ℕ) : ℝ))
        ≤ ((w + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) * ((bs'.prod : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ ≤ ((w + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) * (A ^ π.length * (n : ℝ) ^ (Δ.delta H)) :=
          mul_le_mul_of_nonneg_left hbs'_prod (by positivity)
      _ = T := by dsimp only [T]; ring
  have htake_T : (P : ℝ) ≤ T := by
    dsimp only [T]
    have h1 : (1 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) := by nlinarith
    calc (P : ℝ) ≤ A ^ π.length * (n : ℝ) ^ (Δ.delta H) := htake_le
      _ ≤ (((w + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ)) *
            (A ^ π.length * (n : ℝ) ^ (Δ.delta H)) := le_mul_of_one_le_left (by positivity) h1
      _ = _ := by ring
  have htake_w_T : (((P * (w + 1) : ℕ) : ℝ)) ≤ T := by
    push_cast; dsimp only [T]
    calc (P : ℝ) * ((w : ℝ) + 1)
        ≤ (A ^ π.length * (n : ℝ) ^ (Δ.delta H)) * ((w + 1 : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul_of_nonneg_right htake_le (by positivity)
      _ ≤ ((π.length + 1 : ℕ) : ℝ) *
            ((A ^ π.length * (n : ℝ) ^ (Δ.delta H)) * ((w + 1 : ℕ) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) hplen1
      _ = _ := by ring
  have hcomb := swapAdjRand_wireCount_combine (wc := wireCount ((swapAdjRand Δ n H π hd).circ ω))
    (P := P) (B₀ := B₀) (B₁ := B₁) (SB := SB) (N₂ := N₂) (M₀W := M₀W)
    (m₀' := m₀') (m₁' := m₁') (w := w) (r := r) (n := (n : ℝ)) (A := A) (T := T)
    hn1 hr1 hA1 hT_nn hb0_pos hb1_pos (treeBits_pos w _)
    hn2_le hb0_le hm0'_le hm1'_le htake_T htake_w_T hprod_bs hprod_bs' hwc_nat
  have hrpow_add : (n : ℝ) ^ (Δ.delta H) * (n : ℝ) ^ 2 = (n : ℝ) ^ (Δ.delta H + 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.rpow_add hn_pos, Real.rpow_two]
  have hT_expand : 10000 * T * A ^ 3 * (r : ℝ) ^ 3 * (n : ℝ) ^ 2 =
      10000 * ((w + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
        A ^ (π.length + 3) * (r : ℝ) ^ 3 * (n : ℝ) ^ (Δ.delta H + 2) := by
    dsimp only [T]
    rw [pow_add, ← hrpow_add]; ring
  linarith

/-- Failure probability of `swapAdjRand` on any valid tree `T(H, π)` over a `goodBound G n`-good
host graph `X`: at most `Õ(n^{Δ(H) + 2}) · (1/2)^{rLog n}`! -/
theorem swapAdjRand_failProb_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H : G.Subgraph} {π : List V}
    (hπ : IsVertOrdering H π) {d : ℕ} (hd : d + 1 < π.length)
    (X : HostGraph G Δ n) (hGood : IsGoodGraph Δ n (goodBound G n) X)
    (t : Fin (treeBits (vertWordBits n) (treeShape Δ n H π)) → Bool)
    (ht : ValidTree X H π t) :
    (swapAdjRand Δ n H π hd).failProb t (ValidTree X H (swapAdj π d)) ≤
      (100 : ℝ) * (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (π.length + 2) *
        (n : ℝ) ^ (Δ.delta H + 2) * (1 / 2 : ℝ) ^ (rLog n) := by
  classical
  let w := vertWordBits n
  let bs := treeShape Δ n H π
  let r := rLog n
  have hπ' : IsVertOrdering H (swapAdj π d) := isVertOrdering_swapAdj hπ hd
  have hd_bs : d + 1 < bs.length := by simpa [bs] using hd
  have hdrop_bs : bs.drop d = bs[d] :: bs[d + 1] :: bs.drop (d + 2) :=
    list_drop_two_cons bs hd_bs
  have hdrop_π : π.drop d = π[d] :: π[d + 1] :: π.drop (d + 2) := list_drop_two_cons π hd
  let m₀' := branchCap Δ n H (swapAdj π d) ⟨d, by rw [swapAdj_length π hd]; omega⟩
  let m₁' := branchCap Δ n H (swapAdj π d) ⟨d + 1, by rw [swapAdj_length π hd]; omega⟩
  have hm₀ : 0 < m₀' := one_le_branchCap _ _ _ _ _
  have hm₁ : 0 < m₁' := one_le_branchCap _ _ _ _ _
  have hr : 1 ≤ r := one_le_rLog n
  let bsOut : List ℕ := m₀' * hashBuckets r :: m₁' * hashBuckets r :: bs.drop (d + 2)
  let remOut : List V := π[d + 1] :: π[d] :: π.drop (d + 2)
  let subR : RandAC0 (treeBits w (bs.drop d)) (treeBits w bsOut) :=
    (swap2Rand w bs[d] bs[d + 1] (partSize Δ n π[d + 1]) m₀' m₁' r (bs.drop (d + 2))
      hm₀ hm₁ hr).cast (by rw [hdrop_bs]) rfl
  have hshape : bs.take d ++ bsOut = treeShape Δ n H (swapAdj π d) :=
    (treeShape_swapAdj_eq Δ n H π hd).symm
  have hrem_eq : π.take d ++ remOut = swapAdj π d := (swapAdj_split π hd).symm
  -- Rewrite outer `cast` away
  have hcast :
      (swapAdjRand Δ n H π hd).failProb t (ValidTree X H (swapAdj π d)) =
      (subR.mapAtDepth w d bs bsOut).failProb t
        (ValidSubtree X H w (fun _ => none) (π.take d ++ remOut) (bs.take d ++ bsOut)) := by
    have htr : ∀ (p₁ p₂ : List V) (hp : p₁ = p₂) (sh₁ sh₂ : List ℕ) (hsh : sh₁ = sh₂)
        (u : Fin (treeBits w sh₁) → Bool),
        ValidSubtree X H w (fun _ => none) p₂ sh₂
          (fun idx => u (Fin.cast (congrArg (treeBits w) hsh).symm idx)) ↔
        ValidSubtree X H w (fun _ => none) p₁ sh₁ u := by
      rintro p₁ _ rfl sh₁ _ rfl u; rfl
    change ∑ ω, (if ValidTree X H (swapAdj π d) (ac0Eval
        (castCircuit rfl (congrArg (treeBits w) hshape) ((subR.mapAtDepth w d bs bsOut).circ ω)) t)
        then (0 : ℝ) else ((subR.mapAtDepth w d bs bsOut).μ ω).toReal) = _
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : ValidTree X H (swapAdj π d) (ac0Eval (castCircuit rfl
        (congrArg (treeBits w) hshape) ((subR.mapAtDepth w d bs bsOut).circ ω)) t) ↔
        ValidSubtree X H w (fun _ => none) (π.take d ++ remOut) (bs.take d ++ bsOut)
          (ac0Eval ((subR.mapAtDepth w d bs bsOut).circ ω) t) := by
      rw [validTree_iff]
      have hce : ac0Eval (castCircuit rfl (congrArg (treeBits w) hshape)
          ((subR.mapAtDepth w d bs bsOut).circ ω)) t =
          fun idx => ac0Eval ((subR.mapAtDepth w d bs bsOut).circ ω) t
            (Fin.cast (congrArg (treeBits w) hshape).symm idx) := by
        funext idx; rw [eval_castCircuit]; rfl
      rw [hce]
      exact htr _ _ hrem_eq _ _ hshape _
    rw [if_congr hiff rfl rfl]
  rw [hcast]
  -- All-false preservation for `subR`
  have hnull : ∀ u : Fin (treeBits w (bs.drop d)) → Bool,
      (∀ k, u k = false) → ∀ ω k, ac0Eval (subR.circ ω) u k = false := by
    intro u hu ω k
    dsimp only [subR]
    rw [RandAC0.cast_circ, eval_castCircuit]
    exact swap2Rand_allFalse w bs[d] bs[d + 1] (partSize Δ n π[d + 1]) m₀' m₁' r
      (bs.drop (d + 2)) hm₀ hm₁ hr _ (fun j => hu _) ω k
  -- Per-subtree error bound `ε` for `subR`
  let ε : ℝ := (3 * (m₀' : ℝ) + ((m₀' * hashBuckets r : ℕ) : ℝ) * (3 * (m₁' : ℝ))) *
    (1 / 2 : ℝ) ^ r
  have hstep : ∀ (ρ' : PartialAssign Δ n) (u : Fin (treeBits w (bs.drop d)) → Bool),
      (∀ v : V, ρ' v ≠ none ↔ (fun _ : V => none : PartialAssign Δ n) v ≠ none ∨ v ∈ π.take d) →
      ValidSubtree X H w ρ' (π.drop d) (bs.drop d) u →
      subR.failProb u (fun out =>
        treeRootWord out = treeRootWord u ∧
        ValidSubtree X H w ρ' remOut bsOut out) ≤ ε := by
    intro ρ' u hsupp hu
    have hsupp_clean : ∀ v : V, ρ' v ≠ none ↔ v ∈ π.take d := fun v => by simpa using hsupp v
    have hsupp_swap : ∀ v : V, ρ' v ≠ none ↔ v ∈ (swapAdj π d).take d := fun v =>
      (hsupp_clean v).trans (swapAdj_take_eq π hd (by omega) v).symm
    have hne : π[d] ≠ π[d + 1] := fun hEq => by
      have := (List.Nodup.getElem_inj_iff hπ.1).mp hEq; omega
    have hv1H : π[d] ∈ H.verts := (hπ.2 π[d]).mp (List.getElem_mem (by omega))
    have hnot_in_take : ∀ {k : ℕ} (hk : k < π.length), d ≤ k → π[k] ∉ π.take d := by
      intro k hk hdk hmem
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      have hj_d : j < d := by have := List.length_take_le d π; omega
      have hget : (π.take d)[j] = π[j] := List.getElem_take
      rw [hget] at hj_eq
      have := (List.Nodup.getElem_inj_iff hπ.1).mp hj_eq; omega
    have hnone1 : ρ' π[d] = none := by
      by_contra hne'; exact hnot_in_take (by omega) le_rfl ((hsupp_clean _).mp hne')
    have hnone2 : ρ' π[d + 1] = none := by
      by_contra hne'; exact hnot_in_take hd (by omega) ((hsupp_clean _).mp hne')
    -- Cast `u` along `hdrop_bs`
    let u' : Fin (treeBits w (bs[d] :: bs[d + 1] :: bs.drop (d + 2))) → Bool :=
      fun idx => u (Fin.cast (congrArg (treeBits w) hdrop_bs.symm) idx)
    have hu' : ValidSubtree X H w ρ' (π[d] :: π[d + 1] :: π.drop (d + 2))
        (bs[d] :: bs[d + 1] :: bs.drop (d + 2)) u' := by
      have htr : ∀ (sh₁ sh₂ : List ℕ) (hsh : sh₁ = sh₂) (v : Fin (treeBits w sh₁) → Bool),
          ValidSubtree X H w ρ' (π[d] :: π[d + 1] :: π.drop (d + 2)) sh₁ v →
          ValidSubtree X H w ρ' (π[d] :: π[d + 1] :: π.drop (d + 2)) sh₂
            (fun idx => v (Fin.cast (congrArg (treeBits w) hsh.symm) idx)) := by
        rintro sh₁ _ rfl v hv; exact hv
      rw [hdrop_π] at hu
      exact htr _ _ hdrop_bs u hu
    have hroot_u' : treeRootWord u' = treeRootWord u := by
      have htr : ∀ (sh₁ sh₂ : List ℕ) (hsh : sh₁ = sh₂) (v : Fin (treeBits w sh₁) → Bool),
          treeRootWord (fun idx => v (Fin.cast (congrArg (treeBits w) hsh.symm) idx)) =
            treeRootWord v := by
        rintro sh₁ _ rfl v; rfl
      exact htr _ _ hdrop_bs u
    have hsubR_eq :
        subR.failProb u (fun out =>
          treeRootWord out = treeRootWord u ∧ ValidSubtree X H w ρ' remOut bsOut out) =
        (swap2Rand w bs[d] bs[d + 1] (partSize Δ n π[d + 1]) m₀' m₁' r (bs.drop (d + 2))
          hm₀ hm₁ hr).failProb u' (fun out =>
            treeRootWord out = treeRootWord u' ∧ ValidSubtree X H w ρ' remOut bsOut out) := by
      dsimp only [subR]
      rw [RandAC0.cast_failProb]
      simp only [RandAC0.failProb_eq]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hev : ac0Eval (castCircuit (by rw [hdrop_bs]) rfl
          ((swap2Rand w bs[d] bs[d + 1] (partSize Δ n π[d + 1]) m₀' m₁' r (bs.drop (d + 2))
            hm₀ hm₁ hr).circ ω)) u =
          ac0Eval ((swap2Rand w bs[d] bs[d + 1] (partSize Δ n π[d + 1]) m₀' m₁' r (bs.drop (d + 2))
            hm₀ hm₁ hr).circ ω) u' := by
        funext idx; rw [eval_castCircuit]; rfl
      rw [hev, hroot_u']
    rw [hsubR_eq]
    -- Apply 3-stage union bound to `swap2Rand`!
    let s0 := RandAC0.det (swap2DetCircuit w bs[d] bs[d + 1] (partSize Δ n π[d + 1])
      (bs.drop (d + 2)))
    let s1 := RandAC0.hashChildren w (partSize Δ n π[d + 1]) m₀' r (bs[d] :: bs.drop (d + 2)) hm₀ hr
    let s2 := (RandAC0.hashChildren w bs[d] m₁' r (bs.drop (d + 2)) hm₁ hr).mapAtDepth
      w 1 (m₀' * hashBuckets r :: bs[d] :: bs.drop (d + 2))
      (m₁' * hashBuckets r :: bs.drop (d + 2))
    have h0_err : s0.failProb u' (fun y =>
        treeRootWord y = treeRootWord u' ∧
        ValidSubtree X H w ρ' remOut (partSize Δ n π[d + 1] :: bs[d] :: bs.drop (d + 2)) y) ≤ 0 :=
      (RandAC0.det_failProb _ _ _ (eval_swap2DetCircuit_valid hn hne hv1H hnone1 hnone2 hu')).le
    have hswap_get_d : (swapAdj π d)[d]'(by rw [swapAdj_length π hd]; omega) = π[d + 1] := by
      have hsp := swapAdj_split π hd
      have htl : (π.take d).length = d := List.length_take_of_le (by omega)
      simp only [hsp]
      rw [List.getElem_append_right (by omega)]; simp [htl]
    have hswap_get_d1 : (swapAdj π d)[d + 1]'(by rw [swapAdj_length π hd]; omega) = π[d] := by
      have hsp := swapAdj_split π hd
      have htl : (π.take d).length = d := List.length_take_of_le (by omega)
      simp only [hsp]
      rw [List.getElem_append_right (by omega)]
      simp [htl]
    have h1_err : ∀ y,
        (treeRootWord y = treeRootWord u' ∧
         ValidSubtree X H w ρ' remOut (partSize Δ n π[d + 1] :: bs[d] :: bs.drop (d + 2)) y) →
        s1.failProb y (fun z =>
          treeRootWord z = treeRootWord u' ∧
          ValidSubtree X H w ρ' remOut (m₀' * hashBuckets r :: bs[d] :: bs.drop (d + 2)) z) ≤
          3 * (m₀' : ℝ) * (1 / 2 : ℝ) ^ r := by
      rintro y ⟨hry, hvy⟩
      have hcard : (Finset.univ.filter fun i : Fin (partSize Δ n π[d + 1]) =>
          treeChild y i ⟨0, treeBits_pos w (bs[d] :: bs.drop (d + 2))⟩ = true).card ≤ m₀' := by
        have h1 := validSubtree_card_children_le hvy
        have h2 := card_extending_le_branchCap hGood hπ' (d := d)
          (by rw [swapAdj_length π hd]; omega) hsupp_swap
        rw [hswap_get_d] at h2
        exact h1.trans h2
      refine (RandAC0.failProb_mono s1 y fun z hz => ?_).trans
        (RandAC0.hashChildren_failProb_le hm₀ hr y hvy.1 hcard)
      rcases hz with ⟨hok', hrz, loc, _, hval, hsurj⟩
      exact ⟨hrz.trans hry, validSubtree_of_hashChildren hvy hok' hrz loc hval hsurj⟩
    have h2_err : ∀ z,
        (treeRootWord z = treeRootWord u' ∧
         ValidSubtree X H w ρ' remOut (m₀' * hashBuckets r :: bs[d] :: bs.drop (d + 2)) z) →
        s2.failProb z (fun out =>
          treeRootWord out = treeRootWord u' ∧ ValidSubtree X H w ρ' remOut bsOut out) ≤
          ((m₀' * hashBuckets r : ℕ) : ℝ) * (3 * (m₁' : ℝ) * (1 / 2 : ℝ) ^ r) := by
      rintro z ⟨hrz, hvz⟩
      have hmap := RandAC0.mapAtDepth_validSubtree_failProb_le
        (X := X) (H := H) (w := w) (d := 1)
        (bs := m₀' * hashBuckets r :: bs[d] :: bs.drop (d + 2))
        (bsOut := m₁' * hashBuckets r :: bs.drop (d + 2))
        (rem := remOut) (remOut := π[d] :: π.drop (d + 2))
        (by simp [remOut]) (by simp)
        (RandAC0.hashChildren w bs[d] m₁' r (bs.drop (d + 2)) hm₁ hr)
        (RandAC0.hashChildren_allFalse w bs[d] m₁' r (bs.drop (d + 2)) hm₁ hr)
        (ε := 3 * (m₁' : ℝ) * (1 / 2 : ℝ) ^ r) (by positivity) hvz
        (fun ρ'' sub hsupp'' hsub => by
          have hsupp_d1 : ∀ v : V, ρ'' v ≠ none ↔ v ∈ (swapAdj π d).take (d + 1) := by
            intro v
            rw [hsupp'' v, hsupp_swap v]
            have htake_d1 : (swapAdj π d).take (d + 1) = (swapAdj π d).take d ++ [π[d + 1]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem (by rw [swapAdj_length π hd]; omega),
                Option.toList_some, hswap_get_d]
            rw [htake_d1]; simp [remOut]
          have hcard : (Finset.univ.filter fun i : Fin bs[d] =>
              treeChild sub i ⟨0, treeBits_pos w (bs.drop (d + 2))⟩ = true).card ≤ m₁' := by
            have h1 := validSubtree_card_children_le hsub
            have h2 := card_extending_le_branchCap hGood hπ' (d := d + 1)
              (by rw [swapAdj_length π hd]; omega) hsupp_d1
            rw [hswap_get_d1] at h2
            exact h1.trans h2
          refine (RandAC0.failProb_mono _ sub fun out hout => ?_).trans
            (RandAC0.hashChildren_failProb_le hm₁ hr sub hsub.1 hcard)
          rcases hout with ⟨hok', hro, loc, _, hval, hsurj⟩
          exact ⟨hro, validSubtree_of_hashChildren hsub hok' hro loc hval hsurj⟩)
      have hmap' : s2.failProb z (fun out =>
          treeRootWord out = treeRootWord z ∧ ValidSubtree X H w ρ' remOut bsOut out) ≤
          ((m₀' * hashBuckets r : ℕ) : ℝ) * (3 * (m₁' : ℝ) * (1 / 2 : ℝ) ^ r) := by
        simpa [s2, List.take, List.prod_cons, List.prod_nil, remOut, bsOut] using hmap
      exact (RandAC0.failProb_mono s2 z fun out ⟨ho1, ho2⟩ => ⟨ho1.trans hrz, ho2⟩).trans hmap'
    have h01 := RandAC0.comp_failProb_le s1 s0 u' _ _ (by positivity) h0_err h1_err
    have h012 := RandAC0.comp_failProb_le s2 (s1.comp s0) u' _ _ (by positivity) h01 h2_err
    exact h012.trans_eq (by ring)
  -- Apply `RandAC0.mapAtDepth_validSubtree_failProb_le` at depth `d`!
  have hmap := RandAC0.mapAtDepth_validSubtree_failProb_le
    (X := X) (H := H) (w := w) (d := d) (bs := bs) (bsOut := bsOut)
    (rem := π) (remOut := remOut) (by omega) (by omega) subR hnull
    (ε := ε) (by positivity) ht hstep
  have hmain : (subR.mapAtDepth w d bs bsOut).failProb t
      (ValidSubtree X H w (fun _ => none) (π.take d ++ remOut) (bs.take d ++ bsOut)) ≤
      (((bs.take d).prod : ℕ) : ℝ) * ε :=
    (RandAC0.failProb_mono _ t fun out hout => hout.2).trans hmap
  -- Final algebraic simplification: `((bs.take d).prod) * ε ≤ 100 * A^{π.length + 2} * n^{Δ(H)+2} *
  -- (1/2)^r`
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  let A : ℝ := 16 * goodBound G n * ((r : ℝ) ^ 2)
  have hA1 : (1 : ℝ) ≤ A := by
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
    dsimp only [A]; nlinarith only [hgb1, hr2]
  have htake_le : (((bs.take d).prod : ℕ) : ℝ) ≤ A ^ π.length * (n : ℝ) ^ (Δ.delta H) := by
    have h1 := prod_take_treeShape_le Δ n hn hπ d (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 (by omega)) (by positivity))
  have hm_le : ∀ (i : Fin (swapAdj π d).length),
      (branchCap Δ n H (swapAdj π d) i : ℝ) ≤ 2 * goodBound G n * (n : ℝ) := fun i => by
    have h1 := branchCap_le_real Δ n hn hπ' i
    have hrp : (n : ℝ) ^ (phiExp Δ H (swapAdj π d) i) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (lemma_6_12 Δ hπ' i).2).trans_eq (Real.rpow_one _)
    nlinarith only [h1, hrp, hgb1]
  have hm₀_le : (m₀' : ℝ) ≤ A * (n : ℝ) := by
    have h1 := hm_le ⟨d, by rw [swapAdj_length π hd]; omega⟩
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
    dsimp only [A]; nlinarith only [h1, hr2, hgb1, hn1]
  have hm₁_le : (m₁' : ℝ) ≤ A * (n : ℝ) := by
    have h1 := hm_le ⟨d + 1, by rw [swapAdj_length π hd]; omega⟩
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
    dsimp only [A]; nlinarith only [h1, hr2, hgb1, hn1]
  have hm₀w_le : ((m₀' * hashBuckets r : ℕ) : ℝ) ≤ A * (n : ℝ) := by
    have h1 := hm_le ⟨d, by rw [swapAdj_length π hd]; omega⟩
    rw [hashBuckets_eq]; push_cast
    have hr2 : (0 : ℝ) ≤ 8 * (r : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1 hr2
    dsimp only [A]; linarith only [hmul]
  have hε_le : ε ≤ 100 * A ^ 2 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ r := by
    dsimp only [ε]
    have h1 : (m₀' : ℝ) ≤ A ^ 2 * (n : ℝ) ^ 2 := by
      have hAn1 : (1 : ℝ) ≤ A * (n : ℝ) := by nlinarith only [hA1, hn1]
      nlinarith only [hm₀_le, hAn1]
    have h2 : ((m₀' * hashBuckets r : ℕ) : ℝ) * (m₁' : ℝ) ≤ A ^ 2 * (n : ℝ) ^ 2 := by
      have hm := mul_le_mul hm₀w_le hm₁_le (Nat.cast_nonneg _) (by positivity)
      linarith only [hm]
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
    have hAn2_nn : (0 : ℝ) ≤ A ^ 2 * (n : ℝ) ^ 2 := by positivity
    have hcoeff : 3 * (m₀' : ℝ) + ((m₀' * hashBuckets r : ℕ) : ℝ) * (3 * (m₁' : ℝ)) ≤
        100 * A ^ 2 * (n : ℝ) ^ 2 := by linarith only [h1, h2, hAn2_nn]
    exact mul_le_mul_of_nonneg_right hcoeff hpow_nn
  have hmul := mul_le_mul htake_le hε_le (by positivity) (by positivity)
  have hrpow_add : (n : ℝ) ^ (Δ.delta H) * (n : ℝ) ^ 2 = (n : ℝ) ^ (Δ.delta H + 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.rpow_add hn_pos, Real.rpow_two]
  have hEq : (A ^ π.length * (n : ℝ) ^ (Δ.delta H)) *
      (100 * A ^ 2 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ r) =
      100 * A ^ (π.length + 2) * (n : ℝ) ^ (Δ.delta H + 2) * (1 / 2 : ℝ) ^ r := by
    rw [pow_add, ← hrpow_add]; ring
  exact hmain.trans (hmul.trans_eq hEq)

end SwapAdjRand

/-! ### Part 3: Bubble Sort Decomposition and Lemma 6.14 (`reorderRand`, `lemma_6_14`) -/

section Lemma614

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Apply a list of adjacent swap indices sequentially from left to right. -/
def applySwaps (π : List V) : List ℕ → List V
  | [] => π
  | d :: ds => applySwaps (swapAdj π d) ds

/-- All indices in `ds` are valid adjacent swaps (`d + 1 < π.length`). -/
def ValidSwaps (len : ℕ) (ds : List ℕ) : Prop :=
  ∀ d ∈ ds, d + 1 < len

omit [Fintype V] [DecidableEq V] in
private lemma applySwaps_length (π : List V) (ds : List ℕ) (hv : ValidSwaps π.length ds) :
    (applySwaps π ds).length = π.length := by
  induction ds generalizing π with
  | nil => rfl
  | cons d ds ih =>
    have hd : d + 1 < π.length := hv d List.mem_cons_self
    have hlen : (swapAdj π d).length = π.length := swapAdj_length π hd
    rw [applySwaps, ih (swapAdj π d) (fun d' hd' => hlen.symm ▸ hv d' (List.mem_cons_of_mem d hd')),
      hlen]

omit [Fintype V] [DecidableEq V] in
private lemma applySwaps_append (π : List V) (ds₁ ds₂ : List ℕ) :
    applySwaps π (ds₁ ++ ds₂) = applySwaps (applySwaps π ds₁) ds₂ := by
  induction ds₁ generalizing π with
  | nil => rfl
  | cons d ds₁ ih => exact ih (swapAdj π d)

omit [Fintype V] [DecidableEq V] in
private lemma swapAdj_cons_succ (a : V) (π : List V) (d : ℕ) :
    swapAdj (a :: π) (d + 1) = a :: swapAdj π d := by
  simp [swapAdj_eq]

omit [Fintype V] [DecidableEq V] in
private lemma applySwaps_cons_map_succ (a : V) (π : List V) (ds : List ℕ) :
    applySwaps (a :: π) (ds.map (· + 1)) = a :: applySwaps π ds := by
  induction ds generalizing π with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, applySwaps, swapAdj_cons_succ]
    exact ih (swapAdj π d)

omit [Fintype V] [DecidableEq V] in
/-- Bubble element at index `k` (`k < π.length`) to the front using `k` adjacent swaps! -/
private lemma exists_bubble_to_front (π : List V) {k : ℕ} (hk : k < π.length) :
    ∃ (ds : List ℕ) (rest : List V),
      ValidSwaps π.length ds ∧ ds.length = k ∧
      applySwaps π ds = π[k] :: rest ∧ List.Perm (π[k] :: rest) π := by
  induction k generalizing π with
  | zero =>
    cases π with
    | nil => simp at hk
    | cons a rest => exact ⟨[], rest, fun _ h => by simp at h, rfl, rfl, List.Perm.refl _⟩
  | succ k ih =>
    cases π with
    | nil => simp at hk
    | cons a rest =>
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      obtain ⟨ds', rest', hv', hlen', happ', hperm'⟩ := ih rest hk'
      let ds := ds'.map (· + 1) ++ [0]
      have hv : ValidSwaps (a :: rest).length ds := by
        intro d hd
        simp only [ds, List.mem_append, List.mem_map, List.mem_singleton] at hd
        rcases hd with ⟨d', hd', rfl⟩ | rfl
        · have := hv' d' hd'; simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
      have hlen : ds.length = k + 1 := by simp [ds, hlen']
      have hstep1 : applySwaps (a :: rest) (ds'.map (· + 1)) = a :: rest[k] :: rest' := by
        rw [applySwaps_cons_map_succ, happ']
      have happ : applySwaps (a :: rest) ds = rest[k] :: a :: rest' := by
        rw [applySwaps_append, hstep1]
        simp [applySwaps, swapAdj_eq]
      have hperm : List.Perm (rest[k] :: a :: rest') (a :: rest) :=
        (List.Perm.swap a rest[k] rest').trans (List.Perm.cons a hperm')
      exact ⟨ds, a :: rest', hv, hlen, happ, hperm⟩

omit [Fintype V] [DecidableEq V] in
/-- **Bubble-sort permutation decomposition**: any two permutations `π, π'` can be connected by a
sequence of at most `π.length ^ 2` valid adjacent swaps! -/
theorem exists_swapAdj_chain {π π' : List V} (hperm : List.Perm π π') :
    ∃ ds : List ℕ, ValidSwaps π.length ds ∧ ds.length ≤ π.length ^ 2 ∧ applySwaps π ds = π' := by
  induction π' generalizing π with
  | nil =>
    have hnil : π = [] := hperm.eq_nil
    subst hnil
    exact ⟨[], fun _ h => by simp at h, by simp, rfl⟩
  | cons a rest' ih =>
    have ha_mem : a ∈ π := hperm.mem_iff.mpr List.mem_cons_self
    obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ha_mem
    obtain ⟨ds₁, rest, hv₁, hlen₁, happ₁, hperm₁⟩ := exists_bubble_to_front π hk
    rw [hka] at happ₁ hperm₁
    have hperm_rest : List.Perm rest rest' :=
      (hperm₁.trans hperm).cons_inv
    obtain ⟨ds₂, hv₂, hlen₂, happ₂⟩ := ih hperm_rest
    let ds := ds₁ ++ ds₂.map (· + 1)
    have hrest_len : rest.length + 1 = π.length := by
      have := hperm₁.length_eq; simpa using this
    have hv : ValidSwaps π.length ds := by
      intro d hd
      simp only [ds, List.mem_append, List.mem_map] at hd
      rcases hd with h1 | ⟨d', hd', rfl⟩
      · exact hv₁ d h1
      · have := hv₂ d' hd'; omega
    have hlen : ds.length ≤ π.length ^ 2 := by
      simp only [ds, List.length_append, List.length_map, hlen₁]
      have h1 : k ≤ rest.length := by omega
      have h2 : rest.length + rest.length ^ 2 ≤ (rest.length + 1) ^ 2 := by nlinarith
      rw [← hrest_len]; omega
    have happ : applySwaps π ds = a :: rest' := by
      rw [applySwaps_append, happ₁, applySwaps_cons_map_succ, happ₂]
    exact ⟨ds, hv, hlen, happ⟩

/-- Compose `swapAdjRand` sequentially along a list of valid swap indices `ds`. -/
noncomputable def applySwapsRand {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) :
    (π : List V) → (ds : List ℕ) → ValidSwaps π.length ds →
    RandAC0 (treeBits (vertWordBits n) (treeShape Δ n H π))
      (treeBits (vertWordBits n) (treeShape Δ n H (applySwaps π ds)))
  | _, [], _ => RandAC0.det (Circuit.wiring Unbounded.signature id)
  | π, d :: ds, hv =>
      have hd : d + 1 < π.length := hv d List.mem_cons_self
      have hlen : (swapAdj π d).length = π.length := swapAdj_length π hd
      let s1 := swapAdjRand Δ n H π hd
      let s2 := applySwapsRand Δ n H (swapAdj π d) ds
        (fun d' hd' => hlen.symm ▸ hv d' (List.mem_cons_of_mem d hd'))
      s2.comp s1

private lemma applySwapsRand_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H : G.Subgraph}
    (π : List V) (hπ : IsVertOrdering H π) (ds : List ℕ) (hv : ValidSwaps π.length ds) :
    (∀ ω, ((applySwapsRand Δ n H π ds hv).circ ω).depth ≤ 16 * ds.length) ∧
    (∀ ω, (wireCount ((applySwapsRand Δ n H π ds hv).circ ω) : ℝ) ≤
      (ds.length : ℝ) * (10000 * ((vertWordBits n + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
        (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (π.length + 3) *
        ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (Δ.delta H + 2))) ∧
    (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
      ∀ t, ValidTree X H π t →
      (applySwapsRand Δ n H π ds hv).failProb t (ValidTree X H (applySwaps π ds)) ≤
        (ds.length : ℝ) * (100 * (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (π.length + 2) *
          (n : ℝ) ^ (Δ.delta H + 2) * (1 / 2 : ℝ) ^ (rLog n))) := by
  induction ds generalizing π with
  | nil =>
    refine ⟨fun _ => ?_, fun _ => ?_, fun X _ t ht => ?_⟩
    · change (Circuit.wiring Unbounded.signature id).depth ≤ 0
      rw [depth_wiring_eq_zero]
    · change (wireCount (Circuit.wiring Unbounded.signature id) : ℝ) ≤ _
      rw [wireCount_wiring]; simp
    · change (RandAC0.det (Circuit.wiring Unbounded.signature id)).failProb t (ValidTree X H π) ≤ _
      rw [RandAC0.det_failProb _ t _ (by simpa [ac0Eval_eq, Circuit.eval_wiring] using ht)]
      simp
  | cons d ds ih =>
    have hd : d + 1 < π.length := hv d List.mem_cons_self
    have hlen : (swapAdj π d).length = π.length := swapAdj_length π hd
    have hπ' : IsVertOrdering H (swapAdj π d) := isVertOrdering_swapAdj hπ hd
    obtain ⟨ihD, ihW, ihE⟩ := ih (swapAdj π d) hπ'
      (fun d' hd' => hlen.symm ▸ hv d' (List.mem_cons_of_mem d hd'))
    refine ⟨fun ω => ?_, fun ω => ?_, fun X hGood t ht => ?_⟩
    · have h := RandAC0.comp_depth_le (applySwapsRand Δ n H (swapAdj π d) ds _)
        (swapAdjRand Δ n H π _) (swapAdjRand_depth_le Δ n H π _) ihD ω
      exact h.trans (by simp only [List.length_cons]; omega)
    · have h1 := swapAdjRand_wireCount_le Δ n hn hπ hd ω.1
      have h2 := (ihW ω.2).trans_eq (by rw [hlen])
      have hcomp : wireCount ((applySwapsRand Δ n H π (d :: ds) hv).circ ω) =
          wireCount ((swapAdjRand Δ n H π hd).circ ω.1) +
          wireCount ((applySwapsRand Δ n H (swapAdj π d) ds _).circ ω.2) :=
        wireCount_comp _ _
      rw [hcomp, Nat.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · dsimp only [applySwapsRand, applySwaps]
      have h1 := swapAdjRand_failProb_le Δ n hn hπ hd X hGood t ht
      have h2 : ∀ y, ValidTree X H (swapAdj π d) y →
          (applySwapsRand Δ n H (swapAdj π d) ds _).failProb y
            (ValidTree X H (applySwaps (swapAdj π d) ds)) ≤
          (ds.length : ℝ) * (100 * (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (π.length + 2) *
            (n : ℝ) ^ (Δ.delta H + 2) * (1 / 2 : ℝ) ^ (rLog n)) :=
        fun y hy => (ihE X hGood y hy).trans_eq (by rw [hlen])
      have hgb0 : (0 : ℝ) ≤ goodBound G n := by linarith [goodBound_ge_one G n]
      have hc := RandAC0.comp_failProb_le _ _ t (ValidTree X H (swapAdj π d))
        (ValidTree X H (applySwaps (swapAdj π d) ds)) (by positivity) h1 h2
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- **Lemma 6.14 (Rosenthal IPEC 2019)**: for any subgraph `H ≤ G` and any two vertex orderings
`π, π'` of `H`, there exists a randomized AC⁰ circuit `R` transforming any valid `T(H, π)` into a
valid `T(H, π')` with:
- Depth `≤ 16 * π.length ^ 2` (independent of `n`),
- Wire count `≤ Õ(n^{Δ(H) + 2})` (explicitly bounded with polylog factors),
- Failure probability `≤ Õ(n^{Δ(H) + 2}) · (1/2)^{rLog n}` on every `goodBound G n`-good `X`. -/
theorem lemma_6_14 {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H : G.Subgraph} {π π' : List V}
    (hπ : IsVertOrdering H π) (hπ' : IsVertOrdering H π') :
    ∃ R : RandAC0 (treeBits (vertWordBits n) (treeShape Δ n H π))
        (treeBits (vertWordBits n) (treeShape Δ n H π')),
      (∀ ω, (R.circ ω).depth ≤ 16 * π.length ^ 2) ∧
      (∀ ω, (wireCount (R.circ ω) : ℝ) ≤
        ((π.length ^ 2 : ℕ) : ℝ) *
          (10000 * ((vertWordBits n + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
            (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (π.length + 3) *
            ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (Δ.delta H + 2))) ∧
      (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
        ∀ t, ValidTree X H π t →
        R.failProb t (ValidTree X H π') ≤
          ((π.length ^ 2 : ℕ) : ℝ) *
            (100 * (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (π.length + 2) *
              (n : ℝ) ^ (Δ.delta H + 2) * (1 / 2 : ℝ) ^ (rLog n))) := by
  classical
  have hperm : List.Perm π π' :=
    (List.perm_ext_iff_of_nodup hπ.1 hπ'.1).mpr fun v => (hπ.2 v).trans (hπ'.2 v).symm
  obtain ⟨ds, hv, hlen, happ⟩ := exists_swapAdj_chain hperm
  obtain ⟨hD, hW, hE⟩ := applySwapsRand_bounds Δ n hn π hπ ds hv
  have hgb0 : (0 : ℝ) ≤ goodBound G n := by linarith [goodBound_ge_one G n]
  let R := (applySwapsRand Δ n H π ds hv).cast rfl (by rw [happ])
  refine ⟨R, fun ω => ?_, fun ω => ?_, fun X hGood t ht => ?_⟩
  · dsimp only [R]
    rw [RandAC0.cast_circ, depth_castCircuit]
    exact (hD ω).trans (Nat.mul_le_mul_left 16 hlen)
  · dsimp only [R]
    rw [RandAC0.cast_circ, wireCount_castCircuit]
    have hlenR : (ds.length : ℝ) ≤ ((π.length ^ 2 : ℕ) : ℝ) := by exact_mod_cast hlen
    exact (hW ω).trans (mul_le_mul_of_nonneg_right hlenR (by positivity))
  · have hcast : R.failProb t (ValidTree X H π') =
        (applySwapsRand Δ n H π ds hv).failProb t (ValidTree X H (applySwaps π ds)) := by
      have htr : ∀ (p₁ p₂ : List V) (hp : p₁ = p₂)
          (u : Fin (treeBits (vertWordBits n) (treeShape Δ n H p₁)) → Bool),
          ValidTree X H p₂ (fun idx => u (Fin.cast (by rw [hp]) idx)) ↔ ValidTree X H p₁ u := by
        rintro p₁ _ rfl u; rfl
      dsimp only [R]
      rw [RandAC0.cast_failProb]
      simp only [RandAC0.failProb_eq]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : ValidTree X H π' (ac0Eval (castCircuit rfl (by rw [happ])
          ((applySwapsRand Δ n H π ds hv).circ ω)) t) ↔
          ValidTree X H (applySwaps π ds)
            (ac0Eval ((applySwapsRand Δ n H π ds hv).circ ω) t) := by
        have hce : ac0Eval (castCircuit rfl (by rw [happ])
            ((applySwapsRand Δ n H π ds hv).circ ω)) t =
            fun idx => ac0Eval ((applySwapsRand Δ n H π ds hv).circ ω) t
              (Fin.cast (by rw [happ]) idx) := by
          funext idx; rw [eval_castCircuit]; rfl
        rw [hce]
        exact htr _ _ happ _
      rw [if_congr hiff rfl rfl]
    rw [hcast]
    have hlenR : (ds.length : ℝ) ≤ ((π.length ^ 2 : ℕ) : ℝ) := by exact_mod_cast hlen
    exact (hE X hGood t ht).trans (mul_le_mul_of_nonneg_right hlenR (by positivity))

end Lemma614

end

end Papers.lipics_ipec_2019_24
