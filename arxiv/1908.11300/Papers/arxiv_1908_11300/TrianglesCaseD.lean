module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Christophe Picouleau, "On
   graceful difference labelings of disjoint unions of circuits", arXiv:1908.11300,
   https://arxiv.org/abs/1908.11300v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_11300.TrianglesCaseC

/-!
# Inductive Triangle Labelings: Case D (Lemmas 7 and 8)

This module formalizes **Case D** (`n = 2θ + t - 1`, `θ = 3t + 1`, `t ≥ 2`) of Lemma 7
(`Gracefull2019.tex`, lines 686–767, Tables 7–8) together with the Case D `\overrightarrow{C_4}`
insertion step of Lemma 8 (`Gracefull2019.tex`, lines 840–845):
1. `caseDFlipTop1` and `caseDFlipTop2`: independent flip bits `!(pairFlip (2θ - 1) (2t))` for
   `\pi_{θ-1}` and `!(pairFlip (2θ - 1) (2t - 2))` for `\pi_{θ-2}`. Unlike the paper's threshold
   rule (lines 525–528, which flips `\pi_j` when `i ≤ 2θ/3`, leaving `\pi_i` unflipped for
   `i ≤ (2θ - 2)/3`), our parent-directed `pairFlip` may flip `\pi_{2t}` or `\pi_{2t-2}` (e.g., at
   `t = 7, θ = 22`), so choosing top flips opposite to them prevents medium-big collisions at
   magnitudes `2θ + 3t + 1` and `2θ + 3t + 5` unconditionally.
2. `caseDBaseLabel` and `caseDFlip`: Table 7 vertex labeling on `T_1, …, T_{2θ-1}` extended by
   `f'(v) + 3θ - 1` on `T_{2θ}, …, T_{2θ+t-1}`, flipping `T_{2θ-4}, T_{2θ-3}, T_{2θ-2}` with
   `caseDFlipTop2` (`fl₂`) and `T_{2θ-1}` with `caseDFlipTop1` (`fl₁`) so `b^1_{θ-4}` (`k = 0`)
   and `b^2_{θ-2}` (`k = 8`) always retain opposite signs and all 12 top difference labels
   remain pairwise distinct for arbitrary `(fl₁, fl₂)`.
3. `caseD_exists_bounded_labeling` and `caseD_exists_c4_labeling`: bounded graceful difference
   labeling for `n\overrightarrow{C_3}` and graceful difference labeling for
   `\overrightarrow{C_4} + (n - 1)\overrightarrow{C_3}`.
-/

@[expose] public section

namespace Papers.arxiv_1908_11300

section CaseDVertexLabeling

/-- Flip bit `fl₁` for `T_{2θ-1}` in Case D: opposes `pairFlip` on `\pi_{2t}`, whose medium
difference label `m_{2t}^1` has magnitude `2θ + 3t + 1`. -/
def caseDFlipTop1 (θ t : ℕ) : Bool :=
  !(pairFlip (2 * θ - 1) (2 * t))

/-- Flip bit `fl₂` for `T_{2θ-4}, T_{2θ-3}, T_{2θ-2}` in Case D: opposes `pairFlip` on
`\pi_{2t-2}`, whose medium difference label `m_{2t-2}^2` has magnitude `2θ + 3t + 5`. -/
def caseDFlipTop2 (θ t : ℕ) : Bool :=
  !(pairFlip (2 * θ - 1) (2 * t - 2))

/-- Table 7 (`Gracefull2019.tex`, lines 697–717) vertex labeling for Case D
(`n = 2θ + t - 1`, `θ = 3t + 1`), differing from `caseCBaseLabel` only on `T_{2θ-4}, …, T_{2θ-1}`
(`j ∈ {2θ - 5, …, 2θ - 2}`). -/
def caseDBaseLabel (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ)
    (p : Fin (2 * θ + t - 1) × Fin 3) : ℤ :=
  let j := p.1.1
  if j = 2 * θ - 5 then match p.2 with
    | 0 => 2 * (θ : ℤ) - 4 | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 1
    | 2 => 3 * (θ : ℤ) + 3 * (t : ℤ) + 1
  else if j = 2 * θ - 4 then match p.2 with
    | 0 => 2 * (θ : ℤ) - 3 | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) + 2 | 2 => 3 * (θ : ℤ) - 2
  else if j = 2 * θ - 3 then match p.2 with
    | 0 => 2 * (θ : ℤ) - 2 | 1 => 3 * (θ : ℤ) + 3 * (t : ℤ)
    | 2 => 4 * (θ : ℤ) + 3 * (t : ℤ) + 1
  else if j = 2 * θ - 2 then match p.2 with
    | 0 => 2 * (θ : ℤ) - 1 | 1 => 3 * (θ : ℤ) - 1 | 2 => 4 * (θ : ℤ) + 3 * (t : ℤ)
  else caseCBaseLabel θ t f' p

private def caseCDSwapFun (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t)
    (p : Fin (2 * θ + t - 1) × Fin 3) : Fin (2 * θ + t - 1) × Fin 3 :=
  let j := p.1.1
  if j = 2 * θ - 5 then match p.2 with
    | 0 => (⟨2 * θ - 5, by omega⟩, 0) | 1 => (⟨2 * θ - 2, by omega⟩, 2)
    | 2 => (⟨2 * θ - 5, by omega⟩, 2)
  else if j = 2 * θ - 4 then match p.2 with
    | 0 => (⟨2 * θ - 4, by omega⟩, 0) | 1 => (⟨2 * θ - 5, by omega⟩, 1)
    | 2 => (⟨2 * θ - 4, by omega⟩, 1)
  else if j = 2 * θ - 3 then match p.2 with
    | 0 => (⟨2 * θ - 3, by omega⟩, 0) | 1 => (⟨2 * θ - 3, by omega⟩, 2)
    | 2 => (⟨2 * θ - 4, by omega⟩, 2)
  else if j = 2 * θ - 2 then match p.2 with
    | 0 => (⟨2 * θ - 2, by omega⟩, 0) | 1 => (⟨2 * θ - 2, by omega⟩, 1)
    | 2 => (⟨2 * θ - 3, by omega⟩, 1)
  else p

private def caseCDSwapInv (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t)
    (p : Fin (2 * θ + t - 1) × Fin 3) : Fin (2 * θ + t - 1) × Fin 3 :=
  let j := p.1.1
  if j = 2 * θ - 5 then match p.2 with
    | 0 => (⟨2 * θ - 5, by omega⟩, 0) | 1 => (⟨2 * θ - 4, by omega⟩, 1)
    | 2 => (⟨2 * θ - 5, by omega⟩, 2)
  else if j = 2 * θ - 4 then match p.2 with
    | 0 => (⟨2 * θ - 4, by omega⟩, 0) | 1 => (⟨2 * θ - 4, by omega⟩, 2)
    | 2 => (⟨2 * θ - 3, by omega⟩, 2)
  else if j = 2 * θ - 3 then match p.2 with
    | 0 => (⟨2 * θ - 3, by omega⟩, 0) | 1 => (⟨2 * θ - 2, by omega⟩, 2)
    | 2 => (⟨2 * θ - 3, by omega⟩, 1)
  else if j = 2 * θ - 2 then match p.2 with
    | 0 => (⟨2 * θ - 2, by omega⟩, 0) | 1 => (⟨2 * θ - 2, by omega⟩, 1)
    | 2 => (⟨2 * θ - 5, by omega⟩, 1)
  else p

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma caseCDSwapFun_of_top0 (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t) (a : Fin 3) :
    caseCDSwapFun θ t hθ ht (⟨2 * θ - 5, by omega⟩, a) = match a with
      | 0 => (⟨2 * θ - 5, by omega⟩, 0) | 1 => (⟨2 * θ - 2, by omega⟩, 2)
      | 2 => (⟨2 * θ - 5, by omega⟩, 2) := by dsimp [caseCDSwapFun]; rw [ite_eq_left rfl]

private lemma caseCDSwapFun_of_top1 (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t) (a : Fin 3) :
    caseCDSwapFun θ t hθ ht (⟨2 * θ - 4, by omega⟩, a) = match a with
      | 0 => (⟨2 * θ - 4, by omega⟩, 0) | 1 => (⟨2 * θ - 5, by omega⟩, 1)
      | 2 => (⟨2 * θ - 4, by omega⟩, 1) := by
  dsimp [caseCDSwapFun]; rw [ite_eq_right (by omega), ite_eq_left rfl]

private lemma caseCDSwapFun_of_top2 (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t) (a : Fin 3) :
    caseCDSwapFun θ t hθ ht (⟨2 * θ - 3, by omega⟩, a) = match a with
      | 0 => (⟨2 * θ - 3, by omega⟩, 0) | 1 => (⟨2 * θ - 3, by omega⟩, 2)
      | 2 => (⟨2 * θ - 4, by omega⟩, 2) := by
  dsimp [caseCDSwapFun]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma caseCDSwapFun_of_top3 (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t) (a : Fin 3) :
    caseCDSwapFun θ t hθ ht (⟨2 * θ - 2, by omega⟩, a) = match a with
      | 0 => (⟨2 * θ - 2, by omega⟩, 0) | 1 => (⟨2 * θ - 2, by omega⟩, 1)
      | 2 => (⟨2 * θ - 3, by omega⟩, 1) := by
  dsimp [caseCDSwapFun]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma caseCDSwapInv_of_top0 (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t) (a : Fin 3) :
    caseCDSwapInv θ t hθ ht (⟨2 * θ - 5, by omega⟩, a) = match a with
      | 0 => (⟨2 * θ - 5, by omega⟩, 0) | 1 => (⟨2 * θ - 4, by omega⟩, 1)
      | 2 => (⟨2 * θ - 5, by omega⟩, 2) := by dsimp [caseCDSwapInv]; rw [ite_eq_left rfl]

private lemma caseCDSwapInv_of_top1 (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t) (a : Fin 3) :
    caseCDSwapInv θ t hθ ht (⟨2 * θ - 4, by omega⟩, a) = match a with
      | 0 => (⟨2 * θ - 4, by omega⟩, 0) | 1 => (⟨2 * θ - 4, by omega⟩, 2)
      | 2 => (⟨2 * θ - 3, by omega⟩, 2) := by
  dsimp [caseCDSwapInv]; rw [ite_eq_right (by omega), ite_eq_left rfl]

private lemma caseCDSwapInv_of_top2 (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t) (a : Fin 3) :
    caseCDSwapInv θ t hθ ht (⟨2 * θ - 3, by omega⟩, a) = match a with
      | 0 => (⟨2 * θ - 3, by omega⟩, 0) | 1 => (⟨2 * θ - 2, by omega⟩, 2)
      | 2 => (⟨2 * θ - 3, by omega⟩, 1) := by
  dsimp [caseCDSwapInv]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma caseCDSwapInv_of_top3 (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t) (a : Fin 3) :
    caseCDSwapInv θ t hθ ht (⟨2 * θ - 2, by omega⟩, a) = match a with
      | 0 => (⟨2 * θ - 2, by omega⟩, 0) | 1 => (⟨2 * θ - 2, by omega⟩, 1)
      | 2 => (⟨2 * θ - 5, by omega⟩, 1) := by
  dsimp [caseCDSwapInv]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma caseCDSwap_left_inv (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t)
    (p : Fin (2 * θ + t - 1) × Fin 3) :
    caseCDSwapInv θ t hθ ht (caseCDSwapFun θ t hθ ht p) = p := by
  rcases p with ⟨⟨j, hj⟩, a⟩
  rcases eq_or_ne j (2 * θ - 5) with rfl | h0
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [caseCDSwapFun_of_top0, caseCDSwapInv_of_top0, caseCDSwapInv_of_top3]
  rcases eq_or_ne j (2 * θ - 4) with rfl | h1
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [caseCDSwapFun_of_top1, caseCDSwapInv_of_top0, caseCDSwapInv_of_top1]
  rcases eq_or_ne j (2 * θ - 3) with rfl | h2
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [caseCDSwapFun_of_top2, caseCDSwapInv_of_top1, caseCDSwapInv_of_top2]
  rcases eq_or_ne j (2 * θ - 2) with rfl | h3
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [caseCDSwapFun_of_top3, caseCDSwapInv_of_top2, caseCDSwapInv_of_top3]
  dsimp [caseCDSwapFun, caseCDSwapInv]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
    ite_eq_right h3, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private lemma caseCDSwap_right_inv (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t)
    (p : Fin (2 * θ + t - 1) × Fin 3) :
    caseCDSwapFun θ t hθ ht (caseCDSwapInv θ t hθ ht p) = p := by
  rcases p with ⟨⟨j, hj⟩, a⟩
  rcases eq_or_ne j (2 * θ - 5) with rfl | h0
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [caseCDSwapInv_of_top0, caseCDSwapFun_of_top0, caseCDSwapFun_of_top1]
  rcases eq_or_ne j (2 * θ - 4) with rfl | h1
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [caseCDSwapInv_of_top1, caseCDSwapFun_of_top1, caseCDSwapFun_of_top2]
  rcases eq_or_ne j (2 * θ - 3) with rfl | h2
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [caseCDSwapInv_of_top2, caseCDSwapFun_of_top2, caseCDSwapFun_of_top3]
  rcases eq_or_ne j (2 * θ - 2) with rfl | h3
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [caseCDSwapInv_of_top3, caseCDSwapFun_of_top0, caseCDSwapFun_of_top3]
  dsimp [caseCDSwapFun, caseCDSwapInv]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
    ite_eq_right h3, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private def caseCDSwapPerm (θ t : ℕ) (hθ : 7 ≤ θ) (ht : 2 ≤ t) :
    (Fin (2 * θ + t - 1) × Fin 3) ≃ (Fin (2 * θ + t - 1) × Fin 3) where
  toFun := caseCDSwapFun θ t hθ ht; invFun := caseCDSwapInv θ t hθ ht
  left_inv := caseCDSwap_left_inv θ t hθ ht; right_inv := caseCDSwap_right_inv θ t hθ ht

private lemma caseCBaseLabel_lt {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    (j : Fin (2 * θ + t - 1)) (hj : j.1 < 2 * θ - 1) (a : Fin 3) :
    caseCBaseLabel θ t f' (j, a) =
      match a with
      | 0 => (j.1 : ℤ) + 1
      | 1 =>
        if j.1 = 0 then 2 * (θ : ℤ) else if j.1 = 1 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 3
        else if j.1 = 2 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 4
        else if j.1 = 3 then 4 * (θ : ℤ) + 3 * (t : ℤ) - 3 else if j.1 = 4 then 2 * (θ : ℤ) + 2
        else if j.1 % 2 = 1 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * (((j.1 + 1) / 2 : ℕ) : ℤ) - 2
        else 2 * (θ : ℤ) + (((j.1 + 1) / 2 : ℕ) : ℤ)
      | 2 =>
        if j.1 = 0 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 6
        else if j.1 = 1 then 4 * (θ : ℤ) + 3 * (t : ℤ) - 2 else if j.1 = 2 then 2 * (θ : ℤ) + 1
        else if j.1 = 3 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 5
        else if j.1 = 4 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 7
        else if j.1 % 2 = 1 then 4 * (θ : ℤ) + 3 * (t : ℤ) - (((j.1 + 1) / 2 : ℕ) : ℤ) - 1
        else 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * (((j.1 + 1) / 2 : ℕ) : ℤ) - 3 := by
  rw [caseCBaseLabel_def]; exact dite_eq_left hj

private lemma caseCBaseLabel_lt_four {θ t k : ℕ} (hθ : 3 ≤ θ) (hk : k < 4)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    caseCBaseLabel θ t f' (⟨k, by omega⟩, a) =
      if k = 0 then match a with
        | 0 => 1 | 1 => 2 * (θ : ℤ) | 2 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 6
      else if k = 1 then match a with
        | 0 => 2 | 1 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 3 | 2 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 2
      else if k = 2 then match a with
        | 0 => 3 | 1 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 4 | 2 => 2 * (θ : ℤ) + 1
      else match a with
        | 0 => 4 | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 3 | 2 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 5 := by
  rw [caseCBaseLabel_lt f' ⟨k, by omega⟩ (by dsimp; omega) a]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    rcases fin3_cases a with rfl | rfl | rfl <;>
    simp only [eq_self, Nat.reduceEqDiff, ↓reduceIte] <;> norm_num

private lemma caseCBaseLabel_pair {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    (j : Fin (2 * θ + t - 1)) (h4 : 4 ≤ j.1) (hj : j.1 < 2 * θ - 1) (a : Fin 3) :
    caseCBaseLabel θ t f' (j, a) =
      match a with
      | 0 => (j.1 : ℤ) + 1
      | 1 =>
        if j.1 % 2 = 1 then
          6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * (((j.1 + 1) / 2 : ℕ) : ℤ) - 2
        else 2 * (θ : ℤ) + (((j.1 + 1) / 2 : ℕ) : ℤ)
      | 2 =>
        if j.1 % 2 = 1 then
          4 * (θ : ℤ) + 3 * (t : ℤ) - (((j.1 + 1) / 2 : ℕ) : ℤ) - 1
        else 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * (((j.1 + 1) / 2 : ℕ) : ℤ) - 3 := by
  rw [caseCBaseLabel_lt f' j hj a]
  rcases fin3_cases a with rfl | rfl | rfl
  · rfl
  · dsimp only; by_cases hj4 : j.1 = 4
    · simp only [hj4, Nat.reduceEqDiff, ↓reduceIte]; norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right hj4]
  · dsimp only; by_cases hj4 : j.1 = 4
    · simp only [hj4, Nat.reduceEqDiff, ↓reduceIte]; norm_num; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right hj4]

private lemma caseDBaseLabel_top0 {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    (hj : 2 * θ - 5 < 2 * θ + t - 1) (a : Fin 3) :
    caseDBaseLabel θ t f' (⟨2 * θ - 5, hj⟩, a) = match a with
      | 0 => 2 * (θ : ℤ) - 4 | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 1
      | 2 => 3 * (θ : ℤ) + 3 * (t : ℤ) + 1 := by
  dsimp [caseDBaseLabel]; rw [ite_eq_left rfl]

private lemma caseDBaseLabel_top1 {θ t : ℕ} (hθ : 7 ≤ θ) (f' : Fin t × Fin 3 → ℤ)
    (hj : 2 * θ - 4 < 2 * θ + t - 1) (a : Fin 3) :
    caseDBaseLabel θ t f' (⟨2 * θ - 4, hj⟩, a) = match a with
      | 0 => 2 * (θ : ℤ) - 3 | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) + 2
      | 2 => 3 * (θ : ℤ) - 2 := by
  dsimp [caseDBaseLabel]; rw [ite_eq_right (by omega), ite_eq_left rfl]

private lemma caseDBaseLabel_top2 {θ t : ℕ} (hθ : 7 ≤ θ) (f' : Fin t × Fin 3 → ℤ)
    (hj : 2 * θ - 3 < 2 * θ + t - 1) (a : Fin 3) :
    caseDBaseLabel θ t f' (⟨2 * θ - 3, hj⟩, a) = match a with
      | 0 => 2 * (θ : ℤ) - 2 | 1 => 3 * (θ : ℤ) + 3 * (t : ℤ)
      | 2 => 4 * (θ : ℤ) + 3 * (t : ℤ) + 1 := by
  dsimp [caseDBaseLabel]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma caseDBaseLabel_top3 {θ t : ℕ} (hθ : 7 ≤ θ) (f' : Fin t × Fin 3 → ℤ)
    (hj : 2 * θ - 2 < 2 * θ + t - 1) (a : Fin 3) :
    caseDBaseLabel θ t f' (⟨2 * θ - 2, hj⟩, a) = match a with
      | 0 => 2 * (θ : ℤ) - 1 | 1 => 3 * (θ : ℤ) - 1
      | 2 => 4 * (θ : ℤ) + 3 * (t : ℤ) := by
  dsimp [caseDBaseLabel]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem caseDBaseLabel_bijOn {θ t : ℕ} (hθ : 7 ≤ θ) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hbij' : Set.BijOn f' Set.univ (Set.Icc 1 (Fintype.card (Fin t × Fin 3) : ℤ))) :
    Set.BijOn (caseDBaseLabel θ t f') Set.univ
      (Set.Icc 1 (Fintype.card (Fin (2 * θ + t - 1) × Fin 3) : ℤ)) := by
  have heq : caseDBaseLabel θ t f' = caseCBaseLabel θ t f' ∘ caseCDSwapPerm θ t hθ ht := by
    ext ⟨⟨j, hj⟩, a⟩
    change caseDBaseLabel θ t f' (⟨j, hj⟩, a) =
      caseCBaseLabel θ t f' (caseCDSwapFun θ t hθ ht (⟨j, hj⟩, a))
    rcases eq_or_ne j (2 * θ - 5) with rfl | h0
    · rw [caseCDSwapFun_of_top0, caseDBaseLabel_top0]
      rcases fin3_cases a with rfl | rfl | rfl <;>
        rw [caseCBaseLabel_pair f' _ (by dsimp; omega) (by dsimp; omega)] <;> dsimp only
      · omega
      · rw [ite_eq_right (by omega), (by omega : (2 * θ - 2 + 1) / 2 = θ - 1)]; omega
      · rw [ite_eq_left (by omega), (by omega : (2 * θ - 5 + 1) / 2 = θ - 2)]; omega
    rcases eq_or_ne j (2 * θ - 4) with rfl | h1
    · rw [caseCDSwapFun_of_top1, caseDBaseLabel_top1 hθ]
      rcases fin3_cases a with rfl | rfl | rfl <;>
        rw [caseCBaseLabel_pair f' _ (by dsimp; omega) (by dsimp; omega)] <;> dsimp only
      · omega
      · rw [ite_eq_left (by omega), (by omega : (2 * θ - 5 + 1) / 2 = θ - 2)]; omega
      · rw [ite_eq_right (by omega), (by omega : (2 * θ - 4 + 1) / 2 = θ - 2)]; omega
    rcases eq_or_ne j (2 * θ - 3) with rfl | h2
    · rw [caseCDSwapFun_of_top2, caseDBaseLabel_top2 hθ]
      rcases fin3_cases a with rfl | rfl | rfl <;>
        rw [caseCBaseLabel_pair f' _ (by dsimp; omega) (by dsimp; omega)] <;> dsimp only
      · omega
      · rw [ite_eq_left (by omega), (by omega : (2 * θ - 3 + 1) / 2 = θ - 1)]; omega
      · rw [ite_eq_right (by omega), (by omega : (2 * θ - 4 + 1) / 2 = θ - 2)]; omega
    rcases eq_or_ne j (2 * θ - 2) with rfl | h3
    · rw [caseCDSwapFun_of_top3, caseDBaseLabel_top3 hθ]
      rcases fin3_cases a with rfl | rfl | rfl <;>
        rw [caseCBaseLabel_pair f' _ (by dsimp; omega) (by dsimp; omega)] <;> dsimp only
      · omega
      · rw [ite_eq_right (by omega), (by omega : (2 * θ - 2 + 1) / 2 = θ - 1)]; omega
      · rw [ite_eq_left (by omega), (by omega : (2 * θ - 3 + 1) / 2 = θ - 1)]; omega
    dsimp [caseDBaseLabel, caseCDSwapFun]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
      ite_eq_right h3, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  rw [heq]
  exact (caseCBaseLabel_bijOn (by omega) ht hbij').comp
    (caseCDSwapPerm θ t hθ ht).bijective.bijOn_univ

end CaseDVertexLabeling

section CaseDDifferenceLabels

private lemma caseDBaseLabel_eq_caseCBaseLabel {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    {j : Fin (2 * θ + t - 1)}
    (h0 : j.1 ≠ 2 * θ - 5) (h1 : j.1 ≠ 2 * θ - 4)
    (h2 : j.1 ≠ 2 * θ - 3) (h3 : j.1 ≠ 2 * θ - 2) (c : Fin 3) :
    caseDBaseLabel θ t f' (j, c) = caseCBaseLabel θ t f' (j, c) := by
  dsimp [caseDBaseLabel]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private theorem triArcDiff_caseD_lt_four {θ t k : ℕ} (hθ : 7 ≤ θ) (hk : k < 4)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨k, by omega⟩, c)) a =
      if k = 0 then match a with
        | 0 => 2 * (θ : ℤ) - 1 | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 6
        | 2 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 7)
      else if k = 1 then match a with
        | 0 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 5 | 1 => -(2 * (θ : ℤ) - 1)
        | 2 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 4)
      else if k = 2 then match a with
        | 0 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 7 | 1 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 5)
        | 2 => -(2 * (θ : ℤ) - 2)
      else match a with
        | 0 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 7 | 1 => 2 * (θ : ℤ) - 2
        | 2 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 9) := by
  have hg : (fun c ↦ caseDBaseLabel θ t f' (⟨k, by omega⟩, c)) =
      (fun c ↦ caseCBaseLabel θ t f' (⟨k, by omega⟩, c)) :=
    funext (caseDBaseLabel_eq_caseCBaseLabel f' (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega))
  rw [hg]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    rcases fin3_cases a with rfl | rfl | rfl <;>
    simp only [triArcDiff_def] <;>
    rw [caseCBaseLabel_lt_four (by omega) hk f', caseCBaseLabel_lt_four (by omega) hk f'] <;>
    simp only [Nat.reduceEqDiff, ↓reduceIte] <;> omega

private theorem triArcDiff_caseD_zero {θ t : ℕ} (hθ : 7 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨0, by omega⟩, c)) a = match a with
      | 0 => 2 * (θ : ℤ) - 1 | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 6
      | 2 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 7) := by
  rw [triArcDiff_caseD_lt_four hθ (by omega)]; rfl

private theorem triArcDiff_caseD_one {θ t : ℕ} (hθ : 7 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨1, by omega⟩, c)) a = match a with
      | 0 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 5 | 1 => -(2 * (θ : ℤ) - 1)
      | 2 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 4) := by
  rw [triArcDiff_caseD_lt_four hθ (by omega)]; rfl

private theorem triArcDiff_caseD_two {θ t : ℕ} (hθ : 7 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨2, by omega⟩, c)) a = match a with
      | 0 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 7 | 1 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 5)
      | 2 => -(2 * (θ : ℤ) - 2) := by
  rw [triArcDiff_caseD_lt_four hθ (by omega)]; rfl

private theorem triArcDiff_caseD_three {θ t : ℕ} (hθ : 7 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨3, by omega⟩, c)) a = match a with
      | 0 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 7 | 1 => 2 * (θ : ℤ) - 2
      | 2 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 9) := by
  rw [triArcDiff_caseD_lt_four hθ (by omega)]; rfl

private theorem triArcDiff_caseD_pair_first {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    {i : ℕ} (hi3 : 3 ≤ i) (hiθ : i ≤ θ - 3) (a : Fin 3) :
    triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨2 * i - 1, by omega⟩, c)) a =
      match a with
      | 0 => pairBig (6 * θ + 3 * t - 2) i false
      | 1 => pairSmall (2 * θ - 1) i false
      | 2 => pairMed (2 * θ - 1) (6 * θ + 3 * t - 2) i false := by
  have hg : (fun c ↦ caseDBaseLabel θ t f' (⟨2 * i - 1, by omega⟩, c)) =
      (fun c ↦ caseCBaseLabel θ t f' (⟨2 * i - 1, by omega⟩, c)) :=
    funext (caseDBaseLabel_eq_caseCBaseLabel f' (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega))
  rw [hg]
  have h2θ1 : ((2 * θ - 1 : ℕ) : ℤ) = 2 * (θ : ℤ) - 1 := by omega
  have h6θ : ((6 * θ + 3 * t - 2 : ℕ) : ℤ) = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by omega
  have hi_nat : (2 * i - 1 + 1) / 2 = i := by omega
  have hmod : (2 * i - 1) % 2 = 1 := by omega
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp only [triArcDiff_def, pairSmall_def, pairMed_def, pairBig_def] <;>
    rw [caseCBaseLabel_pair f' _ (by dsimp; omega) (by dsimp; omega),
      caseCBaseLabel_pair f' _ (by dsimp; omega) (by dsimp; omega)] <;>
    dsimp only <;>
    rw [ite_eq_left hmod, hi_nat] <;>
    simp only [h2θ1, h6θ, Bool.false_eq_true, ↓reduceIte] <;>
    omega

private theorem triArcDiff_caseD_pair_second {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    {i : ℕ} (hi2 : 2 ≤ i) (hiθ : i ≤ θ - 3) (a : Fin 3) :
    triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨2 * i, by omega⟩, c)) a =
      match a with
      | 0 => pairSmall (2 * θ - 1) i true
      | 1 => pairMed (2 * θ - 1) (6 * θ + 3 * t - 2) i true
      | 2 => pairBig (6 * θ + 3 * t - 2) i true := by
  have hg : (fun c ↦ caseDBaseLabel θ t f' (⟨2 * i, by omega⟩, c)) =
      (fun c ↦ caseCBaseLabel θ t f' (⟨2 * i, by omega⟩, c)) :=
    funext (caseDBaseLabel_eq_caseCBaseLabel f' (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega))
  rw [hg]
  have h2θ1 : ((2 * θ - 1 : ℕ) : ℤ) = 2 * (θ : ℤ) - 1 := by omega
  have h6θ : ((6 * θ + 3 * t - 2 : ℕ) : ℤ) = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by omega
  have hi_nat : (2 * i + 1) / 2 = i := by omega
  have hmod : (2 * i) % 2 ≠ 1 := by omega
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp only [triArcDiff_def, pairSmall_def, pairMed_def, pairBig_def] <;>
    rw [caseCBaseLabel_pair f' _ (by dsimp; omega) (by dsimp; omega),
      caseCBaseLabel_pair f' _ (by dsimp; omega) (by dsimp; omega)] <;>
    dsimp only <;>
    rw [ite_eq_right hmod, hi_nat] <;>
    simp only [h2θ1, h6θ, ↓reduceIte] <;>
    omega

private theorem triArcDiff_caseD_top {θ t : ℕ} (hθ : 7 ≤ θ) (f' : Fin t × Fin 3 → ℤ) :
    (∀ a, triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨2 * θ - 5, by omega⟩, c)) a = match a with
      | 0 => 2 * (θ : ℤ) + 3 * (t : ℤ) + 3 | 1 => -((θ : ℤ) - 2)
      | 2 => -((θ : ℤ) + 3 * (t : ℤ) + 5)) ∧
    (∀ a, triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨2 * θ - 4, by omega⟩, c)) a = match a with
      | 0 => 2 * (θ : ℤ) + 3 * (t : ℤ) + 5 | 1 => -((θ : ℤ) + 3 * (t : ℤ) + 4)
      | 2 => -((θ : ℤ) + 1)) ∧
    (∀ a, triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨2 * θ - 3, by omega⟩, c)) a = match a with
      | 0 => (θ : ℤ) + 3 * (t : ℤ) + 2 | 1 => (θ : ℤ) + 1
      | 2 => -(2 * (θ : ℤ) + 3 * (t : ℤ) + 3)) ∧
    (∀ a, triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨2 * θ - 2, by omega⟩, c)) a = match a with
      | 0 => (θ : ℤ) | 1 => (θ : ℤ) + 3 * (t : ℤ) + 1
      | 2 => -(2 * (θ : ℤ) + 3 * (t : ℤ) + 1)) := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp only [triArcDiff_def, caseDBaseLabel_top0] <;> omega
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp only [triArcDiff_def, caseDBaseLabel_top1 hθ] <;> omega
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp only [triArcDiff_def, caseDBaseLabel_top2 hθ] <;> omega
  · rcases fin3_cases a with rfl | rfl | rfl <;>
      simp only [triArcDiff_def, caseDBaseLabel_top3 hθ] <;> omega

private theorem triArcDiff_caseD_tail {θ t : ℕ} (hθ : 7 ≤ θ) (f' : Fin t × Fin 3 → ℤ)
    (m : Fin t) (a : Fin 3) :
    triArcDiff (fun c ↦ caseDBaseLabel θ t f' (⟨2 * θ - 1 + m.1, by omega⟩, c)) a =
      triArcDiff (fun c ↦ f' (m, c)) a := by
  have hg : (fun c ↦ caseDBaseLabel θ t f' (⟨2 * θ - 1 + m.1, by omega⟩, c)) =
      (fun c ↦ caseCBaseLabel θ t f' (⟨2 * θ - 1 + m.1, by omega⟩, c)) :=
    funext (caseDBaseLabel_eq_caseCBaseLabel f' (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega))
  rw [hg]
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp only [triArcDiff_def, caseCBaseLabel_def] <;>
    rw [dite_eq_right (by omega), dite_eq_right (by omega)] <;>
    (have hidx : (⟨2 * θ - 1 + m.1 - (2 * θ - 1), by omega⟩ : Fin t) = m := by
       ext; dsimp; omega
     rw [hidx]; ring)

private def caseDFlip (θ t : ℕ) (j : Fin (2 * θ + t - 1)) : Bool :=
  if j.1 < 4 then caseCDFlip01 θ t (θ - 3)
  else if j.1 < 2 * θ - 5 then pairFlip (2 * θ - 1) ((j.1 + 1) / 2)
  else if j.1 = 2 * θ - 5 then caseDFlipTop2 θ t
  else if j.1 = 2 * θ - 4 then caseDFlipTop2 θ t
  else if j.1 = 2 * θ - 3 then caseDFlipTop2 θ t
  else if j.1 = 2 * θ - 2 then caseDFlipTop1 θ t
  else false

/-- Value of each prefix/tail bucket in Case D (`N = θ - 3`). -/
private def caseDPrefixBucketValue (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) : CaseCDBucket → ℤ
  | .small01 idx =>
    let v : ℤ := match idx with
      | 0 => 2 * (θ : ℤ) - 1 | 1 => -(2 * (θ : ℤ) - 1)
      | 2 => -(2 * (θ : ℤ) - 2) | 3 => 2 * (θ : ℤ) - 2
    if caseCDFlip01 θ t (θ - 3) then -v else v
  | .pairS i side => signedPairSmall (2 * θ - 1) i side (pairFlip (2 * θ - 1) i)
  | .med0 idx =>
    let v : ℤ := match idx with
      | 0 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 6 | 1 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 4)
    if caseCDFlip01 θ t (θ - 3) then -v else v
  | .med1 idx =>
    let v : ℤ := match idx with
      | 0 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 5) | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 7
    if caseCDFlip01 θ t (θ - 3) then -v else v
  | .pairM i side =>
    signedPairMed (2 * θ - 1) (6 * θ + 3 * t - 2) i side (pairFlip (2 * θ - 1) i)
  | .big01 idx =>
    let v : ℤ := match idx with
      | 0 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 7) | 1 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 5
      | 2 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 7 | 3 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 9)
    if caseCDFlip01 θ t (θ - 3) then -v else v
  | .pairB i side => signedPairBig (6 * θ + 3 * t - 2) i side (pairFlip (2 * θ - 1) i)
  | .tail m a => if hm : m < t then triArcDiff (fun c ↦ f' (⟨m, hm⟩, c)) a else 0

private def caseDTopBucketValue (θ t : ℕ) (k : Fin 12) : ℤ :=
  let fl₁ := caseDFlipTop1 θ t; let fl₂ := caseDFlipTop2 θ t
  match k with
  | 0 => let v := 2 * (θ : ℤ) + 3 * (t : ℤ) + 3; if fl₂ then -v else v
  | 1 => let v := -((θ : ℤ) - 2); if fl₂ then -v else v
  | 2 => let v := -((θ : ℤ) + 3 * (t : ℤ) + 5); if fl₂ then -v else v
  | 3 => let v := 2 * (θ : ℤ) + 3 * (t : ℤ) + 5; if fl₂ then -v else v
  | 4 => let v := -((θ : ℤ) + 3 * (t : ℤ) + 4); if fl₂ then -v else v
  | 5 => let v := -((θ : ℤ) + 1); if fl₂ then -v else v
  | 6 => let v := (θ : ℤ) + 3 * (t : ℤ) + 2; if fl₂ then -v else v
  | 7 => let v := (θ : ℤ) + 1; if fl₂ then -v else v
  | 8 => let v := -(2 * (θ : ℤ) + 3 * (t : ℤ) + 3); if fl₂ then -v else v
  | 9 => let v := (θ : ℤ); if fl₁ then -v else v
  | 10 => let v := (θ : ℤ) + 3 * (t : ℤ) + 1; if fl₁ then -v else v
  | 11 => let v := -(2 * (θ : ℤ) + 3 * (t : ℤ) + 1); if fl₁ then -v else v

private def caseDBucketValue (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) :
    Sum CaseCDBucket (Fin 12) → ℤ
  | .inl b => caseDPrefixBucketValue θ t f' b
  | .inr k => caseDTopBucketValue θ t k

private def swap02 (a : Fin 3) : Fin 3 := match a with | 0 => 2 | 1 => 1 | 2 => 0

private lemma swap02_inj {a₁ a₂ : Fin 3} (h : swap02 a₁ = swap02 a₂) : a₁ = a₂ := by
  rcases fin3_cases a₁ with rfl | rfl | rfl <;> rcases fin3_cases a₂ with rfl | rfl | rfl <;>
    first | rfl | cases h

private def rawCaseDArcBucket (θ t : ℕ) (j : Fin (2 * θ + t - 1)) (a : Fin 3) :
    Sum CaseCDBucket (Fin 12) :=
  if j.1 = 0 then .inl (match a with | 0 => .small01 0 | 1 => .med0 0 | 2 => .big01 0)
  else if j.1 = 1 then .inl (match a with | 0 => .big01 1 | 1 => .small01 1 | 2 => .med0 1)
  else if j.1 = 2 then .inl (match a with | 0 => .big01 2 | 1 => .med1 0 | 2 => .small01 2)
  else if j.1 = 3 then .inl (match a with | 0 => .med1 1 | 1 => .small01 3 | 2 => .big01 3)
  else if j.1 < 2 * θ - 5 then
    let i := (j.1 + 1) / 2
    if j.1 % 2 = 1 then .inl (match a with
      | 0 => .pairB i false | 1 => .pairS i false | 2 => .pairM i false)
    else .inl (match a with | 0 => .pairS i true | 1 => .pairM i true | 2 => .pairB i true)
  else if j.1 = 2 * θ - 5 then .inr (match a with | 0 => 0 | 1 => 1 | 2 => 2)
  else if j.1 = 2 * θ - 4 then .inr (match a with | 0 => 3 | 1 => 4 | 2 => 5)
  else if j.1 = 2 * θ - 3 then .inr (match a with | 0 => 6 | 1 => 7 | 2 => 8)
  else if j.1 = 2 * θ - 2 then .inr (match a with | 0 => 9 | 1 => 10 | 2 => 11)
  else .inl (.tail (j.1 - (2 * θ - 1)) a)

private def caseDArcBucket (θ t : ℕ) (j : Fin (2 * θ + t - 1)) (a : Fin 3) :
    Sum CaseCDBucket (Fin 12) :=
  rawCaseDArcBucket θ t j (if caseDFlip θ t j then swap02 a else a)

private lemma rawCaseDArcBucket_of_zero {θ t : ℕ} (hj : 0 < 2 * θ + t - 1) (a : Fin 3) :
    rawCaseDArcBucket θ t ⟨0, hj⟩ a =
      .inl (match a with | 0 => .small01 0 | 1 => .med0 0 | 2 => .big01 0) := by
  simp [rawCaseDArcBucket]

private lemma rawCaseDArcBucket_of_one {θ t : ℕ} (hj : 1 < 2 * θ + t - 1) (a : Fin 3) :
    rawCaseDArcBucket θ t ⟨1, hj⟩ a =
      .inl (match a with | 0 => .big01 1 | 1 => .small01 1 | 2 => .med0 1) := by
  simp [rawCaseDArcBucket]

private lemma rawCaseDArcBucket_of_two {θ t : ℕ} (hj : 2 < 2 * θ + t - 1) (a : Fin 3) :
    rawCaseDArcBucket θ t ⟨2, hj⟩ a =
      .inl (match a with | 0 => .big01 2 | 1 => .med1 0 | 2 => .small01 2) := by
  simp [rawCaseDArcBucket]

private lemma rawCaseDArcBucket_of_three {θ t : ℕ} (hj : 3 < 2 * θ + t - 1) (a : Fin 3) :
    rawCaseDArcBucket θ t ⟨3, hj⟩ a =
      .inl (match a with | 0 => .med1 1 | 1 => .small01 3 | 2 => .big01 3) := by
  simp [rawCaseDArcBucket]

private lemma rawCaseDArcBucket_of_pair_odd {θ t j : ℕ} (hj : j < 2 * θ + t - 1)
    (_h4 : 4 ≤ j) (hlo : j < 2 * θ - 5) (hodd : j % 2 = 1) (a : Fin 3) :
    rawCaseDArcBucket θ t ⟨j, hj⟩ a = .inl (match a with
      | 0 => .pairB ((j + 1) / 2) false | 1 => .pairS ((j + 1) / 2) false
      | 2 => .pairM ((j + 1) / 2) false) := by
  dsimp [rawCaseDArcBucket]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlo, ite_eq_left hodd]

private lemma rawCaseDArcBucket_of_pair_even {θ t j : ℕ} (hj : j < 2 * θ + t - 1)
    (_h4 : 4 ≤ j) (hlo : j < 2 * θ - 5) (heven : j % 2 ≠ 1) (a : Fin 3) :
    rawCaseDArcBucket θ t ⟨j, hj⟩ a = .inl (match a with
      | 0 => .pairS ((j + 1) / 2) true | 1 => .pairM ((j + 1) / 2) true
      | 2 => .pairB ((j + 1) / 2) true) := by
  dsimp [rawCaseDArcBucket]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlo, ite_eq_right heven]

private lemma rawCaseDArcBucket_of_top0 {θ t : ℕ} (hθ : 7 ≤ θ)
    (hj : 2 * θ - 5 < 2 * θ + t - 1) (a : Fin 3) :
    rawCaseDArcBucket θ t ⟨2 * θ - 5, hj⟩ a = .inr (match a with | 0 => 0 | 1 => 1 | 2 => 2) := by
  dsimp [rawCaseDArcBucket]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma rawCaseDArcBucket_of_top1 {θ t : ℕ} (hθ : 7 ≤ θ)
    (hj : 2 * θ - 4 < 2 * θ + t - 1) (a : Fin 3) :
    rawCaseDArcBucket θ t ⟨2 * θ - 4, hj⟩ a = .inr (match a with | 0 => 3 | 1 => 4 | 2 => 5) := by
  dsimp [rawCaseDArcBucket]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

private lemma rawCaseDArcBucket_of_top2 {θ t : ℕ} (hθ : 7 ≤ θ)
    (hj : 2 * θ - 3 < 2 * θ + t - 1) (a : Fin 3) :
    rawCaseDArcBucket θ t ⟨2 * θ - 3, hj⟩ a = .inr (match a with | 0 => 6 | 1 => 7 | 2 => 8) := by
  dsimp [rawCaseDArcBucket]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma rawCaseDArcBucket_of_top3 {θ t : ℕ} (hθ : 7 ≤ θ)
    (hj : 2 * θ - 2 < 2 * θ + t - 1) (a : Fin 3) :
    rawCaseDArcBucket θ t ⟨2 * θ - 2, hj⟩ a =
      .inr (match a with | 0 => 9 | 1 => 10 | 2 => 11) := by
  dsimp [rawCaseDArcBucket]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma rawCaseDArcBucket_of_tail {θ t j : ℕ} (hθ : 7 ≤ θ) (hj : j < 2 * θ + t - 1)
    (hge : 2 * θ - 1 ≤ j) (a : Fin 3) :
    rawCaseDArcBucket θ t ⟨j, hj⟩ a = .inl (.tail (j - (2 * θ - 1)) a) := by
  dsimp [rawCaseDArcBucket]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

private theorem rawCaseDArcBucket_valid {θ t : ℕ} (hθ : 7 ≤ θ) (ht : 2 ≤ t)
    (j : Fin (2 * θ + t - 1)) (a : Fin 3) :
    match rawCaseDArcBucket θ t j a with
    | .inl (.pairS i side) => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
    | .inl (.pairM i side) => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
    | .inl (.pairB i side) => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
    | .inl (.tail m _) => m < t
    | _ => True := by
  rcases j with ⟨j, hj⟩
  rcases eq_or_ne j 0 with rfl | _; · rw [rawCaseDArcBucket_of_zero]; fin_cases a <;> trivial
  rcases eq_or_ne j 1 with rfl | _; · rw [rawCaseDArcBucket_of_one]; fin_cases a <;> trivial
  rcases eq_or_ne j 2 with rfl | _; · rw [rawCaseDArcBucket_of_two]; fin_cases a <;> trivial
  rcases eq_or_ne j 3 with rfl | _; · rw [rawCaseDArcBucket_of_three]; fin_cases a <;> trivial
  by_cases hj_lo : j < 2 * θ - 5
  · have hdiv_lo : 2 ≤ (j + 1) / 2 := by omega
    have hdiv_hi : (j + 1) / 2 ≤ θ - 3 := by omega
    by_cases hodd : j % 2 = 1
    · have hdiv_odd : 3 ≤ (j + 1) / 2 := by omega
      rw [rawCaseDArcBucket_of_pair_odd hj (by omega) hj_lo hodd]
      fin_cases a <;> exact ⟨hdiv_lo, hdiv_hi, fun _ ↦ hdiv_odd⟩
    · rw [rawCaseDArcBucket_of_pair_even hj (by omega) hj_lo hodd]
      fin_cases a <;> exact ⟨hdiv_lo, hdiv_hi, fun h ↦ absurd h (by decide)⟩
  rcases eq_or_ne j (2 * θ - 5) with rfl | _
  · rw [rawCaseDArcBucket_of_top0 hθ]; fin_cases a <;> trivial
  rcases eq_or_ne j (2 * θ - 4) with rfl | _
  · rw [rawCaseDArcBucket_of_top1 hθ]; fin_cases a <;> trivial
  rcases eq_or_ne j (2 * θ - 3) with rfl | _
  · rw [rawCaseDArcBucket_of_top2 hθ]; fin_cases a <;> trivial
  rcases eq_or_ne j (2 * θ - 2) with rfl | _
  · rw [rawCaseDArcBucket_of_top3 hθ]; fin_cases a <;> trivial
  rw [rawCaseDArcBucket_of_tail hθ hj (by omega)]; dsimp only; omega

private theorem caseDArcBucket_valid {θ t : ℕ} (hθ : 7 ≤ θ) (ht : 2 ≤ t)
    (j : Fin (2 * θ + t - 1)) (a : Fin 3) :
    match caseDArcBucket θ t j a with
    | .inl (.pairS i side) => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
    | .inl (.pairM i side) => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
    | .inl (.pairB i side) => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
    | .inl (.tail m _) => m < t
    | _ => True :=
  rawCaseDArcBucket_valid hθ ht j (if caseDFlip θ t j then swap02 a else a)

private def caseDBucketTriangle (θ : ℕ) : Sum CaseCDBucket (Fin 12) → ℕ
  | .inl (.small01 idx) => idx.1 | .inl (.med0 idx) => idx.1
  | .inl (.med1 idx) => idx.1 + 2 | .inl (.big01 idx) => idx.1
  | .inl (.pairS i side) | .inl (.pairM i side) | .inl (.pairB i side) =>
    if side then 2 * i else 2 * i - 1
  | .inl (.tail m _) => 2 * θ - 1 + m | .inr k => 2 * θ - 5 + k.1 / 3

private theorem caseDBucketTriangle_rawCaseDArcBucket {θ t : ℕ} (hθ : 7 ≤ θ) (_ht : 2 ≤ t)
    (j : Fin (2 * θ + t - 1)) (a : Fin 3) :
    caseDBucketTriangle θ (rawCaseDArcBucket θ t j a) = j.1 := by
  rcases j with ⟨j, hj⟩
  rcases eq_or_ne j 0 with rfl | _; · rw [rawCaseDArcBucket_of_zero]; fin_cases a <;> rfl
  rcases eq_or_ne j 1 with rfl | _; · rw [rawCaseDArcBucket_of_one]; fin_cases a <;> rfl
  rcases eq_or_ne j 2 with rfl | _; · rw [rawCaseDArcBucket_of_two]; fin_cases a <;> rfl
  rcases eq_or_ne j 3 with rfl | _; · rw [rawCaseDArcBucket_of_three]; fin_cases a <;> rfl
  by_cases hj_lo : j < 2 * θ - 5
  · by_cases hodd : j % 2 = 1
    · rw [rawCaseDArcBucket_of_pair_odd hj (by omega) hj_lo hodd]
      fin_cases a <;> dsimp [caseDBucketTriangle] <;> omega
    · rw [rawCaseDArcBucket_of_pair_even hj (by omega) hj_lo hodd]
      fin_cases a <;> dsimp [caseDBucketTriangle] <;> omega
  rcases eq_or_ne j (2 * θ - 5) with rfl | _
  · rw [rawCaseDArcBucket_of_top0 hθ (by omega)]; fin_cases a <;> simp [caseDBucketTriangle]
  rcases eq_or_ne j (2 * θ - 4) with rfl | _
  · rw [rawCaseDArcBucket_of_top1 hθ (by omega)]
    fin_cases a <;> simp [caseDBucketTriangle] <;> omega
  rcases eq_or_ne j (2 * θ - 3) with rfl | _
  · rw [rawCaseDArcBucket_of_top2 hθ (by omega)]
    fin_cases a <;> simp [caseDBucketTriangle] <;> omega
  rcases eq_or_ne j (2 * θ - 2) with rfl | _
  · rw [rawCaseDArcBucket_of_top3 hθ (by omega)]
    fin_cases a <;> simp [caseDBucketTriangle] <;> omega
  rw [rawCaseDArcBucket_of_tail hθ hj (by omega)]; dsimp [caseDBucketTriangle]; omega

private lemma rawCaseDArcBucket_inj {θ t : ℕ} (hθ : 7 ≤ θ) (ht : 2 ≤ t)
    {j₁ j₂ : Fin (2 * θ + t - 1)} {a₁ a₂ : Fin 3}
    (heq : rawCaseDArcBucket θ t j₁ a₁ = rawCaseDArcBucket θ t j₂ a₂) : j₁ = j₂ ∧ a₁ = a₂ := by
  have hj : j₁ = j₂ := by
    ext
    calc j₁.1 = caseDBucketTriangle θ (rawCaseDArcBucket θ t j₁ a₁) :=
          (caseDBucketTriangle_rawCaseDArcBucket hθ ht j₁ a₁).symm
      _ = caseDBucketTriangle θ (rawCaseDArcBucket θ t j₂ a₂) :=
          congrArg (caseDBucketTriangle θ) heq
      _ = j₂.1 := caseDBucketTriangle_rawCaseDArcBucket hθ ht j₂ a₂
  subst hj; refine ⟨rfl, ?_⟩
  rcases j₁ with ⟨j, hj⟩
  rcases fin3_cases a₁ with rfl | rfl | rfl <;> rcases fin3_cases a₂ with rfl | rfl | rfl <;>
    first
    | rfl
    | (rcases eq_or_ne j 0 with rfl | _
       · rw [rawCaseDArcBucket_of_zero, rawCaseDArcBucket_of_zero] at heq; cases heq
       rcases eq_or_ne j 1 with rfl | _
       · rw [rawCaseDArcBucket_of_one, rawCaseDArcBucket_of_one] at heq; cases heq
       rcases eq_or_ne j 2 with rfl | _
       · rw [rawCaseDArcBucket_of_two, rawCaseDArcBucket_of_two] at heq; cases heq
       rcases eq_or_ne j 3 with rfl | _
       · rw [rawCaseDArcBucket_of_three, rawCaseDArcBucket_of_three] at heq; cases heq
       by_cases hj_lo : j < 2 * θ - 5
       · by_cases hodd : j % 2 = 1
         · rw [rawCaseDArcBucket_of_pair_odd hj (by omega) hj_lo hodd,
             rawCaseDArcBucket_of_pair_odd hj (by omega) hj_lo hodd] at heq; cases heq
         · rw [rawCaseDArcBucket_of_pair_even hj (by omega) hj_lo hodd,
             rawCaseDArcBucket_of_pair_even hj (by omega) hj_lo hodd] at heq; cases heq
       rcases eq_or_ne j (2 * θ - 5) with rfl | _
       · rw [rawCaseDArcBucket_of_top0 hθ (by omega),
           rawCaseDArcBucket_of_top0 hθ (by omega)] at heq; cases heq
       rcases eq_or_ne j (2 * θ - 4) with rfl | _
       · rw [rawCaseDArcBucket_of_top1 hθ (by omega),
           rawCaseDArcBucket_of_top1 hθ (by omega)] at heq; cases heq
       rcases eq_or_ne j (2 * θ - 3) with rfl | _
       · rw [rawCaseDArcBucket_of_top2 hθ (by omega),
           rawCaseDArcBucket_of_top2 hθ (by omega)] at heq; cases heq
       rcases eq_or_ne j (2 * θ - 2) with rfl | _
       · rw [rawCaseDArcBucket_of_top3 hθ (by omega),
           rawCaseDArcBucket_of_top3 hθ (by omega)] at heq; cases heq
       rw [rawCaseDArcBucket_of_tail hθ hj (by omega),
         rawCaseDArcBucket_of_tail hθ hj (by omega)] at heq; cases heq)

private theorem caseDArcBucket_inj {θ t : ℕ} (hθ : 7 ≤ θ) (ht : 2 ≤ t)
    {j₁ j₂ : Fin (2 * θ + t - 1)} {a₁ a₂ : Fin 3}
    (heq : caseDArcBucket θ t j₁ a₁ = caseDArcBucket θ t j₂ a₂) : j₁ = j₂ ∧ a₁ = a₂ := by
  obtain ⟨rfl, ha⟩ := rawCaseDArcBucket_inj hθ ht heq; refine ⟨rfl, ?_⟩
  by_cases hfl : caseDFlip θ t j₁ = true
  · simp only [hfl, ↓reduceIte] at ha; exact swap02_inj ha
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at ha; exact ha

private lemma signedPairSmall_caseD {θ i : ℕ} (hθ : 1 ≤ θ) (side fl : Bool) :
    signedPairSmall (2 * θ - 1) i side fl =
      if fl then if side then -(2 * (θ : ℤ) - 1 - (i : ℤ)) else 2 * (θ : ℤ) - 1 - (i : ℤ)
      else if side then 2 * (θ : ℤ) - 1 - (i : ℤ) else -(2 * (θ : ℤ) - 1 - (i : ℤ)) := by
  have h2θ1 : ((2 * θ - 1 : ℕ) : ℤ) = 2 * (θ : ℤ) - 1 := by omega
  simp only [signedPairSmall_def, pairSmall_def, h2θ1]; cases fl <;> cases side <;> simp

private lemma signedPairMed_caseD {θ t i : ℕ} (hθ : 1 ≤ θ) (side fl : Bool) :
    signedPairMed (2 * θ - 1) (6 * θ + 3 * t - 2) i side fl =
      if fl then
        if side then -(4 * (θ : ℤ) + 3 * (t : ℤ) - 1 - 3 * (i : ℤ) - 2)
        else 4 * (θ : ℤ) + 3 * (t : ℤ) - 1 - 3 * (i : ℤ)
      else
        if side then 4 * (θ : ℤ) + 3 * (t : ℤ) - 1 - 3 * (i : ℤ) - 2
        else -(4 * (θ : ℤ) + 3 * (t : ℤ) - 1 - 3 * (i : ℤ)) := by
  have h2θ1 : ((2 * θ - 1 : ℕ) : ℤ) = 2 * (θ : ℤ) - 1 := by omega
  have h6θ : ((6 * θ + 3 * t - 2 : ℕ) : ℤ) = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by omega
  simp only [signedPairMed_def, pairMed_def, h2θ1,
    h6θ]; cases fl <;> cases side <;> simp <;> ring_nf

private lemma signedPairBig_caseD {θ t i : ℕ} (hθ : 1 ≤ θ) (side fl : Bool) :
    signedPairBig (6 * θ + 3 * t - 2) i side fl =
      if fl then
        if side then 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 - 4 * (i : ℤ) - 2
        else -(6 * (θ : ℤ) + 3 * (t : ℤ) - 2 - 4 * (i : ℤ))
      else
        if side then -(6 * (θ : ℤ) + 3 * (t : ℤ) - 2 - 4 * (i : ℤ) - 2)
        else 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 - 4 * (i : ℤ) := by
  have h6θ : ((6 * θ + 3 * t - 2 : ℕ) : ℤ) = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by omega
  simp only [signedPairBig_def, pairBig_def, h6θ]; cases fl <;> cases side <;> simp

private lemma caseDFlip_of_lt4 {θ t j : ℕ} (hj : j < 2 * θ + t - 1) (h4 : j < 4) :
    caseDFlip θ t ⟨j, hj⟩ = caseCDFlip01 θ t (θ - 3) := by
  dsimp [caseDFlip]; rw [ite_eq_left h4]

private theorem diffLabel_caseD_eq_bucket {θ t : ℕ} (hθ : 7 ≤ θ) (f' : Fin t × Fin 3 → ℤ)
    {j : Fin (2 * θ + t - 1)} {a b : Fin 3} (hab : (Digraph.directedCycle 3).Adj a b) :
    diffLabel (applyTriangleFlips (caseDFlip θ t) (caseDBaseLabel θ t f')) (j, a) (j, b) =
      caseDBucketValue θ t f' (caseDArcBucket θ t j a) := by
  have hadj : (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3)).Adj
      (j, a) (j, b) :=
    (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab⟩)
  rw [applyTriangleFlips_diffLabel _ _ hadj]
  rcases j with ⟨j, hj⟩
  rcases eq_or_ne j 0 with rfl | h0
  · dsimp [caseDArcBucket]; rw [caseDFlip_of_lt4 hj (by omega)]
    rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl01 : caseCDFlip01 θ t (θ - 3) <;>
      simp [rawCaseDArcBucket_of_zero, swap02, triArcDiff_caseD_zero hθ f',
        caseDBucketValue, caseDPrefixBucketValue, hfl01]
  rcases eq_or_ne j 1 with rfl | h1
  · dsimp [caseDArcBucket]; rw [caseDFlip_of_lt4 hj (by omega)]
    rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl01 : caseCDFlip01 θ t (θ - 3) <;>
      simp [rawCaseDArcBucket_of_one, swap02, triArcDiff_caseD_one hθ f',
        caseDBucketValue, caseDPrefixBucketValue, hfl01]
  rcases eq_or_ne j 2 with rfl | h2
  · dsimp [caseDArcBucket]; rw [caseDFlip_of_lt4 hj (by omega)]
    rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl01 : caseCDFlip01 θ t (θ - 3) <;>
      simp [rawCaseDArcBucket_of_two, swap02, triArcDiff_caseD_two hθ f',
        caseDBucketValue, caseDPrefixBucketValue, hfl01]
  rcases eq_or_ne j 3 with rfl | h3
  · dsimp [caseDArcBucket]; rw [caseDFlip_of_lt4 hj (by omega)]
    rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl01 : caseCDFlip01 θ t (θ - 3) <;>
      simp [rawCaseDArcBucket_of_three, swap02, triArcDiff_caseD_three hθ f',
        caseDBucketValue, caseDPrefixBucketValue, hfl01]
  by_cases hj_lo : j < 2 * θ - 5
  · have hfl : caseDFlip θ t ⟨j, hj⟩ = pairFlip (2 * θ - 1) ((j + 1) / 2) := by
      dsimp [caseDFlip]; rw [ite_eq_right (by omega), ite_eq_left hj_lo]
    dsimp [caseDArcBucket]; rw [hfl]
    by_cases hodd : j % 2 = 1
    · obtain ⟨i, hi_eq⟩ : ∃ i, j = 2 * i - 1 := ⟨(j + 1) / 2, by omega⟩
      have hj_eq : (⟨j, hj⟩ : Fin (2 * θ + t - 1)) = ⟨2 * i - 1, by omega⟩ := by ext; exact hi_eq
      rw [hj_eq]; have hi_simp : (j + 1) / 2 = i := by omega
      rw [hi_simp]; have hi_simp2 : (2 * i - 1 + 1) / 2 = i := by omega
      have hraw : ∀ c : Fin 3, rawCaseDArcBucket θ t ⟨2 * i - 1, by omega⟩ c =
          .inl (match c with
            | 0 => .pairB i false | 1 => .pairS i false | 2 => .pairM i false) := fun c ↦ by
        rw [rawCaseDArcBucket_of_pair_odd (by omega) (by omega) (by omega) (by omega), hi_simp2]
      have hpair := triArcDiff_caseD_pair_first (θ := θ) (t := t) (i := i) f' (by omega) (by omega)
      rcases fin3_cases a with rfl | rfl | rfl <;> cases hpf : pairFlip (2 * θ - 1) i <;>
        simp [hraw, swap02, hpair, caseDBucketValue, caseDPrefixBucketValue,
          signedPairSmall_def, signedPairMed_def, signedPairBig_def, hpf]
    · obtain ⟨i, hi_eq⟩ : ∃ i, j = 2 * i := ⟨(j + 1) / 2, by omega⟩
      have hj_eq : (⟨j, hj⟩ : Fin (2 * θ + t - 1)) = ⟨2 * i, by omega⟩ := by ext; exact hi_eq
      rw [hj_eq]; have hi_simp : (j + 1) / 2 = i := by omega
      rw [hi_simp]; have hi_simp2 : (2 * i + 1) / 2 = i := by omega
      have hraw : ∀ c : Fin 3, rawCaseDArcBucket θ t ⟨2 * i, by omega⟩ c =
          .inl (match c with
            | 0 => .pairS i true | 1 => .pairM i true | 2 => .pairB i true) := fun c ↦ by
        rw [rawCaseDArcBucket_of_pair_even (by omega) (by omega) (by omega) (by omega), hi_simp2]
      have hpair := triArcDiff_caseD_pair_second (θ := θ) (t := t) (i := i) f' (by omega) (by omega)
      rcases fin3_cases a with rfl | rfl | rfl <;> cases hpf : pairFlip (2 * θ - 1) i <;>
        simp [hraw, swap02, hpair, caseDBucketValue, caseDPrefixBucketValue,
          signedPairSmall_def, signedPairMed_def, signedPairBig_def, hpf]
  rcases triArcDiff_caseD_top hθ f' with ⟨hdt0, hdt1, hdt2, hdt3⟩
  rcases eq_or_ne j (2 * θ - 5) with rfl | htop0
  · have hfl : caseDFlip θ t ⟨2 * θ - 5, hj⟩ = caseDFlipTop2 θ t := by
      dsimp [caseDFlip]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    dsimp [caseDArcBucket]; rw [hfl]
    rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl2 : caseDFlipTop2 θ t <;>
      simp [rawCaseDArcBucket_of_top0 hθ hj, swap02, hdt0, caseDBucketValue,
        caseDTopBucketValue, hfl2]
  rcases eq_or_ne j (2 * θ - 4) with rfl | htop1
  · have hfl : caseDFlip θ t ⟨2 * θ - 4, hj⟩ = caseDFlipTop2 θ t := by
      dsimp [caseDFlip]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl]
    dsimp [caseDArcBucket]; rw [hfl]
    rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl2 : caseDFlipTop2 θ t <;>
      simp [rawCaseDArcBucket_of_top1 hθ hj, swap02, hdt1, caseDBucketValue,
        caseDTopBucketValue, hfl2]
  rcases eq_or_ne j (2 * θ - 3) with rfl | htop2
  · have hfl : caseDFlip θ t ⟨2 * θ - 3, hj⟩ = caseDFlipTop2 θ t := by
      dsimp [caseDFlip]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl]
    dsimp [caseDArcBucket]; rw [hfl]
    rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl2 : caseDFlipTop2 θ t <;>
      simp [rawCaseDArcBucket_of_top2 hθ hj, swap02, hdt2, caseDBucketValue,
        caseDTopBucketValue, hfl2]
  rcases eq_or_ne j (2 * θ - 2) with rfl | htop3
  · have hfl : caseDFlip θ t ⟨2 * θ - 2, hj⟩ = caseDFlipTop1 θ t := by
      dsimp [caseDFlip]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    dsimp [caseDArcBucket]; rw [hfl]
    rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl1 : caseDFlipTop1 θ t <;>
      simp [rawCaseDArcBucket_of_top3 hθ hj, swap02, hdt3, caseDBucketValue,
        caseDTopBucketValue, hfl1]
  have hfl : caseDFlip θ t ⟨j, hj⟩ = false := by
    dsimp [caseDFlip]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  let m : Fin t := ⟨j - (2 * θ - 1), by omega⟩
  have hm_eq : (⟨j, hj⟩ : Fin (2 * θ + t - 1)) = ⟨2 * θ - 1 + m.1, by omega⟩ := by
    ext; dsimp [m]; omega
  dsimp [caseDArcBucket]; rw [hfl, hm_eq, rawCaseDArcBucket_of_tail hθ (by omega) (by omega)]
  dsimp [caseDBucketValue, caseDPrefixBucketValue]; rw [dite_eq_left (by omega)]
  have hm_idx : (⟨2 * θ - 1 + m.1 - (2 * θ - 1), by omega⟩ : Fin t) = m := by ext; dsimp; omega
  rw [hm_idx]; exact triArcDiff_caseD_tail hθ f' m a

end CaseDDifferenceLabels

section CaseDMain

private lemma caseD_tail_abs_le {t : ℕ} {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ ⦃u v⦄, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj u v →
      arcMagnitude f' u v ≤ 3 * (t : ℤ) - 2)
    (m : Fin t) (a : Fin 3) : |triArcDiff (fun c ↦ f' (m, c)) a| ≤ 3 * (t : ℤ) - 2 :=
  fin3_outgoing_triArcDiff_abs_le
    (fun a' b' hab' ↦ hf'_max (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab'⟩)) a

private theorem caseDTopBucketValue_inj {θ t : ℕ} (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {k₁ k₂ : Fin 12} (heq : caseDTopBucketValue θ t k₁ = caseDTopBucketValue θ t k₂) : k₁ = k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> first
    | rfl
    | (dsimp [caseDTopBucketValue] at heq
       cases caseDFlipTop1 θ t <;> cases caseDFlipTop2 θ t <;> split_ifs at heq <;> omega)

private theorem caseD_no_top_pairM_collision {θ t i : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t) (_hi2 : 2 ≤ i) (hiN : i ≤ θ - 3)
    (side : Bool) (k : Fin 12) :
    signedPairMed (2 * θ - 1) (6 * θ + 3 * t - 2) i side (pairFlip (2 * θ - 1) i) ≠
      caseDTopBucketValue θ t k := by
  intro heq; have hi_le : (i : ℤ) ≤ (θ : ℤ) - 3 := by omega
  rw [signedPairMed_caseD (by omega)] at heq
  rcases eq_or_ne k 3 with rfl | hk3
  · cases hpf : pairFlip (2 * θ - 1) i <;> cases hpf2 : pairFlip (2 * θ - 1) (2 * t - 2) <;>
      cases side <;> simp only [caseDTopBucketValue, caseDFlipTop2, hpf, hpf2, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq <;>
      first | omega | (have hi_eq : i = 2 * t - 2 := by omega
                       subst hi_eq; rw [hpf] at hpf2; cases hpf2)
  · rcases eq_or_ne k 11 with rfl | hk11
    · cases hpf : pairFlip (2 * θ - 1) i <;> cases hpf1 : pairFlip (2 * θ - 1) (2 * t) <;>
        cases side <;> simp only [caseDTopBucketValue, caseDFlipTop1, hpf, hpf1, Bool.not_false,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq <;>
        first | omega | (have hi_eq : i = 2 * t := by omega
                         subst hi_eq; rw [hpf] at hpf1; cases hpf1)
    · fin_cases k <;> first | exact absurd rfl hk3 | exact absurd rfl hk11 |
        (cases side <;> cases pairFlip (2 * θ - 1) i <;>
         cases caseDFlipTop1 θ t <;> cases caseDFlipTop2 θ t <;>
         simp only [caseDTopBucketValue, Bool.false_eq_true, ↓reduceIte] at heq <;> omega)

private lemma abs_caseDPrefixBucketValue_pairS {θ t i : ℕ} (hθ : 7 ≤ θ) (hi : i ≤ θ - 3)
    (f' : Fin t × Fin 3 → ℤ) (s : Bool) :
    |caseDPrefixBucketValue θ t f' (.pairS i s)| = 2 * (θ : ℤ) - 1 - (i : ℤ) := by
  have hi_le : (i : ℤ) ≤ (θ : ℤ) - 3 := by omega
  dsimp [caseDPrefixBucketValue]; rw [signedPairSmall_caseD (by omega)]
  cases s <;> cases hfl : pairFlip (2 * θ - 1) i
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      abs_neg, abs_of_pos (by omega)]
  · rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, abs_of_pos (by omega)]
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl, abs_of_pos (by omega)]
  · rw [ite_eq_left rfl, ite_eq_left rfl, abs_neg, abs_of_pos (by omega)]

private lemma abs_caseDPrefixBucketValue_pairM {θ t i : ℕ} (hθ : 7 ≤ θ) (hiN : i ≤ θ - 3)
    (f' : Fin t × Fin 3 → ℤ) (s : Bool) :
    |caseDPrefixBucketValue θ t f' (.pairM i s)| =
      4 * (θ : ℤ) + 3 * (t : ℤ) - 1 - 3 * (i : ℤ) - if s then 2 else 0 := by
  have hi_le : (i : ℤ) ≤ (θ : ℤ) - 3 := by omega
  dsimp [caseDPrefixBucketValue]; rw [signedPairMed_caseD (by omega)]
  cases s <;> cases hfl : pairFlip (2 * θ - 1) i
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true, abs_neg, abs_of_pos (by omega)]; omega
  · rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true, abs_of_pos (by omega)]; omega
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl, ite_eq_left rfl, abs_of_pos (by omega)]
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, abs_neg, abs_of_pos (by omega)]

private lemma abs_caseDPrefixBucketValue_pairB {θ t i : ℕ} (hθ : 7 ≤ θ) (hiN : i ≤ θ - 3)
    (f' : Fin t × Fin 3 → ℤ) (s : Bool) :
    |caseDPrefixBucketValue θ t f' (.pairB i s)| =
      6 * (θ : ℤ) + 3 * (t : ℤ) - 2 - 4 * (i : ℤ) - if s then 2 else 0 := by
  have hi_le : (i : ℤ) ≤ (θ : ℤ) - 3 := by omega
  dsimp [caseDPrefixBucketValue]; rw [signedPairBig_caseD (by omega)]
  cases s <;> cases hfl : pairFlip (2 * θ - 1) i
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true, abs_of_pos (by omega)]; omega
  · rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true, abs_neg, abs_of_pos (by omega)]; omega
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl, ite_eq_left rfl,
      abs_neg, abs_of_pos (by omega)]
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, abs_of_pos (by omega)]

private lemma caseDPrefixBucketValue_of_tail {θ t m : ℕ} (hm : m < t)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    caseDPrefixBucketValue θ t f' (.tail m a) = triArcDiff (fun c ↦ f' (⟨m, hm⟩, c)) a := by
  dsimp [caseDPrefixBucketValue]; exact dite_eq_left hm

private theorem caseDPrefixBucketValue_bounds {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ ⦃p q⦄, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ 3 * (t : ℤ) - 2)
    (b : CaseCDBucket)
    (hv : match b with
      | .pairS i side => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
      | .pairM i side => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
      | .pairB i side => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
      | .tail m _ => m < t
      | _ => True) :
    match b with
    | .small01 _ => 2 * (θ : ℤ) - 2 ≤ |caseDPrefixBucketValue θ t f' b| ∧
        |caseDPrefixBucketValue θ t f' b| ≤ 2 * (θ : ℤ) - 1
    | .pairS _ _ => (θ : ℤ) + 2 ≤ |caseDPrefixBucketValue θ t f' b| ∧
        |caseDPrefixBucketValue θ t f' b| ≤ 2 * (θ : ℤ) - 3
    | .med0 _ => 4 * (θ : ℤ) + 3 * (t : ℤ) - 6 ≤ |caseDPrefixBucketValue θ t f' b| ∧
        |caseDPrefixBucketValue θ t f' b| ≤ 4 * (θ : ℤ) + 3 * (t : ℤ) - 4
    | .med1 _ => |caseDPrefixBucketValue θ t f' b| = 4 * (θ : ℤ) + 3 * (t : ℤ) - 7 ∨
        |caseDPrefixBucketValue θ t f' b| = 4 * (θ : ℤ) + 3 * (t : ℤ) - 5
    | .pairM _ _ => (θ : ℤ) + 3 * (t : ℤ) + 6 ≤ |caseDPrefixBucketValue θ t f' b| ∧
        |caseDPrefixBucketValue θ t f' b| ≤ 4 * (θ : ℤ) + 3 * (t : ℤ) - 9
    | .big01 _ => 6 * (θ : ℤ) + 3 * (t : ℤ) - 9 ≤ |caseDPrefixBucketValue θ t f' b| ∧
        |caseDPrefixBucketValue θ t f' b| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 5
    | .pairB _ _ => 2 * (θ : ℤ) + 3 * (t : ℤ) + 8 ≤ |caseDPrefixBucketValue θ t f' b| ∧
        |caseDPrefixBucketValue θ t f' b| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 10
    | .tail _ _ => |caseDPrefixBucketValue θ t f' b| ≤ 3 * (t : ℤ) - 2 := by
  have hθ : 7 ≤ θ := by omega
  cases b with
  | small01 idx =>
    fin_cases idx <;> dsimp [caseDPrefixBucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | pairS i s => rcases hv with ⟨hi2, hiN, _⟩; rw [abs_caseDPrefixBucketValue_pairS hθ hiN]; omega
  | med0 idx =>
    fin_cases idx <;> dsimp [caseDPrefixBucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | med1 idx =>
    fin_cases idx
    · right; dsimp [caseDPrefixBucketValue]; cases caseCDFlip01 θ t (θ - 3) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [abs_eq (by omega)] <;> omega
    · left; dsimp [caseDPrefixBucketValue]; cases caseCDFlip01 θ t (θ - 3) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [abs_eq (by omega)] <;> omega
  | pairM i s =>
    rcases hv with ⟨hi2, hiN, hi3⟩; rw [abs_caseDPrefixBucketValue_pairM hθ hiN]
    cases s
    · have hi3' : 3 ≤ i := hi3 rfl; rw [ite_eq_right Bool.false_ne_true]; omega
    · rw [ite_eq_left rfl]; omega
  | big01 idx =>
    fin_cases idx <;> dsimp [caseDPrefixBucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | pairB i s =>
    rcases hv with ⟨hi2, hiN, _⟩; rw [abs_caseDPrefixBucketValue_pairB hθ hiN]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  | tail m a => rw [caseDPrefixBucketValue_of_tail hv]; exact caseD_tail_abs_le hf'_max ⟨m, hv⟩ a

private lemma caseDTopBucketValue_abs_le {θ t : ℕ} (hθ : 7 ≤ θ) (k : Fin 12) :
    |caseDTopBucketValue θ t k| ≤ 2 * (θ : ℤ) + 3 * (t : ℤ) + 5 := by
  fin_cases k <;> dsimp [caseDTopBucketValue] <;>
    cases caseDFlipTop1 θ t <;> cases caseDFlipTop2 θ t <;> split_ifs <;> rw [abs_le] <;> omega

private lemma caseDTopBucketValue_range {θ t : ℕ} (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    (k : Fin 12) :
    (θ : ℤ) - 2 ≤ |caseDTopBucketValue θ t k| ∧
      (|caseDTopBucketValue θ t k| ≤ (θ : ℤ) + 1 ∨ 2 * (θ : ℤ) ≤ |caseDTopBucketValue θ t k|) := by
  fin_cases k <;> dsimp [caseDTopBucketValue] <;>
    cases caseDFlipTop1 θ t <;> cases caseDFlipTop2 θ t <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)

private theorem caseD_no_top_pairB_collision {θ t i : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t) (_hi2 : 2 ≤ i) (hiN : i ≤ θ - 3)
    (side : Bool) (k : Fin 12) :
    signedPairBig (6 * θ + 3 * t - 2) i side (pairFlip (2 * θ - 1) i) ≠
      caseDTopBucketValue θ t k := by
  have hθ : 7 ≤ θ := by omega
  have htop := caseDTopBucketValue_abs_le (t := t) hθ k
  have hbig : 2 * (θ : ℤ) + 3 * (t : ℤ) + 8 ≤
      |signedPairBig (6 * θ + 3 * t - 2) i side (pairFlip (2 * θ - 1) i)| := by
    rw [signedPairBig_caseD (by omega)]
    split_ifs <;> first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
  intro heq; rw [heq] at hbig; omega

private def caseDPrefixBucketOk (θ t : ℕ) : CaseCDBucket → Prop
  | .pairS i side => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
  | .pairM i side => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
  | .pairB i side => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
  | .tail m _ => m < t
  | _ => True

private def caseDPrefixBucketRank : CaseCDBucket → ℕ
  | .tail _ _ => 0 | .pairS _ _ => 1 | .small01 _ => 2 | .pairM _ _ => 3
  | .med1 _ => 4 | .med0 _ => 5 | .pairB _ _ => 6 | .big01 _ => 7

private theorem caseDPrefixBucketValue_inj_tail {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ ⦃p q⦄, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ 3 * (t : ℤ) - 2)
    {m₁ : ℕ} {a₁ : Fin 3} (hv₁ : m₁ < t) {b₂ : CaseCDBucket}
    (hv₂ : caseDPrefixBucketOk θ t b₂)
    (heq : caseDPrefixBucketValue θ t f' (.tail m₁ a₁) = caseDPrefixBucketValue θ t f' b₂) :
    CaseCDBucket.tail m₁ a₁ = b₂ := by
  have habs := congrArg abs heq
  have hb₁ := caseDPrefixBucketValue_bounds hθ_eq ht hf'_max (.tail m₁ a₁) hv₁
  have hb₂ := caseDPrefixBucketValue_bounds hθ_eq ht hf'_max b₂ hv₂
  cases b₂ with
  | tail m₂ a₂ =>
    dsimp [caseDPrefixBucketOk] at hv₂; dsimp [caseDPrefixBucketValue] at heq
    rw [dite_eq_left hv₁, dite_eq_left hv₂] at heq
    let next : Fin 3 → Fin 3 := fun a ↦ match a with | 0 => 1 | 1 => 2 | 2 => 0
    have hcyc : ∀ a : Fin 3, (Digraph.directedCycle 3).Adj a (next a) := fun a ↦ by
      fin_cases a <;> rw [Digraph.directedCycle_adj] <;> decide
    have hadj₁' : (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj
        (⟨m₁, hv₁⟩, a₁) (⟨m₁, hv₁⟩, next a₁) :=
      (Digraph.disjointCopies_adj _ _ _ _).mpr ⟨rfl, hcyc a₁⟩
    have hadj₂' : (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj
        (⟨m₂, hv₂⟩, a₂) (⟨m₂, hv₂⟩, next a₂) :=
      (Digraph.disjointCopies_adj _ _ _ _).mpr ⟨rfl, hcyc a₂⟩
    have hd_eq : diffLabel f' (⟨m₁, hv₁⟩, a₁) (⟨m₁, hv₁⟩, next a₁) =
        diffLabel f' (⟨m₂, hv₂⟩, a₂) (⟨m₂, hv₂⟩, next a₂) := by
      have hd1 : diffLabel f' (⟨m₁, hv₁⟩, a₁) (⟨m₁, hv₁⟩, next a₁) =
          triArcDiff (fun c ↦ f' (⟨m₁, hv₁⟩, c)) a₁ := by fin_cases a₁ <;> rfl
      have hd2 : diffLabel f' (⟨m₂, hv₂⟩, a₂) (⟨m₂, hv₂⟩, next a₂) =
          triArcDiff (fun c ↦ f' (⟨m₂, hv₂⟩, c)) a₂ := by fin_cases a₂ <;> rfl
      rw [hd1, hd2]; exact heq
    have hpq := hf'_gdl.2 hadj₁' hadj₂' hd_eq
    obtain rfl : m₁ = m₂ := congrArg (fun x : Fin t × Fin 3 ↦ x.1.1) hpq.1
    obtain rfl : a₁ = a₂ := congrArg (fun x : Fin t × Fin 3 ↦ x.2) hpq.1
    rfl
  | _ => dsimp only at hb₁ hb₂; omega

private theorem caseDPrefixBucketValue_inj_non_tail {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ ⦃p q⦄, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ 3 * (t : ℤ) - 2)
    {b₁ b₂ : CaseCDBucket}
    (hv₁ : caseDPrefixBucketOk θ t b₁) (hv₂ : caseDPrefixBucketOk θ t b₂)
    (hnot1 : ∀ m a, b₁ ≠ .tail m a) (hnot2 : ∀ m a, b₂ ≠ .tail m a)
    (hrank : caseDPrefixBucketRank b₁ ≤ caseDPrefixBucketRank b₂)
    (heq : caseDPrefixBucketValue θ t f' b₁ = caseDPrefixBucketValue θ t f' b₂) : b₁ = b₂ := by
  have hθ : 7 ≤ θ := by omega
  have habs := congrArg abs heq
  have hb₁ := caseDPrefixBucketValue_bounds hθ_eq ht hf'_max b₁ hv₁
  have hb₂ := caseDPrefixBucketValue_bounds hθ_eq ht hf'_max b₂ hv₂
  cases b₁ with
  | tail m₁ a₁ => exact absurd rfl (hnot1 m₁ a₁)
  | pairS i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairS i₂ s₂ =>
      dsimp [caseDPrefixBucketOk] at hv₁ hv₂
      have hmag1 := abs_caseDPrefixBucketValue_pairS hθ hv₁.2.1 f' s₁
      have hmag2 := abs_caseDPrefixBucketValue_pairS hθ hv₂.2.1 f' s₂
      obtain rfl : i₁ = i₂ := by omega
      have hs_eq : s₁ = s₂ := by
        dsimp [caseDPrefixBucketValue] at heq
        rw [signedPairSmall_caseD (by omega), signedPairSmall_caseD (by omega)] at heq
        cases s₁ <;> cases s₂ <;> cases hfl : pairFlip (2 * θ - 1) i₁ <;>
          simp only [hfl, Bool.false_eq_true, eq_self, ↓reduceIte] at heq <;> first | rfl | omega
      subst hs_eq; rfl
    | _ => dsimp [caseDPrefixBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | small01 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | small01 idx₂ =>
      fin_cases idx₁ <;> fin_cases idx₂ <;>
        first | rfl | (dsimp [caseDPrefixBucketValue] at heq; split_ifs at heq <;> omega)
    | _ => dsimp [caseDPrefixBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | pairM i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairM i₂ s₂ =>
      dsimp [caseDPrefixBucketOk] at hv₁ hv₂
      have hmag1 := abs_caseDPrefixBucketValue_pairM hθ hv₁.2.1 f' s₁
      have hmag2 := abs_caseDPrefixBucketValue_pairM hθ hv₂.2.1 f' s₂
      obtain rfl : i₁ = i₂ := by
        cases s₁ <;> cases s₂ <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] at hmag1 hmag2 <;> omega
      obtain rfl : s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] at hmag1 hmag2 <;> first | rfl | omega
      rfl
    | pairB i₂ y₂ =>
      dsimp [caseDPrefixBucketOk] at hv₁ hv₂; dsimp [caseDPrefixBucketValue] at heq
      exact absurd heq.symm (exists_pairFlip_no_conflict (N := θ - 1)
        (by omega) (by omega) (by omega) hv₂.1 (by omega) hv₁.1 (by omega) y₂ s₁)
    | _ => dsimp [caseDPrefixBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | med1 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | med1 idx₂ =>
      fin_cases idx₁ <;> fin_cases idx₂ <;>
        first | rfl | (dsimp [caseDPrefixBucketValue] at heq; split_ifs at heq <;> omega)
    | med0 idx₂ =>
      fin_cases idx₁ <;> fin_cases idx₂ <;>
        (dsimp [caseDPrefixBucketValue] at heq; split_ifs at heq <;> omega)
    | pairB i₂ s₂ =>
      dsimp [caseDPrefixBucketOk] at hv₂; dsimp [caseDPrefixBucketValue] at heq
      exact absurd heq.symm
        (caseCD_no_pi1_med_collision (by omega) s₂ (caseCDFlip01 θ t (θ - 3)) idx₁)
    | _ => dsimp [caseDPrefixBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | med0 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | med0 idx₂ =>
      fin_cases idx₁ <;> fin_cases idx₂ <;>
        first | rfl | (dsimp [caseDPrefixBucketValue] at heq; split_ifs at heq <;> omega)
    | pairB i₂ s₂ =>
      dsimp [caseDPrefixBucketOk] at hv₂; dsimp [caseDPrefixBucketValue] at heq
      exact absurd heq.symm
        (caseCD_no_pi0_med_collision (by omega) (by omega) hv₂.1 (by omega) s₂ idx₁)
    | big01 _ => dsimp only at hb₁ hb₂; omega
    | _ => dsimp [caseDPrefixBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | pairB i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairB i₂ s₂ =>
      dsimp [caseDPrefixBucketOk] at hv₁ hv₂
      have hmag1 := abs_caseDPrefixBucketValue_pairB hθ hv₁.2.1 f' s₁
      have hmag2 := abs_caseDPrefixBucketValue_pairB hθ hv₂.2.1 f' s₂
      obtain rfl : i₁ = i₂ := by
        cases s₁ <;> cases s₂ <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] at hmag1 hmag2 <;> omega
      obtain rfl : s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] at hmag1 hmag2 <;> first | rfl | omega
      rfl
    | _ => dsimp [caseDPrefixBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | big01 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | big01 idx₂ =>
      fin_cases idx₁ <;> fin_cases idx₂ <;>
        first | rfl | (dsimp [caseDPrefixBucketValue] at heq; split_ifs at heq <;> omega)
    | _ => dsimp [caseDPrefixBucketRank] at hrank; dsimp only at hb₁ hb₂; omega

private theorem caseDPrefixBucketValue_inj {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ ⦃p q⦄, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ 3 * (t : ℤ) - 2)
    {b₁ b₂ : CaseCDBucket}
    (hv₁ : caseDPrefixBucketOk θ t b₁) (hv₂ : caseDPrefixBucketOk θ t b₂)
    (heq : caseDPrefixBucketValue θ t f' b₁ = caseDPrefixBucketValue θ t f' b₂) : b₁ = b₂ := by
  by_cases h1 : ∃ m a, b₁ = .tail m a
  · rcases h1 with ⟨m₁, a₁, rfl⟩; dsimp [caseDPrefixBucketOk] at hv₁
    exact caseDPrefixBucketValue_inj_tail hθ_eq ht hf'_gdl hf'_max hv₁ hv₂ heq
  · by_cases h2 : ∃ m a, b₂ = .tail m a
    · rcases h2 with ⟨m₂, a₂, rfl⟩; dsimp [caseDPrefixBucketOk] at hv₂
      exact (caseDPrefixBucketValue_inj_tail hθ_eq ht hf'_gdl hf'_max hv₂ hv₁ heq.symm).symm
    · have hnot1 : ∀ m a, b₁ ≠ .tail m a := fun m a h ↦ h1 ⟨m, a, h⟩
      have hnot2 : ∀ m a, b₂ ≠ .tail m a := fun m a h ↦ h2 ⟨m, a, h⟩
      by_cases hrank : caseDPrefixBucketRank b₁ ≤ caseDPrefixBucketRank b₂
      · exact caseDPrefixBucketValue_inj_non_tail hθ_eq ht hf'_max hv₁ hv₂
          hnot1 hnot2 hrank heq
      · exact (caseDPrefixBucketValue_inj_non_tail hθ_eq ht hf'_max hv₂ hv₁
          hnot2 hnot1 (by omega) heq.symm).symm

private theorem caseD_top_prefix_ne {θ t : ℕ} (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ ⦃u v⦄, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj u v →
      arcMagnitude f' u v ≤ 3 * (t : ℤ) - 2)
    (k : Fin 12) {b : CaseCDBucket} (hv : caseDPrefixBucketOk θ t b) :
    caseDTopBucketValue θ t k ≠ caseDPrefixBucketValue θ t f' b := by
  have hθ : 7 ≤ θ := by omega
  have htop_le := caseDTopBucketValue_abs_le (t := t) hθ k
  have htop_rng := caseDTopBucketValue_range hθ_eq ht k
  have hb := caseDPrefixBucketValue_bounds hθ_eq ht hf'_max b hv
  intro heq; have habs := congrArg abs heq
  cases b with
  | pairM i s => exact absurd heq.symm (caseD_no_top_pairM_collision hθ_eq ht hv.1 hv.2.1 s k)
  | pairB i s => exact absurd heq.symm (caseD_no_top_pairB_collision hθ_eq ht hv.1 hv.2.1 s k)
  | small01 _ | pairS _ _ | med0 _ | med1 _ | big01 _ | tail _ _ => dsimp only at hb; omega

private lemma caseDPrefixBucketOk_of_inl {θ t : ℕ} {b : CaseCDBucket}
    (hv : match (Sum.inl b : Sum CaseCDBucket (Fin 12)) with
      | .inl (.pairS i side) => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
      | .inl (.pairM i side) => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
      | .inl (.pairB i side) => 2 ≤ i ∧ i ≤ θ - 3 ∧ (side = false → 3 ≤ i)
      | .inl (.tail m _) => m < t
      | _ => True) : caseDPrefixBucketOk θ t b := by cases b <;> exact hv

private theorem caseD_labeling_is_gdl {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ ⦃u v⦄, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj u v →
      arcMagnitude f' u v ≤ 3 * (t : ℤ) - 2) :
    IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3))
      (applyTriangleFlips (caseDFlip θ t) (caseDBaseLabel θ t f')) := by
  have hθ : 7 ≤ θ := by omega
  let f := applyTriangleFlips (caseDFlip θ t) (caseDBaseLabel θ t f')
  have hbij : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card (Fin (2 * θ + t - 1) × Fin 3) : ℤ)) :=
    applyTriangleFlips_bijOn _ (caseDBaseLabel_bijOn hθ ht hf'_gdl.1)
  have hdiff_inj : ∀ {p₁ q₁ p₂ q₂ : Fin (2 * θ + t - 1) × Fin 3},
      (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3)).Adj p₁ q₁ →
      (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3)).Adj p₂ q₂ →
      diffLabel f p₁ q₁ = diffLabel f p₂ q₂ → p₁ = p₂ ∧ q₁ = q₂ := by
    rintro ⟨j₁, a₁⟩ ⟨k₁, b₁⟩ ⟨j₂, a₂⟩ ⟨k₂, b₂⟩ hadj₁ hadj₂ hdiff
    rw [Digraph.disjointCopies_adj] at hadj₁ hadj₂
    rcases hadj₁ with ⟨rfl, hab₁⟩; rcases hadj₂ with ⟨rfl, hab₂⟩
    rw [diffLabel_caseD_eq_bucket hθ f' hab₁, diffLabel_caseD_eq_bucket hθ f' hab₂] at hdiff
    have hv₁ := caseDArcBucket_valid hθ ht j₁ a₁; have hv₂ := caseDArcBucket_valid hθ ht j₂ a₂
    have hbuck : caseDArcBucket θ t j₁ a₁ = caseDArcBucket θ t j₂ a₂ := by
      cases hb1 : caseDArcBucket θ t j₁ a₁ with
      | inr k₁ =>
        cases hb2 : caseDArcBucket θ t j₂ a₂ with
        | inr k₂ =>
          rw [hb1, hb2] at hdiff; exact congrArg Sum.inr (caseDTopBucketValue_inj hθ_eq ht hdiff)
        | inl b₂ =>
          rw [hb1, hb2] at hdiff; rw [hb2] at hv₂
          exact absurd hdiff
            (caseD_top_prefix_ne hθ_eq ht hf'_max k₁ (caseDPrefixBucketOk_of_inl hv₂))
      | inl b₁ =>
        cases hb2 : caseDArcBucket θ t j₂ a₂ with
        | inr k₂ =>
          rw [hb1, hb2] at hdiff; rw [hb1] at hv₁
          exact absurd hdiff.symm
            (caseD_top_prefix_ne hθ_eq ht hf'_max k₂ (caseDPrefixBucketOk_of_inl hv₁))
        | inl b₂ =>
          rw [hb1, hb2] at hdiff; rw [hb1] at hv₁; rw [hb2] at hv₂
          exact congrArg Sum.inl (caseDPrefixBucketValue_inj hθ_eq ht hf'_gdl hf'_max
            (caseDPrefixBucketOk_of_inl hv₁) (caseDPrefixBucketOk_of_inl hv₂) hdiff)
    rcases caseDArcBucket_inj hθ ht hbuck with ⟨rfl, rfl⟩
    rw [Digraph.directedCycle_adj] at hab₁ hab₂
    exact ⟨rfl, Prod.ext rfl (Fin.ext (hab₁.symm.trans hab₂))⟩
  exact ⟨hbij, fun p₁ q₁ p₂ q₂ h₁ h₂ hd ↦ hdiff_inj h₁ h₂ hd⟩

private lemma caseDPrefixBucketValue_abs_le {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t) {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ ⦃u v⦄, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj u v →
      arcMagnitude f' u v ≤ 3 * (t : ℤ) - 2)
    (b : CaseCDBucket) (hv : caseDPrefixBucketOk θ t b) :
    |caseDPrefixBucketValue θ t f' b| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 5 := by
  have hb := caseDPrefixBucketValue_bounds hθ_eq ht hf'_max b hv
  cases b <;> dsimp only at hb <;> omega

private lemma caseDPrefixBucketValue_big01_ne_max {θ t : ℕ} (hθ : 7 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) {idx : Fin 4} (hidx : idx ≠ 1) :
    |caseDPrefixBucketValue θ t f' (.big01 idx)| ≠ 6 * (θ : ℤ) + 3 * (t : ℤ) - 5 := by
  fin_cases idx
  · dsimp [caseDPrefixBucketValue]; cases caseCDFlip01 θ t (θ - 3) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
  · exact absurd rfl hidx
  · dsimp [caseDPrefixBucketValue]; cases caseCDFlip01 θ t (θ - 3) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
  · dsimp [caseDPrefixBucketValue]; cases caseCDFlip01 θ t (θ - 3) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)

/-- Inductive step for **Case D** (`n = 2θ + t - 1`, `θ = 3t + 1`, `t ≥ 2`) of Lemma 7
(`Gracefull2019.tex`, lines 686–767). -/
theorem caseD_exists_bounded_labeling {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    (hind : HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) (3 * (t : ℤ) - 2)) :
    HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3))
      (3 * ((2 * θ + t - 1 : ℕ) : ℤ) - 2) := by
  have hθ : 7 ≤ θ := by omega
  obtain ⟨f', hf'_gdl, hf'_max, _⟩ := hind
  let f := applyTriangleFlips (caseDFlip θ t) (caseDBaseLabel θ t f')
  have hbound : 3 * ((2 * θ + t - 1 : ℕ) : ℤ) - 2 = 6 * (θ : ℤ) + 3 * (t : ℤ) - 5 := by omega
  refine ⟨f, caseD_labeling_is_gdl hθ_eq ht hf'_gdl hf'_max, ?_, ?_⟩
  · rintro ⟨j, a⟩ ⟨k, b⟩ hadj
    rw [Digraph.disjointCopies_adj] at hadj; rcases hadj with ⟨rfl, hab⟩
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_caseD_eq_bucket hθ f' hab, hbound]
    have hv := caseDArcBucket_valid hθ ht j a
    cases hb : caseDArcBucket θ t j a with
    | inr k =>
      have hk_le := caseDTopBucketValue_abs_le (t := t) hθ k; dsimp [caseDBucketValue]; omega
    | inl b' =>
      rw [hb] at hv
      exact caseDPrefixBucketValue_abs_le hθ_eq ht hf'_max b' (caseDPrefixBucketOk_of_inl hv)
  · rintro ⟨j₁, a₁⟩ ⟨k₁, b₁⟩ ⟨j₂, a₂⟩ ⟨k₂, b₂⟩ hadj₁ hadj₂ hm₁ hm₂
    rw [Digraph.disjointCopies_adj] at hadj₁ hadj₂
    rcases hadj₁ with ⟨rfl, hab₁⟩; rcases hadj₂ with ⟨rfl, hab₂⟩
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_caseD_eq_bucket hθ f' hab₁, hbound] at hm₁
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_caseD_eq_bucket hθ f' hab₂, hbound] at hm₂
    have h_is_big1 : ∀ (j : Fin (2 * θ + t - 1)) (a : Fin 3),
        |caseDBucketValue θ t f' (caseDArcBucket θ t j a)| = 6 * (θ : ℤ) + 3 * (t : ℤ) - 5 →
        caseDArcBucket θ t j a = .inl (.big01 1) := by
      intro j a hm; have hv := caseDArcBucket_valid hθ ht j a
      cases hb : caseDArcBucket θ t j a with
      | inr k =>
        rw [hb] at hm; have hk_le := caseDTopBucketValue_abs_le (t := t) hθ k
        dsimp [caseDBucketValue] at hm; omega
      | inl b' =>
        rw [hb] at hv hm
        have hb_bnds :=
          caseDPrefixBucketValue_bounds hθ_eq ht hf'_max b' (caseDPrefixBucketOk_of_inl hv)
        dsimp [caseDBucketValue] at hm
        cases b' with
        | big01 idx =>
          rcases eq_or_ne idx 1 with rfl | hidx
          · rfl
          · exact absurd hm (caseDPrefixBucketValue_big01_ne_max hθ f' hidx)
        | small01 _ | pairS _ _ | med0 _ | med1 _ | pairM _ _ | pairB _ _ | tail _ _ =>
          dsimp only at hb_bnds; omega
    rcases caseDArcBucket_inj hθ ht
      ((h_is_big1 j₁ a₁ hm₁).trans (h_is_big1 j₂ a₂ hm₂).symm) with ⟨rfl, rfl⟩
    rw [Digraph.directedCycle_adj] at hab₁ hab₂
    exact ⟨rfl, Prod.ext rfl (Fin.ext (hab₁.symm.trans hab₂))⟩

private lemma caseDBaseLabel_two {θ t : ℕ} (hθ : 7 ≤ θ) (f' : Fin t × Fin 3 → ℤ) (c : Fin 3) :
    caseDBaseLabel θ t f' (⟨2, by omega⟩, c) =
      match c with | 0 => 3 | 1 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 4 | 2 => 2 * (θ : ℤ) + 1 := by
  rw [caseDBaseLabel_eq_caseCBaseLabel f' (j := (⟨2, by omega⟩ : Fin (2 * θ + t - 1)))
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
    caseCBaseLabel_lt_four (by omega) (by omega : 2 < 4) f']
  rfl

/-- Lemma 8 (`Gracefull2019.tex`, lines 840–845), **Case D**:
`\overrightarrow{C_4} + n\overrightarrow{C_3}` admits a graceful difference labeling when
`n + 1 = 2θ + t - 1` falls in Case D (`θ = 3t + 1`). -/
theorem caseD_exists_c4_labeling {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    (hind : HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) (3 * (t : ℤ) - 2)) :
    HasGracefulDifferenceLabeling
      ((Digraph.directedCycle 4).sum
        (Digraph.disjointCopies (Fin (2 * θ + t - 2)) (Digraph.directedCycle 3))) := by
  have hθ : 7 ≤ θ := by omega
  obtain ⟨f', hf'_gdl, hf'_max, _⟩ := hind
  let f := applyTriangleFlips (caseDFlip θ t) (caseDBaseLabel θ t f')
  refine caseCD_insertC4_gdl (by omega) ht (caseCDFlip01 θ t (θ - 3))
    (caseD_labeling_is_gdl hθ_eq ht hf'_gdl hf'_max) ?_ ?_
  · intro a
    have hfl : caseDFlip θ t ⟨2, by omega⟩ = caseCDFlip01 θ t (θ - 3) := by simp [caseDFlip]
    cases hfl' : caseCDFlip01 θ t (θ - 3) <;> rcases fin3_cases a with rfl | rfl | rfl <;>
      simp only [applyTriangleFlips_def, flipTriangle_def, hfl, hfl',
        caseDBaseLabel_two hθ f'] <;> rfl
  · intro j a b hj2 hab
    rw [diffLabel_caseD_eq_bucket hθ f' hab]
    have hv := caseDArcBucket_valid hθ ht j a
    cases hbk : caseDArcBucket θ t j a with
    | inr k =>
      have hk_le := caseDTopBucketValue_abs_le (t := t) hθ k; rw [abs_le] at hk_le
      dsimp [caseDBucketValue]; refine ⟨by omega, ?_⟩; intro h; rw [abs_eq (by omega)] at h; omega
    | inl b' =>
      rw [hbk] at hv
      have hb_bnds :=
        caseDPrefixBucketValue_bounds hθ_eq ht hf'_max b' (caseDPrefixBucketOk_of_inl hv)
      cases b' with
      | big01 idx =>
        fin_cases idx <;> first
          | (exfalso; let a₂ : Fin 3 := if caseDFlip θ t ⟨2, by omega⟩ then 2 else 0
             have h_t3 : caseDArcBucket θ t ⟨2, by omega⟩ a₂ = .inl (.big01 2) := by
               dsimp [caseDArcBucket, a₂]; split_ifs <;> rfl
             exact hj2 (congrArg Fin.val (caseDArcBucket_inj hθ ht (hbk.trans h_t3.symm)).1))
          | (dsimp [caseDBucketValue, caseDPrefixBucketValue]
             cases caseCDFlip01 θ t (θ - 3) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
               refine ⟨by omega, ?_⟩ <;> (intro h; rw [abs_eq (by omega)] at h; omega))
      | pairB i s =>
        dsimp only at hv; dsimp [caseDBucketValue, caseDPrefixBucketValue]
        rw [signedPairBig_caseD (by omega)]
        split_ifs <;> refine ⟨by omega, ?_⟩ <;> (intro h; rw [abs_eq (by omega)] at h; omega)
      | small01 _ | pairS _ _ | med0 _ | med1 _ | pairM _ _ | tail _ _ =>
        dsimp only at hb_bnds; dsimp [caseDBucketValue]
        rcases abs_cases (caseDPrefixBucketValue θ t f' _) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
          rw [habs] at hb_bnds <;> refine ⟨?_, by omega⟩ <;> split_ifs <;> omega

end CaseDMain

end Papers.arxiv_1908_11300
