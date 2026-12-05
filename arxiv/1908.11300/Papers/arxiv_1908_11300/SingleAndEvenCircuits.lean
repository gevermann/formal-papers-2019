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

public import Papers.arxiv_1908_11300.Defs

/-!
# Single Circuits, Even Circuit Extensions, and Small Odd-Circuit Combinations

This module formalizes Lemmas 1 through 6 of Hertz and Picouleau (2019), establishing graceful
difference labelings (`gdl`) for:
1. Every single directed circuit `\overrightarrow{C_k}` with `k = 2` or `k ≥ 4`, with a unique arc
   of magnitude `1` whenever `k ≥ 5` (`hasGracefulDifferenceLabeling_directedCycle`,
   `hasUniqueUnitArcGracefulDifferenceLabeling_directedCycle`).
2. Extending any gdl-admitting digraph `G` by `2\overrightarrow{C_4}` or `\overrightarrow{C_{2k}}`
   for `k ≥ 1, k ≠ 2` (`hasGracefulDifferenceLabeling_sum_two_directedCycle_four`,
   `hasGracefulDifferenceLabeling_sum_directedCycle_two_mul`).
3. The small odd-circuit combinations `2\overrightarrow{C_2} + \overrightarrow{C_3}`,
   `\overrightarrow{C_4} + \overrightarrow{C_{2k+1}}` (`k ≥ 1`), and
   `\overrightarrow{C_k} + \overrightarrow{C_3}` (`k ≥ 5`).

## Main declarations

- `Papers.arxiv_1908_11300.cycleLabel4p`, `Papers.arxiv_1908_11300.cycleLabel4p1`,
  `Papers.arxiv_1908_11300.cycleLabel4p2`, `Papers.arxiv_1908_11300.cycleLabel4p3`
- `Papers.arxiv_1908_11300.hasUniqueUnitArcGracefulDifferenceLabeling_directedCycle`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_directedCycle`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_sum_two_directedCycle_four`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_sum_directedCycle_two_mul`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_two_directedCycle_two_sum_three`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_directedCycle_four_sum_odd`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_directedCycle_sum_three`

## Source correspondence

- `Gracefull2019.tex`:
  - Lemma 1: `hasUniqueUnitArcGracefulDifferenceLabeling_directedCycle`,
    `hasGracefulDifferenceLabeling_directedCycle`.
  - Lemma 2: `hasGracefulDifferenceLabeling_sum_two_directedCycle_four`.
  - Lemma 3: `hasGracefulDifferenceLabeling_sum_directedCycle_two_mul`.
  - Lemma 4: `hasGracefulDifferenceLabeling_two_directedCycle_two_sum_three`.
  - Lemma 5: `hasGracefulDifferenceLabeling_directedCycle_four_sum_odd`.
  - Lemma 6: `hasGracefulDifferenceLabeling_directedCycle_sum_three`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1908_11300

open Finset Function

section SingleCircuits

/-- Vertex labeling of `\overrightarrow{C_{4p}}` (`p ≥ 1`) from Lemma 1 of Hertz–Picouleau. -/
def cycleLabel4p (p : ℕ) (x : Fin (4 * p)) : ℤ :=
  if x.val = 4 * p - 3 then 2 * (p : ℤ) + 1
  else if x.val = 4 * p - 2 then 2 * (p : ℤ) + 2
  else if x.val = 4 * p - 1 then 2 * (p : ℤ)
  else if x.val % 2 = 0 then (x.val / 2 : ℤ) + 1
  else 4 * (p : ℤ) + 1 - ((x.val + 1) / 2 : ℤ)

/-- Vertex labeling of `\overrightarrow{C_{4p+1}}` (`p ≥ 1`) from Lemma 1 of Hertz–Picouleau. -/
def cycleLabel4p1 (p : ℕ) (x : Fin (4 * p + 1)) : ℤ :=
  if x.val % 2 = 0 then (x.val / 2 : ℤ) + 1
  else 4 * (p : ℤ) + 2 - ((x.val + 1) / 2 : ℤ)

/-- Vertex labeling of `\overrightarrow{C_{4p+2}}` (`p ≥ 0`) from Lemma 1 of Hertz–Picouleau. -/
def cycleLabel4p2 (p : ℕ) (x : Fin (4 * p + 2)) : ℤ :=
  if x.val % 2 = 0 then (x.val / 2 : ℤ) + 1
  else 4 * (p : ℤ) + 3 - ((x.val + 1) / 2 : ℤ)

/-- Vertex labeling of `\overrightarrow{C_{4p+3}}` (`p ≥ 1`) from Lemma 1 of Hertz–Picouleau. -/
def cycleLabel4p3 (p : ℕ) (x : Fin (4 * p + 3)) : ℤ :=
  if x.val = 4 * p then 2 * (p : ℤ) + 2
  else if x.val = 4 * p + 1 then 2 * (p : ℤ) + 1
  else if x.val = 4 * p + 2 then 2 * (p : ℤ) + 3
  else if x.val % 2 = 0 then (x.val / 2 : ℤ) + 1
  else 4 * (p : ℤ) + 4 - ((x.val + 1) / 2 : ℤ)

/-- Difference label formula on an arc `x → y` of `\overrightarrow{C_{4p}}` under `cycleLabel4p`. -/
theorem cycleLabel4p_diff {p : ℕ} (hp : 1 ≤ p) {x y : Fin (4 * p)}
    (hadj : (Digraph.directedCycle (4 * p)).Adj x y) :
    diffLabel (cycleLabel4p p) x y =
      if x.val < 4 * p - 4 then
        if x.val % 2 = 0 then 4 * (p : ℤ) - (x.val : ℤ) - 1
        else -(4 * (p : ℤ) - (x.val : ℤ) - 1)
      else if x.val = 4 * p - 4 then 2
      else if x.val = 4 * p - 3 then 1
      else if x.val = 4 * p - 2 then -2
      else -(2 * (p : ℤ) - 1) := by
  rw [Digraph.directedCycle_adj] at hadj
  have hy : y.val = if x.val = 4 * p - 1 then 0 else x.val + 1 := by
    split_ifs with hlast
    · rw [← hadj, hlast]; have : 4 * p - 1 + 1 = 4 * p := by omega
      rw [this, Nat.mod_self]
    · rw [← hadj]; exact Nat.mod_eq_of_lt (by omega)
  simp only [diffLabel_apply, cycleLabel4p, hy]
  split_ifs <;> omega

/-- `cycleLabel4p p` is a graceful difference labeling of `\overrightarrow{C_{4p}}` for `1 ≤ p`,
and for `2 ≤ p` it has a unique arc of magnitude `1`. -/
theorem isGracefulDifferenceLabeling_cycleLabel4p {p : ℕ} (hp : 1 ≤ p) :
    IsGracefulDifferenceLabeling (Digraph.directedCycle (4 * p)) (cycleLabel4p p) ∧
      (2 ≤ p →
        ∃! a : {q : Fin (4 * p) × Fin (4 * p) // (Digraph.directedCycle (4 * p)).Adj q.1 q.2},
          arcMagnitude (cycleLabel4p p) a.1.1 a.1.2 = 1) := by
  have hbij : Set.BijOn (cycleLabel4p p) Set.univ (Set.Icc 1 (Fintype.card (Fin (4 * p)) : ℤ)) := by
    refine bijOn_Icc_one_card_of_injOn (fun x ↦ ?_) (fun x y hxy ↦ ?_)
    · simp only [cycleLabel4p, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      split_ifs <;> omega
    · ext
      simp only [cycleLabel4p] at hxy
      split_ifs at hxy <;> omega
  have hdiff : ∀ ⦃u₁ v₁ u₂ v₂ : Fin (4 * p)⦄,
      (Digraph.directedCycle (4 * p)).Adj u₁ v₁ → (Digraph.directedCycle (4 * p)).Adj u₂ v₂ →
      diffLabel (cycleLabel4p p) u₁ v₁ = diffLabel (cycleLabel4p p) u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hd
    rw [cycleLabel4p_diff hp h₁, cycleLabel4p_diff hp h₂] at hd
    have hu : u₁ = u₂ := by ext; split_ifs at hd <;> omega
    subst hu
    rw [Digraph.directedCycle_adj] at h₁ h₂
    exact ⟨rfl, Fin.ext (h₁.symm.trans h₂)⟩
  refine ⟨⟨hbij, hdiff⟩, fun hp2 ↦ ?_⟩
  let u₀ : Fin (4 * p) := ⟨4 * p - 3, by omega⟩
  let v₀ : Fin (4 * p) := ⟨4 * p - 2, by omega⟩
  have hadj₀ : (Digraph.directedCycle (4 * p)).Adj u₀ v₀ := by
    rw [Digraph.directedCycle_adj]; dsimp [u₀, v₀]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨⟨(u₀, v₀), hadj₀⟩, ?_, ?_⟩
  · dsimp only
    have hd₀ : diffLabel (cycleLabel4p p) u₀ v₀ = 1 := by
      rw [cycleLabel4p_diff hp hadj₀]; dsimp [u₀]
      simp only [show ¬(4 * p - 3 < 4 * p - 4) by omega, show ¬(4 * p - 3 = 4 * p - 4) by omega,
        ↓reduceIte]
    rw [arcMagnitude_apply, ← diffLabel_apply, hd₀]; norm_num
  · rintro ⟨⟨u, v⟩, hadj⟩ hmag
    dsimp only at hadj hmag
    rw [arcMagnitude_apply, ← diffLabel_apply, cycleLabel4p_diff hp hadj,
      abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hmag
    have hu : u = u₀ := by
      ext; dsimp [u₀]; rcases hmag with hmag | hmag <;> split_ifs at hmag <;> omega
    subst hu
    rw [Digraph.directedCycle_adj] at hadj hadj₀
    ext
    · rfl
    · exact hadj.symm.trans hadj₀

/-- Difference label formula on an arc `x → y` of `\overrightarrow{C_{4p+1}}` under
`cycleLabel4p1`. -/
theorem cycleLabel4p1_diff {p : ℕ} (hp : 1 ≤ p) {x y : Fin (4 * p + 1)}
    (hadj : (Digraph.directedCycle (4 * p + 1)).Adj x y) :
    diffLabel (cycleLabel4p1 p) x y =
      if x.val < 4 * p then
        if x.val % 2 = 0 then 4 * (p : ℤ) - (x.val : ℤ)
        else -(4 * (p : ℤ) - (x.val : ℤ))
      else -(2 * (p : ℤ)) := by
  rw [Digraph.directedCycle_adj] at hadj
  have hy : y.val = if x.val = 4 * p then 0 else x.val + 1 := by
    split_ifs with hlast
    · rw [← hadj, hlast, Nat.mod_self]
    · rw [← hadj]; exact Nat.mod_eq_of_lt (by omega)
  simp only [diffLabel_apply, cycleLabel4p1, hy]
  split_ifs <;> omega

/-- `cycleLabel4p1 p` is a graceful difference labeling of `\overrightarrow{C_{4p+1}}` (`1 ≤ p`)
with a unique arc of magnitude `1`. -/
theorem isGracefulDifferenceLabeling_cycleLabel4p1 {p : ℕ} (hp : 1 ≤ p) :
    IsGracefulDifferenceLabeling (Digraph.directedCycle (4 * p + 1)) (cycleLabel4p1 p) ∧
      ∃! a : {q : Fin (4 * p + 1) × Fin (4 * p + 1) //
        (Digraph.directedCycle (4 * p + 1)).Adj q.1 q.2},
        arcMagnitude (cycleLabel4p1 p) a.1.1 a.1.2 = 1 := by
  have hbij : Set.BijOn (cycleLabel4p1 p) Set.univ
      (Set.Icc 1 (Fintype.card (Fin (4 * p + 1)) : ℤ)) := by
    refine bijOn_Icc_one_card_of_injOn (fun x ↦ ?_) (fun x y hxy ↦ ?_)
    · simp only [cycleLabel4p1, Fintype.card_fin]; push_cast; split_ifs <;> omega
    · ext; simp only [cycleLabel4p1] at hxy; split_ifs at hxy <;> omega
  have hdiff : ∀ ⦃u₁ v₁ u₂ v₂ : Fin (4 * p + 1)⦄,
      (Digraph.directedCycle (4 * p + 1)).Adj u₁ v₁ →
      (Digraph.directedCycle (4 * p + 1)).Adj u₂ v₂ →
      diffLabel (cycleLabel4p1 p) u₁ v₁ = diffLabel (cycleLabel4p1 p) u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hd
    rw [cycleLabel4p1_diff hp h₁, cycleLabel4p1_diff hp h₂] at hd
    have hu : u₁ = u₂ := by ext; split_ifs at hd <;> omega
    subst hu
    rw [Digraph.directedCycle_adj] at h₁ h₂
    exact ⟨rfl, Fin.ext (h₁.symm.trans h₂)⟩
  let u₀ : Fin (4 * p + 1) := ⟨4 * p - 1, by omega⟩
  let v₀ : Fin (4 * p + 1) := ⟨4 * p, by omega⟩
  have hadj₀ : (Digraph.directedCycle (4 * p + 1)).Adj u₀ v₀ := by
    rw [Digraph.directedCycle_adj]; dsimp [u₀, v₀]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨⟨hbij, hdiff⟩, ⟨(u₀, v₀), hadj₀⟩, ?_, ?_⟩
  · dsimp only
    have hd₀ : diffLabel (cycleLabel4p1 p) u₀ v₀ = -1 := by
      rw [cycleLabel4p1_diff hp hadj₀]; dsimp [u₀]
      simp only [show 4 * p - 1 < 4 * p by omega, show ¬((4 * p - 1) % 2 = 0) by omega, ↓reduceIte]
      omega
    rw [arcMagnitude_apply, ← diffLabel_apply, hd₀]; norm_num
  · rintro ⟨⟨u, v⟩, hadj⟩ hmag
    dsimp only at hadj hmag
    rw [arcMagnitude_apply, ← diffLabel_apply, cycleLabel4p1_diff hp hadj,
      abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hmag
    have hu : u = u₀ := by
      ext; dsimp [u₀]; rcases hmag with hmag | hmag <;> split_ifs at hmag <;> omega
    subst hu
    rw [Digraph.directedCycle_adj] at hadj hadj₀
    ext
    · rfl
    · exact hadj.symm.trans hadj₀

/-- Difference label formula on an arc `x → y` of `\overrightarrow{C_{4p+2}}` under
`cycleLabel4p2`. -/
theorem cycleLabel4p2_diff {p : ℕ} {x y : Fin (4 * p + 2)}
    (hadj : (Digraph.directedCycle (4 * p + 2)).Adj x y) :
    diffLabel (cycleLabel4p2 p) x y =
      if x.val < 4 * p + 1 then
        if x.val % 2 = 0 then 4 * (p : ℤ) + 1 - (x.val : ℤ)
        else -(4 * (p : ℤ) + 1 - (x.val : ℤ))
      else -(2 * (p : ℤ) + 1) := by
  rw [Digraph.directedCycle_adj] at hadj
  have hy : y.val = if x.val = 4 * p + 1 then 0 else x.val + 1 := by
    split_ifs with hlast
    · rw [← hadj, hlast, Nat.mod_self]
    · rw [← hadj]; exact Nat.mod_eq_of_lt (by omega)
  simp only [diffLabel_apply, cycleLabel4p2, hy]
  split_ifs <;> omega

/-- `cycleLabel4p2 p` is a graceful difference labeling of `\overrightarrow{C_{4p+2}}` (`0 ≤ p`),
and for `1 ≤ p` it has a unique arc of magnitude `1`. -/
theorem isGracefulDifferenceLabeling_cycleLabel4p2 (p : ℕ) :
    IsGracefulDifferenceLabeling (Digraph.directedCycle (4 * p + 2)) (cycleLabel4p2 p) ∧
      (1 ≤ p → ∃! a : {q : Fin (4 * p + 2) × Fin (4 * p + 2) //
        (Digraph.directedCycle (4 * p + 2)).Adj q.1 q.2},
        arcMagnitude (cycleLabel4p2 p) a.1.1 a.1.2 = 1) := by
  have hbij : Set.BijOn (cycleLabel4p2 p) Set.univ
      (Set.Icc 1 (Fintype.card (Fin (4 * p + 2)) : ℤ)) := by
    refine bijOn_Icc_one_card_of_injOn (fun x ↦ ?_) (fun x y hxy ↦ ?_)
    · simp only [cycleLabel4p2, Fintype.card_fin]; push_cast; split_ifs <;> omega
    · ext; simp only [cycleLabel4p2] at hxy; split_ifs at hxy <;> omega
  have hdiff : ∀ ⦃u₁ v₁ u₂ v₂ : Fin (4 * p + 2)⦄,
      (Digraph.directedCycle (4 * p + 2)).Adj u₁ v₁ →
      (Digraph.directedCycle (4 * p + 2)).Adj u₂ v₂ →
      diffLabel (cycleLabel4p2 p) u₁ v₁ = diffLabel (cycleLabel4p2 p) u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hd
    rw [cycleLabel4p2_diff h₁, cycleLabel4p2_diff h₂] at hd
    have hu : u₁ = u₂ := by ext; split_ifs at hd <;> omega
    subst hu
    rw [Digraph.directedCycle_adj] at h₁ h₂
    exact ⟨rfl, Fin.ext (h₁.symm.trans h₂)⟩
  refine ⟨⟨hbij, hdiff⟩, fun hp1 ↦ ?_⟩
  let u₀ : Fin (4 * p + 2) := ⟨4 * p, by omega⟩
  let v₀ : Fin (4 * p + 2) := ⟨4 * p + 1, by omega⟩
  have hadj₀ : (Digraph.directedCycle (4 * p + 2)).Adj u₀ v₀ := by
    rw [Digraph.directedCycle_adj]; dsimp [u₀, v₀]; rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨(u₀, v₀), hadj₀⟩, ?_, ?_⟩
  · dsimp only
    have hd₀ : diffLabel (cycleLabel4p2 p) u₀ v₀ = 1 := by
      rw [cycleLabel4p2_diff hadj₀]; dsimp [u₀]
      simp only [show 4 * p < 4 * p + 1 by omega, show (4 * p) % 2 = 0 by omega, ↓reduceIte]
      omega
    rw [arcMagnitude_apply, ← diffLabel_apply, hd₀]; norm_num
  · rintro ⟨⟨u, v⟩, hadj⟩ hmag
    dsimp only at hadj hmag
    rw [arcMagnitude_apply, ← diffLabel_apply, cycleLabel4p2_diff hadj,
      abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hmag
    have hu : u = u₀ := by
      ext; dsimp [u₀]; rcases hmag with hmag | hmag <;> split_ifs at hmag <;> omega
    subst hu
    rw [Digraph.directedCycle_adj] at hadj hadj₀
    ext
    · rfl
    · exact hadj.symm.trans hadj₀

/-- Difference label formula on an arc `x → y` of `\overrightarrow{C_{4p+3}}` under
`cycleLabel4p3`. -/
theorem cycleLabel4p3_diff {p : ℕ} (hp : 1 ≤ p) {x y : Fin (4 * p + 3)}
    (hadj : (Digraph.directedCycle (4 * p + 3)).Adj x y) :
    diffLabel (cycleLabel4p3 p) x y =
      if x.val < 4 * p - 1 then
        if x.val % 2 = 0 then 4 * (p : ℤ) + 2 - (x.val : ℤ)
        else -(4 * (p : ℤ) + 2 - (x.val : ℤ))
      else if x.val = 4 * p - 1 then -2
      else if x.val = 4 * p then -1
      else if x.val = 4 * p + 1 then 2
      else -(2 * (p : ℤ) + 2) := by
  rw [Digraph.directedCycle_adj] at hadj
  by_cases hlast : x.val = 4 * p + 2
  · have hy : y.val = 0 := by rw [← hadj, hlast, Nat.mod_self]
    simp only [diffLabel_apply, cycleLabel4p3, hy, hlast, ↓reduceIte]; omega
  · have hy : y.val = x.val + 1 := by rw [← hadj]; exact Nat.mod_eq_of_lt (by omega)
    by_cases hev : x.val % 2 = 0
    · simp only [diffLabel_apply, cycleLabel4p3, hy, hlast, hev, ↓reduceIte]; split_ifs <;> omega
    · simp only [diffLabel_apply, cycleLabel4p3, hy, hlast, hev, ↓reduceIte]; split_ifs <;> omega

/-- `cycleLabel4p3 p` is a graceful difference labeling of `\overrightarrow{C_{4p+3}}` (`1 ≤ p`)
with a unique arc of magnitude `1`. -/
theorem isGracefulDifferenceLabeling_cycleLabel4p3 {p : ℕ} (hp : 1 ≤ p) :
    IsGracefulDifferenceLabeling (Digraph.directedCycle (4 * p + 3)) (cycleLabel4p3 p) ∧
      ∃! a : {q : Fin (4 * p + 3) × Fin (4 * p + 3) //
        (Digraph.directedCycle (4 * p + 3)).Adj q.1 q.2},
        arcMagnitude (cycleLabel4p3 p) a.1.1 a.1.2 = 1 := by
  have hbij : Set.BijOn (cycleLabel4p3 p) Set.univ
      (Set.Icc 1 (Fintype.card (Fin (4 * p + 3)) : ℤ)) := by
    refine bijOn_Icc_one_card_of_injOn (fun x ↦ ?_) (fun x y hxy ↦ ?_)
    · simp only [cycleLabel4p3, Fintype.card_fin]; push_cast; split_ifs <;> omega
    · ext; simp only [cycleLabel4p3] at hxy; split_ifs at hxy <;> omega
  have hdiff : ∀ ⦃u₁ v₁ u₂ v₂ : Fin (4 * p + 3)⦄,
      (Digraph.directedCycle (4 * p + 3)).Adj u₁ v₁ →
      (Digraph.directedCycle (4 * p + 3)).Adj u₂ v₂ →
      diffLabel (cycleLabel4p3 p) u₁ v₁ = diffLabel (cycleLabel4p3 p) u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hd
    rw [cycleLabel4p3_diff hp h₁, cycleLabel4p3_diff hp h₂] at hd
    have hu : u₁ = u₂ := by ext; split_ifs at hd <;> omega
    subst hu
    rw [Digraph.directedCycle_adj] at h₁ h₂
    exact ⟨rfl, Fin.ext (h₁.symm.trans h₂)⟩
  let u₀ : Fin (4 * p + 3) := ⟨4 * p, by omega⟩
  let v₀ : Fin (4 * p + 3) := ⟨4 * p + 1, by omega⟩
  have hadj₀ : (Digraph.directedCycle (4 * p + 3)).Adj u₀ v₀ := by
    rw [Digraph.directedCycle_adj]; dsimp [u₀, v₀]; rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨hbij, hdiff⟩, ⟨(u₀, v₀), hadj₀⟩, ?_, ?_⟩
  · dsimp only
    have hd₀ : diffLabel (cycleLabel4p3 p) u₀ v₀ = -1 := by
      rw [cycleLabel4p3_diff hp hadj₀]; dsimp [u₀]
      simp only [show ¬(4 * p < 4 * p - 1) by omega, show ¬(4 * p = 4 * p - 1) by omega, ↓reduceIte]
    rw [arcMagnitude_apply, ← diffLabel_apply, hd₀]; norm_num
  · rintro ⟨⟨u, v⟩, hadj⟩ hmag
    dsimp only at hadj hmag
    rw [arcMagnitude_apply, ← diffLabel_apply, cycleLabel4p3_diff hp hadj,
      abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hmag
    have hu : u = u₀ := by
      ext; dsimp [u₀]; rcases hmag with hmag | hmag <;> split_ifs at hmag <;> omega
    subst hu
    rw [Digraph.directedCycle_adj] at hadj hadj₀
    ext
    · rfl
    · exact hadj.symm.trans hadj₀

/-- Lemma 1 (second part): for every `k ≥ 5`, `\overrightarrow{C_k}` has a graceful difference
labeling with a unique arc of magnitude `1`. -/
theorem hasUniqueUnitArcGracefulDifferenceLabeling_directedCycle {k : ℕ} (hk : 5 ≤ k) :
    HasUniqueUnitArcGracefulDifferenceLabeling (Digraph.directedCycle k) := by
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hk4 : k = 4 * (k / 4) := by omega
    generalize hp_def : k / 4 = p at hk4
    subst hk4
    obtain ⟨hgdl, hunit⟩ := isGracefulDifferenceLabeling_cycleLabel4p (p := p) (by omega)
    exact ⟨cycleLabel4p p, hgdl, hunit (by omega)⟩
  · have hk4 : k = 4 * (k / 4) + 1 := by omega
    generalize hp_def : k / 4 = p at hk4
    subst hk4
    obtain ⟨hgdl, hunit⟩ := isGracefulDifferenceLabeling_cycleLabel4p1 (p := p) (by omega)
    exact ⟨cycleLabel4p1 p, hgdl, hunit⟩
  · have hk4 : k = 4 * (k / 4) + 2 := by omega
    generalize hp_def : k / 4 = p at hk4
    subst hk4
    obtain ⟨hgdl, hunit⟩ := isGracefulDifferenceLabeling_cycleLabel4p2 p
    exact ⟨cycleLabel4p2 p, hgdl, hunit (by omega)⟩
  · have hk4 : k = 4 * (k / 4) + 3 := by omega
    generalize hp_def : k / 4 = p at hk4
    subst hk4
    obtain ⟨hgdl, hunit⟩ := isGracefulDifferenceLabeling_cycleLabel4p3 (p := p) (by omega)
    exact ⟨cycleLabel4p3 p, hgdl, hunit⟩

/-- Lemma 1: the circuit `\overrightarrow{C_k}` with `k = 2` or `k ≥ 4` has a graceful difference
labeling. -/
theorem hasGracefulDifferenceLabeling_directedCycle {k : ℕ} (hk : k = 2 ∨ 4 ≤ k) :
    HasGracefulDifferenceLabeling (Digraph.directedCycle k) := by
  rcases hk with rfl | hk4
  · exact ⟨cycleLabel4p2 0, (isGracefulDifferenceLabeling_cycleLabel4p2 0).1⟩
  · by_cases hk4eq : k = 4
    · subst hk4eq
      exact ⟨cycleLabel4p 1, (isGracefulDifferenceLabeling_cycleLabel4p le_rfl).1⟩
    · have hunit := hasUniqueUnitArcGracefulDifferenceLabeling_directedCycle (k := k) (by omega)
      exact hunit.hasGracefulDifferenceLabeling

end SingleCircuits

section EvenExtensions

private theorem fin2_adj_cases {a b : Fin 2} (h : (Digraph.directedCycle 2).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  rw [Digraph.directedCycle_adj] at h
  fin_cases a <;> fin_cases b <;> simp at h ⊢

private theorem fin3_adj_cases {a b : Fin 3} (h : (Digraph.directedCycle 3).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  rw [Digraph.directedCycle_adj] at h
  fin_cases a <;> fin_cases b <;> simp at h ⊢

private theorem fin4_adj_cases {a b : Fin 4} (h : (Digraph.directedCycle 4).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by
  rw [Digraph.directedCycle_adj] at h
  fin_cases a <;> fin_cases b <;> simp at h ⊢

/-- Lemma 2: if `G` has a graceful difference labeling, then `G + 2\overrightarrow{C_4}` also has
a graceful difference labeling. -/
theorem hasGracefulDifferenceLabeling_sum_two_directedCycle_four {V : Type*} [Fintype V]
    {G : Digraph V} (hgdl : HasGracefulDifferenceLabeling G) :
    HasGracefulDifferenceLabeling
      (G.sum ((Digraph.directedCycle 4).sum (Digraph.directedCycle 4))) := by
  obtain ⟨f, hf⟩ := hgdl
  generalize hn_def : (Fintype.card V : ℤ) = n at hf ⊢
  let f' : V ⊕ (Fin 4 ⊕ Fin 4) → ℤ := fun x ↦ match x with
    | .inl v => f v + 4
    | .inr (.inl 0) => 1
    | .inr (.inl 1) => n + 8
    | .inr (.inl 2) => 2
    | .inr (.inl 3) => n + 6
    | .inr (.inr 0) => 3
    | .inr (.inr 1) => n + 5
    | .inr (.inr 2) => 4
    | .inr (.inr 3) => n + 7
  have hcard : (Fintype.card (V ⊕ (Fin 4 ⊕ Fin 4)) : ℤ) = n + 8 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, hn_def]; omega
  have hnew_cases : ∀ {a b : Fin 4 ⊕ Fin 4},
      ((Digraph.directedCycle 4).sum (Digraph.directedCycle 4)).Adj a b →
      (a = .inl 0 ∧ b = .inl 1 ∧ diffLabel f' (.inr a) (.inr b) = n + 7) ∨
      (a = .inl 1 ∧ b = .inl 2 ∧ diffLabel f' (.inr a) (.inr b) = -(n + 6)) ∨
      (a = .inl 2 ∧ b = .inl 3 ∧ diffLabel f' (.inr a) (.inr b) = n + 4) ∨
      (a = .inl 3 ∧ b = .inl 0 ∧ diffLabel f' (.inr a) (.inr b) = -(n + 5)) ∨
      (a = .inr 0 ∧ b = .inr 1 ∧ diffLabel f' (.inr a) (.inr b) = n + 2) ∨
      (a = .inr 1 ∧ b = .inr 2 ∧ diffLabel f' (.inr a) (.inr b) = -(n + 1)) ∨
      (a = .inr 2 ∧ b = .inr 3 ∧ diffLabel f' (.inr a) (.inr b) = n + 3) ∨
      (a = .inr 3 ∧ b = .inr 0 ∧ diffLabel f' (.inr a) (.inr b) = -(n + 4)) := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · rcases fin4_adj_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl, by simp only [diffLabel_apply]; dsimp [f']; omega⟩
      · exact .inr (.inl ⟨rfl, rfl, by simp only [diffLabel_apply]; dsimp [f']; omega⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl, by simp only [diffLabel_apply]; dsimp [f']; omega⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl, by
        simp only [diffLabel_apply]; dsimp [f']; omega⟩)))
    · exact hab.elim
    · exact hab.elim
    · rcases fin4_adj_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, by
        simp only [diffLabel_apply]; dsimp [f']; omega⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, by
        simp only [diffLabel_apply]; dsimp [f']; omega⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨rfl, rfl, by simp only [diffLabel_apply]; dsimp [f']; omega⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
          ⟨rfl, rfl, by simp only [diffLabel_apply]; dsimp [f']; omega⟩))))))
  refine ⟨f', ?_, ?_⟩
  · refine bijOn_Icc_one_card_of_injOn (fun x ↦ ?_) (fun x y hxy ↦ ?_)
    · rw [hcard]
      rcases x with v | (a | b)
      · have hv : 1 ≤ f v ∧ f v ≤ n := hn_def ▸ hf.mem_Icc v
        dsimp [f']; omega
      · fin_cases a <;> dsimp [f'] <;> omega
      · fin_cases b <;> dsimp [f'] <;> omega
    · rcases x with v₁ | (a₁ | b₁) <;> rcases y with v₂ | (a₂ | b₂)
      · dsimp [f'] at hxy; exact congrArg Sum.inl (hf.injective (by omega))
      · have hv : 1 ≤ f v₁ ∧ f v₁ ≤ n := hn_def ▸ hf.mem_Icc v₁
        fin_cases a₂ <;> dsimp [f'] at hxy ⊢ <;> omega
      · have hv : 1 ≤ f v₁ ∧ f v₁ ≤ n := hn_def ▸ hf.mem_Icc v₁
        fin_cases b₂ <;> dsimp [f'] at hxy ⊢ <;> omega
      · have hv : 1 ≤ f v₂ ∧ f v₂ ≤ n := hn_def ▸ hf.mem_Icc v₂
        fin_cases a₁ <;> dsimp [f'] at hxy ⊢ <;> omega
      · fin_cases a₁ <;> fin_cases a₂ <;> dsimp [f'] at hxy ⊢ <;> omega
      · fin_cases a₁ <;> fin_cases b₂ <;> dsimp [f'] at hxy ⊢ <;> omega
      · have hv : 1 ≤ f v₂ ∧ f v₂ ≤ n := hn_def ▸ hf.mem_Icc v₂
        fin_cases b₁ <;> dsimp [f'] at hxy ⊢ <;> omega
      · fin_cases b₁ <;> fin_cases a₂ <;> dsimp [f'] at hxy ⊢ <;> omega
      · fin_cases b₁ <;> fin_cases b₂ <;> dsimp [f'] at hxy ⊢ <;> omega
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hd
    rcases x₁ with u₁ | a₁ <;> rcases y₁ with v₁ | b₁ <;>
      rcases x₂ with u₂ | a₂ <;> rcases y₂ with v₂ | b₂
    all_goals
      try exact h₁.elim
      try exact h₂.elim
    · have hd' : diffLabel f u₁ v₁ = diffLabel f u₂ v₂ := by
        simp only [diffLabel_apply] at hd ⊢; dsimp [f'] at hd; omega
      obtain ⟨rfl, rfl⟩ := hf.2 h₁ h₂ hd'; exact ⟨rfl, rfl⟩
    · have hmag := hf.arcMagnitude_le_pred_card u₁ v₁
      rw [arcMagnitude_apply, abs_le, hn_def] at hmag
      have hd1 : diffLabel f' (.inl u₁) (.inl v₁) = f v₁ - f u₁ := by
        simp only [diffLabel_apply]; dsimp [f']; omega
      rw [hd1] at hd
      rcases hnew_cases h₂ with ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ |
        ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ <;>
        omega
    · have hmag := hf.arcMagnitude_le_pred_card u₂ v₂
      rw [arcMagnitude_apply, abs_le, hn_def] at hmag
      have hd2 : diffLabel f' (.inl u₂) (.inl v₂) = f v₂ - f u₂ := by
        simp only [diffLabel_apply]; dsimp [f']; omega
      rw [hd2] at hd
      rcases hnew_cases h₁ with ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ |
        ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ <;>
        omega
    · rcases hnew_cases h₁ with ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ |
        ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ <;>
      rcases hnew_cases h₂ with ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ |
        ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ <;>
      first | exact ⟨rfl, rfl⟩ | omega

/-- Vertex labeling on `\overrightarrow{C_{2k}}` for extending a gdl on `n` vertices (Lemma 3). -/
def evenExtensionCycleLabel (n k : ℕ) (x : Fin (2 * k)) : ℤ :=
  if Odd k then
    if x.val % 2 = 0 then (k : ℤ) - (x.val / 2 : ℤ)
    else (n : ℤ) + (k : ℤ) + ((x.val + 1) / 2 : ℤ)
  else
    if x.val = 2 * k - 5 then (n : ℤ) + 2 * (k : ℤ)
    else if x.val = 2 * k - 3 then (n : ℤ) + 2 * (k : ℤ) - 2
    else if x.val = 2 * k - 1 then (n : ℤ) + 2 * (k : ℤ) - 1
    else if x.val % 2 = 0 then (k : ℤ) - (x.val / 2 : ℤ)
    else (n : ℤ) + (k : ℤ) + ((x.val + 1) / 2 : ℤ)

private theorem evenExtensionCycleLabel_diff_even {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≠ 2)
    (hodd : ¬Odd k) {x y : Fin (2 * k)} (hadj : (Digraph.directedCycle (2 * k)).Adj x y) :
    diffLabel (evenExtensionCycleLabel n k) x y =
      if x.val < 2 * k - 6 then
        if x.val % 2 = 0 then (n : ℤ) + (x.val : ℤ) + 1
        else -((n : ℤ) + (x.val : ℤ) + 1)
      else if x.val = 2 * k - 6 then (n : ℤ) + 2 * (k : ℤ) - 3
      else if x.val = 2 * k - 5 then -((n : ℤ) + 2 * (k : ℤ) - 2)
      else if x.val = 2 * k - 4 then (n : ℤ) + 2 * (k : ℤ) - 4
      else if x.val = 2 * k - 3 then -((n : ℤ) + 2 * (k : ℤ) - 3)
      else if x.val = 2 * k - 2 then (n : ℤ) + 2 * (k : ℤ) - 2
      else -((n : ℤ) + (k : ℤ) - 1) := by
  rw [Digraph.directedCycle_adj] at hadj
  rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm_eq⟩
  have hm : 4 ≤ k := by omega
  have hx_lt : x.val < 2 * k := x.2
  have hy_last : x.val = 2 * k - 1 → y.val = 0 := fun h ↦ by
    rw [← hadj, h, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
  have hy_nlast : x.val ≠ 2 * k - 1 → y.val = x.val + 1 := fun _ ↦ by
    rw [← hadj]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hx6 : x.val < 2 * k - 6
  · have hy' := hy_nlast (by omega)
    simp only [diffLabel_apply, evenExtensionCycleLabel, hodd, hx6, hy', ↓reduceIte]
    split_ifs <;> omega
  · have hcases : x.val = 2 * k - 6 ∨ x.val = 2 * k - 5 ∨ x.val = 2 * k - 4 ∨
        x.val = 2 * k - 3 ∨ x.val = 2 * k - 2 ∨ x.val = 2 * k - 1 := by omega
    rcases hcases with h | h | h | h | h | h
    · have hy' := hy_nlast (by omega)
      have hfx1 : evenExtensionCycleLabel n k x = 3 := by
        dsimp only [evenExtensionCycleLabel]; split_ifs <;> omega
      have hfy1 : evenExtensionCycleLabel n k y = (n : ℤ) + 2 * (k : ℤ) := by
        dsimp only [evenExtensionCycleLabel]; split_ifs <;> omega
      rw [diffLabel_apply, hfx1, hfy1]
      simp only [h, ↓reduceIte]; omega
    · have hy' := hy_nlast (by omega)
      have hfx1 : evenExtensionCycleLabel n k x = (n : ℤ) + 2 * (k : ℤ) := by
        dsimp only [evenExtensionCycleLabel]; split_ifs; omega
      have hfy1 : evenExtensionCycleLabel n k y = 2 := by
        dsimp only [evenExtensionCycleLabel]; split_ifs; all_goals omega
      rw [diffLabel_apply, hfx1, hfy1]
      simp only [h, show ¬(2 * k - 5 = 2 * k - 6) by omega, ↓reduceIte]; omega
    · have hy' := hy_nlast (by omega)
      have hfx1 : evenExtensionCycleLabel n k x = 2 := by
        dsimp only [evenExtensionCycleLabel]; split_ifs <;> omega
      have hfy1 : evenExtensionCycleLabel n k y = (n : ℤ) + 2 * (k : ℤ) - 2 := by
        dsimp only [evenExtensionCycleLabel]; split_ifs <;> omega
      rw [diffLabel_apply, hfx1, hfy1]
      simp only [h, show ¬(2 * k - 4 = 2 * k - 6) by omega,
        show ¬(2 * k - 4 = 2 * k - 5) by omega, ↓reduceIte]; omega
    · have hy' := hy_nlast (by omega)
      have hfx1 : evenExtensionCycleLabel n k x = (n : ℤ) + 2 * (k : ℤ) - 2 := by
        dsimp only [evenExtensionCycleLabel]; split_ifs <;> omega
      have hfy1 : evenExtensionCycleLabel n k y = 1 := by
        dsimp only [evenExtensionCycleLabel]; split_ifs <;> omega
      rw [diffLabel_apply, hfx1, hfy1]
      simp only [h, show ¬(2 * k - 3 = 2 * k - 6) by omega,
        show ¬(2 * k - 3 = 2 * k - 5) by omega, show ¬(2 * k - 3 = 2 * k - 4) by omega,
        ↓reduceIte]; omega
    · have hy' := hy_nlast (by omega)
      have hfx1 : evenExtensionCycleLabel n k x = 1 := by
        dsimp only [evenExtensionCycleLabel]; split_ifs <;> omega
      have hfy1 : evenExtensionCycleLabel n k y = (n : ℤ) + 2 * (k : ℤ) - 1 := by
        dsimp only [evenExtensionCycleLabel]; split_ifs <;> omega
      rw [diffLabel_apply, hfx1, hfy1]
      simp only [h, show ¬(2 * k - 2 = 2 * k - 6) by omega,
        show ¬(2 * k - 2 = 2 * k - 5) by omega, show ¬(2 * k - 2 = 2 * k - 4) by omega,
        show ¬(2 * k - 2 = 2 * k - 3) by omega, ↓reduceIte]; omega
    · have hy' := hy_last h
      have hfx1 : evenExtensionCycleLabel n k x = (n : ℤ) + 2 * (k : ℤ) - 1 := by
        dsimp only [evenExtensionCycleLabel]; split_ifs <;> omega
      have hfy1 : evenExtensionCycleLabel n k y = (k : ℤ) := by
        dsimp only [evenExtensionCycleLabel]; split_ifs <;> omega
      rw [diffLabel_apply, hfx1, hfy1]
      simp only [h, show ¬(2 * k - 1 = 2 * k - 6) by omega,
        show ¬(2 * k - 1 = 2 * k - 5) by omega, show ¬(2 * k - 1 = 2 * k - 4) by omega,
        show ¬(2 * k - 1 = 2 * k - 3) by omega, show ¬(2 * k - 1 = 2 * k - 2) by omega,
        ↓reduceIte]; omega

/-- Difference label formula on an arc `x → y` of `\overrightarrow{C_{2k}}` under
`evenExtensionCycleLabel`. -/
theorem evenExtensionCycleLabel_diff {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≠ 2) {x y : Fin (2 * k)}
    (hadj : (Digraph.directedCycle (2 * k)).Adj x y) :
    diffLabel (evenExtensionCycleLabel n k) x y =
      if Odd k then
        if x.val = 2 * k - 1 then -((n : ℤ) + (k : ℤ))
        else if x.val % 2 = 0 then (n : ℤ) + (x.val : ℤ) + 1
        else -((n : ℤ) + (x.val : ℤ) + 1)
      else
        if x.val < 2 * k - 6 then
          if x.val % 2 = 0 then (n : ℤ) + (x.val : ℤ) + 1
          else -((n : ℤ) + (x.val : ℤ) + 1)
        else if x.val = 2 * k - 6 then (n : ℤ) + 2 * (k : ℤ) - 3
        else if x.val = 2 * k - 5 then -((n : ℤ) + 2 * (k : ℤ) - 2)
        else if x.val = 2 * k - 4 then (n : ℤ) + 2 * (k : ℤ) - 4
        else if x.val = 2 * k - 3 then -((n : ℤ) + 2 * (k : ℤ) - 3)
        else if x.val = 2 * k - 2 then (n : ℤ) + 2 * (k : ℤ) - 2
        else -((n : ℤ) + (k : ℤ) - 1) := by
  by_cases hodd : Odd k
  · rw [Digraph.directedCycle_adj] at hadj
    obtain ⟨m, rfl⟩ := hodd
    have hodd' : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hx_lt : x.val < 2 * (2 * m + 1) := x.2
    by_cases hlast : x.val = 2 * (2 * m + 1) - 1
    · have hy' : y.val = 0 := by
        rw [← hadj, hlast, show 2 * (2 * m + 1) - 1 + 1 = 2 * (2 * m + 1) by omega, Nat.mod_self]
      simp only [diffLabel_apply, evenExtensionCycleLabel, hodd', hlast, hy', Nat.zero_mod,
        Nat.cast_zero, ↓reduceIte]; omega
    · have hy' : y.val = x.val + 1 := by rw [← hadj]; exact Nat.mod_eq_of_lt (by omega)
      simp only [diffLabel_apply, evenExtensionCycleLabel, hodd', hlast, hy', ↓reduceIte]
      split_ifs <;> omega
  · simp only [hodd, ↓reduceIte]
    exact evenExtensionCycleLabel_diff_even hk1 hk2 hodd hadj

private theorem evenExtensionCycleLabel_diff_abs_ge {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≠ 2)
    {x y : Fin (2 * k)} (hadj : (Digraph.directedCycle (2 * k)).Adj x y) :
    (n : ℤ) + 1 ≤ |diffLabel (evenExtensionCycleLabel n k) x y| := by
  have hx_lt : x.val < 2 * k := x.2
  have hx0 : (0 : ℤ) ≤ x.val := Nat.cast_nonneg _
  rw [evenExtensionCycleLabel_diff hk1 hk2 hadj]
  by_cases hodd : Odd k
  · simp only [hodd, ↓reduceIte]; split_ifs <;> rw [le_abs] <;> omega
  · rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm_eq⟩
    have hm : 4 ≤ k := by omega
    simp only [hodd, ↓reduceIte]; split_ifs <;> rw [le_abs] <;> omega

private theorem evenExtensionCycleLabel_diff_inj {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≠ 2)
    {x₁ y₁ x₂ y₂ : Fin (2 * k)} (h₁ : (Digraph.directedCycle (2 * k)).Adj x₁ y₁)
    (h₂ : (Digraph.directedCycle (2 * k)).Adj x₂ y₂)
    (hd : diffLabel (evenExtensionCycleLabel n k) x₁ y₁ =
      diffLabel (evenExtensionCycleLabel n k) x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rw [evenExtensionCycleLabel_diff hk1 hk2 h₁, evenExtensionCycleLabel_diff hk1 hk2 h₂] at hd
  have hx1_lt : x₁.val < 2 * k := x₁.2
  have hx2_lt : x₂.val < 2 * k := x₂.2
  have hx : x₁ = x₂ := by
    ext
    by_cases hodd : Odd k
    · obtain ⟨m, rfl⟩ := hodd
      have hodd' : Odd (2 * m + 1) := ⟨m, rfl⟩
      by_cases he1 : x₁.val % 2 = 0 <;> by_cases he2 : x₂.val % 2 = 0 <;>
        simp only [hodd', he1, he2, ↓reduceIte] at hd <;> split_ifs at hd <;> omega
    · rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm_eq⟩
      have hm : 4 ≤ k := by omega
      by_cases hx1 : x₁.val < 2 * k - 6 <;> by_cases hx2 : x₂.val < 2 * k - 6 <;>
        simp only [hodd, hx1, hx2, ↓reduceIte] at hd <;> split_ifs at hd <;> omega
  subst hx
  rw [Digraph.directedCycle_adj] at h₁ h₂
  exact ⟨rfl, Fin.ext (h₁.symm.trans h₂)⟩

/-- Lemma 3: if `G` has a graceful difference labeling, then `G + \overrightarrow{C_{2k}}` also
has a graceful difference labeling for every `k ≥ 1, k ≠ 2`. -/
theorem hasGracefulDifferenceLabeling_sum_directedCycle_two_mul {V : Type*} [Fintype V]
    {G : Digraph V} (hgdl : HasGracefulDifferenceLabeling G)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≠ 2) :
    HasGracefulDifferenceLabeling (G.sum (Digraph.directedCycle (2 * k))) := by
  obtain ⟨f, hf⟩ := hgdl
  generalize hn_def : Fintype.card V = n
  let f' : V ⊕ Fin (2 * k) → ℤ := fun x ↦ match x with
    | .inl v => f v + (k : ℤ)
    | .inr u => evenExtensionCycleLabel n k u
  have hcard : (Fintype.card (V ⊕ Fin (2 * k)) : ℤ) = (n : ℤ) + 2 * (k : ℤ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      hn_def]
  have hrange_u : ∀ u : Fin (2 * k),
      (1 ≤ evenExtensionCycleLabel n k u ∧ evenExtensionCycleLabel n k u ≤ (k : ℤ)) ∨
        ((n : ℤ) + (k : ℤ) + 1 ≤ evenExtensionCycleLabel n k u ∧
          evenExtensionCycleLabel n k u ≤ (n : ℤ) + 2 * (k : ℤ)) := by
    intro u
    have hu_lt : u.val < 2 * k := u.2
    have hu0 : (0 : ℤ) ≤ u.val := Nat.cast_nonneg _
    by_cases hodd : Odd k
    · obtain ⟨m, rfl⟩ := hodd
      have hodd' : Odd (2 * m + 1) := ⟨m, rfl⟩
      simp only [evenExtensionCycleLabel, hodd', ↓reduceIte]
      split_ifs
      · left; omega
      · right; omega
    · rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm_eq⟩
      have hm : 4 ≤ k := by omega
      simp only [evenExtensionCycleLabel, hodd, ↓reduceIte]
      split_ifs
      · right; omega
      · right; omega
      · right; omega
      · left; omega
      · right; omega
  have hinj_u : Injective (evenExtensionCycleLabel n k) := by
    intro u₁ u₂ h
    have hu1_lt : u₁.val < 2 * k := u₁.2
    have hu2_lt : u₂.val < 2 * k := u₂.2
    ext
    by_cases hodd : Odd k
    · by_cases he1 : u₁.val % 2 = 0 <;> by_cases he2 : u₂.val % 2 = 0 <;>
        simp only [evenExtensionCycleLabel, hodd, he1, he2, ↓reduceIte] at h <;> omega
    · rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm_eq⟩
      have hm : 4 ≤ k := by omega
      have hb₁ : u₁.val < 2 * k - 6 → (((u₁.val + 1) / 2 : ℕ) : ℤ) ≤ (k : ℤ) - 3 := by omega
      have hb₂ : u₂.val < 2 * k - 6 → (((u₂.val + 1) / 2 : ℕ) : ℤ) ≤ (k : ℤ) - 3 := by omega
      by_cases he1 : u₁.val % 2 = 0 <;> by_cases he2 : u₂.val % 2 = 0 <;>
        simp only [evenExtensionCycleLabel, hodd, he1, he2, ↓reduceIte] at h
      · omega
      · split_ifs at h <;> omega
      · split_ifs at h <;> omega
      · split_ifs at h <;> omega
  refine ⟨f', ?_, ?_⟩
  · refine bijOn_Icc_one_card_of_injOn (fun x ↦ ?_) (fun x y hxy ↦ ?_)
    · rw [hcard]
      rcases x with v | u
      · have hv := hf.mem_Icc v; rw [hn_def] at hv; dsimp [f']; omega
      · rcases hrange_u u with h1 | h2 <;> dsimp [f'] <;> omega
    · rcases x with v₁ | u₁ <;> rcases y with v₂ | u₂
      · dsimp [f'] at hxy; exact congrArg Sum.inl (hf.injective (by omega))
      · have hv := hf.mem_Icc v₁; rw [hn_def] at hv
        rcases hrange_u u₂ with h1 | h2 <;> dsimp [f'] at hxy ⊢ <;> omega
      · have hv := hf.mem_Icc v₂; rw [hn_def] at hv
        rcases hrange_u u₁ with h1 | h2 <;> dsimp [f'] at hxy ⊢ <;> omega
      · exact congrArg Sum.inr (hinj_u hxy)
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hd
    rcases x₁ with u₁ | a₁ <;> rcases y₁ with v₁ | b₁ <;>
      rcases x₂ with u₂ | a₂ <;> rcases y₂ with v₂ | b₂
    all_goals
      try exact h₁.elim
      try exact h₂.elim
    · have hd' : diffLabel f u₁ v₁ = diffLabel f u₂ v₂ := by
        simp only [diffLabel_apply] at hd ⊢; dsimp [f'] at hd; omega
      obtain ⟨rfl, rfl⟩ := hf.2 h₁ h₂ hd'; exact ⟨rfl, rfl⟩
    · have hmag := hf.arcMagnitude_le_pred_card u₁ v₁
      rw [arcMagnitude_apply, abs_le, hn_def] at hmag
      have hge := evenExtensionCycleLabel_diff_abs_ge (n := n) hk1 hk2 h₂
      simp only [diffLabel_apply] at hd hge; dsimp [f'] at hd
      rcases le_abs.mp hge with hge | hge <;> omega
    · have hmag := hf.arcMagnitude_le_pred_card u₂ v₂
      rw [arcMagnitude_apply, abs_le, hn_def] at hmag
      have hge := evenExtensionCycleLabel_diff_abs_ge (n := n) hk1 hk2 h₁
      simp only [diffLabel_apply] at hd hge; dsimp [f'] at hd
      rcases le_abs.mp hge with hge | hge <;> omega
    · have hd' : diffLabel (evenExtensionCycleLabel n k) a₁ b₁ =
          diffLabel (evenExtensionCycleLabel n k) a₂ b₂ := hd
      obtain ⟨rfl, rfl⟩ := evenExtensionCycleLabel_diff_inj hk1 hk2 h₁ h₂ hd'
      exact ⟨rfl, rfl⟩

end EvenExtensions

section SmallOddCombinations

/-- Lemma 4: `2\overrightarrow{C_2} + \overrightarrow{C_3}` has a graceful difference labeling. -/
theorem hasGracefulDifferenceLabeling_two_directedCycle_two_sum_three :
    HasGracefulDifferenceLabeling
      (((Digraph.directedCycle 2).sum (Digraph.directedCycle 2)).sum
        (Digraph.directedCycle 3)) := by
  let f : (Fin 2 ⊕ Fin 2) ⊕ Fin 3 → ℤ := fun x ↦ match x with
    | .inl (.inl 0) => 1
    | .inl (.inl 1) => 6
    | .inl (.inr 0) => 3
    | .inl (.inr 1) => 7
    | .inr 0 => 2
    | .inr 1 => 4
    | .inr 2 => 5
  have hcard : (Fintype.card ((Fin 2 ⊕ Fin 2) ⊕ Fin 3) : ℤ) = 7 := by decide
  have harcs : ∀ {x y : (Fin 2 ⊕ Fin 2) ⊕ Fin 3},
      (((Digraph.directedCycle 2).sum (Digraph.directedCycle 2)).sum (Digraph.directedCycle 3)).Adj
        x y →
      (x = .inl (.inl 0) ∧ y = .inl (.inl 1) ∧ diffLabel f x y = 5) ∨
      (x = .inl (.inl 1) ∧ y = .inl (.inl 0) ∧ diffLabel f x y = -5) ∨
      (x = .inl (.inr 0) ∧ y = .inl (.inr 1) ∧ diffLabel f x y = 4) ∨
      (x = .inl (.inr 1) ∧ y = .inl (.inr 0) ∧ diffLabel f x y = -4) ∨
      (x = .inr 0 ∧ y = .inr 1 ∧ diffLabel f x y = 2) ∨
      (x = .inr 1 ∧ y = .inr 2 ∧ diffLabel f x y = 1) ∨
      (x = .inr 2 ∧ y = .inr 0 ∧ diffLabel f x y = -3) := by
    intro x y hadj
    rcases x with (a | b) | c <;> rcases y with (a' | b') | c'
    all_goals try exact hadj.elim
    · rcases fin2_adj_cases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    · rcases fin2_adj_cases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
    · rcases fin3_adj_cases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))))
  refine ⟨f, ?_, ?_⟩
  · refine bijOn_Icc_one_card_of_injOn (fun x ↦ ?_) (fun x y hxy ↦ ?_)
    · rw [hcard]
      rcases x with (a | b) | c
      · fin_cases a <;> dsimp [f] <;> omega
      · fin_cases b <;> dsimp [f] <;> omega
      · fin_cases c <;> dsimp [f] <;> omega
    · rcases x with (a₁ | b₁) | c₁ <;> rcases y with (a₂ | b₂) | c₂
      · fin_cases a₁ <;> fin_cases a₂ <;> dsimp [f] at hxy ⊢ <;> omega
      · fin_cases a₁ <;> fin_cases b₂ <;> dsimp [f] at hxy ⊢ <;> omega
      · fin_cases a₁ <;> fin_cases c₂ <;> dsimp [f] at hxy ⊢ <;> omega
      · fin_cases b₁ <;> fin_cases a₂ <;> dsimp [f] at hxy ⊢ <;> omega
      · fin_cases b₁ <;> fin_cases b₂ <;> dsimp [f] at hxy ⊢ <;> omega
      · fin_cases b₁ <;> fin_cases c₂ <;> dsimp [f] at hxy ⊢ <;> omega
      · fin_cases c₁ <;> fin_cases a₂ <;> dsimp [f] at hxy ⊢ <;> omega
      · fin_cases c₁ <;> fin_cases b₂ <;> dsimp [f] at hxy ⊢ <;> omega
      · fin_cases c₁ <;> fin_cases c₂ <;> dsimp [f] at hxy ⊢ <;> omega
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hd
    rcases harcs h₁ with ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ |
      ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ <;>
    rcases harcs h₂ with ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ |
      ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ <;>
    first | exact ⟨rfl, rfl⟩ | omega

/-- Lemma 5: `\overrightarrow{C_4} + \overrightarrow{C_{2k+1}}` has a graceful difference labeling
for every `k ≥ 1`. -/
theorem hasGracefulDifferenceLabeling_directedCycle_four_sum_odd {k : ℕ} (hk : 1 ≤ k) :
    HasGracefulDifferenceLabeling
      ((Digraph.directedCycle 4).sum (Digraph.directedCycle (2 * k + 1))) := by
  by_cases hodd : Odd k
  · obtain ⟨m, rfl⟩ := hodd
    let p : ℕ := m + 1
    have hp : 1 ≤ p := by omega
    let g := cycleLabel4p3 p
    have hg := (isGracefulDifferenceLabeling_cycleLabel4p3 (p := p) hp).1
    let embed : Fin 4 ⊕ Fin (2 * (2 * m + 1) + 1) → Fin (4 * p + 3) := fun x ↦ match x with
      | .inl 0 => ⟨0, by omega⟩
      | .inl 1 => ⟨4 * p, by omega⟩
      | .inl 2 => ⟨4 * p + 1, by omega⟩
      | .inl 3 => ⟨4 * p + 2, by omega⟩
      | .inr j => ⟨j.val + 1, by dsimp [p]; omega⟩
    have hinj_emb : Injective embed := by
      intro x y hxy
      rcases x with a | i <;> rcases y with b | j
      · fin_cases a <;> fin_cases b <;> simp [embed] at hxy ⊢
      · fin_cases a <;> simp [embed] at hxy <;> omega
      · fin_cases b <;> simp [embed] at hxy <;> omega
      · simp only [embed, Fin.mk.injEq, add_left_inj] at hxy; exact congrArg Sum.inr (Fin.ext hxy)
    let f : Fin 4 ⊕ Fin (2 * (2 * m + 1) + 1) → ℤ := g ∘ embed
    have hcard : (Fintype.card (Fin 4 ⊕ Fin (2 * (2 * m + 1) + 1)) : ℤ) =
        (Fintype.card (Fin (4 * p + 3)) : ℤ) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; push_cast; dsimp [p]; omega
    refine ⟨f, ?_, ?_⟩
    · refine bijOn_Icc_one_card_of_injOn (fun x ↦ ?_) (hg.injective.comp hinj_emb)
      rw [hcard]; exact hg.mem_Icc (embed x)
    · have harc_diff : ∀ {x y : Fin 4 ⊕ Fin (2 * (2 * m + 1) + 1)},
          ((Digraph.directedCycle 4).sum (Digraph.directedCycle (2 * (2 * m + 1) + 1))).Adj x y →
          (Digraph.directedCycle (4 * p + 3)).Adj (embed x) (embed y) ∨
            (x = .inl 0 ∧ y = .inl 1 ∧ diffLabel f x y = 2 * (p : ℤ) + 1) ∨
            (x = .inr ⟨4 * p - 2, by dsimp [p]; omega⟩ ∧ y = .inr 0 ∧
              diffLabel f x y = 2 * (p : ℤ) - 1) := by
        intro x y hadj
        rcases x with a | i <;> rcases y with b | j
        · rcases fin4_adj_cases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · right; left; refine ⟨rfl, rfl, ?_⟩
            simp only [diffLabel_apply]; dsimp [f, g, embed, cycleLabel4p3]; split_ifs <;> omega
          · left; rw [Digraph.directedCycle_adj]; dsimp [embed]; rw [Nat.mod_eq_of_lt (by omega)]
          · left; rw [Digraph.directedCycle_adj]; dsimp [embed]; rw [Nat.mod_eq_of_lt (by omega)]
          · left; rw [Digraph.directedCycle_adj]; dsimp [embed]; rw [Nat.mod_self]
        · exact hadj.elim
        · exact hadj.elim
        · simp only [Digraph.sum_adj_inr_inr, Digraph.directedCycle_adj] at hadj
          have hi_lt : i.val < 2 * (2 * m + 1) + 1 := i.2
          by_cases hlast : i.val = 4 * p - 2
          · have hj0 : j = 0 := by
              ext
              have hmod : i.val + 1 = 2 * (2 * m + 1) + 1 := by dsimp [p] at hlast; omega
              rw [← hadj, hmod, Nat.mod_self]; rfl
            subst hj0
            have hi_eq : i = ⟨4 * p - 2, by dsimp [p]; omega⟩ := Fin.ext hlast
            rw [hi_eq]
            right; right; refine ⟨rfl, rfl, ?_⟩
            change diffLabel f (.inr ⟨4 * p - 2, by dsimp [p]; omega⟩) (.inr ⟨0, by omega⟩) =
              2 * (p : ℤ) - 1
            simp only [diffLabel_apply]; dsimp [f, g, embed, cycleLabel4p3]
            simp only [Nat.mod_eq_of_lt (by omega : 1 < 4 * p + 3),
              Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1)
                (by omega : (1 : ℤ) < 4 * (p : ℤ) + 3)]
            split_ifs <;> omega
          · left; rw [Digraph.directedCycle_adj]; dsimp [embed]
            have hjval : j.val = i.val + 1 := by
              have hlt : i.val + 1 < 2 * (2 * m + 1) + 1 := by dsimp [p] at *; omega
              rw [Nat.mod_eq_of_lt hlt] at hadj; exact hadj.symm
            rw [hjval, Nat.mod_eq_of_lt (by dsimp [p] at *; omega)]
      intro x₁ y₁ x₂ y₂ h₁ h₂ hd
      rcases harc_diff h₁ with c₁ | ⟨rfl, rfl, hd₁⟩ | ⟨rfl, rfl, hd₁⟩ <;>
        rcases harc_diff h₂ with c₂ | ⟨rfl, rfl, hd₂⟩ | ⟨rfl, rfl, hd₂⟩
      · obtain ⟨he1, he2⟩ := hg.2 c₁ c₂ hd
        exact ⟨hinj_emb he1, hinj_emb he2⟩
      · change diffLabel (cycleLabel4p3 p) (embed x₁) (embed y₁) =
          diffLabel f (.inl 0) (.inl 1) at hd
        rw [hd₂, cycleLabel4p3_diff hp c₁] at hd; split_ifs at hd <;> omega
      · change diffLabel (cycleLabel4p3 p) (embed x₁) (embed y₁) =
          diffLabel f (.inr ⟨4 * p - 2, _⟩) (.inr 0) at hd
        rw [hd₂, cycleLabel4p3_diff hp c₁] at hd; split_ifs at hd <;> omega
      · change diffLabel f (.inl 0) (.inl 1) =
          diffLabel (cycleLabel4p3 p) (embed x₂) (embed y₂) at hd
        rw [hd₁, cycleLabel4p3_diff hp c₂] at hd; split_ifs at hd <;> omega
      · exact ⟨rfl, rfl⟩
      · omega
      · change diffLabel f (.inr ⟨4 * p - 2, _⟩) (.inr 0) =
          diffLabel (cycleLabel4p3 p) (embed x₂) (embed y₂) at hd
        rw [hd₁, cycleLabel4p3_diff hp c₂] at hd; split_ifs at hd <;> omega
      · omega
      · exact ⟨rfl, rfl⟩
  · rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm_eq⟩
    have hk2 : k = 2 * m := by omega
    subst hk2
    have hm : 1 ≤ m := by omega
    let p : ℕ := m + 1
    have hp : 2 ≤ p := by omega
    let g := cycleLabel4p p
    have hg := (isGracefulDifferenceLabeling_cycleLabel4p (p := p) (by omega)).1
    let f : Fin 4 ⊕ Fin (2 * (2 * m) + 1) → ℤ := fun x ↦ match x with
      | .inl 0 => g ⟨0, by omega⟩
      | .inl 1 => g ⟨4 * p - 3, by omega⟩
      | .inl 2 => g ⟨4 * p - 2, by omega⟩
      | .inl 3 => g ⟨4 * p - 1, by omega⟩
      | .inr j =>
        if hj : j.val < 4 * p - 4 then g ⟨j.val + 1, by omega⟩
        else 4 * (p : ℤ) + 1
    have hcard : (Fintype.card (Fin 4 ⊕ Fin (2 * (2 * m) + 1)) : ℤ) = 4 * (p : ℤ) + 1 := by
      simp only [Fintype.card_sum, Fintype.card_fin]; push_cast; dsimp [p]; omega
    have hinj_f : Injective f := by
      intro x y hxy
      rcases x with a₁ | j₁ <;> rcases y with a₂ | j₂
      · fin_cases a₁ <;> fin_cases a₂ <;> dsimp [f, g] at hxy ⊢ <;>
          (have := congrArg Fin.val (hg.injective hxy); dsimp [p] at this ⊢; omega)
      · dsimp [f, g] at hxy; split_ifs at hxy with hj₂
        · fin_cases a₁ <;>
            (have := congrArg Fin.val (hg.injective hxy); dsimp [p] at this ⊢; omega)
        · fin_cases a₁
          · have hmem := hg.mem_Icc ⟨0, by omega⟩
            simp only [Fintype.card_fin] at hmem; push_cast at hmem
            dsimp [f, g, p] at hxy hmem; omega
          · have hmem := hg.mem_Icc ⟨4 * p - 3, by omega⟩
            simp only [Fintype.card_fin] at hmem; push_cast at hmem
            dsimp [f, g, p] at hxy hmem; omega
          · have hmem := hg.mem_Icc ⟨4 * p - 2, by omega⟩
            simp only [Fintype.card_fin] at hmem; push_cast at hmem
            dsimp [f, g, p] at hxy hmem; omega
          · have hmem := hg.mem_Icc ⟨4 * p - 1, by omega⟩
            simp only [Fintype.card_fin] at hmem; push_cast at hmem
            dsimp [f, g, p] at hxy hmem; omega
      · dsimp [f, g] at hxy; split_ifs at hxy with hj₁
        · fin_cases a₂ <;>
            (have := congrArg Fin.val (hg.injective hxy); dsimp [p] at this ⊢; omega)
        · fin_cases a₂
          · have hmem := hg.mem_Icc ⟨0, by omega⟩
            simp only [Fintype.card_fin] at hmem; push_cast at hmem
            dsimp [f, g, p] at hxy hmem; omega
          · have hmem := hg.mem_Icc ⟨4 * p - 3, by omega⟩
            simp only [Fintype.card_fin] at hmem; push_cast at hmem
            dsimp [f, g, p] at hxy hmem; omega
          · have hmem := hg.mem_Icc ⟨4 * p - 2, by omega⟩
            simp only [Fintype.card_fin] at hmem; push_cast at hmem
            dsimp [f, g, p] at hxy hmem; omega
          · have hmem := hg.mem_Icc ⟨4 * p - 1, by omega⟩
            simp only [Fintype.card_fin] at hmem; push_cast at hmem
            dsimp [f, g, p] at hxy hmem; omega
      · dsimp [f, g] at hxy; split_ifs at hxy with hj₁ hj₂
        · have := congrArg Fin.val (hg.injective hxy)
          dsimp at this
          exact congrArg Sum.inr (Fin.ext (by omega))
        · have hmem := hg.mem_Icc ⟨j₁.val + 1, by omega⟩
          simp only [Fintype.card_fin] at hmem; push_cast at hmem; dsimp [f, g, p] at hxy hmem ⊢
          omega
        · have hmem := hg.mem_Icc ⟨j₂.val + 1, by omega⟩
          simp only [Fintype.card_fin] at hmem; push_cast at hmem; dsimp [f, g, p] at hxy hmem ⊢
          omega
        · congr 1; ext; dsimp [p] at *; omega
    refine ⟨f, ?_, ?_⟩
    · refine bijOn_Icc_one_card_of_injOn (fun x ↦ ?_) hinj_f
      rw [hcard]
      rcases x with a | j
      · fin_cases a
        · have hmem := hg.mem_Icc ⟨0, by omega⟩
          simp only [Fintype.card_fin] at hmem; push_cast at hmem; dsimp [f, g, p] at hmem ⊢; omega
        · have hmem := hg.mem_Icc ⟨4 * p - 3, by omega⟩
          simp only [Fintype.card_fin] at hmem; push_cast at hmem; dsimp [f, g, p] at hmem ⊢; omega
        · have hmem := hg.mem_Icc ⟨4 * p - 2, by omega⟩
          simp only [Fintype.card_fin] at hmem; push_cast at hmem; dsimp [f, g, p] at hmem ⊢; omega
        · have hmem := hg.mem_Icc ⟨4 * p - 1, by omega⟩
          simp only [Fintype.card_fin] at hmem; push_cast at hmem; dsimp [f, g, p] at hmem ⊢; omega
      · dsimp [f, g]; split_ifs with hj
        · have hmem := hg.mem_Icc ⟨j.val + 1, by omega⟩
          simp only [Fintype.card_fin] at hmem; push_cast at hmem; dsimp [f, g, p] at hmem ⊢; omega
        · omega
    · have hclass : ∀ {x y : Fin 4 ⊕ Fin (2 * (2 * m) + 1)},
          ((Digraph.directedCycle 4).sum (Digraph.directedCycle (2 * (2 * m) + 1))).Adj x y →
          (∃ u v : Fin (4 * p), (Digraph.directedCycle (4 * p)).Adj u v ∧
            f x = g u ∧ f y = g v) ∨
          (x = .inl 0 ∧ y = .inl 1 ∧ diffLabel f x y = 2 * (p : ℤ)) ∨
          (x = .inr ⟨4 * p - 5, by dsimp [p]; omega⟩ ∧
            y = .inr ⟨4 * p - 4, by dsimp [p]; omega⟩ ∧ diffLabel f x y = 2 * (p : ℤ) + 2) ∨
          (x = .inr ⟨4 * p - 4, by dsimp [p]; omega⟩ ∧ y = .inr 0 ∧ diffLabel f x y = -1) := by
        intro x y hadj
        rcases x with a | i <;> rcases y with b | j
        · rcases fin4_adj_cases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · right; left; refine ⟨rfl, rfl, ?_⟩
            simp only [diffLabel_apply]; dsimp [f, g, cycleLabel4p]; split_ifs <;> omega
          · left; refine ⟨⟨4 * p - 3, by omega⟩, ⟨4 * p - 2, by omega⟩, ?_, rfl, rfl⟩
            rw [Digraph.directedCycle_adj]; dsimp [p]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · left; refine ⟨⟨4 * p - 2, by omega⟩, ⟨4 * p - 1, by omega⟩, ?_, rfl, rfl⟩
            rw [Digraph.directedCycle_adj]; dsimp [p]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · left; refine ⟨⟨4 * p - 1, by omega⟩, ⟨0, by omega⟩, ?_, rfl, rfl⟩
            rw [Digraph.directedCycle_adj]; rw [show 4 * p - 1 + 1 = 4 * p by omega, Nat.mod_self]
        · exact hadj.elim
        · exact hadj.elim
        · simp only [Digraph.sum_adj_inr_inr, Digraph.directedCycle_adj] at hadj
          have hi_lt : i.val < 2 * (2 * m) + 1 := i.2
          by_cases hlast : i.val = 4 * p - 4
          · have hj0 : j = 0 := by
              ext
              have hmod : i.val + 1 = 2 * (2 * m) + 1 := by dsimp [p] at hlast; omega
              rw [← hadj, hmod, Nat.mod_self]; rfl
            subst hj0
            have hi_eq : i = ⟨4 * p - 4, by dsimp [p]; omega⟩ := Fin.ext hlast
            rw [hi_eq]
            right; right; right; refine ⟨rfl, rfl, ?_⟩
            simp only [diffLabel_apply]; dsimp [f, g, cycleLabel4p]; split_ifs <;> omega
          · by_cases hpen : i.val = 4 * p - 5
            · have hj_eq : j = ⟨4 * p - 4, by dsimp [p]; omega⟩ := by
                ext; dsimp [p] at *; rw [Nat.mod_eq_of_lt (by omega)] at hadj; omega
              rw [hj_eq]
              have hi_eq : i = ⟨4 * p - 5, by dsimp [p]; omega⟩ := Fin.ext hpen
              rw [hi_eq]
              right; right; left; refine ⟨rfl, rfl, ?_⟩
              simp only [diffLabel_apply]; dsimp [f, g, cycleLabel4p]; split_ifs <;> omega
            · left
              have hi_lt4 : i.val < 4 * p - 4 := by dsimp [p] at *; omega
              have hj_val : j.val = i.val + 1 := by
                rw [Nat.mod_eq_of_lt (by dsimp [p] at *; omega)] at hadj; exact hadj.symm
              have hj_lt4 : j.val < 4 * p - 4 := by omega
              refine ⟨⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩, ?_, ?_, ?_⟩
              · rw [Digraph.directedCycle_adj]; dsimp [p]; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · dsimp [f]; simp [hi_lt4]
              · dsimp [f]; simp [hj_lt4]
      intro x₁ y₁ x₂ y₂ h₁ h₂ hd
      rcases hclass h₁ with ⟨u₁, v₁, c₁, hx₁, hy₁⟩ | ⟨rfl, rfl, hd₁⟩ | ⟨rfl, rfl, hd₁⟩ |
        ⟨rfl, rfl, hd₁⟩ <;>
      rcases hclass h₂ with ⟨u₂, v₂, c₂, hx₂, hy₂⟩ | ⟨rfl, rfl, hd₂⟩ | ⟨rfl, rfl, hd₂⟩ |
        ⟨rfl, rfl, hd₂⟩
      · have hd' : diffLabel g u₁ v₁ = diffLabel g u₂ v₂ := by
          simp only [diffLabel_apply] at hd ⊢; rw [← hx₁, ← hy₁, ← hx₂, ← hy₂]; exact hd
        obtain ⟨rfl, rfl⟩ := hg.2 c₁ c₂ hd'
        exact ⟨hinj_f (hx₁.trans hx₂.symm), hinj_f (hy₁.trans hy₂.symm)⟩
      · have hd' : diffLabel g u₁ v₁ = 2 * (p : ℤ) := by
          simp only [diffLabel_apply] at hd ⊢; rw [← hx₁, ← hy₁]; exact hd.trans hd₂
        rw [cycleLabel4p_diff (by omega) c₁] at hd'; split_ifs at hd' <;> omega
      · have hd' : diffLabel g u₁ v₁ = 2 * (p : ℤ) + 2 := by
          simp only [diffLabel_apply] at hd ⊢; rw [← hx₁, ← hy₁]; exact hd.trans hd₂
        rw [cycleLabel4p_diff (by omega) c₁] at hd'; split_ifs at hd' <;> omega
      · have hd' : diffLabel g u₁ v₁ = -1 := by
          simp only [diffLabel_apply] at hd ⊢; rw [← hx₁, ← hy₁]; exact hd.trans hd₂
        rw [cycleLabel4p_diff (by omega) c₁] at hd'; split_ifs at hd' <;> omega
      · have hd' : diffLabel g u₂ v₂ = 2 * (p : ℤ) := by
          simp only [diffLabel_apply] at hd ⊢; rw [← hx₂, ← hy₂]; exact hd.symm.trans hd₁
        rw [cycleLabel4p_diff (by omega) c₂] at hd'; split_ifs at hd' <;> omega
      · exact ⟨rfl, rfl⟩
      · omega
      · omega
      · have hd' : diffLabel g u₂ v₂ = 2 * (p : ℤ) + 2 := by
          simp only [diffLabel_apply] at hd ⊢; rw [← hx₂, ← hy₂]; exact hd.symm.trans hd₁
        rw [cycleLabel4p_diff (by omega) c₂] at hd'; split_ifs at hd' <;> omega
      · omega
      · exact ⟨rfl, rfl⟩
      · omega
      · have hd' : diffLabel g u₂ v₂ = -1 := by
          simp only [diffLabel_apply] at hd ⊢; rw [← hx₂, ← hy₂]; exact hd.symm.trans hd₁
        rw [cycleLabel4p_diff (by omega) c₂] at hd'; split_ifs at hd' <;> omega
      · omega
      · omega
      · exact ⟨rfl, rfl⟩

/-- Lemma 6: `\overrightarrow{C_k} + \overrightarrow{C_3}` has a graceful difference labeling for
every `k ≥ 5`. -/
theorem hasGracefulDifferenceLabeling_directedCycle_sum_three {k : ℕ} (hk : 5 ≤ k) :
    HasGracefulDifferenceLabeling ((Digraph.directedCycle k).sum (Digraph.directedCycle 3)) := by
  obtain ⟨f, hf, a₁, ha₁, huniq⟩ := hasUniqueUnitArcGracefulDifferenceLabeling_directedCycle hk
  let s : ℤ := if diffLabel f a₁.1.1 a₁.1.2 = -1 then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> omega
  let f' : Fin k ⊕ Fin 3 → ℤ := fun x ↦ match x with
    | .inl u => f u + 2
    | .inr 0 => if s = 1 then 1 else 2
    | .inr 1 => if s = 1 then 2 else 1
    | .inr 2 => (k : ℤ) + 3
  have hcard : (Fintype.card (Fin k ⊕ Fin 3) : ℤ) = (k : ℤ) + 3 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
  refine ⟨f', ?_, ?_⟩
  · refine bijOn_Icc_one_card_of_injOn (fun x ↦ ?_) (fun x y hxy ↦ ?_)
    · rw [hcard]
      rcases x with u | c
      · have hu := hf.mem_Icc u; simp only [Fintype.card_fin] at hu; dsimp [f']; omega
      · fin_cases c <;> dsimp [f'] <;> (try split_ifs) <;> omega
    · rcases x with u₁ | c₁ <;> rcases y with u₂ | c₂
      · dsimp [f'] at hxy; exact congrArg Sum.inl (hf.injective (by omega))
      · have hu := hf.mem_Icc u₁; simp only [Fintype.card_fin] at hu
        fin_cases c₂ <;> dsimp [f'] at hxy <;> (try split_ifs at hxy) <;> omega
      · have hu := hf.mem_Icc u₂; simp only [Fintype.card_fin] at hu
        fin_cases c₁ <;> dsimp [f'] at hxy <;> (try split_ifs at hxy) <;> omega
      · fin_cases c₁ <;> fin_cases c₂ <;> dsimp [f'] at hxy ⊢ <;>
          split_ifs at hxy <;> omega
  · have htri_diff : ∀ {a b : Fin 3}, (Digraph.directedCycle 3).Adj a b →
        (a = 0 ∧ b = 1 ∧ diffLabel f' (.inr a) (.inr b) = s) ∨
        (a = 1 ∧ b = 2 ∧
          diffLabel f' (.inr a) (.inr b) = if s = 1 then (k : ℤ) + 1 else (k : ℤ) + 2) ∨
        (a = 2 ∧ b = 0 ∧
          diffLabel f' (.inr a) (.inr b) = if s = 1 then -((k : ℤ) + 2) else -((k : ℤ) + 1)) := by
      intro a b hab
      rcases fin3_adj_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; refine ⟨rfl, rfl, ?_⟩; simp only [diffLabel_apply]; dsimp [f']; split_ifs <;> omega
      · right; left; refine ⟨rfl, rfl, ?_⟩;
        simp only [diffLabel_apply]; dsimp [f']; split_ifs <;> omega
      · right; right; refine ⟨rfl, rfl, ?_⟩;
        simp only [diffLabel_apply]; dsimp [f']; split_ifs <;> omega
    have hno_s : ∀ {u v : Fin k}, (Digraph.directedCycle k).Adj u v → diffLabel f u v ≠ s := by
      intro u v huv hd
      have hmag : arcMagnitude f u v = 1 := by
        rw [arcMagnitude_apply, ← diffLabel_apply, hd]; rcases hs with h | h <;> rw [h] <;> simp
      have heq :
          (⟨(u, v), huv⟩ : {q : Fin k × Fin k // (Digraph.directedCycle k).Adj q.1 q.2}) = a₁ :=
        huniq ⟨(u, v), huv⟩ hmag
      have hu : u = a₁.1.1 := congrArg (fun z ↦ z.1.1) heq
      have hv : v = a₁.1.2 := congrArg (fun z ↦ z.1.2) heq
      rw [hu, hv] at hd
      dsimp [s] at hd
      split_ifs at hd with hneg <;> omega
    intro x₁ y₁ x₂ y₂ h₁ h₂ hd
    rcases x₁ with u₁ | a₁' <;> rcases y₁ with v₁ | b₁' <;>
      rcases x₂ with u₂ | a₂' <;> rcases y₂ with v₂ | b₂'
    all_goals
      try exact h₁.elim
      try exact h₂.elim
    · have hd' : diffLabel f u₁ v₁ = diffLabel f u₂ v₂ := by
        simp only [diffLabel_apply] at hd ⊢; dsimp [f'] at hd; omega
      obtain ⟨rfl, rfl⟩ := hf.2 h₁ h₂ hd'; exact ⟨rfl, rfl⟩
    · have hmag := hf.arcMagnitude_le_pred_card u₁ v₁
      simp only [arcMagnitude_apply, Fintype.card_fin, abs_le] at hmag
      have hd1 : diffLabel f' (.inl u₁) (.inl v₁) = diffLabel f u₁ v₁ := by
        simp only [diffLabel_apply]; dsimp [f']; omega
      rw [hd1] at hd
      rcases htri_diff h₂ with ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩
      · exact absurd (hd.trans hd2) (hno_s h₁)
      · rw [hd2] at hd; simp only [diffLabel_apply] at hd; split_ifs at hd <;> omega
      · rw [hd2] at hd; simp only [diffLabel_apply] at hd; split_ifs at hd <;> omega
    · have hmag := hf.arcMagnitude_le_pred_card u₂ v₂
      simp only [arcMagnitude_apply, Fintype.card_fin, abs_le] at hmag
      have hd2 : diffLabel f' (.inl u₂) (.inl v₂) = diffLabel f u₂ v₂ := by
        simp only [diffLabel_apply]; dsimp [f']; omega
      rw [hd2] at hd
      rcases htri_diff h₁ with ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩
      · exact absurd (hd.symm.trans hd1) (hno_s h₂)
      · rw [hd1] at hd; simp only [diffLabel_apply] at hd; split_ifs at hd <;> omega
      · rw [hd1] at hd; simp only [diffLabel_apply] at hd; split_ifs at hd <;> omega
    · rcases htri_diff h₁ with ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ <;>
        rcases htri_diff h₂ with ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩
      all_goals
        first | exact ⟨rfl, rfl⟩ | (rw [hd1, hd2] at hd; split_ifs at hd <;> omega)

end SmallOddCombinations

end Papers.arxiv_1908_11300
