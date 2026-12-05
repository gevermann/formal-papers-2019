module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Hrubeš, Sivaramakrishnan Natarajan
   Ramamoorthy, Anup Rao, and Amir Yehudayoff, "Lower Bounds on Balancing Sets and Depth-2
   Threshold Circuits", lipics-icalp-2019-72, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.72.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2019_72.KneserChromatic
public import Mathlib.Data.Finset.Card

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith

/-!
# Unbalancing Set Families (Definition 7 and Theorem 8)

This module formalizes Section 7 of Hrubeš, Natarajan Ramamoorthy, Rao, and Yehudayoff
(ICALP 2019):

- **Definition 7** (`IsUnbalancingFamily`, `unbalancingNum` = $U(n, t)$).
- **Boundary nonexistence at $t = n / 2$** (`not_exists_unbalancingFamily_half`).
- **Theorem 8** (`theorem8_unbalancingNum_eq`): $U(n, t) = 2 t + 2$ for every positive even $n$
  and $0 \le t < n / 2$, proved via Lovász's Kneser graph chromatic number theorem (Theorem 22).
-/

public section

namespace Papers.lipics_icalp_2019_72

open Finset

section UnbalancingSetsAndTheorem8

/-- **Definition 7** (`paper.md:85`):
For positive even `n` and `t ≤ n / 2`, a family `S : Fin k → Finset (Fin n)` is *unbalancing*
for `(n, t)` if for every `X ⊆ Fin n` of size `n / 2 - t`, there exists `i : Fin k` with
`|S i ∩ X| > |S i| / 2` (encoded without truncation as `(S i).card < 2 * (S i ∩ X).card`). -/
@[expose] def IsUnbalancingFamily (n t : ℕ) {k : ℕ} (S : Fin k → Finset (Fin n)) : Prop :=
  ∀ X : Finset (Fin n), X.card = n / 2 - t → ∃ i : Fin k, (S i).card < 2 * (S i ∩ X).card

/-- `U(n, t)`: the minimum size `k` of an unbalancing set family for `(n, t)`. -/
@[expose] noncomputable def unbalancingNum (n t : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Fin k → Finset (Fin n), IsUnbalancingFamily n t S}

/-- **Boundary nonexistence at `t = n / 2`** (see `README.md`, `## Formalization Notes`):
When `t = n / 2`, the empty subset `X = ∅` has size `n / 2 - t = 0`, and no subset `S i` can
satisfy `|S i| / 2 < |S i ∩ ∅| = 0`. Hence no unbalancing set family exists at `t = n / 2`. -/
theorem not_exists_unbalancingFamily_half (n : ℕ) :
    ¬ ∃ k : ℕ, ∃ S : Fin k → Finset (Fin n), IsUnbalancingFamily n (n / 2) S := by
  rintro ⟨k, S, hS⟩
  obtain ⟨i, hi⟩ := hS ∅ (by simp)
  simp at hi

/-- **Theorem 8** (`paper.md:89, 394-407`):
For every positive even `n` and every `t < n / 2`, `U(n, t) = 2 * t + 2`. -/
theorem theorem8_unbalancingNum_eq {n t : ℕ} (heven : Even n) (ht : t < n / 2) :
    unbalancingNum n t = 2 * t + 2 := by
  rcases heven with ⟨m, rfl⟩
  have hm : t < m := by omega
  -- Upper bound: `{0}, {1}, ..., {2t}, {2t + 1, ..., 2m - 1}`
  let k := 2 * t + 2
  let S : Fin k → Finset (Fin (m + m)) := fun i =>
    if h : i.val < 2 * t + 1 then {⟨i.val, by omega⟩}
    else Finset.univ.filter (fun u : Fin (m + m) => 2 * t + 1 ≤ u.val)
  have hS : IsUnbalancingFamily (m + m) t S := by
    intro X hX
    have hXm : X.card = m - t := by omega
    by_cases hex : ∃ u ∈ X, u.val < 2 * t + 1
    · rcases hex with ⟨u, huX, hult⟩
      let i : Fin k := ⟨u.val, by omega⟩
      refine ⟨i, ?_⟩
      have hSi : S i = {u} := by
        dsimp only [S, i]
        simp only [hult, ↓reduceDIte]
      rw [hSi, Finset.singleton_inter_of_mem huX, Finset.card_singleton]
      omega
    · push Not at hex
      let i : Fin k := ⟨2 * t + 1, by omega⟩
      refine ⟨i, ?_⟩
      have hSi : S i = Finset.univ.filter (fun u : Fin (m + m) => 2 * t + 1 ≤ u.val) := by
        have hnot : ¬ (2 * t + 1 < 2 * t + 1) := by omega
        dsimp only [S, i]; simp only [hnot, ↓reduceDIte]
      have hsub : X ⊆ S i := by
        intro u hu
        rw [hSi, Finset.mem_filter]
        exact ⟨Finset.mem_univ u, hex u hu⟩
      have hSi_card : (S i).card = (m + m) - (2 * t + 1) := by
        rw [hSi]
        have hbij : (Finset.univ.filter (fun u : Fin (m + m) => 2 * t + 1 ≤ u.val)).image Fin.val =
            Finset.Ico (2 * t + 1) (m + m) := by
          ext a
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.isLt⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨a, h2⟩, h1, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]
      rw [Finset.inter_eq_right.mpr hsub, hSi_card, hXm]
      omega
  have hub : unbalancingNum (m + m) t ≤ 2 * t + 2 := Nat.sInf_le ⟨S, hS⟩
  have hlb : 2 * t + 2 ≤ unbalancingNum (m + m) t := by
    refine le_csInf ⟨k, S, hS⟩ ?_
    rintro r ⟨T, hT⟩
    by_contra hlt
    push Not at hlt
    let α := m - t
    have hα : 1 ≤ α := by omega
    have h2α : 2 * α ≤ m + m := by omega
    -- Construct an `r`-coloring of `kneserGraph (m + m) α`, hence a `(2 * t + 1)`-coloring!
    have hcol_r : (kneserGraph (m + m) α).Colorable r := by
      let c : {X : Finset (Fin (m + m)) // X.card = α} → Fin r := fun X =>
        (hT X.1 (by have := X.2; omega)).choose
      refine ⟨SimpleGraph.Coloring.mk c ?_⟩
      intro X Y hadj heq
      have hX := (hT X.1 (by have := X.2; omega)).choose_spec
      have hY := (hT Y.1 (by have := Y.2; omega)).choose_spec
      change (T (c X)).card < 2 * (T (c X) ∩ X.1).card at hX
      change (T (c Y)).card < 2 * (T (c Y) ∩ Y.1).card at hY
      rw [← heq] at hY
      have hdisj : Disjoint (T (c X) ∩ X.1) (T (c X) ∩ Y.1) :=
        hadj.2.mono Finset.inter_subset_right Finset.inter_subset_right
      have hunion_sub : (T (c X) ∩ X.1) ∪ (T (c X) ∩ Y.1) ⊆ T (c X) :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hle := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj] at hle
      omega
    have hle_col : r ≤ (m + m) - 2 * α + 1 := by omega
    exact kneserGraph_not_colorable hα h2α (hcol_r.mono hle_col)
  exact le_antisymm hub hlb

end UnbalancingSetsAndTheorem8

end Papers.lipics_icalp_2019_72
