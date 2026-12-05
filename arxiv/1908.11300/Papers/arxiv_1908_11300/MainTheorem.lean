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
public import Papers.arxiv_1908_11300.SingleAndEvenCircuits
public import Papers.arxiv_1908_11300.TrianglesInductive

/-!
# Theorem 9 and Conjecture 1: Graceful Difference Labelings of Disjoint Unions of Circuits

This module combines Lemmas 1–8 (`SingleAndEvenCircuits` and `TrianglesInductive`) to prove
Theorem 9 of Hertz and Picouleau (`Gracefull2019.tex`, lines 855–857): every finite disjoint
union `G` of directed circuits in which at most one circuit has odd length or all odd circuits
have length `3` admits a graceful difference labeling, unless `G` is isomorphic to
`\overrightarrow{C_3}` or `\overrightarrow{C_2} + \overrightarrow{C_3}`. It also defines the
open conjecture of Section 3 (`HertzPicouleauConjecture`, Conjecture 1, lines 865–867) and
proves its reduction to the remaining case of at least two odd circuits with at least one of
length `≥ 5`.

## Main declarations

- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_two_directedCycle_four_sum_three`
- `Papers.arxiv_1908_11300.not_perm_four_four_three_of_section2_bases`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_circuitListUnion_atMostOneOdd_iff`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_circuitUnion_atMostOneOdd_iff`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_circuitListUnion`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_circuitListUnion_iff`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_circuitUnion`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_circuitUnion_iff`
- `Papers.arxiv_1908_11300.HertzPicouleauConjecture`
- `Papers.arxiv_1908_11300.hertzPicouleauConjecture_iff_atLeastTwoOdd_exists_ge_five`

## Source correspondence

- `Gracefull2019.tex`, Section 2 single-odd characterization
  (line 282): `hasGracefulDifferenceLabeling_circuitListUnion_atMostOneOdd_iff`,
  `hasGracefulDifferenceLabeling_circuitUnion_atMostOneOdd_iff`.
- `Gracefull2019.tex`, Theorem 9 (lines 855–857):
  `hasGracefulDifferenceLabeling_circuitListUnion`,
  `hasGracefulDifferenceLabeling_circuitListUnion_iff`,
  `hasGracefulDifferenceLabeling_circuitUnion`,
  `hasGracefulDifferenceLabeling_circuitUnion_iff`.
- `Gracefull2019.tex`, Conjecture 1 (lines 865–867) and
  Section 2 reduction (line 132):
  `HertzPicouleauConjecture`, `hertzPicouleauConjecture_def`, `hertzPicouleauConjecture_iff`,
  `hertzPicouleauConjecture_iff_atLeastTwoOdd_exists_ge_five`.

## Formalization notes

See `Papers/arxiv_1908_11300/README.md` (`## Formalization Notes`) for the omitted
`2\overrightarrow{C_4} + \overrightarrow{C_3}` base case at `Gracefull2019.tex`, line 239
(`hasGracefulDifferenceLabeling_two_directedCycle_four_sum_three`,
`not_perm_four_four_three_of_section2_bases`).
-/

@[expose] public section

namespace Papers.arxiv_1908_11300

open Finset Function

section MainTheorem

/-- Prepending a circuit of length `m` to `circuitListUnion L` preserves
`HasGracefulDifferenceLabeling` from `(Digraph.directedCycle m).sum (circuitListUnion L)`. -/
private theorem hasGracefulDifferenceLabeling_circuitListUnion_cons {m : ℕ} {L : List ℕ}
    (h : HasGracefulDifferenceLabeling ((Digraph.directedCycle m).sum (circuitListUnion L))) :
    HasGracefulDifferenceLabeling (circuitListUnion (m :: L)) :=
  (hasGracefulDifferenceLabeling_iff_of_iso (circuitListUnionConsIso m L)).mpr h

/-- Base case `2\overrightarrow{C_4} + \overrightarrow{C_3}` (`((C_4 + C_4) + C_3)`), omitted from
the list on line 239 of `Gracefull2019.tex`, needed when an even positive number of
`\overrightarrow{C_4}` components is paired with a single `\overrightarrow{C_3}`. -/
theorem hasGracefulDifferenceLabeling_two_directedCycle_four_sum_three :
    HasGracefulDifferenceLabeling
      (((Digraph.directedCycle 4).sum (Digraph.directedCycle 4)).sum
        (Digraph.directedCycle 3)) := by
  let G := ((Digraph.directedCycle 4).sum (Digraph.directedCycle 4)).sum (Digraph.directedCycle 3)
  let f : (Fin 4 ⊕ Fin 4) ⊕ Fin 3 → ℤ := fun x ↦ match x with
    | .inl (.inl 0) => 1
    | .inl (.inl 1) => 11
    | .inl (.inl 2) => 2
    | .inl (.inl 3) => 9
    | .inl (.inr 0) => 3
    | .inl (.inr 1) => 7
    | .inl (.inr 2) => 10
    | .inl (.inr 3) => 4
    | .inr 0 => 5
    | .inr 1 => 6
    | .inr 2 => 8
  have hcard : (Fintype.card ((Fin 4 ⊕ Fin 4) ⊕ Fin 3) : ℤ) = 11 := by decide
  have harcs : ∀ {x y : (Fin 4 ⊕ Fin 4) ⊕ Fin 3}, G.Adj x y →
      (x = .inl (.inl 0) ∧ y = .inl (.inl 1) ∧ diffLabel f x y = 10) ∨
      (x = .inl (.inl 1) ∧ y = .inl (.inl 2) ∧ diffLabel f x y = -9) ∨
      (x = .inl (.inl 2) ∧ y = .inl (.inl 3) ∧ diffLabel f x y = 7) ∨
      (x = .inl (.inl 3) ∧ y = .inl (.inl 0) ∧ diffLabel f x y = -8) ∨
      (x = .inl (.inr 0) ∧ y = .inl (.inr 1) ∧ diffLabel f x y = 4) ∨
      (x = .inl (.inr 1) ∧ y = .inl (.inr 2) ∧ diffLabel f x y = 3) ∨
      (x = .inl (.inr 2) ∧ y = .inl (.inr 3) ∧ diffLabel f x y = -6) ∨
      (x = .inl (.inr 3) ∧ y = .inl (.inr 0) ∧ diffLabel f x y = -1) ∨
      (x = .inr 0 ∧ y = .inr 1 ∧ diffLabel f x y = 1) ∨
      (x = .inr 1 ∧ y = .inr 2 ∧ diffLabel f x y = 2) ∨
      (x = .inr 2 ∧ y = .inr 0 ∧ diffLabel f x y = -3) := by
    intro x y hadj
    rcases x with (a | b) | c <;> rcases y with (a' | b') | c'
    all_goals try exact hadj.elim
    · rw [Digraph.sum_adj_inl_inl, Digraph.sum_adj_inl_inl, Digraph.directedCycle_adj] at hadj
      fin_cases a <;> fin_cases a' <;> simp at hadj
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · rw [Digraph.sum_adj_inl_inl, Digraph.sum_adj_inr_inr, Digraph.directedCycle_adj] at hadj
      fin_cases b <;> fin_cases b' <;> simp at hadj
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, rfl⟩)))))))
    · rw [Digraph.sum_adj_inr_inr, Digraph.directedCycle_adj] at hadj
      fin_cases c <;> fin_cases c' <;> simp at hadj
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, rfl, rfl⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))))))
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
      ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ |
      ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩ <;>
    rcases harcs h₂ with ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ |
      ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ |
      ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ | ⟨rfl, rfl, hd2⟩ <;>
    first | exact ⟨rfl, rfl⟩ | omega

/-- Associativity digraph isomorphism `((G₁ + G₂) + G₃) ≃g (G₁ + (G₂ + G₃))`. -/
private def sumDigraphAssocIso {A B C : Type*}
    (G₁ : Digraph A) (G₂ : Digraph B) (G₃ : Digraph C) :
    ((G₁.sum G₂).sum G₃).Iso (G₁.sum (G₂.sum G₃)) where
  toEquiv := Equiv.sumAssoc A B C
  map_rel_iff' {x y} := by
    rcases x with (a | b) | c <;> rcases y with (a' | b') | c' <;> simp

/-- Commutativity digraph isomorphism `(G₁ + G₂) ≃g (G₂ + G₁)`. -/
private def sumDigraphCommIso {A B : Type*} (G₁ : Digraph A) (G₂ : Digraph B) :
    (G₁.sum G₂).Iso (G₂.sum G₁) where
  toEquiv := Equiv.sumComm A B
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp

/-- List form of `hasGracefulDifferenceLabeling_two_directedCycle_four_sum_three`. -/
theorem hasGracefulDifferenceLabeling_circuitListUnion_four_four_three :
    HasGracefulDifferenceLabeling (circuitListUnion [4, 4, 3]) := by
  let e : (circuitListUnion [4, 4, 3]).Iso
      (((Digraph.directedCycle 4).sum (Digraph.directedCycle 4)).sum
        (Digraph.directedCycle 3)) :=
    (circuitListUnionConsIso 4 [4, 3]).trans
      ((sumDigraphIso (RelIso.refl _)
        ((circuitListUnionConsIso 4 [3]).trans
          (sumDigraphIso (RelIso.refl _) (circuitListUnionSingletonIso 3)))).trans
        (sumDigraphAssocIso _ _ _).symm)
  exact (hasGracefulDifferenceLabeling_iff_of_iso e).mpr
    hasGracefulDifferenceLabeling_two_directedCycle_four_sum_three

/-- Verification of the omission at `Gracefull2019.tex`, line 239: no list built by applying
Lemma 2 (adding `2q` copies of `4`) and Lemma 3 (adding even circuits of length `≠ 4`) to any of
the three base graphs listed on line 239 (`[2, 2, 3]`, `[4, 2k + 1]` for `k ≥ 1`, or `[2k, 3]`
for `k ≥ 3`) can equal `[4, 4, 3]` up to permutation (while `[3]` itself has no gdl). -/
theorem not_perm_four_four_three_of_section2_bases {E B : List ℕ} {q : ℕ}
    (hE : ∀ m ∈ E, Even m ∧ m ≠ 4)
    (hB : B.Perm [2, 2, 3] ∨ (∃ k, 1 ≤ k ∧ B.Perm [4, 2 * k + 1]) ∨
      (∃ k, 3 ≤ k ∧ B.Perm [2 * k, 3])) :
    ¬ (E ++ List.replicate (2 * q) 4 ++ B).Perm [4, 4, 3] := by
  intro hp
  have hmem43 : ∀ m ∈ E ++ List.replicate (2 * q) 4 ++ B, m = 4 ∨ m = 3 := by
    intro m hm
    have hm' := hp.subset hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    omega
  rcases hB with hB223 | ⟨k, hk1, hB4odd⟩ | ⟨k, hk3, hB2k3⟩
  · have h2B : 2 ∈ B := hB223.symm.subset (by simp)
    have h2 := hmem43 2 (List.mem_append_right _ h2B)
    omega
  · have h2k1B : 2 * k + 1 ∈ B := hB4odd.symm.subset (by simp)
    have h2k1 := hmem43 (2 * k + 1) (List.mem_append_right _ h2k1B)
    have hk_eq : k = 1 := by omega
    subst hk_eq
    have hcount := List.Perm.count_eq (a := 4) hp
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte] at hcount
    have hE0 : E.count 4 = 0 := List.count_eq_zero.mpr (fun h4 ↦ (hE 4 h4).2 rfl)
    have hB_count : B.count 4 = ([4, 3] : List ℕ).count 4 :=
      List.Perm.count_eq (a := 4) hB4odd
    have h43_count : ([4, 3] : List ℕ).count 4 = 1 := by decide
    have hrhs_count : ([4, 4, 3] : List ℕ).count 4 = 2 := by decide
    rw [hE0, hB_count, h43_count, hrhs_count] at hcount
    omega
  · have h2kB : 2 * k ∈ B := hB2k3.symm.subset (by simp)
    have h2k := hmem43 (2 * k) (List.mem_append_right _ h2kB)
    omega

/-- Adding `2q` copies of `\overrightarrow{C_4}` to `circuitListUnion L` preserves
`HasGracefulDifferenceLabeling` by repeated application of Lemma 2. -/
private theorem hasGracefulDifferenceLabeling_replicate_four_two_mul_append {q : ℕ} {L : List ℕ}
    (hgdl : HasGracefulDifferenceLabeling (circuitListUnion L)) :
    HasGracefulDifferenceLabeling (circuitListUnion (List.replicate (2 * q) 4 ++ L)) := by
  induction q with
  | zero => exact hgdl
  | succ q ih =>
    have heq : List.replicate (2 * (q + 1)) 4 ++ L =
        4 :: 4 :: (List.replicate (2 * q) 4 ++ L) := by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      rfl
    let M := circuitListUnion (List.replicate (2 * q) 4 ++ L)
    have hsum : HasGracefulDifferenceLabeling
        (M.sum ((Digraph.directedCycle 4).sum (Digraph.directedCycle 4))) :=
      hasGracefulDifferenceLabeling_sum_two_directedCycle_four ih
    let e : (circuitListUnion (4 :: 4 :: (List.replicate (2 * q) 4 ++ L))).Iso
        (M.sum ((Digraph.directedCycle 4).sum (Digraph.directedCycle 4))) :=
      (circuitListUnionConsIso 4 (4 :: (List.replicate (2 * q) 4 ++ L))).trans
        ((sumDigraphIso (RelIso.refl _)
          (circuitListUnionConsIso 4 (List.replicate (2 * q) 4 ++ L))).trans
          ((sumDigraphAssocIso _ _ _).symm.trans (sumDigraphCommIso _ _)))
    have hgdl44 : HasGracefulDifferenceLabeling
        (circuitListUnion (4 :: 4 :: (List.replicate (2 * q) 4 ++ L))) :=
      (hasGracefulDifferenceLabeling_iff_of_iso e).mpr hsum
    exact (hasGracefulDifferenceLabeling_circuitListUnion_of_perm
      (List.Perm.of_eq heq)).mpr hgdl44

/-- Base case of Theorem 9 for `c` copies of `\overrightarrow{C_4}` together with odd circuits
`O` (where either `O.length ≤ 1` or every element of `O` equals `3`). -/
private theorem hasGracefulDifferenceLabeling_replicate_four_append_odd (c : ℕ) (O : List ℕ)
    (hO2 : ∀ m ∈ O, 2 ≤ m) (hOodd : ∀ m ∈ O, Odd m)
    (hcond : O.length ≤ 1 ∨ ∀ m ∈ O, m = 3) :
    HasGracefulDifferenceLabeling (circuitListUnion (List.replicate c 4 ++ O)) ∨
      (List.replicate c 4 ++ O).Perm [3] := by
  rcases Nat.even_or_odd c with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [show q + q = 2 * q by omega]
    by_cases hO_nil : O = []
    · subst hO_nil
      left
      refine hasGracefulDifferenceLabeling_replicate_four_two_mul_append ?_
      have hemp : IsEmpty (CircuitListVertex []) := ⟨fun p ↦ Fin.elim0 p.idx⟩
      exact (hasGracefulDifferenceLabeling_iff_of_iso
        { toEquiv := Equiv.equivOfIsEmpty (CircuitListVertex []) (CircuitListVertex [])
          map_rel_iff' := fun {p} ↦ Fin.elim0 p.idx }).mpr
        hasGracefulDifferenceLabeling_bot_of_isEmpty
    · by_cases hO_len : O.length ≤ 1
      · rcases O with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · exact absurd rfl hO_nil
        · have hx2 : 2 ≤ x := hO2 x (by simp)
          have hxodd : Odd x := hOodd x (by simp)
          by_cases hx3 : x = 3
          · subst hx3
            rcases q with _ | q
            · right; exact List.Perm.refl _
            · left
              have hperm : (List.replicate (2 * (q + 1)) 4 ++ [3]).Perm
                  (List.replicate (2 * q) 4 ++ [4, 4, 3]) := by
                have hrep : List.replicate (2 * (q + 1)) 4 =
                    [4, 4] ++ List.replicate (2 * q) 4 := by
                  rw [show 2 * (q + 1) = 2 + 2 * q by omega, List.replicate_add]; rfl
                rw [hrep]
                exact ((List.perm_append_comm (l₁ := [4, 4])
                  (l₂ := List.replicate (2 * q) 4)).append_right [3]).trans
                  (List.Perm.of_eq (List.append_assoc (List.replicate (2 * q) 4) [4, 4] [3]))
              refine (hasGracefulDifferenceLabeling_circuitListUnion_of_perm hperm).mpr ?_
              exact hasGracefulDifferenceLabeling_replicate_four_two_mul_append
                hasGracefulDifferenceLabeling_circuitListUnion_four_four_three
          · left
            refine hasGracefulDifferenceLabeling_replicate_four_two_mul_append ?_
            have hx5 : 5 ≤ x := by obtain ⟨k, rfl⟩ := hxodd; omega
            exact (hasGracefulDifferenceLabeling_iff_of_iso (circuitListUnionSingletonIso x)).mpr
              (hasGracefulDifferenceLabeling_directedCycle (Or.inr (by omega)))
        · simp at hO_len
      · have hO_all3 : ∀ m ∈ O, m = 3 := hcond.resolve_left hO_len
        have hO_rep : O = List.replicate O.length 3 := List.eq_replicate_of_mem hO_all3
        have hO_ge2 : 2 ≤ O.length := by omega
        left
        refine hasGracefulDifferenceLabeling_replicate_four_two_mul_append ?_
        have hpermO : O.Perm (List.replicate O.length 3) := List.Perm.of_eq hO_rep
        exact (hasGracefulDifferenceLabeling_circuitListUnion_of_perm hpermO).mpr
          ((hasGracefulDifferenceLabeling_iff_of_iso
            (disjointCopiesDirectedCycleIsoCircuitListUnion O.length 3)).mp
            (hasGracefulDifferenceLabeling_disjointCopies_three hO_ge2))
  · have hperm_step : (List.replicate (2 * q + 1) 4 ++ O).Perm
        (List.replicate (2 * q) 4 ++ (4 :: O)) := by
      have hrep : List.replicate (2 * q + 1) 4 = List.replicate (2 * q) 4 ++ [4] :=
        List.replicate_succ'
      rw [hrep, List.append_assoc]; exact List.Perm.refl _
    left
    refine (hasGracefulDifferenceLabeling_circuitListUnion_of_perm hperm_step).mpr ?_
    refine hasGracefulDifferenceLabeling_replicate_four_two_mul_append ?_
    by_cases hO_nil : O = []
    · subst hO_nil
      exact (hasGracefulDifferenceLabeling_iff_of_iso (circuitListUnionSingletonIso 4)).mpr
        (hasGracefulDifferenceLabeling_directedCycle (Or.inr le_rfl))
    · by_cases hO_len : O.length ≤ 1
      · rcases O with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · exact absurd rfl hO_nil
        · have hx2 : 2 ≤ x := hO2 x (by simp)
          obtain ⟨k, rfl⟩ := hOodd x (by simp)
          have hk1 : 1 ≤ k := by omega
          refine hasGracefulDifferenceLabeling_circuitListUnion_cons ?_
          exact (hasGracefulDifferenceLabeling_iff_of_iso
            (sumDigraphIso (RelIso.refl _) (circuitListUnionSingletonIso (2 * k + 1)))).mpr
            (hasGracefulDifferenceLabeling_directedCycle_four_sum_odd hk1)
        · simp at hO_len
      · have hO_all3 : ∀ m ∈ O, m = 3 := hcond.resolve_left hO_len
        have hO_rep : O = List.replicate O.length 3 := List.eq_replicate_of_mem hO_all3
        have hperm4O : (4 :: O).Perm (4 :: List.replicate O.length 3) :=
          List.Perm.cons 4 (List.Perm.of_eq hO_rep)
        refine (hasGracefulDifferenceLabeling_circuitListUnion_of_perm hperm4O).mpr ?_
        refine hasGracefulDifferenceLabeling_circuitListUnion_cons ?_
        exact (hasGracefulDifferenceLabeling_iff_of_iso
          (sumDigraphIso (RelIso.refl _)
            (disjointCopiesDirectedCycleIsoCircuitListUnion O.length 3))).mp
          (hasGracefulDifferenceLabeling_four_sum_disjointCopies_three (by omega))

/-- Directed-cycle isomorphism `Digraph.directedCycle m₁ ≃g Digraph.directedCycle m₂` from
`m₁ = m₂`. -/
private def directedCycleCastIso {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (Digraph.directedCycle m₁).Iso (Digraph.directedCycle m₂) where
  toEquiv := Fin.castOrderIso h
  map_rel_iff' {u v} := by subst h; rfl

/-- Inductive extension of Theorem 9 by prepending even-length circuits `m ≠ 4` (`m = 2` or
`m ≥ 6`) using Lemmas 3, 4, and 6. -/
private theorem hasGracefulDifferenceLabeling_even_nonfour_append (E M : List ℕ)
    (hE : ∀ m ∈ E, 2 ≤ m ∧ Even m ∧ m ≠ 4)
    (hbase : HasGracefulDifferenceLabeling (circuitListUnion M) ∨ M.Perm [3] ∨ M.Perm [2, 3]) :
    HasGracefulDifferenceLabeling (circuitListUnion (E ++ M)) ∨
      (E ++ M).Perm [3] ∨ (E ++ M).Perm [2, 3] := by
  induction E with
  | nil => exact hbase
  | @cons m E' ih =>
    have hm_prop := hE m (by simp)
    have hE' : ∀ x ∈ E', 2 ≤ x ∧ Even x ∧ x ≠ 4 := fun x hx ↦ hE x (List.mem_cons_of_mem _ hx)
    obtain ⟨k, rfl⟩ := hm_prop.2.1
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≠ 2 := by omega
    rcases ih hE' with hgdl | hperm3 | hperm23
    · left
      refine hasGracefulDifferenceLabeling_circuitListUnion_cons ?_
      let e : ((Digraph.directedCycle (k + k)).sum (circuitListUnion (E' ++ M))).Iso
          ((circuitListUnion (E' ++ M)).sum (Digraph.directedCycle (2 * k))) :=
        (sumDigraphCommIso _ _).trans
          (sumDigraphIso (RelIso.refl _) (directedCycleCastIso (by omega)))
      exact (hasGracefulDifferenceLabeling_iff_of_iso e).mpr
        (hasGracefulDifferenceLabeling_sum_directedCycle_two_mul hgdl hk1 hk2)
    · by_cases hk1_eq : k = 1
      · subst hk1_eq
        right; right
        exact List.Perm.cons 2 hperm3
      · left
        have hk3 : 3 ≤ k := by omega
        have hperm : ((k + k) :: (E' ++ M)).Perm [k + k, 3] := List.Perm.cons _ hperm3
        refine (hasGracefulDifferenceLabeling_circuitListUnion_of_perm hperm).mpr ?_
        refine hasGracefulDifferenceLabeling_circuitListUnion_cons ?_
        exact (hasGracefulDifferenceLabeling_iff_of_iso
          (sumDigraphIso (RelIso.refl _) (circuitListUnionSingletonIso 3))).mpr
          (hasGracefulDifferenceLabeling_directedCycle_sum_three (by omega))
    · by_cases hk1_eq : k = 1
      · subst hk1_eq
        left
        have hperm : ((1 + 1) :: (E' ++ M)).Perm [2, 2, 3] := List.Perm.cons 2 hperm23
        refine (hasGracefulDifferenceLabeling_circuitListUnion_of_perm hperm).mpr ?_
        let e : (circuitListUnion [2, 2, 3]).Iso
            (((Digraph.directedCycle 2).sum (Digraph.directedCycle 2)).sum
              (Digraph.directedCycle 3)) :=
          (circuitListUnionConsIso 2 [2, 3]).trans
            ((sumDigraphIso (RelIso.refl _)
              ((circuitListUnionConsIso 2 [3]).trans
                (sumDigraphIso (RelIso.refl _) (circuitListUnionSingletonIso 3)))).trans
              (sumDigraphAssocIso _ _ _).symm)
        exact (hasGracefulDifferenceLabeling_iff_of_iso e).mpr
          hasGracefulDifferenceLabeling_two_directedCycle_two_sum_three
      · left
        have hk3 : 3 ≤ k := by omega
        have hperm : ((k + k) :: (E' ++ M)).Perm (2 :: [k + k, 3]) :=
          (List.Perm.cons _ hperm23).trans (List.Perm.swap 2 (k + k) [3])
        refine (hasGracefulDifferenceLabeling_circuitListUnion_of_perm hperm).mpr ?_
        refine hasGracefulDifferenceLabeling_circuitListUnion_cons ?_
        have hbase6 : HasGracefulDifferenceLabeling (circuitListUnion [k + k, 3]) := by
          refine hasGracefulDifferenceLabeling_circuitListUnion_cons ?_
          exact (hasGracefulDifferenceLabeling_iff_of_iso
            (sumDigraphIso (RelIso.refl _) (circuitListUnionSingletonIso 3))).mpr
            (hasGracefulDifferenceLabeling_directedCycle_sum_three (by omega))
        let e : ((Digraph.directedCycle 2).sum (circuitListUnion [k + k, 3])).Iso
            ((circuitListUnion [k + k, 3]).sum (Digraph.directedCycle (2 * 1))) :=
          sumDigraphCommIso _ _
        exact (hasGracefulDifferenceLabeling_iff_of_iso e).mpr
          (hasGracefulDifferenceLabeling_sum_directedCycle_two_mul hbase6 le_rfl (by omega))

private lemma list_perm_filter_append {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter (fun x ↦ !p x)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a <;> simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true]
    · exact (List.Perm.cons a ih).trans List.perm_middle.symm
    · exact List.Perm.cons a ih

private lemma list_length_filter_ofFn {n : ℕ} (p : ℕ → Bool) (f : Fin n → ℕ) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter (fun i : Fin n ↦ p (f i))).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons]
    have hcard : (Finset.univ.filter (fun i : Fin (n + 1) ↦ p (f i))).card =
        (if p (f 0) then 1 else 0) +
          (Finset.univ.filter (fun i : Fin n ↦ p (f i.succ))).card := by
      simp only [Finset.card_filter, Fin.sum_univ_succ]
    rw [hcard, ← ih (fun i ↦ f i.succ)]
    cases h0 : p (f 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · simp only [↓reduceIte, List.length_cons]; omega

/-- **Theorem 9** (`Gracefull2019.tex`, lines 855–857, list form):
If `G = circuitListUnion L` is a finite disjoint union of circuits (`∀ m ∈ L, 2 ≤ m`) among which
at most one has odd length or all circuits of odd length have `3` vertices, then `G` admits a
graceful difference labeling unless `G` is isomorphic to `\overrightarrow{C_3}` or
`\overrightarrow{C_2} + \overrightarrow{C_3}`. -/
theorem hasGracefulDifferenceLabeling_circuitListUnion {L : List ℕ}
    (hL : ∀ m ∈ L, 2 ≤ m)
    (hcond : (L.filter (fun m ↦ m % 2 = 1)).length ≤ 1 ∨ ∀ m ∈ L, Odd m → m = 3)
    (hne3 : ¬ Nonempty ((circuitListUnion L).Iso (Digraph.directedCycle 3)))
    (hne23 : ¬ Nonempty ((circuitListUnion L).Iso
      ((Digraph.directedCycle 2).sum (Digraph.directedCycle 3)))) :
    HasGracefulDifferenceLabeling (circuitListUnion L) := by
  let E := L.filter (fun m ↦ m % 2 = 0)
  let O := L.filter (fun m ↦ m % 2 = 1)
  have hO_eq : L.filter (fun m : ℕ ↦ !(decide (m % 2 = 0))) = O := by
    congr 1; funext m; rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
  have hperm_EO : L.Perm (E ++ O) := by
    have h := list_perm_filter_append (fun m : ℕ ↦ decide (m % 2 = 0)) L
    rwa [hO_eq] at h
  let Eother := E.filter (fun m ↦ m ≠ 4)
  let E4 := E.filter (fun m ↦ m = 4)
  have hE4_eq : E.filter (fun m : ℕ ↦ !(decide (m ≠ 4))) = E4 := by
    congr 1; funext m; by_cases hm : m = 4 <;> simp [hm]
  have hperm_E : E.Perm (Eother ++ E4) := by
    have h := list_perm_filter_append (fun m : ℕ ↦ decide (m ≠ 4)) E
    rwa [hE4_eq] at h
  have hE4_rep : E4 = List.replicate E4.length 4 := by
    refine List.eq_replicate_of_mem (fun m hm ↦ ?_)
    exact decide_eq_true_iff.mp (List.mem_filter.mp hm).2
  have hperm_all : L.Perm (Eother ++ (List.replicate E4.length 4 ++ O)) := by
    refine hperm_EO.trans ((hperm_E.append_right O).trans ?_)
    rw [List.append_assoc, ← hE4_rep]
  have hO2 : ∀ m ∈ O, 2 ≤ m := fun m hm ↦ hL m (List.mem_of_mem_filter hm)
  have hOodd : ∀ m ∈ O, Odd m := by
    intro m hm
    have hmod : m % 2 = 1 := by simpa [O] using (List.mem_filter.mp hm).2
    exact Nat.odd_iff.mpr hmod
  have hOcond : O.length ≤ 1 ∨ ∀ m ∈ O, m = 3 := by
    rcases hcond with h1 | h3
    · exact Or.inl h1
    · exact Or.inr (fun m hm ↦ h3 m (List.mem_of_mem_filter hm) (hOodd m hm))
  have hEother : ∀ m ∈ Eother, 2 ≤ m ∧ Even m ∧ m ≠ 4 := by
    intro m hm
    have hm' := List.mem_filter.mp hm
    have hmE := List.mem_filter.mp hm'.1
    have hmod : m % 2 = 0 := by simpa using hmE.2
    exact ⟨hL m hmE.1, Nat.even_iff.mpr hmod, by simpa using hm'.2⟩
  have hbase : HasGracefulDifferenceLabeling (circuitListUnion (List.replicate E4.length 4 ++ O)) ∨
      (List.replicate E4.length 4 ++ O).Perm [3] ∨
      (List.replicate E4.length 4 ++ O).Perm [2, 3] := by
    rcases hasGracefulDifferenceLabeling_replicate_four_append_odd E4.length O hO2 hOodd hOcond with
      h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  rcases hasGracefulDifferenceLabeling_even_nonfour_append Eother
      (List.replicate E4.length 4 ++ O) hEother hbase with hgdl | hp3 | hp23
  · exact (hasGracefulDifferenceLabeling_circuitListUnion_of_perm hperm_all).mpr hgdl
  · exfalso
    obtain ⟨e1⟩ := nonempty_circuitListUnionIso_of_perm (hperm_all.trans hp3)
    exact hne3 ⟨e1.trans (circuitListUnionSingletonIso 3)⟩
  · exfalso
    obtain ⟨e1⟩ := nonempty_circuitListUnionIso_of_perm (hperm_all.trans hp23)
    exact hne23 ⟨e1.trans ((circuitListUnionConsIso 2 [3]).trans
      (sumDigraphIso (RelIso.refl _) (circuitListUnionSingletonIso 3)))⟩

/-- Equivalence form of **Theorem 9** (`Gracefull2019.tex`, lines 855–857, list form). -/
theorem hasGracefulDifferenceLabeling_circuitListUnion_iff {L : List ℕ}
    (hL : ∀ m ∈ L, 2 ≤ m)
    (hcond : (L.filter (fun m ↦ m % 2 = 1)).length ≤ 1 ∨ ∀ m ∈ L, Odd m → m = 3) :
    HasGracefulDifferenceLabeling (circuitListUnion L) ↔
      ¬ Nonempty ((circuitListUnion L).Iso (Digraph.directedCycle 3)) ∧
      ¬ Nonempty ((circuitListUnion L).Iso
        ((Digraph.directedCycle 2).sum (Digraph.directedCycle 3))) := by
  constructor
  · intro hgdl
    refine ⟨?_, ?_⟩
    · rintro ⟨e3⟩
      exact not_hasGracefulDifferenceLabeling_directedCycle_three
        ((hasGracefulDifferenceLabeling_iff_of_iso e3).mp hgdl)
    · rintro ⟨e23⟩
      exact not_hasGracefulDifferenceLabeling_directedCycle_two_sum_three
        ((hasGracefulDifferenceLabeling_iff_of_iso e23).mp hgdl)
  · rintro ⟨hne3, hne23⟩
    exact hasGracefulDifferenceLabeling_circuitListUnion hL hcond hne3 hne23

/-- Section 2 single-odd-circuit characterization (`Gracefull2019.tex`, line 282, list form):
if `G = circuitListUnion L` has at most one odd circuit, then `G` admits a graceful difference
labeling if and only if `G` is not isomorphic to `\overrightarrow{C_3}` or
`\overrightarrow{C_2} + \overrightarrow{C_3}`. -/
theorem hasGracefulDifferenceLabeling_circuitListUnion_atMostOneOdd_iff {L : List ℕ}
    (hL : ∀ m ∈ L, 2 ≤ m) (hodd : (L.filter (fun m ↦ m % 2 = 1)).length ≤ 1) :
    HasGracefulDifferenceLabeling (circuitListUnion L) ↔
      ¬ Nonempty ((circuitListUnion L).Iso (Digraph.directedCycle 3)) ∧
      ¬ Nonempty ((circuitListUnion L).Iso
        ((Digraph.directedCycle 2).sum (Digraph.directedCycle 3))) :=
  hasGracefulDifferenceLabeling_circuitListUnion_iff hL (Or.inl hodd)

/-- **Theorem 9** (`Gracefull2019.tex`, lines 855–857, indexed form):
If `G = circuitUnion k` is a finite disjoint union of directed circuits (`∀ i, 2 ≤ k i`), among
which at most one has an odd length, or all circuits of odd length have `3` vertices, then `G`
admits a graceful difference labeling, unless `G` is isomorphic to `\overrightarrow{C_3}` or
`\overrightarrow{C_2} + \overrightarrow{C_3}`. -/
theorem hasGracefulDifferenceLabeling_circuitUnion {ι : Type*} [Fintype ι] (k : ι → ℕ)
    (hk : ∀ i, 2 ≤ k i)
    (hcond : (Finset.univ.filter (fun i ↦ Odd (k i))).card ≤ 1 ∨ ∀ i, Odd (k i) → k i = 3)
    (hne3 : ¬ Nonempty ((circuitUnion k).Iso (Digraph.directedCycle 3)))
    (hne23 : ¬ Nonempty ((circuitUnion k).Iso
      ((Digraph.directedCycle 2).sum (Digraph.directedCycle 3)))) :
    HasGracefulDifferenceLabeling (circuitUnion k) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let k' : Fin (Fintype.card ι) → ℕ := k ∘ σ
  let eσ : (circuitUnion k).Iso (circuitUnion k') :=
    { toEquiv :=
        { toFun := fun p ↦ ⟨σ.symm p.1, Fin.cast (by simp [k']) p.2⟩
          invFun := fun q ↦ ⟨σ q.1, q.2⟩
          left_inv := fun ⟨i, u⟩ ↦ by
            refine Sigma.ext (σ.apply_symm_apply i) ?_
            exact (Fin.heq_ext_iff (by simp)).mpr rfl
          right_inv := fun ⟨j, u⟩ ↦ by
            refine Sigma.ext (σ.symm_apply_apply j) ?_
            exact (Fin.heq_ext_iff (by simp)).mpr rfl }
      map_rel_iff' := by
        rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
        dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, circuitUnion_adj]
        constructor
        · rintro ⟨hij, hadj⟩
          change σ.symm i₁ = σ.symm i₂ at hij
          obtain rfl : i₁ = i₂ := σ.symm.injective hij
          refine ⟨rfl, ?_⟩
          rw [Digraph.directedCycle_adj] at hadj ⊢
          have hk' : k' (σ.symm i₁) = k i₁ := by simp [k']
          change (u₁.1 + 1) % k i₁ = u₂.1
          change (u₁.1 + 1) % k' (σ.symm i₁) = u₂.1 at hadj
          rwa [hk'] at hadj
        · rintro ⟨hij, hadj⟩
          change i₁ = i₂ at hij
          subst hij
          refine ⟨rfl, ?_⟩
          rw [Digraph.directedCycle_adj] at hadj ⊢
          have hk' : k' (σ.symm i₁) = k i₁ := by simp [k']
          change (u₁.1 + 1) % k' (σ.symm i₁) = u₂.1
          change (u₁.1 + 1) % k i₁ = u₂.1 at hadj
          rwa [hk'] }
  let L := List.ofFn k'
  let eAll : (circuitUnion k).Iso (circuitListUnion L) :=
    eσ.trans (circuitUnionFinIsoCircuitListUnion k')
  refine (hasGracefulDifferenceLabeling_iff_of_iso eAll).mpr ?_
  refine hasGracefulDifferenceLabeling_circuitListUnion ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
    exact hk (σ j)
  · rcases hcond with h1 | h3
    · left
      have hlen : (L.filter (fun m ↦ m % 2 = 1)).length =
          (Finset.univ.filter (fun i ↦ Odd (k i))).card := by
        have hlen' : (L.filter (fun m ↦ m % 2 = 1)).length =
            (Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k' j % 2 = 1)).card := by
          simpa [L] using list_length_filter_ofFn (fun m : ℕ ↦ decide (m % 2 = 1)) k'
        rw [hlen']
        refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, k', Function.comp_apply] at hj ⊢
          exact Nat.odd_iff.mpr hj
        · intro j₁ _ j₂ _ h; exact σ.injective h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, k', Function.comp_apply,
            Equiv.apply_symm_apply]
          exact Nat.odd_iff.mp hi
      omega
    · right
      intro m hm hodd
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
      exact h3 (σ j) hodd
  · rintro ⟨e3⟩
    exact hne3 ⟨eAll.trans e3⟩
  · rintro ⟨e23⟩
    exact hne23 ⟨eAll.trans e23⟩

/-- Equivalence form of **Theorem 9** (`Gracefull2019.tex`, lines 855–857, indexed form). -/
theorem hasGracefulDifferenceLabeling_circuitUnion_iff {ι : Type*} [Fintype ι] (k : ι → ℕ)
    (hk : ∀ i, 2 ≤ k i)
    (hcond : (Finset.univ.filter (fun i ↦ Odd (k i))).card ≤ 1 ∨ ∀ i, Odd (k i) → k i = 3) :
    HasGracefulDifferenceLabeling (circuitUnion k) ↔
      ¬ Nonempty ((circuitUnion k).Iso (Digraph.directedCycle 3)) ∧
      ¬ Nonempty ((circuitUnion k).Iso
        ((Digraph.directedCycle 2).sum (Digraph.directedCycle 3))) := by
  constructor
  · intro hgdl
    refine ⟨?_, ?_⟩
    · rintro ⟨e3⟩
      exact not_hasGracefulDifferenceLabeling_directedCycle_three
        ((hasGracefulDifferenceLabeling_iff_of_iso e3).mp hgdl)
    · rintro ⟨e23⟩
      exact not_hasGracefulDifferenceLabeling_directedCycle_two_sum_three
        ((hasGracefulDifferenceLabeling_iff_of_iso e23).mp hgdl)
  · rintro ⟨hne3, hne23⟩
    exact hasGracefulDifferenceLabeling_circuitUnion k hk hcond hne3 hne23

/-- Section 2 single-odd-circuit characterization (`Gracefull2019.tex`, line 282, indexed form). -/
theorem hasGracefulDifferenceLabeling_circuitUnion_atMostOneOdd_iff {ι : Type*} [Fintype ι]
    (k : ι → ℕ) (hk : ∀ i, 2 ≤ k i)
    (hodd : (Finset.univ.filter (fun i ↦ Odd (k i))).card ≤ 1) :
    HasGracefulDifferenceLabeling (circuitUnion k) ↔
      ¬ Nonempty ((circuitUnion k).Iso (Digraph.directedCycle 3)) ∧
      ¬ Nonempty ((circuitUnion k).Iso
        ((Digraph.directedCycle 2).sum (Digraph.directedCycle 3))) :=
  hasGracefulDifferenceLabeling_circuitUnion_iff k hk (Or.inl hodd)

end MainTheorem

section OpenConjecture

/-- **Conjecture 1** (`Gracefull2019.tex`, lines 865–867):
If `G` is a finite disjoint union of directed circuits (`∀ i, 2 ≤ k i`), then `G` admits a
graceful difference labeling, unless `G` is isomorphic to `\overrightarrow{C_3}` or
`\overrightarrow{C_2} + \overrightarrow{C_3}`. -/
def HertzPicouleauConjecture.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (k : ι → ℕ),
    (∀ i, 2 ≤ k i) →
    ¬ Nonempty ((circuitUnion k).Iso (Digraph.directedCycle 3)) →
    ¬ Nonempty ((circuitUnion k).Iso ((Digraph.directedCycle 2).sum (Digraph.directedCycle 3))) →
    HasGracefulDifferenceLabeling (circuitUnion k)

/-- Definitional unfolding of `HertzPicouleauConjecture`. -/
lemma hertzPicouleauConjecture_def.{u} :
    HertzPicouleauConjecture.{u} =
      (∀ {ι : Type u} [Fintype ι] (k : ι → ℕ),
        (∀ i, 2 ≤ k i) →
        ¬ Nonempty ((circuitUnion k).Iso (Digraph.directedCycle 3)) →
        ¬ Nonempty ((circuitUnion k).Iso
          ((Digraph.directedCycle 2).sum (Digraph.directedCycle 3))) →
        HasGracefulDifferenceLabeling (circuitUnion k)) := rfl

/-- Characterization of `HertzPicouleauConjecture`. -/
@[simp, grind =] theorem hertzPicouleauConjecture_iff.{u} :
    HertzPicouleauConjecture.{u} ↔
      ∀ {ι : Type u} [Fintype ι] (k : ι → ℕ),
        (∀ i, 2 ≤ k i) →
        ¬ Nonempty ((circuitUnion k).Iso (Digraph.directedCycle 3)) →
        ¬ Nonempty ((circuitUnion k).Iso
          ((Digraph.directedCycle 2).sum (Digraph.directedCycle 3))) →
        HasGracefulDifferenceLabeling (circuitUnion k) := .rfl

/-- Section 2 reduction (`Gracefull2019.tex`, line 132): by Theorem 9, `HertzPicouleauConjecture`
is equivalent to the remaining case where `G` is a disjoint union of circuits with at least two
odd circuits, among which at least one has length `≥ 5`. -/
theorem hertzPicouleauConjecture_iff_atLeastTwoOdd_exists_ge_five.{u} :
    HertzPicouleauConjecture.{u} ↔
      ∀ {ι : Type u} [Fintype ι] (k : ι → ℕ),
        (∀ i, 2 ≤ k i) →
        2 ≤ (Finset.univ.filter (fun i ↦ Odd (k i))).card →
        (∃ i, Odd (k i) ∧ 5 ≤ k i) →
        HasGracefulDifferenceLabeling (circuitUnion k) := by
  constructor
  · intro hconj ι _ k hk htwo ⟨i₀, hodd₀, h5⟩
    have hcard_ge : 5 ≤ Fintype.card ((i : ι) × Fin (k i)) := by
      have hle : Fintype.card (Fin (k i₀)) ≤ Fintype.card ((i : ι) × Fin (k i)) :=
        Fintype.card_le_of_embedding
          ⟨fun u ↦ ⟨i₀, u⟩, fun u v h ↦ by
            have h' : (⟨i₀, u⟩ : (i : ι) × Fin (k i)) = ⟨i₀, v⟩ := h
            exact eq_of_heq (Sigma.ext_iff.mp h').2⟩
      simp only [Fintype.card_fin] at hle
      exact le_trans h5 hle
    refine hconj k hk ?_ ?_
    · rintro ⟨e3⟩
      have hcard3 : Fintype.card ((i : ι) × Fin (k i)) = Fintype.card (Fin 3) :=
        Fintype.card_congr e3.toEquiv
      rw [Fintype.card_fin] at hcard3
      omega
    · rintro ⟨e23⟩
      obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun i ↦ Odd (k i))).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hk1 : 3 ≤ k i₁ := by have := hk i₁; obtain ⟨m, hm⟩ := hi₁; omega
      have hk2 : 3 ≤ k i₂ := by have := hk i₂; obtain ⟨m, hm⟩ := hi₂; omega
      have hcard6 : 6 ≤ Fintype.card ((i : ι) × Fin (k i)) := by
        let emb : Fin (k i₁) ⊕ Fin (k i₂) ↪ (i : ι) × Fin (k i) :=
          ⟨fun x ↦ match x with | .inl u => ⟨i₁, u⟩ | .inr v => ⟨i₂, v⟩, by
            rintro (u₁ | v₁) (u₂ | v₂) h
            · have h' : (⟨i₁, u₁⟩ : (i : ι) × Fin (k i)) = ⟨i₁, u₂⟩ := h
              exact congrArg Sum.inl (eq_of_heq (Sigma.ext_iff.mp h').2)
            · have h' : (⟨i₁, u₁⟩ : (i : ι) × Fin (k i)) = ⟨i₂, v₂⟩ := h
              exact absurd (Sigma.ext_iff.mp h').1 hne12
            · have h' : (⟨i₂, v₁⟩ : (i : ι) × Fin (k i)) = ⟨i₁, u₂⟩ := h
              exact absurd (Sigma.ext_iff.mp h').1.symm hne12
            · have h' : (⟨i₂, v₁⟩ : (i : ι) × Fin (k i)) = ⟨i₂, v₂⟩ := h
              exact congrArg Sum.inr (eq_of_heq (Sigma.ext_iff.mp h').2)⟩
        have hle := Fintype.card_le_of_embedding emb
        simp only [Fintype.card_sum, Fintype.card_fin] at hle
        omega
      have hcard5 : Fintype.card ((i : ι) × Fin (k i)) = Fintype.card (Fin 2 ⊕ Fin 3) :=
        Fintype.card_congr e23.toEquiv
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard5
      omega
  · intro hrem ι _ k hk hne3 hne23
    by_cases hcond :
        (Finset.univ.filter (fun i ↦ Odd (k i))).card ≤ 1 ∨ ∀ i, Odd (k i) → k i = 3
    · exact hasGracefulDifferenceLabeling_circuitUnion k hk hcond hne3 hne23
    · push Not at hcond
      obtain ⟨htwo, i₀, hodd₀, hne3_i₀⟩ := hcond
      have hk_i₀ := hk i₀
      have h5 : 5 ≤ k i₀ := by obtain ⟨m, hm⟩ := hodd₀; omega
      exact hrem k hk (by omega) ⟨i₀, hodd₀, h5⟩

end OpenConjecture

end Papers.arxiv_1908_11300
