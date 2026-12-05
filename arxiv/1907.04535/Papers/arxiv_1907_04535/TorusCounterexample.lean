module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar, Balázs Patkós, Gregor Rus,
   Ismael G. Yero, "On general position sets in Cartesian products", arXiv:1907.04535,
   https://arxiv.org/abs/1907.04535. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04535.Torus

/-!
# Erratum 6: Counterexample to `gp(C_8 □ C_7) ≤ 6` (`main.tex:1055`)

This module refutes the computer-checked claim at `main.tex:1055` of `arXiv:1907.04535` asserting
that `gp(C_8 □ C_7) ≤ 6`. The explicit seven-vertex set
`{(0, 0), (1, 2), (2, 4), (3, 6), (4, 1), (5, 3), (6, 5)}` is a general position set of
`cycleGraph 8 □ cycleGraph 7`, and combined with `thm_torus_up` this establishes the exact value
`(cycleGraph 8 □ cycleGraph 7).generalPositionNumber = 7`.

## Main declarations

- `Papers.arxiv_1907_04535.sevenVertexC8C7Set`: explicit 7-vertex general position set in
  `cycleGraph 8 □ cycleGraph 7`.
- `Papers.arxiv_1907_04535.sevenVertexC8C7Set_def`,
  `Papers.arxiv_1907_04535.mem_sevenVertexC8C7Set_iff`: API lemmas for `sevenVertexC8C7Set`.
- `Papers.arxiv_1907_04535.sevenVertexC8C7Set_ncard`: `sevenVertexC8C7Set.ncard = 7`.
- `Papers.arxiv_1907_04535.sevenVertexC8C7Set_isGeneralPositionSet`: proves `sevenVertexC8C7Set`
  is in general position in `cycleGraph 8 □ cycleGraph 7`.
- `Papers.arxiv_1907_04535.cycleGraph_eight_boxProd_seven_generalPositionNumber`: exact value
  `(cycleGraph 8 □ cycleGraph 7).generalPositionNumber = 7`.
- `Papers.arxiv_1907_04535.erratum_torus_eight_seven_not_le_six`: refutation of `main.tex:1055`.
-/

public section

namespace Papers.arxiv_1907_04535

open SimpleGraph

private def sevenC8C7Pt : Fin 7 → Fin 8 × Fin 7
  | 0 => (0, 0)
  | 1 => (1, 2)
  | 2 => (2, 4)
  | 3 => (3, 6)
  | 4 => (4, 1)
  | 5 => (5, 3)
  | 6 => (6, 5)

private lemma sevenC8C7Pt_injective : Function.Injective sevenC8C7Pt := by
  decide

/-- Explicit 7-vertex general position set `{(0, 0), (1, 2), (2, 4), (3, 6), (4, 1), (5, 3),
(6, 5)}` in `cycleGraph 8 □ cycleGraph 7` refuting `gp(C_8 □ C_7) ≤ 6` (`main.tex:1055`). -/
def sevenVertexC8C7Set : Set (Fin 8 × Fin 7) :=
  {((0 : Fin 8), (0 : Fin 7)), (1, 2), (2, 4), (3, 6), (4, 1), (5, 3), (6, 5)}

/-- Definitional expansion of `sevenVertexC8C7Set`. -/
lemma sevenVertexC8C7Set_def :
    sevenVertexC8C7Set =
      {((0 : Fin 8), (0 : Fin 7)), (1, 2), (2, 4), (3, 6), (4, 1), (5, 3), (6, 5)} := by
  rfl

/-- Membership characterization for `sevenVertexC8C7Set`. -/
@[simp, grind =]
theorem mem_sevenVertexC8C7Set_iff {p : Fin 8 × Fin 7} :
    p ∈ sevenVertexC8C7Set ↔
      p = (0, 0) ∨ p = (1, 2) ∨ p = (2, 4) ∨ p = (3, 6) ∨ p = (4, 1) ∨ p = (5, 3) ∨ p = (6, 5) := by
  simp [sevenVertexC8C7Set_def]

private lemma sevenVertexC8C7Set_eq_range : sevenVertexC8C7Set = Set.range sevenC8C7Pt := by
  ext p
  simp only [mem_sevenVertexC8C7Set_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [sevenC8C7Pt]

/-- Cardinality of `sevenVertexC8C7Set`: `sevenVertexC8C7Set.ncard = 7`. -/
theorem sevenVertexC8C7Set_ncard : sevenVertexC8C7Set.ncard = 7 := by
  rw [sevenVertexC8C7Set_eq_range, Set.ncard_range_of_injective sevenC8C7Pt_injective, Nat.card_fin]

/-- `sevenVertexC8C7Set` is a general position set in `cycleGraph 8 □ cycleGraph 7`. -/
theorem sevenVertexC8C7Set_isGeneralPositionSet :
    (cycleGraph 8 □ cycleGraph 7).IsGeneralPositionSet sevenVertexC8C7Set := by
  have hgp :=
    (connected_cycleGraph_boxProd (r := 8) (s := 7) (by decide) (by decide)).preconnected
  rw [hgp.isGeneralPositionSet_iff_forall_ne_dist_lt]
  intro u v x hu hv hx huv hux hvx
  rw [sevenVertexC8C7Set_eq_range] at hu hv hx
  rcases hu with ⟨i, rfl⟩
  rcases hv with ⟨j, rfl⟩
  rcases hx with ⟨k, rfl⟩
  have hij : i ≠ j := fun h ↦ huv (by rw [h])
  have hik : i ≠ k := fun h ↦ hux (by rw [h])
  have hjk : j ≠ k := fun h ↦ hvx (by rw [h])
  rw [dist_cycleGraph_boxProd (by decide) (by decide),
    dist_cycleGraph_boxProd (by decide) (by decide),
    dist_cycleGraph_boxProd (by decide) (by decide)]
  have htri : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      min ((sevenC8C7Pt a).1 - (sevenC8C7Pt b).1).val ((sevenC8C7Pt b).1 - (sevenC8C7Pt a).1).val +
        min ((sevenC8C7Pt a).2 - (sevenC8C7Pt b).2).val
          ((sevenC8C7Pt b).2 - (sevenC8C7Pt a).2).val <
      (min ((sevenC8C7Pt a).1 - (sevenC8C7Pt c).1).val ((sevenC8C7Pt c).1 - (sevenC8C7Pt a).1).val +
        min ((sevenC8C7Pt a).2 - (sevenC8C7Pt c).2).val
          ((sevenC8C7Pt c).2 - (sevenC8C7Pt a).2).val) +
      (min ((sevenC8C7Pt c).1 - (sevenC8C7Pt b).1).val ((sevenC8C7Pt b).1 - (sevenC8C7Pt c).1).val +
        min ((sevenC8C7Pt c).2 - (sevenC8C7Pt b).2).val
          ((sevenC8C7Pt b).2 - (sevenC8C7Pt c).2).val) := by
    decide
  exact htri i j k hij hik hjk

/-- Exact general position number `(cycleGraph 8 □ cycleGraph 7).generalPositionNumber = 7`
(Erratum 6 repair of `main.tex:1055`). -/
theorem cycleGraph_eight_boxProd_seven_generalPositionNumber :
    (cycleGraph 8 □ cycleGraph 7).generalPositionNumber = 7 := by
  refine le_antisymm (thm_torus_up (by decide) (by decide)) ?_
  calc 7 = sevenVertexC8C7Set.ncard := sevenVertexC8C7Set_ncard.symm
    _ ≤ (cycleGraph 8 □ cycleGraph 7).generalPositionNumber :=
      sevenVertexC8C7Set_isGeneralPositionSet.ncard_le_generalPositionNumber

/-- Erratum 6 disproof (`main.tex:1055`): `(cycleGraph 8 □ cycleGraph 7).generalPositionNumber`
equals `7`, refuting the paper's computer-checked assertion `gp(C_8 □ C_7) ≤ 6`. -/
theorem erratum_torus_eight_seven_not_le_six :
    ¬ ((cycleGraph 8 □ cycleGraph 7).generalPositionNumber ≤ 6) := by
  rw [cycleGraph_eight_boxProd_seven_generalPositionNumber]
  decide

end Papers.arxiv_1907_04535
