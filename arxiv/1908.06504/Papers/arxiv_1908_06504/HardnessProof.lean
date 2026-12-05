module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin Aichholzer, Matias Korman, Yoshio
   Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber, "Graphs with large
   total angular resolution", arXiv:1908.06504, https://arxiv.org/abs/1908.06504. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06504.HardnessForward
public import Papers.arxiv_1908_06504.HardnessReverse

/-!
# NP-Hardness of Deciding `TAR(G) ≥ 60°` (Theorem 2)

Combines the polynomial-time computable reduction `euThreeSATToTARGraph` (`HardnessConstruction`),
soundness (`tarGraphCore_sound`, `HardnessReverse`), and completeness (`tarGraphCore_complete`,
`HardnessForward`) to prove **Theorem 2** (`thm:hard` / Appendix E of `arXiv:1908.06504`):
deciding whether a finite graph admits a straight-line drawing with total angular resolution at
least `60°` (`HasTARGeSixty`) is `NP`-hard.

## Main results

- `euThreeSATToTARGraph_mem_iff`: `euThreeSATToTARGraph φ ∈ HasTARGeSixty ↔ φ ∈ EUThreeSAT`.
- `polyTimeReducible_euThreeSAT_hasTARGeSixty`: `PolyTimeReducible encCNF encGraph EUThreeSAT
  HasTARGeSixty`.
- `theorem_tar_ge_sixty_npHard`: **Theorem 2** (`thm:hard`), `NPHard encGraph HasTARGeSixty`.
-/

public section

namespace Papers.arxiv_1908_06504

open Cslib.Complexity Cslib.Logic.PL

section HardnessTheorem

/-- Reduction correctness: `euThreeSATToTARGraph φ` admits a `TAR ≥ 60°` straight-line drawing if
and only if `φ ∈ EUThreeSAT`. -/
theorem euThreeSATToTARGraph_mem_iff (φ : CNF ℕ) :
    euThreeSATToTARGraph φ ∈ HasTARGeSixty ↔ φ ∈ EUThreeSAT := by
  cases hsyn : EUThreeSAT.syntaxCheck φ
  · rw [euThreeSATToTARGraph_of_syntaxCheck_false hsyn]
    refine ⟨fun h ↦ (starSevenGraph_notMem_hasTARGeSixty h).elim, fun hmem ↦ ?_⟩
    have htrue : EUThreeSAT.syntaxCheck φ = true := (EUThreeSAT.syntaxCheck_iff φ).mpr hmem.1
    rw [hsyn] at htrue; exact absurd htrue (by decide)
  · have hvalid : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
    by_cases hnil : φ = []
    · subst hnil
      rw [euThreeSATToTARGraph_nil]
      refine ⟨fun _ ↦ ⟨hvalid, ⟨fun _ ↦ false, by simp [CNF.eval]⟩⟩,
        fun _ ↦ singleVertexGraph_mem_hasTARGeSixty⟩
    · rw [euThreeSATToTARGraph_of_valid_ne_nil hsyn hnil]
      constructor
      · intro htar
        exact ⟨hvalid, tarGraphCore_sound hvalid hnil htar⟩
      · intro hmem
        exact tarGraphCore_complete hvalid hnil hmem.2

/-- Polynomial-time many-one reduction from `EUThreeSAT` to `HasTARGeSixty`. -/
theorem polyTimeReducible_euThreeSAT_hasTARGeSixty :
    PolyTimeReducible encCNF encGraph EUThreeSAT HasTARGeSixty :=
  ⟨euThreeSATToTARGraph, computableInPolyTime_euThreeSATToTARGraph,
    fun φ ↦ (euThreeSATToTARGraph_mem_iff φ).symm⟩

/-- **Theorem 2** (`thm:hard` and Appendix E of `arXiv:1908.06504`): deciding whether a finite
graph `G` admits a straight-line drawing with total angular resolution at least `60°`
(`TAR(G) ≥ 60°`) is `NP`-hard. -/
theorem theorem_tar_ge_sixty_npHard : NPHard encGraph HasTARGeSixty :=
  EUThreeSAT_npHard.trans polyTimeReducible_euThreeSAT_hasTARGeSixty

end HardnessTheorem

end Papers.arxiv_1908_06504
