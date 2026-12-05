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

public import Papers.arxiv_1908_11300.SingleAndEvenCircuits
public import Papers.arxiv_1908_11300.TrianglesBaseCases
public import Papers.arxiv_1908_11300.TrianglesCaseA
public import Papers.arxiv_1908_11300.TrianglesCaseB
public import Papers.arxiv_1908_11300.TrianglesCaseC
public import Papers.arxiv_1908_11300.TrianglesCaseD

/-!
# Lemmas 7 and 8: Inductive Proofs for Triangles and Four-Cycles

This module combines Lemma 5 (`SingleAndEvenCircuits`), the base cases (`TrianglesBaseCases`),
and the four recursive cases (`TrianglesCaseA`, `TrianglesCaseB`, `TrianglesCaseC`,
`TrianglesCaseD`) by strong induction on `n` to establish Lemma 7 (`n\overrightarrow{C_3}` admits
a graceful difference labeling iff `n ≥ 2` for `n ≥ 1`) and Lemma 8
(`\overrightarrow{C_4} + n\overrightarrow{C_3}` admits a graceful difference labeling for all
`n ≥ 1`).

## Main declarations

- `Papers.arxiv_1908_11300.hasBoundedGracefulDifferenceLabeling_disjointCopies_three`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_disjointCopies_three`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_disjointCopies_three_iff`
- `Papers.arxiv_1908_11300.hasGracefulDifferenceLabeling_four_sum_disjointCopies_three`

## Source correspondence

- `Gracefull2019.tex`, Lemma 7 (, lines 285–767)
  and lines 124, 864:
  `hasBoundedGracefulDifferenceLabeling_disjointCopies_three`,
  `hasGracefulDifferenceLabeling_disjointCopies_three`,
  `hasGracefulDifferenceLabeling_disjointCopies_three_iff`.
- `Gracefull2019.tex`, Lemma 8 (, lines 769–846):
  `hasGracefulDifferenceLabeling_four_sum_disjointCopies_three`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1908_11300

section InductiveProofs

/-- Every integer `n ≥ 10` decomposes into one of the four recursive cases A, B, C, or D of
Lemma 7 with `2 ≤ t < n`. -/
private theorem exists_triangle_case_decomp {n : ℕ} (hn : 10 ≤ n) :
    ∃ t θ : ℕ, 2 ≤ t ∧ t < n ∧ (
      (n = 2 * θ + t ∧ 3 * t - 2 ≤ θ ∧ θ ≤ 3 * t) ∨
      (n = 2 * θ + t ∧ θ = 3 * t + 1) ∨
      (n = 2 * θ + t - 1 ∧ 3 * t - 1 ≤ θ ∧ θ ≤ 3 * t) ∨
      (n = 2 * θ + t - 1 ∧ θ = 3 * t + 1)) := by
  let q := n / 7
  let r := n % 7
  have hqr : n = 7 * q + r := (Nat.div_add_mod n 7).symm
  have hr : r < 7 := Nat.mod_lt n (by omega)
  interval_cases r
  · refine ⟨q, 3 * q, by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · refine ⟨q, 3 * q + 1, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩
  · refine ⟨q, 3 * q + 1, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
  · refine ⟨q + 1, 3 * q + 1, by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · refine ⟨q + 1, 3 * q + 2, by omega, by omega,
      Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
  · refine ⟨q + 1, 3 * q + 2, by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · refine ⟨q + 1, 3 * q + 3, by omega, by omega,
      Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩

/-- Inductive bound for Lemma 7: for every `n ≥ 2`, `n\overrightarrow{C_3}` admits a graceful
difference labeling in which every arc has magnitude at most `3n - 2` and at most one arc has
magnitude `3n - 2`. -/
theorem hasBoundedGracefulDifferenceLabeling_disjointCopies_three {n : ℕ} (hn : 2 ≤ n) :
    HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin n) (Digraph.directedCycle 3)) (3 * (n : ℤ) - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn9 : n ≤ 9
    · exact hasBoundedGracefulDifferenceLabeling_disjointCopies_three_base hn hn9
    · obtain ⟨t, θ, ht, htn, hcases⟩ := exists_triangle_case_decomp (n := n) (by omega)
      have hind := ih t htn ht
      rcases hcases with ⟨rfl, hlo, hhi⟩ | ⟨rfl, heq⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, heq⟩
      · exact caseA_exists_bounded_labeling hlo hhi ht hind
      · exact caseB_exists_bounded_labeling heq ht hind
      · exact caseC_exists_bounded_labeling hlo hhi ht hind
      · exact caseD_exists_bounded_labeling heq ht hind

/-- Lemma 7 (`Gracefull2019.tex`, , line 285): for every `n ≥ 2`,
`n\overrightarrow{C_3}` admits a graceful difference labeling. -/
theorem hasGracefulDifferenceLabeling_disjointCopies_three {n : ℕ} (hn : 2 ≤ n) :
    HasGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin n) (Digraph.directedCycle 3)) :=
  (hasBoundedGracefulDifferenceLabeling_disjointCopies_three hn).hasGracefulDifferenceLabeling

/-- Sections 1 and 3 (`Gracefull2019.tex`, lines 124 and 864): for every `n ≥ 1`,
`n\overrightarrow{C_3}` admits a graceful difference labeling if and only if `n ≥ 2`. -/
theorem hasGracefulDifferenceLabeling_disjointCopies_three_iff {n : ℕ} (hn : 1 ≤ n) :
    HasGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin n) (Digraph.directedCycle 3)) ↔ 2 ≤ n := by
  constructor
  · intro hgdl
    by_contra hn2
    have hn1 : n = 1 := by omega
    subst hn1
    have hiso : (Digraph.directedCycle 3).Iso
        (Digraph.disjointCopies (Fin 1) (Digraph.directedCycle 3)) :=
      (circuitListUnionSingletonIso 3).symm.trans
        (disjointCopiesDirectedCycleIsoCircuitListUnion 1 3).symm
    exact not_hasGracefulDifferenceLabeling_directedCycle_three
      ((hasGracefulDifferenceLabeling_iff_of_iso hiso).mpr hgdl)
  · exact hasGracefulDifferenceLabeling_disjointCopies_three

/-- Lemma 8 (`Gracefull2019.tex`, , line 771): for every `n ≥ 1`,
`\overrightarrow{C_4} + n\overrightarrow{C_3}` admits a graceful difference labeling. -/
theorem hasGracefulDifferenceLabeling_four_sum_disjointCopies_three {n : ℕ} (hn : 1 ≤ n) :
    HasGracefulDifferenceLabeling
      ((Digraph.directedCycle 4).sum
        (Digraph.disjointCopies (Fin n) (Digraph.directedCycle 3))) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hbase := hasGracefulDifferenceLabeling_directedCycle_four_sum_odd (k := 1) le_rfl
    have hiso : ((Digraph.directedCycle 4).sum
        (Digraph.disjointCopies (Fin 1) (Digraph.directedCycle 3))).Iso
        ((Digraph.directedCycle 4).sum (Digraph.directedCycle (2 * 1 + 1))) :=
      sumDigraphIso (RelIso.refl _)
        ((disjointCopiesDirectedCycleIsoCircuitListUnion 1 3).trans
          (circuitListUnionSingletonIso 3))
    exact (hasGracefulDifferenceLabeling_iff_of_iso hiso).mpr hbase
  · have hn2 : 2 ≤ n := by omega
    by_cases hn8 : n ≤ 8
    · exact hasGracefulDifferenceLabeling_four_sum_disjointCopies_three_base hn2 hn8
    · obtain ⟨t, θ, ht, _, hcases⟩ := exists_triangle_case_decomp (n := n + 1) (by omega)
      have hind := hasBoundedGracefulDifferenceLabeling_disjointCopies_three ht
      rcases hcases with ⟨hn1', hlo, hhi⟩ | ⟨hn1', heq⟩ | ⟨hn1', hlo, hhi⟩ | ⟨hn1', heq⟩
      · have hn_eq : n = 2 * θ + t - 1 := by omega
        subst hn_eq
        exact caseA_exists_c4_labeling hlo hhi ht hind
      · have hn_eq : n = 2 * θ + t - 1 := by omega
        subst hn_eq
        exact caseB_exists_c4_labeling heq ht hind
      · have hn_eq : n = 2 * θ + t - 2 := by omega
        subst hn_eq
        exact caseC_exists_c4_labeling hlo hhi ht hind
      · have hn_eq : n = 2 * θ + t - 2 := by omega
        subst hn_eq
        exact caseD_exists_c4_labeling heq ht hind

end InductiveProofs

end Papers.arxiv_1908_11300
