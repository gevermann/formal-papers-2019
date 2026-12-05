module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Bagheri, Alireza Moghadamfar,
   Farzaneh Ramezani, "Concerning Some Properties of Signed Graphs Associated With Specific
   Graphs", arXiv:1909.06819 (v1), https://arxiv.org/abs/1909.06819v1. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Automorphism
public import Papers.arxiv_1909_06819.Auxiliary
public import Papers.arxiv_1909_06819.CompleteGraph

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Order.Units
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Main Results on Signed Complete Graphs and Generalized Petersen Graphs

This module formalizes Section 3 of Y. Bagheri, A. R. Moghaddamfar, and F. Ramezani,
*Concerning Some Properties of Signed Graphs Associated With Specific Graphs*
(`arXiv:1909.06819v1`), on canonical `SimpleGraph.SignedOn`, `SimpleGraph.SwitchingClass`,
`SimpleGraph.switchingIsoCount`, and `SimpleGraph.generalizedPetersenGraph` carriers under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lower bound for `K_n` (Theorem 3.1, )**:
   * `posDegree_add_negDegree`: `d⁺_Σ(v) + d⁻_Σ(v) = Γ.degree v`.
   * `completeGraph_isIso_iff_negGraph_iso`: two signed graphs on `K_V` are isomorphic iff their
     negative subgraphs are isomorphic.
   * `theorem_lower`: `ψ(n, ⌊n / 4⌋ - 1) ≤ switchingIsoCount K_n` for all `4 ≤ n`.
2. **Automorphism group of signed `GP(p, k)` (Theorem 3.2, )**:
   * `not_isSporadicGPAutPair_of_prime`, `gp_prime_aut_eq_dihedralSubgroup`, `card_gpAut_prime`:
     when `p ≥ 7` is prime, `1 ≤ k`, `2 * k < p`, and `k ^ 2 ≢ ±1 (mod p)`, `Aut(GP(p, k))`
     is dihedral of order `2 * p`.
   * `gpOuterEdgeSet`, `gpInnerEdgeSet`, `gpSpokeEdgeSet`, and `signImageCard` (`|σ(F)|`):
     invariance of `E₁, E₂, E₃` under the dihedral action and transitivity of `⟨α⟩` on each `E_i`.
   * `aut_signed_gp_prime_eq_top`, `aut_signed_gp_prime_card_le_two`, and `theorem_auto_p`:
     `Aut(Ψ) = A(p, k)` when `|σ(E₁)| = |σ(E₂)| = |σ(E₃)| = 1`, and `|Aut(Ψ)| ≤ 2` otherwise.
3. **Complete graph switching-class counts and orbit characterization**:
   * `card_signedOn_completeGraph`: `|S(K_n)| = 2 ^ C(n, 2)`.
   * `card_switchingClass_completeGraph`, `card_switchingClass_completeGraph_eq`, and
     `card_switchingClass_completeGraph_of_three_le`:
     `|Ω_s(K_n)| = 2 ^ (C(n, 2) + 1 - n) = 2 ^ ((n - 2)(n - 1) / 2)`.
   * `completeGraph_aut_mulEquiv` & `completeGraph_edge_transitive`: `Aut(K_V) ≃* Perm V` and
     edge transitivity of `Aut(K_n)`.
   * `lemma_orbit` & `lemma_orbit_fin`: `Aut(K_n)`-orbit characterization of `[K_n, σ]`.

## Main declarations

* `Papers.arxiv_1909_06819.posDegree_add_negDegree`,
  `Papers.arxiv_1909_06819.completeGraph_isIso_iff_negGraph_iso`,
  `Papers.arxiv_1909_06819.theorem_lower`.
* `Papers.arxiv_1909_06819.not_isSporadicGPAutPair_of_prime`,
  `Papers.arxiv_1909_06819.gp_prime_aut_eq_dihedralSubgroup`,
  `Papers.arxiv_1909_06819.card_gpAut_prime`,
  `Papers.arxiv_1909_06819.gpOuterEdgeSet`,
  `Papers.arxiv_1909_06819.gpInnerEdgeSet`,
  `Papers.arxiv_1909_06819.gpSpokeEdgeSet`,
  `Papers.arxiv_1909_06819.signImageCard`,
  `Papers.arxiv_1909_06819.aut_signed_gp_prime_eq_top`,
  `Papers.arxiv_1909_06819.aut_signed_gp_prime_card_le_two`,
  `Papers.arxiv_1909_06819.theorem_auto_p`.
* `Papers.arxiv_1909_06819.card_signedOn_completeGraph`,
  `Papers.arxiv_1909_06819.card_switchingClass_completeGraph`,
  `Papers.arxiv_1909_06819.card_switchingClass_completeGraph_eq`,
  `Papers.arxiv_1909_06819.completeGraph_aut_mulEquiv`,
  `Papers.arxiv_1909_06819.completeGraph_edge_transitive`,
  `Papers.arxiv_1909_06819.lemma_orbit`,
  `Papers.arxiv_1909_06819.lemma_orbit_fin`.

## Source correspondence

From `main.tex` (`arXiv:1909.06819v1`):
* Section 3, Theorem 3.1 (, `main.tex:261-284`): `posDegree_add_negDegree`,
  `completeGraph_isIso_iff_negGraph_iso`, `theorem_lower`.
* Section 3, Theorem 3.2 (, `main.tex:289-311`):
  `not_isSporadicGPAutPair_of_prime`, `gp_prime_aut_eq_dihedralSubgroup`, `card_gpAut_prime`,
  `gpOuterEdgeSet`, `gpInnerEdgeSet`, `gpSpokeEdgeSet`, `signImageCard`,
  `gpRot_pow_mapEdgeSet_mem_outer`, `gpRot_pow_mapEdgeSet_mem_inner`,
  `gpRot_pow_mapEdgeSet_mem_spoke`, `gpReflect_mapEdgeSet_mem_outer`,
  `gpReflect_mapEdgeSet_mem_inner`, `gpReflect_mapEdgeSet_mem_spoke`,
  `gpDihedralSubgroup_mapEdgeSet_mem_outer`, `gpDihedralSubgroup_mapEdgeSet_mem_inner`,
  `gpDihedralSubgroup_mapEdgeSet_mem_spoke`, `gpRot_transitive_outer`,
  `gpRot_transitive_inner`, `gpRot_transitive_spoke`, `aut_signed_gp_prime_eq_top`,
  `aut_signed_gp_prime_card_le_two`, `theorem_auto_p`.
* Section 3, Complete graph counts & Lemma 3.3 (, `main.tex:315-332`):
  `card_signedOn_completeGraph`, `card_switchingClass_completeGraph`,
  `card_switchingClass_completeGraph_eq`, `card_switchingClass_completeGraph_of_three_le`,
  `completeGraph_aut_mulEquiv`, `completeGraph_edge_transitive`, `lemma_orbit`,
  `lemma_orbit_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1909_06819

open SimpleGraph

/-! ### 1. Lower Bound for Complete Graphs (Theorem 3.1) -/

section LowerBoundSection3

/-- Sum of positive and negative signed degrees equals the underlying degree (`main.tex:261`). -/
theorem posDegree_add_negDegree {V : Type*} {Γ : SimpleGraph V} (sg : Γ.SignedOn) (v : V)
    [Fintype (Γ.neighborSet v)] :
    sg.posDegree v + sg.negDegree v = Γ.degree v :=
  SignedOn.posDegree_add_negDegree sg v

/-- Two signed graphs on a complete graph `K_V` are isomorphic if and only if their negative
spanning subgraphs are isomorphic (`main.tex:266`). -/
theorem completeGraph_isIso_iff_negGraph_iso {V : Type*}
    (sg₁ sg₂ : (⊤ : SimpleGraph V).SignedOn) :
    sg₁.IsIso sg₂ ↔ Nonempty (sg₁.negGraph ≃g sg₂.negGraph) := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨{ toEquiv := φ.toEquiv, map_rel_iff' := fun {u v} ↦ ?_ }⟩
    change sg₂.negGraph.Adj (φ u) (φ v) ↔ sg₁.negGraph.Adj u v
    rw [SignedOn.negGraph_adj, SignedOn.negGraph_adj]
    constructor
    · rintro ⟨huv, hs⟩
      have huv' : (⊤ : SimpleGraph V).Adj u v := φ.map_rel_iff.mp huv
      have hsign := hφ ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv'⟩
      have hmap : φ.mapEdgeSet ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv'⟩ =
          ⟨s(φ u, φ v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv⟩ := rfl
      rw [hmap, hs] at hsign
      exact ⟨huv', hsign.symm⟩
    · rintro ⟨huv', hs⟩
      have huv : (⊤ : SimpleGraph V).Adj (φ u) (φ v) := φ.map_adj_iff.mpr huv'
      have hsign := hφ ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv'⟩
      have hmap : φ.mapEdgeSet ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv'⟩ =
          ⟨s(φ u, φ v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv⟩ := rfl
      rw [hmap, hs] at hsign
      exact ⟨huv, hsign⟩
  · rintro ⟨ψ⟩
    let φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) :=
      SimpleGraph.Iso.completeGraph ψ.toEquiv
    refine ⟨φ, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : (⊤ : SimpleGraph V).Adj u v := (⊤ : SimpleGraph V).mem_edgeSet.mp he
      have hfuv : (⊤ : SimpleGraph V).Adj (φ u) (φ v) := φ.map_adj_iff.mpr huv
      have hmap : φ.mapEdgeSet ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv⟩ =
          ⟨s(φ u, φ v), (⊤ : SimpleGraph V).mem_edgeSet.mpr hfuv⟩ := rfl
      change sg₂.sign (φ.mapEdgeSet ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv⟩) =
        sg₁.sign ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv⟩
      rw [hmap]
      have hadj : sg₂.negGraph.Adj (φ u) (φ v) ↔ sg₁.negGraph.Adj u v := ψ.map_rel_iff
      rw [SignedOn.negGraph_adj, SignedOn.negGraph_adj] at hadj
      rcases Int.units_eq_one_or
          (sg₁.sign ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv⟩) with h1 | h1 <;>
        rcases Int.units_eq_one_or
          (sg₂.sign ⟨s(φ u, φ v), (⊤ : SimpleGraph V).mem_edgeSet.mpr hfuv⟩) with h2 | h2
      · exact h2.trans h1.symm
      · have : sg₁.negGraph.Adj u v := by
          rw [SignedOn.negGraph_adj]
          exact hadj.mp ⟨hfuv, h2⟩
        rw [SignedOn.negGraph_adj] at this
        exact absurd (this.2.symm.trans h1) (by decide)
      · have : sg₂.negGraph.Adj (φ u) (φ v) := by
          rw [SignedOn.negGraph_adj]
          exact hadj.mpr ⟨huv, h1⟩
        rw [SignedOn.negGraph_adj] at this
        exact absurd (this.2.symm.trans h2) (by decide)
      · exact h2.trans h1.symm

/-- **Theorem 3.1** (, `main.tex:263-284`): for `n ≥ 4`, the number of mutually
switching non-isomorphic signed graphs on `K_n` is at least `ψ(n, ⌊n / 4⌋ - 1)`. -/
theorem theorem_lower {n : ℕ} (hn : 4 ≤ n) :
    nonIsoBoundedMaxDegCount n (n / 4 - 1) ≤
      switchingIsoCount (⊤ : SimpleGraph (Fin n)) :=
  switchingIsoCount_completeGraph_ge hn

end LowerBoundSection3

/-! ### 2. Automorphism Group of Signed `GP(p, k)` (Theorem 3.2) -/

section GeneralizedPetersenSignedAut

/-- No pair `(p, k)` with prime `p ≥ 7` is a sporadic automorphism pair for `GP(p, k)`. -/
theorem not_isSporadicGPAutPair_of_prime {p k : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    ¬ IsSporadicGPAutPair p k := by
  rw [isSporadicGPAutPair_iff]
  rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;>
    first | omega | exact absurd hp (by decide)

/-- For prime `p ≥ 7` with `1 ≤ k`, `2 * k < p`, and `k ^ 2 ≢ ±1 (mod p)`, `Aut(GP(p, k))`
equals the dihedral subgroup `gpDihedralSubgroup p k` (`main.tex:289-290`). -/
theorem gp_prime_aut_eq_dihedralSubgroup {p k : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hk : 1 ≤ k) (hpk : 2 * k < p)
    (h1 : (k : ZMod p) ^ 2 ≠ 1) (h2 : (k : ZMod p) ^ 2 ≠ -1) :
    gpDihedralSubgroup p k = ⊤ :=
  gp_aut_eq_dihedralSubgroup_of_sq_ne hk hpk (not_isSporadicGPAutPair_of_prime hp hp7) h1 h2

/-- For prime `p ≥ 7` with `1 ≤ k`, `2 * k < p`, and `k ^ 2 ≢ ±1 (mod p)`,
`|Aut(GP(p, k))| = 2 * p` (`main.tex:290`). -/
theorem card_gpAut_prime {p k : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hk : 1 ≤ k) (hpk : 2 * k < p)
    (h1 : (k : ZMod p) ^ 2 ≠ 1) (h2 : (k : ZMod p) ^ 2 ≠ -1) :
    Nat.card (generalizedPetersenGraph p k ≃g generalizedPetersenGraph p k) = 2 * p :=
  card_gpAut_of_sq_ne hk hpk (not_isSporadicGPAutPair_of_prime hp hp7) h1 h2

/-- The outer-rim edge set `E₁ = {(0, j)(0, j + 1) | j ∈ ZMod p}` of `GP(p, k)`
(`main.tex:295`). -/
def gpOuterEdgeSet (p k : ℕ) : Set (generalizedPetersenGraph p k).edgeSet :=
  {e | ∃ j : ZMod p, e.1 = s(.inl j, .inl (j + 1))}

/-- Definitional unfolding of `gpOuterEdgeSet`. -/
theorem gpOuterEdgeSet_def (p k : ℕ) :
    gpOuterEdgeSet p k = {e | ∃ j : ZMod p, e.1 = s(.inl j, .inl (j + 1))} := by
  rw [gpOuterEdgeSet]

/-- Membership characterization for `gpOuterEdgeSet`. -/
@[simp]
theorem mem_gpOuterEdgeSet_iff {p k : ℕ} (e : (generalizedPetersenGraph p k).edgeSet) :
    e ∈ gpOuterEdgeSet p k ↔ ∃ j : ZMod p, e.1 = s(.inl j, .inl (j + 1)) := by
  rw [gpOuterEdgeSet_def]
  rfl

/-- The inner-star edge set `E₂ = {(1, j)(1, j + k) | j ∈ ZMod p}` of `GP(p, k)`
(`main.tex:296`). -/
def gpInnerEdgeSet (p k : ℕ) : Set (generalizedPetersenGraph p k).edgeSet :=
  {e | ∃ j : ZMod p, e.1 = s(.inr j, .inr (j + (k : ZMod p)))}

/-- Definitional unfolding of `gpInnerEdgeSet`. -/
theorem gpInnerEdgeSet_def (p k : ℕ) :
    gpInnerEdgeSet p k = {e | ∃ j : ZMod p, e.1 = s(.inr j, .inr (j + (k : ZMod p)))} := by
  rw [gpInnerEdgeSet]

/-- Membership characterization for `gpInnerEdgeSet`. -/
@[simp]
theorem mem_gpInnerEdgeSet_iff {p k : ℕ} (e : (generalizedPetersenGraph p k).edgeSet) :
    e ∈ gpInnerEdgeSet p k ↔ ∃ j : ZMod p, e.1 = s(.inr j, .inr (j + (k : ZMod p))) := by
  rw [gpInnerEdgeSet_def]
  rfl

/-- The spoke edge set `E₃ = {(0, j)(1, j) | j ∈ ZMod p}` of `GP(p, k)` (`main.tex:297`). -/
def gpSpokeEdgeSet (p k : ℕ) : Set (generalizedPetersenGraph p k).edgeSet :=
  {e | ∃ j : ZMod p, e.1 = s(.inl j, .inr j)}

/-- Definitional unfolding of `gpSpokeEdgeSet`. -/
theorem gpSpokeEdgeSet_def (p k : ℕ) :
    gpSpokeEdgeSet p k = {e | ∃ j : ZMod p, e.1 = s(.inl j, .inr j)} := by
  rw [gpSpokeEdgeSet]

/-- Membership characterization for `gpSpokeEdgeSet`. -/
@[simp]
theorem mem_gpSpokeEdgeSet_iff {p k : ℕ} (e : (generalizedPetersenGraph p k).edgeSet) :
    e ∈ gpSpokeEdgeSet p k ↔ ∃ j : ZMod p, e.1 = s(.inl j, .inr j) := by
  rw [gpSpokeEdgeSet_def]
  rfl

/-- Every edge of `GP(p, k)` lies in `E₁`, `E₂`, or `E₃`. -/
theorem mem_gpOuter_or_inner_or_spoke {p k : ℕ}
    (e : (generalizedPetersenGraph p k).edgeSet) :
    e ∈ gpOuterEdgeSet p k ∨ e ∈ gpInnerEdgeSet p k ∨ e ∈ gpSpokeEdgeSet p k := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases u with i | i <;> rcases v with j | j
    · rw [generalizedPetersenGraph_adj_inl_inl] at he
      rcases he.2 with rfl | rfl
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inl ⟨j, Sym2.eq_swap⟩
    · rw [generalizedPetersenGraph_adj_inl_inr] at he
      subst he
      exact Or.inr (Or.inr ⟨i, rfl⟩)
    · rw [generalizedPetersenGraph_adj_inr_inl] at he
      subst he
      exact Or.inr (Or.inr ⟨i, Sym2.eq_swap⟩)
    · rw [generalizedPetersenGraph_adj_inr_inr] at he
      rcases he.2 with rfl | rfl
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inl ⟨j, Sym2.eq_swap⟩)

/-- The cardinality `|σ(F)| = |{σ(e) | e ∈ F}|` of edge signs attained on `F`
(`main.tex:294`). -/
noncomputable def signImageCard {V : Type*} {Γ : SimpleGraph V} (sg : Γ.SignedOn)
    (F : Set Γ.edgeSet) : ℕ :=
  (sg.sign '' F).ncard

/-- Definitional unfolding of `signImageCard`. -/
theorem signImageCard_def {V : Type*} {Γ : SimpleGraph V} (sg : Γ.SignedOn)
    (F : Set Γ.edgeSet) :
    signImageCard sg F = (sg.sign '' F).ncard := by
  rw [signImageCard]

/-- For nonempty `F`, `|σ(F)| = 1` iff `σ '' F` is a subsingleton. -/
theorem signImageCard_eq_one_iff_subsingleton {V : Type*} {Γ : SimpleGraph V}
    (sg : Γ.SignedOn) {F : Set Γ.edgeSet} (hF : F.Nonempty) :
    signImageCard sg F = 1 ↔ (sg.sign '' F).Subsingleton := by
  rw [signImageCard_def, Set.ncard_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    rw [ha]
    exact Set.subsingleton_singleton
  · intro hsub
    obtain ⟨e, he⟩ := hF
    exact ⟨sg.sign e, hsub.eq_singleton_of_mem ⟨e, he, rfl⟩⟩

private lemma sign_eq_of_signImageCard_eq_one {V : Type*} {Γ : SimpleGraph V}
    {sg : Γ.SignedOn} {F : Set Γ.edgeSet} (hF : F.Nonempty)
    (hcard : signImageCard sg F = 1) {e₁ e₂ : Γ.edgeSet} (he₁ : e₁ ∈ F) (he₂ : e₂ ∈ F) :
    sg.sign e₁ = sg.sign e₂ :=
  ((signImageCard_eq_one_iff_subsingleton sg hF).mp hcard) ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩

/-- `gpOuterEdgeSet p k` is nonempty whenever `3 ≤ p`. -/
theorem gpOuterEdgeSet_nonempty {p : ℕ} (hp : 3 ≤ p) (k : ℕ) :
    (gpOuterEdgeSet p k).Nonempty :=
  ⟨⟨s(.inl 0, .inl (0 + 1)),
    (generalizedPetersenGraph p k).mem_edgeSet.mpr (generalizedPetersenGraph_adj_outer_add hp 0)⟩,
    ⟨0, rfl⟩⟩

/-- `gpInnerEdgeSet p k` is nonempty whenever `1 ≤ k` and `2 * k < p`. -/
theorem gpInnerEdgeSet_nonempty {p k : ℕ} (hk : 1 ≤ k) (hpk : 2 * k < p) :
    (gpInnerEdgeSet p k).Nonempty :=
  ⟨⟨s(.inr 0, .inr (0 + (k : ZMod p))),
    (generalizedPetersenGraph p k).mem_edgeSet.mpr
      (generalizedPetersenGraph_adj_inner_add hk hpk 0)⟩,
    ⟨0, rfl⟩⟩

/-- `gpSpokeEdgeSet p k` is nonempty for all `p, k`. -/
theorem gpSpokeEdgeSet_nonempty (p k : ℕ) : (gpSpokeEdgeSet p k).Nonempty :=
  ⟨⟨s(.inl 0, .inr 0),
    (generalizedPetersenGraph p k).mem_edgeSet.mpr (generalizedPetersenGraph_adj_spoke 0)⟩,
    ⟨0, rfl⟩⟩

private lemma mapEdgeSet_val {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) (e : G.edgeSet) :
    (φ.mapEdgeSet e).1 = e.1.map φ := rfl

private lemma gpShift_mapEdgeSet_mem_outer (p k : ℕ) (a : ZMod p)
    {e : (generalizedPetersenGraph p k).edgeSet} (he : e ∈ gpOuterEdgeSet p k) :
    (gpShift p k a).mapEdgeSet e ∈ gpOuterEdgeSet p k := by
  obtain ⟨j, hj⟩ := he
  refine ⟨j + a, ?_⟩
  rw [mapEdgeSet_val, hj]
  simp [Sym2.map_mk, add_right_comm]

private lemma gpShift_mapEdgeSet_mem_inner (p k : ℕ) (a : ZMod p)
    {e : (generalizedPetersenGraph p k).edgeSet} (he : e ∈ gpInnerEdgeSet p k) :
    (gpShift p k a).mapEdgeSet e ∈ gpInnerEdgeSet p k := by
  obtain ⟨j, hj⟩ := he
  refine ⟨j + a, ?_⟩
  rw [mapEdgeSet_val, hj]
  simp [Sym2.map_mk, add_right_comm]

private lemma gpShift_mapEdgeSet_mem_spoke (p k : ℕ) (a : ZMod p)
    {e : (generalizedPetersenGraph p k).edgeSet} (he : e ∈ gpSpokeEdgeSet p k) :
    (gpShift p k a).mapEdgeSet e ∈ gpSpokeEdgeSet p k := by
  obtain ⟨j, hj⟩ := he
  refine ⟨j + a, ?_⟩
  rw [mapEdgeSet_val, hj]
  simp [Sym2.map_mk]

/-- `gpOuterEdgeSet p k` is invariant under powers of the rotation `gpRot p k`. -/
theorem gpRot_pow_mapEdgeSet_mem_outer (p k m : ℕ)
    {e : (generalizedPetersenGraph p k).edgeSet} (he : e ∈ gpOuterEdgeSet p k) :
    ((gpRot p k) ^ m).mapEdgeSet e ∈ gpOuterEdgeSet p k := by
  rw [gpRot_pow]
  exact gpShift_mapEdgeSet_mem_outer p k (m : ZMod p) he

/-- `gpInnerEdgeSet p k` is invariant under powers of the rotation `gpRot p k`. -/
theorem gpRot_pow_mapEdgeSet_mem_inner (p k m : ℕ)
    {e : (generalizedPetersenGraph p k).edgeSet} (he : e ∈ gpInnerEdgeSet p k) :
    ((gpRot p k) ^ m).mapEdgeSet e ∈ gpInnerEdgeSet p k := by
  rw [gpRot_pow]
  exact gpShift_mapEdgeSet_mem_inner p k (m : ZMod p) he

/-- `gpSpokeEdgeSet p k` is invariant under powers of the rotation `gpRot p k`. -/
theorem gpRot_pow_mapEdgeSet_mem_spoke (p k m : ℕ)
    {e : (generalizedPetersenGraph p k).edgeSet} (he : e ∈ gpSpokeEdgeSet p k) :
    ((gpRot p k) ^ m).mapEdgeSet e ∈ gpSpokeEdgeSet p k := by
  rw [gpRot_pow]
  exact gpShift_mapEdgeSet_mem_spoke p k (m : ZMod p) he

/-- `gpOuterEdgeSet p k` is invariant under the reflection `gpReflect p k`. -/
theorem gpReflect_mapEdgeSet_mem_outer (p k : ℕ)
    {e : (generalizedPetersenGraph p k).edgeSet} (he : e ∈ gpOuterEdgeSet p k) :
    (gpReflect p k).mapEdgeSet e ∈ gpOuterEdgeSet p k := by
  obtain ⟨j, hj⟩ := he
  refine ⟨-(j + 1), ?_⟩
  have hring : -(j + 1) + 1 = -j := by ring
  rw [mapEdgeSet_val, hj, Sym2.map_mk, gpReflect_apply_inl, gpReflect_apply_inl, Sym2.eq_swap,
    hring]

/-- `gpInnerEdgeSet p k` is invariant under the reflection `gpReflect p k`. -/
theorem gpReflect_mapEdgeSet_mem_inner (p k : ℕ)
    {e : (generalizedPetersenGraph p k).edgeSet} (he : e ∈ gpInnerEdgeSet p k) :
    (gpReflect p k).mapEdgeSet e ∈ gpInnerEdgeSet p k := by
  obtain ⟨j, hj⟩ := he
  refine ⟨-(j + (k : ZMod p)), ?_⟩
  have hring : -(j + (k : ZMod p)) + (k : ZMod p) = -j := by ring
  rw [mapEdgeSet_val, hj, Sym2.map_mk, gpReflect_apply_inr, gpReflect_apply_inr, Sym2.eq_swap,
    hring]

/-- `gpSpokeEdgeSet p k` is invariant under the reflection `gpReflect p k`. -/
theorem gpReflect_mapEdgeSet_mem_spoke (p k : ℕ)
    {e : (generalizedPetersenGraph p k).edgeSet} (he : e ∈ gpSpokeEdgeSet p k) :
    (gpReflect p k).mapEdgeSet e ∈ gpSpokeEdgeSet p k := by
  obtain ⟨j, hj⟩ := he
  refine ⟨-j, ?_⟩
  rw [mapEdgeSet_val, hj]
  simp [Sym2.map_mk]

private lemma mapEdgeSet_mul {V : Type*} {G : SimpleGraph V} (φ ψ : G ≃g G) (e : G.edgeSet) :
    (φ * ψ).mapEdgeSet e = φ.mapEdgeSet (ψ.mapEdgeSet e) := by
  ext : 1
  simp [SimpleGraph.Iso.mapEdgeSet, Sym2.map_map, RelIso.coe_mul]

private lemma mapEdgeSet_one_eq {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    (1 : G ≃g G).mapEdgeSet e = e := by
  ext : 1
  simp [SimpleGraph.Iso.mapEdgeSet, RelIso.coe_one, Sym2.map_id]

private lemma mapEdgeSet_inv_apply {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) (e : G.edgeSet) :
    φ.mapEdgeSet (φ⁻¹.mapEdgeSet e) = e := by
  ext : 1
  simp [SimpleGraph.Iso.mapEdgeSet, Sym2.map_map]

private lemma mapEdgeSet_apply_inv {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) (e : G.edgeSet) :
    φ⁻¹.mapEdgeSet (φ.mapEdgeSet e) = e := by
  ext : 1
  simp [SimpleGraph.Iso.mapEdgeSet, Sym2.map_map]

private lemma gpDihedralSubgroup_mapEdgeSet_mem (p k : ℕ)
    {S : Set (generalizedPetersenGraph p k).edgeSet}
    (hshift : ∀ a : ZMod p, ∀ {e}, e ∈ S → (gpShift p k a).mapEdgeSet e ∈ S)
    (hrefl : ∀ {e}, e ∈ S → (gpReflect p k).mapEdgeSet e ∈ S)
    {φ : generalizedPetersenGraph p k ≃g generalizedPetersenGraph p k}
    (hφ : φ ∈ gpDihedralSubgroup p k) {e : (generalizedPetersenGraph p k).edgeSet} :
    φ.mapEdgeSet e ∈ S ↔ e ∈ S := by
  rw [gpDihedralSubgroup_def] at hφ
  suffices h : ∀ e : (generalizedPetersenGraph p k).edgeSet,
      φ.mapEdgeSet e ∈ S ↔ e ∈ S from h e
  induction hφ using Subgroup.closure_induction with
  | mem x hx =>
    intro e
    rcases hx with rfl | rfl
    · constructor
      · intro hx
        have h := hshift (-1) hx
        rwa [← gpRot_symm p k, show (gpRot p k).symm = (gpRot p k)⁻¹ from rfl,
          mapEdgeSet_apply_inv] at h
      · intro he
        rw [gpRot_def]
        exact hshift 1 he
    · constructor
      · intro hx
        have h := hrefl hx
        have hcancel : (gpReflect p k).mapEdgeSet ((gpReflect p k).mapEdgeSet e) = e := by
          have h1 := mapEdgeSet_apply_inv (gpReflect p k) e
          rwa [show (gpReflect p k)⁻¹ = gpReflect p k from gpReflect_symm p k] at h1
        rwa [hcancel] at h
      · exact hrefl
  | one => intro e; rw [mapEdgeSet_one_eq]
  | mul x y _ _ ihx ihy => intro e; rw [mapEdgeSet_mul, ihx, ihy]
  | inv x _ ihx =>
    intro e
    have h := ihx (x⁻¹.mapEdgeSet e)
    rw [mapEdgeSet_inv_apply] at h
    exact h.symm

/-- `gpOuterEdgeSet p k` is invariant under the dihedral subgroup `gpDihedralSubgroup p k`. -/
theorem gpDihedralSubgroup_mapEdgeSet_mem_outer (p k : ℕ)
    {φ : generalizedPetersenGraph p k ≃g generalizedPetersenGraph p k}
    (hφ : φ ∈ gpDihedralSubgroup p k) {e : (generalizedPetersenGraph p k).edgeSet} :
    φ.mapEdgeSet e ∈ gpOuterEdgeSet p k ↔ e ∈ gpOuterEdgeSet p k :=
  gpDihedralSubgroup_mapEdgeSet_mem p k (gpShift_mapEdgeSet_mem_outer p k)
    (gpReflect_mapEdgeSet_mem_outer p k) hφ

/-- `gpInnerEdgeSet p k` is invariant under the dihedral subgroup `gpDihedralSubgroup p k`. -/
theorem gpDihedralSubgroup_mapEdgeSet_mem_inner (p k : ℕ)
    {φ : generalizedPetersenGraph p k ≃g generalizedPetersenGraph p k}
    (hφ : φ ∈ gpDihedralSubgroup p k) {e : (generalizedPetersenGraph p k).edgeSet} :
    φ.mapEdgeSet e ∈ gpInnerEdgeSet p k ↔ e ∈ gpInnerEdgeSet p k :=
  gpDihedralSubgroup_mapEdgeSet_mem p k (gpShift_mapEdgeSet_mem_inner p k)
    (gpReflect_mapEdgeSet_mem_inner p k) hφ

/-- `gpSpokeEdgeSet p k` is invariant under the dihedral subgroup `gpDihedralSubgroup p k`. -/
theorem gpDihedralSubgroup_mapEdgeSet_mem_spoke (p k : ℕ)
    {φ : generalizedPetersenGraph p k ≃g generalizedPetersenGraph p k}
    (hφ : φ ∈ gpDihedralSubgroup p k) {e : (generalizedPetersenGraph p k).edgeSet} :
    φ.mapEdgeSet e ∈ gpSpokeEdgeSet p k ↔ e ∈ gpSpokeEdgeSet p k :=
  gpDihedralSubgroup_mapEdgeSet_mem p k (gpShift_mapEdgeSet_mem_spoke p k)
    (gpReflect_mapEdgeSet_mem_spoke p k) hφ

private lemma gpRot_transitive_of_param {p k : ℕ} (hp : 1 ≤ p)
    (f g : ZMod p → ZMod p ⊕ ZMod p)
    (hf : ∀ j a : ZMod p, gpShift p k a (f j) = f (j + a))
    (hg : ∀ j a : ZMod p, gpShift p k a (g j) = g (j + a))
    {e₁ e₂ : (generalizedPetersenGraph p k).edgeSet}
    (h₁ : ∃ j : ZMod p, e₁.1 = s(f j, g j))
    (h₂ : ∃ j : ZMod p, e₂.1 = s(f j, g j)) :
    ∃ m : ℕ, ((gpRot p k) ^ m).mapEdgeSet e₁ = e₂ := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨j₁, hj₁⟩ := h₁
  obtain ⟨j₂, hj₂⟩ := h₂
  refine ⟨(j₂ - j₁).val, Subtype.ext ?_⟩
  rw [gpRot_pow, ZMod.natCast_zmod_val, mapEdgeSet_val, hj₁, Sym2.map_mk, hf, hg, hj₂,
    add_sub_cancel]

/-- `⟨gpRot p k⟩` acts transitively on `gpOuterEdgeSet p k` (`main.tex:300-302`). -/
theorem gpRot_transitive_outer {p k : ℕ} (hp : 1 ≤ p)
    {e₁ e₂ : (generalizedPetersenGraph p k).edgeSet}
    (h₁ : e₁ ∈ gpOuterEdgeSet p k) (h₂ : e₂ ∈ gpOuterEdgeSet p k) :
    ∃ m : ℕ, ((gpRot p k) ^ m).mapEdgeSet e₁ = e₂ :=
  gpRot_transitive_of_param hp (fun j ↦ .inl j) (fun j ↦ .inl (j + 1))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [add_right_comm]) h₁ h₂

/-- `⟨gpRot p k⟩` acts transitively on `gpInnerEdgeSet p k` (`main.tex:300-302`). -/
theorem gpRot_transitive_inner {p k : ℕ} (hp : 1 ≤ p)
    {e₁ e₂ : (generalizedPetersenGraph p k).edgeSet}
    (h₁ : e₁ ∈ gpInnerEdgeSet p k) (h₂ : e₂ ∈ gpInnerEdgeSet p k) :
    ∃ m : ℕ, ((gpRot p k) ^ m).mapEdgeSet e₁ = e₂ :=
  gpRot_transitive_of_param hp (fun j ↦ .inr j) (fun j ↦ .inr (j + (k : ZMod p)))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [add_right_comm]) h₁ h₂

/-- `⟨gpRot p k⟩` acts transitively on `gpSpokeEdgeSet p k` (`main.tex:300-302`). -/
theorem gpRot_transitive_spoke {p k : ℕ} (hp : 1 ≤ p)
    {e₁ e₂ : (generalizedPetersenGraph p k).edgeSet}
    (h₁ : e₁ ∈ gpSpokeEdgeSet p k) (h₂ : e₂ ∈ gpSpokeEdgeSet p k) :
    ∃ m : ℕ, ((gpRot p k) ^ m).mapEdgeSet e₁ = e₂ :=
  gpRot_transitive_of_param hp (fun j ↦ .inl j) (fun j ↦ .inr j)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) h₁ h₂

/-- First branch of **Theorem 3.2** (, `main.tex:304-311`): if `σ` is constant on
each of `E₁`, `E₂`, and `E₃`, then every automorphism of `GP(p, k)` preserves edge signs, so
`sg.autSubgroup = ⊤`. -/
theorem aut_signed_gp_prime_eq_top {p k : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hk : 1 ≤ k) (hpk : 2 * k < p)
    (h1 : (k : ZMod p) ^ 2 ≠ 1) (h2 : (k : ZMod p) ^ 2 ≠ -1)
    (sg : (generalizedPetersenGraph p k).SignedOn)
    (hE : signImageCard sg (gpOuterEdgeSet p k) = 1 ∧
      signImageCard sg (gpInnerEdgeSet p k) = 1 ∧
      signImageCard sg (gpSpokeEdgeSet p k) = 1) :
    sg.autSubgroup = ⊤ := by
  have haut : gpDihedralSubgroup p k = ⊤ :=
    gp_prime_aut_eq_dihedralSubgroup hp hp7 hk hpk h1 h2
  rw [eq_top_iff]
  intro φ _
  rw [SignedOn.mem_autSubgroup_iff]
  have hφ_mem : φ ∈ gpDihedralSubgroup p k := haut ▸ Subgroup.mem_top φ
  intro e
  rcases mem_gpOuter_or_inner_or_spoke e with he | he | he
  · exact sign_eq_of_signImageCard_eq_one (gpOuterEdgeSet_nonempty (by omega) k) hE.1
      ((gpDihedralSubgroup_mapEdgeSet_mem_outer p k hφ_mem).mpr he) he
  · exact sign_eq_of_signImageCard_eq_one (gpInnerEdgeSet_nonempty hk hpk) hE.2.1
      ((gpDihedralSubgroup_mapEdgeSet_mem_inner p k hφ_mem).mpr he) he
  · exact sign_eq_of_signImageCard_eq_one (gpSpokeEdgeSet_nonempty p k) hE.2.2
      ((gpDihedralSubgroup_mapEdgeSet_mem_spoke p k hφ_mem).mpr he) he

/-- Subgroup-equality form of `aut_signed_gp_prime_eq_top` matching `Aut(Ψ) = A(p, k)`. -/
theorem aut_signed_gp_prime_eq_dihedralSubgroup {p k : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hk : 1 ≤ k) (hpk : 2 * k < p)
    (h1 : (k : ZMod p) ^ 2 ≠ 1) (h2 : (k : ZMod p) ^ 2 ≠ -1)
    (sg : (generalizedPetersenGraph p k).SignedOn)
    (hE : signImageCard sg (gpOuterEdgeSet p k) = 1 ∧
      signImageCard sg (gpInnerEdgeSet p k) = 1 ∧
      signImageCard sg (gpSpokeEdgeSet p k) = 1) :
    sg.autSubgroup = gpDihedralSubgroup p k := by
  rw [aut_signed_gp_prime_eq_top hp hp7 hk hpk h1 h2 sg hE,
    gp_prime_aut_eq_dihedralSubgroup hp hp7 hk hpk h1 h2]

/-- Permutation-subgroup equality form of `aut_signed_gp_prime_eq_top`. -/
theorem autPermSubgroup_signed_gp_prime_eq {p k : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hk : 1 ≤ k) (hpk : 2 * k < p)
    (h1 : (k : ZMod p) ^ 2 ≠ 1) (h2 : (k : ZMod p) ^ 2 ≠ -1)
    (sg : (generalizedPetersenGraph p k).SignedOn)
    (hE : signImageCard sg (gpOuterEdgeSet p k) = 1 ∧
      signImageCard sg (gpInnerEdgeSet p k) = 1 ∧
      signImageCard sg (gpSpokeEdgeSet p k) = 1) :
    sg.autPermSubgroup = (generalizedPetersenGraph p k).permAutSubgroup := by
  have htop := aut_signed_gp_prime_eq_top hp hp7 hk hpk h1 h2 sg hE
  ext π
  simp [SignedOn.mem_autPermSubgroup_iff, htop]

/-- Order of `Aut(Ψ)` in the constant-sign-per-orbit case of Theorem 3.2: `|Aut(Ψ)| = 2 * p`. -/
theorem card_aut_signed_gp_prime_eq {p k : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hk : 1 ≤ k) (hpk : 2 * k < p)
    (h1 : (k : ZMod p) ^ 2 ≠ 1) (h2 : (k : ZMod p) ^ 2 ≠ -1)
    (sg : (generalizedPetersenGraph p k).SignedOn)
    (hE : signImageCard sg (gpOuterEdgeSet p k) = 1 ∧
      signImageCard sg (gpInnerEdgeSet p k) = 1 ∧
      signImageCard sg (gpSpokeEdgeSet p k) = 1) :
    Nat.card sg.autSubgroup = 2 * p := by
  rw [aut_signed_gp_prime_eq_top hp hp7 hk hpk h1 h2 sg hE]
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv]
  exact card_gpAut_prime hp hp7 hk hpk h1 h2

/-- Second branch of **Theorem 3.2** (, `main.tex:304-311`): if `σ` is not
constant on all three sets `E₁, E₂, E₃`, then `|Aut(Ψ)| ≤ 2`. -/
theorem aut_signed_gp_prime_card_le_two {p k : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hk : 1 ≤ k) (hpk : 2 * k < p)
    (h1 : (k : ZMod p) ^ 2 ≠ 1) (h2 : (k : ZMod p) ^ 2 ≠ -1)
    (sg : (generalizedPetersenGraph p k).SignedOn)
    (hn : ¬ (signImageCard sg (gpOuterEdgeSet p k) = 1 ∧
      signImageCard sg (gpInnerEdgeSet p k) = 1 ∧
      signImageCard sg (gpSpokeEdgeSet p k) = 1)) :
    Nat.card sg.autSubgroup ≤ 2 := by
  classical
  have : NeZero p := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  let eAut : DihedralGroup p ≃*
      (generalizedPetersenGraph p k ≃g generalizedPetersenGraph p k) :=
    gpAutDihedralEquiv hk hpk (not_isSporadicGPAutPair_of_prime hp hp7) h1 h2
  let ι : sg.autSubgroup →* DihedralGroup p :=
    eAut.symm.toMonoidHom.comp sg.autSubgroup.subtype
  have hι_inj : Function.Injective ι :=
    eAut.symm.injective.comp Subtype.coe_injective
  have : Finite sg.autSubgroup := Finite.of_injective ι hι_inj
  by_contra hgt
  have hgt2 : 2 < Nat.card sg.autSubgroup := Nat.lt_of_not_le hgt
  have hex_rot : ∃ φ : sg.autSubgroup, ∃ a : ZMod p, a ≠ 0 ∧ ι φ = .r a := by
    by_contra hno
    push Not at hno
    have hex1 : ∃ φ₁ : sg.autSubgroup, φ₁ ≠ 1 := by
      by_contra hall1
      push Not at hall1
      have hle1 : Nat.card sg.autSubgroup ≤ 1 := by
        calc Nat.card sg.autSubgroup ≤ Nat.card Unit :=
              Nat.card_le_card_of_injective (fun _ ↦ ()) (fun x y _ ↦
                (hall1 x).trans (hall1 y).symm)
          _ = 1 := Nat.card_unique
      omega
    obtain ⟨φ₁, hφ₁⟩ := hex1
    have hex2 : ∃ φ₂ : sg.autSubgroup, φ₂ ≠ 1 ∧ φ₂ ≠ φ₁ := by
      by_contra hall2
      push Not at hall2
      let f : sg.autSubgroup → Bool := fun φ ↦ decide (φ = 1)
      have hf : Function.Injective f := by
        intro x y hxy
        by_cases hx : x = 1 <;> by_cases hy : y = 1
        · exact hx.trans hy.symm
        · simp [f, hx, hy] at hxy
        · simp [f, hx, hy] at hxy
        · exact (hall2 x hx).trans (hall2 y hy).symm
      have hle2 : Nat.card sg.autSubgroup ≤ 2 := by
        calc Nat.card sg.autSubgroup ≤ Nat.card Bool := Nat.card_le_card_of_injective f hf
          _ = 2 := by simp
      omega
    obtain ⟨φ₂, hφ₂_1, hφ₂_ne⟩ := hex2
    have hsr₁ : ∃ a₁ : ZMod p, ι φ₁ = .sr a₁ := by
      rcases hι₁ : ι φ₁ with a | a
      · have ha0 : a = 0 := by
          by_contra ha
          exact hno φ₁ a ha hι₁
        subst ha0
        have heq1 : ι φ₁ = ι 1 := by rw [hι₁, map_one, DihedralGroup.one_def]
        exact absurd (hι_inj heq1) hφ₁
      · exact ⟨a, rfl⟩
    have hsr₂ : ∃ a₂ : ZMod p, ι φ₂ = .sr a₂ := by
      rcases hι₂ : ι φ₂ with a | a
      · have ha0 : a = 0 := by
          by_contra ha
          exact hno φ₂ a ha hι₂
        subst ha0
        have heq1 : ι φ₂ = ι 1 := by rw [hι₂, map_one, DihedralGroup.one_def]
        exact absurd (hι_inj heq1) hφ₂_1
      · exact ⟨a, rfl⟩
    obtain ⟨a₁, ha₁⟩ := hsr₁
    obtain ⟨a₂, ha₂⟩ := hsr₂
    have ha_ne : a₂ - a₁ ≠ 0 := by
      intro hsub
      have haeq : a₁ = a₂ := (sub_eq_zero.mp hsub).symm
      have hφeq : ι φ₁ = ι φ₂ := by rw [ha₁, ha₂, haeq]
      exact hφ₂_ne (hι_inj hφeq).symm
    have hmul : ι (φ₁ * φ₂) = .r (a₂ - a₁) := by
      rw [map_mul, ha₁, ha₂, DihedralGroup.sr_mul_sr]
    exact hno (φ₁ * φ₂) (a₂ - a₁) ha_ne hmul
  obtain ⟨φ, a, ha, hιφ⟩ := hex_rot
  let m : ℕ := (a⁻¹).val
  have hm_eq : (m : ZMod p) = a⁻¹ := ZMod.natCast_zmod_val a⁻¹
  have hpow : ι (φ ^ m) = .r 1 := by
    rw [map_pow, hιφ, DihedralGroup.r_pow, hm_eq, mul_inv_cancel₀ ha]
  have hrot_mem : gpRot p k ∈ sg.autSubgroup := by
    have heq : (φ ^ m).1 = gpRot p k := by
      have h1' : eAut (ι (φ ^ m)) = (φ ^ m).1 := eAut.apply_symm_apply (φ ^ m).1
      rw [← h1', hpow]
      change eAut (.r 1) = gpRot p k
      dsimp [eAut]
      rw [gpAutDihedralEquiv_apply_r, gpRot_def]
    rw [← heq]
    exact (φ ^ m).2
  have hconst_outer : signImageCard sg (gpOuterEdgeSet p k) = 1 := by
    rw [signImageCard_eq_one_iff_subsingleton sg (gpOuterEdgeSet_nonempty (by omega) k)]
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
    obtain ⟨t, rfl⟩ := gpRot_transitive_outer (by omega) he₁ he₂
    exact ((SignedOn.mem_autSubgroup_iff sg ((gpRot p k) ^ t)).mp
      (sg.autSubgroup.pow_mem hrot_mem t) e₁).symm
  have hconst_inner : signImageCard sg (gpInnerEdgeSet p k) = 1 := by
    rw [signImageCard_eq_one_iff_subsingleton sg (gpInnerEdgeSet_nonempty hk hpk)]
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
    obtain ⟨t, rfl⟩ := gpRot_transitive_inner (by omega) he₁ he₂
    exact ((SignedOn.mem_autSubgroup_iff sg ((gpRot p k) ^ t)).mp
      (sg.autSubgroup.pow_mem hrot_mem t) e₁).symm
  have hconst_spoke : signImageCard sg (gpSpokeEdgeSet p k) = 1 := by
    rw [signImageCard_eq_one_iff_subsingleton sg (gpSpokeEdgeSet_nonempty p k)]
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
    obtain ⟨t, rfl⟩ := gpRot_transitive_spoke (by omega) he₁ he₂
    exact ((SignedOn.mem_autSubgroup_iff sg ((gpRot p k) ^ t)).mp
      (sg.autSubgroup.pow_mem hrot_mem t) e₁).symm
  exact hn ⟨hconst_outer, hconst_inner, hconst_spoke⟩

/-- **Theorem 3.2** (, `main.tex:304-311`): for prime `p ≥ 7` with `1 ≤ k`,
`2 * k < p`, and `k ^ 2 ≢ ±1 (mod p)`, if `|σ(E₁)| = |σ(E₂)| = |σ(E₃)| = 1` then
`Aut(Ψ) = A(p, k)`, and otherwise `|Aut(Ψ)| ≤ 2`. -/
theorem theorem_auto_p {p k : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hk : 1 ≤ k) (hpk : 2 * k < p)
    (h1 : (k : ZMod p) ^ 2 ≠ 1) (h2 : (k : ZMod p) ^ 2 ≠ -1)
    (sg : (generalizedPetersenGraph p k).SignedOn) :
    (signImageCard sg (gpOuterEdgeSet p k) = 1 ∧
      signImageCard sg (gpInnerEdgeSet p k) = 1 ∧
      signImageCard sg (gpSpokeEdgeSet p k) = 1 →
        sg.autSubgroup = ⊤) ∧
    (¬ (signImageCard sg (gpOuterEdgeSet p k) = 1 ∧
      signImageCard sg (gpInnerEdgeSet p k) = 1 ∧
      signImageCard sg (gpSpokeEdgeSet p k) = 1) →
        Nat.card sg.autSubgroup ≤ 2) :=
  ⟨aut_signed_gp_prime_eq_top hp hp7 hk hpk h1 h2 sg,
   aut_signed_gp_prime_card_le_two hp hp7 hk hpk h1 h2 sg⟩

end GeneralizedPetersenSignedAut

/-! ### 3. Complete Graph Switching-Class Counts & Orbit Characterization -/

section CompleteGraphOrbitsSection3

/-- The number of signed graphs on `K_n` is `|S(K_n)| = 2 ^ C(n, 2)` (`main.tex:315`). -/
theorem card_signedOn_completeGraph (n : ℕ) :
    Fintype.card (⊤ : SimpleGraph (Fin n)).SignedOn = 2 ^ Nat.choose n 2 := by
  rw [fintypeCard_signedOn, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- For `1 ≤ n`, the number of switching equivalence classes on `K_n` is
`|Ω_s(K_n)| = 2 ^ (C(n, 2) + 1 - n)` (`main.tex:317-318`). -/
theorem card_switchingClass_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (⊤ : SimpleGraph (Fin n)).SwitchingClass = 2 ^ (Nat.choose n 2 + 1 - n) := by
  have : NeZero n := ⟨by omega⟩
  rw [card_switchingClass_of_connected connected_top,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- For `2 ≤ n`, `|Ω_s(K_n)| = 2 ^ ((n - 2) * (n - 1) / 2)` (`main.tex:318`). -/
theorem card_switchingClass_completeGraph_eq {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (⊤ : SimpleGraph (Fin n)).SwitchingClass = 2 ^ ((n - 2) * (n - 1) / 2) := by
  rw [card_switchingClass_completeGraph (by omega), Nat.choose_two_right]
  have hdiv : 2 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn
  have hsub_mul : (n - 2) * (n - 1) = n * (n - 1) - 2 * (n - 1) := Nat.sub_mul n 2 (n - 1)
  have hquot : (n - 2) * (n - 1) / 2 = n * (n - 1) / 2 - (n - 1) := by
    have h1 : (n - 2) * (n - 1) + 2 * (n - 1) = n * (n - 1) := by
      rw [hsub_mul]; exact Nat.sub_add_cancel hdiv
    have h2 : (n - 2) * (n - 1) / 2 + (n - 1) = n * (n - 1) / 2 := by
      calc (n - 2) * (n - 1) / 2 + (n - 1)
          = ((n - 2) * (n - 1) + 2 * (n - 1)) / 2 :=
            (Nat.add_mul_div_left _ _ (by decide : 0 < 2)).symm
        _ = n * (n - 1) / 2 := by rw [h1]
    omega
  rw [show n * (n - 1) / 2 + 1 - n = (n - 2) * (n - 1) / 2 by rw [hquot]; omega]

/-- For `3 ≤ n`, `|Ω_s(K_n)| = 2 ^ (C(n, 2) - n + 1)` matches `main.tex:318` in `ℕ`. -/
theorem card_switchingClass_completeGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (⊤ : SimpleGraph (Fin n)).SwitchingClass = 2 ^ (Nat.choose n 2 - n + 1) := by
  rw [card_switchingClass_completeGraph (by omega)]
  have hmul : 2 * n ≤ n * (n - 1) := by
    calc 2 * n = n * 2 := Nat.mul_comm 2 n
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  have hle : n ≤ Nat.choose n 2 := by
    rw [Nat.choose_two_right]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm]; exact hmul)
  rw [show Nat.choose n 2 + 1 - n = Nat.choose n 2 - n + 1 by omega]

/-- Canonical isomorphism `Equiv.Perm V ≃* ((⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V))`
(`Aut(K_n) ≃ S_n`, `main.tex:319`). -/
def completeGraph_aut_mulEquiv (V : Type*) :
    Equiv.Perm V ≃* ((⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V)) where
  toFun π := SimpleGraph.Iso.completeGraph π
  invFun φ := φ.toEquiv
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Evaluation of `completeGraph_aut_mulEquiv`. -/
@[simp]
theorem completeGraph_aut_mulEquiv_apply {V : Type*} (π : Equiv.Perm V) :
    completeGraph_aut_mulEquiv V π = SimpleGraph.Iso.completeGraph π := by
  rw [completeGraph_aut_mulEquiv]
  rfl

/-- Evaluation of `(completeGraph_aut_mulEquiv V).symm`. -/
@[simp]
theorem completeGraph_aut_mulEquiv_symm_apply {V : Type*}
    (φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V)) :
    (completeGraph_aut_mulEquiv V).symm φ = φ.toEquiv := by
  rw [completeGraph_aut_mulEquiv]
  rfl

/-- Definitional unfolding of `completeGraph_aut_mulEquiv`. -/
theorem completeGraph_aut_mulEquiv_def (V : Type*) :
    ⇑(completeGraph_aut_mulEquiv V) =
      fun π : Equiv.Perm V ↦ SimpleGraph.Iso.completeGraph π := by
  ext π v
  simp

/-- Edge transitivity of `Aut(K_n)` (`main.tex:320-321`): for any two ordered pairs of distinct
vertices `(u₁, v₁)` and `(u₂, v₂)` in `Fin n`, some `φ ∈ Aut(K_n)` maps `u₁ ↦ u₂` and
`v₁ ↦ v₂`. -/
theorem completeGraph_edge_transitive {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    ∃ φ : (⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph (Fin n)),
      φ u₁ = u₂ ∧ φ v₁ = v₂ := by
  let s₁ : Equiv.Perm (Fin n) := Equiv.swap u₁ u₂
  let s₂ : Equiv.Perm (Fin n) := Equiv.swap (s₁ v₁) v₂
  refine ⟨SimpleGraph.Iso.completeGraph (s₂ * s₁), ?_, ?_⟩
  · change s₂ (s₁ u₁) = u₂
    have hs1u : s₁ u₁ = u₂ := Equiv.swap_apply_left u₁ u₂
    have hne : s₁ v₁ ≠ u₂ := by
      intro heq
      rw [← hs1u] at heq
      exact h₁ (s₁.injective heq).symm
    rw [hs1u]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm h₂
  · change s₂ (s₁ v₁) = v₂
    exact Equiv.swap_apply_left (s₁ v₁) v₂

/-- **Lemma 3.3** (, `main.tex:323-332`): the `Aut(K_V)`-orbit of `[K_V, σ]`
in `Ω_s(K_V)` consists precisely of the switching classes `[K_V, σ']` admitting a representative
whose negative subgraph is isomorphic to `(K_V, σ)⁻`. -/
theorem lemma_orbit {V : Type*} (sg : (⊤ : SimpleGraph V).SignedOn) :
    MulAction.orbit ((⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V))
      (⟦sg⟧ : (⊤ : SimpleGraph V).SwitchingClass) =
    {c' | ∃ sg' : (⊤ : SimpleGraph V).SignedOn,
      ⟦sg'⟧ = c' ∧ Nonempty (sg'.negGraph ≃g sg.negGraph)} :=
  orbit_completeGraph_eq sg

/-- Finite complete-graph specialization `K_n` of `lemma_orbit` (,
`main.tex:323-325`). -/
theorem lemma_orbit_fin (n : ℕ) (sg : (⊤ : SimpleGraph (Fin n)).SignedOn) :
    MulAction.orbit ((⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph (Fin n)))
      (⟦sg⟧ : (⊤ : SimpleGraph (Fin n)).SwitchingClass) =
    {c' | ∃ sg' : (⊤ : SimpleGraph (Fin n)).SignedOn,
      ⟦sg'⟧ = c' ∧ Nonempty (sg'.negGraph ≃g sg.negGraph)} :=
  orbit_completeGraph_fin_eq n sg

end CompleteGraphOrbitsSection3

end Papers.arxiv_1909_06819
