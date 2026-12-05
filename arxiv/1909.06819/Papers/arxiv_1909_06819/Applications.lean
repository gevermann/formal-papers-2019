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

public import Papers.arxiv_1909_06819.Auxiliary
public import Papers.arxiv_1909_06819.CompleteGraph
public import Papers.arxiv_1909_06819.GP72Switching
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Automorphism

/-!
# Applications: Classification of Signed `K_5` and Signed `GP(7, 2)`

This module formalizes Section 4 of Y. Bagheri, A. R. Moghaddamfar, and F. Ramezani,
*Concerning Some Properties of Signed Graphs Associated With Specific Graphs*
(`arXiv:1909.06819v1`), on canonical `SimpleGraph.SignedOn`, `SimpleGraph.SwitchingClass`,
`SimpleGraph.switchingIsoCount`, and `SimpleGraph.generalizedPetersenGraph` carriers under
standard Lean axioms:

1. **Classification of signed `K_5`**:
   exact counts `|S(K_5)| = 2^{10}` and `|Ω_s(K_5)| = 2^6`, edge transitivity of `K_5`,
   negative-subgraph characterization of `Aut(K_5)`-orbits,
   `theorem_complete` (`switchingIsoCount (⊤ : SimpleGraph (Fin 5)) = 7`), and the full orbit
   partition summary `k5_orbit_partition_summary` with `μ`-invariants `[0, 1, 2, 3, 2, 3, 4]` and
   orbit sizes `[1, 10, 15, 12, 15, 10, 1]` summing to `64`.
2. **Classification of signed `GP(7, 2)`**:
   exact counts `|S(GP(7, 2))| = 2^{21}` and `|Ω_s(GP(7, 2))| = 2^8`, full automorphism group
   determination `Aut(GP(7, 2)) = gpDihedralSubgroup 7 2 = gp72DihedralSubgroup` of order `14`
   (since `(7, 2)` is non-sporadic and `2^2 ≢ ±1 (mod 7)`), upgrading of dihedral orbits to
   full `Aut(GP(7, 2))`-orbits, `switchingIsoCount_gp72 : switchingIsoCount (GP(7, 2)) = 36`,
   and the full `36`-orbit partition of sizes summing to `256` (noting the literal 30th source
   drawing collapses to `0`-indexed `gp72Reps 14`, Figure 3 subfigure `(15)`, of size `14`).

## Main declarations

* `Papers.arxiv_1909_06819.card_edgeFinset_k5`,
  `Papers.arxiv_1909_06819.card_signedOn_k5`,
  `Papers.arxiv_1909_06819.card_switchingClass_k5_eq`,
  `Papers.arxiv_1909_06819.k5_edge_transitive`,
  `Papers.arxiv_1909_06819.fig2K5_orbit_eq_negGraph_iso`,
  `Papers.arxiv_1909_06819.theorem_complete`,
  `Papers.arxiv_1909_06819.k5_orbit_union_eq_univ`,
  `Papers.arxiv_1909_06819.k5_orbit_partition_summary`.
* `Papers.arxiv_1909_06819.card_signedOn_gp72`,
  `Papers.arxiv_1909_06819.card_switchingClass_gp72_eq`,
  `Papers.arxiv_1909_06819.gp72_not_sporadic`,
  `Papers.arxiv_1909_06819.gp72_sq_ne_one`,
  `Papers.arxiv_1909_06819.gp72_sq_ne_neg_one`,
  `Papers.arxiv_1909_06819.gpDihedralSubgroup_gp72_eq_top`,
  `Papers.arxiv_1909_06819.gp72DihedralSubgroup_eq_top`,
  `Papers.arxiv_1909_06819.card_aut_gp72`,
  `Papers.arxiv_1909_06819.gp72_orbitRel_aut_iff`,
  `Papers.arxiv_1909_06819.gp72_orbit_aut_eq_dihedral`,
  `Papers.arxiv_1909_06819.switchingIsoCount_gp72`,
  `Papers.arxiv_1909_06819.gp72Reps_aut_orbit_ne`,
  `Papers.arxiv_1909_06819.card_aut_orbit_gp72Reps`,
  `Papers.arxiv_1909_06819.list_card_aut_orbit_gp72Reps`,
  `Papers.arxiv_1909_06819.gp72OrbitSizes_sum`,
  `Papers.arxiv_1909_06819.gp72_orbit_union_eq_univ`,
  `Papers.arxiv_1909_06819.card_aut_orbit_gp72Fig3Literal30`,
  `Papers.arxiv_1909_06819.gp72_orbit_partition_summary`.

## Source correspondence

From `main.tex` (`arXiv:1909.06819v1`), Section 4:

* Lines 339-488 (, , Figure 2):
  `card_signedOn_k5`, `card_switchingClass_k5_eq`, `k5_edge_transitive`,
  `fig2K5_orbit_eq_negGraph_iso`, `theorem_complete`, `k5_orbit_union_eq_univ`,
  `k5_orbit_partition_summary`.
* Lines 492-498 (Theorem on `GP(7, 2)` and Figure 3):
  `card_signedOn_gp72`, `card_switchingClass_gp72_eq`, `gp72_not_sporadic`,
  `gp72_sq_ne_one`, `gp72_sq_ne_neg_one`, `gpDihedralSubgroup_gp72_eq_top`,
  `gp72DihedralSubgroup_eq_top`, `card_aut_gp72`, `gp72_orbitRel_aut_iff`,
  `gp72_orbit_aut_eq_dihedral`, `switchingIsoCount_gp72`, `gp72Reps_aut_orbit_ne`,
  `card_aut_orbit_gp72Reps`, `list_card_aut_orbit_gp72Reps`, `gp72OrbitSizes_sum`,
  `gp72_orbit_union_eq_univ`, `card_aut_orbit_gp72Fig3Literal30`,
  `gp72_orbit_partition_summary`.

## Formalization Notes

See `README.md#formalization-notes`. On `GP(7, 2)`, the 30th signed graph in Figure 3 is
captured in corrected form by `0`-indexed `gp72Reps 29` (orbit size `7`), while the literal drawn
graph `gp72Fig3Literal30` has full `Aut(GP(7, 2))`-orbit size `14` and is switching isomorphic
to `0`-indexed `gp72Reps 14` (Figure 3 subfigure `(15)`).
-/

public section

namespace Papers.arxiv_1909_06819

open SimpleGraph

/-! ### 1. Classification of Signed `K_5` -/

section SignedK5

/-- The complete graph `K_5` has `10` edges. -/
theorem card_edgeFinset_k5 : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- There are `2 ^ 10` signed graphs on `K_5`. -/
theorem card_signedOn_k5 :
    Fintype.card (⊤ : SimpleGraph (Fin 5)).SignedOn = 2 ^ 10 := by
  rw [fintypeCard_signedOn, card_edgeFinset_k5]

/-- There are `2 ^ 6` switching equivalence classes of signed graphs on `K_5`. -/
theorem card_switchingClass_k5_eq :
    Nat.card (⊤ : SimpleGraph (Fin 5)).SwitchingClass = 2 ^ 6 := by
  rw [lemma_nds (⊤ : SimpleGraph (Fin 5)) connected_top, card_edgeFinset_k5, Fintype.card_fin]

/-- The complete graph `K_5` is edge-transitive (indeed, its automorphism group acts
`2`-transitively on ordered pairs of distinct vertices). -/
theorem k5_edge_transitive {u₁ v₁ u₂ v₂ : Fin 5}
    (h₁ : (⊤ : SimpleGraph (Fin 5)).Adj u₁ v₁)
    (h₂ : (⊤ : SimpleGraph (Fin 5)).Adj u₂ v₂) :
    ∃ φ : (⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)),
      φ u₁ = u₂ ∧ φ v₁ = v₂ := by
  let s₁ : Equiv.Perm (Fin 5) := Equiv.swap u₁ u₂
  let π : Equiv.Perm (Fin 5) := Equiv.swap (s₁ v₁) v₂ * s₁
  refine ⟨SimpleGraph.Iso.completeGraph π, ?_, ?_⟩
  · have hs1 : s₁ u₁ = u₂ := Equiv.swap_apply_left u₁ u₂
    have hne1 : u₂ ≠ s₁ v₁ := by
      intro heq
      exact h₁ (s₁.injective (hs1.trans heq))
    change Equiv.swap (s₁ v₁) v₂ (s₁ u₁) = u₂
    rw [hs1, Equiv.swap_apply_of_ne_of_ne hne1 ((⊤ : SimpleGraph (Fin 5)).ne_of_adj h₂)]
  · change Equiv.swap (s₁ v₁) v₂ (s₁ v₁) = v₂
    exact Equiv.swap_apply_left (s₁ v₁) v₂

/-- Characterization of the `Aut(K_5)`-orbit of each canonical representative `⟦fig2K5 i⟧` via
negative-subgraph isomorphism. -/
theorem fig2K5_orbit_eq_negGraph_iso (i : Fin 7) :
    MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
      (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) =
    {c' | ∃ sg' : (⊤ : SimpleGraph (Fin 5)).SignedOn,
      ⟦sg'⟧ = c' ∧ Nonempty (sg'.negGraph ≃g (fig2K5 i).negGraph)} :=
  orbit_completeGraph_fin_eq 5 (fig2K5 i)

/-- There are exactly `7` switching isomorphism classes of signed graphs on `K_5`. -/
theorem theorem_complete :
    switchingIsoCount (⊤ : SimpleGraph (Fin 5)) = 7 :=
  switchingIsoCount_k5

private lemma orbit_disjoint_of_ne {G α : Type*} [Group G] [MulAction G α] {x y : α}
    (hne : MulAction.orbit G x ≠ MulAction.orbit G y) :
    Disjoint (MulAction.orbit G x) (MulAction.orbit G y) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  exact hne ((MulAction.orbit_eq_iff.mpr hzx).symm.trans (MulAction.orbit_eq_iff.mpr hzy))

/-- The `Aut(K_5)`-orbits of the seven representatives `fig2K5 i` cover all switching classes
on `K_5`. -/
theorem k5_orbit_union_eq_univ :
    (⋃ i : Fin 7,
      MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
        (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass)) = Set.univ := by
  classical
  let G := (⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5))
  let C := (⊤ : SimpleGraph (Fin 5)).SwitchingClass
  let S : Fin 7 → Finset C := fun i ↦ (MulAction.orbit G (⟦fig2K5 i⟧ : C)).toFinset
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 7)) S := by
    intro i _ j _ hij
    exact Set.disjoint_toFinset.mpr (orbit_disjoint_of_ne (fig2K5_orbit_ne hij))
  have hcard_union : (Finset.univ.biUnion S).card = 64 := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ i : Fin 7, (S i).card = ![1, 10, 15, 12, 15, 10, 1] i := fun i ↦ by
      dsimp only [S, G, C]
      rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Nat.card_coe_set_eq]
      exact card_orbit_fig2K5 i
    simp_rw [hterm]
    decide
  have hcard_C : Fintype.card C = 64 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_switchingClass_k5
  have huniv : Finset.univ.biUnion S = (Finset.univ : Finset C) :=
    Finset.eq_univ_of_card _ (hcard_union.trans hcard_C.symm)
  ext c
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hc : c ∈ Finset.univ.biUnion S := by
    rw [huniv]
    exact Finset.mem_univ c
  rcases Finset.mem_biUnion.mp hc with ⟨i, _, hci⟩
  exact ⟨i, Set.mem_toFinset.mp hci⟩

/-- Orbit partition summary for signed `K_5`: the `7` representatives `fig2K5 i` lie in
pairwise distinct `Aut(K_5)`-orbits with `minNegEdges` invariants `[0, 1, 2, 3, 2, 3, 4]` and
orbit sizes `[1, 10, 15, 12, 15, 10, 1]` summing to `64`, covering all switching classes. -/
theorem k5_orbit_partition_summary :
    (∀ {i j : Fin 7}, i ≠ j →
      MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
        (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) ≠
      MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
        (⟦fig2K5 j⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass)) ∧
    (List.ofFn (fun i : Fin 7 ↦
      minNegEdges (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass)) =
      [0, 1, 2, 3, 2, 3, 4]) ∧
    (List.ofFn (fun i : Fin 7 ↦
      Nat.card (MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
        (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass))) =
      [1, 10, 15, 12, 15, 10, 1]) ∧
    ((List.ofFn (fun i : Fin 7 ↦
      Nat.card (MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
        (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass)))).sum = 64) ∧
    (∀ c : (⊤ : SimpleGraph (Fin 5)).SwitchingClass, ∃ i : Fin 7,
      c ∈ MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
        (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass)) := by
  refine ⟨fun hij ↦ fig2K5_orbit_ne hij, ?_, ?_, ?_, fun c ↦ ?_⟩
  · simp only [minNegEdges_fig2K5]
    decide
  · simp only [card_orbit_fig2K5]
    decide
  · simp only [card_orbit_fig2K5]
    decide
  · have hc : c ∈ (⋃ i : Fin 7,
        MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
          (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass)) := by
      rw [k5_orbit_union_eq_univ]
      exact Set.mem_univ c
    exact Set.mem_iUnion.mp hc

end SignedK5

/-! ### 2. Classification of Signed `GP(7, 2)` -/

section SignedGP72

/-- There are `2 ^ 21` signed graphs on `GP(7, 2)`. -/
theorem card_signedOn_gp72 :
    Fintype.card (generalizedPetersenGraph 7 2).SignedOn = 2 ^ 21 := by
  rw [fintypeCard_signedOn, card_edgeFinset_gp72]

/-- There are `2 ^ 8` switching equivalence classes of signed graphs on `GP(7, 2)`. -/
theorem card_switchingClass_gp72_eq :
    Nat.card (generalizedPetersenGraph 7 2).SwitchingClass = 2 ^ 8 := by
  rw [card_switchingClass_gp72]
  decide

/-- `(7, 2)` is not one of the seven sporadic generalized Petersen automorphism parameter
pairs. -/
theorem gp72_not_sporadic : ¬ IsSporadicGPAutPair 7 2 := by
  rw [isSporadicGPAutPair_iff]
  decide

/-- `2 ^ 2 ≢ 1 (mod 7)`. -/
theorem gp72_sq_ne_one : ((2 : ℕ) : ZMod 7) ^ 2 ≠ 1 := by
  decide

/-- `2 ^ 2 ≢ -1 (mod 7)`. -/
theorem gp72_sq_ne_neg_one : ((2 : ℕ) : ZMod 7) ^ 2 ≠ -1 := by
  decide

/-- The full automorphism group `Aut(GP(7, 2))` equals the canonical dihedral subgroup
`gpDihedralSubgroup 7 2`. -/
theorem gpDihedralSubgroup_gp72_eq_top : gpDihedralSubgroup 7 2 = ⊤ :=
  gp_aut_eq_dihedralSubgroup_of_sq_ne (by decide) (by decide) gp72_not_sporadic
    gp72_sq_ne_one gp72_sq_ne_neg_one

/-- The subgroup `gp72DihedralSubgroup` generated by `gpShift 7 2 1` and `gpReflect 7 2` equals
the full automorphism group `⊤` of `GP(7, 2)`. -/
theorem gp72DihedralSubgroup_eq_top : gp72DihedralSubgroup = ⊤ := by
  rw [gp72DihedralSubgroup_def, ← gpRot_def 7 2, ← gpDihedralSubgroup_def]
  exact gpDihedralSubgroup_gp72_eq_top

/-- The full automorphism group `Aut(GP(7, 2))` has order `14`. -/
theorem card_aut_gp72 :
    Nat.card (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2) = 14 :=
  card_gpAut_of_sq_ne (by decide) (by decide) gp72_not_sporadic gp72_sq_ne_one
    gp72_sq_ne_neg_one

/-- Two switching classes on `GP(7, 2)` lie in the same `Aut(GP(7, 2))`-orbit if and only if
they lie in the same `gp72DihedralSubgroup`-orbit. -/
theorem gp72_orbitRel_aut_iff
    (c₁ c₂ : (generalizedPetersenGraph 7 2).SwitchingClass) :
    MulAction.orbitRel (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
      (generalizedPetersenGraph 7 2).SwitchingClass c₁ c₂ ↔
    MulAction.orbitRel gp72DihedralSubgroup
      (generalizedPetersenGraph 7 2).SwitchingClass c₁ c₂ := by
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, gp72DihedralSubgroup_eq_top ▸ Subgroup.mem_top g⟩, hg⟩
  · rintro ⟨⟨g, _⟩, hg⟩
    exact ⟨g, hg⟩

/-- The `Aut(GP(7, 2))`-orbit of any switching class on `GP(7, 2)` coincides with its
`gp72DihedralSubgroup`-orbit. -/
theorem gp72_orbit_aut_eq_dihedral
    (c : (generalizedPetersenGraph 7 2).SwitchingClass) :
    MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2) c =
      MulAction.orbit gp72DihedralSubgroup c := by
  ext c'
  simp only [← MulAction.orbitRel_apply]
  exact gp72_orbitRel_aut_iff c' c

/-- There are exactly `36` switching isomorphism classes of signed graphs on `GP(7, 2)`. -/
theorem switchingIsoCount_gp72 :
    switchingIsoCount (generalizedPetersenGraph 7 2) = 36 := by
  rw [switchingIsoCount_eq_card_orbits]
  let e : Quotient (MulAction.orbitRel
        (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (generalizedPetersenGraph 7 2).SwitchingClass) ≃
      Quotient (MulAction.orbitRel gp72DihedralSubgroup
        (generalizedPetersenGraph 7 2).SwitchingClass) :=
    { toFun := Quotient.lift (Quotient.mk _) fun c₁ c₂ h ↦
        Quotient.sound ((gp72_orbitRel_aut_iff c₁ c₂).mp h)
      invFun := Quotient.lift (Quotient.mk _) fun c₁ c₂ h ↦
        Quotient.sound ((gp72_orbitRel_aut_iff c₁ c₂).mpr h)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  rw [Nat.card_congr (e.trans gp72DihedralQuotientEquivFin36),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The `36` canonical signed `GP(7, 2)` representatives `gp72Reps i` lie in pairwise distinct
`Aut(GP(7, 2))`-orbits. -/
theorem gp72Reps_aut_orbit_ne {i j : Fin 36} (hij : i ≠ j) :
    MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
      (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) ≠
    MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
      (⟦gp72Reps j⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) := by
  intro heq
  have hmem : (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) ∈
      MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (⟦gp72Reps j⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) := by
    rw [← heq]
    exact MulAction.mem_orbit_self _
  rw [gp72_orbit_aut_eq_dihedral, ← MulAction.orbitRel_apply, gp72_orbitRel_iff,
    gp72EquivFin256_rep, gp72EquivFin256_rep, gp72OrbitId_rep, gp72OrbitId_rep] at hmem
  exact hij hmem

/-- The full `Aut(GP(7, 2))`-orbit of `⟦gp72Reps i⟧` has size `gp72OrbitSizes i`. -/
theorem card_aut_orbit_gp72Reps (i : Fin 36) :
    Nat.card (MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
      (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass)) = gp72OrbitSizes i := by
  rw [gp72_orbit_aut_eq_dihedral]
  exact card_orbit_gp72Reps i

/-- Exact list of the `36` full `Aut(GP(7, 2))`-orbit sizes on `Ω_s(GP(7, 2))`. -/
theorem list_card_aut_orbit_gp72Reps :
    List.ofFn (fun i : Fin 36 ↦
      Nat.card (MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass))) =
      [1, 7, 7, 7, 7, 7, 7, 7, 7, 14, 7, 7, 7, 7, 14, 7, 14, 7,
       7, 7, 7, 1, 7, 7, 7, 7, 7, 7, 1, 7, 7, 7, 7, 14, 1, 7] := by
  simp only [card_aut_orbit_gp72Reps]
  decide

/-- The `36` orbit sizes `gp72OrbitSizes` sum to `256`. -/
theorem gp72OrbitSizes_sum : (List.ofFn gp72OrbitSizes).sum = 256 := by
  decide

/-- The full `Aut(GP(7, 2))`-orbits of the `36` representatives `gp72Reps i` cover all switching
classes on `GP(7, 2)`. -/
theorem gp72_orbit_union_eq_univ :
    (⋃ i : Fin 36,
      MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass)) = Set.univ := by
  ext c
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let i := gp72OrbitId (gp72EquivFin256 c)
  refine ⟨i, ?_⟩
  rw [gp72_orbit_aut_eq_dihedral, ← MulAction.orbitRel_apply, gp72_orbitRel_iff,
    gp72EquivFin256_rep, gp72OrbitId_rep]

/-- The literal 30th source drawing `gp72Fig3Literal30` has full `Aut(GP(7, 2))`-orbit size
`14` (and is switching isomorphic to `0`-indexed `gp72Reps 14`, Figure 3 subfigure `(15)`). -/
theorem card_aut_orbit_gp72Fig3Literal30 :
    Nat.card (MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
      (⟦gp72Fig3Literal30⟧ : (generalizedPetersenGraph 7 2).SwitchingClass)) = 14 := by
  rw [gp72_orbit_aut_eq_dihedral]
  exact card_orbit_gp72Fig3Literal30

/-- Orbit partition summary for signed `GP(7, 2)`: the `36` representatives `gp72Reps i` lie
in pairwise distinct `Aut(GP(7, 2))`-orbits whose cardinalities match the `36`-orbit size list,
sum to `256`, and cover all switching classes on `GP(7, 2)`. -/
theorem gp72_orbit_partition_summary :
    (∀ {i j : Fin 36}, i ≠ j →
      MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) ≠
      MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (⟦gp72Reps j⟧ : (generalizedPetersenGraph 7 2).SwitchingClass)) ∧
    (List.ofFn (fun i : Fin 36 ↦
      Nat.card (MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass))) =
      [1, 7, 7, 7, 7, 7, 7, 7, 7, 14, 7, 7, 7, 7, 14, 7, 14, 7,
       7, 7, 7, 1, 7, 7, 7, 7, 7, 7, 1, 7, 7, 7, 7, 14, 1, 7]) ∧
    ((List.ofFn (fun i : Fin 36 ↦
      Nat.card (MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass)))).sum = 256) ∧
    (∀ c : (generalizedPetersenGraph 7 2).SwitchingClass, ∃ i : Fin 36,
      c ∈ MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass)) := by
  refine ⟨fun hij ↦ gp72Reps_aut_orbit_ne hij, list_card_aut_orbit_gp72Reps, ?_, fun c ↦ ?_⟩
  · rw [list_card_aut_orbit_gp72Reps]
    decide
  · have hc : c ∈ (⋃ i : Fin 36,
        MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
          (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass)) := by
      rw [gp72_orbit_union_eq_univ]
      exact Set.mem_univ c
    exact Set.mem_iUnion.mp hc

end SignedGP72

end Papers.arxiv_1909_06819
