module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Glass, Joshua Wagner, "Arithmetical
   Structures on Paths With a Doubled Edge", arXiv:1903.01398 (v1),
   https://arxiv.org/abs/1903.01398.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.ArithmeticalStructure
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.EdgeEnds

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multigraph Arithmetical Structures and Doubled-Edge Paths

Formalization of Section 1 of Darren Glass and Joshua Wagner, "Arithmetical Structures on Paths
With a Doubled Edge" (`wagner-glass-2-20-19.tex`,
`arXiv:1903.01398v1`, lines 90–194).

## Main declarations

- **Multigraph arithmetical structures & Laplacian** (bridging `Graph.adjMatrixInt`,
  `Matrix.genLaplacian`, and `Matrix.IsArithmeticalStructure`): `adjMult`,
  `adjMult_eq_adjMatrixInt`, `neighborLabelSum`, `IsArithStruct`, `ArithStruct`,
  `pos_of_gcd_eq_one_of_connected`, `isArithStruct_iff_of_connected`, `dVector`,
  `lorenziniLaplacian_eq_genLaplacian`, `isArithStruct_iff_matrix_isArithmeticalStructure`,
  `isArithStruct_iff_lorenzini`, `lorenziniLaplacian_dVector_mulVec`, `dVector_unique`.
- **Doubled-edge path $\mathcal{P}_{m,n}$ and Figure 1 verification**: `DoubledPathVertex`,
  `DoubledPathEdge`, `doubledPathIsLink`, `doubledPathGraph`, looplessness, connectivity,
  `adjMult` formulas, `fig1_P32_checks`, `fig1_P15_checks`.
- **Arm pairs, smoothness, Figure 2 examples & Section 1 conjecture**: `armNeighborSum`,
  `IsArithCP`, `ArithCP`, `arithStructDoubledPathEquiv`, `IsSmoothCP`, `SArithCP`,
  `isSmoothCP_iff_dVector_gt_one`, `arithCount`, `smoothArithCount`, `SmoothArithGrowthConjecture`,
  `fig2SmoothCP32`, `fig2NonSmoothCP15`, `arithStruct_doubledPath_joint_witness`.

## Source correspondence

- Section 1 (`wagner-glass-2-20-19.tex`, lines 90–194):
  - Definition 1.1 & Lorenzini's Laplacian (`lines 94–98`): `IsArithStruct`, `ArithStruct`,
    `pos_of_gcd_eq_one_of_connected`, `isArithStruct_iff_of_connected`, `dVector`,
    `lorenziniLaplacian_eq_genLaplacian`, `isArithStruct_iff_matrix_isArithmeticalStructure`,
    `isArithStruct_iff_lorenzini`, `lorenziniLaplacian_dVector_mulVec`, `dVector_unique`.
  - Definition 1.2 & Figure 1 (`lines 102–141`): `DoubledPathVertex`,
    `DoubledPathEdge`, `doubledPathIsLink`, `doubledPathGraph`, `ArithCP`,
    `arithStructDoubledPathEquiv`, `fig1_P32_checks`, `fig1_P15_checks`.
  - Figure 2 (`lines 145–179`), Definition 1.3 (`lines 181–187`),
    and Section 1 Conjecture (`lines 191–193`): `fig2SmoothCP32`, `fig2NonSmoothCP15`,
    `arithStruct_doubledPath_joint_witness`, `IsSmoothCP`, `SArithCP`,
    `isSmoothCP_iff_dVector_gt_one`, `arithCount`, `smoothArithCount`,
    `SmoothArithGrowthConjecture`.
-/

public section

open scoped Graph Matrix

namespace Papers.arxiv_1903_01398

/-! ### General multigraph arithmetical structures and Lorenzini's Laplacian -/

section GeneralGraph

variable {V E : Type*} (G : Graph V E)

/-- Number of actual edges in `G` linking vertices `v` and `u`. -/
noncomputable def adjMult [Fintype E(G)] (v u : V) : ℕ := by
  classical exact (Finset.univ.filter fun e : E(G) ↦ G.IsLink e.1 v u).card
theorem adjMult_def [Fintype E(G)] (v u : V) [DecidablePred fun e : E(G) ↦ G.IsLink e.1 v u] :
    adjMult G v u = (Finset.univ.filter fun e : E(G) ↦ G.IsLink e.1 v u).card := by
  classical simp only [adjMult]; congr 1; ext e; simp

theorem adjMult_eq_natCard [Fintype E(G)] (v u : V) :
    adjMult G v u = Nat.card {e : E(G) // G.IsLink e.1 v u} := by
  classical rw [adjMult_def, ← Fintype.card_subtype, Nat.card_eq_fintype_card]

/-- On a loopless multigraph, `(adjMult G v.1 u.1 : ℤ)` coincides with the canonical multigraph
integer adjacency matrix entry `G.adjMatrixInt v u` from `PaperLib`. -/
theorem adjMult_eq_adjMatrixInt [Fintype E(G)] [G.Loopless] (v u : V(G)) :
    (adjMult G v.1 u.1 : ℤ) = G.adjMatrixInt v u := by
  classical
  by_cases hvu : v = u
  · subst hvu
    rw [Graph.adjMatrixInt_apply_self, Nat.cast_eq_zero, adjMult_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    exact fun e _ ↦ G.not_isLoopAt e.1 v.1
  · rw [Graph.adjMatrixInt_apply_of_ne G hvu, adjMult_def]
    let S : Set E := {e ∈ E(G) | G.IsLink e v.1 u.1}
    have hSfin : S.Finite := (Set.toFinite E(G)).subset fun _ h ↦ h.1
    rw [Set.ncard_eq_toFinset_card S hSfin]
    congr 1
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ hSfin.mem_toFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ?_)
    have hmem := hSfin.mem_toFinset.mp he
    exact ⟨⟨e, hmem.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩, rfl⟩

/-- Adjacency multiplicity is symmetric in the two vertices. -/
theorem adjMult_symm [Fintype E(G)] (v u : V) : adjMult G v u = adjMult G u v := by
  classical rw [adjMult_def, adjMult_def]; congr 1; ext e; simp [Graph.isLink_comm]

/-- A loopless multigraph has zero self-adjacency multiplicity at every vertex. -/
@[simp] theorem adjMult_self_eq_zero [Fintype E(G)] [G.Loopless] (v : V) : adjMult G v v = 0 := by
  classical rw [adjMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun e _ ↦ G.not_isLoopAt e.1 v

theorem adjMult_pos_iff_adj [Fintype E(G)] (v u : V) : 0 < adjMult G v u ↔ G.Adj v u := by
  classical
  rw [adjMult_def, Finset.card_pos]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e.1, (Finset.mem_filter.mp he).2⟩,
    fun ⟨e, he⟩ ↦ ⟨⟨e, he.edge_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩⟩

/-- Multiplicity-weighted sum of neighbor labels at an actual vertex `v`. -/
noncomputable def neighborLabelSum [Fintype V(G)] [Fintype E(G)] (r : V(G) → ℕ) (v : V(G)) : ℕ :=
  ∑ u : V(G), adjMult G v.1 u.1 * r u
theorem neighborLabelSum_def [Fintype V(G)] [Fintype E(G)] (r : V(G) → ℕ) (v : V(G)) :
    neighborLabelSum G r v = ∑ u : V(G), adjMult G v.1 u.1 * r u := by rfl

/-- Predicate asserting that `r : V(G) → ℕ` is an arithmetical structure on `G`: all labels are
positive, their global greatest common divisor is `1`, and each label divides its
multiplicity-weighted neighbor sum. -/
noncomputable def IsArithStruct [Fintype V(G)] [Fintype E(G)] (r : V(G) → ℕ) : Prop :=
  (∀ v : V(G), 0 < r v) ∧ Finset.univ.gcd r = 1 ∧ ∀ v : V(G), r v ∣ neighborLabelSum G r v
theorem isArithStruct_def [Fintype V(G)] [Fintype E(G)] (r : V(G) → ℕ) :
    IsArithStruct G r ↔ (∀ v : V(G), 0 < r v) ∧ Finset.univ.gcd r = 1 ∧
      ∀ v : V(G), r v ∣ neighborLabelSum G r v := by rfl
theorem isArithStruct_iff [Fintype V(G)] [Fintype E(G)] (r : V(G) → ℕ) :
    IsArithStruct G r ↔ (∀ v : V(G), 0 < r v) ∧ Finset.univ.gcd r = 1 ∧
      ∀ v : V(G), r v ∣ neighborLabelSum G r v := isArithStruct_def G r

private lemma zero_of_adj_of_zero {G : Graph V E} [Fintype V(G)] [Fintype E(G)]
    {r : V(G) → ℕ} (hdvd : ∀ v : V(G), r v ∣ neighborLabelSum G r v)
    {v u : V(G)} (hv : r v = 0) (hadj : G.Adj v.1 u.1) : r u = 0 := by
  have hsum : neighborLabelSum G r v = 0 := zero_dvd_iff.mp (hv ▸ hdvd v)
  rw [neighborLabelSum_def, Finset.sum_eq_zero_iff] at hsum
  have hpos : 0 < adjMult G v.1 u.1 := (adjMult_pos_iff_adj G v.1 u.1).mpr hadj
  exact (Nat.mul_eq_zero.mp (hsum u (Finset.mem_univ u))).resolve_left hpos.ne'

private lemma zero_of_walk_of_zero {G : Graph V E} [Fintype V(G)] [Fintype E(G)]
    {r : V(G) → ℕ} (hdvd : ∀ v : V(G), r v ∣ neighborLabelSum G r v)
    {x y : V} (p : G.Walk x y) (hx : x ∈ V(G)) (hy : y ∈ V(G))
    (hrx : r ⟨x, hx⟩ = 0) : r ⟨y, hy⟩ = 0 := by
  induction p with
  | nil => exact hrx
  | @cons x z y e hlink p ih =>
    exact ih hlink.right_mem hy (zero_of_adj_of_zero hdvd hrx ⟨e, hlink⟩)

/-- On a connected multigraph, coprimality of labels and neighbor-sum divisibility automatically
force every vertex label to be positive. -/
theorem pos_of_gcd_eq_one_of_connected {G : Graph V E} [Fintype V(G)] [Fintype E(G)]
    (hG : G.Connected) {r : V(G) → ℕ} (hgcd : Finset.univ.gcd r = 1)
    (hdvd : ∀ v : V(G), r v ∣ neighborLabelSum G r v) : ∀ v : V(G), 0 < r v := by
  intro v; by_contra hnot
  have hv0 : r v = 0 := Nat.eq_zero_of_not_pos hnot
  have hall0 : ∀ w : V(G), r w = 0 := fun w ↦
    (hG.reachable v.2 w.2).elim fun p ↦ zero_of_walk_of_zero hdvd p v.2 w.2 hv0
  have hgcd0 : Finset.univ.gcd r = 0 := Finset.gcd_eq_zero_iff.mpr fun w _ ↦ hall0 w
  omega

/-- On a connected finite multigraph, an assignment of nonnegative vertex labels `r : V(G) → ℕ`
with global `gcd` equal to `1` and each label dividing its multiplicity-weighted neighbor sum is
automatically strictly positive and hence an arithmetical structure (matching Definition 1.1). -/
theorem isArithStruct_iff_of_connected {G : Graph V E} [Fintype V(G)] [Fintype E(G)]
    (hG : G.Connected) (r : V(G) → ℕ) :
    IsArithStruct G r ↔
      Finset.univ.gcd r = 1 ∧ ∀ v : V(G), r v ∣ neighborLabelSum G r v :=
  ⟨fun h ↦ h.2, fun ⟨hgcd, hdvd⟩ ↦ ⟨pos_of_gcd_eq_one_of_connected hG hgcd hdvd, hgcd, hdvd⟩⟩

/-- The type of arithmetical structures on a finite multigraph `G`. -/
abbrev ArithStruct [Fintype V(G)] [Fintype E(G)] := {r : V(G) → ℕ // IsArithStruct G r}
theorem arithStruct_def [Fintype V(G)] [Fintype E(G)] :
    ArithStruct G = {r : V(G) → ℕ // IsArithStruct G r} := by rfl
@[ext] theorem ArithStruct.ext [Fintype V(G)] [Fintype E(G)] {s₁ s₂ : ArithStruct G}
    (h : ∀ v, s₁.1 v = s₂.1 v) : s₁ = s₂ := Subtype.ext (funext h)

/-- Canonical generalized Laplacian `Matrix.genLaplacian G.adjMatrixInt (fun v ↦ (d v : ℤ))` of
`G` evaluated on integer weights `d : V(G) → ℕ`. -/
noncomputable abbrev lorenziniLaplacian [DecidableEq V(G)] (d : V(G) → ℕ) :
    Matrix V(G) V(G) ℤ :=
  Matrix.genLaplacian G.adjMatrixInt (fun v ↦ (d v : ℤ))

theorem lorenziniLaplacian_eq_genLaplacian [DecidableEq V(G)] (d : V(G) → ℕ) :
    lorenziniLaplacian G d = Matrix.genLaplacian G.adjMatrixInt (fun v ↦ (d v : ℤ)) := rfl

theorem lorenziniLaplacian_apply_self [DecidableEq V(G)] (d : V(G) → ℕ) (v : V(G)) :
    lorenziniLaplacian G d v v = (d v : ℤ) :=
  Matrix.genLaplacian_apply_self G.adjMatrixInt_apply_self (fun u ↦ (d u : ℤ)) v

theorem lorenziniLaplacian_apply_ne [DecidableEq V(G)] (d : V(G) → ℕ) {v u : V(G)}
    (hvu : v ≠ u) : lorenziniLaplacian G d v u = -G.adjMatrixInt v u :=
  Matrix.genLaplacian_apply_of_ne G.adjMatrixInt (fun w ↦ (d w : ℤ)) hvu

/-- Coordinatewise equivalence of `lorenziniLaplacian G d *ᵥ r = 0` with
`∀ v, d v * r v = neighborLabelSum G r v` on a loopless finite multigraph. -/
theorem lorenziniLaplacian_mulVec_eq_zero_iff [DecidableEq V(G)] [Fintype V(G)] [Fintype E(G)]
    [G.Loopless] (d r : V(G) → ℕ) :
    lorenziniLaplacian G d *ᵥ (fun v ↦ (r v : ℤ)) = 0 ↔
      ∀ v : V(G), d v * r v = neighborLabelSum G r v := by
  rw [funext_iff]; refine forall_congr' fun v ↦ ?_
  have hsum : (∑ u : V(G), G.adjMatrixInt v u * (r u : ℤ)) = (neighborLabelSum G r v : ℤ) := by
    rw [neighborLabelSum_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Nat.cast_mul, adjMult_eq_adjMatrixInt]
  have hmul : (lorenziniLaplacian G d *ᵥ (fun u ↦ (r u : ℤ))) v =
      (d v : ℤ) * (r v : ℤ) - (neighborLabelSum G r v : ℤ) := by
    rw [lorenziniLaplacian_eq_genLaplacian G d, Matrix.genLaplacian_def, Matrix.sub_mulVec,
      Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.mulVec_apply_eq_sum, hsum]
  rw [hmul, Pi.zero_apply, sub_eq_zero]; exact_mod_cast Iff.rfl

/-- Associated `d`-vector of an arithmetical structure, dividing into the neighbor label sum. -/
noncomputable def dVector {G : Graph V E} [Fintype V(G)] [Fintype E(G)]
    (s : ArithStruct G) (v : V(G)) : ℕ := neighborLabelSum G s.1 v / s.1 v
theorem dVector_def {G : Graph V E} [Fintype V(G)] [Fintype E(G)]
    (s : ArithStruct G) (v : V(G)) : dVector s v = neighborLabelSum G s.1 v / s.1 v := by rfl

theorem dVector_mul_eq {G : Graph V E} [Fintype V(G)] [Fintype E(G)]
    (s : ArithStruct G) (v : V(G)) : dVector s v * s.1 v = neighborLabelSum G s.1 v := by
  rw [dVector_def, mul_comm]; exact Nat.mul_div_cancel' (s.2.2.2 v)

private lemma exists_adj_of_connected_two_le_card {G : Graph V E} [Fintype V(G)]
    (hG : G.Connected) (hCard : 2 ≤ Fintype.card V(G)) (v : V(G)) : ∃ u : V, G.Adj v.1 u := by
  have hnt : Nontrivial V(G) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hwv⟩ := exists_ne v
  exact (hG.reachable v.2 w.2).elim fun p ↦ by
    have aux : ∀ {x y : V}, x ≠ y → G.Walk x y → ∃ u : V, G.Adj x u
      | _, _, hne, .nil => absurd rfl hne
      | _, _, _, .cons e hlink _ => ⟨_, ⟨e, hlink⟩⟩
    exact aux (fun h ↦ hwv (Subtype.ext h.symm)) p

/-- Positivity of every entry of `dVector s` when `G` is connected and has at least two vertices.
-/
theorem dVector_pos_of_connected {G : Graph V E} [Fintype V(G)] [Fintype E(G)]
    (hG : G.Connected) (hCard : 2 ≤ Fintype.card V(G)) (s : ArithStruct G) (v : V(G)) :
    0 < dVector s v := by
  obtain ⟨u, hadj_uv⟩ := exists_adj_of_connected_two_le_card hG hCard v
  have hadj : 0 < adjMult G v.1 u := (adjMult_pos_iff_adj G v.1 u).mpr hadj_uv
  have hmul : dVector s v * s.1 v = neighborLabelSum G s.1 v := dVector_mul_eq s v
  have hterm : adjMult G v.1 u * s.1 ⟨u, hadj_uv.right_mem⟩ ≤ neighborLabelSum G s.1 v := by
    rw [neighborLabelSum_def]
    exact Finset.single_le_sum (fun x _ ↦ Nat.zero_le (adjMult G v.1 x.1 * s.1 x))
      (Finset.mem_univ (⟨u, hadj_uv.right_mem⟩ : V(G)))
  have hp : 0 < adjMult G v.1 u * s.1 ⟨u, hadj_uv.right_mem⟩ := Nat.mul_pos hadj (s.2.1 _)
  by_contra h0
  have hd0 : dVector s v = 0 := Nat.eq_zero_of_not_pos h0
  rw [hd0, zero_mul] at hmul; omega

/-- Bridge from `ArithStruct G` to `Matrix.IsArithmeticalStructure G.adjMatrixInt`: on any
connected loopless finite multigraph with `2 ≤ |V(G)|`, `(dVector s, s.1)` satisfies
`Matrix.IsArithmeticalStructure G.adjMatrixInt`. -/
theorem isArithStruct_to_matrix [DecidableEq V(G)] [Fintype V(G)] [Fintype E(G)] [G.Loopless]
    (hG : G.Connected) (hCard : 2 ≤ Fintype.card V(G)) (s : ArithStruct G) :
    Matrix.IsArithmeticalStructure G.adjMatrixInt
      (fun v ↦ (dVector s v : ℤ)) (fun v ↦ (s.1 v : ℤ)) := by
  rw [Matrix.isArithmeticalStructure_iff]
  refine ⟨fun v ↦ Int.natCast_pos.mpr (dVector_pos_of_connected hG hCard s v),
    fun v ↦ Int.natCast_pos.mpr (s.2.1 v), ?_, ?_⟩
  · simpa [Int.natAbs_natCast] using s.2.2.1
  · exact (lorenziniLaplacian_mulVec_eq_zero_iff G (dVector s) s.1).mpr (dVector_mul_eq s)

/-- Equivalence between `IsArithStruct G r` and `Matrix.IsArithmeticalStructure G.adjMatrixInt`
on any connected loopless finite multigraph with `2 ≤ |V(G)|`. -/
theorem isArithStruct_iff_matrix_isArithmeticalStructure [DecidableEq V(G)] [Fintype V(G)]
    [Fintype E(G)] [G.Loopless] (hG : G.Connected) (hCard : 2 ≤ Fintype.card V(G))
    (r : V(G) → ℕ) :
    IsArithStruct G r ↔
      ∃ d : V(G) → ℕ, (∀ v, 0 < d v) ∧
        Matrix.IsArithmeticalStructure G.adjMatrixInt (fun v ↦ (d v : ℤ)) (fun v ↦ (r v : ℤ)) := by
  constructor
  · intro hr
    exact ⟨dVector ⟨r, hr⟩, fun v ↦ dVector_pos_of_connected hG hCard ⟨r, hr⟩ v,
      isArithStruct_to_matrix G hG hCard ⟨r, hr⟩⟩
  · rintro ⟨d, _, hmat⟩
    rw [Matrix.isArithmeticalStructure_iff] at hmat
    obtain ⟨_, hrpos, hgcd, hker⟩ := hmat
    refine ⟨fun v ↦ by exact_mod_cast hrpos v, ?_, ?_⟩
    · simpa [Int.natAbs_natCast] using hgcd
    · rw [lorenziniLaplacian_mulVec_eq_zero_iff] at hker
      intro v; exact ⟨d v, by rw [mul_comm, hker v]⟩

/-- Equivalence between `IsArithStruct` and Lorenzini's generalized Laplacian characterization. -/
theorem isArithStruct_iff_lorenzini [DecidableEq V(G)] [Fintype V(G)] [Fintype E(G)]
    [G.Loopless] (r : V(G) → ℕ) :
    IsArithStruct G r ↔ (∀ v, 0 < r v) ∧ Finset.univ.gcd r = 1 ∧
      ∃ d : V(G) → ℕ, lorenziniLaplacian G d *ᵥ (fun v ↦ (r v : ℤ)) = 0 := by
  rw [isArithStruct_def]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp_rw [lorenziniLaplacian_mulVec_eq_zero_iff]
  exact ⟨fun hdvd ↦ ⟨fun v ↦ neighborLabelSum G r v / r v,
      fun v ↦ by rw [mul_comm]; exact Nat.mul_div_cancel' (hdvd v)⟩,
    fun ⟨d, hd⟩ v ↦ ⟨d v, by rw [mul_comm, hd v]⟩⟩

/-- The Laplacian `lorenziniLaplacian G (dVector s)` annihilates the label vector of `s`. -/
theorem lorenziniLaplacian_dVector_mulVec [DecidableEq V(G)] [Fintype V(G)] [Fintype E(G)]
    [G.Loopless] (s : ArithStruct G) :
    lorenziniLaplacian G (dVector s) *ᵥ (fun v ↦ (s.1 v : ℤ)) = 0 :=
  (lorenziniLaplacian_mulVec_eq_zero_iff G (dVector s) s.1).mpr (dVector_mul_eq s)

/-- Uniqueness of the `d`-vector satisfying the Lorenzini Laplacian equation for `s`. -/
theorem dVector_unique [DecidableEq V(G)] [Fintype V(G)] [Fintype E(G)] [G.Loopless]
    {s : ArithStruct G} {d : V(G) → ℕ}
    (hd : lorenziniLaplacian G d *ᵥ (fun v ↦ (s.1 v : ℤ)) = 0) : d = dVector s := by
  rw [lorenziniLaplacian_mulVec_eq_zero_iff] at hd
  ext v; exact Nat.eq_of_mul_eq_mul_right (s.2.1 v) ((hd v).trans (dVector_mul_eq s v).symm)

end GeneralGraph

/-! ### The doubled-edge path multigraph $\mathcal{P}_{m,n}$ -/

section DoubledPathGraph

/-- Vertex type `Fin m ⊕ Fin n` of $\mathcal{P}_{m,n}$ (`inl i` is $a_{i+1}$, `inr j` is
$b_{j+1}$). -/
abbrev DoubledPathVertex (m n : ℕ) := Fin m ⊕ Fin n

/-- Edge type of $\mathcal{P}_{m,n}$: $m - 1$ edges on the $a$-arm, $n - 1$ edges on the $b$-arm,
and `Fin 2` indexing the two parallel edges between $a_1$ and $b_1$. -/
abbrev DoubledPathEdge (m n : ℕ) := Fin (m - 1) ⊕ Fin (n - 1) ⊕ Fin 2

/-- Endpoint incidence relation for the doubled-edge path $\mathcal{P}_{m,n}$ ($m, n \ge 1$). -/
@[expose] def doubledPathIsLink {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    DoubledPathEdge m n → DoubledPathVertex m n → DoubledPathVertex m n → Prop
  | Sum.inl k, x, y => (x = Sum.inl ⟨k.1, by omega⟩ ∧ y = Sum.inl ⟨k.1 + 1, by omega⟩) ∨
      (x = Sum.inl ⟨k.1 + 1, by omega⟩ ∧ y = Sum.inl ⟨k.1, by omega⟩)
  | Sum.inr (Sum.inl k), x, y => (x = Sum.inr ⟨k.1, by omega⟩ ∧ y = Sum.inr ⟨k.1 + 1, by omega⟩) ∨
      (x = Sum.inr ⟨k.1 + 1, by omega⟩ ∧ y = Sum.inr ⟨k.1, by omega⟩)
  | Sum.inr (Sum.inr _), x, y => (x = Sum.inl ⟨0, hm⟩ ∧ y = Sum.inr ⟨0, hn⟩) ∨
      (x = Sum.inr ⟨0, hn⟩ ∧ y = Sum.inl ⟨0, hm⟩)
theorem doubledPathIsLink_def {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (e : DoubledPathEdge m n) (x y : DoubledPathVertex m n) :
    doubledPathIsLink hm hn e x y ↔ match e with
      | Sum.inl k => (x = Sum.inl ⟨k.1, by omega⟩ ∧ y = Sum.inl ⟨k.1 + 1, by omega⟩) ∨
          (x = Sum.inl ⟨k.1 + 1, by omega⟩ ∧ y = Sum.inl ⟨k.1, by omega⟩)
      | Sum.inr (Sum.inl k) => (x = Sum.inr ⟨k.1, by omega⟩ ∧ y = Sum.inr ⟨k.1 + 1, by omega⟩) ∨
          (x = Sum.inr ⟨k.1 + 1, by omega⟩ ∧ y = Sum.inr ⟨k.1, by omega⟩)
      | Sum.inr (Sum.inr _) => (x = Sum.inl ⟨0, hm⟩ ∧ y = Sum.inr ⟨0, hn⟩) ∨
          (x = Sum.inr ⟨0, hn⟩ ∧ y = Sum.inl ⟨0, hm⟩) := by rcases e with k | k | _ <;> rfl

/-- The doubled-edge path multigraph $\mathcal{P}_{m,n}$ on `Fin m ⊕ Fin n` for `1 ≤ m` and
`1 ≤ n`. -/
@[expose] def doubledPathGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Graph (DoubledPathVertex m n) (DoubledPathEdge m n) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink := doubledPathIsLink hm hn
  isLink_symm := by
    intro e _; refine ⟨fun x y h ↦ ?_⟩
    rcases e with k | k | _ <;>
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [doubledPathIsLink]
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h1 h2
    rcases e with k | k | _ <;>
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := fun e ↦ by
    simp only [Set.mem_univ, true_iff]
    rcases e with k | k | _ <;> [have hk := k.isLt; have hk := k.isLt; skip] <;>
      exact ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _
theorem doubledPathGraph_def {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    V(doubledPathGraph hm hn) = Set.univ ∧ E(doubledPathGraph hm hn) = Set.univ ∧
      (doubledPathGraph hm hn).IsLink = doubledPathIsLink hm hn := by exact ⟨rfl, rfl, rfl⟩
@[simp] theorem vertexSet_doubledPathGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    V(doubledPathGraph hm hn) = Set.univ := by rfl
@[simp] theorem edgeSet_doubledPathGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    E(doubledPathGraph hm hn) = Set.univ := by rfl
@[simp] theorem doubledPathGraph_isLink {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (e : DoubledPathEdge m n) (x y : DoubledPathVertex m n) :
    (doubledPathGraph hm hn).IsLink e x y ↔ doubledPathIsLink hm hn e x y := Iff.rfl

instance instFintypeVertexSetDoubledPath {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Fintype V(doubledPathGraph hm hn) :=
  Fintype.ofEquiv (DoubledPathVertex m n) (Equiv.Set.univ _).symm

instance instFintypeEdgeSetDoubledPath {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Fintype E(doubledPathGraph hm hn) :=
  Fintype.ofEquiv (DoubledPathEdge m n) (Equiv.Set.univ _).symm

/-- The doubled-edge path multigraph $\mathcal{P}_{m,n}$ has no loops. -/
instance instLooplessDoubledPathGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (doubledPathGraph hm hn).Loopless where
  not_isLoopAt e x h := by
    rw [Graph.IsLoopAt, doubledPathGraph_isLink] at h
    rcases e with k | k | _
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        · have hv := congrArg Fin.val (Sum.inl.inj h); dsimp only at hv; omega
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        · have hv := congrArg Fin.val (Sum.inr.inj h); dsimp only at hv; omega
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h

private lemma reachable_inl_zero_inl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∀ (t : ℕ) (ht : t < m),
      (doubledPathGraph hm hn).Reachable (Sum.inl ⟨0, hm⟩) (Sum.inl ⟨t, ht⟩)
  | 0, _ => Graph.Reachable.refl (Set.mem_univ _)
  | t + 1, ht => (reachable_inl_zero_inl hm hn t (by omega)).trans
      (show (doubledPathGraph hm hn).IsLink (Sum.inl ⟨t, by omega⟩)
        (Sum.inl ⟨t, by omega⟩) (Sum.inl ⟨t + 1, ht⟩) from Or.inl ⟨rfl, rfl⟩).reachable

private lemma reachable_inr_zero_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∀ (t : ℕ) (ht : t < n),
      (doubledPathGraph hm hn).Reachable (Sum.inr ⟨0, hn⟩) (Sum.inr ⟨t, ht⟩)
  | 0, _ => Graph.Reachable.refl (Set.mem_univ _)
  | t + 1, ht => (reachable_inr_zero_inr hm hn t (by omega)).trans
      (show (doubledPathGraph hm hn).IsLink (Sum.inr (Sum.inl ⟨t, by omega⟩))
        (Sum.inr ⟨t, by omega⟩) (Sum.inr ⟨t + 1, ht⟩) from Or.inl ⟨rfl, rfl⟩).reachable

/-- The doubled-edge path multigraph $\mathcal{P}_{m,n}$ is connected. -/
theorem doubledPathGraph_connected {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (doubledPathGraph hm hn).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨Sum.inl ⟨0, hm⟩, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  have hbridge : (doubledPathGraph hm hn).Reachable (Sum.inl ⟨0, hm⟩) (Sum.inr ⟨0, hn⟩) :=
    (show (doubledPathGraph hm hn).IsLink (Sum.inr (Sum.inr 0))
      (Sum.inl ⟨0, hm⟩) (Sum.inr ⟨0, hn⟩) from Or.inl ⟨rfl, rfl⟩).reachable
  have from_root : ∀ z : DoubledPathVertex m n,
      (doubledPathGraph hm hn).Reachable (Sum.inl ⟨0, hm⟩) z
    | Sum.inl i => reachable_inl_zero_inl hm hn i.1 i.2
    | Sum.inr j => hbridge.trans (reachable_inr_zero_inr hm hn j.1 j.2)
  exact (from_root x).symm.trans (from_root y)

private lemma adjMult_path_arm {V E : Type*} (G : Graph V E) [Fintype E(G)]
    {k : ℕ} (v : Fin k → V) (e₀ : Fin (k - 1) → E(G))
    (hlink : ∀ (e : E(G)) (i i' : Fin k), G.IsLink e.1 (v i) (v i') ↔
      ∃ j : Fin (k - 1), e = e₀ j ∧
        ((i.1 = j.1 ∧ i'.1 = j.1 + 1) ∨ (i.1 = j.1 + 1 ∧ i'.1 = j.1))) (i i' : Fin k) :
    adjMult G (v i) (v i') = if i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1 then 1 else 0 := by
  classical
  rw [adjMult_def]
  by_cases h1 : i.1 + 1 = i'.1
  · rw [ite_eq_left (Or.inl h1)]
    have hfilt : (Finset.univ.filter fun e : E(G) ↦ G.IsLink e.1 (v i) (v i')) =
        {e₀ ⟨i.1, by omega⟩} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hlink]
      refine ⟨fun ⟨j, hj, h⟩ ↦ ?_, fun he ↦ ⟨⟨i.1, by omega⟩, he, Or.inl ⟨rfl, h1.symm⟩⟩⟩
      rcases h with ⟨hij, _⟩ | ⟨_, _⟩
      · exact hj.trans (congrArg e₀ (Fin.ext hij.symm))
      · omega
    rw [hfilt, Finset.card_singleton]
  · by_cases h2 : i'.1 + 1 = i.1
    · rw [ite_eq_left (Or.inr h2)]
      have hfilt : (Finset.univ.filter fun e : E(G) ↦ G.IsLink e.1 (v i) (v i')) =
          {e₀ ⟨i'.1, by omega⟩} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hlink]
        refine ⟨fun ⟨j, hj, h⟩ ↦ ?_, fun he ↦ ⟨⟨i'.1, by omega⟩, he, Or.inr ⟨h2.symm, rfl⟩⟩⟩
        rcases h with ⟨_, _⟩ | ⟨_, hij'⟩
        · omega
        · exact hj.trans (congrArg e₀ (Fin.ext hij'.symm))
      rw [hfilt, Finset.card_singleton]
    · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ he; rcases (hlink e i i').mp he with ⟨j, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega

/-- Adjacency multiplicity between two vertices on the $a$-arm of $\mathcal{P}_{m,n}$. -/
theorem adjMult_doubledPath_inl_inl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (i i' : Fin m) :
    adjMult (doubledPathGraph hm hn) (Sum.inl i) (Sum.inl i') =
      if i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1 then 1 else 0 := by
  refine adjMult_path_arm (doubledPathGraph hm hn) Sum.inl
    (fun j ↦ ⟨Sum.inl j, Set.mem_univ _⟩) (fun e a b ↦ ?_) i i'
  rcases e with ⟨k | k | _, _⟩
  · refine ⟨fun h ↦ ⟨k, rfl, by simpa [doubledPathIsLink, Fin.ext_iff] using h⟩,
        fun ⟨j, hj, h⟩ ↦ ?_⟩
    obtain rfl : k = j := Sum.inl.inj (Subtype.ext_iff.mp hj)
    simpa [doubledPathIsLink, Fin.ext_iff] using h
  · simp [doubledPathIsLink, Subtype.ext_iff]
  · simp [doubledPathIsLink, Subtype.ext_iff]

/-- Adjacency multiplicity between two vertices on the $b$-arm of $\mathcal{P}_{m,n}$. -/
theorem adjMult_doubledPath_inr_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (j j' : Fin n) :
    adjMult (doubledPathGraph hm hn) (Sum.inr j) (Sum.inr j') =
      if j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1 then 1 else 0 := by
  refine adjMult_path_arm (doubledPathGraph hm hn) Sum.inr
    (fun k ↦ ⟨Sum.inr (Sum.inl k), Set.mem_univ _⟩) (fun e a b ↦ ?_) j j'
  rcases e with ⟨k | k | _, _⟩
  · simp [doubledPathIsLink, Subtype.ext_iff]
  · refine ⟨fun h ↦ ⟨k, rfl, by simpa [doubledPathIsLink, Fin.ext_iff] using h⟩,
        fun ⟨j, hj, h⟩ ↦ ?_⟩
    obtain rfl : k = j := Sum.inl.inj (Sum.inr.inj (Subtype.ext_iff.mp hj))
    simpa [doubledPathIsLink, Fin.ext_iff] using h
  · simp [doubledPathIsLink, Subtype.ext_iff]

/-- Adjacency multiplicity from an $a$-arm vertex to a $b$-arm vertex in $\mathcal{P}_{m,n}$. -/
theorem adjMult_doubledPath_inl_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i : Fin m) (j : Fin n) :
    adjMult (doubledPathGraph hm hn) (Sum.inl i) (Sum.inr j) =
      if i.1 = 0 ∧ j.1 = 0 then 2 else 0 := by
  classical
  rw [adjMult_def]
  by_cases h0 : i.1 = 0 ∧ j.1 = 0
  · rw [ite_eq_left h0]
    let e₀ : E(doubledPathGraph hm hn) := ⟨Sum.inr (Sum.inr 0), Set.mem_univ _⟩
    let e₁ : E(doubledPathGraph hm hn) := ⟨Sum.inr (Sum.inr 1), Set.mem_univ _⟩
    have hne : e₀ ≠ e₁ := by simp [e₀, e₁, Subtype.ext_iff]
    have hfilt : (Finset.univ.filter fun e : E(doubledPathGraph hm hn) ↦
        (doubledPathGraph hm hn).IsLink e.1 (Sum.inl i) (Sum.inr j)) = {e₀, e₁} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, doubledPathGraph_isLink]
      rcases e with ⟨k | k | c, _⟩
      · simp [doubledPathIsLink, e₀, e₁, Subtype.ext_iff]
      · simp [doubledPathIsLink, e₀, e₁, Subtype.ext_iff]
      · fin_cases c <;>
          simp [doubledPathIsLink, e₀, e₁, Subtype.ext_iff, Fin.ext_iff, h0.1, h0.2]
    rw [hfilt, Finset.card_pair hne]
  · rw [ite_eq_right h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ he; rcases e with ⟨k | k | _, _⟩
    · simp [doubledPathIsLink] at he
    · simp [doubledPathIsLink] at he
    · rcases (doubledPathGraph_isLink hm hn _ _ _).mp he with ⟨hi, hj⟩ | ⟨habs, _⟩
      · exact h0 ⟨congrArg Fin.val (Sum.inl.inj hi), congrArg Fin.val (Sum.inr.inj hj)⟩
      · cases habs

/-- Adjacency multiplicity from a $b$-arm vertex to an $a$-arm vertex in $\mathcal{P}_{m,n}$. -/
theorem adjMult_doubledPath_inr_inl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (j : Fin n) (i : Fin m) :
    adjMult (doubledPathGraph hm hn) (Sum.inr j) (Sum.inl i) =
      if i.1 = 0 ∧ j.1 = 0 then 2 else 0 := by
  rw [adjMult_symm, adjMult_doubledPath_inl_inr]

end DoubledPathGraph

/-! ### Arm-pair specialization `ArithCP`, smoothness, and structure counts -/

section ArmPairs

/-- Sum of neighbor labels along a single arm `x : Fin k → ℕ` whose root vertex `x 0` receives
multiplicity-weighted contribution `front` from the opposite arm. -/
def armNeighborSum (front : ℕ) {k : ℕ} (x : Fin k → ℕ) (i : Fin k) : ℕ :=
  (if _ : i.1 = 0 then front else x ⟨i.1 - 1, by omega⟩) +
    (if h1 : i.1 + 1 < k then x ⟨i.1 + 1, h1⟩ else 0)
theorem armNeighborSum_def (front : ℕ) {k : ℕ} (x : Fin k → ℕ) (i : Fin k) :
    armNeighborSum front x i = (if _ : i.1 = 0 then front else x ⟨i.1 - 1, by omega⟩) +
      (if h1 : i.1 + 1 < k then x ⟨i.1 + 1, h1⟩ else 0) := by rfl

/-- Evaluation of `armNeighborSum` at the root index `0` of an arm of length `k ≥ 1`. -/
theorem armNeighborSum_zero (front : ℕ) {k : ℕ} (hk : 0 < k) (x : Fin k → ℕ) :
    armNeighborSum front x ⟨0, hk⟩ = front + if h1 : 1 < k then x ⟨1, h1⟩ else 0 := by
  simp [armNeighborSum_def]

/-- Evaluation of `armNeighborSum` at the root index `0` when the arm has length `k ≥ 2`. -/
theorem armNeighborSum_zero_of_one_lt (front : ℕ) {k : ℕ} (hk : 1 < k) (x : Fin k → ℕ) :
    armNeighborSum front x ⟨0, Nat.zero_lt_of_lt hk⟩ = front + x ⟨1, hk⟩ := by
  simp [armNeighborSum_zero, hk]

/-- Evaluation of `armNeighborSum` on a length-1 arm. -/
theorem armNeighborSum_zero_one (front : ℕ) (x : Fin 1 → ℕ) :
    armNeighborSum front x 0 = front := by simp [armNeighborSum_def]

/-- Evaluation of `armNeighborSum` at an interior vertex `0 < i.1` with `i.1 + 1 < k`. -/
theorem armNeighborSum_interior (front : ℕ) {k : ℕ} (x : Fin k → ℕ)
    {i : Fin k} (h0 : 0 < i.1) (h1 : i.1 + 1 < k) :
    armNeighborSum front x i = x ⟨i.1 - 1, by omega⟩ + x ⟨i.1 + 1, h1⟩ := by
  rw [armNeighborSum_def, dite_eq_right (Nat.ne_of_gt h0), dite_eq_left h1]

/-- Evaluation of `armNeighborSum` at the leaf vertex `i.1 = k - 1` when `2 ≤ k`. -/
theorem armNeighborSum_leaf (front : ℕ) {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℕ)
    {i : Fin k} (hi : i.1 = k - 1) : armNeighborSum front x i = x ⟨i.1 - 1, by omega⟩ := by
  rw [armNeighborSum_def, dite_eq_right (by omega), dite_eq_right (by omega), add_zero]

/-- Arithmetical structure predicate on a pair of arm labelings `(a, b)` for $\mathcal{P}_{m,n}$. -/
def IsArithCP (m n : ℕ) (a : Fin m → ℕ) (b : Fin n → ℕ) : Prop :=
  ∃ (hm : 1 ≤ m) (hn : 1 ≤ n), (∀ i : Fin m, 0 < a i) ∧ (∀ j : Fin n, 0 < b j) ∧
    Nat.gcd (Finset.univ.gcd a) (Finset.univ.gcd b) = 1 ∧
    (∀ i : Fin m, a i ∣ armNeighborSum (2 * b ⟨0, hn⟩) a i) ∧
    (∀ j : Fin n, b j ∣ armNeighborSum (2 * a ⟨0, hm⟩) b j)
theorem isArithCP_def (m n : ℕ) (a : Fin m → ℕ) (b : Fin n → ℕ) :
    IsArithCP m n a b ↔ ∃ (hm : 1 ≤ m) (hn : 1 ≤ n),
      (∀ i : Fin m, 0 < a i) ∧ (∀ j : Fin n, 0 < b j) ∧
      Nat.gcd (Finset.univ.gcd a) (Finset.univ.gcd b) = 1 ∧
      (∀ i : Fin m, a i ∣ armNeighborSum (2 * b ⟨0, hn⟩) a i) ∧
      (∀ j : Fin n, b j ∣ armNeighborSum (2 * a ⟨0, hm⟩) b j) := by rfl
theorem isArithCP_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : Fin m → ℕ) (b : Fin n → ℕ) :
    IsArithCP m n a b ↔ (∀ i : Fin m, 0 < a i) ∧ (∀ j : Fin n, 0 < b j) ∧
      Nat.gcd (Finset.univ.gcd a) (Finset.univ.gcd b) = 1 ∧
      (∀ i : Fin m, a i ∣ armNeighborSum (2 * b ⟨0, hn⟩) a i) ∧
      (∀ j : Fin n, b j ∣ armNeighborSum (2 * a ⟨0, hm⟩) b j) :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hm, hn, h⟩⟩

/-- Symmetry of `IsArithCP` under swapping the $a$-arm and $b$-arm. -/
theorem IsArithCP.symm {m n : ℕ} {a : Fin m → ℕ} {b : Fin n → ℕ}
    (h : IsArithCP m n a b) : IsArithCP n m b a :=
  let ⟨hm, hn, ha, hb, hgcd, hdvdA, hdvdB⟩ := h
  ⟨hn, hm, hb, ha, Nat.gcd_comm (Finset.univ.gcd a) (Finset.univ.gcd b) ▸ hgcd, hdvdB, hdvdA⟩

/-- Type of arm-pair arithmetical structures on $\mathcal{P}_{m,n}$. -/
abbrev ArithCP (m n : ℕ) := {p : (Fin m → ℕ) × (Fin n → ℕ) // IsArithCP m n p.1 p.2}
theorem arithCP_def (m n : ℕ) :
    ArithCP m n = {p : (Fin m → ℕ) × (Fin n → ℕ) // IsArithCP m n p.1 p.2} := by rfl
@[ext] theorem ArithCP.ext {m n : ℕ} {p q : ArithCP m n}
    (ha : ∀ i, p.1.1 i = q.1.1 i) (hb : ∀ j, p.1.2 j = q.1.2 j) : p = q :=
  Subtype.ext (Prod.ext (funext ha) (funext hb))

/-- Arm-swap equivalence between `ArithCP m n` and `ArithCP n m`. -/
def arithCP_symm_equiv (m n : ℕ) : ArithCP m n ≃ ArithCP n m :=
  ⟨fun p ↦ ⟨(p.1.2, p.1.1), p.2.symm⟩, fun q ↦ ⟨(q.1.2, q.1.1), q.2.symm⟩,
    fun _ ↦ by ext <;> rfl, fun _ ↦ by ext <;> rfl⟩
@[simp] theorem arithCP_symm_equiv_apply (m n : ℕ) (p : ArithCP m n) :
    (arithCP_symm_equiv m n p).1 = (p.1.2, p.1.1) := by rfl
@[simp] theorem arithCP_symm_equiv_symm_apply (m n : ℕ) (q : ArithCP n m) :
    ((arithCP_symm_equiv m n).symm q).1 = (q.1.2, q.1.1) := by rfl

private lemma sum_ite_val_eq {k : ℕ} (t : ℕ) (f : Fin k → ℕ) :
    (∑ x : Fin k, if x.1 = t then f x else 0) = if h : t < k then f ⟨t, h⟩ else 0 := by
  by_cases h : t < k
  · rw [dite_eq_left h]
    have heq : ∀ x : Fin k, (x.1 = t) ↔ x = ⟨t, h⟩ := fun x ↦ by simp [Fin.ext_iff]
    simp_rw [heq, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  · rw [dite_eq_right h, Finset.sum_eq_zero]; exact fun x _ ↦ ite_eq_right (by omega)

private lemma sum_arm_adj_eq {k : ℕ} (x : Fin k → ℕ) (i : Fin k) :
    (∑ i' : Fin k, (if i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1 then 1 else 0) * x i') =
      (if _ : i.1 = 0 then 0 else x ⟨i.1 - 1, by omega⟩) +
        (if h1 : i.1 + 1 < k then x ⟨i.1 + 1, h1⟩ else 0) := by
  have hterm : ∀ i' : Fin k,
      (if i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1 then 1 else 0) * x i' =
        (if i'.1 + 1 = i.1 then x i' else 0) + (if i'.1 = i.1 + 1 then x i' else 0) :=
    fun i' ↦ by split_ifs <;> omega
  simp_rw [hterm, Finset.sum_add_distrib, sum_ite_val_eq]
  congr 1
  by_cases h0 : i.1 = 0
  · rw [dite_eq_left h0, Finset.sum_eq_zero]; intro i' _; simp [h0]
  · rw [dite_eq_right h0]
    have heq : ∀ i' : Fin k, (i'.1 + 1 = i.1) ↔ i'.1 = i.1 - 1 := fun i' ↦ by omega
    simp_rw [heq, sum_ite_val_eq, dite_eq_left (by omega : i.1 - 1 < k)]

private lemma sum_bridge_inl_eq {m n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℕ) (i : Fin m) :
    (∑ j : Fin n, (if i.1 = 0 ∧ j.1 = 0 then 2 else 0) * b j) =
      if i.1 = 0 then 2 * b ⟨0, hn⟩ else 0 := by
  by_cases h0 : i.1 = 0
  · rw [ite_eq_left h0]
    simp_rw [show ∀ j : Fin n, (if i.1 = 0 ∧ j.1 = 0 then 2 else 0) * b j =
      if j.1 = 0 then 2 * b j else 0 from fun j ↦ by simp [h0]]
    rw [sum_ite_val_eq, dite_eq_left (by omega : 0 < n)]
  · rw [ite_eq_right h0, Finset.sum_eq_zero]; intro j _; simp [h0]

private lemma sum_doubledPath_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : V(doubledPathGraph hm hn) → ℕ) : (∑ u : V(doubledPathGraph hm hn), f u) =
      (∑ i : Fin m, f ⟨Sum.inl i, trivial⟩) + (∑ j : Fin n, f ⟨Sum.inr j, trivial⟩) := by
  let e : V(doubledPathGraph hm hn) ≃ DoubledPathVertex m n := Equiv.Set.univ _
  rw [Fintype.sum_equiv e f (fun u ↦ f (e.symm u)) (fun u ↦ by simp), Fintype.sum_sum_type]; rfl

private lemma neighborLabelSum_doubledPath_inl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r : V(doubledPathGraph hm hn) → ℕ) (i : Fin m) :
    neighborLabelSum (doubledPathGraph hm hn) r ⟨Sum.inl i, trivial⟩ =
      armNeighborSum (2 * r ⟨Sum.inr ⟨0, hn⟩, trivial⟩) (fun i' ↦ r ⟨Sum.inl i', trivial⟩) i := by
  rw [neighborLabelSum_def, sum_doubledPath_eq]
  simp_rw [adjMult_doubledPath_inl_inl, adjMult_doubledPath_inl_inr]
  rw [sum_arm_adj_eq (fun i' ↦ r ⟨Sum.inl i', trivial⟩) i,
    sum_bridge_inl_eq hn (fun j ↦ r ⟨Sum.inr j, trivial⟩) i, armNeighborSum_def]
  by_cases h0 : i.1 = 0 <;> simp [h0, add_comm]

private lemma neighborLabelSum_doubledPath_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r : V(doubledPathGraph hm hn) → ℕ) (j : Fin n) :
    neighborLabelSum (doubledPathGraph hm hn) r ⟨Sum.inr j, trivial⟩ =
      armNeighborSum (2 * r ⟨Sum.inl ⟨0, hm⟩, trivial⟩) (fun j' ↦ r ⟨Sum.inr j', trivial⟩) j := by
  rw [neighborLabelSum_def, sum_doubledPath_eq]
  simp_rw [adjMult_doubledPath_inr_inl, adjMult_doubledPath_inr_inr]
  have hbridge : (∑ i : Fin m, (if i.1 = 0 ∧ j.1 = 0 then 2 else 0) * r ⟨Sum.inl i, trivial⟩) =
      if j.1 = 0 then 2 * r ⟨Sum.inl ⟨0, hm⟩, trivial⟩ else 0 := by
    simpa [and_comm] using sum_bridge_inl_eq hm (fun i ↦ r ⟨Sum.inl i, trivial⟩) j
  rw [hbridge, sum_arm_adj_eq (fun j' ↦ r ⟨Sum.inr j', trivial⟩) j, armNeighborSum_def]
  by_cases h0 : j.1 = 0 <;> simp [h0]

private lemma gcd_doubledPath_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r : V(doubledPathGraph hm hn) → ℕ) :
    Finset.univ.gcd r = Nat.gcd (Finset.univ.gcd fun i ↦ r ⟨Sum.inl i, trivial⟩)
      (Finset.univ.gcd fun j ↦ r ⟨Sum.inr j, trivial⟩) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Finset.dvd_gcd fun i _ ↦ Finset.gcd_dvd (Finset.mem_univ _))
      (Finset.dvd_gcd fun j _ ↦ Finset.gcd_dvd (Finset.mem_univ _))
  · refine Finset.dvd_gcd fun ⟨v, _⟩ _ ↦ ?_
    rcases v with i | j
    · exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))
    · exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ j))

/-- Canonical equivalence between arithmetical structures on the multigraph $\mathcal{P}_{m,n}$
and arm-pair arithmetical structures `ArithCP m n`. -/
def arithStructDoubledPathEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ArithStruct (doubledPathGraph hm hn) ≃ ArithCP m n where
  toFun s :=
    ⟨(fun i ↦ s.1 ⟨Sum.inl i, trivial⟩, fun j ↦ s.1 ⟨Sum.inr j, trivial⟩), by
      rw [isArithCP_iff hm hn]; obtain ⟨hpos, hgcd, hdvd⟩ := s.2
      refine ⟨fun i ↦ hpos _, fun j ↦ hpos _, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · simpa [gcd_doubledPath_eq hm hn s.1] using hgcd
      · simpa [neighborLabelSum_doubledPath_inl hm hn s.1 i] using hdvd ⟨Sum.inl i, trivial⟩
      · simpa [neighborLabelSum_doubledPath_inr hm hn s.1 j] using hdvd ⟨Sum.inr j, trivial⟩⟩
  invFun p :=
    ⟨fun v ↦ Sum.elim p.1.1 p.1.2 v.1, by
      obtain ⟨ha, hb, hgcd, hdvdA, hdvdB⟩ := (isArithCP_iff hm hn p.1.1 p.1.2).mp p.2
      refine ⟨fun ⟨v, _⟩ ↦ by rcases v with i | j <;> [exact ha i; exact hb j], ?_, ?_⟩
      · simpa [gcd_doubledPath_eq hm hn] using hgcd
      · rintro ⟨i | j, _⟩
        · simpa [neighborLabelSum_doubledPath_inl hm hn] using hdvdA i
        · simpa [neighborLabelSum_doubledPath_inr hm hn] using hdvdB j⟩
  left_inv s := by ext ⟨i | j, _⟩ <;> rfl
  right_inv p := by ext i <;> rfl
@[simp] theorem arithStructDoubledPathEquiv_apply {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn)) : (arithStructDoubledPathEquiv hm hn s).1 =
      (fun i ↦ s.1 ⟨Sum.inl i, trivial⟩, fun j ↦ s.1 ⟨Sum.inr j, trivial⟩) := by rfl
@[simp] theorem arithStructDoubledPathEquiv_symm_apply {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : ArithCP m n) :
    ((arithStructDoubledPathEquiv hm hn).symm p).1 = fun v ↦ Sum.elim p.1.1 p.1.2 v.1 := by rfl

/-- Smoothness predicate for an arithmetical structure on $\mathcal{P}_{m,n}$: labels strictly
decrease along both arms ($a_1 > a_2 > \cdots > a_m$ and $b_1 > b_2 > \cdots > b_n$). -/
def IsSmoothCP {m n : ℕ} (p : ArithCP m n) : Prop := StrictAnti p.1.1 ∧ StrictAnti p.1.2
theorem isSmoothCP_def {m n : ℕ} (p : ArithCP m n) :
    IsSmoothCP p ↔ StrictAnti p.1.1 ∧ StrictAnti p.1.2 := by rfl
theorem isSmoothCP_iff {m n : ℕ} (p : ArithCP m n) :
    IsSmoothCP p ↔ StrictAnti p.1.1 ∧ StrictAnti p.1.2 := isSmoothCP_def p

/-- Type of smooth arithmetical structures on $\mathcal{P}_{m,n}$. -/
abbrev SArithCP (m n : ℕ) := {p : ArithCP m n // IsSmoothCP p}
theorem sArithCP_def (m n : ℕ) : SArithCP m n = {p : ArithCP m n // IsSmoothCP p} := by rfl
@[ext] theorem SArithCP.ext {m n : ℕ} {p q : SArithCP m n}
    (ha : ∀ i, p.1.1.1 i = q.1.1.1 i) (hb : ∀ j, p.1.1.2 j = q.1.1.2 j) : p = q :=
  Subtype.ext (ArithCP.ext ha hb)

/-- Arm-swap equivalence between `SArithCP m n` and `SArithCP n m`. -/
def sArithCP_symm_equiv (m n : ℕ) : SArithCP m n ≃ SArithCP n m :=
  ⟨fun p ↦ ⟨arithCP_symm_equiv m n p.1, ⟨p.2.2, p.2.1⟩⟩,
    fun q ↦ ⟨(arithCP_symm_equiv m n).symm q.1, ⟨q.2.2, q.2.1⟩⟩,
    fun _ ↦ by ext <;> rfl, fun _ ↦ by ext <;> rfl⟩
@[simp] theorem sArithCP_symm_equiv_apply (m n : ℕ) (p : SArithCP m n) :
    (sArithCP_symm_equiv m n p).1 = arithCP_symm_equiv m n p.1 := by rfl
@[simp] theorem sArithCP_symm_equiv_symm_apply (m n : ℕ) (q : SArithCP n m) :
    ((sArithCP_symm_equiv m n).symm q).1 = (arithCP_symm_equiv m n).symm q.1 := by rfl

private lemma strictAnti_fin_iff_pred_lt {k : ℕ} (x : Fin k → ℕ) :
    StrictAnti x ↔ ∀ i : Fin k, ∀ hi : 0 < i.1, x i < x ⟨i.1 - 1, by omega⟩ := by
  refine ⟨fun hx i hi ↦ hx (by simp [Fin.lt_def]; omega), fun h i j hij ↦ ?_⟩
  have hind : ∀ t : ℕ, ∀ ht : t < k, i.1 < t → x ⟨t, ht⟩ < x i := by
    intro t; induction t with
    | zero => intro _ h0; omega
    | succ t ih =>
      intro ht hit
      have hstep := h ⟨t + 1, ht⟩ (Nat.succ_pos t); simp only [Nat.add_sub_cancel] at hstep
      by_cases heq : t = i.1
      · subst heq; simpa using hstep
      · exact lt_trans hstep (ih (by omega) (by omega))
  simpa using hind j.1 j.2 (Fin.lt_def.mp hij)

private lemma arm_strictAnti_iff_d_gt_one {k : ℕ} (front : ℕ)
    {x : Fin k → ℕ} (hxpos : ∀ i : Fin k, 0 < x i) {d : Fin k → ℕ}
    (hd : ∀ i : Fin k, d i * x i = armNeighborSum front x i) :
    StrictAnti x ↔ ∀ i : Fin k, 0 < i.1 → 1 < d i := by
  rw [strictAnti_fin_iff_pred_lt]
  constructor
  · intro hanti i hi
    have heq := hd i; rw [armNeighborSum_def, dite_eq_right (Nat.ne_of_gt hi)] at heq
    have hlt := hanti i hi; by_contra hle
    have hmul := Nat.mul_le_mul_right (x i) (show d i ≤ 1 by omega); omega
  · intro hdgt i hi
    have hdown : ∀ dist : ℕ, ∀ j : Fin k, k - 1 - j.1 = dist →
        0 < j.1 → x j < x ⟨j.1 - 1, by omega⟩ := by
      intro dist; induction dist using Nat.strong_induction_on with
      | ind dist ih =>
        intro j hdist hj0
        have heq := hd j; have hmul : 2 * x j ≤ d j * x j := Nat.mul_le_mul_right (x j) (hdgt j hj0)
        by_cases h1 : j.1 + 1 < k
        · have hnext := ih (k - 1 - (j.1 + 1)) (by omega) ⟨j.1 + 1, h1⟩ rfl (Nat.succ_pos j.1)
          simp only [Nat.add_sub_cancel, Fin.eta] at hnext
          rw [armNeighborSum_def, dite_eq_right (Nat.ne_of_gt hj0), dite_eq_left h1] at heq; omega
        · have hjpos := hxpos j; rw [armNeighborSum_def, dite_eq_right (Nat.ne_of_gt hj0),
            dite_eq_right h1, add_zero] at heq; omega
    exact hdown (k - 1 - i.1) i rfl hi

/-- An arithmetical structure on $\mathcal{P}_{m,n}$ is smooth if and only if every vertex other
than possibly $a_1$ and $b_1$ has Lorenzini $d$-value strictly greater than $1$. -/
theorem isSmoothCP_iff_dVector_gt_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn)) :
    IsSmoothCP (arithStructDoubledPathEquiv hm hn s) ↔
      (∀ i : Fin m, 0 < i.1 → 1 < dVector s ⟨Sum.inl i, trivial⟩) ∧
      (∀ j : Fin n, 0 < j.1 → 1 < dVector s ⟨Sum.inr j, trivial⟩) := by
  rw [isSmoothCP_def]
  have hdA : ∀ i : Fin m, dVector s ⟨Sum.inl i, trivial⟩ * s.1 ⟨Sum.inl i, trivial⟩ =
      armNeighborSum (2 * s.1 ⟨Sum.inr ⟨0, hn⟩, trivial⟩)
        (fun i' ↦ s.1 ⟨Sum.inl i', trivial⟩) i := fun i ↦ by
    rw [dVector_mul_eq s ⟨Sum.inl i, trivial⟩, neighborLabelSum_doubledPath_inl hm hn s.1 i]
  have hdB : ∀ j : Fin n, dVector s ⟨Sum.inr j, trivial⟩ * s.1 ⟨Sum.inr j, trivial⟩ =
      armNeighborSum (2 * s.1 ⟨Sum.inl ⟨0, hm⟩, trivial⟩)
        (fun j' ↦ s.1 ⟨Sum.inr j', trivial⟩) j := fun j ↦ by
    rw [dVector_mul_eq s ⟨Sum.inr j, trivial⟩, neighborLabelSum_doubledPath_inr hm hn s.1 j]
  exact and_congr (arm_strictAnti_iff_d_gt_one _ (fun i ↦ s.2.1 _) hdA)
    (arm_strictAnti_iff_d_gt_one _ (fun j ↦ s.2.1 _) hdB)

/-- Number of arithmetical structures on $\mathcal{P}_{m,n}$. -/
noncomputable def arithCount (m n : ℕ) : ℕ := Nat.card (ArithCP m n)
theorem arithCount_def (m n : ℕ) : arithCount m n = Nat.card (ArithCP m n) := by rfl

/-- Number of smooth arithmetical structures on $\mathcal{P}_{m,n}$. -/
noncomputable def smoothArithCount (m n : ℕ) : ℕ := Nat.card (SArithCP m n)
theorem smoothArithCount_def (m n : ℕ) : smoothArithCount m n = Nat.card (SArithCP m n) := by rfl

/-- Symmetry $\lvert\mathrm{Arith}(\mathcal{P}_{m,n})\rvert =
\lvert\mathrm{Arith}(\mathcal{P}_{n,m})\rvert$. -/
theorem arithCount_symm (m n : ℕ) : arithCount m n = arithCount n m := by
  rw [arithCount_def, arithCount_def]; exact Nat.card_congr (arithCP_symm_equiv m n)

/-- Symmetry $\lvert\mathrm{SArith}(\mathcal{P}_{m,n})\rvert =
\lvert\mathrm{SArith}(\mathcal{P}_{n,m})\rvert$. -/
theorem smoothArithCount_symm (m n : ℕ) : smoothArithCount m n = smoothArithCount n m := by
  rw [smoothArithCount_def, smoothArithCount_def]; exact Nat.card_congr (sArithCP_symm_equiv m n)

/-- The arm-pair count `arithCount m n` agrees with the cardinality of
`ArithStruct (doubledPathGraph hm hn)`. -/
theorem arithCount_eq_natCard_doubledPath {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    arithCount m n = Nat.card (ArithStruct (doubledPathGraph hm hn)) := by
  rw [arithCount_def]; exact (Nat.card_congr (arithStructDoubledPathEquiv hm hn)).symm

end ArmPairs

/-! ### Benchmark examples from Figure 2 -/

section Figure2Examples

private lemma fig2SmoothCP32_valid : IsArithCP 3 2 ![6, 4, 2] ![13, 1] := by
  rw [isArithCP_iff (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)]
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide,
    by decide, fun i ↦ by fin_cases i <;> simp [armNeighborSum_def],
    fun j ↦ by fin_cases j <;> simp [armNeighborSum_def]⟩

/-- Smooth arithmetical structure on $\mathcal{P}_{3,2}$ given by
$(a_1, a_2, a_3) = (6, 4, 2)$ and $(b_1, b_2) = (13, 1)$. -/
def fig2SmoothCP32 : ArithStruct (doubledPathGraph (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)) :=
  (arithStructDoubledPathEquiv (by decide) (by decide)).symm
    ⟨(![6, 4, 2], ![13, 1]), fig2SmoothCP32_valid⟩
theorem fig2SmoothCP32_def :
    (arithStructDoubledPathEquiv (by decide) (by decide) fig2SmoothCP32).1 =
      (![6, 4, 2], ![13, 1]) := by rfl

/-- The arithmetical structure `fig2SmoothCP32` on $\mathcal{P}_{3,2}$ is smooth. -/
theorem fig2SmoothCP32_isSmooth :
    IsSmoothCP (arithStructDoubledPathEquiv (by decide) (by decide) fig2SmoothCP32) := by
  rw [isSmoothCP_def, fig2SmoothCP32_def]
  exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma fig2NonSmoothCP15_valid : IsArithCP 1 5 ![1] ![5, 8, 3, 1, 1] := by
  rw [isArithCP_iff (by decide : 1 ≤ 1) (by decide : 1 ≤ 5)]
  refine ⟨fun i ↦ by fin_cases i; decide, fun j ↦ by fin_cases j <;> decide,
    by decide, fun i ↦ by fin_cases i; simp [armNeighborSum_def],
    fun j ↦ by fin_cases j <;> simp [armNeighborSum_def]⟩

/-- Non-smooth arithmetical structure on $\mathcal{P}_{1,5}$ given by
$a_1 = 1$ and $(b_1, b_2, b_3, b_4, b_5) = (5, 8, 3, 1, 1)$. -/
def fig2NonSmoothCP15 : ArithStruct (doubledPathGraph (by decide : 1 ≤ 1) (by decide : 1 ≤ 5)) :=
  (arithStructDoubledPathEquiv (by decide) (by decide)).symm
    ⟨(![1], ![5, 8, 3, 1, 1]), fig2NonSmoothCP15_valid⟩
theorem fig2NonSmoothCP15_def :
    (arithStructDoubledPathEquiv (by decide) (by decide) fig2NonSmoothCP15).1 =
      (![1], ![5, 8, 3, 1, 1]) := by rfl

/-- The arithmetical structure `fig2NonSmoothCP15` on $\mathcal{P}_{1,5}$ is not smooth. -/
theorem fig2NonSmoothCP15_not_isSmooth :
    ¬ IsSmoothCP (arithStructDoubledPathEquiv (by decide) (by decide) fig2NonSmoothCP15) := by
  rw [isSmoothCP_def, fig2NonSmoothCP15_def]
  rintro ⟨_, hb⟩; have hlt := hb (by decide : (0 : Fin 5) < 1); simp at hlt

/-- Unconditional non-degenerate joint witness on `doubledPathGraph` ($\mathcal{P}_{3,2}$, $5$
vertices, $5$ edges, $2$ parallel edges between $a_1$ and $b_1$): verifies looplessness,
connectivity, nontrivial vertex count, `IsArithStruct`, `Matrix.IsArithmeticalStructure`, and
smoothness on `fig2SmoothCP32`. -/
theorem arithStruct_doubledPath_joint_witness :
    let hm : 1 ≤ 3 := by decide
    let hn : 1 ≤ 2 := by decide
    let G := doubledPathGraph hm hn
    G.Loopless ∧ G.Connected ∧ 2 ≤ Fintype.card V(G) ∧
      IsArithStruct G fig2SmoothCP32.1 ∧
      Matrix.IsArithmeticalStructure G.adjMatrixInt
        (fun v ↦ (dVector fig2SmoothCP32 v : ℤ))
        (fun v ↦ (fig2SmoothCP32.1 v : ℤ)) ∧
      IsSmoothCP (arithStructDoubledPathEquiv hm hn fig2SmoothCP32) := by
  intro hm hn G
  have hConn : G.Connected := doubledPathGraph_connected hm hn
  have hCard : 2 ≤ Fintype.card V(G) := by decide
  exact ⟨instLooplessDoubledPathGraph hm hn, hConn, hCard, fig2SmoothCP32.2,
    isArithStruct_to_matrix G hConn hCard fig2SmoothCP32, fig2SmoothCP32_isSmooth⟩

end Figure2Examples

/-! ### Figure 1 structural checks and Section 1 open conjecture -/

section Figure1AndConjecture

/-- Structural check for the first graph in Figure 1 ($\mathcal{P}_{3,2}$): $5$ vertices,
$5$ edges, single links along `(a₃, a₂), (a₂, a₁), (b₁, b₂)` and doubled edge `(a₁, b₁)`. -/
theorem fig1_P32_checks :
    let G := doubledPathGraph (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)
    Fintype.card V(G) = 5 ∧ Fintype.card E(G) = 5 ∧
      adjMult G (Sum.inl 2) (Sum.inl 1) = 1 ∧ adjMult G (Sum.inl 1) (Sum.inl 0) = 1 ∧
      adjMult G (Sum.inr 0) (Sum.inr 1) = 1 ∧ adjMult G (Sum.inl 0) (Sum.inr 0) = 2 := by
  intro G
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · simp [G, adjMult_doubledPath_inl_inl]
  · simp [G, adjMult_doubledPath_inl_inl]
  · simp [G, adjMult_doubledPath_inr_inr]
  · simp [G, adjMult_doubledPath_inl_inr]

/-- Structural check for the second graph in Figure 1 ($\mathcal{P}_{1,5}$): $6$ vertices,
$6$ edges, doubled edge `(a₁, b₁)`, and path edges `(bᵢ, b_{i+1})` for `1 ≤ i ≤ 4`. -/
theorem fig1_P15_checks :
    let G := doubledPathGraph (by decide : 1 ≤ 1) (by decide : 1 ≤ 5)
    Fintype.card V(G) = 6 ∧ Fintype.card E(G) = 6 ∧
      adjMult G (Sum.inl 0) (Sum.inr 0) = 2 ∧
      (∀ i : Fin 4, adjMult G (Sum.inr ⟨i.1, by omega⟩) (Sum.inr ⟨i.1 + 1, by omega⟩) = 1) := by
  intro G
  refine ⟨by decide, by decide, ?_, fun i ↦ ?_⟩
  · simp [G, adjMult_doubledPath_inl_inr]
  · simp [G, adjMult_doubledPath_inr_inr]

/-- Open Section 1 growth conjecture (Glass--Wagner, `arXiv:1903.01398v1`, Conjecture 1.4): for
every fixed `m ≥ 1`, the number of smooth arithmetical structures on $\mathcal{P}_{m,n}$ grows
asymptotically at the same rate (up to a positive constant multiple depending on `m`) as
$\binom{m + n - 1}{n}$ as $n \to \infty$. -/
def SmoothArithGrowthConjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun n : ℕ ↦ (smoothArithCount m n : ℝ) / ((Nat.choose (m + n - 1) n : ℕ) : ℝ))
      Filter.atTop (nhds c)

theorem smoothArithGrowthConjecture_def :
    SmoothArithGrowthConjecture =
      (∀ m : ℕ, 1 ≤ m → ∃ c : ℝ, 0 < c ∧
        Filter.Tendsto
          (fun n : ℕ ↦ (smoothArithCount m n : ℝ) / ((Nat.choose (m + n - 1) n : ℕ) : ℝ))
          Filter.atTop (nhds c)) := by rw [SmoothArithGrowthConjecture]

@[simp, grind =]
theorem smoothArithGrowthConjecture_iff :
    SmoothArithGrowthConjecture ↔
      (∀ m : ℕ, 1 ≤ m → ∃ c : ℝ, 0 < c ∧
        Filter.Tendsto
          (fun n : ℕ ↦ (smoothArithCount m n : ℝ) / ((Nat.choose (m + n - 1) n : ℕ) : ℝ))
          Filter.atTop (nhds c)) := by rw [SmoothArithGrowthConjecture]

end Figure1AndConjecture

end Papers.arxiv_1903_01398
