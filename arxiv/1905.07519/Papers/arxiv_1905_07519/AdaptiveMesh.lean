module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Noii, Fadi Aldakheel, Thomas Wick,
   Peter Wriggers, "An Adaptive Global-Local Approach for Phase-Field Modeling of Anisotropic
   Brittle Fracture", arXiv:1905.07519, https://arxiv.org/abs/1905.07519, DOI:
   https://doi.org/10.1016/j.cma.2019.112744. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Global-Local Quadrilateral Mesh Refinement, Predictor–Corrector Loop, and `Q_1` FEM

Formalization of the structured 2D quadrilateral finite-element partition, four-edge element
topology, fictitious/coupling interface identification (`\label{inter1}`), predictor–corrector
adaptive refinement algorithms (Algorithms 2 and 3) with well-founded termination, threshold
monotonicity, bilinear `Q_1` shape functions, gradients, and global-to-local interpolation
(`\label{inter3}`), and signed Boolean interface projection matrices
(Appendix A, `\label{bool_map}`).

## Main declarations

- **Quadrilateral mesh & interface topology**: `Papers.arxiv_1905_07519.QuadEdge`,
  `Papers.arxiv_1905_07519.quadEdgeEquiv`, `Papers.arxiv_1905_07519.instFintypeQuadEdge`,
  `Papers.arxiv_1905_07519.elemEdge`, `Papers.arxiv_1905_07519.elemEdges`,
  `Papers.arxiv_1905_07519.incidentElems`, `Papers.arxiv_1905_07519.elemEdge_injective`,
  `Papers.arxiv_1905_07519.card_incidentElems_le_two`,
  `Papers.arxiv_1905_07519.fictitiousInterface`,
  `Papers.arxiv_1905_07519.mem_fictitiousInterface_iff`,
  `Papers.arxiv_1905_07519.fictitiousInterface_union_of_disjoint`,
  `Papers.arxiv_1905_07519.couplingInterface`, `Papers.arxiv_1905_07519.couplingInterface_univ`.
- **Predictor–corrector adaptive refinement**: `Papers.arxiv_1905_07519.needsRefinement`,
  `Papers.arxiv_1905_07519.exists_point_lt_iff_needsRefinement`,
  `Papers.arxiv_1905_07519.markedElements`, `Papers.arxiv_1905_07519.predictorStep`,
  `Papers.arxiv_1905_07519.subset_predictorStep`,
  `Papers.arxiv_1905_07519.disjoint_markedElements`,
  `Papers.arxiv_1905_07519.needsRefinement_iff_markedElements_nonempty`,
  `Papers.arxiv_1905_07519.card_lt_card_predictorStep`,
  `Papers.arxiv_1905_07519.predictorCorrectorRun`,
  `Papers.arxiv_1905_07519.subset_predictorCorrectorRun`,
  `Papers.arxiv_1905_07519.not_needsRefinement_predictorCorrectorRun`,
  `Papers.arxiv_1905_07519.markedElements_mono_tol`,
  `Papers.arxiv_1905_07519.card_predictorStep_mono_tol`,
  `Papers.arxiv_1905_07519.card_predictorStep_strict_mono_tol`.
- **Bilinear `Q_1` interpolation, gradients & Boolean projection**:
  `Papers.arxiv_1905_07519.q1RefVertex`, `Papers.arxiv_1905_07519.q1ShapeRef`,
  `Papers.arxiv_1905_07519.q1GradRef`, `Papers.arxiv_1905_07519.sum_q1GradRef`,
  `Papers.arxiv_1905_07519.q1ShapeRef_kronecker`, `Papers.arxiv_1905_07519.sum_q1ShapeRef`,
  `Papers.arxiv_1905_07519.q1ShapeRef_nonneg`, `Papers.arxiv_1905_07519.q1Interp`,
  `Papers.arxiv_1905_07519.q1Interp_vertex`, `Papers.arxiv_1905_07519.q1Interp_bilinear_exact`,
  `Papers.arxiv_1905_07519.q1Interp_bounds`, `Papers.arxiv_1905_07519.q1Interp_edge_conform`,
  `Papers.arxiv_1905_07519.hasDerivAt_q1Interp_fst`,
  `Papers.arxiv_1905_07519.hasDerivAt_q1Interp_snd`,
  `Papers.arxiv_1905_07519.booleanRestriction`,
  `Papers.arxiv_1905_07519.booleanRestriction_mulVec`,
  `Papers.arxiv_1905_07519.booleanRestriction_mul_transpose`,
  `Papers.arxiv_1905_07519.surjective_booleanRestriction_mulVec`.
- **Concrete `3 × 3` adaptive refinement witness**:
  `Papers.arxiv_1905_07519.exists_adaptive_quad_mesh_witness`.

## Source correspondence

Formalizes Section 4.1–4.3, Appendix A, and Section 5.1 threshold monotonicity of
`arXiv:1905.07519`:
- `sec4.tex` Section 4.1 (`\label{alg_1}`, `\label{inter1}`, `\label{inter3}`): quadrilateral
  element edge topology, fictitious/coupling interface characterization, predictor step marking,
  and bilinear `Q_1` global-to-local interpolation.
- `sec4.tex` Section 4.2–4.3 (`\label{inter4}`–`\label{inter5}`, `\label{alg_2}`): predictor–
  corrector adaptive loop, finite termination, and converged interface threshold guarantee.
- `sec5.tex` Section 5.1 (line 102): threshold monotonicity `TOL_{d_1} ≤ TOL_{d_2}` implying
  `|B_{L,1}| ≤ |B_{L,2}|` (and strict inequality when an edge lies in `[TOL_{d_1}, TOL_{d_2})`).
- `appendixA.tex` (`\label{Discr1}`–`\label{bool_map}`): bilinear `Q_1` shape functions,
  reference gradients, and signed Boolean interface projection matrices `J_G`, `J_L`.

## Formalization notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_1905_07519

/-! ### 1. Structured 2D Quadrilateral Mesh and Interface Topology -/

section QuadMesh

/-- Edges of a structured `nx × ny` quadrilateral mesh: vertical grid segments `(i, j)` for
`i ∈ Fin (nx + 1), j ∈ Fin ny` and horizontal grid segments `(i, j)` for
`i ∈ Fin nx, j ∈ Fin (ny + 1)`. -/
inductive QuadEdge (nx ny : ℕ) : Type
  | vertical (i : Fin (nx + 1)) (j : Fin ny)
  | horizontal (i : Fin nx) (j : Fin (ny + 1))
  deriving DecidableEq

/-- Canonical equivalence `QuadEdge nx ny ≃ (Fin (nx + 1) × Fin ny) ⊕ (Fin nx × Fin (ny + 1))`. -/
def quadEdgeEquiv (nx ny : ℕ) :
    QuadEdge nx ny ≃ (Fin (nx + 1) × Fin ny) ⊕ (Fin nx × Fin (ny + 1)) where
  toFun
    | .vertical i j => Sum.inl (i, j)
    | .horizontal i j => Sum.inr (i, j)
  invFun
    | Sum.inl (i, j) => .vertical i j
    | Sum.inr (i, j) => .horizontal i j
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

/-- `Fintype` instance on `QuadEdge nx ny`. -/
instance instFintypeQuadEdge (nx ny : ℕ) : Fintype (QuadEdge nx ny) :=
  Fintype.ofEquiv _ (quadEdgeEquiv nx ny).symm

/-- The four edges `E^1` (left, `0`), `E^2` (top, `1`), `E^3` (right, `2`), and `E^4` (bottom, `3`)
of quadrilateral element `e = (i, j) ∈ Fin nx × Fin ny`. -/
def elemEdge {nx ny : ℕ} (e : Fin nx × Fin ny) (q : Fin 4) : QuadEdge nx ny :=
  match q with
  | ⟨0, _⟩ => .vertical e.1.castSucc e.2
  | ⟨1, _⟩ => .horizontal e.1 e.2.succ
  | ⟨2, _⟩ => .vertical e.1.succ e.2
  | ⟨3, _⟩ => .horizontal e.1 e.2.castSucc

/-- The finite set of the four boundary edges of quadrilateral element `e`. -/
def elemEdges {nx ny : ℕ} (e : Fin nx × Fin ny) : Finset (QuadEdge nx ny) :=
  Finset.univ.image (elemEdge e)

/-- The finite set of global quadrilateral elements incident to edge `E`. -/
def incidentElems {nx ny : ℕ} (E : QuadEdge nx ny) : Finset (Fin nx × Fin ny) :=
  Finset.univ.filter fun e ↦ E ∈ elemEdges e

theorem mem_elemEdges_iff {nx ny : ℕ} {e : Fin nx × Fin ny} {E : QuadEdge nx ny} :
    E ∈ elemEdges e ↔ ∃ q : Fin 4, elemEdge e q = E := by
  simp [elemEdges]

theorem mem_incidentElems_iff {nx ny : ℕ} {e : Fin nx × Fin ny} {E : QuadEdge nx ny} :
    e ∈ incidentElems E ↔ E ∈ elemEdges e := by
  simp [incidentElems]

/-- The four edges of every quadrilateral element are pairwise distinct. -/
theorem elemEdge_injective {nx ny : ℕ} (e : Fin nx × Fin ny) :
    Function.Injective (elemEdge e) := by
  intro q₁ q₂ h
  fin_cases q₁ <;> fin_cases q₂ <;>
    simp only [elemEdge, QuadEdge.vertical.injEq, QuadEdge.horizontal.injEq, reduceCtorEq] at h
  · rfl
  · exact absurd (congrArg Fin.val h.1) (Nat.ne_of_lt (Nat.lt_succ_self e.1.val))
  · rfl
  · exact absurd (congrArg Fin.val h.2) (Nat.ne_of_gt (Nat.lt_succ_self e.2.val))
  · exact absurd (congrArg Fin.val h.1) (Nat.ne_of_gt (Nat.lt_succ_self e.1.val))
  · rfl
  · exact absurd (congrArg Fin.val h.2) (Nat.ne_of_lt (Nat.lt_succ_self e.2.val))
  · rfl

/-- Every quadrilateral element has exactly 4 boundary edges. -/
@[simp]
theorem card_elemEdges {nx ny : ℕ} (e : Fin nx × Fin ny) : (elemEdges e).card = 4 := by
  rw [elemEdges, Finset.card_image_of_injective _ (elemEdge_injective e), Finset.card_fin]

/-- Characterization of incident elements to a vertical grid edge `(i, j)`. -/
theorem mem_incidentElems_vertical {nx ny : ℕ} (i : Fin (nx + 1)) (j : Fin ny)
    (e : Fin nx × Fin ny) :
    e ∈ incidentElems (QuadEdge.vertical i j) ↔
      e.2 = j ∧ (e.1.val = i.val ∨ e.1.val + 1 = i.val) := by
  rw [mem_incidentElems_iff, mem_elemEdges_iff]
  constructor
  · rintro ⟨q, hq⟩
    fin_cases q <;>
      simp only [elemEdge, QuadEdge.vertical.injEq, reduceCtorEq] at hq
    · exact ⟨hq.2, Or.inl (congrArg Fin.val hq.1)⟩
    · exact ⟨hq.2, Or.inr (congrArg Fin.val hq.1)⟩
  · rintro ⟨h2, h1 | h1⟩
    · refine ⟨0, ?_⟩
      simp only [elemEdge, QuadEdge.vertical.injEq]
      exact ⟨Fin.ext h1, h2⟩
    · refine ⟨2, ?_⟩
      simp only [elemEdge, QuadEdge.vertical.injEq]
      exact ⟨Fin.ext h1, h2⟩

/-- Characterization of incident elements to a horizontal grid edge `(i, j)`. -/
theorem mem_incidentElems_horizontal {nx ny : ℕ} (i : Fin nx) (j : Fin (ny + 1))
    (e : Fin nx × Fin ny) :
    e ∈ incidentElems (QuadEdge.horizontal i j) ↔
      e.1 = i ∧ (e.2.val = j.val ∨ e.2.val + 1 = j.val) := by
  rw [mem_incidentElems_iff, mem_elemEdges_iff]
  constructor
  · rintro ⟨q, hq⟩
    fin_cases q <;>
      simp only [elemEdge, QuadEdge.horizontal.injEq, reduceCtorEq] at hq
    · exact ⟨hq.1, Or.inr (congrArg Fin.val hq.2)⟩
    · exact ⟨hq.1, Or.inl (congrArg Fin.val hq.2)⟩
  · rintro ⟨h1, h2 | h2⟩
    · refine ⟨3, ?_⟩
      simp only [elemEdge, QuadEdge.horizontal.injEq]
      exact ⟨h1, Fin.ext h2⟩
    · refine ⟨1, ?_⟩
      simp only [elemEdge, QuadEdge.horizontal.injEq]
      exact ⟨h1, Fin.ext h2⟩

/-- Every edge of a structured quadrilateral mesh is incident to at most 2 elements. -/
theorem card_incidentElems_le_two {nx ny : ℕ} (E : QuadEdge nx ny) :
    (incidentElems E).card ≤ 2 := by
  cases E with
  | vertical i j =>
    have hsub : incidentElems (QuadEdge.vertical i j) ⊆
        (if hi : i.val < nx then {((⟨i.val, hi⟩ : Fin nx), j)} else ∅) ∪
        (if hi : 0 < i.val then {((⟨i.val - 1, by omega⟩ : Fin nx), j)} else ∅) := by
      intro e he
      rw [mem_incidentElems_vertical] at he
      rcases he with ⟨hj, h1 | h1⟩
      · refine Finset.mem_union_left _ ?_
        split_ifs with hi
        · exact Finset.mem_singleton.mpr (Prod.ext (Fin.ext h1) hj)
        · exact absurd (h1 ▸ e.1.isLt) hi
      · refine Finset.mem_union_right _ ?_
        split_ifs with hi
        · exact Finset.mem_singleton.mpr (Prod.ext (Fin.ext (by dsimp; omega)) hj)
        · exfalso; omega
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have h1 : (if hi : i.val < nx then ({((⟨i.val, hi⟩ : Fin nx), j)} :
        Finset (Fin nx × Fin ny)) else ∅).card ≤ 1 := by split_ifs <;> simp
    have h2 : (if hi : 0 < i.val then ({((⟨i.val - 1, by omega⟩ : Fin nx), j)} :
        Finset (Fin nx × Fin ny)) else ∅).card ≤ 1 := by split_ifs <;> simp
    omega
  | horizontal i j =>
    have hsub : incidentElems (QuadEdge.horizontal i j) ⊆
        (if hj : j.val < ny then {(i, (⟨j.val, hj⟩ : Fin ny))} else ∅) ∪
        (if hj : 0 < j.val then {(i, (⟨j.val - 1, by omega⟩ : Fin ny))} else ∅) := by
      intro e he
      rw [mem_incidentElems_horizontal] at he
      rcases he with ⟨hi, h2 | h2⟩
      · refine Finset.mem_union_left _ ?_
        split_ifs with hj
        · exact Finset.mem_singleton.mpr (Prod.ext hi (Fin.ext h2))
        · exact absurd (h2 ▸ e.2.isLt) hj
      · refine Finset.mem_union_right _ ?_
        split_ifs with hj
        · exact Finset.mem_singleton.mpr (Prod.ext hi (Fin.ext (by dsimp; omega)))
        · exfalso; omega
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have h1 : (if hj : j.val < ny then ({(i, (⟨j.val, hj⟩ : Fin ny))} :
        Finset (Fin nx × Fin ny)) else ∅).card ≤ 1 := by split_ifs <;> simp
    have h2 : (if hj : 0 < j.val then ({(i, (⟨j.val - 1, by omega⟩ : Fin ny))} :
        Finset (Fin nx × Fin ny)) else ∅).card ≤ 1 := by split_ifs <;> simp
    omega

/-- The boundary/fictitious interface `Γ_F` of a subset `B_F` of global elements: edges belonging
to exactly one element in `B_F` (not shared between two distinct elements of `B_F`). -/
def fictitiousInterface {nx ny : ℕ} (BF : Finset (Fin nx × Fin ny)) : Finset (QuadEdge nx ny) :=
  Finset.univ.filter fun E ↦ (incidentElems E ∩ BF).card = 1

/-- The active Global-Local coupling interface `Γ_C ⊆ Γ_F`: edges belonging to exactly one element
in `B_F` and one complementary element in `B_G \ B_F` (interior mesh edges separating `B_F` from
`B_C`). -/
def couplingInterface {nx ny : ℕ} (BF : Finset (Fin nx × Fin ny)) : Finset (QuadEdge nx ny) :=
  (fictitiousInterface BF).filter fun E ↦ (incidentElems E).card = 2

/-- Characterization of `Γ_F`: an edge lies on `fictitiousInterface BF` iff it belongs to at least
one element of `B_F` and is not shared by any two distinct elements of `B_F`. -/
theorem mem_fictitiousInterface_iff {nx ny : ℕ} {BF : Finset (Fin nx × Fin ny)}
    {E : QuadEdge nx ny} :
    E ∈ fictitiousInterface BF ↔
      (∃ e ∈ BF, E ∈ elemEdges e) ∧
        ∀ e₁ ∈ BF, ∀ e₂ ∈ BF, E ∈ elemEdges e₁ → E ∈ elemEdges e₂ → e₁ = e₂ := by
  simp only [fictitiousInterface, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_eq_one]
  constructor
  · rintro ⟨e, he⟩
    have hmem : e ∈ incidentElems E ∩ BF := he ▸ Finset.mem_singleton_self e
    rw [Finset.mem_inter, mem_incidentElems_iff] at hmem
    refine ⟨⟨e, hmem.2, hmem.1⟩, fun e₁ h1 e₂ h2 he1 he2 ↦ ?_⟩
    have hm1 : e₁ ∈ incidentElems E ∩ BF :=
      Finset.mem_inter.mpr ⟨(mem_incidentElems_iff).mpr he1, h1⟩
    have hm2 : e₂ ∈ incidentElems E ∩ BF :=
      Finset.mem_inter.mpr ⟨(mem_incidentElems_iff).mpr he2, h2⟩
    rw [he, Finset.mem_singleton] at hm1 hm2
    exact hm1.trans hm2.symm
  · rintro ⟨⟨e, heBF, heE⟩, huniq⟩
    refine ⟨e, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_inter.mpr ⟨(mem_incidentElems_iff).mpr heE, heBF⟩
    · intro x hx
      rw [Finset.mem_inter, mem_incidentElems_iff] at hx
      exact huniq x hx.2 e heBF hx.1 heE

@[simp]
theorem fictitiousInterface_empty {nx ny : ℕ} :
    fictitiousInterface (∅ : Finset (Fin nx × Fin ny)) = ∅ := by
  ext E; simp [fictitiousInterface]

/-- For a single element `{e}`, `fictitiousInterface {e}` is exactly its four edges. -/
theorem fictitiousInterface_singleton {nx ny : ℕ} (e : Fin nx × Fin ny) :
    fictitiousInterface ({e} : Finset (Fin nx × Fin ny)) = elemEdges e := by
  ext E
  rw [mem_fictitiousInterface_iff]
  constructor
  · rintro ⟨⟨e', he', hE⟩, _⟩
    rw [Finset.mem_singleton] at he'
    exact he' ▸ hE
  · intro hE
    refine ⟨⟨e, Finset.mem_singleton_self e, hE⟩, fun e₁ h1 e₂ h2 _ _ ↦ ?_⟩
    rw [Finset.mem_singleton] at h1 h2
    exact h1.trans h2.symm

/-- Disjoint union interface formula: when new adapted elements `B_adapt` disjoint from `B_F` are
merged into `B_F`, the updated interface `Γ(B_F ∪ B_adapt)` is the symmetric difference
`Γ(B_F) Δ Γ(B_adapt)` (shared edges become interior and cancel out). -/
theorem fictitiousInterface_union_of_disjoint {nx ny : ℕ}
    {BF Badapt : Finset (Fin nx × Fin ny)} (hDisj : Disjoint BF Badapt) :
    fictitiousInterface (BF ∪ Badapt) =
      symmDiff (fictitiousInterface BF) (fictitiousInterface Badapt) := by
  ext E
  have hDisjI : Disjoint (incidentElems E ∩ BF) (incidentElems E ∩ Badapt) :=
    hDisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hCard : (incidentElems E ∩ (BF ∪ Badapt)).card =
      (incidentElems E ∩ BF).card + (incidentElems E ∩ Badapt).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hDisjI]
  have hLe2 : (incidentElems E ∩ (BF ∪ Badapt)).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_incidentElems_le_two E)
  simp only [fictitiousInterface, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- When `B_F` covers the entire global mesh `Finset.univ`, the coupling interface is empty. -/
@[simp]
theorem couplingInterface_univ {nx ny : ℕ} :
    couplingInterface (Finset.univ : Finset (Fin nx × Fin ny)) = ∅ := by
  ext E
  simp only [couplingInterface, fictitiousInterface, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.inter_univ, Finset.notMem_empty, iff_false]
  omega

/-- Every edge on `couplingInterface BF` has a unique complementary element outside `B_F`. -/
theorem exists_complementary_elem_of_mem_couplingInterface {nx ny : ℕ}
    {BF : Finset (Fin nx × Fin ny)} {E : QuadEdge nx ny} (hE : E ∈ couplingInterface BF) :
    ∃ e : Fin nx × Fin ny, e ∉ BF ∧ E ∈ elemEdges e := by
  simp only [couplingInterface, fictitiousInterface, Finset.mem_filter, Finset.mem_univ,
    true_and] at hE
  have hsdiff : (incidentElems E \ BF).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter (incidentElems E) BF
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (incidentElems E \ BF).card)
  rw [Finset.mem_sdiff, mem_incidentElems_iff] at he
  exact ⟨e, he.2, he.1⟩

end QuadMesh

/-! ### 2. Predictor–Corrector Adaptive Refinement Loop, Termination, and Monotonicity -/

section PredictorCorrector

/-- Checking criterion (Algorithm 2, step 1): there exists an active coupling interface edge whose
projected local phase-field minimum falls strictly below `tolD`. -/
def needsRefinement {nx ny : ℕ} (BF : Finset (Fin nx × Fin ny))
    (edgeMinD : QuadEdge nx ny → ℝ) (tolD : ℝ) : Prop :=
  ∃ E ∈ couplingInterface BF, edgeMinD E < tolD

/-- Marked global elements `B_G^{adapt}` selected for refinement in Algorithm 2: elements outside
`B_F` sharing at least one coupling interface edge with `d_L < tolD`. -/
noncomputable def markedElements {nx ny : ℕ} (BF : Finset (Fin nx × Fin ny))
    (edgeMinD : QuadEdge nx ny → ℝ) (tolD : ℝ) : Finset (Fin nx × Fin ny) := by
  classical
  exact Finset.univ.filter fun e ↦
    e ∉ BF ∧ ∃ E ∈ couplingInterface BF, edgeMinD E < tolD ∧ E ∈ elemEdges e

/-- One predictor update `B_F^{new} = B_F^{old} ∪ B_F^{adapt}`. -/
noncomputable def predictorStep {nx ny : ℕ} (BF : Finset (Fin nx × Fin ny))
    (edgeMinD : QuadEdge nx ny → ℝ) (tolD : ℝ) : Finset (Fin nx × Fin ny) :=
  BF ∪ markedElements BF edgeMinD tolD

theorem subset_predictorStep {nx ny : ℕ} (BF : Finset (Fin nx × Fin ny))
    (edgeMinD : QuadEdge nx ny → ℝ) (tolD : ℝ) :
    BF ⊆ predictorStep BF edgeMinD tolD :=
  Finset.subset_union_left

theorem disjoint_markedElements {nx ny : ℕ} (BF : Finset (Fin nx × Fin ny))
    (edgeMinD : QuadEdge nx ny → ℝ) (tolD : ℝ) :
    Disjoint BF (markedElements BF edgeMinD tolD) := by
  classical
  rw [Finset.disjoint_left]
  intro e heBF heM
  simp only [markedElements, Finset.mem_filter, Finset.mem_univ, true_and] at heM
  exact heM.1 heBF

/-- Exact equivalence between the Algorithm 2 checking criterion and nonemptiness of `B_G^{adapt}`.
-/
theorem needsRefinement_iff_markedElements_nonempty {nx ny : ℕ} (BF : Finset (Fin nx × Fin ny))
    (edgeMinD : QuadEdge nx ny → ℝ) (tolD : ℝ) :
    needsRefinement BF edgeMinD tolD ↔ (markedElements BF edgeMinD tolD).Nonempty := by
  classical
  constructor
  · rintro ⟨E, hEcoup, hlt⟩
    obtain ⟨e, heNot, heEdge⟩ := exists_complementary_elem_of_mem_couplingInterface hEcoup
    refine ⟨e, ?_⟩
    simp only [markedElements, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨heNot, E, hEcoup, hlt, heEdge⟩
  · rintro ⟨e, heM⟩
    simp only [markedElements, Finset.mem_filter, Finset.mem_univ, true_and] at heM
    obtain ⟨_, E, hEcoup, hlt, _⟩ := heM
    exact ⟨E, hEcoup, hlt⟩

/-- Strict cardinality growth of the fictitious/local domain whenever the checking criterion is
satisfied. -/
theorem card_lt_card_predictorStep {nx ny : ℕ} {BF : Finset (Fin nx × Fin ny)}
    {edgeMinD : QuadEdge nx ny → ℝ} {tolD : ℝ}
    (hNeed : needsRefinement BF edgeMinD tolD) :
    BF.card < (predictorStep BF edgeMinD tolD).card := by
  rw [predictorStep, Finset.card_union_of_disjoint (disjoint_markedElements BF edgeMinD tolD)]
  have hpos : 0 < (markedElements BF edgeMinD tolD).card :=
    Finset.card_pos.mpr ((needsRefinement_iff_markedElements_nonempty BF edgeMinD tolD).mp hNeed)
  omega

/-- Threshold monotonicity (Section 5.1): increasing `tolD` can only enlarge the set of marked
elements. -/
theorem markedElements_mono_tol {nx ny : ℕ} (BF : Finset (Fin nx × Fin ny))
    (edgeMinD : QuadEdge nx ny → ℝ) {tolD₁ tolD₂ : ℝ} (hTol : tolD₁ ≤ tolD₂) :
    markedElements BF edgeMinD tolD₁ ⊆ markedElements BF edgeMinD tolD₂ := by
  classical
  intro e he
  simp only [markedElements, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  obtain ⟨heNot, E, hEcoup, hlt, heEdge⟩ := he
  exact ⟨heNot, E, hEcoup, lt_of_lt_of_le hlt hTol, heEdge⟩

/-- Threshold cardinality monotonicity (Section 5.1): if `TOL_{d_1} ≤ TOL_{d_2}`, then
`|B_F^{new}(TOL_{d_1})| ≤ |B_F^{new}(TOL_{d_2})|`. -/
theorem card_predictorStep_mono_tol {nx ny : ℕ} (BF : Finset (Fin nx × Fin ny))
    (edgeMinD : QuadEdge nx ny → ℝ) {tolD₁ tolD₂ : ℝ} (hTol : tolD₁ ≤ tolD₂) :
    (predictorStep BF edgeMinD tolD₁).card ≤ (predictorStep BF edgeMinD tolD₂).card :=
  Finset.card_le_card (Finset.union_subset_union_right (markedElements_mono_tol BF edgeMinD hTol))

/-- Pointwise interface threshold equivalence (Algorithm 2, step 1): there exists an interface
point on some coupling edge `E ∈ Γ_C` with `d_L(x) < TOL_d` iff the edge-wise minimum phase-field
satisfies `needsRefinement`. -/
theorem exists_point_lt_iff_needsRefinement {nx ny : ℕ} {α : Type*}
    (BF : Finset (Fin nx × Fin ny)) (onEdge : QuadEdge nx ny → Finset α)
    (hNE : ∀ E, (onEdge E).Nonempty) (dL : α → ℝ) (tolD : ℝ) :
    (∃ E ∈ couplingInterface BF, ∃ x ∈ onEdge E, dL x < tolD) ↔
      needsRefinement BF (fun E ↦ (onEdge E).inf' (hNE E) dL) tolD := by
  simp only [needsRefinement, Finset.inf'_lt_iff]

/-- Strict threshold monotonicity (Section 5.1): if `TOL_{d_1} ≤ TOL_{d_2}` and the higher threshold
activates an edge `E ∈ Γ_C` whose complementary element `e ∉ B_F` is not adjacent to any coupling
edge below `TOL_{d_1}`, then `|B_F^{new}(TOL_{d_1})| < |B_F^{new}(TOL_{d_2})|`. -/
theorem card_predictorStep_strict_mono_tol {nx ny : ℕ} (BF : Finset (Fin nx × Fin ny))
    (edgeMinD : QuadEdge nx ny → ℝ) {tolD₁ tolD₂ : ℝ} (hTol : tolD₁ ≤ tolD₂)
    (hStrict : ∃ E ∈ couplingInterface BF, edgeMinD E < tolD₂ ∧
      ∃ e ∈ incidentElems E, e ∉ BF ∧
        ∀ E' ∈ couplingInterface BF, E' ∈ elemEdges e → tolD₁ ≤ edgeMinD E') :
    (predictorStep BF edgeMinD tolD₁).card < (predictorStep BF edgeMinD tolD₂).card := by
  classical
  have hSub : predictorStep BF edgeMinD tolD₁ ⊆ predictorStep BF edgeMinD tolD₂ :=
    Finset.union_subset_union_right (markedElements_mono_tol BF edgeMinD hTol)
  obtain ⟨E, hEcoup, hlt2, e, heInc, heNotBF, heNo1⟩ := hStrict
  have heElem : E ∈ elemEdges e := (mem_incidentElems_iff).mp heInc
  have heIn2 : e ∈ predictorStep BF edgeMinD tolD₂ := by
    apply Finset.mem_union_right
    simp only [markedElements, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨heNotBF, E, hEcoup, hlt2, heElem⟩
  have heNot1 : e ∉ predictorStep BF edgeMinD tolD₁ := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hBF | hM
    · exact heNotBF hBF
    · simp only [markedElements, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      obtain ⟨_, E', hE'coup, hlt1, heE'⟩ := hM
      exact absurd hlt1 (not_lt.mpr (heNo1 E' hE'coup heE'))
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub, fun hEq ↦ by
    rw [hEq] at heNot1
    exact heNot1 heIn2⟩)

/-- Well-founded predictor–corrector adaptive loop (Algorithm 3): repeatedly evaluates the
Global-Local solver `solveStep BF` and enlarges `BF` via `predictorStep` until no coupling
interface edge violates `d_L < tolD`. Termination is certified by the strict decrease of the
remaining global element count `nx * ny - BF.card`. -/
noncomputable def predictorCorrectorRun {nx ny : ℕ}
    (solveStep : Finset (Fin nx × Fin ny) → QuadEdge nx ny → ℝ) (tolD : ℝ)
    (BF : Finset (Fin nx × Fin ny)) : Finset (Fin nx × Fin ny) := by
  classical
  exact if h : needsRefinement BF (solveStep BF) tolD then
    predictorCorrectorRun solveStep tolD (predictorStep BF (solveStep BF) tolD)
  else
    BF
termination_by Fintype.card (Fin nx × Fin ny) - BF.card
decreasing_by
  have hlt := card_lt_card_predictorStep h
  have hle : (predictorStep BF (solveStep BF) tolD).card ≤ Fintype.card (Fin nx × Fin ny) :=
    Finset.card_le_univ _
  omega

/-- Monotonicity of the predictor–corrector adaptive loop: `B_F ⊆ B_F^{final}`. -/
theorem subset_predictorCorrectorRun {nx ny : ℕ}
    (solveStep : Finset (Fin nx × Fin ny) → QuadEdge nx ny → ℝ) (tolD : ℝ)
    (BF : Finset (Fin nx × Fin ny)) :
    BF ⊆ predictorCorrectorRun solveStep tolD BF := by
  classical
  rw [predictorCorrectorRun]
  split_ifs with h
  · exact (subset_predictorStep BF (solveStep BF) tolD).trans
      (subset_predictorCorrectorRun solveStep tolD (predictorStep BF (solveStep BF) tolD))
  · exact Finset.Subset.rfl
termination_by Fintype.card (Fin nx × Fin ny) - BF.card
decreasing_by
  have hlt := card_lt_card_predictorStep h
  have hle : (predictorStep BF (solveStep BF) tolD).card ≤ Fintype.card (Fin nx × Fin ny) :=
    Finset.card_le_univ _
  omega

/-- Termination correctness of Algorithm 3: upon exiting the predictor–corrector loop, every edge
on the final coupling interface satisfies `tolD ≤ d_L`. -/
theorem not_needsRefinement_predictorCorrectorRun {nx ny : ℕ}
    (solveStep : Finset (Fin nx × Fin ny) → QuadEdge nx ny → ℝ) (tolD : ℝ)
    (BF : Finset (Fin nx × Fin ny)) :
    ¬ needsRefinement (predictorCorrectorRun solveStep tolD BF)
        (solveStep (predictorCorrectorRun solveStep tolD BF)) tolD := by
  classical
  rw [predictorCorrectorRun]
  split_ifs with h
  · exact not_needsRefinement_predictorCorrectorRun solveStep tolD
      (predictorStep BF (solveStep BF) tolD)
  · exact h
termination_by Fintype.card (Fin nx × Fin ny) - BF.card
decreasing_by
  have hlt := card_lt_card_predictorStep h
  have hle : (predictorStep BF (solveStep BF) tolD).card ≤ Fintype.card (Fin nx × Fin ny) :=
    Finset.card_le_univ _
  omega

end PredictorCorrector

/-! ### 3. Bilinear `Q_1` Shape Functions, Interpolation, and Boolean Interface Projection -/

section BilinearQ1AndBooleanProjection

/-- Reference vertices of the unit quadrilateral `[0, 1]²`: `(0,0), (1,0), (1,1), (0,1)`. -/
def q1RefVertex : Fin 4 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (1, 1)
  | ⟨3, _⟩ => (0, 1)

/-- Bilinear `Q_1` nodal shape functions `N_k(ξ, η)` on the reference square `[0, 1]²`. -/
def q1ShapeRef (k : Fin 4) (ξ η : ℝ) : ℝ :=
  match k with
  | ⟨0, _⟩ => (1 - ξ) * (1 - η)
  | ⟨1, _⟩ => ξ * (1 - η)
  | ⟨2, _⟩ => ξ * η
  | ⟨3, _⟩ => (1 - ξ) * η

/-- Reference partial derivatives `∇N_k(ξ, η) = (∂_ξ N_k, ∂_η N_k)` of the bilinear `Q_1` nodal
shape functions (Appendix A, Eq. (A.2)). -/
def q1GradRef (k : Fin 4) (ξ η : ℝ) : ℝ × ℝ :=
  match k with
  | ⟨0, _⟩ => (-(1 - η), -(1 - ξ))
  | ⟨1, _⟩ => (1 - η, -ξ)
  | ⟨2, _⟩ => (η, ξ)
  | ⟨3, _⟩ => (-η, 1 - ξ)

/-- Zero-sum identity for `Q_1` shape-function gradients: `∑_k ∇N_k(ξ, η) = (0, 0)`. -/
theorem sum_q1GradRef (ξ η : ℝ) :
    (∑ k : Fin 4, (q1GradRef k ξ η).1) = 0 ∧ (∑ k : Fin 4, (q1GradRef k ξ η).2) = 0 := by
  constructor <;> · rw [Fin.sum_univ_four]; simp only [q1GradRef]; ring

/-- Kronecker delta property of `Q_1` shape functions at the four reference vertices. -/
theorem q1ShapeRef_kronecker (k j : Fin 4) :
    q1ShapeRef k (q1RefVertex j).1 (q1RefVertex j).2 = if k = j then 1 else 0 := by
  fin_cases k <;> fin_cases j <;> simp [q1ShapeRef, q1RefVertex]

/-- Partition of unity `∑_{k=0}^3 N_k(ξ, η) = 1` everywhere on `ℝ²`. -/
theorem sum_q1ShapeRef (ξ η : ℝ) : ∑ k : Fin 4, q1ShapeRef k ξ η = 1 := by
  rw [Fin.sum_univ_four]
  simp only [q1ShapeRef]
  ring

/-- Nonnegativity of `Q_1` shape functions on the reference square `[0, 1]²`. -/
theorem q1ShapeRef_nonneg (k : Fin 4) {ξ η : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ q1ShapeRef k ξ η := by
  fin_cases k <;> simp only [q1ShapeRef] <;> nlinarith

/-- Bilinear `Q_1` finite-element interpolation operator `π(û)(ξ, η) = ∑_k N_k(ξ, η) û_k`
(`sec4.tex`, `\label{inter3}`). -/
def q1Interp (uHat : Fin 4 → ℝ) (ξ η : ℝ) : ℝ :=
  ∑ k : Fin 4, q1ShapeRef k ξ η * uHat k

theorem q1Interp_add (uHat vHat : Fin 4 → ℝ) (ξ η : ℝ) :
    q1Interp (uHat + vHat) ξ η = q1Interp uHat ξ η + q1Interp vHat ξ η := by
  simp only [q1Interp, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem q1Interp_smul (c : ℝ) (uHat : Fin 4 → ℝ) (ξ η : ℝ) :
    q1Interp (c • uHat) ξ η = c * q1Interp uHat ξ η := by
  simp only [q1Interp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact nodal interpolation at the four vertices of `[0, 1]²`. -/
theorem q1Interp_vertex (uHat : Fin 4 → ℝ) (j : Fin 4) :
    q1Interp uHat (q1RefVertex j).1 (q1RefVertex j).2 = uHat j := by
  simp only [q1Interp, q1ShapeRef_kronecker, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Exact reproduction of every bilinear polynomial `a + b ξ + c η + d ξ η` by `q1Interp`. -/
theorem q1Interp_bilinear_exact (a b c d ξ η : ℝ) :
    q1Interp (fun k ↦ a + b * (q1RefVertex k).1 + c * (q1RefVertex k).2 +
        d * (q1RefVertex k).1 * (q1RefVertex k).2) ξ η =
      a + b * ξ + c * η + d * ξ * η := by
  rw [q1Interp, Fin.sum_univ_four]
  simp only [q1ShapeRef, q1RefVertex]
  ring

/-- Discrete maximum principle for `Q_1` interpolation on `[0, 1]²`: if `m ≤ û_k ≤ M` at all four
corners, then `m ≤ π(û)(ξ, η) ≤ M` throughout `[0, 1]²`. -/
theorem q1Interp_bounds {uHat : Fin 4 → ℝ} {m M ξ η : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hm : ∀ k, m ≤ uHat k) (hM : ∀ k, uHat k ≤ M) :
    m ≤ q1Interp uHat ξ η ∧ q1Interp uHat ξ η ≤ M := by
  have hsum := sum_q1ShapeRef ξ η
  constructor
  · calc m = (∑ k : Fin 4, q1ShapeRef k ξ η) * m := by rw [hsum, one_mul]
      _ = ∑ k : Fin 4, q1ShapeRef k ξ η * m := Finset.sum_mul ..
      _ ≤ ∑ k : Fin 4, q1ShapeRef k ξ η * uHat k :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hm k) (q1ShapeRef_nonneg k hξ0 hξ1 hη0 hη1)
  · calc ∑ k : Fin 4, q1ShapeRef k ξ η * uHat k
        ≤ ∑ k : Fin 4, q1ShapeRef k ξ η * M :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hM k) (q1ShapeRef_nonneg k hξ0 hξ1 hη0 hη1)
      _ = (∑ k : Fin 4, q1ShapeRef k ξ η) * M := (Finset.sum_mul ..).symm
      _ = M := by rw [hsum, one_mul]

/-- `C⁰`-conformity across a shared vertical edge: if the right edge nodal values `(u₁, u₂)` of a
left cell match the left edge nodal values `(v₀, v₃)` of the adjacent right cell, then the two `Q_1`
interpolants agree pointwise along the shared edge `η ∈ ℝ`. -/
theorem q1Interp_edge_conform {uL uR : Fin 4 → ℝ} (hBot : uL 1 = uR 0) (hTop : uL 2 = uR 3)
    (η : ℝ) : q1Interp uL 1 η = q1Interp uR 0 η := by
  rw [q1Interp, q1Interp, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [q1ShapeRef, sub_self, zero_mul, one_mul, sub_zero, zero_add, add_zero, hBot, hTop]

private lemma hasDerivAt_q1ShapeRef_fst (k : Fin 4) (ξ η : ℝ) :
    HasDerivAt (fun x ↦ q1ShapeRef k x η) (q1GradRef k ξ η).1 ξ := by
  fin_cases k
  · have h := ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id ξ)).mul_const (1 - η)
    simpa [q1ShapeRef, q1GradRef] using h
  · have h := (hasDerivAt_id ξ).mul_const (1 - η)
    simpa [q1ShapeRef, q1GradRef] using h
  · have h := (hasDerivAt_id ξ).mul_const η
    simpa [q1ShapeRef, q1GradRef] using h
  · have h := ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id ξ)).mul_const η
    simpa [q1ShapeRef, q1GradRef] using h

private lemma hasDerivAt_q1ShapeRef_snd (k : Fin 4) (ξ η : ℝ) :
    HasDerivAt (fun y ↦ q1ShapeRef k ξ y) (q1GradRef k ξ η).2 η := by
  fin_cases k
  · have h := ((hasDerivAt_const η (1 : ℝ)).sub (hasDerivAt_id η)).const_mul (1 - ξ)
    simpa [q1ShapeRef, q1GradRef] using h
  · have h := ((hasDerivAt_const η (1 : ℝ)).sub (hasDerivAt_id η)).const_mul ξ
    simpa [q1ShapeRef, q1GradRef] using h
  · have h := (hasDerivAt_id η).const_mul ξ
    simpa [q1ShapeRef, q1GradRef] using h
  · have h := (hasDerivAt_id η).const_mul (1 - ξ)
    simpa [q1ShapeRef, q1GradRef] using h

/-- Exact `ξ`-derivative of the `Q_1` interpolant `π(û)` (Appendix A, Eq. (A.2)). -/
theorem hasDerivAt_q1Interp_fst (uHat : Fin 4 → ℝ) (ξ η : ℝ) :
    HasDerivAt (fun x ↦ q1Interp uHat x η) (∑ k : Fin 4, (q1GradRef k ξ η).1 * uHat k) ξ := by
  have hTerm : ∀ k ∈ (Finset.univ : Finset (Fin 4)),
      HasDerivAt (fun x ↦ q1ShapeRef k x η * uHat k) ((q1GradRef k ξ η).1 * uHat k) ξ :=
    fun k _ ↦ (hasDerivAt_q1ShapeRef_fst k ξ η).mul_const (uHat k)
  simpa only [q1Interp, Finset.sum_fn] using HasDerivAt.fun_sum hTerm

/-- Exact `η`-derivative of the `Q_1` interpolant `π(û)` (Appendix A, Eq. (A.2)). -/
theorem hasDerivAt_q1Interp_snd (uHat : Fin 4 → ℝ) (ξ η : ℝ) :
    HasDerivAt (fun y ↦ q1Interp uHat ξ y) (∑ k : Fin 4, (q1GradRef k ξ η).2 * uHat k) η := by
  have hTerm : ∀ k ∈ (Finset.univ : Finset (Fin 4)),
      HasDerivAt (fun y ↦ q1ShapeRef k ξ y * uHat k) ((q1GradRef k ξ η).2 * uHat k) η :=
    fun k _ ↦ (hasDerivAt_q1ShapeRef_snd k ξ η).mul_const (uHat k)
  simpa only [q1Interp, Finset.sum_fn] using HasDerivAt.fun_sum hTerm

/-- Signed Boolean interface restriction matrix `J : Matrix (Fin M) (Fin N) ℝ` selecting interface
nodes indexed by `ι : Fin M → Fin N` (Appendix A, Eq. (A.5)). -/
def booleanRestriction {M N : ℕ} (ι : Fin M → Fin N) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if ι i = j then 1 else 0

/-- Matrix-vector action of `booleanRestriction ι` extracts the interface nodal vector `û_b = J û`.
-/
theorem booleanRestriction_mulVec {M N : ℕ} (ι : Fin M → Fin N) (u : Fin N → ℝ) :
    (booleanRestriction ι).mulVec u = u ∘ ι := by
  ext i
  simp [booleanRestriction, mulVec, dotProduct]

/-- For an injective interface index map `ι`, `J * Jᵀ = I` (orthonormal rows / full row rank). -/
theorem booleanRestriction_mul_transpose {M N : ℕ} {ι : Fin M → Fin N}
    (hι : Function.Injective ι) :
    booleanRestriction ι * (booleanRestriction ι)ᵀ = (1 : Matrix (Fin M) (Fin M) ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, booleanRestriction, transpose_apply, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : ι i ≠ ι j := fun h ↦ hij (hι h)
    simp [hij, hne]

/-- For an injective interface index map `ι`, the Boolean projection `J` is surjective. -/
theorem surjective_booleanRestriction_mulVec {M N : ℕ} {ι : Fin M → Fin N}
    (hι : Function.Injective ι) :
    Function.Surjective (booleanRestriction ι).mulVec := by
  intro y
  refine ⟨(booleanRestriction ι)ᵀ.mulVec y, ?_⟩
  rw [mulVec_mulVec, booleanRestriction_mul_transpose hι, one_mulVec]

end BilinearQ1AndBooleanProjection

/-! ### 4. Concrete `3 × 3` Adaptive Quadrilateral Mesh Witness -/

section AdaptiveWitness

/-- Concrete `3 × 3` quadrilateral mesh witness starting from the center element `{(1, 1)}`:
when the right edge drops below `tolD = 0.85`, one predictor step marks exactly `(2, 1)`, merges
it into `{(1, 1), (2, 1)}` with updated interface cardinality `6` (the shared edge cancels), and
terminates in one corrector iteration. -/
theorem exists_adaptive_quad_mesh_witness :
    let e0 : Fin 3 × Fin 3 := (1, 1)
    let eR : Fin 3 × Fin 3 := (2, 1)
    let BF0 : Finset (Fin 3 × Fin 3) := {e0}
    let edgeR : QuadEdge 3 3 := elemEdge e0 2
    let solveStep : Finset (Fin 3 × Fin 3) → QuadEdge 3 3 → ℝ :=
      fun _ E ↦ if E = edgeR then 0.5 else 0.95
    (fictitiousInterface BF0).card = 4 ∧
    predictorStep BF0 (solveStep BF0) 0.85 = {e0, eR} ∧
    (fictitiousInterface {e0, eR}).card = 6 ∧
    predictorCorrectorRun solveStep 0.85 BF0 = {e0, eR} := by
  classical
  dsimp only
  let e0 : Fin 3 × Fin 3 := (1, 1)
  let eR : Fin 3 × Fin 3 := (2, 1)
  let BF0 : Finset (Fin 3 × Fin 3) := {e0}
  let edgeR : QuadEdge 3 3 := elemEdge e0 2
  let solveStep : Finset (Fin 3 × Fin 3) → QuadEdge 3 3 → ℝ :=
    fun _ E ↦ if E = edgeR then 0.5 else 0.95
  have hNe : e0 ≠ eR := by
    intro h
    have h0 := congrArg (fun p : Fin 3 × Fin 3 ↦ p.1.val) h
    norm_num [e0, eR] at h0
  have hInc : incidentElems edgeR = {e0, eR} := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    change _ ∈ incidentElems (QuadEdge.vertical ⟨2, by omega⟩ ⟨1, by omega⟩) ↔ _
    rw [mem_incidentElems_vertical]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    change (b = 1 ∧ (a = 2 ∨ a + 1 = 2)) ↔ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 1)
    omega
  have hBF0 : fictitiousInterface BF0 = elemEdges e0 := fictitiousInterface_singleton e0
  have hCard0 : (fictitiousInterface BF0).card = 4 := by
    rw [hBF0, card_elemEdges]
  have hEdgeRCoup : edgeR ∈ couplingInterface BF0 := by
    rw [couplingInterface, Finset.mem_filter, hBF0]
    exact ⟨mem_elemEdges_iff.mpr ⟨2, rfl⟩, by rw [hInc, Finset.card_pair hNe]⟩
  have hEdgeRER : edgeR ∈ elemEdges eR := by
    refine mem_elemEdges_iff.mpr ⟨0, ?_⟩
    simp [edgeR, elemEdge, e0, eR]
  have hMarked : markedElements BF0 (solveStep BF0) 0.85 = {eR} := by
    ext e
    simp only [markedElements, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨heNot, E, _, hlt, heEdge⟩
      have hEq : E = edgeR := by
        by_contra hne
        simp only [solveStep, hne, ite_false] at hlt
        linarith
      subst hEq
      have hIn : e ∈ incidentElems edgeR := (mem_incidentElems_iff).mpr heEdge
      rw [hInc, Finset.mem_insert, Finset.mem_singleton] at hIn
      rcases hIn with rfl | rfl
      · exact absurd (Finset.mem_singleton_self e0) heNot
      · rfl
    · rintro rfl
      exact ⟨Finset.notMem_singleton.mpr hNe.symm, edgeR, hEdgeRCoup,
        by simp only [solveStep, ↓reduceIte]; norm_num, hEdgeRER⟩
  have hPred : predictorStep BF0 (solveStep BF0) 0.85 = {e0, eR} := by
    rw [predictorStep, hMarked]
    ext x; simp [BF0]
  have hDisj : Disjoint ({e0} : Finset (Fin 3 × Fin 3)) {eR} := Finset.disjoint_singleton.mpr hNe
  have hUnion : ({e0, eR} : Finset (Fin 3 × Fin 3)) = {e0} ∪ {eR} := by ext x; simp
  have hInter : elemEdges e0 ∩ elemEdges eR = {edgeR} := by
    ext E
    simp only [Finset.mem_inter, mem_elemEdges_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨q₁, rfl⟩, ⟨q₂, hq⟩⟩
      fin_cases q₁ <;> fin_cases q₂ <;>
        simp only [elemEdge, e0, eR, QuadEdge.vertical.injEq, QuadEdge.horizontal.injEq,
          reduceCtorEq, Fin.ext_iff] at hq
      all_goals try (rcases hq with ⟨h1, h2⟩; exfalso; revert h1 h2; decide)
      rfl
    · rintro rfl
      exact ⟨⟨2, rfl⟩, (mem_elemEdges_iff.mp hEdgeRER)⟩
  have hCard1 : (fictitiousInterface ({e0, eR} : Finset (Fin 3 × Fin 3))).card = 6 := by
    rw [hUnion, fictitiousInterface_union_of_disjoint hDisj, fictitiousInterface_singleton,
      fictitiousInterface_singleton]
    have hSymm : (symmDiff (elemEdges e0) (elemEdges eR)).card +
        2 * (elemEdges e0 ∩ elemEdges eR).card =
        (elemEdges e0).card + (elemEdges eR).card := by
      have h1 := Finset.card_sdiff_add_card_inter (elemEdges e0) (elemEdges eR)
      have h2 := Finset.card_sdiff_add_card_inter (elemEdges eR) (elemEdges e0)
      have h3 : Disjoint (elemEdges e0 \ elemEdges eR) (elemEdges eR \ elemEdges e0) :=
        Finset.disjoint_left.mpr fun _ hx hy ↦
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
      rw [symmDiff_def, Finset.card_union_of_disjoint h3]
      rw [Finset.inter_comm (elemEdges eR) (elemEdges e0)] at h2
      omega
    rw [card_elemEdges, card_elemEdges, hInter, Finset.card_singleton] at hSymm
    omega
  have hNeed0 : needsRefinement BF0 (solveStep BF0) 0.85 :=
    ⟨edgeR, hEdgeRCoup, by simp only [solveStep, ↓reduceIte]; norm_num⟩
  have hNotNeed1 : ¬ needsRefinement ({e0, eR} : Finset (Fin 3 × Fin 3))
      (solveStep {e0, eR}) 0.85 := by
    rintro ⟨E, hEcoup, hlt⟩
    have hEq : E = edgeR := by
      by_contra hne
      simp only [solveStep, hne, ite_false] at hlt
      linarith
    subst hEq
    have hIn : edgeR ∈ fictitiousInterface ({e0, eR} : Finset (Fin 3 × Fin 3)) :=
      (Finset.mem_filter.mp hEcoup).1
    have hNotIn : edgeR ∉ fictitiousInterface ({e0, eR} : Finset (Fin 3 × Fin 3)) := by
      rw [hUnion, fictitiousInterface_union_of_disjoint hDisj, fictitiousInterface_singleton,
        fictitiousInterface_singleton, Finset.mem_symmDiff]
      have h1 : edgeR ∈ elemEdges e0 := mem_elemEdges_iff.mpr ⟨2, rfl⟩
      simp [h1, hEdgeRER]
    exact hNotIn hIn
  have hRun : predictorCorrectorRun solveStep 0.85 BF0 = {e0, eR} := by
    rw [predictorCorrectorRun]
    split_ifs
    rw [hPred, predictorCorrectorRun]
    split_ifs
    rfl
  exact ⟨hCard0, hPred, hCard1, hRun⟩

end AdaptiveWitness

end Papers.arxiv_1905_07519
