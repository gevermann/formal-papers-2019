module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Bonini, Conor Carroll, Uyen Dinh,
   Sydney Dye, Joshua Frederick, Erin Pearse, "Condensed Ricci Curvature of Complete and Strongly
   Regular Graphs", arXiv:1907.06733 (arXiv:1907.06733v1; Involve 13 (2020) 559-576, DOI
   https://doi.org/10.2140/involve.2020.13.559), https://arxiv.org/abs/1907.06733v1. Original paper
   copyright (c) 2019 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_1907_06733.NormalizedSpectrum
public import Papers.arxiv_1907_06733.Transport

import Papers.arxiv_1907_06733.SpectralRigidity

/-!
# Condensed Ricci Curvature and Spectral Rigidity of Complete Graphs

Formalization under standard Lean axioms of the graph Lichnerowicz theorem for `condensedRicci`,
the explicit transport-plan lower bound and Kantorovich-potential upper bound on complete graphs,
the complete-graph rigidity theorem, and concrete intended-domain witnesses on $K_4$ and $C_4$ from
Section 1 and Section 3 of Bonini, Carroll,
Dinh, Dye, Frederick, and Pearse, *Condensed Ricci Curvature of Complete and Strongly Regular
Graphs* (`arXiv:1907.06733v1`):

1. **Graph Lichnerowicz theorem for `condensedRicci`**:
   `le_ascNormLapEigenvalue_one_of_le_condensedRicci` deduces `κ₀ ≤ λ₁` from a uniform edge lower
   bound `κ₀ ≤ condensedRicci G x y`.
2. **Exact condensed Ricci curvature on complete graphs**: the explicit coupling
   `completeTransportPlan` and Kantorovich potential `completeKantorovichPotential` pinch
   `condensedRicci (⊤ : SimpleGraph V) x y = |V| / (|V| - 1)` for `2 ≤ |V|` and `x ≠ y`.
3. **Complete-graph rigidity**: `eq_top_iff_one_lt_condensedRicci` and `complete_rigidity`
   characterize completeness by `1 < condensedRicci G x y` along all edges.
4. **Concrete intended-domain witnesses**: exact evaluation on $K_4$
   (`condensedRicci_top_fin_four`) and sharpness counterexample on $C_4$
   (`not_forall_one_lt_condensedRicci_cycleGraph_four`).

## Main declarations

- `Papers.arxiv_1907_06733.le_ascNormLapEigenvalue_one_of_le_condensedRicci`.
- `Papers.arxiv_1907_06733.completeKantorovichPotential`, `completeKantorovichPotential_def`,
  `completeKantorovichPotential_apply`, `completeKantorovichPotential_self`,
  `completeKantorovichPotential_of_ne`, `abs_sub_completeKantorovichPotential_le_one`,
  `lipschitz_completeKantorovichPotential`, `sum_completeKantorovichPotential_mul_lazyWalkMass_sub`,
  `condensedRicci_top_le_of_completeKantorovichPotential`.
- `Papers.arxiv_1907_06733.completeTransportPlan`, `completeTransportPlan_def`,
  `completeTransportPlan_apply`, `completeTransportPlan_target`, `completeTransportPlan_diag`,
  `completeTransportPlan_of_ne`, `isDiscreteCoupling_completeTransportPlan`,
  `sum_completeTransportPlan_mul_dist`, `le_condensedRicci_top_of_completeTransportPlan`,
  `condensedRicci_top`.
- `Papers.arxiv_1907_06733.eq_top_iff_one_lt_condensedRicci`, `complete_rigidity`.
- `Papers.arxiv_1907_06733.condensedRicci_top_fin_four`,
  `not_forall_one_lt_condensedRicci_cycleGraph_four`.

## Source correspondence

Corresponds to `CompleteSRGraphRicci.tex` (`arXiv:1907.06733v1`):
- Section 3,  (lines 283–287):
  `le_ascNormLapEigenvalue_one_of_le_condensedRicci`.
- Section 3, , , and the complete-graph
  remark (lines 303–337): `completeTransportPlan`, `isDiscreteCoupling_completeTransportPlan`,
  `sum_completeTransportPlan_mul_dist`, `le_condensedRicci_top_of_completeTransportPlan`,
  `completeKantorovichPotential`, `lipschitz_completeKantorovichPotential`,
  `sum_completeKantorovichPotential_mul_lazyWalkMass_sub`,
  `condensedRicci_top_le_of_completeKantorovichPotential`, `condensedRicci_top`.
- Section 3,  (lines 299–320) and Section 1,
   (lines 87–89):
  `eq_top_iff_one_lt_condensedRicci`, `complete_rigidity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_06733

open SimpleGraph
open scoped BigOperators

/-! ### 1. Graph Lichnerowicz Theorem for `condensedRicci` -/

section Lichnerowicz

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Graph Lichnerowicz theorem for condensed Ricci curvature.** If every edge of a connected
finite simple graph `G` with at least two vertices has condensed Ricci curvature at least `κ₀`,
then `κ₀ ≤ λ₁`. -/
theorem le_ascNormLapEigenvalue_one_of_le_condensedRicci {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (κ₀ : ℝ)
    (hκ : ∀ x y : V, G.Adj x y → κ₀ ≤ condensedRicci G x y) :
    κ₀ ≤ ascNormLapEigenvalue G ⟨1, hcard⟩ := by
  refine le_ascNormLapEigenvalue_one_of_le_linLuYauRicci hG hcard κ₀ fun x y hxy ↦ ?_
  rw [← condensedRicci_eq_linLuYauRicci G hG hxy]
  exact hκ x y hxy

end Lichnerowicz

/-! ### 2. Explicit Kantorovich Potential and Coupling on Complete Graphs -/

section CompletePotential

variable {V : Type*} [DecidableEq V]

/-- The **Kantorovich potential** on `V` based at `x`: assigns `1` to `x` and `0` elsewhere. -/
def completeKantorovichPotential (x : V) : V → ℝ :=
  fun v ↦ if v = x then 1 else 0

/-- Unapplied definitional equation for `completeKantorovichPotential`. -/
theorem completeKantorovichPotential_def (x : V) :
    completeKantorovichPotential x = fun v ↦ if v = x then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `completeKantorovichPotential`. -/
theorem completeKantorovichPotential_apply (x v : V) :
    completeKantorovichPotential x v = if v = x then 1 else 0 := by
  rfl

/-- Evaluation of `completeKantorovichPotential` at the base vertex `x`. -/
@[simp, grind =]
theorem completeKantorovichPotential_self (x : V) :
    completeKantorovichPotential x x = 1 := by
  simp [completeKantorovichPotential_apply]

/-- Evaluation of `completeKantorovichPotential` away from the base vertex `x`. -/
@[simp, grind =]
theorem completeKantorovichPotential_of_ne {x v : V} (hv : v ≠ x) :
    completeKantorovichPotential x v = 0 := by
  simp [completeKantorovichPotential_apply, hv]

/-- `completeKantorovichPotential x` varies by at most `1` between any two vertices. -/
theorem abs_sub_completeKantorovichPotential_le_one (x u v : V) :
    |completeKantorovichPotential x u - completeKantorovichPotential x v| ≤ 1 := by
  rw [completeKantorovichPotential_apply, completeKantorovichPotential_apply]
  split_ifs <;> norm_num

/-- `completeKantorovichPotential x` is `1`-Lipschitz with respect to shortest-path distance on the
complete graph `⊤ : SimpleGraph V`. -/
theorem lipschitz_completeKantorovichPotential (x u v : V) :
    |completeKantorovichPotential x u - completeKantorovichPotential x v| ≤
      ((⊤ : SimpleGraph V).dist u v : ℝ) := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [dist_top_of_ne huv, Nat.cast_one]
    exact abs_sub_completeKantorovichPotential_le_one x u v

end CompletePotential

section CompleteCoupling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Explicit optimal **transport plan** between the `1 / 2`-active lazy random walks at distinct
vertices `x` and `y` in the complete graph on `V`: sends `1 / 2 - 1 / (2 * (|V| - 1))` from `x` to
`y` and keeps `1 / (2 * (|V| - 1))` stationary along the diagonal. -/
noncomputable def completeTransportPlan (x y : V) : V → V → ℝ :=
  fun v w ↦
    if v = x ∧ w = y then 1 / 2 - 1 / (2 * ((Fintype.card V : ℝ) - 1))
    else if v = w then 1 / (2 * ((Fintype.card V : ℝ) - 1))
    else 0

/-- Unapplied definitional equation for `completeTransportPlan`. -/
theorem completeTransportPlan_def (x y : V) :
    completeTransportPlan x y =
      fun v w ↦
        if v = x ∧ w = y then 1 / 2 - 1 / (2 * ((Fintype.card V : ℝ) - 1))
        else if v = w then 1 / (2 * ((Fintype.card V : ℝ) - 1))
        else 0 := by
  rfl

/-- Pointwise evaluation of `completeTransportPlan`. -/
theorem completeTransportPlan_apply (x y v w : V) :
    completeTransportPlan x y v w =
      if v = x ∧ w = y then 1 / 2 - 1 / (2 * ((Fintype.card V : ℝ) - 1))
      else if v = w then 1 / (2 * ((Fintype.card V : ℝ) - 1))
      else 0 := by
  rfl

/-- Evaluation of `completeTransportPlan` on the target pair `(x, y)`. -/
@[simp, grind =]
theorem completeTransportPlan_target (x y : V) :
    completeTransportPlan x y x y = 1 / 2 - 1 / (2 * ((Fintype.card V : ℝ) - 1)) := by
  simp [completeTransportPlan_apply]

/-- Evaluation of `completeTransportPlan` on the diagonal `(v, v)` when `x ≠ y`. -/
@[simp, grind =]
theorem completeTransportPlan_diag {x y : V} (hne : x ≠ y) (v : V) :
    completeTransportPlan x y v v = 1 / (2 * ((Fintype.card V : ℝ) - 1)) := by
  have hnot : ¬ (v = x ∧ v = y) := fun ⟨h1, h2⟩ ↦ hne (h1.symm.trans h2)
  simp [completeTransportPlan_apply, hnot]

/-- Evaluation of `completeTransportPlan` off both `(x, y)` and the diagonal. -/
@[simp, grind =]
theorem completeTransportPlan_of_ne {x y v w : V} (hxy : ¬ (v = x ∧ w = y)) (hvw : v ≠ w) :
    completeTransportPlan x y v w = 0 := by
  simp [completeTransportPlan_apply, hxy, hvw]

/-- For `2 ≤ Fintype.card V` and `x ≠ y`, `completeTransportPlan x y` is a valid discrete coupling
between `lazyWalkMass (⊤ : SimpleGraph V) (1 / 2) x` and
`lazyWalkMass (⊤ : SimpleGraph V) (1 / 2) y`. -/
theorem isDiscreteCoupling_completeTransportPlan
    [DecidableRel (⊤ : SimpleGraph V).Adj] (hcard : 2 ≤ Fintype.card V) {x y : V} (hne : x ≠ y) :
    MeasureTheory.IsDiscreteCoupling
      (lazyWalkMass (⊤ : SimpleGraph V) (1 / 2) x)
      (lazyWalkMass (⊤ : SimpleGraph V) (1 / 2) y)
      (completeTransportPlan x y) := by
  let c : ℝ := 1 / (2 * ((Fintype.card V : ℝ) - 1))
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hc_nonneg : 0 ≤ c := by positivity
  have hexcess_nonneg : 0 ≤ 1 / 2 - c := by
    have hc_le : c ≤ 1 / 2 := by
      dsimp only [c]
      rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
      linarith
    linarith
  have hdeg : ∀ z : V, ((⊤ : SimpleGraph V).degree z : ℝ) = (Fintype.card V : ℝ) - 1 :=
    fun z ↦ top_degree_real (by omega) z
  have hlwm_ne : ∀ a b : V, a ≠ b →
      lazyWalkMass (⊤ : SimpleGraph V) (1 / 2) a b = c := fun a b hab ↦ by
    rw [lazyWalkMass_of_adj (⊤ : SimpleGraph V) (1 / 2) ((top_adj a b).2 hab), hdeg a]
    dsimp only [c]
    field_simp [hn1_pos.ne']
  refine ⟨fun v w ↦ ?_, fun v ↦ ?_, fun w ↦ ?_⟩
  · rw [completeTransportPlan_apply]
    split_ifs
    · exact hexcess_nonneg
    · exact hc_nonneg
    · exact le_rfl
  · by_cases hvx : v = x
    · subst hvx
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩),
        completeTransportPlan_target, completeTransportPlan_diag hne, lazyWalkMass_self]
      have h0 : ∑ w ∈ (Finset.univ.erase y).erase v, completeTransportPlan v y v w = 0 :=
        Finset.sum_eq_zero fun w hw ↦ completeTransportPlan_of_ne
          (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 h.2)
          (Finset.mem_erase.mp hw).1.symm
      rw [h0]
      ring
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), completeTransportPlan_diag hne]
      have h0 : ∑ w ∈ Finset.univ.erase v, completeTransportPlan x y v w = 0 :=
        Finset.sum_eq_zero fun w hw ↦ completeTransportPlan_of_ne
          (fun h ↦ hvx h.1) (Finset.mem_erase.mp hw).1.symm
      rw [h0, add_zero, hlwm_ne x v (Ne.symm hvx)]
  · by_cases hwy : w = y
    · subst hwy
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ w⟩),
        completeTransportPlan_target, completeTransportPlan_diag hne, lazyWalkMass_self]
      have h0 : ∑ v ∈ (Finset.univ.erase x).erase w, completeTransportPlan x w v w = 0 :=
        Finset.sum_eq_zero fun v hv ↦ completeTransportPlan_of_ne
          (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 h.1)
          (Finset.mem_erase.mp hv).1
      rw [h0]
      ring
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), completeTransportPlan_diag hne]
      have h0 : ∑ v ∈ Finset.univ.erase w, completeTransportPlan x y v w = 0 :=
        Finset.sum_eq_zero fun v hv ↦ completeTransportPlan_of_ne
          (fun h ↦ hwy h.2) (Finset.mem_erase.mp hv).1
      rw [h0, add_zero, hlwm_ne y w (Ne.symm hwy)]

/-- Total transport cost of `completeTransportPlan x y` on `⊤ : SimpleGraph V` when `x ≠ y`. -/
theorem sum_completeTransportPlan_mul_dist {x y : V} (hne : x ≠ y) :
    ∑ v : V, ∑ w : V, completeTransportPlan x y v w * ((⊤ : SimpleGraph V).dist v w : ℝ) =
      1 / 2 - 1 / (2 * ((Fintype.card V : ℝ) - 1)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hrest : ∑ v ∈ Finset.univ.erase x, ∑ w : V,
      completeTransportPlan x y v w * ((⊤ : SimpleGraph V).dist v w : ℝ) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun w _ ↦ by
      by_cases hvw : v = w
      · subst hvw; simp
      · rw [completeTransportPlan_of_ne (fun h ↦ (Finset.mem_erase.mp hv).1 h.1) hvw, zero_mul]
  rw [hrest, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
    dist_top_of_ne hne, Nat.cast_one, mul_one, completeTransportPlan_target]
  have hyrest : ∑ w ∈ Finset.univ.erase y,
      completeTransportPlan x y x w * ((⊤ : SimpleGraph V).dist x w : ℝ) = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by
      by_cases hxw : x = w
      · subst hxw; simp
      · rw [completeTransportPlan_of_ne (fun h ↦ (Finset.mem_erase.mp hw).1 h.2) hxw, zero_mul]
  rw [hyrest, add_zero]

/-- **Direct transport-plan lower bound on complete graphs.** On `⊤ : SimpleGraph V` with
`2 ≤ Fintype.card V`, every pair `x ≠ y` satisfies
`1 + 1 / (|V| - 1) ≤ condensedRicci (⊤ : SimpleGraph V) x y`. -/
theorem le_condensedRicci_top_of_completeTransportPlan [DecidableRel (⊤ : SimpleGraph V).Adj]
    (hcard : 2 ≤ Fintype.card V) {x y : V} (hne : x ≠ y) :
    1 + 1 / ((Fintype.card V : ℝ) - 1) ≤ condensedRicci (⊤ : SimpleGraph V) x y := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  have hP := isDiscreteCoupling_completeTransportPlan hcard hne
  have hlb := le_condensedRicci_of_isDiscreteCoupling (⊤ : SimpleGraph V) connected_top
    ((top_adj x y).2 hne) hP
  have hcost : ∑ v : V, ∑ w : V,
      ((⊤ : SimpleGraph V).dist v w : ℝ) * completeTransportPlan x y v w =
        1 / 2 - 1 / (2 * ((Fintype.card V : ℝ) - 1)) := by
    simp_rw [mul_comm (((⊤ : SimpleGraph V).dist _ _ : ℝ))]
    exact sum_completeTransportPlan_mul_dist hne
  rw [hcost] at hlb
  have halg : 2 * (1 - (1 / 2 - 1 / (2 * ((Fintype.card V : ℝ) - 1)))) =
      1 + 1 / ((Fintype.card V : ℝ) - 1) := by
    field_simp [hn1.ne']
    ring
  linarith

/-- Dual Kantorovich pairing of `completeKantorovichPotential x` against the `1 / 2`-lazy random
walks at distinct vertices `x ≠ y` in `⊤ : SimpleGraph V`. -/
theorem sum_completeKantorovichPotential_mul_lazyWalkMass_sub
    [DecidableRel (⊤ : SimpleGraph V).Adj] (hcard : 2 ≤ Fintype.card V) {x y : V} (hne : x ≠ y) :
    ∑ z : V, completeKantorovichPotential x z *
      (lazyWalkMass (⊤ : SimpleGraph V) (1 / 2) x z -
        lazyWalkMass (⊤ : SimpleGraph V) (1 / 2) y z) =
      1 / 2 - 1 / (2 * ((Fintype.card V : ℝ) - 1)) := by
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), completeKantorovichPotential_self,
    one_mul, lazyWalkMass_self,
    lazyWalkMass_of_adj (⊤ : SimpleGraph V) (1 / 2) ((top_adj y x).2 hne.symm),
    top_degree_real (by omega) y]
  have hrest : ∑ z ∈ Finset.univ.erase x, completeKantorovichPotential x z *
      (lazyWalkMass (⊤ : SimpleGraph V) (1 / 2) x z -
        lazyWalkMass (⊤ : SimpleGraph V) (1 / 2) y z) = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      rw [completeKantorovichPotential_of_ne (Finset.mem_erase.mp hz).1, zero_mul]
  rw [hrest, add_zero]
  field_simp [hn1.ne']
  ring

/-- **Kantorovich-potential upper bound on complete graphs.** On `⊤ : SimpleGraph V` with
`2 ≤ Fintype.card V`, every pair `x ≠ y` satisfies
`condensedRicci (⊤ : SimpleGraph V) x y ≤ 1 + 1 / (|V| - 1)`. -/
theorem condensedRicci_top_le_of_completeKantorovichPotential
    [DecidableRel (⊤ : SimpleGraph V).Adj] (hcard : 2 ≤ Fintype.card V) {x y : V} (hne : x ≠ y) :
    condensedRicci (⊤ : SimpleGraph V) x y ≤ 1 + 1 / ((Fintype.card V : ℝ) - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  have hub := condensedRicci_le_of_lipschitz (⊤ : SimpleGraph V) connected_top
    ((top_adj x y).2 hne) (((⊤ : SimpleGraph V).abs_sub_le_dist_iff_adj_le_one connected_top).mp
      (lipschitz_completeKantorovichPotential x))
  rw [sum_completeKantorovichPotential_mul_lazyWalkMass_sub hcard hne] at hub
  have halg : 2 * (1 - (1 / 2 - 1 / (2 * ((Fintype.card V : ℝ) - 1)))) =
      1 + 1 / ((Fintype.card V : ℝ) - 1) := by
    field_simp [hn1.ne']
    ring
  linarith

/-- **Exact condensed Ricci curvature on complete graphs.** On `⊤ : SimpleGraph V` with
`2 ≤ Fintype.card V`, every pair of distinct vertices `x ≠ y` satisfies
`condensedRicci (⊤ : SimpleGraph V) x y = |V| / (|V| - 1)`. -/
theorem condensedRicci_top [DecidableRel (⊤ : SimpleGraph V).Adj]
    (hcard : 2 ≤ Fintype.card V) {x y : V} (hne : x ≠ y) :
    condensedRicci (⊤ : SimpleGraph V) x y =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  have hid : 1 + 1 / ((Fintype.card V : ℝ) - 1) =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
    field_simp [hn1.ne']
    ring
  rw [← hid]
  exact le_antisymm
    (condensedRicci_top_le_of_completeKantorovichPotential hcard hne)
    (le_condensedRicci_top_of_completeTransportPlan hcard hne)

end CompleteCoupling

/-! ### 3. Rigidity Theorem for Complete Graphs -/

section CompleteRigidity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Complete-graph rigidity for condensed Ricci curvature.** A connected finite simple graph
`G` is complete if and only if `1 < condensedRicci G x y` along every edge `G.Adj x y`. -/
theorem eq_top_iff_one_lt_condensedRicci {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G = ⊤ ↔ ∀ x y : V, G.Adj x y → 1 < condensedRicci G x y := by
  have hcard_pos : 0 < Fintype.card V := @Fintype.card_pos V _ hG.nonempty
  by_cases hcard : 2 ≤ Fintype.card V
  · constructor
    · intro htop x y hxy
      subst htop
      have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
        linarith
      have hge := le_condensedRicci_top_of_completeTransportPlan hcard hxy.ne
      have hpos : (0 : ℝ) < 1 / ((Fintype.card V : ℝ) - 1) := by positivity
      linarith
    · intro hκ
      let E : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
      have hE_ne : E.Nonempty := by
        obtain ⟨u₀⟩ := hG.nonempty
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
        obtain ⟨v₀, hv₀⟩ := exists_ne u₀
        obtain ⟨p⟩ := hG.preconnected u₀ v₀
        cases p with
        | nil => exact absurd rfl hv₀
        | cons hadj _ => exact ⟨(u₀, _), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
      obtain ⟨p, hpE, hpmin⟩ := Finset.exists_min_image E
        (fun p : V × V ↦ condensedRicci G p.1 p.2) hE_ne
      let κ₀ : ℝ := condensedRicci G p.1 p.2
      have hκ₀_gt : 1 < κ₀ := hκ p.1 p.2 (Finset.mem_filter.mp hpE).2
      have hlich := le_ascNormLapEigenvalue_one_of_le_condensedRicci hG hcard κ₀
        fun x y hxy ↦ hpmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
      exact (one_lt_ascNormLapEigenvalue_one_iff hcard).mp (lt_of_lt_of_le hκ₀_gt hlich)
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    constructor
    · intro _ x y hxy
      exact absurd (Subsingleton.elim x y) hxy.ne
    · intro _
      ext x y
      simp [Subsingleton.elim x y]

/-- **Complete-graph rigidity and exact curvature value.** A connected finite simple graph `G` is
complete if and only if `1 < condensedRicci G x y` on every edge, and when `G = ⊤`, every edge
`G.Adj x y` satisfies `condensedRicci G x y = |V| / (|V| - 1)`. -/
theorem complete_rigidity {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    (G = ⊤ ↔ ∀ x y : V, G.Adj x y → 1 < condensedRicci G x y) ∧
      (G = ⊤ → ∀ x y : V, G.Adj x y →
        condensedRicci G x y = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) := by
  refine ⟨eq_top_iff_one_lt_condensedRicci hG, fun htop x y hxy ↦ ?_⟩
  subst htop
  have hne : x ≠ y := hxy.ne
  have hcard : 2 ≤ Fintype.card V :=
    Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨x, y, hne⟩)
  exact condensedRicci_top hcard hne

end CompleteRigidity

/-! ### 4. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Positive complete-graph witness on `K₄` (`⊤ : SimpleGraph (Fin 4)`):
`condensedRicci (⊤ : SimpleGraph (Fin 4)) 0 1 = 4 / 3` and `1 < 4 / 3`. -/
theorem condensedRicci_top_fin_four :
    condensedRicci (⊤ : SimpleGraph (Fin 4)) 0 1 = 4 / 3 ∧
      1 < condensedRicci (⊤ : SimpleGraph (Fin 4)) 0 1 := by
  have hval : condensedRicci (⊤ : SimpleGraph (Fin 4)) 0 1 = 4 / 3 := by
    rw [condensedRicci_top (by simp) (by decide)]
    norm_num
  exact ⟨hval, by linarith⟩

/-- Negative complete-graph rigidity witness on `C₄` (`cycleGraph 4`): `cycleGraph 4 ≠ ⊤` and the
strict curvature bound `1 < condensedRicci (cycleGraph 4) x y` fails on edge `(0, 1)`. -/
theorem not_forall_one_lt_condensedRicci_cycleGraph_four :
    cycleGraph 4 ≠ ⊤ ∧
      ¬ ∀ x y : Fin 4, (cycleGraph 4).Adj x y → 1 < condensedRicci (cycleGraph 4) x y := by
  have hne_top : cycleGraph 4 ≠ ⊤ := by
    rw [ne_eq, cycleGraph_eq_top_iff]
    omega
  refine ⟨hne_top, fun h ↦ ?_⟩
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  let f : Fin 4 → ℝ := fun v ↦ if v = 0 ∨ v = 3 then 1 else 0
  have hflip : ∀ u v : Fin 4, (cycleGraph 4).Adj u v → |f u - f v| ≤ 1 := fun u v _ ↦ by
    dsimp only [f]
    split_ifs <;> norm_num
  have hub := condensedRicci_le_of_lipschitz (cycleGraph 4) hconn h01 hflip
  have hd0 : (cycleGraph 4).degree 0 = 2 := cycleGraph_degree_three_le (n := 1)
  have hd1 : (cycleGraph 4).degree 1 = 2 := cycleGraph_degree_three_le (n := 1)
  have h03 : (cycleGraph 4).Adj 0 3 := by decide
  have h10 : (cycleGraph 4).Adj 1 0 := by decide
  have hn13 : ¬ (cycleGraph 4).Adj 1 3 := by decide
  have hsum : ∑ z : Fin 4, f z * (lazyWalkMass (cycleGraph 4) (1 / 2) 0 z -
      lazyWalkMass (cycleGraph 4) (1 / 2) 1 z) = 1 / 2 := by
    rw [Fin.sum_univ_four]
    simp only [f, Fin.isValue]
    rw [lazyWalkMass_self, lazyWalkMass_of_adj (cycleGraph 4) (1 / 2) h10,
      lazyWalkMass_of_adj (cycleGraph 4) (1 / 2) h03,
      lazyWalkMass_of_ne_of_not_adj (cycleGraph 4) (1 / 2) (by decide) hn13, hd0, hd1]
    norm_num
  rw [hsum] at hub
  linarith [h 0 1 h01]

end Witnesses

end Papers.arxiv_1907_06733
