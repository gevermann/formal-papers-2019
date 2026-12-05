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
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.WeightedForman
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport

/-!
# Transport Distance and Condensed Ricci Curvature on Graphs

Formalization of the transport-theoretic foundations in Section 2 ("Transport Distance and
Condensed Ricci Curvature on Graphs") of Bonini, Carroll, Dinh, Dye, Frederick, and Pearse,
*Condensed Ricci Curvature of Complete and Strongly Regular Graphs* (`arXiv:1907.06733v1`),
proved under standard Lean axioms and connecting the $\varepsilon$-active lazy random walk to
`SimpleGraph.graphTransportDist`, `SimpleGraph.ollivierRicci`, and `SimpleGraph.linLuYauRicci`:

1. **$\varepsilon$-active lazy random walk (`lazyWalkMass`)**: $m_x^\varepsilon$, evaluation
   lemmas, total mass `sum_lazyWalkMass`, and `MeasureTheory.IsWeightVec` for
   $0 \le \varepsilon \le 1$, $0 < \deg(x)$.
2. **Transport distance and Kantorovich duality**: `kantorovich_duality`,
   `kantorovich_duality_adj`, `graphTransportDist_lazyWalkMass_eq_sSup`,
   `sum_mul_lazyWalkMass_sub`, and `sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian`.
3. **$\varepsilon$-Ollivier–Ricci and condensed Ricci curvature**: `epsOllivierRicci` and
   `condensedRicci`, edge formulas, and symmetry.
4. **Equivalence with Lin–Lu–Yau curvature, Ollivier–Ricci specialization, and pinching bounds**:
   equality with `SimpleGraph.linLuYauRicci` and `2 * epsOllivierRicci G (1/2)`, specialization
   `epsOllivierRicci_one_eq_ollivierRicci` at $\varepsilon = 1$, concavity upper bound
   `epsOllivierRicci_le_mul_condensedRicci`, and coupling/potential pinching bounds.

## Main declarations

- `Papers.arxiv_1907_06733.lazyWalkMass`, `lazyWalkMass_def`, `lazyWalkMass_self`,
  `lazyWalkMass_of_adj`, `lazyWalkMass_of_ne_of_not_adj`, `lazyWalkMass_nonneg`,
  `sum_mul_lazyWalkMass`, `sum_lazyWalkMass`, `isWeightVec_lazyWalkMass`.
- `Papers.arxiv_1907_06733.kantorovich_duality`, `kantorovich_duality_adj`,
  `graphTransportDist_lazyWalkMass_eq_sSup`, `sum_mul_lazyWalkMass_sub`,
  `sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian`, `complementary_slackness_of_coupling`.
- `Papers.arxiv_1907_06733.epsOllivierRicci`, `epsOllivierRicci_def`, `epsOllivierRicci_of_adj`,
  `epsOllivierRicci_comm`, `condensedRicci`, `condensedRicci_def`, `condensedRicci_comm`.
- `Papers.arxiv_1907_06733.graphTransportDist_lazyWalkMass_eq_of_lt_half`,
  `abs_graphTransportDist_lazyWalkMass_sub_le`, `continuousOn_graphTransportDist_lazyWalkMass`,
  `graphTransportDist_lazyWalkMass_eq_of_le_half`,
  `epsOllivierRicci_eq_mul_linLuYauRicci_of_le_half`, `tendsto_epsOllivierRicci_div_nhdsWithin`,
  `condensedRicci_eq_linLuYauRicci`, `condensedRicci_eq_two_mul_half`,
  `epsOllivierRicci_one_eq_ollivierRicci`, `epsOllivierRicci_le_mul_condensedRicci`,
  `le_condensedRicci_of_isDiscreteCoupling`, `condensedRicci_le_of_lipschitz`.

## Source correspondence

- `CompleteSRGraphRicci.tex` (Section 2,
  ):  (`SimpleGraph.graphTransportDist`),
   (`lazyWalkMass`, `isWeightVec_lazyWalkMass`),
   (`kantorovich_duality`, `kantorovich_duality_adj`),
   (`condensedRicci_eq_two_mul_half`, `condensedRicci_eq_linLuYauRicci`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_06733

open SimpleGraph
open scoped BigOperators Topology

/-! ### 1. $\varepsilon$-Active Lazy Random Walk Probability Mass Function -/

section LazyWalkMass

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The $\varepsilon$-active lazy random walk probability mass function based at `x`:
assigns `1 - ε` to `x`, `ε / G.degree x` to each neighbor of `x`, and `0` elsewhere. -/
noncomputable def lazyWalkMass (ε : ℝ) (x y : V) : ℝ :=
  if y = x then 1 - ε else if G.Adj x y then ε / (G.degree x : ℝ) else 0

/-- Definitional equation for `lazyWalkMass`. -/
theorem lazyWalkMass_def (ε : ℝ) (x y : V) :
    lazyWalkMass G ε x y =
      if y = x then 1 - ε else if G.Adj x y then ε / (G.degree x : ℝ) else 0 := by rfl

/-- Evaluation of `lazyWalkMass` at the base vertex. -/
@[simp, grind =]
theorem lazyWalkMass_self (ε : ℝ) (x : V) : lazyWalkMass G ε x x = 1 - ε := by
  simp [lazyWalkMass_def]

/-- Evaluation of `lazyWalkMass` at an adjacent vertex. -/
@[simp, grind =]
theorem lazyWalkMass_of_adj (ε : ℝ) {x y : V} (hxy : G.Adj x y) :
    lazyWalkMass G ε x y = ε / (G.degree x : ℝ) := by
  simp [lazyWalkMass_def, hxy.ne.symm, hxy]

/-- Evaluation of `lazyWalkMass` at a non-adjacent vertex distinct from `x`. -/
@[simp, grind =]
theorem lazyWalkMass_of_ne_of_not_adj (ε : ℝ) {x y : V} (hne : y ≠ x) (hnadj : ¬ G.Adj x y) :
    lazyWalkMass G ε x y = 0 := by simp [lazyWalkMass_def, hne, hnadj]

/-- Nonnegativity of `lazyWalkMass` when `0 ≤ ε ≤ 1`. -/
theorem lazyWalkMass_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : V) :
    0 ≤ lazyWalkMass G ε x y := by
  rw [lazyWalkMass_def]; split_ifs <;> positivity [sub_nonneg.2 hε1]

/-- Expectation of `f` against `lazyWalkMass G ε x`. -/
theorem sum_mul_lazyWalkMass (ε : ℝ) (x : V) (f : V → ℝ) :
    ∑ z, f z * lazyWalkMass G ε x z =
      (1 - ε) * f x + (ε / (G.degree x : ℝ)) * ∑ u ∈ G.neighborFinset x, f u := by
  rw [← Finset.add_sum_erase Finset.univ (fun z ↦ f z * lazyWalkMass G ε x z) (Finset.mem_univ x),
    lazyWalkMass_self, mul_comm (f x)]
  have hfilt : (Finset.univ.erase x).filter (fun z ↦ G.Adj x z) = G.neighborFinset x := by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_neighborFinset]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne.symm, h⟩⟩
  rw [← Finset.sum_filter_of_ne (p := fun z ↦ G.Adj x z) (fun z hz hne ↦ by
      by_contra hna
      exact hne (by rw [lazyWalkMass_of_ne_of_not_adj G ε (Finset.ne_of_mem_erase hz) hna,
        mul_zero])), hfilt, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [lazyWalkMass_of_adj G ε ((G.mem_neighborFinset x u).1 hu), mul_comm]

/-- The masses of `lazyWalkMass G ε x` sum to `1` whenever `0 < G.degree x`. -/
theorem sum_lazyWalkMass (ε : ℝ) {x : V} (hx : 0 < G.degree x) :
    ∑ y, lazyWalkMass G ε x y = 1 := by
  have hsum := sum_mul_lazyWalkMass G ε x (fun _ ↦ 1)
  simp only [one_mul, mul_one, Finset.sum_const, G.card_neighborFinset_eq_degree,
    nsmul_eq_mul] at hsum
  rw [hsum, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hx.ne'), sub_add_cancel]

/-- For `0 ≤ ε ≤ 1` and `0 < G.degree x`, `lazyWalkMass G ε x` is a weight vector. -/
theorem isWeightVec_lazyWalkMass {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {x : V}
    (hx : 0 < G.degree x) : MeasureTheory.IsWeightVec (lazyWalkMass G ε x) :=
  ⟨fun y ↦ lazyWalkMass_nonneg G hε0 hε1 x y, sum_lazyWalkMass G ε hx⟩

end LazyWalkMass

/-! ### 2. Transport Distance, Kantorovich Duality, and Expectation Differences -/

section Kantorovich

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- **Kantorovich Duality Theorem** on a connected finite graph (shortest-path $1$-Lipschitz form):
`G.graphTransportDist μ ν` equals the supremum of `∑ z, f z * (μ z - ν z)` over all functions `f`
satisfying `|f x - f y| ≤ G.dist x y` for all `x, y`. -/
theorem kantorovich_duality (hconn : G.Connected) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    G.graphTransportDist μ ν =
      sSup {r : ℝ | ∃ f : V → ℝ, (∀ x y : V, |f x - f y| ≤ (G.dist x y : ℝ)) ∧
        r = ∑ z, f z * (μ z - ν z)} := by
  simp_rw [G.abs_sub_le_dist_iff_adj_le_one hconn]
  exact G.graphTransportDist_eq_sSup_lipschitz hconn hμ hν

/-- **Kantorovich Duality Theorem** on a connected finite graph (edge $1$-Lipschitz form):
`G.graphTransportDist μ ν` equals the supremum of `∑ z, f z * (μ z - ν z)` over all functions `f`
satisfying `|f x - f y| ≤ 1` on every edge `G.Adj x y`. -/
theorem kantorovich_duality_adj (hconn : G.Connected) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    G.graphTransportDist μ ν =
      sSup {r : ℝ | ∃ f : V → ℝ, (∀ x y : V, G.Adj x y → |f x - f y| ≤ 1) ∧
        r = ∑ z, f z * (μ z - ν z)} :=
  G.graphTransportDist_eq_sSup_lipschitz hconn hμ hν

end Kantorovich

section LazyWalkDifference

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Kantorovich duality specialized to `lazyWalkMass G ε x` and `lazyWalkMass G ε y` for
`0 ≤ ε ≤ 1` and vertices of positive degree. -/
theorem graphTransportDist_lazyWalkMass_eq_sSup (hconn : G.Connected) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {x y : V} (hx : 0 < G.degree x) (hy : 0 < G.degree y) :
    G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) =
      sSup {r : ℝ | ∃ f : V → ℝ, (∀ u v : V, G.Adj u v → |f u - f v| ≤ 1) ∧
        r = ∑ z, f z * (lazyWalkMass G ε x z - lazyWalkMass G ε y z)} :=
  kantorovich_duality_adj G hconn (isWeightVec_lazyWalkMass G hε0 hε1 hx)
    (isWeightVec_lazyWalkMass G hε0 hε1 hy)

/-- Expansion of `∑ z, f z * (lazyWalkMass G ε x z - lazyWalkMass G ε y z)`. -/
theorem sum_mul_lazyWalkMass_sub (ε : ℝ) (x y : V) (f : V → ℝ) :
    ∑ z, f z * (lazyWalkMass G ε x z - lazyWalkMass G ε y z) =
      (1 - ε) * (f x - f y) + ε * ((G.degree x : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset x, f u -
        (G.degree y : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset y, f v) := by
  simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_lazyWalkMass G, div_eq_mul_inv]; ring

/-- Relation between the lazy-walk expectation difference and the random-walk drift Laplacian
`G.rwDriftLaplacian` when `0 < G.degree x` and `0 < G.degree y`. -/
theorem sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian (ε : ℝ) {x y : V}
    (hx : 0 < G.degree x) (hy : 0 < G.degree y) (f : V → ℝ) :
    ∑ z, f z * (lazyWalkMass G ε x z - lazyWalkMass G ε y z) =
      (f x - f y) - ε * (G.rwDriftLaplacian f y - G.rwDriftLaplacian f x) := by
  rw [sum_mul_lazyWalkMass_sub G, G.rwDriftLaplacian_def, G.rwDriftLaplacian_def]
  have havg : ∀ w : V, 0 < G.degree w →
      (G.degree w : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset w, (f u - f w) =
        (G.degree w : ℝ)⁻¹ * (∑ u ∈ G.neighborFinset w, f u) - f w := fun w hw ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hw.ne'), one_mul]
  rw [havg x hx, havg y hy]; ring

end LazyWalkDifference

/-! ### 3. $\varepsilon$-Ollivier–Ricci Curvature and Condensed Ricci Curvature -/

section CurvatureDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **$\varepsilon$-Ollivier–Ricci curvature** between vertices `x` and `y`:
`κ_ε(x, y) = 1 - W(m_x^ε, m_y^ε) / d(x, y)`. -/
noncomputable def epsOllivierRicci (ε : ℝ) (x y : V) : ℝ :=
  1 - G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) / (G.dist x y : ℝ)

/-- Definitional equation for `epsOllivierRicci`. -/
theorem epsOllivierRicci_def (ε : ℝ) (x y : V) :
    epsOllivierRicci G ε x y =
      1 - G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) / (G.dist x y : ℝ) := by
  rfl

/-- On an edge `G.Adj x y`, `κ_ε(x, y) = 1 - W(m_x^ε, m_y^ε)`. -/
theorem epsOllivierRicci_of_adj (ε : ℝ) {x y : V} (hxy : G.Adj x y) :
    epsOllivierRicci G ε x y =
      1 - G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) := by
  rw [epsOllivierRicci_def, SimpleGraph.dist_eq_one_iff_adj.2 hxy, Nat.cast_one, div_one]

/-- Symmetry of `epsOllivierRicci` in its two vertices. -/
theorem epsOllivierRicci_comm (ε : ℝ) (x y : V) :
    epsOllivierRicci G ε x y = epsOllivierRicci G ε y x := by
  simp only [epsOllivierRicci_def, G.graphTransportDist_comm, SimpleGraph.dist_comm]

/-- The **condensed (Lin–Lu–Yau) Ricci curvature** between vertices `x` and `y`:
`𝕜(x, y) = lim_{ε → 0⁺} κ_ε(x, y) / ε`. -/
noncomputable def condensedRicci (x y : V) : ℝ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun ε ↦ epsOllivierRicci G ε x y / ε)

/-- Definitional equation for `condensedRicci`. -/
theorem condensedRicci_def (x y : V) :
    condensedRicci G x y =
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun ε ↦ epsOllivierRicci G ε x y / ε) := by
  rfl

end CurvatureDefs

/-! ### 4. Equivalence with Lin–Lu–Yau Curvature and Scaling Identities -/

section EquivalenceAndScaling

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma coupling_adj_ge_one_sub_two_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {x y : V} (hxy : G.Adj x y) {P : V → V → ℝ}
    (hP : MeasureTheory.IsDiscreteCoupling (lazyWalkMass G ε x) (lazyWalkMass G ε y) P) :
    1 - 2 * ε ≤ P x y := by
  have hy_wt := isWeightVec_lazyWalkMass G hε0 hε1 (G.degree_pos_of_adj hxy.symm)
  have hrow : P x y + ∑ v ∈ Finset.univ.erase y, P x v = 1 - ε := by
    rw [Finset.add_sum_erase Finset.univ (fun v ↦ P x v) (Finset.mem_univ y), hP.sum_snd x,
      lazyWalkMass_self G]
  have hy_erase : ∑ v ∈ Finset.univ.erase y, lazyWalkMass G ε y v = ε := by
    have htot := hy_wt.sum_eq_one
    rw [← Finset.add_sum_erase Finset.univ (lazyWalkMass G ε y) (Finset.mem_univ y),
      lazyWalkMass_self G] at htot; linarith
  have hle_sum : ∑ v ∈ Finset.univ.erase y, P x v ≤ ε :=
    hy_erase ▸ Finset.sum_le_sum fun v _ ↦ hP.le_right x v
  linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma sum_mul_sub_eq_sum_coupling {a b : V → ℝ} {P : V → V → ℝ}
    (hP : MeasureTheory.IsDiscreteCoupling a b P) (f : V → ℝ) :
    ∑ z, f z * (a z - b z) = ∑ u, ∑ v, (f u - f v) * P u v := by
  calc ∑ z, f z * (a z - b z) = (∑ u, f u * a u) - ∑ v, f v * b v := by
        simp only [mul_sub, Finset.sum_sub_distrib]
    _ = (∑ u, f u * ∑ v, P u v) - ∑ v, f v * ∑ u, P u v := by
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
        · rw [hP.sum_snd]
        · rw [hP.sum_fst]
    _ = (∑ u, ∑ v, f u * P u v) - ∑ u, ∑ v, f v * P u v := by
        simp only [Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    _ = ∑ u, ∑ v, (f u - f v) * P u v := by simp only [← Finset.sum_sub_distrib, sub_mul]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Complementary slackness between an optimal discrete transport coupling `P` and an optimal
edge-`1`-Lipschitz Kantorovich potential `f`: wherever `0 < P u v`, `f u - f v = G.dist u v`. -/
theorem complementary_slackness_of_coupling (hconn : G.Connected) {a b : V → ℝ}
    {P : V → V → ℝ} (hP : MeasureTheory.IsDiscreteCoupling a b P)
    (hPeq : ∑ u, ∑ v, (G.dist u v : ℝ) * P u v = G.graphTransportDist a b)
    {f : V → ℝ} (hf_lip : ∀ u v, G.Adj u v → |f u - f v| ≤ 1)
    (hf_eq : ∑ z, f z * (a z - b z) = G.graphTransportDist a b) {u v : V} (hPuv : 0 < P u v) :
    f u - f v = (G.dist u v : ℝ) := by
  have hgap : ∑ p, ∑ q, ((G.dist p q : ℝ) - (f p - f q)) * P p q = 0 := by
    have hsub : ∑ p, ∑ q, ((G.dist p q : ℝ) - (f p - f q)) * P p q =
        (∑ p, ∑ q, (G.dist p q : ℝ) * P p q) - ∑ p, ∑ q, (f p - f q) * P p q := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hPeq, ← sum_mul_sub_eq_sum_coupling hP f, hf_eq, sub_self]
  have hdist := (G.abs_sub_le_dist_iff_adj_le_one hconn).2 hf_lip
  have hnn : ∀ p ∈ (Finset.univ : Finset V), 0 ≤ ∑ q, ((G.dist p q : ℝ) - (f p - f q)) * P p q :=
    fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (sub_nonneg.2 ((le_abs_self _).trans (hdist p q))) (hP.nonneg p q)
  have hu := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hgap u (Finset.mem_univ u)
  have hv := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
    mul_nonneg (sub_nonneg.2 ((le_abs_self _).trans (hdist u q))) (hP.nonneg u q)).1
    hu v (Finset.mem_univ v)
  rcases mul_eq_zero.1 hv with hz | hz
  · linarith
  · exact absurd hz hPuv.ne'

private lemma optimal_potential_sub_eq_one_of_lt_half (hconn : G.Connected) {x y : V}
    (hxy : G.Adj x y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {f : V → ℝ}
    (hf_lip : ∀ a b, G.Adj a b → |f a - f b| ≤ 1)
    (hf_eq : ∑ z, f z * (lazyWalkMass G ε x z - lazyWalkMass G ε y z) =
      G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y)) : f x - f y = 1 := by
  have hx_wt := isWeightVec_lazyWalkMass G hε0.le (by linarith) (G.degree_pos_of_adj hxy)
  have hy_wt := isWeightVec_lazyWalkMass G hε0.le (by linarith) (G.degree_pos_of_adj hxy.symm)
  obtain ⟨P, hP, hPeq⟩ := G.exists_isDiscreteCoupling_graphTransportDist_eq hx_wt hy_wt
  have hPxy : 0 < P x y := by
    have := coupling_adj_ge_one_sub_two_mul G hε0.le (by linarith) hxy hP; linarith
  have hcs := complementary_slackness_of_coupling G hconn hP hPeq hf_lip hf_eq hPxy
  rwa [SimpleGraph.dist_eq_one_iff_adj.2 hxy, Nat.cast_one] at hcs

/-- For `0 < ε < 1 / 2`, the transport distance between `lazyWalkMass G ε x` and
`lazyWalkMass G ε y` across an edge `G.Adj x y` of a connected finite graph equals
`1 - ε * G.linLuYauRicci x y`. -/
theorem graphTransportDist_lazyWalkMass_eq_of_lt_half (hconn : G.Connected) {x y : V}
    (hxy : G.Adj x y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) =
      1 - ε * G.linLuYauRicci x y := by
  have hx := G.degree_pos_of_adj hxy; have hy := G.degree_pos_of_adj hxy.symm
  have hx_wt := isWeightVec_lazyWalkMass G hε0.le (by linarith) hx
  have hy_wt := isWeightVec_lazyWalkMass G hε0.le (by linarith) hy
  obtain ⟨f, hf_lip, hf_eq⟩ :=
    G.exists_lipschitz_sum_mul_sub_eq_graphTransportDist hconn hx_wt hy_wt
  have hf1 := optimal_potential_sub_eq_one_of_lt_half G hconn hxy hε0 hε1 hf_lip hf_eq
  have hW_eq : G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) =
      1 - ε * (G.rwDriftLaplacian f y - G.rwDriftLaplacian f x) := by
    rw [← hf_eq, sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian G ε hx hy f, hf1]
  have hle_LLY : G.linLuYauRicci x y ≤ G.rwDriftLaplacian f y - G.rwDriftLaplacian f x := by
    rw [linLuYauRicci_def]
    refine csInf_le ⟨(1 - G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y)) / ε, ?_⟩
      ⟨f, hf_lip, hf1, rfl⟩
    rintro _ ⟨g, hglip, hg1, rfl⟩
    have hle := G.sum_mul_sub_le_graphTransportDist hconn hx_wt hy_wt hglip
    rw [sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian G ε hx hy g, hg1] at hle
    rw [div_le_iff₀ hε0]; linarith
  have hLLY_le : G.rwDriftLaplacian f y - G.rwDriftLaplacian f x ≤ G.linLuYauRicci x y := by
    rw [linLuYauRicci_def]; refine le_csInf ⟨_, f, hf_lip, hf1, rfl⟩ ?_
    rintro _ ⟨g, hglip, hg1, rfl⟩
    have hle := G.sum_mul_sub_le_graphTransportDist hconn hx_wt hy_wt hglip
    rw [sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian G ε hx hy g, hg1, hW_eq] at hle; nlinarith
  rw [hW_eq, le_antisymm hle_LLY hLLY_le]

omit [DecidableEq V] in
private lemma abs_rwDriftLaplacian_le_one {f : V → ℝ}
    (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) (w : V) : |G.rwDriftLaplacian f w| ≤ 1 := by
  by_cases hw : G.degree w = 0
  · simp [rwDriftLaplacian_def, Finset.card_eq_zero.1 (by rwa [G.card_neighborFinset_eq_degree])]
  · have hwR : (0 : ℝ) < G.degree w := Nat.cast_pos.2 (Nat.pos_of_ne_zero hw)
    rw [rwDriftLaplacian_def, abs_mul, abs_of_nonneg (inv_nonneg.2 hwR.le)]
    calc (G.degree w : ℝ)⁻¹ * |∑ u ∈ G.neighborFinset w, (f u - f w)|
        ≤ (G.degree w : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset w, |f u - f w| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (G.degree w : ℝ)⁻¹ * ∑ _u ∈ G.neighborFinset w, (1 : ℝ) := by
          gcongr with u hu; exact hf u w ((G.mem_neighborFinset w u).1 hu).symm
      _ = 1 := by simp only [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
          mul_one]; exact inv_mul_cancel₀ hwR.ne'

/-- For any two vertices of positive degree in a connected finite graph, the map
`ε ↦ G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y)` is `2`-Lipschitz on
`[0, 1]`. -/
theorem abs_graphTransportDist_lazyWalkMass_sub_le (hconn : G.Connected) {x y : V}
    (hx : 0 < G.degree x) (hy : 0 < G.degree y) {ε₁ ε₂ : ℝ}
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    |G.graphTransportDist (lazyWalkMass G ε₁ x) (lazyWalkMass G ε₁ y) -
        G.graphTransportDist (lazyWalkMass G ε₂ x) (lazyWalkMass G ε₂ y)| ≤ 2 * |ε₁ - ε₂| := by
  have hside : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      G.graphTransportDist (lazyWalkMass G a x) (lazyWalkMass G a y) -
        G.graphTransportDist (lazyWalkMass G b x) (lazyWalkMass G b y) ≤ 2 * |a - b| := by
    intro a b ha0 ha1 hb0 hb1
    obtain ⟨f, hflip, hfeq⟩ := G.exists_lipschitz_sum_mul_sub_eq_graphTransportDist hconn
      (isWeightVec_lazyWalkMass G ha0 ha1 hx) (isWeightVec_lazyWalkMass G ha0 ha1 hy)
    have hle := G.sum_mul_sub_le_graphTransportDist hconn
      (isWeightVec_lazyWalkMass G hb0 hb1 hx) (isWeightVec_lazyWalkMass G hb0 hb1 hy) hflip
    rw [sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian G a hx hy f] at hfeq
    rw [sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian G b hx hy f] at hle
    have hlap : |G.rwDriftLaplacian f y - G.rwDriftLaplacian f x| ≤ 2 := (abs_sub _ _).trans
      (add_le_add (abs_rwDriftLaplacian_le_one G hflip y) (abs_rwDriftLaplacian_le_one G hflip x)
        |>.trans_eq (by norm_num))
    calc G.graphTransportDist (lazyWalkMass G a x) (lazyWalkMass G a y) -
          G.graphTransportDist (lazyWalkMass G b x) (lazyWalkMass G b y)
        ≤ (b - a) * (G.rwDriftLaplacian f y - G.rwDriftLaplacian f x) := by linarith
      _ ≤ |a - b| * |G.rwDriftLaplacian f y - G.rwDriftLaplacian f x| := by
          rw [← abs_sub_comm b a, ← abs_mul]; exact le_abs_self _
      _ ≤ 2 * |a - b| := by nlinarith [abs_nonneg (a - b)]
  exact abs_le.2 ⟨by have := hside hε₂0 hε₂1 hε₁0 hε₁1; rw [abs_sub_comm] at this; linarith,
    hside hε₁0 hε₁1 hε₂0 hε₂1⟩

/-- Continuity of `ε ↦ G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y)` on
`[0, 1]` for vertices of positive degree in a connected finite graph. -/
theorem continuousOn_graphTransportDist_lazyWalkMass (hconn : G.Connected) {x y : V}
    (hx : 0 < G.degree x) (hy : 0 < G.degree y) :
    ContinuousOn (fun ε ↦ G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y))
      (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]; intro ε hε δ hδ
  refine ⟨δ / 2, half_pos hδ, fun t ht hdist ↦ ?_⟩; rw [Real.dist_eq] at hdist ⊢
  calc |G.graphTransportDist (lazyWalkMass G t x) (lazyWalkMass G t y) -
          G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y)|
      ≤ 2 * |t - ε| := abs_graphTransportDist_lazyWalkMass_sub_le G hconn hx hy ht.1 ht.2 hε.1 hε.2
    _ < δ := by linarith

private lemma graphTransportDist_lazyWalkMass_eq_of_approx (hconn : G.Connected) {x y : V}
    (hxy : G.Adj x y) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hseq : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧ |ε - t| ≤ δ) :
    G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) =
      1 - ε * G.linLuYauRicci x y := by
  by_contra hne
  let err := |G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) -
    (1 - ε * G.linLuYauRicci x y)|
  have hpos : 0 < err := abs_pos.2 (sub_ne_zero.2 hne)
  let C : ℝ := 2 + |G.linLuYauRicci x y|; have hC : 0 < C := by positivity
  let δ : ℝ := min (1 / 4) (err / (2 * C))
  obtain ⟨t, ht0, ht_half, hdist⟩ := hseq δ (lt_min (by norm_num) (div_pos hpos (by positivity)))
    (min_le_left _ _)
  have hlip := abs_graphTransportDist_lazyWalkMass_sub_le G hconn (G.degree_pos_of_adj hxy)
    (G.degree_pos_of_adj hxy.symm) hε0 (by linarith) ht0.le (by linarith)
  rw [graphTransportDist_lazyWalkMass_eq_of_lt_half G hconn hxy ht0 ht_half] at hlip
  have htri : err ≤ C * δ := calc
    err = |(G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) -
            (1 - t * G.linLuYauRicci x y)) + ((ε - t) * G.linLuYauRicci x y)| := by
          dsimp only [err]; congr 1; ring
    _ ≤ |G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) -
          (1 - t * G.linLuYauRicci x y)| + |(ε - t) * G.linLuYauRicci x y| := abs_add_le _ _
    _ ≤ C * |ε - t| := by rw [abs_mul]; dsimp only [C]; nlinarith
    _ ≤ C * δ := mul_le_mul_of_nonneg_left hdist hC.le
  have hCδ : C * δ ≤ err / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (by field_simp [hC.ne'])
  linarith

/-- For all `0 ≤ ε ≤ 1 / 2`, the transport distance between `lazyWalkMass G ε x` and
`lazyWalkMass G ε y` across an edge `G.Adj x y` of a connected finite graph equals
`1 - ε * G.linLuYauRicci x y`. -/
theorem graphTransportDist_lazyWalkMass_eq_of_le_half (hconn : G.Connected) {x y : V}
    (hxy : G.Adj x y) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) =
      1 - ε * G.linLuYauRicci x y := by
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · exact graphTransportDist_lazyWalkMass_eq_of_approx G hconn hxy hε0 hε1 fun δ hδ0 _ ↦
      ⟨δ, hδ0, by linarith, by rw [zero_sub, abs_neg, abs_of_pos hδ0]⟩
  · rcases eq_or_lt_of_le hε1 with rfl | hε_lt
    · exact graphTransportDist_lazyWalkMass_eq_of_approx G hconn hxy hε0 hε1 fun δ hδ0 _ ↦
        ⟨1 / 2 - δ, by linarith, by linarith,
          by rw [show (1 / 2 : ℝ) - (1 / 2 - δ) = δ by ring, abs_of_pos hδ0]⟩
    · exact graphTransportDist_lazyWalkMass_eq_of_lt_half G hconn hxy hε_pos hε_lt

/-- For `0 ≤ ε ≤ 1 / 2`, `epsOllivierRicci G ε x y = ε * G.linLuYauRicci x y` on every edge
`G.Adj x y` of a connected finite graph. -/
theorem epsOllivierRicci_eq_mul_linLuYauRicci_of_le_half (hconn : G.Connected) {x y : V}
    (hxy : G.Adj x y) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    epsOllivierRicci G ε x y = ε * G.linLuYauRicci x y := by
  rw [epsOllivierRicci_of_adj G ε hxy,
    graphTransportDist_lazyWalkMass_eq_of_le_half G hconn hxy hε0 hε1]
  ring

/-- The limit defining `condensedRicci` exists and equals `G.linLuYauRicci x y` on every edge
`G.Adj x y` of a connected finite graph. -/
theorem tendsto_epsOllivierRicci_div_nhdsWithin (hconn : G.Connected) {x y : V}
    (hxy : G.Adj x y) :
    Filter.Tendsto (fun ε ↦ epsOllivierRicci G ε x y / ε)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (G.linLuYauRicci x y)) := by
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      epsOllivierRicci G ε x y / ε = G.linLuYauRicci x y := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0)
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε hε
    rw [epsOllivierRicci_eq_mul_linLuYauRicci_of_le_half G hconn hxy hε.1.le hε.2.le,
      mul_div_cancel_left₀ _ hε.1.ne']
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- On every edge `G.Adj x y` of a connected finite graph, `condensedRicci G x y` equals
`G.linLuYauRicci x y`. -/
theorem condensedRicci_eq_linLuYauRicci (hconn : G.Connected) {x y : V} (hxy : G.Adj x y) :
    condensedRicci G x y = G.linLuYauRicci x y :=
  (tendsto_epsOllivierRicci_div_nhdsWithin G hconn hxy).limUnder_eq

/-- On every edge `G.Adj x y` of a connected finite graph, `condensedRicci G x y` equals
`2 * epsOllivierRicci G (1 / 2) x y`. -/
theorem condensedRicci_eq_two_mul_half (hconn : G.Connected) {x y : V} (hxy : G.Adj x y) :
    condensedRicci G x y = 2 * epsOllivierRicci G (1 / 2) x y := by
  rw [condensedRicci_eq_linLuYauRicci G hconn hxy,
    epsOllivierRicci_eq_mul_linLuYauRicci_of_le_half G hconn hxy (by norm_num) le_rfl]; ring

/-- Symmetry of `condensedRicci` in its two vertices. -/
theorem condensedRicci_comm (x y : V) : condensedRicci G x y = condensedRicci G y x := by
  simp only [condensedRicci_def, epsOllivierRicci_comm G]

/-- At `ε = 1`, `epsOllivierRicci G 1 x y` coincides with classical Ollivier–Ricci curvature
`G.ollivierRicci x y` on every edge `G.Adj x y` of a connected finite graph. -/
theorem epsOllivierRicci_one_eq_ollivierRicci (hconn : G.Connected) {x y : V}
    (hxy : G.Adj x y) :
    epsOllivierRicci G 1 x y = G.ollivierRicci x y := by
  have hx_wt := isWeightVec_lazyWalkMass G zero_le_one le_rfl (G.degree_pos_of_adj hxy)
  have hy_wt := isWeightVec_lazyWalkMass G zero_le_one le_rfl (G.degree_pos_of_adj hxy.symm)
  rw [epsOllivierRicci_of_adj G 1 hxy, G.ollivierRicci_of_adj hxy,
    G.graphTransportDist_eq_sSup_lipschitz hconn hx_wt hy_wt,
    G.wassersteinEDist_neighborUniformMeasure_toReal_eq_sSup_lipschitz hxy]
  congr 2; ext r; refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [sum_mul_lazyWalkMass_sub G 1 x y f]; ring_nf

/-- Concavity upper bound: for `0 ≤ ε ≤ 1`, `epsOllivierRicci G ε x y ≤ ε * condensedRicci G x y`
on every edge `G.Adj x y` of a connected finite graph. -/
theorem epsOllivierRicci_le_mul_condensedRicci (hconn : G.Connected) {x y : V}
    (hxy : G.Adj x y) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    epsOllivierRicci G ε x y ≤ ε * condensedRicci G x y := by
  have hx := G.degree_pos_of_adj hxy; have hy := G.degree_pos_of_adj hxy.symm
  have hx_quarter := isWeightVec_lazyWalkMass G (ε := 1 / 4) (by norm_num) (by norm_num) hx
  have hy_quarter := isWeightVec_lazyWalkMass G (ε := 1 / 4) (by norm_num) (by norm_num) hy
  obtain ⟨f, hf_lip, hf_eq⟩ :=
    G.exists_lipschitz_sum_mul_sub_eq_graphTransportDist hconn hx_quarter hy_quarter
  have hf1 := optimal_potential_sub_eq_one_of_lt_half G hconn hxy (by norm_num) (by norm_num)
    hf_lip hf_eq
  rw [graphTransportDist_lazyWalkMass_eq_of_lt_half G hconn hxy (by norm_num) (by norm_num),
    sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian G (1 / 4) hx hy f, hf1] at hf_eq
  have hf_lap : G.rwDriftLaplacian f y - G.rwDriftLaplacian f x = G.linLuYauRicci x y := by
    linarith
  have hle := G.sum_mul_sub_le_graphTransportDist hconn
    (isWeightVec_lazyWalkMass G hε0 hε1 hx) (isWeightVec_lazyWalkMass G hε0 hε1 hy) hf_lip
  rw [sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian G ε hx hy f, hf1, hf_lap] at hle
  rw [epsOllivierRicci_of_adj G ε hxy, condensedRicci_eq_linLuYauRicci G hconn hxy]
  linarith

/-- Lower bound (coupling pinching lemma) for `condensedRicci`: any discrete coupling of
`lazyWalkMass G (1 / 2) x` and `lazyWalkMass G (1 / 2) y` yields a lower bound on
`condensedRicci G x y`. -/
theorem le_condensedRicci_of_isDiscreteCoupling (hconn : G.Connected) {x y : V}
    (hxy : G.Adj x y) {P : V → V → ℝ}
    (hP : MeasureTheory.IsDiscreteCoupling (lazyWalkMass G (1 / 2) x)
      (lazyWalkMass G (1 / 2) y) P) :
    2 * (1 - ∑ u, ∑ v, (G.dist u v : ℝ) * P u v) ≤ condensedRicci G x y := by
  rw [condensedRicci_eq_two_mul_half G hconn hxy, epsOllivierRicci_of_adj G (1 / 2) hxy]
  linarith [G.graphTransportDist_le_of_isDiscreteCoupling hP]

/-- Upper bound (Kantorovich potential pinching lemma) for `condensedRicci`: any
edge-`1`-Lipschitz function `f` yields an upper bound on `condensedRicci G x y`. -/
theorem condensedRicci_le_of_lipschitz (hconn : G.Connected) {x y : V} (hxy : G.Adj x y)
    {f : V → ℝ} (hf : ∀ u v, G.Adj u v → |f u - f v| ≤ 1) :
    condensedRicci G x y ≤
      2 * (1 - ∑ z, f z * (lazyWalkMass G (1 / 2) x z - lazyWalkMass G (1 / 2) y z)) := by
  rw [condensedRicci_eq_two_mul_half G hconn hxy, epsOllivierRicci_of_adj G (1 / 2) hxy]
  have hx := isWeightVec_lazyWalkMass G (ε := 1 / 2) (by norm_num) (by norm_num)
    (G.degree_pos_of_adj hxy)
  have hy := isWeightVec_lazyWalkMass G (ε := 1 / 2) (by norm_num) (by norm_num)
    (G.degree_pos_of_adj hxy.symm)
  linarith [G.sum_mul_sub_le_graphTransportDist hconn hx hy hf]

end EquivalenceAndScaling

end Papers.arxiv_1907_06733
