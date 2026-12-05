module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Roverato and Robert Castelo, "Path Weights in Concentration Graphs", arXiv:1907.05781v2,
https://arxiv.org/abs/1907.05781 (Biometrika, 107:705-722, 2020, DOI: 10.1093/biomet/asaa010).
Original paper copyright (c) 2019–2020 Alberto Roverato and Robert Castelo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_1907_05781.InflationFactor
public import Papers.arxiv_1907_05781.PathWeights

/-!
# Generalized Path Weights: Correlations, Inflated Correlations, and Single-Edge Paths

This module formalizes Sections 6.1 and 6.2 of Roverato and Castelo (`arXiv:1907.05781v2`),
extending covariance path weights to diagonal congruences `Γ = Δ S Δ`, the correlation matrix `Ω`,
the inflated correlation matrix `Ω^V`, tree and chordless edge factorizations, and single-edge
networked partial weights.

## Main declarations

### Diagonal congruence and correlation path weights
- `diagonal_mul_mul_diagonal_eq_sum_pathWeight`, `corrMatrix_eq_sum_pathWeight`,
  `inflatedCorrMatrix_eq_sum_pathWeight`: path decompositions for `Δ S Δ`, `Ω`, and `Ω^V`.
- `corrMatrix_partialCov_apply`, `corrMatrix_pathWeight_eq_div_sqrt`: entry formula for
  `Ω_{[A|Aᶜ]}` and scaling formula for `ω(p, Ω)`.
- `pathWeight_corrMatrix_eq_partialCov_mul`,
  `pathWeight_corrMatrix_partialCov_eq_partialCorrEntry_of_isChordless`,
  `pathWeight_corrMatrix_eq_partialCorrEntry_mul_of_isChordless`,
  `pathWeight_corrMatrix_eq_corrMatrix_of_unique_path`,
  `corrMatrix_eq_partialCorrEntry_mul_of_unique_path`, `one_le_inflationFactorCompl_div_sqrt`,
  `sign_corrMatrix_eq_sign_partialCorrEntry_of_unique_path`,
  `abs_partialCorrEntry_le_abs_corrMatrix_of_unique_path`: Proposition 6.2 and its sign and
  magnitude corollaries.
- `partialCovEntry_singleton_eq_zero_of_not_nonempty_induce`, `corrMatrix_eq_edgeProd_of_isTree`,
  `corrMatrix_eq_prod_edgeFinset_of_isTree`, `partialCorrEntry_compl_eq_edgeProd_of_isChordless`:
  tree correlation and chordless partial-correlation edge product factorizations.

### Inflated correlation path weights and single-edge paths
- `edgeProd_partialCorrMatrix_eq_prod_edgeFinset`: undirected product form of
  `edgeProd (partialCorrMatrix S) p`.
- `pathWeight_inflatedCorrMatrix_eq`, `pathWeight_inflatedCorrMatrix_eq_prod_edgeFinset`,
  `pathWeight_inflatedCorrMatrix_partialCov_eq`, `pathWeight_inflatedCorrMatrix_eq_partialCov_mul`,
  `pathWeight_inflatedCorrMatrix_partialCov_eq_entry_of_isChordless`,
  `pathWeight_inflatedCorrMatrix_eq_entry_mul_of_isChordless`,
  `pathWeight_inflatedCorrMatrix_eq_entry_of_unique_path`,
  `inflatedCorrMatrix_eq_partialCov_mul_of_unique_path`: Theorem 6.3.
- `pathWeight_eq_sqrt_partialCov_mul_pathWeight_inflatedCorrMatrix`,
  `exists_posDef_pathWeight_ne_sqrt_self_partialCov_mul`,
  `pathWeight_inflatedCorrMatrix_div_eq_inflationFactorCompl`: scaling link between `ω(p, S)` and
  `ω(p, Ω^V)`, counterexample to the repeated-subscript typo, and ratio
  `ω(p, Ω^V) / ω(p, Ω^P_{PP·Pᶜ}) = IF_P`.
- `pathWeight_single_edge`, `inflatedCorrMatrix_partialCov_pair_apply`,
  `pathWeight_inflatedCorrMatrix_single_edge`,
  `exists_posDef_networked_partialCorr_ne_pathWeight_corrMatrix`: single-edge path weights,
  networked inflated partial correlations, and separation from networked partial correlations.

## Source correspondence

- Section 6.1:
  - Proposition 6.2 (Eqs. (17)–(20)): `pathWeight_corrMatrix_eq_partialCov_mul`,
    `pathWeight_corrMatrix_eq_partialCorrEntry_mul_of_isChordless`,
    `corrMatrix_eq_partialCorrEntry_mul_of_unique_path`, `corrMatrix_eq_edgeProd_of_isTree`,
    `partialCorrEntry_compl_eq_edgeProd_of_isChordless`.
  - Theorem 6.3 (Eqs. (21)–(25)): `pathWeight_inflatedCorrMatrix_eq`,
    `pathWeight_inflatedCorrMatrix_partialCov_eq`,
    `pathWeight_inflatedCorrMatrix_eq_partialCov_mul`,
    `pathWeight_inflatedCorrMatrix_eq_entry_mul_of_isChordless`,
    `inflatedCorrMatrix_eq_partialCov_mul_of_unique_path`.
- Section 6.2 (Eq. (26)): `pathWeight_single_edge`, `pathWeight_inflatedCorrMatrix_single_edge`,
  `exists_posDef_networked_partialCorr_ne_pathWeight_corrMatrix`.

## Formalization notes

- Section 6.1 (line 529 of `roverato-castelo-final-arxiv.tex`, `arXiv:1907.05781v2`): prints
  `√(σ_{xx·V \ {x}} σ_{xx·V \ {x}})` instead of `√(σ_{xx·V \ {x}} σ_{yy·V \ {y}})` in the
  scaling identity for `ω(p, S)` (`pathWeight_eq_sqrt_partialCov_mul_pathWeight_inflatedCorrMatrix`,
  counterexample `exists_posDef_pathWeight_ne_sqrt_self_partialCov_mul`).
-/

public section

open Matrix
open scoped Matrix Papers.arxiv_1907_05781

namespace Papers.arxiv_1907_05781

section Helpers

private lemma posDef_isSymm_gw {V : Type*} {S : Matrix V V ℝ} (hS : S.PosDef) : S.IsSymm := by
  rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hS.isHermitian.eq

private lemma partialCorrMatrix_symm {V : Type*} [Fintype V] [DecidableEq V]
    {S : Matrix V V ℝ} (hS : S.PosDef) (u v : V) :
    partialCorrMatrix S u v = partialCorrMatrix S v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · have h := congrFun (congrFun (posDef_one_sub_partialCorrMatrix hS).isHermitian v) u
    simpa [Matrix.sub_apply, Matrix.one_apply_ne huv, Matrix.one_apply_ne (Ne.symm huv)] using h

private lemma walk_edgeProd_one_sub {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (R : Matrix V V ℝ) :
    ∀ {x y : V} (w : G.Walk x y),
      edgeProd (1 - R) w = (-1 : ℝ) ^ w.length * edgeProd R w
  | _, _, .nil => by simp
  | u, _, .cons (v := w) huv q => by
    have huv_ne : u ≠ w := huv.ne
    rw [edgeProd_cons, edgeProd_cons,
      SimpleGraph.Walk.length_cons, Matrix.sub_apply, Matrix.one_apply_ne huv_ne, zero_sub,
      walk_edgeProd_one_sub R q, pow_succ]
    ring

private lemma walk_edgeProd_eq_prod_range_getVert {V : Type*} {G : SimpleGraph V}
    (A : Matrix V V ℝ) :
    ∀ {x y : V} (w : G.Walk x y),
      edgeProd A w = ∏ t ∈ Finset.range w.length, A (w.getVert t) (w.getVert (t + 1))
  | _, _, .nil => by simp
  | u, _, .cons huv q => by
    rw [edgeProd_cons, SimpleGraph.Walk.length_cons,
      Finset.prod_range_succ', walk_edgeProd_eq_prod_range_getVert A q]
    simp [mul_comm]

private lemma isAdaptedTo_partialCov_compl {V : Type*} [Fintype V] [DecidableEq V]
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V} (hG : IsAdaptedTo S⁻¹ G)
    (A : Finset V) :
    IsAdaptedTo (partialCov S A Aᶜ)⁻¹ (G.induce (A : Set V)) := by
  rw [inv_partialCov_compl hS A]
  exact hG.principalSubmatrix A

/-- Undirected edge-product formula for `edgeProd (partialCorrMatrix S) p` along a simple path
`p`: `p.edgeProd R = ∏_{e ∈ E(p)} ρ_{e·V \ e}`. -/
theorem edgeProd_partialCorrMatrix_eq_prod_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    edgeProd (partialCorrMatrix S) p.1 =
      ∏ e ∈ (edgeFinset p.1),
        Sym2.lift ⟨fun u v ↦ partialCorrEntry S ({u, v}ᶜ : Finset V) u v, by
          intro u v
          dsimp only
          by_cases huv : u = v
          · subst huv; rfl
          · rw [← partialCorrMatrix_apply_eq_partialCorrEntry hS huv,
              ← partialCorrMatrix_apply_eq_partialCorrEntry hS (Ne.symm huv)]
            exact partialCorrMatrix_symm hS u v⟩ e := by
  have hR_symm : (partialCorrMatrix S).IsSymm := by
    ext u v
    exact partialCorrMatrix_symm hS v u
  rw [edgeProd_eq_prod_edgeFinset hR_symm p.1 p.2,
    ← edgeFinset_def]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by
      rw [mem_edgeFinset] at he
      exact G.ne_of_adj (p.1.adj_of_mem_edges he)
    simp only [Sym2.lift_mk]
    exact partialCorrMatrix_apply_eq_partialCorrEntry hS huv

end Helpers

section DiagonalAndCorrelationWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Covariance path decomposition under diagonal congruence `Γ = Δ S Δ`:
`Γ x y = ∑ p : G.Path x y, ω(p, Γ)` and equals `∑ p : G.Path x y, d x * d y * ω(p, S)`. -/
theorem diagonal_mul_mul_diagonal_eq_sum_pathWeight {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsAdaptedTo S⁻¹ G)
    {d : V → ℝ} (hd : ∀ v, d v ≠ 0) (x y : V) :
    (diagonal d * S * diagonal d) x y =
        ∑ p : G.Path x y, pathWeight (diagonal d * S * diagonal d) p.1 ∧
      (diagonal d * S * diagonal d) x y =
        ∑ p : G.Path x y, d x * d y * pathWeight S p.1 := by
  have hGPos : (diagonal d * S * diagonal d).PosDef := posDef_diagonal_mul_mul_diagonal hS hd
  have hGAdapt : IsAdaptedTo (diagonal d * S * diagonal d)⁻¹ G := by
    rw [inv_diagonal_mul_mul_diagonal hS hd]
    exact hG.diagonal_mul_mul_diagonal _ _
  have hsum := cov_eq_sum_pathWeight hGPos G hGAdapt x y
  refine ⟨hsum, ?_⟩
  rw [hsum]
  exact Finset.sum_congr rfl fun p _ ↦ pathWeight_diagonal_mul_mul_diagonal hS hd p

/-- Path decomposition of the correlation matrix `Ω`:
`corrMatrix S x y = ∑ p : G.Path x y, pathWeight (corrMatrix S) p.1`. -/
theorem corrMatrix_eq_sum_pathWeight {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsAdaptedTo S⁻¹ G) (x y : V) :
    corrMatrix S x y = ∑ p : G.Path x y, pathWeight (corrMatrix S) p.1 := by
  rw [corrMatrix_def]
  exact (diagonal_mul_mul_diagonal_eq_sum_pathWeight hS hG
    (fun v ↦ inv_ne_zero (Real.sqrt_pos.mpr hS.diag_pos).ne') x y).1

/-- Path decomposition of the inflated correlation matrix `Ω^V`:
`inflatedCorrMatrix S x y = ∑ p : G.Path x y, pathWeight (inflatedCorrMatrix S) p.1`. -/
theorem inflatedCorrMatrix_eq_sum_pathWeight {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsAdaptedTo S⁻¹ G) (x y : V) :
    inflatedCorrMatrix S x y =
      ∑ p : G.Path x y, pathWeight (inflatedCorrMatrix S) p.1 := by
  rw [inflatedCorrMatrix_eq hS]
  exact (diagonal_mul_mul_diagonal_eq_sum_pathWeight hS hG
    (fun v ↦ (Real.sqrt_pos.mpr hS.inv.diag_pos).ne') x y).1

/-- Entry formula for the correlation matrix `Ω_{[A|Aᶜ]}` of the conditional covariance
`S_{AA·Aᶜ}`: its `(u, v)` entry equals the partial correlation `ρ_{uv·Aᶜ}`. -/
theorem corrMatrix_partialCov_apply {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) (u v : A) :
    corrMatrix (partialCov S A Aᶜ) u v = partialCorrEntry S Aᶜ u.1 v.1 := by
  have hM : (partialCov S A Aᶜ).PosDef := posDef_partialCov hS disjoint_compl_right
  rw [corrMatrix_apply_eq_div_sqrt hM, partialCov_apply, partialCov_apply, partialCov_apply,
    partialCorrEntry_def]

/-- Scaling relation between correlation path weights and covariance path weights:
`ω(p, Ω) = ω(p, S) / √(S_{xx} S_{yy})`. -/
theorem corrMatrix_pathWeight_eq_div_sqrt {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight (corrMatrix S) p.1 = pathWeight S p.1 / Real.sqrt (S x x * S y y) := by
  have hd : ∀ v : V, (Real.sqrt (S v v))⁻¹ ≠ 0 :=
    fun v ↦ inv_ne_zero (Real.sqrt_pos.mpr hS.diag_pos).ne'
  rw [corrMatrix_def, pathWeight_diagonal_mul_mul_diagonal hS hd p,
    Real.sqrt_mul hS.diag_pos.le, div_eq_mul_inv, mul_inv]
  ring

/-- Factorization of a correlation path weight into its conditional correlation path weight and
inflation-factor ratio: `ω(p, Ω) = ω(p, Ω_{[P|Pᶜ]}) * (IF_P / √(IF_x^{Pᶜ} * IF_y^{Pᶜ}))`. -/
theorem pathWeight_corrMatrix_eq_partialCov_mul {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight (corrMatrix S) p.1 =
      pathWeight (corrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ))
          (pathInduceEquiv G (vertexFinset p.1) ⟨x, start_mem_vertexFinset p.1⟩
            ⟨y, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1 *
        (inflationFactorCompl S (vertexFinset p.1) /
          Real.sqrt (inflationFactor S {x} (vertexFinset p.1)ᶜ *
            inflationFactor S {y} (vertexFinset p.1)ᶜ)) := by
  set P := (vertexFinset p.1)
  let xP : P := ⟨x, start_mem_vertexFinset p.1⟩
  let yP : P := ⟨y, end_mem_vertexFinset p.1⟩
  let pP := (pathInduceEquiv G P xP yP ⟨p, subset_rfl⟩).1
  have hM : (partialCov S P Pᶜ).PosDef := posDef_partialCov hS disjoint_compl_right
  have hx_not : x ∉ Pᶜ := Finset.notMem_compl.mpr (start_mem_vertexFinset p.1)
  have hy_not : y ∉ Pᶜ := Finset.notMem_compl.mpr (end_mem_vertexFinset p.1)
  have hx_cov_pos : 0 < partialCovEntry S Pᶜ x x := partialCovEntry_self_pos hS hx_not
  have hy_cov_pos : 0 < partialCovEntry S Pᶜ y y := partialCovEntry_self_pos hS hy_not
  have hx_pos : 0 < S x x := hS.diag_pos
  have hy_pos : 0 < S y y := hS.diag_pos
  have hIFx : inflationFactor S {x} Pᶜ = S x x / partialCovEntry S Pᶜ x x :=
    inflationFactor_singleton_left hS hx_not
  have hIFy : inflationFactor S {y} Pᶜ = S y y / partialCovEntry S Pᶜ y y :=
    inflationFactor_singleton_left hS hy_not
  have hw_corr : pathWeight (corrMatrix S) p.1 =
      pathWeight S p.1 / Real.sqrt (S x x * S y y) :=
    corrMatrix_pathWeight_eq_div_sqrt hS p
  have hw_part :
      pathWeight (corrMatrix (partialCov S P Pᶜ)) pP =
        pathWeight (partialCov S P Pᶜ) pP /
          Real.sqrt (partialCovEntry S Pᶜ x x * partialCovEntry S Pᶜ y y) := by
    rw [corrMatrix_pathWeight_eq_div_sqrt hM
      (pathInduceEquiv G P xP yP ⟨p, subset_rfl⟩), partialCov_apply, partialCov_apply]
  rw [hw_corr, hw_part, pathWeight_eq_partialCov_compl_mul_inflationFactorCompl hS p, hIFx, hIFy]
  have hsqrt_rel :
      Real.sqrt ((S x x / partialCovEntry S Pᶜ x x) * (S y y / partialCovEntry S Pᶜ y y)) =
        Real.sqrt (S x x * S y y) /
          Real.sqrt (partialCovEntry S Pᶜ x x * partialCovEntry S Pᶜ y y) := by
    rw [div_mul_div_comm, Real.sqrt_div (mul_nonneg hx_pos.le hy_pos.le)]
  rw [hsqrt_rel]
  have hSxy_ne : Real.sqrt (S x x * S y y) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hx_pos hy_pos)).ne'
  have hPxy_ne : Real.sqrt (partialCovEntry S Pᶜ x x * partialCovEntry S Pᶜ y y) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hx_cov_pos hy_cov_pos)).ne'
  field_simp [hSxy_ne, hPxy_ne]
  ring

/-- Conditional correlation path weight on a chordless path: for a chordless path `p` from `x`
to `y` in `G` (with `S⁻¹` adapted to `G`), `ω(p, Ω_{[P|Pᶜ]}) = ρ_{xy·Pᶜ}`. -/
theorem pathWeight_corrMatrix_partialCov_eq_partialCorrEntry_of_isChordless
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (hc : p.1.IsChordless) :
    pathWeight (corrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ))
        (pathInduceEquiv G (vertexFinset p.1) ⟨x, start_mem_vertexFinset p.1⟩
          ⟨y, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1 =
      partialCorrEntry S (vertexFinset p.1)ᶜ x y := by
  set P := (vertexFinset p.1)
  let xP : P := ⟨x, start_mem_vertexFinset p.1⟩
  let yP : P := ⟨y, end_mem_vertexFinset p.1⟩
  have hM : (partialCov S P Pᶜ).PosDef := posDef_partialCov hS disjoint_compl_right
  rw [corrMatrix_pathWeight_eq_div_sqrt hM (pathInduceEquiv G P xP yP ⟨p, subset_rfl⟩),
    pathWeight_partialCov_compl_eq_partialCovEntry_of_isChordless hS hG p hc,
    partialCov_apply, partialCov_apply, partialCorrEntry_def]

/-- Chordless correlation path weight factorization: for a chordless path `p` from `x` to `y` in
`G` (with `S⁻¹` adapted to `G`), `ω(p, Ω) = ρ_{xy·Pᶜ} * (IF_P / √(IF_x^{Pᶜ} * IF_y^{Pᶜ}))`. -/
theorem pathWeight_corrMatrix_eq_partialCorrEntry_mul_of_isChordless
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (hc : p.1.IsChordless) :
    pathWeight (corrMatrix S) p.1 =
      partialCorrEntry S (vertexFinset p.1)ᶜ x y *
        (inflationFactorCompl S (vertexFinset p.1) /
          Real.sqrt (inflationFactor S {x} (vertexFinset p.1)ᶜ *
            inflationFactor S {y} (vertexFinset p.1)ᶜ)) := by
  rw [pathWeight_corrMatrix_eq_partialCov_mul hS p,
    pathWeight_corrMatrix_partialCov_eq_partialCorrEntry_of_isChordless hS hG p hc]

/-- Unique-path correlation weight identity: if `p` is the unique path between `x` and `y` in `G`
and `S⁻¹` is adapted to `G`, then `ω(p, Ω) = ρ_{xy}`. -/
theorem pathWeight_corrMatrix_eq_corrMatrix_of_unique_path
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (huniq : ∀ q : G.Path x y, q = p) :
    pathWeight (corrMatrix S) p.1 = corrMatrix S x y := by
  rw [corrMatrix_pathWeight_eq_div_sqrt hS p,
    pathWeight_eq_cov_of_unique_path hS hG p huniq,
    corrMatrix_apply_eq_div_sqrt hS x y]

/-- Unique-path correlation factorization: if `p` is the unique path between `x` and `y` in `G`
and `S⁻¹` is adapted to `G`, then `ρ_{xy} = ρ_{xy·Pᶜ} * (IF_P / √(IF_x^{Pᶜ} * IF_y^{Pᶜ}))`. -/
theorem corrMatrix_eq_partialCorrEntry_mul_of_unique_path
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (huniq : ∀ q : G.Path x y, q = p) :
    corrMatrix S x y =
      partialCorrEntry S (vertexFinset p.1)ᶜ x y *
        (inflationFactorCompl S (vertexFinset p.1) /
          Real.sqrt (inflationFactor S {x} (vertexFinset p.1)ᶜ *
            inflationFactor S {y} (vertexFinset p.1)ᶜ)) := by
  have hc : p.1.IsChordless :=
    (isChordless_iff_unique_in_vertexFinset p).mpr fun q _ ↦ huniq q
  rw [← pathWeight_corrMatrix_eq_corrMatrix_of_unique_path hS hG p huniq]
  exact pathWeight_corrMatrix_eq_partialCorrEntry_mul_of_isChordless hS hG p hc

/-- Lower bound `1 ≤ IF_P / √(IF_x^{Pᶜ} * IF_y^{Pᶜ})` on the correlation inflation-factor ratio
for any path `p` from `x` to `y`. -/
theorem one_le_inflationFactorCompl_div_sqrt {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    1 ≤ inflationFactorCompl S (vertexFinset p.1) /
      Real.sqrt (inflationFactor S {x} (vertexFinset p.1)ᶜ *
        inflationFactor S {y} (vertexFinset p.1)ᶜ) := by
  set P := (vertexFinset p.1)
  have hx_sub : ({x} : Finset V) ⊆ P := Finset.singleton_subset_iff.mpr (start_mem_vertexFinset p.1)
  have hy_sub : ({y} : Finset V) ⊆ P := Finset.singleton_subset_iff.mpr (end_mem_vertexFinset p.1)
  have hIFx_ge : 1 ≤ inflationFactor S {x} Pᶜ :=
    one_le_inflationFactor hS (disjoint_compl_right.mono_left hx_sub)
  have hIFy_ge : 1 ≤ inflationFactor S {y} Pᶜ :=
    one_le_inflationFactor hS (disjoint_compl_right.mono_left hy_sub)
  have hIFx_le : inflationFactor S {x} Pᶜ ≤ inflationFactorCompl S P := by
    rw [inflationFactorCompl_def]
    exact inflationFactor_mono_left hS hx_sub disjoint_compl_right
  have hIFy_le : inflationFactor S {y} Pᶜ ≤ inflationFactorCompl S P := by
    rw [inflationFactorCompl_def]
    exact inflationFactor_mono_left hS hy_sub disjoint_compl_right
  have hIFP_nonneg : 0 ≤ inflationFactorCompl S P := le_trans zero_le_one (hIFx_ge.trans hIFx_le)
  have hsqrt_pos : 0 < Real.sqrt (inflationFactor S {x} Pᶜ * inflationFactor S {y} Pᶜ) :=
    Real.sqrt_pos.mpr (mul_pos (lt_of_lt_of_le zero_lt_one hIFx_ge)
      (lt_of_lt_of_le zero_lt_one hIFy_ge))
  have hprod_le : inflationFactor S {x} Pᶜ * inflationFactor S {y} Pᶜ ≤
      inflationFactorCompl S P ^ 2 := by
    rw [sq]
    exact mul_le_mul hIFx_le hIFy_le (le_trans zero_le_one hIFy_ge) hIFP_nonneg
  have hsqrt_le : Real.sqrt (inflationFactor S {x} Pᶜ * inflationFactor S {y} Pᶜ) ≤
      inflationFactorCompl S P := by
    simpa only [Real.sqrt_sq hIFP_nonneg] using Real.sqrt_le_sqrt hprod_le
  exact (one_le_div hsqrt_pos).mpr hsqrt_le

/-- When `p` is the unique path between `x` and `y` in `G` and `S⁻¹` is adapted to `G`,
the marginal correlation `ρ_{xy}` and partial correlation `ρ_{xy·Pᶜ}` have the same sign. -/
theorem sign_corrMatrix_eq_sign_partialCorrEntry_of_unique_path
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (huniq : ∀ q : G.Path x y, q = p) :
    SignType.sign (corrMatrix S x y) =
      SignType.sign (partialCorrEntry S (vertexFinset p.1)ᶜ x y) := by
  have hpos : 0 < inflationFactorCompl S (vertexFinset p.1) /
      Real.sqrt (inflationFactor S {x} (vertexFinset p.1)ᶜ *
        inflationFactor S {y} (vertexFinset p.1)ᶜ) :=
    lt_of_lt_of_le zero_lt_one (one_le_inflationFactorCompl_div_sqrt hS p)
  rw [corrMatrix_eq_partialCorrEntry_mul_of_unique_path hS hG p huniq, _root_.sign_mul,
    _root_.sign_pos hpos, mul_one]

/-- When `p` is the unique path between `x` and `y` in `G` and `S⁻¹` is adapted to `G`,
`|ρ_{xy·Pᶜ}| ≤ |ρ_{xy}|`. -/
theorem abs_partialCorrEntry_le_abs_corrMatrix_of_unique_path
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (huniq : ∀ q : G.Path x y, q = p) :
    |partialCorrEntry S (vertexFinset p.1)ᶜ x y| ≤ |corrMatrix S x y| := by
  have hge := one_le_inflationFactorCompl_div_sqrt hS p
  rw [corrMatrix_eq_partialCorrEntry_mul_of_unique_path hS hG p huniq, abs_mul,
    abs_of_nonneg (le_trans zero_le_one hge)]
  exact le_mul_of_one_le_right (abs_nonneg _) hge

end DiagonalAndCorrelationWeights

section TreeAndChordlessCorrelationFactorization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex-separation Markov identity: if `S⁻¹` is adapted to `G` and there is no path from `x`
to `y` in `G[V \ {z}]`, then `σ_{xy·{z}} = 0` and `ρ_{xy} = ρ_{xz} ρ_{zy}`. -/
theorem partialCovEntry_singleton_eq_zero_of_not_nonempty_induce
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) (z : V) (x y : ({z}ᶜ : Finset V))
    (hempty : IsEmpty ((G.induce (({z}ᶜ : Finset V) : Set V)).Path x y)) :
    partialCovEntry S ({z} : Finset V) x.1 y.1 = 0 ∧
      corrMatrix S x.1 y.1 = corrMatrix S x.1 z * corrMatrix S z y.1 := by
  classical
  have hsum := partialCovEntry_compl_eq_sum_pathWeight_induce hS hG ({z}ᶜ : Finset V) x y
  rw [compl_compl, Fintype.sum_empty] at hsum
  refine ⟨hsum, ?_⟩
  have hcov : S x.1 y.1 = S x.1 z * (S z z)⁻¹ * S z y.1 := by
    have hdef : S x.1 y.1 - S x.1 z * ((principalSubmatrix S {z})⁻¹ *ᵥ
        (fun _ : ({z} : Finset V) ↦ S z y.1)) ⟨z, Finset.mem_singleton_self z⟩ = 0 := by
      have hvec : (fun b : ({z} : Finset V) ↦ S b.1 y.1) = fun _ ↦ S z y.1 :=
        funext fun b ↦ by rw [Finset.mem_singleton.mp b.2]
      have hsum' := hsum
      rw [partialCovEntry_def] at hsum'
      have hdot : (fun b : ({z} : Finset V) ↦ S x.1 b.1) ⬝ᵥ
          ((principalSubmatrix S {z})⁻¹ *ᵥ (fun b : ({z} : Finset V) ↦ S b.1 y.1)) =
          S x.1 z * ((principalSubmatrix S {z})⁻¹ *ᵥ
            (fun _ : ({z} : Finset V) ↦ S z y.1)) ⟨z, Finset.mem_singleton_self z⟩ := by
        rw [dotProduct, Finset.sum_eq_single ⟨z, Finset.mem_singleton_self z⟩]
        · rw [hvec]
        · intro b _ hb
          exact (hb (Subtype.ext (Finset.mem_singleton.mp b.2))).elim
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      linarith
    have hinv_z : (principalSubmatrix S {z})⁻¹ =
        Matrix.of (fun (_ _ : ({z} : Finset V)) ↦ (S z z)⁻¹) := by
      apply inv_eq_right_inv
      ext ⟨a, ha⟩ ⟨b, hb⟩
      have ha' := Finset.mem_singleton.mp ha
      have hb' := Finset.mem_singleton.mp hb
      subst ha'; subst hb'
      simp [Matrix.mul_apply, principalSubmatrix_apply, mul_inv_cancel₀ hS.diag_pos.ne']
    rw [hinv_z] at hdef
    have hmulv : (Matrix.of (fun (_ _ : ({z} : Finset V)) ↦ (S z z)⁻¹) *ᵥ
        (fun _ : ({z} : Finset V) ↦ S z y.1)) ⟨z, Finset.mem_singleton_self z⟩ =
        (S z z)⁻¹ * S z y.1 := by
      rw [mulVec, dotProduct, Finset.sum_eq_single ⟨z, Finset.mem_singleton_self z⟩]
      · simp
      · intro b _ hb
        exact (hb (Subtype.ext (Finset.mem_singleton.mp b.2))).elim
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hmulv] at hdef
    linarith
  have hz_pos : 0 < S z z := hS.diag_pos
  have hx_pos : 0 < S x.1 x.1 := hS.diag_pos
  have hy_pos : 0 < S y.1 y.1 := hS.diag_pos
  rw [corrMatrix_apply_eq_div_sqrt hS, corrMatrix_apply_eq_div_sqrt hS,
    corrMatrix_apply_eq_div_sqrt hS, hcov, Real.sqrt_mul hx_pos.le, Real.sqrt_mul hx_pos.le,
    Real.sqrt_mul hz_pos.le]
  have hsx : Real.sqrt (S x.1 x.1) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
  have hsy : Real.sqrt (S y.1 y.1) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
  have hsz : Real.sqrt (S z z) ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
  have hsz_sq : Real.sqrt (S z z) ^ 2 = S z z := Real.sq_sqrt hz_pos.le
  field_simp [hsx, hsy, hsz]
  rw [hsz_sq]
  ring

private lemma path_mem_support_of_unique_step {G : SimpleGraph V} {x z y : V}
    (hxz : G.Adj x z) (q : G.Walk z y) (hp : (SimpleGraph.Walk.cons hxz q).IsPath)
    (hzy : z ≠ y)
    (huniq : ∀ r : G.Path x y, r = ⟨SimpleGraph.Walk.cons hxz q, hp⟩) :
    IsEmpty ((G.induce (({z}ᶜ : Finset V) : Set V)).Path
      ⟨x, Finset.mem_compl.mpr fun hx ↦ hxz.ne (Finset.mem_singleton.mp hx)⟩
      ⟨y, Finset.mem_compl.mpr fun hy ↦ hzy (Finset.mem_singleton.mp hy).symm⟩) := by
  refine ⟨fun r ↦ ?_⟩
  let x' : ({z}ᶜ : Finset V) :=
    ⟨x, Finset.mem_compl.mpr fun hx ↦ hxz.ne (Finset.mem_singleton.mp hx)⟩
  let y' : ({z}ᶜ : Finset V) :=
    ⟨y, Finset.mem_compl.mpr fun hy ↦ hzy (Finset.mem_singleton.mp hy).symm⟩
  let r' : G.Path x y := ((pathInduceEquiv G ({z}ᶜ : Finset V) x' y').symm r).1
  have hr_eq : r' = ⟨SimpleGraph.Walk.cons hxz q, hp⟩ := huniq r'
  have hz_mem : z ∈ r'.1.support := by
    rw [hr_eq]
    simp [SimpleGraph.Walk.support_cons]
  have hz_not : z ∉ r'.1.support := by
    have hmap : r'.1 = r.1.map (SimpleGraph.Embedding.induce (({z}ᶜ : Finset V) : Set V)).toHom :=
      pathInduceEquiv_symm_apply_val G ({z}ᶜ : Finset V) x' y' r
    have hsupp : r'.1.support =
        r.1.support.map (SimpleGraph.Embedding.induce (({z}ᶜ : Finset V) : Set V)).toHom :=
      (congrArg SimpleGraph.Walk.support hmap).trans (SimpleGraph.Walk.support_map _ _)
    rw [hsupp, List.mem_map]
    rintro ⟨a, _, ha⟩
    change a.1 = z at ha
    exact Finset.mem_compl.mp a.2 (Finset.mem_singleton.mpr ha)
  exact hz_not hz_mem

/-- Tree correlation edge-factorization: if `G` is a tree and `S⁻¹` is adapted to `G`, then for any
path `p : G.Path x y`, the correlation `ρ_{xy}` factorizes as the product of edge correlations
`∏_{e ∈ E(p)} ρ_e`. -/
theorem corrMatrix_eq_edgeProd_of_isTree {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} (hG : IsAdaptedTo S⁻¹ G)
    (hTree : G.IsTree) {x y : V} (p : G.Path x y) :
    corrMatrix S x y = edgeProd (corrMatrix S) p.1 := by
  rcases p with ⟨w, hw⟩
  induction w with
  | nil =>
    rw [edgeProd_nil, corrMatrix_diag hS]
  | @cons u v z huv q ih =>
    have hq : q.IsPath := hw.of_cons
    by_cases hvz : v = z
    · subst hvz
      cases q with
      | nil =>
        rw [edgeProd_cons, edgeProd_nil, mul_one]
      | cons _ _ =>
        exfalso
        exact (List.nodup_cons.mp hq.support_nodup).1 (by simp)
    · have huniq_uvz : ∀ r : G.Path u z, r = ⟨SimpleGraph.Walk.cons huv q, hw⟩ := by
        intro r
        apply Subtype.ext
        exact (hTree.existsUnique_path u z).unique r.2 hw
      have hempty := path_mem_support_of_unique_step huv q hw hvz huniq_uvz
      have hsep := (partialCovEntry_singleton_eq_zero_of_not_nonempty_induce hS hG v
        ⟨u, Finset.mem_compl.mpr fun hu ↦ huv.ne (Finset.mem_singleton.mp hu)⟩
        ⟨z, Finset.mem_compl.mpr fun hz ↦ hvz (Finset.mem_singleton.mp hz).symm⟩
        hempty).2
      rw [hsep, edgeProd_cons, ih hq]

/-- Undirected edge-product form of `corrMatrix_eq_edgeProd_of_isTree`. -/
theorem corrMatrix_eq_prod_edgeFinset_of_isTree {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} (hG : IsAdaptedTo S⁻¹ G)
    (hTree : G.IsTree) {x y : V} (p : G.Path x y) :
    corrMatrix S x y =
      ∏ e ∈ (edgeFinset p.1),
        Sym2.lift ⟨fun u v ↦ corrMatrix S u v,
          fun u v ↦ congrFun (congrFun (posDef_corrMatrix hS).isHermitian v) u⟩ e := by
  rw [corrMatrix_eq_edgeProd_of_isTree hS hG hTree p,
    edgeProd_eq_prod_edgeFinset (posDef_isSymm_gw (posDef_corrMatrix hS)) p.1 p.2,
    edgeFinset_def]

omit [Fintype V] in
private lemma mem_support_of_chordless_prefix {G : SimpleGraph V} {x y : V}
    (p : G.Path x y) (hc : p.1.IsChordless) {i j k : ℕ}
    (hik : i < k) (hkj : k < j) (hj : j ≤ p.1.length)
    (q : G.Path (p.1.getVert i) (p.1.getVert j)) (hq : (vertexFinset q.1) ⊆ (vertexFinset p.1)) :
    p.1.getVert k ∈ q.1.support := by
  classical
  by_contra hnot
  let R : Finset ℕ := (Finset.range (q.1.length + 1)).filter
    fun r ↦ ∃ m < k, q.1.getVert r = p.1.getVert m
  have h0_mem : 0 ∈ R := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ _, i, hik, SimpleGraph.Walk.getVert_zero q.1⟩
  let r₀ := R.max' ⟨0, h0_mem⟩
  have hr₀_mem : r₀ ∈ R := R.max'_mem ⟨0, h0_mem⟩
  obtain ⟨hr₀_range, m₀, hm₀_lt, hm₀_eq⟩ := Finset.mem_filter.mp hr₀_mem
  have hr₀_le : r₀ ≤ q.1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀_range)
  have hr₀_ne : r₀ ≠ q.1.length := by
    intro hlen
    rw [hlen, SimpleGraph.Walk.getVert_length] at hm₀_eq
    have hinj := p.2.getVert_injOn (show m₀ ≤ p.1.length by omega)
      (show j ≤ p.1.length from hj) hm₀_eq.symm
    omega
  have hr₀_lt : r₀ < q.1.length := lt_of_le_of_ne hr₀_le hr₀_ne
  have hnxt_mem_p : q.1.getVert (r₀ + 1) ∈ p.1.support :=
    mem_vertexFinset.mp (hq (mem_vertexFinset.mpr
      (q.1.getVert_mem_support (r₀ + 1))))
  obtain ⟨n, hn_eq, hn_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hnxt_mem_p
  have hk_le_n : k ≤ n := by
    by_contra hlt
    push Not at hlt
    have hmem' : r₀ + 1 ∈ R := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, n, hlt, hn_eq.symm⟩
    have hle' := R.le_max' (r₀ + 1) hmem'
    omega
  have hn_ne_k : n ≠ k := by
    intro hnk
    apply hnot
    rw [← hnk, hn_eq]
    exact q.1.getVert_mem_support (r₀ + 1)
  have hk_lt_n : k < n := lt_of_le_of_ne hk_le_n hn_ne_k.symm
  have hadj : G.Adj (p.1.getVert m₀) (p.1.getVert n) := by
    rw [← hm₀_eq, hn_eq]
    exact q.1.adj_getVert_succ hr₀_lt
  have hedge : s(p.1.getVert m₀, p.1.getVert n) ∈ p.1.edges :=
    hc.mem_edges (p.1.getVert_mem_support m₀) (p.1.getVert_mem_support n) hadj
  rw [SimpleGraph.Walk.mk_mem_edges_iff_exists] at hedge
  obtain ⟨t, ht_lt, ht_eq⟩ := hedge
  rcases Sym2.eq_iff.mp ht_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm_eq := p.2.getVert_injOn (show t ≤ p.1.length by omega)
      (show m₀ ≤ p.1.length by omega) h1
    have hn_eq' := p.2.getVert_injOn (show t + 1 ≤ p.1.length by omega)
      (show n ≤ p.1.length from hn_le) h2
    omega
  · have hn_eq' := p.2.getVert_injOn (show t ≤ p.1.length by omega)
      (show n ≤ p.1.length from hn_le) h1
    have hm_eq := p.2.getVert_injOn (show t + 1 ≤ p.1.length by omega)
      (show m₀ ≤ p.1.length by omega) h2
    omega

private lemma corrMatrix_partialCov_getVert_eq_prod_of_isChordless {S : Matrix V V ℝ}
    (hS : S.PosDef) {G : SimpleGraph V} (hG : IsAdaptedTo S⁻¹ G) {x y : V}
    (p : G.Path x y) (hc : p.1.IsChordless) :
    ∀ d a : ℕ, a + d ≤ p.1.length →
      ∀ (ha : p.1.getVert a ∈ (vertexFinset p.1))
        (hb : p.1.getVert (a + d) ∈ (vertexFinset p.1)),
      corrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ)
          ⟨p.1.getVert a, ha⟩ ⟨p.1.getVert (a + d), hb⟩ =
        ∏ t ∈ Finset.range d,
          corrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ)
            ⟨p.1.getVert (a + t),
              mem_vertexFinset.mpr (p.1.getVert_mem_support _)⟩
            ⟨p.1.getVert (a + t + 1),
              mem_vertexFinset.mpr (p.1.getVert_mem_support _)⟩ := by
  classical
  set P := (vertexFinset p.1)
  let M := partialCov S P Pᶜ
  have hM : M.PosDef := posDef_partialCov hS disjoint_compl_right
  have hGM : IsAdaptedTo M⁻¹ (G.induce (P : Set V)) := isAdaptedTo_partialCov_compl hS hG P
  intro d
  induction d with
  | zero =>
    intro a _ ha hb
    rw [Finset.range_zero, Finset.prod_empty]
    have hsub : (⟨p.1.getVert (a + 0), hb⟩ : P) = ⟨p.1.getVert a, ha⟩ :=
      Subtype.ext (by simp)
    rw [hsub, corrMatrix_diag hM]
  | succ d ih =>
    cases d with
    | zero =>
      intro a _ ha hb
      simp
    | succ d =>
      intro a had ha hb
      have hmid_mem : p.1.getVert (a + 1) ∈ P :=
        mem_vertexFinset.mpr (p.1.getVert_mem_support (a + 1))
      let zP : P := ⟨p.1.getVert (a + 1), hmid_mem⟩
      have ha_ne : p.1.getVert a ≠ p.1.getVert (a + 1) := fun h ↦ by
        have hinj := p.2.getVert_injOn (show a ≤ p.1.length by omega)
          (show a + 1 ≤ p.1.length by omega) h
        omega
      have hb_ne : p.1.getVert (a + (d + 2)) ≠ p.1.getVert (a + 1) := fun h ↦ by
        have hinj := p.2.getVert_injOn (show a + (d + 2) ≤ p.1.length from had)
          (show a + 1 ≤ p.1.length by omega) h
        omega
      let a' : ({zP}ᶜ : Finset P) :=
        ⟨⟨p.1.getVert a, ha⟩, Finset.mem_compl.mpr fun h ↦
          ha_ne (congrArg Subtype.val (Finset.mem_singleton.mp h))⟩
      let b' : ({zP}ᶜ : Finset P) :=
        ⟨⟨p.1.getVert (a + (d + 2)), hb⟩, Finset.mem_compl.mpr fun h ↦
          hb_ne (congrArg Subtype.val (Finset.mem_singleton.mp h))⟩
      have hempty :
          IsEmpty (((G.induce (P : Set V)).induce (({zP}ᶜ : Finset P) : Set P)).Path a' b') := by
        refine ⟨fun r ↦ ?_⟩
        let r1 : (G.induce (P : Set V)).Path
            ⟨p.1.getVert a, ha⟩ ⟨p.1.getVert (a + (d + 2)), hb⟩ :=
          (pathInduceEquiv (G.induce (P : Set V)) ({zP}ᶜ : Finset P) a' b').symm r
        let r2 : G.Path (p.1.getVert a) (p.1.getVert (a + (d + 2))) :=
          (pathInduceEquiv G P ⟨p.1.getVert a, ha⟩ ⟨p.1.getVert (a + (d + 2)), hb⟩).symm r1
        have hr2_sub : (vertexFinset r2.1) ⊆ P :=
          ((pathInduceEquiv G P ⟨p.1.getVert a, ha⟩
            ⟨p.1.getVert (a + (d + 2)), hb⟩).symm r1).2
        have hz_mem : p.1.getVert (a + 1) ∈ r2.1.support :=
          mem_support_of_chordless_prefix p hc (by omega) (by omega) had r2 hr2_sub
        have hr2_map : r2.1 = r1.1.map (SimpleGraph.Embedding.induce (P : Set V)).toHom :=
          pathInduceEquiv_symm_apply_val G P _ _ r1
        have hr1_map : r1.1 = r.1.map
            (SimpleGraph.Embedding.induce (({zP}ᶜ : Finset P) : Set P)).toHom :=
          pathInduceEquiv_symm_apply_val (G.induce (P : Set V)) ({zP}ᶜ : Finset P)
            a' b' r
        have hz1 : ∃ u ∈ r1.1.support, u.1 = p.1.getVert (a + 1) := by
          have hsupp2 : r2.1.support =
              r1.1.support.map (SimpleGraph.Embedding.induce (P : Set V)).toHom :=
            (congrArg SimpleGraph.Walk.support hr2_map).trans (SimpleGraph.Walk.support_map _ _)
          rw [hsupp2, List.mem_map] at hz_mem
          obtain ⟨u, hu, hu_val⟩ := hz_mem
          exact ⟨u, hu, hu_val⟩
        obtain ⟨u, hu, hu_val⟩ := hz1
        have hsupp1 : r1.1.support =
            r.1.support.map (SimpleGraph.Embedding.induce (({zP}ᶜ : Finset P) : Set P)).toHom :=
          (congrArg SimpleGraph.Walk.support hr1_map).trans (SimpleGraph.Walk.support_map _ _)
        rw [hsupp1, List.mem_map] at hu
        obtain ⟨v, _, hv_eq⟩ := hu
        refine Finset.mem_compl.mp v.2 (Finset.mem_singleton.mpr (Subtype.ext ?_))
        exact (congrArg Subtype.val hv_eq).trans hu_val
      have hsep := (partialCovEntry_singleton_eq_zero_of_not_nonempty_induce hM hGM zP a' b'
        hempty).2
      have hsep' :
          corrMatrix M ⟨p.1.getVert a, ha⟩ ⟨p.1.getVert (a + (d + 1 + 1)), hb⟩ =
            corrMatrix M ⟨p.1.getVert a, ha⟩ zP *
              corrMatrix M zP ⟨p.1.getVert (a + (d + 1 + 1)), hb⟩ :=
        hsep
      have hb' : p.1.getVert (a + 1 + (d + 1)) ∈ P := by
        convert hb using 2
        ring
      have hih := ih (a + 1) (by omega) hmid_mem hb'
      have hb_eq :
          (⟨p.1.getVert (a + (d + 1 + 1)), hb⟩ : P) =
            ⟨p.1.getVert (a + 1 + (d + 1)), hb'⟩ :=
        Subtype.ext (by ring_nf)
      rw [hsep', hb_eq, Finset.prod_range_succ']
      have hshift :
          (∏ t ∈ Finset.range (d + 1),
            corrMatrix M
              ⟨p.1.getVert (a + 1 + t),
                mem_vertexFinset.mpr (p.1.getVert_mem_support _)⟩
              ⟨p.1.getVert (a + 1 + t + 1),
                mem_vertexFinset.mpr (p.1.getVert_mem_support _)⟩) =
          ∏ t ∈ Finset.range (d + 1),
            corrMatrix M
              ⟨p.1.getVert (a + (t + 1)),
                mem_vertexFinset.mpr (p.1.getVert_mem_support _)⟩
              ⟨p.1.getVert (a + (t + 1) + 1),
                mem_vertexFinset.mpr (p.1.getVert_mem_support _)⟩ := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        simp only [add_assoc, add_comm 1 t]
      rw [hih, hshift]
      simp only [add_zero]
      exact mul_comm _ _

/-- Chordless partial-correlation edge-factorization: if `S⁻¹` is adapted to `G` and
`p : G.Path x y` is chordless with vertex set `P = (vertexFinset p.1)`, then
`ρ_{xy·Pᶜ} = ∏_{e ∈ E(p)} ρ_{e·Pᶜ}`. -/
theorem partialCorrEntry_compl_eq_edgeProd_of_isChordless
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (hc : p.1.IsChordless) :
    partialCorrEntry S (vertexFinset p.1)ᶜ x y =
      edgeProd (corrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ))
        (pathInduceEquiv G (vertexFinset p.1) ⟨x, start_mem_vertexFinset p.1⟩
          ⟨y, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1 := by
  classical
  set P := (vertexFinset p.1)
  let xP : P := ⟨x, start_mem_vertexFinset p.1⟩
  let yP : P := ⟨y, end_mem_vertexFinset p.1⟩
  let q := (pathInduceEquiv G P xP yP ⟨p, subset_rfl⟩).1
  have hmap : q.map (SimpleGraph.Embedding.induce (P : Set V)).toHom = p.1 :=
    map_pathInduceEquiv G P xP yP ⟨p, subset_rfl⟩
  have hq_len : q.length = p.1.length :=
    (SimpleGraph.Walk.length_map _ q).symm.trans (congrArg SimpleGraph.Walk.length hmap)
  have hq_getVert : ∀ t : ℕ, (q.getVert t).1 = p.1.getVert t := fun t ↦
    (SimpleGraph.Walk.getVert_map _ q t).symm.trans
      (congrArg (fun w : G.Walk x y ↦ w.getVert t) hmap)
  have hstart : p.1.getVert 0 = x := SimpleGraph.Walk.getVert_zero p.1
  have hend : p.1.getVert p.1.length = y := SimpleGraph.Walk.getVert_length p.1
  have hy_mem : p.1.getVert (0 + p.1.length) ∈ P := by
    rw [zero_add, hend]
    exact end_mem_vertexFinset p.1
  have hrel := corrMatrix_partialCov_getVert_eq_prod_of_isChordless hS hG p hc
    p.1.length 0 (by omega) (by rw [hstart]; exact start_mem_vertexFinset p.1) hy_mem
  have hxP_eq : (⟨p.1.getVert 0, by rw [hstart]; exact start_mem_vertexFinset p.1⟩ : P) = xP :=
    Subtype.ext hstart
  have hyP_eq : (⟨p.1.getVert (0 + p.1.length), hy_mem⟩ : P) = yP :=
    Subtype.ext (by dsimp only; rw [zero_add, hend])
  rw [← corrMatrix_partialCov_apply hS P xP yP, ← hxP_eq, ← hyP_eq, hrel]
  rw [walk_edgeProd_eq_prod_range_getVert, hq_len]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have ht1 : p.1.getVert (0 + t) = (q.getVert t).1 := by rw [zero_add, hq_getVert t]
  have ht2 : p.1.getVert (0 + t + 1) = (q.getVert (t + 1)).1 := by
    rw [zero_add, hq_getVert (t + 1)]
  congr 1
  · exact Subtype.ext ht1
  · exact Subtype.ext ht2

end TreeAndChordlessCorrelationFactorization

section InflatedCorrPathWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Explicit formula for the inflated correlation path weight:
`ω(p, Ω^V) = det(Ω^V_{PP}) * p.edgeProd R`. -/
theorem pathWeight_inflatedCorrMatrix_eq {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight (inflatedCorrMatrix S) p.1 =
      (principalSubmatrix (inflatedCorrMatrix S) (vertexFinset p.1)).det *
        edgeProd (partialCorrMatrix S) p.1 := by
  rw [pathWeight_eq_det_principalSubmatrix (posDef_inflatedCorrMatrix hS) p.1,
    inflatedCorrMatrix_inv hS, walk_edgeProd_one_sub, vertexFinset_card_eq_length_add_one p.2]
  have hpow : (-1 : ℝ) ^ (p.1.length + 1 + 1) * (-1 : ℝ) ^ p.1.length = 1 := by
    rw [← pow_add]
    have hexp : p.1.length + 1 + 1 + p.1.length = 2 * (p.1.length + 1) := by ring
    rw [hexp, pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ (p.1.length + 1 + 1) *
        (principalSubmatrix (inflatedCorrMatrix S) (vertexFinset p.1)).det *
        ((-1 : ℝ) ^ p.1.length * edgeProd (partialCorrMatrix S) p.1)
      = ((-1 : ℝ) ^ (p.1.length + 1 + 1) * (-1 : ℝ) ^ p.1.length) *
          ((principalSubmatrix (inflatedCorrMatrix S) (vertexFinset p.1)).det *
            edgeProd (partialCorrMatrix S) p.1) := by ring
    _ = (principalSubmatrix (inflatedCorrMatrix S) (vertexFinset p.1)).det *
          edgeProd (partialCorrMatrix S) p.1 := by rw [hpow, one_mul]

/-- Undirected edge-product form of `pathWeight_inflatedCorrMatrix_eq`:
`ω(p, Ω^V) = det(Ω^V_{PP}) * ∏_{e ∈ E(p)} ρ_{e·V \ e}`. -/
theorem pathWeight_inflatedCorrMatrix_eq_prod_edgeFinset {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight (inflatedCorrMatrix S) p.1 =
      (principalSubmatrix (inflatedCorrMatrix S) (vertexFinset p.1)).det *
        ∏ e ∈ (edgeFinset p.1),
          Sym2.lift ⟨fun u v ↦ partialCorrEntry S ({u, v}ᶜ : Finset V) u v, by
            intro u v
            dsimp only
            by_cases huv : u = v
            · subst huv; rfl
            · rw [← partialCorrMatrix_apply_eq_partialCorrEntry hS huv,
                ← partialCorrMatrix_apply_eq_partialCorrEntry hS (Ne.symm huv)]
              exact partialCorrMatrix_symm hS u v⟩ e := by
  rw [pathWeight_inflatedCorrMatrix_eq hS p, edgeProd_partialCorrMatrix_eq_prod_edgeFinset hS p]

/-- Explicit formula for the conditional inflated correlation path weight:
`ω(p, Ω^P_{PP·Pᶜ}) = det(Ω^P_{PP·Pᶜ}) * p.edgeProd R`. -/
theorem pathWeight_inflatedCorrMatrix_partialCov_eq {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight (inflatedCorrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ))
        (pathInduceEquiv G (vertexFinset p.1) ⟨x, start_mem_vertexFinset p.1⟩
          ⟨y, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1 =
      (inflatedCorrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ)).det *
        edgeProd (partialCorrMatrix S) p.1 := by
  set P := (vertexFinset p.1)
  let xP : P := ⟨x, start_mem_vertexFinset p.1⟩
  let yP : P := ⟨y, end_mem_vertexFinset p.1⟩
  let pP := (pathInduceEquiv G P xP yP ⟨p, subset_rfl⟩).1
  have hM : (partialCov S P Pᶜ).PosDef := posDef_partialCov hS disjoint_compl_right
  have hpP_verts : (vertexFinset pP) = Finset.univ := by
    ext v
    have hmap : (pP.map (SimpleGraph.Embedding.induce (P : Set V)).toHom).support =
        p.1.support :=
      congrArg SimpleGraph.Walk.support (map_pathInduceEquiv G P xP yP ⟨p, subset_rfl⟩)
    have hv_p : v.1 ∈ p.1.support := mem_vertexFinset.mp v.2
    rw [← hmap, SimpleGraph.Walk.support_map, List.mem_map] at hv_p
    obtain ⟨w, hw, hvw⟩ := hv_p
    have hweq : w = v := Subtype.ext hvw
    subst hweq
    simp [mem_vertexFinset, hw]
  have hedge : edgeProd (partialCorrMatrix (partialCov S P Pᶜ)) pP =
      edgeProd (partialCorrMatrix S) p.1 := by
    rw [partialCorrMatrix_partialCov_compl hS P, principalSubmatrix_def]
    change edgeProd ((partialCorrMatrix S).submatrix
      (SimpleGraph.Embedding.induce (G := G) (P : Set V)).toHom
      (SimpleGraph.Embedding.induce (G := G) (P : Set V)).toHom) pP = _
    rw [← edgeProd_map, map_pathInduceEquiv]
    rfl
  rw [pathWeight_inflatedCorrMatrix_eq hM (pathInduceEquiv G P xP yP ⟨p, subset_rfl⟩),
    hpP_verts, det_principalSubmatrix_univ, hedge]

/-- Factorization of the inflated correlation path weight into its conditional inflated correlation
path weight and inflation factor: `ω(p, Ω^V) = ω(p, Ω^P_{PP·Pᶜ}) * IF_P`. -/
theorem pathWeight_inflatedCorrMatrix_eq_partialCov_mul {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight (inflatedCorrMatrix S) p.1 =
      pathWeight
          (inflatedCorrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ))
          (pathInduceEquiv G (vertexFinset p.1) ⟨x, start_mem_vertexFinset p.1⟩
            ⟨y, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1 *
        inflationFactorCompl S (vertexFinset p.1) := by
  set P := (vertexFinset p.1)
  let xP : P := ⟨x, start_mem_vertexFinset p.1⟩
  let yP : P := ⟨y, end_mem_vertexFinset p.1⟩
  let pP := pathInduceEquiv G P xP yP ⟨p, subset_rfl⟩
  have hV :=
    pathWeight_eq_partialCov_compl_mul_inflationFactorCompl (posDef_inflatedCorrMatrix hS) p
  rw [← inflatedCorrMatrix_partialCov_eq hS P, inflationFactorCompl_def,
    inflationFactor_inflatedCorrMatrix hS disjoint_compl_right, ← inflationFactorCompl_def] at hV
  simpa only [inflationFactorCompl_def, pP] using hV

/-- Conditional inflated correlation path weight on a chordless path: if `p` is chordless and
`S⁻¹` is adapted to `G`, then `ω(p, Ω^P_{PP·Pᶜ}) = ϱ^P_{xy·Pᶜ}`. -/
theorem pathWeight_inflatedCorrMatrix_partialCov_eq_entry_of_isChordless
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (hc : p.1.IsChordless) :
    pathWeight (inflatedCorrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ))
        (pathInduceEquiv G (vertexFinset p.1) ⟨x, start_mem_vertexFinset p.1⟩
          ⟨y, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1 =
      inflatedCorrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ)
        ⟨x, start_mem_vertexFinset p.1⟩ ⟨y, end_mem_vertexFinset p.1⟩ := by
  set P := (vertexFinset p.1)
  let xP : P := ⟨x, start_mem_vertexFinset p.1⟩
  let yP : P := ⟨y, end_mem_vertexFinset p.1⟩
  have hM : (partialCov S P Pᶜ).PosDef := posDef_partialCov hS disjoint_compl_right
  have hd : ∀ v : P, Real.sqrt ((partialCov S P Pᶜ)⁻¹ v v) ≠ 0 :=
    fun v ↦ (Real.sqrt_pos.mpr hM.inv.diag_pos).ne'
  rw [inflatedCorrMatrix_eq hM,
    pathWeight_diagonal_mul_mul_diagonal hM hd (pathInduceEquiv G P xP yP ⟨p, subset_rfl⟩),
    pathWeight_partialCov_compl_eq_partialCovEntry_of_isChordless hS hG p hc,
    Matrix.mul_diagonal, Matrix.diagonal_mul, partialCov_apply]
  ring

/-- Chordless inflated correlation path weight factorization: if `p` is chordless and `S⁻¹` is
adapted to `G`, then `ω(p, Ω^V) = ϱ^P_{xy·Pᶜ} * IF_P`. -/
theorem pathWeight_inflatedCorrMatrix_eq_entry_mul_of_isChordless
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (hc : p.1.IsChordless) :
    pathWeight (inflatedCorrMatrix S) p.1 =
      inflatedCorrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ)
        ⟨x, start_mem_vertexFinset p.1⟩ ⟨y, end_mem_vertexFinset p.1⟩ *
        inflationFactorCompl S (vertexFinset p.1) := by
  rw [pathWeight_inflatedCorrMatrix_eq_partialCov_mul hS p,
    pathWeight_inflatedCorrMatrix_partialCov_eq_entry_of_isChordless hS hG p hc]

/-- Unique-path inflated correlation weight identity: if `p` is the unique path between `x` and `y`
in `G` and `S⁻¹` is adapted to `G`, then `ω(p, Ω^V) = ϱ^V_{xy}`. -/
theorem pathWeight_inflatedCorrMatrix_eq_entry_of_unique_path
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (huniq : ∀ q : G.Path x y, q = p) :
    pathWeight (inflatedCorrMatrix S) p.1 = inflatedCorrMatrix S x y := by
  have hd : ∀ v : V, Real.sqrt (S⁻¹ v v) ≠ 0 :=
    fun v ↦ (Real.sqrt_pos.mpr hS.inv.diag_pos).ne'
  rw [inflatedCorrMatrix_eq hS, pathWeight_diagonal_mul_mul_diagonal hS hd p,
    pathWeight_eq_cov_of_unique_path hS hG p huniq, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- Unique-path inflated correlation factorization: if `p` is the unique path between `x` and `y`
in `G` and `S⁻¹` is adapted to `G`, then `ϱ^V_{xy} = ϱ^P_{xy·Pᶜ} * IF_P`. -/
theorem inflatedCorrMatrix_eq_partialCov_mul_of_unique_path
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (huniq : ∀ q : G.Path x y, q = p) :
    inflatedCorrMatrix S x y =
      inflatedCorrMatrix (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ)
        ⟨x, start_mem_vertexFinset p.1⟩ ⟨y, end_mem_vertexFinset p.1⟩ *
        inflationFactorCompl S (vertexFinset p.1) := by
  have hc : p.1.IsChordless :=
    (isChordless_iff_unique_in_vertexFinset p).mpr fun q _ ↦ huniq q
  rw [← pathWeight_inflatedCorrMatrix_eq_entry_of_unique_path hS hG p huniq]
  exact pathWeight_inflatedCorrMatrix_eq_entry_mul_of_isChordless hS hG p hc

/-- Scaling link between covariance and inflated correlation path weights:
`ω(p, S) = √(σ_{xx·{x}ᶜ} σ_{yy·{y}ᶜ}) * ω(p, Ω^V)`. -/
theorem pathWeight_eq_sqrt_partialCov_mul_pathWeight_inflatedCorrMatrix
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight S p.1 =
      Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y) *
        pathWeight (inflatedCorrMatrix S) p.1 := by
  have hd : ∀ v : V, Real.sqrt (S⁻¹ v v) ≠ 0 :=
    fun v ↦ (Real.sqrt_pos.mpr hS.inv.diag_pos).ne'
  rw [inflatedCorrMatrix_eq hS, pathWeight_diagonal_mul_mul_diagonal hS hd p,
    partialCovEntry_compl_self hS x, partialCovEntry_compl_self hS y,
    Real.sqrt_mul (inv_nonneg.mpr hS.inv.diag_pos.le), Real.sqrt_inv, Real.sqrt_inv]
  have hsx : Real.sqrt (S⁻¹ x x) ≠ 0 := hd x
  have hsy : Real.sqrt (S⁻¹ y y) ≠ 0 := hd y
  field_simp [hsx, hsy]

/-- Counterexample showing that repeating the first endpoint `x` under the square root fails in
general: for `S = [[1, 1], [1, 2]]` on `Fin 2` with the complete graph and edge path `0 → 1`,
`ω(p, S) = 1` whereas `√(σ_{00·{0}ᶜ} σ_{00·{0}ᶜ}) * ω(p, Ω^V) = √2 / 2 ≠ 1`. -/
theorem exists_posDef_pathWeight_ne_sqrt_self_partialCov_mul :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (_ : S.PosDef) (G : SimpleGraph (Fin 2))
      (_ : IsAdaptedTo S⁻¹ G) (x y : Fin 2) (p : G.Path x y),
      pathWeight S p.1 ≠
        Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({x}ᶜ) x x) *
          pathWeight (inflatedCorrMatrix S) p.1 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (2 : ℝ) else (1 : ℝ)
  let K : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then (2 : ℝ) else 1) else -1
  have hS : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> simp [S])
      fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ (S *ᵥ x) = (x 0 + x 1) ^ 2 + x 1 ^ 2 := by
      simp [S, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hsum]
    by_contra hle
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by
      have : x 1 ^ 2 ≤ 0 := by linarith [sq_nonneg (x 0 + x 1)]
      exact le_antisymm this (sq_nonneg _))
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
      have : (x 0 + x 1) ^ 2 ≤ 0 := by linarith [sq_nonneg (x 1)]
      rw [hx1, add_zero] at this
      exact le_antisymm this (sq_nonneg _))
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
  have hSinv : S⁻¹ = K := inv_eq_right_inv (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, K, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hG : IsAdaptedTo S⁻¹ (⊤ : SimpleGraph (Fin 2)) :=
    (isAdaptedTo_def S⁻¹ (⊤ : SimpleGraph (Fin 2))).mpr fun _ _ huv _ ↦ huv
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  let p : (⊤ : SimpleGraph (Fin 2)).Path 0 1 := ⟨hadj.toWalk, hadj.isPath_toWalk⟩
  have hc0 : partialCovEntry S ({(0 : Fin 2)}ᶜ) 0 0 = 1 / 2 := by
    rw [partialCovEntry_compl_self hS 0, hSinv]
    simp [K]
  have hc1 : partialCovEntry S ({(1 : Fin 2)}ᶜ) 1 1 = 1 := by
    rw [partialCovEntry_compl_self hS 1, hSinv]
    simp [K]
  have hpv : (vertexFinset p.1) = Finset.univ := by
    ext v
    fin_cases v <;> simp [p, mem_vertexFinset]
  have hwS : pathWeight S p.1 = 1 := by
    rw [pathWeight_eq_det_principalSubmatrix hS, hpv, det_principalSubmatrix_univ,
      Finset.card_univ, Fintype.card_fin]
    have hdetS : S.det = 1 := by
      rw [Matrix.det_fin_two]
      simp [S]
      norm_num
    have hedge : edgeProd S⁻¹ p.1 = -1 := by
      simp [p, SimpleGraph.Adj.toWalk, hSinv, K]
    rw [hdetS, hedge]
    norm_num
  have hcorrect := pathWeight_eq_sqrt_partialCov_mul_pathWeight_inflatedCorrMatrix hS p
  rw [hwS, hc0, hc1, mul_one] at hcorrect
  refine ⟨S, hS, ⊤, hG, 0, 1, p, fun hwrong ↦ ?_⟩
  rw [hwS, hc0] at hwrong
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 2 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hwrong
  have hval : pathWeight (inflatedCorrMatrix S) p.1 = 2 := by linarith
  rw [hval] at hcorrect
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hcorrect
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Ratio identity for inflated correlation path weights when nonzero:
`ω(p, Ω^V) / ω(p, Ω^P_{PP·Pᶜ}) = IF_P`. -/
theorem pathWeight_inflatedCorrMatrix_div_eq_inflationFactorCompl
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V} {x y : V} (p : G.Path x y)
    (hne : pathWeight (inflatedCorrMatrix
        (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ))
      (pathInduceEquiv G (vertexFinset p.1) ⟨x, start_mem_vertexFinset p.1⟩
        ⟨y, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1 ≠ 0) :
    pathWeight (inflatedCorrMatrix S) p.1 /
        pathWeight (inflatedCorrMatrix
          (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ))
          (pathInduceEquiv G (vertexFinset p.1) ⟨x, start_mem_vertexFinset p.1⟩
            ⟨y, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1 =
      inflationFactorCompl S (vertexFinset p.1) := by
  rw [pathWeight_inflatedCorrMatrix_eq_partialCov_mul hS p, mul_div_cancel_left₀ _ hne]

end InflatedCorrPathWeights

section SingleEdgePaths

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma vertexFinset_toWalk {G : SimpleGraph V} {x y : V} (hadj : G.Adj x y) :
    (vertexFinset hadj.toWalk) = {x, y} := by
  ext v
  simp [mem_vertexFinset]

/-- Single-edge networked partial covariance formula:
`ω(⟨x, y⟩, S) = σ_{xy·{x, y}ᶜ} * IF_{x, y}`. -/
theorem pathWeight_single_edge {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} (hG : IsAdaptedTo S⁻¹ G) {x y : V} (hadj : G.Adj x y) :
    pathWeight S hadj.toWalk =
      partialCovEntry S ({x, y}ᶜ) x y * inflationFactorCompl S {x, y} := by
  let p : G.Path x y := ⟨hadj.toWalk, hadj.isPath_toWalk⟩
  have h := pathWeight_eq_partialCovEntry_mul_inflationFactorCompl_of_isChordless hS hG p
    hadj.isChordless_toWalk
  rwa [vertexFinset_toWalk hadj] at h

/-- Formula for the `2 × 2` conditional inflated partial correlation along an edge `{x, y}`:
`ϱ^{{x, y}}_{xy·{x, y}ᶜ} = ρ_{xy·{x, y}ᶜ} / (1 - ρ_{xy·{x, y}ᶜ}²)`. -/
theorem inflatedCorrMatrix_partialCov_pair_apply {S : Matrix V V ℝ} (hS : S.PosDef)
    {x y : V} (hxy : x ≠ y) :
    inflatedCorrMatrix (partialCov S {x, y} ({x, y}ᶜ : Finset V))
        ⟨x, Finset.mem_insert_self x {y}⟩
        ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩ =
      partialCorrEntry S ({x, y}ᶜ : Finset V) x y /
        (1 - partialCorrEntry S ({x, y}ᶜ : Finset V) x y ^ 2) := by
  let A : Finset V := {x, y}
  let xA : A := ⟨x, Finset.mem_insert_self x {y}⟩
  let yA : A := ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
  have hM : (partialCov S A Aᶜ).PosDef := posDef_partialCov hS disjoint_compl_right
  have hcard : Fintype.card A = 2 := by
    rw [Fintype.card_coe]
    exact Finset.card_pair hxy
  have hne : xA ≠ yA := fun h ↦ hxy (congrArg Subtype.val h)
  rw [inflatedCorrMatrix_pair_apply hM hcard hne, corrMatrix_partialCov_apply hS A xA yA]

/-- Single-edge networked inflated partial correlation formula:
`ω(⟨x, y⟩, Ω^V) = (ρ_{xy·{x, y}ᶜ} / (1 - ρ_{xy·{x, y}ᶜ}²)) * IF_{x, y}`. -/
theorem pathWeight_inflatedCorrMatrix_single_edge {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (hadj : G.Adj x y) :
    pathWeight (inflatedCorrMatrix S) hadj.toWalk =
      (partialCorrEntry S ({x, y}ᶜ : Finset V) x y /
          (1 - partialCorrEntry S ({x, y}ᶜ : Finset V) x y ^ 2)) *
        inflationFactorCompl S {x, y} := by
  let p : G.Path x y := ⟨hadj.toWalk, hadj.isPath_toWalk⟩
  have hv : (vertexFinset hadj.toWalk) = {x, y} := vertexFinset_toWalk hadj
  have hdet :
      (principalSubmatrix (inflatedCorrMatrix S) (vertexFinset hadj.toWalk)).det =
        (principalSubmatrix (inflatedCorrMatrix S) {x, y}).det := by
    rw [hv]
  have hedge : edgeProd (partialCorrMatrix S) hadj.toWalk =
      partialCorrEntry S ({x, y}ᶜ : Finset V) x y := by
    rw [SimpleGraph.Adj.toWalk, edgeProd_cons, edgeProd_nil,
      mul_one, partialCorrMatrix_apply_eq_partialCorrEntry hS hadj.ne]
  have hpair_det :
      (principalSubmatrix (inflatedCorrMatrix S) {x, y}).det =
        (1 - partialCorrEntry S ({x, y}ᶜ : Finset V) x y ^ 2)⁻¹ *
          inflationFactorCompl S {x, y} := by
    have hcov_pos : 0 < (partialCov (inflatedCorrMatrix S) {x, y}
        ({x, y}ᶜ : Finset V)).det :=
      (posDef_partialCov (posDef_inflatedCorrMatrix hS) disjoint_compl_right).det_pos
    have hdiv := det_principalSubmatrix_inflatedCorrMatrix_div hS {x, y}
    have hcov_eq :
        (partialCov (inflatedCorrMatrix S) {x, y} ({x, y}ᶜ : Finset V)).det =
          (1 - partialCorrEntry S ({x, y}ᶜ : Finset V) x y ^ 2)⁻¹ := by
      let A : Finset V := {x, y}
      let xA : A := ⟨x, Finset.mem_insert_self x {y}⟩
      let yA : A := ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
      have hne : xA ≠ yA := fun h ↦ hadj.ne (congrArg Subtype.val h)
      have hsub : (principalSubmatrix (1 - partialCorrMatrix S) A).det =
          1 - partialCorrEntry S Aᶜ x y ^ 2 := by
        have h11 : (principalSubmatrix (1 - partialCorrMatrix S) A) xA xA = 1 := by
          simp [principalSubmatrix_apply, partialCorrMatrix_apply]
        have h22 : (principalSubmatrix (1 - partialCorrMatrix S) A) yA yA = 1 := by
          simp [principalSubmatrix_apply, partialCorrMatrix_apply]
        have h12 : (principalSubmatrix (1 - partialCorrMatrix S) A) xA yA =
            -partialCorrEntry S Aᶜ x y := by
          rw [principalSubmatrix_apply, Matrix.sub_apply, Matrix.one_apply_ne hadj.ne,
            partialCorrMatrix_apply_eq_partialCorrEntry hS hadj.ne, zero_sub]
        have h21 : (principalSubmatrix (1 - partialCorrMatrix S) A) yA xA =
            -partialCorrEntry S Aᶜ x y := by
          rw [principalSubmatrix_apply, Matrix.sub_apply, Matrix.one_apply_ne hadj.ne.symm,
            partialCorrMatrix_symm hS y x, partialCorrMatrix_apply_eq_partialCorrEntry hS hadj.ne,
            zero_sub]
        have hpairA : ({xA, yA} : Finset A) = Finset.univ := by
          ext ⟨a, ha⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact Or.inl rfl
          · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp ha'))
        rw [← det_principalSubmatrix_univ, ← hpairA,
          det_principalSubmatrix_pair _ hne, h11, h22, h12, h21]
        ring
      rw [partialCov_inflatedCorrMatrix_eq_inv hS A, det_nonsing_inv, Ring.inverse_eq_inv', hsub]
    have hdiv' :
        (principalSubmatrix (inflatedCorrMatrix S) {x, y}).det =
          (partialCov (inflatedCorrMatrix S) {x, y} ({x, y}ᶜ : Finset V)).det *
            inflationFactorCompl S {x, y} :=
      ((div_eq_iff hcov_pos.ne').mp hdiv).trans (mul_comm _ _)
    rw [hdiv', hcov_eq]
  rw [pathWeight_inflatedCorrMatrix_eq hS p, hdet, hpair_det, hedge]
  ring

/-- Separation between networked partial correlations `ρ_{xy·{x, y}ᶜ} * IF_{x, y}` and
correlation path weights `ω(⟨x, y⟩, Ω)`: for `S = 2 I_3 + J_3` on `Fin 3`,
`ρ_{01·{2}} * IF_{0, 1} = 3/10 ≠ 4/15 = ω(⟨0, 1⟩, Ω)`. -/
theorem exists_posDef_networked_partialCorr_ne_pathWeight_corrMatrix :
    ∃ (S : Matrix (Fin 3) (Fin 3) ℝ) (_ : S.PosDef) (G : SimpleGraph (Fin 3))
      (_ : IsAdaptedTo S⁻¹ G) (x y : Fin 3) (hadj : G.Adj x y),
      partialCorrEntry S ({x, y}ᶜ : Finset (Fin 3)) x y * inflationFactorCompl S {x, y} ≠
        pathWeight (corrMatrix S) hadj.toWalk := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then (3 : ℝ) else (1 : ℝ)
  let K : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then (2 / 5 : ℝ) else -(1 / 10 : ℝ)
  have hS : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [S, eq_comm]) fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ (S *ᵥ x) =
        2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (x 0 + x 1 + x 2) ^ 2 := by
      simp [S, dotProduct, mulVec, Fin.sum_univ_three]
      ring
    rw [hsum]
    by_contra hle
    have h0 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
  have hSinv : S⁻¹ = K := inv_eq_right_inv (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, K, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
  have hG : IsAdaptedTo S⁻¹ (⊤ : SimpleGraph (Fin 3)) :=
    (isAdaptedTo_def S⁻¹ (⊤ : SimpleGraph (Fin 3))).mpr fun _ _ huv _ ↦ huv
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have hpair : ({(0 : Fin 3), 1}ᶜ : Finset (Fin 3)) = {2} := by decide
  have hnot0 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have hnot1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have hinv2 : (principalSubmatrix S {2})⁻¹ =
      Matrix.of (fun _ _ : ({2} : Finset (Fin 3)) ↦ (1 / 3 : ℝ)) := by
    apply inv_eq_right_inv
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha' := Finset.mem_singleton.mp ha
    have hb' := Finset.mem_singleton.mp hb
    subst ha'; subst hb'
    simp [S, Matrix.mul_apply, principalSubmatrix_apply]
  have hcov00 : partialCovEntry S {2} 0 0 = 8 / 3 := by
    rw [partialCovEntry_def, hinv2]
    simp [S, dotProduct, mulVec]
    norm_num
  have hcov11 : partialCovEntry S {2} 1 1 = 8 / 3 := by
    rw [partialCovEntry_def, hinv2]
    simp [S, dotProduct, mulVec]
    norm_num
  have hcov01 : partialCovEntry S {2} 0 1 = 2 / 3 := by
    rw [partialCovEntry_def, hinv2]
    simp [S, dotProduct, mulVec]
    norm_num
  have hrho : partialCorrEntry S ({0, 1}ᶜ : Finset (Fin 3)) 0 1 = 1 / 4 := by
    rw [hpair, partialCorrEntry_def, hcov00, hcov11, hcov01, ← sq, Real.sqrt_sq (by norm_num)]
    norm_num
  have hIF0 : inflationFactor S {0} ({0, 1}ᶜ : Finset (Fin 3)) = 9 / 8 := by
    rw [hpair, inflationFactor_singleton_left hS hnot0, hcov00]
    simp [S]
    norm_num
  have hIF1 : inflationFactor S {1} ({0, 1}ᶜ : Finset (Fin 3)) = 9 / 8 := by
    rw [hpair, inflationFactor_singleton_left hS hnot1, hcov11]
    simp [S]
    norm_num
  have hIF01 : inflationFactorCompl S {0, 1} = 6 / 5 := by
    rw [inflationFactorCompl_eq_det_inv hS {0, 1}, hpair, hSinv,
      det_principalSubmatrix_pair K (by decide : (0 : Fin 3) ≠ 1),
      det_principalSubmatrix_singleton K 2, Matrix.det_fin_three]
    simp [K]
    norm_num
  let p : (⊤ : SimpleGraph (Fin 3)).Path 0 1 := ⟨hadj.toWalk, hadj.isPath_toWalk⟩
  have hw := pathWeight_corrMatrix_eq_partialCorrEntry_mul_of_isChordless hS hG p
    hadj.isChordless_toWalk
  rw [vertexFinset_toWalk hadj, hrho, hIF0, hIF1, hIF01, ← sq, Real.sqrt_sq (by norm_num)] at hw
  refine ⟨S, hS, ⊤, hG, 0, 1, hadj, ?_⟩
  rw [hrho, hIF01]
  have hw' : pathWeight (corrMatrix S) hadj.toWalk = 4 / 15 := by
    simpa [p] using hw.trans (by norm_num)
  rw [hw']
  norm_num

end SingleEdgePaths

end Papers.arxiv_1907_05781
