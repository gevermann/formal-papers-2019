module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Roverato and Robert Castelo, "Path Weights in Concentration Graphs", arXiv:1907.05781v2,
https://arxiv.org/abs/1907.05781 (Biometrika, 107:705-722, 2020, DOI: 10.1093/biomet/asaa010).
Original paper copyright (c) 2019–2020 Alberto Roverato and Robert Castelo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1907_05781.Defs
public import Papers.arxiv_1907_05781.JonesWest

/-!
# Covariance Path Weights, Factorization, and Scale Transformation

This module develops the theory of covariance path weights in concentration graphs
(Section 2.2, Section 5, and Lemma 6.1 of Roverato and Castelo, `arXiv:1907.05781v2`).

Given a positive-definite covariance matrix `S : Matrix V V ℝ` with concentration matrix `S⁻¹`
and a walk `p : G.Walk x y`, the covariance path weight `pathWeight S p` measures the
contribution of `p` to `S x y` in the Jones–West covariance decomposition. Conditioning on `Aᶜ`
yields the partial covariance path weight `pathWeight (partialCov S A Aᶜ) q` on the induced
subgraph `G.induce A`.

## Main declarations

### Path weights and covariance decompositions
- `pathWeight`, `pathWeight_def`, `pathWeight_eq_prod_edgeFinset`,
  `pathWeight_eq_det_principalSubmatrix`, `pathWeight_reverse`, `pathWeight_nil`: definition and
  core identities for covariance path weights.
- `pathWeight_partialCov_eq_det`, `pathWeight_partialCov_eq`: partial covariance path weight
  formulas on induced subgraphs.
- `cov_eq_sum_pathWeight`: Jones–West covariance decomposition over `G.Path x y`.
- `partialCovEntry_compl_eq_sum_pathWeight`, `partialCovEntry_compl_eq_sum_pathWeight_induce`:
  partial covariance decomposition over paths contained in `A`.

### Path weight factorization and special cases
- `pathWeight_eq_partialCov_mul_inflationFactor`, `sign_pathWeight_eq_sign_partialCov`,
  `abs_pathWeight_ge_abs_partialCov`, `abs_pathWeight_eq_abs_partialCov_iff`: decomposition of
  `pathWeight S p.1` into partial path weight and inflation factor, with sign preservation and
  magnitude monotonicity.
- `pathWeight_eq_partialCov_compl_mul_inflationFactorCompl`,
  `abs_pathWeight_partialCov_le_of_subset`: specialization to `A = vertexFinset p.1` and chain
  monotonicity across `P ⊆ A ⊆ V`.
- `pathWeight_partialCov_compl_eq_partialCovEntry_of_isChordless`,
  `pathWeight_eq_partialCovEntry_mul_inflationFactorCompl_of_isChordless`: chordless path
  factorization `ω(p, S) = σ_{xy·Pᶜ} * IF_P`.
- `pathWeight_eq_cov_of_unique_path`,
  `cov_eq_partialCovEntry_mul_inflationFactorCompl_of_unique_path`,
  `sign_cov_eq_sign_partialCovEntry_of_unique_path`,
  `abs_partialCovEntry_le_abs_cov_of_unique_path`: unique path factorization
  `S x y = σ_{xy·Pᶜ} * IF_P` and its sign and magnitude corollaries.

### Scale transformation and signed MTP₂ sign constancy
- `pathWeight_diagonal_mul_mul_diagonal`: diagonal congruence scaling law
  `ω(p, Δ S Δ) = Δ_xx Δ_yy ω(p, S)`.
- `partialCorrMatrix_nonneg_iff`, `pathWeight_nonneg_of_inv_nonpos`, `pathWeight_pos_of_inv_neg`,
  `partialCov_pathWeight_nonneg_of_inv_nonpos`, `signed_mtp2_pathWeight_nonneg`,
  `signed_mtp2_pathWeight_same_sign`: positivity and common-sign results for MTP₂ and signed
  MTP₂ concentration matrices.

## Source correspondence

- Section 2.2 (Theorem 2.1, Eqs. (1)–(2)): `pathWeight`, `cov_eq_sum_pathWeight`.
- Section 5 (Corollary 5.1, Eq. (12); Theorem 5.2, Eqs. (13)–(16)): `pathWeight_partialCov_eq`,
  `partialCovEntry_compl_eq_sum_pathWeight`, `pathWeight_eq_partialCov_mul_inflationFactor`,
  `sign_pathWeight_eq_sign_partialCov`, `abs_pathWeight_ge_abs_partialCov`,
  `abs_pathWeight_eq_abs_partialCov_iff`, `abs_pathWeight_partialCov_le_of_subset`,
  `pathWeight_eq_partialCov_compl_mul_inflationFactorCompl`,
  `pathWeight_eq_partialCovEntry_mul_inflationFactorCompl_of_isChordless`,
  `cov_eq_partialCovEntry_mul_inflationFactorCompl_of_unique_path`,
  `pathWeight_nonneg_of_inv_nonpos`, `signed_mtp2_pathWeight_same_sign`.
- Section 6.1 (Lemma 6.1): `pathWeight_diagonal_mul_mul_diagonal`.
-/

public section

open Matrix
open scoped Matrix Papers.arxiv_1907_05781

namespace Papers.arxiv_1907_05781

section Helpers

private lemma posDef_isSymm {V : Type*} {S : Matrix V V ℝ} (hS : S.PosDef) : S.IsSymm := by
  rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hS.isHermitian.eq

private lemma path_vertexFinset_induce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {x y : A} (p : G.Path x.1 y.1) (hpA : (vertexFinset p.1) ⊆ A) :
    vertexFinset (pathInduceEquiv G A x y ⟨p, hpA⟩).1 = (vertexFinset p.1).subtype (· ∈ A) := by
  ext v
  rw [mem_vertexFinset, Finset.mem_subtype, mem_vertexFinset]
  have hmap := map_pathInduceEquiv G A x y ⟨p, hpA⟩
  have hmem : v ∈ (pathInduceEquiv G A x y ⟨p, hpA⟩).1.support ↔
      v.1 ∈ ((pathInduceEquiv G A x y ⟨p, hpA⟩).1.map
        (SimpleGraph.Embedding.induce (A : Set V)).toHom).support := by
    rw [SimpleGraph.Walk.support_map]
    exact (List.mem_map_of_injective Subtype.val_injective).symm
  rwa [hmap] at hmem

private lemma signed_edgeProd_nonneg {V : Type*} {K : Matrix V V ℝ}
    {G : SimpleGraph V} {x y : V} (w : G.Walk x y)
    (hK : ∀ ⦃u v : V⦄, G.Adj u v → K u v ≤ 0) :
    0 ≤ (-1 : ℝ) ^ w.length * edgeProd K w := by
  induction w with
  | nil => simp
  | @cons u v z huv q ih =>
    rw [SimpleGraph.Walk.length_cons, edgeProd_cons]
    have hstep : 0 ≤ -K u v := neg_nonneg.mpr (hK huv)
    calc
      (-1 : ℝ) ^ (q.length + 1) * (K u v * edgeProd K q)
        = (-K u v) * ((-1 : ℝ) ^ q.length * edgeProd K q) := by
            rw [pow_succ]; ring
      _ ≥ 0 := mul_nonneg hstep ih

private lemma signed_edgeProd_pos {V : Type*} {K : Matrix V V ℝ}
    {G : SimpleGraph V} {x y : V} (w : G.Walk x y)
    (hK : ∀ ⦃u v : V⦄, G.Adj u v → K u v < 0) :
    0 < (-1 : ℝ) ^ w.length * edgeProd K w := by
  induction w with
  | nil => simp
  | @cons u v z huv q ih =>
    rw [SimpleGraph.Walk.length_cons, edgeProd_cons]
    have hstep : 0 < -K u v := neg_pos.mpr (hK huv)
    calc
      (-1 : ℝ) ^ (q.length + 1) * (K u v * edgeProd K q)
        = (-K u v) * ((-1 : ℝ) ^ q.length * edgeProd K q) := by
            rw [pow_succ]; ring
      _ > 0 := mul_pos hstep ih

end Helpers

section InflationFactorNoFintype

variable {V : Type*} [DecidableEq V]

/-- Partial covariance determinant formula for the inflation factor:
`IF_A^B = det(S_{AA}) / det(S_{AA·B})` whenever `A` and `B` are disjoint. -/
theorem inflationFactor_eq_det_div_det_partialCov {S : Matrix V V ℝ} (hS : S.PosDef)
    {A B : Finset V} (hAB : Disjoint A B) :
    inflationFactor S A B =
      (principalSubmatrix S A).det / (partialCov S A B).det := by
  have hB : (principalSubmatrix S B).PosDef := posDef_principalSubmatrix hS B
  rw [inflationFactor_def, det_principalSubmatrix_union hS hAB,
    mul_div_mul_right _ _ hB.det_pos.ne']

end InflationFactorNoFintype

section PathWeight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The covariance path weight `ω(p, S)` of a walk `p` relative to `S`, given by
`(-1)^{|V(p)| + 1} (det((S⁻¹)_{PᶜPᶜ}) / det(S⁻¹)) * edgeProd S⁻¹ p` where `P = (vertexFinset p)`. -/
noncomputable def pathWeight (S : Matrix V V ℝ) {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : ℝ :=
  (-1 : ℝ) ^ ((vertexFinset p).card + 1) *
    ((principalSubmatrix S⁻¹ (vertexFinset p)ᶜ).det / S⁻¹.det) *
      edgeProd S⁻¹ p

/-- Definitional expansion of `pathWeight`. -/
theorem pathWeight_def (S : Matrix V V ℝ) {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    pathWeight S p =
      (-1 : ℝ) ^ ((vertexFinset p).card + 1) *
        ((principalSubmatrix S⁻¹ (vertexFinset p)ᶜ).det / S⁻¹.det) *
          edgeProd S⁻¹ p := by rfl

/-- For a positive-definite matrix `S` and a simple path `p`, `pathWeight S p` equals the signed
complementary minor ratio multiplied by the product of undirected entries `S⁻¹ u v` over
`edgeFinset p`. -/
theorem pathWeight_eq_prod_edgeFinset {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    pathWeight S p =
      (-1 : ℝ) ^ ((vertexFinset p).card + 1) *
        ((principalSubmatrix S⁻¹ (vertexFinset p)ᶜ).det / S⁻¹.det) *
          ∏ e ∈ edgeFinset p,
            Sym2.lift ⟨fun u v ↦ S⁻¹ u v, fun u v ↦ hS.inv.isHermitian.apply v u⟩ e := by
  rw [pathWeight_def, edgeProd_eq_prod_edgeFinset (posDef_isSymm hS.inv) p hp,
    ← edgeFinset_def]

/-- Principal minor form of the path weight for a positive-definite matrix `S`:
`pathWeight S p = (-1)^{|V(p)| + 1} det(S_{PP}) * edgeProd S⁻¹ p` with `P = (vertexFinset p)`. -/
theorem pathWeight_eq_det_principalSubmatrix {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    pathWeight S p =
      (-1 : ℝ) ^ ((vertexFinset p).card + 1) *
        (principalSubmatrix S (vertexFinset p)).det * edgeProd S⁻¹ p := by
  rw [pathWeight_def, det_principalSubmatrix_eq_det_compl_div_det_inv hS (vertexFinset p)]

/-- Reversing a walk preserves its covariance path weight for positive-definite `S`. -/
theorem pathWeight_reverse {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    pathWeight S p.reverse = pathWeight S p := by
  have hsupp : (vertexFinset p.reverse) = (vertexFinset p) := by
    simp [vertexFinset_def, SimpleGraph.Walk.support_reverse]
  rw [pathWeight_def, pathWeight_def, hsupp,
    edgeProd_reverse (posDef_isSymm hS.inv) p]

/-- The path weight of the trivial `nil` walk at `x` equals the diagonal entry `S x x`. -/
@[scoped simp, scoped grind =]
theorem pathWeight_nil {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V} {x : V} :
    pathWeight S (SimpleGraph.Walk.nil : G.Walk x x) = S x x := by
  have hv : vertexFinset (SimpleGraph.Walk.nil : G.Walk x x) = {x} := by
    ext v
    simp [mem_vertexFinset]
  rw [pathWeight_eq_det_principalSubmatrix hS, hv, Finset.card_singleton,
    det_principalSubmatrix_singleton, edgeProd_nil]
  norm_num

/-- Inverse of the complementary partial covariance matrix: `(S_{AA·Aᶜ})⁻¹ = (S⁻¹)_{AA}`. -/
theorem inv_partialCov_compl {S : Matrix V V ℝ} (hS : S.PosDef) (A : Finset V) :
    (partialCov S A Aᶜ)⁻¹ = principalSubmatrix S⁻¹ A := by
  rw [partialCov_compl_eq_inv_principalSubmatrix hS A]
  let : Invertible (principalSubmatrix S⁻¹ A) :=
    (posDef_principalSubmatrix hS.inv A).isUnit.invertible
  exact Matrix.inv_inv_of_invertible (principalSubmatrix S⁻¹ A)

/-- Partial covariance determinant formula for the path weight of a path `p` viewed in the induced
subgraph `G[A]`. -/
theorem pathWeight_partialCov_eq_det {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} (A : Finset V) (x y : A) (p : G.Path x.1 y.1)
    (hpA : (vertexFinset p.1) ⊆ A) :
    pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1 =
      (-1 : ℝ) ^ ((vertexFinset p.1).card + 1) *
        (partialCov S (vertexFinset p.1) Aᶜ).det * edgeProd S⁻¹ p.1 := by
  set q := (pathInduceEquiv G A x y ⟨p, hpA⟩).1
  have hM : (partialCov S A Aᶜ).PosDef := posDef_partialCov hS disjoint_compl_right
  have hq_verts : (vertexFinset q) = (vertexFinset p.1).subtype (· ∈ A) :=
    path_vertexFinset_induce p hpA
  let eP : (vertexFinset p.1) ≃ (vertexFinset q) :=
    { toFun := fun v ↦ ⟨⟨v.1, hpA v.2⟩, by rw [hq_verts]; exact Finset.mem_subtype.mpr v.2⟩
      invFun := fun w ↦ ⟨w.1.1, Finset.mem_subtype.mp (hq_verts ▸ w.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (vertexFinset q).card = (vertexFinset p.1).card := by
    simp only [← Fintype.card_coe]
    exact (Fintype.card_congr eP).symm
  have hsub :
      (principalSubmatrix (partialCov S A Aᶜ) (vertexFinset q)).submatrix eP eP =
        partialCov S (vertexFinset p.1) Aᶜ := by
    ext u v
    simp [principalSubmatrix_apply, partialCov_apply, eP]
  have hdet :
      (principalSubmatrix (partialCov S A Aᶜ) (vertexFinset q)).det =
        (partialCov S (vertexFinset p.1) Aᶜ).det := by
    rw [← hsub, det_submatrix_equiv_self]
  have hedge : edgeProd (partialCov S A Aᶜ)⁻¹ q = edgeProd S⁻¹ p.1 := by
    rw [inv_partialCov_compl hS A, principalSubmatrix_def]
    change edgeProd (S⁻¹.submatrix (SimpleGraph.Embedding.induce (G := G) (A : Set V)).toHom
      (SimpleGraph.Embedding.induce (G := G) (A : Set V)).toHom) q = _
    rw [← edgeProd_map, map_pathInduceEquiv]
    rfl
  rw [pathWeight_eq_det_principalSubmatrix hM q, hcard, hdet, hedge]

/-- Explicit concentration-minor formula for the partial covariance path weight of a path `p` in
the induced subgraph `G[A]`. -/
theorem pathWeight_partialCov_eq {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} (A : Finset V) (x y : A) (p : G.Path x.1 y.1)
    (hpA : (vertexFinset p.1) ⊆ A) :
    pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1 =
      (-1 : ℝ) ^ ((vertexFinset p.1).card + 1) *
        ((principalSubmatrix S⁻¹ (A \ (vertexFinset p.1))).det /
          (principalSubmatrix S⁻¹ A).det) *
          edgeProd S⁻¹ p.1 := by
  rw [pathWeight_partialCov_eq_det hS A x y p hpA, det_partialCov_compl_sub hS hpA]

end PathWeight

section CovarianceDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Covariance decomposition over a concentration graph: if `S` is positive definite and `S⁻¹` is
adapted to `G`, then `S x y` equals the sum of `pathWeight S p.1` over `p : G.Path x y`. -/
theorem cov_eq_sum_pathWeight {S : Matrix V V ℝ} (hS : S.PosDef)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsAdaptedTo S⁻¹ G) (x y : V) :
    S x y = ∑ p : G.Path x y, pathWeight S p.1 := by
  let : Invertible S := hS.isUnit.invertible
  have hinv : S x y = (S⁻¹)⁻¹ x y := by rw [Matrix.inv_inv_of_invertible]
  rw [hinv, inv_eq_sum_path S⁻¹ G (fun _ _ huv hne ↦ hG.adj_of_ne_zero huv hne) x y]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pathWeight_def, vertexFinset_def, principalSubmatrix_def]

/-- Induced-subgraph form of the partial covariance decomposition: for `S` positive definite with
`S⁻¹` adapted to `G`, `partialCovEntry S Aᶜ x.1 y.1` equals the sum of partial covariance path
weights over all paths in `G.induce A`. -/
theorem partialCovEntry_compl_eq_sum_pathWeight_induce {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsAdaptedTo S⁻¹ G)
    (A : Finset V) (x y : A) :
    partialCovEntry S Aᶜ x.1 y.1 =
      ∑ q : (G.induce (A : Set V)).Path x y, pathWeight (partialCov S A Aᶜ) q.1 := by
  have hM : (partialCov S A Aᶜ).PosDef := posDef_partialCov hS disjoint_compl_right
  have hGM : IsAdaptedTo (partialCov S A Aᶜ)⁻¹ (G.induce (A : Set V)) := by
    rw [inv_partialCov_compl hS A]
    exact hG.principalSubmatrix A
  rw [← partialCov_apply S A Aᶜ x y]
  exact cov_eq_sum_pathWeight hM (G.induce (A : Set V)) hGM x y

/-- Partial covariance decomposition over paths supported in `A`: for `S` positive definite with
`S⁻¹` adapted to `G`, `partialCovEntry S Aᶜ x.1 y.1` equals the sum of partial covariance path
weights over all paths in `G` from `x.1` to `y.1` whose vertices lie in `A`. -/
theorem partialCovEntry_compl_eq_sum_pathWeight {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsAdaptedTo S⁻¹ G)
    (A : Finset V) (x y : A) :
    partialCovEntry S Aᶜ x.1 y.1 =
      ∑ p : {p : G.Path x.1 y.1 // (vertexFinset p.1) ⊆ A},
        pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y p).1 := by
  rw [partialCovEntry_compl_eq_sum_pathWeight_induce hS hG A x y]
  exact (Fintype.sum_equiv (pathInduceEquiv G A x y) _ _ fun _ ↦ rfl).symm

end CovarianceDecomposition

section Factorization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Factorization of a covariance path weight into its partial covariance path weight and the
corresponding inflation factor: `ω(p, S) = ω(p, S_{AA·Aᶜ}) * IF_P^{Aᶜ}` whenever `P ⊆ A`. -/
theorem pathWeight_eq_partialCov_mul_inflationFactor {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {A : Finset V} {x y : A} (p : G.Path x.1 y.1)
    (hpA : (vertexFinset p.1) ⊆ A) :
    pathWeight S p.1 =
      pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1 *
        inflationFactor S (vertexFinset p.1) Aᶜ := by
  have hdisj : Disjoint (vertexFinset p.1) Aᶜ := disjoint_compl_right.mono_left hpA
  have hP_pos : 0 < (partialCov S (vertexFinset p.1) Aᶜ).det := (posDef_partialCov hS hdisj).det_pos
  rw [pathWeight_eq_det_principalSubmatrix hS p.1,
    pathWeight_partialCov_eq_det hS A x y p hpA,
    inflationFactor_eq_det_div_det_partialCov hS hdisj]
  have hdet :
      (partialCov S (vertexFinset p.1) Aᶜ).det *
        ((principalSubmatrix S (vertexFinset p.1)).det /
          (partialCov S (vertexFinset p.1) Aᶜ).det) =
      (principalSubmatrix S (vertexFinset p.1)).det := by
    field_simp [hP_pos.ne']
  calc
    (-1 : ℝ) ^ ((vertexFinset p.1).card + 1) *
        (principalSubmatrix S (vertexFinset p.1)).det * edgeProd S⁻¹ p.1
      = (-1 : ℝ) ^ ((vertexFinset p.1).card + 1) *
          ((partialCov S (vertexFinset p.1) Aᶜ).det *
            ((principalSubmatrix S (vertexFinset p.1)).det /
              (partialCov S (vertexFinset p.1) Aᶜ).det)) *
          edgeProd S⁻¹ p.1 := by rw [hdet]
    _ = (-1 : ℝ) ^ ((vertexFinset p.1).card + 1) *
          (partialCov S (vertexFinset p.1) Aᶜ).det * edgeProd S⁻¹ p.1 *
          ((principalSubmatrix S (vertexFinset p.1)).det /
            (partialCov S (vertexFinset p.1) Aᶜ).det) := by ring

/-- Sign invariance of covariance path weights under conditioning: `pathWeight S p.1` and
`pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1` have the same sign. -/
theorem sign_pathWeight_eq_sign_partialCov {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {A : Finset V} {x y : A} (p : G.Path x.1 y.1)
    (hpA : (vertexFinset p.1) ⊆ A) :
    SignType.sign (pathWeight S p.1) =
      SignType.sign
        (pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1) := by
  have hdisj : Disjoint (vertexFinset p.1) Aᶜ := disjoint_compl_right.mono_left hpA
  have hIF : 0 < inflationFactor S (vertexFinset p.1) Aᶜ :=
    lt_of_lt_of_le zero_lt_one (one_le_inflationFactor hS hdisj)
  rw [pathWeight_eq_partialCov_mul_inflationFactor hS p hpA, _root_.sign_mul,
    _root_.sign_pos hIF, mul_one]

/-- Magnitude monotonicity of covariance path weights under conditioning: the partial path weight
never exceeds the marginal path weight in absolute value. -/
theorem abs_pathWeight_ge_abs_partialCov {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {A : Finset V} {x y : A} (p : G.Path x.1 y.1)
    (hpA : (vertexFinset p.1) ⊆ A) :
    |pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1| ≤
      |pathWeight S p.1| := by
  have hdisj : Disjoint (vertexFinset p.1) Aᶜ := disjoint_compl_right.mono_left hpA
  have hIF : 1 ≤ inflationFactor S (vertexFinset p.1) Aᶜ := one_le_inflationFactor hS hdisj
  have hIF_nonneg : 0 ≤ inflationFactor S (vertexFinset p.1) Aᶜ := le_trans zero_le_one hIF
  rw [pathWeight_eq_partialCov_mul_inflationFactor hS p hpA, abs_mul, abs_of_nonneg hIF_nonneg]
  exact le_mul_of_one_le_right (abs_nonneg _) hIF

/-- For a nonzero path weight, conditioning leaves its magnitude unchanged if and only if the
inflation factor `IF_P^{Aᶜ}` equals `1`. -/
theorem abs_pathWeight_eq_abs_partialCov_iff {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {A : Finset V} {x y : A} (p : G.Path x.1 y.1)
    (hpA : (vertexFinset p.1) ⊆ A) (hw : pathWeight S p.1 ≠ 0) :
    |pathWeight S p.1| =
        |pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1| ↔
      inflationFactor S (vertexFinset p.1) Aᶜ = 1 := by
  have hdisj : Disjoint (vertexFinset p.1) Aᶜ := disjoint_compl_right.mono_left hpA
  have hIF : 1 ≤ inflationFactor S (vertexFinset p.1) Aᶜ := one_le_inflationFactor hS hdisj
  have hIF_nonneg : 0 ≤ inflationFactor S (vertexFinset p.1) Aᶜ := le_trans zero_le_one hIF
  have hfac := pathWeight_eq_partialCov_mul_inflationFactor hS p hpA
  have hw_part :
      pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfac
    exact hw hfac
  rw [hfac, abs_mul, abs_of_nonneg hIF_nonneg]
  constructor
  · intro heq
    have hmul :
        |pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1| *
          inflationFactor S (vertexFinset p.1) Aᶜ =
        |pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1| * 1 := by
      simpa using heq
    exact mul_left_cancel₀ (abs_ne_zero.mpr hw_part) hmul
  · intro h1
    rw [h1, mul_one]

/-- Fundamental factorization of a covariance path weight relative to its own vertex set `P`:
`ω(p, S) = ω(p, S_{PP·Pᶜ}) * IF_P`. -/
theorem pathWeight_eq_partialCov_compl_mul_inflationFactorCompl
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight S p.1 =
      pathWeight (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ)
        (pathInduceEquiv G (vertexFinset p.1) ⟨x, start_mem_vertexFinset p.1⟩
          ⟨y, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1 *
        inflationFactorCompl S (vertexFinset p.1) := by
  rw [inflationFactorCompl_def]
  exact pathWeight_eq_partialCov_mul_inflationFactor hS
    (x := ⟨x, start_mem_vertexFinset p.1⟩) (y := ⟨y, end_mem_vertexFinset p.1⟩)
    p subset_rfl

/-- Chain monotonicity of path weight magnitudes across subsets `P ⊆ A ⊆ V`:
`|ω(p, S_{PP·Pᶜ})| ≤ |ω(p, S_{AA·Aᶜ})| ≤ |ω(p, S)|`. -/
theorem abs_pathWeight_partialCov_le_of_subset {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {A : Finset V} {x y : A} (p : G.Path x.1 y.1)
    (hpA : (vertexFinset p.1) ⊆ A) :
    |pathWeight (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ)
        (pathInduceEquiv G (vertexFinset p.1) ⟨x.1, start_mem_vertexFinset p.1⟩
          ⟨y.1, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1| ≤
      |pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1| ∧
    |pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1| ≤
      |pathWeight S p.1| := by
  refine ⟨?_, abs_pathWeight_ge_abs_partialCov hS p hpA⟩
  set P := (vertexFinset p.1)
  have hdisj : Disjoint P (A \ P) := disjoint_sdiff_self_right
  have hIF : 1 ≤ inflationFactor S⁻¹ P (A \ P) := one_le_inflationFactor hS.inv hdisj
  have hIF_nonneg : 0 ≤ inflationFactor S⁻¹ P (A \ P) := le_trans zero_le_one hIF
  have hunion : P ∪ (A \ P) = A := Finset.union_sdiff_of_subset hpA
  have hK_P : (principalSubmatrix S⁻¹ P).det ≠ 0 :=
    (det_principalSubmatrix_pos hS.inv P).ne'
  have hK_A : (principalSubmatrix S⁻¹ A).det ≠ 0 :=
    (det_principalSubmatrix_pos hS.inv A).ne'
  have hwP := pathWeight_partialCov_eq hS P
    ⟨x.1, start_mem_vertexFinset p.1⟩ ⟨y.1, end_mem_vertexFinset p.1⟩ p subset_rfl
  have hwA := pathWeight_partialCov_eq hS A x y p hpA
  rw [Finset.sdiff_self, det_principalSubmatrix_empty] at hwP
  have hlink :
      pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1 =
        pathWeight (partialCov S P Pᶜ)
          (pathInduceEquiv G P ⟨x.1, start_mem_vertexFinset p.1⟩
            ⟨y.1, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1 *
          inflationFactor S⁻¹ P (A \ P) := by
    rw [hwA, hwP, inflationFactor_def, hunion]
    dsimp only [P] at *
    field_simp [hK_P, hK_A]
  rw [hlink, abs_mul, abs_of_nonneg hIF_nonneg]
  exact le_mul_of_one_le_right (abs_nonneg _) hIF

/-- For a chordless path `p` between `x` and `y` in `G` (with `S⁻¹` adapted to `G`), its
partial covariance weight relative to `P = (vertexFinset p.1)` equals `partialCovEntry S Pᶜ x y`. -/
theorem pathWeight_partialCov_compl_eq_partialCovEntry_of_isChordless
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (hc : p.1.IsChordless) :
    pathWeight (partialCov S (vertexFinset p.1) (vertexFinset p.1)ᶜ)
      (pathInduceEquiv G (vertexFinset p.1) ⟨x, start_mem_vertexFinset p.1⟩
        ⟨y, end_mem_vertexFinset p.1⟩ ⟨p, subset_rfl⟩).1 =
      partialCovEntry S (vertexFinset p.1)ᶜ x y := by
  classical
  let xP : (vertexFinset p.1) := ⟨x, start_mem_vertexFinset p.1⟩
  let yP : (vertexFinset p.1) := ⟨y, end_mem_vertexFinset p.1⟩
  have hsum := partialCovEntry_compl_eq_sum_pathWeight hS hG (vertexFinset p.1) xP yP
  have huniq : ∀ q : {q : G.Path x y // (vertexFinset q.1) ⊆ (vertexFinset p.1)},
      q = ⟨p, subset_rfl⟩ := fun q ↦ Subtype.ext <|
    (isChordless_iff_unique_in_vertexFinset p).mp hc q.1 q.2
  rw [hsum, Finset.sum_eq_single ⟨p, subset_rfl⟩]
  · intro q _ hne
    exact (hne (huniq q)).elim
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Chordless path factorization: if `S⁻¹` is adapted to `G` and `p : G.Path x y` is chordless,
then `ω(p, S) = σ_{xy·Pᶜ} * IF_P`. -/
theorem pathWeight_eq_partialCovEntry_mul_inflationFactorCompl_of_isChordless
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (hc : p.1.IsChordless) :
    pathWeight S p.1 =
      partialCovEntry S (vertexFinset p.1)ᶜ x y * inflationFactorCompl S (vertexFinset p.1) := by
  rw [pathWeight_eq_partialCov_compl_mul_inflationFactorCompl hS p,
    pathWeight_partialCov_compl_eq_partialCovEntry_of_isChordless hS hG p hc]

/-- When `p : G.Path x y` is the unique path between `x` and `y` in `G` (and `S⁻¹` is adapted to
`G`), its covariance path weight equals `S x y`. -/
theorem pathWeight_eq_cov_of_unique_path {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} (hG : IsAdaptedTo S⁻¹ G) {x y : V}
    (p : G.Path x y) (huniq : ∀ q : G.Path x y, q = p) :
    pathWeight S p.1 = S x y := by
  classical
  rw [cov_eq_sum_pathWeight hS G hG x y]
  symm
  rw [Finset.sum_eq_single p]
  · intro q _ hne
    exact (hne (huniq q)).elim
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Unique path factorization: if `S⁻¹` is adapted to `G` and `p` is the unique path between `x`
and `y` in `G`, then `S x y = σ_{xy·Pᶜ} * IF_P`. -/
theorem cov_eq_partialCovEntry_mul_inflationFactorCompl_of_unique_path
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (huniq : ∀ q : G.Path x y, q = p) :
    S x y =
      partialCovEntry S (vertexFinset p.1)ᶜ x y * inflationFactorCompl S (vertexFinset p.1) := by
  have hc : p.1.IsChordless :=
    (isChordless_iff_unique_in_vertexFinset p).mpr fun q _ ↦ huniq q
  rw [← pathWeight_eq_cov_of_unique_path hS hG p huniq]
  exact pathWeight_eq_partialCovEntry_mul_inflationFactorCompl_of_isChordless hS hG p hc

/-- When `p` is the unique path between `x` and `y` in `G` and `S⁻¹` is adapted to `G`, the
marginal covariance `S x y` and partial covariance `σ_{xy·Pᶜ}` have the same sign. -/
theorem sign_cov_eq_sign_partialCovEntry_of_unique_path
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (huniq : ∀ q : G.Path x y, q = p) :
    SignType.sign (S x y) = SignType.sign (partialCovEntry S (vertexFinset p.1)ᶜ x y) := by
  have hc : p.1.IsChordless :=
    (isChordless_iff_unique_in_vertexFinset p).mpr fun q _ ↦ huniq q
  rw [← pathWeight_eq_cov_of_unique_path hS hG p huniq,
    ← pathWeight_partialCov_compl_eq_partialCovEntry_of_isChordless hS hG p hc]
  exact sign_pathWeight_eq_sign_partialCov hS
    (x := ⟨x, start_mem_vertexFinset p.1⟩) (y := ⟨y, end_mem_vertexFinset p.1⟩)
    p subset_rfl

/-- When `p` is the unique path between `x` and `y` in `G` and `S⁻¹` is adapted to `G`,
`|σ_{xy·Pᶜ}| ≤ |S x y|`. -/
theorem abs_partialCovEntry_le_abs_cov_of_unique_path
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V}
    (hG : IsAdaptedTo S⁻¹ G) {x y : V} (p : G.Path x y) (huniq : ∀ q : G.Path x y, q = p) :
    |partialCovEntry S (vertexFinset p.1)ᶜ x y| ≤ |S x y| := by
  have hc : p.1.IsChordless :=
    (isChordless_iff_unique_in_vertexFinset p).mpr fun q _ ↦ huniq q
  rw [← pathWeight_eq_cov_of_unique_path hS hG p huniq,
    ← pathWeight_partialCov_compl_eq_partialCovEntry_of_isChordless hS hG p hc]
  exact abs_pathWeight_ge_abs_partialCov hS
    (x := ⟨x, start_mem_vertexFinset p.1⟩) (y := ⟨y, end_mem_vertexFinset p.1⟩)
    p subset_rfl

end Factorization

section ScaleInvariance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Congruence by an invertible diagonal matrix preserves positive definiteness. -/
theorem posDef_diagonal_mul_mul_diagonal {S : Matrix V V ℝ} (hS : S.PosDef)
    {d : V → ℝ} (hd : ∀ v, d v ≠ 0) :
    (diagonal d * S * diagonal d).PosDef := by
  let D : Matrix V V ℝ := diagonal d
  have hD_unit : IsUnit D := by
    rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ hd v
  have hD_star : star D = D := by
    simp [D, star_eq_conjTranspose]
  simpa only [hD_star] using (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := S) hD_unit).mpr hS

/-- Inverse of a diagonal congruence `(Δ S Δ)⁻¹ = Δ⁻¹ S⁻¹ Δ⁻¹` for positive-definite `S` and
nowhere-vanishing `d`. -/
theorem inv_diagonal_mul_mul_diagonal {S : Matrix V V ℝ} (hS : S.PosDef)
    {d : V → ℝ} (hd : ∀ v, d v ≠ 0) :
    (diagonal d * S * diagonal d)⁻¹ =
      diagonal (fun v ↦ (d v)⁻¹) * S⁻¹ * diagonal (fun v ↦ (d v)⁻¹) := by
  apply inv_eq_right_inv
  have hD : diagonal d * diagonal (fun v ↦ (d v)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst huv; simp [mul_inv_cancel₀ (hd u)]
    · simp [huv]
  have hSinv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS.isUnit)
  calc
    diagonal d * S * diagonal d * (diagonal (fun v ↦ (d v)⁻¹) * S⁻¹ * diagonal (fun v ↦ (d v)⁻¹))
      = diagonal d * S * (diagonal d * diagonal (fun v ↦ (d v)⁻¹)) * S⁻¹ *
          diagonal (fun v ↦ (d v)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = diagonal d * (S * S⁻¹) * diagonal (fun v ↦ (d v)⁻¹) := by
          rw [hD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hSinv, Matrix.mul_one, hD]

/-- Almost scale invariance of covariance path weights under diagonal congruence: for every
positive-definite `S`, nowhere-vanishing `d`, and simple path `p : G.Path x y`,
`pathWeight (diagonal d * S * diagonal d) p.1 = d x * d y * pathWeight S p.1`. -/
theorem pathWeight_diagonal_mul_mul_diagonal {S : Matrix V V ℝ} (hS : S.PosDef)
    {d : V → ℝ} (hd : ∀ v, d v ≠ 0) {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight (diagonal d * S * diagonal d) p.1 = d x * d y * pathWeight S p.1 := by
  have hGPos : (diagonal d * S * diagonal d).PosDef := posDef_diagonal_mul_mul_diagonal hS hd
  by_cases hxy : x = y
  · subst hxy
    have hnil : p.1 = SimpleGraph.Walk.nil :=
      (SimpleGraph.Walk.isPath_iff_nil.mp p.2).eq_nil
    rw [hnil, pathWeight_nil hGPos, pathWeight_nil hS]
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm, mul_left_comm]
  · set P := (vertexFinset p.1)
    have hsub :
        principalSubmatrix (diagonal d * S * diagonal d) P =
          diagonal (fun v : P ↦ d v.1) * principalSubmatrix S P *
            diagonal (fun v : P ↦ d v.1) := by
      ext u v
      simp [principalSubmatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hdet :
        (principalSubmatrix (diagonal d * S * diagonal d) P).det =
          (∏ v ∈ P, d v ^ 2) * (principalSubmatrix S P).det := by
      rw [hsub, det_mul, det_mul, det_diagonal]
      have hsq : (∏ v : P, d v.1) * (∏ v : P, d v.1) = ∏ v ∈ P, d v ^ 2 := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_attach (s := P) (f := fun v ↦ d v ^ 2)]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        ring
      calc
        (∏ v : P, d v.1) * (principalSubmatrix S P).det * (∏ v : P, d v.1)
          = (∏ v : P, d v.1) * (∏ v : P, d v.1) * (principalSubmatrix S P).det := by ring
        _ = (∏ v ∈ P, d v ^ 2) * (principalSubmatrix S P).det := by rw [hsq]
    have hedge_raw := edgeProd_diagonal_mul_mul_diagonal_mul_endpoints
      (fun v ↦ (d v)⁻¹) S⁻¹ p.1 p.2 hxy
    rw [← vertexFinset_def] at hedge_raw
    have hedge :
        edgeProd (diagonal d * S * diagonal d)⁻¹ p.1 =
          d x * d y * (∏ v ∈ P, (d v)⁻¹ ^ 2) * edgeProd S⁻¹ p.1 := by
      rw [inv_diagonal_mul_mul_diagonal hS hd]
      calc
        edgeProd (diagonal (fun v ↦ (d v)⁻¹) * S⁻¹ * diagonal (fun v ↦ (d v)⁻¹)) p.1
          = (d x * d y) * ((d x)⁻¹ * (d y)⁻¹ *
              edgeProd (diagonal (fun v ↦ (d v)⁻¹) * S⁻¹ * diagonal (fun v ↦ (d v)⁻¹)) p.1) := by
                field_simp [hd x, hd y]
        _ = d x * d y * (∏ v ∈ P, (d v)⁻¹ ^ 2) * edgeProd S⁻¹ p.1 := by
              rw [hedge_raw]
              ring
    have hcancel : (∏ v ∈ P, d v ^ 2) * (∏ v ∈ P, (d v)⁻¹ ^ 2) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun v _ ↦ ?_
      field_simp [hd v]
    rw [pathWeight_eq_det_principalSubmatrix hGPos p.1,
      pathWeight_eq_det_principalSubmatrix hS p.1, hdet, hedge]
    calc
      (-1 : ℝ) ^ (P.card + 1) * ((∏ v ∈ P, d v ^ 2) * (principalSubmatrix S P).det) *
          (d x * d y * (∏ v ∈ P, (d v)⁻¹ ^ 2) * edgeProd S⁻¹ p.1)
        = d x * d y * (((∏ v ∈ P, d v ^ 2) * (∏ v ∈ P, (d v)⁻¹ ^ 2)) *
            ((-1 : ℝ) ^ (P.card + 1) * (principalSubmatrix S P).det *
              edgeProd S⁻¹ p.1)) := by ring
      _ = d x * d y * ((-1 : ℝ) ^ (P.card + 1) * (principalSubmatrix S P).det *
            edgeProd S⁻¹ p.1) := by rw [hcancel, one_mul]

end ScaleInvariance

section MTP2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A positive-definite matrix `S` has nonnegative partial correlation matrix `partialCorrMatrix S`
if and only if every off-diagonal entry of `S⁻¹` is nonpositive (the Gaussian MTP₂ condition). -/
theorem partialCorrMatrix_nonneg_iff {S : Matrix V V ℝ} (hS : S.PosDef) :
    (∀ u v, 0 ≤ partialCorrMatrix S u v) ↔ ∀ u v, u ≠ v → S⁻¹ u v ≤ 0 := by
  have hK : S⁻¹.PosDef := hS.inv
  constructor
  · intro h u v huv
    have hR := h u v
    rw [partialCorrMatrix_apply, ite_eq_right_iff.mpr (fun heq ↦ (huv heq).elim)] at hR
    have hden : 0 < Real.sqrt (S⁻¹ u u * S⁻¹ v v) :=
      Real.sqrt_pos.mpr (mul_pos hK.diag_pos hK.diag_pos)
    have hneg : 0 ≤ -S⁻¹ u v := (div_nonneg_iff.mp hR).elim (fun ⟨a, _⟩ ↦ a)
      (fun ⟨_, b⟩ ↦ (not_le_of_gt hden b).elim)
    linarith
  · intro h u v
    rw [partialCorrMatrix_apply]
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      have hden : 0 ≤ Real.sqrt (S⁻¹ u u * S⁻¹ v v) := Real.sqrt_nonneg _
      exact div_nonneg (neg_nonneg.mpr (h u v huv)) hden

/-- Under the Gaussian MTP₂ condition (`S⁻¹ u v ≤ 0` for `u ≠ v`), every simple path has
nonnegative covariance path weight. -/
theorem pathWeight_nonneg_of_inv_nonpos {S : Matrix V V ℝ} (hS : S.PosDef)
    (hK : ∀ u v, u ≠ v → S⁻¹ u v ≤ 0) {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    0 ≤ pathWeight S p.1 := by
  rw [pathWeight_eq_det_principalSubmatrix hS p.1, vertexFinset_card_eq_length_add_one p.2]
  have hpow : (-1 : ℝ) ^ (p.1.length + 1 + 1) = (-1 : ℝ) ^ p.1.length := by
    rw [add_assoc, pow_add]
    norm_num
  have hdet : 0 < (principalSubmatrix S (vertexFinset p.1)).det :=
    det_principalSubmatrix_pos hS (vertexFinset p.1)
  have hedge : 0 ≤ (-1 : ℝ) ^ p.1.length * edgeProd S⁻¹ p.1 :=
    signed_edgeProd_nonneg p.1 fun _ _ huv ↦ hK _ _ huv.ne
  calc
    (-1 : ℝ) ^ (p.1.length + 1 + 1) * (principalSubmatrix S (vertexFinset p.1)).det *
        edgeProd S⁻¹ p.1
      = (principalSubmatrix S (vertexFinset p.1)).det *
          ((-1 : ℝ) ^ p.1.length * edgeProd S⁻¹ p.1) := by rw [hpow]; ring
    _ ≥ 0 := mul_nonneg hdet.le hedge

/-- If `S⁻¹` is strictly negative on every edge of `G`, then every path in `G` has strictly
positive covariance path weight. -/
theorem pathWeight_pos_of_inv_neg {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} (hK : ∀ u v, G.Adj u v → S⁻¹ u v < 0) {x y : V} (p : G.Path x y) :
    0 < pathWeight S p.1 := by
  rw [pathWeight_eq_det_principalSubmatrix hS p.1, vertexFinset_card_eq_length_add_one p.2]
  have hpow : (-1 : ℝ) ^ (p.1.length + 1 + 1) = (-1 : ℝ) ^ p.1.length := by
    rw [add_assoc, pow_add]
    norm_num
  have hdet : 0 < (principalSubmatrix S (vertexFinset p.1)).det :=
    det_principalSubmatrix_pos hS (vertexFinset p.1)
  have hedge : 0 < (-1 : ℝ) ^ p.1.length * edgeProd S⁻¹ p.1 :=
    signed_edgeProd_pos p.1 fun _ _ huv ↦ hK _ _ huv
  calc
    (-1 : ℝ) ^ (p.1.length + 1 + 1) * (principalSubmatrix S (vertexFinset p.1)).det *
        edgeProd S⁻¹ p.1
      = (principalSubmatrix S (vertexFinset p.1)).det *
          ((-1 : ℝ) ^ p.1.length * edgeProd S⁻¹ p.1) := by rw [hpow]; ring
    _ > 0 := mul_pos hdet hedge

/-- Under the Gaussian MTP₂ condition, every partial covariance path weight is nonnegative. -/
theorem partialCov_pathWeight_nonneg_of_inv_nonpos {S : Matrix V V ℝ} (hS : S.PosDef)
    (hK : ∀ u v, u ≠ v → S⁻¹ u v ≤ 0) {G : SimpleGraph V} {A : Finset V} {x y : A}
    (p : G.Path x.1 y.1) (hpA : (vertexFinset p.1) ⊆ A) :
    0 ≤ pathWeight (partialCov S A Aᶜ) (pathInduceEquiv G A x y ⟨p, hpA⟩).1 := by
  have hsgn := sign_pathWeight_eq_sign_partialCov hS p hpA
  rw [← _root_.sign_nonneg_iff, ← hsgn, _root_.sign_nonneg_iff]
  exact pathWeight_nonneg_of_inv_nonpos hS hK p

/-- Sign-switched MTP₂ nonnegativity: if `δ : V → ℝ` takes values in `{±1}` and
`diagonal δ * S⁻¹ * diagonal δ` has nonpositive off-diagonal entries, then
`0 ≤ δ x * δ y * pathWeight S p.1` for every path `p : G.Path x y`. -/
theorem signed_mtp2_pathWeight_nonneg {S : Matrix V V ℝ} (hS : S.PosDef)
    {δ : V → ℝ} (hδ : ∀ v, δ v = 1 ∨ δ v = -1)
    (hK : ∀ u v, u ≠ v → (diagonal δ * S⁻¹ * diagonal δ) u v ≤ 0)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    0 ≤ δ x * δ y * pathWeight S p.1 := by
  have hne : ∀ v, δ v ≠ 0 := fun v ↦ (hδ v).elim (fun h ↦ h ▸ one_ne_zero)
    (fun h ↦ h ▸ neg_ne_zero.mpr one_ne_zero)
  have hinv_eq : (fun v ↦ (δ v)⁻¹) = δ := by
    ext v
    rcases hδ v with h | h <;> simp [h]
  have hT : (diagonal δ * S * diagonal δ).PosDef := posDef_diagonal_mul_mul_diagonal hS hne
  have hT_inv : ∀ u v, u ≠ v → (diagonal δ * S * diagonal δ)⁻¹ u v ≤ 0 := by
    rw [inv_diagonal_mul_mul_diagonal hS hne, hinv_eq]
    exact hK
  rw [← pathWeight_diagonal_mul_mul_diagonal hS hne p]
  exact pathWeight_nonneg_of_inv_nonpos hT hT_inv p

/-- Common-sign property for signed MTP₂ concentration matrices: for any fixed endpoints `x, y`,
the path weights `pathWeight S p.1` over `p : G.Path x y` are either all nonnegative or all
nonpositive. -/
theorem signed_mtp2_pathWeight_same_sign {S : Matrix V V ℝ} (hS : S.PosDef)
    (hsigned : ∃ δ : V → ℝ, (∀ v, δ v = 1 ∨ δ v = -1) ∧
      ∀ u v, u ≠ v → (diagonal δ * S⁻¹ * diagonal δ) u v ≤ 0)
    {G : SimpleGraph V} (x y : V) :
    (∀ p : G.Path x y, 0 ≤ pathWeight S p.1) ∨ (∀ p : G.Path x y, pathWeight S p.1 ≤ 0) := by
  obtain ⟨δ, hδ, hK⟩ := hsigned
  have hprod_sign : δ x * δ y = 1 ∨ δ x * δ y = -1 := by
    rcases hδ x with hx | hx <;> rcases hδ y with hy | hy <;> simp [hx, hy]
  rcases hprod_sign with hpos | hneg
  · left
    intro p
    have hw := signed_mtp2_pathWeight_nonneg hS hδ hK p
    rwa [hpos, one_mul] at hw
  · right
    intro p
    have hw := signed_mtp2_pathWeight_nonneg hS hδ hK p
    rw [hneg, neg_one_mul] at hw
    linarith

end MTP2

end Papers.arxiv_1907_05781
