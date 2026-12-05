module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Roverato and Robert Castelo, "Path Weights in Concentration Graphs", arXiv:1907.05781v2,
https://arxiv.org/abs/1907.05781 (Biometrika, 107:705-722, 2020, DOI: 10.1093/biomet/asaa010).
Original paper copyright (c) 2019–2020 Alberto Roverato and Robert Castelo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1907_05781.GeneralizedWeights

/-!
# Normalized Path Weights, Upper and Lower Bounds, and Variation Independence

This module formalizes Section 6.3 of Roverato and Castelo (`arXiv:1907.05781v2`): the normalized
path weight `φ(p, R)`, upper and lower bounds for general diagonal congruences (Proposition 6.4)
and for the inflated correlation matrix (Corollary 6.5), strict non-attainment for nontrivial paths
on positive-definite matrices alongside asymptotic `±1` sharpness, and variation independence of
`(I - R)_{PP}` and `(I - R)_{Pᶜ Pᶜ}`.

## Main declarations

- `normalizedPathWeight`, `normalizedPathWeight_def`, `normalizedPathWeight_eq_prod_edgeFinset`:
  `φ(p, R) = det((I - R)_{Pᶜ Pᶜ}) ∏ R_{uv}`.
- `abs_partialCorrMatrix_lt_one`, `det_one_sub_partialCorrMatrix_principalSubmatrix_le_one`,
  `abs_normalizedPathWeight_le_one`, `abs_normalizedPathWeight_lt_one_of_ne`: bounds `|φ(p, R)| ≤ 1`
  and strict inequality `|φ(p, R)| < 1` for nontrivial paths (`x ≠ y`).
- `pathWeight_diagonal_eq_signed_mul_normalizedPathWeight`,
  `pathWeight_diagonal_div_eq_normalizedPathWeight`,
  `pathWeight_diagonal_div_eq_sign_mul_normalizedPathWeight`, `abs_pathWeight_diagonal_le`,
  `exists_posDef_normalizedWeight_ratio_ne_of_opposite_sign`: Proposition 6.4 and the
  opposite-sign scaling counterexample.
- `pathWeight_inflatedCorrMatrix_div_det_eq_normalizedPathWeight`, `inflatedCorrMatrix_det_bounds`:
  Corollary 6.5 (`-|Ω^V| ≤ ω(p, Ω^V) ≤ |Ω^V|` and `ω(p, Ω^V) / |Ω^V| = φ(p, R)`).
- `det_one_sub_partialCorrMatrix_compl_eq_one_iff`, `exists_posDef_normalizedPathWeight_gt`,
  `exists_posDef_normalizedPathWeight_lt`,
  `exists_posDef_one_sub_partialCorrMatrix_principalSubmatrix_eq`: asymptotic sharpness of `±1`
  bounds and variation independence of `(I - R)_{PP}` and `(I - R)_{Pᶜ Pᶜ}`.

## Source correspondence

- Section 6.3:
  - `φ(p, R)`: `normalizedPathWeight`, `normalizedPathWeight_eq_prod_edgeFinset`,
    `abs_normalizedPathWeight_le_one`.
  - Proposition 6.4 (Eq. (27)): `pathWeight_diagonal_div_eq_normalizedPathWeight`,
    `pathWeight_diagonal_div_eq_sign_mul_normalizedPathWeight`, `abs_pathWeight_diagonal_le`.
  - Corollary 6.5: `pathWeight_inflatedCorrMatrix_div_det_eq_normalizedPathWeight`,
    `inflatedCorrMatrix_det_bounds`.
  - Attainment / variation independence remarks: `det_one_sub_partialCorrMatrix_compl_eq_one_iff`,
    `abs_normalizedPathWeight_lt_one_of_ne`, `exists_posDef_normalizedPathWeight_gt`,
    `exists_posDef_normalizedPathWeight_lt`,
    `exists_posDef_one_sub_partialCorrMatrix_principalSubmatrix_eq`.

## Formalization notes

- Section 6.3 (Proposition 6.4 in `roverato-castelo-final-arxiv.tex`, `arXiv:1907.05781v2`): the
  ratio identity `ω(p, Γ) / (|Ω^V| √(d_x² σ_{xx·{x}ᶜ} d_y² σ_{yy·{y}ᶜ})) = φ(p, R)` requires
  `0 < d x * d y` (equivalently `d_x` and `d_y` have the same sign); in general it equals
  `sign(d x * d y) * φ(p, R)` (`pathWeight_diagonal_div_eq_sign_mul_normalizedPathWeight`,
  counterexample `exists_posDef_normalizedWeight_ratio_ne_of_opposite_sign`).
- Section 6.3 (line 599 of `roverato-castelo-final-arxiv.tex`, `arXiv:1907.05781v2`): states that
  the bounds `±1` for `φ(p, R)` are attained when `ρ_{uv·V \ {u, v}} = ±1` along all edges of `p`;
  for any positive-definite covariance matrix and any nontrivial path (`x ≠ y`),
  `|ρ_{uv·V \ {u, v}}| < 1` strictly, so `|φ(p, R)| < 1` strictly
  (`abs_normalizedPathWeight_lt_one_of_ne`), while `±1` are sharp supremum/infimum bounds
  (`exists_posDef_normalizedPathWeight_gt`, `exists_posDef_normalizedPathWeight_lt`).
-/

public section

open Matrix
open scoped Matrix Papers.arxiv_1907_05781

namespace Papers.arxiv_1907_05781

section NormalizedPathWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The normalized path weight `φ(p, R) = det((I - R)_{Pᶜ Pᶜ}) * p.edgeProd R` of a walk `p`
relative to `S`, where `R = partialCorrMatrix S` and `P = (vertexFinset p)`. -/
noncomputable def normalizedPathWeight (S : Matrix V V ℝ) {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : ℝ :=
  (principalSubmatrix (1 - partialCorrMatrix S) (vertexFinset p)ᶜ).det *
    edgeProd (partialCorrMatrix S) p

/-- Definitional expansion of `normalizedPathWeight`. -/
theorem normalizedPathWeight_def (S : Matrix V V ℝ) {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) :
    normalizedPathWeight S p =
      (principalSubmatrix (1 - partialCorrMatrix S) (vertexFinset p)ᶜ).det *
        edgeProd (partialCorrMatrix S) p := by rfl

/-- Undirected edge-product formula for `normalizedPathWeight` along a simple path `p`. -/
theorem normalizedPathWeight_eq_prod_edgeFinset {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    normalizedPathWeight S p.1 =
      (principalSubmatrix (1 - partialCorrMatrix S) (vertexFinset p.1)ᶜ).det *
        ∏ e ∈ (edgeFinset p.1),
          Sym2.lift ⟨fun u v ↦ partialCorrEntry S ({u, v}ᶜ : Finset V) u v, by
            intro u v
            dsimp only
            by_cases huv : u = v
            · subst huv; rfl
            · rw [← partialCorrMatrix_apply_eq_partialCorrEntry hS huv,
                ← partialCorrMatrix_apply_eq_partialCorrEntry hS (Ne.symm huv)]
              have h := congrFun (congrFun (posDef_one_sub_partialCorrMatrix hS).isHermitian v) u
              simpa [Matrix.sub_apply, Matrix.one_apply_ne huv, Matrix.one_apply_ne (Ne.symm huv)]
                using h⟩ e := by
  rw [normalizedPathWeight_def, edgeProd_partialCorrMatrix_eq_prod_edgeFinset hS p]

/-- Every off-diagonal partial correlation satisfies `|R_{uv}| < 1` strictly. -/
theorem abs_partialCorrMatrix_lt_one {S : Matrix V V ℝ} (hS : S.PosDef) {u v : V}
    (huv : u ≠ v) : |partialCorrMatrix S u v| < 1 := by
  have hR := det_principalSubmatrix_pos (posDef_one_sub_partialCorrMatrix hS) {u, v}
  have hsym : partialCorrMatrix S v u = partialCorrMatrix S u v := by
    have h := congrFun (congrFun (posDef_one_sub_partialCorrMatrix hS).isHermitian u) v
    simpa [Matrix.sub_apply, Matrix.one_apply_ne huv, Matrix.one_apply_ne (Ne.symm huv)] using h
  have h11 : (1 - partialCorrMatrix S) u u = 1 := by simp [partialCorrMatrix_apply]
  have h22 : (1 - partialCorrMatrix S) v v = 1 := by simp [partialCorrMatrix_apply]
  have h12 : (1 - partialCorrMatrix S) u v = -partialCorrMatrix S u v := by
    simp [Matrix.sub_apply, Matrix.one_apply_ne huv]
  have h21 : (1 - partialCorrMatrix S) v u = -partialCorrMatrix S u v := by
    rw [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm huv), hsym, zero_sub]
  rw [det_principalSubmatrix_pair _ huv] at hR
  simp only [h11, h22, h12, h21, one_mul, neg_mul_neg] at hR
  have hsq : partialCorrMatrix S u v ^ 2 < 1 := by linarith [sq (partialCorrMatrix S u v)]
  exact abs_lt.mpr ⟨by nlinarith [sq_nonneg (partialCorrMatrix S u v + 1)],
    by nlinarith [sq_nonneg (1 - partialCorrMatrix S u v)]⟩

/-- For every subset `A ⊆ V`, `det((I - R)_{AA}) ≤ 1`. -/
theorem det_one_sub_partialCorrMatrix_principalSubmatrix_le_one
    {S : Matrix V V ℝ} (hS : S.PosDef) (A : Finset V) :
    (principalSubmatrix (1 - partialCorrMatrix S) A).det ≤ 1 := by
  have hle := det_principalSubmatrix_le_prod_diag (posDef_one_sub_partialCorrMatrix hS) A
  have hprod : (∏ v ∈ A, (1 - partialCorrMatrix S) v v) = 1 :=
    Finset.prod_eq_one fun v _ ↦ by simp [partialCorrMatrix_apply]
  exact hle.trans_eq hprod

private lemma abs_edgeProd_partialCorrMatrix_le_one {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} : ∀ {x y : V} (w : G.Walk x y),
    |edgeProd (partialCorrMatrix S) w| ≤ 1
  | _, _, .nil => by simp
  | _, _, .cons huv q => by
    rw [edgeProd_cons, abs_mul]
    have h1 := (abs_partialCorrMatrix_lt_one hS huv.ne).le
    have h2 := abs_edgeProd_partialCorrMatrix_le_one (hS := hS) q
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma abs_edgeProd_partialCorrMatrix_lt_one {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (w : G.Walk x y) (hxy : x ≠ y) :
    |edgeProd (partialCorrMatrix S) w| < 1 := by
  cases w with
  | nil => exact (hxy rfl).elim
  | cons huv q =>
    rw [edgeProd_cons, abs_mul]
    have hlt := abs_partialCorrMatrix_lt_one hS huv.ne
    have hle := abs_edgeProd_partialCorrMatrix_le_one (hS := hS) q
    calc
      |partialCorrMatrix S _ _| * |edgeProd (partialCorrMatrix S) q|
        ≤ |partialCorrMatrix S _ _| * 1 := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ < 1 := by simpa using hlt

/-- The normalized path weight satisfies `|φ(p, R)| ≤ 1` (hence `-1 ≤ φ(p, R) ≤ 1`). -/
theorem abs_normalizedPathWeight_le_one {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    |normalizedPathWeight S p| ≤ 1 := by
  rw [normalizedPathWeight_def, abs_mul]
  have hdet_pos : 0 < (principalSubmatrix (1 - partialCorrMatrix S) (vertexFinset p)ᶜ).det :=
    det_principalSubmatrix_pos (posDef_one_sub_partialCorrMatrix hS) (vertexFinset p)ᶜ
  have hdet_le : (principalSubmatrix (1 - partialCorrMatrix S) (vertexFinset p)ᶜ).det ≤ 1 :=
    det_one_sub_partialCorrMatrix_principalSubmatrix_le_one hS (vertexFinset p)ᶜ
  rw [abs_of_pos hdet_pos]
  exact (mul_le_mul hdet_le (abs_edgeProd_partialCorrMatrix_le_one (hS := hS) p)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- For a positive-definite covariance matrix and any nontrivial path (`x ≠ y`), the strict
inequality `|φ(p, R)| < 1` holds (no positive-definite matrix attains `φ(p, R) = ±1`). -/
theorem abs_normalizedPathWeight_lt_one_of_ne {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hxy : x ≠ y) :
    |normalizedPathWeight S p| < 1 := by
  rw [normalizedPathWeight_def, abs_mul]
  have hdet_pos : 0 < (principalSubmatrix (1 - partialCorrMatrix S) (vertexFinset p)ᶜ).det :=
    det_principalSubmatrix_pos (posDef_one_sub_partialCorrMatrix hS) (vertexFinset p)ᶜ
  have hdet_le : (principalSubmatrix (1 - partialCorrMatrix S) (vertexFinset p)ᶜ).det ≤ 1 :=
    det_one_sub_partialCorrMatrix_principalSubmatrix_le_one hS (vertexFinset p)ᶜ
  rw [abs_of_pos hdet_pos]
  calc
    (principalSubmatrix (1 - partialCorrMatrix S) (vertexFinset p)ᶜ).det *
        |edgeProd (partialCorrMatrix S) p|
      ≤ 1 * |edgeProd (partialCorrMatrix S) p| :=
        mul_le_mul_of_nonneg_right hdet_le (abs_nonneg _)
    _ < 1 := by simpa using abs_edgeProd_partialCorrMatrix_lt_one hS p hxy

/-- Signed scaling identity for normalized path weights: for any diagonal congruence `Γ = Δ S Δ`
with nowhere-vanishing `d` and any path `p : G.Path x y`,
`ω(p, Γ) = d_x d_y * |Ω^V| √(σ_{xx·{x}ᶜ} σ_{yy·{y}ᶜ}) * φ(p, R)`. -/
theorem pathWeight_diagonal_eq_signed_mul_normalizedPathWeight
    {S : Matrix V V ℝ} (hS : S.PosDef) {d : V → ℝ} (hd : ∀ v, d v ≠ 0)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight (diagonal d * S * diagonal d) p.1 =
      d x * d y *
        Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y) *
        (inflatedCorrMatrix S).det *
        normalizedPathWeight S p.1 := by
  have hdet_inv : (inflatedCorrMatrix S).det = (1 - partialCorrMatrix S).det⁻¹ := by
    rw [inflatedCorrMatrix_def, det_nonsing_inv, Ring.inverse_eq_inv']
  have hsub_det :
      (principalSubmatrix (inflatedCorrMatrix S) (vertexFinset p.1)).det =
        (principalSubmatrix (1 - partialCorrMatrix S) (vertexFinset p.1)ᶜ).det *
          (inflatedCorrMatrix S).det := by
    rw [det_principalSubmatrix_eq_det_compl_div_det_inv (posDef_inflatedCorrMatrix hS)
        (vertexFinset p.1),
      inflatedCorrMatrix_inv hS, div_eq_mul_inv, ← hdet_inv]
  rw [pathWeight_diagonal_mul_mul_diagonal hS hd p,
    pathWeight_eq_sqrt_partialCov_mul_pathWeight_inflatedCorrMatrix hS p,
    pathWeight_inflatedCorrMatrix_eq hS p, hsub_det, normalizedPathWeight_def]
  ring

private lemma sqrt_sq_mul_partialCov_eq (S : Matrix V V ℝ) (d : V → ℝ) (x y : V) :
    Real.sqrt (d x ^ 2 * partialCovEntry S ({x}ᶜ) x x *
        (d y ^ 2 * partialCovEntry S ({y}ᶜ) y y)) =
      |d x * d y| * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y) := by
  have hrearr :
      d x ^ 2 * partialCovEntry S ({x}ᶜ) x x * (d y ^ 2 * partialCovEntry S ({y}ᶜ) y y) =
        (d x * d y) ^ 2 * (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y) := by
    ring
  rw [hrearr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Positive-product ratio identity: when `0 < d x * d y`,
`ω(p, Γ) / (|Ω^V| √(d_x² σ_{xx·{x}ᶜ} d_y² σ_{yy·{y}ᶜ})) = φ(p, R)`. -/
theorem pathWeight_diagonal_div_eq_normalizedPathWeight
    {S : Matrix V V ℝ} (hS : S.PosDef) {d : V → ℝ} (hd : ∀ v, d v ≠ 0)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) (hxy : 0 < d x * d y) :
    pathWeight (diagonal d * S * diagonal d) p.1 /
        ((inflatedCorrMatrix S).det *
          Real.sqrt (d x ^ 2 * partialCovEntry S ({x}ᶜ) x x *
            (d y ^ 2 * partialCovEntry S ({y}ᶜ) y y))) =
      normalizedPathWeight S p.1 := by
  have hx_cov : 0 < partialCovEntry S ({x}ᶜ) x x :=
    partialCovEntry_self_pos hS (Finset.notMem_compl.mpr (Finset.mem_singleton_self x))
  have hy_cov : 0 < partialCovEntry S ({y}ᶜ) y y :=
    partialCovEntry_self_pos hS (Finset.notMem_compl.mpr (Finset.mem_singleton_self y))
  have hsqrt_id :
      Real.sqrt (d x ^ 2 * partialCovEntry S ({x}ᶜ) x x *
          (d y ^ 2 * partialCovEntry S ({y}ᶜ) y y)) =
        (d x * d y) * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y) := by
    rw [sqrt_sq_mul_partialCov_eq, abs_of_pos hxy]
  have hden_ne :
      (inflatedCorrMatrix S).det *
        ((d x * d y) * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y)) ≠
        0 :=
    mul_ne_zero (lt_of_lt_of_le zero_lt_one (one_le_det_inflatedCorrMatrix hS)).ne'
      (mul_ne_zero hxy.ne' (Real.sqrt_pos.mpr (mul_pos hx_cov hy_cov)).ne')
  rw [pathWeight_diagonal_eq_signed_mul_normalizedPathWeight hS hd p, hsqrt_id,
    show d x * d y * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y) *
        (inflatedCorrMatrix S).det * normalizedPathWeight S p.1 =
      (inflatedCorrMatrix S).det *
        ((d x * d y) * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y)) *
        normalizedPathWeight S p.1 by ring,
    mul_div_cancel_left₀ _ hden_ne]

/-- General ratio identity for diagonal congruences: for arbitrary nowhere-vanishing `d`,
`ω(p, Γ) / (|Ω^V| √(d_x² σ_{xx·{x}ᶜ} d_y² σ_{yy·{y}ᶜ})) = sign(d_x d_y) * φ(p, R)`. -/
theorem pathWeight_diagonal_div_eq_sign_mul_normalizedPathWeight
    {S : Matrix V V ℝ} (hS : S.PosDef) {d : V → ℝ} (hd : ∀ v, d v ≠ 0)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight (diagonal d * S * diagonal d) p.1 /
        ((inflatedCorrMatrix S).det *
          Real.sqrt (d x ^ 2 * partialCovEntry S ({x}ᶜ) x x *
            (d y ^ 2 * partialCovEntry S ({y}ᶜ) y y))) =
      (if 0 < d x * d y then (1 : ℝ) else -1) * normalizedPathWeight S p.1 := by
  have hx_cov : 0 < partialCovEntry S ({x}ᶜ) x x :=
    partialCovEntry_self_pos hS (Finset.notMem_compl.mpr (Finset.mem_singleton_self x))
  have hy_cov : 0 < partialCovEntry S ({y}ᶜ) y y :=
    partialCovEntry_self_pos hS (Finset.notMem_compl.mpr (Finset.mem_singleton_self y))
  have hdx_ne : d x * d y ≠ 0 := mul_ne_zero (hd x) (hd y)
  have hden_ne :
      (inflatedCorrMatrix S).det *
        (|d x * d y| * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y)) ≠
        0 :=
    mul_ne_zero (lt_of_lt_of_le zero_lt_one (one_le_det_inflatedCorrMatrix hS)).ne'
      (mul_ne_zero (abs_ne_zero.mpr hdx_ne) (Real.sqrt_pos.mpr (mul_pos hx_cov hy_cov)).ne')
  rw [pathWeight_diagonal_eq_signed_mul_normalizedPathWeight hS hd p, sqrt_sq_mul_partialCov_eq]
  by_cases hpos : 0 < d x * d y
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim), one_mul]
    rw [show d x * d y * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y) *
          (inflatedCorrMatrix S).det * normalizedPathWeight S p.1 =
        (inflatedCorrMatrix S).det *
          (|d x * d y| * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y)) *
          normalizedPathWeight S p.1 by rw [abs_of_pos hpos]; ring,
      mul_div_cancel_left₀ _ hden_ne]
  · have hneg : d x * d y < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdx_ne
    rw [ite_eq_right_iff.mpr (fun h ↦ (hpos h).elim)]
    rw [show d x * d y * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y) *
          (inflatedCorrMatrix S).det * normalizedPathWeight S p.1 =
        (inflatedCorrMatrix S).det *
          (|d x * d y| * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y)) *
          (-1 * normalizedPathWeight S p.1) by rw [abs_of_neg hneg]; ring,
      mul_div_cancel_left₀ _ hden_ne]

/-- Upper and lower magnitude bounds for congruent path weights:
`|ω(p, Γ)| ≤ |Ω^V| √(d_x² σ_{xx·{x}ᶜ} d_y² σ_{yy·{y}ᶜ})` for every nowhere-vanishing `d`. -/
theorem abs_pathWeight_diagonal_le
    {S : Matrix V V ℝ} (hS : S.PosDef) {d : V → ℝ} (hd : ∀ v, d v ≠ 0)
    {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    |pathWeight (diagonal d * S * diagonal d) p.1| ≤
      (inflatedCorrMatrix S).det *
        Real.sqrt (d x ^ 2 * partialCovEntry S ({x}ᶜ) x x *
          (d y ^ 2 * partialCovEntry S ({y}ᶜ) y y)) := by
  have hdet_pos : 0 < (inflatedCorrMatrix S).det :=
    lt_of_lt_of_le zero_lt_one (one_le_det_inflatedCorrMatrix hS)
  rw [pathWeight_diagonal_eq_signed_mul_normalizedPathWeight hS hd p, sqrt_sq_mul_partialCov_eq,
    abs_mul, abs_mul, abs_mul, abs_of_pos hdet_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    |d x * d y| * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y) *
        (inflatedCorrMatrix S).det * |normalizedPathWeight S p.1|
      ≤ |d x * d y| * Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y) *
          (inflatedCorrMatrix S).det * 1 :=
        mul_le_mul_of_nonneg_left (abs_normalizedPathWeight_le_one hS p.1) (by positivity)
    _ = (inflatedCorrMatrix S).det *
          (|d x * d y| *
            Real.sqrt (partialCovEntry S ({x}ᶜ) x x * partialCovEntry S ({y}ᶜ) y y)) := by
        ring

/-- Counterexample showing that the unguarded identity
`ω(p, Γ) / (|Ω^V| √(d_x² σ_{xx·{x}ᶜ} d_y² σ_{yy·{y}ᶜ})) = φ(p, R)` fails when `d x * d y < 0`:
on `Fin 2` with `S = [[1, 1/2], [1/2, 1]]` and `d = ![-1, 1]`, the LHS is `-1/2` while
`φ(p, R) = 1/2`. -/
theorem exists_posDef_normalizedWeight_ratio_ne_of_opposite_sign :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (_ : S.PosDef) (d : Fin 2 → ℝ) (_ : ∀ v, d v ≠ 0)
      (G : SimpleGraph (Fin 2)) (_ : IsAdaptedTo S⁻¹ G) (x y : Fin 2) (p : G.Path x y),
      pathWeight (diagonal d * S * diagonal d) p.1 /
          ((inflatedCorrMatrix S).det *
            Real.sqrt (d x ^ 2 * partialCovEntry S ({x}ᶜ) x x *
              (d y ^ 2 * partialCovEntry S ({y}ᶜ) y y))) ≠
        normalizedPathWeight S p.1 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (1 : ℝ) else (1 / 2 : ℝ)
  have hS : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [S, eq_comm]) fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ (S *ᵥ x) =
        (x 0 + (1 / 2 : ℝ) * x 1) ^ 2 + (3 / 4 : ℝ) * x 1 ^ 2 := by
      simp [S, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hsum]
    by_contra hle
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by
      have h1 : (3 / 4 : ℝ) * x 1 ^ 2 ≤ 0 := by linarith [sq_nonneg (x 0 + (1 / 2 : ℝ) * x 1)]
      nlinarith)
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
      have h2 : (x 0 + (1 / 2 : ℝ) * x 1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x 1)]
      rw [hx1, mul_zero, add_zero] at h2
      exact le_antisymm h2 (sq_nonneg _))
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  have hd : ∀ v, d v ≠ 0 := fun v ↦ by fin_cases v <;> norm_num [d]
  have hG : IsAdaptedTo S⁻¹ (⊤ : SimpleGraph (Fin 2)) :=
    (isAdaptedTo_def S⁻¹ (⊤ : SimpleGraph (Fin 2))).mpr fun _ _ huv _ ↦ huv
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  let p : (⊤ : SimpleGraph (Fin 2)).Path 0 1 := ⟨hadj.toWalk, hadj.isPath_toWalk⟩
  have hSinv : S⁻¹ = Matrix.of fun i j ↦ if i = j then (4 / 3 : ℝ) else -(2 / 3 : ℝ) := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hphi : normalizedPathWeight S p.1 = 1 / 2 := by
    have hpv : (vertexFinset p.1) = Finset.univ := by
      ext v
      fin_cases v <;> simp [p, mem_vertexFinset]
    have hR01 : partialCorrMatrix S 0 1 = 1 / 2 := by
      rw [partialCorrMatrix_apply, hSinv]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply, neg_neg]
      rw [show (4 / 3 : ℝ) * (4 / 3 : ℝ) = (4 / 3 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [normalizedPathWeight_def, hpv, Finset.compl_univ, det_principalSubmatrix_empty, one_mul]
    simpa [p, SimpleGraph.Adj.toWalk] using hR01
  have hratio := pathWeight_diagonal_div_eq_sign_mul_normalizedPathWeight hS hd p
  have hneg : ¬ 0 < d 0 * d 1 := by norm_num [d]
  rw [ite_eq_right_iff.mpr (fun h ↦ (hneg h).elim), hphi] at hratio
  refine ⟨S, hS, d, hd, ⊤, hG, 0, 1, p, ?_⟩
  rw [hratio, hphi]
  norm_num

/-- Normalized inflated correlation weight ratio: for any path `p : G.Path x y`,
`ω(p, Ω^V) / |Ω^V| = φ(p, R)`. -/
theorem pathWeight_inflatedCorrMatrix_div_det_eq_normalizedPathWeight
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    pathWeight (inflatedCorrMatrix S) p.1 / (inflatedCorrMatrix S).det =
      normalizedPathWeight S p.1 := by
  have hd : ∀ v : V, Real.sqrt (S⁻¹ v v) ≠ 0 :=
    fun v ↦ (Real.sqrt_pos.mpr hS.inv.diag_pos).ne'
  have hxy : 0 < Real.sqrt (S⁻¹ x x) * Real.sqrt (S⁻¹ y y) :=
    mul_pos (Real.sqrt_pos.mpr hS.inv.diag_pos) (Real.sqrt_pos.mpr hS.inv.diag_pos)
  have hdiv := pathWeight_diagonal_div_eq_normalizedPathWeight hS hd p hxy
  have h_eq : Real.sqrt (Real.sqrt (S⁻¹ x x) ^ 2 * partialCovEntry S ({x}ᶜ) x x *
      (Real.sqrt (S⁻¹ y y) ^ 2 * partialCovEntry S ({y}ᶜ) y y)) = 1 := by
    rw [Real.sq_sqrt hS.inv.diag_pos.le, Real.sq_sqrt hS.inv.diag_pos.le,
      partialCovEntry_compl_self hS x, partialCovEntry_compl_self hS y,
      mul_inv_cancel₀ hS.inv.diag_pos.ne', mul_inv_cancel₀ hS.inv.diag_pos.ne', one_mul,
      Real.sqrt_one]
  rw [← inflatedCorrMatrix_eq hS, h_eq, mul_one] at hdiv
  exact hdiv

/-- Upper and lower determinant bounds for inflated correlation path weights:
`-|Ω^V| ≤ ω(p, Ω^V) ≤ |Ω^V|`. -/
theorem inflatedCorrMatrix_det_bounds
    {S : Matrix V V ℝ} (hS : S.PosDef) {G : SimpleGraph V} {x y : V} (p : G.Path x y) :
    -(inflatedCorrMatrix S).det ≤ pathWeight (inflatedCorrMatrix S) p.1 ∧
      pathWeight (inflatedCorrMatrix S) p.1 ≤ (inflatedCorrMatrix S).det := by
  have hdet_pos : 0 < (inflatedCorrMatrix S).det :=
    lt_of_lt_of_le zero_lt_one (one_le_det_inflatedCorrMatrix hS)
  have hphi := abs_le.mp (abs_normalizedPathWeight_le_one hS p.1)
  have heq : pathWeight (inflatedCorrMatrix S) p.1 =
      (inflatedCorrMatrix S).det * normalizedPathWeight S p.1 := by
    rw [← pathWeight_inflatedCorrMatrix_div_det_eq_normalizedPathWeight hS p,
      mul_div_cancel₀ _ hdet_pos.ne']
  rw [heq]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Characterization of unit complementary determinant of `I - R`:
`det((I - R)_{Pᶜ Pᶜ}) = 1 ↔ R_{Pᶜ Pᶜ} = 0`. -/
theorem det_one_sub_partialCorrMatrix_compl_eq_one_iff
    {S : Matrix V V ℝ} (hS : S.PosDef) (P : Finset V) :
    (principalSubmatrix (1 - partialCorrMatrix S) Pᶜ).det = 1 ↔
      principalSubmatrix (partialCorrMatrix S) Pᶜ = 0 := by
  have hprod : (∏ v ∈ Pᶜ, (1 - partialCorrMatrix S) v v) = 1 :=
    Finset.prod_eq_one fun v _ ↦ by simp [partialCorrMatrix_apply]
  have hiff := det_principalSubmatrix_eq_prod_diag_iff (posDef_one_sub_partialCorrMatrix hS) Pᶜ
  rw [hprod] at hiff
  refine hiff.trans ⟨fun hd ↦ ?_, fun h0 ↦ ?_⟩
  · ext u v
    by_cases huv : u = v
    · subst huv
      simp [principalSubmatrix_apply, partialCorrMatrix_apply]
    · have hd_uv := hd huv
      have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      simp only [principalSubmatrix_apply, Matrix.sub_apply, Matrix.one_apply_ne huv',
        zero_sub, neg_eq_zero] at hd_uv
      simpa [principalSubmatrix_apply] using hd_uv
  · intro u v huv
    have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    have h0_uv := congrFun (congrFun h0 u) v
    rw [principalSubmatrix_apply, Matrix.zero_apply] at h0_uv
    rw [principalSubmatrix_apply, Matrix.sub_apply, Matrix.one_apply_ne huv', h0_uv, sub_zero]

private lemma fin2_corr_witness {r : ℝ} (hr1 : -1 < r) (hr2 : r < 1) :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (_ : S.PosDef) (G : SimpleGraph (Fin 2))
      (_ : IsAdaptedTo S⁻¹ G) (x y : Fin 2) (p : G.Path x y),
      x ≠ y ∧ normalizedPathWeight S p.1 = r := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (1 : ℝ) else r
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [sq_nonneg (1 - r), sq_nonneg (1 + r)]
  have hS : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [S, eq_comm]) fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ (S *ᵥ x) = (x 0 + r * x 1) ^ 2 + (1 - r ^ 2) * x 1 ^ 2 := by
      simp [S, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hsum]
    by_contra hle
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by
      have h1 : (1 - r ^ 2) * x 1 ^ 2 ≤ 0 := by linarith [sq_nonneg (x 0 + r * x 1)]
      nlinarith)
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
      have h2 : (x 0 + r * x 1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x 1)]
      rw [hx1, mul_zero, add_zero] at h2
      exact le_antisymm h2 (sq_nonneg _))
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
  have hSinv : S⁻¹ = (1 - r ^ 2)⁻¹ •
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -r := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two] <;>
      field_simp [h1r.ne'] <;> ring
  have hG : IsAdaptedTo S⁻¹ (⊤ : SimpleGraph (Fin 2)) :=
    (isAdaptedTo_def S⁻¹ (⊤ : SimpleGraph (Fin 2))).mpr fun _ _ huv _ ↦ huv
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  let p : (⊤ : SimpleGraph (Fin 2)).Path 0 1 := ⟨hadj.toWalk, hadj.isPath_toWalk⟩
  have hphi : normalizedPathWeight S p.1 = r := by
    have hpv : (vertexFinset p.1) = Finset.univ := by
      ext v
      fin_cases v <;> simp [p, mem_vertexFinset]
    have hR01 : partialCorrMatrix S 0 1 = r := by
      rw [partialCorrMatrix_apply, hSinv]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one, ← sq, Real.sqrt_sq (inv_pos.mpr h1r).le]
      field_simp [h1r.ne']
    rw [normalizedPathWeight_def, hpv, Finset.compl_univ, det_principalSubmatrix_empty, one_mul]
    simpa [p, SimpleGraph.Adj.toWalk] using hR01
  exact ⟨S, hS, ⊤, hG, 0, 1, p, by decide, hphi⟩

/-- Asymptotic upper sharpness of the `φ(p, R) ≤ 1` bound: for every `ε > 0`, there exists a
positive-definite `2 × 2` covariance matrix `S` and an edge path `p` with
`1 - ε < φ(p, R)`. -/
theorem exists_posDef_normalizedPathWeight_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (_ : S.PosDef) (G : SimpleGraph (Fin 2))
      (_ : IsAdaptedTo S⁻¹ G) (x y : Fin 2) (p : G.Path x y),
      x ≠ y ∧ 1 - ε < normalizedPathWeight S p.1 := by
  have hm_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hm_le1 : min ε 1 ≤ 1 := min_le_right ε 1
  have hm_le : min ε 1 ≤ ε := min_le_left ε 1
  obtain ⟨S, hS, G, hG, x, y, p, hne, hphi⟩ :=
    fin2_corr_witness (r := 1 - min ε 1 / 2) (by linarith) (by linarith)
  exact ⟨S, hS, G, hG, x, y, p, hne, by rw [hphi]; linarith⟩

/-- Asymptotic lower sharpness of the `-1 ≤ φ(p, R)` bound: for every `ε > 0`, there exists a
positive-definite `2 × 2` covariance matrix `S` and an edge path `p` with
`φ(p, R) < -1 + ε`. -/
theorem exists_posDef_normalizedPathWeight_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (_ : S.PosDef) (G : SimpleGraph (Fin 2))
      (_ : IsAdaptedTo S⁻¹ G) (x y : Fin 2) (p : G.Path x y),
      x ≠ y ∧ normalizedPathWeight S p.1 < -1 + ε := by
  have hm_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hm_le1 : min ε 1 ≤ 1 := min_le_right ε 1
  have hm_le : min ε 1 ≤ ε := min_le_left ε 1
  obtain ⟨S, hS, G, hG, x, y, p, hne, hphi⟩ :=
    fin2_corr_witness (r := -(1 - min ε 1 / 2)) (by linarith) (by linarith)
  exact ⟨S, hS, G, hG, x, y, p, hne, by rw [hphi]; linarith⟩

/-- Variation independence of `(I - R)_{PP}` and `(I - R)_{Pᶜ Pᶜ}`: for any subset `P ⊆ V` and any
pair of positive-definite unit-diagonal matrices `A` on `P` and `B` on `Pᶜ`, there exists a
positive-definite matrix `S` on `V` such that `(1 - R)_{PP} = A` and `(1 - R)_{Pᶜ Pᶜ} = B`. -/
theorem exists_posDef_one_sub_partialCorrMatrix_principalSubmatrix_eq
    (P : Finset V) (A : Matrix P P ℝ) (B : Matrix (Pᶜ : Finset V) (Pᶜ : Finset V) ℝ)
    (hA : A.PosDef) (hB : B.PosDef) (hAdiag : ∀ i : P, A i i = 1)
    (hBdiag : ∀ j : (Pᶜ : Finset V), B j j = 1) :
    ∃ (S : Matrix V V ℝ) (_ : S.PosDef),
      principalSubmatrix (1 - partialCorrMatrix S) P = A ∧
      principalSubmatrix (1 - partialCorrMatrix S) Pᶜ = B := by
  let e := sumComplEquiv P
  let M : Matrix V V ℝ := (Matrix.fromBlocks A 0 0 B).submatrix e.symm e.symm
  have hblk_pos : (Matrix.fromBlocks A (0 : Matrix P (Pᶜ : Finset V) ℝ) 0 B).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [IsHermitian, fromBlocks_conjTranspose, hA.isHermitian.eq, hB.isHermitian.eq]
      simp only [conjTranspose_zero]
    · have hsum : star x ⬝ᵥ (Matrix.fromBlocks A (0 : Matrix P (Pᶜ : Finset V) ℝ) 0 B *ᵥ x) =
          star (fun i ↦ x (Sum.inl i)) ⬝ᵥ (A *ᵥ (fun i ↦ x (Sum.inl i))) +
          star (fun j ↦ x (Sum.inr j)) ⬝ᵥ (B *ᵥ (fun j ↦ x (Sum.inr j))) := by
        simp [dotProduct, mulVec, Fintype.sum_sum_type]
      rw [hsum]
      by_cases h1 : (fun i ↦ x (Sum.inl i)) = 0
      · have h2 : (fun j ↦ x (Sum.inr j)) ≠ 0 := by
          intro h2
          apply hx
          ext z
          cases z with
          | inl i => exact congrFun h1 i
          | inr j => exact congrFun h2 j
        have h1z : star (fun i ↦ x (Sum.inl i)) ⬝ᵥ (A *ᵥ (fun i ↦ x (Sum.inl i))) = 0 := by
          simp [h1]
        rw [h1z, zero_add]
        exact hB.dotProduct_mulVec_pos h2
      · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1)
          (hB.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ x (Sum.inr j)))
  have hM_pos : M.PosDef := hblk_pos.submatrix e.symm.injective
  have hM_diag : ∀ v : V, M v v = 1 := fun v ↦ by
    by_cases hv : v ∈ P
    · simp [M, e, hv, hAdiag]
    · simp [M, e, hv, hBdiag]
  let S : Matrix V V ℝ := M⁻¹
  have hS_pos : S.PosDef := hM_pos.inv
  have hS_inv : S⁻¹ = M := by
    let : Invertible M := hM_pos.isUnit.invertible
    exact Matrix.inv_inv_of_invertible M
  have h1R : 1 - partialCorrMatrix S = M := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [Matrix.sub_apply, partialCorrMatrix_apply, hM_diag]
    · simp [Matrix.sub_apply, Matrix.one_apply_ne huv, partialCorrMatrix_apply, huv, hS_inv,
        hM_diag]
  refine ⟨S, hS_pos, ?_, ?_⟩
  · ext i j
    rw [principalSubmatrix_apply, h1R]
    simp [M, e, i.2, j.2]
  · ext i j
    rw [principalSubmatrix_apply, h1R]
    have hi : i.1 ∉ P := Finset.mem_compl.mp i.2
    have hj : j.1 ∉ P := Finset.mem_compl.mp j.2
    simp [M, e, hi, hj]

end NormalizedPathWeights

end Papers.arxiv_1907_05781
