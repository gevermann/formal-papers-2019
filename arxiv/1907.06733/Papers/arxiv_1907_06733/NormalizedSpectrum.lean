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

public import PaperLib.Combinatorics.GraphCurvature.WeightedForman
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Ascending Normalized Laplacian Spectrum and Spectral Basis

Formalization under standard Lean axioms of the ascending normalized graph Laplacian spectrum,
orthonormal eigenbasis orthogonal to `v ↦ √(deg_G(v))`, Rayleigh quotient bound for `λ₁`, and
nonconstant `rwDriftLaplacian` eigenfunction construction used in Section 3 of Bonini, Carroll,
Dinh, Dye, Frederick, and Pearse,
*Condensed Ricci Curvature of Complete and Strongly Regular Graphs* (`arXiv:1907.06733v1`).

## Main declarations

- **Ascending normalized Laplacian eigenvalues**: `ascNormLapEigenvalue`,
  `ascNormLapEigenvalue_def`, `ascNormLapEigenvalue_apply`, `ascNormLapEigenvalue_mono`,
  `ascNormLapEigenvalue_nonneg`, `ascNormLapEigenvalue_le_two`, `ascNormLapEigenvalue_zero`,
  `sum_ascNormLapEigenvalue_eq_trace`.
- **Connected spectral gap, disconnected vanishing, trace identity, and `λ₁` eigenfunctions**:
  `ascNormLapEigenvalue_one_pos`, `ascNormLapEigenvalue_one_eq_zero_of_not_connected`,
  `ascNormLapEigenvalue_one_pos_iff`, `sum_ascNormLapEigenvalue_eq_card`,
  `ascNormLapEigenvalue_one_mul_dotProduct_le`,
  `exists_nonconst_eigenfunction_ascNormLapEigenvalue_one`.

## Source correspondence

Corresponds to `CompleteSRGraphRicci.tex` (`arXiv:1907.06733v1`):
- Section 3, normalized Laplacian eigenvalues `0 = λ₀ ≤ λ₁ ≤ ...`,
  positivity iff connected, trace sum, Rayleigh quotient characterization, and eigenfunction for
  `λ₁`:
  `ascNormLapEigenvalue`, `ascNormLapEigenvalue_def`, `ascNormLapEigenvalue_apply`,
  `ascNormLapEigenvalue_mono`, `ascNormLapEigenvalue_nonneg`, `ascNormLapEigenvalue_le_two`,
  `ascNormLapEigenvalue_zero`, `sum_ascNormLapEigenvalue_eq_trace`,
  `ascNormLapEigenvalue_one_pos`, `ascNormLapEigenvalue_one_eq_zero_of_not_connected`,
  `ascNormLapEigenvalue_one_pos_iff`, `sum_ascNormLapEigenvalue_eq_card`,
  `ascNormLapEigenvalue_one_mul_dotProduct_le`,
  `exists_nonconst_eigenfunction_ascNormLapEigenvalue_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_06733

open Finset Matrix SimpleGraph
open scoped BigOperators InnerProductSpace

/-! ### 1. Ascending Normalized Laplacian Eigenvalues -/

section AscendingEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ascending eigenvalues `λ₀ ≤ λ₁ ≤ ... ≤ λ_{n-1}` of the normalized graph Laplacian
`G.normLapMatrix`, indexed by `Fin (Fintype.card V)`. -/
noncomputable def ascNormLapEigenvalue (i : Fin (Fintype.card V)) : ℝ :=
  G.isHermitian_normLapMatrix.eigenvalues₀ i.rev

/-- Definitional expansion of `ascNormLapEigenvalue`. -/
theorem ascNormLapEigenvalue_def :
    ascNormLapEigenvalue G = fun i ↦ G.isHermitian_normLapMatrix.eigenvalues₀ i.rev := by
  rfl

/-- Pointwise evaluation of `ascNormLapEigenvalue`. -/
@[simp, grind =]
theorem ascNormLapEigenvalue_apply (i : Fin (Fintype.card V)) :
    ascNormLapEigenvalue G i = G.isHermitian_normLapMatrix.eigenvalues₀ i.rev := by
  rfl

/-- The ascending normalized Laplacian eigenvalues `ascNormLapEigenvalue G` are monotone. -/
theorem ascNormLapEigenvalue_mono : Monotone (ascNormLapEigenvalue G) := by
  intro i j hij
  rw [ascNormLapEigenvalue_apply, ascNormLapEigenvalue_apply]
  exact G.isHermitian_normLapMatrix.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every ascending normalized Laplacian eigenvalue is nonnegative. -/
theorem ascNormLapEigenvalue_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ ascNormLapEigenvalue G i := by
  exact G.eigenvalues₀_normLapMatrix_nonneg i.rev

/-- Every ascending normalized Laplacian eigenvalue is at most `2`. -/
theorem ascNormLapEigenvalue_le_two (i : Fin (Fintype.card V)) :
    ascNormLapEigenvalue G i ≤ 2 := by
  exact G.eigenvalues₀_normLapMatrix_le_two i.rev

/-- On any nonempty finite vertex type, the smallest normalized Laplacian eigenvalue `λ₀` is `0`. -/
theorem ascNormLapEigenvalue_zero [Nonempty V] :
    ascNormLapEigenvalue G ⟨0, Fintype.card_pos⟩ = 0 := by
  let hH := G.isHermitian_normLapMatrix
  have hge := ascNormLapEigenvalue_nonneg G ⟨0, Fintype.card_pos⟩
  have hdet : G.normLapMatrix.det = 0 := by
    rw [G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul, Matrix.det_mul, Matrix.det_mul,
      G.det_lapMatrix_eq_zero ℝ, mul_zero, zero_mul]
  rw [hH.det_eq_prod_eigenvalues] at hdet
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
  obtain ⟨v, _, hv⟩ := Finset.prod_eq_zero_iff.mp hdet
  let j : Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v
  have hle : ascNormLapEigenvalue G ⟨0, Fintype.card_pos⟩ ≤ hH.eigenvalues₀ j := by
    rw [ascNormLapEigenvalue_apply]
    exact hH.eigenvalues₀_antitone (by simp only [Fin.le_def, Fin.val_rev]; omega)
  have hj : hH.eigenvalues₀ j = 0 := hv
  linarith

/-- The sum of all ascending normalized Laplacian eigenvalues equals the trace of
`G.normLapMatrix`. -/
theorem sum_ascNormLapEigenvalue_eq_trace :
    ∑ i : Fin (Fintype.card V), ascNormLapEigenvalue G i = G.normLapMatrix.trace := by
  let hH := G.isHermitian_normLapMatrix
  let revEquiv : Fin (Fintype.card V) ≃ Fin (Fintype.card V) :=
    { toFun := Fin.rev
      invFun := Fin.rev
      left_inv := Fin.rev_rev
      right_inv := Fin.rev_rev }
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm.trans revEquiv
  have hsum := hH.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsum
  rw [hsum]
  symm
  refine Fintype.sum_equiv e (fun x ↦ hH.eigenvalues x) (ascNormLapEigenvalue G) fun x ↦ ?_
  rw [ascNormLapEigenvalue_apply]
  simp [e, revEquiv, Matrix.IsHermitian.eigenvalues]

end AscendingEigenvalues

/-! ### 2. Connected Orthonormal Eigenbasis and `λ₁` Characterizations -/

section ConnectedSpectralBasis

private lemma eq_const_of_forall_adj {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {f : V → ℝ} (hf : ∀ u v : V, G.Adj u v → f u = f v) :
    ∀ u v : V, f u = f v := by
  intro u v
  obtain ⟨p⟩ := hG.preconnected u v
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

private lemma degree_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    0 < G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ => exact hadj.degree_pos_left

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_orthonormalBasis_normLapMatrix {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
      (lam : Fin (Fintype.card V) → ℝ),
      G.isHermitian_normLapMatrix.eigenvalues₀ = lam ∧
      Antitone lam ∧
      (∀ k, Matrix.toEuclideanLin G.normLapMatrix (B k) = lam k • B k) ∧
      (∀ k, G.normLapMatrix *ᵥ ⇑(B k) = lam k • ⇑(B k)) ∧
      (∃ c : ℝ, c ≠ 0 ∧
        ∀ v, ⇑(B ⟨Fintype.card V - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) v =
          c * Real.sqrt (G.degree v)) ∧
      0 < lam ⟨Fintype.card V - 2, by omega⟩ := by
  let n : ℕ := Fintype.card V
  let s : V → ℝ := fun v ↦ Real.sqrt (G.degree v)
  let sE : EuclideanSpace ℝ V := WithLp.toLp 2 s
  have hs_pos : ∀ v : V, 0 < s v := fun v ↦
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hG hcard v))
  have hsE_ne : sE ≠ 0 := by
    obtain ⟨v₀⟩ := hG.nonempty
    intro h0
    exact (hs_pos v₀).ne' (congr_fun (congrArg WithLp.ofLp h0) v₀)
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ sE)ᗮ
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin G.normLapMatrix
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normLapMatrix
  have hT_sE : T sE = 0 := by
    apply PiLp.ext
    intro v
    simpa [T, Matrix.toLpLin_apply, sE, s] using
      congr_fun G.normLapMatrix_mulVec_sqrtDeg_eq_zero v
  have hW_inv : ∀ v ∈ W, T v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hT_symm v sE, hT_sE, inner_zero_right]
  let TW : W →ₗ[ℝ] W := T.restrict hW_inv
  have hTW_symm : TW.IsSymmetric := hT_symm.restrict_invariant hW_inv
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ sE)
    rw [finrank_span_singleton hsE_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd
    omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hTW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hTW_symm.eigenvalues hm
  let c : ℝ := ‖sE‖⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hsE_ne)
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • sE
  let lam : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val, hi⟩).2, mul_zero]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪sE, (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val, hj⟩).2
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
        star_trivial, horth, mul_zero]
    · have heq : i = j := Fin.ext (by omega)
      simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, c]
      have hnorm_ne : ‖sE‖ ≠ 0 := norm_ne_zero_iff.mpr hsE_ne
      field_simp [hnorm_ne]
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  have hBk : ∀ k : Fin n, B k = Bvec k := fun k ↦ by
    dsimp [B]
    rw [OrthonormalBasis.coe_mk]
  have hBeig_op : ∀ k : Fin n, T (B k) = lam k • B k := fun k ↦ by
    rw [hBk k]
    by_cases hk : k.val < n - 1
    · simp only [Bvec, lam, hk, ↓reduceDIte]
      exact congrArg Subtype.val (hTW_symm.apply_eigenvectorBasis hm ⟨k.val, hk⟩)
    · simp only [Bvec, lam, hk, ↓reduceDIte, zero_smul]
      rw [map_smul, hT_sE, smul_zero]
  have hBeig_mat : ∀ k : Fin n, G.normLapMatrix *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    ext v
    simpa [T, Matrix.toLpLin_apply] using congrFun (congrArg WithLp.ofLp (hBeig_op k)) v
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦ by
    let k : Fin n := ⟨j.val, by omega⟩
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have hpsd := G.posSemidef_normLapMatrix.dotProduct_mulVec_nonneg u
    have hBk_eq : (B k : EuclideanSpace ℝ V) = (bW j : EuclideanSpace ℝ V) := by
      rw [hBk k]
      simp [Bvec, k, j.isLt]
    have hlamk_eq : lam k = lamW j := by simp [lam, k, j.isLt]
    have heig : G.normLapMatrix *ᵥ u = lamW j • u := by
      simpa [u, hBk_eq, hlamk_eq] using hBeig_mat k
    have hu1 : dotProduct u u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1
        rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    simpa only [star_trivial, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpsd
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lam, hi, hj, ↓reduceDIte]
      exact hTW_symm.eigenvalues_antitone hm (by exact hij)
    · by_cases hi : i.val < n - 1
      · simp only [lam, hi, hj, ↓reduceDIte]
        exact hlamW_nn ⟨i.val, hi⟩
      · simp only [lam, hi, hj, ↓reduceDIte, le_rfl]
  have heig0 : G.isHermitian_normLapMatrix.eigenvalues₀ = lam := by
    change (Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normLapMatrix).eigenvalues
      finrank_euclideanSpace = lam
    exact LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hT_symm finrank_euclideanSpace
      B hlam_anti hBeig_op
  let i₁ : Fin n := ⟨n - 2, by omega⟩
  have hi₁_lt : i₁.val < n - 1 := by dsimp [i₁]; omega
  have hlam1_nn : 0 ≤ lam i₁ := by
    simpa [lam, hi₁_lt] using hlamW_nn ⟨n - 2, by omega⟩
  have hlam1_ne : lam i₁ ≠ 0 := by
    intro h0
    have hker : G.normLapMatrix *ᵥ ⇑(B i₁) = 0 := by
      rw [hBeig_mat i₁, h0, zero_smul]
    rw [G.normLapMatrix_mulVec_eq_zero_iff] at hker
    have hconst := eq_const_of_forall_adj hG hker
    obtain ⟨v₀⟩ := hG.nonempty
    let c₀ : ℝ := ⇑(B i₁) v₀ / s v₀
    have hBi₁_mem : B i₁ ∈ ℝ ∙ sE := by
      rw [Submodule.mem_span_singleton]
      refine ⟨c₀, PiLp.ext fun v ↦ ?_⟩
      have hv := hconst v v₀
      have hs_ne : s v ≠ 0 := (hs_pos v).ne'
      simp only [PiLp.smul_apply, smul_eq_mul, sE]
      calc c₀ * s v = (⇑(B i₁) v / s v) * s v := by rw [hv]
        _ = ⇑(B i₁) v := div_mul_cancel₀ _ hs_ne
    have hBi₁_orth : B i₁ ∈ W := by
      rw [hBk i₁]
      simp only [Bvec, hi₁_lt, ↓reduceDIte]
      exact (bW ⟨n - 2, hi₁_lt⟩).2
    have hzero : B i₁ = 0 := by
      have hinf : B i₁ ∈ (ℝ ∙ sE) ⊓ (ℝ ∙ sE)ᗮ := Submodule.mem_inf.mpr ⟨hBi₁_mem, hBi₁_orth⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hinf
    have hnorm := B.orthonormal.1 i₁
    simp [hzero] at hnorm
  refine ⟨B, lam, heig0, hlam_anti, hBeig_op, hBeig_mat, ?_, lt_of_le_of_ne hlam1_nn hlam1_ne.symm⟩
  refine ⟨c, hc_ne, fun v ↦ ?_⟩
  rw [hBk ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩]
  simp [Bvec, sE, s]

/-- On a connected finite simple graph with at least two vertices, the sum of all ascending
normalized Laplacian eigenvalues equals `Fintype.card V`. -/
theorem sum_ascNormLapEigenvalue_eq_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∑ i : Fin (Fintype.card V), ascNormLapEigenvalue G i = (Fintype.card V : ℝ) := by
  rw [sum_ascNormLapEigenvalue_eq_trace, G.trace_normLapMatrix]
  have hite : ∀ v : V, (if G.degree v = 0 then (0 : ℝ) else 1) = 1 := fun v ↦ by
    simp [(degree_pos_of_connected hG hcard v).ne']
  simp [hite]

/-- On a connected finite simple graph with at least two vertices, the second smallest
normalized Laplacian eigenvalue `λ₁` is strictly positive. -/
theorem ascNormLapEigenvalue_one_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < ascNormLapEigenvalue G ⟨1, hcard⟩ := by
  obtain ⟨_, lam, heig0, _, _, _, _, hpos⟩ :=
    exists_orthonormalBasis_normLapMatrix hG hcard
  rw [ascNormLapEigenvalue_apply, heig0]
  have hrev : (⟨1, hcard⟩ : Fin (Fintype.card V)).rev = ⟨Fintype.card V - 2, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
  rwa [hrev]

/-- On a disconnected finite simple graph with at least two vertices, the second smallest
normalized Laplacian eigenvalue `λ₁` equals `0`. -/
theorem ascNormLapEigenvalue_one_eq_zero_of_not_connected {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnot : ¬ G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ascNormLapEigenvalue G ⟨1, hcard⟩ = 0 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u₀, v₀, hnr⟩ : ∃ u₀ v₀ : V, ¬ G.Reachable u₀ v₀ := by
    by_contra hall
    push Not at hall
    exact hnot ⟨hall⟩
  let wVal : V → ℝ := fun w ↦ if G.degree w = 0 then 1 else Real.sqrt (G.degree w)
  have hwVal_pos : ∀ w : V, 0 < wVal w := fun w ↦ by
    by_cases hd : G.degree w = 0
    · simp [wVal, hd]
    · simp only [wVal, hd, ↓reduceIte]
      exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
  let x₁ : V → ℝ := fun w ↦ if G.Reachable u₀ w then wVal w else 0
  let x₂ : V → ℝ := fun w ↦ if G.Reachable u₀ w then 0 else wVal w
  let e₁ : EuclideanSpace ℝ V := WithLp.toLp 2 x₁
  let e₂ : EuclideanSpace ℝ V := WithLp.toLp 2 x₂
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congrArg WithLp.ofLp h0) u₀
    have h1 : x₁ u₀ = 0 := h
    simp only [x₁, Reachable.rfl, ↓reduceIte] at h1
    exact (hwVal_pos u₀).ne' h1
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congrArg WithLp.ofLp h0) v₀
    have h1 : x₂ v₀ = 0 := h
    simp only [x₂, hnr, ↓reduceIte] at h1
    exact (hwVal_pos v₀).ne' h1
  have horth : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hr : G.Reachable u₀ w <;> simp [e₁, e₂, x₁, x₂, hr]
  have hker₁ : G.normLapMatrix *ᵥ x₁ = 0 := by
    rw [G.normLapMatrix_mulVec_eq_zero_iff]
    intro a b hab
    have hda : G.degree a ≠ 0 := (G.degree_pos_of_adj hab).ne'
    have hdb : G.degree b ≠ 0 := (G.degree_pos_of_adj hab.symm).ne'
    have hriff : G.Reachable u₀ a ↔ G.Reachable u₀ b :=
      ⟨fun h ↦ h.trans hab.reachable, fun h ↦ h.trans hab.symm.reachable⟩
    by_cases hr : G.Reachable u₀ a
    · have hrb : G.Reachable u₀ b := hriff.mp hr
      simp [x₁, wVal, hr, hrb, hda, hdb]
    · have hrb : ¬ G.Reachable u₀ b := mt hriff.mpr hr
      simp [x₁, hr, hrb]
  have hker₂ : G.normLapMatrix *ᵥ x₂ = 0 := by
    rw [G.normLapMatrix_mulVec_eq_zero_iff]
    intro a b hab
    have hda : G.degree a ≠ 0 := (G.degree_pos_of_adj hab).ne'
    have hdb : G.degree b ≠ 0 := (G.degree_pos_of_adj hab.symm).ne'
    have hriff : G.Reachable u₀ a ↔ G.Reachable u₀ b :=
      ⟨fun h ↦ h.trans hab.reachable, fun h ↦ h.trans hab.symm.reachable⟩
    by_cases hr : G.Reachable u₀ a
    · have hrb : G.Reachable u₀ b := hriff.mp hr
      simp [x₂, hr, hrb]
    · have hrb : ¬ G.Reachable u₀ b := mt hriff.mpr hr
      simp [x₂, wVal, hr, hrb, hda, hdb]
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin G.normLapMatrix
  have hTe₁ : T e₁ = 0 := PiLp.ext fun w ↦ by
    simpa [T, Matrix.toLpLin_apply, e₁] using congr_fun hker₁ w
  have hTe₂ : T e₂ = 0 := PiLp.ext fun w ↦ by
    simpa [T, Matrix.toLpLin_apply, e₂] using congr_fun hker₂ w
  let vPair : Fin 2 → EuclideanSpace ℝ V := ![e₁, e₂]
  have hli : LinearIndependent ℝ vPair := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases i <;> simp [vPair, he₁_ne, he₂_ne]
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [vPair] using horth
      · simpa [vPair, real_inner_comm] using horth
      · exact absurd rfl hij
  let U₀ : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ (Set.range vPair)
  have hdim₀ : Module.finrank ℝ U₀ = 2 := by simpa [U₀] using finrank_span_eq_card hli
  have hU₀_ker : ∀ z ∈ U₀, T z = 0 := fun z hz ↦ by
    rw [← LinearMap.mem_ker]
    refine Submodule.span_le.mpr ?_ hz
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [vPair, LinearMap.mem_ker, hTe₁, hTe₂]
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normLapMatrix
  let n : ℕ := Fintype.card V
  let i₁ : Fin n := ⟨n - 2, by omega⟩
  obtain ⟨U₁, hdim₁, hU₁_le⟩ :=
    hT_symm.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace i₁
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₀
  have hsup_le : Module.finrank ℝ ↥(U₁ ⊔ U₀) ≤ n := by
    simpa [n, finrank_euclideanSpace] using Submodule.finrank_le (U₁ ⊔ U₀)
  have hinf_pos : 0 < Module.finrank ℝ ↥(U₁ ⊓ U₀) := by
    dsimp [i₁] at hdim₁
    omega
  have hne_bot : U₁ ⊓ U₀ ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let u : EuclideanSpace ℝ V := ‖z‖⁻¹ • z
  have hu_mem₁ : u ∈ U₁ := Submodule.smul_mem U₁ _ hz.1
  have hu_mem₀ : u ∈ U₀ := Submodule.smul_mem U₀ _ hz.2
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzne)]
  have hle0 : ascNormLapEigenvalue G ⟨1, hcard⟩ ≤ 0 := by
    have h := hU₁_le u hu_mem₁ hu_norm
    rw [hU₀_ker u hu_mem₀, inner_zero_left, map_zero] at h
    have hrev : (⟨1, hcard⟩ : Fin n).rev = i₁ := by
      ext
      simp only [Fin.val_rev, i₁]
    rw [ascNormLapEigenvalue_apply, hrev]
    exact h
  exact le_antisymm hle0 (ascNormLapEigenvalue_nonneg G ⟨1, hcard⟩)

/-- On any finite simple graph with at least two vertices, `0 < λ₁` if and only if `G` is
connected. -/
theorem ascNormLapEigenvalue_one_pos_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) :
    0 < ascNormLapEigenvalue G ⟨1, hcard⟩ ↔ G.Connected := by
  refine ⟨fun hpos ↦ ?_, fun hG ↦ ascNormLapEigenvalue_one_pos hG hcard⟩
  by_contra hnot
  rw [ascNormLapEigenvalue_one_eq_zero_of_not_connected hnot hcard] at hpos
  exact lt_irrefl 0 hpos

/-- Rayleigh quotient lower bound for `λ₁`: if `G` is connected with at least two vertices and `y`
is orthogonal to `v ↦ √(deg_G(v))`, then `λ₁ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.normLapMatrix *ᵥ y)`. -/
theorem ascNormLapEigenvalue_one_mul_dotProduct_le {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {y : V → ℝ}
    (hy : dotProduct y (fun v ↦ Real.sqrt (G.degree v)) = 0) :
    ascNormLapEigenvalue G ⟨1, hcard⟩ * dotProduct y y ≤ dotProduct y (G.normLapMatrix *ᵥ y) := by
  obtain ⟨B, lam, heig0, hlam_anti, hBeig_op, _, ⟨c, _, hB_last⟩, _⟩ :=
    exists_orthonormalBasis_normLapMatrix hG hcard
  let n : ℕ := Fintype.card V
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  let i₁ : Fin n := ⟨n - 2, by omega⟩
  have hlam1 : ascNormLapEigenvalue G ⟨1, hcard⟩ = lam i₁ := by
    rw [ascNormLapEigenvalue_apply, heig0]
    rfl
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin G.normLapMatrix
  have hquad : dotProduct y (G.normLapMatrix *ᵥ y) = ∑ k : Fin n, lam k * ‖B.repr x k‖ ^ 2 := by
    have hinner : dotProduct y (G.normLapMatrix *ᵥ y) = RCLike.re ⟪T x, x⟫_ℝ := by
      simp only [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        T, Matrix.toLpLin_apply, x]
    rw [hinner]
    exact LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis T B hBeig_op x
  have hnorm : dotProduct y y = ∑ k : Fin n, ‖B.repr x k‖ ^ 2 := by
    have h1 : dotProduct y y = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq, x, Real.norm_eq_abs]
    rw [h1]
    simp_rw [B.repr_apply_apply]
    exact (B.sum_sq_norm_inner_right x).symm
  have hlast : B.repr x i₀ = 0 := by
    rw [B.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    calc dotProduct (WithLp.ofLp x) ⇑(B i₀)
        = dotProduct y (fun v ↦ c * Real.sqrt (G.degree v)) := by
          congr 1; funext v; exact hB_last v
      _ = dotProduct y (c • fun v ↦ Real.sqrt (G.degree v)) := rfl
      _ = c * dotProduct y (fun v ↦ Real.sqrt (G.degree v)) := by
          rw [dotProduct_smul, smul_eq_mul]
      _ = 0 := by rw [hy, mul_zero]
  rw [hlam1, hnorm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : k = i₀
  · subst hk
    simp [hlast]
  · have hkle : k ≤ i₁ := by
      change k.val ≤ n - 2
      have hk_ne : k.val ≠ n - 1 := fun h ↦ hk (Fin.ext h)
      have hk_lt := k.isLt
      omega
    exact mul_le_mul_of_nonneg_right (hlam_anti hkle) (sq_nonneg _)

/-- On a connected finite simple graph with at least two vertices, there exists a nonconstant
eigenfunction `f : V → ℝ` of `G.rwDriftLaplacian` with eigenvalue `-λ₁`. -/
theorem exists_nonconst_eigenfunction_ascNormLapEigenvalue_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ f : V → ℝ, (∃ u v : V, G.Adj u v ∧ f u ≠ f v) ∧
      ∀ v : V, G.rwDriftLaplacian f v = -(ascNormLapEigenvalue G ⟨1, hcard⟩) * f v := by
  obtain ⟨B, lam, heig0, _, _, hBeig_mat, ⟨c, hc_ne, hB_last⟩, _⟩ :=
    exists_orthonormalBasis_normLapMatrix hG hcard
  let n : ℕ := Fintype.card V
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  let i₁ : Fin n := ⟨n - 2, by omega⟩
  have hlam1 : ascNormLapEigenvalue G ⟨1, hcard⟩ = lam i₁ := by
    rw [ascNormLapEigenvalue_apply, heig0]
    rfl
  let y : V → ℝ := ⇑(B i₁)
  let f : V → ℝ := fun v ↦ y v / Real.sqrt (G.degree v)
  have hne_i : i₁ ≠ i₀ := by simp [Fin.ext_iff, i₁, i₀]; omega
  have hy_orth : dotProduct y (fun v ↦ Real.sqrt (G.degree v)) = 0 := by
    have horth : ⟪B i₀, B i₁⟫_ℝ = 0 := B.orthonormal.2 hne_i.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
    have hdot : c * dotProduct y (fun v ↦ Real.sqrt (G.degree v)) = 0 := by
      calc c * dotProduct y (fun v ↦ Real.sqrt (G.degree v))
          = dotProduct y (c • fun v ↦ Real.sqrt (G.degree v)) := by
            rw [dotProduct_smul, smul_eq_mul]
        _ = dotProduct y (fun v ↦ c * Real.sqrt (G.degree v)) := rfl
        _ = dotProduct y ⇑(B i₀) := by
            congr 1; funext v; exact (hB_last v).symm
        _ = 0 := horth
    exact (mul_eq_zero.mp hdot).resolve_left hc_ne
  have hy_sqrt : G.sqrtDegMatrix *ᵥ f = y := by
    ext v
    rw [sqrtDegMatrix_mulVec_apply]
    have hs_ne : Real.sqrt (G.degree v) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hG hcard v))).ne'
    exact mul_div_cancel₀ _ hs_ne
  have hnc : ∃ u v : V, G.Adj u v ∧ f u ≠ f v := by
    by_contra hcon
    push Not at hcon
    have hconst := eq_const_of_forall_adj hG hcon
    obtain ⟨v₀⟩ := hG.nonempty
    let α : ℝ := f v₀
    have hy_eq : ∀ v : V, y v = α * Real.sqrt (G.degree v) := fun v ↦ by
      have hfv := hconst v v₀
      have hs_ne : Real.sqrt (G.degree v) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hG hcard v))).ne'
      calc y v = Real.sqrt (G.degree v) * f v := (mul_div_cancel₀ _ hs_ne).symm
        _ = α * Real.sqrt (G.degree v) := by rw [hfv]; ring
    have hsum0 : α * ∑ v : V, (G.degree v : ℝ) = 0 := by
      calc α * ∑ v : V, (G.degree v : ℝ)
          = ∑ v : V, (α * Real.sqrt (G.degree v)) * Real.sqrt (G.degree v) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        _ = dotProduct y (fun v ↦ Real.sqrt (G.degree v)) := by
            simp only [dotProduct, hy_eq]
        _ = 0 := hy_orth
    have hdeg_pos : 0 < ∑ v : V, (G.degree v : ℝ) :=
      Finset.sum_pos (fun v _ ↦ Nat.cast_pos.mpr (degree_pos_of_connected hG hcard v))
        ⟨v₀, Finset.mem_univ v₀⟩
    have hα0 : α = 0 := (mul_eq_zero.mp hsum0).resolve_right hdeg_pos.ne'
    have hB0 : B i₁ = 0 := PiLp.ext fun v ↦ by simp [y, hy_eq v, hα0]
    have hnorm := B.orthonormal.1 i₁
    simp [hB0] at hnorm
  refine ⟨f, hnc, fun v ↦ ?_⟩
  have hlap : G.lapMatrix ℝ *ᵥ f = lam i₁ • (G.sqrtDegMatrix *ᵥ y) := by
    rw [← G.sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy_sqrt, hBeig_mat i₁, Matrix.mulVec_smul]
  have hlap_v := congr_fun hlap v
  rw [Pi.smul_apply, smul_eq_mul, sqrtDegMatrix_mulVec_apply,
    ← congr_fun hy_sqrt v, sqrtDegMatrix_mulVec_apply] at hlap_v
  have hlap_neg : G.rwDriftLaplacian f v = -(G.degree v : ℝ)⁻¹ * (G.lapMatrix ℝ *ᵥ f) v := by
    rw [rwDriftLaplacian_def, lapMatrix_mulVec_apply']
    have hsum : ∑ w ∈ G.neighborFinset v, (f w - f v) =
        -∑ w ∈ G.neighborFinset v, (f v - f w) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, mul_neg, neg_mul]
  have hdeg_pos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (degree_pos_of_connected hG hcard v)
  have hsq : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = G.degree v :=
    Real.mul_self_sqrt hdeg_pos.le
  rw [hlap_neg, hlap_v, hlam1]
  rw [← mul_assoc (Real.sqrt (G.degree v)), hsq]
  field_simp [hdeg_pos.ne']

end ConnectedSpectralBasis

end Papers.arxiv_1907_06733
