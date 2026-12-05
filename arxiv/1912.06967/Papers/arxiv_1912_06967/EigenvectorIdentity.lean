module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malgorzata Stawiska, "A generalized
   eigenvector-eigenvalue identity from the viewpoint of exterior algebra", arXiv:1912.06967,
   https://arxiv.org/abs/1912.06967, DOI: https://doi.org/10.1007/s00006-025-01375-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_06967.AdjugateWedges
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Algebra.Polynomial.Derivative

/-!
# Generalized Eigenvector-Eigenvalue Identity from Exterior Algebra

This module formalizes Theorem 1.2 (`main.tex:146–154`), Theorem 3.2 (`main.tex:409–417`,
Horn–Johnson 1.4.9), Theorem 3.4 (`main.tex:451–459`), Theorem 4.1 (`main.tex:511–517`), and
Section 4.1 ("The case of normal matrices", `main.tex:521–525`) of Malgorzata Stawiska,
*"A generalized eigenvector-eigenvalue identity from the viewpoint of exterior algebra"*
(`arXiv:1912.06967v2`, *Advances in Applied Clifford Algebras* (2025) 35:15), under standard
Lean axioms.

## Main Definitions and Results

1. **Multiplicity bounds via principal submatrices (Theorem 3.2, `main.tex:409–417`)**:
   * `horn_johnson_principal_submatrix_multiplicity`: Horn–Johnson Theorem 1.4.9, proving
     `(a) → (b)` and `(b) → (c)` relating geometric multiplicity $\ge k$, principal submatrices
     of size $m > n - k$, and algebraic multiplicity $\ge k$.
2. **Generalized eigenvector-eigenvalue identity (Theorem 1.2, `main.tex:146–154`; Theorem 3.4,
   `main.tex:451–459`; Theorem 4.1, `main.tex:511–517`)**:
   * `lexCompound_mulVec_pluckerVec_of_mulVec_eq_smul` and
     `lexCompound_sub_smul_one_mulVec_pluckerVec_eq_zero`: action of $C_k(A)$ and
     $C_k(A - \lambda I_n)$ on wedges of eigenvectors.
   * `exists_biorthogonal_left_eigenvector_basis`: existence of a biorthogonal left-eigenvector
     basis when the geometric multiplicity of $\lambda$ equals its algebraic multiplicity.
   * `deriv_div_factorial_paperCharpoly_eq_trace_lexCompoundAdjugate`,
     `trace_smul_vecMulVec_pluckerVec_eq_lexCompoundAdjugate`,
     `eigenvectors_from_eigenvalues_formula`,
     `eigenvectors_from_eigenvalues_of_rootMultiplicity_eq`,
     `eigenvectors_from_eigenvalues_complex`, and
     `eigenvectors_from_eigenvalues_complex_dual`: forward generalized eigenvector-eigenvalue
     formulas.
   * `eigenvectors_from_eigenvalues_iff_of_geom_multiplicity_eq` and
     `eigenvectors_from_eigenvalues_complex_iff`: Theorem 3.4 biconditional `(i) ↔ (ii)` given
     geometric multiplicity $k$ ($1 \le k \le n - 1$).
   * `eigenvectors_from_eigenvalues_basis_iff` and
     `eigenvectors_from_eigenvalues_complex_dual_iff`: Theorem 1.2 biconditional `(i) ↔ (ii)`
     in terms of bases of $\ker(A - \lambda I)$ and biorthogonal dual functionals in
     $\ker(A - \lambda I)^*$.
   * `eigenvectors_from_eigenvalues_iff_of_alg_multiplicity_eq` and
     `eigenvectors_from_eigenvalues_alg_complex_iff`: Theorem 4.1 biconditional `(i) ↔ (ii)`
     given algebraic multiplicity $k$.
3. **Geometric multiplicity criteria via higher adjugates**:
   * `geom_multiplicity_eq_one_iff_adjugate_ne_zero`,
     `geom_multiplicity_eq_n_iff_eq_smul_one`, and
     `geom_multiplicity_eq_iff_rank_lexCompoundAdjugate_eq_one`.
4. **The case of normal matrices (Section 4.1, `main.tex:521–525`)**:
   * `IsNormalMatrix`, `isNormalMatrix_of_unitary_conj_diagonal`,
     `normal_right_eigenvector_iff_conj_left_eigenvector`,
     `normal_eigenvectors_from_eigenvalues_formula`, and
     `normal_vecMulVec_pluckerVec_eq_smul_lexCompoundAdjugate`.
-/

public section

namespace Papers.arxiv_1912_06967

open Module Submodule LinearMap Matrix Polynomial
open scoped Matrix

/-! ## 1. Multiplicity Bounds via Principal Submatrices (Theorem 3.2) -/

/-- **Theorem 3.2 (`main.tex:409–417`, Horn–Johnson Theorem 1.4.9).**
For any square matrix `A : Matrix (Fin n) (Fin n) K` over a field `K`, scalar `μ : K`, and
`k ≤ n`, consider:
(a) `μ` has geometric multiplicity at least `k` (`k ≤ finrank K (ker (A - μ • 1).mulVecLin)`),
(b) every principal `m × m` submatrix `A.submatrix f f` (`f : Fin m ↪ Fin n`) with `n - k < m`
    has `μ` as an eigenvalue (`(A.submatrix f f - μ • 1).det = 0`),
(c) `μ` has algebraic multiplicity at least `k` (`k ≤ (paperCharpoly A).rootMultiplicity μ`).
Then `(a) → (b)` and `(b) → (c)`. -/
theorem horn_johnson_principal_submatrix_multiplicity
    {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    (k ≤ Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) →
      ∀ {m : ℕ} (f : Fin m ↪ Fin n), n - k < m →
        (A.submatrix f f - μ • (1 : Matrix (Fin m) (Fin m) K)).det = 0) ∧
    ((∀ {m : ℕ} (f : Fin m ↪ Fin n), n - k < m →
        (A.submatrix f f - μ • (1 : Matrix (Fin m) (Fin m) K)).det = 0) →
      k ≤ (paperCharpoly A).rootMultiplicity μ) := by
  let B := A - μ • (1 : Matrix (Fin n) (Fin n) K)
  have hsub_shift {m : ℕ} (f : Fin m ↪ Fin n) :
      B.submatrix f f = A.submatrix f f - μ • (1 : Matrix (Fin m) (Fin m) K) := by
    ext i j
    simp [B, Matrix.submatrix_apply, Matrix.one_apply, f.injective.eq_iff]
  refine ⟨fun hgeom m f hm ↦ ?_, fun hprin ↦ ?_⟩
  · change k ≤ Module.finrank K (LinearMap.ker B.mulVecLin) at hgeom
    have hsum := rank_add_nullity_eq B
    obtain ⟨q, hq⟩ : ∃ q, m = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    subst hq
    have hle : B.rank ≤ q := by omega
    rw [← hsub_shift f]
    exact Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp hle f f
  · rw [rootMultiplicity_paperCharpoly_eq_natTrailingDegree_sub]
    by_contra hlt
    push Not at hlt
    set d := (paperCharpoly B).natTrailingDegree
    have hdn : d ≤ n := by omega
    have htr0 : (Matrix.lexCompoundAdjugate d hdn B).trace = 0 := by
      rw [Matrix.trace]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.lexCompoundAdjugate_apply, Matrix.lexComplCompound_apply]
      let s := (Set.powersetCard.lexFinChooseEquiv n d).symm r
      have hcard : s.valᶜ.card = n - d := by
        rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]
      let f : Fin (n - d) ↪ Fin n := (s.valᶜ.orderEmbOfFin hcard).toEmbedding
      have hdet0 :
          (B.submatrix (s.valᶜ.orderEmbOfFin hcard) (s.valᶜ.orderEmbOfFin hcard)).det = 0 := by
        change (B.submatrix f f).det = 0
        rw [hsub_shift f]
        exact hprin f (by omega)
      change _ *
          (B.submatrix (s.valᶜ.orderEmbOfFin hcard) (s.valᶜ.orderEmbOfFin hcard)).det * _ = 0
      rw [hdet0, mul_zero, zero_mul]
    have hcoeff0 : (paperCharpoly B).coeff d = 0 := by
      rw [coeff_paperCharpoly_of_le hdn B, htr0, mul_zero]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (paperCharpoly_ne_zero B) hcoeff0

/-! ## 2. Generalized Eigenvector-Eigenvalue Identity (Theorems 1.2, 3.4, and 4.1) -/

private noncomputable def basisFinOfLinearIndependent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℕ}
    {w : Fin k → V} (hw : LinearIndependent K w)
    (hcard : Fintype.card (Fin k) = Module.finrank K V) :
    Module.Basis (Fin k) K V :=
  if hk : 0 < k then
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    basisOfLinearIndependentOfCardEqFinrank hw hcard
  else
    (Module.finBasis K V).reindex (finCongr (by rw [← hcard, Fintype.card_fin]))

@[simp]
private lemma basisFinOfLinearIndependent_apply {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℕ}
    {w : Fin k → V} (hw : LinearIndependent K w)
    (hcard : Fintype.card (Fin k) = Module.finrank K V) (i : Fin k) :
    basisFinOfLinearIndependent hw hcard i = w i := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.2
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simp [basisFinOfLinearIndependent, hk, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- **Eigenvalue action of the `k`-th compound matrix on a wedge of eigenvectors.**
If `v : Fin k → (Fin n → R)` is a family of eigenvectors of `A` with eigenvalue `μ`
(`A *ᵥ v j = μ • v j`), then `pluckerVec v` is an eigenvector of `C_k(A)` with eigenvalue
`μ ^ k`. -/
theorem lexCompound_mulVec_pluckerVec_of_mulVec_eq_smul
    {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (μ : R) {v : Fin k → (Fin n → R)}
    (hv : ∀ j : Fin k, A *ᵥ v j = μ • v j) :
    Matrix.lexCompound k A *ᵥ pluckerVec v = (μ ^ k) • pluckerVec v := by
  have hfun : (fun j ↦ A *ᵥ v j) = μ • v := funext hv
  rw [lexCompound_mulVec_pluckerVec, hfun, pluckerVec_smul]

/-- **Kernel action of `C_k(A - μ I_n)` on a wedge of right eigenvectors.**
If `1 ≤ k` and `(A - μ • 1) *ᵥ v j = 0` for all `j : Fin k`, then
`C_k(A - μ I_n) *ᵥ pluckerVec v = 0`. -/
theorem lexCompound_sub_smul_one_mulVec_pluckerVec_eq_zero
    {R : Type*} [CommRing R] {n k : ℕ} (hk1 : 1 ≤ k)
    (A : Matrix (Fin n) (Fin n) R) (μ : R) {v : Fin k → (Fin n → R)}
    (hv : ∀ j : Fin k, (A - μ • 1) *ᵥ v j = 0) :
    Matrix.lexCompound k (A - μ • 1) *ᵥ pluckerVec v = 0 := by
  have h0 : ∀ j : Fin k, (A - μ • 1) *ᵥ v j = (0 : R) • v j := fun j ↦ by
    rw [hv j, zero_smul]
  rw [lexCompound_mulVec_pluckerVec_of_mulVec_eq_smul (A - μ • 1) 0 h0,
    zero_pow (Nat.ne_of_gt hk1), zero_smul]

/-- **Existence of a biorthogonal left-eigenvector basis (`main.tex:471`).**
If the geometric multiplicity `k` of an eigenvalue `μ` of `A` equals its algebraic multiplicity
`(paperCharpoly A).rootMultiplicity μ = k`, then `ker(A - μ I_n) ⊓ im(A - μ I_n) = ⊥` and for
every basis `v` of `ker(A - μ I_n)` there exists a basis `w` of `ker(A - μ I_n)ᵀ` biorthogonal
to `v` (`w i ⬝ᵥ v j = δ_{ij}`). -/
theorem exists_biorthogonal_left_eigenvector_basis
    {K : Type*} [Field K] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (halg : (paperCharpoly A).rootMultiplicity μ = k)
    (v : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1).mulVecLin)) :
    LinearMap.ker (A - μ • 1).mulVecLin ⊓ LinearMap.range (A - μ • 1).mulVecLin = ⊥ ∧
      ∃ w : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1)ᵀ.mulVecLin),
        ∀ i j : Fin k, (w i : Fin n → K) ⬝ᵥ (v j : Fin n → K) = if i = j then 1 else 0 := by
  let B := A - μ • (1 : Matrix (Fin n) (Fin n) K)
  have hfin_right : Module.finrank K (LinearMap.ker B.mulVecLin) = k := by
    rw [Module.finrank_eq_card_basis v, Fintype.card_fin]
  have hsum := rank_add_nullity_eq B
  have hk : k ≤ n := by omega
  have hB_rank : B.rank = n - k := by omega
  have hfin_left : Module.finrank K (LinearMap.ker Bᵀ.mulVecLin) = k := by
    have h := rank_add_nullity_eq Bᵀ
    rw [Matrix.rank_transpose] at h
    omega
  let w₀ : Module.Basis (Fin k) K (LinearMap.ker Bᵀ.mulVecLin) :=
    (Module.finBasis K (LinearMap.ker Bᵀ.mulVecLin)).reindex (finCongr hfin_left)
  obtain ⟨c, _, hadj⟩ :=
    exists_lexCompoundAdjugate_eq_vecMulVec_pluckerVec hk B hB_rank v w₀
  have htr_ne : (Matrix.lexCompoundAdjugate k hk B).trace ≠ 0 :=
    trace_lexCompoundAdjugate_ne_zero_of_rootMultiplicity_eq hk A μ halg
  have htr_eq :
      (Matrix.lexCompoundAdjugate k hk B).trace =
        c * (Matrix.of fun i j : Fin k ↦ (w₀ i : Fin n → K) ⬝ᵥ (v j : Fin n → K)).det := by
    rw [hadj, Matrix.trace_smul, trace_vecMulVec, dotProduct_pluckerVec, smul_eq_mul]
  have hgram_det :
      (Matrix.of fun i j : Fin k ↦ (w₀ i : Fin n → K) ⬝ᵥ (v j : Fin n → K)).det ≠ 0 :=
    right_ne_zero_of_mul (htr_eq ▸ htr_ne)
  have hinf_orth :
      LinearMap.ker B.mulVecLin ⊓ dotOrthogonal (LinearMap.ker Bᵀ.mulVecLin) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx_ker, hx_orth⟩
    let G : Matrix (Fin k) (Fin k) K :=
      Matrix.of fun i j : Fin k ↦ (w₀ i : Fin n → K) ⬝ᵥ (v j : Fin n → K)
    let coeff_x : Fin k → K := v.equivFun ⟨x, hx_ker⟩
    have hGx : G *ᵥ coeff_x = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have h0 : (w₀ i : Fin n → K) ⬝ᵥ x = 0 := by
        rw [dotProduct_comm]
        exact mem_dotOrthogonal_iff.mp hx_orth (w₀ i : Fin n → K) (w₀ i).2
      have hrepr_sub : ∑ j : Fin k, coeff_x j • v j = ⟨x, hx_ker⟩ := by
        rw [← v.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
      have hrepr : x = ∑ j : Fin k, coeff_x j • (v j : Fin n → K) := by
        have h := congrArg (LinearMap.ker B.mulVecLin).subtype hrepr_sub
        rw [map_sum] at h
        exact h.symm
      rw [hrepr, dotProduct_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [G]
      rw [Matrix.of_apply, dotProduct_smul, smul_eq_mul, mul_comm]
    have hG_unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr hgram_det.isUnit
    have hcoeff0 : v.equivFun ⟨x, hx_ker⟩ = 0 :=
      (Matrix.mulVec_injective_of_isUnit hG_unit) (hGx.trans (Matrix.mulVec_zero G).symm)
    have hx_sub0 : (⟨x, hx_ker⟩ : LinearMap.ker B.mulVecLin) = 0 :=
      v.equivFun.injective (hcoeff0.trans (map_zero v.equivFun).symm)
    exact congrArg Subtype.val hx_sub0
  have hinf_range : LinearMap.ker B.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx_ker, y, rfl⟩
    have hx_orth : B.mulVecLin y ∈ dotOrthogonal (LinearMap.ker Bᵀ.mulVecLin) := by
      rw [mem_dotOrthogonal_iff]
      intro z hz
      have hz0 : Bᵀ *ᵥ z = 0 := hz
      rw [dotProduct_comm, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hz0, zero_dotProduct]
    exact (Submodule.eq_bot_iff _).mp hinf_orth (B.mulVecLin y) ⟨hx_ker, hx_orth⟩
  exact ⟨hinf_range, exists_dotProduct_dual_basis hfin_right hfin_left hinf_orth v⟩

/-- **Trace-form generalized eigenvector-eigenvalue identity over any field `K` (`main.tex:472`).**
If `v : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1).mulVecLin)` is a basis of right
eigenvectors of `A` for `μ` (`k ≤ n`) and `w : Fin k → (Fin n → K)` satisfies
`(A - μ • 1)ᵀ *ᵥ w i = 0` and `w i ⬝ᵥ v j = δ_{ij}`, then
`tr(adj_k(A - μ I_n)) • c_k(v) c_k(w)ᵀ = adj_k(A - μ I_n)`. -/
theorem trace_smul_vecMulVec_pluckerVec_eq_lexCompoundAdjugate
    {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (v : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1).mulVecLin))
    {w : Fin k → (Fin n → K)}
    (hw_ker : ∀ i : Fin k, (A - μ • 1)ᵀ *ᵥ w i = 0)
    (hbio : ∀ i j : Fin k, w i ⬝ᵥ (v j : Fin n → K) = if i = j then 1 else 0) :
    (Matrix.lexCompoundAdjugate k hk (A - μ • 1)).trace •
        Matrix.vecMulVec (pluckerVec fun j ↦ (v j : Fin n → K)) (pluckerVec w) =
      Matrix.lexCompoundAdjugate k hk (A - μ • 1) := by
  let B := A - μ • (1 : Matrix (Fin n) (Fin n) K)
  have hfin_right : Module.finrank K (LinearMap.ker B.mulVecLin) = k := by
    rw [Module.finrank_eq_card_basis v, Fintype.card_fin]
  have hsum := rank_add_nullity_eq B
  have hB_rank : B.rank = n - k := by omega
  have hfin_left :
      Fintype.card (Fin k) = Module.finrank K (LinearMap.ker Bᵀ.mulVecLin) := by
    have h := rank_add_nullity_eq Bᵀ
    rw [Matrix.rank_transpose] at h
    rw [Fintype.card_fin]
    omega
  let w_sub : Fin k → LinearMap.ker Bᵀ.mulVecLin := fun i ↦ ⟨w i, hw_ker i⟩
  have hw_li : LinearIndependent K w_sub := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg_val : ∑ l : Fin k, g l • w l = 0 := by
      have h := congrArg (LinearMap.ker Bᵀ.mulVecLin).subtype hg
      rw [map_sum, map_zero] at h
      exact h
    have hdot := congrArg (fun u : Fin n → K ↦ u ⬝ᵥ (v i : Fin n → K)) hg_val
    rw [sum_dotProduct, zero_dotProduct] at hdot
    simp only [smul_dotProduct, smul_eq_mul, hbio] at hdot
    simpa [Finset.sum_ite_eq'] using hdot
  let b_w : Module.Basis (Fin k) K (LinearMap.ker Bᵀ.mulVecLin) :=
    basisFinOfLinearIndependent hw_li hfin_left
  have hb_w_coe : (fun i ↦ (b_w i : Fin n → K)) = w := by
    ext i l
    simp [b_w, w_sub]
  obtain ⟨c, _, hadj⟩ :=
    exists_lexCompoundAdjugate_eq_vecMulVec_pluckerVec hk B hB_rank v b_w
  rw [hb_w_coe] at hadj
  have htr : (Matrix.lexCompoundAdjugate k hk B).trace = c := by
    rw [hadj, Matrix.trace_smul, trace_vecMulVec_pluckerVec_of_biorthogonal hbio,
      smul_eq_mul, mul_one]
  rw [htr, ← hadj]

/-- Over a characteristic-zero field `K`, the scalar factor `(-1)^k P_A^{(k)}(μ) / k!`
equals `tr(adj_k(A - μ I_n))` (Proposition 3.1, `main.tex:392, 472`). -/
theorem deriv_div_factorial_paperCharpoly_eq_trace_lexCompoundAdjugate
    {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    (-1 : K) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
        (k.factorial : K) =
      (Matrix.lexCompoundAdjugate k hk (A - μ • 1)).trace := by
  have hfac_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsign : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [eval_iterate_derivative_paperCharpoly A μ hk]
  calc (-1 : K) ^ k *
          ((-1 : K) ^ k * (k.factorial : K) *
            (Matrix.lexCompoundAdjugate k hk (A - μ • 1)).trace) /
          (k.factorial : K)
      = ((-1 : K) ^ k * (-1 : K) ^ k) *
          (Matrix.lexCompoundAdjugate k hk (A - μ • 1)).trace *
          (k.factorial : K) / (k.factorial : K) := by ring
    _ = (Matrix.lexCompoundAdjugate k hk (A - μ • 1)).trace := by
        rw [hsign, one_mul, mul_div_cancel_right₀ _ hfac_ne]

/-- **Generalized eigenvector-eigenvalue identity over a characteristic-zero field
(Theorem 3.4 forward formula, `main.tex:451–472`).**
Let `A : Matrix (Fin n) (Fin n) K` over a characteristic-zero field `K`, `μ : K`, and `k ≤ n`.
Let `v : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1).mulVecLin)` be a basis of right
eigenvectors for `ker(A - μ I_n)`, and let `w : Fin k → (Fin n → K)` satisfy
`(A - μ • 1)ᵀ *ᵥ w i = 0` and `w i ⬝ᵥ v j = δ_{ij}`. Then
`((-1)^k P_A^{(k)}(μ) / k!) • c_k(v) c_k(w)ᵀ = adj_k(A - μ I_n)`. -/
theorem eigenvectors_from_eigenvalues_formula
    {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (v : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1).mulVecLin))
    {w : Fin k → (Fin n → K)}
    (hw_ker : ∀ i : Fin k, (A - μ • 1)ᵀ *ᵥ w i = 0)
    (hbio : ∀ i j : Fin k, w i ⬝ᵥ (v j : Fin n → K) = if i = j then 1 else 0) :
    ((-1 : K) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
        (k.factorial : K)) •
        Matrix.vecMulVec (pluckerVec fun j ↦ (v j : Fin n → K)) (pluckerVec w) =
      Matrix.lexCompoundAdjugate k hk (A - μ • 1) := by
  rw [deriv_div_factorial_paperCharpoly_eq_trace_lexCompoundAdjugate hk A μ]
  exact trace_smul_vecMulVec_pluckerVec_eq_lexCompoundAdjugate hk A μ v hw_ker hbio

/-- **Forward semisimple eigenvalue package of Theorems 1.2 and 3.4 (`main.tex:146–154,
451–472`).**
When the geometric multiplicity `k` (`k ≤ n`) of an eigenvalue `μ` of `A` equals its algebraic
multiplicity `(paperCharpoly A).rootMultiplicity μ = k`, for any basis `v` of `ker(A - μ I_n)`
there exists a biorthogonal basis `w` of `ker(A - μ I_n)ᵀ` (`w_i ⬝ᵥ v_j = δ_{ij}`) such that
the scalar factor `(-1)^k P_A^{(k)}(μ) / k!` is nonzero and
`((-1)^k P_A^{(k)}(μ) / k!) • c_k(v) c_k(w)ᵀ = adj_k(A - μ I_n)`. -/
theorem eigenvectors_from_eigenvalues_of_rootMultiplicity_eq
    {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (halg : (paperCharpoly A).rootMultiplicity μ = k)
    (v : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1).mulVecLin)) :
    (-1 : K) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
        (k.factorial : K) ≠ 0 ∧
      ∃ w : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1)ᵀ.mulVecLin),
        (∀ i j : Fin k, (w i : Fin n → K) ⬝ᵥ (v j : Fin n → K) = if i = j then 1 else 0) ∧
        ((-1 : K) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
            (k.factorial : K)) •
            Matrix.vecMulVec (pluckerVec fun j ↦ (v j : Fin n → K))
              (pluckerVec fun i ↦ (w i : Fin n → K)) =
          Matrix.lexCompoundAdjugate k hk (A - μ • 1) := by
  have hne :
      (-1 : K) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
          (k.factorial : K) ≠ 0 := by
    rw [deriv_div_factorial_paperCharpoly_eq_trace_lexCompoundAdjugate hk A μ]
    exact trace_lexCompoundAdjugate_ne_zero_of_rootMultiplicity_eq hk A μ halg
  obtain ⟨_, w, hbio⟩ := exists_biorthogonal_left_eigenvector_basis A μ halg v
  refine ⟨hne, w, hbio, ?_⟩
  exact eigenvectors_from_eigenvalues_formula hk A μ v (fun i ↦ (w i).2) hbio

/-- **Forward formula of Theorem 1.2 and Theorem 3.4 over `ℂ` (`main.tex:146–154, 451–459`).**
Let `A : Matrix (Fin n) (Fin n) ℂ` and `μ : ℂ`, with `k ≤ n`. For any basis `v` of
`ker(A - μ I_n)` and any `w₁, ..., w_k ∈ ker(A - μ I_n)ᵀ` satisfying `w_i ⬝ᵥ v_j = δ_{ij}`,
`((-1)^k P_A^{(k)}(μ) / k!) • c_k(v) c_k(w)ᵀ = adj_k(A - μ I_n)`. -/
theorem eigenvectors_from_eigenvalues_complex
    {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (v : Module.Basis (Fin k) ℂ (LinearMap.ker (A - μ • 1).mulVecLin))
    {w : Fin k → (Fin n → ℂ)}
    (hw_ker : ∀ i : Fin k, (A - μ • 1)ᵀ *ᵥ w i = 0)
    (hbio : ∀ i j : Fin k, w i ⬝ᵥ (v j : Fin n → ℂ) = if i = j then 1 else 0) :
    ((-1 : ℂ) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
        (k.factorial : ℂ)) •
        Matrix.vecMulVec (pluckerVec fun j ↦ (v j : Fin n → ℂ)) (pluckerVec w) =
      Matrix.lexCompoundAdjugate k hk (A - μ • 1) :=
  eigenvectors_from_eigenvalues_formula hk A μ v hw_ker hbio

/-- **Dual-space forward formulation of Theorem 1.2 (`main.tex:146–154`).**
For linear functionals `w : Fin k → Module.Dual ℂ (Fin n → ℂ)` lying in the kernel of the dual
linear map `(A - μ • 1).mulVecLin.dualMap` and biorthogonal to a basis `v` of
`ker(A - μ I_n)` (`w i (v j) = δ_{ij}`), the coordinate Plücker vectors satisfy
`((-1)^k P_A^{(k)}(μ) / k!) • c_k(v) c_k(w)ᵀ = adj_k(A - μ I_n)`. -/
theorem eigenvectors_from_eigenvalues_complex_dual
    {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (v : Module.Basis (Fin k) ℂ (LinearMap.ker (A - μ • 1).mulVecLin))
    {w : Fin k → Module.Dual ℂ (Fin n → ℂ)}
    (hw_ker : ∀ i : Fin k, w i ∈ LinearMap.ker (A - μ • 1).mulVecLin.dualMap)
    (hbio : ∀ i j : Fin k, w i (v j : Fin n → ℂ) = if i = j then 1 else 0) :
    ((-1 : ℂ) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
        (k.factorial : ℂ)) •
        Matrix.vecMulVec (pluckerVec fun j ↦ (v j : Fin n → ℂ))
          (pluckerVec fun i l ↦ w i (Pi.single l 1)) =
      Matrix.lexCompoundAdjugate k hk (A - μ • 1) := by
  let w_coord : Fin k → (Fin n → ℂ) := fun i l ↦ w i (Pi.single l 1)
  have hw_coord_ker : ∀ i : Fin k, (A - μ • 1)ᵀ *ᵥ w_coord i = 0 := by
    intro i
    ext l
    have h0 : w i ((A - μ • 1).mulVecLin (Pi.single l 1)) = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp (hw_ker i)) (Pi.single l 1)
    have hcol : (A - μ • 1) *ᵥ (Pi.single l (1 : ℂ) : Fin n → ℂ) =
        fun r ↦ (A - μ • 1) r l := by
      ext r
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hrepr : (A - μ • 1) *ᵥ (Pi.single l (1 : ℂ) : Fin n → ℂ) =
        ∑ r : Fin n, (A - μ • 1) r l • Pi.single r (1 : ℂ) := by
      rw [hcol]
      ext s
      simp [Finset.sum_apply, Pi.single_apply]
    rw [Matrix.mulVecLin_apply, hrepr, map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    simpa [w_coord, Matrix.mulVec, dotProduct, mul_comm] using h0
  have hbio_coord : ∀ i j : Fin k,
      w_coord i ⬝ᵥ (v j : Fin n → ℂ) = if i = j then 1 else 0 := by
    intro i j
    have hv_repr : (v j : Fin n → ℂ) =
        ∑ l : Fin n, (v j : Fin n → ℂ) l • Pi.single l (1 : ℂ) := by
      ext s
      simp [Finset.sum_apply, Pi.single_apply]
    have hwi := congrArg (w i) hv_repr
    rw [map_sum] at hwi
    simp only [map_smul, smul_eq_mul] at hwi
    rw [← hbio i j, hwi]
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  exact eigenvectors_from_eigenvalues_complex hk A μ v hw_coord_ker hbio_coord

private lemma rootMultiplicity_eq_of_geom_and_smul_eq_lexCompoundAdjugate
    {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) K} {μ : K}
    (hgeom : Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) = k)
    {M : Matrix (Fin (n.choose k)) (Fin (n.choose k)) K}
    (heq : ((-1 : K) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
        (k.factorial : K)) • M = Matrix.lexCompoundAdjugate k hkn (A - μ • 1)) :
    (paperCharpoly A).rootMultiplicity μ = k := by
  have hle_alg : k ≤ (paperCharpoly A).rootMultiplicity μ :=
    hgeom ▸ geom_multiplicity_le_rootMultiplicity A μ
  have hrank : (A - μ • (1 : Matrix (Fin n) (Fin n) K)).rank = n - k := by
    have hsum := rank_add_nullity_eq (A - μ • (1 : Matrix (Fin n) (Fin n) K))
    omega
  have hadj_ne : Matrix.lexCompoundAdjugate k hkn (A - μ • 1) ≠ 0 := by
    intro h0
    have hr := rank_lexCompoundAdjugate_self_eq_one hkn hrank
    rw [h0, Matrix.rank_zero] at hr
    omega
  have htr_ne : (Matrix.lexCompoundAdjugate k hkn (A - μ • 1)).trace ≠ 0 := by
    intro htr0
    rw [deriv_div_factorial_paperCharpoly_eq_trace_lexCompoundAdjugate hkn A μ,
      htr0, zero_smul] at heq
    exact hadj_ne heq.symm
  have hcoeff_ne : (paperCharpoly (A - μ • 1)).coeff k ≠ 0 := by
    rw [coeff_paperCharpoly_of_le hkn (A - μ • 1)]
    exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) htr_ne
  have halg_le : (paperCharpoly A).rootMultiplicity μ ≤ k := by
    rw [rootMultiplicity_paperCharpoly_eq_natTrailingDegree_sub]
    exact Polynomial.natTrailingDegree_le_of_ne_zero hcoeff_ne
  omega

/-- **Theorem 3.4 (`main.tex:451–459`, generalized eigenvector-eigenvalue identity TFAE over
any characteristic-zero field `K`).**
Assume that the geometric multiplicity of `μ` as an eigenvalue of `A : Matrix (Fin n) (Fin n) K`
equals `k` with `1 ≤ k ≤ n - 1` (`hkn : k ≤ n`). Then the following are equivalent:
(i) The algebraic multiplicity of `μ` equals `k`.
(ii) There exist `k`-vectors `v ∈ exteriorPowerCoordsSubmodule k (ker (A - μ • 1).mulVecLin)`
and `w ∈ exteriorPowerCoordsSubmodule k (ker (A - μ • 1)ᵀ.mulVecLin)` such that
`((-1)^k P_A^{(k)}(μ) / k!) • v wᵀ = adj_k(A - μ I_n)`. -/
theorem eigenvectors_from_eigenvalues_iff_of_geom_multiplicity_eq
    {K : Type*} [Field K] [CharZero K] {n k : ℕ} (_hk1 : 1 ≤ k) (_hk : k ≤ n - 1) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (hgeom : Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) = k) :
    (paperCharpoly A).rootMultiplicity μ = k ↔
      ∃ v ∈ exteriorPowerCoordsSubmodule k (LinearMap.ker (A - μ • 1).mulVecLin),
        ∃ w ∈ exteriorPowerCoordsSubmodule k (LinearMap.ker (A - μ • 1)ᵀ.mulVecLin),
          ((-1 : K) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
              (k.factorial : K)) • Matrix.vecMulVec v w =
            Matrix.lexCompoundAdjugate k hkn (A - μ • 1) := by
  refine ⟨fun halg ↦ ?_, fun ⟨_, _, _, _, heq⟩ ↦
    rootMultiplicity_eq_of_geom_and_smul_eq_lexCompoundAdjugate hkn hgeom heq⟩
  let v₀ : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1).mulVecLin) :=
    (Module.finBasis K (LinearMap.ker (A - μ • 1).mulVecLin)).reindex (finCongr hgeom)
  obtain ⟨_, w₀, _, heq⟩ :=
    eigenvectors_from_eigenvalues_of_rootMultiplicity_eq hkn A μ halg v₀
  exact ⟨pluckerVec fun j ↦ (v₀ j : Fin n → K),
    pluckerVec_mem_exteriorPowerCoordsSubmodule v₀,
    pluckerVec fun i ↦ (w₀ i : Fin n → K),
    pluckerVec_mem_exteriorPowerCoordsSubmodule w₀,
    heq⟩

/-- **Theorem 3.4 over `ℂ` (`main.tex:451–459`).** -/
theorem eigenvectors_from_eigenvalues_complex_iff
    {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n - 1) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (hgeom : Module.finrank ℂ (LinearMap.ker (A - μ • 1).mulVecLin) = k) :
    (paperCharpoly A).rootMultiplicity μ = k ↔
      ∃ v ∈ exteriorPowerCoordsSubmodule k (LinearMap.ker (A - μ • 1).mulVecLin),
        ∃ w ∈ exteriorPowerCoordsSubmodule k (LinearMap.ker (A - μ • 1)ᵀ.mulVecLin),
          ((-1 : ℂ) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
              (k.factorial : ℂ)) • Matrix.vecMulVec v w =
            Matrix.lexCompoundAdjugate k hkn (A - μ • 1) :=
  eigenvectors_from_eigenvalues_iff_of_geom_multiplicity_eq hk1 hk hkn A μ hgeom

/-- **Theorem 1.2, coordinate biorthogonal-basis form over any characteristic-zero field `K`
(`main.tex:146–154`).**
Assume that the geometric multiplicity of `μ` as an eigenvalue of `A : Matrix (Fin n) (Fin n) K`
equals `k` with `1 ≤ k ≤ n - 1` (`hkn : k ≤ n`). Then the following are equivalent:
(i) The algebraic multiplicity of `μ` equals `k`.
(ii) For every basis `v` of `ker(A - μ I_n)`, there exist `w : Fin k → (Fin n → K)` in
`ker(A - μ I_n)ᵀ` with `w i ⬝ᵥ v j = δ_{ij}` and
`((-1)^k P_A^{(k)}(μ) / k!) • c_k(v) c_k(w)ᵀ = adj_k(A - μ I_n)`. -/
theorem eigenvectors_from_eigenvalues_basis_iff
    {K : Type*} [Field K] [CharZero K] {n k : ℕ} (_hk1 : 1 ≤ k) (_hk : k ≤ n - 1) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (hgeom : Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) = k) :
    (paperCharpoly A).rootMultiplicity μ = k ↔
      ∀ v : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1).mulVecLin),
        ∃ w : Fin k → (Fin n → K),
          (∀ i : Fin k, (A - μ • 1)ᵀ *ᵥ w i = 0) ∧
          (∀ i j : Fin k, w i ⬝ᵥ (v j : Fin n → K) = if i = j then 1 else 0) ∧
          ((-1 : K) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
              (k.factorial : K)) •
              Matrix.vecMulVec (pluckerVec fun j ↦ (v j : Fin n → K)) (pluckerVec w) =
            Matrix.lexCompoundAdjugate k hkn (A - μ • 1) := by
  refine ⟨fun halg v ↦ ?_, fun hforall ↦ ?_⟩
  · obtain ⟨_, w, hbio, heq⟩ :=
      eigenvectors_from_eigenvalues_of_rootMultiplicity_eq hkn A μ halg v
    exact ⟨fun i ↦ (w i : Fin n → K), fun i ↦ (w i).2, hbio, heq⟩
  · let v₀ : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1).mulVecLin) :=
      (Module.finBasis K (LinearMap.ker (A - μ • 1).mulVecLin)).reindex (finCongr hgeom)
    obtain ⟨_, _, _, heq⟩ := hforall v₀
    exact rootMultiplicity_eq_of_geom_and_smul_eq_lexCompoundAdjugate hkn hgeom heq

/-- **Theorem 1.2 (`main.tex:146–154`, generalized eigenvector-eigenvalue identity over `ℂ`
in dual-functional form).**
Let `A : Matrix (Fin n) (Fin n) ℂ` and `μ : ℂ`, and assume that the geometric multiplicity of `μ`
equals `k` with `1 ≤ k ≤ n - 1` (`hkn : k ≤ n`). Then the following are equivalent:
(i) The algebraic multiplicity of `μ` equals `k`.
(ii) For every basis `v` of `ker(A - μ I_n)`, there exist `w₁, ..., w_k ∈ ker(A - μ I_n)*`
such that `w_i(v_j) = δ_{ij}` and
`((-1)^k P_A^{(k)}(μ) / k!) • c_k(v) c_k(w)ᵀ = adj_k(A - μ I_n)`. -/
theorem eigenvectors_from_eigenvalues_complex_dual_iff
    {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n - 1) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (hgeom : Module.finrank ℂ (LinearMap.ker (A - μ • 1).mulVecLin) = k) :
    (paperCharpoly A).rootMultiplicity μ = k ↔
      ∀ v : Module.Basis (Fin k) ℂ (LinearMap.ker (A - μ • 1).mulVecLin),
        ∃ w : Fin k → Module.Dual ℂ (Fin n → ℂ),
          (∀ i : Fin k, w i ∈ LinearMap.ker (A - μ • 1).mulVecLin.dualMap) ∧
          (∀ i j : Fin k, w i (v j : Fin n → ℂ) = if i = j then 1 else 0) ∧
          ((-1 : ℂ) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
              (k.factorial : ℂ)) •
              Matrix.vecMulVec (pluckerVec fun j ↦ (v j : Fin n → ℂ))
                (pluckerVec fun i l ↦ w i (Pi.single l 1)) =
            Matrix.lexCompoundAdjugate k hkn (A - μ • 1) := by
  refine ⟨fun halg v ↦ ?_, fun hforall ↦ ?_⟩
  · obtain ⟨w_coord, hw_ker, hbio, heq⟩ :=
      (eigenvectors_from_eigenvalues_basis_iff hk1 hk hkn A μ hgeom).mp halg v
    let w_dual : Fin k → Module.Dual ℂ (Fin n → ℂ) := fun i ↦
      { toFun := fun x ↦ w_coord i ⬝ᵥ x
        map_add' := fun x y ↦ dotProduct_add (w_coord i) x y
        map_smul' := fun c x ↦ by simp [dotProduct_smul] }
    have hw_dual_ker : ∀ i : Fin k, w_dual i ∈ LinearMap.ker (A - μ • 1).mulVecLin.dualMap := by
      intro i
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro x
      change w_coord i ⬝ᵥ ((A - μ • 1) *ᵥ x) = 0
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw_ker i, zero_dotProduct]
    have hw_dual_coord : (fun i l ↦ w_dual i (Pi.single l 1)) = w_coord := by
      ext i l
      change w_coord i ⬝ᵥ Pi.single l (1 : ℂ) = w_coord i l
      simp [dotProduct, Pi.single_apply]
    refine ⟨w_dual, hw_dual_ker, fun i j ↦ hbio i j, ?_⟩
    rw [hw_dual_coord]
    exact heq
  · let v₀ : Module.Basis (Fin k) ℂ (LinearMap.ker (A - μ • 1).mulVecLin) :=
      (Module.finBasis ℂ (LinearMap.ker (A - μ • 1).mulVecLin)).reindex (finCongr hgeom)
    obtain ⟨_, _, _, heq⟩ := hforall v₀
    exact rootMultiplicity_eq_of_geom_and_smul_eq_lexCompoundAdjugate hkn hgeom heq

/-- **Theorem 4.1 (`main.tex:511–517`, algebraic-multiplicity formulation over any
characteristic-zero field `K`).**
Assume that `μ` is an eigenvalue of `A : Matrix (Fin n) (Fin n) K` with algebraic multiplicity
`k` (`hkn : k ≤ n`). Then the following are equivalent:
(i) The geometric multiplicity of `μ` equals `k`.
(ii) There exist `k`-vectors `v ∈ exteriorPowerCoordsSubmodule k (ker (A - μ • 1).mulVecLin)`
and `w ∈ exteriorPowerCoordsSubmodule k (ker (A - μ • 1)ᵀ.mulVecLin)` such that
`((-1)^k P_A^{(k)}(μ) / k!) • v wᵀ = adj_k(A - μ I_n)`. -/
theorem eigenvectors_from_eigenvalues_iff_of_alg_multiplicity_eq
    {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (halg : (paperCharpoly A).rootMultiplicity μ = k) :
    Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) = k ↔
      ∃ v ∈ exteriorPowerCoordsSubmodule k (LinearMap.ker (A - μ • 1).mulVecLin),
        ∃ w ∈ exteriorPowerCoordsSubmodule k (LinearMap.ker (A - μ • 1)ᵀ.mulVecLin),
          ((-1 : K) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
              (k.factorial : K)) • Matrix.vecMulVec v w =
            Matrix.lexCompoundAdjugate k hkn (A - μ • 1) := by
  refine ⟨fun hgeom ↦ ?_, fun ⟨v, hv, w, _, heq⟩ ↦ ?_⟩
  · let v₀ : Module.Basis (Fin k) K (LinearMap.ker (A - μ • 1).mulVecLin) :=
      (Module.finBasis K (LinearMap.ker (A - μ • 1).mulVecLin)).reindex (finCongr hgeom)
    obtain ⟨_, w₀, _, heq⟩ :=
      eigenvectors_from_eigenvalues_of_rootMultiplicity_eq hkn A μ halg v₀
    exact ⟨pluckerVec fun j ↦ (v₀ j : Fin n → K),
      pluckerVec_mem_exteriorPowerCoordsSubmodule v₀,
      pluckerVec fun i ↦ (w₀ i : Fin n → K),
      pluckerVec_mem_exteriorPowerCoordsSubmodule w₀,
      heq⟩
  · have hle : Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) ≤ k :=
      halg ▸ geom_multiplicity_le_rootMultiplicity A μ
    have hadj_ne : Matrix.lexCompoundAdjugate k hkn (A - μ • 1) ≠ 0 := by
      intro h0
      have htr := trace_lexCompoundAdjugate_ne_zero_of_rootMultiplicity_eq hkn A μ halg
      rw [h0, Matrix.trace_zero] at htr
      exact htr rfl
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hvm : Matrix.vecMulVec v w = 0 := by
        rw [hv0]
        ext i j
        simp [Matrix.vecMulVec_apply]
      rw [hvm, smul_zero] at heq
      exact hadj_ne heq.symm
    have hpos : 0 < Module.finrank K
        (exteriorPowerCoordsSubmodule k (LinearMap.ker (A - μ • 1).mulVecLin)) := by
      have hsub_ne : exteriorPowerCoordsSubmodule k (LinearMap.ker (A - μ • 1).mulVecLin) ≠ ⊥ := by
        intro hbot
        rw [hbot, Submodule.mem_bot] at hv
        exact hv_ne hv
      exact Nat.pos_of_ne_zero fun h0 ↦ hsub_ne (Submodule.finrank_eq_zero.mp h0)
    rw [finrank_exteriorPowerCoordsSubmodule] at hpos
    have hge : k ≤ Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) := by
      by_contra hlt
      push Not at hlt
      rw [Nat.choose_eq_zero_of_lt hlt] at hpos
      exact Nat.lt_irrefl 0 hpos
    omega

/-- **Theorem 4.1 over `ℂ` (`main.tex:511–517`).** -/
theorem eigenvectors_from_eigenvalues_alg_complex_iff
    {n k : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (halg : (paperCharpoly A).rootMultiplicity μ = k) :
    Module.finrank ℂ (LinearMap.ker (A - μ • 1).mulVecLin) = k ↔
      ∃ v ∈ exteriorPowerCoordsSubmodule k (LinearMap.ker (A - μ • 1).mulVecLin),
        ∃ w ∈ exteriorPowerCoordsSubmodule k (LinearMap.ker (A - μ • 1)ᵀ.mulVecLin),
          ((-1 : ℂ) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
              (k.factorial : ℂ)) • Matrix.vecMulVec v w =
            Matrix.lexCompoundAdjugate k hkn (A - μ • 1) :=
  eigenvectors_from_eigenvalues_iff_of_alg_multiplicity_eq hkn A μ halg

/-! ## 3. Geometric Multiplicity Criteria via Higher Adjugates -/

/-- For an eigenvalue `μ : K` of `A : Matrix (Fin n) (Fin n) K` (`det(A - μ I_n) = 0`), `μ` is
geometrically simple (`finrank K (ker(A - μ I_n)) = 1`) if and only if
`adj(A - μ I_n) ≠ 0`. -/
theorem geom_multiplicity_eq_one_iff_adjugate_ne_zero
    {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (hμ : (A - μ • (1 : Matrix (Fin n) (Fin n) K)).det = 0) :
    Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) = 1 ↔
      (A - μ • 1).adjugate ≠ 0 := by
  have hsum := rank_add_nullity_eq (A - μ • 1)
  have hrank :
      Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) = 1 ↔
        (A - μ • 1).rank + 1 = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  rw [hrank, Matrix.rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hμ, h⟩⟩

/-- **Remark after Theorem 3.4 (`main.tex:480`).**
The geometric multiplicity of `μ` as an eigenvalue of `A : Matrix (Fin n) (Fin n) K` is `n`
if and only if `A = μ • 1`. -/
theorem geom_multiplicity_eq_n_iff_eq_smul_one
    {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) = n ↔
      A = μ • 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htop : LinearMap.ker (A - μ • 1).mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun])
    have hzero : A - μ • (1 : Matrix (Fin n) (Fin n) K) = 0 := by
      ext i j
      have hj : (Pi.single j (1 : K) : Fin n → K) ∈ LinearMap.ker (A - μ • 1).mulVecLin := by
        rw [htop]
        exact Submodule.mem_top
      have hcol := congrFun (LinearMap.mem_ker.mp hj) i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hcol
      simpa [Pi.single_apply] using hcol
    exact sub_eq_zero.mp hzero
  · rw [h, sub_self, Matrix.mulVecLin_zero, LinearMap.ker_zero,
      finrank_top, Module.finrank_fin_fun]

/-- **Rank-one adjugate characterization of geometric multiplicity (from Lemma 2.5(3),
`main.tex:311`).**
For `1 ≤ k ≤ n - 1` (`hkn : k ≤ n`), the geometric multiplicity of `μ` is `k` if and only if
`rank(adj_k(A - μ I_n)) = 1`. -/
theorem geom_multiplicity_eq_iff_rank_lexCompoundAdjugate_eq_one
    {K : Type*} [Field K] {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n - 1) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    Module.finrank K (LinearMap.ker (A - μ • 1).mulVecLin) = k ↔
      (Matrix.lexCompoundAdjugate k hkn (A - μ • 1)).rank = 1 := by
  have hlt : k < n := by omega
  have hsum := rank_add_nullity_eq (A - μ • 1)
  rw [rank_lexCompoundAdjugate_eq_one_iff hlt (A - μ • 1)]
  omega

/-! ## 4. The Case of Normal Matrices (Section 4.1) -/

/-- A square matrix `A` is normal if `Aᴴ * A = A * Aᴴ` (`main.tex:523`). -/
def IsNormalMatrix {R n : Type*} [Mul R] [AddCommMonoid R] [Star R] [Fintype n]
    (A : Matrix n n R) : Prop :=
  Aᴴ * A = A * Aᴴ

/-- Definitional formula for `IsNormalMatrix`. -/
theorem isNormalMatrix_def {R n : Type*} [Mul R] [AddCommMonoid R] [Star R] [Fintype n]
    (A : Matrix n n R) :
    IsNormalMatrix A = (Aᴴ * A = A * Aᴴ) := by
  rfl

@[simp]
theorem isNormalMatrix_iff {R n : Type*} [Mul R] [AddCommMonoid R] [Star R] [Fintype n]
    (A : Matrix n n R) :
    IsNormalMatrix A ↔ Aᴴ * A = A * Aᴴ := by
  rfl

/-- Any matrix unitarily diagonalizable as `U * diagonal d * Uᴴ` with
`U ∈ Matrix.unitaryGroup n ℂ` is normal (`main.tex:523`). -/
theorem isNormalMatrix_of_unitary_conj_diagonal
    {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℂ) :
    IsNormalMatrix ((U : Matrix n n ℂ) * Matrix.diagonal d * (U : Matrix n n ℂ)ᴴ) := by
  rw [isNormalMatrix_iff]
  have hU1 : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp U.2)
  have hdiag_comm :
      (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
        Matrix.diagonal d * (Matrix.diagonal d)ᴴ := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact mul_comm _ _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U : Matrix n n ℂ) * ((Matrix.diagonal d)ᴴ * (U : Matrix n n ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.diagonal d * (U : Matrix n n ℂ)ᴴ)
      = (U : Matrix n n ℂ) * (Matrix.diagonal d)ᴴ *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal d * (U : Matrix n n ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * ((Matrix.diagonal d)ᴴ * Matrix.diagonal d) *
          (U : Matrix n n ℂ)ᴴ := by
        rw [hU1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * (Matrix.diagonal d * (Matrix.diagonal d)ᴴ) *
          (U : Matrix n n ℂ)ᴴ := by
        rw [hdiag_comm]
    _ = (U : Matrix n n ℂ) * Matrix.diagonal d *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          (Matrix.diagonal d)ᴴ * (U : Matrix n n ℂ)ᴴ := by
        rw [hU1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * Matrix.diagonal d * (U : Matrix n n ℂ)ᴴ *
          ((U : Matrix n n ℂ) * ((Matrix.diagonal d)ᴴ * (U : Matrix n n ℂ)ᴴ)) := by
        simp only [Matrix.mul_assoc]

/-- Shifting a normal matrix `A` by `μ • 1` preserves normality. -/
theorem IsNormalMatrix.sub_smul_one {R n : Type*} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {A : Matrix n n R} (hA : IsNormalMatrix A) (μ : R) :
    IsNormalMatrix (A - μ • (1 : Matrix n n R)) := by
  rw [isNormalMatrix_iff] at hA ⊢
  have hcomm : star μ • (μ • (1 : Matrix n n R)) = μ • (star μ • 1) := by
    rw [smul_smul, smul_smul, mul_comm]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_sub, hA]
  rw [hcomm]
  abel

private lemma complex_star_dotProduct_self_eq_zero_iff {n : Type*} [Fintype n]
    (y : n → ℂ) :
    star y ⬝ᵥ y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, dotProduct_zero]⟩
  have hre : ∑ i : n, Complex.normSq (y i) = 0 := by
    have h0 := congrArg (Complex.reAddGroupHom : ℂ →+ ℝ) h
    rw [dotProduct, map_zero, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change Complex.normSq (y i) = (star (y i) * y i).re
    simp [Complex.normSq_apply]
  have hall : ∀ i ∈ (Finset.univ : Finset n), Complex.normSq (y i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (y i)).mp hre
  ext i
  exact Complex.normSq_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma star_mulVec_dotProduct_mulVec {n : Type*} [Fintype n]
    (B : Matrix n n ℂ) (x : n → ℂ) :
    star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec]

/-- **Right and left eigenvectors of a normal matrix (`main.tex:524`).**
For a normal matrix `A : Matrix (Fin n) (Fin n) ℂ` (`IsNormalMatrix A`), a vector
`x : Fin n → ℂ` is a right eigenvector of `A` with eigenvalue `μ` (`(A - μ • 1) *ᵥ x = 0`)
if and only if its complex conjugate `star x` is a left eigenvector of `A` with eigenvalue `μ`
(`(A - μ • 1)ᵀ *ᵥ star x = 0`). -/
theorem normal_right_eigenvector_iff_conj_left_eigenvector
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsNormalMatrix A)
    (μ : ℂ) (x : Fin n → ℂ) :
    (A - μ • 1) *ᵥ x = 0 ↔ (A - μ • 1)ᵀ *ᵥ star x = 0 := by
  let B := A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hB : Bᴴ * B = B * Bᴴ := (hA.sub_smul_one μ)
  have hnorm_eq : star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = star (Bᴴ *ᵥ x) ⬝ᵥ (Bᴴ *ᵥ x) := by
    rw [star_mulVec_dotProduct_mulVec B x, star_mulVec_dotProduct_mulVec Bᴴ x,
      Matrix.conjTranspose_conjTranspose, hB]
  have hstar_mulVec : Bᵀ *ᵥ star x = star (Bᴴ *ᵥ x) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [← complex_star_dotProduct_self_eq_zero_iff (B *ᵥ x), hnorm_eq,
    complex_star_dotProduct_self_eq_zero_iff (Bᴴ *ᵥ x), hstar_mulVec, star_eq_zero]

/-- Complex conjugation commutes with `pluckerVec`. -/
@[simp]
theorem pluckerVec_star {n k : ℕ} (u : Fin k → (Fin n → ℂ)) :
    pluckerVec (fun i ↦ star (u i)) = star (pluckerVec u) := by
  ext r
  rw [Pi.star_apply, pluckerVec_apply, pluckerVec_apply, ← starRingEnd_apply,
    RingHom.map_det]
  congr 1
  ext a j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply]

/-- **Normal-matrix exterior eigenvector-eigenvalue formula (`main.tex:525`).**
Let `A : Matrix (Fin n) (Fin n) ℂ` be a normal matrix (`IsNormalMatrix A`), `μ : ℂ`, `k ≤ n`,
and let `u : Module.Basis (Fin k) ℂ (LinearMap.ker (A - μ • 1).mulVecLin)` be an orthonormal
basis of right eigenvectors (`star (u i) ⬝ᵥ u j = δ_{ij}`). Then
`((-1)^k P_A^{(k)}(μ) / k!) • c_k(u) c_k(u)ᴴ = adj_k(A - μ I_n)`. -/
theorem normal_eigenvectors_from_eigenvalues_formula
    {n k : ℕ} (hk : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsNormalMatrix A) (μ : ℂ)
    (u : Module.Basis (Fin k) ℂ (LinearMap.ker (A - μ • 1).mulVecLin))
    (hortho : ∀ i j : Fin k,
      star (u i : Fin n → ℂ) ⬝ᵥ (u j : Fin n → ℂ) = if i = j then 1 else 0) :
    ((-1 : ℂ) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
        (k.factorial : ℂ)) •
        Matrix.vecMulVec (pluckerVec fun j ↦ (u j : Fin n → ℂ))
          (star (pluckerVec fun j ↦ (u j : Fin n → ℂ))) =
      Matrix.lexCompoundAdjugate k hk (A - μ • 1) := by
  have hw_ker : ∀ i : Fin k, (A - μ • 1)ᵀ *ᵥ star (u i : Fin n → ℂ) = 0 := fun i ↦
    (normal_right_eigenvector_iff_conj_left_eigenvector hA μ (u i : Fin n → ℂ)).mp (u i).2
  rw [← pluckerVec_star]
  exact eigenvectors_from_eigenvalues_formula hk A μ u hw_ker hortho

/-- **Solved normal-matrix outer-product formula (`main.tex:525`).**
When `A : Matrix (Fin n) (Fin n) ℂ` is normal and `μ : ℂ` has algebraic multiplicity `k`,
for any orthonormal basis `u` of `ker(A - μ I_n)`,
`c_k(u) c_k(u)ᴴ = ((-1)^k P_A^{(k)}(μ) / k!)⁻¹ • adj_k(A - μ I_n)`. -/
theorem normal_vecMulVec_pluckerVec_eq_smul_lexCompoundAdjugate
    {n k : ℕ} (hk : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsNormalMatrix A) (μ : ℂ)
    (halg : (paperCharpoly A).rootMultiplicity μ = k)
    (u : Module.Basis (Fin k) ℂ (LinearMap.ker (A - μ • 1).mulVecLin))
    (hortho : ∀ i j : Fin k,
      star (u i : Fin n → ℂ) ⬝ᵥ (u j : Fin n → ℂ) = if i = j then 1 else 0) :
    Matrix.vecMulVec (pluckerVec fun j ↦ (u j : Fin n → ℂ))
        (star (pluckerVec fun j ↦ (u j : Fin n → ℂ))) =
      (((-1 : ℂ) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
          (k.factorial : ℂ))⁻¹) •
        Matrix.lexCompoundAdjugate k hk (A - μ • 1) := by
  have hne :
      (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (paperCharpoly A)).eval μ /
          (k.factorial : ℂ) ≠ 0 := by
    rw [deriv_div_factorial_paperCharpoly_eq_trace_lexCompoundAdjugate hk A μ]
    exact trace_lexCompoundAdjugate_ne_zero_of_rootMultiplicity_eq hk A μ halg
  rw [← normal_eigenvectors_from_eigenvalues_formula hk hA μ u hortho,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

end Papers.arxiv_1912_06967
