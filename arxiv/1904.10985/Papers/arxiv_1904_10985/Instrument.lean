module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debbie Leung, Andreas Winter, Nengkun Yu,
   "LOCC protocols with bounded width per round optimize convex functions", arXiv:1904.10985,
   https://arxiv.org/abs/1904.10985, DOI: https://doi.org/10.1142/S0129055X21500136. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_10985.LOCC
import Papers.arxiv_1904_10985.MatrixSum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Quantum instruments, Choi matrices, and the affine dimension of trace-preserving instruments

This module formalizes quantum instruments implemented by fine-grained LOCC protocols and computes
the exact real affine dimension `∑ i, D₀^2 * (D i)^2 - D₀^2` used in the proof of
**Theorem 8** (`main.tex:880-911`) of Leung, Winter, and Yu (`arXiv:1904.10985`):

- `choiMatrix` and `choiEquiv`: the Choi–Jamiołkowski linear isomorphism between linear maps
  `Matrix ι₀ ι₀ ℂ →ₗ[ℂ] Matrix ι₁ ι₁ ℂ` and `Matrix (ι₀ × ι₁) (ι₀ × ι₁) ℂ`.
- `choiMatrix_densityConj_posSemidef` and `partialTraceRight_choiMatrix_densityConj`:
  a Kraus-rank-1 CP map `ρ ↦ K ρ Kᴴ` has PSD Choi matrix with partial trace `(Kᴴ K)ᵀ`.
- `tpChoiAffine` and `finrank_direction_tpChoiAffine`: the affine space of trace-preserving
  Hermiticity-preserving `n`-outcome instruments with input dimension `D₀` and output dimensions
  `D i` has real dimension `∑ i : Fin n, D₀^2 * (D i)^2 - D₀^2`.
- `FineGrainedLOCC.instrumentChoi` and `FineGrainedLOCC.instrumentMap`: the quantum instrument
  `ℐ = (ℐ_1, …, ℐ_n)` implemented by a fine-grained LOCC protocol, its trace-preservation when
  `P.Terminates`, its scaling law under `P.scaleKraus`, and its identity with `successProb`.
-/

public section

namespace Papers.arxiv_1904_10985

open scoped BigOperators MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
open Matrix Finset Set

/-! ### 1. Choi–Jamiołkowski isomorphism -/

section ChoiMatrix

variable {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁]

/-- The Choi matrix `J(Φ)_{(a,c),(b,d)} = Φ(|a⟩⟨b|)_{c,d}` of a linear map
`Φ : Matrix ι₀ ι₀ ℂ →ₗ[ℂ] Matrix ι₁ ι₁ ℂ`. -/
noncomputable def choiMatrix (Φ : Matrix ι₀ ι₀ ℂ →ₗ[ℂ] Matrix ι₁ ι₁ ℂ) :
    Matrix (ι₀ × ι₁) (ι₀ × ι₁) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- Reconstruct a linear map `Matrix ι₀ ι₀ ℂ →ₗ[ℂ] Matrix ι₁ ι₁ ℂ` from its Choi matrix `J`. -/
noncomputable def ofChoiMatrix (J : Matrix (ι₀ × ι₁) (ι₀ × ι₁) ℂ) :
    Matrix ι₀ ι₀ ℂ →ₗ[ℂ] Matrix ι₁ ι₁ ℂ where
  toFun ρ := Matrix.of fun c d => ∑ a : ι₀, ∑ b : ι₀, ρ a b * J (a, c) (b, d)
  map_add' ρ σ := by
    ext c d
    simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' z ρ := by
    ext c d
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.mul_sum]

omit [DecidableEq ι₀] [Fintype ι₁] in
/-- `ofChoiMatrix` is additive in the Choi matrix. -/
theorem ofChoiMatrix_add (J₁ J₂ : Matrix (ι₀ × ι₁) (ι₀ × ι₁) ℂ) :
    ofChoiMatrix (J₁ + J₂) = ofChoiMatrix J₁ + ofChoiMatrix J₂ := by
  ext ρ c d
  simp only [ofChoiMatrix, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Matrix.of_apply,
    Matrix.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι₀] [Fintype ι₁] in
/-- `ofChoiMatrix` is `ℝ`-homogeneous in the Choi matrix. -/
theorem ofChoiMatrix_real_smul (c : ℝ) (J : Matrix (ι₀ × ι₁) (ι₀ × ι₁) ℂ) :
    ofChoiMatrix (c • J) = c • ofChoiMatrix J := by
  ext ρ i j
  simp only [ofChoiMatrix, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Matrix.of_apply,
    Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The Choi–Jamiołkowski `ℂ`-linear isomorphism. -/
noncomputable def choiEquiv :
    (Matrix ι₀ ι₀ ℂ →ₗ[ℂ] Matrix ι₁ ι₁ ℂ) ≃ₗ[ℂ] Matrix (ι₀ × ι₁) (ι₀ × ι₁) ℂ where
  toFun := choiMatrix
  map_add' Φ Ψ := by
    ext ⟨a, c⟩ ⟨b, d⟩
    simp [choiMatrix]
  map_smul' z Φ := by
    ext ⟨a, c⟩ ⟨b, d⟩
    simp [choiMatrix]
  invFun := ofChoiMatrix
  left_inv Φ := by
    ext ρ c d
    have hdecomp : ρ = ∑ a : ι₀, ∑ b : ι₀, ρ a b • Matrix.single a b (1 : ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ i) h
    conv_rhs => rw [hdecomp]
    simp only [ofChoiMatrix, choiMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  right_inv J := by
    ext ⟨a, c⟩ ⟨b, d⟩
    simp only [choiMatrix, ofChoiMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.single_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b' _ => by simp [Ne.symm ha']
    · intro ha; exact absurd (Finset.mem_univ a) ha

omit [Fintype ι₁] in
/-- The Choi matrix of a Kraus-rank-1 CP map `densityConj K` is rank-1 positive semidefinite:
`J(densityConj K) = vecMulVec v (star v)` where `v (a, c) = K c a`. -/
theorem choiMatrix_densityConj (K : Matrix ι₁ ι₀ ℂ) :
    choiMatrix (Cslib.Quantum.densityConj K) =
      Matrix.vecMulVec (fun p : ι₀ × ι₁ => K p.2 p.1) (star fun p : ι₀ × ι₁ => K p.2 p.1) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [choiMatrix, Matrix.of_apply, Cslib.Quantum.densityConj_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.single_apply,
    conjTranspose_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [Ne.symm ha']
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro b' _ hb'
    have h0 : ∑ x : ι₀, (if a = x ∧ b = b' then K c x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Ne.symm hb']
    rw [h0, zero_mul]
  · intro hb; exact absurd (Finset.mem_univ b) hb

omit [Fintype ι₁] in
theorem choiMatrix_densityConj_posSemidef (K : Matrix ι₁ ι₀ ℂ) :
    (choiMatrix (Cslib.Quantum.densityConj K)).PosSemidef := by
  rw [choiMatrix_densityConj]
  exact posSemidef_vecMulVec_self_star _

/-- Trace of the Choi matrix of `densityConj K` equals the trace of `Kᴴ * K`. -/
theorem trace_choiMatrix_densityConj (K : Matrix ι₁ ι₀ ℂ) :
    (choiMatrix (Cslib.Quantum.densityConj K)).trace = (Kᴴ * K).trace := by
  simp only [choiMatrix_densityConj, Matrix.trace, diag_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Fintype.sum_prod_type, Matrix.mul_apply, conjTranspose_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- Right partial trace of `choiMatrix (densityConj K)` equals `(Kᴴ * K)ᵀ`. -/
theorem partialTraceRight_choiMatrix_densityConj (K : Matrix ι₁ ι₀ ℂ) :
    Cslib.Quantum.partialTraceRight (choiMatrix (Cslib.Quantum.densityConj K)) = (Kᴴ * K)ᵀ := by
  ext a b
  simp only [Cslib.Quantum.partialTraceRight_apply, choiMatrix_densityConj, Matrix.vecMulVec_apply,
    Pi.star_apply, transpose_apply, Matrix.mul_apply, conjTranspose_apply]
  refine Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [DecidableEq ι₀] in
/-- Trace of `ofChoiMatrix J ρ` in terms of `partialTraceRight J`. -/
theorem trace_ofChoiMatrix (J : Matrix (ι₀ × ι₁) (ι₀ × ι₁) ℂ) (ρ : Matrix ι₀ ι₀ ℂ) :
    (ofChoiMatrix J ρ).trace = ((Cslib.Quantum.partialTraceRight J)ᵀ * ρ).trace := by
  simp only [Matrix.trace, diag_apply, ofChoiMatrix, Matrix.of_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.mul_apply, transpose_apply, Cslib.Quantum.partialTraceRight_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ a : ι₀, ∑ c : ι₁, ∑ b : ι₀, ρ a b * J (a, c) (b, c) =
      ∑ b : ι₀, ∑ c : ι₁, ρ a b * J (a, c) (b, c) := fun _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => mul_comm _ _

end ChoiMatrix

/-! ### 2. Affine space of trace-preserving instruments and its real dimension -/

section InstrumentAffineSpace

/-- Tuple of Choi matrices for an `n`-outcome instrument with input basis `ι₀` and outcome-`i`
output basis `Fin (D i)`. -/
abbrev InstrumentChoiSpace (ι₀ : Type*) {n : ℕ} (D : Fin n → ℕ) : Type _ :=
  ∀ i : Fin n, Matrix (ι₀ × Fin (D i)) (ι₀ × Fin (D i)) ℂ

/-- The real subspace of Hermitian Choi-matrix tuples. -/
def hermitianInstrumentSubmodule (ι₀ : Type*) {n : ℕ} (D : Fin n → ℕ) :
    Submodule ℝ (InstrumentChoiSpace ι₀ D) where
  carrier := {J | ∀ i, (J i).IsHermitian}
  add_mem' ha hb i := (ha i).add (hb i)
  zero_mem' _ := isHermitian_zero
  smul_mem' c J hJ i := by
    change (c • J i).IsHermitian
    rw [IsHermitian, conjTranspose_smul, star_trivial, (hJ i).eq]

theorem mem_hermitianInstrumentSubmodule_iff {ι₀ : Type*} {n : ℕ} {D : Fin n → ℕ}
    {J : InstrumentChoiSpace ι₀ D} :
    J ∈ hermitianInstrumentSubmodule ι₀ D ↔ ∀ i, (J i).IsHermitian := by rfl

/-- Real dimension of `hermitianInstrumentSubmodule ι₀ D` is `∑ i, |ι₀|^2 * (D i)^2`. -/
theorem finrank_hermitianInstrumentSubmodule (ι₀ : Type*) [Fintype ι₀] {n : ℕ} (D : Fin n → ℕ) :
    Module.finrank ℝ (hermitianInstrumentSubmodule ι₀ D) =
      ∑ i : Fin n, (Fintype.card ι₀) ^ 2 * (D i) ^ 2 := by
  let eqv : hermitianInstrumentSubmodule ι₀ D ≃ₗ[ℝ]
      (∀ i : Fin n, hermitianSubmodule (ι₀ × Fin (D i))) :=
    { toFun := fun J i =>
        ⟨J.1 i, mem_hermitianSubmodule_iff.mpr ((mem_hermitianInstrumentSubmodule_iff.mp J.2) i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun i => (f i).1,
          mem_hermitianInstrumentSubmodule_iff.mpr fun i =>
            mem_hermitianSubmodule_iff.mp (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eqv.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrank_hermitianSubmodule, Fintype.card_prod, Fintype.card_fin, mul_pow]

/-- Real-linear partial-trace-sum map `J ↦ ∑ i, partialTraceRight (J i)` on Choi tuples. -/
def tpSumLinearMap (ι₀ : Type*) {n : ℕ} (D : Fin n → ℕ) :
    InstrumentChoiSpace ι₀ D →ₗ[ℝ] Matrix ι₀ ι₀ ℂ where
  toFun J := ∑ i : Fin n, Cslib.Quantum.partialTraceRight (J i)
  map_add' J₁ J₂ := by
    simp only [Pi.add_apply, Cslib.Quantum.partialTraceRight_add, Finset.sum_add_distrib]
  map_smul' c J := by
    ext a b
    simp only [Pi.smul_apply, Matrix.sum_apply, Cslib.Quantum.partialTraceRight_apply,
      Matrix.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum]

/-- Partial trace preserves Hermiticity. -/
theorem isHermitian_partialTraceRight {ι₀ ι₁ : Type*} [Fintype ι₁]
    {J : Matrix (ι₀ × ι₁) (ι₀ × ι₁) ℂ} (hJ : J.IsHermitian) :
    (Cslib.Quantum.partialTraceRight J).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, Cslib.Quantum.partialTraceRight_apply, star_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := congrFun (congrFun hJ.eq (a, c)) (b, c)
  simpa only [conjTranspose_apply] using h

/-- The subspace of Hermitian Choi-matrix tuples whose right partial traces sum to `0`. -/
def tpZeroChoiSubmodule (ι₀ : Type*) {n : ℕ} (D : Fin n → ℕ) :
    Submodule ℝ (InstrumentChoiSpace ι₀ D) where
  carrier := {J | (∀ i, (J i).IsHermitian) ∧ tpSumLinearMap ι₀ D J = 0}
  add_mem' ha hb := ⟨fun i => (ha.1 i).add (hb.1 i), by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨fun _ => isHermitian_zero, map_zero _⟩
  smul_mem' c J hJ :=
    ⟨fun i => by
      change (c • J i).IsHermitian
      rw [IsHermitian, conjTranspose_smul, star_trivial, (hJ.1 i).eq],
     by rw [map_smul, hJ.2, smul_zero]⟩

/-- When at least one outcome has positive output dimension `0 < D i₀`, the real subspace
`tpZeroChoiSubmodule ι₀ D` has dimension `∑ i, |ι₀|^2 * (D i)^2 - |ι₀|^2`. -/
theorem finrank_tpZeroChoiSubmodule (ι₀ : Type*) [Fintype ι₀] {n : ℕ} (D : Fin n → ℕ)
    (hD : ∃ i₀ : Fin n, 0 < D i₀) :
    Module.finrank ℝ (tpZeroChoiSubmodule ι₀ D) =
      (∑ i : Fin n, (Fintype.card ι₀) ^ 2 * (D i) ^ 2) - (Fintype.card ι₀) ^ 2 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hD
  let c0 : Fin (D i₀) := ⟨0, hi₀⟩
  let φ : hermitianInstrumentSubmodule ι₀ D →ₗ[ℝ] hermitianSubmodule ι₀ :=
    { toFun := fun J =>
        ⟨tpSumLinearMap ι₀ D J.1, mem_hermitianSubmodule_iff.mpr (by
          change (∑ i : Fin n, Cslib.Quantum.partialTraceRight (J.1 i)).IsHermitian
          rw [IsHermitian, conjTranspose_sum]
          refine Finset.sum_congr rfl fun i _ =>
            (isHermitian_partialTraceRight
              ((mem_hermitianInstrumentSubmodule_iff.mp J.2) i)).eq)⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  have hsurj : Function.Surjective φ := by
    intro H
    let J : InstrumentChoiSpace ι₀ D := fun i =>
      if h : i = i₀ then
        (H.1 ⊗ₖ Matrix.single c0 c0 (1 : ℂ)).submatrix
          (Prod.map id (Fin.cast (by rw [h]))) (Prod.map id (Fin.cast (by rw [h])))
      else 0
    have hJ_herm : ∀ i, (J i).IsHermitian := fun i => by
      dsimp only [J]
      split_ifs with h
      · subst h
        have h1 : (H.1 ⊗ₖ Matrix.single c0 c0 (1 : ℂ)).IsHermitian := by
          rw [IsHermitian, conjTranspose_kronecker, (mem_hermitianSubmodule_iff.mp H.2).eq,
            conjTranspose_single, star_one]
        exact h1.submatrix _
      · exact isHermitian_zero
    refine ⟨⟨J, mem_hermitianInstrumentSubmodule_iff.mpr hJ_herm⟩, Subtype.ext ?_⟩
    change ∑ i : Fin n, Cslib.Quantum.partialTraceRight (J i) = H.1
    rw [Finset.sum_eq_single i₀]
    · simp only [J, ↓reduceDIte]
      ext a b
      simp only [Cslib.Quantum.partialTraceRight_apply, submatrix_apply, Prod.map_apply,
        id_eq, Fin.cast_refl, kroneckerMap_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single c0]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ c0) h
    · intro i _ hi
      simp only [J, hi, ↓reduceDIte]
      ext a b
      simp [Cslib.Quantum.partialTraceRight_apply]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hker_eq : LinearMap.ker φ =
      (tpZeroChoiSubmodule ι₀ D).comap (hermitianInstrumentSubmodule ι₀ D).subtype := by
    ext ⟨J, hJ⟩
    have hJ' : ∀ i, (J i).IsHermitian := mem_hermitianInstrumentSubmodule_iff.mp hJ
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff,
      ZeroMemClass.coe_zero, Submodule.mem_comap, Submodule.coe_subtype, tpZeroChoiSubmodule,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨hJ', h⟩, fun h => h.2⟩
  have hle : tpZeroChoiSubmodule ι₀ D ≤ hermitianInstrumentSubmodule ι₀ D :=
    fun _ h => mem_hermitianInstrumentSubmodule_iff.mpr h.1
  have hfin_ker : Module.finrank ℝ (LinearMap.ker φ) =
      Module.finrank ℝ (tpZeroChoiSubmodule ι₀ D) := by
    rw [hker_eq]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hfin_ker,
    finrank_hermitianSubmodule, finrank_hermitianInstrumentSubmodule] at hrn
  omega

/-- The affine subspace of trace-preserving Hermiticity-preserving Choi-matrix tuples
`{J | (∀ i, (J i).IsHermitian) ∧ ∑ i, partialTraceRight (J i) = 1}`. -/
noncomputable def tpChoiAffine (ι₀ : Type*) [DecidableEq ι₀] {n : ℕ} (D : Fin n → ℕ) :
    AffineSubspace ℝ (InstrumentChoiSpace ι₀ D) where
  carrier := {J | (∀ i, (J i).IsHermitian) ∧ tpSumLinearMap ι₀ D J = 1}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    refine ⟨?_, ?_⟩
    · intro i
      have hsub : (c • (p₁ i - p₂ i)).IsHermitian := by
        rw [IsHermitian, conjTranspose_smul, star_trivial, ((hp₁.1 i).sub (hp₂.1 i)).eq]
      exact hsub.add (hp₃.1 i)
    · change tpSumLinearMap ι₀ D (c • (p₁ - p₂) + p₃) = 1
      rw [map_add, map_smul, map_sub, hp₁.2, hp₂.2, hp₃.2, sub_self, smul_zero, zero_add]

theorem mem_tpChoiAffine_iff {ι₀ : Type*} [DecidableEq ι₀] {n : ℕ} {D : Fin n → ℕ}
    {J : InstrumentChoiSpace ι₀ D} :
    J ∈ tpChoiAffine ι₀ D ↔ (∀ i, (J i).IsHermitian) ∧ tpSumLinearMap ι₀ D J = 1 := by rfl

/-- When at least one outcome has positive output dimension, the direction of `tpChoiAffine ι₀ D`
is `tpZeroChoiSubmodule ι₀ D`, with real dimension `∑ i, |ι₀|^2 * (D i)^2 - |ι₀|^2`. -/
theorem direction_tpChoiAffine (ι₀ : Type*) [DecidableEq ι₀] {n : ℕ}
    (D : Fin n → ℕ) (hD : ∃ i₀ : Fin n, 0 < D i₀) :
    (tpChoiAffine ι₀ D).direction = tpZeroChoiSubmodule ι₀ D := by
  classical
  obtain ⟨i₀, hi₀⟩ := hD
  let c0 : Fin (D i₀) := ⟨0, hi₀⟩
  let J0 : InstrumentChoiSpace ι₀ D := fun i =>
    if h : i = i₀ then
      ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ Matrix.single c0 c0 (1 : ℂ)).submatrix
        (Prod.map id (Fin.cast (by rw [h]))) (Prod.map id (Fin.cast (by rw [h])))
    else 0
  have hJ0 : J0 ∈ tpChoiAffine ι₀ D := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only [J0]
      split_ifs with h
      · subst h
        have h1 : ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ Matrix.single c0 c0 (1 : ℂ)).IsHermitian := by
          rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, conjTranspose_single,
            star_one]
        exact h1.submatrix _
      · exact isHermitian_zero
    · change ∑ i : Fin n, Cslib.Quantum.partialTraceRight (J0 i) = 1
      rw [Finset.sum_eq_single i₀]
      · simp only [J0, ↓reduceDIte]
        ext a b
        simp only [Cslib.Quantum.partialTraceRight_apply, submatrix_apply, Prod.map_apply,
          id_eq, Fin.cast_refl, kroneckerMap_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single c0]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ c0) h
      · intro i _ hi
        simp only [J0, hi, ↓reduceDIte]
        ext a b
        simp [Cslib.Quantum.partialTraceRight_apply]
      · intro h; exact absurd (Finset.mem_univ i₀) h
  ext J
  rw [← AffineSubspace.vadd_mem_iff_mem_direction _ hJ0]
  change (J + J0 ∈ tpChoiAffine ι₀ D) ↔ J ∈ tpZeroChoiSubmodule ι₀ D
  rw [mem_tpChoiAffine_iff]
  constructor
  · rintro ⟨hJJ0, htp⟩
    refine ⟨fun i => by
      simpa only [Pi.add_apply, add_sub_cancel_right] using (hJJ0 i).sub (hJ0.1 i), ?_⟩
    rw [map_add, hJ0.2] at htp
    exact add_right_cancel (htp.trans (zero_add 1).symm)
  · rintro ⟨hJ, htp⟩
    exact ⟨fun i => (hJ i).add (hJ0.1 i), by rw [map_add, htp, hJ0.2, zero_add]⟩

theorem finrank_direction_tpChoiAffine (ι₀ : Type*) [Fintype ι₀] [DecidableEq ι₀] {n : ℕ}
    (D : Fin n → ℕ) (hD : ∃ i₀ : Fin n, 0 < D i₀) :
    Module.finrank ℝ (tpChoiAffine ι₀ D).direction =
      (∑ i : Fin n, (Fintype.card ι₀) ^ 2 * (D i) ^ 2) - (Fintype.card ι₀) ^ 2 := by
  rw [direction_tpChoiAffine ι₀ D hD, finrank_tpZeroChoiSubmodule ι₀ D hD]

/-- The convex set of completely positive trace-preserving (CPTP) `n`-outcome quantum instrument
Choi-matrix tuples `{J | (∀ i, (J i).PosSemidef) ∧ ∑ i, partialTraceRight (J i) = 1}`. -/
def cptpChoiSet (ι₀ : Type*) [DecidableEq ι₀] {n : ℕ} (D : Fin n → ℕ) :
    Set (InstrumentChoiSpace ι₀ D) :=
  {J | (∀ i, (J i).PosSemidef) ∧ tpSumLinearMap ι₀ D J = 1}

theorem mem_cptpChoiSet_iff {ι₀ : Type*} [DecidableEq ι₀] {n : ℕ} {D : Fin n → ℕ}
    {J : InstrumentChoiSpace ι₀ D} :
    J ∈ cptpChoiSet ι₀ D ↔ (∀ i, (J i).PosSemidef) ∧ tpSumLinearMap ι₀ D J = 1 :=
  Iff.rfl

theorem cptpChoiSet_subset_tpChoiAffine (ι₀ : Type*) [DecidableEq ι₀] {n : ℕ} (D : Fin n → ℕ) :
    cptpChoiSet ι₀ D ⊆ (tpChoiAffine ι₀ D : Set (InstrumentChoiSpace ι₀ D)) :=
  fun _ hJ => mem_tpChoiAffine_iff.mpr ⟨fun i => (hJ.1 i).isHermitian, hJ.2⟩

theorem convex_cptpChoiSet (ι₀ : Type*) [DecidableEq ι₀] {n : ℕ} (D : Fin n → ℕ) :
    Convex ℝ (cptpChoiSet ι₀ D) := by
  rintro J₁ h₁ J₂ h₂ a b ha hb hab
  refine ⟨fun i => ((h₁.1 i).smul ha).add ((h₂.1 i).smul hb), ?_⟩
  change tpSumLinearMap ι₀ D (a • J₁ + b • J₂) = 1
  rw [map_add, map_smul, map_smul, h₁.2, h₂.2, ← add_smul, hab, one_smul]

end InstrumentAffineSpace

/-! ### 3. Instrument implemented by a fine-grained LOCC protocol -/

section LOCCInstrument

namespace FineGrainedLOCC

variable {m n : ℕ} {d₀ : Fin m → ℕ}

/-- Output-dimension compatibility of a fine-grained LOCC protocol `P` with outcome dimensions
`D : Fin n → ℕ`: every leaf `v` with coarse-grained outcome `i` has global output dimension
`∏ j, P.dims v j = D i`. -/
@[expose, reducible] def HasOutputDims (P : FineGrainedLOCC m d₀ (Fin n)) (D : Fin n → ℕ) : Prop :=
  ∀ v : List ℕ, P.IsLeafNode v → Fintype.card (MultiIdx (P.dims v)) = D (P.outcome v)

/-- Leaf Kraus operator reindexed into the canonical output space `Fin (D i)`. -/
noncomputable def leafKraus (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (v : List ℕ) (hv : P.IsLeafNode v) {i : Fin n}
    (hi : P.outcome v = i) : Matrix (Fin (D i)) (MultiIdx d₀) ℂ :=
  let eqv : MultiIdx (P.dims v) ≃ Fin (D i) :=
    Fintype.equivOfCardEq (by rw [hD v hv, hi, Fintype.card_fin])
  (P.cumKraus v).submatrix eqv.symm id

theorem leafKraus_conjTranspose_mul_self (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (v : List ℕ) (hv : P.IsLeafNode v) {i : Fin n}
    (hi : P.outcome v = i) :
    (P.leafKraus hD v hv hi)ᴴ * P.leafKraus hD v hv hi = (P.cumKraus v)ᴴ * P.cumKraus v := by
  let eqv : MultiIdx (P.dims v) ≃ Fin (D i) :=
    Fintype.equivOfCardEq (by rw [hD v hv, hi, Fintype.card_fin])
  ext a b
  simp only [leafKraus, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
  exact eqv.symm.sum_comp fun z => star (P.cumKraus v z a) * P.cumKraus v z b

/-- Summability of the Choi matrices of leaves belonging to outcome `i`. -/
theorem summable_leaf_choi (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (i : Fin n) :
    Summable (fun v : {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i} =>
      choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2))) := by
  refine Summable.of_norm ?_
  let trL : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M.trace.re
      map_add' := fun A B => by simp [Matrix.trace_add]
      map_smul' := fun c A => by simp [Matrix.trace_smul] }
  have htr_sum : Summable (fun v : {v : List ℕ // P.IsLeafNode v} =>
      ((P.cumKraus v.1)ᴴ * P.cumKraus v.1).trace.re) :=
    (P.summable_leaf_cumKraus_gram.map trL trL.continuous_of_finiteDimensional).congr fun _ => rfl
  let g : {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i} → {v : List ℕ // P.IsLeafNode v} :=
    fun v => ⟨v.1, v.2.1⟩
  have hg_inj : Function.Injective g := fun x y h =>
    Subtype.ext (congrArg (fun z : {v : List ℕ // P.IsLeafNode v} => z.1) h)
  have hsub : Summable (fun v : {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i} =>
      ((P.cumKraus v.1)ᴴ * P.cumKraus v.1).trace.re) :=
    (htr_sum.comp_injective hg_inj).congr fun _ => rfl
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) hsub
  calc ‖choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2))‖
      ≤ (choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2))).trace.re :=
        norm_le_of_posSemidef_trace (choiMatrix_densityConj_posSemidef _)
    _ = ((P.leafKraus hD v.1 v.2.1 v.2.2)ᴴ * P.leafKraus hD v.1 v.2.1 v.2.2).trace.re := by
        rw [trace_choiMatrix_densityConj]
    _ = ((P.cumKraus v.1)ᴴ * P.cumKraus v.1).trace.re := by
        rw [leafKraus_conjTranspose_mul_self]

/-- Choi matrix tuple of the `n`-outcome instrument implemented by protocol `P`. -/
noncomputable def instrumentChoi (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) : InstrumentChoiSpace (MultiIdx d₀) D :=
  fun i => ∑' v : {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i},
    choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2))

/-- Pointwise evaluation of `instrumentChoi` as the `tsum` of leaf Choi matrices. -/
theorem instrumentChoi_apply (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (i : Fin n) :
    P.instrumentChoi hD i =
      ∑' v : {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i},
        choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2)) :=
  by rfl

/-- The `i`-th CP map `ℐ_i` of the quantum instrument implemented by protocol `P`. -/
noncomputable def instrumentMap (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (i : Fin n) :
    Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ →ₗ[ℂ] Matrix (Fin (D i)) (Fin (D i)) ℂ :=
  ofChoiMatrix (P.instrumentChoi hD i)

/-- Relation between `instrumentMap` and `ofChoiMatrix (instrumentChoi ...)`. -/
theorem instrumentMap_eq_ofChoiMatrix (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (i : Fin n) :
    P.instrumentMap hD i = ofChoiMatrix (P.instrumentChoi hD i) := by rfl

/-- Action of `instrumentMap P hD i` on any matrix `ρ`: equals the unconditional sum of
the reindexed leaf CP maps. -/
theorem instrumentMap_apply (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (i : Fin n) (ρ : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ) :
    HasSum (fun v : {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i} =>
      Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2) ρ)
      (P.instrumentMap hD i ρ) := by
  let ev : Matrix (MultiIdx d₀ × Fin (D i)) (MultiIdx d₀ × Fin (D i)) ℂ →ₗ[ℝ]
      Matrix (Fin (D i)) (Fin (D i)) ℂ :=
    { toFun := fun J => ofChoiMatrix J ρ
      map_add' := fun J₁ J₂ => by
        have := (choiEquiv.symm.map_add J₁ J₂)
        exact congrArg (fun L => L ρ) this
      map_smul' := fun c J => by
        have := choiEquiv.symm.map_smul (c : ℂ) J
        exact congrArg (fun L => L ρ) this }
  have h1 := (P.summable_leaf_choi hD i).hasSum.map ev ev.continuous_of_finiteDimensional
  refine h1.congr_fun fun v => ?_
  change Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2) ρ =
    ofChoiMatrix (choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2))) ρ
  exact (congrArg (fun L => L ρ)
    (choiEquiv.left_inv (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2)))).symm

/-- Each branch `instrumentChoi P hD i` is positive semidefinite (hence Hermitian). -/
theorem instrumentChoi_posSemidef (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (i : Fin n) :
    (P.instrumentChoi hD i).PosSemidef := by
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto (P.summable_leaf_choi hD i).hasSum
    (Filter.Eventually.of_forall fun F => posSemidef_sum _ fun v _ =>
      choiMatrix_densityConj_posSemidef _)

/-- If `P.Terminates`, then `P.instrumentChoi hD` lies in the trace-preserving affine space
`tpChoiAffine (MultiIdx d₀) D`. -/
theorem instrumentChoi_mem_tpChoiAffine (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (hterm : P.Terminates) :
    P.instrumentChoi hD ∈ tpChoiAffine (MultiIdx d₀) D := by
  refine mem_tpChoiAffine_iff.mpr ⟨fun i => (P.instrumentChoi_posSemidef hD i).isHermitian, ?_⟩
  change ∑ i : Fin n, Cslib.Quantum.partialTraceRight (P.instrumentChoi hD i) = 1
  have hpt : ∀ i : Fin n,
      HasSum (fun v : {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i} =>
        ((P.cumKraus v.1)ᴴ * P.cumKraus v.1)ᵀ)
        (Cslib.Quantum.partialTraceRight (P.instrumentChoi hD i)) := fun i => by
    let ptL : Matrix (MultiIdx d₀ × Fin (D i)) (MultiIdx d₀ × Fin (D i)) ℂ →ₗ[ℝ]
        Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ :=
      { toFun := Cslib.Quantum.partialTraceRight
        map_add' := Cslib.Quantum.partialTraceRight_add
        map_smul' := fun c M => by
          ext a b
          simp [Cslib.Quantum.partialTraceRight_apply, Complex.real_smul, Finset.mul_sum] }
    have h1 := (P.summable_leaf_choi hD i).hasSum.map ptL ptL.continuous_of_finiteDimensional
    refine h1.congr_fun fun v => ?_
    change ((P.cumKraus v.1)ᴴ * P.cumKraus v.1)ᵀ =
      Cslib.Quantum.partialTraceRight
        (choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2)))
    rw [partialTraceRight_choiMatrix_densityConj, leafKraus_conjTranspose_mul_self]
  let e : (Σ i : Fin n, {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i}) ≃
      {v : List ℕ // P.IsLeafNode v} :=
    { toFun := fun ⟨_, v⟩ => ⟨v.1, v.2.1⟩
      invFun := fun v => ⟨P.outcome v.1, v.1, v.2, rfl⟩
      left_inv := fun ⟨i, ⟨v, hv, hi⟩⟩ => by subst hi; rfl
      right_inv := fun _ => rfl }
  let trL : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ →ₗ[ℝ] Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c M => by ext a b; simp [Complex.real_smul] }
  have htermT : HasSum (fun v : {v : List ℕ // P.IsLeafNode v} =>
      ((P.cumKraus v.1)ᴴ * P.cumKraus v.1)ᵀ) 1 := by
    have h1 := (P.terminates_iff.mp hterm).map trL trL.continuous_of_finiteDimensional
    simp only [trL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_one] at h1
    exact h1.congr_fun fun _ => rfl
  have hsig : HasSum (fun p : Σ i : Fin n, {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i} =>
      ((P.cumKraus p.2.1)ᴴ * P.cumKraus p.2.1)ᵀ) 1 :=
    e.hasSum_iff.mpr htermT
  rw [← hsig.tsum_eq, hsig.summable.tsum_sigma' (fun i => (hpt i).summable), tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => ((hpt i).tsum_eq).symm

/-- If `P.Terminates`, then `P.instrumentChoi hD` lies in the convex set
`cptpChoiSet (MultiIdx d₀) D` of completely positive trace-preserving (CPTP) instrument Choi-matrix
tuples. -/
theorem instrumentChoi_mem_cptpChoiSet (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (hterm : P.Terminates) :
    P.instrumentChoi hD ∈ cptpChoiSet (MultiIdx d₀) D :=
  ⟨P.instrumentChoi_posSemidef hD, (P.instrumentChoi_mem_tpChoiAffine hD hterm).2⟩

/-- Trace-preservation of the implemented instrument on any matrix `ρ`. -/
theorem sum_trace_instrumentMap (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (hterm : P.Terminates) (ρ : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ) :
    ∑ i : Fin n, (P.instrumentMap hD i ρ).trace = ρ.trace := by
  simp_rw [instrumentMap, trace_ofChoiMatrix]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Matrix.transpose_sum]
  have htp : ∑ i : Fin n, Cslib.Quantum.partialTraceRight (P.instrumentChoi hD i) = 1 :=
    (mem_tpChoiAffine_iff.mp (P.instrumentChoi_mem_tpChoiAffine hD hterm)).2
  rw [htp, Matrix.transpose_one, Matrix.one_mul]

/-- The state-discrimination success probability equals the linear functional
`∑ i, S.prob i * (P.instrumentMap hD i (S.state i)).trace.re` of the implemented instrument. -/
theorem successProb_eq_sum_instrumentMap (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (S : StateEnsemble m d₀ n) :
    P.successProb S = ∑ i : Fin n, S.prob i * (P.instrumentMap hD i (S.state i)).trace.re := by
  let e : (Σ i : Fin n, {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i}) ≃
      {v : List ℕ // P.IsLeafNode v} :=
    { toFun := fun ⟨_, v⟩ => ⟨v.1, v.2.1⟩
      invFun := fun v => ⟨P.outcome v.1, v.1, v.2, rfl⟩
      left_inv := fun ⟨i, ⟨v, hv, hi⟩⟩ => by subst hi; rfl
      right_inv := fun _ => rfl }
  have hsig : Summable (fun p : Σ i : Fin n, {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i} =>
      S.prob (P.outcome p.2.1) * (P.cumCP p.2.1 (S.state (P.outcome p.2.1))).trace.re) :=
    (e.summable_iff.mpr (P.summable_successProb S)).congr fun _ => rfl
  have hfib_sum : ∀ i : Fin n,
      Summable (fun v : {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i} =>
        S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re) := fun i => by
    let g : {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i} → {v : List ℕ // P.IsLeafNode v} :=
      fun v => ⟨v.1, v.2.1⟩
    have hg_inj : Function.Injective g := fun x y h =>
      Subtype.ext (congrArg (fun z : {v : List ℕ // P.IsLeafNode v} => z.1) h)
    exact ((P.summable_successProb S).comp_injective hg_inj).congr fun _ => rfl
  have hstep : (∑' v : {v : List ℕ // P.IsLeafNode v},
      S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re) =
    ∑' p : Σ i : Fin n, {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i},
      S.prob (P.outcome p.2.1) * (P.cumCP p.2.1 (S.state (P.outcome p.2.1))).trace.re :=
    (e.tsum_eq fun v => S.prob (P.outcome v.1) *
      (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re).symm
  rw [P.successProb_eq_tsum S, hstep, hsig.tsum_sigma' hfib_sum, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  let trL : Matrix (Fin (D i)) (Fin (D i)) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M.trace.re
      map_add' := fun A B => by simp [Matrix.trace_add]
      map_smul' := fun c A => by simp [Matrix.trace_smul] }
  have htr_i := (P.instrumentMap_apply hD i (S.state i)).map trL trL.continuous_of_finiteDimensional
  have hmul_i := htr_i.mul_left (S.prob i)
  change _ = S.prob i * trL (P.instrumentMap hD i (S.state i))
  rw [← hmul_i.tsum_eq]
  refine tsum_congr fun v => ?_
  rw [v.2.2]
  congr 1
  simp only [trL, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, cumCP_apply,
    Cslib.Quantum.densityConj_apply]
  rw [Matrix.trace_mul_comm (P.cumKraus v.1 * S.state i),
    Matrix.trace_mul_comm (P.leafKraus hD v.1 v.2.1 v.2.2 * S.state i),
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, leafKraus_conjTranspose_mul_self]

/-- Scaling Kraus operators preserves active nodes. -/
theorem scaleKraus_isActive (P : FineGrainedLOCC m d₀ (Fin n)) (c : List ℕ → ℕ → ℝ)
    (hc0 : ∀ v k, 0 ≤ c v k)
    (hcomp : ∀ v, P.isLeaf v = false →
      HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1) (v : List ℕ) :
    (P.scaleKraus c hc0 hcomp).IsActive v ↔ P.IsActive v := by
  induction v with
  | nil => exact Iff.rfl
  | cons k v ih =>
    have hleaf : (P.scaleKraus c hc0 hcomp).isLeaf v = P.isLeaf v := rfl
    exact and_congr ih (hleaf ▸ Iff.rfl)

/-- Scaling Kraus operators preserves leaf nodes. -/
theorem scaleKraus_isLeafNode (P : FineGrainedLOCC m d₀ (Fin n)) (c : List ℕ → ℕ → ℝ)
    (hc0 : ∀ v k, 0 ≤ c v k)
    (hcomp : ∀ v, P.isLeaf v = false →
      HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1) (v : List ℕ) :
    (P.scaleKraus c hc0 hcomp).IsLeafNode v ↔ P.IsLeafNode v :=
  and_congr (P.scaleKraus_isActive c hc0 hcomp v) Iff.rfl

/-- Scaling Kraus operators preserves `HasOutputDims D`. -/
theorem scaleKraus_hasOutputDims (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (c : List ℕ → ℕ → ℝ) (hc0 : ∀ v k, 0 ≤ c v k)
    (hcomp : ∀ v, P.isLeaf v = false →
      HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1) :
    (P.scaleKraus c hc0 hcomp).HasOutputDims D :=
  fun v hv => hD v ((P.scaleKraus_isLeafNode c hc0 hcomp v).mp hv)

/-- Scaling Kraus operators scales each leaf Choi matrix by `pathScale c v`. -/
theorem scaleKraus_leaf_choi (P : FineGrainedLOCC m d₀ (Fin n)) {D : Fin n → ℕ}
    (hD : P.HasOutputDims D) (c : List ℕ → ℕ → ℝ) (hc0 : ∀ v k, 0 ≤ c v k)
    (hcomp : ∀ v, P.isLeaf v = false →
      HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1)
    (v : List ℕ) (hv : P.IsLeafNode v) {i : Fin n} (hi : P.outcome v = i) :
    choiMatrix (Cslib.Quantum.densityConj
      ((P.scaleKraus c hc0 hcomp).leafKraus (P.scaleKraus_hasOutputDims hD c hc0 hcomp)
        v ((P.scaleKraus_isLeafNode c hc0 hcomp v).mpr hv) hi)) =
      pathScale c v • choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v hv hi)) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [choiMatrix_densityConj, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    Complex.real_smul, leafKraus, submatrix_apply, id_eq, scaleKraus_cumKraus,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt (pathScale c v) : ℂ) * (Real.sqrt (pathScale c v) : ℂ) =
      (pathScale c v : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (pathScale_nonneg hc0 v)]
  calc (Real.sqrt (pathScale c v) : ℂ) * P.cumKraus v _ a *
        ((Real.sqrt (pathScale c v) : ℂ) * starRingEnd ℂ (P.cumKraus v _ b))
      = ((Real.sqrt (pathScale c v) : ℂ) * (Real.sqrt (pathScale c v) : ℂ)) *
          (P.cumKraus v _ a * starRingEnd ℂ (P.cumKraus v _ b)) := by ring
    _ = (pathScale c v : ℂ) * (P.cumKraus v _ a * starRingEnd ℂ (P.cumKraus v _ b)) := by rw [hsq]

end FineGrainedLOCC

end LOCCInstrument

end Papers.arxiv_1904_10985
