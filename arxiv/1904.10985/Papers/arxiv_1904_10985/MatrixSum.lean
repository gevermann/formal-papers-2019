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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix sum factorization (`lem:matrix-sum`) and real dimension of Hermitian matrices

This module formalizes **Lemma 2 (`lem:matrix-sum`)** of Leung, Winter, and Yu
(`arXiv:1904.10985`), together with a counterexample and sharp dimensional characterization,
low-rank isometric factorization, and the real dimensions of Hermitian and trace-one Hermitian
matrix spaces.

## Formalization notes on Lemma 2 (`lem:matrix-sum`)

The source statement asks for matrices `C` of the same size as `X : Matrix m₁ n ℂ` and `D` of the
same size as `Y : Matrix m₂ n ℂ` such that `C * √(Xᴴ X + Yᴴ Y) = X`, `D * √(Xᴴ X + Yᴴ Y) = Y`,
and `Cᴴ C + Dᴴ D = 1`. The identity `Cᴴ C + Dᴴ D = 1` implies that the stacked matrix
`[C; D] : Matrix (m₁ ⊕ m₂) n ℂ` has orthonormal columns, which is possible if and only if
`Fintype.card n ≤ Fintype.card m₁ + Fintype.card m₂`.

- `matrix_sum_counterexample` proves that the literal statement without the dimension condition
  fails for `X = Y = 0 : Matrix (Fin 1) (Fin 3) ℂ`.
- `matrix_sum_factorization` proves the sharp repaired statement under
  `Fintype.card n ≤ Fintype.card m₁ + Fintype.card m₂`, and `matrix_sum_iff_card_le` shows
  this condition is both necessary and sufficient.
- `matrix_sum_support_factorization` proves the unconditional support-restricted version
  factoring through a space of dimension `r = rank (Xᴴ X + Yᴴ Y) ≤ min |n| (|m₁| + |m₂|)`,
  which applies to arbitrary Kraus operators in the first compression method even when output
  dimensions shrink below `|n| / 2`.
-/

public section

namespace Papers.arxiv_1904_10985

open scoped BigOperators MatrixOrder ComplexOrder
open Matrix Finset

/-! ### 1. Isometric factorization for equal Gram matrices -/

section GramFactorization

/-- If `A : Matrix m n ℂ` and `B : Matrix k n ℂ` have the same column Gram matrix
`Aᴴ * A = Bᴴ * B` and `|k| ≤ |m|`, then there is an isometry `V : Matrix m k ℂ` (`Vᴴ * V = 1`)
such that `V * B = A`. -/
theorem exists_isometry_mul_eq_of_conjTranspose_mul_eq {m k n : Type*}
    [Fintype m] [Fintype k] [Finite n] [DecidableEq k]
    (A : Matrix m n ℂ) (B : Matrix k n ℂ)
    (hgram : Aᴴ * A = Bᴴ * B) (hkm : Fintype.card k ≤ Fintype.card m) :
    ∃ V : Matrix m k ℂ, Vᴴ * V = 1 ∧ V * B = A := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hkm
  -- Embed `B` into `Matrix m n ℂ` by placing row `i : k` at row `e i : m` and zero elsewhere.
  let B' : Matrix m n ℂ := Matrix.of fun r j =>
    if h : ∃ i : k, e i = r then B h.choose j else 0
  have hB'_at : ∀ (i : k) (j : n), B' (e i) j = B i j := fun i j => by
    have h : ∃ i' : k, e i' = e i := ⟨i, rfl⟩
    have hc : h.choose = i := e.injective h.choose_spec
    simp only [B', Matrix.of_apply, h, ↓reduceDIte, hc]
  have hB'_zero : ∀ (r : m) (j : n), r ∉ Set.range e → B' r j = 0 := fun r j hr => by
    have h : ¬ ∃ i : k, e i = r := fun ⟨i, hi⟩ => hr ⟨i, hi⟩
    simp only [B', Matrix.of_apply, h, ↓reduceDIte]
  have hB'_gram : B'ᴴ * B' = Aᴴ * A := by
    rw [hgram]
    ext j₁ j₂
    simp only [Matrix.mul_apply, conjTranspose_apply]
    have hsub : (Finset.univ.image e : Finset m) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub fun r _ hr => by
      have hr' : r ∉ Set.range e := fun ⟨i, hi⟩ =>
        hr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      rw [hB'_zero r j₁ hr', hB'_zero r j₂ hr', star_zero, mul_zero]]
    rw [Finset.sum_image fun a _ b _ hab => e.injective hab]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB'_at, hB'_at]
  obtain ⟨U, hU, hUB⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq B' A hB'_gram
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  let V : Matrix m k ℂ := Matrix.of fun r i => U r (e i)
  refine ⟨V, ?_, ?_⟩
  · ext i₁ i₂
    have h1 := congrFun (congrFun hUU (e i₁)) (e i₂)
    simpa only [Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply,
      e.injective.eq_iff] using h1
  · ext r j
    have h1 := congrFun (congrFun hUB r) j
    simp only [Matrix.mul_apply, V, Matrix.of_apply] at h1 ⊢
    rw [← h1]
    have hsub : (Finset.univ.image e : Finset m) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub fun s _ hs => by
      have hs' : s ∉ Set.range e := fun ⟨i, hi⟩ =>
        hs (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      rw [hB'_zero s j hs', mul_zero]]
    rw [Finset.sum_image fun a _ b _ hab => e.injective hab]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB'_at]

/-- Any matrix `A : Matrix m n ℂ` factors as `A = V * B` where `B : Matrix (Fin r) n ℂ` with
`r ≤ Fintype.card n`, `r ≤ Fintype.card m`, and `V : Matrix m (Fin r) ℂ` is an isometry
(`Vᴴ * V = 1`). In particular, `Bᴴ * B = Aᴴ * A`. -/
theorem exists_rank_isometry_factorization {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    ∃ (r : ℕ) (V : Matrix m (Fin r) ℂ) (B : Matrix (Fin r) n ℂ),
      r ≤ Fintype.card n ∧ r ≤ Fintype.card m ∧
      Vᴴ * V = 1 ∧ V * B = A ∧ Bᴴ * B = Aᴴ * A := by
  classical
  let W : Submodule ℂ (EuclideanSpace ℂ m) := LinearMap.range A.toEuclideanLin
  let r : ℕ := Module.finrank ℂ W
  have hr_m : r ≤ Fintype.card m := by
    calc r = Module.finrank ℂ W := rfl
      _ ≤ Module.finrank ℂ (EuclideanSpace ℂ m) := Submodule.finrank_le W
      _ = Fintype.card m := finrank_euclideanSpace
  have hr_n : r ≤ Fintype.card n := by
    calc r = Module.finrank ℂ (LinearMap.range A.toEuclideanLin) := rfl
      _ ≤ Module.finrank ℂ (EuclideanSpace ℂ n) := LinearMap.finrank_range_le A.toEuclideanLin
      _ = Fintype.card n := finrank_euclideanSpace
  let bW : OrthonormalBasis (Fin r) ℂ W := stdOrthonormalBasis ℂ W
  let ιW : EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] EuclideanSpace ℂ m :=
    W.subtypeₗᵢ.comp bW.repr.symm.toLinearIsometry
  let V : Matrix m (Fin r) ℂ := Matrix.toEuclideanLin.symm ιW.toLinearMap
  have hV_iso : Vᴴ * V = 1 := Cslib.Quantum.matrix_isometry ιW
  have hV_lin : V.toEuclideanLin = ιW.toLinearMap := LinearEquiv.apply_symm_apply _ _
  let B : Matrix (Fin r) n ℂ := Vᴴ * A
  have hVB : V * B = A := by
    apply Matrix.toEuclideanLin.injective
    change Matrix.toLpLin 2 2 (V * (Vᴴ * A)) = A.toEuclideanLin
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    ext x : 1
    change V.toEuclideanLin (Vᴴ.toEuclideanLin (A.toEuclideanLin x)) = A.toEuclideanLin x
    have hmem : A.toEuclideanLin x ∈ W := LinearMap.mem_range_self _ x
    let w : W := ⟨A.toEuclideanLin x, hmem⟩
    have hcoeff : Vᴴ.toEuclideanLin (A.toEuclideanLin x) = bW.repr w := by
      have h1 : Vᴴ.toEuclideanLin = LinearMap.adjoint V.toEuclideanLin :=
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint V
      rw [h1]
      apply ext_inner_left ℂ
      intro u
      rw [LinearMap.adjoint_inner_right, hV_lin]
      change inner ℂ (W.subtypeₗᵢ (bW.repr.symm u)) (W.subtypeₗᵢ w) = inner ℂ u (bW.repr w)
      rw [W.subtypeₗᵢ.inner_map_map, ← bW.repr.symm.inner_map_map u (bW.repr w),
        LinearIsometryEquiv.symm_apply_apply]
    rw [hcoeff, hV_lin]
    simp [ιW, w]
  have hBB : Bᴴ * B = Aᴴ * A := by
    calc Bᴴ * B = (Vᴴ * A)ᴴ * (Vᴴ * A) := rfl
      _ = Aᴴ * (V * (Vᴴ * A)) := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hVB]
  exact ⟨r, V, B, hr_n, hr_m, hV_iso, hVB, hBB⟩

end GramFactorization

/-! ### 2. Lemma 2 (`lem:matrix-sum`): sharp version, counterexample, and support version -/

section MatrixSum

/-- Stacking `X : Matrix m₁ n ℂ` and `Y : Matrix m₂ n ℂ` vertically yields a Gram matrix
equal to `Xᴴ * X + Yᴴ * Y`. -/
private theorem sumElim_conjTranspose_mul_self {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] (X : Matrix m₁ n ℂ) (Y : Matrix m₂ n ℂ) :
    (Matrix.of (Sum.elim X Y))ᴴ * Matrix.of (Sum.elim X Y) = Xᴴ * X + Yᴴ * Y := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.add_apply,
    Fintype.sum_sum_type]
  rfl

/-- **Lemma 2 (`lem:matrix-sum`, sharp repaired form)**: for any matrices `X : Matrix m₁ n ℂ` and
`Y : Matrix m₂ n ℂ` of the same width `|n|` with `|n| ≤ |m₁| + |m₂|`, there exist
`C : Matrix m₁ n ℂ` and `D : Matrix m₂ n ℂ` such that `C * √(Xᴴ X + Yᴴ Y) = X`,
`D * √(Xᴴ X + Yᴴ Y) = Y`, and `Cᴴ C + Dᴴ D = 1`. -/
theorem matrix_sum_factorization {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq n]
    (X : Matrix m₁ n ℂ) (Y : Matrix m₂ n ℂ)
    (hdim : Fintype.card n ≤ Fintype.card m₁ + Fintype.card m₂) :
    ∃ (C : Matrix m₁ n ℂ) (D : Matrix m₂ n ℂ),
      C * CFC.sqrt (Xᴴ * X + Yᴴ * Y) = X ∧
      D * CFC.sqrt (Xᴴ * X + Yᴴ * Y) = Y ∧
      Cᴴ * C + Dᴴ * D = 1 := by
  let S : Matrix n n ℂ := Xᴴ * X + Yᴴ * Y
  have hS : S.PosSemidef :=
    (posSemidef_conjTranspose_mul_self X).add (posSemidef_conjTranspose_mul_self Y)
  let R : Matrix n n ℂ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hRR : Rᴴ * R = S := by
    rw [hR_psd.isHermitian.eq, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  let A : Matrix (m₁ ⊕ m₂) n ℂ := Matrix.of (Sum.elim X Y)
  have hgram : Aᴴ * A = Rᴴ * R := by
    rw [sumElim_conjTranspose_mul_self, hRR]
  have hcard : Fintype.card n ≤ Fintype.card (m₁ ⊕ m₂) := by
    simpa only [Fintype.card_sum] using hdim
  obtain ⟨V, hV_iso, hVR⟩ := exists_isometry_mul_eq_of_conjTranspose_mul_eq A R hgram hcard
  let C : Matrix m₁ n ℂ := Matrix.of fun i j => V (Sum.inl i) j
  let D : Matrix m₂ n ℂ := Matrix.of fun i j => V (Sum.inr i) j
  have hV_eq : V = Matrix.of (Sum.elim C D) := by
    ext r j; cases r <;> rfl
  refine ⟨C, D, ?_, ?_, ?_⟩
  · ext i j
    have h1 := congrFun (congrFun hVR (Sum.inl i)) j
    exact h1
  · ext i j
    have h1 := congrFun (congrFun hVR (Sum.inr i)) j
    exact h1
  · rw [← sumElim_conjTranspose_mul_self C D, ← hV_eq]
    exact hV_iso

/-- Square-matrix specialization of Lemma 2 (`lem:matrix-sum`): holds unconditionally for all
`X Y : Matrix n n ℂ`. -/
theorem matrix_sum_square {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) :
    ∃ (C D : Matrix n n ℂ),
      C * CFC.sqrt (Xᴴ * X + Yᴴ * Y) = X ∧
      D * CFC.sqrt (Xᴴ * X + Yᴴ * Y) = Y ∧
      Cᴴ * C + Dᴴ * D = 1 :=
  matrix_sum_factorization X Y (Nat.le_add_right _ _)

/-- Necessary condition for Lemma 2 (`lem:matrix-sum`): if `C : Matrix m₁ n ℂ` and
`D : Matrix m₂ n ℂ` satisfy `Cᴴ * C + Dᴴ * D = 1`, then `|n| ≤ |m₁| + |m₂|`. -/
theorem matrix_sum_card_le_of_isometry {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq n]
    {C : Matrix m₁ n ℂ} {D : Matrix m₂ n ℂ} (hCD : Cᴴ * C + Dᴴ * D = 1) :
    Fintype.card n ≤ Fintype.card m₁ + Fintype.card m₂ := by
  let V : Matrix (m₁ ⊕ m₂) n ℂ := Matrix.of (Sum.elim C D)
  have hVV : Vᴴ * V = 1 := by rw [sumElim_conjTranspose_mul_self, hCD]
  have hinj : Function.Injective (Matrix.mulVecLin V) := by
    intro u v huv
    have h1 : (Vᴴ * V) *ᵥ u = (Vᴴ * V) *ᵥ v := by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact congrArg (Matrix.mulVec Vᴴ) huv
    simpa only [hVV, one_mulVec] using h1
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi, Fintype.card_sum] using hle

/-- Exact necessary-and-sufficient dimensional characterization of Lemma 2 (`lem:matrix-sum`). -/
theorem matrix_sum_iff_card_le (m₁ m₂ n : Type*) [Fintype m₁] [Fintype m₂] [Fintype n]
    [DecidableEq n] :
    (∀ (X : Matrix m₁ n ℂ) (Y : Matrix m₂ n ℂ),
      ∃ (C : Matrix m₁ n ℂ) (D : Matrix m₂ n ℂ),
        C * CFC.sqrt (Xᴴ * X + Yᴴ * Y) = X ∧
        D * CFC.sqrt (Xᴴ * X + Yᴴ * Y) = Y ∧
        Cᴴ * C + Dᴴ * D = 1) ↔
      Fintype.card n ≤ Fintype.card m₁ + Fintype.card m₂ :=
  ⟨fun h => by
    obtain ⟨C, D, _, _, hCD⟩ := h 0 0
    exact matrix_sum_card_le_of_isometry hCD,
   fun hdim X Y => matrix_sum_factorization X Y hdim⟩

/-- **Counterexample to the unconditioned statement of Lemma 2 (`lem:matrix-sum`)**:
for `X = 0` and `Y = 0` of size `1 × 3`, there exist no `1 × 3` matrices `C, D` satisfying
`Cᴴ * C + Dᴴ * D = 1` (since `3 > 1 + 1`). -/
theorem matrix_sum_counterexample :
    ∃ (X Y : Matrix (Fin 1) (Fin 3) ℂ),
      ¬ ∃ (C D : Matrix (Fin 1) (Fin 3) ℂ),
        C * CFC.sqrt (Xᴴ * X + Yᴴ * Y) = X ∧
        D * CFC.sqrt (Xᴴ * X + Yᴴ * Y) = Y ∧
        Cᴴ * C + Dᴴ * D = 1 := by
  refine ⟨0, 0, ?_⟩
  rintro ⟨C, D, _, _, hCD⟩
  have hle := matrix_sum_card_le_of_isometry hCD
  simp at hle

/-- **Support-restricted Lemma 2 (`lem:matrix-sum`)**: for ANY matrices `X : Matrix m₁ n ℂ` and
`Y : Matrix m₂ n ℂ` (with no dimension restriction on `m₁, m₂, n`), there exist an intermediate
dimension `r ≤ min |n| (|m₁| + |m₂|)`, a matrix `B : Matrix (Fin r) n ℂ` with
`Bᴴ * B = Xᴴ * X + Yᴴ * Y`, and a binary measurement `(C, D)` on `ℂ^r` satisfying
`C * B = X`, `D * B = Y`, and `Cᴴ * C + Dᴴ * D = 1`. -/
theorem matrix_sum_support_factorization {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (X : Matrix m₁ n ℂ) (Y : Matrix m₂ n ℂ) :
    ∃ (r : ℕ) (B : Matrix (Fin r) n ℂ) (C : Matrix m₁ (Fin r) ℂ) (D : Matrix m₂ (Fin r) ℂ),
      r ≤ Fintype.card n ∧
      r ≤ Fintype.card m₁ + Fintype.card m₂ ∧
      Bᴴ * B = Xᴴ * X + Yᴴ * Y ∧
      C * B = X ∧
      D * B = Y ∧
      Cᴴ * C + Dᴴ * D = 1 := by
  let A : Matrix (m₁ ⊕ m₂) n ℂ := Matrix.of (Sum.elim X Y)
  obtain ⟨r, V, B, hr_n, hr_sum, hV_iso, hVB, hBB⟩ := exists_rank_isometry_factorization A
  let C : Matrix m₁ (Fin r) ℂ := Matrix.of fun i j => V (Sum.inl i) j
  let D : Matrix m₂ (Fin r) ℂ := Matrix.of fun i j => V (Sum.inr i) j
  have hV_eq : V = Matrix.of (Sum.elim C D) := by
    ext p j; cases p <;> rfl
  refine ⟨r, B, C, D, hr_n, by simpa only [Fintype.card_sum] using hr_sum, ?_, ?_, ?_, ?_⟩
  · rw [hBB, sumElim_conjTranspose_mul_self]
  · ext i j
    exact congrFun (congrFun hVB (Sum.inl i)) j
  · ext i j
    exact congrFun (congrFun hVB (Sum.inr i)) j
  · rw [← sumElim_conjTranspose_mul_self C D, ← hV_eq]
    exact hV_iso

end MatrixSum

/-! ### 3. Real dimension of Hermitian and trace-one Hermitian matrices -/

section HermitianDimension

/-- The real subspace of Hermitian `ι × ι` complex matrices. -/
def hermitianSubmodule (ι : Type*) : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {H : Matrix ι ι ℂ | H.IsHermitian}
  add_mem' ha hb := ha.add hb
  zero_mem' := isHermitian_zero
  smul_mem' c H hx := by
    change (c • H).IsHermitian
    rw [IsHermitian, conjTranspose_smul, star_trivial, hx.eq]

theorem mem_hermitianSubmodule_iff {ι : Type*} {H : Matrix ι ι ℂ} :
    H ∈ hermitianSubmodule ι ↔ H.IsHermitian :=
  Iff.rfl

/-- Real-linear isomorphism between Hermitian `n × n` complex matrices and `ℝ^{n × n}`:
on `i = j`, record `(H i i).re`; on `i < j`, record `(H i j).re`; on `j < i`, record
`(H j i).im`. -/
noncomputable def hermitianLinearEquiv (n : ℕ) :
    hermitianSubmodule (Fin n) ≃ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun H p :=
    if p.1 = p.2 then (H.1 p.1 p.1).re
    else if p.1 < p.2 then (H.1 p.1 p.2).re
    else (H.1 p.2 p.1).im
  map_add' H₁ H₂ := by
    ext ⟨i, j⟩
    simp only [Pi.add_apply, Submodule.coe_add, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c H := by
    ext ⟨i, j⟩
    simp only [Pi.smul_apply, Submodule.coe_smul, Matrix.smul_apply, Complex.real_smul,
      RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp [Complex.mul_re, Complex.mul_im]
  invFun f :=
    ⟨Matrix.of fun i j =>
      if i = j then (f (i, i) : ℂ)
      else if i < j then ⟨f (i, j), f (j, i)⟩
      else ⟨f (j, i), -f (i, j)⟩, by
      ext i j
      simp only [conjTranspose_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hlt : i < j
        · have hji : j ≠ i := Ne.symm hij
          have hjlt : ¬ j < i := not_lt.mpr hlt.le
          simp only [hij, hji, hlt, hjlt, ↓reduceIte, Complex.star_def]
          apply Complex.ext <;> simp
        · have hji : j ≠ i := Ne.symm hij
          have hjlt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hji
          simp only [hij, hji, hlt, hjlt, ↓reduceIte, Complex.star_def]
          apply Complex.ext <;> simp⟩
  left_inv H := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have him : (H.1 i i).im = 0 := by
        have h := congrFun (congrFun H.2.eq i) i
        simp only [conjTranspose_apply, Complex.star_def] at h
        have h' := congrArg Complex.im h
        simp only [Complex.conj_im] at h'
        linarith
      exact Complex.ext rfl (by simp [him])
    · by_cases hlt : i < j
      · have hji : j ≠ i := Ne.symm hij
        have hjlt : ¬ j < i := not_lt.mpr hlt.le
        simp only [hij, hji, hlt, hjlt, ↓reduceIte]
      · have hji : j ≠ i := Ne.symm hij
        have hjlt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hji
        simp only [hij, hji, hlt, hjlt, ↓reduceIte]
        have h := congrFun (congrFun H.2.eq i) j
        simp only [conjTranspose_apply, Complex.star_def] at h
        rw [← h]
        exact Complex.ext rfl (by simp)
  right_inv f := by
    ext ⟨i, j⟩
    simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hlt : i < j
      · simp [hij, hlt]
      · have hji : j ≠ i := Ne.symm hij
        have hjlt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hji
        simp [hij, hji, hlt, hjlt]

/-- The real space of Hermitian `ι × ι` complex matrices has real dimension `|ι|^2`. -/
theorem finrank_hermitianSubmodule (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (hermitianSubmodule ι) = (Fintype.card ι) ^ 2 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eqv : hermitianSubmodule ι ≃ₗ[ℝ] hermitianSubmodule (Fin (Fintype.card ι)) :=
    { toFun := fun H => ⟨H.1.submatrix e.symm e.symm, H.2.submatrix e.symm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun H => ⟨H.1.submatrix e e, H.2.submatrix e⟩
      left_inv := fun H => by apply Subtype.ext; ext i j; simp
      right_inv := fun H => by apply Subtype.ext; ext i j; simp }
  rw [(eqv.trans (hermitianLinearEquiv (Fintype.card ι))).finrank_eq]
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]

/-- Real trace functional on Hermitian matrices: `H ↦ (H.trace).re`. -/
def realTraceLinearMap (ι : Type*) [Fintype ι] : Matrix ι ι ℂ →ₗ[ℝ] ℝ where
  toFun A := A.trace.re
  map_add' A B := by simp [Matrix.trace_add]
  map_smul' c A := by simp [Matrix.trace_smul]

/-- For a Hermitian matrix `H`, its trace is real: `(H.trace.re : ℂ) = H.trace`. -/
theorem IsHermitian.ofReal_re_trace {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) : (H.trace.re : ℂ) = H.trace := by
  have him : H.trace.im = 0 := by
    have h := congrArg Matrix.trace hH.eq
    rw [Matrix.trace_conjTranspose, Complex.star_def] at h
    have hi := congrArg Complex.im h
    simp only [Complex.conj_im] at hi
    linarith
  exact Complex.ext rfl (by simp [him])

/-- The real subspace of traceless Hermitian `ι × ι` complex matrices. -/
def tracelessHermitianSubmodule (ι : Type*) [Fintype ι] : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {H : Matrix ι ι ℂ | H.IsHermitian ∧ H.trace = 0}
  add_mem' ha hb := ⟨ha.1.add hb.1, by rw [Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨isHermitian_zero, Matrix.trace_zero ι ℂ⟩
  smul_mem' c H hx := ⟨(hermitianSubmodule ι).smul_mem c hx.1, by
    rw [Matrix.trace_smul, hx.2, smul_zero]⟩

/-- For any nonempty finite index type `ι`, the real space of traceless Hermitian matrices
has dimension `|ι|^2 - 1`. -/
theorem finrank_tracelessHermitianSubmodule (ι : Type*) [Fintype ι] [Nonempty ι] :
    Module.finrank ℝ (tracelessHermitianSubmodule ι) = (Fintype.card ι) ^ 2 - 1 := by
  classical
  let φ : hermitianSubmodule ι →ₗ[ℝ] ℝ := (realTraceLinearMap ι).comp (hermitianSubmodule ι).subtype
  have hsurj : Function.Surjective φ := by
    intro r
    let i0 : ι := Classical.arbitrary ι
    let H : Matrix ι ι ℂ := Matrix.single i0 i0 (r : ℂ)
    have hH : H.IsHermitian := by
      rw [IsHermitian, conjTranspose_single, Complex.star_def, Complex.conj_ofReal]
    refine ⟨⟨H, hH⟩, ?_⟩
    simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype, realTraceLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk, H, Matrix.trace_single_eq_same, Complex.ofReal_re]
  have hker_eq : LinearMap.ker φ =
      (tracelessHermitianSubmodule ι).comap (hermitianSubmodule ι).subtype := by
    ext ⟨H, hH⟩
    have hH' : H.IsHermitian := hH
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.coe_subtype,
      realTraceLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_comap,
      tracelessHermitianSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq]
    refine ⟨fun hr => ⟨hH', by rw [← IsHermitian.ofReal_re_trace hH', hr, Complex.ofReal_zero]⟩,
      fun ⟨_, ht⟩ => by rw [ht, Complex.zero_re]⟩
  have hle : tracelessHermitianSubmodule ι ≤ hermitianSubmodule ι := fun _ h => h.1
  have hfin_ker : Module.finrank ℝ (LinearMap.ker φ) =
      Module.finrank ℝ (tracelessHermitianSubmodule ι) := by
    rw [hker_eq]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    hfin_ker, finrank_hermitianSubmodule] at hrn
  omega

/-- The affine subspace of trace-one Hermitian `ι × ι` complex matrices (containing all density
matrices), whose direction is `tracelessHermitianSubmodule ι` of real dimension `|ι|^2 - 1`. -/
noncomputable def traceOneHermitianAffine (ι : Type*) [Fintype ι] :
    AffineSubspace ℝ (Matrix ι ι ℂ) where
  carrier := {H : Matrix ι ι ℂ | H.IsHermitian ∧ H.trace = 1}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    refine ⟨?_, ?_⟩
    · change (c • (p₁ - p₂) + p₃).IsHermitian
      exact ((hermitianSubmodule ι).smul_mem c (hp₁.1.sub hp₂.1)).add hp₃.1
    · change (c • (p₁ - p₂) + p₃).trace = 1
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, hp₁.2, hp₂.2, hp₃.2,
        sub_self, smul_zero, zero_add]

theorem mem_traceOneHermitianAffine_iff {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} :
    H ∈ traceOneHermitianAffine ι ↔ H.IsHermitian ∧ H.trace = 1 :=
  Iff.rfl

/-- The direction of `traceOneHermitianAffine ι` is `tracelessHermitianSubmodule ι`. -/
theorem direction_traceOneHermitianAffine (ι : Type*) [Fintype ι] [Nonempty ι] :
    (traceOneHermitianAffine ι).direction = tracelessHermitianSubmodule ι := by
  classical
  let i0 : ι := Classical.arbitrary ι
  let E0 : Matrix ι ι ℂ := Matrix.single i0 i0 1
  have hE0 : E0 ∈ traceOneHermitianAffine ι := by
    refine ⟨?_, by simp [E0]⟩
    rw [IsHermitian, conjTranspose_single, star_one]
  ext H
  rw [← AffineSubspace.vadd_mem_iff_mem_direction _ hE0]
  change (H + E0 ∈ traceOneHermitianAffine ι) ↔ H ∈ tracelessHermitianSubmodule ι
  rw [mem_traceOneHermitianAffine_iff]
  constructor
  · rintro ⟨hHE, htr⟩
    refine ⟨by simpa only [add_sub_cancel_right] using hHE.sub hE0.1, ?_⟩
    rw [Matrix.trace_add, hE0.2] at htr
    exact add_right_cancel (htr.trans (zero_add 1).symm)
  · rintro ⟨hH, htr⟩
    exact ⟨hH.add hE0.1, by rw [Matrix.trace_add, htr, hE0.2, zero_add]⟩

/-- The affine subspace of trace-one Hermitian matrices has real dimension `|ι|^2 - 1`. -/
theorem finrank_direction_traceOneHermitianAffine (ι : Type*) [Fintype ι] [Nonempty ι] :
    Module.finrank ℝ (traceOneHermitianAffine ι).direction = (Fintype.card ι) ^ 2 - 1 := by
  rw [direction_traceOneHermitianAffine, finrank_tracelessHermitianSubmodule]

end HermitianDimension

end Papers.arxiv_1904_10985
