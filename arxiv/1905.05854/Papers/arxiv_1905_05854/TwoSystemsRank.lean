module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Jokić, Ivica Nakić, "On Structured
   Lyapunov Functions and Dissipativity in Interconnected LTI Systems", arXiv:1905.05854 (v1),
   https://arxiv.org/abs/1905.05854v1, DOI: https://doi.org/10.1109/TAC.2019.2915751. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_05854.Defs
public import Papers.arxiv_1905_05854.TwoSystems

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Rank-Relaxation of Two-System Dissipativity Separation (`D₁ = 0`, `D₂ = 0`)

This module formalizes the orthogonal rank-factorization reduction, the neutral supply-function
extension construction, and the rank-relaxed open and autonomous two-system separation theorems
(when `D₁ = 0` and `D₂ = 0`, without requiring full row rank of `C₁` and `C₂`) from Andrej Jokić
and Ivica Nakić, *On Structured Lyapunov Functions and Dissipativity in Interconnected LTI
Systems* (`arXiv:1905.05854v1`), under standard Lean axioms:

- **Orthogonal rank factorization (`exists_orthogonal_rank_factorization`)**: Decomposes any real
  matrix `C : Matrix ι_w ι_x ℝ` uniformly across all ranks (including zero and full rank) via
  orthonormal bases of `range C` and `(range C)ᗮ` into `C = U * C_tilde` with surjective
  `C_tilde.mulVec`.
- **Reduced-port two-port LTI systems (`reduceTwoPortLTI`, `interconnectTwo_reduceTwoPortLTI`)**:
  Projects the interconnection ports onto the active ranges without altering the closed-loop
  interconnection when `D₁ = 0` and `D₂ = 0`.
- **Neutral supply extension (`extend_neutral_supplies_of_rank_factorization`)**: Lifts
  interconnection-neutral quadratic supply functions from the reduced full-row-rank systems back
  to the original systems via orthogonal block extensions with sufficiently large regularization
  gains `γ_Q, γ_R`, preserving both strict dissipativity and output nonpositivity.
- **Rank-relaxed separation (`proposition_rank_open`, `proposition_rank_auto`)**: Proves the open
  and autonomous two-system separation results for `D₁ = 0`, `D₂ = 0` with arbitrary output
  matrices `C₁`, `C₂`.
-/

public section

open Matrix

namespace Papers.arxiv_1905_05854

/-! ### 1. Private Matrix and Quadratic-Form Helpers -/

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma sum_elim_ne_zero_iff {α β : Type*} (x : α → ℝ) (y : β → ℝ) :
    Sum.elim x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  rw [ne_eq, ← not_and_or]
  refine not_congr ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · ext a; simpa using congrFun h (Sum.inl a)
  · ext b; simpa using congrFun h (Sum.inr b)
  · ext z; cases z <;> simp [hx, hy]

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    dotProduct_comm]

private lemma dotProduct_symm_mulVec {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (u v : n → ℝ) : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

private lemma quadForm_conj_right {m n : Type*} [Fintype m] [Fintype n]
    (U : Matrix m n ℝ) (W : Matrix n n ℝ) (v : m → ℝ) :
    v ⬝ᵥ ((U * W * Uᵀ) *ᵥ v) = (Uᵀ *ᵥ v) ⬝ᵥ (W *ᵥ (Uᵀ *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← dotProduct_transpose_mulVec, dotProduct_comm]

private lemma isSymm_conj_right {m n : Type*} [Fintype n]
    (U : Matrix m n ℝ) {W : Matrix n n ℝ} (hW : W.IsSymm) : (U * W * Uᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hW.eq, Matrix.mul_assoc]

private lemma isSymm_conj_left {m n : Type*} [Fintype m]
    (M : Matrix m n ℝ) {W : Matrix m m ℝ} (hW : W.IsSymm) : (Mᵀ * W * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hW.eq, Matrix.mul_assoc]

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg v) fun h0 ↦ hv <| funext fun i ↦
    mul_self_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_self_nonneg (v j)).mp h0.symm i (Finset.mem_univ i)

private lemma quadForm_le_sum_abs_mul_dotProduct {β : Type*} [Fintype β]
    (N : Matrix β β ℝ) (b : β → ℝ) :
    b ⬝ᵥ (N *ᵥ b) ≤ (∑ i : β, ∑ j : β, |N i j|) * (b ⬝ᵥ b) := by
  have hL : b ⬝ᵥ (N *ᵥ b) = ∑ i : β, ∑ j : β, b i * (N i j * b j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hR : (∑ i : β, ∑ j : β, |N i j|) * (b ⬝ᵥ b) =
      ∑ i : β, ∑ j : β, |N i j| * (b ⬝ᵥ b) := by
    simp only [Finset.sum_mul]
  rw [hL, hR]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hbi : b i * b i ≤ b ⬝ᵥ b :=
    Finset.single_le_sum (f := fun k ↦ b k * b k) (fun k _ ↦ mul_self_nonneg (b k))
      (Finset.mem_univ i)
  have hbj : b j * b j ≤ b ⬝ᵥ b :=
    Finset.single_le_sum (f := fun k ↦ b k * b k) (fun k _ ↦ mul_self_nonneg (b k))
      (Finset.mem_univ j)
  have hab : |b i| * |b j| ≤ b ⬝ᵥ b := by
    have hsq : 0 ≤ (|b i| - |b j|) ^ 2 := sq_nonneg _
    have h1 : |b i| * |b i| = b i * b i := by rw [← sq, sq_abs, sq]
    have h2 : |b j| * |b j| = b j * b j := by rw [← sq, sq_abs, sq]
    nlinarith
  calc b i * (N i j * b j) ≤ |b i * (N i j * b j)| := le_abs_self _
    _ = |N i j| * (|b i| * |b j|) := by rw [abs_mul, abs_mul]; ring
    _ ≤ |N i j| * (b ⬝ᵥ b) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)

private lemma quadForm_schur_pos_of_large_gamma {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] {A : Matrix α α ℝ} (hA : A.PosDef) (L : Matrix α β ℝ)
    {γ : ℝ} (hγ : ∑ i : β, ∑ j : β, |(Lᵀ * A⁻¹ * L) i j| < γ)
    (ξ : α → ℝ) (b : β → ℝ) (hne : ξ ≠ 0 ∨ b ≠ 0) :
    0 < ξ ⬝ᵥ (A *ᵥ ξ) + 2 * (ξ ⬝ᵥ (L *ᵥ b)) + γ * (b ⬝ᵥ b) := by
  have hAsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.1 hA.1
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit
  let u : α → ℝ := A⁻¹ *ᵥ (L *ᵥ b)
  have hAu : A *ᵥ u = L *ᵥ b := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mulVec]
  have huAξ : u ⬝ᵥ (A *ᵥ ξ) = ξ ⬝ᵥ (L *ᵥ b) := by
    rw [dotProduct_symm_mulVec hAsymm, hAu]
  have huAu : u ⬝ᵥ (A *ᵥ u) = b ⬝ᵥ ((Lᵀ * A⁻¹ * L) *ᵥ b) := by
    rw [hAu, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← dotProduct_transpose_mulVec, dotProduct_comm]
  have hsq : ξ ⬝ᵥ (A *ᵥ ξ) + 2 * (ξ ⬝ᵥ (L *ᵥ b)) + γ * (b ⬝ᵥ b) =
      (ξ + u) ⬝ᵥ (A *ᵥ (ξ + u)) + (γ * (b ⬝ᵥ b) - b ⬝ᵥ ((Lᵀ * A⁻¹ * L) *ᵥ b)) := by
    have hexp : (ξ + u) ⬝ᵥ (A *ᵥ (ξ + u)) =
        ξ ⬝ᵥ (A *ᵥ ξ) + ξ ⬝ᵥ (A *ᵥ u) + u ⬝ᵥ (A *ᵥ ξ) + u ⬝ᵥ (A *ᵥ u) := by
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]; ring
    rw [hexp, huAξ, huAu, hAu]; ring
  rw [hsq]
  have hfirst_nonneg : 0 ≤ (ξ + u) ⬝ᵥ (A *ᵥ (ξ + u)) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (ξ + u)
  by_cases hb : b = 0
  · subst hb
    have hξ : ξ ≠ 0 := hne.elim id fun h ↦ False.elim (h rfl)
    have hu0 : u = 0 := by simp [u]
    rw [hu0, add_zero, dotProduct_zero, mul_zero, Matrix.mulVec_zero, dotProduct_zero, sub_zero,
      add_zero]
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hξ
  · have hbpos : 0 < b ⬝ᵥ b := dotProduct_self_pos_of_ne_zero hb
    have hbound := quadForm_le_sum_abs_mul_dotProduct (Lᵀ * A⁻¹ * L) b
    have hsec : 0 < γ * (b ⬝ᵥ b) - b ⬝ᵥ ((Lᵀ * A⁻¹ * L) *ᵥ b) := by
      have hmul : (∑ i : β, ∑ j : β, |(Lᵀ * A⁻¹ * L) i j|) * (b ⬝ᵥ b) < γ * (b ⬝ᵥ b) :=
        mul_lt_mul_of_pos_right hγ hbpos
      linarith
    linarith

private lemma smul_one_sub_posSemidef_of_sum_abs_le {β : Type*} [Fintype β] [DecidableEq β]
    {M : Matrix β β ℝ} (hM : M.IsSymm) {γ : ℝ} (hγ : ∑ i : β, ∑ j : β, |M i j| ≤ γ) :
    (γ • (1 : Matrix β β ℝ) - M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.2 ((Matrix.isSymm_one.smul γ).sub hM)) fun b ↦ ?_
  have hbound := quadForm_le_sum_abs_mul_dotProduct M b
  have hmul : (∑ i : β, ∑ j : β, |M i j|) * (b ⬝ᵥ b) ≤ γ * (b ⬝ᵥ b) :=
    mul_le_mul_of_nonneg_right hγ (dotProduct_self_nonneg b)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

/-! ### 2. Orthogonal Rank Factorization and Reduced Two-Port LTI Systems -/

/-- Orthogonal rank factorization of a real matrix `C : Matrix ι_w ι_x ℝ`.

Decomposing `EuclideanSpace ℝ ι_w` into `range C` (dimension `r`) and `(range C)ᗮ`
(dimension `k`) via orthonormal bases yields isometric matrices `U : Matrix ι_w (Fin r) ℝ` and
`U_perp : Matrix ι_w (Fin k) ℝ` satisfying `Uᵀ * U = 1`, `U_perpᵀ * U_perp = 1`,
`Uᵀ * U_perp = 0`, `U * Uᵀ + U_perp * U_perpᵀ = 1`, and `C = U * C_tilde` with surjective
`C_tilde.mulVec`, uniformly across all ranks `0 ≤ r ≤ card ι_w`. -/
theorem exists_orthogonal_rank_factorization
    {ι_x ι_w : Type*} [Fintype ι_x] [Fintype ι_w] [DecidableEq ι_w]
    (C : Matrix ι_w ι_x ℝ) :
    ∃ (r k : ℕ) (U : Matrix ι_w (Fin r) ℝ) (U_perp : Matrix ι_w (Fin k) ℝ)
      (C_tilde : Matrix (Fin r) ι_x ℝ),
      Uᵀ * U = 1 ∧
      U_perpᵀ * U_perp = 1 ∧
      Uᵀ * U_perp = 0 ∧
      U * Uᵀ + U_perp * U_perpᵀ = 1 ∧
      C = U * C_tilde ∧
      Function.Surjective C_tilde.mulVec := by
  classical
  let f : (ι_x → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι_w :=
    (WithLp.linearEquiv 2 ℝ (ι_w → ℝ)).symm.toLinearMap.comp C.mulVecLin
  let R : Submodule ℝ (EuclideanSpace ℝ ι_w) := LinearMap.range f
  let r : ℕ := Module.finrank ℝ R
  let k : ℕ := Module.finrank ℝ Rᗮ
  let b₁ : OrthonormalBasis (Fin r) ℝ R := stdOrthonormalBasis ℝ R
  let b₂ : OrthonormalBasis (Fin k) ℝ Rᗮ := stdOrthonormalBasis ℝ Rᗮ
  let U : Matrix ι_w (Fin r) ℝ := Matrix.of fun i j ↦ (b₁ j : EuclideanSpace ℝ ι_w).ofLp i
  let U_perp : Matrix ι_w (Fin k) ℝ := Matrix.of fun i j ↦ (b₂ j : EuclideanSpace ℝ ι_w).ofLp i
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    have horth := (orthonormal_iff_ite.mp b₁.orthonormal) i j
    have hinner : inner ℝ (b₁ i) (b₁ j) = ∑ p : ι_w, U p i * U p j := by
      rw [Submodule.coe_inner]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, U, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner] at horth
    simpa [Matrix.mul_apply, Matrix.one_apply] using horth
  have hUptUp : U_perpᵀ * U_perp = 1 := by
    ext i j
    have horth := (orthonormal_iff_ite.mp b₂.orthonormal) i j
    have hinner : inner ℝ (b₂ i) (b₂ j) = ∑ p : ι_w, U_perp p i * U_perp p j := by
      rw [Submodule.coe_inner]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, U_perp, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner] at horth
    simpa [Matrix.mul_apply, Matrix.one_apply] using horth
  have hUtUp : Uᵀ * U_perp = 0 := by
    ext i j
    have horth : inner ℝ (b₁ i : EuclideanSpace ℝ ι_w) (b₂ j : EuclideanSpace ℝ ι_w) = 0 :=
      (Submodule.mem_orthogonal R _).mp (b₂ j).property
        (b₁ i : EuclideanSpace ℝ ι_w) (b₁ i).property
    have hinner : inner ℝ (b₁ i : EuclideanSpace ℝ ι_w) (b₂ j : EuclideanSpace ℝ ι_w) =
        ∑ p : ι_w, U p i * U_perp p j := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, U, U_perp, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner] at horth
    simpa [Matrix.mul_apply] using horth
  have hUptU : U_perpᵀ * U = 0 := by
    calc U_perpᵀ * U = (Uᵀ * U_perp)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := by rw [hUtUp, Matrix.transpose_zero]
  have hcomp_vec : ∀ x : ι_w → ℝ, U *ᵥ (Uᵀ *ᵥ x) + U_perp *ᵥ (U_perpᵀ *ᵥ x) = x := by
    intro x
    let rem : ι_w → ℝ := x - U *ᵥ (Uᵀ *ᵥ x) - U_perp *ᵥ (U_perpᵀ *ᵥ x)
    have hUt_rem : Uᵀ *ᵥ rem = 0 := by
      dsimp [rem]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, hUtUp, Matrix.zero_mulVec, sub_self, zero_sub, neg_zero]
    have hUpt_rem : U_perpᵀ *ᵥ rem = 0 := by
      dsimp [rem]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hUptU, Matrix.zero_mulVec,
        sub_zero, Matrix.mulVec_mulVec, hUptUp, Matrix.one_mulVec, sub_self]
    let urem : EuclideanSpace ℝ ι_w := WithLp.toLp 2 rem
    have hurem_Rorth : urem ∈ Rᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      have hv_eq : v = ∑ j : Fin r, b₁.repr ⟨v, hv⟩ j • (b₁ j : EuclideanSpace ℝ ι_w) := by
        simpa using congrArg Subtype.val ((b₁.sum_repr ⟨v, hv⟩).symm)
      rw [hv_eq, sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hinner : inner ℝ (b₁ j : EuclideanSpace ℝ ι_w) urem = (Uᵀ *ᵥ rem) j := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, urem, U, Matrix.mulVec,
          dotProduct, Matrix.transpose_apply, Matrix.of_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [inner_smul_left, hinner, hUt_rem, Pi.zero_apply, mul_zero]
    have hurem_Rorth2 : urem ∈ (Rᗮ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      have hv_eq : v = ∑ j : Fin k, b₂.repr ⟨v, hv⟩ j • (b₂ j : EuclideanSpace ℝ ι_w) := by
        simpa using congrArg Subtype.val ((b₂.sum_repr ⟨v, hv⟩).symm)
      rw [hv_eq, sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hinner : inner ℝ (b₂ j : EuclideanSpace ℝ ι_w) urem = (U_perpᵀ *ᵥ rem) j := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, urem, U_perp,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [inner_smul_left, hinner, hUpt_rem, Pi.zero_apply, mul_zero]
    have hurem_zero : urem = 0 :=
      (Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint Rᗮ)) urem hurem_Rorth hurem_Rorth2
    have hrem_zero : rem = 0 := by ext i; exact congrFun (congrArg WithLp.ofLp hurem_zero) i
    ext i
    have hi := congrFun hrem_zero i
    simp only [rem, Pi.sub_apply, Pi.zero_apply, Pi.add_apply] at hi ⊢
    linarith
  have hcomp : U * Uᵀ + U_perp * U_perpᵀ = 1 := by
    ext i j
    have hcol := congrFun (hcomp_vec (Pi.single j (1 : ℝ))) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
      Matrix.mulVec_single_one] at hcol
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hcol
  have hUptC : U_perpᵀ * C = 0 := by
    ext a j
    have hcol_mem : f (Pi.single j (1 : ℝ)) ∈ R := LinearMap.mem_range_self f _
    have horth : inner ℝ (f (Pi.single j (1 : ℝ))) (b₂ a : EuclideanSpace ℝ ι_w) = 0 :=
      (Submodule.mem_orthogonal R _).mp (b₂ a).property _ hcol_mem
    have hinner : inner ℝ (f (Pi.single j (1 : ℝ))) (b₂ a : EuclideanSpace ℝ ι_w) =
        (U_perpᵀ * C) a j := by
      have hf : (f (Pi.single j (1 : ℝ))).ofLp = C.col j := by
        simp [f]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hf, Matrix.col_apply,
        Matrix.mul_apply, Matrix.transpose_apply, U_perp, Matrix.of_apply]
    rw [← hinner, horth, Matrix.zero_apply]
  let C_tilde : Matrix (Fin r) ι_x ℝ := Uᵀ * C
  have hC_eq : C = U * C_tilde := by
    calc C = (U * Uᵀ + U_perp * U_perpᵀ) * C := by rw [hcomp, Matrix.one_mul]
      _ = U * (Uᵀ * C) + U_perp * (U_perpᵀ * C) := by
        rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = U * C_tilde := by rw [hUptC, Matrix.mul_zero, add_zero]
  have hC_surj : Function.Surjective C_tilde.mulVec := by
    intro y
    let v : R := ∑ j : Fin r, y j • b₁ j
    obtain ⟨x, hx⟩ : (v : EuclideanSpace ℝ ι_w) ∈ LinearMap.range f := v.property
    refine ⟨x, ?_⟩
    have hCx : C *ᵥ x = U *ᵥ y := by
      ext i
      have hfx : (f x).ofLp = C *ᵥ x := by simp [f]
      have hi : (C *ᵥ x) i = (v : EuclideanSpace ℝ ι_w).ofLp i := by
        rw [← hfx, hx]
      rw [hi]
      simp only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        U, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    calc C_tilde *ᵥ x = Uᵀ *ᵥ (C *ᵥ x) := by dsimp [C_tilde]; rw [Matrix.mulVec_mulVec]
      _ = Uᵀ *ᵥ (U *ᵥ y) := by rw [hCx]
      _ = (Uᵀ * U) *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = y := by rw [hUtU, Matrix.one_mulVec]
  exact ⟨r, k, U, U_perp, C_tilde, hUtU, hUptUp, hUtUp, hcomp, hC_eq, hC_surj⟩

/-- Reduced-port two-port LTI system obtained by projecting the interconnection input through
`U_in` and replacing the interconnection output matrix with `C_tilde` (with zero feed-through
`D = 0`). -/
def reduceTwoPortLTI {ι_x ι_v ι_w ι_d ι_z ι_v' ι_w' : Type*} [Fintype ι_v]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z)
    (U_in : Matrix ι_v ι_v' ℝ) (C_tilde : Matrix ι_w' ι_x ℝ) :
    TwoPortLTI ι_x ι_v' ι_w' ι_d ι_z :=
  ⟨G.A, G.B * U_in, G.E, C_tilde, 0, G.F, G.K * U_in, G.L⟩

@[simp] theorem reduceTwoPortLTI_A {ι_x ι_v ι_w ι_d ι_z ι_v' ι_w' : Type*} [Fintype ι_v]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) (U_in : Matrix ι_v ι_v' ℝ)
    (C_tilde : Matrix ι_w' ι_x ℝ) : (reduceTwoPortLTI G U_in C_tilde).A = G.A := by rfl

@[simp] theorem reduceTwoPortLTI_B {ι_x ι_v ι_w ι_d ι_z ι_v' ι_w' : Type*} [Fintype ι_v]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) (U_in : Matrix ι_v ι_v' ℝ)
    (C_tilde : Matrix ι_w' ι_x ℝ) : (reduceTwoPortLTI G U_in C_tilde).B = G.B * U_in := by rfl

@[simp] theorem reduceTwoPortLTI_E {ι_x ι_v ι_w ι_d ι_z ι_v' ι_w' : Type*} [Fintype ι_v]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) (U_in : Matrix ι_v ι_v' ℝ)
    (C_tilde : Matrix ι_w' ι_x ℝ) : (reduceTwoPortLTI G U_in C_tilde).E = G.E := by rfl

@[simp] theorem reduceTwoPortLTI_C {ι_x ι_v ι_w ι_d ι_z ι_v' ι_w' : Type*} [Fintype ι_v]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) (U_in : Matrix ι_v ι_v' ℝ)
    (C_tilde : Matrix ι_w' ι_x ℝ) : (reduceTwoPortLTI G U_in C_tilde).C = C_tilde := by rfl

@[simp] theorem reduceTwoPortLTI_D {ι_x ι_v ι_w ι_d ι_z ι_v' ι_w' : Type*} [Fintype ι_v]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) (U_in : Matrix ι_v ι_v' ℝ)
    (C_tilde : Matrix ι_w' ι_x ℝ) : (reduceTwoPortLTI G U_in C_tilde).D = 0 := by rfl

@[simp] theorem reduceTwoPortLTI_F {ι_x ι_v ι_w ι_d ι_z ι_v' ι_w' : Type*} [Fintype ι_v]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) (U_in : Matrix ι_v ι_v' ℝ)
    (C_tilde : Matrix ι_w' ι_x ℝ) : (reduceTwoPortLTI G U_in C_tilde).F = G.F := by rfl

@[simp] theorem reduceTwoPortLTI_K {ι_x ι_v ι_w ι_d ι_z ι_v' ι_w' : Type*} [Fintype ι_v]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) (U_in : Matrix ι_v ι_v' ℝ)
    (C_tilde : Matrix ι_w' ι_x ℝ) : (reduceTwoPortLTI G U_in C_tilde).K = G.K * U_in := by rfl

@[simp] theorem reduceTwoPortLTI_L {ι_x ι_v ι_w ι_d ι_z ι_v' ι_w' : Type*} [Fintype ι_v]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) (U_in : Matrix ι_v ι_v' ℝ)
    (C_tilde : Matrix ι_w' ι_x ℝ) : (reduceTwoPortLTI G U_in C_tilde).L = G.L := by rfl

/-- When `G₁.D = 0` and `G₂.D = 0`, factorizations `G₁.C = U₁ * C₁_tilde` and
`G₂.C = U₂ * C₂_tilde` leave the interconnected closed-loop system `interconnectTwo` unchanged. -/
theorem interconnectTwo_reduceTwoPortLTI
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 ι_r1 ι_r2 : Type*}
    [Fintype ι_w1] [Fintype ι_w2] [Fintype ι_r1] [Fintype ι_r2]
    [DecidableEq ι_w1] [DecidableEq ι_w2] [DecidableEq ι_r1] [DecidableEq ι_r2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (U₁ : Matrix ι_w1 ι_r1 ℝ) (U₂ : Matrix ι_w2 ι_r2 ℝ)
    (C₁_tilde : Matrix ι_r1 ι_x1 ℝ) (C₂_tilde : Matrix ι_r2 ι_x2 ℝ)
    (hC₁ : G₁.C = U₁ * C₁_tilde) (hC₂ : G₂.C = U₂ * C₂_tilde) :
    interconnectTwo (reduceTwoPortLTI G₁ U₂ C₁_tilde) (reduceTwoPortLTI G₂ U₁ C₂_tilde) =
      interconnectTwo G₁ G₂ := by
  have h1 := interconnectTwo_of_zero_D (G₁ := G₁) (G₂ := G₂) hD₁ hD₂
  have h2 := interconnectTwo_of_zero_D
    (G₁ := reduceTwoPortLTI G₁ U₂ C₁_tilde) (G₂ := reduceTwoPortLTI G₂ U₁ C₂_tilde) rfl rfl
  ext i j
  · rw [h1.1, h2.1]
    simp only [reduceTwoPortLTI_A, reduceTwoPortLTI_B, reduceTwoPortLTI_C,
      Matrix.mul_assoc, ← hC₁, ← hC₂]
  · simp [interconnectTwo_B]
  · rw [h1.2, h2.2]
    simp only [reduceTwoPortLTI_F, reduceTwoPortLTI_K, reduceTwoPortLTI_C,
      Matrix.mul_assoc, ← hC₁, ← hC₂]
  · simp [interconnectTwo_D]

/-! ### 3. Single-System Supply Extension and Neutral Pair Lifting -/

private def singleExtendedSupply
    {ι_x ι_v ι_w ι_d ι_z ι_rv ι_kv ι_rw ι_kw : Type*}
    [Fintype ι_v] [Fintype ι_z]
    [Fintype ι_rv] [Fintype ι_kv] [Fintype ι_rw] [Fintype ι_kw]
    [DecidableEq ι_kv]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z)
    (U_in : Matrix ι_v ι_rv ℝ) (U_in_perp : Matrix ι_v ι_kv ℝ)
    (U_out : Matrix ι_w ι_rw ℝ) (U_out_perp : Matrix ι_w ι_kw ℝ)
    (s_tilde : QuadraticSupply ι_rv ι_rw) (s_ext : QuadraticSupply ι_d ι_z)
    (γ : ℝ) (R_perp : Matrix ι_kw ι_kw ℝ) (hRp : R_perp.IsSymm) :
    QuadraticSupply ι_v ι_w where
  Q := U_in * s_tilde.Q * U_inᵀ +
    U_in_perp * (γ • (1 : Matrix ι_kv ι_kv ℝ) -
      (G.K * U_in_perp)ᵀ * s_ext.R * (G.K * U_in_perp)) * U_in_perpᵀ
  S := U_in * s_tilde.S * U_outᵀ
  R := U_out * s_tilde.R * U_outᵀ + U_out_perp * R_perp * U_out_perpᵀ
  hQ := (isSymm_conj_right U_in s_tilde.hQ).add <|
    isSymm_conj_right U_in_perp ((Matrix.isSymm_one.smul γ).sub
      (isSymm_conj_left (G.K * U_in_perp) s_ext.hR))
  hR := (isSymm_conj_right U_out s_tilde.hR).add (isSymm_conj_right U_out_perp hRp)

private lemma exists_gamma_singleExtendedSupply_dissipative
    {ι_x ι_v ι_w ι_d ι_z ι_rv ι_kv ι_rw ι_kw : Type*}
    [Fintype ι_x] [Fintype ι_v] [Fintype ι_w] [Fintype ι_d] [Fintype ι_z]
    [Fintype ι_rv] [Fintype ι_kv] [Fintype ι_rw] [Fintype ι_kw]
    [DecidableEq ι_v] [DecidableEq ι_kv] [DecidableEq ι_rw]
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) (hD : G.D = 0)
    (U_in : Matrix ι_v ι_rv ℝ) (U_in_perp : Matrix ι_v ι_kv ℝ)
    (hUin_c : U_in * U_inᵀ + U_in_perp * U_in_perpᵀ = 1)
    (U_out : Matrix ι_w ι_rw ℝ) (U_out_perp : Matrix ι_w ι_kw ℝ)
    (hUout : U_outᵀ * U_out = 1) (hUout_o : U_outᵀ * U_out_perp = 0)
    (C_tilde : Matrix ι_rw ι_x ℝ) (hC : G.C = U_out * C_tilde)
    (s_tilde : QuadraticSupply ι_rv ι_rw) (s_ext : QuadraticSupply ι_d ι_z)
    (P : Matrix ι_x ι_x ℝ)
    (hdiss_tilde : (reduceTwoPortLTI G U_in C_tilde).toLTISystem.IsStrictlyDissipative
      (s_tilde.directSum s_ext) P) :
    ∃ γ₀ : ℝ, 0 ≤ γ₀ ∧
      ∀ (γ : ℝ), γ₀ < γ → ∀ (R_perp : Matrix ι_kw ι_kw ℝ) (hRp : R_perp.IsSymm),
        G.toLTISystem.IsStrictlyDissipative
          ((singleExtendedSupply G U_in U_in_perp U_out U_out_perp s_tilde s_ext γ
            R_perp hRp).directSum s_ext) P := by
  classical
  let G_t := (reduceTwoPortLTI G U_in C_tilde).toLTISystem
  let s_t := s_tilde.directSum s_ext
  have ⟨hP, hA_pos⟩ := (G_t.isStrictlyDissipative_iff_lmi s_t P).1 hdiss_tilde
  let A_pos : Matrix (ι_x ⊕ (ι_rv ⊕ ι_d)) (ι_x ⊕ (ι_rv ⊕ ι_d)) ℝ := -(G_t.dissipativityLMI s_t P)
  let L_mat : Matrix (ι_x ⊕ (ι_rv ⊕ ι_d)) ι_kv ℝ :=
    Matrix.fromRows
      ((G.Fᵀ * s_ext.R * G.K - P * G.B) * U_in_perp)
      (Matrix.fromRows
        ((G.K * U_in)ᵀ * s_ext.R * (G.K * U_in_perp))
        ((s_ext.S + G.Lᵀ * s_ext.R) * (G.K * U_in_perp)))
  let γ₀ : ℝ := ∑ i : ι_kv, ∑ j : ι_kv, |(L_matᵀ * A_pos⁻¹ * L_mat) i j|
  have hγ₀_nonneg : 0 ≤ γ₀ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hUout_ot : U_out_perpᵀ * U_out = 0 := by
    calc U_out_perpᵀ * U_out = (U_outᵀ * U_out_perp)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := by rw [hUout_o, Matrix.transpose_zero]
  refine ⟨γ₀, hγ₀_nonneg, fun γ hγ R_perp hRp ↦ ?_⟩
  rw [TwoPortLTI.isStrictlyDissipative_toLTISystem_iff]
  refine ⟨hP, fun x v d hne ↦ ?_⟩
  let a : ι_rv → ℝ := U_inᵀ *ᵥ v
  let b : ι_kv → ℝ := U_in_perpᵀ *ᵥ v
  have hv_decomp : v = U_in *ᵥ a + U_in_perp *ᵥ b := by
    dsimp [a, b]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hUin_c,
      Matrix.one_mulVec]
  let ξ : ι_x ⊕ (ι_rv ⊕ ι_d) → ℝ := Sum.elim x (Sum.elim a d)
  have hξb : ξ ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hξ0, hb0⟩
    have hx0 : x = 0 := by ext i; simpa [ξ] using congrFun hξ0 (Sum.inl i)
    have ha0 : a = 0 := by ext i; simpa [ξ] using congrFun hξ0 (Sum.inr (Sum.inl i))
    have hd0 : d = 0 := by ext i; simpa [ξ] using congrFun hξ0 (Sum.inr (Sum.inr i))
    have hv0 : v = 0 := by
      rw [hv_decomp, ha0, hb0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    rcases hne with h1 | h2 | h3
    · exact h1 hx0
    · exact h2 hv0
    · exact h3 hd0
  let s_int := singleExtendedSupply G U_in U_in_perp U_out U_out_perp s_tilde s_ext γ R_perp hRp
  let z_t : ι_z → ℝ := G.F *ᵥ x + (G.K * U_in) *ᵥ a + G.L *ᵥ d
  let z_b : ι_z → ℝ := (G.K * U_in_perp) *ᵥ b
  -- Step 1: Evaluate s_int at (v, G.C *ᵥ x).
  have hUout_C : U_outᵀ *ᵥ (G.C *ᵥ x) = C_tilde *ᵥ x := by
    rw [hC, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUout, Matrix.one_mul]
  have hUoutp_C : U_out_perpᵀ *ᵥ (G.C *ᵥ x) = 0 := by
    rw [hC, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUout_ot, Matrix.zero_mul,
      Matrix.zero_mulVec]
  have hs_int_eval : s_int.eval v (G.C *ᵥ x) =
      s_tilde.eval a (C_tilde *ᵥ x) + γ * (b ⬝ᵥ b) - z_b ⬝ᵥ (s_ext.R *ᵥ z_b) := by
    rw [QuadraticSupply.eval_eq_quadratic, QuadraticSupply.eval_eq_quadratic]
    have hQ_term : v ⬝ᵥ (s_int.Q *ᵥ v) =
        a ⬝ᵥ (s_tilde.Q *ᵥ a) + γ * (b ⬝ᵥ b) - z_b ⬝ᵥ (s_ext.R *ᵥ z_b) := by
      dsimp [s_int, singleExtendedSupply]
      rw [Matrix.add_mulVec, dotProduct_add, quadForm_conj_right, quadForm_conj_right]
      change a ⬝ᵥ (s_tilde.Q *ᵥ a) +
        b ⬝ᵥ ((γ • (1 : Matrix ι_kv ι_kv ℝ) -
          (G.K * U_in_perp)ᵀ * s_ext.R * (G.K * U_in_perp)) *ᵥ b) = _
      have hM : b ⬝ᵥ (((G.K * U_in_perp)ᵀ * s_ext.R * (G.K * U_in_perp)) *ᵥ b) =
          z_b ⬝ᵥ (s_ext.R *ᵥ z_b) := by
        dsimp [z_b]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dotProduct_transpose_mulVec, dotProduct_comm]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, hM]
      ring
    have hS_term : v ⬝ᵥ (s_int.S *ᵥ (G.C *ᵥ x)) = a ⬝ᵥ (s_tilde.S *ᵥ (C_tilde *ᵥ x)) := by
      dsimp [s_int, singleExtendedSupply]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUout_C,
        ← dotProduct_transpose_mulVec, dotProduct_comm]
    have hR_term : (G.C *ᵥ x) ⬝ᵥ (s_int.R *ᵥ (G.C *ᵥ x)) =
        (C_tilde *ᵥ x) ⬝ᵥ (s_tilde.R *ᵥ (C_tilde *ᵥ x)) := by
      dsimp [s_int, singleExtendedSupply]
      rw [Matrix.add_mulVec, dotProduct_add, quadForm_conj_right, quadForm_conj_right,
        hUout_C, hUoutp_C, Matrix.mulVec_zero, dotProduct_zero, add_zero]
    rw [hQ_term, hS_term, hR_term]
    ring
  -- Step 2: Expand s_ext at (d, z_t + z_b).
  have hz_eq : G.F *ᵥ x + G.K *ᵥ v + G.L *ᵥ d = z_t + z_b := by
    rw [hv_decomp, Matrix.mulVec_add, Matrix.mulVec_mulVec (M := G.K) (N := U_in),
      Matrix.mulVec_mulVec (M := G.K) (N := U_in_perp)]
    dsimp [z_t, z_b]; abel
  have hs_ext_eval : s_ext.eval d (z_t + z_b) =
      s_ext.eval d z_t + 2 * (d ⬝ᵥ (s_ext.S *ᵥ z_b)) +
        2 * (z_t ⬝ᵥ (s_ext.R *ᵥ z_b)) + z_b ⬝ᵥ (s_ext.R *ᵥ z_b) := by
    rw [QuadraticSupply.eval_eq_quadratic, QuadraticSupply.eval_eq_quadratic]
    have hsym : z_b ⬝ᵥ (s_ext.R *ᵥ z_t) = z_t ⬝ᵥ (s_ext.R *ᵥ z_b) :=
      dotProduct_symm_mulVec s_ext.hR z_t z_b
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    linarith
  -- Step 3: Identify the reduced quadratic form ξᵀ A_pos ξ.
  have hA_quad : ξ ⬝ᵥ (A_pos *ᵥ ξ) =
      s_tilde.eval a (C_tilde *ᵥ x) + s_ext.eval d z_t -
        2 * (x ⬝ᵥ (P *ᵥ (G.A *ᵥ x + (G.B * U_in) *ᵥ a + G.E *ᵥ d))) := by
    dsimp [A_pos, ξ]
    rw [Matrix.neg_mulVec, dotProduct_neg, G_t.quadForm_dissipativityLMI s_t hP]
    have hGA : G_t.A = G.A := by simp [G_t]
    have hGB : G_t.B *ᵥ Sum.elim a d = (G.B * U_in) *ᵥ a + G.E *ᵥ d := by
      simp only [G_t, TwoPortLTI.toLTISystem_B, reduceTwoPortLTI_B, reduceTwoPortLTI_E]
      ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hGCD : G_t.C *ᵥ x + G_t.D *ᵥ Sum.elim a d = Sum.elim (C_tilde *ᵥ x) z_t := by
      simp only [G_t, TwoPortLTI.toLTISystem_C, TwoPortLTI.toLTISystem_D, reduceTwoPortLTI_C,
        reduceTwoPortLTI_F, reduceTwoPortLTI_D, reduceTwoPortLTI_K, reduceTwoPortLTI_L]
      dsimp [z_t]
      ext j; cases j with
      | inl i =>
        simp [Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec]
      | inr i =>
        simp [Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec, add_assoc]
    rw [hGA, hGB, hGCD]
    dsimp [s_t]
    rw [QuadraticSupply.directSum_eval, ← add_assoc]
    ring
  -- Step 4: Identify the cross term ξᵀ L_mat b.
  have hL_cross : ξ ⬝ᵥ (L_mat *ᵥ b) =
      d ⬝ᵥ (s_ext.S *ᵥ z_b) + z_t ⬝ᵥ (s_ext.R *ᵥ z_b) -
        x ⬝ᵥ (P *ᵥ ((G.B * U_in_perp) *ᵥ b)) := by
    have hrow : L_mat *ᵥ b =
        Sum.elim
          (((G.Fᵀ * s_ext.R * G.K - P * G.B) * U_in_perp) *ᵥ b)
          (Sum.elim
            (((G.K * U_in)ᵀ * s_ext.R * (G.K * U_in_perp)) *ᵥ b)
            (((s_ext.S + G.Lᵀ * s_ext.R) * (G.K * U_in_perp)) *ᵥ b)) := by
      dsimp [L_mat]
      ext i; cases i with
      | inl i₁ => simp [Matrix.fromRows_mulVec]
      | inr i₂ => cases i₂ <;> simp [Matrix.fromRows_mulVec]
    rw [hrow]
    dsimp [ξ]
    rw [sum_elim_dotProduct, sum_elim_dotProduct]
    have ht1 : x ⬝ᵥ (((G.Fᵀ * s_ext.R * G.K - P * G.B) * U_in_perp) *ᵥ b) =
        (G.F *ᵥ x) ⬝ᵥ (s_ext.R *ᵥ z_b) - x ⬝ᵥ (P *ᵥ ((G.B * U_in_perp) *ᵥ b)) := by
      rw [Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub]
      congr 1
      · simp only [z_b, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [dotProduct_transpose_mulVec, dotProduct_comm]
      · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec (M := P)]
    have ht2 : a ⬝ᵥ (((G.K * U_in)ᵀ * s_ext.R * (G.K * U_in_perp)) *ᵥ b) =
        ((G.K * U_in) *ᵥ a) ⬝ᵥ (s_ext.R *ᵥ z_b) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_transpose_mulVec, dotProduct_comm]
    have ht3 : d ⬝ᵥ (((s_ext.S + G.Lᵀ * s_ext.R) * (G.K * U_in_perp)) *ᵥ b) =
        d ⬝ᵥ (s_ext.S *ᵥ z_b) + (G.L *ᵥ d) ⬝ᵥ (s_ext.R *ᵥ z_b) := by
      rw [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
      congr 1
      · rw [← Matrix.mulVec_mulVec]
      · simp only [z_b, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [dotProduct_transpose_mulVec, dotProduct_comm]
    rw [ht1, ht2, ht3]
    dsimp [z_t]
    simp only [add_dotProduct]
    ring
  -- Step 5: Combine everything with the Schur-complement bound.
  have hB_eq : G.A *ᵥ x + G.B *ᵥ v + G.E *ᵥ d =
      (G.A *ᵥ x + (G.B * U_in) *ᵥ a + G.E *ᵥ d) + (G.B * U_in_perp) *ᵥ b := by
    rw [hv_decomp, Matrix.mulVec_add, Matrix.mulVec_mulVec (M := G.B) (N := U_in),
      Matrix.mulVec_mulVec (M := G.B) (N := U_in_perp)]
    abel
  have hdiff : s_int.eval v (G.C *ᵥ x + G.D *ᵥ v) +
        s_ext.eval d (G.F *ᵥ x + G.K *ᵥ v + G.L *ᵥ d) -
        2 * (x ⬝ᵥ (P *ᵥ (G.A *ᵥ x + G.B *ᵥ v + G.E *ᵥ d))) =
      ξ ⬝ᵥ (A_pos *ᵥ ξ) + 2 * (ξ ⬝ᵥ (L_mat *ᵥ b)) + γ * (b ⬝ᵥ b) := by
    rw [hD, Matrix.zero_mulVec, add_zero, hs_int_eval, hz_eq, hs_ext_eval, hB_eq,
      Matrix.mulVec_add, dotProduct_add, hA_quad, hL_cross]
    ring
  have hpos := quadForm_schur_pos_of_large_gamma hA_pos L_mat hγ ξ b hξb
  linarith

/-- Neutral supply-function extension across orthogonal rank factorizations.

Given orthogonal decompositions of `ι_w1` and `ι_w2` with `G₁.C = U₁ * C₁_tilde`,
`G₂.C = U₂ * C₂_tilde`, `G₁.D = 0`, `G₂.D = 0`, and interconnection-neutral quadratic supply
functions `s₁_tilde`, `s₂_tilde` rendering the reduced systems strictly dissipative, constructs
interconnection-neutral supply functions `s₁_int`, `s₂_int` for the original systems `G₁`, `G₂`
that preserve strict dissipativity and also preserve output nonpositivity (`IsOutputNonpos`). -/
theorem extend_neutral_supplies_of_rank_factorization
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 ι_r1 ι_k1 ι_r2 ι_k2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [Fintype ι_r1] [Fintype ι_k1] [Fintype ι_r2] [Fintype ι_k2]
    [DecidableEq ι_w1] [DecidableEq ι_w2] [DecidableEq ι_r1] [DecidableEq ι_r2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (U₁ : Matrix ι_w1 ι_r1 ℝ) (U₁_perp : Matrix ι_w1 ι_k1 ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₁o : U₁ᵀ * U₁_perp = 0)
    (hU₁c : U₁ * U₁ᵀ + U₁_perp * U₁_perpᵀ = 1)
    (U₂ : Matrix ι_w2 ι_r2 ℝ) (U₂_perp : Matrix ι_w2 ι_k2 ℝ)
    (hU₂ : U₂ᵀ * U₂ = 1) (hU₂o : U₂ᵀ * U₂_perp = 0)
    (hU₂c : U₂ * U₂ᵀ + U₂_perp * U₂_perpᵀ = 1)
    (C₁_tilde : Matrix ι_r1 ι_x1 ℝ) (C₂_tilde : Matrix ι_r2 ι_x2 ℝ)
    (hC₁ : G₁.C = U₁ * C₁_tilde) (hC₂ : G₂.C = U₂ * C₂_tilde)
    (s₁_ext : QuadraticSupply ι_d1 ι_z1) (s₂_ext : QuadraticSupply ι_d2 ι_z2)
    (P₁ : Matrix ι_x1 ι_x1 ℝ) (P₂ : Matrix ι_x2 ι_x2 ℝ)
    (s₁_tilde : QuadraticSupply ι_r2 ι_r1) (s₂_tilde : QuadraticSupply ι_r1 ι_r2)
    (hneut_tilde : s₁_tilde.IsNeutral s₂_tilde)
    (hdiss₁_tilde : (reduceTwoPortLTI G₁ U₂ C₁_tilde).toLTISystem.IsStrictlyDissipative
      (s₁_tilde.directSum s₁_ext) P₁)
    (hdiss₂_tilde : (reduceTwoPortLTI G₂ U₁ C₂_tilde).toLTISystem.IsStrictlyDissipative
      (s₂_tilde.directSum s₂_ext) P₂) :
    ∃ (s₁_int : QuadraticSupply ι_w2 ι_w1) (s₂_int : QuadraticSupply ι_w1 ι_w2),
      s₁_int.IsNeutral s₂_int ∧
      G₁.toLTISystem.IsStrictlyDissipative (s₁_int.directSum s₁_ext) P₁ ∧
      G₂.toLTISystem.IsStrictlyDissipative (s₂_int.directSum s₂_ext) P₂ ∧
      (s₁_tilde.IsOutputNonpos → s₁_int.IsOutputNonpos) ∧
      (s₂_tilde.IsOutputNonpos → s₂_int.IsOutputNonpos) := by
  classical
  obtain ⟨γQ₀, _, hγQ₀⟩ := exists_gamma_singleExtendedSupply_dissipative
    G₁ hD₁ U₂ U₂_perp hU₂c U₁ U₁_perp hU₁ hU₁o C₁_tilde hC₁ s₁_tilde s₁_ext P₁ hdiss₁_tilde
  obtain ⟨γR₀, _, hγR₀⟩ := exists_gamma_singleExtendedSupply_dissipative
    G₂ hD₂ U₁ U₁_perp hU₁c U₂ U₂_perp hU₂ hU₂o C₂_tilde hC₂ s₂_tilde s₂_ext P₂ hdiss₂_tilde
  let M₁ : Matrix ι_k2 ι_k2 ℝ := (G₁.K * U₂_perp)ᵀ * s₁_ext.R * (G₁.K * U₂_perp)
  let M₂ : Matrix ι_k1 ι_k1 ℝ := (G₂.K * U₁_perp)ᵀ * s₂_ext.R * (G₂.K * U₁_perp)
  have hM₁ : M₁.IsSymm := isSymm_conj_left (G₁.K * U₂_perp) s₁_ext.hR
  have hM₂ : M₂.IsSymm := isSymm_conj_left (G₂.K * U₁_perp) s₂_ext.hR
  let b₁ : ℝ := ∑ i : ι_k2, ∑ j : ι_k2, |M₁ i j|
  let b₂ : ℝ := ∑ i : ι_k1, ∑ j : ι_k1, |M₂ i j|
  let γ_Q : ℝ := max γQ₀ b₁ + 1
  let γ_R : ℝ := max γR₀ b₂ + 1
  have hγQ_gt : γQ₀ < γ_Q := by dsimp [γ_Q]; linarith [le_max_left γQ₀ b₁]
  have hγR_gt : γR₀ < γ_R := by dsimp [γ_R]; linarith [le_max_left γR₀ b₂]
  have hγQ_ge : b₁ ≤ γ_Q := by dsimp [γ_Q]; linarith [le_max_right γQ₀ b₁]
  have hγR_ge : b₂ ≤ γ_R := by dsimp [γ_R]; linarith [le_max_right γR₀ b₂]
  let Q_perp : Matrix ι_k2 ι_k2 ℝ := γ_Q • (1 : Matrix ι_k2 ι_k2 ℝ) - M₁
  let R_perp_pos : Matrix ι_k1 ι_k1 ℝ := γ_R • (1 : Matrix ι_k1 ι_k1 ℝ) - M₂
  have hQp_symm : Q_perp.IsSymm := (Matrix.isSymm_one.smul γ_Q).sub hM₁
  have hRpp_symm : R_perp_pos.IsSymm := (Matrix.isSymm_one.smul γ_R).sub hM₂
  let s₁_int : QuadraticSupply ι_w2 ι_w1 :=
    singleExtendedSupply G₁ U₂ U₂_perp U₁ U₁_perp s₁_tilde s₁_ext γ_Q (-R_perp_pos) hRpp_symm.neg
  let s₂_int : QuadraticSupply ι_w1 ι_w2 := s₁_int.neutralPartner
  have hneut : s₁_int.IsNeutral s₂_int := QuadraticSupply.isNeutral_neutralPartner s₁_int
  have hdiss₁ : G₁.toLTISystem.IsStrictlyDissipative (s₁_int.directSum s₁_ext) P₁ :=
    hγQ₀ γ_Q hγQ_gt (-R_perp_pos) hRpp_symm.neg
  have hs₂_eq_tilde : s₂_tilde = s₁_tilde.neutralPartner :=
    QuadraticSupply.isNeutral_iff_eq_neutralPartner.1 hneut_tilde
  have hs₂_eq_ext : s₂_int =
      singleExtendedSupply G₂ U₁ U₁_perp U₂ U₂_perp s₂_tilde s₂_ext γ_R
        (-Q_perp) hQp_symm.neg := by
    ext i j
    · dsimp [s₂_int, s₁_int, singleExtendedSupply]
      rw [hs₂_eq_tilde]
      simp only [QuadraticSupply.neutralPartner_Q, neg_add, Matrix.mul_neg, Matrix.neg_mul,
        neg_neg, R_perp_pos, M₂, Matrix.add_apply]
    · dsimp [s₂_int, s₁_int, singleExtendedSupply]
      rw [hs₂_eq_tilde]
      simp only [QuadraticSupply.neutralPartner_S, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
    · dsimp [s₂_int, s₁_int, singleExtendedSupply]
      rw [hs₂_eq_tilde]
      simp only [QuadraticSupply.neutralPartner_R, neg_add, Matrix.mul_neg, Matrix.neg_mul,
        Q_perp, M₁, Matrix.add_apply]
  have hdiss₂ : G₂.toLTISystem.IsStrictlyDissipative (s₂_int.directSum s₂_ext) P₂ := by
    rw [hs₂_eq_ext]
    exact hγR₀ γ_R hγR_gt (-Q_perp) hQp_symm.neg
  have hQp_psd : Q_perp.PosSemidef := smul_one_sub_posSemidef_of_sum_abs_le hM₁ hγQ_ge
  have hRpp_psd : R_perp_pos.PosSemidef := smul_one_sub_posSemidef_of_sum_abs_le hM₂ hγR_ge
  have hnp₁ : s₁_tilde.IsOutputNonpos → s₁_int.IsOutputNonpos := by
    intro h
    rw [QuadraticSupply.isOutputNonpos_iff_neg_R_posSemidef] at h ⊢
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.2 s₁_int.hR.neg) fun w ↦ ?_
    have hRneg : -s₁_int.R = U₁ * (-s₁_tilde.R) * U₁ᵀ + U₁_perp * R_perp_pos * U₁_perpᵀ := by
      dsimp [s₁_int, singleExtendedSupply]
      simp only [neg_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    simp only [star_trivial]
    rw [hRneg, Matrix.add_mulVec, dotProduct_add, quadForm_conj_right, quadForm_conj_right]
    have h1 : 0 ≤ (U₁ᵀ *ᵥ w) ⬝ᵥ ((-s₁_tilde.R) *ᵥ (U₁ᵀ *ᵥ w)) := by
      simpa [star_trivial] using h.dotProduct_mulVec_nonneg (U₁ᵀ *ᵥ w)
    have h2 : 0 ≤ (U₁_perpᵀ *ᵥ w) ⬝ᵥ (R_perp_pos *ᵥ (U₁_perpᵀ *ᵥ w)) := by
      simpa [star_trivial] using hRpp_psd.dotProduct_mulVec_nonneg (U₁_perpᵀ *ᵥ w)
    exact add_nonneg h1 h2
  have hnp₂ : s₂_tilde.IsOutputNonpos → s₂_int.IsOutputNonpos := by
    intro h
    rw [QuadraticSupply.isOutputNonpos_iff_neg_R_posSemidef] at h ⊢
    have hs₁Q_psd : s₁_tilde.Q.PosSemidef := by
      simpa [hs₂_eq_tilde, QuadraticSupply.neutralPartner_R] using h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.2 s₂_int.hR.neg) fun v ↦ ?_
    have hRneg : -s₂_int.R = U₂ * s₁_tilde.Q * U₂ᵀ + U₂_perp * Q_perp * U₂_perpᵀ := by
      dsimp [s₂_int, s₁_int, singleExtendedSupply, Q_perp, M₁]
      simp only [QuadraticSupply.neutralPartner_R, neg_neg]
    simp only [star_trivial]
    rw [hRneg, Matrix.add_mulVec, dotProduct_add, quadForm_conj_right, quadForm_conj_right]
    have h1 : 0 ≤ (U₂ᵀ *ᵥ v) ⬝ᵥ (s₁_tilde.Q *ᵥ (U₂ᵀ *ᵥ v)) := by
      simpa [star_trivial] using hs₁Q_psd.dotProduct_mulVec_nonneg (U₂ᵀ *ᵥ v)
    have h2 : 0 ≤ (U₂_perpᵀ *ᵥ v) ⬝ᵥ (Q_perp *ᵥ (U₂_perpᵀ *ᵥ v)) := by
      simpa [star_trivial] using hQp_psd.dotProduct_mulVec_nonneg (U₂_perpᵀ *ᵥ v)
    exact add_nonneg h1 h2
  exact ⟨s₁_int, s₂_int, hneut, hdiss₁, hdiss₂, hnp₁, hnp₂⟩

/-! ### 4. Main Theorems: Rank-Relaxed Open and Autonomous Separation -/

/-- Rank-relaxed open two-system dissipativity separation (no direct feed-through).

Suppose two open LTI systems `G₁` and `G₂` satisfy `G₁.D = 0` and `G₂.D = 0` (so their
interconnection is automatically well-posed) and `interconnectTwo G₁ G₂` is strictly dissipative
with respect to `s₁_ext.directSum s₂_ext` and `diag(P₁, P₂)`. Then without any full row-rank
assumption on `G₁.C` or `G₂.C`, there exist interconnection-neutral quadratic supply functions
`s₁_int` and `s₂_int` making each subsystem strictly dissipative with respect to
`sᵢ_int.directSum sᵢ_ext` and `Pᵢ`. -/
theorem proposition_rank_open
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (s₁_ext : QuadraticSupply ι_d1 ι_z1) (s₂_ext : QuadraticSupply ι_d2 ι_z2)
    (P₁ : Matrix ι_x1 ι_x1 ℝ) (P₂ : Matrix ι_x2 ι_x2 ℝ)
    (hdiss : (interconnectTwo G₁ G₂).IsStrictlyDissipative
      (s₁_ext.directSum s₂_ext) (Matrix.fromBlocks P₁ 0 0 P₂)) :
    ∃ (s₁_int : QuadraticSupply ι_w2 ι_w1) (s₂_int : QuadraticSupply ι_w1 ι_w2),
      s₁_int.IsNeutral s₂_int ∧
      G₁.toLTISystem.IsStrictlyDissipative (s₁_int.directSum s₁_ext) P₁ ∧
      G₂.toLTISystem.IsStrictlyDissipative (s₂_int.directSum s₂_ext) P₂ := by
  obtain ⟨r₁, k₁, U₁, U₁_perp, C₁_tilde, hU₁, _, hU₁o, hU₁c, hC₁, hC₁_surj⟩ :=
    exists_orthogonal_rank_factorization G₁.C
  obtain ⟨r₂, k₂, U₂, U₂_perp, C₂_tilde, hU₂, _, hU₂o, hU₂c, hC₂, hC₂_surj⟩ :=
    exists_orthogonal_rank_factorization G₂.C
  let G₁_t := reduceTwoPortLTI G₁ U₂ C₁_tilde
  let G₂_t := reduceTwoPortLTI G₂ U₁ C₂_tilde
  have hinter_eq : interconnectTwo G₁_t G₂_t = interconnectTwo G₁ G₂ :=
    interconnectTwo_reduceTwoPortLTI G₁ G₂ hD₁ hD₂ U₁ U₂ C₁_tilde C₂_tilde hC₁ hC₂
  have hdiss_t : (interconnectTwo G₁_t G₂_t).IsStrictlyDissipative
      (s₁_ext.directSum s₂_ext) (Matrix.fromBlocks P₁ 0 0 P₂) := by
    rwa [hinter_eq]
  have hwp_t : IsWellPosedPair G₁_t G₂_t := isWellPosedPair_of_zero rfl rfl
  obtain ⟨s₁_t, s₂_t, hneut_t, hdiss₁_t, hdiss₂_t⟩ :=
    open_separation_theorem G₁_t G₂_t hC₁_surj hC₂_surj hwp_t s₁_ext s₂_ext P₁ P₂ hdiss_t
  obtain ⟨s₁_int, s₂_int, hneut, hdiss₁, hdiss₂, _, _⟩ :=
    extend_neutral_supplies_of_rank_factorization G₁ G₂ hD₁ hD₂
      U₁ U₁_perp hU₁ hU₁o hU₁c U₂ U₂_perp hU₂ hU₂o hU₂c
      C₁_tilde C₂_tilde hC₁ hC₂ s₁_ext s₂_ext P₁ P₂ s₁_t s₂_t hneut_t hdiss₁_t hdiss₂_t
  exact ⟨s₁_int, s₂_int, hneut, hdiss₁, hdiss₂⟩

/-- Rank-relaxed autonomous two-system separation (no direct feed-through).

Suppose two autonomous LTI systems `G₁` and `G₂` satisfy `G₁.D = 0` and `G₂.D = 0` and their
closed-loop interconnection `interconnectAutoMatrix G₁ G₂` admits an additive quadratic Lyapunov
function with storage matrix `diag(P₁, P₂)`. Then without any full row-rank assumption on `G₁.C`
or `G₂.C`, there exist interconnection-neutral quadratic supply functions `s₁_int` and `s₂_int`
rendering `G₁` and `G₂` strictly dissipative with storage matrices `P₁` and `P₂`. -/
theorem proposition_rank_auto
    {ι_x1 ι_x2 ι_w1 ι_w2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : LTISystem ι_x1 ι_w2 ι_w1) (G₂ : LTISystem ι_x2 ι_w1 ι_w2)
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (P₁ : Matrix ι_x1 ι_x1 ℝ) (P₂ : Matrix ι_x2 ι_x2 ℝ)
    (hlyap : AdmitsQuadraticLyapunov (interconnectAutoMatrix G₁ G₂)
      (Matrix.fromBlocks P₁ 0 0 P₂)) :
    ∃ (s₁_int : QuadraticSupply ι_w2 ι_w1) (s₂_int : QuadraticSupply ι_w1 ι_w2),
      s₁_int.IsNeutral s₂_int ∧
      G₁.IsStrictlyDissipative s₁_int P₁ ∧
      G₂.IsStrictlyDissipative s₂_int P₂ := by
  let s₀ : QuadraticSupply (Fin 0) (Fin 0) := QuadraticSupply.zero
  have hdiss : (interconnectTwo G₁.toTwoPort G₂.toTwoPort).IsStrictlyDissipative
      (s₀.directSum s₀) (Matrix.fromBlocks P₁ 0 0 P₂) := by
    rw [LTISystem.isStrictlyDissipative_iff]
    refine ⟨Matrix.isHermitian_iff_isSymm.1 hlyap.posDef.1, fun x d hxd ↦ ?_⟩
    have hd0 : d = 0 := by ext z; cases z with | inl i | inr i => exact Fin.elim0 i
    have hx0 : x ≠ 0 := hxd.elim id fun hd ↦ False.elim (hd hd0)
    rw [hd0, Matrix.mulVec_zero, add_zero, (interconnectAutoMatrix_def G₁ G₂).symm,
      QuadraticSupply.directSum_eval_general, QuadraticSupply.zero_eval,
      QuadraticSupply.zero_eval, add_zero]
    exact hlyap.dot_lt_zero hx0
  have hD₁' : G₁.toTwoPort.D = 0 := by rwa [LTISystem.toTwoPort_D]
  have hD₂' : G₂.toTwoPort.D = 0 := by rwa [LTISystem.toTwoPort_D]
  obtain ⟨s₁_int, s₂_int, hneut, hdiss₁, hdiss₂⟩ :=
    proposition_rank_open G₁.toTwoPort G₂.toTwoPort hD₁' hD₂' s₀ s₀ P₁ P₂ hdiss
  refine ⟨s₁_int, s₂_int, hneut, ?_, ?_⟩
  · rw [LTISystem.isStrictlyDissipative_iff]
    have h1 :=
      (TwoPortLTI.isStrictlyDissipative_toLTISystem_iff G₁.toTwoPort s₁_int s₀ P₁).1 hdiss₁
    exact ⟨h1.1, fun x v hxv ↦ by simpa [s₀] using h1.2 x v 0 (by tauto)⟩
  · rw [LTISystem.isStrictlyDissipative_iff]
    have h2 :=
      (TwoPortLTI.isStrictlyDissipative_toLTISystem_iff G₂.toTwoPort s₂_int s₀ P₂).1 hdiss₂
    exact ⟨h2.1, fun x v hxv ↦ by simpa [s₀] using h2.2 x v 0 (by tauto)⟩

end Papers.arxiv_1905_05854
