module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iordanis Kerenidis, Anupam Prakash, Dániel
   Szilágyi, "Quantum algorithms for Second-Order Cone Programming and Support Vector Machines",
   arXiv:1908.06720, https://arxiv.org/abs/1908.06720, DOI:
   https://doi.org/10.22331/q-2021-04-08-427. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06720.SingleBlockBounds
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Data.Matrix.Block

import TauCeti.Analysis.Matrix.FunctionalCalculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-`r` Block Euclidean Jordan Algebra, SOCP, and Central Path

Formalization of the rank-`r` block-vector Euclidean Jordan algebra, Claim 1
(`claim:algebraic properties`, `main.tex:275-284`), Proposition 3 (`claim:Properties of Qx`,
`main.tex:288-296`), Claim 3 (`claim:R_xs bound`, `main.tex:548-553`), primal-dual SOCP
formulations (`prob:SOCP primal` and `prob:SOCP dual`, `main.tex:167-189`), and Lemma 1
(`lemma:Properties of the central path`, `main.tex:439-480`) from Kerenidis, Prakash, and
Szilágyi, *Quantum algorithms for Second-Order Cone Programming and Support Vector Machines*
(`arXiv:1908.06720`).

## Main definitions

* `BlockIdx`, `BlockSpace`: index type `Σ i : Fin r, Fin (k i + 1)` and Euclidean space
  `ℝ^{n₁} × ⋯ × ℝ^{nᵣ}` where `nᵢ = k i + 1 ≥ 1`.
* `productLorentzCone`, `productLorentzConeInterior`: product Lorentz cone `ℒ = ℒ^{n₁} × ⋯ × ℒ^{nᵣ}`
  and its topological interior.
* `blockUnit`, `blockMul`, `blockArw`, `blockQuadRep`, `blockSqrtQuadRep`, `blockPow`,
  `blockInv`, `blockSqrt`, `blockFrobNorm`, `blockSpecNorm`, `blockMinEig`, `blockRxs`: rank-`r`
  EJA operations, representations, norms, and auxiliary operator.
* `SOCP`, `SOCP.IsPrimalFeasible`, `SOCP.IsDualFeasible`, `SOCP.IsFeasible`,
  `SOCP.IsStrictlyFeasible`, `dualityGap`, `centralPathDist`, `centralPathNbhd`.

## Main results

* `claim1_algebraic_properties`: all five parts of Claim 1 (`main.tex:275-284`), plus
  `blockSpecNorm_eq_zero_iff` clarifying that `‖·‖₂` is in fact a norm (contrary to the informal
  remark in `main.tex:285`).
* `proposition3_quadRep_properties`: all four parts of Proposition 3 (`main.tex:288-296`).
* `claim3_Rxs_bound`: Claim 3 (`‖R_{xs} - ν I‖₂ ≤ 3 η ν`, `main.tex:548-553`).
* `blockFrobNorm_inv_sub_le`: rank-`r` inverse Lipschitz bound
  `‖u⁻¹ - v⁻¹‖_F ≤ ‖u⁻¹‖₂ · ‖v⁻¹‖₂ · ‖u - v‖_F`.
* `SOCP.weak_duality`: primal-dual gap identity `⟨c, x⟩ - ⟨b, y⟩ = ⟨x, s⟩ ≥ 0`.
* `lemma1_central_path_properties`: all three parts of Lemma 1 (`main.tex:439-449`), plus
  exact scaling invariance `centralPathDist_scale_invariant` and Pythagorean decomposition
  `centralPathDist_sq_pythagoras`.
-/

public section

namespace Papers.arxiv_1908_06720

open scoped RealInnerProductSpace

/-- Index set of coordinates for a rank-`r` block vector with block dimensions `k i + 1`. -/
abbrev BlockIdx {r : ℕ} (k : Fin r → ℕ) : Type := Σ i : Fin r, Fin (k i + 1)

/-- Euclidean space `ℝ^{n₁} × ⋯ × ℝ^{nᵣ}` of rank-`r` block vectors (`nᵢ = k i + 1`). -/
abbrev BlockSpace {r : ℕ} (k : Fin r → ℕ) : Type := EuclideanSpace ℝ (BlockIdx k)

/-- Extract the `i`-th Lorentz block `xᵢ ∈ ℝ^{k i + 1}` of a block vector `x`. -/
def block {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) (i : Fin r) : LorentzSpace (k i) :=
  WithLp.toLp 2 (fun j ↦ x.ofLp ⟨i, j⟩)

/-- Assemble a rank-`r` block vector from its `r` Lorentz blocks. -/
def ofBlocks {r : ℕ} {k : Fin r → ℕ} (f : ∀ i : Fin r, LorentzSpace (k i)) : BlockSpace k :=
  WithLp.toLp 2 (fun p ↦ (f p.1).ofLp p.2)

/-- Embed a single block vector into the `i`-th slot of `BlockSpace k` (zero elsewhere). -/
def blockEmbed {r : ℕ} {k : Fin r → ℕ} (i : Fin r) (v : LorentzSpace (k i)) : BlockSpace k :=
  ofBlocks (fun j ↦ if h : j = i then h ▸ v else 0)

@[simp]
theorem block_ofBlocks {r : ℕ} {k : Fin r → ℕ} (f : ∀ i : Fin r, LorentzSpace (k i)) (i : Fin r) :
    block (ofBlocks f) i = f i := by
  ext j; rfl

@[simp]
theorem ofBlocks_block {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    ofBlocks (block x) = x := by
  ext p; rfl

theorem blockSpace_ext {r : ℕ} {k : Fin r → ℕ} {x y : BlockSpace k}
    (h : ∀ i, block x i = block y i) : x = y := by
  ext ⟨i, j⟩
  exact congrArg (fun z : LorentzSpace (k i) ↦ z.ofLp j) (h i)

@[simp]
theorem block_zero {r : ℕ} {k : Fin r → ℕ} (i : Fin r) :
    block (0 : BlockSpace k) i = 0 := by
  ext j; rfl

@[simp]
theorem block_add {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) (i : Fin r) :
    block (x + y) i = block x i + block y i := by
  ext j; rfl

@[simp]
theorem block_sub {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) (i : Fin r) :
    block (x - y) i = block x i - block y i := by
  ext j; rfl

@[simp]
theorem block_neg {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) (i : Fin r) :
    block (-x) i = -block x i := by
  ext j; rfl

@[simp]
theorem block_smul {r : ℕ} {k : Fin r → ℕ} (c : ℝ) (x : BlockSpace k) (i : Fin r) :
    block (c • x) i = c • block x i := by
  ext j; rfl

@[simp]
theorem block_sum {r : ℕ} {k : Fin r → ℕ} {ι : Type*} (s : Finset ι) (f : ι → BlockSpace k)
    (i : Fin r) : block (∑ j ∈ s, f j) i = ∑ j ∈ s, block (f j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem block_blockEmbed_self {r : ℕ} {k : Fin r → ℕ} (i : Fin r) (v : LorentzSpace (k i)) :
    block (blockEmbed i v) i = v := by
  simp [blockEmbed]

theorem block_blockEmbed_ne {r : ℕ} {k : Fin r → ℕ} {i j : Fin r} (hij : j ≠ i)
    (v : LorentzSpace (k i)) : block (blockEmbed i v) j = 0 := by
  simp [blockEmbed, hij]

theorem blockEmbed_add {r : ℕ} {k : Fin r → ℕ} (i : Fin r) (u v : LorentzSpace (k i)) :
    blockEmbed i (u + v) = blockEmbed i u + blockEmbed i v := by
  apply blockSpace_ext; intro j
  by_cases h : j = i
  · subst h; simp
  · simp [block_blockEmbed_ne h]

theorem blockEmbed_smul {r : ℕ} {k : Fin r → ℕ} (i : Fin r) (c : ℝ) (v : LorentzSpace (k i)) :
    blockEmbed i (c • v) = c • blockEmbed i v := by
  apply blockSpace_ext; intro j
  by_cases h : j = i
  · subst h; simp
  · simp [block_blockEmbed_ne h]

theorem blockEmbed_sum {r : ℕ} {k : Fin r → ℕ} {ι : Type*} (s : Finset ι) (i : Fin r)
    (f : ι → LorentzSpace (k i)) :
    blockEmbed i (∑ j ∈ s, f j) = ∑ j ∈ s, blockEmbed i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply blockSpace_ext; intro j
    by_cases h : j = i
    · subst h; simp
    · simp [block_blockEmbed_ne h]
  | insert a s ha ih => simp [Finset.sum_insert ha, blockEmbed_add, ih]

theorem sum_blockEmbed_block {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    ∑ i : Fin r, blockEmbed i (block x i) = x := by
  apply blockSpace_ext; intro j
  rw [block_sum, Finset.sum_eq_single j]
  · exact block_blockEmbed_self j (block x j)
  · intro i _ hij; exact block_blockEmbed_ne hij.symm _
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem inner_blockSpace_eq_sum {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) :
    ⟪x, y⟫ = ∑ i : Fin r, ⟪block x i, block y i⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, block]
  exact Fintype.sum_sigma _

theorem norm_sq_blockSpace_eq_sum {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    ‖x‖ ^ 2 = ∑ i : Fin r, ‖block x i‖ ^ 2 := by
  simpa [real_inner_self_eq_norm_sq] using inner_blockSpace_eq_sum x x

theorem norm_blockEmbed {r : ℕ} {k : Fin r → ℕ} (i : Fin r) (v : LorentzSpace (k i)) :
    ‖blockEmbed i v‖ = ‖v‖ := by
  have hsq : ‖blockEmbed i v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_blockSpace_eq_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [block_blockEmbed_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have habs := sq_eq_sq₀ (norm_nonneg (blockEmbed i v)) (norm_nonneg v)
  exact habs.mp hsq

theorem norm_block_le {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) (i : Fin r) :
    ‖block x i‖ ≤ ‖x‖ := by
  have hsq : ‖block x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_blockSpace_eq_sum]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖block x j‖) (Finset.mem_univ i)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

theorem continuous_block {r : ℕ} {k : Fin r → ℕ} (i : Fin r) :
    Continuous (fun x : BlockSpace k ↦ block x i) := by
  let L : BlockSpace k →ₗ[ℝ] LorentzSpace (k i) :=
    { toFun := fun x ↦ block x i
      map_add' := fun x y ↦ block_add x y i
      map_smul' := fun c x ↦ block_smul c x i }
  exact L.continuous_of_finiteDimensional

theorem block_toEuclideanLin_blockDiagonal' {r : ℕ} {k : Fin r → ℕ}
    (M : ∀ i : Fin r, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ) (x : BlockSpace k) (i : Fin r) :
    block (Matrix.toEuclideanLin (Matrix.blockDiagonal' M) x) i =
      Matrix.toEuclideanLin (M i) (block x i) := by
  ext a
  change ((Matrix.blockDiagonal' M).mulVec x.ofLp) ⟨i, a⟩ =
    ((M i).mulVec (block x i).ofLp) a
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_eq]; rfl
  · intro j _ hji
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hji.symm, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem matOpNorm_blockDiagonal'_le {r : ℕ} {k : Fin r → ℕ}
    (M : ∀ i : Fin r, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i, matOpNorm (M i) ≤ C) :
    matOpNorm (Matrix.blockDiagonal' M) ≤ C := by
  apply matOpNorm_le_of_forall hC
  intro x
  have hsq : ‖Matrix.toEuclideanLin (Matrix.blockDiagonal' M) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [norm_sq_blockSpace_eq_sum, mul_pow, norm_sq_blockSpace_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [block_toEuclideanLin_blockDiagonal']
    have h1 : ‖Matrix.toEuclideanLin (M i) (block x i)‖ ≤ C * ‖block x i‖ :=
      (norm_toEuclideanLin_le (M i) (block x i)).trans
        (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow] at h2
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hC (norm_nonneg x))] at habs

theorem matOpNorm_le_matOpNorm_blockDiagonal' {r : ℕ} {k : Fin r → ℕ}
    (M : ∀ i : Fin r, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ) (i : Fin r) :
    matOpNorm (M i) ≤ matOpNorm (Matrix.blockDiagonal' M) := by
  apply matOpNorm_le_of_forall (matOpNorm_nonneg _)
  intro v
  have h1 : block (Matrix.toEuclideanLin (Matrix.blockDiagonal' M) (blockEmbed i v)) i =
      Matrix.toEuclideanLin (M i) v := by
    rw [block_toEuclideanLin_blockDiagonal', block_blockEmbed_self]
  calc ‖Matrix.toEuclideanLin (M i) v‖
      = ‖block (Matrix.toEuclideanLin (Matrix.blockDiagonal' M) (blockEmbed i v)) i‖ := by rw [h1]
    _ ≤ ‖Matrix.toEuclideanLin (Matrix.blockDiagonal' M) (blockEmbed i v)‖ :=
        norm_block_le _ i
    _ ≤ matOpNorm (Matrix.blockDiagonal' M) * ‖blockEmbed i v‖ :=
        norm_toEuclideanLin_le _ _
    _ = matOpNorm (Matrix.blockDiagonal' M) * ‖v‖ := by rw [norm_blockEmbed]

theorem blockDiagonal'_isSymm {r : ℕ} {k : Fin r → ℕ}
    (M : ∀ i : Fin r, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ)
    (hM : ∀ i, (M i).IsSymm) : (Matrix.blockDiagonal' M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
  congr 1; funext i; exact hM i

theorem blockDiagonal'_isHermitian {r : ℕ} {k : Fin r → ℕ}
    (M : ∀ i : Fin r, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ)
    (hM : ∀ i, (M i).IsSymm) : (Matrix.blockDiagonal' M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact blockDiagonal'_isSymm M hM

theorem blockDiagonal'_inv_eq {r : ℕ} {k : Fin r → ℕ}
    (M N : ∀ i : Fin r, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ)
    (hMN : ∀ i, M i * N i = 1) :
    (Matrix.blockDiagonal' M)⁻¹ = Matrix.blockDiagonal' N := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.blockDiagonal'_mul]
  have h1 : (fun i ↦ M i * N i) = (1 : ∀ i, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ) :=
    funext hMN
  rw [h1, Matrix.blockDiagonal'_one]

theorem blockDiagonal'_cfc {r : ℕ} {k : Fin r → ℕ}
    (M : ∀ i : Fin r, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ)
    (hMi : ∀ i, (M i).IsHermitian) (hM : (Matrix.blockDiagonal' M).IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.blockDiagonal' M) = Matrix.blockDiagonal' (fun i ↦ cfc f (M i)) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro y
  have heig : ∀ (i : Fin r) (j : Fin (k i + 1)),
      Matrix.toEuclideanLin (cfc f (Matrix.blockDiagonal' M))
        (blockEmbed i ((hMi i).eigenvectorBasis j)) =
      Matrix.toEuclideanLin (Matrix.blockDiagonal' (fun i' ↦ cfc f (M i')))
        (blockEmbed i ((hMi i).eigenvectorBasis j)) := by
    intro i j
    set b := (hMi i).eigenvectorBasis
    set μ := (hMi i).eigenvalues j
    have hbv : Matrix.toEuclideanLin (M i) (b j) = μ • b j := by
      ext a
      simpa [toEuclideanLin_ofLp, PiLp.smul_apply, smul_eq_mul, b, μ] using
        congrArg (fun v ↦ v a) ((hMi i).mulVec_eigenvectorBasis j)
    have hM_emb : Matrix.toEuclideanLin (Matrix.blockDiagonal' M) (blockEmbed i (b j)) =
        μ • blockEmbed i (b j) := by
      apply blockSpace_ext; intro i'
      rw [block_toEuclideanLin_blockDiagonal', block_smul]
      by_cases hi : i' = i
      · subst hi; rw [block_blockEmbed_self, hbv]
      · rw [block_blockEmbed_ne hi, map_zero, smul_zero]
    have hlhs : Matrix.toEuclideanLin (cfc f (Matrix.blockDiagonal' M)) (blockEmbed i (b j)) =
        f μ • blockEmbed i (b j) :=
      hM.toEuclideanLin_cfc_apply_of_apply_eq_smul f hM_emb
    have hcfc_i : Matrix.toEuclideanLin (cfc f (M i)) (b j) = f μ • b j :=
      (hMi i).toEuclideanLin_cfc_apply_of_apply_eq_smul f hbv
    have hrhs : Matrix.toEuclideanLin (Matrix.blockDiagonal' (fun i' ↦ cfc f (M i')))
        (blockEmbed i (b j)) = f μ • blockEmbed i (b j) := by
      apply blockSpace_ext; intro i'
      rw [block_toEuclideanLin_blockDiagonal', block_smul]
      by_cases hi : i' = i
      · subst hi; rw [block_blockEmbed_self, hcfc_i]
      · rw [block_blockEmbed_ne hi, map_zero, smul_zero]
    rw [hlhs, hrhs]
  have hy_decomp : y = ∑ i : Fin r, ∑ j : Fin (k i + 1),
      ⟪(hMi i).eigenvectorBasis j, block y i⟫ • blockEmbed i ((hMi i).eigenvectorBasis j) := by
    conv_lhs => rw [← sum_blockEmbed_block y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← (hMi i).eigenvectorBasis.sum_repr' (block y i)]
    rw [blockEmbed_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact blockEmbed_smul i _ _
  conv_lhs => rw [hy_decomp]
  conv_rhs => rw [hy_decomp]
  simp only [map_sum, map_smul, heig]

/-! ### Product Lorentz Cone and Rank-`r` Euclidean Jordan Algebra -/

/-- Product Lorentz cone `ℒ = ℒ^{k 0 + 1} × ⋯ × ℒ^{k (r-1) + 1}` (`main.tex:163`). -/
@[expose] def productLorentzCone {r : ℕ} (k : Fin r → ℕ) : Set (BlockSpace k) :=
  {x | ∀ i, block x i ∈ lorentzCone (k i)}

/-- Interior of the product Lorentz cone `int ℒ = int ℒ^{k 0 + 1} × ⋯ × int ℒ^{k (r-1) + 1}`. -/
@[expose] def productLorentzConeInterior {r : ℕ} (k : Fin r → ℕ) : Set (BlockSpace k) :=
  {x | ∀ i, block x i ∈ lorentzConeInterior (k i)}

theorem mem_productLorentzCone_iff {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k} :
    x ∈ productLorentzCone k ↔ ∀ i, block x i ∈ lorentzCone (k i) :=
  Iff.rfl

theorem mem_productLorentzConeInterior_iff {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k} :
    x ∈ productLorentzConeInterior k ↔ ∀ i, block x i ∈ lorentzConeInterior (k i) :=
  Iff.rfl

theorem mem_productLorentzCone_of_mem_interior {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) : x ∈ productLorentzCone k :=
  fun i ↦ mem_lorentzCone_of_mem_interior (hx i)

theorem interior_productLorentzCone {r : ℕ} (k : Fin r → ℕ) :
    interior (productLorentzCone k) = productLorentzConeInterior k := by
  ext x
  constructor
  · intro hx i
    rw [← interior_lorentzCone, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨ε, hε, hball⟩
    refine ⟨ε, hε, fun v hv ↦ ?_⟩
    have hx' : x + blockEmbed i (v - block x i) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_blockEmbed]
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hmem := hball hx' i
    simpa using hmem
  · intro hx
    have hopen : IsOpen (productLorentzConeInterior k) := by
      have heq : productLorentzConeInterior k =
          ⋂ i : Fin r, (fun y : BlockSpace k ↦ block y i) ⁻¹' lorentzConeInterior (k i) := by
        ext y; simp [productLorentzConeInterior]
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ ?_
      rw [← interior_lorentzCone]
      exact isOpen_interior.preimage (continuous_block i)
    exact mem_interior.mpr
      ⟨productLorentzConeInterior k, fun _ hy ↦ mem_productLorentzCone_of_mem_interior hy,
        hopen, hx⟩

/-- Rank-`r` Jordan identity `e = (e₁; …; eᵣ)` (`main.tex:266`). -/
def blockUnit {r : ℕ} (k : Fin r → ℕ) : BlockSpace k :=
  ofBlocks (fun i ↦ jordanUnit (k i))

@[simp]
theorem block_blockUnit {r : ℕ} (k : Fin r → ℕ) (i : Fin r) :
    block (blockUnit k) i = jordanUnit (k i) := by
  simp [blockUnit]

theorem blockUnit_mem_interior {r : ℕ} (k : Fin r → ℕ) :
    blockUnit k ∈ productLorentzConeInterior k :=
  fun i ↦ by rw [block_blockUnit]; exact jordanUnit_mem_interior (k i)

/-- Rank-`r` block Jordan product `x ∘ y = (x₁ ∘ y₁; …; xᵣ ∘ yᵣ)` (`main.tex:259`). -/
noncomputable def blockMul {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) : BlockSpace k :=
  ofBlocks (fun i ↦ jordanMul (block x i) (block y i))

@[simp]
theorem block_blockMul {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) (i : Fin r) :
    block (blockMul x y) i = jordanMul (block x i) (block y i) := by
  simp [blockMul]

theorem blockMul_comm {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) :
    blockMul x y = blockMul y x := by
  apply blockSpace_ext; intro i; simp [jordanMul_comm]

theorem blockMul_unit_left {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    blockMul (blockUnit k) x = x := by
  apply blockSpace_ext; intro i; simp [jordanMul_unit_left]

theorem blockMul_unit_right {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    blockMul x (blockUnit k) = x := by
  apply blockSpace_ext; intro i; simp [jordanMul_unit_right]

theorem blockMul_add_left {r : ℕ} {k : Fin r → ℕ} (x y z : BlockSpace k) :
    blockMul (x + y) z = blockMul x z + blockMul y z := by
  apply blockSpace_ext; intro i; simp [jordanMul_add_left]

theorem blockMul_add_right {r : ℕ} {k : Fin r → ℕ} (x y z : BlockSpace k) :
    blockMul x (y + z) = blockMul x y + blockMul x z := by
  apply blockSpace_ext; intro i; simp [jordanMul_add_right]

theorem blockMul_smul_left {r : ℕ} {k : Fin r → ℕ} (c : ℝ) (x y : BlockSpace k) :
    blockMul (c • x) y = c • blockMul x y := by
  apply blockSpace_ext; intro i; simp [jordanMul_smul_left]

theorem blockMul_smul_right {r : ℕ} {k : Fin r → ℕ} (c : ℝ) (x y : BlockSpace k) :
    blockMul x (c • y) = c • blockMul x y := by
  apply blockSpace_ext; intro i; simp [jordanMul_smul_right]

/-- Rank-`r` block-diagonal arrow matrix `Arw(x) = ⊕ᵢ Arw(xᵢ)` (`main.tex:262`). -/
@[expose] def blockArw {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    Matrix (BlockIdx k) (BlockIdx k) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ arwMatrix (block x i))

/-- Rank-`r` block-diagonal quadratic representation `Q_x = ⊕ᵢ Q_{xᵢ}` (`main.tex:263`). -/
noncomputable def blockQuadRep {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    Matrix (BlockIdx k) (BlockIdx k) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ quadRep (block x i))

/-- Rank-`r` block-diagonal square-root quadratic representation `T_x = ⊕ᵢ T_{xᵢ}`. -/
noncomputable def blockSqrtQuadRep {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    Matrix (BlockIdx k) (BlockIdx k) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ sqrtQuadRep (block x i))

/-- Blockwise real power `x^p = (x₁^p; …; xᵣ^p)` (`main.tex:271`). -/
noncomputable def blockPow {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) (p : ℝ) : BlockSpace k :=
  ofBlocks (fun i ↦ jordanPow (block x i) p)

/-- Blockwise Jordan inverse `x⁻¹ = (x₁⁻¹; …; xᵣ⁻¹)` (`main.tex:271`). -/
noncomputable def blockInv {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) : BlockSpace k :=
  ofBlocks (fun i ↦ jordanInv (block x i))

/-- Blockwise Jordan square root `x^{1/2} = (x₁^{1/2}; …; xᵣ^{1/2})` (`main.tex:271`). -/
noncomputable def blockSqrt {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) : BlockSpace k :=
  ofBlocks (fun i ↦ jordanSqrt (block x i))

@[simp]
theorem block_blockPow {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) (p : ℝ) (i : Fin r) :
    block (blockPow x p) i = jordanPow (block x i) p := by
  simp [blockPow]

@[simp]
theorem block_blockInv {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) (i : Fin r) :
    block (blockInv x) i = jordanInv (block x i) := by
  simp [blockInv]

@[simp]
theorem block_blockSqrt {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) (i : Fin r) :
    block (blockSqrt x) i = jordanSqrt (block x i) := by
  simp [blockSqrt]

theorem blockInv_mem_interior {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) : blockInv x ∈ productLorentzConeInterior k :=
  fun i ↦ by rw [block_blockInv]; exact jordanInv_mem_interior (hx i)

theorem blockArw_isSymm {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) : (blockArw x).IsSymm :=
  blockDiagonal'_isSymm _ (fun i ↦ arwMatrix_isSymm (block x i))

theorem blockQuadRep_isSymm {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    (blockQuadRep x).IsSymm :=
  blockDiagonal'_isSymm _ (fun i ↦ quadRep_isSymm (block x i))

theorem blockQuadRep_isHermitian {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    (blockQuadRep x).IsHermitian :=
  blockDiagonal'_isHermitian _ (fun i ↦ quadRep_isSymm (block x i))

theorem blockSqrtQuadRep_isSymm {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    (blockSqrtQuadRep x).IsSymm :=
  blockDiagonal'_isSymm _ (fun i ↦ sqrtQuadRep_isSymm (block x i))

theorem blockSqrtQuadRep_isHermitian {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    (blockSqrtQuadRep x).IsHermitian :=
  blockDiagonal'_isHermitian _ (fun i ↦ sqrtQuadRep_isSymm (block x i))

theorem blockArw_toEuclideanLin {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) :
    Matrix.toEuclideanLin (blockArw x) y = blockMul x y := by
  apply blockSpace_ext; intro i
  rw [blockArw, block_toEuclideanLin_blockDiagonal', arwMatrix_toEuclideanLin, block_blockMul]

theorem block_blockQuadRep_apply {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) (i : Fin r) :
    block (Matrix.toEuclideanLin (blockQuadRep x) y) i =
      Matrix.toEuclideanLin (quadRep (block x i)) (block y i) :=
  block_toEuclideanLin_blockDiagonal' _ y i

theorem block_blockSqrtQuadRep_apply {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) (i : Fin r) :
    block (Matrix.toEuclideanLin (blockSqrtQuadRep x) y) i =
      Matrix.toEuclideanLin (sqrtQuadRep (block x i)) (block y i) :=
  block_toEuclideanLin_blockDiagonal' _ y i

theorem blockSqrtQuadRep_unit {r : ℕ} (k : Fin r → ℕ) :
    blockSqrtQuadRep (blockUnit k) = 1 := by
  unfold blockSqrtQuadRep
  have h : (fun i ↦ sqrtQuadRep (block (blockUnit k) i)) =
      (1 : ∀ i, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ) := by
    funext i; rw [block_blockUnit, sqrtQuadRep_unit]; rfl
  rw [h, Matrix.blockDiagonal'_one]

theorem blockSqrtQuadRep_mul_inv {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    blockSqrtQuadRep x * blockSqrtQuadRep (blockInv x) = 1 := by
  unfold blockSqrtQuadRep
  rw [← Matrix.blockDiagonal'_mul]
  have h : (fun i ↦ sqrtQuadRep (block x i) * sqrtQuadRep (block (blockInv x) i)) =
      (1 : ∀ i, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ) := by
    funext i; rw [block_blockInv, sqrtQuadRep_mul_inv (hx i)]; rfl
  rw [h, Matrix.blockDiagonal'_one]

theorem blockSqrtQuadRep_inv_mul {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    blockSqrtQuadRep (blockInv x) * blockSqrtQuadRep x = 1 := by
  unfold blockSqrtQuadRep
  rw [← Matrix.blockDiagonal'_mul]
  have h : (fun i ↦ sqrtQuadRep (block (blockInv x) i) * sqrtQuadRep (block x i)) =
      (1 : ∀ i, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ) := by
    funext i; rw [block_blockInv, sqrtQuadRep_inv_mul (hx i)]; rfl
  rw [h, Matrix.blockDiagonal'_one]

theorem blockSqrtQuadRep_inv_eq {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    (blockSqrtQuadRep x)⁻¹ = blockSqrtQuadRep (blockInv x) :=
  Matrix.inv_eq_right_inv (blockSqrtQuadRep_mul_inv hx)

theorem blockSqrtQuadRep_apply_inv_self {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv x)) x = blockUnit k := by
  apply blockSpace_ext; intro i
  rw [block_blockSqrtQuadRep_apply, block_blockInv, block_blockUnit,
    sqrtQuadRep_apply_self_inv (hx i)]

theorem blockSqrtQuadRep_apply_self_inv {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    Matrix.toEuclideanLin (blockSqrtQuadRep x) (blockInv x) = blockUnit k := by
  apply blockSpace_ext; intro i
  rw [block_blockSqrtQuadRep_apply, block_blockInv, block_blockUnit,
    sqrtQuadRep_apply_inv_self (hx i)]

theorem blockSqrtQuadRep_maps_interior {r : ℕ} {k : Fin r → ℕ} {x y : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) (hy : y ∈ productLorentzConeInterior k) :
    Matrix.toEuclideanLin (blockSqrtQuadRep x) y ∈ productLorentzConeInterior k :=
  fun i ↦ by rw [block_blockSqrtQuadRep_apply]; exact sqrtQuadRep_maps_interior (hx i) (hy i)

theorem blockArw_inv_eq {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    (blockArw x)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (arwMatrix (block x i))⁻¹) := by
  refine blockDiagonal'_inv_eq _ _ fun i ↦ ?_
  rw [arwMatrix_inv_eq (hx i), arwMatrix_mul_arwInv (hx i)]

theorem blockArw_inv_mul_self {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    (blockArw x)⁻¹ * blockArw x = 1 := by
  rw [blockArw_inv_eq hx]; unfold blockArw; rw [← Matrix.blockDiagonal'_mul]
  have h1 : (fun i ↦ (arwMatrix (block x i))⁻¹ * arwMatrix (block x i)) =
      (1 : ∀ i, Matrix (Fin (k i + 1)) (Fin (k i + 1)) ℝ) := by
    funext i; rw [arwMatrix_inv_eq (hx i), arwInv_mul_arwMatrix (hx i)]; rfl
  rw [h1, Matrix.blockDiagonal'_one]

theorem inner_blockSqrtQuadRep {r : ℕ} {k : Fin r → ℕ} (x y z : BlockSpace k) :
    ⟪Matrix.toEuclideanLin (blockSqrtQuadRep x) y, z⟫ =
      ⟪y, Matrix.toEuclideanLin (blockSqrtQuadRep x) z⟫ := by
  have hsym := blockSqrtQuadRep_isSymm x
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change dotProduct z.ofLp ((blockSqrtQuadRep x).mulVec y.ofLp) =
    dotProduct ((blockSqrtQuadRep x).mulVec z.ofLp) y.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    show (blockSqrtQuadRep x).transpose = blockSqrtQuadRep x from hsym]

theorem blockMul_inv_self {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    blockMul x (blockInv x) = blockUnit k := by
  apply blockSpace_ext; intro i
  rw [block_blockMul, block_blockInv, block_blockUnit]
  have hq : 0 < lorentzForm (block x i) := lorentzForm_pos_of_mem_interior (hx i)
  rw [jordanInv_eq_closed_form (ne_of_gt hq), jordanMul_smul_right]
  apply lorentzSpace_ext_head_tail
  · simp only [head_smul, head_jordanMul, inner_eq_head_add_tail, head_ofHeadTail,
      tail_ofHeadTail, inner_neg_right, real_inner_self_eq_norm_sq, head_jordanUnit]
    rw [lorentzForm_eq_head_sq_sub_tail_sq] at hq ⊢
    field_simp [ne_of_gt hq]
    ring
  · simp [smul_neg]

/-! ### Rank-`r` Frobenius Norm, Spectral Norm, and Minimum Eigenvalue -/

/-- Rank-`r` Frobenius norm `‖x‖_F = √(∑ᵢ ‖xᵢ‖_F²) = √2 ‖x‖` (`main.tex:270`). -/
noncomputable def blockFrobNorm {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) : ℝ :=
  Real.sqrt (∑ i : Fin r, frobNorm (block x i) ^ 2)

private theorem univ_fin_nonempty {r : ℕ} (hr : 0 < r) : (Finset.univ : Finset (Fin r)).Nonempty :=
  ⟨⟨0, hr⟩, Finset.mem_univ _⟩

/-- Rank-`r` spectral norm `‖x‖₂ = maxᵢ ‖xᵢ‖₂` (`main.tex:270`; `0` when `r = 0`). -/
noncomputable def blockSpecNorm {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) : ℝ :=
  if h : 0 < r then
    Finset.univ.sup' (univ_fin_nonempty h) (fun i ↦ specNorm (block x i))
  else 0

/-- Minimum of all `2r` Jordan eigenvalues of a rank-`r` block vector (`r > 0`). -/
noncomputable def blockMinEig {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r) (x : BlockSpace k) : ℝ :=
  Finset.univ.inf' (univ_fin_nonempty hr) (fun i ↦ jordanEig2 (block x i))

theorem blockFrobNorm_nonneg {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    0 ≤ blockFrobNorm x :=
  Real.sqrt_nonneg _

theorem blockFrobNorm_sq {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    blockFrobNorm x ^ 2 = ∑ i : Fin r, frobNorm (block x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem blockFrobNorm_eq_sqrt_two_mul_norm {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    blockFrobNorm x = Real.sqrt 2 * ‖x‖ := by
  have hsq : blockFrobNorm x ^ 2 = (Real.sqrt 2 * ‖x‖) ^ 2 := by
    rw [blockFrobNorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      norm_sq_blockSpace_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ frobNorm_sq (block x i)
  exact (sq_eq_sq₀ (blockFrobNorm_nonneg x)
    (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x))).mp hsq

theorem blockFrobNorm_sq_eq_sum_eigs_sq {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    blockFrobNorm x ^ 2 =
      ∑ i : Fin r, (jordanEig1 (block x i) ^ 2 + jordanEig2 (block x i) ^ 2) := by
  rw [blockFrobNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobNorm_eq_sqrt_eig_sq, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

theorem blockFrobNorm_add_le {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) :
    blockFrobNorm (x + y) ≤ blockFrobNorm x + blockFrobNorm y := by
  simp only [blockFrobNorm_eq_sqrt_two_mul_norm]
  have h := mul_le_mul_of_nonneg_left (norm_add_le x y) (Real.sqrt_nonneg 2)
  linarith

theorem blockFrobNorm_sub_rev {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) :
    blockFrobNorm (x - y) = blockFrobNorm (y - x) := by
  simp only [blockFrobNorm_eq_sqrt_two_mul_norm, norm_sub_rev]

theorem blockFrobNorm_smul {r : ℕ} {k : Fin r → ℕ} (c : ℝ) (x : BlockSpace k) :
    blockFrobNorm (c • x) = |c| * blockFrobNorm x := by
  simp only [blockFrobNorm_eq_sqrt_two_mul_norm, norm_smul, Real.norm_eq_abs]; ring

theorem blockFrobNorm_neg {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    blockFrobNorm (-x) = blockFrobNorm x := by
  simp only [blockFrobNorm_eq_sqrt_two_mul_norm, norm_neg]

theorem blockFrobNorm_unit {r : ℕ} (k : Fin r → ℕ) :
    blockFrobNorm (blockUnit k) = Real.sqrt (2 * (r : ℝ)) := by
  have hsq : blockFrobNorm (blockUnit k) ^ 2 = 2 * (r : ℝ) := by
    rw [blockFrobNorm_sq_eq_sum_eigs_sq]
    have h1 : ∀ i : Fin r,
        jordanEig1 (jordanUnit (k i)) ^ 2 + jordanEig2 (jordanUnit (k i)) ^ 2 = 2 := by
      intro i
      rw [jordanEig1_eq_head_add_norm_tail, jordanEig2_eq_head_sub_norm_tail,
        head_jordanUnit, tail_jordanUnit, norm_zero]
      ring
    simp [h1, mul_comm]
  exact (sq_eq_sq₀ (blockFrobNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [hsq, Real.sq_sqrt (mul_nonneg (by norm_num) (Nat.cast_nonneg r))])

theorem blockFrobNorm_toEuclideanLin_le {r : ℕ} {k : Fin r → ℕ}
    (M : Matrix (BlockIdx k) (BlockIdx k) ℝ) (x : BlockSpace k) :
    blockFrobNorm (Matrix.toEuclideanLin M x) ≤ matOpNorm M * blockFrobNorm x := by
  simp only [blockFrobNorm_eq_sqrt_two_mul_norm]
  have h := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le M x) (Real.sqrt_nonneg 2)
  linarith

theorem specNorm_block_le_blockSpecNorm {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) (i : Fin r) :
    specNorm (block x i) ≤ blockSpecNorm x := by
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ i))
  simp only [blockSpecNorm, hr, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ specNorm (block x j)) (Finset.mem_univ i)

theorem blockSpecNorm_nonneg {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    0 ≤ blockSpecNorm x := by
  by_cases hr : 0 < r
  · exact le_trans (specNorm_nonneg _) (specNorm_block_le_blockSpecNorm x ⟨0, hr⟩)
  · simp [blockSpecNorm, hr]

theorem blockSpecNorm_le_iff {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k} {C : ℝ} (hC : 0 ≤ C) :
    blockSpecNorm x ≤ C ↔ ∀ i, specNorm (block x i) ≤ C := by
  by_cases hr : 0 < r
  · simp only [blockSpecNorm, hr, ↓reduceDIte, Finset.sup'_le_iff]
    exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩
  · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
    subst hr0
    simp [blockSpecNorm, hC]

theorem blockSpecNorm_smul {r : ℕ} {k : Fin r → ℕ} (c : ℝ) (x : BlockSpace k) :
    blockSpecNorm (c • x) = |c| * blockSpecNorm x := by
  have hblk : ∀ i : Fin r, specNorm (block (c • x) i) = |c| * specNorm (block x i) := by
    intro i
    simp only [specNorm_eq_abs_head_add_norm_tail, block_smul, head_smul, tail_smul, abs_mul,
      norm_smul, Real.norm_eq_abs, mul_add]
  apply le_antisymm
  · rw [blockSpecNorm_le_iff (mul_nonneg (abs_nonneg c) (blockSpecNorm_nonneg x))]
    intro i; rw [hblk i]
    exact mul_le_mul_of_nonneg_left (specNorm_block_le_blockSpecNorm x i) (abs_nonneg c)
  · by_cases hr : 0 < r
    · rcases Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin r)))
        (univ_fin_nonempty hr) (fun i ↦ specNorm (block x i)) with ⟨i, _, hi⟩
      simp only [blockSpecNorm, hr, ↓reduceDIte]
      rw [hi, ← hblk i]
      exact Finset.le_sup' (fun j ↦ specNorm (block (c • x) j)) (Finset.mem_univ i)
    · simp [blockSpecNorm, hr]

theorem blockSpecNorm_eq_zero_iff {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    blockSpecNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    apply blockSpace_ext; intro i
    have hle : specNorm (block x i) ≤ 0 := h0 ▸ specNorm_block_le_blockSpecNorm x i
    rw [specNorm_eq_abs_head_add_norm_tail] at hle
    have hh : head (block x i) = 0 :=
      abs_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (tail (block x i))]) (abs_nonneg _))
    have ht : tail (block x i) = 0 :=
      norm_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (head (block x i))]) (norm_nonneg _))
    apply lorentzSpace_ext_head_tail <;> simp [hh, ht]
  · intro hx; subst hx
    apply le_antisymm _ (blockSpecNorm_nonneg 0)
    rw [blockSpecNorm_le_iff le_rfl]
    intro i; simp [specNorm_eq_abs_head_add_norm_tail]

theorem blockSpecNorm_unit {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r) :
    blockSpecNorm (blockUnit k) = 1 := by
  apply le_antisymm
  · rw [blockSpecNorm_le_iff (by norm_num)]
    intro i; simp [specNorm_eq_abs_head_add_norm_tail]
  · have h := specNorm_block_le_blockSpecNorm (blockUnit k) ⟨0, hr⟩
    simpa [specNorm_eq_abs_head_add_norm_tail] using h

theorem blockMinEig_le_jordanEig2 {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r) (x : BlockSpace k)
    (i : Fin r) : blockMinEig hr x ≤ jordanEig2 (block x i) :=
  Finset.inf'_le (fun j ↦ jordanEig2 (block x j)) (Finset.mem_univ i)

theorem blockMinEig_le_jordanEig1 {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r) (x : BlockSpace k)
    (i : Fin r) : blockMinEig hr x ≤ jordanEig1 (block x i) :=
  (blockMinEig_le_jordanEig2 hr x i).trans (jordanEig2_le_jordanEig1 (block x i))

theorem le_blockMinEig_iff {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r) {x : BlockSpace k} {c : ℝ} :
    c ≤ blockMinEig hr x ↔ ∀ i, c ≤ jordanEig2 (block x i) := by
  rw [blockMinEig, Finset.le_inf'_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

theorem mem_productLorentzConeInterior_iff_blockMinEig_pos {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r)
    (x : BlockSpace k) :
    x ∈ productLorentzConeInterior k ↔ 0 < blockMinEig hr x := by
  rw [mem_productLorentzConeInterior_iff, blockMinEig, Finset.lt_inf'_iff]
  constructor
  · intro hx i _
    exact ((proposition_lorentzCone_interior_iff (block x i)).mp
      (by rw [interior_lorentzCone]; exact hx i)).2
  · intro h i
    rw [← interior_lorentzCone, proposition_lorentzCone_interior_iff]
    have h2 : 0 < jordanEig2 (block x i) := h i (Finset.mem_univ i)
    exact ⟨lt_of_lt_of_le h2 (jordanEig2_le_jordanEig1 _), h2⟩

theorem blockMinEig_unit {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r) :
    blockMinEig hr (blockUnit k) = 1 := by
  apply le_antisymm
  · have h := blockMinEig_le_jordanEig2 hr (blockUnit k) ⟨0, hr⟩
    simpa [jordanEig2_eq_head_sub_norm_tail] using h
  · rw [le_blockMinEig_iff hr]
    intro i; simp [jordanEig2_eq_head_sub_norm_tail]

theorem blockSpecNorm_blockInv {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r) {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    blockSpecNorm (blockInv x) = (blockMinEig hr x)⁻¹ := by
  have hmin : 0 < blockMinEig hr x :=
    (mem_productLorentzConeInterior_iff_blockMinEig_pos hr x).mp hx
  apply le_antisymm
  · rw [blockSpecNorm_le_iff (inv_nonneg.mpr (le_of_lt hmin))]
    intro i
    rw [block_blockInv, specNorm_jordanInv (hx i)]
    exact inv_anti₀ hmin (blockMinEig_le_jordanEig2 hr x i)
  · rcases Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin r)))
      (univ_fin_nonempty hr) (fun i ↦ jordanEig2 (block x i)) with ⟨i, _, hi⟩
    have h := specNorm_block_le_blockSpecNorm (blockInv x) i
    rw [block_blockInv, specNorm_jordanInv (hx i)] at h
    rw [blockMinEig, hi]
    exact h

/-! ### Claim 1: Algebraic Properties (`main.tex:275-284`) -/

/-- Claim 1(1): subadditivity of the block spectral norm (`main.tex:278`). -/
theorem blockSpecNorm_add_le {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) :
    blockSpecNorm (x + y) ≤ blockSpecNorm x + blockSpecNorm y := by
  rw [blockSpecNorm_le_iff (add_nonneg (blockSpecNorm_nonneg x) (blockSpecNorm_nonneg y))]
  intro i
  rw [block_add]
  exact (specNorm_add_le (block x i) (block y i)).trans
    (add_le_add (specNorm_block_le_blockSpecNorm x i) (specNorm_block_le_blockSpecNorm y i))

/-- Claim 1(2): the spectral norm is bounded by the Frobenius norm (`main.tex:279`). -/
theorem blockSpecNorm_le_blockFrobNorm {r : ℕ} {k : Fin r → ℕ} (x : BlockSpace k) :
    blockSpecNorm x ≤ blockFrobNorm x := by
  rw [blockSpecNorm_le_iff (blockFrobNorm_nonneg x)]
  intro i
  have h1 : specNorm (block x i) ≤ frobNorm (block x i) := specNorm_le_frobNorm (block x i)
  have h2 : frobNorm (block x i) ≤ blockFrobNorm x := by
    rw [blockFrobNorm, ← Real.sqrt_sq (frobNorm_nonneg (block x i))]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (frobNorm (block x j))) (Finset.mem_univ i))
  exact h1.trans h2

/-- Claim 1(3): singular-value two-sided norm bound
`σ_min ‖x‖ ≤ ‖A x‖ ≤ σ_max ‖x‖` (`main.tex:280`). -/
theorem singularValues_norm_bounds {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [Nonempty ι] (A : Matrix ι' ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    let T := Matrix.toEuclideanLin A
    T.singularValues (Fintype.card ι - 1) * ‖x‖ ≤ ‖T x‖ ∧
      ‖T x‖ ≤ T.singularValues 0 * ‖x‖ := by
  classical
  intro T
  set n := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = n := finrank_euclideanSpace
  have hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis hfin
  have hnorm_Tx : ‖T x‖ ^ 2 = ∑ j : Fin n, T.singularValues j ^ 2 * ⟪b j, x⟫ ^ 2 := by
    have h1 : ‖T x‖ ^ 2 = ⟪(LinearMap.adjoint T ∘ₗ T) x, x⟫ := by
      rw [← real_inner_self_eq_norm_sq, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    rw [h1]
    have hx : x = ∑ j : Fin n, ⟪b j, x⟫ • b j := (b.sum_repr' x).symm
    have hAx : (LinearMap.adjoint T ∘ₗ T) x =
        ∑ j : Fin n, (hS.eigenvalues hfin j * ⟪b j, x⟫) • b j := by
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hS.apply_eigenvectorBasis hfin j, smul_smul, mul_comm]; rfl
    rw [hAx, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, T.sq_singularValues_fin hfin j]
    ring
  have hnorm_x : ‖x‖ ^ 2 = ∑ j : Fin n, ⟪b j, x⟫ ^ 2 := by
    have h1 := b.repr.norm_map x
    rw [← h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, OrthonormalBasis.repr_apply_apply]
  have hlow_sq : (T.singularValues (n - 1) * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [mul_pow, hnorm_x, Finset.mul_sum, hnorm_Tx]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hj : (j : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt j.isLt
    exact pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone hj) 2
  have hhigh_sq : ‖T x‖ ^ 2 ≤ (T.singularValues 0 * ‖x‖) ^ 2 := by
    rw [mul_pow, hnorm_x, Finset.mul_sum, hnorm_Tx]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone (Nat.zero_le _)) 2
  constructor
  · have habs := sq_le_sq.mp hlow_sq
    rwa [abs_of_nonneg (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg x)),
      abs_of_nonneg (norm_nonneg _)] at habs
  · have habs := sq_le_sq.mp hhigh_sq
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg x))] at habs

/-- Claim 1(4): Weyl-type lower bound `λ_min(x + y) ≥ λ_min(x) - ‖y‖₂` (`main.tex:281`). -/
theorem blockMinEig_add_ge {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r) (x y : BlockSpace k) :
    blockMinEig hr (x + y) ≥ blockMinEig hr x - blockSpecNorm y := by
  rw [ge_iff_le, le_blockMinEig_iff hr]
  intro i
  rw [block_add]
  have h1 := jordanEig2_add_ge (block x i) (block y i)
  have h2 := blockMinEig_le_jordanEig2 hr x i
  have h3 := specNorm_block_le_blockSpecNorm y i
  linarith

/-- Claim 1(5): submultiplicativity `‖x ∘ y‖_F ≤ ‖x‖₂ · ‖y‖_F` (`main.tex:282`). -/
theorem blockFrobNorm_blockMul_le {r : ℕ} {k : Fin r → ℕ} (x y : BlockSpace k) :
    blockFrobNorm (blockMul x y) ≤ blockSpecNorm x * blockFrobNorm y := by
  have hsq : blockFrobNorm (blockMul x y) ^ 2 ≤ (blockSpecNorm x * blockFrobNorm y) ^ 2 := by
    rw [blockFrobNorm_sq, mul_pow, blockFrobNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [block_blockMul]
    have h1 : frobNorm (jordanMul (block x i) (block y i)) ≤
        blockSpecNorm x * frobNorm (block y i) :=
      (frobNorm_jordanMul_le (block x i) (block y i)).trans
        (mul_le_mul_of_nonneg_right (specNorm_block_le_blockSpecNorm x i) (frobNorm_nonneg _))
    have h2 := pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
    rwa [mul_pow] at h2
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (blockFrobNorm_nonneg _),
    abs_of_nonneg (mul_nonneg (blockSpecNorm_nonneg x) (blockFrobNorm_nonneg y))] at habs

/-- **Claim 1** (`claim:algebraic properties`, `main.tex:275-284`): combined package of all five
algebraic properties of rank-`r` block vectors and matrix singular values. -/
theorem claim1_algebraic_properties {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r)
    (x y : BlockSpace k) {m : ℕ} (A : Matrix (Fin m) (BlockIdx k) ℝ) :
    blockSpecNorm (x + y) ≤ blockSpecNorm x + blockSpecNorm y ∧
    blockSpecNorm x ≤ blockFrobNorm x ∧
    (let T := Matrix.toEuclideanLin A;
      T.singularValues (Fintype.card (BlockIdx k) - 1) * ‖x‖ ≤ ‖T x‖ ∧
        ‖T x‖ ≤ T.singularValues 0 * ‖x‖) ∧
    blockMinEig hr (x + y) ≥ blockMinEig hr x - blockSpecNorm y ∧
    blockFrobNorm (blockMul x y) ≤ blockSpecNorm x * blockFrobNorm y := by
  have : Nonempty (BlockIdx k) := ⟨⟨⟨0, hr⟩, 0⟩⟩
  exact ⟨blockSpecNorm_add_le x y, blockSpecNorm_le_blockFrobNorm x,
    singularValues_norm_bounds A x, blockMinEig_add_ge hr x y, blockFrobNorm_blockMul_le x y⟩

/-! ### Proposition 3: Properties of `Q_x` and `T_x` (`main.tex:288-296`) -/

theorem matOpNorm_blockQuadRep {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    matOpNorm (blockQuadRep x) = blockSpecNorm x ^ 2 := by
  apply le_antisymm
  · refine matOpNorm_blockDiagonal'_le _ (sq_nonneg _) fun i ↦ ?_
    rw [matOpNorm_quadRep (hx i)]
    exact pow_le_pow_left₀ (specNorm_nonneg _) (specNorm_block_le_blockSpecNorm x i) 2
  · by_cases hr : 0 < r
    · rcases Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin r)))
        (univ_fin_nonempty hr) (fun i ↦ specNorm (block x i)) with ⟨i, _, hi⟩
      have h := matOpNorm_le_matOpNorm_blockDiagonal' (fun j ↦ quadRep (block x j)) i
      rw [matOpNorm_quadRep (hx i)] at h
      simp only [blockSpecNorm, hr, ↓reduceDIte, hi]
      exact h
    · simp [blockSpecNorm, hr, matOpNorm_nonneg]

theorem matOpNorm_blockSqrtQuadRep {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    matOpNorm (blockSqrtQuadRep x) = blockSpecNorm x := by
  apply le_antisymm
  · refine matOpNorm_blockDiagonal'_le _ (blockSpecNorm_nonneg x) fun i ↦ ?_
    rw [matOpNorm_sqrtQuadRep (hx i)]
    exact specNorm_block_le_blockSpecNorm x i
  · by_cases hr : 0 < r
    · rcases Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin r)))
        (univ_fin_nonempty hr) (fun i ↦ specNorm (block x i)) with ⟨i, _, hi⟩
      have h := matOpNorm_le_matOpNorm_blockDiagonal' (fun j ↦ sqrtQuadRep (block x j)) i
      rw [matOpNorm_sqrtQuadRep (hx i)] at h
      simp only [blockSpecNorm, hr, ↓reduceDIte, hi]
      exact h
    · simp [blockSpecNorm, hr, matOpNorm_nonneg]

/-- **Proposition 3** (`claim:Properties of Qx`, `main.tex:288-296`): all four properties of the
rank-`r` quadratic representation `Q_x` and its square root `T_x` for `x ∈ int ℒ`. -/
theorem proposition3_quadRep_properties {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    (Matrix.toEuclideanLin (blockQuadRep x) (blockUnit k) = blockMul x x ∧
      Matrix.toEuclideanLin (blockSqrtQuadRep x) (blockUnit k) = x) ∧
    (blockQuadRep (blockInv x) = (blockQuadRep x)⁻¹ ∧
      ∀ p : ℝ, blockQuadRep (blockPow x p) = cfc (fun t : ℝ ↦ t ^ p) (blockQuadRep x)) ∧
    (matOpNorm (blockQuadRep x) = blockSpecNorm x ^ 2 ∧
      matOpNorm (blockSqrtQuadRep x) = blockSpecNorm x) ∧
    ((Matrix.toEuclideanLin (blockQuadRep x)) '' productLorentzCone k = productLorentzCone k ∧
      (Matrix.toEuclideanLin (blockQuadRep x)) '' productLorentzConeInterior k =
        productLorentzConeInterior k) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨matOpNorm_blockQuadRep hx, matOpNorm_blockSqrtQuadRep hx⟩,
    ⟨?_, ?_⟩⟩
  · apply blockSpace_ext; intro i
    rw [block_blockQuadRep_apply, block_blockUnit, block_blockMul, quadRep_apply_unit]
  · apply blockSpace_ext; intro i
    rw [block_blockSqrtQuadRep_apply, block_blockUnit,
      sqrtQuadRep_apply_unit (mem_lorentzCone_of_mem_interior (hx i))]
  · symm
    refine blockDiagonal'_inv_eq _ _ fun i ↦ ?_
    rw [block_blockInv, quadRep_mul_quadRep_inv (hx i)]
  · intro p
    unfold blockQuadRep
    rw [blockDiagonal'_cfc _ (fun i ↦ quadRep_isHermitian (block x i))
      (blockQuadRep_isHermitian x) (fun t ↦ t ^ p)]
    congr 1; funext i
    rw [block_blockPow, quadRep_jordanPow_eq_cfc (hx i) p]
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ i
      rw [block_blockQuadRep_apply]
      exact quadRep_maps_lorentzCone (hx i) (hz i)
    · intro hy
      refine ⟨Matrix.toEuclideanLin (blockQuadRep (blockInv x)) y, fun i ↦ ?_, ?_⟩
      · rw [block_blockQuadRep_apply, block_blockInv]
        exact quadRep_maps_lorentzCone (jordanInv_mem_interior (hx i)) (hy i)
      · apply blockSpace_ext; intro i
        rw [block_blockQuadRep_apply, block_blockQuadRep_apply, block_blockInv,
          ← toEuclideanLin_mul, quadRep_mul_quadRep_inv (hx i), toEuclideanLin_one]
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ i
      rw [block_blockQuadRep_apply]
      exact quadRep_maps_interior (hx i) (hz i)
    · intro hy
      refine ⟨Matrix.toEuclideanLin (blockQuadRep (blockInv x)) y, fun i ↦ ?_, ?_⟩
      · rw [block_blockQuadRep_apply, block_blockInv]
        exact quadRep_maps_interior (jordanInv_mem_interior (hx i)) (hy i)
      · apply blockSpace_ext; intro i
        rw [block_blockQuadRep_apply, block_blockQuadRep_apply, block_blockInv,
          ← toEuclideanLin_mul, quadRep_mul_quadRep_inv (hx i), toEuclideanLin_one]

/-! ### Rank-`r` Auxiliary Operator `R_{xs}` (Claim 3) and Inverse Perturbation -/

/-- Rank-`r` Monteiro–Tsuchiya auxiliary operator
`R_{xs} = T_x Arw(x)⁻¹ Arw(s) T_x` (`main.tex:547`). -/
@[expose] noncomputable def blockRxs {r : ℕ} {k : Fin r → ℕ} (x s : BlockSpace k) :
    Matrix (BlockIdx k) (BlockIdx k) ℝ :=
  blockSqrtQuadRep x * (blockArw x)⁻¹ * blockArw s * blockSqrtQuadRep x

theorem blockRxs_eq_blockDiagonal' {r : ℕ} {k : Fin r → ℕ} {x s : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    blockRxs x s = Matrix.blockDiagonal' (fun i ↦ rxsBlock (block x i) (block s i)) := by
  unfold blockRxs
  rw [blockArw_inv_eq hx]
  unfold blockSqrtQuadRep blockArw
  simp only [← Matrix.blockDiagonal'_mul]
  rfl

theorem blockRxs_eq {r : ℕ} {k : Fin r → ℕ} (x s : BlockSpace k) :
    blockRxs x s = blockSqrtQuadRep x * (blockArw x)⁻¹ * blockArw s * blockSqrtQuadRep x := rfl

/-- Sharp rank-`r` bound `‖R_{xs} - ν I‖₂ ≤ 2 ‖T_x s - ν e‖_F`. -/
theorem matOpNorm_blockRxs_sub_le {r : ℕ} {k : Fin r → ℕ} {x s : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) (ν : ℝ) :
    matOpNorm (blockRxs x s - ν • (1 : Matrix (BlockIdx k) (BlockIdx k) ℝ)) ≤
      2 * blockFrobNorm (Matrix.toEuclideanLin (blockSqrtQuadRep x) s - ν • blockUnit k) := by
  have hdiff : blockRxs x s - ν • (1 : Matrix (BlockIdx k) (BlockIdx k) ℝ) =
      Matrix.blockDiagonal' (fun i ↦ rxsBlock (block x i) (block s i) - ν • 1) := by
    rw [blockRxs_eq_blockDiagonal' hx, ← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_smul,
      ← Matrix.blockDiagonal'_sub]
    rfl
  rw [hdiff]
  refine matOpNorm_blockDiagonal'_le _ (mul_nonneg (by norm_num) (blockFrobNorm_nonneg _))
    fun i ↦ ?_
  calc matOpNorm (rxsBlock (block x i) (block s i) - ν • 1)
      ≤ 2 * frobNorm (Matrix.toEuclideanLin (sqrtQuadRep (block x i)) (block s i) -
          ν • jordanUnit (k i)) := matOpNorm_rxsBlock_sub_le (hx i) ν
    _ ≤ 2 * blockFrobNorm (Matrix.toEuclideanLin (blockSqrtQuadRep x) s - ν • blockUnit k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [blockFrobNorm, ← Real.sqrt_sq (frobNorm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have hblk : block (Matrix.toEuclideanLin (blockSqrtQuadRep x) s - ν • blockUnit k) i =
            Matrix.toEuclideanLin (sqrtQuadRep (block x i)) (block s i) - ν • jordanUnit (k i) := by
          rw [block_sub, block_blockSqrtQuadRep_apply, block_smul, block_blockUnit]
        rw [← hblk]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (frobNorm (block _ j))) (Finset.mem_univ i)

/-- Rank-`r` inverse Lipschitz bound:
`‖u⁻¹ - v⁻¹‖_F ≤ ‖u⁻¹‖₂ · ‖v⁻¹‖₂ · ‖u - v‖_F` for `u, v ∈ int ℒ`. -/
theorem blockFrobNorm_inv_sub_le {r : ℕ} {k : Fin r → ℕ} {u v : BlockSpace k}
    (hu : u ∈ productLorentzConeInterior k) (hv : v ∈ productLorentzConeInterior k) :
    blockFrobNorm (blockInv u - blockInv v) ≤
      blockSpecNorm (blockInv u) * blockSpecNorm (blockInv v) * blockFrobNorm (u - v) := by
  have hnn : 0 ≤ blockSpecNorm (blockInv u) * blockSpecNorm (blockInv v) * blockFrobNorm (u - v) :=
    mul_nonneg (mul_nonneg (blockSpecNorm_nonneg _) (blockSpecNorm_nonneg _))
      (blockFrobNorm_nonneg _)
  have hsq : blockFrobNorm (blockInv u - blockInv v) ^ 2 ≤
      (blockSpecNorm (blockInv u) * blockSpecNorm (blockInv v) * blockFrobNorm (u - v)) ^ 2 := by
    rw [blockFrobNorm_sq, mul_pow, blockFrobNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [block_sub, block_blockInv, block_blockInv, block_sub]
    have h1 : frobNorm (jordanInv (block u i) - jordanInv (block v i)) ≤
        (blockSpecNorm (blockInv u) * blockSpecNorm (blockInv v)) *
          frobNorm (block u i - block v i) := by
      calc frobNorm (jordanInv (block u i) - jordanInv (block v i))
          ≤ specNorm (jordanInv (block u i)) * specNorm (jordanInv (block v i)) *
              frobNorm (block u i - block v i) :=
            frobNorm_jordanInv_sub_le (hu i) (hv i)
        _ ≤ (blockSpecNorm (blockInv u) * blockSpecNorm (blockInv v)) *
              frobNorm (block u i - block v i) := by
            refine mul_le_mul_of_nonneg_right ?_ (frobNorm_nonneg _)
            exact mul_le_mul
              (by simpa [block_blockInv] using specNorm_block_le_blockSpecNorm (blockInv u) i)
              (by simpa [block_blockInv] using specNorm_block_le_blockSpecNorm (blockInv v) i)
              (specNorm_nonneg _) (blockSpecNorm_nonneg _)
    have h2 := pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
    rwa [mul_pow] at h2
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (blockFrobNorm_nonneg _), abs_of_nonneg hnn] at habs

/-! ### SOCP Formulation, Weak Duality, Central Path, and Lemma 1 -/

/-- Second-order cone program (`prob:SOCP primal` and `prob:SOCP dual`, `main.tex:167-189`)
of rank `r`, block sizes `k i + 1`, and `m` linear equality constraints. -/
@[ext]
structure SOCP {r : ℕ} (k : Fin r → ℕ) (m : ℕ) where
  /-- Constraint matrix `A ∈ ℝ^{m × n}` where `n = ∑ᵢ (k i + 1)`. -/
  A : Matrix (Fin m) (BlockIdx k) ℝ
  /-- Right-hand side `b ∈ ℝ^m`. -/
  b : EuclideanSpace ℝ (Fin m)
  /-- Cost vector `c ∈ ℝ^n`. -/
  c : BlockSpace k

/-- Primal feasibility of `x` for the SOCP (`A x = b` and `x ∈ ℒ`). -/
@[expose] def SOCP.IsPrimalFeasible {r m : ℕ} {k : Fin r → ℕ} (P : SOCP k m)
    (x : BlockSpace k) : Prop :=
  Matrix.toEuclideanLin P.A x = P.b ∧ x ∈ productLorentzCone k

/-- Dual feasibility of `(y, s)` for the SOCP (`Aᵀ y + s = c` and `s ∈ ℒ`). -/
@[expose] def SOCP.IsDualFeasible {r m : ℕ} {k : Fin r → ℕ} (P : SOCP k m)
    (y : EuclideanSpace ℝ (Fin m)) (s : BlockSpace k) : Prop :=
  Matrix.toEuclideanLin P.A.transpose y + s = P.c ∧ s ∈ productLorentzCone k

/-- Primal-dual feasibility of `(x, y, s)` (`main.tex:189`). -/
@[expose] def SOCP.IsFeasible {r m : ℕ} {k : Fin r → ℕ} (P : SOCP k m)
    (x : BlockSpace k) (y : EuclideanSpace ℝ (Fin m)) (s : BlockSpace k) : Prop :=
  P.IsPrimalFeasible x ∧ P.IsDualFeasible y s

/-- Primal-dual strict feasibility of `(x, y, s)` (`main.tex:189`). -/
@[expose] def SOCP.IsStrictlyFeasible {r m : ℕ} {k : Fin r → ℕ} (P : SOCP k m)
    (x : BlockSpace k) (y : EuclideanSpace ℝ (Fin m)) (s : BlockSpace k) : Prop :=
  P.IsFeasible x y s ∧ x ∈ productLorentzConeInterior k ∧ s ∈ productLorentzConeInterior k

/-- Duality gap `μ(x, s) = (1 / r) ⟨x, s⟩` (`main.tex:189`). -/
@[expose] noncomputable def dualityGap {r : ℕ} {k : Fin r → ℕ} (x s : BlockSpace k) : ℝ :=
  ⟪x, s⟫ / (r : ℝ)

theorem dualityGap_eq {r : ℕ} {k : Fin r → ℕ} (x s : BlockSpace k) :
    dualityGap x s = ⟪x, s⟫ / (r : ℝ) := rfl

/-- Distance from the central path `d(x, s, ν) = ‖T_x s - ν e‖_F` (`main.tex:434`). -/
@[expose] noncomputable def centralPathDist {r : ℕ} {k : Fin r → ℕ}
    (x s : BlockSpace k) (ν : ℝ) : ℝ :=
  blockFrobNorm (Matrix.toEuclideanLin (blockSqrtQuadRep x) s - ν • blockUnit k)

theorem centralPathDist_eq {r : ℕ} {k : Fin r → ℕ} (x s : BlockSpace k) (ν : ℝ) :
    centralPathDist x s ν =
      blockFrobNorm (Matrix.toEuclideanLin (blockSqrtQuadRep x) s - ν • blockUnit k) := rfl

/-- Central path `η`-neighborhood `𝒩_η(ν)` (`main.tex:435-437`). -/
@[expose] def centralPathNbhd {r m : ℕ} {k : Fin r → ℕ} (P : SOCP k m) (η ν : ℝ) :
    Set (BlockSpace k × EuclideanSpace ℝ (Fin m) × BlockSpace k) :=
  {p | P.IsStrictlyFeasible p.1 p.2.1 p.2.2 ∧ centralPathDist p.1 p.2.2 ν ≤ η * ν}

/-- **Claim 3** (`claim:R_xs bound`, `main.tex:548-553`): if `d(x, s, ν) ≤ η ν`, then
`‖R_{xs} - ν I‖₂ ≤ 3 η ν` (via our sharp `2 η ν` estimate). -/
theorem claim3_Rxs_bound {r : ℕ} {k : Fin r → ℕ} {x s : BlockSpace k} {η ν : ℝ}
    (hx : x ∈ productLorentzConeInterior k) (hη : 0 ≤ η) (hν : 0 ≤ ν)
    (hd : centralPathDist x s ν ≤ η * ν) :
    matOpNorm (blockRxs x s - ν • (1 : Matrix (BlockIdx k) (BlockIdx k) ℝ)) ≤ 3 * η * ν := by
  have h1 := matOpNorm_blockRxs_sub_le (s := s) hx ν
  have h2 : 0 ≤ η * ν := mul_nonneg hη hν
  change matOpNorm (blockRxs x s - ν • 1) ≤ 2 * centralPathDist x s ν at h1
  linarith

theorem inner_nonneg_of_mem_lorentzCone {k : ℕ} {x s : LorentzSpace k}
    (hx : x ∈ lorentzCone k) (hs : s ∈ lorentzCone k) : 0 ≤ ⟪x, s⟫ := by
  rw [inner_eq_head_add_tail]
  have h1 : ‖tail x‖ ≤ head x := mem_lorentzCone_iff.mp hx
  have h2 : ‖tail s‖ ≤ head s := mem_lorentzCone_iff.mp hs
  have hcs : -⟪tail x, tail s⟫ ≤ ‖tail x‖ * ‖tail s‖ := by
    have := neg_le.mp (abs_le.mp (abs_real_inner_le_norm (tail x) (tail s))).1
    linarith
  have hmul : ‖tail x‖ * ‖tail s‖ ≤ head x * head s :=
    mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)
  linarith

theorem inner_pos_of_mem_lorentzConeInterior {k : ℕ} {x s : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) (hs : s ∈ lorentzConeInterior k) : 0 < ⟪x, s⟫ := by
  rw [inner_eq_head_add_tail]
  have h1 : ‖tail x‖ < head x := mem_lorentzConeInterior_iff.mp hx
  have h2 : ‖tail s‖ < head s := mem_lorentzConeInterior_iff.mp hs
  have hcs : -⟪tail x, tail s⟫ ≤ ‖tail x‖ * ‖tail s‖ := by
    have := neg_le.mp (abs_le.mp (abs_real_inner_le_norm (tail x) (tail s))).1
    linarith
  have hmul : ‖tail x‖ * ‖tail s‖ < head x * head s :=
    mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
  linarith

theorem inner_nonneg_of_mem_productLorentzCone {r : ℕ} {k : Fin r → ℕ} {x s : BlockSpace k}
    (hx : x ∈ productLorentzCone k) (hs : s ∈ productLorentzCone k) : 0 ≤ ⟪x, s⟫ := by
  rw [inner_blockSpace_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ inner_nonneg_of_mem_lorentzCone (hx i) (hs i)

theorem dualityGap_pos {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r) {x s : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) (hs : s ∈ productLorentzConeInterior k) :
    0 < dualityGap x s := by
  unfold dualityGap
  refine div_pos ?_ (Nat.cast_pos.mpr hr)
  rw [inner_blockSpace_eq_sum]
  exact Finset.sum_pos (fun i _ ↦ inner_pos_of_mem_lorentzConeInterior (hx i) (hs i))
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩

theorem inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ⟪Matrix.toEuclideanLin A.transpose y, x⟫ = ⟪y, Matrix.toEuclideanLin A x⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change dotProduct x.ofLp (A.transpose.mulVec y.ofLp) = dotProduct (A.mulVec x.ofLp) y.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Weak duality for SOCP: for any feasible `(x, y, s)`,
`⟨c, x⟩ - ⟨b, y⟩ = ⟨x, s⟩ ≥ 0`. -/
theorem SOCP.weak_duality {r m : ℕ} {k : Fin r → ℕ} (P : SOCP k m)
    {x : BlockSpace k} {y : EuclideanSpace ℝ (Fin m)} {s : BlockSpace k}
    (h : P.IsFeasible x y s) :
    ⟪P.c, x⟫ - ⟪P.b, y⟫ = ⟪x, s⟫ ∧ ⟪P.b, y⟫ ≤ ⟪P.c, x⟫ := by
  have hgap : ⟪P.c, x⟫ - ⟪P.b, y⟫ = ⟪x, s⟫ := by
    rw [← h.2.1, ← h.1.1, inner_add_left, inner_toEuclideanLin_transpose,
      real_inner_comm y (Matrix.toEuclideanLin P.A x), real_inner_comm s x]
    ring
  have hnn : 0 ≤ ⟪x, s⟫ := inner_nonneg_of_mem_productLorentzCone h.1.2 h.2.2
  exact ⟨hgap, by linarith⟩

theorem inner_eq_sum_eigs_div_two {r : ℕ} {k : Fin r → ℕ} {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) (s : BlockSpace k) :
    ⟪x, s⟫ = (1 / 2 : ℝ) *
      ∑ i : Fin r, (jordanEig1 (block (Matrix.toEuclideanLin (blockSqrtQuadRep x) s) i) +
        jordanEig2 (block (Matrix.toEuclideanLin (blockSqrtQuadRep x) s) i)) := by
  have h1 : ⟪x, s⟫ = ⟪blockUnit k, Matrix.toEuclideanLin (blockSqrtQuadRep x) s⟫ := by
    have hinv : Matrix.toEuclideanLin (blockSqrtQuadRep x) (blockUnit k) = x := by
      apply blockSpace_ext; intro i
      rw [block_blockSqrtQuadRep_apply, block_blockUnit,
        sqrtQuadRep_apply_unit (mem_lorentzCone_of_mem_interior (hx i))]
    conv_lhs => rw [← hinv]
    exact inner_blockSqrtQuadRep x (blockUnit k) s
  rw [h1, inner_blockSpace_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [block_blockUnit, inner_eq_head_add_tail, head_jordanUnit, tail_jordanUnit,
    inner_zero_left, one_mul, add_zero, jordanEig1_add_jordanEig2]
  ring

/-- Pythagorean identity for `centralPathDist`: centering at the actual duality gap `μ = ⟨x, s⟩ / r`
strictly minimizes `d(x, s, ν)²`, with excess `2 r (μ - ν)²`. -/
theorem centralPathDist_sq_pythagoras {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r)
    {x s : BlockSpace k} (hx : x ∈ productLorentzConeInterior k) (ν : ℝ) :
    centralPathDist x s ν ^ 2 =
      centralPathDist x s (dualityGap x s) ^ 2 + 2 * (r : ℝ) * (dualityGap x s - ν) ^ 2 := by
  set z := Matrix.toEuclideanLin (blockSqrtQuadRep x) s
  set μ := dualityGap x s
  have hdiff : z - ν • blockUnit k = (z - μ • blockUnit k) + (μ - ν) • blockUnit k := by
    rw [sub_smul]; abel
  have horth : ⟪z - μ • blockUnit k, blockUnit k⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left]
    have hze : ⟪z, blockUnit k⟫ = ⟪x, s⟫ := by
      have hinv : Matrix.toEuclideanLin (blockSqrtQuadRep x) (blockUnit k) = x := by
        apply blockSpace_ext; intro i
        rw [block_blockSqrtQuadRep_apply, block_blockUnit,
          sqrtQuadRep_apply_unit (mem_lorentzCone_of_mem_interior (hx i))]
      rw [real_inner_comm, ← inner_blockSqrtQuadRep, hinv]
    have hee : ⟪blockUnit k, blockUnit k⟫ = (r : ℝ) := by
      rw [inner_blockSpace_eq_sum]
      have h1 : ∀ i : Fin r, ‖jordanUnit (k i)‖ ^ 2 = 1 := by
        intro i; rw [norm_sq_eq_head_sq_add_tail_sq]; simp
      simp [h1]
    have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr)
    rw [hze, hee]; dsimp only [μ, dualityGap]; field_simp [hrne]; ring
  have horth' : ⟪blockUnit k, z - μ • blockUnit k⟫ = 0 := by
    rw [real_inner_comm]; exact horth
  have hnorm_e : ‖blockUnit k‖ ^ 2 = (r : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_blockSpace_eq_sum]
    have h1 : ∀ i : Fin r, ‖jordanUnit (k i)‖ ^ 2 = 1 := by
      intro i; rw [norm_sq_eq_head_sq_add_tail_sq]; simp
    simp [h1]
  unfold centralPathDist
  change blockFrobNorm (z - ν • blockUnit k) ^ 2 =
    blockFrobNorm (z - μ • blockUnit k) ^ 2 + 2 * (r : ℝ) * (μ - ν) ^ 2
  rw [blockFrobNorm_eq_sqrt_two_mul_norm, blockFrobNorm_eq_sqrt_two_mul_norm, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hdiff, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, horth, horth',
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm_e]
  ring

/-- Scaling invariance of the central-path distance:
`d(T_w u, μ T_w⁻¹ v, μ σ) = μ d(u, v, σ)` for `w, u, v ∈ int ℒ` and `μ > 0`. -/
theorem centralPathDist_scale_invariant {r : ℕ} {k : Fin r → ℕ}
    {w u v : BlockSpace k} (hw : w ∈ productLorentzConeInterior k)
    (hu : u ∈ productLorentzConeInterior k)
    {μ : ℝ} (hμ : 0 < μ) (σ : ℝ) :
    centralPathDist (Matrix.toEuclideanLin (blockSqrtQuadRep w) u)
      (μ • Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv w)) v) (μ * σ) =
      μ * centralPathDist u v σ := by
  have hsq : centralPathDist (Matrix.toEuclideanLin (blockSqrtQuadRep w) u)
      (μ • Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv w)) v) (μ * σ) ^ 2 =
      (μ * centralPathDist u v σ) ^ 2 := by
    unfold centralPathDist
    rw [mul_pow, blockFrobNorm_sq_eq_sum_eigs_sq, blockFrobNorm_sq_eq_sum_eigs_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq := eigs_sqrtQuadRep_scale_invariant (v := block v i) (hw i) (hu i)
    have hshift : ∀ (z : LorentzSpace (k i)) (c : ℝ),
        jordanEig1 (z - c • jordanUnit (k i)) = jordanEig1 z - c ∧
        jordanEig2 (z - c • jordanUnit (k i)) = jordanEig2 z - c := by
      intro z c
      simp only [jordanEig1_eq_head_add_norm_tail, jordanEig2_eq_head_sub_norm_tail,
        head_sub, head_smul, head_jordanUnit, tail_sub, tail_smul, tail_jordanUnit,
        smul_zero, sub_zero, mul_one]
      exact ⟨by ring, by ring⟩
    have hblkL : block (Matrix.toEuclideanLin
          (blockSqrtQuadRep (Matrix.toEuclideanLin (blockSqrtQuadRep w) u))
          (μ • Matrix.toEuclideanLin (blockSqrtQuadRep (blockInv w)) v) - (μ * σ) • blockUnit k) i =
        μ • (Matrix.toEuclideanLin (sqrtQuadRep (Matrix.toEuclideanLin (sqrtQuadRep (block w i))
            (block u i)))
          (Matrix.toEuclideanLin (sqrtQuadRep (jordanInv (block w i))) (block v i)) -
          σ • jordanUnit (k i)) := by
      rw [block_sub, block_smul, block_blockUnit, block_blockSqrtQuadRep_apply,
        block_smul, block_blockSqrtQuadRep_apply, block_blockSqrtQuadRep_apply,
        block_blockInv, map_smul, smul_sub, smul_smul]
    have hblkR : block (Matrix.toEuclideanLin (blockSqrtQuadRep u) v - σ • blockUnit k) i =
        Matrix.toEuclideanLin (sqrtQuadRep (block u i)) (block v i) - σ • jordanUnit (k i) := by
      rw [block_sub, block_blockSqrtQuadRep_apply, block_smul, block_blockUnit]
    have hscale : ∀ (z : LorentzSpace (k i)),
        jordanEig1 (μ • z) = μ * jordanEig1 z ∧ jordanEig2 (μ • z) = μ * jordanEig2 z := by
      intro z
      simp only [jordanEig1_eq_head_add_norm_tail, jordanEig2_eq_head_sub_norm_tail,
        head_smul, tail_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
      exact ⟨by ring, by ring⟩
    rw [hblkL, hblkR, (hscale _).1, (hscale _).2, (hshift _ σ).1, (hshift _ σ).2,
      (hshift _ σ).1, (hshift _ σ).2, heq.1, heq.2]
    ring
  exact (sq_eq_sq₀ (blockFrobNorm_nonneg _)
    (mul_nonneg (le_of_lt hμ) (blockFrobNorm_nonneg _))).mp hsq

/-- **Lemma 1** (`lemma:Properties of the central path`, `main.tex:439-480`):
1. `|⟨x, s⟩ - r ν| ≤ √(r / 2) · d(x, s, ν)`.
2. Symmetry `d(x, s, ν) = d(s, x, ν)`.
3. For `r > 0` and `μ = ⟨x, s⟩ / r`, if `d(x, s, μ) ≤ η μ` then
   `(1 + η) ‖s⁻¹‖₂ ≥ ‖μ⁻¹ x‖₂`. -/
theorem lemma1_central_path_properties {r : ℕ} {k : Fin r → ℕ}
    {x s : BlockSpace k} (hx : x ∈ productLorentzConeInterior k)
    (hs : s ∈ productLorentzConeInterior k) (ν : ℝ) :
    (|⟪x, s⟫ - (r : ℝ) * ν| ≤ Real.sqrt ((r : ℝ) / 2) * centralPathDist x s ν) ∧
    (centralPathDist x s ν = centralPathDist s x ν) ∧
    (∀ (_ : 0 < r) (η : ℝ), 0 ≤ η →
      centralPathDist x s (dualityGap x s) ≤ η * dualityGap x s →
      blockSpecNorm ((dualityGap x s)⁻¹ • x) ≤ (1 + η) * blockSpecNorm (blockInv s)) := by
  have hsym : centralPathDist x s ν = centralPathDist s x ν := by
    have hsq : centralPathDist x s ν ^ 2 = centralPathDist s x ν ^ 2 := by
      unfold centralPathDist
      rw [blockFrobNorm_sq_eq_sum_eigs_sq, blockFrobNorm_sq_eq_sum_eigs_sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he := eigs_sqrtQuadRep_symm (hx i) (hs i)
      simp only [block_sub, block_blockSqrtQuadRep_apply, block_smul, block_blockUnit,
        jordanEig1_eq_head_add_norm_tail, jordanEig2_eq_head_sub_norm_tail,
        head_sub, head_smul, head_jordanUnit, tail_sub, tail_smul, tail_jordanUnit,
        smul_zero, sub_zero, mul_one]
      have h1 : head (Matrix.toEuclideanLin (sqrtQuadRep (block x i)) (block s i)) - ν +
            ‖tail (Matrix.toEuclideanLin (sqrtQuadRep (block x i)) (block s i))‖ =
          jordanEig1 (Matrix.toEuclideanLin (sqrtQuadRep (block x i)) (block s i)) - ν := by
        rw [jordanEig1_eq_head_add_norm_tail]; ring
      have h2 : head (Matrix.toEuclideanLin (sqrtQuadRep (block x i)) (block s i)) - ν -
            ‖tail (Matrix.toEuclideanLin (sqrtQuadRep (block x i)) (block s i))‖ =
          jordanEig2 (Matrix.toEuclideanLin (sqrtQuadRep (block x i)) (block s i)) - ν := by
        rw [jordanEig2_eq_head_sub_norm_tail]; ring
      have h3 : head (Matrix.toEuclideanLin (sqrtQuadRep (block s i)) (block x i)) - ν +
            ‖tail (Matrix.toEuclideanLin (sqrtQuadRep (block s i)) (block x i))‖ =
          jordanEig1 (Matrix.toEuclideanLin (sqrtQuadRep (block s i)) (block x i)) - ν := by
        rw [jordanEig1_eq_head_add_norm_tail]; ring
      have h4 : head (Matrix.toEuclideanLin (sqrtQuadRep (block s i)) (block x i)) - ν -
            ‖tail (Matrix.toEuclideanLin (sqrtQuadRep (block s i)) (block x i))‖ =
          jordanEig2 (Matrix.toEuclideanLin (sqrtQuadRep (block s i)) (block x i)) - ν := by
        rw [jordanEig2_eq_head_sub_norm_tail]; ring
      rw [h1, h2, h3, h4, he.1, he.2]
    exact (sq_eq_sq₀ (blockFrobNorm_nonneg _) (blockFrobNorm_nonneg _)).mp hsq
  refine ⟨?_, hsym, ?_⟩
  · by_cases hr : 0 < r
    · have hpyth := centralPathDist_sq_pythagoras (s := s) hr hx ν
      have hsq : |⟪x, s⟫ - (r : ℝ) * ν| ^ 2 ≤
          (Real.sqrt ((r : ℝ) / 2) * centralPathDist x s ν) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg r) (by norm_num)), hpyth]
        have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr)
        have hgap : ⟪x, s⟫ - (r : ℝ) * ν = (r : ℝ) * (dualityGap x s - ν) := by
          unfold dualityGap; field_simp [hrne]
        rw [hgap]
        have hnn : 0 ≤ (r : ℝ) / 2 * centralPathDist x s (dualityGap x s) ^ 2 :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg r) (by norm_num)) (sq_nonneg _)
        nlinarith [sq_nonneg (dualityGap x s - ν)]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (abs_nonneg _),
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (show 0 ≤ centralPathDist x s ν from blockFrobNorm_nonneg _))] at habs
    · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
      subst hr0
      have hx0 : x = 0 := blockSpace_ext fun i ↦ Fin.elim0 i
      simp [hx0]
  · intro hr η _ hd
    set μ := dualityGap x s
    have hμ : 0 < μ := dualityGap_pos hr hx hs
    have hd_sym : centralPathDist s x μ ≤ η * μ := by
      have hsym_μ : centralPathDist x s μ = centralPathDist s x μ := by
        have hsq : centralPathDist x s μ ^ 2 = centralPathDist s x μ ^ 2 := by
          unfold centralPathDist
          rw [blockFrobNorm_sq_eq_sum_eigs_sq, blockFrobNorm_sq_eq_sum_eigs_sq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have he := eigs_sqrtQuadRep_symm (hx i) (hs i)
          have hs1 : ∀ (z : LorentzSpace (k i)),
              jordanEig1 (z - μ • jordanUnit (k i)) = jordanEig1 z - μ ∧
              jordanEig2 (z - μ • jordanUnit (k i)) = jordanEig2 z - μ := fun z ↦ by
            simp only [jordanEig1_eq_head_add_norm_tail, jordanEig2_eq_head_sub_norm_tail,
              head_sub, head_smul, head_jordanUnit, tail_sub, tail_smul, tail_jordanUnit,
              smul_zero, sub_zero, mul_one]
            exact ⟨by ring, by ring⟩
          simp only [block_sub, block_blockSqrtQuadRep_apply, block_smul, block_blockUnit,
            (hs1 _).1, (hs1 _).2, he.1, he.2]
        exact (sq_eq_sq₀ (blockFrobNorm_nonneg _) (blockFrobNorm_nonneg _)).mp hsq
      rwa [← hsym_μ]
    have hfact : Matrix.toEuclideanLin (blockSqrtQuadRep s) x - μ • blockUnit k =
        Matrix.toEuclideanLin (blockSqrtQuadRep s) (x - μ • blockInv s) := by
      rw [map_sub, map_smul, blockSqrtQuadRep_apply_self_inv hs]
    have hlow : blockMinEig hr s * blockFrobNorm (x - μ • blockInv s) ≤
        blockFrobNorm (Matrix.toEuclideanLin (blockSqrtQuadRep s) (x - μ • blockInv s)) := by
      have hmin : 0 < blockMinEig hr s :=
        (mem_productLorentzConeInterior_iff_blockMinEig_pos hr s).mp hs
      have hsq : (blockMinEig hr s * blockFrobNorm (x - μ • blockInv s)) ^ 2 ≤
          blockFrobNorm (Matrix.toEuclideanLin (blockSqrtQuadRep s) (x - μ • blockInv s)) ^ 2 := by
        rw [mul_pow, blockFrobNorm_sq, blockFrobNorm_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [block_blockSqrtQuadRep_apply]
        have hbn := (norm_sqrtQuadRep_bounds (hs i) (block (x - μ • blockInv s) i)).1
        have hf : jordanEig2 (block s i) * frobNorm (block (x - μ • blockInv s) i) ≤
            frobNorm (Matrix.toEuclideanLin (sqrtQuadRep (block s i))
              (block (x - μ • blockInv s) i)) := by
          simp only [frobNorm_eq_sqrt_two_mul_norm]
          have := mul_le_mul_of_nonneg_left hbn (Real.sqrt_nonneg 2)
          linarith
        have hle : blockMinEig hr s * frobNorm (block (x - μ • blockInv s) i) ≤
            frobNorm (Matrix.toEuclideanLin (sqrtQuadRep (block s i))
              (block (x - μ • blockInv s) i)) :=
          (mul_le_mul_of_nonneg_right (blockMinEig_le_jordanEig2 hr s i)
            (frobNorm_nonneg _)).trans hf
        have h2 := pow_le_pow_left₀ (mul_nonneg (le_of_lt hmin) (frobNorm_nonneg _)) hle 2
        rwa [mul_pow] at h2
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (mul_nonneg (le_of_lt hmin) (blockFrobNorm_nonneg _)),
        abs_of_nonneg (blockFrobNorm_nonneg _)] at habs
    have hmin_pos : 0 < blockMinEig hr s :=
      (mem_productLorentzConeInterior_iff_blockMinEig_pos hr s).mp hs
    have h1 : blockMinEig hr s * blockSpecNorm (x - μ • blockInv s) ≤ η * μ := by
      calc blockMinEig hr s * blockSpecNorm (x - μ • blockInv s)
          ≤ blockMinEig hr s * blockFrobNorm (x - μ • blockInv s) :=
            mul_le_mul_of_nonneg_left (blockSpecNorm_le_blockFrobNorm _) (le_of_lt hmin_pos)
        _ ≤ centralPathDist s x μ := by rw [centralPathDist, hfact]; exact hlow
        _ ≤ η * μ := hd_sym
    have h2 : blockSpecNorm (μ⁻¹ • x - blockInv s) ≤ η * blockSpecNorm (blockInv s) := by
      have heq : μ⁻¹ • x - blockInv s = μ⁻¹ • (x - μ • blockInv s) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hμ), one_smul]
      rw [heq, blockSpecNorm_smul, abs_of_pos (inv_pos.mpr hμ), blockSpecNorm_blockInv hr hs]
      have hmul := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (inv_nonneg.mpr (le_of_lt hμ)) (inv_nonneg.mpr (le_of_lt hmin_pos)))
      have hL : μ⁻¹ * (blockMinEig hr s)⁻¹ *
          (blockMinEig hr s * blockSpecNorm (x - μ • blockInv s)) =
          μ⁻¹ * blockSpecNorm (x - μ • blockInv s) := by
        field_simp [ne_of_gt hmin_pos]
      have hR : μ⁻¹ * (blockMinEig hr s)⁻¹ * (η * μ) = η * (blockMinEig hr s)⁻¹ := by
        field_simp [ne_of_gt hμ]
      linarith
    have htri : blockSpecNorm (μ⁻¹ • x) ≤
        blockSpecNorm (μ⁻¹ • x - blockInv s) + blockSpecNorm (blockInv s) := by
      have heq : μ⁻¹ • x = (μ⁻¹ • x - blockInv s) + blockInv s := by abel
      conv_lhs => rw [heq]
      exact blockSpecNorm_add_le _ _
    linarith

end Papers.arxiv_1908_06720
