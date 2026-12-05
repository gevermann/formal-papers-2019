module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "k-stretchability of
   entanglement, and the duality of k-separability and k-producibility", Quantum 3, 204 (2019)
   (accepted 2019-11-05; DOI: https://doi.org/10.22331/q-2019-12-02-204; arXiv:1906.10798,
   https://arxiv.org/abs/1906.10798). Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_1906_10798.QuantumChannels
public import Papers.arxiv_1906_10798.RelativeEntropyTools
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Channels, Stinespring Dilations, and Data Processing

This module develops quantum channels (completely positive trace-preserving maps), Kraus and
Stinespring isometric representations, the Lindblad–Uhlmann data processing inequality for Umegaki
relative entropy, and monotonicity of von Neumann entropy under bistochastic channels from Szilárd
Szalay, *"k-stretchability of entanglement, and the duality of k-separability and
k-producibility"* (*Quantum* 3, 204 (2019); `arXiv:1906.10798`, Section 2.1 and Appendix B).

## Main declarations

- `QuantumChannel`, `QuantumChannel.isDensityMatrix_map`, `exists_kraus_channel`,
  `exists_stinespring_channel`: bundled CPTP quantum channels between finite-dimensional complex
  matrix algebras, their Kraus operator sums, and their Stinespring isometric dilations.
- `relativeEntropy_partialTraceRight_le`, `relativeEntropy_partialTraceLeft_le`,
  `relativeEntropy_channel_le`: monotonicity of Umegaki relative entropy under partial trace and
  arbitrary quantum channels (`D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)`), proved via Weyl–Heisenberg twirling
  and joint convexity of relative entropy.
- `vonNeumannEntropy_le_of_bistochastic`: monotonicity of von Neumann entropy under unital
  trace-preserving (bistochastic) quantum channels.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Section 2.1: `vonNeumannEntropy_le_of_bistochastic`.
  - Appendix B: `relativeEntropy_channel_le`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix NormedSpace Topology
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder

/-! ### Quantum Channels, Kraus/Stinespring Dilations, and Data Processing -/

/-- A quantum channel (completely positive trace-preserving map) from `Matrix m m ℂ` to
`Matrix n n ℂ`. -/
structure QuantumChannel (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] where
  /-- Underlying bundled completely positive map between C⋆-matrix algebras. -/
  toCPMap : CStarMatrix m m ℂ →CP CStarMatrix n n ℂ
  /-- Trace-preservation condition `Tr(Φ(X)) = Tr(X)` for all `X`. -/
  tracePreserving' : ∀ X : Matrix m m ℂ,
    (CStarMatrix.ofMatrix.symm (toCPMap (CStarMatrix.ofMatrix X))).trace = X.trace

instance {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    FunLike (QuantumChannel m n) (Matrix m m ℂ) (Matrix n n ℂ) where
  coe Φ X := CStarMatrix.ofMatrix.symm (Φ.toCPMap (CStarMatrix.ofMatrix X))
  coe_injective := fun Φ Ψ h => by
    cases Φ
    cases Ψ
    congr 1
    refine DFunLike.coe_injective ?_
    funext X
    exact congrArg CStarMatrix.ofMatrix (congrFun h (CStarMatrix.ofMatrix.symm X))

/-- Extensionality for `QuantumChannel m n` via pointwise matrix equality. -/
@[ext]
theorem QuantumChannel.ext {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {Φ Ψ : QuantumChannel m n} (h : ∀ X, Φ X = Ψ X) : Φ = Ψ :=
  DFunLike.ext Φ Ψ h

/-- Underlying `ℂ`-linear map of a `QuantumChannel`. -/
def QuantumChannel.toLinearMap {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := Φ
  map_add' _ _ := Φ.toCPMap.map_add _ _
  map_smul' c _ := Φ.toCPMap.map_smul c _

@[simp]
theorem QuantumChannel.toLinearMap_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) (X : Matrix m m ℂ) :
    Φ.toLinearMap X = Φ X := rfl

@[simp]
theorem QuantumChannel.map_add {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) (X Y : Matrix m m ℂ) :
    Φ (X + Y) = Φ X + Φ Y :=
  Φ.toCPMap.map_add _ _

@[simp]
theorem QuantumChannel.map_smul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) (c : ℂ) (X : Matrix m m ℂ) :
    Φ (c • X) = c • Φ X :=
  Φ.toCPMap.map_smul c _

@[simp]
theorem QuantumChannel.map_zero {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) :
    Φ 0 = 0 :=
  Φ.toCPMap.map_zero

@[simp]
theorem QuantumChannel.trace_map {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) (X : Matrix m m ℂ) :
    (Φ X).trace = X.trace :=
  Φ.tracePreserving' X

universe u_1 u_2

/-- Identity quantum channel on `Matrix m m ℂ`. -/
def QuantumChannel.id (m : Type*) [Fintype m] [DecidableEq m] : QuantumChannel m m where
  toCPMap :=
    { (LinearMap.id : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix m m ℂ) with
      map_cstarMatrix_nonneg' := fun _ M hM => by
        have hmap : M.map (LinearMap.id : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix m m ℂ) = M := by
          ext i j a b; rfl
        rw [hmap]
        exact hM }
  tracePreserving' _ := rfl

@[simp]
theorem QuantumChannel.id_apply {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    QuantumChannel.id m X = X := by
  change CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix X) = X
  exact CStarMatrix.ofMatrix.symm_apply_apply X

/-- Composition of quantum channels `Ψ ∘ Φ`. -/
def QuantumChannel.comp {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (Ψ : QuantumChannel n p) (Φ : QuantumChannel m n) :
    QuantumChannel m p where
  toCPMap :=
    { Ψ.toCPMap.toLinearMap.comp Φ.toCPMap.toLinearMap with
      map_cstarMatrix_nonneg' := fun k M hM => by
        have h1 : 0 ≤ M.map Φ.toCPMap := Φ.toCPMap.map_cstarMatrix_nonneg' k M hM
        have h2 : 0 ≤ (M.map Φ.toCPMap).map Ψ.toCPMap :=
          Ψ.toCPMap.map_cstarMatrix_nonneg' k (M.map Φ.toCPMap) h1
        have hcomp :
            M.map (Ψ.toCPMap.toLinearMap.comp Φ.toCPMap.toLinearMap) =
              (M.map Φ.toCPMap).map Ψ.toCPMap := by
          ext i j a b; rfl
        rw [hcomp]
        exact h2 }
  tracePreserving' X := (Ψ.trace_map (Φ X)).trans (Φ.trace_map X)

@[simp]
theorem QuantumChannel.comp_apply {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (Ψ : QuantumChannel n p) (Φ : QuantumChannel m n) (X : Matrix m m ℂ) :
    Ψ.comp Φ X = Ψ (Φ X) := by
  change CStarMatrix.ofMatrix.symm (Ψ.toCPMap (Φ.toCPMap (CStarMatrix.ofMatrix X))) = Ψ (Φ X)
  have h : Φ.toCPMap (CStarMatrix.ofMatrix X) = CStarMatrix.ofMatrix (Φ X) :=
    (CStarMatrix.ofMatrix.apply_symm_apply _).symm
  rw [h]
  rfl

/-- Every quantum channel admits a Kraus operator representation `Φ(X) = ∑ s, L s * X * (L s)ᴴ`
satisfying the completeness relation `∑ s, (L s)ᴴ * L s = 1`. -/
theorem exists_kraus_channel {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) :
    ∃ L : (m × n) → Matrix n m ℂ,
      (∀ X : Matrix m m ℂ, Φ X = ∑ s : m × n, L s * X * (L s)ᴴ) ∧
        (∑ s : m × n, (L s)ᴴ * L s) = 1 := by
  obtain ⟨K, hK⟩ := Φ.toCPMap.exists_kraus
  let L : (m × n) → Matrix n m ℂ := fun s => (CStarMatrix.ofMatrix.symm (K s))ᴴ
  have hmap (X : Matrix m m ℂ) : Φ X = ∑ s : m × n, L s * X * (L s)ᴴ := by
    have h := congrArg CStarMatrix.ofMatrix.symm (hK (CStarMatrix.ofMatrix X))
    change Φ X = CStarMatrix.ofMatrix.symm (∑ s : m × n, (K s).conjTranspose *
      CStarMatrix.ofMatrix X * K s) at h
    rw [h]
    ext a b
    simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [L, conjTranspose_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
      CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.conjTranspose_apply]
  refine ⟨L, hmap, ?_⟩
  ext i j
  have hunit : ((∑ s : m × n, (L s)ᴴ * L s) * Matrix.single j i (1 : ℂ)).trace =
      (Matrix.single j i (1 : ℂ)).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum]
    have hcyc :
        (∑ s : m × n, ((L s)ᴴ * L s * Matrix.single j i (1 : ℂ)).trace) =
          (∑ s : m × n, (L s * Matrix.single j i (1 : ℂ) * (L s)ᴴ).trace) :=
      Finset.sum_congr rfl fun s _ => by
        rw [Matrix.trace_mul_cycle (L s) (Matrix.single j i 1) (L s)ᴴ, Matrix.mul_assoc]
    rw [hcyc, ← Matrix.trace_sum, ← hmap (Matrix.single j i 1), Φ.trace_map]
  have hlhs : ((∑ s : m × n, (L s)ᴴ * L s) * Matrix.single j i (1 : ℂ)).trace =
      (∑ s : m × n, (L s)ᴴ * L s) i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hr; simp [hr.symm]
      · simp
    · intro k _ hk
      exact Finset.sum_eq_zero fun r _ => by simp [Ne.symm hk]
    · simp
  have hrhs : (Matrix.single j i (1 : ℂ)).trace = (1 : Matrix m m ℂ) i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact hlhs.symm.trans (hunit.trans hrhs)

/-- Every quantum channel `Φ : QuantumChannel m n` admits a Stinespring isometric dilation
`W : Matrix (n × k) m ℂ` (`Wᴴ * W = 1`) such that `Φ(X) = Tr_k(W * X * Wᴴ)`. -/
theorem exists_stinespring_channel {m : Type u_1} {n : Type u_2} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) :
    ∃ (k : Type (max u_1 u_2)) (_ : Fintype k) (_ : DecidableEq k) (W : Matrix (n × k) m ℂ),
      Wᴴ * W = 1 ∧ ∀ X : Matrix m m ℂ, Φ X = (W * X * Wᴴ).partialTraceRight := by
  obtain ⟨L, hmap, hcomp⟩ := exists_kraus_channel Φ
  refine ⟨m × n, inferInstance, inferInstance, Matrix.of fun (a, s) i => L s a i, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hsum : (∑ s : m × n, ∑ a : n, star (L s a i) * L s a j) =
        (∑ s : m × n, (L s)ᴴ * L s) i j := by
      simp [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [hsum, hcomp]
  · intro X
    rw [hmap X]
    ext a b
    simp only [partialTraceRight_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.sum_apply]

/-- A quantum channel maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem QuantumChannel.posSemidef_map {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) {ρ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) : (Φ ρ).PosSemidef := by
  obtain ⟨k, _, _, W, _, hdil⟩ := exists_stinespring_channel Φ
  rw [hdil ρ]
  exact (hρ.mul_mul_conjTranspose_same W).partialTraceRight

/-- A quantum channel maps density matrices to density matrices. -/
theorem QuantumChannel.isDensityMatrix_map {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) : (Φ ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨Φ.posSemidef_map hρ.posSemidef, (Φ.trace_map ρ).trans hρ.trace⟩

private lemma weylHeisenberg_twirl (p : ℕ) [Fact p.Prime] (M : Matrix (ZMod p) (ZMod p) ℂ) :
    (∑ uv : ZMod p × ZMod p,
        Matrix.weylHeisenberg uv.1 uv.2 * M * (Matrix.weylHeisenberg uv.1 uv.2)ᴴ) =
      ((p : ℂ) * M.trace) • (1 : Matrix (ZMod p) (ZMod p) ℂ) := by
  ext y x
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  have hterm (u v : ZMod p) :
      (Matrix.weylHeisenberg u v * M * (Matrix.weylHeisenberg u v)ᴴ) y x =
        ∑ a : ZMod p, ∑ b : ZMod p,
          Matrix.weylHeisenberg u v y a * M a b * star (Matrix.weylHeisenberg u v x b) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul, conjTranspose_apply]
    exact Finset.sum_comm
  simp_rw [hterm]
  rw [show (∑ u : ZMod p, ∑ v : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
      Matrix.weylHeisenberg u v y a * M a b * star (Matrix.weylHeisenberg u v x b)) =
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
        Matrix.weylHeisenberg u v y a * M a b * star (Matrix.weylHeisenberg u v x b) from by
    trans ∑ u : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ v : ZMod p,
        Matrix.weylHeisenberg u v y a * M a b * star (Matrix.weylHeisenberg u v x b)
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  have hinner (a b : ZMod p) :
      (∑ u : ZMod p, ∑ v : ZMod p,
          Matrix.weylHeisenberg u v y a * M a b * star (Matrix.weylHeisenberg u v x b)) =
        if a = b ∧ x = y then (p : ℂ) * M a a else 0 := by
    have hu_eq : ∀ u : ZMod p,
        (∑ v : ZMod p,
            Matrix.weylHeisenberg u v y a * M a b * star (Matrix.weylHeisenberg u v x b)) =
          if u = y - a then
            if x = b + (y - a) then
              M a b * ∑ v : ZMod p, WeylHeisenberg.rootOfUnity ((a - b) * v)
            else 0
          else 0 := fun u => by
      by_cases hu : u = y - a
      · subst hu
        have hy : y = a + (y - a) := by ring
        by_cases hx : x = b + (y - a)
        · have htr_wh (v : ZMod p) :
              Matrix.weylHeisenberg (y - a) v y a = WeylHeisenberg.rootOfUnity (a * v) := by
            rw [Matrix.weylHeisenberg_apply, ite_eq_left hy, mul_comm]
          have hx_wh (v : ZMod p) :
              Matrix.weylHeisenberg (y - a) v (b + (y - a)) b =
                WeylHeisenberg.rootOfUnity (b * v) := by
            rw [Matrix.weylHeisenberg_apply, ite_eq_left rfl, mul_comm]
          simp only [hx, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [htr_wh v, hx_wh v, WeylHeisenberg.rootOfUnity_star,
            mul_comm (WeylHeisenberg.rootOfUnity (a * v)) (M a b), mul_assoc,
            ← WeylHeisenberg.rootOfUnity_add]
          congr 2
          ring
        · simp [hx, Matrix.weylHeisenberg_apply]
      · have hy : y ≠ a + u := fun h => hu (by linear_combination -h)
        simp [hu, hy, Matrix.weylHeisenberg_apply]
    simp_rw [hu_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have htr : (∑ v : ZMod p, WeylHeisenberg.rootOfUnity ((a - b) * v)) =
        if a = b then (p : ℂ) else 0 := by
      have h0 := Matrix.trace_weylHeisenberg (0 : ZMod p) (a - b)
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.weylHeisenberg_apply, add_zero,
        sub_eq_zero] at h0
      have hcomm : (∑ v : ZMod p, WeylHeisenberg.rootOfUnity ((a - b) * v)) =
          ∑ i : ZMod p, if True then WeylHeisenberg.rootOfUnity ((a - b) * i) else 0 := by
        refine Finset.sum_congr rfl fun v _ => by simp
      rw [hcomm]
      have h0' : (∑ i : ZMod p, if True then WeylHeisenberg.rootOfUnity ((a - b) * i) else 0) =
          if a = b then (p : ℂ) else 0 := by
        simpa [mul_comm (a - b)] using h0
      exact h0'
    rw [htr]
    by_cases hab : a = b
    · subst hab
      have hxy : (x = a + (y - a)) ↔ x = y := by
        constructor <;> intro h <;> linear_combination h
      by_cases hyx : x = y
      · simp [hxy.mpr hyx, mul_comm]
      · simp [hyx]
    · simp [hab]
  simp_rw [hinner]
  have hsum_b (a : ZMod p) :
      (∑ b : ZMod p, if a = b ∧ x = y then (p : ℂ) * M a a else 0) =
        if x = y then (p : ℂ) * M a a else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hab
      simp [Ne.symm hab]
    · simp
  simp_rw [hsum_b]
  by_cases hyx : y = x
  · subst hyx
    simp [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  · have hxy : x ≠ y := Ne.symm hyx
    simp [hyx, hxy]

private lemma kronecker_weylHeisenberg_twirl {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℕ) [Fact p.Prime] (X : Matrix (m × ZMod p) (m × ZMod p) ℂ) :
    (∑ uv : ZMod p × ZMod p,
        ((1 : Matrix m m ℂ) ⊗ₖ Matrix.weylHeisenberg uv.1 uv.2) * X *
          ((1 : Matrix m m ℂ) ⊗ₖ Matrix.weylHeisenberg uv.1 uv.2)ᴴ) =
      ((p : ℂ) • X.partialTraceRight) ⊗ₖ (1 : Matrix (ZMod p) (ZMod p) ℂ) := by
  ext ⟨i, y⟩ ⟨j, x⟩
  rw [Matrix.sum_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.partialTraceRight_apply]
  have hterm (uv : ZMod p × ZMod p) :
      (((1 : Matrix m m ℂ) ⊗ₖ Matrix.weylHeisenberg uv.1 uv.2) * X *
          ((1 : Matrix m m ℂ) ⊗ₖ Matrix.weylHeisenberg uv.1 uv.2)ᴴ) (i, y) (j, x) =
        (Matrix.weylHeisenberg uv.1 uv.2 * (Matrix.of fun a b => X (i, a) (j, b)) *
          (Matrix.weylHeisenberg uv.1 uv.2)ᴴ) y x := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, conjTranspose_apply,
      kronecker_apply, Matrix.one_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        exact Finset.sum_eq_zero fun c _ => by simp [hi'.symm]
      · simp
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun b _ => by simp [hj'.symm]
    · simp
  simp_rw [hterm, ← Matrix.sum_apply, weylHeisenberg_twirl]
  simp [Matrix.trace, Matrix.diag_apply]

private lemma posDef_finset_sum {ι d : Type*} [Finite d]
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (A : ι → Matrix d d ℂ) (hA : ∀ i ∈ s, (A i).PosDef) (hpos : ∃ i ∈ s, 0 < w i) :
    (∑ i ∈ s, w i • A i).PosDef := by
  classical
  have : Fintype d := Fintype.ofFinite d
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [conjTranspose_smul, star_trivial, (hA i hi).isHermitian.eq]
  · obtain ⟨i₀, hi₀, hwi₀⟩ := hpos
    have hsum_pos : 0 < ∑ i ∈ s, w i * RCLike.re (star x ⬝ᵥ A i *ᵥ x) :=
      Finset.sum_pos'
        (fun i hi =>
          mul_nonneg (hw i hi) (RCLike.nonneg_iff.mp ((hA i hi).dotProduct_mulVec_pos hx).le).1)
        ⟨i₀, hi₀, mul_pos hwi₀ (RCLike.pos_iff.mp ((hA i₀ hi₀).dotProduct_mulVec_pos hx)).1⟩
    have him : RCLike.im (star x ⬝ᵥ (∑ i ∈ s, w i • A i) *ᵥ x) = 0 := by
      have hh : (∑ i ∈ s, w i • A i).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [conjTranspose_smul, star_trivial, (hA i hi).isHermitian.eq]
      exact hh.im_star_dotProduct_mulVec_self x
    refine RCLike.pos_iff.mpr ⟨?_, him⟩
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, map_sum,
      RCLike.smul_re]
    exact hsum_pos

private lemma const_mul_sum_ereal_of_nonneg {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (f : ι → EReal) :
    (c : EReal) * ∑ i ∈ s, f i = ∑ i ∈ s, (c : EReal) * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c), ih]

private lemma jointConvex_relativeEntropy_posDef_finset {ι d : Type*} [Fintype d] [DecidableEq d]
    (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (A B : ι → Matrix d d ℂ)
    (hA : ∀ i ∈ s, (A i).PosDef) (hB : ∀ i ∈ s, (B i).PosDef) :
    Matrix.relativeEntropy (∑ i ∈ s, w i • A i) (∑ i ∈ s, w i • B i) ≤
      ∑ i ∈ s, (w i : EReal) * Matrix.relativeEntropy (A i) (B i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing w with
  | singleton a =>
    simp only [Finset.sum_singleton] at hsum ⊢
    rw [hsum, one_smul, one_smul, EReal.coe_one, one_mul]
  | @cons a s ha hs ih =>
    rw [Finset.sum_cons] at hsum
    rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
    set W : ℝ := ∑ i ∈ s, w i
    have hwa : 0 ≤ w a := hw a (Finset.mem_cons_self a s)
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i hi => hw i (Finset.mem_cons_of_mem hi)
    by_cases hW0 : W = 0
    · have hzero : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi => hw i (Finset.mem_cons_of_mem hi)).mp hW0
      have hwa1 : w a = 1 := by linarith
      have hA0 : ∑ i ∈ s, w i • A i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      have hB0 : ∑ i ∈ s, w i • B i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      have hE0 : ∑ i ∈ s, (w i : EReal) * Matrix.relativeEntropy (A i) (B i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, EReal.coe_zero, zero_mul]
      rw [hA0, hB0, hE0, add_zero, add_zero, add_zero, hwa1, one_smul, one_smul,
        EReal.coe_one, one_mul]
    · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
      let w' : ι → ℝ := fun i => W⁻¹ * w i
      have hw' : ∀ i ∈ s, 0 ≤ w' i := fun i hi =>
        mul_nonneg (inv_nonneg.mpr hW_nn) (hw i (Finset.mem_cons_of_mem hi))
      have hsum' : ∑ i ∈ s, w' i = 1 := by
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ hW_pos.ne'
      have hpos' : ∃ i ∈ s, 0 < w' i := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ i ∈ s, w' i ≤ 0 := Finset.sum_nonpos hall
        linarith
      let Abar : Matrix d d ℂ := ∑ i ∈ s, w' i • A i
      let Bbar : Matrix d d ℂ := ∑ i ∈ s, w' i • B i
      have hAbar : Abar.PosDef :=
        posDef_finset_sum s w' hw' A (fun i hi => hA i (Finset.mem_cons_of_mem hi)) hpos'
      have hBbar : Bbar.PosDef :=
        posDef_finset_sum s w' hw' B (fun i hi => hB i (Finset.mem_cons_of_mem hi)) hpos'
      have hWA : ∑ i ∈ s, w i • A i = W • Abar := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_inv_cancel_left₀ hW_pos.ne']
      have hWB : ∑ i ∈ s, w i • B i = W • Bbar := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_inv_cancel_left₀ hW_pos.ne']
      rw [hWA, hWB]
      refine (Matrix.jointConvex_relativeEntropy_posDef (hA a (Finset.mem_cons_self a s)) hAbar
        (hB a (Finset.mem_cons_self a s)) hBbar hwa hW_nn hsum).trans ?_
      refine add_le_add_right ?_ _
      have hih := ih w' hw' hsum' (fun i hi => hA i (Finset.mem_cons_of_mem hi))
        (fun i hi => hB i (Finset.mem_cons_of_mem hi))
      calc (W : EReal) * Matrix.relativeEntropy Abar Bbar
          ≤ (W : EReal) * ∑ i ∈ s, (w' i : EReal) * Matrix.relativeEntropy (A i) (B i) :=
            mul_le_mul_of_nonneg_left hih (EReal.coe_nonneg.mpr hW_nn)
        _ = ∑ i ∈ s, (W : EReal) * ((w' i : EReal) * Matrix.relativeEntropy (A i) (B i)) :=
            const_mul_sum_ereal_of_nonneg s hW_nn _
        _ = ∑ i ∈ s, (w i : EReal) * Matrix.relativeEntropy (A i) (B i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel_left₀ hW_pos.ne']

private lemma relativeEntropy_kronecker_right_posDef {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {X_A Y_A : Matrix m m ℂ} (hX : X_A.PosDef) (hY : Y_A.PosDef)
    {Z : Matrix n n ℂ} (hZ : Z.PosDef) (htr : Z.trace = 1) :
    Matrix.relativeEntropy (X_A ⊗ₖ Z) (Y_A ⊗ₖ Z) = Matrix.relativeEntropy X_A Y_A := by
  rw [Matrix.relativeEntropy_of_posDef (hY.kronecker hZ),
    Matrix.relativeEntropy_of_posDef hY,
    Matrix.PosDef.cfc_log_kronecker hX hZ,
    Matrix.PosDef.cfc_log_kronecker hY hZ]
  have hsub :
      (cfc Real.log X_A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ cfc Real.log Z) -
        (cfc Real.log Y_A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ cfc Real.log Z) =
        (cfc Real.log X_A - cfc Real.log Y_A) ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [add_sub_add_right_eq_sub]
    ext ⟨i, y⟩ ⟨j, x⟩
    simp [sub_mul]
  have hmul :
      (X_A ⊗ₖ Z) * ((cfc Real.log X_A - cfc Real.log Y_A) ⊗ₖ (1 : Matrix n n ℂ)) =
        (X_A * (cfc Real.log X_A - cfc Real.log Y_A)) ⊗ₖ Z := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hsub, hmul, Matrix.trace_kronecker, htr, mul_one]

private lemma posDef_partialTraceRight {m n : Type*} [Finite m] [Fintype n] [Nonempty n]
    {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosDef) :
    A.partialTraceRight.PosDef := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have hblock (k : n) : (A.submatrix (fun i : m => (i, k)) (fun j : m => (j, k))).PosDef :=
    hA.submatrix fun i j hij => (Prod.ext_iff.mp hij).1
  rw [show A.partialTraceRight =
      ∑ k : n, A.submatrix (fun i : m => (i, k)) (fun j : m => (j, k)) from by
    ext i j; simp [Matrix.partialTraceRight_apply, Matrix.sum_apply]]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => (hblock k).isHermitian.eq) fun x hx => ?_
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_pos (fun k _ => (hblock k).dotProduct_mulVec_pos hx) Finset.univ_nonempty

private lemma relativeEntropy_partialTraceRight_le_zmod {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℕ) [Fact p.Prime] {A B : Matrix (m × ZMod p) (m × ZMod p) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.relativeEntropy A.partialTraceRight B.partialTraceRight ≤
      Matrix.relativeEntropy A B := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
  let U : ZMod p × ZMod p → Matrix (m × ZMod p) (m × ZMod p) ℂ := fun uv =>
    (1 : Matrix m m ℂ) ⊗ₖ Matrix.weylHeisenberg uv.1 uv.2
  have hU1 (uv : ZMod p × ZMod p) : (U uv)ᴴ * U uv = 1 := by
    dsimp only [U]
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.weylHeisenberg_conjTranspose_mul_self, one_kronecker_one]
  have hU2 (uv : ZMod p × ZMod p) : U uv * (U uv)ᴴ = 1 := by
    dsimp only [U]
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.weylHeisenberg_mul_conjTranspose_self, one_kronecker_one]
  have hA_uv (uv : ZMod p × ZMod p) : (U uv * A * (U uv)ᴴ).PosDef := by
    refine (hA.posSemidef.mul_mul_conjTranspose_same (U uv)).posDef_iff_mulVec_injective.mpr
      fun a b hab => sub_eq_zero.mp ?_
    set v : m × ZMod p → ℂ := a - b
    have hv : (U uv * A * (U uv)ᴴ) *ᵥ v = 0 := by
      dsimp only [v]
      rw [mulVec_sub, hab, sub_self]
    have hv1 : A *ᵥ ((U uv)ᴴ *ᵥ v) = 0 := by
      calc A *ᵥ ((U uv)ᴴ *ᵥ v)
          = (1 * A * (U uv)ᴴ) *ᵥ v := by rw [Matrix.one_mul, Matrix.mulVec_mulVec]
        _ = ((U uv)ᴴ * U uv * A * (U uv)ᴴ) *ᵥ v := by rw [hU1 uv]
        _ = (U uv)ᴴ *ᵥ ((U uv * A * (U uv)ᴴ) *ᵥ v) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, Matrix.mulVec_zero]
    have hv2 : (U uv)ᴴ *ᵥ v = 0 := hA.mulVec_injective (by simpa [Matrix.mulVec_zero] using hv1)
    have hv3 := congrArg (U uv *ᵥ ·) hv2
    rw [Matrix.mulVec_mulVec, hU2 uv, Matrix.one_mulVec, Matrix.mulVec_zero] at hv3
    exact hv3
  have hB_uv (uv : ZMod p × ZMod p) : (U uv * B * (U uv)ᴴ).PosDef := by
    refine (hB.posSemidef.mul_mul_conjTranspose_same (U uv)).posDef_iff_mulVec_injective.mpr
      fun a b hab => sub_eq_zero.mp ?_
    set v : m × ZMod p → ℂ := a - b
    have hv : (U uv * B * (U uv)ᴴ) *ᵥ v = 0 := by
      dsimp only [v]
      rw [mulVec_sub, hab, sub_self]
    have hv1 : B *ᵥ ((U uv)ᴴ *ᵥ v) = 0 := by
      calc B *ᵥ ((U uv)ᴴ *ᵥ v)
          = (1 * B * (U uv)ᴴ) *ᵥ v := by rw [Matrix.one_mul, Matrix.mulVec_mulVec]
        _ = ((U uv)ᴴ * U uv * B * (U uv)ᴴ) *ᵥ v := by rw [hU1 uv]
        _ = (U uv)ᴴ *ᵥ ((U uv * B * (U uv)ᴴ) *ᵥ v) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, Matrix.mulVec_zero]
    have hv2 : (U uv)ᴴ *ᵥ v = 0 := hB.mulVec_injective (by simpa [Matrix.mulVec_zero] using hv1)
    have hv3 := congrArg (U uv *ᵥ ·) hv2
    rw [Matrix.mulVec_mulVec, hU2 uv, Matrix.one_mulVec, Matrix.mulVec_zero] at hv3
    exact hv3
  have hsum_w : ∑ _uv : ZMod p × ZMod p, ((p : ℝ) ^ 2)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card p, nsmul_eq_mul]
    have hpp : ((p * p : ℕ) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
    rw [hpp, mul_inv_cancel₀ hp2_pos.ne']
  have hjc := jointConvex_relativeEntropy_posDef_finset Finset.univ Finset.univ_nonempty
    (fun _ => ((p : ℝ) ^ 2)⁻¹) (fun _ _ => inv_nonneg.mpr hp2_pos.le) hsum_w
    (fun uv => U uv * A * (U uv)ᴴ) (fun uv => U uv * B * (U uv)ᴴ)
    (fun uv _ => hA_uv uv) (fun uv _ => hB_uv uv)
  let Z : Matrix (ZMod p) (ZMod p) ℂ :=
    (p : ℝ)⁻¹ • (1 : Matrix (ZMod p) (ZMod p) ℂ)
  have hZ_pd : Z.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hp_pos)
  have hZ_tr : Z.trace = 1 := by
    rw [Matrix.trace_smul, Matrix.trace_one, ZMod.card p, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_inv, RCLike.ofReal_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p))]
  have htwirl_eq (X : Matrix (m × ZMod p) (m × ZMod p) ℂ) :
      (∑ uv : ZMod p × ZMod p, ((p : ℝ) ^ 2)⁻¹ • (U uv * X * (U uv)ᴴ)) =
        X.partialTraceRight ⊗ₖ Z := by
    rw [← Finset.smul_sum, kronecker_weylHeisenberg_twirl, smul_kronecker, kronecker_smul]
    ext ⟨i, y⟩ ⟨j, x⟩
    simp only [Matrix.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul, kronecker_apply]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have h1 : (((((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * (p : ℂ)) = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp [hp_ne]
    calc (((((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            ((p : ℂ) * (X.partialTraceRight i j * (1 : Matrix (ZMod p) (ZMod p) ℂ) y x)))
        = (((((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * (p : ℂ)) *
            (X.partialTraceRight i j * (1 : Matrix (ZMod p) (ZMod p) ℂ) y x) := by
          rw [mul_assoc]
      _ = (((p : ℝ)⁻¹ : ℝ) : ℂ) *
            (X.partialTraceRight i j * (1 : Matrix (ZMod p) (ZMod p) ℂ) y x) := by
          rw [h1]
  rw [htwirl_eq A, htwirl_eq B,
    relativeEntropy_kronecker_right_posDef (posDef_partialTraceRight hA)
      (posDef_partialTraceRight hB) hZ_pd hZ_tr] at hjc
  refine hjc.trans_eq ?_
  have hterm :
      (∑ uv : ZMod p × ZMod p,
          ((((p : ℝ) ^ 2)⁻¹ : ℝ) : EReal) *
            Matrix.relativeEntropy (U uv * A * (U uv)ᴴ) (U uv * B * (U uv)ᴴ)) =
        ∑ _uv : ZMod p × ZMod p,
          ((((p : ℝ) ^ 2)⁻¹ : ℝ) : EReal) * Matrix.relativeEntropy A B :=
    Finset.sum_congr rfl fun uv _ => by
      rw [relativeEntropy_conj_of_conjTranspose_mul_self (hU1 uv)]
  rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card p,
    EReal.nsmul_eq_mul, show ((p * p : ℕ) : EReal) = (((p * p : ℕ) : ℝ) : EReal) by norm_cast,
    ← mul_assoc, ← EReal.coe_mul]
  have hpp : ((p * p : ℕ) : ℝ) * ((p : ℝ) ^ 2)⁻¹ = 1 := by
    push_cast
    rw [← sq, mul_inv_cancel₀ hp2_pos.ne']
  rw [hpp, EReal.coe_one, one_mul]

private lemma relativeEntropy_partialTraceRight_le_posDef {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty n] {A B : Matrix (m × n) (m × n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.relativeEntropy A.partialTraceRight B.partialTraceRight ≤
      Matrix.relativeEntropy A B := by
  obtain ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (max (Fintype.card n) 2)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨e⟩ := Fintype.truncEquivFin n
  have hcard : Fintype.card n ≤ p := le_trans (le_max_left _ _) hp_le
  let ι : n ↪ ZMod p :=
    e.toEmbedding.trans ((Fin.castLEEmb hcard).trans (ZMod.finEquiv p).toEmbedding)
  let V : Matrix (ZMod p) n ℂ := Matrix.of fun y x => if ι x = y then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, V]
    rw [Finset.sum_eq_single (ι x₁)]
    · simp [ι.injective.eq_iff, eq_comm]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  let U : Matrix (m × ZMod p) (m × n) ℂ := (1 : Matrix m m ℂ) ⊗ₖ V
  have hU : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      hV, one_kronecker_one]
  have hmarg_U (X : Matrix (m × n) (m × n) ℂ) :
      (U * X * Uᴴ).partialTraceRight = X.partialTraceRight := by
    ext i j
    simp only [partialTraceRight_apply, Matrix.mul_apply, conjTranspose_apply, kronecker_apply,
      Matrix.one_apply, Matrix.of_apply, U, V, Fintype.sum_prod_type]
    have hsum_x2 :
        (∑ x₁ : n, ∑ x₂ : n, ∑ y : ZMod p,
            ((if ι x₁ = y then (1 : ℂ) else 0)) * X (i, x₁) (j, x₂) *
              star (if ι x₂ = y then (1 : ℂ) else 0)) =
          ∑ x₁ : n, X (i, x₁) (j, x₁) := by
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single (ι x₁)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · simp
      · intro x₂ _ hx₂
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : ι x₁ = y
        · have hy2 : ι x₂ ≠ y := fun h => hx₂ (ι.injective (h.trans hy.symm))
          simp [hy, hy2]
        · simp [hy]
      · simp
    calc (∑ y : ZMod p, ∑ i' : m, ∑ x₂ : n,
            (∑ i'' : m, ∑ x₁' : n,
              ((if i = i'' then (1 : ℂ) else 0) * (if ι x₁' = y then 1 else 0)) *
                X (i'', x₁') (i', x₂)) *
            star ((if j = i' then (1 : ℂ) else 0) * (if ι x₂ = y then 1 else 0)))
        = ∑ y : ZMod p, ∑ x₂ : n,
            (∑ x₁' : n, (if ι x₁' = y then (1 : ℂ) else 0) * X (i, x₁') (j, x₂)) *
              star (if ι x₂ = y then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun x₂ _ => ?_
            have h1 :
                (∑ i'' : m, ∑ x₁' : n,
                    ((if i = i'' then (1 : ℂ) else 0) * (if ι x₁' = y then (1 : ℂ) else 0)) *
                      X (i'', x₁') (j, x₂)) =
                  ∑ x₁' : n, (if ι x₁' = y then (1 : ℂ) else 0) * X (i, x₁') (j, x₂) := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro i'' _ hi''
                exact Finset.sum_eq_zero fun x₁' _ => by simp [hi''.symm]
              · simp
            have h2 :
                star ((if j = j then (1 : ℂ) else 0) * (if ι x₂ = y then (1 : ℂ) else 0)) =
                  star (if ι x₂ = y then (1 : ℂ) else 0) := by
              simp
            rw [h1, h2]
          · intro i' _ hi'
            exact Finset.sum_eq_zero fun x₂ _ => by simp [hi'.symm]
          · simp
      _ = ∑ x₂ : n, ∑ y : ZMod p, ∑ x₁ : n,
            (if ι x₁ = y then (1 : ℂ) else 0) * X (i, x₁) (j, x₂) *
              star (if ι x₂ = y then (1 : ℂ) else 0) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
      _ = ∑ x₁ : n, ∑ x₂ : n, ∑ y : ZMod p,
            (if ι x₁ = y then (1 : ℂ) else 0) * X (i, x₁) (j, x₂) *
              star (if ι x₂ = y then (1 : ℂ) else 0) := by
          have hswap (x₂ : n) :
              (∑ y : ZMod p, ∑ x₁ : n,
                  (if ι x₁ = y then (1 : ℂ) else 0) * X (i, x₁) (j, x₂) *
                    star (if ι x₂ = y then (1 : ℂ) else 0)) =
                ∑ x₁ : n, ∑ y : ZMod p,
                  (if ι x₁ = y then (1 : ℂ) else 0) * X (i, x₁) (j, x₂) *
                    star (if ι x₂ = y then (1 : ℂ) else 0) :=
            Finset.sum_comm
          simp_rw [hswap]
          exact Finset.sum_comm
      _ = ∑ x₁ : n, X (i, x₁) (j, x₁) := hsum_x2
  have hmarg_UU : (U * Uᴴ).partialTraceRight = (Fintype.card n : ℝ) • (1 : Matrix m m ℂ) := by
    have h1 := hmarg_U 1
    rw [Matrix.mul_one] at h1
    rw [h1, Matrix.partialTraceRight_one]
    rfl
  have hmarg_one :
      (1 : Matrix (m × ZMod p) (m × ZMod p) ℂ).partialTraceRight =
        (p : ℝ) • (1 : Matrix m m ℂ) := by
    rw [Matrix.partialTraceRight_one, ZMod.card p]
    rfl
  let c : ℝ → ℝ := fun η => η * ((p : ℝ) - Fintype.card n)
  have hstep (η : ℝ) (hη : 0 < η) :
      Matrix.relativeEntropy (A.partialTraceRight + c η • 1)
          (B.partialTraceRight + c η • 1) ≤
        Matrix.relativeEntropy A B := by
    let Aη := U * A * Uᴴ + η • (1 - U * Uᴴ)
    let Bη := U * B * Uᴴ + η • (1 - U * Uᴴ)
    have hpdAη := posDef_isometry_block hU hA hη
    have hpdBη := posDef_isometry_block hU hB hη
    have hsub : (1 - U * Uᴴ).partialTraceRight =
        (1 : Matrix (m × ZMod p) (m × ZMod p) ℂ).partialTraceRight -
          (U * Uᴴ).partialTraceRight := by
      ext i j
      simp only [Matrix.partialTraceRight_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    have hmargA : Aη.partialTraceRight = A.partialTraceRight + c η • 1 := by
      rw [Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul, hsub, hmarg_U A, hmarg_one,
        hmarg_UU]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        RCLike.real_smul_eq_coe_mul, c]
      push_cast
      ring
    have hmargB : Bη.partialTraceRight = B.partialTraceRight + c η • 1 := by
      rw [Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul, hsub, hmarg_U B, hmarg_one,
        hmarg_UU]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        RCLike.real_smul_eq_coe_mul, c]
      push_cast
      ring
    rw [← hmargA, ← hmargB]
    exact (relativeEntropy_partialTraceRight_le_zmod p hpdAη hpdBη).trans_eq
      (relativeEntropy_isometry_block hU hA hB hη)
  have hc_lim : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous c := by dsimp only [c]; fun_prop
    have hc_tend : Tendsto c (𝓝 0) (𝓝 (c 0)) := hcont.continuousAt.tendsto
    have h0 : c 0 = 0 := by simp [c]
    rw [h0] at hc_tend
    exact hc_tend.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto
    (tendsto_relativeEntropy_posDef_pairs (posDef_partialTraceRight hA)
      (posDef_partialTraceRight hB) hc_lim)
    tendsto_const_nhds (eventually_nhdsWithin_of_forall hstep)

/-- **Data processing inequality for right partial trace**: tracing out the second tensor
factor does not increase Umegaki relative entropy (`D(Tr₂ ρ ‖ Tr₂ σ) ≤ D(ρ ‖ σ)`). -/
theorem relativeEntropy_partialTraceRight_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ σ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Matrix.relativeEntropy ρ.partialTraceRight σ.partialTraceRight ≤
      Matrix.relativeEntropy ρ σ := by
  by_cases hn : IsEmpty n
  · have hρ0 : ρ = 0 := Matrix.ext fun p => (IsEmpty.false p.2).elim
    have hmarg0 : ρ.partialTraceRight = 0 := by rw [hρ0, Matrix.partialTraceRight_zero]
    rw [hmarg0, Matrix.relativeEntropy_zero_left]
    exact hρ.relativeEntropy_nonneg hσ <| by
      rw [hρ0, Matrix.trace_zero]
      symm
      exact Finset.sum_eq_zero fun p _ => (IsEmpty.false p.2).elim
  rw [not_isEmpty_iff] at hn
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · rw [Matrix.relativeEntropy_of_not_ker_le hker]
    exact le_top
  have hker_marg :
      LinearMap.ker σ.partialTraceRight.mulVecLin ≤
        LinearMap.ker ρ.partialTraceRight.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    let w : n → m × n → ℂ := fun k p => if p.2 = k then v p.1 else 0
    have hsum_quad :
        (∑ k : n, RCLike.re (star (w k) ⬝ᵥ σ *ᵥ w k)) =
          RCLike.re (star v ⬝ᵥ σ.partialTraceRight *ᵥ v) := by
      rw [← map_sum]
      congr 1
      have hterm (k : n) :
          star (w k) ⬝ᵥ σ *ᵥ w k = ∑ x : m, ∑ y : m, star (v x) * σ (x, k) (y, k) * v y := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm, Finset.sum_eq_single k]
          · simp only [w, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Pi.star_apply, ite_eq_left rfl, mul_assoc]
          · intro k' _ hk'; simp [w, hk']
          · simp
        · intro k' _ hk'; simp [w, hk']
        · simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, partialTraceRight_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      have hreorder :
          (∑ k : n, star (v x) * σ (x, k) (y, k) * v y) =
            ∑ k : n, star (v x) * (σ (x, k) (y, k) * v y) :=
        Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      rw [hreorder, ← Finset.mul_sum]
      refine congrArg (star (v x) * ·) ?_
      exact Finset.sum_congr rfl fun k _ => by ring
    have hv_zero : RCLike.re (star v ⬝ᵥ σ.partialTraceRight *ᵥ v) = 0 := by
      rw [hv, dotProduct_zero, map_zero]
    rw [hv_zero] at hsum_quad
    have hwk_zero (k : n) : σ *ᵥ w k = 0 := by
      have hnn : ∀ k' ∈ (Finset.univ : Finset n), 0 ≤ RCLike.re (star (w k') ⬝ᵥ σ *ᵥ w k') :=
        fun k' _ => (RCLike.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg (w k'))).1
      have hre0 : RCLike.re (star (w k) ⬝ᵥ σ *ᵥ w k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_quad k (Finset.mem_univ k)
      classical
      let S := CFC.sqrt σ
      have hS : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
      have hSh : Sᴴ = S :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
      have hnorm : RCLike.re (star (S *ᵥ w k) ⬝ᵥ (S *ᵥ w k)) = 0 := by
        have hdot : star (S *ᵥ w k) ⬝ᵥ (S *ᵥ w k) = star (w k) ⬝ᵥ σ *ᵥ w k := by
          calc star (S *ᵥ w k) ⬝ᵥ (S *ᵥ w k)
              = (star (w k) ᵥ* Sᴴ) ⬝ᵥ (S *ᵥ w k) := by rw [Matrix.star_mulVec]
            _ = (star (w k) ᵥ* S) ⬝ᵥ (S *ᵥ w k) := by rw [hSh]
            _ = star (w k) ⬝ᵥ S *ᵥ (S *ᵥ w k) := by
                rw [← Matrix.dotProduct_mulVec (star (w k)) S]
            _ = star (w k) ⬝ᵥ σ *ᵥ w k := by rw [Matrix.mulVec_mulVec, hS]
        rw [hdot, hre0]
      have hSw : S *ᵥ w k = 0 := by
        have hre_sum : ∑ p : m × n, RCLike.re (star ((S *ᵥ w k) p) * (S *ᵥ w k) p) = 0 := by
          simpa [dotProduct, map_sum] using hnorm
        have hterm_nn (p : m × n) : 0 ≤ RCLike.re (star ((S *ᵥ w k) p) * (S *ᵥ w k) p) := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
            Complex.ofReal_re]
          exact sq_nonneg _
        ext p
        have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hterm_nn q).mp hre_sum p
          (Finset.mem_univ p)
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
          Complex.ofReal_re, sq_eq_zero_iff, norm_eq_zero] at hp0
        exact hp0
      rw [← hS, ← Matrix.mulVec_mulVec, hSw, Matrix.mulVec_zero]
    have hρwk (k : n) : ρ *ᵥ w k = 0 := hker (by simpa [Matrix.mulVecLin_apply] using hwk_zero k)
    ext i
    simp only [Matrix.mulVec, partialTraceRight_apply, dotProduct, Pi.zero_apply]
    have hsum_k : (∑ k : n, (ρ *ᵥ w k) (i, k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hρwk k, Pi.zero_apply]
    rw [← hsum_k]
    simp_rw [Finset.sum_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single k]
    · simp [w]
    · intro k' _ hk'; simp [w, hk']
    · simp
  let N : ℝ := Fintype.card n
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hstep_eps (ε : ℝ) (hε : 0 < ε) :
      Matrix.relativeEntropy ρ.partialTraceRight (σ.partialTraceRight + (N * ε) • 1) ≤
        Matrix.relativeEntropy ρ σ := by
    have hstep_eta (η : ℝ) (hη : 0 < η) :
        Matrix.relativeEntropy (ρ.partialTraceRight + (N * η) • 1)
            (σ.partialTraceRight + (N * ε) • 1) ≤
          Matrix.relativeEntropy (ρ + η • 1) (σ + ε • 1) := by
      have hpdρ : (ρ + η • (1 : Matrix (m × n) (m × n) ℂ)).PosDef := by
        simpa only [add_comm] using (Matrix.PosDef.one.smul hη).add_posSemidef hρ
      have hpdσ : (σ + ε • (1 : Matrix (m × n) (m × n) ℂ)).PosDef := by
        simpa only [add_comm] using (Matrix.PosDef.one.smul hε).add_posSemidef hσ
      have hmρ : (ρ + η • (1 : Matrix (m × n) (m × n) ℂ)).partialTraceRight =
          ρ.partialTraceRight + (N * η) • 1 := by
        rw [Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul,
          Matrix.partialTraceRight_one]
        ext i j
        simp [N, RCLike.real_smul_eq_coe_mul, mul_comm, mul_assoc]
      have hmσ : (σ + ε • (1 : Matrix (m × n) (m × n) ℂ)).partialTraceRight =
          σ.partialTraceRight + (N * ε) • 1 := by
        rw [Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul,
          Matrix.partialTraceRight_one]
        ext i j
        simp [N, RCLike.real_smul_eq_coe_mul, mul_comm, mul_assoc]
      rw [← hmρ, ← hmσ]
      exact relativeEntropy_partialTraceRight_le_posDef hpdρ hpdσ
    have hpd_margσ : (σ.partialTraceRight + (N * ε) • (1 : Matrix m m ℂ)).PosDef := by
      simpa only [add_comm] using
        (Matrix.PosDef.one.smul (mul_pos hN_pos hε)).add_posSemidef hσ.partialTraceRight
    have hpdσ : (σ + ε • (1 : Matrix (m × n) (m × n) ℂ)).PosDef := by
      simpa only [add_comm] using (Matrix.PosDef.one.smul hε).add_posSemidef hσ
    have hscale : Tendsto (fun η : ℝ => N * η) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => mul_pos hN_pos hη)
      have hcont : Continuous fun η : ℝ => N * η := continuous_const.mul continuous_id
      have ht : Tendsto (fun η : ℝ => N * η) (𝓝 0) (𝓝 (N * 0)) := hcont.continuousAt.tendsto
      rw [mul_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hlimL :=
      (tendsto_relativeEntropy_add_smul_one_left hρ.partialTraceRight hpd_margσ).comp hscale
    have hlimR := tendsto_relativeEntropy_add_smul_one_left hρ hpdσ
    have hle_eps :
        Matrix.relativeEntropy ρ.partialTraceRight (σ.partialTraceRight + (N * ε) • 1) ≤
          Matrix.relativeEntropy ρ (σ + ε • 1) :=
      le_of_tendsto_of_tendsto hlimL hlimR (eventually_nhdsWithin_of_forall hstep_eta)
    exact hle_eps.trans (relativeEntropy_add_smul_one_le hρ hσ hε)
  have hscale : Tendsto (fun ε : ℝ => N * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => mul_pos hN_pos hε)
    have hcont : Continuous fun ε : ℝ => N * ε := continuous_const.mul continuous_id
    have ht : Tendsto (fun ε : ℝ => N * ε) (𝓝 0) (𝓝 (N * 0)) := hcont.continuousAt.tendsto
    rw [mul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto
    ((tendsto_relativeEntropy_add_smul_one_right hρ.partialTraceRight hσ.partialTraceRight
      hker_marg).comp hscale)
    tendsto_const_nhds (eventually_nhdsWithin_of_forall hstep_eps)

/-- **Data processing inequality for left partial trace**: tracing out the first tensor
factor does not increase Umegaki relative entropy (`D(Tr₁ ρ ‖ Tr₁ σ) ≤ D(ρ ‖ σ)`). -/
theorem relativeEntropy_partialTraceLeft_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ σ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Matrix.relativeEntropy ρ.partialTraceLeft σ.partialTraceLeft ≤ Matrix.relativeEntropy ρ σ := by
  let e : n × m ≃ m × n := Equiv.prodComm n m
  have hL (X : Matrix (m × n) (m × n) ℂ) :
      (X.submatrix e e).partialTraceRight = X.partialTraceLeft := by
    ext i j
    simp [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply, e]
  rw [← hL ρ, ← hL σ]
  exact (relativeEntropy_partialTraceRight_le (hρ.submatrix e) (hσ.submatrix e)).trans_eq
    (relativeEntropy_submatrix_equiv e ρ σ)

/-- **Lindblad–Uhlmann data processing inequality**: quantum channels do not increase Umegaki
relative entropy (`D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)`) for any positive semidefinite operators `ρ, σ`. -/
theorem relativeEntropy_channel_le {m : Type u_1} {n : Type u_2} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Matrix.relativeEntropy (Φ ρ) (Φ σ) ≤ Matrix.relativeEntropy ρ σ := by
  obtain ⟨k, _, _, W, hW, hdil⟩ := exists_stinespring_channel Φ
  rw [hdil ρ, hdil σ]
  exact (relativeEntropy_partialTraceRight_le (hρ.mul_mul_conjTranspose_same W)
    (hσ.mul_mul_conjTranspose_same W)).trans_eq
    (relativeEntropy_conj_of_conjTranspose_mul_self hW ρ σ)

/-- **Bistochastic entropy monotonicity**: unital trace-preserving quantum channels (`Φ(1) = 1`)
do not decrease the von Neumann entropy (`S(ρ) ≤ S(Φ(ρ))`). -/
theorem vonNeumannEntropy_le_of_bistochastic {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : QuantumChannel m n) (hunital : Φ 1 = 1)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy ≤ (Φ ρ).vonNeumannEntropy := by
  have : Nonempty m := hρ.nonempty
  have hcard_eq : Fintype.card n = Fintype.card m := by
    have htr : (1 : Matrix n n ℂ).trace = (1 : Matrix m m ℂ).trace := by
      rw [← hunital, Φ.trace_map]
    simp only [Matrix.trace_one, Nat.cast_inj] at htr
    exact htr
  have : Nonempty n := Fintype.card_pos_iff.mp (hcard_eq ▸ Fintype.card_pos)
  let σ : Matrix m m ℂ := (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)
  have hσ : σ.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have hΦσ : Φ σ = (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) := by
    have hsmul : σ = ((Fintype.card m : ℂ)⁻¹ : ℂ) • (1 : Matrix m m ℂ) := by
      ext i j
      simp [σ, RCLike.real_smul_eq_coe_mul]
    rw [hsmul, Φ.map_smul, hunital, hcard_eq]
    ext i j
    simp [RCLike.real_smul_eq_coe_mul]
  have hdp := relativeEntropy_channel_le Φ hρ.posSemidef hσ.posSemidef
  rw [hΦσ] at hdp
  have hm0 : ((Fintype.card m : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hn0 : ((Fintype.card n : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hΦρ : (Φ ρ).IsDensityMatrix := Φ.isDensityMatrix_map hρ
  rw [hΦρ.isHermitian.relativeEntropy_smul_one hn0, hρ.isHermitian.relativeEntropy_smul_one hm0,
    hΦρ.re_trace, hρ.re_trace, mul_one, mul_one, Real.log_inv, Real.log_inv, hcard_eq,
    EReal.coe_le_coe_iff] at hdp
  linarith

end Papers.arxiv_1906_10798
