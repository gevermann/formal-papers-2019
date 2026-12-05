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
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.Analysis.Matrix.LiebConcavity
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Instances.Matrix

/-!
# Multipartite Quantum Subsystems, Pure States, Marginals, and Partition Products

This module formalizes Level 0 of the multipartite correlation and entanglement hierarchy from
Szilárd Szalay, *"k-stretchability of entanglement, and the duality of k-separability and
k-producibility"* (*Quantum* 3, 204 (2019); `arXiv:1906.10798`, Sections 2.1–2.2).

## Main declarations

- `H_L`, `H_X`, `StateSpace`, `FullStateSpace`, `emptySubsystemStarAlgEquiv`,
  `vonNeumannEntropy_empty`: multipartite and subsystem matrix algebras, density-matrix state
  spaces, and triviality of the empty subsystem `∅`.
- `IsPureState`, `isPureState_iff_exists_vec`, `vonNeumannEntropy_eq_zero_iff_isPureState`,
  `continuousOn_vonNeumannEntropy`,
  `vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_isPureState`: rank-1 projector
  characterization and zero-entropy characterization of pure states, continuity of von Neumann
  entropy, and Schmidt entropy symmetry across bipartite cuts.
- `subsystemSplit`, `subsystemMarginal`, `partitionPiEquiv`, `partitionTensor`,
  `isDensityMatrix_subsystemMarginal`, `isDensityMatrix_partitionTensor`,
  `subsystemMarginal_partitionTensor`, `vonNeumannEntropy_piKronecker`,
  `vonNeumannEntropy_partitionTensor`: partial-trace marginals and multi-factor partition tensor
  products.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Section 2.1: `H_L`, `H_X`, `StateSpace`, `FullStateSpace`,
    `emptySubsystemStarAlgEquiv`, `vonNeumannEntropy_empty`, `IsPureState`,
    `isPureState_iff_exists_vec`, `vonNeumannEntropy_eq_zero_iff_isPureState`.
  - Section 2.2: `subsystemMarginal`, `partitionTensor`,
    `subsystemMarginal_partitionTensor`, `vonNeumannEntropy_partitionTensor`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

section Level0

/-! ### Section 1: Multipartite Subsystems, States, Pure States, and Marginals -/

/-- Full multipartite matrix algebra on `∀ i : L, α i` over `ℂ`. -/
abbrev H_L {L : Type*} (α : L → Type*) : Type _ :=
  Matrix (∀ i : L, α i) (∀ i : L, α i) ℂ

/-- Subsystem matrix algebra on `∀ i : X, α i.1` over `ℂ` for `X : Finset L`. -/
abbrev H_X {L : Type*} (α : L → Type*) (X : Finset L) : Type _ :=
  Matrix (∀ i : X, α i.1) (∀ i : X, α i.1) ℂ

/-- Set of quantum states (density matrices) of subsystem `X : Finset L`. -/
def StateSpace {L : Type*} [DecidableEq L] (α : L → Type*) [∀ i, Fintype (α i)] (X : Finset L) :
    Set (H_X α X) :=
  {ρ | ρ.IsDensityMatrix}

/-- Set of quantum states (density matrices) of the full system `L`. -/
def FullStateSpace {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] : Set (H_L α) :=
  {ρ | ρ.IsDensityMatrix}

@[simp, grind =]
theorem mem_stateSpace_iff {L : Type*} [DecidableEq L] (α : L → Type*) [∀ i, Fintype (α i)]
    (X : Finset L) {ρ : H_X α X} : ρ ∈ StateSpace α X ↔ ρ.IsDensityMatrix := Iff.rfl

@[simp, grind =]
theorem mem_fullStateSpace_iff {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] {ρ : H_L α} : ρ ∈ FullStateSpace α ↔ ρ.IsDensityMatrix := Iff.rfl

private instance instUniqueEmptySubsystem {L : Type*} (α : L → Type*) :
    Unique (∀ i : (∅ : Finset L), α i.1) where
  default i := (Finset.notMem_empty i.1 i.2).elim
  uniq _ := funext fun i => (Finset.notMem_empty i.1 i.2).elim

/-- The trivial subsystem `X = ∅` has a one-dimensional algebra `H_X α ∅ ≃⋆ₐ[ℂ] Matrix Unit Unit ℂ`.
-/
def emptySubsystemStarAlgEquiv {L : Type*} (α : L → Type*) :
    H_X α ∅ ≃⋆ₐ[ℂ] Matrix Unit Unit ℂ where
  toFun M := Matrix.of fun _ _ => M default default
  invFun N := Matrix.of fun _ _ => N () ()
  left_inv M := by ext σ τ; rw [Subsingleton.elim σ default, Subsingleton.elim τ default]; rfl
  right_inv N := by ext u v; cases u; cases v; rfl
  map_mul' M N := by
    ext u v
    simp only [Matrix.of_apply, Matrix.mul_apply]
    change (∑ j : (∀ i : (∅ : Finset L), α i.1), M default j * N j default) =
      ∑ j : (∀ i : (∅ : Finset L), α i.1), M default default * N default default
    refine Finset.sum_congr (M := ℂ) rfl fun j _ => ?_
    rw [Subsingleton.elim j default]
  map_add' M N := by ext u v; rfl
  map_smul' c M := by ext u v; rfl
  map_star' M := by ext u v; rfl

/-- Every state of the empty subsystem `∅` is the identity `1` and has von Neumann entropy `0`. -/
theorem vonNeumannEntropy_empty {L : Type*} [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] {ρ : H_X α ∅} (hρ : ρ ∈ StateSpace α ∅) :
    ρ = 1 ∧ ρ.vonNeumannEntropy = 0 := by
  have htr : ρ.trace = 1 := hρ.trace
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_unique, default] at htr
  have h1 : ρ = 1 := by
    ext σ τ
    rw [Subsingleton.elim σ default, Subsingleton.elim τ default, Matrix.one_apply_eq]
    exact htr
  refine ⟨h1, ?_⟩
  rw [h1, Matrix.vonNeumannEntropy_one]

/-- A square complex matrix `π` is a *pure state* if it is a density matrix and an idempotent
projector (`π * π = π`). -/
def IsPureState {m : Type*} [Fintype m] (π : Matrix m m ℂ) : Prop :=
  π.IsDensityMatrix ∧ π * π = π

/-- Definitional expansion of `IsPureState`. -/
theorem isPureState_def {m : Type*} [Fintype m] (π : Matrix m m ℂ) :
    IsPureState π = (π.IsDensityMatrix ∧ π * π = π) := rfl

theorem IsPureState.isDensityMatrix {m : Type*} [Fintype m] {π : Matrix m m ℂ}
    (hπ : IsPureState π) : π.IsDensityMatrix := hπ.1

theorem IsPureState.mul_self {m : Type*} [Fintype m] {π : Matrix m m ℂ}
    (hπ : IsPureState π) : π * π = π := hπ.2

/-- A matrix `π` is a pure state if and only if `π = |ψ⟩⟨ψ|` for some unit vector `ψ : m → ℂ`
(`∑ i, ‖ψ i‖ ^ 2 = 1`). -/
theorem isPureState_iff_exists_vec {m : Type*} [Fintype m] (π : Matrix m m ℂ) :
    IsPureState π ↔
      ∃ ψ : m → ℂ, (∑ i, ‖ψ i‖ ^ 2 = 1) ∧ π = Matrix.of fun i j => ψ i * star (ψ j) := by
  classical
  constructor
  · rintro ⟨hπ, hsq⟩
    let hH := hπ.isHermitian
    let U : Matrix m m ℂ := hH.eigenvectorUnitary
    let d : m → ℝ := hH.eigenvalues
    have hspec : π = U * diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
    have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hd_sq (k : m) : d k ^ 2 = d k := by
      have hmul : (Uᴴ * π * U) * (Uᴴ * π * U) = Uᴴ * π * U := by
        calc (Uᴴ * π * U) * (Uᴴ * π * U)
            = Uᴴ * π * (U * Uᴴ) * π * U := by simp only [Matrix.mul_assoc]
          _ = Uᴴ * (π * π) * U := by simp only [hU1, Matrix.mul_one, Matrix.mul_assoc]
          _ = Uᴴ * π * U := by rw [hsq]
      have hD : Uᴴ * π * U = diagonal (RCLike.ofReal ∘ d) := by
        calc Uᴴ * π * U
            = Uᴴ * (U * diagonal (RCLike.ofReal ∘ d) * Uᴴ) * U := by rw [hspec]
          _ = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ d) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
          _ = diagonal (RCLike.ofReal ∘ d) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      rw [hD, diagonal_mul_diagonal] at hmul
      simpa [sq] using congrArg RCLike.re (congr_fun₂ hmul k k)
    have hd_01 (k : m) : d k = 0 ∨ d k = 1 := by
      have hfac : d k * (d k - 1) = 0 := by linarith [hd_sq k]
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hsum1 : ∑ k : m, d k = 1 := by
      have := congrArg RCLike.re hπ.trace
      simpa [hH.trace_eq_sum_eigenvalues] using this
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : m, d k₀ = 1 := by
      by_contra hall
      push Not at hall
      have hzero : ∀ k, d k = 0 := fun k => (hd_01 k).resolve_right (hall k)
      simp [hzero] at hsum1
    have hothers : ∀ k, k ≠ k₀ → d k = 0 := fun k hk => by
      rcases hd_01 k with h0 | h1
      · exact h0
      · exfalso
        have hle : d k₀ + d k ≤ ∑ j : m, d j :=
          Finset.add_le_sum (fun j _ => hπ.posSemidef.eigenvalues_nonneg j)
            (Finset.mem_univ k₀) (Finset.mem_univ k) hk.symm
        linarith
    refine ⟨fun i => U i k₀, ?_, ?_⟩
    · have hcol := congr_fun₂ hU2 k₀ k₀
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hcol
      have hre := congrArg RCLike.re hcol
      simp only [map_sum, RCLike.re_to_complex, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    · rw [hspec]
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, diagonal_apply]
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hk
        simp [hothers k hk]
      · simp
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨isDensityMatrix_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · let C : Matrix m Unit ℂ := Matrix.of fun i _ => ψ i
      have hC : C * Cᴴ = Matrix.of fun i j => ψ i * star (ψ j) := by
        ext i j; simp [C, Matrix.mul_apply]
      have hpsd : (C * Cᴴ).PosSemidef := by
        simpa only [Matrix.mul_one] using
          (PosDef.one (n := Unit) (R := ℂ)).posSemidef.mul_mul_conjTranspose_same C
      rwa [← hC]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      have hterm (i : m) : ψ i * star (ψ i) = ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
    · ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have hterm (k : m) : ψ i * star (ψ k) * (ψ k * star (ψ j)) =
          ψ i * ((‖ψ k‖ ^ 2 : ℝ) : ℂ) * star (ψ j) := by
        have hk : star (ψ k) * ψ k = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc ψ i * star (ψ k) * (ψ k * star (ψ j))
            = ψ i * (star (ψ k) * ψ k) * star (ψ j) := by ring
          _ = ψ i * ((‖ψ k‖ ^ 2 : ℝ) : ℂ) * star (ψ j) := by rw [hk]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, hψ,
        Complex.ofReal_one, mul_one]

/-- A density matrix has zero von Neumann entropy if and only if it is a pure state. -/
theorem vonNeumannEntropy_eq_zero_iff_isPureState {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy = 0 ↔ IsPureState ρ := by
  let hH := hρ.isHermitian
  let d : m → ℝ := hH.eigenvalues
  have hd_nn (i : m) : 0 ≤ d i := hρ.posSemidef.eigenvalues_nonneg i
  have hsum1 : ∑ i : m, d i = 1 := by
    have := congrArg RCLike.re hρ.trace
    simpa [hH.trace_eq_sum_eigenvalues] using this
  have hd_le1 (i : m) : d i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hd_nn j) (Finset.mem_univ i)).trans_eq hsum1
  have hterm_nn (i : m) : 0 ≤ Real.negMulLog (d i) :=
    Real.negMulLog_nonneg (hd_nn i) (hd_le1 i)
  rw [isPureState_def, and_iff_right hρ, hH.vonNeumannEntropy_eq_sum_negMulLog,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm_nn i]
  have hd_iff (i : m) : Real.negMulLog (d i) = 0 ↔ d i ^ 2 = d i := by
    rw [Real.negMulLog, neg_mul, neg_eq_zero, mul_eq_zero, Real.log_eq_zero]
    constructor
    · rintro (h0 | h1 | h1 | hm1)
      · simp [h0]
      · simp [h1]
      · simp [h1]
      · linarith [hd_nn i]
    · intro hsq
      have hfac : d i * (d i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h1)))
  simp_rw [Finset.mem_univ, forall_true_left, hd_iff]
  let U : Matrix m m ℂ := hH.eigenvectorUnitary
  have hspec : ρ = U * diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  constructor
  · intro hsq
    calc ρ * ρ
        = (U * diagonal (RCLike.ofReal ∘ d) * Uᴴ) * (U * diagonal (RCLike.ofReal ∘ d) * Uᴴ) := by
          conv_lhs => rw [hspec]
      _ = U * (diagonal (RCLike.ofReal ∘ d) * (Uᴴ * U) * diagonal (RCLike.ofReal ∘ d)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (RCLike.ofReal ∘ d) * diagonal (RCLike.ofReal ∘ d)) * Uᴴ := by
          rw [hU2, Matrix.mul_one]
      _ = U * diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
          congr 2
          rw [diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [diagonal_apply_eq, Function.comp_apply, ← sq]
            exact_mod_cast hsq i
          · simp [hij]
      _ = ρ := hspec.symm
  · intro hmul i
    have hD : Uᴴ * ρ * U = diagonal (RCLike.ofReal ∘ d) := by
      calc Uᴴ * ρ * U
          = Uᴴ * (U * diagonal (RCLike.ofReal ∘ d) * Uᴴ) * U := by rw [hspec]
        _ = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ d) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal (RCLike.ofReal ∘ d) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    have hD2 : (Uᴴ * ρ * U) * (Uᴴ * ρ * U) = Uᴴ * ρ * U := by
      calc (Uᴴ * ρ * U) * (Uᴴ * ρ * U)
          = Uᴴ * ρ * (U * Uᴴ) * ρ * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (ρ * ρ) * U := by simp only [hU1, Matrix.mul_one, Matrix.mul_assoc]
        _ = Uᴴ * ρ * U := by rw [hmul]
    rw [hD, diagonal_mul_diagonal] at hD2
    simpa [sq] using congrArg RCLike.re (congr_fun₂ hD2 i i)

/-- Continuity of `Matrix.vonNeumannEntropy` on Hermitian matrices over any `[RCLike 𝕜]`. -/
theorem continuousOn_vonNeumannEntropy_rclike {m 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [RCLike 𝕜] :
    ContinuousOn (Matrix.vonNeumannEntropy : Matrix m m 𝕜 → ℝ) {A | A.IsHermitian} := by
  have hcont_cfc : ContinuousOn (cfc Real.negMulLog : Matrix m m 𝕜 → Matrix m m 𝕜)
      {A | IsSelfAdjoint A} :=
    TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog
  have heq : {A : Matrix m m 𝕜 | A.IsHermitian} = {A : Matrix m m 𝕜 | IsSelfAdjoint A} := by
    ext A; exact isHermitian_iff_isSelfAdjoint
  have hfun : (Matrix.vonNeumannEntropy : Matrix m m 𝕜 → ℝ) =
      (fun M : Matrix m m 𝕜 => RCLike.re M.trace) ∘ cfc Real.negMulLog :=
    funext vonNeumannEntropy_def
  rw [heq, hfun]
  have htr : Continuous (fun M : Matrix m m 𝕜 => RCLike.re M.trace) := by
    change Continuous fun M : Matrix m m 𝕜 => RCLike.re (∑ i : m, M i i)
    fun_prop
  exact htr.comp_continuousOn hcont_cfc

/-- Continuity of `Matrix.vonNeumannEntropy` on the set of complex Hermitian matrices. -/
theorem continuousOn_vonNeumannEntropy {m : Type*} [Fintype m] [DecidableEq m] :
    ContinuousOn (Matrix.vonNeumannEntropy : Matrix m m ℂ → ℝ) {A | A.IsHermitian} :=
  continuousOn_vonNeumannEntropy_rclike

private lemma vonNeumannEntropy_mul_conjTranspose_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) :
    (M * Mᴴ).vonNeumannEntropy = (Mᴴ * M).vonNeumannEntropy := by
  have hA : (M * Mᴴ).IsHermitian := isHermitian_mul_conjTranspose_self M
  have hB : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  rw [hA.vonNeumannEntropy_eq_sum_negMulLog, hB.vonNeumannEntropy_eq_sum_negMulLog]
  rcases le_total (Fintype.card m) (Fintype.card n) with hle | hle
  · have h := hB.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hA
      (charpoly_mul_comm_of_le Mᴴ M hle) Real.negMulLog
    simpa [Real.negMulLog_zero] using h.symm
  · have h := hA.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hB
      (charpoly_mul_comm_of_le M Mᴴ hle) Real.negMulLog
    simpa [Real.negMulLog_zero] using h

private lemma vonNeumannEntropy_transpose {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) : Aᵀ.vonNeumannEntropy = A.vonNeumannEntropy := by
  by_cases hA : A.IsHermitian
  · have hAt : Aᵀ.IsHermitian := by
      ext i j; exact congr_fun₂ hA.eq j i
    have hcp : Aᵀ.charpoly = Polynomial.X ^ 0 * A.charpoly := by
      rw [pow_zero, one_mul, Matrix.charpoly_transpose]
    have h := hAt.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hA hcp Real.negMulLog
    rw [hAt.vonNeumannEntropy_eq_sum_negMulLog, hA.vonNeumannEntropy_eq_sum_negMulLog]
    simpa using h
  · have hAt : ¬ Aᵀ.IsHermitian := fun h => hA <| by
      ext i j; exact congr_fun₂ h.eq j i
    rw [vonNeumannEntropy_def, vonNeumannEntropy_def,
      cfc_apply_of_not_predicate _ (mt isHermitian_iff_isSelfAdjoint.mpr hAt),
      cfc_apply_of_not_predicate _ (mt isHermitian_iff_isSelfAdjoint.mpr hA),
      trace_zero, map_zero]

/-- For a pure bipartite state `π` on `m × n`, both reduced density matrices `partialTraceRight π`
and `partialTraceLeft π` have the same von Neumann entropy. -/
theorem vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_isPureState
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {π : Matrix (m × n) (m × n) ℂ} (hπ : IsPureState π) :
    π.partialTraceRight.vonNeumannEntropy = π.partialTraceLeft.vonNeumannEntropy := by
  obtain ⟨ψ, _, rfl⟩ := (isPureState_iff_exists_vec π).mp hπ
  let M : Matrix m n ℂ := Matrix.of fun i a => ψ (i, a)
  have hR : (Matrix.of fun p q : m × n => ψ p * star (ψ q)).partialTraceRight = M * Mᴴ := by
    ext i j
    simp only [partialTraceRight_apply, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, M]
  have hL : (Matrix.of fun p q : m × n => ψ p * star (ψ q)).partialTraceLeft = (Mᴴ * M)ᵀ := by
    ext a b
    simp only [partialTraceLeft_apply, Matrix.of_apply, transpose_apply, Matrix.mul_apply,
      conjTranspose_apply, M]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hR, hL, vonNeumannEntropy_transpose, vonNeumannEntropy_mul_conjTranspose_self M]

/-! ### Section 2: Subsystem Marginals and Multi-Factor Partition Tensor Products -/

/-- Canonical equivalence splitting `∀ i : L, α i` into coordinates in `X : Finset L` on the left
and coordinates outside `X` on the right. -/
def subsystemSplit {L : Type*} [DecidableEq L] (α : L → Type*) (X : Finset L) :
    (∀ i : L, α i) ≃ (∀ i : X, α i.1) × (∀ i : {j : L // j ∉ X}, α i.1) where
  toFun σ := (fun i => σ i.1, fun j => σ j.1)
  invFun p i := dite (i ∈ X) (fun hi => p.1 ⟨i, hi⟩) (fun hi => p.2 ⟨i, hi⟩)
  left_inv σ := funext fun i => by by_cases hi : i ∈ X <;> simp [hi]
  right_inv p := Prod.ext (funext fun i => by simp [i.2]) (funext fun j => by simp [j.2])

@[simp, grind =]
theorem subsystemSplit_apply_fst {L : Type*} [DecidableEq L] (α : L → Type*) (X : Finset L)
    (σ : ∀ i : L, α i) : (subsystemSplit α X σ).1 = fun i : X => σ i.1 := rfl

@[simp, grind =]
theorem subsystemSplit_apply_snd {L : Type*} [DecidableEq L] (α : L → Type*) (X : Finset L)
    (σ : ∀ i : L, α i) :
    (subsystemSplit α X σ).2 = fun j : {j : L // j ∉ X} => σ j.1 := rfl

@[simp, grind =]
theorem subsystemSplit_symm_apply_mem {L : Type*} [DecidableEq L] (α : L → Type*)
    (X : Finset L) (a : ∀ i : X, α i.1) (τ : ∀ j : {j : L // j ∉ X}, α j.1)
    {i : L} (hi : i ∈ X) :
    (subsystemSplit α X).symm (a, τ) i = a ⟨i, hi⟩ := by
  simp [subsystemSplit, hi]

@[simp, grind =]
theorem subsystemSplit_symm_apply_notMem {L : Type*} [DecidableEq L] (α : L → Type*)
    (X : Finset L) (a : ∀ i : X, α i.1) (τ : ∀ j : {j : L // j ∉ X}, α j.1)
    {i : L} (hi : i ∉ X) :
    (subsystemSplit α X).symm (a, τ) i = τ ⟨i, hi⟩ := by
  simp [subsystemSplit, hi]

/-- Reduced operator (partial trace marginal) `Tr_{L \ X}(ρ)` of a multipartite operator `ρ`
onto subsystem `X : Finset L`. -/
def subsystemMarginal {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) (ρ : H_L α) : H_X α X :=
  Matrix.partialTraceRight (ρ.submatrix (subsystemSplit α X).symm (subsystemSplit α X).symm)

/-- Definitional expansion of `subsystemMarginal`. -/
theorem subsystemMarginal_def {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) (ρ : H_L α) :
    subsystemMarginal α X ρ =
      Matrix.partialTraceRight (ρ.submatrix (subsystemSplit α X).symm (subsystemSplit α X).symm) :=
  rfl

@[simp, grind =]
theorem subsystemMarginal_apply {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) (ρ : H_L α) (a b : ∀ i : X, α i.1) :
    subsystemMarginal α X ρ a b =
      ∑ τ : ∀ j : {j : L // j ∉ X}, α j.1,
        ρ ((subsystemSplit α X).symm (a, τ)) ((subsystemSplit α X).symm (b, τ)) := by
  simp [subsystemMarginal_def]

@[simp]
theorem subsystemMarginal_zero {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) :
    subsystemMarginal α X (0 : H_L α) = 0 := by
  ext a b; simp

@[simp]
theorem subsystemMarginal_add {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) (ρ₁ ρ₂ : H_L α) :
    subsystemMarginal α X (ρ₁ + ρ₂) = subsystemMarginal α X ρ₁ + subsystemMarginal α X ρ₂ := by
  ext a b; simp [Finset.sum_add_distrib]

@[simp]
theorem subsystemMarginal_smul {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) (c : ℂ) (ρ : H_L α) :
    subsystemMarginal α X (c • ρ) = c • subsystemMarginal α X ρ := by
  ext a b; simp [← Finset.mul_sum]

@[simp]
theorem trace_subsystemMarginal {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) (ρ : H_L α) :
    (subsystemMarginal α X ρ).trace = ρ.trace := by
  rw [subsystemMarginal_def, trace_partialTraceRight]
  simp only [Matrix.trace, Matrix.diag_apply, submatrix_apply]
  exact Equiv.sum_comp (subsystemSplit α X).symm fun σ => ρ σ σ

theorem PosSemidef.subsystemMarginal {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) {ρ : H_L α} (hρ : ρ.PosSemidef) :
    (subsystemMarginal α X ρ).PosSemidef := by
  rw [subsystemMarginal_def]
  exact (hρ.submatrix (subsystemSplit α X).symm).partialTraceRight

theorem isDensityMatrix_subsystemMarginal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (X : Finset L) {ρ : H_L α}
    (hρ : ρ.IsDensityMatrix) : (subsystemMarginal α X ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨PosSemidef.subsystemMarginal α X hρ.posSemidef, (trace_subsystemMarginal α X ρ).trans hρ.trace⟩

/-- Continuous `ℝ`-linear map packaging `subsystemMarginal α X`. -/
def subsystemMarginalCLM {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) : H_L α →L[ℝ] H_X α X where
  toFun := subsystemMarginal α X
  map_add' := subsystemMarginal_add α X
  map_smul' c ρ := by
    change subsystemMarginal α X ((c : ℂ) • ρ) = (c : ℂ) • subsystemMarginal α X ρ
    exact subsystemMarginal_smul α X (c : ℂ) ρ
  cont := by
    refine continuous_matrix fun a b => ?_
    simp only [subsystemMarginal_apply]
    exact continuous_finsetSum _ fun τ _ => continuous_id.matrix_elem _ _

@[simp, grind =]
theorem subsystemMarginalCLM_apply {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) (ρ : H_L α) :
    subsystemMarginalCLM α X ρ = subsystemMarginal α X ρ := rfl

/-- Canonical equivalence reindexing `∀ i : L, α i` into `∀ X : ξ.parts, ∀ i : X.1, α i.1`
for a partition `ξ` of `Finset.univ`. -/
def partitionPiEquiv {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    (ξ : Finpartition (Finset.univ : Finset L)) :
    (∀ i : L, α i) ≃ (∀ X : ξ.parts, ∀ i : X.1, α i.1) where
  toFun σ X i := σ i.1
  invFun τ i :=
    τ ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
      ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩
  left_inv σ := funext fun _ => rfl
  right_inv τ := funext fun X => funext fun i => by
    obtain ⟨B, hB⟩ := X
    obtain ⟨x, hx⟩ := i
    have hpart : ξ.part x = B := ξ.part_eq_of_mem hB hx
    subst hpart
    rfl

@[simp, grind =]
theorem partitionPiEquiv_apply {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    (ξ : Finpartition (Finset.univ : Finset L)) (σ : ∀ i : L, α i)
    (X : ξ.parts) (i : X.1) :
    partitionPiEquiv α ξ σ X i = σ i.1 := rfl

@[simp, grind =]
theorem partitionPiEquiv_symm_apply {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    (ξ : Finpartition (Finset.univ : Finset L))
    (τ : ∀ X : ξ.parts, ∀ i : X.1, α i.1) (i : L) :
    (partitionPiEquiv α ξ).symm τ i =
      τ ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
        ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩ := rfl

/-- Tensor product `⨂_{X ∈ ξ} ρ_X` of subsystem operators `ρs : ∀ X : ξ.parts, H_X α X.1`
along a partition `ξ : Finpartition (Finset.univ : Finset L)`. -/
def partitionTensor {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    (ξ : Finpartition (Finset.univ : Finset L))
    (ρs : ∀ X : ξ.parts, H_X α X.1) : H_L α :=
  (Matrix.piKronecker ρs).submatrix (partitionPiEquiv α ξ) (partitionPiEquiv α ξ)

/-- Definitional expansion of `partitionTensor`. -/
theorem partitionTensor_def {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    (ξ : Finpartition (Finset.univ : Finset L))
    (ρs : ∀ X : ξ.parts, H_X α X.1) :
    partitionTensor α ξ ρs =
      (Matrix.piKronecker ρs).submatrix (partitionPiEquiv α ξ) (partitionPiEquiv α ξ) := rfl

@[simp, grind =]
theorem partitionTensor_apply {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    (ξ : Finpartition (Finset.univ : Finset L))
    (ρs : ∀ X : ξ.parts, H_X α X.1) (σ τ : ∀ i : L, α i) :
    partitionTensor α ξ ρs σ τ =
      ∏ X : ξ.parts, ρs X (fun i => σ i.1) (fun i => τ i.1) := by
  simp only [partitionTensor_def, submatrix_apply, piKronecker_apply]
  refine Finset.prod_congr rfl fun X _ => ?_
  rfl

theorem PosSemidef.partitionTensor {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Finite (α i)] (ξ : Finpartition (Finset.univ : Finset L))
    {ρs : ∀ X : ξ.parts, H_X α X.1} (hρs : ∀ X, (ρs X).PosSemidef) :
    (partitionTensor α ξ ρs).PosSemidef := by
  rw [partitionTensor_def]
  exact (PosSemidef.piKronecker hρs).submatrix (partitionPiEquiv α ξ)

theorem trace_partitionTensor {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (ξ : Finpartition (Finset.univ : Finset L))
    (ρs : ∀ X : ξ.parts, H_X α X.1) :
    (partitionTensor α ξ ρs).trace = ∏ X : ξ.parts, (ρs X).trace := by
  rw [partitionTensor_def, ← trace_piKronecker]
  simp only [Matrix.trace, Matrix.diag_apply, submatrix_apply]
  exact Equiv.sum_comp (partitionPiEquiv α ξ) fun x => Matrix.piKronecker ρs x x

theorem isDensityMatrix_partitionTensor {L : Type*} [Fintype L] [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (ξ : Finpartition (Finset.univ : Finset L))
    {ρs : ∀ X : ξ.parts, H_X α X.1} (hρs : ∀ X, (ρs X).IsDensityMatrix) :
    (partitionTensor α ξ ρs).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨PosSemidef.partitionTensor α ξ fun X => (hρs X).posSemidef, ?_⟩
  rw [trace_partitionTensor]
  exact Finset.prod_eq_one fun X _ => (hρs X).trace

/-- Tracing out all subsystems except `X ∈ ξ.parts` from `partitionTensor α ξ ρs` recovers `ρs X`
whenever all other factors have unit trace. -/
theorem subsystemMarginal_partitionTensor {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : Finpartition (Finset.univ : Finset L))
    (ρs : ∀ Y : ξ.parts, H_X α Y.1) (htr : ∀ Y : ξ.parts, (ρs Y).trace = 1)
    (X : Finset L) (hX : X ∈ ξ.parts) :
    subsystemMarginal α X (partitionTensor α ξ ρs) = ρs ⟨X, hX⟩ := by
  let e : (∀ j : {j : L // j ∉ X}, α j.1) ≃
      (∀ Y : {Y : ξ.parts // Y ≠ ⟨X, hX⟩}, ∀ i : Y.1.1, α i.1) :=
    { toFun := fun τ Y i =>
        τ ⟨i.1, fun hiX => Y.2 (Subtype.ext (ξ.eq_of_mem_parts Y.1.2 hX i.2 hiX))⟩
      invFun := fun η j =>
        have hjX : (⟨ξ.part j.1, ξ.part_mem.2 (Finset.mem_univ j.1)⟩ : ξ.parts) ≠ ⟨X, hX⟩ :=
          fun heq => j.2 (by
            have hmem := ξ.mem_part_self.2 (Finset.mem_univ j.1)
            have heq' : ξ.part j.1 = X := congrArg Subtype.val heq
            rwa [heq'] at hmem)
        η ⟨⟨ξ.part j.1, ξ.part_mem.2 (Finset.mem_univ j.1)⟩, hjX⟩
          ⟨j.1, ξ.mem_part_self.2 (Finset.mem_univ j.1)⟩
      left_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      right_inv := fun η => funext fun Y => funext fun i => by
        obtain ⟨⟨B, hB⟩, _⟩ := Y
        obtain ⟨x, hx⟩ := i
        have hpart : ξ.part x = B := ξ.part_eq_of_mem hB hx
        subst hpart
        rfl }
  ext a b
  rw [subsystemMarginal_apply]
  simp_rw [partitionTensor_apply, Fintype.prod_eq_mul_prod_subtype_ne _ (⟨X, hX⟩ : ξ.parts)]
  have hhead (τ : ∀ j : {j : L // j ∉ X}, α j.1) :
      ρs ⟨X, hX⟩ (fun i => (subsystemSplit α X).symm (a, τ) i.1)
          (fun i => (subsystemSplit α X).symm (b, τ) i.1) =
        ρs ⟨X, hX⟩ a b := by
    congr 1 <;> ext i <;> exact subsystemSplit_symm_apply_mem α X _ τ i.2
  simp_rw [hhead, ← Finset.mul_sum]
  have htail : (∑ τ : ∀ j : {j : L // j ∉ X}, α j.1,
      ∏ Y : {Y : ξ.parts // Y ≠ ⟨X, hX⟩},
        ρs Y.1 (fun i => (subsystemSplit α X).symm (a, τ) i.1)
          (fun i => (subsystemSplit α X).symm (b, τ) i.1)) = 1 := by
    have hrewrite (τ : ∀ j : {j : L // j ∉ X}, α j.1) :
        (∏ Y : {Y : ξ.parts // Y ≠ ⟨X, hX⟩},
          ρs Y.1 (fun i => (subsystemSplit α X).symm (a, τ) i.1)
            (fun i => (subsystemSplit α X).symm (b, τ) i.1)) =
          ∏ Y : {Y : ξ.parts // Y ≠ ⟨X, hX⟩}, ρs Y.1 (e τ Y) (e τ Y) := by
      refine Finset.prod_congr rfl fun Y _ => ?_
      have hiX (i : Y.1.1) : i.1 ∉ X :=
        fun hi => Y.2 (Subtype.ext (ξ.eq_of_mem_parts Y.1.2 hX i.2 hi))
      congr 1 <;> ext i <;> exact subsystemSplit_symm_apply_notMem α X _ τ (hiX i)
    simp_rw [hrewrite]
    have hsum : (∑ τ : ∀ j : {j : L // j ∉ X}, α j.1,
        ∏ Y : {Y : ξ.parts // Y ≠ ⟨X, hX⟩}, ρs Y.1 (e τ Y) (e τ Y)) =
        ∑ η : (∀ Y : {Y : ξ.parts // Y ≠ ⟨X, hX⟩}, ∀ i : Y.1.1, α i.1),
          ∏ Y : {Y : ξ.parts // Y ≠ ⟨X, hX⟩}, ρs Y.1 (η Y) (η Y) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    refine hsum.trans ?_
    refine (Fintype.prod_sum (fun (Y : {Y : ξ.parts // Y ≠ ⟨X, hX⟩})
      (v : ∀ i : Y.1.1, α i.1) => ρs Y.1 v v)).symm.trans ?_
    exact Finset.prod_eq_one fun Y _ => htr Y.1
  rw [htail, mul_one]

private lemma isHermitian_real_smul {m 𝕜 : Type*} [RCLike 𝕜] {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

/-- Additivity of von Neumann entropy across multi-factor Kronecker products of density matrices.
-/
theorem vonNeumannEntropy_piKronecker {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)] [RCLike 𝕜]
    {M : ∀ j, Matrix (β j) (β j) 𝕜} (hM : ∀ j, (M j).IsDensityMatrix) :
    (Matrix.piKronecker M).vonNeumannEntropy = ∑ j : ι, (M j).vonNeumannEntropy := by
  have hnonempty (j : ι) : Nonempty (β j) := (hM j).nonempty
  let g (j : ι) (t : ℝ) : Matrix (β j) (β j) 𝕜 :=
    (1 - t) • M j + t • ((Fintype.card (β j) : ℝ)⁻¹ • (1 : Matrix (β j) (β j) 𝕜))
  have hg_herm (j : ι) (t : ℝ) : (g j t).IsHermitian :=
    (isHermitian_real_smul (hM j).isHermitian (1 - t)).add
      (isHermitian_real_smul (isHermitian_one.smul (IsSelfAdjoint.all _)) t)
  have hg_posdef {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
      (Matrix.piKronecker (fun j => g j t)).vonNeumannEntropy =
        ∑ j : ι, (g j t).vonNeumannEntropy := by
    have hpd (j : ι) : (g j t).PosDef := by
      simpa only [g, add_comm] using (posDef_inv_card_smul_one.smul ht0).add_posSemidef
        ((hM j).posSemidef.smul (sub_nonneg.mpr ht1.le))
    have htr (j : ι) : (g j t).trace = 1 :=
      (convex_setOf_isDensityMatrix (hM j) isDensityMatrix_inv_card_smul_one
        (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)).trace
    have hpi_pd : (Matrix.piKronecker (fun j => g j t)).PosDef := PosDef.piKronecker hpd
    rw [hpi_pd.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      PosDef.cfc_log_piKronecker hpd,
      trace_mul_multiKroneckerSum _ fun j =>
        marginal_piKronecker_of_trace_one (fun k => g k t) fun k _ => htr k,
      map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (hpd j).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log.symm
  let G : ℝ → Matrix (∀ j, β j) (∀ j, β j) 𝕜 := fun t => Matrix.piKronecker (fun j => g j t)
  have hG_cont : Continuous G := by
    refine continuous_matrix fun σ τ => ?_
    simp only [G, piKronecker_apply, g]
    fun_prop
  have hG_tendsto : Tendsto (fun t => (G t).vonNeumannEntropy) (𝓝[>] (0 : ℝ))
      (𝓝 (Matrix.piKronecker M).vonNeumannEntropy) := by
    have h0 : G 0 = Matrix.piKronecker M := by ext σ τ; simp [G, g]
    have hwithin : Tendsto G (𝓝[>] (0 : ℝ))
        (𝓝[{A : Matrix (∀ j, β j) (∀ j, β j) 𝕜 | A.IsHermitian}] (Matrix.piKronecker M)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h0 ▸ hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.of_forall fun t => IsHermitian.piKronecker fun j => hg_herm j t)
    exact (continuousOn_vonNeumannEntropy_rclike (Matrix.piKronecker M)
      (IsHermitian.piKronecker fun j => (hM j).isHermitian)).tendsto.comp hwithin
  have hsum_tendsto : Tendsto (fun t => ∑ j : ι, (g j t).vonNeumannEntropy) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : ι, (M j).vonNeumannEntropy)) := by
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    have hj_cont : Continuous (g j) := by dsimp only [g]; fun_prop
    have hj0 : g j 0 = M j := by simp [g]
    have hj_within : Tendsto (g j) (𝓝[>] (0 : ℝ))
        (𝓝[{A : Matrix (β j) (β j) 𝕜 | A.IsHermitian}] (M j)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hj0 ▸ hj_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.of_forall fun t => hg_herm j t)
    exact (continuousOn_vonNeumannEntropy_rclike (M j) (hM j).isHermitian).tendsto.comp
      hj_within
  have hev : (fun t => (G t).vonNeumannEntropy) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t => ∑ j : ι, (g j t).vonNeumannEntropy) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hg_posdef ht.1 ht.2
  exact tendsto_nhds_unique (hG_tendsto.congr' hev) hsum_tendsto

/-- Additivity of von Neumann entropy across partition tensor products of subsystem density
matrices. -/
theorem vonNeumannEntropy_partitionTensor {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : Finpartition (Finset.univ : Finset L))
    {ρs : ∀ X : ξ.parts, H_X α X.1} (hρs : ∀ X, (ρs X).IsDensityMatrix) :
    (partitionTensor α ξ ρs).vonNeumannEntropy = ∑ X : ξ.parts, (ρs X).vonNeumannEntropy := by
  rw [partitionTensor_def, vonNeumannEntropy_submatrix_equiv (partitionPiEquiv α ξ),
    vonNeumannEntropy_piKronecker hρs]

end Level0

end Papers.arxiv_1906_10798
