module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Coladangelo, Debbie Leung, "Additive
   entanglemement measures cannot be more than asymptotically continuous", arXiv:1910.11354
   (v1), https://arxiv.org/abs/1910.11354v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_11354.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Single-System Density Quantities, Continuity, Additivity, and Permutation Invariance

This module formalizes the single-system definitions of Andrea Coladangelo and Debbie Leung,
*Additive entanglemement measures cannot be more than asymptotically continuous*
(`arXiv:1910.11354v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_11354.DensityMatrix`: subtype `{ρ : Matrix (Fin d) (Fin d) ℂ //
  ρ.IsDensityMatrix}` representing `𝒟(d)`, with tensor product `DensityMatrix.tensor` and
  basis transport `DensityMatrix.ofEquiv`.
* `Papers.arxiv_1910_11354.DensityQuantity`: a non-negative quantity `f : 𝒟(*) → ℝ₊` defined
  across all finite dimensions `d`.
* `Papers.arxiv_1910_11354.VanishesAtZeroRight`,
  `Papers.arxiv_1910_11354.IsAsymptoticallyContinuous`,
  `Papers.arxiv_1910_11354.IsMoreThanAsymptoticallyContinuous`: right-hand vanishing of `η`,
  asymptotic continuity, and "more than asymptotic" continuity.
* `Papers.arxiv_1910_11354.IsMoreThanAsymptoticallyContinuous.isAsymptoticallyContinuous`: every
  more-than-asymptotically-continuous quantity is asymptotically continuous.
* `Papers.arxiv_1910_11354.IsNonConstant`, `Papers.arxiv_1910_11354.IsTensorAdditive`,
  `Papers.arxiv_1910_11354.registerPermUnitary`,
  `Papers.arxiv_1910_11354.IsPermutationInvariant`: non-constancy, tensor-product additivity,
  and invariance under arbitrary register permutations `U_π μ U_π†`.

## Source correspondence

* `main.tex:115-121`: `𝒟(d)`, `𝒟(*)`, and `ℝ₊` (`DensityMatrix`, `DensityQuantity`).
* `main.tex:123-132`: `IsAsymptoticallyContinuous`.
* `main.tex:147-157`:
  `IsMoreThanAsymptoticallyContinuous`.
* `main.tex:159-178`: `IsNonConstant`, `registerPermUnitary`, `IsPermutationInvariant`,
  `IsTensorAdditive`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1910_11354

open Filter Matrix Topology
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Density matrices and non-negative quantities on `𝒟(*)` -/

/-- A `d`-dimensional quantum density matrix `ρ ∈ 𝒟(d)`, represented as a `d × d` positive
semidefinite complex matrix of trace `1`. -/
abbrev DensityMatrix (d : ℕ) : Type :=
  {ρ : Matrix (Fin d) (Fin d) ℂ // ρ.IsDensityMatrix}

/-- Tensor product `ρ ⊗ σ ∈ 𝒟(d₁ * d₂)` of two density matrices `ρ ∈ 𝒟(d₁)` and `σ ∈ 𝒟(d₂)`,
represented in the canonical product basis `finProdFinEquiv`. -/
def DensityMatrix.tensor {d₁ d₂ : ℕ} (ρ : DensityMatrix d₁) (σ : DensityMatrix d₂) :
    DensityMatrix (d₁ * d₂) :=
  ⟨finKronecker ρ.1 σ.1, isDensityMatrix_finKronecker ρ.2 σ.2⟩

@[simp]
theorem DensityMatrix.coe_tensor {d₁ d₂ : ℕ} (ρ : DensityMatrix d₁) (σ : DensityMatrix d₂) :
    (ρ.tensor σ).1 = finKronecker ρ.1 σ.1 := by
  rfl

/-- Reindex a density matrix on an arbitrary `Fintype` index `ι` along an equivalence
`e : Fin d ≃ ι` to obtain an element of `DensityMatrix d`. -/
def DensityMatrix.ofEquiv {ι : Type*} [Fintype ι] {d : ℕ} (e : Fin d ≃ ι)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) : DensityMatrix d :=
  ⟨ρ.submatrix e e, (isDensityMatrix_submatrix_equiv e).mpr hρ⟩

@[simp]
theorem DensityMatrix.coe_ofEquiv {ι : Type*} [Fintype ι] {d : ℕ} (e : Fin d ≃ ι)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) :
    (DensityMatrix.ofEquiv e ρ hρ).1 = ρ.submatrix e e := by
  rfl

/-- Any two `1 × 1` density matrices coincide. -/
theorem DensityMatrix.eq_of_dim_one (μ ν : DensityMatrix 1) : μ = ν := by
  apply Subtype.ext
  ext i j
  fin_cases i
  fin_cases j
  have h1 := μ.2.trace
  have h2 := ν.2.trace
  simp [Matrix.trace] at h1 h2
  exact h1.trans h2.symm

/-- A quantity `f : 𝒟(*) → ℝ₊` defined on the union `𝒟(*) = ⋃_d 𝒟(d)` of density matrices across
all finite dimensions `d` and taking non-negative real values (`ℝ₊ = [0, ∞)`). -/
structure DensityQuantity where
  /-- Evaluation of the quantity on a `d`-dimensional density matrix `ρ ∈ 𝒟(d)`. -/
  eval : ∀ {d : ℕ}, DensityMatrix d → ℝ
  /-- Every value `f(ρ)` lies in `ℝ₊ = {x : ℝ | 0 ≤ x}`. -/
  eval_nonneg : ∀ {d : ℕ} (ρ : DensityMatrix d), 0 ≤ eval ρ

instance : CoeFun DensityQuantity (fun _ ↦ ∀ {d : ℕ}, DensityMatrix d → ℝ) where
  coe f := f.eval

@[simp]
theorem DensityQuantity.coe_mk (eval : ∀ {d : ℕ}, DensityMatrix d → ℝ)
    (hnonneg : ∀ {d : ℕ} (ρ : DensityMatrix d), 0 ≤ eval ρ) {d : ℕ} (ρ : DensityMatrix d) :
    (DensityQuantity.mk eval hnonneg) ρ = eval ρ := by
  rfl

/-- Transporting a `DensityMatrix d₁` along a dimension equality `h : d₁ = d₂` via `finCongr`
leaves every `DensityQuantity` invariant. -/
theorem DensityQuantity.eval_congr (f : DensityQuantity) {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (ρ : DensityMatrix d₁) :
    f (DensityMatrix.ofEquiv (finCongr h.symm) ρ.1 ρ.2) = f ρ := by
  subst h
  rfl

/-! ### 2. Asymptotic continuity and "more than asymptotic" continuity -/

/-- A function `η : ℝ → ℝ` vanishes as `t → 0⁺` ("vanishes with `‖μ - ν‖₁`") if `η(t) → 0`
along `𝓝[≥] 0`. In particular, since `0 ∈ [0, ∞)`, this implies `η 0 = 0`. -/
def VanishesAtZeroRight (η : ℝ → ℝ) : Prop :=
  Tendsto η (𝓝[≥] 0) (𝓝 0)

theorem vanishesAtZeroRight_iff {η : ℝ → ℝ} :
    VanishesAtZeroRight η ↔ Tendsto η (𝓝[≥] 0) (𝓝 0) :=
  Iff.rfl

theorem VanishesAtZeroRight.apply_zero {η : ℝ → ℝ} (hη : VanishesAtZeroRight η) : η 0 = 0 := by
  have hpure : Tendsto η (pure 0) (𝓝 0) := hη.mono_left (pure_le_nhdsWithin le_rfl)
  exact tendsto_nhds_unique (tendsto_pure_nhds η 0) hpure

/-- **Asymptotic continuity**: a quantity `f : 𝒟(*) → ℝ₊` is
asymptotically continuous if there exist a constant `K : ℝ` and a dimension-independent function
`η : ℝ → ℝ` vanishing as its argument tends to `0⁺` such that for every `d : ℕ` and all
`μ, ν ∈ 𝒟(d)`, `|f(μ) - f(ν)| ≤ K ‖μ - ν‖₁ log d + η(‖μ - ν‖₁)`. -/
def IsAsymptoticallyContinuous (f : DensityQuantity) : Prop :=
  ∃ (K : ℝ) (η : ℝ → ℝ), VanishesAtZeroRight η ∧
    ∀ {d : ℕ} (μ ν : DensityMatrix d),
      |f μ - f ν| ≤ K * (μ.1 - ν.1).traceNorm * Real.log d + η (μ.1 - ν.1).traceNorm

theorem isAsymptoticallyContinuous_iff {f : DensityQuantity} :
    IsAsymptoticallyContinuous f ↔
      ∃ (K : ℝ) (η : ℝ → ℝ), VanishesAtZeroRight η ∧
        ∀ {d : ℕ} (μ ν : DensityMatrix d),
          |f μ - f ν| ≤ K * (μ.1 - ν.1).traceNorm * Real.log d + η (μ.1 - ν.1).traceNorm :=
  Iff.rfl

/-- **"More than asymptotic" continuity**: a quantity
`f : 𝒟(*) → ℝ₊` is more than asymptotically continuous if there exist `α < 1`, a constant `K : ℝ`,
and a dimension-independent function `η : ℝ → ℝ` vanishing as its argument tends to `0⁺` such that
for every `d : ℕ` and all `μ, ν ∈ 𝒟(d)`,
`|f(μ) - f(ν)| ≤ K ‖μ - ν‖₁ (log d)^α + η(‖μ - ν‖₁)`. -/
def IsMoreThanAsymptoticallyContinuous (f : DensityQuantity) : Prop :=
  ∃ (α : ℝ) (_ : α < 1) (K : ℝ) (η : ℝ → ℝ), VanishesAtZeroRight η ∧
    ∀ {d : ℕ} (μ ν : DensityMatrix d),
      |f μ - f ν| ≤
        K * (μ.1 - ν.1).traceNorm * (Real.log d) ^ α + η (μ.1 - ν.1).traceNorm

theorem isMoreThanAsymptoticallyContinuous_iff {f : DensityQuantity} :
    IsMoreThanAsymptoticallyContinuous f ↔
      ∃ (α : ℝ) (_ : α < 1) (K : ℝ) (η : ℝ → ℝ), VanishesAtZeroRight η ∧
        ∀ {d : ℕ} (μ ν : DensityMatrix d),
          |f μ - f ν| ≤
            K * (μ.1 - ν.1).traceNorm * (Real.log d) ^ α + η (μ.1 - ν.1).traceNorm :=
  Iff.rfl

/-- Every "more than asymptotically continuous" quantity is asymptotically continuous. -/
theorem IsMoreThanAsymptoticallyContinuous.isAsymptoticallyContinuous {f : DensityQuantity}
    (hf : IsMoreThanAsymptoticallyContinuous f) : IsAsymptoticallyContinuous f := by
  obtain ⟨α, hα, K, η, hη, hbound⟩ := hf
  let K' : ℝ := max 0 (K * (Real.log 2) ^ (α - 1))
  refine ⟨K', η, hη, fun {d} μ ν ↦ ?_⟩
  have htn : 0 ≤ (μ.1 - ν.1).traceNorm := traceNorm_nonneg _
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
    subst hd0
    exact IsEmpty.false μ.2.nonempty.some
  rcases lt_or_ge d 2 with hd1 | hd2
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    have hμν' : μ = ν := DensityMatrix.eq_of_dim_one μ ν
    subst hμν'
    simp [hη.apply_zero]
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hlogd_ge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd_cast
    have hlogd_pos : 0 < Real.log d := lt_of_lt_of_le hlog2_pos hlogd_ge
    have hrpow_le : (Real.log d) ^ (α - 1) ≤ (Real.log 2) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hlog2_pos hlogd_ge (by linarith)
    have hsplit : (Real.log d) ^ α = (Real.log d) ^ (α - 1) * Real.log d := by
      rw [← Real.rpow_add_one hlogd_pos.ne']
      ring_nf
    have hcoef : K * (Real.log d) ^ (α - 1) ≤ K' := by
      rcases le_or_gt K 0 with hK | hK
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hK
          (Real.rpow_nonneg hlogd_pos.le _)) (le_max_left _ _)
      · exact le_trans (mul_le_mul_of_nonneg_left hrpow_le hK.le) (le_max_right _ _)
    have hmul_le :
        (K * (Real.log d) ^ (α - 1)) * ((μ.1 - ν.1).traceNorm * Real.log d) ≤
          K' * ((μ.1 - ν.1).traceNorm * Real.log d) :=
      mul_le_mul_of_nonneg_right hcoef (mul_nonneg htn hlogd_pos.le)
    calc
      |f μ - f ν| ≤ K * (μ.1 - ν.1).traceNorm * (Real.log d) ^ α + η (μ.1 - ν.1).traceNorm :=
        hbound μ ν
      _ = (K * (Real.log d) ^ (α - 1)) * ((μ.1 - ν.1).traceNorm * Real.log d) +
          η (μ.1 - ν.1).traceNorm := by
        rw [hsplit]; ring
      _ ≤ K' * ((μ.1 - ν.1).traceNorm * Real.log d) + η (μ.1 - ν.1).traceNorm :=
        add_le_add_left hmul_le _
      _ = K' * (μ.1 - ν.1).traceNorm * Real.log d + η (μ.1 - ν.1).traceNorm := by ring

/-! ### 3. Non-constancy, tensor additivity, and register-permutation invariance -/

/-- **Non-constancy**: a quantity `f : 𝒟(*) → ℝ₊` is non-constant if there exist `d : ℕ` and
`ρ, σ ∈ 𝒟(d)` such that `|f(ρ) - f(σ)| > 0`. -/
def IsNonConstant (f : DensityQuantity) : Prop :=
  ∃ (d : ℕ) (ρ σ : DensityMatrix d), 0 < |f ρ - f σ|

theorem isNonConstant_iff {f : DensityQuantity} :
    IsNonConstant f ↔ ∃ (d : ℕ) (ρ σ : DensityMatrix d), 0 < |f ρ - f σ| :=
  Iff.rfl

/-- Any witnessing dimension `d` for `IsNonConstant f` automatically satisfies `2 ≤ d`. -/
theorem two_le_dim_of_eval_ne {f : DensityQuantity} {d : ℕ} {ρ σ : DensityMatrix d}
    (hne : 0 < |f ρ - f σ|) : 2 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h ↦ by
    subst h
    exact IsEmpty.false ρ.2.nonempty.some
  have hd_eq : d = 1 := by omega
  subst hd_eq
  have hEq := DensityMatrix.eq_of_dim_one ρ σ
  subst hEq
  simp at hne

/-- **Additivity over tensor products**: `f(μ ⊗ ν) = f(μ) + f(ν)` for all `μ ∈ 𝒟(d₁)` and
`ν ∈ 𝒟(d₂)`. -/
def IsTensorAdditive (f : DensityQuantity) : Prop :=
  ∀ {d₁ d₂ : ℕ} (μ : DensityMatrix d₁) (ν : DensityMatrix d₂),
    f (μ.tensor ν) = f μ + f ν

theorem isTensorAdditive_iff {f : DensityQuantity} :
    IsTensorAdditive f ↔
      ∀ {d₁ d₂ : ℕ} (μ : DensityMatrix d₁) (ν : DensityMatrix d₂),
        f (μ.tensor ν) = f μ + f ν :=
  Iff.rfl

/-- Register-permutation equivalence `(∀ i, Fin (dims (π⁻¹ i))) ≃ (∀ i, Fin (dims i))`
sending a basis tuple `x` on the permuted registers to `fun i ↦ x (π i)` (moving the content of
register `i` to register `π(i)`). -/
def registerPermEquiv {n : ℕ} (dims : Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    (∀ i : Fin n, Fin (dims (π.symm i))) ≃ (∀ i : Fin n, Fin (dims i)) :=
  (Equiv.piCongrLeft' (fun i : Fin n ↦ Fin (dims i)) π).symm

@[simp]
theorem registerPermEquiv_symm_apply {n : ℕ} (dims : Fin n → ℕ) (π : Equiv.Perm (Fin n))
    (y : ∀ i : Fin n, Fin (dims i)) (i : Fin n) :
    (registerPermEquiv dims π).symm y i = y (π.symm i) := by
  rfl

@[simp]
theorem registerPermEquiv_apply_symm {n : ℕ} (dims : Fin n → ℕ) (π : Equiv.Perm (Fin n))
    (x : ∀ i : Fin n, Fin (dims (π.symm i))) (i : Fin n) :
    registerPermEquiv dims π x (π.symm i) = x i := by
  change (registerPermEquiv dims π).symm (registerPermEquiv dims π x) i = x i
  rw [(registerPermEquiv dims π).symm_apply_apply]

/-- Unitary matrix `U_π` permuting `n` registers of dimensions `dims : Fin n → ℕ` according to
`π ∈ S_n`, mapping a density matrix on `R_1 ⊗ ⋯ ⊗ R_n` (`∀ i, Fin (dims i)`) to the corresponding
density matrix on `R_{π⁻¹(1)} ⊗ ⋯ ⊗ R_{π⁻¹(n)}` (`∀ i, Fin (dims (π⁻¹ i))`). -/
def registerPermUnitary {n : ℕ} (dims : Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    Matrix (∀ i : Fin n, Fin (dims (π.symm i))) (∀ i : Fin n, Fin (dims i)) ℂ :=
  permMatrix (registerPermEquiv dims π)

theorem registerPermUnitary_def {n : ℕ} (dims : Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    registerPermUnitary dims π = permMatrix (registerPermEquiv dims π) := by
  rfl

@[simp]
theorem registerPermUnitary_conjTranspose_mul_self {n : ℕ} (dims : Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) :
    (registerPermUnitary dims π)ᴴ * registerPermUnitary dims π = 1 :=
  permMatrix_conjTranspose_mul_self _

@[simp]
theorem registerPermUnitary_mul_conjTranspose_self {n : ℕ} (dims : Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) :
    registerPermUnitary dims π * (registerPermUnitary dims π)ᴴ = 1 :=
  permMatrix_mul_conjTranspose_self _

/-- When all `n` registers have equal dimension `d`, `registerPermUnitary (fun _ ↦ d) π` is a
square unitary matrix in `Matrix.unitaryGroup (Fin n → Fin d) ℂ`. -/
theorem registerPermUnitary_const_mem_unitaryGroup {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    registerPermUnitary (fun _ : Fin n ↦ d) π ∈ unitaryGroup (Fin n → Fin d) ℂ :=
  permMatrix_mem_unitary _

/-- Action of `registerPermUnitary` on a multi-register product matrix `piKronecker M`:
`U_π (M_1 ⊗ ⋯ ⊗ M_n) U_π† = M_{π⁻¹(1)} ⊗ ⋯ ⊗ M_{π⁻¹(n)}`. -/
theorem registerPermUnitary_conj_piKronecker {n : ℕ} (dims : Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) (M : ∀ i : Fin n, Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    registerPermUnitary dims π * piKronecker M * (registerPermUnitary dims π)ᴴ =
      piKronecker (fun i ↦ M (π.symm i)) := by
  rw [registerPermUnitary_def, permMatrix_conj]
  ext x y
  simp only [submatrix_apply, piKronecker_apply]
  refine (Equiv.prod_comp π.symm (fun j ↦ M j (registerPermEquiv dims π x j)
    (registerPermEquiv dims π y j))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- **Invariance under permutations** (`main.tex:165-174`): for any `n ∈ ℕ`, any register
dimensions `dims : Fin n → ℕ` (`R = R_1 ⊗ ⋯ ⊗ R_n`, not necessarily equal), any density operator
`μ` on `R_1 ⊗ ⋯ ⊗ R_n`, and any permutation `π ∈ S_n`, `f(U_π μ U_π†) = f(μ)` when evaluated
via the canonical tensor-product identifications `finPiEquiv`. -/
def IsPermutationInvariant (f : DensityQuantity) : Prop :=
  ∀ {n : ℕ} (dims : Fin n → ℕ) (π : Equiv.Perm (Fin n))
    (μ : Matrix (∀ i : Fin n, Fin (dims i)) (∀ i : Fin n, Fin (dims i)) ℂ)
    (hμ : μ.IsDensityMatrix),
    f (DensityMatrix.ofEquiv (finPiEquiv (fun i ↦ dims (π.symm i))).symm
        (registerPermUnitary dims π * μ * (registerPermUnitary dims π)ᴴ)
        (hμ.conj_of_conjTranspose_mul_self (registerPermUnitary_conjTranspose_mul_self dims π))) =
      f (DensityMatrix.ofEquiv (finPiEquiv dims).symm μ hμ)

theorem isPermutationInvariant_iff {f : DensityQuantity} :
    IsPermutationInvariant f ↔
      ∀ {n : ℕ} (dims : Fin n → ℕ) (π : Equiv.Perm (Fin n))
        (μ : Matrix (∀ i : Fin n, Fin (dims i)) (∀ i : Fin n, Fin (dims i)) ℂ)
        (hμ : μ.IsDensityMatrix),
        f (DensityMatrix.ofEquiv (finPiEquiv (fun i ↦ dims (π.symm i))).symm
            (registerPermUnitary dims π * μ * (registerPermUnitary dims π)ᴴ)
            (hμ.conj_of_conjTranspose_mul_self
              (registerPermUnitary_conjTranspose_mul_self dims π))) =
          f (DensityMatrix.ofEquiv (finPiEquiv dims).symm μ hμ) :=
  Iff.rfl

/-- Specializing `IsPermutationInvariant` to equal-dimension registers `R_i = ℂ^d` yields
invariance under register permutations `U_π` on `(Fin n → Fin d)`. -/
theorem IsPermutationInvariant.conj_const {f : DensityQuantity} (hperm : IsPermutationInvariant f)
    {n d : ℕ} (π : Equiv.Perm (Fin n))
    (μ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hμ : μ.IsDensityMatrix) :
    f (DensityMatrix.ofEquiv (finPiEquiv (fun _ : Fin n ↦ d)).symm
        (registerPermUnitary (fun _ : Fin n ↦ d) π * μ *
          (registerPermUnitary (fun _ : Fin n ↦ d) π)ᴴ)
        (hμ.conj_of_conjTranspose_mul_self
          (registerPermUnitary_conjTranspose_mul_self (fun _ : Fin n ↦ d) π))) =
      f (DensityMatrix.ofEquiv (finPiEquiv (fun _ : Fin n ↦ d)).symm μ hμ) :=
  hperm (fun _ : Fin n ↦ d) π μ hμ

end Papers.arxiv_1910_11354
