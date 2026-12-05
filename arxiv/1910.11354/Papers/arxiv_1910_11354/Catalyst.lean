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

public import Papers.arxiv_1910_11354.Defs
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Data.Fin.Basic

/-!
# Embezzling Catalyst Protocol and Impossibility of More-Than-Asymptotic Continuity

This module formalizes the embezzling catalyst protocol, Theorem 1, and concrete instantiations
(von Neumann entropy and trace distance to the maximally mixed state) from Andrea Coladangelo and
Debbie Leung, *Additive entanglemement measures cannot be more than asymptotically continuous*
(`arXiv:1910.11354v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_11354.finTensorFamily`, `Papers.arxiv_1910_11354.rhoThenSigma`,
  `Papers.arxiv_1910_11354.finPowState`: finite tensor-product families of `d`-dimensional
  density matrices and their `piKronecker` representation.
* `Papers.arxiv_1910_11354.catalystState`, `Papers.arxiv_1910_11354.shiftedCatalystState`:
  embezzling catalyst states `\Gamma` and `\Gamma'`.
* `Papers.arxiv_1910_11354.registerPermUnitary_conj_tensor_catalystState`,
  `Papers.arxiv_1910_11354.eval_tensor_catalystState_eq`: cyclic shift conjugation
  `U_\pi (\rho \otimes \Gamma) U_\pi^\dagger = \sigma \otimes \Gamma'` and permutation invariance
  `f(\rho \otimes \Gamma) = f(\sigma \otimes \Gamma')`.
* `Papers.arxiv_1910_11354.catalystState_sub_shiftedCatalystState`,
  `Papers.arxiv_1910_11354.traceNorm_tensor_shiftedCatalystState_sub_le`: telescoping identity
  and trace-norm accuracy bound.
* `Papers.arxiv_1910_11354.contradiction_of_asymptotic_decay`: asymptotic decay contradiction
  for `α < 1`.
* `Papers.arxiv_1910_11354.not_isMoreThanAsymptoticallyContinuous`: Theorem 1.
* `Papers.arxiv_1910_11354.vonNeumannEntropy_kronecker`,
  `Papers.arxiv_1910_11354.vonNeumannEntropyQuantity`,
  `Papers.arxiv_1910_11354.traceDistToMaxMixed`: tensor additivity of von Neumann entropy, joint
  satisfiability of Theorem 1 on von Neumann entropy, and sharpness when additivity is omitted.

## Source correspondence

* `main.tex:135, 182`: `vonNeumannEntropy_kronecker`, `vonNeumannEntropyQuantity`.
* `main.tex:191-204`: `not_isMoreThanAsymptoticallyContinuous`.
* `main.tex:226-268`:
  `catalystState`, `shiftedCatalystState`, `registerPermUnitary_conj_tensor_catalystState`,
  `catalystState_sub_shiftedCatalystState`, `traceNorm_tensor_shiftedCatalystState_sub_le`.
* `main.tex:271-294`: proof of Theorem 1 via `contradiction_of_asymptotic_decay`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1910_11354

open Filter Matrix Topology
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder

/-! ### 1. Embezzling tensor-power families -/

/-- Recursive `n`-fold tensor product `s 0 ⊗ ⋯ ⊗ s (n - 1)` of a family `s : Fin n →
DensityMatrix d`, landing in `DensityMatrix (natFoldPow d n)`. -/
def finTensorFamily {d : ℕ} :
    ∀ {n : ℕ}, (Fin n → DensityMatrix d) → DensityMatrix (natFoldPow d n)
  | 0, _ =>
    ⟨(1 : Matrix (Fin (natFoldPow d 0)) (Fin (natFoldPow d 0)) ℂ),
      isDensityMatrix_iff.mpr ⟨PosSemidef.one, by rw [Matrix.trace_one]; norm_num⟩⟩
  | _ + 1, s => (s 0).tensor (finTensorFamily fun i ↦ s i.succ)

@[simp]
theorem finTensorFamily_zero {d : ℕ} (s : Fin 0 → DensityMatrix d) :
    (finTensorFamily s).1 = 1 := by rfl

theorem finTensorFamily_succ {d n : ℕ} (s : Fin (n + 1) → DensityMatrix d) :
    finTensorFamily s = (s 0).tensor (finTensorFamily fun i ↦ s i.succ) := by rfl

@[simp]
theorem finTensorFamily_cons {d n : ℕ} (ρ : DensityMatrix d) (s : Fin n → DensityMatrix d) :
    (finTensorFamily (Fin.cons (α := fun _ ↦ DensityMatrix d) ρ s)).1 =
      (ρ.tensor (finTensorFamily s)).1 := by rfl

/-- Matrix-level identification of `finTensorFamily s` with the reindexing of `piKronecker` along
`(finPowEquiv d n).symm`. -/
theorem coe_finTensorFamily_eq_piKronecker {d : ℕ} :
    ∀ {n : ℕ} (s : Fin n → DensityMatrix d),
      (finTensorFamily s).1 =
        (piKronecker fun k ↦ (s k).1).submatrix (finPowEquiv d n).symm (finPowEquiv d n).symm
  | 0, s => by
    ext i j; fin_cases i; fin_cases j
    simp [finTensorFamily_zero, piKronecker_apply]; rfl
  | n + 1, s => by
    rw [finTensorFamily_succ, DensityMatrix.coe_tensor,
      coe_finTensorFamily_eq_piKronecker (fun i : Fin n ↦ s i.succ)]
    ext i j
    have hi := finPowEquiv_succ_symm d n i
    have hj := finPowEquiv_succ_symm d n j
    change finKronecker (s 0).1 ((piKronecker fun k ↦ (s k.succ).1).submatrix
        (finPowEquiv d n).symm (finPowEquiv d n).symm) i j =
      (piKronecker fun k ↦ (s k).1)
        ((finPowEquiv d (n + 1)).symm i) ((finPowEquiv d (n + 1)).symm j)
    rw [finKronecker_apply, submatrix_apply, piKronecker_apply, piKronecker_apply,
      hi, hj, Fin.prod_univ_succ]
    simp

/-- `n`-tuple placing `ρ` on the first `r` registers (`k.val < r`) and `σ` on the remaining
registers, representing `ρ^{\otimes r} ⊗ σ^{\otimes (n - r)}`. -/
def rhoThenSigma {d : ℕ} (ρ σ : DensityMatrix d) (n r : ℕ) : Fin n → DensityMatrix d :=
  fun k ↦ if k.val < r then ρ else σ

theorem rhoThenSigma_def {d : ℕ} (ρ σ : DensityMatrix d) (n r : ℕ) :
    rhoThenSigma ρ σ n r = fun k ↦ if k.val < r then ρ else σ := by rfl

@[simp]
theorem rhoThenSigma_apply {d : ℕ} (ρ σ : DensityMatrix d) (n r : ℕ) (k : Fin n) :
    rhoThenSigma ρ σ n r k = if k.val < r then ρ else σ := by rfl

/-- `n`-fold tensor power `ρ^{\otimes n} ∈ 𝒟(d^n)` represented in
`DensityMatrix (natFoldPow d n)`. -/
def finPowState {d : ℕ} (ρ : DensityMatrix d) (n : ℕ) : DensityMatrix (natFoldPow d n) :=
  finTensorFamily fun _ : Fin n ↦ ρ

theorem finPowState_def {d : ℕ} (ρ : DensityMatrix d) (n : ℕ) :
    finPowState ρ n = finTensorFamily fun _ : Fin n ↦ ρ := by rfl

/-- `r`-th term `ρ^{\otimes r} ⊗ σ^{\otimes (n - r)}` of the catalyst mixture. -/
def rhoPowTerm {d : ℕ} (ρ σ : DensityMatrix d) (n r : ℕ) : DensityMatrix (natFoldPow d n) :=
  finTensorFamily (rhoThenSigma ρ σ n r)

theorem rhoPowTerm_def {d : ℕ} (ρ σ : DensityMatrix d) (n r : ℕ) :
    rhoPowTerm ρ σ n r = finTensorFamily (rhoThenSigma ρ σ n r) := by rfl

theorem finTensorFamily_rhoThenSigma_self {d : ℕ} (ρ σ : DensityMatrix d) (n : ℕ) :
    finTensorFamily (rhoThenSigma ρ σ n n) = finPowState ρ n := by
  rw [finPowState_def]; congr 1; ext k : 1; simp [k.isLt]

theorem finTensorFamily_rhoThenSigma_one_succ {d m : ℕ} (ρ σ : DensityMatrix d) :
    (finTensorFamily (rhoThenSigma ρ σ (m + 1) 1)).1 = (ρ.tensor (finPowState σ m)).1 := by
  have hcons : rhoThenSigma ρ σ (m + 1) 1 =
      Fin.cons (α := fun _ ↦ DensityMatrix d) ρ (fun _ : Fin m ↦ σ) := by
    ext k : 1; induction k using Fin.cases <;> simp
  rw [hcons, finTensorFamily_cons, finPowState_def]

theorem finTensorFamily_rhoThenSigma_one {d n : ℕ} (ρ σ : DensityMatrix d) (hn : 1 ≤ n) :
    (finTensorFamily (rhoThenSigma ρ σ n 1)).1 =
      ((ρ.tensor (finPowState σ (n - 1))).1).submatrix
        (finCongr (by rw [← natFoldPow_succ, Nat.sub_add_cancel hn]))
        (finCongr (by rw [← natFoldPow_succ, Nat.sub_add_cancel hn])) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  suffices h : ∀ p : natFoldPow d (m + 1) = d * natFoldPow d (m + 1 - 1),
      ((ρ.tensor (finPowState σ (m + 1 - 1))).1).submatrix (finCongr p) (finCongr p) =
        (finTensorFamily (rhoThenSigma ρ σ (m + 1) 1)).1 from (h _).symm
  rw [Nat.add_sub_cancel]; intro p; ext i j
  rw [submatrix_apply, finTensorFamily_rhoThenSigma_one_succ]; rfl

/-- Cyclic shift of `Fin.cons ρ (rhoThenSigma ρ σ n r)` by `(finCyclicPerm (n + 1)).symm` equals
`Fin.cons σ (rhoThenSigma ρ σ n (r + 1))` whenever `1 ≤ n` and `r ≤ n - 1`. -/
theorem cons_rhoThenSigma_comp_finCyclicPerm_symm {d : ℕ} (ρ σ : DensityMatrix d)
    {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n - 1) (k : Fin (n + 1)) :
    Fin.cons (α := fun _ ↦ DensityMatrix d) ρ (rhoThenSigma ρ σ n r)
        ((finCyclicPerm (n + 1)).symm k) =
      Fin.cons (α := fun _ ↦ DensityMatrix d) σ (rhoThenSigma ρ σ n (r + 1)) k := by
  rw [finCyclicPerm_succ]
  induction k using Fin.cases with
  | zero =>
    have hlast : Fin.last n = Fin.succ ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [Fin.finRotate_symm_zero, hlast, Fin.cons_zero, Fin.cons_succ, rhoThenSigma_apply]
    simp [show ¬ n - 1 < r by omega]
  | succ j =>
    rw [Fin.finRotate_symm_succ, Fin.cons_succ, rhoThenSigma_apply]
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hjz : j.castSucc = 0 := Fin.ext hj0
      rw [hjz, Fin.cons_zero, hj0]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h).symm
    · have hjs : j.castSucc = Fin.succ ⟨j.val - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hjs, Fin.cons_succ, rhoThenSigma_apply]
      simp [show j.val - 1 < r ↔ j.val < r + 1 by omega]

/-! ### 2. Embezzling catalyst states `Γ` and `Γ'` -/

/-- Underlying matrix of the embezzling catalyst state `\Gamma`:
`\frac{1}{n - 1} \sum_{r = 1}^{n - 1} \rho^{\otimes r} \otimes \sigma^{\otimes (n - r)}`. -/
def catalystMatrix {d : ℕ} (ρ σ : DensityMatrix d) (n : ℕ) :
    Matrix (Fin (natFoldPow d n)) (Fin (natFoldPow d n)) ℂ :=
  ((n - 1 : ℝ)⁻¹ : ℝ) •
    ∑ r ∈ Finset.Ico 1 n, (finTensorFamily (rhoThenSigma ρ σ n r)).1

theorem catalystMatrix_def {d : ℕ} (ρ σ : DensityMatrix d) (n : ℕ) :
    catalystMatrix ρ σ n = ((n - 1 : ℝ)⁻¹ : ℝ) •
      ∑ r ∈ Finset.Ico 1 n, (finTensorFamily (rhoThenSigma ρ σ n r)).1 := by rfl

/-- Underlying matrix of the post-shift catalyst state `\Gamma'`:
`\frac{1}{n - 1} \sum_{r = 1}^{n - 1} \rho^{\otimes (r + 1)} \otimes \sigma^{\otimes (n-r-1)}`.
-/
def shiftedCatalystMatrix {d : ℕ} (ρ σ : DensityMatrix d) (n : ℕ) :
    Matrix (Fin (natFoldPow d n)) (Fin (natFoldPow d n)) ℂ :=
  ((n - 1 : ℝ)⁻¹ : ℝ) •
    ∑ r ∈ Finset.Ico 1 n, (finTensorFamily (rhoThenSigma ρ σ n (r + 1))).1

theorem shiftedCatalystMatrix_def {d : ℕ} (ρ σ : DensityMatrix d) (n : ℕ) :
    shiftedCatalystMatrix ρ σ n = ((n - 1 : ℝ)⁻¹ : ℝ) •
      ∑ r ∈ Finset.Ico 1 n, (finTensorFamily (rhoThenSigma ρ σ n (r + 1))).1 := by rfl

/-- Second form of `\Gamma'`: reindexing `r ↦ r + 1` shifts the
summation range from `[1, n)` to `[2, n + 1)`. -/
theorem shiftedCatalystMatrix_eq_Ico_two {d : ℕ} (ρ σ : DensityMatrix d) (n : ℕ) :
    shiftedCatalystMatrix ρ σ n = ((n - 1 : ℝ)⁻¹ : ℝ) •
      ∑ r ∈ Finset.Ico 2 (n + 1), (finTensorFamily (rhoThenSigma ρ σ n r)).1 := by
  rw [shiftedCatalystMatrix_def]
  exact congrArg _
    (Finset.sum_Ico_add' (fun r ↦ (finTensorFamily (rhoThenSigma ρ σ n r)).1) 1 n 1)

private lemma isDensityMatrix_uniform_Ico {d n : ℕ} (hn : 2 ≤ n)
    (s : ℕ → Fin n → DensityMatrix d) :
    (((n - 1 : ℝ)⁻¹ : ℝ) •
      ∑ r ∈ Finset.Ico 1 n, (finTensorFamily (s r)).1).IsDensityMatrix := by
  have hnc : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsub_ne : ((n : ℂ) - 1) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hsub_pos.ne'
  rw [isDensityMatrix_iff]
  refine ⟨(posSemidef_sum _ fun r _ ↦ (finTensorFamily _).2.posSemidef).smul
    (inv_nonneg.mpr hsub_pos.le), ?_⟩
  rw [trace_smul, trace_sum, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one,
    Finset.sum_congr rfl fun r _ ↦ (finTensorFamily _).2.trace, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
  exact inv_mul_cancel₀ hsub_ne

/-- When `2 ≤ n`, `catalystMatrix ρ σ n` is a density matrix (`\Gamma \in \mathcal{D}(d^n)`). -/
theorem isDensityMatrix_catalystMatrix {d : ℕ} (ρ σ : DensityMatrix d) {n : ℕ} (hn : 2 ≤ n) :
    (catalystMatrix ρ σ n).IsDensityMatrix := by
  rw [catalystMatrix_def]; exact isDensityMatrix_uniform_Ico hn _

/-- When `2 ≤ n`, `shiftedCatalystMatrix ρ σ n` is a density matrix
(`\Gamma' \in \mathcal{D}(d^n)`). -/
theorem isDensityMatrix_shiftedCatalystMatrix {d : ℕ} (ρ σ : DensityMatrix d)
    {n : ℕ} (hn : 2 ≤ n) : (shiftedCatalystMatrix ρ σ n).IsDensityMatrix := by
  rw [shiftedCatalystMatrix_def]; exact isDensityMatrix_uniform_Ico hn _

/-- Embezzling catalyst state `\Gamma ∈ 𝒟(d^n)` for `2 ≤ n`. -/
def catalystState {d : ℕ} (ρ σ : DensityMatrix d) (n : ℕ) (hn : 2 ≤ n) :
    DensityMatrix (natFoldPow d n) :=
  ⟨catalystMatrix ρ σ n, isDensityMatrix_catalystMatrix ρ σ hn⟩

@[simp]
theorem coe_catalystState {d : ℕ} (ρ σ : DensityMatrix d) (n : ℕ) (hn : 2 ≤ n) :
    (catalystState ρ σ n hn).1 = catalystMatrix ρ σ n := by rfl

/-- Post-shift catalyst state `\Gamma' ∈ 𝒟(d^n)` for `2 ≤ n`. -/
def shiftedCatalystState {d : ℕ} (ρ σ : DensityMatrix d) (n : ℕ) (hn : 2 ≤ n) :
    DensityMatrix (natFoldPow d n) :=
  ⟨shiftedCatalystMatrix ρ σ n, isDensityMatrix_shiftedCatalystMatrix ρ σ hn⟩

@[simp]
theorem coe_shiftedCatalystState {d : ℕ} (ρ σ : DensityMatrix d) (n : ℕ) (hn : 2 ≤ n) :
    (shiftedCatalystState ρ σ n hn).1 = shiftedCatalystMatrix ρ σ n := by rfl

private lemma submatrix_finKronecker_uniform_Ico {d n : ℕ} (μ : DensityMatrix d)
    (s : ℕ → Fin n → DensityMatrix d) :
    (finKronecker μ.1 (((n - 1 : ℝ)⁻¹ : ℝ) • ∑ r ∈ Finset.Ico 1 n,
        (finTensorFamily (s r)).1)).submatrix
      (finPowEquiv d (n + 1)) (finPowEquiv d (n + 1)) =
      ((n - 1 : ℝ)⁻¹ : ℝ) • ∑ r ∈ Finset.Ico 1 n,
        piKronecker fun k ↦ (Fin.cons (α := fun _ ↦ DensityMatrix d) μ (s r) k).1 := by
  have hsmul1 : (((n - 1 : ℝ)⁻¹ : ℝ) • ∑ r ∈ Finset.Ico 1 n, (finTensorFamily (s r)).1) =
      (((n - 1 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ r ∈ Finset.Ico 1 n, (finTensorFamily (s r)).1 := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul1, finKronecker_smul_right, finKronecker_sum_right]
  ext x y
  let ix : Fin (d * natFoldPow d n) := finPowEquiv d (n + 1) x
  let iy : Fin (d * natFoldPow d n) := finPowEquiv d (n + 1) y
  change ((((n - 1 : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ r ∈ Finset.Ico 1 n, finKronecker μ.1 (finTensorFamily (s r)).1) ix iy =
    (((n - 1 : ℝ)⁻¹ : ℝ) • ∑ r ∈ Finset.Ico 1 n,
      piKronecker fun k ↦ (Fin.cons (α := fun _ ↦ DensityMatrix d) μ (s r) k).1) x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
  have heq := coe_finTensorFamily_eq_piKronecker (Fin.cons (α := fun _ ↦ DensityMatrix d) μ (s r))
  rw [finTensorFamily_cons, DensityMatrix.coe_tensor] at heq
  have hxy := congrFun (congrFun heq ix) iy
  dsimp only [ix, iy] at hxy
  simpa only [submatrix_apply, Equiv.symm_apply_apply] using hxy

/-- Cyclic permutation conjugation identity (`main.tex:242-243`):
`U_\pi (\rho \otimes \Gamma) U_\pi^\dagger = \sigma \otimes \Gamma'` on `(Fin (n + 1) → Fin d)`.
-/
theorem registerPermUnitary_conj_tensor_catalystState {d : ℕ} (ρ σ : DensityMatrix d)
    {n : ℕ} (hn : 2 ≤ n) :
    registerPermUnitary (fun _ : Fin (n + 1) ↦ d) (finCyclicPerm (n + 1)) *
      ((ρ.tensor (catalystState ρ σ n hn)).1.submatrix
        (finPowEquiv d (n + 1)) (finPowEquiv d (n + 1))) *
      (registerPermUnitary (fun _ : Fin (n + 1) ↦ d) (finCyclicPerm (n + 1)))ᴴ =
      ((σ.tensor (shiftedCatalystState ρ σ n hn)).1.submatrix
        (finPowEquiv d (n + 1)) (finPowEquiv d (n + 1))) := by
  rw [DensityMatrix.coe_tensor, coe_catalystState, catalystMatrix_def,
    submatrix_finKronecker_uniform_Ico, DensityMatrix.coe_tensor, coe_shiftedCatalystState,
    shiftedCatalystMatrix_def, submatrix_finKronecker_uniform_Ico,
    ← algebraMap_smul ℂ ((n - 1 : ℝ)⁻¹ : ℝ), Matrix.mul_smul, Matrix.smul_mul, algebraMap_smul ℂ]
  congr 1; rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ n - 1 := by have := (Finset.mem_Ico.mp hr).2; omega
  rw [registerPermUnitary_conj_piKronecker]; congr 1; ext k : 1
  exact congrArg Subtype.val (cons_rhoThenSigma_comp_finCyclicPerm_symm ρ σ (by omega) hr_le k)

private lemma eval_ofEquiv_submatrix_finPowEquiv (f : DensityQuantity) {d n : ℕ}
    (A : DensityMatrix (d * natFoldPow d n)) :
    f (DensityMatrix.ofEquiv (finPiEquiv fun _ : Fin (n + 1) ↦ d).symm
        (A.1.submatrix (finPowEquiv d (n + 1)) (finPowEquiv d (n + 1)))
        ((isDensityMatrix_submatrix_equiv (finPowEquiv d (n + 1))).mpr A.2)) = f A := by
  have hdim : d * natFoldPow d n = ∏ _ : Fin (n + 1), d := by
    rw [← natFoldPow_succ, prod_const_eq_natFoldPow]
  have hL :
      (DensityMatrix.ofEquiv (finPiEquiv fun _ : Fin (n + 1) ↦ d).symm
          (A.1.submatrix (finPowEquiv d (n + 1)) (finPowEquiv d (n + 1)))
          ((isDensityMatrix_submatrix_equiv (finPowEquiv d (n + 1))).mpr A.2)).1 =
        (A.1.submatrix (finPowEquiv d (n + 1)) (finPowEquiv d (n + 1))).submatrix
          (finPiEquiv fun _ : Fin (n + 1) ↦ d).symm
          (finPiEquiv fun _ : Fin (n + 1) ↦ d).symm :=
    DensityMatrix.coe_ofEquiv _ _ _
  have hR : (DensityMatrix.ofEquiv (finCongr hdim.symm) A.1 A.2).1 =
      A.1.submatrix (finCongr hdim.symm) (finCongr hdim.symm) :=
    DensityMatrix.coe_ofEquiv _ _ _
  have hEq :
      DensityMatrix.ofEquiv (finPiEquiv fun _ : Fin (n + 1) ↦ d).symm
        (A.1.submatrix (finPowEquiv d (n + 1)) (finPowEquiv d (n + 1)))
        ((isDensityMatrix_submatrix_equiv (finPowEquiv d (n + 1))).mpr A.2) =
      DensityMatrix.ofEquiv (finCongr hdim.symm) A.1 A.2 := by
    apply Subtype.ext
    rw [hL, hR]
    ext i j
    change A.1 ((finPowEquiv d (n + 1)) ((finPiEquiv fun _ : Fin (n + 1) ↦ d).symm i))
        ((finPowEquiv d (n + 1)) ((finPiEquiv fun _ : Fin (n + 1) ↦ d).symm j)) =
      A.1 (finCongr hdim.symm i) (finCongr hdim.symm j)
    rw [finPowEquiv_def]; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
  rw [hEq]
  exact f.eval_congr hdim A

private lemma ofEquiv_congr_matrix {ι : Type*} [Fintype ι] {d : ℕ} (e : Fin d ≃ ι)
    {M₁ M₂ : Matrix ι ι ℂ} (hM : M₁ = M₂) (h₁ : M₁.IsDensityMatrix) (h₂ : M₂.IsDensityMatrix) :
    DensityMatrix.ofEquiv e M₁ h₁ = DensityMatrix.ofEquiv e M₂ h₂ := by subst hM; rfl

/-- Permutation invariance turns `U_\pi (\rho \otimes \Gamma) U_\pi^\dagger = \sigma \otimes`
`\Gamma'` into `f(\rho \otimes \Gamma) = f(\sigma \otimes \Gamma')` (`main.tex:279-280`). -/
theorem eval_tensor_catalystState_eq {f : DensityQuantity} (hperm : IsPermutationInvariant f)
    {d : ℕ} (ρ σ : DensityMatrix d) {n : ℕ} (hn : 2 ≤ n) :
    f (ρ.tensor (catalystState ρ σ n hn)) = f (σ.tensor (shiftedCatalystState ρ σ n hn)) := by
  let μ := (ρ.tensor (catalystState ρ σ n hn)).1.submatrix
    (finPowEquiv d (n + 1)) (finPowEquiv d (n + 1))
  have hμ : μ.IsDensityMatrix := (isDensityMatrix_submatrix_equiv (finPowEquiv d (n + 1))).mpr
    (ρ.tensor (catalystState ρ σ n hn)).2
  have hinv := hperm.conj_const (finCyclicPerm (n + 1)) μ hμ
  have hLHS := ofEquiv_congr_matrix (finPiEquiv fun _ : Fin (n + 1) ↦ d).symm
    (registerPermUnitary_conj_tensor_catalystState ρ σ hn)
    (hμ.conj_of_conjTranspose_mul_self
      (registerPermUnitary_conjTranspose_mul_self (fun _ : Fin (n + 1) ↦ d)
        (finCyclicPerm (n + 1))))
    ((isDensityMatrix_submatrix_equiv (finPowEquiv d (n + 1))).mpr
      (σ.tensor (shiftedCatalystState ρ σ n hn)).2)
  rw [hLHS, eval_ofEquiv_submatrix_finPowEquiv f (σ.tensor (shiftedCatalystState ρ σ n hn)),
    eval_ofEquiv_submatrix_finPowEquiv f (ρ.tensor (catalystState ρ σ n hn))] at hinv
  exact hinv.symm

/-- Telescoping difference (`main.tex:255-256`):
`\Gamma - \Gamma' = \frac{1}{n - 1}(\rho \otimes \sigma^{\otimes (n - 1)} - \rho^{\otimes n})`. -/
theorem catalystState_sub_shiftedCatalystState {d : ℕ} (ρ σ : DensityMatrix d)
    {n : ℕ} (hn : 2 ≤ n) :
    (catalystState ρ σ n hn).1 - (shiftedCatalystState ρ σ n hn).1 =
      ((n - 1 : ℝ)⁻¹ : ℝ) •
        ((finTensorFamily (rhoThenSigma ρ σ n 1)).1 - (finPowState ρ n).1) := by
  rw [coe_catalystState, coe_shiftedCatalystState, catalystMatrix_def,
    shiftedCatalystMatrix_eq_Ico_two, ← smul_sub]
  congr 1
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega) _, Finset.sum_Ico_succ_top (by omega) _,
    finTensorFamily_rhoThenSigma_self]
  abel

/-- Trace-norm bound `\|\Gamma - \Gamma'\|_1 \le \frac{2}{n - 1}` (`main.tex:257`). -/
theorem traceNorm_catalystState_sub_shiftedCatalystState_le {d : ℕ} (ρ σ : DensityMatrix d)
    {n : ℕ} (hn : 2 ≤ n) :
    ((catalystState ρ σ n hn).1 - (shiftedCatalystState ρ σ n hn).1).traceNorm ≤
      2 / ((n : ℝ) - 1) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsmul : ((n - 1 : ℝ)⁻¹ : ℝ) •
      ((finTensorFamily (rhoThenSigma ρ σ n 1)).1 - (finPowState ρ n).1) =
      (((n - 1 : ℝ)⁻¹ : ℝ) : ℂ) •
        ((finTensorFamily (rhoThenSigma ρ σ n 1)).1 - (finPowState ρ n).1) := by
    ext i j; simp [Complex.real_smul]
  rw [catalystState_sub_shiftedCatalystState ρ σ hn, hsmul, traceNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hsub_pos.le), div_eq_mul_inv, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (traceNorm_sub_le_two_of_isDensityMatrix
    (finTensorFamily (rhoThenSigma ρ σ n 1)).2 (finPowState ρ n).2) (inv_nonneg.mpr hsub_pos.le)

/-- Left tensoring by `\sigma` preserves the trace norm of `\Gamma' - \Gamma`. -/
theorem traceNorm_tensor_shiftedCatalystState_sub {d : ℕ} (ρ σ : DensityMatrix d)
    {n : ℕ} (hn : 2 ≤ n) :
    ((σ.tensor (shiftedCatalystState ρ σ n hn)).1 -
        (σ.tensor (catalystState ρ σ n hn)).1).traceNorm =
      ((shiftedCatalystState ρ σ n hn).1 - (catalystState ρ σ n hn).1).traceNorm := by
  rw [DensityMatrix.coe_tensor, DensityMatrix.coe_tensor, finKronecker_sub,
    traceNorm_finKronecker_of_isDensityMatrix_left σ.2]

/-- Accuracy bound `\|\sigma \otimes \Gamma' - \sigma \otimes \Gamma\|_1 \le \frac{2}{n - 1}`. -/
theorem traceNorm_tensor_shiftedCatalystState_sub_le {d : ℕ} (ρ σ : DensityMatrix d)
    {n : ℕ} (hn : 2 ≤ n) :
    ((σ.tensor (shiftedCatalystState ρ σ n hn)).1 -
        (σ.tensor (catalystState ρ σ n hn)).1).traceNorm ≤ 2 / ((n : ℝ) - 1) := by
  rw [traceNorm_tensor_shiftedCatalystState_sub, ← neg_sub (catalystState ρ σ n hn).1,
    traceNorm_neg]
  exact traceNorm_catalystState_sub_shiftedCatalystState_le ρ σ hn

/-! ### 3. Asymptotic contradiction and Theorem 1 -/

/-- Shared asymptotic contradiction (`main.tex:289-293`): no positive constant `c > 0` can satisfy
`c ≤ K δ(n) ((n + 1) D)^α + η(δ(n))` for all `n ≥ 2` when `α < 1`, `D > 0`, `η(t) → 0` as
`t → 0⁺`, and `0 ≤ δ(n) ≤ 2 / (n - 1)`. -/
theorem contradiction_of_asymptotic_decay {c D α K : ℝ} (hc : 0 < c) (hD : 0 < D) (hα : α < 1)
    {η : ℝ → ℝ} (hη : VanishesAtZeroRight η) {δ : ℕ → ℝ}
    (hδ_nonneg : ∀ n : ℕ, 2 ≤ n → 0 ≤ δ n)
    (hδ_le : ∀ n : ℕ, 2 ≤ n → δ n ≤ 2 / ((n : ℝ) - 1))
    (hbound : ∀ n : ℕ, 2 ≤ n → c ≤ K * δ n * (((n : ℝ) + 1) * D) ^ α + η (δ n)) :
    False := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsub_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) hcast
  have h2div_zero : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hsub_atTop)
  have hδ_zero : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2div_zero
      (eventually_atTop.mpr ⟨2, hδ_nonneg⟩) (eventually_atTop.mpr ⟨2, hδ_le⟩)
  have hδ_within : Tendsto δ atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hδ_zero
      (eventually_atTop.mpr ⟨2, hδ_nonneg⟩)
  have hηδ_zero : Tendsto (fun n : ℕ ↦ η (δ n)) atTop (𝓝 0) :=
    (vanishesAtZeroRight_iff.mp hη).comp hδ_within
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcast
    have hq := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv) (by norm_num)
    simp only [add_zero, sub_zero, div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    dsimp
    field_simp [hn0.ne']
  have hratio_pow :
      Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ α) atTop (𝓝 1) := by
    have h := (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp hratio
    rw [Real.one_rpow] at h
    exact h
  have hsub_rpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) ^ (α - 1)) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ ((n : ℝ) - 1) ^ (α - 1)) =
        fun n : ℕ ↦ ((n : ℝ) - 1) ^ (-(1 - α)) by ext n; ring_nf]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp hsub_atTop
  have htail_zero :
      Tendsto (fun n : ℕ ↦ (2 / ((n : ℝ) - 1)) * (((n : ℝ) + 1) * D) ^ α) atTop (𝓝 0) := by
    have hprod := (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((hratio_pow.mul (tendsto_const_nhds (x := D ^ α))).mul hsub_rpow)
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnc : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hquot_pos : (0 : ℝ) < ((n : ℝ) + 1) / ((n : ℝ) - 1) :=
      div_pos (by linarith) hsub_pos
    have hd : ((n : ℝ) + 1) * D = (((n : ℝ) + 1) / ((n : ℝ) - 1)) * D * ((n : ℝ) - 1) := by
      field_simp [hsub_pos.ne']
    rw [hd, Real.mul_rpow (mul_pos hquot_pos hD).le hsub_pos.le,
      Real.mul_rpow hquot_pos.le hD.le, Real.rpow_sub hsub_pos, Real.rpow_one, div_eq_mul_inv]
    ring
  let M : ℝ := max K 0
  have hmaj_zero :
      Tendsto (fun n : ℕ ↦ M * ((2 / ((n : ℝ) - 1)) * (((n : ℝ) + 1) * D) ^ α) + η (δ n))
        atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul htail_zero).add hηδ_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hmaj_zero).2 c hc)
  let m : ℕ := max N 2
  have hm2 : 2 ≤ m := le_max_right N 2
  have hmc : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hpow_nonneg : 0 ≤ (((m : ℝ) + 1) * D) ^ α :=
    Real.rpow_nonneg (mul_nonneg (by linarith) hD.le) α
  have hstep1 : K * δ m * (((m : ℝ) + 1) * D) ^ α ≤ M * δ m * (((m : ℝ) + 1) * D) ^ α :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K 0) (hδ_nonneg m hm2)) hpow_nonneg
  have hstep2 : M * δ m * (((m : ℝ) + 1) * D) ^ α ≤
      M * (2 / ((m : ℝ) - 1)) * (((m : ℝ) + 1) * D) ^ α :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hδ_le m hm2) (le_max_right K 0)) hpow_nonneg
  linarith [hN m (le_max_left N 2), hbound m hm2]

/-- **Theorem 1**: no non-constant quantity `f : 𝒟(*) → ℝ₊` that is both
additive over tensor products and invariant under register permutations can be "more than
asymptotically continuous". -/
theorem not_isMoreThanAsymptoticallyContinuous {f : DensityQuantity}
    (hadd : IsTensorAdditive f) (hperm : IsPermutationInvariant f)
    (hnonconst : IsNonConstant f) :
    ¬ IsMoreThanAsymptoticallyContinuous f := by
  intro hmtac
  rw [isMoreThanAsymptoticallyContinuous_iff] at hmtac
  obtain ⟨α, hα, K, η, hη, hbound⟩ := hmtac
  rw [isNonConstant_iff] at hnonconst
  obtain ⟨d, ρ, σ, hc⟩ := hnonconst
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast two_le_dim_of_eval_ne hc
  have hD : 0 < Real.log (d : ℝ) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hd_cast)
  let δ : ℕ → ℝ := fun n ↦
    if hn : 2 ≤ n then
      ((σ.tensor (shiftedCatalystState ρ σ n hn)).1 -
        (σ.tensor (catalystState ρ σ n hn)).1).traceNorm
    else 0
  refine contradiction_of_asymptotic_decay (K := K) hc hD hα hη (δ := δ) ?_ ?_ ?_
  · intro n hn; dsimp only [δ]; split_ifs; exact traceNorm_nonneg _
  · intro n hn; dsimp only [δ]; split_ifs
    exact traceNorm_tensor_shiftedCatalystState_sub_le ρ σ hn
  · intro n hn
    let Γ := catalystState ρ σ n hn
    let Γ' := shiftedCatalystState ρ σ n hn
    have hc_eq : |f ρ - f σ| = |f (σ.tensor Γ') - f (σ.tensor Γ)| := by
      rw [← eval_tensor_catalystState_eq hperm ρ σ hn,
        isTensorAdditive_iff.mp hadd ρ Γ, isTensorAdditive_iff.mp hadd σ Γ]
      ring_nf
    have hlog_eq :
        Real.log ((d * natFoldPow d n : ℕ) : ℝ) = ((n : ℝ) + 1) * Real.log (d : ℝ) := by
      rw [← natFoldPow_succ, natFoldPow_eq_pow, Nat.cast_pow, Real.log_pow,
        Nat.cast_add, Nat.cast_one]
    have hmtac_n := hbound (σ.tensor Γ') (σ.tensor Γ)
    rw [hlog_eq, ← hc_eq] at hmtac_n
    dsimp only [δ]
    split_ifs
    exact hmtac_n

/-! ### 4. Intended-domain instantiation (von Neumann entropy) and sharpness -/

private lemma isHermitian_diagonal_ofReal {ι : Type*} [DecidableEq ι] (a : ι → ℝ) :
    (diagonal fun i ↦ (a i : ℂ)).IsHermitian := by
  ext i j
  by_cases h : i = j <;> simp [h, Ne.symm]

private lemma toEuclideanLin_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i : ι) :
    toEuclideanLin A (EuclideanSpace.single i (1 : ℂ)) =
      ∑ j, A j i • EuclideanSpace.single j (1 : ℂ) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simpa [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using
    Matrix.toLin_self (EuclideanSpace.basisFun ι ℂ).toBasis
      (EuclideanSpace.basisFun ι ℂ).toBasis A i

/-- Von Neumann entropy of a real-valued diagonal matrix `diag(a)` equals `∑ i, negMulLog (a i)`.
-/
theorem vonNeumannEntropy_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (diagonal fun i ↦ (a i : ℂ)).vonNeumannEntropy = ∑ i : ι, Real.negMulLog (a i) := by
  set D : Matrix ι ι ℂ := diagonal fun i ↦ (a i : ℂ)
  have hD : D.IsHermitian := isHermitian_diagonal_ofReal a
  rw [vonNeumannEntropy_def, Matrix.trace]
  have hdiag : ∀ i : ι, (cfc Real.negMulLog D) i i = (Real.negMulLog (a i) : ℂ) := fun i ↦ by
    have hDvec : toEuclideanLin D (EuclideanSpace.single i (1 : ℂ)) =
        (a i : ℂ) • EuclideanSpace.single i (1 : ℂ) := by
      rw [toEuclideanLin_single, Finset.sum_eq_single i]
      · simp [D]
      · intro j _ hji; simp [D, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hinner := congrArg (fun v ↦ ⟪EuclideanSpace.single i (1 : ℂ), v⟫_ℂ)
      (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog hDvec)
    rw [toEuclideanLin_single, inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      simp [inner_smul_right, EuclideanSpace.inner_single_right, Ne.symm hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), inner_smul_right, inner_smul_right,
      EuclideanSpace.inner_single_right] at hinner
    simpa [EuclideanSpace.inner_single_right] using hinner
  simp only [diag_apply, hdiag, map_sum, RCLike.re_to_complex, Complex.ofReal_re]

private lemma sum_eigenvalues_eq_one_of_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ i : m, hρ.isHermitian.eigenvalues i = 1 := by
  let U : Matrix m m ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  have hU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp hρ.isHermitian.eigenvectorUnitary.2
  have hspec := hρ.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have htr : ρ.trace = (diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues)).trace := by
    conv_lhs => rw [hspec]
    simpa [U, star_eq_conjTranspose] using
      trace_conj_of_conjTranspose_mul_self hU
        (diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues))
  have htr_re := congrArg RCLike.re htr
  rw [hρ.re_trace, trace_diagonal] at htr_re
  simpa [RCLike.re_to_complex] using htr_re.symm

/-- **Tensor additivity of von Neumann entropy**: `S(ρ ⊗ σ) = S(ρ) + S(σ)` for all density
matrices `ρ : Matrix m m ℂ` and `σ : Matrix n n ℂ`. -/
theorem vonNeumannEntropy_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ ⊗ₖ σ).vonNeumannEntropy = ρ.vonNeumannEntropy + σ.vonNeumannEntropy := by
  let U : Matrix m m ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  let V : Matrix n n ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  let D₁ : Matrix m m ℂ := diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues)
  let D₂ : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues)
  have hspecρ : ρ = U * D₁ * Uᴴ := by
    simpa [U, D₁, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hρ.isHermitian.spectral_theorem
  have hspecσ : σ = V * D₂ * Vᴴ := by
    simpa [V, D₂, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hσ.isHermitian.spectral_theorem
  have hUV : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    simpa [U, V, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp
      (kronecker_mem_unitaryGroup hρ.isHermitian.eigenvectorUnitary.2
        hσ.isHermitian.eigenvectorUnitary.2)
  have hkron : ρ ⊗ₖ σ = (U ⊗ₖ V) * (D₁ ⊗ₖ D₂) * (U ⊗ₖ V)ᴴ := by
    rw [hspecρ, hspecσ, conjTranspose_kronecker, mul_kronecker_mul, mul_kronecker_mul]
  have hdiag_kron : D₁ ⊗ₖ D₂ = diagonal fun mn : m × n ↦
      ((hρ.isHermitian.eigenvalues mn.1 * hσ.isHermitian.eigenvalues mn.2 : ℝ) : ℂ) := by
    rw [show D₁ = diagonal fun i ↦ (hρ.isHermitian.eigenvalues i : ℂ) from rfl,
      show D₂ = diagonal fun j ↦ (hσ.isHermitian.eigenvalues j : ℂ) from rfl,
      diagonal_kronecker_diagonal]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [diagonal_apply, Complex.ofReal_mul]
  rw [hkron, vonNeumannEntropy_conj_of_conjTranspose_mul_self hUV, hdiag_kron,
    vonNeumannEntropy_diagonal, Fintype.sum_prod_type]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib]
  have h1 : (∑ i : m, ∑ j : n,
      hσ.isHermitian.eigenvalues j * Real.negMulLog (hρ.isHermitian.eigenvalues i)) =
      ρ.vonNeumannEntropy := by
    simp only [← Finset.sum_mul, sum_eigenvalues_eq_one_of_isDensityMatrix hσ, one_mul,
      hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
  have h2 : (∑ i : m, ∑ j : n,
      hρ.isHermitian.eigenvalues i * Real.negMulLog (hσ.isHermitian.eigenvalues j)) =
      σ.vonNeumannEntropy := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_eigenvalues_eq_one_of_isDensityMatrix hρ, one_mul,
      hσ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
  rw [h1, h2]

/-- Von Neumann entropy as a `DensityQuantity : 𝒟(*) → ℝ₊`. -/
def vonNeumannEntropyQuantity : DensityQuantity where
  eval ρ := ρ.1.vonNeumannEntropy
  eval_nonneg ρ := ρ.2.vonNeumannEntropy_nonneg

@[simp]
theorem vonNeumannEntropyQuantity_apply {d : ℕ} (ρ : DensityMatrix d) :
    vonNeumannEntropyQuantity ρ = ρ.1.vonNeumannEntropy := by
  rfl

theorem isTensorAdditive_vonNeumannEntropyQuantity :
    IsTensorAdditive vonNeumannEntropyQuantity := by
  rw [isTensorAdditive_iff]
  intro d₁ d₂ μ ν
  simp only [vonNeumannEntropyQuantity_apply, DensityMatrix.coe_tensor, finKronecker_def,
    vonNeumannEntropy_submatrix_equiv]
  exact vonNeumannEntropy_kronecker μ.2 ν.2

theorem isPermutationInvariant_vonNeumannEntropyQuantity :
    IsPermutationInvariant vonNeumannEntropyQuantity := by
  rw [isPermutationInvariant_iff]
  intro n dims π μ hμ
  simp only [vonNeumannEntropyQuantity_apply, DensityMatrix.coe_ofEquiv,
    vonNeumannEntropy_submatrix_equiv]
  exact vonNeumannEntropy_conj_of_conjTranspose_mul_self
    (registerPermUnitary_conjTranspose_mul_self dims π) μ

private def maxMixedFinTwo : DensityMatrix 2 :=
  ⟨((Fintype.card (Fin 2) : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
    isDensityMatrix_inv_card_smul_one⟩

private lemma isDensityMatrix_diagOneZero :
    (diagonal fun i : Fin 2 ↦ ((if i = 0 then (1 : ℝ) else 0 : ℝ) : ℂ)).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  exact ⟨posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp, by simp [trace_diagonal]⟩

private def pureBasisStateZero : DensityMatrix 2 :=
  ⟨diagonal fun i : Fin 2 ↦ ((if i = 0 then (1 : ℝ) else 0 : ℝ) : ℂ),
    isDensityMatrix_diagOneZero⟩

theorem isNonConstant_vonNeumannEntropyQuantity :
    IsNonConstant vonNeumannEntropyQuantity := by
  rw [isNonConstant_iff]
  refine ⟨2, maxMixedFinTwo, pureBasisStateZero, ?_⟩
  have hmix : vonNeumannEntropyQuantity maxMixedFinTwo = Real.log 2 := by
    simpa [vonNeumannEntropyQuantity_apply, maxMixedFinTwo] using
      (vonNeumannEntropy_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ))
  have hpure : vonNeumannEntropyQuantity pureBasisStateZero = 0 := by
    simp [vonNeumannEntropyQuantity_apply, pureBasisStateZero, vonNeumannEntropy_diagonal,
      Fin.sum_univ_two, Real.negMulLog_one, Real.negMulLog_zero]
  rw [hmix, hpure, sub_zero, abs_of_pos (Real.log_pos (by norm_num))]
  exact Real.log_pos (by norm_num)

/-- Concrete instantiation of Theorem 1: von Neumann entropy is tensor-additive,
permutation-invariant, and non-constant, hence cannot be "more than asymptotically continuous". -/
theorem vonNeumannEntropyQuantity_not_isMoreThanAsymptoticallyContinuous :
    ¬ IsMoreThanAsymptoticallyContinuous vonNeumannEntropyQuantity :=
  not_isMoreThanAsymptoticallyContinuous
    isTensorAdditive_vonNeumannEntropyQuantity
    isPermutationInvariant_vonNeumannEntropyQuantity
    isNonConstant_vonNeumannEntropyQuantity

/-- Trace norm distance to the maximally mixed state `ρ ↦ ‖ρ - I/d‖₁`, demonstrating sharpness
of Theorem 1 when `IsTensorAdditive` is omitted. -/
def traceDistToMaxMixed : DensityQuantity where
  eval {d} ρ := (ρ.1 - (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).traceNorm
  eval_nonneg _ := traceNorm_nonneg _

@[simp]
theorem traceDistToMaxMixed_apply {d : ℕ} (ρ : DensityMatrix d) :
    traceDistToMaxMixed ρ =
      (ρ.1 - (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).traceNorm := by rfl

private lemma submatrix_sub_inv_one {ι : Type*} [DecidableEq ι] {d : ℕ} (e : Fin d ≃ ι)
    (M : Matrix ι ι ℂ) :
    M.submatrix e e - (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) =
      (M - (d : ℝ)⁻¹ • (1 : Matrix ι ι ℂ)).submatrix e e := by
  ext i j; simp [Matrix.one_apply, Complex.real_smul]

theorem isPermutationInvariant_traceDistToMaxMixed :
    IsPermutationInvariant traceDistToMaxMixed := by
  rw [isPermutationInvariant_iff]
  intro n dims π μ _
  let d₁ : ℕ := ∏ i : Fin n, dims (π.symm i)
  let d₂ : ℕ := ∏ i : Fin n, dims i
  let U := registerPermUnitary dims π
  have hU_one : U * (1 : Matrix (∀ i, Fin (dims i)) (∀ i, Fin (dims i)) ℂ) * Uᴴ = 1 := by
    rw [Matrix.mul_one]; exact registerPermUnitary_mul_conjTranspose_self dims π
  simp only [traceDistToMaxMixed_apply, DensityMatrix.coe_ofEquiv]
  change ((U * μ * Uᴴ).submatrix (finPiEquiv fun i ↦ dims (π.symm i)).symm
        (finPiEquiv fun i ↦ dims (π.symm i)).symm -
      (d₁ : ℝ)⁻¹ • (1 : Matrix (Fin d₁) (Fin d₁) ℂ)).traceNorm =
    (μ.submatrix (finPiEquiv dims).symm (finPiEquiv dims).symm -
      (d₂ : ℝ)⁻¹ • (1 : Matrix (Fin d₂) (Fin d₂) ℂ)).traceNorm
  rw [submatrix_sub_inv_one, submatrix_sub_inv_one, traceNorm_submatrix_equiv,
    traceNorm_submatrix_equiv, Equiv.prod_comp π.symm dims]
  have hconj :
      U * μ * Uᴴ - ((∏ i : Fin n, dims i : ℕ) : ℝ)⁻¹ • 1 =
        (μ - ((∏ i : Fin n, dims i : ℕ) : ℝ)⁻¹ • (1 : Matrix (∀ i, Fin (dims i))
            (∀ i, Fin (dims i)) ℂ)).submatrix
          (registerPermEquiv dims π) (registerPermEquiv dims π) := by
    rw [← permMatrix_conj, ← registerPermUnitary_def]
    change U * μ * Uᴴ - ((∏ i : Fin n, dims i : ℕ) : ℝ)⁻¹ • 1 =
      U * (μ - ((∏ i : Fin n, dims i : ℕ) : ℝ)⁻¹ • 1) * Uᴴ
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hU_one]
  rw [hconj, traceNorm_submatrix_equiv]

theorem isNonConstant_traceDistToMaxMixed :
    IsNonConstant traceDistToMaxMixed := by
  rw [isNonConstant_iff]
  refine ⟨2, maxMixedFinTwo, pureBasisStateZero, ?_⟩
  have h1 : traceDistToMaxMixed maxMixedFinTwo = 0 := by
    simp [traceDistToMaxMixed_apply, maxMixedFinTwo]
  have h2 : traceDistToMaxMixed pureBasisStateZero = 1 := by
    have hdiag :
        pureBasisStateZero.1 - (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal fun i : Fin 2 ↦ if i = 0 then ((2 : ℂ)⁻¹) else (-(2 : ℂ)⁻¹) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pureBasisStateZero, Complex.real_smul]; norm_num
    rw [traceDistToMaxMixed_apply]; simp only [Nat.cast_ofNat]
    rw [hdiag, traceNorm_diagonal, Fin.sum_univ_two]; norm_num
  rw [h1, h2]; norm_num

theorem isMoreThanAsymptoticallyContinuous_traceDistToMaxMixed :
    IsMoreThanAsymptoticallyContinuous traceDistToMaxMixed := by
  rw [isMoreThanAsymptoticallyContinuous_iff]
  refine ⟨0, by norm_num, 0, id,
    vanishesAtZeroRight_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds), fun {d} μ ν ↦ ?_⟩
  let M₀ : Matrix (Fin d) (Fin d) ℂ := (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)
  have h1 : (μ.1 - M₀).traceNorm ≤ (μ.1 - ν.1).traceNorm + (ν.1 - M₀).traceNorm := by
    simpa [sub_add_sub_cancel] using traceNorm_add_le (μ.1 - ν.1) (ν.1 - M₀)
  have h2 : (ν.1 - M₀).traceNorm ≤ (μ.1 - ν.1).traceNorm + (μ.1 - M₀).traceNorm := by
    calc
      (ν.1 - M₀).traceNorm = (-(μ.1 - ν.1) + (μ.1 - M₀)).traceNorm := by
        congr 1; abel
      _ ≤ (-(μ.1 - ν.1)).traceNorm + (μ.1 - M₀).traceNorm := traceNorm_add_le _ _
      _ = (μ.1 - ν.1).traceNorm + (μ.1 - M₀).traceNorm := by rw [traceNorm_neg]
  simp only [traceDistToMaxMixed_apply, zero_mul, zero_add, id_eq]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end Papers.arxiv_1910_11354
