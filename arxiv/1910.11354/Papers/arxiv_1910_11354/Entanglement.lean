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

public import Papers.arxiv_1910_11354.Multipartite
public import Papers.arxiv_1910_11354.Catalyst

import TauCeti.Data.Fin.Basic

/-!
# Multipartite Entanglement Measures Cannot Be More Than Asymptotically Continuous

This module formalizes the multipartite extension (Theorem 2, the local-unitary corollary, and the
concrete bipartite entanglement entropy instantiation) from Andrea Coladangelo and Debbie Leung,
*Additive entanglemement measures cannot be more than asymptotically continuous*
(`arXiv:1910.11354v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_11354.multiTensorFamily`, `Papers.arxiv_1910_11354.multiRhoThenSigma`,
  `Papers.arxiv_1910_11354.multiPowState`: tensor-product families of `m`-party states.
* `Papers.arxiv_1910_11354.partyCyclicPermUnitary_conj_multiTensorFamily`,
  `Papers.arxiv_1910_11354.cons_multiRhoThenSigma_comp_finCyclicPerm_symm`: cyclic shifts.
* `Papers.arxiv_1910_11354.multiCatalystState`,
  `Papers.arxiv_1910_11354.multiShiftedCatalystState`,
  `Papers.arxiv_1910_11354.cyclicConj_tensor_multiCatalystState`,
  `Papers.arxiv_1910_11354.multiCatalystState_sub_shifted`,
  `Papers.arxiv_1910_11354.traceNorm_tensor_multiShiftedCatalystState_sub_le`: multipartite
  catalyst states `\Gamma`, `\Gamma'`, cyclic conjugation, telescoping, and trace-norm bound.
* `Papers.arxiv_1910_11354.entanglement_not_isMoreThanAsymptoticallyContinuous`,
  `Papers.arxiv_1910_11354.entanglement_not_isMoreThanAsymptoticallyContinuous_of_localUnitary`:
  Theorem 2 and local-unitary corollary (`main.tex:341-342`).
* `Papers.arxiv_1910_11354.bipartiteIdxEquiv`, `Papers.arxiv_1910_11354.bipartiteReducedLeft`,
  `Papers.arxiv_1910_11354.bipartiteEntanglementEntropy`,
  `Papers.arxiv_1910_11354.bipartiteEntanglementEntropy_not_isMoreThanAsymptoticallyContinuous`:
  concrete bipartite entanglement entropy instantiation (`main.tex:351-354`).

## Source correspondence

* `main.tex:296-336`: `multiTensorFamily`, `multiCatalystState`,
  `multiShiftedCatalystState`, `cyclicConj_tensor_multiCatalystState`,
  `traceNorm_tensor_multiShiftedCatalystState_sub_le`,
  `entanglement_not_isMoreThanAsymptoticallyContinuous`.
* `main.tex:341-342`: `entanglement_not_isMoreThanAsymptoticallyContinuous_of_localUnitary`.
* `main.tex:351-354`: `bipartiteReducedLeft`, `bipartiteEntanglementEntropy`,
  `isEntanglementAdditive_bipartiteEntanglementEntropy`,
  `isLocalUnitaryInvariant_bipartiteEntanglementEntropy`,
  `isEntanglementNonConstant_bipartiteEntanglementEntropy`,
  `bipartiteEntanglementEntropy_not_isMoreThanAsymptoticallyContinuous`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1910_11354

open Filter Matrix Topology
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Multipartite tensor-power families (`multiTensorFamily`) -/

/-- Recursive `n`-fold tensor product `s 0 ⊗ ⋯ ⊗ s (n - 1)` of a family `s : Fin n →
MultipartiteState R`, landing in `MultipartiteState (R.pow n)`. -/
def multiTensorFamily {m : ℕ} {R : PartyPartition m} :
    ∀ {n : ℕ}, (Fin n → MultipartiteState R) → MultipartiteState (R.pow n)
  | 0, _ =>
    ⟨(1 : Matrix (R.pow 0).Idx (R.pow 0).Idx ℂ),
      isDensityMatrix_iff.mpr ⟨PosSemidef.one, by
        rw [Matrix.trace_one, PartyPartition.card_idx, PartyPartition.pow_totalDim, pow_zero,
          Nat.cast_one]⟩⟩
  | _ + 1, s => (s 0).tensor (multiTensorFamily fun i ↦ s i.succ)

@[simp]
theorem multiTensorFamily_zero {m : ℕ} {R : PartyPartition m}
    (s : Fin 0 → MultipartiteState R) : (multiTensorFamily s).1 = 1 := by rfl

theorem multiTensorFamily_succ {m : ℕ} {R : PartyPartition m} {n : ℕ}
    (s : Fin (n + 1) → MultipartiteState R) :
    multiTensorFamily s = (s 0).tensor (multiTensorFamily fun i ↦ s i.succ) := by rfl

@[simp]
theorem multiTensorFamily_cons {m : ℕ} {R : PartyPartition m} {n : ℕ}
    (ρ : MultipartiteState R) (s : Fin n → MultipartiteState R) :
    (multiTensorFamily (Fin.cons (α := fun _ ↦ MultipartiteState R) ρ s)).1 =
      (ρ.tensor (multiTensorFamily s)).1 := by rfl

private lemma powIdxEquiv_succ_cons {m : ℕ} (R : PartyPartition m) (n : ℕ) (a : R.Idx)
    (y : Fin n → R.Idx) :
    R.powIdxEquiv (n + 1) (Fin.cons a y) = R.tensorIdxEquiv (R.pow n) (a, R.powIdxEquiv n y) := by
  funext j
  apply Fin.ext
  have hcons : (fun k : Fin (n + 1) ↦ Fin.cons (α := fun _ ↦ R.Idx) a y k j) =
      Fin.cons (α := fun _ ↦ Fin (R.dims j)) (a j) (fun k : Fin n ↦ y k j) := by
    funext k; cases k using Fin.cases <;> rfl
  simp only [PartyPartition.powIdxEquiv_apply, PartyPartition.tensorIdxEquiv_apply,
    Equiv.trans_apply, finCongr_apply, hcons, finPowEquiv_succ]
  change (finPowEquiv (R.dims j) n fun k ↦ y k j).val + natFoldPow (R.dims j) n * (a j).val =
    (finPowEquiv (R.dims j) n fun k ↦ y k j).val + (R.pow n).dims j * (a j).val
  rw [R.pow_dims n j]

private lemma powIdxEquiv_succ_symm {m : ℕ} (R : PartyPartition m) (n : ℕ)
    (x : (R.pow (n + 1)).Idx) :
    (R.powIdxEquiv (n + 1)).symm x =
      Fin.cons ((R.tensorIdxEquiv (R.pow n)).symm x).1
        ((R.powIdxEquiv n).symm ((R.tensorIdxEquiv (R.pow n)).symm x).2) := by
  apply (R.powIdxEquiv (n + 1)).injective
  rw [(R.powIdxEquiv (n + 1)).apply_symm_apply, powIdxEquiv_succ_cons,
    (R.powIdxEquiv n).apply_symm_apply, Prod.mk.eta]
  let x' : (R.tensor (R.pow n)).Idx := x
  exact ((R.tensorIdxEquiv (R.pow n)).apply_symm_apply x').symm

/-- Matrix-level identification of `multiTensorFamily s` with the reindexing of `piKronecker`
along `(R.powIdxEquiv n).symm`. -/
theorem coe_multiTensorFamily_eq_piKronecker {m : ℕ} {R : PartyPartition m} :
    ∀ {n : ℕ} (s : Fin n → MultipartiteState R),
      (multiTensorFamily s).1 =
        (piKronecker fun k ↦ (s k).1).submatrix
          (R.powIdxEquiv n).symm (R.powIdxEquiv n).symm
  | 0, s => by
    have hsub : Subsingleton (R.pow 0).Idx := Fintype.card_le_one_iff_subsingleton.mp <| by
      rw [PartyPartition.card_idx, PartyPartition.pow_totalDim, pow_zero]
    ext i j
    rw [Subsingleton.elim i j]
    simp [multiTensorFamily_zero, piKronecker_apply]
  | n + 1, s => by
    rw [multiTensorFamily_succ, MultipartiteState.coe_tensor,
      coe_multiTensorFamily_eq_piKronecker (fun i : Fin n ↦ s i.succ)]
    ext i j
    have hi := powIdxEquiv_succ_symm R n i
    have hj := powIdxEquiv_succ_symm R n j
    change (s 0).1 ((R.tensorIdxEquiv (R.pow n)).symm i).1
          ((R.tensorIdxEquiv (R.pow n)).symm j).1 *
        (piKronecker fun k ↦ (s k.succ).1)
          ((R.powIdxEquiv n).symm ((R.tensorIdxEquiv (R.pow n)).symm i).2)
          ((R.powIdxEquiv n).symm ((R.tensorIdxEquiv (R.pow n)).symm j).2) =
      (piKronecker fun k ↦ (s k).1)
        ((R.powIdxEquiv (n + 1)).symm i) ((R.powIdxEquiv (n + 1)).symm j)
    rw [piKronecker_apply, piKronecker_apply, hi, hj, Fin.prod_univ_succ]
    simp

/-- `n`-tuple placing `ρ` on the first `r` copies (`k.val < r`) and `σ` on the remaining copies,
representing `ρ^{\otimes r} ⊗ σ^{\otimes (n - r)}`. -/
def multiRhoThenSigma {m : ℕ} {R : PartyPartition m} (ρ σ : MultipartiteState R)
    (n r : ℕ) : Fin n → MultipartiteState R :=
  fun k ↦ if k.val < r then ρ else σ

theorem multiRhoThenSigma_def {m : ℕ} {R : PartyPartition m} (ρ σ : MultipartiteState R)
    (n r : ℕ) : multiRhoThenSigma ρ σ n r = fun k ↦ if k.val < r then ρ else σ := by rfl

@[simp]
theorem multiRhoThenSigma_apply {m : ℕ} {R : PartyPartition m} (ρ σ : MultipartiteState R)
    (n r : ℕ) (k : Fin n) : multiRhoThenSigma ρ σ n r k = if k.val < r then ρ else σ := by rfl

/-- `n`-fold tensor power `ρ^{\otimes n}` as a state on `R.pow n`. -/
def multiPowState {m : ℕ} {R : PartyPartition m} (ρ : MultipartiteState R) (n : ℕ) :
    MultipartiteState (R.pow n) :=
  multiTensorFamily fun _ : Fin n ↦ ρ

theorem multiPowState_def {m : ℕ} {R : PartyPartition m} (ρ : MultipartiteState R) (n : ℕ) :
    multiPowState ρ n = multiTensorFamily fun _ : Fin n ↦ ρ := by rfl

theorem multiTensorFamily_multiRhoThenSigma_self {m : ℕ} {R : PartyPartition m}
    (ρ σ : MultipartiteState R) (n : ℕ) :
    multiTensorFamily (multiRhoThenSigma ρ σ n n) = multiPowState ρ n := by
  rw [multiPowState_def]; congr 1; ext k : 1; simp [k.isLt]

private def partyPowPermEquiv {m : ℕ} (R : PartyPartition m) (n : ℕ) :
    (R.pow n).Idx ≃ (R.pow n).Idx where
  toFun x := R.powIdxEquiv n fun k ↦ (R.powIdxEquiv n).symm x (finCyclicPerm n k)
  invFun y := R.powIdxEquiv n fun k ↦ (R.powIdxEquiv n).symm y ((finCyclicPerm n).symm k)
  left_inv x := by apply (R.powIdxEquiv n).symm.injective; ext k j; simp
  right_inv y := by apply (R.powIdxEquiv n).symm.injective; ext k j; simp

private lemma partyPowPermEquiv_symm_powIdxEquiv {m : ℕ} (R : PartyPartition m) (n : ℕ)
    (x : (R.pow n).Idx) (k : Fin n) :
    (R.powIdxEquiv n).symm (partyPowPermEquiv R n x) k =
      (R.powIdxEquiv n).symm x (finCyclicPerm n k) := by
  change (R.powIdxEquiv n).symm
      (R.powIdxEquiv n fun k' ↦ (R.powIdxEquiv n).symm x (finCyclicPerm n k')) k =
    (R.powIdxEquiv n).symm x (finCyclicPerm n k)
  rw [(R.powIdxEquiv n).symm_apply_apply]

private lemma partyCyclicPermUnitary_eq_permMatrix {m : ℕ} (R : PartyPartition m) (n : ℕ) :
    partyCyclicPermUnitary R n = permMatrix (partyPowPermEquiv R n) := by
  ext x y
  rw [partyCyclicPermUnitary_def, piKronecker_apply, permMatrix_apply]
  have hcond :
      (∀ j : Fin m,
          registerPermEquiv (fun _ : Fin n ↦ R.dims j) (finCyclicPerm n)
              ((finPowEquiv (R.dims j) n).symm (finCongr (R.pow_dims n j) (x j))) =
            (finPowEquiv (R.dims j) n).symm (finCongr (R.pow_dims n j) (y j))) ↔
        partyPowPermEquiv R n x = y := by
    have hentry (j : Fin m) :
        registerPermEquiv (fun _ : Fin n ↦ R.dims j) (finCyclicPerm n)
            ((finPowEquiv (R.dims j) n).symm (finCongr (R.pow_dims n j) (x j))) =
          (finPowEquiv (R.dims j) n).symm (finCongr (R.pow_dims n j) (y j)) ↔
        ∀ k : Fin n,
          (R.powIdxEquiv n).symm x (finCyclicPerm n k) j = (R.powIdxEquiv n).symm y k j := by
      rw [← Equiv.eq_symm_apply, funext_iff]
      have hlhs (k : Fin n) :
          (finPowEquiv (R.dims j) n).symm (finCongr (R.pow_dims n j) (x j)) k =
            (R.powIdxEquiv n).symm x k j := by rw [PartyPartition.powIdxEquiv_symm_apply]; rfl
      have hrhs (k : Fin n) :
          (registerPermEquiv (fun _ : Fin n ↦ R.dims j) (finCyclicPerm n)).symm
              ((finPowEquiv (R.dims j) n).symm (finCongr (R.pow_dims n j) (y j))) k =
            (R.powIdxEquiv n).symm y ((finCyclicPerm n).symm k) j := by
        rw [registerPermEquiv_symm_apply, PartyPartition.powIdxEquiv_symm_apply]; rfl
      simp_rw [hlhs, hrhs]
      exact ⟨fun h k ↦ by simpa using h (finCyclicPerm n k),
        fun h k ↦ by simpa using h ((finCyclicPerm n).symm k)⟩
    simp_rw [hentry]
    constructor
    · intro h; apply (R.powIdxEquiv n).symm.injective; funext k
      rw [partyPowPermEquiv_symm_powIdxEquiv]; funext j; exact h j k
    · intro h j k
      have h' := congrFun (congrArg (R.powIdxEquiv n).symm h) k
      rw [partyPowPermEquiv_symm_powIdxEquiv] at h'; exact congrFun h' j
  by_cases h : partyPowPermEquiv R n x = y
  · have hall := hcond.mpr h
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [partyLocalCyclicUnitary_def, submatrix_apply, singlePartyCyclicUnitary_def,
      submatrix_apply, registerPermUnitary_def, permMatrix_apply]
    exact ite_eq_left_iff.mpr fun hne ↦ absurd (hall j) hne
  · have hnot := mt hcond.mp h
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [partyLocalCyclicUnitary_def, submatrix_apply, singlePartyCyclicUnitary_def,
      submatrix_apply, registerPermUnitary_def, permMatrix_apply]
    exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hj₀

/-- Action of `partyCyclicPermUnitary R n` on `multiTensorFamily s`:
`U_π (s_0 ⊗ ⋯ ⊗ s_{n-1}) U_π† = s_{π⁻¹(0)} ⊗ ⋯ ⊗ s_{π⁻¹(n-1)}`. -/
theorem partyCyclicPermUnitary_conj_multiTensorFamily {m : ℕ} {R : PartyPartition m}
    {n : ℕ} (s : Fin n → MultipartiteState R) :
    partyCyclicPermUnitary R n * (multiTensorFamily s).1 * (partyCyclicPermUnitary R n)ᴴ =
      (multiTensorFamily fun k ↦ s ((finCyclicPerm n).symm k)).1 := by
  rw [partyCyclicPermUnitary_eq_permMatrix, coe_multiTensorFamily_eq_piKronecker,
    coe_multiTensorFamily_eq_piKronecker, permMatrix_conj]
  ext x y
  simp only [submatrix_apply, piKronecker_apply, partyPowPermEquiv_symm_powIdxEquiv]
  refine (Equiv.prod_comp (finCyclicPerm n).symm (fun k ↦ (s k).1
    ((R.powIdxEquiv n).symm x (finCyclicPerm n k))
    ((R.powIdxEquiv n).symm y (finCyclicPerm n k)))).symm.trans ?_
  exact Finset.prod_congr rfl fun k _ ↦ by simp

/-- Cyclic shift of `Fin.cons ρ (multiRhoThenSigma ρ σ n r)` by `(finCyclicPerm (n + 1)).symm`
equals `Fin.cons σ (multiRhoThenSigma ρ σ n (r + 1))` whenever `1 ≤ n` and `r ≤ n - 1`. -/
theorem cons_multiRhoThenSigma_comp_finCyclicPerm_symm {m : ℕ} {R : PartyPartition m}
    (ρ σ : MultipartiteState R) {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n - 1) (k : Fin (n + 1)) :
    Fin.cons (α := fun _ ↦ MultipartiteState R) ρ (multiRhoThenSigma ρ σ n r)
        ((finCyclicPerm (n + 1)).symm k) =
      Fin.cons (α := fun _ ↦ MultipartiteState R) σ (multiRhoThenSigma ρ σ n (r + 1)) k := by
  rw [finCyclicPerm_succ]
  induction k using Fin.cases with
  | zero =>
    have hlast : Fin.last n = Fin.succ ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [Fin.finRotate_symm_zero, hlast, Fin.cons_zero, Fin.cons_succ, multiRhoThenSigma_apply]
    simp [show ¬ n - 1 < r by omega]
  | succ j =>
    rw [Fin.finRotate_symm_succ, Fin.cons_succ, multiRhoThenSigma_apply]
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hjz : j.castSucc = 0 := Fin.ext hj0
      rw [hjz, Fin.cons_zero, hj0]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h).symm
    · have hjs : j.castSucc = Fin.succ ⟨j.val - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hjs, Fin.cons_succ, multiRhoThenSigma_apply]
      simp [show j.val - 1 < r ↔ j.val < r + 1 by omega]

/-! ### 2. Multipartite catalyst states, trace bounds, and Theorem 2 -/

/-- Underlying matrix of the multipartite catalyst state `\Gamma`:
`\frac{1}{n - 1} \sum_{r = 1}^{n - 1} \rho^{\otimes r} \otimes \sigma^{\otimes (n - r)}`. -/
def multiCatalystMatrix {m : ℕ} {R : PartyPartition m} (ρ σ : MultipartiteState R) (n : ℕ) :
    Matrix (R.pow n).Idx (R.pow n).Idx ℂ :=
  ((n - 1 : ℝ)⁻¹ : ℝ) •
    ∑ r ∈ Finset.Ico 1 n, (multiTensorFamily (multiRhoThenSigma ρ σ n r)).1

theorem multiCatalystMatrix_def {m : ℕ} {R : PartyPartition m} (ρ σ : MultipartiteState R)
    (n : ℕ) :
    multiCatalystMatrix ρ σ n = ((n - 1 : ℝ)⁻¹ : ℝ) •
      ∑ r ∈ Finset.Ico 1 n, (multiTensorFamily (multiRhoThenSigma ρ σ n r)).1 := by rfl

/-- Underlying matrix of the post-shift multipartite catalyst state `\Gamma'`:
`\frac{1}{n - 1} \sum_{r = 1}^{n - 1} \rho^{\otimes (r + 1)} \otimes \sigma^{\otimes (n-r-1)}`.
-/
def multiShiftedCatalystMatrix {m : ℕ} {R : PartyPartition m} (ρ σ : MultipartiteState R)
    (n : ℕ) : Matrix (R.pow n).Idx (R.pow n).Idx ℂ :=
  ((n - 1 : ℝ)⁻¹ : ℝ) •
    ∑ r ∈ Finset.Ico 1 n, (multiTensorFamily (multiRhoThenSigma ρ σ n (r + 1))).1

theorem multiShiftedCatalystMatrix_def {m : ℕ} {R : PartyPartition m}
    (ρ σ : MultipartiteState R) (n : ℕ) :
    multiShiftedCatalystMatrix ρ σ n = ((n - 1 : ℝ)⁻¹ : ℝ) •
      ∑ r ∈ Finset.Ico 1 n, (multiTensorFamily (multiRhoThenSigma ρ σ n (r + 1))).1 := by rfl

/-- Reindexing `r ↦ r + 1` rewrites `multiShiftedCatalystMatrix` as a sum over `Ico 2 (n + 1)`. -/
theorem multiShiftedCatalystMatrix_eq_Ico_two {m : ℕ} {R : PartyPartition m}
    (ρ σ : MultipartiteState R) (n : ℕ) :
    multiShiftedCatalystMatrix ρ σ n = ((n - 1 : ℝ)⁻¹ : ℝ) •
      ∑ r ∈ Finset.Ico 2 (n + 1), (multiTensorFamily (multiRhoThenSigma ρ σ n r)).1 := by
  rw [multiShiftedCatalystMatrix_def]
  exact congrArg _
    (Finset.sum_Ico_add' (fun r ↦ (multiTensorFamily (multiRhoThenSigma ρ σ n r)).1) 1 n 1)

private lemma isDensityMatrix_multiUniform_Ico {m : ℕ} {R : PartyPartition m} {n : ℕ}
    (hn : 2 ≤ n) (s : ℕ → Fin n → MultipartiteState R) :
    (((n - 1 : ℝ)⁻¹ : ℝ) •
      ∑ r ∈ Finset.Ico 1 n, (multiTensorFamily (s r)).1).IsDensityMatrix := by
  have hnc : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsub_ne : ((n : ℂ) - 1) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hsub_pos.ne'
  rw [isDensityMatrix_iff]
  refine ⟨(posSemidef_sum _ fun r _ ↦ (multiTensorFamily _).2.posSemidef).smul
    (inv_nonneg.mpr hsub_pos.le), ?_⟩
  rw [trace_smul, trace_sum, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one,
    Finset.sum_congr rfl fun r _ ↦ (multiTensorFamily _).2.trace, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
  exact inv_mul_cancel₀ hsub_ne

/-- When `2 ≤ n`, `multiCatalystMatrix ρ σ n` is a density matrix on `R.pow n`. -/
theorem isDensityMatrix_multiCatalystMatrix {m : ℕ} {R : PartyPartition m}
    (ρ σ : MultipartiteState R) {n : ℕ} (hn : 2 ≤ n) :
    (multiCatalystMatrix ρ σ n).IsDensityMatrix := by
  rw [multiCatalystMatrix_def]; exact isDensityMatrix_multiUniform_Ico hn _

/-- When `2 ≤ n`, `multiShiftedCatalystMatrix ρ σ n` is a density matrix on `R.pow n`. -/
theorem isDensityMatrix_multiShiftedCatalystMatrix {m : ℕ} {R : PartyPartition m}
    (ρ σ : MultipartiteState R) {n : ℕ} (hn : 2 ≤ n) :
    (multiShiftedCatalystMatrix ρ σ n).IsDensityMatrix := by
  rw [multiShiftedCatalystMatrix_def]; exact isDensityMatrix_multiUniform_Ico hn _

/-- Multipartite embezzling catalyst state `\Gamma` on `R.pow n` for `2 ≤ n`. -/
def multiCatalystState {m : ℕ} {R : PartyPartition m} (ρ σ : MultipartiteState R)
    (n : ℕ) (hn : 2 ≤ n) : MultipartiteState (R.pow n) :=
  ⟨multiCatalystMatrix ρ σ n, isDensityMatrix_multiCatalystMatrix ρ σ hn⟩

@[simp]
theorem coe_multiCatalystState {m : ℕ} {R : PartyPartition m} (ρ σ : MultipartiteState R)
    (n : ℕ) (hn : 2 ≤ n) : (multiCatalystState ρ σ n hn).1 = multiCatalystMatrix ρ σ n := by rfl

/-- Post-shift multipartite catalyst state `\Gamma'` on `R.pow n` for `2 ≤ n`. -/
def multiShiftedCatalystState {m : ℕ} {R : PartyPartition m} (ρ σ : MultipartiteState R)
    (n : ℕ) (hn : 2 ≤ n) : MultipartiteState (R.pow n) :=
  ⟨multiShiftedCatalystMatrix ρ σ n, isDensityMatrix_multiShiftedCatalystMatrix ρ σ hn⟩

@[simp]
theorem coe_multiShiftedCatalystState {m : ℕ} {R : PartyPartition m} (ρ σ : MultipartiteState R)
    (n : ℕ) (hn : 2 ≤ n) :
    (multiShiftedCatalystState ρ σ n hn).1 = multiShiftedCatalystMatrix ρ σ n := by rfl

private lemma coe_tensor_uniform_Ico {m : ℕ} {R : PartyPartition m} {n : ℕ}
    (μ : MultipartiteState R) (s : ℕ → Fin n → MultipartiteState R)
    (Γ : MultipartiteState (R.pow n))
    (hΓ : Γ.1 = ((n - 1 : ℝ)⁻¹ : ℝ) • ∑ r ∈ Finset.Ico 1 n, (multiTensorFamily (s r)).1) :
    (μ.tensor Γ).1 = ((n - 1 : ℝ)⁻¹ : ℝ) • ∑ r ∈ Finset.Ico 1 n,
      (multiTensorFamily (Fin.cons (α := fun _ ↦ MultipartiteState R) μ (s r))).1 := by
  rw [MultipartiteState.coe_tensor, hΓ]
  change _ = ((n - 1 : ℝ)⁻¹ : ℝ) • ∑ r ∈ Finset.Ico 1 n,
    (μ.tensor (multiTensorFamily (s r))).1
  ext x y
  let p := (R.tensorIdxEquiv (R.pow n)).symm x
  let q := (R.tensorIdxEquiv (R.pow n)).symm y
  change μ.1 p.1 q.1 *
      ((((n - 1 : ℝ)⁻¹ : ℝ) • ∑ r ∈ Finset.Ico 1 n, (multiTensorFamily (s r)).1) p.2 q.2) =
    (((n - 1 : ℝ)⁻¹ : ℝ) • ∑ r ∈ Finset.Ico 1 n,
      (μ.tensor (multiTensorFamily (s r))).1) x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [MultipartiteState.coe_tensor, submatrix_apply, kronecker_apply]
  dsimp only [p, q]
  exact mul_left_comm _ _ _

/-- Multipartite cyclic permutation conjugation identity:
`U_\pi (\rho \otimes \Gamma) U_\pi^\dagger = \sigma \otimes \Gamma'`. -/
theorem cyclicConj_tensor_multiCatalystState {m : ℕ} {R : PartyPartition m}
    (ρ σ : MultipartiteState R) {n : ℕ} (hn : 2 ≤ n) :
    MultipartiteState.cyclicConj (R := R) (n := n + 1)
        (ρ.tensor (multiCatalystState ρ σ n hn)) =
      σ.tensor (multiShiftedCatalystState ρ σ n hn) := by
  apply Subtype.ext
  let X : MultipartiteState (R.pow (n + 1)) := ρ.tensor (multiCatalystState ρ σ n hn)
  change X.cyclicConj.1 = (σ.tensor (multiShiftedCatalystState ρ σ n hn)).1
  rw [MultipartiteState.coe_cyclicConj]
  dsimp only [X]
  rw [coe_tensor_uniform_Ico ρ (fun r ↦ multiRhoThenSigma ρ σ n r)
      (multiCatalystState ρ σ n hn) (by rw [coe_multiCatalystState, multiCatalystMatrix_def]),
    coe_tensor_uniform_Ico σ (fun r ↦ multiRhoThenSigma ρ σ n (r + 1))
      (multiShiftedCatalystState ρ σ n hn)
      (by rw [coe_multiShiftedCatalystState, multiShiftedCatalystMatrix_def]),
    ← algebraMap_smul ℂ ((n - 1 : ℝ)⁻¹ : ℝ), Matrix.mul_smul, Matrix.smul_mul,
    algebraMap_smul ℂ]
  congr 1; rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ n - 1 := by have := (Finset.mem_Ico.mp hr).2; omega
  rw [partyCyclicPermUnitary_conj_multiTensorFamily]
  refine congrArg (fun s : Fin (n + 1) → MultipartiteState R ↦ (multiTensorFamily s).1)
    (funext fun k ↦ ?_)
  exact cons_multiRhoThenSigma_comp_finCyclicPerm_symm ρ σ (by omega) hr_le k

/-- Telescoping difference of the multipartite catalyst states:
`\Gamma - \Gamma' = \frac{1}{n - 1}(\rho \otimes \sigma^{\otimes (n - 1)} - \rho^{\otimes n})`. -/
theorem multiCatalystState_sub_shifted {m : ℕ} {R : PartyPartition m}
    (ρ σ : MultipartiteState R) {n : ℕ} (hn : 2 ≤ n) :
    (multiCatalystState ρ σ n hn).1 - (multiShiftedCatalystState ρ σ n hn).1 =
      ((n - 1 : ℝ)⁻¹ : ℝ) •
        ((multiTensorFamily (multiRhoThenSigma ρ σ n 1)).1 - (multiPowState ρ n).1) := by
  rw [coe_multiCatalystState, coe_multiShiftedCatalystState, multiCatalystMatrix_def,
    multiShiftedCatalystMatrix_eq_Ico_two, ← smul_sub]
  congr 1
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega) _, Finset.sum_Ico_succ_top (by omega) _,
    multiTensorFamily_multiRhoThenSigma_self]
  abel

/-- Trace-norm bound `‖\Gamma - \Gamma'‖_1 \le \frac{2}{n - 1}` for the multipartite catalyst. -/
theorem traceNorm_multiCatalystState_sub_shifted_le {m : ℕ} {R : PartyPartition m}
    (ρ σ : MultipartiteState R) {n : ℕ} (hn : 2 ≤ n) :
    ((multiCatalystState ρ σ n hn).1 - (multiShiftedCatalystState ρ σ n hn).1).traceNorm ≤
      2 / ((n : ℝ) - 1) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsmul : ((n - 1 : ℝ)⁻¹ : ℝ) •
      ((multiTensorFamily (multiRhoThenSigma ρ σ n 1)).1 - (multiPowState ρ n).1) =
      (((n - 1 : ℝ)⁻¹ : ℝ) : ℂ) •
        ((multiTensorFamily (multiRhoThenSigma ρ σ n 1)).1 - (multiPowState ρ n).1) := by
    ext i j
    simp [Complex.real_smul]
  rw [multiCatalystState_sub_shifted ρ σ hn, hsmul, traceNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hsub_pos.le), div_eq_mul_inv, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (traceNorm_sub_le_two_of_isDensityMatrix
    (multiTensorFamily (multiRhoThenSigma ρ σ n 1)).2 (multiPowState ρ n).2)
    (inv_nonneg.mpr hsub_pos.le)

/-- Left tensoring by `\sigma` preserves the Schatten `1`-norm of `\Gamma' - \Gamma`. -/
theorem traceNorm_tensor_multiShiftedCatalystState_sub {m : ℕ} {R : PartyPartition m}
    (ρ σ : MultipartiteState R) {n : ℕ} (hn : 2 ≤ n) :
    ((σ.tensor (multiShiftedCatalystState ρ σ n hn)).1 -
        (σ.tensor (multiCatalystState ρ σ n hn)).1).traceNorm =
      ((multiShiftedCatalystState ρ σ n hn).1 - (multiCatalystState ρ σ n hn).1).traceNorm := by
  have hsub :
      (σ.tensor (multiShiftedCatalystState ρ σ n hn)).1 -
          (σ.tensor (multiCatalystState ρ σ n hn)).1 =
        (σ.1 ⊗ₖ ((multiShiftedCatalystState ρ σ n hn).1 -
            (multiCatalystState ρ σ n hn).1)).submatrix
          (R.tensorIdxEquiv (R.pow n)).symm (R.tensorIdxEquiv (R.pow n)).symm := by
    rw [MultipartiteState.coe_tensor, MultipartiteState.coe_tensor]
    ext i j
    simp [mul_sub]
  rw [hsub, traceNorm_submatrix_equiv, traceNorm_kronecker_of_isDensityMatrix_left σ.2]

/-- Accuracy bound `‖\sigma \otimes \Gamma' - \sigma \otimes \Gamma‖_1 \le \frac{2}{n - 1}`. -/
theorem traceNorm_tensor_multiShiftedCatalystState_sub_le {m : ℕ} {R : PartyPartition m}
    (ρ σ : MultipartiteState R) {n : ℕ} (hn : 2 ≤ n) :
    ((σ.tensor (multiShiftedCatalystState ρ σ n hn)).1 -
        (σ.tensor (multiCatalystState ρ σ n hn)).1).traceNorm ≤ 2 / ((n : ℝ) - 1) := by
  rw [traceNorm_tensor_multiShiftedCatalystState_sub,
    ← neg_sub (multiCatalystState ρ σ n hn).1, traceNorm_neg]
  exact traceNorm_multiCatalystState_sub_shifted_le ρ σ hn

/-- **Theorem 2**: no non-constant `m`-party entanglement measure that is
additive over tensor products and invariant under partywise cyclic permutations can be "more than
asymptotically continuous". -/
theorem entanglement_not_isMoreThanAsymptoticallyContinuous {m : ℕ}
    {f : EntanglementMeasure m} (hadd : IsEntanglementAdditive f)
    (hperm : IsCyclicPermInvariant f) (hnonconst : IsEntanglementNonConstant f) :
    ¬ IsEntanglementMoreThanAsymptoticallyContinuous f := by
  intro hmtac
  rw [isEntanglementMoreThanAsymptoticallyContinuous_iff] at hmtac
  obtain ⟨α, hα, K, η, hη, hbound⟩ := hmtac
  rw [isEntanglementNonConstant_iff] at hnonconst
  obtain ⟨R, ρ, σ, hc⟩ := hnonconst
  have hd_cast : (2 : ℝ) ≤ R.totalDim := by exact_mod_cast two_le_totalDim_of_eval_ne hc
  have hD : 0 < Real.log (R.totalDim : ℝ) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hd_cast)
  let δ : ℕ → ℝ := fun n ↦
    if hn : 2 ≤ n then
      ((σ.tensor (multiShiftedCatalystState ρ σ n hn)).1 -
        (σ.tensor (multiCatalystState ρ σ n hn)).1).traceNorm
    else 0
  refine contradiction_of_asymptotic_decay (K := K) hc hD hα hη (δ := δ) ?_ ?_ ?_
  · intro n hn; dsimp only [δ]; split_ifs; exact traceNorm_nonneg _
  · intro n hn; dsimp only [δ]; split_ifs
    exact traceNorm_tensor_multiShiftedCatalystState_sub_le ρ σ hn
  · intro n hn
    let Γ := multiCatalystState ρ σ n hn
    let Γ' := multiShiftedCatalystState ρ σ n hn
    have hperm_eq : f (ρ.tensor Γ) = f (σ.tensor Γ') := by
      let X : MultipartiteState (R.pow (n + 1)) := ρ.tensor Γ
      have hp := isCyclicPermInvariant_iff.mp hperm (R := R) (n := n + 1) X
      change f (MultipartiteState.cyclicConj (R := R) (n := n + 1) (ρ.tensor Γ)) =
        f (ρ.tensor Γ) at hp
      rw [cyclicConj_tensor_multiCatalystState ρ σ hn] at hp; exact hp.symm
    have hc_eq : |f ρ - f σ| = |f (σ.tensor Γ') - f (σ.tensor Γ)| := by
      rw [← hperm_eq, isEntanglementAdditive_iff.mp hadd ρ Γ,
        isEntanglementAdditive_iff.mp hadd σ Γ]; ring_nf
    have hlog_eq : Real.log (((R.tensor (R.pow n)).totalDim : ℕ) : ℝ) =
        ((n : ℝ) + 1) * Real.log (R.totalDim : ℝ) := by
      rw [PartyPartition.tensor_totalDim, PartyPartition.pow_totalDim, ← pow_succ',
        Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
    have hmtac_n := hbound (σ.tensor Γ') (σ.tensor Γ)
    rw [hlog_eq, ← hc_eq] at hmtac_n
    dsimp only [δ]; split_ifs; exact hmtac_n

/-- **Local-unitary corollary of Theorem 2** (`main.tex:341-342`): no non-constant `m`-party
entanglement measure that is additive over tensor products and invariant under local unitaries can
be "more than asymptotically continuous". -/
theorem entanglement_not_isMoreThanAsymptoticallyContinuous_of_localUnitary {m : ℕ}
    {f : EntanglementMeasure m} (hadd : IsEntanglementAdditive f)
    (hlu : IsLocalUnitaryInvariant f) (hnonconst : IsEntanglementNonConstant f) :
    ¬ IsEntanglementMoreThanAsymptoticallyContinuous f :=
  entanglement_not_isMoreThanAsymptoticallyContinuous hadd hlu.isCyclicPermInvariant hnonconst

/-! ### 3. Concrete bipartite entanglement entropy instantiation -/

/-- Canonical equivalence `(Fin (R.dims 0) × Fin (R.dims 1)) ≃ R.Idx` for a bipartite partition
`R : PartyPartition 2`. -/
def bipartiteIdxEquiv (R : PartyPartition 2) : (Fin (R.dims 0) × Fin (R.dims 1)) ≃ R.Idx where
  toFun p j := match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  invFun x := (x 0, x 1)
  left_inv _ := rfl
  right_inv x := by funext j; fin_cases j <;> rfl

@[simp]
theorem bipartiteIdxEquiv_apply_zero (R : PartyPartition 2)
    (p : Fin (R.dims 0) × Fin (R.dims 1)) : bipartiteIdxEquiv R p 0 = p.1 := by rfl

@[simp]
theorem bipartiteIdxEquiv_apply_one (R : PartyPartition 2)
    (p : Fin (R.dims 0) × Fin (R.dims 1)) : bipartiteIdxEquiv R p 1 = p.2 := by rfl

@[simp]
theorem bipartiteIdxEquiv_symm_apply (R : PartyPartition 2) (x : R.Idx) :
    (bipartiteIdxEquiv R).symm x = (x 0, x 1) := by rfl

/-- Left reduced density matrix `ρ_A = Tr_B(ρ)` of a bipartite state `ρ : MultipartiteState R`. -/
def bipartiteReducedLeft {R : PartyPartition 2} (ρ : MultipartiteState R) :
    Matrix (Fin (R.dims 0)) (Fin (R.dims 0)) ℂ :=
  (ρ.1.submatrix (bipartiteIdxEquiv R) (bipartiteIdxEquiv R)).partialTraceRight

theorem bipartiteReducedLeft_def {R : PartyPartition 2} (ρ : MultipartiteState R) :
    bipartiteReducedLeft ρ =
      (ρ.1.submatrix (bipartiteIdxEquiv R) (bipartiteIdxEquiv R)).partialTraceRight := by rfl

@[simp]
theorem bipartiteReducedLeft_apply {R : PartyPartition 2} (ρ : MultipartiteState R)
    (i j : Fin (R.dims 0)) :
    bipartiteReducedLeft ρ i j =
      ∑ k : Fin (R.dims 1), ρ.1 (bipartiteIdxEquiv R (i, k)) (bipartiteIdxEquiv R (j, k)) := by
  simp [bipartiteReducedLeft_def]

/-- The left reduced state `bipartiteReducedLeft ρ` of a bipartite state is a density matrix. -/
theorem isDensityMatrix_bipartiteReducedLeft {R : PartyPartition 2} (ρ : MultipartiteState R) :
    (bipartiteReducedLeft ρ).IsDensityMatrix := by
  have hsub : (ρ.1.submatrix (bipartiteIdxEquiv R) (bipartiteIdxEquiv R)).IsDensityMatrix :=
    (isDensityMatrix_submatrix_equiv (bipartiteIdxEquiv R)).mpr ρ.2
  rw [bipartiteReducedLeft_def, isDensityMatrix_iff]
  exact ⟨hsub.posSemidef.partialTraceRight, by rw [trace_partialTraceRight, hsub.trace]⟩

/-- Bipartite entanglement entropy `S(ρ_A) = S(Tr_B(ρ))` as an `EntanglementMeasure 2`
(`main.tex:351-354`). -/
def bipartiteEntanglementEntropy : EntanglementMeasure 2 where
  eval ρ := (bipartiteReducedLeft ρ).vonNeumannEntropy
  eval_nonneg ρ := (isDensityMatrix_bipartiteReducedLeft ρ).vonNeumannEntropy_nonneg

@[simp]
theorem bipartiteEntanglementEntropy_apply {R : PartyPartition 2} (ρ : MultipartiteState R) :
    bipartiteEntanglementEntropy ρ = (bipartiteReducedLeft ρ).vonNeumannEntropy := by rfl

private lemma tensorIdxEquiv_symm_bipartiteIdxEquiv {R T : PartyPartition 2}
    (i : Fin ((R.tensor T).dims 0)) (k : Fin ((R.tensor T).dims 1)) :
    (R.tensorIdxEquiv T).symm (bipartiteIdxEquiv (R.tensor T) (i, k)) =
      (bipartiteIdxEquiv R ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm k).1),
        bipartiteIdxEquiv T ((finProdFinEquiv.symm i).2, (finProdFinEquiv.symm k).2)) := by
  rw [PartyPartition.tensorIdxEquiv_symm_apply]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j <;> rfl

private lemma bipartiteReducedLeft_tensor {R T : PartyPartition 2}
    (ρ : MultipartiteState R) (σ : MultipartiteState T) :
    bipartiteReducedLeft (ρ.tensor σ) =
      finKronecker (bipartiteReducedLeft ρ) (bipartiteReducedLeft σ) := by
  ext i j
  let i' : Fin (R.dims 0 * T.dims 0) := i
  let j' : Fin (R.dims 0 * T.dims 0) := j
  change bipartiteReducedLeft (ρ.tensor σ) i j =
    finKronecker (bipartiteReducedLeft ρ) (bipartiteReducedLeft σ) i' j'
  rw [bipartiteReducedLeft_apply, finKronecker_apply, bipartiteReducedLeft_apply,
    bipartiteReducedLeft_apply]
  simp only [MultipartiteState.coe_tensor, submatrix_apply,
    tensorIdxEquiv_symm_bipartiteIdxEquiv, kronecker_apply]
  change ∑ k : Fin (R.dims 1 * T.dims 1),
      ρ.1 (bipartiteIdxEquiv R ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm k).1))
          (bipartiteIdxEquiv R ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm k).1)) *
        σ.1 (bipartiteIdxEquiv T ((finProdFinEquiv.symm i).2, (finProdFinEquiv.symm k).2))
          (bipartiteIdxEquiv T ((finProdFinEquiv.symm j).2, (finProdFinEquiv.symm k).2)) =
    (∑ k₀, ρ.1 (bipartiteIdxEquiv R ((finProdFinEquiv.symm i).1, k₀))
        (bipartiteIdxEquiv R ((finProdFinEquiv.symm j).1, k₀))) *
      ∑ k₁, σ.1 (bipartiteIdxEquiv T ((finProdFinEquiv.symm i).2, k₁))
        (bipartiteIdxEquiv T ((finProdFinEquiv.symm j).2, k₁))
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem isEntanglementAdditive_bipartiteEntanglementEntropy :
    IsEntanglementAdditive bipartiteEntanglementEntropy := by
  rw [isEntanglementAdditive_iff]
  intro R T ρ σ
  rw [bipartiteEntanglementEntropy_apply, bipartiteReducedLeft_tensor,
    bipartiteEntanglementEntropy_apply, bipartiteEntanglementEntropy_apply, finKronecker_def]
  exact (vonNeumannEntropy_submatrix_equiv finProdFinEquiv.symm
      (bipartiteReducedLeft ρ ⊗ₖ bipartiteReducedLeft σ)).trans
    (vonNeumannEntropy_kronecker
      (isDensityMatrix_bipartiteReducedLeft ρ) (isDensityMatrix_bipartiteReducedLeft σ))

private lemma partialTraceRight_one_kronecker_mul_conjTranspose {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (U : Matrix n n ℂ) (hU : Uᴴ * U = 1)
    (X : Matrix (m × n) (m × n) ℂ) :
    (((1 : Matrix m m ℂ) ⊗ₖ U) * X * ((1 : Matrix m m ℂ) ⊗ₖ Uᴴ)).partialTraceRight =
      X.partialTraceRight := by
  ext i j
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, Finset.sum_mul]
  have hL (k : n) :
      (∑ x : m, ∑ y : n,
        ∑ x₁ : m, ∑ y₁ : n,
          (if i = x₁ then (1 : ℂ) else 0) * U k y₁ * X (x₁, y₁) (x, y) *
            ((if x = j then (1 : ℂ) else 0) * Uᴴ y k)) =
      ∑ a : n, ∑ b : n, (Uᴴ b k * U k a) * X (i, a) (j, b) := by
    rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx]) (by simp)]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i (fun x₁ _ hx₁ ↦ by simp [Ne.symm hx₁]) (by simp)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [↓reduceIte, one_mul]
    ring
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  have hmul (b : n) :
      ∑ k : n, Uᴴ b k * U k a * X (i, a) (j, b) = (Uᴴ * U) b a * X (i, a) (j, b) := by
    rw [← Finset.sum_mul, Matrix.mul_apply]
  simp only [hmul, hU, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma partialTraceRight_kronecker_conj_unitary {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (U₀ : Matrix m m ℂ) (U₁ : Matrix n n ℂ)
    (hU₁ : U₁ᴴ * U₁ = 1) (X : Matrix (m × n) (m × n) ℂ) :
    ((U₀ ⊗ₖ U₁) * X * (U₀ ⊗ₖ U₁)ᴴ).partialTraceRight = U₀ * X.partialTraceRight * U₀ᴴ := by
  classical
  have hsplitL : U₀ ⊗ₖ U₁ = (U₀ ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ U₁) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hsplitR : (U₀ ⊗ₖ U₁)ᴴ = ((1 : Matrix m m ℂ) ⊗ₖ U₁ᴴ) * (U₀ᴴ ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hreassoc :
      (U₀ ⊗ₖ U₁) * X * (U₀ ⊗ₖ U₁)ᴴ =
        ((U₀ ⊗ₖ (1 : Matrix n n ℂ)) * (((1 : Matrix m m ℂ) ⊗ₖ U₁) * X *
          ((1 : Matrix m m ℂ) ⊗ₖ U₁ᴴ))) * (U₀ᴴ ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [hsplitR, hsplitL]
    simp only [Matrix.mul_assoc]
  rw [hreassoc, partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul,
    partialTraceRight_one_kronecker_mul_conjTranspose U₁ hU₁ X]

theorem isLocalUnitaryInvariant_bipartiteEntanglementEntropy :
    IsLocalUnitaryInvariant bipartiteEntanglementEntropy := by
  rw [isLocalUnitaryInvariant_iff]
  intro R U ρ
  let U₀ : Matrix (Fin (R.dims 0)) (Fin (R.dims 0)) ℂ := U 0
  let U₁ : Matrix (Fin (R.dims 1)) (Fin (R.dims 1)) ℂ := U 1
  have hU₀ : U₀ᴴ * U₀ = 1 := by
    simpa [U₀, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (U 0).2
  have hU₁ : U₁ᴴ * U₁ = 1 := by
    simpa [U₁, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (U 1).2
  have hpi :
      (piKronecker fun j : Fin 2 ↦ (U j : Matrix (Fin (R.dims j)) (Fin (R.dims j)) ℂ)).submatrix
          (bipartiteIdxEquiv R) (bipartiteIdxEquiv R) = U₀ ⊗ₖ U₁ := by
    ext ⟨a₀, a₁⟩ ⟨b₀, b₁⟩
    simp [U₀, U₁, Fin.prod_univ_two]
  have hred :
      bipartiteReducedLeft ⟨piKronecker
          (fun j ↦ (U j : Matrix (Fin (R.dims j)) (Fin (R.dims j)) ℂ)) * ρ.1 *
          (piKronecker (fun j ↦ (U j : Matrix (Fin (R.dims j)) (Fin (R.dims j)) ℂ)))ᴴ,
          ρ.2.conj_of_conjTranspose_mul_self (by
            have hmem := piKronecker_mem_unitaryGroup (fun j ↦ (U j).2)
            simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hmem)⟩ =
        U₀ * bipartiteReducedLeft ρ * U₀ᴴ := by
    rw [bipartiteReducedLeft_def]
    have hconj :
        (piKronecker (fun j ↦ (U j : Matrix (Fin (R.dims j)) (Fin (R.dims j)) ℂ)) * ρ.1 *
            (piKronecker (fun j ↦ (U j : Matrix (Fin (R.dims j)) (Fin (R.dims j)) ℂ)))ᴴ).submatrix
            (bipartiteIdxEquiv R) (bipartiteIdxEquiv R) =
          (U₀ ⊗ₖ U₁) * (ρ.1.submatrix (bipartiteIdxEquiv R) (bipartiteIdxEquiv R)) *
            (U₀ ⊗ₖ U₁)ᴴ := by
      ext p q
      simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply]
      rw [← Equiv.sum_comp (bipartiteIdxEquiv R)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Equiv.sum_comp (bipartiteIdxEquiv R)]
      have h1 (y) :
          (piKronecker fun j : Fin 2 ↦
              (U j : Matrix (Fin (R.dims j)) (Fin (R.dims j)) ℂ))
              (bipartiteIdxEquiv R p) (bipartiteIdxEquiv R y) =
            (U₀ ⊗ₖ U₁) p y := by
        simpa [submatrix_apply] using congrFun (congrFun hpi p) y
      have h2 :
          star ((piKronecker fun j : Fin 2 ↦
              (U j : Matrix (Fin (R.dims j)) (Fin (R.dims j)) ℂ))
              (bipartiteIdxEquiv R q) (bipartiteIdxEquiv R x)) =
            star ((U₀ ⊗ₖ U₁) q x) := by
        simpa [submatrix_apply] using congrArg star (congrFun (congrFun hpi q) x)
      simp only [h1, h2]
    rw [hconj, partialTraceRight_kronecker_conj_unitary U₀ U₁ hU₁]
    rfl
  simp only [bipartiteEntanglementEntropy_apply]
  rw [hred, vonNeumannEntropy_conj_of_conjTranspose_mul_self hU₀]

theorem isCyclicPermInvariant_bipartiteEntanglementEntropy :
    IsCyclicPermInvariant bipartiteEntanglementEntropy :=
  isLocalUnitaryInvariant_bipartiteEntanglementEntropy.isCyclicPermInvariant

private def bellMatrixFinTwo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (2⁻¹ : ℝ) • Matrix.of fun x y : Fin 2 × Fin 2 ↦
    if x.1 = x.2 ∧ y.1 = y.2 then (1 : ℂ) else 0

private lemma isDensityMatrix_bellMatrixFinTwo : bellMatrixFinTwo.IsDensityMatrix := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun x y : Fin 2 × Fin 2 ↦ if x.1 = x.2 ∧ y.1 = y.2 then (1 : ℂ) else 0
  have hA_herm : A.IsHermitian := by
    ext x y; simp only [A, conjTranspose_apply, of_apply]
    by_cases hx : x.1 = x.2 <;> by_cases hy : y.1 = y.2 <;> simp [hx, hy]
  have hA_psd : A.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hA_herm fun z ↦ ?_
    let w : ℂ := z (0, 0) + z (1, 1)
    have hdot : star z ⬝ᵥ A *ᵥ z = star w * w := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, A, of_apply]
      ring_nf; simp [w]; ring
    rw [hdot]; exact star_mul_self_nonneg w
  rw [isDensityMatrix_iff]
  refine ⟨hA_psd.smul (by norm_num), ?_⟩
  rw [bellMatrixFinTwo, trace_smul, Complex.real_smul]
  simp only [trace, diag_apply, of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num

private lemma bellMatrixFinTwo_partialTraceRight :
    bellMatrixFinTwo.partialTraceRight =
      ((Fintype.card (Fin 2) : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; rw [partialTraceRight_apply]
  fin_cases i <;> fin_cases j <;> simp [bellMatrixFinTwo, Fin.sum_univ_two, Complex.real_smul]

private def prodZeroMatrixFinTwo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  diagonal fun x : Fin 2 × Fin 2 ↦ if x = (0, 0) then (1 : ℂ) else 0

private lemma isDensityMatrix_prodZeroMatrixFinTwo : prodZeroMatrixFinTwo.IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  exact ⟨posSemidef_diagonal_iff.mpr fun x ↦ by split_ifs <;> simp,
    by simp [prodZeroMatrixFinTwo, trace_diagonal]⟩

private lemma prodZeroMatrixFinTwo_partialTraceRight :
    prodZeroMatrixFinTwo.partialTraceRight =
      diagonal fun i : Fin 2 ↦ ((if i = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) := by
  ext i j; rw [partialTraceRight_apply]
  fin_cases i <;> fin_cases j <;> simp [prodZeroMatrixFinTwo]

private lemma bipartiteReducedLeft_of_finTwo (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hM : M.IsDensityMatrix) :
    bipartiteReducedLeft (R := ⟨![2, 2]⟩)
        ⟨M.submatrix (bipartiteIdxEquiv ⟨![2, 2]⟩).symm (bipartiteIdxEquiv ⟨![2, 2]⟩).symm,
          (isDensityMatrix_submatrix_equiv (bipartiteIdxEquiv ⟨![2, 2]⟩).symm).mpr hM⟩ =
      M.partialTraceRight := by
  let R : PartyPartition 2 := ⟨![2, 2]⟩
  let ρ : MultipartiteState R :=
    ⟨M.submatrix (bipartiteIdxEquiv R).symm (bipartiteIdxEquiv R).symm,
      (isDensityMatrix_submatrix_equiv (bipartiteIdxEquiv R).symm).mpr hM⟩
  change bipartiteReducedLeft ρ = M.partialTraceRight
  rw [bipartiteReducedLeft_def]
  have hsub : (ρ.1.submatrix (bipartiteIdxEquiv R) (bipartiteIdxEquiv R) :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = M := by
    ext ⟨x₀, x₁⟩ ⟨y₀, y₁⟩
    change M ((bipartiteIdxEquiv R).symm (bipartiteIdxEquiv R (x₀, x₁)))
        ((bipartiteIdxEquiv R).symm (bipartiteIdxEquiv R (y₀, y₁))) = M (x₀, x₁) (y₀, y₁)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  change (ρ.1.submatrix (bipartiteIdxEquiv R) (bipartiteIdxEquiv R) :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).partialTraceRight = _
  rw [hsub]

theorem isEntanglementNonConstant_bipartiteEntanglementEntropy :
    IsEntanglementNonConstant bipartiteEntanglementEntropy := by
  rw [isEntanglementNonConstant_iff]
  let R : PartyPartition 2 := ⟨![2, 2]⟩
  let ρBell : MultipartiteState R :=
    ⟨bellMatrixFinTwo.submatrix (bipartiteIdxEquiv R).symm (bipartiteIdxEquiv R).symm,
      (isDensityMatrix_submatrix_equiv (bipartiteIdxEquiv R).symm).mpr
        isDensityMatrix_bellMatrixFinTwo⟩
  let ρProd : MultipartiteState R :=
    ⟨prodZeroMatrixFinTwo.submatrix (bipartiteIdxEquiv R).symm (bipartiteIdxEquiv R).symm,
      (isDensityMatrix_submatrix_equiv (bipartiteIdxEquiv R).symm).mpr
        isDensityMatrix_prodZeroMatrixFinTwo⟩
  have hBell_red : bipartiteReducedLeft ρBell =
      ((Fintype.card (Fin 2) : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (bipartiteReducedLeft_of_finTwo bellMatrixFinTwo isDensityMatrix_bellMatrixFinTwo).trans
      bellMatrixFinTwo_partialTraceRight
  have hProd_red : bipartiteReducedLeft ρProd =
      diagonal fun i : Fin 2 ↦ ((if i = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) :=
    (bipartiteReducedLeft_of_finTwo prodZeroMatrixFinTwo
      isDensityMatrix_prodZeroMatrixFinTwo).trans prodZeroMatrixFinTwo_partialTraceRight
  refine ⟨R, ρBell, ρProd, ?_⟩
  have hEntBell : bipartiteEntanglementEntropy ρBell = Real.log 2 := by
    rw [bipartiteEntanglementEntropy_apply, hBell_red]
    change (((Fintype.card (Fin 2) : ℝ)⁻¹ : ℝ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).vonNeumannEntropy = Real.log 2
    rw [vonNeumannEntropy_inv_card_smul_one]; simp
  have hEntProd : bipartiteEntanglementEntropy ρProd = 0 := by
    rw [bipartiteEntanglementEntropy_apply, hProd_red]
    change (diagonal fun i : Fin 2 ↦
      ((if i = 0 then (1 : ℝ) else 0 : ℝ) : ℂ)).vonNeumannEntropy = 0
    rw [vonNeumannEntropy_diagonal]
    simp [Fin.sum_univ_two, Real.negMulLog_one, Real.negMulLog_zero]
  rw [hEntBell, hEntProd, sub_zero, abs_of_pos (Real.log_pos (by norm_num))]
  exact Real.log_pos (by norm_num)

/-- Concrete instantiation of Theorem 2 (`main.tex:351-354`): bipartite entanglement entropy is
additive, local-unitary invariant, and non-constant, hence cannot be "more than asymptotically
continuous". -/
theorem bipartiteEntanglementEntropy_not_isMoreThanAsymptoticallyContinuous :
    ¬ IsEntanglementMoreThanAsymptoticallyContinuous bipartiteEntanglementEntropy :=
  entanglement_not_isMoreThanAsymptoticallyContinuous_of_localUnitary
    isEntanglementAdditive_bipartiteEntanglementEntropy
    isLocalUnitaryInvariant_bipartiteEntanglementEntropy
    isEntanglementNonConstant_bipartiteEntanglementEntropy

end Papers.arxiv_1910_11354
