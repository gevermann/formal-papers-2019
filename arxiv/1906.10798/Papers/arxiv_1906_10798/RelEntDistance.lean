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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_1906_10798.QuantumChannels
public import Papers.arxiv_1906_10798.QuantumDataProcessing
public import Papers.arxiv_1906_10798.RelativeEntropyTools
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Instances.Matrix

/-!
# Compactness, Lower Semicontinuity, Joint Convexity, and Relative-Entropy Distances

This module establishes the variational and convexity properties of Umegaki relative-entropy
distance functions `inf_{σ ∈ S} D(ρ ‖ σ)` over compact sets of quantum states used across all
correlation and entanglement measures in Szilárd Szalay, *"k-stretchability of entanglement, and
the duality of k-separability and k-producibility"* (*Quantum* 3, 204 (2019);
`arXiv:1906.10798`, Sections 2–5 and Appendix B).

## Main declarations

- `isCompact_stateSpace`, `convex_stateSpace`, `nonempty_stateSpace`: topological and convex
  properties of the density-matrix state space `StateSpace α X`.
- `lowerSemicontinuousOn_relativeEntropy`: lower semicontinuity of `σ ↦ Matrix.relativeEntropy ρ σ`
  on positive semidefinite matrices.
- `relEntInf`, `exists_isLeast_relEntInf`, `relEntInf_le_of_mem`, `relEntInf_eq_zero_iff`,
  `relEntInf_mono_set`, `relEntInf_channel_le`: attainment, faithfulness, set-antitonicity, and
  quantum-channel monotonicity of `inf_{σ ∈ S} D(ρ ‖ σ)`.
- `jointConvex_relativeEntropy`, `jointConvex_relativeEntropy_finset`, `convexOn_relEntInf`:
  joint convexity of Umegaki relative entropy on positive semidefinite matrices and convexity of
  `ρ ↦ relEntInf S ρ` over convex compact state classes `S`.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Section 2.1: faithfulness and joint convexity of `D(ρ ‖ σ)`.
  - Section 2.2 and Appendix B:
    variational minimum attainment, channel monotonicity, and convexity of `inf_{σ ∈ S} D(ρ ‖ σ)`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section RelEntDistance

/-! ### Compactness and Convexity of State Spaces -/

/-- The set of density matrices `StateSpace α X` is compact. -/
theorem isCompact_stateSpace {L : Type*} [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) :
    IsCompact (StateSpace α X) := by
  classical
  let m := ∀ i : X, α i.1
  have hclosed_psd : IsClosed {ρ : Matrix m m ℂ | ρ.PosSemidef} := by
    have heq :
        {ρ : Matrix m m ℂ | ρ.PosSemidef} =
          {ρ : Matrix m m ℂ | ρ.IsHermitian} ∩
            ⋂ v : m → ℂ, {ρ : Matrix m m ℂ | 0 ≤ RCLike.re (star v ⬝ᵥ (ρ *ᵥ v))} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.isHermitian,
          fun v => (RCLike.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1⟩,
        fun ⟨hh, hv⟩ => Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh fun v =>
          RCLike.nonneg_iff.mpr ⟨hv v, hh.im_star_dotProduct_mulVec_self v⟩⟩
    rw [heq]
    refine IsClosed.inter ?_ (isClosed_iInter fun v => ?_)
    · have hherm :
          {ρ : Matrix m m ℂ | ρ.IsHermitian} =
            ⋂ i : m, ⋂ j : m, {ρ : Matrix m m ℂ | star (ρ j i) = ρ i j} := by
        ext ρ
        simp only [Matrix.IsHermitian, Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h i j => congr_fun₂ h i j, fun h => Matrix.ext fun i j => h i j⟩
      rw [hherm]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (continuous_star.comp (continuous_id.matrix_elem j i))
          (continuous_id.matrix_elem i j)
    · have hcont : Continuous fun ρ : Matrix m m ℂ => RCLike.re (star v ⬝ᵥ (ρ *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec]
        fun_prop
      exact isClosed_le continuous_const hcont
  have htr_cont : Continuous fun ρ : Matrix m m ℂ => ρ.trace :=
    continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i
  have hclosed : IsClosed (StateSpace α X) := by
    have heq :
        StateSpace α X =
          {ρ : Matrix m m ℂ | ρ.PosSemidef} ∩ {ρ : Matrix m m ℂ | ρ.trace = 1} := by
      ext ρ
      rw [Set.mem_inter_iff, mem_stateSpace_iff, Matrix.isDensityMatrix_iff]
      rfl
    rw [heq]
    exact hclosed_psd.inter (isClosed_eq htr_cont continuous_const)
  let R : ℝ := ∑ i : m, ∑ j : m, ‖(Matrix.single i j (1 : ℂ) : Matrix m m ℂ)‖
  have hsub : StateSpace α X ⊆ Metric.closedBall (0 : Matrix m m ℂ) R := by
    intro ρ hρ
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdiag_le (k : m) : ‖ρ k k‖ ≤ 1 := by
      have hre0 : 0 ≤ (ρ k k).re :=
        (RCLike.nonneg_iff.mp (hρ.posSemidef.diag_nonneg)).1
      have him0 : (ρ k k).im = 0 := by
        have h := congr_fun₂ hρ.isHermitian.eq k k
        simp only [conjTranspose_apply, RCLike.star_def] at h
        exact Complex.conj_eq_iff_im.mp h
      have hnorm_eq : ‖ρ k k‖ = (ρ k k).re := by
        rw [Complex.norm_def, Complex.normSq_apply, him0, mul_zero, add_zero,
          Real.sqrt_mul_self hre0]
      have hsum_le : (ρ k k).re ≤ ∑ r : m, (ρ r r).re :=
        Finset.single_le_sum (f := fun r : m => (ρ r r).re)
          (fun r _ => (RCLike.nonneg_iff.mp (hρ.posSemidef.diag_nonneg)).1)
          (Finset.mem_univ k)
      have htr_re : (∑ r : m, (ρ r r).re) = 1 := by
        have h := congrArg Complex.re hρ.trace
        simpa [Matrix.trace, Matrix.diag_apply] using h
      linarith
    have hentry_le (i j : m) : ‖ρ i j‖ ≤ 1 := by
      by_cases hij : i = j
      · subst hij; exact hdiag_le i
      · let v : m → ℂ := Pi.single i (-ρ i j) + Pi.single j 1
        have hv_nn : 0 ≤ RCLike.re (star v ⬝ᵥ (ρ *ᵥ v)) :=
          (RCLike.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg v)).1
        have hji : ρ j i = star (ρ i j) := by
          have h := congr_fun₂ hρ.isHermitian.eq j i
          simpa only [conjTranspose_apply, Matrix.star_apply] using h.symm
        have hquad :
            RCLike.re (star v ⬝ᵥ (ρ *ᵥ v)) =
              ‖ρ i j‖ ^ 2 * (ρ i i).re - 2 * ‖ρ i j‖ ^ 2 + (ρ j j).re := by
          have hdot :
              star v ⬝ᵥ (ρ *ᵥ v) =
                star (-ρ i j) * ρ i i * (-ρ i j) + star (-ρ i j) * ρ i j +
                  ρ j i * (-ρ i j) + ρ j j := by
            have hv_eval (x : m) :
                v x = (if x = i then -ρ i j else 0) + (if x = j then 1 else 0) := by
              simp [v, Pi.single_apply]
            have hstar_eval (x : m) :
                star (v x) = (if x = i then star (-ρ i j) else 0) + (if x = j then 1 else 0) := by
              rw [hv_eval, star_add]
              congr 1
              · by_cases hxi : x = i <;> simp [hxi]
              · by_cases hxj : x = j <;> simp [hxj]
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
            simp_rw [hstar_eval, hv_eval]
            simp only [add_mul, mul_add, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, mul_one,
              Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          rw [hdot, hji]
          have h1 :
              star (-ρ i j) * ρ i i * (-ρ i j) =
                ((‖ρ i j‖ ^ 2 : ℝ) : ℂ) * ρ i i := by
            have hmul : star (ρ i j) * ρ i j = ((‖ρ i j‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc star (-ρ i j) * ρ i i * (-ρ i j)
                = (star (ρ i j) * ρ i j) * ρ i i := by simp only [star_neg]; ring
              _ = ((‖ρ i j‖ ^ 2 : ℝ) : ℂ) * ρ i i := by rw [hmul]
          have h2 : star (-ρ i j) * ρ i j = -((‖ρ i j‖ ^ 2 : ℝ) : ℂ) := by
            rw [star_neg, neg_mul, mul_comm, Complex.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
          have h3 : star (ρ i j) * (-ρ i j) = -((‖ρ i j‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_neg, mul_comm, Complex.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
          rw [h1, h2, h3]
          simp only [map_add, map_neg, RCLike.re_to_complex, Complex.re_ofReal_mul,
            Complex.ofReal_re]
          ring
        have hii_le : (ρ i i).re ≤ 1 := by
          have h0 : 0 ≤ (ρ i i).re :=
            (RCLike.nonneg_iff.mp (hρ.posSemidef.diag_nonneg)).1
          have hnorm : ‖ρ i i‖ = (ρ i i).re := by
            have him : (ρ i i).im = 0 := by
              have h := congr_fun₂ hρ.isHermitian.eq i i
              simp only [conjTranspose_apply, RCLike.star_def] at h
              exact Complex.conj_eq_iff_im.mp h
            rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
              Real.sqrt_mul_self h0]
          linarith [hdiag_le i]
        have hjj_le : (ρ j j).re ≤ 1 := by
          have h0 : 0 ≤ (ρ j j).re :=
            (RCLike.nonneg_iff.mp (hρ.posSemidef.diag_nonneg)).1
          have hnorm : ‖ρ j j‖ = (ρ j j).re := by
            have him : (ρ j j).im = 0 := by
              have h := congr_fun₂ hρ.isHermitian.eq j j
              simp only [conjTranspose_apply, RCLike.star_def] at h
              exact Complex.conj_eq_iff_im.mp h
            rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
              Real.sqrt_mul_self h0]
          linarith [hdiag_le j]
        have hprod_le : ‖ρ i j‖ ^ 2 * (ρ i i).re ≤ ‖ρ i j‖ ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) hii_le
        have hsq_le : ‖ρ i j‖ ^ 2 ≤ 1 := by linarith
        nlinarith [norm_nonneg (ρ i j)]
    calc ‖ρ‖ = ‖∑ i : m, ∑ j : m, ρ i j • (Matrix.single i j (1 : ℂ) : Matrix m m ℂ)‖ := by
          congr 1
          ext a b
          simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
      _ ≤ ∑ i : m, ∑ j : m, ‖ρ i j • (Matrix.single i j (1 : ℂ) : Matrix m m ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i : m, ∑ j : m, ‖(Matrix.single i j (1 : ℂ) : Matrix m m ℂ)‖ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hentry_le i j)
  exact (isCompact_closedBall (0 : Matrix m m ℂ) R).of_isClosed_subset hclosed hsub

/-- `StateSpace α X` is convex. -/
theorem convex_stateSpace {L : Type*} [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] (X : Finset L) :
    Convex ℝ (StateSpace α X) :=
  Matrix.convex_setOf_isDensityMatrix

/-- `StateSpace α X` is nonempty whenever each local index type `α i` is nonempty. -/
theorem nonempty_stateSpace {L : Type*} [DecidableEq L] (α : L → Type*)
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] (X : Finset L) :
    (StateSpace α X).Nonempty := by
  classical
  exact ⟨((Fintype.card (∀ i : X, α i.1) : ℝ)⁻¹ •
      (1 : Matrix (∀ i : X, α i.1) (∀ i : X, α i.1) ℂ)),
    Matrix.isDensityMatrix_inv_card_smul_one⟩

/-! ### Lower Semicontinuity of Relative Entropy -/

private lemma cfc_mulVec_of_mulVec_eq_smul {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {t : ℝ} {u : m → ℂ}
    (hu : A *ᵥ u = (t : ℂ) • u) :
    cfc f A *ᵥ u = (f t : ℂ) • u := by
  let U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  let ev : m → ℝ := hA.eigenvalues
  have hU_unit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU_unit : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hev_u (j : m) (hj : ev j ≠ t) : (Uᴴ *ᵥ u) j = 0 := by
    have h1 : (Uᴴ * A * U) *ᵥ (Uᴴ *ᵥ u) = (t : ℂ) • (Uᴴ *ᵥ u) := by
      calc (Uᴴ * A * U) *ᵥ (Uᴴ *ᵥ u)
          = Uᴴ *ᵥ (A *ᵥ ((U * Uᴴ) *ᵥ u)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᴴ *ᵥ (A *ᵥ u) := by rw [hUU_unit, Matrix.one_mulVec]
        _ = Uᴴ *ᵥ ((t : ℂ) • u) := by rw [hu]
        _ = (t : ℂ) • (Uᴴ *ᵥ u) := Matrix.mulVec_smul Uᴴ (t : ℂ) u
    have hdiag_eq : Uᴴ * A * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      calc Uᴴ * A * U
          = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ) * U := by
              congr 2; exact hA.spectral_theorem
        _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
              rw [hU_unit, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag_eq] at h1
    have hj_eq := congrFun h1 j
    simp only [Matrix.mulVec_diagonal, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hj_eq
    have hsub : ((ev j - t : ℝ) : ℂ) * (Uᴴ *ᵥ u) j = 0 := by
      push_cast; linear_combination hj_eq
    rcases mul_eq_zero.mp hsub with h0 | h0
    · exact absurd (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)) hj
    · exact h0
  have hcfc : cfc f A = U * Matrix.diagonal (fun j => ((f (ev j) : ℝ) : ℂ)) * Uᴴ := by
    rw [hA.cfc_eq]
    rfl
  rw [hcfc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdiag_f :
      Matrix.diagonal (fun j => ((f (ev j) : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ u) =
        ((f t : ℝ) : ℂ) • (Uᴴ *ᵥ u) := by
    ext j
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hj : ev j = t
    · simp [hj]
    · simp [hev_u j hj]
  rw [hdiag_f, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUU_unit, Matrix.one_mulVec]

private lemma eq_zero_of_star_dotProduct_self_eq_zero {m : Type*} [Fintype m]
    {w : m → ℂ} (hw : star w ⬝ᵥ w = 0) : w = 0 := by
  have hre : (∑ i : m, ((w i).re * (w i).re + (w i).im * (w i).im)) = 0 := by
    simpa [dotProduct, Complex.mul_re, mul_comm] using congrArg Complex.re hw
  ext i
  have hi := Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) |>.mp hre i (Finset.mem_univ i)
  have hre0 : (w i).re = 0 :=
    mul_self_eq_zero.mp (le_antisymm (by linarith [mul_self_nonneg (w i).im]) (mul_self_nonneg _))
  have him0 : (w i).im = 0 :=
    mul_self_eq_zero.mp (le_antisymm (by linarith [mul_self_nonneg (w i).re]) (mul_self_nonneg _))
  exact Complex.ext hre0 him0

private lemma posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) {v : m → ℂ}
    (hre : RCLike.re (star v ⬝ᵥ (A *ᵥ v)) = 0) : A *ᵥ v = 0 := by
  classical
  have hdot : star v ⬝ᵥ (A *ᵥ v) = 0 :=
    Complex.ext hre (hA.isHermitian.im_star_dotProduct_mulVec_self v)
  let S := CFC.sqrt A
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSh : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hSv0 : S *ᵥ v = 0 := by
    apply eq_zero_of_star_dotProduct_self_eq_zero
    calc star (S *ᵥ v) ⬝ᵥ (S *ᵥ v)
        = (star v ᵥ* Sᴴ) ⬝ᵥ (S *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = (star v ᵥ* (Sᴴ * S)) ⬝ᵥ v := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = star v ⬝ᵥ ((Sᴴ * S) *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ (A *ᵥ v) := by rw [hSh.eq, hS]
      _ = 0 := hdot
  calc A *ᵥ v = (S * S) *ᵥ v := by rw [hS]
    _ = S *ᵥ (S *ᵥ v) := (Matrix.mulVec_mulVec v S S).symm
    _ = 0 := by rw [hSv0, Matrix.mulVec_zero]

/-- Lower semicontinuity of `σ ↦ Matrix.relativeEntropy ρ σ` on positive semidefinite matrices
for a fixed positive semidefinite `ρ`. -/
theorem lowerSemicontinuousOn_relativeEntropy {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    LowerSemicontinuousOn (fun σ : Matrix m m ℂ => Matrix.relativeEntropy ρ σ)
      {σ : Matrix m m ℂ | σ.PosSemidef} := by
  let δ (n : ℕ) : ℝ := ((n + 1 : ℝ))⁻¹
  have hδ_pos (n : ℕ) : 0 < δ n := inv_pos.mpr (by positivity)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let f (n : ℕ) (σ : Matrix m m ℂ) : EReal := Matrix.relativeEntropy ρ (σ + δ n • 1)
  have hf_cont (n : ℕ) : ContinuousOn (f n) {σ : Matrix m m ℂ | σ.PosSemidef} := by
    have heq :
        Set.EqOn (f n)
          (fun σ : Matrix m m ℂ =>
            ((RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log (σ + δ n • 1))).trace : ℝ) : EReal))
          {σ : Matrix m m ℂ | σ.PosSemidef} := by
      intro σ hσ
      have hpd : (σ + δ n • (1 : Matrix m m ℂ)).PosDef := by
        simpa only [add_comm] using (Matrix.PosDef.one.smul (hδ_pos n)).add_posSemidef hσ
      exact Matrix.relativeEntropy_of_posDef hpd
    refine ContinuousOn.congr ?_ heq
    have hwithin :
        Set.MapsTo (fun σ : Matrix m m ℂ => σ + δ n • (1 : Matrix m m ℂ))
          {σ : Matrix m m ℂ | σ.PosSemidef} {P : Matrix m m ℂ | P.PosDef} := by
      intro σ hσ
      change (σ + δ n • (1 : Matrix m m ℂ)).PosDef
      simpa only [add_comm] using (Matrix.PosDef.one.smul (hδ_pos n)).add_posSemidef hσ
    have hlog_cont :
        ContinuousOn (fun σ : Matrix m m ℂ => cfc Real.log (σ + δ n • (1 : Matrix m m ℂ)))
          {σ : Matrix m m ℂ | σ.PosSemidef} :=
      (Matrix.contDiffOn_cfc_log (k := ⊤)).continuousOn.comp
        (continuous_id.add continuous_const).continuousOn hwithin
    have htr_cont : Continuous fun M : Matrix m m ℂ => M.trace :=
      continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i
    have hinner :
        ContinuousOn
          (fun σ : Matrix m m ℂ =>
            RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log (σ + δ n • 1))).trace)
          {σ : Matrix m m ℂ | σ.PosSemidef} :=
      RCLike.continuous_re.comp_continuousOn
        (htr_cont.comp_continuousOn
          (continuous_const.continuousOn.mul (continuous_const.continuousOn.sub hlog_cont)))
    exact continuous_coe_real_ereal.comp_continuousOn hinner
  have hsup :
      Set.EqOn (fun σ : Matrix m m ℂ => Matrix.relativeEntropy ρ σ)
        (fun σ : Matrix m m ℂ => ⨆ n : ℕ, f n σ) {σ : Matrix m m ℂ | σ.PosSemidef} := by
    intro σ hσ
    dsimp only
    apply le_antisymm
    · by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
      · have ht := tendsto_relativeEntropy_add_smul_one_right hρ hσ hker
        have hcomp :
            Tendsto (fun n : ℕ => Matrix.relativeEntropy ρ (σ + δ n • 1)) atTop
              (𝓝 (Matrix.relativeEntropy ρ σ)) :=
          ht.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tendsto
            (Eventually.of_forall hδ_pos))
        exact le_of_tendsto' hcomp fun n : ℕ =>
          le_iSup (fun k : ℕ => Matrix.relativeEntropy ρ (σ + δ k • 1)) n
      · rw [Matrix.relativeEntropy_of_not_ker_le hker]
        obtain ⟨v, hvσ, hvρ⟩ := IsConcreteLE.not_le_iff_exists.mp hker
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hvσ hvρ
        let hspec := hσ.isHermitian
        let U : Matrix m m ℂ := (hspec.eigenvectorUnitary : Matrix m m ℂ)
        let ev : m → ℝ := hspec.eigenvalues
        have hst : σ = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
          simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
            hspec.spectral_theorem
        have hU_unit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hspec.eigenvectorUnitary
        have hUU_unit : U * Uᴴ = 1 := Unitary.coe_mul_star_self hspec.eigenvectorUnitary
        let w : m → ℂ := Uᴴ *ᵥ v
        have hw_ev (j : m) (hwj : w j ≠ 0) : ev j = 0 := by
          have h1 : (Uᴴ * σ * U) *ᵥ w = 0 := by
            calc (Uᴴ * σ * U) *ᵥ w
                = Uᴴ *ᵥ (σ *ᵥ ((U * Uᴴ) *ᵥ v)) := by
                    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = Uᴴ *ᵥ (σ *ᵥ v) := by rw [hUU_unit, Matrix.one_mulVec]
              _ = 0 := by rw [hvσ, Matrix.mulVec_zero]
          have hdiag_eq : Uᴴ * σ * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
            rw [hst, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_unit, Matrix.one_mul,
              Matrix.mul_assoc, hU_unit, Matrix.mul_one]
          rw [hdiag_eq] at h1
          have hj_eq := congrFun h1 j
          simp only [Matrix.mulVec_diagonal, Function.comp_apply, Pi.zero_apply,
            mul_eq_zero] at hj_eq
          exact Complex.ofReal_eq_zero.mp (hj_eq.resolve_right hwj)
        let P : Matrix m m ℂ := Uᴴ * ρ * U
        have hP : P.PosSemidef := hρ.conjTranspose_mul_mul_same U
        let d : m → ℝ := fun j => RCLike.re (P j j)
        have hd_nn (j : m) : 0 ≤ d j := (RCLike.nonneg_iff.mp (hP.diag_nonneg)).1
        have hPw_ne : P *ᵥ w ≠ 0 := by
          intro h
          apply hvρ
          calc ρ *ᵥ v = (U * Uᴴ) *ᵥ (ρ *ᵥ ((U * Uᴴ) *ᵥ v)) := by
                rw [hUU_unit, Matrix.one_mulVec, Matrix.one_mulVec]
            _ = U *ᵥ (P *ᵥ w) := by
                simp only [P, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = 0 := by rw [h, Matrix.mulVec_zero]
        have hj₀_ex : ∃ j₀ : m, ev j₀ = 0 ∧ 0 < d j₀ := by
          by_contra hall
          push Not at hall
          have hPw0 : P *ᵥ w = 0 := by
            ext i
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hwj : w j = 0
            · simp [hwj]
            · have hd0 : d j = 0 := le_antisymm (hall j (hw_ev j hwj)) (hd_nn j)
              have hcol0 : P *ᵥ (Pi.single j (1 : ℂ)) = 0 := by
                refine posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero hP ?_
                have hre_eq :
                    RCLike.re (star (Pi.single j (1 : ℂ)) ⬝ᵥ (P *ᵥ Pi.single j (1 : ℂ))) = d j := by
                  simp [d, dotProduct, Matrix.mulVec, Pi.single_apply]
                rw [hre_eq, hd0]
              have hij := congrFun hcol0 i
              simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hij
              rw [hij, zero_mul]
          exact hPw_ne hPw0
        obtain ⟨j₀, hev₀, hd₀⟩ := hj₀_ex
        have hfn_eq (n : ℕ) :
            f n σ =
              ((-ρ.vonNeumannEntropy -
                RCLike.re (ρ * cfc Real.log (σ + δ n • 1)).trace : ℝ) : EReal) :=
          hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub (by
            have hpd_n : (σ + δ n • (1 : Matrix m m ℂ)).PosDef := by
              simpa only [add_comm] using (Matrix.PosDef.one.smul (hδ_pos n)).add_posSemidef hσ
            rw [LinearMap.ker_eq_bot.mpr hpd_n.mulVec_injective]; exact bot_le)
        rw [← not_lt]
        intro hlt_top
        have hne_top : (⨆ n : ℕ, f n σ) ≠ ⊤ := ne_of_lt hlt_top
        have hne_bot : (⨆ n : ℕ, f n σ) ≠ ⊥ := by
          intro hbot
          have hle := le_iSup (fun k => f k σ) 0
          rw [hbot, hfn_eq 0] at hle
          exact not_lt_of_ge hle (EReal.bot_lt_coe _)
        set M : ℝ := (⨆ n : ℕ, f n σ).toReal
        have hM : (M : EReal) = ⨆ n : ℕ, f n σ := EReal.coe_toReal hne_top hne_bot
        have hle_M (n : ℕ) : f n σ ≤ (M : EReal) := by
          rw [hM]; exact le_iSup (fun k => f k σ) n
        have htr_eq (n : ℕ) :
            RCLike.re (ρ * cfc Real.log (σ + δ n • 1)).trace =
              ∑ j : m, Real.log (ev j + δ n) * d j := by
          have hσ_shift :
              σ + δ n • (1 : Matrix m m ℂ) =
                U * Matrix.diagonal (fun j => ((ev j + δ n : ℝ) : ℂ)) * Uᴴ := by
            have hdiag_add :
                Matrix.diagonal (fun j => ((ev j + δ n : ℝ) : ℂ)) =
                  Matrix.diagonal (RCLike.ofReal ∘ ev) + (δ n : ℂ) • (1 : Matrix m m ℂ) := by
              ext a b
              by_cases hab : a = b <;> simp [hab]
            rw [hdiag_add, Matrix.mul_add, Matrix.add_mul, ← hst, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_one, hUU_unit]
            rfl
          have hpd_n : (σ + δ n • (1 : Matrix m m ℂ)).PosDef := by
            simpa only [add_comm] using (Matrix.PosDef.one.smul (hδ_pos n)).add_posSemidef hσ
          let uj (j : m) : Matrix m Unit ℂ := Matrix.of fun i _ => U i j
          have hcol (j : m) :
              cfc Real.log (σ + δ n • (1 : Matrix m m ℂ)) * uj j =
                uj j * (Real.log (ev j + δ n) • (1 : Matrix Unit Unit ℂ)) := by
            have h1h : ((ev j + δ n) • (1 : Matrix Unit Unit ℂ)).IsHermitian := by
              rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one]
            have heig :
                (σ + δ n • (1 : Matrix m m ℂ)) * uj j =
                  uj j * ((ev j + δ n) • (1 : Matrix Unit Unit ℂ)) := by
              have hU_uj : Uᴴ * uj j = Matrix.of (fun k _ => if k = j then (1 : ℂ) else 0) := by
                ext k _
                have h := congr_fun₂ hU_unit k j
                simpa [uj, Matrix.mul_apply, Matrix.one_apply] using h
              have hdiag_uj :
                  Matrix.diagonal (fun k => ((ev k + δ n : ℝ) : ℂ)) *
                      Matrix.of (fun k (_ : Unit) => if k = j then (1 : ℂ) else 0) =
                    Matrix.of (fun k _ => if k = j then ((ev j + δ n : ℝ) : ℂ) else 0) := by
                ext k _
                by_cases hkj : k = j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply, hkj]
              rw [hσ_shift, Matrix.mul_assoc, hU_uj, Matrix.mul_assoc, hdiag_uj]
              ext a _
              simp [uj, Matrix.mul_apply, Complex.real_smul]
            have hcfc_j := hpd_n.isHermitian.cfc_mul_eq_mul_cfc h1h heig Real.log
            have hcfc_scalar :
                cfc Real.log ((ev j + δ n) • (1 : Matrix Unit Unit ℂ)) =
                  Real.log (ev j + δ n) • (1 : Matrix Unit Unit ℂ) := by
              have hsmul :
                  (ev j + δ n) • (1 : Matrix Unit Unit ℂ) =
                    algebraMap ℝ (Matrix Unit Unit ℂ) (ev j + δ n) :=
                (Algebra.algebraMap_eq_smul_one _).symm
              rw [hsmul, cfc_algebraMap]
              exact Algebra.algebraMap_eq_smul_one (Real.log (ev j + δ n))
            rwa [hcfc_scalar] at hcfc_j
          have hcfc_eq :
              cfc Real.log (σ + δ n • (1 : Matrix m m ℂ)) =
                U * Matrix.diagonal (fun j => ((Real.log (ev j + δ n) : ℝ) : ℂ)) * Uᴴ := by
            have hsum_proj : (∑ j : m, uj j * (uj j)ᴴ) = 1 := by
              rw [← hUU_unit]
              ext a b
              simp [uj, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
            have hsum_rhs :
                (∑ j : m, uj j * (Real.log (ev j + δ n) • (1 : Matrix Unit Unit ℂ)) * (uj j)ᴴ) =
                  U * Matrix.diagonal (fun j => ((Real.log (ev j + δ n) : ℝ) : ℂ)) * Uᴴ := by
              ext a b
              simp only [Matrix.sum_apply, Matrix.mul_apply, uj, Matrix.of_apply,
                Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, conjTranspose_apply,
                Fintype.sum_unique, Matrix.diagonal_apply, mul_ite, mul_zero,
                Finset.sum_ite_eq', Finset.mem_univ, Complex.real_smul]
              refine Finset.sum_congr rfl fun j _ => by ring
            calc
              cfc Real.log (σ + δ n • (1 : Matrix m m ℂ))
                = cfc Real.log (σ + δ n • (1 : Matrix m m ℂ)) * (∑ j : m, uj j * (uj j)ᴴ) := by
                    rw [hsum_proj, Matrix.mul_one]
              _ = ∑ j : m, (cfc Real.log (σ + δ n • (1 : Matrix m m ℂ)) * uj j) * (uj j)ᴴ := by
                    rw [Matrix.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_assoc]
              _ = ∑ j : m, uj j * (Real.log (ev j + δ n) • (1 : Matrix Unit Unit ℂ)) * (uj j)ᴴ := by
                    refine Finset.sum_congr rfl fun j _ => by rw [hcol j]
              _ = U * Matrix.diagonal (fun j => ((Real.log (ev j + δ n) : ℝ) : ℂ)) * Uᴴ := hsum_rhs
          rw [hcfc_eq]
          have htr_cyc :
              (ρ * (U * Matrix.diagonal (fun j => ((Real.log (ev j + δ n) : ℝ) : ℂ)) * Uᴴ)).trace =
                (P * Matrix.diagonal (fun j => ((Real.log (ev j + δ n) : ℝ) : ℂ))).trace := by
            have hcyc :=
              Matrix.trace_mul_comm
                (ρ * (U * Matrix.diagonal (fun j => ((Real.log (ev j + δ n) : ℝ) : ℂ)))) Uᴴ
            calc
              (ρ * (U * Matrix.diagonal (fun j => ((Real.log (ev j + δ n) : ℝ) : ℂ)) * Uᴴ)).trace
                = (Uᴴ * (ρ * (U * Matrix.diagonal (fun j =>
                    ((Real.log (ev j + δ n) : ℝ) : ℂ))))).trace := by
                    simpa only [Matrix.mul_assoc] using hcyc
              _ = (P * Matrix.diagonal (fun j => ((Real.log (ev j + δ n) : ℝ) : ℂ))).trace := by
                    simp only [P, Matrix.mul_assoc]
          rw [htr_cyc]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_sum,
            RCLike.re_to_complex, d]
          refine Finset.sum_congr rfl fun j _ => by rw [mul_comm, Complex.re_ofReal_mul]
        let C : ℝ := ∑ j ∈ Finset.univ.erase j₀, Real.log (ev j + 1) * d j
        have htr_le (n : ℕ) :
            RCLike.re (ρ * cfc Real.log (σ + δ n • 1)).trace ≤ C + Real.log (δ n) * d j₀ := by
          rw [htr_eq n, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), add_comm]
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun j hj => ?_
            have hev_nn : 0 ≤ ev j := hσ.eigenvalues_nonneg j
            have hδ_le1 : δ n ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
            have hlog_le : Real.log (ev j + δ n) ≤ Real.log (ev j + 1) :=
              Real.log_le_log (by linarith [hδ_pos n]) (by linarith)
            exact mul_le_mul_of_nonneg_right hlog_le (hd_nn j)
          · rw [hev₀, zero_add]
        have hlim_neg :
            Tendsto (fun n : ℕ => -ρ.vonNeumannEntropy - (C + Real.log (δ n) * d j₀))
              atTop atTop := by
          have hlog_atBot : Tendsto (fun n : ℕ => Real.log (δ n)) atTop atBot :=
            Real.tendsto_log_nhdsGT_zero.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tendsto
                (Eventually.of_forall hδ_pos))
          have hmul_atBot : Tendsto (fun n : ℕ => Real.log (δ n) * d j₀) atTop atBot :=
            hlog_atBot.atBot_mul_const hd₀
          have hadd_atBot : Tendsto (fun n : ℕ => C + Real.log (δ n) * d j₀) atTop atBot :=
            tendsto_const_nhds.add_atBot hmul_atBot
          have hneg : Tendsto (fun n : ℕ => -(C + Real.log (δ n) * d j₀)) atTop atTop :=
            tendsto_neg_atBot_atTop.comp hadd_atBot
          simpa only [sub_eq_add_neg] using tendsto_const_nhds.add_atTop hneg
        obtain ⟨n, hn⟩ := (tendsto_atTop.mp hlim_neg (M + 1)).exists
        have hfn_le := hle_M n
        rw [hfn_eq n, EReal.coe_le_coe_iff] at hfn_le
        linarith [htr_le n]
    · refine iSup_le fun n => ?_
      exact relativeEntropy_add_smul_one_le hρ hσ (hδ_pos n)
  have hlsc_sup :
      LowerSemicontinuousOn (fun σ : Matrix m m ℂ => ⨆ n : ℕ, f n σ)
        {σ : Matrix m m ℂ | σ.PosSemidef} :=
    lowerSemicontinuousOn_iSup fun n => (hf_cont n).lowerSemicontinuousOn
  intro σ hσ y hy
  have hsup_eq := hsup hσ
  dsimp only at hsup_eq hy ⊢
  rw [hsup_eq] at hy
  refine ((hlsc_sup σ hσ y hy).and self_mem_nhdsWithin).mono ?_
  rintro σ' ⟨hy', hσ'⟩
  have hsup_eq' := hsup hσ'
  dsimp only at hsup_eq'
  rwa [hsup_eq']

/-! ### Joint Convexity of Umegaki Relative Entropy -/

private lemma support_reconstruct_of_ker_le {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Matrix.supportIsometry hσ * ((Matrix.supportIsometry hσ)ᴴ * ρ * Matrix.supportIsometry hσ) *
      (Matrix.supportIsometry hσ)ᴴ = ρ := by
  let W := Matrix.supportIsometry hσ
  have hW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hσ
  have hWQ : Wᴴ * (1 - W * Wᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul, sub_self]
  have hsub : ∀ v : m → ℂ, ρ *ᵥ (((1 : Matrix m m ℂ) - W * Wᴴ) *ᵥ v) = 0 := fun v => by
    refine hker ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hσW : σ * (1 - W * Wᴴ) = 0 := by
      conv_lhs => lhs; rw [← Matrix.supportIsometry_conj_supportState hσ]
      change (W * Matrix.supportState hσ * Wᴴ) * (1 - W * Wᴴ) = 0
      rw [Matrix.mul_assoc (W * Matrix.supportState hσ) Wᴴ _, hWQ, Matrix.mul_zero]
    rw [Matrix.mulVec_mulVec, hσW, Matrix.zero_mulVec]
  have h0 : ρ * ((1 : Matrix m m ℂ) - W * Wᴴ) = 0 := by
    ext i j
    have hij := congrFun (hsub (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply] using hij
  have h2 : ρ * (W * Wᴴ) = ρ := by
    have := congrArg (ρ - ·) h0
    simpa [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel] using this
  have h1 : (W * Wᴴ) * ρ = ρ := by
    have := congrArg conjTranspose h2
    simpa [conjTranspose_mul, hρ.isHermitian.eq] using this
  calc W * (Wᴴ * ρ * W) * Wᴴ
      = (W * Wᴴ) * (ρ * (W * Wᴴ)) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [h2, h1]

private lemma relativeEntropy_add_smul_one_both_tendsto {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun δ : ℝ => Matrix.relativeEntropy (ρ + δ • 1) (σ + δ • 1)) (𝓝[>] 0)
      (𝓝 (Matrix.relativeEntropy ρ σ)) := by
  let W := Matrix.supportIsometry hσ
  have hW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hσ
  let σ₀ := Matrix.supportState hσ
  have hσ₀ : σ₀.PosDef := Matrix.posDef_supportState hσ
  have hρ_eq : W * (Wᴴ * ρ * W) * Wᴴ = ρ := support_reconstruct_of_ker_le hρ hσ hker
  have hσ_base : W * σ₀ * Wᴴ = σ := Matrix.supportIsometry_conj_supportState hσ
  have hev :
      (fun δ : ℝ => Matrix.relativeEntropy (ρ + δ • 1) (σ + δ • 1)) =ᶠ[𝓝[>] 0]
        fun δ : ℝ => Matrix.relativeEntropy (Wᴴ * ρ * W + δ • 1) (σ₀ + δ • 1) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hpdA :
        (Wᴴ * ρ * W + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)).PosDef := by
      simpa only [add_comm] using
        (Matrix.PosDef.one.smul hδ).add_posSemidef (hρ.conjTranspose_mul_mul_same W)
    have hpd₀ :
        (σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)).PosDef := by
      simpa only [add_comm] using (Matrix.PosDef.one.smul hδ).add_posSemidef hσ₀.posSemidef
    have hρ_split :
        W * (Wᴴ * ρ * W + δ • 1) * Wᴴ + δ • (1 - W * Wᴴ) = ρ + δ • 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hρ_eq, add_assoc, ← smul_add, add_sub_cancel]
    have hσ_split :
        W * (σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)) * Wᴴ +
          δ • (1 - W * Wᴴ) = σ + δ • 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hσ_base, add_assoc, ← smul_add, add_sub_cancel]
    rw [← hρ_split, ← hσ_split]
    exact relativeEntropy_isometry_block hW hpdA hpd₀ hδ
  refine Tendsto.congr' hev.symm ?_
  have hbase :
      Matrix.relativeEntropy ρ σ = Matrix.relativeEntropy (Wᴴ * ρ * W) σ₀ := by
    have h0 := relativeEntropy_conj_of_conjTranspose_mul_self hW (Wᴴ * ρ * W) σ₀
    rwa [hρ_eq, hσ_base] at h0
  rw [hbase]
  have hev_eq :
      (fun δ : ℝ => Matrix.relativeEntropy (Wᴴ * ρ * W + δ • 1) (σ₀ + δ • 1)) =ᶠ[𝓝[>] 0]
        fun δ : ℝ =>
          ((-(Wᴴ * ρ * W + δ • 1).vonNeumannEntropy -
            RCLike.re ((Wᴴ * ρ * W + δ • 1) * cfc Real.log (σ₀ + δ • 1)).trace : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hA_psd :
        (Wᴴ * ρ * W +
          δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)).PosSemidef :=
      (hρ.conjTranspose_mul_mul_same W).add (Matrix.PosDef.one.smul hδ).posSemidef
    have hpd₀ :
        (σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)).PosDef := by
      simpa only [add_comm] using (Matrix.PosDef.one.smul hδ).add_posSemidef hσ₀.posSemidef
    exact hA_psd.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub (by
      rw [LinearMap.ker_eq_bot.mpr hpd₀.mulVec_injective]; exact bot_le)
  refine Tendsto.congr' hev_eq.symm ?_
  rw [(hρ.conjTranspose_mul_mul_same W).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub (by
    rw [LinearMap.ker_eq_bot.mpr hσ₀.mulVec_injective]; exact bot_le)]
  have hcurveA :
      Tendsto
        (fun δ : ℝ =>
          Wᴴ * ρ * W + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ))
        (𝓝[>] 0) (𝓝 (Wᴴ * ρ * W)) := by
    have hc0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hsmul :
        Tendsto (fun δ : ℝ => δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ))
          (𝓝[>] 0) (𝓝 0) := by
      simpa using hc0.smul
        (tendsto_const_nhds (x := (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)))
    simpa using (tendsto_const_nhds (x := Wᴴ * ρ * W)).add hsmul
  have hwithinA :
      Tendsto
        (fun δ : ℝ =>
          Wᴴ * ρ * W + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ))
        (𝓝[>] 0) (𝓝[{A | A.IsHermitian}] (Wᴴ * ρ * W)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcurveA
      (Eventually.of_forall fun δ => by
        refine (hρ.conjTranspose_mul_mul_same W).isHermitian.add ?_
        rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one])
  have hS_tendsto :
      Tendsto (fun δ : ℝ =>
          (Wᴴ * ρ * W +
            δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)).vonNeumannEntropy)
        (𝓝[>] 0) (𝓝 (Wᴴ * ρ * W).vonNeumannEntropy) :=
    (continuousOn_vonNeumannEntropy (Wᴴ * ρ * W)
      (hρ.conjTranspose_mul_mul_same W).isHermitian).tendsto.comp hwithinA
  have hcurveB :
      Tendsto (fun δ : ℝ => σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ))
        (𝓝[>] 0) (𝓝 σ₀) := by
    have hc0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hsmul :
        Tendsto (fun δ : ℝ => δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ))
          (𝓝[>] 0) (𝓝 0) := by
      simpa using hc0.smul
        (tendsto_const_nhds (x := (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)))
    simpa using (tendsto_const_nhds (x := σ₀)).add hsmul
  have hwithinB :
      Tendsto (fun δ : ℝ => σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ))
        (𝓝[>] 0) (𝓝[{P | P.PosDef}] σ₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcurveB
      (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) =>
        show (σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)).PosDef from
          by simpa only [add_comm] using (Matrix.PosDef.one.smul hδ).add_posSemidef hσ₀.posSemidef)
  have hlogB :
      Tendsto (fun δ : ℝ =>
          cfc Real.log (σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)))
        (𝓝[>] 0) (𝓝 (cfc Real.log σ₀)) :=
    ((Matrix.contDiffOn_cfc_log (k := ⊤)).continuousOn σ₀ hσ₀).tendsto.comp hwithinB
  have htr_cont :
      Continuous fun X : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ => X.trace :=
    continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i
  have htr_tendsto :
      Tendsto (fun δ : ℝ =>
          RCLike.re ((Wᴴ * ρ * W + δ • 1) * cfc Real.log (σ₀ + δ • 1)).trace)
        (𝓝[>] 0) (𝓝 (RCLike.re ((Wᴴ * ρ * W) * cfc Real.log σ₀).trace)) :=
    (RCLike.continuous_re.comp htr_cont).continuousAt.tendsto.comp (hcurveA.mul hlogB)
  exact continuous_coe_real_ereal.continuousAt.tendsto.comp (hS_tendsto.neg.sub htr_tendsto)

/-- **Joint convexity of Umegaki relative entropy** on arbitrary positive semidefinite matrices:
`D(a ρ₁ + b ρ₂ ‖ a σ₁ + b σ₂) ≤ a D(ρ₁ ‖ σ₁) + b D(ρ₂ ‖ σ₂)`. -/
theorem jointConvex_relativeEntropy {m : Type*} [Fintype m] [DecidableEq m]
    {ρ₁ ρ₂ σ₁ σ₂ : Matrix m m ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Matrix.relativeEntropy (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) ≤
      (a : EReal) * Matrix.relativeEntropy ρ₁ σ₁ + (b : EReal) * Matrix.relativeEntropy ρ₂ σ₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  by_cases hker₁ : LinearMap.ker σ₁.mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin
  · by_cases hker₂ : LinearMap.ker σ₂.mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin
    · have hker_comb :
          LinearMap.ker (a • σ₁ + b • σ₂).mulVecLin ≤
            LinearMap.ker (a • ρ₁ + b • ρ₂).mulVecLin := by
        intro v hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec] at hv ⊢
        have hre :
            a * RCLike.re (star v ⬝ᵥ (σ₁ *ᵥ v)) + b * RCLike.re (star v ⬝ᵥ (σ₂ *ᵥ v)) = 0 := by
          have h0 := congrArg (fun w : m → ℂ => RCLike.re (star v ⬝ᵥ w)) hv
          simpa [dotProduct_add, dotProduct_smul, map_add, RCLike.smul_re] using h0
        have h1_nn : 0 ≤ a * RCLike.re (star v ⬝ᵥ (σ₁ *ᵥ v)) :=
          mul_nonneg ha_pos.le (RCLike.nonneg_iff.mp (hσ₁.dotProduct_mulVec_nonneg v)).1
        have h2_nn : 0 ≤ b * RCLike.re (star v ⬝ᵥ (σ₂ *ᵥ v)) :=
          mul_nonneg hb_pos.le (RCLike.nonneg_iff.mp (hσ₂.dotProduct_mulVec_nonneg v)).1
        have h1_0 : RCLike.re (star v ⬝ᵥ (σ₁ *ᵥ v)) = 0 :=
          (mul_eq_zero.mp (by linarith)).resolve_left ha_pos.ne'
        have h2_0 : RCLike.re (star v ⬝ᵥ (σ₂ *ᵥ v)) = 0 :=
          (mul_eq_zero.mp (by linarith)).resolve_left hb_pos.ne'
        have hv1 : σ₁ *ᵥ v = 0 := posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero hσ₁ h1_0
        have hv2 : σ₂ *ᵥ v = 0 := posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero hσ₂ h2_0
        have hr1 : ρ₁ *ᵥ v = 0 := hker₁ hv1
        have hr2 : ρ₂ *ᵥ v = 0 := hker₂ hv2
        rw [hr1, hr2, smul_zero, smul_zero, add_zero]
      have hρ_comb : (a • ρ₁ + b • ρ₂).PosSemidef :=
        (hρ₁.smul ha_pos.le).add (hρ₂.smul hb_pos.le)
      have hσ_comb : (a • σ₁ + b • σ₂).PosSemidef :=
        (hσ₁.smul ha_pos.le).add (hσ₂.smul hb_pos.le)
      have ht_lhs := relativeEntropy_add_smul_one_both_tendsto hρ_comb hσ_comb hker_comb
      have ht_1 := relativeEntropy_add_smul_one_both_tendsto hρ₁ hσ₁ hker₁
      have ht_2 := relativeEntropy_add_smul_one_both_tendsto hρ₂ hσ₂ hker₂
      have h1_coe :
          ((Matrix.relativeEntropy ρ₁ σ₁).toReal : EReal) = Matrix.relativeEntropy ρ₁ σ₁ := by
        rw [hρ₁.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₁, EReal.toReal_coe]
      have h2_coe :
          ((Matrix.relativeEntropy ρ₂ σ₂).toReal : EReal) = Matrix.relativeEntropy ρ₂ σ₂ := by
        rw [hρ₂.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₂, EReal.toReal_coe]
      have ht_1_real :
          Tendsto (fun δ : ℝ => (Matrix.relativeEntropy (ρ₁ + δ • 1) (σ₁ + δ • 1)).toReal)
            (𝓝[>] 0) (𝓝 (Matrix.relativeEntropy ρ₁ σ₁).toReal) :=
        (EReal.tendsto_toReal
          (by
            rw [hρ₁.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₁]
            exact EReal.coe_ne_top _)
          (by
            rw [hρ₁.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₁]
            exact EReal.coe_ne_bot _)).comp ht_1
      have ht_2_real :
          Tendsto (fun δ : ℝ => (Matrix.relativeEntropy (ρ₂ + δ • 1) (σ₂ + δ • 1)).toReal)
            (𝓝[>] 0) (𝓝 (Matrix.relativeEntropy ρ₂ σ₂).toReal) :=
        (EReal.tendsto_toReal
          (by
            rw [hρ₂.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₂]
            exact EReal.coe_ne_top _)
          (by
            rw [hρ₂.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₂]
            exact EReal.coe_ne_bot _)).comp ht_2
      have ht_rhs :
          Tendsto
            (fun δ : ℝ =>
              ((a * (Matrix.relativeEntropy (ρ₁ + δ • 1) (σ₁ + δ • 1)).toReal +
                b * (Matrix.relativeEntropy (ρ₂ + δ • 1) (σ₂ + δ • 1)).toReal : ℝ) : EReal))
            (𝓝[>] 0)
            (𝓝 ((a : EReal) * Matrix.relativeEntropy ρ₁ σ₁ +
              (b : EReal) * Matrix.relativeEntropy ρ₂ σ₂)) := by
        have hlim_eq :
            ((a * (Matrix.relativeEntropy ρ₁ σ₁).toReal +
              b * (Matrix.relativeEntropy ρ₂ σ₂).toReal : ℝ) : EReal) =
              (a : EReal) * Matrix.relativeEntropy ρ₁ σ₁ +
                (b : EReal) * Matrix.relativeEntropy ρ₂ σ₂ := by
          rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, h1_coe, h2_coe]
        rw [← hlim_eq]
        exact continuous_coe_real_ereal.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul ht_1_real).add (tendsto_const_nhds.mul ht_2_real))
      refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hρ₁δ : (ρ₁ + δ • (1 : Matrix m m ℂ)).PosDef := by
        simpa only [add_comm] using (Matrix.PosDef.one.smul hδ).add_posSemidef hρ₁
      have hρ₂δ : (ρ₂ + δ • (1 : Matrix m m ℂ)).PosDef := by
        simpa only [add_comm] using (Matrix.PosDef.one.smul hδ).add_posSemidef hρ₂
      have hσ₁δ : (σ₁ + δ • (1 : Matrix m m ℂ)).PosDef := by
        simpa only [add_comm] using (Matrix.PosDef.one.smul hδ).add_posSemidef hσ₁
      have hσ₂δ : (σ₂ + δ • (1 : Matrix m m ℂ)).PosDef := by
        simpa only [add_comm] using (Matrix.PosDef.one.smul hδ).add_posSemidef hσ₂
      have hcomb_ρ :
          a • (ρ₁ + δ • (1 : Matrix m m ℂ)) + b • (ρ₂ + δ • (1 : Matrix m m ℂ)) =
            (a • ρ₁ + b • ρ₂) + δ • 1 := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      have hcomb_σ :
          a • (σ₁ + δ • (1 : Matrix m m ℂ)) + b • (σ₂ + δ • (1 : Matrix m m ℂ)) =
            (a • σ₁ + b • σ₂) + δ • 1 := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      rw [← hcomb_ρ, ← hcomb_σ]
      have hjc_pd :=
        Matrix.jointConvex_relativeEntropy_posDef hρ₁δ hρ₂δ hσ₁δ hσ₂δ ha_pos.le hb_pos.le hab
      refine hjc_pd.trans_eq ?_
      have heq1 :
          ((Matrix.relativeEntropy (ρ₁ + δ • 1) (σ₁ + δ • 1)).toReal : EReal) =
            Matrix.relativeEntropy (ρ₁ + δ • 1) (σ₁ + δ • 1) := by
        rw [Matrix.relativeEntropy_of_posDef hσ₁δ, EReal.toReal_coe]
      have heq2 :
          ((Matrix.relativeEntropy (ρ₂ + δ • 1) (σ₂ + δ • 1)).toReal : EReal) =
            Matrix.relativeEntropy (ρ₂ + δ • 1) (σ₂ + δ • 1) := by
        rw [Matrix.relativeEntropy_of_posDef hσ₂δ, EReal.toReal_coe]
      rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, heq1, heq2]
    · rw [Matrix.relativeEntropy_of_not_ker_le hker₂,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr hb_pos)]
      have hne_bot : (a : EReal) * Matrix.relativeEntropy ρ₁ σ₁ ≠ ⊥ := by
        intro hbot
        have h1_ge := hρ₁.re_trace_sub_trace_le_relativeEntropy hσ₁
        have hmul_ge :
            (a : EReal) * ((RCLike.re (ρ₁.trace - σ₁.trace) : ℝ) : EReal) ≤
              (a : EReal) * Matrix.relativeEntropy ρ₁ σ₁ :=
          mul_le_mul_of_nonneg_left h1_ge (EReal.coe_nonneg.mpr ha_pos.le)
        rw [hbot, ← EReal.coe_mul] at hmul_ge
        exact not_le_of_gt (EReal.bot_lt_coe _) hmul_ge
      rw [EReal.add_top_of_ne_bot hne_bot]
      exact le_top
  · rw [Matrix.relativeEntropy_of_not_ker_le hker₁, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha_pos)]
    have hne_bot : (b : EReal) * Matrix.relativeEntropy ρ₂ σ₂ ≠ ⊥ := by
      intro hbot
      have h2_ge := hρ₂.re_trace_sub_trace_le_relativeEntropy hσ₂
      have hmul_ge :
          (b : EReal) * ((RCLike.re (ρ₂.trace - σ₂.trace) : ℝ) : EReal) ≤
            (b : EReal) * Matrix.relativeEntropy ρ₂ σ₂ :=
        mul_le_mul_of_nonneg_left h2_ge (EReal.coe_nonneg.mpr hb_pos.le)
      rw [hbot, ← EReal.coe_mul] at hmul_ge
      exact not_le_of_gt (EReal.bot_lt_coe _) hmul_ge
    rw [EReal.top_add_of_ne_bot hne_bot]
    exact le_top

/-! ### Relative-Entropy Distance Infimum and Its Properties -/

/-- Relative-entropy distance infimum `inf_{σ ∈ S} D(ρ ‖ σ)` in `ℝ`. -/
def relEntInf {m : Type*} [Fintype m] [DecidableEq m]
    (S : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) : ℝ :=
  sInf {d : ℝ | ∃ σ ∈ S, Matrix.relativeEntropy ρ σ = (d : EReal)}

/-- Definitional expansion of `relEntInf`. -/
theorem relEntInf_def {m : Type*} [Fintype m] [DecidableEq m]
    (S : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) :
    relEntInf S ρ = sInf {d : ℝ | ∃ σ ∈ S, Matrix.relativeEntropy ρ σ = (d : EReal)} := rfl

/-- Upper bound `relEntInf S ρ ≤ d` whenever `σ ∈ S` satisfies `Matrix.relativeEntropy ρ σ = d`. -/
theorem relEntInf_le_of_mem {m : Type*} [Fintype m] [DecidableEq m]
    {S : Set (Matrix m m ℂ)}
    (hS_sub : S ⊆ {σ : Matrix m m ℂ | σ.IsDensityMatrix})
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    {σ : Matrix m m ℂ} (hσ : σ ∈ S) {d : ℝ}
    (hd : Matrix.relativeEntropy ρ σ = (d : EReal)) :
    relEntInf S ρ ≤ d := by
  refine csInf_le ⟨0, ?_⟩ ⟨σ, hσ, hd⟩
  rintro r ⟨τ, hτ, hr⟩
  have hnn := hρ.relativeEntropy_nonneg (hS_sub hτ)
  rw [hr, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnn
  exact hnn

/-- On any compact set `S` of density matrices containing at least one state of finite relative
entropy with respect to `ρ`, `relEntInf S ρ` is attained at some `σ* ∈ S` and is nonnegative. -/
theorem exists_isLeast_relEntInf {m : Type*} [Fintype m] [DecidableEq m]
    {S : Set (Matrix m m ℂ)} (hS_comp : IsCompact S)
    (hS_sub : S ⊆ {σ : Matrix m m ℂ | σ.IsDensityMatrix})
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (hfin : ∃ σ₀ ∈ S, ∃ d₀ : ℝ, Matrix.relativeEntropy ρ σ₀ = (d₀ : EReal)) :
    0 ≤ relEntInf S ρ ∧
      ∃ σ_star ∈ S, Matrix.relativeEntropy ρ σ_star = (relEntInf S ρ : EReal) := by
  have hS_ne : S.Nonempty := let ⟨σ₀, hσ₀, _⟩ := hfin; ⟨σ₀, hσ₀⟩
  have hS_psd : S ⊆ {σ : Matrix m m ℂ | σ.PosSemidef} := fun σ hσ => (hS_sub hσ).posSemidef
  have hlsc : LowerSemicontinuousOn (fun σ => Matrix.relativeEntropy ρ σ) S :=
    (lowerSemicontinuousOn_relativeEntropy hρ.posSemidef).mono hS_psd
  obtain ⟨σ_star, hσ_star, hminOn⟩ := hlsc.exists_isMinOn hS_ne hS_comp
  obtain ⟨σ₀, hσ₀, d₀, hd₀⟩ := hfin
  have hle_d₀ : Matrix.relativeEntropy ρ σ_star ≤ (d₀ : EReal) := by
    rw [← hd₀]
    exact hminOn hσ₀
  have hge_0 : (0 : EReal) ≤ Matrix.relativeEntropy ρ σ_star :=
    hρ.relativeEntropy_nonneg (hS_sub hσ_star)
  have hne_top : Matrix.relativeEntropy ρ σ_star ≠ ⊤ := fun h => by
    rw [h] at hle_d₀; exact not_lt_of_ge hle_d₀ (EReal.coe_lt_top d₀)
  have hne_bot : Matrix.relativeEntropy ρ σ_star ≠ ⊥ := fun h => by
    rw [h] at hge_0; exact not_lt_of_ge hge_0 (EReal.bot_lt_coe 0)
  set d_star : ℝ := (Matrix.relativeEntropy ρ σ_star).toReal
  have hd_star : Matrix.relativeEntropy ρ σ_star = (d_star : EReal) :=
    (EReal.coe_toReal hne_top hne_bot).symm
  have hd_star_nn : 0 ≤ d_star := by
    rw [hd_star, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hge_0
    exact hge_0
  let Dset := {d : ℝ | ∃ σ ∈ S, Matrix.relativeEntropy ρ σ = (d : EReal)}
  have hD_bdd : BddBelow Dset := by
    refine ⟨0, ?_⟩
    rintro d ⟨σ, hσ, hd⟩
    have hnn := hρ.relativeEntropy_nonneg (hS_sub hσ)
    rw [hd, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnn
    exact hnn
  have hD_least : IsLeast Dset d_star := by
    refine ⟨⟨σ_star, hσ_star, hd_star⟩, ?_⟩
    rintro d ⟨σ, hσ, hd⟩
    have hle : Matrix.relativeEntropy ρ σ_star ≤ Matrix.relativeEntropy ρ σ := hminOn hσ
    rw [hd_star, hd, EReal.coe_le_coe_iff] at hle
    exact hle
  have hinf_eq : relEntInf S ρ = d_star := hD_least.csInf_eq
  rw [hinf_eq]
  exact ⟨hd_star_nn, σ_star, hσ_star, hd_star⟩

/-- Faithfulness of `relEntInf`: on a compact set `S` of density matrices containing a
finite-divergence state, `relEntInf S ρ = 0 ↔ ρ ∈ S`. -/
theorem relEntInf_eq_zero_iff {m : Type*} [Fintype m] [DecidableEq m]
    {S : Set (Matrix m m ℂ)} (hS_comp : IsCompact S)
    (hS_sub : S ⊆ {σ : Matrix m m ℂ | σ.IsDensityMatrix})
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (hfin : ∃ σ₀ ∈ S, ∃ d₀ : ℝ, Matrix.relativeEntropy ρ σ₀ = (d₀ : EReal)) :
    relEntInf S ρ = 0 ↔ ρ ∈ S := by
  constructor
  · intro h0
    obtain ⟨_, σ_star, hσ_star, hmin⟩ := exists_isLeast_relEntInf hS_comp hS_sub hρ hfin
    rw [h0, EReal.coe_zero] at hmin
    have heq := (relativeEntropy_eq_zero_iff hρ (hS_sub hσ_star)).mp hmin
    rwa [heq]
  · intro hρS
    obtain ⟨hnn, _⟩ := exists_isLeast_relEntInf hS_comp hS_sub hρ hfin
    have hle : relEntInf S ρ ≤ 0 :=
      relEntInf_le_of_mem hS_sub hρ hρS (by rw [Matrix.relativeEntropy_self, EReal.coe_zero])
    exact le_antisymm hle hnn

/-- Antitonicity of `relEntInf` in the reference state set: if `S₁ ⊆ S₂`, then
`relEntInf S₂ ρ ≤ relEntInf S₁ ρ`. -/
theorem relEntInf_mono_set {m : Type*} [Fintype m] [DecidableEq m]
    {S₁ S₂ : Set (Matrix m m ℂ)} (hsub : S₁ ⊆ S₂)
    (hS₂_sub : S₂ ⊆ {σ : Matrix m m ℂ | σ.IsDensityMatrix})
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (hfin₁ : ∃ σ₀ ∈ S₁, ∃ d₀ : ℝ, Matrix.relativeEntropy ρ σ₀ = (d₀ : EReal)) :
    relEntInf S₂ ρ ≤ relEntInf S₁ ρ := by
  obtain ⟨σ₀, hσ₀, d₀, hd₀⟩ := hfin₁
  refine csInf_le_csInf ⟨0, ?_⟩ ⟨d₀, σ₀, hσ₀, hd₀⟩ ?_
  · rintro r ⟨τ, hτ, hr⟩
    have hnn := hρ.relativeEntropy_nonneg (hS₂_sub hτ)
    rw [hr, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnn
    exact hnn
  · rintro r ⟨τ, hτ, hr⟩
    exact ⟨τ, hsub hτ, hr⟩

/-- Monotonicity of `relEntInf` under a quantum channel `Φ` mapping `S₁` into `S₂`:
`relEntInf S₂ (Φ ρ) ≤ relEntInf S₁ ρ`. -/
theorem relEntInf_channel_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {S₁ : Set (Matrix m m ℂ)} {S₂ : Set (Matrix n n ℂ)}
    (hS₁_comp : IsCompact S₁)
    (hS₁_sub : S₁ ⊆ {σ : Matrix m m ℂ | σ.IsDensityMatrix})
    (hS₂_sub : S₂ ⊆ {σ : Matrix n n ℂ | σ.IsDensityMatrix})
    {Φ : QuantumChannel m n} (hΦ_maps : Set.MapsTo Φ S₁ S₂)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (hfin₁ : ∃ σ₀ ∈ S₁, ∃ d₀ : ℝ, Matrix.relativeEntropy ρ σ₀ = (d₀ : EReal)) :
    relEntInf S₂ (Φ ρ) ≤ relEntInf S₁ ρ := by
  obtain ⟨_, σ_star, hσ_star, hmin⟩ := exists_isLeast_relEntInf hS₁_comp hS₁_sub hρ hfin₁
  have hdp := relativeEntropy_channel_le Φ hρ.posSemidef (hS₁_sub hσ_star).posSemidef
  rw [hmin] at hdp
  have hΦρ : (Φ ρ).IsDensityMatrix := Φ.isDensityMatrix_map hρ
  have hΦσ : (Φ σ_star).IsDensityMatrix := Φ.isDensityMatrix_map (hS₁_sub hσ_star)
  have hge_0 : (0 : EReal) ≤ Matrix.relativeEntropy (Φ ρ) (Φ σ_star) :=
    hΦρ.relativeEntropy_nonneg hΦσ
  have hne_top : Matrix.relativeEntropy (Φ ρ) (Φ σ_star) ≠ ⊤ := fun h => by
    rw [h] at hdp; exact not_lt_of_ge hdp (EReal.coe_lt_top _)
  have hne_bot : Matrix.relativeEntropy (Φ ρ) (Φ σ_star) ≠ ⊥ := fun h => by
    rw [h] at hge_0; exact not_lt_of_ge hge_0 (EReal.bot_lt_coe 0)
  have hd' :
      Matrix.relativeEntropy (Φ ρ) (Φ σ_star) =
        ((Matrix.relativeEntropy (Φ ρ) (Φ σ_star)).toReal : EReal) :=
    (EReal.coe_toReal hne_top hne_bot).symm
  rw [hd', EReal.coe_le_coe_iff] at hdp
  exact (relEntInf_le_of_mem hS₂_sub hΦρ (hΦ_maps hσ_star) hd').trans hdp

/-- Convexity of `ρ ↦ relEntInf S ρ` on density matrices whenever `S` is convex, compact, and
contains a finite-divergence state for every density matrix (e.g. a full-rank state). -/
theorem convexOn_relEntInf {m : Type*} [Fintype m] [DecidableEq m]
    {S : Set (Matrix m m ℂ)} (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ {σ : Matrix m m ℂ | σ.IsDensityMatrix})
    (hfull : ∀ ρ : Matrix m m ℂ, ρ.IsDensityMatrix →
      ∃ σ₀ ∈ S, ∃ d₀ : ℝ, Matrix.relativeEntropy ρ σ₀ = (d₀ : EReal)) :
    ConvexOn ℝ {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} (relEntInf S) := by
  refine ⟨Matrix.convex_setOf_isDensityMatrix, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab => ?_⟩
  obtain ⟨_, σ₁, hσ₁, hmin₁⟩ := exists_isLeast_relEntInf hS_comp hS_sub hρ₁ (hfull ρ₁ hρ₁)
  obtain ⟨_, σ₂, hσ₂, hmin₂⟩ := exists_isLeast_relEntInf hS_comp hS_sub hρ₂ (hfull ρ₂ hρ₂)
  have hjc := jointConvex_relativeEntropy hρ₁.posSemidef hρ₂.posSemidef
    (hS_sub hσ₁).posSemidef (hS_sub hσ₂).posSemidef ha hb hab
  rw [hmin₁, hmin₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hjc
  have hρ_comb : (a • ρ₁ + b • ρ₂).IsDensityMatrix :=
    Matrix.convex_setOf_isDensityMatrix hρ₁ hρ₂ ha hb hab
  have hσ_comb : (a • σ₁ + b • σ₂).IsDensityMatrix :=
    Matrix.convex_setOf_isDensityMatrix (hS_sub hσ₁) (hS_sub hσ₂) ha hb hab
  have hge_0 : (0 : EReal) ≤ Matrix.relativeEntropy (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) :=
    hρ_comb.relativeEntropy_nonneg hσ_comb
  have hne_top : Matrix.relativeEntropy (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) ≠ ⊤ := fun h => by
    rw [h] at hjc; exact not_lt_of_ge hjc (EReal.coe_lt_top _)
  have hne_bot : Matrix.relativeEntropy (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) ≠ ⊥ := fun h => by
    rw [h] at hge_0; exact not_lt_of_ge hge_0 (EReal.bot_lt_coe 0)
  have hd' :
      Matrix.relativeEntropy (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) =
        ((Matrix.relativeEntropy (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂)).toReal : EReal) :=
    (EReal.coe_toReal hne_top hne_bot).symm
  rw [hd', EReal.coe_le_coe_iff] at hjc
  exact (relEntInf_le_of_mem hS_sub hρ_comb (hS_conv hσ₁ hσ₂ ha hb hab) hd').trans hjc

private lemma ereal_coe_mul_add_of_pos {W : ℝ} (hW : 0 < W) {x y : EReal}
    (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    (W : EReal) * (x + y) = (W : EReal) * x + (W : EReal) * y := by
  cases x using EReal.rec with
  | bot => exact absurd rfl hx
  | top =>
    cases y using EReal.rec with
    | bot => exact absurd rfl hy
    | top =>
      rw [EReal.top_add_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hW), EReal.top_add_top]
    | coe r =>
      rw [EReal.top_add_coe, EReal.mul_top_of_pos (EReal.coe_pos.mpr hW), ← EReal.coe_mul,
        EReal.top_add_coe]
  | coe r₁ =>
    cases y using EReal.rec with
    | bot => exact absurd rfl hy
    | top =>
      rw [EReal.coe_add_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hW), ← EReal.coe_mul,
        EReal.coe_add_top]
    | coe r₂ =>
      rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        mul_add]

/-- Finite convex-combination joint convexity of Umegaki relative entropy on positive
semidefinite matrices. -/
theorem jointConvex_relativeEntropy_finset {ι m : Type*} [Fintype m] [DecidableEq m]
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : (∑ i ∈ s, w i) = 1)
    {ρ σ : ι → Matrix m m ℂ} (hρ : ∀ i ∈ s, (ρ i).PosSemidef) (hσ : ∀ i ∈ s, (σ i).PosSemidef) :
    Matrix.relativeEntropy (∑ i ∈ s, w i • ρ i) (∑ i ∈ s, w i • σ i) ≤
      ∑ i ∈ s, (w i : EReal) * Matrix.relativeEntropy (ρ i) (σ i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hsum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    rw [Finset.sum_insert ha] at hsum
    set W : ℝ := ∑ i ∈ s, w i
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    rcases hW_nn.eq_or_lt with hW0 | hW_pos
    · have hzero : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi => hw i (Finset.mem_insert_of_mem hi)).mp
          hW0.symm
      have hwa1 : w a = 1 := by linarith
      have hA0 : ∑ i ∈ s, w i • ρ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      have hB0 : ∑ i ∈ s, w i • σ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      have hE0 : ∑ i ∈ s, (w i : EReal) * Matrix.relativeEntropy (ρ i) (σ i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, EReal.coe_zero, zero_mul]
      rw [hA0, hB0, hE0, add_zero, add_zero, add_zero, hwa1, one_smul, one_smul,
        EReal.coe_one, one_mul]
    · let w' : ι → ℝ := fun i => W⁻¹ * w i
      have hw' : ∀ i ∈ s, 0 ≤ w' i := fun i hi =>
        mul_nonneg (inv_nonneg.mpr hW_nn) (hw i (Finset.mem_insert_of_mem hi))
      have hsum' : (∑ i ∈ s, w' i) = 1 := by
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ hW_pos.ne'
      let ρbar : Matrix m m ℂ := ∑ i ∈ s, w' i • ρ i
      let σbar : Matrix m m ℂ := ∑ i ∈ s, w' i • σ i
      have hρbar : ρbar.PosSemidef :=
        Matrix.posSemidef_sum s fun i hi =>
          (hρ i (Finset.mem_insert_of_mem hi)).smul (hw' i hi)
      have hσbar : σbar.PosSemidef :=
        Matrix.posSemidef_sum s fun i hi =>
          (hσ i (Finset.mem_insert_of_mem hi)).smul (hw' i hi)
      have hWA : ∑ i ∈ s, w i • ρ i = W • ρbar := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_inv_cancel_left₀ hW_pos.ne']
      have hWB : ∑ i ∈ s, w i • σ i = W • σbar := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_inv_cancel_left₀ hW_pos.ne']
      rw [hWA, hWB]
      refine (jointConvex_relativeEntropy (hρ a (Finset.mem_insert_self a s)) hρbar
        (hσ a (Finset.mem_insert_self a s)) hσbar hwa hW_nn hsum).trans ?_
      refine add_le_add_right ?_ _
      have hih := ih hw' hsum' (fun i hi => hρ i (Finset.mem_insert_of_mem hi))
        (fun i hi => hσ i (Finset.mem_insert_of_mem hi))
      have hmul_sum :
          (W : EReal) * ∑ i ∈ s, (w' i : EReal) * Matrix.relativeEntropy (ρ i) (σ i) =
            ∑ i ∈ s, (w i : EReal) * Matrix.relativeEntropy (ρ i) (σ i) := by
        have hdist :
            ∀ (t : Finset ι) (f : ι → EReal),
              (∀ i ∈ t, f i ≠ ⊥) → (W : EReal) * ∑ i ∈ t, f i = ∑ i ∈ t, (W : EReal) * f i := by
          intro t f hf
          induction t using Finset.induction_on with
          | empty => simp
          | @insert b u hb iht =>
            rw [Finset.sum_insert hb, Finset.sum_insert hb]
            have hsum_ne_bot : (∑ i ∈ u, f i) ≠ ⊥ := by
              intro hbot
              have hmem : ∃ i ∈ u, f i = ⊥ := by
                clear hb iht hf
                induction u using Finset.induction_on with
                | empty => simp at hbot
                | @insert c v hc ihv =>
                  rw [Finset.sum_insert hc] at hbot
                  rcases EReal.add_eq_bot_iff.mp hbot with h1 | h2
                  · exact ⟨c, Finset.mem_insert_self c v, h1⟩
                  · obtain ⟨i, hi, hfi⟩ := ihv h2
                    exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
              obtain ⟨i, hi, hfi⟩ := hmem
              exact hf i (Finset.mem_insert_of_mem hi) hfi
            rw [ereal_coe_mul_add_of_pos hW_pos (hf b (Finset.mem_insert_self b u)) hsum_ne_bot,
              iht (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
        have hf_ne_bot (i : ι) (hi : i ∈ s) :
            (w' i : EReal) * Matrix.relativeEntropy (ρ i) (σ i) ≠ ⊥ := by
          intro hbot
          have hge :=
            (hρ i (Finset.mem_insert_of_mem hi)).re_trace_sub_trace_le_relativeEntropy
              (hσ i (Finset.mem_insert_of_mem hi))
          have hmul := mul_le_mul_of_nonneg_left hge (EReal.coe_nonneg.mpr (hw' i hi))
          rw [hbot, ← EReal.coe_mul] at hmul
          exact not_le_of_gt (EReal.bot_lt_coe _) hmul
        rw [hdist s _ hf_ne_bot]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel_left₀ hW_pos.ne']
      calc (W : EReal) * Matrix.relativeEntropy ρbar σbar
          ≤ (W : EReal) * ∑ i ∈ s, (w' i : EReal) * Matrix.relativeEntropy (ρ i) (σ i) :=
            mul_le_mul_of_nonneg_left hih (EReal.coe_nonneg.mpr hW_nn)
        _ = ∑ i ∈ s, (w i : EReal) * Matrix.relativeEntropy (ρ i) (σ i) := hmul_sum

end RelEntDistance

end Papers.arxiv_1906_10798
