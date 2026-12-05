module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Bab Hadiashar, Ashwin Nayak, "On the
   Entanglement Cost of One-Shot Compression", arXiv:1905.02110,
   https://arxiv.org/abs/1905.02110, DOI: https://doi.org/10.22331/q-2020-06-25-286. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_02110.Defs
public import Papers.arxiv_1905_02110.Preliminaries
public import Papers.arxiv_1905_02110.UpperBound
public import Papers.arxiv_1905_02110.EntanglementCost

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Entropic Computations, Proposition A.1, and Main Theorem (Theorem 1.1)

Proves the exact mutual information and max-information of the JRS ensemble, the smooth
max-information lower bound (Proposition A.1), the headline separation
theorem (Theorem 1.1), and a non-degenerate joint-hypothesis witness.

## Main results

* `jrsEnsemble_mutualInformationBits_eq`: `I(A:B)_τ = log₂ k`.
* `jrsEnsemble_maxInformation_eq`: `I_max(A:B)_τ = log₂ k`.
* `prop_A_1_imax_lower_bound`: Proposition A.1,
  `I_max^ζ(A:B)_τ ≥ log₂ k - log₂((3 - 12 ζ) / (1 - 8 ζ))` for `ζ ∈ [0, 1/8)`.
* `thm_1_1_main_result`: Theorem 1.1, combining entropic characterization,
  entanglement-assisted upper bound, and communication+entanglement lower bound.
* `thm_1_1_nonvacuity`: unconditional non-degenerate witness verifying joint satisfiability of all
  hypotheses of Theorem 1.1 and Corollary 3.5.
-/

public section

namespace Papers.arxiv_1905_02110

open Matrix Cslib.Quantum
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Exact Mutual Information and Max-Information of the JRS Ensemble -/

private lemma jrsEnsemble_cqState_apply {k m n : ℕ} (E : JrsEnsemble k m n)
    (p q : Fin (n / k) × Fin k) (a b : Fin m) :
    E.cqState (p, a) (q, b) =
      if p = q then ((1 / (n : ℝ) : ℝ) : ℂ) * E.state p.1 p.2 a b else 0 := by
  rw [E.cqState_eq]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, classicalQuantumState]
  by_cases hpq : p = q
  · subst hpq; simp [Matrix.blockDiagonal_apply, E.uniformPMF_toReal]
  · simp [Matrix.blockDiagonal_apply, hpq]

private lemma jrsEnsemble_conj_state {k m n : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) (t : Fin m) :
    ((E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ * E.state i j *
      (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)) t t =
      if (E.blockEquiv.symm t).1 = j then (((k : ℝ) / (m : ℝ) : ℝ) : ℂ) else 0 := by
  have hUU : (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ *
      (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp (E.basisUnitary i).2
  rw [E.state_eq, E.supportProj_eq, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]
  have hc : (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ *
      ((E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) * E.blockDiagProj j *
        (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ) *
      (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) = E.blockDiagProj j := by
    calc _ = ((E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ *
            (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)) * E.blockDiagProj j *
            ((E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ *
              (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = E.blockDiagProj j := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  rw [hc, E.blockDiagProj_eq, Matrix.diagonal_apply_eq]
  split_ifs <;> simp

/-- The base-2 mutual information `I(A:B)_τ` of the classical-quantum state `τ` of any JRS
ensemble `E : JrsEnsemble k m n` equals `log₂ k`. -/
theorem jrsEnsemble_mutualInformationBits_eq {k m n : ℕ} (E : JrsEnsemble k m n) :
    mutualInformationBits E.cqState = ((Real.logb 2 (k : ℝ) : ℝ) : WithTop ℝ) := by
  rw [mutualInformationBits_eq, E.cqState_eq]
  have hre : Matrix.reindex (Equiv.prodComm (Fin (n / k) × Fin k) (Fin m))
      (Equiv.prodComm (Fin (n / k) × Fin k) (Fin m))
      (Matrix.reindex (Equiv.prodComm (Fin m) (Fin (n / k) × Fin k))
        (Equiv.prodComm (Fin m) (Fin (n / k) × Fin k))
        (classicalQuantumState E.uniformPMF (fun p ↦ E.state p.1 p.2))) =
      classicalQuantumState E.uniformPMF (fun p ↦ E.state p.1 p.2) := by
    ext a b; rfl
  rw [hre, mutualInformation_classicalQuantumState_eq_holevoInformation E.uniformPMF
    (fun p ↦ E.isDensityMatrix_state p.1 p.2)]
  simp only [WithTop.map_coe]
  congr 1
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [mul_div_cancel_left₀ _ hlog2_ne]
  -- Evaluate `holevoInformation E.uniformPMF (fun p ↦ E.state p.1 p.2)`.
  simp only [holevoInformation]
  have havg : ∑ p : Fin (n / k) × Fin k, (E.uniformPMF p).toReal • E.state p.1 p.2 =
      ((m : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    rw [E.avg_state_eq_maximallyMixed]
    simp
  have : Nonempty (Fin m) := ⟨⟨0, E.m_pos⟩⟩
  rw [havg,
    show ((m : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ)) = ((Fintype.card (Fin m) : ℂ)⁻¹ • 1) by simp,
    vonNeumannEntropy_maximallyMixed, Fintype.card_fin]
  have hS_each : ∀ p : Fin (n / k) × Fin k,
      vonNeumannEntropy (E.state p.1 p.2) = Real.logb 2 ((m / k : ℕ) : ℝ) := by
    intro ⟨i, j⟩
    have hUU : (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ *
        (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp (E.basisUnitary i).2
    let D : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.diagonal fun t : Fin m ↦
        (((if (E.blockEquiv.symm t).1 = j then (k : ℝ) / (m : ℝ) else 0) : ℝ) : ℂ)
    have hD_herm : D.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      ext a b
      by_cases hab : a = b
      · subst hab; simp [D]
      · simp [D, hab]
    have hstate_eq : E.state i j =
        (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) * D *
          (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
      rw [E.state_eq, E.supportProj_eq, E.blockDiagProj_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 1; congr 1
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [D, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        split_ifs <;> simp
      · simp [D, hab]
    rw [hstate_eq, vonNeumannEntropy_conj_isometry hUU hD_herm, vonNeumannEntropy_diagonal]
    have hsum : (∑ t : Fin m,
        Real.negMulLog (if (E.blockEquiv.symm t).1 = j then (k : ℝ) / (m : ℝ) else 0)) =
        Real.log ((m / k : ℕ) : ℝ) := by
      rw [← Equiv.sum_comp E.blockEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hkm : ((m / k : ℕ) : ℝ) * ((k : ℝ) / (m : ℝ)) = 1 := by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr E.m_pos.ne'
          have h1 : ((m / k : ℕ) : ℝ) * (k : ℝ) = (m : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel E.k_dvd_m
          rw [mul_div_assoc', h1, div_self hm0]
        have hkm_inv : (k : ℝ) / (m : ℝ) = (((m / k : ℕ) : ℝ))⁻¹ :=
          eq_inv_of_mul_eq_one_right hkm
        simp only [Real.negMulLog, hkm_inv, Real.log_inv]
        have h0 : ((m / k : ℕ) : ℝ) * (-(((m / k : ℕ) : ℝ))⁻¹ * -Real.log ((m / k : ℕ) : ℝ)) =
            (((m / k : ℕ) : ℝ) * (((m / k : ℕ) : ℝ))⁻¹) * Real.log ((m / k : ℕ) : ℝ) := by ring
        rw [h0, ← hkm_inv, hkm, one_mul]
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum, Real.logb]
  have hsum_pmf : (∑ p : Fin (n / k) × Fin k, (E.uniformPMF p).toReal) = 1 := by
    have h := E.uniformPMF.tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun p _ ↦ PMF.apply_ne_top _ p), h, ENNReal.toReal_one]
  simp_rw [hS_each, ← Finset.sum_mul, hsum_pmf, one_mul]
  have hℓ_pos : (0 : ℝ) < ((m / k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd E.m_pos E.k_dvd_m) E.k_pos)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr E.k_pos
  have hm_eq : (m : ℝ) = ((m / k : ℕ) : ℝ) * (k : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel E.k_dvd_m).symm
  rw [hm_eq, Real.logb_mul hℓ_pos.ne' hk_pos.ne']
  ring

/-- The unsmoothed max-information `I_max(A:B)_τ` of the classical-quantum state `τ` of any JRS
ensemble `E : JrsEnsemble k m n` equals `log₂ k`. -/
theorem jrsEnsemble_maxInformation_eq {k m n : ℕ} (E : JrsEnsemble k m n) :
    maxInformation E.cqState = (Real.logb 2 (k : ℝ) : EReal) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr E.k_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr E.m_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr E.n_pos
  have hptr : partialTraceRight E.cqState =
      ((1 / (n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin (n / k) × Fin k) (Fin (n / k) × Fin k) ℂ) := by
    ext p q
    rw [E.cqState_eq]
    simp only [partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      classicalQuantumState, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.blockDiagonal_apply, ↓reduceIte, Matrix.smul_apply,
        E.uniformPMF_toReal, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Complex.real_smul]
      rw [← Finset.mul_sum]
      have htr : (∑ x : Fin m, E.state p.1 p.2 x x) = 1 :=
        (E.isDensityMatrix_state p.1 p.2).trace_eq_one
      rw [htr]
    · simp only [hpq, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.blockDiagonal_apply, hpq]
  have hcq_apply := jrsEnsemble_cqState_apply E
  apply le_antisymm
  · -- Upper bound: choose `σ = (1/m) • I_m`.
    rw [maxInformation_eq]
    let σ : Matrix (Fin m) (Fin m) ℂ := ((1 / (m : ℝ) : ℝ) : ℂ) • 1
    have hσ : IsDensityMatrix σ := by
      refine ⟨Matrix.PosSemidef.one.smul (by exact_mod_cast (by positivity : (0 : ℝ) ≤
        1 / (m : ℝ))), ?_⟩
      simp only [σ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, one_div,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr E.m_pos.ne')
    refine (iInf₂_le σ hσ).trans ?_
    rw [maxRelativeEntropy_eq]
    refine sInf_le ⟨Real.logb 2 (k : ℝ), rfl, ?_⟩
    rw [Matrix.le_iff]
    have h2k : (2 : ℝ) ^ Real.logb 2 (k : ℝ) = (k : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hk_pos
    rw [h2k, hptr]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext ⟨p, a⟩ ⟨q, b⟩
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, σ, hcq_apply]
      by_cases hpq : p = q
      · subst hpq
        have hh : star (E.state p.1 p.2 b a) = E.state p.1 p.2 a b :=
          (E.isDensityMatrix_state p.1 p.2).posSemidef.isHermitian.apply a b
        simp only [↓reduceIte, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, hh]
        by_cases hab : a = b
        · subst hab; simp [mul_comm]
        · simp [hab, Ne.symm hab, mul_comm]
      · simp [hpq, Ne.symm hpq]
    · have hsum : star v ⬝ᵥ ((((k : ℝ) : ℂ) • ((((1 / (n : ℝ) : ℝ) : ℂ) •
            (1 : Matrix (Fin (n / k) × Fin k) (Fin (n / k) × Fin k) ℂ)) ⊗ₖ σ) - E.cqState) *ᵥ v) =
          ∑ p : Fin (n / k) × Fin k,
            star (fun a ↦ v (p, a)) ⬝ᵥ
              ((((k : ℝ) / ((n : ℝ) * (m : ℝ)) : ℝ) : ℂ) • (1 - E.supportProj p.1 p.2)) *ᵥ
              (fun a ↦ v (p, a)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, σ, hcq_apply,
          E.state_eq, smul_eq_mul, Pi.star_apply]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
        · simp only [↓reduceIte, mul_one]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hab : a = b <;> (simp only [hab, ↓reduceIte]; congr 1; push_cast; ring)
        · intro q _ hqp; refine Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hqp]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      rw [hsum]
      refine Finset.sum_nonneg fun p _ ↦ ?_
      have hpsd : ((((k : ℝ) / ((n : ℝ) * (m : ℝ)) : ℝ) : ℂ) •
          (1 - E.supportProj p.1 p.2)).PosSemidef :=
        (E.isMeasurementOp_supportProj p.1 p.2).one_sub_posSemidef.smul
          (by exact_mod_cast (by positivity : (0 : ℝ) ≤ (k : ℝ) / ((n : ℝ) * (m : ℝ))))
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 _
  · -- Lower bound: for every density matrix `σ` and `λ` with `E.cqState ≤ 2^λ • (ρ^A ⊗ σ)`,
    -- summing over the orthonormal basis `B_0` gives `k ≤ 2^λ`.
    rw [maxInformation_eq, le_iInf₂_iff]
    intro σ hσ
    rw [maxRelativeEntropy_eq, le_sInf_iff]
    rintro _ ⟨lam, rfl, hle⟩
    rw [EReal.coe_le_coe_iff]
    rw [hptr, Matrix.le_iff] at hle
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ lam := Real.rpow_pos_of_pos (by norm_num) lam
    let i₀ : Fin (n / k) := ⟨0, Nat.div_pos (Nat.le_of_dvd E.n_pos E.k_dvd_n) E.k_pos⟩
    have hdiag_le : ∀ (j : Fin k) (t : Fin m),
        (E.blockEquiv.symm t).1 = j →
        ((k : ℝ) / ((n : ℝ) * (m : ℝ))) ≤
          ((2 : ℝ) ^ lam / (n : ℝ)) *
            (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
              (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).re := by
      intro j t hjt
      let v : (Fin (n / k) × Fin k) × Fin m → ℂ := fun ⟨p, a⟩ ↦
        if p = (i₀, j) then (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ) a t else 0
      have hv_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hle).2 v
      have hquad : star v ⬝ᵥ
          ((((2 : ℝ) ^ lam : ℝ) : ℂ) •
              ((((1 / (n : ℝ) : ℝ) : ℂ) •
                (1 : Matrix (Fin (n / k) × Fin k) (Fin (n / k) × Fin k) ℂ)) ⊗ₖ σ) -
                  E.cqState) *ᵥ v =
          ((((2 : ℝ) ^ lam / (n : ℝ) : ℝ) : ℂ) *
            ((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
              (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t) -
          (((k : ℝ) / ((n : ℝ) * (m : ℝ)) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, hcq_apply, Pi.star_apply, v]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (i₀, j)]
        · simp only [↓reduceIte]
          have h1 : ∀ a : Fin m,
              star ((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ) a t) *
                ∑ x : (Fin (n / k) × Fin k) × Fin m,
                  ((((2 : ℝ) ^ lam : ℝ) : ℂ) •
                    ((((1 / (n : ℝ) : ℝ) : ℂ) • if (i₀, j) = x.1 then (1 : ℂ) else 0) *
                      σ a x.2) -
                    (if (i₀, j) = x.1 then ((1 / (n : ℝ) : ℝ) : ℂ) * E.state i₀ j a x.2 else 0)) *
                  (if x.1 = (i₀, j) then
                    (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ) x.2 t else 0) =
              star ((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ) a t) *
                ∑ b : Fin m,
                  ((((2 : ℝ) ^ lam / (n : ℝ) : ℝ) : ℂ) * σ a b -
                    ((1 / (n : ℝ) : ℝ) : ℂ) * E.state i₀ j a b) *
                  (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ) b t := by
            intro a; congr 1
            rw [Fintype.sum_prod_type, Finset.sum_eq_single (i₀, j)]
            · simp only [↓reduceIte, smul_eq_mul, mul_one]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              push_cast; ring
            · intro q _ hq; refine Finset.sum_eq_zero fun b _ ↦ by simp [hq]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [h1, Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
          congr 1
          · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
          · have htr_st : (∑ a : Fin m, ∑ b : Fin m,
                star ((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ) a t) *
                  (((1 / (n : ℝ) : ℝ) : ℂ) * E.state i₀ j a b *
                    (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ) b t)) =
                (((k : ℝ) / ((n : ℝ) * (m : ℝ)) : ℝ) : ℂ) := by
              have hconj := jrsEnsemble_conj_state E i₀ j t
              simp only [hjt, ↓reduceIte] at hconj
              have hsum_eq : (∑ a : Fin m, ∑ b : Fin m,
                  star ((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ) a t) *
                    (((1 / (n : ℝ) : ℝ) : ℂ) * E.state i₀ j a b *
                      (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ) b t)) =
                  ((1 / (n : ℝ) : ℝ) : ℂ) *
                    ((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * E.state i₀ j *
                      (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
                  Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
              rw [hsum_eq, hconj]
              push_cast; ring
            exact htr_st
        · intro p _ hp; refine Finset.sum_eq_zero fun a _ ↦ by simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hquad] at hv_nn
      have hre := (RCLike.nonneg_iff.mp hv_nn).1
      simp only [RCLike.re_to_complex, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre
      linarith
    -- Sum `hdiag_le` over all `t : Fin m` (partitioned by `j = (E.blockEquiv.symm t).1`).
    have hsum_le : (m : ℝ) * ((k : ℝ) / ((n : ℝ) * (m : ℝ))) ≤ (2 : ℝ) ^ lam / (n : ℝ) := by
      have htr_U : (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
          (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)).trace).re = 1 := by
        rw [Matrix.trace_mul_cycle,
          show (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ) *
            (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 by
            simpa [Matrix.star_eq_conjTranspose] using
              (Matrix.mem_unitaryGroup_iff).mp (E.basisUnitary i₀).2,
          Matrix.one_mul, hσ.trace_eq_one, Complex.one_re]
      calc (m : ℝ) * ((k : ℝ) / ((n : ℝ) * (m : ℝ)))
          = ∑ _t : Fin m, ((k : ℝ) / ((n : ℝ) * (m : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ t : Fin m, ((2 : ℝ) ^ lam / (n : ℝ)) *
              (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
                (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).re :=
              Finset.sum_le_sum fun t _ ↦ hdiag_le (E.blockEquiv.symm t).1 t rfl
        _ = ((2 : ℝ) ^ lam / (n : ℝ)) *
              (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
                (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)).trace).re := by
              rw [← Finset.mul_sum, Matrix.trace, Complex.re_sum]
              rfl
        _ = (2 : ℝ) ^ lam / (n : ℝ) := by rw [htr_U, mul_one]
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ lam := by
      have h1 : (m : ℝ) * ((k : ℝ) / ((n : ℝ) * (m : ℝ))) = (k : ℝ) / (n : ℝ) := by
        field_simp [hm_pos.ne', hn_pos.ne']
      rw [h1] at hsum_le
      exact (div_le_div_iff_of_pos_right hn_pos).mp hsum_le
    calc Real.logb 2 (k : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ lam) := Real.logb_le_logb_of_le (by norm_num) hk_pos hk_le
      _ = lam := Real.logb_rpow (by norm_num) (by norm_num)

/-! ### Classical Pinching and Proposition A.1 -/

/-- Classical pinching channel on the classical register `ι` of a bipartite state on `ι × κ`:
zeroes out all off-diagonal blocks `p.1 ≠ q.1`. -/
private def classicalPinch {ι κ : Type*} [DecidableEq ι] (ω : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then ω p q else 0

private lemma classicalPinch_posSemidef {ι κ : Type*} [Finite ι] [DecidableEq ι] [Finite κ]
    {ω : Matrix (ι × κ) (ι × κ) ℂ} (hω : ω.PosSemidef) :
    (classicalPinch ω).PosSemidef := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext p q
    simp only [classicalPinch, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : p.1 = q.1
    · have hh := hω.isHermitian.apply p q
      simpa [h, eq_comm, Matrix.conjTranspose_apply] using hh
    · simp [h, Ne.symm h]
  · have hsum : star v ⬝ᵥ (classicalPinch ω *ᵥ v) =
        ∑ x : ι, star (fun p : ι × κ ↦ if p.1 = x then v p else 0) ⬝ᵥ
          ω *ᵥ (fun p : ι × κ ↦ if p.1 = x then v p else 0) := by
      simp only [dotProduct, Matrix.mulVec, classicalPinch, Matrix.of_apply,
        Fintype.sum_prod_type, Pi.star_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; refine Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hy]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro y _ hy; refine Finset.sum_eq_zero fun a _ ↦ by simp [hy]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hsum]
    exact Finset.sum_nonneg fun x _ ↦ (Matrix.posSemidef_iff_dotProduct_mulVec.mp hω).2 _

private lemma classicalPinch_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ω : Matrix (ι × κ) (ι × κ) ℂ) :
    (classicalPinch ω).trace = ω.trace := by
  simp [classicalPinch, Matrix.trace, Matrix.diag_apply]

private lemma partialTraceRight_classicalPinch {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (ω : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (classicalPinch ω) =
      Matrix.diagonal fun x : ι ↦ (partialTraceRight ω) x x := by
  ext x y
  by_cases h : x = y
  · subst h; simp [partialTraceRight_apply, classicalPinch]
  · simp [partialTraceRight_apply, classicalPinch, h]

private lemma classicalPinch_kronecker_partialTraceRight {ι κ : Type*}
    [DecidableEq ι] [Fintype κ]
    (ω : Matrix (ι × κ) (ι × κ) ℂ) (σ : Matrix κ κ ℂ) :
    classicalPinch (partialTraceRight ω ⊗ₖ σ) = partialTraceRight (classicalPinch ω) ⊗ₖ σ := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [partialTraceRight_classicalPinch]
  by_cases h : x = y
  · subst h; simp [classicalPinch, Matrix.kroneckerMap_apply]
  · simp [classicalPinch, Matrix.kroneckerMap_apply, h]

/-- Data-processing inequality for `rootFidelity` under classical pinching:
`rootFidelity ρ σ ≤ rootFidelity (classicalPinch ρ) (classicalPinch σ)`. -/
private lemma rootFidelity_le_rootFidelity_classicalPinch {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ σ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ rootFidelity (classicalPinch ρ) (classicalPinch σ) := by
  -- Canonical purifications `ψ, φ` of `ρ, σ` with `coefficients ψ = √ρ`, `coefficients φ = √σ`.
  let ψ : EuclideanSpace ℂ ((ι × κ) × (ι × κ)) :=
    WithLp.toLp 2 fun p ↦ CFC.sqrt ρ p.1 p.2
  let φ : EuclideanSpace ℂ ((ι × κ) × (ι × κ)) :=
    WithLp.toLp 2 fun p ↦ CFC.sqrt σ p.1 p.2
  have hψ_pur : partialTraceRight (pureState ψ) = ρ := by
    rw [partialTraceRight_pureState_eq_coefficients]
    have hcoeff : coefficients ψ = CFC.sqrt ρ := by ext a b; rfl
    have hh : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
    rw [hcoeff, hh, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  have hφ_pur : partialTraceRight (pureState φ) = σ := by
    rw [partialTraceRight_pureState_eq_coefficients]
    have hcoeff : coefficients φ = CFC.sqrt σ := by ext a b; rfl
    have hh : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
    rw [hcoeff, hh, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  obtain ⟨U, hU, hU_eq⟩ := exists_localUnitary_inner_re_eq_rootFidelity ψ φ
  rw [hψ_pur, hφ_pur] at hU_eq
  let ψU : EuclideanSpace ℂ ((ι × κ) × (ι × κ)) :=
    WithLp.toLp 2 (((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ U) *ᵥ ψ.ofLp)
  have hψU_pur : partialTraceRight (pureState ψU) = ρ := by
    rw [partialTraceRight_pureState_eq_coefficients, coefficients_one_kronecker]
    have hUU : Uᵀ * (Uᵀ)ᴴ = 1 := by
      have h2 : U * Uᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
      have h3 : (Uᴴ)ᵀ * Uᵀ = 1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h2
      have h4 : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by ext a b; rfl
      rw [h4]
      exact mul_eq_one_comm.mp h3
    calc coefficients ψ * Uᵀ * (coefficients ψ * Uᵀ)ᴴ
        = coefficients ψ * (Uᵀ * (Uᵀ)ᴴ) * (coefficients ψ)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = coefficients ψ * (coefficients ψ)ᴴ := by rw [hUU, Matrix.mul_one]
      _ = partialTraceRight (pureState ψ) := (partialTraceRight_pureState_eq_coefficients ψ).symm
      _ = ρ := hψ_pur
  -- Apply the pinching Stinespring isometry `|x, a⟩ ↦ |x, a⟩ ⊗ |x⟩` to `ψU` and `φ`.
  let ψ' : EuclideanSpace ℂ ((ι × κ) × (ι × (ι × κ))) :=
    WithLp.toLp 2 fun ⟨⟨x, a⟩, ⟨x', r⟩⟩ ↦ if x' = x then ψU.ofLp ((x, a), r) else 0
  let φ' : EuclideanSpace ℂ ((ι × κ) × (ι × (ι × κ))) :=
    WithLp.toLp 2 fun ⟨⟨x, a⟩, ⟨x', r⟩⟩ ↦ if x' = x then φ.ofLp ((x, a), r) else 0
  have hpinch_pur : ∀ (χ : EuclideanSpace ℂ ((ι × κ) × (ι × κ))),
      partialTraceRight (pureState (WithLp.toLp 2 fun (p : (ι × κ) × (ι × (ι × κ))) ↦
        if p.2.1 = p.1.1 then χ.ofLp (p.1, p.2.2) else 0)) =
      classicalPinch (partialTraceRight (pureState χ)) := by
    intro χ
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [partialTraceRight_apply, pureState_apply, classicalPinch, Matrix.of_apply,
      Fintype.sum_prod_type]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; refine Finset.sum_eq_zero fun r _ ↦ by simp [hx']
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hx' : x' = x
      · subst hx'; simp [hxy]
      · simp [hx']
  have hψ'_pur : partialTraceRight (pureState ψ') = classicalPinch ρ := by
    rw [← hψU_pur]; exact hpinch_pur ψU
  have hφ'_pur : partialTraceRight (pureState φ') = classicalPinch σ := by
    rw [← hφ_pur]; exact hpinch_pur φ
  have hinner_eq : @inner ℂ _ _ ψ' φ' = @inner ℂ _ _ ψU φ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
      Pi.star_apply, ψ', φ']
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; refine Finset.sum_eq_zero fun r _ ↦ by simp [hx']
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hle := inner_localUnitary_re_le_rootFidelity ψ' φ' 1 (Submonoid.one_mem _)
  rw [Matrix.one_kronecker_one, Matrix.one_mulVec, hψ'_pur, hφ'_pur] at hle
  change (inner ℂ ψ' φ').re ≤ rootFidelity (classicalPinch ρ) (classicalPinch σ) at hle
  rw [hinner_eq, hU_eq] at hle
  exact hle

/-- Classical pinching does not increase `maxInformation`. -/
private lemma maxInformation_classicalPinch_le {ι κ : Type*}
    [Finite ι] [DecidableEq ι] [Fintype κ]
    (τ' : Matrix (ι × κ) (ι × κ) ℂ) :
    maxInformation (classicalPinch τ') ≤ maxInformation τ' := by
  rw [maxInformation_eq, maxInformation_eq, le_iInf₂_iff]
  intro σ hσ
  refine (iInf₂_le σ hσ).trans ?_
  rw [maxRelativeEntropy_eq, maxRelativeEntropy_eq, le_sInf_iff]
  rintro _ ⟨lam, rfl, hle⟩
  refine sInf_le ⟨lam, rfl, ?_⟩
  rw [Matrix.le_iff] at hle ⊢
  have hpinch_psd := classicalPinch_posSemidef hle
  have hsub : classicalPinch ((((2 : ℝ) ^ lam : ℝ) : ℂ) • (partialTraceRight τ' ⊗ₖ σ) - τ') =
      (((2 : ℝ) ^ lam : ℝ) : ℂ) • (partialTraceRight (classicalPinch τ') ⊗ₖ σ) -
        classicalPinch τ' := by
    rw [← classicalPinch_kronecker_partialTraceRight]
    ext ⟨x, a⟩ ⟨y, b⟩
    by_cases h : x = y <;> simp [classicalPinch, h]
  rwa [hsub] at hpinch_psd

/-- Block-diagonal positive semidefiniteness for `Matrix.fromBlocks A 0 0 D`. -/
private lemma fromBlocks_posSemidef_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℂ} {D : Matrix κ κ ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix ι κ ℂ) (0 : Matrix κ ι ℂ) D).PosSemidef := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hA.isHermitian.eq, hD.isHermitian.eq]
  · have hq : star v ⬝ᵥ Matrix.fromBlocks A (0 : Matrix ι κ ℂ) (0 : Matrix κ ι ℂ) D *ᵥ v =
        star (fun i ↦ v (.inl i)) ⬝ᵥ A *ᵥ (fun i ↦ v (.inl i)) +
        star (fun j ↦ v (.inr j)) ⬝ᵥ D *ᵥ (fun j ↦ v (.inr j)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
    rw [hq]
    exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hD).2 _)

/-- Strengthened sub-normalized Fuchs–van de Graaf bound for a normalized density matrix `ρ`
and a sub-normalized state `σ`: `‖ρ - σ‖_tr + (1 - Tr σ) ≤ 2 * P(ρ, σ)`. -/
private lemma traceNorm_sub_add_one_sub_trace_le_two_mul_purifiedDistance {ι : Type*}
    [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsSubnormalizedState σ) :
    (ρ - σ).traceNorm + (1 - σ.trace.re) ≤ 2 * purifiedDistance ρ σ := by
  let ρ' : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
    Matrix.fromBlocks ρ (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ) (0 : Matrix Unit Unit ℂ)
  let σ' : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
    Matrix.fromBlocks σ (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ)
      (Matrix.of fun _ _ ↦ ((1 - σ.trace.re : ℝ) : ℂ))
  have hσ_tr_im : σ.trace.im = 0 := (RCLike.nonneg_iff.mp hσ.posSemidef.trace_nonneg).2
  have h1_nn : (0 : ℝ) ≤ 1 - σ.trace.re := sub_nonneg.mpr hσ.trace_re_le_one
  have hscalar_psd : ∀ {r : ℝ}, 0 ≤ r →
      (Matrix.of fun (_ _ : Unit) ↦ (r : ℂ)).PosSemidef := fun {r} hr ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext _ _; simp, fun v ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
      Pi.star_apply]
    have hrC : (0 : ℂ) ≤ (r : ℂ) := by exact_mod_cast hr
    rw [show star (v default) * ((r : ℂ) * v default) =
        (r : ℂ) * (star (v default) * v default) by ring]
    refine mul_nonneg hrC ?_
    rw [RCLike.nonneg_iff, Complex.star_def, mul_comm, Complex.mul_conj]
    exact ⟨Complex.normSq_nonneg _, rfl⟩
  have hρ' : IsDensityMatrix ρ' := by
    refine ⟨fromBlocks_posSemidef_diag hρ.posSemidef Matrix.PosSemidef.zero, ?_⟩
    simpa [ρ', Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type] using hρ.trace_eq_one
  have hσ' : IsDensityMatrix σ' := by
    refine ⟨fromBlocks_posSemidef_diag hσ.posSemidef (hscalar_psd h1_nn), ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
    have hL : (∑ x : ι, σ' (.inl x) (.inl x)) = σ.trace := rfl
    have hR : (∑ x : Unit, σ' (.inr x) (.inr x)) = ((1 - σ.trace.re : ℝ) : ℂ) := by
      simp [σ']
    rw [hL, hR]
    exact Complex.ext (by simp) (by simp [hσ_tr_im])
  have hdiff : ρ' - σ' = Matrix.fromBlocks (ρ - σ) (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ)
      (Matrix.of fun _ _ ↦ -((1 - σ.trace.re : ℝ) : ℂ)) := by
    ext p q; cases p <;> cases q <;> simp [ρ', σ']
  have htn_eq : (ρ' - σ').traceNorm = (ρ - σ).traceNorm + (1 - σ.trace.re) := by
    rw [hdiff]
    have hmul : (Matrix.fromBlocks (ρ - σ) (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ)
          (Matrix.of fun _ _ ↦ -((1 - σ.trace.re : ℝ) : ℂ)))ᴴ *
        Matrix.fromBlocks (ρ - σ) (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ)
          (Matrix.of fun _ _ ↦ -((1 - σ.trace.re : ℝ) : ℂ)) =
        Matrix.fromBlocks ((ρ - σ)ᴴ * (ρ - σ)) (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ)
          (Matrix.of fun _ _ ↦ (((1 - σ.trace.re) ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      congr 1; ext _ _
      simp [Matrix.mul_apply, sq]; ring
    have hsqrt : CFC.sqrt (Matrix.fromBlocks ((ρ - σ)ᴴ * (ρ - σ)) (0 : Matrix ι Unit ℂ)
          (0 : Matrix Unit ι ℂ) (Matrix.of fun _ _ ↦ (((1 - σ.trace.re) ^ 2 : ℝ) : ℂ))) =
        Matrix.fromBlocks (CFC.sqrt ((ρ - σ)ᴴ * (ρ - σ))) (0 : Matrix ι Unit ℂ)
          (0 : Matrix Unit ι ℂ) (Matrix.of fun _ _ ↦ ((1 - σ.trace.re : ℝ) : ℂ)) := by
      have hpsd_rhs : (Matrix.fromBlocks (CFC.sqrt ((ρ - σ)ᴴ * (ρ - σ))) (0 : Matrix ι Unit ℂ)
          (0 : Matrix Unit ι ℂ) (Matrix.of fun _ _ ↦ ((1 - σ.trace.re : ℝ) : ℂ))).PosSemidef :=
        fromBlocks_posSemidef_diag (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))
          (hscalar_psd h1_nn)
      have hpsd_lhs : (Matrix.fromBlocks ((ρ - σ)ᴴ * (ρ - σ)) (0 : Matrix ι Unit ℂ)
          (0 : Matrix Unit ι ℂ) (Matrix.of fun _ _ ↦ (((1 -
            σ.trace.re) ^ 2 : ℝ) : ℂ))).PosSemidef := by
        rw [← hmul]; exact Matrix.posSemidef_conjTranspose_mul_self _
      refine (CFC.sqrt_eq_iff _ _ hpsd_lhs.nonneg hpsd_rhs.nonneg).mpr ?_
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      have hsqA : CFC.sqrt ((ρ - σ)ᴴ * (ρ - σ)) * CFC.sqrt ((ρ - σ)ᴴ * (ρ - σ)) =
          (ρ - σ)ᴴ * (ρ - σ) :=
        CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self (ρ - σ)).nonneg
      rw [hsqA]
      congr 1; ext _ _
      simp [Matrix.mul_apply]; ring
    unfold Matrix.traceNorm
    rw [hmul, hsqrt, Matrix.trace, Fintype.sum_sum_type]
    simp [Matrix.trace, Matrix.diag_apply]
  have hrf_eq : rootFidelity ρ' σ' = subnormalizedFidelity ρ σ := by
    rw [subnormalizedFidelity_eq_rootFidelity_of_isDensityMatrix hρ]
    have hsqrt_ρ : CFC.sqrt ρ' =
        Matrix.fromBlocks (CFC.sqrt ρ) (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ)
          (0 : Matrix Unit Unit ℂ) := by
      have hpsd : (Matrix.fromBlocks (CFC.sqrt ρ) (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ)
          (0 : Matrix Unit Unit ℂ)).PosSemidef :=
        fromBlocks_posSemidef_diag (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))
          Matrix.PosSemidef.zero
      refine (CFC.sqrt_eq_iff _ _ hρ'.posSemidef.nonneg hpsd.nonneg).mpr ?_
      rw [Matrix.fromBlocks_multiply]
      simp [CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, ρ']
    have hsqrt_σ : CFC.sqrt σ' =
        Matrix.fromBlocks (CFC.sqrt σ) (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ)
          (Matrix.of fun _ _ ↦ ((Real.sqrt (1 - σ.trace.re) : ℝ) : ℂ)) := by
      have hpsd : (Matrix.fromBlocks (CFC.sqrt σ) (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ)
          (Matrix.of fun _ _ ↦ ((Real.sqrt (1 - σ.trace.re) : ℝ) : ℂ))).PosSemidef :=
        fromBlocks_posSemidef_diag (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))
          (hscalar_psd (Real.sqrt_nonneg _))
      refine (CFC.sqrt_eq_iff _ _ hσ'.posSemidef.nonneg hpsd.nonneg).mpr ?_
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg, σ']
      congr 1; ext _ _
      simp [Matrix.mul_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt h1_nn]
    unfold rootFidelity
    rw [hsqrt_ρ, hsqrt_σ, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    have hmul0 : (Matrix.fromBlocks (CFC.sqrt ρ * CFC.sqrt σ) (0 : Matrix ι Unit ℂ)
          (0 : Matrix Unit ι ℂ) (0 : Matrix Unit Unit ℂ))ᴴ *
        Matrix.fromBlocks (CFC.sqrt ρ * CFC.sqrt σ) (0 : Matrix ι Unit ℂ)
          (0 : Matrix Unit ι ℂ) (0 : Matrix Unit Unit ℂ) =
        Matrix.fromBlocks ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ))
          (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ) (0 : Matrix Unit Unit ℂ) := by
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]; simp
    have hsqrt0 : CFC.sqrt (Matrix.fromBlocks ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ *
          (CFC.sqrt ρ * CFC.sqrt σ)) (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ)
          (0 : Matrix Unit Unit ℂ)) =
        Matrix.fromBlocks (CFC.sqrt ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ)))
          (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ) (0 : Matrix Unit Unit ℂ) := by
      have hpsd : (Matrix.fromBlocks (CFC.sqrt ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ *
          (CFC.sqrt ρ * CFC.sqrt σ))) (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ)
          (0 : Matrix Unit Unit ℂ)).PosSemidef :=
        fromBlocks_posSemidef_diag (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))
          Matrix.PosSemidef.zero
      have hpsd' : (Matrix.fromBlocks ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ))
          (0 : Matrix ι Unit ℂ) (0 : Matrix Unit ι ℂ) (0 : Matrix Unit Unit ℂ)).PosSemidef := by
        rw [← hmul0]; exact Matrix.posSemidef_conjTranspose_mul_self _
      refine (CFC.sqrt_eq_iff _ _ hpsd'.nonneg hpsd.nonneg).mpr ?_
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
      have hsq0 : CFC.sqrt ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ)) *
          CFC.sqrt ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ)) =
          (CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ) :=
        CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
      rw [hsq0]
    unfold Matrix.traceNorm
    rw [hmul0, hsqrt0, Matrix.trace, Fintype.sum_sum_type]
    simp [Matrix.trace, Matrix.diag_apply]
  have hfg := (prop_2_4_fuchs_van_de_graaf hρ' hσ').2
  rw [purifiedDistance_eq, subnormalizedFidelity_eq_rootFidelity_of_isDensityMatrix hρ',
    hrf_eq, ← purifiedDistance_eq, htn_eq] at hfg
  linarith

/-- Positive-part and negative-part Bessel bound for any Hermitian matrix `Δ` and orthonormal
family `u`: `∑_r max 0 (Re ⟨u r, Δ (u r)⟩) ≤ (‖Δ‖_tr + Re Tr Δ) / 2`, and symmetrically for `-Δ`. -/
private lemma sum_max_zero_inner_le_half_traceNorm_add_trace {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Δ : Matrix ι ι ℂ} (hΔ : Δ.IsHermitian)
    (u : κ → EuclideanSpace ℂ ι) (hu : Orthonormal ℂ u) :
    (∑ a : κ, max (0 : ℝ) ((@inner ℂ _ _ (u a) (Δ.toEuclideanLin (u a))).re)) ≤
      (Δ.traceNorm + Δ.trace.re) / 2 := by
  let U : Matrix ι ι ℂ := hΔ.eigenvectorUnitary
  let lam : ι → ℝ := hΔ.eigenvalues
  have hU_unit : U ∈ Matrix.unitaryGroup ι ℂ := hΔ.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU_unit
  have hUU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU_unit
  have hspec : Δ = U * Matrix.diagonal (fun r ↦ (lam r : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hΔ.spectral_theorem
  have htr_eq : Δ.trace.re = ∑ r : ι, lam r := by
    have h := hΔ.trace_eq_sum_eigenvalues
    simpa [lam] using congrArg Complex.re h
  have htn_eq : Δ.traceNorm = ∑ r : ι, |lam r| := by
    have hmul : Δᴴ * Δ = U * Matrix.diagonal (fun r ↦ ((lam r ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [hΔ.eq, hspec]
      calc U * Matrix.diagonal (fun r ↦ (lam r : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun r ↦ (lam r : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun r ↦ (lam r : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun r ↦ (lam r : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun r ↦ (lam r : ℂ)) * Matrix.diagonal (fun r ↦ (lam r : ℂ))) *
              Uᴴ := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun r ↦ ((lam r ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            congr 1; congr 1; ext a b
            by_cases hab : a = b
            · subst hab; simp [sq]
            · simp [hab]
    have hsqrt : CFC.sqrt (Δᴴ * Δ) = U * Matrix.diagonal (fun r ↦ ((|lam r| : ℝ) : ℂ)) * Uᴴ := by
      have hD : (Matrix.diagonal (fun r : ι ↦ ((|lam r| : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro r; exact_mod_cast abs_nonneg (lam r)
      have hpsd := hD.mul_mul_conjTranspose_same U
      refine (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self Δ).nonneg
        hpsd.nonneg).mpr ?_
      rw [hmul]
      calc U * Matrix.diagonal (fun r ↦ ((|lam r| : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun r ↦ ((|lam r| : ℝ) : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun r ↦ ((|lam r| : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun r ↦ ((|lam r| : ℝ) : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun r ↦ ((|lam r| : ℝ) : ℂ)) *
              Matrix.diagonal (fun r ↦ ((|lam r| : ℝ) : ℂ))) * Uᴴ := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun r ↦ ((lam r ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            congr 1; congr 1; ext a b
            by_cases hab : a = b
            · subst hab; simp [sq, ← Complex.ofReal_mul, abs_mul_abs_self]
            · simp [hab]
    unfold Matrix.traceNorm
    rw [hsqrt, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal]
    simp
  -- Define eigenvectors `e r` with `‖e r‖ = 1`.
  let e : ι → EuclideanSpace ℂ ι := fun r ↦ WithLp.toLp 2 fun i ↦ U i r
  have he_norm : ∀ r : ι, ‖e r‖ = 1 := by
    intro r
    have hrr := congrFun (congrFun hUU' r) r
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hrr
    have hsq : ‖e r‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hre := congrArg Complex.re hrr
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (e r)]
  have hinner_expand : ∀ a : κ,
      (@inner ℂ _ _ (u a) (Δ.toEuclideanLin (u a))).re =
        ∑ r : ι, lam r * ‖@inner ℂ _ _ (u a) (e r)‖ ^ 2 := by
    intro a
    have h1 : @inner ℂ _ _ (u a) (Δ.toEuclideanLin (u a)) =
        ∑ r : ι, (lam r : ℂ) * (@inner ℂ _ _ (u a) (e r) * star (@inner ℂ _ _ (u a) (e r))) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Pi.star_apply, e]
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      have hcol' : ∀ i j : ι,
          (∑ x : ι, (∑ r : ι, U i r * (if r = x then (lam r : ℂ) else 0)) * star (U j x)) =
          ∑ r : ι, (lam r : ℂ) * (U i r * star (U j r)) := by
        intro i j
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]; ring
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcol', Finset.sum_mul, Finset.mul_sum, star_sum, star_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [star_star]; ring
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hmax_le : ∀ a : κ,
      max (0 : ℝ) ((@inner ℂ _ _ (u a) (Δ.toEuclideanLin (u a))).re) ≤
        ∑ r : ι, max (0 : ℝ) (lam r) * ‖@inner ℂ _ _ (u a) (e r)‖ ^ 2 := by
    intro a
    rw [hinner_expand a]
    refine max_le (Finset.sum_nonneg fun r _ ↦ mul_nonneg (le_max_left _ _) (sq_nonneg _)) ?_
    exact Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hbessel : ∀ r : ι, ∑ a : κ, ‖@inner ℂ _ _ (u a) (e r)‖ ^ 2 ≤ 1 := by
    intro r
    have h := hu.sum_inner_products_le (s := Finset.univ) (e r)
    rw [he_norm r, one_pow] at h
    exact h
  calc ∑ a : κ, max (0 : ℝ) ((@inner ℂ _ _ (u a) (Δ.toEuclideanLin (u a))).re)
      ≤ ∑ a : κ, ∑ r : ι, max (0 : ℝ) (lam r) * ‖@inner ℂ _ _ (u a) (e r)‖ ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ hmax_le a
    _ = ∑ r : ι, max (0 : ℝ) (lam r) * ∑ a : κ, ‖@inner ℂ _ _ (u a) (e r)‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ r : ι, max (0 : ℝ) (lam r) * 1 :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hbessel r) (le_max_left _ _)
    _ = ∑ r : ι, (|lam r| + lam r) / 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_one]
          by_cases hr : 0 ≤ lam r
          · rw [max_eq_right hr, abs_of_nonneg hr]; ring
          · push Not at hr
            rw [max_eq_left (le_of_lt hr), abs_of_neg hr]; ring
    _ = (Δ.traceNorm + Δ.trace.re) / 2 := by
          rw [htn_eq, htr_eq, ← Finset.sum_add_distrib, ← Finset.sum_div]

/-- **Proposition A.1**:
For any JRS ensemble `E : JrsEnsemble k m n` and any smoothing parameter `ζ < 1/8` (in particular
for `ζ ∈ [0, 1/8)`), `I_max^ζ(A:B)_τ ≥ log₂ k - log₂((3 - 12 ζ) / (1 - 8 ζ))`. -/
theorem prop_A_1_imax_lower_bound {k m n : ℕ} (E : JrsEnsemble k m n) {ζ : ℝ}
    (hζ1 : ζ < 1 / 8) :
    ((Real.logb 2 (k : ℝ) - Real.logb 2 ((3 - 12 * ζ) / (1 - 8 * ζ)) : ℝ) : EReal) ≤
      smoothMaxInformation ζ E.cqState := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr E.k_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr E.m_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr E.n_pos
  have hr_pos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd E.n_pos E.k_dvd_n) E.k_pos
  have hℓ_pos : 0 < m / k := Nat.div_pos (Nat.le_of_dvd E.m_pos E.k_dvd_m) E.k_pos
  have h1_8ζ : 0 < 1 - 8 * ζ := by linarith
  have h3_12ζ : 0 < 3 - 12 * ζ := by linarith
  have h1_4ζ : 0 < 1 - 4 * ζ := by linarith
  have hcq_dm : IsDensityMatrix E.cqState := by
    rw [E.cqState_eq]
    have hdm := isDensityMatrix_classicalQuantumState E.uniformPMF
      (fun p ↦ E.isDensityMatrix_state p.1 p.2)
    refine ⟨hdm.posSemidef.submatrix _, ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp (Equiv.prodComm (Fin m) (Fin (n / k) × Fin k)).symm
      (fun p ↦ classicalQuantumState E.uniformPMF (fun q ↦ E.state q.1 q.2) p p)).trans
      hdm.trace_eq_one
  have hcq_apply := jrsEnsemble_cqState_apply E
  have hpinch_cq : classicalPinch E.cqState = E.cqState := by
    ext ⟨p, a⟩ ⟨q, b⟩
    by_cases hpq : p = q
    · simp [classicalPinch, hpq]
    · simp [classicalPinch, hpq, hcq_apply]
  rw [smoothMaxInformation_eq, le_iInf₂_iff]
  intro τ' hτ'
  rw [mem_purifiedBall_iff] at hτ'
  rcases hτ' with ⟨hτ'_sub, hτ'_dist⟩
  -- Replace `τ'` by its classical pinching `ω := classicalPinch τ'`.
  let ω := classicalPinch τ'
  have hω_sub : IsSubnormalizedState ω :=
    IsSubnormalizedState.mk (classicalPinch_posSemidef hτ'_sub.posSemidef) (by
      rw [classicalPinch_trace]; exact hτ'_sub.trace_re_le_one)
  have hω_dist : purifiedDistance E.cqState ω ≤ ζ := by
    refine le_trans ?_ hτ'_dist
    rw [purifiedDistance_eq, purifiedDistance_eq]
    apply Real.sqrt_le_sqrt
    rw [sub_le_sub_iff_left]
    rw [subnormalizedFidelity_eq_rootFidelity_of_isDensityMatrix hcq_dm,
      subnormalizedFidelity_eq_rootFidelity_of_isDensityMatrix hcq_dm]
    have hrf := rootFidelity_le_rootFidelity_classicalPinch hcq_dm.posSemidef hτ'_sub.posSemidef
    rw [hpinch_cq] at hrf
    have hrf_nn : 0 ≤ rootFidelity E.cqState τ' := Matrix.traceNorm_nonneg _
    exact pow_le_pow_left₀ hrf_nn hrf 2
  refine le_trans ?_ (maxInformation_classicalPinch_le τ')
  -- Now prove the lower bound directly for the block-diagonal state `ω`.
  rw [maxInformation_eq, le_iInf₂_iff]
  intro σ hσ
  rw [maxRelativeEntropy_eq, le_sInf_iff]
  rintro _ ⟨lam, rfl, hle⟩
  rw [EReal.coe_le_coe_iff]
  -- Step 1: Apply strengthened Fuchs–van de Graaf to `Δ := E.cqState - ω`.
  have hfg := (traceNorm_sub_add_one_sub_trace_le_two_mul_purifiedDistance hcq_dm hω_sub).trans
    (mul_le_mul_of_nonneg_left hω_dist (by norm_num))
  let Δ : Matrix ((Fin (n / k) × Fin k) × Fin m) ((Fin (n / k) × Fin k) × Fin m) ℂ := E.cqState - ω
  have hΔ_herm : Δ.IsHermitian := hcq_dm.posSemidef.isHermitian.sub hω_sub.posSemidef.isHermitian
  have hΔ_tr : Δ.trace.re = 1 - ω.trace.re := by
    simp [Δ, Matrix.trace_sub, hcq_dm.trace_eq_one]
  have hΔ_plus : (Δ.traceNorm + Δ.trace.re) / 2 ≤ ζ := by rw [hΔ_tr]; linarith
  have hΔ_minus : ((-Δ).traceNorm + (-Δ).trace.re) / 2 ≤ ζ := by
    rw [Matrix.traceNorm_neg, Matrix.trace_neg, Complex.neg_re, hΔ_tr]
    have h1 : 0 ≤ 1 - ω.trace.re := sub_nonneg.mpr hω_sub.trace_re_le_one
    linarith
  -- Step 2: Orthonormal basis `u_{i, j, t} = |i, j⟩ ⊗ |v_{i, t}⟩` of `ℂ^{(n/k) × k × m}`.
  let u : (Fin (n / k) × Fin k) × Fin m → EuclideanSpace ℂ ((Fin (n / k) × Fin k) × Fin m) :=
    fun ⟨p, t⟩ ↦ WithLp.toLp 2 fun ⟨q, a⟩ ↦
      if q = p then (E.basisUnitary p.1 : Matrix (Fin m) (Fin m) ℂ) a t else 0
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    rintro ⟨p, t⟩ ⟨q, s⟩
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, u]
    rw [Fintype.sum_prod_type]
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte]
        have hUU : (E.basisUnitary p.1 : Matrix (Fin m) (Fin m) ℂ)ᴴ *
            (E.basisUnitary p.1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            (Matrix.mem_unitaryGroup_iff').mp (E.basisUnitary p.1).2
        have hts := congrFun (congrFun hUU t) s
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hts
        have heq_if : (if (p, t) = (p, s) then (1 : ℂ) else 0) = if t = s then 1 else 0 := by
          by_cases h : t = s <;> simp [h]
        rw [heq_if, ← hts]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      · intro r _ hr; refine Finset.sum_eq_zero fun a _ ↦ by simp [hr]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · have hne : (p, t) ≠ (q, s) := fun h ↦ hpq (congrArg Prod.fst h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hrp : r = p
      · subst hrp; simp [hpq]
      · simp [hrp]
  -- Define `qval (i, j) := Tr(ω_{ij})` and `wval i j t := ⟨v_{i,t} | ω_{ij} | v_{i,t}⟩`.
  let qval : Fin (n / k) × Fin k → ℝ := fun p ↦ ((partialTraceRight ω) p p).re
  let wval : Fin (n / k) → Fin k → Fin m → ℝ := fun i j t ↦
    (@inner ℂ _ _ (u ((i, j), t)) (ω.toEuclideanLin (u ((i, j), t)))).re
  have hinner_cq : ∀ (i : Fin (n / k)) (j : Fin k) (t : Fin m),
      (@inner ℂ _ _ (u ((i, j), t)) (E.cqState.toEuclideanLin (u ((i, j), t)))).re =
        if (E.blockEquiv.symm t).1 = j then (k : ℝ) / ((n : ℝ) * (m : ℝ)) else 0 := by
    intro i j t
    have h1 : @inner ℂ _ _ (u ((i, j), t)) (E.cqState.toEuclideanLin (u ((i, j), t))) =
        ((1 / (n : ℝ) : ℝ) : ℂ) *
          ((E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ * E.state i j *
            (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)) t t := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Pi.star_apply, u, hcq_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, j)]
      · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
        refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans Finset.sum_comm
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, j)]
        · simp only [↓reduceIte]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        · intro q _ hq; refine Finset.sum_eq_zero fun b _ ↦ by simp [hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp; refine Finset.sum_eq_zero fun a _ ↦ by simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, jrsEnsemble_conj_state]
    split_ifs
    · rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring
    · simp
  have hsum_wval : ∀ (i : Fin (n / k)) (j : Fin k), ∑ t : Fin m, wval i j t = qval (i, j) := by
    intro i j
    have hUU : (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) *
        (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff).mp (E.basisUnitary i).2
    have h1 : ∀ t : Fin m,
        @inner ℂ _ _ (u ((i, j), t)) (ω.toEuclideanLin (u ((i, j), t))) =
        ∑ a : Fin m, ∑ b : Fin m,
          ω ((i, j), a) ((i, j), b) *
            ((E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) b t *
              star ((E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) a t)) := by
      intro t
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Pi.star_apply, u]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, j)]
      · simp only [↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, j)]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        · intro q _ hq; refine Finset.sum_eq_zero fun b _ ↦ by simp [hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp; refine Finset.sum_eq_zero fun a _ ↦ by simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [wval, qval, partialTraceRight_apply]
    rw [← Complex.re_sum]
    congr 1
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    have h2 : ∑ b : Fin m, ∑ t : Fin m,
        ω ((i, j), a) ((i, j), b) * ((E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) b t *
          star ((E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) a t)) =
        ω ((i, j), a) ((i, j), a) := by
      rw [Finset.sum_eq_single a]
      · rw [← Finset.mul_sum]
        have haa := congrFun (congrFun hUU a) a
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at haa
        rw [haa, mul_one]
      · intro b _ hb
        rw [← Finset.mul_sum]
        have hba := congrFun (congrFun hUU b) a
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hb,
          ↓reduceIte] at hba
        rw [hba, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    exact h2
  have hΔ_inner : ∀ (i : Fin (n / k)) (j : Fin k) (t : Fin m),
      (@inner ℂ _ _ (u ((i, j), t)) (Δ.toEuclideanLin (u ((i, j), t)))).re =
        (if (E.blockEquiv.symm t).1 =
          j then (k : ℝ) / ((n : ℝ) * (m : ℝ)) else 0) - wval i j t := by
    intro i j t
    have hsub : Δ.toEuclideanLin (u ((i, j), t)) =
        E.cqState.toEuclideanLin (u ((i, j), t)) - ω.toEuclideanLin (u ((i, j), t)) := by
      ext a; simp [Δ, Matrix.toLpLin_apply]
    rw [hsub, inner_sub_right, Complex.sub_re, hinner_cq i j t]
  have hnegΔ_inner : ∀ (i : Fin (n / k)) (j : Fin k) (t : Fin m),
      (@inner ℂ _ _ (u ((i, j), t)) ((-Δ).toEuclideanLin (u ((i, j), t)))).re =
        wval i j t - (if (E.blockEquiv.symm t).1 =
          j then (k : ℝ) / ((n : ℝ) * (m : ℝ)) else 0) := by
    intro i j t
    have h1 : (-Δ).toEuclideanLin (u ((i, j), t)) = -(Δ.toEuclideanLin (u ((i, j), t))) := by
      ext a; simp [Matrix.toLpLin_apply]
    rw [h1, inner_neg_right, Complex.neg_re, hΔ_inner i j t]
    ring
  -- Apply Bessel's inequality to `Δ` and `-Δ`.
  have hbessel_lo : (∑ p : Fin (n / k) × Fin k, ∑ t : Fin m,
      max (0 : ℝ) ((if (E.blockEquiv.symm t).1 = p.2 then (k : ℝ) / ((n : ℝ) * (m : ℝ)) else 0) -
        wval p.1 p.2 t)) ≤ ζ := by
    have h := (sum_max_zero_inner_le_half_traceNorm_add_trace hΔ_herm u hu_orth).trans hΔ_plus
    rw [Fintype.sum_prod_type] at h
    simpa [hΔ_inner] using h
  have hbessel_hi : (∑ p : Fin (n / k) × Fin k,
      max (0 : ℝ) (qval p - 1 / (n : ℝ))) ≤ ζ := by
    have h := (sum_max_zero_inner_le_half_traceNorm_add_trace hΔ_herm.neg u hu_orth).trans hΔ_minus
    rw [Fintype.sum_prod_type] at h
    refine le_trans ?_ h
    refine Finset.sum_le_sum fun ⟨i, j⟩ _ ↦ ?_
    have hq_sub : qval (i, j) - 1 / (n : ℝ) =
        ∑ t : Fin m, (wval i j t -
          (if (E.blockEquiv.symm t).1 = j then (k : ℝ) / ((n : ℝ) * (m : ℝ)) else 0)) := by
      rw [Finset.sum_sub_distrib, hsum_wval i j]
      have hsum_c : (∑ t : Fin m,
          if (E.blockEquiv.symm t).1 = j then (k : ℝ) / ((n : ℝ) * (m : ℝ)) else 0) =
          1 / (n : ℝ) := by
        rw [← Equiv.sum_comp E.blockEquiv]
        simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hkm : ((m / k : ℕ) : ℝ) * (k : ℝ) = (m : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel E.k_dvd_m
          field_simp [hm_pos.ne', hn_pos.ne']
          linarith
        · intro j' _ hj'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum_c]
    rw [hq_sub]
    have hmax_sum : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ),
        max (0 : ℝ) (∑ t ∈ s, f t) ≤ ∑ t ∈ s, max (0 : ℝ) (f t) := by
      intro s f
      refine max_le (Finset.sum_nonneg fun t _ ↦ le_max_left _ _) ?_
      exact Finset.sum_le_sum fun t _ ↦ le_max_right _ _
    refine (hmax_sum _ _).trans ?_
    exact Finset.sum_le_sum fun t _ ↦ by rw [hnegΔ_inner i j t]
  -- Step 3: Counting bad pairs `(i, j, t)` with `qval (i, j) > 3 / (2 n)` or `wval < k / (2 n m)`.
  let A_hi := Finset.univ.filter fun p : Fin (n / k) × Fin k ↦ (3 : ℝ) / (2 * (n : ℝ)) < qval p
  let A_lo := Finset.univ.filter fun x : Fin (n / k) × Fin m ↦
    wval x.1 (E.blockEquiv.symm x.2).1 x.2 < (k : ℝ) / (2 * (n : ℝ) * (m : ℝ))
  have hA_hi_card : (A_hi.card : ℝ) ≤ 2 * ζ * (n : ℝ) := by
    have h1 : (A_hi.card : ℝ) * (1 / (2 * (n : ℝ))) ≤ ζ := by
      calc (A_hi.card : ℝ) * (1 / (2 * (n : ℝ)))
          = ∑ _p ∈ A_hi, (1 / (2 * (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ A_hi, max (0 : ℝ) (qval p - 1 / (n : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hgt := (Finset.mem_filter.mp hp).2
            have hdiff : 1 / (2 * (n : ℝ)) ≤ qval p - 1 / (n : ℝ) := by
              have : 3 / (2 * (n : ℝ)) - 1 / (n : ℝ) = 1 / (2 * (n : ℝ)) := by
                field_simp [hn_pos.ne']; ring
              linarith
            exact hdiff.trans (le_max_right _ _)
        _ ≤ ∑ p : Fin (n / k) × Fin k, max (0 : ℝ) (qval p - 1 / (n : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_left _ _
        _ ≤ ζ := hbessel_hi
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
    have hL : (A_hi.card : ℝ) * (1 / (2 * (n : ℝ))) * (2 * (n : ℝ)) = (A_hi.card : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hA_lo_card : (A_lo.card : ℝ) ≤ 2 * ζ * ((n / k : ℕ) : ℝ) * (m : ℝ) := by
    have h1 : (A_lo.card : ℝ) * ((k : ℝ) / (2 * (n : ℝ) * (m : ℝ))) ≤ ζ := by
      calc (A_lo.card : ℝ) * ((k : ℝ) / (2 * (n : ℝ) * (m : ℝ)))
          = ∑ _x ∈ A_lo, ((k : ℝ) / (2 * (n : ℝ) * (m : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ A_lo, max (0 : ℝ) ((k : ℝ) / ((n : ℝ) * (m : ℝ)) -
              wval x.1 (E.blockEquiv.symm x.2).1 x.2) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hlt := (Finset.mem_filter.mp hx).2
            have hdiff : (k : ℝ) / (2 * (n : ℝ) * (m : ℝ)) ≤
                (k : ℝ) / ((n : ℝ) * (m : ℝ)) - wval x.1 (E.blockEquiv.symm x.2).1 x.2 := by
              have : (k : ℝ) / ((n : ℝ) * (m : ℝ)) - (k : ℝ) / (2 * (n : ℝ) * (m : ℝ)) =
                  (k : ℝ) / (2 * (n : ℝ) * (m : ℝ)) := by
                field_simp [hn_pos.ne', hm_pos.ne']; ring
              linarith
            exact hdiff.trans (le_max_right _ _)
        _ ≤ ∑ x : Fin (n / k) × Fin m, max (0 : ℝ) ((k : ℝ) / ((n : ℝ) * (m : ℝ)) -
              wval x.1 (E.blockEquiv.symm x.2).1 x.2) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_left _ _
        _ ≤ ∑ p : Fin (n / k) × Fin k, ∑ t : Fin m,
              max (0 : ℝ) ((if (E.blockEquiv.symm t).1 =
                p.2 then (k : ℝ) / ((n : ℝ) * (m : ℝ)) else 0) -
                wval p.1 p.2 t) := by
            rw [Fintype.sum_prod_type]
            conv_rhs => rw [Fintype.sum_prod_type]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hsingle := Finset.single_le_sum
              (f := fun j : Fin k ↦ max (0 : ℝ)
                ((if (E.blockEquiv.symm t).1 = j then (k : ℝ) / ((n : ℝ) * (m : ℝ)) else 0) -
                  wval i j t))
              (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ (E.blockEquiv.symm t).1)
            simpa using hsingle
        _ ≤ ζ := hbessel_lo
    have h2 := mul_le_mul_of_nonneg_right h1
      (show (0 : ℝ) ≤ 2 * (n : ℝ) * (m : ℝ) / (k : ℝ) by positivity)
    have hnk : ((n / k : ℕ) : ℝ) * (k : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel E.k_dvd_n
    have hL : (A_lo.card : ℝ) * ((k : ℝ) / (2 * (n : ℝ) * (m : ℝ))) *
        (2 * (n : ℝ) * (m : ℝ) / (k : ℝ)) = (A_lo.card : ℝ) := by
      field_simp [hk_pos.ne', hn_pos.ne', hm_pos.ne']
    have hR : ζ * (2 * (n : ℝ) * (m : ℝ) / (k : ℝ)) =
        2 * ζ * ((n / k : ℕ) : ℝ) * (m : ℝ) := by
      rw [← hnk]; field_simp [hk_pos.ne']
    linarith
  -- Step 4: Good triples `G = {(i, t) | qval (i, j(t)) ≤ 3/(2n) ∧ wval i j(t) t ≥ k/(2nm)}`.
  let G := Finset.univ.filter fun x : Fin (n / k) × Fin m ↦
    qval (x.1, (E.blockEquiv.symm x.2).1) ≤ (3 : ℝ) / (2 * (n : ℝ)) ∧
    (k : ℝ) / (2 * (n : ℝ) * (m : ℝ)) ≤ wval x.1 (E.blockEquiv.symm x.2).1 x.2
  have hG_card : (1 - 4 * ζ) * ((n / k : ℕ) : ℝ) * (m : ℝ) ≤ (G.card : ℝ) := by
    let B_hi := Finset.univ.filter fun x : Fin (n / k) × Fin m ↦
      (3 : ℝ) / (2 * (n : ℝ)) < qval (x.1, (E.blockEquiv.symm x.2).1)
    have hB_hi_card : (B_hi.card : ℝ) = (A_hi.card : ℝ) * ((m / k : ℕ) : ℝ) := by
      have hnat : B_hi.card = A_hi.card * (m / k) := by
        have hbij : B_hi.card = (A_hi ×ˢ (Finset.univ : Finset (Fin (m / k)))).card := by
          refine Finset.card_bij (fun x _ ↦ ((x.1, (E.blockEquiv.symm x.2).1),
            (E.blockEquiv.symm x.2).2))
            (fun x hx ↦ by
              simp only [Finset.mem_product, Finset.mem_univ, and_true, A_hi, Finset.mem_filter,
                true_and]
              exact (Finset.mem_filter.mp hx).2)
            (fun x₁ _ x₂ _ h ↦ by
              simp only [Prod.mk.injEq] at h
              refine Prod.ext h.1.1 (E.blockEquiv.symm.injective (Prod.ext h.1.2 h.2)))
            (fun ⟨⟨i, j⟩, s⟩ h ↦ by
              refine ⟨(i, E.blockEquiv (j, s)), ?_, by simp⟩
              simp only [Finset.mem_product, A_hi, Finset.mem_filter, Finset.mem_univ,
                true_and, and_true] at h
              simp [B_hi, h])
        rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hnat
    have hsub : (Finset.univ : Finset (Fin (n / k) × Fin m)) ⊆ G ∪ (B_hi ∪ A_lo) := by
      intro x _
      simp only [Finset.mem_union, G, B_hi, A_lo, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : qval (x.1, (E.blockEquiv.symm x.2).1) ≤ (3 : ℝ) / (2 * (n : ℝ))
      · by_cases h2 : (k : ℝ) / (2 * (n : ℝ) * (m : ℝ)) ≤ wval x.1 (E.blockEquiv.symm x.2).1 x.2
        · exact Or.inl ⟨h1, h2⟩
        · push Not at h2; exact Or.inr (Or.inr h2)
      · push Not at h1; exact Or.inr (Or.inl h1)
    have hcard_univ : (n / k) * m ≤ G.card + (B_hi.card + A_lo.card) := by
      calc (n / k) * m = (Finset.univ : Finset (Fin (n / k) × Fin m)).card := by
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        _ ≤ (G ∪ (B_hi ∪ A_lo)).card := Finset.card_le_card hsub
        _ ≤ G.card + (B_hi ∪ A_lo).card := Finset.card_union_le _ _
        _ ≤ G.card + (B_hi.card + A_lo.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    have hcast : ((n / k : ℕ) : ℝ) * (m : ℝ) ≤
      (G.card : ℝ) + ((B_hi.card : ℝ) + (A_lo.card : ℝ)) := by
      exact_mod_cast hcard_univ
    have hB_le : (B_hi.card : ℝ) ≤ 2 * ζ * ((n / k : ℕ) : ℝ) * (m : ℝ) := by
      rw [hB_hi_card]
      have h1 := mul_le_mul_of_nonneg_right hA_hi_card (Nat.cast_nonneg (m / k))
      have hkm : ((m / k : ℕ) : ℝ) * (k : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel E.k_dvd_m
      have hnk : ((n / k : ℕ) : ℝ) * (k : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel E.k_dvd_n
      have heq : 2 * ζ * (n : ℝ) * ((m / k : ℕ) : ℝ) = 2 * ζ * ((n / k : ℕ) : ℝ) * (m : ℝ) := by
        rw [← hnk, ← hkm]; ring
      linarith
    linarith
  -- Step 5: Pigeonhole gives `i₀ : Fin (n / k)` with `|T_{i₀}| ≥ (1 - 4 ζ) m`.
  have hex_i₀ : ∃ i₀ : Fin (n / k),
      (1 - 4 * ζ) * (m : ℝ) ≤
        ((Finset.univ.filter fun t : Fin m ↦ (i₀, t) ∈ G).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hG_sum : (G.card : ℝ) =
        ∑ i : Fin (n / k), ((Finset.univ.filter fun t : Fin m ↦ (i, t) ∈ G).card : ℝ) := by
      have hnat : G.card =
        ∑ i : Fin (n / k), (Finset.univ.filter fun t : Fin m ↦ (i, t) ∈ G).card := by
        have h1 : G = Finset.univ.biUnion (fun i : Fin (n / k) ↦
            (Finset.univ.filter fun t : Fin m ↦ (i, t) ∈ G).map
              ⟨fun t ↦ (i, t), fun _ _ h ↦ congrArg Prod.snd h⟩) := by
          ext ⟨i, t⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_filter]
          constructor
          · intro h; exact ⟨i, t, h, rfl⟩
          · rintro ⟨i', t', h', hpair⟩
            cases hpair; exact h'
        conv_lhs => rw [h1]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
        · intro i₁ _ i₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_map, Finset.mem_filter] at hx₁ hx₂
          obtain ⟨t₁, _, rfl⟩ := hx₁
          obtain ⟨t₂, _, h2⟩ := hx₂
          exact hne (congrArg Prod.fst h2).symm
      exact_mod_cast hnat
    have hlt : (G.card : ℝ) < (1 - 4 * ζ) * ((n / k : ℕ) : ℝ) * (m : ℝ) := by
      rw [hG_sum]
      have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr_pos⟩⟩)
        (fun i _ ↦ hall i)
      simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hsum_lt
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let T := Finset.univ.filter fun t : Fin m ↦ (i₀, t) ∈ G
  -- Step 6: From `ω ≤ 2^λ • (partialTraceRight ω ⊗ₖ σ)`, deduce `k / (3 m) ≤ 2^λ ⟨v|σ|v⟩` on `T`.
  have hT_le : ∀ t ∈ T, (k : ℝ) / (3 * (m : ℝ)) ≤
      (2 : ℝ) ^ lam *
        (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
          (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).re := by
    intro t ht
    have htG := (Finset.mem_filter.mp ht).2
    rcases (Finset.mem_filter.mp htG).2 with ⟨hhi, hlo⟩
    let j := (E.blockEquiv.symm t).1
    -- Evaluate the PSD condition `0 ≤ ⟨u_{i₀, j, t} | 2^λ (ρ^A ⊗ σ) - ω | u_{i₀, j, t}⟩`.
    rw [Matrix.le_iff] at hle
    have hv_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hle).2 (u ((i₀, j), t)).ofLp
    have hquad_rhs : (@inner ℂ _ _ (u ((i₀, j), t))
        (((((2 : ℝ) ^ lam : ℝ) : ℂ) • (partialTraceRight ω ⊗ₖ σ) - ω).toEuclideanLin
          (u ((i₀, j), t)))).re =
        (2 : ℝ) ^ lam * qval (i₀, j) *
          (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
            (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).re - wval i₀ j t := by
      have hsub : ((((2 : ℝ) ^ lam : ℝ) : ℂ) • (partialTraceRight ω ⊗ₖ σ) - ω).toEuclideanLin
          (u ((i₀, j), t)) =
          ((((2 : ℝ) ^ lam : ℝ) : ℂ) • (partialTraceRight ω ⊗ₖ σ)).toEuclideanLin (u ((i₀, j), t)) -
          ω.toEuclideanLin (u ((i₀, j), t)) := by
        ext a; simp [Matrix.toLpLin_apply]
      rw [hsub, inner_sub_right, Complex.sub_re]
      congr 1
      have h1 : @inner ℂ _ _ (u ((i₀, j), t))
          (((((2 : ℝ) ^ lam : ℝ) : ℂ) • (partialTraceRight ω ⊗ₖ σ)).toEuclideanLin (u ((i₀, j),
            t))) =
          (((2 : ℝ) ^ lam : ℝ) : ℂ) * (partialTraceRight ω) (i₀, j) (i₀, j) *
            ((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
              (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Pi.star_apply, u, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (i₀, j)]
        · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
          refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans Finset.sum_comm
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (i₀, j)]
          · simp only [↓reduceIte]; exact Finset.sum_congr rfl fun b _ ↦ by ring
          · intro q _ hq; refine Finset.sum_eq_zero fun b _ ↦ by simp [hq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hp; refine Finset.sum_eq_zero fun a _ ↦ by simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      have him_q : ((partialTraceRight ω) (i₀, j) (i₀, j)).im = 0 := by
        have hdiag_nn : (0 : ℂ) ≤ (partialTraceRight ω) (i₀, j) (i₀, j) := by
          rw [partialTraceRight_apply]
          exact Finset.sum_nonneg fun a _ ↦ hω_sub.posSemidef.diag_nonneg
        exact (RCLike.nonneg_iff.mp hdiag_nn).2
      have him_s : (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
          (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).im = 0 := by
        have hpsd := hσ.posSemidef.conjTranspose_mul_mul_same
          (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)
        exact (RCLike.nonneg_iff.mp hpsd.diag_nonneg).2
      simp only [qval, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him_q, him_s,
        mul_zero, sub_zero]
    have hnn_re : 0 ≤ (2 : ℝ) ^ lam * qval (i₀, j) *
        (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
          (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).re - wval i₀ j t := by
      rw [← hquad_rhs]
      have hcomm : @inner ℂ _ _ (u ((i₀, j), t))
          (((((2 : ℝ) ^ lam : ℝ) : ℂ) • (partialTraceRight ω ⊗ₖ σ) - ω).toEuclideanLin
            (u ((i₀, j), t))) =
          star (u ((i₀, j), t)).ofLp ⬝ᵥ
            ((((2 : ℝ) ^ lam : ℝ) : ℂ) • (partialTraceRight ω ⊗ₖ σ) - ω) *ᵥ
            (u ((i₀, j), t)).ofLp := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct,
          Pi.star_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]
      exact (RCLike.nonneg_iff.mp hv_nn).1
    have hσ_nn : 0 ≤ (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
        (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).re := by
      have hpsd := hσ.posSemidef.conjTranspose_mul_mul_same
        (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)
      exact (RCLike.nonneg_iff.mp hpsd.diag_nonneg).1
    have h2pos : 0 < (2 : ℝ) ^ lam := Real.rpow_pos_of_pos (by norm_num) lam
    have hstep1 : (k : ℝ) / (2 * (n : ℝ) * (m : ℝ)) ≤
        (2 : ℝ) ^ lam * ((3 : ℝ) / (2 * (n : ℝ))) *
          (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
            (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).re := by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hhi hσ_nn) (le_of_lt h2pos)
      linarith
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 (show (0 : ℝ) ≤
      (2 * (n : ℝ)) / 3 by positivity)
    have hL : (k : ℝ) / (2 * (n : ℝ) * (m : ℝ)) * (2 * (n : ℝ) / 3) =
        (k : ℝ) / (3 * (m : ℝ)) := by field_simp [hn_pos.ne', hm_pos.ne']
    have hR : (2 : ℝ) ^ lam * ((3 : ℝ) / (2 * (n : ℝ))) *
        (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
          (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).re * (2 * (n : ℝ) / 3) =
        (2 : ℝ) ^ lam *
          (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
            (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).re := by
      field_simp [hn_pos.ne']
    linarith
  -- Step 7: Sum over `t ∈ T` and conclude `(1 - 8 ζ) / (3 - 12 ζ) * k ≤ 2^λ`.
  have hsum_T : ((1 - 4 * ζ) / 3) * (k : ℝ) ≤ (2 : ℝ) ^ lam := by
    have htr_U : (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
        (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)).trace).re = 1 := by
      rw [Matrix.trace_mul_cycle,
        show (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ) *
          (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 by
          simpa [Matrix.star_eq_conjTranspose] using
            (Matrix.mem_unitaryGroup_iff).mp (E.basisUnitary i₀).2,
        Matrix.one_mul, hσ.trace_eq_one, Complex.one_re]
    have h2pos : 0 < (2 : ℝ) ^ lam := Real.rpow_pos_of_pos (by norm_num) lam
    calc ((1 - 4 * ζ) / 3) * (k : ℝ)
        = (1 - 4 * ζ) * (m : ℝ) * ((k : ℝ) / (3 * (m : ℝ))) := by
            field_simp [hm_pos.ne']
      _ ≤ (T.card : ℝ) * ((k : ℝ) / (3 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hi₀ (by positivity)
      _ = ∑ _t ∈ T, ((k : ℝ) / (3 * (m : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ T, (2 : ℝ) ^ lam *
            (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
              (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).re :=
            Finset.sum_le_sum hT_le
      _ ≤ ∑ t : Fin m, (2 : ℝ) ^ lam *
            (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
              (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)) t t).re :=
            Finset.sum_le_univ_sum_of_nonneg fun t ↦ mul_nonneg (le_of_lt h2pos) (by
              have hpsd := hσ.posSemidef.conjTranspose_mul_mul_same
                (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)
              exact (RCLike.nonneg_iff.mp hpsd.diag_nonneg).1)
      _ = (2 : ℝ) ^ lam *
            (((E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ * σ *
              (E.basisUnitary i₀ : Matrix (Fin m) (Fin m) ℂ)).trace).re := by
            rw [← Finset.mul_sum, Matrix.trace, Complex.re_sum]; rfl
      _ = (2 : ℝ) ^ lam := by rw [htr_U, mul_one]
  have htight : ((1 - 8 * ζ) / (3 - 12 * ζ)) * (k : ℝ) ≤ (2 : ℝ) ^ lam := by
    refine le_trans ?_ hsum_T
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg k)
    rw [div_le_div_iff₀ h3_12ζ (by norm_num)]
    nlinarith [sq_nonneg ζ]
  have hfrac_pos : 0 < ((1 - 8 * ζ) / (3 - 12 * ζ)) * (k : ℝ) := by positivity
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hfrac_pos htight
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_mul (by positivity) hk_pos.ne',
    show (1 - 8 * ζ) / (3 - 12 * ζ) = ((3 - 12 * ζ) / (1 - 8 * ζ))⁻¹ by field_simp,
    Real.logb_inv] at hlog_le
  linarith

/-! ### Theorem 1.1: Main Separation Result and Non-Vacuity Witness -/

/-- **Theorem 1.1**:
There exist universal constants `c₁, c₂ > 0` such that for any `ε ∈ (0, 1)` and positive integers
`k, m` with `k ∣ m`, `k ≥ 6 / (1 - ε)`, and `m ≥ c₁ * ln k / (1 - ε)^2`, there exists an
ensemble `E : JrsEnsemble k m n` (for some positive multiple `n` of `k` depending on `k, m, ε`)
such that:
1. `I(A:B)_τ = log₂ k` and `I_max(A:B)_τ = log₂ k`;
2. there exists a one-way entanglement-assisted protocol compressing `E` with average error at most
   `ε / 2` and communication cost at most `(1/2) log₂ k + (1/2) log₂(max 2 (ln(4 / ε))) + 2`;
3. every one-way protocol compressing `E` with average error at most `ε / 2` satisfies
   `P.commCost + P.entCost ≥ log₂ m - 3 * log₂(1 / (1 - ε)) - c₂` (and hence `P.commCost` satisfies
   the same lower bound whenever `P.IsUnassisted`). -/
theorem thm_1_1_main_result :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {ε : ℝ} {k m : ℕ},
        0 < ε → ε < 1 →
        0 < k → 0 < m → k ∣ m →
        (k : ℝ) ≥ 6 / (1 - ε) →
        (m : ℝ) ≥ c₁ * Real.log (k : ℝ) / (1 - ε) ^ 2 →
        ∃ (n : ℕ) (E : JrsEnsemble k m n),
          mutualInformationBits E.cqState = ((Real.logb 2 (k : ℝ) : ℝ) : WithTop ℝ) ∧
          maxInformation E.cqState = (Real.logb 2 (k : ℝ) : EReal) ∧
          (∃ P : OneWayProtocol (Fin (n / k) × Fin k) m,
            P.avgError E.uniformPMF (fun p ↦ E.state p.1 p.2) ≤ ε / 2 ∧
            P.commCost ≤ (1 / 2 : ℝ) * Real.logb 2 (k : ℝ) +
              (1 / 2 : ℝ) * Real.logb 2 (max 2 (Real.log (4 / ε))) + 2) ∧
          (∀ P : OneWayProtocol (Fin (n / k) × Fin k) m,
            P.avgError E.uniformPMF (fun p ↦ E.state p.1 p.2) ≤ ε / 2 →
            P.commCost + P.entCost ≥
              Real.logb 2 (m : ℝ) - 3 * Real.logb 2 (1 / (1 - ε)) - c₂) := by
  obtain ⟨c₁, c₂', c₃, hc₁, hc₂', hc₃, hcor⟩ := cor_3_5_entanglement_cost
  refine ⟨c₁, c₂' + 4, hc₁, by linarith, ?_⟩
  intro ε k m hε0 hε1 hk hm hkm hk_lb hm_lb
  have h1ε_pos : 0 < 1 - ε := by linarith
  -- Choose a multiple `n = k * r` exceeding the threshold of Corollary 3.5.
  let rhs_n : ℝ := c₃ / (1 - ε) ^ 2 * (k : ℝ) * (m : ℝ) ^ 3 *
    Real.log (16 * Real.sqrt (m : ℝ) / ε)
  let r : ℕ := max 1 (Nat.ceil (rhs_n / (k : ℝ)))
  let n : ℕ := k * r
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn_pos : 0 < n := Nat.mul_pos hk hr_pos
  have hkn : k ∣ n := dvd_mul_right k r
  have hn_lb : (n : ℝ) ≥ rhs_n := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h1 : rhs_n / (k : ℝ) ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hk_pos)
    have hL : (k : ℝ) * (rhs_n / (k : ℝ)) = rhs_n := mul_div_cancel₀ rhs_n hk_pos.ne'
    have hR : (k : ℝ) * (r : ℝ) = (n : ℝ) := by simp only [n, Nat.cast_mul]
    linarith
  obtain ⟨E, hE⟩ := hcor hε0 hε1 hk hm hn_pos hkm hkn hk_lb hm_lb hn_lb
  refine ⟨n, E, jrsEnsemble_mutualInformationBits_eq E, jrsEnsemble_maxInformation_eq E, ?_, ?_⟩
  · obtain ⟨P, hP_err, hP_comm⟩ := prop_3_4_upper_bound E (by linarith : 0 < ε / 2)
    refine ⟨P, hP_err, ?_⟩
    have h4 : 2 / (ε / 2) = 4 / ε := by ring
    rwa [h4] at hP_comm
  · intro P hP_err
    have hlb := (hE P hP_err).1
    -- Bound `log₂(ln(16 / (1 - ε))) ≤ log₂(16 / (1 - ε)) = 4 + log₂(1 / (1 - ε))`.
    have hlog_le : Real.logb 2 (Real.log (16 / (1 - ε))) ≤
        4 + Real.logb 2 (1 / (1 - ε)) := by
      have hpos_ln : 0 < Real.log (16 / (1 - ε)) := by
        apply Real.log_pos; rw [one_lt_div h1ε_pos]; linarith
      have hln_le : Real.log (16 / (1 - ε)) ≤ 16 / (1 - ε) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_ln hln_le
      have h16 : Real.logb 2 (16 / (1 - ε)) = 4 + Real.logb 2 (1 / (1 - ε)) := by
        rw [show (16 : ℝ) / (1 - ε) = 16 * (1 / (1 - ε)) by ring,
          Real.logb_mul (by norm_num) (by positivity),
          show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        ring
      linarith
    linarith

/-- Non-degenerate joint-hypothesis witness verifying that the hypotheses of Theorem 1.1
(`thm_1_1_main_result`) are jointly satisfiable by concrete positive parameters (`ε = 1/2`,
`k = 12`, and an explicit multiple `m` of `k`). -/
theorem thm_1_1_nonvacuity :
    ∀ c₁ : ℝ, 0 < c₁ →
      ∃ (ε : ℝ) (k m : ℕ),
        0 < ε ∧ ε < 1 ∧ 0 < k ∧ 0 < m ∧ k ∣ m ∧
        (k : ℝ) ≥ 6 / (1 - ε) ∧
        (m : ℝ) ≥ c₁ * Real.log (k : ℝ) / (1 - ε) ^ 2 := by
  intro c₁ hc₁
  refine ⟨1 / 2, 12, 12 * max 1 (Nat.ceil (c₁ * Real.log 12 / (1 / 2 : ℝ) ^ 2)),
    by norm_num, by norm_num, by norm_num, ?_, dvd_mul_right 12 _, by norm_num, ?_⟩
  · exact Nat.mul_pos (by norm_num) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  · have h1 : c₁ * Real.log 12 / (1 / 2 : ℝ) ^ 2 ≤
        ((max 1 (Nat.ceil (c₁ * Real.log 12 / (1 / 2 : ℝ) ^ 2)) : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have h2 : (1 : ℝ) ≤ 12 := by norm_num
    have hnn : 0 ≤ c₁ * Real.log 12 / (1 / 2 : ℝ) ^ 2 := by
      have hlog : 0 ≤ Real.log (12 : ℝ) := Real.log_nonneg (by norm_num)
      positivity
    have h3 : c₁ * Real.log 12 / (1 - (1 / 2 : ℝ)) ^ 2 = c₁ * Real.log 12 / (1 / 2 : ℝ) ^ 2 := by
      norm_num
    rw [Nat.cast_mul, Nat.cast_ofNat, h3]
    nlinarith

end Papers.arxiv_1905_02110
