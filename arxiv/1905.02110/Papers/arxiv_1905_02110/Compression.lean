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
public import Papers.arxiv_1905_02110.SubspaceNet
public import Papers.arxiv_1905_02110.RandomSubspace

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Incompressibility Theorem (Theorem 3.3)

Proves the main incompressibility theorem (Theorem 3.3) via the
probabilistic method on independent Haar-random unitary bases.

## Main results

* `thm_3_3_compression`: Theorem 3.3, existence of an incompressible
  `JrsEnsemble k m n` for all channels `Ψ : L(ℂ^d) → L(ℂ^m)` and input states `σ_{ij}`.
-/

public section

namespace Papers.arxiv_1905_02110

open Matrix MeasureTheory Cslib.Quantum PaperLib.Probability
open scoped ComplexOrder MatrixOrder ENNReal Kronecker

/-! ### Helper Lemmas for Theorem 3.3 -/

/-- Reindexing an index type `ι ≃ κ` preserves `subspaceSeminorm` under the induced coordinate
permutation. -/
private noncomputable def euclidReindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
  LinearIsometryEquiv.mk
    { toFun := fun v ↦ WithLp.toLp 2 (fun k ↦ v.ofLp (e.symm k))
      map_add' := fun u v ↦ by ext k; simp
      map_smul' := fun c v ↦ by ext k; simp
      invFun := fun w ↦ WithLp.toLp 2 (fun i ↦ w.ofLp (e i))
      left_inv := fun v ↦ by ext i; simp
      right_inv := fun w ↦ by ext k; simp }
    (fun v ↦ by
      simp only [EuclideanSpace.norm_eq]
      congr 1
      exact Equiv.sum_comp e.symm (fun i ↦ ‖v.ofLp i‖ ^ 2))

private lemma subspaceSeminorm_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ)
    (A : Submodule ℂ (EuclideanSpace ℂ ι)) :
    subspaceSeminorm (Matrix.reindex e e M) (A.map (euclidReindex e).toLinearMap) =
      subspaceSeminorm M A := by
  have hinner : ∀ w : EuclideanSpace ℂ ι,
      @inner ℂ _ _ (euclidReindex e w) ((Matrix.reindex e e M).toEuclideanLin (euclidReindex e w)) =
        @inner ℂ _ _ w (M.toEuclideanLin w) := by
    intro w
    have hew : ∀ k : κ, (euclidReindex e w).ofLp k = w.ofLp (e.symm k) := fun _ ↦ rfl
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Pi.star_apply, hew]
    have hinner_sum : ∀ k : κ,
        (∑ j : κ, M (e.symm k) (e.symm j) * w.ofLp (e.symm j)) =
          ∑ j : ι, M (e.symm k) j * w.ofLp j := fun k ↦
      Equiv.sum_comp e.symm (fun j ↦ M (e.symm k) j * w.ofLp j)
    simp_rw [hinner_sum]
    exact Equiv.sum_comp e.symm (fun i ↦ (∑ j : ι, M i j * w.ofLp j) * star (w.ofLp i))
  by_cases hA : A = ⊥
  · subst hA
    simp [subspaceSeminorm_bot]
  · have hA' : A.map (euclidReindex e).toLinearMap ≠ ⊥ := by
      intro hbot
      apply hA
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hmem : euclidReindex e v ∈ A.map (euclidReindex e).toLinearMap := ⟨v, hv, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact (euclidReindex e).injective (by simpa using hmem)
    apply le_antisymm
    · obtain ⟨w', hw'A, hw'1, hmax⟩ := exists_eq_subspaceSeminorm (Matrix.reindex e e M) hA'
      obtain ⟨w, hwA, rfl⟩ := Submodule.mem_map.mp hw'A
      have hw1 : ‖w‖ = 1 := by simpa [(euclidReindex e).norm_map] using hw'1
      have heq : @inner ℂ _ _ ((euclidReindex e).toLinearMap w)
          ((Matrix.reindex e e M).toEuclideanLin ((euclidReindex e).toLinearMap w)) =
          @inner ℂ _ _ w (M.toEuclideanLin w) := hinner w
      rw [← hmax, heq]
      exact inner_le_subspaceSeminorm M A hwA hw1
    · obtain ⟨w, hwA, hw1, hmax⟩ := exists_eq_subspaceSeminorm M hA
      have hw'A : euclidReindex e w ∈ A.map (euclidReindex e).toLinearMap := ⟨w, hwA, rfl⟩
      have hw'1 : ‖euclidReindex e w‖ = 1 := by rw [(euclidReindex e).norm_map, hw1]
      rw [← hmax, ← hinner w]
      exact inner_le_subspaceSeminorm _ _ hw'A hw'1

/-- For a density matrix `ω` on `Fin d` and an isometry `V : ℂ^d → ℂ^m ⊗ ℂ^p`, the trace
`Re Tr((M ⊗ I_p) (V ω Vᴴ))` is bounded above by `subspaceSeminorm (M ⊗ I_p) (range V)`. -/
private lemma trace_kron_densityConj_le_subspaceSeminorm {d m p : ℕ}
    {V : Matrix (Fin m × Fin p) (Fin d) ℂ} (hV : Vᴴ * V = 1)
    {M : Matrix (Fin m) (Fin m) ℂ} (hM : IsMeasurementOp M)
    {ω : Matrix (Fin d) (Fin d) ℂ} (hω : IsDensityMatrix ω) :
    (((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) * densityConj V ω).trace).re ≤
      subspaceSeminorm (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))
        (LinearMap.range V.toEuclideanLin) := by
  have hω_herm := hω.posSemidef.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := hω_herm.eigenvectorUnitary
  let lam : Fin d → ℝ := hω_herm.eigenvalues
  have hlam_nn : ∀ r : Fin d, 0 ≤ lam r := hω.posSemidef.eigenvalues_nonneg
  have hlam_sum : ∑ r : Fin d, lam r = 1 := by
    have htr := hω_herm.trace_eq_sum_eigenvalues
    rw [hω.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa using hre.symm
  have hspec : ω = ∑ r : Fin d, (lam r : ℂ) •
      pureState (WithLp.toLp 2 (fun a : Fin d ↦ U a r)) := by
    have hs : ω = U * Matrix.diagonal (fun r ↦ (lam r : ℂ)) * Uᴴ := by
      simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hω_herm.spectral_theorem
    rw [hs]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, pureState_apply]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  let u : Fin d → EuclideanSpace ℂ (Fin d) := fun r ↦ WithLp.toLp 2 (fun a : Fin d ↦ U a r)
  have hu_norm : ∀ r : Fin d, ‖u r‖ = 1 := by
    intro r
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp hω_herm.eigenvectorUnitary.2
    have hrr := congrFun (congrFun hUU r) r
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hrr
    have hsq : ‖u r‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hre := congrArg Complex.re hrr
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (u r)]
  have hV_norm : ∀ x : EuclideanSpace ℂ (Fin d), ‖V.toEuclideanLin x‖ = ‖x‖ := by
    intro x
    have hsq : ‖V.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hin : @inner ℂ _ _ (V.toEuclideanLin x) (V.toEuclideanLin x) = @inner ℂ _ _ x x := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        have hcomp : Vᴴ.toEuclideanLin (V.toEuclideanLin x) = x := by
          ext a
          simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hV]
        rw [hcomp]
      have h1 : (@inner ℂ _ _ (V.toEuclideanLin x) (V.toEuclideanLin x)).re =
          ‖V.toEuclideanLin x‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]; simp [sq]
      have h2 : (@inner ℂ _ _ x x).re = ‖x‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]; simp [sq]
      rw [← h1, ← h2, hin]
    nlinarith [norm_nonneg (V.toEuclideanLin x), norm_nonneg x]
  have hconj_eq : densityConj V ω =
      ∑ r : Fin d, (lam r : ℂ) • pureState (V.toEuclideanLin (u r)) := by
    rw [densityConj_apply, hspec, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, u]
    simp_rw [Finset.sum_mul, star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [star_mul]; ring
  rw [hconj_eq, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  calc ∑ r : Fin d, (((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) *
          ((lam r : ℂ) • pureState (V.toEuclideanLin (u r)))).trace).re
      = ∑ r : Fin d, lam r *
          (((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) *
            pureState (V.toEuclideanLin (u r))).trace).re := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    _ ≤ ∑ r : Fin d, lam r *
          subspaceSeminorm (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))
            (LinearMap.range V.toEuclideanLin) := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_nn r)
        have hv_norm : ‖V.toEuclideanLin (u r)‖ = 1 := (hV_norm (u r)).trans (hu_norm r)
        have htr_inner : ((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) *
            pureState (V.toEuclideanLin (u r))).trace =
            @inner ℂ _ _ (V.toEuclideanLin (u r))
              ((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin (V.toEuclideanLin (u r))) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
            Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, dotProduct,
            Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [htr_inner, ← norm_inner_measurement_eq_re hM.kronecker_one hv_norm]
        exact inner_le_subspaceSeminorm _ _ ⟨u r, rfl⟩ hv_norm
    _ = subspaceSeminorm (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))
          (LinearMap.range V.toEuclideanLin) := by
        rw [← Finset.sum_mul, hlam_sum, one_mul]

/-- Elementary binomial upper bound: `N.choose q ≤ (e * N / q)^q` for `1 ≤ q ≤ N`. -/
private lemma nat_choose_le_exp_pow {N q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    (N.choose q : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (q : ℝ)) ^ q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hq1)
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one hq1) hqN)
  have hx_nonneg : (0 : ℝ) ≤ (q : ℝ) / (N : ℝ) := by positivity
  have hbinom : (N.choose q : ℝ) * ((q : ℝ) / (N : ℝ)) ^ q ≤ (1 + (q : ℝ) / (N : ℝ)) ^ N := by
    rw [add_comm, add_pow]
    have hmem : q ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hqN)
    have hterm : ((q : ℝ) / (N : ℝ)) ^ q * (1 : ℝ) ^ (N - q) * (N.choose q : ℝ) =
        (N.choose q : ℝ) * ((q : ℝ) / (N : ℝ)) ^ q := by ring
    rw [← hterm]
    exact Finset.single_le_sum
      (f := fun r ↦ ((q : ℝ) / (N : ℝ)) ^ r * (1 : ℝ) ^ (N - r) * (N.choose r : ℝ))
      (fun r _ ↦ by positivity) hmem
  have hexp : (1 + (q : ℝ) / (N : ℝ)) ^ N ≤ Real.exp (q : ℝ) := by
    have h1 : 1 + (q : ℝ) / (N : ℝ) ≤ Real.exp ((q : ℝ) / (N : ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp ((q : ℝ) / (N : ℝ))
    calc (1 + (q : ℝ) / (N : ℝ)) ^ N
        ≤ (Real.exp ((q : ℝ) / (N : ℝ))) ^ N := pow_le_pow_left₀ (by positivity) h1 N
      _ = Real.exp ((N : ℝ) * ((q : ℝ) / (N : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (q : ℝ) := by congr 1; field_simp [hN_pos.ne']
  have hle : (N.choose q : ℝ) * ((q : ℝ) / (N : ℝ)) ^ q ≤ Real.exp (q : ℝ) := hbinom.trans hexp
  have hpow_pos : 0 < ((q : ℝ) / (N : ℝ)) ^ q := by positivity
  rw [← le_div_iff₀ hpow_pos] at hle
  refine hle.trans_eq ?_
  have hexp_pow : Real.exp (q : ℝ) = (Real.exp 1) ^ q := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow, div_pow, div_div_eq_mul_div, ← mul_pow, ← div_pow]

/-- Continuity (via uniform `2`-Lipschitzness) of `U ↦ subspaceSeminorm ((U P Uᴴ) ⊗ I_p) Y`. -/
private lemma continuous_subspaceSeminorm_unitary_conj {m p : ℕ}
    (P : Matrix (Fin m) (Fin m) ℂ) (hP : IsMeasurementOp P)
    (Y : Submodule ℂ (EuclideanSpace ℂ (Fin m × Fin p))) :
    Continuous (fun U : Matrix.unitaryGroup (Fin m) ℂ ↦
      subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * P *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) Y) := by
  by_cases hY : Y = ⊥
  · simp only [hY, subspaceSeminorm_bot]
    exact continuous_const
  · -- Prove continuity directly via `Metric.continuous_iff` using `frobeniusNorm (U - W)`.
    -- First show `|‖M_U ⊗ I‖_Y - ‖M_W ⊗ I‖_Y| ≤ 2 * frobeniusNorm (U - W)` using the same bound.
    have hP_norm : ∀ z : EuclideanSpace ℂ (Fin m), ‖P.toEuclideanLin z‖ ≤ ‖z‖ := by
      intro z
      have h1 : @inner ℂ _ _ (P.toEuclideanLin z) (P.toEuclideanLin z) =
          @inner ℂ _ _ z ((Pᴴ * P).toEuclideanLin z) := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        congr 1; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      -- Use `P = Pᴴ`, `P^2 ≤ P ≤ 1`? Even simpler: `P ≤ 1` and `P ≥ 0` implies `‖P z‖ ≤ ‖z‖`
      -- via spectral decomposition of Hermitian `P` with eigenvalues in `[0, 1]`!
      have hPh := hP.posSemidef.isHermitian
      have hspec : P = (hPh.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.diagonal (fun i ↦ (hPh.eigenvalues i : ℂ)) *
          (hPh.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
        simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hPh.spectral_theorem
      let E : Matrix (Fin m) (Fin m) ℂ := hPh.eigenvectorUnitary
      have hE_unit : E ∈ Matrix.unitaryGroup (Fin m) ℂ := hPh.eigenvectorUnitary.2
      have hE_norm : ∀ u : EuclideanSpace ℂ (Fin m), ‖E.toEuclideanLin u‖ = ‖u‖ :=
        (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM E).mp hE_unit
      have hEh_norm : ∀ u : EuclideanSpace ℂ (Fin m), ‖Eᴴ.toEuclideanLin u‖ = ‖u‖ := by
        have hE' : Eᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_conjTranspose]
          simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hE_unit
        exact (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM Eᴴ).mp hE'
      have hvec : P.toEuclideanLin z = E.toEuclideanLin
          ((Matrix.diagonal (fun i ↦ (hPh.eigenvalues i : ℂ))).toEuclideanLin
            (Eᴴ.toEuclideanLin z)) := by
        conv_lhs => rw [hspec]
        ext i; simp [E, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hvec, hE_norm]
      have hdiag : ‖(Matrix.diagonal (fun i ↦ (hPh.eigenvalues i : ℂ))).toEuclideanLin
          (Eᴴ.toEuclideanLin z)‖ ≤ ‖Eᴴ.toEuclideanLin z‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real]
        have h0 : 0 ≤ hPh.eigenvalues i := hP.posSemidef.eigenvalues_nonneg i
        have h1_le : hPh.eigenvalues i ≤ 1 := by
          -- `1 - P` is PSD, so its eigenvalues are `≥ 0`, and `⟨e_i | 1 - P | e_i⟩ = 1 - λ_i ≥ 0`.
          let ei : EuclideanSpace ℂ (Fin m) := E.toEuclideanLin (EuclideanSpace.single i 1)
          have hei_norm : ‖ei‖ = 1 := by rw [hE_norm]; simp
          have hP_ei : P.toEuclideanLin ei = (hPh.eigenvalues i : ℂ) • ei := by
            conv_lhs => rw [hspec]
            have hEE : Eᴴ * E = 1 := by
              simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hE_unit
            have h1 : Eᴴ.toEuclideanLin ei = EuclideanSpace.single i 1 := by
              have hcomp : Eᴴ.toEuclideanLin ei =
                  (Eᴴ * E).toEuclideanLin (EuclideanSpace.single i 1) := by
                ext a; simp [ei, Matrix.toLpLin_apply]
              rw [hcomp, hEE]
              ext a; simp
            have h2 : (Matrix.diagonal (fun j ↦ (hPh.eigenvalues j : ℂ))).toEuclideanLin
                (EuclideanSpace.single i 1) =
                  (hPh.eigenvalues i : ℂ) • EuclideanSpace.single i 1 := by
              ext a
              simp [Matrix.toLpLin_apply, PiLp.single_apply]
            have h3 : (E * Matrix.diagonal (fun j ↦ (hPh.eigenvalues j : ℂ)) * Eᴴ).toEuclideanLin
                ei = E.toEuclideanLin
                  ((Matrix.diagonal (fun j ↦ (hPh.eigenvalues j : ℂ))).toEuclideanLin
                    (Eᴴ.toEuclideanLin ei)) := by
              ext a; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
            rw [h3, h1, h2, map_smul]
          have hle1 := (inner_measurement_real_mem_Icc hP hei_norm).2.2
          rw [hP_ei, inner_smul_right, inner_self_eq_norm_sq_to_K, hei_norm] at hle1
          simpa using hle1
        have habs : |hPh.eigenvalues i| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1_le
        have hmul : |hPh.eigenvalues i| * ‖(Eᴴ.toEuclideanLin z).ofLp i‖ ≤
            1 * ‖(Eᴴ.toEuclideanLin z).ofLp i‖ :=
          mul_le_mul_of_nonneg_right habs (norm_nonneg _)
        rw [one_mul] at hmul
        exact pow_le_pow_left₀ (by positivity) hmul 2
      exact hdiag.trans_eq (hEh_norm z)
    -- Now prove the `2`-Lipschitz bound in Frobenius norm for `U ↦ subspaceSeminorm (M_U ⊗ I) Y`.
    have hlip : ∀ U W : Matrix.unitaryGroup (Fin m) ℂ,
        |subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * P *
            (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) Y -
          subspaceSeminorm (((W : Matrix (Fin m) (Fin m) ℂ) * P *
            (W : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) Y| ≤
          2 * frobeniusNorm ((U : Matrix (Fin m) (Fin m) ℂ) - (W : Matrix (Fin m) (Fin m) ℂ)) := by
      intro U W
      have hpt : ∀ v : EuclideanSpace ℂ (Fin m × Fin p), ‖v‖ = 1 →
          |(@inner ℂ _ _ v ((((U : Matrix (Fin m) (Fin m) ℂ) * P *
              (U : Matrix (Fin m)
                (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re -
            (@inner ℂ _ _ v ((((W : Matrix (Fin m) (Fin m) ℂ) * P *
              (W : Matrix (Fin m)
                (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re| ≤
            2 * frobeniusNorm ((U : Matrix (Fin m) (Fin m) ℂ) -
              (W : Matrix (Fin m) (Fin m) ℂ)) := by
        intro v hv
        -- Same slice decomposition as `lipschitz_inner_unitary_conj_kron`!
        let Um : Matrix (Fin m) (Fin m) ℂ := U
        let Wm : Matrix (Fin m) (Fin m) ℂ := W
        let D : Matrix (Fin m) (Fin m) ℂ := Um * P * Umᴴ - Wm * P * Wmᴴ
        have hsub_eq :
            (@inner ℂ _ _ v (((Um * P * Umᴴ) ⊗ₖ
              (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re -
            (@inner ℂ _ _ v (((Wm * P * Wmᴴ) ⊗ₖ
              (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re =
            (@inner ℂ _ _ v ((D ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re := by
          rw [← Complex.sub_re, ← inner_sub_right]
          congr 2; ext ⟨i, b⟩
          simp only [D, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply, PiLp.sub_apply, sub_mul,
            Finset.sum_sub_distrib]
        rw [hsub_eq]
        let vb : Fin p → EuclideanSpace ℂ (Fin m) := fun b ↦ WithLp.toLp 2 (fun i ↦ v.ofLp (i, b))
        have hsum_vb : ∑ b : Fin p, ‖vb b‖ ^ 2 = 1 := by
          have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
          rw [← h1, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hinner_sum : @inner ℂ _ _ v ((D ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v) =
            ∑ b : Fin p, @inner ℂ _ _ (vb b) (D.toEuclideanLin (vb b)) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, vb]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single b]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        have hD_eq : D = (Um - Wm) * P * Umᴴ + Wm * P * (Um - Wm)ᴴ := by
          simp only [D, Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]; abel
        have hslice : ∀ b : Fin p,
            ‖@inner ℂ _ _ (vb b) (D.toEuclideanLin (vb b))‖ ≤
              2 * frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by
          intro b
          rw [hD_eq, map_add, LinearMap.add_apply, inner_add_right]
          have ht1 : ‖@inner ℂ _ _ (vb b) (((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b))‖ ≤
              frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by
            have hUm : ‖Umᴴ.toEuclideanLin (vb b)‖ = ‖vb b‖ := by
              have hU' : Umᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
                rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
                  Matrix.conjTranspose_conjTranspose]
                simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
              exact (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM Umᴴ).mp hU' (vb b)
            have hvec : ((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b) =
                (Um - Wm).toEuclideanLin (P.toEuclideanLin (Umᴴ.toEuclideanLin (vb b))) := by
              ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
            have hnorm : ‖((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b)‖ ≤
                frobeniusNorm (Um - Wm) * ‖vb b‖ := by
              rw [hvec]
              calc ‖(Um - Wm).toEuclideanLin (P.toEuclideanLin (Umᴴ.toEuclideanLin (vb b)))‖
                  ≤ frobeniusNorm (Um - Wm) * ‖P.toEuclideanLin (Umᴴ.toEuclideanLin (vb b))‖ :=
                    norm_toEuclideanLin_le_frobeniusNorm _ _
                _ ≤ frobeniusNorm (Um - Wm) * ‖Umᴴ.toEuclideanLin (vb b)‖ :=
                    mul_le_mul_of_nonneg_left (hP_norm _) (frobeniusNorm_nonneg _)
                _ = frobeniusNorm (Um - Wm) * ‖vb b‖ := by rw [hUm]
            calc ‖@inner ℂ _ _ (vb b) (((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b))‖
                ≤ ‖vb b‖ * ‖((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b)‖ :=
                  norm_inner_le_norm (𝕜 := ℂ) _ _
              _ ≤ ‖vb b‖ * (frobeniusNorm (Um - Wm) * ‖vb b‖) :=
                  mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
              _ = frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by ring
          have ht2 : ‖@inner ℂ _ _ (vb b) ((Wm * P * (Um - Wm)ᴴ).toEuclideanLin (vb b))‖ ≤
              frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by
            have hadj : @inner ℂ _ _ (vb b) ((Wm * P * (Um - Wm)ᴴ).toEuclideanLin (vb b)) =
                @inner ℂ _ _ (P.toEuclideanLin (Wmᴴ.toEuclideanLin (vb b)))
                  ((Um - Wm)ᴴ.toEuclideanLin (vb b)) := by
              have h1 : (Wm * P * (Um - Wm)ᴴ).toEuclideanLin (vb b) =
                  (Wm * P).toEuclideanLin ((Um - Wm)ᴴ.toEuclideanLin (vb b)) := by
                ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
              rw [h1, ← LinearMap.adjoint_inner_left,
                ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
                Matrix.conjTranspose_mul, hP.posSemidef.isHermitian.eq]
              congr 1; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
            rw [hadj]
            have hWm : ‖Wmᴴ.toEuclideanLin (vb b)‖ = ‖vb b‖ := by
              have hW' : Wmᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
                rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
                  Matrix.conjTranspose_conjTranspose]
                simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp W.2
              exact (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM Wmᴴ).mp hW' (vb b)
            have hleft : ‖P.toEuclideanLin (Wmᴴ.toEuclideanLin (vb b))‖ ≤ ‖vb b‖ :=
              (hP_norm _).trans_eq hWm
            have hright : ‖(Um - Wm)ᴴ.toEuclideanLin (vb b)‖ ≤
              frobeniusNorm (Um - Wm) * ‖vb b‖ := by
              rw [← frobeniusNorm_conjTranspose (Um - Wm)]
              exact norm_toEuclideanLin_le_frobeniusNorm _ _
            calc ‖@inner ℂ _ _ (P.toEuclideanLin (Wmᴴ.toEuclideanLin (vb b)))
                    ((Um - Wm)ᴴ.toEuclideanLin (vb b))‖
                ≤ ‖P.toEuclideanLin (Wmᴴ.toEuclideanLin (vb b))‖ *
                    ‖(Um - Wm)ᴴ.toEuclideanLin (vb b)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
              _ ≤ ‖vb b‖ * (frobeniusNorm (Um - Wm) * ‖vb b‖) :=
                  mul_le_mul hleft hright (norm_nonneg _) (norm_nonneg _)
              _ = frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by ring
          calc ‖@inner ℂ _ _ (vb b) (((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b)) +
                  @inner ℂ _ _ (vb b) ((Wm * P * (Um - Wm)ᴴ).toEuclideanLin (vb b))‖
              ≤ ‖@inner ℂ _ _ (vb b) (((Um - Wm) * P * Umᴴ).toEuclideanLin (vb b))‖ +
                ‖@inner ℂ _ _ (vb b) ((Wm * P * (Um - Wm)ᴴ).toEuclideanLin (vb b))‖ :=
                norm_add_le _ _
            _ ≤ frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 + frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 :=
                add_le_add ht1 ht2
            _ = 2 * frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 := by ring
        calc |(@inner ℂ _ _ v ((D ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)).re|
            ≤ ‖@inner ℂ _ _ v ((D ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin v)‖ :=
              Complex.abs_re_le_norm _
          _ = ‖∑ b : Fin p, @inner ℂ _ _ (vb b) (D.toEuclideanLin (vb b))‖ := by rw [hinner_sum]
          _ ≤ ∑ b : Fin p, ‖@inner ℂ _ _ (vb b) (D.toEuclideanLin (vb b))‖ := norm_sum_le _ _
          _ ≤ ∑ b : Fin p, 2 * frobeniusNorm (Um - Wm) * ‖vb b‖ ^ 2 :=
              Finset.sum_le_sum fun b _ ↦ hslice b
          _ = 2 * frobeniusNorm (Um - Wm) * ∑ b : Fin p, ‖vb b‖ ^ 2 := by rw [← Finset.mul_sum]
          _ = 2 * frobeniusNorm (Um - Wm) := by rw [hsum_vb, mul_one]
      have hMU := (isMeasurementOp_unitary_conj hP U.2).kronecker_one (κ := Fin p)
      have hMW := (isMeasurementOp_unitary_conj hP W.2).kronecker_one (κ := Fin p)
      obtain ⟨wU, hwU_Y, hwU1, hmaxU⟩ := exists_eq_subspaceSeminorm
        (((U : Matrix (Fin m) (Fin m) ℂ) * P * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℂ)) hY
      obtain ⟨wW, hwW_Y, hwW1, hmaxW⟩ := exists_eq_subspaceSeminorm
        (((W : Matrix (Fin m) (Fin m) ℂ) * P * (W : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℂ)) hY
      have h1 : subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * P *
            (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) Y -
          subspaceSeminorm (((W : Matrix (Fin m) (Fin m) ℂ) * P *
            (W : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) Y ≤
          2 * frobeniusNorm ((U : Matrix (Fin m) (Fin m) ℂ) - (W : Matrix (Fin m) (Fin m) ℂ)) := by
        rw [← hmaxU, norm_inner_measurement_eq_re hMU hwU1]
        have hW_ge := inner_le_subspaceSeminorm
          (((W : Matrix (Fin m) (Fin m) ℂ) * P * (W : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ
            (1 : Matrix (Fin p) (Fin p) ℂ)) Y hwU_Y hwU1
        rw [norm_inner_measurement_eq_re hMW hwU1] at hW_ge
        linarith [(abs_le.mp (hpt wU hwU1)).2]
      have h2 : subspaceSeminorm (((W : Matrix (Fin m) (Fin m) ℂ) * P *
            (W : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) Y -
          subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * P *
            (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)) Y ≤
          2 * frobeniusNorm ((U : Matrix (Fin m) (Fin m) ℂ) - (W : Matrix (Fin m) (Fin m) ℂ)) := by
        rw [← hmaxW, norm_inner_measurement_eq_re hMW hwW1]
        have hU_ge := inner_le_subspaceSeminorm
          (((U : Matrix (Fin m) (Fin m) ℂ) * P * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ
            (1 : Matrix (Fin p) (Fin p) ℂ)) Y hwW_Y hwW1
        rw [norm_inner_measurement_eq_re hMU hwW1] at hU_ge
        linarith [(abs_le.mp (hpt wW hwW1)).1]
      rw [abs_le]
      exact ⟨by linarith, h1⟩
    rw [continuous_iff_continuousAt]
    intro U
    have hcont_frob : Continuous (fun W : Matrix.unitaryGroup (Fin m) ℂ ↦
        frobeniusNorm ((W : Matrix (Fin m) (Fin m) ℂ) - (U : Matrix (Fin m) (Fin m) ℂ))) :=
      continuous_frobeniusNorm_sub.comp (continuous_subtype_val.prodMk continuous_const)
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hmem : {W : Matrix.unitaryGroup (Fin m) ℂ |
        frobeniusNorm ((W : Matrix (Fin m) (Fin m) ℂ) - (U : Matrix (Fin m) (Fin m) ℂ)) <
          ε / 2} ∈ nhds U := by
      refine (isOpen_lt hcont_frob continuous_const).mem_nhds ?_
      change frobeniusNorm ((U : Matrix (Fin m) (Fin m) ℂ) - (U : Matrix (Fin m) (Fin m) ℂ)) <
        ε / 2
      rw [sub_self, frobeniusNorm_zero]
      linarith
    refine Filter.mem_of_superset hmem fun W hW ↦ ?_
    change dist _ _ < ε
    rw [Real.dist_eq]
    have hW' : frobeniusNorm ((W : Matrix (Fin m) (Fin m) ℂ) -
        (U : Matrix (Fin m) (Fin m) ℂ)) < ε / 2 := hW
    have hl := hlip W U
    linarith only [hl, hW']

/-! ### Abstract Product-Measure Union Bound for Theorem 3.3 -/

/-- Abstract product-measure union bound (Step 4 of Theorem 3.3): if a finite family `T` of bad
events `A Y j` on a probability space `(G, η)` satisfies `η (A Y j) ≤ exp(-γ m)` for every
`Y ∈ T` and `j : Fin k`, and `k, m, n, d` satisfy the Theorem 3.3 bounds, then there exists a
tuple `Uvec : Fin (n / k) → G` with strictly fewer than `⌈(1 - β) (n / k)⌉₊` indices `i`
hitting `⋃ j, A Y j` for every `Y ∈ T`. -/
private lemma thm_3_3_prob_union_bound {G α : Type*} [MeasurableSpace G]
    (η : Measure G) [IsProbabilityMeasure η]
    {β ν γ : ℝ} {k m n d : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hν0 : 0 < ν)
    (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d) (hkn : k ∣ n)
    (hγ_pos : 0 < γ)
    (hm_lb1 : (m : ℝ) > (3 / γ) * Real.log (Real.exp 1 / (1 - β)))
    (hm_lb2 : (m : ℝ) > (3 / γ) * Real.log (k : ℝ))
    (hn_lb : (n : ℝ) > (6 * (k : ℝ) * (d : ℝ) ^ 2 * (m : ℝ)) / (γ * (1 - β)) *
      Real.log (8 * Real.sqrt (d : ℝ) / ν))
    (T : Finset α)
    (hT_card : (T.card : ℝ) ≤ (8 * Real.sqrt (d : ℝ) / ν) ^ (2 * d ^ 2 * m ^ 2))
    (A : α → Fin k → Set G)
    (hsingle : ∀ Y ∈ T, ∀ j : Fin k, η (A Y j) ≤ ENNReal.ofReal (Real.exp (-γ * (m : ℝ)))) :
    ∃ Uvec : Fin (n / k) → G,
      ∀ Y ∈ T,
        ∃ S : Finset (Fin (n / k)),
          (∀ i : Fin (n / k), (∃ j : Fin k, Uvec i ∈ A Y j) → i ∈ S) ∧
          S.card < Nat.ceil ((1 - β) * ((n / k : ℕ) : ℝ)) := by
  classical
  classical
  have h1β_pos : 0 < 1 - β := by linarith
  have hr_pos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn hkn) hk
  let μ_prod : Measure (Fin (n / k) → G) := Measure.pi (fun _ : Fin (n / k) ↦ η)
  have : IsProbabilityMeasure μ_prod := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin (n / k) ↦ η))
    infer_instance
  let q : ℕ := Nat.ceil ((1 - β) * ((n / k : ℕ) : ℝ))
  have hq_ge1 : 1 ≤ q := by
    have hpos : 0 < (1 - β) * ((n / k : ℕ) : ℝ) :=
      mul_pos h1β_pos (Nat.cast_pos.mpr hr_pos)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hq_le_r : q ≤ n / k := by
    rw [Nat.ceil_le]
    have : (1 - β) * ((n / k : ℕ) : ℝ) ≤ 1 * ((n / k : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    simpa using this
  have hq_real_ge : (1 - β) * ((n / k : ℕ) : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  let badY : α → Set (Fin (n / k) → G) := fun Y ↦
    {Uvec | q ≤ (Finset.univ.filter fun i : Fin (n / k) ↦ ∃ j : Fin k, Uvec i ∈ A Y j).card}
  have hbadY_le : ∀ Y ∈ T, μ_prod (badY Y) ≤
      ENNReal.ofReal (((n / k).choose q : ℝ) * ((k : ℝ) * Real.exp (-γ * (m : ℝ))) ^ q) := by
    intro Y hY
    let BY : Set G := ⋃ j : Fin k, A Y j
    have hBY : η BY ≤ ENNReal.ofReal ((k : ℝ) * Real.exp (-γ * (m : ℝ))) := by
      calc η BY ≤ ∑ j : Fin k, η (A Y j) := measure_iUnion_fintype_le η _
        _ ≤ ∑ _j : Fin k, ENNReal.ofReal (Real.exp (-γ * (m : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ hsingle Y hY j
        _ = (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-γ * (m : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((k : ℝ) * Real.exp (-γ * (m : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    have hsub : badY Y ⊆ ⋃ S ∈ Finset.powersetCard q (Finset.univ : Finset (Fin (n / k))),
        (S : Set (Fin (n / k))).pi (fun _ ↦ BY) := by
      intro Uvec hUvec
      simp only [badY, Set.mem_ofPred_eq] at hUvec
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hUvec
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_powersetCard]
      refine ⟨S, ⟨Finset.subset_univ S, hS_card⟩, fun i hi ↦ ?_⟩
      have hmem := (Finset.mem_filter.mp (hS_sub hi)).2
      simpa [BY] using hmem
    calc μ_prod (badY Y)
        ≤ μ_prod (⋃ S ∈ Finset.powersetCard q (Finset.univ : Finset (Fin (n / k))),
            (S : Set (Fin (n / k))).pi (fun _ ↦ BY)) := measure_mono hsub
      _ ≤ ∑ S ∈ Finset.powersetCard q (Finset.univ : Finset (Fin (n / k))),
            μ_prod ((S : Set (Fin (n / k))).pi (fun _ ↦ BY)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ S ∈ Finset.powersetCard q (Finset.univ : Finset (Fin (n / k))),
            ∏ _i ∈ S, η BY := by
          refine Finset.sum_congr rfl fun S _ ↦ Measure.pi_pi_finset (fun _ ↦ η) (fun _ ↦ BY) S
      _ = ∑ S ∈ Finset.powersetCard q (Finset.univ : Finset (Fin (n / k))), (η BY) ^ q := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
      _ = (((n / k).choose q : ℕ) : ℝ≥0∞) * (η BY) ^ q := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((n / k).choose q : ℝ) *
            (ENNReal.ofReal ((k : ℝ) * Real.exp (-γ * (m : ℝ)))) ^ q := by
          rw [ENNReal.ofReal_natCast]
          exact mul_le_mul_right (pow_le_pow_left' hBY q) _
      _ = ENNReal.ofReal (((n / k).choose q : ℝ) *
            ((k : ℝ) * Real.exp (-γ * (m : ℝ))) ^ q) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have htotal_lt_one : μ_prod (⋃ Y ∈ T, badY Y) < 1 := by
    have hle1 : μ_prod (⋃ Y ∈ T, badY Y) ≤
        ENNReal.ofReal ((T.card : ℝ) *
          (((n / k).choose q : ℝ) * ((k : ℝ) * Real.exp (-γ * (m : ℝ))) ^ q)) := by
      calc μ_prod (⋃ Y ∈ T, badY Y)
          ≤ ∑ Y ∈ T, μ_prod (badY Y) := measure_biUnion_finset_le T badY
        _ ≤ ∑ _Y ∈ T, ENNReal.ofReal (((n / k).choose q : ℝ) *
              ((k : ℝ) * Real.exp (-γ * (m : ℝ))) ^ q) := Finset.sum_le_sum hbadY_le
        _ = (T.card : ℝ≥0∞) * ENNReal.ofReal (((n / k).choose q : ℝ) *
              ((k : ℝ) * Real.exp (-γ * (m : ℝ))) ^ q) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((T.card : ℝ) *
              (((n / k).choose q : ℝ) * ((k : ℝ) * Real.exp (-γ * (m : ℝ))) ^ q)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine lt_of_le_of_lt hle1 ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr
    have hchoose : ((n / k).choose q : ℝ) ≤ (Real.exp 1 / (1 - β)) ^ q := by
      refine (nat_choose_le_exp_pow hq_ge1 hq_le_r).trans ?_
      apply pow_le_pow_left₀ (by positivity)
      have hdiv : ((n / k : ℕ) : ℝ) / (q : ℝ) ≤ 1 / (1 - β) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hq_ge1)) h1β_pos,
          one_mul]
        linarith
      calc Real.exp 1 * ((n / k : ℕ) : ℝ) / (q : ℝ)
          = Real.exp 1 * (((n / k : ℕ) : ℝ) / (q : ℝ)) := by ring
        _ ≤ Real.exp 1 * (1 / (1 - β)) := mul_le_mul_of_nonneg_left hdiv (le_of_lt (Real.exp_pos 1))
        _ = Real.exp 1 / (1 - β) := by ring
    have hprod_le : (T.card : ℝ) * (((n / k).choose q : ℝ) *
        ((k : ℝ) * Real.exp (-γ * (m : ℝ))) ^ q) ≤
        (8 * Real.sqrt (d : ℝ) / ν) ^ (2 * d ^ 2 * m ^ 2) *
          ((Real.exp 1 / (1 - β)) ^ q * ((k : ℝ) ^ q * (Real.exp (-γ * (m : ℝ))) ^ q)) := by
      rw [mul_pow]
      have h1 : 0 ≤ (k : ℝ) ^ q * (Real.exp (-γ * (m : ℝ))) ^ q := by positivity
      have h2 := mul_le_mul_of_nonneg_right hchoose h1
      exact mul_le_mul hT_card h2 (by positivity) (by positivity)
    refine lt_of_le_of_lt hprod_le ?_
    have hexp_split : (Real.exp (-γ * (m : ℝ))) ^ q =
        Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ)) *
        Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ)) *
        Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hexp_split]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hq_ge1)
    have hfac1 : (Real.exp 1 / (1 - β)) ^ q * Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ)) ≤ 1 := by
      have hbase_pos : 0 < Real.exp 1 / (1 - β) := by positivity
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, ← Real.exp_add, Real.exp_le_one_iff]
      have hlog : Real.log (Real.exp 1 / (1 - β)) < γ * (m : ℝ) / 3 := by
        have := mul_lt_mul_of_pos_left hm_lb1 (show 0 < γ / 3 by positivity)
        have hsimp : γ / 3 * (3 / γ * Real.log (Real.exp 1 / (1 - β))) =
            Real.log (Real.exp 1 / (1 - β)) := by field_simp [hγ_pos.ne']
        linarith
      have hmul := mul_lt_mul_of_pos_right hlog hq_pos
      linarith
    have hfac2 : (k : ℝ) ^ q * Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ)) ≤ 1 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hk_pos, ← Real.exp_add, Real.exp_le_one_iff]
      have hlog : Real.log (k : ℝ) < γ * (m : ℝ) / 3 := by
        have := mul_lt_mul_of_pos_left hm_lb2 (show 0 < γ / 3 by positivity)
        have hsimp : γ / 3 * (3 / γ * Real.log (k : ℝ)) = Real.log (k : ℝ) := by
          field_simp [hγ_pos.ne']
        linarith
      have hmul := mul_lt_mul_of_pos_right hlog hq_pos
      linarith
    have hfac3 : (8 * Real.sqrt (d : ℝ) / ν) ^ (2 * d ^ 2 * m ^ 2) *
        Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ)) < 1 := by
      have hbase_pos : 0 < 8 * Real.sqrt (d : ℝ) / ν := by positivity
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, ← Real.exp_add, Real.exp_lt_one_iff]
      have hq_lower : (1 - β) * (n : ℝ) / (k : ℝ) ≤ (q : ℝ) := by
        have hnk : ((n / k : ℕ) : ℝ) = (n : ℝ) / (k : ℝ) := by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
          have hkn' : ((n / k : ℕ) : ℝ) * (k : ℝ) = (n : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel hkn
          exact eq_div_of_mul_eq hk_ne hkn'
        rw [hnk] at hq_real_ge
        simpa [mul_div_assoc] using hq_real_ge
      have hmul_lt : 2 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2 * Real.log (8 * Real.sqrt (d : ℝ) / ν) <
          (γ * (m : ℝ) / 3) * ((1 - β) * (n : ℝ) / (k : ℝ)) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have h := mul_lt_mul_of_pos_left hn_lb
          (show 0 < γ * (1 - β) * (m : ℝ) / (3 * (k : ℝ)) by positivity)
        have hL : γ * (1 - β) * (m : ℝ) / (3 * (k : ℝ)) * (n : ℝ) =
            (γ * (m : ℝ) / 3) * ((1 - β) * (n : ℝ) / (k : ℝ)) := by ring
        have hR : γ * (1 - β) * (m : ℝ) / (3 * (k : ℝ)) *
            (6 * (k : ℝ) * (d : ℝ) ^ 2 * (m : ℝ) / (γ * (1 - β)) *
              Real.log (8 * Real.sqrt (d : ℝ) / ν)) =
            2 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2 * Real.log (8 * Real.sqrt (d : ℝ) / ν) := by
          field_simp [hγ_pos.ne', h1β_pos.ne', hk_pos.ne']; ring
        linarith
      have hcast_eq : (Real.log (8 * Real.sqrt (d : ℝ) / ν) * ((2 * d ^ 2 * m ^ 2 : ℕ) : ℝ)) =
          2 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2 * Real.log (8 * Real.sqrt (d : ℝ) / ν) := by
        push_cast; ring
      rw [hcast_eq]
      have hq_mul : (γ * (m : ℝ) / 3) * ((1 - β) * (n : ℝ) / (k : ℝ)) ≤
          (γ * (m : ℝ) / 3) * (q : ℝ) :=
        mul_le_mul_of_nonneg_left hq_lower (by positivity)
      linarith
    have hrearr :
        (8 * Real.sqrt (d : ℝ) / ν) ^ (2 * d ^ 2 * m ^ 2) *
          ((Real.exp 1 / (1 - β)) ^ q * ((k : ℝ) ^ q *
            (Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ)) *
              Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ)) *
              Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ))))) =
        ((8 * Real.sqrt (d : ℝ) / ν) ^ (2 * d ^ 2 * m ^ 2) *
          Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ))) *
        ((Real.exp 1 / (1 - β)) ^ q * Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ))) *
        ((k : ℝ) ^ q * Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ))) := by ring
    rw [hrearr]
    have h12 : ((Real.exp 1 / (1 - β)) ^ q * Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ))) *
        ((k : ℝ) ^ q * Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ))) ≤ 1 := by
      have := mul_le_mul hfac1 hfac2 (by positivity) zero_le_one
      simpa using this
    have h3pos : 0 < (8 * Real.sqrt (d : ℝ) / ν) ^ (2 * d ^ 2 * m ^ 2) *
        Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ)) := by positivity
    calc ((8 * Real.sqrt (d : ℝ) / ν) ^ (2 * d ^ 2 * m ^ 2) *
            Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ))) *
          ((Real.exp 1 / (1 - β)) ^ q * Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ))) *
          ((k : ℝ) ^ q * Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ)))
        = ((8 * Real.sqrt (d : ℝ) / ν) ^ (2 * d ^ 2 * m ^ 2) *
            Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ))) *
          (((Real.exp 1 / (1 - β)) ^ q * Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ))) *
            ((k : ℝ) ^ q * Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ)))) := by ring
      _ ≤ ((8 * Real.sqrt (d : ℝ) / ν) ^ (2 * d ^ 2 * m ^ 2) *
            Real.exp (-(γ * (m : ℝ) / 3) * (q : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left h12 (le_of_lt h3pos)
      _ < 1 := by linarith
  have hexists : ∃ Uvec : Fin (n / k) → G, Uvec ∉ ⋃ Y ∈ T, badY Y := by
    by_contra hall
    push Not at hall
    have huniv : (⋃ Y ∈ T, badY Y) = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv, measure_univ] at htotal_lt_one
    exact lt_irrefl 1 htotal_lt_one
  obtain ⟨Uvec, hUvec⟩ := hexists
  refine ⟨Uvec, fun Y hY ↦ ?_⟩
  have hnot : Uvec ∉ badY Y := fun h ↦ hUvec (Set.mem_biUnion hY h)
  refine ⟨Finset.univ.filter fun i : Fin (n / k) ↦ ∃ j : Fin k, Uvec i ∈ A Y j,
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, ?_⟩
  simpa [badY] using hnot

/-! ### Theorem 3.3: Incompressibility of the JRS Ensemble -/

/-- Single-subspace Haar concentration bound (Steps 2–3 of Theorem 3.3): for every fixed
block-diagonal projection `blockDiagProj₀ j` and subspace `Y` of dimension `≤ d`, the Haar measure
of unitaries `U` with `subspaceSeminorm ((U P_j Uᴴ) ⊗ I) Y ≥ δ₀` is at most `exp(-γ * m)`. -/
private lemma thm_3_3_single_bound {δ₀ γ : ℝ} {k m d : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hd : 0 < d) (hkm : k ∣ m)
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt1 : δ₀ < 1)
    (hγ_def : γ = δ₀ ^ 2 / (8 * 768))
    (hm_ge4 : 4 ≤ m)
    (hk_lb : (k : ℝ) ≥ 4 / δ₀)
    (hm_lb3 : (m : ℝ) > 2 + (d : ℝ) / γ * Real.log (16 / δ₀))
    (blockEquiv₀ : Fin k × Fin (m / k) ≃ Fin m)
    [MeasurableSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    (η : Measure (Matrix.unitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure η] [Measure.IsHaarMeasure η] [η.IsMulRightInvariant]
    (Y : Submodule ℂ (EuclideanSpace ℂ (Fin m × Fin (d * m))))
    (hY_dim : Module.finrank ℂ Y ≤ d) (j : Fin k) :
    η {U : Matrix.unitaryGroup (Fin m) ℂ |
        subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) *
          (Matrix.diagonal fun t : Fin m ↦ if (blockEquiv₀.symm t).1 = j then (1 : ℂ) else 0) *
          (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) Y ≥
          δ₀} ≤ ENNReal.ofReal (Real.exp (-γ * (m : ℝ))) := by
  have hℓ_pos : 0 < m / k := Nat.div_pos (Nat.le_of_dvd hm hkm) hk
  have hℓm : m / k ≤ m := Nat.div_le_self m k
  have hdm_pos : 0 < d * m := Nat.mul_pos hd hm
  let blockDiagProj₀ : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.diagonal fun t : Fin m ↦ if (blockEquiv₀.symm t).1 = j then (1 : ℂ) else 0
  have hblock_perm : ∃ Q : Matrix.unitaryGroup (Fin m) ℂ,
      blockDiagProj₀ = (Q : Matrix (Fin m) (Fin m) ℂ) * rankProj m (m / k) *
        (Q : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
    let e₀ : Fin k × Fin (m / k) ≃ Fin m :=
      finProdFinEquiv.trans (finCongr (by rw [mul_comm]; exact Nat.div_mul_cancel hkm))
    let σ : Equiv.Perm (Fin m) :=
      (e₀.symm.trans (Equiv.prodCongr (Equiv.swap (⟨0, hk⟩ : Fin k) j)
        (Equiv.refl (Fin (m / k))))).trans blockEquiv₀
    let Qmat : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b ↦ if a = σ b then (1 : ℂ) else 0
    have hQ : Qmat ∈ Matrix.unitaryGroup (Fin m) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Qmat,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (σ.symm a)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : b ≠ a := Ne.symm hab
          simp [hab, hne]
      · intro x _ hx
        have hne : a ≠ σ x := fun he ↦ hx (by rw [he, Equiv.symm_apply_apply])
        simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    refine ⟨⟨Qmat, hQ⟩, ?_⟩
    have hiff : ∀ t : Fin m, (blockEquiv₀.symm (σ t)).1 = j ↔ t.val < m / k := by
      intro t
      have h1 : (blockEquiv₀.symm (σ t)).1 = Equiv.swap (⟨0, hk⟩ : Fin k) j (e₀.symm t).1 := by
        simp [σ]
      rw [h1]
      have h2 : (e₀.symm t).1 = ⟨0, hk⟩ ↔ t.val < m / k := by
        constructor
        · intro he
          have ht : t = e₀ (e₀.symm t) := (e₀.apply_symm_apply t).symm
          have hv : t.val = (e₀.symm t).1.val * (m / k) + (e₀.symm t).2.val := by
            conv_lhs => rw [ht]
            simp [e₀, finProdFinEquiv]; ring
          rw [hv, he]
          simp
        · intro hlt
          by_contra hne
          have hpos : 1 ≤ (e₀.symm t).1.val := Nat.pos_of_ne_zero (fun h0 ↦ hne (Fin.ext h0))
          have ht : t = e₀ (e₀.symm t) := (e₀.apply_symm_apply t).symm
          have hv : t.val = (e₀.symm t).1.val * (m / k) + (e₀.symm t).2.val := by
            conv_lhs => rw [ht]
            simp [e₀, finProdFinEquiv]; ring
          have hge : m / k ≤ t.val := by
            calc m / k = 1 * (m / k) := (one_mul _).symm
              _ ≤ (e₀.symm t).1.val * (m / k) := Nat.mul_le_mul_right _ hpos
              _ ≤ (e₀.symm t).1.val * (m / k) + (e₀.symm t).2.val := Nat.le_add_right _ _
              _ = t.val := hv.symm
          omega
      constructor
      · intro hsw
        have : (e₀.symm t).1 = ⟨0, hk⟩ := by
          have := congrArg (Equiv.swap (⟨0, hk⟩ : Fin k) j) hsw
          simpa using this
        exact h2.mp this
      · intro hlt
        rw [h2.mpr hlt, Equiv.swap_apply_left]
    ext a b
    simp only [blockDiagProj₀, rankProj_eq, Matrix.diagonal_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Qmat, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm b)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (σ.symm a)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          have heq := hiff (σ.symm a)
          rw [Equiv.apply_symm_apply] at heq
          by_cases h : (blockEquiv₀.symm a).1 = j
          · simp [h, heq.mp h]
          · simp [h, mt heq.mpr h]
        · have hne : σ.symm a ≠ σ.symm b := fun h ↦ hab (σ.symm.injective h)
          simp [hab, hne]
      · intro x _ hx
        have hne : a ≠ σ x := fun he ↦ hx (by rw [he, Equiv.symm_apply_apply])
        simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · intro y _ hy
      have hne : b ≠ σ y := fun he ↦ hy (by rw [he, Equiv.symm_apply_apply])
      simp [hne]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  obtain ⟨Q, hQ⟩ := hblock_perm
  let s : Set (Matrix.unitaryGroup (Fin m) ℂ) :=
    {U : Matrix.unitaryGroup (Fin m) ℂ |
      subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * rankProj m (m / k) *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) Y ≥ δ₀}
  have hpre : {U : Matrix.unitaryGroup (Fin m) ℂ |
      subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * blockDiagProj₀ *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) Y ≥ δ₀} =
      (fun U : Matrix.unitaryGroup (Fin m) ℂ ↦ U * Q) ⁻¹' s := by
    ext U
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, s, hQ, Submonoid.coe_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hs_meas : MeasurableSet s :=
    (isClosed_le continuous_const (continuous_subspaceSeminorm_unitary_conj
      (rankProj m (m / k)) (isMeasurementOp_rankProj m (m / k)) Y)).measurableSet
  have hright : η ((fun U ↦ U * Q) ⁻¹' s) = η s :=
    ((MeasurePreserving.id η).mul_right η Q).measure_preimage hs_meas.nullMeasurableSet
  change η {U : Matrix.unitaryGroup (Fin m) ℂ |
      subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * blockDiagProj₀ *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) Y ≥ δ₀} ≤ _
  rw [hpre, hright]
  by_cases hY0 : Module.finrank ℂ Y = 0
  · have hbot : Y = ⊥ := Submodule.finrank_eq_zero.mp hY0
    have hempty : s = ∅ := by
      ext U
      simp only [s, hbot, subspaceSeminorm_bot, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le]
      exact hδ₀_pos
    rw [hempty, measure_empty]
    exact zero_le
  · have hd'_pos : 0 < Module.finrank ℂ Y := Nat.pos_of_ne_zero hY0
    let α : ℝ := δ₀ * (k : ℝ)
    have hα_ge4 : 4 ≤ α := by
      have := (div_le_iff₀ hδ₀_pos).mp hk_lb
      simpa [α, mul_comm] using this
    have hα_gt2 : 2 < α := by linarith
    have hℓ_cast : ((m / k : ℕ) : ℝ) = (m : ℝ) / (k : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hkm' : ((m / k : ℕ) : ℝ) * (k : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hkm
      exact eq_div_of_mul_eq hk_ne hkm'
    have hαℓm : α * ((m / k : ℕ) : ℝ) / (m : ℝ) = δ₀ := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [hℓ_cast]
      simp only [α]
      field_simp [hm_ne, hk_ne]
    have hcond : (α - 2) ^ 2 * ((m / k : ℕ) : ℝ) ^ 2 * ((m : ℝ) - 2) ≥
        4 * 384 * (Module.finrank ℂ Y : ℝ) * (m : ℝ) ^ 2 *
          Real.log (8 * (m : ℝ) / (α * ((m / k : ℕ) : ℝ))) := by
      have h8eq : 8 * (m : ℝ) / (α * ((m / k : ℕ) : ℝ)) = 8 / δ₀ := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        rw [← hαℓm]
        field_simp [hm_ne]
      rw [h8eq]
      have hα2 : α / 2 ≤ α - 2 := by linarith
      have hα2_sq : α ^ 2 / 4 ≤ (α - 2) ^ 2 := by nlinarith
      have hprod_eq : (α ^ 2 / 4) * ((m / k : ℕ) : ℝ) ^ 2 = (δ₀ ^ 2 / 4) * (m : ℝ) ^ 2 := by
        rw [hℓ_cast]; simp only [α]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        field_simp [hk_ne]
      have hm2_pos : 0 < (m : ℝ) - 2 := by
        have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
        linarith
      have hd'_real : (Module.finrank ℂ Y : ℝ) ≤ (d : ℝ) := by exact_mod_cast hY_dim
      have hlog_le : Real.log (8 / δ₀) ≤ Real.log (16 / δ₀) := by
        apply Real.log_le_log (by positivity)
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hδ₀_pos)
      have hlog_pos : 0 < Real.log (8 / δ₀) := by
        apply Real.log_pos
        rw [one_lt_div hδ₀_pos]; linarith
      have hstep1 : (δ₀ ^ 2 / 4) * (m : ℝ) ^ 2 * ((m : ℝ) - 2) ≥
          4 * 384 * (d : ℝ) * (m : ℝ) ^ 2 * Real.log (16 / δ₀) := by
        have hm3' : (d : ℝ) / γ * Real.log (16 / δ₀) < (m : ℝ) - 2 := by linarith
        have hmul := mul_lt_mul_of_pos_left hm3'
          (show 0 < (δ₀ ^ 2 / 4) * (m : ℝ) ^ 2 by positivity)
        have hsimp : (δ₀ ^ 2 / 4) * (m : ℝ) ^ 2 * ((d : ℝ) / γ * Real.log (16 / δ₀)) =
            4 * 384 * (d : ℝ) * (m : ℝ) ^ 2 * Real.log (16 / δ₀) := by
          rw [hγ_def]
          have hδ2 : δ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hδ₀_pos.ne'
          field_simp [hδ2]; ring
        linarith
      have hstep2 : 4 * 384 * (Module.finrank ℂ Y : ℝ) * (m : ℝ) ^ 2 * Real.log (8 / δ₀) ≤
          4 * 384 * (d : ℝ) * (m : ℝ) ^ 2 * Real.log (16 / δ₀) := by
        have h1 : (Module.finrank ℂ Y : ℝ) * Real.log (8 / δ₀) ≤
            (d : ℝ) * Real.log (16 / δ₀) :=
          mul_le_mul hd'_real hlog_le (le_of_lt hlog_pos) (Nat.cast_nonneg d)
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤
          4 * 384 * (m : ℝ) ^ 2 by positivity)
        linarith only [h2]
      have hstep3 : (δ₀ ^ 2 / 4) * (m : ℝ) ^ 2 * ((m : ℝ) - 2) ≤
          (α - 2) ^ 2 * ((m / k : ℕ) : ℝ) ^ 2 * ((m : ℝ) - 2) := by
        rw [← hprod_eq]
        have h1 := mul_le_mul_of_nonneg_right hα2_sq
          (show (0 : ℝ) ≤ ((m / k : ℕ) : ℝ) ^ 2 * ((m : ℝ) - 2) by positivity)
        linarith only [h1]
      linarith only [hstep1, hstep2, hstep3]
    have hlem := lemma_3_2_main hm hd'_pos hℓ_pos hdm_pos hℓm η Y rfl hα_gt2 hcond
    rw [hαℓm] at hlem
    refine hlem.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hα2 : α / 2 ≤ α - 2 := by linarith only [hα_ge4]
    have hα2_sq : α ^ 2 / 4 ≤ (α - 2) ^ 2 := by nlinarith only [hα2, hα_ge4]
    have hm2_ge : (m : ℝ) / 2 ≤ (m : ℝ) - 2 := by
      have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      linarith only [h4]
    have hnum_ge : γ * (m : ℝ) ≤
        ((α - 2) ^ 2 / 768) * ((m / k : ℕ) : ℝ) ^ 2 * ((m : ℝ) - 2) / (m : ℝ) ^ 2 := by
      have hprod_eq : (α ^ 2 / 4 / 768) * ((m / k : ℕ) : ℝ) ^ 2 * ((m : ℝ) / 2) / (m : ℝ) ^ 2 =
          γ * (m : ℝ) := by
        rw [hℓ_cast, hγ_def]; simp only [α]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        field_simp [hk_ne, hm_ne]; ring
      rw [← hprod_eq]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have h1 : α ^ 2 / 4 / 768 ≤ (α - 2) ^ 2 / 768 := by linarith
      have h2 : (α ^ 2 / 4 / 768) * ((m / k : ℕ) : ℝ) ^ 2 ≤
          ((α - 2) ^ 2 / 768) * ((m / k : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      exact mul_le_mul h2 hm2_ge (by positivity) (by positivity)
    linarith only [hnum_ge]

/-- **Theorem 3.3**:
For any `β ∈ (0, 1)`, `ε ∈ (0, 2)`, `ν ∈ (0, 1 - ε / 2)`, and positive integers `k, m, n, d` with
`k ∣ m` and `k ∣ n` satisfying the four parameter inequalities of Theorem 3.3, there exists an
ensemble `E : JrsEnsemble k m n` of `n` quantum states in `D(ℂ^m)` such that for every family of
`d`-dimensional input states `σ_{ij} ∈ D(ℂ^d)` and every quantum channel `Ψ : L(ℂ^d) → L(ℂ^m)`,
strictly more than `β * n` pairs `(i, j)` satisfy `‖ρ_{ij} - Ψ(σ_{ij})‖_tr > ε`. -/
theorem thm_3_3_compression {β ε ν : ℝ} {k m n d : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (_hε2 : ε < 2)
    (hν0 : 0 < ν) (hν1 : ν < 1 - ε / 2)
    (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hkm : k ∣ m) (hkn : k ∣ n)
    (hk_lb : (k : ℝ) ≥ 4 / (1 - ε / 2 - ν))
    (hm_lb1 : (m : ℝ) > (3 / ((1 - ε / 2 - ν) ^ 2 / (8 * 768))) *
      Real.log (Real.exp 1 / (1 - β)))
    (hm_lb2 : (m : ℝ) > (3 / ((1 - ε / 2 - ν) ^ 2 / (8 * 768))) * Real.log (k : ℝ))
    (hm_lb3 : (m : ℝ) > 2 + (d : ℝ) / ((1 - ε / 2 - ν) ^ 2 / (8 * 768)) *
      Real.log (16 / (1 - ε / 2 - ν)))
    (hn_lb : (n : ℝ) > (6 * (k : ℝ) * (d : ℝ) ^ 2 * (m : ℝ)) /
      (((1 - ε / 2 - ν) ^ 2 / (8 * 768)) * (1 - β)) *
      Real.log (8 * Real.sqrt (d : ℝ) / ν)) :
    ∃ E : JrsEnsemble k m n,
      ∀ (σ : Fin (n / k) → Fin k → Matrix (Fin d) (Fin d) ℂ),
        (∀ i j, IsDensityMatrix (σ i j)) →
        ∀ Ψ : QuantumChannel (Fin d) (Fin m),
          ((Finset.univ.filter fun p : Fin (n / k) × Fin k ↦
            ε < (E.state p.1 p.2 - Ψ (σ p.1 p.2)).traceNorm).card : ℝ) > β * (n : ℝ) := by
  classical
  set δ₀ : ℝ := 1 - ε / 2 - ν with hδ₀_def
  set γ : ℝ := δ₀ ^ 2 / (8 * 768) with hγ_def
  have hδ₀_pos : 0 < δ₀ := by linarith
  have hδ₀_lt1 : δ₀ < 1 := by linarith
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < 1 / 6144 := by
    have : δ₀ ^ 2 < 1 := by nlinarith
    rw [hγ_def]; linarith
  have h1β_pos : 0 < 1 - β := by linarith
  -- Basic dimension facts: `m ≥ 4`, `ℓ = m / k > 0`, `r = n / k > 0`.
  have hm_ge4 : 4 ≤ m := by
    have he : Real.exp 1 / (1 - β) > Real.exp 1 := by
      rw [gt_iff_lt, lt_div_iff₀ h1β_pos]
      nlinarith [Real.exp_pos 1]
    have hlog_gt1 : 1 < Real.log (Real.exp 1 / (1 - β)) := by
      have h := Real.log_lt_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at h
    have h3γ : (3 / γ) > 18432 := by
      rw [gt_iff_lt, lt_div_iff₀ hγ_pos]; linarith
    have hm_real : (m : ℝ) > 18432 := by nlinarith
    have : (4 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hℓ_pos : 0 < m / k := Nat.div_pos (Nat.le_of_dvd hm hkm) hk
  have hr_pos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn hkn) hk
  have hℓm : m / k ≤ m := Nat.div_le_self m k
  have hdm_pos : 0 < d * m := Nat.mul_pos hd hm
  -- Step 1: Build the finite net `T` of subspaces of `ℂ^m ⊗ ℂ^{d*m}` via Lemma 3.1.
  let q_dim : ℕ := m * (d * m)
  have hd_le_q : d ≤ q_dim := by
    calc d = 1 * (d * 1) := by ring
      _ ≤ m * (d * m) := Nat.mul_le_mul hm (Nat.mul_le_mul_left d hm)
  have hν_hi : ν ≤ 8 * Real.sqrt (d : ℝ) := by
    have hsd : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      simpa using Real.sqrt_le_sqrt this
    linarith
  obtain ⟨T₀, hT₀_dim, hT₀_card, hT₀_cov⟩ := lemma_3_1_subspace_net hd hd_le_q hν0 hν_hi
  let e_st : (Fin m × (Fin d × Fin m)) ≃ Fin q_dim :=
    (Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finProdFinEquiv
  let e_prod : (Fin m × Fin (d * m)) ≃ (Fin m × (Fin d × Fin m)) :=
    Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv.symm
  let e_fin : (Fin m × Fin (d * m)) ≃ Fin q_dim := e_prod.trans e_st
  let T : Finset (Submodule ℂ (EuclideanSpace ℂ (Fin m × Fin (d * m)))) :=
    T₀.image (fun B ↦ B.map (euclidReindex e_fin.symm).toLinearMap)
  have hT_dim : ∀ Y ∈ T, Module.finrank ℂ Y ≤ d := by
    intro Y hY
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
    rw [LinearEquiv.finrank_map_eq (euclidReindex e_fin.symm).toLinearEquiv]
    exact hT₀_dim B hB
  have hT_card : (T.card : ℝ) ≤ (8 * Real.sqrt (d : ℝ) / ν) ^ (2 * d ^ 2 * m ^ 2) := by
    have hle : (T.card : ℝ) ≤ (T₀.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have hexp : 2 * q_dim * d = 2 * d ^ 2 * m ^ 2 := by simp only [q_dim]; ring
    rw [hexp] at hT₀_card
    exact hle.trans hT₀_card
  -- Fixed block diagonal projection `blockDiagProj₀ j` independent of any `E`.
  let blockEquiv₀ : Fin k × Fin (m / k) ≃ Fin m :=
    (Equiv.prodComm (Fin k) (Fin (m / k))).trans
      (finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel hkm)))
  let blockDiagProj₀ : Fin k → Matrix (Fin m) (Fin m) ℂ := fun j ↦
    Matrix.diagonal fun t : Fin m ↦ if (blockEquiv₀.symm t).1 = j then (1 : ℂ) else 0
  -- Step 2: Haar probability measure `η` on `U(ℂ^m)` and product measure `μ_prod` on
  -- `U(ℂ^m)^{n/k}`.
  let : MeasurableSpace (Matrix.unitaryGroup (Fin m) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin m) ℂ) := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin m) ℂ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let η : Measure (Matrix.unitaryGroup (Fin m) ℂ) := Measure.haarMeasure K₀
  have : IsProbabilityMeasure η :=
    ⟨by simpa [K₀] using (Measure.haarMeasure_self (K₀ := K₀))⟩
  have : Measure.IsHaarMeasure η := Measure.isHaarMeasure_haarMeasure K₀
  have : η.IsMulRightInvariant := Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure η
  -- Step 3: For each `Y ∈ T` and `j : Fin k`, bound `η (A_j Y) ≤ exp(-γ * m)`.
  have hsingle_Yj : ∀ Y ∈ T, ∀ j : Fin k,
      η {U : Matrix.unitaryGroup (Fin m) ℂ |
          subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * blockDiagProj₀ j *
            (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) Y ≥
            δ₀} ≤ ENNReal.ofReal (Real.exp (-γ * (m : ℝ))) := fun Y hY j ↦
    thm_3_3_single_bound hk hm hd hkm hδ₀_pos hδ₀_lt1 hγ_def hm_ge4 hk_lb hm_lb3
      blockEquiv₀ η Y (hT_dim Y hY) j
  -- Step 4 & 5: Apply the product-measure union bound to obtain a good tuple `Uvec`.
  let A_bad : Submodule ℂ (EuclideanSpace ℂ (Fin m × Fin (d * m))) → Fin k →
      Set (Matrix.unitaryGroup (Fin m) ℂ) := fun Y j ↦
    {U : Matrix.unitaryGroup (Fin m) ℂ |
      subspaceSeminorm (((U : Matrix (Fin m) (Fin m) ℂ) * blockDiagProj₀ j *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⊗ₖ
        (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) Y ≥ δ₀}
  obtain ⟨Uvec, hUvec⟩ := thm_3_3_prob_union_bound η hβ0 hβ1 hν0 hk hm hn hd hkn hγ_pos
    hm_lb1 hm_lb2 hn_lb T hT_card A_bad hsingle_Yj
  let q : ℕ := Nat.ceil ((1 - β) * ((n / k : ℕ) : ℝ))
  have hq_ge1 : 1 ≤ q := by
    have hpos : 0 < (1 - β) * ((n / k : ℕ) : ℝ) :=
      mul_pos h1β_pos (Nat.cast_pos.mpr hr_pos)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  let E : JrsEnsemble k m n :=
    { k_pos := hk, m_pos := hm, n_pos := hn, k_dvd_m := hkm, k_dvd_n := hkn,
      basisUnitary := Uvec }
  refine ⟨E, fun σ hσ Ψ ↦ ?_⟩
  -- Apply Stinespring isometry dilation to `Ψ`.
  obtain ⟨V₀, hV₀_iso, hV₀_eq⟩ := Ψ.exists_stinespring_isometry
  let V : Matrix (Fin m × Fin (d * m)) (Fin d) ℂ :=
    Matrix.reindex e_prod.symm (Equiv.refl (Fin d)) V₀
  have hV_iso : Vᴴ * V = 1 := by
    ext a b
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm]
    exact (Equiv.sum_comp e_prod (fun p ↦ star (V₀ p a) * V₀ p b)).trans
      (congrFun (congrFun hV₀_iso a) b)
  have hΨ_V : ∀ ω : Matrix (Fin d) (Fin d) ℂ,
      Ψ ω = partialTraceRight (densityConj V ω) := by
    intro ω
    rw [hV₀_eq ω]
    ext a b
    simp only [partialTraceRight_apply, densityConj_apply, V, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact (Equiv.sum_comp finProdFinEquiv.symm _).symm
  -- `X = range V` is a `d`-dimensional subspace of `ℂ^m ⊗ ℂ^{d*m}`; pick `Y ∈ T` approximating `X`.
  let X : Submodule ℂ (EuclideanSpace ℂ (Fin m × Fin (d * m))) := LinearMap.range V.toEuclideanLin
  have hX_dim : Module.finrank ℂ X = d := by
    have hinj : Function.Injective V.toEuclideanLin := by
      intro x y hxy
      have h1 : Vᴴ.toEuclideanLin (V.toEuclideanLin x) = Vᴴ.toEuclideanLin (V.toEuclideanLin y) :=
        congrArg _ hxy
      have hL : ∀ z : EuclideanSpace ℂ (Fin d), Vᴴ.toEuclideanLin (V.toEuclideanLin z) = z := by
        intro z; ext a; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hV_iso]
      rwa [hL, hL] at h1
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_fin]
  let X₀ : Submodule ℂ (EuclideanSpace ℂ (Fin q_dim)) := X.map (euclidReindex e_fin).toLinearMap
  have hX₀_dim : Module.finrank ℂ X₀ = d := by
    rw [LinearEquiv.finrank_map_eq (euclidReindex e_fin).toLinearEquiv, hX_dim]
  obtain ⟨B₀, hB₀_T₀, hB₀_approx⟩ := hT₀_cov X₀ hX₀_dim
  let Y : Submodule ℂ (EuclideanSpace ℂ (Fin m × Fin (d * m))) :=
    B₀.map (euclidReindex e_fin.symm).toLinearMap
  have hY_T : Y ∈ T := Finset.mem_image.mpr ⟨B₀, hB₀_T₀, rfl⟩
  have hY_approx : ∀ M : Matrix (Fin m) (Fin m) ℂ, IsMeasurementOp M →
      |subspaceSeminorm (M ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) X -
        subspaceSeminorm (M ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) Y| ≤ ν := by
    intro M hM
    let M' : Matrix (Fin q_dim) (Fin q_dim) ℂ :=
      Matrix.reindex e_fin e_fin (M ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ))
    have hM' : IsMeasurementOp M' := by
      have h1 := hM.kronecker_one (κ := Fin (d * m))
      refine IsMeasurementOp.mk (h1.posSemidef.submatrix _) ?_
      rw [Matrix.le_iff]
      have hsub : (1 : Matrix (Fin q_dim) (Fin q_dim) ℂ) - M' =
          Matrix.reindex e_fin e_fin
            ((1 : Matrix (Fin m × Fin (d * m)) (Fin m × Fin (d * m)) ℂ) -
              (M ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ))) := by
        ext a b
        simp [M', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      rw [hsub]
      exact h1.one_sub_posSemidef.submatrix _
    have h1 : subspaceSeminorm M' X₀ =
        subspaceSeminorm (M ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) X :=
      subspaceSeminorm_reindex e_fin _ X
    have h2 : subspaceSeminorm M' B₀ =
        subspaceSeminorm (M ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) Y := by
      have h3 := subspaceSeminorm_reindex e_fin.symm M' B₀
      have h4 : Matrix.reindex e_fin.symm e_fin.symm M' =
          M ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ) := by
        ext a b; simp [M']
      rw [h4] at h3
      exact h3.symm
    rw [← h1, ← h2]
    exact hB₀_approx M' hM'
  -- Bound the number of bad pairs `(i, j)` where `‖M_{ij} ⊗ I‖_Y ≥ δ₀` by `(q - 1) * k < (1 - β) *
  -- n`.
  let badPairs := Finset.univ.filter fun p : Fin (n / k) × Fin k ↦
    δ₀ ≤ subspaceSeminorm (E.supportProj p.1 p.2 ⊗ₖ
      (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) Y
  let badI := Finset.univ.filter fun i : Fin (n / k) ↦
    ∃ j : Fin k, Uvec i ∈ A_bad Y j
  have hbadPairs_le : badPairs.card ≤ badI.card * k := by
    have hsub : badPairs ⊆ badI ×ˢ (Finset.univ : Finset (Fin k)) := by
      intro ⟨i, j⟩ hp
      simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_product, badI, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      refine ⟨j, ?_⟩
      rw [E.supportProj_eq, E.blockDiagProj_eq, E.blockEquiv_eq] at hp
      exact hp
    calc badPairs.card ≤ (badI ×ˢ (Finset.univ : Finset (Fin k))).card := Finset.card_le_card hsub
      _ = badI.card * k := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hbadI_lt : badI.card < q := by
    obtain ⟨S, hS_sub, hS_lt⟩ := hUvec Y hY_T
    exact (Finset.card_le_card fun i hi ↦ hS_sub i (Finset.mem_filter.mp hi).2).trans_lt hS_lt
  have hbadPairs_real_lt : (badPairs.card : ℝ) < (1 - β) * (n : ℝ) := by
    have h1 : badPairs.card ≤ (q - 1) * k := by
      have : badI.card ≤ q - 1 := Nat.le_sub_one_of_lt hbadI_lt
      exact hbadPairs_le.trans (Nat.mul_le_mul_right k this)
    have hq1_lt : ((q - 1 : ℕ) : ℝ) < (1 - β) * ((n / k : ℕ) : ℝ) := by
      have hpos : 0 < (1 - β) * ((n / k : ℕ) : ℝ) := mul_pos h1β_pos (Nat.cast_pos.mpr hr_pos)
      -- `q - 1 < (1 - β) * (n / k)` directly from `Nat.ceil_lt_add_one`!
      have hcl := Nat.ceil_lt_add_one (le_of_lt hpos)
      have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hq_ge1, Nat.cast_one]
      rw [hq_cast]
      linarith
    have hkn' : ((n / k : ℕ) : ℝ) * (k : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hkn
    calc (badPairs.card : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast h1
      _ < ((1 - β) * ((n / k : ℕ) : ℝ)) * (k : ℝ) :=
          mul_lt_mul_of_pos_right hq1_lt (Nat.cast_pos.mpr hk)
      _ = (1 - β) * (n : ℝ) := by rw [mul_assoc, hkn']
  -- Every good pair `(i, j) ∉ badPairs` satisfies `ε < ‖ρ_{ij} - Ψ(σ_{ij})‖_tr`!
  have hgood_sub : (Finset.univ \ badPairs) ⊆
      Finset.univ.filter fun p : Fin (n / k) × Fin k ↦
        ε < (E.state p.1 p.2 - Ψ (σ p.1 p.2)).traceNorm := by
    intro ⟨i, j⟩ hp
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, badPairs, Finset.mem_filter,
      not_le] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hX_lt : subspaceSeminorm (E.supportProj i j ⊗ₖ
        (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) X < 1 - ε / 2 := by
      have hap := hY_approx (E.supportProj i j) (E.isMeasurementOp_supportProj i j)
      linarith [(abs_le.mp hap).2]
    have htr_eq : (E.supportProj i j * Ψ (σ i j)).trace =
        ((E.supportProj i j ⊗ₖ (1 : Matrix (Fin (d * m)) (Fin (d * m)) ℂ)) *
          densityConj V (σ i j)).trace := by
      rw [hΨ_V]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [Ne.symm hc']
      · intro hc; exact absurd (Finset.mem_univ c) hc
    have htr_lt : ((E.supportProj i j * Ψ (σ i j)).trace).re < 1 - ε / 2 := by
      rw [htr_eq]
      exact (trace_kron_densityConj_le_subspaceSeminorm hV_iso
        (E.isMeasurementOp_supportProj i j) (hσ i j)).trans_lt hX_lt
    have hhh := abs_trace_mul_sub_le_half_traceNorm (E.isDensityMatrix_state i j)
      (Ψ.isDensityMatrix_map (hσ i j)) (E.isMeasurementOp_supportProj i j)
    have htr_state : (E.supportProj i j * E.state i j).trace = 1 :=
      E.trace_supportProj_mul_state i j
    have hre_ge : 1 - ((E.supportProj i j * Ψ (σ i j)).trace).re ≤
        ‖(E.supportProj i j * E.state i j).trace - (E.supportProj i j * Ψ (σ i j)).trace‖ := by
      rw [htr_state]
      have h1 := Complex.re_le_norm (1 - (E.supportProj i j * Ψ (σ i j)).trace)
      simpa using h1
    linarith
  have hcard_total : (Finset.univ : Finset (Fin (n / k) × Fin k)).card = n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.div_mul_cancel hkn]
  have hgood_card : (Finset.univ \ badPairs).card = n - badPairs.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, hcard_total]
  have hle_good : (n - badPairs.card : ℝ) ≤
      ((Finset.univ.filter fun p : Fin (n / k) × Fin k ↦
        ε < (E.state p.1 p.2 - Ψ (σ p.1 p.2)).traceNorm).card : ℝ) := by
    have h1 := Finset.card_le_card hgood_sub
    rw [hgood_card] at h1
    have hle_n : badPairs.card ≤ n :=
      (Finset.card_le_card (Finset.subset_univ _)).trans_eq hcard_total
    have hcast : ((n - badPairs.card : ℕ) : ℝ) = (n : ℝ) - (badPairs.card : ℝ) :=
      Nat.cast_sub hle_n
    rw [← hcast]
    exact_mod_cast h1
  linarith

end Papers.arxiv_1905_02110
