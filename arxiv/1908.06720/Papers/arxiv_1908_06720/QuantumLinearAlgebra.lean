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

public import Papers.arxiv_1908_06720.AmplitudeAmplification
public import Papers.arxiv_1908_06720.ChebyshevApproximation

import TauCeti.Analysis.Matrix.FunctionalCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Linear Algebra with Block Encodings (Section 2.4, Theorem 2)

Formalization of all three parts of Theorem 2 (`qlsa`, `main.tex:358-366`;
Chakraborty–Gilyén–Jeffery 2019, Gilyén–Su–Low–Wiebe 2019), built on
`ChebyshevApproximation`, `QuantumBlockEncoding`, and `AmplitudeAmplification`:

1. **Part 1 (`theorem2_qlsa_inversion`)**: Chebyshev odd inversion block encoding of
   `invPoly (κ * ζ) (ε / 2) (ζ⁻¹ • A)`, exact amplitude-amplification unitary preparing a unit
   state `ε`-close to `|A⁻¹ b⟩`, and the dyadic spectral-band VTAA cost bound
   `vtaaRmsTime / √vtaaSuccProb ≤ 12 (T_U κ ζ + T_b κ) (ln(κ ζ / ε) + 2)`.
2. **Part 2 (`theorem2_qlsa_mul`)**: uniform singular-value amplification (`ampPoly`) + exact
   amplitude-amplification unitary preparing a unit state `ε`-close to `|A b⟩` in `r` Grover
   rounds with total cost `O((T_U κ ζ + T_b κ) (ln(κ ζ / ε) + 2)²)`.
3. **Part 3 (`theorem2_qlsa_norm_est`)**: discrete QAE phase-grid estimators `Λ_mul`, `Λ_inv`
   from `Cslib.Quantum.measureProb` (for `A`) and `vtaaSuccProb` (for `A⁻¹`) satisfying
   `(1 - ε) ‖𝒜 b‖ ≤ Λ ≤ (1 + ε) ‖𝒜 b‖` with cost `O((T_U + T_b) (κ ζ / ε) (ln(κ ζ / ε) + 2))`.

## Main results

* `theorem2_qlsa_inversion`: Theorem 2, Part 1 (`main.tex:361-362`).
* `theorem2_qlsa_mul`: Theorem 2, Part 2 (`main.tex:363`).
* `theorem2_qlsa_norm_est`: Theorem 2, Part 3 (`main.tex:364`).
* `witness_theorem2_nonvacuous`: unconditional non-diagonal `2 × 2` witness for all 3 parts.
-/

public section

namespace Papers.arxiv_1908_06720

open scoped Matrix
open Cslib.Quantum

/-! ### Theorem 2 (`qlsa`, `main.tex:358-366`): Parts 1, 2, 3 -/

/-- **Theorem 2, Part 1** (`qlsa`, `main.tex:358-362`): given `IsWellConditionedSymm A κ` (`n > 0`),
a `(ζ, ℓ)` block encoding `U` of `A` (cost `T_U`), a unit vector `b ∈ ℝ^n` (cost `T_b`), and
accuracy `ε ∈ (0, 1]`:
1. The Chebyshev odd inversion polynomial `Q = invPoly (κ * ζ) (ε / 2)` has degree
   `≤ 12 κ ζ (ln(2 κ ζ / ε) + 2)` and admits an explicit `(1, ℓ + 1)` unitary block encoding
   `U_inv` of `cfc Q.eval (ζ⁻¹ • A)`.
2. Exact amplitude amplification prepares a unit state `ε`-close to
   `ancillaZeroEmbed (padState hn' (normalizedRealState (A⁻¹ b)))`.
3. The dyadic spectral-band VTAA complexity satisfies
   `vtaaRmsTime / √vtaaSuccProb ≤ 12 (T_U κ ζ + T_b κ) (ln(κ ζ / ε) + 2)`. -/
theorem theorem2_qlsa_inversion {n ℓ : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {κ ζ ε T_U T_b : ℝ}
    {U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ}
    (hA : IsWellConditionedSymm A κ) (hU : IsBlockEncoding A ζ ℓ U)
    {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ = 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hTU : 0 ≤ T_U) (hTb : 0 ≤ T_b) :
    let hHerm : A.IsHermitian := isHermitian_of_isSymm hA.1
    let Q := invPoly (κ * ζ) (ε / 2)
    let M_inv := cfc Q.eval (ζ⁻¹ • A)
    (Q.natDegree : ℝ) ≤ 12 * (κ * ζ) * (Real.log (2 * κ * ζ / ε) + 2) ∧
    (∃ (U_inv : Matrix.unitaryGroup (Fin (2 ^ (ℓ + 1))) ℂ),
      IsBlockEncoding M_inv 1 (ℓ + 1) U_inv) ∧
    (∃ (hn' : n ≤ 2 ^ (ℓ + 1)) (r : ℕ) (ψ' : EuclideanSpace ℂ (Bool × Fin (2 ^ (ℓ + 1))))
        (W : Matrix.unitaryGroup (Bool × Fin (2 ^ (ℓ + 1))) ℂ),
      r ≤ ⌈Real.pi / (4 * ‖Matrix.toEuclideanLin M_inv b‖)⌉₊ ∧
      ‖ψ'‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (n := Bool × Fin (2 ^ (ℓ + 1))) (𝕜 := ℂ) W.1 ψ' -
        ancillaZeroEmbed (padState hn' (normalizedRealState (Matrix.toEuclideanLin A⁻¹ b)))‖ ≤ ε) ∧
    vtaaRmsTime hHerm b κ ζ ε T_U T_b / Real.sqrt (vtaaSuccProb A b κ) ≤
      12 * (T_U * κ * ζ + T_b * κ) * (Real.log (κ * ζ / ε) + 2) := by
  intro hHerm Q M_inv
  have hζ : 0 < ζ := hU.2.1
  have hκζ : 1 ≤ κ * ζ := one_le_kappa_mul_zeta hn hA hU
  have hε2 : 0 < ε / 2 := by positivity
  have hε2_le1 : ε / 2 ≤ 1 := by linarith
  have hdeg : (Q.natDegree : ℝ) ≤ 12 * (κ * ζ) * (Real.log (2 * κ * ζ / ε) + 2) := by
    have h1 : (Q.natDegree : ℝ) ≤ (2 * invPolyD (κ * ζ) (ε / 2) + 1 : ℝ) := by
      exact_mod_cast invPoly_natDegree_le (κ * ζ) (ε / 2)
    have h2 := invPoly_deg_bound hκζ hε2 hε2_le1
    have harg : κ * ζ / (ε / 2) = 2 * κ * ζ / ε := by ring
    rw [harg] at h2
    exact h1.trans h2
  have hM_eq : M_inv = cfc (fun t ↦ Q.eval (ζ⁻¹ * t)) A := cfc_smul_eq hHerm Q.eval
  have hM_symm : M_inv.IsSymm := by
    rw [hM_eq]
    unfold Matrix.IsSymm
    rw [← Matrix.cfc_transpose, hA.1]
  have hM_norm : matOpNorm M_inv ≤ 1 := by
    rw [hM_eq]
    refine matOpNorm_cfc_le hHerm zero_le_one fun i ↦ ?_
    have heig_le : |hHerm.eigenvalues i| ≤ ζ := by
      have h1 : |hHerm.eigenvalues i| ≤ matOpNorm A := by
        let v := hHerm.eigenvectorBasis i
        have hv : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
        have hAv : Matrix.toEuclideanLin A v = hHerm.eigenvalues i • v := by
          ext j; rw [toEuclideanLin_ofLp]
          exact congrArg (fun g : Fin n → ℝ ↦ g j) (hHerm.mulVec_eigenvectorBasis i)
        have h := norm_toEuclideanLin_le A v
        rw [hAv, norm_smul, Real.norm_eq_abs, hv, mul_one, mul_one] at h
        exact h
      exact h1.trans hU.opNorm_le
    have harg_le1 : |ζ⁻¹ * hHerm.eigenvalues i| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hζ)]
      exact (inv_mul_le_one₀ hζ).mpr heig_le
    exact invPoly_abs_le_one hε2 hε2_le1 (abs_le.mp harg_le1)
  have hDim : 2 * n ≤ 2 ^ (ℓ + 1) := by
    have hle : n ≤ 2 ^ ℓ := hU.2.2.1
    rw [pow_succ']; omega
  rcases exists_blockEncoding_of_opNorm_le hM_symm zero_lt_one hM_norm hDim with ⟨U_inv, hU_inv⟩
  set sc : ℝ := invPolyScale (κ * ζ) (ε / 2) / ζ
  have hsc_pos : 0 < sc := div_pos (invPolyScale_pos _ _) hζ
  have herr_vec : ‖sc • Matrix.toEuclideanLin M_inv b - Matrix.toEuclideanLin A⁻¹ b‖ ≤
      ε / (4 * ζ) := by
    have hsub_eq : sc • Matrix.toEuclideanLin M_inv b - Matrix.toEuclideanLin A⁻¹ b =
        Matrix.toEuclideanLin (cfc (fun t ↦ sc * Q.eval (ζ⁻¹ * t) - t⁻¹) A) b := by
      rw [hM_eq, inv_eq_cfc_inv hA]
      have hlin : sc • cfc (fun t : ℝ ↦ Q.eval (ζ⁻¹ * t)) A - cfc (fun t : ℝ ↦ t⁻¹) A =
          cfc (fun t : ℝ ↦ sc * Q.eval (ζ⁻¹ * t) - t⁻¹) A := by
        apply Matrix.toEuclideanLin.injective
        apply hHerm.eigenvectorBasis.toBasis.ext
        intro i
        simp only [OrthonormalBasis.coe_toBasis]
        have hAeig : Matrix.toEuclideanLin A (hHerm.eigenvectorBasis i) =
            hHerm.eigenvalues i • hHerm.eigenvectorBasis i := by
          ext j; rw [toEuclideanLin_ofLp]
          exact congrArg (fun g : Fin n → ℝ ↦ g j) (hHerm.mulVec_eigenvectorBasis i)
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          hHerm.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hAeig, smul_smul, sub_smul]
        rfl
      rw [← hlin, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [hsub_eq]
    have hop : matOpNorm (cfc (fun t ↦ sc * Q.eval (ζ⁻¹ * t) - t⁻¹) A) ≤ ε / (4 * ζ) := by
      refine matOpNorm_cfc_le hHerm (by positivity) fun i ↦ ?_
      have hlo_t : 1 / (κ * ζ) ≤ |ζ⁻¹ * hHerm.eigenvalues i| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hζ)]
        have hlo := (hA.2.2 i).1
        calc 1 / (κ * ζ) = ζ⁻¹ * (1 / κ) := by field_simp
          _ ≤ ζ⁻¹ * |hHerm.eigenvalues i| := mul_le_mul_of_nonneg_left hlo (by positivity)
      have hhi_t : |ζ⁻¹ * hHerm.eigenvalues i| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hζ)]
        have h1 : |hHerm.eigenvalues i| ≤ matOpNorm A := by
          let v := hHerm.eigenvectorBasis i
          have hv : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
          have hAv : Matrix.toEuclideanLin A v = hHerm.eigenvalues i • v := by
            ext j; rw [toEuclideanLin_ofLp]
            exact congrArg (fun g : Fin n → ℝ ↦ g j) (hHerm.mulVec_eigenvectorBasis i)
          have h := norm_toEuclideanLin_le A v
          rw [hAv, norm_smul, Real.norm_eq_abs, hv, mul_one, mul_one] at h
          exact h
        exact (inv_mul_le_one₀ hζ).mpr (h1.trans hU.opNorm_le)
      have happ := invPoly_approx_inv hκζ hε2 hε2_le1 hlo_t hhi_t
      have hrew : sc * Q.eval (ζ⁻¹ * hHerm.eigenvalues i) - (hHerm.eigenvalues i)⁻¹ =
          ζ⁻¹ * (invPolyScale (κ * ζ) (ε / 2) * Q.eval (ζ⁻¹ * hHerm.eigenvalues i) -
            (ζ⁻¹ * hHerm.eigenvalues i)⁻¹) := by
        dsimp only [sc]; field_simp
      rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hζ)]
      calc ζ⁻¹ * |invPolyScale (κ * ζ) (ε / 2) * Q.eval (ζ⁻¹ * hHerm.eigenvalues i) -
              (ζ⁻¹ * hHerm.eigenvalues i)⁻¹|
          ≤ ζ⁻¹ * ((ε / 2) / 2) := mul_le_mul_of_nonneg_left happ (by positivity)
        _ = ε / (4 * ζ) := by ring
    have hnorm := norm_toEuclideanLin_le (cfc (fun t ↦ sc * Q.eval (ζ⁻¹ * t) - t⁻¹) A) b
    rw [hb, mul_one] at hnorm
    exact hnorm.trans hop
  have hinv_ge1 : 1 ≤ ‖Matrix.toEuclideanLin A⁻¹ b‖ := (spectral_norm_bounds hA hb).1
  have hinv_ge_invζ : 1 / ζ ≤ ‖Matrix.toEuclideanLin A⁻¹ b‖ := inv_zeta_le_norm_inv_mul hA hU hb
  have hinv_ne : Matrix.toEuclideanLin A⁻¹ b ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hinv_ge1)
  have hscM_ne : sc • Matrix.toEuclideanLin M_inv b ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg] at herr_vec
    have hlt : ε / (4 * ζ) < 1 / ζ := by
      rw [div_lt_div_iff₀ (by positivity) hζ]; nlinarith
    linarith
  have hMb_ne : Matrix.toEuclideanLin M_inv b ≠ 0 := fun h0 ↦ hscM_ne (by rw [h0, smul_zero])
  have hnorm_diff :
      ‖normalizedRealState (Matrix.toEuclideanLin M_inv b) -
        normalizedRealState (Matrix.toEuclideanLin A⁻¹ b)‖ ≤ ε := by
    rw [← normalizedRealState_smul_pos hsc_pos (Matrix.toEuclideanLin M_inv b),
      norm_normalizedRealState_sub]
    calc ‖‖sc • Matrix.toEuclideanLin M_inv b‖⁻¹ • (sc • Matrix.toEuclideanLin M_inv b) -
            ‖Matrix.toEuclideanLin A⁻¹ b‖⁻¹ • Matrix.toEuclideanLin A⁻¹ b‖
        ≤ 2 * ‖sc • Matrix.toEuclideanLin M_inv b - Matrix.toEuclideanLin A⁻¹ b‖ /
            ‖Matrix.toEuclideanLin A⁻¹ b‖ := norm_normalize_sub_le hscM_ne hinv_ne
      _ ≤ 2 * (ε / (4 * ζ)) / (1 / ζ) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left herr_vec (by norm_num))
              (by positivity) hinv_ge_invζ
      _ = ε / 2 := by field_simp; ring
      _ ≤ ε := by linarith
  rcases amplify_blockEncoding_output hU_inv hb hMb_ne with ⟨hn', r, ψ', W, hr, hψ', hW⟩
  rw [div_one] at hr
  refine ⟨hdeg, ⟨U_inv, hU_inv⟩, ⟨hn', r, ψ', W, hr, hψ', ?_⟩,
    vtaa_rms_div_sqrt_succ_le hA hb hζ hκζ hε hε1 hTU hTb⟩
  rw [hW, ancillaZeroEmbed_sub, padState_sub, norm_ancillaZeroEmbed, norm_padState]
  exact hnorm_diff

/-- **Theorem 2, Part 2** (`qlsa`, `main.tex:358-363`): given `IsWellConditionedSymm A κ` (`n > 0`),
a `(ζ, ℓ)` block encoding `U` of `A` (cost `T_U`), a unit vector `b ∈ ℝ^n` (cost `T_b`), and
accuracy `ε ∈ (0, 1]`, there exist a polynomial block encoding of degree `d` (`d = 1` when `ζ < 2`,
else `ampPoly`), an exact amplitude-amplification unitary `W` using `r` Grover rounds preparing a
unit state `ε`-close to `|A b⟩ = normalizedRealState (A b)`, and total cost
`r * (T_U * d + T_b) ≤ 1728 * (T_U * κ * ζ + T_b * κ) * (ln(κ ζ / ε) + 2)²`. -/
theorem theorem2_qlsa_mul {n ℓ : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {κ ζ ε T_U T_b : ℝ}
    {U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ}
    (hA : IsWellConditionedSymm A κ) (hU : IsBlockEncoding A ζ ℓ U)
    {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ = 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hTU : 0 ≤ T_U) (hTb : 0 ≤ T_b) :
    ∃ (ℓ' r d : ℕ) (hn' : n ≤ 2 ^ ℓ')
      (ψ' : EuclideanSpace ℂ (Bool × Fin (2 ^ ℓ')))
      (W : Matrix.unitaryGroup (Bool × Fin (2 ^ ℓ')) ℂ),
      ‖ψ'‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (n := Bool × Fin (2 ^ ℓ')) (𝕜 := ℂ) W.1 ψ' -
        ancillaZeroEmbed (padState hn' (normalizedRealState (Matrix.toEuclideanLin A b)))‖ ≤ ε ∧
      (r : ℝ) * (T_U * (d : ℝ) + T_b) ≤
        1728 * (T_U * κ * ζ + T_b * κ) * (Real.log (κ * ζ / ε) + 2) ^ 2 := by
  have hHerm : A.IsHermitian := isHermitian_of_isSymm hA.1
  have hκ : 1 ≤ κ := hA.2.1
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hζ : 0 < ζ := hU.2.1
  have hκζ : 1 ≤ κ * ζ := one_le_kappa_mul_zeta hn hA hU
  have hlog_nn : 0 ≤ Real.log (κ * ζ / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
  have hAb_lo : 1 / κ ≤ ‖Matrix.toEuclideanLin A b‖ := (spectral_norm_bounds hA hb).2.2.1
  have hAb_ne : Matrix.toEuclideanLin A b ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hAb_lo)
  by_cases hζ2 : ζ < 2
  · rcases amplify_blockEncoding_output hU hb hAb_ne with ⟨hn', r, ψ', W, hr, hψ', hW⟩
    refine ⟨ℓ, r, 1, hn', ψ', W, hψ', ?_, ?_⟩
    · rw [hW, sub_self, norm_zero]; exact le_of_lt hε
    · have hr_le : (r : ℝ) ≤ 2 * κ * ζ := by
        have h1 : (r : ℝ) ≤ (⌈Real.pi / (4 * (‖Matrix.toEuclideanLin A b‖ / ζ))⌉₊ : ℝ) :=
          Nat.cast_le.mpr hr
        have hlt := Nat.ceil_lt_add_one
          (show 0 ≤ Real.pi / (4 * (‖Matrix.toEuclideanLin A b‖ / ζ)) by positivity)
        have hdiv : Real.pi / (4 * (‖Matrix.toEuclideanLin A b‖ / ζ)) ≤ Real.pi * κ * ζ / 4 := by
          have ha : 1 / (κ * ζ) ≤ ‖Matrix.toEuclideanLin A b‖ / ζ := by
            rw [show 1 / (κ * ζ) = (1 / κ) / ζ by ring]
            exact div_le_div_of_nonneg_right hAb_lo (le_of_lt hζ)
          calc Real.pi / (4 * (‖Matrix.toEuclideanLin A b‖ / ζ))
              ≤ Real.pi / (4 * (1 / (κ * ζ))) :=
                div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity)
                  (mul_le_mul_of_nonneg_left ha (by norm_num))
            _ = Real.pi * κ * ζ / 4 := by field_simp
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpi_le : Real.pi * κ * ζ / 4 ≤ κ * ζ := by nlinarith
        linarith
      have hcost1 : (r : ℝ) * (T_U * (1 : ℕ) + T_b) ≤ 4 * (T_U * κ * ζ + T_b * κ) := by
        simp only [Nat.cast_one, mul_one]
        have hmul : (r : ℝ) * (T_U + T_b) ≤ (2 * κ * ζ) * (T_U + T_b) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
        have hTb_le : 2 * κ * ζ * T_b ≤ 4 * T_b * κ := by
          have h1 : ζ * (2 * κ * T_b) ≤ 2 * (2 * κ * T_b) :=
            mul_le_mul_of_nonneg_right (le_of_lt hζ2) (by positivity)
          linarith
        nlinarith [mul_nonneg hTU (show 0 ≤ κ * ζ by positivity)]
      have hsq4 : (4 : ℝ) ≤ (Real.log (κ * ζ / ε) + 2) ^ 2 := by nlinarith
      calc (r : ℝ) * (T_U * ((1 : ℕ) : ℝ) + T_b)
          ≤ 4 * (T_U * κ * ζ + T_b * κ) := hcost1
        _ ≤ 1728 * (T_U * κ * ζ + T_b * κ) * (Real.log (κ * ζ / ε) + 2) ^ 2 := by
            nlinarith [show 0 ≤ T_U * κ * ζ + T_b * κ by positivity]
  · have hζ_ge2 : 2 ≤ ζ := le_of_not_gt hζ2
    have hζ1 : 1 ≤ ζ := by linarith
    set ε' : ℝ := ε / (2 * κ)
    have hε' : 0 < ε' := by positivity
    have hε'1 : ε' ≤ 1 := by
      dsimp only [ε']; rw [div_le_one (by positivity)]; linarith
    set P : Polynomial ℝ := ampPoly ζ ε'
    set L : ℝ := ampPolyScale ζ ε'
    set d : ℕ := 2 * ampPolyD ζ ε' + 1
    set M_mul : Matrix (Fin n) (Fin n) ℝ := cfc P.eval (ζ⁻¹ • A)
    have hL_pos : 0 < L := ampPolyScale_pos hζ1 ε'
    have hL_ge2 : 2 ≤ L := ampPolyScale_ge_two hζ_ge2
    have hM_eq : M_mul = cfc (fun t ↦ P.eval (ζ⁻¹ * t)) A := cfc_smul_eq hHerm P.eval
    have hM_symm : M_mul.IsSymm := by
      rw [hM_eq]; unfold Matrix.IsSymm; rw [← Matrix.cfc_transpose, hA.1]
    have hM_norm : matOpNorm M_mul ≤ 1 := by
      rw [hM_eq]
      refine matOpNorm_cfc_le hHerm zero_le_one fun i ↦ ?_
      have harg : |ζ⁻¹ * hHerm.eigenvalues i| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hζ)]
        exact (inv_mul_le_one₀ hζ).mpr ((hA.2.2 i).2.trans hζ1)
      exact ampPoly_abs_le_one hζ1 hε' hε'1 (abs_le.mp harg)
    have hDim : 2 * n ≤ 2 ^ (ℓ + 1) := by
      have hle : n ≤ 2 ^ ℓ := hU.2.2.1; rw [pow_succ']; omega
    rcases exists_blockEncoding_of_opNorm_le hM_symm zero_lt_one hM_norm hDim with ⟨U_mul, hU_mul⟩
    have herr_vec : ‖L • Matrix.toEuclideanLin M_mul b - Matrix.toEuclideanLin A b‖ ≤
        ε / (4 * κ) := by
      have hsub_eq : L • Matrix.toEuclideanLin M_mul b - Matrix.toEuclideanLin A b =
          Matrix.toEuclideanLin (cfc (fun t ↦ L * P.eval (ζ⁻¹ * t) - t) A) b := by
        rw [hM_eq]
        have hlin : L • cfc (fun t ↦ P.eval (ζ⁻¹ * t)) A - A =
            cfc (fun t ↦ L * P.eval (ζ⁻¹ * t) - t) A := by
          apply Matrix.toEuclideanLin.injective
          apply hHerm.eigenvectorBasis.toBasis.ext
          intro i
          simp only [OrthonormalBasis.coe_toBasis]
          have hAeig : Matrix.toEuclideanLin A (hHerm.eigenvectorBasis i) =
              hHerm.eigenvalues i • hHerm.eigenvectorBasis i := by
            ext j; rw [toEuclideanLin_ofLp]
            exact congrArg (fun g : Fin n → ℝ ↦ g j) (hHerm.mulVec_eigenvectorBasis i)
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            hHerm.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hAeig, hAeig, smul_smul, sub_smul]
          rfl
        rw [← hlin, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
      rw [hsub_eq]
      have hop : matOpNorm (cfc (fun t ↦ L * P.eval (ζ⁻¹ * t) - t) A) ≤ ε / (4 * κ) := by
        refine matOpNorm_cfc_le hHerm (by positivity) fun i ↦ ?_
        have hx_le : |ζ⁻¹ * hHerm.eigenvalues i| ≤ 1 / ζ := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hζ), one_div]
          calc ζ⁻¹ * |hHerm.eigenvalues i| ≤ ζ⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left (hA.2.2 i).2 (by positivity)
            _ = ζ⁻¹ := mul_one _
        have happ := ampPoly_approx_mul hζ1 hε' hε'1 hx_le
        have hzx : ζ * (ζ⁻¹ * hHerm.eigenvalues i) = hHerm.eigenvalues i := by field_simp
        rw [hzx] at happ
        exact happ.trans_eq (by dsimp only [ε']; ring)
      have hnorm := norm_toEuclideanLin_le (cfc (fun t ↦ L * P.eval (ζ⁻¹ * t) - t) A) b
      rw [hb, mul_one] at hnorm
      exact hnorm.trans hop
    have hLM_lo : 1 / (2 * κ) ≤ ‖L • Matrix.toEuclideanLin M_mul b‖ := by
      have htri := abs_norm_sub_norm_le (L • Matrix.toEuclideanLin M_mul b)
        (Matrix.toEuclideanLin A b)
      have h1 := (abs_le.mp (htri.trans herr_vec)).1
      have hε4 : ε / (4 * κ) ≤ 1 / (2 * κ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hhalf : 1 / κ - 1 / (2 * κ) = 1 / (2 * κ) := by ring
      linarith
    have hLM_ne : L • Matrix.toEuclideanLin M_mul b ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hLM_lo)
    have hMb_ne : Matrix.toEuclideanLin M_mul b ≠ 0 := fun h0 ↦ hLM_ne (by rw [h0, smul_zero])
    have hMb_lo : 1 / (2 * κ * L) ≤ ‖Matrix.toEuclideanLin M_mul b‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL_pos] at hLM_lo
      rw [show 1 / (2 * κ * L) = (1 / (2 * κ)) / L by ring, div_le_iff₀ hL_pos]
      linarith
    have hnorm_diff :
        ‖normalizedRealState (Matrix.toEuclideanLin M_mul b) -
          normalizedRealState (Matrix.toEuclideanLin A b)‖ ≤ ε := by
      rw [← normalizedRealState_smul_pos hL_pos (Matrix.toEuclideanLin M_mul b),
        norm_normalizedRealState_sub]
      calc ‖‖L • Matrix.toEuclideanLin M_mul b‖⁻¹ • (L • Matrix.toEuclideanLin M_mul b) -
              ‖Matrix.toEuclideanLin A b‖⁻¹ • Matrix.toEuclideanLin A b‖
          ≤ 2 * ‖L • Matrix.toEuclideanLin M_mul b - Matrix.toEuclideanLin A b‖ /
              ‖Matrix.toEuclideanLin A b‖ := norm_normalize_sub_le hLM_ne hAb_ne
        _ ≤ 2 * (ε / (4 * κ)) / (1 / κ) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left herr_vec (by norm_num))
                (by positivity) hAb_lo
        _ = ε / 2 := by field_simp; ring
        _ ≤ ε := by linarith
    rcases amplify_blockEncoding_output hU_mul hb hMb_ne with ⟨hn', r, ψ', W, hr, hψ', hW⟩
    refine ⟨ℓ + 1, r, d, hn', ψ', W, hψ', ?_, ?_⟩
    · rw [hW, ancillaZeroEmbed_sub, padState_sub, norm_ancillaZeroEmbed, norm_padState]
      exact hnorm_diff
    · have hlog_shift : Real.log (ζ / ε') + 2 ≤ 2 * (Real.log (κ * ζ / ε) + 2) := by
        have harg : ζ / ε' = 2 * (κ * ζ / ε) := by dsimp only [ε']; field_simp
        rw [harg, Real.log_mul (by norm_num) (by positivity)]
        have hlog2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith
      have hL_le : L ≤ 16 * (Real.log (κ * ζ / ε) + 2) :=
        (ampPolyScale_le hζ1 hε' hε'1).trans (by linarith)
      have hd_le : (d : ℝ) ≤ 36 * ζ * (Real.log (κ * ζ / ε) + 2) := by
        have h1 : (d : ℝ) = (2 * ampPolyD ζ ε' + 1 : ℝ) := by dsimp only [d]; push_cast; ring
        rw [h1]
        calc (2 * ampPolyD ζ ε' + 1 : ℝ)
            ≤ 18 * ζ * (Real.log (ζ / ε') + 2) := ampPoly_deg_bound hζ1 hε' hε'1
          _ ≤ 18 * ζ * (2 * (Real.log (κ * ζ / ε) + 2)) :=
              mul_le_mul_of_nonneg_left hlog_shift (by positivity)
          _ = 36 * ζ * (Real.log (κ * ζ / ε) + 2) := by ring
      have hr_le : (r : ℝ) ≤ 3 * κ * L := by
        have h1 : (r : ℝ) ≤ (⌈Real.pi / (4 * (‖Matrix.toEuclideanLin M_mul b‖ / 1))⌉₊ : ℝ) :=
          Nat.cast_le.mpr hr
        rw [div_one] at h1
        have hlt := Nat.ceil_lt_add_one
          (show 0 ≤ Real.pi / (4 * ‖Matrix.toEuclideanLin M_mul b‖) by positivity)
        have hdiv : Real.pi / (4 * ‖Matrix.toEuclideanLin M_mul b‖) ≤ Real.pi * κ * L / 2 := by
          calc Real.pi / (4 * ‖Matrix.toEuclideanLin M_mul b‖)
              ≤ Real.pi / (4 * (1 / (2 * κ * L))) :=
                div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity)
                  (mul_le_mul_of_nonneg_left hMb_lo (by norm_num))
            _ = Real.pi * κ * L / 2 := by field_simp; ring
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpi_le : Real.pi * κ * L / 2 ≤ 2 * κ * L := by
          have := mul_le_mul_of_nonneg_right (le_of_lt hpi4) (le_of_lt (mul_pos hκ_pos hL_pos))
          linarith
        have h1le : (1 : ℝ) ≤ κ * L := one_le_mul_of_one_le_of_one_le hκ (by linarith)
        linarith
      have hr_bound : (r : ℝ) ≤ 48 * κ * (Real.log (κ * ζ / ε) + 2) := by
        calc (r : ℝ) ≤ 3 * κ * L := hr_le
          _ ≤ 3 * κ * (16 * (Real.log (κ * ζ / ε) + 2)) :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = 48 * κ * (Real.log (κ * ζ / ε) + 2) := by ring
      have hcost_in : T_U * (d : ℝ) + T_b ≤
          (36 * T_U * ζ + T_b) * (Real.log (κ * ζ / ε) + 2) := by
        have h1 : T_U * (d : ℝ) ≤ T_U * (36 * ζ * (Real.log (κ * ζ / ε) + 2)) :=
          mul_le_mul_of_nonneg_left hd_le hTU
        have h2 : T_b ≤ T_b * (Real.log (κ * ζ / ε) + 2) :=
          le_mul_of_one_le_right hTb (by linarith)
        linarith
      calc (r : ℝ) * (T_U * (d : ℝ) + T_b)
          ≤ (48 * κ * (Real.log (κ * ζ / ε) + 2)) *
              ((36 * T_U * ζ + T_b) * (Real.log (κ * ζ / ε) + 2)) :=
            mul_le_mul hr_bound hcost_in (by positivity) (by positivity)
        _ = (1728 * T_U * κ * ζ + 48 * T_b * κ) * (Real.log (κ * ζ / ε) + 2) ^ 2 := by ring
        _ ≤ 1728 * (T_U * κ * ζ + T_b * κ) * (Real.log (κ * ζ / ε) + 2) ^ 2 := by
            have hcoeff : 1728 * T_U * κ * ζ + 48 * T_b * κ ≤ 1728 * (T_U * κ * ζ + T_b * κ) := by
              linarith [mul_nonneg hTb (le_of_lt hκ_pos)]
            exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-- **Theorem 2, Part 3** (`qlsa`, `main.tex:358, 364`): for `𝒜 ∈ {A, A⁻¹}`, given
`IsWellConditionedSymm A κ` (`n > 0`), a `(ζ, ℓ)` block encoding `U` of `A` (cost `T_U`), a unit
vector `b ∈ ℝ^n` (cost `T_b`), and `ε ∈ (0, 1]`, there exist discrete QAE phase-grid estimators
`Λ_mul`, `Λ_inv` derived directly from `Cslib.Quantum.measureProb` (for `A`) and `vtaaSuccProb`
(for `A⁻¹`) satisfying:
* `(1 - ε) ‖A b‖ ≤ Λ_mul ≤ (1 + ε) ‖A b‖` with QAE query cost
  `≤ 3 (T_U + T_b) (κ ζ / ε)`;
* `(1 - ε) ‖A⁻¹ b‖ ≤ Λ_inv ≤ (1 + ε) ‖A⁻¹ b‖` with VTAA-QAE query cost
  `≤ 36 (T_U + T_b) (κ ζ / ε) (ln(κ ζ / ε) + 2)`. -/
theorem theorem2_qlsa_norm_est {n ℓ : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {κ ζ ε T_U T_b : ℝ}
    {U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ}
    (hA : IsWellConditionedSymm A κ) (hU : IsBlockEncoding A ζ ℓ U)
    {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ = 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hTU : 0 ≤ T_U) (hTb : 0 ≤ T_b) :
    let hHerm : A.IsHermitian := isHermitian_of_isSymm hA.1
    (∃ (hn' : n ≤ 2 ^ ℓ) (M_mul : ℕ) (Λ_mul : ℝ),
      Λ_mul = ζ * Real.sin (qaePhaseEst M_mul
        (Real.arcsin (Real.sqrt (measureProb
          (Matrix.toEuclideanCLM (n := Fin (2 ^ ℓ)) (𝕜 := ℂ) U.1
            (padState hn' (realToComplexVec b)))
          (ancillaZeroSet hn'))))) ∧
      (1 - ε) * ‖Matrix.toEuclideanLin A b‖ ≤ Λ_mul ∧
      Λ_mul ≤ (1 + ε) * ‖Matrix.toEuclideanLin A b‖ ∧
      (M_mul : ℝ) * (T_U + T_b) ≤ 3 * (T_U + T_b) * (κ * ζ / ε)) ∧
    (∃ (M_inv : ℕ) (Λ_inv : ℝ),
      Λ_inv = κ * Real.sin (qaePhaseEst M_inv
        (Real.arcsin (Real.sqrt (vtaaSuccProb A b κ)))) ∧
      (1 - ε) * ‖Matrix.toEuclideanLin A⁻¹ b‖ ≤ Λ_inv ∧
      Λ_inv ≤ (1 + ε) * ‖Matrix.toEuclideanLin A⁻¹ b‖ ∧
      (M_inv : ℝ) * vtaaRmsTime hHerm b κ ζ ε T_U T_b ≤
        36 * (T_U + T_b) * (κ * ζ / ε) * (Real.log (κ * ζ / ε) + 2)) := by
  intro hHerm
  have hκ : 1 ≤ κ := hA.2.1
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hζ : 0 < ζ := hU.2.1
  have hκζ : 1 ≤ κ * ζ := one_le_kappa_mul_zeta hn hA hU
  have hlog_nn : 0 ≤ Real.log (κ * ζ / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
  have hbounds := spectral_norm_bounds hA hb
  constructor
  · rcases blockEncoding_padState_measureProb hU b with ⟨hn', _, hprob⟩
    set M_mul : ℕ := max 1 ⌈Real.pi * κ * ζ / (4 * ε)⌉₊
    have hM1 : 1 ≤ M_mul := le_max_left _ _
    set p_mul : ℝ := measureProb
      (Matrix.toEuclideanCLM (n := Fin (2 ^ ℓ)) (𝕜 := ℂ) U.1
        (padState hn' (realToComplexVec b)))
      (ancillaZeroSet hn')
    have hsqrt_p : Real.sqrt p_mul = ‖Matrix.toEuclideanLin A b‖ / ζ := by
      rw [hprob, Real.sqrt_sq (by positivity)]
    have ha_le1 : ‖Matrix.toEuclideanLin A b‖ / ζ ≤ 1 := by
      have hle := norm_toEuclideanLin_le A b
      rw [hb, mul_one] at hle
      exact (div_le_one hζ).mpr (hle.trans hU.opNorm_le)
    have hθ0 : 0 ≤ Real.arcsin (Real.sqrt p_mul) := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
    have hθ1 : Real.arcsin (Real.sqrt p_mul) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    set Λ_mul : ℝ := ζ * Real.sin (qaePhaseEst M_mul (Real.arcsin (Real.sqrt p_mul)))
    have herr : |Λ_mul - ‖Matrix.toEuclideanLin A b‖| ≤ ε * ‖Matrix.toEuclideanLin A b‖ := by
      have hsin_eq :
          Real.sin (Real.arcsin (Real.sqrt p_mul)) = ‖Matrix.toEuclideanLin A b‖ / ζ := by
        have hnn : 0 ≤ ‖Matrix.toEuclideanLin A b‖ / ζ := div_nonneg (norm_nonneg _) (le_of_lt hζ)
        rw [hsqrt_p, Real.sin_arcsin (by linarith) ha_le1]
      have hdiff : Λ_mul - ‖Matrix.toEuclideanLin A b‖ =
          ζ * (Real.sin (qaePhaseEst M_mul (Real.arcsin (Real.sqrt p_mul))) -
            Real.sin (Real.arcsin (Real.sqrt p_mul))) := by
        dsimp only [Λ_mul]; rw [hsin_eq]; field_simp
      rw [hdiff, abs_mul, abs_of_pos hζ]
      have hqae := qaePhaseEst_sin_error hM1 hθ0 hθ1
      have hM_ge : Real.pi * κ * ζ / (4 * ε) ≤ (M_mul : ℝ) := by
        calc Real.pi * κ * ζ / (4 * ε) ≤ (⌈Real.pi * κ * ζ / (4 * ε)⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (M_mul : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
      have hstep : ζ * (Real.pi / (4 * (M_mul : ℝ))) ≤ ε / κ := by
        have hM_pos : (0 : ℝ) < M_mul := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM1)
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hκ_pos]
        have h1 := (div_le_iff₀ (by positivity : 0 < 4 * ε)).mp hM_ge
        linarith
      calc ζ * |Real.sin (qaePhaseEst M_mul (Real.arcsin (Real.sqrt p_mul))) -
              Real.sin (Real.arcsin (Real.sqrt p_mul))|
          ≤ ζ * (Real.pi / (4 * (M_mul : ℝ))) := mul_le_mul_of_nonneg_left hqae (le_of_lt hζ)
        _ ≤ ε / κ := hstep
        _ = ε * (1 / κ) := by ring
        _ ≤ ε * ‖Matrix.toEuclideanLin A b‖ := mul_le_mul_of_nonneg_left hbounds.2.2.1 (le_of_lt hε)
    refine ⟨hn', M_mul, Λ_mul, rfl, (abs_le.mp herr).1 |> fun h ↦ by linarith,
      (abs_le.mp herr).2 |> fun h ↦ by linarith, ?_⟩
    have hM_le : (M_mul : ℝ) ≤ 3 * (κ * ζ / ε) := by
      have hκζε : 1 ≤ κ * ζ / ε := (one_le_div hε).mpr (by linarith)
      dsimp only [M_mul]
      rcases max_cases 1 ⌈Real.pi * κ * ζ / (4 * ε)⌉₊ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; simp only [Nat.cast_one]; linarith
      · rw [h]
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ Real.pi * κ * ζ / (4 * ε) by positivity)
        have hpi4 : Real.pi * κ * ζ / (4 * ε) ≤ κ * ζ / ε := by
          rw [show Real.pi * κ * ζ / (4 * ε) = (Real.pi / 4) * (κ * ζ / ε) by ring]
          have hpi : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
          nlinarith
        linarith
    calc (M_mul : ℝ) * (T_U + T_b)
        ≤ (3 * (κ * ζ / ε)) * (T_U + T_b) := mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = 3 * (T_U + T_b) * (κ * ζ / ε) := by ring
  · set p_inv : ℝ := vtaaSuccProb A b κ
    have hsqrt_p : Real.sqrt p_inv = ‖Matrix.toEuclideanLin A⁻¹ b‖ / κ :=
      sqrt_vtaaSuccProb A b hκ_pos
    have hsqrt_pos : 0 < Real.sqrt p_inv := by
      rw [hsqrt_p]; exact div_pos (lt_of_lt_of_le zero_lt_one hbounds.1) hκ_pos
    have hsqrt_le1 : Real.sqrt p_inv ≤ 1 := by
      rw [hsqrt_p]; exact (div_le_one hκ_pos).mpr hbounds.2.1
    set M_inv : ℕ := max 1 ⌈Real.pi / (4 * ε * Real.sqrt p_inv)⌉₊
    have hM1 : 1 ≤ M_inv := le_max_left _ _
    have hθ0 : 0 ≤ Real.arcsin (Real.sqrt p_inv) := Real.arcsin_nonneg.mpr (le_of_lt hsqrt_pos)
    have hθ1 : Real.arcsin (Real.sqrt p_inv) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    set Λ_inv : ℝ := κ * Real.sin (qaePhaseEst M_inv (Real.arcsin (Real.sqrt p_inv)))
    have herr : |Λ_inv - ‖Matrix.toEuclideanLin A⁻¹ b‖| ≤ ε * ‖Matrix.toEuclideanLin A⁻¹ b‖ := by
      have hsin_eq : Real.sin (Real.arcsin (Real.sqrt p_inv)) =
          ‖Matrix.toEuclideanLin A⁻¹ b‖ / κ := by
        rw [Real.sin_arcsin (by linarith) hsqrt_le1, hsqrt_p]
      have hdiff : Λ_inv - ‖Matrix.toEuclideanLin A⁻¹ b‖ =
          κ * (Real.sin (qaePhaseEst M_inv (Real.arcsin (Real.sqrt p_inv))) -
            Real.sin (Real.arcsin (Real.sqrt p_inv))) := by
        dsimp only [Λ_inv]; rw [hsin_eq]; field_simp
      rw [hdiff, abs_mul, abs_of_pos hκ_pos]
      have hqae := qaePhaseEst_sin_error hM1 hθ0 hθ1
      have hM_ge : Real.pi / (4 * ε * Real.sqrt p_inv) ≤ (M_inv : ℝ) := by
        calc Real.pi / (4 * ε * Real.sqrt p_inv)
            ≤ (⌈Real.pi / (4 * ε * Real.sqrt p_inv)⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (M_inv : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
      have hstep : κ * (Real.pi / (4 * (M_inv : ℝ))) ≤ ε * ‖Matrix.toEuclideanLin A⁻¹ b‖ := by
        have hM_pos : (0 : ℝ) < M_inv := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM1)
        have h1 := (div_le_iff₀ (by positivity : 0 < 4 * ε * Real.sqrt p_inv)).mp hM_ge
        have h2 : Real.pi / (4 * (M_inv : ℝ)) ≤ ε * Real.sqrt p_inv := by
          rw [div_le_iff₀ (by positivity)]; linarith
        calc κ * (Real.pi / (4 * (M_inv : ℝ)))
            ≤ κ * (ε * Real.sqrt p_inv) := mul_le_mul_of_nonneg_left h2 (le_of_lt hκ_pos)
          _ = ε * ‖Matrix.toEuclideanLin A⁻¹ b‖ := by rw [hsqrt_p]; field_simp
      exact (mul_le_mul_of_nonneg_left hqae (le_of_lt hκ_pos)).trans hstep
    refine ⟨M_inv, Λ_inv, rfl, (abs_le.mp herr).1 |> fun h ↦ by linarith,
      (abs_le.mp herr).2 |> fun h ↦ by linarith, ?_⟩
    have hM_le : (M_inv : ℝ) ≤ 3 / (ε * Real.sqrt p_inv) := by
      have hinv1 : 1 ≤ 1 / (ε * Real.sqrt p_inv) :=
        (one_le_div (by positivity)).mpr (by nlinarith)
      dsimp only [M_inv]
      rcases max_cases 1 ⌈Real.pi / (4 * ε * Real.sqrt p_inv)⌉₊ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; simp only [Nat.cast_one]
        linarith [show 3 / (ε * Real.sqrt p_inv) = 3 * (1 / (ε * Real.sqrt p_inv)) by ring]
      · rw [h]
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ Real.pi / (4 * ε * Real.sqrt p_inv) by positivity)
        have hpi : Real.pi / (4 * ε * Real.sqrt p_inv) ≤ 1 / (ε * Real.sqrt p_inv) := by
          rw [show Real.pi / (4 * ε * Real.sqrt p_inv) = (Real.pi / 4) * (1 / (ε * Real.sqrt p_inv))
            by ring]
          have hpi4 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
          nlinarith
        linarith [show 3 / (ε * Real.sqrt p_inv) = 3 * (1 / (ε * Real.sqrt p_inv)) by ring]
    have hvtaa_zeta : vtaaRmsTime hHerm b κ ζ ε T_U T_b / Real.sqrt p_inv ≤
        12 * (T_U + T_b) * κ * ζ * (Real.log (κ * ζ / ε) + 2) := by
      have hrms_raw := vtaaRmsTime_le hA hb hζ hκζ hε hε1 hTU hTb
      have hinv_ge_invζ : 1 / ζ ≤ ‖Matrix.toEuclideanLin A⁻¹ b‖ := inv_zeta_le_norm_inv_mul hA hU hb
      have hinv_pos : 0 < ‖Matrix.toEuclideanLin A⁻¹ b‖ :=
        lt_of_lt_of_le (by positivity) hinv_ge_invζ
      rw [hsqrt_p]
      calc vtaaRmsTime hHerm b κ ζ ε T_U T_b / (‖Matrix.toEuclideanLin A⁻¹ b‖ / κ)
          ≤ (T_b + 12 * T_U * ζ * (Real.log (κ * ζ / ε) + 2) *
              ‖Matrix.toEuclideanLin A⁻¹ b‖) / (‖Matrix.toEuclideanLin A⁻¹ b‖ / κ) :=
            div_le_div_of_nonneg_right hrms_raw (by positivity)
        _ = T_b * κ / ‖Matrix.toEuclideanLin A⁻¹ b‖ +
            12 * T_U * κ * ζ * (Real.log (κ * ζ / ε) + 2) := by
            field_simp [ne_of_gt hinv_pos, ne_of_gt hκ_pos]
        _ ≤ T_b * κ / (1 / ζ) + 12 * T_U * κ * ζ * (Real.log (κ * ζ / ε) + 2) := by gcongr
        _ = T_b * κ * ζ + 12 * T_U * κ * ζ * (Real.log (κ * ζ / ε) + 2) := by field_simp
        _ ≤ 12 * (T_U + T_b) * κ * ζ * (Real.log (κ * ζ / ε) + 2) := by
            nlinarith [show 0 ≤ T_b * κ * ζ by positivity]
    calc (M_inv : ℝ) * vtaaRmsTime hHerm b κ ζ ε T_U T_b
        ≤ (3 / (ε * Real.sqrt p_inv)) * vtaaRmsTime hHerm b κ ζ ε T_U T_b :=
          mul_le_mul_of_nonneg_right hM_le (Real.sqrt_nonneg _)
      _ = (3 / ε) * (vtaaRmsTime hHerm b κ ζ ε T_U T_b / Real.sqrt p_inv) := by ring
      _ ≤ (3 / ε) * (12 * (T_U + T_b) * κ * ζ * (Real.log (κ * ζ / ε) + 2)) :=
          mul_le_mul_of_nonneg_left hvtaa_zeta (by positivity)
      _ = 36 * (T_U + T_b) * (κ * ζ / ε) * (Real.log (κ * ζ / ε) + 2) := by ring

/-! ### Unconditional Non-Degenerate Witness for Theorem 2 -/

/-- Unconditional non-degenerate witness for Theorem 2 (`qlsa`): non-diagonal `2 × 2` symmetric
matrix `A = !![3/4, 1/4; 1/4, 3/4]` (eigenvalues `1` and `1/2`, `κ = 2`), unit vector
`b = (3/5, -4/5)`, `(1, 2)` block encoding `U`, and precision `ε = 1/4`, jointly witnessing all
three parts of Theorem 2. -/
theorem witness_theorem2_nonvacuous :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (U : Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ)
      (b : EuclideanSpace ℝ (Fin 2)),
      A 0 1 ≠ 0 ∧ ‖b‖ = 1 ∧
      IsWellConditionedSymm A 2 ∧
      IsBlockEncoding A 1 2 U ∧
      (∃ (hn' : 2 ≤ 2 ^ 3) (ψ' : EuclideanSpace ℂ (Bool × Fin (2 ^ 3)))
          (W : Matrix.unitaryGroup (Bool × Fin (2 ^ 3)) ℂ),
        ‖ψ'‖ = 1 ∧
        ‖Matrix.toEuclideanCLM (n := Bool × Fin (2 ^ 3)) (𝕜 := ℂ) W.1 ψ' -
          ancillaZeroEmbed (padState hn' (normalizedRealState (Matrix.toEuclideanLin A⁻¹ b)))‖ ≤
            1 / 4) ∧
      (∃ (ℓ' : ℕ) (hn' : 2 ≤ 2 ^ ℓ')
          (ψ' : EuclideanSpace ℂ (Bool × Fin (2 ^ ℓ')))
          (W : Matrix.unitaryGroup (Bool × Fin (2 ^ ℓ')) ℂ),
        ‖ψ'‖ = 1 ∧
        ‖Matrix.toEuclideanCLM (n := Bool × Fin (2 ^ ℓ')) (𝕜 := ℂ) W.1 ψ' -
          ancillaZeroEmbed (padState hn' (normalizedRealState (Matrix.toEuclideanLin A b)))‖ ≤
            1 / 4) ∧
      (∃ (Λ_mul Λ_inv : ℝ),
        (3 / 4 : ℝ) * ‖Matrix.toEuclideanLin A b‖ ≤ Λ_mul ∧
        Λ_mul ≤ (5 / 4 : ℝ) * ‖Matrix.toEuclideanLin A b‖ ∧
        (3 / 4 : ℝ) * ‖Matrix.toEuclideanLin A⁻¹ b‖ ≤ Λ_inv ∧
        Λ_inv ≤ (5 / 4 : ℝ) * ‖Matrix.toEuclideanLin A⁻¹ b‖) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
  have hSymm : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hHerm : A.IsHermitian := isHermitian_of_isSymm hSymm
  have hWC : IsWellConditionedSymm A 2 := by
    refine ⟨hSymm, by norm_num, fun i ↦ ?_⟩
    dsimp only
    let v : EuclideanSpace ℝ (Fin 2) := hHerm.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
    have hv_sq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [hv, one_pow, Fin.sum_univ_two] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h.symm
    have hAv : Matrix.toEuclideanLin A v = hHerm.eigenvalues i • v := by
      ext j; rw [toEuclideanLin_ofLp]
      exact congrArg (fun g : Fin 2 → ℝ ↦ g j) (hHerm.mulVec_eigenvectorBasis i)
    have hray : inner ℝ v (Matrix.toEuclideanLin A v) = hHerm.eigenvalues i := by
      rw [hAv, inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
    have hquad : inner ℝ v (Matrix.toEuclideanLin A v) =
        1 / 2 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) + 1 / 4 * (v.ofLp 0 + v.ofLp 1) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      have h0 : (Matrix.toEuclideanLin A v).ofLp 0 = 3 / 4 * v.ofLp 0 + 1 / 4 * v.ofLp 1 := by
        rw [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num [A]
      have h1 : (Matrix.toEuclideanLin A v).ofLp 1 = 1 / 4 * v.ofLp 0 + 3 / 4 * v.ofLp 1 := by
        rw [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num [A]
      simp only [RCLike.inner_apply, conj_trivial, h0, h1]
      ring
    have heig_lo : 1 / 2 ≤ hHerm.eigenvalues i := by
      rw [← hray, hquad, hv_sq]; nlinarith [sq_nonneg (v.ofLp 0 + v.ofLp 1)]
    have heig_hi : hHerm.eigenvalues i ≤ 1 := by
      rw [← hray, hquad, hv_sq]; nlinarith [sq_nonneg (v.ofLp 0 - v.ofLp 1)]
    rw [abs_of_pos (by linarith : 0 < hHerm.eigenvalues i)]
    exact ⟨heig_lo, heig_hi⟩
  have hOp : matOpNorm A ≤ 1 := by
    have hA_cfc : A = cfc (id : ℝ → ℝ) A := by
      apply Matrix.toEuclideanLin.injective
      apply hHerm.eigenvectorBasis.toBasis.ext
      intro i
      simp only [OrthonormalBasis.coe_toBasis]
      have hAv : Matrix.toEuclideanLin A (hHerm.eigenvectorBasis i) =
          hHerm.eigenvalues i • hHerm.eigenvectorBasis i := by
        ext j; rw [toEuclideanLin_ofLp]
        exact congrArg (fun g : Fin 2 → ℝ ↦ g j) (hHerm.mulVec_eigenvectorBasis i)
      rw [hHerm.toEuclideanLin_cfc_apply_of_apply_eq_smul (id : ℝ → ℝ) hAv, hAv]; rfl
    rw [hA_cfc]
    exact matOpNorm_cfc_le hHerm zero_le_one fun i ↦ (hWC.2.2 i).2
  rcases exists_blockEncoding_of_opNorm_le hSymm zero_lt_one hOp (by norm_num : 2 * 2 ≤ 2 ^ 2)
    with ⟨U, hU⟩
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, -4 / 5]
  have hb : ‖b‖ = 1 := by
    have hsq : ‖b‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [b]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hpart1 := theorem2_qlsa_inversion (by norm_num : 0 < 2) hWC hU hb
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) le_rfl le_rfl
  have hpart2 := theorem2_qlsa_mul (by norm_num : 0 < 2) hWC hU hb
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) le_rfl le_rfl
  have hpart3 := theorem2_qlsa_norm_est (by norm_num : 0 < 2) hWC hU hb
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) le_rfl le_rfl
  rcases hpart1.2.2.1 with ⟨hn', _, ψ1, W1, _, hψ1, hW1⟩
  rcases hpart2 with ⟨ℓ', _, _, hn2, ψ2, W2, hψ2, hW2, _⟩
  rcases hpart3.1 with ⟨_, _, Λ_mul, _, hmul_lo, hmul_hi, _⟩
  rcases hpart3.2 with ⟨_, Λ_inv, _, hinv_lo, hinv_hi, _⟩
  refine ⟨A, U, b, by norm_num [A], hb, hWC, hU, ⟨hn', ψ1, W1, hψ1, hW1⟩,
    ⟨ℓ', hn2, ψ2, W2, hψ2, hW2⟩, ⟨Λ_mul, Λ_inv, ?_, ?_, ?_, ?_⟩⟩
  · linarith
  · linarith
  · linarith
  · linarith

end Papers.arxiv_1908_06720
