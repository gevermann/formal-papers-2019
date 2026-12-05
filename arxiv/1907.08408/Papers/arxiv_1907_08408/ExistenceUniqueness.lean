module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samik Pakhira, Snehasish Bose, Sk Monowar
   Hossein, "Solutions of a class of nonlinear matrix equations", arXiv:1907.08408,
   https://arxiv.org/abs/1907.08408. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_08408.Defs

import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Analysis.Matrix.Loewner.PowerLipschitz
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order

/-!
# Existence and Uniqueness Criteria for arXiv:1907.08408

Formalization of the Brouwer fixed-point existence theorems, the hypothesis-unsatisfiability
result and conditional uniqueness statement, and the spectral-scaling existence and contraction
uniqueness theorem (together with concrete `Fin 1` witnesses) for
`X ^ s + Aᴴ * X ^ (-t) * A + Bᴴ * X ^ (-p) * B = Q` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1907_08408.theorem3`
- `Papers.arxiv_1907_08408.theorem_existence_of_maxEigenvalue_gt_one`
- `Papers.arxiv_1907_08408.thm2_hypotheses_unsatisfiable`
- `Papers.arxiv_1907_08408.thm2`
- `Papers.arxiv_1907_08408.thm2_fin_one_unsatisfiability_witness`
- `Papers.arxiv_1907_08408.thm3`
- `Papers.arxiv_1907_08408.thm3_fin_one_witness`
- `Papers.arxiv_1907_08408.thm3_non_uniqueness_fin_one_witness`

## Source correspondence

Corresponds to `MH.tex` (`arXiv:1907.08408`):
- `\ref{theorem:3}` (`MH.tex:205-231`) -> `theorem3`
- Unlabelled existence theorem (`MH.tex:233-260`) -> `theorem_existence_of_maxEigenvalue_gt_one`
- `\ref{thm 2}` (`MH.tex:347-390`) -> `thm2_hypotheses_unsatisfiable`, `thm2`
- `\ref{thm 3}` (`MH.tex:392-428`) -> `thm3`

## Formalization Notes

In `MH.tex:347-390`, `\ref{thm 2}` assumes both
`(A * Q⁻¹ * Aᴴ) ^ (s / t) + (B * Q⁻¹ * Bᴴ) ^ (s / p) ≤ Q` and the uniform lower bound
`Aᴴ * X ^ (-t) * A + Bᴴ * X ^ (-p) * B ≤ Q - (A * Q⁻¹ * Aᴴ) ^ (s / t) - (B * Q⁻¹ * Bᴴ) ^ (s / p)`
on `[c * I, Q ^ (1 / s)]`; these two hypotheses are jointly unsatisfiable for every nonempty
instance (`thm2_hypotheses_unsatisfiable`, witnessed in `Fin 1` by
`thm2_fin_one_unsatisfiability_witness`).
-/

public section

namespace Papers.arxiv_1907_08408

open Set
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

section PrivateHelpers

private lemma smul_one_le_smul_one_of_le {n : Type*} [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) : a • (1 : Matrix n n ℂ) ≤ b • (1 : Matrix n n ℂ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact (Matrix.PosDef.one (n := n) (R := ℂ)).posSemidef.smul (sub_nonneg.mpr hab)

private lemma fin_one_le_of_smul_one_le_smul_one {a b : ℝ}
    (hab : a • (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤ b • (1 : Matrix (Fin 1) (Fin 1) ℂ)) : a ≤ b := by
  rw [Matrix.le_iff, ← sub_smul] at hab
  have hdiag := hab.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℂ))
  have hcalc : star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
      (((b - a) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ (fun _ ↦ 1)) = ((b - a : ℝ) : ℂ) := by
    simp [dotProduct, Matrix.mulVec, Complex.real_smul]
  rw [hcalc, Complex.nonneg_iff] at hdiag
  exact sub_nonneg.mp hdiag.1

private lemma smul_le_smul_of_nonneg_matrix {n : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix n n ℂ} (hab : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff] at hab ⊢; rw [← smul_sub]; exact hab.smul hc

private lemma smul_le_smul_of_posSemidef {n : Type*} {a b : ℝ} (hab : a ≤ b)
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) : a • Q ≤ b • Q := by
  rw [Matrix.le_iff, ← sub_smul]; exact hQ.smul (sub_nonneg.mpr hab)

private lemma conjugate_conjTranspose_le {n : Type*} [Fintype n] (C : Matrix n n ℂ)
    {A B : Matrix n n ℂ} (hab : A ≤ B) : Cᴴ * A * C ≤ Cᴴ * B * C := by
  classical
  simpa only [Matrix.conjTranspose_conjTranspose] using conjugate_le_conjugate Cᴴ hab

private lemma isEq1Solution_rpow_of_isEqu2Solution {n : Type*} [Fintype n] [DecidableEq n]
    {s t p : ℝ} (hs : 0 < s) {A B Q Y : Matrix n n ℂ} (hY : IsEqu2Solution s t p A B Q Y) :
    IsEq1Solution s t p A B Q (Y ^ (1 / s)) := by
  rw [isEqu2Solution_iff] at hY; rcases hY with ⟨hYpos, hYeq⟩; rw [isEq1Solution_iff]
  refine ⟨hYpos.rpow_posDef (1 / s), ?_⟩
  have hYsp := hYpos.isStrictlyPositive
  rwa [CFC.rpow_rpow Y (1 / s) s hYsp, one_div_mul_cancel hs.ne',
    CFC.rpow_one Y hYpos.posSemidef.nonneg, CFC.rpow_rpow Y (1 / s) (-t) hYsp,
    CFC.rpow_rpow Y (1 / s) (-p) hYsp,
    show (1 / s) * (-t) = -(t / s) by ring, show (1 / s) * (-p) = -(p / s) by ring]

private lemma convex_Icc_matrix {n : Type*} (a b : Matrix n n ℂ) : Convex ℝ (Icc a b) := by
  intro X hX Y hY u v hu hv huv
  refine ⟨?_, ?_⟩ <;> rw [Matrix.le_iff]
  · have hid : u • X + v • Y - a = u • (X - a) + v • (Y - a) := by
      calc u • X + v • Y - a = u • X + v • Y - (u + v) • a := by rw [huv, one_smul]
        _ = u • (X - a) + v • (Y - a) := by simp only [add_smul, smul_sub]; abel
    rw [hid]; exact ((Matrix.le_iff.mp hX.1).smul hu).add ((Matrix.le_iff.mp hY.1).smul hv)
  · have hid : b - (u • X + v • Y) = u • (b - X) + v • (b - Y) := by
      calc b - (u • X + v • Y) = (u + v) • b - (u • X + v • Y) := by rw [huv, one_smul]
        _ = u • (b - X) + v • (b - Y) := by simp only [add_smul, smul_sub]; abel
    rw [hid]; exact ((Matrix.le_iff.mp hX.2).smul hu).add ((Matrix.le_iff.mp hY.2).smul hv)

private lemma exists_eq1_scaled {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p c : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) (hc_ge : 1 ≤ c)
    {A B Q : Matrix n n ℂ} (hQ : Q.PosDef) (hk_le : hQ.isHermitian.maxEigenvalue ≤ c)
    (hnorm : ‖A‖ ^ 2 + ‖B‖ ^ 2 <
      (minExpRatio s t p) ^ (maxExpRatio s t p) *
        (hQ.isHermitian.minEigenvalue) ^ (maxExpRatio s t p + 1) /
        (c ^ (maxExpRatio s t p) * (minExpRatio s t p + 1) ^ (maxExpRatio s t p + 1))) :
    let q := minExpRatio s t p
    let k_min := hQ.isHermitian.minEigenvalue
    ∃ X ∈ Icc ((q * k_min / (c * (q + 1))) ^ (1 / s) • (1 : Matrix n n ℂ)) (Q ^ (1 / s)),
      IsEq1Solution s t p A B Q X := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := ℂ)
  have _ : FiniteDimensional ℝ (Matrix n n ℂ) :=
    Module.Finite.trans (R := ℝ) (A := ℂ) (M := Matrix n n ℂ)
  let q := minExpRatio s t p; let qtilde := maxExpRatio s t p
  let k_min := hQ.isHermitian.minEigenvalue; let α := q * k_min / (c * (q + 1))
  obtain ⟨hs_pos, ht_pos, hp_pos, hc_pos⟩ : 0 < s ∧ 0 < t ∧ 0 < p ∧ 0 < c :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hq_pos : 0 < q := by
    dsimp only [q]; rw [minExpRatio_def]
    exact lt_min (div_pos ht_pos hs_pos) (div_pos hp_pos hs_pos)
  have hkmin_pos : 0 < k_min := hQ.minEigenvalue_pos
  have hkmin_le_c : k_min ≤ c := hQ.isHermitian.minEigenvalue_le_maxEigenvalue.trans hk_le
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hq_div_lt : q / (q + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hα_lt_one : α < 1 := by
    calc α = (q / (q + 1)) * (k_min / c) := by dsimp only [α]; field_simp
      _ ≤ (q / (q + 1)) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hc_pos).mpr hkmin_le_c) (by positivity)
      _ < 1 := by simpa only [mul_one] using hq_div_lt
  have hα_le_mid : α ≤ q * k_min / (q + 1) := by
    rw [show α = (q * k_min / (q + 1)) / c by dsimp only [α]; field_simp]
    exact div_le_self (by positivity) hc_ge
  have hmid_lt_kmin : q * k_min / (q + 1) < k_min := by
    rw [show q * k_min / (q + 1) = (q / (q + 1)) * k_min by ring]
    exact (mul_lt_mul_of_pos_right hq_div_lt hkmin_pos).trans_eq (one_mul k_min)
  have hαQ : α • (1 : Matrix n n ℂ) ≤ Q :=
    (smul_one_le_smul_one_of_le (hα_le_mid.trans hmid_lt_kmin.le)).trans
      hQ.isHermitian.minEigenvalue_smul_one_le
  have hmul_rhs : α ^ (-qtilde) *
      (q ^ qtilde * k_min ^ (qtilde + 1) / (c ^ qtilde * (q + 1) ^ (qtilde + 1))) =
      k_min / (q + 1) := by
    have hα_eq : α ^ (-qtilde) =
        (c ^ qtilde * (q + 1) ^ qtilde) / (q ^ qtilde * k_min ^ qtilde) := by
      dsimp only [α]
      rw [Real.rpow_neg hα_pos.le,
        Real.div_rpow (mul_nonneg hq_pos.le hkmin_pos.le) (mul_nonneg hc_pos.le (by linarith)),
        Real.mul_rpow hq_pos.le hkmin_pos.le, Real.mul_rpow hc_pos.le (by linarith), inv_div]
    rw [hα_eq, Real.rpow_add hkmin_pos, Real.rpow_add (by linarith : 0 < q + 1),
      Real.rpow_one, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hq_pos qtilde).ne',
      (Real.rpow_pos_of_pos hkmin_pos qtilde).ne', (Real.rpow_pos_of_pos hc_pos qtilde).ne',
      (Real.rpow_pos_of_pos (by linarith : 0 < q + 1) qtilde).ne', (by linarith : q + 1 ≠ 0)]
  have hbound : α ≤ k_min - α ^ (-qtilde) * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    have hlt := mul_le_mul_of_nonneg_left hnorm.le (Real.rpow_nonneg hα_pos.le (-qtilde))
    rw [hmul_rhs] at hlt
    have hsub : k_min - k_min / (q + 1) = q * k_min / (q + 1) := by
      field_simp [(by linarith : q + 1 ≠ 0)]; ring
    linarith
  set C : Set (Matrix n n ℂ) := Icc (α • (1 : Matrix n n ℂ)) Q
  have hpos : ∀ Y ∈ C, Y.PosDef := fun Y hY ↦ Matrix.posDef_of_smul_one_le hα_pos hY.1
  have hmaps : ∀ Y ∈ C, thm6Step s t p A B Q Y ∈ C := by
    intro Y hY; rw [thm6Step_def]; have hYpos := hpos Y hY
    have hterm : ∀ {r : ℝ} (hr : 0 ≤ r) (hrq : r ≤ qtilde) (M : Matrix n n ℂ),
        Mᴴ * Y ^ (-r) * M ≤ (α ^ (-qtilde) * ‖M‖ ^ 2) • (1 : Matrix n n ℂ) := by
      intro r hr hrq M
      have h4 := conjugate_conjTranspose_le M ((rpow_neg_le_smul_one_rpow_neg hα_pos hr hY.1).trans
        (smul_one_le_smul_one_of_le (Real.rpow_le_rpow_of_exponent_ge hα_pos hα_lt_one.le
          (neg_le_neg hrq))))
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h4
      refine h4.trans ?_; rw [← smul_smul]
      exact smul_le_smul_of_nonneg_matrix (Real.rpow_nonneg hα_pos.le _)
        (conjTranspose_mul_self_le_sq_norm_smul_one M)
    have hYt := hterm (div_nonneg ht_pos.le hs_pos.le)
      (by dsimp only [qtilde]; rw [maxExpRatio_def]; exact le_max_left _ _) A
    have hYp := hterm (div_nonneg hp_pos.le hs_pos.le)
      (by dsimp only [qtilde]; rw [maxExpRatio_def]; exact le_max_right _ _) B
    refine ⟨?_, ?_⟩
    · have hsub1 := sub_le_sub (sub_le_sub hQ.isHermitian.minEigenvalue_smul_one_le hYt) hYp
      have hscal : k_min • (1 : Matrix n n ℂ) - (α ^ (-qtilde) * ‖A‖ ^ 2) • 1 -
          (α ^ (-qtilde) * ‖B‖ ^ 2) • 1 =
          (k_min - α ^ (-qtilde) * (‖A‖ ^ 2 + ‖B‖ ^ 2)) • (1 : Matrix n n ℂ) := by
        simp only [← sub_smul]; congr 1; ring
      exact (smul_one_le_smul_one_of_le hbound).trans (hscal ▸ hsub1)
    · exact (sub_le_self _
          ((hYpos.rpow_posDef _).posSemidef.conjTranspose_mul_mul_same B).nonneg).trans
        (sub_le_self _
          ((hYpos.rpow_posDef _).posSemidef.conjTranspose_mul_mul_same A).nonneg)
  have hcont : ContinuousOn (thm6Step s t p A B Q) C := by
    have hfun : thm6Step s t p A B Q =
        fun Y ↦ Q - Aᴴ * Y ^ (-(t / s)) * A - Bᴴ * Y ^ (-(p / s)) * B := by
      ext Y i j; rw [thm6Step_def]
    rw [hfun]
    exact (continuousOn_const.sub ((continuousOn_const.mul
      (continuousOn_rpow_neg_posDef hpos (div_nonneg ht_pos.le hs_pos.le))).mul
      continuousOn_const)).sub ((continuousOn_const.mul
      (continuousOn_rpow_neg_posDef hpos (div_nonneg hp_pos.le hs_pos.le))).mul
      continuousOn_const)
  obtain ⟨Y, hYC, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (E := Matrix n n ℂ) (C := C) isCompact_Icc (convex_Icc_matrix _ _)
    ⟨α • 1, le_rfl, hαQ⟩ hcont hmaps
  have hYsol : IsEqu2Solution s t p A B Q Y := by
    rw [isEqu2Solution_iff]; refine ⟨hpos Y hYC, ?_⟩
    have hstep : Q - Aᴴ * Y ^ (-(t / s)) * A - Bᴴ * Y ^ (-(p / s)) * B = Y := by
      have h : thm6Step s t p A B Q Y = Y := hfix; rwa [thm6Step_def] at h
    rw [add_assoc]; conv_lhs => lhs; rw [← hstep]
    abel
  refine ⟨Y ^ (1 / s), ⟨smul_one_rpow_le_rpow hα_pos (by positivity) hYC.1, ?_⟩,
    isEq1Solution_rpow_of_isEqu2Solution hs_pos hYsol⟩
  exact (hpos Y hYC).posSemidef.rpow_le_rpow_of_mem_Icc_zero_one
    ⟨by positivity, div_le_one_of_le₀ hs (by positivity)⟩ hYC.2

private lemma thm2_contradiction_of_branch {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p c : ℝ} (hc : 0 < c) {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B)
    (hQ : Q.PosDef)
    (hc_eq : c ^ t = (isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian).minEigenvalue)
    (hineq : c ^ (-t) • (Aᴴ * A) + c ^ (-p) • (Bᴴ * B) +
      (A * Q⁻¹ * Aᴴ) ^ (s / t) + (B * Q⁻¹ * Bᴴ) ^ (s / p) ≤ Q) : False := by
  let MA := A * Q⁻¹ * Aᴴ; let MB := B * Q⁻¹ * Bᴴ
  have hMA := posDef_mul_posDef_mul_conjTranspose hQ.inv hA
  have hMB := posDef_mul_posDef_mul_conjTranspose hQ.inv hB
  let hMAh := isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian
  obtain ⟨i, hi⟩ := hMAh.isLeast_range_eigenvalues_minEigenvalue.1
  set v : n → ℂ := ⇑(hMAh.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := fun hv0 ↦
    hMAh.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congr_fun hv0 j)
  have hMAv : MA *ᵥ v = ((c ^ t : ℝ) : ℂ) • v := by
    have h1 := hMAh.mulVec_eigenvectorBasis i; rwa [hi, ← hc_eq] at h1
  set u : n → ℂ := Q⁻¹ *ᵥ (Aᴴ *ᵥ v)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hAstar_inj : Function.Injective Aᴴ.mulVec :=
      Matrix.mulVec_injective_of_isUnit (by rw [← Matrix.star_eq_conjTranspose]; exact hA.star)
    exact hv_ne (hAstar_inj (by
      simpa using (Matrix.mulVec_injective_of_isUnit hQ.inv.isUnit) (by simpa [u] using hu0)))
  have hAu : A *ᵥ u = ((c ^ t : ℝ) : ℂ) • v := by
    have h : A *ᵥ u = MA *ᵥ v := by simp only [MA, u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    exact h.trans hMAv
  have hQu : Q *ᵥ u = Aᴴ *ᵥ v := by
    have hQQ := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
    rw [show u = Q⁻¹ *ᵥ (Aᴴ *ᵥ v) from rfl, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have hQu_quad : star u ⬝ᵥ (Q *ᵥ u) = ((c ^ t : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
    have hstar : star u ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v := by
      conv_rhs => rw [Matrix.star_mulVec]
      rw [Matrix.dotProduct_mulVec]
    rw [hQu, hstar, hAu, star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal,
      smul_eq_mul]
  have hAA_quad : star u ⬝ᵥ ((c ^ (-t) • (Aᴴ * A)) *ᵥ u) = ((c ^ t : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, hAu]
    have hdot : star (((c ^ t : ℝ) : ℂ) • v) ⬝ᵥ (((c ^ t : ℝ) : ℂ) • v) =
        (((c ^ t * c ^ t : ℝ) : ℂ) * (star v ⬝ᵥ v)) := by
      simp [dotProduct_smul, smul_dotProduct]; ring
    rw [hdot, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]; congr 2
    rw [← mul_assoc, Real.rpow_neg hc.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc t).ne', one_mul]
  let D : Matrix n n ℂ := c ^ (-p) • (Bᴴ * B) + MA ^ (s / t) + MB ^ (s / p)
  have hD_pos : D.PosDef :=
    ((hMA.rpow_posDef (s / t)).posSemidef_add
      ((Matrix.posSemidef_conjTranspose_mul_self B).smul (Real.rpow_nonneg hc.le (-p)))).add
      (hMB.rpow_posDef (s / p))
  have hdiff_psd : (Q - (c ^ (-t) • (Aᴴ * A) + D)).PosSemidef := by
    rw [← Matrix.le_iff]; simpa only [D, add_assoc] using hineq
  have hdiff_nonneg := hdiff_psd.dotProduct_mulVec_nonneg u
  have hdiff_eq : star u ⬝ᵥ ((Q - (c ^ (-t) • (Aᴴ * A) + D)) *ᵥ u) = -(star u ⬝ᵥ (D *ᵥ u)) := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, hQu_quad,
      hAA_quad]; ring
  rw [hdiff_eq] at hdiff_nonneg
  exact not_le_of_gt (hD_pos.dotProduct_mulVec_pos hu_ne) (neg_nonneg.mp hdiff_nonneg)

private lemma upperC1_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {t p : ℝ} {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hQ : Q.PosDef) :
    0 < upperC1 t p A B Q hQ.isHermitian := by
  have hMA := posDef_mul_posDef_mul_conjTranspose hQ.inv hA
  have hmax := lt_of_lt_of_le hMA.minEigenvalue_pos
    (isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian).minEigenvalue_le_maxEigenvalue
  rw [upperC1_def]
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hmax (1 / t)) (le_max_left _ _)

private lemma thm3_smul_le_Q_rpow {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p : ℝ} (hs : 1 ≤ s) {A B Q : Matrix n n ℂ}
    (hA : IsUnit A) (hQ : Q.PosDef) {k : ℝ} (hk_pos : 0 < k) (hk_inv : k ^ (-t) + k ^ (-p) < 1)
    (hk_eig : (hQ.inv.isHermitian.smul
      (star_trivial (upperC1 t p A B Q hQ.isHermitian ^ s))).maxEigenvalue ≤
      (1 - k ^ (-t) - k ^ (-p)) * k ^ (-s)) :
    let c₁ := upperC1 t p A B Q hQ.isHermitian
    (k * c₁) ^ s • (1 : Matrix n n ℂ) ≤ (1 - k ^ (-t) - k ^ (-p)) • Q ∧
      (k * c₁) • (1 : Matrix n n ℂ) ≤ Q ^ (1 / s) := by
  have hs_pos : 0 < s := by linarith
  set c₁ := upperC1 t p A B Q hQ.isHermitian
  have hc₁_pos : 0 < c₁ := upperC1_pos hA hQ
  have hθ_pos : 0 < 1 - k ^ (-t) - k ^ (-p) := by linarith
  have hc₁s_pos : 0 < c₁ ^ s := Real.rpow_pos_of_pos hc₁_pos s
  have hrhs_pos : 0 < (1 - k ^ (-t) - k ^ (-p)) * k ^ (-s) :=
    mul_pos hθ_pos (Real.rpow_pos_of_pos hk_pos (-s))
  have hM_le : c₁ ^ s • Q⁻¹ ≤ ((1 - k ^ (-t) - k ^ (-p)) * k ^ (-s)) • (1 : Matrix n n ℂ) :=
    (hQ.inv.isHermitian.smul (star_trivial (c₁ ^ s))).le_maxEigenvalue_smul_one.trans
      (smul_one_le_smul_one_of_le hk_eig)
  have hinv_le := (hQ.inv.smul hc₁s_pos).inv_le_inv hM_le
  have h_inv_lhs : (((1 - k ^ (-t) - k ^ (-p)) * k ^ (-s)) • (1 : Matrix n n ℂ))⁻¹ =
      ((1 - k ^ (-t) - k ^ (-p)) * k ^ (-s))⁻¹ • (1 : Matrix n n ℂ) := Matrix.inv_eq_right_inv
    (by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hrhs_pos.ne', one_smul])
  have h_inv_rhs : (c₁ ^ s • Q⁻¹)⁻¹ = (c₁ ^ s)⁻¹ • Q := Matrix.inv_eq_right_inv (by
    have hQQ := Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc₁s_pos.ne', one_smul, hQQ])
  rw [h_inv_lhs, h_inv_rhs] at hinv_le
  have hscaled := smul_le_smul_of_nonneg_matrix (mul_pos hθ_pos hc₁s_pos).le hinv_le
  have hlhs_eq : ((1 - k ^ (-t) - k ^ (-p)) * c₁ ^ s) •
      (((1 - k ^ (-t) - k ^ (-p)) * k ^ (-s))⁻¹ • (1 : Matrix n n ℂ)) =
      (k * c₁) ^ s • (1 : Matrix n n ℂ) := by
    rw [smul_smul]; congr 1
    calc (1 - k ^ (-t) - k ^ (-p)) * c₁ ^ s * ((1 - k ^ (-t) - k ^ (-p)) * k ^ (-s))⁻¹
        = ((1 - k ^ (-t) - k ^ (-p)) * (1 - k ^ (-t) - k ^ (-p))⁻¹) * (k ^ (-s))⁻¹ * c₁ ^ s := by
          rw [mul_inv]; ring
      _ = k ^ s * c₁ ^ s := by
          rw [mul_inv_cancel₀ hθ_pos.ne', one_mul, Real.rpow_neg hk_pos.le, inv_inv]
      _ = (k * c₁) ^ s := (Real.mul_rpow hk_pos.le hc₁_pos.le).symm
  rw [hlhs_eq, show ((1 - k ^ (-t) - k ^ (-p)) * c₁ ^ s) • ((c₁ ^ s)⁻¹ • Q) =
    (1 - k ^ (-t) - k ^ (-p)) • Q by rw [smul_smul]; congr 1; field_simp [hc₁s_pos.ne']]
    at hscaled
  refine ⟨hscaled, ?_⟩
  have hθ_le : 1 - k ^ (-t) - k ^ (-p) ≤ 1 := by
    linarith [Real.rpow_pos_of_pos hk_pos (-t), Real.rpow_pos_of_pos hk_pos (-p)]
  have hkcs_le_Q : (k * c₁) ^ s • (1 : Matrix n n ℂ) ≤ Q :=
    hscaled.trans (by simpa only [one_smul] using smul_le_smul_of_posSemidef hθ_le hQ.posSemidef)
  have hrpow := smul_one_rpow_le_rpow (Real.rpow_pos_of_pos (mul_pos hk_pos hc₁_pos) s)
    (by positivity : 0 ≤ 1 / s) hkcs_le_Q
  rwa [← Real.rpow_mul (mul_pos hk_pos hc₁_pos).le, mul_one_div_cancel hs_pos.ne',
    Real.rpow_one] at hrpow

private lemma thm3_inner_bounds {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p : ℝ} (ht : 1 ≤ t) (hp : 1 ≤ p) {A B Q : Matrix n n ℂ}
    (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef) {k : ℝ} (hk_pos : 0 < k)
    (hθQ : (k * upperC1 t p A B Q hQ.isHermitian) ^ s • (1 : Matrix n n ℂ) ≤
      (1 - k ^ (-t) - k ^ (-p)) • Q)
    {X : Matrix n n ℂ}
    (hX : (k * upperC1 t p A B Q hQ.isHermitian) • (1 : Matrix n n ℂ) ≤ X) :
    (k * upperC1 t p A B Q hQ.isHermitian) ^ s • (1 : Matrix n n ℂ) ≤
      Q - Aᴴ * X ^ (-t) * A - Bᴴ * X ^ (-p) * B ∧
      Q - Aᴴ * X ^ (-t) * A - Bᴴ * X ^ (-p) * B ≤ Q := by
  set c₁ := upperC1 t p A B Q hQ.isHermitian
  have ht_pos : 0 < t := by linarith
  have hp_pos : 0 < p := by linarith
  have hMA := posDef_mul_posDef_mul_conjTranspose hQ.inv hA
  have hMB := posDef_mul_posDef_mul_conjTranspose hQ.inv hB
  have hc₁_pos : 0 < c₁ := upperC1_pos hA hQ
  have hkc₁_pos : 0 < k * c₁ := mul_pos hk_pos hc₁_pos
  have hXpos : X.PosDef := Matrix.posDef_of_smul_one_le hkc₁_pos hX
  have hbound_term : ∀ {r : ℝ} (hr : 0 < r) {C : Matrix n n ℂ} (hC : IsUnit C)
      (hC_pos : (C * Q⁻¹ * Cᴴ).PosDef)
      (hcr : (isHermitian_mul_inv_mul_conjTranspose C hQ.isHermitian).maxEigenvalue ≤ c₁ ^ r),
      Cᴴ * X ^ (-r) * C ≤ k ^ (-r) • Q := by
    intro r hr C hC hC_pos hcr
    have hr_le : k ^ r • (C * Q⁻¹ * Cᴴ) ≤ X ^ r := by
      have h0 := smul_le_smul_of_nonneg_matrix (Real.rpow_nonneg hk_pos.le r)
        (isHermitian_mul_inv_mul_conjTranspose C hQ.isHermitian).le_maxEigenvalue_smul_one
      rw [smul_smul] at h0
      have h1 := h0.trans (smul_one_le_smul_one_of_le
        (mul_le_mul_of_nonneg_left hcr (Real.rpow_nonneg hk_pos.le r)))
      rw [← Real.mul_rpow hk_pos.le hc₁_pos.le] at h1
      exact h1.trans (smul_one_rpow_le_rpow hkc₁_pos hr.le hX)
    have hkr_pos : 0 < k ^ r := Real.rpow_pos_of_pos hk_pos r
    have hinv_le := (hC_pos.smul hkr_pos).inv_le_inv hr_le
    have hXinv : (X ^ r)⁻¹ = X ^ (-r) := Matrix.inv_eq_right_inv
      (by rw [← CFC.rpow_add hXpos.isUnit, add_neg_cancel, CFC.rpow_zero X hXpos.posSemidef.nonneg])
    have hQQ := Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
    have hCC := Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC)
    have hCsCs : Cᴴ * (Cᴴ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Cᴴ ((Matrix.isUnit_iff_isUnit_det Cᴴ).mp
        (by rw [← Matrix.star_eq_conjTranspose]; exact hC.star))
    have hCinv : (k ^ r • (C * Q⁻¹ * Cᴴ))⁻¹ = k ^ (-r) • ((Cᴴ)⁻¹ * Q * C⁻¹) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.rpow_neg hk_pos.le,
        mul_inv_cancel₀ hkr_pos.ne', one_smul]
      calc (C * Q⁻¹ * Cᴴ) * ((Cᴴ)⁻¹ * Q * C⁻¹)
          = C * Q⁻¹ * (Cᴴ * (Cᴴ)⁻¹) * Q * C⁻¹ := by simp only [Matrix.mul_assoc]
        _ = C * (Q⁻¹ * Q) * C⁻¹ := by rw [hCsCs, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [hQQ, Matrix.mul_one,
            Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC)]
    rw [hXinv, hCinv] at hinv_le
    have hconj := conjugate_conjTranspose_le C hinv_le
    rwa [show Cᴴ * (k ^ (-r) • ((Cᴴ)⁻¹ * Q * C⁻¹)) * C = k ^ (-r) • Q by
      rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
      calc Cᴴ * ((Cᴴ)⁻¹ * Q * C⁻¹) * C = (Cᴴ * (Cᴴ)⁻¹) * Q * (C⁻¹ * C) := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [hCsCs, hCC, Matrix.one_mul, Matrix.mul_one]] at hconj
  have hle_c : ∀ {r : ℝ} (hr : 0 < r) {M : Matrix n n ℂ} (hM : M.PosDef),
      hM.isHermitian.maxEigenvalue ^ (1 / r) ≤ c₁ → hM.isHermitian.maxEigenvalue ≤ c₁ ^ r := by
    intro r hr M hM hle
    have hnn := hM.minEigenvalue_pos.le.trans hM.isHermitian.minEigenvalue_le_maxEigenvalue
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hnn (1 / r)) hle hr.le
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel hr.ne', Real.rpow_one] at h2
  have hAt_le := hbound_term ht_pos hA hMA
    (hle_c ht_pos hMA (by dsimp only [c₁]; rw [upperC1_def]; exact le_max_left _ _))
  have hBp_le := hbound_term hp_pos hB hMB
    (hle_c hp_pos hMB (by dsimp only [c₁]; rw [upperC1_def]; exact le_max_right _ _))
  refine ⟨?_, ?_⟩
  · have hsub := sub_le_sub (sub_le_sub (le_refl Q) hAt_le) hBp_le
    rw [show Q - k ^ (-t) • Q - k ^ (-p) • Q = (1 - k ^ (-t) - k ^ (-p)) • Q by
      rw [sub_smul, sub_smul, one_smul]] at hsub
    exact hθQ.trans hsub
  · exact (sub_le_self _
        ((hXpos.rpow_posDef _).posSemidef.conjTranspose_mul_mul_same B).nonneg).trans
      (sub_le_self _
        ((hXpos.rpow_posDef _).posSemidef.conjTranspose_mul_mul_same A).nonneg)

private lemma fin_one_minEigenvalue {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M.IsHermitian) :
    hM.minEigenvalue = RCLike.re (M 0 0) := by
  have hsum := hM.sum_eigenvaluesInc_eq_re_trace
  rw [Finset.sum_eq_single ⟨0, Fintype.card_pos⟩ (fun k _ hk ↦
    absurd (Fin.ext (Nat.lt_one_iff.mp (k.isLt.trans_eq (Fintype.card_fin 1)))) hk)
    (by simp)] at hsum
  simpa [hM.minEigenvalue_def, Matrix.trace_fin_one] using hsum

private lemma fin_one_maxEigenvalue {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M.IsHermitian) :
    hM.maxEigenvalue = RCLike.re (M 0 0) := by
  have hsum := hM.sum_eigenvalues₀_eq_re_trace
  rw [Finset.sum_eq_single ⟨0, Fintype.card_pos⟩ (fun k _ hk ↦
    absurd (Fin.ext (Nat.lt_one_iff.mp (k.isLt.trans_eq (Fintype.card_fin 1)))) hk)
    (by simp)] at hsum
  simpa [hM.maxEigenvalue_def, Matrix.trace_fin_one] using hsum

private lemma fin_one_l2_opNorm_real_smul_one {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = r := by
  have hpsd : ((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
    simpa [Complex.real_smul] using (Matrix.PosDef.one (n := Fin 1) (R := ℂ)).posSemidef.smul hr
  rw [hpsd.l2_opNorm_eq_maxEigenvalue, fin_one_maxEigenvalue hpsd.isHermitian]; simp

private lemma isUnit_real_smul_one {n : Type*} [Fintype n] [DecidableEq n] {r : ℝ}
    (hr : r ≠ 0) : IsUnit ((r : ℂ) • (1 : Matrix n n ℂ)) := by
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  refine ⟨⟨(r : ℂ) • 1, (r : ℂ)⁻¹ • 1, ?_, ?_⟩, rfl⟩ <;>
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hc, inv_mul_cancel₀ hc, one_smul]

private lemma real_smul_matrix_eq {n : Type*} (r : ℝ) (M : Matrix n n ℂ) :
    r • M = (r : ℂ) • M := by ext i j; simp [Complex.real_smul]

private lemma fin_one_smul_mul_inv_one_mul_conj {n : Type*} [Fintype n] [DecidableEq n] (a : ℝ) :
    ((a : ℂ) • (1 : Matrix n n ℂ)) * (1 : Matrix n n ℂ)⁻¹ *
      ((a : ℂ) • (1 : Matrix n n ℂ))ᴴ = (a ^ 2 : ℝ) • (1 : Matrix n n ℂ) := by
  rw [inv_one, Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, real_smul_matrix_eq]

private lemma fin_one_conj_smul_one {n : Type*} [Fintype n] [DecidableEq n] (a x : ℝ) :
    ((a : ℂ) • (1 : Matrix n n ℂ))ᴴ * (x • (1 : Matrix n n ℂ)) *
      ((a : ℂ) • (1 : Matrix n n ℂ)) = (a ^ 2 * x : ℝ) • (1 : Matrix n n ℂ) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    real_smul_matrix_eq x, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, real_smul_matrix_eq]
  congr 2; ring

end PrivateHelpers

section MainTheorems

/-- Existence of a Hermitian positive definite solution in
`[(q * k_min / (q + 1)) ^ (1 / s) • 1, Q ^ (1 / s)]` when `λ_max(Q) ≤ 1`. Invertibility of `A`
and `B` is not required for this Brouwer fixed-point existence criterion. -/
theorem theorem3 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {s t p : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) {A B Q : Matrix n n ℂ} (hQ : Q.PosDef)
    (hk : hQ.isHermitian.maxEigenvalue ≤ 1)
    (hnorm : ‖A‖ ^ 2 + ‖B‖ ^ 2 <
      (minExpRatio s t p) ^ (maxExpRatio s t p) *
        (hQ.isHermitian.minEigenvalue) ^ (maxExpRatio s t p + 1) /
        ((minExpRatio s t p + 1) ^ (maxExpRatio s t p + 1))) :
    let q := minExpRatio s t p
    let k_min := hQ.isHermitian.minEigenvalue
    ∃ X ∈ Icc ((q * k_min / (q + 1)) ^ (1 / s) • (1 : Matrix n n ℂ)) (Q ^ (1 / s)),
      IsEq1Solution s t p A B Q X := by
  simpa only [one_mul, Real.one_rpow] using
    exists_eq1_scaled hs ht hp (c := 1) le_rfl hQ hk (by simpa only [Real.one_rpow, one_mul])

/-- Existence of a Hermitian positive definite solution in
`[(q * k_min / (k * (q + 1))) ^ (1 / s) • 1, Q ^ (1 / s)]` when `1 < λ_max(Q)`. Invertibility of
`A` and `B` is not required for this Brouwer fixed-point existence criterion. -/
theorem theorem_existence_of_maxEigenvalue_gt_one
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {s t p : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) {A B Q : Matrix n n ℂ} (hQ : Q.PosDef)
    (hk : 1 < hQ.isHermitian.maxEigenvalue)
    (hnorm : ‖A‖ ^ 2 + ‖B‖ ^ 2 <
      (minExpRatio s t p) ^ (maxExpRatio s t p) *
        (hQ.isHermitian.minEigenvalue) ^ (maxExpRatio s t p + 1) /
        (hQ.isHermitian.maxEigenvalue ^ (maxExpRatio s t p) *
          (minExpRatio s t p + 1) ^ (maxExpRatio s t p + 1))) :
    let q := minExpRatio s t p
    let k := hQ.isHermitian.maxEigenvalue
    let k_min := hQ.isHermitian.minEigenvalue
    ∃ X ∈ Icc ((q * k_min / (k * (q + 1))) ^ (1 / s) • (1 : Matrix n n ℂ)) (Q ^ (1 / s)),
      IsEq1Solution s t p A B Q X :=
  exists_eq1_scaled hs ht hp hk.le hQ le_rfl hnorm

/-- Joint unsatisfiability of the two operator inequalities in the contraction-based uniqueness
criterion: evaluating at `X = lowerC • 1` already yields a contradiction for every nonempty
instance. -/
theorem thm2_hypotheses_unsatisfiable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) {A B Q : Matrix n n ℂ}
    (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef) :
    let c := lowerC t p A B Q hQ.isHermitian
    ¬ ((A * Q⁻¹ * Aᴴ) ^ (s / t) + (B * Q⁻¹ * Bᴴ) ^ (s / p) ≤ Q ∧
      (∀ X ∈ Icc (c • (1 : Matrix n n ℂ)) (Q ^ (1 / s)),
        Aᴴ * X ^ (-t) * A + Bᴴ * X ^ (-p) * B ≤
          Q - (A * Q⁻¹ * Aᴴ) ^ (s / t) - (B * Q⁻¹ * Bᴴ) ^ (s / p))) := by
  dsimp only; rintro ⟨h1, h2⟩
  obtain ⟨hs_pos, ht_pos, hp_pos⟩ : 0 < s ∧ 0 < t ∧ 0 < p :=
    ⟨by linarith, by linarith, by linarith⟩
  let MA := A * Q⁻¹ * Aᴴ; let MB := B * Q⁻¹ * Bᴴ
  have hMA := posDef_mul_posDef_mul_conjTranspose hQ.inv hA
  have hMB := posDef_mul_posDef_mul_conjTranspose hQ.inv hB
  let mA := (isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian).minEigenvalue
  let mB := (isHermitian_mul_inv_mul_conjTranspose B hQ.isHermitian).minEigenvalue
  have hmA_pos := hMA.minEigenvalue_pos; have hmB_pos := hMB.minEigenvalue_pos
  set c := lowerC t p A B Q hQ.isHermitian
  have hc_def : c = max (mA ^ (1 / t)) (mB ^ (1 / p)) := lowerC_def t p A B Q hQ.isHermitian
  have hc_pos : 0 < c := by
    rw [hc_def]; exact lt_of_lt_of_le (Real.rpow_pos_of_pos hmA_pos _) (le_max_left _ _)
  have hMA_Q : mA ^ (s / t) • (1 : Matrix n n ℂ) ≤ Q :=
    (smul_one_rpow_le_rpow hmA_pos (div_nonneg hs_pos.le ht_pos.le)
      (isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian).minEigenvalue_smul_one_le).trans
      ((le_add_of_nonneg_right (hMB.rpow_posDef (s / p)).posSemidef.nonneg).trans h1)
  have hMB_Q : mB ^ (s / p) • (1 : Matrix n n ℂ) ≤ Q :=
    (smul_one_rpow_le_rpow hmB_pos (div_nonneg hs_pos.le hp_pos.le)
      (isHermitian_mul_inv_mul_conjTranspose B hQ.isHermitian).minEigenvalue_smul_one_le).trans
      ((le_add_of_nonneg_left (hMA.rpow_posDef (s / t)).posSemidef.nonneg).trans h1)
  have hcs_Q : c ^ s • (1 : Matrix n n ℂ) ≤ Q := by
    rcases le_total (mA ^ (1 / t)) (mB ^ (1 / p)) with hAB | hBA
    · rw [hc_def, max_eq_right hAB, ← Real.rpow_mul hmB_pos.le, one_div_mul_eq_div]; exact hMB_Q
    · rw [hc_def, max_eq_left hBA, ← Real.rpow_mul hmA_pos.le, one_div_mul_eq_div]; exact hMA_Q
  have hc_Qrpow : c • (1 : Matrix n n ℂ) ≤ Q ^ (1 / s) := by
    have h0 := smul_one_rpow_le_rpow (Real.rpow_pos_of_pos hc_pos s) (by positivity : 0 ≤ 1 / s)
      hcs_Q
    rwa [← Real.rpow_mul hc_pos.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one] at h0
  have h2c := h2 (c • (1 : Matrix n n ℂ)) ⟨le_rfl, hc_Qrpow⟩
  rw [smul_one_rpow hc_pos (-t), smul_one_rpow hc_pos (-p), Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h2c
  have hineq : c ^ (-t) • (Aᴴ * A) + c ^ (-p) • (Bᴴ * B) + MA ^ (s / t) + MB ^ (s / p) ≤ Q := by
    have hrhs : Q - MA ^ (s / t) - MB ^ (s / p) + MA ^ (s / t) + MB ^ (s / p) = Q := by abel
    exact hrhs ▸ add_le_add (add_le_add h2c le_rfl) le_rfl
  rcases le_total (mA ^ (1 / t)) (mB ^ (1 / p)) with hAB | hBA
  · have hct_eq : c ^ p = mB := by
      rw [hc_def, max_eq_right hAB, ← Real.rpow_mul hmB_pos.le, one_div_mul_cancel hp_pos.ne',
        Real.rpow_one]
    exact thm2_contradiction_of_branch (s := s) (t := p) (p := t) hc_pos hB hA hQ hct_eq
      (by simpa only [add_assoc, add_left_comm, add_comm] using hineq)
  · have hct_eq : c ^ t = mA := by
      rw [hc_def, max_eq_left hBA, ← Real.rpow_mul hmA_pos.le, one_div_mul_cancel ht_pos.ne',
        Real.rpow_one]
    exact thm2_contradiction_of_branch (s := s) (t := t) (p := p) hc_pos hA hB hQ hct_eq hineq

/-- Conditional uniqueness statement under the operator-inequality hypotheses of the
contraction-based uniqueness criterion (vacuously true already without the extra Lipschitz bound
because the two operator inequalities are jointly unsatisfiable by
`thm2_hypotheses_unsatisfiable`). -/
theorem thm2 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) {A B Q : Matrix n n ℂ}
    (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    (h1 : (A * Q⁻¹ * Aᴴ) ^ (s / t) + (B * Q⁻¹ * Bᴴ) ^ (s / p) ≤ Q)
    (h2 : ∀ X ∈ Icc (lowerC t p A B Q hQ.isHermitian • (1 : Matrix n n ℂ)) (Q ^ (1 / s)),
      Aᴴ * X ^ (-t) * A + Bᴴ * X ^ (-p) * B ≤
        Q - (A * Q⁻¹ * Aᴴ) ^ (s / t) - (B * Q⁻¹ * Bᴴ) ^ (s / p)) :
    let c := lowerC t p A B Q hQ.isHermitian
    (∃! X, X ∈ Icc (c • (1 : Matrix n n ℂ)) (Q ^ (1 / s)) ∧ IsEq1Solution s t p A B Q X) ∧
      (∃! X, IsEq1Solution s t p A B Q X) :=
  (thm2_hypotheses_unsatisfiable hs ht hp hA hB hQ ⟨h1, h2⟩).elim

/-- Concrete `1 × 1` rational witness demonstrating why the hypotheses of
`thm2_hypotheses_unsatisfiable` fail: for `s = t = p = 1`, `Q = 1`, `A = B = (1 / 2) • 1`, the
first inequality holds and `c = 1 / 4`, yet at `X = (1 / 4) • 1` we have `Aᴴ * X⁻¹ * A = 1` and
the second inequality fails. -/
theorem thm2_fin_one_unsatisfiability_witness :
    let A : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let B : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let Q : Matrix (Fin 1) (Fin 1) ℂ := (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let hQ : Q.PosDef := Matrix.PosDef.one
    let c := lowerC 1 1 A B Q hQ.isHermitian
    let X : Matrix (Fin 1) (Fin 1) ℂ := (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    IsUnit A ∧ IsUnit B ∧ Q.PosDef ∧
      (A * Q⁻¹ * Aᴴ) ^ ((1 : ℝ) / 1) + (B * Q⁻¹ * Bᴴ) ^ ((1 : ℝ) / 1) ≤ Q ∧
      c = 1 / 4 ∧ X ∈ Icc (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (Q ^ ((1 : ℝ) / 1)) ∧
      Aᴴ * X ^ (-1 : ℝ) * A = 1 ∧
      ¬ (Aᴴ * X ^ (-1 : ℝ) * A + Bᴴ * X ^ (-1 : ℝ) * B ≤
        Q - (A * Q⁻¹ * Aᴴ) ^ ((1 : ℝ) / 1) - (B * Q⁻¹ * Bᴴ) ^ ((1 : ℝ) / 1)) := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let B : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let Q : Matrix (Fin 1) (Fin 1) ℂ := (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hA : IsUnit A := isUnit_real_smul_one (by norm_num)
  have hB : IsUnit B := hA; have hBA : B = A := rfl
  have hMA_eq : A * Q⁻¹ * Aᴴ = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    simpa only [A, Q, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using
      fin_one_smul_mul_inv_one_mul_conj (n := Fin 1) (1 / 2 : ℝ)
  have hpow1 : ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ^ ((1 : ℝ) / 1) =
      (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [smul_one_rpow (by norm_num : (0 : ℝ) < 1 / 4), div_one, Real.rpow_one]
  have h1 : (A * Q⁻¹ * Aᴴ) ^ ((1 : ℝ) / 1) + (B * Q⁻¹ * Bᴴ) ^ ((1 : ℝ) / 1) ≤ Q := by
    rw [hBA, hMA_eq, hpow1, ← add_smul]
    simpa only [one_smul] using
      smul_one_le_smul_one_of_le (n := Fin 1) (by norm_num : 1 / 4 + 1 / 4 ≤ (1 : ℝ))
  have hmA : (isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian).minEigenvalue = 1 / 4 := by
    rw [fin_one_minEigenvalue, hMA_eq]; simp [Complex.real_smul]
  have hc : lowerC 1 1 A B Q hQ.isHermitian = 1 / 4 := by
    rw [lowerC_def, hmA, div_one, Real.rpow_one, max_self]
  let X : Matrix (Fin 1) (Fin 1) ℂ := (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hX_mem : X ∈ Icc (lowerC 1 1 A B Q hQ.isHermitian • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (Q ^ ((1 : ℝ) / 1)) := by
    rw [hc, div_one, CFC.rpow_one Q hQ.posSemidef.nonneg]
    exact ⟨le_rfl, by simpa only [one_smul] using
      smul_one_le_smul_one_of_le (n := Fin 1) (by norm_num : (1 / 4 : ℝ) ≤ 1)⟩
  have hXinv : X ^ (-1 : ℝ) = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    dsimp only [X]; rw [smul_one_rpow (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num
  have hAXA : Aᴴ * X ^ (-1 : ℝ) * A = 1 := by
    rw [hXinv, fin_one_conj_smul_one (1 / 2 : ℝ) (4 : ℝ)]; norm_num
  refine ⟨hA, hB, hQ, h1, hc, hX_mem, hAXA, ?_⟩
  change ¬ (Aᴴ * X ^ (-1 : ℝ) * A + Bᴴ * X ^ (-1 : ℝ) * B ≤
    Q - (A * Q⁻¹ * Aᴴ) ^ ((1 : ℝ) / 1) - (B * Q⁻¹ * Bᴴ) ^ ((1 : ℝ) / 1))
  rw [hBA, hAXA, hMA_eq, hpow1]; intro hbad
  have hl : (1 : Matrix (Fin 1) (Fin 1) ℂ) + 1 = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; simp [Complex.real_smul, Matrix.one_apply]; split_ifs <;> norm_num
  have hr : Q - (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = (1 / 2 : ℝ) • 1 := by
    ext i j; simp [Q, Complex.real_smul, Matrix.one_apply]; split_ifs <;> norm_num
  rw [hl, hr] at hbad; linarith [fin_one_le_of_smul_one_le_smul_one hbad]

/-- Existence and conditional uniqueness of a Hermitian positive definite solution in
`[(k * c₁) • 1, Q ^ (1 / s)]` under a spectral scaling condition on `Q⁻¹`. -/
theorem thm3 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) {A B Q : Matrix n n ℂ}
    (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef) {k : ℝ}
    (hk_pos : 0 < k) (hk_inv : k ^ (-t) + k ^ (-p) < 1)
    (hk_eig : (hQ.inv.isHermitian.smul
      (star_trivial (upperC1 t p A B Q hQ.isHermitian ^ s))).maxEigenvalue ≤
      (1 - k ^ (-t) - k ^ (-p)) * k ^ (-s)) :
    let c₁ := upperC1 t p A B Q hQ.isHermitian
    (k * c₁) • (1 : Matrix n n ℂ) ≤ Q ^ (1 / s) ∧
      (∃ X ∈ Icc ((k * c₁) • (1 : Matrix n n ℂ)) (Q ^ (1 / s)),
        IsEq1Solution s t p A B Q X) ∧
      ((1 / s) * (k * c₁) ^ (1 - s) *
        (t / (k * c₁) ^ (t + 1) * ‖A‖ ^ 2 + p / (k * c₁) ^ (p + 1) * ‖B‖ ^ 2) < 1 →
        ∃! X, X ∈ Icc ((k * c₁) • (1 : Matrix n n ℂ)) (Q ^ (1 / s)) ∧
          IsEq1Solution s t p A B Q X) := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := ℂ)
  have _ : FiniteDimensional ℝ (Matrix n n ℂ) :=
    Module.Finite.trans (R := ℝ) (A := ℂ) (M := Matrix n n ℂ)
  obtain ⟨hs_pos, ht_pos, hp_pos⟩ : 0 < s ∧ 0 < t ∧ 0 < p :=
    ⟨by linarith, by linarith, by linarith⟩
  set c₁ := upperC1 t p A B Q hQ.isHermitian
  have hkc₁_pos : 0 < k * c₁ := mul_pos hk_pos (upperC1_pos hA hQ)
  obtain ⟨hθQ, hkc₁_Q⟩ := thm3_smul_le_Q_rpow hs hA hQ hk_pos hk_inv hk_eig
  set C : Set (Matrix n n ℂ) := Icc ((k * c₁) • (1 : Matrix n n ℂ)) (Q ^ (1 / s))
  let inner : Matrix n n ℂ → Matrix n n ℂ := fun X ↦ Q - Aᴴ * X ^ (-t) * A - Bᴴ * X ^ (-p) * B
  let G : Matrix n n ℂ → Matrix n n ℂ := fun X ↦ (inner X) ^ (1 / s)
  have hinner_bounds : ∀ X ∈ C,
      (k * c₁) ^ s • (1 : Matrix n n ℂ) ≤ inner X ∧ inner X ≤ Q := fun X hX ↦
    thm3_inner_bounds ht hp hA hB hQ hk_pos hθQ hX.1
  have hG_maps : ∀ X ∈ C, G X ∈ C := by
    intro X hX; rcases hinner_bounds X hX with ⟨hl, hu⟩
    have hinner_pos := Matrix.posDef_of_smul_one_le (Real.rpow_pos_of_pos hkc₁_pos s) hl
    refine ⟨?_, hinner_pos.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one
      ⟨by positivity, div_le_one_of_le₀ hs (by positivity)⟩ hu⟩
    have hr := smul_one_rpow_le_rpow (Real.rpow_pos_of_pos hkc₁_pos s)
      (by positivity : 0 ≤ 1 / s) hl
    rwa [← Real.rpow_mul hkc₁_pos.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one] at hr
  have hpos_C : ∀ X ∈ C, X.PosDef := fun X hX ↦ Matrix.posDef_of_smul_one_le hkc₁_pos hX.1
  have hG_cont : ContinuousOn G C := by
    have hinner_cont : ContinuousOn inner C :=
      (continuousOn_const.sub ((continuousOn_const.mul
        (continuousOn_rpow_neg_posDef hpos_C ht_pos.le)).mul continuousOn_const)).sub
        ((continuousOn_const.mul
          (continuousOn_rpow_neg_posDef hpos_C hp_pos.le)).mul continuousOn_const)
    refine (continuousOn_rpow_nonneg ?_ (by positivity : 0 ≤ 1 / s)).comp
      hinner_cont (Set.mapsTo_image inner C)
    rintro _ ⟨X, hX, rfl⟩
    exact (Matrix.posDef_of_smul_one_le (Real.rpow_pos_of_pos hkc₁_pos s)
      (hinner_bounds X hX).1).posSemidef
  obtain ⟨X₀, hX₀_mem, hX₀_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (E := Matrix n n ℂ) (C := C) isCompact_Icc (convex_Icc_matrix _ _)
    ⟨(k * c₁) • 1, le_rfl, hkc₁_Q⟩ hG_cont hG_maps
  have hX₀_sol : IsEq1Solution s t p A B Q X₀ := by
    rw [isEq1Solution_iff]; refine ⟨hpos_C X₀ hX₀_mem, ?_⟩
    have hinner_pos :=
      Matrix.posDef_of_smul_one_le (Real.rpow_pos_of_pos hkc₁_pos s) (hinner_bounds X₀ hX₀_mem).1
    have hfix : G X₀ = X₀ := hX₀_fix
    have hpow_s : X₀ ^ s = inner X₀ := by
      conv_lhs => rw [← hfix]
      rw [CFC.rpow_rpow (inner X₀) (1 / s) s hinner_pos.isStrictlyPositive,
        one_div_mul_cancel hs_pos.ne', CFC.rpow_one _ hinner_pos.posSemidef.nonneg]
    conv_lhs => lhs; lhs; rw [hpow_s]
    dsimp only [inner]; abel
  refine ⟨hkc₁_Q, ⟨X₀, hX₀_mem, hX₀_sol⟩, fun huniq ↦
    ⟨X₀, ⟨hX₀_mem, hX₀_sol⟩, fun Y ⟨hY_mem, hY_sol⟩ ↦ ?_⟩⟩
  have heq_G : ∀ Z ∈ C, IsEq1Solution s t p A B Q Z → Z = G Z := by
    intro Z _ hZsol; rw [isEq1Solution_iff] at hZsol
    have hZs : Z ^ s = inner Z := by dsimp only [inner]; rw [← hZsol.2]; abel
    dsimp only [G]
    rw [← hZs, CFC.rpow_rpow Z s (1 / s) hZsol.1.isStrictlyPositive,
      mul_one_div_cancel hs_pos.ne', CFC.rpow_one Z hZsol.1.posSemidef.nonneg]
  have h1 : ‖Y - X₀‖ ≤ (1 / s) * (k * c₁) ^ (1 - s) * ‖inner Y - inner X₀‖ := by
    have h0 := Matrix.PosDef.rpow_sub_rpow_norm_le (θ := 1 / s) (b := (k * c₁) ^ s)
      (by positivity) (div_le_one_of_le₀ hs (by positivity))
      (Real.rpow_pos_of_pos hkc₁_pos s) (hinner_bounds Y hY_mem).1 (hinner_bounds X₀ hX₀_mem).1
    rw [← Real.rpow_mul hkc₁_pos.le,
      show s * (1 / s - 1) = 1 - s by field_simp [hs_pos.ne']] at h0
    simpa only [G, ← heq_G Y hY_mem hY_sol, ← heq_G X₀ hX₀_mem hX₀_sol] using h0
  have h2 : ‖inner Y - inner X₀‖ ≤
      (t / (k * c₁) ^ (t + 1) * ‖A‖ ^ 2 + p / (k * c₁) ^ (p + 1) * ‖B‖ ^ 2) * ‖Y - X₀‖ := by
    have hdiff : inner Y - inner X₀ =
        Aᴴ * (X₀ ^ (-t) - Y ^ (-t)) * A + Bᴴ * (X₀ ^ (-p) - Y ^ (-p)) * B := by
      dsimp only [inner]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    have hAt :=
      Matrix.PosDef.rpow_neg_sub_rpow_neg_norm_le_of_pos ht_pos hkc₁_pos hX₀_mem.1 hY_mem.1
    have hBp :=
      Matrix.PosDef.rpow_neg_sub_rpow_neg_norm_le_of_pos hp_pos hkc₁_pos hX₀_mem.1 hY_mem.1
    rw [norm_sub_rev X₀ Y, Real.rpow_neg hkc₁_pos.le, ← div_eq_mul_inv] at hAt hBp
    calc ‖inner Y - inner X₀‖
        ≤ ‖Aᴴ * (X₀ ^ (-t) - Y ^ (-t)) * A‖ + ‖Bᴴ * (X₀ ^ (-p) - Y ^ (-p)) * B‖ :=
            hdiff ▸ norm_add_le _ _
      _ ≤ ‖A‖ ^ 2 * ‖X₀ ^ (-t) - Y ^ (-t)‖ + ‖B‖ ^ 2 * ‖X₀ ^ (-p) - Y ^ (-p)‖ :=
          add_le_add (l2_opNorm_conjTranspose_mul_mul_le A _)
            (l2_opNorm_conjTranspose_mul_mul_le B _)
      _ ≤ ‖A‖ ^ 2 * (t / (k * c₁) ^ (t + 1) * ‖Y - X₀‖) +
            ‖B‖ ^ 2 * (p / (k * c₁) ^ (p + 1) * ‖Y - X₀‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hAt (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hBp (sq_nonneg _))
      _ = (t / (k * c₁) ^ (t + 1) * ‖A‖ ^ 2 + p / (k * c₁) ^ (p + 1) * ‖B‖ ^ 2) * ‖Y - X₀‖ := by
          ring
  let δ := (1 / s) * (k * c₁) ^ (1 - s) *
    (t / (k * c₁) ^ (t + 1) * ‖A‖ ^ 2 + p / (k * c₁) ^ (p + 1) * ‖B‖ ^ 2)
  have hcontr : ‖Y - X₀‖ ≤ δ * ‖Y - X₀‖ :=
    (h1.trans (mul_le_mul_of_nonneg_left h2
      (mul_nonneg (by positivity) (Real.rpow_nonneg hkc₁_pos.le _)))).trans_eq
      (by dsimp only [δ]; ring)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith : (1 - δ) * ‖Y - X₀‖ ≤ 0) (sub_pos.mpr huniq))
    (norm_nonneg _)))

/-- Intended-domain joint-satisfiability witness in `Fin 1` showing that all existence and
uniqueness hypotheses of `thm3` hold simultaneously (`k = 3`, `s = 1`, `t = 2`, `p = 2`, `Q = 1`,
`A = B = (1 / 4) • 1`). -/
theorem thm3_fin_one_witness :
    let A : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let B : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let Q : Matrix (Fin 1) (Fin 1) ℂ := (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let hQ : Q.PosDef := Matrix.PosDef.one
    let s : ℝ := 1
    let t : ℝ := 2
    let p : ℝ := 2
    let k : ℝ := 3
    let c₁ := upperC1 t p A B Q hQ.isHermitian
    1 ≤ s ∧ 1 ≤ t ∧ 1 ≤ p ∧ IsUnit A ∧ IsUnit B ∧ Q.PosDef ∧
      0 < k ∧ k ^ (-t) + k ^ (-p) < 1 ∧
      (hQ.inv.isHermitian.smul (star_trivial (c₁ ^ s))).maxEigenvalue ≤
        (1 - k ^ (-t) - k ^ (-p)) * k ^ (-s) ∧
      (1 / s) * (k * c₁) ^ (1 - s) *
        (t / (k * c₁) ^ (t + 1) * ‖A‖ ^ 2 + p / (k * c₁) ^ (p + 1) * ‖B‖ ^ 2) < 1 ∧
      ∃! X, X ∈ Icc ((k * c₁) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (Q ^ (1 / s)) ∧
        IsEq1Solution s t p A B Q X := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let B : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let Q : Matrix (Fin 1) (Fin 1) ℂ := (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hA : IsUnit A := isUnit_real_smul_one (by norm_num)
  have hB : IsUnit B := hA; have hBA : B = A := rfl
  have hMA_eq : A * Q⁻¹ * Aᴴ = (1 / 16 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    simpa only [A, Q, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] using
      fin_one_smul_mul_inv_one_mul_conj (n := Fin 1) (1 / 4 : ℝ)
  have hmA : (isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian).maxEigenvalue = 1 / 16 := by
    rw [fin_one_maxEigenvalue, hMA_eq]; simp [Complex.real_smul]
  have hc₁ : upperC1 2 2 A B Q hQ.isHermitian = 1 / 4 := by
    rw [upperC1_def, hmA, max_self, show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
  have hkinv : (3 : ℝ) ^ (-2 : ℝ) + (3 : ℝ) ^ (-2 : ℝ) < 1 := by norm_num
  have hkeig : (hQ.inv.isHermitian.smul
      (star_trivial (upperC1 2 2 A B Q hQ.isHermitian ^ (1 : ℝ)))).maxEigenvalue ≤
      (1 - (3 : ℝ) ^ (-2 : ℝ) - (3 : ℝ) ^ (-2 : ℝ)) * (3 : ℝ) ^ (-1 : ℝ) := by
    rw [fin_one_maxEigenvalue, hc₁]
    simp only [Q, inv_one, Real.rpow_one, Matrix.smul_apply, Matrix.one_apply_eq,
      RCLike.re_to_complex, Complex.real_smul, mul_one, Complex.ofReal_re]; norm_num
  have hAnorm : ‖A‖ = 1 / 4 := fin_one_l2_opNorm_real_smul_one (by norm_num)
  have huniq : (1 / (1 : ℝ)) * ((3 : ℝ) * upperC1 2 2 A B Q hQ.isHermitian) ^ ((1 : ℝ) - 1) *
      (2 / ((3 : ℝ) * upperC1 2 2 A B Q hQ.isHermitian) ^ ((2 : ℝ) + 1) * ‖A‖ ^ 2 +
        2 / ((3 : ℝ) * upperC1 2 2 A B Q hQ.isHermitian) ^ ((2 : ℝ) + 1) * ‖B‖ ^ 2) < 1 := by
    rw [hBA, hc₁, hAnorm]; norm_num
  exact ⟨le_rfl, by norm_num, by norm_num, hA, hB, hQ, by norm_num, hkinv, hkeig, huniq,
    (thm3 (by norm_num) (by norm_num) (by norm_num) hA hB hQ (by norm_num) hkinv hkeig).2.2 huniq⟩

/-- Concrete `1 × 1` witness demonstrating that uniqueness in `thm3` holds only inside the
spectral interval `[(k * c₁) • 1, Q ^ (1 / s)]` and not globally among all positive definite
matrices: for `k = 50`, `s = t = p = 1`, `Q = 1`, `A = B = (1 / 10) • 1`, both
`((1 - √(23 / 25)) / 2) • 1` and `((1 + √(23 / 25)) / 2) • 1` are positive definite solutions,
while only the larger lies in `[(k * c₁) • 1, Q ^ (1 / s)]`. -/
theorem thm3_non_uniqueness_fin_one_witness :
    let A : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 10 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let B : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 10 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let Q : Matrix (Fin 1) (Fin 1) ℂ := (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let hQ : Q.PosDef := Matrix.PosDef.one
    let c₁ := upperC1 1 1 A B Q hQ.isHermitian
    let X₁ : Matrix (Fin 1) (Fin 1) ℂ :=
      ((1 - Real.sqrt (23 / 25)) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let X₂ : Matrix (Fin 1) (Fin 1) ℂ :=
      ((1 + Real.sqrt (23 / 25)) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    IsUnit A ∧ IsUnit B ∧ Q.PosDef ∧
      (hQ.inv.isHermitian.smul (star_trivial (c₁ ^ (1 : ℝ)))).maxEigenvalue ≤
        (1 - (50 : ℝ) ^ (-1 : ℝ) - (50 : ℝ) ^ (-1 : ℝ)) * (50 : ℝ) ^ (-1 : ℝ) ∧
      IsEq1Solution 1 1 1 A B Q X₁ ∧ IsEq1Solution 1 1 1 A B Q X₂ ∧ X₁ ≠ X₂ ∧
      X₂ ∈ Icc (((50 : ℝ) * c₁) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (Q ^ ((1 : ℝ) / 1)) ∧
      X₁ ∉ Icc (((50 : ℝ) * c₁) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (Q ^ ((1 : ℝ) / 1)) := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 10 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let B : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 10 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let Q : Matrix (Fin 1) (Fin 1) ℂ := (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hA : IsUnit A := isUnit_real_smul_one (by norm_num)
  have hB : IsUnit B := hA; have hBA : B = A := rfl
  have hMA_eq : A * Q⁻¹ * Aᴴ = (1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    simpa only [A, Q, show (1 / 10 : ℝ) ^ 2 = 1 / 100 by norm_num] using
      fin_one_smul_mul_inv_one_mul_conj (n := Fin 1) (1 / 10 : ℝ)
  have hmA : (isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian).maxEigenvalue = 1 / 100 := by
    rw [fin_one_maxEigenvalue, hMA_eq]; simp [Complex.real_smul]
  have hc₁ : upperC1 1 1 A B Q hQ.isHermitian = 1 / 100 := by
    rw [upperC1_def, hmA, div_one, Real.rpow_one, max_self]
  have hkeig : (hQ.inv.isHermitian.smul
      (star_trivial (upperC1 1 1 A B Q hQ.isHermitian ^ (1 : ℝ)))).maxEigenvalue ≤
      (1 - (50 : ℝ) ^ (-1 : ℝ) - (50 : ℝ) ^ (-1 : ℝ)) * (50 : ℝ) ^ (-1 : ℝ) := by
    rw [fin_one_maxEigenvalue, hc₁]
    simp only [Q, inv_one, Real.rpow_one, Matrix.smul_apply, Matrix.one_apply_eq,
      RCLike.re_to_complex, Complex.real_smul, mul_one, Complex.ofReal_re]; norm_num
  let r := Real.sqrt (23 / 25)
  have hr_sq : r ^ 2 = 23 / 25 := Real.sq_sqrt (by norm_num)
  have hr_gt : 4 / 5 < r := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_lt : r < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let r₁ : ℝ := (1 - r) / 2; let r₂ : ℝ := (1 + r) / 2
  have hsol_scalar : ∀ {x : ℝ}, 0 < x → x ^ 2 - x + 1 / 50 = 0 →
      IsEq1Solution 1 1 1 A B Q (x • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    intro x hx hquad; rw [isEq1Solution_iff]
    refine ⟨(Matrix.PosDef.one (n := Fin 1) (R := ℂ)).smul hx, ?_⟩
    rw [CFC.rpow_one _ ((Matrix.PosDef.one.smul hx).posSemidef.nonneg),
      smul_one_rpow hx (-1), Real.rpow_neg hx.le, Real.rpow_one, hBA,
      show Aᴴ * (x⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * A = (1 / 100 * x⁻¹ : ℝ) • 1 by
        simpa only [show (1 / 10 : ℝ) ^ 2 = 1 / 100 by norm_num] using
          fin_one_conj_smul_one (n := Fin 1) (1 / 10 : ℝ) x⁻¹,
      ← add_smul, ← add_smul, add_assoc,
      show x + (1 / 100 * x⁻¹ + 1 / 100 * x⁻¹) = 1 by field_simp [hx.ne']; linarith, one_smul]
  have hsol₁ := hsol_scalar (x := r₁) (by dsimp only [r₁]; linarith)
    (by dsimp only [r₁]; nlinarith [hr_sq])
  have hsol₂ := hsol_scalar (x := r₂) (by dsimp only [r₂]; linarith [Real.sqrt_nonneg (23 / 25)])
    (by dsimp only [r₂]; nlinarith [hr_sq])
  have hne : r₁ • (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠ r₂ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    intro heq; have hle := fin_one_le_of_smul_one_le_smul_one heq.symm.le
    dsimp only [r₁, r₂] at hle; linarith
  have hX₂_mem : r₂ • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈
      Icc (((50 : ℝ) * upperC1 1 1 A B Q hQ.isHermitian) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (Q ^ ((1 : ℝ) / 1)) := by
    rw [hc₁, div_one, CFC.rpow_one Q hQ.posSemidef.nonneg,
      show (50 : ℝ) * (1 / 100) = 1 / 2 by norm_num]
    refine ⟨smul_one_le_smul_one_of_le (show 1 / 2 ≤ r₂ by
      dsimp only [r₂]; linarith [Real.sqrt_nonneg (23 / 25)]), ?_⟩
    simpa only [one_smul] using
      smul_one_le_smul_one_of_le (show r₂ ≤ 1 by dsimp only [r₂]; linarith)
  have hX₁_nmem : r₁ • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∉
      Icc (((50 : ℝ) * upperC1 1 1 A B Q hQ.isHermitian) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (Q ^ ((1 : ℝ) / 1)) := by
    intro hmem; rw [hc₁] at hmem
    have hle := fin_one_le_of_smul_one_le_smul_one hmem.1
    dsimp only [r₁] at hle; linarith [hr_gt]
  refine ⟨hA, hB, hQ, hkeig, hsol₁, hsol₂, hne, hX₂_mem, hX₁_nmem⟩

end MainTheorems

end Papers.arxiv_1907_08408
