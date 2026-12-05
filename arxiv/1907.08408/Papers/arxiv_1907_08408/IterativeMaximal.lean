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

public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_1907_08408.Defs

import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.Loewner.PowerLipschitz
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import PaperLib.Topology.FixedPoint.CoupledFixedPoint.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow

/-!
# Maximal Solution Iteration, Error-Bound Repair, and Numerical Example for arXiv:1907.08408

Formalization of the iterative maximal-solution scheme, repaired sharp geometric error estimate,
counterexample to the unedited error estimate, maximal/greatest-solution remarks, and the
three-dimensional numerical illustration in Pakhira–Bose–Hossein, *Solutions of a class of
nonlinear matrix equations* (`arXiv:1907.08408`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1907_08408.thm6_repaired` and
  `Papers.arxiv_1907_08408.thm6_error_bound_counterexample`: existence, uniqueness,
  convergence, sharp shifted error estimate, and `Fin 1` counterexample to the unshifted bound.
- `Papers.arxiv_1907_08408.thm6_maximal_equ2`,
  `Papers.arxiv_1907_08408.thm6_orderMaximal_equ2`,
  `Papers.arxiv_1907_08408.thm6_maximal_eq1`,
  `Papers.arxiv_1907_08408.thm6_orderMaximal_eq1`: greatest and order-maximal Hermitian
  positive definite solution characterizations.
- `Papers.arxiv_1907_08408.ex1_satisfies_thm6_hypotheses` and
  `Papers.arxiv_1907_08408.ex1_existsUnique_solution` (with `ex1Q`, `ex1A`, `ex1B`, `ex1Alpha`,
  `ex1_isUnit_A`, `ex1_isUnit_B`, `ex1_posDef_Q`): three-dimensional numerical illustration.

## Source correspondence

Corresponds to `MH.tex` (`arXiv:1907.08408`), lines 443–541
(equation `\eqref{eq:15}`, Theorem `\ref{thm 6}`, maximal-solution remark, and `Example` with
equations `\eqref{exeq:1}`–`\eqref{exeq:2}`).

## Formalization Notes

Theorem `\ref{thm 6}` (`MH.tex:465`) states `‖Y_n - Ȳ‖ ≤ (δ ^ n / (1 - δ)) * max {‖Y_1 - Y_0‖}`
for all `n ≥ 0`, which fails at `n = 0, 1` when `Y_0 = α I` lies below `β I` (witnessed by
`thm6_error_bound_counterexample`). The sharp repaired estimate
`‖Y_k - Ȳ‖ ≤ (δ ^ (k - 1) / (1 - δ)) * ‖Y_2 - Y_1‖` for all `k ≥ 1` is proved in `thm6_repaired`.
-/

public section

noncomputable section

namespace Papers.arxiv_1907_08408

open Set PaperLib
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

section SharedPrivateHelpers

private lemma l2_opNorm_one_eq_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ‖(1 : Matrix n n ℂ)‖ = 1 :=
  le_antisymm Matrix.l2_opNorm_one_le (by let _ : n := Classical.arbitrary n; simp)

private lemma norm_real_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (c : ℝ) :
    ‖c • (1 : Matrix n n ℂ)‖ = |c| := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := ℂ)
  rw [norm_smul, Real.norm_eq_abs, l2_opNorm_one_eq_one, mul_one]

private lemma isUnit_pos_norm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : 0 < ‖M‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  rcases hM with ⟨u, rfl⟩
  have h1 : ‖(1 : Matrix n n ℂ)‖ = 0 := by rw [← u.mul_inv, h0, Matrix.zero_mul, norm_zero]
  exact one_ne_zero (l2_opNorm_one_eq_one.symm.trans h1)

private lemma le_norm_of_smul_one_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {r : ℝ} {M : Matrix n n ℂ} (hM : r • (1 : Matrix n n ℂ) ≤ M) : r ≤ ‖M‖ := by
  let i : n := Classical.arbitrary n; let x : n → ℂ := Pi.single i 1
  have hpsd := (Matrix.le_iff.mp hM).re_dotProduct_nonneg x
  have hsub : star x ⬝ᵥ ((M - r • (1 : Matrix n n ℂ)) *ᵥ x) = M i i - (r : ℂ) := by
    simp [x, dotProduct, Matrix.mulVec_single, Pi.single_apply, Complex.real_smul]
  rw [hsub] at hpsd
  change 0 ≤ Complex.re (M i i - (r : ℂ)) at hpsd
  rw [Complex.sub_re, Complex.ofReal_re, sub_nonneg] at hpsd
  exact (hpsd.trans ((le_abs_self _).trans (RCLike.abs_re_le_norm (M i i)))).trans
    (Matrix.norm_apply_le_l2_opNorm M i i)

private lemma isHermitian_real_smul_one {n : Type*} [DecidableEq n] (c : ℝ) :
    (c • (1 : Matrix n n ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]

private lemma le_minEigenvalue_of_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℂ} (hM : M.IsHermitian) {c : ℝ}
    (hc : c • (1 : Matrix n n ℂ) ≤ M) : c ≤ hM.minEigenvalue :=
  (hM.smul_one_le_iff_le_spectrum c).mp hc hM.minEigenvalue
    (hM.spectrum_real_eq_range_eigenvalues ▸ hM.isLeast_range_eigenvalues_minEigenvalue.1)

private lemma minEigenvalue_real_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (c : ℝ) : (isHermitian_real_smul_one (n := n) c).minEigenvalue = c := by
  let hM := isHermitian_real_smul_one (n := n) c
  refine le_antisymm ?_ (le_minEigenvalue_of_smul_one_le hM le_rfl)
  exact (hM.le_smul_one_iff_spectrum_le c).mp le_rfl hM.minEigenvalue
    (hM.spectrum_real_eq_range_eigenvalues ▸ hM.isLeast_range_eigenvalues_minEigenvalue.1)

private lemma conjugate_conjTranspose_le {n : Type*} [Fintype n]
    (C : Matrix n n ℂ) {X Y : Matrix n n ℂ} (hXY : X ≤ Y) : Cᴴ * X * C ≤ Cᴴ * Y * C := by
  classical
  simpa only [Matrix.conjTranspose_conjTranspose] using conjugate_le_conjugate Cᴴ hXY

private lemma nonneg_conjTranspose_mul_posDef_rpow_mul {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℂ) {Y : Matrix n n ℂ} (hY : Y.PosDef) (r : ℝ) : 0 ≤ Cᴴ * Y ^ r * C := by
  simpa only [Matrix.mul_zero, Matrix.zero_mul] using
    conjugate_conjTranspose_le C (hY.rpow_posDef r).posSemidef.nonneg

private lemma isEqu2Solution_rpow_of_isEq1Solution {n : Type*} [Fintype n] [DecidableEq n]
    {s t p : ℝ} (hs : 0 < s) {A B Q X : Matrix n n ℂ} (hX : IsEq1Solution s t p A B Q X) :
    IsEqu2Solution s t p A B Q (X ^ s) ∧ (X ^ s) ^ (1 / s) = X := by
  obtain ⟨hXpos, hXeq⟩ := (isEq1Solution_iff s t p A B Q X).mp hX
  have hXsp : IsStrictlyPositive X := Matrix.isStrictlyPositive_iff_posDef.mpr hXpos
  have hpow (r : ℝ) : (X ^ s) ^ (r / s) = X ^ r := by
    rw [CFC.rpow_rpow X s (r / s) hXsp, mul_div_cancel₀ r hs.ne']
  have h3 : (X ^ s) ^ (1 / s) = X := by
    rw [CFC.rpow_rpow X s (1 / s) hXsp, mul_one_div_cancel hs.ne',
      CFC.rpow_one X hXpos.posSemidef.nonneg]
  refine ⟨(isEqu2Solution_iff s t p A B Q (X ^ s)).mpr ⟨hXpos.rpow_posDef s, ?_⟩, h3⟩
  rw [← neg_div, hpow (-t), ← neg_div, hpow (-p), hXeq]

private lemma isEq1Solution_rpow_inv_of_isEqu2Solution {n : Type*} [Fintype n] [DecidableEq n]
    {s t p : ℝ} (hs : 0 < s) {A B Q Y : Matrix n n ℂ} (hY : IsEqu2Solution s t p A B Q Y) :
    IsEq1Solution s t p A B Q (Y ^ (1 / s)) := by
  obtain ⟨hYpos, hYeq⟩ := (isEqu2Solution_iff s t p A B Q Y).mp hY
  have hYsp : IsStrictlyPositive Y := Matrix.isStrictlyPositive_iff_posDef.mpr hYpos
  have h1 : (Y ^ (1 / s)) ^ s = Y := by
    rw [CFC.rpow_rpow Y (1 / s) s hYsp, one_div_mul_cancel hs.ne',
      CFC.rpow_one Y hYpos.posSemidef.nonneg]
  have hpow (r : ℝ) : (Y ^ (1 / s)) ^ (-r) = Y ^ (-(r / s)) := by
    rw [CFC.rpow_rpow Y (1 / s) (-r) hYsp, show (1 / s) * (-r) = -(r / s) by ring]
  exact (isEq1Solution_iff _ _ _ _ _ _ _).mpr
    ⟨hYpos.rpow_posDef (1 / s), by rwa [h1, hpow t, hpow p]⟩

private lemma thm6Step_eq_self_iff {n : Type*} [Fintype n] [DecidableEq n]
    (s t p : ℝ) (A B Q Y : Matrix n n ℂ) :
    thm6Step s t p A B Q Y = Y ↔ Y + Aᴴ * Y ^ (-(t / s)) * A + Bᴴ * Y ^ (-(p / s)) * B = Q := by
  rw [thm6Step_def, sub_sub, sub_eq_iff_eq_add, ← add_assoc, eq_comm]

private lemma thm6Step_mono_on_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {s t p : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hts : t ≤ s) (hps : p ≤ s)
    (A B Q : Matrix n n ℂ) {Y Z : Matrix n n ℂ} (hY : Y.PosDef) (hYZ : Y ≤ Z) :
    thm6Step s t p A B Q Y ≤ thm6Step s t p A B Q Z := by
  have hmem {r : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) : -(r / s) ∈ Set.Icc (-1 : ℝ) 0 :=
    ⟨neg_le_neg_iff.mpr (div_le_one_of_le₀ hrs hs.le), neg_nonpos.mpr (div_nonneg hr0 hs.le)⟩
  rw [thm6Step_def, thm6Step_def]
  exact sub_le_sub (sub_le_sub_left (conjugate_conjTranspose_le A
      (hY.rpow_le_rpow_of_mem_Icc_neg_one_zero (hmem ht hts) hYZ)) Q)
    (conjugate_conjTranspose_le B (hY.rpow_le_rpow_of_mem_Icc_neg_one_zero (hmem hp hps) hYZ))

private lemma thm6Step_at_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (s t p : ℝ) {α : ℝ} (hα : 0 < α) (A B Q : Matrix n n ℂ) :
    thm6Step s t p A B Q (α • (1 : Matrix n n ℂ)) =
      Q - α ^ (-(t / s)) • (Aᴴ * A) - α ^ (-(p / s)) • (Bᴴ * B) := by
  rw [thm6Step_def, smul_one_rpow hα (-(t / s)), smul_one_rpow hα (-(p / s)),
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]

private lemma thm6_alpha_lt_beta {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p α : ℝ} {A B Q : Matrix n n ℂ} (hQ : Q.PosDef) (hα_pos : 0 < α)
    (hα_eq16 : α + α ^ (-(t / s)) * ‖A‖ ^ 2 + α ^ (-(p / s)) * ‖B‖ ^ 2 <
      hQ.isHermitian.minEigenvalue) :
    α < thm6Beta s t p α A B Q hQ.isHermitian := by
  have hle (C : Matrix n n ℂ) (r : ℝ) :
      α ^ r • (Cᴴ * C) ≤ (α ^ r * ‖C‖ ^ 2) • (1 : Matrix n n ℂ) := by
    rw [← smul_smul]
    exact smul_le_smul_of_nonneg_left (conjTranspose_mul_self_le_sq_norm_smul_one C)
      (Real.rpow_nonneg hα_pos.le _)
  have hM_ge : (hQ.isHermitian.minEigenvalue - α ^ (-(t / s)) * ‖A‖ ^ 2 -
        α ^ (-(p / s)) * ‖B‖ ^ 2) • (1 : Matrix n n ℂ) ≤
      Q - α ^ (-(t / s)) • (Aᴴ * A) - α ^ (-(p / s)) • (Bᴴ * B) := by
    rw [sub_smul, sub_smul]
    exact sub_le_sub (sub_le_sub hQ.isHermitian.minEigenvalue_smul_one_le (hle A _)) (hle B _)
  have hβ_ge : hQ.isHermitian.minEigenvalue - α ^ (-(t / s)) * ‖A‖ ^ 2 -
      α ^ (-(p / s)) * ‖B‖ ^ 2 ≤ thm6Beta s t p α A B Q hQ.isHermitian := by
    rw [thm6Beta_def]; exact le_minEigenvalue_of_smul_one_le _ hM_ge
  linarith

private lemma thm6Step_mem_Icc_beta_Q {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p α : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hts : t ≤ s) (hps : p ≤ s)
    (A B : Matrix n n ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosDef) (hα_pos : 0 < α)
    {Y : Matrix n n ℂ} (hY : α • (1 : Matrix n n ℂ) ≤ Y) :
    thm6Step s t p A B Q Y ∈
      Set.Icc (thm6Beta s t p α A B Q hQ.isHermitian • (1 : Matrix n n ℂ)) Q := by
  have hY_pos : Y.PosDef := Matrix.posDef_of_smul_one_le hα_pos hY
  have hmono := thm6Step_mono_on_posDef hs ht hp hts hps A B Q
    ((Matrix.PosDef.one (n := n) (R := ℂ)).smul hα_pos) hY
  rw [thm6Step_at_smul_one s t p hα_pos A B Q] at hmono
  have hM_herm := isHermitian_sub_smul_gram_sub_smul_gram hQ.isHermitian
    (α ^ (-(t / s))) (α ^ (-(p / s))) A B
  refine ⟨by rw [thm6Beta_def]; exact hM_herm.minEigenvalue_smul_one_le.trans hmono, ?_⟩
  rw [thm6Step_def]
  exact (sub_le_self _ (nonneg_conjTranspose_mul_posDef_rpow_mul B hY_pos (-(p / s)))).trans
    (sub_le_self _ (nonneg_conjTranspose_mul_posDef_rpow_mul A hY_pos (-(t / s))))

private lemma thm6_Q_mem_Icc_beta_Q {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p α : ℝ} (A B : Matrix n n ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosDef) (hα_pos : 0 < α) :
    Q ∈ Set.Icc (thm6Beta s t p α A B Q hQ.isHermitian • (1 : Matrix n n ℂ)) Q := by
  have hM_herm := isHermitian_sub_smul_gram_sub_smul_gram hQ.isHermitian
    (α ^ (-(t / s))) (α ^ (-(p / s))) A B
  have hnn (C : Matrix n n ℂ) (r : ℝ) : 0 ≤ α ^ r • (Cᴴ * C) :=
    smul_nonneg (Real.rpow_nonneg hα_pos.le _) (Matrix.posSemidef_conjTranspose_mul_self C).nonneg
  rw [Set.mem_Icc, thm6Beta_def]
  exact ⟨hM_herm.minEigenvalue_smul_one_le.trans
    ((sub_le_self _ (hnn B _)).trans (sub_le_self _ (hnn A _))), le_rfl⟩

private lemma thm6_delta_bounds {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p β : ℝ} (hs : 0 < s) (ht : 0 < t) (hp : 0 < p) (hβ : 0 < β)
    {A B : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B)
    (hβ_cond : t * β ^ (-(t / s)) * ‖A‖ ^ 2 + p * β ^ (-(p / s)) * ‖B‖ ^ 2 < s * β) :
    0 < thm6Delta s t p β A B ∧ thm6Delta s t p β A B < 1 := by
  rw [thm6Delta_def]
  have hA_pos : 0 < ‖A‖ := isUnit_pos_norm hA
  have hB_pos : 0 < ‖B‖ := isUnit_pos_norm hB
  refine ⟨by positivity, ?_⟩
  have hdiv : (t / s) * ‖A‖ ^ 2 * β ^ (-(t / s) - 1) +
      (p / s) * ‖B‖ ^ 2 * β ^ (-(p / s) - 1) =
      (t * β ^ (-(t / s)) * ‖A‖ ^ 2 + p * β ^ (-(p / s)) * ‖B‖ ^ 2) / (s * β) := by
    rw [sub_eq_add_neg (-(t / s)) 1, Real.rpow_add hβ, Real.rpow_neg_one,
      sub_eq_add_neg (-(p / s)) 1, Real.rpow_add hβ, Real.rpow_neg_one]
    field_simp [hs.ne', hβ.ne']
  rw [hdiv, div_lt_one (mul_pos hs hβ)]
  exact hβ_cond

private lemma thm6_fixedPoint_core {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) (hts : t ≤ s) (hps : p ≤ s)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ hQ.isHermitian.minEigenvalue)
    (hα_eq16 : α + α ^ (-(t / s)) * ‖A‖ ^ 2 + α ^ (-(p / s)) * ‖B‖ ^ 2 <
      hQ.isHermitian.minEigenvalue)
    (hβ_cond : t * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(t / s)) * ‖A‖ ^ 2 +
        p * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(p / s)) * ‖B‖ ^ 2 <
      s * (thm6Beta s t p α A B Q hQ.isHermitian)) :
    let β := thm6Beta s t p α A B Q hQ.isHermitian
    let δ := thm6Delta s t p β A B
    α ≤ β ∧ 0 < β ∧ 0 < δ ∧ δ < 1 ∧
      ∃ Ybar : Matrix n n ℂ,
        Ybar ∈ Set.Icc (β • (1 : Matrix n n ℂ)) Q ∧
        Ybar ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q ∧
        IsEqu2Solution s t p A B Q Ybar ∧
        (∀ Y' : Matrix n n ℂ,
          Y' ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q → IsEqu2Solution s t p A B Q Y' → Y' = Ybar) ∧
        (∀ X : Matrix n n ℂ, X ∈ Set.Icc (β • (1 : Matrix n n ℂ)) Q →
          Filter.Tendsto (fun k ↦ (thm6Step s t p A B Q)^[k] X) Filter.atTop (nhds Ybar)) ∧
        (∀ k : ℕ, thm6Iter s t p α A B Q k ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q) ∧
        Filter.Tendsto (thm6Iter s t p α A B Q) Filter.atTop (nhds Ybar) ∧
        (∀ k ≥ 1, ‖thm6Iter s t p α A B Q k - Ybar‖ ≤
          δ ^ (k - 1) / (1 - δ) * ‖thm6Iter s t p α A B Q 2 - thm6Iter s t p α A B Q 1‖) := by
  let β := thm6Beta s t p α A B Q hQ.isHermitian
  let δ := thm6Delta s t p β A B
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hts_pos : 0 < t / s := div_pos ht0 hs0
  have hps_pos : 0 < p / s := div_pos hp0 hs0
  have hts_le : t / s ≤ 1 := div_le_one_of_le₀ hts hs0.le
  have hps_le : p / s ≤ 1 := div_le_one_of_le₀ hps hs0.le
  have hαβ_lt : α < β := thm6_alpha_lt_beta hQ hα_pos hα_eq16
  have hαβ : α ≤ β := hαβ_lt.le
  have hβ_pos : 0 < β := hα_pos.trans hαβ_lt
  obtain ⟨hδ0, hδ1⟩ := thm6_delta_bounds hs0 ht0 hp0 hβ_pos hA hB hβ_cond
  let S : Set (Matrix n n ℂ) := Set.Icc (β • (1 : Matrix n n ℂ)) Q
  have hS_posDef : ∀ Y ∈ S, Y.PosDef := fun Y hY ↦ Matrix.posDef_of_smul_one_le hβ_pos hY.1
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)
  have : CompleteSpace S := (isClosed_Icc : IsClosed S).completeSpace_coe
  have hmap : ∀ Y ∈ S, thm6Step s t p A B Q Y ∈ S := fun Y hY ↦
    thm6Step_mem_Icc_beta_Q hs0 ht0.le hp0.le hts hps A B hQ hα_pos
      ((smul_le_smul_of_nonneg_right hαβ Matrix.PosSemidef.one.nonneg).trans hY.1)
  let T : S → S := fun Y ↦ ⟨thm6Step s t p A B Q Y.1, hmap Y.1 Y.2⟩
  have hbound : ∀ x y : S, ∃ z : S, (x ≤ z ∧ y ≤ z) ∨ (z ≤ x ∧ z ≤ y) :=
    fun x y ↦ ⟨⟨Q, thm6_Q_mem_Icc_beta_Q A B hQ hα_pos⟩, Or.inl ⟨x.2.2, y.2.2⟩⟩
  have hcont_term (C : Matrix n n ℂ) {r : ℝ} (hr : 0 ≤ r) :
      ContinuousOn (fun Y : Matrix n n ℂ ↦ Cᴴ * Y ^ (-r) * C) S :=
    (continuousOn_const.mul (continuousOn_rpow_neg_posDef hS_posDef hr)).mul continuousOn_const
  have hcont : Continuous T := (continuousOn_iff_continuous_domRestrict.mp
    (((continuousOn_const.sub (hcont_term A hts_pos.le)).sub
      (hcont_term B hps_pos.le)).congr fun Y _ ↦ thm6Step_def s t p A B Q Y)).subtype_mk _
  have hmono : Monotone T := fun Y Z hYZ ↦
    thm6Step_mono_on_posDef hs0 ht0.le hp0.le hts hps A B Q (hS_posDef Y.1 Y.2) hYZ
  have hcontr : CoupledMixedMonotone.IsOrderedContraction δ T := by
    intro Z Y hYZ
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hsub : (T Z).1 - (T Y).1 = Aᴴ * (Y.1 ^ (-(t / s)) - Z.1 ^ (-(t / s))) * A +
        Bᴴ * (Y.1 ^ (-(p / s)) - Z.1 ^ (-(p / s))) * B := by
      change thm6Step s t p A B Q Z.1 - thm6Step s t p A B Q Y.1 = _
      rw [thm6Step_def, thm6Step_def, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.sub_mul]; abel
    have ht_lip := Matrix.PosDef.rpow_neg_sub_rpow_neg_norm_le hts_pos hts_le hβ_pos Y.2.1 Z.2.1
    have hp_lip := Matrix.PosDef.rpow_neg_sub_rpow_neg_norm_le hps_pos hps_le hβ_pos Y.2.1 Z.2.1
    rw [show -(t / s + 1) = -(t / s) - 1 by ring] at ht_lip
    rw [show -(p / s + 1) = -(p / s) - 1 by ring] at hp_lip
    calc ‖(T Z).1 - (T Y).1‖
        ≤ ‖Aᴴ * (Y.1 ^ (-(t / s)) - Z.1 ^ (-(t / s))) * A‖ +
            ‖Bᴴ * (Y.1 ^ (-(p / s)) - Z.1 ^ (-(p / s))) * B‖ := hsub ▸ norm_add_le _ _
      _ ≤ ‖A‖ ^ 2 * ‖Y.1 ^ (-(t / s)) - Z.1 ^ (-(t / s))‖ +
            ‖B‖ ^ 2 * ‖Y.1 ^ (-(p / s)) - Z.1 ^ (-(p / s))‖ :=
          add_le_add (l2_opNorm_conjTranspose_mul_mul_le A _)
            (l2_opNorm_conjTranspose_mul_mul_le B _)
      _ ≤ ‖A‖ ^ 2 * ((t / s) * β ^ (-(t / s) - 1) * ‖Y.1 - Z.1‖) +
            ‖B‖ ^ 2 * ((p / s) * β ^ (-(p / s) - 1) * ‖Y.1 - Z.1‖) :=
          add_le_add (mul_le_mul_of_nonneg_left ht_lip (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hp_lip (sq_nonneg _))
      _ = δ * ‖Z.1 - Y.1‖ := by
          rw [norm_sub_rev Y.1 Z.1]; dsimp only [δ]; rw [thm6Delta_def]; ring
  have hY1_mem : thm6Iter s t p α A B Q 1 ∈ S := by
    rw [thm6Iter_succ, thm6Iter_zero]
    exact thm6Step_mem_Icc_beta_Q hs0 ht0.le hp0.le hts hps A B hQ hα_pos le_rfl
  let x₁ : S := ⟨thm6Iter s t p α A B Q 1, hY1_mem⟩
  have hx₁_le : x₁ ≤ T x₁ := by
    change thm6Iter s t p α A B Q 1 ≤ thm6Step s t p A B Q (thm6Iter s t p α A B Q 1)
    rw [thm6Iter_succ, thm6Iter_zero]
    have h01 : α • (1 : Matrix n n ℂ) ≤ thm6Step s t p A B Q (α • (1 : Matrix n n ℂ)) :=
      (smul_le_smul_of_nonneg_right hαβ Matrix.PosSemidef.one.nonneg).trans
        (thm6Step_mem_Icc_beta_Q hs0 ht0.le hp0.le hts hps A B hQ hα_pos le_rfl).1
    exact thm6Step_mono_on_posDef hs0 ht0.le hp0.le hts hps A B Q
      ((Matrix.PosDef.one (n := n) (R := ℂ)).smul hα_pos) h01
  obtain ⟨Ybar_sub, ⟨hfp, hconv⟩, _⟩ :=
    CoupledMixedMonotone.ranReurings_existsUnique_fixedPoint
      hbound hcont (Or.inl hmono) hδ0.le hδ1 hcontr ⟨x₁, Or.inl hx₁_le⟩
  have hT_iter (x : S) (k : ℕ) : (T^[k] x).1 = (thm6Step s t p A B Q)^[k] x.1 := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (T x)]
  have hYbar_mem_alpha : Ybar_sub.1 ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q :=
    ⟨(smul_le_smul_of_nonneg_right hαβ Matrix.PosSemidef.one.nonneg).trans Ybar_sub.2.1,
      Ybar_sub.2.2⟩
  have hYbar_sol : IsEqu2Solution s t p A B Q Ybar_sub.1 :=
    (isEqu2Solution_iff _ _ _ _ _ _ _).mpr ⟨hS_posDef Ybar_sub.1 Ybar_sub.2,
      (thm6Step_eq_self_iff s t p A B Q Ybar_sub.1).mp (congrArg Subtype.val hfp)⟩
  have hYbar_uniq : ∀ Y' ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q,
      IsEqu2Solution s t p A B Q Y' → Y' = Ybar_sub.1 := by
    intro Y' hY'_alpha hY'_sol
    have hY'_step : thm6Step s t p A B Q Y' = Y' :=
      (thm6Step_eq_self_iff s t p A B Q Y').mpr ((isEqu2Solution_iff _ _ _ _ _ _ _).mp hY'_sol).2
    let y' : S := ⟨Y', hY'_step ▸ thm6Step_mem_Icc_beta_Q hs0 ht0.le hp0.le hts hps
      A B hQ hα_pos hY'_alpha.1⟩
    have hy'_lim : Filter.Tendsto (fun k ↦ T^[k] y') Filter.atTop (nhds y') := by
      rw [show (fun k ↦ T^[k] y') = fun _ ↦ y' from
        funext fun k ↦ Function.IsFixedPt.iterate (Subtype.ext hY'_step) k]
      exact tendsto_const_nhds
    exact congrArg Subtype.val (tendsto_nhds_unique hy'_lim (hconv y'))
  have hconv_amb (X : Matrix n n ℂ) (hX : X ∈ S) : Filter.Tendsto
      (fun k ↦ (thm6Step s t p A B Q)^[k] X) Filter.atTop (nhds Ybar_sub.1) :=
    (continuous_subtype_val.continuousAt.tendsto.comp (hconv ⟨X, hX⟩)).congr (hT_iter ⟨X, hX⟩)
  have hiter_shift (m : ℕ) : (T^[m] x₁).1 = thm6Iter s t p α A B Q (m + 1) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', thm6Iter_succ]; exact congrArg _ ih
  have hconv_iter : Filter.Tendsto (thm6Iter s t p α A B Q) Filter.atTop (nhds Ybar_sub.1) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact (continuous_subtype_val.continuousAt.tendsto.comp (hconv x₁)).congr hiter_shift
  have hstep_geom (m : ℕ) : dist (T^[m + 1] x₁) (T^[m] x₁) ≤ δ ^ m * dist (T x₁) x₁ := by
    simpa only [Function.iterate_succ_apply] using
      hcontr.dist_iterate_le_of_comparable hδ0.le (Or.inl hmono) (Or.inr hx₁_le) m
  have hgeom := (CoupledMixedMonotone.cauchySeq_and_dist_le_of_step_geometric
    hδ0.le hδ1 dist_nonneg hstep_geom).2 (hconv x₁)
  have herr : ∀ k ≥ 1, ‖thm6Iter s t p α A B Q k - Ybar_sub.1‖ ≤
      δ ^ (k - 1) / (1 - δ) * ‖thm6Iter s t p α A B Q 2 - thm6Iter s t p α A B Q 1‖ := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; have hm := hgeom m
    rw [Subtype.dist_eq, dist_eq_norm, hiter_shift m, Subtype.dist_eq, dist_eq_norm,
      show (T x₁).1 = thm6Iter s t p α A B Q 2 from by rw [thm6Iter_succ]] at hm
    simpa only [Nat.add_sub_cancel] using hm
  have hiter_mem : ∀ k : ℕ, thm6Iter s t p α A B Q k ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q := by
    intro k
    induction k with
    | zero =>
      rw [thm6Iter_zero]
      exact ⟨le_rfl, (smul_le_smul_of_nonneg_right hα_le
        Matrix.PosSemidef.one.nonneg).trans hQ.isHermitian.minEigenvalue_smul_one_le⟩
    | succ m hm =>
      rw [thm6Iter_succ]
      have hmb := thm6Step_mem_Icc_beta_Q hs0 ht0.le hp0.le hts hps A B hQ hα_pos hm.1
      exact ⟨(smul_le_smul_of_nonneg_right hαβ Matrix.PosSemidef.one.nonneg).trans hmb.1, hmb.2⟩
  exact ⟨hαβ, hβ_pos, hδ0, hδ1, Ybar_sub.1, Ybar_sub.2, hYbar_mem_alpha, hYbar_sol,
    hYbar_uniq, hconv_amb, hiter_mem, hconv_iter, herr⟩

end SharedPrivateHelpers

section Theorem6Repaired

/-- Existence, uniqueness, convergence, and sharp shifted geometric error bound for the
fixed-point iteration solving the normalized and original nonlinear matrix equations. -/
theorem thm6_repaired {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) (hts : t ≤ s) (hps : p ≤ s)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ hQ.isHermitian.minEigenvalue)
    (hα_eq16 : α + α ^ (-(t / s)) * ‖A‖ ^ 2 + α ^ (-(p / s)) * ‖B‖ ^ 2 <
      hQ.isHermitian.minEigenvalue)
    (hβ_cond : t * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(t / s)) * ‖A‖ ^ 2 +
        p * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(p / s)) * ‖B‖ ^ 2 <
      s * (thm6Beta s t p α A B Q hQ.isHermitian)) :
    let β := thm6Beta s t p α A B Q hQ.isHermitian
    let δ := thm6Delta s t p β A B
    α ≤ β ∧ 0 < β ∧ 0 < δ ∧ δ < 1 ∧
      ∃ Ybar : Matrix n n ℂ,
        Ybar ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q ∧
        Ybar ∈ Set.Icc (β • (1 : Matrix n n ℂ)) Q ∧
        IsEqu2Solution s t p A B Q Ybar ∧
        (∀ Y' : Matrix n n ℂ,
          Y' ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q → IsEqu2Solution s t p A B Q Y' → Y' = Ybar) ∧
        Ybar ^ (1 / s) ∈ Set.Icc (α ^ (1 / s) • (1 : Matrix n n ℂ)) (Q ^ (1 / s)) ∧
        IsEq1Solution s t p A B Q (Ybar ^ (1 / s)) ∧
        Filter.Tendsto (thm6Iter s t p α A B Q) Filter.atTop (nhds Ybar) ∧
        Filter.Tendsto (fun k ↦ (thm6Iter s t p α A B Q k) ^ (1 / s)) Filter.atTop
          (nhds (Ybar ^ (1 / s))) ∧
        (∀ k ≥ 1, ‖thm6Iter s t p α A B Q k - Ybar‖ ≤
          δ ^ (k - 1) / (1 - δ) * ‖thm6Iter s t p α A B Q 2 - thm6Iter s t p α A B Q 1‖) := by
  obtain ⟨hαβ, hβ_pos, hδ0, hδ1, Ybar, hYbar_beta, hYbar_alpha, hYbar_sol, hYbar_uniq,
    _, hiter_mem, hconv, herr⟩ :=
    thm6_fixedPoint_core hs ht hp hts hps hA hB hQ hα_pos hα_le hα_eq16 hβ_cond
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h1s_mem : 1 / s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨one_div_nonneg.mpr hs0.le, div_le_one_of_le₀ hs hs0.le⟩
  have hYbar_pos : Ybar.PosDef := Matrix.posDef_of_smul_one_le hα_pos hYbar_alpha.1
  have hXbar_mem : Ybar ^ (1 / s) ∈
      Set.Icc (α ^ (1 / s) • (1 : Matrix n n ℂ)) (Q ^ (1 / s)) :=
    ⟨smul_one_rpow_le_rpow hα_pos h1s_mem.1 hYbar_alpha.1,
      hYbar_pos.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one h1s_mem hYbar_alpha.2⟩
  have hconv_rpow : Filter.Tendsto (fun k ↦ (thm6Iter s t p α A B Q k) ^ (1 / s))
      Filter.atTop (nhds (Ybar ^ (1 / s))) := by
    have hcont_rpow := continuousOn_rpow_nonneg (S := Set.Icc (α • (1 : Matrix n n ℂ)) Q)
      (fun Y hY ↦ (Matrix.posDef_of_smul_one_le hα_pos hY.1).posSemidef) h1s_mem.1
    exact (hcont_rpow Ybar hYbar_alpha).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hconv
        (Filter.Eventually.of_forall hiter_mem))
  exact ⟨hαβ, hβ_pos, hδ0, hδ1, Ybar, hYbar_alpha, hYbar_beta, hYbar_sol, hYbar_uniq,
    hXbar_mem, isEq1Solution_rpow_inv_of_isEqu2Solution hs0 hYbar_sol, hconv, hconv_rpow, herr⟩

end Theorem6Repaired

section Counterexample

/-- Concrete scalar-matrix instance in dimension one satisfying all standing and iterative
theorem hypotheses, while violating the unshifted geometric error estimate at indices `0` and `1`.
-/
theorem thm6_error_bound_counterexample :
    ∃ (A B Q : Matrix (Fin 1) (Fin 1) ℂ) (s t p α : ℝ) (hQ : Q.PosDef),
      IsUnit A ∧ IsUnit B ∧
      1 ≤ s ∧ 1 ≤ t ∧ 1 ≤ p ∧ t ≤ s ∧ p ≤ s ∧
      0 < α ∧ α ≤ hQ.isHermitian.minEigenvalue ∧
      α + α ^ (-(t / s)) * ‖A‖ ^ 2 + α ^ (-(p / s)) * ‖B‖ ^ 2 <
        hQ.isHermitian.minEigenvalue ∧
      t * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(t / s)) * ‖A‖ ^ 2 +
          p * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(p / s)) * ‖B‖ ^ 2 <
        s * (thm6Beta s t p α A B Q hQ.isHermitian) ∧
      ∃ Ybar : Matrix (Fin 1) (Fin 1) ℂ,
        Ybar ∈ Set.Icc (α • (1 : Matrix (Fin 1) (Fin 1) ℂ)) Q ∧
        IsEqu2Solution s t p A B Q Ybar ∧
        (∀ Y' : Matrix (Fin 1) (Fin 1) ℂ,
          Y' ∈ Set.Icc (α • (1 : Matrix (Fin 1) (Fin 1) ℂ)) Q →
            IsEqu2Solution s t p A B Q Y' → Y' = Ybar) ∧
        (let δ := thm6Delta s t p (thm6Beta s t p α A B Q hQ.isHermitian) A B
         δ ^ (0 : ℕ) / (1 - δ) *
             ‖thm6Iter s t p α A B Q 1 - thm6Iter s t p α A B Q 0‖ <
           ‖thm6Iter s t p α A B Q 0 - Ybar‖ ∧
         δ ^ (1 : ℕ) / (1 - δ) *
             ‖thm6Iter s t p α A B Q 1 - thm6Iter s t p α A B Q 0‖ <
           ‖thm6Iter s t p α A B Q 1 - Ybar‖) := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := 1
  let B : Matrix (Fin 1) (Fin 1) ℂ := (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let Q : Matrix (Fin 1) (Fin 1) ℂ := (12 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let s : ℝ := 2; let t : ℝ := 2; let p : ℝ := 1; let α : ℝ := 1 / 9
  have hA : IsUnit A := isUnit_one
  have hB : IsUnit B := ⟨⟨B, (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ),
    by simp [B, smul_smul], by simp [B, smul_smul]⟩, rfl⟩
  have hQ : Q.PosDef := (Matrix.PosDef.one (n := Fin 1) (R := ℂ)).smul (by norm_num)
  have hQ_min : hQ.isHermitian.minEigenvalue = 12 := minEigenvalue_real_smul_one 12
  have hAnorm : ‖A‖ = 1 := l2_opNorm_one_eq_one
  have hBnorm : ‖B‖ = 1 / 3 := by rw [norm_real_smul_one]; norm_num
  have hα_half : α ^ (-(p / s)) = 3 := by
    rw [show -(p / s) = -(1 / 2 : ℝ) by norm_num [p, s], Real.rpow_neg (by norm_num),
      show α = (1 / 3) ^ (2 : ℝ) by norm_num [α], ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα_one : α ^ (-(t / s)) = 9 := by
    rw [show -(t / s) = (-1 : ℝ) by norm_num [t, s], Real.rpow_neg_one]; norm_num [α]
  have hα_eq16 : α + α ^ (-(t / s)) * ‖A‖ ^ 2 + α ^ (-(p / s)) * ‖B‖ ^ 2 <
      hQ.isHermitian.minEigenvalue := by
    rw [hQ_min, hAnorm, hBnorm, hα_half, hα_one]; norm_num [α]
  have hBB : Bᴴ * B = (1 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [show Bᴴ = B from isHermitian_real_smul_one (1 / 3)]; simp [B, smul_smul]; norm_num
  have hmat : Q - α ^ (-(t / s)) • (Aᴴ * A) - α ^ (-(p / s)) • (Bᴴ * B) =
      (8 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hα_one, hα_half, hBB]
    simp only [A, Matrix.conjTranspose_one, Matrix.mul_one, Q, smul_smul]
    rw [← sub_smul, ← sub_smul]; norm_num
  have hβ_eq : thm6Beta s t p α A B Q hQ.isHermitian = 8 / 3 := by
    rw [thm6Beta_def]
    exact (Matrix.IsHermitian.minEigenvalue_congr hmat _
      (isHermitian_real_smul_one (8 / 3))).trans (minEigenvalue_real_smul_one (8 / 3))
  have hβ_inv : (8 / 3 : ℝ) ^ (-(t / s)) = 3 / 8 := by
    rw [show -(t / s) = (-1 : ℝ) by norm_num [t, s], Real.rpow_neg_one]; norm_num
  have hβ_half_le : (8 / 3 : ℝ) ^ (-(p / s)) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by norm_num [p, s])).trans_eq (Real.rpow_zero _)
  have hβ_cond : t * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(t / s)) * ‖A‖ ^ 2 +
      p * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(p / s)) * ‖B‖ ^ 2 <
      s * (thm6Beta s t p α A B Q hQ.isHermitian) := by
    rw [hβ_eq, hβ_inv, hAnorm, hBnorm]
    have hnn : (0 : ℝ) ≤ 1 * (8 / 3 : ℝ) ^ (-(p / s)) * (1 / 3) ^ 2 := by positivity
    nlinarith [hβ_half_le]
  obtain ⟨_, _, _, hδ1, Ybar, hYbar_alpha, hYbar_beta, hYbar_sol, hYbar_uniq, _, _, _, _, _⟩ :=
    thm6_repaired (by norm_num : 1 ≤ s) (by norm_num : 1 ≤ t) (by norm_num : 1 ≤ p)
      (by norm_num : t ≤ s) (by norm_num : p ≤ s) hA hB hQ (by norm_num : 0 < α)
      (by rw [hQ_min]; norm_num [α]) hα_eq16 hβ_cond
  let β := thm6Beta s t p α A B Q hQ.isHermitian
  let δ := thm6Delta s t p β A B
  have hδ_lt : δ < 1 / 5 := by
    dsimp only [δ]; rw [thm6Delta_def]
    dsimp only [β]; rw [hβ_eq, hAnorm, hBnorm]
    have h1 : (8 / 3 : ℝ) ^ (-(t / s) - 1) = 9 / 64 := by
      rw [show -(t / s) - 1 = (-2 : ℝ) by norm_num [t, s], Real.rpow_neg (by norm_num),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h2 : (8 / 3 : ℝ) ^ (-(p / s) - 1) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by norm_num [p, s])).trans_eq (Real.rpow_zero _)
    rw [h1]; nlinarith
  have hY0_eq : thm6Iter s t p α A B Q 0 = (1 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    thm6Iter_zero s t p α A B Q
  have hY1_eq : thm6Iter s t p α A B Q 1 = (8 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [thm6Iter_succ, thm6Iter_zero,
      thm6Step_at_smul_one s t p (by norm_num : 0 < α) A B Q, hmat]
  have hY10_norm : ‖thm6Iter s t p α A B Q 1 - thm6Iter s t p α A B Q 0‖ = 23 / 9 := by
    rw [hY1_eq, hY0_eq, ← sub_smul, norm_real_smul_one]; norm_num
  have hYbar_ge_11 : (11 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤ Ybar := by
    have hstep := thm6Step_mono_on_posDef (by norm_num : 0 < s) (by norm_num : 0 ≤ t)
      (by norm_num : 0 ≤ p) (by norm_num : t ≤ s) (by norm_num : p ≤ s) A B Q
      ((Matrix.PosDef.one (n := Fin 1) (R := ℂ)).smul (by norm_num : (0 : ℝ) < 8 / 3))
      (by simpa only [hβ_eq] using hYbar_beta.1)
    have hfp : thm6Step s t p A B Q Ybar = Ybar := (thm6Step_eq_self_iff s t p A B Q Ybar).mpr
      ((isEqu2Solution_iff _ _ _ _ _ _ _).mp hYbar_sol).2
    rw [hfp, thm6Step_at_smul_one s t p (by norm_num : (0 : ℝ) < 8 / 3) A B Q,
      hβ_inv, hBB] at hstep
    refine le_trans ?_ hstep
    simp only [A, Matrix.conjTranspose_one, Matrix.mul_one, Q, smul_smul]
    rw [← sub_smul, ← sub_smul]
    exact smul_le_smul_of_nonneg_right (by linarith [hβ_half_le]) Matrix.PosSemidef.one.nonneg
  have hY0_dist : 11 - 1 / 9 ≤ ‖thm6Iter s t p α A B Q 0 - Ybar‖ := by
    rw [norm_sub_rev]
    exact le_norm_of_smul_one_le (by rw [hY0_eq, sub_smul]; exact sub_le_sub_right hYbar_ge_11 _)
  have hY1_dist : 11 - 8 / 3 ≤ ‖thm6Iter s t p α A B Q 1 - Ybar‖ := by
    rw [norm_sub_rev]
    exact le_norm_of_smul_one_le (by rw [hY1_eq, sub_smul]; exact sub_le_sub_right hYbar_ge_11 _)
  have h1d_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hfail0 : δ ^ (0 : ℕ) / (1 - δ) *
      ‖thm6Iter s t p α A B Q 1 - thm6Iter s t p α A B Q 0‖ <
      ‖thm6Iter s t p α A B Q 0 - Ybar‖ := by
    rw [pow_zero, hY10_norm]
    have hdiv : (1 : ℝ) / (1 - δ) < 5 / 4 := (div_lt_iff₀ h1d_pos).mpr (by linarith)
    linarith
  have hfail1 : δ ^ (1 : ℕ) / (1 - δ) *
      ‖thm6Iter s t p α A B Q 1 - thm6Iter s t p α A B Q 0‖ <
      ‖thm6Iter s t p α A B Q 1 - Ybar‖ := by
    rw [pow_one, hY10_norm]
    have hdiv : δ / (1 - δ) < 1 / 4 := (div_lt_iff₀ h1d_pos).mpr (by linarith)
    linarith
  exact ⟨A, B, Q, s, t, p, α, hQ, hA, hB, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by rw [hQ_min]; norm_num, hα_eq16, hβ_cond,
    Ybar, hYbar_alpha, hYbar_sol, hYbar_uniq, hfail0, hfail1⟩

end Counterexample

section MaximalSolutions

/-- Every Hermitian positive definite solution `Y` of the normalized nonlinear matrix equation
lies below the fixed point `Ybar` in `[α • 1, Q]` in the Loewner order. -/
theorem thm6_maximal_equ2 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) (hts : t ≤ s) (hps : p ≤ s)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ hQ.isHermitian.minEigenvalue)
    (hα_eq16 : α + α ^ (-(t / s)) * ‖A‖ ^ 2 + α ^ (-(p / s)) * ‖B‖ ^ 2 <
      hQ.isHermitian.minEigenvalue)
    (hβ_cond : t * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(t / s)) * ‖A‖ ^ 2 +
        p * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(p / s)) * ‖B‖ ^ 2 <
      s * (thm6Beta s t p α A B Q hQ.isHermitian))
    {Ybar : Matrix n n ℂ}
    (hYbar_mem : Ybar ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q)
    (hYbar_sol : IsEqu2Solution s t p A B Q Ybar) :
    ∀ Y : Matrix n n ℂ, IsEqu2Solution s t p A B Q Y → Y ≤ Ybar := by
  obtain ⟨_, _, _, _, ybar, _, _, _, huniq, hconv_amb, _, _, _⟩ :=
    thm6_fixedPoint_core hs ht hp hts hps hA hB hQ hα_pos hα_le hα_eq16 hβ_cond
  obtain rfl : Ybar = ybar := huniq Ybar hYbar_mem hYbar_sol
  have hQ_lim := hconv_amb Q (thm6_Q_mem_Icc_beta_Q A B hQ hα_pos)
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  intro Y hY
  have hY_pos : Y.PosDef := ((isEqu2Solution_iff _ _ _ _ _ _ _).mp hY).1
  have hY_fp : thm6Step s t p A B Q Y = Y :=
    (thm6Step_eq_self_iff s t p A B Q Y).mpr ((isEqu2Solution_iff _ _ _ _ _ _ _).mp hY).2
  have hY_le_Q : Y ≤ Q := by
    rw [← hY_fp, thm6Step_def]
    exact (sub_le_self _ (nonneg_conjTranspose_mul_posDef_rpow_mul B hY_pos (-(p / s)))).trans
      (sub_le_self _ (nonneg_conjTranspose_mul_posDef_rpow_mul A hY_pos (-(t / s))))
  have hY_le_iter : ∀ k : ℕ, Y ≤ (thm6Step s t p A B Q)^[k] Q := by
    intro k
    induction k with
    | zero => exact hY_le_Q
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hY_fp]
      exact thm6Step_mono_on_posDef hs0 (zero_le_one.trans ht) (zero_le_one.trans hp)
        hts hps A B Q hY_pos ih
  exact isClosed_Ici.mem_of_tendsto hQ_lim (Filter.Eventually.of_forall hY_le_iter)

/-- Order-maximality of the fixed point `Ybar` in `[α • 1, Q]` among Hermitian positive definite
solutions of the normalized nonlinear matrix equation. -/
theorem thm6_orderMaximal_equ2 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) (hts : t ≤ s) (hps : p ≤ s)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ hQ.isHermitian.minEigenvalue)
    (hα_eq16 : α + α ^ (-(t / s)) * ‖A‖ ^ 2 + α ^ (-(p / s)) * ‖B‖ ^ 2 <
      hQ.isHermitian.minEigenvalue)
    (hβ_cond : t * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(t / s)) * ‖A‖ ^ 2 +
        p * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(p / s)) * ‖B‖ ^ 2 <
      s * (thm6Beta s t p α A B Q hQ.isHermitian))
    {Ybar : Matrix n n ℂ}
    (hYbar_mem : Ybar ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q)
    (hYbar_sol : IsEqu2Solution s t p A B Q Ybar) :
    ∀ Y : Matrix n n ℂ, IsEqu2Solution s t p A B Q Y → Ybar ≤ Y → Y = Ybar :=
  fun Y hY hle ↦ le_antisymm (thm6_maximal_equ2 hs ht hp hts hps hA hB hQ hα_pos hα_le
    hα_eq16 hβ_cond hYbar_mem hYbar_sol Y hY) hle

/-- Every Hermitian positive definite solution `X` of the original nonlinear matrix equation
lies below `Ybar ^ (1 / s)` in the Loewner order. -/
theorem thm6_maximal_eq1 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) (hts : t ≤ s) (hps : p ≤ s)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ hQ.isHermitian.minEigenvalue)
    (hα_eq16 : α + α ^ (-(t / s)) * ‖A‖ ^ 2 + α ^ (-(p / s)) * ‖B‖ ^ 2 <
      hQ.isHermitian.minEigenvalue)
    (hβ_cond : t * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(t / s)) * ‖A‖ ^ 2 +
        p * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(p / s)) * ‖B‖ ^ 2 <
      s * (thm6Beta s t p α A B Q hQ.isHermitian))
    {Ybar : Matrix n n ℂ}
    (hYbar_mem : Ybar ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q)
    (hYbar_sol : IsEqu2Solution s t p A B Q Ybar) :
    ∀ X : Matrix n n ℂ, IsEq1Solution s t p A B Q X → X ≤ Ybar ^ (1 / s) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have h1s_mem : 1 / s ∈ Set.Icc (0 : ℝ) 1 := ⟨one_div_nonneg.mpr hs0.le,
    div_le_one_of_le₀ hs hs0.le⟩
  intro X hX
  obtain ⟨hXs_sol, hXs_inv⟩ := isEqu2Solution_rpow_of_isEq1Solution hs0 hX
  have hXs_le := thm6_maximal_equ2 hs ht hp hts hps hA hB hQ hα_pos hα_le hα_eq16 hβ_cond
    hYbar_mem hYbar_sol (X ^ s) hXs_sol
  have hXs_psd : (X ^ s).PosSemidef :=
    ((isEqu2Solution_iff _ _ _ _ _ _ _).mp hXs_sol).1.posSemidef
  simpa only [hXs_inv] using hXs_psd.rpow_le_rpow_of_mem_Icc_zero_one h1s_mem hXs_le

/-- Order-maximality of `Ybar ^ (1 / s)` among Hermitian positive definite solutions of the
original nonlinear matrix equation. -/
theorem thm6_orderMaximal_eq1 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) (hts : t ≤ s) (hps : p ≤ s)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ hQ.isHermitian.minEigenvalue)
    (hα_eq16 : α + α ^ (-(t / s)) * ‖A‖ ^ 2 + α ^ (-(p / s)) * ‖B‖ ^ 2 <
      hQ.isHermitian.minEigenvalue)
    (hβ_cond : t * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(t / s)) * ‖A‖ ^ 2 +
        p * (thm6Beta s t p α A B Q hQ.isHermitian) ^ (-(p / s)) * ‖B‖ ^ 2 <
      s * (thm6Beta s t p α A B Q hQ.isHermitian))
    {Ybar : Matrix n n ℂ}
    (hYbar_mem : Ybar ∈ Set.Icc (α • (1 : Matrix n n ℂ)) Q)
    (hYbar_sol : IsEqu2Solution s t p A B Q Ybar) :
    ∀ X : Matrix n n ℂ, IsEq1Solution s t p A B Q X → Ybar ^ (1 / s) ≤ X → X = Ybar ^ (1 / s) :=
  fun X hX hle ↦ le_antisymm (thm6_maximal_eq1 hs ht hp hts hps hA hB hQ hα_pos hα_le
    hα_eq16 hβ_cond hYbar_mem hYbar_sol X hX) hle

end MaximalSolutions

section NumericalIllustration

private lemma sq_l2_opNorm_le_sum_sq_norm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (M : Matrix n n ℂ) : ‖M‖ ^ 2 ≤ ∑ i : n, ∑ j : n, ‖M j i‖ ^ 2 := by
  have hM : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hnorm : ‖M‖ ^ 2 = hM.isHermitian.maxEigenvalue := by
    rw [← hM.l2_opNorm_eq_maxEigenvalue, Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  have hle : hM.isHermitian.maxEigenvalue ≤
      ∑ k : Fin (Fintype.card n), hM.isHermitian.eigenvalues₀ k := by
    rw [hM.isHermitian.maxEigenvalue_def]
    exact Finset.single_le_sum (fun k _ ↦ hM.eigenvalues₀_nonneg k) (Finset.mem_univ _)
  rw [hM.isHermitian.sum_eigenvalues₀_eq_re_trace] at hle
  have htr : RCLike.re (Mᴴ * M).trace = ∑ i : n, ∑ j : n, ‖M j i‖ ^ 2 := by
    dsimp only [Matrix.trace, Matrix.diag]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply, mul_comm, RCLike.star_def, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact hnorm.symm ▸ hle.trans_eq htr

/-- Positive definite matrix `Q = 2 I` in the three-dimensional numerical illustration. -/
def ex1Q : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

/-- Definitional expansion of `ex1Q`. -/
theorem ex1Q_def : ex1Q = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by rfl

/-- First coefficient matrix `A` in the three-dimensional numerical illustration. -/
def ex1A : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 2 / 100 else if j.1 = 1 then -(10 / 100) else -(2 / 100))
    else if i.1 = 1 then (if j.1 = 0 then 8 / 100 else if j.1 = 1 then -(10 / 100) else 2 / 100)
    else (if j.1 = 0 then -(6 / 100) else if j.1 = 1 then -(12 / 100) else 14 / 100)

/-- Definitional expansion of `ex1A`. -/
theorem ex1A_def :
    ex1A = Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 0 then 2 / 100 else if j.1 = 1 then -(10 / 100) else -(2 / 100))
      else if i.1 = 1 then (if j.1 = 0 then 8 / 100 else if j.1 = 1 then -(10 / 100) else 2 / 100)
      else (if j.1 = 0 then -(6 / 100) else if j.1 = 1 then -(12 / 100) else 14 / 100) := by rfl

/-- Entrywise evaluation of `ex1A`. -/
@[simp]
theorem ex1A_apply (i j : Fin 3) :
    ex1A i j =
      if i.1 = 0 then (if j.1 = 0 then 2 / 100 else if j.1 = 1 then -(10 / 100) else -(2 / 100))
      else if i.1 = 1 then (if j.1 = 0 then 8 / 100 else if j.1 = 1 then -(10 / 100) else 2 / 100)
      else (if j.1 = 0 then -(6 / 100) else if j.1 = 1 then -(12 / 100) else 14 / 100) := by rfl

/-- Second coefficient matrix `B` in the three-dimensional numerical illustration. -/
def ex1B : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then -(4 / 100) else if j.1 = 1 then 1 / 100 else -(2 / 100))
    else if i.1 = 1 then (if j.1 = 0 then 5 / 100 else if j.1 = 1 then 7 / 100 else -(13 / 1000))
    else (if j.1 = 0 then 11 / 1000 else if j.1 = 1 then 9 / 100 else 6 / 100)

/-- Definitional expansion of `ex1B`. -/
theorem ex1B_def :
    ex1B = Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 0 then -(4 / 100) else if j.1 = 1 then 1 / 100 else -(2 / 100))
      else if i.1 = 1 then
        (if j.1 = 0 then 5 / 100 else if j.1 = 1 then 7 / 100 else -(13 / 1000))
      else (if j.1 = 0 then 11 / 1000 else if j.1 = 1 then 9 / 100 else 6 / 100) := by rfl

/-- Entrywise evaluation of `ex1B`. -/
@[simp]
theorem ex1B_apply (i j : Fin 3) :
    ex1B i j =
      if i.1 = 0 then (if j.1 = 0 then -(4 / 100) else if j.1 = 1 then 1 / 100 else -(2 / 100))
      else if i.1 = 1 then
        (if j.1 = 0 then 5 / 100 else if j.1 = 1 then 7 / 100 else -(13 / 1000))
      else (if j.1 = 0 then 11 / 1000 else if j.1 = 1 then 9 / 100 else 6 / 100) := by rfl

/-- Scalar lower parameter `α = 1` in the three-dimensional numerical illustration. -/
def ex1Alpha : ℝ := 1

/-- Definitional expansion of `ex1Alpha`. -/
theorem ex1Alpha_def : ex1Alpha = 1 := by rfl

/-- Invertibility of `ex1A`. -/
theorem ex1_isUnit_A : IsUnit ex1A := by
  have hdet : ex1A.det ≠ 0 := by rw [Matrix.det_fin_three]; simp only [ex1A_apply]; norm_num
  exact (Matrix.isUnit_iff_isUnit_det ex1A).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- Invertibility of `ex1B`. -/
theorem ex1_isUnit_B : IsUnit ex1B := by
  have hdet : ex1B.det ≠ 0 := by rw [Matrix.det_fin_three]; simp only [ex1B_apply]; norm_num
  exact (Matrix.isUnit_iff_isUnit_det ex1B).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- Positive definiteness of `ex1Q`. -/
theorem ex1_posDef_Q : ex1Q.PosDef := by
  rw [ex1Q_def]; exact (Matrix.PosDef.one (n := Fin 3) (R := ℂ)).smul (by norm_num)

/-- Verification of the Frobenius norm bounds, minimum eigenvalue, and contraction hypotheses for
the three-dimensional numerical illustration. -/
theorem ex1_satisfies_thm6_hypotheses :
    ‖ex1A‖ ^ 2 ≤ 652 / 10000 ∧
    ‖ex1B‖ ^ 2 ≤ 2149 / 100000 ∧
    ex1Alpha ≤ ex1_posDef_Q.isHermitian.minEigenvalue ∧
    ex1Alpha + ex1Alpha ^ (-((2 : ℝ) / 3)) * ‖ex1A‖ ^ 2 +
        ex1Alpha ^ (-((1 : ℝ) / 3)) * ‖ex1B‖ ^ 2 <
      ex1_posDef_Q.isHermitian.minEigenvalue ∧
    1 < thm6Beta 3 2 1 ex1Alpha ex1A ex1B ex1Q ex1_posDef_Q.isHermitian ∧
    2 * (thm6Beta 3 2 1 ex1Alpha ex1A ex1B ex1Q ex1_posDef_Q.isHermitian) ^ (-((2 : ℝ) / 3)) *
        ‖ex1A‖ ^ 2 +
      1 * (thm6Beta 3 2 1 ex1Alpha ex1A ex1B ex1Q ex1_posDef_Q.isHermitian) ^ (-((1 : ℝ) / 3)) *
        ‖ex1B‖ ^ 2 <
      3 * thm6Beta 3 2 1 ex1Alpha ex1A ex1B ex1Q ex1_posDef_Q.isHermitian := by
  have hA_sq : ‖ex1A‖ ^ 2 ≤ 652 / 10000 := (sq_l2_opNorm_le_sum_sq_norm ex1A).trans_eq
    (by simp only [Fin.sum_univ_three, ex1A_apply]; norm_num)
  have hB_sq : ‖ex1B‖ ^ 2 ≤ 2149 / 100000 := (sq_l2_opNorm_le_sum_sq_norm ex1B).trans_eq
    (by simp only [Fin.sum_univ_three, ex1B_apply]; norm_num)
  have hQ_min : ex1_posDef_Q.isHermitian.minEigenvalue = 2 :=
    Matrix.IsHermitian.minEigenvalue_congr ex1Q_def ex1_posDef_Q.isHermitian
      (isHermitian_real_smul_one 2) ▸ minEigenvalue_real_smul_one 2
  have hα_le : ex1Alpha ≤ ex1_posDef_Q.isHermitian.minEigenvalue := by
    rw [ex1Alpha_def, hQ_min]; norm_num
  have hα_eq16 : ex1Alpha + ex1Alpha ^ (-((2 : ℝ) / 3)) * ‖ex1A‖ ^ 2 +
      ex1Alpha ^ (-((1 : ℝ) / 3)) * ‖ex1B‖ ^ 2 < ex1_posDef_Q.isHermitian.minEigenvalue := by
    rw [ex1Alpha_def, hQ_min, Real.one_rpow, Real.one_rpow]; linarith
  have hβ_gt_one : 1 < thm6Beta 3 2 1 ex1Alpha ex1A ex1B ex1Q ex1_posDef_Q.isHermitian := by
    simpa only [ex1Alpha_def] using thm6_alpha_lt_beta (s := 3) (t := 2) (p := 1) ex1_posDef_Q
      (by rw [ex1Alpha_def]; norm_num) hα_eq16
  have hβ_pow (r : ℝ) (hr : r ≤ 0) :
      (thm6Beta 3 2 1 ex1Alpha ex1A ex1B ex1Q ex1_posDef_Q.isHermitian) ^ r ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hβ_gt_one.le hr).trans_eq (Real.rpow_zero _)
  have hβ_cond :
      2 * (thm6Beta 3 2 1 ex1Alpha ex1A ex1B ex1Q ex1_posDef_Q.isHermitian) ^ (-((2 : ℝ) / 3)) *
          ‖ex1A‖ ^ 2 +
        1 * (thm6Beta 3 2 1 ex1Alpha ex1A ex1B ex1Q ex1_posDef_Q.isHermitian) ^ (-((1 : ℝ) / 3)) *
          ‖ex1B‖ ^ 2 <
      3 * thm6Beta 3 2 1 ex1Alpha ex1A ex1B ex1Q ex1_posDef_Q.isHermitian := by
    have h1 := (mul_le_mul (hβ_pow (-((2 : ℝ) / 3)) (by norm_num)) hA_sq (sq_nonneg _)
      zero_le_one).trans_eq (one_mul _)
    have h2 := (mul_le_mul (hβ_pow (-((1 : ℝ) / 3)) (by norm_num)) hB_sq (sq_nonneg _)
      zero_le_one).trans_eq (one_mul _)
    linarith
  exact ⟨hA_sq, hB_sq, hα_le, hα_eq16, hβ_gt_one, hβ_cond⟩

/-- Existence, uniqueness, convergence, and sharp geometric error estimate for the
three-dimensional numerical illustration. -/
theorem ex1_existsUnique_solution :
    let β := thm6Beta 3 2 1 ex1Alpha ex1A ex1B ex1Q ex1_posDef_Q.isHermitian
    let δ := thm6Delta 3 2 1 β ex1A ex1B
    ex1Alpha ≤ β ∧ 0 < β ∧ 0 < δ ∧ δ < 1 ∧
      ∃ Ybar : Matrix (Fin 3) (Fin 3) ℂ,
        Ybar ∈ Set.Icc (ex1Alpha • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ex1Q ∧
        Ybar ∈ Set.Icc (β • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ex1Q ∧
        IsEqu2Solution 3 2 1 ex1A ex1B ex1Q Ybar ∧
        (∀ Y' : Matrix (Fin 3) (Fin 3) ℂ,
          Y' ∈ Set.Icc (ex1Alpha • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ex1Q →
            IsEqu2Solution 3 2 1 ex1A ex1B ex1Q Y' → Y' = Ybar) ∧
        Ybar ^ ((1 : ℝ) / 3) ∈
          Set.Icc (ex1Alpha ^ ((1 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
            (ex1Q ^ ((1 : ℝ) / 3)) ∧
        IsEq1Solution 3 2 1 ex1A ex1B ex1Q (Ybar ^ ((1 : ℝ) / 3)) ∧
        Filter.Tendsto (thm6Iter 3 2 1 ex1Alpha ex1A ex1B ex1Q) Filter.atTop (nhds Ybar) ∧
        Filter.Tendsto
          (fun k ↦ (thm6Iter 3 2 1 ex1Alpha ex1A ex1B ex1Q k) ^ ((1 : ℝ) / 3))
          Filter.atTop (nhds (Ybar ^ ((1 : ℝ) / 3))) ∧
        (∀ k ≥ 1, ‖thm6Iter 3 2 1 ex1Alpha ex1A ex1B ex1Q k - Ybar‖ ≤
          δ ^ (k - 1) / (1 - δ) *
            ‖thm6Iter 3 2 1 ex1Alpha ex1A ex1B ex1Q 2 -
              thm6Iter 3 2 1 ex1Alpha ex1A ex1B ex1Q 1‖) := by
  obtain ⟨_, _, hα_le, hα_eq16, _, hβ_cond⟩ := ex1_satisfies_thm6_hypotheses
  exact thm6_repaired (s := 3) (t := 2) (p := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ex1_isUnit_A ex1_isUnit_B ex1_posDef_Q
    (by rw [ex1Alpha_def]; norm_num) hα_le hα_eq16 hβ_cond

end NumericalIllustration

end Papers.arxiv_1907_08408
