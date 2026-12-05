module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingkai Ouyang, David R. White, Earl T.
   Campbell, "Compilation by stochastic Hamiltonian sparsification", arXiv:1910.06255,
   https://arxiv.org/abs/1910.06255, DOI: https://doi.org/10.22331/q-2020-02-27-235. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_1910_06255.DuhamelBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main SparSto and R1oTrott diamond-norm error bounds

Proves the complete error bound (Theorem 2 / Theorem 5,
`main.tex:565-607`), the main theorem (Theorem 1, `main.tex:275-304`),
Corollary 2 (`\label{coro:epsilon-p=1}`, `main.tex:364-377`), and the fractional-last-step
generalization for arbitrary expected gate budget `G > 0` (`main.tex:384`), together with a
non-degenerate 3-term qubit Pauli non-vacuity witness.

## Main definitions

* `Papers.arxiv_1910_06255.uVec`, `Papers.arxiv_1910_06255.vVec`,
  `Papers.arxiv_1910_06255.wVec`, `Papers.arxiv_1910_06255.qVec`:
  error vectors `u, v, w, q` (`main.tex:288-303, 587-606`).
* `Papers.arxiv_1910_06255.eps1`, `Papers.arxiv_1910_06255.eps2`,
  `Papers.arxiv_1910_06255.eps31`, `Papers.arxiv_1910_06255.eps32`,
  `Papers.arxiv_1910_06255.epsComplete`, `Papers.arxiv_1910_06255.KMain`:
  complete and main error expressions (`main.tex:279-285, 569-584`).

## Main results

* `Papers.arxiv_1910_06255.diamondNorm_sparStoExpectedStep_sub_detR1oTrottStep_le`:
  single-step sparsification bound `‖E[Ê_s] - E_s^{det}‖_◇ ≤ 2 s² S(u)`.
* `Papers.arxiv_1910_06255.sparSto_singleStep_error_bound`: sharp single-step diamond-norm
  bound for `E[Ê_s] - exp(s L)`.
* `Papers.arxiv_1910_06255.sparSto_complete_error_bound`: Theorem 2 (`\label{thm:main-complete}`,
  `main.tex:565-607`).
* `Papers.arxiv_1910_06255.sparSto_complete_error_bound_general_G`: fractional-last-step
  generalization for arbitrary `G > 0` (`main.tex:384`).
* `Papers.arxiv_1910_06255.sparSto_error_bound` and
  `Papers.arxiv_1910_06255.sparSto_error_bound_isBigO`: Theorem 1 (`\label{thm:main}`,
  `main.tex:275-304`).
* `Papers.arxiv_1910_06255.r1oTrott_error_bound` and
  `Papers.arxiv_1910_06255.r1oTrott_error_bound_isBigO`: Corollary 2
  (`\label{coro:epsilon-p=1}`, `main.tex:364-377`).
* `Papers.arxiv_1910_06255.sparSto_nonvacuity_witness`: non-degenerate qubit Pauli witness
  verifying joint satisfiability of all hypotheses and strict non-commutativity.
-/

public section

namespace Papers.arxiv_1910_06255

open Matrix

section ErrorQuantities

variable {L : ℕ}

/-- Vector `u` with entries `u_j = (1 / p_j - 1) h_j²` (`main.tex:288-292, 587-591`). -/
noncomputable def uVec (h p : Fin L → ℝ) (j : Fin L) : ℝ :=
  ((p j)⁻¹ - 1) * h j ^ 2

/-- Vector `v` with entries `v_j = (1 / p_j² - 1) h_j³` (`main.tex:293-297, 593-597`). -/
noncomputable def vVec (h p : Fin L → ℝ) (j : Fin L) : ℝ :=
  ((p j ^ 2)⁻¹ - 1) * h j ^ 3

/-- Vector `w` with entries `w_j = (3 / p_j - 1) h_j²` (`main.tex:298-302, 599-603`). -/
noncomputable def wVec (h p : Fin L → ℝ) (j : Fin L) : ℝ :=
  (3 / p j - 1) * h j ^ 2

/-- Vector `q` with entries `q_j = h_j / p_j` (`main.tex:605`). -/
noncomputable def qVec (h p : Fin L → ℝ) (j : Fin L) : ℝ :=
  h j / p j

/-- Leading second-order error term `ε₁ = (2 t² μ / G) S(u)` (`main.tex:569`). -/
noncomputable def eps1 (h p : Fin L → ℝ) (t G : ℝ) : ℝ :=
  (2 * t ^ 2 * distinctSum1 p / G) * distinctSum1 (uVec h p)

/-- Third-order error term
`ε₂ = (4 t³ μ² / (3 G²)) (S(v) + S(w, h)) + (16 t³ μ² / (9 G²)) S(h, h, h)` (`main.tex:570-573`). -/
noncomputable def eps2 (h p : Fin L → ℝ) (t G : ℝ) : ℝ :=
  (4 * t ^ 3 * distinctSum1 p ^ 2 / (3 * G ^ 2)) *
      (distinctSum1 (vVec h p) + distinctSum2 (wVec h p) h) +
    (16 * t ^ 3 * distinctSum1 p ^ 2 / (9 * G ^ 2)) * distinctSum3 h h h

/-- First fourth-order tail term `ε_{3,1} = 2 t⁴ μ³ λ⁴ / (3 G³)` (`main.tex:576-577`). -/
noncomputable def eps31 (h p : Fin L → ℝ) (t G : ℝ) : ℝ :=
  2 * t ^ 4 * distinctSum1 p ^ 3 * vecL1Norm h ^ 4 / (3 * G ^ 3)

/-- Second fourth-order tail term
`ε_{3,2} = (2 t⁴ μ³ / (3 G³)) (∏ p_j) S(q)⁴` (`main.tex:579-581`). -/
noncomputable def eps32 (h p : Fin L → ℝ) (t G : ℝ) : ℝ :=
  (2 * t ^ 4 * distinctSum1 p ^ 3 / (3 * G ^ 3)) * (∏ j : Fin L, p j) *
    distinctSum1 (qVec h p) ^ 4

/-- Complete error bound `ε = ε₁ + ε₂ + ε_{3,1} + ε_{3,2}` (`main.tex:567`). -/
noncomputable def epsComplete (h p : Fin L → ℝ) (t G : ℝ) : ℝ :=
  eps1 h p t G + eps2 h p t G + eps31 h p t G + eps32 h p t G

/-- Main-theorem coefficient `K = ‖v‖₁ + λ ‖w‖₁ + 4 λ³ / 3` (`main.tex:283`). -/
noncomputable def KMain (h p : Fin L → ℝ) : ℝ :=
  vecL1Norm (vVec h p) + vecL1Norm h * vecL1Norm (wVec h p) + 4 * vecL1Norm h ^ 3 / 3

/-- Each entry of `uVec h p` is nonnegative when `0 < p_j ≤ 1`. -/
theorem uVec_nonneg {h p : Fin L → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1)
    (j : Fin L) : 0 ≤ uVec h p j := by
  unfold uVec
  have hinv : 1 ≤ (p j)⁻¹ := (one_le_inv₀ (hp_pos j)).mpr (hp_le j)
  exact mul_nonneg (sub_nonneg.mpr hinv) (sq_nonneg _)

/-- Each entry of `vVec h p` is nonnegative when `0 ≤ h_j` and `0 < p_j ≤ 1`. -/
theorem vVec_nonneg {h p : Fin L → ℝ} (hh : ∀ j, 0 ≤ h j) (hp_pos : ∀ j, 0 < p j)
    (hp_le : ∀ j, p j ≤ 1) (j : Fin L) : 0 ≤ vVec h p j := by
  unfold vVec
  have hsq_pos : 0 < p j ^ 2 := sq_pos_of_pos (hp_pos j)
  have hsq_le : p j ^ 2 ≤ 1 := by nlinarith [hp_pos j, hp_le j]
  have hinv : 1 ≤ (p j ^ 2)⁻¹ := (one_le_inv₀ hsq_pos).mpr hsq_le
  exact mul_nonneg (sub_nonneg.mpr hinv) (pow_nonneg (hh j) 3)

/-- Each entry of `wVec h p` satisfies `2 h_j² ≤ w_j` when `0 < p_j ≤ 1`. -/
theorem two_mul_sq_le_wVec {h p : Fin L → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1)
    (j : Fin L) : 2 * h j ^ 2 ≤ wVec h p j := by
  unfold wVec
  have hinv : 1 ≤ (p j)⁻¹ := (one_le_inv₀ (hp_pos j)).mpr (hp_le j)
  have h3 : 2 ≤ 3 / p j - 1 := by rw [div_eq_mul_inv]; linarith
  exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

/-- Each entry of `wVec h p` is nonnegative when `0 < p_j ≤ 1`. -/
theorem wVec_nonneg {h p : Fin L → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1)
    (j : Fin L) : 0 ≤ wVec h p j :=
  le_trans (by positivity) (two_mul_sq_le_wVec hp_pos hp_le j)

/-- `eps32` is nonnegative whenever `0 ≤ h_j`, `0 < p_j`, and `0 < G`. -/
theorem eps32_nonneg {h p : Fin L → ℝ} {t G : ℝ} (hh : ∀ j, 0 ≤ h j) (hp_pos : ∀ j, 0 < p j)
    (hG : 0 < G) : 0 ≤ eps32 h p t G := by
  unfold eps32
  have hμ : 0 ≤ distinctSum1 p := distinctSum1_nonneg fun j ↦ le_of_lt (hp_pos j)
  have hprod : 0 ≤ ∏ j : Fin L, p j := Finset.prod_nonneg fun j _ ↦ le_of_lt (hp_pos j)
  have hq : 0 ≤ distinctSum1 (qVec h p) :=
    distinctSum1_nonneg fun j ↦ div_nonneg (hh j) (le_of_lt (hp_pos j))
  positivity

end ErrorQuantities

section MainTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- **Single-step sparsification bound**:
`‖E[Ê_s] - E_s^{det}‖_◇ ≤ 2 s² S(u)`. -/
theorem diamondNorm_sparStoExpectedStep_sub_detR1oTrottStep_le
    {P : Fin L → Matrix ι ι ℂ} {h p : Fin L → ℝ} {s : ℝ}
    (hP_herm : ∀ j, (P j).IsHermitian)
    (hP_norm : ∀ j, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P j)‖ ≤ 1)
    (hh : ∀ j, 0 ≤ h j) (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1) (hs : 0 ≤ s) :
    diamondNorm (sparStoExpectedStep P h p s - detR1oTrottStep P h s) ≤
      2 * s ^ 2 * distinctSum1 (uVec h p) := by
  have hfac : ∀ j : Fin L,
      diamondNorm (expectedFactor P h p s j - superOpExp (s • termLiouvillian P h j)) ≤
        2 * s ^ 2 * uVec h p j := fun j ↦ by
    have h1 := diamondNorm_expectedFactor_sub_exp_le_aux (termHamiltonian_isHermitian hP_herm j)
      (hh j) (opNorm_termHamiltonian_le hP_norm hh j) (hp_pos j) (hp_le j) hs
    rw [expectedFactor_eq, termLiouvillian_eq_liouvillian]
    simpa only [uVec, mul_assoc] using h1
  have hM_le : ∀ j ∈ List.finRange L, diamondNorm (expectedFactor P h p s j) ≤ 1 := fun j _ ↦
    diamondNorm_expectedFactor_le_one hP_herm (fun k ↦ le_of_lt (hp_pos k)) hp_le s j
  have hU_le : ∀ j ∈ List.finRange L,
      diamondNorm (superOpExp (s • termLiouvillian P h j)) ≤ 1 := fun j _ ↦ by
    rw [termLiouvillian_eq_liouvillian]
    exact diamondNorm_superOpExp_smul_liouvillian_le_one (termHamiltonian_isHermitian hP_herm j) s
  have hfwd :
      diamondNorm (((List.finRange L).map (expectedFactor P h p s)).prod -
          detForward P h s) ≤ 2 * s ^ 2 * distinctSum1 (uVec h p) := by
    rw [detForward_eq]
    refine (diamondNorm_listProd_sub_le (List.finRange L) _ _ hM_le hU_le).trans ?_
    rw [← Fin.sum_univ_def, distinctSum1_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hfac j
  have hbwd :
      diamondNorm (((List.finRange L).reverse.map (expectedFactor P h p s)).prod -
          detBackward P h s) ≤ 2 * s ^ 2 * distinctSum1 (uVec h p) := by
    rw [detBackward_eq]
    have hM_rev : ∀ j ∈ (List.finRange L).reverse, diamondNorm (expectedFactor P h p s j) ≤ 1 :=
      fun j hj ↦ hM_le j (List.mem_reverse.mp hj)
    have hU_rev : ∀ j ∈ (List.finRange L).reverse,
        diamondNorm (superOpExp (s • termLiouvillian P h j)) ≤ 1 :=
      fun j hj ↦ hU_le j (List.mem_reverse.mp hj)
    refine (diamondNorm_listProd_sub_le (List.finRange L).reverse _ _ hM_rev hU_rev).trans ?_
    rw [List.map_reverse, List.sum_reverse, ← Fin.sum_univ_def, distinctSum1_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hfac j
  rw [sparStoExpectedStep_eq, detR1oTrottStep_eq]
  have hsplit :
      ((1 / 2 : ℝ)) • (((List.finRange L).map (expectedFactor P h p s)).prod +
          ((List.finRange L).reverse.map (expectedFactor P h p s)).prod) -
        ((1 / 2 : ℝ)) • (detForward P h s + detBackward P h s) =
      ((1 / 2 : ℝ)) • ((((List.finRange L).map (expectedFactor P h p s)).prod - detForward P h s) +
        (((List.finRange L).reverse.map (expectedFactor P h p s)).prod - detBackward P h s)) := by
    rw [← smul_sub]
    congr 1
    abel
  rw [hsplit, diamondNorm_real_smul, abs_of_nonneg (by positivity)]
  have htri := diamondNorm_add_le
    (((List.finRange L).map (expectedFactor P h p s)).prod - detForward P h s)
    (((List.finRange L).reverse.map (expectedFactor P h p s)).prod - detBackward P h s)
  linarith

/-- **Sharp single-step SparSto diamond-norm error bound**:
for Hermitian `P_j` with `‖P_j‖_∞ ≤ 1`, `0 ≤ h_j`, `0 < p_j ≤ 1`, and `0 ≤ s`,
`‖E[Ê_s] - exp(s L)‖_◇ ≤ 2 s² S(u) + (4/3) s³ (S(v) + S(w, h)) + (16/9) s³ S(h, h, h)
  + (2/3) s⁴ λ⁴`. -/
theorem sparSto_singleStep_error_bound
    {P : Fin L → Matrix ι ι ℂ} {h p : Fin L → ℝ} {s : ℝ}
    (hP_herm : ∀ j, (P j).IsHermitian)
    (hP_norm : ∀ j, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P j)‖ ≤ 1)
    (hh : ∀ j, 0 ≤ h j) (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1) (hs : 0 ≤ s) :
    diamondNorm (sparStoExpectedStep P h p s - superOpExp (s • totalLiouvillian P h)) ≤
      2 * s ^ 2 * distinctSum1 (uVec h p) +
        (4 / 3) * s ^ 3 * (distinctSum1 (vVec h p) + distinctSum2 (wVec h p) h) +
        (16 / 9) * s ^ 3 * distinctSum3 h h h +
        (2 / 3) * s ^ 4 * vecL1Norm h ^ 4 := by
  have hsplit :
      sparStoExpectedStep P h p s - superOpExp (s • totalLiouvillian P h) =
        (sparStoExpectedStep P h p s - detR1oTrottStep P h s) +
          (detR1oTrottStep P h s - superOpExp (s • totalLiouvillian P h)) := by abel
  rw [hsplit]
  refine (diamondNorm_add_le _ _).trans ?_
  have hA := diamondNorm_sparStoExpectedStep_sub_detR1oTrottStep_le
    hP_herm hP_norm hh hp_pos hp_le hs
  have hB := diamondNorm_detR1oTrottStep_sub_exp_le hP_herm hP_norm hh hs
  have hv : 0 ≤ distinctSum1 (vVec h p) := distinctSum1_nonneg (vVec_nonneg hh hp_pos hp_le)
  have hw : 2 * distinctSum2 (fun j ↦ h j ^ 2) h ≤ distinctSum2 (wVec h p) h := by
    rw [distinctSum2_eq_sum, distinctSum2_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h2 := two_mul_sq_le_wVec (h := h) hp_pos hp_le j
    have hk := hh k
    nlinarith
  have h3_nonneg : 0 ≤ distinctSum3 h h h := distinctSum3_nonneg hh hh hh
  have h2_le_lam : distinctSum2 h h ^ 2 ≤ vecL1Norm h ^ 4 := by
    have h1 : 0 ≤ distinctSum2 h h := distinctSum2_nonneg hh hh
    have h2 : distinctSum2 h h ≤ vecL1Norm h * vecL1Norm h := distinctSum2_le_vecL1Norm h h
    nlinarith [vecL1Norm_nonneg h]
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs 3
  have hs4 : 0 ≤ s ^ 4 := pow_nonneg hs 4
  have h2_nonneg : 0 ≤ distinctSum2 (fun j ↦ h j ^ 2) h :=
    distinctSum2_nonneg (fun j ↦ sq_nonneg _) hh
  nlinarith

/-- **Theorem 2 / Complete Simulation Error Bound (`\label{thm:main-complete}`,
`main.tex:565-607`)**:
Using SparSto with probabilities `p_1, ..., p_L ∈ (0, 1]`, Hamiltonian coefficients `h_j ≥ 0`,
Hermitian operators `P_j` with `‖P_j‖_∞ ≤ 1`, evolution time `t ≥ 0`, and expected gate count
`G = r * μ` (`r ≥ 1` integer, `μ = ∑ p_j`), the diamond-norm simulation error satisfies
`‖E[Ê_{t/r}]^r - exp(t L)‖_◇ ≤ ε₁ + ε₂ + ε_{3,1} + ε_{3,2}`. -/
theorem sparSto_complete_error_bound
    {P : Fin L → Matrix ι ι ℂ} {h p : Fin L → ℝ} {t G : ℝ} {r : ℕ}
    (hL : 0 < L)
    (hP_herm : ∀ j, (P j).IsHermitian)
    (hP_norm : ∀ j, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P j)‖ ≤ 1)
    (hh : ∀ j, 0 ≤ h j) (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1)
    (ht : 0 ≤ t) (hr : 0 < r) (hG : G = (r : ℝ) * distinctSum1 p) :
    diamondNorm (sparStoExpectedStep P h p (t / r) ^ r - superOpExp (t • totalLiouvillian P h)) ≤
      epsComplete h p t G := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hμ_pos : 0 < distinctSum1 p := by
    rw [distinctSum1_eq_sum]
    exact Finset.sum_pos (fun j _ ↦ hp_pos j) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hG_pos : 0 < G := by rw [hG]; exact mul_pos hr_pos hμ_pos
  have hs_nonneg : 0 ≤ t / r := div_nonneg ht (le_of_lt hr_pos)
  have hexp_pow : superOpExp (t • totalLiouvillian P h) =
      superOpExp ((t / (r : ℝ)) • totalLiouvillian P h) ^ r := by
    rw [← superOpExp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_div_cancel₀ t (ne_of_gt hr_pos)]
  rw [hexp_pow]
  have h1 : diamondNorm (sparStoExpectedStep P h p (t / r)) ≤ 1 :=
    diamondNorm_sparStoExpectedStep_le_one hP_herm (fun j ↦ le_of_lt (hp_pos j)) hp_le (t / r)
  have h2 : diamondNorm (superOpExp ((t / (r : ℝ)) • totalLiouvillian P h)) ≤ 1 := by
    rw [totalLiouvillian_eq_liouvillian_totalHamiltonian]
    exact diamondNorm_superOpExp_smul_liouvillian_le_one (totalHamiltonian_isHermitian hP_herm) _
  refine (diamondNorm_pow_sub_pow_le h1 h2 r).trans ?_
  have hstep := sparSto_singleStep_error_bound hP_herm hP_norm hh hp_pos hp_le hs_nonneg
  have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hr_pos)
  refine hmul.trans ?_
  have h32 : 0 ≤ eps32 h p t G := eps32_nonneg hh hp_pos hG_pos
  have hμ_ne : distinctSum1 p ≠ 0 := ne_of_gt hμ_pos
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  unfold epsComplete eps1 eps2 eps31
  rw [hG] at h32 ⊢
  have halg :
      (r : ℝ) *
        (2 * (t / r) ^ 2 * distinctSum1 (uVec h p) +
          4 / 3 * (t / r) ^ 3 * (distinctSum1 (vVec h p) + distinctSum2 (wVec h p) h) +
          16 / 9 * (t / r) ^ 3 * distinctSum3 h h h +
          2 / 3 * (t / r) ^ 4 * vecL1Norm h ^ 4) =
      2 * t ^ 2 * distinctSum1 p / ((r : ℝ) * distinctSum1 p) * distinctSum1 (uVec h p) +
        (4 * t ^ 3 * distinctSum1 p ^ 2 / (3 * ((r : ℝ) * distinctSum1 p) ^ 2) *
            (distinctSum1 (vVec h p) + distinctSum2 (wVec h p) h) +
          16 * t ^ 3 * distinctSum1 p ^ 2 / (9 * ((r : ℝ) * distinctSum1 p) ^ 2) *
            distinctSum3 h h h) +
        2 * t ^ 4 * distinctSum1 p ^ 3 * vecL1Norm h ^ 4 /
          (3 * ((r : ℝ) * distinctSum1 p) ^ 3) := by
    field_simp [hr_ne, hμ_ne]
    ring
  rw [halg]
  linarith

/-- **Fractional-last-step generalization for arbitrary expected gate count `G > 0`
(`main.tex:384`)**:
With `r₀ = ⌊G / μ⌋₊` full steps of duration `s₀ = t μ / G` and a final step of duration
`s₁ = t - r₀ s₀ ∈ [0, s₀)`, the diamond-norm error is at most `epsComplete h p t G`. -/
theorem sparSto_complete_error_bound_general_G
    {P : Fin L → Matrix ι ι ℂ} {h p : Fin L → ℝ} {t G : ℝ}
    (hL : 0 < L)
    (hP_herm : ∀ j, (P j).IsHermitian)
    (hP_norm : ∀ j, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P j)‖ ≤ 1)
    (hh : ∀ j, 0 ≤ h j) (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1)
    (ht : 0 ≤ t) (hG_pos : 0 < G) :
    let μ := distinctSum1 p
    let r₀ := Nat.floor (G / μ)
    let s₀ := t * μ / G
    let s₁ := t - (r₀ : ℝ) * s₀
    diamondNorm (sparStoExpectedStep P h p s₀ ^ r₀ * sparStoExpectedStep P h p s₁ -
        superOpExp (t • totalLiouvillian P h)) ≤
      epsComplete h p t G := by
  intro μ r₀ s₀ s₁
  have hμ_pos : 0 < μ := by
    change 0 < distinctSum1 p
    rw [distinctSum1_eq_sum]
    exact Finset.sum_pos (fun j _ ↦ hp_pos j) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hratio_nonneg : 0 ≤ G / μ := div_nonneg (le_of_lt hG_pos) (le_of_lt hμ_pos)
  have hr₀_le : (r₀ : ℝ) ≤ G / μ := Nat.floor_le hratio_nonneg
  have hlt_r₀ : G / μ < (r₀ : ℝ) + 1 := Nat.lt_floor_add_one (G / μ)
  have hs₀_nonneg : 0 ≤ s₀ := div_nonneg (mul_nonneg ht (le_of_lt hμ_pos)) (le_of_lt hG_pos)
  have hs₁_nonneg : 0 ≤ s₁ := by
    have hmul : (r₀ : ℝ) * s₀ ≤ t := by
      have h1 : (r₀ : ℝ) * (μ / G) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hG_pos]
        exact (le_div_iff₀ hμ_pos).mp hr₀_le
      calc
        (r₀ : ℝ) * s₀ = t * ((r₀ : ℝ) * (μ / G)) := by simp only [s₀]; ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left h1 ht
        _ = t := mul_one t
    linarith [show s₁ = t - (r₀ : ℝ) * s₀ from rfl]
  have hs₁_le_s₀ : s₁ ≤ s₀ := by
    have h1 : 1 ≤ ((r₀ : ℝ) + 1) * (μ / G) := by
      rw [← mul_div_assoc, one_le_div hG_pos]
      exact le_of_lt ((div_lt_iff₀ hμ_pos).mp hlt_r₀)
    have h2 : t ≤ ((r₀ : ℝ) + 1) * s₀ := by
      calc
        t = t * 1 := (mul_one t).symm
        _ ≤ t * (((r₀ : ℝ) + 1) * (μ / G)) := mul_le_mul_of_nonneg_left h1 ht
        _ = ((r₀ : ℝ) + 1) * s₀ := by simp only [s₀]; ring
    linarith [show s₁ = t - (r₀ : ℝ) * s₀ from rfl]
  have hsum_t : (r₀ : ℝ) * s₀ + s₁ = t := by simp only [s₁]; ring
  have hexp_split : superOpExp (t • totalLiouvillian P h) =
      superOpExp (s₀ • totalLiouvillian P h) ^ r₀ * superOpExp (s₁ • totalLiouvillian P h) := by
    rw [← superOpExp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← superOpExp_real_add, hsum_t]
  rw [hexp_split]
  set E₀ := sparStoExpectedStep P h p s₀
  set E₁ := sparStoExpectedStep P h p s₁
  set U₀ := superOpExp (s₀ • totalLiouvillian P h)
  set U₁ := superOpExp (s₁ • totalLiouvillian P h)
  have hE₀_le : diamondNorm E₀ ≤ 1 :=
    diamondNorm_sparStoExpectedStep_le_one hP_herm (fun j ↦ le_of_lt (hp_pos j)) hp_le s₀
  have hE₁_le : diamondNorm E₁ ≤ 1 :=
    diamondNorm_sparStoExpectedStep_le_one hP_herm (fun j ↦ le_of_lt (hp_pos j)) hp_le s₁
  have hU₀_le : diamondNorm U₀ ≤ 1 := by
    unfold U₀; rw [totalLiouvillian_eq_liouvillian_totalHamiltonian]
    exact diamondNorm_superOpExp_smul_liouvillian_le_one (totalHamiltonian_isHermitian hP_herm) s₀
  have htri : diamondNorm (E₀ ^ r₀ * E₁ - U₀ ^ r₀ * U₁) ≤
      (r₀ : ℝ) * diamondNorm (E₀ - U₀) + diamondNorm (E₁ - U₁) := by
    have hsplit : E₀ ^ r₀ * E₁ - U₀ ^ r₀ * U₁ =
        (E₀ ^ r₀ - U₀ ^ r₀) * E₁ + U₀ ^ r₀ * (E₁ - U₁) := by
      rw [sub_mul, mul_sub]; abel
    rw [hsplit]
    have hleft : diamondNorm ((E₀ ^ r₀ - U₀ ^ r₀) * E₁) ≤ (r₀ : ℝ) * diamondNorm (E₀ - U₀) :=
      (diamondNorm_mul_le _ _).trans <|
        (mul_le_mul_of_nonneg_left hE₁_le (diamondNorm_nonneg _)).trans <|
          (le_of_eq (mul_one _)).trans (diamondNorm_pow_sub_pow_le hE₀_le hU₀_le r₀)
    have hright : diamondNorm (U₀ ^ r₀ * (E₁ - U₁)) ≤ diamondNorm (E₁ - U₁) :=
      (diamondNorm_mul_le _ _).trans <|
        (mul_le_mul_of_nonneg_right (diamondNorm_pow_le_one hU₀_le r₀) (diamondNorm_nonneg _)).trans
          (le_of_eq (one_mul _))
    exact (diamondNorm_add_le _ _).trans (add_le_add hleft hright)
  have hpow_le : ∀ k : ℕ, 1 ≤ k →
      (r₀ : ℝ) * s₀ ^ k + s₁ ^ k ≤ t * s₀ ^ (k - 1) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    rw [Nat.succ_sub_one]
    have h1 : s₁ ^ (m + 1) ≤ s₁ * s₀ ^ m := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁_nonneg hs₁_le_s₀ m) hs₁_nonneg
    calc
      (r₀ : ℝ) * s₀ ^ (m + 1) + s₁ ^ (m + 1)
          ≤ (r₀ : ℝ) * (s₀ * s₀ ^ m) + s₁ * s₀ ^ m := by rw [pow_succ']; linarith
      _ = ((r₀ : ℝ) * s₀ + s₁) * s₀ ^ m := by ring
      _ = t * s₀ ^ m := by rw [hsum_t]
  have hstep₀ := sparSto_singleStep_error_bound hP_herm hP_norm hh hp_pos hp_le hs₀_nonneg
  have hstep₁ := sparSto_singleStep_error_bound hP_herm hP_norm hh hp_pos hp_le hs₁_nonneg
  have hu_nn : 0 ≤ distinctSum1 (uVec h p) := distinctSum1_nonneg (uVec_nonneg hp_pos hp_le)
  have hvw_nn : 0 ≤ distinctSum1 (vVec h p) + distinctSum2 (wVec h p) h :=
    add_nonneg (distinctSum1_nonneg (vVec_nonneg hh hp_pos hp_le))
      (distinctSum2_nonneg (wVec_nonneg hp_pos hp_le) hh)
  have h3_nn : 0 ≤ distinctSum3 h h h := distinctSum3_nonneg hh hh hh
  have h4_nn : 0 ≤ vecL1Norm h ^ 4 := pow_nonneg (vecL1Norm_nonneg h) 4
  have hp2 : (r₀ : ℝ) * s₀ ^ 2 + s₁ ^ 2 ≤ t * s₀ ^ 1 := hpow_le 2 (by omega)
  have hp3 : (r₀ : ℝ) * s₀ ^ 3 + s₁ ^ 3 ≤ t * s₀ ^ 2 := hpow_le 3 (by omega)
  have hp4 : (r₀ : ℝ) * s₀ ^ 4 + s₁ ^ 4 ≤ t * s₀ ^ 3 := hpow_le 4 (by omega)
  have h32 : 0 ≤ eps32 h p t G := eps32_nonneg hh hp_pos hG_pos
  have hG_ne : G ≠ 0 := ne_of_gt hG_pos
  refine htri.trans ?_
  have hcomb :
      (r₀ : ℝ) * diamondNorm (E₀ - U₀) + diamondNorm (E₁ - U₁) ≤
        2 * (t * s₀ ^ 1) * distinctSum1 (uVec h p) +
          (4 / 3) * (t * s₀ ^ 2) * (distinctSum1 (vVec h p) + distinctSum2 (wVec h p) h) +
          (16 / 9) * (t * s₀ ^ 2) * distinctSum3 h h h +
          (2 / 3) * (t * s₀ ^ 3) * vecL1Norm h ^ 4 := by
    have hmul₀ := mul_le_mul_of_nonneg_left hstep₀ (Nat.cast_nonneg r₀)
    have hlin : (r₀ : ℝ) * diamondNorm (E₀ - U₀) + diamondNorm (E₁ - U₁) ≤
        2 * ((r₀ : ℝ) * s₀ ^ 2 + s₁ ^ 2) * distinctSum1 (uVec h p) +
          (4 / 3) * ((r₀ : ℝ) * s₀ ^ 3 + s₁ ^ 3) *
            (distinctSum1 (vVec h p) + distinctSum2 (wVec h p) h) +
          (16 / 9) * ((r₀ : ℝ) * s₀ ^ 3 + s₁ ^ 3) * distinctSum3 h h h +
          (2 / 3) * ((r₀ : ℝ) * s₀ ^ 4 + s₁ ^ 4) * vecL1Norm h ^ 4 := by
      linarith
    have h1 : 2 * ((r₀ : ℝ) * s₀ ^ 2 + s₁ ^ 2) * distinctSum1 (uVec h p) ≤
        2 * (t * s₀ ^ 1) * distinctSum1 (uVec h p) := by gcongr
    have h2 : (4 / 3) * ((r₀ : ℝ) * s₀ ^ 3 + s₁ ^ 3) *
          (distinctSum1 (vVec h p) + distinctSum2 (wVec h p) h) ≤
        (4 / 3) * (t * s₀ ^ 2) * (distinctSum1 (vVec h p) + distinctSum2 (wVec h p) h) := by
      gcongr
    have h3 : (16 / 9) * ((r₀ : ℝ) * s₀ ^ 3 + s₁ ^ 3) * distinctSum3 h h h ≤
        (16 / 9) * (t * s₀ ^ 2) * distinctSum3 h h h := by gcongr
    have h4 : (2 / 3) * ((r₀ : ℝ) * s₀ ^ 4 + s₁ ^ 4) * vecL1Norm h ^ 4 ≤
        (2 / 3) * (t * s₀ ^ 3) * vecL1Norm h ^ 4 := by gcongr
    linarith
  refine hcomb.trans ?_
  unfold epsComplete eps1 eps2 eps31
  have halg :
      2 * (t * s₀ ^ 1) * distinctSum1 (uVec h p) +
        (4 / 3) * (t * s₀ ^ 2) * (distinctSum1 (vVec h p) + distinctSum2 (wVec h p) h) +
        (16 / 9) * (t * s₀ ^ 2) * distinctSum3 h h h +
        (2 / 3) * (t * s₀ ^ 3) * vecL1Norm h ^ 4 =
      2 * t ^ 2 * distinctSum1 p / G * distinctSum1 (uVec h p) +
        (4 * t ^ 3 * distinctSum1 p ^ 2 / (3 * G ^ 2) *
            (distinctSum1 (vVec h p) + distinctSum2 (wVec h p) h) +
          16 * t ^ 3 * distinctSum1 p ^ 2 / (9 * G ^ 2) * distinctSum3 h h h) +
        2 * t ^ 4 * distinctSum1 p ^ 3 * vecL1Norm h ^ 4 / (3 * G ^ 3) := by
    simp only [s₀, μ]
    field_simp [hG_ne]
    ring
  rw [halg]
  linarith

/-- **Theorem 1 (Explicit constant form, `main.tex:275-304`)**:
Using SparSto with probabilities `p_1, ..., p_L ∈ (0, 1]`, Hamiltonian coefficients `h_j ≥ 0`,
Hermitian operators `P_j` with `‖P_j‖_∞ ≤ 1`, evolution time `t ≥ 0`, and expected gate count
`G = r * ‖p‖₁`, the simulation error is at most
`(2 t² μ / G) ‖u‖₁ + (4 t³ μ² / (3 G²)) K + (2 λ⁴ / 3) (t⁴ μ³ / G³)`. -/
theorem sparSto_error_bound
    {P : Fin L → Matrix ι ι ℂ} {h p : Fin L → ℝ} {t G : ℝ} {r : ℕ}
    (hL : 0 < L)
    (hP_herm : ∀ j, (P j).IsHermitian)
    (hP_norm : ∀ j, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P j)‖ ≤ 1)
    (hh : ∀ j, 0 ≤ h j) (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1)
    (ht : 0 ≤ t) (hr : 0 < r) (hG : G = (r : ℝ) * vecL1Norm p) :
    diamondNorm (sparStoExpectedStep P h p (t / r) ^ r - superOpExp (t • totalLiouvillian P h)) ≤
      (2 * t ^ 2 * vecL1Norm p / G) * vecL1Norm (uVec h p) +
        (4 * t ^ 3 * vecL1Norm p ^ 2 / (3 * G ^ 2)) * KMain h p +
        (2 * vecL1Norm h ^ 4 / 3) * (t ^ 4 * vecL1Norm p ^ 3 / G ^ 3) := by
  have hp_norm : distinctSum1 p = vecL1Norm p :=
    distinctSum1_eq_vecL1Norm fun j ↦ le_of_lt (hp_pos j)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hμ_pos : 0 < distinctSum1 p := by
    rw [distinctSum1_eq_sum]
    exact Finset.sum_pos (fun j _ ↦ hp_pos j) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hs_nonneg : 0 ≤ t / r := div_nonneg ht (le_of_lt hr_pos)
  have hexp_pow : superOpExp (t • totalLiouvillian P h) =
      superOpExp ((t / (r : ℝ)) • totalLiouvillian P h) ^ r := by
    rw [← superOpExp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_div_cancel₀ t (ne_of_gt hr_pos)]
  rw [hexp_pow]
  have h1 : diamondNorm (sparStoExpectedStep P h p (t / r)) ≤ 1 :=
    diamondNorm_sparStoExpectedStep_le_one hP_herm (fun j ↦ le_of_lt (hp_pos j)) hp_le (t / r)
  have h2 : diamondNorm (superOpExp ((t / (r : ℝ)) • totalLiouvillian P h)) ≤ 1 := by
    rw [totalLiouvillian_eq_liouvillian_totalHamiltonian]
    exact diamondNorm_superOpExp_smul_liouvillian_le_one (totalHamiltonian_isHermitian hP_herm) _
  refine (diamondNorm_pow_sub_pow_le h1 h2 r).trans ?_
  have hstep := sparSto_singleStep_error_bound hP_herm hP_norm hh hp_pos hp_le hs_nonneg
  have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hr_pos)
  refine hmul.trans ?_
  have hu_eq : distinctSum1 (uVec h p) = vecL1Norm (uVec h p) :=
    distinctSum1_eq_vecL1Norm (uVec_nonneg hp_pos hp_le)
  have hv_eq : distinctSum1 (vVec h p) = vecL1Norm (vVec h p) :=
    distinctSum1_eq_vecL1Norm (vVec_nonneg hh hp_pos hp_le)
  have hwh_le : distinctSum2 (wVec h p) h ≤ vecL1Norm h * vecL1Norm (wVec h p) := by
    rw [mul_comm]; exact distinctSum2_le_vecL1Norm (wVec h p) h
  have h3_le : distinctSum3 h h h ≤ vecL1Norm h ^ 3 := by
    have h := distinctSum3_le_vecL1Norm h h h
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hμ_ne : vecL1Norm p ≠ 0 := by rw [← hp_norm]; exact ne_of_gt hμ_pos
  have halg :
      (r : ℝ) *
        (2 * (t / r) ^ 2 * vecL1Norm (uVec h p) +
          (4 / 3) * (t / r) ^ 3 *
            (vecL1Norm (vVec h p) + vecL1Norm h * vecL1Norm (wVec h p)) +
          (16 / 9) * (t / r) ^ 3 * vecL1Norm h ^ 3 +
          (2 / 3) * (t / r) ^ 4 * vecL1Norm h ^ 4) =
      (2 * t ^ 2 * vecL1Norm p / G) * vecL1Norm (uVec h p) +
        (4 * t ^ 3 * vecL1Norm p ^ 2 / (3 * G ^ 2)) * KMain h p +
        (2 * vecL1Norm h ^ 4 / 3) * (t ^ 4 * vecL1Norm p ^ 3 / G ^ 3) := by
    unfold KMain
    rw [hG]
    field_simp [hr_ne, hμ_ne]
    ring
  rw [← halg, hu_eq, hv_eq]
  have hbound_mid :
      (r : ℝ) * ((4 / 3) * (t / r) ^ 3 * (vecL1Norm (vVec h p) + distinctSum2 (wVec h p) h) +
          (16 / 9) * (t / r) ^ 3 * distinctSum3 h h h) ≤
        (r : ℝ) * ((4 / 3) * (t / r) ^ 3 *
            (vecL1Norm (vVec h p) + vecL1Norm h * vecL1Norm (wVec h p)) +
          (16 / 9) * (t / r) ^ 3 * vecL1Norm h ^ 3) := by
    have hA : (4 / 3) * (t / r) ^ 3 * (vecL1Norm (vVec h p) + distinctSum2 (wVec h p) h) ≤
        (4 / 3) * (t / r) ^ 3 *
          (vecL1Norm (vVec h p) + vecL1Norm h * vecL1Norm (wVec h p)) := by
      have h3nn : 0 ≤ (4 / 3) * (t / r) ^ 3 := mul_nonneg (by positivity) (pow_nonneg hs_nonneg 3)
      nlinarith [hwh_le]
    have hB : (16 / 9) * (t / r) ^ 3 * distinctSum3 h h h ≤
        (16 / 9) * (t / r) ^ 3 * vecL1Norm h ^ 3 := by
      have h3nn : 0 ≤ (16 / 9) * (t / r) ^ 3 :=
        mul_nonneg (by positivity) (pow_nonneg hs_nonneg 3)
      nlinarith [h3_le]
    nlinarith [hr_pos]
  linarith

/-- **Theorem 1 (Asymptotic `O(t⁴ μ³ / G³)` form, `main.tex:275-304`)**:
There exists a remainder function `rem : ℕ → ℝ` with `rem =O[atTop] (fun r ↦ t⁴ μ³ / G(r)³)`
(where `G(r) = r μ`) such that for every `r ≥ 1`, the diamond-norm error is at most
`(2 t² μ / G(r)) ‖u‖₁ + (4 t³ μ² / (3 G(r)²)) K + rem r`. -/
theorem sparSto_error_bound_isBigO
    {P : Fin L → Matrix ι ι ℂ} {h p : Fin L → ℝ} {t : ℝ}
    (hL : 0 < L)
    (hP_herm : ∀ j, (P j).IsHermitian)
    (hP_norm : ∀ j, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P j)‖ ≤ 1)
    (hh : ∀ j, 0 ≤ h j) (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1) (ht : 0 ≤ t) :
    let μ := vecL1Norm p
    let G : ℕ → ℝ := fun r ↦ (r : ℝ) * μ
    ∃ rem : ℕ → ℝ,
      Asymptotics.IsBigO Filter.atTop rem (fun r ↦ t ^ 4 * μ ^ 3 / G r ^ 3) ∧
      ∀ r : ℕ, 0 < r →
        diamondNorm
            (sparStoExpectedStep P h p (t / r) ^ r - superOpExp (t • totalLiouvillian P h)) ≤
          (2 * t ^ 2 * μ / G r) * vecL1Norm (uVec h p) +
            (4 * t ^ 3 * μ ^ 2 / (3 * G r ^ 2)) * KMain h p + rem r := by
  intro μ G
  refine ⟨fun r ↦ (2 * vecL1Norm h ^ 4 / 3) * (t ^ 4 * μ ^ 3 / G r ^ 3), ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (2 * vecL1Norm h ^ 4 / 3) ?_
    refine Filter.Eventually.of_forall fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    rfl
  · intro r hr
    exact sparSto_error_bound hL hP_herm hP_norm hh hp_pos hp_le ht hr rfl

/-- **Corollary 2 (Explicit constant form, `main.tex:364-377`)**:
When `p₁ = ... = p_L = 1`, SparSto reduces to deterministic `R1oTrott` (`μ = L`, `G = r L`),
and the simulation error is at most
`(8 t³ L² / (3 G²)) (λ ∑ h_j² + 2 λ³ / 3) + (2 λ⁴ / 3) (t⁴ L³ / G³)`. -/
theorem r1oTrott_error_bound
    {P : Fin L → Matrix ι ι ℂ} {h : Fin L → ℝ} {t G : ℝ} {r : ℕ}
    (hL : 0 < L)
    (hP_herm : ∀ j, (P j).IsHermitian)
    (hP_norm : ∀ j, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P j)‖ ≤ 1)
    (hh : ∀ j, 0 ≤ h j) (ht : 0 ≤ t) (hr : 0 < r) (hG : G = (r : ℝ) * (L : ℝ)) :
    diamondNorm (detR1oTrottStep P h (t / r) ^ r - superOpExp (t • totalLiouvillian P h)) ≤
      (8 * t ^ 3 * (L : ℝ) ^ 2 / (3 * G ^ 2)) *
          (vecL1Norm h * (∑ j : Fin L, h j ^ 2) + 2 * vecL1Norm h ^ 3 / 3) +
        (2 * vecL1Norm h ^ 4 / 3) * (t ^ 4 * (L : ℝ) ^ 3 / G ^ 3) := by
  have hp1_norm : vecL1Norm (fun _ : Fin L ↦ (1 : ℝ)) = (L : ℝ) := by
    rw [vecL1Norm_eq_sum]; simp
  have hmain := sparSto_error_bound (p := fun _ : Fin L ↦ (1 : ℝ)) (G := G) hL hP_herm hP_norm hh
    (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) ht hr (by rw [hp1_norm, hG])
  rw [sparStoExpectedStep_eq_detR1oTrottStep_of_prob_one] at hmain
  have hu0 : vecL1Norm (uVec h (fun _ ↦ 1)) = 0 := by
    rw [vecL1Norm_eq_sum]; simp [uVec]
  have hv0 : vecL1Norm (vVec h (fun _ ↦ 1)) = 0 := by
    rw [vecL1Norm_eq_sum]; simp [vVec]
  have hw : vecL1Norm (wVec h (fun _ ↦ 1)) = 2 * ∑ j : Fin L, h j ^ 2 := by
    rw [vecL1Norm_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold wVec
    have hnn : 0 ≤ (3 / (1 : ℝ) - 1) * h j ^ 2 := by nlinarith [sq_nonneg (h j)]
    rw [abs_of_nonneg hnn]
    ring
  have hK : KMain h (fun _ ↦ 1) =
      2 * (vecL1Norm h * (∑ j : Fin L, h j ^ 2) + 2 * vecL1Norm h ^ 3 / 3) := by
    unfold KMain
    rw [hv0, hw]
    ring
  rw [hp1_norm, hu0, hK] at hmain
  refine hmain.trans (le_of_eq ?_)
  ring

/-- **Corollary 2 (Asymptotic `O(t⁴ L³ / G³)` form,
`main.tex:364-377`)**. -/
theorem r1oTrott_error_bound_isBigO
    {P : Fin L → Matrix ι ι ℂ} {h : Fin L → ℝ} {t : ℝ}
    (hL : 0 < L)
    (hP_herm : ∀ j, (P j).IsHermitian)
    (hP_norm : ∀ j, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P j)‖ ≤ 1)
    (hh : ∀ j, 0 ≤ h j) (ht : 0 ≤ t) :
    let G : ℕ → ℝ := fun r ↦ (r : ℝ) * (L : ℝ)
    ∃ rem : ℕ → ℝ,
      Asymptotics.IsBigO Filter.atTop rem (fun r ↦ t ^ 4 * (L : ℝ) ^ 3 / G r ^ 3) ∧
      ∀ r : ℕ, 0 < r →
        diamondNorm (detR1oTrottStep P h (t / r) ^ r - superOpExp (t • totalLiouvillian P h)) ≤
          (8 * t ^ 3 * (L : ℝ) ^ 2 / (3 * G r ^ 2)) *
            (vecL1Norm h * (∑ j : Fin L, h j ^ 2) + 2 * vecL1Norm h ^ 3 / 3) + rem r := by
  intro G
  refine ⟨fun r ↦ (2 * vecL1Norm h ^ 4 / 3) * (t ^ 4 * (L : ℝ) ^ 3 / G r ^ 3), ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (2 * vecL1Norm h ^ 4 / 3) ?_
    refine Filter.Eventually.of_forall fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    rfl
  · intro r hr
    exact r1oTrott_error_bound hL hP_herm hP_norm hh ht hr rfl

end MainTheorems

section NonVacuityWitness

/-- Single-qubit Pauli-`X` matrix on `Fin 2`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Single-qubit Pauli-`Y` matrix on `Fin 2`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]

/-- Pauli-`X` is Hermitian. -/
theorem pauliX_isHermitian : pauliX.IsHermitian := by
  unfold pauliX Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Pauli-`Y` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  unfold pauliY Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Pauli-`X` is unitary, hence `‖X‖_∞ ≤ 1`. -/
theorem opNorm_pauliX_le_one :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliX‖ ≤ 1 := by
  refine opNorm_unitary_le_one ?_
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose]

/-- Pauli-`Y` is unitary, hence `‖Y‖_∞ ≤ 1`. -/
theorem opNorm_pauliY_le_one :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliY‖ ≤ 1 := by
  refine opNorm_unitary_le_one ?_
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose]

/-- **Joint non-degenerate non-vacuity witness** for Theorem 1 (`sparSto_error_bound`) and
Theorem 2 (`sparSto_complete_error_bound`) on a genuinely non-commuting 3-term qubit Hamiltonian
`H = 1·X + (1/2)·Y + (1/4)·Z` with mixed active/inactive sampling probabilities `p = (1, 1/2, 1/4)`,
`t = 1`, `r = 4`, and `G = 7`. -/
theorem sparSto_nonvacuity_witness :
    let P : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliY, pauliZ]
    let h : Fin 3 → ℝ := ![1, 1 / 2, 1 / 4]
    let p : Fin 3 → ℝ := ![1, 1 / 2, 1 / 4]
    let t : ℝ := 1
    let r : ℕ := 4
    let G : ℝ := 7
    (0 < (3 : ℕ)) ∧
    (∀ j, (P j).IsHermitian) ∧
    (∀ j, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P j)‖ ≤ 1) ∧
    (∀ j, 0 ≤ h j) ∧
    (∀ j, 0 < p j ∧ p j ≤ 1) ∧
    (0 ≤ t) ∧
    (0 < r) ∧
    (G = (r : ℝ) * distinctSum1 p) ∧
    (P 0 * P 1 ≠ P 1 * P 0) ∧
    diamondNorm (sparStoExpectedStep P h p (t / r) ^ r - superOpExp (t • totalLiouvillian P h)) ≤
      epsComplete h p t G := by
  intro P h p t r G
  have hP_herm : ∀ j : Fin 3, (P j).IsHermitian := fun j ↦ by
    fin_cases j
    · exact pauliX_isHermitian
    · exact pauliY_isHermitian
    · exact pauliZ_isHermitian
  have hP_norm : ∀ j : Fin 3, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P j)‖ ≤ 1 :=
    fun j ↦ by
      fin_cases j
      · exact opNorm_pauliX_le_one
      · exact opNorm_pauliY_le_one
      · exact opNorm_pauliZ_le_one
  have hh : ∀ j : Fin 3, 0 ≤ h j := fun j ↦ by fin_cases j <;> norm_num [h]
  have hp : ∀ j : Fin 3, 0 < p j ∧ p j ≤ 1 := fun j ↦ by fin_cases j <;> norm_num [p]
  have hG : G = (r : ℝ) * distinctSum1 p := by
    rw [distinctSum1_eq_sum, Fin.sum_univ_three]
    norm_num [G, r, p]
  have hnc : P 0 * P 1 ≠ P 1 * P 0 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, pauliX, pauliY,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, mul_zero,
      zero_add, one_mul, mul_one] at h00
    have him := congrArg Complex.im h00
    norm_num at him
  exact ⟨by omega, hP_herm, hP_norm, hh, hp, by norm_num [t], by omega, hG, hnc,
    sparSto_complete_error_bound (by omega) hP_herm hP_norm hh (fun j ↦ (hp j).1) (fun j ↦ (hp j).2)
      (by norm_num [t]) (by omega) hG⟩

end NonVacuityWitness

end Papers.arxiv_1910_06255
