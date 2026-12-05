module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahed Shahmoradi, Taewoo Lee, "Quantile
   Inverse Optimization: Improving Stability in Inverse Linear Programming", arXiv:1908.02376
   (v2), https://arxiv.org/abs/1908.02376, DOI: https://doi.org/10.1287/opre.2021.2143. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02376.Alg2Exactness

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Weight Tie-Breaking Counterexample for Literal Algorithm 2 (`prop:exactness2`)

Formalizes the `Fin 6 × Fin 3` counterexample (`prop_exactness2_tiebreak_counterexample`) showing
that literal Algorithm 2 (`alg:Dbar-alg_Exact`, `main.tex:1077–1112`) can terminate strictly below
`z^*` when zero-weight variables are unconstrained at `k ≥ 2` (`w^k_i = 0` allowing `v^k_i = 1`).

## Main declarations

- `Papers.arxiv_1908_02376.prop_exactness2_tiebreak_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:1908.02376v2`):
  Proposition 8 (`prop:exactness2`, L1066–1068, L1846–1852) and Algorithm 2
  (`alg:Dbar-alg_Exact`, L1077–1112).

## Formalization notes

Refutes literal Algorithm 2 / Proposition 8 when `v^k_i = 1` is allowed under `w^k_i = 0`
(`k ≥ 2`); documented in `README.md` alongside the repair `prop_exactness2_repaired` in
`Papers.arxiv_1908_02376.Alg2Exactness`.
-/

public section

namespace Papers.arxiv_1908_02376

open scoped Matrix
open LinearProgramming

section Fin6Counterexample

private lemma norm_toLp_top_eq' {n : Type*} [Fintype n] [Nonempty n] (v : n → ℝ) {r : ℝ}
    (h1 : ∀ j, |v j| ≤ r) (j0 : n) (h2 : |v j0| = r) : ‖WithLp.toLp ⊤ v‖ = r := by
  rw [PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun j ↦ by simpa [Real.norm_eq_abs] using h1 j) ?_
  have hle := le_ciSup (f := fun j ↦ ‖(WithLp.toLp ⊤ v).ofLp j‖)
    (Set.Finite.bddAbove (Set.finite_range _)) j0
  simpa [Real.norm_eq_abs, h2] using hle

private def polyA : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of
    ![ ![1, 0, 0], ![0, 1, 0], ![-1, -0.5, -1],
       ![-1, 0.5, -0.25], ![0, -1, -1], ![0, 0, 1] ]

private def polyb : Fin 6 → ℝ := ![0, 0, -3.5, -1, -3, -10]

private def polyXhat : Fin 6 → Fin 3 → ℝ :=
  ![ ![0, 0, -2], ![7, 10, -8.5], ![6, 7, -6],
     ![2, 7, -4], ![0.5, 0.5, 1.5], ![0, 0, -2] ]

private lemma polyXhat_val (k : Fin 6) (j : Fin 3) :
    polyXhat k j = match k, j with
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => -2
      | 1, 0 => 7 | 1, 1 => 10 | 1, 2 => -8.5
      | 2, 0 => 6 | 2, 1 => 7 | 2, 2 => -6
      | 3, 0 => 2 | 3, 1 => 7 | 3, 2 => -4
      | 4, 0 => 0.5 | 4, 1 => 0.5 | 4, 2 => 1.5
      | 5, 0 => 0 | 5, 1 => 0 | 5, 2 => -2 := by
  fin_cases k <;> fin_cases j <;> norm_num [polyXhat]

private lemma polyb_val (i : Fin 6) :
    polyb i = match i with
      | 0 => 0 | 1 => 0 | 2 => -3.5 | 3 => -1 | 4 => -3 | 5 => -10 := by
  fin_cases i <;> norm_num [polyb]

private lemma polyA_mulVec_apply (x : Fin 3 → ℝ) (i : Fin 6) :
    (polyA *ᵥ x) i = match i with
      | 0 => x 0
      | 1 => x 1
      | 2 => -x 0 - 0.5 * x 1 - x 2
      | 3 => -x 0 + 0.5 * x 1 - 0.25 * x 2
      | 4 => -x 1 - x 2
      | 5 => x 2 := by
  fin_cases i <;> simp [polyA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma polyA_feasible_iff {x : Fin 3 → ℝ} :
    IsFreeIneqPrimalFeasible polyA polyb x ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + 0.5 * x 1 + x 2 ≤ 3.5 ∧
        x 0 - 0.5 * x 1 + 0.25 * x 2 ≤ 1 ∧ x 1 + x 2 ≤ 3 ∧ -10 ≤ x 2 := by
  rw [isFreeIneqPrimalFeasible_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5
    norm_num [polyA_mulVec_apply, polyb] at h0 h1 h2 h3 h4 h5
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · fin_cases i <;> norm_num [polyA_mulVec_apply, polyb] <;> linarith

private lemma polyA_bounds {x : Fin 3 → ℝ} (hx : x ∈ freeIneqFeasibleSet polyA polyb) :
    0 ≤ x 0 ∧ x 0 ≤ 13.5 ∧ 0 ≤ x 1 ∧ x 1 ≤ 13 ∧ -10 ≤ x 2 ∧ x 2 ≤ 3.5 := by
  obtain ⟨h0, h1, h2, _, h4, h5⟩ := polyA_feasible_iff.mp hx
  exact ⟨h0, by linarith, h1, by linarith, h5, by linarith⟩

private lemma polyA_isRegular : IsRegularForwardLP ⊤ polyA polyb := by
  rw [isRegularForwardLP_iff]
  refine ⟨?_, ?_, isNonredundantConstraints_iff.mpr fun i ↦ ?_,
    isNormalizedRows_iff.mpr fun i ↦ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 3 → ℝ))]
    refine ⟨14, fun x hx ↦ ?_⟩
    obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ := polyA_bounds hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j; fin_cases j <;> simp [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith
  · refine ⟨![1, 1, 0], mem_interior.mpr ⟨Metric.ball ![1, 1, 0] 0.1, fun x hx ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    have h0 := abs_lt.mp (by simpa [Real.dist_eq] using hx 0)
    have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hx 1)
    have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hx 2)
    exact polyA_feasible_iff.mpr
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · let ws : Fin 6 → Fin 3 → ℝ :=
      ![ ![-1, 1, 0], ![0, -1, 0], ![10, 13, -10],
         ![13.5, 0, -10], ![0, 20, -6.5], ![0, 0, -20] ]
    refine ⟨ws i, fun j hj ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first | exact False.elim (hj rfl) | norm_num [ws, polyA_mulVec_apply, polyb]
    · fin_cases i <;> norm_num [ws, polyA_mulVec_apply, polyb]
  · let idx : Fin 6 → Fin 3 := ![0, 1, 0, 0, 1, 2]
    exact norm_toLp_top_eq' _ (fun j ↦ by fin_cases i <;> fin_cases j <;> norm_num [polyA])
      (idx i) (by fin_cases i <;> norm_num [idx, polyA])

private lemma polyEps_bounds {k : Fin 6} {v : Fin 6 → ℝ} {eps : Fin 3 → ℝ}
    (hred : IsReducedMipFeasible ⊤ polyA polyb (polyXhat k) 0.5 21 v eps) (j : Fin 3) :
    -0.5 ≤ eps j ∧ eps j ≤ 0.5 := by
  have ha := (PiLp.norm_apply_le (WithLp.toLp ⊤ eps) j).trans
    (isReducedMipFeasible_iff.mp hred).2.2
  exact abs_le.mp (by simpa [Real.norm_eq_abs] using ha)

private lemma polyRowZero_of_gt {k : Fin 6} {v : Fin 6 → ℝ} {eps : Fin 3 → ℝ}
    (hred : IsReducedMipFeasible ⊤ polyA polyb (polyXhat k) 0.5 21 v eps)
    {i : Fin 6} (hgt : polyb i < (polyA *ᵥ (polyXhat k - eps)) i) : v i = 0 := by
  obtain ⟨hv, hAb, -⟩ := isReducedMipFeasible_iff.mp hred
  exact (hv i).eq_zero_of_ne_one fun h1 ↦ by
    have hle := (hAb i).2; rw [h1, sub_self, mul_zero, add_zero] at hle; linarith

private lemma polyK05_zeros {k : Fin 6} {v : Fin 6 → ℝ} {eps : Fin 3 → ℝ}
    (hk : k = 0 ∨ k = 5)
    (hred : IsReducedMipFeasible ⊤ polyA polyb (polyXhat k) 0.5 21 v eps) :
    v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 := by
  have he0 := polyEps_bounds hred 0
  have he1 := polyEps_bounds hred 1
  have he2 := polyEps_bounds hred 2
  refine ⟨polyRowZero_of_gt hred ?_, polyRowZero_of_gt hred ?_,
    polyRowZero_of_gt hred ?_, polyRowZero_of_gt hred ?_⟩
  all_goals rcases hk with rfl | rfl <;>
    simp only [polyA_mulVec_apply, Pi.sub_apply, polyXhat_val, polyb_val] <;> linarith

private lemma polyK1_zeros {v : Fin 6 → ℝ} {eps : Fin 3 → ℝ}
    (hred : IsReducedMipFeasible ⊤ polyA polyb (polyXhat 1) 0.5 21 v eps) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 := by
  have he0 := polyEps_bounds hred 0
  have he1 := polyEps_bounds hred 1
  have he2 := polyEps_bounds hred 2
  refine ⟨polyRowZero_of_gt hred ?_, polyRowZero_of_gt hred ?_,
    polyRowZero_of_gt hred ?_, polyRowZero_of_gt hred ?_, polyRowZero_of_gt hred ?_⟩
  all_goals (simp only [polyA_mulVec_apply, Pi.sub_apply, polyXhat_val, polyb_val]; linarith)

private lemma polyK2_zeros {v : Fin 6 → ℝ} {eps : Fin 3 → ℝ}
    (hred : IsReducedMipFeasible ⊤ polyA polyb (polyXhat 2) 0.5 21 v eps) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 4 = 0 ∧ v 5 = 0 := by
  have he0 := polyEps_bounds hred 0
  have he1 := polyEps_bounds hred 1
  have he2 := polyEps_bounds hred 2
  refine ⟨polyRowZero_of_gt hred ?_, polyRowZero_of_gt hred ?_,
    polyRowZero_of_gt hred ?_, polyRowZero_of_gt hred ?_⟩
  all_goals (simp only [polyA_mulVec_apply, Pi.sub_apply, polyXhat_val, polyb_val]; linarith)

private lemma polyK3_zeros {v : Fin 6 → ℝ} {eps : Fin 3 → ℝ}
    (hred : IsReducedMipFeasible ⊤ polyA polyb (polyXhat 3) 0.5 21 v eps) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 5 = 0 := by
  have he0 := polyEps_bounds hred 0
  have he1 := polyEps_bounds hred 1
  have he2 := polyEps_bounds hred 2
  refine ⟨polyRowZero_of_gt hred ?_, polyRowZero_of_gt hred ?_,
    polyRowZero_of_gt hred ?_, polyRowZero_of_gt hred ?_, polyRowZero_of_gt hred ?_⟩
  all_goals (simp only [polyA_mulVec_apply, Pi.sub_apply, polyXhat_val, polyb_val]; linarith)

private lemma polyK4_rules {v : Fin 6 → ℝ} {eps : Fin 3 → ℝ}
    (hred : IsReducedMipFeasible ⊤ polyA polyb (polyXhat 4) 0.5 21 v eps) :
    v 5 = 0 ∧ (v 0 = 1 → v 2 = 0 ∧ v 3 = 0) ∧ (v 1 = 1 → v 2 = 0 ∧ v 4 = 0) := by
  obtain ⟨hv, hAb, -⟩ := isReducedMipFeasible_iff.mp hred
  have he0 := polyEps_bounds hred 0
  have he1 := polyEps_bounds hred 1
  have he2 := polyEps_bounds hred 2
  have h5 : v 5 = 0 := polyRowZero_of_gt hred (by
    simp only [polyA_mulVec_apply, Pi.sub_apply, polyXhat_val, polyb_val]; linarith)
  have hx0u := (hAb 0).2; have hx1u := (hAb 1).2
  have hx2u := (hAb 2).2; have hx3u := (hAb 3).2; have hx4u := (hAb 4).2
  simp only [polyA_mulVec_apply, Pi.sub_apply, polyXhat_val, polyb_val]
    at hx0u hx1u hx2u hx3u hx4u
  refine ⟨h5, fun h0 ↦ ⟨(hv 2).eq_zero_of_ne_one fun h2 ↦ ?_,
    (hv 3).eq_zero_of_ne_one fun h3 ↦ ?_⟩, fun h1 ↦ ⟨(hv 2).eq_zero_of_ne_one fun h2 ↦ ?_,
    (hv 4).eq_zero_of_ne_one fun h4 ↦ ?_⟩⟩
  · rw [h0] at hx0u; rw [h2] at hx2u; linarith
  · rw [h0] at hx0u; rw [h3] at hx3u; linarith
  · rw [h1] at hx1u; rw [h2] at hx2u; linarith
  · rw [h1] at hx1u; rw [h4] at hx4u; linarith

private lemma polyAlg2Weights_dot_le_of_theta {K : ℕ} {m : Type*} [Fintype m]
    (Dbar : Matrix (Fin K) m ℝ) {k : Fin K} (hk : k.1 ≠ 0) {v : m → ℝ}
    (hθ : alg2Theta Dbar k ⬝ᵥ v ≤ alg2Theta Dbar k ⬝ᵥ Dbar k) :
    alg2Weights Dbar k ⬝ᵥ v ≤ alg2Weights Dbar k ⬝ᵥ Dbar k := by
  rw [alg2Weights_def]; dsimp only
  simp only [hk, ↓reduceIte]
  split_ifs with hnorm
  · simp
  · have hc : 0 ≤ (‖WithLp.toLp 2 (alg2Theta Dbar k)‖)⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    simpa [dotProduct, Finset.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left hθ hc

private lemma polyTheta_apply {m : Type*} (D : Matrix (Fin 6) m ℝ) (k : Fin 6) (i : m) :
    alg2Theta D k i = ∑ ℓ : Fin 6, if ℓ.1 < k.1 then D ℓ i else 0 := by
  rw [alg2Theta_def]; dsimp only
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> rfl

private lemma polyBiclique_opt {D : Matrix (Fin 6) (Fin 6) ℝ}
    (h1 : D 1 = ![0, 0, 1, 0, 0, 0]) (h2 : D 2 = ![0, 0, 1, 1, 0, 0])
    (h3 : D 3 = ![0, 0, 0, 0, 1, 0]) (h4 : D 4 = ![0, 0, 1, 1, 1, 0])
    (h0 : D 0 3 = 0 ∧ D 0 4 = 0 ∧ D 0 5 = 0)
    (h5 : D 5 3 = 0 ∧ D 5 4 = 0 ∧ D 5 5 = 0) :
    IsBicliqueOptimal D 0.5 ![0, 0, 1, 0, 0, 0] ![0, 1, 1, 0, 1, 0] := by
  refine isBicliqueOptimal_iff.mpr ⟨isBicliqueFeasible_iff.mpr ⟨
    fun i ↦ by fin_cases i <;> simp [Optimization.isBinary_iff],
    fun k ↦ by fin_cases k <;> simp [Optimization.isBinary_iff],
    fun k i hDki ↦ by
      fin_cases k <;> dsimp only <;> fin_cases i <;> dsimp only <;>
        simp [h1, h2, h3, h4] at hDki ⊢,
    by norm_num [Fin.sum_univ_six]⟩, fun v' u' h' ↦ ?_⟩
  obtain ⟨hv', hu', hZero', hcard'⟩ := isBicliqueFeasible_iff.mp h'
  simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_six] at hcard'
  have huLe : ∀ k, u' k ≤ 1 := fun k ↦ (hu' k).le_one
  have hv0 : v' 0 = 0 := (hv' 0).eq_zero_of_ne_one fun h ↦ by
    have a1 := hZero' 1 0 (by simp [h1]); have a2 := hZero' 2 0 (by simp [h2])
    have a3 := hZero' 3 0 (by simp [h3]); have a4 := hZero' 4 0 (by simp [h4])
    linarith [huLe 0, huLe 5]
  have hv1 : v' 1 = 0 := (hv' 1).eq_zero_of_ne_one fun h ↦ by
    have a1 := hZero' 1 1 (by simp [h1]); have a2 := hZero' 2 1 (by simp [h2])
    have a3 := hZero' 3 1 (by simp [h3]); have a4 := hZero' 4 1 (by simp [h4])
    linarith [huLe 0, huLe 5]
  have hv3 : v' 3 = 0 := (hv' 3).eq_zero_of_ne_one fun h ↦ by
    have a0 := hZero' 0 3 h0.1; have a1 := hZero' 1 3 (by simp [h1])
    have a3 := hZero' 3 3 (by simp [h3]); have a5 := hZero' 5 3 h5.1
    linarith [huLe 2, huLe 4]
  have hv4 : v' 4 = 0 := (hv' 4).eq_zero_of_ne_one fun h ↦ by
    have a0 := hZero' 0 4 h0.2.1; have a1 := hZero' 1 4 (by simp [h1])
    have a2 := hZero' 2 4 (by simp [h2]); have a5 := hZero' 5 4 h5.2.1
    linarith [huLe 3, huLe 4]
  have hv5 : v' 5 = 0 := (hv' 5).eq_zero_of_ne_one fun h ↦ by
    have a0 := hZero' 0 5 h0.2.2; have a1 := hZero' 1 5 (by simp [h1])
    have a2 := hZero' 2 5 (by simp [h2]); have a3 := hZero' 3 5 (by simp [h3])
    linarith [huLe 4, huLe 5]
  norm_num [Fin.sum_univ_six, hv0, hv1, hv3, hv4, hv5]
  exact (hv' 2).le_one

private lemma isReducedMipFeasible_of_mqio' {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 M : ℝ} {v : m → ℝ} {u : kIdx → ℝ} {eps : kIdx → n → ℝ}
    (hM : M1 ≤ M) (hfeas : IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps)
    {k : kIdx} (huk : u k = 1) :
    IsReducedMipFeasible l A b (xhat k) τ M v (eps k) := by
  obtain ⟨hv, -, hAb, heps, -⟩ := isIOMipFeasible_iff.mp hfeas
  refine isReducedMipFeasible_iff.mpr ⟨hv, fun i ↦ ⟨(hAb i k).1, ?_⟩, ?_⟩
  · have hle := (hAb i k).2
    rcases (Optimization.isBinary_iff _).mp (hv i) with h0 | h1
    · rw [h0, sub_zero, mul_one] at hle ⊢; linarith
    · rw [h1, sub_self, mul_zero, add_zero] at hle ⊢; exact hle
  · have hk := heps k; rw [huk, sub_self, mul_zero, add_zero] at hk; exact hk

private def tieV01 : Fin 6 → ℝ := ![1, 1, 0, 0, 0, 0]
private def tieV0 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
private def tieV1 : Fin 6 → ℝ := ![0, 1, 0, 0, 0, 0]
private def tieVZ : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 0]
private def tieV2 : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 0]
private def tieV23 : Fin 6 → ℝ := ![0, 0, 1, 1, 0, 0]
private def tieV4 : Fin 6 → ℝ := ![0, 0, 0, 0, 1, 0]
private def tieV234 : Fin 6 → ℝ := ![0, 0, 1, 1, 1, 0]
private def tieRow0 : Fin 4 → Fin 6 → ℝ := ![tieV01, tieV0, tieV1, tieVZ]
private def tieDbar : Fin 4 → Matrix (Fin 6) (Fin 6) ℝ :=
  fun s ↦ Matrix.of ![tieRow0 s, tieV2, tieV23, tieV4, tieV234, tieRow0 s]
private def tieBarV : Fin 4 → Fin 6 → ℝ := fun _ ↦ tieV2
private def tieBarU : Fin 4 → Fin 6 → ℝ := fun _ ↦ ![0, 1, 1, 0, 1, 0]

private lemma tieMqioAux (v' u' : Fin 6 → ℝ) (eps' : Fin 6 → Fin 3 → ℝ)
    (h' : IsIOMipFeasible ⊤ polyA polyb polyXhat 0.5 0.5 21 20 v' u' eps') :
    ∑ i : Fin 6, v' i ≤ ∑ i : Fin 6, tieV01 i ∧
      (∑ i : Fin 6, v' i = ∑ i : Fin 6, tieV01 i → v' = tieV01) := by
  obtain ⟨hv', hu', -, -, hcard'⟩ := isIOMipFeasible_iff.mp h'
  simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_six] at hcard'
  have hsum01 : ∑ i : Fin 6, tieV01 i = 2 := by norm_num [tieV01, Fin.sum_univ_six]
  have hvLe : ∀ i, v' i ≤ 1 := fun i ↦ (hv' i).le_one
  have hsumLe1 : ∀ a : Fin 6, (∀ i, i ≠ a → v' i = 0) →
      ∑ i : Fin 6, v' i ≤ 2 ∧ (∑ i : Fin 6, v' i = 2 → v' = tieV01) := fun a ha ↦ by
    have hs : ∑ i : Fin 6, v' i ≤ 1 := by
      rw [← Finset.sum_erase_add Finset.univ (fun i ↦ v' i) (Finset.mem_univ a)]
      have hzero : ∑ i ∈ Finset.univ.erase a, v' i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ ha i (Finset.ne_of_mem_erase hi)
      rw [hzero, zero_add]; exact hvLe a
    exact ⟨by linarith, fun hEq ↦ by linarith⟩
  rw [hsum01]
  by_cases h1 : u' 1 = 1
  · have hz := polyK1_zeros (isReducedMipFeasible_of_mqio' le_rfl h' h1)
    refine hsumLe1 2 fun i hi ↦ ?_
    fin_cases i <;> dsimp only at hi ⊢
    · exact hz.1
    · exact hz.2.1
    · exact absurd rfl hi
    · exact hz.2.2.1
    · exact hz.2.2.2.1
    · exact hz.2.2.2.2
  · by_cases h3 : u' 3 = 1
    · have hz := polyK3_zeros (isReducedMipFeasible_of_mqio' le_rfl h' h3)
      refine hsumLe1 4 fun i hi ↦ ?_
      fin_cases i <;> dsimp only at hi ⊢
      · exact hz.1
      · exact hz.2.1
      · exact hz.2.2.1
      · exact hz.2.2.2.1
      · exact absurd rfl hi
      · exact hz.2.2.2.2
    · have hu1 : u' 1 = 0 := (hu' 1).eq_zero_of_ne_one h1
      have hu3 : u' 3 = 0 := (hu' 3).eq_zero_of_ne_one h3
      have hu05 : u' 0 = 1 ∨ u' 5 = 1 := by
        by_contra hn; push Not at hn
        have hu0 := (hu' 0).eq_zero_of_ne_one hn.1
        have hu5 := (hu' 5).eq_zero_of_ne_one hn.2
        linarith [(hu' 2).le_one, (hu' 4).le_one]
      have hz05 : v' 2 = 0 ∧ v' 3 = 0 ∧ v' 4 = 0 ∧ v' 5 = 0 := by
        rcases hu05 with h0 | h5
        · exact polyK05_zeros (Or.inl rfl) (isReducedMipFeasible_of_mqio' le_rfl h' h0)
        · exact polyK05_zeros (Or.inr rfl) (isReducedMipFeasible_of_mqio' le_rfl h' h5)
      rw [Fin.sum_univ_six, hz05.1, hz05.2.1, hz05.2.2.1, hz05.2.2.2]
      refine ⟨by linarith [hvLe 0, hvLe 1], fun hEq ↦ ?_⟩
      have hv01_eq : v' 0 = 1 ∧ v' 1 = 1 :=
        ⟨by linarith [hvLe 0, hvLe 1], by linarith [hvLe 0, hvLe 1]⟩
      ext i; fin_cases i <;>
        simp [tieV01, hv01_eq.1, hv01_eq.2, hz05.1, hz05.2.1, hz05.2.2.1, hz05.2.2.2]

private lemma tieSeed (t : Fin 4) : alg2SeedSupport (tieDbar t) (by norm_num) =
    match t with | 0 => {0, 1} | 1 => {0} | 2 => {1} | 3 => ∅ := by
  have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by fin_cases t <;> simp
  rcases ht4 with rfl | rfl | rfl | rfl <;> ext i <;> fin_cases i <;>
    simp [tieDbar, tieRow0, tieV01, tieV0, tieV1, tieVZ]

private lemma tieStep (s : Fin 4) : IsAlg2Step ⊤ polyA polyb polyXhat 0.5 21 0.5
    (alg2Cuts (by norm_num) tieDbar s.1) (tieDbar s) (tieBarV s) (tieBarU s) := by
  have hk05_red : ∀ {k : Fin 6} {v : Fin 6 → ℝ}, k = 0 ∨ k = 5 →
      (∀ i, Optimization.IsBinary (v i)) → v 2 = 0 → v 3 = 0 → v 4 = 0 → v 5 = 0 →
      IsReducedMipFeasible ⊤ polyA polyb (polyXhat k) 0.5 21 v 0 := fun hk hv h2 h3 h4 h5 ↦
    isReducedMipFeasible_iff.mpr ⟨hv, fun i ↦ by
      rcases hk with rfl | rfl <;> fin_cases i <;>
        norm_num [polyA_mulVec_apply, polyb, polyXhat, h2, h3, h4, h5] <;>
        linarith [(hv 0).le_one, (hv 1).le_one],
      by rw [PiLp.norm_eq_ciSup]; simp; norm_num⟩
  have hk1_red : IsReducedMipFeasible ⊤ polyA polyb (polyXhat 1) 0.5 21 tieV2 0 :=
    isReducedMipFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [tieV2, Optimization.isBinary_iff],
      fun i ↦ by fin_cases i <;> norm_num [polyA_mulVec_apply, polyb, polyXhat, tieV2],
      by rw [PiLp.norm_eq_ciSup]; simp; norm_num⟩
  have hk2_red : IsReducedMipFeasible ⊤ polyA polyb (polyXhat 2) 0.5 21 tieV23 0 :=
    isReducedMipFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [tieV23, Optimization.isBinary_iff],
      fun i ↦ by fin_cases i <;> norm_num [polyA_mulVec_apply, polyb, polyXhat, tieV23],
      by rw [PiLp.norm_eq_ciSup]; simp; norm_num⟩
  have hk3_red : IsReducedMipFeasible ⊤ polyA polyb (polyXhat 3) 0.5 21 tieV4 0 :=
    isReducedMipFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [tieV4, Optimization.isBinary_iff],
      fun i ↦ by fin_cases i <;> norm_num [polyA_mulVec_apply, polyb, polyXhat, tieV4],
      by rw [PiLp.norm_eq_ciSup]; simp; norm_num⟩
  have hk4_red :
      IsReducedMipFeasible ⊤ polyA polyb (polyXhat 4) 0.5 21 tieV234 ![-0.5, -0.5, -0.5] :=
    isReducedMipFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [tieV234, Optimization.isBinary_iff],
      fun i ↦ by fin_cases i <;> norm_num [polyA_mulVec_apply, polyb, polyXhat, tieV234],
      by rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun j ↦ ?_; fin_cases j <;> norm_num⟩
  have hrow0Bin : ∀ (r : Fin 4) (i : Fin 6), Optimization.IsBinary (tieRow0 r i) := fun r i ↦ by
    fin_cases r <;> fin_cases i <;>
      simp [tieRow0, tieV01, tieV0, tieV1, tieVZ, Optimization.isBinary_iff]
  have hrow0Zeros : ∀ r : Fin 4,
      tieRow0 r 2 = 0 ∧ tieRow0 r 3 = 0 ∧ tieRow0 r 4 = 0 ∧ tieRow0 r 5 = 0 := fun r ↦ by
    fin_cases r <;> simp [tieRow0, tieV01, tieV0, tieV1, tieVZ]
  refine isAlg2Step_iff.mpr ⟨fun k ↦ ?_, ?_⟩
  · have hcut234 : ∀ (v : Fin 6 → ℝ), v 0 = 0 → v 1 = 0 →
        IsAlg2CutSatisfying (alg2Cuts (by norm_num) tieDbar s.1) v := fun v hv0 hv1 ↦ by
      rw [isAlg2CutSatisfying_iff]; intro G hG
      obtain ⟨t, hts, rfl⟩ := mem_alg2Cuts_iff.mp hG
      rw [tieSeed t]
      have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by fin_cases t <;> simp
      have ht3 : t.1 < 3 := lt_of_lt_of_le hts (Nat.le_sub_one_of_lt s.isLt)
      rcases ht4 with rfl | rfl | rfl | rfl
      · norm_num [hv0, hv1]
      · norm_num [hv0]
      · norm_num [hv1]
      · exact False.elim (by omega)
    have hrowCut : IsAlg2CutSatisfying (alg2Cuts (by norm_num) tieDbar s.1) (tieRow0 s) := by
      rw [isAlg2CutSatisfying_iff]; intro G hG
      obtain ⟨t, hts, rfl⟩ := mem_alg2Cuts_iff.mp hG; rw [tieSeed t]
      have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
      have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by fin_cases t <;> simp
      rcases hs4 with rfl | rfl | rfl | rfl <;> rcases ht4 with rfl | rfl | rfl | rfl <;>
        first | exact False.elim (by omega) | norm_num [tieRow0, tieV01, tieV0, tieV1, tieVZ]
    have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
    rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨0, hk05_red (Or.inl rfl) (hrow0Bin s) (hrow0Zeros s).1 (hrow0Zeros s).2.1
        (hrow0Zeros s).2.2.1 (hrow0Zeros s).2.2.2⟩, hrowCut, fun v ⟨eps, hred⟩ hcut ↦ ?_⟩
      have hw : alg2Weights (tieDbar s) 0 = fun _ ↦ 1 := by rw [alg2Weights_def]; simp
      have hz := polyK05_zeros (Or.inl rfl) hred
      have hvBin := (isReducedMipFeasible_iff.mp hred).1
      rw [hw]; simp only [dotProduct, one_mul, Fin.sum_univ_six, hz.1, hz.2.1, hz.2.2.1,
        hz.2.2.2, add_zero]
      have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
      rcases hs4 with rfl | rfl | rfl | rfl
      · norm_num [tieDbar, tieRow0, tieV01]; linarith [(hvBin 0).le_one, (hvBin 1).le_one]
      · have hc := (isAlg2CutSatisfying_iff.mp hcut) _ (mem_alg2Cuts_iff.mpr ⟨0, by norm_num, rfl⟩)
        rw [tieSeed 0] at hc; norm_num at hc
        norm_num [tieDbar, tieRow0, tieV0]; linarith
      · have hc := (isAlg2CutSatisfying_iff.mp hcut) _ (mem_alg2Cuts_iff.mpr ⟨0, by norm_num, rfl⟩)
        rw [tieSeed 0] at hc; norm_num at hc
        norm_num [tieDbar, tieRow0, tieV1]; linarith
      · have hc1 := (isAlg2CutSatisfying_iff.mp hcut) _
          (mem_alg2Cuts_iff.mpr ⟨1, by norm_num, rfl⟩)
        have hc2 := (isAlg2CutSatisfying_iff.mp hcut) _
          (mem_alg2Cuts_iff.mpr ⟨2, by norm_num, rfl⟩)
        rw [tieSeed 1] at hc1; rw [tieSeed 2] at hc2
        norm_num [tieDbar, tieRow0, tieVZ] at hc1 hc2 ⊢; linarith
    · refine ⟨⟨0, by simpa [tieDbar] using hk1_red⟩, hcut234 _ rfl rfl,
        fun v ⟨eps, hred⟩ _ ↦ ?_⟩
      refine polyAlg2Weights_dot_le_of_theta (tieDbar s) (by norm_num) ?_
      have hz := polyK1_zeros hred
      simp only [dotProduct, polyTheta_apply, Fin.sum_univ_six]
      have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
      rcases hs4 with rfl | rfl | rfl | rfl <;>
        norm_num [tieDbar, tieRow0, tieV01, tieV0, tieV1, tieVZ, tieV2, hz.1, hz.2.1, hz.2.2.1,
          hz.2.2.2.1, hz.2.2.2.2]
    · refine ⟨⟨0, by simpa [tieDbar] using hk2_red⟩, hcut234 _ rfl rfl,
        fun v ⟨eps, hred⟩ _ ↦ ?_⟩
      refine polyAlg2Weights_dot_le_of_theta (tieDbar s) (by norm_num) ?_
      have hz := polyK2_zeros hred
      have hv2 : v 2 ≤ 1 := ((isReducedMipFeasible_iff.mp hred).1 2).le_one
      simp only [dotProduct, polyTheta_apply, Fin.sum_univ_six]
      have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
      rcases hs4 with rfl | rfl | rfl | rfl <;>
        norm_num [tieDbar, tieRow0, tieV01, tieV0, tieV1, tieVZ, tieV2, tieV23, hz.1, hz.2.1,
          hz.2.2.1, hz.2.2.2] <;> linarith
    · refine ⟨⟨0, by simpa [tieDbar] using hk3_red⟩, hcut234 _ rfl rfl,
        fun v ⟨eps, hred⟩ _ ↦ ?_⟩
      refine polyAlg2Weights_dot_le_of_theta (tieDbar s) (by norm_num) ?_
      have hz := polyK3_zeros hred
      simp only [dotProduct, polyTheta_apply, Fin.sum_univ_six]
      have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
      rcases hs4 with rfl | rfl | rfl | rfl <;>
        norm_num [tieDbar, tieRow0, tieV01, tieV0, tieV1, tieVZ, tieV2, tieV23, tieV4, hz.1,
          hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
    · refine ⟨⟨![-0.5, -0.5, -0.5], by simpa [tieDbar] using hk4_red⟩, hcut234 _ rfl rfl,
        fun v ⟨eps, hred⟩ _ ↦ ?_⟩
      refine polyAlg2Weights_dot_le_of_theta (tieDbar s) (by norm_num) ?_
      have h4 := polyK4_rules hred
      have hvBin := (isReducedMipFeasible_iff.mp hred).1
      have hcore : v 0 + v 1 + 2 * v 2 + v 3 + v 4 ≤ 4 := by
        rcases (Optimization.isBinary_iff _).mp (hvBin 0) with h0 | h0
        · rcases (Optimization.isBinary_iff _).mp (hvBin 1) with h1 | h1
          · linarith [(hvBin 2).le_one, (hvBin 3).le_one, (hvBin 4).le_one]
          · have hr := h4.2.2 h1; linarith [(hvBin 3).le_one]
        · have hr := h4.2.1 h0; linarith [(hvBin 1).le_one, (hvBin 4).le_one]
      simp only [dotProduct, polyTheta_apply, Fin.sum_univ_six]
      have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
      rcases hs4 with rfl | rfl | rfl | rfl <;>
        norm_num [tieDbar, tieRow0, tieV01, tieV0, tieV1, tieVZ, tieV2, tieV23, tieV4, tieV234,
          h4.1] <;> linarith [(hvBin 0).nonneg, (hvBin 1).nonneg]
    · refine ⟨⟨0, hk05_red (Or.inr rfl) (hrow0Bin s) (hrow0Zeros s).1 (hrow0Zeros s).2.1
        (hrow0Zeros s).2.2.1 (hrow0Zeros s).2.2.2⟩, hrowCut, fun v ⟨eps, hred⟩ _ ↦ ?_⟩
      refine polyAlg2Weights_dot_le_of_theta (tieDbar s) (by norm_num) ?_
      have hz := polyK05_zeros (Or.inr rfl) hred
      have hvBin := (isReducedMipFeasible_iff.mp hred).1
      simp only [dotProduct, polyTheta_apply, Fin.sum_univ_six]
      have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
      rcases hs4 with rfl | rfl | rfl | rfl <;>
        norm_num [tieDbar, tieRow0, tieV01, tieV0, tieV1, tieVZ, tieV2, tieV23, tieV4, tieV234,
          hz.1, hz.2.1, hz.2.2.1, hz.2.2.2] <;> linarith [(hvBin 0).le_one, (hvBin 1).le_one]
  · exact polyBiclique_opt (by ext i; fin_cases i <;> simp [tieDbar, tieV2])
      (by ext i; fin_cases i <;> simp [tieDbar, tieV23])
      (by ext i; fin_cases i <;> simp [tieDbar, tieV4])
      (by ext i; fin_cases i <;> simp [tieDbar, tieV234])
      ⟨by simp [tieDbar, (hrow0Zeros s).2.1], by simp [tieDbar, (hrow0Zeros s).2.2.1],
        by simp [tieDbar, (hrow0Zeros s).2.2.2]⟩
      ⟨by simp [tieDbar, (hrow0Zeros s).2.1], by simp [tieDbar, (hrow0Zeros s).2.2.1],
        by simp [tieDbar, (hrow0Zeros s).2.2.2]⟩

/-- Counterexample refuting exactness of literal Algorithm 2 (`alg:Dbar-alg_Exact`,
`prop:exactness2` at `main.tex:1066–1068, 1846–1852`) under zero-weight tie-breaking for
`k ≥ 2`: on a regular `Fin 6 × Fin 3` polytope (`K = 6, τ = 0.5, θ = 0.5, l = ⊤`),
`v^* = {0, 1}` is the unique optimal `MQIO` support (`u^* 0 = 1`, `z^* = 2`), yet a maximal
literal `Alg2Run` terminates in `4` iterations with `z^{Alg} = 1 < 2 = z^*` via zero-weight
tie-breaking at `k = 1, 2, 3` forcing `{2, 3, 4}` at `k = 4`. -/
theorem prop_exactness2_tiebreak_counterexample :
    ∃ (A : Matrix (Fin 6) (Fin 3) ℝ) (b : Fin 6 → ℝ) (xhat : Fin 6 → Fin 3 → ℝ)
      (τ θ M1 M2 M : ℝ) (vStar : Fin 6 → ℝ) (uStar : Fin 6 → ℝ) (epsStar : Fin 6 → Fin 3 → ℝ)
      (run : Alg2Run ⊤ A b xhat τ M θ),
      0 < θ ∧ IsRegularForwardLP ⊤ A b ∧ IsValidBigM1 A b M1 ∧
      IsValidBigM2 ⊤ A b xhat τ M2 ∧ M1 ≤ M ∧
      IsMQIOOptimal ⊤ A b xhat τ θ M1 M2 vStar uStar epsStar ∧ uStar 0 = 1 ∧
      (∀ v' u' eps', IsIOMipFeasible ⊤ A b xhat τ θ M1 M2 v' u' eps' →
        ∑ i : Fin 6, v' i = ∑ i : Fin 6, vStar i → v' = vStar) ∧
      run.IsMaximal ∧
      run.zAlg < (Finset.univ.filter fun i ↦ vStar i = 1).card ∧
      run.zAlg = 1 ∧ (Finset.univ.filter fun i ↦ vStar i = 1).card = 2 := by
  have hM1 : IsValidBigM1 polyA polyb 21 :=
    isValidBigM1_iff.mpr ⟨by norm_num, fun x hx i ↦ by
      obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ := polyA_bounds hx
      fin_cases i <;> norm_num [polyA_mulVec_apply, polyb] <;> linarith⟩
  have hM2 : IsValidBigM2 ⊤ polyA polyb polyXhat 0.5 20 :=
    isValidBigM2_iff.mpr ⟨by norm_num, fun x hx k ↦ by
      obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ := polyA_bounds hx
      rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun j ↦ ?_
      fin_cases k <;> fin_cases j <;> simp [polyXhat, Real.norm_eq_abs, abs_le] <;>
        constructor <;> linarith⟩
  let uStar : Fin 6 → ℝ := ![1, 0, 0, 0, 1, 1]
  let epsStar : Fin 6 → Fin 3 → ℝ :=
    ![0, ![7, 10, -9.5], ![6, 7, -7], ![2, 7, -5], ![0.5, 0.5, 0.5], 0]
  have hfeasStar : IsIOMipFeasible ⊤ polyA polyb polyXhat 0.5 0.5 21 20 tieV01 uStar epsStar :=
    isIOMipFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [tieV01, Optimization.isBinary_iff],
      fun k ↦ by fin_cases k <;> simp [uStar, Optimization.isBinary_iff],
      fun i k ↦ by
        fin_cases k <;> fin_cases i <;>
          norm_num [polyA_mulVec_apply, polyb, polyXhat, epsStar, tieV01],
      fun k ↦ by
        fin_cases k <;> rw [PiLp.norm_eq_ciSup] <;>
          exact ciSup_le fun j ↦ by
            fin_cases j <;> norm_num [epsStar, uStar],
      by norm_num [uStar, Fin.sum_univ_six]⟩
  have hopt : IsMQIOOptimal ⊤ polyA polyb polyXhat 0.5 0.5 21 20 tieV01 uStar epsStar :=
    isMQIOOptimal_iff.mpr ⟨hfeasStar, fun v' u' eps' h' ↦ (tieMqioAux v' u' eps' h').1⟩
  have hst : ∀ t : ℕ, (alg2StepState (by norm_num : 0 < 4) tieBarV t).1 = 1 := fun t ↦ by
    induction t with
    | zero =>
      rw [alg2StepState_zero]; dsimp only
      have : (@Finset.filter (Fin 6) (fun i ↦ tieBarV ⟨0, by norm_num⟩ i = 1)
          (Classical.decPred _) Finset.univ) = ({2} : Finset (Fin 6)) := by
        ext i
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
        fin_cases i <;> norm_num [tieBarV, tieV2]
      rw [this]; simp
    | succ t ih =>
      rw [alg2StepState_succ]; dsimp only
      split_ifs with ht hlt
      · have : (@Finset.filter (Fin 6) (fun i ↦ tieBarV ⟨t + 1, ht⟩ i = 1)
            (Classical.decPred _) Finset.univ) = ({2} : Finset (Fin 6)) := by
          ext i
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
          fin_cases i <;> norm_num [tieBarV, tieV2]
        rw [this]; simp
      · exact ih
      · exact ih
  let run : Alg2Run ⊤ polyA polyb polyXhat 0.5 21 0.5 :=
    { len := 4, len_pos := by norm_num, dbar := tieDbar, barV := tieBarV, barU := tieBarU
      step_ok := tieStep
      while_ok := fun s hs ↦ by
        have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
        rw [hst s.1, tieSeed s]
        rcases hs4 with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact False.elim (by omega) }
  have hzAlg1 : run.zAlg = 1 := by rw [alg2Run_zAlg_def]; exact hst 3
  have hmax : run.IsMaximal := by
    rw [alg2Run_isMaximal_def]; left; rw [hzAlg1]
    have hs3 := tieSeed 3
    dsimp only at hs3
    change (alg2SeedSupport (tieDbar 3) (by norm_num)).card < 1
    rw [hs3]; norm_num
  have hvCard : (Finset.univ.filter fun i ↦ tieV01 i = 1).card = 2 := by
    have : (Finset.univ.filter fun i ↦ tieV01 i = 1) = ({0, 1} : Finset (Fin 6)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases i <;> norm_num [tieV01]
    rw [this]; simp
  refine ⟨polyA, polyb, polyXhat, 0.5, 0.5, 21, 20, 21, tieV01, uStar, epsStar, run, by norm_num,
    polyA_isRegular, hM1, hM2, le_rfl, hopt, by simp [uStar], fun v' u' eps' h' hEq ↦
      (tieMqioAux v' u' eps' h').2 hEq, hmax, by rw [hzAlg1, hvCard]; norm_num, hzAlg1, hvCard⟩

end Fin6Counterexample

end Papers.arxiv_1908_02376
