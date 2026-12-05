/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
César A. Uribe, Hoi-To Wai, and Mahnoosh Alizadeh, "Resilient Distributed Optimization Algorithms
for Resource Allocation", arXiv:1904.02638v2, https://arxiv.org/abs/1904.02638v2. Original paper
copyright (c) 2019 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1904_02638.ResourceAlloc

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Attack Model, Conservative Robust Formulation, and Resilient Primal-Dual Analysis

Formalization of Section 3 (Lemma 1, Eq. (P')), Section 4 (Algorithm 3, Lemma 2), Section 4.1
(Theorem 1), and Appendices A, C, D of Uribe, Wai, and Alizadeh, "Resilient Distributed
Optimization Algorithms for Resource Allocation" (`arXiv:1904.02638v2`, `cdc_final_arxiv.tex`):

1. **Attack model and conservative robust optimization** (Eqs. (9)–(12), Assumption H1, Lemma 1):
   `byzantineSignal`, `honestSet`, `IsRobustFeasibleAlloc`, `conservativeMargin`,
   `conservativeConstraint`, `IsConservativeFeasibleAlloc`, and
   `conservativeFeasible_subset_robustFeasible` (plus the sharper `(|A|/N)^2 * (1/2) * L * R^2`
   intermediate bound and the `L_t`-Lipschitz smooth descent step).
2. **Modified regularized Lagrangian and primal-dual operator** (Eq. (13), Eq. (P'), Eq. (24)):
   `honestScaledAvg`, `modRegLagrangian`, `modRegGradTheta`, `modRegGradLambda`,
   `modPddraOp` on `PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d))` and
   `EuclideanSpace ℝ (Fin T)`, partial Fréchet derivatives, `(υ / |H|)`-strong convexity in
   primal variables and `υ`-strong concavity in dual variables, `(υ / |H|)`-strong monotonicity
   of `modPddraOp`, and unique saddle-point existence.
3. **Resilient PD-DRA (Algorithm 3) and perturbation analysis** (Eqs. (19)–(23), Lemma 2):
   exact primal-dual gradient discrepancy `primalPerturb`, `dualPerturb`,
   `resilientPrimalStep`, `resilientDualStep`, `resilientStep`, `resilientIter`,
   equivalence of `resilientStep` with a perturbed Hilbert metric projection of `modPddraOp`,
   and norm bounds `norm_primalPerturb_le` (`≤ (|H| / N) * (λ̄ * L * T / √|H|) * ‖θ̂ - θ̄‖`,
   implying the paper's `λ̄ * L * T * ‖θ̂ - θ̄‖`) and `norm_dualPerturb_le`
   (`≤ (|H| / N) * B * √T * ‖θ̂ - θ̄‖`, implying `B * T * ‖θ̂ - θ̄‖`).
4. **Main convergence theorem (Theorem 1, Eqs. (25)–(26)):**
   one-step contraction `thm1_resilient_pddra_one_step`, finite-horizon bound
   `thm1_resilient_pddra_finite_horizon`, asymptotic neighborhood convergence
   `thm1_resilient_pddra_limsup`, and single-honest-agent (`|H| = 1`) specialization
   `thm1_resilient_pddra_card_one` recovering the exact `μ = υ` constants of Theorem 1.

## Main declarations

- `Papers.arxiv_1904_02638.honestSet`, `byzantineSignal`, `IsRobustFeasibleAlloc`,
  `conservativeMargin`, `conservativeConstraint`, `IsConservativeFeasibleAlloc`,
  `conservativeFeasible_subset_robustFeasible`.
- `Papers.arxiv_1904_02638.honestScaledAvg`, `modRegLagrangian`,
  `modRegGradTheta`, `modRegGradLambda`, `modPddraOp`,
  `hasFDerivAt_modRegLagrangian_primal`, `hasFDerivAt_modRegLagrangian_dual`,
  `strongConvexOn_modRegLagrangian_primal`, `strongConvexOn_modRegLagrangian_dual`,
  `isStronglyMonotoneOperatorOn_modPddraOp`, `existsUnique_saddlePoint_modRegLagrangian`.
- `Papers.arxiv_1904_02638.primalPerturb`, `dualPerturb`,
  `resilientPrimalStep`, `resilientDualStep`, `resilientStep`, `resilientIter`,
  `resilientStep_eq_metricProj`, `norm_primalPerturb_le`, `norm_dualPerturb_le`,
  `totalPerturbSq_le`.
- `Papers.arxiv_1904_02638.thm1_resilient_pddra_one_step`,
  `thm1_resilient_pddra_finite_horizon`, `thm1_resilient_pddra_limsup`,
  `thm1_resilient_pddra_card_one`.

## Source correspondence

From `cdc_final_arxiv.tex` (`arXiv:1904.02638v2`):

- Section 3 (Eqs. (9)–(11), Assumption H1):
  `honestSet`, `byzantineSignal`, `IsRobustFeasibleAlloc`, `conservativeMargin`,
  `conservativeConstraint`, `IsConservativeFeasibleAlloc`.
- Lemma 1 (Eq. (12)) & Appendix A (Eqs. (27)–(29)):
  `conservativeFeasible_subset_robustFeasible`.
- Eq. (13) & Eq. (P'): `honestScaledAvg`, `modRegLagrangian`, `modRegGradTheta`,
  `modRegGradLambda`, `modPddraOp`, `existsUnique_saddlePoint_modRegLagrangian`.
- Algorithm 3, Lemma 2 (Eqs. (19)–(23)) & Appendix C (Eqs. (35)–(38)):
  `primalPerturb`, `dualPerturb`, `resilientPrimalStep`, `resilientDualStep`,
  `resilientStep`, `resilientIter`, `resilientStep_eq_metricProj`, `norm_primalPerturb_le`,
  `norm_dualPerturb_le`, `totalPerturbSq_le`.
- Theorem 1 (Eqs. (24)–(26)) & Appendix D (Eqs. (39)–(40)): `thm1_resilient_pddra_one_step`,
  `thm1_resilient_pddra_finite_horizon`, `thm1_resilient_pddra_limsup`,
  `thm1_resilient_pddra_card_one`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `ErrataWitnesses.lean` for:
- the primal step-size scaling `1 / |H|` vs `1 / N` and evaluation argument `(|H| / N) * θ̂` in
  Eq. (19), Algorithm 3 Step 3(c), and Appendix C (Eq. (35));
- the strong-monotonicity modulus `υ / |H|` vs `υ` in Theorem 1 (Eqs. (25)–(26)) when `|H| ≥ 2`.
-/

public section

open Filter Set
open scoped InnerProductSpace

namespace Papers.arxiv_1904_02638

section AttackAndConservativeModel

/-- Set of trustworthy (honest) agents `H = [N] \ A` complementary to compromised uplinks `A`. -/
@[expose] def honestSet {N : ℕ} (A : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ \ A

/-- Definitional unfolding of `honestSet`. -/
lemma honestSet_def {N : ℕ} (A : Finset (Fin N)) : honestSet A = Finset.univ \ A :=
  rfl

/-- Membership characterization for `honestSet`. -/
@[simp, grind =]
lemma mem_honestSet_iff {N : ℕ} {A : Finset (Fin N)} {i : Fin N} :
    i ∈ honestSet A ↔ i ∉ A := by
  simp [honestSet]

/-- Cardinality partition `|(honestSet A)| + |A| = N`. -/
lemma card_honestSet_add_card {N : ℕ} (A : Finset (Fin N)) :
    (honestSet A).card + A.card = N := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  simpa only [honestSet, Finset.card_univ, Fintype.card_fin] using h1

/-- Byzantine uplink observation `\eqref{eq:signals}`: equals `θ i` for `i ∉ A` and adversarial
message `b i` for `i ∈ A`. -/
@[expose] def byzantineSignal {N d : ℕ} (A : Finset (Fin N))
    (θ b : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  by classical exact if i ∈ A then b i else θ i

/-- On honest channels (`i ∈ honestSet A`), `byzantineSignal` transmits `θ i` faithfully. -/
@[simp]
lemma byzantineSignal_of_mem_honestSet {N d : ℕ} {A : Finset (Fin N)}
    (θ b : Fin N → EuclideanSpace ℝ (Fin d)) {i : Fin N} (hi : i ∈ honestSet A) :
    byzantineSignal A θ b i = θ i := by
  classical
  have hna : i ∉ A := mem_honestSet_iff.mp hi
  simp [byzantineSignal, hna]

/-- On compromised channels (`i ∈ A`), `byzantineSignal` transmits `b i`. -/
@[simp]
lemma byzantineSignal_of_mem_attacked {N d : ℕ} {A : Finset (Fin N)}
    (θ b : Fin N → EuclideanSpace ℝ (Fin d)) {i : Fin N} (hi : i ∈ A) :
    byzantineSignal A θ b i = b i := by
  classical
  simp [byzantineSignal, hi]

/-- Worst-case robust feasibility `\eqref{eq:robust}` for honest-agent allocations
`θH : {i : Fin N // i ∈ honestSet A} → EuclideanSpace ℝ (Fin d)`: `θH i ∈ C i` for every honest
agent, and for every adversarial choice `θA j ∈ C j` (`j ∈ A`), the combined resource average
satisfies `g t ((1 / N) • (∑ i ∈ H, θH i + ∑ j ∈ A, θA j)) ≤ 0` for all `t`. -/
@[expose] def IsRobustFeasibleAlloc {N d T : ℕ} (A : Finset (Fin N))
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i : {i : Fin N // i ∈ honestSet A}, θH i ∈ C i.val) ∧
    ∀ θA : Fin N → EuclideanSpace ℝ (Fin d), (∀ j ∈ A, θA j ∈ C j) →
      ∀ t : Fin T,
        g t ((1 / (N : ℝ)) •
          ((∑ i : {i : Fin N // i ∈ honestSet A}, θH i) + ∑ j ∈ A, θA j)) ≤ 0

/-- Conservative margin `c = (|A| / N) * (R * B + (1 / 2) * L * R ^ 2)` in `\overline{g}_t`. -/
@[expose] noncomputable def conservativeMargin {N : ℕ} (A : Finset (Fin N)) (R B L : ℝ) : ℝ :=
  ((A.card : ℝ) / (N : ℝ)) * (R * B + (1 / 2) * L * R ^ 2)

/-- Definitional unfolding of `conservativeMargin`. -/
lemma conservativeMargin_def {N : ℕ} (A : Finset (Fin N)) (R B L : ℝ) :
    conservativeMargin A R B L = ((A.card : ℝ) / (N : ℝ)) * (R * B + (1 / 2) * L * R ^ 2) :=
  rfl

/-- Conservative constraint function `\overline{g}_t(θ) = g_t(θ) + conservativeMargin A R B L`. -/
@[expose] noncomputable def conservativeConstraint {N d : ℕ} (A : Finset (Fin N))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (R B L : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  g x + conservativeMargin A R B L

/-- Definitional unfolding of `conservativeConstraint`. -/
lemma conservativeConstraint_def {N d : ℕ} (A : Finset (Fin N))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (R B L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    conservativeConstraint A g R B L x = g x + conservativeMargin A R B L :=
  rfl

/-- Adding the constant `conservativeMargin` preserves Fréchet derivatives. -/
theorem hasFDerivAt_conservativeConstraint {N d : ℕ} (A : Finset (Fin N))
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hg : HasFDerivAt g (innerSL ℝ (gradG x)) x) (R B L : ℝ) :
    HasFDerivAt (conservativeConstraint A g R B L) (innerSL ℝ (gradG x)) x :=
  hg.add_const (conservativeMargin A R B L)

/-- Adding the constant `conservativeMargin` preserves convexity. -/
theorem convexOn_conservativeConstraint {N d : ℕ} (A : Finset (Fin N))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ConvexOn ℝ univ g) (R B L : ℝ) :
    ConvexOn ℝ univ (conservativeConstraint A g R B L) :=
  hg.add (convexOn_const _ convex_univ)

/-- Scaled honest sum `(1 / N) • ∑ i ∈ H, θH i` appearing as the argument of `\overline{g}_t` in
`\eqref{eq:reformulate_s}` and `\eqref{eq:pdp}`. -/
@[expose] noncomputable def honestScaledAvg {N d : ℕ} (H : Finset (Fin N))
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ i : {i : Fin N // i ∈ H}, θH i

/-- Definitional unfolding of `honestScaledAvg`. -/
lemma honestScaledAvg_def {N d : ℕ} (H : Finset (Fin N))
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d))) :
    honestScaledAvg H θH = (1 / (N : ℝ)) • ∑ i : {i : Fin N // i ∈ H}, θH i :=
  rfl

/-- Continuous linear map form of `honestScaledAvg`. -/
@[expose] noncomputable def honestScaledAvgCLM {N d : ℕ} (H : Finset (Fin N)) :
    PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ i : {i : Fin N // i ∈ H},
    PiLp.proj 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) i

/-- Evaluation of `honestScaledAvgCLM` coincides with `honestScaledAvg`. -/
@[simp, grind =]
lemma honestScaledAvgCLM_apply {N d : ℕ} (H : Finset (Fin N))
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d))) :
    honestScaledAvgCLM H θH = honestScaledAvg H θH := by
  simp [honestScaledAvgCLM, honestScaledAvg_def, PiLp.proj_apply]

/-- Feasibility for the conservative approximation `\eqref{eq:reformulate_s}`. -/
@[expose] def IsConservativeFeasibleAlloc {N d T : ℕ} (A : Finset (Fin N))
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (R B L : ℝ)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i : {i : Fin N // i ∈ honestSet A}, θH i ∈ C i.val) ∧
    ∀ t : Fin T, conservativeConstraint A (g t) R B L (honestScaledAvg (honestSet A) θH) ≤ 0

/-- **Lemma 1 & Appendix A:** under
Assumption H1 (`‖∇g_t(x)‖ ≤ B` and `∇g_t` is `L`-Lipschitz, `0 ≤ L`) and the compact-origin
diameter bound `IsCompactZeroMemDiamLe (C j) R` for every compromised agent `j ∈ A`, every
allocation feasible for the conservative problem `\eqref{eq:reformulate_s}` is feasible for the
worst-case robust problem `\eqref{eq:robust}`. -/
theorem conservativeFeasible_subset_robustFeasible {N d T : ℕ} [NeZero N] (A : Finset (Fin N))
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R B L : ℝ} (hL0 : 0 ≤ L)
    (hC : ∀ j ∈ A, IsCompactZeroMemDiamLe (C j) R)
    (hg_grad : ∀ t x, HasFDerivAt (g t) (innerSL ℝ (gradG t x)) x)
    (hB : ∀ t x, ‖gradG t x‖ ≤ B)
    (hL : ∀ t x y, ‖gradG t x - gradG t y‖ ≤ L * ‖x - y‖)
    {θH : PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d))}
    (hcons : IsConservativeFeasibleAlloc A C g R B L θH) :
    IsRobustFeasibleAlloc A C g θH := by
  refine ⟨hcons.1, fun θA hθA t ↦ ?_⟩
  set xH : EuclideanSpace ℝ (Fin d) := honestScaledAvg (honestSet A) θH
  set dA : EuclideanSpace ℝ (Fin d) := (1 / (N : ℝ)) • ∑ j ∈ A, θA j
  have hsum_eq :
      (1 / (N : ℝ)) • ((∑ i : {i : Fin N // i ∈ honestSet A}, θH i) + ∑ j ∈ A, θA j) =
        xH + dA := by
    simp only [xH, dA, honestScaledAvg_def, smul_add]
  rw [hsum_eq]
  have hlip_fderiv : ∀ u ∈ (univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ v ∈ (univ : Set (EuclideanSpace ℝ (Fin d))),
        ‖innerSL ℝ (gradG t u) - innerSL ℝ (gradG t v)‖ ≤ L * ‖u - v‖ := by
    intro u _ v _
    have hsub : innerSL ℝ (gradG t u) - innerSL ℝ (gradG t v) =
        innerSL ℝ (gradG t u - gradG t v) := by
      ext w
      simp
    rw [hsub, innerSL_apply_norm]
    exact hL t u v
  have hdesc := le_add_fderiv_add_div_two convex_univ
    (fun z _ ↦ (hg_grad t z).hasFDerivWithinAt) hlip_fderiv (mem_univ (xH + dA)) (mem_univ xH)
  simp only [add_sub_cancel_left, innerSL_apply_apply] at hdesc
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hA_le_N : (A.card : ℝ) ≤ (N : ℝ) := by
    have hcard : A.card ≤ Fintype.card (Fin N) := Finset.card_le_univ A
    simpa only [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hcard
  have hsum_norm : ‖∑ j ∈ A, θA j‖ ≤ (A.card : ℝ) * R := by
    calc
      ‖∑ j ∈ A, θA j‖ ≤ ∑ j ∈ A, ‖θA j‖ := norm_sum_le A θA
      _ ≤ ∑ _j ∈ A, R := Finset.sum_le_sum fun j hj ↦
          norm_le_of_isCompactZeroMemDiamLe (hC j hj) (hθA j hj)
      _ = (A.card : ℝ) * R := by simp
  have hdA_norm : ‖dA‖ ≤ ((A.card : ℝ) / (N : ℝ)) * R := by
    rw [show dA = (1 / (N : ℝ)) • ∑ j ∈ A, θA j from rfl, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc
      1 / (N : ℝ) * ‖∑ j ∈ A, θA j‖ ≤ 1 / (N : ℝ) * ((A.card : ℝ) * R) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
      _ = ((A.card : ℝ) / (N : ℝ)) * R := by ring
  have hlin_bd : ⟪gradG t xH, dA⟫_ℝ ≤ ((A.card : ℝ) / (N : ℝ)) * (R * B) := by
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB t xH)
    calc
      ⟪gradG t xH, dA⟫_ℝ ≤ ‖gradG t xH‖ * ‖dA‖ := real_inner_le_norm _ _
      _ ≤ B * (((A.card : ℝ) / (N : ℝ)) * R) :=
        mul_le_mul (hB t xH) hdA_norm (norm_nonneg _) hB0
      _ = ((A.card : ℝ) / (N : ℝ)) * (R * B) := by ring
  have hquad_bd : L / 2 * ‖dA‖ ^ 2 ≤ ((A.card : ℝ) / (N : ℝ)) * ((1 / 2) * L * R ^ 2) := by
    have hratio_le1 : (A.card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hA_le_N
    have hratio_nn : 0 ≤ (A.card : ℝ) / (N : ℝ) := by positivity
    have hsq_le : ((A.card : ℝ) / (N : ℝ)) ^ 2 ≤ (A.card : ℝ) / (N : ℝ) := by nlinarith
    have hnorm_sq : ‖dA‖ ^ 2 ≤ (((A.card : ℝ) / (N : ℝ)) * R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdA_norm 2
    have h1 : L / 2 * ‖dA‖ ^ 2 ≤ (L / 2 * R ^ 2) * ((A.card : ℝ) / (N : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hnorm_sq (by positivity : 0 ≤ L / 2)
      linarith [show L / 2 * (((A.card : ℝ) / (N : ℝ)) * R) ^ 2 =
        (L / 2 * R ^ 2) * ((A.card : ℝ) / (N : ℝ)) ^ 2 by ring]
    have h2 : (L / 2 * R ^ 2) * ((A.card : ℝ) / (N : ℝ)) ^ 2 ≤
        (L / 2 * R ^ 2) * ((A.card : ℝ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    linarith [h1.trans h2]
  have hct := hcons.2 t
  rw [conservativeConstraint_def, conservativeMargin_def] at hct
  linarith

end AttackAndConservativeModel

section ModifiedLagrangian

/-- Modified regularized Lagrangian `\overline{\mathcal{L}}_υ` in `\eqref{eq:pdp}` over the honest
agents `H : Finset (Fin N)` with conservative constraints `\overline{g}_t`. -/
@[expose] noncomputable def modRegLagrangian {N d T : ℕ} (H : Finset (Fin N))
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (υ : ℝ)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) : ℝ :=
  (1 / (H.card : ℝ)) * (∑ i : {i : Fin N // i ∈ H}, U i.val (θH i)) +
    ∑ t : Fin T, lam t * gBar t (honestScaledAvg H θH) +
    (υ / (2 * (H.card : ℝ))) * ‖θH‖ ^ 2 - (υ / 2) * ‖lam‖ ^ 2

/-- Componentwise expansion of `modRegLagrangian` matching `\eqref{eq:pdp}`. -/
theorem modRegLagrangian_eq_sum {N d T : ℕ} (H : Finset (Fin N))
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (υ : ℝ)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) :
    modRegLagrangian H U gBar υ θH lam =
      (1 / (H.card : ℝ)) * (∑ i : {i : Fin N // i ∈ H}, U i.val (θH i)) +
        ∑ t : Fin T, lam t * gBar t (honestScaledAvg H θH) +
        (υ / (2 * (H.card : ℝ))) * (∑ i : {i : Fin N // i ∈ H}, ‖θH i‖ ^ 2) -
        (υ / 2) * ∑ t : Fin T, ‖lam t‖ ^ 2 := by
  simp only [modRegLagrangian, PiLp.norm_sq_eq_of_L2]

/-- Exact primal partial gradient `∇_{θ_H} \overline{\mathcal{L}}_υ` of `modRegLagrangian`:
for each honest agent `i ∈ H`, the `i`-th block is
`(1 / |H|) • (∇U_i(θ_i) + υ • θ_i) + (1 / N) • ∑ t, λ_t • ∇ḡ_t((1 / N) ∑_{j ∈ H} θ_j)`. -/
@[expose] noncomputable def modRegGradTheta {N d T : ℕ} (H : Finset (Fin N))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ : ℝ) (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) :
    PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 fun i : {i : Fin N // i ∈ H} ↦
    (1 / (H.card : ℝ)) • (gradU i.val (θH i) + υ • θH i) +
      (1 / (N : ℝ)) • ∑ t : Fin T, lam t • gradG t (honestScaledAvg H θH)

/-- Coordinate evaluation of `modRegGradTheta`. -/
@[simp, grind =]
lemma modRegGradTheta_apply {N d T : ℕ} (H : Finset (Fin N))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ : ℝ) (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) (i : {i : Fin N // i ∈ H}) :
    modRegGradTheta H gradU gradG υ θH lam i =
      (1 / (H.card : ℝ)) • (gradU i.val (θH i) + υ • θH i) +
        (1 / (N : ℝ)) • ∑ t : Fin T, lam t • gradG t (honestScaledAvg H θH) :=
  rfl

/-- Exact dual partial gradient `∇_λ \overline{\mathcal{L}}_υ` of `modRegLagrangian`. -/
@[expose] noncomputable def modRegGradLambda {N d T : ℕ} (H : Finset (Fin N))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (υ : ℝ)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun t : Fin T ↦ gBar t (honestScaledAvg H θH) - υ * lam t

/-- Coordinate evaluation of `modRegGradLambda`. -/
@[simp, grind =]
lemma modRegGradLambda_apply {N d T : ℕ} (H : Finset (Fin N))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (υ : ℝ)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) (t : Fin T) :
    modRegGradLambda H gBar υ θH lam t = gBar t (honestScaledAvg H θH) - υ * lam t :=
  rfl

/-- Primal partial Fréchet derivative of `modRegLagrangian` equals
`innerSL ℝ (modRegGradTheta ...)`. -/
theorem hasFDerivAt_modRegLagrangian_primal {N d T : ℕ} (H : Finset (Fin N))
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU : ∀ i ∈ H, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    (υ : ℝ) (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (fun θ' ↦ modRegLagrangian H U gBar υ θ' lam)
      (innerSL ℝ (modRegGradTheta H gradU gradG υ θH lam)) θH := by
  have hU_term :
      HasFDerivAt (fun θ' : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ↦
          (1 / (H.card : ℝ)) * ∑ i : {i : Fin N // i ∈ H}, U i.val (θ' i))
        ((1 / (H.card : ℝ)) • ∑ i : {i : Fin N // i ∈ H},
          (innerSL ℝ (gradU i.val (θH i))).comp
            (PiLp.proj 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) i)) θH := by
    have hterm : ∀ i : {i : Fin N // i ∈ H},
        HasFDerivAt (fun θ' : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ↦
            U i.val (θ' i))
          ((innerSL ℝ (gradU i.val (θH i))).comp
            (PiLp.proj 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) i)) θH :=
      fun i ↦ (hU i.val i.property (θH i)).comp θH
        (PiLp.proj 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) i).hasFDerivAt
    exact (HasFDerivAt.fun_sum (u := (Finset.univ : Finset {i : Fin N // i ∈ H}))
      fun i _ ↦ hterm i).const_mul (1 / (H.card : ℝ))
  have hg_term :
      HasFDerivAt (fun θ' : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ↦
          ∑ t : Fin T, lam t * gBar t (honestScaledAvg H θ'))
        (∑ t : Fin T, lam t •
          ((innerSL ℝ (gradG t (honestScaledAvg H θH))).comp (honestScaledAvgCLM H))) θH := by
    have havg : HasFDerivAt (honestScaledAvg (N := N) (d := d) H) (honestScaledAvgCLM H) θH :=
      (honestScaledAvgCLM H).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun θ' ↦ (honestScaledAvgCLM_apply H θ').symm)
    have hterm : ∀ t : Fin T,
        HasFDerivAt (fun θ' : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ↦
            lam t * gBar t (honestScaledAvg H θ'))
          (lam t • ((innerSL ℝ (gradG t (honestScaledAvg H θH))).comp
            (honestScaledAvgCLM H))) θH :=
      fun t ↦ ((hg t (honestScaledAvg H θH)).comp θH havg).const_mul (lam t)
    exact HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin T))) fun t _ ↦ hterm t
  have hreg_term :
      HasFDerivAt (fun θ' : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ↦
          (υ / (2 * (H.card : ℝ))) * ‖θ'‖ ^ 2)
        ((υ / (2 * (H.card : ℝ))) • (2 • innerSL ℝ θH)) θH :=
    (hasStrictFDerivAt_norm_sq θH).hasFDerivAt.const_mul (υ / (2 * (H.card : ℝ)))
  have hfull :
      HasFDerivAt (fun θ' ↦ modRegLagrangian H U gBar υ θ' lam)
        ((1 / (H.card : ℝ)) • ∑ i : {i : Fin N // i ∈ H},
            (innerSL ℝ (gradU i.val (θH i))).comp
              (PiLp.proj 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) i) +
          ∑ t : Fin T, lam t •
            ((innerSL ℝ (gradG t (honestScaledAvg H θH))).comp (honestScaledAvgCLM H)) +
          (υ / (2 * (H.card : ℝ))) • (2 • innerSL ℝ θH)) θH := by
    refine ((hU_term.add hg_term).add
      (hreg_term.sub_const ((υ / 2) * ‖lam‖ ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun θ' ↦ ?_)
    simp [modRegLagrangian]
    ring
  refine hfull.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, PiLp.proj_apply, honestScaledAvgCLM_apply, honestScaledAvg_def,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hinner_avg : ∀ t : Fin T,
      ⟪gradG t ((1 / (N : ℝ)) • ∑ i : {i : Fin N // i ∈ H}, θH.ofLp i),
        (1 / (N : ℝ)) • ∑ i : {i : Fin N // i ∈ H}, v.ofLp i⟫_ℝ =
        (1 / (N : ℝ)) * ∑ i : {i : Fin N // i ∈ H},
          ⟪gradG t ((1 / (N : ℝ)) • ∑ j : {i : Fin N // i ∈ H}, θH.ofLp j), v.ofLp i⟫_ℝ :=
    fun t ↦ by rw [inner_smul_right, inner_sum]
  simp_rw [hinner_avg]
  have hrhs :
      ∑ i : {i : Fin N // i ∈ H}, ⟪(modRegGradTheta H gradU gradG υ θH lam).ofLp i, v.ofLp i⟫_ℝ =
        ∑ i : {i : Fin N // i ∈ H}, (1 / (H.card : ℝ)) * ⟪gradU i.val (θH.ofLp i), v.ofLp i⟫_ℝ +
          ∑ i : {i : Fin N // i ∈ H}, (1 / (H.card : ℝ)) * (υ * ⟪θH.ofLp i, v.ofLp i⟫_ℝ) +
          ∑ i : {i : Fin N // i ∈ H}, (1 / (N : ℝ)) * ∑ t : Fin T,
            lam.ofLp t *
              ⟪gradG t ((1 / (N : ℝ)) • ∑ j : {i : Fin N // i ∈ H}, θH.ofLp j), v.ofLp i⟫_ℝ := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪modRegGradTheta H gradU gradG υ θH lam i, v i⟫_ℝ = _
    rw [modRegGradTheta_apply, inner_add_left, inner_smul_left, inner_add_left,
      inner_smul_left, inner_smul_left, sum_inner]
    simp only [inner_smul_left, RCLike.conj_to_real, honestScaledAvg_def]
    ring
  rw [hrhs, Finset.mul_sum, Finset.mul_sum]
  have hterm_g :
      ∑ t : Fin T, lam.ofLp t * ((1 / (N : ℝ)) * ∑ i : {i : Fin N // i ∈ H},
          ⟪gradG t ((1 / (N : ℝ)) • ∑ j : {i : Fin N // i ∈ H}, θH.ofLp j), v.ofLp i⟫_ℝ) =
        ∑ i : {i : Fin N // i ∈ H}, (1 / (N : ℝ)) * ∑ t : Fin T,
          lam.ofLp t *
            ⟪gradG t ((1 / (N : ℝ)) • ∑ j : {i : Fin N // i ∈ H}, θH.ofLp j), v.ofLp i⟫_ℝ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hreg_inner :
      ∑ i : {i : Fin N // i ∈ H}, (υ / (2 * (H.card : ℝ))) * (2 * ⟪θH.ofLp i, v.ofLp i⟫_ℝ) =
        ∑ i : {i : Fin N // i ∈ H}, (1 / (H.card : ℝ)) * (υ * ⟪θH.ofLp i, v.ofLp i⟫_ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hterm_g, Finset.mul_sum, hreg_inner]
  ring

/-- Dual partial Fréchet derivative of `modRegLagrangian` equals
`innerSL ℝ (modRegGradLambda ...)`. -/
theorem hasFDerivAt_modRegLagrangian_dual {N d T : ℕ} (H : Finset (Fin N))
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (υ : ℝ)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (fun lam' ↦ modRegLagrangian H U gBar υ θH lam')
      (innerSL ℝ (modRegGradLambda H gBar υ θH lam)) lam := by
  let linVec : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun t : Fin T ↦
    gBar t (honestScaledAvg H θH)
  have hlin : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin T) ↦
      ∑ t : Fin T, lam' t * gBar t (honestScaledAvg H θH)) (innerSL ℝ linVec) lam := by
    have heq : (fun lam' : EuclideanSpace ℝ (Fin T) ↦
          ∑ t : Fin T, lam' t * gBar t (honestScaledAvg H θH)) =
        fun lam' ↦ (innerSL ℝ linVec) lam' := by
      ext lam'
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [linVec, star_trivial, dotProduct]
    rw [heq]
    exact (innerSL ℝ linVec).hasFDerivAt
  have hreg : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin T) ↦ (υ / 2) * ‖lam'‖ ^ 2)
      ((υ / 2) • (2 • innerSL ℝ lam)) lam :=
    (hasStrictFDerivAt_norm_sq lam).hasFDerivAt.const_mul (υ / 2)
  have hfull :
      HasFDerivAt (fun lam' ↦ modRegLagrangian H U gBar υ θH lam')
        ((0 + innerSL ℝ linVec) + (0 - (υ / 2) • (2 • innerSL ℝ lam))) lam := by
    refine (((hasFDerivAt_const ((1 / (H.card : ℝ)) *
        ∑ i : {i : Fin N // i ∈ H}, U i.val (θH i)) lam).add hlin).add
      ((hasFDerivAt_const ((υ / (2 * (H.card : ℝ))) * ‖θH‖ ^ 2) lam).sub
        hreg)).congr_of_eventuallyEq
      (Eventually.of_forall fun lam' ↦ ?_)
    simp [modRegLagrangian]
    ring
  refine hfull.congr_fderiv ?_
  ext w
  simp only [zero_add, zero_sub, add_apply, neg_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [linVec, modRegGradLambda, star_trivial, dotProduct, WithLp.ofLp_toLp, Finset.mul_sum]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private lemma convexOn_finset_sum_mod {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {X : Set E} (hX : Convex ℝ X) {s : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ X (f i)) : ConvexOn ℝ X (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hX
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Primal `(υ / |H|)`-strong convexity of `modRegLagrangian` for every `lam ∈ dualNonnegSet T`. -/
theorem strongConvexOn_modRegLagrangian_primal {N d T : ℕ} (H : Finset (Fin N))
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ∀ i ∈ H, ConvexOn ℝ univ (U i)) (hg : ∀ t, ConvexOn ℝ univ (gBar t))
    (υ : ℝ) {lam : EuclideanSpace ℝ (Fin T)} (hlam : lam ∈ dualNonnegSet T)
    (X : Set (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d))))
    (hX : Convex ℝ X) :
    StrongConvexOn X (υ / (H.card : ℝ)) (fun θH ↦ modRegLagrangian H U gBar υ θH lam) := by
  rw [strongConvexOn_iff_convex]
  have heq :
      (fun θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ↦
          modRegLagrangian H U gBar υ θH lam - (υ / (H.card : ℝ)) / 2 * ‖θH‖ ^ 2) =
        fun θH ↦ (1 / (H.card : ℝ)) * (∑ i : {i : Fin N // i ∈ H}, U i.val (θH i)) +
          ∑ t : Fin T, lam t * gBar t (honestScaledAvg H θH) - (υ / 2) * ‖lam‖ ^ 2 := by
    ext θH
    simp only [modRegLagrangian]
    have hcoef : υ / (2 * (H.card : ℝ)) * ‖θH‖ ^ 2 - υ / (H.card : ℝ) / 2 * ‖θH‖ ^ 2 = 0 := by ring
    linarith
  rw [heq]
  have hconv_U : ConvexOn ℝ univ
      (fun θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ↦
        (1 / (H.card : ℝ)) * ∑ i : {i : Fin N // i ∈ H}, U i.val (θH i)) := by
    have hsum : ConvexOn ℝ univ
        (fun θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ↦
          ∑ i : {i : Fin N // i ∈ H}, U i.val (θH i)) := by
      refine convexOn_finset_sum_mod convex_univ fun i _ ↦ ?_
      exact (hU i.val i.property).comp_linearMap
        (PiLp.proj 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) i).toLinearMap
    exact hsum.smul (by positivity)
  have hconv_g : ConvexOn ℝ univ
      (fun θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ↦
        ∑ t : Fin T, lam t * gBar t (honestScaledAvg H θH)) := by
    refine convexOn_finset_sum_mod convex_univ fun t _ ↦ ?_
    have hcomp : ConvexOn ℝ univ
        (fun θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ↦
          gBar t (honestScaledAvg H θH)) := by
      have heq_g : (fun θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ↦
          gBar t (honestScaledAvg H θH)) =
          fun θH ↦ gBar t ((honestScaledAvgCLM H).toLinearMap θH) := by
        ext θH; simp
      rw [heq_g]
      exact (hg t).comp_linearMap (honestScaledAvgCLM H).toLinearMap
    exact hcomp.smul (hlam t)
  exact ((hconv_U.add hconv_g).subset (subset_univ _) hX).sub (concaveOn_const _ hX)

/-- Dual `υ`-strong convexity of `-modRegLagrangian` (i.e. `υ`-strong concavity in `lam`). -/
theorem strongConvexOn_modRegLagrangian_dual {N d T : ℕ} (H : Finset (Fin N))
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (υ : ℝ)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (Y : Set (EuclideanSpace ℝ (Fin T))) (hY : Convex ℝ Y) :
    StrongConvexOn Y υ (fun lam ↦ -modRegLagrangian H U gBar υ θH lam) := by
  rw [strongConvexOn_iff_convex]
  let c : ℝ := -((1 / (H.card : ℝ)) * (∑ i : {i : Fin N // i ∈ H}, U i.val (θH i)) +
    (υ / (2 * (H.card : ℝ))) * ‖θH‖ ^ 2)
  let Lmap : EuclideanSpace ℝ (Fin T) →ₗ[ℝ] ℝ :=
    { toFun := fun lam ↦ -∑ t : Fin T, lam t * gBar t (honestScaledAvg H θH)
      map_add' := fun x y ↦ by
        simp [Finset.sum_add_distrib, add_mul]
        ring
      map_smul' := fun a x ↦ by
        simp [Finset.mul_sum, mul_assoc] }
  have heq :
      (fun lam : EuclideanSpace ℝ (Fin T) ↦
          -modRegLagrangian H U gBar υ θH lam - υ / 2 * ‖lam‖ ^ 2) =
        fun lam ↦ c + Lmap lam := by
    ext lam
    simp only [modRegLagrangian, c, Lmap, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [heq]
  exact (convexOn_const c hY).add (Lmap.convexOn hY)

/-- Primal constraint product set restricted to the honest agents `H`. -/
@[expose] def honestPrimalSet {N d : ℕ} (H : Finset (Fin N))
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d))) :
    Set (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d))) :=
  primalProductSet (fun i : {i : Fin N // i ∈ H} ↦ C i.val)

/-- Definitional unfolding of `honestPrimalSet`. -/
lemma honestPrimalSet_def {N d : ℕ} (H : Finset (Fin N))
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d))) :
    honestPrimalSet H C = primalProductSet (fun i : {i : Fin N // i ∈ H} ↦ C i.val) :=
  rfl

/-- Nonemptiness of `honestPrimalSet H C`. -/
theorem nonempty_honestPrimalSet {N d : ℕ} {H : Finset (Fin N)}
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hne : ∀ i ∈ H, (C i).Nonempty) :
    (honestPrimalSet H C).Nonempty :=
  nonempty_primalProductSet fun i ↦ hne i.val i.property

/-- Closedness of `honestPrimalSet H C`. -/
theorem isClosed_honestPrimalSet {N d : ℕ} {H : Finset (Fin N)}
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hcl : ∀ i ∈ H, IsClosed (C i)) :
    IsClosed (honestPrimalSet H C) :=
  isClosed_primalProductSet fun i ↦ hcl i.val i.property

/-- Convexity of `honestPrimalSet H C`. -/
theorem convex_honestPrimalSet {N d : ℕ} {H : Finset (Fin N)}
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hcv : ∀ i ∈ H, Convex ℝ (C i)) :
    Convex ℝ (honestPrimalSet H C) :=
  convex_primalProductSet fun i ↦ hcv i.val i.property

/-- Modified primal-dual saddle-point operator `\overline{Φ} = (∇_{θ_H} \overline{\mathcal{L}}_υ,
-∇_λ \overline{\mathcal{L}}_υ)` in Section 4.1. -/
@[expose] noncomputable def modPddraOp {N d T : ℕ} (H : Finset (Fin N))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ : ℝ) :
    WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin T)) →
      WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin T)) :=
  MonotoneOperator.saddleOp (modRegGradTheta H gradU gradG υ) (modRegGradLambda H gBar υ)

/-- Primal component of `modPddraOp`. -/
@[simp]
lemma modPddraOp_fst {N d T : ℕ} (H : Finset (Fin N))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) :
    (modPddraOp H gradU gBar gradG υ z).fst = modRegGradTheta H gradU gradG υ z.fst z.snd :=
  rfl

/-- Dual component of `modPddraOp`. -/
@[simp]
lemma modPddraOp_snd {N d T : ℕ} (H : Finset (Fin N))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) :
    (modPddraOp H gradU gBar gradG υ z).snd = -modRegGradLambda H gBar υ z.fst z.snd :=
  rfl

private lemma strongConvexOn_modRegLagrangian_dual_div {N d T : ℕ} {H : Finset (Fin N)}
    (hHne : H.Nonempty) (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) {υ : ℝ} (hυ : 0 ≤ υ)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d))) :
    StrongConvexOn (dualNonnegSet T) (υ / (H.card : ℝ))
      (fun lam ↦ -modRegLagrangian H U gBar υ θH lam) := by
  have hH_ge : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hHne.card_pos
  exact (strongConvexOn_modRegLagrangian_dual H U gBar υ θH (dualNonnegSet T)
    (convex_dualNonnegSet T)).mono (div_le_self hυ hH_ge)

private lemma isVariationalInequalitySol_modPddraOp_iff {N d T : ℕ} {H : Finset (Fin N)}
    (hHne : H.Nonempty)
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i ∈ H, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i ∈ H, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (gBar t))
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    {υ : ℝ} (hυ : 0 ≤ υ)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i ∈ H, (C i).Nonempty) (hcv : ∀ i ∈ H, Convex ℝ (C i))
    {zStar : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T)) :
    GameTheory.IsVariationalInequalitySol
        (MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
        (modPddraOp H gradU gBar gradG υ) zStar ↔
      IsSaddlePointOn (honestPrimalSet H C) (dualNonnegSet T)
        (modRegLagrangian H U gBar υ) zStar.fst zStar.snd :=
  MonotoneOperator.isVariationalInequalitySol_saddleOp_iff_isSaddlePointOn
    (nonempty_honestPrimalSet hne) (nonempty_dualNonnegSet T)
    (div_nonneg hυ (Nat.cast_nonneg H.card))
    (fun _ hlam ↦ strongConvexOn_modRegLagrangian_primal H hU_cv hg_cv υ hlam
      (honestPrimalSet H C) (convex_honestPrimalSet hcv))
    (fun lam _ θ _ ↦
      (hasFDerivAt_modRegLagrangian_primal H hU_grad hg_grad υ θ lam).hasFDerivWithinAt)
    (fun θ _ ↦ strongConvexOn_modRegLagrangian_dual_div hHne U gBar hυ θ)
    (fun θ _ lam _ ↦ (hasFDerivAt_modRegLagrangian_dual H U gBar υ θ lam).hasFDerivWithinAt)
    hzStar_mem

/-- Strong monotonicity of `modPddraOp` with modulus `υ / |H|` on
`saddleSet (honestPrimalSet H C) (dualNonnegSet T)` for nonempty `H` and `0 ≤ υ`. -/
theorem isStronglyMonotoneOperatorOn_modPddraOp {N d T : ℕ} {H : Finset (Fin N)}
    (hHne : H.Nonempty)
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i ∈ H, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i ∈ H, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (gBar t))
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    {υ : ℝ} (hυ : 0 ≤ υ)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hC_cv : ∀ i ∈ H, Convex ℝ (C i)) :
    GameTheory.IsStronglyMonotoneOperatorOn
      (MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
      (υ / (H.card : ℝ)) (modPddraOp H gradU gBar gradG υ) :=
  MonotoneOperator.isStronglyMonotoneOperatorOn_saddleOp
    (L := modRegLagrangian H U gBar υ)
    (fun _ hlam ↦ strongConvexOn_modRegLagrangian_primal H hU_cv hg_cv υ hlam
      (honestPrimalSet H C) (convex_honestPrimalSet hC_cv))
    (fun lam _ θ _ ↦
      (hasFDerivAt_modRegLagrangian_primal H hU_grad hg_grad υ θ lam).hasFDerivWithinAt)
    (fun θ _ ↦ strongConvexOn_modRegLagrangian_dual_div hHne U gBar hυ θ)
    (fun θ _ lam _ ↦ (hasFDerivAt_modRegLagrangian_dual H U gBar υ θ lam).hasFDerivWithinAt)

/-- Unique saddle-point existence for `\overline{\mathcal{L}}_υ` (`\eqref{eq:pdp}`) when `H` is
nonempty and `0 < υ`. -/
theorem existsUnique_saddlePoint_modRegLagrangian {N d T : ℕ} {H : Finset (Fin N)}
    (hHne : H.Nonempty)
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i ∈ H, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i ∈ H, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (gBar t))
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    {υ L_Φ : ℝ} (hυ : 0 < υ) (hL_Φ : 0 ≤ L_Φ)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i ∈ H, (C i).Nonempty) (hC_cl : ∀ i ∈ H, IsClosed (C i))
    (hC_cv : ∀ i ∈ H, Convex ℝ (C i))
    (hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T),
      ‖modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂‖ ≤
        L_Φ * ‖z₁ - z₂‖) :
    ∃! zStar : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin T)),
      zStar ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T) ∧
        IsSaddlePointOn (honestPrimalSet H C) (dualNonnegSet T)
          (modRegLagrangian H U gBar υ) zStar.fst zStar.snd := by
  have hμ : 0 < υ / (H.card : ℝ) := div_pos hυ (Nat.cast_pos.mpr hHne.card_pos)
  exact MonotoneOperator.existsUnique_isSaddlePointOn_of_strongConvex_strongConcave
    (nonempty_honestPrimalSet hC_ne) (isClosed_honestPrimalSet hC_cl)
    (nonempty_dualNonnegSet T) (isClosed_dualNonnegSet T) hμ hL_Φ
    (fun _ hlam ↦ strongConvexOn_modRegLagrangian_primal H hU_cv hg_cv υ hlam
      (honestPrimalSet H C) (convex_honestPrimalSet hC_cv))
    (fun lam _ θ _ ↦
      (hasFDerivAt_modRegLagrangian_primal H hU_grad hg_grad υ θ lam).hasFDerivWithinAt)
    (fun θ _ ↦ strongConvexOn_modRegLagrangian_dual_div hHne U gBar hυ.le θ)
    (fun θ _ lam _ ↦ (hasFDerivAt_modRegLagrangian_dual H U gBar υ θ lam).hasFDerivWithinAt)
    hlip

end ModifiedLagrangian

section ResilientPDAAndLemma2

/-- Honest sample mean `(1 / |H|) • ∑ i ∈ H, θH i` on a `PiLp 2` honest-agent profile. -/
@[expose] noncomputable def honestProfileMean {N d : ℕ} (H : Finset (Fin N))
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (H.card : ℝ)) • ∑ i : {i : Fin N // i ∈ H}, θH i

/-- Definitional unfolding of `honestProfileMean`. -/
lemma honestProfileMean_def {N d : ℕ} (H : Finset (Fin N))
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d))) :
    honestProfileMean H θH = (1 / (H.card : ℝ)) • ∑ i : {i : Fin N // i ∈ H}, θH i :=
  rfl

/-- Scaling relation `(|H| / N) • honestProfileMean H θH = honestScaledAvg H θH` for nonempty
`H`. -/
lemma honestScaledAvg_eq_ratio_smul_mean {N d : ℕ} {H : Finset (Fin N)} (hHne : H.Nonempty)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d))) :
    honestScaledAvg H θH = ((H.card : ℝ) / (N : ℝ)) • honestProfileMean H θH := by
  have hH0 : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hHne.card_pos.ne'
  rw [honestScaledAvg_def, honestProfileMean, smul_smul]
  congr 1
  field_simp [hH0]

/-- Primal gradient perturbation `e_θ` (`\eqref{eq:etheta}`) produced when replacing the true
honest mean `\overline{θ}_H` by a robust mean estimate `θHat` in the gradient evaluation at
`(|H| / N) • θHat`. -/
@[expose] noncomputable def primalPerturb {N d T : ℕ} (H : Finset (Fin N))
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) (θHat : EuclideanSpace ℝ (Fin d)) :
    PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 fun _ : {i : Fin N // i ∈ H} ↦
    (1 / (N : ℝ)) • ∑ t : Fin T,
      lam t • (gradG t (((H.card : ℝ) / (N : ℝ)) • θHat) - gradG t (honestScaledAvg H θH))

/-- Coordinate evaluation of `primalPerturb`. -/
@[simp, grind =]
lemma primalPerturb_apply {N d T : ℕ} (H : Finset (Fin N))
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) (θHat : EuclideanSpace ℝ (Fin d))
    (i : {i : Fin N // i ∈ H}) :
    primalPerturb H gradG θH lam θHat i =
      (1 / (N : ℝ)) • ∑ t : Fin T,
        lam t • (gradG t (((H.card : ℝ) / (N : ℝ)) • θHat) - gradG t (honestScaledAvg H θH)) :=
  rfl

/-- Dual gradient perturbation `e_λ` (`\eqref{eq:elambda}`) produced when evaluating
`\overline{g}_t` at `(|H| / N) • θHat` instead of `honestScaledAvg H θH`. -/
@[expose] noncomputable def dualPerturb {N d T : ℕ} (H : Finset (Fin N))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (θHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun t : Fin T ↦
    gBar t (((H.card : ℝ) / (N : ℝ)) • θHat) - gBar t (honestScaledAvg H θH)

/-- Coordinate evaluation of `dualPerturb`. -/
@[simp, grind =]
lemma dualPerturb_apply {N d T : ℕ} (H : Finset (Fin N))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (θHat : EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    dualPerturb H gBar θH θHat t =
      gBar t (((H.card : ℝ) / (N : ℝ)) • θHat) - gBar t (honestScaledAvg H θH) :=
  rfl

/-- Combined perturbation vector `(e_θ, -e_λ)` in the monotone operator space `WithLp 2`. Note the
sign `-e_λ` matches `\overline{Φ} = (∇_θ \overline{\mathcal{L}}_υ, -∇_λ \overline{\mathcal{L}}_υ)`
so that `z - γ • (\overline{Φ}(z) + (e_θ, -e_λ)) = (θ - γ (∇_θ + e_θ), λ + γ (∇_λ + e_λ))`. -/
@[expose] noncomputable def combinedPerturb {N d T : ℕ} (H : Finset (Fin N))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) (θHat : EuclideanSpace ℝ (Fin d)) :
    WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T)) :=
  WithLp.toLp 2 (primalPerturb H gradG z.fst z.snd θHat, -dualPerturb H gBar z.fst θHat)

/-- Squared norm of `combinedPerturb` equals `‖primalPerturb‖ ^ 2 + ‖dualPerturb‖ ^ 2` (`E_k`). -/
theorem norm_combinedPerturb_sq {N d T : ℕ} (H : Finset (Fin N))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) (θHat : EuclideanSpace ℝ (Fin d)) :
    ‖combinedPerturb H gBar gradG z θHat‖ ^ 2 =
      ‖primalPerturb H gradG z.fst z.snd θHat‖ ^ 2 + ‖dualPerturb H gBar z.fst θHat‖ ^ 2 := by
  rw [combinedPerturb, WithLp.prod_norm_sq_eq_of_L2]
  simp

/-- Resilient PD-DRA primal update (Algorithm 3, repaired `\eqref{eq:primal_pb}` matching
`∇_{θ_i} \overline{\mathcal{L}}_υ + [e_θ]_i` with the exact `1 / |H|` local factor and
`(|H| / N) • θHat` constraint gradient argument). -/
@[expose] noncomputable def resilientPrimalStep {N d T : ℕ} (H : Finset (Fin N))
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ) (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) (θHat : EuclideanSpace ℝ (Fin d))
    (i : {i : Fin N // i ∈ H}) : EuclideanSpace ℝ (Fin d) :=
  Optimization.metricProj (C i.val)
    (θH i - γ • ((1 / (H.card : ℝ)) • (gradU i.val (θH i) + υ • θH i) +
      (1 / (N : ℝ)) • ∑ t : Fin T, lam t • gradG t (((H.card : ℝ) / (N : ℝ)) • θHat)))

/-- Resilient PD-DRA dual update (Algorithm 3, `\eqref{eq:dual_pb}`). -/
@[expose] noncomputable def resilientDualStep {N d T : ℕ} (H : Finset (Fin N))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (υ γ : ℝ) (lam : EuclideanSpace ℝ (Fin T)) (θHat : EuclideanSpace ℝ (Fin d))
    (t : Fin T) : ℝ :=
  max 0 (lam t + γ * (gBar t (((H.card : ℝ) / (N : ℝ)) • θHat) - υ * lam t))

/-- Combined resilient PD-DRA update step (Algorithm 3) on `WithLp 2`. -/
@[expose] noncomputable def resilientStep {N d T : ℕ} (H : Finset (Fin N))
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) (θHat : EuclideanSpace ℝ (Fin d)) :
    WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T)) :=
  WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ resilientPrimalStep H C gradU gradG υ γ z.fst z.snd θHat i),
      WithLp.toLp 2 (fun t ↦ resilientDualStep H gBar υ γ z.snd θHat t))

/-- Resilient PD-DRA trajectory driven by a sequence of robust mean estimates `θHat : ℕ → ℝ^d`
(or feedback estimator via an arbitrary stream `θHat k`). -/
@[expose] noncomputable def resilientIter {N d T : ℕ} (H : Finset (Fin N))
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T)))
    (θHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))
  | 0 => z₀
  | k + 1 => resilientStep H C gradU gBar gradG υ γ
      (resilientIter H C gradU gBar gradG υ γ z₀ θHat k) (θHat k)

/-- **Part 1 of Lemma 2:** the resilient PD-DRA update `resilientStep` equals
the perturbed projected forward step
`metricProj K (z - γ • (modPddraOp z + combinedPerturb z θHat))` on
`K = saddleSet (honestPrimalSet H C) (dualNonnegSet T)`. -/
theorem resilientStep_eq_metricProj {N d T : ℕ} (H : Finset (Fin N))
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i ∈ H, (C i).Nonempty) (hcl : ∀ i ∈ H, IsClosed (C i))
    (hcv : ∀ i ∈ H, Convex ℝ (C i))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) (θHat : EuclideanSpace ℝ (Fin d)) :
    resilientStep H C gradU gBar gradG υ γ z θHat =
      Optimization.metricProj (MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
        (z - γ • (modPddraOp H gradU gBar gradG υ z + combinedPerturb H gBar gradG z θHat)) := by
  rw [honestPrimalSet, MonotoneOperator.metricProj_saddleSet
    (nonempty_primalProductSet (C := fun i : {i : Fin N // i ∈ H} ↦ C i.val)
      fun i ↦ hne i.val i.property)
    (isClosed_primalProductSet fun i ↦ hcl i.val i.property)
    (convex_primalProductSet fun i ↦ hcv i.val i.property)
    (nonempty_dualNonnegSet T) (isClosed_dualNonnegSet T) (convex_dualNonnegSet T)]
  rw [WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd,
    WithLp.add_fst, WithLp.add_snd]
  rw [metricProj_primalProductSet (C := fun i : {i : Fin N // i ∈ H} ↦ C i.val)
    (fun i ↦ hne i.val i.property) (fun i ↦ hcl i.val i.property)
    (fun i ↦ hcv i.val i.property), metricProj_dualNonnegSet]
  rw [modPddraOp, MonotoneOperator.saddleOp_fst, MonotoneOperator.saddleOp_snd]
  simp only [resilientStep, resilientPrimalStep, resilientDualStep, combinedPerturb,
    WithLp.fst, WithLp.snd, WithLp.ofLp_toLp]
  congr 1
  refine Prod.ext ?_ ?_
  · refine PiLp.ext fun i ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, modRegGradTheta_apply,
      primalPerturb_apply]
    congr 1
    congr 1
    have hsum :
        (1 / (N : ℝ)) • ∑ t : Fin T, z.ofLp.2 t • gradG t (honestScaledAvg H z.ofLp.1) +
          (1 / (N : ℝ)) • ∑ t : Fin T,
            z.ofLp.2 t • (gradG t (((H.card : ℝ) / (N : ℝ)) • θHat) -
              gradG t (honestScaledAvg H z.ofLp.1)) =
          (1 / (N : ℝ)) • ∑ t : Fin T,
            z.ofLp.2 t • gradG t (((H.card : ℝ) / (N : ℝ)) • θHat) := by
      rw [← smul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smul_sub, add_sub_cancel]
    rw [add_assoc, hsum]
  · refine PiLp.ext fun t ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
      modRegGradLambda_apply, dualPerturb_apply, smul_eq_mul]
    congr 1
    ring

/-- **Part 2 of Lemma 2 (`\label{obs:pda}`, `\eqref{eq:bd_prm}`):** under Assumption H1 (`∇ḡ_t` is
`L`-Lipschitz, `0 ≤ L`) and uniform dual bound `0 ≤ λ_t ≤ λBar` (`0 ≤ λBar`), the primal
perturbation satisfies `‖e_θ‖ ≤ λBar * L * T * ‖θHat - \overline{θ}_H‖` (and in fact the sharper
bound `(√|H| * |H| / N^2) * λBar * L * T * ‖θHat - \overline{θ}_H‖`). -/
theorem norm_primalPerturb_le {N d T : ℕ} [NeZero N] {H : Finset (Fin N)} (hHne : H.Nonempty)
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L lamBar : ℝ} (hL0 : 0 ≤ L) (hlamBar : 0 ≤ lamBar)
    (hL : ∀ t x y, ‖gradG t x - gradG t y‖ ≤ L * ‖x - y‖)
    {θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d))}
    {lam : EuclideanSpace ℝ (Fin T)} (hlam_nn : ∀ t : Fin T, 0 ≤ lam t)
    (hlam_le : ∀ t : Fin T, lam t ≤ lamBar)
    (θHat : EuclideanSpace ℝ (Fin d)) :
    ‖primalPerturb H gradG θH lam θHat‖ ≤
      lamBar * L * (T : ℝ) * ‖θHat - honestProfileMean H θH‖ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hH_le_N : (H.card : ℝ) ≤ (N : ℝ) := by
    have hcard : H.card ≤ Fintype.card (Fin N) := Finset.card_le_univ H
    simpa only [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hcard
  have hratio_le1 : (H.card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hH_le_N
  have hblock : ∀ i : {i : Fin N // i ∈ H},
      ‖primalPerturb H gradG θH lam θHat i‖ ≤
        (lamBar * L * (T : ℝ) / (N : ℝ)) * ‖θHat - honestProfileMean H θH‖ := by
    intro i
    rw [primalPerturb_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    have harg :
        ‖((H.card : ℝ) / (N : ℝ)) • θHat - honestScaledAvg H θH‖ ≤
          ‖θHat - honestProfileMean H θH‖ := by
      rw [honestScaledAvg_eq_ratio_smul_mean hHne, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) hratio_le1
    have hsum :
        ‖∑ t : Fin T, lam t • (gradG t (((H.card : ℝ) / (N : ℝ)) • θHat) -
            gradG t (honestScaledAvg H θH))‖ ≤
          (T : ℝ) * (lamBar * (L * ‖θHat - honestProfileMean H θH‖)) := by
      calc
        ‖∑ t : Fin T, lam t • (gradG t (((H.card : ℝ) / (N : ℝ)) • θHat) -
            gradG t (honestScaledAvg H θH))‖
          ≤ ∑ t : Fin T, ‖lam t • (gradG t (((H.card : ℝ) / (N : ℝ)) • θHat) -
              gradG t (honestScaledAvg H θH))‖ := norm_sum_le _ _
        _ ≤ ∑ _t : Fin T, lamBar * (L * ‖θHat - honestProfileMean H θH‖) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hlam_nn t)]
            have hgt :
                ‖gradG t (((H.card : ℝ) / (N : ℝ)) • θHat) - gradG t (honestScaledAvg H θH)‖ ≤
                  L * ‖θHat - honestProfileMean H θH‖ :=
              (hL t _ _).trans (mul_le_mul_of_nonneg_left harg hL0)
            exact mul_le_mul (hlam_le t) hgt (norm_nonneg _) hlamBar
        _ = (T : ℝ) * (lamBar * (L * ‖θHat - honestProfileMean H θH‖)) := by simp
    calc
      1 / (N : ℝ) * ‖∑ t : Fin T, lam t • (gradG t (((H.card : ℝ) / (N : ℝ)) • θHat) -
          gradG t (honestScaledAvg H θH))‖
        ≤ 1 / (N : ℝ) * ((T : ℝ) * (lamBar * (L * ‖θHat - honestProfileMean H θH‖))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (lamBar * L * (T : ℝ) / (N : ℝ)) * ‖θHat - honestProfileMean H θH‖ := by ring
  set M := (lamBar * L * (T : ℝ) / (N : ℝ)) * ‖θHat - honestProfileMean H θH‖
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  have hsq : ‖primalPerturb H gradG θH lam θHat‖ ^ 2 ≤
      (lamBar * L * (T : ℝ) * ‖θHat - honestProfileMean H θH‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum_sq : ∑ i : {i : Fin N // i ∈ H}, ‖primalPerturb H gradG θH lam θHat i‖ ^ 2 ≤
        (H.card : ℝ) * M ^ 2 := by
      calc
        ∑ i : {i : Fin N // i ∈ H}, ‖primalPerturb H gradG θH lam θHat i‖ ^ 2
          ≤ ∑ _i : {i : Fin N // i ∈ H}, M ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hblock i) 2
        _ = (H.card : ℝ) * M ^ 2 := by simp
    have hH_le_N2 : (H.card : ℝ) / (N : ℝ) ^ 2 ≤ 1 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
      have hle : (H.card : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      exact (div_le_one (sq_pos_of_pos hN_pos)).mpr hle
    have hM_eq : (H.card : ℝ) * M ^ 2 =
        ((H.card : ℝ) / (N : ℝ) ^ 2) *
          (lamBar * L * (T : ℝ) * ‖θHat - honestProfileMean H θH‖) ^ 2 := by
      dsimp only [M]
      field_simp [hN_pos.ne']
    calc
      ∑ i : {i : Fin N // i ∈ H}, ‖primalPerturb H gradG θH lam θHat i‖ ^ 2
        ≤ (H.card : ℝ) * M ^ 2 := hsum_sq
      _ = ((H.card : ℝ) / (N : ℝ) ^ 2) *
            (lamBar * L * (T : ℝ) * ‖θHat - honestProfileMean H θH‖) ^ 2 := hM_eq
      _ ≤ 1 * (lamBar * L * (T : ℝ) * ‖θHat - honestProfileMean H θH‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hH_le_N2 (sq_nonneg _)
      _ = (lamBar * L * (T : ℝ) * ‖θHat - honestProfileMean H θH‖) ^ 2 := one_mul _
  have hrhs0 : 0 ≤ lamBar * L * (T : ℝ) * ‖θHat - honestProfileMean H θH‖ := by positivity
  nlinarith [norm_nonneg (primalPerturb H gradG θH lam θHat)]

/-- **Part 3 of Lemma 2 (`\label{obs:pda}`, `\eqref{eq:bd_lambda}`):** under Assumption H1
(`‖∇ḡ_t(x)‖ ≤ B`), each `ḡ_t` is `B`-Lipschitz by the mean value inequality, so the dual
perturbation satisfies `‖e_λ‖ ≤ B * T * ‖θHat - \overline{θ}_H‖` (and even `B * √T * ‖·‖`). -/
theorem norm_dualPerturb_le {N d T : ℕ} [NeZero N] {H : Finset (Fin N)} (hHne : H.Nonempty)
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℝ} (hB0 : 0 ≤ B)
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    (hB : ∀ t x, ‖gradG t x‖ ≤ B)
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)))
    (θHat : EuclideanSpace ℝ (Fin d)) :
    ‖dualPerturb H gBar θH θHat‖ ≤ B * (T : ℝ) * ‖θHat - honestProfileMean H θH‖ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hH_le_N : (H.card : ℝ) ≤ (N : ℝ) := by
    have hcard : H.card ≤ Fintype.card (Fin N) := Finset.card_le_univ H
    simpa only [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hcard
  have hratio_le1 : (H.card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hH_le_N
  have harg :
      ‖((H.card : ℝ) / (N : ℝ)) • θHat - honestScaledAvg H θH‖ ≤
        ‖θHat - honestProfileMean H θH‖ := by
    rw [honestScaledAvg_eq_ratio_smul_mean hHne, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) hratio_le1
  have hcoord : ∀ t : Fin T,
      ‖dualPerturb H gBar θH θHat t‖ ≤ B * ‖θHat - honestProfileMean H θH‖ := by
    intro t
    have hlip := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := gBar t) (f' := fun x ↦ innerSL ℝ (gradG t x)) (s := univ) (C := B)
      (fun x _ ↦ (hg_grad t x).hasFDerivWithinAt)
      (fun x _ ↦ by simpa only [innerSL_apply_norm] using hB t x)
      convex_univ (mem_univ (honestScaledAvg H θH))
      (mem_univ (((H.card : ℝ) / (N : ℝ)) • θHat))
    have hlip' : ‖dualPerturb H gBar θH θHat t‖ ≤
        B * ‖((H.card : ℝ) / (N : ℝ)) • θHat - honestScaledAvg H θH‖ := hlip
    exact hlip'.trans (mul_le_mul_of_nonneg_left harg hB0)
  have hsq : ‖dualPerturb H gBar θH θHat‖ ^ 2 ≤
      (B * (T : ℝ) * ‖θHat - honestProfileMean H θH‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hT_le_T2 : (T : ℝ) ≤ (T : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos T with rfl | hTpos
      · simp
      · have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTpos
        nlinarith
    calc
      ∑ t : Fin T, ‖dualPerturb H gBar θH θHat t‖ ^ 2
        ≤ ∑ _t : Fin T, (B * ‖θHat - honestProfileMean H θH‖) ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord t) 2
      _ = (T : ℝ) * (B * ‖θHat - honestProfileMean H θH‖) ^ 2 := by simp
      _ ≤ (T : ℝ) ^ 2 * (B * ‖θHat - honestProfileMean H θH‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hT_le_T2 (sq_nonneg _)
      _ = (B * (T : ℝ) * ‖θHat - honestProfileMean H θH‖) ^ 2 := by ring
  have hrhs0 : 0 ≤ B * (T : ℝ) * ‖θHat - honestProfileMean H θH‖ := by positivity
  nlinarith [norm_nonneg (dualPerturb H gBar θH θHat)]

/-- Combined total perturbation energy `E_k = ‖e_θ‖^2 + ‖e_λ‖^2` bounded in terms of the robust
mean estimation error `‖θHat - \overline{θ}_H‖ ^ 2`. -/
theorem totalPerturbSq_le {N d T : ℕ} [NeZero N] {H : Finset (Fin N)} (hHne : H.Nonempty)
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B L lamBar : ℝ} (hB0 : 0 ≤ B) (hL0 : 0 ≤ L) (hlamBar : 0 ≤ lamBar)
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    (hB : ∀ t x, ‖gradG t x‖ ≤ B)
    (hL : ∀ t x y, ‖gradG t x - gradG t y‖ ≤ L * ‖x - y‖)
    {z : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hlam_nn : ∀ t : Fin T, 0 ≤ z.snd t) (hlam_le : ∀ t : Fin T, z.snd t ≤ lamBar)
    (θHat : EuclideanSpace ℝ (Fin d)) :
    ‖combinedPerturb H gBar gradG z θHat‖ ^ 2 ≤
      ((lamBar * L * (T : ℝ)) ^ 2 + (B * (T : ℝ)) ^ 2) *
        ‖θHat - honestProfileMean H z.fst‖ ^ 2 := by
  rw [norm_combinedPerturb_sq]
  have hp : ‖primalPerturb H gradG z.fst z.snd θHat‖ ^ 2 ≤
      (lamBar * L * (T : ℝ) * ‖θHat - honestProfileMean H z.fst‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_primalPerturb_le hHne hL0 hlamBar hL hlam_nn hlam_le θHat) 2
  have hd : ‖dualPerturb H gBar z.fst θHat‖ ^ 2 ≤
      (B * (T : ℝ) * ‖θHat - honestProfileMean H z.fst‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_dualPerturb_le hHne hB0 hg_grad hB z.fst θHat) 2
  linarith [show (lamBar * L * (T : ℝ) * ‖θHat - honestProfileMean H z.fst‖) ^ 2 +
      (B * (T : ℝ) * ‖θHat - honestProfileMean H z.fst‖) ^ 2 =
      ((lamBar * L * (T : ℝ)) ^ 2 + (B * (T : ℝ)) ^ 2) *
        ‖θHat - honestProfileMean H z.fst‖ ^ 2 by ring]

end ResilientPDAAndLemma2

section Theorem1MainConvergence

private lemma isClosed_honestSaddleSet {N d T : ℕ} {H : Finset (Fin N)}
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hcl : ∀ i ∈ H, IsClosed (C i)) :
    IsClosed (MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T)) :=
  MonotoneOperator.isClosed_saddleSet
    (isClosed_primalProductSet fun i ↦ hcl i.val i.property) (isClosed_dualNonnegSet T)

private lemma convex_honestSaddleSet {N d T : ℕ} {H : Finset (Fin N)}
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hcv : ∀ i ∈ H, Convex ℝ (C i)) :
    Convex ℝ (MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T)) :=
  MonotoneOperator.convex_saddleSet
    (convex_primalProductSet fun i ↦ hcv i.val i.property) (convex_dualNonnegSet T)

private lemma isVariationalInequalitySol_modPddraOp {N d T : ℕ} {H : Finset (Fin N)}
    (hHne : H.Nonempty)
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i ∈ H, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i ∈ H, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (gBar t))
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i ∈ H, (C i).Nonempty) (hcv : ∀ i ∈ H, Convex ℝ (C i))
    {υ : ℝ} (hυ : 0 ≤ υ)
    {zStar : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
    (hzStar_sp : IsSaddlePointOn (honestPrimalSet H C) (dualNonnegSet T)
      (modRegLagrangian H U gBar υ) zStar.fst zStar.snd) :
    GameTheory.IsVariationalInequalitySol
      (MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
      (modPddraOp H gradU gBar gradG υ) zStar := by
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hHne.card_pos
  have hH_ge : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hHne.card_pos
  have hμ : 0 ≤ υ / (H.card : ℝ) := div_nonneg hυ hH_pos.le
  have hmod_le : υ / (H.card : ℝ) ≤ υ := div_le_self hυ hH_ge
  exact (MonotoneOperator.isVariationalInequalitySol_saddleOp_iff_isSaddlePointOn
    (nonempty_honestPrimalSet hne) (nonempty_dualNonnegSet T) hμ
    (fun _ hlam ↦ strongConvexOn_modRegLagrangian_primal H hU_cv hg_cv υ hlam
      (honestPrimalSet H C) (convex_honestPrimalSet hcv))
    (fun lam _ θ _ ↦
      (hasFDerivAt_modRegLagrangian_primal H hU_grad hg_grad υ θ lam).hasFDerivWithinAt)
    (fun θ _ ↦ (strongConvexOn_modRegLagrangian_dual H U gBar υ θ (dualNonnegSet T)
      (convex_dualNonnegSet T)).mono hmod_le)
    (fun θ _ lam _ ↦ (hasFDerivAt_modRegLagrangian_dual H U gBar υ θ lam).hasFDerivWithinAt)
    hzStar_mem).mpr hzStar_sp

private lemma thm1_setup {N d T : ℕ} {H : Finset (Fin N)} (hHne : H.Nonempty)
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i ∈ H, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i ∈ H, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (gBar t))
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i ∈ H, (C i).Nonempty) (hcl : ∀ i ∈ H, IsClosed (C i))
    (hcv : ∀ i ∈ H, Convex ℝ (C i))
    {υ : ℝ} (γ : ℝ) (hυ : 0 < υ)
    {zStar : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
    (hzStar_sp : IsSaddlePointOn (honestPrimalSet H C) (dualNonnegSet T)
      (modRegLagrangian H U gBar υ) zStar.fst zStar.snd)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (θHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    let K := MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T)
    let z := resilientIter H C gradU gBar gradG υ γ z₀ θHat
    IsClosed K ∧ Convex ℝ K ∧ 0 < υ / (H.card : ℝ) ∧
      GameTheory.IsStronglyMonotoneOperatorOn K (υ / (H.card : ℝ))
        (modPddraOp H gradU gBar gradG υ) ∧
      GameTheory.IsVariationalInequalitySol K (modPddraOp H gradU gBar gradG υ) zStar ∧
      ∀ n, z (n + 1) = Optimization.metricProj K
        (z n - γ • (modPddraOp H gradU gBar gradG υ (z n) +
          combinedPerturb H gBar gradG (z n) (θHat n))) := by
  refine ⟨isClosed_honestSaddleSet hcl, convex_honestSaddleSet hcv,
    div_pos hυ (Nat.cast_pos.mpr hHne.card_pos),
    isStronglyMonotoneOperatorOn_modPddraOp hHne hU_cv hU_grad hg_cv hg_grad hυ.le hcv,
    isVariationalInequalitySol_modPddraOp hHne hU_cv hU_grad hg_cv hg_grad
      hne hcv hυ.le hzStar_mem hzStar_sp,
    fun n ↦ resilientStep_eq_metricProj H hne hcl hcv gradU gBar gradG υ γ _ (θHat n)⟩

/-- **Theorem 1, Part 1 (`\label{thm:main}`, `\eqref{eq:rate_E}`, repaired for general `|H| ≥ 1`):**
with strong-monotonicity modulus `μ = υ / |H|` and Lipschitz constant `L_Φ` of `modPddraOp`, every
resilient PD-DRA iteration `z^{(k+1)}` satisfies
`‖z^{(k+1)} - zStar‖ ^ 2 ≤ (1 - γ * μ + 2 * γ ^ 2 * L_Φ ^ 2) * ‖z^{(k)} - zStar‖ ^ 2 +`
`(4 * γ / μ + 2 * γ ^ 2) * E_k`, where `E_k = ‖e_θ^{(k)}‖ ^ 2 + ‖e_λ^{(k)}‖ ^ 2`. -/
theorem thm1_resilient_pddra_one_step {N d T : ℕ} {H : Finset (Fin N)} (hHne : H.Nonempty)
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i ∈ H, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i ∈ H, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (gBar t))
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i ∈ H, (C i).Nonempty) (hcl : ∀ i ∈ H, IsClosed (C i))
    (hcv : ∀ i ∈ H, Convex ℝ (C i))
    {υ L_Φ γ : ℝ} (hυ : 0 < υ) (hL0 : 0 ≤ L_Φ) (hγ : 0 < γ)
    (hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T),
      ‖modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂‖ ≤
        L_Φ * ‖z₁ - z₂‖)
    {zStar : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
    (hzStar_sp : IsSaddlePointOn (honestPrimalSet H C) (dualNonnegSet T)
      (modRegLagrangian H U gBar υ) zStar.fst zStar.snd)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hz₀ : z₀ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
    (θHat : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let μ := υ / (H.card : ℝ)
    let z := resilientIter H C gradU gBar gradG υ γ z₀ θHat
    ‖z (k + 1) - zStar‖ ^ 2 ≤
      (1 - γ * μ + 2 * γ ^ 2 * L_Φ ^ 2) * ‖z k - zStar‖ ^ 2 +
        (4 * γ / μ + 2 * γ ^ 2) *
          (‖primalPerturb H gradG (z k).fst (z k).snd (θHat k)‖ ^ 2 +
            ‖dualPerturb H gBar (z k).fst (θHat k)‖ ^ 2) := by
  intro μ z
  obtain ⟨hKcl, hKcv, hμ, hstrong, hsol, hiter⟩ :=
    thm1_setup hHne hU_cv hU_grad hg_cv hg_grad hne hcl hcv γ hυ hzStar_mem hzStar_sp θHat
  have hKne : (MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T)).Nonempty :=
    MonotoneOperator.nonempty_saddleSet
      (nonempty_primalProductSet fun i ↦ hne i.val i.property) (nonempty_dualNonnegSet T)
  have hmem := MonotoneOperator.mem_of_perturbed_proj_iter hKcl hKcv hz₀ hiter k
  dsimp only [z, μ]
  rw [hiter k, ← norm_combinedPerturb_sq H gBar gradG (z k) (θHat k)]
  exact MonotoneOperator.norm_metricProj_sub_smul_add_sq_le hKne hKcl hKcv hμ hL0 hstrong hlip
    hsol hmem (combinedPerturb H gBar gradG (z k) (θHat k)) hγ

/-- **Theorem 1, finite-horizon rate bound:** under `γ < μ / (2 * L_Φ ^ 2)`
and uniform perturbation energy bound `E_k ≤ Ebar` (`0 ≤ Ebar`), for every `k : ℕ`,
`‖z^{(k)} - zStar‖ ^ 2 ≤ (max 0 (1 - γ * μ + 2 * γ ^ 2 * L_Φ ^ 2)) ^ k * ‖z^{(0)} - zStar‖ ^ 2 +`
`((4 / μ + 2 * γ) / (μ - 2 * γ * L_Φ ^ 2)) * Ebar`. -/
theorem thm1_resilient_pddra_finite_horizon {N d T : ℕ} {H : Finset (Fin N)} (hHne : H.Nonempty)
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i ∈ H, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i ∈ H, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (gBar t))
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i ∈ H, (C i).Nonempty) (hcl : ∀ i ∈ H, IsClosed (C i))
    (hcv : ∀ i ∈ H, Convex ℝ (C i))
    {υ L_Φ γ Ebar : ℝ} (hυ : 0 < υ) (hL0 : 0 ≤ L_Φ) (hγ : 0 < γ)
    (hγ_step : 2 * γ * L_Φ ^ 2 < υ / (H.card : ℝ)) (hEbar : 0 ≤ Ebar)
    (hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T),
      ‖modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂‖ ≤
        L_Φ * ‖z₁ - z₂‖)
    {zStar : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
    (hzStar_sp : IsSaddlePointOn (honestPrimalSet H C) (dualNonnegSet T)
      (modRegLagrangian H U gBar υ) zStar.fst zStar.snd)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hz₀ : z₀ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
    (θHat : ℕ → EuclideanSpace ℝ (Fin d))
    (hE : ∀ k,
      let z := resilientIter H C gradU gBar gradG υ γ z₀ θHat
      ‖primalPerturb H gradG (z k).fst (z k).snd (θHat k)‖ ^ 2 +
        ‖dualPerturb H gBar (z k).fst (θHat k)‖ ^ 2 ≤ Ebar) (k : ℕ) :
    let μ := υ / (H.card : ℝ)
    let z := resilientIter H C gradU gBar gradG υ γ z₀ θHat
    ‖z k - zStar‖ ^ 2 ≤
      (max 0 (1 - γ * μ + 2 * γ ^ 2 * L_Φ ^ 2)) ^ k * ‖z₀ - zStar‖ ^ 2 +
        ((4 / μ + 2 * γ) / (μ - 2 * γ * L_Φ ^ 2)) * Ebar := by
  intro μ z
  obtain ⟨hKcl, hKcv, hμ, hstrong, hsol, hiter⟩ :=
    thm1_setup hHne hU_cv hU_grad hg_cv hg_grad hne hcl hcv γ hυ hzStar_mem hzStar_sp θHat
  have he : ∀ n, ‖combinedPerturb H gBar gradG (z n) (θHat n)‖ ^ 2 ≤ Ebar := fun n ↦ by
    rw [norm_combinedPerturb_sq]
    exact hE n
  exact MonotoneOperator.norm_sub_sq_le_of_perturbed_proj_iter hKcl hKcv hμ hL0 hstrong hlip hsol
    hz₀ hiter hγ hγ_step hEbar he k

/-- **Theorem 1, Part 2 (`\label{thm:main}`, `\eqref{eq:upperbd_E}`, repaired for general
`|H| ≥ 1`):** asymptotic neighborhood bound
`Filter.limsup (fun k ↦ ‖z^{(k)} - zStar‖ ^ 2) Filter.atTop ≤`
`((4 / μ + 2 * γ) / (μ - 2 * γ * L_Φ ^ 2)) * Ebar` with `μ = υ / |H|`. -/
theorem thm1_resilient_pddra_limsup {N d T : ℕ} {H : Finset (Fin N)} (hHne : H.Nonempty)
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i ∈ H, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i ∈ H, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (gBar t))
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i ∈ H, (C i).Nonempty) (hcl : ∀ i ∈ H, IsClosed (C i))
    (hcv : ∀ i ∈ H, Convex ℝ (C i))
    {υ L_Φ γ Ebar : ℝ} (hυ : 0 < υ) (hL0 : 0 ≤ L_Φ) (hγ : 0 < γ)
    (hγ_step : 2 * γ * L_Φ ^ 2 < υ / (H.card : ℝ)) (hEbar : 0 ≤ Ebar)
    (hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T),
      ‖modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂‖ ≤
        L_Φ * ‖z₁ - z₂‖)
    {zStar : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
    (hzStar_sp : IsSaddlePointOn (honestPrimalSet H C) (dualNonnegSet T)
      (modRegLagrangian H U gBar υ) zStar.fst zStar.snd)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hz₀ : z₀ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
    (θHat : ℕ → EuclideanSpace ℝ (Fin d))
    (hE : ∀ k,
      let z := resilientIter H C gradU gBar gradG υ γ z₀ θHat
      ‖primalPerturb H gradG (z k).fst (z k).snd (θHat k)‖ ^ 2 +
        ‖dualPerturb H gBar (z k).fst (θHat k)‖ ^ 2 ≤ Ebar) :
    let μ := υ / (H.card : ℝ)
    let z := resilientIter H C gradU gBar gradG υ γ z₀ θHat
    Filter.limsup (fun k ↦ ‖z k - zStar‖ ^ 2) Filter.atTop ≤
      ((4 / μ + 2 * γ) / (μ - 2 * γ * L_Φ ^ 2)) * Ebar := by
  intro μ z
  obtain ⟨hKcl, hKcv, hμ, hstrong, hsol, hiter⟩ :=
    thm1_setup hHne hU_cv hU_grad hg_cv hg_grad hne hcl hcv γ hυ hzStar_mem hzStar_sp θHat
  have he : ∀ n, ‖combinedPerturb H gBar gradG (z n) (θHat n)‖ ^ 2 ≤ Ebar := fun n ↦ by
    rw [norm_combinedPerturb_sq]
    exact hE n
  exact MonotoneOperator.limsup_norm_sq_le_of_perturbed_proj_iter hKcl hKcv hμ hL0 hstrong hlip
    hsol hz₀ hiter hγ hγ_step hEbar he

/-- Exact `|H| = 1` specialization of Theorem 1 recovering the literal
constants `1 - γ * υ + 2 * γ ^ 2 * L_Φ ^ 2` and `((4 / υ + 2 * γ) / (υ - 2 * γ * L_Φ ^ 2)) * Ebar`.
-/
theorem thm1_resilient_pddra_card_one {N d T : ℕ} {H : Finset (Fin N)} (hHcard : H.card = 1)
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i ∈ H, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i ∈ H, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (gBar t))
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i ∈ H, (C i).Nonempty) (hcl : ∀ i ∈ H, IsClosed (C i))
    (hcv : ∀ i ∈ H, Convex ℝ (C i))
    {υ L_Φ γ Ebar : ℝ} (hυ : 0 < υ) (hL0 : 0 ≤ L_Φ) (hγ : 0 < γ)
    (hγ_step : 2 * γ * L_Φ ^ 2 < υ) (hEbar : 0 ≤ Ebar)
    (hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T),
      ‖modPddraOp H gradU gBar gradG υ z₁ - modPddraOp H gradU gBar gradG υ z₂‖ ≤
        L_Φ * ‖z₁ - z₂‖)
    {zStar : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
    (hzStar_sp : IsSaddlePointOn (honestPrimalSet H C) (dualNonnegSet T)
      (modRegLagrangian H U gBar υ) zStar.fst zStar.snd)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hz₀ : z₀ ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T))
    (θHat : ℕ → EuclideanSpace ℝ (Fin d))
    (hE : ∀ k,
      let z := resilientIter H C gradU gBar gradG υ γ z₀ θHat
      ‖primalPerturb H gradG (z k).fst (z k).snd (θHat k)‖ ^ 2 +
        ‖dualPerturb H gBar (z k).fst (θHat k)‖ ^ 2 ≤ Ebar) :
    let z := resilientIter H C gradU gBar gradG υ γ z₀ θHat
    (∀ k, ‖z (k + 1) - zStar‖ ^ 2 ≤
        (1 - γ * υ + 2 * γ ^ 2 * L_Φ ^ 2) * ‖z k - zStar‖ ^ 2 +
          (4 * γ / υ + 2 * γ ^ 2) *
            (‖primalPerturb H gradG (z k).fst (z k).snd (θHat k)‖ ^ 2 +
              ‖dualPerturb H gBar (z k).fst (θHat k)‖ ^ 2)) ∧
      Filter.limsup (fun k ↦ ‖z k - zStar‖ ^ 2) Filter.atTop ≤
        ((4 / υ + 2 * γ) / (υ - 2 * γ * L_Φ ^ 2)) * Ebar := by
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hcard1 : (H.card : ℝ) = 1 := by exact_mod_cast hHcard
  have hstep' : 2 * γ * L_Φ ^ 2 < υ / (H.card : ℝ) := by simpa [hcard1] using hγ_step
  refine ⟨fun k ↦ ?_, ?_⟩
  · simpa [hcard1] using thm1_resilient_pddra_one_step hHne hU_cv hU_grad hg_cv hg_grad
      hne hcl hcv hυ hL0 hγ hlip hzStar_mem hzStar_sp hz₀ θHat k
  · simpa [hcard1] using thm1_resilient_pddra_limsup hHne hU_cv hU_grad hg_cv hg_grad
      hne hcl hcv hυ hL0 hγ hstep' hEbar hlip hzStar_mem hzStar_sp hz₀ θHat hE

end Theorem1MainConvergence

end Papers.arxiv_1904_02638
