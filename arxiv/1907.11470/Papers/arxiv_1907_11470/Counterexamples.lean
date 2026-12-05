module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Jaiswal, D. Bahuguna, "Study of
   fractional evolution equations involving Hilfer fractional derivative of order $1<\gamma<2$
   and type $0 \leq \delta \leq 1$", arXiv:1907.11470, https://arxiv.org/abs/1907.11470.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_11470.SemilinearExistence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Counterexamples to the Literal Radius Condition `(H5)` for $T > 1$

Compiling real-carrier counterexamples for `arXiv:1907.11470` (Anjali Jaiswal and D. Bahuguna,
*Study of fractional evolution equations involving Hilfer fractional derivative of order
$1 < \gamma < 2$ and type $0 \leq \delta \leq 1$*, `main.tex`, Section 5), proved under standard
Lean axioms.

## Mathematical summary

In `main.tex` line 607, Hypothesis `(H5)` omits the factor $T$ on the $\|\omega_2\|$ term (cf.
the sharp condition `HasRadiusBound` in `SemilinearExistence.lean`, which agrees with literal
`(H5)` whenever $T \le 1$ or $\omega_2 = 0$). On the scalar Banach space $X = \mathbb{R}$ with
order $\gamma = 3/2$, type $\delta = 1$, horizon $T = 4$, and the constant fractional cosine
family $C(t) = \mathrm{id}_{\mathbb{R}}$ ($t > 0$, zero generator $\mathcal{A} = 0$, $M = 1$):

1. **Counterexample A** ($\omega_1 = 0$, $\omega_2 = 1$, $\eta = 0$, $m = 0$, $r = 1$, $k = 0$):
   all hypotheses `(H1)`–`(H4)`, literal `(H5)`, and `(H6)` hold simultaneously, yet the rescaled
   operator `rescaledMildOp` fails to map the closed unit ball $B_1([0, 4])$ into itself (refuting
   the self-map claim of Lemma 8, line 722) and no mild solution exists in $B_1^Y((0, 4])$
   (refuting Theorem 5, line 746).
2. **Counterexample B** ($\omega_1 = 0$, $\omega_2 = 1$, $r = 1$, $m = 0$, $k = 1/1000$,
   $\eta(t, x) = 100 \max(x - 1, 0)^2$): all hypotheses `(H1)`, `(H3)`, `(H4)`, literal `(H5)`,
   `(H7)`, and the contraction smallness inequality $\frac{M}{\Gamma(\gamma)}
   T^{2 - \delta(2 - \gamma)} k < 1$ of Theorem 6 (line 813) hold simultaneously, yet finite-time
   blow-up along $t_k = 4 - 2^{-k}$ rules out the existence of any mild solution $\omega :
   \mathbb{R} \to \mathbb{R}$ on $(0, 4]$.

## Main declarations

- `HasLiteralPaperH5`, `hasLiteralPaperH5_def`, `hasLiteralPaperH5_iff`: literal equality
  form of Hypothesis `(H5)`.
- `unitScalarCosineCLM`, `isFractionalCosineFamily_unitScalarCosineCLM`,
  `hasCosineGrowthBound_unitScalarCosineCLM`, `associatedSineCLM_unitScalarCosineCLM_of_nonneg`,
  `propagatorPCLM_unitScalarCosineCLM_of_pos`, `continuousOn_propagatorPCLM_unitScalarCosineCLM`:
  scalar fractional cosine family and closed-form sine and propagator families.
- `counterexampleA_hypotheses`, `not_mapsTo_rescaledMildOp_of_literalH5`,
  `not_exists_mildSolution_in_weightedBall_of_literalH5`: Counterexample A.
- `blowupNonlinear`, `counterexampleB_hypotheses`,
  `not_exists_semilinearMildSolution_blowupNonlinear`: Counterexample B.
-/

@[expose] public section

namespace Papers.arxiv_1907_11470

open Bornology Filter MeasureTheory Metric Set
open scoped Topology

/-! ### Literal `(H5)` Predicate and Scalar Fractional Cosine Family -/

section LiteralH5AndScalarFamily

/-- Literal radius equality condition `(H5)` without the factor $T$ on the $\|\omega_2\|$ term. -/
def HasLiteralPaperH5 {X : Type*} [NormedAddCommGroup X] (γ δ T M r : ℝ) (ω₁ ω₂ : X)
    (m : ℝ → ℝ) : Prop :=
  0 < r ∧
    M * ‖ω₁‖ + M / (γ + δ * (2 - γ) - 1) * ‖ω₂‖ +
      M * Real.Gamma (γ + δ * (2 - γ) - 1) * T ^ (1 - δ * (2 - γ)) / Real.Gamma γ *
        (∫ s in Ioc 0 T, m s) = r

lemma hasLiteralPaperH5_def {X : Type*} [NormedAddCommGroup X] (γ δ T M r : ℝ) (ω₁ ω₂ : X)
    (m : ℝ → ℝ) :
    HasLiteralPaperH5 γ δ T M r ω₁ ω₂ m =
      (0 < r ∧
        M * ‖ω₁‖ + M / (γ + δ * (2 - γ) - 1) * ‖ω₂‖ +
          M * Real.Gamma (γ + δ * (2 - γ) - 1) * T ^ (1 - δ * (2 - γ)) / Real.Gamma γ *
            (∫ s in Ioc 0 T, m s) = r) := rfl

@[simp, grind =] theorem hasLiteralPaperH5_iff {X : Type*} [NormedAddCommGroup X]
    {γ δ T M r : ℝ} {ω₁ ω₂ : X} {m : ℝ → ℝ} :
    HasLiteralPaperH5 γ δ T M r ω₁ ω₂ m ↔
      0 < r ∧
        M * ‖ω₁‖ + M / (γ + δ * (2 - γ) - 1) * ‖ω₂‖ +
          M * Real.Gamma (γ + δ * (2 - γ) - 1) * T ^ (1 - δ * (2 - γ)) / Real.Gamma γ *
            (∫ s in Ioc 0 T, m s) = r := Iff.rfl

/-- Scalar constant fractional cosine family $C(t) = \mathrm{id}_{\mathbb{R}}$ for $t > 0$ (and
$0$ for $t \le 0$), corresponding to the zero generator on $\mathbb{R}$ at type $\delta = 1$. -/
noncomputable def unitScalarCosineCLM (t : ℝ) : ℝ →L[ℝ] ℝ := by
  classical exact if 0 < t then ContinuousLinearMap.id ℝ ℝ else 0

@[simp, grind =] theorem unitScalarCosineCLM_of_pos {t : ℝ} (ht : 0 < t) :
    unitScalarCosineCLM t = ContinuousLinearMap.id ℝ ℝ := by
  simp [unitScalarCosineCLM, ht]

@[simp, grind =] theorem unitScalarCosineCLM_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    unitScalarCosineCLM t = 0 := by
  simp [unitScalarCosineCLM, not_lt.mpr ht]

/-- `unitScalarCosineCLM` is a fractional cosine family of order $\gamma = 3/2$ and type
$\delta = 1$. -/
theorem isFractionalCosineFamily_unitScalarCosineCLM :
    IsFractionalCosineFamily (3 / 2) 1 unitScalarCosineCLM := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun t s ht hs ↦ ?_, fun t s ht hs x ↦ ?_⟩
  · exact (continuousOn_const (c := x)).congr fun t ht ↦ by simp [mem_Ioi.mp ht]
  · have hexp : (2 : ℝ) - 3 / 2 - 1 * (2 - 3 / 2) = 0 := by norm_num
    have hsin : (3 : ℝ) / 2 + 1 * (2 - 3 / 2) - 1 = 1 := by norm_num
    rw [hexp, hsin, Real.Gamma_one, inv_one, one_smul]
    exact tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ by
      simp [mem_Ioi.mp ht])
  · simp [ht, hs]
  · rw [show (3 : ℝ) / 2 + 1 * (2 - 3 / 2) - 1 = 1 by norm_num]
    simp [ht, hs]

/-- `unitScalarCosineCLM` satisfies `(H1)` with constant $M = 1$ at $\gamma = 3/2$, $\delta = 1$. -/
theorem hasCosineGrowthBound_unitScalarCosineCLM :
    HasCosineGrowthBound (3 / 2) 1 1 unitScalarCosineCLM := by
  refine ⟨zero_lt_one, fun t ht ↦ ?_⟩
  have hcos : (3 : ℝ) / 2 + 1 * (2 - 3 / 2) - 2 = 0 := by norm_num
  rw [unitScalarCosineCLM_of_pos ht, hcos, Real.rpow_zero, mul_one]
  exact ContinuousLinearMap.norm_id_le

/-- Closed form of the associated sine family: $S(t) = t \, \mathrm{id}_{\mathbb{R}}$ for
$t \ge 0$. -/
theorem associatedSineCLM_unitScalarCosineCLM_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    associatedSineCLM unitScalarCosineCLM t = t • ContinuousLinearMap.id ℝ ℝ := by
  ext
  rw [associatedSineCLM_apply_nonneg_of_growth (γ := 3 / 2) (δ := 1) (M := 1)
    (by norm_num) (by norm_num) (by norm_num)
    isFractionalCosineFamily_unitScalarCosineCLM.strongCont
    hasCosineGrowthBound_unitScalarCosineCLM ht 1, associatedSineFamilyVal_def]
  have hcongr : ∫ s in Ioc 0 t, unitScalarCosineCLM s 1 = ∫ _s in Ioc 0 t, (1 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hs.1]
  rw [hcongr, ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const, sub_zero]
  simp

/-- Closed form of the semilinear propagator:
$P_{3/2, 1}(t) = \frac{t^{1/2}}{\Gamma(3/2)} \mathrm{id}_{\mathbb{R}}$ for $t > 0$. -/
theorem propagatorPCLM_unitScalarCosineCLM_of_pos {t : ℝ} (ht : 0 < t) :
    propagatorPCLM (3 / 2) 1 unitScalarCosineCLM t =
      (t ^ ((1 : ℝ) / 2) / Real.Gamma (3 / 2)) • ContinuousLinearMap.id ℝ ℝ := by
  ext
  rw [propagatorPCLM_apply_of_growth (M := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) isFractionalCosineFamily_unitScalarCosineCLM.strongCont
    hasCosineGrowthBound_unitScalarCosineCLM ht 1, propagatorPVal_def, opRLIntegralVal_def]
  have hα : (1 : ℝ) - 1 * (2 - 3 / 2) = 1 / 2 := by norm_num
  have hα1 : (1 : ℝ) / 2 + 1 = 3 / 2 := by norm_num
  rw [hα, riemannLiouvilleIntegral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ by simp [hs.1],
    riemannLiouvilleIntegral_const (by norm_num) ht.le (1 : ℝ), sub_zero, hα1]
  simp

/-- `propagatorPCLM (3 / 2) 1 unitScalarCosineCLM` is continuous in the uniform operator topology
on $(0, \infty)$, verifying `(H2)`. -/
theorem continuousOn_propagatorPCLM_unitScalarCosineCLM :
    ContinuousOn (propagatorPCLM (3 / 2) 1 unitScalarCosineCLM) (Ioi 0) :=
  ((((continuousOn_id (s := Ioi (0 : ℝ))).rpow_const
    fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').div_const _).smul continuousOn_const).congr fun _ ht ↦
      propagatorPCLM_unitScalarCosineCLM_of_pos (mem_Ioi.mp ht)

private lemma gamma_three_halves_eq : Real.Gamma (3 / 2) = √Real.pi / 2 := by
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

private lemma gamma_three_halves_lt_one : Real.Gamma (3 / 2) < 1 := by
  rw [gamma_three_halves_eq]
  have hsq : √Real.pi < 2 := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h4 ▸ Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
  linarith

private lemma one_half_lt_gamma_three_halves : (1 : ℝ) / 2 < Real.Gamma (3 / 2) := by
  rw [gamma_three_halves_eq]
  have hsq : (1 : ℝ) < √Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  linarith

end LiteralH5AndScalarFamily

/-! ### Counterexample A: Zero Nonlinearity on $T = 4$ -/

section CounterexampleA

/-- The literal `(H5)` equality holds for $\gamma = 3/2$, $\delta = 1$, $T = 4$, $M = 1$,
$r = 1$, $\omega_1 = 0$, $\omega_2 = 1$, and $m = 0$. -/
theorem hasLiteralPaperH5_unitScalar :
    HasLiteralPaperH5 (3 / 2) 1 4 1 1 (0 : ℝ) (1 : ℝ) (fun _ ↦ 0) := by
  refine ⟨zero_lt_one, ?_⟩
  simp only [norm_zero, norm_one, integral_zero, mul_zero, add_zero]
  norm_num

/-- All hypotheses `(H1)`–`(H4)`, literal `(H5)`, and `(H6)` hold simultaneously for the scalar
data $\gamma = 3/2$, $\delta = 1$, $T = 4$, $M = 1$, $r = 1$, $k = 0$, $\omega_1 = 0$,
$\omega_2 = 1$, $\eta = 0$, $m = 0$. -/
theorem counterexampleA_hypotheses :
    IsFractionalCosineFamily (3 / 2) 1 unitScalarCosineCLM ∧
    HasCosineGrowthBound (3 / 2) 1 1 unitScalarCosineCLM ∧
    ContinuousOn (propagatorPCLM (3 / 2) 1 unitScalarCosineCLM) (Ioi 0) ∧
    IsCaratheodoryNonlinear 4 (fun _ _ ↦ (0 : ℝ)) ∧
    HasMajorantOnWeightedBall (3 / 2) 1 4 1 (fun _ ↦ 0) (fun _ _ ↦ (0 : ℝ)) ∧
    HasLiteralPaperH5 (3 / 2) 1 4 1 1 (0 : ℝ) (1 : ℝ) (fun _ ↦ 0) ∧
    HasMncBound 4 0 (fun _ _ ↦ (0 : ℝ)) := by
  refine ⟨isFractionalCosineFamily_unitScalarCosineCLM,
    hasCosineGrowthBound_unitScalarCosineCLM,
    continuousOn_propagatorPCLM_unitScalarCosineCLM,
    ⟨fun _ _ ↦ continuous_const, fun _ ↦ aestronglyMeasurable_const⟩,
    ⟨integrableOn_zero, Eventually.of_forall fun _ ↦ le_rfl,
      fun _ _ ↦ Eventually.of_forall fun _ ↦ by simp⟩,
    hasLiteralPaperH5_unitScalar,
    ⟨le_rfl, Eventually.of_forall fun _ D _ ↦ ?_⟩⟩
  have hsub : ((fun _ : ℝ ↦ (0 : ℝ)) '' D) ⊆ {0} := by
    rintro _ ⟨_, _, rfl⟩; exact mem_singleton 0
  have hle := hausdorffNoncompactness_mono hsub isBounded_singleton
  rw [hausdorffNoncompactness_singleton] at hle
  simpa using hle

/-- Under literal `(H5)` with $T = 4$, the rescaled mild-solution operator fails to map the closed
unit ball $B_1([0, 4])$ into itself. -/
theorem not_mapsTo_rescaledMildOp_of_literalH5 :
    ¬ MapsTo
        (rescaledMildOp (3 / 2) 1 4 unitScalarCosineCLM (0 : ℝ) (1 : ℝ) (fun _ _ ↦ 0))
        (closedBall 0 1) (closedBall 0 1) := by
  intro hmaps
  obtain ⟨hC, hH1, _, hH3, hH4, _, _⟩ := counterexampleA_hypotheses
  have h0 : (0 : C(Icc (0 : ℝ) 4, ℝ)) ∈ closedBall 0 1 := by simp
  have hmem := hmaps h0
  rw [mem_closedBall_zero_iff] at hmem
  let t₄ : Icc (0 : ℝ) 4 := ⟨4, by norm_num, le_rfl⟩
  have hle : ‖rescaledMildOp (3 / 2) 1 4 unitScalarCosineCLM (0 : ℝ) (1 : ℝ) (fun _ _ ↦ 0) 0 t₄‖ ≤
      1 := (ContinuousMap.norm_coe_le_norm _ t₄).trans hmem
  rw [rescaledMildOp_apply_of_mem_closedBall (M := 1) (r := 1) (m := fun _ ↦ 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hC hH1 hH3 hH4 h0 t₄, rescaledMildVal_of_pos (show (0 : ℝ) < (t₄ : ℝ) by norm_num)] at hle
  have hexp : (2 : ℝ) - 3 / 2 - 1 * (2 - 3 / 2) = 0 := by norm_num
  dsimp only [t₄] at hle
  rw [hexp, Real.rpow_zero, one_smul, map_zero, zero_add,
    associatedSineCLM_unitScalarCosineCLM_of_nonneg (by norm_num)] at hle
  simp only [map_zero, intervalIntegral.integral_zero, add_zero, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, Real.norm_eq_abs] at hle
  norm_num at hle

/-- Under literal `(H5)` with $T = 4$, no mild solution of the scalar Cauchy problem lies in the
weighted unit ball $B_1^Y((0, 4])$. -/
theorem not_exists_mildSolution_in_weightedBall_of_literalH5 :
    ¬ ∃ ω ∈ hilferWeightedBall (X := ℝ) (3 / 2) 1 4 1,
        IsSemilinearMildSolution 4 unitScalarCosineCLM
          (associatedSineCLM unitScalarCosineCLM)
          (propagatorPCLM (3 / 2) 1 unitScalarCosineCLM)
          (0 : ℝ) (1 : ℝ) (fun _ _ ↦ 0) ω := by
  rintro ⟨ω, ⟨hmem, hnorm⟩, ⟨_, _, heq⟩⟩
  have h4 : (4 : ℝ) ∈ Ioc (0 : ℝ) 4 := ⟨by norm_num, le_rfl⟩
  have hω4 : ω 4 = 4 := by
    rw [heq 4 h4, map_zero, zero_add,
      associatedSineCLM_unitScalarCosineCLM_of_nonneg (by norm_num)]
    simp
  have hbd := norm_rpow_smul_le_weightedContinuousNorm hmem h4
  have hexp : (1 - (1 : ℝ)) * (2 - 3 / 2) = 0 := by norm_num
  rw [sub_zero, hexp, Real.rpow_zero, one_smul, hω4, Real.norm_eq_abs] at hbd
  rw [hilferWeightedNorm_def] at hnorm
  linarith [abs_of_pos (show (0 : ℝ) < 4 by norm_num)]

end CounterexampleA

/-! ### Counterexample B: Global Nonexistence via Finite-Time Blow-Up -/

section CounterexampleB

/-- Locally vanishing superlinear forcing $\eta(t, x) = 100 \max(x - 1, 0)^2$ used to exhibit
finite-time blow-up outside the unit ball while vanishing identically inside it. -/
def blowupNonlinear (_t x : ℝ) : ℝ := 100 * (max (x - 1) 0) ^ 2

lemma blowupNonlinear_def (t x : ℝ) :
    blowupNonlinear t x = 100 * (max (x - 1) 0) ^ 2 := rfl

/-- Nonnegativity of `blowupNonlinear`. -/
theorem blowupNonlinear_nonneg (t x : ℝ) : 0 ≤ blowupNonlinear t x := by
  rw [blowupNonlinear_def]; positivity

/-- `blowupNonlinear` vanishes identically for $x \le 1$. -/
theorem blowupNonlinear_eq_zero_of_le_one {t x : ℝ} (hx : x ≤ 1) :
    blowupNonlinear t x = 0 := by
  rw [blowupNonlinear_def, max_eq_right (sub_nonpos.mpr hx)]
  norm_num

/-- Every element of the weighted unit ball $B_1^Y((0, 4])$ at $\gamma = 3/2$, $\delta = 1$
satisfies $|\omega(t)| \le 1$ on $(0, 4]$. -/
theorem abs_le_one_of_mem_hilferWeightedBall {ω : ℝ → ℝ}
    (hω : ω ∈ hilferWeightedBall (3 / 2) 1 4 1) {t : ℝ} (ht : t ∈ Ioc 0 4) :
    |ω t| ≤ 1 := by
  have hbd : ‖(t - 0) ^ ((1 - (1 : ℝ)) * (2 - 3 / 2)) • ω t‖ ≤ 1 :=
    (norm_rpow_smul_le_weightedContinuousNorm hω.1 ht).trans hω.2
  have hexp : (1 - (1 : ℝ)) * (2 - 3 / 2) = 0 := by norm_num
  simpa only [sub_zero, hexp, Real.rpow_zero, one_smul, Real.norm_eq_abs] using hbd

/-- `blowupNonlinear` vanishes pointwise along every trajectory in $B_1^Y((0, 4])$. -/
theorem blowupNonlinear_eq_zero_of_mem_hilferWeightedBall {ω : ℝ → ℝ}
    (hω : ω ∈ hilferWeightedBall (3 / 2) 1 4 1) {t : ℝ} (ht : t ∈ Ioc 0 4) :
    blowupNonlinear t (ω t) = 0 :=
  blowupNonlinear_eq_zero_of_le_one
    ((le_abs_self (ω t)).trans (abs_le_one_of_mem_hilferWeightedBall hω ht))

/-- `blowupNonlinear` satisfies the Carathéodory condition `(H3)` on $(0, 4]$. -/
theorem isCaratheodoryNonlinear_blowupNonlinear :
    IsCaratheodoryNonlinear 4 blowupNonlinear := by
  refine ⟨fun _ _ ↦ ?_, fun _ ↦ aestronglyMeasurable_const⟩
  change Continuous fun x : ℝ ↦ 100 * (max (x - 1) 0) ^ 2
  exact continuous_const.mul (((continuous_id.sub continuous_const).max continuous_const).pow 2)

/-- `blowupNonlinear` satisfies `(H4)` on $B_1^Y((0, 4])$ with the zero majorant $m = 0$. -/
theorem hasMajorantOnWeightedBall_blowupNonlinear :
    HasMajorantOnWeightedBall (3 / 2) 1 4 1 (fun _ ↦ 0) blowupNonlinear := by
  refine ⟨integrableOn_zero, Eventually.of_forall fun _ ↦ le_rfl, fun ω hω ↦ ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [blowupNonlinear_eq_zero_of_mem_hilferWeightedBall hω ht, norm_zero]

/-- `blowupNonlinear` satisfies the weighted Lipschitz condition `(H7)` on $B_1^Y((0, 4])$ with
constant $k = 1/1000$. -/
theorem hasWeightedLipschitzOnBall_blowupNonlinear :
    HasWeightedLipschitzOnBall (3 / 2) 1 4 1 (1 / 1000) blowupNonlinear := by
  refine ⟨by norm_num, fun ω hω v hv t ht ↦ ?_⟩
  rw [blowupNonlinear_eq_zero_of_mem_hilferWeightedBall hω ht,
    blowupNonlinear_eq_zero_of_mem_hilferWeightedBall hv ht, sub_self, norm_zero]
  exact mul_nonneg (by norm_num) (weightedContinuousNorm_nonneg _ _ _ _)

/-- The Lipschitz smallness inequality $\frac{M}{\Gamma(\gamma)} T^{2 - \delta(2 - \gamma)} k < 1$
holds at $\gamma = 3/2$, $\delta = 1$, $T = 4$, $M = 1$, $k = 1/1000$. -/
theorem smallness_bound_blowupNonlinear :
    (1 : ℝ) / Real.Gamma (3 / 2) * (4 : ℝ) ^ (2 - (1 : ℝ) * (2 - 3 / 2)) * (1 / 1000) < 1 := by
  have hpow : (4 : ℝ) ^ (2 - (1 : ℝ) * (2 - 3 / 2)) = 8 := by
    rw [show (2 : ℝ) - 1 * (2 - 3 / 2) = 3 / 2 by norm_num,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (3 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hG : (1 : ℝ) / 2 < Real.Gamma (3 / 2) := one_half_lt_gamma_three_halves
  have hinv : (1 : ℝ) / Real.Gamma (3 / 2) < 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  rw [hpow]
  linarith

/-- All hypotheses `(H1)`, `(H3)`, `(H4)`, literal `(H5)`, `(H7)`, and the contraction smallness
inequality hold simultaneously for `blowupNonlinear` on $(0, 4]$. -/
theorem counterexampleB_hypotheses :
    IsFractionalCosineFamily (3 / 2) 1 unitScalarCosineCLM ∧
    HasCosineGrowthBound (3 / 2) 1 1 unitScalarCosineCLM ∧
    IsCaratheodoryNonlinear 4 blowupNonlinear ∧
    HasMajorantOnWeightedBall (3 / 2) 1 4 1 (fun _ ↦ 0) blowupNonlinear ∧
    HasLiteralPaperH5 (3 / 2) 1 4 1 1 (0 : ℝ) (1 : ℝ) (fun _ ↦ 0) ∧
    HasWeightedLipschitzOnBall (3 / 2) 1 4 1 (1 / 1000) blowupNonlinear ∧
    (1 : ℝ) / Real.Gamma (3 / 2) * (4 : ℝ) ^ (2 - (1 : ℝ) * (2 - 3 / 2)) * (1 / 1000) < 1 :=
  ⟨isFractionalCosineFamily_unitScalarCosineCLM,
   hasCosineGrowthBound_unitScalarCosineCLM,
   isCaratheodoryNonlinear_blowupNonlinear,
   hasMajorantOnWeightedBall_blowupNonlinear,
   hasLiteralPaperH5_unitScalar,
   hasWeightedLipschitzOnBall_blowupNonlinear,
   smallness_bound_blowupNonlinear⟩

private lemma propagator_blowup_eq (ω : ℝ → ℝ) {t s : ℝ} (hst : s ≤ t) :
    propagatorPCLM (3 / 2) 1 unitScalarCosineCLM (t - s) (blowupNonlinear s (ω s)) =
      (100 / Real.Gamma (3 / 2)) * ((t - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  · rw [propagatorPCLM_unitScalarCosineCLM_of_pos (sub_pos.mpr hlt), blowupNonlinear_def]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

private lemma blowup_sol_integral_eq {ω : ℝ → ℝ}
    (hsol : IsSemilinearMildSolution 4 unitScalarCosineCLM
      (associatedSineCLM unitScalarCosineCLM)
      (propagatorPCLM (3 / 2) 1 unitScalarCosineCLM) (0 : ℝ) (1 : ℝ) blowupNonlinear ω)
    {t : ℝ} (ht : t ∈ Ioc 0 4) :
    IntervalIntegrable (fun s ↦ (t - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2) volume 0 t ∧
      ω t = t + (100 / Real.Gamma (3 / 2)) *
        ∫ s in (0 : ℝ)..t, (t - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2 := by
  have hK_pos : 0 < 100 / Real.Gamma (3 / 2) :=
    div_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))
  have hcongr : EqOn
      (fun s ↦ propagatorPCLM (3 / 2) 1 unitScalarCosineCLM (t - s) (blowupNonlinear s (ω s)))
      (fun s ↦ (100 / Real.Gamma (3 / 2)) * ((t - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2))
      (uIoc 0 t) := fun s hs ↦ by
    rw [uIoc_of_le ht.1.le] at hs
    exact propagator_blowup_eq ω hs.2
  have hintK : IntervalIntegrable
      (fun s ↦ (100 / Real.Gamma (3 / 2)) * ((t - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2))
      volume 0 t := (hsol.2.1 t ht).congr hcongr
  have hint : IntervalIntegrable
      (fun s ↦ (t - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2) volume 0 t := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul] using
      hintK.const_mul (100 / Real.Gamma (3 / 2))⁻¹
  refine ⟨hint, ?_⟩
  rw [hsol.2.2 t ht, map_zero, zero_add,
    associatedSineCLM_unitScalarCosineCLM_of_nonneg ht.1.le]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  congr 1
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ hcongr hs),
    intervalIntegral.integral_const_mul]

private lemma blowup_sol_ge_self {ω : ℝ → ℝ}
    (hsol : IsSemilinearMildSolution 4 unitScalarCosineCLM
      (associatedSineCLM unitScalarCosineCLM)
      (propagatorPCLM (3 / 2) 1 unitScalarCosineCLM) (0 : ℝ) (1 : ℝ) blowupNonlinear ω)
    {t : ℝ} (ht : t ∈ Ioc 0 4) : t ≤ ω t := by
  have hK_nn : 0 ≤ 100 / Real.Gamma (3 / 2) :=
    div_nonneg (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).le
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (t - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2 :=
    intervalIntegral.integral_nonneg ht.1.le fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (sq_nonneg _)
  linarith [(blowup_sol_integral_eq hsol ht).2, mul_nonneg hK_nn hnn]

private lemma blowup_sol_mono {ω : ℝ → ℝ}
    (hsol : IsSemilinearMildSolution 4 unitScalarCosineCLM
      (associatedSineCLM unitScalarCosineCLM)
      (propagatorPCLM (3 / 2) 1 unitScalarCosineCLM) (0 : ℝ) (1 : ℝ) blowupNonlinear ω)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioc 0 4) (ht₂ : t₂ ∈ Ioc 0 4) (h12 : t₁ ≤ t₂) :
    ω t₁ ≤ ω t₂ := by
  have hK_nn : 0 ≤ 100 / Real.Gamma (3 / 2) :=
    div_nonneg (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).le
  obtain ⟨hint₁, heq₁⟩ := blowup_sol_integral_eq hsol ht₁
  obtain ⟨hint₂, heq₂⟩ := blowup_sol_integral_eq hsol ht₂
  have hint₂_left := hint₂.mono_set (uIcc_subset_uIcc_left (show t₁ ∈ uIcc 0 t₂ by
    rw [uIcc_of_le ht₂.1.le]; exact ⟨ht₁.1.le, h12⟩))
  have hint₂_right := hint₂.mono_set (uIcc_subset_uIcc_right (show t₁ ∈ uIcc 0 t₂ by
    rw [uIcc_of_le ht₂.1.le]; exact ⟨ht₁.1.le, h12⟩))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint₂_left hint₂_right).symm
  have htail : 0 ≤ ∫ s in t₁..t₂, (t₂ - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2 :=
    intervalIntegral.integral_nonneg h12 fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (sq_nonneg _)
  have hle_left :
      (∫ s in (0 : ℝ)..t₁, (t₁ - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2) ≤
      (∫ s in (0 : ℝ)..t₁, (t₂ - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2) :=
    intervalIntegral.integral_mono_on ht₁.1.le hint₁ hint₂_left fun s hs ↦
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr hs.2) (by linarith) (by norm_num)) (sq_nonneg _)
  have hint_le :
      (∫ s in (0 : ℝ)..t₁, (t₁ - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2) ≤
      (∫ s in (0 : ℝ)..t₂, (t₂ - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2) := by
    linarith
  linarith [mul_le_mul_of_nonneg_left hint_le hK_nn]

private lemma blowup_sol_step_lower {ω : ℝ → ℝ}
    (hsol : IsSemilinearMildSolution 4 unitScalarCosineCLM
      (associatedSineCLM unitScalarCosineCLM)
      (propagatorPCLM (3 / 2) 1 unitScalarCosineCLM) (0 : ℝ) (1 : ℝ) blowupNonlinear ω)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb4 : b ≤ 4) (hstep : (b - a) / 2 ≤ 1) :
    100 * ((b - a) / 2) ^ 2 * (ω a - 1) ^ 2 ≤ ω b - 1 := by
  have ha_mem : a ∈ Ioc (0 : ℝ) 4 := ⟨by linarith, by linarith⟩
  have hb_mem : b ∈ Ioc (0 : ℝ) 4 := ⟨by linarith, hb4⟩
  obtain ⟨hint, heq⟩ := blowup_sol_integral_eq hsol hb_mem
  let c : ℝ := (a + b) / 2
  let h : ℝ := (b - a) / 2
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcb : c ≤ b := by dsimp [c]; linarith
  have hsub_0a := hint.mono_set (uIcc_subset_uIcc_left (show a ∈ uIcc 0 b by
    rw [uIcc_of_le hb_mem.1.le]; exact ⟨ha_mem.1.le, hab.le⟩))
  have hsub_ab := hint.mono_set (uIcc_subset_uIcc_right (show a ∈ uIcc 0 b by
    rw [uIcc_of_le hb_mem.1.le]; exact ⟨ha_mem.1.le, hab.le⟩))
  have hsub_ac := hsub_ab.mono_set (uIcc_subset_uIcc_left (show c ∈ uIcc a b by
    rw [uIcc_of_le hab.le]; exact ⟨hac, hcb⟩))
  have hsub_cb := hsub_ab.mono_set (uIcc_subset_uIcc_right (show c ∈ uIcc a b by
    rw [uIcc_of_le hab.le]; exact ⟨hac, hcb⟩))
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hsub_0a hsub_ab).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals hsub_ac hsub_cb).symm
  have hnn_0a : 0 ≤ ∫ s in (0 : ℝ)..a, (b - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2 :=
    intervalIntegral.integral_nonneg ha_mem.1.le fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _) (sq_nonneg _)
  have hnn_cb : 0 ≤ ∫ s in c..b, (b - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2 :=
    intervalIntegral.integral_nonneg hcb fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (sq_nonneg _)
  have hωa_ge : 1 ≤ ω a := ha.trans (blowup_sol_ge_self hsol ha_mem)
  have hrpow_ge : h ≤ h ^ ((1 : ℝ) / 2) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hh_pos hstep (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  have hmid :
      (∫ _s in a..c, h * (ω a - 1) ^ 2) ≤
      (∫ s in a..c, (b - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2) := by
    refine intervalIntegral.integral_mono_on hac intervalIntegrable_const hsub_ac fun s hs ↦ ?_
    have hs_mem : s ∈ Ioc (0 : ℝ) 4 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hωs : ω a ≤ ω s := blowup_sol_mono hsol ha_mem hs_mem hs.1
    have hpow_bs : h ≤ (b - s) ^ ((1 : ℝ) / 2) :=
      hrpow_ge.trans (Real.rpow_le_rpow hh_pos.le (by dsimp [h, c] at *; linarith [hs.2])
        (by norm_num))
    have hmax_le : ω a - 1 ≤ max (ω s - 1) 0 :=
      (by linarith : ω a - 1 ≤ ω s - 1).trans (le_max_left _ _)
    have hsq_le : (ω a - 1) ^ 2 ≤ (max (ω s - 1) 0) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hωa_ge) hmax_le 2
    exact mul_le_mul hpow_bs hsq_le (sq_nonneg _) (Real.rpow_nonneg (by linarith [hs.2]) _)
  have hconst_int : ∫ _s in a..c, h * (ω a - 1) ^ 2 = h ^ 2 * (ω a - 1) ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, show c - a = h by dsimp [c, h]; ring]
    ring
  have hint_ge : h ^ 2 * (ω a - 1) ^ 2 ≤
      ∫ s in (0 : ℝ)..b, (b - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2 := by
    linarith
  have hK_ge : (100 : ℝ) ≤ 100 / Real.Gamma (3 / 2) := by
    have hG_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    rw [le_div_iff₀ hG_pos]
    linarith [gamma_three_halves_lt_one]
  have hmul : 100 * (h ^ 2 * (ω a - 1) ^ 2) ≤
      (100 / Real.Gamma (3 / 2)) *
        ∫ s in (0 : ℝ)..b, (b - s) ^ ((1 : ℝ) / 2) * (max (ω s - 1) 0) ^ 2 :=
    mul_le_mul hK_ge hint_ge (by positivity) (by linarith)
  dsimp only [h] at hmul
  linarith

/-- Global nonexistence under the literal `(H5)` and Lipschitz smallness hypotheses: finite-time
blow-up along $t_k = 4 - 2^{-k}$ prevents any mild solution of the scalar Cauchy problem with
`blowupNonlinear` from existing on $(0, 4]$. -/
theorem not_exists_semilinearMildSolution_blowupNonlinear :
    ¬ ∃ ω : ℝ → ℝ,
        IsSemilinearMildSolution 4 unitScalarCosineCLM
          (associatedSineCLM unitScalarCosineCLM)
          (propagatorPCLM (3 / 2) 1 unitScalarCosineCLM)
          (0 : ℝ) (1 : ℝ) blowupNonlinear ω := by
  rintro ⟨ω, hsol⟩
  let t : ℕ → ℝ := fun k ↦ 4 - (1 / 2 : ℝ) ^ k
  have ht_ge : ∀ k : ℕ, 3 ≤ t k := fun k ↦ by
    dsimp [t]
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have ht_lt : ∀ k : ℕ, t k < 4 := fun k ↦ by
    dsimp [t]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    linarith
  have hrec : ∀ k : ℕ, (2 : ℝ) ^ (2 ^ k) ≤ (1 / 4 : ℝ) ^ k * (ω (t k) - 1) := by
    intro k
    induction k with
    | zero =>
      have h3 : (3 : ℝ) ∈ Ioc (0 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
      have hω3 := blowup_sol_ge_self hsol h3
      simp only [t, pow_zero, one_mul, pow_one]
      rw [show (4 : ℝ) - 1 = 3 by norm_num]
      linarith
    | succ k ih =>
      have hdiff : (t (k + 1) - t k) / 2 = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
        dsimp [t]; rw [pow_succ]; ring
      have hstep_pos : 0 < (t (k + 1) - t k) / 2 := by rw [hdiff]; positivity
      have hstep_le : (t (k + 1) - t k) / 2 ≤ 1 := by
        rw [hdiff]
        have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hlow := blowup_sol_step_lower hsol (by linarith [ht_ge k]) (by linarith)
        (ht_lt (k + 1)).le hstep_le
      have hsq : ((t (k + 1) - t k) / 2) ^ 2 = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
        rw [hdiff, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      rw [hsq] at hlow
      have hscaled : (25 / 16 : ℝ) * ((1 / 4 : ℝ) ^ k * (ω (t k) - 1)) ^ 2 ≤
          (1 / 4 : ℝ) ^ (k + 1) * (ω (t (k + 1)) - 1) := by
        have hmul := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) by
          positivity)
        refine le_trans ?_ hmul
        rw [pow_succ]
        ring_nf
        exact le_rfl
      have hsq_ih : ((2 : ℝ) ^ (2 ^ k)) ^ 2 ≤ ((1 / 4 : ℝ) ^ k * (ω (t k) - 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih 2
      have hpow_eq : ((2 : ℝ) ^ (2 ^ k)) ^ 2 = (2 : ℝ) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]
      have h1_le : ((2 : ℝ) ^ (2 ^ k)) ^ 2 ≤
          (25 / 16 : ℝ) * ((1 / 4 : ℝ) ^ k * (ω (t k) - 1)) ^ 2 := by
        nlinarith [sq_nonneg ((2 : ℝ) ^ (2 ^ k))]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (ω 4 - 1)
  have h4_mem : (4 : ℝ) ∈ Ioc (0 : ℝ) 4 := ⟨by norm_num, le_rfl⟩
  have htN_mem : t N ∈ Ioc (0 : ℝ) 4 := ⟨by linarith [ht_ge N], (ht_lt N).le⟩
  have hω_le : ω (t N) ≤ ω 4 := blowup_sol_mono hsol htN_mem h4_mem (ht_lt N).le
  have hω_nn : 0 ≤ ω (t N) - 1 := by linarith [blowup_sol_ge_self hsol htN_mem, ht_ge N]
  have hq_le : (1 / 4 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hupper : (1 / 4 : ℝ) ^ N * (ω (t N) - 1) ≤ ω 4 - 1 := by
    calc (1 / 4 : ℝ) ^ N * (ω (t N) - 1)
        ≤ 1 * (ω (t N) - 1) := mul_le_mul_of_nonneg_right hq_le hω_nn
      _ ≤ ω 4 - 1 := by linarith
  have hnat : N < 2 ^ (2 ^ N) := Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
  have hreal : (N : ℝ) < (2 : ℝ) ^ (2 ^ N) := by exact_mod_cast hnat
  linarith [hrec N]

end CounterexampleB

end Papers.arxiv_1907_11470
