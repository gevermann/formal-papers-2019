module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Tveten, "Which principal components
   are most sensitive to distributional changes?", arXiv:1905.06318 (v1),
   https://arxiv.org/abs/1905.06318. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_06318.HellingerEquiv

/-!
# Bivariate Sensitivity Analysis for Mean, Variance, and Correlation Changes

Formalizes all four main bivariate propositions from Section 3 and their proofs from Appendix A of
Martin Tveten, *Which principal components are most sensitive to distributional changes?*
(`arXiv:1905.06318v1`):

- **Proposition 1**: pure mean shifts ($a_{11} = a_{22} = a_{12} = 1$), including the sharp sign-
  and constant-corrected characterization for all $\rho \in (-1, 1) \setminus \{0\}$, the
  constant-corrected statement for $\rho \in (0, 1)$, and concrete positive-$\rho$ and
  negative-$\rho$ counterexamples to the source statement.
- **Proposition 2**: equal variance shifts ($a_{11} = a_{22} = a \ne 1$, $a_{12} = 1$,
  $\mu_1 = \mu_2 = 0$) yield $H_2 = H_1$ for every $|\rho| \in (0, 1)$ and $a > 0$.
- **Proposition 3**: single-variance shifts ($a_{11} = 1, a_{22} = a$ or $a_{11} = a, a_{22} = 1$,
  $a_{12} = 1$, $\mu_1 = \mu_2 = 0$), showing $H_2 > H_1$ for every variance increase $a > 1$ and
  characterizing the high-correlation exception $|\rho| \in (\sqrt{3}/2, 1)$,
  $a \in (0, \sqrt{4\rho^2 - 3})$ and equality boundary $a = \sqrt{4\rho^2 - 3}$ for variance
  decreases $a \in (0, 1)$.
- **Proposition 4**: pure correlation shifts ($a_{11} = a_{22} = 1$, $a_{12} = a \ne 1$,
  $\mu_1 = \mu_2 = 0$), showing $H_2 > H_1$ whenever $a > -1$ (and $H_2 < H_1$ when $a < -1$).

## Main declarations

- `Papers.arxiv_1905_06318.prop_mean_general_iff`,
  `Papers.arxiv_1905_06318.prop_mean_iff_of_pos`,
  `Papers.arxiv_1905_06318.prop_mean_i`,
  `Papers.arxiv_1905_06318.prop_mean_ii_of_pos`,
  `Papers.arxiv_1905_06318.prop_mean_iii_of_pos`,
  `Papers.arxiv_1905_06318.prop_mean_pos_rho_counterexample`,
  `Papers.arxiv_1905_06318.prop_mean_neg_rho_counterexample`: Proposition 1, its sharp repair,
  and formal counterexamples.
- `Papers.arxiv_1905_06318.prop_two_var`: Proposition 2.
- `Papers.arxiv_1905_06318.prop_one_var_iff`,
  `Papers.arxiv_1905_06318.prop_one_var_increase`,
  `Papers.arxiv_1905_06318.prop_one_var_decrease_exception`,
  `Papers.arxiv_1905_06318.prop_one_var_decrease_most`,
  `Papers.arxiv_1905_06318.prop_one_var_decrease_boundary`: Proposition 3.
- `Papers.arxiv_1905_06318.prop_cor_gt`,
  `Papers.arxiv_1905_06318.prop_cor_lt`,
  `Papers.arxiv_1905_06318.prop_cor_eq`: Proposition 4.

## Source correspondence

- `2d_theory_arxiv1.tex` (`arXiv:1905.06318v1`):
  - Proposition 1 (lines 206–215) & proof (lines 363–378): `prop_mean_general_iff`,
    `prop_mean_iff_of_pos`, `prop_mean_i`, `prop_mean_ii_of_pos`, `prop_mean_iii_of_pos`,
    `prop_mean_pos_rho_counterexample`, `prop_mean_neg_rho_counterexample`.
  - Proposition 2 (lines 218–221) & proof (lines 430–440): `prop_two_var`.
  - Proposition 3 (lines 228–235) & proof (lines 451–495): `prop_one_var_iff`,
    `prop_one_var_increase`, `prop_one_var_decrease_exception`, `prop_one_var_decrease_most`,
    `prop_one_var_decrease_boundary`.
  - Proposition 4 (lines 239–242) & proof (lines 502–524): `prop_cor_gt`, `prop_cor_lt`,
    `prop_cor_eq`.

## Formalization notes

- **Proposition 1**: In `arXiv:1905.06318v1` (`2d_theory_arxiv1.tex`, lines 206–215 and 364–377),
  Proposition 1 states $H_2 > H_1 \iff (\mu_1 - \mu_2)^2 > \mu_1 \mu_2 (4/|\rho| - 2)$ and asserts
  (ii) $H_2 > H_1$ when $\mu_1 = -\mu_2 \ne 0$ and (iii) $H_2 < H_1$ when $\mu_1 = \mu_2 \ne 0$
  without restricting the sign of $\rho$. Two algebraic slips occur in the source derivation:
  1. When dividing $2|\rho|(\mu_1^2 + \mu_2^2) - 4\mu_1\mu_2 > 0$ by $2$ at line 374, the
     $-4\mu_1\mu_2$ term was left undivided, producing $4/|\rho| - 2$ instead of the true
     threshold $2/|\rho| - 2$ (`prop_mean_pos_rho_counterexample` exhibits $\rho = 1/2$,
     $\mu_1 = 4$, $\mu_2 = 1$, where $H_2 > H_1$ holds while $(\mu_1 - \mu_2)^2 = 9 < 24 =
     \mu_1\mu_2(4/|\rho| - 2)$).
  2. When $\rho < 0$, the ordered principal and minor eigenvectors swap (Equation (2),
     lines 319–320), replacing $\mu_2$ with $-\mu_2$ in the equivalence and reversing items
     (ii) and (iii) (`prop_mean_neg_rho_counterexample` exhibits $\rho = -1/2$,
     $\mu_1 = \mu_2 = 1$, where $H_1 = 0 < H_2$).
  `prop_mean_general_iff` proves the exact sign- and constant-corrected equivalence for all
  $\rho \in (-1, 1) \setminus \{0\}$.
- **Proposition 3(ii)**: On the measure-zero boundary curve $|\rho| \in (\sqrt{3}/2, 1)$ and
  $a = \sqrt{4\rho^2 - 3}$ (Equation (7), line 491), $H_2 = H_1$ rather than $H_2 < H_1$.
  `prop_one_var_decrease_boundary` formalizes this equality and `prop_one_var_decrease_most`
  states the strict inequality $H_2 < H_1$ on the remaining region.
-/

public section

namespace Papers.arxiv_1905_06318

open MeasureTheory ProbabilityTheory InformationTheory NNReal
open scoped RealInnerProductSpace

/-! ### Proposition 1: Changes in Mean -/

section MeanChange

/-- Sharp characterization for Proposition 1 valid for all
$\rho \in (-1, 1) \setminus \{0\}$: when $a_{11} = a_{22} = a_{12} = 1$, $H_2 > H_1$ if and only
if $(\mu_1 - \mathrm{sign}(\rho)\mu_2)^2 > \mathrm{sign}(\rho)\mu_1 \mu_2 (2/|\rho| - 2)$. -/
theorem prop_mean_general_iff {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hρ : ρ ≠ 0)
    (μ₁ μ₂ : ℝ) :
    bivariatePrincipalSensitivity ρ μ₁ μ₂ 1 1 1 <
      bivariateMinorSensitivity ρ μ₁ μ₂ 1 1 1 ↔
    (μ₁ - Real.sign ρ * μ₂) ^ 2 > Real.sign ρ * μ₁ * μ₂ * (2 / |ρ| - 2) := by
  have habs_pos : 0 < |ρ| := abs_pos.mpr hρ
  have habs_lt : |ρ| < 1 := abs_lt.mpr ⟨hρ₁, hρ₂⟩
  have ho₁_pos : 0 < 1 + |ρ| := by linarith
  have ho₂_pos : 0 < 1 - |ρ| := by linarith
  have hc₁_eq : (1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 + 1 * 1 * 1 * |ρ| = 1 + |ρ| := by ring
  have hc₂_eq : (1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 - 1 * 1 * 1 * |ρ| = 1 - |ρ| := by ring
  have hsq₁ :
      projectionSensitivitySq 0 (bivariatePreCov ρ) (bivariatePostMean μ₁ μ₂)
        (bivariatePostCov ρ 1 1 1) (bivariatePrincipalEigvec ρ) =
      1 - Real.exp (-((1 / 2) * (μ₁ + Real.sign ρ * μ₂) ^ 2 / (8 * (1 + |ρ|)))) := by
    rw [projectionSensitivitySq_def, projectionMarginal_def, projectionMarginal_def,
      inner_zero_right, inner_principalEigvec_preCov, inner_principalEigvec_postCov, hc₁_eq,
      sqHellingerDist_gaussianReal_same_var 0 _ (Real.toNNReal_pos.mpr ho₁_pos).ne',
      Real.coe_toNNReal _ ho₁_pos.le, zero_sub, neg_sq, inner_principalEigvec_postMean_sq hρ]
  have hsq₂ :
      projectionSensitivitySq 0 (bivariatePreCov ρ) (bivariatePostMean μ₁ μ₂)
        (bivariatePostCov ρ 1 1 1) (bivariateMinorEigvec ρ) =
      1 - Real.exp (-((1 / 2) * (μ₁ - Real.sign ρ * μ₂) ^ 2 / (8 * (1 - |ρ|)))) := by
    rw [projectionSensitivitySq_def, projectionMarginal_def, projectionMarginal_def,
      inner_zero_right, inner_minorEigvec_preCov, inner_minorEigvec_postCov, hc₂_eq,
      sqHellingerDist_gaussianReal_same_var 0 _ (Real.toNNReal_pos.mpr ho₂_pos).ne',
      Real.coe_toNNReal _ ho₂_pos.le, zero_sub, neg_sq, inner_minorEigvec_postMean_sq hρ]
  rw [bivariatePrincipalSensitivity_def, bivariateMinorSensitivity_def,
    ← sq_lt_sq₀ (projectionSensitivity_nonneg _ _ _ _ _) (projectionSensitivity_nonneg _ _ _ _ _),
    sq_projectionSensitivity, sq_projectionSensitivity, hsq₁, hsq₂]
  have h_exp_iff :
      1 - Real.exp (-((1 / 2) * (μ₁ + Real.sign ρ * μ₂) ^ 2 / (8 * (1 + |ρ|)))) <
        1 - Real.exp (-((1 / 2) * (μ₁ - Real.sign ρ * μ₂) ^ 2 / (8 * (1 - |ρ|)))) ↔
      (1 / 2) * (μ₁ + Real.sign ρ * μ₂) ^ 2 / (8 * (1 + |ρ|)) <
        (1 / 2) * (μ₁ - Real.sign ρ * μ₂) ^ 2 / (8 * (1 - |ρ|)) := by
    constructor
    · intro hlt
      have hexp : Real.exp (-((1 / 2) * (μ₁ - Real.sign ρ * μ₂) ^ 2 / (8 * (1 - |ρ|)))) <
          Real.exp (-((1 / 2) * (μ₁ + Real.sign ρ * μ₂) ^ 2 / (8 * (1 + |ρ|)))) := by linarith
      have hneg := Real.exp_lt_exp.mp hexp
      linarith
    · intro hlt
      have hneg : -((1 / 2) * (μ₁ - Real.sign ρ * μ₂) ^ 2 / (8 * (1 - |ρ|))) <
          -((1 / 2) * (μ₁ + Real.sign ρ * μ₂) ^ 2 / (8 * (1 + |ρ|))) := by linarith
      have hexp := Real.exp_lt_exp.mpr hneg
      linarith
  rw [h_exp_iff, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hs_sq : Real.sign ρ ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hρ with hneg | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  have h_alg :
      (1 / 2) * (μ₁ + Real.sign ρ * μ₂) ^ 2 * (8 * (1 - |ρ|)) <
        (1 / 2) * (μ₁ - Real.sign ρ * μ₂) ^ 2 * (8 * (1 + |ρ|)) ↔
      0 < |ρ| * (μ₁ - Real.sign ρ * μ₂) ^ 2 - Real.sign ρ * μ₁ * μ₂ * (2 - 2 * |ρ|) := by
    have hid :
        (1 / 2) * (μ₁ - Real.sign ρ * μ₂) ^ 2 * (8 * (1 + |ρ|)) -
          (1 / 2) * (μ₁ + Real.sign ρ * μ₂) ^ 2 * (8 * (1 - |ρ|)) =
        8 * (|ρ| * (μ₁ ^ 2 + Real.sign ρ ^ 2 * μ₂ ^ 2) - 2 * Real.sign ρ * μ₁ * μ₂) := by ring
    have hid2 :
        |ρ| * (μ₁ - Real.sign ρ * μ₂) ^ 2 - Real.sign ρ * μ₁ * μ₂ * (2 - 2 * |ρ|) =
        |ρ| * (μ₁ ^ 2 + Real.sign ρ ^ 2 * μ₂ ^ 2) - 2 * Real.sign ρ * μ₁ * μ₂ := by ring
    constructor
    · intro hlt
      linarith
    · intro hgt
      linarith
  rw [h_alg, gt_iff_lt, sub_pos]
  constructor
  · intro hlt
    calc
      Real.sign ρ * μ₁ * μ₂ * (2 / |ρ| - 2)
          = Real.sign ρ * μ₁ * μ₂ * (2 - 2 * |ρ|) / |ρ| := by field_simp
      _ < |ρ| * (μ₁ - Real.sign ρ * μ₂) ^ 2 / |ρ| :=
          div_lt_div_of_pos_right hlt habs_pos
      _ = (μ₁ - Real.sign ρ * μ₂) ^ 2 := by field_simp
  · intro hgt
    calc
      Real.sign ρ * μ₁ * μ₂ * (2 - 2 * |ρ|)
          = Real.sign ρ * μ₁ * μ₂ * (2 / |ρ| - 2) * |ρ| := by field_simp
      _ < (μ₁ - Real.sign ρ * μ₂) ^ 2 * |ρ| :=
          mul_lt_mul_of_pos_right hgt habs_pos
      _ = |ρ| * (μ₁ - Real.sign ρ * μ₂) ^ 2 := by ring

/-- Proposition 1 sharp form for positive correlation $\rho \in (0, 1)$:
$H_2 > H_1$ if and only if $(\mu_1 - \mu_2)^2 > \mu_1 \mu_2 (2/|\rho| - 2)$. -/
theorem prop_mean_iff_of_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (μ₁ μ₂ : ℝ) :
    bivariatePrincipalSensitivity ρ μ₁ μ₂ 1 1 1 <
      bivariateMinorSensitivity ρ μ₁ μ₂ 1 1 1 ↔
    (μ₁ - μ₂) ^ 2 > μ₁ * μ₂ * (2 / |ρ| - 2) := by
  rw [prop_mean_general_iff (by linarith) hρ₁ hρ₀.ne' μ₁ μ₂, Real.sign_of_pos hρ₀]
  ring_nf

/-- Proposition 1(i): for any $|\rho| \in (0, 1)$, if only one mean
component changes ($\mu_1 = 0, \mu_2 \ne 0$ or $\mu_2 = 0, \mu_1 \ne 0$), then $H_2 > H_1$. -/
theorem prop_mean_i {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hρ : ρ ≠ 0) {μ₁ μ₂ : ℝ}
    (hone : (μ₁ = 0 ∧ μ₂ ≠ 0) ∨ (μ₂ = 0 ∧ μ₁ ≠ 0)) :
    bivariatePrincipalSensitivity ρ μ₁ μ₂ 1 1 1 <
      bivariateMinorSensitivity ρ μ₁ μ₂ 1 1 1 := by
  rw [prop_mean_general_iff hρ₁ hρ₂ hρ μ₁ μ₂]
  have hs_sq : Real.sign ρ ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hρ with hneg | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  rcases hone with ⟨rfl, hμ₂⟩ | ⟨rfl, hμ₁⟩
  · simp only [zero_sub, neg_sq, mul_pow, hs_sq, one_mul, mul_zero, zero_mul, gt_iff_lt]
    exact sq_pos_of_ne_zero hμ₂
  · simp only [mul_zero, sub_zero, zero_mul, gt_iff_lt]
    exact sq_pos_of_ne_zero hμ₁

/-- Proposition 1(ii) for $\rho \in (0, 1)$: equal mean changes in
opposite directions ($\mu_1 = -\mu_2 = \mu \ne 0$) imply $H_2 > H_1$. -/
theorem prop_mean_ii_of_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {μ : ℝ} (hμ : μ ≠ 0) :
    bivariatePrincipalSensitivity ρ μ (-μ) 1 1 1 <
      bivariateMinorSensitivity ρ μ (-μ) 1 1 1 := by
  rw [prop_mean_iff_of_pos hρ₀ hρ₁]
  have habs_pos : 0 < |ρ| := abs_pos.mpr hρ₀.ne'
  have habs_lt : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ₁⟩
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
  have hfac : 0 < 2 / |ρ| - 2 := by
    rw [sub_pos, lt_div_iff₀ habs_pos]
    linarith
  have hrhs : μ * (-μ) * (2 / |ρ| - 2) < 0 := by nlinarith
  have h2μ : μ - -μ ≠ 0 := by intro h; apply hμ; linarith
  have hlhs : 0 < (μ - -μ) ^ 2 := sq_pos_of_ne_zero h2μ
  linarith

/-- Proposition 1(iii) for $\rho \in (0, 1)$: equal mean changes in the
same direction ($\mu_1 = \mu_2 = \mu \ne 0$) imply $H_2 < H_1$. -/
theorem prop_mean_iii_of_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {μ : ℝ} (hμ : μ ≠ 0) :
    bivariateMinorSensitivity ρ μ μ 1 1 1 <
      bivariatePrincipalSensitivity ρ μ μ 1 1 1 := by
  have habs_pos : 0 < |ρ| := abs_pos.mpr hρ₀.ne'
  have habs_lt : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ₁⟩
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
  have h_not_gt : ¬ (bivariatePrincipalSensitivity ρ μ μ 1 1 1 <
      bivariateMinorSensitivity ρ μ μ 1 1 1) := by
    rw [prop_mean_iff_of_pos hρ₀ hρ₁]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, gt_iff_lt,
      not_lt]
    have hfac : 0 < 2 / |ρ| - 2 := by
      rw [sub_pos, lt_div_iff₀ habs_pos]
      linarith
    nlinarith
  have h_ne : bivariateMinorSensitivity ρ μ μ 1 1 1 ≠
      bivariatePrincipalSensitivity ρ μ μ 1 1 1 := by
    intro heq
    have h_iff :
        (1 / 2) * (μ + Real.sign ρ * μ) ^ 2 / (8 * (1 + |ρ|)) =
          (1 / 2) * (μ - Real.sign ρ * μ) ^ 2 / (8 * (1 - |ρ|)) := by
      have ho₁ : 0 < 1 + |ρ| := by linarith
      have ho₂ : 0 < 1 - |ρ| := by linarith
      have hsq₁ :
          projectionSensitivitySq 0 (bivariatePreCov ρ) (bivariatePostMean μ μ)
            (bivariatePostCov ρ 1 1 1) (bivariatePrincipalEigvec ρ) =
          1 - Real.exp (-((1 / 2) * (μ + Real.sign ρ * μ) ^ 2 / (8 * (1 + |ρ|)))) := by
        rw [projectionSensitivitySq_def, projectionMarginal_def, projectionMarginal_def,
          inner_zero_right, inner_principalEigvec_preCov, inner_principalEigvec_postCov,
          show (1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 + 1 * 1 * 1 * |ρ| = 1 + |ρ| by ring,
          sqHellingerDist_gaussianReal_same_var 0 _ (Real.toNNReal_pos.mpr ho₁).ne',
          Real.coe_toNNReal _ ho₁.le, zero_sub, neg_sq, inner_principalEigvec_postMean_sq hρ₀.ne']
      have hsq₂ :
          projectionSensitivitySq 0 (bivariatePreCov ρ) (bivariatePostMean μ μ)
            (bivariatePostCov ρ 1 1 1) (bivariateMinorEigvec ρ) =
          1 - Real.exp (-((1 / 2) * (μ - Real.sign ρ * μ) ^ 2 / (8 * (1 - |ρ|)))) := by
        rw [projectionSensitivitySq_def, projectionMarginal_def, projectionMarginal_def,
          inner_zero_right, inner_minorEigvec_preCov, inner_minorEigvec_postCov,
          show (1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 - 1 * 1 * 1 * |ρ| = 1 - |ρ| by ring,
          sqHellingerDist_gaussianReal_same_var 0 _ (Real.toNNReal_pos.mpr ho₂).ne',
          Real.coe_toNNReal _ ho₂.le, zero_sub, neg_sq, inner_minorEigvec_postMean_sq hρ₀.ne']
      have heq_sq := congrArg (· ^ 2) heq
      rw [bivariateMinorSensitivity_def, bivariatePrincipalSensitivity_def,
        sq_projectionSensitivity, sq_projectionSensitivity, hsq₁, hsq₂] at heq_sq
      have hexp : Real.exp (-((1 / 2) * (μ - Real.sign ρ * μ) ^ 2 / (8 * (1 - |ρ|)))) =
          Real.exp (-((1 / 2) * (μ + Real.sign ρ * μ) ^ 2 / (8 * (1 + |ρ|)))) := by linarith
      have harg := Real.exp_injective hexp
      linarith
    rw [Real.sign_of_pos hρ₀] at h_iff
    have h0 : (1 / 2 : ℝ) * (μ + 1 * μ) ^ 2 / (8 * (1 + |ρ|)) = 0 := by
      rw [h_iff]
      ring
    have h2μ : μ + 1 * μ ≠ 0 := by intro h; apply hμ; linarith
    have hpos_lhs : 0 < (1 / 2 : ℝ) * (μ + 1 * μ) ^ 2 / (8 * (1 + |ρ|)) :=
      div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero h2μ)) (by linarith)
    linarith
  exact lt_of_le_of_ne (not_lt.mp h_not_gt) h_ne

/-- Counterexample demonstrating the positive-$\rho$ factor-of-2 discrepancy in Proposition 1
(`arXiv:1905.06318v1`, lines 208 and 374): for $\rho = 1/2$, $\mu_1 = 4$,
$\mu_2 = 1$, and $a_{11} = a_{22} = a_{12} = 1$, we have $H_2 > H_1$ (since $9 > 8 =
\mu_1\mu_2(2/|\rho| - 2)$), contradicting $(\mu_1 - \mu_2)^2 > \mu_1\mu_2(4/|\rho| - 2)$. -/
theorem prop_mean_pos_rho_counterexample :
    let ρ : ℝ := 1 / 2
    let μ₁ : ℝ := 4
    let μ₂ : ℝ := 1
    (0 < ρ ∧ ρ < 1) ∧
    ¬ ((μ₁ - μ₂) ^ 2 > μ₁ * μ₂ * (4 / |ρ| - 2)) ∧
    bivariatePrincipalSensitivity ρ μ₁ μ₂ 1 1 1 <
      bivariateMinorSensitivity ρ μ₁ μ₂ 1 1 1 := by
  intro ρ μ₁ μ₂
  refine ⟨⟨by norm_num [ρ], by norm_num [ρ]⟩, ?_, ?_⟩
  · dsimp only [ρ, μ₁, μ₂]
    norm_num
  · rw [prop_mean_iff_of_pos (by norm_num [ρ]) (by norm_num [ρ])]
    dsimp only [ρ, μ₁, μ₂]
    norm_num

/-- Counterexample demonstrating the negative-$\rho$ discrepancy in Proposition 1
(`arXiv:1905.06318v1`, lines 206–215): for $\rho = -1/2$, $\mu_1 = \mu_2 = 1$, and
$a_{11} = a_{22} = a_{12} = 1$, all standing assumptions and $\mu_1 = \mu_2 \ne 0$ hold, yet
$H_1 < H_2$ (with $H_1 = 0 < H_2$). -/
theorem prop_mean_neg_rho_counterexample :
    let ρ : ℝ := -(1 / 2)
    let μ₁ : ℝ := 1
    let μ₂ : ℝ := 1
    (-1 < ρ ∧ ρ < 1 ∧ ρ ≠ 0) ∧
    (μ₁ = μ₂ ∧ μ₁ ≠ 0) ∧
    ¬ ((μ₁ - μ₂) ^ 2 > μ₁ * μ₂ * (4 / |ρ| - 2)) ∧
    bivariatePrincipalSensitivity ρ μ₁ μ₂ 1 1 1 <
      bivariateMinorSensitivity ρ μ₁ μ₂ 1 1 1 := by
  intro ρ μ₁ μ₂
  refine ⟨⟨by norm_num [ρ], by norm_num [ρ], by norm_num [ρ]⟩,
    ⟨by norm_num [μ₁, μ₂], by norm_num [μ₁]⟩, ?_, ?_⟩
  · dsimp only [ρ, μ₁, μ₂]
    norm_num
  · rw [prop_mean_general_iff (by norm_num [ρ]) (by norm_num [ρ]) (by norm_num [ρ])]
    have hs : Real.sign ρ = -1 := Real.sign_of_neg (by norm_num [ρ])
    rw [hs]
    dsimp only [ρ, μ₁, μ₂]
    norm_num

end MeanChange

/-! ### Proposition 2: Equal Changes in Both Variances -/

section TwoVarianceChange

/-- Proposition 2: when $\mu_1 = \mu_2 = 0$, $a_{12} = 1$, and
$a_{11} = a_{22} = a$, both projections are equally sensitive ($H_2 = H_1$) for any
$\rho \in (-1, 1)$ and $a > 0$. -/
theorem prop_two_var {ρ a : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (ha : 0 < a) :
    bivariateMinorSensitivity ρ 0 0 a 1 a =
      bivariatePrincipalSensitivity ρ 0 0 a 1 a := by
  have habs_lt : |ρ| < 1 := abs_lt.mpr ⟨hρ₁, hρ₂⟩
  have h1 : -1 < 1 * ρ := by linarith
  have h2 : 1 * ρ < 1 := by linarith
  rw [bivariateMinorSensitivity_eq_principal_iff_abs_log_ratio hρ₁ hρ₂ ha ha h1 h2]
  have ho₁ : 1 + |ρ| ≠ 0 := by linarith [abs_nonneg ρ]
  have ho₂ : 1 - |ρ| ≠ 0 := by linarith
  have h_r₂ :
      ((1 / 2) * a ^ 2 + (1 / 2) * a ^ 2 - a * a * 1 * |ρ|) / (1 - |ρ|) = a ^ 2 := by
    field_simp
    ring
  have h_r₁ :
      ((1 / 2) * a ^ 2 + (1 / 2) * a ^ 2 + a * a * 1 * |ρ|) / (1 + |ρ|) = a ^ 2 := by
    field_simp
    ring
  rw [h_r₂, h_r₁]

end TwoVarianceChange

/-! ### Proposition 3: Change in One Variance -/

section OneVarianceChange

private noncomputable def oneVarRatio₁ (r a : ℝ) : ℝ :=
  ((1 / 2) * 1 ^ 2 + (1 / 2) * a ^ 2 + 1 * a * 1 * r) / (1 + r)

private noncomputable def oneVarRatio₂ (r a : ℝ) : ℝ :=
  ((1 / 2) * 1 ^ 2 + (1 / 2) * a ^ 2 - 1 * a * 1 * r) / (1 - r)

private lemma oneVarRatio₁_pos {r a : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < oneVarRatio₁ r a := by
  unfold oneVarRatio₁
  have hnum : 0 < (1 / 2) * 1 ^ 2 + (1 / 2) * a ^ 2 + 1 * a * 1 * r := by
    have : (1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * a ^ 2 + 1 * a * 1 * r =
        (1 / 2) * (1 - r) * (1 + a ^ 2) + (1 / 2) * r * (1 + a) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg a, sq_nonneg (1 + a)]
  exact div_pos hnum (by linarith)

private lemma oneVarRatio₂_pos {r a : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < oneVarRatio₂ r a := by
  unfold oneVarRatio₂
  have hnum : 0 < (1 / 2) * 1 ^ 2 + (1 / 2) * a ^ 2 - 1 * a * 1 * r := by
    have : (1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * a ^ 2 - 1 * a * 1 * r =
        (1 / 2) * (1 - r) * (1 + a ^ 2) + (1 / 2) * r * (1 - a) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg a, sq_nonneg (1 - a)]
  exact div_pos hnum (by linarith)

private lemma oneVarRatio_sub {r a : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    oneVarRatio₂ r a - oneVarRatio₁ r a = r * (1 - a) ^ 2 / (1 - r ^ 2) := by
  unfold oneVarRatio₁ oneVarRatio₂
  have hr2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma oneVarRatio_mul_sub {r a : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    oneVarRatio₁ r a * oneVarRatio₂ r a - 1 =
      (a ^ 2 - 1) * (a ^ 2 - (4 * r ^ 2 - 3)) / (4 * (1 - r ^ 2)) := by
  unfold oneVarRatio₁ oneVarRatio₂
  have hr2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma one_var_increase_log_lt {r a : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (ha : 1 < a) :
    |Real.log (oneVarRatio₁ r a)| < |Real.log (oneVarRatio₂ r a)| := by
  have hx₁_gt1 : 1 < oneVarRatio₁ r a := by
    unfold oneVarRatio₁
    rw [one_lt_div (by linarith)]
    nlinarith [sq_nonneg (a - 1)]
  have hx₁_lt_x₂ : oneVarRatio₁ r a < oneVarRatio₂ r a := by
    rw [← sub_pos, oneVarRatio_sub hr₀ hr₁]
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hsq : 0 < (1 - a) ^ 2 := sq_pos_of_ne_zero (by linarith)
    exact div_pos (mul_pos hr₀ hsq) h1r2
  have hx₂_gt1 : 1 < oneVarRatio₂ r a := lt_trans hx₁_gt1 hx₁_lt_x₂
  rw [abs_of_pos (Real.log_pos hx₁_gt1), abs_of_pos (Real.log_pos hx₂_gt1),
    Real.log_lt_log_iff (oneVarRatio₁_pos hr₀ hr₁) (oneVarRatio₂_pos hr₀ hr₁)]
  exact hx₁_lt_x₂

private lemma one_var_decrease_ge_cut_log_gt {r a : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (ha₀ : 0 < a) (ha_lt1 : a < 1) (ha_ge : 2 * r - 1 ≤ a) :
    |Real.log (oneVarRatio₂ r a)| < |Real.log (oneVarRatio₁ r a)| := by
  have hx₁_pos := oneVarRatio₁_pos hr₀ hr₁ (a := a)
  have hx₂_pos := oneVarRatio₂_pos hr₀ hr₁ (a := a)
  have hx₁_lt1 : oneVarRatio₁ r a < 1 := by
    unfold oneVarRatio₁
    rw [div_lt_one (by linarith)]
    nlinarith
  have hx₂_le1 : oneVarRatio₂ r a ≤ 1 := by
    unfold oneVarRatio₂
    rw [div_le_one (by linarith)]
    nlinarith
  have hx₁_lt_x₂ : oneVarRatio₁ r a < oneVarRatio₂ r a := by
    rw [← sub_pos, oneVarRatio_sub hr₀ hr₁]
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hsq : 0 < (1 - a) ^ 2 := sq_pos_of_ne_zero (by linarith)
    exact div_pos (mul_pos hr₀ hsq) h1r2
  have hlog₁ : |Real.log (oneVarRatio₁ r a)| = Real.log (oneVarRatio₁ r a)⁻¹ := by
    rw [abs_of_neg (Real.log_neg hx₁_pos hx₁_lt1), Real.log_inv]
  have hlog₂ : |Real.log (oneVarRatio₂ r a)| = Real.log (oneVarRatio₂ r a)⁻¹ := by
    rcases eq_or_lt_of_le hx₂_le1 with h1 | hlt1
    · rw [h1, Real.log_one, abs_zero, inv_one, Real.log_one]
    · rw [abs_of_neg (Real.log_neg hx₂_pos hlt1), Real.log_inv]
  rw [hlog₁, hlog₂, Real.log_lt_log_iff (inv_pos.mpr hx₂_pos) (inv_pos.mpr hx₁_pos),
    inv_lt_inv₀ hx₂_pos hx₁_pos]
  exact hx₁_lt_x₂

private lemma one_var_decrease_lt_cut_log_lt_iff {r a : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (ha₀ : 0 < a) (ha_lt : a < 2 * r - 1) :
    |Real.log (oneVarRatio₁ r a)| < |Real.log (oneVarRatio₂ r a)| ↔
      Real.sqrt 3 / 2 < r ∧ a < Real.sqrt (4 * r ^ 2 - 3) := by
  have hx₁_pos := oneVarRatio₁_pos hr₀ hr₁ (a := a)
  have hx₂_pos := oneVarRatio₂_pos hr₀ hr₁ (a := a)
  have hx₁_lt1 : oneVarRatio₁ r a < 1 := by
    unfold oneVarRatio₁
    rw [div_lt_one (by linarith)]
    nlinarith
  have hx₂_gt1 : 1 < oneVarRatio₂ r a := by
    unfold oneVarRatio₂
    rw [one_lt_div (by linarith)]
    nlinarith
  rw [abs_of_neg (Real.log_neg hx₁_pos hx₁_lt1), ← Real.log_inv,
    abs_of_pos (Real.log_pos hx₂_gt1), Real.log_lt_log_iff (inv_pos.mpr hx₁_pos) hx₂_pos,
    inv_eq_one_div, div_lt_iff₀ hx₁_pos, mul_comm (oneVarRatio₂ r a) (oneVarRatio₁ r a),
    ← sub_pos, oneVarRatio_mul_sub hr₀ hr₁]
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have ha2_lt1 : a ^ 2 - 1 < 0 := by nlinarith
  constructor
  · intro hpos
    have hnum_pos : 0 < (a ^ 2 - 1) * (a ^ 2 - (4 * r ^ 2 - 3)) :=
      (div_pos_iff_of_pos_right (by linarith)).mp hpos
    have h4r_gt : a ^ 2 < 4 * r ^ 2 - 3 := by nlinarith
    have h4r_pos : 0 < 4 * r ^ 2 - 3 := by nlinarith [sq_nonneg a]
    have hr_big : Real.sqrt 3 / 2 < r := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg 3]
    have ha_small : a < Real.sqrt (4 * r ^ 2 - 3) := by
      rw [← Real.sqrt_sq ha₀.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg a) h4r_gt
    exact ⟨hr_big, ha_small⟩
  · rintro ⟨hr_big, ha_small⟩
    have h4r_pos : 0 < 4 * r ^ 2 - 3 := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg 3]
    have ha2_lt : a ^ 2 < 4 * r ^ 2 - 3 := by
      have h := (sq_lt_sq (a := a) (b := Real.sqrt (4 * r ^ 2 - 3))).mpr (by
        rw [abs_of_pos ha₀, abs_of_pos (Real.sqrt_pos.mpr h4r_pos)]; exact ha_small)
      rwa [Real.sq_sqrt h4r_pos.le] at h
    exact div_pos (mul_pos_of_neg_of_neg ha2_lt1 (by linarith)) (by linarith)

private lemma one_var_abs_log_ratio_lt_iff {r a : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (ha₀ : 0 < a) (ha₁ : a ≠ 1) :
    |Real.log (oneVarRatio₁ r a)| < |Real.log (oneVarRatio₂ r a)| ↔
      1 < a ∨ (Real.sqrt 3 / 2 < r ∧ a < Real.sqrt (4 * r ^ 2 - 3)) := by
  rcases lt_or_gt_of_ne ha₁ with ha_lt | ha_gt
  · have ha_not_gt : ¬ (1 < a) := not_lt.mpr ha_lt.le
    by_cases ha_ge_cut : 2 * r - 1 ≤ a
    · have hgt := one_var_decrease_ge_cut_log_gt hr₀ hr₁ ha₀ ha_lt ha_ge_cut
      refine ⟨fun hlt ↦ absurd (lt_trans hlt hgt) (lt_irrefl _), ?_⟩
      rintro (h1 | ⟨hr_big, ha_small⟩)
      · exact absurd h1 ha_not_gt
      · exfalso
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
        have h4r_pos : 0 < 4 * r ^ 2 - 3 := by nlinarith [Real.sqrt_nonneg 3]
        have ha2 : a ^ 2 < 4 * r ^ 2 - 3 := by
          have h := (sq_lt_sq (a := a) (b := Real.sqrt (4 * r ^ 2 - 3))).mpr (by
            rw [abs_of_pos ha₀, abs_of_pos (Real.sqrt_pos.mpr h4r_pos)]; exact ha_small)
          rwa [Real.sq_sqrt h4r_pos.le] at h
        have h2r_nn : 0 ≤ 2 * r - 1 := by nlinarith [Real.sqrt_nonneg 3]
        have h2r_sq : (2 * r - 1) ^ 2 ≤ a ^ 2 := by nlinarith
        nlinarith
    · push Not at ha_ge_cut
      rw [one_var_decrease_lt_cut_log_lt_iff hr₀ hr₁ ha₀ ha_ge_cut]
      exact ⟨Or.inr, fun h ↦ h.resolve_left ha_not_gt⟩
  · exact ⟨fun _ ↦ Or.inl ha_gt, fun _ ↦ one_var_increase_log_lt hr₀ hr₁ ha_gt⟩

/-- Proposition 3 sharp equivalence: when $\mu_1 = \mu_2 = 0$, $a_{12} = 1$,
and one standard-deviation factor equals $1$ while the other equals $a > 0$ ($a \ne 1$), we have
$H_2 > H_1$ if and only if $a > 1$ or ($|\rho| > \sqrt{3}/2$ and $a < \sqrt{4\rho^2 - 3}$). -/
theorem prop_one_var_iff {ρ a a₁₁ a₂₂ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hρ : ρ ≠ 0)
    (ha₀ : 0 < a) (ha₁ : a ≠ 1)
    (hone : (a₁₁ = 1 ∧ a₂₂ = a) ∨ (a₁₁ = a ∧ a₂₂ = 1)) :
    bivariatePrincipalSensitivity ρ 0 0 a₁₁ 1 a₂₂ <
      bivariateMinorSensitivity ρ 0 0 a₁₁ 1 a₂₂ ↔
    1 < a ∨ (Real.sqrt 3 / 2 < |ρ| ∧ a < Real.sqrt (4 * ρ ^ 2 - 3)) := by
  have habs_pos : 0 < |ρ| := abs_pos.mpr hρ
  have habs_lt : |ρ| < 1 := abs_lt.mpr ⟨hρ₁, hρ₂⟩
  have h1 : -1 < 1 * ρ := by linarith
  have h2 : 1 * ρ < 1 := by linarith
  rcases hone with ⟨ha₁₁, ha₂₂⟩ | ⟨ha₁₁, ha₂₂⟩
  · rw [ha₁₁, ha₂₂,
      bivariateMinorSensitivity_gt_principal_iff_abs_log_ratio hρ₁ hρ₂ zero_lt_one ha₀ h1 h2]
    change |Real.log (oneVarRatio₁ |ρ| a)| < |Real.log (oneVarRatio₂ |ρ| a)| ↔ _
    rw [one_var_abs_log_ratio_lt_iff habs_pos habs_lt ha₀ ha₁, sq_abs]
  · rw [ha₁₁, ha₂₂,
      bivariateMinorSensitivity_gt_principal_iff_abs_log_ratio hρ₁ hρ₂ ha₀ zero_lt_one h1 h2]
    have hsym₁ :
        ((1 / 2) * a ^ 2 + (1 / 2) * 1 ^ 2 + a * 1 * 1 * |ρ|) / (1 + |ρ|) =
          oneVarRatio₁ |ρ| a := by unfold oneVarRatio₁; ring
    have hsym₂ :
        ((1 / 2) * a ^ 2 + (1 / 2) * 1 ^ 2 - a * 1 * 1 * |ρ|) / (1 - |ρ|) =
          oneVarRatio₂ |ρ| a := by unfold oneVarRatio₂; ring
    rw [hsym₁, hsym₂, one_var_abs_log_ratio_lt_iff habs_pos habs_lt ha₀ ha₁, sq_abs]

/-- Proposition 3(i): for any $|\rho| \in (0, 1)$ and $a > 1$ (one
variance increases), $H_2 > H_1$. -/
theorem prop_one_var_increase {ρ a a₁₁ a₂₂ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hρ : ρ ≠ 0)
    (ha : 1 < a) (hone : (a₁₁ = 1 ∧ a₂₂ = a) ∨ (a₁₁ = a ∧ a₂₂ = 1)) :
    bivariatePrincipalSensitivity ρ 0 0 a₁₁ 1 a₂₂ <
      bivariateMinorSensitivity ρ 0 0 a₁₁ 1 a₂₂ :=
  (prop_one_var_iff hρ₁ hρ₂ hρ (by linarith) ha.ne' hone).mpr (Or.inl ha)

/-- Proposition 3(ii) high-correlation exception: when
$|\rho| \in (\sqrt{3}/2, 1)$ and $a \in (0, \sqrt{4\rho^2 - 3})$, $H_2 > H_1$. -/
theorem prop_one_var_decrease_exception {ρ a a₁₁ a₂₂ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hρ_big : Real.sqrt 3 / 2 < |ρ|) (ha₀ : 0 < a) (ha_lt : a < Real.sqrt (4 * ρ ^ 2 - 3))
    (hone : (a₁₁ = 1 ∧ a₂₂ = a) ∨ (a₁₁ = a ∧ a₂₂ = 1)) :
    bivariatePrincipalSensitivity ρ 0 0 a₁₁ 1 a₂₂ <
      bivariateMinorSensitivity ρ 0 0 a₁₁ 1 a₂₂ := by
  have hρ : ρ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hρ_big
    linarith [Real.sqrt_nonneg 3]
  have h4r_lt : 4 * ρ ^ 2 - 3 < 1 := by nlinarith
  have h4r_nn : 0 ≤ 4 * ρ ^ 2 - 3 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    have h3 : (Real.sqrt 3 / 2) ^ 2 < |ρ| ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_abs]; exact hρ_big)
    rw [sq_abs] at h3
    nlinarith
  have ha_lt1 : a < 1 := by
    have hsqrt_lt : Real.sqrt (4 * ρ ^ 2 - 3) < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt h4r_nn h4r_lt
    linarith
  exact (prop_one_var_iff hρ₁ hρ₂ hρ ha₀ ha_lt1.ne hone).mpr (Or.inr ⟨hρ_big, ha_lt⟩)

/-- Proposition 3(ii) boundary: when $|\rho| \in (\sqrt{3}/2, 1)$ and
$a = \sqrt{4\rho^2 - 3}$, both projections are equally sensitive ($H_2 = H_1$). -/
theorem prop_one_var_decrease_boundary {ρ a₁₁ a₂₂ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hρ_big : Real.sqrt 3 / 2 < |ρ|)
    (hone : (a₁₁ = 1 ∧ a₂₂ = Real.sqrt (4 * ρ ^ 2 - 3)) ∨
      (a₁₁ = Real.sqrt (4 * ρ ^ 2 - 3) ∧ a₂₂ = 1)) :
    bivariateMinorSensitivity ρ 0 0 a₁₁ 1 a₂₂ =
      bivariatePrincipalSensitivity ρ 0 0 a₁₁ 1 a₂₂ := by
  have hρ : ρ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hρ_big
    linarith [Real.sqrt_nonneg 3]
  have habs_pos : 0 < |ρ| := abs_pos.mpr hρ
  have habs_lt : |ρ| < 1 := abs_lt.mpr ⟨hρ₁, hρ₂⟩
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have h4r_pos : 0 < 4 * ρ ^ 2 - 3 := by
    have h3 : (Real.sqrt 3 / 2) ^ 2 < |ρ| ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_abs]; exact hρ_big)
    rw [sq_abs] at h3
    nlinarith
  have h4r_lt1 : 4 * ρ ^ 2 - 3 < 1 := by nlinarith
  let a : ℝ := Real.sqrt (4 * ρ ^ 2 - 3)
  have ha₀ : 0 < a := Real.sqrt_pos.mpr h4r_pos
  have ha_lt1 : a < 1 := by
    dsimp only [a]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h4r_pos.le h4r_lt1
  have ha_sq : a ^ 2 = 4 * ρ ^ 2 - 3 := Real.sq_sqrt h4r_pos.le
  have h1 : -1 < 1 * ρ := by linarith
  have h2 : 1 * ρ < 1 := by linarith
  have h_abs_eq : |Real.log (oneVarRatio₂ |ρ| a)| = |Real.log (oneVarRatio₁ |ρ| a)| := by
    have hx₁_pos := oneVarRatio₁_pos habs_pos habs_lt (a := a)
    have hx₂_pos := oneVarRatio₂_pos habs_pos habs_lt (a := a)
    have hx₁_lt1 : oneVarRatio₁ |ρ| a < 1 := by
      unfold oneVarRatio₁
      rw [div_lt_one (by linarith)]
      nlinarith
    have hx₂_gt1 : 1 < oneVarRatio₂ |ρ| a := by
      unfold oneVarRatio₂
      rw [one_lt_div (by linarith)]
      have h2r : a < 2 * |ρ| - 1 := by
        have h2r_pos : 0 < 2 * |ρ| - 1 := by nlinarith [Real.sqrt_nonneg 3]
        have hsq_lt : a ^ 2 < (2 * |ρ| - 1) ^ 2 := by
          rw [ha_sq, ← sq_abs ρ]
          nlinarith
        nlinarith [abs_nonneg ρ]
      nlinarith
    have hx₁x₂ : oneVarRatio₁ |ρ| a * oneVarRatio₂ |ρ| a = 1 := by
      rw [← sub_eq_zero, oneVarRatio_mul_sub habs_pos habs_lt]
      have hden : 4 * (1 - |ρ| ^ 2) ≠ 0 := by nlinarith
      rw [div_eq_zero_iff]
      left
      rw [ha_sq, ← sq_abs ρ]
      ring
    have hx₂_eq : oneVarRatio₂ |ρ| a = (oneVarRatio₁ |ρ| a)⁻¹ :=
      eq_inv_of_mul_eq_one_right hx₁x₂
    rw [abs_of_pos (Real.log_pos hx₂_gt1), abs_of_neg (Real.log_neg hx₁_pos hx₁_lt1), hx₂_eq,
      Real.log_inv]
  change bivariateMinorSensitivity ρ 0 0 a₁₁ 1 a₂₂ =
    bivariatePrincipalSensitivity ρ 0 0 a₁₁ 1 a₂₂
  rcases hone with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [bivariateMinorSensitivity_eq_principal_iff_abs_log_ratio hρ₁ hρ₂ zero_lt_one ha₀ h1 h2]
    exact h_abs_eq
  · rw [bivariateMinorSensitivity_eq_principal_iff_abs_log_ratio hρ₁ hρ₂ ha₀ zero_lt_one h1 h2]
    have hsym₁ :
        ((1 / 2) * a ^ 2 + (1 / 2) * 1 ^ 2 - a * 1 * 1 * |ρ|) / (1 - |ρ|) =
          oneVarRatio₂ |ρ| a := by unfold oneVarRatio₂; ring
    have hsym₂ :
        ((1 / 2) * a ^ 2 + (1 / 2) * 1 ^ 2 + a * 1 * 1 * |ρ|) / (1 + |ρ|) =
          oneVarRatio₁ |ρ| a := by unfold oneVarRatio₁; ring
    rw [hsym₁, hsym₂]
    exact h_abs_eq

/-- Proposition 3(ii) main regime: for $a \in (0, 1)$, if $|\rho| \le
\sqrt{3}/2$ or $a > \sqrt{4\rho^2 - 3}$, then $H_2 < H_1$. -/
theorem prop_one_var_decrease_most {ρ a a₁₁ a₂₂ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hρ : ρ ≠ 0)
    (ha₀ : 0 < a) (ha_lt1 : a < 1)
    (hreg : |ρ| ≤ Real.sqrt 3 / 2 ∨ Real.sqrt (4 * ρ ^ 2 - 3) < a)
    (hone : (a₁₁ = 1 ∧ a₂₂ = a) ∨ (a₁₁ = a ∧ a₂₂ = 1)) :
    bivariateMinorSensitivity ρ 0 0 a₁₁ 1 a₂₂ <
      bivariatePrincipalSensitivity ρ 0 0 a₁₁ 1 a₂₂ := by
  have h_not_gt : ¬ (bivariatePrincipalSensitivity ρ 0 0 a₁₁ 1 a₂₂ <
      bivariateMinorSensitivity ρ 0 0 a₁₁ 1 a₂₂) := by
    rw [prop_one_var_iff hρ₁ hρ₂ hρ ha₀ ha_lt1.ne hone]
    rintro (hgt | ⟨hr_big, ha_small⟩)
    · linarith
    · rcases hreg with hr_le | ha_gt
      · linarith
      · linarith
  have h_ne : bivariateMinorSensitivity ρ 0 0 a₁₁ 1 a₂₂ ≠
      bivariatePrincipalSensitivity ρ 0 0 a₁₁ 1 a₂₂ := by
    intro heq
    have habs_pos : 0 < |ρ| := abs_pos.mpr hρ
    have habs_lt : |ρ| < 1 := abs_lt.mpr ⟨hρ₁, hρ₂⟩
    have h1 : -1 < 1 * ρ := by linarith
    have h2 : 1 * ρ < 1 := by linarith
    have h_abs : |Real.log (oneVarRatio₂ |ρ| a)| = |Real.log (oneVarRatio₁ |ρ| a)| := by
      rcases hone with ⟨ha₁₁, ha₂₂⟩ | ⟨ha₁₁, ha₂₂⟩
      · rw [ha₁₁, ha₂₂] at heq
        exact (bivariateMinorSensitivity_eq_principal_iff_abs_log_ratio
          hρ₁ hρ₂ zero_lt_one ha₀ h1 h2).mp heq
      · rw [ha₁₁, ha₂₂] at heq
        have h := (bivariateMinorSensitivity_eq_principal_iff_abs_log_ratio
          hρ₁ hρ₂ ha₀ zero_lt_one h1 h2).mp heq
        have hsym₁ :
            ((1 / 2) * a ^ 2 + (1 / 2) * 1 ^ 2 - a * 1 * 1 * |ρ|) / (1 - |ρ|) =
              oneVarRatio₂ |ρ| a := by unfold oneVarRatio₂; ring
        have hsym₂ :
            ((1 / 2) * a ^ 2 + (1 / 2) * 1 ^ 2 + a * 1 * 1 * |ρ|) / (1 + |ρ|) =
              oneVarRatio₁ |ρ| a := by unfold oneVarRatio₁; ring
        rwa [hsym₁, hsym₂] at h
    have hx₁_pos := oneVarRatio₁_pos habs_pos habs_lt (a := a)
    have hx₂_pos := oneVarRatio₂_pos habs_pos habs_lt (a := a)
    have hx₁_lt1 : oneVarRatio₁ |ρ| a < 1 := by
      unfold oneVarRatio₁
      rw [div_lt_one (by linarith)]
      nlinarith
    have hx₁_lt_x₂ : oneVarRatio₁ |ρ| a < oneVarRatio₂ |ρ| a := by
      rw [← sub_pos, oneVarRatio_sub habs_pos habs_lt]
      have h1r2 : 0 < 1 - |ρ| ^ 2 := by nlinarith
      have hsq : 0 < (1 - a) ^ 2 := sq_pos_of_ne_zero (by linarith)
      exact div_pos (mul_pos habs_pos hsq) h1r2
    have hx₂_gt1 : 1 < oneVarRatio₂ |ρ| a := by
      by_contra hle
      push Not at hle
      have hlog₁ : |Real.log (oneVarRatio₁ |ρ| a)| = Real.log (oneVarRatio₁ |ρ| a)⁻¹ := by
        rw [abs_of_neg (Real.log_neg hx₁_pos hx₁_lt1), Real.log_inv]
      have hlog₂ : |Real.log (oneVarRatio₂ |ρ| a)| = Real.log (oneVarRatio₂ |ρ| a)⁻¹ := by
        rcases eq_or_lt_of_le hle with h1' | hlt1'
        · rw [h1', Real.log_one, abs_zero, inv_one, Real.log_one]
        · rw [abs_of_neg (Real.log_neg hx₂_pos hlt1'), Real.log_inv]
      rw [hlog₁, hlog₂] at h_abs
      have hinv_eq := Real.log_injOn_pos (inv_pos.mpr hx₂_pos) (inv_pos.mpr hx₁_pos) h_abs
      have hx_eq := inv_injective hinv_eq
      linarith
    rw [abs_of_pos (Real.log_pos hx₂_gt1), abs_of_neg (Real.log_neg hx₁_pos hx₁_lt1),
      ← Real.log_inv] at h_abs
    have hinv_eq := Real.log_injOn_pos hx₂_pos (inv_pos.mpr hx₁_pos) h_abs
    have hx₁x₂ : oneVarRatio₁ |ρ| a * oneVarRatio₂ |ρ| a = 1 := by
      rw [hinv_eq, mul_inv_cancel₀ hx₁_pos.ne']
    have hnum0 : (a ^ 2 - 1) * (a ^ 2 - (4 * ρ ^ 2 - 3)) = 0 := by
      have hid := oneVarRatio_mul_sub habs_pos habs_lt (a := a)
      rw [hx₁x₂, sub_self, sq_abs] at hid
      have hden : 4 * (1 - ρ ^ 2) ≠ 0 := by nlinarith
      exact (div_eq_zero_iff.mp hid.symm).resolve_right hden
    rcases mul_eq_zero.mp hnum0 with h1' | h2'
    · nlinarith
    · rcases hreg with hr_le | ha_gt
      · have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
        have hsqrt_pos : 0 < Real.sqrt 3 / 2 := by positivity
        have h3 : |ρ| ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hsqrt_pos]; exact hr_le)
        rw [sq_abs] at h3
        nlinarith [sq_pos_of_ne_zero ha₀.ne']
      · have h4r_nn : 0 ≤ 4 * ρ ^ 2 - 3 := by linarith [sq_nonneg a]
        have ha_sq : 4 * ρ ^ 2 - 3 < a ^ 2 := by
          have h := (sq_lt_sq (a := Real.sqrt (4 * ρ ^ 2 - 3)) (b := a)).mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos ha₀]; exact ha_gt)
          rwa [Real.sq_sqrt h4r_nn] at h
        linarith
  exact lt_of_le_of_ne (not_lt.mp h_not_gt) h_ne

end OneVarianceChange

/-! ### Proposition 4: Change in Correlation -/

section CorrelationChange

private lemma cor_abs_log_ratio_lt_iff {r a : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (har₁ : -1 < a * r) (har₂ : a * r < 1) (ha₁ : a ≠ 1) :
    |Real.log ((1 + a * r) / (1 + r))| < |Real.log ((1 - a * r) / (1 - r))| ↔ -1 < a := by
  let y₁ : ℝ := (1 + a * r) / (1 + r)
  let y₂ : ℝ := (1 - a * r) / (1 - r)
  have hy₁_pos : 0 < y₁ := div_pos (by linarith) (by linarith)
  have hy₂_pos : 0 < y₂ := div_pos (by linarith) (by linarith)
  change |Real.log y₁| < |Real.log y₂| ↔ -1 < a
  rcases lt_or_gt_of_ne ha₁ with ha_lt1 | ha_gt1
  · -- Subcase $a < 1$: $y_2 > 1$ and $0 < y_1 < 1$
    have hy₂_gt1 : 1 < y₂ := by
      dsimp only [y₂]
      rw [one_lt_div (by linarith)]
      nlinarith
    have hy₁_lt1 : y₁ < 1 := by
      dsimp only [y₁]
      rw [div_lt_one (by linarith)]
      nlinarith
    rw [abs_of_pos (Real.log_pos hy₂_gt1), abs_of_neg (Real.log_neg hy₁_pos hy₁_lt1),
      ← Real.log_inv, Real.log_lt_log_iff (inv_pos.mpr hy₁_pos) hy₂_pos]
    dsimp only [y₁, y₂]
    rw [inv_div, div_lt_div_iff₀ (by linarith) (by linarith)]
    have hid : (1 - a * r) * (1 + a * r) - (1 + r) * (1 - r) = r ^ 2 * (1 - a ^ 2) := by ring
    constructor
    · intro hlt
      have hpos : 0 < r ^ 2 * (1 - a ^ 2) := by linarith
      have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr₀.ne'
      have ha2 : a ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg (a + 1)]
    · intro ha_gt_neg1
      have ha2 : a ^ 2 < 1 := by nlinarith
      have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr₀.ne'
      have hpos : 0 < r ^ 2 * (1 - a ^ 2) := mul_pos hr2 (by linarith)
      linarith
  · -- Subcase $a > 1$: $0 < y_2 < 1$ and $y_1 > 1$, so $|\log y_2| > |\log y_1|$ always holds
    have hy₂_lt1 : y₂ < 1 := by
      dsimp only [y₂]
      rw [div_lt_one (by linarith)]
      nlinarith
    have hy₁_gt1 : 1 < y₁ := by
      dsimp only [y₁]
      rw [one_lt_div (by linarith)]
      nlinarith
    rw [abs_of_neg (Real.log_neg hy₂_pos hy₂_lt1), abs_of_pos (Real.log_pos hy₁_gt1),
      ← Real.log_inv, Real.log_lt_log_iff hy₁_pos (inv_pos.mpr hy₂_pos)]
    dsimp only [y₁, y₂]
    rw [inv_div, div_lt_div_iff₀ (by linarith) (by linarith)]
    have hid : (1 - r) * (1 + r) - (1 + a * r) * (1 - a * r) = r ^ 2 * (a ^ 2 - 1) := by ring
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr₀.ne'
    have ha2 : 1 < a ^ 2 := by nlinarith
    have hpos : 0 < r ^ 2 * (a ^ 2 - 1) := mul_pos hr2 (by linarith)
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Proposition 4: when $\mu_1 = \mu_2 = 0$, $a_{11} = a_{22} = 1$, and
$a_{12} = a \ne 1$ satisfies `-1 < ρ < 1`, `ρ ≠ 0`, and `-1 < a * ρ < 1`, we have $H_2 > H_1$
for every $a > -1$. -/
theorem prop_cor_gt {ρ a : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hρ : ρ ≠ 0)
    (h1 : -1 < a * ρ) (h2 : a * ρ < 1) (ha₁ : a ≠ 1) (ha_gt : -1 < a) :
    bivariatePrincipalSensitivity ρ 0 0 1 a 1 <
      bivariateMinorSensitivity ρ 0 0 1 a 1 := by
  have habs_pos : 0 < |ρ| := abs_pos.mpr hρ
  have habs_lt : |ρ| < 1 := abs_lt.mpr ⟨hρ₁, hρ₂⟩
  have har_abs : abs (a * |ρ|) < 1 := by
    rw [abs_mul, abs_abs, ← abs_mul]
    exact abs_lt.mpr ⟨h1, h2⟩
  have har₁ : -1 < a * |ρ| := (abs_lt.mp har_abs).1
  have har₂ : a * |ρ| < 1 := (abs_lt.mp har_abs).2
  rw [bivariateMinorSensitivity_gt_principal_iff_abs_log_ratio
    hρ₁ hρ₂ zero_lt_one zero_lt_one h1 h2]
  have hs₁ : ((1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 + 1 * 1 * a * |ρ|) / (1 + |ρ|) =
      (1 + a * |ρ|) / (1 + |ρ|) := by ring
  have hs₂ : ((1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 - 1 * 1 * a * |ρ|) / (1 - |ρ|) =
      (1 - a * |ρ|) / (1 - |ρ|) := by ring
  rw [hs₁, hs₂]
  exact (cor_abs_log_ratio_lt_iff habs_pos habs_lt har₁ har₂ ha₁).mpr ha_gt

/-- Companion to Proposition 4 (`\label{prop:cor}`, line 523): if the correlation changes sign
and increases in magnitude ($a < -1$ with $-1 < a\rho < 1$), then $H_2 < H_1$. -/
theorem prop_cor_lt {ρ a : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hρ : ρ ≠ 0)
    (h1 : -1 < a * ρ) (h2 : a * ρ < 1) (ha_lt : a < -1) :
    bivariateMinorSensitivity ρ 0 0 1 a 1 <
      bivariatePrincipalSensitivity ρ 0 0 1 a 1 := by
  have habs_pos : 0 < |ρ| := abs_pos.mpr hρ
  have habs_lt : |ρ| < 1 := abs_lt.mpr ⟨hρ₁, hρ₂⟩
  have har_abs : abs (a * |ρ|) < 1 := by
    rw [abs_mul, abs_abs, ← abs_mul]
    exact abs_lt.mpr ⟨h1, h2⟩
  have har₁ : -1 < a * |ρ| := (abs_lt.mp har_abs).1
  have har₂ : a * |ρ| < 1 := (abs_lt.mp har_abs).2
  let y₁ : ℝ := (1 + a * |ρ|) / (1 + |ρ|)
  let y₂ : ℝ := (1 - a * |ρ|) / (1 - |ρ|)
  have hy₁_pos : 0 < y₁ := div_pos (by linarith) (by linarith)
  have hy₂_pos : 0 < y₂ := div_pos (by linarith) (by linarith)
  have hy₂_gt1 : 1 < y₂ := by
    dsimp only [y₂]
    rw [one_lt_div (by linarith)]
    nlinarith
  have hy₁_lt1 : y₁ < 1 := by
    dsimp only [y₁]
    rw [div_lt_one (by linarith)]
    nlinarith
  have h_log_lt : |Real.log y₂| < |Real.log y₁| := by
    rw [abs_of_pos (Real.log_pos hy₂_gt1), abs_of_neg (Real.log_neg hy₁_pos hy₁_lt1),
      ← Real.log_inv, Real.log_lt_log_iff hy₂_pos (inv_pos.mpr hy₁_pos)]
    dsimp only [y₁, y₂]
    rw [inv_div, div_lt_div_iff₀ (by linarith) (by linarith)]
    have hid : (1 + |ρ|) * (1 - |ρ|) - (1 - a * |ρ|) * (1 + a * |ρ|) =
        |ρ| ^ 2 * (a ^ 2 - 1) := by ring
    have hr2 : 0 < |ρ| ^ 2 := sq_pos_of_ne_zero habs_pos.ne'
    have ha2 : 1 < a ^ 2 := by nlinarith
    have hpos : 0 < |ρ| ^ 2 * (a ^ 2 - 1) := mul_pos hr2 (by linarith)
    linarith
  have h_not_gt : ¬ (bivariatePrincipalSensitivity ρ 0 0 1 a 1 <
      bivariateMinorSensitivity ρ 0 0 1 a 1) := by
    rw [bivariateMinorSensitivity_gt_principal_iff_abs_log_ratio
      hρ₁ hρ₂ zero_lt_one zero_lt_one h1 h2]
    have hs₁ : ((1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 + 1 * 1 * a * |ρ|) / (1 + |ρ|) = y₁ := by
      dsimp only [y₁]; ring
    have hs₂ : ((1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 - 1 * 1 * a * |ρ|) / (1 - |ρ|) = y₂ := by
      dsimp only [y₂]; ring
    rw [hs₁, hs₂]
    exact not_lt.mpr h_log_lt.le
  have h_ne : bivariateMinorSensitivity ρ 0 0 1 a 1 ≠
      bivariatePrincipalSensitivity ρ 0 0 1 a 1 := by
    intro heq
    rw [bivariateMinorSensitivity_eq_principal_iff_abs_log_ratio
      hρ₁ hρ₂ zero_lt_one zero_lt_one h1 h2] at heq
    have hs₁ : ((1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 + 1 * 1 * a * |ρ|) / (1 + |ρ|) = y₁ := by
      dsimp only [y₁]; ring
    have hs₂ : ((1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 - 1 * 1 * a * |ρ|) / (1 - |ρ|) = y₂ := by
      dsimp only [y₂]; ring
    rw [hs₁, hs₂] at heq
    exact ne_of_lt h_log_lt heq
  exact lt_of_le_of_ne (not_lt.mp h_not_gt) h_ne

/-- Sign-flip boundary for Proposition 4: when $a = -1$ (pure sign reversal
of correlation), both projections have equal sensitivity ($H_2 = H_1$). -/
theorem prop_cor_eq {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    bivariateMinorSensitivity ρ 0 0 1 (-1) 1 =
      bivariatePrincipalSensitivity ρ 0 0 1 (-1) 1 := by
  have h1 : -1 < (-1 : ℝ) * ρ := by linarith
  have h2 : (-1 : ℝ) * ρ < 1 := by linarith
  rw [bivariateMinorSensitivity_eq_principal_iff_abs_log_ratio
    hρ₁ hρ₂ zero_lt_one zero_lt_one h1 h2]
  have hs₁ : ((1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 - 1 * 1 * (-1) * |ρ|) / (1 - |ρ|) =
      (1 + |ρ|) / (1 - |ρ|) := by ring
  have hs₂ : ((1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 1 ^ 2 + 1 * 1 * (-1) * |ρ|) / (1 + |ρ|) =
      (1 - |ρ|) / (1 + |ρ|) := by ring
  rw [hs₁, hs₂, ← inv_div (1 + |ρ|) (1 - |ρ|), Real.log_inv, abs_neg]

end CorrelationChange

end Papers.arxiv_1905_06318
