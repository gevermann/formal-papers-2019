module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Matabuena, "Energy distance and
   kernel mean embedding for two sample survival test", arXiv:1901.00833 (v1),
   https://arxiv.org/abs/1901.00833v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_00833.BenchmarkModels
public import Papers.arxiv_1901_00833.EnergyAndKernels
public import Papers.arxiv_1901_00833.KaplanMeierWeights

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Censored Energy-Distance and Kernel MMD Statistics & Unnormalized Limit Pathologies

Formalization of Section 5.1 of Marcos Matabuena, *"Energy distance and kernel mean embedding for
two sample survival test"*, `arXiv:1901.00833v1`, proved in Lean under standard Lean axioms.

## Main declarations

- `censoredEnergyVStat`, `censoredMmdVStat`, `censoredMmdVStat_nonneg`,
  `unnormalizedCensoredEnergy`, `unnormalizedCensoredMmd`, `censoredEnergyUStat`,
  `censoredMmdUStat`, `scaledCensoredEnergyStat`, `scaledCensoredMmdStat`: two-sample right-censored
  Kaplan–Meier $V$-statistics, unnormalized population limit functionals, normalized Kaplan–Meier
  $U$-statistics, and scaled two-sample test statistics, with within-group permutation invariance
  and two-sample symmetry.
- `unnormalizedCensoredEnergy_eq_zero_of_eq`, `unnormalizedCensoredMmd_eq_zero_of_eq`,
  `exists_unnormalizedCensoredEnergy_gaussian_uniform_neg`,
  `exists_posSupport_unnormalizedCensoredEnergy_neg`,
  `exists_posSupport_ne_and_unnormalizedCensored_eq_zero`: null vanishing under equal endpoints,
  literal Gaussian vs Uniform negativity witness, standing-assumption-compliant positive-support
  $(0, \infty)$ negativity witness, and non-identifiability witness ($P_0 \ne P_1$ with zero
  unnormalized limit discrepancy).

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`, Section 5.1,
lines 838–960):

- Lines 863–872 (Eqs. 19–20): `censoredEnergyVStat`, `censoredMmdVStat`, `censoredMmdVStat_nonneg`.
- Lines 904–920 (Eqs. 23–24, line 919): `unnormalizedCensoredEnergy`, `unnormalizedCensoredMmd`,
  `unnormalizedCensoredEnergy_eq_zero_of_eq`, `unnormalizedCensoredMmd_eq_zero_of_eq`,
  `exists_unnormalizedCensoredEnergy_gaussian_uniform_neg`,
  `exists_posSupport_unnormalizedCensoredEnergy_neg`,
  `exists_posSupport_ne_and_unnormalizedCensored_eq_zero`.
- Lines 927–957 (Eqs. 25–27): `censoredEnergyUStat`, `censoredMmdUStat`,
  `scaledCensoredEnergyStat`, `scaledCensoredMmdStat`.

## Formalization notes

- Section 5.1, lines 866, 870, 934, 939 (Eqs. 19–20, 25–26): the cross-sample terms print
  $W^1_{i:n_1}$ instead of $W^1_{j:n_1}$, Eq. 20 prints $j = 1i$ in the second sum, Eq. 25 prints
  $j \neq i$ in the cross denominator and $i \neq j$ in the third numerator, and Eq. 26 prints
  $j = 1$ in the first denominator (`censoredEnergyVStat`, `censoredMmdVStat`,
  `censoredEnergyUStat`, `censoredMmdUStat` formalize the intended full cross sums and off-diagonal
  within-group sums).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_1901_00833

/-! ### 1. Section 5.1 Censored $V$-Statistics, Unnormalized Limits, Normalized $U$-Statistics &
Scaled Statistics -/

section Section51Statistics

/-- Censored Kaplan–Meier $V$-statistic for one-dimensional $\alpha$-energy distance. -/
noncomputable def censoredEnergyVStat {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ)
    (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  2 * (∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * |X₀ i - X₁ j| ^ α) -
    (∑ i : Fin n₀, ∑ j : Fin n₀, kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j * |X₀ i - X₀ j| ^ α) -
    (∑ i : Fin n₁, ∑ j : Fin n₁, kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j * |X₁ i - X₁ j| ^ α)

theorem censoredEnergyVStat_def {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool)
    (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    censoredEnergyVStat α X₀ δ₀ X₁ δ₁ =
      2 * (∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * |X₀ i - X₁ j| ^ α) -
        (∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j * |X₀ i - X₀ j| ^ α) -
        (∑ i, ∑ j, kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j * |X₁ i - X₁ j| ^ α) := by rfl

/-- Censored Kaplan–Meier $V$-statistic for quadratic kernel maximum mean discrepancy. -/
noncomputable def censoredMmdVStat {n₀ n₁ : ℕ} (K : ℝ → ℝ → ℝ) (X₀ : Fin n₀ → ℝ)
    (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  (∑ i : Fin n₀, ∑ j : Fin n₀, kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j * K (X₀ i) (X₀ j)) +
    (∑ i : Fin n₁, ∑ j : Fin n₁, kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j * K (X₁ i) (X₁ j)) -
    2 * (∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * K (X₀ i) (X₁ j))

theorem censoredMmdVStat_def {n₀ n₁ : ℕ} (K : ℝ → ℝ → ℝ) (X₀ : Fin n₀ → ℝ)
    (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    censoredMmdVStat K X₀ δ₀ X₁ δ₁ =
      (∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j * K (X₀ i) (X₀ j)) +
        (∑ i, ∑ j, kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j * K (X₁ i) (X₁ j)) -
        2 * (∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * K (X₀ i) (X₁ j)) := by rfl

/-- Nonnegativity of `censoredMmdVStat` for any positive-semidefinite kernel `K`. -/
theorem censoredMmdVStat_nonneg {n₀ n₁ : ℕ} {K : ℝ → ℝ → ℝ} (hK : Matrix.PosSemidef K)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    0 ≤ censoredMmdVStat K X₀ δ₀ X₁ δ₁ := by
  have hsymm : ∀ x y, K x y = K y x := fun x y ↦ by
    simpa using hK.isHermitian.apply y x
  have hpsd := (TauCeti.posSemidef_iff_finite_sum.mp hK).2 (ι := Fin n₀ ⊕ Fin n₁)
    (Sum.elim X₀ X₁) (Sum.elim (kmWeight X₀ δ₀) (-kmWeight X₁ δ₁))
  have hcross1 : (∑ i : Fin n₀, ∑ j : Fin n₁,
      kmWeight X₀ δ₀ i * K (X₀ i) (X₁ j) * kmWeight X₁ δ₁ j) =
      ∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * K (X₀ i) (X₁ j) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcross2 : (∑ i : Fin n₁, ∑ j : Fin n₀,
      kmWeight X₁ δ₁ i * K (X₁ i) (X₀ j) * kmWeight X₀ δ₀ j) =
      ∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * K (X₀ i) (X₁ j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hsymm (X₁ j) (X₀ i)]; ring
  have hg0 : (∑ i : Fin n₀, ∑ j : Fin n₀,
      kmWeight X₀ δ₀ i * K (X₀ i) (X₀ j) * kmWeight X₀ δ₀ j) =
      ∑ i : Fin n₀, ∑ j : Fin n₀, kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j * K (X₀ i) (X₀ j) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg1 : (∑ i : Fin n₁, ∑ j : Fin n₁,
      kmWeight X₁ δ₁ i * K (X₁ i) (X₁ j) * kmWeight X₁ δ₁ j) =
      ∑ i : Fin n₁, ∑ j : Fin n₁, kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j * K (X₁ i) (X₁ j) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp : (∑ a : Fin n₀ ⊕ Fin n₁, ∑ b : Fin n₀ ⊕ Fin n₁,
      star (Sum.elim (kmWeight X₀ δ₀) (-kmWeight X₁ δ₁) a) *
        K (Sum.elim X₀ X₁ a) (Sum.elim X₀ X₁ b) *
        Sum.elim (kmWeight X₀ δ₀) (-kmWeight X₁ δ₁) b) =
      censoredMmdVStat K X₀ δ₀ X₁ δ₁ := by
    simp only [star_trivial, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hcross1, hcross2, hg0, hg1, censoredMmdVStat_def]
    ring
  rw [← hexp]; exact hpsd

/-- Unnormalized population censored $\alpha$-energy functional evaluated on restricted
subdistribution measures $P_0' = P_0|_{\mathrm{posObsSet}(P_0, Q_0)}$ and
$P_1' = P_1|_{\mathrm{posObsSet}(P_1, Q_1)}$. -/
noncomputable def unnormalizedCensoredEnergy (α : ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) : ℝ :=
  genEnergyDist (fun x y : ℝ ↦ |x - y| ^ α) (censoredLimitMeasure P₀ Q₀)
    (censoredLimitMeasure P₁ Q₁)

theorem unnormalizedCensoredEnergy_def (α : ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) :
    unnormalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ =
      genEnergyDist (fun x y : ℝ ↦ |x - y| ^ α) (censoredLimitMeasure P₀ Q₀)
        (censoredLimitMeasure P₁ Q₁) := by rfl

/-- Unnormalized population censored MMD functional evaluated on restricted subdistribution
measures $P_0'$ and $P_1'$. -/
noncomputable def unnormalizedCensoredMmd (K : ℝ → ℝ → ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) : ℝ :=
  mmdSq K (censoredLimitMeasure P₀ Q₀) (censoredLimitMeasure P₁ Q₁)

theorem unnormalizedCensoredMmd_def (K : ℝ → ℝ → ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) :
    unnormalizedCensoredMmd K P₀ Q₀ P₁ Q₁ =
      mmdSq K (censoredLimitMeasure P₀ Q₀) (censoredLimitMeasure P₁ Q₁) := by rfl

/-- Explicit `posObsSet` set-integral expansion of `unnormalizedCensoredEnergy`. -/
theorem unnormalizedCensoredEnergy_eq_setIntegrals (α : ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) :
    unnormalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ =
      2 * (∫ x in posObsSet P₀ Q₀, ∫ y in posObsSet P₁ Q₁, |x - y| ^ α ∂P₁ ∂P₀) -
        (∫ x in posObsSet P₀ Q₀, ∫ x' in posObsSet P₀ Q₀, |x - x'| ^ α ∂P₀ ∂P₀) -
        (∫ y in posObsSet P₁ Q₁, ∫ y' in posObsSet P₁ Q₁, |y - y'| ^ α ∂P₁ ∂P₁) := by
  rw [unnormalizedCensoredEnergy_def, genEnergyDist_def, censoredLimitMeasure_def,
    censoredLimitMeasure_def]

/-- Explicit `posObsSet` set-integral expansion of `unnormalizedCensoredMmd`. -/
theorem unnormalizedCensoredMmd_eq_setIntegrals (K : ℝ → ℝ → ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) :
    unnormalizedCensoredMmd K P₀ Q₀ P₁ Q₁ =
      (∫ x in posObsSet P₀ Q₀, ∫ x' in posObsSet P₀ Q₀, K x x' ∂P₀ ∂P₀) +
        (∫ y in posObsSet P₁ Q₁, ∫ y' in posObsSet P₁ Q₁, K y y' ∂P₁ ∂P₁) -
        2 * (∫ x in posObsSet P₀ Q₀, ∫ y in posObsSet P₁ Q₁, K x y ∂P₁ ∂P₀) := by
  rw [unnormalizedCensoredMmd_def, mmdSq_def, censoredLimitMeasure_def, censoredLimitMeasure_def]

/-- Normalized Kaplan–Meier $U$-statistic for one-dimensional $\alpha$-energy distance under right
censoring. -/
noncomputable def censoredEnergyUStat {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ)
    (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  2 * ((∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * |X₀ i - X₁ j| ^ α) /
      (∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j)) -
    (∑ i : Fin n₀, ∑ j ∈ Finset.univ.erase i,
        kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j * |X₀ i - X₀ j| ^ α) /
      (∑ i : Fin n₀, ∑ j ∈ Finset.univ.erase i, kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j) -
    (∑ i : Fin n₁, ∑ j ∈ Finset.univ.erase i,
        kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j * |X₁ i - X₁ j| ^ α) /
      (∑ i : Fin n₁, ∑ j ∈ Finset.univ.erase i, kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j)

theorem censoredEnergyUStat_def {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool)
    (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    censoredEnergyUStat α X₀ δ₀ X₁ δ₁ =
      2 * ((∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * |X₀ i - X₁ j| ^ α) /
          (∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j)) -
        (∑ i, ∑ j ∈ Finset.univ.erase i,
            kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j * |X₀ i - X₀ j| ^ α) /
          (∑ i, ∑ j ∈ Finset.univ.erase i, kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j) -
        (∑ i, ∑ j ∈ Finset.univ.erase i,
            kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j * |X₁ i - X₁ j| ^ α) /
          (∑ i, ∑ j ∈ Finset.univ.erase i, kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j) := by rfl

/-- Normalized Kaplan–Meier $U$-statistic for quadratic kernel maximum mean discrepancy under right
censoring. -/
noncomputable def censoredMmdUStat {n₀ n₁ : ℕ} (K : ℝ → ℝ → ℝ) (X₀ : Fin n₀ → ℝ)
    (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  (∑ i : Fin n₀, ∑ j ∈ Finset.univ.erase i,
      kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j * K (X₀ i) (X₀ j)) /
    (∑ i : Fin n₀, ∑ j ∈ Finset.univ.erase i, kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j) +
  (∑ i : Fin n₁, ∑ j ∈ Finset.univ.erase i,
      kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j * K (X₁ i) (X₁ j)) /
    (∑ i : Fin n₁, ∑ j ∈ Finset.univ.erase i, kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j) -
  2 * ((∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * K (X₀ i) (X₁ j)) /
    (∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j))

theorem censoredMmdUStat_def {n₀ n₁ : ℕ} (K : ℝ → ℝ → ℝ) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool)
    (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    censoredMmdUStat K X₀ δ₀ X₁ δ₁ =
      (∑ i, ∑ j ∈ Finset.univ.erase i,
          kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j * K (X₀ i) (X₀ j)) /
        (∑ i, ∑ j ∈ Finset.univ.erase i, kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j) +
      (∑ i, ∑ j ∈ Finset.univ.erase i,
          kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j * K (X₁ i) (X₁ j)) /
        (∑ i, ∑ j ∈ Finset.univ.erase i, kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j) -
      2 * ((∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * K (X₀ i) (X₁ j)) /
        (∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j)) := by rfl

/-- Scaled two-sample censored $\alpha$-energy test statistic
$T_{\hat{\epsilon}_\alpha} = \frac{n_0 n_1}{n_0 + n_1} \hat{\epsilon}_\alpha$. -/
noncomputable def scaledCensoredEnergyStat {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ)
    (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  (((n₀ : ℝ) * (n₁ : ℝ)) / ((n₀ : ℝ) + (n₁ : ℝ))) * censoredEnergyUStat α X₀ δ₀ X₁ δ₁

theorem scaledCensoredEnergyStat_def {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool)
    (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    scaledCensoredEnergyStat α X₀ δ₀ X₁ δ₁ =
      (((n₀ : ℝ) * (n₁ : ℝ)) / ((n₀ : ℝ) + (n₁ : ℝ))) * censoredEnergyUStat α X₀ δ₀ X₁ δ₁ := by
  rfl

/-- Scaled two-sample censored kernel MMD test statistic
$T_{\hat{\gamma}_K^2} = \frac{n_0 n_1}{n_0 + n_1} \hat{\gamma}_K^2$. -/
noncomputable def scaledCensoredMmdStat {n₀ n₁ : ℕ} (K : ℝ → ℝ → ℝ) (X₀ : Fin n₀ → ℝ)
    (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  (((n₀ : ℝ) * (n₁ : ℝ)) / ((n₀ : ℝ) + (n₁ : ℝ))) * censoredMmdUStat K X₀ δ₀ X₁ δ₁

theorem scaledCensoredMmdStat_def {n₀ n₁ : ℕ} (K : ℝ → ℝ → ℝ) (X₀ : Fin n₀ → ℝ)
    (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    scaledCensoredMmdStat K X₀ δ₀ X₁ δ₁ =
      (((n₀ : ℝ) * (n₁ : ℝ)) / ((n₀ : ℝ) + (n₁ : ℝ))) * censoredMmdUStat K X₀ δ₀ X₁ δ₁ := by rfl

private lemma sum_kmWeight_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Fin n → ℝ) (δ : Fin n → Bool)
    (f : ℝ → ℝ → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
        kmWeight (X ∘ π) (δ ∘ π) i * kmWeight (X ∘ π) (δ ∘ π) j *
          f ((X ∘ π) i) ((X ∘ π) j)) =
      ∑ i : Fin n, ∑ j : Fin n, kmWeight X δ i * kmWeight X δ j * f (X i) (X j) := by
  simp_rw [kmWeight_comp_equiv π X δ, Function.comp_apply]
  have h1 := π.sum_comp (Finset.univ : Finset (Fin n))
    (fun i ↦ ∑ j : Fin n, kmWeight X δ i * kmWeight X δ (π j) * f (X i) (X (π j))) (by simp)
  rw [h1]
  exact Finset.sum_congr rfl fun i _ ↦
    π.sum_comp Finset.univ (fun j ↦ kmWeight X δ i * kmWeight X δ j * f (X i) (X j)) (by simp)

private lemma sum_kmWeight_cross_perm {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀))
    (π₁ : Equiv.Perm (Fin n₁)) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ)
    (δ₁ : Fin n₁ → Bool) (f : ℝ → ℝ → ℝ) :
    (∑ i : Fin n₀, ∑ j : Fin n₁,
        kmWeight (X₀ ∘ π₀) (δ₀ ∘ π₀) i * kmWeight (X₁ ∘ π₁) (δ₁ ∘ π₁) j *
          f ((X₀ ∘ π₀) i) ((X₁ ∘ π₁) j)) =
      ∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * f (X₀ i) (X₁ j) := by
  simp_rw [kmWeight_comp_equiv π₀ X₀ δ₀, kmWeight_comp_equiv π₁ X₁ δ₁, Function.comp_apply]
  have h1 := π₀.sum_comp (Finset.univ : Finset (Fin n₀))
    (fun i ↦ ∑ j : Fin n₁, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ (π₁ j) * f (X₀ i) (X₁ (π₁ j)))
    (by simp)
  rw [h1]
  exact Finset.sum_congr rfl fun i _ ↦
    π₁.sum_comp Finset.univ (fun j ↦ kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * f (X₀ i) (X₁ j))
      (by simp)

private lemma sum_kmWeight_erase_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Fin n → ℝ)
    (δ : Fin n → Bool) (f : ℝ → ℝ → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        kmWeight (X ∘ π) (δ ∘ π) i * kmWeight (X ∘ π) (δ ∘ π) j *
          f ((X ∘ π) i) ((X ∘ π) j)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        kmWeight X δ i * kmWeight X δ j * f (X i) (X j) := by
  simp_rw [kmWeight_comp_equiv π X δ, Function.comp_apply]
  refine Finset.sum_bijective π π.bijective (fun _ ↦ by simp) fun i _ ↦ ?_
  refine Finset.sum_bij (fun j _ ↦ π j) ?_ (fun _ _ _ _ h ↦ π.injective h) ?_ (fun _ _ ↦ rfl)
  · intro j hj
    exact Finset.mem_erase.mpr ⟨π.injective.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
  · intro b hb
    exact ⟨π.symm b, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1
      (by simpa using congrArg π h), Finset.mem_univ _⟩, by simp⟩

/-- Within-group permutation invariance of `censoredEnergyVStat`. -/
theorem censoredEnergyVStat_comp_perm {n₀ n₁ : ℕ} (α : ℝ) (π₀ : Equiv.Perm (Fin n₀))
    (π₁ : Equiv.Perm (Fin n₁)) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ)
    (δ₁ : Fin n₁ → Bool) :
    censoredEnergyVStat α (X₀ ∘ π₀) (δ₀ ∘ π₀) (X₁ ∘ π₁) (δ₁ ∘ π₁) =
      censoredEnergyVStat α X₀ δ₀ X₁ δ₁ := by
  rw [censoredEnergyVStat_def, censoredEnergyVStat_def,
    sum_kmWeight_cross_perm π₀ π₁ X₀ δ₀ X₁ δ₁ (fun x y ↦ |x - y| ^ α),
    sum_kmWeight_perm π₀ X₀ δ₀ (fun x y ↦ |x - y| ^ α),
    sum_kmWeight_perm π₁ X₁ δ₁ (fun x y ↦ |x - y| ^ α)]

/-- Within-group permutation invariance of `censoredMmdVStat`. -/
theorem censoredMmdVStat_comp_perm {n₀ n₁ : ℕ} (K : ℝ → ℝ → ℝ) (π₀ : Equiv.Perm (Fin n₀))
    (π₁ : Equiv.Perm (Fin n₁)) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ)
    (δ₁ : Fin n₁ → Bool) :
    censoredMmdVStat K (X₀ ∘ π₀) (δ₀ ∘ π₀) (X₁ ∘ π₁) (δ₁ ∘ π₁) =
      censoredMmdVStat K X₀ δ₀ X₁ δ₁ := by
  rw [censoredMmdVStat_def, censoredMmdVStat_def,
    sum_kmWeight_perm π₀ X₀ δ₀ K, sum_kmWeight_perm π₁ X₁ δ₁ K,
    sum_kmWeight_cross_perm π₀ π₁ X₀ δ₀ X₁ δ₁ K]

/-- Within-group permutation invariance of `censoredEnergyUStat`. -/
theorem censoredEnergyUStat_comp_perm {n₀ n₁ : ℕ} (α : ℝ) (π₀ : Equiv.Perm (Fin n₀))
    (π₁ : Equiv.Perm (Fin n₁)) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ)
    (δ₁ : Fin n₁ → Bool) :
    censoredEnergyUStat α (X₀ ∘ π₀) (δ₀ ∘ π₀) (X₁ ∘ π₁) (δ₁ ∘ π₁) =
      censoredEnergyUStat α X₀ δ₀ X₁ δ₁ := by
  have hd_cross : (∑ i, ∑ j, kmWeight (X₀ ∘ π₀) (δ₀ ∘ π₀) i * kmWeight (X₁ ∘ π₁) (δ₁ ∘ π₁) j) =
      ∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j := by
    simpa only [mul_one] using sum_kmWeight_cross_perm π₀ π₁ X₀ δ₀ X₁ δ₁ (fun _ _ ↦ 1)
  have hd0 : (∑ i, ∑ j ∈ Finset.univ.erase i,
        kmWeight (X₀ ∘ π₀) (δ₀ ∘ π₀) i * kmWeight (X₀ ∘ π₀) (δ₀ ∘ π₀) j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j := by
    simpa only [mul_one] using sum_kmWeight_erase_perm π₀ X₀ δ₀ (fun _ _ ↦ 1)
  have hd1 : (∑ i, ∑ j ∈ Finset.univ.erase i,
        kmWeight (X₁ ∘ π₁) (δ₁ ∘ π₁) i * kmWeight (X₁ ∘ π₁) (δ₁ ∘ π₁) j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j := by
    simpa only [mul_one] using sum_kmWeight_erase_perm π₁ X₁ δ₁ (fun _ _ ↦ 1)
  rw [censoredEnergyUStat_def, censoredEnergyUStat_def,
    sum_kmWeight_cross_perm π₀ π₁ X₀ δ₀ X₁ δ₁ (fun x y ↦ |x - y| ^ α), hd_cross,
    sum_kmWeight_erase_perm π₀ X₀ δ₀ (fun x y ↦ |x - y| ^ α), hd0,
    sum_kmWeight_erase_perm π₁ X₁ δ₁ (fun x y ↦ |x - y| ^ α), hd1]

/-- Within-group permutation invariance of `censoredMmdUStat`. -/
theorem censoredMmdUStat_comp_perm {n₀ n₁ : ℕ} (K : ℝ → ℝ → ℝ) (π₀ : Equiv.Perm (Fin n₀))
    (π₁ : Equiv.Perm (Fin n₁)) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ)
    (δ₁ : Fin n₁ → Bool) :
    censoredMmdUStat K (X₀ ∘ π₀) (δ₀ ∘ π₀) (X₁ ∘ π₁) (δ₁ ∘ π₁) =
      censoredMmdUStat K X₀ δ₀ X₁ δ₁ := by
  have hd_cross : (∑ i, ∑ j, kmWeight (X₀ ∘ π₀) (δ₀ ∘ π₀) i * kmWeight (X₁ ∘ π₁) (δ₁ ∘ π₁) j) =
      ∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j := by
    simpa only [mul_one] using sum_kmWeight_cross_perm π₀ π₁ X₀ δ₀ X₁ δ₁ (fun _ _ ↦ 1)
  have hd0 : (∑ i, ∑ j ∈ Finset.univ.erase i,
        kmWeight (X₀ ∘ π₀) (δ₀ ∘ π₀) i * kmWeight (X₀ ∘ π₀) (δ₀ ∘ π₀) j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, kmWeight X₀ δ₀ i * kmWeight X₀ δ₀ j := by
    simpa only [mul_one] using sum_kmWeight_erase_perm π₀ X₀ δ₀ (fun _ _ ↦ 1)
  have hd1 : (∑ i, ∑ j ∈ Finset.univ.erase i,
        kmWeight (X₁ ∘ π₁) (δ₁ ∘ π₁) i * kmWeight (X₁ ∘ π₁) (δ₁ ∘ π₁) j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, kmWeight X₁ δ₁ i * kmWeight X₁ δ₁ j := by
    simpa only [mul_one] using sum_kmWeight_erase_perm π₁ X₁ δ₁ (fun _ _ ↦ 1)
  rw [censoredMmdUStat_def, censoredMmdUStat_def,
    sum_kmWeight_erase_perm π₀ X₀ δ₀ K, hd0,
    sum_kmWeight_erase_perm π₁ X₁ δ₁ K, hd1,
    sum_kmWeight_cross_perm π₀ π₁ X₀ δ₀ X₁ δ₁ K, hd_cross]

/-- Within-group permutation invariance of `scaledCensoredEnergyStat`. -/
theorem scaledCensoredEnergyStat_comp_perm {n₀ n₁ : ℕ} (α : ℝ) (π₀ : Equiv.Perm (Fin n₀))
    (π₁ : Equiv.Perm (Fin n₁)) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ)
    (δ₁ : Fin n₁ → Bool) :
    scaledCensoredEnergyStat α (X₀ ∘ π₀) (δ₀ ∘ π₀) (X₁ ∘ π₁) (δ₁ ∘ π₁) =
      scaledCensoredEnergyStat α X₀ δ₀ X₁ δ₁ := by
  rw [scaledCensoredEnergyStat_def, scaledCensoredEnergyStat_def,
    censoredEnergyUStat_comp_perm]

/-- Within-group permutation invariance of `scaledCensoredMmdStat`. -/
theorem scaledCensoredMmdStat_comp_perm {n₀ n₁ : ℕ} (K : ℝ → ℝ → ℝ) (π₀ : Equiv.Perm (Fin n₀))
    (π₁ : Equiv.Perm (Fin n₁)) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ)
    (δ₁ : Fin n₁ → Bool) :
    scaledCensoredMmdStat K (X₀ ∘ π₀) (δ₀ ∘ π₀) (X₁ ∘ π₁) (δ₁ ∘ π₁) =
      scaledCensoredMmdStat K X₀ δ₀ X₁ δ₁ := by
  rw [scaledCensoredMmdStat_def, scaledCensoredMmdStat_def,
    censoredMmdUStat_comp_perm]

private lemma sum_kmWeight_cross_swap {n₀ n₁ : ℕ} (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool)
    (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x) :
    (∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * f (X₀ i) (X₁ j)) =
      ∑ i : Fin n₁, ∑ j : Fin n₀, kmWeight X₁ δ₁ i * kmWeight X₀ δ₀ j * f (X₁ i) (X₀ j) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [hf (X₀ i) (X₁ j)]; ring

/-- Two-sample swap symmetry of `censoredEnergyVStat`. -/
theorem censoredEnergyVStat_symm {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool)
    (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    censoredEnergyVStat α X₀ δ₀ X₁ δ₁ = censoredEnergyVStat α X₁ δ₁ X₀ δ₀ := by
  have hc := sum_kmWeight_cross_swap X₀ δ₀ X₁ δ₁
    (fun x y ↦ congrArg (· ^ α) (abs_sub_comm x y))
  rw [censoredEnergyVStat_def, censoredEnergyVStat_def]
  change 2 * (∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * |X₀ i - X₁ j| ^ α) - _ - _ =
    2 * (∑ i, ∑ j, kmWeight X₁ δ₁ i * kmWeight X₀ δ₀ j * |X₁ i - X₀ j| ^ α) - _ - _
  rw [hc]; ring

/-- Two-sample swap symmetry of `censoredMmdVStat` for a symmetric kernel `K`. -/
theorem censoredMmdVStat_symm {n₀ n₁ : ℕ} {K : ℝ → ℝ → ℝ} (hK : ∀ x y, K x y = K y x)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    censoredMmdVStat K X₀ δ₀ X₁ δ₁ = censoredMmdVStat K X₁ δ₁ X₀ δ₀ := by
  rw [censoredMmdVStat_def, censoredMmdVStat_def, sum_kmWeight_cross_swap X₀ δ₀ X₁ δ₁ hK]; ring

/-- Two-sample swap symmetry of `censoredEnergyUStat`. -/
theorem censoredEnergyUStat_symm {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool)
    (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    censoredEnergyUStat α X₀ δ₀ X₁ δ₁ = censoredEnergyUStat α X₁ δ₁ X₀ δ₀ := by
  have hc := sum_kmWeight_cross_swap X₀ δ₀ X₁ δ₁
    (fun x y ↦ congrArg (· ^ α) (abs_sub_comm x y))
  have hd : (∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j) =
      ∑ i, ∑ j, kmWeight X₁ δ₁ i * kmWeight X₀ δ₀ j := by
    simpa only [mul_one] using
      sum_kmWeight_cross_swap X₀ δ₀ X₁ δ₁ (f := fun _ _ ↦ 1) (fun _ _ ↦ rfl)
  rw [censoredEnergyUStat_def, censoredEnergyUStat_def]
  change 2 * ((∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * |X₀ i - X₁ j| ^ α) /
      (∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j)) - _ - _ =
    2 * ((∑ i, ∑ j, kmWeight X₁ δ₁ i * kmWeight X₀ δ₀ j * |X₁ i - X₀ j| ^ α) /
      (∑ i, ∑ j, kmWeight X₁ δ₁ i * kmWeight X₀ δ₀ j)) - _ - _
  rw [hc, hd]; ring

/-- Two-sample swap symmetry of `censoredMmdUStat` for a symmetric kernel `K`. -/
theorem censoredMmdUStat_symm {n₀ n₁ : ℕ} {K : ℝ → ℝ → ℝ} (hK : ∀ x y, K x y = K y x)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    censoredMmdUStat K X₀ δ₀ X₁ δ₁ = censoredMmdUStat K X₁ δ₁ X₀ δ₀ := by
  have hc := sum_kmWeight_cross_swap X₀ δ₀ X₁ δ₁ hK
  have hd : (∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j) =
      ∑ i, ∑ j, kmWeight X₁ δ₁ i * kmWeight X₀ δ₀ j := by
    simpa only [mul_one] using
      sum_kmWeight_cross_swap X₀ δ₀ X₁ δ₁ (f := fun _ _ ↦ 1) (fun _ _ ↦ rfl)
  rw [censoredMmdUStat_def, censoredMmdUStat_def]
  change _ + _ - 2 * ((∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j * K (X₀ i) (X₁ j)) /
      (∑ i, ∑ j, kmWeight X₀ δ₀ i * kmWeight X₁ δ₁ j)) =
    _ + _ - 2 * ((∑ i, ∑ j, kmWeight X₁ δ₁ i * kmWeight X₀ δ₀ j * K (X₁ i) (X₀ j)) /
      (∑ i, ∑ j, kmWeight X₁ δ₁ i * kmWeight X₀ δ₀ j))
  rw [hc, hd]; ring

/-- Two-sample swap symmetry of `scaledCensoredEnergyStat`. -/
theorem scaledCensoredEnergyStat_symm {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool)
    (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    scaledCensoredEnergyStat α X₀ δ₀ X₁ δ₁ = scaledCensoredEnergyStat α X₁ δ₁ X₀ δ₀ := by
  rw [scaledCensoredEnergyStat_def, scaledCensoredEnergyStat_def,
    censoredEnergyUStat_symm, mul_comm (n₀ : ℝ) (n₁ : ℝ), add_comm (n₀ : ℝ) (n₁ : ℝ)]

/-- Two-sample swap symmetry of `scaledCensoredMmdStat` for a symmetric kernel `K`. -/
theorem scaledCensoredMmdStat_symm {n₀ n₁ : ℕ} {K : ℝ → ℝ → ℝ} (hK : ∀ x y, K x y = K y x)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    scaledCensoredMmdStat K X₀ δ₀ X₁ δ₁ = scaledCensoredMmdStat K X₁ δ₁ X₀ δ₀ := by
  rw [scaledCensoredMmdStat_def, scaledCensoredMmdStat_def,
    censoredMmdUStat_symm hK, mul_comm (n₀ : ℝ) (n₁ : ℝ), add_comm (n₀ : ℝ) (n₁ : ℝ)]

@[simp, grind =]
theorem censoredEnergyVStat_self {n : ℕ} (α : ℝ) (X : Fin n → ℝ) (δ : Fin n → Bool) :
    censoredEnergyVStat α X δ X δ = 0 := by
  rw [censoredEnergyVStat_def]; ring

@[simp, grind =]
theorem censoredMmdVStat_self {n : ℕ} (K : ℝ → ℝ → ℝ) (X : Fin n → ℝ) (δ : Fin n → Bool) :
    censoredMmdVStat K X δ X δ = 0 := by
  rw [censoredMmdVStat_def]; ring

end Section51Statistics

/-! ### 2. Section 5.1 Line 919 Properties & Pathologies of Unnormalized Limit Functionals -/

section UnnormalizedPathologies

private lemma posObsSet_eq_of_endpoint_eq {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [NullSingletonClass P₀] [NullSingletonClass Q₀]
    [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hτ : censoredEndpoint P₀ Q₀ = censoredEndpoint P₁ Q₁) :
    posObsSet P₀ Q₀ = posObsSet P₁ Q₁ := by
  ext x
  rw [mem_posObsSet_iff_lt_censoredEndpoint, mem_posObsSet_iff_lt_censoredEndpoint, hτ]

/-- Under equal lifetime distributions `P₀ = P₁` and equal right-censoring endpoints
$\tau_0 = \tau_1$, the restricted subdistribution measures agree (`censoredLimitMeasure P₀ Q₀ =
censoredLimitMeasure P₁ Q₁`). -/
theorem censoredLimitMeasure_eq_of_eq {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [NullSingletonClass P₀] [NullSingletonClass Q₀]
    [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hP : P₀ = P₁) (hτ : censoredEndpoint P₀ Q₀ = censoredEndpoint P₁ Q₁) :
    censoredLimitMeasure P₀ Q₀ = censoredLimitMeasure P₁ Q₁ := by
  rw [censoredLimitMeasure_def, censoredLimitMeasure_def, posObsSet_eq_of_endpoint_eq hτ, hP]

/-- Under equal lifetime distributions `P₀ = P₁` and equal right-censoring endpoints
$\tau_0 = \tau_1$, the unnormalized censored energy functional vanishes. -/
theorem unnormalizedCensoredEnergy_eq_zero_of_eq (α : ℝ) {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [NullSingletonClass P₀] [NullSingletonClass Q₀]
    [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hP : P₀ = P₁) (hτ : censoredEndpoint P₀ Q₀ = censoredEndpoint P₁ Q₁) :
    unnormalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ = 0 := by
  rw [unnormalizedCensoredEnergy_def, censoredLimitMeasure_eq_of_eq hP hτ, genEnergyDist_self]

/-- Under equal lifetime distributions `P₀ = P₁` and equal right-censoring endpoints
$\tau_0 = \tau_1$, the unnormalized censored MMD functional vanishes. -/
theorem unnormalizedCensoredMmd_eq_zero_of_eq (K : ℝ → ℝ → ℝ) {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [NullSingletonClass P₀] [NullSingletonClass Q₀]
    [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hP : P₀ = P₁) (hτ : censoredEndpoint P₀ Q₀ = censoredEndpoint P₁ Q₁) :
    unnormalizedCensoredMmd K P₀ Q₀ P₁ Q₁ = 0 := by
  rw [unnormalizedCensoredMmd_def, censoredLimitMeasure_eq_of_eq hP hτ, mmdSq_self]

private lemma survivalFun_gaussianReal_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < survivalFun (ProbabilityTheory.gaussianReal m v) x := by
  rw [survivalFun_def, sub_pos]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one m hv x

private lemma censoredEndpoint_eq_of_uniformMeasure_censoring {P : Measure ℝ}
    {b : ℝ} (hb : 0 < b)
    (hP : ∀ x < b, 0 < survivalFun P x) :
    posObsSet P (TauCeti.Probability.uniformMeasure 0 b) = Set.Iio b ∧
      censoredEndpoint P (TauCeti.Probability.uniformMeasure 0 b) = (b : EReal) := by
  let Q := TauCeti.Probability.uniformMeasure 0 b
  have _ : IsProbabilityMeasure Q := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hb
  have _ : NullSingletonClass Q := nullSingletonClass_uniformMeasure 0 b
  have hpos : posObsSet P Q = Set.Iio b := by
    rw [posObsSet_def]; exact posJointSurvival_uniformMeasure_eq_Iio hb hP
  refine ⟨hpos, le_antisymm ?_ ?_⟩
  · rw [censoredEndpoint_def]
    refine sInf_le ⟨b, notMem_posObsSet_iff.mp (by rw [hpos]; simp), rfl⟩
  · rw [censoredEndpoint_def]
    refine le_sInf ?_
    rintro _ ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (by
      by_contra hzb
      have hz_mem : z ∈ posObsSet P Q := by rw [hpos]; exact not_le.mp hzb
      exact (notMem_posObsSet_iff.mpr hz) hz_mem)

private lemma exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 :=
  lt_trans Real.exp_neg_one_lt_d9 (by norm_num)

private lemma exp_neg_pow_le_half_pow {n : ℕ} : Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  rw [show (-(n : ℝ)) = (n : ℝ) * (-1 : ℝ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_lt_half.le n

private lemma rpow_le_rpow_two_of_one_le {u α : ℝ} (hu : 1 ≤ u) (hα : α ≤ 2) :
    u ^ α ≤ u ^ 2 := by
  rw [← Real.rpow_natCast u 2]
  exact Real.rpow_le_rpow_of_exponent_le hu (by exact_mod_cast hα)

private lemma rpow_two_le_rpow_of_le_one {r α : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hα0 : 0 < α)
    (hα : α ≤ 2) : r ^ 2 ≤ r ^ α := by
  rw [← Real.rpow_natCast r 2]
  exact Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 hα0.le (by exact_mod_cast hα)

private lemma gaussian_uniform_cross_bound {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    let P₀ : Measure ℝ := ProbabilityTheory.gaussianReal 100000 1
    let P₁ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let Q₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 10)
    (∫ x, ∫ y, |x - y| ^ α ∂(censoredLimitMeasure P₁ Q₀) ∂(censoredLimitMeasure P₀ Q₀)) ≤
      (1 / 5 : ℝ) * Real.exp (-99997) := by
  intro P₀ P₁ Q₀
  have hQ₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hQ₁ : (0 : ℝ) < 1 := zero_lt_one
  have _ : IsProbabilityMeasure Q₀ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hQ₀
  have _ : IsProbabilityMeasure P₁ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hQ₁
  have _ : NullSingletonClass P₀ := nullSingletonClass_gaussianReal one_ne_zero
  have _ : NullSingletonClass Q₀ := nullSingletonClass_uniformMeasure 0 (1 / 10)
  have _ : NullSingletonClass P₁ := nullSingletonClass_uniformMeasure 0 1
  have hpos₀ : posObsSet P₀ Q₀ = Set.Iio (1 / 10) :=
    (censoredEndpoint_eq_of_uniformMeasure_censoring hQ₀
      (fun x _ ↦ survivalFun_gaussianReal_pos 100000 one_ne_zero x)).1
  have hpos₁ : posObsSet P₁ Q₀ = Set.Iio (1 / 10) :=
    (censoredEndpoint_eq_of_uniformMeasure_censoring hQ₀ (fun x _ ↦ by
      rw [survivalFun_def, sub_pos, TauCeti.Probability.cdf_uniformMeasure hQ₁ x]
      split_ifs <;> linarith)).1
  let ν₁ : Measure ℝ := P₁.restrict (Set.Iio (1 / 10))
  have hν₁_mass : ν₁.real Set.univ ≤ 1 / 10 := by
    have heq : Set.Iio (1 / 10 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioo 0 (1 / 10) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
    rw [measureReal_def, Measure.restrict_apply_univ]
    change (TauCeti.Probability.uniformMeasure 0 1 (Set.Iio (1 / 10))).toReal ≤ 1 / 10
    rw [TauCeti.Probability.uniformMeasure_apply, heq, Real.volume_Ioo]
    norm_num
  have hexp_int : Integrable (fun x : ℝ ↦ (2 * Real.exp (100000.1)) * Real.exp ((-2) * x)) P₀ :=
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (-2)).const_mul _
  have hP₀_res : (censoredLimitMeasure P₀ Q₀) = P₀.restrict (Set.Iio (1 / 10)) := by
    rw [censoredLimitMeasure_def, hpos₀]
  have hP₁_res : (censoredLimitMeasure P₁ Q₀) = ν₁ := by
    rw [censoredLimitMeasure_def, hpos₁]
  rw [hP₀_res, hP₁_res]
  have hpt : ∀ x ∈ Set.Iio (1 / 10 : ℝ),
      (∫ y, |x - y| ^ α ∂ν₁) ≤
        (1 / 10 : ℝ) * ((2 * Real.exp (100000.1)) * Real.exp ((-2) * x)) := by
    intro x (hx : x < 1 / 10)
    let u : ℝ := 100000 - x
    have hu1 : 1 ≤ u := by dsimp [u]; linarith
    have hu_sq : u ^ 2 ≤ 2 * Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg (x := u) (by linarith) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      linarith
    have hexp_ge1 : 1 ≤ Real.exp (u - 99999.9) :=
      Real.one_le_exp_iff.mpr (by dsimp [u]; linarith)
    have hux : u ^ 2 ≤ (2 * Real.exp (100000.1)) * Real.exp ((-2) * x) := by
      calc u ^ 2 ≤ (2 * Real.exp u) * 1 := by linarith
        _ ≤ (2 * Real.exp u) * Real.exp (u - 99999.9) :=
          mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
        _ = (2 * Real.exp (100000.1)) * Real.exp ((-2) * x) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; dsimp [u]; ring
    have hcont : Continuous (fun y : ℝ ↦ |x - y| ^ α) :=
      (Real.continuous_rpow_const hα0.le).comp
        (continuous_abs.comp (continuous_const.sub continuous_id))
    have hint : Integrable (fun y : ℝ ↦ |x - y| ^ α) ν₁ := by
      refine Integrable.of_bound hcont.aestronglyMeasurable ((|x| + 1) ^ α) ?_
      filter_upwards
        [ae_restrict_of_ae (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1))]
        with y hy
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
      exact Real.rpow_le_rpow (abs_nonneg _)
        ((abs_sub x y).trans (by rw [abs_of_pos hy.1]; linarith [hy.2])) hα0.le
    have hae_bd : ∀ᵐ y ∂ν₁, |x - y| ^ α ≤ u ^ 2 := by
      have hae01 : ∀ᵐ y ∂ν₁, y ∈ Set.Ioc (0 : ℝ) 1 :=
        ae_restrict_of_ae TauCeti.Probability.ae_mem_Ioc_uniformMeasure
      have hae_lt : ∀ᵐ y ∂ν₁, y ∈ Set.Iio (1 / 10 : ℝ) :=
        ae_restrict_mem measurableSet_Iio
      filter_upwards [hae01, hae_lt] with y hy01 hylt
      have hlt_x : x < 1 / 10 := hx
      have hy_pos : 0 < y := hy01.1
      have hy_lt : y < 1 / 10 := hylt
      have habs_le : |x - y| ≤ u := by
        rw [abs_le]; dsimp [u]
        constructor <;> linarith
      rcases le_or_gt |x - y| 1 with h1 | h1
      · calc |x - y| ^ α ≤ 1 ^ α := Real.rpow_le_rpow (abs_nonneg _) h1 hα0.le
          _ = 1 := Real.one_rpow α
          _ ≤ u ^ 2 := by nlinarith
      · calc |x - y| ^ α ≤ |x - y| ^ 2 := rpow_le_rpow_two_of_one_le h1.le hα2
          _ ≤ u ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    calc (∫ y, |x - y| ^ α ∂ν₁)
        ≤ ∫ _y, u ^ 2 ∂ν₁ := integral_mono_ae hint (integrable_const _) hae_bd
      _ = ν₁.real Set.univ * u ^ 2 := by rw [integral_const, smul_eq_mul]
      _ ≤ (1 / 10 : ℝ) * ((2 * Real.exp (100000.1)) * Real.exp ((-2) * x)) :=
        mul_le_mul hν₁_mass hux (sq_nonneg u) (by positivity)
  have hinner_nonneg : ∀ x : ℝ, 0 ≤ ∫ y, |x - y| ^ α ∂ν₁ := fun x ↦
    integral_nonneg fun y ↦ Real.rpow_nonneg (abs_nonneg _) α
  have hint_outer :
      Integrable (fun x : ℝ ↦ ∫ y, |x - y| ^ α ∂ν₁) (P₀.restrict (Set.Iio (1 / 10))) := by
    have hcont2 : Continuous (fun x : ℝ ↦ ∫ y, |x - y| ^ α ∂ν₁) := by
      refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _y : ℝ ↦ (|x₀| + 1 + 1) ^ α) ?_ ?_ (integrable_const _) ?_
      · exact Eventually.of_forall fun x ↦
          ((Real.continuous_rpow_const hα0.le).comp
            (continuous_abs.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
        filter_upwards
          [ae_restrict_of_ae (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1))]
          with y hy
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hα0.le
        have hball : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
        have hy_abs : |y| ≤ 1 := by rw [abs_of_pos hy.1]; exact hy.2
        have hxy : |x - y| ≤ |x - x₀| + |x₀ - y| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_add_le (x - x₀) (x₀ - y)
        have hx0y : |x₀ - y| ≤ |x₀| + |y| := abs_sub x₀ y
        linarith
      · exact ae_of_all _ fun y ↦
          (((Real.continuous_rpow_const hα0.le).comp
            (continuous_abs.comp (continuous_id.sub continuous_const))).continuousAt).tendsto
    exact ((hexp_int.restrict).const_mul (1 / 10 : ℝ)).mono' hcont2.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Iio).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (hinner_nonneg x)]; exact hpt x hx)
  have h1 : (∫ x in Set.Iio (1 / 10 : ℝ), ∫ y, |x - y| ^ α ∂ν₁ ∂P₀) ≤
      ∫ x in Set.Iio (1 / 10 : ℝ),
        (1 / 10 : ℝ) * ((2 * Real.exp (100000.1)) * Real.exp ((-2) * x)) ∂P₀ :=
    setIntegral_mono_on hint_outer (hexp_int.const_mul _).integrableOn measurableSet_Iio hpt
  have h2 : (∫ x in Set.Iio (1 / 10 : ℝ),
        (1 / 10 : ℝ) * ((2 * Real.exp (100000.1)) * Real.exp ((-2) * x)) ∂P₀) ≤
      ∫ x, (1 / 10 : ℝ) * ((2 * Real.exp (100000.1)) * Real.exp ((-2) * x)) ∂P₀ :=
    setIntegral_le_integral (hexp_int.const_mul _) (ae_of_all _ fun _ ↦ by positivity)
  have hmgf : (∫ x, Real.exp ((-2 : ℝ) * x) ∂P₀) = Real.exp (-199998) := by
    have hm := ProbabilityTheory.mgf_gaussianReal (HasLaw.id (μ := P₀)) (-2)
    rw [ProbabilityTheory.mgf] at hm
    simpa [P₀] using hm.trans (by congr 1; norm_num)
  calc (∫ x in Set.Iio (1 / 10 : ℝ), ∫ y, |x - y| ^ α ∂ν₁ ∂P₀)
      ≤ ∫ x, (1 / 10 : ℝ) * ((2 * Real.exp (100000.1)) * Real.exp ((-2) * x)) ∂P₀ := h1.trans h2
    _ = (1 / 5 : ℝ) * Real.exp (100000.1) * ∫ x, Real.exp ((-2 : ℝ) * x) ∂P₀ := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    _ = (1 / 5 : ℝ) * Real.exp (100000.1) * Real.exp (-199998) := by rw [hmgf]
    _ = (1 / 5 : ℝ) * Real.exp (-99997.9) := by rw [mul_assoc, ← Real.exp_add]; congr 2; norm_num
    _ ≤ (1 / 5 : ℝ) * Real.exp (-99997) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)

private lemma uniform_restrict_self_energy_lower {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    let P₁ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let Q₁ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 10)
    (9 / 10000 : ℝ) * (1 / 25 : ℝ) ^ 2 ≤
      ∫ y, ∫ y', |y - y'| ^ α ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₁ Q₁) := by
  intro P₁ Q₁
  have hQ₁ : (0 : ℝ) < 1 / 10 := by norm_num
  have _ : IsProbabilityMeasure Q₁ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hQ₁
  have _ : IsProbabilityMeasure P₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ : NullSingletonClass Q₁ := nullSingletonClass_uniformMeasure 0 (1 / 10)
  have _ : NullSingletonClass P₁ := nullSingletonClass_uniformMeasure 0 1
  have hpos₁ : posObsSet P₁ Q₁ = Set.Iio (1 / 10) :=
    (censoredEndpoint_eq_of_uniformMeasure_censoring hQ₁ (fun x _ ↦ by
      rw [survivalFun_def, sub_pos, TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
      split_ifs <;> linarith)).1
  rw [censoredLimitMeasure_def, hpos₁]
  let ν : Measure ℝ := P₁.restrict (Set.Iio (1 / 10))
  have hν_eq : ν = volume.restrict (Set.Ioo 0 (1 / 10)) := by
    rw [show ν = (TauCeti.Probability.uniformMeasure 0 1).restrict (Set.Iio (1 / 10)) by rfl,
      TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
      Measure.restrict_restrict measurableSet_Iio]
    have heq : Set.Iio (1 / 10 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioo 0 (1 / 10) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
    rw [heq]
  have _ : IsFiniteMeasure ν := by rw [hν_eq]; infer_instance
  let A : Set ℝ := Set.Ioo 0 (3 / 100)
  let B : Set ℝ := Set.Ioo (7 / 100) (1 / 10)
  have hA_sub : A ⊆ Set.Ioo (0 : ℝ) (1 / 10) := fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hB_sub : B ⊆ Set.Ioo (0 : ℝ) (1 / 10) := fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hνA : ν.real A = 3 / 100 := by
    rw [hν_eq, measureReal_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr hA_sub, Real.volume_Ioo]; norm_num
  have hνB : ν.real B = 3 / 100 := by
    rw [hν_eq, measureReal_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr hB_sub, Real.volume_Ioo]; norm_num
  have hinner_int : ∀ y : ℝ, Integrable (fun y' : ℝ ↦ |y - y'| ^ α) ν := fun y ↦ by
    have hcont : Continuous (fun y' : ℝ ↦ |y - y'| ^ α) :=
      (Real.continuous_rpow_const hα0.le).comp
        (continuous_abs.comp (continuous_const.sub continuous_id))
    refine Integrable.of_bound hcont.aestronglyMeasurable ((|y| + 1 / 10) ^ α) ?_
    rw [hν_eq]; filter_upwards [ae_restrict_mem measurableSet_Ioo] with y' hy'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
    exact Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub y y').trans (by rw [abs_of_pos hy'.1]; linarith [hy'.2])) hα0.le
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ α) (ν.prod ν) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ α) :=
      (Real.continuous_rpow_const hα0.le).comp
        (continuous_abs.comp (continuous_fst.sub continuous_snd))
    refine Integrable.of_bound hcont.aestronglyMeasurable ((1 / 5 : ℝ) ^ α) ?_
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p.1 ∈ Set.Ioo (0 : ℝ) (1 / 10) :=
      TauCeti.ae_of_ae_fst (by rw [hν_eq]; exact ae_restrict_mem measurableSet_Ioo)
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p.2 ∈ Set.Ioo (0 : ℝ) (1 / 10) :=
      TauCeti.ae_of_ae_snd (by rw [hν_eq]; exact ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae1, hae2] with p hp1 hp2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
    exact Real.rpow_le_rpow (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩) hα0.le
  have houter_int : Integrable (fun y : ℝ ↦ ∫ y', |y - y'| ^ α ∂ν) ν := hprod_int.integral_prod_left
  have hpt_A : ∀ y ∈ A, (3 / 100 : ℝ) * (1 / 25 : ℝ) ^ 2 ≤ ∫ y', |y - y'| ^ α ∂ν := by
    intro y hy
    have h1 : (∫ y' in B, |y - y'| ^ α ∂ν) ≤ ∫ y', |y - y'| ^ α ∂ν :=
      setIntegral_le_integral (hinner_int y)
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α)
    have h2 : (3 / 100 : ℝ) * (1 / 25 : ℝ) ^ 2 ≤ ∫ y' in B, |y - y'| ^ α ∂ν := by
      have hconst : (3 / 100 : ℝ) * (1 / 25 : ℝ) ^ 2 = ∫ _y' in B, ((1 / 25 : ℝ) ^ 2) ∂ν := by
        rw [setIntegral_const, smul_eq_mul, hνB]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν B))
        (hinner_int y).integrableOn measurableSet_Ioo fun y' hy' ↦ ?_
      have hdist_lo : 1 / 25 ≤ |y - y'| := by
        rw [abs_sub_comm, abs_of_pos (by linarith [hy.2, hy'.1])]; linarith [hy.2, hy'.1]
      have hdist_hi : |y - y'| ≤ 1 := by
        rw [abs_sub_comm, abs_of_pos (by linarith [hy.2, hy'.1])]; linarith [hy.1, hy'.2]
      calc (1 / 25 : ℝ) ^ 2 ≤ |y - y'| ^ 2 := pow_le_pow_left₀ (by norm_num) hdist_lo 2
        _ ≤ |y - y'| ^ α := rpow_two_le_rpow_of_le_one (abs_nonneg _) hdist_hi hα0 hα2
    exact h2.trans h1
  have hA1 : (∫ y in A, ∫ y', |y - y'| ^ α ∂ν ∂ν) ≤ ∫ y, ∫ y', |y - y'| ^ α ∂ν ∂ν :=
    setIntegral_le_integral houter_int (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) α)
  have hA2 : (9 / 10000 : ℝ) * (1 / 25 : ℝ) ^ 2 ≤ ∫ y in A, ∫ y', |y - y'| ^ α ∂ν ∂ν := by
    have hconst : (9 / 10000 : ℝ) * (1 / 25 : ℝ) ^ 2 =
        ∫ _y in A, ((3 / 100 : ℝ) * (1 / 25 : ℝ) ^ 2) ∂ν := by
      rw [setIntegral_const, smul_eq_mul, hνA]; ring
    rw [hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν A))
      houter_int.integrableOn measurableSet_Ioo hpt_A
  exact hA2.trans hA1

/-- Gaussian vs Uniform negativity witness: for
$P_0 = \mathcal{N}(100000, 1)$, $P_1 = \mathrm{Uniform}(0, 1)$, and
$Q_0 = Q_1 = \mathrm{Uniform}(0, 0.1)$, both censoring endpoints equal `0.1`, yet for every
$\alpha \in (0, 2]$, the unnormalized censored energy functional is strictly negative. -/
theorem exists_unnormalizedCensoredEnergy_gaussian_uniform_neg :
    let P₀ : Measure ℝ := ProbabilityTheory.gaussianReal 100000 1
    let P₁ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let Q₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 10)
    let Q₁ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 10)
    censoredEndpoint P₀ Q₀ = ((1 / 10 : ℝ) : EReal) ∧
      censoredEndpoint P₁ Q₁ = ((1 / 10 : ℝ) : EReal) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) 2, unnormalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ < 0 := by
  intro P₀ P₁ Q₀ Q₁
  have hQ : (0 : ℝ) < 1 / 10 := by norm_num
  have _ : IsProbabilityMeasure P₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ : IsProbabilityMeasure Q₀ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hQ
  have _ : NullSingletonClass P₀ := nullSingletonClass_gaussianReal one_ne_zero
  have _ : NullSingletonClass P₁ := nullSingletonClass_uniformMeasure 0 1
  have _ : NullSingletonClass Q₀ := nullSingletonClass_uniformMeasure 0 (1 / 10)
  have hτ₀ : censoredEndpoint P₀ Q₀ = ((1 / 10 : ℝ) : EReal) :=
    (censoredEndpoint_eq_of_uniformMeasure_censoring hQ
      (fun x _ ↦ survivalFun_gaussianReal_pos 100000 one_ne_zero x)).2
  have hτ₁ : censoredEndpoint P₁ Q₁ = ((1 / 10 : ℝ) : EReal) :=
    (censoredEndpoint_eq_of_uniformMeasure_censoring hQ (fun x _ ↦ by
      rw [survivalFun_def, sub_pos, TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
      split_ifs <;> linarith)).2
  refine ⟨hτ₀, hτ₁, fun α ⟨hα0, hα2⟩ ↦ ?_⟩
  rw [unnormalizedCensoredEnergy_def, genEnergyDist_def]
  have hcross := gaussian_uniform_cross_bound hα0 hα2
  have hself1 := uniform_restrict_self_energy_lower hα0 hα2
  have hself0_nn : 0 ≤ ∫ x, ∫ x', |x - x'| ^ α ∂(censoredLimitMeasure P₀ Q₀)
      ∂(censoredLimitMeasure P₀ Q₀) :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α
  have hexp_small : (2 / 5 : ℝ) * Real.exp (-99997) < (9 / 10000 : ℝ) * (1 / 25 : ℝ) ^ 2 := by
    have hpow : Real.exp (-99997 : ℝ) ≤ (1 / 2 : ℝ) ^ 99997 :=
      exp_neg_pow_le_half_pow (n := 99997)
    have hpow2 : (1 / 2 : ℝ) ^ 99997 ≤ (1 / 2 : ℝ) ^ 25 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hnum : (2 / 5 : ℝ) * (1 / 2 : ℝ) ^ 25 < (9 / 10000 : ℝ) * (1 / 25 : ℝ) ^ 2 := by norm_num
    linarith [mul_le_mul_of_nonneg_left (hpow.trans hpow2) (by norm_num : (0 : ℝ) ≤ 2 / 5)]
  linarith

private lemma censoredLimitMeasure_uniformMeasure_zero (b c : ℝ) (hbc : b ≤ c) :
    (TauCeti.Probability.uniformMeasure 0 c).restrict (Set.Iio b) =
      (ENNReal.ofReal c)⁻¹ • volume.restrict (Set.Ioo 0 b) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Iio]
  have heq : Set.Iio b ∩ Set.Ioc 0 c = Set.Ioo 0 b := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hbc⟩⟩
  rw [heq]

private lemma integral_uniform_zero_one_rpow_pos {α : ℝ} (hα : 0 < α) :
    0 < ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, |x - y| ^ α := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  have hν_fin : IsFiniteMeasure ν := by
    have hν01 : ν = (TauCeti.Probability.uniformMeasure 0 1).restrict (Set.Ioo 0 1) := by
      rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
        one_smul, Measure.restrict_restrict measurableSet_Ioo]
      have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioc 0 1 = Set.Ioo 0 1 :=
        Set.inter_eq_left.mpr Set.Ioo_subset_Ioc_self
      rw [hinter]
    rw [hν01]; infer_instance
  let A : Set ℝ := Set.Ioo 0 (1 / 3)
  let B : Set ℝ := Set.Ioo (2 / 3) 1
  have hA_sub : A ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hB_sub : B ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hνA : ν.real A = 1 / 3 := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hA_sub,
      Real.volume_Ioo]; norm_num
  have hνB : ν.real B = 1 / 3 := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hB_sub,
      Real.volume_Ioo]; norm_num
  have hinner_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ |x - y| ^ α) ν := fun x ↦ by
    have hcont : Continuous (fun y : ℝ ↦ |x - y| ^ α) :=
      (Real.continuous_rpow_const hα.le).comp
        (continuous_abs.comp (continuous_const.sub continuous_id))
    refine Integrable.of_bound hcont.aestronglyMeasurable ((|x| + 1) ^ α) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
    exact Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub x y).trans (by rw [abs_of_pos hy.1]; linarith [hy.2])) hα.le
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ α) (ν.prod ν) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ α) :=
      (Real.continuous_rpow_const hα.le).comp
        (continuous_abs.comp (continuous_fst.sub continuous_snd))
    refine Integrable.of_bound hcont.aestronglyMeasurable ((2 : ℝ) ^ α) ?_
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      TauCeti.ae_of_ae_fst (ae_restrict_mem measurableSet_Ioo)
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      TauCeti.ae_of_ae_snd (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae1, hae2] with p hp1 hp2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
    exact Real.rpow_le_rpow (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩) hα.le
  have houter_int : Integrable (fun x : ℝ ↦ ∫ y, |x - y| ^ α ∂ν) ν := hprod_int.integral_prod_left
  have hpos_const : 0 < (1 / 9 : ℝ) * (1 / 3 : ℝ) ^ α := by positivity
  refine hpos_const.trans_le ?_
  have h1 : (∫ x in A, ∫ y, |x - y| ^ α ∂ν ∂ν) ≤ ∫ x, ∫ y, |x - y| ^ α ∂ν ∂ν :=
    setIntegral_le_integral houter_int (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) α)
  refine le_trans ?_ h1
  have hconst : (1 / 9 : ℝ) * (1 / 3 : ℝ) ^ α = ∫ _x in A, ((1 / 3 : ℝ) * (1 / 3 : ℝ) ^ α) ∂ν := by
    rw [setIntegral_const, smul_eq_mul, hνA]; ring
  rw [hconst]
  refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν A))
    houter_int.integrableOn measurableSet_Ioo fun x hx ↦ ?_
  have hB1 : (∫ y in B, |x - y| ^ α ∂ν) ≤ ∫ y, |x - y| ^ α ∂ν :=
    setIntegral_le_integral (hinner_int x) (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α)
  refine le_trans ?_ hB1
  have hconstB : (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ α = ∫ _y in B, ((1 / 3 : ℝ) ^ α) ∂ν := by
    rw [setIntegral_const, smul_eq_mul, hνB]
  rw [hconstB]
  refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν B))
    (hinner_int x).integrableOn measurableSet_Ioo fun y hy ↦
    Real.rpow_le_rpow (by positivity) ?_ hα.le
  rw [abs_sub_comm, abs_of_pos (by linarith [hx.2, hy.1])]; linarith [hx.2, hy.1]

/-- Standing-assumption-compliant positive-support $(0, \infty)$ negativity witness: there exist
atomless probability measures $P_0, P_1, Q_0, Q_1$ supported strictly on $(0, \infty)$ with finite
second moments, strictly positive observation mass $P_0(\mathrm{posObsSet}) > 0$ and
$P_1(\mathrm{posObsSet}) > 0$, and equal endpoints $\tau_0 = \tau_1 = 1$, such that for every
$\alpha > 0$ (in particular every $\alpha \in (0, 2]$),
`unnormalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ < 0`. -/
theorem exists_posSupport_unnormalizedCensoredEnergy_neg :
    ∃ P₀ Q₀ P₁ Q₁ : Measure ℝ,
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure Q₀ ∧
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure Q₁ ∧
      NullSingletonClass P₀ ∧ NullSingletonClass Q₀ ∧
      NullSingletonClass P₁ ∧ NullSingletonClass Q₁ ∧
      P₀ (Set.Iic 0) = 0 ∧ Q₀ (Set.Iic 0) = 0 ∧ P₁ (Set.Iic 0) = 0 ∧ Q₁ (Set.Iic 0) = 0 ∧
      Integrable (fun t : ℝ ↦ t ^ 2) P₀ ∧ Integrable (fun t : ℝ ↦ t ^ 2) Q₀ ∧
      Integrable (fun t : ℝ ↦ t ^ 2) P₁ ∧ Integrable (fun t : ℝ ↦ t ^ 2) Q₁ ∧
      0 < P₀.real (posObsSet P₀ Q₀) ∧ 0 < P₁.real (posObsSet P₁ Q₁) ∧
      censoredEndpoint P₀ Q₀ = censoredEndpoint P₁ Q₁ ∧
      ∀ α : ℝ, 0 < α → unnormalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ < 0 := by
  let P₀ := TauCeti.Probability.uniformMeasure 0 100
  let P₁ := TauCeti.Probability.uniformMeasure 0 2
  let Q := TauCeti.Probability.uniformMeasure 0 1
  have _ : IsProbabilityMeasure P₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have _ : IsProbabilityMeasure P₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have _ : IsProbabilityMeasure Q :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ : NullSingletonClass P₀ := nullSingletonClass_uniformMeasure 0 100
  have _ : NullSingletonClass P₁ := nullSingletonClass_uniformMeasure 0 2
  have _ : NullSingletonClass Q := nullSingletonClass_uniformMeasure 0 1
  obtain ⟨hpos₀, hτ₀⟩ := censoredEndpoint_eq_of_uniformMeasure_censoring zero_lt_one (fun x _ ↦ by
    rw [survivalFun_def, sub_pos,
      TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 100) x]
    split_ifs <;> linarith)
  obtain ⟨hpos₁, hτ₁⟩ := censoredEndpoint_eq_of_uniformMeasure_censoring zero_lt_one (fun x _ ↦ by
    rw [survivalFun_def, sub_pos,
      TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 2) x]
    split_ifs <;> linarith)
  have hm₀ : 0 < P₀.real (posObsSet P₀ Q) := by
    rw [hpos₀, measureReal_def, TauCeti.Probability.uniformMeasure_apply]
    have hinter : Set.Iio (1 : ℝ) ∩ Set.Ioc 0 100 = Set.Ioo 0 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
    rw [hinter, Real.volume_Ioo]; norm_num
  have hm₁ : 0 < P₁.real (posObsSet P₁ Q) := by
    rw [hpos₁, measureReal_def, TauCeti.Probability.uniformMeasure_apply]
    have hinter : Set.Iio (1 : ℝ) ∩ Set.Ioc 0 2 = Set.Ioo 0 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
    rw [hinter, Real.volume_Ioo]; norm_num
  refine ⟨P₀, Q, P₁, Q, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    uniformMeasure_zero_Iic_zero 100, uniformMeasure_zero_Iic_zero 1,
    uniformMeasure_zero_Iic_zero 2, uniformMeasure_zero_Iic_zero 1,
    integrable_sq_uniformMeasure 0 100, integrable_sq_uniformMeasure 0 1,
    integrable_sq_uniformMeasure 0 2, integrable_sq_uniformMeasure 0 1,
    hm₀, hm₁, hτ₀.trans hτ₁.symm, fun α hα ↦ ?_⟩
  let I : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, |x - y| ^ α
  have hI_pos : 0 < I := integral_uniform_zero_one_rpow_pos hα
  have hlim₀ : censoredLimitMeasure P₀ Q =
      (ENNReal.ofReal 100)⁻¹ • volume.restrict (Set.Ioo 0 1) := by
    rw [censoredLimitMeasure_def, hpos₀]
    exact censoredLimitMeasure_uniformMeasure_zero 1 100 (by norm_num)
  have hlim₁ : censoredLimitMeasure P₁ Q =
      (ENNReal.ofReal 2)⁻¹ • volume.restrict (Set.Ioo 0 1) := by
    rw [censoredLimitMeasure_def, hpos₁]
    exact censoredLimitMeasure_uniformMeasure_zero 1 2 (by norm_num)
  have hscale : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      (∫ x, ∫ y, |x - y| ^ α ∂((ENNReal.ofReal b)⁻¹ • volume.restrict (Set.Ioo 0 1))
        ∂((ENNReal.ofReal a)⁻¹ • volume.restrict (Set.Ioo 0 1))) = (a⁻¹ * b⁻¹) * I :=
    fun a b ha hb ↦ by
      simp_rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le,
        ENNReal.toReal_ofReal hb.le, smul_eq_mul, integral_const_mul]
      dsimp [I]; ring
  rw [unnormalizedCensoredEnergy_def, genEnergyDist_def, hlim₀, hlim₁,
    hscale 100 2 (by norm_num) (by norm_num),
    hscale 100 100 (by norm_num) (by norm_num),
    hscale 2 2 (by norm_num) (by norm_num)]
  nlinarith

/-- Positive-support $P_0 \ne P_1$ zero-distance non-identifiability witness: there exist distinct
atomless probability measures $P_0 \ne P_1$ and censoring measures $Q_0, Q_1$ supported on
$(0, \infty)$ with finite second moments, positive observation mass, and equal censoring endpoints
$\tau_0 = \tau_1 = 1$, such that `censoredLimitMeasure P₀ Q₀ = censoredLimitMeasure P₁ Q₁`, and
consequently both `unnormalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ = 0` and
`unnormalizedCensoredMmd K P₀ Q₀ P₁ Q₁ = 0` for every $\alpha$ and every kernel $K$. -/
theorem exists_posSupport_ne_and_unnormalizedCensored_eq_zero :
    ∃ P₀ Q₀ P₁ Q₁ : Measure ℝ,
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure Q₀ ∧
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure Q₁ ∧
      NullSingletonClass P₀ ∧ NullSingletonClass Q₀ ∧
      NullSingletonClass P₁ ∧ NullSingletonClass Q₁ ∧
      P₀ (Set.Iic 0) = 0 ∧ Q₀ (Set.Iic 0) = 0 ∧ P₁ (Set.Iic 0) = 0 ∧ Q₁ (Set.Iic 0) = 0 ∧
      Integrable (fun t : ℝ ↦ t ^ 2) P₀ ∧ Integrable (fun t : ℝ ↦ t ^ 2) Q₀ ∧
      Integrable (fun t : ℝ ↦ t ^ 2) P₁ ∧ Integrable (fun t : ℝ ↦ t ^ 2) Q₁ ∧
      0 < P₀.real (posObsSet P₀ Q₀) ∧ 0 < P₁.real (posObsSet P₁ Q₁) ∧
      censoredEndpoint P₀ Q₀ = censoredEndpoint P₁ Q₁ ∧
      P₀ ≠ P₁ ∧ censoredLimitMeasure P₀ Q₀ = censoredLimitMeasure P₁ Q₁ ∧
      (∀ α : ℝ, unnormalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ = 0) ∧
      (∀ K : ℝ → ℝ → ℝ, unnormalizedCensoredMmd K P₀ Q₀ P₁ Q₁ = 0) := by
  let P₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 2
  let P₁ : Measure ℝ := (ENNReal.ofReal (1 / 2)) • TauCeti.Probability.uniformMeasure 0 1 +
    (ENNReal.ofReal (1 / 2)) • TauCeti.Probability.uniformMeasure 2 3
  let Q : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have _ : IsProbabilityMeasure P₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 2 3) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have _ : IsProbabilityMeasure P₁ := ⟨by
    simp only [P₁, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have _ : NullSingletonClass P₀ := nullSingletonClass_uniformMeasure 0 2
  have _ : NullSingletonClass Q := nullSingletonClass_uniformMeasure 0 1
  have _ : NullSingletonClass P₁ := ⟨fun x ↦ by
    have h01 := (nullSingletonClass_uniformMeasure 0 1).measure_singleton x
    have h23 := (nullSingletonClass_uniformMeasure 2 3).measure_singleton x
    simp [P₁, h01, h23]⟩
  have hP₁_Iic0 : P₁ (Set.Iic 0) = 0 := by
    have h23_0 : TauCeti.Probability.uniformMeasure 2 3 (Set.Iic 0) = 0 := by
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hemp : Set.Iic (0 : ℝ) ∩ Set.Ioc 2 3 = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2, _⟩ ↦ by linarith [Set.mem_Iic.mp h1]
      rw [hemp, measure_empty, mul_zero]
    simp [P₁, uniformMeasure_zero_Iic_zero 1, h23_0]
  have hP₁_sq : Integrable (fun t : ℝ ↦ t ^ 2) P₁ :=
    ((integrable_sq_uniformMeasure 0 1).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_sq_uniformMeasure 2 3).smul_measure ENNReal.ofReal_ne_top)
  obtain ⟨hpos₀, hτ₀⟩ := censoredEndpoint_eq_of_uniformMeasure_censoring zero_lt_one (fun x _ ↦ by
    rw [survivalFun_def, sub_pos,
      TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 2) x]
    split_ifs <;> linarith)
  obtain ⟨hpos₁, hτ₁⟩ := censoredEndpoint_eq_of_uniformMeasure_censoring (P := P₁) zero_lt_one
    (fun x _ ↦ by
    rw [survivalFun_def, sub_pos, cdf_eq_real, measureReal_def]
    have h23 : TauCeti.Probability.uniformMeasure 2 3 (Set.Iic x) = 0 := by
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hemp : Set.Iic x ∩ Set.Ioc 2 3 = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2, _⟩ ↦ by linarith [Set.mem_Iic.mp h1]
      rw [hemp, measure_empty, mul_zero]
    have h01_le : (TauCeti.Probability.uniformMeasure 0 1 (Set.Iic x)).toReal < 1 := by
      rw [← measureReal_def, ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
      split_ifs <;> linarith
    simp only [P₁, add_apply, smul_apply, smul_eq_mul, h23, mul_zero, add_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith)
  have hm₀ : 0 < P₀.real (posObsSet P₀ Q) := by
    rw [hpos₀, measureReal_def, TauCeti.Probability.uniformMeasure_apply]
    have hinter : Set.Iio (1 : ℝ) ∩ Set.Ioc 0 2 = Set.Ioo 0 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
    rw [hinter, Real.volume_Ioo]; norm_num
  have hlim₀ : censoredLimitMeasure P₀ Q =
      (ENNReal.ofReal 2)⁻¹ • volume.restrict (Set.Ioo 0 1) := by
    rw [censoredLimitMeasure_def, hpos₀]
    exact censoredLimitMeasure_uniformMeasure_zero 1 2 (by norm_num)
  have hlim₁ : censoredLimitMeasure P₁ Q =
      (ENNReal.ofReal 2)⁻¹ • volume.restrict (Set.Ioo 0 1) := by
    have h23_zero : (TauCeti.Probability.uniformMeasure 2 3).restrict (Set.Iio 1) = 0 := by
      rw [Measure.restrict_eq_zero, TauCeti.Probability.uniformMeasure_apply]
      have hemp : Set.Iio (1 : ℝ) ∩ Set.Ioc 2 3 = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2, _⟩ ↦ by linarith [Set.mem_Iio.mp h1]
      rw [hemp, measure_empty, mul_zero]
    rw [censoredLimitMeasure_def, hpos₁]
    simp only [P₁, Measure.restrict_add, Measure.restrict_smul, h23_zero, smul_zero, add_zero]
    rw [censoredLimitMeasure_uniformMeasure_zero 1 1 le_rfl, ENNReal.ofReal_one,
      inv_one, one_smul]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hlim_eq : censoredLimitMeasure P₀ Q = censoredLimitMeasure P₁ Q := hlim₀.trans hlim₁.symm
  have hm₁ : 0 < P₁.real (posObsSet P₁ Q) := by
    have h1 : P₁.real (posObsSet P₁ Q) = (censoredLimitMeasure P₁ Q).real Set.univ := by
      rw [censoredLimitMeasure_def, measureReal_def, measureReal_def, Measure.restrict_apply_univ]
    have h0 : P₀.real (posObsSet P₀ Q) = (censoredLimitMeasure P₀ Q).real Set.univ := by
      rw [censoredLimitMeasure_def, measureReal_def, measureReal_def, Measure.restrict_apply_univ]
    rw [h1, ← hlim_eq, ← h0]; exact hm₀
  have hne : P₀ ≠ P₁ := fun heq ↦ by
    have hval := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioc 1 2)) heq
    have hp0 : P₀ (Set.Ioc 1 2) = ENNReal.ofReal (1 / 2) := by
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hinter : Set.Ioc (1 : ℝ) 2 ∩ Set.Ioc 0 2 = Set.Ioc 1 2 :=
        Set.inter_eq_left.mpr fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
      rw [hinter, Real.volume_Ioc, sub_zero, show (2 : ℝ) - 1 = 1 by ring, ENNReal.ofReal_one,
        mul_one, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hp1 : P₁ (Set.Ioc 1 2) = 0 := by
      have h01 : TauCeti.Probability.uniformMeasure 0 1 (Set.Ioc 1 2) = 0 := by
        rw [TauCeti.Probability.uniformMeasure_apply]
        have hemp : Set.Ioc (1 : ℝ) 2 ∩ Set.Ioc 0 1 = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [h1.1, h2.2]
        rw [hemp, measure_empty, mul_zero]
      have h23 : TauCeti.Probability.uniformMeasure 2 3 (Set.Ioc 1 2) = 0 := by
        rw [TauCeti.Probability.uniformMeasure_apply]
        have hemp : Set.Ioc (1 : ℝ) 2 ∩ Set.Ioc 2 3 = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
        rw [hemp, measure_empty, mul_zero]
      simp [P₁, h01, h23]
    rw [hp0, hp1] at hval
    have : (0 : ℝ) < 1 / 2 := by norm_num
    exact (ENNReal.ofReal_pos.mpr this).ne' hval
  refine ⟨P₀, Q, P₁, Q, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    uniformMeasure_zero_Iic_zero 2, uniformMeasure_zero_Iic_zero 1, hP₁_Iic0,
    uniformMeasure_zero_Iic_zero 1,
    integrable_sq_uniformMeasure 0 2, integrable_sq_uniformMeasure 0 1, hP₁_sq,
    integrable_sq_uniformMeasure 0 1,
    hm₀, hm₁, hτ₀.trans hτ₁.symm, hne, hlim_eq,
    fun α ↦ by rw [unnormalizedCensoredEnergy_def, hlim_eq, genEnergyDist_self],
    fun K ↦ by rw [unnormalizedCensoredMmd_def, hlim_eq, mmdSq_self]⟩

end UnnormalizedPathologies

end Papers.arxiv_1901_00833
